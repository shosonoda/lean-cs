import Mathlib
import Architect

/-!
# Formulas of the propositional threshold calculus PTK

Definition module: the formulas of PTK (Cook–Nguyen, *Logical Foundations of Proof Complexity*,
Section X.4.1, as used in the paper's definition "Proof size and arithmetic notation"), their
semantics, depth, size and substitution.

## Conventions

* `Formula V` has three constructors: a variable `var v`, a negation `neg A` and the unbounded
  fan-in threshold connective `thr j [A₁, …, A_m]`, the paper's `T_{m,j}(A₁, …, A_m)`: "at least
  `j` of the `m` arguments are true". The fan-in `m` is the length of the argument list (so there
  is no `m`/list mismatch), `m = 0` is allowed, and `j` is any natural number.
* Boundary cases are *the same connective*, not new constructors:
  conjunction is `thr m [A₁, …, A_m]`, disjunction is `thr 1 [A₁, …, A_m]`,
  `thr 0 As` is true for every `As` (the paper's `T_{m,j} = ⊤` for `j ≤ 0`; negative `j` do not
  exist here) and `thr j As` is false when `j > m` (the paper's `T_{m,j} = ⊥` for `j > m`).
  The constants are `top = thr 0 []` and `bot = thr 1 []`.
* A formula is a tree (an inductive term): no sharing of subformulas.
* **Depth**: `depth (var v) = 0`, `depth (neg A) = depth A + 1`,
  `depth (thr j As) = 1 + max (depth Aᵢ)` (`= 1` for `m = 0`). Every connective, *including
  negation*, counts. This is the most restrictive of the usual conventions (not counting
  negations, or counting alternations, gives a smaller number), so an upper bound on this depth
  is an upper bound on the others. A negative literal has depth `1`.
* **Size**: the number of symbol occurrences, where a variable is one symbol, `¬` is one symbol
  and a threshold connective `T_{m,j}` *together with its two indices* is one symbol:
  `size (var v) = 1`, `size (neg A) = size A + 1`, `size (thr j As) = 1 + Σ size Aᵢ`.
  Parentheses and commas are not counted (counting them changes the size by a constant factor
  only), and variable names and the indices `m`, `j` are not charged by their bit length.

## Implementation

`Formula` is a nested inductive type (through `List`). All functions on it are defined by
structural mutual recursion together with a companion function on lists of formulas
(`evalCount`, `depthList`, `sizeList`, `substList`), without well-founded recursion, so they
reduce in the kernel (`decide` and `rfl` work on closed terms). `depthList` (the maximal depth in
a list) and `sizeList` (the total size of a list) are used again for sequents; `evalCount` and
`substList` are rewritten by `simp` to `List.countP` and `List.map`.

The design (unbounded fan-in through `List`, depth and symbol size as functions, substitution)
follows the definition module `RefWPHP_PKFormula` of the bounded-depth calculus PK on Prove2Me
(Apache-2.0), with the connectives `and`/`or` replaced by the threshold connective and negation
as a constructor rather than a De Morgan dual.

The lemmas of this file are unfolding equations and basic facts about `depthList`/`sizeList`.
-/

namespace TC0SubExp

universe u v

/-- Formulas of PTK over a type `V` of propositional variables: variables, negation and the
threshold connective `thr j [A₁, …, A_m]` = `T_{m,j}(A₁, …, A_m)`, "at least `j` of the
`A₁, …, A_m` are true". -/
@[blueprint "def:formula"
  (statement := /-- The \emph{formulas of PTK} over a set $V$ of propositional variables are the
    trees built from the variables $v\in V$ by negation $\neg A$ and by the unbounded fan-in
    threshold connectives $T_{m,j}(A_1,\dots,A_m)$ ($m\ge0$, $j\ge0$), read as \emph{at least $j$ of
    $A_1,\dots,A_m$ are true}. In Lean the arguments form a list and the fan-in $m$ is the
    length of the list.
    Conjunction is $T_{m,m}$, disjunction is $T_{m,1}$, $T_{m,0}$ is true and $T_{m,j}$ with
    $j>m$ is false. -/)]
inductive Formula (V : Type u) : Type u
  /-- A propositional variable. -/
  | var : V → Formula V
  /-- Negation. -/
  | neg : Formula V → Formula V
  /-- The threshold connective: `thr j As` is true iff at least `j` of the formulas of the list
  `As` are true. -/
  | thr : ℕ → List (Formula V) → Formula V
  deriving Repr

namespace Formula

variable {V : Type u} {W : Type v}

instance : Inhabited (Formula V) := ⟨thr 0 []⟩

/-! ### Decidable equality -/

mutual
/-- Boolean equality test on formulas (structural recursion; see `Formula.beq_iff`). -/
@[blueprint "def:formula-beq"
  (statement := /-- A Boolean equality test on formulas, by recursion on the two trees. It is the
    implementation of the decidable equality of formulas. -/)]
def beq [DecidableEq V] : Formula V → Formula V → Bool
  | var v, var w => decide (v = w)
  | neg A, neg B => beq A B
  | thr j As, thr k Bs => decide (j = k) && beqList As Bs
  | _, _ => false
/-- Boolean equality test on lists of formulas. -/
@[blueprint "def:formula-beqlist"
  (statement := /-- The Boolean equality test on lists of formulas (companion of the test on
    formulas). -/)]
def beqList [DecidableEq V] : List (Formula V) → List (Formula V) → Bool
  | [], [] => true
  | A :: As, B :: Bs => beq A B && beqList As Bs
  | _, _ => false
end

mutual
@[blueprint "lem:formula-beq-iff"
  (statement := /-- The Boolean equality test on formulas returns true iff the two formulas are
    equal. -/)]
theorem beq_iff [DecidableEq V] : ∀ A B : Formula V, beq A B = true ↔ A = B
  | var v, B => by cases B <;> simp [beq]
  | neg A, B => by
    cases B with
    | neg B => simpa [beq] using beq_iff A B
    | _ => simp [beq]
  | thr j As, B => by
    cases B with
    | thr k Bs => simpa [beq] using fun _ => beqList_iff As Bs
    | _ => simp [beq]
@[blueprint "lem:formula-beqlist-iff"
  (statement := /-- The Boolean equality test on lists of formulas returns true iff the two lists
    are equal. -/)]
theorem beqList_iff [DecidableEq V] :
    ∀ As Bs : List (Formula V), beqList As Bs = true ↔ As = Bs
  | [], Bs => by cases Bs <;> simp [beqList]
  | A :: As, Bs => by
    cases Bs with
    | nil => simp [beqList]
    | cons B Bs => simp [beqList, beq_iff A B, beqList_iff As Bs]
end

instance [DecidableEq V] : DecidableEq (Formula V) := fun A B =>
  decidable_of_iff _ (beq_iff A B)

/-! ### Induction principle -/

mutual
/-- Structural induction on formulas: to prove a property of all formulas it suffices to prove
it for variables, for `neg A` given `A`, and for `thr j As` given all formulas of the list `As`.
This is the eliminator used by the `induction` tactic on formulas (the recursor generated for
the nested inductive type has a second motive for lists and is not usable directly). -/
@[elab_as_elim, induction_eliminator, blueprint "lem:formula-induction"
  (statement := /-- \emph{Induction on formulas.} A property holds for all formulas as soon as
    it holds for the variables, is preserved by negation, and holds for
    $T_{m,j}(A_1,\dots,A_m)$ whenever it holds for $A_1,\dots,A_m$. -/)]
theorem induction {motive : Formula V → Prop} (var : ∀ v, motive (var v))
    (neg : ∀ A, motive A → motive (neg A))
    (thr : ∀ j As, (∀ A ∈ As, motive A) → motive (thr j As)) : ∀ A, motive A
  | .var v => var v
  | .neg A => neg A (induction var neg thr A)
  | .thr j As => thr j As (induction_list var neg thr As)
/-- Companion of `Formula.induction` for lists of formulas. -/
@[blueprint "lem:formula-induction-list"
  (statement := /-- Companion of the induction principle: under the same three hypotheses the
    property holds for every entry of every list of formulas. -/)]
theorem induction_list {motive : Formula V → Prop} (var : ∀ v, motive (var v))
    (neg : ∀ A, motive A → motive (neg A))
    (thr : ∀ j As, (∀ A ∈ As, motive A) → motive (thr j As)) :
    ∀ As : List (Formula V), ∀ A ∈ As, motive A
  | [] => fun _ h => absurd h List.not_mem_nil
  | B :: Bs => fun A h =>
    (List.mem_cons.1 h).elim (fun hAB => hAB ▸ induction var neg thr B)
      (induction_list var neg thr Bs A)
end

/-! ### Semantics -/

mutual
/-- The truth value of a formula under an assignment `σ : V → Bool`: `thr j As` is true iff at
least `j` of the formulas in `As` are true. -/
@[blueprint "def:formula-eval"
  (statement := /-- The truth value of a formula under an assignment $\sigma\colon V\to\{0,1\}$:
    $\sigma(\neg A)=1-\sigma(A)$, and $\sigma(T_{m,j}(A_1,\dots,A_m))=1$ iff
    $j\le\#\{i:\sigma(A_i)=1\}$. -/)]
def eval (σ : V → Bool) : Formula V → Bool
  | var v => σ v
  | neg A => !(eval σ A)
  | thr j As => decide (j ≤ evalCount σ As)
/-- The number of formulas of a list that are true under `σ` (with multiplicity). `simp` rewrites
it to `List.countP`. -/
@[blueprint "def:formula-evalcount"
  (statement := /-- For a list $A_1,\dots,A_m$ of formulas and an assignment $\sigma$, the number
    $\#\{i:\sigma(A_i)=1\}$ of true entries (defined by recursion together with the truth
    value). -/)]
def evalCount (σ : V → Bool) : List (Formula V) → ℕ
  | [] => 0
  | A :: As => (eval σ A).toNat + evalCount σ As
end

/-! ### Depth and size -/

mutual
/-- The depth of a formula: variables have depth `0`, and every connective (negation and
threshold) adds one. -/
@[blueprint "def:formula-depth"
  (statement := /-- The \emph{depth} of a formula: $\mathrm{dp}(v)=0$,
    $\mathrm{dp}(\neg A)=\mathrm{dp}(A)+1$ and
    $\mathrm{dp}(T_{m,j}(A_1,\dots,A_m))=1+\max_i\mathrm{dp}(A_i)$ ($=1$ if $m=0$). Negations are
    counted, so this is at least the depth in any convention that counts only threshold
    connectives or alternations. -/)]
def depth : Formula V → ℕ
  | var _ => 0
  | neg A => depth A + 1
  | thr _ As => depthList As + 1
/-- The maximal depth of a formula in a list (`0` for the empty list). -/
@[blueprint "def:formula-depthlist"
  (statement := /-- The depth of a list of formulas is the maximum of the depths of its entries
    ($0$ for the empty list). -/)]
def depthList : List (Formula V) → ℕ
  | [] => 0
  | A :: As => max (depth A) (depthList As)
end

mutual
/-- The size of a formula: its number of symbols, where a variable, a negation sign and a
threshold connective `T_{m,j}` (with its indices) are one symbol each. -/
@[blueprint "def:formula-size"
  (statement := /-- The \emph{size} of a formula is its number of symbol occurrences as a tree:
    $|v|=1$, $|\neg A|=|A|+1$ and $|T_{m,j}(A_1,\dots,A_m)|=1+\sum_i|A_i|$. A threshold
    connective with its two indices is one symbol; every occurrence of a subformula is counted
    (no sharing). -/)]
def size : Formula V → ℕ
  | var _ => 1
  | neg A => size A + 1
  | thr _ As => sizeList As + 1
/-- The total size of a list of formulas. -/
@[blueprint "def:formula-sizelist"
  (statement := /-- The size of a list of formulas is the sum of the sizes of its entries. -/)]
def sizeList : List (Formula V) → ℕ
  | [] => 0
  | A :: As => size A + sizeList As
end

/-! ### Substitution -/

mutual
/-- Substitution of formulas for variables: `A.subst θ` replaces every occurrence of a variable
`v` in `A` by the formula `θ v`. -/
@[blueprint "def:formula-subst"
  (statement := /-- For $\theta\colon V\to\mathrm{Formula}(W)$, the \emph{substitution} $A\theta$
    replaces every occurrence of a variable $v$ in the formula $A$ by the formula $\theta(v)$;
    connectives and threshold indices are unchanged. -/)]
def subst (θ : V → Formula W) : Formula V → Formula W
  | var v => θ v
  | neg A => neg (subst θ A)
  | thr j As => thr j (substList θ As)
/-- Substitution applied to every formula of a list. `simp` rewrites it to `List.map`. -/
@[blueprint "def:formula-substlist"
  (statement := /-- Substitution applied to each entry of a list of formulas (companion of the
    substitution on formulas). -/)]
def substList (θ : V → Formula W) : List (Formula V) → List (Formula W)
  | [] => []
  | A :: As => subst θ A :: substList θ As
end

/-! ### Abbreviations -/

/-- Conjunction of a list of formulas: `T_{m,m}`. The empty conjunction is `thr 0 []` (true). -/
@[blueprint "def:formula-and"
  (statement := /-- Conjunction is the boundary case $j=m$ of the threshold connective:
    $\bigwedge(A_1,\dots,A_m):=T_{m,m}(A_1,\dots,A_m)$. -/)]
protected abbrev and (As : List (Formula V)) : Formula V := thr As.length As

/-- Disjunction of a list of formulas: `T_{m,1}`. The empty disjunction is `thr 1 []` (false). -/
@[blueprint "def:formula-or"
  (statement := /-- Disjunction is the boundary case $j=1$ of the threshold connective:
    $\bigvee(A_1,\dots,A_m):=T_{m,1}(A_1,\dots,A_m)$. -/)]
protected abbrev or (As : List (Formula V)) : Formula V := thr 1 As

/-- The constant true: `T_{0,0}()`, the empty conjunction. -/
@[blueprint "def:formula-top"
  (statement := /-- The constant $\top$ is $T_{0,0}()$ (the empty conjunction). More generally
    every $T_{m,0}(A_1,\dots,A_m)$ is true. -/)]
abbrev top : Formula V := thr 0 []

/-- The constant false: `T_{0,1}()`, the empty disjunction. -/
@[blueprint "def:formula-bot"
  (statement := /-- The constant $\bot$ is $T_{0,1}()$ (the empty disjunction). More generally
    every $T_{m,j}(A_1,\dots,A_m)$ with $j>m$ is false. -/)]
abbrev bot : Formula V := thr 1 []

/-- Exact count: `C_{m,j}(A) := T_{m,j}(A) ∧ ¬T_{m,j+1}(A)`, "exactly `j` of the arguments are
true". For `j > m` the first conjunct is false, so the formula is false outside `0 ≤ j ≤ m`. -/
@[blueprint "def:formula-exact"
  (statement := /-- \emph{Exact count} is the abbreviation
    $C_{m,j}(A_1,\dots,A_m):=T_{m,j}(A_1,\dots,A_m)\wedge\neg T_{m,j+1}(A_1,\dots,A_m)$
    (a binary conjunction, i.e. $T_{2,2}$). It is true iff exactly $j$ of the $A_i$ are true; in
    particular it is false for $j>m$, as the paper requires. It is not a new connective. -/)]
def exact (j : ℕ) (As : List (Formula V)) : Formula V :=
  Formula.and [thr j As, neg (thr (j + 1) As)]

/-- A literal as a formula: `(v, true)` is `var v` and `(v, false)` is `neg (var v)`. -/
@[blueprint "def:formula-oflit"
  (statement := /-- The literal $(v,b)$ as a formula: the variable $v$ if $b=1$ and $\neg v$ if
    $b=0$. -/)]
def ofLit : V × Bool → Formula V
  | (v, true) => var v
  | (v, false) => neg (var v)

/-- A clause (a list of literals) as the list of its literal formulas, in the same order. -/
@[blueprint "def:formula-ofclause"
  (statement := /-- A clause $(\ell_1,\dots,\ell_k)$ as the list of the formulas
    $\ell_1,\dots,\ell_k$, in the same order. -/)]
def ofClause (C : List (V × Bool)) : List (Formula V) := C.map ofLit

/-! ### Unfolding equations -/

@[simp, blueprint "lem:formula-evalcount"
  (statement := /-- The companion function of the truth value counts the true entries of a
    list: it equals $\#\{i:\sigma(A_i)=1\}$. -/)]
theorem evalCount_eq_countP (σ : V → Bool) (As : List (Formula V)) :
    evalCount σ As = As.countP (eval σ) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    rw [evalCount, ih, List.countP_cons]
    cases eval σ A <;> simp [Nat.add_comm]

@[simp, blueprint "lem:formula-eval-var"
  (statement := /-- $\sigma(v)$ is the value of the assignment at the variable $v$. -/)]
theorem eval_var (σ : V → Bool) (v : V) : eval σ (var v) = σ v := by
  rw [eval]

@[simp, blueprint "lem:formula-eval-neg"
  (statement := /-- $\sigma(\neg A)=1-\sigma(A)$. -/)]
theorem eval_neg (σ : V → Bool) (A : Formula V) : eval σ (neg A) = !(eval σ A) := by
  rw [eval]

@[simp, blueprint "lem:formula-eval-thr"
  (statement := /-- $\sigma(T_{m,j}(A_1,\dots,A_m))=1$ iff $j\le\#\{i:\sigma(A_i)=1\}$. -/)]
theorem eval_thr (σ : V → Bool) (j : ℕ) (As : List (Formula V)) :
    eval σ (thr j As) = decide (j ≤ As.countP (eval σ)) := by
  rw [eval, evalCount_eq_countP]

@[blueprint "lem:formula-eval-thr-iff"
  (statement := /-- $T_{m,j}(A_1,\dots,A_m)$ is true under $\sigma$ iff at least $j$ of the $A_i$
    are true under $\sigma$. -/)]
theorem eval_thr_eq_true_iff (σ : V → Bool) (j : ℕ) (As : List (Formula V)) :
    eval σ (thr j As) = true ↔ j ≤ As.countP (eval σ) := by
  simp

@[blueprint "lem:formula-eval-and"
  (statement := /-- A conjunction $T_{m,m}(A_1,\dots,A_m)$ is true under $\sigma$ iff every
    $A_i$ is. -/)]
theorem eval_and (σ : V → Bool) (As : List (Formula V)) :
    eval σ (Formula.and As) = As.all (eval σ) := by
  rw [eval_thr, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.all_eq_true]
  rw [← List.countP_eq_length]
  exact ⟨fun h => le_antisymm List.countP_le_length h, fun h => h.ge⟩

@[blueprint "lem:formula-eval-or"
  (statement := /-- A disjunction $T_{m,1}(A_1,\dots,A_m)$ is true under $\sigma$ iff some
    $A_i$ is. -/)]
theorem eval_or (σ : V → Bool) (As : List (Formula V)) :
    eval σ (Formula.or As) = As.any (eval σ) := by
  rw [eval_thr, Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.any_eq_true]
  exact List.countP_pos_iff

@[blueprint "lem:formula-eval-top"
  (statement := /-- $T_{m,0}(A_1,\dots,A_m)$ is true under every assignment; in particular
    $\top$ is. -/)]
theorem eval_thr_zero (σ : V → Bool) (As : List (Formula V)) : eval σ (thr 0 As) = true := by
  simp

@[blueprint "lem:formula-eval-bot"
  (statement := /-- $T_{m,j}(A_1,\dots,A_m)$ with $j>m$ is false under every assignment; in
    particular $\bot$ is. -/)]
theorem eval_thr_of_length_lt (σ : V → Bool) {j : ℕ} {As : List (Formula V)}
    (h : As.length < j) : eval σ (thr j As) = false := by
  have := List.countP_le_length (p := eval σ) (l := As)
  simp only [eval_thr, decide_eq_false_iff_not]
  omega

@[blueprint "lem:formula-eval-exact"
  (statement := /-- The exact-count formula $C_{m,j}(A_1,\dots,A_m)$ is true under $\sigma$ iff
    exactly $j$ of the $A_i$ are true under $\sigma$. -/)]
theorem eval_exact (σ : V → Bool) (j : ℕ) (As : List (Formula V)) :
    eval σ (exact j As) = decide (As.countP (eval σ) = j) := by
  rw [exact, eval_and, Bool.eq_iff_iff]
  simp only [List.all_cons, List.all_nil, eval_thr, eval_neg, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

@[simp, blueprint "lem:formula-eval-oflit"
  (statement := /-- The formula of the literal $(v,b)$ is true under $\sigma$ iff
    $\sigma(v)=b$. -/)]
theorem eval_ofLit (σ : V → Bool) (l : V × Bool) : eval σ (ofLit l) = (σ l.1 == l.2) := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [ofLit]

@[simp, blueprint "lem:formula-depth-var"
  (statement := /-- $\mathrm{dp}(v)=0$. -/)]
theorem depth_var (v : V) : depth (var v) = 0 := by
  rw [depth]

@[simp, blueprint "lem:formula-depth-neg"
  (statement := /-- $\mathrm{dp}(\neg A)=\mathrm{dp}(A)+1$. -/)]
theorem depth_neg (A : Formula V) : depth (neg A) = depth A + 1 := by
  rw [depth]

@[simp, blueprint "lem:formula-depth-thr"
  (statement := /-- $\mathrm{dp}(T_{m,j}(A_1,\dots,A_m))=\max_i\mathrm{dp}(A_i)+1$. -/)]
theorem depth_thr (j : ℕ) (As : List (Formula V)) : depth (thr j As) = depthList As + 1 := by
  rw [depth]

@[simp, blueprint "lem:formula-depthlist-nil"
  (statement := /-- The depth of the empty list of formulas is $0$. -/)]
theorem depthList_nil : depthList ([] : List (Formula V)) = 0 := by
  rw [depthList]

@[simp, blueprint "lem:formula-depthlist-cons"
  (statement := /-- The depth of the list $A,A_1,\dots,A_m$ is the maximum of $\mathrm{dp}(A)$
    and the depth of $A_1,\dots,A_m$. -/)]
theorem depthList_cons (A : Formula V) (As : List (Formula V)) :
    depthList (A :: As) = max (depth A) (depthList As) := by
  rw [depthList]

@[blueprint "lem:formula-depthlist-le-iff"
  (statement := /-- A list of formulas has depth at most $d$ iff each of its entries has. -/)]
theorem depthList_le_iff {As : List (Formula V)} {d : ℕ} :
    depthList As ≤ d ↔ ∀ A ∈ As, depth A ≤ d := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

@[blueprint "lem:formula-depth-le-depthlist"
  (statement := /-- The depth of an entry of a list of formulas is at most the depth of the
    list. -/)]
theorem depth_le_depthList {A : Formula V} {As : List (Formula V)} (h : A ∈ As) :
    depth A ≤ depthList As :=
  depthList_le_iff.1 le_rfl A h

@[simp, blueprint "lem:formula-depthlist-append"
  (statement := /-- The depth of a concatenation of two lists of formulas is the maximum of
    their depths. -/)]
theorem depthList_append (As Bs : List (Formula V)) :
    depthList (As ++ Bs) = max (depthList As) (depthList Bs) := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih, max_assoc]

@[blueprint "lem:formula-depthlist-mono"
  (statement := /-- If every formula of the list $\Gamma$ occurs in the list $\Gamma'$, then the
    depth of $\Gamma$ is at most the depth of $\Gamma'$. -/)]
theorem depthList_le_of_subset {As Bs : List (Formula V)} (h : As ⊆ Bs) :
    depthList As ≤ depthList Bs :=
  depthList_le_iff.2 fun _ hA => depth_le_depthList (h hA)

@[simp, blueprint "lem:formula-size-var"
  (statement := /-- $|v|=1$. -/)]
theorem size_var (v : V) : size (var v) = 1 := by
  rw [size]

@[simp, blueprint "lem:formula-size-neg"
  (statement := /-- $|\neg A|=|A|+1$. -/)]
theorem size_neg (A : Formula V) : size (neg A) = size A + 1 := by
  rw [size]

@[simp, blueprint "lem:formula-size-thr"
  (statement := /-- $|T_{m,j}(A_1,\dots,A_m)|=\sum_i|A_i|+1$. -/)]
theorem size_thr (j : ℕ) (As : List (Formula V)) : size (thr j As) = sizeList As + 1 := by
  rw [size]

@[simp, blueprint "lem:formula-sizelist-nil"
  (statement := /-- The size of the empty list of formulas is $0$. -/)]
theorem sizeList_nil : sizeList ([] : List (Formula V)) = 0 := by
  rw [sizeList]

@[simp, blueprint "lem:formula-sizelist-cons"
  (statement := /-- The size of the list $A,A_1,\dots,A_m$ is $|A|$ plus the size of
    $A_1,\dots,A_m$. -/)]
theorem sizeList_cons (A : Formula V) (As : List (Formula V)) :
    sizeList (A :: As) = size A + sizeList As := by
  rw [sizeList]

@[blueprint "lem:formula-sizelist-sum"
  (statement := /-- The size of a list of formulas is the sum of the sizes of its entries. -/)]
theorem sizeList_eq_sum (As : List (Formula V)) : sizeList As = (As.map size).sum := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih]

@[simp, blueprint "lem:formula-sizelist-append"
  (statement := /-- The size of a concatenation of two lists of formulas is the sum of their
    sizes. -/)]
theorem sizeList_append (As Bs : List (Formula V)) :
    sizeList (As ++ Bs) = sizeList As + sizeList Bs := by
  induction As with
  | nil => simp
  | cons A As ih => simp [ih, Nat.add_assoc]

@[blueprint "lem:formula-size-pos"
  (statement := /-- Every formula has size at least $1$. -/)]
theorem size_pos (A : Formula V) : 0 < size A := by
  cases A <;> simp

@[blueprint "lem:formula-size-le-sizelist"
  (statement := /-- The size of an entry of a list of formulas is at most the size of the
    list. -/)]
theorem size_le_sizeList {A : Formula V} {As : List (Formula V)} (h : A ∈ As) :
    size A ≤ sizeList As := by
  rw [sizeList_eq_sum]
  exact List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

@[blueprint "lem:formula-length-le-sizelist"
  (statement := /-- A list of $m$ formulas has size at least $m$. -/)]
theorem length_le_sizeList (As : List (Formula V)) : As.length ≤ sizeList As := by
  induction As with
  | nil => simp
  | cons A As ih =>
    have := size_pos A
    simp only [List.length_cons, sizeList_cons]
    omega

@[simp, blueprint "lem:formula-substlist"
  (statement := /-- The companion function of substitution applies the substitution to each
    entry of the list. -/)]
theorem substList_eq_map (θ : V → Formula W) (As : List (Formula V)) :
    substList θ As = As.map (subst θ) := by
  induction As with
  | nil => rfl
  | cons A As ih => rw [substList, ih, List.map_cons]

@[simp, blueprint "lem:formula-subst-var"
  (statement := /-- $v\theta=\theta(v)$. -/)]
theorem subst_var (θ : V → Formula W) (v : V) : subst θ (var v) = θ v := by
  rw [subst]

@[simp, blueprint "lem:formula-subst-neg"
  (statement := /-- $(\neg A)\theta=\neg(A\theta)$. -/)]
theorem subst_neg (θ : V → Formula W) (A : Formula V) :
    subst θ (neg A) = neg (subst θ A) := by
  rw [subst]

@[simp, blueprint "lem:formula-subst-thr"
  (statement := /-- $T_{m,j}(A_1,\dots,A_m)\theta=T_{m,j}(A_1\theta,\dots,A_m\theta)$. -/)]
theorem subst_thr (θ : V → Formula W) (j : ℕ) (As : List (Formula V)) :
    subst θ (thr j As) = thr j (As.map (subst θ)) := by
  rw [subst, substList_eq_map]

end Formula

end TC0SubExp
