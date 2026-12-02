import Mathlib
import Architect

/-!
# CNF formulas

Definition module: literals, clauses and CNFs on `n` declared variables, their semantics,
and the size parameters that appear in the main theorem (`thm:main` of the paper): width,
number of occurrences of a variable, encoding length.

## Conventions

* A literal on the variables `x₀, …, x_{n-1}` is a pair `(i, b) : Fin n × Bool`: it is `xᵢ` if
  `b = true` and `¬xᵢ` if `b = false`. A clause is a **list** of literals (their disjunction), a
  CNF is a **list** of clauses (their conjunction). Nothing is assumed about these lists: a clause
  may be empty (then it is false), may repeat a literal and may contain both `xᵢ` and `¬xᵢ`; a CNF
  may be empty (then it is true) and may repeat a clause. `n` is the number of *declared*
  variables; a variable need not occur.
* The width of a CNF is the maximal length of a clause (as a list, so repeated literals count).
* `CNF.occ F i` is the number of clauses (with multiplicity as list entries) in which the variable
  `i` occurs, positively or negatively; a clause that mentions `i` several times is counted once.
  `CNF.maxOcc F` is the maximum over the declared variables.
* `CNF.encLength F = n + (number of clauses) + (number of literal occurrences)`. The paper's
  `|F|` is the length of an unspecified encoding and only matters up to a polynomial (the bounds
  contain it through a factor `poly(|F|)`); a binary encoding with variable indices written in
  binary is longer than `encLength F` by a factor `O(log n)` at most.

The representation `CNF n := List (List (Fin n × Bool))` and the form of `Satisfiable` follow the
trusted statement file `MainResults.lean` of the public ETH formalization
(`anthropics/formal-math`, folder `eth/`, Apache-2.0); unlike there, clauses may be repeated
(the bounds of this project contain a factor `poly(|F|)`, so no `Nodup` hypothesis is needed).

The lemmas of this file are the unfolding equations of the definitions (and nothing else).
-/

namespace TC0SubExp

/-- A literal on the variables `x₀, …, x_{n-1}`: `(i, true)` is `xᵢ`, `(i, false)` is `¬xᵢ`. -/
@[blueprint "def:cnf-lit"
  (statement := /-- A \emph{literal} on the variables $x_0,\dots,x_{n-1}$ is a pair
    $(i,b)\in\{0,\dots,n-1\}\times\{0,1\}$: it stands for $x_i$ if $b=1$ and for $\neg x_i$ if
    $b=0$. -/)]
abbrev Lit (n : ℕ) : Type := Fin n × Bool

/-- A clause: a list of literals, read as their disjunction. The empty clause is false. -/
@[blueprint "def:cnf-clause"
  (statement := /-- A \emph{clause} on $n$ variables is a finite list of literals, read as their
    disjunction. The list may be empty (the empty clause is false) and may contain repeated or
    complementary literals. -/)]
abbrev Clause (n : ℕ) : Type := List (Lit n)

/-- A CNF on `n` declared variables: a list of clauses, read as their conjunction. -/
@[blueprint "def:cnf"
  (statement := /-- A \emph{CNF} $F$ on $n$ declared variables is a finite list of clauses on
    $x_0,\dots,x_{n-1}$, read as their conjunction. Clauses may be repeated, and a declared
    variable need not occur. -/)]
abbrev CNF (n : ℕ) : Type := List (Clause n)

variable {n : ℕ}

/-! ### Semantics -/

/-- The truth value of a literal under an assignment: `(i, b)` is true iff `σ i = b`. -/
@[blueprint "def:cnf-lit-eval"
  (statement := /-- The literal $(i,b)$ is true under an assignment
    $\sigma\colon\{0,\dots,n-1\}\to\{0,1\}$ if and only if $\sigma(i)=b$. -/)]
def Lit.eval (σ : Fin n → Bool) (l : Lit n) : Bool := σ l.1 == l.2

/-- The truth value of a clause: some literal is true. -/
@[blueprint "def:cnf-clause-eval"
  (statement := /-- A clause is true under $\sigma$ if and only if one of its literals is. -/)]
def Clause.eval (σ : Fin n → Bool) (C : Clause n) : Bool := C.any (Lit.eval σ)

/-- The truth value of a CNF: every clause is true. -/
@[blueprint "def:cnf-eval"
  (statement := /-- A CNF is true under $\sigma$ if and only if each of its clauses is. -/)]
def CNF.eval (σ : Fin n → Bool) (F : CNF n) : Bool := F.all (Clause.eval σ)

/-- A CNF is satisfiable if some assignment of its declared variables makes it true. -/
@[blueprint "def:cnf-satisfiable"
  (statement := /-- A CNF $F$ on $n$ declared variables is \emph{satisfiable} if some assignment
    $\sigma\colon\{0,\dots,n-1\}\to\{0,1\}$ makes every clause of $F$ true. -/)]
def CNF.Satisfiable (F : CNF n) : Prop := ∃ σ : Fin n → Bool, F.eval σ = true

/-! ### Size parameters -/

/-- The width of a clause: its length as a list (repeated literals count). -/
@[blueprint "def:cnf-clause-width"
  (statement := /-- The \emph{width} of a clause is its number of literals (its length as a
    list). -/)]
def Clause.width (C : Clause n) : ℕ := C.length

/-- The width of a CNF: the maximal width of a clause (`0` for the empty CNF). -/
@[blueprint "def:cnf-width"
  (statement := /-- The \emph{width} of a CNF is the maximum of the widths of its clauses ($0$
    for the CNF without clauses). -/)]
def CNF.width (F : CNF n) : ℕ := (F.map Clause.width).foldr max 0

/-- The number of declared variables. -/
@[blueprint "def:cnf-numvars"
  (statement := /-- The number of declared variables of a CNF on $x_0,\dots,x_{n-1}$ is $n$. -/)]
def CNF.numVars (_F : CNF n) : ℕ := n

/-- The number of clauses (with repetitions). -/
@[blueprint "def:cnf-numclauses"
  (statement := /-- The number of clauses of a CNF is its length as a list of clauses. -/)]
def CNF.numClauses (F : CNF n) : ℕ := F.length

/-- The number of literal occurrences: the sum of the widths of the clauses. -/
@[blueprint "def:cnf-numlits"
  (statement := /-- The number of literal occurrences of a CNF is the sum of the widths of its
    clauses. -/)]
def CNF.numLits (F : CNF n) : ℕ := (F.map Clause.width).sum

/-- The encoding length `|F|` of a CNF: declared variables + clauses + literal occurrences.
It is the length of an encoding with one symbol per variable declaration, per clause separator
and per literal; only its value up to a polynomial matters. -/
@[blueprint "def:cnf-enclength"
  (statement := /-- The \emph{encoding length} of a CNF $F$ on $n$ declared variables with clauses
    $C_1,\dots,C_m$ is $|F| := n + m + \sum_{i=1}^m |C_i|$, where $|C_i|$ is the width of $C_i$.
    (The paper does not fix an encoding; its bounds contain $|F|$ only through a factor
    $\mathrm{poly}(|F|)$.) -/)]
def CNF.encLength (F : CNF n) : ℕ := F.numVars + F.numClauses + F.numLits

/-- `C.mentions i`: the variable `i` occurs in the clause `C`, positively or negatively. -/
@[blueprint "def:cnf-mentions"
  (statement := /-- A clause \emph{mentions} the variable $x_i$ if it contains $x_i$ or
    $\neg x_i$. -/)]
def Clause.mentions (C : Clause n) (i : Fin n) : Bool := C.any fun l => l.1 == i

/-- The number of clauses of `F` in which the variable `i` occurs (in either polarity). -/
@[blueprint "def:cnf-occ"
  (statement := /-- The number of occurrences $\mathrm{occ}_F(i)$ of the variable $x_i$ in a CNF
    $F$ is the number of clauses of $F$ (counted with their multiplicity in the list) that mention
    $x_i$, in either polarity. -/)]
def CNF.occ (F : CNF n) (i : Fin n) : ℕ := F.countP fun C => C.mentions i

/-- The maximal number of clauses in which a declared variable occurs (`0` if `n = 0`). -/
@[blueprint "def:cnf-maxocc"
  (statement := /-- The \emph{occurrence number} of a CNF $F$ on $n$ declared variables is
    $\max_{i<n}\mathrm{occ}_F(i)$ ($0$ if $n=0$). The occurrence bound $\Delta$ of the main
    theorem is the hypothesis that this number is at most $\Delta$. -/)]
def CNF.maxOcc (F : CNF n) : ℕ := Finset.univ.sup F.occ

/-! ### Unfolding equations -/

@[simp, blueprint "lem:cnf-lit-eval-mk"
  (statement := /-- The literal $(i,b)$ is true under $\sigma$ iff $\sigma(i)=b$ (unfolding
    equation). -/)]
theorem Lit.eval_mk (σ : Fin n → Bool) (i : Fin n) (b : Bool) :
    Lit.eval σ (i, b) = (σ i == b) := rfl

@[blueprint "lem:cnf-lit-eval-iff"
  (statement := /-- A literal $\ell=(i,b)$ is true under $\sigma$ iff $\sigma(i)=b$. -/)]
theorem Lit.eval_eq_true_iff (σ : Fin n → Bool) (l : Lit n) :
    Lit.eval σ l = true ↔ σ l.1 = l.2 := by
  simp [Lit.eval]

@[blueprint "lem:cnf-clause-eval-iff"
  (statement := /-- A clause $C$ is true under $\sigma$ iff there is a literal $(i,b)$ of $C$
    with $\sigma(i)=b$. -/)]
theorem Clause.eval_eq_true_iff (σ : Fin n → Bool) (C : Clause n) :
    C.eval σ = true ↔ ∃ l ∈ C, σ l.1 = l.2 := by
  simp [Clause.eval, Lit.eval]

@[blueprint "lem:cnf-eval-iff"
  (statement := /-- A CNF $F$ is true under $\sigma$ iff every clause of $F$ contains a literal
    $(i,b)$ with $\sigma(i)=b$. -/)]
theorem CNF.eval_eq_true_iff (σ : Fin n → Bool) (F : CNF n) :
    F.eval σ = true ↔ ∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2 := by
  simp [CNF.eval, Clause.eval, Lit.eval]

@[blueprint "lem:cnf-satisfiable-iff"
  (statement := /-- A CNF $F$ on $n$ declared variables is satisfiable iff there is an assignment
    $\sigma$ such that every clause of $F$ contains a literal $(i,b)$ with $\sigma(i)=b$. -/)]
theorem CNF.satisfiable_iff (F : CNF n) :
    F.Satisfiable ↔ ∃ σ : Fin n → Bool, ∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2 := by
  simp [CNF.Satisfiable, CNF.eval_eq_true_iff]

@[blueprint "lem:cnf-width-le-iff"
  (statement := /-- A CNF has width at most $k$ iff each of its clauses has at most $k$
    literals. -/)]
theorem CNF.width_le_iff (F : CNF n) (k : ℕ) :
    F.width ≤ k ↔ ∀ C ∈ F, C.length ≤ k := by
  induction F with
  | nil => simp [CNF.width]
  | cons C F ih =>
    have h : CNF.width (C :: F) = max C.length (CNF.width F) := rfl
    rw [h, max_le_iff, ih]
    simp

@[blueprint "lem:cnf-maxocc-le-iff"
  (statement := /-- The occurrence number of $F$ is at most $\Delta$ iff every declared variable
    is mentioned in at most $\Delta$ clauses of $F$. -/)]
theorem CNF.maxOcc_le_iff (F : CNF n) (Δ : ℕ) :
    F.maxOcc ≤ Δ ↔ ∀ i : Fin n, F.occ i ≤ Δ := by
  simp [CNF.maxOcc, Finset.sup_le_iff]

@[blueprint "lem:cnf-enclength-eq"
  (statement := /-- For a CNF $F$ on $n$ declared variables with clauses $C_1,\dots,C_m$,
    $|F| = n + m + \sum_i |C_i|$ (unfolding equation). -/)]
theorem CNF.encLength_eq (F : CNF n) :
    F.encLength = n + F.length + (F.map List.length).sum := rfl

end TC0SubExp
