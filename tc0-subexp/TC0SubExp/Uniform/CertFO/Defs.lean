import TC0SubExp.Cert.Encoding
import TC0SubExp.Certified.Defs

/-!
# A first-order form of the certified calculus: definitions

The calculus of certified integer identities (`TC0SubExp.Cert`) carries the table of a table
term as a function `List Bool → ℤ`. Such an expression is not finite data: the type has no
injective code and no decidable equality, and no machine can read a certificate. This module
defines a twin of the calculus in which every table is the **list of its values**, in the order
of `Cert.assignments q` (the order in which the encoding `Cert.tabBit` of the compile theorem
enumerates the assignments).

* `CertFO.tabFun q vals`: the function of a list of values (only the first `2 ^ q` values
  count; missing values are `0`); `CertFO.tabulate q f`: the list of the values of a function.
* `CertFO.FExpr V`, `FAtom V`, `FJudgement V`: the twins of `Cert.Expr`, `Cert.Atom`,
  `Cert.Judgement`, with decidable equality, with the translations `FExpr.toExpr`,
  `FAtom.toAtom`, `FJudgement.toJ`, and with **computable** twins of the functions of the
  calculus (`eval`, `width`, `size`, `opDepth`, `vars`, `restrict`; `holds`, `weight`, `depth`).
* `CertFO.FAxiom V`: the 24 kinds of axioms as raw data (no proof is a field); the side
  conditions are the Boolean `FAxiom.ok` (for a truth-table axiom: the variables lie in the
  list, and the judgement holds under each of the `2 ^ q` assignments of the list).
* `CertFO.FDerives H c s J`: the six rules for the twins.
* `CertFO.FProof V`: a derivation as a tree (finite data), with its conclusion, cost and depth
  as functions and the Boolean `FProof.check`.

The theorems are in `TC0SubExp.Uniform.CertFO.Basic` (the translation preserves everything),
`…CertFO.Derives` (derivations translate with the same cost and depth; the compile theorem) and
`…CertFO.Back` (every expression of the library has a first-order form).
-/

namespace TC0SubExp

namespace CertFO

open Cert

universe u

/-! ### Tables as lists of values -/

/-- The table function of a list of values on `q` variables: the value at `a` is the entry at
the position of `a` in `Cert.assignments q`. Only the first `2 ^ q` entries count, a missing
entry is `0`; a list `a` longer than `q` is cut, at a shorter one the value is `0`. -/
@[blueprint "uni:certfo-tabfun"
  (statement := /-- For $q\in\mathbb N$ and a list of integers $(z_0,z_1,\dots)$, the
    \emph{table function} $\{0,1\}^q\to\mathbb Z$ maps the $i$-th assignment $a^{(i)}$ of the
    fixed enumeration of $\{0,1\}^q$ (the one used by the encoding of table terms) to $z_i$,
    for $i<2^q$; a missing entry is $0$ and entries from $2^q$ on are ignored. -/)]
def tabFun (q : ℕ) (vals : List ℤ) (a : List Bool) : ℤ :=
  (vals.take (2 ^ q)).getD ((Cert.assignments q).idxOf (a.take q)) 0

/-- The list of the `2 ^ q` values of a function on the assignments of `q` variables. -/
@[blueprint "uni:certfo-tabulate"
  (statement := /-- The \emph{tabulation} of $f\colon\{0,1\}^q\to\mathbb Z$ is the list
    $(f(a^{(0)}),\dots,f(a^{(2^q-1)}))$ of its values. -/)]
def tabulate (q : ℕ) (f : List Bool → ℤ) : List ℤ := (Cert.assignments q).map f

/-- The largest entry of a list of natural numbers (`0` for the empty list). -/
def listMax (l : List ℕ) : ℕ := l.foldr max 0

/-- The width of a table given by its list of values: the largest number of binary digits of
one of the first `2 ^ q` entries. -/
@[blueprint "uni:certfo-tabwidth"
  (statement := /-- The \emph{width} of a list of values on $q$ variables: the largest number
    of binary digits of $|z_i|$, $i<2^q$. It is the width of its table function. -/)]
def tabWidthL (q : ℕ) (vals : List ℤ) : ℕ :=
  listMax ((vals.take (2 ^ q)).map fun z => z.natAbs.size)

/-! ### Expressions -/

/-- First-order integer expressions: as `Cert.Expr`, with the table of a table term given by
the list of its values. -/
@[blueprint "uni:certfo-expr"
  (statement := /-- The \emph{first-order integer expressions} over $V$ are the integer
    expressions of the certified calculus in which the table of every table term
    $\mathrm{Tab}(x_1,\dots,x_q)$ is given by the list of its values (finite data). -/)]
inductive FExpr (V : Type u) : Type u
  /-- The integer constant `c`. -/
  | const (c : ℤ)
  /-- The table term on the variables `xs` with the list `vals` of values. -/
  | tab (xs : List V) (vals : List ℤ)
  /-- The negative `-a`. -/
  | neg (a : FExpr V)
  /-- The binary sum `a + b`. -/
  | add (a b : FExpr V)
  /-- The binary product `a * b`. -/
  | mul (a b : FExpr V)
  /-- The iterated sum of a list. -/
  | sum (es : List (FExpr V))
  /-- The iterated product of a list. -/
  | prod (es : List (FExpr V))

namespace FExpr

variable {V : Type u}

instance : Inhabited (FExpr V) := ⟨const 0⟩

mutual
/-- The expression of the certified calculus of a first-order expression. -/
@[blueprint "uni:certfo-toexpr"
  (statement := /-- The \emph{translation} of a first-order expression to an expression of
    the certified calculus: every list of values is replaced by its table function; nothing
    else changes. -/)]
def toExpr : FExpr V → Expr V
  | const c => .const c
  | tab xs vals => .tab xs (tabFun xs.length vals)
  | neg a => .neg (toExpr a)
  | add a b => .add (toExpr a) (toExpr b)
  | mul a b => .mul (toExpr a) (toExpr b)
  | sum es => .sum (toExprList es)
  | prod es => .prod (toExprList es)
/-- The translation of a list of expressions (`es.map toExpr`). -/
def toExprList : List (FExpr V) → List (Expr V)
  | [] => []
  | e :: es => toExpr e :: toExprList es
end

mutual
/-- The value of a first-order expression under an assignment (computable). -/
@[blueprint "uni:certfo-eval"
  (statement := /-- The value of a first-order expression under an assignment $\sigma$; a
    table term has the value of its table function at $(\sigma x_1,\dots,\sigma x_q)$. -/)]
def eval (σ : V → Bool) : FExpr V → ℤ
  | const c => c
  | tab xs vals => tabFun xs.length vals (xs.map σ)
  | neg a => -(eval σ a)
  | add a b => eval σ a + eval σ b
  | mul a b => eval σ a * eval σ b
  | sum es => (evalList σ es).sum
  | prod es => (evalList σ es).prod
/-- The list of the values of a list of expressions. -/
def evalList (σ : V → Bool) : List (FExpr V) → List ℤ
  | [] => []
  | e :: es => eval σ e :: evalList σ es
end

mutual
/-- The width of a first-order expression (as `Cert.Expr.width`). -/
@[blueprint "uni:certfo-width"
  (statement := /-- The width of a first-order expression: the recursion of the width of the
    certified calculus, with the width of a list of values for a table term. -/)]
def width : FExpr V → ℕ
  | const c => max 1 c.natAbs.size
  | tab xs vals => max 1 (tabWidthL xs.length vals)
  | neg a => width a
  | add a b => max (width a) (width b) + 1
  | mul a b => 2 * max (width a) (width b)
  | sum es => widthList es + Nat.clog 2 (es.length + 1)
  | prod es => es.length * widthList es + 1
/-- The common operand width of a list. -/
def widthList : List (FExpr V) → ℕ
  | [] => 1
  | e :: es => max (width e) (widthList es)
end

mutual
/-- The size of a first-order expression (as `Cert.Expr.size`: a table term on `q` variables is
charged `2 ^ q` entries of its width). -/
@[blueprint "uni:certfo-size"
  (statement := /-- The size of a first-order expression: the recursion of the size of the
    certified calculus; a table term on $q$ variables with the list of values $\mathbf z$ has
    size $2^q(w(\mathbf z)+2)$. -/)]
def size : FExpr V → ℕ
  | const c => c.natAbs.size + 2
  | tab xs vals => 2 ^ xs.length * (tabWidthL xs.length vals + 2)
  | neg a => size a + 1
  | add a b => size a + size b + 1
  | mul a b => size a + size b + 1
  | sum es => sizeList es + 1
  | prod es => sizeList es + 1
/-- The total size of a list of expressions. -/
def sizeList : List (FExpr V) → ℕ
  | [] => 0
  | e :: es => size e + sizeList es
end

mutual
/-- The operation depth of a first-order expression (as `Cert.Expr.opDepth`). -/
@[blueprint "uni:certfo-opdepth"
  (statement := /-- The operation depth of a first-order expression: the nesting depth of
    $-$, $+$, $\cdot$, $\sum$, $\prod$. -/)]
def opDepth : FExpr V → ℕ
  | const _ => 0
  | tab _ _ => 0
  | neg a => opDepth a + 1
  | add a b => max (opDepth a) (opDepth b) + 1
  | mul a b => max (opDepth a) (opDepth b) + 1
  | sum es => opDepthList es + 1
  | prod es => opDepthList es + 1
/-- The largest operation depth in a list of expressions. -/
def opDepthList : List (FExpr V) → ℕ
  | [] => 0
  | e :: es => max (opDepth e) (opDepthList es)
end

mutual
/-- The variable occurrences of a first-order expression (as `Cert.Expr.vars`). -/
@[blueprint "uni:certfo-vars"
  (statement := /-- The list of the variable occurrences of a first-order expression: the
    concatenation of the variable lists of its table terms. -/)]
def vars : FExpr V → List V
  | const _ => []
  | tab xs _ => xs
  | neg a => vars a
  | add a b => vars a ++ vars b
  | mul a b => vars a ++ vars b
  | sum es => varsList es
  | prod es => varsList es
/-- The variable occurrences of a list of expressions. -/
def varsList : List (FExpr V) → List V
  | [] => []
  | e :: es => vars e ++ varsList es
end

mutual
/-- Restriction of a first-order expression by a partial assignment: every list of values is
replaced by the tabulation of the restricted table, on the same variables. -/
@[blueprint "uni:certfo-restrict"
  (statement := /-- The \emph{restriction} $e^\rho$ of a first-order expression: the list of
    values of every table term on $\mathbf x$ is replaced by the tabulation of
    $a\mapsto f(a[\rho])$, $f$ its table function. It commutes with the translation. -/)]
def restrict (ρ : V → Option Bool) : FExpr V → FExpr V
  | const c => const c
  | tab xs vals =>
    tab xs (tabulate xs.length fun a => tabFun xs.length vals (Expr.overrideList ρ xs a))
  | neg a => neg (restrict ρ a)
  | add a b => add (restrict ρ a) (restrict ρ b)
  | mul a b => mul (restrict ρ a) (restrict ρ b)
  | sum es => sum (restrictList ρ es)
  | prod es => prod (restrictList ρ es)
/-- Restriction of a list of expressions, entry by entry. -/
def restrictList (ρ : V → Option Bool) : List (FExpr V) → List (FExpr V)
  | [] => []
  | e :: es => restrict ρ e :: restrictList ρ es
end

mutual
/-- The number of symbols of a first-order expression as a word: one per operation and per
variable occurrence, the binary digits and two more for every integer that is written. -/
@[blueprint "uni:certfo-len"
  (statement := /-- The \emph{length} of a first-order expression as a word: $1$ for every
    operation symbol and every variable occurrence, and $\beta(|z|)+2$ for every integer $z$
    that is written (a constant, or an entry of a list of values; $\beta$ is the number of
    binary digits). -/)]
def len : FExpr V → ℕ
  | const c => c.natAbs.size + 2
  | tab xs vals => 1 + xs.length + (vals.map fun z => z.natAbs.size + 2).sum
  | neg a => len a + 1
  | add a b => len a + len b + 1
  | mul a b => len a + len b + 1
  | sum es => lenList es + 1
  | prod es => lenList es + 1
/-- The total length of a list of expressions. -/
def lenList : List (FExpr V) → ℕ
  | [] => 0
  | e :: es => len e + lenList es
end

mutual
/-- No list of values is longer than its table: `|vals| ≤ 2 ^ q` at every table term. -/
@[blueprint "uni:certfo-trimmed"
  (statement := /-- A first-order expression is \emph{trimmed} if the list of values of every
    table term on $q$ variables has at most $2^q$ entries. -/)]
def trimmed : FExpr V → Bool
  | const _ => true
  | tab xs vals => decide (vals.length ≤ 2 ^ xs.length)
  | neg a => trimmed a
  | add a b => trimmed a && trimmed b
  | mul a b => trimmed a && trimmed b
  | sum es => trimmedList es
  | prod es => trimmedList es
/-- Every expression of the list is trimmed. -/
def trimmedList : List (FExpr V) → Bool
  | [] => true
  | e :: es => trimmed e && trimmedList es
end

/-! #### Structural induction and decidable equality -/

mutual
/-- Structural induction on first-order expressions (as `Cert.Expr.induction`). -/
@[elab_as_elim, induction_eliminator]
theorem induction {motive : FExpr V → Prop} (const : ∀ c, motive (const c))
    (tab : ∀ xs vals, motive (tab xs vals)) (neg : ∀ a, motive a → motive (neg a))
    (add : ∀ a b, motive a → motive b → motive (add a b))
    (mul : ∀ a b, motive a → motive b → motive (mul a b))
    (sum : ∀ es, (∀ e ∈ es, motive e) → motive (sum es))
    (prod : ∀ es, (∀ e ∈ es, motive e) → motive (prod es)) : ∀ e, motive e
  | .const c => const c
  | .tab xs vals => tab xs vals
  | .neg a => neg a (induction const tab neg add mul sum prod a)
  | .add a b => add a b (induction const tab neg add mul sum prod a)
      (induction const tab neg add mul sum prod b)
  | .mul a b => mul a b (induction const tab neg add mul sum prod a)
      (induction const tab neg add mul sum prod b)
  | .sum es => sum es (induction_list const tab neg add mul sum prod es)
  | .prod es => prod es (induction_list const tab neg add mul sum prod es)
/-- Companion of `FExpr.induction` for lists of expressions. -/
theorem induction_list {motive : FExpr V → Prop} (const : ∀ c, motive (const c))
    (tab : ∀ xs vals, motive (tab xs vals)) (neg : ∀ a, motive a → motive (neg a))
    (add : ∀ a b, motive a → motive b → motive (add a b))
    (mul : ∀ a b, motive a → motive b → motive (mul a b))
    (sum : ∀ es, (∀ e ∈ es, motive e) → motive (sum es))
    (prod : ∀ es, (∀ e ∈ es, motive e) → motive (prod es)) :
    ∀ es : List (FExpr V), ∀ e ∈ es, motive e
  | [] => fun _ h => absurd h List.not_mem_nil
  | e' :: es => fun e h =>
    (List.mem_cons.1 h).elim
      (fun he => he ▸ induction const tab neg add mul sum prod e')
      (induction_list const tab neg add mul sum prod es e)
end

mutual
/-- Boolean equality of first-order expressions. -/
def beq [DecidableEq V] : FExpr V → FExpr V → Bool
  | const c, const c' => decide (c = c')
  | tab xs vals, tab xs' vals' => decide (xs = xs') && decide (vals = vals')
  | neg a, neg a' => beq a a'
  | add a b, add a' b' => beq a a' && beq b b'
  | mul a b, mul a' b' => beq a a' && beq b b'
  | sum es, sum es' => beqList es es'
  | prod es, prod es' => beqList es es'
  | _, _ => false
/-- Boolean equality of lists of first-order expressions. -/
def beqList [DecidableEq V] : List (FExpr V) → List (FExpr V) → Bool
  | [], [] => true
  | e :: es, e' :: es' => beq e e' && beqList es es'
  | _, _ => false
end

theorem beqList_iff [DecidableEq V] {es : List (FExpr V)}
    (h : ∀ e ∈ es, ∀ e', beq e e' = true ↔ e = e') :
    ∀ es', beqList es es' = true ↔ es = es' := by
  induction es with
  | nil => intro es'; cases es' <;> simp [beqList]
  | cons e es ih =>
    intro es'
    cases es' with
    | nil => simp [beqList]
    | cons e' es' =>
      simp [beqList, h e List.mem_cons_self, ih fun e he => h e (List.mem_cons_of_mem _ he)]

theorem beq_iff [DecidableEq V] (e : FExpr V) : ∀ e', beq e e' = true ↔ e = e' := by
  induction e with
  | const c => intro e'; cases e' <;> simp [beq]
  | tab xs vals => intro e'; cases e' <;> simp [beq]
  | neg a ih => intro e'; cases e' <;> simp [beq, ih]
  | add a b iha ihb => intro e'; cases e' <;> simp [beq, iha, ihb]
  | mul a b iha ihb => intro e'; cases e' <;> simp [beq, iha, ihb]
  | sum es ih => intro e'; cases e' <;> simp [beq, beqList_iff ih]
  | prod es ih => intro e'; cases e' <;> simp [beq, beqList_iff ih]

/-- Equality of first-order expressions is decidable (it is not for `Cert.Expr`). -/
instance [DecidableEq V] : DecidableEq (FExpr V) := fun e e' =>
  decidable_of_iff _ (beq_iff e e')

end FExpr

/-! ### Atoms and judgements -/

/-- First-order atoms: a literal, an equality, a nonnegativity statement. -/
@[blueprint "uni:certfo-atom"
  (statement := /-- The \emph{first-order atoms}: a literal $v=b$, an equality $a=b$ of two
    first-order expressions, or $0\le a$. -/)]
inductive FAtom (V : Type u) : Type u
  /-- The literal "`σ v = b`". -/
  | lit (v : V) (b : Bool)
  /-- The equality `a = b`. -/
  | eq (a b : FExpr V)
  /-- `0 ≤ a`. -/
  | nonneg (a : FExpr V)
  deriving DecidableEq

namespace FAtom

variable {V : Type u}

/-- The atom of the certified calculus of a first-order atom. -/
@[blueprint "uni:certfo-toatom"
  (statement := /-- The translation of a first-order atom: its expressions are
    translated. -/)]
def toAtom : FAtom V → Atom V
  | lit v b => .lit v b
  | eq a b => .eq a.toExpr b.toExpr
  | nonneg a => .nonneg a.toExpr

/-- Truth of a first-order atom under an assignment, as a Boolean. -/
@[blueprint "uni:certfo-atom-holds"
  (statement := /-- The truth value of a first-order atom under an assignment (computed from
    the values of its expressions). -/)]
def holds (σ : V → Bool) : FAtom V → Bool
  | lit v b => σ v == b
  | eq a b => decide (a.eval σ = b.eval σ)
  | nonneg a => decide (0 ≤ a.eval σ)

/-- The size of a first-order atom. -/
def size : FAtom V → ℕ
  | lit _ _ => 1
  | eq a b => a.size + b.size + 1
  | nonneg a => a.size + 1

/-- The operation depth of a first-order atom. -/
def depth : FAtom V → ℕ
  | lit _ _ => 0
  | eq a b => max a.opDepth b.opDepth
  | nonneg a => a.opDepth

/-- The variable occurrences of a first-order atom. -/
def vars : FAtom V → List V
  | lit v _ => [v]
  | eq a b => a.vars ++ b.vars
  | nonneg a => a.vars

/-- The total size of a list of first-order atoms. -/
def sizeList (Ps : List (FAtom V)) : ℕ := (Ps.map size).sum

/-- The largest operation depth in a list of first-order atoms. -/
def depthList : List (FAtom V) → ℕ
  | [] => 0
  | P :: Ps => max P.depth (depthList Ps)

end FAtom

/-- A first-order judgement: a sequent of first-order atoms. -/
@[blueprint "uni:certfo-judgement"
  (statement := /-- A \emph{first-order judgement} is a sequent $\Gamma\Rightarrow\Delta$ of
    two lists of first-order atoms. -/)]
structure FJudgement (V : Type u) : Type u where
  /-- The antecedent atoms. -/
  ante : List (FAtom V)
  /-- The succedent atoms. -/
  succ : List (FAtom V)
  deriving DecidableEq

namespace FJudgement

variable {V : Type u}

/-- The judgement of the certified calculus of a first-order judgement. -/
@[blueprint "uni:certfo-toj"
  (statement := /-- The translation of a first-order judgement, atom by atom. -/)]
def toJ (J : FJudgement V) : Judgement V := J.ante.map FAtom.toAtom ⟹ᶜ J.succ.map FAtom.toAtom

/-- Truth of a first-order judgement under an assignment, as a Boolean. -/
def holds (σ : V → Bool) (J : FJudgement V) : Bool :=
  !(J.ante.all fun P => P.holds σ) || J.succ.any fun Q => Q.holds σ

/-- The weight of a first-order judgement. -/
def weight (J : FJudgement V) : ℕ := FAtom.sizeList J.ante + FAtom.sizeList J.succ + 1

/-- The operation depth of a first-order judgement. -/
def depth (J : FJudgement V) : ℕ := max (FAtom.depthList J.ante) (FAtom.depthList J.succ)

end FJudgement

/-! ### Axioms -/

/-- The axioms of the certified calculus as raw data: the 24 kinds of `Cert.Axiom`, without
the three proofs of a truth-table axiom and without the proof of equal lengths of a congruence
of sums or products. -/
@[blueprint "uni:certfo-axiom"
  (statement := /-- The \emph{raw axioms}: the $24$ kinds of axioms of the certified calculus,
    with first-order expressions and atoms as parameters and no side condition (a truth-table
    axiom is a list of variables and two lists of atoms). -/)]
inductive FAxiom (V : Type u) : Type u
  /-- Truth table: a judgement on the variables `X`. -/
  | tt (X : List V) (Γ Δ : List (FAtom V))
  /-- `⟹ a = a`. -/
  | refl (a : FExpr V)
  /-- `a = b ⟹ b = a`. -/
  | symm (a b : FExpr V)
  /-- `a = b, b = c ⟹ a = c`. -/
  | trans (a b c : FExpr V)
  /-- `a = a' ⟹ -a = -a'`. -/
  | congrNeg (a a' : FExpr V)
  /-- `a = a', b = b' ⟹ a + b = a' + b'`. -/
  | congrAdd (a a' b b' : FExpr V)
  /-- `a = a', b = b' ⟹ a * b = a' * b'`. -/
  | congrMul (a a' b b' : FExpr V)
  /-- `e₁ = e₁', …, e_m = e_m' ⟹ sum es = sum es'`. -/
  | congrSum (es es' : List (FExpr V))
  /-- `e₁ = e₁', …, e_m = e_m' ⟹ prod es = prod es'`. -/
  | congrProd (es es' : List (FExpr V))
  /-- `a = b, 0 ≤ a ⟹ 0 ≤ b`. -/
  | congrNonneg (a b : FExpr V)
  /-- `⟹ a + b = b + a`. -/
  | addComm (a b : FExpr V)
  /-- `⟹ (a + b) + c = a + (b + c)`. -/
  | addAssoc (a b c : FExpr V)
  /-- `⟹ a + 0 = a`. -/
  | addZero (a : FExpr V)
  /-- `⟹ a + (-a) = 0`. -/
  | addNeg (a : FExpr V)
  /-- `⟹ a * b = b * a`. -/
  | mulComm (a b : FExpr V)
  /-- `⟹ (a * b) * c = a * (b * c)`. -/
  | mulAssoc (a b c : FExpr V)
  /-- `⟹ a * 1 = a`. -/
  | mulOne (a : FExpr V)
  /-- `⟹ a * (b + c) = a * b + a * c`. -/
  | mulAdd (a b c : FExpr V)
  /-- `⟹ sum (es ++ [e]) = sum es + e`. -/
  | sumSnoc (es : List (FExpr V)) (e : FExpr V)
  /-- `⟹ prod (es ++ [e]) = prod es * e`. -/
  | prodSnoc (es : List (FExpr V)) (e : FExpr V)
  /-- `⟹ 0 ≤ a * a`. -/
  | sqNonneg (a : FExpr V)
  /-- `0 ≤ a, 0 ≤ b ⟹ 0 ≤ a + b`. -/
  | addNonneg (a b : FExpr V)
  /-- `0 ≤ a, 0 ≤ b, a + b = 0 ⟹ a = 0`. -/
  | addEqZero (a b : FExpr V)
  /-- `a * b = 0 ⟹ a = 0, b = 0`. -/
  | mulEqZero (a b : FExpr V)
  deriving DecidableEq

namespace FAxiom

variable {V : Type u}

open FExpr FAtom

/-- The judgement of a raw axiom. -/
@[blueprint "uni:certfo-axiom-judgement"
  (statement := /-- The first-order judgement asserted by a raw axiom (as for the axioms of
    the certified calculus). -/)]
def judgement : FAxiom V → FJudgement V
  | tt _ Γ Δ => ⟨Γ, Δ⟩
  | refl a => ⟨[], [eq a a]⟩
  | symm a b => ⟨[eq a b], [eq b a]⟩
  | trans a b c => ⟨[eq a b, eq b c], [eq a c]⟩
  | congrNeg a a' => ⟨[eq a a'], [eq (neg a) (neg a')]⟩
  | congrAdd a a' b b' => ⟨[eq a a', eq b b'], [eq (add a b) (add a' b')]⟩
  | congrMul a a' b b' => ⟨[eq a a', eq b b'], [eq (mul a b) (mul a' b')]⟩
  | congrSum es es' => ⟨List.zipWith eq es es', [eq (sum es) (sum es')]⟩
  | congrProd es es' => ⟨List.zipWith eq es es', [eq (prod es) (prod es')]⟩
  | congrNonneg a b => ⟨[eq a b, nonneg a], [nonneg b]⟩
  | addComm a b => ⟨[], [eq (add a b) (add b a)]⟩
  | addAssoc a b c => ⟨[], [eq (add (add a b) c) (add a (add b c))]⟩
  | addZero a => ⟨[], [eq (add a (const 0)) a]⟩
  | addNeg a => ⟨[], [eq (add a (neg a)) (const 0)]⟩
  | mulComm a b => ⟨[], [eq (mul a b) (mul b a)]⟩
  | mulAssoc a b c => ⟨[], [eq (mul (mul a b) c) (mul a (mul b c))]⟩
  | mulOne a => ⟨[], [eq (mul a (const 1)) a]⟩
  | mulAdd a b c => ⟨[], [eq (mul a (add b c)) (add (mul a b) (mul a c))]⟩
  | sumSnoc es e => ⟨[], [eq (sum (es ++ [e])) (add (sum es) e)]⟩
  | prodSnoc es e => ⟨[], [eq (prod (es ++ [e])) (mul (prod es) e)]⟩
  | sqNonneg a => ⟨[], [nonneg (mul a a)]⟩
  | addNonneg a b => ⟨[nonneg a, nonneg b], [nonneg (add a b)]⟩
  | addEqZero a b => ⟨[nonneg a, nonneg b, eq (add a b) (const 0)], [eq a (const 0)]⟩
  | mulEqZero a b => ⟨[eq (mul a b) (const 0)], [eq a (const 0), eq b (const 0)]⟩

/-- The cost of a raw axiom (as `Cert.Axiom.cost`). -/
@[blueprint "uni:certfo-axiom-cost"
  (statement := /-- The cost of a raw axiom: the weight of its judgement, times $2^q$ for a
    truth-table axiom on $q$ variables. -/)]
def cost : FAxiom V → ℕ
  | tt X Γ Δ => 2 ^ X.length * (⟨Γ, Δ⟩ : FJudgement V).weight
  | a => a.judgement.weight

/-- The side condition of a truth-table axiom, as a Boolean: the variables of the atoms lie in
`X`, and the judgement holds under each of the `2 ^ |X|` assignments of `X`. -/
@[blueprint "uni:certfo-ttok"
  (statement := /-- The \emph{truth-table check} of a list $X$ of $q$ variables and a
    first-order judgement $\Gamma\Rightarrow\Delta$: every variable of every atom lies in $X$,
    and the judgement holds under the assignment $X\mapsto a$ for each of the $2^q$ lists
    $a\in\{0,1\}^q$. (This is the finite computation that the cost $2^q\cdot\mathrm{wt}$ of
    the axiom pays for.) -/)]
def ttOK [DecidableEq V] (X : List V) (Γ Δ : List (FAtom V)) : Bool :=
  (Γ.all fun P => P.vars.all fun v => decide (v ∈ X)) &&
    ((Δ.all fun P => P.vars.all fun v => decide (v ∈ X)) &&
      (Cert.assignments X.length).all fun a =>
        (⟨Γ, Δ⟩ : FJudgement V).holds (Certified.assignOf X a))

/-- The side condition of a raw axiom, as a Boolean: the truth-table check, equal lengths for
the congruence of sums and products, nothing for the other kinds. -/
@[blueprint "uni:certfo-axiom-ok"
  (statement := /-- A raw axiom is \emph{admissible} if it passes the truth-table check (kind
    (TT)), if its two lists have the same length (congruence of $\sum$ and $\prod$), and
    always for the other kinds. Admissibility is decidable. -/)]
def ok [DecidableEq V] : FAxiom V → Bool
  | tt X Γ Δ => ttOK X Γ Δ
  | congrSum es es' => decide (es.length = es'.length)
  | congrProd es es' => decide (es.length = es'.length)
  | _ => true

end FAxiom

/-! ### Derivations -/

/-- `FDerives H c s J`: the six rules of `Cert.Derives` for first-order judgements, with
admissible raw axioms. -/
@[blueprint "uni:certfo-derives"
  (statement := /-- $\mathsf{Cert}^{\mathrm{fo}}[c,s]\vdash_{\mathcal H}J$ for first-order
    judgements: the least relation closed under the six rules of the certified calculus
    (hypothesis, axiom, structural rule, cut, chain, monotonicity), the axioms being the
    admissible raw axioms. -/)]
inductive FDerives {V : Type u} [DecidableEq V] :
    Set (FJudgement V) → ℕ → ℕ → FJudgement V → Prop
  /-- A hypothesis. -/
  | hyp {H : Set (FJudgement V)} {c : ℕ} {J : FJudgement V} (hJ : J ∈ H) (hc : J.depth ≤ c) :
      FDerives H c J.weight J
  /-- An admissible raw axiom. -/
  | ax {H : Set (FJudgement V)} {c : ℕ} (a : FAxiom V) (ha : a.ok = true)
      (hc : a.judgement.depth ≤ c) : FDerives H c a.cost a.judgement
  /-- The structural rule. -/
  | struct {H : Set (FJudgement V)} {c s : ℕ} {Γ Δ Γ' Δ' : List (FAtom V)}
      (h : FDerives H c s ⟨Γ, Δ⟩) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
      (hc : (⟨Γ', Δ'⟩ : FJudgement V).depth ≤ c) :
      FDerives H c (s + (⟨Γ', Δ'⟩ : FJudgement V).weight) ⟨Γ', Δ'⟩
  /-- Cut on an atom. -/
  | cut {H : Set (FJudgement V)} {c s₁ s₂ : ℕ} {Γ Δ : List (FAtom V)} (P : FAtom V)
      (h₁ : FDerives H c s₁ ⟨Γ, P :: Δ⟩) (h₂ : FDerives H c s₂ ⟨P :: Γ, Δ⟩) :
      FDerives H c (s₁ + s₂ + (⟨Γ, Δ⟩ : FJudgement V).weight) ⟨Γ, Δ⟩
  /-- A derived judgement may be used as a hypothesis (sharing). -/
  | chain {H : Set (FJudgement V)} {c s₁ s₂ : ℕ} {J₁ J₂ : FJudgement V}
      (h₁ : FDerives H c s₁ J₁) (h₂ : FDerives (insert J₁ H) c s₂ J₂) :
      FDerives H c (s₁ + s₂) J₂
  /-- Monotonicity in the two bounds. -/
  | mono {H : Set (FJudgement V)} {c c' s s' : ℕ} {J : FJudgement V}
      (h : FDerives H c s J) (hc : c ≤ c') (hs : s ≤ s') : FDerives H c' s' J

/-- A first-order derivation as a tree: finite data, from which the conclusion, the cost and
the depth are computed. -/
@[blueprint "uni:certfo-proof"
  (statement := /-- A \emph{first-order certificate} is a tree with five kinds of nodes: a
    hypothesis (a judgement), a raw axiom, the structural rule (a subtree and the new
    judgement), a cut (the cut atom and two subtrees) and a chain (two subtrees; the
    conclusion of the first is a hypothesis of the second). Monotonicity leaves no node. -/)]
inductive FProof (V : Type u) : Type u
  /-- The hypothesis `J`. -/
  | hyp (J : FJudgement V)
  /-- The raw axiom `a`. -/
  | ax (a : FAxiom V)
  /-- The structural rule, with the conclusion `Γ' ⟹ Δ'`. -/
  | struct (t : FProof V) (Γ' Δ' : List (FAtom V))
  /-- Cut on `P`: `t₁` ends with `Γ ⟹ P, Δ` and `t₂` with `P, Γ ⟹ Δ`. -/
  | cut (P : FAtom V) (t₁ t₂ : FProof V)
  /-- Chain: the conclusion of `t₁` is a hypothesis of `t₂`. -/
  | chain (t₁ t₂ : FProof V)
  deriving DecidableEq

namespace FProof

variable {V : Type u}

/-- The conclusion of a first-order certificate. -/
@[blueprint "uni:certfo-proof-concl"
  (statement := /-- The conclusion of a first-order certificate: the judgement of a
    hypothesis or axiom node, the new judgement of a structural node, $\Gamma\Rightarrow\Delta$
    for a cut whose first subtree ends with $\Gamma\Rightarrow P,\Delta$, and the conclusion
    of the second subtree of a chain. -/)]
def concl : FProof V → FJudgement V
  | hyp J => J
  | ax a => a.judgement
  | struct _ Γ' Δ' => ⟨Γ', Δ'⟩
  | cut _ t₁ _ => ⟨(concl t₁).ante, (concl t₁).succ.tail⟩
  | chain _ t₂ => concl t₂

/-- The cost of a first-order certificate (the cost of the rules of `Cert.Derives`). -/
@[blueprint "uni:certfo-proof-cost"
  (statement := /-- The cost of a first-order certificate: the weight of a hypothesis, the
    cost of an axiom, the cost of the subtree plus the weight of the conclusion for the
    structural rule, the costs of both subtrees plus the weight of the conclusion for a cut,
    and the sum of the costs of the subtrees for a chain. -/)]
def cost : FProof V → ℕ
  | hyp J => J.weight
  | ax a => a.cost
  | struct t Γ' Δ' => cost t + (⟨Γ', Δ'⟩ : FJudgement V).weight
  | cut _ t₁ t₂ =>
    cost t₁ + cost t₂ + (⟨(concl t₁).ante, (concl t₁).succ.tail⟩ : FJudgement V).weight
  | chain t₁ t₂ => cost t₁ + cost t₂

/-- The operation depth of a first-order certificate: the largest operation depth of the
conclusion of one of its nodes. -/
@[blueprint "uni:certfo-proof-depth"
  (statement := /-- The operation depth of a first-order certificate: the largest operation
    depth of the conclusion of a hypothesis, axiom or structural node. -/)]
def depth : FProof V → ℕ
  | hyp J => J.depth
  | ax a => a.judgement.depth
  | struct t Γ' Δ' => max (depth t) (⟨Γ', Δ'⟩ : FJudgement V).depth
  | cut _ t₁ t₂ => max (depth t₁) (depth t₂)
  | chain t₁ t₂ => max (depth t₁) (depth t₂)

/-- The checker of first-order certificates, for a list of hypotheses. -/
@[blueprint "uni:certfo-proof-check"
  (statement := /-- The \emph{checker}: a first-order certificate is accepted for a list
    $\mathcal H$ of hypotheses if every hypothesis node is in the list (extended by the
    conclusions of the first subtrees of the chains above it), every axiom node is admissible,
    every structural node contains the atoms of its premise on both sides, and at every cut
    on $P$ the first subtree ends with $\Gamma\Rightarrow P,\Delta$ and the second with
    $P,\Gamma\Rightarrow\Delta$. -/)]
def check [DecidableEq V] (H : List (FJudgement V)) : FProof V → Bool
  | hyp J => decide (J ∈ H)
  | ax a => a.ok
  | struct t Γ' Δ' =>
    check H t && (decide ((concl t).ante ⊆ Γ') && decide ((concl t).succ ⊆ Δ'))
  | cut P t₁ t₂ =>
    check H t₁ && (check H t₂ && (decide ((concl t₁).succ.head? = some P) &&
      decide (concl t₂ = ⟨P :: (concl t₁).ante, (concl t₁).succ.tail⟩)))
  | chain t₁ t₂ => check H t₁ && check (concl t₁ :: H) t₂

end FProof

end CertFO

end TC0SubExp
