import TC0SubExp.Uniform.CertFO.Flat
import TC0SubExp.Uniform.Pilot.FormulaModel

/-!
# The interface class for first-order certificates (stage U4, part A)

The certificates of the compile layer and of the generators of first-order certificates are
proved against an abstract model, as for formulas (`Pilot/FormulaModel.lean`). This file adds
the codes of the first-order data and their primitives, in two layers:

* `PolyTimeCertFOCodes extends PolyTimeFormulaModel`: the codes of integers (in binary on the
  machine), of `FExpr`, `FAtom`, `FJudgement`, `FAxiom` and `FStep` over a coded type of
  variables. (A separate layer so that the codes of the shapes below can be named in the
  fields of the second layer.)
* `PolyTimeCertFOModel extends PolyTimeCertFOCodes`: equality on every code; the integer
  primitives (from unary numbers, negation, sum, product, comparison, the number of binary
  digits of the absolute value as a unary number, a binary digit of the absolute value); for
  each of the five types one **destructor** to its *shape* (a sum with one summand per
  constructor, the arguments as a tuple) and its inverse. On the machine every code of a
  first-order type is the code of its shape, so both are the identity on words.

Derived here: the constructors (`PolyTime.fexprAdd`, …, 24 for the axioms), the case
distinctions (`PolyTime.fexprCases`, `fatomCases`, `faxiomCases`, `fstepCases`), membership and
inclusion tests, sums and maxima of unary lists, and the certificates of the functions of
`CertFO/Flat.lean`: the conclusion of a step and the judgement of an axiom (exact); the depth
capped at a constant `k` (exact); fullness, the cost of a step and the cost of a certificate,
by recursions bounded by the depth (each equal to the function of `Flat.lean` under the
hypotheses that exclude the bound: depth at most `k`, full tables); and the exact Boolean tests
`FCert.admissible` (depth at most `k`, full) and `FCert.withinBounds` (and cost at most `n`).
No statement depends on the value of a bounded recursion outside its hypotheses.
-/

namespace TC0SubExp

universe u

/-! ### Shapes -/

namespace CertFO

variable {V : Type u}

/-- The shape of a value of `FExpr`: one summand per constructor, the arguments as a tuple. -/
abbrev FExpr.Shape (V : Type u) : Type u :=
    ℤ ⊕ (List V × List ℤ) ⊕ FExpr V ⊕ (FExpr V × FExpr V) ⊕ (FExpr V × FExpr V) ⊕ List (FExpr V) ⊕
    List (FExpr V)

/-- The constructor and the arguments of a value of `FExpr`, as a sum. -/
def FExpr.dest : FExpr V → FExpr.Shape V
  | .const p1 => .inl p1
  | .tab p1 p2 => .inr (.inl (p1, p2))
  | .neg p1 => .inr (.inr (.inl p1))
  | .add p1 p2 => .inr (.inr (.inr (.inl (p1, p2))))
  | .mul p1 p2 => .inr (.inr (.inr (.inr (.inl (p1, p2)))))
  | .sum p1 => .inr (.inr (.inr (.inr (.inr (.inl p1)))))
  | .prod p1 => .inr (.inr (.inr (.inr (.inr (.inr p1)))))

/-- The value of `FExpr` of a shape (the inverse of `FExpr.dest`). -/
def FExpr.ofShape : FExpr.Shape V → FExpr V
  | .inl q => .const q
  | .inr (.inl q) => .tab q.1 q.2
  | .inr (.inr (.inl q)) => .neg q
  | .inr (.inr (.inr (.inl q))) => .add q.1 q.2
  | .inr (.inr (.inr (.inr (.inl q)))) => .mul q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inl q))))) => .sum q
  | .inr (.inr (.inr (.inr (.inr (.inr q))))) => .prod q

theorem FExpr.ofShape_dest (x : FExpr V) : FExpr.ofShape x.dest = x := by
  cases x <;> rfl

theorem FExpr.dest_ofShape (s : FExpr.Shape V) : (FExpr.ofShape s).dest = s := by
  rcases s with q | q | q | q | q | q | q <;> rfl

/-- The shape of a value of `FAtom`: one summand per constructor, the arguments as a tuple. -/
abbrev FAtom.Shape (V : Type u) : Type u :=
    (V × Bool) ⊕ (FExpr V × FExpr V) ⊕ FExpr V

/-- The constructor and the arguments of a value of `FAtom`, as a sum. -/
def FAtom.dest : FAtom V → FAtom.Shape V
  | .lit p1 p2 => .inl (p1, p2)
  | .eq p1 p2 => .inr (.inl (p1, p2))
  | .nonneg p1 => .inr (.inr p1)

/-- The value of `FAtom` of a shape (the inverse of `FAtom.dest`). -/
def FAtom.ofShape : FAtom.Shape V → FAtom V
  | .inl q => .lit q.1 q.2
  | .inr (.inl q) => .eq q.1 q.2
  | .inr (.inr q) => .nonneg q

theorem FAtom.ofShape_dest (x : FAtom V) : FAtom.ofShape x.dest = x := by
  cases x <;> rfl

theorem FAtom.dest_ofShape (s : FAtom.Shape V) : (FAtom.ofShape s).dest = s := by
  rcases s with q | q | q <;> rfl

/-- The shape of a value of `FAxiom`: one summand per constructor, the arguments as a tuple. -/
abbrev FAxiom.Shape (V : Type u) : Type u :=
    (List V × List (FAtom V) × List (FAtom V)) ⊕ FExpr V ⊕ (FExpr V × FExpr V) ⊕ (FExpr V × FExpr V
    × FExpr V) ⊕ (FExpr V × FExpr V) ⊕ (FExpr V × FExpr V × FExpr V × FExpr V) ⊕ (FExpr V × FExpr V
    × FExpr V × FExpr V) ⊕ (List (FExpr V) × List (FExpr V)) ⊕ (List (FExpr V) × List (FExpr V)) ⊕
    (FExpr V × FExpr V) ⊕ (FExpr V × FExpr V) ⊕ (FExpr V × FExpr V × FExpr V) ⊕ FExpr V ⊕ FExpr V ⊕
    (FExpr V × FExpr V) ⊕ (FExpr V × FExpr V × FExpr V) ⊕ FExpr V ⊕ (FExpr V × FExpr V × FExpr V) ⊕
    (List (FExpr V) × FExpr V) ⊕ (List (FExpr V) × FExpr V) ⊕ FExpr V ⊕ (FExpr V × FExpr V) ⊕
    (FExpr V × FExpr V) ⊕ (FExpr V × FExpr V)

/-- The constructor and the arguments of a value of `FAxiom`, as a sum. -/
def FAxiom.dest : FAxiom V → FAxiom.Shape V
  | .tt p1 p2 p3 => .inl (p1, p2, p3)
  | .refl p1 => .inr (.inl p1)
  | .symm p1 p2 => .inr (.inr (.inl (p1, p2)))
  | .trans p1 p2 p3 => .inr (.inr (.inr (.inl (p1, p2, p3))))
  | .congrNeg p1 p2 => .inr (.inr (.inr (.inr (.inl (p1, p2)))))
  | .congrAdd p1 p2 p3 p4 => .inr (.inr (.inr (.inr (.inr (.inl (p1, p2, p3, p4))))))
  | .congrMul p1 p2 p3 p4 => .inr (.inr (.inr (.inr (.inr (.inr (.inl (p1, p2, p3, p4)))))))
  | .congrSum p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1, p2))))))))
  | .congrProd p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1, p2)))))))))
  | .congrNonneg p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1,
    p2))))))))))
  | .addComm p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1,
    p2)))))))))))
  | .addAssoc p1 p2 p3 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    (p1, p2, p3))))))))))))
  | .addZero p1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    p1))))))))))))
  | .addNeg p1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inl p1)))))))))))))
  | .mulComm p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inl (p1, p2)))))))))))))))
  | .mulAssoc p1 p2 p3 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inl (p1, p2, p3))))))))))))))))
  | .mulOne p1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inl p1))))))))))))))))
  | .mulAdd p1 p2 p3 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inl (p1, p2, p3))))))))))))))))))
  | .sumSnoc p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inl (p1, p2)))))))))))))))))))
  | .prodSnoc p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1, p2))))))))))))))))))))
  | .sqNonneg p1 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p1))))))))))))))))))))
  | .addNonneg p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1, p2))))))))))))))))))))))
  | .addEqZero p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1, p2)))))))))))))))))))))))
  | .mulEqZero p1 p2 => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (p1, p2)))))))))))))))))))))))

/-- The value of `FAxiom` of a shape (the inverse of `FAxiom.dest`). -/
def FAxiom.ofShape : FAxiom.Shape V → FAxiom V
  | .inl q => .tt q.1 q.2.1 q.2.2
  | .inr (.inl q) => .refl q
  | .inr (.inr (.inl q)) => .symm q.1 q.2
  | .inr (.inr (.inr (.inl q))) => .trans q.1 q.2.1 q.2.2
  | .inr (.inr (.inr (.inr (.inl q)))) => .congrNeg q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inl q))))) => .congrAdd q.1 q.2.1 q.2.2.1 q.2.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))) => .congrMul q.1 q.2.1 q.2.2.1 q.2.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))) => .congrSum q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))) => .congrProd q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))))) => .congrNonneg q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))))) => .addComm q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))))))) =>
    .addAssoc q.1 q.2.1 q.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))))))) =>
    .addZero q
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    q))))))))))))) => .addNeg q
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    q)))))))))))))) => .mulComm q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    q))))))))))))))) => .mulAssoc q.1 q.2.1 q.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inl q)))))))))))))))) => .mulOne q
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inl q))))))))))))))))) => .mulAdd q.1 q.2.1 q.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inl q)))))))))))))))))) => .sumSnoc q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inl q))))))))))))))))))) => .prodSnoc q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inl q)))))))))))))))))))) => .sqNonneg q
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inl q))))))))))))))))))))) => .addNonneg q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))))))))))))))))) => .addEqZero q.1 q.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr q)))))))))))))))))))))) => .mulEqZero q.1 q.2

theorem FAxiom.ofShape_dest (x : FAxiom V) : FAxiom.ofShape x.dest = x := by
  cases x <;> rfl

theorem FAxiom.dest_ofShape (s : FAxiom.Shape V) : (FAxiom.ofShape s).dest = s := by
  rcases s with q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q |
    q | q | q <;> rfl

/-- The shape of a value of `FStep`: one summand per constructor, the arguments as a tuple. -/
abbrev FStep.Shape (V : Type u) : Type u :=
    FJudgement V ⊕ FAxiom V ⊕ (FJudgement V × FJudgement V) ⊕ (FAtom V × FJudgement V)

/-- The constructor and the arguments of a value of `FStep`, as a sum. -/
def FStep.dest : FStep V → FStep.Shape V
  | .hyp p1 => .inl p1
  | .ax p1 => .inr (.inl p1)
  | .struct p1 p2 => .inr (.inr (.inl (p1, p2)))
  | .cut p1 p2 => .inr (.inr (.inr (p1, p2)))

/-- The value of `FStep` of a shape (the inverse of `FStep.dest`). -/
def FStep.ofShape : FStep.Shape V → FStep V
  | .inl q => .hyp q
  | .inr (.inl q) => .ax q
  | .inr (.inr (.inl q)) => .struct q.1 q.2
  | .inr (.inr (.inr q)) => .cut q.1 q.2

theorem FStep.ofShape_dest (x : FStep V) : FStep.ofShape x.dest = x := by
  cases x <;> rfl

theorem FStep.dest_ofShape (s : FStep.Shape V) : (FStep.ofShape s).dest = s := by
  rcases s with q | q | q | q <;> rfl

end CertFO

open CertFO

/-! ### The class -/

/-- The codes of the first-order data (first layer of the interface for first-order
certificates). -/
@[blueprint "uni:poly-time-certfo-codes"
  (statement := /-- A \emph{model with codes of first-order data} is a model of
    polynomial-time computation for formulas with encodings of the integers and, for every
    encoded type of variables, of first-order expressions, atoms, judgements, raw axioms and
    steps of flat certificates. -/)]
class PolyTimeCertFOCodes extends PolyTimeFormulaModel where
  /-- The encoding of integers (on the machine: the sign and the binary digits). -/
  codeInt : Code ℤ
  /-- The encoding of first-order expressions. -/
  codeFExpr : ∀ {W : Type}, Code W → Code (FExpr W)
  /-- The encoding of first-order atoms. -/
  codeFAtom : ∀ {W : Type}, Code W → Code (FAtom W)
  /-- The encoding of first-order judgements. -/
  codeFJudgement : ∀ {W : Type}, Code W → Code (FJudgement W)
  /-- The encoding of raw axioms. -/
  codeFAxiom : ∀ {W : Type}, Code W → Code (FAxiom W)
  /-- The encoding of steps of flat certificates. -/
  codeFStep : ∀ {W : Type}, Code W → Code (FStep W)

namespace PolyTimeCertFOCodes

variable [PolyTimeCertFOCodes]

open PolyTimeModel PolyTimeFormulaModel

/-- The code of the shapes of `FExpr`. -/
abbrev codeFExprShape {W : Type} (w : Code W) : Code (FExpr.Shape W) :=
  codeSum codeInt (codeSum (codeProd (codeList w) (codeList codeInt)) (codeSum (codeFExpr w)
    (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeSum (codeList (codeFExpr w)) (codeList (codeFExpr w)))))))

/-- The code of the shapes of `FAtom`. -/
abbrev codeFAtomShape {W : Type} (w : Code W) : Code (FAtom.Shape W) :=
  codeSum (codeProd w codeBool) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeFExpr w))

/-- The code of the shapes of `FAxiom`. -/
abbrev codeFAxiomShape {W : Type} (w : Code W) : Code (FAxiom.Shape W) :=
  codeSum (codeProd (codeList w) (codeProd (codeList (codeFAtom w)) (codeList (codeFAtom w))))
    (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w)))) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeProd (codeFExpr
    w) (codeFExpr w)))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr w)))
    (codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum
    (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr
    w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeProd (codeFExpr w) (codeFExpr w))))))))))))))))))))))))

/-- The code of the shapes of `FStep`. -/
abbrev codeFStepShape {W : Type} (w : Code W) : Code (FStep.Shape W) :=
  codeSum (codeFJudgement w) (codeSum (codeFAxiom w) (codeSum (codeProd (codeFJudgement w)
    (codeFJudgement w)) (codeProd (codeFAtom w) (codeFJudgement w))))

/-- The code of the two sides of a judgement. -/
abbrev codeSides {W : Type} (w : Code W) : Code (List (FAtom W) × List (FAtom W)) :=
  codeProd (codeList (codeFAtom w)) (codeList (codeFAtom w))

end PolyTimeCertFOCodes

open PolyTimeModel PolyTimeFormulaModel PolyTimeCertFOCodes in
/-- **The interface for first-order certificates.** Equality on every code, the integer
primitives, and for each first-order type its destructor to its shape and the inverse. Every
field is one closure property of the machine model. -/
@[blueprint "uni:poly-time-certfo-model"
  (statement := /-- A \emph{model of polynomial-time computation for first-order certificates}
    is a model with codes of first-order data whose predicate is closed under: the equality
    test on every encoded type; the map from unary to binary integers, negation, sum, product
    and comparison of integers, the number of binary digits of $|z|$ (in unary) and the $i$-th
    binary digit of $|z|$ ($i$ in unary); and, for first-order expressions, atoms, judgements,
    raw axioms and steps, the map from a value to its \emph{shape} (the constructor and the
    tuple of its arguments, as an element of a sum) and back. -/)]
class PolyTimeCertFOModel extends PolyTimeCertFOCodes where
  /-- Equality on every encoded type. On the machine: the equality test of the code. -/
  decEq : ∀ {α : Type} [DecidableEq α] (a : Code α),
    P (codeProd a a) codeBool (fun p : α × α => decide (p.1 = p.2))
  /-- A unary number as an integer. On the machine: binary successor, once per unit. -/
  intCast : P codeNat codeInt (fun n : ℕ => (n : ℤ))
  /-- Negation of integers. -/
  intNeg : P codeInt codeInt (fun z : ℤ => -z)
  /-- Sum of integers. -/
  intAdd : P (codeProd codeInt codeInt) codeInt (fun p : ℤ × ℤ => p.1 + p.2)
  /-- Product of integers. -/
  intMul : P (codeProd codeInt codeInt) codeInt (fun p : ℤ × ℤ => p.1 * p.2)
  /-- Comparison of integers. -/
  intLt : P (codeProd codeInt codeInt) codeBool (fun p : ℤ × ℤ => decide (p.1 < p.2))
  /-- The number of binary digits of the absolute value, in unary. On the machine: the length
  of the list of digits. -/
  intSize : P codeInt codeNat (fun z : ℤ => z.natAbs.size)
  /-- A binary digit of the absolute value at a position in unary. On the machine: drop that
  many digits and read the first. -/
  intTestBit : P (codeProd codeInt codeNat) codeBool (fun p : ℤ × ℕ => p.1.natAbs.testBit p.2)
  /-- The shape of an expression. On the machine: the identity on words. -/
  exprDest : ∀ {W : Type} {w : Code W}, P (codeFExpr w) (codeFExprShape w) FExpr.dest
  /-- The expression of a shape. On the machine: the identity on words. -/
  exprOfShape : ∀ {W : Type} {w : Code W}, P (codeFExprShape w) (codeFExpr w) FExpr.ofShape
  /-- The shape of an atom. -/
  atomDest : ∀ {W : Type} {w : Code W}, P (codeFAtom w) (codeFAtomShape w) FAtom.dest
  /-- The atom of a shape. -/
  atomOfShape : ∀ {W : Type} {w : Code W}, P (codeFAtomShape w) (codeFAtom w) FAtom.ofShape
  /-- The two sides of a judgement. -/
  judgementDest : ∀ {W : Type} {w : Code W},
    P (codeFJudgement w) (codeSides w) (fun J : FJudgement W => (J.ante, J.succ))
  /-- The judgement of two sides. -/
  judgementMk : ∀ {W : Type} {w : Code W},
    P (codeSides w) (codeFJudgement w) (fun p : List (FAtom W) × List (FAtom W) => ⟨p.1, p.2⟩)
  /-- The shape of a raw axiom. -/
  axiomDest : ∀ {W : Type} {w : Code W}, P (codeFAxiom w) (codeFAxiomShape w) FAxiom.dest
  /-- The raw axiom of a shape. -/
  axiomOfShape : ∀ {W : Type} {w : Code W}, P (codeFAxiomShape w) (codeFAxiom w) FAxiom.ofShape
  /-- The shape of a step. -/
  stepDest : ∀ {W : Type} {w : Code W}, P (codeFStep w) (codeFStepShape w) FStep.dest
  /-- The step of a shape. -/
  stepOfShape : ∀ {W : Type} {w : Code W}, P (codeFStepShape w) (codeFStep w) FStep.ofShape

section Instances

variable [PolyTimeCertFOCodes] {W : Type}

instance : HasCode ℤ := ⟨PolyTimeCertFOCodes.codeInt⟩
instance [HasCode W] : HasCode (FExpr W) := ⟨PolyTimeCertFOCodes.codeFExpr HasCode.code⟩
instance [HasCode W] : HasCode (FAtom W) := ⟨PolyTimeCertFOCodes.codeFAtom HasCode.code⟩
instance [HasCode W] : HasCode (FJudgement W) :=
  ⟨PolyTimeCertFOCodes.codeFJudgement HasCode.code⟩
instance [HasCode W] : HasCode (FAxiom W) := ⟨PolyTimeCertFOCodes.codeFAxiom HasCode.code⟩
instance [HasCode W] : HasCode (FStep W) := ⟨PolyTimeCertFOCodes.codeFStep HasCode.code⟩

open PolyTimeModel PolyTimeFormulaModel PolyTimeCertFOCodes

/-- The code of the shapes of `FExpr` from the constructor number 1 on. -/
instance (priority := high) instHasCodeFExprShape1 [HasCode W] :
    HasCode (ℤ ⊕ (List W × List ℤ) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ List
      (FExpr W) ⊕ List (FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum codeInt (codeSum (codeProd (codeList w) (codeList
    codeInt)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeList (codeFExpr w)) (codeList (codeFExpr
    w)))))))⟩

/-- The code of the shapes of `FExpr` from the constructor number 2 on. -/
instance (priority := high) instHasCodeFExprShape2 [HasCode W] :
    HasCode ((List W × List ℤ) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ List (FExpr
      W) ⊕ List (FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeList w) (codeList codeInt)) (codeSum
    (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeList (codeFExpr w)) (codeList (codeFExpr w))))))⟩

/-- The code of the shapes of `FExpr` from the constructor number 3 on. -/
instance (priority := high) instHasCodeFExprShape3 [HasCode W] :
    HasCode (FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ List (FExpr W) ⊕ List (FExpr W))
      :=
  ⟨let w : Code W := HasCode.code; codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeList (codeFExpr
    w)) (codeList (codeFExpr w)))))⟩

/-- The code of the shapes of `FExpr` from the constructor number 4 on. -/
instance (priority := high) instHasCodeFExprShape4 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ List (FExpr W) ⊕ List (FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeList (codeFExpr w)) (codeList (codeFExpr
    w))))⟩

/-- The code of the shapes of `FExpr` from the constructor number 5 on. -/
instance (priority := high) instHasCodeFExprShape5 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ List (FExpr W) ⊕ List (FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeList (codeFExpr w)) (codeList (codeFExpr w)))⟩

/-- The code of the shapes of `FExpr` from the constructor number 6 on. -/
instance (priority := high) instHasCodeFExprShape6 [HasCode W] :
    HasCode (List (FExpr W) ⊕ List (FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeList (codeFExpr w)) (codeList (codeFExpr w))⟩

/-- The code of the shapes of `FAtom` from the constructor number 1 on. -/
instance (priority := high) instHasCodeFAtomShape1 [HasCode W] :
    HasCode ((W × Bool) ⊕ (FExpr W × FExpr W) ⊕ FExpr W) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd w codeBool) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeFExpr w))⟩

/-- The code of the shapes of `FAtom` from the constructor number 2 on. -/
instance (priority := high) instHasCodeFAtomShape2 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ FExpr W) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeFExpr w)⟩

/-- The code of the shapes of `FAxiom` from the constructor number 1 on. -/
instance (priority := high) instHasCodeFAxiomShape1 [HasCode W] :
    HasCode ((List W × List (FAtom W) × List (FAtom W)) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr
      W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List
      (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕
      FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeList w) (codeProd (codeList (codeFAtom
    w)) (codeList (codeFAtom w)))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd (codeList
    (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList
    (codeFExpr w))) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr
    w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeFExpr w) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w)
    (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr
    w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w) (codeFExpr w))))))))))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 2 on. -/
instance (priority := high) instHasCodeFAxiomShape2 [HasCode W] :
    HasCode (FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List
      (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd (codeList
    (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList
    (codeFExpr w))) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr
    w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeFExpr w) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w)
    (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr
    w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w) (codeFExpr w)))))))))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 3 on. -/
instance (priority := high) instHasCodeFAxiomShape3 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeFExpr
    w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeProd (codeFExpr
    w) (codeFExpr w)))) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeProd
    (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr
    w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum
    (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr
    w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeProd (codeFExpr w) (codeFExpr w))))))))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 4 on. -/
instance (priority := high) instHasCodeFAxiomShape4 [HasCode W] :
    HasCode ((FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕
      (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W)
      ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr
    w) (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum
    (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd (codeList
    (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd
    (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeFExpr w) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w)))))))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 5 on. -/
instance (priority := high) instHasCodeFAxiomShape5 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W ×
      FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W
      ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr
      W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))))
    (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr
    w)))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd (codeFExpr w) (codeFExpr
    w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd
    (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeFExpr w) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w))))))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 6 on. -/
instance (priority := high) instHasCodeFAxiomShape6 [HasCode W] :
    HasCode ((FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕
      (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr
    w) (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd (codeList (codeFExpr w))
    (codeList (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr w)))
    (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w)
    (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr
    w)) (codeFExpr w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum
    (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeProd (codeFExpr w) (codeFExpr w)))))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 7 on. -/
instance (priority := high) instHasCodeFAxiomShape7 [HasCode W] :
    HasCode ((FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List
      (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W
      × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr
      W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w)))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList
    (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr w))) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum
    (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr
    w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeProd (codeFExpr w) (codeFExpr w))))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 8 on. -/
instance (priority := high) instHasCodeFAxiomShape8 [HasCode W] :
    HasCode ((List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List
      (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr
    w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr w))) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum
    (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr
    w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeProd (codeFExpr w) (codeFExpr w)))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 9 on. -/
instance (priority := high) instHasCodeFAxiomShape9 [HasCode W] :
    HasCode ((List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr
      W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr
      W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeList (codeFExpr w)) (codeList (codeFExpr
    w))) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeFExpr w) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w)
    (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr
    w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w) (codeFExpr w))))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 10 on. -/
instance (priority := high) instHasCodeFAxiomShape10 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕
      FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W
      × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd (codeList
    (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w)))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 11 on. -/
instance (priority := high) instHasCodeFAxiomShape11 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List
      (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum
    (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr
    w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeProd (codeFExpr w) (codeFExpr w))))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 12 on. -/
instance (priority := high) instHasCodeFAxiomShape12 [HasCode W] :
    HasCode ((FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd (codeList
    (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w)))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 13 on. -/
instance (priority := high) instHasCodeFAxiomShape13 [HasCode W] :
    HasCode (FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeFExpr w) (codeSum (codeFExpr w) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w))))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 14 on. -/
instance (priority := high) instHasCodeFAxiomShape14 [HasCode W] :
    HasCode (FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w)))
    (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd (codeList
    (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w)))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 15 on. -/
instance (priority := high) instHasCodeFAxiomShape15 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W ×
      FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeFExpr w) (codeSum
    (codeProd (codeFExpr w) (codeProd (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeList
    (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w))
    (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w) (codeFExpr w))))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 16 on. -/
instance (priority := high) instHasCodeFAxiomShape16 [HasCode W] :
    HasCode ((FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr
      W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w)))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 17 on. -/
instance (priority := high) instHasCodeFAxiomShape17 [HasCode W] :
    HasCode (FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W)
      × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeProd
    (codeFExpr w) (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w))
    (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeProd (codeFExpr w) (codeFExpr w))))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 18 on. -/
instance (priority := high) instHasCodeFAxiomShape18 [HasCode W] :
    HasCode ((FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr
      W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeProd (codeFExpr w)
    (codeFExpr w))) (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeProd
    (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w)))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 19 on. -/
instance (priority := high) instHasCodeFAxiomShape19 [HasCode W] :
    HasCode ((List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w))
    (codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w)) (codeSum (codeFExpr w) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w))
    (codeProd (codeFExpr w) (codeFExpr w))))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 20 on. -/
instance (priority := high) instHasCodeFAxiomShape20 [HasCode W] :
    HasCode ((List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeList (codeFExpr w)) (codeFExpr w))
    (codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum (codeProd
    (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w) (codeFExpr w)))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 21 on. -/
instance (priority := high) instHasCodeFAxiomShape21 [HasCode W] :
    HasCode (FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeFExpr w) (codeSum (codeProd (codeFExpr w)
    (codeFExpr w)) (codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w)
    (codeFExpr w))))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 22 on. -/
instance (priority := high) instHasCodeFAxiomShape22 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeSum
    (codeProd (codeFExpr w) (codeFExpr w)) (codeProd (codeFExpr w) (codeFExpr w)))⟩

/-- The code of the shapes of `FAxiom` from the constructor number 23 on. -/
instance (priority := high) instHasCodeFAxiomShape23 [HasCode W] :
    HasCode ((FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFExpr w) (codeFExpr w)) (codeProd
    (codeFExpr w) (codeFExpr w))⟩

/-- The code of the shapes of `FStep` from the constructor number 1 on. -/
instance (priority := high) instHasCodeFStepShape1 [HasCode W] :
    HasCode (FJudgement W ⊕ FAxiom W ⊕ (FJudgement W × FJudgement W) ⊕ (FAtom W × FJudgement W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeFJudgement w) (codeSum (codeFAxiom w) (codeSum
    (codeProd (codeFJudgement w) (codeFJudgement w)) (codeProd (codeFAtom w) (codeFJudgement w))))⟩

/-- The code of the shapes of `FStep` from the constructor number 2 on. -/
instance (priority := high) instHasCodeFStepShape2 [HasCode W] :
    HasCode (FAxiom W ⊕ (FJudgement W × FJudgement W) ⊕ (FAtom W × FJudgement W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeFAxiom w) (codeSum (codeProd (codeFJudgement w)
    (codeFJudgement w)) (codeProd (codeFAtom w) (codeFJudgement w)))⟩

/-- The code of the shapes of `FStep` from the constructor number 3 on. -/
instance (priority := high) instHasCodeFStepShape3 [HasCode W] :
    HasCode ((FJudgement W × FJudgement W) ⊕ (FAtom W × FJudgement W)) :=
  ⟨let w : Code W := HasCode.code; codeSum (codeProd (codeFJudgement w) (codeFJudgement w))
    (codeProd (codeFAtom w) (codeFJudgement w))⟩

end Instances

/-! ### The primitives in `fun_prop` form -/

namespace PolyTime

section Prims

variable [PolyTimeCertFOModel] {α β γ δ W : Type} [HasCode α] [HasCode β] [HasCode γ]
  [HasCode δ] [HasCode W]

/-- A function on a sum is polynomial-time if its restrictions to both summands are. -/
theorem sumSplit {F : α → β ⊕ γ → δ} (h1 : PolyTime fun p : α × β => F p.1 (.inl p.2))
    (h2 : PolyTime fun p : α × γ => F p.1 (.inr p.2)) :
    PolyTime fun p : α × (β ⊕ γ) => F p.1 p.2 := by
  have h := sumElim (s := fun p : α × (β ⊕ γ) => p.2) (f := fun p b => F p.1 (.inl b))
    (g := fun p c => F p.1 (.inr c)) (snd id')
    (comp (g := fun q : (α × (β ⊕ γ)) × β => (q.1.1, q.2)) h1 (by fun_prop))
    (comp (g := fun q : (α × (β ⊕ γ)) × γ => (q.1.1, q.2)) h2 (by fun_prop))
  refine h.congr fun p => ?_
  rcases p with ⟨x, b | c⟩ <;> rfl

/-- Equality test (the field `decEq`). -/
@[fun_prop] theorem decideEq [DecidableEq β] {f g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun x => decide (f x = g x) :=
  comp (PolyTimeCertFOModel.decEq HasCode.code) (prodMk hf hg)

@[fun_prop] theorem intCast {n : α → ℕ} (hn : PolyTime n) : PolyTime fun x => (n x : ℤ) :=
  comp PolyTimeCertFOModel.intCast hn

@[fun_prop] theorem intNeg {z : α → ℤ} (hz : PolyTime z) : PolyTime fun x => -z x :=
  comp PolyTimeCertFOModel.intNeg hz

@[fun_prop] theorem intAdd {z z' : α → ℤ} (hz : PolyTime z) (hz' : PolyTime z') :
    PolyTime fun x => z x + z' x :=
  comp PolyTimeCertFOModel.intAdd (prodMk hz hz')

@[fun_prop] theorem intMul {z z' : α → ℤ} (hz : PolyTime z) (hz' : PolyTime z') :
    PolyTime fun x => z x * z' x :=
  comp PolyTimeCertFOModel.intMul (prodMk hz hz')

@[fun_prop] theorem decide_intLt {z z' : α → ℤ} (hz : PolyTime z) (hz' : PolyTime z') :
    PolyTime fun x => decide (z x < z' x) :=
  comp PolyTimeCertFOModel.intLt (prodMk hz hz')

@[fun_prop] theorem intSize {z : α → ℤ} (hz : PolyTime z) :
    PolyTime fun x => (z x).natAbs.size :=
  comp (f := fun z : ℤ => z.natAbs.size) PolyTimeCertFOModel.intSize hz

@[fun_prop] theorem intTestBit {z : α → ℤ} {i : α → ℕ} (hz : PolyTime z) (hi : PolyTime i) :
    PolyTime fun x => (z x).natAbs.testBit (i x) :=
  comp (f := fun p : ℤ × ℕ => p.1.natAbs.testBit p.2) PolyTimeCertFOModel.intTestBit
    (prodMk hz hi)

theorem fexprOfShape : PolyTime (FExpr.ofShape : FExpr.Shape W → FExpr W) :=
  PolyTimeCertFOModel.exprOfShape

@[fun_prop] theorem fexprDest {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun x => (e x).dest :=
  comp PolyTimeCertFOModel.exprDest he

theorem fatomOfShape : PolyTime (FAtom.ofShape : FAtom.Shape W → FAtom W) :=
  PolyTimeCertFOModel.atomOfShape

@[fun_prop] theorem fatomDest {P : α → FAtom W} (hP : PolyTime P) :
    PolyTime fun x => (P x).dest :=
  comp PolyTimeCertFOModel.atomDest hP

theorem faxiomOfShape : PolyTime (FAxiom.ofShape : FAxiom.Shape W → FAxiom W) :=
  PolyTimeCertFOModel.axiomOfShape

@[fun_prop] theorem faxiomDest {a : α → FAxiom W} (ha : PolyTime a) :
    PolyTime fun x => (a x).dest :=
  comp PolyTimeCertFOModel.axiomDest ha

theorem fstepOfShape : PolyTime (FStep.ofShape : FStep.Shape W → FStep W) :=
  PolyTimeCertFOModel.stepOfShape

@[fun_prop] theorem fstepDest {s : α → FStep W} (hs : PolyTime s) :
    PolyTime fun x => (s x).dest :=
  comp PolyTimeCertFOModel.stepDest hs

/-- The constructor of judgements. -/
@[fun_prop] theorem fjudgementMk {Γ Δ : α → List (FAtom W)} (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) : PolyTime fun x => (⟨Γ x, Δ x⟩ : FJudgement W) :=
  comp PolyTimeCertFOModel.judgementMk (prodMk hΓ hΔ)

@[fun_prop] theorem fjudgementAnte {J : α → FJudgement W} (hJ : PolyTime J) :
    PolyTime fun x => (J x).ante :=
  fst (comp PolyTimeCertFOModel.judgementDest hJ)

@[fun_prop] theorem fjudgementSucc {J : α → FJudgement W} (hJ : PolyTime J) :
    PolyTime fun x => (J x).succ :=
  snd (comp PolyTimeCertFOModel.judgementDest hJ)

/-! #### Constructors -/

/-- The constructor `FExpr.const`. -/
@[fun_prop] theorem fexprConst {p1 : α → ℤ} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FExpr.const (p1 x) : FExpr W)) :=
  (comp (fexprOfShape (W := W)) (show PolyTime fun x =>
      (.inl (p1 x) : FExpr.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FExpr.tab`. -/
@[fun_prop] theorem fexprTab {p1 : α → List W} {p2 : α → List ℤ} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FExpr.tab (p1 x) (p2 x) : FExpr W)) :=
  (comp (fexprOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inl (p1 x, p2 x)) : FExpr.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FExpr.neg`. -/
@[fun_prop] theorem fexprNeg {p1 : α → FExpr W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FExpr.neg (p1 x) : FExpr W)) :=
  (comp (fexprOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inl (p1 x))) : FExpr.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FExpr.add`. -/
@[fun_prop] theorem fexprAdd {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FExpr.add (p1 x) (p2 x) : FExpr W)) :=
  (comp (fexprOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inl (p1 x, p2 x)))) : FExpr.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FExpr.mul`. -/
@[fun_prop] theorem fexprMul {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FExpr.mul (p1 x) (p2 x) : FExpr W)) :=
  (comp (fexprOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x))))) : FExpr.Shape W) by fun_prop)).congr fun _ =>
      rfl

/-- The constructor `FExpr.sum`. -/
@[fun_prop] theorem fexprSum {p1 : α → List (FExpr W)} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FExpr.sum (p1 x) : FExpr W)) :=
  (comp (fexprOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inl (p1 x)))))) : FExpr.Shape W) by fun_prop)).congr fun _ =>
      rfl

/-- The constructor `FExpr.prod`. -/
@[fun_prop] theorem fexprProd {p1 : α → List (FExpr W)} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FExpr.prod (p1 x) : FExpr W)) :=
  (comp (fexprOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (p1 x)))))) : FExpr.Shape W) by fun_prop)).congr fun _ =>
      rfl

/-- The constructor `FAtom.lit`. -/
@[fun_prop] theorem fatomLit {p1 : α → W} {p2 : α → Bool} (hp1 : PolyTime p1) (hp2 : PolyTime p2) :
    PolyTime (fun x => (FAtom.lit (p1 x) (p2 x) : FAtom W)) :=
  (comp (fatomOfShape (W := W)) (show PolyTime fun x =>
      (.inl (p1 x, p2 x) : FAtom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAtom.eq`. -/
@[fun_prop] theorem fatomEq {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FAtom.eq (p1 x) (p2 x) : FAtom W)) :=
  (comp (fatomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inl (p1 x, p2 x)) : FAtom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAtom.nonneg`. -/
@[fun_prop] theorem fatomNonneg {p1 : α → FExpr W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FAtom.nonneg (p1 x) : FAtom W)) :=
  (comp (fatomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (p1 x)) : FAtom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.tt`. -/
@[fun_prop] theorem faxiomTt {p1 : α → List W} {p2 : α → List (FAtom W)} {p3 : α → List (FAtom W)}
    (hp1 : PolyTime p1) (hp2 : PolyTime p2) (hp3 : PolyTime p3) :
    PolyTime (fun x => (FAxiom.tt (p1 x) (p2 x) (p3 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inl (p1 x, p2 x, p3 x) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.refl`. -/
@[fun_prop] theorem faxiomRefl {p1 : α → FExpr W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FAxiom.refl (p1 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inl (p1 x)) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.symm`. -/
@[fun_prop] theorem faxiomSymm {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FAxiom.symm (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inl (p1 x, p2 x))) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.trans`. -/
@[fun_prop] theorem faxiomTrans {p1 : α → FExpr W} {p2 : α → FExpr W} {p3 : α → FExpr W} (hp1 :
    PolyTime p1) (hp2 : PolyTime p2) (hp3 : PolyTime p3) :
    PolyTime (fun x => (FAxiom.trans (p1 x) (p2 x) (p3 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inl (p1 x, p2 x, p3 x)))) : FAxiom.Shape W) by fun_prop)).congr fun _ =>
      rfl

/-- The constructor `FAxiom.congrNeg`. -/
@[fun_prop] theorem faxiomCongrNeg {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FAxiom.congrNeg (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x))))) : FAxiom.Shape W) by fun_prop)).congr fun _ =>
      rfl

/-- The constructor `FAxiom.congrAdd`. -/
@[fun_prop] theorem faxiomCongrAdd {p1 : α → FExpr W} {p2 : α → FExpr W} {p3 : α → FExpr W} {p4 : α
    → FExpr W} (hp1 : PolyTime p1) (hp2 : PolyTime p2) (hp3 : PolyTime p3) (hp4 : PolyTime p4) :
    PolyTime (fun x => (FAxiom.congrAdd (p1 x) (p2 x) (p3 x) (p4 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x, p3 x, p4 x)))))) : FAxiom.Shape W) by
      fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.congrMul`. -/
@[fun_prop] theorem faxiomCongrMul {p1 : α → FExpr W} {p2 : α → FExpr W} {p3 : α → FExpr W} {p4 : α
    → FExpr W} (hp1 : PolyTime p1) (hp2 : PolyTime p2) (hp3 : PolyTime p3) (hp4 : PolyTime p4) :
    PolyTime (fun x => (FAxiom.congrMul (p1 x) (p2 x) (p3 x) (p4 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x, p3 x, p4 x))))))) : FAxiom.Shape W) by
      fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.congrSum`. -/
@[fun_prop] theorem faxiomCongrSum {p1 : α → List (FExpr W)} {p2 : α → List (FExpr W)} (hp1 :
    PolyTime p1) (hp2 : PolyTime p2) :
    PolyTime (fun x => (FAxiom.congrSum (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x)))))))) : FAxiom.Shape W) by
      fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.congrProd`. -/
@[fun_prop] theorem faxiomCongrProd {p1 : α → List (FExpr W)} {p2 : α → List (FExpr W)} (hp1 :
    PolyTime p1) (hp2 : PolyTime p2) :
    PolyTime (fun x => (FAxiom.congrProd (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x))))))))) : FAxiom.Shape W)
      by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.congrNonneg`. -/
@[fun_prop] theorem faxiomCongrNonneg {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1)
    (hp2 : PolyTime p2) :
    PolyTime (fun x => (FAxiom.congrNonneg (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x)))))))))) :
      FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.addComm`. -/
@[fun_prop] theorem faxiomAddComm {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FAxiom.addComm (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x))))))))))) :
      FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.addAssoc`. -/
@[fun_prop] theorem faxiomAddAssoc {p1 : α → FExpr W} {p2 : α → FExpr W} {p3 : α → FExpr W} (hp1 :
    PolyTime p1) (hp2 : PolyTime p2) (hp3 : PolyTime p3) :
    PolyTime (fun x => (FAxiom.addAssoc (p1 x) (p2 x) (p3 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x, p3
      x)))))))))))) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.addZero`. -/
@[fun_prop] theorem faxiomAddZero {p1 : α → FExpr W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FAxiom.addZero (p1 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1
      x))))))))))))) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.addNeg`. -/
@[fun_prop] theorem faxiomAddNeg {p1 : α → FExpr W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FAxiom.addNeg (p1 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1
      x)))))))))))))) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.mulComm`. -/
@[fun_prop] theorem faxiomMulComm {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FAxiom.mulComm (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1
      x, p2 x))))))))))))))) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.mulAssoc`. -/
@[fun_prop] theorem faxiomMulAssoc {p1 : α → FExpr W} {p2 : α → FExpr W} {p3 : α → FExpr W} (hp1 :
    PolyTime p1) (hp2 : PolyTime p2) (hp3 : PolyTime p3) :
    PolyTime (fun x => (FAxiom.mulAssoc (p1 x) (p2 x) (p3 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (p1 x, p2 x, p3 x)))))))))))))))) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.mulOne`. -/
@[fun_prop] theorem faxiomMulOne {p1 : α → FExpr W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FAxiom.mulOne (p1 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inl (p1 x))))))))))))))))) : FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.mulAdd`. -/
@[fun_prop] theorem faxiomMulAdd {p1 : α → FExpr W} {p2 : α → FExpr W} {p3 : α → FExpr W} (hp1 :
    PolyTime p1) (hp2 : PolyTime p2) (hp3 : PolyTime p3) :
    PolyTime (fun x => (FAxiom.mulAdd (p1 x) (p2 x) (p3 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inl (p1 x, p2 x, p3 x)))))))))))))))))) : FAxiom.Shape W) by fun_prop)).congr
      fun _ => rfl

/-- The constructor `FAxiom.sumSnoc`. -/
@[fun_prop] theorem faxiomSumSnoc {p1 : α → List (FExpr W)} {p2 : α → FExpr W} (hp1 : PolyTime p1)
    (hp2 : PolyTime p2) :
    PolyTime (fun x => (FAxiom.sumSnoc (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inl (p1 x, p2 x))))))))))))))))))) : FAxiom.Shape W) by fun_prop)).congr
      fun _ => rfl

/-- The constructor `FAxiom.prodSnoc`. -/
@[fun_prop] theorem faxiomProdSnoc {p1 : α → List (FExpr W)} {p2 : α → FExpr W} (hp1 : PolyTime p1)
    (hp2 : PolyTime p2) :
    PolyTime (fun x => (FAxiom.prodSnoc (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x)))))))))))))))))))) : FAxiom.Shape W) by
      fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.sqNonneg`. -/
@[fun_prop] theorem faxiomSqNonneg {p1 : α → FExpr W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FAxiom.sqNonneg (p1 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inl (p1 x))))))))))))))))))))) : FAxiom.Shape W) by
      fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.addNonneg`. -/
@[fun_prop] theorem faxiomAddNonneg {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2
    : PolyTime p2) :
    PolyTime (fun x => (FAxiom.addNonneg (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x)))))))))))))))))))))) : FAxiom.Shape W)
      by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.addEqZero`. -/
@[fun_prop] theorem faxiomAddEqZero {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2
    : PolyTime p2) :
    PolyTime (fun x => (FAxiom.addEqZero (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p1 x, p2 x))))))))))))))))))))))) :
      FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FAxiom.mulEqZero`. -/
@[fun_prop] theorem faxiomMulEqZero {p1 : α → FExpr W} {p2 : α → FExpr W} (hp1 : PolyTime p1) (hp2
    : PolyTime p2) :
    PolyTime (fun x => (FAxiom.mulEqZero (p1 x) (p2 x) : FAxiom W)) :=
  (comp (faxiomOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (p1 x, p2 x))))))))))))))))))))))) :
      FAxiom.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FStep.hyp`. -/
@[fun_prop] theorem fstepHyp {p1 : α → FJudgement W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FStep.hyp (p1 x) : FStep W)) :=
  (comp (fstepOfShape (W := W)) (show PolyTime fun x =>
      (.inl (p1 x) : FStep.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FStep.ax`. -/
@[fun_prop] theorem fstepAx {p1 : α → FAxiom W} (hp1 : PolyTime p1) :
    PolyTime (fun x => (FStep.ax (p1 x) : FStep W)) :=
  (comp (fstepOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inl (p1 x)) : FStep.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FStep.struct`. -/
@[fun_prop] theorem fstepStruct {p1 : α → FJudgement W} {p2 : α → FJudgement W} (hp1 : PolyTime p1)
    (hp2 : PolyTime p2) :
    PolyTime (fun x => (FStep.struct (p1 x) (p2 x) : FStep W)) :=
  (comp (fstepOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inl (p1 x, p2 x))) : FStep.Shape W) by fun_prop)).congr fun _ => rfl

/-- The constructor `FStep.cut`. -/
@[fun_prop] theorem fstepCut {p1 : α → FAtom W} {p2 : α → FJudgement W} (hp1 : PolyTime p1) (hp2 :
    PolyTime p2) :
    PolyTime (fun x => (FStep.cut (p1 x) (p2 x) : FStep W)) :=
  (comp (fstepOfShape (W := W)) (show PolyTime fun x =>
      (.inr (.inr (.inr (p1 x, p2 x))) : FStep.Shape W) by fun_prop)).congr fun _ => rfl

/-! #### Case distinctions -/

/-- **Case distinction on `FExpr`**, for a function `F` given by its unfolding
equations (derived from the destructor and the case distinction on sums). -/
theorem fexprCases {F : α → FExpr W → γ} {a : α → FExpr W}
    {f1 : α → ℤ → γ} {f2 : α → List W → List ℤ → γ} {f3 : α → FExpr W → γ}
    {f4 : α → FExpr W → FExpr W → γ} {f5 : α → FExpr W → FExpr W → γ} {f6 : α → List (FExpr W) → γ}
    {f7 : α → List (FExpr W) → γ}
    (h1 : ∀ x p1, F x (FExpr.const p1) = f1 x p1)
    (h2 : ∀ x p1 p2, F x (FExpr.tab p1 p2) = f2 x p1 p2)
    (h3 : ∀ x p1, F x (FExpr.neg p1) = f3 x p1)
    (h4 : ∀ x p1 p2, F x (FExpr.add p1 p2) = f4 x p1 p2)
    (h5 : ∀ x p1 p2, F x (FExpr.mul p1 p2) = f5 x p1 p2)
    (h6 : ∀ x p1, F x (FExpr.sum p1) = f6 x p1)
    (h7 : ∀ x p1, F x (FExpr.prod p1) = f7 x p1)
    (ha : PolyTime a)
    (hf1 : PolyTime fun q : α × ℤ => f1 q.1 q.2)
    (hf2 : PolyTime fun q : α × (List W × List ℤ) => f2 q.1 q.2.1 q.2.2)
    (hf3 : PolyTime fun q : α × FExpr W => f3 q.1 q.2)
    (hf4 : PolyTime fun q : α × (FExpr W × FExpr W) => f4 q.1 q.2.1 q.2.2)
    (hf5 : PolyTime fun q : α × (FExpr W × FExpr W) => f5 q.1 q.2.1 q.2.2)
    (hf6 : PolyTime fun q : α × List (FExpr W) => f6 q.1 q.2)
    (hf7 : PolyTime fun q : α × List (FExpr W) => f7 q.1 q.2) :
    PolyTime (fun x => F x (a x)) := by
  have key : PolyTime fun p : α × FExpr.Shape W => F p.1 (FExpr.ofShape p.2) := by
    refine sumSplit (F := fun x s => F x (FExpr.ofShape s)) ?_ ?_
    · exact hf1.congr fun q => (h1 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FExpr.ofShape (.inr s))) ?_ ?_
    · exact hf2.congr fun q => (h2 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FExpr.ofShape (.inr (.inr s)))) ?_ ?_
    · exact hf3.congr fun q => (h3 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FExpr.ofShape (.inr (.inr (.inr s))))) ?_ ?_
    · exact hf4.congr fun q => (h4 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FExpr.ofShape (.inr (.inr (.inr (.inr s)))))) ?_ ?_
    · exact hf5.congr fun q => (h5 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FExpr.ofShape (.inr (.inr (.inr (.inr (.inr s))))))) ?_ ?_
    · exact hf6.congr fun q => (h6 q.1 _).symm
    exact hf7.congr fun q => (h7 q.1 _).symm
  exact (comp key (prodMk id' (fexprDest ha))).congr fun x => by
    simp only [FExpr.ofShape_dest]

/-- **Case distinction on `FAtom`**, for a function `F` given by its unfolding
equations (derived from the destructor and the case distinction on sums). -/
theorem fatomCases {F : α → FAtom W → γ} {a : α → FAtom W}
    {f1 : α → W → Bool → γ} {f2 : α → FExpr W → FExpr W → γ} {f3 : α → FExpr W → γ}
    (h1 : ∀ x p1 p2, F x (FAtom.lit p1 p2) = f1 x p1 p2)
    (h2 : ∀ x p1 p2, F x (FAtom.eq p1 p2) = f2 x p1 p2)
    (h3 : ∀ x p1, F x (FAtom.nonneg p1) = f3 x p1)
    (ha : PolyTime a)
    (hf1 : PolyTime fun q : α × (W × Bool) => f1 q.1 q.2.1 q.2.2)
    (hf2 : PolyTime fun q : α × (FExpr W × FExpr W) => f2 q.1 q.2.1 q.2.2)
    (hf3 : PolyTime fun q : α × FExpr W => f3 q.1 q.2) :
    PolyTime (fun x => F x (a x)) := by
  have key : PolyTime fun p : α × FAtom.Shape W => F p.1 (FAtom.ofShape p.2) := by
    refine sumSplit (F := fun x s => F x (FAtom.ofShape s)) ?_ ?_
    · exact hf1.congr fun q => (h1 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAtom.ofShape (.inr s))) ?_ ?_
    · exact hf2.congr fun q => (h2 q.1 _ _).symm
    exact hf3.congr fun q => (h3 q.1 _).symm
  exact (comp key (prodMk id' (fatomDest ha))).congr fun x => by
    simp only [FAtom.ofShape_dest]

/-- **Case distinction on `FAxiom`**, for a function `F` given by its unfolding
equations (derived from the destructor and the case distinction on sums). -/
theorem faxiomCases {F : α → FAxiom W → γ} {a : α → FAxiom W}
    {f1 : α → List W → List (FAtom W) → List (FAtom W) → γ} {f2 : α → FExpr W → γ}
    {f3 : α → FExpr W → FExpr W → γ} {f4 : α → FExpr W → FExpr W → FExpr W → γ}
    {f5 : α → FExpr W → FExpr W → γ} {f6 : α → FExpr W → FExpr W → FExpr W → FExpr W → γ}
    {f7 : α → FExpr W → FExpr W → FExpr W → FExpr W → γ}
    {f8 : α → List (FExpr W) → List (FExpr W) → γ} {f9 : α → List (FExpr W) → List (FExpr W) → γ}
    {f10 : α → FExpr W → FExpr W → γ} {f11 : α → FExpr W → FExpr W → γ}
    {f12 : α → FExpr W → FExpr W → FExpr W → γ} {f13 : α → FExpr W → γ} {f14 : α → FExpr W → γ}
    {f15 : α → FExpr W → FExpr W → γ} {f16 : α → FExpr W → FExpr W → FExpr W → γ}
    {f17 : α → FExpr W → γ} {f18 : α → FExpr W → FExpr W → FExpr W → γ}
    {f19 : α → List (FExpr W) → FExpr W → γ} {f20 : α → List (FExpr W) → FExpr W → γ}
    {f21 : α → FExpr W → γ} {f22 : α → FExpr W → FExpr W → γ} {f23 : α → FExpr W → FExpr W → γ}
    {f24 : α → FExpr W → FExpr W → γ}
    (h1 : ∀ x p1 p2 p3, F x (FAxiom.tt p1 p2 p3) = f1 x p1 p2 p3)
    (h2 : ∀ x p1, F x (FAxiom.refl p1) = f2 x p1)
    (h3 : ∀ x p1 p2, F x (FAxiom.symm p1 p2) = f3 x p1 p2)
    (h4 : ∀ x p1 p2 p3, F x (FAxiom.trans p1 p2 p3) = f4 x p1 p2 p3)
    (h5 : ∀ x p1 p2, F x (FAxiom.congrNeg p1 p2) = f5 x p1 p2)
    (h6 : ∀ x p1 p2 p3 p4, F x (FAxiom.congrAdd p1 p2 p3 p4) = f6 x p1 p2 p3 p4)
    (h7 : ∀ x p1 p2 p3 p4, F x (FAxiom.congrMul p1 p2 p3 p4) = f7 x p1 p2 p3 p4)
    (h8 : ∀ x p1 p2, F x (FAxiom.congrSum p1 p2) = f8 x p1 p2)
    (h9 : ∀ x p1 p2, F x (FAxiom.congrProd p1 p2) = f9 x p1 p2)
    (h10 : ∀ x p1 p2, F x (FAxiom.congrNonneg p1 p2) = f10 x p1 p2)
    (h11 : ∀ x p1 p2, F x (FAxiom.addComm p1 p2) = f11 x p1 p2)
    (h12 : ∀ x p1 p2 p3, F x (FAxiom.addAssoc p1 p2 p3) = f12 x p1 p2 p3)
    (h13 : ∀ x p1, F x (FAxiom.addZero p1) = f13 x p1)
    (h14 : ∀ x p1, F x (FAxiom.addNeg p1) = f14 x p1)
    (h15 : ∀ x p1 p2, F x (FAxiom.mulComm p1 p2) = f15 x p1 p2)
    (h16 : ∀ x p1 p2 p3, F x (FAxiom.mulAssoc p1 p2 p3) = f16 x p1 p2 p3)
    (h17 : ∀ x p1, F x (FAxiom.mulOne p1) = f17 x p1)
    (h18 : ∀ x p1 p2 p3, F x (FAxiom.mulAdd p1 p2 p3) = f18 x p1 p2 p3)
    (h19 : ∀ x p1 p2, F x (FAxiom.sumSnoc p1 p2) = f19 x p1 p2)
    (h20 : ∀ x p1 p2, F x (FAxiom.prodSnoc p1 p2) = f20 x p1 p2)
    (h21 : ∀ x p1, F x (FAxiom.sqNonneg p1) = f21 x p1)
    (h22 : ∀ x p1 p2, F x (FAxiom.addNonneg p1 p2) = f22 x p1 p2)
    (h23 : ∀ x p1 p2, F x (FAxiom.addEqZero p1 p2) = f23 x p1 p2)
    (h24 : ∀ x p1 p2, F x (FAxiom.mulEqZero p1 p2) = f24 x p1 p2)
    (ha : PolyTime a)
    (hf1 : PolyTime fun q : α × (List W × List (FAtom W) × List (FAtom W)) => f1 q.1 q.2.1 q.2.2.1
      q.2.2.2)
    (hf2 : PolyTime fun q : α × FExpr W => f2 q.1 q.2)
    (hf3 : PolyTime fun q : α × (FExpr W × FExpr W) => f3 q.1 q.2.1 q.2.2)
    (hf4 : PolyTime fun q : α × (FExpr W × FExpr W × FExpr W) => f4 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hf5 : PolyTime fun q : α × (FExpr W × FExpr W) => f5 q.1 q.2.1 q.2.2)
    (hf6 : PolyTime fun q : α × (FExpr W × FExpr W × FExpr W × FExpr W) => f6 q.1 q.2.1 q.2.2.1
      q.2.2.2.1 q.2.2.2.2)
    (hf7 : PolyTime fun q : α × (FExpr W × FExpr W × FExpr W × FExpr W) => f7 q.1 q.2.1 q.2.2.1
      q.2.2.2.1 q.2.2.2.2)
    (hf8 : PolyTime fun q : α × (List (FExpr W) × List (FExpr W)) => f8 q.1 q.2.1 q.2.2)
    (hf9 : PolyTime fun q : α × (List (FExpr W) × List (FExpr W)) => f9 q.1 q.2.1 q.2.2)
    (hf10 : PolyTime fun q : α × (FExpr W × FExpr W) => f10 q.1 q.2.1 q.2.2)
    (hf11 : PolyTime fun q : α × (FExpr W × FExpr W) => f11 q.1 q.2.1 q.2.2)
    (hf12 : PolyTime fun q : α × (FExpr W × FExpr W × FExpr W) => f12 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hf13 : PolyTime fun q : α × FExpr W => f13 q.1 q.2)
    (hf14 : PolyTime fun q : α × FExpr W => f14 q.1 q.2)
    (hf15 : PolyTime fun q : α × (FExpr W × FExpr W) => f15 q.1 q.2.1 q.2.2)
    (hf16 : PolyTime fun q : α × (FExpr W × FExpr W × FExpr W) => f16 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hf17 : PolyTime fun q : α × FExpr W => f17 q.1 q.2)
    (hf18 : PolyTime fun q : α × (FExpr W × FExpr W × FExpr W) => f18 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hf19 : PolyTime fun q : α × (List (FExpr W) × FExpr W) => f19 q.1 q.2.1 q.2.2)
    (hf20 : PolyTime fun q : α × (List (FExpr W) × FExpr W) => f20 q.1 q.2.1 q.2.2)
    (hf21 : PolyTime fun q : α × FExpr W => f21 q.1 q.2)
    (hf22 : PolyTime fun q : α × (FExpr W × FExpr W) => f22 q.1 q.2.1 q.2.2)
    (hf23 : PolyTime fun q : α × (FExpr W × FExpr W) => f23 q.1 q.2.1 q.2.2)
    (hf24 : PolyTime fun q : α × (FExpr W × FExpr W) => f24 q.1 q.2.1 q.2.2) :
    PolyTime (fun x => F x (a x)) := by
  have key : PolyTime fun p : α × FAxiom.Shape W => F p.1 (FAxiom.ofShape p.2) := by
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape s)) ?_ ?_
    · exact hf1.congr fun q => (h1 q.1 _ _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr s))) ?_ ?_
    · exact hf2.congr fun q => (h2 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr s)))) ?_ ?_
    · exact hf3.congr fun q => (h3 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr s))))) ?_ ?_
    · exact hf4.congr fun q => (h4 q.1 _ _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr s)))))) ?_ ?_
    · exact hf5.congr fun q => (h5 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr s))))))) ?_
      ?_
    · exact hf6.congr fun q => (h6 q.1 _ _ _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr
      s)))))))) ?_ ?_
    · exact hf7.congr fun q => (h7 q.1 _ _ _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      s))))))))) ?_ ?_
    · exact hf8.congr fun q => (h8 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr s)))))))))) ?_ ?_
    · exact hf9.congr fun q => (h9 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr s))))))))))) ?_ ?_
    · exact hf10.congr fun q => (h10 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr s)))))))))))) ?_ ?_
    · exact hf11.congr fun q => (h11 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr s))))))))))))) ?_ ?_
    · exact hf12.congr fun q => (h12 q.1 _ _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr s)))))))))))))) ?_ ?_
    · exact hf13.congr fun q => (h13 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr s))))))))))))))) ?_ ?_
    · exact hf14.congr fun q => (h14 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))))))))))) ?_ ?_
    · exact hf15.congr fun q => (h15 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s))))))))))))))))) ?_ ?_
    · exact hf16.congr fun q => (h16 q.1 _ _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))))))))))))) ?_ ?_
    · exact hf17.congr fun q => (h17 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s))))))))))))))))))) ?_ ?_
    · exact hf18.congr fun q => (h18 q.1 _ _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s)))))))))))))))))))) ?_ ?_
    · exact hf19.congr fun q => (h19 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      s))))))))))))))))))))) ?_ ?_
    · exact hf20.congr fun q => (h20 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      s)))))))))))))))))))))) ?_ ?_
    · exact hf21.congr fun q => (h21 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      s))))))))))))))))))))))) ?_ ?_
    · exact hf22.congr fun q => (h22 q.1 _ _).symm
    refine sumSplit (F := fun x s => F x (FAxiom.ofShape (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      s)))))))))))))))))))))))) ?_ ?_
    · exact hf23.congr fun q => (h23 q.1 _ _).symm
    exact hf24.congr fun q => (h24 q.1 _ _).symm
  exact (comp key (prodMk id' (faxiomDest ha))).congr fun x => by
    simp only [FAxiom.ofShape_dest]

/-- **Case distinction on `FStep`**, for a function `F` given by its unfolding
equations (derived from the destructor and the case distinction on sums). -/
theorem fstepCases {F : α → FStep W → γ} {a : α → FStep W}
    {f1 : α → FJudgement W → γ} {f2 : α → FAxiom W → γ} {f3 : α → FJudgement W → FJudgement W → γ}
    {f4 : α → FAtom W → FJudgement W → γ}
    (h1 : ∀ x p1, F x (FStep.hyp p1) = f1 x p1)
    (h2 : ∀ x p1, F x (FStep.ax p1) = f2 x p1)
    (h3 : ∀ x p1 p2, F x (FStep.struct p1 p2) = f3 x p1 p2)
    (h4 : ∀ x p1 p2, F x (FStep.cut p1 p2) = f4 x p1 p2)
    (ha : PolyTime a)
    (hf1 : PolyTime fun q : α × FJudgement W => f1 q.1 q.2)
    (hf2 : PolyTime fun q : α × FAxiom W => f2 q.1 q.2)
    (hf3 : PolyTime fun q : α × (FJudgement W × FJudgement W) => f3 q.1 q.2.1 q.2.2)
    (hf4 : PolyTime fun q : α × (FAtom W × FJudgement W) => f4 q.1 q.2.1 q.2.2) :
    PolyTime (fun x => F x (a x)) := by
  have key : PolyTime fun p : α × FStep.Shape W => F p.1 (FStep.ofShape p.2) := by
    refine sumSplit (F := fun x s => F x (FStep.ofShape s)) ?_ ?_
    · exact hf1.congr fun q => (h1 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FStep.ofShape (.inr s))) ?_ ?_
    · exact hf2.congr fun q => (h2 q.1 _).symm
    refine sumSplit (F := fun x s => F x (FStep.ofShape (.inr (.inr s)))) ?_ ?_
    · exact hf3.congr fun q => (h3 q.1 _ _).symm
    exact hf4.congr fun q => (h4 q.1 _ _).symm
  exact (comp key (prodMk id' (fstepDest ha))).congr fun x => by
    simp only [FStep.ofShape_dest]

end Prims

end PolyTime

/-! ### Facts on lists of numbers and powers of two -/

namespace CertFO

theorem listMax_cons (a : ℕ) (l : List ℕ) : listMax (a :: l) = max a (listMax l) := rfl

theorem lt_listMax_iff {l : List ℕ} {i : ℕ} : i < listMax l ↔ ∃ y ∈ l, i < y := by
  induction l with
  | nil => simp [listMax]
  | cons a l ih => simp [listMax_cons, lt_max_iff, ih]

theorem listMax_le_sum (l : List ℕ) : listMax l ≤ l.sum := by
  induction l with
  | nil => simp [listMax]
  | cons a l ih =>
    simp only [listMax_cons, List.sum_cons]
    omega

theorem listMax_map_min (k : ℕ) (l : List ℕ) :
    listMax (l.map fun y => min k y) = min k (listMax l) := by
  induction l with
  | nil => simp [listMax]
  | cons a l ih =>
    simp only [List.map_cons, listMax_cons, ih]
    omega

theorem length_filter_range_lt (S M : ℕ) :
    ((List.range S).filter fun i => decide (i < M)).length = min S M := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : S < M
    · simp [h]
      omega
    · simp [h]
      omega

theorem listMax_eq_length (l : List ℕ) :
    listMax l = ((List.range l.sum).filter fun i => l.any fun y => decide (i < y)).length := by
  have h : ((List.range l.sum).filter fun i => l.any fun y => decide (i < y)) =
      (List.range l.sum).filter fun i => decide (i < listMax l) := by
    apply List.filter_congr
    intro i _
    rw [Bool.eq_iff_iff]
    simp [lt_listMax_iff]
  rw [h, length_filter_range_lt]
  have := listMax_le_sum l
  omega

theorem sum_eq_length_flatMap (l : List ℕ) : l.sum = (l.flatMap List.range).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_range, List.sum_cons, ih]

theorem two_pow_mono {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j :=
  Nat.pow_le_pow_right (by norm_num) h

/-- `min n (2 ^ q)`: a power of two capped by a unary number (named, so that the certificates
see it as one function). -/
def minPow2 (n q : ℕ) : ℕ := min n (2 ^ q)

/-- The test `n = 2 ^ q` (named, as `minPow2`). -/
def isPow2 (n q : ℕ) : Bool := decide (n = 2 ^ q)

theorem lt_two_pow_eq_all (i q : ℕ) :
    decide (i < 2 ^ q) = (List.range i).all fun j => decide (j < q) || !i.testBit j := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro h j _
    by_cases hj : j < q
    · simp [hj]
    · have : i < 2 ^ j := lt_of_lt_of_le h (two_pow_mono (by omega))
      simp [hj, Nat.testBit_lt_two_pow this]
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    by_cases hji : j < i
    · have := h j (List.mem_range.2 hji)
      simpa [show ¬ j < q by omega] using this
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_mono (by omega)))

theorem minPow2_eq (n q : ℕ) :
    minPow2 n q = ((List.range n).filter fun i => decide (i < 2 ^ q)).length :=
  (length_filter_range_lt n _).symm

theorem isPow2_eq (n q : ℕ) :
    isPow2 n q = (n.testBit q && (List.range n).all fun j => decide (j = q) || !n.testBit j) := by
  rw [isPow2, Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro rfl
    refine ⟨Nat.testBit_two_pow_self, fun j _ => ?_⟩
    by_cases hj : j = q
    · simp [hj]
    · simp [hj, Ne.symm hj]
  · rintro ⟨hq, h⟩
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases hj : j = q
    · subst hj
      simp [hq]
    · by_cases hjn : j < n
      · have := h j (List.mem_range.2 hjn)
        simp only [hj, decide_false, Bool.false_or, Bool.not_eq_true'] at this
        simp [this, Ne.symm hj]
      · rw [Nat.testBit_lt_two_pow
          (lt_of_lt_of_le Nat.lt_two_pow_self (two_pow_mono (by omega)))]
        simp [Ne.symm hj]

theorem zipWith_eq_map_range {β γ δ : Type} [Inhabited β] [Inhabited γ] (f : β → γ → δ)
    (l₁ : List β) (l₂ : List γ) :
    List.zipWith f l₁ l₂ = (List.range (min l₁.length l₂.length)).map fun i =>
      f (l₁.getD i default) (l₂.getD i default) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_zipWith] at h1
    simp [List.getElem_zipWith, List.getD_eq_getElem?_getD, show i < l₁.length by omega,
      show i < l₂.length by omega]

end CertFO

/-! ### Derived closure properties -/

namespace PolyTime

section Derived

variable [PolyTimeCertFOModel] {α β γ W : Type} [HasCode α] [HasCode β] [HasCode γ] [HasCode W]

/-- `List.all` with a test that may depend on the input. -/
@[fun_prop] theorem listAll {p : α → β → Bool} {l : α → List β}
    (hp : PolyTime fun q : α × β => p q.1 q.2) (hl : PolyTime l) :
    PolyTime fun x => (l x).all (p x) := by
  have h : PolyTime fun x => ((l x).filter fun y => !p x y).isEmpty :=
    PolyTime.isEmpty (PolyTime.filter (p := fun x y => !p x y) (by fun_prop) hl)
  refine h.congr fun x => ?_
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.filter_eq_nil_iff, List.all_eq_true]
  simp

/-- `List.any` with a test that may depend on the input. -/
@[fun_prop] theorem listAny {p : α → β → Bool} {l : α → List β}
    (hp : PolyTime fun q : α × β => p q.1 q.2) (hl : PolyTime l) :
    PolyTime fun x => (l x).any (p x) := by
  have h : PolyTime fun x => !((l x).filter (p x)).isEmpty :=
    bnot (PolyTime.isEmpty (PolyTime.filter hp hl))
  refine h.congr fun x => ?_
  rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
    List.filter_eq_nil_iff, List.any_eq_true]
  simp

/-- Membership in a list (from the equality test). -/
@[fun_prop] theorem decideMem [DecidableEq β] {b : α → β} {l : α → List β} (hb : PolyTime b)
    (hl : PolyTime l) : PolyTime fun x => decide (b x ∈ l x) := by
  have h : PolyTime fun x => (l x).any fun y => decide (y = b x) := by fun_prop
  refine h.congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

/-- Inclusion of lists (from the membership test). -/
@[fun_prop] theorem decideSubset [DecidableEq β] {l₁ l₂ : α → List β} (h₁ : PolyTime l₁)
    (h₂ : PolyTime l₂) : PolyTime fun x => decide (l₁ x ⊆ l₂ x) := by
  have h : PolyTime fun x => (l₁ x).all fun y => decide (y ∈ l₂ x) := by fun_prop
  refine h.congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [List.subset_def, List.all_eq_true]

/-- The sum of a list of unary numbers. -/
@[fun_prop] theorem natSum {l : α → List ℕ} (hl : PolyTime l) : PolyTime fun x => (l x).sum :=
  (show PolyTime fun x => ((l x).flatMap List.range).length by fun_prop).congr fun x =>
    (CertFO.sum_eq_length_flatMap (l x)).symm

/-- The larger of two unary numbers. -/
@[fun_prop] theorem natMax {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => max (m x) (n x) :=
  (show PolyTime fun x => m x + (n x - m x) by fun_prop).congr fun x => by omega

/-- The smaller of two unary numbers. -/
@[fun_prop] theorem natMin {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => min (m x) (n x) :=
  (show PolyTime fun x => m x - (m x - n x) by fun_prop).congr fun x => by omega

/-- The largest entry of a list of unary numbers. -/
@[fun_prop] theorem listMax {l : α → List ℕ} (hl : PolyTime l) :
    PolyTime fun x => CertFO.listMax (l x) :=
  (show PolyTime fun x => ((List.range (l x).sum).filter fun i =>
      (l x).any fun y => decide (i < y)).length by fun_prop).congr fun x =>
    (CertFO.listMax_eq_length (l x)).symm

/-- A power of two capped by a unary number. -/
@[fun_prop] theorem minPow2 {n q : α → ℕ} (hn : PolyTime n) (hq : PolyTime q) :
    PolyTime fun x => CertFO.minPow2 (n x) (q x) := by
  have hlt : PolyTime fun p : α × ℕ => decide (p.2 < 2 ^ q p.1) :=
    (show PolyTime fun p : α × ℕ => (List.range p.2).all fun j =>
        decide (j < q p.1) || !p.2.testBit j by fun_prop).congr fun p =>
      (CertFO.lt_two_pow_eq_all p.2 (q p.1)).symm
  exact (show PolyTime fun x => ((List.range (n x)).filter fun i => decide (i < 2 ^ q x)).length
    from length (PolyTime.filter hlt (by fun_prop))).congr fun x =>
      (CertFO.minPow2_eq (n x) (q x)).symm

/-- The test `n = 2 ^ q`. -/
@[fun_prop] theorem isPow2 {n q : α → ℕ} (hn : PolyTime n) (hq : PolyTime q) :
    PolyTime fun x => CertFO.isPow2 (n x) (q x) :=
  (show PolyTime fun x => ((n x).testBit (q x) && (List.range (n x)).all fun j =>
      decide (j = q x) || !(n x).testBit j) by fun_prop).congr fun x =>
    (CertFO.isPow2_eq (n x) (q x)).symm

/-- `List.zipWith` (derived: a map over the indices). -/
@[fun_prop] theorem zipWithFO [Inhabited β] [Inhabited γ] {f : α → β → γ → W}
    {l₁ : α → List β} {l₂ : α → List γ} (hf : PolyTime fun q : α × β × γ => f q.1 q.2.1 q.2.2)
    (h₁ : PolyTime l₁) (h₂ : PolyTime l₂) :
    PolyTime fun x => List.zipWith (f x) (l₁ x) (l₂ x) := by
  have hg : PolyTime fun p : α × ℕ => f p.1 ((l₁ p.1).getD p.2 default)
      ((l₂ p.1).getD p.2 default) :=
    comp (g := fun p : α × ℕ => (p.1, (l₁ p.1).getD p.2 default, (l₂ p.1).getD p.2 default))
      hf (by fun_prop)
  exact (show PolyTime fun x => (List.range (min (l₁ x).length (l₂ x).length)).map fun i =>
      f x ((l₁ x).getD i default) ((l₂ x).getD i default) from map hg (by fun_prop)).congr
    fun x => (CertFO.zipWith_eq_map_range (f x) (l₁ x) (l₂ x)).symm

end Derived

end PolyTime

/-! ### The conclusion of a step -/

namespace CertFO

section Concl

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-- The judgement of a raw axiom is polynomial-time (a case distinction over the 24 kinds). -/
@[fun_prop] theorem FAxiom.judgement_polyTime {a : α → FAxiom W} (ha : PolyTime a) :
    PolyTime fun x => (a x).judgement := by
  refine PolyTime.faxiomCases (F := fun _ a => FAxiom.judgement a)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [FAxiom.judgement]
    fun_prop

/-- **The conclusion of a step** is polynomial-time. -/
@[fun_prop, blueprint "uni:certfo-fstep-concl-polytime"
  (statement := /-- In a model for first-order certificates, the conclusion of a step (and the
    judgement of a raw axiom) is a polynomial-time function of the step. -/)]
theorem FStep.concl_polyTime {s : α → FStep W} (hs : PolyTime s) :
    PolyTime fun x => (s x).concl := by
  refine PolyTime.fstepCases (F := fun _ s => FStep.concl s) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hs ?_ ?_ ?_ ?_ <;>
  · simp only [FStep.concl]
    fun_prop

end Concl

end CertFO

/-! ### Recursions bounded by the depth -/

namespace CertFO

variable {V : Type u}

theorem all_congr_mem {β : Type u} {l : List β} {p q : β → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem FExpr.opDepthList_eq (es : List (FExpr V)) :
    FExpr.opDepthList es = listMax (es.map FExpr.opDepth) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [FExpr.opDepthList, listMax_cons, ih]

theorem FExpr.opDepth_le_of_mem {es : List (FExpr V)} {e : FExpr V} (he : e ∈ es) :
    e.opDepth ≤ FExpr.opDepthList es := by
  rw [FExpr.opDepthList_eq]
  exact le_listMax (List.mem_map.2 ⟨e, he, rfl⟩)

theorem FExpr.sizeList_eq (es : List (FExpr V)) :
    FExpr.sizeList es = (es.map FExpr.size).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [FExpr.sizeList, ih]

theorem FAtom.depthList_eq (Ps : List (FAtom V)) :
    FAtom.depthList Ps = listMax (Ps.map FAtom.depth) := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp [FAtom.depthList, listMax_cons, ih]

theorem FAtom.depth_le_of_mem {Ps : List (FAtom V)} {P : FAtom V} (hP : P ∈ Ps) :
    P.depth ≤ FAtom.depthList Ps := by
  rw [FAtom.depthList_eq]
  exact le_listMax (List.mem_map.2 ⟨P, hP, rfl⟩)

/-! #### Depth -/

/-- The operation depth capped at `k`, by a recursion of depth `k`
(`FExpr.opDepthB_eq`: it is `min k e.opDepth`). -/
def FExpr.opDepthB : ℕ → FExpr V → ℕ
  | 0, _ => 0
  | _ + 1, .const _ => 0
  | _ + 1, .tab _ _ => 0
  | k + 1, .neg a => FExpr.opDepthB k a + 1
  | k + 1, .add a b => max (FExpr.opDepthB k a) (FExpr.opDepthB k b) + 1
  | k + 1, .mul a b => max (FExpr.opDepthB k a) (FExpr.opDepthB k b) + 1
  | k + 1, .sum es => listMax (es.map (FExpr.opDepthB k)) + 1
  | k + 1, .prod es => listMax (es.map (FExpr.opDepthB k)) + 1

theorem FExpr.opDepthB_eq : ∀ (k : ℕ) (e : FExpr V), FExpr.opDepthB k e = min k e.opDepth
  | 0, e => by simp [FExpr.opDepthB]
  | k + 1, e => by
    have hl : ∀ es : List (FExpr V),
        listMax (es.map (FExpr.opDepthB k)) = min k (FExpr.opDepthList es) := by
      intro es
      rw [FExpr.opDepthList_eq, ← listMax_map_min, List.map_map]
      congr 1
      exact List.map_congr_left fun e _ => FExpr.opDepthB_eq k e
    cases e with
    | const c => simp [FExpr.opDepthB, FExpr.opDepth]
    | tab xs vals => simp [FExpr.opDepthB, FExpr.opDepth]
    | neg a =>
      simp only [FExpr.opDepthB, FExpr.opDepth, FExpr.opDepthB_eq k a]
      omega
    | add a b =>
      simp only [FExpr.opDepthB, FExpr.opDepth, FExpr.opDepthB_eq k a, FExpr.opDepthB_eq k b]
      omega
    | mul a b =>
      simp only [FExpr.opDepthB, FExpr.opDepth, FExpr.opDepthB_eq k a, FExpr.opDepthB_eq k b]
      omega
    | sum es =>
      simp only [FExpr.opDepthB, FExpr.opDepth, hl]
      omega
    | prod es =>
      simp only [FExpr.opDepthB, FExpr.opDepth, hl]
      omega

/-- The depth of an atom capped at `k`. -/
def FAtom.depthCap (k : ℕ) (P : FAtom V) : ℕ := min k P.depth

/-- The depth of a judgement capped at `k`. -/
def FJudgement.depthCap (k : ℕ) (J : FJudgement V) : ℕ := min k J.depth

/-- The depth of a step capped at `k`. -/
def FStep.depthCap (k : ℕ) (s : FStep V) : ℕ := min k s.depth

theorem FJudgement.depthCap_eq (k : ℕ) (J : FJudgement V) :
    J.depthCap k = max (listMax (J.ante.map (FAtom.depthCap k)))
      (listMax (J.succ.map (FAtom.depthCap k))) := by
  have h : ∀ Ps : List (FAtom V),
      listMax (Ps.map (FAtom.depthCap k)) = min k (FAtom.depthList Ps) := by
    intro Ps
    rw [FAtom.depthList_eq, ← listMax_map_min, List.map_map]
    rfl
  simp only [FJudgement.depthCap, FJudgement.depth, h]
  omega

/-- The depth of a certificate capped at `k`. -/
def FCert.depthCap (k : ℕ) (t : List (FStep V)) : ℕ := min k (FCert.depth t)

theorem FCert.depthCap_eq (k : ℕ) (t : List (FStep V)) :
    FCert.depthCap k t = listMax (t.map (FStep.depthCap k)) := by
  rw [FCert.depthCap, FCert.depth, ← listMax_map_min, List.map_map]
  rfl

/-! #### Full tables -/

/-- Fullness of an expression by a recursion of depth `k` (`FExpr.fullB_eq`: it is `e.full`
when `e.opDepth ≤ k`). -/
def FExpr.fullB : ℕ → FExpr V → Bool
  | _, .const _ => true
  | _, .tab xs vals => isPow2 vals.length xs.length
  | 0, _ => true
  | k + 1, .neg a => FExpr.fullB k a
  | k + 1, .add a b => FExpr.fullB k a && FExpr.fullB k b
  | k + 1, .mul a b => FExpr.fullB k a && FExpr.fullB k b
  | k + 1, .sum es => es.all (FExpr.fullB k)
  | k + 1, .prod es => es.all (FExpr.fullB k)

theorem FExpr.fullB_eq : ∀ (k : ℕ) (e : FExpr V), e.opDepth ≤ k → FExpr.fullB k e = e.full
  | k, .const c, _ => by cases k <;> rfl
  | k, .tab xs vals, _ => by cases k <;> rfl
  | 0, .neg a, h => by simp [FExpr.opDepth] at h
  | 0, .add a b, h => by simp [FExpr.opDepth] at h
  | 0, .mul a b, h => by simp [FExpr.opDepth] at h
  | 0, .sum es, h => by simp [FExpr.opDepth] at h
  | 0, .prod es, h => by simp [FExpr.opDepth] at h
  | k + 1, .neg a, h => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.fullB, FExpr.full, FExpr.fullB_eq k a (by omega)]
  | k + 1, .add a b, h => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.fullB, FExpr.full, FExpr.fullB_eq k a (by omega),
      FExpr.fullB_eq k b (by omega)]
  | k + 1, .mul a b, h => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.fullB, FExpr.full, FExpr.fullB_eq k a (by omega),
      FExpr.fullB_eq k b (by omega)]
  | k + 1, .sum es, h => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.fullB, FExpr.full, FExpr.fullList_eq_all]
    exact all_congr_mem fun e he =>
      FExpr.fullB_eq k e ((FExpr.opDepth_le_of_mem he).trans (by omega))
  | k + 1, .prod es, h => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.fullB, FExpr.full, FExpr.fullList_eq_all]
    exact all_congr_mem fun e he =>
      FExpr.fullB_eq k e ((FExpr.opDepth_le_of_mem he).trans (by omega))

/-- Fullness of an atom by recursions of depth `k`. -/
def FAtom.fullB (k : ℕ) : FAtom V → Bool
  | .lit _ _ => true
  | .eq a b => FExpr.fullB k a && FExpr.fullB k b
  | .nonneg a => FExpr.fullB k a

theorem FAtom.fullB_eq {k : ℕ} {P : FAtom V} (h : P.depth ≤ k) : P.fullB k = P.full := by
  cases P with
  | lit v b => rfl
  | eq a b =>
    simp only [FAtom.depth, max_le_iff] at h
    simp [FAtom.fullB, FAtom.full, FExpr.fullB_eq k a h.1, FExpr.fullB_eq k b h.2]
  | nonneg a => exact FExpr.fullB_eq k a h

/-- Fullness of a judgement by recursions of depth `k`. -/
def FJudgement.fullB (k : ℕ) (J : FJudgement V) : Bool :=
  J.ante.all (FAtom.fullB k) && J.succ.all (FAtom.fullB k)

theorem FJudgement.fullB_eq {k : ℕ} {J : FJudgement V} (h : J.depth ≤ k) :
    J.fullB k = J.full := by
  simp only [FJudgement.depth, max_le_iff] at h
  simp only [FJudgement.fullB, FJudgement.full]
  rw [all_congr_mem fun P hP => FAtom.fullB_eq ((FAtom.depth_le_of_mem hP).trans h.1),
    all_congr_mem fun P hP => FAtom.fullB_eq ((FAtom.depth_le_of_mem hP).trans h.2)]

/-- Fullness of a step by recursions of depth `k`. -/
def FStep.fullB (k : ℕ) : FStep V → Bool
  | .hyp J => J.fullB k
  | .ax a => a.judgement.fullB k
  | .struct J₀ J => J₀.fullB k && J.fullB k
  | .cut P J => P.fullB k && J.fullB k

theorem FStep.fullB_eq {k : ℕ} {s : FStep V} (h : s.depth ≤ k) : s.fullB k = s.full := by
  cases s with
  | hyp J => exact FJudgement.fullB_eq h
  | ax a => exact FJudgement.fullB_eq h
  | struct J₀ J =>
    simp only [FStep.depth, max_le_iff] at h
    simp only [FStep.fullB, FStep.full, FJudgement.fullB_eq h.1, FJudgement.fullB_eq h.2]
  | cut P J =>
    simp only [FStep.depth, max_le_iff] at h
    simp only [FStep.fullB, FStep.full, FAtom.fullB_eq h.1, FJudgement.fullB_eq h.2]

/-- Fullness of a certificate by recursions of depth `k`. -/
def FCert.fullB (k : ℕ) (t : List (FStep V)) : Bool := t.all (FStep.fullB k)

theorem FCert.fullB_eq {k : ℕ} {t : List (FStep V)} (h : FCert.depth t ≤ k) :
    FCert.fullB k t = FCert.full t :=
  all_congr_mem fun _ hs => FStep.fullB_eq ((FCert.depth_le_of_mem hs).trans h)

/-- **Admissible data**: depth at most `k` and full tables. -/
@[blueprint "uni:certfo-fcert-admissible"
  (statement := /-- A flat certificate is \emph{admissible} for $k$ if its operation depth is
    at most $k$ and every table term in it is full. -/)]
def FCert.admissible (k : ℕ) (t : List (FStep V)) : Bool :=
  decide (FCert.depth t ≤ k) && FCert.full t

theorem FCert.admissible_eq (k : ℕ) (t : List (FStep V)) :
    FCert.admissible k t = (decide (FCert.depthCap (k + 1) t ≤ k) && FCert.fullB k t) := by
  by_cases h : FCert.depth t ≤ k
  · simp [FCert.admissible, FCert.depthCap, h, FCert.fullB_eq h,
      show min (k + 1) (FCert.depth t) ≤ k by omega]
  · simp [FCert.admissible, FCert.depthCap, h, show ¬ min (k + 1) (FCert.depth t) ≤ k by omega]

/-! #### Cost -/

/-- The size of an expression by a recursion of depth `k`, with the length of a list of values
in place of `2 ^ q` (`FExpr.sizeB_eq`: it is `e.size` when `e.opDepth ≤ k` and `e` is
full). -/
def FExpr.sizeB : ℕ → FExpr V → ℕ
  | _, .const c => c.natAbs.size + 2
  | _, .tab _ vals => vals.length * (listMax (vals.map fun z => z.natAbs.size) + 2)
  | 0, _ => 0
  | k + 1, .neg a => FExpr.sizeB k a + 1
  | k + 1, .add a b => FExpr.sizeB k a + FExpr.sizeB k b + 1
  | k + 1, .mul a b => FExpr.sizeB k a + FExpr.sizeB k b + 1
  | k + 1, .sum es => (es.map (FExpr.sizeB k)).sum + 1
  | k + 1, .prod es => (es.map (FExpr.sizeB k)).sum + 1

theorem FExpr.sizeB_eq : ∀ (k : ℕ) (e : FExpr V), e.opDepth ≤ k → e.full = true →
    FExpr.sizeB k e = e.size
  | k, .const c, _, _ => by cases k <;> rfl
  | k, .tab xs vals, _, hf => by
    simp only [FExpr.full, decide_eq_true_eq] at hf
    have e1 : FExpr.sizeB k (.tab xs vals) =
        vals.length * (listMax (vals.map fun z => z.natAbs.size) + 2) := by
      cases k <;> rfl
    rw [e1, FExpr.size, tabWidthL, hf, List.take_of_length_le (by omega)]
  | 0, .neg a, h, _ => by simp [FExpr.opDepth] at h
  | 0, .add a b, h, _ => by simp [FExpr.opDepth] at h
  | 0, .mul a b, h, _ => by simp [FExpr.opDepth] at h
  | 0, .sum es, h, _ => by simp [FExpr.opDepth] at h
  | 0, .prod es, h, _ => by simp [FExpr.opDepth] at h
  | k + 1, .neg a, h, hf => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.full] at hf
    simp only [FExpr.sizeB, FExpr.size, FExpr.sizeB_eq k a (by omega) hf]
  | k + 1, .add a b, h, hf => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.full, Bool.and_eq_true] at hf
    simp only [FExpr.sizeB, FExpr.size, FExpr.sizeB_eq k a (by omega) hf.1,
      FExpr.sizeB_eq k b (by omega) hf.2]
  | k + 1, .mul a b, h, hf => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.full, Bool.and_eq_true] at hf
    simp only [FExpr.sizeB, FExpr.size, FExpr.sizeB_eq k a (by omega) hf.1,
      FExpr.sizeB_eq k b (by omega) hf.2]
  | k + 1, .sum es, h, hf => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.full, FExpr.fullList_eq_all, List.all_eq_true] at hf
    simp only [FExpr.sizeB, FExpr.size, FExpr.sizeList_eq]
    rw [List.map_congr_left fun e he =>
      FExpr.sizeB_eq k e ((FExpr.opDepth_le_of_mem he).trans (by omega)) (hf e he)]
  | k + 1, .prod es, h, hf => by
    simp only [FExpr.opDepth] at h
    simp only [FExpr.full, FExpr.fullList_eq_all, List.all_eq_true] at hf
    simp only [FExpr.sizeB, FExpr.size, FExpr.sizeList_eq]
    rw [List.map_congr_left fun e he =>
      FExpr.sizeB_eq k e ((FExpr.opDepth_le_of_mem he).trans (by omega)) (hf e he)]

/-- The size of an atom by recursions of depth `k`. -/
def FAtom.sizeB (k : ℕ) : FAtom V → ℕ
  | .lit _ _ => 1
  | .eq a b => FExpr.sizeB k a + FExpr.sizeB k b + 1
  | .nonneg a => FExpr.sizeB k a + 1

theorem FAtom.sizeB_eq {k : ℕ} {P : FAtom V} (h : P.depth ≤ k) (hf : P.full = true) :
    P.sizeB k = P.size := by
  cases P with
  | lit v b => rfl
  | eq a b =>
    simp only [FAtom.depth, max_le_iff] at h
    simp only [FAtom.full, Bool.and_eq_true] at hf
    simp only [FAtom.sizeB, FAtom.size, FExpr.sizeB_eq k a h.1 hf.1, FExpr.sizeB_eq k b h.2 hf.2]
  | nonneg a =>
    simp only [FAtom.sizeB, FAtom.size, FExpr.sizeB_eq k a h hf]

/-- The weight of a judgement by recursions of depth `k`. -/
def FJudgement.weightB (k : ℕ) (J : FJudgement V) : ℕ :=
  (J.ante.map (FAtom.sizeB k)).sum + (J.succ.map (FAtom.sizeB k)).sum + 1

theorem FJudgement.weightB_eq {k : ℕ} {J : FJudgement V} (h : J.depth ≤ k)
    (hf : J.full = true) : J.weightB k = J.weight := by
  simp only [FJudgement.depth, max_le_iff] at h
  simp only [FJudgement.full, Bool.and_eq_true, List.all_eq_true] at hf
  simp only [FJudgement.weightB, FJudgement.weight, FAtom.sizeList]
  rw [List.map_congr_left fun P hP =>
      FAtom.sizeB_eq ((FAtom.depth_le_of_mem hP).trans h.1) (hf.1 P hP),
    List.map_congr_left fun P hP =>
      FAtom.sizeB_eq ((FAtom.depth_le_of_mem hP).trans h.2) (hf.2 P hP)]

/-- The cost of a raw axiom with the factor `2 ^ q` of a truth-table axiom capped by `n`. -/
def FAxiom.costB (k n : ℕ) : FAxiom V → ℕ
  | .tt X Γ Δ => minPow2 n X.length * FJudgement.weightB k ⟨Γ, Δ⟩
  | a => a.judgement.weightB k

theorem FJudgement.one_le_weightB (k : ℕ) (J : FJudgement V) : 1 ≤ J.weightB k := by
  simp [FJudgement.weightB]

theorem FJudgement.one_le_weight (J : FJudgement V) : 1 ≤ J.weight := by
  simp [FJudgement.weight]

/-- The capped cost of an axiom is its cost, or both are at least `n`. -/
theorem FAxiom.costB_cases {k n : ℕ} {a : FAxiom V} (h : a.judgement.depth ≤ k)
    (hf : a.full = true) : a.costB k n = a.cost ∨ (n ≤ a.costB k n ∧ n ≤ a.cost) := by
  have hw := FJudgement.weightB_eq h hf
  cases a with
  | tt X Γ Δ =>
    simp only [FAxiom.judgement] at hw
    simp only [FAxiom.costB, FAxiom.cost, hw, minPow2]
    have h1 := FJudgement.one_le_weight (⟨Γ, Δ⟩ : FJudgement V)
    by_cases hn : 2 ^ X.length ≤ n
    · left
      rw [min_eq_right hn]
    · right
      rw [min_eq_left (by omega)]
      constructor
      · exact Nat.le_mul_of_pos_right _ h1
      · calc n ≤ 2 ^ X.length := by omega
          _ ≤ _ := Nat.le_mul_of_pos_right _ h1
  | _ => left; exact hw

/-- The cost of a step with the factor `2 ^ q` of a truth-table axiom capped by `n`, by
recursions of depth `k`. -/
def FStep.costB (k n : ℕ) : FStep V → ℕ
  | .hyp J => J.weightB k
  | .ax a => a.costB k n
  | .struct J₀ J => J₀.weightB k + J.weightB k
  | .cut P J => (FStep.cutLeft P J).weightB k + (FStep.cutRight P J).weightB k + J.weightB k

theorem FStep.costB_cases {k n : ℕ} {s : FStep V} (h : s.depth ≤ k) (hf : s.full = true) :
    s.costB k n = s.cost ∨ (n ≤ s.costB k n ∧ n ≤ s.cost) := by
  cases s with
  | hyp J => exact Or.inl (FJudgement.weightB_eq h hf)
  | ax a => exact FAxiom.costB_cases h hf
  | struct J₀ J =>
    simp only [FStep.depth, max_le_iff] at h
    simp only [FStep.full, Bool.and_eq_true] at hf
    left
    simp only [FStep.costB, FStep.cost, FJudgement.weightB_eq h.1 hf.1,
      FJudgement.weightB_eq h.2 hf.2]
  | cut P J =>
    simp only [FStep.depth, max_le_iff] at h
    simp only [FStep.full, Bool.and_eq_true] at hf
    have hJ := h.2
    simp only [FJudgement.depth, max_le_iff] at hJ
    have hfJ := hf.2
    simp only [FJudgement.full, Bool.and_eq_true] at hfJ
    have dL : (FStep.cutLeft P J).depth ≤ k := by
      simp only [FStep.cutLeft, FJudgement.depth, FAtom.depthList, max_le_iff]
      exact ⟨hJ.1, h.1, hJ.2⟩
    have dR : (FStep.cutRight P J).depth ≤ k := by
      simp only [FStep.cutRight, FJudgement.depth, FAtom.depthList, max_le_iff]
      exact ⟨⟨h.1, hJ.1⟩, hJ.2⟩
    have fL : (FStep.cutLeft P J).full = true := by
      simp [FStep.cutLeft, FJudgement.full, hf.1, hfJ.1, hfJ.2]
    have fR : (FStep.cutRight P J).full = true := by
      simp [FStep.cutRight, FJudgement.full, hf.1, hfJ.1, hfJ.2]
    left
    simp only [FStep.costB, FStep.cost, FJudgement.weightB_eq dL fL, FJudgement.weightB_eq dR fR,
      FJudgement.weightB_eq h.2 hf.2]

/-- The cost of a certificate capped by `n`, by recursions of depth `k` (`FCert.costB_eq`). -/
def FCert.costB (k n : ℕ) (t : List (FStep V)) : ℕ := min n ((t.map (FStep.costB k n)).sum)

theorem FAxiom.costB_eq_elim (k n : ℕ) (a : FAxiom V) :
    a.costB k n = Sum.elim (fun q => minPow2 n q.1.length * FJudgement.weightB k ⟨q.2.1, q.2.2⟩)
      (fun _ => a.judgement.weightB k) a.dest := by
  cases a <;> rfl

theorem min_sum_congr {β : Type u} (n : ℕ) (f g : β → ℕ) :
    ∀ l : List β, (∀ s ∈ l, f s = g s ∨ (n ≤ f s ∧ n ≤ g s)) →
      min n (l.map f).sum = min n (l.map g).sum
  | [], _ => rfl
  | s :: l, h => by
    have ih := min_sum_congr n f g l fun s hs => h s (List.mem_cons_of_mem _ hs)
    simp only [List.map_cons, List.sum_cons]
    rcases h s List.mem_cons_self with e | ⟨e1, e2⟩
    · rw [e]
      omega
    · omega

/-- The capped cost of an admissible certificate is its cost capped by `n`. -/
theorem FCert.costB_eq {k n : ℕ} {t : List (FStep V)} (hd : FCert.depth t ≤ k)
    (hf : FCert.full t = true) : FCert.costB k n t = min n (FCert.cost t) :=
  min_sum_congr n _ _ t fun s hs =>
    FStep.costB_cases ((FCert.depth_le_of_mem hs).trans hd) (List.all_eq_true.1 hf s hs)

/-- **Bounded data**: depth at most `k`, full tables and cost at most `n`. -/
@[blueprint "uni:certfo-fcert-within-bounds"
  (statement := /-- A flat certificate is \emph{within the bounds} $(k,n)$ if its operation
    depth is at most $k$, every table term in it is full and its cost is at most $n$. -/)]
def FCert.withinBounds (k n : ℕ) (t : List (FStep V)) : Bool :=
  decide (FCert.depth t ≤ k) && FCert.full t && decide (FCert.cost t ≤ n)

theorem FCert.withinBounds_eq (k n : ℕ) (t : List (FStep V)) :
    FCert.withinBounds k n t = (FCert.admissible k t && decide (FCert.costB k (n + 1) t ≤ n)) := by
  by_cases hd : FCert.depth t ≤ k
  · by_cases hf : FCert.full t = true
    · rw [FCert.costB_eq hd hf]
      by_cases hc : FCert.cost t ≤ n
      · simp [FCert.withinBounds, FCert.admissible, hd, hf, hc,
          show min (n + 1) (FCert.cost t) ≤ n by omega]
      · simp [FCert.withinBounds, FCert.admissible, hd, hf, hc,
          show ¬ min (n + 1) (FCert.cost t) ≤ n by omega]
    · simp [FCert.withinBounds, FCert.admissible, hf]
  · simp [FCert.withinBounds, FCert.admissible, hd]

end CertFO

/-! ### The certificates of depth, fullness and cost -/

namespace CertFO

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

theorem FExpr.opDepthB_polyTime (k : ℕ) : PolyTime fun e : FExpr W => FExpr.opDepthB k e := by
  induction k with
  | zero => exact (PolyTime.const 0).congr fun _ => rfl
  | succ k ih =>
    refine PolyTime.fexprCases (F := fun _ e => FExpr.opDepthB (k + 1) e)
      (f1 := fun _ _ => 0) (f2 := fun _ _ _ => 0) (f3 := fun _ a => FExpr.opDepthB k a + 1)
      (f4 := fun _ a b => max (FExpr.opDepthB k a) (FExpr.opDepthB k b) + 1)
      (f5 := fun _ a b => max (FExpr.opDepthB k a) (FExpr.opDepthB k b) + 1)
      (f6 := fun _ es => listMax (es.map (FExpr.opDepthB k)) + 1)
      (f7 := fun _ es => listMax (es.map (FExpr.opDepthB k)) + 1)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop

@[fun_prop] theorem FExpr.opDepthB_polyTime' (k : ℕ) {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun x => FExpr.opDepthB k (e x) :=
  PolyTime.comp (FExpr.opDepthB_polyTime k) he

theorem FAtom.depthCap_polyTime (k : ℕ) : PolyTime fun P : FAtom W => FAtom.depthCap k P :=
  PolyTime.fatomCases (F := fun _ P => FAtom.depthCap k P) (f1 := fun _ _ _ => 0)
    (f2 := fun _ a b => max (FExpr.opDepthB k a) (FExpr.opDepthB k b))
    (f3 := fun _ a => FExpr.opDepthB k a)
    (fun _ _ _ => by simp [FAtom.depthCap, FAtom.depth])
    (fun _ a b => by
      simp only [FAtom.depthCap, FAtom.depth, FExpr.opDepthB_eq]
      omega)
    (fun _ a => by simp only [FAtom.depthCap, FAtom.depth, FExpr.opDepthB_eq])
    PolyTime.id' (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop] theorem FAtom.depthCap_polyTime' (k : ℕ) {P : α → FAtom W} (hP : PolyTime P) :
    PolyTime fun x => FAtom.depthCap k (P x) :=
  PolyTime.comp (FAtom.depthCap_polyTime k) hP

@[fun_prop] theorem FJudgement.depthCap_polyTime (k : ℕ) {J : α → FJudgement W}
    (hJ : PolyTime J) : PolyTime fun x => FJudgement.depthCap k (J x) :=
  (show PolyTime fun x => max (listMax ((J x).ante.map (FAtom.depthCap k)))
      (listMax ((J x).succ.map (FAtom.depthCap k))) by fun_prop).congr fun x =>
    (FJudgement.depthCap_eq k (J x)).symm

theorem FStep.depthCap_polyTime (k : ℕ) : PolyTime fun s : FStep W => FStep.depthCap k s :=
  PolyTime.fstepCases (F := fun _ s => FStep.depthCap k s)
    (f1 := fun _ J => FJudgement.depthCap k J)
    (f2 := fun _ a => FJudgement.depthCap k a.judgement)
    (f3 := fun _ J₀ J => max (FJudgement.depthCap k J₀) (FJudgement.depthCap k J))
    (f4 := fun _ P J => max (FAtom.depthCap k P) (FJudgement.depthCap k J))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => by
      simp only [FStep.depthCap, FJudgement.depthCap, FStep.depth]
      omega)
    (fun _ _ _ => by
      simp only [FStep.depthCap, FJudgement.depthCap, FAtom.depthCap, FStep.depth]
      omega)
    PolyTime.id' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop] theorem FStep.depthCap_polyTime' (k : ℕ) {s : α → FStep W} (hs : PolyTime s) :
    PolyTime fun x => FStep.depthCap k (s x) :=
  PolyTime.comp (FStep.depthCap_polyTime k) hs

/-- **The depth of a certificate**, capped at a constant `k`, is polynomial-time. -/
@[fun_prop, blueprint "uni:certfo-fcert-depth-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$ the map
    $t\mapsto\min(k,\mathrm{od}(t))$ is polynomial-time (by a recursion of depth $k$ on the
    expressions). -/)]
theorem FCert.depthCap_polyTime (k : ℕ) {t : α → List (FStep W)} (ht : PolyTime t) :
    PolyTime fun x => FCert.depthCap k (t x) :=
  (show PolyTime fun x => listMax ((t x).map (FStep.depthCap k)) by fun_prop).congr fun x =>
    (FCert.depthCap_eq k (t x)).symm

theorem FExpr.fullB_polyTime (k : ℕ) : PolyTime fun e : FExpr W => FExpr.fullB k e := by
  induction k with
  | zero =>
    exact PolyTime.fexprCases (F := fun _ e => FExpr.fullB 0 e)
      (f1 := fun _ _ => true) (f2 := fun _ xs vals => isPow2 vals.length xs.length)
      (f3 := fun _ _ => true) (f4 := fun _ _ _ => true) (f5 := fun _ _ _ => true)
      (f6 := fun _ _ => true) (f7 := fun _ _ => true)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  | succ k ih =>
    refine PolyTime.fexprCases (F := fun _ e => FExpr.fullB (k + 1) e)
      (f1 := fun _ _ => true) (f2 := fun _ xs vals => isPow2 vals.length xs.length)
      (f3 := fun _ a => FExpr.fullB k a)
      (f4 := fun _ a b => FExpr.fullB k a && FExpr.fullB k b)
      (f5 := fun _ a b => FExpr.fullB k a && FExpr.fullB k b)
      (f6 := fun _ es => es.all (FExpr.fullB k)) (f7 := fun _ es => es.all (FExpr.fullB k))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop

@[fun_prop] theorem FExpr.fullB_polyTime' (k : ℕ) {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun x => FExpr.fullB k (e x) :=
  PolyTime.comp (FExpr.fullB_polyTime k) he

@[fun_prop] theorem FAtom.fullB_polyTime (k : ℕ) {P : α → FAtom W} (hP : PolyTime P) :
    PolyTime fun x => FAtom.fullB k (P x) :=
  PolyTime.fatomCases (F := fun _ P => FAtom.fullB k P) (f1 := fun _ _ _ => true)
    (f2 := fun _ a b => FExpr.fullB k a && FExpr.fullB k b) (f3 := fun _ a => FExpr.fullB k a)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) hP (by fun_prop) (by fun_prop)
    (by fun_prop)

@[fun_prop] theorem FJudgement.fullB_polyTime (k : ℕ) {J : α → FJudgement W}
    (hJ : PolyTime J) : PolyTime fun x => FJudgement.fullB k (J x) :=
  (show PolyTime fun x => (J x).ante.all (FAtom.fullB k) && (J x).succ.all (FAtom.fullB k)
    by fun_prop).congr fun _ => rfl

@[fun_prop] theorem FStep.fullB_polyTime (k : ℕ) {s : α → FStep W} (hs : PolyTime s) :
    PolyTime fun x => FStep.fullB k (s x) :=
  PolyTime.fstepCases (F := fun _ s => FStep.fullB k s)
    (f1 := fun _ J => FJudgement.fullB k J) (f2 := fun _ a => FJudgement.fullB k a.judgement)
    (f3 := fun _ J₀ J => FJudgement.fullB k J₀ && FJudgement.fullB k J)
    (f4 := fun _ P J => FAtom.fullB k P && FJudgement.fullB k J)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hs
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop] theorem FCert.fullB_polyTime (k : ℕ) {t : α → List (FStep W)} (ht : PolyTime t) :
    PolyTime fun x => FCert.fullB k (t x) :=
  (show PolyTime fun x => (t x).all (FStep.fullB k) by fun_prop).congr fun _ => rfl

/-- **The test of admissible data** (depth at most `k`, full tables) is polynomial-time. -/
@[fun_prop, blueprint "uni:certfo-fcert-admissible-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$ the test
    whether a flat certificate is admissible for $k$ is polynomial-time. -/)]
theorem FCert.admissible_polyTime (k : ℕ) {t : α → List (FStep W)} (ht : PolyTime t) :
    PolyTime fun x => FCert.admissible k (t x) :=
  (show PolyTime fun x => decide (FCert.depthCap (k + 1) (t x) ≤ k) && FCert.fullB k (t x)
    by fun_prop).congr fun x => (FCert.admissible_eq k (t x)).symm

theorem FExpr.sizeB_polyTime (k : ℕ) : PolyTime fun e : FExpr W => FExpr.sizeB k e := by
  induction k with
  | zero =>
    exact PolyTime.fexprCases (F := fun _ e => FExpr.sizeB 0 e)
      (f1 := fun _ c => c.natAbs.size + 2)
      (f2 := fun _ _ vals => vals.length * (listMax (vals.map fun z => z.natAbs.size) + 2))
      (f3 := fun _ _ => 0) (f4 := fun _ _ _ => 0) (f5 := fun _ _ _ => 0)
      (f6 := fun _ _ => 0) (f7 := fun _ _ => 0)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  | succ k ih =>
    refine PolyTime.fexprCases (F := fun _ e => FExpr.sizeB (k + 1) e)
      (f1 := fun _ c => c.natAbs.size + 2)
      (f2 := fun _ _ vals => vals.length * (listMax (vals.map fun z => z.natAbs.size) + 2))
      (f3 := fun _ a => FExpr.sizeB k a + 1)
      (f4 := fun _ a b => FExpr.sizeB k a + FExpr.sizeB k b + 1)
      (f5 := fun _ a b => FExpr.sizeB k a + FExpr.sizeB k b + 1)
      (f6 := fun _ es => (es.map (FExpr.sizeB k)).sum + 1)
      (f7 := fun _ es => (es.map (FExpr.sizeB k)).sum + 1)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop

@[fun_prop] theorem FExpr.sizeB_polyTime' (k : ℕ) {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun x => FExpr.sizeB k (e x) :=
  PolyTime.comp (FExpr.sizeB_polyTime k) he

@[fun_prop] theorem FAtom.sizeB_polyTime (k : ℕ) {P : α → FAtom W} (hP : PolyTime P) :
    PolyTime fun x => FAtom.sizeB k (P x) :=
  PolyTime.fatomCases (F := fun _ P => FAtom.sizeB k P) (f1 := fun _ _ _ => 1)
    (f2 := fun _ a b => FExpr.sizeB k a + FExpr.sizeB k b + 1)
    (f3 := fun _ a => FExpr.sizeB k a + 1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) hP (by fun_prop) (by fun_prop)
    (by fun_prop)

@[fun_prop] theorem FJudgement.weightB_polyTime (k : ℕ) {J : α → FJudgement W}
    (hJ : PolyTime J) : PolyTime fun x => FJudgement.weightB k (J x) :=
  (show PolyTime fun x => ((J x).ante.map (FAtom.sizeB k)).sum +
      ((J x).succ.map (FAtom.sizeB k)).sum + 1 by fun_prop).congr fun _ => rfl

@[fun_prop] theorem FStep.cutLeft_polyTime {P : α → FAtom W} {J : α → FJudgement W}
    (hP : PolyTime P) (hJ : PolyTime J) : PolyTime fun x => FStep.cutLeft (P x) (J x) :=
  (show PolyTime fun x => (⟨(J x).ante, P x :: (J x).succ⟩ : FJudgement W) by fun_prop).congr
    fun _ => rfl

@[fun_prop] theorem FStep.cutRight_polyTime {P : α → FAtom W} {J : α → FJudgement W}
    (hP : PolyTime P) (hJ : PolyTime J) : PolyTime fun x => FStep.cutRight (P x) (J x) :=
  (show PolyTime fun x => (⟨P x :: (J x).ante, (J x).succ⟩ : FJudgement W) by fun_prop).congr
    fun _ => rfl

@[fun_prop] theorem FAxiom.costB_polyTime (k : ℕ) {a : α → FAxiom W} {n : α → ℕ}
    (ha : PolyTime a) (hn : PolyTime n) : PolyTime fun x => FAxiom.costB k (n x) (a x) :=
  (PolyTime.sumElim (s := fun x => (a x).dest)
    (f := fun x q => minPow2 (n x) q.1.length * FJudgement.weightB k ⟨q.2.1, q.2.2⟩)
    (g := fun x _ => (a x).judgement.weightB k) (by fun_prop) (by fun_prop)
    (by fun_prop)).congr fun x => (FAxiom.costB_eq_elim k (n x) (a x)).symm

/-- **The cost of a step**, with the factor of a truth-table axiom capped by `n`, is
polynomial-time in the step and `n`. -/
@[fun_prop, blueprint "uni:certfo-fstep-cost-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$ the capped
    cost of a step (equal to its cost, or both at least $n$, when the depth of the step is at
    most $k$ and its tables are full) is polynomial-time in the step and $n$ (in unary). -/)]
theorem FStep.costB_polyTime (k : ℕ) {s : α → FStep W} {n : α → ℕ} (hs : PolyTime s)
    (hn : PolyTime n) : PolyTime fun x => FStep.costB k (n x) (s x) :=
  PolyTime.fstepCases (F := fun x s => FStep.costB k (n x) s)
    (f1 := fun _ J => FJudgement.weightB k J) (f2 := fun x a => FAxiom.costB k (n x) a)
    (f3 := fun _ J₀ J => FJudgement.weightB k J₀ + FJudgement.weightB k J)
    (f4 := fun _ P J => FJudgement.weightB k (FStep.cutLeft P J) +
      FJudgement.weightB k (FStep.cutRight P J) + FJudgement.weightB k J)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hs
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- **The cost of a certificate**, capped by `n`, is polynomial-time in the certificate and
`n` (`FCert.costB_eq`: it is `min n (FCert.cost t)` for admissible data). -/
@[fun_prop, blueprint "uni:certfo-fcert-cost-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$ the map
    $(t,n)\mapsto\min(n,\mathrm{cost}(t))$, restricted to flat certificates of depth at most
    $k$ with full tables, is the restriction of a polynomial-time function ($n$ in unary). -/)]
theorem FCert.costB_polyTime (k : ℕ) {t : α → List (FStep W)} {n : α → ℕ} (ht : PolyTime t)
    (hn : PolyTime n) : PolyTime fun x => FCert.costB k (n x) (t x) :=
  (show PolyTime fun x => min (n x) (((t x).map (FStep.costB k (n x))).sum) by fun_prop).congr
    fun _ => rfl

/-- **The test of bounded data** (depth at most `k`, full tables, cost at most `n`) is
polynomial-time in the certificate and `n`. -/
@[fun_prop, blueprint "uni:certfo-fcert-within-bounds-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$ the test
    whether a flat certificate is within the bounds $(k,n)$ is polynomial-time in the
    certificate and $n$ (in unary). -/)]
theorem FCert.withinBounds_polyTime (k : ℕ) {t : α → List (FStep W)} {n : α → ℕ}
    (ht : PolyTime t) (hn : PolyTime n) : PolyTime fun x => FCert.withinBounds k (n x) (t x) :=
  (show PolyTime fun x => FCert.admissible k (t x) && decide (FCert.costB k (n x + 1) (t x) ≤ n x)
    by fun_prop).congr fun x => (FCert.withinBounds_eq k (n x) (t x)).symm

end Certs

end CertFO

end TC0SubExp
