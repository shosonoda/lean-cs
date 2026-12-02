import TC0SubExp.Uniform.Tactic.BitSeqCert
import TC0SubExp.Uniform.Pilot.AddLawCert
import TC0SubExp.ArithImpl.TallyDefs

/-!
# Certificates of the operations on bit sequences, in compositional form (stage U1a, part A)

The `fun_prop` lemmas that `bitseq_cert` uses for generators of the arithmetic package. Each
operation `op` on bit sequences has one lemma in **compositional form**

`PolyTime (fun p : α × ℕ => X p.1 p.2) → … → PolyTime i → PolyTime fun x => op (X x) … (i x)`:

a bit sequence that depends on the input is a function `X : α → BitSeq W` with `(x, i) ↦ X x i`
polynomial-time (the index in unary), every other argument is a function of the input. In this
form `fun_prop` applies the lemma at every index (`op (X q.1.1) (Y q.1.1) (q.2 + 1)`), also
when an operand is itself the value of an operation (`carry (bnot (X x)) (Y x) i`): the operand
is found by unification and its hypothesis is a new goal of the same kind. Each lemma is proved
by `bitseq_cert [op]` (unfold the operation, `fun_prop`).

* Formulas: `Formula.and`, `Formula.or`, `xor3`, `maj3`, `Formula.iffSeqs`; `List.range'`.
* Bit sequences: `bnot`, `carryTerm`, `carry`, `uadd`, `borrow`, `usub`, `ult`,
  `BitSeq.eqSeqs`, `BitSeq.zeroSeqs`.
* Vectors of atoms: `Matrix.vecCons` (the substitution `![a₀, …, a_{q-1}]` of a step from an
  abstract law), so that `stepOfAbstract.gen_polyTime` is a `fun_prop` lemma: its hypothesis
  `∀ v, PolyTime fun x => θ x v` is split by `fun_prop` into one goal per atom.
* The generators of the law tools that are not `fun_prop` lemmas in the pilot.
-/

namespace TC0SubExp

open Formula PTK ArithImpl

variable [PolyTimeLawModel] {α β W : Type} [HasCode α] [HasCode β] [HasCode W]

namespace PolyTime

/-! ### Formulas and lists -/

@[fun_prop] theorem formulaAnd {As : α → List (Formula W)} (hAs : PolyTime As) :
    PolyTime (fun x => Formula.and (As x)) := by
  unfold Formula.and
  fun_prop

@[fun_prop] theorem formulaOr {As : α → List (Formula W)} (hAs : PolyTime As) :
    PolyTime (fun x => Formula.or (As x)) := by
  unfold Formula.or
  fun_prop

@[fun_prop] theorem xor3 {a b c : α → Formula W} (ha : PolyTime a) (hb : PolyTime b)
    (hc : PolyTime c) : PolyTime (fun x => ArithImpl.xor3 (a x) (b x) (c x)) := by
  bitseq_cert [ArithImpl.xor3]

@[fun_prop] theorem maj3 {a b c : α → Formula W} (ha : PolyTime a) (hb : PolyTime b)
    (hc : PolyTime c) : PolyTime (fun x => ArithImpl.maj3 (a x) (b x) (c x)) := by
  bitseq_cert [ArithImpl.maj3]

@[fun_prop] theorem iffSeqs {F G : α → Formula W} (hF : PolyTime F) (hG : PolyTime G) :
    PolyTime (fun x => Formula.iffSeqs (F x) (G x)) := by
  bitseq_cert [Formula.iffSeqs]

/-- `List.range' a n`, both numbers in unary. -/
@[fun_prop] theorem range' {a n : α → ℕ} (ha : PolyTime a) (hn : PolyTime n) :
    PolyTime (fun x => List.range' (a x) (n x)) := by
  bitseq_cert [List.range'_eq_map_range]

/-! ### Vectors of atoms -/

/-- A vector `![a, …]` whose entries are polynomial-time, at a fixed index. -/
@[fun_prop, blueprint "uni:poly-time-vec-cons"
  (statement := /-- If $x\mapsto a(x)$ and, for every index $w<n$, $x\mapsto\theta_x(w)$ are
    polynomial-time, then so is $x\mapsto(a(x),\theta_x(0),\dots,\theta_x(n-1))_v$ for every
    index $v\le n$. Hence the substitution of a step from an abstract law is polynomial-time
    atom by atom. -/)]
theorem vecCons {n : ℕ} {a : α → β} {θ : α → Fin n → β} (v : Fin (n + 1))
    (ha : PolyTime a) (hθ : ∀ w, PolyTime fun x => θ x w) :
    PolyTime (fun x => Matrix.vecCons (a x) (θ x) v) := by
  refine Fin.cases ?_ (fun w => ?_) v
  · simpa only [Matrix.cons_val_zero] using ha
  · simpa only [Matrix.cons_val_succ] using hθ w

end PolyTime

/-! ### Operations on bit sequences -/

namespace ArithImpl

variable {X Y : α → BitSeq W} {i j n a b : α → ℕ}

@[fun_prop] theorem bnot_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i) :
    PolyTime (fun x => bnot (X x) (i x)) := by
  bitseq_cert [bnot]

@[fun_prop] theorem carryTerm_polyTime' (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime (fun x => carryTerm (X x) (Y x) (i x) (j x)) := by
  bitseq_cert [carryTerm]

/-- The carries, in compositional form: at every index that is a polynomial-time function of
the input. -/
@[fun_prop, blueprint "uni:carry-poly-time-comp"
  (statement := /-- \emph{Compositional form of a certificate of an operation on bit sequences.}
    If the bits $(x,i)\mapsto X_x(i)$, $(x,i)\mapsto Y_x(i)$ of two bit sequences that depend on
    the input $x$ are polynomial-time ($i$ in unary) and $x\mapsto i(x)$ is polynomial-time,
    then so is $x\mapsto C_{i(x)}(X_x,Y_x)$. In this form the certificate tactic applies the
    lemma at every index and to operands that are values of other operations. -/)]
theorem carry_polyTime' (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) :
    PolyTime (fun x => carry (X x) (Y x) (i x)) := by
  bitseq_cert [carry]

@[fun_prop] theorem uadd_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) :
    PolyTime (fun x => uadd (X x) (Y x) (i x)) := by
  bitseq_cert [uadd]

@[fun_prop] theorem borrow_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) :
    PolyTime (fun x => borrow (X x) (Y x) (i x)) := by
  bitseq_cert [borrow]

@[fun_prop] theorem usub_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) :
    PolyTime (fun x => usub (X x) (Y x) (i x)) := by
  bitseq_cert [usub]

@[fun_prop] theorem ult_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime (fun x => ult (X x) (Y x) (n x)) := by
  bitseq_cert [ult]

@[fun_prop] theorem eqSeqs_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime (fun x => BitSeq.eqSeqs (X x) (Y x) (n x)) := by
  bitseq_cert [BitSeq.eqSeqs]

@[fun_prop] theorem zeroSeqs_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime (fun x => BitSeq.zeroSeqs (X x) (a x) (b x)) := by
  bitseq_cert [BitSeq.zeroSeqs]

/-- The shift of a bit sequence, in compositional form. -/
@[fun_prop] theorem shift_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime a) (hi : PolyTime i) :
    PolyTime (fun x => BitSeq.shift (a x) (X x) (i x)) := by
  bitseq_cert [BitSeq.shift]

end ArithImpl

/-! ### Generators of the law tools -/

attribute [fun_prop] PTK.stepOfAbstract.gen_polyTime

end TC0SubExp
