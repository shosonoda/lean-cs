import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Pilot.FormulaModel

/-!
# Certificates of the operations of the addition family and of interfaces (stage U3, part O)

`fun_prop` lemmas, in the compositional form, for the definitions of
`TC0SubExp/ArithImpl/AddDefs.lean`, `AddLawDefs.lean`, `TallyDefs.lean` and of the interfaces
(`TC0SubExp/Defs/Arith.lean`) that return a formula, a bit sequence, a list, a sequent, a number
or an interface; for a law, its hypotheses and its conclusions.

* **Interface operands** `x : (ξ : α) → Interface U (B ξ)` are given by the two hypotheses
  `PolyTime fun ξ => (x ξ).sign` and `PolyTime fun ξ => (x ξ).mags` (as in the certificate files
  of part CS). `fun_prop` does not reindex such a hypothesis by itself (from `(x ξ).sign` to
  `(x p.1).sign`): the two lemmas `Interface.sign_comp_fst_polyTime`,
  `Interface.mags_comp_fst_polyTime` do it (the form `(x (g y).1)`, as `pow2_comp_fst`).
* The bit `i` of the magnitude is `magSeq x i = x.mags.getD i ⊥` (`magSeq_eq_getD`), and the
  magnitude list of an interface is the map of `magSeq` over a range (`Interface.mags_eq_map`):
  every operation on interfaces reduces to the two hypotheses. An operation whose value is an
  interface has a lemma `…_mags_polyTime`; its sign bit needs none, since `fun_prop` reduces the
  projection `.sign` of a structure instance (`normI`, `addI`, `Interface.neg`, `pad`, `subst`,
  `fint`) by itself, as it reduces the projections `.hyps`, `.concl` of the laws of
  `AddLawDefs.lean` (no lemma either: a lemma about `(L …).hyps` is indexed under the head of
  the reduced value, `++`, and slows down every goal with an append).
* No `fun_prop` lemma unifies with every projection: a lemma about `(Interface.neg x).mags` or
  `(x.pad h).sign` would (the value reduces to the projection of `x`) and makes `fun_prop` loop.
  The proof argument of `pad` is not found by unification: a pad to the maximum of two widths has
  tagged lemmas; for a pad by a datum `h`, rewrite with `Interface.pad_mags_eq`, `posPart_pad`,
  `negPart_pad`, `magSeq_pad`, or add `Interface.pad_mags_polyTime` as a local hypothesis.
* The bit sequences of the operations on bit sequences are certified at an index
  (`op … (i ξ)`), the operands with uncurried hypotheses, as in `Tactic/BitSeqLemmas.lean`.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

section

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-! ### Interface operands -/

section Operand

variable {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}

/-- The sign bit of an interface operand at a reindexed input (`fun_prop` does not reindex the
hypothesis by itself). -/
@[fun_prop] theorem Interface.sign_comp_fst_polyTime {β γ : Type} [HasCode β] [HasCode γ]
    {g : β → α × γ} (hs : PolyTime fun ξ => (x ξ).sign) (hg : PolyTime g) :
    PolyTime fun y => (x (g y).1).sign :=
  PolyTime.comp (f := fun ξ => (x ξ).sign) hs (PolyTime.fst hg)

/-- The magnitude bits of an interface operand at a reindexed input. -/
@[fun_prop] theorem Interface.mags_comp_fst_polyTime {β γ : Type} [HasCode β] [HasCode γ]
    {g : β → α × γ} (hm : PolyTime fun ξ => (x ξ).mags) (hg : PolyTime g) :
    PolyTime fun y => (x (g y).1).mags :=
  PolyTime.comp (f := fun ξ => (x ξ).mags) hm (PolyTime.fst hg)

end Operand

end

/-- The magnitude bit `i` (`⊥` above the width) is an entry of the list of the magnitude bits. -/
theorem magSeq_eq_getD {V : Type*} {B : ℕ} (x : Interface V B) (i : ℕ) :
    magSeq x i = x.mags.getD i Formula.bot := by
  unfold magSeq Interface.mags
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.1 h]

/-- A magnitude bit below the width is the bit of `magSeq` (to rewrite a generator with a case
distinction `if h : i < B then … x.mag ⟨i, h⟩ … else …` into one on `magSeq`, then `ite`). -/
theorem Interface.mag_eq_magSeq {V : Type*} {B : ℕ} (x : Interface V B) (i : ℕ) (h : i < B) :
    x.mag ⟨i, h⟩ = magSeq x i := by
  simp [magSeq, h]

/-- The list of the magnitude bits of an interface whose bit `i` is `g i`, as a map over a
range. -/
theorem Interface.mags_eq_map_of {V : Type*} {B : ℕ} (x : Interface V B) (g : ℕ → Formula V)
    (h : ∀ i (hi : i < B), x.mag ⟨i, hi⟩ = g i) : x.mags = (List.range B).map g := by
  refine List.ext_getElem (by simp [Interface.mags]) fun i h₁ _ => ?_
  have hi : i < B := by simpa [Interface.mags] using h₁
  simp only [Interface.mags, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact h i hi

/-- The list of the magnitude bits of an interface, as a map over a range. -/
theorem Interface.mags_eq_map {V : Type*} {B : ℕ} (x : Interface V B) :
    x.mags = (List.range B).map (magSeq x) :=
  Interface.mags_eq_map_of x _ fun i hi => by simp [magSeq, hi]

/-- The sign bit of a padded interface (a `simp` lemma for the certificates: `fun_prop` cannot
discharge the proof argument of `pad` after a reindexing). -/
theorem Interface.pad_sign_eq {V : Type*} {B B' : ℕ} (x : Interface V B) (h : B ≤ B') :
    (x.pad h).sign = x.sign := rfl

/-- The magnitude bits of a padded interface, without the proof argument (with `magSeq_pad`,
`posPart_pad`, `negPart_pad` of `ArithImpl/AddSem.lean`, the `simp` set that removes `pad`
from a certificate goal). -/
theorem Interface.pad_mags_eq {V : Type*} {B B' : ℕ} (x : Interface V B) (h : B ≤ B') :
    (x.pad h).mags = (List.range B').map (magSeq x) :=
  Interface.mags_eq_map_of _ _ fun _ _ => rfl

/-- The equality judgement of two interfaces, over a range. -/
theorem Interface.eqSeqs_eq {V : Type*} {B B' : ℕ} (x : Interface V B) (y : Interface V B') :
    Interface.eqSeqs x y = Formula.iffSeqs x.sign y.sign ++ (List.range (max B B')).flatMap fun i =>
      Formula.iffSeqs (magSeq x i) (magSeq y i) := by
  rw [Interface.eqSeqs, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  rfl

universe u in
mutual
/-- The size of a formula is the number of its subformula occurrences. -/
theorem size_eq_length {V : Type u} : ∀ C : Formula V, C.size = C.subformulas.length
  | .var _ => by simp [Formula.size]
  | .neg A => by
    rw [Formula.size, Formula.subformulas_neg, List.length_cons, size_eq_length A]
  | .thr _ As => by
    rw [Formula.size, Formula.subformulas, List.length_cons, sizeList_eq_length' As]
/-- The total size of a list of formulas is the number of its subformula occurrences. -/
theorem sizeList_eq_length' {V : Type u} :
    ∀ As : List (Formula V), Formula.sizeList As = (Formula.subformulasList As).length
  | [] => by simp [Formula.sizeList, Formula.subformulasList]
  | A :: As => by
    rw [Formula.sizeList, Formula.subformulasList, List.length_append, size_eq_length A,
      sizeList_eq_length' As]
end

/-- The total size of a list of formulas is the number of its subformula occurrences. -/
theorem sizeList_eq_length {V : Type*} (As : List (Formula V)) :
    Formula.sizeList As = (As.flatMap Formula.subformulas).length := by
  rw [sizeList_eq_length', Formula.subformulasList_eq_flatMap]

/-- The magnitude bits of the normal form of a difference. -/
theorem normI_mags_eq {V : Type*} (P N : BitSeq V) (W : ℕ) :
    (normI P N W).mags = (List.range W).map fun i => mux (ult P N W) (usub N P i) (usub P N i) :=
  Interface.mags_eq_map_of _ _ fun _ _ => rfl

/-- The rows of a list of bit sequences give the weighted list. -/
theorem wlist_eq {V : Type*} (Xs : List (BitSeq V)) (a b : ℕ) :
    wlist Xs a b = (List.range Xs.length).flatMap fun k => (List.range b).flatMap fun j =>
      List.replicate (2 ^ j) ((Xs.map fun X => X (a + j)).getD k Formula.bot) := by
  induction Xs with
  | nil => simp [wlist]
  | cons X Xs ih =>
    rw [wlist, List.flatMap_cons, ← wlist, ih, List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp [wblock]

section

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-! ### Signed numbers: magnitude, positive and negative parts -/

section Signed

variable {B : α → ℕ} {x y : (ξ : α) → Interface U (B ξ)} {i : α → ℕ}

/-- The magnitude of an interface as a bit sequence. -/
@[fun_prop] theorem magSeq_polyTime (hm : PolyTime fun ξ => (x ξ).mags) (hi : PolyTime i) :
    PolyTime fun ξ => magSeq (x ξ) (i ξ) := by
  have h : PolyTime fun ξ => (x ξ).mags.getD (i ξ) Formula.bot := by fun_prop
  exact h.congr fun ξ => (magSeq_eq_getD _ _).symm

/-- The positive part of an interface. -/
@[fun_prop] theorem posPart_polyTime (hs : PolyTime fun ξ => (x ξ).sign)
    (hm : PolyTime fun ξ => (x ξ).mags) (hi : PolyTime i) :
    PolyTime fun ξ => posPart (x ξ) (i ξ) := by
  unfold posPart; fun_prop

/-- The negative part of an interface. -/
@[fun_prop] theorem negPart_polyTime (hs : PolyTime fun ξ => (x ξ).sign)
    (hm : PolyTime fun ξ => (x ξ).mags) (hi : PolyTime i) :
    PolyTime fun ξ => negPart (x ξ) (i ξ) := by
  unfold negPart; fun_prop

end Signed

/-! ### Formulas and bit sequences of `AddDefs` -/

section BitSeq

variable {X Y : α → BitSeq U} {a b c : α → Formula U} {i n : α → ℕ}

/-- The equivalence of two formulas as a formula. -/
@[fun_prop] theorem biff_polyTime (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => biff (a ξ) (b ξ) := by
  unfold biff; fun_prop

/-- The constant bit sequence `⊥`. -/
@[fun_prop] theorem BitSeq.zero_polyTime :
    PolyTime fun ξ => (BitSeq.zero : BitSeq U) (i ξ) := by
  unfold BitSeq.zero; fun_prop

/-- The substitution into a bit sequence (from the substitution primitive). -/
@[fun_prop] theorem BitSeq.subst_polyTime [PolyTimeFormulaPrims] {W : Type} [HasCode W]
    {θ : α → U → Formula W} (hθ : PolyTime fun p : α × U => θ p.1 p.2)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i) :
    PolyTime fun ξ => BitSeq.subst (θ ξ) (X ξ) (i ξ) := by
  unfold BitSeq.subst; fun_prop

/-- The comparison `X ≤ Y` of the first `n` bits. -/
@[fun_prop] theorem ule_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => ule (X ξ) (Y ξ) (n ξ) := by
  bitseq_cert [ule]

/-- The equality `X = Y` of the first `n` bits. -/
@[fun_prop] theorem ueq_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => ueq (X ξ) (Y ξ) (n ξ) := by
  bitseq_cert [ueq]

/-- The magnitude bits of the normal form of a difference. -/
@[fun_prop] theorem normI_mags_polyTime {P N : α → BitSeq U} {W : α → ℕ}
    (hP : PolyTime fun p : α × ℕ => P p.1 p.2) (hN : PolyTime fun p : α × ℕ => N p.1 p.2)
    (hW : PolyTime W) : PolyTime fun ξ => (normI (P ξ) (N ξ) (W ξ)).mags := by
  have h : PolyTime fun ξ => (List.range (W ξ)).map fun i =>
      mux (ult (P ξ) (N ξ) (W ξ)) (usub (N ξ) (P ξ) i) (usub (P ξ) (N ξ) i) := by fun_prop
  exact h.congr fun _ => (normI_mags_eq _ _ _).symm

end BitSeq

section AddI

variable {B : α → ℕ} {x y : (ξ : α) → Interface U (B ξ)}

/-- The magnitude bits of the signed sum. -/
@[fun_prop] theorem addI_mags_polyTime (hB : PolyTime B) (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hys : PolyTime fun ξ => (y ξ).sign)
    (hym : PolyTime fun ξ => (y ξ).mags) : PolyTime fun ξ => (addI (x ξ) (y ξ)).mags := by
  unfold addI; fun_prop

end AddI

/-! ### Operations on interfaces (`Defs/Arith.lean`) -/

section Interface

variable {B B' : α → ℕ} {x : (ξ : α) → Interface U (B ξ)} {y : (ξ : α) → Interface U (B' ξ)}

/-- All bits of an interface. -/
@[fun_prop] theorem Interface.bits_polyTime (hs : PolyTime fun ξ => (x ξ).sign)
    (hm : PolyTime fun ξ => (x ξ).mags) : PolyTime fun ξ => (x ξ).bits := by
  unfold Interface.bits; fun_prop

/-- The paper's canonicality formula. -/
@[fun_prop] theorem Interface.canFormula_polyTime (hs : PolyTime fun ξ => (x ξ).sign)
    (hm : PolyTime fun ξ => (x ξ).mags) : PolyTime fun ξ => (x ξ).canFormula := by
  unfold Interface.canFormula; fun_prop

/-- The equality judgement of two interfaces. -/
@[fun_prop] theorem Interface.eqSeqs_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => x ξ ≐ y ξ := by
  have h : PolyTime fun ξ => Formula.iffSeqs (x ξ).sign (y ξ).sign ++
      (List.range (max (B ξ) (B' ξ))).flatMap fun i =>
        Formula.iffSeqs (magSeq (x ξ) i) (magSeq (y ξ) i) := by fun_prop
  exact h.congr fun _ => (Interface.eqSeqs_eq _ _).symm

/-- The magnitude bits of a padded interface. Not a `fun_prop` lemma: `fun_prop` cannot
discharge its proof argument after a reindexing. A certificate adds it as a local hypothesis
(`have := Interface.pad_mags_polyTime (h := h) hB' hm`), which `fun_prop` reindexes with
`Interface.mags_comp_fst_polyTime`. -/
theorem Interface.pad_mags_polyTime {h : ∀ ξ, B ξ ≤ B' ξ} (hB' : PolyTime B')
    (hm : PolyTime fun ξ => (x ξ).mags) : PolyTime fun ξ => ((x ξ).pad (h ξ)).mags := by
  have h' : PolyTime fun ξ => (List.range (B' ξ)).map (magSeq (x ξ)) := by fun_prop
  exact h'.congr fun ξ => (Interface.pad_mags_eq _ _).symm

/-- The magnitude bits of an interface padded to the maximum with another width (the proof
argument is a term, so `fun_prop` needs no discharger). -/
@[fun_prop] theorem Interface.pad_max_left_mags_polyTime {C : α → ℕ} (hB : PolyTime B)
    (hC : PolyTime C) (hm : PolyTime fun ξ => (x ξ).mags) :
    PolyTime fun ξ => ((x ξ).pad (le_max_left (B ξ) (C ξ))).mags := by
  have h' : PolyTime fun ξ => (List.range (max (B ξ) (C ξ))).map (magSeq (x ξ)) := by fun_prop
  exact h'.congr fun ξ => (Interface.pad_mags_eq _ _).symm

/-- The magnitude bits of an interface padded to the maximum with another width (on the right). -/
@[fun_prop] theorem Interface.pad_max_right_mags_polyTime {C : α → ℕ} (hB : PolyTime B)
    (hC : PolyTime C) (hm : PolyTime fun ξ => (x ξ).mags) :
    PolyTime fun ξ => ((x ξ).pad (le_max_right (C ξ) (B ξ))).mags := by
  have h' : PolyTime fun ξ => (List.range (max (C ξ) (B ξ))).map (magSeq (x ξ)) := by fun_prop
  exact h'.congr fun ξ => (Interface.pad_mags_eq _ _).symm

/-- The sign bit of a constant interface, from the sign test of the constant. -/
@[fun_prop] theorem Interface.const_sign_polyTime {c : α → ℤ}
    (hc : PolyTime fun ξ => decide (c ξ < 0)) :
    PolyTime fun ξ => (Interface.const (B ξ) (c ξ) : Interface U (B ξ)).sign := by
  have h : PolyTime fun ξ => bif decide (c ξ < 0) then (Formula.top : Formula U)
      else Formula.bot := PolyTime.cond hc (PolyTime.const _) (PolyTime.const _)
  refine h.congr fun ξ => ?_
  by_cases hξ : c ξ < 0 <;> simp [Interface.const, hξ]

/-- The magnitude bits of a constant interface, from the absolute value of the constant
(in unary) and the bit test. -/
@[fun_prop] theorem Interface.const_mags_polyTime [PolyTimeNatPrims] {c : α → ℤ}
    (hB : PolyTime B) (hc : PolyTime fun ξ => (c ξ).natAbs) :
    PolyTime fun ξ => (Interface.const (B ξ) (c ξ) : Interface U (B ξ)).mags := by
  have hc' : PolyTime fun p : α × ℕ => (c p.1).natAbs :=
    PolyTime.comp (f := fun ξ => (c ξ).natAbs) hc (PolyTime.fst PolyTime.id')
  have h : PolyTime fun ξ => (List.range (B ξ)).map fun i =>
      bif (c ξ).natAbs.testBit i then (Formula.top : Formula U) else Formula.bot := by fun_prop
  refine h.congr fun ξ => (Interface.mags_eq_map_of _ _ fun i _ => ?_).symm
  simp only [Interface.const]
  cases hb : (c ξ).natAbs.testBit i <;> simp

/-- The magnitude bits of a substituted interface (from the substitution primitive). -/
@[fun_prop] theorem Interface.subst_mags_polyTime [PolyTimeFormulaPrims] {W : Type} [HasCode W]
    {θ : α → U → Formula W} (hθ : PolyTime fun p : α × U => θ p.1 p.2)
    (hm : PolyTime fun ξ => (x ξ).mags) : PolyTime fun ξ => ((x ξ).subst (θ ξ)).mags := by
  have hθ' : PolyTime fun q : (α × Formula U) × U => θ q.1.1 q.2 :=
    PolyTime.comp (f := fun p : α × U => θ p.1 p.2) (g := fun q : (α × Formula U) × U =>
      (q.1.1, q.2)) hθ (by fun_prop)
  have h : PolyTime fun ξ => (x ξ).mags.map fun A => A.subst (θ ξ) :=
    PolyTime.map (f := fun ξ A => A.subst (θ ξ)) (by fun_prop) hm
  refine h.congr fun ξ => ?_
  simp only [Interface.mags, Interface.subst, List.map_ofFn]
  rfl

end Interface

/-! ### Laws, sequents and bit sequences of `AddLawDefs` -/

section Laws

/-- The formulas of a law, from its hypotheses and conclusions. -/
@[fun_prop] theorem Law.formulas_polyTime [DecidableEq (Sequent U)] [PolyTimeSeqPrims U]
    {L : α → Law U} (hh : PolyTime fun ξ => (L ξ).hyps) (hc : PolyTime fun ξ => (L ξ).concl) :
    PolyTime fun ξ => (L ξ).formulas := by
  unfold Law.formulas; fun_prop

/-- A sequent as one formula. -/
@[fun_prop] theorem Sequent.toFormula_polyTime [DecidableEq (Sequent U)] [PolyTimeSeqPrims U]
    {S : α → Sequent U} (hS : PolyTime S) : PolyTime fun ξ => (S ξ).toFormula := by
  unfold Sequent.toFormula; fun_prop

/-- The formal bit sequence `t`. -/
@[fun_prop] theorem fseq_polyTime {t i : α → ℕ} (ht : PolyTime t) (hi : PolyTime i) :
    PolyTime fun ξ => fseq (t ξ) (i ξ) := by
  unfold fseq; fun_prop

/-- The magnitude bits of the formal interface `t`. -/
@[fun_prop] theorem fint_mags_polyTime {t B : α → ℕ} (ht : PolyTime t) (hB : PolyTime B) :
    PolyTime fun ξ => (fint (t ξ) (B ξ)).mags := by
  have h : PolyTime fun ξ => (List.range (B ξ)).map fun i => Formula.var (t ξ, i + 1) := by
    fun_prop
  exact h.congr fun _ => (Interface.mags_eq_map_of _ _ fun _ _ => rfl).symm

/-- The weighted list of a list of bit sequences, given by its rows
(`(Xs x).map fun X => X i`, as in the certificate files of part CS); relative to the power
`2 ^ b` of the block length, as `wblock_polyTime`. -/
@[fun_prop] theorem wlist_polyTime [PolyTimeNatPrims] {Xs : α → List (BitSeq U)} {a b : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (ha : PolyTime a)
    (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x) :
    PolyTime fun ξ => wlist (Xs ξ) (a ξ) (b ξ) := by
  have hn : PolyTime fun q : (α × ℕ) × ℕ => min (2 ^ b q.1.1) (2 ^ q.2) :=
    PTK.SumLawsCountCert.pow2Min_polyTime (N := fun q : (α × ℕ) × ℕ => 2 ^ b q.1.1)
      (PolyTime.comp (f := fun x => 2 ^ b x) (g := fun q : (α × ℕ) × ℕ => q.1.1) hB
        (by fun_prop)) (by fun_prop)
  have hrow : PolyTime fun q : (α × ℕ) × ℕ => (Xs q.1.1).map fun X => X (a q.1.1 + q.2) :=
    PolyTime.comp (f := fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
      (g := fun q : (α × ℕ) × ℕ => (q.1.1, a q.1.1 + q.2)) hXs (by fun_prop)
  have hlen : PolyTime fun ξ => ((Xs ξ).map fun X => X 0).length :=
    PolyTime.length (PolyTime.comp (f := fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
      (g := fun ξ => (ξ, 0)) hXs (by fun_prop))
  have hy : PolyTime fun q : (α × ℕ) × ℕ =>
      ((Xs q.1.1).map fun X => X (a q.1.1 + q.2)).getD q.1.2 Formula.bot :=
    PolyTime.getD hrow (by fun_prop) (PolyTime.const _)
  have h : PolyTime fun ξ => (List.range ((Xs ξ).map fun X => X 0).length).flatMap fun k =>
      (List.range (b ξ)).flatMap fun j => List.replicate (min (2 ^ b ξ) (2 ^ j))
        (((Xs ξ).map fun X => X (a ξ + j)).getD k Formula.bot) :=
    PolyTime.flatMap (PolyTime.flatMap
      (PTK.LawCalcIndCert.replicate_polyTime hn hy) (by fun_prop)) (PolyTime.range hlen)
  refine h.congr fun ξ => ?_
  rw [wlist_eq, List.length_map]
  refine List.flatMap_congr fun k _ => List.flatMap_congr fun j hj => ?_
  rw [min_eq_right (Nat.pow_le_pow_right two_pos (List.mem_range.1 hj).le)]

end Laws

/-- The sum of a list of unary numbers (the length of the concatenation of their ranges). -/
@[fun_prop] theorem natListSum_polyTime {l : α → List ℕ} (hl : PolyTime l) :
    PolyTime fun ξ => (l ξ).sum := by
  have h : PolyTime fun ξ => ((l ξ).flatMap fun n => List.range n).length := by fun_prop
  refine h.congr fun ξ => ?_
  induction l ξ with
  | nil => rfl
  | cons n t ih => simp [List.flatMap_cons, ih]

end

/-! ### Sizes (in a model for formulas: the number of subformula occurrences) -/

section Size

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U]

/-- The size of a formula. -/
@[fun_prop] theorem Formula.size_polyTime {C : α → Formula U} (hC : PolyTime C) :
    PolyTime fun ξ => (C ξ).size := by
  have h : PolyTime fun ξ => (C ξ).subformulas.length := by fun_prop
  exact h.congr fun ξ => (size_eq_length _).symm

/-- The total size of a list of formulas. -/
@[fun_prop] theorem Formula.sizeList_polyTime {As : α → List (Formula U)} (hAs : PolyTime As) :
    PolyTime fun ξ => Formula.sizeList (As ξ) := by
  have h : PolyTime fun ξ => ((As ξ).flatMap Formula.subformulas).length := by fun_prop
  exact h.congr fun ξ => (sizeList_eq_length _).symm

/-- The size of a sequent. -/
@[fun_prop] theorem Sequent.size_polyTime {S : α → Sequent U} (hS : PolyTime S) :
    PolyTime fun ξ => (S ξ).size := by
  unfold Sequent.size; fun_prop

/-- The size of an interface. -/
@[fun_prop] theorem Interface.size_polyTime {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    (hs : PolyTime fun ξ => (x ξ).sign) (hm : PolyTime fun ξ => (x ξ).mags) :
    PolyTime fun ξ => (x ξ).size := by
  unfold Interface.size; fun_prop

/-- The size of a law, from its hypotheses and conclusions. -/
@[fun_prop] theorem Law.size_polyTime {L : α → Law U} (hh : PolyTime fun ξ => (L ξ).hyps)
    (hc : PolyTime fun ξ => (L ξ).concl) : PolyTime fun ξ => (L ξ).size := by
  unfold Law.size; fun_prop

end Size

end ArithImpl

end TC0SubExp
