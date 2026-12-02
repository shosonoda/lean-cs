import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsCountCert

/-!
# Certificates of the generators of `Arith/LawCalcInd.lean` (stage U3, part Cb)

Every generator of the twin `TC0SubExp/Uniform/Arith/LawCalcInd.lean` that is certified here is
polynomial-time in the model of the context (`PolyTimeLawModel`), as a function of its data, in
the compositional form (one hypothesis per argument, families
uncurried, tagged `@[fun_prop]`). The generators are unfolded by `delta` (no equation lemma of a
definition of another module is realized here).

* Tests on numbers and on formulas are derived from the interface: `≤`, `=` on unary numbers
  from `<`; equality of formulas and of variables from the equality test on sequents
  (`PolyTimeListModel.upTo`, `Pilot/ByCases.lean`).
* The bit test `Nat.testBit` is the primitive `PolyTimeNatPrims` of `SumLawsCountCert.lean`.
* New `Prop` classes: `PolyTimeFormulaPrims` (the variable occurrences, the truth value and the
  substitution of a formula) and `PolyTimeEvalGen` (the certificate of the flat evaluation
  generator `PTK.evalGenFlat` of `Pilot/FlatTools.lean`, part E). `decSeqSubst.gen` and
  `eqSeqsSelSeqOfNat.gen` are certified relative to them; in a model for formulas both are
  instances (`Pilot/FormulaModel.lean`).
* Not certified: `substCongr.gen` and `iffSeqsSubstCongr.gen` (a recursion on formulas, with
  pairs of derivations and a truncation `upTo` at each threshold; the interface has no recursion
  on formulas).
* Recursions: `congFam.pack` (on a list, `PolyTime.listRecAppend`), `thrCongrStep.gen` (cases on
  a number, `PolyTime.natCases`); the search of `countThrRangeDecSeq.fam` is a `flatMap`
  followed by `headD`.
-/

namespace TC0SubExp

open Formula ArithImpl

/-- The primitives on formulas that the interface classes lack and that the generator of the
evaluation in a decided state (`decSeqSubst.gen`) uses: the list of variable occurrences, the
truth value under an assignment that may depend on the input, and the substitution. -/
@[blueprint "uni:poly-time-formula-prims"
  (statement := /-- The \emph{primitives on formulas} of a model of polynomial-time
    computation: the list $\mathrm{vars}(C)$ of the variable occurrences of a formula, the truth
    value $\sigma(C)$ under an assignment $\sigma$ and the substitution $C\theta$ are
    polynomial-time, the last two in $C$ and in a polynomial-time family $\sigma$ or
    $\theta$. -/)]
class PolyTimeFormulaPrims [PolyTimeModel] : Prop where
  /-- The variable occurrences of a formula. -/
  vars : ∀ {W : Type} [HasCode W], PolyTime fun C : Formula W => C.vars
  /-- The truth value under an assignment that may depend on the input. -/
  eval : ∀ {α W : Type} [HasCode α] [HasCode W] {σ : α → W → Bool} {C : α → Formula W},
    PolyTime (fun p : α × W => σ p.1 p.2) → PolyTime C → PolyTime fun x => (C x).eval (σ x)
  /-- The substitution, which may depend on the input. -/
  subst : ∀ {α W W' : Type} [HasCode α] [HasCode W] [HasCode W'] {θ : α → W → Formula W'}
    {C : α → Formula W}, PolyTime (fun p : α × W => θ p.1 p.2) → PolyTime C →
      PolyTime fun x => (C x).subst (θ x)

/-- The certificate of the flat evaluation generator `PTK.evalGenFlat` of `Pilot/FlatTools.lean`
(a `flatMap` over the subformula occurrences), which the list classes do not provide: the
certificate of `decSeqSubst.gen` is stated relative to it. In a model for formulas it is an
instance (`Pilot/FormulaModel.lean`). -/
class PolyTimeEvalGen [PolyTimeModel] : Prop where
  /-- The evaluation generator is polynomial-time. -/
  evalGen : ∀ {α W : Type} [HasCode α] [HasCode W] [DecidableEq W] {σ : α → W → Bool}
    {xs : α → List W} {C : α → Formula W}, PolyTime (fun p : α × W => σ p.1 p.2) →
      PolyTime xs → PolyTime C → PolyTime fun x => PTK.evalGenFlat (σ x) (xs x) (C x)

namespace PTK

section Cert

variable [PolyTimeLawModel] {α V ι : Type} [HasCode α] [HasCode V] [HasCode ι]

/-! ### Tests -/

namespace LawCalcIndCert

open SumLawsCountCert

/-- A negated decided proposition. -/
@[fun_prop] theorem decide_not_polyTime {p : α → Prop} [DecidablePred p]
    (hp : PolyTime fun x => decide (p x)) : PolyTime fun x => decide (¬p x) := by
  have h : PolyTime fun x => bif decide (p x) then false else true :=
    PolyTime.cond hp (PolyTime.const false) (PolyTime.const true)
  exact h.congr fun x => by by_cases hp : p x <;> simp [hp]

/-- Equality of unary numbers. -/
@[fun_prop] theorem decide_natEq_polyTime {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => decide (m x = n x) :=
  (decide_and_polyTime (p := fun x => m x ≤ n x) (q := fun x => n x ≤ m x) (by fun_prop)
    (by fun_prop)).congr fun x => by simp [le_antisymm_iff]

/-- Equality of variables, from the equality test on sequents. -/
@[fun_prop] theorem decide_varEq_polyTime [DecidableEq V] {v w : α → V} (hv : PolyTime v)
    (hw : PolyTime w) : PolyTime fun x => decide (v x = w x) :=
  (decide_formulaEq_polyTime (A := fun x => var (v x)) (B := fun x => var (w x))
    (by fun_prop) (by fun_prop)).congr fun x => by simp

/-- `List.replicate`, as a map over a range. -/
@[fun_prop] theorem replicate_polyTime {β : Type} [HasCode β] {c : α → ℕ} {y : α → β}
    (hc : PolyTime c) (hy : PolyTime y) : PolyTime fun x => List.replicate (c x) (y x) := by
  have h : PolyTime fun x => (List.range (c x)).map fun _ => y x := by fun_prop
  exact h.congr fun x => by simp

/-- The conjunction "exactly `v`". -/
@[fun_prop] theorem exact_polyTime {v : α → ℕ} {As : α → List (Formula V)} (hv : PolyTime v)
    (hAs : PolyTime As) : PolyTime fun x => Formula.exact (v x) (As x) := by
  have h : PolyTime fun x => Formula.and [thr (v x) (As x), neg (thr (v x + 1) (As x))] := by
    fun_prop
  exact h.congr fun _ => rfl

/-- The sequents of an indicator family. -/
@[fun_prop] theorem oneHotSeqs_polyTime {ρ : α → ℕ → Formula V} {k : α → ℕ}
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (hk : PolyTime k) :
    PolyTime fun x => oneHotSeqs (ρ x) (k x) := by
  delta oneHotSeqs
  bitseq_cert

/-- The congruence sequent of the threshold. -/
@[fun_prop] theorem congSeq_polyTime {Γ As Bs : α → List (Formula V)} {i : α → ℕ}
    (hΓ : PolyTime Γ) (hAs : PolyTime As) (hBs : PolyTime Bs) (hi : PolyTime i) :
    PolyTime fun x => congSeq (Γ x) (As x) (Bs x) (i x) := by
  delta congSeq
  fun_prop

end LawCalcIndCert

open LawCalcIndCert SumLawsCountCert

variable {Γ As Bs : α → List (Formula V)} {A B F G : α → Formula V}
  {π π₁ π₂ : α → Derivation V} {πs πs₁ πs₂ : α → List (Derivation V)}
  {i j k r b c u v n m : α → ℕ} {hs : α → List (Sequent V)}

/-! ### Unrolled induction and decided formulas -/

/-- Certificate of the generator of `RealizesAll.iterate`. -/
@[fun_prop, blueprint "uni:iterate-gen-poly-time"
  (statement := /-- The generator of the unrolled induction is polynomial-time in the family of
    the invariants, the number of steps (in unary), the base derivation and the family of the
    steps. -/)]
theorem iterate.gen_polyTime {Inv : α → ℕ → List (Sequent V)}
    {σ : α → ℕ → Sequent V → Derivation V} (hInv : PolyTime fun p : α × ℕ => Inv p.1 p.2)
    (hn : PolyTime n) (hπ : PolyTime π)
    (hσ : PolyTime fun p : (α × ℕ) × Sequent V => σ p.1.1 p.1.2 p.2) :
    PolyTime fun x => iterate.gen (Inv x) (n x) (π x) (σ x) := by
  delta iterate.gen
  have h : PolyTime fun q : α × ℕ => (Inv q.1 (q.2 + 1)).flatMap fun S => σ q.1 q.2 S :=
    PolyTime.flatMap (f := fun (q : α × ℕ) (S : Sequent V) => σ q.1 q.2 S) hσ (by fun_prop)
  fun_prop

/-- Certificate of the generator of `Realizes.decSeq_intro`. -/
@[fun_prop] theorem decSeqIntro.gen_polyTime {p : α → Prop} [DecidablePred p]
    (hp : PolyTime fun x => decide (p x)) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => decSeqIntro.gen (p x) (π₁ x) (π₂ x) := by
  delta decSeqIntro.gen
  exact PolyTime.ite hp hπ₁ hπ₂

/-- Certificate of the generator of `Realizes.decSeq_not`. -/
@[fun_prop] theorem decSeqNot.gen_polyTime {p : α → Prop} [DecidablePred p]
    (hp : PolyTime fun x => decide (p x)) (hF : PolyTime F) (hπ : PolyTime π) :
    PolyTime fun x => decSeqNot.gen (p x) (F x) (π x) := by
  delta decSeqNot.gen
  exact PolyTime.ite hp (by fun_prop) (by fun_prop)

/-- Certificate of the generator of `Realizes.decSeq_ofNat` (relative to the bit test). -/
@[fun_prop] theorem decSeqOfNat.gen_polyTime [PolyTimeNatPrims] (hc : PolyTime c)
    (hi : PolyTime i) : PolyTime fun x => decSeqOfNat.gen V (c x) (i x) := by
  delta decSeqOfNat.gen
  bitseq_cert

/-- Certificate of the generator of `RealizesEach.iffSeqs_of_decSeq`. -/
@[fun_prop] theorem iffSeqsOfDecSeq.gen_polyTime {p : α → Prop} [DecidablePred p]
    (hp : PolyTime fun x => decide (p x)) (hF : PolyTime F) (hG : PolyTime G)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => iffSeqsOfDecSeq.gen (p x) (F x) (G x) (π₁ x) (π₂ x) := by
  delta iffSeqsOfDecSeq.gen
  exact PolyTime.ite hp (by fun_prop) (by fun_prop)

/-! ### Counts -/

/-- Certificate of the first generator of `Realizes.count_of_exact`. -/
@[fun_prop] theorem countOfExact.gen₁_polyTime (hv : PolyTime v) (hAs : PolyTime As)
    (hπ : PolyTime π) : PolyTime fun x => countOfExact.gen₁ (v x) (As x) (π x) := by
  delta countOfExact.gen₁
  bitseq_cert

/-- Certificate of the second generator of `Realizes.count_of_exact`. -/
@[fun_prop] theorem countOfExact.gen₂_polyTime (hv : PolyTime v) (hAs : PolyTime As)
    (hπ : PolyTime π) : PolyTime fun x => countOfExact.gen₂ (v x) (As x) (π x) := by
  delta countOfExact.gen₂
  bitseq_cert

/-- Certificate of the generator of `Realizes.decSeq_or_cons` (the two threshold lemmas at the
index `1` unfold to the lemmas of the pilot by `rfl`). -/
@[fun_prop] theorem decSeqOrCons.gen_polyTime [DecidableEq V] {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (hp : PolyTime fun x => decide (p x))
    (hq : PolyTime fun x => decide (q x)) (hA : PolyTime A) (hAs : PolyTime As)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => decSeqOrCons.gen (p x) (q x) (A x) (As x) (π₁ x) (π₂ x) := by
  have e₁ : ∀ (A : Formula V) As, thrConsWeaken'.gen A As 1 = thrConsWeaken.gen A As 0 :=
    fun _ _ => rfl
  have e₂ : ∀ (A : Formula V) As, thrConsLeft'.gen A As 1 = thrConsLeft.gen A As 0 :=
    fun _ _ => rfl
  delta decSeqOrCons.gen
  simp only [e₁, e₂]
  exact PolyTime.ite hp (by fun_prop) (PolyTime.ite hq (by fun_prop) (by fun_prop))

/-- Certificate of the generator of `Realizes.decSeq_thr_of_count`. -/
@[fun_prop] theorem decSeqThrOfCount.gen_polyTime [DecidableEq V] (hAs : PolyTime As)
    (hv : PolyTime v) (hu : PolyTime u) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => decSeqThrOfCount.gen (As x) (v x) (u x) (π₁ x) (π₂ x) := by
  delta decSeqThrOfCount.gen
  exact PolyTime.ite (decide_le_polyTime hu hv) (by fun_prop) (by fun_prop)

/-- Certificate of the realizers of `countThrRangeDecSeq.fam` (a search over the indices). -/
@[fun_prop] theorem countThrRangeDecSeq.fam_polyTime [DecidableEq V] {E : α → ℕ → Formula V}
    {π : α → ℕ → Prop} [∀ x, DecidablePred (π x)] {σ : α → ℕ → Derivation V}
    {P : α → Formula V × Bool} (hE : PolyTime fun p : α × ℕ => E p.1 p.2)
    (hπ : PolyTime fun p : α × ℕ => decide (π p.1 p.2)) (hm : PolyTime m)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) (hP : PolyTime P) :
    PolyTime fun x => countThrRangeDecSeq.fam (E x) (π x) (m x) (σ x) (P x) := by
  have ht : PolyTime fun q : α × ℕ => decide ((E q.1 q.2, decide (π q.1 q.2)) = P q.1) :=
    decide_pairEq_polyTime (P := fun q : α × ℕ => (E q.1 q.2, decide (π q.1 q.2)))
      (Q := fun q : α × ℕ => P q.1)
      (PolyTime.prodMk hE hπ) (by fun_prop)
  have hc : PolyTime fun q : α × ℕ =>
      bif decide ((E q.1 q.2, decide (π q.1 q.2)) = P q.1) then [σ q.1 q.2] else [] :=
    PolyTime.cond ht (by fun_prop) (by fun_prop)
  have h : PolyTime fun x => ((List.range (m x)).flatMap fun a =>
      bif decide ((E x a, decide (π x a)) = P x) then [σ x a] else []).headD [] :=
    PolyTime.headD (PolyTime.flatMap hc (by fun_prop)) (by fun_prop)
  refine h.congr fun x => ?_
  delta countThrRangeDecSeq.fam
  generalize List.range (m x) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : (E x a, decide (π x a)) = P x
    · simp [h]
    · simpa [List.find?_cons, h] using ih

/-- Certificate of the pair of `countThrRangeDecSeq.pack`. -/
theorem countThrRangeDecSeq.pack_polyTime [DecidableEq V] {E : α → ℕ → Formula V}
    {π : α → ℕ → Prop} [∀ x, DecidablePred (π x)] {σ : α → ℕ → Derivation V}
    (hE : PolyTime fun p : α × ℕ => E p.1 p.2)
    (hπ : PolyTime fun p : α × ℕ => decide (π p.1 p.2)) (hm : PolyTime m) (hAs : PolyTime As)
    (hv : PolyTime v) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) :
    PolyTime fun x => (countThrRangeDecSeq.pack (E x) (π x) (m x) (As x) (v x) (σ x) (π₁ x)
      (π₂ x)).1 := by
  have hfam : PolyTime fun q : α × (Formula V × Bool) =>
      countThrRangeDecSeq.fam (E q.1) (π q.1) (m q.1) (σ q.1) q.2 :=
    countThrRangeDecSeq.fam_polyTime (E := fun q : α × (Formula V × Bool) => E q.1)
      (π := fun q : α × (Formula V × Bool) => π q.1)
      (hE.comp (g := fun q : (α × (Formula V × Bool)) × ℕ => (q.1.1, q.2)) (by fun_prop))
      (hπ.comp (g := fun q : (α × (Formula V × Bool)) × ℕ => (q.1.1, q.2)) (by fun_prop))
      (by fun_prop)
      (hσ.comp (g := fun q : (α × (Formula V × Bool)) × ℕ => (q.1.1, q.2)) (by fun_prop))
      (by fun_prop)
  have hl : PolyTime fun x => (List.range (m x)).map fun a => (E x a, decide (π x a)) :=
    PolyTime.map (f := fun x a => (E x a, decide (π x a))) (PolyTime.prodMk hE hπ)
      (by fun_prop)
  exact count_thr_append.gen_polyTime hfam hAs hv hπ₁ hπ₂ hl

/-- Certificate of the first generator of `Realizes.count_thr_range_decSeq`. -/
@[fun_prop] theorem countThrRangeDecSeq.gen₁_polyTime [DecidableEq V] {E : α → ℕ → Formula V}
    {π : α → ℕ → Prop} [∀ x, DecidablePred (π x)] {σ : α → ℕ → Derivation V}
    (hE : PolyTime fun p : α × ℕ => E p.1 p.2)
    (hπ : PolyTime fun p : α × ℕ => decide (π p.1 p.2)) (hm : PolyTime m) (hAs : PolyTime As)
    (hv : PolyTime v) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) :
    PolyTime fun x => countThrRangeDecSeq.gen₁ (E x) (π x) (m x) (As x) (v x) (σ x) (π₁ x)
      (π₂ x) :=
  PolyTime.fst (countThrRangeDecSeq.pack_polyTime hE hπ hm hAs hv hσ hπ₁ hπ₂)

/-- Certificate of the second generator of `Realizes.count_thr_range_decSeq`. -/
@[fun_prop] theorem countThrRangeDecSeq.gen₂_polyTime [DecidableEq V] {E : α → ℕ → Formula V}
    {π : α → ℕ → Prop} [∀ x, DecidablePred (π x)] {σ : α → ℕ → Derivation V}
    (hE : PolyTime fun p : α × ℕ => E p.1 p.2)
    (hπ : PolyTime fun p : α × ℕ => decide (π p.1 p.2)) (hm : PolyTime m) (hAs : PolyTime As)
    (hv : PolyTime v) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) :
    PolyTime fun x => countThrRangeDecSeq.gen₂ (E x) (π x) (m x) (As x) (v x) (σ x) (π₁ x)
      (π₂ x) :=
  PolyTime.snd (countThrRangeDecSeq.pack_polyTime hE hπ hm hAs hv hσ hπ₁ hπ₂)

/-- Certificate of the pair of `countThrReplicateDecSeq.pack`. -/
theorem countThrReplicateDecSeq.pack_polyTime [DecidableEq V] {p : α → Prop}
    [DecidablePred p] {σ : α → Derivation V} (hF : PolyTime F)
    (hp : PolyTime fun x => decide (p x)) (hc : PolyTime c) (hAs : PolyTime As)
    (hv : PolyTime v) (hσ : PolyTime σ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => (countThrReplicateDecSeq.pack (F x) (p x) (c x) (As x) (v x) (σ x)
      (π₁ x) (π₂ x)).1 :=
  count_thr_append.gen_polyTime (σ := fun x _ => σ x) (by fun_prop) hAs hv hπ₁ hπ₂
    (replicate_polyTime hc (PolyTime.prodMk hF hp))

/-- Certificate of the first generator of `Realizes.count_thr_replicate_decSeq`. -/
@[fun_prop] theorem countThrReplicateDecSeq.gen₁_polyTime [DecidableEq V] {p : α → Prop}
    [DecidablePred p] {σ : α → Derivation V} (hF : PolyTime F)
    (hp : PolyTime fun x => decide (p x)) (hc : PolyTime c) (hAs : PolyTime As)
    (hv : PolyTime v) (hσ : PolyTime σ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => countThrReplicateDecSeq.gen₁ (F x) (p x) (c x) (As x) (v x) (σ x)
      (π₁ x) (π₂ x) :=
  PolyTime.fst (countThrReplicateDecSeq.pack_polyTime hF hp hc hAs hv hσ hπ₁ hπ₂)

/-- Certificate of the second generator of `Realizes.count_thr_replicate_decSeq`. -/
@[fun_prop] theorem countThrReplicateDecSeq.gen₂_polyTime [DecidableEq V] {p : α → Prop}
    [DecidablePred p] {σ : α → Derivation V} (hF : PolyTime F)
    (hp : PolyTime fun x => decide (p x)) (hc : PolyTime c) (hAs : PolyTime As)
    (hv : PolyTime v) (hσ : PolyTime σ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => countThrReplicateDecSeq.gen₂ (F x) (p x) (c x) (As x) (v x) (σ x)
      (π₁ x) (π₂ x) :=
  PolyTime.snd (countThrReplicateDecSeq.pack_polyTime hF hp hc hAs hv hσ hπ₁ hπ₂)

/-! ### Indicator families -/

/-- Certificate of the generator of `RealizesEach.oneHotSeqs_intro`. -/
@[fun_prop] theorem oneHotSeqsIntro.gen_polyTime {σ : α → ℕ → ℕ → Derivation V}
    (hk : PolyTime k) (hπ : PolyTime π)
    (hσ : PolyTime fun p : (α × ℕ) × ℕ => σ p.1.1 p.1.2 p.2) :
    PolyTime fun x => oneHotSeqsIntro.gen (k x) (π x) (σ x) := by
  delta oneHotSeqsIntro.gen
  have h : PolyTime fun q : α × ℕ => (List.range q.2).map fun j => σ q.1 q.2 j :=
    PolyTime.map (f := fun (q : α × ℕ) (j : ℕ) => σ q.1 q.2 j) hσ (by fun_prop)
  fun_prop

/-- Certificate of the generator of `RealizesEach.oneHot_excl_ne`. -/
@[fun_prop] theorem oneHotExclNe.gen_polyTime [DecidableEq V] {ρ : α → ℕ → Formula V}
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (hk : PolyTime k) (hπs : PolyTime πs)
    (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun x => oneHotExclNe.gen (ρ x) (k x) (πs x) (i x) (j x) := by
  delta oneHotExclNe.gen
  exact PolyTime.ite (PolyTime.decide_lt hi hj) (by fun_prop) (by fun_prop)

/-- Certificate of the generator of `RealizesEach.oneHot_refute`. -/
@[fun_prop] theorem oneHotRefute.gen_polyTime [DecidableEq V] {ρ : α → ℕ → Formula V}
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (hk : PolyTime k) (hπs : PolyTime πs)
    (hb : PolyTime b) (hr : PolyTime r) (hπ : PolyTime π) :
    PolyTime fun x => oneHotRefute.gen (ρ x) (k x) (πs x) (b x) (r x) (π x) := by
  delta oneHotRefute.gen
  fun_prop

/-- Certificate of the generator of `RealizesEach.oneHot_decSeq`. -/
@[fun_prop] theorem oneHotDecSeq.gen_polyTime [DecidableEq V] {ρ : α → ℕ → Formula V}
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (hk : PolyTime k) (hπs : PolyTime πs)
    (hb : PolyTime b) (hr : PolyTime r) (hπ : PolyTime π) :
    PolyTime fun x => oneHotDecSeq.gen (ρ x) (k x) (πs x) (b x) (r x) (π x) := by
  delta oneHotDecSeq.gen
  exact PolyTime.ite (decide_natEq_polyTime hr hb) hπ (by fun_prop)

/-- Certificate of the generator of `RealizesEach.oneHotSeqs_of_decSeq`. -/
@[fun_prop] theorem oneHotSeqsOfDecSeq.gen_polyTime {ρ : α → ℕ → Formula V}
    {σ : α → ℕ → Derivation V} (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (hk : PolyTime k)
    (hb : PolyTime b) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun x => oneHotSeqsOfDecSeq.gen (ρ x) (k x) (b x) (σ x) := by
  delta oneHotSeqsOfDecSeq.gen
  bitseq_cert

/-- Certificate of the generator of `RealizesEach.oneHot_case_decSeq`. -/
@[fun_prop] theorem oneHotCaseDecSeq.gen_polyTime [DecidableEq V] {ρ : α → ℕ → Formula V}
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (hk : PolyTime k) (hπs : PolyTime πs)
    (hb : PolyTime b) (hr : PolyTime r) :
    PolyTime fun x => oneHotCaseDecSeq.gen (ρ x) (k x) (πs x) (b x) (r x) := by
  delta oneHotCaseDecSeq.gen
  fun_prop

/-- Certificate of the generator of `RealizesEach.iffSeqs_of_oneHot_imp` (relative to the
primitives on sequents, through `byCasesIdxEach.gen`). -/
@[fun_prop] theorem iffSeqsOfOneHotImp.gen_polyTime [DecidableEq V] [PolyTimeSeqPrims V]
    {π ρ : α → ℕ → Formula V} {σ : α → ℕ → Derivation V} (hhs : PolyTime hs)
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hk : PolyTime k) (hr : PolyTime r) (hπs₁ : PolyTime πs₁) (hπs₂ : PolyTime πs₂)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun x => iffSeqsOfOneHotImp.gen (hs x) (π x) (ρ x) (k x) (r x) (πs₁ x) (πs₂ x)
      (σ x) := by
  delta iffSeqsOfOneHotImp.gen iffSeqsOfOneHotImp.pack
  dsimp only
  bitseq_cert

/-! ### Congruence of the threshold and of the negation -/

/-- Certificate of `thrCongrNil.gen`. -/
@[fun_prop] theorem thrCongrNil.gen_polyTime (hΓ : PolyTime Γ) (hi : PolyTime i) :
    PolyTime fun x => thrCongrNil.gen (Γ x) (i x) := by
  delta thrCongrNil.gen thrCongrNil.pack
  dsimp only
  fun_prop

/-- Certificate of `thrCongrStep.gen` (cases on the index). -/
@[fun_prop] theorem thrCongrStep.gen_polyTime [DecidableEq V] (hΓ : PolyTime Γ)
    (hA : PolyTime A) (hB : PolyTime B) (hAs : PolyTime As) (hBs : PolyTime Bs)
    (hi : PolyTime i) :
    PolyTime fun x => thrCongrStep.gen (Γ x) (A x) (B x) (As x) (Bs x) (i x) := by
  refine PolyTime.natCases (F := fun x k => thrCongrStep.gen (Γ x) (A x) (B x) (As x) (Bs x) k)
    (b := fun x => weakenLe.gen [] [thr 0 (B x :: Bs x)] (thr 0 (A x :: As x) :: Γ x)
      [thr 0 (B x :: Bs x)] (thrZero.gen (B x :: Bs x)))
    (g := fun x i =>
      rule₂Le.gen (thr (i + 1) (A x :: As x) :: Γ x ⟹ [thr (i + 1) (B x :: Bs x)])
        (cutLe.gen (thr (i + 1) (Bs x)) (thr (i + 1) (As x) :: Γ x) [] []
          [thr (i + 1) (B x :: Bs x)] (thr (i + 1) (As x) :: Γ x) [thr (i + 1) (B x :: Bs x)]
          (hypLe.gen (thr (i + 1) (As x) :: Γ x ⟹ [thr (i + 1) (Bs x)]))
          (thrConsWeaken.gen (B x) (Bs x) i))
        (cutLe.gen (thr i (Bs x)) (thr i (As x) :: Γ x) (A x :: Γ x) []
          [thr (i + 1) (B x :: Bs x)] (A x :: thr i (As x) :: Γ x) [thr (i + 1) (B x :: Bs x)]
          (hypLe.gen (thr i (As x) :: Γ x ⟹ [thr i (Bs x)]))
          (cutLe.gen (B x) (A x :: Γ x) [thr i (Bs x)] [] [thr (i + 1) (B x :: Bs x)]
            (thr i (Bs x) :: A x :: Γ x) [thr (i + 1) (B x :: Bs x)]
            (hypLe.gen (A x :: Γ x ⟹ [B x])) (thrConsIntro.gen (B x) (Bs x) i))))
    (fun _ => rfl) (fun _ _ => rfl) (by fun_prop) (by fun_prop) hi

/-- Certificate of `negCongr.gen`. -/
@[fun_prop] theorem negCongr.gen_polyTime (hA : PolyTime A) (hB : PolyTime B)
    (hΓ : PolyTime Γ) (hπ : PolyTime π) :
    PolyTime fun x => negCongr.gen (A x) (B x) (Γ x) (π x) := by
  delta negCongr.gen negCongr.pack
  dsimp only
  fun_prop

/-- Certificate of the family of congruence sequents `congFam.pack` (recursion on the list:
each member appends its derivation and the steps of its argument). -/
@[fun_prop, blueprint "uni:cong-fam-poly-time"
  (statement := /-- The generator of the family of congruence sequents of the threshold
    connective, by recursion on the list of arguments, is polynomial-time in its data and in
    the family of the derivations of the arguments. -/)]
theorem congFam.gen_polyTime [DecidableEq V] {f g : α → ι → Formula V}
    {σ : α → ι → Derivation V} {X Y : α → List (Formula V)} {J : α → ℕ}
    {πXY : α → Derivation V} {l : α → List ι}
    (hf : PolyTime fun p : α × ι => f p.1 p.2) (hg : PolyTime fun p : α × ι => g p.1 p.2)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hΓ : PolyTime Γ) (hX : PolyTime X)
    (hY : PolyTime Y) (hJ : PolyTime J) (hπXY : PolyTime πXY) (hl : PolyTime l) :
    PolyTime fun x =>
      (congFam.pack (f x) (g x) (σ x) (Γ x) (X x) (Y x) (J x) (πXY x) (l x)).1 := by
  refine PolyTime.listRecAppend
    (f := fun x l => (congFam.pack (f x) (g x) (σ x) (Γ x) (X x) (Y x) (J x) (πXY x) l).1)
    (F := fun x e r => σ x e ++ (List.range (J x)).flatMap fun i =>
      thrCongrStep.gen (Γ x) (f x e) (g x e) (r.map (f x) ++ X x) (r.map (g x) ++ Y x) i)
    (fun _ => rfl) (fun _ _ _ => List.append_assoc _ _ _) hπXY ?_ hl
  fun_prop

/-- Certificate of the generator of `Realizes.thr_congr_map`. -/
@[fun_prop, blueprint "uni:thr-congr-map-poly-time"
  (statement := /-- The generator of the congruence of the threshold connective is
    polynomial-time in its data and in the family of the derivations of the arguments. -/)]
theorem thrCongrMap.gen_polyTime [DecidableEq V] {f g : α → ι → Formula V}
    {σ : α → ι → Derivation V} {l : α → List ι}
    (hl : PolyTime l) (hf : PolyTime fun p : α × ι => f p.1 p.2)
    (hg : PolyTime fun p : α × ι => g p.1 p.2) (hσ : PolyTime fun p : α × ι => σ p.1 p.2)
    (hΓ : PolyTime Γ) (hj : PolyTime j) :
    PolyTime fun x => thrCongrMap.gen (l x) (f x) (g x) (σ x) (Γ x) (j x) := by
  delta thrCongrMap.gen
  exact PolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)

/-! ### Evaluation in a decided state (relative to the primitives on formulas) -/

section Subst

variable {U : Type} [HasCode U]

/-- The variable occurrences (a primitive). -/
@[fun_prop] theorem vars_polyTime [PolyTimeFormulaPrims] {C : α → Formula U} (hC : PolyTime C) :
    PolyTime fun x => (C x).vars :=
  PolyTime.comp PolyTimeFormulaPrims.vars hC

/-- The truth value (a primitive). -/
@[fun_prop] theorem eval_polyTime [PolyTimeFormulaPrims] {σ : α → U → Bool}
    {C : α → Formula U} (hσ : PolyTime fun p : α × U => σ p.1 p.2) (hC : PolyTime C) :
    PolyTime fun x => (C x).eval (σ x) :=
  PolyTimeFormulaPrims.eval hσ hC

/-- The substitution (a primitive). -/
@[fun_prop] theorem subst_polyTime [PolyTimeFormulaPrims] {θ : α → U → Formula V}
    {C : α → Formula U} (hθ : PolyTime fun p : α × U => θ p.1 p.2) (hC : PolyTime C) :
    PolyTime fun x => (C x).subst (θ x) :=
  PolyTimeFormulaPrims.subst hθ hC

/-- The substitution into a sequent, side by side. -/
@[fun_prop] theorem seqSubst_polyTime [PolyTimeFormulaPrims] [DecidableEq U]
    [PolyTimeSeqPrims U] {θ : α → U → Formula V} {S : α → Sequent U}
    (hθ : PolyTime fun p : α × U => θ p.1 p.2) (hS : PolyTime S) :
    PolyTime fun x => (S x).subst (θ x) := by
  have h : PolyTime fun x =>
      ((S x).ante.map fun A => A.subst (θ x)) ⟹ ((S x).succ.map fun A => A.subst (θ x)) := by
    fun_prop
  exact h.congr fun _ => rfl

/-- The flat evaluation generator (the field of `PolyTimeEvalGen`). -/
@[fun_prop] theorem evalGen_polyTime [PolyTimeEvalGen] [DecidableEq U] {σ : α → U → Bool}
    {xs : α → List U} {C : α → Formula U} (hσ : PolyTime fun p : α × U => σ p.1 p.2)
    (hxs : PolyTime xs) (hC : PolyTime C) : PolyTime fun x => evalGenFlat (σ x) (xs x) (C x) :=
  PolyTimeEvalGen.evalGen hσ hxs hC

/-- Membership of a variable in a list, from the equality test on sequents. -/
@[fun_prop] theorem decide_memVar_polyTime [DecidableEq U] {w : α → U} {l : α → List U}
    (hw : PolyTime w) (hl : PolyTime l) : PolyTime fun x => decide (w x ∈ l x) := by
  have h := SeqCert.decide_mem_polyTime (T := fun x => [var (w x)] ⟹ [])
    (l := fun x => (l x).map fun v => [var v] ⟹ []) (by fun_prop) (by fun_prop)
  exact h.congr fun x => by simp

omit [HasCode U] in
/-- Certificate of the realizer of a literal in a decided state. -/
theorem decSeqSubst.lit_polyTime {τ : α → U → Prop} [∀ x, DecidablePred (τ x)]
    {θ : α → U → Formula V} {σ : α → U → Derivation V} {w : α → U}
    (hτ : PolyTime fun x => decide (τ x (w x))) (hθ : PolyTime fun x => θ x (w x))
    (hσ : PolyTime fun x => σ x (w x)) :
    PolyTime fun x => decSeqSubst.lit (τ x) (θ x) (σ x) (w x) := by
  delta decSeqSubst.lit
  exact PolyTime.ite hτ hσ (negR.gen_polyTime hθ (PolyTime.const _) (PolyTime.const _) hσ)

omit [HasCode U] in
/-- Certificate of the literal formula in a decided state. -/
theorem decSeqSubst.litF_polyTime {τ : α → U → Prop} [∀ x, DecidablePred (τ x)]
    {θ : α → U → Formula V} {w : α → U}
    (hτ : PolyTime fun x => decide (τ x (w x))) (hθ : PolyTime fun x => θ x (w x)) :
    PolyTime fun x => decSeqSubst.litF (τ x) (θ x) (w x) := by
  have e : ∀ (θ₀ : U → Formula V) v b,
      (ofLit (v, b)).subst θ₀ = bif b then θ₀ v else neg (θ₀ v) := by
    intro θ₀ v b
    cases b <;> rfl
  have h : PolyTime fun x => bif decide (τ x (w x)) then θ x (w x) else neg (θ x (w x)) :=
    PolyTime.cond hτ hθ (PolyTime.neg hθ)
  exact h.congr fun x => (e _ _ _).symm

/-- Certificate of the substitution made total outside the variables of a formula. -/
@[fun_prop] theorem decSeqSubst.total_polyTime [PolyTimeFormulaPrims] [DecidableEq U]
    {θ : α → U → Formula V} {C : α → Formula U} {v₀ w : α → U}
    (hθ : PolyTime fun p : α × U => θ p.1 p.2) (hC : PolyTime C) (hv₀ : PolyTime v₀)
    (hw : PolyTime w) : PolyTime fun x => decSeqSubst.total (θ x) (C x) (v₀ x) (w x) := by
  delta decSeqSubst.total
  exact PolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)

/-- The case `v₀` (the last variable of the formula) of `decSeqSubst.gen`. -/
def decSeqSubst.case [DecidableEq U] [DecidableEq V] (τ : U → Prop) [DecidablePred τ]
    (θ : U → Formula V) (C : Formula U) (σ : U → Derivation V) (v₀ : U) : Derivation V :=
  let θ₀ := decSeqSubst.total θ C v₀
  let g := decSeqSubst.litF τ θ₀
  let π := (evalGenFlat (fun v => decide (τ v)) C.vars C).map (Sequent.subst θ₀)
  if C.eval (fun v => decide (τ v)) = true then
    cutListUniform.gen g
      (fun x => weakenLe.gen [] [g x] [] [g x, C.subst θ₀] (decSeqSubst.lit τ θ σ x)) []
      [C.subst θ₀] C.vars π
  else
    cutListUniform.gen g
      (fun x => weakenLe.gen [] [g x] [C.subst θ₀] [g x] (decSeqSubst.lit τ θ σ x))
      [C.subst θ₀] [] C.vars
      (weakenLe.gen (C.subst θ₀ :: C.vars.map g) [] (C.vars.map g ++ [C.subst θ₀]) [] π)

omit [PolyTimeLawModel] [HasCode α] [HasCode V] [HasCode ι] [HasCode U] in
/-- `decSeqSubst.gen` is a case distinction on the reversed list of the variables. -/
theorem decSeqSubst.gen_eq_cases [DecidableEq U] [DecidableEq V] (τ : U → Prop)
    [DecidablePred τ] (θ : U → Formula V) (C : Formula U) (σ : U → Derivation V) :
    decSeqSubst.gen τ θ C σ = (match C.vars.reverse with
      | [] => evalGenFlat (fun _ => false) [] (C.subst θ)
      | v₀ :: _ => decSeqSubst.case τ θ C σ v₀) := by
  delta decSeqSubst.gen decSeqSubst.case
  rw [← List.head?_reverse]
  cases C.vars.reverse <;> rfl

/-- Certificate of the case `v₀` of `decSeqSubst.gen`. -/
theorem decSeqSubst.case_polyTime [PolyTimeFormulaPrims] [PolyTimeEvalGen] [DecidableEq U]
    [DecidableEq V] [PolyTimeSeqPrims U] {τ : α → U → Prop} [∀ x, DecidablePred (τ x)]
    {θ : α → U → Formula V} {C : α → Formula U} {σ : α → U → Derivation V} {v₀ : α → U}
    (hτ : PolyTime fun p : α × U => decide (τ p.1 p.2))
    (hθ : PolyTime fun p : α × U => θ p.1 p.2) (hC : PolyTime C)
    (hσ : PolyTime fun p : α × U => σ p.1 p.2) (hv₀ : PolyTime v₀) :
    PolyTime fun x => decSeqSubst.case (τ x) (θ x) (C x) (σ x) (v₀ x) := by
  delta decSeqSubst.case
  dsimp only
  have hθ₀ : PolyTime fun p : α × U => decSeqSubst.total (θ p.1) (C p.1) (v₀ p.1) p.2 := by
    fun_prop
  have hg : PolyTime fun p : α × U =>
      decSeqSubst.litF (τ p.1) (decSeqSubst.total (θ p.1) (C p.1) (v₀ p.1)) p.2 :=
    decSeqSubst.litF_polyTime (τ := fun p : α × U => τ p.1)
      (θ := fun p : α × U => decSeqSubst.total (θ p.1) (C p.1) (v₀ p.1)) hτ hθ₀
  have hl : PolyTime fun p : α × U => decSeqSubst.lit (τ p.1) (θ p.1) (σ p.1) p.2 :=
    decSeqSubst.lit_polyTime (τ := fun p : α × U => τ p.1) hτ hθ hσ
  have hev : PolyTime fun x => decide ((C x).eval (fun v => decide (τ x v)) = true) :=
    decide_eq_true_polyTime (eval_polyTime hτ hC)
  have hπ : PolyTime fun x => (evalGenFlat (fun v => decide (τ x v)) (C x).vars (C x)).map
      (Sequent.subst (decSeqSubst.total (θ x) (C x) (v₀ x))) := by
    have h := evalGen_polyTime (σ := fun x v => decide (τ x v)) hτ (vars_polyTime hC) hC
    refine PolyTime.map (f := fun x S => S.subst (decSeqSubst.total (θ x) (C x) (v₀ x)))
      (seqSubst_polyTime (θ := fun p : α × Sequent U => decSeqSubst.total (θ p.1) (C p.1)
        (v₀ p.1)) (by fun_prop) (by fun_prop)) h
  have hs : PolyTime fun x => (C x).subst (decSeqSubst.total (θ x) (C x) (v₀ x)) :=
    subst_polyTime (θ := fun x => decSeqSubst.total (θ x) (C x) (v₀ x)) hθ₀ hC
  have hs' : PolyTime fun p : α × U => (C p.1).subst (decSeqSubst.total (θ p.1) (C p.1) (v₀ p.1)) :=
    hs.comp (g := fun p : α × U => p.1) (by fun_prop)
  have hvs : PolyTime fun x => (C x).vars := vars_polyTime hC
  have hgl : PolyTime fun x =>
      (C x).vars.map (decSeqSubst.litF (τ x) (decSeqSubst.total (θ x) (C x) (v₀ x))) :=
    PolyTime.map hg hvs
  refine PolyTime.ite hev ?_ ?_
  · exact cutListUniform.gen_polyTime hg
      (weakenLe.gen_polyTime (PolyTime.const _) (PolyTime.cons hg (PolyTime.cons hs'
        (PolyTime.const _))) hl) (PolyTime.const _) (PolyTime.cons hs (PolyTime.const _)) hvs hπ
  · exact cutListUniform.gen_polyTime hg
      (weakenLe.gen_polyTime (PolyTime.cons hs' (PolyTime.const _)) (PolyTime.cons hg
        (PolyTime.const _)) hl) (PolyTime.cons hs (PolyTime.const _)) (PolyTime.const _) hvs
      (weakenLe.gen_polyTime (PolyTime.append hgl (PolyTime.cons hs (PolyTime.const _)))
        (PolyTime.const _) hπ)

/-- Certificate of the generator of `Realizes.decSeq_subst` (relative to the primitives on
formulas and to the certificate of the evaluation generator). -/
@[fun_prop, blueprint "uni:dec-seq-subst-gen-poly-time"
  (statement := /-- In a model with the primitives on sequents and on formulas in which the
    evaluation generator is polynomial-time, the generator of the evaluation in a decided state
    is polynomial-time in the decided assignment, the substitution, the formula and the family
    of the realizers of the atoms. -/)]
theorem decSeqSubst.gen_polyTime [PolyTimeFormulaPrims] [PolyTimeEvalGen] [DecidableEq U]
    [DecidableEq V] [PolyTimeSeqPrims U] {τ : α → U → Prop} [∀ x, DecidablePred (τ x)]
    {θ : α → U → Formula V} {C : α → Formula U} {σ : α → U → Derivation V}
    (hτ : PolyTime fun p : α × U => decide (τ p.1 p.2))
    (hθ : PolyTime fun p : α × U => θ p.1 p.2) (hC : PolyTime C)
    (hσ : PolyTime fun p : α × U => σ p.1 p.2) :
    PolyTime fun x => decSeqSubst.gen (τ x) (θ x) (C x) (σ x) := by
  have hcase : PolyTime fun q : α × U × List U =>
      decSeqSubst.case (τ q.1) (θ q.1) (C q.1) (σ q.1) q.2.1 :=
    decSeqSubst.case_polyTime (τ := fun q : α × U × List U => τ q.1)
      (hτ.comp (g := fun q : (α × U × List U) × U => (q.1.1, q.2)) (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  refine (PolyTime.listCases
    (F := fun x l => match l with
      | [] => evalGenFlat (fun _ => false) [] ((C x).subst (θ x))
      | v₀ :: _ => decSeqSubst.case (τ x) (θ x) (C x) (σ x) v₀)
    (l := fun x => (C x).vars.reverse)
    (d := fun x => evalGenFlat (fun _ => false) [] ((C x).subst (θ x)))
    (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop) (by fun_prop) hcase).congr fun x => ?_
  exact (decSeqSubst.gen_eq_cases _ _ _ _).symm

/-! ### The tables on an indicator family -/

/-- The selected constant of a table (`selSeq`), relative to the bit test. -/
@[fun_prop] theorem selSeq_polyTime [PolyTimeNatPrims] {k i : α → ℕ} {w : α → ℕ → ℕ}
    {ρ : α → ℕ → Formula V} (hk : PolyTime k) (hw : PolyTime fun p : α × ℕ => w p.1 p.2)
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => selSeq (k x) (w x) (ρ x) (i x) := by
  delta selSeq
  fun_prop

/-- Certificate of the generator of `RealizesEach.eqSeqs_selSeq_ofNat` (relative to the
primitives of `decSeqSubst.gen` and to the bit test). -/
@[fun_prop] theorem eqSeqsSelSeqOfNat.gen_polyTime [PolyTimeNatPrims] [PolyTimeFormulaPrims]
    [PolyTimeEvalGen] [DecidableEq V] [PolyTimeSeqPrims ℕ] {ρ : α → ℕ → Formula V}
    {w : α → ℕ → ℕ} {σ : α → ℕ → Derivation V} (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hk : PolyTime k) (hb : PolyTime b) (hw : PolyTime fun p : α × ℕ => w p.1 p.2)
    (hn : PolyTime n) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun x => eqSeqsSelSeqOfNat.gen (ρ x) (k x) (b x) (w x) (n x) (σ x) := by
  delta eqSeqsSelSeqOfNat.gen eqSeqsSelSeqOfNat.pack
  dsimp only
  have hD : PolyTime fun q : α × ℕ => decSeqSubst.gen (fun r => r = b q.1) (ρ q.1)
      (selSeq (k q.1) (w q.1) var q.2) (σ q.1) :=
    decSeqSubst.gen_polyTime (τ := fun (q : α × ℕ) r => r = b q.1)
      (decide_natEq_polyTime (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
      (by fun_prop)
  fun_prop

end Subst

end Cert

end PTK

end TC0SubExp
