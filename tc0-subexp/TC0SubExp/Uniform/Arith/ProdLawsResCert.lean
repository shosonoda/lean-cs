import TC0SubExp.Uniform.Arith.ProdLawsRes
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Arith.OpsModCert
import TC0SubExp.Uniform.Arith.OpsProdCert
import TC0SubExp.Uniform.Arith.AddLawsUnsignedCert
import TC0SubExp.Uniform.Arith.AddLawsSignedCert
import TC0SubExp.Uniform.Arith.AddLawsCert
import TC0SubExp.Uniform.Arith.SumLawsUnsignedCert
import TC0SubExp.Uniform.Arith.ModLawsCert

/-!
# Certificates of the generators of `Arith/ProdLawsRes.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/ProdLawsRes.lean`, in its order, with the
certificate that it is polynomial-time in the model of the context, as a function of its data
(one hypothesis per argument, families
uncurried, no hypothesis about another generator, `@[fun_prop]`, the carry generator at `carryRecGen
τ`). Written by `script/genpack2.py` (`twin-cert`). A certificate that `bitseq_cert [X.gen, X.pack]`
proves (`bitseq_cert2`) is proved; the others are holes (`:= by` and one hole line, with `-- HINT:`
and `-- TEMPLATE:` lines above) to be filled; a generator without a statement stands as a `-- NONE:`
comment.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

/-- The evaluation in a decided state of the formula `¬x₀ ∧ x₁` over two atoms (`Fin 2`, a type
without a code) is the same evaluation over the atoms `0, 1 : ℕ`. -/
private theorem decSeqSubst_two {V : Type} [DecidableEq V] (b0 b1 : Bool) (F0 F1 : Formula V)
    (s0 s1 : Derivation V) :
    decSeqSubst.gen (fun w => (![b0, b1] w) = true) ![F0, F1]
      (Formula.and [neg (var (0 : Fin 2)), var 1]) ![s0, s1] =
    decSeqSubst.gen (fun n : ℕ => (if n = 0 then b0 else b1) = true)
      (fun n => if n = 0 then F0 else F1)
      (Formula.and [neg (var (0 : ℕ)), var 1]) (fun n => if n = 0 then s0 else s1) := by
  cases b0 <;> cases b1 <;> rfl

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-- Certificate of `presByCasesDecSeq.gen`: polynomial time in the model of the context, as a
function of its data. The family `σ` is indexed by propositions, which have no code: it enters
only through its two members `σ True` and `σ False`, one hypothesis each. -/
@[fun_prop, blueprint "uni:presbycasesdecseq-gen-poly-time"
  (statement := /-- The generator of `presByCasesDecSeq` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the formula, the
    list of hypotheses, and the two members of the family of cases at the truth values. -/)]
theorem _root_.TC0SubExp.PTK.presByCasesDecSeq.gen_polyTime {A : α → Formula U}
    {hs : α → List (Sequent U)} {σ : α → (z : Prop) → [Decidable z] → List (Derivation U)}
    (hA : PolyTime A) (hhs : PolyTime hs) (hT : PolyTime fun ξ => σ ξ True)
    (hF : PolyTime fun ξ => σ ξ False) :
    PolyTime fun ξ => presByCasesDecSeq.gen (A ξ) (hs ξ) (σ ξ) := by
  unfold presByCasesDecSeq.gen
  fun_prop

omit [DecidableEq U] in
/-- A decided sequent `decSeq z F`. -/
@[fun_prop] private theorem decSeq_polyTime' {z : α → Prop} [∀ ξ, Decidable (z ξ)]
    {F : α → Formula U} (hz : PolyTime fun ξ => decide (z ξ)) (hF : PolyTime F) :
    PolyTime fun ξ => decSeq (z ξ) (F ξ) := by
  unfold decSeq
  exact PolyTime.ite hz (by fun_prop) (by fun_prop)

/-- The residue `prodResVal q z v` of a state. -/
@[fun_prop] private theorem prodResVal_polyTime [PolyTimeCRTData] {q v : α → ℕ} {z : α → Prop}
    [∀ ξ, Decidable (z ξ)] (hq : PolyTime q) (hz : PolyTime fun ξ => decide (z ξ))
    (hv : PolyTime v) : PolyTime fun ξ => prodResVal (q ξ) (z ξ) (v ξ) := by
  unfold prodResVal
  fun_prop

/-- Certificate of `presByCasesCount.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:presbycasescount-gen-poly-time"
  (statement := /-- The generator of `presByCasesCount` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.presByCasesCount.gen_polyTime {As : α → List (Formula U)}
    {hs : α → List (Sequent U)} {σ : α → ℕ → List (Derivation U)} {π₀ : α → Derivation U}
    (_hAs : PolyTime As) (_hhs : PolyTime hs) (_hσ : PolyTime fun p : α × ℕ => σ p.1 p.2)
    (_hπ₀ : PolyTime π₀) :
    PolyTime
      (fun ξ => _root_.TC0SubExp.PTK.presByCasesCount.gen (V := U) (As ξ) (hs ξ) (σ ξ) (π₀ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.presByCasesCount.gen]

/-- The generator of `modIsValLaw` at every modulus (`modIsValLaw.gen_polyTime` of
`ModLawsCert.lean` assumes a positive modulus; the residue formula needs none). -/
private theorem modIsValLaw_gen_polyTime' {q r : α → ℕ} {As : α → List (Formula U)} {v : α → ℕ}
    (hq : PolyTime q) (hr : PolyTime r) (hAs : PolyTime As) (hv : PolyTime v) :
    PolyTime (fun ξ => modIsValLaw.gen U (q ξ) (r ξ) (As ξ) (v ξ)) := by
  bitseq_cert2 [modIsValLaw.gen, modIsValLaw.pack]

/-- Certificate of `prodRes_decSeq.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodres-decseq-gen-poly-time"
  (statement := /-- The generator of `prodRes\_decSeq` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodRes_decSeq.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {ρs : α → List (ℕ → Formula U)} {z : α → Prop} [∀ ξ : α, Decidable (z ξ)] {v : α → ℕ}
    {π₁ π₂ π₃ : α → Derivation U} {r : α → ℕ} (hq : PolyTime q)
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun X => X p.2)
    (hz : PolyTime fun ξ => decide (z ξ)) (hv : PolyTime v) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (hπ₃ : PolyTime π₃) (hr : PolyTime r) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => prodRes_decSeq.gen U (q ξ) (ρs ξ) (z ξ) (v ξ) (π₁ ξ) (π₂ ξ) (π₃ ξ) (r ξ)) :=
      by
  have hb1 : PolyTime fun ξ => decide (v ξ % (q ξ - 1) = CRT.dlog (q ξ) (r ξ)) := by fun_prop
  have hM : PolyTime fun ξ => ((modIsValLaw.gen U (q ξ - 1) (CRT.dlog (q ξ) (r ξ))
      (logList (q ξ) (ρs ξ)) (v ξ)).map ([π₂ ξ, π₃ ξ].flatten ++ ·)).headD [] := by
    have := modIsValLaw_gen_polyTime' (U := U) (q := fun ξ => q ξ - 1)
      (r := fun ξ => CRT.dlog (q ξ) (r ξ)) (As := fun ξ => logList (q ξ) (ρs ξ)) (v := v)
      (by fun_prop) (by fun_prop) (by fun_prop) hv
    fun_prop
  have hD : PolyTime fun ξ => decSeqSubst.gen
      (fun n : ℕ => (if n = 0 then decide (z ξ) else
        decide (v ξ % (q ξ - 1) = CRT.dlog (q ξ) (r ξ))) = true)
      (fun n => if n = 0 then zeroFlag (ρs ξ) else
        modIs (q ξ - 1) (CRT.dlog (q ξ) (r ξ)) (logList (q ξ) (ρs ξ)))
      (Formula.and [neg (var (0 : ℕ)), var 1])
      (fun n => if n = 0 then π₁ ξ else ((modIsValLaw.gen U (q ξ - 1) (CRT.dlog (q ξ) (r ξ))
        (logList (q ξ) (ρs ξ)) (v ξ)).map ([π₂ ξ, π₃ ξ].flatten ++ ·)).headD []) := by
    refine decSeqSubst.gen_polyTime ?_ ?_ (by fun_prop) ?_
    · refine (PolyTime.cond (c := fun p : α × ℕ => decide (p.2 = 0)) (by fun_prop)
        (hz.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
        (hb1.comp (g := fun p : α × ℕ => p.1) (by fun_prop))).congr fun p => ?_
      by_cases h : p.2 = 0 <;> simp [h]
    · have hZ : PolyTime fun ξ => zeroFlag (ρs ξ) := zeroFlag_polyTime hρs
      have hI : PolyTime fun ξ =>
          modIs (q ξ - 1) (CRT.dlog (q ξ) (r ξ)) (logList (q ξ) (ρs ξ)) := by fun_prop
      exact PolyTime.ite (by fun_prop) (hZ.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
        (hI.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
    · exact PolyTime.ite (by fun_prop) (hπ₁.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
        (hM.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
  refine (PolyTime.ite (c := fun ξ => r ξ = 0) (by fun_prop) hπ₁ hD).congr fun ξ => ?_
  simp only [prodRes_decSeq.gen, decSeqSubst_two]

/-- Certificate of `prodResNilLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodresnillaw-gen-poly-time"
  (statement := /-- The generator of `prodResNilLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodResNilLaw.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    (_hq : PolyTime q) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => prodResNilLaw.gen U (q ξ)) := by
  bitseq_cert2 [prodResNilLaw.gen, prodResNilLaw.pack]

/-- The case `(z, v)` of `prodResOneHotLaw.gen`: the one-hot family of the residues decided in
the state. -/
private theorem prodResOneHot_case_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {β : Type}
    [HasCode β] {q v : β → ℕ} {ρs : β → List (ℕ → Formula U)} {z : β → Prop}
    [∀ ξ, Decidable (z ξ)] (hq : PolyTime q)
    (hρs : PolyTime fun p : β × ℕ => (ρs p.1).map fun X => X p.2)
    (hz : PolyTime fun ξ => decide (z ξ)) (hv : PolyTime v) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime fun ξ => oneHotSeqsOfDecSeq.gen (prodRes (q ξ) (ρs ξ)) (q ξ)
      (prodResVal (q ξ) (z ξ) (v ξ)) (prodRes_decSeq.gen U (q ξ) (ρs ξ) (z ξ) (v ξ)
        (hypLe.gen (decSeq (z ξ) (zeroFlag (ρs ξ))))
        (countOfExact.gen₁ (v ξ) (logList (q ξ) (ρs ξ))
          (hypLe.gen ([] ⟹ [exact (v ξ) (logList (q ξ) (ρs ξ))])))
        (countOfExact.gen₂ (v ξ) (logList (q ξ) (ρs ξ))
          (hypLe.gen ([] ⟹ [exact (v ξ) (logList (q ξ) (ρs ξ))])))) := by
  have hρs' : PolyTime fun p : (β × ℕ) × ℕ => (ρs p.1.1).map fun X => X p.2 :=
    OpsProdCert.rows_comp hρs (by fun_prop)
  have hZ : PolyTime fun ξ => zeroFlag (ρs ξ) := zeroFlag_polyTime hρs
  have hL : PolyTime fun ξ => logList (q ξ) (ρs ξ) := logList_polyTime hq hρs
  have hR : PolyTime fun p : β × ℕ => prodRes (q p.1) (ρs p.1) p.2 :=
    prodRes_polyTime (q := fun p : β × ℕ => q p.1) (by fun_prop) hρs' (by fun_prop)
  have hD : PolyTime fun p : β × ℕ => prodRes_decSeq.gen U (q p.1) (ρs p.1) (z p.1) (v p.1)
        (hypLe.gen (decSeq (z p.1) (zeroFlag (ρs p.1))))
        (countOfExact.gen₁ (v p.1) (logList (q p.1) (ρs p.1))
          (hypLe.gen ([] ⟹ [exact (v p.1) (logList (q p.1) (ρs p.1))])))
        (countOfExact.gen₂ (v p.1) (logList (q p.1) (ρs p.1))
          (hypLe.gen ([] ⟹ [exact (v p.1) (logList (q p.1) (ρs p.1))]))) p.2 := by
    have hZ' := hZ.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
    have hL' := hL.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
    have hz' := hz.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
    exact prodRes_decSeq.gen_polyTime (q := fun p : β × ℕ => q p.1) (by fun_prop) hρs' hz'
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun p => hq1 p.1)
  exact oneHotSeqsOfDecSeq.gen_polyTime hR hq (prodResVal_polyTime hq hz hv) hD

/-- Certificate of `prodResOneHotLaw.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodresonehotlaw-gen-poly-time"
  (statement := /-- The generator of `prodResOneHotLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodResOneHotLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {ρs : α → List (ℕ → Formula U)} (hq : PolyTime q)
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun X => X p.2) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => prodResOneHotLaw.gen τ U (q ξ) (ρs ξ)) := by
  have hρs' : PolyTime fun p : (α × ℕ) × ℕ => (ρs p.1.1).map fun X => X p.2 :=
    OpsProdCert.rows_comp hρs (by fun_prop)
  have hT := prodResOneHot_case_polyTime (U := U) (q := fun p : α × ℕ => q p.1)
    (ρs := fun p => ρs p.1) (z := fun _ => True) (v := fun p => p.2) (by fun_prop) hρs'
    (by fun_prop) (by fun_prop) (fun p => hq1 p.1)
  have hF := prodResOneHot_case_polyTime (U := U) (q := fun p : α × ℕ => q p.1)
    (ρs := fun p => ρs p.1) (z := fun _ => False) (v := fun p => p.2) (by fun_prop) hρs'
    (by fun_prop) (by fun_prop) (fun p => hq1 p.1)
  have hH : PolyTime fun ξ => (prodResOneHotLaw (q ξ) (ρs ξ)).hyps :=
    prodResOneHotLaw_hyps_polyTime
  have hL : PolyTime fun ξ => logList (q ξ) (ρs ξ) := logList_polyTime hq hρs
  have hZ : PolyTime fun ξ => zeroFlag (ρs ξ) := zeroFlag_polyTime hρs
  simp only [prodResOneHotLaw.gen, prodResOneHotLaw.pack]
  refine presByCasesCount.gen_polyTime hL hH ?_ (by fun_prop)
  exact presByCasesDecSeq.gen_polyTime (by fun_prop) (by fun_prop) hT hF

/-- The decided disjunction of two decided propositions. -/
private theorem decide_or_polyTime {p q : α → Prop} [∀ ξ, Decidable (p ξ)]
    [∀ ξ, Decidable (q ξ)] (hp : PolyTime fun ξ => decide (p ξ))
    (hq : PolyTime fun ξ => decide (q ξ)) : PolyTime fun ξ => decide (p ξ ∨ q ξ) :=
  (PolyTime.cond hp (PolyTime.const true) hq).congr fun ξ => by
    by_cases h : p ξ <;> simp [h]

/-- The second operand of a line of `prodResCons_decSeq.gen`. -/
private theorem prodResCons_mul_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {β : Type}
    [HasCode β] {q v b r : β → ℕ} {ρ : β → ℕ → Formula U} {ρs : β → List (ℕ → Formula U)}
    {z : β → Prop} [∀ ξ, Decidable (z ξ)] {π₁ : β → ℕ → Derivation U}
    {π₂ π₃ π₄ : β → Derivation U} (hq : PolyTime q) (hρ : PolyTime fun p : β × ℕ => ρ p.1 p.2)
    (hρs : PolyTime fun p : β × ℕ => (ρs p.1).map fun X => X p.2)
    (hz : PolyTime fun ξ => decide (z ξ)) (hv : PolyTime v) (hb : PolyTime b) (hr : PolyTime r)
    (hπ₁ : PolyTime fun p : β × ℕ => π₁ p.1 p.2) (hπ₂ : PolyTime π₂) (hπ₃ : PolyTime π₃)
    (hπ₄ : PolyTime π₄) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime fun ξ => decSeqSubst.gen (mulIndAtoms (prodResVal (q ξ) (z ξ) (v ξ)) (b ξ))
      (Sum.elim (prodRes (q ξ) (ρs ξ)) (ρ ξ))
      (mulInd (q ξ) (fun a => var (Sum.inl a)) (fun b => var (Sum.inr b)) (r ξ))
      (Sum.elim (prodRes_decSeq.gen U (q ξ) (ρs ξ) (z ξ) (v ξ) (π₂ ξ) (π₃ ξ) (π₄ ξ)) (π₁ ξ)) := by
  have hs : PolyTime fun s : β × (ℕ ⊕ ℕ) => s.2 := by fun_prop
  have hV : PolyTime fun ξ => prodResVal (q ξ) (z ξ) (v ξ) := by fun_prop
  have hg : PolyTime fun t : (β × (ℕ ⊕ ℕ)) × ℕ => t.1.1 := by fun_prop
  have hρs₂ : PolyTime fun t : ((β × (ℕ ⊕ ℕ)) × ℕ) × ℕ => (ρs t.1.1.1).map fun X => X t.2 :=
    OpsProdCert.rows_comp hρs hg
  refine decSeqSubst.gen_polyTime ?_ ?_ (by fun_prop) ?_
  · have h := PolyTime.sumElim (s := fun s : β × (ℕ ⊕ ℕ) => s.2)
      (f := fun s a => decide (a = prodResVal (q s.1) (z s.1) (v s.1)))
      (g := fun s c => decide (c = b s.1)) hs
      (PTK.LawCalcIndCert.decide_natEq_polyTime (by fun_prop) (hV.comp hg)) (by fun_prop)
    refine h.congr fun s => ?_
    simp [mulIndAtoms]
  · have hR : PolyTime fun t : (β × (ℕ ⊕ ℕ)) × ℕ => prodRes (q t.1.1) (ρs t.1.1) t.2 :=
      prodRes_polyTime (q := fun t : (β × (ℕ ⊕ ℕ)) × ℕ => q t.1.1) (by fun_prop) hρs₂
        (by fun_prop)
    exact PolyTime.sumElim hs hR
      (OpsProdCert.bits_comp (g := fun s : β × (ℕ ⊕ ℕ) => s.1) hρ (by fun_prop))
  · have hD : PolyTime fun t : (β × (ℕ ⊕ ℕ)) × ℕ =>
        prodRes_decSeq.gen U (q t.1.1) (ρs t.1.1) (z t.1.1) (v t.1.1) (π₂ t.1.1) (π₃ t.1.1)
          (π₄ t.1.1) t.2 :=
      prodRes_decSeq.gen_polyTime (q := fun t : (β × (ℕ ⊕ ℕ)) × ℕ => q t.1.1) (by fun_prop)
        hρs₂ (hz.comp hg) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
        (by fun_prop) (fun t => hq1 t.1.1)
    exact PolyTime.sumElim hs hD
      (hπ₁.comp (g := fun t : (β × (ℕ ⊕ ℕ)) × ℕ => (t.1.1, t.2)) (by fun_prop))

/-- A line of `prodResCons_decSeq.gen`, at the residue `r`. -/
private theorem prodResCons_line_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {β : Type}
    [HasCode β] {q v b r : β → ℕ} {ρ : β → ℕ → Formula U} {ρs : β → List (ℕ → Formula U)}
    {z : β → Prop} [∀ ξ, Decidable (z ξ)] {π₁ : β → ℕ → Derivation U}
    {π₂ π₃ π₄ : β → Derivation U} (hq : PolyTime q) (hρ : PolyTime fun p : β × ℕ => ρ p.1 p.2)
    (hρs : PolyTime fun p : β × ℕ => (ρs p.1).map fun X => X p.2)
    (hz : PolyTime fun ξ => decide (z ξ)) (hv : PolyTime v) (hb : PolyTime b) (hr : PolyTime r)
    (hπ₁ : PolyTime fun p : β × ℕ => π₁ p.1 p.2) (hπ₂ : PolyTime π₂) (hπ₃ : PolyTime π₃)
    (hπ₄ : PolyTime π₄) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime fun ξ =>
      iffSeqsOfDecSeq.gen
        (r ξ = prodResVal (q ξ) (0 = b ξ ∨ z ξ) (v ξ + CRT.dlog (q ξ) (b ξ)))
        (prodRes (q ξ) (ρ ξ :: ρs ξ) (r ξ)) (mulInd (q ξ) (prodRes (q ξ) (ρs ξ)) (ρ ξ) (r ξ))
        (prodRes_decSeq.gen U (q ξ) (ρ ξ :: ρs ξ) (0 = b ξ ∨ z ξ) (v ξ + CRT.dlog (q ξ) (b ξ))
          (decSeqOrCons.gen (0 = b ξ) (z ξ) (ρ ξ 0) (List.map (fun ρ => ρ 0) (ρs ξ)) (π₁ ξ 0)
            (π₂ ξ))
          (countThrRangeDecSeq.gen₁ (fun a => geInd (q ξ) (CRT.dlog (q ξ)) (ρ ξ) (a + 1))
            (fun a => a + 1 ≤ CRT.dlog (q ξ) (b ξ)) (q ξ - 2) (logList (q ξ) (ρs ξ)) (v ξ)
            (fun a => decSeqSubst.gen (fun r => r = b ξ) (ρ ξ)
              (geInd (q ξ) (CRT.dlog (q ξ)) var (a + 1)) (π₁ ξ)) (π₃ ξ) (π₄ ξ))
          (countThrRangeDecSeq.gen₂ (fun a => geInd (q ξ) (CRT.dlog (q ξ)) (ρ ξ) (a + 1))
            (fun a => a + 1 ≤ CRT.dlog (q ξ) (b ξ)) (q ξ - 2) (logList (q ξ) (ρs ξ)) (v ξ)
            (fun a => decSeqSubst.gen (fun r => r = b ξ) (ρ ξ)
              (geInd (q ξ) (CRT.dlog (q ξ)) var (a + 1)) (π₁ ξ)) (π₃ ξ) (π₄ ξ))
          (r ξ))
        (decSeqSubst.gen (mulIndAtoms (prodResVal (q ξ) (z ξ) (v ξ)) (b ξ))
          (Sum.elim (prodRes (q ξ) (ρs ξ)) (ρ ξ))
          (mulInd (q ξ) (fun a => var (Sum.inl a)) (fun b => var (Sum.inr b)) (r ξ))
          (Sum.elim (prodRes_decSeq.gen U (q ξ) (ρs ξ) (z ξ) (v ξ) (π₂ ξ) (π₃ ξ) (π₄ ξ))
            (π₁ ξ))) := by
  have hρs' : PolyTime fun p : β × ℕ => (ρ p.1 :: ρs p.1).map fun X => X p.2 :=
    OpsProdCert.rows_cons hρ hρs
  have hρ' : PolyTime fun t : (β × ℕ) × ℕ => ρ t.1.1 t.2 :=
    OpsProdCert.bits_comp (g := fun s : β × ℕ => s.1) hρ (by fun_prop)
  have hρs₀ : PolyTime fun ξ => (ρs ξ).map fun X => X 0 :=
    hρs.comp (g := fun ξ => (ξ, 0)) (by fun_prop)
  have hZ : PolyTime fun ξ => decide (0 = b ξ ∨ z ξ) :=
    decide_or_polyTime (PTK.LawCalcIndCert.decide_natEq_polyTime (by fun_prop) hb) hz
  have hE : PolyTime fun p : β × ℕ => geInd (q p.1) (CRT.dlog (q p.1)) (ρ p.1) (p.2 + 1) :=
    geInd_polyTime (by fun_prop) (by fun_prop) hρ' (by fun_prop)
  have hσ : PolyTime fun p : β × ℕ => decSeqSubst.gen (fun r => r = b p.1) (ρ p.1)
      (geInd (q p.1) (CRT.dlog (q p.1)) var (p.2 + 1)) (π₁ p.1) :=
    decSeqSubst.gen_polyTime (τ := fun (p : β × ℕ) r => r = b p.1) (by fun_prop) hρ'
      (by fun_prop) (hπ₁.comp (g := fun t : (β × ℕ) × ℕ => (t.1.1, t.2)) (by fun_prop))
  have hL : PolyTime fun ξ => logList (q ξ) (ρs ξ) := logList_polyTime hq hρs
  have hR : PolyTime fun p : β × ℕ => prodRes (q p.1) (ρs p.1) p.2 :=
    prodRes_polyTime (q := fun p : β × ℕ => q p.1) (by fun_prop)
      (OpsProdCert.rows_comp (g := fun s : β × ℕ => s.1) hρs (by fun_prop)) (by fun_prop)
  have hπ₁₀ : PolyTime fun ξ => π₁ ξ 0 := hπ₁.comp (g := fun ξ => (ξ, 0)) (by fun_prop)
  have hO : PolyTime fun ξ => decSeqOrCons.gen (0 = b ξ) (z ξ) (ρ ξ 0)
      (List.map (fun ρ => ρ 0) (ρs ξ)) (π₁ ξ 0) (π₂ ξ) :=
    decSeqOrCons.gen_polyTime (PTK.LawCalcIndCert.decide_natEq_polyTime (by fun_prop) hb) hz
      (by fun_prop) hρs₀ hπ₁₀ hπ₂
  have hC₁ : PolyTime fun ξ =>
      countThrRangeDecSeq.gen₁ (fun a => geInd (q ξ) (CRT.dlog (q ξ)) (ρ ξ) (a + 1))
        (fun a => a + 1 ≤ CRT.dlog (q ξ) (b ξ)) (q ξ - 2) (logList (q ξ) (ρs ξ)) (v ξ)
        (fun a => decSeqSubst.gen (fun r => r = b ξ) (ρ ξ)
          (geInd (q ξ) (CRT.dlog (q ξ)) var (a + 1)) (π₁ ξ)) (π₃ ξ) (π₄ ξ) :=
    countThrRangeDecSeq.gen₁_polyTime hE (by fun_prop) (by fun_prop) hL hv hσ hπ₃ hπ₄
  have hC₂ : PolyTime fun ξ =>
      countThrRangeDecSeq.gen₂ (fun a => geInd (q ξ) (CRT.dlog (q ξ)) (ρ ξ) (a + 1))
        (fun a => a + 1 ≤ CRT.dlog (q ξ) (b ξ)) (q ξ - 2) (logList (q ξ) (ρs ξ)) (v ξ)
        (fun a => decSeqSubst.gen (fun r => r = b ξ) (ρ ξ)
          (geInd (q ξ) (CRT.dlog (q ξ)) var (a + 1)) (π₁ ξ)) (π₃ ξ) (π₄ ξ) :=
    countThrRangeDecSeq.gen₂_polyTime hE (by fun_prop) (by fun_prop) hL hv hσ hπ₃ hπ₄
  have hA := prodRes_decSeq.gen_polyTime (U := U) (q := q) (ρs := fun ξ => ρ ξ :: ρs ξ)
    (z := fun ξ => 0 = b ξ ∨ z ξ) (v := fun ξ => v ξ + CRT.dlog (q ξ) (b ξ)) (r := r) hq hρs' hZ
    (by fun_prop) hO hC₁ hC₂ hr hq1
  have hB := prodResCons_mul_polyTime (U := U) (r := r) hq hρ hρs hz hv hb hr hπ₁ hπ₂ hπ₃ hπ₄ hq1
  exact iffSeqsOfDecSeq.gen_polyTime
    (PTK.LawCalcIndCert.decide_natEq_polyTime hr (prodResVal_polyTime hq hZ (by fun_prop)))
    (prodRes_polyTime hq hρs' hr) (mulInd_polyTime hq hR hρ hr) hA hB

/-- Certificate of `prodResCons_decSeq.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodrescons-decseq-gen-poly-time"
  (statement := /-- The generator of `prodResCons\_decSeq` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodResCons_decSeq.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {ρ : α → ℕ → Formula U} {ρs : α → List (ℕ → Formula U)} {z : α → Prop}
    [∀ ξ : α, Decidable (z ξ)] {b v : α → ℕ} {π₁ : α → ℕ → Derivation U}
    {π₂ π₃ π₄ : α → Derivation U} (hq : PolyTime q) (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun X => X p.2)
    (hz : PolyTime fun ξ => decide (z ξ)) (hb : PolyTime b) (hv : PolyTime v)
    (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) (hπ₂ : PolyTime π₂) (hπ₃ : PolyTime π₃)
    (hπ₄ : PolyTime π₄) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => prodResCons_decSeq.gen U (q ξ) (ρ ξ) (ρs ξ) (z ξ) (b ξ) (v ξ) (π₁ ξ) (π₂ ξ) (π₃ ξ)
        (π₄ ξ)) := by
  have h := prodResCons_line_polyTime (U := U) (β := α × ℕ) (q := fun p => q p.1)
    (v := fun p => v p.1) (b := fun p => b p.1) (r := fun p => p.2) (ρ := fun p => ρ p.1)
    (ρs := fun p => ρs p.1) (z := fun p => z p.1) (π₁ := fun p => π₁ p.1)
    (π₂ := fun p => π₂ p.1) (π₃ := fun p => π₃ p.1) (π₄ := fun p => π₄ p.1) (by fun_prop)
    (OpsProdCert.bits_comp (g := fun s : α × ℕ => s.1) hρ (by fun_prop))
    (OpsProdCert.rows_comp (g := fun s : α × ℕ => s.1) hρs (by fun_prop))
    (hz.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop) (by fun_prop)
    (by fun_prop) (hπ₁.comp (g := fun t : (α × ℕ) × ℕ => (t.1.1, t.2)) (by fun_prop))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun p => hq1 p.1)
  simp only [prodResCons_decSeq.gen, prodResCons_decSeq.pack]
  exact PolyTime.flatMap h (by fun_prop)

/-- The case `(b, v, z)` of `prodResConsLaw.gen`. -/
private theorem prodResCons_case_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {β : Type}
    [HasCode β] {q b v : β → ℕ} {ρ : β → ℕ → Formula U} {ρs : β → List (ℕ → Formula U)}
    {z : β → Prop} [∀ ξ, Decidable (z ξ)] (hq : PolyTime q)
    (hρ : PolyTime fun p : β × ℕ => ρ p.1 p.2)
    (hρs : PolyTime fun p : β × ℕ => (ρs p.1).map fun X => X p.2)
    (hz : PolyTime fun ξ => decide (z ξ)) (hb : PolyTime b) (hv : PolyTime v)
    (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime fun ξ => prodResCons_decSeq.gen U (q ξ) (ρ ξ) (ρs ξ) (z ξ) (b ξ) (v ξ)
      (oneHotCaseDecSeq.gen (ρ ξ) (q ξ) (List.map hypLe.gen (oneHotSeqs (ρ ξ) (q ξ))) (b ξ))
      (hypLe.gen (decSeq (z ξ) (zeroFlag (ρs ξ))))
      (countOfExact.gen₁ (v ξ) (logList (q ξ) (ρs ξ))
        (hypLe.gen ([] ⟹ [exact (v ξ) (logList (q ξ) (ρs ξ))])))
      (countOfExact.gen₂ (v ξ) (logList (q ξ) (ρs ξ))
        (hypLe.gen ([] ⟹ [exact (v ξ) (logList (q ξ) (ρs ξ))]))) := by
  have hρ' : PolyTime fun t : (β × ℕ) × ℕ => ρ t.1.1 t.2 :=
    OpsProdCert.bits_comp (g := fun s : β × ℕ => s.1) hρ (by fun_prop)
  have hO : PolyTime fun ξ => List.map hypLe.gen (oneHotSeqs (ρ ξ) (q ξ)) := by fun_prop
  have hπ₁ : PolyTime fun p : β × ℕ =>
      oneHotCaseDecSeq.gen (ρ p.1) (q p.1) (List.map hypLe.gen (oneHotSeqs (ρ p.1) (q p.1)))
        (b p.1) p.2 :=
    oneHotCaseDecSeq.gen_polyTime hρ' (by fun_prop)
      (hO.comp (g := fun p : β × ℕ => p.1) (by fun_prop)) (by fun_prop) (by fun_prop)
  have hZ : PolyTime fun ξ => zeroFlag (ρs ξ) := zeroFlag_polyTime hρs
  have hL : PolyTime fun ξ => logList (q ξ) (ρs ξ) := logList_polyTime hq hρs
  exact prodResCons_decSeq.gen_polyTime hq hρ hρs hz hb hv hπ₁ (by fun_prop) (by fun_prop)
    (by fun_prop) hq1

/-- Certificate of `prodResConsLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodresconslaw-gen-poly-time"
  (statement := /-- The generator of `prodResConsLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodResConsLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {ρ : α → ℕ → Formula U} {ρs : α → List (ℕ → Formula U)} (hq : PolyTime q)
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun X => X p.2) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => prodResConsLaw.gen τ U (q ξ) (ρ ξ) (ρs ξ)) := by
  have hT := prodResCons_case_polyTime (U := U) (β := (α × ℕ) × ℕ) (q := fun t => q t.1.1)
    (b := fun t => t.1.2) (v := fun t => t.2) (ρ := fun t => ρ t.1.1) (ρs := fun t => ρs t.1.1)
    (z := fun _ => True) (by fun_prop)
    (OpsProdCert.bits_comp (g := fun t : (α × ℕ) × ℕ => t.1.1) hρ (by fun_prop))
    (OpsProdCert.rows_comp (g := fun t : (α × ℕ) × ℕ => t.1.1) hρs (by fun_prop))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun t => hq1 t.1.1)
  have hF := prodResCons_case_polyTime (U := U) (β := (α × ℕ) × ℕ) (q := fun t => q t.1.1)
    (b := fun t => t.1.2) (v := fun t => t.2) (ρ := fun t => ρ t.1.1) (ρs := fun t => ρs t.1.1)
    (z := fun _ => False) (by fun_prop)
    (OpsProdCert.bits_comp (g := fun t : (α × ℕ) × ℕ => t.1.1) hρ (by fun_prop))
    (OpsProdCert.rows_comp (g := fun t : (α × ℕ) × ℕ => t.1.1) hρs (by fun_prop))
    (by fun_prop) (by fun_prop) (by fun_prop) (fun t => hq1 t.1.1)
  have hH : PolyTime fun ξ => (prodResConsLaw (q ξ) (ρ ξ) (ρs ξ)).hyps :=
    prodResConsLaw_hyps_polyTime hq hρ
  have hL : PolyTime fun ξ => logList (q ξ) (ρs ξ) := logList_polyTime hq hρs
  have hZ : PolyTime fun ξ => zeroFlag (ρs ξ) := zeroFlag_polyTime hρs
  have hL₁ := hL.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hH₁ := hH.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hL₂ := hL.comp (g := fun t : (α × ℕ) × ℕ => t.1.1) (by fun_prop)
  have hH₂ := hH.comp (g := fun t : (α × ℕ) × ℕ => t.1.1) (by fun_prop)
  have hZ₂ := hZ.comp (g := fun t : (α × ℕ) × ℕ => t.1.1) (by fun_prop)
  have hρ₂ : PolyTime fun t : (α × ℕ) × ℕ => ρ t.1.1 t.1.2 :=
    hρ.comp (g := fun t : (α × ℕ) × ℕ => t.1) (by fun_prop)
  have hD : PolyTime fun t : (α × ℕ) × ℕ => presByCasesDecSeq.gen (zeroFlag (ρs t.1.1))
      (([] ⟹ [exact t.2 (logList (q t.1.1) (ρs t.1.1))]) :: ([] ⟹ [ρ t.1.1 t.1.2]) ::
        (prodResConsLaw (q t.1.1) (ρ t.1.1) (ρs t.1.1)).hyps)
      fun z _ => prodResCons_decSeq.gen U (q t.1.1) (ρ t.1.1) (ρs t.1.1) z t.1.2 t.2
        (oneHotCaseDecSeq.gen (ρ t.1.1) (q t.1.1)
          (List.map hypLe.gen (oneHotSeqs (ρ t.1.1) (q t.1.1))) t.1.2)
        (hypLe.gen (decSeq z (zeroFlag (ρs t.1.1))))
        (countOfExact.gen₁ t.2 (logList (q t.1.1) (ρs t.1.1))
          (hypLe.gen ([] ⟹ [exact t.2 (logList (q t.1.1) (ρs t.1.1))])))
        (countOfExact.gen₂ t.2 (logList (q t.1.1) (ρs t.1.1))
          (hypLe.gen ([] ⟹ [exact t.2 (logList (q t.1.1) (ρs t.1.1))]))) :=
    presByCasesDecSeq.gen_polyTime hZ₂ (by fun_prop) hT hF
  have hC : PolyTime fun p : α × ℕ => presByCasesCount.gen (logList (q p.1) (ρs p.1))
      (([] ⟹ [ρ p.1 p.2]) :: (prodResConsLaw (q p.1) (ρ p.1) (ρs p.1)).hyps)
      (fun v => presByCasesDecSeq.gen (zeroFlag (ρs p.1))
        (([] ⟹ [exact v (logList (q p.1) (ρs p.1))]) :: ([] ⟹ [ρ p.1 p.2]) ::
          (prodResConsLaw (q p.1) (ρ p.1) (ρs p.1)).hyps)
        fun z _ => prodResCons_decSeq.gen U (q p.1) (ρ p.1) (ρs p.1) z p.2 v
          (oneHotCaseDecSeq.gen (ρ p.1) (q p.1)
            (List.map hypLe.gen (oneHotSeqs (ρ p.1) (q p.1))) p.2)
          (hypLe.gen (decSeq z (zeroFlag (ρs p.1))))
          (countOfExact.gen₁ v (logList (q p.1) (ρs p.1))
            (hypLe.gen ([] ⟹ [exact v (logList (q p.1) (ρs p.1))])))
          (countOfExact.gen₂ v (logList (q p.1) (ρs p.1))
            (hypLe.gen ([] ⟹ [exact v (logList (q p.1) (ρs p.1))]))))
      ((exactCoverLaw.gen τ U (logList (q p.1) (ρs p.1))).headD []) :=
    presByCasesCount.gen_polyTime hL₁ (by fun_prop) hD (by fun_prop)
  simp only [prodResConsLaw.gen, prodResConsLaw.pack]
  exact byCasesIdxEach.gen_polyTime (by fun_prop) hρ hH hC (by fun_prop)

end

end ArithImpl

end TC0SubExp
