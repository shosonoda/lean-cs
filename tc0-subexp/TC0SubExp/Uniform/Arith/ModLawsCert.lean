import TC0SubExp.Uniform.Arith.ModLaws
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

/-!
# Certificates of the generators of `Arith/ModLaws.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/ModLaws.lean`, in its order, with the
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

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-! ### Helpers: the formal residue formula, and evaluation over a constant template -/

/-- The formal residue formula `modIsAtom q r ℓ` (`ArithImpl/ModLaws.lean`): a disjunction over
a filtered range, polynomial-time in its three numbers (unary). -/
@[fun_prop] theorem modIsAtom_polyTime {q r ℓ : α → ℕ} (hq : PolyTime q) (hr : PolyTime r)
    (hℓ : PolyTime ℓ) : PolyTime fun x => modIsAtom (q x) (r x) (ℓ x) := by
  unfold modIsAtom
  fun_prop

omit [DecidableEq U] in
/-- The images of a constant list (of indices without a code) under a family of formulas. -/
private theorem map_const_polyTime {ι : Type} {g : α → ι → Formula U}
    (hg : ∀ i, PolyTime fun x => g x i) :
    ∀ l : List ι, PolyTime fun x => l.map (g x)
  | [] => by simpa using PolyTime.const (α := α) ([] : List (Formula U))
  | i :: l => by simpa using PolyTime.cons (hg i) (map_const_polyTime hg l)

omit [DecidableEq U] in
/-- `cutList.gen` over a constant list of indices (no code of the index type is needed). -/
private theorem cutList_const_polyTime {ι : Type} {g : α → ι → Formula U}
    {σ : α → ι → Derivation U} {Γ Δ : α → List (Formula U)} (hg : ∀ i, PolyTime fun x => g x i)
    (hσ : ∀ i, PolyTime fun x => σ x i) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    ∀ (l : List ι) {π : α → Derivation U}, PolyTime π →
      PolyTime fun x => cutList.gen (g x) (σ x) (Γ x) (Δ x) l (π x)
  | [], π, hπ => by simpa only [cutList.gen_nil] using hπ
  | i :: l, π, hπ => by
    simp only [cutList.gen_cons]
    have hm := map_const_polyTime hg l
    exact cutList_const_polyTime hg hσ hΓ hΔ l (by fun_prop)

/-- `decSeqSubst.gen` at a constant assignment and a constant formula over an index type without
a code (a vector of atoms `![…]`): polynomial-time atom by atom. -/
private theorem decSeqSubst_const_polyTime {ι : Type} [DecidableEq ι] (τ : ι → Prop)
    [DecidablePred τ] (C : Formula ι) {θ : α → ι → Formula U} {σ : α → ι → Derivation U}
    (hθ : ∀ v, PolyTime fun x => θ x v) (hσ : ∀ v, PolyTime fun x => σ x v) :
    PolyTime fun x => decSeqSubst.gen τ (θ x) C (σ x) := by
  delta decSeqSubst.gen
  rcases h : C.vars.getLast? with _ | v₀
  · exact evalGenFlat_false_polyTime.comp (PolyTime.subst_const hθ C)
  · dsimp only
    have hθ₀ : ∀ v, PolyTime fun x => decSeqSubst.total (θ x) C v₀ v := fun v => by
      by_cases hv : v ∈ C.vars <;> simp only [decSeqSubst.total, hv, ↓reduceIte] <;>
        exact hθ _
    have hg : ∀ v, PolyTime fun x => decSeqSubst.litF τ (decSeqSubst.total (θ x) C v₀) v :=
      fun v => PolyTime.subst_const hθ₀ _
    have hl : ∀ v, PolyTime fun x => decSeqSubst.lit τ (θ x) (σ x) v := fun v => by
      by_cases hv : τ v <;> simp only [decSeqSubst.lit, hv, ↓reduceIte]
      · exact hσ v
      · exact negR.gen_polyTime (hθ v) (PolyTime.const _) (PolyTime.const _) (hσ v)
    have hπ := PolyTime.substDerivation_const hθ₀ (evalGenFlat (fun v => decide (τ v)) C.vars C)
    have hs := PolyTime.subst_const hθ₀ C
    have hm := map_const_polyTime hg C.vars
    split_ifs
    · exact cutList_const_polyTime hg (fun v => by fun_prop) (by fun_prop) (by fun_prop) _ hπ
    · exact cutList_const_polyTime hg (fun v => by fun_prop) (by fun_prop) (by fun_prop) _
        (by fun_prop)

/-! ### The certificates -/

/-- Certificate of `modIsValLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:modisvallaw-gen-poly-time"
  (statement := /-- The generator of `modIsValLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem modIsValLaw.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q r : α → ℕ}
    {As : α → List (Formula U)} {v : α → ℕ} (hq : PolyTime q) (hr : PolyTime r) (hAs : PolyTime As)
    (hv : PolyTime v) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => modIsValLaw.gen U (q ξ) (r ξ) (As ξ) (v ξ)) := by
  bitseq_cert2 [modIsValLaw.gen, modIsValLaw.pack]

/-- Certificate of `modIsVal_decSeq.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:modisval-decseq-gen-poly-time"
  (statement := /-- The generator of `modIsVal\_decSeq` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem modIsVal_decSeq.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q r : α → ℕ}
    {As : α → List (Formula U)} {v : α → ℕ} {π₁ π₂ : α → Derivation U} (_hq : PolyTime q)
    (_hr : PolyTime r) (_hAs : PolyTime As) (_hv : PolyTime v) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => modIsVal_decSeq.gen U (q ξ) (r ξ) (As ξ) (v ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [modIsVal_decSeq.gen, modIsVal_decSeq.pack]

/-- Certificate of `modOneHotLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:modonehotlaw-gen-poly-time"
  (statement := /-- The generator of `modOneHotLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem modOneHotLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {As : α → List (Formula U)} (_hq : PolyTime q) (_hAs : PolyTime As) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => modOneHotLaw.gen τ U (q ξ) (As ξ)) := by
  bitseq_cert2 [modOneHotLaw.gen, modOneHotLaw.pack]

/-- Certificate of `resStep_decSeq_mux.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resstep-decseq-mux-gen-poly-time"
  (statement := /-- The generator of `resStep\_decSeq\_mux` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.resStep_decSeq_mux.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData]
    {c a b : α → Formula U} {p : α → Prop} [∀ ξ : α, Decidable (p ξ)] {pa : α → Prop}
    [∀ ξ : α, Decidable (pa ξ)] {pb : α → Prop} [∀ ξ : α, Decidable (pb ξ)]
    {π₁ π₂ π₃ : α → Derivation U} (hc : PolyTime c) (ha : PolyTime a) (hb : PolyTime b)
    (hp : PolyTime fun ξ => decide (p ξ)) (hpa : PolyTime fun ξ => decide (pa ξ))
    (hpb : PolyTime fun ξ => decide (pb ξ)) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (hπ₃ : PolyTime π₃) :
    PolyTime
      (fun ξ => _root_.TC0SubExp.PTK.resStep_decSeq_mux.gen U (c ξ) (a ξ) (b ξ) (p ξ) (pa ξ) (pb ξ)
        (π₁ ξ) (π₂ ξ) (π₃ ξ)) := by
  have hθ : ∀ v, PolyTime fun ξ => (![c ξ, a ξ, b ξ] : Fin 3 → Formula U) v :=
    fun v => PolyTime.vecCons v hc fun w => PolyTime.vecCons w ha fun u =>
      PolyTime.vecCons u hb fun z => z.elim0
  have hσ : ∀ v, PolyTime fun ξ => (![π₁ ξ, π₂ ξ, π₃ ξ] : Fin 3 → Derivation U) v :=
    fun v => PolyTime.vecCons v hπ₁ fun w => PolyTime.vecCons w hπ₂ fun u =>
      PolyTime.vecCons u hπ₃ fun z => z.elim0
  /- The assignment is a vector of three decided Booleans: split on them, then the template
  and the assignment are constant. -/
  have key : ∀ b₁ b₂ b₃ : Bool, PolyTime fun ξ =>
      decSeqSubst.gen (fun v => ![b₁, b₂, b₃] v = true) ![c ξ, a ξ, b ξ]
        (mux (var 0) (var 1) (var 2)) ![π₁ ξ, π₂ ξ, π₃ ξ] :=
    fun _ _ _ => decSeqSubst_const_polyTime _ _ hθ hσ
  have h := PolyTime.cond hp
    (PolyTime.cond hpa (PolyTime.cond hpb (key true true true) (key true true false))
      (PolyTime.cond hpb (key true false true) (key true false false)))
    (PolyTime.cond hpa (PolyTime.cond hpb (key false true true) (key false true false))
      (PolyTime.cond hpb (key false false true) (key false false false)))
  refine h.congr fun ξ => ?_
  simp only [_root_.TC0SubExp.PTK.resStep_decSeq_mux.gen,
    _root_.TC0SubExp.PTK.resStep_decSeq_mux.pack]
  cases decide (p ξ) <;> cases decide (pa ξ) <;> cases decide (pb ξ) <;> rfl

/-- Certificate of `resStep_case.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resstep-case-gen-poly-time"
  (statement := /-- The generator of `resStep\_case` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resStep_case.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {X : α → BitSeq U} {W r v : α → ℕ} {p : α → Prop} [∀ ξ : α, Decidable (p ξ)] (hq : PolyTime q)
    (hX : PolyTime fun ζ : α × ℕ => X ζ.1 ζ.2) (hW : PolyTime W) (hr : PolyTime r) (hv : PolyTime v)
    (hp : PolyTime fun ξ => decide (p ξ)) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resStep_case.gen U (q ξ) (X ξ) (W ξ) (r ξ) (v ξ) (p ξ)) := by
  bitseq_cert2 [resStep_case.gen, resStep_case.pack, decSeq]

/-- Certificate of `resStepLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ressteplaw-gen-poly-time"
  (statement := /-- The generator of `resStepLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resStepLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {X : α → BitSeq U} {W : α → ℕ} (_hq : PolyTime q) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hW : PolyTime W) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resStepLaw.gen τ U (q ξ) (X ξ) (W ξ)) := by
  bitseq_cert2 [resStepLaw.gen, resStepLaw.pack]

/-- Certificate of `resStep.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resstep-gen-poly-time"
  (statement := /-- The generator of `resStep` is polynomial-time, in every model of polynomial-time
    computation for the law tools, as a function of its data: the bits of the bit sequences are
    polynomial-time functions of the input and of the position (in unary). -/)]
theorem resStep.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {X : α → BitSeq U} {i r : α → ℕ} (_hq : PolyTime q) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hi : PolyTime i) (_hr : PolyTime r) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resStep.gen τ U (q ξ) (X ξ) (i ξ) (r ξ)) := by
  bitseq_cert2 [resStep.gen, resStep.pack]

/-- Certificate of `resHighLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:reshighlaw-gen-poly-time"
  (statement := /-- The generator of `resHighLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resHighLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {X : α → BitSeq U} {W W' : α → ℕ} (_hq : PolyTime q) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hW : PolyTime W) (_hW' : PolyTime W') (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resHighLaw.gen τ U (q ξ) (X ξ) (W ξ) (W' ξ)) := by
  bitseq_cert2 [resHighLaw.gen, resHighLaw.pack]

/-- Certificate of `resCongrLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rescongrlaw-gen-poly-time"
  (statement := /-- The generator of `resCongrLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resCongrLaw.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {X X' : α → BitSeq U} {W : α → ℕ} (_hq : PolyTime q) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (_hW : PolyTime W) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resCongrLaw.gen U (q ξ) (X ξ) (X' ξ) (W ξ)) := by
  bitseq_cert2 [resCongrLaw.gen, resCongrLaw.pack]

/-- Certificate of `resOfNatLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resofnatlaw-gen-poly-time"
  (statement := /-- The generator of `resOfNatLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resOfNatLaw.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q k W : α → ℕ}
    (_hq : PolyTime q) (_hk : PolyTime k) (_hW : PolyTime W) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resOfNatLaw.gen U (q ξ) (k ξ) (W ξ)) := by
  bitseq_cert2 [resOfNatLaw.gen, resOfNatLaw.pack]

/-- Certificate of `resIsZero_decSeq.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resiszero-decseq-gen-poly-time"
  (statement := /-- The generator of `resIsZero\_decSeq` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resIsZero_decSeq.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q r : α → ℕ}
    {X : α → BitSeq U} (_hq : PolyTime q) (_hr : PolyTime r)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resIsZero_decSeq.gen U (q ξ) (r ξ) (X ξ)) := by
  bitseq_cert2 [resIsZero_decSeq.gen, resIsZero_decSeq.pack]

/-- Certificate of `resAdd_concl_intro.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resadd-concl-intro-gen-poly-time"
  (statement := /-- The generator of `resAdd\_concl\_intro` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resAdd_concl_intro.gen_polyTime {q : α → ℕ} {X Y : α → BitSeq U} {i : α → ℕ}
    {π₁ π₂ : α → ℕ → ℕ → Derivation U} (_hq : PolyTime q)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hi : PolyTime i) (_hπ₁ : PolyTime fun p : α × ℕ × ℕ => π₁ p.1 p.2.1 p.2.2)
    (_hπ₂ : PolyTime fun p : α × ℕ × ℕ => π₂ p.1 p.2.1 p.2.2) :
    PolyTime (fun ξ => resAdd_concl_intro.gen U (q ξ) (X ξ) (Y ξ) (i ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [resAdd_concl_intro.gen, resAdd_concl_intro.pack]

/-- Certificate of `resShift_range_map_each.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resshift-range-map-each-gen-poly-time"
  (statement := /-- The generator of `resShift\_range\_map\_each` is polynomial-time, in every model
    of polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.resShift_range_map_each.gen_polyTime {k : α → ℕ}
    {f : α → ℕ → Sequent U} {π₁ : α → ℕ → Derivation U} (_hk : PolyTime k)
    (_hf : PolyTime fun p : α × ℕ => f p.1 p.2) (_hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.resShift_range_map_each.gen U (k ξ) (f ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.resShift_range_map_each.gen,
    _root_.TC0SubExp.PTK.resShift_range_map_each.pack]

/-- Certificate of `resAddLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:resaddlaw-gen-poly-time"
  (statement := /-- The generator of `resAddLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resAddLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {X Y : α → BitSeq U} {n : α → ℕ} (_hq : PolyTime q) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hn : PolyTime n) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resAddLaw.gen τ (carryRecGen τ) U (q ξ) (X ξ) (Y ξ) (n ξ)) := by
  bitseq_cert2 [resAddLaw.gen, resAddLaw.pack]

/-- Certificate of `resShiftLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resshiftlaw-gen-poly-time"
  (statement := /-- The generator of `resShiftLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resShiftLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {Y P : α → BitSeq U} {j n : α → ℕ} (_hq : PolyTime q)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hP : PolyTime fun p : α × ℕ => P p.1 p.2)
    (_hj : PolyTime j) (_hn : PolyTime n) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resShiftLaw.gen τ U (q ξ) (Y ξ) (P ξ) (j ξ) (n ξ)) := by
  bitseq_cert2 [resShiftLaw.gen, resShiftLaw.pack]

end

end ArithImpl

end TC0SubExp
