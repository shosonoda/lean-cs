import TC0SubExp.Uniform.Compile.Equality
import TC0SubExp.Uniform.Compile.EncCert
import TC0SubExp.Uniform.Pilot.ProofRestCert

/-!
# Certificates of the generators of the equality group (stage U4, part Q1)

Every generator of `TC0SubExp/Uniform/Compile/Equality.lean`, in its order, is polynomial-time
in every model for first-order certificates (`PolyTimeCertFOModel`, which has a machine
instance) as a function of its data, in the compositional form: one hypothesis per
argument, an interface operand by its sign bit and its list of magnitude bits (and its width in
unary), a realizer family by its uncurried form, `@[fun_prop]`.
-/

namespace TC0SubExp

open Formula Cert

/-! ### Bits and arguments of the equality formula -/

namespace Cert

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]
  {B B' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)} {y : (ξ : α) → Interface W (B' ξ)}

/-- The magnitude bit at a position of an interface operand. -/
@[fun_prop, blueprint "uni:magat-poly-time"
  (statement := /-- The magnitude bit at a position of an interface operand is
    polynomial-time in the list of its magnitude bits and the position. -/)]
theorem magAt_polyTime {i : α → ℕ} (hm : PolyTime fun ξ => (x ξ).mags)
    (hi : PolyTime i) : PolyTime fun ξ => magAt (x ξ) (i ξ) :=
  (ArithImpl.magSeq_polyTime hm hi).congr fun _ => ArithImpl.magSeq_eq_magAt _ _

/-- The arguments of the equality formula of two interface operands. -/
@[fun_prop, blueprint "uni:eq-args-poly-time"
  (statement := /-- The arguments of the equality formula of two interface operands are
    polynomial-time in their widths, sign bits and magnitude bits. -/)]
theorem eqArgs_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => eqArgs (x ξ) (y ξ) :=
  (show PolyTime fun ξ => iffFormula (x ξ).sign (y ξ).sign ::
      (List.range (max (B ξ) (B' ξ))).map fun i => iffFormula (magAt (x ξ) i) (magAt (y ξ) i)
    by fun_prop).congr fun ξ => (eqArgs_eq_range (x ξ) (y ξ)).symm

end Cert

namespace PTK

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]
  {F G H : α → Formula W} {As Γ Δ : α → List (Formula W)} {π π₁ π₂ : α → Derivation W}

/-! ### Equivalence of two formulas under a context -/

@[fun_prop] theorem impRefl.gen_polyTime (hF : PolyTime F) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun x => impRefl.gen (F x) (Γ x) (Δ x) := by
  gen_cert [impRefl.gen, impRefl.pack]

@[fun_prop] theorem impTrans.gen_polyTime (hF : PolyTime F) (hG : PolyTime G) (hH : PolyTime H)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => impTrans.gen (F x) (G x) (H x) (Γ x) (Δ x) (π₁ x) (π₂ x) := by
  gen_cert [impTrans.gen, impTrans.pack]

@[fun_prop] theorem weakenPair.gen_polyTime {A : α → Formula W}
    (hF : PolyTime F) (hG : PolyTime G) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hπ : PolyTime π) :
    PolyTime fun x => weakenPair.gen (A x) (F x) (G x) (Γ x) (Δ x) (π x) := by
  gen_cert [weakenPair.gen, weakenPair.pack]

/-! ### Conjunction right and disjunction left for a list -/

@[fun_prop] theorem andRight.gen_polyTime {σ : α → Formula W → Derivation W} (hAs : PolyTime As)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hσ : PolyTime fun p : α × Formula W => σ p.1 p.2) :
    PolyTime fun x => andRight.gen (As x) (Γ x) (Δ x) (σ x) := by
  gen_cert [andRight.gen, andRight.pack, genRuleList, Formula.and]

@[fun_prop] theorem orLeftList.gen_polyTime {σ : α → Formula W → Derivation W}
    (hAs : PolyTime As) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hσ : PolyTime fun p : α × Formula W => σ p.1 p.2) :
    PolyTime fun x => orLeftList.gen (As x) (Γ x) (Δ x) (σ x) := by
  gen_cert [orLeftList.gen, orLeftList.pack, genRuleList, Formula.or]

/-! ### The equivalence formula -/

@[fun_prop] theorem orNegElim.gen_polyTime (hF : PolyTime F) (hG : PolyTime G) :
    PolyTime fun x => orNegElim.gen (F x) (G x) := by
  gen_cert [orNegElim.gen, orNegElim.pack, Formula.or]

@[fun_prop] theorem iffFormulaElim.gen_polyTime (hF : PolyTime F) (hG : PolyTime G) :
    PolyTime fun x => iffFormulaElim.gen (F x) (G x) := by
  gen_cert [iffFormulaElim.gen, iffFormulaElim.pack, ← andLeft₂.gen.eq_1, Formula.or, Formula.and,
    iffFormula]

@[fun_prop] theorem iffFormulaElim.gen_fst_polyTime (hF : PolyTime F) (hG : PolyTime G) :
    PolyTime fun x => (iffFormulaElim.gen (F x) (G x)).1 :=
  PolyTime.fst (iffFormulaElim.gen_polyTime hF hG)

@[fun_prop] theorem iffFormulaElim.gen_snd_polyTime (hF : PolyTime F) (hG : PolyTime G) :
    PolyTime fun x => (iffFormulaElim.gen (F x) (G x)).2 :=
  PolyTime.snd (iffFormulaElim.gen_polyTime hF hG)

@[fun_prop] theorem iffFormulaIntro.gen_polyTime (hF : PolyTime F) (hG : PolyTime G)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => iffFormulaIntro.gen (F x) (G x) (Γ x) (Δ x) (π₁ x) (π₂ x) := by
  gen_cert [iffFormulaIntro.gen, iffFormulaIntro.pack, Formula.or, Formula.and, iffFormula]

@[fun_prop] theorem andIffElim.gen_polyTime (hF : PolyTime F) (hG : PolyTime G)
    (hAs : PolyTime As) :
    PolyTime fun x => andIffElim.gen (F x) (G x) (As x) := by
  gen_cert [andIffElim.gen, andIffElim.pack, ← cutLe.gen.eq_1, Formula.and, iffFormula]

@[fun_prop] theorem andIffElim.gen_fst_polyTime (hF : PolyTime F) (hG : PolyTime G)
    (hAs : PolyTime As) : PolyTime fun x => (andIffElim.gen (F x) (G x) (As x)).1 :=
  PolyTime.fst (andIffElim.gen_polyTime hF hG hAs)

@[fun_prop] theorem andIffElim.gen_snd_polyTime (hF : PolyTime F) (hG : PolyTime G)
    (hAs : PolyTime As) : PolyTime fun x => (andIffElim.gen (F x) (G x) (As x)).2 :=
  PolyTime.snd (andIffElim.gen_polyTime hF hG hAs)

@[fun_prop] theorem andIffElimEither.gen_polyTime (hF : PolyTime F) (hG : PolyTime G)
    (hAs : PolyTime As) : PolyTime fun ξ => andIffElimEither.gen (F ξ) (G ξ) (As ξ) := by
  have hc : PolyTime fun ξ => decide (iffFormula (F ξ) (G ξ) ∈ As ξ) :=
    PolyTime.decideMem (by fun_prop) hAs
  exact PolyTime.ite hc (by fun_prop) (by fun_prop)

/-! ### The equality formula: elimination -/

section Elim

variable {B B' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)} {y : (ξ : α) → Interface W (B' ξ)}
  {i : α → ℕ}

@[fun_prop] theorem eqFormulaElimSign.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => eqFormulaElimSign.gen (x ξ) (y ξ) := by
  gen_cert [eqFormulaElimSign.gen, eqFormulaElimSign.pack]

@[fun_prop] theorem eqFormulaElimMag.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hi : PolyTime i) :
    PolyTime fun ξ => eqFormulaElimMag.gen (x ξ) (y ξ) (i ξ) := by
  gen_cert [eqFormulaElimMag.gen, eqFormulaElimMag.pack, ← weakenLe.gen.eq_1]

@[fun_prop] theorem eqFormulaElimSign.gen_fst_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (eqFormulaElimSign.gen (x ξ) (y ξ)).1 :=
  PolyTime.fst (eqFormulaElimSign.gen_polyTime hB hB' hxs hxm hys hym)

@[fun_prop] theorem eqFormulaElimSign.gen_snd_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (eqFormulaElimSign.gen (x ξ) (y ξ)).2 :=
  PolyTime.snd (eqFormulaElimSign.gen_polyTime hB hB' hxs hxm hys hym)

@[fun_prop] theorem eqFormulaElimMag.gen_fst_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hi : PolyTime i) : PolyTime fun ξ => (eqFormulaElimMag.gen (x ξ) (y ξ) (i ξ)).1 :=
  PolyTime.fst (eqFormulaElimMag.gen_polyTime hB hB' hxs hxm hys hym hi)

@[fun_prop] theorem eqFormulaElimMag.gen_snd_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hi : PolyTime i) : PolyTime fun ξ => (eqFormulaElimMag.gen (x ξ) (y ξ) (i ξ)).2 :=
  PolyTime.snd (eqFormulaElimMag.gen_polyTime hB hB' hxs hxm hys hym hi)

@[fun_prop] theorem eqFormulaElimSignCtx.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun ξ => eqFormulaElimSignCtx.gen (x ξ) (y ξ) (Γ ξ) (Δ ξ) := by
  gen_cert [eqFormulaElimSignCtx.gen, eqFormulaElimSignCtx.pack]

@[fun_prop] theorem eqFormulaElimSignCtx.gen_fst_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun ξ => (eqFormulaElimSignCtx.gen (x ξ) (y ξ) (Γ ξ) (Δ ξ)).1 :=
  PolyTime.fst (eqFormulaElimSignCtx.gen_polyTime hB hB' hxs hxm hys hym hΓ hΔ)

@[fun_prop] theorem eqFormulaElimSignCtx.gen_snd_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun ξ => (eqFormulaElimSignCtx.gen (x ξ) (y ξ) (Γ ξ) (Δ ξ)).2 :=
  PolyTime.snd (eqFormulaElimSignCtx.gen_polyTime hB hB' hxs hxm hys hym hΓ hΔ)

@[fun_prop] theorem eqFormulaElimMagCtx.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hi : PolyTime i) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun ξ => eqFormulaElimMagCtx.gen (x ξ) (y ξ) (i ξ) (Γ ξ) (Δ ξ) := by
  gen_cert [eqFormulaElimMagCtx.gen, eqFormulaElimMagCtx.pack]

@[fun_prop] theorem eqFormulaElimMagCtx.gen_fst_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hi : PolyTime i) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun ξ => (eqFormulaElimMagCtx.gen (x ξ) (y ξ) (i ξ) (Γ ξ) (Δ ξ)).1 :=
  PolyTime.fst (eqFormulaElimMagCtx.gen_polyTime hB hB' hxs hxm hys hym hi hΓ hΔ)

@[fun_prop] theorem eqFormulaElimMagCtx.gen_snd_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hi : PolyTime i) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun ξ => (eqFormulaElimMagCtx.gen (x ξ) (y ξ) (i ξ) (Γ ξ) (Δ ξ)).2 :=
  PolyTime.snd (eqFormulaElimMagCtx.gen_polyTime hB hB' hxs hxm hys hym hi hΓ hΔ)

end Elim

/-! ### The equality formula: introduction -/

section Intro

variable {B B' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)} {y : (ξ : α) → Interface W (B' ξ)}

@[fun_prop, blueprint "uni:eq-intro-poly-time"
  (statement := /-- The generator of the introduction of the equality formula is
    polynomial-time in the two interface operands, the context, the two realizers of the sign
    bits and the two families of realizers on the positions. -/)]
theorem eqFormulaIntro.gen_polyTime {σ₁ σ₂ : α → ℕ → Derivation W}
    (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (hσ₁ : PolyTime fun p : α × ℕ => σ₁ p.1 p.2) (hσ₂ : PolyTime fun p : α × ℕ => σ₂ p.1 p.2) :
    PolyTime fun ξ => eqFormulaIntro.gen (x ξ) (y ξ) (Γ ξ) (Δ ξ) (π₁ ξ) (π₂ ξ) (σ₁ ξ) (σ₂ ξ) := by
  unfold eqFormulaIntro.gen
  fun_prop

@[fun_prop, blueprint "uni:eqseqs-of-formula-poly-time"
  (statement := /-- The generator of the passage from the equality formula to the sequents of
    the equality judgement is polynomial-time in the interface operands, the context and the
    sequent. -/)]
theorem eqSeqsOfEqFormula.gen_polyTime {T : α → Sequent W}
    (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hT : PolyTime T) :
    PolyTime fun ξ => eqSeqsOfEqFormula.gen (x ξ) (y ξ) (Γ ξ) (Δ ξ) (T ξ) := by
  unfold eqSeqsOfEqFormula.gen
  fun_prop

@[fun_prop] theorem eqFormulaOfEqSeqs.gen_polyTime {σ : α → Sequent W → Derivation W}
    (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hσ : PolyTime fun p : α × Sequent W => σ p.1 p.2) :
    PolyTime fun ξ => eqFormulaOfEqSeqs.gen (x ξ) (y ξ) (Γ ξ) (Δ ξ) (σ ξ) := by
  have h₁ : PolyTime fun ξ => σ ξ ([(x ξ).sign] ⟹ [(y ξ).sign]) :=
    PolyTime.comp₂ hσ PolyTime.id' (by fun_prop)
  have h₂ : PolyTime fun ξ => σ ξ ([(y ξ).sign] ⟹ [(x ξ).sign]) :=
    PolyTime.comp₂ hσ PolyTime.id' (by fun_prop)
  have h₃ : PolyTime fun p : α × ℕ => σ p.1 ([magAt (x p.1) p.2] ⟹ [magAt (y p.1) p.2]) :=
    PolyTime.comp₂ hσ (PolyTime.fst PolyTime.id') (by fun_prop)
  have h₄ : PolyTime fun p : α × ℕ => σ p.1 ([magAt (y p.1) p.2] ⟹ [magAt (x p.1) p.2]) :=
    PolyTime.comp₂ hσ (PolyTime.fst PolyTime.id') (by fun_prop)
  exact eqFormulaIntro.gen_polyTime hB hB' hxs hxm hys hym hΓ hΔ h₁ h₂ h₃ h₄

end Intro

/-! ### Reflexivity, symmetry, transitivity, transport of nonnegativity -/

section Axioms

variable {B B' B'' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)}
  {y : (ξ : α) → Interface W (B' ξ)} {z : (ξ : α) → Interface W (B'' ξ)}

@[fun_prop] theorem eqFormulaRefl.gen_polyTime (hB : PolyTime B)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags) :
    PolyTime fun ξ => eqFormulaRefl.gen (x ξ) := by
  gen_cert [eqFormulaRefl.gen, eqFormulaRefl.pack]

@[fun_prop] theorem eqFormulaSymm.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => eqFormulaSymm.gen (x ξ) (y ξ) := by
  gen_cert [eqFormulaSymm.gen, eqFormulaSymm.pack]

@[fun_prop] theorem eqFormulaTrans.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hB'' : PolyTime B'')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hzs : PolyTime fun ξ => (z ξ).sign) (hzm : PolyTime fun ξ => (z ξ).mags) :
    PolyTime fun ξ => eqFormulaTrans.gen (x ξ) (y ξ) (z ξ) := by
  gen_cert [eqFormulaTrans.gen, eqFormulaTrans.pack]

@[fun_prop] theorem eqFormulaNonneg.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => eqFormulaNonneg.gen (x ξ) (y ξ) := by
  gen_cert [eqFormulaNonneg.gen, eqFormulaNonneg.pack]

@[fun_prop] theorem magAtOrMags.gen_polyTime (hB' : PolyTime B')
    (hym : PolyTime fun ξ => (y ξ).mags) {i : α → ℕ} (hi : PolyTime i) :
    PolyTime fun ξ => magAtOrMags.gen (y ξ) (i ξ) := by
  gen_cert [magAtOrMags.gen, magAtOrMags.pack, ← weakenLe.gen.eq_1, Formula.or]

@[fun_prop] theorem orMagsImp.gen_polyTime {σ : α → ℕ → Derivation W} (hB : PolyTime B)
    (hB' : PolyTime B') (hxm : PolyTime fun ξ => (x ξ).mags)
    (hym : PolyTime fun ξ => (y ξ).mags) (hΓ : PolyTime Γ)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => orMagsImp.gen (x ξ) (y ξ) (Γ ξ) (σ ξ) := by
  gen_cert [orMagsImp.gen, genRuleList, Formula.or]

@[fun_prop] theorem negSignImp.gen_polyTime {σ : α → ℕ → Derivation W} (hB : PolyTime B)
    (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hπ : PolyTime π) (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => negSignImp.gen (x ξ) (y ξ) (Γ ξ) (π ξ) (σ ξ) := by
  gen_cert [negSignImp.gen, negSignImp.pack, Formula.or, Formula.and]

@[fun_prop] theorem eqFormulaNeg.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => eqFormulaNeg.gen (x ξ) (y ξ) := by
  gen_cert [eqFormulaNeg.gen, eqFormulaNeg.pack]

end Axioms

end PTK

/-! ## The generators of the equality axioms at the encodings of bounded depth

The generators of `Cert.compile_equality_realized` are the PTK generators at the encodings of
the expressions. The compile generator reads the expressions as first-order data and encodes
them at a depth bound `k` (`Cert.encN`, equal to the library's encoding at depth at most `k`):
the five generators are then polynomial-time functions of the expressions. -/

namespace Cert

open CertFO ArithImpl

variable [PolyTimeCertFOModel] [PolyTimeCRTData] {α W : Type} [HasCode α] [HasCode W]
  [DecidableEq W] [Inhabited W] {a b d : α → FExpr W}

@[blueprint "uni:compile-equality-poly-time"
  (statement := /-- In a model for first-order certificates with the data of the Chinese
    remaindering, for every constant $k$: the generators of reflexivity, symmetry,
    transitivity, the congruence of negation and the transport of nonnegativity at the
    encodings at depth $k$ of first-order expressions are polynomial-time functions of the
    expressions. -/)]
theorem compileEquality_refl_polyTime (k : ℕ) (ha : PolyTime a) :
    PolyTime fun ξ => PTK.eqFormulaRefl.gen (encN k (a ξ)).2 := by
  fun_prop

theorem compileEquality_symm_polyTime (k : ℕ) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => PTK.eqFormulaSymm.gen (encN k (a ξ)).2 (encN k (b ξ)).2 := by
  fun_prop

theorem compileEquality_trans_polyTime (k : ℕ) (ha : PolyTime a) (hb : PolyTime b)
    (hd : PolyTime d) :
    PolyTime fun ξ =>
      PTK.eqFormulaTrans.gen (encN k (a ξ)).2 (encN k (b ξ)).2 (encN k (d ξ)).2 := by
  fun_prop

theorem compileEquality_neg_polyTime (k : ℕ) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => PTK.eqFormulaNeg.gen (encN k (a ξ)).2 (encN k (b ξ)).2 := by
  fun_prop

theorem compileEquality_nonneg_polyTime (k : ℕ) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => PTK.eqFormulaNonneg.gen (encN k (a ξ)).2 (encN k (b ξ)).2 := by
  fun_prop

end Cert

end TC0SubExp
