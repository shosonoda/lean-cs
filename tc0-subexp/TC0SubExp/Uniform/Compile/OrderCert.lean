import TC0SubExp.Uniform.Compile.Order
import TC0SubExp.Uniform.Compile.EqualityCert
import TC0SubExp.Uniform.Compile.CanCert

/-!
# Certificates of the generators of the order axioms (stage P2, part Q3)

Every generator of `TC0SubExp/Uniform/Compile/Order.lean`, in its order, is polynomial-time in
every model for first-order certificates (`PolyTimeCertFOModel`, which has a machine instance)
as a function of its data, in the compositional form: one hypothesis per argument,
an interface operand by its width, its sign bit and its list of magnitude bits, a realizer
family by its uncurried form, `@[fun_prop]`. The generators of a package with law generators
`A : ArithPackageGen` are certified relative to the certificates of the four generator fields
of the order laws (`OrderFieldsPolyTime A`), which the instance `arithPackageGen` discharges.
-/

namespace TC0SubExp

open Formula Cert ArithImpl

namespace Cert.Order

open PTK

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]
  {F : α → Formula W} {Γ Δ : α → List (Formula W)} {π : α → PTK.Derivation W}

omit [PolyTimeCertFOModel] in
/-- The magnitude bits of the constant `0`: `⊥` at every position. -/
@[blueprint "uni:order-mags-const-zero"
  (statement := /-- The magnitude bits of the constant $\underline0$ of width $B$ are $B$
    copies of $\bot$. -/)]
theorem mags_const_zero {V : Type} (B : ℕ) :
    (Interface.const B 0 : Interface V B).mags = List.replicate B Formula.bot := by
  simp [Interface.mags, Interface.const, List.ofFn_const]

omit [DecidableEq W] in
/-- The sign bit of the constant `0` at a width given by a polynomial-time function. -/
@[fun_prop] theorem const_zero_sign_polyTime {Bz : α → ℕ} :
    PolyTime fun ξ => (Interface.const (Bz ξ) 0 : Interface W (Bz ξ)).sign :=
  (PolyTime.const Formula.bot).congr fun ξ => (sign_const_zero (Bz ξ)).symm

omit [DecidableEq W] in
/-- The magnitude bits of the constant `0` at a width given by a polynomial-time function. -/
@[fun_prop] theorem const_zero_mags_polyTime {Bz : α → ℕ} (hBz : PolyTime Bz) :
    PolyTime fun ξ => (Interface.const (Bz ξ) 0 : Interface W (Bz ξ)).mags :=
  (show PolyTime fun ξ => List.replicate (Bz ξ) (Formula.bot : Formula W) by fun_prop).congr
    fun ξ => (mags_const_zero (Bz ξ)).symm

/-! ### Generic PTK derivations -/

@[fun_prop] theorem botLeft.gen_polyTime (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun ξ => botLeft.gen (Γ ξ) (Δ ξ) := by
  gen_cert [botLeft.gen, botLeft.pack]

@[fun_prop] theorem nnCtx.gen_polyTime (hF : PolyTime F) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun ξ => nnCtx.gen (F ξ) (Γ ξ) (Δ ξ) := by
  gen_cert [nnCtx.gen, nnCtx.pack]

variable {B B' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)} {y : (ξ : α) → Interface W (B' ξ)}

@[fun_prop] theorem eqSeqsCtx.gen_polyTime {T : α → Sequent W}
    (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hT : PolyTime T) :
    PolyTime fun ξ => eqSeqsCtx.gen (x ξ) (y ξ) (Γ ξ) (Δ ξ) (T ξ) := by
  have hA : PolyTime fun ξ => eqArgs (x ξ) (y ξ) := by fun_prop
  have h₁ : PolyTime fun ξ => decide (iffFormula ((T ξ).ante.headD Formula.bot)
      ((T ξ).succ.headD Formula.bot) ∈ eqArgs (x ξ) (y ξ)) :=
    PolyTime.decideMem (by fun_prop) hA
  have h₂ : PolyTime fun ξ => decide (iffFormula ((T ξ).succ.headD Formula.bot)
      ((T ξ).ante.headD Formula.bot) ∈ eqArgs (x ξ) (y ξ)) :=
    PolyTime.decideMem (by fun_prop) hA
  have hc : PolyTime fun ξ => decide (iffFormula ((T ξ).ante.headD Formula.bot)
      ((T ξ).succ.headD Formula.bot) ∈ eqArgs (x ξ) (y ξ) ∨
      iffFormula ((T ξ).succ.headD Formula.bot) ((T ξ).ante.headD Formula.bot) ∈
        eqArgs (x ξ) (y ξ)) :=
    (PolyTime.cond h₁ (PolyTime.const true) h₂).congr fun ξ => by
      rw [Bool.decide_or]
      cases decide (iffFormula ((T ξ).ante.headD Formula.bot) ((T ξ).succ.headD Formula.bot) ∈
        eqArgs (x ξ) (y ξ)) <;> rfl
  unfold eqSeqsCtx.gen
  exact PolyTime.ite hc (by fun_prop) (by fun_prop)

@[fun_prop] theorem eqFormulaOfEqSeqsCtx.gen_polyTime {σ : α → Sequent W → PTK.Derivation W}
    (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hσ : PolyTime fun p : α × Sequent W => σ p.1 p.2) :
    PolyTime fun ξ => eqFormulaOfEqSeqsCtx.gen (x ξ) (y ξ) (Γ ξ) (Δ ξ) (σ ξ) := by
  have h₁ : PolyTime fun ξ => σ ξ ([(x ξ).sign] ⟹ [(y ξ).sign]) :=
    PolyTime.comp₂ hσ PolyTime.id' (by fun_prop)
  have h₂ : PolyTime fun ξ => σ ξ ([(y ξ).sign] ⟹ [(x ξ).sign]) :=
    PolyTime.comp₂ hσ PolyTime.id' (by fun_prop)
  have h₃ : PolyTime fun p : α × ℕ => σ p.1 ([magAt (x p.1) p.2] ⟹ [magAt (y p.1) p.2]) :=
    PolyTime.comp₂ hσ (PolyTime.fst PolyTime.id') (by fun_prop)
  have h₄ : PolyTime fun p : α × ℕ => σ p.1 ([magAt (y p.1) p.2] ⟹ [magAt (x p.1) p.2]) :=
    PolyTime.comp₂ hσ (PolyTime.fst PolyTime.id') (by fun_prop)
  exact PTK.eqFormulaIntro.gen_polyTime hB hB' hxs hxm hys hym hΓ hΔ h₁ h₂ h₃ h₄

@[fun_prop] theorem zeroOrMags.gen_polyTime {Bz : α → ℕ} (hB : PolyTime B) (hBz : PolyTime Bz)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hΔ : PolyTime Δ) (hπ : PolyTime π) :
    PolyTime fun ξ => zeroOrMags.gen (x ξ) (Bz ξ) (Δ ξ) (π ξ) := by
  have hzs : PolyTime fun ξ => (Interface.const (Bz ξ) 0 : Interface W (Bz ξ)).sign :=
    const_zero_sign_polyTime
  have hzm := const_zero_mags_polyTime (W := W) hBz
  have hσ₁ : PolyTime fun p : α × ℕ => if p.2 < B p.1 then
      PTK.weakenLe.gen [magAt (x p.1) p.2] [magAt (x p.1) p.2] [magAt (x p.1) p.2]
        (Formula.bot :: Δ p.1) (PTK.ax.gen (magAt (x p.1) p.2))
    else botLeft.gen [] (Formula.bot :: Δ p.1) :=
    PolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)
  unfold zeroOrMags.gen
  exact PTK.eqFormulaIntro.gen_polyTime hB hBz hxs hxm hzs hzm (PolyTime.const _) hΔ
    (by fun_prop) (by fun_prop) hσ₁ (by fun_prop)

/-! ### The four order laws -/

section Laws

variable {A : ArithPackageGen} {πx πy : α → PTK.Derivation W}

omit [DecidableEq W] in
/-- The family `pairN` of two padded operands, by sign bits and by magnitude bits. -/
theorem pairN_resize_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    (PolyTime fun p : α × ℕ => (pairN (resize (x p.1) (max (B p.1) (B' p.1)))
      (resize (y p.1) (max (B p.1) (B' p.1))) p.2).sign) ∧
    PolyTime fun p : α × ℕ => (pairN (resize (x p.1) (max (B p.1) (B' p.1)))
      (resize (y p.1) (max (B p.1) (B' p.1))) p.2).mags := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  have h1 := resize_mags_polyTime hxm hW
  have h2 := resize_mags_polyTime hym hW
  refine ⟨(show PolyTime fun p : α × ℕ => pairN (x p.1).sign (y p.1).sign p.2 by fun_prop).congr
      fun p => by rw [pairN_sign]; rfl, ?_⟩
  exact (show PolyTime fun p : α × ℕ => pairN (resize (x p.1) (max (B p.1) (B' p.1))).mags
      (resize (y p.1) (max (B p.1) (B' p.1))).mags p.2 by fun_prop).congr
    fun p => by rw [pairN_mags]; rfl

omit [DecidableEq W] in
/-- Certificate of `sqNonneg.gen`, relative to the certificate of the field `A.sqNonnegGen`
and of the sign bit of `Mul(x, x)`. -/
@[fun_prop] theorem sqNonneg.gen_polyTime (hA : PolyTime fun B : ℕ => A.sqNonnegGen B)
    (hB : PolyTime B) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hu : PolyTime fun ξ => (A.toArithTemplates.mulPad (x ξ) (x ξ)).sign) (hπ : PolyTime π) :
    PolyTime fun ξ => sqNonneg.gen A (x ξ) (π ξ) := by
  have hW : PolyTime fun ξ => max (B ξ) (B ξ) := by fun_prop
  have hs' : PolyTime fun p : α × ℕ => (resize (x p.1) (max (B p.1) (B p.1))).sign :=
    hxs.comp (PolyTime.fst PolyTime.id')
  have hm' : PolyTime fun p : α × ℕ => (resize (x p.1) (max (B p.1) (B p.1))).mags :=
    (resize_mags_polyTime hxm hW).comp (PolyTime.fst PolyTime.id')
  have hσ : PolyTime fun p : α × ℕ => PTK.canSeqPad.gen (x p.1) (max (B p.1) (B p.1)) (π p.1) :=
    (PTK.canSeqPad.gen_polyTime hxs hxm hW hπ).comp (PolyTime.fst PolyTime.id')
  have h := eraseChain.gen_polyTime (m := fun _ => 1)
    (xs := fun ξ _ => resize (x ξ) (max (B ξ) (B ξ)))
    (σ := fun ξ _ => PTK.canSeqPad.gen (x ξ) (max (B ξ) (B ξ)) (π ξ)) (PolyTime.const 1) hW hs' hm'
    hxs hσ (hA.comp hW)
  unfold sqNonneg.gen sqNonneg.pack
  exact negR.gen_polyTime hu (PolyTime.const _) (PolyTime.const _)
    (PolyTime.headD' h (PolyTime.const []))

/-- Certificate of `addNonneg.gen`, relative to the certificate of the field `A.addNonnegGen`
and of the sign bit of `Add(x, y)`. -/
@[fun_prop] theorem addNonneg.gen_polyTime (hA : PolyTime fun B : ℕ => A.addNonnegGen B)
    (hB : PolyTime B) (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hys : PolyTime fun ξ => (y ξ).sign)
    (hym : PolyTime fun ξ => (y ξ).mags)
    (hu : PolyTime fun ξ => (A.toArithTemplates.addPad (x ξ) (y ξ)).sign)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => addNonneg.gen A (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  obtain ⟨hs', hm'⟩ := pairN_resize_polyTime hB hB' hxs hxm hys hym
  have hpx := resize_mags_polyTime hxm hW
  have hpy := resize_mags_polyTime hym hW
  have hcx := PTK.canSeqPad.gen_polyTime hxs hxm hW hπx
  have hcy := PTK.canSeqPad.gen_polyTime hys hym hW hπy
  have hlaw := eraseAssign.gen_polyTime (m := fun _ => 2)
    (xs := fun ξ => pairN (resize (x ξ) (max (B ξ) (B' ξ))) (resize (y ξ) (max (B ξ) (B' ξ))))
    (PolyTime.const 2) hW hs' hm' hxs (hA.comp hW)
  have hρ : PolyTime fun p : α × Sequent W => nnCtx.gen (p.2.ante.headD Formula.bot)
      [Formula.neg (x p.1).sign, Formula.neg (y p.1).sign] [] := by fun_prop
  unfold addNonneg.gen addNonneg.pack
  fun_prop

variable {C : α → ℕ} {u : (ξ : α) → Interface W (C ξ)} {Bz : α → ℕ} {T : α → Sequent W}

@[fun_prop] theorem addEqZeroHyp.gen_polyTime (hC : PolyTime C) (hBz : PolyTime Bz)
    (hus : PolyTime fun ξ => (u ξ).sign) (hum : PolyTime fun ξ => (u ξ).mags)
    (hΓ : PolyTime Γ) (hT : PolyTime T) :
    PolyTime fun ξ => addEqZeroHyp.gen (u ξ) (Bz ξ) (Γ ξ) (T ξ) := by
  have hzm := const_zero_mags_polyTime (W := W) hBz
  have he : PolyTime fun ξ => (T ξ).succ.isEmpty := by
    exact PolyTime.listCases (F := fun _ l => l.isEmpty) (d := fun _ => true)
      (f := fun _ _ _ => false) (l := fun ξ => (T ξ).succ) (fun _ => rfl) (fun _ _ _ => rfl)
      (by fun_prop) (PolyTime.const _) (PolyTime.const _)
  unfold addEqZeroHyp.gen
  exact PolyTime.cond he (by fun_prop) (by fun_prop)

/-- Certificate of `addEqZero.gen`, relative to the certificate of the field
`A.addEqZeroGen` and of the bits of `Add(x, y)`. -/
@[fun_prop] theorem addEqZero.gen_polyTime (hA : PolyTime fun B : ℕ => A.addEqZeroGen B)
    (hB : PolyTime B) (hB' : PolyTime B') (hBz : PolyTime Bz)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hus : PolyTime fun ξ => (A.toArithTemplates.addPad (x ξ) (y ξ)).sign)
    (hum : PolyTime fun ξ => (A.toArithTemplates.addPad (x ξ) (y ξ)).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => addEqZero.gen A (x ξ) (y ξ) (Bz ξ) (πx ξ) (πy ξ) := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  have hW1 : PolyTime fun ξ => max (B ξ) (B' ξ) + 1 := by fun_prop
  obtain ⟨hs', hm'⟩ := pairN_resize_polyTime hB hB' hxs hxm hys hym
  have hpx := resize_mags_polyTime hxm hW
  have hpy := resize_mags_polyTime hym hW
  have hzm := const_zero_mags_polyTime (W := W) hBz
  have hzm' := const_zero_mags_polyTime (W := W) hW
  have hzm'' := const_zero_mags_polyTime (W := W) hW1
  have hcx := PTK.canSeqPad.gen_polyTime hxs hxm hW hπx
  have hcy := PTK.canSeqPad.gen_polyTime hys hym hW hπy
  have hvs : PolyTime fun ξ => (A.toArithTemplates.addOf (resize (x ξ) (max (B ξ) (B' ξ)))
      (resize (y ξ) (max (B ξ) (B' ξ)))).sign := hus
  have hvm : PolyTime fun ξ => (A.toArithTemplates.addOf (resize (x ξ) (max (B ξ) (B' ξ)))
      (resize (y ξ) (max (B ξ) (B' ξ)))).mags := hum
  have hlaw := eraseAssign.gen_polyTime (m := fun _ => 2)
    (xs := fun ξ => pairN (resize (x ξ) (max (B ξ) (B' ξ))) (resize (y ξ) (max (B ξ) (B' ξ))))
    (PolyTime.const 2) hW hs' hm' hxs (hA.comp hW)
  have hPs : PolyTime fun ξ => resize (x ξ) (max (B ξ) (B' ξ)) ≐
      Interface.const (max (B ξ) (B' ξ)) 0 := by fun_prop
  have hDs : PolyTime fun ξ => [(resize (x ξ) (max (B ξ) (B' ξ))).nnSeq,
      (resize (y ξ) (max (B ξ) (B' ξ))).nnSeq] ++
      (A.toArithTemplates.addOf (resize (x ξ) (max (B ξ) (B' ξ)))
        (resize (y ξ) (max (B ξ) (B' ξ))) ≐ Interface.const (max (B ξ) (B' ξ) + 1) 0) := by
    fun_prop
  have hΓ : PolyTime fun ξ => [Formula.neg (x ξ).sign, Formula.neg (y ξ).sign,
      eqFormula (A.toArithTemplates.addPad (x ξ) (y ξ))
        (Interface.const (Bz ξ) 0 : Interface W (Bz ξ))] := by fun_prop
  have hρ : PolyTime fun p : α × Sequent W =>
      addEqZeroHyp.gen (A.toArithTemplates.addPad (x p.1) (y p.1)) (Bz p.1)
        [Formula.neg (x p.1).sign, Formula.neg (y p.1).sign,
          eqFormula (A.toArithTemplates.addPad (x p.1) (y p.1))
            (Interface.const (Bz p.1) 0 : Interface W (Bz p.1))] p.2 :=
    addEqZeroHyp.gen_polyTime (hW1.comp (PolyTime.fst PolyTime.id'))
      (hBz.comp (PolyTime.fst PolyTime.id')) (hus.comp (PolyTime.fst PolyTime.id'))
      (hum.comp (PolyTime.fst PolyTime.id')) (hΓ.comp (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id')
  have hσ : PolyTime fun p : α × Sequent W => chainFin.gen 2
      (pairN (PTK.canSeqPad.gen (x p.1) (max (B p.1) (B' p.1)) (πx p.1))
        (PTK.canSeqPad.gen (y p.1) (max (B p.1) (B' p.1)) (πy p.1)))
      (addCtxGenN [Formula.neg (x p.1).sign, Formula.neg (y p.1).sign,
          eqFormula (A.toArithTemplates.addPad (x p.1) (y p.1))
            (Interface.const (Bz p.1) 0 : Interface W (Bz p.1))] []
        ([(resize (x p.1) (max (B p.1) (B' p.1))).nnSeq,
            (resize (y p.1) (max (B p.1) (B' p.1))).nnSeq] ++
          (A.toArithTemplates.addOf (resize (x p.1) (max (B p.1) (B' p.1)))
            (resize (y p.1) (max (B p.1) (B' p.1))) ≐
              Interface.const (max (B p.1) (B' p.1) + 1) 0))
        (addEqZeroHyp.gen (A.toArithTemplates.addPad (x p.1) (y p.1)) (Bz p.1)
          [Formula.neg (x p.1).sign, Formula.neg (y p.1).sign,
            eqFormula (A.toArithTemplates.addPad (x p.1) (y p.1))
              (Interface.const (Bz p.1) 0 : Interface W (Bz p.1))])
        [(resize (x p.1) (max (B p.1) (B' p.1))).canSeq,
          (resize (y p.1) (max (B p.1) (B' p.1))).canSeq]
        (lookupGen (resize (x p.1) (max (B p.1) (B' p.1)) ≐
            Interface.const (max (B p.1) (B' p.1)) 0)
          (eraseAssign.gen 2 (max (B p.1) (B' p.1))
            (pairN (resize (x p.1) (max (B p.1) (B' p.1)))
              (resize (y p.1) (max (B p.1) (B' p.1))))
            (resize (x p.1) (max (B p.1) (B' p.1))).sign (A.addEqZeroGen (max (B p.1) (B' p.1))))
          p.2)) := by
    have hf : PolyTime fun p : α × Sequent W => p.1 := PolyTime.fst PolyTime.id'
    have h1 := hPs.comp hf
    have h2 := hlaw.comp hf
    have h3 := hDs.comp hf
    have h4 := hΓ.comp hf
    have h5 := hcx.comp hf
    have h6 := hcy.comp hf
    have h7 : PolyTime fun p : α × Sequent W => [(resize (x p.1) (max (B p.1) (B' p.1))).canSeq,
        (resize (y p.1) (max (B p.1) (B' p.1))).canSeq] :=
      (show PolyTime fun ξ => [(resize (x ξ) (max (B ξ) (B' ξ))).canSeq,
        (resize (y ξ) (max (B ξ) (B' ξ))).canSeq] by fun_prop).comp
        (PolyTime.fst PolyTime.id')
    have h8 : PolyTime fun q : (α × Sequent W) × Sequent W =>
        addEqZeroHyp.gen (A.toArithTemplates.addPad (x q.1.1) (y q.1.1)) (Bz q.1.1)
          [Formula.neg (x q.1.1).sign, Formula.neg (y q.1.1).sign,
            eqFormula (A.toArithTemplates.addPad (x q.1.1) (y q.1.1))
              (Interface.const (Bz q.1.1) 0 : Interface W (Bz q.1.1))] q.2 :=
      hρ.comp (PolyTime.prodMk (PolyTime.fst (PolyTime.fst PolyTime.id'))
        (PolyTime.snd PolyTime.id'))
    have h9 := lookupGen_polyTime h1 h2 (PolyTime.snd PolyTime.id')
    have h10 := addCtxGenN.gen_polyTime (ρs := fun q T =>
        addEqZeroHyp.gen (A.toArithTemplates.addPad (x q.1) (y q.1)) (Bz q.1)
          [Formula.neg (x q.1).sign, Formula.neg (y q.1).sign,
            eqFormula (A.toArithTemplates.addPad (x q.1) (y q.1))
              (Interface.const (Bz q.1) 0 : Interface W (Bz q.1))] T)
      h4 (PolyTime.const []) h3 h8 h7 h9
    exact chainFin.gen_polyTime (PolyTime.const 2) (by fun_prop) h10
  unfold addEqZero.gen
  exact eqFormulaOfEqSeqsCtx.gen_polyTime hB hBz hxs hxm const_zero_sign_polyTime hzm hΓ
    (PolyTime.const []) hσ

@[fun_prop] theorem mulEqZeroHyp.gen_polyTime {Wd : α → ℕ} (hB : PolyTime B) (hWd : PolyTime Wd)
    (hC : PolyTime C) (hBz : PolyTime Bz) (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hus : PolyTime fun ξ => (u ξ).sign)
    (hum : PolyTime fun ξ => (u ξ).mags) (hΓ : PolyTime Γ) (hπ : PolyTime π) (hT : PolyTime T) :
    PolyTime fun ξ => mulEqZeroHyp.gen (x ξ) (Wd ξ) (u ξ) (Bz ξ) (Γ ξ) (π ξ) (T ξ) := by
  have hzm := const_zero_mags_polyTime (W := W) hBz
  have hpm := resize_mags_polyTime hxm hWd
  have he : PolyTime fun ξ => (T ξ).ante.isEmpty :=
    PolyTime.listCases (F := fun _ l => l.isEmpty) (d := fun _ => true)
      (f := fun _ _ _ => false) (l := fun ξ => (T ξ).ante) (fun _ => rfl) (fun _ _ _ => rfl)
      (by fun_prop) (PolyTime.const _) (PolyTime.const _)
  unfold mulEqZeroHyp.gen
  exact PolyTime.cond he (by fun_prop) (by fun_prop)

/-- Certificate of `mulEqZero.gen`, relative to the certificate of the field
`A.mulEqZeroGen` and of the bits of `Mul(x, y)`. -/
@[fun_prop] theorem mulEqZero.gen_polyTime (hA : PolyTime fun B : ℕ => A.mulEqZeroGen B)
    (hB : PolyTime B) (hB' : PolyTime B') (hBz : PolyTime Bz)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hus : PolyTime fun ξ => (A.toArithTemplates.mulPad (x ξ) (y ξ)).sign)
    (hum : PolyTime fun ξ => (A.toArithTemplates.mulPad (x ξ) (y ξ)).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => mulEqZero.gen A (x ξ) (y ξ) (Bz ξ) (πx ξ) (πy ξ) := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  have hW2 : PolyTime fun ξ => 2 * max (B ξ) (B' ξ) := by fun_prop
  obtain ⟨hs', hm'⟩ := pairN_resize_polyTime hB hB' hxs hxm hys hym
  have hpx := resize_mags_polyTime hxm hW
  have hpy := resize_mags_polyTime hym hW
  have hzm := const_zero_mags_polyTime (W := W) hBz
  have hzm' := const_zero_mags_polyTime (W := W) hW
  have hzm'' := const_zero_mags_polyTime (W := W) hW2
  have hcx := PTK.canSeqPad.gen_polyTime hxs hxm hW hπx
  have hcy := PTK.canSeqPad.gen_polyTime hys hym hW hπy
  have hvs : PolyTime fun ξ => (A.toArithTemplates.mulOf (resize (x ξ) (max (B ξ) (B' ξ)))
      (resize (y ξ) (max (B ξ) (B' ξ)))).sign := hus
  have hvm : PolyTime fun ξ => (A.toArithTemplates.mulOf (resize (x ξ) (max (B ξ) (B' ξ)))
      (resize (y ξ) (max (B ξ) (B' ξ)))).mags := hum
  have hlaw := eraseAssign.gen_polyTime (m := fun _ => 2)
    (xs := fun ξ => pairN (resize (x ξ) (max (B ξ) (B' ξ))) (resize (y ξ) (max (B ξ) (B' ξ))))
    (PolyTime.const 2) hW hs' hm' hxs (hA.comp hW)
  have hPs : PolyTime fun ξ => resize (y ξ) (max (B ξ) (B' ξ)) ≐
      Interface.const (max (B ξ) (B' ξ)) 0 := by fun_prop
  have hDs : PolyTime fun ξ => [(resize (x ξ) (max (B ξ) (B' ξ))).nzSeq] ++
      (A.toArithTemplates.mulOf (resize (x ξ) (max (B ξ) (B' ξ)))
        (resize (y ξ) (max (B ξ) (B' ξ))) ≐ Interface.const (2 * max (B ξ) (B' ξ)) 0) := by
    fun_prop
  have hΓ : PolyTime fun ξ => [eqFormula (A.toArithTemplates.mulPad (x ξ) (y ξ))
        (Interface.const (Bz ξ) 0 : Interface W (Bz ξ))] := by fun_prop
  have hΔ : PolyTime fun ξ => [eqFormula (x ξ)
        (Interface.const (Bz ξ) 0 : Interface W (Bz ξ))] := by fun_prop
  have hf : PolyTime fun p : α × Sequent W => p.1 := PolyTime.fst PolyTime.id'
  have hρ : PolyTime fun q : (α × Sequent W) × Sequent W =>
      mulEqZeroHyp.gen (x q.1.1) (max (B q.1.1) (B' q.1.1))
        (A.toArithTemplates.mulPad (x q.1.1) (y q.1.1)) (Bz q.1.1)
        [eqFormula (A.toArithTemplates.mulPad (x q.1.1) (y q.1.1))
          (Interface.const (Bz q.1.1) 0 : Interface W (Bz q.1.1))] (πx q.1.1) q.2 := by
    have hg : PolyTime fun q : (α × Sequent W) × Sequent W => q.1.1 :=
      PolyTime.fst (PolyTime.fst PolyTime.id')
    exact mulEqZeroHyp.gen_polyTime (hB.comp hg) (hW.comp hg) (hW2.comp hg) (hBz.comp hg)
      (hxs.comp hg) (hxm.comp hg) (hus.comp hg) (hum.comp hg) (hΓ.comp hg) (hπx.comp hg)
      (PolyTime.snd PolyTime.id')
  have hσ : PolyTime fun p : α × Sequent W => chainFin.gen 2
      (pairN (PTK.canSeqPad.gen (x p.1) (max (B p.1) (B' p.1)) (πx p.1))
        (PTK.canSeqPad.gen (y p.1) (max (B p.1) (B' p.1)) (πy p.1)))
      (addCtxGenN [eqFormula (A.toArithTemplates.mulPad (x p.1) (y p.1))
            (Interface.const (Bz p.1) 0 : Interface W (Bz p.1))]
          [eqFormula (x p.1) (Interface.const (Bz p.1) 0 : Interface W (Bz p.1))]
        ([(resize (x p.1) (max (B p.1) (B' p.1))).nzSeq] ++
          (A.toArithTemplates.mulOf (resize (x p.1) (max (B p.1) (B' p.1)))
            (resize (y p.1) (max (B p.1) (B' p.1))) ≐
              Interface.const (2 * max (B p.1) (B' p.1)) 0))
        (mulEqZeroHyp.gen (x p.1) (max (B p.1) (B' p.1))
          (A.toArithTemplates.mulPad (x p.1) (y p.1)) (Bz p.1)
          [eqFormula (A.toArithTemplates.mulPad (x p.1) (y p.1))
            (Interface.const (Bz p.1) 0 : Interface W (Bz p.1))] (πx p.1))
        [(resize (x p.1) (max (B p.1) (B' p.1))).canSeq,
          (resize (y p.1) (max (B p.1) (B' p.1))).canSeq]
        (lookupGen (resize (y p.1) (max (B p.1) (B' p.1)) ≐
            Interface.const (max (B p.1) (B' p.1)) 0)
          (eraseAssign.gen 2 (max (B p.1) (B' p.1))
            (pairN (resize (x p.1) (max (B p.1) (B' p.1)))
              (resize (y p.1) (max (B p.1) (B' p.1))))
            (resize (x p.1) (max (B p.1) (B' p.1))).sign (A.mulEqZeroGen (max (B p.1) (B' p.1))))
          p.2)) := by
    have h1 := hPs.comp hf
    have h2 := hlaw.comp hf
    have h3 := hDs.comp hf
    have h4 := hΓ.comp hf
    have h4' := hΔ.comp hf
    have h5 := hcx.comp hf
    have h6 := hcy.comp hf
    have h7 : PolyTime fun p : α × Sequent W => [(resize (x p.1) (max (B p.1) (B' p.1))).canSeq,
        (resize (y p.1) (max (B p.1) (B' p.1))).canSeq] :=
      (show PolyTime fun ξ => [(resize (x ξ) (max (B ξ) (B' ξ))).canSeq,
        (resize (y ξ) (max (B ξ) (B' ξ))).canSeq] by fun_prop).comp hf
    have h9 := lookupGen_polyTime h1 h2 (PolyTime.snd PolyTime.id')
    have h10 := addCtxGenN.gen_polyTime
      (Γ₀ := fun p : α × Sequent W => [eqFormula (A.toArithTemplates.mulPad (x p.1) (y p.1))
            (Interface.const (Bz p.1) 0 : Interface W (Bz p.1))])
      (Δ₀ := fun p : α × Sequent W =>
        [eqFormula (x p.1) (Interface.const (Bz p.1) 0 : Interface W (Bz p.1))])
      (Ds := fun p : α × Sequent W => [(resize (x p.1) (max (B p.1) (B' p.1))).nzSeq] ++
          (A.toArithTemplates.mulOf (resize (x p.1) (max (B p.1) (B' p.1)))
            (resize (y p.1) (max (B p.1) (B' p.1))) ≐
              Interface.const (2 * max (B p.1) (B' p.1)) 0))
      (ρs := fun q T =>
        mulEqZeroHyp.gen (x q.1) (max (B q.1) (B' q.1))
          (A.toArithTemplates.mulPad (x q.1) (y q.1)) (Bz q.1)
          [eqFormula (A.toArithTemplates.mulPad (x q.1) (y q.1))
            (Interface.const (Bz q.1) 0 : Interface W (Bz q.1))] (πx q.1) T)
      h4 h4' h3 hρ h7 h9
    exact chainFin.gen_polyTime (PolyTime.const 2) (by fun_prop) h10
  have hΔ' : PolyTime fun ξ => [eqFormula (x ξ) (Interface.const (Bz ξ) 0 : Interface W (Bz ξ)),
      eqFormula (y ξ) (Interface.const (Bz ξ) 0 : Interface W (Bz ξ))] := by fun_prop
  unfold mulEqZero.gen
  refine weakenLe.gen_polyTime hΓ hΔ' ?_
  exact eqFormulaOfEqSeqsCtx.gen_polyTime hB' hBz hys hym const_zero_sign_polyTime hzm hΓ hΔ hσ

end Laws

end Cert.Order

namespace Cert.Order

/-! ### The four axioms at first-order expressions, for the constructed package -/

open CertFO

/-- The templates of `arithPackageGen` are `Tpl`. -/
theorem arithPackageGen_tpl : arithPackageGen.toArithTemplates = Tpl :=
  arithPackageGen_templates.trans tpl_eq.symm

variable [PolyTimeCertFOModel] [PolyTimeModPrims] [PolyTimeCRTData] {α W : Type} [HasCode α]
  [HasCode W] [Inhabited W] [DecidableEq W] {a b : α → FExpr W}

omit [PolyTimeModPrims] [DecidableEq W] in
/-- The encodings at depth `c` for the templates of `arithPackageGen` are polynomial-time. -/
theorem encNT_arithPackageGen_polyTime (c : ℕ) :
    EncPolyTime (encNT arithPackageGen.toArithTemplates c : FExpr W → Σ B : ℕ, Interface W B) := by
  rw [arithPackageGen_templates, ← tpl_eq]
  exact encNT_tpl_polyTime c

/-- Certificate of the generator of `⟹ 0 ≤ a · a` (`orderSq.gen`) at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:order-sq-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and
    the data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow0\le a\cdot a$ at depth $c$ for the constructed package with law generators is
    a polynomial-time function of the first-order expression $a$. -/)]
theorem orderSq.gen_polyTime (c : ℕ) (ha : PolyTime a) :
    PolyTime fun ξ => orderSq.gen arithPackageGen c (a ξ) := by
  have hE := encNT_arithPackageGen_polyTime (W := W) c
  have hu : PolyTime fun ξ => (arithPackageGen.toArithTemplates.mulPad
      (encNT arithPackageGen.toArithTemplates c (a ξ)).2
      (encNT arithPackageGen.toArithTemplates c (a ξ)).2).sign :=
    (EncPolyTime.mul hE ha ha).1.congr fun _ => by rw [arithPackageGen_tpl]
  exact sqNonneg.gen_polyTime (arithPackageGen_sqNonnegGen_polyTime PolyTime.id') (hE.fst' ha)
    (hE.sign' ha) (hE.mags' ha) hu (Can.canGen_polyTime' Can.fieldsPolyTime_arithPackageGen
      (fun k => encNT_arithPackageGen_polyTime k) c ha)

/-- Certificate of the generator of `0 ≤ a, 0 ≤ b ⟹ 0 ≤ a + b` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:order-add-nonneg-gen-poly-time"
  (statement := /-- Under the same hypotheses, the generator of the axiom
    $0\le a,0\le b\Rightarrow0\le a+b$ at depth $c$ is a polynomial-time function of
    $a,b$. -/)]
theorem orderAddNonneg.gen_polyTime (c : ℕ) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => orderAddNonneg.gen arithPackageGen c (a ξ) (b ξ) := by
  have hE := encNT_arithPackageGen_polyTime (W := W) c
  have hG := fun {e : α → FExpr W} (he : PolyTime e) => Can.canGen_polyTime'
    Can.fieldsPolyTime_arithPackageGen (fun k => encNT_arithPackageGen_polyTime k) c he
  have hu : PolyTime fun ξ => (arithPackageGen.toArithTemplates.addPad
      (encNT arithPackageGen.toArithTemplates c (a ξ)).2
      (encNT arithPackageGen.toArithTemplates c (b ξ)).2).sign :=
    (EncPolyTime.add hE ha hb).1.congr fun _ => by rw [arithPackageGen_tpl]
  exact addNonneg.gen_polyTime (arithPackageGen_addNonnegGen_polyTime PolyTime.id')
    (hE.fst' ha) (hE.fst' hb) (hE.sign' ha) (hE.mags' ha) (hE.sign' hb) (hE.mags' hb) hu
    (hG ha) (hG hb)

/-- Certificate of the generator of `0 ≤ a, 0 ≤ b, a + b = 0 ⟹ a = 0` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:order-add-eq-zero-gen-poly-time"
  (statement := /-- Under the same hypotheses, the generator of the axiom
    $0\le a,0\le b,a+b=\underline0\Rightarrow a=\underline0$ at depth $c$ is a
    polynomial-time function of $a,b$. -/)]
theorem orderAddEqZero.gen_polyTime (c : ℕ) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => orderAddEqZero.gen arithPackageGen c (a ξ) (b ξ) := by
  have hE := encNT_arithPackageGen_polyTime (W := W) c
  have hG := fun {e : α → FExpr W} (he : PolyTime e) => Can.canGen_polyTime'
    Can.fieldsPolyTime_arithPackageGen (fun k => encNT_arithPackageGen_polyTime k) c he
  have hus : PolyTime fun ξ => (arithPackageGen.toArithTemplates.addPad
      (encNT arithPackageGen.toArithTemplates c (a ξ)).2
      (encNT arithPackageGen.toArithTemplates c (b ξ)).2).sign :=
    (EncPolyTime.add hE ha hb).1.congr fun _ => by rw [arithPackageGen_tpl]
  have hum : PolyTime fun ξ => (arithPackageGen.toArithTemplates.addPad
      (encNT arithPackageGen.toArithTemplates c (a ξ)).2
      (encNT arithPackageGen.toArithTemplates c (b ξ)).2).mags :=
    (EncPolyTime.add hE ha hb).2.congr fun _ => by rw [arithPackageGen_tpl]
  exact addEqZero.gen_polyTime (arithPackageGen_addEqZeroGen_polyTime PolyTime.id')
    (hE.fst' ha) (hE.fst' hb) (PolyTime.const _) (hE.sign' ha) (hE.mags' ha) (hE.sign' hb)
    (hE.mags' hb) hus hum (hG ha) (hG hb)

/-- Certificate of the generator of `a · b = 0 ⟹ a = 0, b = 0` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:order-mul-eq-zero-gen-poly-time"
  (statement := /-- Under the same hypotheses, the generator of the axiom
    $a\cdot b=\underline0\Rightarrow a=\underline0,b=\underline0$ at depth $c$ is a
    polynomial-time function of $a,b$. -/)]
theorem orderMulEqZero.gen_polyTime (c : ℕ) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => orderMulEqZero.gen arithPackageGen c (a ξ) (b ξ) := by
  have hE := encNT_arithPackageGen_polyTime (W := W) c
  have hG := fun {e : α → FExpr W} (he : PolyTime e) => Can.canGen_polyTime'
    Can.fieldsPolyTime_arithPackageGen (fun k => encNT_arithPackageGen_polyTime k) c he
  have hus : PolyTime fun ξ => (arithPackageGen.toArithTemplates.mulPad
      (encNT arithPackageGen.toArithTemplates c (a ξ)).2
      (encNT arithPackageGen.toArithTemplates c (b ξ)).2).sign :=
    (EncPolyTime.mul hE ha hb).1.congr fun _ => by rw [arithPackageGen_tpl]
  have hum : PolyTime fun ξ => (arithPackageGen.toArithTemplates.mulPad
      (encNT arithPackageGen.toArithTemplates c (a ξ)).2
      (encNT arithPackageGen.toArithTemplates c (b ξ)).2).mags :=
    (EncPolyTime.mul hE ha hb).2.congr fun _ => by rw [arithPackageGen_tpl]
  exact mulEqZero.gen_polyTime (arithPackageGen_mulEqZeroGen_polyTime PolyTime.id')
    (hE.fst' ha) (hE.fst' hb) (PolyTime.const _) (hE.sign' ha) (hE.mags' ha) (hE.sign' hb)
    (hE.mags' hb) hus hum (hG ha) (hG hb)


end Cert.Order

end TC0SubExp
