import TC0SubExp.Uniform.Compile.CongrB
import TC0SubExp.Uniform.Compile.CongrCertA

/-!
# Certificates of the generators of the congruence, part B (stage U4, part Q3, `Congr`)

Every generator of `TC0SubExp/Uniform/Compile/CongrB.lean`, in the form of `CongrCertA.lean`.
The generators of the padding bridges read the erased padding-law generators of the package:
their certificates are hypotheses (`hpad`, one per call), discharged for the constructed
package by `arithPackageGen_*PaddingGen_polyTime` (`LawsNCert.lean`).
-/

namespace TC0SubExp

open Formula ArithImpl

namespace Cert

namespace Congr

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-- A pair on numbers of polynomial-time values. -/
@[fun_prop, blueprint "uni:congr-pair-n-poly-time"
  (statement := /-- The value at $n$ of the pair family $(a,b)$ is polynomial-time in $a$, $b$
    and $n$. -/)]
theorem pairN_polyTime {β : Type} [HasCode β] {a b : α → β} {n : α → ℕ} (ha : PolyTime a)
    (hb : PolyTime b) (hn : PolyTime n) : PolyTime fun ξ => pairN (a ξ) (b ξ) (n ξ) := by
  have hc : PolyTime fun ξ => decide (n ξ = 0) := by
    have : PolyTime fun ξ => decide (n ξ < 1) := by fun_prop
    exact this.congr fun ξ => by simp
  exact (PolyTime.ite hc ha hb).congr fun ξ => by unfold pairN; split_ifs <;> rfl

variable [DecidableEq W]

section Eq

variable {B B' : α → ℕ} {X : (ξ : α) → Interface W (B ξ)} {Y : (ξ : α) → Interface W (B' ξ)}
  {πs : α → List (PTK.Derivation W)}

@[fun_prop] theorem eqOfEqSeqsNil.gen_polyTime (hB : PolyTime B) (hB' : PolyTime B')
    (hXs : PolyTime fun ξ => (X ξ).sign) (hXm : PolyTime fun ξ => (X ξ).mags)
    (hYs : PolyTime fun ξ => (Y ξ).sign) (hYm : PolyTime fun ξ => (Y ξ).mags)
    (hπs : PolyTime πs) : PolyTime fun ξ => eqOfEqSeqsNil.gen (X ξ) (Y ξ) (πs ξ) := by
  unfold eqOfEqSeqsNil.gen
  fun_prop

@[fun_prop] theorem padLawEq.gen_polyTime {m U Wd w w' : α → ℕ}
    {yUN : (ξ : α) → Interface ℕ (w ξ)} {yWN : (ξ : α) → Interface ℕ (w' ξ)}
    {XNU : (ξ : α) → ℕ → Interface W (U ξ)} {XNW : (ξ : α) → ℕ → Interface W (Wd ξ)}
    (hm : PolyTime m) (hU : PolyTime U) (hWd : PolyTime Wd) (hw : PolyTime w)
    (hw' : PolyTime w') (hyUs : PolyTime fun ξ => (yUN ξ).sign)
    (hyUm : PolyTime fun ξ => (yUN ξ).mags) (hyWs : PolyTime fun ξ => (yWN ξ).sign)
    (hyWm : PolyTime fun ξ => (yWN ξ).mags)
    (hXUs : PolyTime fun p : α × ℕ => (XNU p.1 p.2).sign)
    (hXUm : PolyTime fun p : α × ℕ => (XNU p.1 p.2).mags)
    (hXWs : PolyTime fun p : α × ℕ => (XNW p.1 p.2).sign)
    (hXWm : PolyTime fun p : α × ℕ => (XNW p.1 p.2).mags) (hπs : PolyTime πs) :
    PolyTime fun ξ => padLawEq.gen (m ξ) (U ξ) (Wd ξ) (yUN ξ) (yWN ξ) (XNU ξ) (XNW ξ) (πs ξ) := by
  have hθ := decodeN_pair_polyTime hm hU hXUs hXUm
  have hθ' := decodeN_pair_polyTime hm hWd hXWs hXWm
  unfold padLawEq.gen
  exact eqOfEqSeqsNil.gen_polyTime hw hw' (subst_sign_polyTime hyUs hθ)
    (subst_mags_polyTime hyUm hθ) (subst_sign_polyTime hyWs hθ') (subst_mags_polyTime hyWm hθ')
    hπs

end Eq

/-! ### The padding bridges -/

section Pad

variable (A : ArithPackageGen) {Wd U : α → ℕ} {hWU : ∀ ξ, Wd ξ ≤ U ξ}

omit [DecidableEq W] in
/-- The resized operand, as a function of the input and a number. -/
theorem resize_pair_sign {Bf : α → ℕ} {XN : (ξ : α) → ℕ → Interface W (Bf ξ)}
    (hs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign) :
    PolyTime fun p : α × ℕ => (resize (XN p.1 p.2) (U p.1)).sign :=
  resize_sign_polyTime hs

omit [DecidableEq W] in
theorem resize_pair_mags {Bf : α → ℕ} {XN : (ξ : α) → ℕ → Interface W (Bf ξ)} (hU : PolyTime U)
    (hm : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags) :
    PolyTime fun p : α × ℕ => (resize (XN p.1 p.2) (U p.1)).mags :=
  resize_mags_polyTime hm (hU.comp (PolyTime.fst PolyTime.id'))

variable {x y : (ξ : α) → Interface W (Wd ξ)} {πx πy : α → PTK.Derivation W}

@[fun_prop] theorem addOfPad.gen_polyTime (hA : TemplatesPolyTime A.toArithPackage)
    (hpad : PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (hWU ξ)) (hWd : PolyTime Wd)
    (hU : PolyTime U) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => addOfPad.gen A (hWU ξ) (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have rs : ∀ {z : (ξ : α) → Interface W (Wd ξ)}, PolyTime (fun ξ => (z ξ).sign) →
      PolyTime fun p : α × ℕ => (resize (z p.1) (U p.1)).sign := fun h =>
    resize_sign_polyTime (h.comp f)
  have rm : ∀ {z : (ξ : α) → Interface W (Wd ξ)}, PolyTime (fun ξ => (z ξ).mags) →
      PolyTime fun p : α × ℕ => (resize (z p.1) (U p.1)).mags := fun h =>
    resize_mags_polyTime (h.comp f) (hU.comp f)
  unfold addOfPad.gen
  exact padLawEq.gen_polyTime (PolyTime.const 2) hU hWd (by fun_prop) (by fun_prop)
    (hA.1.comp hU) (hA.2.1.comp hU) (hA.1.comp hWd) (hA.2.1.comp hWd)
    (pairN_sign_polyTime (rs hxs) (rs hys) n) (pairN_mags_polyTime (rm hxm) (rm hym) n)
    (pairN_sign_polyTime (hxs.comp f) (hys.comp f) n)
    (pairN_mags_polyTime (hxm.comp f) (hym.comp f) n)
    (eraseChain.gen_polyTime (PolyTime.const 2) hWd
      (pairN_sign_polyTime (hxs.comp f) (hys.comp f) n)
      (pairN_mags_polyTime (hxm.comp f) (hym.comp f) n) (PolyTime.const _)
      (pairN_polyTime (hπx.comp f) (hπy.comp f) n) hpad)

@[fun_prop] theorem mulOfPad.gen_polyTime (hA : TemplatesPolyTime A.toArithPackage)
    (hpad : PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (hWU ξ)) (hWd : PolyTime Wd)
    (hU : PolyTime U) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => mulOfPad.gen A (hWU ξ) (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have rs : ∀ {z : (ξ : α) → Interface W (Wd ξ)}, PolyTime (fun ξ => (z ξ).sign) →
      PolyTime fun p : α × ℕ => (resize (z p.1) (U p.1)).sign := fun h =>
    resize_sign_polyTime (h.comp f)
  have rm : ∀ {z : (ξ : α) → Interface W (Wd ξ)}, PolyTime (fun ξ => (z ξ).mags) →
      PolyTime fun p : α × ℕ => (resize (z p.1) (U p.1)).mags := fun h =>
    resize_mags_polyTime (h.comp f) (hU.comp f)
  unfold mulOfPad.gen
  exact padLawEq.gen_polyTime (PolyTime.const 2) hU hWd (by fun_prop) (by fun_prop)
    (hA.2.2.1.comp hU) (hA.2.2.2.1.comp hU) (hA.2.2.1.comp hWd) (hA.2.2.2.1.comp hWd)
    (pairN_sign_polyTime (rs hxs) (rs hys) n) (pairN_mags_polyTime (rm hxm) (rm hym) n)
    (pairN_sign_polyTime (hxs.comp f) (hys.comp f) n)
    (pairN_mags_polyTime (hxm.comp f) (hym.comp f) n)
    (eraseChain.gen_polyTime (PolyTime.const 2) hWd
      (pairN_sign_polyTime (hxs.comp f) (hys.comp f) n)
      (pairN_mags_polyTime (hxm.comp f) (hym.comp f) n) (PolyTime.const _)
      (pairN_polyTime (hπx.comp f) (hπy.comp f) n) hpad)

variable {m : α → ℕ} {XN : (ξ : α) → ℕ → Interface W (Wd ξ)} {σ : α → ℕ → PTK.Derivation W}

@[fun_prop] theorem sumOfPad.gen_polyTime (hA : TemplatesPolyTime A.toArithPackage)
    (hpad : PolyTime fun ξ => A.sumPaddingGen (m ξ) (Wd ξ) (U ξ) (hWU ξ)) (hm : PolyTime m)
    (hWd : PolyTime Wd) (hU : PolyTime U)
    (hXs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hXm : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => sumOfPad.gen A (m ξ) (hWU ξ) (XN ξ) (σ ξ) := by
  have hp : PolyTime fun ξ => (m ξ, U ξ) := PolyTime.prodMk hm hU
  have hp' : PolyTime fun ξ => (m ξ, Wd ξ) := PolyTime.prodMk hm hWd
  unfold sumOfPad.gen
  exact padLawEq.gen_polyTime hm hU hWd (by fun_prop) (by fun_prop)
    (hA.2.2.2.2.1.comp hp) (hA.2.2.2.2.2.1.comp hp) (hA.2.2.2.2.1.comp hp')
    (hA.2.2.2.2.2.1.comp hp') (resize_pair_sign hXs) (resize_pair_mags hU hXm) hXs hXm
    (eraseChain.gen_polyTime hm hWd hXs hXm (PolyTime.const _) hσ hpad)

@[fun_prop] theorem prodOfPad.gen_polyTime (hA : TemplatesPolyTime A.toArithPackage)
    (hpad : PolyTime fun ξ => A.prodPaddingGen (m ξ) (Wd ξ) (U ξ) (hWU ξ)) (hm : PolyTime m)
    (hWd : PolyTime Wd) (hU : PolyTime U)
    (hXs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hXm : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => prodOfPad.gen A (m ξ) (hWU ξ) (XN ξ) (σ ξ) := by
  have hp : PolyTime fun ξ => (m ξ, U ξ) := PolyTime.prodMk hm hU
  have hp' : PolyTime fun ξ => (m ξ, Wd ξ) := PolyTime.prodMk hm hWd
  unfold prodOfPad.gen
  exact padLawEq.gen_polyTime hm hU hWd (by fun_prop) (by fun_prop)
    (hA.2.2.2.2.2.2.1.comp hp) (hA.2.2.2.2.2.2.2.comp hp) (hA.2.2.2.2.2.2.1.comp hp')
    (hA.2.2.2.2.2.2.2.comp hp') (resize_pair_sign hXs) (resize_pair_mags hU hXm) hXs hXm
    (eraseChain.gen_polyTime hm hWd hXs hXm (PolyTime.const _) hσ hpad)

end Pad

section Resize

variable (A : ArithPackageGen) {Wd U B₁ B₂ : α → ℕ} {hWU : ∀ ξ, Wd ξ ≤ U ξ}
  {x : (ξ : α) → Interface W (B₁ ξ)} {y : (ξ : α) → Interface W (B₂ ξ)}
  {πx πy : α → PTK.Derivation W}

@[fun_prop] theorem addOfResize.gen_polyTime (hA : TemplatesPolyTime A.toArithPackage)
    (hpad : PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (hWU ξ)) (hWd : PolyTime Wd)
    (hU : PolyTime U) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => addOfResize.gen A (hWU ξ) (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  unfold addOfResize.gen
  exact addOfPad.gen_polyTime A hA hpad hWd hU (resize_sign_polyTime hxs)
    (resize_mags_polyTime hxm hWd) (resize_sign_polyTime hys) (resize_mags_polyTime hym hWd)
    (PTK.canSeqPad.gen_polyTime hxs hxm hWd hπx) (PTK.canSeqPad.gen_polyTime hys hym hWd hπy)

@[fun_prop] theorem mulOfResize.gen_polyTime (hA : TemplatesPolyTime A.toArithPackage)
    (hpad : PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (hWU ξ)) (hWd : PolyTime Wd)
    (hU : PolyTime U) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => mulOfResize.gen A (hWU ξ) (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  unfold mulOfResize.gen
  exact mulOfPad.gen_polyTime A hA hpad hWd hU (resize_sign_polyTime hxs)
    (resize_mags_polyTime hxm hWd) (resize_sign_polyTime hys) (resize_mags_polyTime hym hWd)
    (PTK.canSeqPad.gen_polyTime hxs hxm hWd hπx) (PTK.canSeqPad.gen_polyTime hys hym hWd hπy)

variable {m : α → ℕ} {Bs : (ξ : α) → Fin (m ξ) → ℕ}
  {xf : (ξ : α) → (i : Fin (m ξ)) → Interface W (Bs ξ i)} {σ : α → ℕ → PTK.Derivation W}

omit [DecidableEq W] in
/-- The padded realizers of the canonicality of a family, as a function of the input and a
number. -/
theorem canSeqPad_fam_polyTime (hWd : PolyTime Wd)
    (hxs : PolyTime fun ξ => List.ofFn fun i => (xf ξ i).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun i => (xf ξ i).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun p : α × ℕ =>
      PTK.canSeqPad.gen (famN (xf p.1) p.2).2 (Wd p.1) (famApp (σ p.1) p.2) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  exact PTK.canSeqPad.gen_polyTime (famN_sign_polyTime hxs f n) (famN_mags_polyTime hxm f n)
    (hWd.comp f) (famApp_polyTime hσ f n)

@[fun_prop] theorem sumOfResize.gen_polyTime (hA : TemplatesPolyTime A.toArithPackage)
    (hpad : PolyTime fun ξ => A.sumPaddingGen (m ξ) (Wd ξ) (U ξ) (hWU ξ)) (hm : PolyTime m)
    (hWd : PolyTime Wd) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => List.ofFn fun i => (xf ξ i).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun i => (xf ξ i).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => sumOfResize.gen A (m ξ) (hWU ξ) (xf ξ) (σ ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  unfold sumOfResize.gen
  exact sumOfPad.gen_polyTime A hA hpad hm hWd hU (famR_sign_polyTime hxs f n)
    (famR_mags_polyTime hxm f (hWd.comp f) n) (canSeqPad_fam_polyTime hWd hxs hxm hσ)

@[fun_prop] theorem prodOfResize.gen_polyTime (hA : TemplatesPolyTime A.toArithPackage)
    (hpad : PolyTime fun ξ => A.prodPaddingGen (m ξ) (Wd ξ) (U ξ) (hWU ξ)) (hm : PolyTime m)
    (hWd : PolyTime Wd) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => List.ofFn fun i => (xf ξ i).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun i => (xf ξ i).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => prodOfResize.gen A (m ξ) (hWU ξ) (xf ξ) (σ ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  unfold prodOfResize.gen
  exact prodOfPad.gen_polyTime A hA hpad hm hWd hU (famR_sign_polyTime hxs f n)
    (famR_mags_polyTime hxm f (hWd.comp f) n) (canSeqPad_fam_polyTime hWd hxs hxm hσ)

end Resize

/-! ### The bridge -/

@[fun_prop] theorem bridge.gen_polyTime {B₁ B₂ B₃ B₄ : α → ℕ}
    {Z : (ξ : α) → Interface W (B₁ ξ)} {X : (ξ : α) → Interface W (B₂ ξ)}
    {X' : (ξ : α) → Interface W (B₃ ξ)} {Z' : (ξ : α) → Interface W (B₄ ξ)}
    {Γ : α → List (Formula W)} {π₁ π₂ π₃ : α → PTK.Derivation W}
    (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂) (hB₃ : PolyTime B₃) (hB₄ : PolyTime B₄)
    (hZs : PolyTime fun ξ => (Z ξ).sign) (hZm : PolyTime fun ξ => (Z ξ).mags)
    (hXs : PolyTime fun ξ => (X ξ).sign) (hXm : PolyTime fun ξ => (X ξ).mags)
    (hXs' : PolyTime fun ξ => (X' ξ).sign) (hXm' : PolyTime fun ξ => (X' ξ).mags)
    (hZs' : PolyTime fun ξ => (Z' ξ).sign) (hZm' : PolyTime fun ξ => (Z' ξ).mags)
    (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) (hπ₃ : PolyTime π₃) :
    PolyTime fun ξ => bridge.gen (Z ξ) (X ξ) (X' ξ) (Z' ξ) (Γ ξ) (π₁ ξ) (π₂ ξ) (π₃ ξ) := by
  unfold bridge.gen
  fun_prop

end Congr

end Cert

end TC0SubExp
