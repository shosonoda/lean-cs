import TC0SubExp.Uniform.Compile.CongrD
import TC0SubExp.Uniform.Compile.CongrCertB

/-!
# Certificates of the generators of the congruence, parts C and D (stage U4, part Q3, `Congr`)

The generators of `CongrC.lean` and the generators of the compiled congruence axioms of
`CongrD.lean`, in the form of `CongrCertA.lean`, relative to: the certificates of the erased
templates (`TemplatesPolyTime`), of the erased padding-law generators (`hpad*`, one hypothesis
per law, for all polynomial-time widths), of the canonicality generators (`FieldsPolyTime`) and of
the encodings (`EncPolyTime (encNT A.T k)`), as `CanCert.lean` does.
-/

namespace TC0SubExp

open Formula ArithImpl CertFO

namespace Cert

namespace Congr

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-! ### The operations of a package at interface operands -/

section Ops

variable {A : ArithPackage} (hA : TemplatesPolyTime A) {U : α → ℕ}
  {a b : (ξ : α) → Interface W (U ξ)}
include hA

theorem addOf_sign_polyTime (hU : PolyTime U) (has : PolyTime fun ξ => (a ξ).sign)
    (ham : PolyTime fun ξ => (a ξ).mags) (hbs : PolyTime fun ξ => (b ξ).sign)
    (hbm : PolyTime fun ξ => (b ξ).mags) :
    PolyTime fun ξ => (A.toArithTemplates.addOf (a ξ) (b ξ)).sign := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  refine (subst_sign_polyTime (θ := fun ξ => decodeN 2 (U ξ) (pairN (a ξ) (b ξ)) .bot)
    (hA.1.comp hU) (decodeN_pair_polyTime
    (XN := fun ξ => pairN (a ξ) (b ξ)) (PolyTime.const 2) hU
    (pairN_sign_polyTime (has.comp f) (hbs.comp f) n)
    (pairN_mags_polyTime (ham.comp f) (hbm.comp f) n))).congr fun ξ => ?_
  rw [← addE_eq]
  rfl

theorem addOf_mags_polyTime (hU : PolyTime U) (has : PolyTime fun ξ => (a ξ).sign)
    (ham : PolyTime fun ξ => (a ξ).mags) (hbs : PolyTime fun ξ => (b ξ).sign)
    (hbm : PolyTime fun ξ => (b ξ).mags) :
    PolyTime fun ξ => (A.toArithTemplates.addOf (a ξ) (b ξ)).mags := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  refine (subst_mags_polyTime (θ := fun ξ => decodeN 2 (U ξ) (pairN (a ξ) (b ξ)) .bot)
    (hA.2.1.comp hU) (decodeN_pair_polyTime
    (XN := fun ξ => pairN (a ξ) (b ξ)) (PolyTime.const 2) hU
    (pairN_sign_polyTime (has.comp f) (hbs.comp f) n)
    (pairN_mags_polyTime (ham.comp f) (hbm.comp f) n))).congr fun ξ => ?_
  rw [← addE_eq]
  rfl

theorem mulOf_sign_polyTime (hU : PolyTime U) (has : PolyTime fun ξ => (a ξ).sign)
    (ham : PolyTime fun ξ => (a ξ).mags) (hbs : PolyTime fun ξ => (b ξ).sign)
    (hbm : PolyTime fun ξ => (b ξ).mags) :
    PolyTime fun ξ => (A.toArithTemplates.mulOf (a ξ) (b ξ)).sign := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  refine (subst_sign_polyTime (θ := fun ξ => decodeN 2 (U ξ) (pairN (a ξ) (b ξ)) .bot)
    (hA.2.2.1.comp hU) (decodeN_pair_polyTime
    (XN := fun ξ => pairN (a ξ) (b ξ)) (PolyTime.const 2) hU
    (pairN_sign_polyTime (has.comp f) (hbs.comp f) n)
    (pairN_mags_polyTime (ham.comp f) (hbm.comp f) n))).congr fun ξ => ?_
  rw [← mulE_eq]
  rfl

theorem mulOf_mags_polyTime (hU : PolyTime U) (has : PolyTime fun ξ => (a ξ).sign)
    (ham : PolyTime fun ξ => (a ξ).mags) (hbs : PolyTime fun ξ => (b ξ).sign)
    (hbm : PolyTime fun ξ => (b ξ).mags) :
    PolyTime fun ξ => (A.toArithTemplates.mulOf (a ξ) (b ξ)).mags := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  refine (subst_mags_polyTime (θ := fun ξ => decodeN 2 (U ξ) (pairN (a ξ) (b ξ)) .bot)
    (hA.2.2.2.1.comp hU) (decodeN_pair_polyTime
    (XN := fun ξ => pairN (a ξ) (b ξ)) (PolyTime.const 2) hU
    (pairN_sign_polyTime (has.comp f) (hbs.comp f) n)
    (pairN_mags_polyTime (ham.comp f) (hbm.comp f) n))).congr fun ξ => ?_
  rw [← mulE_eq]
  rfl

variable {m : α → ℕ} {Bs : (ξ : α) → Fin (m ξ) → ℕ}
  {x : (ξ : α) → (t : Fin (m ξ)) → Interface W (Bs ξ t)}

theorem sumOf_sign_polyTime (hm : PolyTime m) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun t => (x ξ t).mags) :
    PolyTime fun ξ => (A.toArithTemplates.sumOf fun t => resize (x ξ t) (U ξ)).sign := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  refine (subst_sign_polyTime (θ := fun ξ => decodeN (m ξ) (U ξ) (famR (x ξ) (U ξ)) .bot)
    (hA.2.2.2.2.1.comp (PolyTime.prodMk hm hU)) (decodeN_pair_polyTime
    (XN := fun ξ => famR (x ξ) (U ξ)) hm hU
    (famR_sign_polyTime hxs f n) (famR_mags_polyTime hxm f (hU.comp f) n))).congr fun ξ => ?_
  rw [← sumE_eq A _ (famR (x ξ) (U ξ)) (famR_val _ _)]
  rfl

theorem sumOf_mags_polyTime (hm : PolyTime m) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun t => (x ξ t).mags) :
    PolyTime fun ξ => (A.toArithTemplates.sumOf fun t => resize (x ξ t) (U ξ)).mags := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  refine (subst_mags_polyTime (θ := fun ξ => decodeN (m ξ) (U ξ) (famR (x ξ) (U ξ)) .bot)
    (hA.2.2.2.2.2.1.comp (PolyTime.prodMk hm hU)) (decodeN_pair_polyTime
    (XN := fun ξ => famR (x ξ) (U ξ)) hm hU
    (famR_sign_polyTime hxs f n) (famR_mags_polyTime hxm f (hU.comp f) n))).congr fun ξ => ?_
  rw [← sumE_eq A _ (famR (x ξ) (U ξ)) (famR_val _ _)]
  rfl

theorem prodOf_sign_polyTime (hm : PolyTime m) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun t => (x ξ t).mags) :
    PolyTime fun ξ => (A.toArithTemplates.prodOf fun t => resize (x ξ t) (U ξ)).sign := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  refine (subst_sign_polyTime (θ := fun ξ => decodeN (m ξ) (U ξ) (famR (x ξ) (U ξ)) .bot)
    (hA.2.2.2.2.2.2.1.comp (PolyTime.prodMk hm hU)) (decodeN_pair_polyTime
    (XN := fun ξ => famR (x ξ) (U ξ)) hm hU
    (famR_sign_polyTime hxs f n) (famR_mags_polyTime hxm f (hU.comp f) n))).congr fun ξ => ?_
  rw [← prodE_eq A _ (famR (x ξ) (U ξ)) (famR_val _ _)]
  rfl

theorem prodOf_mags_polyTime (hm : PolyTime m) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => List.ofFn fun t => (x ξ t).sign)
    (hxm : PolyTime fun ξ => List.ofFn fun t => (x ξ t).mags) :
    PolyTime fun ξ => (A.toArithTemplates.prodOf fun t => resize (x ξ t) (U ξ)).mags := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  refine (subst_mags_polyTime (θ := fun ξ => decodeN (m ξ) (U ξ) (famR (x ξ) (U ξ)) .bot)
    (hA.2.2.2.2.2.2.2.comp (PolyTime.prodMk hm hU)) (decodeN_pair_polyTime
    (XN := fun ξ => famR (x ξ) (U ξ)) hm hU
    (famR_sign_polyTime hxs f n) (famR_mags_polyTime hxm f (hU.comp f) n))).congr fun ξ => ?_
  rw [← prodE_eq A _ (famR (x ξ) (U ξ)) (famR_val _ _)]
  rfl

end Ops


section BinAdd

variable [DecidableEq W] (A : ArithPackageGen) (hA : TemplatesPolyTime A.toArithPackage)
  (hpad : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
    PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (h ξ))
  {B₁ B₂ B₁' B₂' : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)} {y : (ξ : α) → Interface W (B₂ ξ)}
  {x' : (ξ : α) → Interface W (B₁' ξ)} {y' : (ξ : α) → Interface W (B₂' ξ)}
  {Γ : α → List (Formula W)} {πx πy πx' πy' ρ₁ ρ₂ : α → PTK.Derivation W}
include hA hpad

@[fun_prop] theorem addPadCongr.gen_polyTime (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂)
    (hB₁' : PolyTime B₁') (hB₂' : PolyTime B₂')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hxs' : PolyTime fun ξ => (x' ξ).sign) (hxm' : PolyTime fun ξ => (x' ξ).mags)
    (hys' : PolyTime fun ξ => (y' ξ).sign) (hym' : PolyTime fun ξ => (y' ξ).mags)
    (hΓ : PolyTime Γ) (hπx : PolyTime πx) (hπy : PolyTime πy) (hπx' : PolyTime πx')
    (hπy' : PolyTime πy') (hρ₁ : PolyTime ρ₁) (hρ₂ : PolyTime ρ₂) :
    PolyTime fun ξ => addPadCongr.gen A (x ξ) (y ξ) (x' ξ) (y' ξ) (Γ ξ) (πx ξ) (πy ξ) (πx' ξ)
      (πy' ξ) (ρ₁ ξ) (ρ₂ ξ) := by
  have hW : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hW' : PolyTime fun ξ => max (B₁' ξ) (B₂' ξ) := by fun_prop
  have hU : PolyTime fun ξ => max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ)) := by fun_prop
  have hZs := addOf_sign_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B₁ ξ) (B₂ ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)
  have hZm := addOf_mags_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B₁ ξ) (B₂ ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)
  have hZs' := addOf_sign_polyTime hA hW'
    (resize_sign_polyTime (U := fun ξ => max (B₁' ξ) (B₂' ξ)) hxs')
    (resize_mags_polyTime hxm' hW') (resize_sign_polyTime hys') (resize_mags_polyTime hym' hW')
  have hZm' := addOf_mags_polyTime hA hW'
    (resize_sign_polyTime (U := fun ξ => max (B₁' ξ) (B₂' ξ)) hxs')
    (resize_mags_polyTime hxm' hW') (resize_sign_polyTime hys') (resize_mags_polyTime hym' hW')
  have hXs := addOf_sign_polyTime hA hU (resize_sign_polyTime (U := fun ξ =>
    max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ))) hxs) (resize_mags_polyTime hxm hU)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
  have hXm := addOf_mags_polyTime hA hU (resize_sign_polyTime (U := fun ξ =>
    max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ))) hxs) (resize_mags_polyTime hxm hU)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
  have hXs' := addOf_sign_polyTime hA hU (resize_sign_polyTime (U := fun ξ =>
    max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ))) hxs') (resize_mags_polyTime hxm' hU)
    (resize_sign_polyTime hys') (resize_mags_polyTime hym' hU)
  have hXm' := addOf_mags_polyTime hA hU (resize_sign_polyTime (U := fun ξ =>
    max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ))) hxs') (resize_mags_polyTime hxm' hU)
    (resize_sign_polyTime hys') (resize_mags_polyTime hym' hU)
  unfold addPadCongr.gen
  exact bridge.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hZs hZm
    hXs hXm hXs' hXm' hZs' hZm' hΓ
    (addOfResize.gen_polyTime A hA (hpad hW hU) hW hU hxs hxm hys hym hπx hπy)
    (addOfCongr.gen_polyTime hA hU hB₁ hB₂ hB₁' hB₂' hxs hxm hys hym hxs' hxm' hys' hym' hΓ hρ₁
      hρ₂)
    (addOfResize.gen_polyTime A hA (hpad hW' hU) hW' hU hxs' hxm' hys' hym' hπx' hπy')

@[fun_prop] theorem addPadResize.gen_polyTime {U : α → ℕ} {h : ∀ ξ, max (B₁ ξ) (B₂ ξ) ≤ U ξ}
    (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => addPadResize.gen A (h ξ) (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have hW : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hZs := addOf_sign_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B₁ ξ) (B₂ ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)
  have hZm := addOf_mags_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B₁ ξ) (B₂ ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)
  have hXs := addOf_sign_polyTime hA hU (resize_sign_polyTime (U := U) hxs)
    (resize_mags_polyTime hxm hU) (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
  have hXm := addOf_mags_polyTime hA hU (resize_sign_polyTime (U := U) hxs)
    (resize_mags_polyTime hxm hU) (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
  unfold addPadResize.gen
  exact symmOf.gen_polyTime (by fun_prop) (by fun_prop) hXs hXm hZs hZm (PolyTime.const _)
    (addOfResize.gen_polyTime A hA (hpad hW hU) hW hU hxs hxm hys hym hπx hπy)

end BinAdd

section BinMul

variable [DecidableEq W] (A : ArithPackageGen) (hA : TemplatesPolyTime A.toArithPackage)
  (hpad : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
    PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (h ξ))
  {B₁ B₂ B₁' B₂' : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)} {y : (ξ : α) → Interface W (B₂ ξ)}
  {x' : (ξ : α) → Interface W (B₁' ξ)} {y' : (ξ : α) → Interface W (B₂' ξ)}
  {Γ : α → List (Formula W)} {πx πy πx' πy' ρ₁ ρ₂ : α → PTK.Derivation W}
include hA hpad

@[fun_prop] theorem mulPadCongr.gen_polyTime (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂)
    (hB₁' : PolyTime B₁') (hB₂' : PolyTime B₂')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hxs' : PolyTime fun ξ => (x' ξ).sign) (hxm' : PolyTime fun ξ => (x' ξ).mags)
    (hys' : PolyTime fun ξ => (y' ξ).sign) (hym' : PolyTime fun ξ => (y' ξ).mags)
    (hΓ : PolyTime Γ) (hπx : PolyTime πx) (hπy : PolyTime πy) (hπx' : PolyTime πx')
    (hπy' : PolyTime πy') (hρ₁ : PolyTime ρ₁) (hρ₂ : PolyTime ρ₂) :
    PolyTime fun ξ => mulPadCongr.gen A (x ξ) (y ξ) (x' ξ) (y' ξ) (Γ ξ) (πx ξ) (πy ξ) (πx' ξ)
      (πy' ξ) (ρ₁ ξ) (ρ₂ ξ) := by
  have hW : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hW' : PolyTime fun ξ => max (B₁' ξ) (B₂' ξ) := by fun_prop
  have hU : PolyTime fun ξ => max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ)) := by fun_prop
  have hZs := mulOf_sign_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B₁ ξ) (B₂ ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)
  have hZm := mulOf_mags_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B₁ ξ) (B₂ ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)
  have hZs' := mulOf_sign_polyTime hA hW'
    (resize_sign_polyTime (U := fun ξ => max (B₁' ξ) (B₂' ξ)) hxs')
    (resize_mags_polyTime hxm' hW') (resize_sign_polyTime hys') (resize_mags_polyTime hym' hW')
  have hZm' := mulOf_mags_polyTime hA hW'
    (resize_sign_polyTime (U := fun ξ => max (B₁' ξ) (B₂' ξ)) hxs')
    (resize_mags_polyTime hxm' hW') (resize_sign_polyTime hys') (resize_mags_polyTime hym' hW')
  have hXs := mulOf_sign_polyTime hA hU (resize_sign_polyTime (U := fun ξ =>
    max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ))) hxs) (resize_mags_polyTime hxm hU)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
  have hXm := mulOf_mags_polyTime hA hU (resize_sign_polyTime (U := fun ξ =>
    max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ))) hxs) (resize_mags_polyTime hxm hU)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
  have hXs' := mulOf_sign_polyTime hA hU (resize_sign_polyTime (U := fun ξ =>
    max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ))) hxs') (resize_mags_polyTime hxm' hU)
    (resize_sign_polyTime hys') (resize_mags_polyTime hym' hU)
  have hXm' := mulOf_mags_polyTime hA hU (resize_sign_polyTime (U := fun ξ =>
    max (max (B₁ ξ) (B₂ ξ)) (max (B₁' ξ) (B₂' ξ))) hxs') (resize_mags_polyTime hxm' hU)
    (resize_sign_polyTime hys') (resize_mags_polyTime hym' hU)
  unfold mulPadCongr.gen
  exact bridge.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hZs hZm
    hXs hXm hXs' hXm' hZs' hZm' hΓ
    (mulOfResize.gen_polyTime A hA (hpad hW hU) hW hU hxs hxm hys hym hπx hπy)
    (mulOfCongr.gen_polyTime hA hU hB₁ hB₂ hB₁' hB₂' hxs hxm hys hym hxs' hxm' hys' hym' hΓ hρ₁
      hρ₂)
    (mulOfResize.gen_polyTime A hA (hpad hW' hU) hW' hU hxs' hxm' hys' hym' hπx' hπy')

@[fun_prop] theorem mulPadResize.gen_polyTime {U : α → ℕ} {h : ∀ ξ, max (B₁ ξ) (B₂ ξ) ≤ U ξ}
    (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂) (hU : PolyTime U)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => mulPadResize.gen A (h ξ) (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have hW : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hZs := mulOf_sign_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B₁ ξ) (B₂ ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)
  have hZm := mulOf_mags_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B₁ ξ) (B₂ ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)
  have hXs := mulOf_sign_polyTime hA hU (resize_sign_polyTime (U := U) hxs)
    (resize_mags_polyTime hxm hU) (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
  have hXm := mulOf_mags_polyTime hA hU (resize_sign_polyTime (U := U) hxs)
    (resize_mags_polyTime hxm hU) (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
  unfold mulPadResize.gen
  exact symmOf.gen_polyTime (by fun_prop) (by fun_prop) hXs hXm hZs hZm (PolyTime.const _)
    (mulOfResize.gen_polyTime A hA (hpad hW hU) hW hU hxs hxm hys hym hπx hπy)

end BinMul


section GenAdd

variable [DecidableEq W] [PolyTimeCRTData] [Inhabited W] (A : ArithPackageGen)
  (hA : TemplatesPolyTime A.toArithPackage)
  (hpad : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
    PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (h ξ))
  (hF : Can.FieldsPolyTime A)
  (hE : ∀ k, EncPolyTime (encNT A.toArithTemplates k : FExpr W → Σ B : ℕ, Interface W B))
include hA hpad hF hE

/-- **Certificate of the generator of the compiled congruence axiom of `+`.** -/
@[fun_prop, blueprint "uni:congr-add-gen-poly-time"
  (statement := /-- The generator of the compiled congruence axiom of $\mathsf{Add}$ is
    polynomial-time in the four first-order operands, relative to the certificates of the
    templates, of the padding laws and of the canonicality laws of the package and of its
    encodings. -/)]
theorem congrAddGen_polyTime (c : ℕ) {a a' b b' : α → FExpr W} (ha : PolyTime a)
    (ha' : PolyTime a') (hb : PolyTime b) (hb' : PolyTime b') :
    PolyTime fun ξ => congrAddGen A c (a ξ) (a' ξ) (b ξ) (b' ξ) := by
  have e1 := fun {z : α → FExpr W} (hz : PolyTime z) => (hE c).fst' hz
  have e2 := fun {z : α → FExpr W} (hz : PolyTime z) => (hE c).sign' hz
  have e3 := fun {z : α → FExpr W} (hz : PolyTime z) => (hE c).mags' hz
  have hΓ : PolyTime fun ξ => ctx2 (encNT A.toArithTemplates c (a ξ)).2
      (encNT A.toArithTemplates c (b ξ)).2 (encNT A.toArithTemplates c (a' ξ)).2
      (encNT A.toArithTemplates c (b' ξ)).2 := by
    unfold ctx2
    exact PolyTime.cons (eqFormula_polyTime (e1 ha) (e1 ha') (e2 ha) (e3 ha) (e2 ha') (e3 ha'))
      (PolyTime.cons (eqFormula_polyTime (e1 hb) (e1 hb') (e2 hb) (e3 hb) (e2 hb') (e3 hb'))
        (PolyTime.const _))
  unfold congrAddGen
  exact addPadCongr.gen_polyTime A hA hpad (e1 ha) (e1 hb) (e1 ha') (e1 hb') (e2 ha) (e3 ha)
    (e2 hb) (e3 hb) (e2 ha') (e3 ha') (e2 hb') (e3 hb') hΓ (Can.canGen_polyTime' hF hE c ha)
    (Can.canGen_polyTime' hF hE c hb) (Can.canGen_polyTime' hF hE c ha')
    (Can.canGen_polyTime' hF hE c hb')
    (derivesOfMem.gen_polyTime (eqFormula_polyTime (e1 ha) (e1 ha') (e2 ha) (e3 ha) (e2 ha')
      (e3 ha')) hΓ)
    (derivesOfMem.gen_polyTime (eqFormula_polyTime (e1 hb) (e1 hb') (e2 hb) (e3 hb) (e2 hb')
      (e3 hb')) hΓ)

end GenAdd

section GenMul

variable [DecidableEq W] [PolyTimeCRTData] [Inhabited W] (A : ArithPackageGen)
  (hA : TemplatesPolyTime A.toArithPackage)
  (hpad : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
    PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (h ξ))
  (hF : Can.FieldsPolyTime A)
  (hE : ∀ k, EncPolyTime (encNT A.toArithTemplates k : FExpr W → Σ B : ℕ, Interface W B))
include hA hpad hF hE

/-- **Certificate of the generator of the compiled congruence axiom of `+`.** -/
@[fun_prop, blueprint "uni:congr-mul-gen-poly-time"
  (statement := /-- The generator of the compiled congruence axiom of $\mathsf{Mul}$ is
    polynomial-time in the four first-order operands, relative to the certificates of the
    templates, of the padding laws and of the canonicality laws of the package and of its
    encodings. -/)]
theorem congrMulGen_polyTime (c : ℕ) {a a' b b' : α → FExpr W} (ha : PolyTime a)
    (ha' : PolyTime a') (hb : PolyTime b) (hb' : PolyTime b') :
    PolyTime fun ξ => congrMulGen A c (a ξ) (a' ξ) (b ξ) (b' ξ) := by
  have e1 := fun {z : α → FExpr W} (hz : PolyTime z) => (hE c).fst' hz
  have e2 := fun {z : α → FExpr W} (hz : PolyTime z) => (hE c).sign' hz
  have e3 := fun {z : α → FExpr W} (hz : PolyTime z) => (hE c).mags' hz
  have hΓ : PolyTime fun ξ => ctx2 (encNT A.toArithTemplates c (a ξ)).2
      (encNT A.toArithTemplates c (b ξ)).2 (encNT A.toArithTemplates c (a' ξ)).2
      (encNT A.toArithTemplates c (b' ξ)).2 := by
    unfold ctx2
    exact PolyTime.cons (eqFormula_polyTime (e1 ha) (e1 ha') (e2 ha) (e3 ha) (e2 ha') (e3 ha'))
      (PolyTime.cons (eqFormula_polyTime (e1 hb) (e1 hb') (e2 hb) (e3 hb) (e2 hb') (e3 hb'))
        (PolyTime.const _))
  unfold congrMulGen
  exact mulPadCongr.gen_polyTime A hA hpad (e1 ha) (e1 hb) (e1 ha') (e1 hb') (e2 ha) (e3 ha)
    (e2 hb) (e3 hb) (e2 ha') (e3 ha') (e2 hb') (e3 hb') hΓ (Can.canGen_polyTime' hF hE c ha)
    (Can.canGen_polyTime' hF hE c hb) (Can.canGen_polyTime' hF hE c ha')
    (Can.canGen_polyTime' hF hE c hb')
    (derivesOfMem.gen_polyTime (eqFormula_polyTime (e1 ha) (e1 ha') (e2 ha) (e3 ha) (e2 ha')
      (e3 ha')) hΓ)
    (derivesOfMem.gen_polyTime (eqFormula_polyTime (e1 hb) (e1 hb') (e2 hb) (e3 hb) (e2 hb')
      (e3 hb')) hΓ)

end GenMul


/-! ### The erased templates of the constructed package -/

omit [PolyTimeCertFOModel] in
theorem eraseI_eq_inputN {m U Wd : ℕ} (y : Interface (ArithVar m U) Wd) :
    eraseI y = y.subst (ArithVar.assign fun t : Fin m => inputN U t) := by
  unfold eraseI
  congr 1
  funext v
  cases v <;> rfl

omit [PolyTimeCertFOModel] in
theorem assign_inputN_two (U : ℕ) :
    (ArithVar.assign fun t : Fin 2 => (inputN U t : Interface ℕ U)) =
      ArithVar.assign ![inputN U 0, inputN U 1] := by
  congr 1
  funext t
  fin_cases t <;> rfl

/-- **The erased templates of the constructed package are polynomial-time** (the hypothesis
`TemplatesPolyTime` of the certificates above, discharged). -/
@[blueprint "uni:congr-templates-poly-time-instance"
  (statement := /-- The erased templates of the constructed arithmetic package are
    polynomial-time in their widths: they are the operations $\mathsf{addI},\mathsf{mulI},
    \mathsf{sumI},\mathsf{prodI}$ at the formal inputs renamed to their codes. -/)]
theorem templatesPolyTime_arithPackageGen [PolyTimeCRTData] :
    TemplatesPolyTime arithPackageGen.toArithPackage := by
  have hT : arithPackageGen.toArithPackage.toArithTemplates = Tpl := by
    rw [tpl_eq]; exact arithPackageGen_templates
  have ea : ∀ U, eraseI (arithPackageGen.toArithPackage.add U) = addI (inputN U 0) (inputN U 1) :=
    fun U => by
      rw [eraseI_eq_inputN, assign_inputN_two]
      change (arithPackageGen.toArithPackage.toArithTemplates).addOf _ _ = _
      rw [hT]
      exact addOf_eq_addI _ _
  have em : ∀ U, eraseI (arithPackageGen.toArithPackage.mul U) = mulI (inputN U 0) (inputN U 1) :=
    fun U => by
      rw [eraseI_eq_inputN, assign_inputN_two]
      change (arithPackageGen.toArithPackage.toArithTemplates).mulOf _ _ = _
      rw [hT]
      exact mulOf_eq_mulI addTemplate sumTemplate _ _
  have es : ∀ m U, eraseI (arithPackageGen.toArithPackage.sum m U) =
      sumI fun t : Fin m => inputN U t := fun m U => by
    rw [eraseI_eq_inputN]
    change (arithPackageGen.toArithPackage.toArithTemplates).sumOf _ = _
    rw [hT]
    exact tpl_sumOf _
  have ep : ∀ m U, eraseI (arithPackageGen.toArithPackage.prod m U) =
      prodI fun t : Fin m => inputN U t := fun m U => by
    rw [eraseI_eq_inputN]
    change (arithPackageGen.toArithPackage.toArithTemplates).prodOf _ = _
    rw [hT]
    exact tpl_prodOf _
  have i0s : PolyTime fun U : ℕ => (inputN U 0).sign :=
    inputN_sign_polyTime PolyTime.id' (by fun_prop)
  have i0m : PolyTime fun U : ℕ => (inputN U 0).mags :=
    inputN_mags_polyTime PolyTime.id' (by fun_prop)
  have i1s : PolyTime fun U : ℕ => (inputN U 1).sign :=
    inputN_sign_polyTime PolyTime.id' (by fun_prop)
  have i1m : PolyTime fun U : ℕ => (inputN U 1).mags :=
    inputN_mags_polyTime PolyTime.id' (by fun_prop)
  have f : PolyTime fun p : ℕ × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have g : PolyTime fun p : ℕ × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have hs := ofFn_inputN_sign_polyTime f g
  have hm := ofFn_inputN_mags_polyTime f g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ea]; fun_prop
  · simp only [ea]; fun_prop
  · simp only [em]; fun_prop
  · simp only [em]; fun_prop
  · simp only [es]
    exact sumI_sign_polyTime (m := fun p : ℕ × ℕ => p.1) (B := fun p : ℕ × ℕ => p.2)
      (xs := fun p t => inputN p.2 t) f g hs hm
  · simp only [es]
    exact sumI_mags_polyTime (m := fun p : ℕ × ℕ => p.1) (B := fun p : ℕ × ℕ => p.2)
      (xs := fun p t => inputN p.2 t) f g hs hm
  · simp only [ep]
    exact prodI_sign_polyTime (m := fun p : ℕ × ℕ => p.1) (B := fun p : ℕ × ℕ => p.2)
      (xs := fun p t => inputN p.2 t) f g hs hm
  · simp only [ep]
    exact prodI_mags_polyTime (m := fun p : ℕ × ℕ => p.1) (B := fun p : ℕ × ℕ => p.2)
      (xs := fun p t => inputN p.2 t) f g hm


/-- **The generators of the compiled congruence axioms of `+` and `·` at the constructed
package are polynomial-time** (all relative hypotheses discharged). -/
@[blueprint "uni:congr-gen-arith-package-poly-time"
  (statement := /-- For the constructed package with law generators and every $c$, the
    generators of the compiled congruence axioms of $+$ and $\cdot$ are polynomial-time in the
    four first-order operands, in every model for first-order certificates. -/)]
theorem congrAddMulGen_arithPackageGen_polyTime [PolyTimeCRTData] [Inhabited W] [DecidableEq W]
    [PolyTimeModPrims] (c : ℕ) {a a' b b' : α → FExpr W} (ha : PolyTime a) (ha' : PolyTime a')
    (hb : PolyTime b) (hb' : PolyTime b') :
    (PolyTime fun ξ => congrAddGen arithPackageGen c (a ξ) (a' ξ) (b ξ) (b' ξ)) ∧
      PolyTime fun ξ => congrMulGen arithPackageGen c (a ξ) (a' ξ) (b ξ) (b' ξ) := by
  have hE : ∀ k, EncPolyTime (encNT arithPackageGen.toArithTemplates k :
      FExpr W → Σ B : ℕ, Interface W B) := fun k => by
    rw [arithPackageGen_templates, ← tpl_eq]
    exact encNT_tpl_polyTime k
  exact ⟨congrAddGen_polyTime arithPackageGen templatesPolyTime_arithPackageGen
    (fun hW hU => arithPackageGen_addPaddingGen_polyTime hW hU)
    Can.fieldsPolyTime_arithPackageGen hE c ha ha' hb hb',
    congrMulGen_polyTime arithPackageGen templatesPolyTime_arithPackageGen
    (fun hW hU => arithPackageGen_mulPaddingGen_polyTime hW hU)
    Can.fieldsPolyTime_arithPackageGen hE c ha ha' hb hb'⟩

end Congr

end Cert

end TC0SubExp
