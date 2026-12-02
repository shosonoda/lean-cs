import TC0SubExp.Uniform.Compile.RingB
import TC0SubExp.Uniform.Compile.CongrCertC
import TC0SubExp.Uniform.Compile.OrderCert
import TC0SubExp.Uniform.Compile.LawsNCert

/-!
# Certificates of the generators of the ring axioms (stage P2, part Q4, `Ring`)

Every generator of `TC0SubExp/Uniform/Compile/RingA.lean` and `RingB.lean`, in its order, is
polynomial-time in every model for first-order certificates (`PolyTimeCertFOModel`) as a function
of its data, in the form of `CongrCertC.lean`: one hypothesis per argument, an interface operand
by its width, its sign bit and its list of magnitude bits, `@[fun_prop]`. The generators of a
package with law generators `A : ArithPackageGen` are certified relative to the certificates of
its templates (`Congr.TemplatesPolyTime`), of its padding-law generators (`hpadA`, `hpadM`), of
its canonicality generators of `Add` and `Mul` and of the generator of the ring law used; the
instance `arithPackageGen` discharges all of them (end certificates `ringX.gen_polyTime c`).
-/

namespace TC0SubExp

open Formula Cert ArithImpl

namespace Cert.Ring

open PTK

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-! ### Families of three operands and the operations at two widths -/

section Basic

@[fun_prop, blueprint "uni:ring-cert-triple-n-poly-time"
  (statement := /-- The value at $n$ of the triple family $(a,b,c)$ is polynomial-time in
    $a,b,c,n$. -/)]
theorem tripleN_polyTime {β : Type} [HasCode β] {a b c : α → β} {n : α → ℕ}
    (ha : PolyTime a) (hb : PolyTime b) (hc : PolyTime c) (hn : PolyTime n) :
    PolyTime fun ξ => tripleN (a ξ) (b ξ) (c ξ) (n ξ) := by
  unfold tripleN
  exact Congr.pairN_polyTime ha (Congr.pairN_polyTime hb hc (by fun_prop)) hn

variable {U : α → ℕ} {a b c : (ξ : α) → Interface W (U ξ)} {n : α → ℕ}

@[fun_prop, blueprint "uni:ring-cert-triple-n-sign-poly-time"
  (statement := /-- The sign bit of the value at $n$ of a triple family of interfaces of one
    width is polynomial-time. -/)]
theorem tripleN_sign_polyTime (has : PolyTime fun ξ => (a ξ).sign)
    (hbs : PolyTime fun ξ => (b ξ).sign) (hcs : PolyTime fun ξ => (c ξ).sign)
    (hn : PolyTime n) : PolyTime fun ξ => (tripleN (a ξ) (b ξ) (c ξ) (n ξ)).sign := by
  unfold tripleN
  exact Congr.pairN_sign_polyTime has (Congr.pairN_sign_polyTime hbs hcs (by fun_prop)) hn

@[fun_prop, blueprint "uni:ring-cert-triple-n-mags-poly-time"
  (statement := /-- The same for the list of magnitude bits. -/)]
theorem tripleN_mags_polyTime (ham : PolyTime fun ξ => (a ξ).mags)
    (hbm : PolyTime fun ξ => (b ξ).mags) (hcm : PolyTime fun ξ => (c ξ).mags)
    (hn : PolyTime n) : PolyTime fun ξ => (tripleN (a ξ) (b ξ) (c ξ) (n ξ)).mags := by
  unfold tripleN
  exact Congr.pairN_mags_polyTime ham (Congr.pairN_mags_polyTime hbm hcm (by fun_prop)) hn

variable {A : ArithPackage} {B B' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)}
  {y : (ξ : α) → Interface W (B' ξ)}

@[blueprint "uni:ring-cert-add-pad-sign-poly-time"
  (statement := /-- The sign bit of $\mathsf{Add}(x,y)$ (after padding to the larger width) is
    polynomial-time, relative to the certificates of the templates. -/)]
theorem addPad_sign_polyTime (hA : Congr.TemplatesPolyTime A) (hB : PolyTime B)
    (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hys : PolyTime fun ξ => (y ξ).sign)
    (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (A.toArithTemplates.addPad (x ξ) (y ξ)).sign := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  exact (Congr.addOf_sign_polyTime hA hW (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hW)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)).congr fun _ => rfl

@[blueprint "uni:ring-cert-add-pad-mags-poly-time"
  (statement := /-- The same for the magnitude bits of $\mathsf{Add}(x,y)$. -/)]
theorem addPad_mags_polyTime (hA : Congr.TemplatesPolyTime A) (hB : PolyTime B)
    (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hys : PolyTime fun ξ => (y ξ).sign)
    (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (A.toArithTemplates.addPad (x ξ) (y ξ)).mags := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  exact (Congr.addOf_mags_polyTime hA hW (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hW)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)).congr fun _ => rfl

@[blueprint "uni:ring-cert-mul-pad-sign-poly-time"
  (statement := /-- The sign bit of $\mathsf{Mul}(x,y)$ (after padding to the larger width) is
    polynomial-time, relative to the certificates of the templates. -/)]
theorem mulPad_sign_polyTime (hA : Congr.TemplatesPolyTime A) (hB : PolyTime B)
    (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hys : PolyTime fun ξ => (y ξ).sign)
    (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (A.toArithTemplates.mulPad (x ξ) (y ξ)).sign := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  exact (Congr.mulOf_sign_polyTime hA hW (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hW)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)).congr fun _ => rfl

@[blueprint "uni:ring-cert-mul-pad-mags-poly-time"
  (statement := /-- The same for the magnitude bits of $\mathsf{Mul}(x,y)$. -/)]
theorem mulPad_mags_polyTime (hA : Congr.TemplatesPolyTime A) (hB : PolyTime B)
    (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign)
    (hxm : PolyTime fun ξ => (x ξ).mags) (hys : PolyTime fun ξ => (y ξ).sign)
    (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (A.toArithTemplates.mulPad (x ξ) (y ξ)).mags := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  exact (Congr.mulOf_mags_polyTime hA hW (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hW)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)).congr fun _ => rfl

@[blueprint "uni:ring-cert-add-of-r-sign-poly-time"
  (statement := /-- The sign bit of $\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)$ is
    polynomial-time. -/)]
theorem addOfR_sign_polyTime (hA : Congr.TemplatesPolyTime A) {U : α → ℕ} (hU : PolyTime U)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ =>
      (A.toArithTemplates.addOf (resize (x ξ) (U ξ)) (resize (y ξ) (U ξ))).sign :=
  Congr.addOf_sign_polyTime hA hU (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hU)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)

@[blueprint "uni:ring-cert-add-of-r-mags-poly-time"
  (statement := /-- The same for its magnitude bits. -/)]
theorem addOfR_mags_polyTime (hA : Congr.TemplatesPolyTime A) {U : α → ℕ} (hU : PolyTime U)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ =>
      (A.toArithTemplates.addOf (resize (x ξ) (U ξ)) (resize (y ξ) (U ξ))).mags :=
  Congr.addOf_mags_polyTime hA hU (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hU)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)

@[blueprint "uni:ring-cert-mul-of-r-sign-poly-time"
  (statement := /-- The sign bit of $\mathsf{Mul}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)$ is
    polynomial-time. -/)]
theorem mulOfR_sign_polyTime (hA : Congr.TemplatesPolyTime A) {U : α → ℕ} (hU : PolyTime U)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ =>
      (A.toArithTemplates.mulOf (resize (x ξ) (U ξ)) (resize (y ξ) (U ξ))).sign :=
  Congr.mulOf_sign_polyTime hA hU (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hU)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)

@[blueprint "uni:ring-cert-mul-of-r-mags-poly-time"
  (statement := /-- The same for its magnitude bits. -/)]
theorem mulOfR_mags_polyTime (hA : Congr.TemplatesPolyTime A) {U : α → ℕ} (hU : PolyTime U)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ =>
      (A.toArithTemplates.mulOf (resize (x ξ) (U ξ)) (resize (y ξ) (U ξ))).mags :=
  Congr.mulOf_mags_polyTime hA hU (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hU)
    (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)

end Basic

/-! ### The chains and the realizers of the operands -/

section Chains

variable [DecidableEq W] {B₁ B₂ B₃ B₄ : α → ℕ}
  {L : (ξ : α) → Interface W (B₁ ξ)}
  {L' : (ξ : α) → Interface W (B₂ ξ)} {R' : (ξ : α) → Interface W (B₃ ξ)}
  {R : (ξ : α) → Interface W (B₄ ξ)} {πs : α → List (PTK.Derivation W)}
  {π₁ π₃ : α → PTK.Derivation W}

@[fun_prop, blueprint "uni:ring-cert-chain-two-gen-poly-time"
  (statement := /-- The generator `chainTwo.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem chainTwo.gen_polyTime (hB₁ : PolyTime B₁) (hB₃ : PolyTime B₃)
    (hB₄ : PolyTime B₄) (hLs : PolyTime fun ξ => (L ξ).sign)
    (hLm : PolyTime fun ξ => (L ξ).mags) (hR's : PolyTime fun ξ => (R' ξ).sign)
    (hR'm : PolyTime fun ξ => (R' ξ).mags) (hRs : PolyTime fun ξ => (R ξ).sign)
    (hRm : PolyTime fun ξ => (R ξ).mags) (hπs : PolyTime πs) (hπ₃ : PolyTime π₃) :
    PolyTime fun ξ => chainTwo.gen (L ξ) (R' ξ) (R ξ) (πs ξ) (π₃ ξ) := by
  unfold chainTwo.gen
  fun_prop

@[fun_prop, blueprint "uni:ring-cert-chain-three-gen-poly-time"
  (statement := /-- The generator `chainThree.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem chainThree.gen_polyTime (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂)
    (hB₃ : PolyTime B₃) (hB₄ : PolyTime B₄) (hLs : PolyTime fun ξ => (L ξ).sign)
    (hLm : PolyTime fun ξ => (L ξ).mags) (hL's : PolyTime fun ξ => (L' ξ).sign)
    (hL'm : PolyTime fun ξ => (L' ξ).mags) (hR's : PolyTime fun ξ => (R' ξ).sign)
    (hR'm : PolyTime fun ξ => (R' ξ).mags) (hRs : PolyTime fun ξ => (R ξ).sign)
    (hRm : PolyTime fun ξ => (R ξ).mags) (hπ₁ : PolyTime π₁) (hπs : PolyTime πs)
    (hπ₃ : PolyTime π₃) :
    PolyTime fun ξ =>
      chainThree.gen (L ξ) (L' ξ) (R' ξ) (R ξ) (π₁ ξ) (πs ξ) (π₃ ξ) := by
  unfold chainThree.gen
  fun_prop

end Chains

section Can

variable {A : ArithPackageGen} {U B₁ B₂ : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)}
  {y : (ξ : α) → Interface W (B₂ ξ)} {πx πy : α → PTK.Derivation W}

@[fun_prop, blueprint "uni:ring-cert-can-add-of-gen-poly-time"
  (statement := /-- The generator `canAddOf.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem canAddOf.gen_polyTime (hAC : PolyTime fun B : ℕ => A.addCanGen B)
    (hU : PolyTime U) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => canAddOf.gen A (U ξ) (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  unfold canAddOf.gen
  exact ArithPackageGen.addOfCan.gen_polyTime hAC hU (resize_sign_polyTime hxs)
    (resize_mags_polyTime hxm hU) (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
    (canSeqPad.gen_polyTime hxs hxm hU hπx) (canSeqPad.gen_polyTime hys hym hU hπy)

@[fun_prop, blueprint "uni:ring-cert-can-mul-of-gen-poly-time"
  (statement := /-- The generator `canMulOf.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem canMulOf.gen_polyTime (hMC : PolyTime fun B : ℕ => A.mulCanGen B)
    (hU : PolyTime U) (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => canMulOf.gen A (U ξ) (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  unfold canMulOf.gen
  exact ArithPackageGen.mulOfCan.gen_polyTime hMC hU (resize_sign_polyTime hxs)
    (resize_mags_polyTime hxm hU) (resize_sign_polyTime hys) (resize_mags_polyTime hym hU)
    (canSeqPad.gen_polyTime hxs hxm hU hπx) (canSeqPad.gen_polyTime hys hym hU hπy)

end Can

/-! ### Commutativity -/

section Comm

variable [DecidableEq W] (A : ArithPackageGen) (hA : Congr.TemplatesPolyTime A.toArithPackage)
  {B₁ B₂ : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)}
  {y : (ξ : α) → Interface W (B₂ ξ)}
  {πx πy : α → PTK.Derivation W}
include hA

@[fun_prop, blueprint "uni:ring-cert-add-pad-comm-gen-poly-time"
  (statement := /-- The generator `addPadComm.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem addPadComm.gen_polyTime
    (hpad : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hL : PolyTime fun B : ℕ => A.addCommGen B) (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => addPadComm.gen A (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have hU : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hRs := Congr.addOf_sign_polyTime hA hU (resize_sign_polyTime hys)
    (resize_mags_polyTime hym hU) (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hU)
  have hRm := Congr.addOf_mags_polyTime hA hU (resize_sign_polyTime hys)
    (resize_mags_polyTime hym hU) (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hU)
  unfold addPadComm.gen
  exact chainTwo.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
    (addPad_sign_polyTime hA hB₁ hB₂ hxs hxm hys hym)
    (addPad_mags_polyTime hA hB₁ hB₂ hxs hxm hys hym) hRs hRm
    (addPad_sign_polyTime hA hB₂ hB₁ hys hym hxs hxm)
    (addPad_mags_polyTime hA hB₂ hB₁ hys hym hxs hxm)
    (eraseChain.gen_polyTime (PolyTime.const 2) hU
      (Congr.pairN_sign_polyTime (resize_sign_polyTime (hxs.comp f))
        (resize_sign_polyTime (hys.comp f)) n)
      (Congr.pairN_mags_polyTime (resize_mags_polyTime (hxm.comp f) (hU.comp f))
        (resize_mags_polyTime (hym.comp f) (hU.comp f)) n) (PolyTime.const _)
      (Congr.pairN_polyTime (canSeqPad.gen_polyTime (hxs.comp f) (hxm.comp f) (hU.comp f)
        (hπx.comp f)) (canSeqPad.gen_polyTime (hys.comp f) (hym.comp f) (hU.comp f)
        (hπy.comp f)) n) (hL.comp hU))
    (Congr.addPadResize.gen_polyTime A hA hpad hB₂ hB₁ hU hys hym hxs hxm hπy hπx)

end Comm

section CommMul

variable [DecidableEq W] (A : ArithPackageGen) (hA : Congr.TemplatesPolyTime A.toArithPackage)
  {B₁ B₂ : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)}
  {y : (ξ : α) → Interface W (B₂ ξ)}
  {πx πy : α → PTK.Derivation W}
include hA

@[fun_prop, blueprint "uni:ring-cert-mul-pad-comm-gen-poly-time"
  (statement := /-- The generator `mulPadComm.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem mulPadComm.gen_polyTime
    (hpad : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hL : PolyTime fun B : ℕ => A.mulCommGen B) (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) :
    PolyTime fun ξ => mulPadComm.gen A (x ξ) (y ξ) (πx ξ) (πy ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have hU : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hRs := Congr.mulOf_sign_polyTime hA hU (resize_sign_polyTime hys)
    (resize_mags_polyTime hym hU) (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hU)
  have hRm := Congr.mulOf_mags_polyTime hA hU (resize_sign_polyTime hys)
    (resize_mags_polyTime hym hU) (resize_sign_polyTime hxs) (resize_mags_polyTime hxm hU)
  unfold mulPadComm.gen
  exact chainTwo.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
    (mulPad_sign_polyTime hA hB₁ hB₂ hxs hxm hys hym)
    (mulPad_mags_polyTime hA hB₁ hB₂ hxs hxm hys hym) hRs hRm
    (mulPad_sign_polyTime hA hB₂ hB₁ hys hym hxs hxm)
    (mulPad_mags_polyTime hA hB₂ hB₁ hys hym hxs hxm)
    (eraseChain.gen_polyTime (PolyTime.const 2) hU
      (Congr.pairN_sign_polyTime (resize_sign_polyTime (hxs.comp f))
        (resize_sign_polyTime (hys.comp f)) n)
      (Congr.pairN_mags_polyTime (resize_mags_polyTime (hxm.comp f) (hU.comp f))
        (resize_mags_polyTime (hym.comp f) (hU.comp f)) n) (PolyTime.const _)
      (Congr.pairN_polyTime (canSeqPad.gen_polyTime (hxs.comp f) (hxm.comp f) (hU.comp f)
        (hπx.comp f)) (canSeqPad.gen_polyTime (hys.comp f) (hym.comp f) (hU.comp f)
        (hπy.comp f)) n) (hL.comp hU))
    (Congr.mulPadResize.gen_polyTime A hA hpad hB₂ hB₁ hU hys hym hxs hxm hπy hπx)

end CommMul

/-! ### Associativity -/

section AssocAdd

variable [DecidableEq W] (A : ArithPackageGen) (hA : Congr.TemplatesPolyTime A.toArithPackage)
  {B₁ B₂ B₃ : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)}
  {y : (ξ : α) → Interface W (B₂ ξ)}
  {z : (ξ : α) → Interface W (B₃ ξ)} {πx πy πz : α → PTK.Derivation W}
include hA

@[fun_prop, blueprint "uni:ring-cert-add-pad-assoc-gen-poly-time"
  (statement := /-- The generator `addPadAssoc.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem addPadAssoc.gen_polyTime
    (hpad : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hAC : PolyTime fun B : ℕ => A.addCanGen B)
    (hL : PolyTime fun B : ℕ => A.addAssocGen B) (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂)
    (hB₃ : PolyTime B₃)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hzs : PolyTime fun ξ => (z ξ).sign) (hzm : PolyTime fun ξ => (z ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) (hπz : PolyTime πz) :
    PolyTime fun ξ => addPadAssoc.gen A (x ξ) (y ξ) (z ξ) (πx ξ) (πy ξ) (πz ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have hU : PolyTime fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ) := by fun_prop
  have hW₁ : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hW₂ : PolyTime fun ξ => max (B₂ ξ) (B₃ ξ) := by fun_prop
  have hXs := resize_sign_polyTime (U := fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ)) hxs
  have hXm := resize_mags_polyTime hxm hU
  have hZs := resize_sign_polyTime (U := fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ)) hzs
  have hZm := resize_mags_polyTime hzm hU
  have hPs := addPad_sign_polyTime hA hB₁ hB₂ hxs hxm hys hym
  have hPm := addPad_mags_polyTime hA hB₁ hB₂ hxs hxm hys hym
  have hQs := addPad_sign_polyTime hA hB₂ hB₃ hys hym hzs hzm
  have hQm := addPad_mags_polyTime hA hB₂ hB₃ hys hym hzs hzm
  have hXYs := addOfR_sign_polyTime hA hU hxs hxm hys hym
  have hXYm := addOfR_mags_polyTime hA hU hxs hxm hys hym
  have hYZs := addOfR_sign_polyTime hA hU hys hym hzs hzm
  have hYZm := addOfR_mags_polyTime hA hU hys hym hzs hzm
  have hWP : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) + 1 := by fun_prop
  have hWQ : PolyTime fun ξ => max (B₂ ξ) (B₃ ξ) + 1 := by fun_prop
  have hWU : PolyTime fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ) + 1 := by fun_prop
  unfold addPadAssoc.gen
  exact chainThree.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (addPad_sign_polyTime hA hWP hB₃ hPs hPm hzs hzm)
    (addPad_mags_polyTime hA hWP hB₃ hPs hPm hzs hzm)
    (addPad_sign_polyTime hA hWU hU hXYs hXYm hZs hZm)
    (addPad_mags_polyTime hA hWU hU hXYs hXYm hZs hZm)
    (addPad_sign_polyTime hA hU hWU hXs hXm hYZs hYZm)
    (addPad_mags_polyTime hA hU hWU hXs hXm hYZs hYZm)
    (addPad_sign_polyTime hA hB₁ hWQ hxs hxm hQs hQm)
    (addPad_mags_polyTime hA hB₁ hWQ hxs hxm hQs hQm)
    (Congr.addPadCongr.gen_polyTime A hA hpad hWP hB₃ hWU hU hPs hPm hzs hzm hXYs hXYm hZs hZm
      (PolyTime.const _) (canAddOf.gen_polyTime hAC hW₁ hxs hxm hys hym hπx hπy) hπz
      (canAddOf.gen_polyTime hAC hU hxs hxm hys hym hπx hπy)
      (canSeqPad.gen_polyTime hzs hzm hU hπz)
      (Congr.addPadResize.gen_polyTime A hA hpad hB₁ hB₂ hU hxs hxm hys hym hπx hπy)
      (Congr.resizeSelf.gen_polyTime hB₃ hU hzs hzm))
    (eraseChain.gen_polyTime (PolyTime.const 3) hU
      (tripleN_sign_polyTime (resize_sign_polyTime (hxs.comp f))
        (resize_sign_polyTime (hys.comp f)) (resize_sign_polyTime (hzs.comp f)) n)
      (tripleN_mags_polyTime (resize_mags_polyTime (hxm.comp f) (hU.comp f))
        (resize_mags_polyTime (hym.comp f) (hU.comp f))
        (resize_mags_polyTime (hzm.comp f) (hU.comp f)) n) (PolyTime.const _)
      (tripleN_polyTime (canSeqPad.gen_polyTime (hxs.comp f) (hxm.comp f) (hU.comp f)
        (hπx.comp f)) (canSeqPad.gen_polyTime (hys.comp f) (hym.comp f) (hU.comp f)
        (hπy.comp f)) (canSeqPad.gen_polyTime (hzs.comp f) (hzm.comp f) (hU.comp f)
        (hπz.comp f)) n) (hL.comp hU))
    (Congr.addPadCongr.gen_polyTime A hA hpad hB₁ hWQ hU hWU hxs hxm hQs hQm hXs hXm hYZs hYZm
      (PolyTime.const _) hπx (canAddOf.gen_polyTime hAC hW₂ hys hym hzs hzm hπy hπz)
      (canSeqPad.gen_polyTime hxs hxm hU hπx)
      (canAddOf.gen_polyTime hAC hU hys hym hzs hzm hπy hπz)
      (Congr.resizeSelf.gen_polyTime hB₁ hU hxs hxm)
      (Congr.addPadResize.gen_polyTime A hA hpad hB₂ hB₃ hU hys hym hzs hzm hπy hπz))

end AssocAdd

section AssocMul

variable [DecidableEq W] (A : ArithPackageGen) (hA : Congr.TemplatesPolyTime A.toArithPackage)
  {B₁ B₂ B₃ : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)}
  {y : (ξ : α) → Interface W (B₂ ξ)}
  {z : (ξ : α) → Interface W (B₃ ξ)} {πx πy πz : α → PTK.Derivation W}
include hA

@[fun_prop, blueprint "uni:ring-cert-mul-pad-assoc-gen-poly-time"
  (statement := /-- The generator `mulPadAssoc.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem mulPadAssoc.gen_polyTime
    (hpad : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hAC : PolyTime fun B : ℕ => A.mulCanGen B)
    (hL : PolyTime fun B : ℕ => A.mulAssocGen B) (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂)
    (hB₃ : PolyTime B₃)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hzs : PolyTime fun ξ => (z ξ).sign) (hzm : PolyTime fun ξ => (z ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) (hπz : PolyTime πz) :
    PolyTime fun ξ => mulPadAssoc.gen A (x ξ) (y ξ) (z ξ) (πx ξ) (πy ξ) (πz ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have hU : PolyTime fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ) := by fun_prop
  have hW₁ : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hW₂ : PolyTime fun ξ => max (B₂ ξ) (B₃ ξ) := by fun_prop
  have hXs := resize_sign_polyTime (U := fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ)) hxs
  have hXm := resize_mags_polyTime hxm hU
  have hZs := resize_sign_polyTime (U := fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ)) hzs
  have hZm := resize_mags_polyTime hzm hU
  have hPs := mulPad_sign_polyTime hA hB₁ hB₂ hxs hxm hys hym
  have hPm := mulPad_mags_polyTime hA hB₁ hB₂ hxs hxm hys hym
  have hQs := mulPad_sign_polyTime hA hB₂ hB₃ hys hym hzs hzm
  have hQm := mulPad_mags_polyTime hA hB₂ hB₃ hys hym hzs hzm
  have hXYs := mulOfR_sign_polyTime hA hU hxs hxm hys hym
  have hXYm := mulOfR_mags_polyTime hA hU hxs hxm hys hym
  have hYZs := mulOfR_sign_polyTime hA hU hys hym hzs hzm
  have hYZm := mulOfR_mags_polyTime hA hU hys hym hzs hzm
  have hWP : PolyTime fun ξ => 2 * max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hWQ : PolyTime fun ξ => 2 * max (B₂ ξ) (B₃ ξ) := by fun_prop
  have hWU : PolyTime fun ξ => 2 * max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ) := by fun_prop
  unfold mulPadAssoc.gen
  exact chainThree.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (mulPad_sign_polyTime hA hWP hB₃ hPs hPm hzs hzm)
    (mulPad_mags_polyTime hA hWP hB₃ hPs hPm hzs hzm)
    (mulPad_sign_polyTime hA hWU hU hXYs hXYm hZs hZm)
    (mulPad_mags_polyTime hA hWU hU hXYs hXYm hZs hZm)
    (mulPad_sign_polyTime hA hU hWU hXs hXm hYZs hYZm)
    (mulPad_mags_polyTime hA hU hWU hXs hXm hYZs hYZm)
    (mulPad_sign_polyTime hA hB₁ hWQ hxs hxm hQs hQm)
    (mulPad_mags_polyTime hA hB₁ hWQ hxs hxm hQs hQm)
    (Congr.mulPadCongr.gen_polyTime A hA hpad hWP hB₃ hWU hU hPs hPm hzs hzm hXYs hXYm hZs hZm
      (PolyTime.const _) (canMulOf.gen_polyTime hAC hW₁ hxs hxm hys hym hπx hπy) hπz
      (canMulOf.gen_polyTime hAC hU hxs hxm hys hym hπx hπy)
      (canSeqPad.gen_polyTime hzs hzm hU hπz)
      (Congr.mulPadResize.gen_polyTime A hA hpad hB₁ hB₂ hU hxs hxm hys hym hπx hπy)
      (Congr.resizeSelf.gen_polyTime hB₃ hU hzs hzm))
    (eraseChain.gen_polyTime (PolyTime.const 3) hU
      (tripleN_sign_polyTime (resize_sign_polyTime (hxs.comp f))
        (resize_sign_polyTime (hys.comp f)) (resize_sign_polyTime (hzs.comp f)) n)
      (tripleN_mags_polyTime (resize_mags_polyTime (hxm.comp f) (hU.comp f))
        (resize_mags_polyTime (hym.comp f) (hU.comp f))
        (resize_mags_polyTime (hzm.comp f) (hU.comp f)) n) (PolyTime.const _)
      (tripleN_polyTime (canSeqPad.gen_polyTime (hxs.comp f) (hxm.comp f) (hU.comp f)
        (hπx.comp f)) (canSeqPad.gen_polyTime (hys.comp f) (hym.comp f) (hU.comp f)
        (hπy.comp f)) (canSeqPad.gen_polyTime (hzs.comp f) (hzm.comp f) (hU.comp f)
        (hπz.comp f)) n) (hL.comp hU))
    (Congr.mulPadCongr.gen_polyTime A hA hpad hB₁ hWQ hU hWU hxs hxm hQs hQm hXs hXm hYZs hYZm
      (PolyTime.const _) hπx (canMulOf.gen_polyTime hAC hW₂ hys hym hzs hzm hπy hπz)
      (canSeqPad.gen_polyTime hxs hxm hU hπx)
      (canMulOf.gen_polyTime hAC hU hys hym hzs hzm hπy hπz)
      (Congr.resizeSelf.gen_polyTime hB₁ hU hxs hxm)
      (Congr.mulPadResize.gen_polyTime A hA hpad hB₂ hB₃ hU hys hym hzs hzm hπy hπz))

end AssocMul

/-! ### Distributivity -/

section Distrib

variable [DecidableEq W] (A : ArithPackageGen) (hA : Congr.TemplatesPolyTime A.toArithPackage)
  {B₁ B₂ B₃ : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)}
  {y : (ξ : α) → Interface W (B₂ ξ)}
  {z : (ξ : α) → Interface W (B₃ ξ)} {πx πy πz : α → PTK.Derivation W}
include hA

@[fun_prop, blueprint "uni:ring-cert-mul-pad-add-pad-gen-poly-time"
  (statement := /-- The generator `mulPadAddPad.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem mulPadAddPad.gen_polyTime
    (hpadA : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hpadM : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hAC : PolyTime fun B : ℕ => A.addCanGen B) (hMC : PolyTime fun B : ℕ => A.mulCanGen B)
    (hL : PolyTime fun B : ℕ => A.mulAddGen B) (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂)
    (hB₃ : PolyTime B₃)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags)
    (hzs : PolyTime fun ξ => (z ξ).sign) (hzm : PolyTime fun ξ => (z ξ).mags)
    (hπx : PolyTime πx) (hπy : PolyTime πy) (hπz : PolyTime πz) :
    PolyTime fun ξ => mulPadAddPad.gen A (x ξ) (y ξ) (z ξ) (πx ξ) (πy ξ) (πz ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  have hU : PolyTime fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ) := by fun_prop
  have hU2 : PolyTime fun ξ => 2 * max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ) := by fun_prop
  have hWU : PolyTime fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ) + 1 := by fun_prop
  have hW₁₂ : PolyTime fun ξ => max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hW₁₃ : PolyTime fun ξ => max (B₁ ξ) (B₃ ξ) := by fun_prop
  have hW₂₃ : PolyTime fun ξ => max (B₂ ξ) (B₃ ξ) := by fun_prop
  have hWQ : PolyTime fun ξ => max (B₂ ξ) (B₃ ξ) + 1 := by fun_prop
  have hWM₂ : PolyTime fun ξ => 2 * max (B₁ ξ) (B₂ ξ) := by fun_prop
  have hWM₃ : PolyTime fun ξ => 2 * max (B₁ ξ) (B₃ ξ) := by fun_prop
  have hXs := resize_sign_polyTime (U := fun ξ => max (max (B₁ ξ) (B₂ ξ)) (B₃ ξ)) hxs
  have hXm := resize_mags_polyTime hxm hU
  have hQs := addPad_sign_polyTime hA hB₂ hB₃ hys hym hzs hzm
  have hQm := addPad_mags_polyTime hA hB₂ hB₃ hys hym hzs hzm
  have hYZs := addOfR_sign_polyTime hA hU hys hym hzs hzm
  have hYZm := addOfR_mags_polyTime hA hU hys hym hzs hzm
  have hXYs := mulOfR_sign_polyTime hA hU hxs hxm hys hym
  have hXYm := mulOfR_mags_polyTime hA hU hxs hxm hys hym
  have hXZs := mulOfR_sign_polyTime hA hU hxs hxm hzs hzm
  have hXZm := mulOfR_mags_polyTime hA hU hxs hxm hzs hzm
  have hM₂s := mulPad_sign_polyTime hA hB₁ hB₂ hxs hxm hys hym
  have hM₂m := mulPad_mags_polyTime hA hB₁ hB₂ hxs hxm hys hym
  have hM₃s := mulPad_sign_polyTime hA hB₁ hB₃ hxs hxm hzs hzm
  have hM₃m := mulPad_mags_polyTime hA hB₁ hB₃ hxs hxm hzs hzm
  have hR's := Congr.addOf_sign_polyTime hA hU2 hXYs hXYm hXZs hXZm
  have hR'm := Congr.addOf_mags_polyTime hA hU2 hXYs hXYm hXZs hXZm
  have hRs := addPad_sign_polyTime hA hWM₂ hWM₃ hM₂s hM₂m hM₃s hM₃m
  have hRm := addPad_mags_polyTime hA hWM₂ hWM₃ hM₂s hM₂m hM₃s hM₃m
  have hR''s := addPad_sign_polyTime hA hU2 hU2 hXYs hXYm hXZs hXZm
  have hR''m := addPad_mags_polyTime hA hU2 hU2 hXYs hXYm hXZs hXZm
  have hρXY := canMulOf.gen_polyTime hMC hU hxs hxm hys hym hπx hπy
  have hρXZ := canMulOf.gen_polyTime hMC hU hxs hxm hzs hzm hπx hπz
  unfold mulPadAddPad.gen
  exact chainThree.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (mulPad_sign_polyTime hA hB₁ hWQ hxs hxm hQs hQm)
    (mulPad_mags_polyTime hA hB₁ hWQ hxs hxm hQs hQm)
    (mulPad_sign_polyTime hA hU hWU hXs hXm hYZs hYZm)
    (mulPad_mags_polyTime hA hU hWU hXs hXm hYZs hYZm) hR's hR'm hRs hRm
    (Congr.mulPadCongr.gen_polyTime A hA hpadM hB₁ hWQ hU hWU hxs hxm hQs hQm hXs hXm hYZs hYZm
      (PolyTime.const _) hπx (canAddOf.gen_polyTime hAC hW₂₃ hys hym hzs hzm hπy hπz)
      (canSeqPad.gen_polyTime hxs hxm hU hπx)
      (canAddOf.gen_polyTime hAC hU hys hym hzs hzm hπy hπz)
      (Congr.resizeSelf.gen_polyTime hB₁ hU hxs hxm)
      (Congr.addPadResize.gen_polyTime A hA hpadA hB₂ hB₃ hU hys hym hzs hzm hπy hπz))
    (eraseChain.gen_polyTime (PolyTime.const 3) hU
      (tripleN_sign_polyTime (resize_sign_polyTime (hxs.comp f))
        (resize_sign_polyTime (hys.comp f)) (resize_sign_polyTime (hzs.comp f)) n)
      (tripleN_mags_polyTime (resize_mags_polyTime (hxm.comp f) (hU.comp f))
        (resize_mags_polyTime (hym.comp f) (hU.comp f))
        (resize_mags_polyTime (hzm.comp f) (hU.comp f)) n) (PolyTime.const _)
      (tripleN_polyTime (canSeqPad.gen_polyTime (hxs.comp f) (hxm.comp f) (hU.comp f)
        (hπx.comp f)) (canSeqPad.gen_polyTime (hys.comp f) (hym.comp f) (hU.comp f)
        (hπy.comp f)) (canSeqPad.gen_polyTime (hzs.comp f) (hzm.comp f) (hU.comp f)
        (hπz.comp f)) n) (hL.comp hU))
    (Congr.transOf.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) hRs hRm hR''s hR''m
      hR's hR'm (PolyTime.const _)
      (Congr.addPadCongr.gen_polyTime A hA hpadA hWM₂ hWM₃ hU2 hU2 hM₂s hM₂m hM₃s hM₃m
        hXYs hXYm hXZs hXZm (PolyTime.const _)
        (canMulOf.gen_polyTime hMC hW₁₂ hxs hxm hys hym hπx hπy)
        (canMulOf.gen_polyTime hMC hW₁₃ hxs hxm hzs hzm hπx hπz) hρXY hρXZ
        (Congr.mulPadResize.gen_polyTime A hA hpadM hB₁ hB₂ hU hxs hxm hys hym hπx hπy)
        (Congr.mulPadResize.gen_polyTime A hA hpadM hB₁ hB₃ hU hxs hxm hzs hzm hπx hπz))
      (Congr.addPadResize.gen_polyTime A hA hpadA hU2 hU2 hU2 hXYs hXYm hXZs hXZm hρXY hρXZ))

end Distrib

/-! ### The constants and the negative -/

section Const

variable [DecidableEq W] (A : ArithPackageGen) (hA : Congr.TemplatesPolyTime A.toArithPackage)
  {B₁ Bz : α → ℕ} {x : (ξ : α) → Interface W (B₁ ξ)} {πx : α → PTK.Derivation W}
include hA

@[fun_prop, blueprint "uni:ring-cert-add-pad-zero-gen-poly-time"
  (statement := /-- The generator `addPadZero.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem addPadZero.gen_polyTime (hL : PolyTime fun B : ℕ => A.addZeroGen B)
    (hB₁ : PolyTime B₁) (hBz : PolyTime Bz)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hπx : PolyTime πx) :
    PolyTime fun ξ => addPadZero.gen A (Bz ξ) (x ξ) (πx ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have hU : PolyTime fun ξ => max (B₁ ξ) (Bz ξ) := by fun_prop
  have hcs : PolyTime fun ξ => (Interface.const (Bz ξ) 0 : Interface W (Bz ξ)).sign :=
    Interface.const_sign_polyTime (PolyTime.const _)
  have hcm : PolyTime fun ξ => (Interface.const (Bz ξ) 0 : Interface W (Bz ξ)).mags :=
    Interface.const_mags_polyTime hBz (PolyTime.const _)
  unfold addPadZero.gen
  exact chainTwo.gen_polyTime (by fun_prop) hU hB₁
    (addPad_sign_polyTime hA hB₁ hBz hxs hxm hcs hcm)
    (addPad_mags_polyTime hA hB₁ hBz hxs hxm hcs hcm) (resize_sign_polyTime hxs)
    (resize_mags_polyTime hxm hU) hxs hxm
    (eraseChain.gen_polyTime (PolyTime.const 1) hU (resize_sign_polyTime (hxs.comp f))
      (resize_mags_polyTime (hxm.comp f) (hU.comp f)) (PolyTime.const _)
      (canSeqPad.gen_polyTime (hxs.comp f) (hxm.comp f) (hU.comp f) (hπx.comp f))
      (hL.comp hU))
    (Congr.resizeSelf.gen_polyTime hB₁ hU hxs hxm)

@[fun_prop, blueprint "uni:ring-cert-mul-pad-one-gen-poly-time"
  (statement := /-- The generator `mulPadOne.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem mulPadOne.gen_polyTime (hL : PolyTime fun B : ℕ => A.mulOneGen B)
    (hB₁ : PolyTime B₁) (hBz : PolyTime Bz)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hπx : PolyTime πx) :
    PolyTime fun ξ => mulPadOne.gen A (Bz ξ) (x ξ) (πx ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have hU : PolyTime fun ξ => max (B₁ ξ) (Bz ξ) := by fun_prop
  have hcs : PolyTime fun ξ => (Interface.const (Bz ξ) 1 : Interface W (Bz ξ)).sign :=
    Interface.const_sign_polyTime (PolyTime.const _)
  have hcm : PolyTime fun ξ => (Interface.const (Bz ξ) 1 : Interface W (Bz ξ)).mags :=
    Interface.const_mags_polyTime hBz (PolyTime.const _)
  unfold mulPadOne.gen
  exact chainTwo.gen_polyTime (by fun_prop) hU hB₁
    (mulPad_sign_polyTime hA hB₁ hBz hxs hxm hcs hcm)
    (mulPad_mags_polyTime hA hB₁ hBz hxs hxm hcs hcm) (resize_sign_polyTime hxs)
    (resize_mags_polyTime hxm hU) hxs hxm
    (eraseChain.gen_polyTime (PolyTime.const 1) hU (resize_sign_polyTime (hxs.comp f))
      (resize_mags_polyTime (hxm.comp f) (hU.comp f)) (PolyTime.const _)
      (canSeqPad.gen_polyTime (hxs.comp f) (hxm.comp f) (hU.comp f) (hπx.comp f))
      (hL.comp hU))
    (Congr.resizeSelf.gen_polyTime hB₁ hU hxs hxm)

@[fun_prop, blueprint "uni:ring-cert-add-pad-neg-gen-poly-time"
  (statement := /-- The generator `addPadNeg.gen` is polynomial-time in its data (interface
    operands by their widths, sign bits and magnitude bits), relative to the certificates of the
    fields of the package that it uses. -/)]
theorem addPadNeg.gen_polyTime (hL : PolyTime fun B : ℕ => A.addNegGen B)
    (hB₁ : PolyTime B₁) (hBz : PolyTime Bz)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hπx : PolyTime πx) :
    PolyTime fun ξ => addPadNeg.gen A (Bz ξ) (x ξ) (πx ξ) := by
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have hU : PolyTime fun ξ => max (B₁ ξ) (B₁ ξ) := by fun_prop
  have hU1 : PolyTime fun ξ => max (B₁ ξ) (B₁ ξ) + 1 := by fun_prop
  have hcs : PolyTime fun ξ => (Interface.const (Bz ξ) 0 : Interface W (Bz ξ)).sign :=
    Interface.const_sign_polyTime (PolyTime.const _)
  have hcm : PolyTime fun ξ => (Interface.const (Bz ξ) 0 : Interface W (Bz ξ)).mags :=
    Interface.const_mags_polyTime hBz (PolyTime.const _)
  have hus : PolyTime fun ξ =>
      (Interface.const (max (B₁ ξ) (B₁ ξ) + 1) 0 :
        Interface W (max (B₁ ξ) (B₁ ξ) + 1)).sign :=
    Interface.const_sign_polyTime (PolyTime.const _)
  have hum : PolyTime fun ξ =>
      (Interface.const (max (B₁ ξ) (B₁ ξ) + 1) 0 :
        Interface W (max (B₁ ξ) (B₁ ξ) + 1)).mags :=
    Interface.const_mags_polyTime hU1 (PolyTime.const _)
  have hns : PolyTime fun ξ => (x ξ).neg.sign := by fun_prop
  have hnm : PolyTime fun ξ => (x ξ).neg.mags := by fun_prop
  unfold addPadNeg.gen
  exact chainTwo.gen_polyTime (by fun_prop) hU1 hBz
    (addPad_sign_polyTime hA hB₁ hB₁ hxs hxm hns hnm)
    (addPad_mags_polyTime hA hB₁ hB₁ hxs hxm hns hnm) hus hum hcs hcm
    (eraseChain.gen_polyTime (PolyTime.const 1) hU (resize_sign_polyTime (hxs.comp f))
      (resize_mags_polyTime (hxm.comp f) (hU.comp f)) (PolyTime.const _)
      (canSeqPad.gen_polyTime (hxs.comp f) (hxm.comp f) (hU.comp f) (hπx.comp f))
      (hL.comp hU))
    (Congr.resizeSelf.gen_polyTime hBz hU1 hcs hcm)

end Const

/-! ### The compiled ring axioms, for the constructed package -/

section Instance

open CertFO

variable [PolyTimeModPrims] [PolyTimeCRTData] [Inhabited W] [DecidableEq W]
  {a b d : α → FExpr W}

/-- The data of the certificates of the eight generators at `arithPackageGen`: the templates,
the padding laws, the canonicality laws, the encodings and the generators of canonicality. -/
@[blueprint "uni:ring-cert-arith-package-gen-ring-data"
  (statement := /-- For the constructed package: the templates, the padding-law generators of
    $\mathsf{Add}$ and $\mathsf{Mul}$, the encodings at depth $c$ and the generator of
    canonicality at depth $c$ are polynomial-time. -/)]
theorem arithPackageGen_ring_data (c : ℕ) :
    Congr.TemplatesPolyTime arithPackageGen.toArithPackage ∧
      (∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
        PolyTime fun ξ => arithPackageGen.addPaddingGen (Wd ξ) (U ξ) (h ξ)) ∧
      (∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
        PolyTime fun ξ => arithPackageGen.mulPaddingGen (Wd ξ) (U ξ) (h ξ)) ∧
      EncPolyTime
        (encNT arithPackageGen.toArithTemplates c : FExpr W → Σ B : ℕ, Interface W B) ∧
      (∀ {e : α → FExpr W}, PolyTime e →
        PolyTime fun ξ => Can.canGen arithPackageGen c (e ξ)) :=
  ⟨Congr.templatesPolyTime_arithPackageGen,
    fun hWd hU => arithPackageGen_addPaddingGen_polyTime hWd hU,
    fun hWd hU => arithPackageGen_mulPaddingGen_polyTime hWd hU,
    Order.encNT_arithPackageGen_polyTime c,
    fun he => Can.canGen_polyTime' Can.fieldsPolyTime_arithPackageGen
      (fun k => Order.encNT_arithPackageGen_polyTime k) c he⟩

/-- Certificate of `ringAddComm.gen` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:ring-add-comm-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and the
    data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow a+b=b+a$ at depth $c$ for the constructed package with law generators is a
    polynomial-time function of the first-order expressions. -/)]
theorem ringAddComm.gen_polyTime (c : ℕ) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => ringAddComm.gen arithPackageGen c (a ξ) (b ξ) := by
  obtain ⟨hT, hPA, hPM, hE, hG⟩ := arithPackageGen_ring_data (α := α) (W := W) c
  exact addPadComm.gen_polyTime arithPackageGen hT hPA (arithPackageGen_addCommGen_polyTime
    PolyTime.id') (hE.fst' ha) (hE.fst' hb) (hE.sign' ha) (hE.mags' ha) (hE.sign' hb) (hE.mags' hb)
    (hG ha) (hG hb)

/-- Certificate of `ringMulComm.gen` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:ring-mul-comm-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and the
    data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow a\cdot b=b\cdot a$ at depth $c$ for the constructed package with law generators
    is a polynomial-time function of the first-order expressions. -/)]
theorem ringMulComm.gen_polyTime (c : ℕ) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun ξ => ringMulComm.gen arithPackageGen c (a ξ) (b ξ) := by
  obtain ⟨hT, hPA, hPM, hE, hG⟩ := arithPackageGen_ring_data (α := α) (W := W) c
  exact mulPadComm.gen_polyTime arithPackageGen hT hPM (arithPackageGen_mulCommGen_polyTime
    PolyTime.id') (hE.fst' ha) (hE.fst' hb) (hE.sign' ha) (hE.mags' ha) (hE.sign' hb) (hE.mags' hb)
    (hG ha) (hG hb)

/-- Certificate of `ringAddAssoc.gen` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:ring-add-assoc-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and the
    data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow(a+b)+d=a+(b+d)$ at depth $c$ for the constructed package with law generators is a
    polynomial-time function of the first-order expressions. -/)]
theorem ringAddAssoc.gen_polyTime (c : ℕ) (ha : PolyTime a) (hb : PolyTime b) (hd : PolyTime d) :
    PolyTime fun ξ => ringAddAssoc.gen arithPackageGen c (a ξ) (b ξ) (d ξ) := by
  obtain ⟨hT, hPA, hPM, hE, hG⟩ := arithPackageGen_ring_data (α := α) (W := W) c
  exact addPadAssoc.gen_polyTime arithPackageGen hT hPA Can.fieldsPolyTime_arithPackageGen.1
    (arithPackageGen_addAssocGen_polyTime PolyTime.id') (hE.fst' ha) (hE.fst' hb) (hE.fst' hd)
    (hE.sign' ha) (hE.mags' ha) (hE.sign' hb) (hE.mags' hb) (hE.sign' hd) (hE.mags' hd) (hG ha) (hG
    hb) (hG hd)

/-- Certificate of `ringMulAssoc.gen` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:ring-mul-assoc-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and the
    data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow(a\cdot b)\cdot d=a\cdot(b\cdot d)$ at depth $c$ for the constructed package with
    law generators is a polynomial-time function of the first-order expressions. -/)]
theorem ringMulAssoc.gen_polyTime (c : ℕ) (ha : PolyTime a) (hb : PolyTime b) (hd : PolyTime d) :
    PolyTime fun ξ => ringMulAssoc.gen arithPackageGen c (a ξ) (b ξ) (d ξ) := by
  obtain ⟨hT, hPA, hPM, hE, hG⟩ := arithPackageGen_ring_data (α := α) (W := W) c
  exact mulPadAssoc.gen_polyTime arithPackageGen hT hPM Can.fieldsPolyTime_arithPackageGen.2.1
    (arithPackageGen_mulAssocGen_polyTime PolyTime.id') (hE.fst' ha) (hE.fst' hb) (hE.fst' hd)
    (hE.sign' ha) (hE.mags' ha) (hE.sign' hb) (hE.mags' hb) (hE.sign' hd) (hE.mags' hd) (hG ha) (hG
    hb) (hG hd)

/-- Certificate of `ringMulAdd.gen` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:ring-mul-add-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and the
    data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow a\cdot(b+d)=a\cdot b+a\cdot d$ at depth $c$ for the constructed package with law
    generators is a polynomial-time function of the first-order expressions. -/)]
theorem ringMulAdd.gen_polyTime (c : ℕ) (ha : PolyTime a) (hb : PolyTime b) (hd : PolyTime d) :
    PolyTime fun ξ => ringMulAdd.gen arithPackageGen c (a ξ) (b ξ) (d ξ) := by
  obtain ⟨hT, hPA, hPM, hE, hG⟩ := arithPackageGen_ring_data (α := α) (W := W) c
  exact mulPadAddPad.gen_polyTime arithPackageGen hT hPA hPM Can.fieldsPolyTime_arithPackageGen.1
    Can.fieldsPolyTime_arithPackageGen.2.1 (arithPackageGen_mulAddGen_polyTime PolyTime.id')
    (hE.fst' ha) (hE.fst' hb) (hE.fst' hd) (hE.sign' ha) (hE.mags' ha) (hE.sign' hb) (hE.mags' hb)
    (hE.sign' hd) (hE.mags' hd) (hG ha) (hG hb) (hG hd)

/-- Certificate of `ringAddZero.gen` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:ring-add-zero-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and the
    data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow a+\underline0=a$ at depth $c$ for the constructed package with law generators is
    a polynomial-time function of the first-order expressions. -/)]
theorem ringAddZero.gen_polyTime (c : ℕ) (ha : PolyTime a) :
    PolyTime fun ξ => ringAddZero.gen arithPackageGen c (a ξ) := by
  obtain ⟨hT, hPA, hPM, hE, hG⟩ := arithPackageGen_ring_data (α := α) (W := W) c
  exact addPadZero.gen_polyTime arithPackageGen hT (arithPackageGen_addZeroGen_polyTime
    PolyTime.id') (hE.fst' ha) (PolyTime.const _) (hE.sign' ha) (hE.mags' ha) (hG ha)

/-- Certificate of `ringMulOne.gen` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:ring-mul-one-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and the
    data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow a\cdot\underline1=a$ at depth $c$ for the constructed package with law generators
    is a polynomial-time function of the first-order expressions. -/)]
theorem ringMulOne.gen_polyTime (c : ℕ) (ha : PolyTime a) :
    PolyTime fun ξ => ringMulOne.gen arithPackageGen c (a ξ) := by
  obtain ⟨hT, hPA, hPM, hE, hG⟩ := arithPackageGen_ring_data (α := α) (W := W) c
  exact mulPadOne.gen_polyTime arithPackageGen hT (arithPackageGen_mulOneGen_polyTime
    PolyTime.id') (hE.fst' ha) (PolyTime.const _) (hE.sign' ha) (hE.mags' ha) (hG ha)

/-- Certificate of `ringAddNeg.gen` at `arithPackageGen`. -/
@[fun_prop, blueprint "uni:ring-add-neg-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and the
    data of the Chinese remaindering, for every constant $c$ the generator of the axiom
    $\Rightarrow a+(-a)=\underline0$ at depth $c$ for the constructed package with law generators
    is a polynomial-time function of the first-order expressions. -/)]
theorem ringAddNeg.gen_polyTime (c : ℕ) (ha : PolyTime a) :
    PolyTime fun ξ => ringAddNeg.gen arithPackageGen c (a ξ) := by
  obtain ⟨hT, hPA, hPM, hE, hG⟩ := arithPackageGen_ring_data (α := α) (W := W) c
  exact addPadNeg.gen_polyTime arithPackageGen hT (arithPackageGen_addNegGen_polyTime
    PolyTime.id') (hE.fst' ha) (PolyTime.const _) (hE.sign' ha) (hE.mags' ha) (hG ha)
end Instance

end Cert.Ring

end TC0SubExp
