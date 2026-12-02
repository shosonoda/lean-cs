import TC0SubExp.Uniform.Compile.Snoc
import TC0SubExp.Uniform.Compile.CongrCertD

/-!
# Certificates of the generators of the recurrences (stage U4, part Q4, `Snoc`)

The generators of `Snoc.lean`, in the form of `CongrCertC.lean` and `CongrCertD.lean`: a list of
interface operands is read by its three component lists (widths, sign bits, magnitude bits), an
operand by its width, sign bit and magnitude bits; the certificates are relative to the
certificates of the erased templates (`TemplatesPolyTime`), of the canonicality laws, of the
padding laws and of the recurrence laws of the package (one hypothesis per field), and of the
encodings (`EncPolyTime (encNT A.T k)`). The end statement discharges all of them for the
constructed package.
-/

namespace TC0SubExp

open Formula ArithImpl CertFO

namespace Cert

namespace Snoc

open Congr (TemplatesPolyTime)

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

/-! ### Tools -/

section Tools

variable {l : α → List (Σ B : ℕ, Interface W B)}

/-- The magnitude bits of the family of a list, padded to a common width. -/
@[blueprint "uni:snoc-list-resize-mags-poly-time"
  (statement := /-- The magnitude bits of the paddings to the width $U$ of the entries of a list
    are polynomial-time in the list of their magnitude bits and $U$. -/)]
theorem list_resize_mags_polyTime {U : α → ℕ}
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hU : PolyTime U) :
    PolyTime fun ξ =>
      List.ofFn fun t : Fin (l ξ).length => (resize ((l ξ).get t).2 (U ξ)).mags := by
  have hf : PolyTime fun p : α × List (Formula W) =>
      (List.range (U p.1)).map fun i => p.2.getD i Formula.bot :=
    PolyTime.map (PolyTime.getD (PolyTime.snd (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id') (PolyTime.const _)) (PolyTime.range (hU.comp
        (PolyTime.fst PolyTime.id')))
  refine (PolyTime.map (f := fun ξ ms => (List.range (U ξ)).map fun i => ms.getD i Formula.bot)
    hf h3).congr fun ξ => ?_
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [resize_mags]

/-- The sign bits of the family of a list, padded to a common width. -/
@[blueprint "uni:snoc-list-resize-signs-poly-time"
  (statement := /-- The sign bits of the paddings of the entries of a list are its sign
    bits. -/)]
theorem list_resize_signs_polyTime {U : α → ℕ}
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign) :
    PolyTime fun ξ => List.ofFn fun t : Fin (l ξ).length => (resize ((l ξ).get t).2 (U ξ)).sign :=
  Congr.list_signs_polyTime h2

/-- The three component lists of `l ++ [x]`. -/
@[blueprint "uni:snoc-list-snoc-poly-time"
  (statement := /-- The component lists of $l\mathbin{+\!+}[x]$ are polynomial-time if those of
    $l$ and the width and bits of $x$ are. -/)]
theorem list_snoc_polyTime {x : α → Σ B : ℕ, Interface W B}
    (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hx1 : PolyTime fun ξ => (x ξ).1)
    (hx2 : PolyTime fun ξ => (x ξ).2.sign) (hx3 : PolyTime fun ξ => (x ξ).2.mags) :
    (PolyTime fun ξ => (l ξ ++ [x ξ]).map Sigma.fst) ∧
      (PolyTime fun ξ => (l ξ ++ [x ξ]).map fun p => p.2.sign) ∧
      PolyTime fun ξ => (l ξ ++ [x ξ]).map fun p => p.2.mags := by
  refine ⟨?_, ?_, ?_⟩
  · exact (PolyTime.append h1 (PolyTime.cons hx1 (PolyTime.const []))).congr fun ξ => by simp
  · exact (PolyTime.append h2 (PolyTime.cons hx2 (PolyTime.const []))).congr fun ξ => by simp
  · exact (PolyTime.append h3 (PolyTime.cons hx3 (PolyTime.const []))).congr fun ξ => by simp

variable {A : ArithPackage}

/-- The bits of `Add(x, y)` for interfaces of two widths. -/
@[blueprint "uni:snoc-addpad-poly-time"
  (statement := /-- The sign bit and the magnitude bits of $\mathsf{Add}(x,y)$ for operands of
    two widths are polynomial-time in the widths and bits of $x,y$ (relative to the
    certificates of the templates). -/)]
theorem addPad_polyTime (hA : TemplatesPolyTime A) {B B' : α → ℕ}
    {x : (ξ : α) → Interface W (B ξ)} {y : (ξ : α) → Interface W (B' ξ)} (hB : PolyTime B)
    (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    (PolyTime fun ξ => (A.toArithTemplates.addPad (x ξ) (y ξ)).sign) ∧
      PolyTime fun ξ => (A.toArithTemplates.addPad (x ξ) (y ξ)).mags := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  exact ⟨Congr.addOf_sign_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B ξ) (B' ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW),
    Congr.addOf_mags_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B ξ) (B' ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)⟩

/-- The bits of `Mul(x, y)` for interfaces of two widths. -/
@[blueprint "uni:snoc-mulpad-poly-time"
  (statement := /-- The same for $\mathsf{Mul}(x,y)$. -/)]
theorem mulPad_polyTime (hA : TemplatesPolyTime A) {B B' : α → ℕ}
    {x : (ξ : α) → Interface W (B ξ)} {y : (ξ : α) → Interface W (B' ξ)} (hB : PolyTime B)
    (hB' : PolyTime B') (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    (PolyTime fun ξ => (A.toArithTemplates.mulPad (x ξ) (y ξ)).sign) ∧
      PolyTime fun ξ => (A.toArithTemplates.mulPad (x ξ) (y ξ)).mags := by
  have hW : PolyTime fun ξ => max (B ξ) (B' ξ) := by fun_prop
  exact ⟨Congr.mulOf_sign_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B ξ) (B' ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW),
    Congr.mulOf_mags_polyTime hA hW (resize_sign_polyTime (U := fun ξ => max (B ξ) (B' ξ))
    hxs) (resize_mags_polyTime hxm hW) (resize_sign_polyTime hys) (resize_mags_polyTime hym hW)⟩

variable {m U : α → ℕ} {XN : (ξ : α) → ℕ → Interface W (U ξ)}

/-- The bits of the erased `Sum` decoded at a family on numbers. -/
@[blueprint "uni:snoc-sume-poly-time"
  (statement := /-- The sign bit and the magnitude bits of $\mathsf{Sum}_{m,U}$ decoded at a
    family on numbers are polynomial-time in $m$, $U$ and the family (uncurried). -/)]
theorem sumE_polyTime (hA : TemplatesPolyTime A) (hm : PolyTime m) (hU : PolyTime U)
    (hs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hmags : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags) :
    (PolyTime fun ξ => (Congr.sumE A (m ξ) (U ξ) (XN ξ)).sign) ∧
      PolyTime fun ξ => (Congr.sumE A (m ξ) (U ξ) (XN ξ)).mags :=
  ⟨Congr.subst_sign_polyTime (θ := fun ξ => ArithImpl.decodeN (m ξ) (U ξ) (XN ξ) .bot)
    (hA.2.2.2.2.1.comp (PolyTime.prodMk hm hU)) (Congr.decodeN_pair_polyTime hm hU hs hmags),
    Congr.subst_mags_polyTime (θ := fun ξ => ArithImpl.decodeN (m ξ) (U ξ) (XN ξ) .bot)
    (hA.2.2.2.2.2.1.comp (PolyTime.prodMk hm hU)) (Congr.decodeN_pair_polyTime hm hU hs hmags)⟩

/-- The bits of the erased `Prod` decoded at a family on numbers. -/
@[blueprint "uni:snoc-prode-poly-time"
  (statement := /-- The same for $\mathsf{Prod}_{m,U}$. -/)]
theorem prodE_polyTime (hA : TemplatesPolyTime A) (hm : PolyTime m) (hU : PolyTime U)
    (hs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hmags : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags) :
    (PolyTime fun ξ => (Congr.prodE A (m ξ) (U ξ) (XN ξ)).sign) ∧
      PolyTime fun ξ => (Congr.prodE A (m ξ) (U ξ) (XN ξ)).mags :=
  ⟨Congr.subst_sign_polyTime (θ := fun ξ => ArithImpl.decodeN (m ξ) (U ξ) (XN ξ) .bot)
    (hA.2.2.2.2.2.2.1.comp (PolyTime.prodMk hm hU)) (Congr.decodeN_pair_polyTime hm hU hs hmags),
    Congr.subst_mags_polyTime (θ := fun ξ => ArithImpl.decodeN (m ξ) (U ξ) (XN ξ) .bot)
    (hA.2.2.2.2.2.2.2.comp (PolyTime.prodMk hm hU)) (Congr.decodeN_pair_polyTime hm hU hs hmags)⟩

end Tools

/-! ### Operands and the laws -/

section Ops

variable (A : ArithPackageGen) {l : α → List (Σ B : ℕ, Interface W B)}
  {τ : α → ℕ → PTK.Derivation W} {U : α → ℕ}

/-- Certificate of `padFam`. -/
@[blueprint "uni:snoc-pad-fam-poly-time"
  (statement := /-- The padded realizers of the canonicality of the entries of a list are
    polynomial-time in the components of the list, the width and the realizers (uncurried). -/)]
theorem padFam_polyTime (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hU : PolyTime U)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) :
    PolyTime fun p : α × ℕ => padFam (l p.1) (U p.1) (τ p.1) p.2 :=
  Congr.canSeqPad_fam_polyTime (xf := fun ξ t => ((l ξ).get t).2) hU
    (Congr.list_signs_polyTime h2) (Congr.list_mags_polyTime h3) hτ

/-- Certificate of `operandSumOf.gen`. -/
@[fun_prop, blueprint "uni:snoc-operand-sumof-gen-poly-time"
  (statement := /-- The generator of the canonicality of $\mathsf{Sum}$ at padded operands is
    polynomial-time, relative to the certificate of the canonicality law of $\mathsf{Sum}$. -/)]
theorem operandSumOf.gen_polyTime (hcan : PolyTime fun p : ℕ × ℕ => A.sumCanGen p.1 p.2)
    (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hU : PolyTime U)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) :
    PolyTime fun ξ => operandSumOf.gen A (l ξ) (U ξ) (τ ξ) := by
  unfold operandSumOf.gen
  exact ArithPackageGen.sumOfCan.gen_polyTime hcan (Congr.list_length_polyTime h1) hU
    (list_resize_signs_polyTime h2) (list_resize_mags_polyTime h3 hU)
    (padFam_polyTime h2 h3 hU hτ)

/-- Certificate of `operandProdOf.gen`. -/
@[fun_prop, blueprint "uni:snoc-operand-prodof-gen-poly-time"
  (statement := /-- The same for $\mathsf{Prod}$. -/)]
theorem operandProdOf.gen_polyTime (hcan : PolyTime fun p : ℕ × ℕ => A.prodCanGen p.1 p.2)
    (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hU : PolyTime U)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) :
    PolyTime fun ξ => operandProdOf.gen A (l ξ) (U ξ) (τ ξ) := by
  unfold operandProdOf.gen
  exact ArithPackageGen.prodOfCan.gen_polyTime hcan (Congr.list_length_polyTime h1) hU
    (list_resize_signs_polyTime h2) (list_resize_mags_polyTime h3 hU)
    (padFam_polyTime h2 h3 hU hτ)

variable [DecidableEq W] (hA : TemplatesPolyTime A.toArithPackage) {m : α → ℕ}
  {XN : (ξ : α) → ℕ → Interface W (U ξ)} {σ : α → ℕ → PTK.Derivation W}
include hA

/-- Certificate of `sumSucc.gen`. -/
@[fun_prop, blueprint "uni:snoc-sum-succ-gen-poly-time"
  (statement := /-- The generator of the recurrence of $\mathsf{Sum}$ as an equality formula
    is polynomial-time in $m$, $U$, the family on numbers and the realizers, relative to the
    certificates of the templates and of the recurrence law of $\mathsf{Sum}$. -/)]
theorem sumSucc.gen_polyTime (hsucc : PolyTime fun p : ℕ × ℕ => A.sumSuccGen p.1 p.2)
    (hm : PolyTime m) (hU : PolyTime U) (hs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hmags : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => sumSucc.gen A (m ξ) (U ξ) (XN ξ) (σ ξ) := by
  have hm1 : PolyTime fun ξ => m ξ + 1 := by fun_prop
  obtain ⟨hXs, hXm⟩ := sumE_polyTime hA hm1 hU hs hmags
  obtain ⟨hYs₀, hYm₀⟩ := sumE_polyTime hA hm hU hs hmags
  have hxs : PolyTime fun ξ => (XN ξ (m ξ)).sign := hs.comp (PolyTime.prodMk PolyTime.id' hm)
  have hxm : PolyTime fun ξ => (XN ξ (m ξ)).mags := hmags.comp (PolyTime.prodMk PolyTime.id' hm)
  obtain ⟨hYs, hYm⟩ := addPad_polyTime hA (B := fun ξ => U ξ + Nat.clog 2 (m ξ + 1))
    (by fun_prop) hU hYs₀ hYm₀ hxs hxm
  have hz : PolyTime fun ξ => (XN ξ 0).sign :=
    hs.comp (PolyTime.prodMk PolyTime.id' (PolyTime.const 0))
  have hπs := ArithImpl.eraseChain.gen_polyTime (xs := XN) hm1 hU hs hmags hz hσ
    (hsucc.comp (PolyTime.prodMk hm hU))
  unfold sumSucc.gen
  exact Congr.eqOfEqSeqsNil.gen_polyTime (by fun_prop) (by fun_prop) hXs hXm hYs hYm hπs

/-- Certificate of `prodSucc.gen`. -/
@[fun_prop, blueprint "uni:snoc-prod-succ-gen-poly-time"
  (statement := /-- The same for the recurrence of $\mathsf{Prod}$. -/)]
theorem prodSucc.gen_polyTime (hsucc : PolyTime fun p : ℕ × ℕ => A.prodSuccGen p.1 p.2)
    (hm : PolyTime m) (hU : PolyTime U) (hs : PolyTime fun p : α × ℕ => (XN p.1 p.2).sign)
    (hmags : PolyTime fun p : α × ℕ => (XN p.1 p.2).mags)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) :
    PolyTime fun ξ => prodSucc.gen A (m ξ) (U ξ) (XN ξ) (σ ξ) := by
  have hm1 : PolyTime fun ξ => m ξ + 1 := by fun_prop
  obtain ⟨hXs, hXm⟩ := prodE_polyTime hA hm1 hU hs hmags
  obtain ⟨hYs₀, hYm₀⟩ := prodE_polyTime hA hm hU hs hmags
  have hxs : PolyTime fun ξ => (XN ξ (m ξ)).sign := hs.comp (PolyTime.prodMk PolyTime.id' hm)
  have hxm : PolyTime fun ξ => (XN ξ (m ξ)).mags := hmags.comp (PolyTime.prodMk PolyTime.id' hm)
  obtain ⟨hYs, hYm⟩ := mulPad_polyTime hA (B := fun ξ => m ξ * U ξ + 1)
    (by fun_prop) hU hYs₀ hYm₀ hxs hxm
  have hz : PolyTime fun ξ => (XN ξ 0).sign :=
    hs.comp (PolyTime.prodMk PolyTime.id' (PolyTime.const 0))
  have hπs := ArithImpl.eraseChain.gen_polyTime (xs := XN) hm1 hU hs hmags hz hσ
    (hsucc.comp (PolyTime.prodMk hm hU))
  unfold prodSucc.gen
  exact Congr.eqOfEqSeqsNil.gen_polyTime (by fun_prop) (by fun_prop) hXs hXm hYs hYm hπs

end Ops

/-! ### The recurrences for lists -/

section Lists

variable [DecidableEq W] (A : ArithPackageGen) (hA : TemplatesPolyTime A.toArithPackage)
  {l : α → List (Σ B : ℕ, Interface W B)} {x : α → Σ B : ℕ, Interface W B}
  {τ : α → ℕ → PTK.Derivation W}
include hA

/-- Certificate of `sumSnoc.gen`. -/
@[fun_prop, blueprint "uni:snoc-sum-snoc-gen-poly-time"
  (statement := /-- The generator of the recurrence of $\sum$ for lists of operands is
    polynomial-time in the components of the list and of the new operand and in the realizers
    at the positions, relative to the certificates of the templates and of the canonicality,
    padding and recurrence laws of the package. -/)]
theorem sumSnoc.gen_polyTime (hcan : PolyTime fun p : ℕ × ℕ => A.sumCanGen p.1 p.2)
    (hsucc : PolyTime fun p : ℕ × ℕ => A.sumSuccGen p.1 p.2)
    (hpadA : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hpadS : ∀ {m Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime m → PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.sumPaddingGen (m ξ) (Wd ξ) (U ξ) (h ξ))
    (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hx1 : PolyTime fun ξ => (x ξ).1)
    (hx2 : PolyTime fun ξ => (x ξ).2.sign) (hx3 : PolyTime fun ξ => (x ξ).2.mags)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) :
    PolyTime fun ξ => sumSnoc.gen A (l ξ) (x ξ) (τ ξ) := by
  obtain ⟨hL1, hL2, hL3⟩ := list_snoc_polyTime h1 h2 h3 hx1 hx2 hx3
  have hm := Congr.list_length_polyTime h1
  have hmL := Congr.list_length_polyTime hL1
  have hU := Congr.list_maxWidth_polyTime hL1
  have hW := Congr.list_maxWidth_polyTime h1
  have hxs := Congr.list_signs_polyTime h2
  have hxm := Congr.list_mags_polyTime h3
  have hxsL := Congr.list_signs_polyTime hL2
  have hxmL := Congr.list_mags_polyTime hL3
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  /-- The three equality formulas: the long sum, and the two sides of the congruence. -/
  have hXs := Congr.sumOf_sign_polyTime (x := fun ξ t => ((l ξ ++ [x ξ]).get t).2) hA hmL hU
    hxsL hxmL
  have hXm := Congr.sumOf_mags_polyTime (x := fun ξ t => ((l ξ ++ [x ξ]).get t).2) hA hmL hU
    hxsL hxmL
  have hS₁s := Congr.sumOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hS₁m := Congr.sumOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hS₀s := Congr.sumOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hS₀m := Congr.sumOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hrs : PolyTime fun ξ => (resize (x ξ).2 (maxWidth (l ξ ++ [x ξ]))).sign :=
    resize_sign_polyTime hx2
  have hrm : PolyTime fun ξ => (resize (x ξ).2 (maxWidth (l ξ ++ [x ξ]))).mags :=
    resize_mags_polyTime hx3 hU
  obtain ⟨hYs, hYm⟩ := addPad_polyTime hA
    (B := fun ξ => maxWidth (l ξ ++ [x ξ]) + Nat.clog 2 ((l ξ).length + 1)) (by fun_prop) hU
    hS₁s hS₁m hrs hrm
  obtain ⟨hZs, hZm⟩ := addPad_polyTime hA
    (B := fun ξ => maxWidth (l ξ) + Nat.clog 2 ((l ξ).length + 1)) (by fun_prop) hx1
    hS₀s hS₀m hx2 hx3
  /-- The law, then the symmetric congruence and the transitivity. -/
  have hπ₁ := sumSucc.gen_polyTime A hA
    (XN := fun ξ => famR (fun t : Fin (l ξ ++ [x ξ]).length => ((l ξ ++ [x ξ]).get t).2)
      (maxWidth (l ξ ++ [x ξ])))
    (σ := fun ξ => padFam (l ξ ++ [x ξ]) (maxWidth (l ξ ++ [x ξ])) (τ ξ)) hsucc hm hU
    (famR_sign_polyTime (xs := fun ξ t => ((l ξ ++ [x ξ]).get t).2) hxsL f n)
    (famR_mags_polyTime (xs := fun ξ t => ((l ξ ++ [x ξ]).get t).2) hxmL f (hU.comp f) n)
    (padFam_polyTime hL2 hL3 hU hτ)
  have hτx : PolyTime fun ξ => τ ξ (l ξ).length := hτ.comp (PolyTime.prodMk PolyTime.id' hm)
  have hc := Congr.addPadCongr.gen_polyTime A hA hpadA (by fun_prop) hx1 (by fun_prop) hU
    hS₀s hS₀m hx2 hx3 hS₁s hS₁m hrs hrm (PolyTime.const [])
    (operandSumOf.gen_polyTime A hcan h1 h2 h3 hW hτ) hτx
    (operandSumOf.gen_polyTime A hcan h1 h2 h3 hU hτ) (PTK.canSeqPad.gen_polyTime hx2 hx3 hU hτx)
    (Congr.sumListResize.gen_polyTime (hWU := fun ξ => maxWidth_le_snoc (l ξ) (x ξ)) A hA hpadS
      h1 h2 h3 hU hτ)
    (Congr.resizeSelf.gen_polyTime hx1 hU hx2 hx3)
  have hπ₂ := Congr.symmOf.gen_polyTime (by fun_prop) (by fun_prop) hZs hZm hYs hYm
    (PolyTime.const []) hc
  unfold sumSnoc.gen
  exact Congr.transOf.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) hXs hXm hYs hYm
    hZs hZm (PolyTime.const []) hπ₁ hπ₂

/-- Certificate of `prodSnoc.gen`. -/
@[fun_prop, blueprint "uni:snoc-prod-snoc-gen-poly-time"
  (statement := /-- The same for the recurrence of $\prod$. -/)]
theorem prodSnoc.gen_polyTime (hcan : PolyTime fun p : ℕ × ℕ => A.prodCanGen p.1 p.2)
    (hsucc : PolyTime fun p : ℕ × ℕ => A.prodSuccGen p.1 p.2)
    (hpadA : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hpadS : ∀ {m Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime m → PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.prodPaddingGen (m ξ) (Wd ξ) (U ξ) (h ξ))
    (h1 : PolyTime fun ξ => (l ξ).map Sigma.fst)
    (h2 : PolyTime fun ξ => (l ξ).map fun p => p.2.sign)
    (h3 : PolyTime fun ξ => (l ξ).map fun p => p.2.mags) (hx1 : PolyTime fun ξ => (x ξ).1)
    (hx2 : PolyTime fun ξ => (x ξ).2.sign) (hx3 : PolyTime fun ξ => (x ξ).2.mags)
    (hτ : PolyTime fun p : α × ℕ => τ p.1 p.2) :
    PolyTime fun ξ => prodSnoc.gen A (l ξ) (x ξ) (τ ξ) := by
  obtain ⟨hL1, hL2, hL3⟩ := list_snoc_polyTime h1 h2 h3 hx1 hx2 hx3
  have hm := Congr.list_length_polyTime h1
  have hmL := Congr.list_length_polyTime hL1
  have hU := Congr.list_maxWidth_polyTime hL1
  have hW := Congr.list_maxWidth_polyTime h1
  have hxs := Congr.list_signs_polyTime h2
  have hxm := Congr.list_mags_polyTime h3
  have hxsL := Congr.list_signs_polyTime hL2
  have hxmL := Congr.list_mags_polyTime hL3
  have f : PolyTime fun p : α × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : α × ℕ => p.2 := PolyTime.snd PolyTime.id'
  /-- The three equality formulas: the long sum, and the two sides of the congruence. -/
  have hXs := Congr.prodOf_sign_polyTime (x := fun ξ t => ((l ξ ++ [x ξ]).get t).2) hA hmL hU
    hxsL hxmL
  have hXm := Congr.prodOf_mags_polyTime (x := fun ξ t => ((l ξ ++ [x ξ]).get t).2) hA hmL hU
    hxsL hxmL
  have hS₁s := Congr.prodOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hS₁m := Congr.prodOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hU hxs hxm
  have hS₀s := Congr.prodOf_sign_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hS₀m := Congr.prodOf_mags_polyTime (x := fun ξ t => ((l ξ).get t).2) hA hm hW hxs hxm
  have hrs : PolyTime fun ξ => (resize (x ξ).2 (maxWidth (l ξ ++ [x ξ]))).sign :=
    resize_sign_polyTime hx2
  have hrm : PolyTime fun ξ => (resize (x ξ).2 (maxWidth (l ξ ++ [x ξ]))).mags :=
    resize_mags_polyTime hx3 hU
  obtain ⟨hYs, hYm⟩ := mulPad_polyTime hA
    (B := fun ξ => (l ξ).length * maxWidth (l ξ ++ [x ξ]) + 1) (by fun_prop) hU
    hS₁s hS₁m hrs hrm
  obtain ⟨hZs, hZm⟩ := mulPad_polyTime hA
    (B := fun ξ => (l ξ).length * maxWidth (l ξ) + 1) (by fun_prop) hx1
    hS₀s hS₀m hx2 hx3
  /-- The law, then the symmetric congruence and the transitivity. -/
  have hπ₁ := prodSucc.gen_polyTime A hA
    (XN := fun ξ => famR (fun t : Fin (l ξ ++ [x ξ]).length => ((l ξ ++ [x ξ]).get t).2)
      (maxWidth (l ξ ++ [x ξ])))
    (σ := fun ξ => padFam (l ξ ++ [x ξ]) (maxWidth (l ξ ++ [x ξ])) (τ ξ)) hsucc hm hU
    (famR_sign_polyTime (xs := fun ξ t => ((l ξ ++ [x ξ]).get t).2) hxsL f n)
    (famR_mags_polyTime (xs := fun ξ t => ((l ξ ++ [x ξ]).get t).2) hxmL f (hU.comp f) n)
    (padFam_polyTime hL2 hL3 hU hτ)
  have hτx : PolyTime fun ξ => τ ξ (l ξ).length := hτ.comp (PolyTime.prodMk PolyTime.id' hm)
  have hc := Congr.mulPadCongr.gen_polyTime A hA hpadA (by fun_prop) hx1 (by fun_prop) hU
    hS₀s hS₀m hx2 hx3 hS₁s hS₁m hrs hrm (PolyTime.const [])
    (operandProdOf.gen_polyTime A hcan h1 h2 h3 hW hτ) hτx
    (operandProdOf.gen_polyTime A hcan h1 h2 h3 hU hτ) (PTK.canSeqPad.gen_polyTime hx2 hx3 hU hτx)
    (Congr.prodListResize.gen_polyTime (hWU := fun ξ => maxWidth_le_snoc (l ξ) (x ξ)) A hA hpadS
      h1 h2 h3 hU hτ)
    (Congr.resizeSelf.gen_polyTime hx1 hU hx2 hx3)
  have hπ₂ := Congr.symmOf.gen_polyTime (by fun_prop) (by fun_prop) hZs hZm hYs hYm
    (PolyTime.const []) hc
  unfold prodSnoc.gen
  exact Congr.transOf.gen_polyTime (by fun_prop) (by fun_prop) (by fun_prop) hXs hXm hYs hYm
    hZs hZm (PolyTime.const []) hπ₁ hπ₂

end Lists

/-! ### The generators of the compiled axioms -/

section Gen

variable [DecidableEq W] [PolyTimeCRTData] [Inhabited W] (A : ArithPackageGen)
  (hA : TemplatesPolyTime A.toArithPackage) (hF : Can.FieldsPolyTime A)
  (hE : ∀ k, EncPolyTime (encNT A.toArithTemplates k : FExpr W → Σ B : ℕ, Interface W B))
include hA hF hE

/-- **Certificate of the generator of the compiled recurrence of `∑`.** -/
@[fun_prop, blueprint "uni:snoc-sum-gen-poly-time"
  (statement := /-- The generator of the compiled axiom $\Rightarrow\sum(\mathbf e,e)=
    \sum\mathbf e+e$ is polynomial-time in the list $\mathbf e$ and the expression $e$, relative
    to the certificates of the templates, of the canonicality, padding and recurrence laws of
    the package and of its encodings. -/)]
theorem snocSum.gen_polyTime (hsucc : PolyTime fun p : ℕ × ℕ => A.sumSuccGen p.1 p.2)
    (hpadA : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.addPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hpadS : ∀ {m Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime m → PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.sumPaddingGen (m ξ) (Wd ξ) (U ξ) (h ξ))
    (c : ℕ) {es : α → List (FExpr W)} {e : α → FExpr W} (hes : PolyTime es) (he : PolyTime e) :
    PolyTime fun ξ => snocSum.gen A c (es ξ) (e ξ) := by
  obtain ⟨h1, h2, h3⟩ := Congr.encList_polyTime (hE c) hes
  unfold snocSum.gen
  exact sumSnoc.gen_polyTime A hA hF.2.2.1 hsucc hpadA hpadS h1 h2 h3 ((hE c).fst' he)
    ((hE c).sign' he) ((hE c).mags' he)
    (Congr.canGen_getD_polyTime A hE hF c (es := fun ξ => es ξ ++ [e ξ]) (by fun_prop))

/-- **Certificate of the generator of the compiled recurrence of `∏`.** -/
@[fun_prop, blueprint "uni:snoc-prod-gen-poly-time"
  (statement := /-- The same for the compiled axiom $\Rightarrow\prod(\mathbf e,e)=
    \prod\mathbf e\cdot e$. -/)]
theorem snocProd.gen_polyTime (hsucc : PolyTime fun p : ℕ × ℕ => A.prodSuccGen p.1 p.2)
    (hpadM : ∀ {Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.mulPaddingGen (Wd ξ) (U ξ) (h ξ))
    (hpadP : ∀ {m Wd U : α → ℕ} {h : ∀ ξ, Wd ξ ≤ U ξ}, PolyTime m → PolyTime Wd → PolyTime U →
      PolyTime fun ξ => A.prodPaddingGen (m ξ) (Wd ξ) (U ξ) (h ξ))
    (c : ℕ) {es : α → List (FExpr W)} {e : α → FExpr W} (hes : PolyTime es) (he : PolyTime e) :
    PolyTime fun ξ => snocProd.gen A c (es ξ) (e ξ) := by
  obtain ⟨h1, h2, h3⟩ := Congr.encList_polyTime (hE c) hes
  unfold snocProd.gen
  exact prodSnoc.gen_polyTime A hA hF.2.2.2 hsucc hpadM hpadP h1 h2 h3 ((hE c).fst' he)
    ((hE c).sign' he) ((hE c).mags' he)
    (Congr.canGen_getD_polyTime A hE hF c (es := fun ξ => es ξ ++ [e ξ]) (by fun_prop))

end Gen

/-! ### The end certificate -/

open ArithImpl in
/-- **The generators of the two compiled recurrences at the constructed package are
polynomial-time** (all relative hypotheses discharged). -/
@[blueprint "uni:snoc-gen-arith-package-poly-time"
  (statement := /-- For the constructed package with law generators and every $c$, the
    generators of the compiled recurrences of $\sum$ and $\prod$ are polynomial-time in their
    first-order data (a list of expressions and an expression), in every model for first-order
    certificates with the modular primitives and the data of the Chinese remaindering. -/)]
theorem snocGen_arithPackageGen_polyTime [PolyTimeCRTData] [Inhabited W] [DecidableEq W]
    [PolyTimeModPrims] (c : ℕ) {es : α → List (FExpr W)} {e : α → FExpr W} (hes : PolyTime es)
    (he : PolyTime e) :
    (PolyTime fun ξ => snocSum.gen arithPackageGen c (es ξ) (e ξ)) ∧
      PolyTime fun ξ => snocProd.gen arithPackageGen c (es ξ) (e ξ) := by
  have hE : ∀ k, EncPolyTime (encNT arithPackageGen.toArithTemplates k :
      FExpr W → Σ B : ℕ, Interface W B) := fun k => by
    rw [arithPackageGen_templates, ← tpl_eq]
    exact encNT_tpl_polyTime k
  have f : PolyTime fun p : ℕ × ℕ => p.1 := PolyTime.fst PolyTime.id'
  have n : PolyTime fun p : ℕ × ℕ => p.2 := PolyTime.snd PolyTime.id'
  exact ⟨snocSum.gen_polyTime arithPackageGen Congr.templatesPolyTime_arithPackageGen
    Can.fieldsPolyTime_arithPackageGen hE (arithPackageGen_sumSuccGen_polyTime f n)
    (fun hW hU => arithPackageGen_addPaddingGen_polyTime hW hU)
    (fun hm hW hU => arithPackageGen_sumPaddingGen_polyTime hm hW hU) c hes he,
    snocProd.gen_polyTime arithPackageGen Congr.templatesPolyTime_arithPackageGen
    Can.fieldsPolyTime_arithPackageGen hE (arithPackageGen_prodSuccGen_polyTime f n)
    (fun hW hU => arithPackageGen_mulPaddingGen_polyTime hW hU)
    (fun hm hW hU => arithPackageGen_prodPaddingGen_polyTime hm hW hU) c hes he⟩

end Snoc

end Cert

end TC0SubExp
