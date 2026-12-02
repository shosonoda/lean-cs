import TC0SubExp.Uniform.Arith.MulLaws
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Arith.AddLawsUnsignedCert
import TC0SubExp.Uniform.Arith.AddLawsSignedCert
import TC0SubExp.Uniform.Arith.AddLawsCert
import TC0SubExp.Uniform.Arith.SumLawsUnsignedCert
import TC0SubExp.Uniform.Arith.SumLawsCert
import TC0SubExp.Uniform.Arith.MulLawsListCert
import TC0SubExp.Uniform.Arith.MulLawsUnsignedCert
import TC0SubExp.Uniform.Arith.MulLawsRingCert
import TC0SubExp.Uniform.Arith.MulLawsSignedCert

/-!
# Certificates of the generators of `Arith/MulLaws.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/MulLaws.lean`, in its order, with the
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

/-- Certificate of `mulPkg_interface_eqSeqs_symm.gen`: polynomial time in the model of the context,
as a function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulpkg-interface-eqseqs-symm-gen-poly-time"
  (statement := /-- The generator of `mulPkg\_interface\_eqSeqs\_symm` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem mulPkg_interface_eqSeqs_symm.gen_polyTime {B B' : α → ℕ} {w : (ξ : α) → Interface U (B ξ)}
    {w' : (ξ : α) → Interface U (B' ξ)} {π₁ : α → List (Derivation U)} (_hB : PolyTime B)
    (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulPkg_interface_eqSeqs_symm.gen U (B ξ) (B' ξ) (w ξ) (w' ξ) (π₁ ξ)) := by
  bitseq_cert2 [mulPkg_interface_eqSeqs_symm.gen, mulPkg_interface_eqSeqs_symm.pack]

/-- Certificate of `mulPkg_magSeq_high.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulpkg-magseq-high-gen-poly-time"
  (statement := /-- The generator of `mulPkg\_magSeq\_high` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulPkg_magSeq_high.gen_polyTime {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)} {a n : α → ℕ}
    (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_ha : PolyTime a) (_hn : PolyTime n) :
    PolyTime (fun ξ => mulPkg_magSeq_high.gen U (B ξ) (x ξ) (a ξ) (n ξ)) := by
  bitseq_cert2 [mulPkg_magSeq_high.gen, mulPkg_magSeq_high.pack]

omit [PolyTimeFormulaModel] in
/-- The generator of `mulPkg_or_mags` with the disjunction left over `List.range` instead of
`List.finRange` (the bits of `w` read by `magSeq`), for its certificate. -/
theorem mulPkg_or_mags.gen_eq {V : Type} [DecidableEq V] (B B' : ℕ) (w : Interface V B)
    (w' : Interface V B') (n : ℕ) (π₁ : List (Derivation V)) :
    mulPkg_or_mags.gen V B B' w w' n π₁ =
      (List.range B).flatMap (fun i => cutAppendLe.gen (magSeq w' i) [magSeq w i] [] []
        [Formula.or w'.mags] (((π₁.drop (2 * i)).take 2).headD []) (magSeq_or.gen V B' w' i)) ++
      [[Formula.or w.mags] ⟹ [Formula.or w'.mags]] := by
  simp only [mulPkg_or_mags.gen, mulPkg_or_mags.pack]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext i
  have h := Interface.mag_eq_magSeq w i i.isLt
  simp only [Fin.eta] at h
  simp [h]

/-- Certificate of `mulPkg_or_mags.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulpkg-or-mags-gen-poly-time"
  (statement := /-- The generator of `mulPkg\_or\_mags` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulPkg_or_mags.gen_polyTime {B B' : α → ℕ} {w : (ξ : α) → Interface U (B ξ)}
    {w' : (ξ : α) → Interface U (B' ξ)} {n : α → ℕ} {π₁ : α → List (Derivation U)} (hB : PolyTime B)
    (hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (hw_mags : PolyTime fun ξ => (w ξ).mags) (hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hn : PolyTime n) (hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulPkg_or_mags.gen U (B ξ) (B' ξ) (w ξ) (w' ξ) (n ξ) (π₁ ξ)) := by
  simp only [mulPkg_or_mags.gen_eq]
  fun_prop

/-- Certificate of `mulPkg_or_mags_iff.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulpkg-or-mags-iff-gen-poly-time"
  (statement := /-- The generator of `mulPkg\_or\_mags\_iff` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulPkg_or_mags_iff.gen_polyTime {B B' : α → ℕ} {w : (ξ : α) → Interface U (B ξ)}
    {w' : (ξ : α) → Interface U (B' ξ)} {n : α → ℕ} {π₁ : α → List (Derivation U)}
    (_hB : PolyTime B) (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulPkg_or_mags_iff.gen U (B ξ) (B' ξ) (w ξ) (w' ξ) (n ξ) (π₁ ξ)) := by
  bitseq_cert2 [mulPkg_or_mags_iff.gen, mulPkg_or_mags_iff.pack]

/-- Certificate of `mulPkg_magSeq_zero_of_or.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulpkg-magseq-zero-of-or-gen-poly-time"
  (statement := /-- The generator of `mulPkg\_magSeq\_zero\_of\_or` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem mulPkg_magSeq_zero_of_or.gen_polyTime {B : α → ℕ} {w : (ξ : α) → Interface U (B ξ)}
    {a n : α → ℕ} {π₁ : α → Derivation U} (_hB : PolyTime B)
    (_hw_sign : PolyTime fun ξ => (w ξ).sign) (_hw_mags : PolyTime fun ξ => (w ξ).mags)
    (_ha : PolyTime a) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulPkg_magSeq_zero_of_or.gen U (B ξ) (w ξ) (a ξ) (n ξ) (π₁ ξ)) := by
  bitseq_cert2 [mulPkg_magSeq_zero_of_or.gen, mulPkg_magSeq_zero_of_or.pack]

omit [PolyTimeFormulaModel] in
/-- The generator of `mulPkg_or_mags_zero` over `List.range` instead of `List.finRange`, for its
certificate. -/
theorem mulPkg_or_mags_zero.gen_eq {V : Type} [DecidableEq V] (B : ℕ) (w : Interface V B)
    (n : ℕ) (π₁ : List (Derivation V)) :
    mulPkg_or_mags_zero.gen V B w n π₁ =
      (List.range B).flatMap (fun i => (π₁.drop i).headD []) ++ [[Formula.or w.mags] ⟹ []] := by
  simp only [mulPkg_or_mags_zero.gen, mulPkg_or_mags_zero.pack]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp

/-- Certificate of `mulPkg_or_mags_zero.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulpkg-or-mags-zero-gen-poly-time"
  (statement := /-- The generator of `mulPkg\_or\_mags\_zero` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulPkg_or_mags_zero.gen_polyTime {B : α → ℕ} {w : (ξ : α) → Interface U (B ξ)} {n : α → ℕ}
    {π₁ : α → List (Derivation U)} (hB : PolyTime B) (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (hw_mags : PolyTime fun ξ => (w ξ).mags) (_hn : PolyTime n) (hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulPkg_or_mags_zero.gen U (B ξ) (w ξ) (n ξ) (π₁ ξ)) := by
  simp only [mulPkg_or_mags_zero.gen_eq]
  fun_prop

/-- Certificate of `mulI_comm.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muli-comm-gen-poly-time"
  (statement := /-- The generator of `mulI\_comm` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulI_comm.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) :
    PolyTime (fun ξ => mulI_comm.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ)) := by
  bitseq_cert2 [mulI_comm.gen, mulI_comm.pack]

-- NONE: mulCommLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `mulAssoc_mag.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulassoc-mag-gen-poly-time"
  (statement := /-- The generator of `mulAssoc\_mag` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulAssoc_mag.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {z : (ξ : α) → Interface U (B ξ)} (_hB : PolyTime B)
    (_hx_sign : PolyTime fun ξ => (x ξ).sign) (_hx_mags : PolyTime fun ξ => (x ξ).mags)
    (_hy_sign : PolyTime fun ξ => (y ξ).sign) (_hy_mags : PolyTime fun ξ => (y ξ).mags)
    (_hz_sign : PolyTime fun ξ => (z ξ).sign) (_hz_mags : PolyTime fun ξ => (z ξ).mags) :
    PolyTime (fun ξ => mulAssoc_mag.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (z ξ)) := by
  bitseq_cert2 [mulAssoc_mag.gen, mulAssoc_mag.pack]

omit [PolyTimeFormulaModel] [HasCode α] [HasCode U] [DecidableEq U] in
/-- A list of a function of the position, as a map over a range. -/
private theorem ofFn_val_eq_map_range {β : Type} (n : ℕ) (f : ℕ → β) :
    List.ofFn (fun i : Fin n => f i) = (List.range n).map f := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl

omit [DecidableEq U] in
/-- A step from an abstract law in seven atoms, substituted by a vector of polynomial-time
formulas (`fun_prop` does not split the vector itself). -/
@[fun_prop] private theorem stepOfAbstract_vec7_polyTime (τ : TautFam) (La : Law (Fin 7))
    {a b c d e f g : α → Formula U} {πs : α → List (Derivation U)} (ha : PolyTime a)
    (hb : PolyTime b) (hc : PolyTime c) (hd : PolyTime d) (he : PolyTime e) (hf : PolyTime f)
    (hg : PolyTime g) (hπ : PolyTime πs) :
    PolyTime (fun ξ => stepOfAbstract.gen τ La ![a ξ, b ξ, c ξ, d ξ, e ξ, f ξ, g ξ] (πs ξ)) := by
  refine stepOfAbstract.gen_polyTime τ La (fun v => ?_) hπ
  fin_cases v <;> simpa

/-- Certificate of `mulAssoc_sign.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulassoc-sign-gen-poly-time"
  (statement := /-- The generator of `mulAssoc\_sign` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulAssoc_sign.gen_polyTime (τ : TautFam) {B : α → ℕ} {hs : α → List (Sequent U)}
    {x : (ξ : α) → Interface U (B ξ)} {y : (ξ : α) → Interface U (B ξ)}
    {z : (ξ : α) → Interface U (B ξ)} {π₁ : α → List (Derivation U)} (hB : PolyTime B)
    (hhs : PolyTime hs) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hy_sign : PolyTime fun ξ => (y ξ).sign)
    (hy_mags : PolyTime fun ξ => (y ξ).mags) (hz_sign : PolyTime fun ξ => (z ξ).sign)
    (hz_mags : PolyTime fun ξ => (z ξ).mags) (hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulAssoc_sign.gen τ (carryRecGen τ) U (B ξ) (hs ξ) (x ξ) (y ξ) (z ξ) (π₁ ξ))
      := by
  simp only [mulAssoc_sign.gen, mulAssoc_sign.pack, ofFn_val_eq_map_range]
  /- The two products are made opaque, with the facts on their sign and magnitude bits. -/
  have hB2 : PolyTime fun ξ => 2 * B ξ := by fun_prop
  have h1s : PolyTime fun ξ => (mulI (x ξ) (y ξ)).sign := by fun_prop
  have h1m : PolyTime fun ξ => (mulI (x ξ) (y ξ)).mags := by fun_prop
  have h2s : PolyTime fun ξ => (mulI (y ξ) (z ξ)).sign := by fun_prop
  have h2m : PolyTime fun ξ => (mulI (y ξ) (z ξ)).mags := by fun_prop
  obtain ⟨m₁, e₁⟩ : ∃ m : (ξ : α) → Interface U (2 * B ξ), m = fun ξ => mulI (x ξ) (y ξ) :=
    ⟨_, rfl⟩
  obtain ⟨m₂, e₂⟩ : ∃ m : (ξ : α) → Interface U (2 * B ξ), m = fun ξ => mulI (y ξ) (z ξ) :=
    ⟨_, rfl⟩
  have f₁ : ∀ ξ, mulI (x ξ) (y ξ) = m₁ ξ := fun ξ => by rw [e₁]
  have f₂ : ∀ ξ, mulI (y ξ) (z ξ) = m₂ ξ := fun ξ => by rw [e₂]
  simp only [f₁, f₂] at h1s h1m h2s h2m ⊢
  clear f₁ f₂ e₁ e₂
  fun_prop

/-- Certificate of `mulI_assoc.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muli-assoc-gen-poly-time"
  (statement := /-- The generator of `mulI\_assoc` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulI_assoc.gen_polyTime (τ : TautFam) {B : α → ℕ} {hs : α → List (Sequent U)}
    {x : (ξ : α) → Interface U (B ξ)} {y : (ξ : α) → Interface U (B ξ)}
    {z : (ξ : α) → Interface U (B ξ)} (_hB : PolyTime B) (_hhs : PolyTime hs)
    (_hx_sign : PolyTime fun ξ => (x ξ).sign) (_hx_mags : PolyTime fun ξ => (x ξ).mags)
    (_hy_sign : PolyTime fun ξ => (y ξ).sign) (_hy_mags : PolyTime fun ξ => (y ξ).mags)
    (_hz_sign : PolyTime fun ξ => (z ξ).sign) (_hz_mags : PolyTime fun ξ => (z ξ).mags) :
    PolyTime (fun ξ => mulI_assoc.gen τ (carryRecGen τ) U (B ξ) (hs ξ) (x ξ) (y ξ) (z ξ)) := by
  bitseq_cert2 [mulI_assoc.gen, mulI_assoc.pack]

-- NONE: mulAssocLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `mulAdd_half.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muladd-half-gen-poly-time"
  (statement := /-- The generator of `mulAdd\_half` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulAdd_half.gen_polyTime (τ : TautFam) {B : α → ℕ} {X L U₀ T W Y Z : α → BitSeq U}
    {m : α → ℕ} {π₁ π₂ π₃ : α → List (Derivation U)} (_hB : PolyTime B)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hL : PolyTime fun p : α × ℕ => L p.1 p.2)
    (_hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2) (_hT : PolyTime fun p : α × ℕ => T p.1 p.2)
    (_hW : PolyTime fun p : α × ℕ => W p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2) (_hm : PolyTime m) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) (_hπ₃ : PolyTime π₃) :
    PolyTime
      (fun ξ => mulAdd_half.gen τ (carryRecGen τ) U (B ξ) (X ξ) (L ξ) (U₀ ξ) (T ξ) (W ξ) (Y ξ)
        (Z ξ) (m ξ) (π₁ ξ) (π₂ ξ) (π₃ ξ)) := by
  bitseq_cert2 [mulAdd_half.gen, mulAdd_half.pack]

/-- Certificate of `mulAdd_core.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muladd-core-gen-poly-time"
  (statement := /-- The generator of `mulAdd\_core` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulAdd_core.gen_polyTime (τ : TautFam) {B : α → ℕ}
    {X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn : α → BitSeq U} {m : α → ℕ}
    {π₁ π₂ π₃ π₄ : α → List (Derivation U)} (_hB : PolyTime B)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hLp : PolyTime fun p : α × ℕ => Lp p.1 p.2)
    (_hLn : PolyTime fun p : α × ℕ => Ln p.1 p.2) (_hUp : PolyTime fun p : α × ℕ => Up p.1 p.2)
    (_hUn : PolyTime fun p : α × ℕ => Un p.1 p.2) (_hTp : PolyTime fun p : α × ℕ => Tp p.1 p.2)
    (_hTn : PolyTime fun p : α × ℕ => Tn p.1 p.2) (_hWp : PolyTime fun p : α × ℕ => Wp p.1 p.2)
    (_hWn : PolyTime fun p : α × ℕ => Wn p.1 p.2) (_hYp : PolyTime fun p : α × ℕ => Yp p.1 p.2)
    (_hYn : PolyTime fun p : α × ℕ => Yn p.1 p.2) (_hZp : PolyTime fun p : α × ℕ => Zp p.1 p.2)
    (_hZn : PolyTime fun p : α × ℕ => Zn p.1 p.2) (_hm : PolyTime m) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) (_hπ₃ : PolyTime π₃) (_hπ₄ : PolyTime π₄) :
    PolyTime
      (fun ξ => mulAdd_core.gen τ (carryRecGen τ) U (B ξ) (X ξ) (Lp ξ) (Ln ξ) (Up ξ) (Un ξ) (Tp ξ)
        (Tn ξ) (Wp ξ) (Wn ξ) (Yp ξ) (Yn ξ) (Zp ξ) (Zn ξ) (m ξ) (π₁ ξ) (π₂ ξ) (π₃ ξ) (π₄ ξ)) := by
  bitseq_cert2 [mulAdd_core.gen, mulAdd_core.pack]

/-- Certificate of `mulAdd_rep.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muladd-rep-gen-poly-time"
  (statement := /-- The generator of `mulAdd\_rep` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulAdd_rep.gen_polyTime (τ : TautFam) {B : α → ℕ} {hs : α → List (Sequent U)}
    {x : (ξ : α) → Interface U (B ξ)} {y : (ξ : α) → Interface U (B ξ)}
    {z : (ξ : α) → Interface U (B ξ)} {m : α → ℕ} (hB : PolyTime B) (hhs : PolyTime hs)
    (hx_sign : PolyTime fun ξ => (x ξ).sign) (hx_mags : PolyTime fun ξ => (x ξ).mags)
    (hy_sign : PolyTime fun ξ => (y ξ).sign) (hy_mags : PolyTime fun ξ => (y ξ).mags)
    (hz_sign : PolyTime fun ξ => (z ξ).sign) (hz_mags : PolyTime fun ξ => (z ξ).mags)
    (hm : PolyTime m) :
    PolyTime (fun ξ => mulAdd_rep.gen τ (carryRecGen τ) U (B ξ) (hs ξ) (x ξ) (y ξ) (z ξ) (m ξ)) :=
      by
  simp only [mulAdd_rep.gen, mulAdd_rep.pack]
  /- The derived operands (padded interfaces, sums, products) are made opaque, with the facts
  on their sign and magnitude bits: `fun_prop` otherwise unfolds them at every bit operand. -/
  have hle : ∀ ξ, B ξ ≤ max (B ξ) (B ξ + 1) := fun ξ => le_max_left _ _
  have hle' : ∀ ξ, B ξ + 1 ≤ max (B ξ) (B ξ + 1) := fun ξ => le_max_right _ _
  have hM : PolyTime fun ξ => max (B ξ) (B ξ + 1) := by fun_prop
  have has : PolyTime fun ξ => (addI (y ξ) (z ξ)).sign := by fun_prop
  have ham : PolyTime fun ξ => (addI (y ξ) (z ξ)).mags := by fun_prop
  have hxpm : PolyTime fun ξ => ((x ξ).pad (hle ξ)).mags := Interface.pad_mags_polyTime hM hx_mags
  have hapm : PolyTime fun ξ => ((addI (y ξ) (z ξ)).pad (hle' ξ)).mags :=
    Interface.pad_mags_polyTime hM ham
  have hxps : PolyTime fun ξ => ((x ξ).pad (hle ξ)).sign := hx_sign
  have haps : PolyTime fun ξ => ((addI (y ξ) (z ξ)).pad (hle' ξ)).sign := has
  have h1s : PolyTime fun ξ => (mulI (x ξ) (y ξ)).sign := by fun_prop
  have h1m : PolyTime fun ξ => (mulI (x ξ) (y ξ)).mags := by fun_prop
  have h2s : PolyTime fun ξ => (mulI (x ξ) (z ξ)).sign := by fun_prop
  have h2m : PolyTime fun ξ => (mulI (x ξ) (z ξ)).mags := by fun_prop
  obtain ⟨xp, e₁⟩ : ∃ v : (ξ : α) → Interface U (max (B ξ) (B ξ + 1)),
    v = fun ξ => (x ξ).pad (hle ξ) := ⟨_, rfl⟩
  obtain ⟨ap, e₂⟩ : ∃ v : (ξ : α) → Interface U (max (B ξ) (B ξ + 1)),
    v = fun ξ => (addI (y ξ) (z ξ)).pad (hle' ξ) := ⟨_, rfl⟩
  have f₁ : ∀ ξ, (x ξ).pad (hle ξ) = xp ξ := fun ξ => by rw [e₁]
  have f₂ : ∀ ξ, (addI (y ξ) (z ξ)).pad (hle' ξ) = ap ξ := fun ξ => by rw [e₂]
  simp only [f₁, f₂] at hxpm hapm hxps haps ⊢
  clear f₁ f₂ e₁ e₂
  have hps : PolyTime fun ξ => (mulI (xp ξ) (ap ξ)).sign := by fun_prop
  have hpm : PolyTime fun ξ => (mulI (xp ξ) (ap ξ)).mags := by fun_prop
  obtain ⟨mp, e₃⟩ : ∃ v : (ξ : α) → Interface U (2 * max (B ξ) (B ξ + 1)),
    v = fun ξ => mulI (xp ξ) (ap ξ) := ⟨_, rfl⟩
  obtain ⟨a, e₄⟩ : ∃ v : (ξ : α) → Interface U (B ξ + 1), v = fun ξ => addI (y ξ) (z ξ) :=
    ⟨_, rfl⟩
  obtain ⟨m₁, e₅⟩ : ∃ v : (ξ : α) → Interface U (2 * B ξ), v = fun ξ => mulI (x ξ) (y ξ) :=
    ⟨_, rfl⟩
  obtain ⟨m₂, e₆⟩ : ∃ v : (ξ : α) → Interface U (2 * B ξ), v = fun ξ => mulI (x ξ) (z ξ) :=
    ⟨_, rfl⟩
  have f₃ : ∀ ξ, mulI (xp ξ) (ap ξ) = mp ξ := fun ξ => by rw [e₃]
  have f₄ : ∀ ξ, addI (y ξ) (z ξ) = a ξ := fun ξ => by rw [e₄]
  have f₅ : ∀ ξ, mulI (x ξ) (y ξ) = m₁ ξ := fun ξ => by rw [e₅]
  have f₆ : ∀ ξ, mulI (x ξ) (z ξ) = m₂ ξ := fun ξ => by rw [e₆]
  simp only [f₃, f₄, f₅, f₆] at hps hpm has ham h1s h1m h2s h2m ⊢
  clear f₃ f₄ f₅ f₆ e₃ e₄ e₅ e₆
  fun_prop

omit [DecidableEq U] in
/-- The sign bit of a sum of two interfaces (named, so that `fun_prop` proves it in a small
context). -/
private theorem addI_sign_polyTime_aux' {B : α → ℕ} {x y : (ξ : α) → Interface U (B ξ)}
    (hB : PolyTime B) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hy_sign : PolyTime fun ξ => (y ξ).sign)
    (hy_mags : PolyTime fun ξ => (y ξ).mags) : PolyTime fun ξ => (addI (x ξ) (y ξ)).sign := by
  fun_prop

/-- Certificate of `mulI_add.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muli-add-gen-poly-time"
  (statement := /-- The generator of `mulI\_add` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulI_add.gen_polyTime (τ : TautFam) {B : α → ℕ} {hs : α → List (Sequent U)}
    {x : (ξ : α) → Interface U (B ξ)} {y : (ξ : α) → Interface U (B ξ)}
    {z : (ξ : α) → Interface U (B ξ)} (hB : PolyTime B) (hhs : PolyTime hs)
    (hx_sign : PolyTime fun ξ => (x ξ).sign) (hx_mags : PolyTime fun ξ => (x ξ).mags)
    (hy_sign : PolyTime fun ξ => (y ξ).sign) (hy_mags : PolyTime fun ξ => (y ξ).mags)
    (hz_sign : PolyTime fun ξ => (z ξ).sign) (hz_mags : PolyTime fun ξ => (z ξ).mags) :
    PolyTime (fun ξ => mulI_add.gen τ (carryRecGen τ) U (B ξ) (hs ξ) (x ξ) (y ξ) (z ξ)) := by
  simp only [mulI_add.gen, mulI_add.pack]
  /- The derived operands (padded interfaces, sums, products) are made opaque, with the facts
  on their sign and magnitude bits: `fun_prop` otherwise unfolds them at every bit operand. -/
  have hle : ∀ ξ, B ξ ≤ max (B ξ) (B ξ + 1) := fun ξ => le_max_left _ _
  have hle' : ∀ ξ, B ξ + 1 ≤ max (B ξ) (B ξ + 1) := fun ξ => le_max_right _ _
  have hM : PolyTime fun ξ => max (B ξ) (B ξ + 1) := by fun_prop
  have has : PolyTime fun ξ => (addI (y ξ) (z ξ)).sign := by fun_prop
  have ham : PolyTime fun ξ => (addI (y ξ) (z ξ)).mags := by fun_prop
  have hxpm : PolyTime fun ξ => ((x ξ).pad (hle ξ)).mags := Interface.pad_mags_polyTime hM hx_mags
  have hapm : PolyTime fun ξ => ((addI (y ξ) (z ξ)).pad (hle' ξ)).mags :=
    Interface.pad_mags_polyTime hM ham
  have hxps : PolyTime fun ξ => ((x ξ).pad (hle ξ)).sign := hx_sign
  have haps : PolyTime fun ξ => ((addI (y ξ) (z ξ)).pad (hle' ξ)).sign := has
  have h1s : PolyTime fun ξ => (mulI (x ξ) (y ξ)).sign := by fun_prop
  have h1m : PolyTime fun ξ => (mulI (x ξ) (y ξ)).mags := by fun_prop
  have h2s : PolyTime fun ξ => (mulI (x ξ) (z ξ)).sign := by fun_prop
  have h2m : PolyTime fun ξ => (mulI (x ξ) (z ξ)).mags := by fun_prop
  obtain ⟨xp, e₁⟩ : ∃ v : (ξ : α) → Interface U (max (B ξ) (B ξ + 1)),
    v = fun ξ => (x ξ).pad (hle ξ) := ⟨_, rfl⟩
  obtain ⟨ap, e₂⟩ : ∃ v : (ξ : α) → Interface U (max (B ξ) (B ξ + 1)),
    v = fun ξ => (addI (y ξ) (z ξ)).pad (hle' ξ) := ⟨_, rfl⟩
  have f₁ : ∀ ξ, (x ξ).pad (hle ξ) = xp ξ := fun ξ => by rw [e₁]
  have f₂ : ∀ ξ, (addI (y ξ) (z ξ)).pad (hle' ξ) = ap ξ := fun ξ => by rw [e₂]
  simp only [f₁, f₂] at hxpm hapm hxps haps ⊢
  clear f₁ f₂ e₁ e₂
  have hps : PolyTime fun ξ => (mulI (xp ξ) (ap ξ)).sign := by fun_prop
  have hpm : PolyTime fun ξ => (mulI (xp ξ) (ap ξ)).mags := by fun_prop
  obtain ⟨mp, e₃⟩ : ∃ v : (ξ : α) → Interface U (2 * max (B ξ) (B ξ + 1)),
    v = fun ξ => mulI (xp ξ) (ap ξ) := ⟨_, rfl⟩
  obtain ⟨a, e₄⟩ : ∃ v : (ξ : α) → Interface U (B ξ + 1), v = fun ξ => addI (y ξ) (z ξ) :=
    ⟨_, rfl⟩
  obtain ⟨m₁, e₅⟩ : ∃ v : (ξ : α) → Interface U (2 * B ξ), v = fun ξ => mulI (x ξ) (y ξ) :=
    ⟨_, rfl⟩
  obtain ⟨m₂, e₆⟩ : ∃ v : (ξ : α) → Interface U (2 * B ξ), v = fun ξ => mulI (x ξ) (z ξ) :=
    ⟨_, rfl⟩
  have f₃ : ∀ ξ, mulI (xp ξ) (ap ξ) = mp ξ := fun ξ => by rw [e₃]
  have f₄ : ∀ ξ, addI (y ξ) (z ξ) = a ξ := fun ξ => by rw [e₄]
  have f₅ : ∀ ξ, mulI (x ξ) (y ξ) = m₁ ξ := fun ξ => by rw [e₅]
  have f₆ : ∀ ξ, mulI (x ξ) (z ξ) = m₂ ξ := fun ξ => by rw [e₆]
  simp only [f₃, f₄, f₅, f₆] at hps hpm has ham h1s h1m h2s h2m ⊢
  clear f₃ f₄ f₅ f₆ e₃ e₄ e₅ e₆
  have hB2 : PolyTime fun ξ => 2 * B ξ := by fun_prop
  have hns := addI_sign_polyTime_aux' hB2 h1s h1m h2s h2m
  have hnm := addI_mags_polyTime hB2 h1s h1m h2s h2m
  obtain ⟨n, e₇⟩ : ∃ v : (ξ : α) → Interface U (2 * B ξ + 1), v = fun ξ => addI (m₁ ξ) (m₂ ξ) :=
    ⟨_, rfl⟩
  have f₇ : ∀ ξ, addI (m₁ ξ) (m₂ ξ) = n ξ := fun ξ => by rw [e₇]
  have f₇' : ∀ ξ, normI (uadd (posPart (m₁ ξ)) (posPart (m₂ ξ)))
      (uadd (negPart (m₁ ξ)) (negPart (m₂ ξ))) (2 * B ξ + 1) = n ξ := fun ξ => by rw [e₇]; rfl
  simp only [f₇] at hns hnm
  simp only [f₇']
  clear f₇ f₇' e₇
  fun_prop

-- NONE: mulAddLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

end

end ArithImpl

end TC0SubExp
