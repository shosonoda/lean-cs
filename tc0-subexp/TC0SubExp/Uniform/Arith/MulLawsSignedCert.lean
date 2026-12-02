import TC0SubExp.Uniform.Arith.MulLawsSigned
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
import TC0SubExp.Uniform.Arith.MulLawsListCert
import TC0SubExp.Uniform.Arith.MulLawsUnsignedCert

/-!
# Certificates of the generators of `Arith/MulLawsSigned.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/MulLawsSigned.lean`, in its order, with the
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

/-- Certificate of `mulSigned_zeroSeqs_split.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulsigned-zeroseqs-split-gen-poly-time"
  (statement := /-- The generator of `mulSigned\_zeroSeqs\_split` is polynomial-time, in every model
    of polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulSigned_zeroSeqs_split.gen_polyTime {a W b : α → ℕ} {X : α → BitSeq U}
    {π₁ π₂ : α → List (Derivation U)} (_ha : PolyTime a) (_hW : PolyTime W) (_hb : PolyTime b)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => mulSigned_zeroSeqs_split.gen U (a ξ) (W ξ) (b ξ) (X ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [mulSigned_zeroSeqs_split.gen, mulSigned_zeroSeqs_split.pack]

/-- Certificate of `mulSigned_eqSeqs_of_zeroSeqs.gen`: polynomial time in the model of the context,
as a function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulsigned-eqseqs-of-zeroseqs-gen-poly-time"
  (statement := /-- The generator of `mulSigned\_eqSeqs\_of\_zeroSeqs` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem mulSigned_eqSeqs_of_zeroSeqs.gen_polyTime {n : α → ℕ} {X Y : α → BitSeq U}
    {π₁ π₂ : α → List (Derivation U)} (_hn : PolyTime n) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => mulSigned_eqSeqs_of_zeroSeqs.gen U (n ξ) (X ξ) (Y ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [mulSigned_eqSeqs_of_zeroSeqs.gen, mulSigned_eqSeqs_of_zeroSeqs.pack]

omit [PolyTimeFormulaModel] in
/-- The generator of `mulSigned_orMags_congr` with the disjunction left over `List.range` instead of
`List.finRange` (the bits of `w` read by `magSeq`), for its certificate. -/
theorem mulSigned_orMags_congr.gen_eq {V : Type} [DecidableEq V] (W W' : ℕ) (w : Interface V W)
    (w' : Interface V W') (n : ℕ) (π₁ : List (Derivation V)) :
    mulSigned_orMags_congr.gen V W W' w w' n π₁ =
      (List.range W).flatMap (fun i => cutAppendLe.gen (magSeq w' i) [magSeq w i] [] []
        [Formula.or w'.mags] (((π₁.drop (2 * i)).take 2).headD []) (magSeq_or.gen V W' w' i)) ++
      [[Formula.or w.mags] ⟹ [Formula.or w'.mags]] := by
  simp only [mulSigned_orMags_congr.gen, mulSigned_orMags_congr.pack]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext i
  have h := Interface.mag_eq_magSeq w i i.isLt
  simp only [Fin.eta] at h
  simp [mulSigned_orMags_congr.step, h]

/-- Certificate of `mulSigned_orMags_congr.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulsigned-ormags-congr-gen-poly-time"
  (statement := /-- The generator of `mulSigned\_orMags\_congr` is polynomial-time, in every model
    of polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulSigned_orMags_congr.gen_polyTime {W W' : α → ℕ} {w : (ξ : α) → Interface U (W ξ)}
    {w' : (ξ : α) → Interface U (W' ξ)} {n : α → ℕ} {π₁ : α → List (Derivation U)} (hW : PolyTime W)
    (hW' : PolyTime W') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (hw_mags : PolyTime fun ξ => (w ξ).mags) (hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hn : PolyTime n) (hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulSigned_orMags_congr.gen U (W ξ) (W' ξ) (w ξ) (w' ξ) (n ξ) (π₁ ξ)) := by
  simp only [mulSigned_orMags_congr.gen_eq]
  fun_prop

/-- Certificate of `mulSigned_canSeq_or.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:mulsigned-canseq-or-gen-poly-time"
  (statement := /-- The generator of `mulSigned\_canSeq\_or` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulSigned_canSeq_or.gen_polyTime {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {π₁ : α → Derivation U} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulSigned_canSeq_or.gen U (B ξ) (x ξ) (π₁ ξ)) := by
  bitseq_cert2 [mulSigned_canSeq_or.gen, mulSigned_canSeq_or.pack]

/-- Certificate of `mulSigned_magSeq.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulsigned-magseq-gen-poly-time"
  (statement := /-- The generator of `mulSigned\_magSeq` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulSigned_magSeq.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {n : α → ℕ} (_hB : PolyTime B)
    (_hx_sign : PolyTime fun ξ => (x ξ).sign) (_hx_mags : PolyTime fun ξ => (x ξ).mags)
    (_hy_sign : PolyTime fun ξ => (y ξ).sign) (_hy_mags : PolyTime fun ξ => (y ξ).mags)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => mulSigned_magSeq.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (n ξ)) := by
  bitseq_cert2 [mulSigned_magSeq.gen, mulSigned_magSeq.pack]

/-- Certificate of `mulParts_umul.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulparts-umul-gen-poly-time"
  (statement := /-- The generator of `mulParts\_umul` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulParts_umul.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {Y₁ Y₂ : α → BitSeq U} {n : α → ℕ}
    {π₁ : α → List (Derivation U)} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) (_hY₁ : PolyTime fun p : α × ℕ => Y₁ p.1 p.2)
    (_hY₂ : PolyTime fun p : α × ℕ => Y₂ p.1 p.2) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime
      (fun ξ => mulParts_umul.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (Y₁ ξ) (Y₂ ξ) (n ξ) (π₁ ξ))
      := by
  bitseq_cert2 [mulParts_umul.gen, mulParts_umul.pack]

/-- Certificate of `mulParts_same.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulparts-same-gen-poly-time"
  (statement := /-- The generator of `mulParts\_same` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulParts_same.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {Y₁ Y₂ : α → BitSeq U} {n : α → ℕ} {π₁ : α → Derivation U}
    {π₂ : α → List (Derivation U)} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) (_hY₁ : PolyTime fun p : α × ℕ => Y₁ p.1 p.2)
    (_hY₂ : PolyTime fun p : α × ℕ => Y₂ p.1 p.2) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) :
    PolyTime
      (fun ξ => mulParts_same.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (Y₁ ξ) (Y₂ ξ) (n ξ) (π₁ ξ)
        (π₂ ξ)) := by
  bitseq_cert2 [mulParts_same.gen, mulParts_same.pack]

/-- Certificate of `mulParts_diff.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulparts-diff-gen-poly-time"
  (statement := /-- The generator of `mulParts\_diff` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulParts_diff.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {Y₁ Y₂ : α → BitSeq U} {n : α → ℕ} {π₁ : α → Derivation U}
    {π₂ : α → List (Derivation U)} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) (_hY₁ : PolyTime fun p : α × ℕ => Y₁ p.1 p.2)
    (_hY₂ : PolyTime fun p : α × ℕ => Y₂ p.1 p.2) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) :
    PolyTime
      (fun ξ => mulParts_diff.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (Y₁ ξ) (Y₂ ξ) (n ξ) (π₁ ξ)
        (π₂ ξ)) := by
  bitseq_cert2 [mulParts_diff.gen, mulParts_diff.pack]

/-- Certificate of `mulPartsLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulpartslaw-gen-poly-time"
  (statement := /-- The generator of `mulPartsLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulPartsLaw.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {n : α → ℕ} (_hB : PolyTime B)
    (_hx_sign : PolyTime fun ξ => (x ξ).sign) (_hx_mags : PolyTime fun ξ => (x ξ).mags)
    (_hy_sign : PolyTime fun ξ => (y ξ).sign) (_hy_mags : PolyTime fun ξ => (y ξ).mags)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => mulPartsLaw.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (n ξ)) := by
  bitseq_cert2 [mulPartsLaw.gen, mulPartsLaw.pack]

/-- Certificate of `mulPartsNegLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mulpartsneglaw-gen-poly-time"
  (statement := /-- The generator of `mulPartsNegLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulPartsNegLaw.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {n : α → ℕ} (_hB : PolyTime B)
    (_hx_sign : PolyTime fun ξ => (x ξ).sign) (_hx_mags : PolyTime fun ξ => (x ξ).mags)
    (_hy_sign : PolyTime fun ξ => (y ξ).sign) (_hy_mags : PolyTime fun ξ => (y ξ).mags)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => mulPartsNegLaw.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (n ξ)) := by
  bitseq_cert2 [mulPartsNegLaw.gen, mulPartsNegLaw.pack]

omit [PolyTimeFormulaModel] in
/-- The generator of `mulI_can` with the disjunction left over `List.range` instead of
`List.finRange` (the bits of the product read by `magSeq`), for its certificate. -/
theorem mulI_can.gen_eq {V : Type} [DecidableEq V] (B : ℕ) (x y : Interface V B) :
    mulI_can.gen V B x y =
      cutAppendLe.gen (Formula.or (mulI x y).mags) [(mulI x y).sign] [] [] (mulI x y).mags
        (andElimLe.gen (Formula.or (mulI x y).mags)
          [bxor x.sign y.sign, Formula.or (mulI x y).mags])
        ((List.range (2 * B)).flatMap (fun i =>
            weakenLe.gen [magSeq (mulI x y) i] [magSeq (mulI x y) i] [magSeq (mulI x y) i]
              (mulI x y).mags (ax.gen (magSeq (mulI x y) i))) ++
          [[Formula.or (mulI x y).mags] ⟹ (mulI x y).mags]) := by
  simp only [mulI_can.gen, mulI_can.pack]
  congr 2
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext i
  have h := Interface.mag_eq_magSeq (mulI x y) i i.isLt
  simp only [Fin.eta] at h
  simp [h]

/-- Certificate of `mulI_can.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:muli-can-gen-poly-time"
  (statement := /-- The generator of `mulI\_can` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulI_can.gen_polyTime {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} (hB : PolyTime B) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hy_sign : PolyTime fun ξ => (y ξ).sign)
    (hy_mags : PolyTime fun ξ => (y ξ).mags) :
    PolyTime (fun ξ => mulI_can.gen U (B ξ) (x ξ) (y ξ)) := by
  simp only [mulI_can.gen_eq]
  fun_prop

-- NONE: mulCanLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

omit [DecidableEq U] in
/-- A step from an abstract law in three atoms, substituted by a vector `![a, b, c]` of
polynomial-time formulas (`fun_prop` does not split the vector itself). -/
@[fun_prop] private theorem stepOfAbstract_vec3_polyTime (τ : TautFam) (La : Law (Fin 3))
    {a b c : α → Formula U} {πs : α → List (Derivation U)} (ha : PolyTime a) (hb : PolyTime b)
    (hc : PolyTime c) (hπ : PolyTime πs) :
    PolyTime (fun ξ => stepOfAbstract.gen τ La ![a ξ, b ξ, c ξ] (πs ξ)) := by
  refine stepOfAbstract.gen_polyTime τ La (fun v => ?_) hπ
  fin_cases v <;> simpa

/-- Certificate of `mulI_pad.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muli-pad-gen-poly-time"
  (statement := /-- The generator of `mulI\_pad` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulI_pad.gen_polyTime (τ : TautFam) {B B' : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {h : ∀ ξ : α, (B ξ) ≤ (B' ξ)} (hB : PolyTime B)
    (hB' : PolyTime B') (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hy_sign : PolyTime fun ξ => (y ξ).sign)
    (hy_mags : PolyTime fun ξ => (y ξ).mags) :
    PolyTime (fun ξ => mulI_pad.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (x ξ) (y ξ) (h ξ)) := by
  simp only [mulI_pad.gen, mulI_pad.pack]
  /- The padded operands are made opaque (`fun_prop` cannot reindex the facts on a padded
  interface under the bound indices of the generator). -/
  have hxp : PolyTime fun ξ => ((x ξ).pad (h ξ)).mags := Interface.pad_mags_polyTime hB' hx_mags
  have hyp : PolyTime fun ξ => ((y ξ).pad (h ξ)).mags := Interface.pad_mags_polyTime hB' hy_mags
  have hxs : PolyTime fun ξ => ((x ξ).pad (h ξ)).sign := hx_sign
  have hys : PolyTime fun ξ => ((y ξ).pad (h ξ)).sign := hy_sign
  obtain ⟨xp, hxe⟩ : ∃ xp : (ξ : α) → Interface U (B' ξ), xp = fun ξ => (x ξ).pad (h ξ) :=
    ⟨_, rfl⟩
  obtain ⟨yp, hye⟩ : ∃ yp : (ξ : α) → Interface U (B' ξ), yp = fun ξ => (y ξ).pad (h ξ) :=
    ⟨_, rfl⟩
  have ex : ∀ ξ, (x ξ).pad (h ξ) = xp ξ := fun ξ => by rw [hxe]
  have ey : ∀ ξ, (y ξ).pad (h ξ) = yp ξ := fun ξ => by rw [hye]
  simp only [ex, ey] at hxp hyp hxs hys ⊢
  clear ex ey hxe hye
  fun_prop

-- NONE: mulPaddingLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `mulI_one.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muli-one-gen-poly-time"
  (statement := /-- The generator of `mulI\_one` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulI_one.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {π₁ : α → Derivation U} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => mulI_one.gen τ (carryRecGen τ) U (B ξ) (x ξ) (π₁ ξ)) := by
  bitseq_cert2 [mulI_one.gen, mulI_one.pack]

-- NONE: mulOneLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `mulI_sq_nonneg.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:muli-sq-nonneg-gen-poly-time"
  (statement := /-- The generator of `mulI\_sq\_nonneg` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulI_sq_nonneg.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) :
    PolyTime (fun ξ => mulI_sq_nonneg.gen τ U (B ξ) (x ξ)) := by
  bitseq_cert2 [mulI_sq_nonneg.gen, mulI_sq_nonneg.pack]

-- NONE: sqNonnegLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

omit [PolyTimeFormulaModel] in
/-- `cutSuccList.gen` over a mapped list is `cutSuccList.gen` over the list, with the families
composed. -/
private theorem cutSuccList_gen_map {V ι κ : Type} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) (f : κ → ι) (l : List κ) (π : Derivation V) :
    cutSuccList.gen g σ Γ Δ (l.map f) π = cutSuccList.gen (g ∘ f) (σ ∘ f) Γ Δ l π := by
  induction l generalizing π with
  | nil => rfl
  | cons i l ih =>
    change cutSuccList.gen g σ Γ Δ (l.map f) _ = cutSuccList.gen (g ∘ f) (σ ∘ f) Γ Δ l _
    rw [ih, List.map_map]
    rfl

omit [PolyTimeFormulaModel] in
/-- `cutSuccList.gen` over `List.finRange B` (an index type that depends on the datum `B`) is
`cutSuccList.gen` over `List.range B`, with the families extended by a default value above `B`:
the form in which `cutSuccList.gen_polyTime` applies. -/
private theorem cutSuccList_gen_finRange {V : Type} {B : ℕ} (g : Fin B → Formula V)
    (σ : Fin B → Derivation V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    cutSuccList.gen g σ Γ Δ (List.finRange B) π =
      cutSuccList.gen (fun i => if h : i < B then g ⟨i, h⟩ else Formula.bot)
        (fun i => if h : i < B then σ ⟨i, h⟩ else []) Γ Δ (List.range B) π := by
  rw [← List.map_coe_finRange_eq_range, cutSuccList_gen_map]
  congr 1 <;> funext i <;> simp

/-- Certificate of `mulI_eqZero.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:muli-eqzero-gen-poly-time"
  (statement := /-- The generator of `mulI\_eqZero` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mulI_eqZero.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {π₁ π₂ : α → Derivation U} {π₃ : α → List (Derivation U)}
    (hB : PolyTime B) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hy_sign : PolyTime fun ξ => (y ξ).sign)
    (hy_mags : PolyTime fun ξ => (y ξ).mags) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (hπ₃ : PolyTime π₃) :
    PolyTime (fun ξ => mulI_eqZero.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (π₁ ξ) (π₂ ξ) (π₃ ξ))
      := by
  simp only [mulI_eqZero.gen, mulI_eqZero.pack, cutSuccList_gen_finRange, Fin.eta,
    Interface.mag_eq_magSeq, dite_eq_ite]
  fun_prop

-- NONE: mulEqZeroLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

end

end ArithImpl

end TC0SubExp
