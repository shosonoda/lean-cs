import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Arith.AddLawsUnsignedCert
import TC0SubExp.Uniform.Arith.AddLawsSignedCert

/-!
# Certificates of the generators of `Arith/AddLaws.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/AddLaws.lean`, in its order, with the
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

/-- Certificate of `normI_eq.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:normi-eq-gen-poly-time"
  (statement := /-- The generator of `normI\_eq` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem normI_eq.gen_polyTime (τ : TautFam) {W W' : α → ℕ} {P N : α → BitSeq U}
    {w' : (ξ : α) → Interface U (W' ξ)} {P' N' : α → BitSeq U} {π₁ : α → List (Derivation U)}
    {π₂ : α → Derivation U} {π₃ π₄ : α → List (Derivation U)} (_hW : PolyTime W)
    (_hW' : PolyTime W') (_hP : PolyTime fun p : α × ℕ => P p.1 p.2)
    (_hN : PolyTime fun p : α × ℕ => N p.1 p.2) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hP' : PolyTime fun p : α × ℕ => P' p.1 p.2)
    (_hN' : PolyTime fun p : α × ℕ => N' p.1 p.2) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂)
    (_hπ₃ : PolyTime π₃) (_hπ₄ : PolyTime π₄) :
    PolyTime
      (fun ξ => normI_eq.gen τ (carryRecGen τ) U (W ξ) (W' ξ) (P ξ) (N ξ) (w' ξ) (P' ξ) (N' ξ)
        (π₁ ξ) (π₂ ξ) (π₃ ξ) (π₄ ξ)) := by
  bitseq_cert2 [normI_eq.gen, normI_eq.pack]

/-- Certificate of `normI_eq_normI.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:normi-eq-normi-gen-poly-time"
  (statement := /-- The generator of `normI\_eq\_normI` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem normI_eq_normI.gen_polyTime (τ : TautFam) {W W' : α → ℕ} {P N P' N' : α → BitSeq U}
    {π₁ π₂ π₃ : α → List (Derivation U)} (_hW : PolyTime W) (_hW' : PolyTime W')
    (_hP : PolyTime fun p : α × ℕ => P p.1 p.2) (_hN : PolyTime fun p : α × ℕ => N p.1 p.2)
    (_hP' : PolyTime fun p : α × ℕ => P' p.1 p.2) (_hN' : PolyTime fun p : α × ℕ => N' p.1 p.2)
    (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) (_hπ₃ : PolyTime π₃) :
    PolyTime
      (fun ξ => normI_eq_normI.gen τ (carryRecGen τ) U (W ξ) (W' ξ) (P ξ) (N ξ) (P' ξ) (N' ξ)
        (π₁ ξ) (π₂ ξ) (π₃ ξ)) := by
  bitseq_cert2 [normI_eq_normI.gen, normI_eq_normI.pack]

/-- Certificate of `sumParts_high.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:sumparts-high-gen-poly-time"
  (statement := /-- The generator of `sumParts\_high` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem sumParts_high.gen_polyTime (τ : TautFam) {B₁ B₂ : α → ℕ} {x : (ξ : α) → Interface U (B₁ ξ)}
    {y : (ξ : α) → Interface U (B₂ ξ)} {W n : α → ℕ} (_hB₁ : PolyTime B₁) (_hB₂ : PolyTime B₂)
    (_hx_sign : PolyTime fun ξ => (x ξ).sign) (_hx_mags : PolyTime fun ξ => (x ξ).mags)
    (_hy_sign : PolyTime fun ξ => (y ξ).sign) (_hy_mags : PolyTime fun ξ => (y ξ).mags)
    (_hW : PolyTime W) (_hn : PolyTime n) :
    PolyTime (fun ξ => sumParts_high.gen τ (carryRecGen τ) U (B₁ ξ) (B₂ ξ) (x ξ) (y ξ) (W ξ) (n ξ))
      := by
  bitseq_cert2 [sumParts_high.gen, sumParts_high.pack]

/-- Certificate of `addI_can.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-can-gen-poly-time"
  (statement := /-- The generator of `addI\_can` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_can.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) :
    PolyTime (fun ξ => addI_can.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ)) := by
  bitseq_cert2 [addI_can.gen, addI_can.pack]

-- NONE: addCanLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `addI_pad.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-pad-gen-poly-time"
  (statement := /-- The generator of `addI\_pad` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_pad.gen_polyTime (τ : TautFam) {B B' : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {h : ∀ ξ : α, (B ξ) ≤ (B' ξ)} (_hB : PolyTime B)
    (_hB' : PolyTime B') (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) :
    PolyTime (fun ξ => addI_pad.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (x ξ) (y ξ) (h ξ)) := by
  bitseq_cert2 [addI_pad.gen, addI_pad.pack]

-- NONE: addPaddingLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `addI_comm.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-comm-gen-poly-time"
  (statement := /-- The generator of `addI\_comm` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_comm.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) :
    PolyTime (fun ξ => addI_comm.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ)) := by
  bitseq_cert2 [addI_comm.gen, addI_comm.pack]

-- NONE: addCommLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

omit [DecidableEq U] in
/-- The sign of a sum of interfaces (used to name the sums `addI x y`, `addI y z` as opaque
operands in the certificate of `addI_assoc.gen`). -/
private theorem addI_sign_polyTime_aux {B : α → ℕ} {x y : (ξ : α) → Interface U (B ξ)}
    (hB : PolyTime B) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hy_sign : PolyTime fun ξ => (y ξ).sign)
    (hy_mags : PolyTime fun ξ => (y ξ).mags) : PolyTime fun ξ => (addI (x ξ) (y ξ)).sign := by
  fun_prop

/-- Certificate of `addI_assoc.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-assoc-gen-poly-time"
  (statement := /-- The generator of `addI\_assoc` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_assoc.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {z : (ξ : α) → Interface U (B ξ)} (hB : PolyTime B)
    (hx_sign : PolyTime fun ξ => (x ξ).sign) (hx_mags : PolyTime fun ξ => (x ξ).mags)
    (hy_sign : PolyTime fun ξ => (y ξ).sign) (hy_mags : PolyTime fun ξ => (y ξ).mags)
    (hz_sign : PolyTime fun ξ => (z ξ).sign) (hz_mags : PolyTime fun ξ => (z ξ).mags) :
    PolyTime (fun ξ => addI_assoc.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (z ξ)) := by
  /- The sums `u = addI x y`, `v = addI y z` are named as opaque operands: otherwise `fun_prop`
  unfolds them at every occurrence (a timeout at `whnf`). -/
  have hu_sign := addI_sign_polyTime_aux hB hx_sign hx_mags hy_sign hy_mags
  have hu_mags := addI_mags_polyTime hB hx_sign hx_mags hy_sign hy_mags
  have hv_sign := addI_sign_polyTime_aux hB hy_sign hy_mags hz_sign hz_mags
  have hv_mags := addI_mags_polyTime hB hy_sign hy_mags hz_sign hz_mags
  obtain ⟨u, hu⟩ : ∃ u : (ξ : α) → Interface U (B ξ + 1), u = fun ξ => addI (x ξ) (y ξ) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : (ξ : α) → Interface U (B ξ + 1), v = fun ξ => addI (y ξ) (z ξ) :=
    ⟨_, rfl⟩
  have eu : ∀ ξ, addI (x ξ) (y ξ) = u ξ := fun ξ => by rw [hu]
  have ev : ∀ ξ, addI (y ξ) (z ξ) = v ξ := fun ξ => by rw [hv]
  have eu' : ∀ ξ, normI (uadd (posPart (x ξ)) (posPart (y ξ)))
      (uadd (negPart (x ξ)) (negPart (y ξ))) (B ξ + 1) = u ξ := fun ξ => by rw [hu]; rfl
  have ev' : ∀ ξ, normI (uadd (posPart (y ξ)) (posPart (z ξ)))
      (uadd (negPart (y ξ)) (negPart (z ξ))) (B ξ + 1) = v ξ := fun ξ => by rw [hv]; rfl
  simp only [eu, ev] at hu_sign hu_mags hv_sign hv_mags
  simp only [addI_assoc.gen, addI_assoc.pack, eu, ev, eu', ev']
  clear eu ev eu' ev' hu hv
  fun_prop

-- NONE: addAssocLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `constZero_parts.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:constzero-parts-gen-poly-time"
  (statement := /-- The generator of `constZero\_parts` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem constZero_parts.gen_polyTime (τ : TautFam) {B n : α → ℕ} (_hB : PolyTime B)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => constZero_parts.gen τ U (B ξ) (n ξ)) := by
  bitseq_cert2 [constZero_parts.gen, constZero_parts.pack]

/-- Certificate of `const_zero_can.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:const-zero-can-gen-poly-time"
  (statement := /-- The generator of `const\_zero\_can` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem const_zero_can.gen_polyTime {W : α → ℕ} (_hW : PolyTime W) :
    PolyTime (fun ξ => const_zero_can.gen U (W ξ)) := by
  bitseq_cert2 [const_zero_can.gen, const_zero_can.pack]

/-- Certificate of `addI_zero.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-zero-gen-poly-time"
  (statement := /-- The generator of `addI\_zero` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_zero.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {π₁ : α → Derivation U} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => addI_zero.gen τ (carryRecGen τ) U (B ξ) (x ξ) (π₁ ξ)) := by
  bitseq_cert2 [addI_zero.gen, addI_zero.pack]

-- NONE: addZeroLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `magSeq_or.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:magseq-or-gen-poly-time"
  (statement := /-- The generator of `magSeq\_or` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem magSeq_or.gen_polyTime {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)} {i : α → ℕ}
    (hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hi : PolyTime i) :
    PolyTime (fun ξ => magSeq_or.gen U (B ξ) (x ξ) (i ξ)) := by
  simp only [magSeq_or.gen, magSeq_or.pack, Interface.mag_eq_magSeq, dite_eq_ite]
  fun_prop

/-- Certificate of `addI_neg.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-neg-gen-poly-time"
  (statement := /-- The generator of `addI\_neg` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_neg.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) :
    PolyTime (fun ξ => addI_neg.gen τ (carryRecGen τ) U (B ξ) (x ξ)) := by
  bitseq_cert2 [addI_neg.gen, addI_neg.pack]

-- NONE: addNegLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `addI_nonneg_aux.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-nonneg-aux-gen-poly-time"
  (statement := /-- The generator of `addI\_nonneg\_aux` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_nonneg_aux.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {π₁ π₂ : α → Derivation U} (_hB : PolyTime B)
    (_hx_sign : PolyTime fun ξ => (x ξ).sign) (_hx_mags : PolyTime fun ξ => (x ξ).mags)
    (_hy_sign : PolyTime fun ξ => (y ξ).sign) (_hy_mags : PolyTime fun ξ => (y ξ).mags)
    (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => addI_nonneg_aux.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (π₁ ξ) (π₂ ξ)) :=
      by
  bitseq_cert2 [addI_nonneg_aux.gen, addI_nonneg_aux.pack]

/-- Certificate of `addI_nonneg.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-nonneg-gen-poly-time"
  (statement := /-- The generator of `addI\_nonneg` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_nonneg.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {π₁ π₂ : α → Derivation U} (_hB : PolyTime B)
    (_hx_sign : PolyTime fun ξ => (x ξ).sign) (_hx_mags : PolyTime fun ξ => (x ξ).mags)
    (_hy_sign : PolyTime fun ξ => (y ξ).sign) (_hy_mags : PolyTime fun ξ => (y ξ).mags)
    (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => addI_nonneg.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [addI_nonneg.gen, addI_nonneg.pack]

-- NONE: addNonnegLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `addI_eqZero.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:addi-eqzero-gen-poly-time"
  (statement := /-- The generator of `addI\_eqZero` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem addI_eqZero.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {y : (ξ : α) → Interface U (B ξ)} {π₁ π₂ : α → Derivation U} {π₃ : α → List (Derivation U)}
    (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hy_sign : PolyTime fun ξ => (y ξ).sign)
    (_hy_mags : PolyTime fun ξ => (y ξ).mags) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂)
    (_hπ₃ : PolyTime π₃) :
    PolyTime (fun ξ => addI_eqZero.gen τ (carryRecGen τ) U (B ξ) (x ξ) (y ξ) (π₁ ξ) (π₂ ξ) (π₃ ξ))
      := by
  bitseq_cert2 [addI_eqZero.gen, addI_eqZero.pack]

-- NONE: addEqZeroLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

end

end ArithImpl

end TC0SubExp
