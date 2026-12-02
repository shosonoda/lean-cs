import TC0SubExp.Uniform.Arith.ProdLawsMulRes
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
import TC0SubExp.Uniform.Arith.SumLawsCert
import TC0SubExp.Uniform.Arith.ModLawsCert
import TC0SubExp.Uniform.Arith.MulLawsListCert
import TC0SubExp.Uniform.Arith.MulLawsUnsignedCert
import TC0SubExp.Uniform.Arith.MulLawsRingCert
import TC0SubExp.Uniform.Arith.MulLawsSignedCert
import TC0SubExp.Uniform.Arith.MulLawsCert

/-!
# Certificates of the generators of `Arith/ProdLawsMulRes.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/ProdLawsMulRes.lean`, in its order, with the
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

/-- Certificate of `resMul_concl_intro.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resmul-concl-intro-gen-poly-time"
  (statement := /-- The generator of `resMul\_concl\_intro` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMul_concl_intro.gen_polyTime {q b K : α → ℕ} {X Y : α → BitSeq U} {a a' n : α → ℕ}
    {π₁ : α → ℕ → ℕ → Derivation U} (_hq : PolyTime q) (_hb : PolyTime b) (_hK : PolyTime K)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_ha : PolyTime a) (_ha' : PolyTime a') (_hn : PolyTime n)
    (_hπ₁ : PolyTime fun p : α × ℕ × ℕ => π₁ p.1 p.2.1 p.2.2) :
    PolyTime
      (fun ξ => resMul_concl_intro.gen U (q ξ) (b ξ) (K ξ) (X ξ) (Y ξ) (a ξ) (a' ξ) (n ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [resMul_concl_intro.gen, resMul_concl_intro.pack]

/-- Certificate of `resMul_resStep.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resmul-resstep-gen-poly-time"
  (statement := /-- The generator of `resMul\_resStep` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMul_resStep.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q : α → ℕ}
    {X : α → BitSeq U} {i r : α → ℕ} (_hq : PolyTime q) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hi : PolyTime i) (_hr : PolyTime r) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resMul_resStep.gen τ U (q ξ) (X ξ) (i ξ) (r ξ)) := by
  bitseq_cert2 [resMul_resStep.gen, resMul_resStep.pack]

/-- Certificate of `resMul_resIsZero_decSeq.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resmul-resiszero-decseq-gen-poly-time"
  (statement := /-- The generator of `resMul\_resIsZero\_decSeq` is polynomial-time, in every model
    of polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMul_resIsZero_decSeq.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {q r : α → ℕ}
    {X : α → BitSeq U} (_hq : PolyTime q) (_hr : PolyTime r)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resMul_resIsZero_decSeq.gen U (q ξ) (r ξ) (X ξ)) := by
  bitseq_cert2 [resMul_resIsZero_decSeq.gen, resMul_resIsZero_decSeq.pack]

/-- Certificate of `resMul_rec.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:resmul-rec-gen-poly-time"
  (statement := /-- The generator of `resMul\_rec` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMul_rec.gen_polyTime (τ : TautFam) {b k : α → ℕ} {X Y : α → BitSeq U} {n : α → ℕ}
    (_hb : PolyTime b) (_hk : PolyTime k) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hn : PolyTime n)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => resMul_rec.gen τ (carryRecGen τ) U (b ξ) (k ξ) (X ξ) (Y ξ) (n ξ)) := by
  bitseq_cert2 [resMul_rec.gen, resMul_rec.pack]

/-- Certificate of `resMulBase.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:resmulbase-gen-poly-time"
  (statement := /-- The generator of `resMulBase` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMulBase.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q b : α → ℕ}
    {X Y : α → BitSeq U} {n a₀ s : α → ℕ} (_hq : PolyTime q) (_hb : PolyTime b)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hn : PolyTime n) (_ha₀ : PolyTime a₀) (_hs : PolyTime s) (_hpow_b : PolyTime fun ξ => 2 ^ b ξ)
    (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => resMulBase.gen τ (carryRecGen τ) U (q ξ) (b ξ) (X ξ) (Y ξ) (n ξ) (a₀ ξ) (s ξ)) := by
  bitseq_cert2 [resMulBase.gen, resMulBase.pack]

/-- Certificate of `resMulFalse.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:resmulfalse-gen-poly-time"
  (statement := /-- The generator of `resMulFalse` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMulFalse.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q b k : α → ℕ}
    {X Y : α → BitSeq U} {n a₁ s : α → ℕ} {π₁ π₂ : α → Derivation U} (_hq : PolyTime q)
    (_hb : PolyTime b) (_hk : PolyTime k) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hn : PolyTime n) (_ha₁ : PolyTime a₁)
    (_hs : PolyTime s) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => resMulFalse.gen τ (carryRecGen τ) U (q ξ) (b ξ) (k ξ) (X ξ) (Y ξ) (n ξ) (a₁ ξ)
        (s ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [resMulFalse.gen, resMulFalse.pack]

/-- Certificate of `resMulScale.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:resmulscale-gen-poly-time"
  (statement := /-- The generator of `resMulScale` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMulScale.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q k : α → ℕ}
    {x : α → Formula U} {Y : α → BitSeq U} {a' n s : α → ℕ} {π₁ : α → Derivation U}
    {π₂ : α → List (Derivation U)} (_hq : PolyTime q) (_hk : PolyTime k) (_hx : PolyTime x)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_ha' : PolyTime a') (_hn : PolyTime n)
    (_hs : PolyTime s) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => resMulScale.gen τ U (q ξ) (k ξ) (x ξ) (Y ξ) (a' ξ) (n ξ) (s ξ) (π₁ ξ) (π₂ ξ))
      := by
  bitseq_cert2 [resMulScale.gen, resMulScale.pack]

/-- Certificate of `resMulCarry.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:resmulcarry-gen-poly-time"
  (statement := /-- The generator of `resMulCarry` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMulCarry.gen_polyTime (τ : TautFam) {b k : α → ℕ} {X Y : α → BitSeq U} {a' n : α → ℕ}
    {π₁ : α → List (Derivation U)} (_hb : PolyTime b) (_hk : PolyTime k)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_ha' : PolyTime a') (_hn : PolyTime n) (_hπ₁ : PolyTime π₁)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => resMulCarry.gen τ (carryRecGen τ) U (b ξ) (k ξ) (X ξ) (Y ξ) (a' ξ) (n ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [resMulCarry.gen, resMulCarry.pack]

/-- Certificate of `resMulTrue.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:resmultrue-gen-poly-time"
  (statement := /-- The generator of `resMulTrue` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMulTrue.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q b k : α → ℕ}
    {X Y : α → BitSeq U} {a' n a₁ s : α → ℕ} {π₁ : α → Derivation U} {π₂ : α → List (Derivation U)}
    {π₃ : α → Derivation U} (_hq : PolyTime q) (_hb : PolyTime b) (_hk : PolyTime k)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_ha' : PolyTime a') (_hn : PolyTime n) (_ha₁ : PolyTime a₁) (_hs : PolyTime s)
    (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) (_hπ₃ : PolyTime π₃)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => resMulTrue.gen τ (carryRecGen τ) U (q ξ) (b ξ) (k ξ) (X ξ) (Y ξ) (a' ξ) (n ξ)
        (a₁ ξ) (s ξ) (π₁ ξ) (π₂ ξ) (π₃ ξ)) := by
  bitseq_cert2 [resMulTrue.gen, resMulTrue.pack]

/-- Certificate of `resMulLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:resmullaw-gen-poly-time"
  (statement := /-- The generator of `resMulLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem resMulLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {q b K : α → ℕ}
    {X Y : α → BitSeq U} {a a' n : α → ℕ} (_hq : PolyTime q) (_hb : PolyTime b) (_hK : PolyTime K)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_ha : PolyTime a) (_ha' : PolyTime a') (_hn : PolyTime n) (_hpow_b : PolyTime fun ξ => 2 ^ b ξ)
    (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => resMulLaw.gen τ (carryRecGen τ) U (q ξ) (b ξ) (K ξ) (X ξ) (Y ξ) (a ξ) (a' ξ) (n ξ))
      := by
  bitseq_cert2 [resMulLaw.gen, resMulLaw.pack]

end

end ArithImpl

end TC0SubExp
