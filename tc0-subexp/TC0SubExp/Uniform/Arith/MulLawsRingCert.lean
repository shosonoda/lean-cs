import TC0SubExp.Uniform.Arith.MulLawsRing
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
# Certificates of the generators of `Arith/MulLawsRing.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/MulLawsRing.lean`, in its order, with the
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

/-- Certificate of `umulRing_usumCongr_revList.gen`: polynomial time in the model of the context, as
a function of its data (one hypothesis per argument, no hypothesis about another generator, the
carry generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulring-usumcongr-revlist-gen-poly-time"
  (statement := /-- The generator of `umulRing\_usumCongr\_revList` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem umulRing_usumCongr_revList.gen_polyTime (τ : TautFam) {b : α → ℕ} {F G : α → ℕ → BitSeq U}
    {r n : α → ℕ} {π₁ : α → ℕ → List (Derivation U)} (hb : PolyTime b)
    (hF : PolyTime fun p : α × ℕ × ℕ => F p.1 p.2.1 p.2.2)
    (hG : PolyTime fun p : α × ℕ × ℕ => G p.1 p.2.1 p.2.2) (hr : PolyTime r) (hn : PolyTime n)
    (hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => umulRing_usumCongr_revList.gen τ (carryRecGen τ) U (b ξ) (F ξ) (G ξ) (r ξ) (n ξ)
        (π₁ ξ)) := by
  bitseq_cert2 [umulRing_usumCongr_revList.gen, umulRing_usumCongr_revList.pack, usumCongrLaw,
    OpsMulCert.zip_flatMap_rows_eq]

/-- Certificate of `umulRing_usumScale_ppList.gen`: polynomial time in the model of the context, as
a function of its data (one hypothesis per argument, no hypothesis about another generator, the
carry generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulring-usumscale-pplist-gen-poly-time"
  (statement := /-- The generator of `umulRing\_usumScale\_ppList` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem umulRing_usumScale_ppList.gen_polyTime (τ : TautFam) {b : α → ℕ} {a : α → Formula U}
    {j B : α → ℕ} {Z Y : α → BitSeq U} {n : α → ℕ} (_hb : PolyTime b) (_ha : PolyTime a)
    (_hj : PolyTime j) (_hB : PolyTime B) (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hn : PolyTime n)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => umulRing_usumScale_ppList.gen τ (carryRecGen τ) U (b ξ) (a ξ) (j ξ) (B ξ) (Z ξ)
        (Y ξ) (n ξ)) := by
  bitseq_cert2 [umulRing_usumScale_ppList.gen, umulRing_usumScale_ppList.pack]

/-- Certificate of `umulRing_one.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulring-one-gen-poly-time"
  (statement := /-- The generator of `umulRing\_one` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulRing_one.gen_polyTime (τ : TautFam) {b B : α → ℕ} {X : α → BitSeq U} {n : α → ℕ}
    {π₁ : α → List (Derivation U)} (_hb : PolyTime b) (_hB : PolyTime B)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => umulRing_one.gen τ (carryRecGen τ) U (b ξ) (B ξ) (X ξ) (n ξ) (π₁ ξ)) := by
  bitseq_cert2 [umulRing_one.gen, umulRing_one.pack]

/-- Certificate of `umulLeftCommLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulleftcommlaw-gen-poly-time"
  (statement := /-- The generator of `umulLeftCommLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulLeftCommLaw.gen_polyTime (τ : TautFam) {b b' B B' : α → ℕ} {X Z Y : α → BitSeq U}
    {n : α → ℕ} (_hb : PolyTime b) (_hb' : PolyTime b') (_hB : PolyTime B) (_hB' : PolyTime B')
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hn : PolyTime n)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) (_hpow_bp : PolyTime fun ξ => 2 ^ b' ξ) :
    PolyTime
      (fun ξ => umulLeftCommLaw.gen τ (carryRecGen τ) U (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Z ξ) (Y ξ)
        (n ξ)) := by
  bitseq_cert2 [umulLeftCommLaw.gen, umulLeftCommLaw.pack]

/-- Certificate of `umulCommLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulcommlaw-gen-poly-time"
  (statement := /-- The generator of `umulCommLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulCommLaw.gen_polyTime (τ : TautFam) {b b' B B' : α → ℕ} {X Y : α → BitSeq U} {n : α → ℕ}
    (_hb : PolyTime b) (_hb' : PolyTime b') (_hB : PolyTime B) (_hB' : PolyTime B')
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hn : PolyTime n) (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) (_hpow_bp : PolyTime fun ξ => 2 ^ b' ξ)
    :
    PolyTime
      (fun ξ => umulCommLaw.gen τ (carryRecGen τ) U (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Y ξ) (n ξ)) :=
      by
  bitseq_cert2 [umulCommLaw.gen, umulCommLaw.pack]

/-- Certificate of `umulAssocLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulassoclaw-gen-poly-time"
  (statement := /-- The generator of `umulAssocLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulAssocLaw.gen_polyTime (τ : TautFam) {b₁ b₂ b₃ B₁ B₂ : α → ℕ} {X Y Z : α → BitSeq U}
    {n : α → ℕ} (hb₁ : PolyTime b₁) (hb₂ : PolyTime b₂) (hb₃ : PolyTime b₃) (hB₁ : PolyTime B₁)
    (hB₂ : PolyTime B₂) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hn : PolyTime n) (hpow_b₁ : PolyTime fun ξ => 2 ^ b₁ ξ)
    (hpow_b₂ : PolyTime fun ξ => 2 ^ b₂ ξ) (hpow_b₃ : PolyTime fun ξ => 2 ^ b₃ ξ) :
    PolyTime
      (fun ξ => umulAssocLaw.gen τ (carryRecGen τ) U (b₁ ξ) (b₂ ξ) (b₃ ξ) (B₁ ξ) (B₂ ξ) (X ξ) (Y ξ)
        (Z ξ) (n ξ)) := by
  bitseq_cert2 [umulAssocLaw.gen, umulAssocLaw.pack]

end

end ArithImpl

end TC0SubExp
