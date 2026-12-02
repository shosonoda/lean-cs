import TC0SubExp.Uniform.Arith.MulLawsUnsigned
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

/-!
# Certificates of the generators of `Arith/MulLawsUnsigned.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/MulLawsUnsigned.lean`, in its order, with the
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

/-- Certificate of `umulZero_ppList_flatMap.gen`: polynomial time in the model of the context, as
a function of its data. The datum `F : BitSeq U → List (Sequent U)` has no code; it is given by its
values at the members of the list of partial products (`ppList`), the bit sequences
`scaleSeq (X j) j Y` for `j < B`, as a family over the index `j`. -/
@[fun_prop, blueprint "uni:umulzero-pplist-flatmap-gen-poly-time"
  (statement := /-- The generator of `umulZero\_ppList\_flatMap` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary),
    and the sequents $F$ at the partial products $a_j 2^j Y$ ($j<B$) and the derivations of the
    family are polynomial-time functions of the input and of the index $j$. -/)]
theorem umulZero_ppList_flatMap.gen_polyTime {B : α → ℕ} {X Y : α → BitSeq U}
    {F : α → BitSeq U → List (Sequent U)} {π₁ : α → ℕ → List (Derivation U)} (_hB : PolyTime B)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hF : PolyTime fun p : α × ℕ => F p.1 (scaleSeq (X p.1 p.2) p.2 (Y p.1)))
    (_hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime (fun ξ => umulZero_ppList_flatMap.gen U (B ξ) (X ξ) (Y ξ) (F ξ) (π₁ ξ)) := by
  bitseq_cert2 [umulZero_ppList_flatMap.gen, umulZero_ppList_flatMap.pack]

/-- Certificate of `umulCongr_zip.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:umulcongr-zip-gen-poly-time"
  (statement := /-- The generator of `umulCongr\_zip` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulCongr_zip.gen_polyTime {B n b : α → ℕ} {F G : α → ℕ → BitSeq U}
    {π₁ : α → ℕ → List (Derivation U)} (_hB : PolyTime B) (_hn : PolyTime n) (_hb : PolyTime b)
    (_hF : PolyTime fun p : α × ℕ × ℕ => F p.1 p.2.1 p.2.2)
    (_hG : PolyTime fun p : α × ℕ × ℕ => G p.1 p.2.1 p.2.2)
    (_hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime (fun ξ => umulCongr_zip.gen U (B ξ) (n ξ) (b ξ) (F ξ) (G ξ) (π₁ ξ)) := by
  bitseq_cert2 [umulCongr_zip.gen, umulCongr_zip.pack]

/-- Certificate of `umulZeroLeft_scale.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:umulzeroleft-scale-gen-poly-time"
  (statement := /-- The generator of `umulZeroLeft\_scale` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulZeroLeft_scale.gen_polyTime (τ : TautFam) {a : α → Formula U} {j : α → ℕ}
    {Y : α → BitSeq U} {i : α → ℕ} {π₁ : α → Derivation U} (_ha : PolyTime a) (_hj : PolyTime j)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hi : PolyTime i) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => umulZeroLeft_scale.gen τ U (a ξ) (j ξ) (Y ξ) (i ξ) (π₁ ξ)) := by
  bitseq_cert2 [umulZeroLeft_scale.gen, umulZeroLeft_scale.pack]

/-- Certificate of `umulZeroRight_scale.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:umulzeroright-scale-gen-poly-time"
  (statement := /-- The generator of `umulZeroRight\_scale` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulZeroRight_scale.gen_polyTime (τ : TautFam) {a : α → Formula U} {j : α → ℕ}
    {Y : α → BitSeq U} {i : α → ℕ} {π₁ : α → Derivation U} (_ha : PolyTime a) (_hj : PolyTime j)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hi : PolyTime i) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => umulZeroRight_scale.gen τ U (a ξ) (j ξ) (Y ξ) (i ξ) (π₁ ξ)) := by
  bitseq_cert2 [umulZeroRight_scale.gen, umulZeroRight_scale.pack]

/-- Certificate of `umulCongr_scale.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:umulcongr-scale-gen-poly-time"
  (statement := /-- The generator of `umulCongr\_scale` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulCongr_scale.gen_polyTime (τ : TautFam) {a a' : α → Formula U} {j : α → ℕ}
    {Y Y' : α → BitSeq U} {n : α → ℕ} {π₁ π₂ : α → List (Derivation U)} (_ha : PolyTime a)
    (_ha' : PolyTime a') (_hj : PolyTime j) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => umulCongr_scale.gen τ U (a ξ) (a' ξ) (j ξ) (Y ξ) (Y' ξ) (n ξ) (π₁ ξ) (π₂ ξ))
      := by
  bitseq_cert2 [umulCongr_scale.gen, umulCongr_scale.pack]

/-- Certificate of `umulOne_disjoint.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:umulone-disjoint-gen-poly-time"
  (statement := /-- The generator of `umulOne\_disjoint` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulOne_disjoint.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {t i : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_ht : PolyTime t) (_hi : PolyTime i) :
    PolyTime (fun ξ => umulOne_disjoint.gen τ U (X ξ) (t ξ) (i ξ)) := by
  bitseq_cert2 [umulOne_disjoint.gen, umulOne_disjoint.pack]

/-- Certificate of `umulEqZero_cut.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:umuleqzero-cut-gen-poly-time"
  (statement := /-- The generator of `umulEqZero\_cut` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulEqZero_cut.gen_polyTime {X : α → BitSeq U} {B : α → ℕ} {y : α → Formula U}
    {π₁ : α → ℕ → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hB : PolyTime B)
    (_hy : PolyTime y) (_hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime (fun ξ => umulEqZero_cut.gen U (X ξ) (B ξ) (y ξ) (π₁ ξ)) := by
  bitseq_cert2 [umulEqZero_cut.gen, umulEqZero_cut.pack]

/-- Certificate of `umulCongrLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulcongrlaw-gen-poly-time"
  (statement := /-- The generator of `umulCongrLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulCongrLaw.gen_polyTime (τ : TautFam) {b B : α → ℕ} {X X' Y Y' : α → BitSeq U} {n : α → ℕ}
    (_hb : PolyTime b) (_hB : PolyTime B) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2) (_hn : PolyTime n)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => umulCongrLaw.gen τ (carryRecGen τ) U (b ξ) (B ξ) (X ξ) (X' ξ) (Y ξ) (Y' ξ) (n ξ)) :=
      by
  bitseq_cert2 [umulCongrLaw.gen, umulCongrLaw.pack]

/-- Certificate of `umulZeroLeftLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulzeroleftlaw-gen-poly-time"
  (statement := /-- The generator of `umulZeroLeftLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulZeroLeftLaw.gen_polyTime (τ : TautFam) {b B : α → ℕ} {X Y : α → BitSeq U} {n : α → ℕ}
    (hb : PolyTime b) (hB : PolyTime B) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => umulZeroLeftLaw.gen τ (carryRecGen τ) U (b ξ) (B ξ) (X ξ) (Y ξ) (n ξ)) := by
  bitseq_cert2 [umulZeroLeftLaw.gen, umulZeroLeftLaw.pack]

/-- Certificate of `umulZeroRightLaw.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulzerorightlaw-gen-poly-time"
  (statement := /-- The generator of `umulZeroRightLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulZeroRightLaw.gen_polyTime (τ : TautFam) {b B : α → ℕ} {X Y : α → BitSeq U} {n : α → ℕ}
    (hb : PolyTime b) (hB : PolyTime B) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => umulZeroRightLaw.gen τ (carryRecGen τ) U (b ξ) (B ξ) (X ξ) (Y ξ) (n ξ)) := by
  bitseq_cert2 [umulZeroRightLaw.gen, umulZeroRightLaw.pack]

/-- Certificate of `umulAddLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umuladdlaw-gen-poly-time"
  (statement := /-- The generator of `umulAddLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulAddLaw.gen_polyTime (τ : TautFam) {b B : α → ℕ} {X Y Z : α → BitSeq U} {n : α → ℕ}
    (_hb : PolyTime b) (_hB : PolyTime B) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (_hn : PolyTime n) (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => umulAddLaw.gen τ (carryRecGen τ) U (b ξ) (B ξ) (X ξ) (Y ξ) (Z ξ) (n ξ)) := by
  bitseq_cert2 [umulAddLaw.gen, umulAddLaw.pack]

/-- Certificate of `umulHighLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulhighlaw-gen-poly-time"
  (statement := /-- The generator of `umulHighLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulHighLaw.gen_polyTime (τ : TautFam) {b B : α → ℕ} {X Y : α → BitSeq U} {B' n : α → ℕ}
    (_hb : PolyTime b) (_hB : PolyTime B) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hB' : PolyTime B') (_hn : PolyTime n)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => umulHighLaw.gen τ (carryRecGen τ) U (b ξ) (B ξ) (X ξ) (Y ξ) (B' ξ) (n ξ)) :=
      by
  bitseq_cert2 [umulHighLaw.gen, umulHighLaw.pack]

/-- Certificate of `umulOneLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulonelaw-gen-poly-time"
  (statement := /-- The generator of `umulOneLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulOneLaw.gen_polyTime (τ : TautFam) {b B : α → ℕ} {X : α → BitSeq U} {n : α → ℕ}
    (_hb : PolyTime b) (_hB : PolyTime B) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hn : PolyTime n) (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => umulOneLaw.gen τ (carryRecGen τ) U (b ξ) (B ξ) (X ξ) (n ξ)) := by
  bitseq_cert2 [umulOneLaw.gen, umulOneLaw.pack]

/-- Certificate of `umulWidthLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umulwidthlaw-gen-poly-time"
  (statement := /-- The generator of `umulWidthLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulWidthLaw.gen_polyTime (τ : TautFam) {b b' B B' : α → ℕ} {X Y : α → BitSeq U} {n : α → ℕ}
    (_hb : PolyTime b) (_hb' : PolyTime b') (_hB : PolyTime B) (_hB' : PolyTime B')
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hn : PolyTime n) (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) (_hpow_bp : PolyTime fun ξ => 2 ^ b' ξ)
    :
    PolyTime
      (fun ξ => umulWidthLaw.gen τ (carryRecGen τ) U (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Y ξ) (n ξ)) :=
      by
  bitseq_cert2 [umulWidthLaw.gen, umulWidthLaw.pack]

/-- Certificate of `umulEqZeroLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:umuleqzerolaw-gen-poly-time"
  (statement := /-- The generator of `umulEqZeroLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umulEqZeroLaw.gen_polyTime (τ : TautFam) {b B : α → ℕ} {X Y : α → BitSeq U} {B' n : α → ℕ}
    (hb : PolyTime b) (hB : PolyTime B) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hB' : PolyTime B') (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => umulEqZeroLaw.gen τ (carryRecGen τ) U (b ξ) (B ξ) (X ξ) (Y ξ) (B' ξ) (n ξ))
      := by
  bitseq_cert2 [umulEqZeroLaw.gen, umulEqZeroLaw.pack, usumEqZeroLaw, OpsSumCert.flatMap_eq_rows]

end

end ArithImpl

end TC0SubExp
