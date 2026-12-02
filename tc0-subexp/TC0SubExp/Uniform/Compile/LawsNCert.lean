import TC0SubExp.Uniform.Compile.LawsN
import TC0SubExp.Uniform.Compile.LawsCert
import TC0SubExp.Uniform.Arith

/-!
# Certificates of the 19 erased generators and of the generator fields (stage U4, part P2c)

Each erased generator of `LawsN.lean` is the generator of its twin (`Uniform/Arith/`) at
`U = ℕ` on the erased formal inputs `inputN B t`, so its certificate follows from the
certificates of the twins and of the erased inputs (`LawsCert.lean`).
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

section

variable [PolyTimeFormulaModel] {α : Type} [HasCode α]

/-- The canonicity sequents of the first three erased inputs, as a list. -/
theorem ofFn_canSeq_polyTime {B : α → ℕ} (hB : PolyTime B) :
    PolyTime fun ξ => List.ofFn fun t : Fin 3 => (inputN (B ξ) t).canSeq := by
  simp only [List.ofFn_succ, List.ofFn_zero]
  unfold Interface.canSeq
  fun_prop

/-- Certificate of `addPaddingLawN.gen`. -/
@[fun_prop, blueprint "uni:addpaddinglaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of padding of the sum is polynomial-time as a function
    of its widths (in unary). -/)]
theorem addPaddingLawN.gen_polyTime {B B' : α → ℕ}
    {h : ∀ ξ, B ξ ≤ B' ξ}
    (hB : PolyTime B)
    (hBp : PolyTime B') :
    PolyTime fun ξ => addPaddingLawN.gen (B ξ) (B' ξ) (h ξ) := by
  unfold addPaddingLawN.gen
  fun_prop

/-- Certificate of `addCommLawN.gen`. -/
@[fun_prop, blueprint "uni:addcommlaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of commutativity of the sum is polynomial-time as a function
    of its widths (in unary). -/)]
theorem addCommLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => addCommLawN.gen (B ξ) := by
  unfold addCommLawN.gen
  fun_prop

/-- Certificate of `addAssocLawN.gen`. -/
@[fun_prop, blueprint "uni:addassoclaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of associativity of the sum is polynomial-time as a function
    of its widths (in unary). -/)]
theorem addAssocLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => addAssocLawN.gen (B ξ) := by
  unfold addAssocLawN.gen
  fun_prop

/-- Certificate of `addZeroLawN.gen`. -/
@[fun_prop, blueprint "uni:addzerolaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of the zero of the sum is polynomial-time as a function
    of its widths (in unary). -/)]
theorem addZeroLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => addZeroLawN.gen (B ξ) := by
  unfold addZeroLawN.gen
  fun_prop

/-- Certificate of `addNegLawN.gen`. -/
@[fun_prop, blueprint "uni:addneglaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of the negation is polynomial-time as a function
    of its widths (in unary). -/)]
theorem addNegLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => addNegLawN.gen (B ξ) := by
  unfold addNegLawN.gen
  fun_prop

/-- Certificate of `addNonnegLawN.gen`. -/
@[fun_prop, blueprint "uni:addnonneglaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of the sum of nonnegative numbers is polynomial-time as a function
    of its widths (in unary). -/)]
theorem addNonnegLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => addNonnegLawN.gen (B ξ) := by
  unfold addNonnegLawN.gen
  fun_prop

/-- Certificate of `addEqZeroLawN.gen`. -/
@[fun_prop, blueprint "uni:addeqzerolaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of the sum of nonnegative numbers equal to zero is polynomial-time as a function
    of its widths (in unary). -/)]
theorem addEqZeroLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => addEqZeroLawN.gen (B ξ) := by
  unfold addEqZeroLawN.gen
  fun_prop

/-- Certificate of `mulCanLawN.gen`. -/
@[fun_prop, blueprint "uni:mulcanlaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of canonicity of the product is polynomial-time as a function
    of its widths (in unary). -/)]
theorem mulCanLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => mulCanLawN.gen (B ξ) := by
  unfold mulCanLawN.gen
  fun_prop

/-- Certificate of `mulPaddingLawN.gen`. -/
@[fun_prop, blueprint "uni:mulpaddinglaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of padding of the product is polynomial-time as a function
    of its widths (in unary). -/)]
theorem mulPaddingLawN.gen_polyTime {B B' : α → ℕ}
    {h : ∀ ξ, B ξ ≤ B' ξ}
    (hB : PolyTime B)
    (hBp : PolyTime B') :
    PolyTime fun ξ => mulPaddingLawN.gen (B ξ) (B' ξ) (h ξ) := by
  unfold mulPaddingLawN.gen
  fun_prop

/-- Certificate of `mulOneLawN.gen`. -/
@[fun_prop, blueprint "uni:mulonelaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of the unit of the product is polynomial-time as a function
    of its widths (in unary). -/)]
theorem mulOneLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => mulOneLawN.gen (B ξ) := by
  unfold mulOneLawN.gen
  fun_prop

/-- Certificate of `sqNonnegLawN.gen`. -/
@[fun_prop, blueprint "uni:sqnonneglaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of squares are nonnegative is polynomial-time as a function
    of its widths (in unary). -/)]
theorem sqNonnegLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => sqNonnegLawN.gen (B ξ) := by
  unfold sqNonnegLawN.gen
  fun_prop

/-- Certificate of `mulCommLawN.gen`. -/
@[fun_prop, blueprint "uni:mulcommlaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of commutativity of the product is polynomial-time as a function
    of its widths (in unary). -/)]
theorem mulCommLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => mulCommLawN.gen (B ξ) := by
  unfold mulCommLawN.gen
  fun_prop

/-- Certificate of `mulAssocLawN.gen`. -/
@[fun_prop, blueprint "uni:mulassoclaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of associativity of the product is polynomial-time as a function
    of its widths (in unary). -/)]
theorem mulAssocLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => mulAssocLawN.gen (B ξ) := by
  have h₁ := ofFn_canSeq_polyTime hB
  unfold mulAssocLawN.gen
  fun_prop

/-- Certificate of `mulAddLawN.gen`. -/
@[fun_prop, blueprint "uni:muladdlaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of distributivity is polynomial-time as a function
    of its widths (in unary). -/)]
theorem mulAddLawN.gen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => mulAddLawN.gen (B ξ) := by
  have h₁ := ofFn_canSeq_polyTime hB
  unfold mulAddLawN.gen
  fun_prop

/-- Certificate of `sumCanLawN.gen`. -/
@[fun_prop, blueprint "uni:sumcanlaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of canonicity of the iterated sum is polynomial-time as a function
    of its widths and numbers of inputs (in unary). -/)]
theorem sumCanLawN.gen_polyTime {m B : α → ℕ}
    (hm : PolyTime m)
    (hB : PolyTime B) :
    PolyTime fun ξ => sumCanLawN.gen (m ξ) (B ξ) := by
  have h₁ := ofFn_inputN_sign_polyTime hm hB
  have h₂ := ofFn_inputN_mags_polyTime hm hB
  unfold sumCanLawN.gen
  fun_prop

/-- Certificate of `sumPaddingLawN.gen`. -/
@[fun_prop, blueprint "uni:sumpaddinglaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of padding of the iterated sum is polynomial-time as a function
    of its widths and numbers of inputs (in unary). -/)]
theorem sumPaddingLawN.gen_polyTime {m B B' : α → ℕ}
    {h : ∀ ξ, B ξ ≤ B' ξ}
    (hm : PolyTime m)
    (hB : PolyTime B)
    (hBp : PolyTime B') :
    PolyTime fun ξ => sumPaddingLawN.gen (m ξ) (B ξ) (B' ξ) (h ξ) := by
  have h₁ := ofFn_inputN_sign_polyTime hm hB
  have h₂ := ofFn_inputN_mags_polyTime hm hB
  unfold sumPaddingLawN.gen
  fun_prop

/-- Certificate of `prodCanLawN.gen`. -/
@[fun_prop, blueprint "uni:prodcanlaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of canonicity of the iterated product is polynomial-time as a function
    of its widths and numbers of inputs (in unary). -/)]
theorem prodCanLawN.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {m B : α → ℕ}
    (hm : PolyTime m)
    (hB : PolyTime B) :
    PolyTime fun ξ => prodCanLawN.gen (m ξ) (B ξ) := by
  have h₁ := ofFn_inputN_sign_polyTime hm hB
  have h₂ := ofFn_inputN_mags_polyTime hm hB
  unfold prodCanLawN.gen
  fun_prop

/-- Certificate of `prodPaddingLawN.gen`. -/
@[fun_prop, blueprint "uni:prodpaddinglaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of padding of the iterated product is polynomial-time as a function
    of its widths and numbers of inputs (in unary). -/)]
theorem prodPaddingLawN.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData]
    {m B B' : α → ℕ} {h : ∀ ξ, B ξ ≤ B' ξ}
    (hm : PolyTime m)
    (hB : PolyTime B)
    (hBp : PolyTime B') :
    PolyTime fun ξ => prodPaddingLawN.gen (m ξ) (B ξ) (B' ξ) (h ξ) := by
  have h₁ := ofFn_inputN_sign_polyTime hm hB
  have h₂ := ofFn_inputN_mags_polyTime hm hB
  unfold prodPaddingLawN.gen
  fun_prop

/-- Certificate of `prodSuccLawN.gen`. -/
@[fun_prop, blueprint "uni:prodsucclaw-n-gen-poly-time"
  (statement := /-- The erased generator of
    the law of the recurrence of the iterated product is polynomial-time as a function
    of its widths and numbers of inputs (in unary). -/)]
theorem prodSuccLawN.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {m B : α → ℕ}
    (hm : PolyTime m)
    (hB : PolyTime B) :
    PolyTime fun ξ => prodSuccLawN.gen (m ξ) (B ξ) := by
  unfold prodSuccLawN.gen
  exact prodI_succ.gen_polyTime tautFam hm hB
    (ofFn_inputN_sign_polyTime (n := fun ξ => m ξ + 1) (by fun_prop) hB)
    (ofFn_inputN_mags_polyTime (n := fun ξ => m ξ + 1) (by fun_prop) hB)

/-! ### The generator fields of the instance -/

/-- The field `addCanGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-addcangen-poly-time"
  (statement := /-- The generator field of
    the law `addCan` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_addCanGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.addCanGen (B ξ) := by
  rw [arithPackageGen_addCanGen]
  exact addCanLawN.gen_polyTime hB

/-- The field `addPaddingGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-addpaddinggen-poly-time"
  (statement := /-- The generator field of
    the law `addPadding` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_addPaddingGen_polyTime {B B' : α → ℕ}
    {h : ∀ ξ, B ξ ≤ B' ξ} (hB : PolyTime B) (hBp : PolyTime B') :
    PolyTime fun ξ => arithPackageGen.addPaddingGen (B ξ) (B' ξ) (h ξ) := by
  rw [arithPackageGen_addPaddingGen]
  exact addPaddingLawN.gen_polyTime hB hBp

/-- The field `addCommGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-addcommgen-poly-time"
  (statement := /-- The generator field of
    the law `addComm` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_addCommGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.addCommGen (B ξ) := by
  rw [arithPackageGen_addCommGen]
  exact addCommLawN.gen_polyTime hB

/-- The field `addAssocGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-addassocgen-poly-time"
  (statement := /-- The generator field of
    the law `addAssoc` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_addAssocGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.addAssocGen (B ξ) := by
  rw [arithPackageGen_addAssocGen]
  exact addAssocLawN.gen_polyTime hB

/-- The field `addZeroGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-addzerogen-poly-time"
  (statement := /-- The generator field of
    the law `addZero` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_addZeroGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.addZeroGen (B ξ) := by
  rw [arithPackageGen_addZeroGen]
  exact addZeroLawN.gen_polyTime hB

/-- The field `addNegGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-addneggen-poly-time"
  (statement := /-- The generator field of
    the law `addNeg` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_addNegGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.addNegGen (B ξ) := by
  rw [arithPackageGen_addNegGen]
  exact addNegLawN.gen_polyTime hB

/-- The field `addNonnegGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-addnonneggen-poly-time"
  (statement := /-- The generator field of
    the law `addNonneg` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_addNonnegGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.addNonnegGen (B ξ) := by
  rw [arithPackageGen_addNonnegGen]
  exact addNonnegLawN.gen_polyTime hB

/-- The field `addEqZeroGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-addeqzerogen-poly-time"
  (statement := /-- The generator field of
    the law `addEqZero` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_addEqZeroGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.addEqZeroGen (B ξ) := by
  rw [arithPackageGen_addEqZeroGen]
  exact addEqZeroLawN.gen_polyTime hB

/-- The field `mulCanGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-mulcangen-poly-time"
  (statement := /-- The generator field of
    the law `mulCan` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_mulCanGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.mulCanGen (B ξ) := by
  rw [arithPackageGen_mulCanGen]
  exact mulCanLawN.gen_polyTime hB

/-- The field `mulPaddingGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-mulpaddinggen-poly-time"
  (statement := /-- The generator field of
    the law `mulPadding` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_mulPaddingGen_polyTime {B B' : α → ℕ}
    {h : ∀ ξ, B ξ ≤ B' ξ} (hB : PolyTime B) (hBp : PolyTime B') :
    PolyTime fun ξ => arithPackageGen.mulPaddingGen (B ξ) (B' ξ) (h ξ) := by
  rw [arithPackageGen_mulPaddingGen]
  exact mulPaddingLawN.gen_polyTime hB hBp

/-- The field `mulOneGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-mulonegen-poly-time"
  (statement := /-- The generator field of
    the law `mulOne` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_mulOneGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.mulOneGen (B ξ) := by
  rw [arithPackageGen_mulOneGen]
  exact mulOneLawN.gen_polyTime hB

/-- The field `sqNonnegGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-sqnonneggen-poly-time"
  (statement := /-- The generator field of
    the law `sqNonneg` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_sqNonnegGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.sqNonnegGen (B ξ) := by
  rw [arithPackageGen_sqNonnegGen]
  exact sqNonnegLawN.gen_polyTime hB

/-- The field `mulCommGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-mulcommgen-poly-time"
  (statement := /-- The generator field of
    the law `mulComm` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_mulCommGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.mulCommGen (B ξ) := by
  rw [arithPackageGen_mulCommGen]
  exact mulCommLawN.gen_polyTime hB

/-- The field `mulAssocGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-mulassocgen-poly-time"
  (statement := /-- The generator field of
    the law `mulAssoc` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_mulAssocGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.mulAssocGen (B ξ) := by
  rw [arithPackageGen_mulAssocGen]
  exact mulAssocLawN.gen_polyTime hB

/-- The field `mulAddGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-muladdgen-poly-time"
  (statement := /-- The generator field of
    the law `mulAdd` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_mulAddGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.mulAddGen (B ξ) := by
  rw [arithPackageGen_mulAddGen]
  exact mulAddLawN.gen_polyTime hB

/-- The field `mulEqZeroGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-muleqzerogen-poly-time"
  (statement := /-- The generator field of
    the law `mulEqZero` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_mulEqZeroGen_polyTime {B : α → ℕ}
    (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.mulEqZeroGen (B ξ) := by
  rw [arithPackageGen_mulEqZeroGen]
  exact mulEqZeroLawN.gen_polyTime hB

/-- The field `sumCanGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-sumcangen-poly-time"
  (statement := /-- The generator field of
    the law `sumCan` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_sumCanGen_polyTime {m B : α → ℕ}
    (hm : PolyTime m) (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.sumCanGen (m ξ) (B ξ) := by
  rw [arithPackageGen_sumCanGen]
  exact sumCanLawN.gen_polyTime hm hB

/-- The field `sumPaddingGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-sumpaddinggen-poly-time"
  (statement := /-- The generator field of
    the law `sumPadding` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_sumPaddingGen_polyTime {m B B' : α → ℕ}
    {h : ∀ ξ, B ξ ≤ B' ξ}
    (hm : PolyTime m) (hB : PolyTime B) (hBp : PolyTime B') :
    PolyTime fun ξ => arithPackageGen.sumPaddingGen (m ξ) (B ξ) (B' ξ) (h ξ) := by
  rw [arithPackageGen_sumPaddingGen]
  exact sumPaddingLawN.gen_polyTime hm hB hBp

/-- The field `sumSuccGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-sumsuccgen-poly-time"
  (statement := /-- The generator field of
    the law `sumSucc` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_sumSuccGen_polyTime {m B : α → ℕ}
    (hm : PolyTime m) (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.sumSuccGen (m ξ) (B ξ) := by
  rw [arithPackageGen_sumSuccGen]
  exact sumSuccLawN.gen_polyTime hm hB

/-- The field `prodCanGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-prodcangen-poly-time"
  (statement := /-- The generator field of
    the law `prodCan` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_prodCanGen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {m B : α → ℕ}
    (hm : PolyTime m) (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.prodCanGen (m ξ) (B ξ) := by
  rw [arithPackageGen_prodCanGen]
  exact prodCanLawN.gen_polyTime hm hB

/-- The field `prodPaddingGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-prodpaddinggen-poly-time"
  (statement := /-- The generator field of
    the law `prodPadding` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_prodPaddingGen_polyTime [PolyTimeModPrims] [PolyTimeCRTData]
    {m B B' : α → ℕ} {h : ∀ ξ, B ξ ≤ B' ξ}
    (hm : PolyTime m) (hB : PolyTime B) (hBp : PolyTime B') :
    PolyTime fun ξ => arithPackageGen.prodPaddingGen (m ξ) (B ξ) (B' ξ) (h ξ) := by
  rw [arithPackageGen_prodPaddingGen]
  exact prodPaddingLawN.gen_polyTime hm hB hBp

/-- The field `prodSuccGen` of `arithPackageGen` is polynomial-time. -/
@[blueprint "uni:arithpackagegen-prodsuccgen-poly-time"
  (statement := /-- The generator field of
    the law `prodSucc` of the instance with law generators
    is polynomial-time as a function of its data (in unary). -/)]
theorem arithPackageGen_prodSuccGen_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {m B : α → ℕ}
    (hm : PolyTime m) (hB : PolyTime B) :
    PolyTime fun ξ => arithPackageGen.prodSuccGen (m ξ) (B ξ) := by
  rw [arithPackageGen_prodSuccGen]
  exact prodSuccLawN.gen_polyTime hm hB

end

end ArithImpl

end TC0SubExp
