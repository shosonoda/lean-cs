import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Arith.AddLawsUnsignedCert

/-!
# Certificates of the generators of `Arith/AddLawsSigned.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/AddLawsSigned.lean`, in its order, with the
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

omit [DecidableEq U] in
/-- The conclusions of an instance of a constant law under a vector of atoms (`Law.subst ![…]`). -/
private theorem law_subst_concl_polyTime {q : ℕ} (La : Law (Fin q))
    {θ : α → Fin q → Formula U} (hθ : ∀ v, PolyTime fun x => θ x v) :
    PolyTime (fun x => (La.subst (θ x)).concl) :=
  PolyTime.substDerivation_const hθ La.concl

/-- Certificate of `partsHighLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:partshighlaw-gen-poly-time"
  (statement := /-- The generator of `partsHighLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem partsHighLaw.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {n : α → ℕ} (hB : PolyTime B) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hn : PolyTime n) :
    PolyTime (fun ξ => partsHighLaw.gen τ U (B ξ) (x ξ) (n ξ)) := by
  have hθ : ∀ v, PolyTime fun ξ => (![(x ξ).sign] : Fin 1 → Formula U) v :=
    fun v => PolyTime.vecCons v hx_sign (fun w => w.elim0)
  have h1 := law_subst_concl_polyTime partsHighLaw.abs hθ
  have h2 : PolyTime fun ξ => partsHighLaw.inst τ (x ξ) := PolyTime.substEach_const hθ _
  simp only [partsHighLaw.gen, partsHighLaw.pack]
  fun_prop

/-- Certificate of `partsNonnegLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:partsnonneglaw-gen-poly-time"
  (statement := /-- The generator of `partsNonnegLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem partsNonnegLaw.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {n : α → ℕ} (_hB : PolyTime B) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hn : PolyTime n) :
    PolyTime (fun ξ => partsNonnegLaw.gen τ U (B ξ) (x ξ) (n ξ)) := by
  have hm : PolyTime fun p : α × ℕ => magSeq (x p.1) p.2 := by fun_prop
  have hθ : ∀ v, PolyTime fun p : α × ℕ =>
      (![(x p.1).sign, magSeq (x p.1) p.2] : Fin 2 → Formula U) v :=
    fun v => PolyTime.vecCons v (by fun_prop) (fun w => PolyTime.vecCons w hm (fun u => u.elim0))
  have h1 := law_subst_concl_polyTime partsNonnegLaw.abs hθ
  have h2 := PolyTime.substEach_const hθ (partsNonnegLaw.abs.validGen (τ 2) [0, 1])
  have h3 : PolyTime fun ξ => partsNonnegLaw.inst τ (x ξ) (n ξ) := by
    unfold partsNonnegLaw.inst
    fun_prop
  simp only [partsNonnegLaw.gen, partsNonnegLaw.pack]
  fun_prop

/-- Certificate of `partsNegLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:partsneglaw-gen-poly-time"
  (statement := /-- The generator of `partsNegLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem partsNegLaw.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {n : α → ℕ} (_hB : PolyTime B) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hn : PolyTime n) :
    PolyTime (fun ξ => partsNegLaw.gen τ U (B ξ) (x ξ) (n ξ)) := by
  have hm : PolyTime fun p : α × ℕ => magSeq (x p.1) p.2 := by fun_prop
  have hθ : ∀ v, PolyTime fun p : α × ℕ =>
      (![(x p.1).sign, magSeq (x p.1) p.2] : Fin 2 → Formula U) v :=
    fun v => PolyTime.vecCons v (by fun_prop) (fun w => PolyTime.vecCons w hm (fun u => u.elim0))
  have h1 := law_subst_concl_polyTime partsNegLaw.abs hθ
  have h2 := PolyTime.substEach_const hθ (partsNegLaw.abs.validGen (τ 2) [0, 1])
  have h3 : PolyTime fun ξ => partsNegLaw.inst τ (x ξ) (n ξ) := by
    unfold partsNegLaw.inst
    fun_prop
  simp only [partsNegLaw.gen, partsNegLaw.pack]
  fun_prop

/-- Certificate of `partsNonneg.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:partsnonneg-gen-poly-time"
  (statement := /-- The generator of `partsNonneg` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem partsNonneg.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {n : α → ℕ} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hn : PolyTime n) :
    PolyTime (fun ξ => partsNonneg.gen τ U (B ξ) (x ξ) (n ξ)) := by
  bitseq_cert2 [partsNonneg.gen, partsNonneg.pack]

/-- Certificate of `partsNeg.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:partsneg-gen-poly-time"
  (statement := /-- The generator of `partsNeg` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem partsNeg.gen_polyTime (τ : TautFam) {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}
    {n : α → ℕ} (_hB : PolyTime B) (_hx_sign : PolyTime fun ξ => (x ξ).sign)
    (_hx_mags : PolyTime fun ξ => (x ξ).mags) (_hn : PolyTime n) :
    PolyTime (fun ξ => partsNeg.gen τ U (B ξ) (x ξ) (n ξ)) := by
  bitseq_cert2 [partsNeg.gen, partsNeg.pack]

/-- Certificate of `normCanLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:normcanlaw-gen-poly-time"
  (statement := /-- The generator of `normCanLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem normCanLaw.gen_polyTime (τ : TautFam) {P N : α → BitSeq U} {W : α → ℕ}
    (_hP : PolyTime fun p : α × ℕ => P p.1 p.2) (_hN : PolyTime fun p : α × ℕ => N p.1 p.2)
    (_hW : PolyTime W) :
    PolyTime (fun ξ => normCanLaw.gen τ (carryRecGen τ) U (P ξ) (N ξ) (W ξ)) := by
  bitseq_cert2 [normCanLaw.gen, normCanLaw.pack]

/-- Certificate of `repCaseLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:repcaselaw-gen-poly-time"
  (statement := /-- The generator of `repCaseLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem repCaseLaw.gen_polyTime (τ : TautFam) {Q Z X Y : α → BitSeq U} {W n : α → ℕ}
    (_hQ : PolyTime fun p : α × ℕ => Q p.1 p.2) (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hW : PolyTime W) (_hn : PolyTime n) :
    PolyTime (fun ξ => repCaseLaw.gen τ (carryRecGen τ) U (Q ξ) (Z ξ) (X ξ) (Y ξ) (W ξ) (n ξ)) := by
  bitseq_cert2 [repCaseLaw.gen, repCaseLaw.pack]

/-- Certificate of `normRep_neg.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:normrep-neg-gen-poly-time"
  (statement := /-- The generator of `normRep\_neg` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem normRep_neg.gen_polyTime (τ : TautFam) {P N : α → BitSeq U} {W n : α → ℕ}
    (_hP : PolyTime fun p : α × ℕ => P p.1 p.2) (_hN : PolyTime fun p : α × ℕ => N p.1 p.2)
    (_hW : PolyTime W) (_hn : PolyTime n) :
    PolyTime (fun ξ => normRep_neg.gen τ (carryRecGen τ) U (P ξ) (N ξ) (W ξ) (n ξ)) := by
  bitseq_cert2 [normRep_neg.gen, normRep_neg.pack]

/-- Certificate of `normRep_nonneg.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:normrep-nonneg-gen-poly-time"
  (statement := /-- The generator of `normRep\_nonneg` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem normRep_nonneg.gen_polyTime (τ : TautFam) {P N : α → BitSeq U} {W n : α → ℕ}
    (_hP : PolyTime fun p : α × ℕ => P p.1 p.2) (_hN : PolyTime fun p : α × ℕ => N p.1 p.2)
    (_hW : PolyTime W) (_hn : PolyTime n) :
    PolyTime (fun ξ => normRep_nonneg.gen τ (carryRecGen τ) U (P ξ) (N ξ) (W ξ) (n ξ)) := by
  bitseq_cert2 [normRep_nonneg.gen, normRep_nonneg.pack]

/-- Certificate of `normRepLaw_derivable_of_le.gen`: polynomial time in the model of the context, as
a function of its data (one hypothesis per argument, no hypothesis about another generator, the
carry generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:normreplaw-derivable-of-le-gen-poly-time"
  (statement := /-- The generator of `normRepLaw\_derivable\_of\_le` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem normRepLaw_derivable_of_le.gen_polyTime (τ : TautFam) {P N : α → BitSeq U} {W n : α → ℕ}
    (_hP : PolyTime fun p : α × ℕ => P p.1 p.2) (_hN : PolyTime fun p : α × ℕ => N p.1 p.2)
    (_hW : PolyTime W) (_hn : PolyTime n) :
    PolyTime (fun ξ => normRepLaw_derivable_of_le.gen τ (carryRecGen τ) U (P ξ) (N ξ) (W ξ) (n ξ))
      := by
  bitseq_cert2 [normRepLaw_derivable_of_le.gen, normRepLaw_derivable_of_le.pack]

/-- Certificate of `normRepLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:normreplaw-gen-poly-time"
  (statement := /-- The generator of `normRepLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem normRepLaw.gen_polyTime (τ : TautFam) {P N : α → BitSeq U} {W n : α → ℕ}
    (_hP : PolyTime fun p : α × ℕ => P p.1 p.2) (_hN : PolyTime fun p : α × ℕ => N p.1 p.2)
    (_hW : PolyTime W) (_hn : PolyTime n) :
    PolyTime (fun ξ => normRepLaw.gen τ (carryRecGen τ) U (P ξ) (N ξ) (W ξ) (n ξ)) := by
  bitseq_cert2 [normRepLaw.gen, normRepLaw.pack]

/-- Certificate of `uaddSwap.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:uaddswap-gen-poly-time"
  (statement := /-- The generator of `uaddSwap` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem uaddSwap.gen_polyTime (τ : TautFam) {A B C D : α → BitSeq U} {n : α → ℕ}
    (_hA : PolyTime fun p : α × ℕ => A p.1 p.2) (_hB : PolyTime fun p : α × ℕ => B p.1 p.2)
    (_hC : PolyTime fun p : α × ℕ => C p.1 p.2) (_hD : PolyTime fun p : α × ℕ => D p.1 p.2)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => uaddSwap.gen τ (carryRecGen τ) U (A ξ) (B ξ) (C ξ) (D ξ) (n ξ)) := by
  bitseq_cert2 [uaddSwap.gen, uaddSwap.pack]

/-- Certificate of `uaddSwapFirst.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:uaddswapfirst-gen-poly-time"
  (statement := /-- The generator of `uaddSwapFirst` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem uaddSwapFirst.gen_polyTime (τ : TautFam) {A B C D : α → BitSeq U} {n : α → ℕ}
    (_hA : PolyTime fun p : α × ℕ => A p.1 p.2) (_hB : PolyTime fun p : α × ℕ => B p.1 p.2)
    (_hC : PolyTime fun p : α × ℕ => C p.1 p.2) (_hD : PolyTime fun p : α × ℕ => D p.1 p.2)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => uaddSwapFirst.gen τ (carryRecGen τ) U (A ξ) (B ξ) (C ξ) (D ξ) (n ξ)) := by
  bitseq_cert2 [uaddSwapFirst.gen, uaddSwapFirst.pack]

/-- Certificate of `pairTransLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:pairtranslaw-gen-poly-time"
  (statement := /-- The generator of `pairTransLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem pairTransLaw.gen_polyTime (τ : TautFam) {P N P' N' P'' N'' : α → BitSeq U} {n : α → ℕ}
    (_hP : PolyTime fun p : α × ℕ => P p.1 p.2) (_hN : PolyTime fun p : α × ℕ => N p.1 p.2)
    (_hP' : PolyTime fun p : α × ℕ => P' p.1 p.2) (_hN' : PolyTime fun p : α × ℕ => N' p.1 p.2)
    (_hP'' : PolyTime fun p : α × ℕ => P'' p.1 p.2) (_hN'' : PolyTime fun p : α × ℕ => N'' p.1 p.2)
    (_hn : PolyTime n) :
    PolyTime
      (fun ξ => pairTransLaw.gen τ (carryRecGen τ) U (P ξ) (N ξ) (P' ξ) (N' ξ) (P'' ξ) (N'' ξ)
        (n ξ)) := by
  bitseq_cert2 [pairTransLaw.gen, pairTransLaw.pack]

/-- Certificate of `pairAddLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:pairaddlaw-gen-poly-time"
  (statement := /-- The generator of `pairAddLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem pairAddLaw.gen_polyTime (τ : TautFam) {P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' : α → BitSeq U}
    {n : α → ℕ} (_hP₁ : PolyTime fun p : α × ℕ => P₁ p.1 p.2)
    (_hN₁ : PolyTime fun p : α × ℕ => N₁ p.1 p.2) (_hP₁' : PolyTime fun p : α × ℕ => P₁' p.1 p.2)
    (_hN₁' : PolyTime fun p : α × ℕ => N₁' p.1 p.2) (_hP₂ : PolyTime fun p : α × ℕ => P₂ p.1 p.2)
    (_hN₂ : PolyTime fun p : α × ℕ => N₂ p.1 p.2) (_hP₂' : PolyTime fun p : α × ℕ => P₂' p.1 p.2)
    (_hN₂' : PolyTime fun p : α × ℕ => N₂' p.1 p.2) (_hn : PolyTime n) :
    PolyTime
      (fun ξ => pairAddLaw.gen τ (carryRecGen τ) U (P₁ ξ) (N₁ ξ) (P₁' ξ) (N₁' ξ) (P₂ ξ) (N₂ ξ)
        (P₂' ξ) (N₂' ξ) (n ξ)) := by
  bitseq_cert2 [pairAddLaw.gen, pairAddLaw.pack]

/-- Certificate of `sameSignLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:samesignlaw-gen-poly-time"
  (statement := /-- The generator of `sameSignLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem sameSignLaw.gen_polyTime (τ : TautFam) {A Z A' Z' : α → BitSeq U} {n : α → ℕ}
    (_hA : PolyTime fun p : α × ℕ => A p.1 p.2) (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (_hA' : PolyTime fun p : α × ℕ => A' p.1 p.2) (_hZ' : PolyTime fun p : α × ℕ => Z' p.1 p.2)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => sameSignLaw.gen τ (carryRecGen τ) U (A ξ) (Z ξ) (A' ξ) (Z' ξ) (n ξ)) := by
  bitseq_cert2 [sameSignLaw.gen, sameSignLaw.pack]

/-- Certificate of `mixedSignLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:mixedsignlaw-gen-poly-time"
  (statement := /-- The generator of `mixedSignLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem mixedSignLaw.gen_polyTime (τ : TautFam) {B : α → ℕ} {v : (ξ : α) → Interface U (B ξ)}
    {Y : α → BitSeq U} {m : α → ℕ} (_hB : PolyTime B) (_hv_sign : PolyTime fun ξ => (v ξ).sign)
    (_hv_mags : PolyTime fun ξ => (v ξ).mags) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hm : PolyTime m) :
    PolyTime (fun ξ => mixedSignLaw.gen τ (carryRecGen τ) U (B ξ) (v ξ) (Y ξ) (m ξ)) := by
  bitseq_cert2 [mixedSignLaw.gen, mixedSignLaw.pack]

/-- Certificate of `signedUnique_nonneg_nonneg.gen`: polynomial time in the model of the context, as
a function of its data (one hypothesis per argument, no hypothesis about another generator, the
carry generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:signedunique-nonneg-nonneg-gen-poly-time"
  (statement := /-- The generator of `signedUnique\_nonneg\_nonneg` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem signedUnique_nonneg_nonneg.gen_polyTime (τ : TautFam) {B B' : α → ℕ}
    {w : (ξ : α) → Interface U (B ξ)} {w' : (ξ : α) → Interface U (B' ξ)} {m : α → ℕ}
    (_hB : PolyTime B) (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hm : PolyTime m) :
    PolyTime
      (fun ξ => signedUnique_nonneg_nonneg.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (w ξ) (w' ξ) (m ξ))
      := by
  bitseq_cert2 [signedUnique_nonneg_nonneg.gen, signedUnique_nonneg_nonneg.pack]

/-- Certificate of `signedUnique_neg_neg.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:signedunique-neg-neg-gen-poly-time"
  (statement := /-- The generator of `signedUnique\_neg\_neg` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem signedUnique_neg_neg.gen_polyTime (τ : TautFam) {B B' : α → ℕ}
    {w : (ξ : α) → Interface U (B ξ)} {w' : (ξ : α) → Interface U (B' ξ)} {m : α → ℕ}
    (_hB : PolyTime B) (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hm : PolyTime m) :
    PolyTime (fun ξ => signedUnique_neg_neg.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (w ξ) (w' ξ) (m ξ))
      := by
  bitseq_cert2 [signedUnique_neg_neg.gen, signedUnique_neg_neg.pack]

/-- Certificate of `signedUnique_nonneg_neg.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:signedunique-nonneg-neg-gen-poly-time"
  (statement := /-- The generator of `signedUnique\_nonneg\_neg` is polynomial-time, in every model
    of polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem signedUnique_nonneg_neg.gen_polyTime (τ : TautFam) {B B' : α → ℕ}
    {w : (ξ : α) → Interface U (B ξ)} {w' : (ξ : α) → Interface U (B' ξ)} {m : α → ℕ}
    (_hB : PolyTime B) (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hm : PolyTime m) :
    PolyTime
      (fun ξ => signedUnique_nonneg_neg.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (w ξ) (w' ξ) (m ξ)) :=
      by
  bitseq_cert2 [signedUnique_nonneg_neg.gen, signedUnique_nonneg_neg.pack]

/-- Certificate of `signedUnique_neg_nonneg.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:signedunique-neg-nonneg-gen-poly-time"
  (statement := /-- The generator of `signedUnique\_neg\_nonneg` is polynomial-time, in every model
    of polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem signedUnique_neg_nonneg.gen_polyTime (τ : TautFam) {B B' : α → ℕ}
    {w : (ξ : α) → Interface U (B ξ)} {w' : (ξ : α) → Interface U (B' ξ)} {m : α → ℕ}
    (_hB : PolyTime B) (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hm : PolyTime m) :
    PolyTime
      (fun ξ => signedUnique_neg_nonneg.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (w ξ) (w' ξ) (m ξ)) :=
      by
  bitseq_cert2 [signedUnique_neg_nonneg.gen, signedUnique_neg_nonneg.pack]

/-- Certificate of `signedUniqueLawAt.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:signeduniquelawat-gen-poly-time"
  (statement := /-- The generator of `signedUniqueLawAt` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem signedUniqueLawAt.gen_polyTime (τ : TautFam) {B B' : α → ℕ}
    {w : (ξ : α) → Interface U (B ξ)} {w' : (ξ : α) → Interface U (B' ξ)} {m : α → ℕ}
    (_hB : PolyTime B) (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hm : PolyTime m) :
    PolyTime (fun ξ => signedUniqueLawAt.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (w ξ) (w' ξ) (m ξ)) :=
      by
  bitseq_cert2 [signedUniqueLawAt.gen, signedUniqueLawAt.pack]

/-- Certificate of `signedUniqueLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:signeduniquelaw-gen-poly-time"
  (statement := /-- The generator of `signedUniqueLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem signedUniqueLaw.gen_polyTime (τ : TautFam) {B B' : α → ℕ} {w : (ξ : α) → Interface U (B ξ)}
    {w' : (ξ : α) → Interface U (B' ξ)} (_hB : PolyTime B) (_hB' : PolyTime B')
    (_hw_sign : PolyTime fun ξ => (w ξ).sign) (_hw_mags : PolyTime fun ξ => (w ξ).mags)
    (_hw'_sign : PolyTime fun ξ => (w' ξ).sign) (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) :
    PolyTime (fun ξ => signedUniqueLaw.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (w ξ) (w' ξ)) := by
  bitseq_cert2 [signedUniqueLaw.gen, signedUniqueLaw.pack]

/-- Certificate of `repUniqueLawAt.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:repuniquelawat-gen-poly-time"
  (statement := /-- The generator of `repUniqueLawAt` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem repUniqueLawAt.gen_polyTime (τ : TautFam) {B B' : α → ℕ} {w : (ξ : α) → Interface U (B ξ)}
    {w' : (ξ : α) → Interface U (B' ξ)} {P N P' N' : α → BitSeq U} {m : α → ℕ} (_hB : PolyTime B)
    (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hP : PolyTime fun p : α × ℕ => P p.1 p.2)
    (_hN : PolyTime fun p : α × ℕ => N p.1 p.2) (_hP' : PolyTime fun p : α × ℕ => P' p.1 p.2)
    (_hN' : PolyTime fun p : α × ℕ => N' p.1 p.2) (_hm : PolyTime m) :
    PolyTime
      (fun ξ => repUniqueLawAt.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (w ξ) (w' ξ) (P ξ) (N ξ) (P' ξ)
        (N' ξ) (m ξ)) := by
  bitseq_cert2 [repUniqueLawAt.gen, repUniqueLawAt.pack]

/-- Certificate of `repUniqueLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:repuniquelaw-gen-poly-time"
  (statement := /-- The generator of `repUniqueLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem repUniqueLaw.gen_polyTime (τ : TautFam) {B B' : α → ℕ} {w : (ξ : α) → Interface U (B ξ)}
    {w' : (ξ : α) → Interface U (B' ξ)} {P N P' N' : α → BitSeq U} (_hB : PolyTime B)
    (_hB' : PolyTime B') (_hw_sign : PolyTime fun ξ => (w ξ).sign)
    (_hw_mags : PolyTime fun ξ => (w ξ).mags) (_hw'_sign : PolyTime fun ξ => (w' ξ).sign)
    (_hw'_mags : PolyTime fun ξ => (w' ξ).mags) (_hP : PolyTime fun p : α × ℕ => P p.1 p.2)
    (_hN : PolyTime fun p : α × ℕ => N p.1 p.2) (_hP' : PolyTime fun p : α × ℕ => P' p.1 p.2)
    (_hN' : PolyTime fun p : α × ℕ => N' p.1 p.2) :
    PolyTime
      (fun ξ => repUniqueLaw.gen τ (carryRecGen τ) U (B ξ) (B' ξ) (w ξ) (w' ξ) (P ξ) (N ξ) (P' ξ)
        (N' ξ)) := by
  bitseq_cert2 [repUniqueLaw.gen, repUniqueLaw.pack]

end

end ArithImpl

end TC0SubExp
