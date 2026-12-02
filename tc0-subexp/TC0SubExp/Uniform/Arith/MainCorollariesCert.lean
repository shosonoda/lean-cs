import TC0SubExp.Uniform.Arith.MainCorollaries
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
import TC0SubExp.Uniform.Arith.ModLawsOrderCert
import TC0SubExp.Uniform.Arith.MulLawsListCert
import TC0SubExp.Uniform.Arith.MulLawsUnsignedCert
import TC0SubExp.Uniform.Arith.MulLawsRingCert
import TC0SubExp.Uniform.Arith.MulLawsSignedCert
import TC0SubExp.Uniform.Arith.MulLawsCert
import TC0SubExp.Uniform.Arith.ProdLawsResCert
import TC0SubExp.Uniform.Arith.ProdLawsReconCert
import TC0SubExp.Uniform.Arith.ProdLawsMulAuxCert
import TC0SubExp.Uniform.Arith.ProdLawsMulResCert
import TC0SubExp.Uniform.Arith.ProdLawsMulCert
import TC0SubExp.Uniform.Arith.ProdPackageCert

/-!
# Certificates of the generators of `Arith/MainCorollaries.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/MainCorollaries.lean`, in its order, with the
certificate that it is polynomial-time in the model of the context, as a function of its data
(one hypothesis per argument, families
uncurried, no hypothesis about another generator, `@[fun_prop]`, the carry generator at `carryRecGen
τ`). Skeleton written by `script/genpack2.py` (`twin-cert`); a generator without a statement
stands as a `-- NONE:` comment. The generator of the deduction theorem for several discharged
hypotheses (`PTK.addCtxGenMany`, defined in the twin) is certified here, as `addCtxGen` is in
`Pilot/ByCases.lean`.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-- Certificate of `derives_compl_lit.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:derives-compl-lit-gen-poly-time"
  (statement := /-- The generator of `derives\_compl\_lit` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem PTK.derives_compl_lit.gen_polyTime {l : α → U × Bool} (_hl : PolyTime l) :
    PolyTime (fun ξ => PTK.derives_compl_lit.gen U (l ξ)) := by
  bitseq_cert2 [PTK.derives_compl_lit.gen, PTK.derives_compl_lit.pack]

/-- Certificate of one line of `addCtxGenMany` (`addCtxLineMany`). -/
@[fun_prop] theorem _root_.TC0SubExp.PTK.addCtxLineMany.gen_polyTime
    {Γ₀ Δ₀ : α → List (Formula U)} {Ds hs : α → List (Sequent U)}
    {σ : α → Sequent U → Derivation U} {T : α → Sequent U} (hΓ₀ : PolyTime Γ₀)
    (hΔ₀ : PolyTime Δ₀) (hDs : PolyTime Ds) (hσ : PolyTime fun p : α × Sequent U => σ p.1 p.2)
    (hhs : PolyTime hs) (hT : PolyTime T) :
    PolyTime fun ξ => addCtxLineMany (Γ₀ ξ) (Δ₀ ξ) (Ds ξ) (σ ξ) (hs ξ) (T ξ) := by
  have hσT : PolyTime fun ξ => σ ξ (T ξ) :=
    PolyTime.comp (f := fun p : α × Sequent U => σ p.1 p.2) (g := fun ξ => (ξ, T ξ)) hσ
      (by fun_prop)
  simp only [addCtxLineMany]
  fun_prop

/-- Certificate of `addCtxGenMany`, the generator of the deduction theorem for several discharged
hypotheses: polynomial time in the model of the context, as a function of its data (the
derivations of the discharged hypotheses as a family over sequents, uncurried). -/
@[fun_prop, blueprint "uni:addctx-gen-many-poly-time"
  (statement := /-- In a model with lists and the primitives on sequents: the generator of the
    deduction theorem for several discharged hypotheses is polynomial-time in
    $\Gamma_0,\Delta_0,D,\sigma,h,\pi$ (the derivations $\sigma(T)$ of the discharged
    hypotheses as a polynomial-time function of the input and of $T$). -/)]
theorem _root_.TC0SubExp.PTK.addCtxGenMany.gen_polyTime
    {Γ₀ Δ₀ : α → List (Formula U)} {Ds hs : α → List (Sequent U)}
    {σ : α → Sequent U → Derivation U} {π : α → Derivation U} (hΓ₀ : PolyTime Γ₀)
    (hΔ₀ : PolyTime Δ₀) (hDs : PolyTime Ds) (hσ : PolyTime fun p : α × Sequent U => σ p.1 p.2)
    (hhs : PolyTime hs) (hπ : PolyTime π) :
    PolyTime fun ξ => addCtxGenMany (Γ₀ ξ) (Δ₀ ξ) (Ds ξ) (σ ξ) (hs ξ) (π ξ) := by
  have hσ' : PolyTime fun q : (α × Sequent U) × Sequent U => σ q.1.1 q.2 :=
    PolyTime.comp (f := fun p : α × Sequent U => σ p.1 p.2)
      (g := fun q : (α × Sequent U) × Sequent U => (q.1.1, q.2)) hσ (by fun_prop)
  exact PolyTime.flatMap
    (f := fun ξ T => addCtxLineMany (Γ₀ ξ) (Δ₀ ξ) (Ds ξ) (σ ξ) (hs ξ) T)
    (addCtxLineMany.gen_polyTime (σ := fun p : α × Sequent U => σ p.1) (by fun_prop)
      (by fun_prop) (by fun_prop) hσ' (by fun_prop) (by fun_prop)) hπ
-- NONE: of_negUnits.gen: the type of the variables (`Fin n`) depends on the datum `n` (the number
-- of variables of the CNF), and `Fin n` has no code; `addCtxGenMany` above is its only callee
-- without a certificate elsewhere.

end

end ArithImpl

end TC0SubExp
