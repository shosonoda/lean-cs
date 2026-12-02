import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsMulCert

/-!
# Certificates of the generators of `Arith/AddLawsUnsigned.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/AddLawsUnsigned.lean`, in its order, with the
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

/-- Certificate of `borrowRecLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:borrowreclaw-gen-poly-time"
  (statement := /-- The generator of `borrowRecLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem borrowRecLaw.gen_polyTime (τ : TautFam) {X Y : α → BitSeq U} {i : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hi : PolyTime i) :
    PolyTime (fun ξ => borrowRecLaw.gen τ U (X ξ) (Y ξ) (i ξ)) := by
  bitseq_cert2 [borrowRecLaw.gen, borrowRecLaw.pack]

end

end ArithImpl

end TC0SubExp
