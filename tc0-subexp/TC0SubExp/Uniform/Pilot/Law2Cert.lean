import TC0SubExp.Uniform.Pilot.Law2
import TC0SubExp.Uniform.Pilot.Law2ToolsCert

/-!
# Certificates of the generators of three more laws (stage U1a, part A)

Written by `script/genpack.py` from the declarations `borrowRec_derivesEach`,
`uaddCommLaw_derivable`, `ultZeroLaw_derivable`, `ultAsymmLaw_derivable` of the
library. The command:

`python3 script/genpack.py --only-cert --wrap "Certificates of the generators of three more laws
(stage U1a, part A)" --import TC0SubExp.Uniform.Pilot.Law2 --import
TC0SubExp.Uniform.Pilot.Law2ToolsCert --lib TC0SubExp/ArithImpl/AddLawsOrder.lean
TC0SubExp/ArithImpl/AddLawsUnsigned.lean borrowRec_derivesEach uaddCommLaw_derivable
ultZeroLaw_derivable ultAsymmLaw_derivable`
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-- Certificate of `borrowRec.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:borrowrec-gen-poly-time"
  (statement := /-- The generator of `borrowRec\_derivesEach` is polynomial-time, in every model of
    polynomial-time computation for the law tools, if the bits of its operands are polynomial-time
    functions of the input and of the position (in unary) and the generators that it calls are
    polynomial-time on the operands that occur. -/)]
theorem borrowRec.gen_polyTime (κ : CarryFam.{0}) {X Y : α → BitSeq U} {i : α → ℕ}
    (hi : PolyTime i) (hg₁ : PolyTime fun p : α × ℕ => κ U (bnot (X p.1)) (Y p.1) p.2) :
    PolyTime (fun x => borrowRec.gen κ U (X x) (Y x) (i x)) := by
  bitseq_cert [borrowRec.gen, borrowRec.pack]

/-- Certificate of `uaddCommLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:uaddcommlaw-gen-poly-time"
  (statement := /-- The generator of `uaddCommLaw\_derivable` is polynomial-time, in every model of
    polynomial-time computation for the law tools, if the bits of its operands are polynomial-time
    functions of the input and of the position (in unary) and the generators that it calls are
    polynomial-time on the operands that occur. -/)]
theorem uaddCommLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y : α → BitSeq U} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => κ U (X p.1) (Y p.1) p.2)
    (hg₂ : PolyTime fun p : α × ℕ => κ U (Y p.1) (X p.1) p.2) :
    PolyTime (fun x => uaddCommLaw.gen τ κ U (X x) (Y x) (n x)) := by
  bitseq_cert [uaddCommLaw.gen, uaddCommLaw.pack]

/-- Certificate of `ultZeroLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:ultzerolaw-gen-poly-time"
  (statement := /-- The generator of `ultZeroLaw\_derivable` is polynomial-time, in every model of
    polynomial-time computation for the law tools, if the bits of its operands are polynomial-time
    functions of the input and of the position (in unary) and the generators that it calls are
    polynomial-time on the operands that occur. -/)]
theorem ultZeroLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y : α → BitSeq U} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => borrowRec.gen κ U (X p.1) (Y p.1) p.2) :
    PolyTime (fun x => ultZeroLaw.gen τ κ U (X x) (Y x) (n x)) := by
  bitseq_cert [ultZeroLaw.gen, ultZeroLaw.pack]

/-- Certificate of `ultAsymmLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:ultasymmlaw-gen-poly-time"
  (statement := /-- The generator of `ultAsymmLaw\_derivable` is polynomial-time, in every model of
    polynomial-time computation for the law tools, if the bits of its operands are polynomial-time
    functions of the input and of the position (in unary) and the generators that it calls are
    polynomial-time on the operands that occur. -/)]
theorem ultAsymmLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y : α → BitSeq U} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => borrowRec.gen κ U (X p.1) (Y p.1) p.2)
    (hg₂ : PolyTime fun p : α × ℕ => borrowRec.gen κ U (Y p.1) (X p.1) p.2) :
    PolyTime (fun x => ultAsymmLaw.gen τ κ U (X x) (Y x) (n x)) := by
  bitseq_cert [ultAsymmLaw.gen, ultAsymmLaw.pack]

end ArithImpl

end TC0SubExp
