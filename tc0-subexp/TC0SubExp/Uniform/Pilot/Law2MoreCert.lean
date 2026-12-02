import TC0SubExp.Uniform.Pilot.Law2More
import TC0SubExp.Uniform.Pilot.Law2Cert

/-!
# Certificates of the generators of seven further laws (stage U1a, part A)

Written by `script/genpack.py` from the declarations `uaddAssocLaw_derivable`,
`uaddZeroLaw_derivable`, `uaddCancelLaw_derivable`, `uaddEqZeroLaw_derivable`,
`uaddHighLaw_derivable`, `usubAddLaw_derivable`, `ultNonzeroLaw_derivable` of the library. The
command:

`python3 script/genpack.py --only-cert --wrap "Certificates of the generators of seven further laws
(stage U1a, part A)" --import TC0SubExp.Uniform.Pilot.Law2More --import
TC0SubExp.Uniform.Pilot.Law2Cert --rename ultNonzero_cut=ultNonzero_cut_realizes --lib
TC0SubExp/ArithImpl/AddLawsOrder.lean TC0SubExp/ArithImpl/AddLawsUnsigned.lean
uaddAssocLaw_derivable uaddZeroLaw_derivable uaddCancelLaw_derivable uaddEqZeroLaw_derivable
uaddHighLaw_derivable usubAddLaw_derivable ultNonzeroLaw_derivable`
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-- Certificate of `uaddAssocLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:uaddassoclaw-gen-poly-time"
  (statement := /-- The generator of `uaddAssocLaw\_derivable` is polynomial-time, in every model of
    polynomial-time computation for the law tools, if the bits of its operands are polynomial-time
    functions of the input and of the position (in unary) and the generators that it calls are
    polynomial-time on the operands that occur. -/)]
theorem uaddAssocLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y Z : α → BitSeq U}
    {n : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => κ U (X p.1) (Y p.1) p.2)
    (hg₂ : PolyTime fun p : α × ℕ => κ U (uadd (X p.1) (Y p.1)) (Z p.1) p.2)
    (hg₃ : PolyTime fun p : α × ℕ => κ U (Y p.1) (Z p.1) p.2)
    (hg₄ : PolyTime fun p : α × ℕ => κ U (X p.1) (uadd (Y p.1) (Z p.1)) p.2) :
    PolyTime (fun x => uaddAssocLaw.gen τ κ U (X x) (Y x) (Z x) (n x)) := by
  bitseq_cert [uaddAssocLaw.gen, uaddAssocLaw.pack]

/-- Certificate of `uaddZeroLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:uaddzerolaw-gen-poly-time"
  (statement := /-- The generator of `uaddZeroLaw\_derivable` is polynomial-time, in every model of
    polynomial-time computation for the law tools, if the bits of its operands are polynomial-time
    functions of the input and of the position (in unary) and the generators that it calls are
    polynomial-time on the operands that occur. -/)]
theorem uaddZeroLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Z : α → BitSeq U} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => κ U (X p.1) (Z p.1) p.2) :
    PolyTime (fun x => uaddZeroLaw.gen τ κ U (X x) (Z x) (n x)) := by
  bitseq_cert [uaddZeroLaw.gen, uaddZeroLaw.pack]

/-- Certificate of `uaddCancelLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:uaddcancellaw-gen-poly-time"
  (statement := /-- The generator of `uaddCancelLaw\_derivable` is polynomial-time, in every model
    of polynomial-time computation for the law tools, if the bits of its operands are
    polynomial-time functions of the input and of the position (in unary) and the generators that it
    calls are polynomial-time on the operands that occur. -/)]
theorem uaddCancelLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y Z : α → BitSeq U}
    {n : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => κ U (X p.1) (Z p.1) p.2)
    (hg₂ : PolyTime fun p : α × ℕ => κ U (Y p.1) (Z p.1) p.2) :
    PolyTime (fun x => uaddCancelLaw.gen τ κ U (X x) (Y x) (Z x) (n x)) := by
  bitseq_cert [uaddCancelLaw.gen, uaddCancelLaw.pack]

/-- Certificate of `uaddEqZeroLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:uaddeqzerolaw-gen-poly-time"
  (statement := /-- The generator of `uaddEqZeroLaw\_derivable` is polynomial-time, in every model
    of polynomial-time computation for the law tools, if the bits of its operands are
    polynomial-time functions of the input and of the position (in unary) and the generators that it
    calls are polynomial-time on the operands that occur. -/)]
theorem uaddEqZeroLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y : α → BitSeq U} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => κ U (X p.1) (Y p.1) p.2) :
    PolyTime (fun x => uaddEqZeroLaw.gen τ κ U (X x) (Y x) (n x)) := by
  bitseq_cert [uaddEqZeroLaw.gen, uaddEqZeroLaw.pack]

/-- Certificate of `uaddHighLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:uaddhighlaw-gen-poly-time"
  (statement := /-- The generator of `uaddHighLaw\_derivable` is polynomial-time, in every model of
    polynomial-time computation for the law tools, if the bits of its operands are polynomial-time
    functions of the input and of the position (in unary) and the generators that it calls are
    polynomial-time on the operands that occur. -/)]
theorem uaddHighLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y : α → BitSeq U} {W n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hW : PolyTime W) (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => κ U (X p.1) (Y p.1) p.2) :
    PolyTime (fun x => uaddHighLaw.gen τ κ U (X x) (Y x) (W x) (n x)) := by
  bitseq_cert [uaddHighLaw.gen, uaddHighLaw.pack]

/-- Certificate of `usubAddLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:usubaddlaw-gen-poly-time"
  (statement := /-- The generator of `usubAddLaw\_derivable` is polynomial-time, in every model of
    polynomial-time computation for the law tools, if the bits of its operands are polynomial-time
    functions of the input and of the position (in unary) and the generators that it calls are
    polynomial-time on the operands that occur. -/)]
theorem usubAddLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y : α → BitSeq U} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => borrowRec.gen κ U (X p.1) (Y p.1) p.2)
    (hg₂ : PolyTime fun p : α × ℕ => κ U (usub (X p.1) (Y p.1)) (Y p.1) p.2) :
    PolyTime (fun x => usubAddLaw.gen τ κ U (X x) (Y x) (n x)) := by
  bitseq_cert [usubAddLaw.gen, usubAddLaw.pack]

/-- Certificate of `ultNonzeroLaw.gen`: polynomial time in every model for the law tools,
relative to certificates of the called generators on the operands. -/
@[blueprint "uni:ultnonzerolaw-gen-poly-time"
  (statement := /-- The generator of `ultNonzeroLaw\_derivable` is polynomial-time, in every model
    of polynomial-time computation for the law tools, if the bits of its operands are
    polynomial-time functions of the input and of the position (in unary) and the generators that it
    calls are polynomial-time on the operands that occur. -/)]
theorem ultNonzeroLaw.gen_polyTime (τ : TautFam) (κ : CarryFam.{0}) {X Y : α → BitSeq U} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) (hg₁ : PolyTime fun p : α × ℕ => borrowRec.gen κ U (X p.1) (Y p.1) p.2)
    (hg₂ : PolyTime fun p : α × ℕ => borrowRec.gen κ U (Y p.1) (X p.1) p.2) :
    PolyTime (fun x => ultNonzeroLaw.gen τ κ U (X x) (Y x) (n x)) := by
  bitseq_cert [ultNonzeroLaw.gen, ultNonzeroLaw.pack]

end ArithImpl

end TC0SubExp
