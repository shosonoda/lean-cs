import TC0SubExp.Uniform.Arith.ModLawsOrder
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

/-!
# Certificates of the generators of `Arith/ModLawsOrder.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/ModLawsOrder.lean`, in its order, with the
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

/-- Certificate of `ultConst_ite_of_imp_each.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-ite-of-imp-each-gen-poly-time"
  (statement := /-- The generator of `ultConst\_ite\_of\_imp\_each` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem _root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.gen_polyTime {Ps : α → List (Sequent U)}
    {f : α → Bool} {π₁ : α → List (Derivation U)} (_hPs : PolyTime Ps) (_hf : PolyTime f)
    (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.gen U (Ps ξ) (f ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.gen,
    _root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.pack]

/-- Certificate of `ultConst_of_ite_true_each.gen`: polynomial time in the model of the context, as
a function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-of-ite-true-each-gen-poly-time"
  (statement := /-- The generator of `ultConst\_of\_ite\_true\_each` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem _root_.TC0SubExp.PTK.ultConst_of_ite_true_each.gen_polyTime {Ps Qs : α → List (Sequent U)}
    {f : α → Bool} {π₁ : α → List (Derivation U)} (_hPs : PolyTime Ps) (_hQs : PolyTime Qs)
    (_hf : PolyTime f) (_hπ₁ : PolyTime π₁) :
    PolyTime
      (fun ξ => _root_.TC0SubExp.PTK.ultConst_of_ite_true_each.gen U (Ps ξ) (Qs ξ) (f ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_of_ite_true_each.gen,
    _root_.TC0SubExp.PTK.ultConst_of_ite_true_each.pack]

/-- Certificate of `ultConst_of_ite_false_each.gen`: polynomial time in the model of the context, as
a function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-of-ite-false-each-gen-poly-time"
  (statement := /-- The generator of `ultConst\_of\_ite\_false\_each` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem _root_.TC0SubExp.PTK.ultConst_of_ite_false_each.gen_polyTime {Ps Qs : α → List (Sequent U)}
    {f : α → Bool} {π₁ : α → List (Derivation U)} (_hPs : PolyTime Ps) (_hQs : PolyTime Qs)
    (_hf : PolyTime f) (_hπ₁ : PolyTime π₁) :
    PolyTime
      (fun ξ => _root_.TC0SubExp.PTK.ultConst_of_ite_false_each.gen U (Ps ξ) (Qs ξ) (f ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_of_ite_false_each.gen,
    _root_.TC0SubExp.PTK.ultConst_of_ite_false_each.pack]

/-- Certificate of `ultConst_negR.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-negr-gen-poly-time"
  (statement := /-- The generator of `ultConst\_negR` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_negR.gen_polyTime {A : α → Formula U} {π₁ : α → Derivation U}
    (_hA : PolyTime A) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_negR.gen U (A ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_negR.gen, _root_.TC0SubExp.PTK.ultConst_negR.pack]

/-- Certificate of `ultConst_negL.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-negl-gen-poly-time"
  (statement := /-- The generator of `ultConst\_negL` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_negL.gen_polyTime {A : α → Formula U} {π₁ : α → Derivation U}
    (_hA : PolyTime A) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_negL.gen U (A ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_negL.gen, _root_.TC0SubExp.PTK.ultConst_negL.pack]

/-- Certificate of `ultConst_of_negR.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-of-negr-gen-poly-time"
  (statement := /-- The generator of `ultConst\_of\_negR` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_of_negR.gen_polyTime {A : α → Formula U}
    {π₁ : α → Derivation U} (_hA : PolyTime A) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_of_negR.gen U (A ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_of_negR.gen,
    _root_.TC0SubExp.PTK.ultConst_of_negR.pack]

/-- Certificate of `ultConst_of_negL.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-of-negl-gen-poly-time"
  (statement := /-- The generator of `ultConst\_of\_negL` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_of_negL.gen_polyTime {A : α → Formula U}
    {π₁ : α → Derivation U} (_hA : PolyTime A) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_of_negL.gen U (A ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_of_negL.gen,
    _root_.TC0SubExp.PTK.ultConst_of_negL.pack]

/-- Certificate of `ultConst_mp.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-mp-gen-poly-time"
  (statement := /-- The generator of `ultConst\_mp` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_mp.gen_polyTime {A B : α → Formula U}
    {π₁ π₂ : α → Derivation U} (_hA : PolyTime A) (_hB : PolyTime B) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_mp.gen U (A ξ) (B ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_mp.gen, _root_.TC0SubExp.PTK.ultConst_mp.pack]

/-- Certificate of `ultConst_mt.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-mt-gen-poly-time"
  (statement := /-- The generator of `ultConst\_mt` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_mt.gen_polyTime {A B : α → Formula U}
    {π₁ π₂ : α → Derivation U} (_hA : PolyTime A) (_hB : PolyTime B) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_mt.gen U (A ξ) (B ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_mt.gen, _root_.TC0SubExp.PTK.ultConst_mt.pack]

/-- Certificate of `ultConst_contra.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-contra-gen-poly-time"
  (statement := /-- The generator of `ultConst\_contra` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_contra.gen_polyTime {A : α → Formula U}
    {π₁ π₂ : α → Derivation U} (_hA : PolyTime A) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_contra.gen U (A ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_contra.gen, _root_.TC0SubExp.PTK.ultConst_contra.pack]

/-- Certificate of `ultConst_exfalso.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-exfalso-gen-poly-time"
  (statement := /-- The generator of `ultConst\_exfalso` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_exfalso.gen_polyTime {F : α → Formula U}
    {π₁ : α → Derivation U} (_hF : PolyTime F) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_exfalso.gen U (F ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_exfalso.gen,
    _root_.TC0SubExp.PTK.ultConst_exfalso.pack]

/-- Certificate of `ultConst_contrapose.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-contrapose-gen-poly-time"
  (statement := /-- The generator of `ultConst\_contrapose` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.ultConst_contrapose.gen_polyTime {A B : α → Formula U}
    {π₁ : α → Derivation U} (_hA : PolyTime A) (_hB : PolyTime B) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.ultConst_contrapose.gen U (A ξ) (B ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.ultConst_contrapose.gen,
    _root_.TC0SubExp.PTK.ultConst_contrapose.pack]

/-- Certificate of `ultConst_carryRecLaw.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-carryreclaw-gen-poly-time"
  (statement := /-- The generator of `ultConst\_carryRecLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultConst_carryRecLaw.gen_polyTime (τ : TautFam) {X Y : α → BitSeq U} {i : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hi : PolyTime i) :
    PolyTime (fun ξ => ultConst_carryRecLaw.gen τ U (X ξ) (Y ξ) (i ξ)) := by
  bitseq_cert2 [ultConst_carryRecLaw.gen, ultConst_carryRecLaw.pack]

/-- Certificate of `ultConst_carryRec.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-carryrec-gen-poly-time"
  (statement := /-- The generator of `ultConst\_carryRec` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultConst_carryRec.gen_polyTime (τ : TautFam) {X Y : α → BitSeq U} {i : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hi : PolyTime i) :
    PolyTime (fun ξ => ultConst_carryRec.gen τ U (X ξ) (Y ξ) (i ξ)) := by
  bitseq_cert2 [ultConst_carryRec.gen, ultConst_carryRec.pack]

/-- Certificate of `ultConst_borrowRec.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-borrowrec-gen-poly-time"
  (statement := /-- The generator of `ultConst\_borrowRec` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultConst_borrowRec.gen_polyTime (τ : TautFam) {X Y : α → BitSeq U} {i : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (_hi : PolyTime i) :
    PolyTime (fun ξ => ultConst_borrowRec.gen τ U (X ξ) (Y ξ) (i ξ)) := by
  bitseq_cert2 [ultConst_borrowRec.gen, ultConst_borrowRec.pack]

/-- Certificate of `ultConstMonoLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconstmonolaw-gen-poly-time"
  (statement := /-- The generator of `ultConstMonoLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultConstMonoLaw.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {a a' n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_ha : PolyTime a) (_ha' : PolyTime a')
    (_hn : PolyTime n) :
    PolyTime (fun ξ => ultConstMonoLaw.gen τ U (X ξ) (a ξ) (a' ξ) (n ξ)) := by
  bitseq_cert2 [ultConstMonoLaw.gen, ultConstMonoLaw.pack]

/-- Certificate of `ultAddConstInv.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultaddconstinv-gen-poly-time"
  (statement := /-- The generator of `ultAddConstInv` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultAddConstInv.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {a k i : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_ha : PolyTime a) (_hk : PolyTime k)
    (_hi : PolyTime i) :
    PolyTime (fun ξ => ultAddConstInv.gen τ U (X ξ) (a ξ) (k ξ) (i ξ)) := by
  bitseq_cert2 [ultAddConstInv.gen, ultAddConstInv.pack]

/-- Certificate of `ultAddConstLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultaddconstlaw-gen-poly-time"
  (statement := /-- The generator of `ultAddConstLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultAddConstLaw.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {a k n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_ha : PolyTime a) (_hk : PolyTime k)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => ultAddConstLaw.gen τ U (X ξ) (a ξ) (k ξ) (n ξ)) := by
  bitseq_cert2 [ultAddConstLaw.gen, ultAddConstLaw.pack]

/-- Certificate of `usubAddConst.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:usubaddconst-gen-poly-time"
  (statement := /-- The generator of `usubAddConst` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usubAddConst.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {a k n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_ha : PolyTime a) (_hk : PolyTime k)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => usubAddConst.gen τ U (X ξ) (a ξ) (k ξ) (n ξ)) := by
  bitseq_cert2 [usubAddConst.gen, usubAddConst.pack]

/-- Certificate of `ultConst_borrowZero.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconst-borrowzero-gen-poly-time"
  (statement := /-- The generator of `ultConst\_borrowZero` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultConst_borrowZero.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {c W : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c) (_hW : PolyTime W) :
    PolyTime (fun ξ => ultConst_borrowZero.gen τ U (X ξ) (c ξ) (W ξ)) := by
  bitseq_cert2 [ultConst_borrowZero.gen, ultConst_borrowZero.pack]

/-- Certificate of `usubConstZero.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:usubconstzero-gen-poly-time"
  (statement := /-- The generator of `usubConstZero` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usubConstZero.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {c n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c) (_hn : PolyTime n) :
    PolyTime (fun ξ => usubConstZero.gen τ U (X ξ) (c ξ) (n ξ)) := by
  bitseq_cert2 [usubConstZero.gen, usubConstZero.pack]

/-- Certificate of `ultConstLowLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconstlowlaw-gen-poly-time"
  (statement := /-- The generator of `ultConstLowLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultConstLowLaw.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {W k n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hW : PolyTime W) (_hk : PolyTime k)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => ultConstLowLaw.gen τ U (X ξ) (W ξ) (k ξ) (n ξ)) := by
  bitseq_cert2 [ultConstLowLaw.gen, ultConstLowLaw.pack]

/-- Certificate of `ultConstHighLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:ultconsthighlaw-gen-poly-time"
  (statement := /-- The generator of `ultConstHighLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem ultConstHighLaw.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {W k n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hW : PolyTime W) (_hk : PolyTime k)
    (_hn : PolyTime n) :
    PolyTime (fun ξ => ultConstHighLaw.gen τ U (X ξ) (W ξ) (k ξ) (n ξ)) := by
  bitseq_cert2 [ultConstHighLaw.gen, ultConstHighLaw.pack]

/-- Certificate of `rank_left.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-left-gen-poly-time"
  (statement := /-- The generator of `rank\_left` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_left.gen_polyTime {X : α → BitSeq U} {Q n i : α → ℕ}
    {π₁ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hQ : PolyTime Q)
    (_hn : PolyTime n) (_hi : PolyTime i) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_left.gen U (X ξ) (Q ξ) (n ξ) (i ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_left.gen, _root_.TC0SubExp.PTK.rank_left.pack]

/-- Certificate of `rank_right.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-right-gen-poly-time"
  (statement := /-- The generator of `rank\_right` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_right.gen_polyTime {X : α → BitSeq U} {Q n i : α → ℕ}
    {π₁ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hQ : PolyTime Q)
    (_hn : PolyTime n) (_hi : PolyTime i) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_right.gen U (X ξ) (Q ξ) (n ξ) (i ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_right.gen, _root_.TC0SubExp.PTK.rank_right.pack]

/-- Certificate of `rank_intro.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-intro-gen-poly-time"
  (statement := /-- The generator of `rank\_intro` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_intro.gen_polyTime {X : α → BitSeq U} {Q n i : α → ℕ}
    {π₁ π₂ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hQ : PolyTime Q)
    (_hn : PolyTime n) (_hi : PolyTime i) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_intro.gen U (X ξ) (Q ξ) (n ξ) (i ξ) (π₁ ξ) (π₂ ξ))
      := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_intro.gen, _root_.TC0SubExp.PTK.rank_intro.pack]

/-- Certificate of `rank_geC_of_not_ult.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-gec-of-not-ult-gen-poly-time"
  (statement := /-- The generator of `rank\_geC\_of\_not\_ult` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_geC_of_not_ult.gen_polyTime {X : α → BitSeq U} {c n : α → ℕ}
    {π₁ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c)
    (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_geC_of_not_ult.gen U (X ξ) (c ξ) (n ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_geC_of_not_ult.gen,
    _root_.TC0SubExp.PTK.rank_geC_of_not_ult.pack]

/-- Certificate of `rank_not_geC_of_ult.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-not-gec-of-ult-gen-poly-time"
  (statement := /-- The generator of `rank\_not\_geC\_of\_ult` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_not_geC_of_ult.gen_polyTime {X : α → BitSeq U} {c n : α → ℕ}
    {π₁ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c)
    (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_not_geC_of_ult.gen U (X ξ) (c ξ) (n ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_not_geC_of_ult.gen,
    _root_.TC0SubExp.PTK.rank_not_geC_of_ult.pack]

/-- Certificate of `rank_not_ult_of_geC.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-not-ult-of-gec-gen-poly-time"
  (statement := /-- The generator of `rank\_not\_ult\_of\_geC` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_not_ult_of_geC.gen_polyTime {X : α → BitSeq U} {c n : α → ℕ}
    {π₁ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c)
    (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_not_ult_of_geC.gen U (X ξ) (c ξ) (n ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_not_ult_of_geC.gen,
    _root_.TC0SubExp.PTK.rank_not_ult_of_geC.pack]

/-- Certificate of `rank_ult_of_not_geC.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-ult-of-not-gec-gen-poly-time"
  (statement := /-- The generator of `rank\_ult\_of\_not\_geC` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_ult_of_not_geC.gen_polyTime {X : α → BitSeq U} {c n : α → ℕ}
    {π₁ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c)
    (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_ult_of_not_geC.gen U (X ξ) (c ξ) (n ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_ult_of_not_geC.gen,
    _root_.TC0SubExp.PTK.rank_ult_of_not_geC.pack]

/-- Certificate of `rank_not_geC_of_le.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-not-gec-of-le-gen-poly-time"
  (statement := /-- The generator of `rank\_not\_geC\_of\_le` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_not_geC_of_le.gen_polyTime {X : α → BitSeq U} {c n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c) (_hn : PolyTime n) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_not_geC_of_le.gen U (X ξ) (c ξ) (n ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_not_geC_of_le.gen,
    _root_.TC0SubExp.PTK.rank_not_geC_of_le.pack]

/-- Certificate of `rank_geC_anti.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-gec-anti-gen-poly-time"
  (statement := /-- The generator of `rank\_geC\_anti` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_geC_anti.gen_polyTime {X : α → BitSeq U} {c c' n : α → ℕ}
    {π₁ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c)
    (_hc' : PolyTime c') (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_geC_anti.gen U (X ξ) (c ξ) (c' ξ) (n ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_geC_anti.gen, _root_.TC0SubExp.PTK.rank_geC_anti.pack]

/-- Certificate of `rank_high_contra.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-high-contra-gen-poly-time"
  (statement := /-- The generator of `rank\_high\_contra` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_high_contra.gen_polyTime {X : α → BitSeq U} {c n : α → ℕ}
    {π₁ π₂ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hc : PolyTime c)
    (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.rank_high_contra.gen U (X ξ) (c ξ) (n ξ) (π₁ ξ) (π₂ ξ))
      := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.rank_high_contra.gen,
    _root_.TC0SubExp.PTK.rank_high_contra.pack]

/-- Certificate of `rank_ult_congr_each.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rank-ult-congr-each-gen-poly-time"
  (statement := /-- The generator of `rank\_ult\_congr\_each` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.rank_ult_congr_each.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData]
    {X X' : α → BitSeq U} {n c : α → ℕ} {π₁ : α → List (Derivation U)}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2)
    (hn : PolyTime n) (hc : PolyTime c) (hπ₁ : PolyTime π₁) :
    PolyTime
      (fun ξ => _root_.TC0SubExp.PTK.rank_ult_congr_each.gen U (X ξ) (X' ξ) (n ξ) (c ξ) (π₁ ξ)) :=
      by
  simp only [_root_.TC0SubExp.PTK.rank_ult_congr_each.gen,
    _root_.TC0SubExp.PTK.rank_ult_congr_each.pack]
  have hθ : PolyTime fun p : α × (ℕ ⊕ ℕ) => Sum.elim (X p.1) (BitSeq.ofNat (c p.1)) p.2 :=
    PolyTime.sumElim (by fun_prop)
      (PolyTime.comp (f := fun q : α × ℕ => X q.1 q.2) hX
        (g := fun q : (α × (ℕ ⊕ ℕ)) × ℕ => (q.1.1, q.2)) (by fun_prop)) (by fun_prop)
  have hθ' : PolyTime fun p : α × (ℕ ⊕ ℕ) => Sum.elim (X' p.1) (BitSeq.ofNat (c p.1)) p.2 :=
    PolyTime.sumElim (by fun_prop)
      (PolyTime.comp (f := fun q : α × ℕ => X' q.1 q.2) hX'
        (g := fun q : (α × (ℕ ⊕ ℕ)) × ℕ => (q.1.1, q.2)) (by fun_prop)) (by fun_prop)
  have hς : PolyTime fun p : α × (ℕ ⊕ ℕ) =>
      Sum.elim (fun i => List.take 2 (List.drop (2 * i) (π₁ p.1))) (fun i =>
        List.take 2 (List.drop (2 * i) (List.flatMap
          (fun i => [ax.gen (BitSeq.ofNat (c p.1) i), ax.gen (BitSeq.ofNat (c p.1) i)])
          (List.range (n p.1))))) p.2 :=
    PolyTime.sumElim (by fun_prop) (by fun_prop) (by fun_prop)
  have hC : PolyTime fun ξ =>
      ult (fun i => var (Sum.inl i : ℕ ⊕ ℕ)) (fun i => var (Sum.inr i)) (n ξ) := by fun_prop
  exact iffSeqsSubstCongrFlat.gen_polyTime hθ hθ' hC hς

/-- Certificate of `rankCover_cut.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:rankcover-cut-gen-poly-time"
  (statement := /-- The generator of `rankCover\_cut` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem rankCover_cut.gen_polyTime {T C : α → ℕ → Formula U} {v : α → ℕ} {π₁ π₂ : α → Derivation U}
    (_hT : PolyTime fun p : α × ℕ => T p.1 p.2) (_hC : PolyTime fun p : α × ℕ => C p.1 p.2)
    (_hv : PolyTime v) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => rankCover_cut.gen U (T ξ) (C ξ) (v ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [rankCover_cut.gen, rankCover_cut.pack]

/-- Certificate of `rankOneHotLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator).
Relative to the number of ranks `2 ^ n / Q` (hypothesis `hR`, as in `umodC_polyTime`): the
formulas of the law have `2 ^ n / Q + 1` disjuncts. -/
@[fun_prop, blueprint "uni:rankonehotlaw-gen-poly-time"
  (statement := /-- The generator of `rankOneHotLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem rankOneHotLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {Q n : α → ℕ}
    {X : α → BitSeq U} (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => rankOneHotLaw.gen τ U (Q ξ) (n ξ) (X ξ)) := by
  bitseq_cert2 [rankOneHotLaw.gen, rankOneHotLaw.pack]

/-- Certificate of `umodCaseLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator).
Relative to the number of ranks `2 ^ n / Q` (hypothesis `hR`, as in `umodC_polyTime`): the
formulas of the law have `2 ^ n / Q + 1` disjuncts. -/
@[fun_prop, blueprint "uni:umodcaselaw-gen-poly-time"
  (statement := /-- The generator of `umodCaseLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umodCaseLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {Q n : α → ℕ}
    {X : α → BitSeq U} {i : α → ℕ} (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i)
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodCaseLaw.gen τ U (Q ξ) (n ξ) (X ξ) (i ξ)) := by
  bitseq_cert2 [umodCaseLaw.gen, umodCaseLaw.pack]

set_option maxHeartbeats 400000 in
-- `fun_prop` on the nested operands (`usub`, `uadd`, `umodC`) of the case body of the flat
-- case distinction over the ranks needs about twice the default heartbeats
/-- Certificate of `umodLtLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`).
Relative to the number of ranks `2 ^ n / Q` (hypothesis `hR`, as in `umodC_polyTime`): the
formulas of the law have `2 ^ n / Q + 1` disjuncts. -/
@[fun_prop, blueprint "uni:umodltlaw-gen-poly-time"
  (statement := /-- The generator of `umodLtLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umodLtLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {Q n : α → ℕ}
    {X : α → BitSeq U} (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodLtLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ)) := by
  bitseq_cert2 [umodLtLaw.gen, umodLtLaw.pack]

/-- Certificate of `umodIdLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator).
Relative to the number of ranks `2 ^ n / Q` (hypothesis `hR`, as in `umodC_polyTime`): the
formulas of the law have `2 ^ n / Q + 1` disjuncts. -/
@[fun_prop, blueprint "uni:umodidlaw-gen-poly-time"
  (statement := /-- The generator of `umodIdLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umodIdLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {Q n : α → ℕ}
    {X : α → BitSeq U} (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodIdLaw.gen τ U (Q ξ) (n ξ) (X ξ)) := by
  bitseq_cert2 [umodIdLaw.gen, umodIdLaw.pack]

set_option maxHeartbeats 400000 in
-- `fun_prop` on the nested operands (`usub`, `uadd`, `umodC`) of the case body of the flat
-- case distinction over the ranks needs about twice the default heartbeats
/-- Certificate of `umodAddMulLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`).
Relative to the number of ranks `2 ^ n / Q` (hypothesis `hR`, as in `umodC_polyTime`): the
formulas of the law have `2 ^ n / Q + 1` disjuncts. -/
@[fun_prop, blueprint "uni:umodaddmullaw-gen-poly-time"
  (statement := /-- The generator of `umodAddMulLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umodAddMulLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {Q n : α → ℕ}
    {X : α → BitSeq U} {i : α → ℕ} (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i)
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodAddMulLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ) (i ξ)) := by
  bitseq_cert2 [umodAddMulLaw.gen, umodAddMulLaw.pack]

/-- Certificate of `umodAddLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`).
Relative to the number of ranks `2 ^ n / Q` (hypothesis `hR`, as in `umodC_polyTime`): the
formulas of the law have `2 ^ n / Q + 1` disjuncts. -/
@[fun_prop, blueprint "uni:umodaddlaw-gen-poly-time"
  (statement := /-- The generator of `umodAddLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem umodAddLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData] {Q n : α → ℕ}
    {X Y : α → BitSeq U} (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hR : PolyTime fun ξ => 2 ^ n ξ / Q ξ) :
    PolyTime (fun ξ => umodAddLaw.gen τ (carryRecGen τ) U (Q ξ) (n ξ) (X ξ) (Y ξ)) := by
  bitseq_cert2 [umodAddLaw.gen, umodAddLaw.pack]

end

end ArithImpl

end TC0SubExp
