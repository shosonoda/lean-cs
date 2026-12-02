import TC0SubExp.Uniform.Arith.SumLawsUnsigned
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
import TC0SubExp.Uniform.Arith.CoverCert

/-!
# Certificates of the generators of `Arith/SumLawsUnsigned.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/SumLawsUnsigned.lean`, in its order, with the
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

/-! ### Helpers: lists given by their rows, a constant above a power of two

A list operand `Xs` with a rows hypothesis is rewritten as `OpsSumCert.ofRows R` with `R` a free
variable; `fun_prop` then reindexes the
hypothesis on `R` under any bound index, and the two lemmas below give the rows and the length of
the list. -/

namespace SumLawsUnsignedCert

variable [PolyTimeFormulaModel] {U β : Type} [HasCode U] [HasCode β]

/-- Rows of a list given by its rows. -/
private theorem ofRows_rows_polyTime {R : β → ℕ → List (Formula U)} {i : β → ℕ}
    (hR : PolyTime fun p : β × ℕ => R p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => (OpsSumCert.ofRows (R x)).map fun X => X (i x) := by
  have h : PolyTime fun x =>
      (List.range (R x 0).length).map fun t => (R x (i x)).getD t Formula.bot := by
    have h0 : PolyTime fun x => R x 0 := hR.comp (g := fun x => (x, 0)) (by fun_prop)
    have hi' : PolyTime fun x => R x (i x) := hR.comp (g := fun x => (x, i x)) (by fun_prop)
    fun_prop
  exact h.congr fun x => by simp [OpsSumCert.ofRows, List.map_map, Function.comp_def]

/-- The length of a list given by its rows. -/
private theorem ofRows_length_polyTime {R : β → ℕ → List (Formula U)}
    (hR : PolyTime fun p : β × ℕ => R p.1 p.2) :
    PolyTime fun x => (OpsSumCert.ofRows (R x)).length := by
  have h0 : PolyTime fun x => R x 0 := hR.comp (g := fun x => (x, 0)) (by fun_prop)
  have h : PolyTime fun x => (R x 0).length := by fun_prop
  exact h.congr fun x => by simp [OpsSumCert.ofRows]

omit [PolyTimeFormulaModel] [HasCode U] [HasCode β] in
/-- The binary digits of `a + (2 ^ B - 1)` for `a > 0`, without the power: below `B` those of
`a - 1`, from `B` on those of `(a - 1) / 2 ^ B + 1`, where the quotient is taken by the capped
power `min a (2 ^ B)`. -/
private theorem testBit_add_two_pow_sub_one (a B i : ℕ) (ha : 0 < a) :
    (a + (2 ^ B - 1)).testBit i = if i < B then (a - 1).testBit i
      else ((a - 1) / min a (2 ^ B) + 1).testBit (i - B) := by
  have hp : 0 < 2 ^ B := Nat.two_pow_pos B
  have hc : a + (2 ^ B - 1) = 2 ^ B + (a - 1) := by omega
  rw [hc]
  split_ifs with hi
  · exact Nat.testBit_two_pow_add_gt hi _
  · have hd : (a - 1) / min a (2 ^ B) = (a - 1) / 2 ^ B := by
      rcases le_total a (2 ^ B) with h | h
      · rw [min_eq_left h, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      · rw [min_eq_right h]
    have h2 : (2 ^ B + (a - 1)) / 2 ^ B = (a - 1) / 2 ^ B + 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ hp]
    rw [hd, ← h2, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

/-- The bits of the constant `a + (2 ^ B - 1)` (all three in unary): no hypothesis on `2 ^ B`. -/
private theorem ofNat_add_two_pow_sub_one_polyTime {a B i : β → ℕ} (ha : PolyTime a)
    (hB : PolyTime B) (hi : PolyTime i) :
    PolyTime fun x => (BitSeq.ofNat (a x + (2 ^ B x - 1)) : BitSeq U) (i x) := by
  have h : PolyTime fun x => if a x = 0 then (if i x < B x then (Formula.top : Formula U)
      else Formula.bot) else if i x < B x then (BitSeq.ofNat (a x - 1) : BitSeq U) (i x)
      else (BitSeq.ofNat ((a x - 1) / min (a x) (2 ^ B x) + 1) : BitSeq U) (i x - B x) := by
    fun_prop
  refine h.congr fun x => ?_
  by_cases h0 : a x = 0
  · simp [h0, BitSeq.ofNat]
  · simp only [h0, ite_false, BitSeq.ofNat,
      testBit_add_two_pow_sub_one _ _ _ (Nat.pos_of_ne_zero h0)]
    split_ifs <;> rfl

/-- The binary digit of `a + (2 ^ B - 1)` at a position (all three in unary). -/
private theorem testBit_add_pow_polyTime {a B i : β → ℕ} (ha : PolyTime a) (hB : PolyTime B)
    (hi : PolyTime i) : PolyTime fun x => (a x + (2 ^ B x - 1)).testBit (i x) := by
  have h : PolyTime fun x => if a x = 0 then decide (i x < B x) else if i x < B x then
      (a x - 1).testBit (i x) else ((a x - 1) / min (a x) (2 ^ B x) + 1).testBit (i x - B x) := by
    fun_prop
  refine h.congr fun x => ?_
  by_cases h0 : a x = 0
  · simp [h0, Nat.testBit_two_pow_sub_one]
  · simp only [h0, ite_false, testBit_add_two_pow_sub_one _ _ _ (Nat.pos_of_ne_zero h0)]

/-- `count_iff_ofNat.gen` reads its number only through the digit at the position: a certificate
with a hypothesis on that digit instead of the number in unary. -/
private theorem count_iff_ofNat_ofBit {F : β → Formula U} {c i : β → ℕ}
    {π : β → Derivation U} (hF : PolyTime F) (hc : PolyTime fun x => (c x).testBit (i x))
    (hπ : PolyTime π) :
    PolyTime fun x => count_iff_ofNat.gen (F x) (c x) (i x) (π x) := by
  have h : PolyTime fun x => bif (c x).testBit (i x) then
      [weakenLe.gen [] [(Formula.top : Formula U)] [F x] [Formula.top]
          (thrZero.gen ([] : List (Formula U))),
        weakenLe.gen [] [F x] [Formula.top] [F x] (π x)]
    else
      [weakenLe.gen [F x] [] [F x] [Formula.bot] (π x),
        weakenLe.gen [(Formula.bot : Formula U)] [] [Formula.bot] [F x]
          (rule₀Le.gen ([(Formula.bot : Formula U)] ⟹ []))] := by
    fun_prop
  refine h.congr fun x => ?_
  unfold count_iff_ofNat.gen
  cases hb : (c x).testBit (i x) <;>
    simp [BitSeq.ofNat, hb, tallyVal_ofNat_true.gen, tallyVal_ofNat_false.gen]

omit [PolyTimeFormulaModel] [HasCode U] [HasCode β] in
/-- `count_iff_ofNat.gen` as a case distinction on the digit (the bits of the constant are `⊤`
or `⊥` by that digit). -/
private theorem count_iff_ofNat_eq (F : Formula U) (c i : ℕ) (π : Derivation U) :
    count_iff_ofNat.gen F c i π = bif c.testBit i then
      [weakenLe.gen [] [(Formula.top : Formula U)] [F] [Formula.top]
          (thrZero.gen ([] : List (Formula U))),
        weakenLe.gen [] [F] [Formula.top] [F] π]
    else
      [weakenLe.gen [F] [] [F] [Formula.bot] π,
        weakenLe.gen [(Formula.bot : Formula U)] [] [Formula.bot] [F]
          (rule₀Le.gen ([(Formula.bot : Formula U)] ⟹ []))] := by
  unfold count_iff_ofNat.gen
  cases hb : c.testBit i <;>
    simp [BitSeq.ofNat, hb, tallyVal_ofNat_true.gen, tallyVal_ofNat_false.gen]

/-- `ofNatAddLaw.gen` at the constant `2 ^ B - 1`, through the bits of `a` and the digits of
`a + (2 ^ B - 1)` (named `A`, `t`; `ofNatAddLaw.gen_polyTime` takes both constants in unary). -/
private theorem ofNatAddLaw_bits_polyTime [DecidableEq U] {a B n : β → ℕ} {A : β → BitSeq U}
    {t : β → ℕ → Bool} (hAe : ∀ x, BitSeq.ofNat (a x) = A x)
    (hte : ∀ x i, (a x + (2 ^ B x - 1)).testBit i = t x i)
    (hA : PolyTime fun p : β × ℕ => A p.1 p.2) (ht : PolyTime fun p : β × ℕ => t p.1 p.2)
    (hB : PolyTime B) (hn : PolyTime n) :
    PolyTime fun x => ofNatAddLaw.gen U (a x) (2 ^ B x - 1) (n x) := by
  simp only [ofNatAddLaw.gen, ofNatAddLaw.pack, count_iff_ofNat_eq, hAe, hte]
  clear hAe hte
  fun_prop

omit [PolyTimeFormulaModel] [HasCode U] [HasCode β] in
/-- The binary digits of `k * (2 ^ B - 1)`, without the power: for `k < 2 ^ B` the number is
`2 ^ B * (k - 1) + (2 ^ B - k)`; otherwise it is at most `k ^ 2`. -/
private theorem testBit_mul_two_pow_sub_one (k B i : ℕ) :
    (k * (2 ^ B - 1)).testBit i = if k = 0 then false
      else if k < min (k + 1) (2 ^ B) then
        (if i < B then !(k - 1).testBit i else (k - 1).testBit (i - B))
      else (k * (min (k + 1) (2 ^ B) - 1)).testBit i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  simp only [show k ≠ 0 by omega, ite_false]
  split_ifs with h1 hi
  · have hp : k < 2 ^ B := (lt_min_iff.1 h1).2
    have hP : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have he : k * (2 ^ B - 1) = 2 ^ B * (k - 1) + (2 ^ B - ((k - 1) + 1)) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      zify [hP, (by omega : j + 1 ≤ 2 ^ B)]
      ring
    rw [he, Nat.testBit_two_pow_mul_add _ (by omega)]
    simp [hi, Nat.testBit_two_pow_sub_succ (by omega : k - 1 < 2 ^ B)]
  · have hp : k < 2 ^ B := (lt_min_iff.1 h1).2
    have hP : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have he : k * (2 ^ B - 1) = 2 ^ B * (k - 1) + (2 ^ B - ((k - 1) + 1)) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      zify [hP, (by omega : j + 1 ≤ 2 ^ B)]
      ring
    rw [he, Nat.testBit_two_pow_mul_add _ (by omega)]
    simp [hi]
  · rw [min_eq_right (by rw [lt_min_iff] at h1; omega)]

/-- The binary digit of `k * (2 ^ B - 1)` at a position (all three in unary). -/
private theorem testBit_mul_pow_polyTime {k B i : β → ℕ} (hk : PolyTime k) (hB : PolyTime B)
    (hi : PolyTime i) : PolyTime fun x => (k x * (2 ^ B x - 1)).testBit (i x) := by
  have h : PolyTime fun x => if k x = 0 then false
      else if k x < min (k x + 1) (2 ^ B x) then
        (if i x < B x then !(k x - 1).testBit (i x) else (k x - 1).testBit (i x - B x))
      else (k x * (min (k x + 1) (2 ^ B x) - 1)).testBit (i x) := by
    fun_prop
  exact h.congr fun x => (testBit_mul_two_pow_sub_one _ _ _).symm

/-- The bits of the constant `k * (2 ^ B - 1)`. -/
private theorem ofNat_mul_pow_polyTime {k B i : β → ℕ} (hk : PolyTime k) (hB : PolyTime B)
    (hi : PolyTime i) :
    PolyTime fun x => (BitSeq.ofNat (k x * (2 ^ B x - 1)) : BitSeq U) (i x) := by
  have h : PolyTime fun x => bif (k x * (2 ^ B x - 1)).testBit (i x) then (Formula.top : Formula U)
      else Formula.bot :=
    PolyTime.cond (testBit_mul_pow_polyTime hk hB hi) (PolyTime.const _) (PolyTime.const _)
  refine h.congr fun x => ?_
  simp only [BitSeq.ofNat]
  cases (k x * (2 ^ B x - 1)).testBit (i x) <;> rfl

end SumLawsUnsignedCert

open SumLawsUnsignedCert

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-- Certificate of `of_eq_each.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:of-eq-each-gen-poly-time"
  (statement := /-- The generator of `of\_eq\_each` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.of_eq_each.gen_polyTime {Ps Qs : α → List (Sequent U)}
    {π₁ : α → List (Derivation U)} (_hPs : PolyTime Ps) (_hQs : PolyTime Qs) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.of_eq_each.gen U (Ps ξ) (Qs ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.of_eq_each.gen, _root_.TC0SubExp.PTK.of_eq_each.pack]

/-- Certificate of `iffSeqs_congr_each.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:iffseqs-congr-each-gen-poly-time"
  (statement := /-- The generator of `iffSeqs\_congr\_each` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.iffSeqs_congr_each.gen_polyTime {F G F' G' : α → Formula U}
    {π₁ : α → List (Derivation U)} (_hF : PolyTime F) (_hG : PolyTime G) (_hF' : PolyTime F')
    (_hG' : PolyTime G') (_hπ₁ : PolyTime π₁) :
    PolyTime
      (fun ξ => _root_.TC0SubExp.PTK.iffSeqs_congr_each.gen U (F ξ) (G ξ) (F' ξ) (G' ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.iffSeqs_congr_each.gen,
    _root_.TC0SubExp.PTK.iffSeqs_congr_each.pack]

/-- Certificate of `zero_congr.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:zero-congr-gen-poly-time"
  (statement := /-- The generator of `zero\_congr` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.zero_congr.gen_polyTime {A A' : α → Formula U} {π₁ : α → Derivation U}
    (_hA : PolyTime A) (_hA' : PolyTime A') (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.zero_congr.gen U (A ξ) (A' ξ) (π₁ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.zero_congr.gen, _root_.TC0SubExp.PTK.zero_congr.pack]

/-- Certificate of `uaddSplitLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:uaddsplitlaw-gen-poly-time"
  (statement := /-- The generator of `uaddSplitLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem uaddSplitLaw.gen_polyTime (τ : TautFam) {P R : α → BitSeq U} {a w : α → ℕ}
    (_hP : PolyTime fun p : α × ℕ => P p.1 p.2) (_hR : PolyTime fun p : α × ℕ => R p.1 p.2)
    (_ha : PolyTime a) (_hw : PolyTime w) :
    PolyTime (fun ξ => uaddSplitLaw.gen τ (carryRecGen τ) U (P ξ) (R ξ) (a ξ) (w ξ)) := by
  bitseq_cert2 [uaddSplitLaw.gen, uaddSplitLaw.pack]

/-- Certificate of `uaddDisjoint.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:uadddisjoint-gen-poly-time"
  (statement := /-- The generator of `uaddDisjoint` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem uaddDisjoint.gen_polyTime (τ : TautFam) {P Q Z : α → BitSeq U} {n : α → ℕ}
    {π₁ : α → ℕ → List (Derivation U)} (_hP : PolyTime fun p : α × ℕ => P p.1 p.2)
    (_hQ : PolyTime fun p : α × ℕ => Q p.1 p.2) (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (_hn : PolyTime n) (_hπ₁ : PolyTime fun p : α × ℕ => π₁ p.1 p.2) :
    PolyTime (fun ξ => uaddDisjoint.gen τ (carryRecGen τ) U (P ξ) (Q ξ) (Z ξ) (n ξ) (π₁ ξ)) := by
  bitseq_cert2 [uaddDisjoint.gen, uaddDisjoint.pack]

/-- Certificate of `maskSplit_disjoint.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:masksplit-disjoint-gen-poly-time"
  (statement := /-- The generator of `maskSplit\_disjoint` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem maskSplit_disjoint.gen_polyTime (τ : TautFam) {b : α → ℕ} {X : α → BitSeq U} {i : α → ℕ}
    (_hb : PolyTime b) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hi : PolyTime i) :
    PolyTime (fun ξ => maskSplit_disjoint.gen τ U (b ξ) (X ξ) (i ξ)) := by
  bitseq_cert2 [maskSplit_disjoint.gen, maskSplit_disjoint.pack]

/-- Certificate of `maskSplitLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:masksplitlaw-gen-poly-time"
  (statement := /-- The generator of `maskSplitLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem maskSplitLaw.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {b n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hb : PolyTime b) (_hn : PolyTime n) :
    PolyTime (fun ξ => maskSplitLaw.gen τ (carryRecGen τ) U (X ξ) (b ξ) (n ξ)) := by
  bitseq_cert2 [maskSplitLaw.gen, maskSplitLaw.pack]

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime tallyAddLaw.gen_polyTime

/-- `winCatConsLaw.gen` is polynomial-time **relative to the certificate of the cover generator**
`tallyAdd_cover.gen` (the hypothesis `hcov`, the certificate of a callee of `tallyAddLaw.gen` in
the form of `tallyAddLaw.gen_polyTime`), as a function of the data. -/
theorem winCatConsLaw.gen_polyTime_of_cover (τ : TautFam) {b par : α → ℕ} {X : α → BitSeq U}
    {Xs : α → List (BitSeq U)} {n : α → ℕ} (hb : PolyTime b) (hpar : PolyTime par)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ)
    (hcov : ∀ {β : Type} [HasCode β] {Y : β → BitSeq U} {a c : β → ℕ},
      PolyTime (fun p : β × ℕ => Y p.1 p.2) → PolyTime a → PolyTime c →
      PolyTime (fun x => 2 ^ c x) → PolyTime fun x => tallyAdd_cover.gen (Y x) (a x) (c x)) :
    PolyTime (fun ξ => winCatConsLaw.gen τ (carryRecGen τ) U (b ξ) (par ξ) (X ξ) (Xs ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Xs = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Xs ξ).map fun X => X k, hXs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  have _hc : PolyTime fun p : α × ℕ =>
      tallyAdd_cover.gen (X p.1) ((2 * p.2 + par p.1) * b p.1) (b p.1) :=
    hcov (Y := fun p : α × ℕ => X p.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  bitseq_cert2 [winCatConsLaw.gen, winCatConsLaw.pack]

end

/-- Certificate of `winCatConsLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:wincatconslaw-gen-poly-time"
  (statement := /-- The generator of `winCatConsLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem winCatConsLaw.gen_polyTime (τ : TautFam) {b par : α → ℕ} {X : α → BitSeq U}
    {Xs : α → List (BitSeq U)} {n : α → ℕ} (hb : PolyTime b) (hpar : PolyTime par)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => winCatConsLaw.gen τ (carryRecGen τ) U (b ξ) (par ξ) (X ξ) (Xs ξ) (n ξ)) := by
  exact winCatConsLaw.gen_polyTime_of_cover τ hb hpar hX hXs hn hpow_b
    tallyAdd_cover.gen_polyTime

/-- Certificate of `usumNilLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumnillaw-gen-poly-time"
  (statement := /-- The generator of `usumNilLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumNilLaw.gen_polyTime (τ : TautFam) {b n : α → ℕ} (_hb : PolyTime b) (_hn : PolyTime n) :
    PolyTime (fun ξ => usumNilLaw.gen τ (carryRecGen τ) U (b ξ) (n ξ)) := by
  bitseq_cert2 [usumNilLaw.gen, usumNilLaw.pack]

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime

/-- Certificate of `usumConsLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumconslaw-gen-poly-time"
  (statement := /-- The generator of `usumConsLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumConsLaw.gen_polyTime (τ : TautFam) {b : α → ℕ} {X : α → BitSeq U}
    {Xs : α → List (BitSeq U)} {n : α → ℕ} (hb : PolyTime b)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => usumConsLaw.gen τ (carryRecGen τ) U (b ξ) (X ξ) (Xs ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Xs = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Xs ξ).map fun X => X k, hXs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  bitseq_cert2 [usumConsLaw.gen, usumConsLaw.pack]

end

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime

/-- Certificate of `usumBlockLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumblocklaw-gen-poly-time"
  (statement := /-- The generator of `usumBlockLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumBlockLaw.gen_polyTime (τ : TautFam) {b b' : α → ℕ} {Xs : α → List (BitSeq U)}
    {n : α → ℕ} (hb : PolyTime b) (hb' : PolyTime b')
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) (hpow_bp : PolyTime fun ξ => 2 ^ b' ξ) :
    PolyTime (fun ξ => usumBlockLaw.gen τ (carryRecGen τ) U (b ξ) (b' ξ) (Xs ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Xs = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Xs ξ).map fun X => X k, hXs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  obtain ⟨T, _hT, hS⟩ : ∃ T : α × ℕ → ℕ → List (Formula U),
      PolyTime (fun p : (α × ℕ) × ℕ => T p.1 p.2) ∧
      ∀ ξ t, List.drop ((OpsSumCert.ofRows (R ξ)).length - t) (OpsSumCert.ofRows (R ξ)) =
        OpsSumCert.ofRows (T (ξ, t)) :=
    ⟨fun q k => (List.drop ((OpsSumCert.ofRows (R q.1)).length - q.2)
      (OpsSumCert.ofRows (R q.1))).map fun X => X k, by fun_prop,
      fun _ _ => (OpsSumCert.ofRows_rows _).symm⟩
  obtain ⟨H, hH⟩ : ∃ H : α × ℕ → BitSeq U,
      ∀ ξ t, (OpsSumCert.ofRows (T (ξ, t + 1))).headD BitSeq.zero = H (ξ, t) :=
    ⟨fun q => (OpsSumCert.ofRows (T (q.1, q.2 + 1))).headD BitSeq.zero, fun _ _ => rfl⟩
  have _hH' : PolyTime fun p : (α × ℕ) × ℕ => H p.1 p.2 :=
    (headD_zero_polyTime (Xs := fun q : (α × ℕ) × ℕ => OpsSumCert.ofRows
      (T (q.1.1, q.1.2 + 1))) (i := fun q => q.2) (by fun_prop) (by fun_prop)).congr
      fun p => by rw [← hH]
  simp only [usumBlockLaw.gen, usumBlockLaw.pack, hS, hH]
  clear hS hH
  bitseq_cert2

end

/-- Certificate of `uaddCompl_disjoint.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:uaddcompl-disjoint-gen-poly-time"
  (statement := /-- The generator of `uaddCompl\_disjoint` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem uaddCompl_disjoint.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {B i : α → ℕ}
    {π₁ : α → Derivation U} (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hB : PolyTime B)
    (_hi : PolyTime i) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => uaddCompl_disjoint.gen τ U (X ξ) (B ξ) (i ξ) (π₁ ξ)) := by
  bitseq_cert2 [uaddCompl_disjoint.gen, uaddCompl_disjoint.pack]

/-- Certificate of `uaddComplLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:uaddcompllaw-gen-poly-time"
  (statement := /-- The generator of `uaddComplLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem uaddComplLaw.gen_polyTime (τ : TautFam) {X : α → BitSeq U} {B n : α → ℕ}
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hB : PolyTime B) (_hn : PolyTime n) :
    PolyTime (fun ξ => uaddComplLaw.gen τ (carryRecGen τ) U (X ξ) (B ξ) (n ξ)) := by
  bitseq_cert2 [uaddComplLaw.gen, uaddComplLaw.pack]

/-- Certificate of `uaddHighCancelLaw.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:uaddhighcancellaw-gen-poly-time"
  (statement := /-- The generator of `uaddHighCancelLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem uaddHighCancelLaw.gen_polyTime (τ : TautFam) {U₀ G Z : α → BitSeq U} {W n : α → ℕ}
    (_hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2) (_hG : PolyTime fun p : α × ℕ => G p.1 p.2)
    (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2) (_hW : PolyTime W) (_hn : PolyTime n) :
    PolyTime (fun ξ => uaddHighCancelLaw.gen τ (carryRecGen τ) U (U₀ ξ) (G ξ) (Z ξ) (W ξ) (n ξ)) :=
      by
  bitseq_cert2 [uaddHighCancelLaw.gen, uaddHighCancelLaw.pack]

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime

/-- The certificate of `usumHigh_step.gen` with the constants that it reads named: the bits of `a`
(`A`), of `a + (2 ^ B - 1)` (`C`), and the derivation of the addition of the two constants (`G`).
The datum `a` is not read otherwise, so `a` may be exponential in the input (`usumHighLaw`). -/
private theorem usumHigh_step_core (τ : TautFam) {b : α → ℕ} {X : α → BitSeq U}
    {Ys : α → List (BitSeq U)} {B W a n : α → ℕ} {π₁ π₂ : α → List (Derivation U)}
    {A C : α → BitSeq U} {G : α → List (Derivation U)} (hAe : ∀ ξ, BitSeq.ofNat (a ξ) = A ξ)
    (hCe : ∀ ξ, BitSeq.ofNat (a ξ + (2 ^ B ξ - 1)) = C ξ)
    (hGe : ∀ ξ, ofNatAddLaw.gen U (a ξ) (2 ^ B ξ - 1) (n ξ) = G ξ) (hb : PolyTime b)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hB : PolyTime B)
    (hW : PolyTime W) (hn : PolyTime n) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) (_hA : PolyTime fun p : α × ℕ => A p.1 p.2)
    (_hC : PolyTime fun p : α × ℕ => C p.1 p.2) (_hG : PolyTime G) :
    PolyTime
      (fun ξ => usumHigh_step.gen τ (carryRecGen τ) U (b ξ) (X ξ) (Ys ξ) (B ξ) (W ξ) (a ξ) (n ξ)
        (π₁ ξ) (π₂ ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Ys = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Ys ξ).map fun X => X k, hYs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  simp only [usumHigh_step.gen, usumHigh_step.pack, hCe, hGe, hAe]
  clear hAe hCe hGe
  bitseq_cert2

/-- Certificate of `usumHigh_step.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumhigh-step-gen-poly-time"
  (statement := /-- The generator of `usumHigh\_step` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumHigh_step.gen_polyTime (τ : TautFam) {b : α → ℕ} {X : α → BitSeq U}
    {Ys : α → List (BitSeq U)} {B W a n : α → ℕ} {π₁ π₂ : α → List (Derivation U)} (hb : PolyTime b)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hB : PolyTime B)
    (hW : PolyTime W) (ha : PolyTime a) (hn : PolyTime n) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => usumHigh_step.gen τ (carryRecGen τ) U (b ξ) (X ξ) (Ys ξ) (B ξ) (W ξ) (a ξ) (n ξ)
        (π₁ ξ) (π₂ ξ)) := by
  exact usumHigh_step_core τ (A := fun ξ => BitSeq.ofNat (a ξ))
    (C := fun ξ => BitSeq.ofNat (a ξ + (2 ^ B ξ - 1)))
    (G := fun ξ => ofNatAddLaw.gen U (a ξ) (2 ^ B ξ - 1) (n ξ)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) hb hX hYs hB hW hn hπ₁ hπ₂ hpow_b (by fun_prop)
    (ofNat_add_two_pow_sub_one_polyTime (a := fun p : α × ℕ => a p.1) (B := fun p => B p.1)
      (i := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop))
    (ofNatAddLaw_bits_polyTime (A := fun ξ => BitSeq.ofNat (a ξ))
      (t := fun ξ i => (a ξ + (2 ^ B ξ - 1)).testBit i) (fun _ => rfl) (fun _ _ => rfl)
      (by fun_prop) (testBit_add_pow_polyTime (a := fun p : α × ℕ => a p.1)
        (B := fun p => B p.1) (i := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop))
      hB hn)

end

/-- `usumHigh_step.gen` at the constant `a = k * (2 ^ B - 1)` (the call in `usumHighLaw`), with `k`
in unary: the constants are read through their binary digits. -/
private theorem usumHigh_step_mul_polyTime (τ : TautFam) {b : α → ℕ} {X : α → BitSeq U}
    {Ys : α → List (BitSeq U)} {B W k n : α → ℕ} {π₁ π₂ : α → List (Derivation U)}
    (hb : PolyTime b) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hB : PolyTime B)
    (hW : PolyTime W) (hk : PolyTime k) (hn : PolyTime n) (hπ₁ : PolyTime π₁)
    (hπ₂ : PolyTime π₂) (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => usumHigh_step.gen τ (carryRecGen τ) U (b ξ) (X ξ) (Ys ξ) (B ξ) (W ξ)
        (k ξ * (2 ^ B ξ - 1)) (n ξ) (π₁ ξ) (π₂ ξ)) := by
  have hs : ∀ ξ, k ξ * (2 ^ B ξ - 1) + (2 ^ B ξ - 1) = (k ξ + 1) * (2 ^ B ξ - 1) :=
    fun ξ => (Nat.succ_mul _ _).symm
  have hA : PolyTime fun p : α × ℕ => (BitSeq.ofNat (k p.1 * (2 ^ B p.1 - 1)) : BitSeq U) p.2 :=
    ofNat_mul_pow_polyTime (k := fun p : α × ℕ => k p.1) (B := fun p => B p.1)
      (i := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop)
  have hC : PolyTime fun p : α × ℕ =>
      (BitSeq.ofNat (k p.1 * (2 ^ B p.1 - 1) + (2 ^ B p.1 - 1)) : BitSeq U) p.2 :=
    (ofNat_mul_pow_polyTime (k := fun p : α × ℕ => k p.1 + 1) (B := fun p => B p.1)
      (i := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop)).congr fun p => by
        rw [hs]
  have ht : PolyTime fun p : α × ℕ => (k p.1 * (2 ^ B p.1 - 1) + (2 ^ B p.1 - 1)).testBit p.2 :=
    (testBit_mul_pow_polyTime (k := fun p : α × ℕ => k p.1 + 1) (B := fun p => B p.1)
      (i := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop)).congr fun p => by
        rw [hs]
  exact usumHigh_step_core τ (A := fun ξ => BitSeq.ofNat (k ξ * (2 ^ B ξ - 1)))
    (C := fun ξ => BitSeq.ofNat (k ξ * (2 ^ B ξ - 1) + (2 ^ B ξ - 1)))
    (G := fun ξ => ofNatAddLaw.gen U (k ξ * (2 ^ B ξ - 1)) (2 ^ B ξ - 1) (n ξ)) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hb hX hYs hB hW hn hπ₁ hπ₂ hpow_b hA hC
    (ofNatAddLaw_bits_polyTime (A := fun ξ => BitSeq.ofNat (k ξ * (2 ^ B ξ - 1)))
      (t := fun ξ i => (k ξ * (2 ^ B ξ - 1) + (2 ^ B ξ - 1)).testBit i) (fun _ => rfl)
      (fun _ _ => rfl) hA ht hB hn)

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime usumHigh_step_mul_polyTime

/-- Certificate of `usumHighLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumhighlaw-gen-poly-time"
  (statement := /-- The generator of `usumHighLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumHighLaw.gen_polyTime (τ : TautFam) {b : α → ℕ} {Xs : α → List (BitSeq U)} {B n : α → ℕ}
    (hb : PolyTime b) (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hB : PolyTime B) (hn : PolyTime n) (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => usumHighLaw.gen τ (carryRecGen τ) U (b ξ) (Xs ξ) (B ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Xs = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Xs ξ).map fun X => X k, hXs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  obtain ⟨T, _hT, hS⟩ : ∃ T : α × ℕ → ℕ → List (Formula U),
      PolyTime (fun p : (α × ℕ) × ℕ => T p.1 p.2) ∧
      ∀ ξ t, List.drop ((OpsSumCert.ofRows (R ξ)).length - t) (OpsSumCert.ofRows (R ξ)) =
        OpsSumCert.ofRows (T (ξ, t)) :=
    ⟨fun q k => (List.drop ((OpsSumCert.ofRows (R q.1)).length - q.2)
      (OpsSumCert.ofRows (R q.1))).map fun X => X k, by fun_prop,
      fun _ _ => (OpsSumCert.ofRows_rows _).symm⟩
  obtain ⟨H, hH⟩ : ∃ H : α × ℕ → BitSeq U,
      ∀ ξ t, (OpsSumCert.ofRows (T (ξ, t + 1))).headD BitSeq.zero = H (ξ, t) :=
    ⟨fun q => (OpsSumCert.ofRows (T (q.1, q.2 + 1))).headD BitSeq.zero, fun _ _ => rfl⟩
  have _hH' : PolyTime fun p : (α × ℕ) × ℕ => H p.1 p.2 :=
    (headD_zero_polyTime (Xs := fun q : (α × ℕ) × ℕ => OpsSumCert.ofRows
      (T (q.1.1, q.1.2 + 1))) (i := fun q => q.2) (by fun_prop) (by fun_prop)).congr
      fun p => by rw [← hH]
  obtain ⟨O, hO⟩ : ∃ O : α × ℕ → BitSeq U, ∀ ξ k, BitSeq.ofNat (k * (2 ^ B ξ - 1)) = O (ξ, k) :=
    ⟨fun q => BitSeq.ofNat (q.2 * (2 ^ B q.1 - 1)), fun _ _ => rfl⟩
  have _hO' : PolyTime fun p : (α × ℕ) × ℕ => O p.1 p.2 :=
    (ofNat_mul_pow_polyTime (k := fun p : (α × ℕ) × ℕ => p.1.2) (B := fun p => B p.1.1)
      (i := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop)).congr fun p => by rw [hO]
  have hs : ∀ ξ k, k * (2 ^ B ξ - 1) + (2 ^ B ξ - 1) = (k + 1) * (2 ^ B ξ - 1) :=
    fun _ _ => (Nat.succ_mul _ _).symm
  simp only [usumHighLaw.gen, usumHighLaw.pack, hS, hH, hs, hO]
  clear hS hH hs hO
  bitseq_cert2

end

end

end ArithImpl

end TC0SubExp
