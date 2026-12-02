import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Pilot.CertTools

/-!
# Certificates of the operations of the reduction modulo constants (stage U3, part O)

`fun_prop` lemmas, in the compositional form, for every definition of
`TC0SubExp/ArithImpl/ModDefs.lean` and `ModLawDefs.lean` that returns a formula, a bit sequence,
a list or a law (for a law: its hypotheses and its conclusions).

* Residues modulo a small `q`: `modList` (a recursion on the width, `PolyTime.natRecWrap`),
  `modIs` (a filter of a range), `resIs`. The weights `2 ^ k % q` of `modList` are not bounded
  by a power that the data bound, and the interface has no recursion with an accumulator: the
  modular power of two is a new primitive, `PolyTimeModPrims`, stated for the modulus `q + 1`
  (true for all inputs; on the machine: `k` doublings modulo `q + 1`, all numbers in unary,
  `Bridge.modPrims`). At the modulus `0` Lean's `2 ^ k % 0` is `2 ^ k` and `modList 0 X W` has
  `2 ^ W - 1` formulas: `pow2Mod_polyTime`, `pow2MulMod_polyTime`, `modList_polyTime`,
  `resIs_polyTime` and `resOfNatLaw_concl_polyTime` take the positivity `∀ x, 1 ≤ q x` of the
  modulus (discharged by `bitseq_cert2`'s `cert_disch`). The other laws with residues read
  `resIs q` only for `r < q` (a list over `range q`) and stay unconditional.
* Comparison with a constant: `geC` (the test `c < 2 ^ n` is `c < min (c + 1) (2 ^ n)`, the capped
  power of `SumLawsCountCert.lean`, derived from the bit test `PolyTimeNatPrims`), `rankIs`.
* Reduction modulo a large `Q`: `umodC` is a disjunction over the `2 ^ n / Q + 1` ranks, a number
  that the data do not bound; its certificate takes the hypothesis
  `PolyTime fun x => 2 ^ n x / Q x` on the data (the number of ranks), as the certificates of
  `SumLawsCountCert.lean` take `PolyTime fun x => 2 ^ b x`. The tests `c ≤ 2 ^ n`,
  `i < 2 ^ n / Q`, `i < 2 ^ n / Q + 1` and the capped quotient `min N (2 ^ n / Q)` need no such
  hypothesis (derived from the capped power).
* Laws: `X_hyps_polyTime`, `X_concl_polyTime` for each law `X` of `ModLawDefs.lean`.
* `oneHotSeqs` is certified in `LawCalcIndCert.lean` (`oneHotSeqs_polyTime`).
-/

namespace TC0SubExp

open Formula PTK

/-- The modular power of two on unary numbers, a primitive that the interface classes lack: the
weights `2 ^ k % q` of the weighted list `ArithImpl.modList` (the residues of the positions of a
number modulo `q`). It is stated for the modulus `q + 1`, so that it is true for all inputs: at
the modulus `0` the value `2 ^ k % 0 = 2 ^ k` is exponential in the input
(`Bridge.not_polyT_pow2Mod`). On the machine: `k` doublings modulo `q + 1`
(`Bridge.modPrims`). -/
@[blueprint "uni:poly-time-mod-prims"
  (statement := /-- The \emph{modular power of two} of a model of polynomial-time computation:
    $(q,k)\mapsto2^k\bmod(q+1)$, both numbers in unary, is polynomial-time. (The form
    $2^k\bmod q$ is false at $q=0$, where the value is $2^k$.) -/)]
class PolyTimeModPrims [PolyTimeModel] : Prop where
  /-- The modular power of two modulo `q + 1`, the number `q` first. -/
  pow2Mod : PolyTime fun p : ℕ × ℕ => 2 ^ p.2 % (p.1 + 1)

namespace ArithImpl

namespace OpsModCert

section

variable [PolyTimeLawModel] {α β γ U : Type} [HasCode α] [HasCode β] [HasCode γ] [HasCode U]

/-- The modular power of two modulo a successor (the primitive, for all inputs). -/
@[fun_prop] theorem pow2ModSucc_polyTime [PolyTimeModPrims] {q k : α → ℕ} (hq : PolyTime q)
    (hk : PolyTime k) : PolyTime fun x => 2 ^ k x % (q x + 1) :=
  PolyTime.comp₂ (f := fun q k : ℕ => 2 ^ k % (q + 1)) PolyTimeModPrims.pow2Mod hq hk

/-- The modular power of two of the data, for a positive modulus. -/
@[fun_prop] theorem pow2Mod_polyTime [PolyTimeModPrims] {q k : α → ℕ} (hq1 : ∀ x, 1 ≤ q x)
    (hq : PolyTime q) (hk : PolyTime k) : PolyTime fun x => 2 ^ k x % q x := by
  have h : PolyTime fun x => 2 ^ k x % (q x - 1 + 1) := by fun_prop
  exact h.congr fun x => by rw [Nat.sub_add_cancel (hq1 x)]

/-- A multiple of a power of two modulo a positive `q`. -/
@[fun_prop] theorem pow2MulMod_polyTime [PolyTimeModPrims] {q k s : α → ℕ} (hq1 : ∀ x, 1 ≤ q x)
    (hq : PolyTime q) (hk : PolyTime k) (hs : PolyTime s) :
    PolyTime fun x => 2 ^ k x * s x % q x := by
  have h : PolyTime fun x => 2 ^ k x % q x * s x % q x := by fun_prop (disch := cert_disch)
  exact h.congr fun x => Nat.mod_mul_mod _ _ _

/-- The test `c < 2 ^ n`, from the capped power. -/
@[fun_prop] theorem decide_lt_pow2_polyTime [PolyTimeNatPrims] {c n : α → ℕ} (hc : PolyTime c)
    (hn : PolyTime n) : PolyTime fun x => decide (c x < 2 ^ n x) := by
  have h : PolyTime fun x => decide (c x < min (c x + 1) (2 ^ n x)) := by fun_prop
  exact h.congr fun x => by simp [lt_min_iff]

/-- The test `c ≤ 2 ^ n`, from the capped power. -/
@[fun_prop] theorem decide_le_pow2_polyTime [PolyTimeNatPrims] {c n : α → ℕ} (hc : PolyTime c)
    (hn : PolyTime n) : PolyTime fun x => decide (c x ≤ 2 ^ n x) := by
  have h : PolyTime fun x => decide (c x ≤ min (c x) (2 ^ n x)) := by fun_prop
  exact h.congr fun x => by simp

omit [PolyTimeLawModel] in
/-- The quotient `2 ^ n / Q` capped at `N`, as a count. -/
theorem pow2DivMin_eq (N n Q : ℕ) : min N (2 ^ n / Q) =
    (List.range N).countP fun m => decide (0 < Q) && decide ((m + 1) * Q ≤ 2 ^ n) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · rw [← PTK.SumLawsCountCert.countP_range_lt]
    refine List.countP_congr fun m _ => ?_
    simp only [hQ, decide_true, Bool.true_and, decide_eq_true_eq]
    rw [← Nat.le_div_iff_mul_le hQ]
    omega

/-- The quotient `2 ^ n / Q` capped at `N` (derived from the capped power). -/
@[fun_prop] theorem pow2DivMin_polyTime [PolyTimeNatPrims] {N n Q : α → ℕ} (hN : PolyTime N)
    (hn : PolyTime n) (hQ : PolyTime Q) : PolyTime fun x => min (N x) (2 ^ n x / Q x) := by
  have h : PolyTime fun x => (List.range (N x)).countP fun m =>
      decide (0 < Q x) && decide ((m + 1) * Q x ≤ 2 ^ n x) := by fun_prop
  exact h.congr fun x => (pow2DivMin_eq _ _ _).symm

/-- The test `i < 2 ^ n / Q` (a rank below the number of ranks). -/
@[fun_prop] theorem decide_lt_pow2Div_polyTime [PolyTimeNatPrims] {i n Q : α → ℕ}
    (hi : PolyTime i) (hn : PolyTime n) (hQ : PolyTime Q) :
    PolyTime fun x => decide (i x < 2 ^ n x / Q x) := by
  have h : PolyTime fun x => decide (i x < min (i x + 1) (2 ^ n x / Q x)) := by fun_prop
  exact h.congr fun x => by simp [lt_min_iff]

/-- The test `i < 2 ^ n / Q + 1` (a rank of the reduction modulo `Q`). -/
@[fun_prop] theorem decide_lt_pow2Div_succ_polyTime [PolyTimeNatPrims] {i n Q : α → ℕ}
    (hi : PolyTime i) (hn : PolyTime n) (hQ : PolyTime Q) :
    PolyTime fun x => decide (i x < 2 ^ n x / Q x + 1) := by
  have h : PolyTime fun x => decide (i x < min (i x) (2 ^ n x / Q x) + 1) := by fun_prop
  refine h.congr fun x => ?_
  simp only [decide_eq_decide]
  omega

/-- A number modulo a power of two, from the capped power. -/
@[fun_prop] theorem mod_pow2_polyTime [PolyTimeNatPrims] {c n : α → ℕ} (hc : PolyTime c)
    (hn : PolyTime n) : PolyTime fun x => c x % 2 ^ n x := by
  have h : PolyTime fun x => c x % min (c x + 1) (2 ^ n x) := by fun_prop
  refine h.congr fun x => ?_
  rcases le_or_gt (2 ^ n x) (c x + 1) with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h.le, Nat.mod_eq_of_lt (Nat.lt_succ_self _), Nat.mod_eq_of_lt (by omega)]

/-- A hypothesis on the number of ranks `2 ^ n / Q`, reindexed by a projection (so that
`fun_prop` uses it under a binder). -/
@[fun_prop] theorem pow2Div_comp_fst {Q n : α → ℕ} {g : β → α × γ}
    (hR : PolyTime fun x => 2 ^ n x / Q x) (hg : PolyTime g) :
    PolyTime fun y => 2 ^ n (g y).1 / Q (g y).1 :=
  PolyTime.comp (f := fun x => 2 ^ n x / Q x) hR (PolyTime.fst hg)

variable {X Y X' P : α → BitSeq U} {q r W W' Q n c c' a i j s : α → ℕ}
  {As : α → List (Formula U)}

/-! ### Residues modulo a small constant -/

/-- The weighted list modulo a positive `q` (a recursion on the width). At `q = 0` it has
`2 ^ W - 1` formulas. -/
@[fun_prop] theorem modList_polyTime [PolyTimeModPrims] (hq1 : ∀ x, 1 ≤ q x) (hq : PolyTime q)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hW : PolyTime W) :
    PolyTime fun x => modList (q x) (X x) (W x) := by
  refine PolyTime.natRecWrap (f := fun x => modList (q x) (X x)) (b := fun _ => [])
    (pre := fun x k => List.replicate (2 ^ k % q x) (X x k)) (post := fun _ _ => [])
    (fun _ => rfl) (fun x k => by simp [modList]) (by fun_prop) ?_ (by fun_prop) hW
  fun_prop (disch := cert_disch)

/-- The residue indicator of a list. -/
@[fun_prop] theorem modIs_polyTime (hq : PolyTime q) (hr : PolyTime r) (hAs : PolyTime As) :
    PolyTime fun x => modIs (q x) (r x) (As x) := by
  unfold modIs
  fun_prop

/-- The residue indicator of a bit sequence, for a positive modulus. -/
@[fun_prop] theorem resIs_polyTime [PolyTimeModPrims] (hq1 : ∀ x, 1 ≤ q x) (hq : PolyTime q)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hW : PolyTime W) (hr : PolyTime r) :
    PolyTime fun x => resIs (q x) (X x) (W x) (r x) := by
  unfold resIs
  fun_prop (disch := cert_disch)

omit [PolyTimeLawModel] in
/-- In a list over `range q`, the modulus may be read as `q - 1 + 1` (it is positive there). -/
theorem flatMap_range_pos {β : Type} (q : ℕ) (F : ℕ → ℕ → List β) :
    (List.range q).flatMap (F q) = (List.range q).flatMap (F (q - 1 + 1)) := by
  refine List.flatMap_congr fun r hr => ?_
  rw [Nat.sub_add_cancel (by rw [List.mem_range] at hr; omega)]

omit [PolyTimeLawModel] in
/-- `flatMap_range_pos` for a map. -/
theorem map_range_pos {β : Type} (q : ℕ) (F : ℕ → ℕ → β) :
    (List.range q).map (F q) = (List.range q).map (F (q - 1 + 1)) := by
  refine List.map_congr_left fun r hr => ?_
  rw [Nat.sub_add_cancel (by rw [List.mem_range] at hr; omega)]

/-- A list over `range q` whose members read the modulus `q`: certified at the modulus
`q - 1 + 1` (positive), with no hypothesis on `q`. -/
theorem flatMap_range_pos_polyTime {β : Type} [HasCode β] {F : α → ℕ → ℕ → List β}
    (h : PolyTime fun x => (List.range (q x)).flatMap (F x (q x - 1 + 1))) :
    PolyTime fun x => (List.range (q x)).flatMap (F x (q x)) :=
  h.congr fun _ => (flatMap_range_pos _ _).symm

/-- `flatMap_range_pos_polyTime` for a map. -/
theorem map_range_pos_polyTime {β : Type} [HasCode β] {F : α → ℕ → ℕ → β}
    (h : PolyTime fun x => (List.range (q x)).map (F x (q x - 1 + 1))) :
    PolyTime fun x => (List.range (q x)).map (F x (q x)) :=
  h.congr fun _ => (map_range_pos _ _).symm

/-! ### Comparison with a constant, reduction modulo a large constant -/

/-- The comparison with a constant `c`. -/
@[fun_prop] theorem geC_polyTime [PolyTimeNatPrims] (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hc : PolyTime c) (hn : PolyTime n) : PolyTime fun x => geC (X x) (c x) (n x) := by
  unfold geC
  fun_prop

/-- The rank indicator. -/
@[fun_prop] theorem rankIs_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => rankIs (Q x) (n x) (X x) (i x) := by
  unfold rankIs
  fun_prop

/-- The reduction modulo a constant `Q`: relative to the number of ranks `2 ^ n / Q`. -/
@[fun_prop] theorem umodC_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q) (hn : PolyTime n)
    (hR : PolyTime fun x => 2 ^ n x / Q x) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hj : PolyTime j) : PolyTime fun x => umodC (Q x) (n x) (X x) (j x) := by
  unfold umodC
  fun_prop

/-! ### The laws: hypotheses and conclusions -/

/-- A list with exactly `v` true formulas has the residue `v mod q`: the hypotheses. -/
theorem modIsValLaw_hyps_polyTime (hAs : PolyTime As) (hv : PolyTime v) :
    PolyTime fun x => (modIsValLaw (q x) (r x) (As x) (v x)).hyps := by
  simp only [modIsValLaw]
  fun_prop

/-- A list with exactly `v` true formulas has the residue `v mod q`: the conclusions. -/
theorem modIsValLaw_concl_polyTime (hq : PolyTime q) (hr : PolyTime r)
    (hAs : PolyTime As) (hv : PolyTime v) :
    PolyTime fun x => (modIsValLaw (q x) (r x) (As x) (v x)).concl := by
  simp only [modIsValLaw]
  fun_prop

/-- The residue indicators of a list are an indicator family: the hypotheses. -/
theorem modOneHotLaw_hyps_polyTime :
    PolyTime fun x => (modOneHotLaw (q x) (As x)).hyps := by
  simp only [modOneHotLaw]
  fun_prop

/-- The residue indicators of a list are an indicator family: the conclusions. -/
theorem modOneHotLaw_concl_polyTime (hq : PolyTime q) (hAs : PolyTime As) :
    PolyTime fun x => (modOneHotLaw (q x) (As x)).concl := by
  simp only [modOneHotLaw]
  fun_prop

/-- The prefix recurrence of the residue indicators: the hypotheses. -/
theorem resStepLaw_hyps_polyTime :
    PolyTime fun x => (resStepLaw (q x) (X x) (W x)).hyps := by
  simp only [resStepLaw]
  fun_prop

/-- The prefix recurrence of the residue indicators: the conclusions. -/
theorem resStepLaw_concl_polyTime [PolyTimeModPrims] (hq : PolyTime q)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hW : PolyTime W) :
    PolyTime fun x => (resStepLaw (q x) (X x) (W x)).concl := by
  simp only [resStepLaw]
  refine flatMap_range_pos_polyTime (F := fun x q r => Formula.iffSeqs (resIs q (X x) (W x + 1) r)
    (mux (X x (W x)) (resIs q (X x) (W x) ((r + q - 2 ^ W x % q) % q)) (resIs q (X x) (W x) r))) ?_
  fun_prop (disch := cert_disch)

/-- False high bits do not change the residue: the hypotheses. -/
theorem resHighLaw_hyps_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hW : PolyTime W) (hW₁ : PolyTime W') :
    PolyTime fun x => (resHighLaw (q x) (X x) (W x) (W' x)).hyps := by
  simp only [resHighLaw]
  fun_prop

/-- False high bits do not change the residue: the conclusions. -/
theorem resHighLaw_concl_polyTime [PolyTimeModPrims] (hq : PolyTime q)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hW : PolyTime W) (hW₁ : PolyTime W') :
    PolyTime fun x => (resHighLaw (q x) (X x) (W x) (W' x)).concl := by
  simp only [resHighLaw]
  refine flatMap_range_pos_polyTime
    (F := fun x q r => Formula.iffSeqs (resIs q (X x) (W' x) r) (resIs q (X x) (W x) r)) ?_
  fun_prop (disch := cert_disch)

/-- Congruence of the residue indicators: the hypotheses. -/
theorem resCongrLaw_hyps_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hX₁ : PolyTime fun p : α × ℕ => X' p.1 p.2) (hW : PolyTime W) :
    PolyTime fun x => (resCongrLaw (q x) (X x) (X' x) (W x)).hyps := by
  simp only [resCongrLaw]
  fun_prop

/-- Congruence of the residue indicators: the conclusions. -/
theorem resCongrLaw_concl_polyTime [PolyTimeModPrims] (hq : PolyTime q)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hX₁ : PolyTime fun p : α × ℕ => X' p.1 p.2)
    (hW : PolyTime W) :
    PolyTime fun x => (resCongrLaw (q x) (X x) (X' x) (W x)).concl := by
  simp only [resCongrLaw]
  refine flatMap_range_pos_polyTime
    (F := fun x q r => Formula.iffSeqs (resIs q (X x) (W x) r) (resIs q (X' x) (W x) r)) ?_
  fun_prop (disch := cert_disch)

/-- The residue of a constant: the hypotheses. -/
theorem resOfNatLaw_hyps_polyTime :
    PolyTime fun x => (resOfNatLaw U (q x) (c x) (W x)).hyps := by
  simp only [resOfNatLaw]
  fun_prop

/-- The residue of a constant: the conclusions, for a positive modulus (at `q = 0` the
formula `resIs 0 …` has `2 ^ W - 1` copies of bits). -/
theorem resOfNatLaw_concl_polyTime [PolyTimeNatPrims] [PolyTimeModPrims]
    (hq1 : ∀ x, 1 ≤ q x) (hq : PolyTime q) (hc : PolyTime c) (hW : PolyTime W) :
    PolyTime fun x => (resOfNatLaw U (q x) (c x) (W x)).concl := by
  simp only [resOfNatLaw]
  fun_prop (disch := cert_disch)

/-- Additivity of the residues: the hypotheses. -/
theorem resAddLaw_hyps_polyTime :
    PolyTime fun x => (resAddLaw (q x) (X x) (Y x) (n x)).hyps := by
  simp only [resAddLaw]
  fun_prop

/-- Additivity of the residues: the conclusions. -/
theorem resAddLaw_concl_polyTime [PolyTimeModPrims] (hq : PolyTime q)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun x => (resAddLaw (q x) (X x) (Y x) (n x)).concl := by
  simp only [resAddLaw]
  refine flatMap_range_pos_polyTime (F := fun x q a => (List.range q).flatMap fun b =>
    [[resIs q (X x) (n x) a, resIs q (Y x) (n x) b] ⟹
        [carry (X x) (Y x) (n x), resIs q (uadd (X x) (Y x)) (n x) ((a + b) % q)],
      [resIs q (X x) (n x) a, resIs q (Y x) (n x) b, carry (X x) (Y x) (n x)] ⟹
        [resIs q (uadd (X x) (Y x)) (n x) ((a + b + q - 2 ^ n x % q) % q)]]) ?_
  fun_prop (disch := cert_disch)

/-- The residue of a shifted number: the hypotheses. -/
theorem resShiftLaw_hyps_polyTime (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hP : PolyTime fun p : α × ℕ => P p.1 p.2) (hj : PolyTime j) (hn : PolyTime n) :
    PolyTime fun x => (resShiftLaw (q x) (Y x) (P x) (j x) (n x)).hyps := by
  simp only [resShiftLaw]
  fun_prop

/-- The residue of a shifted number: the conclusions. -/
theorem resShiftLaw_concl_polyTime [PolyTimeModPrims] (hq : PolyTime q)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hP : PolyTime fun p : α × ℕ => P p.1 p.2)
    (hj : PolyTime j) (hn : PolyTime n) :
    PolyTime fun x => (resShiftLaw (q x) (Y x) (P x) (j x) (n x)).concl := by
  simp only [resShiftLaw]
  refine map_range_pos_polyTime (F := fun x q s =>
    [resIs q (Y x) (n x) s] ⟹ [resIs q (P x) (j x + n x) (2 ^ j x * s % q)]) ?_
  fun_prop (disch := cert_disch)

/-- Monotonicity of the comparison in the constant: the hypotheses. -/
theorem ultConstMonoLaw_hyps_polyTime :
    PolyTime fun x => (ultConstMonoLaw (X x) (c x) (c' x) (n x)).hyps := by
  simp only [ultConstMonoLaw]
  fun_prop

/-- Monotonicity of the comparison in the constant: the conclusions. -/
theorem ultConstMonoLaw_concl_polyTime [PolyTimeNatPrims]
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hc : PolyTime c) (hc₁ : PolyTime c')
    (hn : PolyTime n) :
    PolyTime fun x => (ultConstMonoLaw (X x) (c x) (c' x) (n x)).concl := by
  simp only [ultConstMonoLaw]
  fun_prop

/-- Translation of a comparison by a constant: the hypotheses. -/
theorem ultAddConstLaw_hyps_polyTime [PolyTimeNatPrims]
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hc : PolyTime c) (hn : PolyTime n) :
    PolyTime fun x => (ultAddConstLaw (X x) (a x) (c x) (n x)).hyps := by
  simp only [ultAddConstLaw]
  fun_prop

/-- Translation of a comparison by a constant: the conclusions. -/
theorem ultAddConstLaw_concl_polyTime [PolyTimeNatPrims]
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a) (hc : PolyTime c) (hn : PolyTime n)
    :
    PolyTime fun x => (ultAddConstLaw (X x) (a x) (c x) (n x)).concl := by
  simp only [ultAddConstLaw]
  fun_prop

/-- Bit length gives a bound: the hypotheses. -/
theorem ultConstLowLaw_hyps_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hW : PolyTime W) (hn : PolyTime n) :
    PolyTime fun x => (ultConstLowLaw (X x) (W x) (c x) (n x)).hyps := by
  simp only [ultConstLowLaw]
  fun_prop

/-- Bit length gives a bound: the conclusions. -/
theorem ultConstLowLaw_concl_polyTime [PolyTimeNatPrims]
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hc : PolyTime c) (hn : PolyTime n) :
    PolyTime fun x => (ultConstLowLaw (X x) (W x) (c x) (n x)).concl := by
  simp only [ultConstLowLaw]
  fun_prop

/-- A bound gives the bit length: the hypotheses. -/
theorem ultConstHighLaw_hyps_polyTime [PolyTimeNatPrims]
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hc : PolyTime c) (hn : PolyTime n) :
    PolyTime fun x => (ultConstHighLaw (X x) (W x) (c x) (n x)).hyps := by
  simp only [ultConstHighLaw]
  fun_prop

/-- A bound gives the bit length: the conclusions. -/
theorem ultConstHighLaw_concl_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hW : PolyTime W) (hn : PolyTime n) :
    PolyTime fun x => (ultConstHighLaw (X x) (W x) (c x) (n x)).concl := by
  simp only [ultConstHighLaw]
  fun_prop

/-- The rank indicators are an indicator family: the hypotheses. -/
theorem rankOneHotLaw_hyps_polyTime :
    PolyTime fun x => (rankOneHotLaw (Q x) (n x) (X x)).hyps := by
  simp only [rankOneHotLaw]
  fun_prop

/-- The rank indicators are an indicator family: the conclusions. -/
theorem rankOneHotLaw_concl_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q)
    (hn : PolyTime n) (hR : PolyTime fun x => 2 ^ n x / Q x)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun x => (rankOneHotLaw (Q x) (n x) (X x)).concl := by
  simp only [rankOneHotLaw]
  fun_prop

/-- The reduction in a known rank: the hypotheses. -/
theorem umodCaseLaw_hyps_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => (umodCaseLaw (Q x) (n x) (X x) (i x)).hyps := by
  simp only [umodCaseLaw]
  fun_prop

/-- The reduction in a known rank: the conclusions. -/
theorem umodCaseLaw_concl_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q)
    (hn : PolyTime n) (hR : PolyTime fun x => 2 ^ n x / Q x)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => (umodCaseLaw (Q x) (n x) (X x) (i x)).concl := by
  simp only [umodCaseLaw]
  fun_prop

/-- The remainder is below the modulus: the hypotheses. -/
theorem umodLtLaw_hyps_polyTime (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun x => (umodLtLaw (Q x) (n x) (X x)).hyps := by
  simp only [umodLtLaw]
  fun_prop

/-- The remainder is below the modulus: the conclusions. -/
theorem umodLtLaw_concl_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q) (hn : PolyTime n)
    (hR : PolyTime fun x => 2 ^ n x / Q x) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun x => (umodLtLaw (Q x) (n x) (X x)).concl := by
  simp only [umodLtLaw]
  fun_prop

/-- A number below the modulus is its remainder: the hypotheses. -/
theorem umodIdLaw_hyps_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q) (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun x => (umodIdLaw (Q x) (n x) (X x)).hyps := by
  simp only [umodIdLaw]
  fun_prop

/-- A number below the modulus is its remainder: the conclusions. -/
theorem umodIdLaw_concl_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q) (hn : PolyTime n)
    (hR : PolyTime fun x => 2 ^ n x / Q x) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun x => (umodIdLaw (Q x) (n x) (X x)).concl := by
  simp only [umodIdLaw]
  fun_prop

/-- Multiples of the modulus do not change the remainder: the hypotheses. -/
theorem umodAddMulLaw_hyps_polyTime (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun x => (umodAddMulLaw (Q x) (n x) (X x) (i x)).hyps := by
  simp only [umodAddMulLaw]
  fun_prop

/-- Multiples of the modulus do not change the remainder: the conclusions. -/
theorem umodAddMulLaw_concl_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q)
    (hn : PolyTime n) (hR : PolyTime fun x => 2 ^ n x / Q x)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => (umodAddMulLaw (Q x) (n x) (X x) (i x)).concl := by
  simp only [umodAddMulLaw]
  fun_prop

/-- The remainder of a sum: the hypotheses. -/
theorem umodAddLaw_hyps_polyTime (hn : PolyTime n)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime fun x => (umodAddLaw (Q x) (n x) (X x) (Y x)).hyps := by
  simp only [umodAddLaw]
  fun_prop

/-- The remainder of a sum: the conclusions. -/
theorem umodAddLaw_concl_polyTime [PolyTimeNatPrims] (hQ : PolyTime Q) (hn : PolyTime n)
    (hR : PolyTime fun x => 2 ^ n x / Q x) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime fun x => (umodAddLaw (Q x) (n x) (X x) (Y x)).concl := by
  -- `fun_prop` alone runs out of heartbeats on the doubly nested reduction: the inner and
  -- the outer bit sequences are given explicitly
  have h3 : PolyTime fun p : α × ℕ =>
      uadd (umodC (Q p.1) (n p.1) (X p.1)) (umodC (Q p.1) (n p.1) (Y p.1)) p.2 := by fun_prop
  have hA : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1) (uadd (X p.1) (Y p.1)) p.2 := by
    fun_prop
  have hB : PolyTime fun p : α × ℕ => umodC (Q p.1) (n p.1)
      (uadd (umodC (Q p.1) (n p.1) (X p.1)) (umodC (Q p.1) (n p.1) (Y p.1))) p.2 :=
    umodC_polyTime (Q := fun p : α × ℕ => Q p.1) (n := fun p : α × ℕ => n p.1)
      (X := fun p : α × ℕ => uadd (umodC (Q p.1) (n p.1) (X p.1))
        (umodC (Q p.1) (n p.1) (Y p.1)))
      (j := fun p : α × ℕ => p.2) (by fun_prop) (by fun_prop)
      (pow2Div_comp_fst hR PolyTime.id')
      (PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) h3 (by fun_prop)) (by fun_prop)
  simp only [umodAddLaw]
  exact eqSeqs_polyTime hA hB hn

end

end OpsModCert

end ArithImpl

end TC0SubExp
