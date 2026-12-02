import TC0SubExp.Defs.Statement

/-!
# `g_k(n) = o(n)`, and the monotone majorant of the bounded-occurrence exponent

Asymptotics of the bound functions of `TC0SubExp.Defs.Bounds`.

* `lt_ell_iff`: `m < ℓ_n ↔ 2^(2^m) < n + 16`; `tendsto_ell_atTop`: `ℓ_n → ∞`.
* `tendsto_rate_atTop`: `(log₂(x+1))^{p/(p+1)} / x^{1/(p+1)} → 0` as `x → ∞`, because it is the
  `(p+1)`-st root of `(log₂(x+1))^p / x → 0`.
* `g_isLittleO : GLittleO` (`thm:g-little-o-proof`): `g_k(n) = o(n)` for every `k`, because
  `g_k(n) = h(ℓ_n) · n` with `h(ℓ) → 0`; `tendsto_g_div_atTop`: `g_k(n)/n → 0`.
* `sparseExponent_mono`: `n ↦ n / log₂ log₂ (n+4)` is nondecreasing on all of `ℕ` (the
  "eventual monotonicity" used in the proofs of `thm:main` and `lem:uniformtransfer` holds from
  `0` on).
* `ell_le_three_mul_loglog`: `ℓ_n ≤ 3 log₂ log₂ (n+4)` (numerically the best constant is
  `2.47`, attained at `n = 1`).
* `sparseExponent_le_of_le`: `m/log₂ log₂(m+4) ≤ 3M/ℓ_n` whenever `m ≤ M` and `n ≤ M`: the
  form in which the cost of a sparsified leaf with `m ≤ M = O_k(n α^p)` incidences is bounded
  by the second term `O_k(n α^p / ℓ_n)` of `eq:densebalance`.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline. The statements
of the auxiliary lemmas were tested numerically before the proofs.
-/

namespace TC0SubExp

open Filter Asymptotics Topology

/-! ## `ℓ_n → ∞` -/

@[blueprint "lem:bounds-lt-ell-iff"
  (statement := /-- For natural numbers $n,m$: $m<\ell_n$ iff $2^{2^m}<n+16$. In particular
    $\ell_n>m$ for all $n\ge2^{2^m}$. -/)]
theorem lt_ell_iff (n m : ℕ) : m < ell n ↔ 2 ^ 2 ^ m < n + 16 := by
  rw [← not_le, ell_le_iff, not_le]

-- HINT: `rw [Filter.tendsto_atTop_atTop]; intro b; refine ⟨2 ^ 2 ^ b, fun n hn => ?_⟩`; then
-- `exact ((lt_ell_iff n b).2 (lt_of_le_of_lt hn (Nat.lt_add_of_pos_right (by norm_num)))).le`
-- (`hn : 2 ^ 2 ^ b ≤ n` gives `2 ^ 2 ^ b < n + 16`; also `by omega`).
@[blueprint "aux:exp-tendsto-ell"
  (statement := /-- $\ell_n\to\infty$ as $n\to\infty$. -/)]
lemma tendsto_ell_atTop : Tendsto ell atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 ^ 2 ^ b, fun n hn => ?_⟩
  exact ((lt_ell_iff n b).2 (lt_of_le_of_lt hn (Nat.lt_add_of_pos_right (by norm_num)))).le

/-! ## The rate `(log₂(x+1))^{p/(p+1)} / x^{1/(p+1)}` tends to `0` -/

-- HINT: `have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) p one_ne_zero).comp
-- (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)`; then `refine h.congr fun x => ?_`
-- and `simp` (`Function.comp_apply`, `id`; the denominator is `1 * (x + 1) + -1 = x`: `ring_nf`).
@[blueprint "aux:exp-tendsto-log-pow-div"
  (statement := /-- For every natural number $p$: $(\ln(x+1))^{p}/x\to0$ as $x\to\infty$. -/)]
lemma tendsto_log_add_one_pow_div (p : ℕ) :
    Tendsto (fun x : ℝ => Real.log (x + 1) ^ p / x) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) p one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, id_eq]
  congr 1
  ring

-- HINT: `have h := (tendsto_log_add_one_pow_div p).const_mul ((Real.log 2)⁻¹ ^ p)`;
-- `rw [mul_zero] at h`; `refine h.congr fun x => ?_`; `Real.logb 2 y = Real.log y / Real.log 2`
-- (`Real.logb`, by `rfl` / `simp only [Real.logb]`), `div_pow`, then `ring` (or `field_simp`).
@[blueprint "aux:exp-tendsto-logb-pow-div"
  (statement := /-- For every natural number $p$: $(\log_2(x+1))^{p}/x\to0$ as
    $x\to\infty$. -/)]
lemma tendsto_logb_add_one_pow_div (p : ℕ) :
    Tendsto (fun x : ℝ => Real.logb 2 (x + 1) ^ p / x) atTop (𝓝 0) := by
  have h := (tendsto_log_add_one_pow_div p).const_mul ((Real.log 2)⁻¹ ^ p)
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  simp only [Real.logb]
  rw [div_pow]
  ring

-- HINT: `have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto`; then
-- `simpa [Real.zero_rpow hs.ne'] using h` (`Real.zero_rpow : x ≠ 0 → (0 : ℝ) ^ x = 0`).
@[blueprint "aux:exp-tendsto-rpow-zero"
  (statement := /-- For real $s>0$: $y^{s}\to0$ as $y\to0$. -/)]
lemma tendsto_rpow_nhds_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun y : ℝ => y ^ s) (𝓝 0) (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
  simpa [Real.zero_rpow hs.ne'] using h

-- HINT: `rw [Real.div_rpow (pow_nonneg hL p) hx, ← Real.rpow_natCast, ← Real.rpow_mul hL,
-- mul_one_div]` (the right-hand side becomes `L ^ (p / (p + 1)) / x ^ (1 / (p + 1))`).
@[blueprint "aux:exp-rate-eq-rpow"
  (statement := /-- For a natural number $p$ and real $L,x\ge0$:
    $\dfrac{L^{p/(p+1)}}{x^{1/(p+1)}}=\Bigl(\dfrac{L^{p}}{x}\Bigr)^{1/(p+1)}$. -/)]
lemma rate_eq_rpow (p : ℕ) {L x : ℝ} (hL : 0 ≤ L) (hx : 0 ≤ x) :
    L ^ ((p : ℝ) / ((p : ℝ) + 1)) / x ^ ((1 : ℝ) / ((p : ℝ) + 1)) =
      (L ^ p / x) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
  rw [Real.div_rpow (pow_nonneg hL p) hx, ← Real.rpow_natCast, ← Real.rpow_mul hL,
    mul_one_div]

@[blueprint "lem:rate-tendsto"
  (statement := /-- For every natural number $p$,
    \[ \frac{(\log_2(x+1))^{p/(p+1)}}{x^{1/(p+1)}}
       =\Bigl(\frac{(\log_2(x+1))^{p}}{x}\Bigr)^{1/(p+1)}\longrightarrow0
       \qquad(x\to\infty). \] -/)]
theorem tendsto_rate_atTop (p : ℕ) :
    Tendsto (fun x : ℝ => Real.logb 2 (x + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
      x ^ ((1 : ℝ) / ((p : ℝ) + 1))) atTop (𝓝 0) := by
  have hs : (0 : ℝ) < (1 : ℝ) / ((p : ℝ) + 1) := by positivity
  /-- Step 1: $(\log_2(x+1))^p/x\to0$, and $y\mapsto y^{1/(p+1)}$ is continuous at $0$. -/
  have h1 := (tendsto_rpow_nhds_zero hs).comp (tendsto_logb_add_one_pow_div p)
  /-- Step 2: for $x\ge0$ the rate is the $(p+1)$-st root of $(\log_2(x+1))^p/x$. -/
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hL : 0 ≤ Real.logb 2 (x + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  exact (rate_eq_rpow p hL hx).symm

@[blueprint "lem:rate-ell-tendsto"
  (statement := /-- For every natural number $p$:
    $(\log_2(\ell_n+1))^{p/(p+1)}/\ell_n^{1/(p+1)}\to0$ as $n\to\infty$ (because
    $\ell_n\to\infty$). -/)]
theorem tendsto_rate_ell_atTop (p : ℕ) :
    Tendsto (fun n : ℕ => Real.logb 2 ((ell n : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
      (ell n : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1))) atTop (𝓝 0) :=
  (tendsto_rate_atTop p).comp (tendsto_natCast_atTop_atTop.comp tendsto_ell_atTop)

/-! ## `g_k(n) = o(n)` -/

@[blueprint "lem:bounds-g-eq-rate-mul"
  (statement := /-- $g_k(n)=h_k(\ell_n)\cdot n$ with
    $h_k(\ell)=(\log_2(\ell+1))^{p_k/(p_k+1)}/\ell^{1/(p_k+1)}$. -/)]
theorem g_eq_rate_mul (k n : ℕ) :
    g k n = Real.logb 2 ((ell n : ℝ) + 1) ^ ((pk k : ℝ) / ((pk k : ℝ) + 1)) /
      (ell n : ℝ) ^ ((1 : ℝ) / ((pk k : ℝ) + 1)) * (n : ℝ) := by
  unfold g
  ring

@[blueprint "thm:g-little-o-proof"
  (statement := /-- \emph{($g_k(n)=o(n)$.)} For every $k$, $g_k(n)=o(n)$ as $n\to\infty$.
    Indeed $g_k(n)=h_k(\ell_n)\,n$ with
    $h_k(\ell)=(\log_2(\ell+1))^{p_k/(p_k+1)}/\ell^{1/(p_k+1)}
    =\bigl((\log_2(\ell+1))^{p_k}/\ell\bigr)^{1/(p_k+1)}$, $\ell_n\to\infty$, and
    $(\log_2(\ell+1))^{p}/\ell\to0$ as $\ell\to\infty$. This proves the statement
    `thm:g-little-o`. -/)]
theorem g_isLittleO : GLittleO := by
  intro k
  /-- Step 1: the rate $h_k(\ell_n)$ is $o(1)$. -/
  have h1 : (fun n : ℕ => Real.logb 2 ((ell n : ℝ) + 1) ^ ((pk k : ℝ) / ((pk k : ℝ) + 1)) /
      (ell n : ℝ) ^ ((1 : ℝ) / ((pk k : ℝ) + 1))) =o[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (tendsto_rate_ell_atTop (pk k))
  /-- Step 2: multiply by `n = O(n)`. -/
  have h2 := h1.mul_isBigO (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  exact h2.congr (fun n => (g_eq_rate_mul k n).symm) (fun n => one_mul _)

@[blueprint "cor:g-div-tendsto"
  (statement := /-- For every $k$: $g_k(n)/n\to0$ as $n\to\infty$. -/)]
theorem tendsto_g_div_atTop (k : ℕ) :
    Tendsto (fun n : ℕ => g k n / (n : ℝ)) atTop (𝓝 0) :=
  (g_isLittleO k).tendsto_div_nhds_zero

/-! ## Monotonicity of `n / log₂ log₂ (n + 4)` -/

-- HINT: `hb : 0 < b := ha.trans_le hab`. `Real.logb 2 b - Real.logb 2 a = Real.log (b / a) /
-- Real.log 2` (`Real.logb`, `Real.log_div hb.ne' ha.ne'`, `sub_div`); `Real.log (b / a) ≤ b / a - 1
-- = (b - a) / a` (`Real.log_le_sub_one_of_pos (div_pos hb ha)`, `field_simp`); divide by
-- `Real.log 2 > 0` (`Real.log_pos one_lt_two`, `div_le_div_of_nonneg_right`) and use `div_div`.
@[blueprint "aux:exp-logb-sub-logb-le"
  (statement := /-- For real $0<a\le b$: $\log_2b-\log_2a\le\dfrac{b-a}{a\ln2}$ (from
    $\ln t\le t-1$ with $t=b/a$). -/)]
lemma logb_sub_logb_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.logb 2 b - Real.logb 2 a ≤ (b - a) / (a * Real.log 2) := by
  have hb : 0 < b := ha.trans_le hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : 0 < b / a := div_pos hb ha
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos hdiv
  have hlogb : Real.logb 2 b - Real.logb 2 a = Real.log (b / a) / Real.log 2 := by
    rw [Real.logb, Real.logb, ← sub_div, Real.log_div hb.ne' ha.ne']
  rw [hlogb]
  have hbound : Real.log (b / a) / Real.log 2 ≤ (b / a - 1) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog hlog2.le
  refine le_trans hbound ?_
  have hsub : b / a - 1 = (b - a) / a := by field_simp
  rw [hsub, div_div]

-- HINT: `Real.log 5 = Real.log (4 * (5 / 4)) = Real.log 4 + Real.log (5 / 4)` (`Real.log_mul`,
-- `norm_num`); `Real.log 4 = 2 * Real.log 2` (`(4 : ℝ) = 2 ^ 2`, `Real.log_pow`, `norm_num`);
-- `1 / 5 = 1 - (5 / 4 : ℝ)⁻¹ ≤ Real.log (5 / 4)` by
-- `Real.one_sub_inv_le_log_of_pos (by norm_num)`; `linarith`.
@[blueprint "aux:exp-log-five-lower"
  (statement := /-- $2\ln2+\tfrac15\le\ln5$ (because $\ln5=2\ln2+\ln\tfrac54$ and
    $\ln\tfrac54\ge1-\tfrac45$). -/)]
lemma two_mul_log_two_add_le_log_five : 2 * Real.log 2 + 1 / 5 ≤ Real.log 5 := by
  have h5 : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    have h : Real.log 5 = Real.log (4 * (5 / 4)) := by
      congr 1; norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num)]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [h4]
  have hle : 1 - (5 / 4 : ℝ)⁻¹ ≤ Real.log (5 / 4) :=
    Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hinv : (5 / 4 : ℝ)⁻¹ = 4 / 5 := by norm_num
  rw [hinv] at hle
  linarith

-- HINT: `have h1 := two_mul_log_two_add_le_log_five`; `have h2 := Real.log_two_gt_d9`
-- (`0.6931471803 < Real.log 2`); then `nlinarith [h1, h2, mul_nonneg (sub_nonneg.2 h1)
-- (sub_nonneg.2 h2.le), sq_nonneg (Real.log 2 - 0.6931471803)]`
-- (numerically `(2 * 0.693 + 0.2) * 0.693 > 1.09`).
@[blueprint "aux:exp-log-five-mul-log-two"
  (statement := /-- $\ln5\cdot\ln2\ge1$ (numerically $1.1156$). -/)]
lemma one_le_log_five_mul_log_two : 1 ≤ Real.log 5 * Real.log 2 := by
  have h1 := two_mul_log_two_add_le_log_five
  have h2 := Real.log_two_gt_d9
  nlinarith [h1, h2, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le),
    sq_nonneg (Real.log 2 - 0.6931471803)]

-- HINT: `Real.log 5 ≤ Real.log (x + 4)` by `Real.log_le_log (by norm_num) (by linarith)`;
-- `0 ≤ Real.log 2` (`(Real.log_pos one_lt_two).le`); then
-- `one_le_log_five_mul_log_two.trans (mul_le_mul_of_nonneg_right _ _)`.
@[blueprint "aux:exp-log-add-four-mul-log-two"
  (statement := /-- For real $x\ge1$: $\ln(x+4)\cdot\ln2\ge1$. (False at $x=0$:
    $\ln4\cdot\ln2=0.961$.) -/)]
lemma one_le_log_add_four_mul_log_two {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Real.log (x + 4) * Real.log 2 := by
  have h5 : Real.log 5 ≤ Real.log (x + 4) := by
    apply Real.log_le_log (by norm_num)
    linarith
  have h2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  exact one_le_log_five_mul_log_two.trans (mul_le_mul_of_nonneg_right h5 h2)

-- HINT: `A := Real.logb 2 (x + 4)`, `B := Real.logb 2 (y + 4)`, `0 < A` (`Real.logb_pos`), `A ≤ B`
-- (`Real.logb_le_logb_of_le`). `logb_sub_logb_le` twice: `logb 2 B - logb 2 A ≤ (B - A) / (A *
-- log 2)` and `B - A ≤ (y + 4 - (x + 4)) / ((x + 4) * log 2)`; `A * Real.log 2 = Real.log (x + 4)`
-- (`Real.logb`, `div_mul_cancel₀`); combine by `div_le_div_of_nonneg_right`, `div_div`, `ring_nf`.
@[blueprint "aux:exp-loglog-sub-le"
  (statement := /-- For real $0\le x\le y$:
    \[ \log_2\log_2(y+4)-\log_2\log_2(x+4)\le\frac{y-x}{(x+4)\,\ln(x+4)\,\ln2}. \] -/)]
lemma loglog_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (Real.logb 2 (y + 4)) - Real.logb 2 (Real.logb 2 (x + 4)) ≤
      (y - x) / ((x + 4) * Real.log (x + 4) * Real.log 2) := by
  have hx4 : 0 < x + 4 := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hApos : 0 < Real.logb 2 (x + 4) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by linarith)) hlog2pos
  have hAle : Real.logb 2 (x + 4) ≤ Real.logb 2 (y + 4) := by
    rw [Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hx4 (by linarith : x + 4 ≤ y + 4)) hlog2pos.le
  have h1 := logb_sub_logb_le hApos hAle
  have h2 := logb_sub_logb_le hx4 (by linarith : x + 4 ≤ y + 4)
  have hA2 : Real.logb 2 (x + 4) * Real.log 2 = Real.log (x + 4) := by
    rw [Real.logb]
    exact div_mul_cancel₀ _ hlog2pos.ne'
  have hlogx4pos : 0 < Real.log (x + 4) := Real.log_pos (by linarith)
  have h2' : Real.logb 2 (y + 4) - Real.logb 2 (x + 4) ≤
      (y - x) / ((x + 4) * Real.log 2) := by
    have := h2
    rw [show (y + 4 - (x + 4)) = (y - x) by ring] at this
    exact this
  have h1' : Real.logb 2 (Real.logb 2 (y + 4)) - Real.logb 2 (Real.logb 2 (x + 4)) ≤
      (Real.logb 2 (y + 4) - Real.logb 2 (x + 4)) / Real.log (x + 4) := by
    rw [hA2] at h1
    exact h1
  have h3 : (Real.logb 2 (y + 4) - Real.logb 2 (x + 4)) / Real.log (x + 4) ≤
      ((y - x) / ((x + 4) * Real.log 2)) / Real.log (x + 4) :=
    div_le_div_of_nonneg_right h2' hlogx4pos.le
  have h4 : ((y - x) / ((x + 4) * Real.log 2)) / Real.log (x + 4) =
      (y - x) / ((x + 4) * Real.log (x + 4) * Real.log 2) := by
    rw [div_div]
    ring_nf
  calc Real.logb 2 (Real.logb 2 (y + 4)) - Real.logb 2 (Real.logb 2 (x + 4))
      ≤ (Real.logb 2 (y + 4) - Real.logb 2 (x + 4)) / Real.log (x + 4) := h1'
    _ ≤ ((y - x) / ((x + 4) * Real.log 2)) / Real.log (x + 4) := h3
    _ = (y - x) / ((x + 4) * Real.log (x + 4) * Real.log 2) := h4

@[blueprint "lem:loglog-increment"
  (statement := /-- For real $1\le x\le y$:
    $x\bigl(\log_2\log_2(y+4)-\log_2\log_2(x+4)\bigr)\le y-x$. -/)]
theorem mul_loglog_sub_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * (Real.logb 2 (Real.logb 2 (y + 4)) - Real.logb 2 (Real.logb 2 (x + 4))) ≤ y - x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := loglog_sub_le hx0 hxy
  have h2 := one_le_log_add_four_mul_log_two hx
  /-- Step 1: $x\le(x+4)\ln(x+4)\ln2$, because $\ln(x+4)\ln2\ge1$. -/
  have h3 : x ≤ (x + 4) * Real.log (x + 4) * Real.log 2 := by
    have h4 : (x + 4) * 1 ≤ (x + 4) * (Real.log (x + 4) * Real.log 2) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    rw [mul_assoc]
    linarith
  have hd : 0 < (x + 4) * Real.log (x + 4) * Real.log 2 := by linarith
  /-- Step 2: multiply the increment bound by `x`. -/
  calc x * (Real.logb 2 (Real.logb 2 (y + 4)) - Real.logb 2 (Real.logb 2 (x + 4)))
      ≤ x * ((y - x) / ((x + 4) * Real.log (x + 4) * Real.log 2)) :=
        mul_le_mul_of_nonneg_left h1 hx0
    _ = (y - x) * (x / ((x + 4) * Real.log (x + 4) * Real.log 2)) := by ring
    _ ≤ (y - x) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hd).2 h3) (by linarith)
    _ = y - x := mul_one _

@[blueprint "lem:sparse-exponent-le"
  (statement := /-- For natural numbers $m\le n$:
    $m/\log_2\log_2(m+4)\le n/\log_2\log_2(n+4)$. -/)]
theorem sparseExponent_le_sparseExponent {m n : ℕ} (h : m ≤ n) :
    sparseExponent m ≤ sparseExponent n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · /-- Step 1: `m = 0`: the left-hand side is `0`. -/
    have h0 : sparseExponent 0 = 0 := by simp [sparseExponent]
    rw [h0]
    exact sparseExponent_nonneg n
  · /-- Step 2: $m\ge1$: $m\Lambda(n)\le n\Lambda(m)$ for
    $\Lambda(x)=\log_2\log_2(x+4)\ge1$, from
    $m(\Lambda(n)-\Lambda(m))\le n-m\le(n-m)\Lambda(m)$. -/
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have hK := mul_loglog_sub_le hm1 hmn
    have hΛm := one_le_logb_logb_add_four m
    have hΛn := one_le_logb_logb_add_four n
    have hprod := mul_nonneg (sub_nonneg.2 hmn) (sub_nonneg.2 hΛm)
    unfold sparseExponent
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [hK, hprod]

@[blueprint "lem:sparse-exponent-mono"
  (statement := /-- \emph{(Monotonicity of the bounded-occurrence exponent.)} The function
    $n\mapsto n/\log_2\log_2(n+4)$ is nondecreasing on $\mathbb N$, from $n=0$ on (the
    manuscript uses the eventual monotonicity of $x/\log\log(x+4)$). -/)]
theorem sparseExponent_mono : Monotone sparseExponent :=
  fun _ _ h => sparseExponent_le_sparseExponent h

/-! ## `ℓ_n` against `log₂ log₂ (n + 4)` -/

-- HINT: `(n : ℝ) + 16 ≤ ((n : ℝ) + 4) ^ 2` by `nlinarith [Nat.cast_nonneg (α := ℝ) n]`; then
-- `Real.logb_le_logb_of_le (by norm_num) (by positivity) this` and
-- `Real.logb_pow 2 ((n : ℝ) + 4) 2 : Real.logb 2 (_ ^ 2) = (2 : ℕ) * Real.logb 2 _`
-- (`Nat.cast_ofNat`).
@[blueprint "aux:exp-logb-add-sixteen"
  (statement := /-- $\log_2(n+16)\le2\log_2(n+4)$ for every natural number $n$ (because
    $n+16\le(n+4)^2$). -/)]
lemma logb_add_sixteen_le (n : ℕ) :
    Real.logb 2 ((n : ℝ) + 16) ≤ 2 * Real.logb 2 ((n : ℝ) + 4) := by
  have h1 : (n : ℝ) + 16 ≤ ((n : ℝ) + 4) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : Real.logb 2 ((n : ℝ) + 16) ≤ Real.logb 2 (((n : ℝ) + 4) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  rw [Real.logb_pow] at h2
  push_cast at h2
  linarith

-- HINT: `h := logb_add_sixteen_le n`; `ht : 0 < Real.logb 2 ((n : ℝ) + 4)` and `0 < Real.logb 2
-- ((n : ℝ) + 16)` by `Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])`;
-- `Real.logb_le_logb_of_le (by norm_num) _ h`; `Real.logb 2 (2 * t) = 1 + Real.logb 2 t` by
-- `Real.logb_mul (by norm_num) ht.ne'` and `Real.logb_self_eq_one (by norm_num)`.
@[blueprint "aux:exp-loglog-add-sixteen"
  (statement := /-- $\log_2\log_2(n+16)\le1+\log_2\log_2(n+4)$ for every natural number
    $n$. -/)]
lemma loglog_add_sixteen_le (n : ℕ) :
    Real.logb 2 (Real.logb 2 ((n : ℝ) + 16)) ≤ 1 + Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
  have h := logb_add_sixteen_le n
  have ht : 0 < Real.logb 2 ((n : ℝ) + 4) :=
    Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht16 : 0 < Real.logb 2 ((n : ℝ) + 16) :=
    Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : Real.logb 2 (Real.logb 2 ((n : ℝ) + 16)) ≤
      Real.logb 2 (2 * Real.logb 2 ((n : ℝ) + 4)) :=
    Real.logb_le_logb_of_le (by norm_num) ht16 h
  have h3 : Real.logb 2 (2 * Real.logb 2 ((n : ℝ) + 4)) =
      1 + Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
    rw [Real.logb_mul (by norm_num) ht.ne']
    rw [Real.logb_self_eq_one (by norm_num)]
  linarith [h2, h3.le, h3.ge]

-- HINT: `unfold ell; exact Nat.ceil_lt_add_one h0`, where `h0 : 0 ≤ Real.logb 2 (Real.logb 2
-- ((n : ℝ) + 16))` is `Real.logb_nonneg (by norm_num) h1` and `h1 : 1 ≤ Real.logb 2 ((n : ℝ) + 16)`
-- is `(Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 (by rw [Real.rpow_one]; linarith
-- [Nat.cast_nonneg (α := ℝ) n])`.
@[blueprint "aux:exp-ell-lt-loglog"
  (statement := /-- $\ell_n<\log_2\log_2(n+16)+1$ (the ceiling of a nonnegative real). -/)]
lemma ell_lt_loglog_add_one (n : ℕ) :
    (ell n : ℝ) < Real.logb 2 (Real.logb 2 ((n : ℝ) + 16)) + 1 := by
  unfold ell
  exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) n]))

@[blueprint "lem:ell-le-loglog"
  (statement := /-- For every natural number $n$: $\ell_n\le3\log_2\log_2(n+4)$. (Indeed
    $\ell_n<\log_2\log_2(n+16)+1\le2+\log_2\log_2(n+4)$ and $\log_2\log_2(n+4)\ge1$. The
    best constant is $2.47$, at $n=1$.) -/)]
theorem ell_le_three_mul_loglog (n : ℕ) :
    (ell n : ℝ) ≤ 3 * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
  have h1 := ell_lt_loglog_add_one n
  have h2 := loglog_add_sixteen_le n
  have h3 := one_le_logb_logb_add_four n
  linarith

-- HINT: `have hA : 0 < Real.logb 2 (x + 4) := Real.logb_pos (by norm_num) (by linarith)`; then
-- `Real.logb_le_logb_of_le (by norm_num) hA
-- (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))`.
@[blueprint "aux:exp-loglog-mono"
  (statement := /-- For real $0\le x\le y$: $\log_2\log_2(x+4)\le\log_2\log_2(y+4)$. -/)]
lemma loglog_add_four_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (Real.logb 2 (x + 4)) ≤ Real.logb 2 (Real.logb 2 (y + 4)) := by
  have hA : 0 < Real.logb 2 (x + 4) := Real.logb_pos (by norm_num) (by linarith)
  exact Real.logb_le_logb_of_le (by norm_num) hA
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))

@[blueprint "lem:sparse-majorant"
  (statement := /-- \emph{(The monotone majorant.)} For natural numbers $m\le M$ and
    $n\le M$:
    \[ \frac{m}{\log_2\log_2(m+4)}\le\frac{3M}{\ell_n}. \]
    With $M=O_k(n\alpha^p)$ an upper bound on the number of incidences of a sparsified leaf,
    this bounds the exponent of the leaf's refutation by the second term
    $O_k(n\alpha^p/\ell_n)$ of `eq:densebalance`; leaves with few occurrences are covered
    because the left-hand side is monotone in $m$. -/)]
theorem sparseExponent_le_of_le {m n M : ℕ} (hm : m ≤ M) (hn : n ≤ M) :
    sparseExponent m ≤ 3 * (M : ℝ) / (ell n : ℝ) := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hℓ0 : (0 : ℝ) < (ell n : ℝ) := by exact_mod_cast ell_pos n
  have hΛn := one_le_logb_logb_add_four n
  have hΛ : Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) ≤ Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) :=
    loglog_add_four_le (Nat.cast_nonneg n) (by exact_mod_cast hn)
  have hℓ : (ell n : ℝ) ≤ 3 * Real.logb 2 (Real.logb 2 ((M : ℝ) + 4)) := by
    have := ell_le_three_mul_loglog n
    linarith
  /-- Step 1: monotonicity in `m`. -/
  refine (sparseExponent_le_sparseExponent hm).trans ?_
  /-- Step 2: $\log_2\log_2(M+4)\ge\log_2\log_2(n+4)\ge\ell_n/3$. -/
  unfold sparseExponent
  rw [div_le_div_iff₀ (by linarith) hℓ0]
  have := mul_le_mul_of_nonneg_left hℓ hM0
  linarith

end TC0SubExp
