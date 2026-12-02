import TC0SubExp.Sparsification.Bounds
import TC0SubExp.Defs.Bounds

/-!
# Quantitative sparsification: the closed form of the leaf count and the balance

The parameter arithmetic of Lemma `lem:quantipz` (the bound `eq:ipzleaves` on the number of
leaves) and of Lemma `lem:uniformtransfer` (the choice of the flower threshold `α` that balances
the two terms of `eq:densebalance`). All logarithms are binary and all constants are explicit.

* `sum_choose_mul_pow_le_exp`, `sum_choose_le_rpow_mul_exp` (`lem:binomial-tail`): for
  `0 ≤ t ≤ 1`, `(∑_{j ≤ P} C(D, j)) t^P ≤ e^{tD}`; hence `∑_{j ≤ P} C(D, j) ≤ θ^x e^{D/θ}` for
  real `θ ≥ 1` and `x ≥ P`. No relation between `P` and `D` is needed (this replaces the three
  cases `P₀ = 0`, `1 ≤ P₀ ≤ D₀/2`, `P₀ > D₀/2` of the manuscript). The classical form
  `(eD/P)^P` is `sum_choose_le_exp_mul_div_pow`.
* `sum_choose_pathBound_le`: with `D₀ = u(4α)^{p-1}`, `P₀ = ⌊(k-1)u/α⌋`, `p = 2^{k-2}`,
  `∑_{j ≤ P₀} C(D₀, j) ≤ 2^{3(k-1)p · u · log₂(α+1)/α}` for `k ≥ 2`, `α ≥ 2` and every `u`.
* `card_leafWords_le_two_rpow` (`lem:quantipz-leaves-closed`): the tree `T(F, α)` has at most
  `2^{3(k-1)p · u · log₂(α+1)/α}` leaves (`u` literals; `6(k-1)p · n` for `u = 2n`).
* `denseMu`, `denseAlpha`: `μ = ⌈log₂(ℓ+1)⌉`, `α = max 2 ⌈(ℓμ)^{1/(p+1)}⌉`.
* `dense_balance` (`lem:dense-balance`): for `ℓ ≥ 2`, `p ≥ 1`, with `α = denseAlpha p ℓ` and
  `h = (log₂(ℓ+1))^{p/(p+1)} / ℓ^{1/(p+1)}`: `log₂(α+1)/α ≤ h` and `α^p/ℓ ≤ 2^{p+1} h`.
* In the notation of `TC0SubExp.Defs.Bounds` (`ℓ = ell n`, `p = pk k`, `u = 2n`):
  `two_mul_logb_denseAlpha_le`, `mul_denseAlpha_pow_div_le`, `card_leafWords_denseAlpha_le`
  (at most `2^{6(k-1)p · g_k(n)}` leaves) and `leafBound_denseAlpha_div_le` (a leaf has at most
  `k 8^p g_k(n) ℓ_n` clauses).

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline. The statements
of the auxiliary lemmas were tested numerically (exact or 60-digit arithmetic) before the proofs.
-/

namespace TC0SubExp.Sparsification

open Finset

/-! ## The binomial tail -/

-- HINT: `rcases le_total P D with h | h`. If `P ≤ D`: `Finset.sum_le_sum_of_subset_of_nonneg
-- (Finset.range_subset_range.2 (by omega)) (fun j _ _ => by positivity)`. If `D ≤ P` the sums are
-- equal: `(Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_).ge`; for `j` in
-- `range (P + 1)` and not in `range (D + 1)`: `D < j`, so `Nat.choose_eq_zero_of_lt` and `simp`.
@[blueprint "aux:exp-sum-choose-le-full"
  (statement := /-- For real $t\ge0$ and natural numbers $D,P$:
    $\sum_{j=0}^{P}\binom Dj t^j\le\sum_{j=0}^{D}\binom Dj t^j$ (the terms are nonnegative and
    $\binom Dj=0$ for $j>D$). -/)]
lemma sum_range_choose_mul_pow_le (D P : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ range (P + 1), (D.choose j : ℝ) * t ^ j ≤
      ∑ j ∈ range (D + 1), (D.choose j : ℝ) * t ^ j := by
  rcases le_total P D with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      (fun j _ _ => by positivity)
  · exact (Finset.sum_subset (Finset.range_subset_range.2 (by omega))
      (fun j hj hj' => by
        rw [Finset.mem_range] at hj hj'
        have : D < j := by omega
        rw [Nat.choose_eq_zero_of_lt this]
        simp)).ge

-- HINT: `rw [add_comm 1 t, add_pow]`, then `Finset.sum_congr rfl fun j _ => by simp [mul_comm]`
-- (`add_pow : (x + y) ^ n = ∑ m ∈ range (n + 1), x ^ m * y ^ (n - m) * (n.choose m)`, `y = 1`).
@[blueprint "aux:exp-binomial-theorem"
  (statement := /-- The binomial theorem: $\sum_{j=0}^{D}\binom Dj t^j=(1+t)^D$. -/)]
lemma sum_range_choose_mul_pow_eq (D : ℕ) (t : ℝ) :
    ∑ j ∈ range (D + 1), (D.choose j : ℝ) * t ^ j = (1 + t) ^ D := by
  rw [add_comm 1 t, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

-- HINT: `Real.add_one_le_exp t : t + 1 ≤ Real.exp t`; raise to the power `D` with
-- `pow_le_pow_left₀ (by positivity)`; `Real.exp_nat_mul t D : Real.exp (D * t) = Real.exp t ^ D`
-- and `mul_comm`, `add_comm`.
@[blueprint "aux:exp-one-add-pow-le-exp"
  (statement := /-- For real $t\ge0$ and a natural number $D$: $(1+t)^D\le e^{tD}$. -/)]
lemma one_add_pow_le_exp_mul (D : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ D ≤ Real.exp (t * D) := by
  have h1 : 1 + t ≤ Real.exp t := by
    have := Real.add_one_le_exp t
    linarith
  have h2 : (1 + t) ^ D ≤ (Real.exp t) ^ D :=
    pow_le_pow_left₀ (by positivity) h1 D
  have h3 : (Real.exp t) ^ D = Real.exp (t * D) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  linarith [h2, h3.le, h3.ge]

-- HINT: `rw [Finset.sum_mul]`, `Finset.sum_le_sum`; for `j ∈ range (P + 1)` (`Finset.mem_range`,
-- so `j ≤ P`): `mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0 ht1 (by omega))
-- (Nat.cast_nonneg _)`.
@[blueprint "aux:exp-sum-choose-mul-pow"
  (statement := /-- For real $0\le t\le1$:
    $\bigl(\sum_{j=0}^{P}\binom Dj\bigr)t^P\le\sum_{j=0}^{P}\binom Dj t^j$ (because
    $t^P\le t^j$ for $j\le P$). -/)]
lemma sum_choose_mul_pow_le_sum_mul_pow (D P : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ j ∈ range (P + 1), (D.choose j : ℝ)) * t ^ P ≤
      ∑ j ∈ range (P + 1), (D.choose j : ℝ) * t ^ j := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht0 ht1 (by omega)) (Nat.cast_nonneg _)

@[blueprint "lem:binomial-tail-param"
  (statement := /-- \emph{(Binomial tail, parametrized form.)} For natural numbers $D,P$ and real
    $0\le t\le1$:
    \[ \Bigl(\sum_{j=0}^{P}\binom Dj\Bigr)t^{P}\le(1+t)^D\le e^{tD}. \]
    No relation between $P$ and $D$ is assumed. -/)]
theorem sum_choose_mul_pow_le_exp (D P : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ j ∈ range (P + 1), (D.choose j : ℝ)) * t ^ P ≤ Real.exp (t * D) :=
  calc (∑ j ∈ range (P + 1), (D.choose j : ℝ)) * t ^ P
      ≤ ∑ j ∈ range (P + 1), (D.choose j : ℝ) * t ^ j :=
        sum_choose_mul_pow_le_sum_mul_pow D P ht0 ht1
    _ ≤ ∑ j ∈ range (D + 1), (D.choose j : ℝ) * t ^ j := sum_range_choose_mul_pow_le D P ht0
    _ = (1 + t) ^ D := sum_range_choose_mul_pow_eq D t
    _ ≤ Real.exp (t * D) := one_add_pow_le_exp_mul D ht0

@[blueprint "lem:binomial-tail"
  (statement := /-- \emph{(Binomial tail.)} For natural numbers $D,P$ and real numbers
    $\theta\ge1$, $x\ge P$:
    \[ \sum_{j=0}^{P}\binom Dj\le\theta^{x}\,e^{D/\theta}. \]
    (Take $t=1/\theta$ in the parametrized form and use $\theta^P\le\theta^x$.) With
    $\theta=D/x$ this is the entropy bound $(eD/x)^x$; no case distinction on $P$ versus $D$ is
    needed. -/)]
theorem sum_choose_le_rpow_mul_exp (D P : ℕ) {θ x : ℝ} (hθ : 1 ≤ θ) (hx : (P : ℝ) ≤ x) :
    ∑ j ∈ range (P + 1), (D.choose j : ℝ) ≤ θ ^ x * Real.exp (θ⁻¹ * D) := by
  have hθ0 : 0 < θ := lt_of_lt_of_le one_pos hθ
  /-- Step 1: the parametrized form with $t=1/\theta$. -/
  have h1 := sum_choose_mul_pow_le_exp D P (inv_nonneg.2 hθ0.le) (inv_le_one_of_one_le₀ hθ)
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos hθ0 P)] at h1
  /-- Step 2: $\theta^P\le\theta^x$ because $\theta\ge1$ and $P\le x$. -/
  have h2 : θ ^ P ≤ θ ^ x := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hθ hx
  calc ∑ j ∈ range (P + 1), (D.choose j : ℝ) ≤ Real.exp (θ⁻¹ * D) * θ ^ P := h1
    _ ≤ Real.exp (θ⁻¹ * D) * θ ^ x := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ = θ ^ x * Real.exp (θ⁻¹ * D) := mul_comm _ _

@[blueprint "lem:binomial-tail-classical"
  (statement := /-- \emph{(Binomial tail, classical form.)} For $1\le P\le D$:
    $\sum_{j=0}^{P}\binom Dj\le(eD/P)^P$. -/)]
theorem sum_choose_le_exp_mul_div_pow {D P : ℕ} (hP : 1 ≤ P) (hPD : P ≤ D) :
    ∑ j ∈ range (P + 1), (D.choose j : ℝ) ≤ (Real.exp 1 * D / P) ^ P := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hPD' : (P : ℝ) ≤ D := by exact_mod_cast hPD
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le hP0 hPD'
  have hθ : (1 : ℝ) ≤ (D : ℝ) / P := (one_le_div hP0).2 hPD'
  have h := sum_choose_le_rpow_mul_exp D P hθ le_rfl
  have h1 : ((D : ℝ) / P)⁻¹ * D = P := by field_simp
  have h2 : Real.exp (P : ℝ) = Real.exp 1 ^ P := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1, Real.rpow_natCast, h2, ← mul_pow] at h
  have h3 : (D : ℝ) / P * Real.exp 1 = Real.exp 1 * D / P := by ring
  rwa [h3] at h

/-! ## The closed form of the leaf count -/

-- HINT: `unfold petalBound`; `Nat.cast_div_le : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / n`, then
-- `Nat.cast_mul` (for instance `refine Nat.cast_div_le.trans ?_; rw [Nat.cast_mul]`).
@[blueprint "aux:exp-petal-bound-cast"
  (statement := /-- $P_0=\lfloor(k-1)u/\alpha\rfloor\le(k-1)u/\alpha$ (as real numbers; for
    $\alpha=0$ both sides are $0$). -/)]
lemma petalBound_cast_le (k α u : ℕ) :
    (petalBound k α u : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (u : ℝ) / (α : ℝ) := by
  unfold petalBound
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_mul]

-- HINT: `unfold pathBound; push_cast`; then `field_simp` (it needs `(α : ℝ) ≠ 0`:
-- `have hα' : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'`). The goal is
-- `(α * (4 * α) ^ q)⁻¹ * (u * (4 * α) ^ q) = u / α` with `q = 2 ^ (k - 2) - 1`.
@[blueprint "aux:exp-inv-mul-path-bound"
  (statement := /-- With $D_0=u(4\alpha)^{p-1}$ and $\theta=\alpha(4\alpha)^{p-1}$
    ($p=2^{k-2}$, $\alpha\ge1$): $D_0/\theta=u/\alpha$. -/)]
lemma inv_mul_pathBound (k u : ℕ) {α : ℕ} (hα : 0 < α) :
    ((α : ℝ) * (4 * (α : ℝ)) ^ (2 ^ (k - 2) - 1))⁻¹ * (pathBound k α u : ℝ) =
      (u : ℝ) / (α : ℝ) := by
  unfold pathBound
  push_cast
  have hα' : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  field_simp

-- HINT: `rcases Nat.eq_zero_or_pos α with rfl | h`; the case `α = 0` by `norm_num`. For `1 ≤ α`:
-- `(α + 1) ^ 3 = α ^ 3 + 3 * α ^ 2 + 3 * α + 1` (`ring`) and `α ≤ α ^ 2` (`Nat.le_self_pow`), or
-- `nlinarith [Nat.mul_le_mul h h, Nat.zero_le (α ^ 3)]`.
@[blueprint "aux:exp-four-mul-le-cube"
  (statement := /-- For every natural number $\alpha$: $4\alpha\le(\alpha+1)^3$. -/)]
lemma four_mul_le_succ_pow_three (α : ℕ) : 4 * α ≤ (α + 1) ^ 3 := by
  rcases Nat.eq_zero_or_pos α with h | h
  · subst h
    norm_num
  · nlinarith [Nat.mul_le_mul h h, Nat.zero_le (α ^ 3), Nat.one_le_pow 3 α h]

-- HINT: `(4 * α) ^ q ≤ ((α + 1) ^ 3) ^ q` by `Nat.pow_le_pow_left (four_mul_le_succ_pow_three α)
-- q`, and `((α + 1) ^ 3) ^ q = (α + 1) ^ (3 * q)` by `← pow_mul`; then `rw [pow_succ,
-- Nat.mul_comm]` and `Nat.mul_le_mul` with `Nat.le_succ α : α ≤ α + 1`.
@[blueprint "aux:exp-theta-le-succ-pow"
  (statement := /-- For natural numbers $\alpha,q$:
    $\alpha(4\alpha)^q\le(\alpha+1)^{3q+1}$ (because $4\alpha\le(\alpha+1)^3$). -/)]
lemma mul_four_mul_pow_le (α q : ℕ) : α * (4 * α) ^ q ≤ (α + 1) ^ (3 * q + 1) := by
  calc α * (4 * α) ^ q ≤ α * ((α + 1) ^ 3) ^ q :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (four_mul_le_succ_pow_three α) q)
    _ = α * (α + 1) ^ (3 * q) := by rw [← pow_mul]
    _ ≤ (α + 1) * (α + 1) ^ (3 * q) :=
        Nat.mul_le_mul_right _ (Nat.le_succ α)
    _ = (α + 1) ^ (3 * q + 1) := by rw [pow_succ]; ring

-- HINT: `Real.exp_one_lt_three : Real.exp 1 < 3` (also `Real.exp_one_lt_d9`), and
-- `(2 : ℝ) ≤ α` by `exact_mod_cast hα`; `linarith`.
@[blueprint "aux:exp-e-le-succ"
  (statement := /-- For a natural number $\alpha\ge2$: $e\le\alpha+1$. -/)]
lemma exp_one_le_cast_add_one {α : ℕ} (hα : 2 ≤ α) : Real.exp 1 ≤ (α : ℝ) + 1 := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h2 : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  linarith

-- HINT: `rw [← Real.exp_one_rpow y]`, then
-- `Real.rpow_le_rpow (Real.exp_nonneg 1) (exp_one_le_cast_add_one hα) hy`.
@[blueprint "aux:exp-exp-le-succ-rpow"
  (statement := /-- For a natural number $\alpha\ge2$ and real $y\ge0$:
    $e^{y}\le(\alpha+1)^{y}$. -/)]
lemma exp_le_cast_add_one_rpow {α : ℕ} (hα : 2 ≤ α) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y ≤ ((α : ℝ) + 1) ^ y := by
  rw [← Real.exp_one_rpow y]
  exact Real.rpow_le_rpow (Real.exp_nonneg 1) (exp_one_le_cast_add_one hα) hy

-- HINT: `have h : (α : ℝ) * (4 * α) ^ q ≤ ((α : ℝ) + 1) ^ (3 * q + 1) := by
-- exact_mod_cast mul_four_mul_pow_le α q`; then `Real.rpow_le_rpow (by positivity) h hx` and
-- `((α + 1) ^ (3 * q + 1)) ^ x = (α + 1) ^ (((3 * q + 1 : ℕ) : ℝ) * x)` by
-- `rw [Real.rpow_mul (by positivity), Real.rpow_natCast]`.
@[blueprint "aux:exp-theta-rpow-le"
  (statement := /-- For natural numbers $\alpha,q$ and real $x\ge0$:
    $\bigl(\alpha(4\alpha)^q\bigr)^{x}\le(\alpha+1)^{(3q+1)x}$. -/)]
lemma theta_rpow_le (α q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((α : ℝ) * (4 * (α : ℝ)) ^ q) ^ x ≤ ((α : ℝ) + 1) ^ (((3 * q + 1 : ℕ) : ℝ) * x) := by
  have h : (α : ℝ) * (4 * (α : ℝ)) ^ q ≤ ((α : ℝ) + 1) ^ (3 * q + 1) := by
    exact_mod_cast mul_four_mul_pow_le α q
  calc ((α : ℝ) * (4 * (α : ℝ)) ^ q) ^ x
      ≤ (((α : ℝ) + 1) ^ (3 * q + 1)) ^ x :=
        Real.rpow_le_rpow (by positivity) h hx
    _ = ((α : ℝ) + 1) ^ (((3 * q + 1 : ℕ) : ℝ) * x) := by
        rw [Real.rpow_mul (by positivity), Real.rpow_natCast]

-- HINT: `have h : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)`;
-- `push_cast` (the cast `c` of `k - 1` stays one atom); the goal is
-- `(3 * q + 1) * (c * y) + y ≤ 3 * c * (q + 1) * y`, i.e. `0 ≤ 2 * (c - 1) * y + y`:
-- `nlinarith [mul_nonneg (sub_nonneg.2 h) hy, hy]`.
@[blueprint "aux:exp-leaf-exponent-arith"
  (statement := /-- For $k\ge2$, a natural number $q$ and real $y\ge0$:
    $(3q+1)(k-1)y+y\le3(k-1)(q+1)y$ (the difference is $(2(k-1)-1)y\ge0$). -/)]
lemma leaf_exponent_arith {k : ℕ} (hk : 2 ≤ k) (q : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ((3 * q + 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * y) + y ≤
      ((3 * (k - 1) * (q + 1) : ℕ) : ℝ) * y := by
  have h : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k - 1)
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h) hy, hy]

-- HINT: `rw [mul_comm, Real.rpow_mul (by norm_num),
-- Real.rpow_logb (by norm_num) (by norm_num) ha]`.
@[blueprint "aux:exp-rpow-eq-two-rpow"
  (statement := /-- For real $a>0$ and $y$: $a^{y}=2^{y\log_2a}$. -/)]
lemma rpow_eq_two_rpow_mul_logb {a : ℝ} (ha : 0 < a) (y : ℝ) :
    a ^ y = (2 : ℝ) ^ (y * Real.logb 2 a) := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) ha]

@[blueprint "lem:quantipz-leaves-sum"
  (statement := /-- Let $k\ge2$, $\alpha\ge2$, $p=2^{k-2}$, and let $u\ge0$ be arbitrary. With
    $D_0=u(4\alpha)^{p-1}$ and $P_0=\lfloor(k-1)u/\alpha\rfloor$,
    \[ \sum_{j=0}^{P_0}\binom{D_0}{j}\le2^{\,3(k-1)p\,u\,\log_2(\alpha+1)/\alpha}. \]
    (For $u=2n$ the exponent is $6(k-1)p\,n\log_2(\alpha+1)/\alpha$.) -/)]
theorem sum_choose_pathBound_le {k α : ℕ} (hk : 2 ≤ k) (hα : 2 ≤ α) (u : ℕ) :
    ∑ j ∈ range (petalBound k α u + 1), ((pathBound k α u).choose j : ℝ) ≤
      (2 : ℝ) ^ (((3 * (k - 1) * pk k : ℕ) : ℝ) * (u : ℝ) * Real.logb 2 ((α : ℝ) + 1) /
        (α : ℝ)) := by
  have hpk : pk k = (2 ^ (k - 2) - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
    simp only [pk]
    omega
  have hα0 : (0 : ℝ) < α := by exact_mod_cast (by omega : 0 < α)
  have hα1 : (1 : ℝ) ≤ α := by exact_mod_cast (by omega : 1 ≤ α)
  have hb0 : (0 : ℝ) < (α : ℝ) + 1 := by linarith
  have hb1 : (1 : ℝ) ≤ (α : ℝ) + 1 := by linarith
  have hy0 : (0 : ℝ) ≤ (u : ℝ) / (α : ℝ) := by positivity
  have hx0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * ((u : ℝ) / (α : ℝ)) := by positivity
  /-- Step 1: $\theta=\alpha(4\alpha)^{p-1}\ge1$ and $D_0/\theta=u/\alpha$. -/
  have hθ : (1 : ℝ) ≤ (α : ℝ) * (4 * (α : ℝ)) ^ (2 ^ (k - 2) - 1) := by
    have h4 : (1 : ℝ) ≤ (4 * (α : ℝ)) ^ (2 ^ (k - 2) - 1) := one_le_pow₀ (by linarith)
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (α : ℝ) * (4 * (α : ℝ)) ^ (2 ^ (k - 2) - 1) := mul_le_mul hα1 h4 zero_le_one hα0.le
  /-- Step 2: the binomial tail with $\theta$ and $x=(k-1)u/\alpha\ge P_0$. -/
  have hP : (petalBound k α u : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * ((u : ℝ) / (α : ℝ)) := by
    rw [← mul_div_assoc]
    exact petalBound_cast_le k α u
  have h1 := sum_choose_le_rpow_mul_exp (pathBound k α u) (petalBound k α u) hθ hP
  rw [inv_mul_pathBound k u (by omega)] at h1
  /-- Step 3: $\theta\le(\alpha+1)^{3p-2}$ and $e\le\alpha+1$. -/
  have h2 := theta_rpow_le α (2 ^ (k - 2) - 1) hx0
  have h3 := exp_le_cast_add_one_rpow hα hy0
  /-- Step 4: collect the exponents: $(3p-2)(k-1)u/\alpha+u/\alpha\le3(k-1)pu/\alpha$. -/
  have h4 : ((α : ℝ) + 1) ^ (((3 * (2 ^ (k - 2) - 1) + 1 : ℕ) : ℝ) *
        (((k - 1 : ℕ) : ℝ) * ((u : ℝ) / (α : ℝ)))) * ((α : ℝ) + 1) ^ ((u : ℝ) / (α : ℝ)) ≤
      ((α : ℝ) + 1) ^ (((3 * (k - 1) * (2 ^ (k - 2) - 1 + 1) : ℕ) : ℝ) *
        ((u : ℝ) / (α : ℝ))) := by
    rw [← Real.rpow_add hb0]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (leaf_exponent_arith hk _ hy0)
  calc ∑ j ∈ range (petalBound k α u + 1), ((pathBound k α u).choose j : ℝ)
      ≤ ((α : ℝ) * (4 * (α : ℝ)) ^ (2 ^ (k - 2) - 1)) ^
          (((k - 1 : ℕ) : ℝ) * ((u : ℝ) / (α : ℝ))) * Real.exp ((u : ℝ) / (α : ℝ)) := h1
    _ ≤ ((α : ℝ) + 1) ^ (((3 * (2 ^ (k - 2) - 1) + 1 : ℕ) : ℝ) *
          (((k - 1 : ℕ) : ℝ) * ((u : ℝ) / (α : ℝ)))) * ((α : ℝ) + 1) ^ ((u : ℝ) / (α : ℝ)) :=
        mul_le_mul h2 h3 (Real.exp_nonneg _) (Real.rpow_nonneg hb0.le _)
    _ ≤ ((α : ℝ) + 1) ^ (((3 * (k - 1) * (2 ^ (k - 2) - 1 + 1) : ℕ) : ℝ) *
          ((u : ℝ) / (α : ℝ))) := h4
    _ = (2 : ℝ) ^ (((3 * (k - 1) * pk k : ℕ) : ℝ) * (u : ℝ) * Real.logb 2 ((α : ℝ) + 1) /
          (α : ℝ)) := by
        rw [rpow_eq_two_rpow_mul_logb hb0, ← hpk]
        congr 1
        ring

section Leaves

variable {L : Type*} [Fintype L] [LinearOrder L]

@[blueprint "lem:quantipz-leaves-closed"
  (statement := /-- \emph{(Number of leaves, closed form; `eq:ipzleaves`.)} Let $k\ge2$,
    $\alpha\ge2$, $p=2^{k-2}$, and let $F$ be any formula over $u$ literals. The branching tree
    $\mathcal T(F,\alpha)$ is finite and
    \[ \#\{\text{leaves of }\mathcal T(F,\alpha)\}\le2^{\,3(k-1)p\,u\,\log_2(\alpha+1)/\alpha}. \]
    For $u=2n$ literals this is $2^{6(k-1)p\,n\log_2(\alpha+1)/\alpha}$, the bound
    $2^{O_k(n\log(\alpha+1)/\alpha)}$ of the manuscript with the explicit constant
    $C_k=6(k-1)2^{k-2}$. -/)]
theorem card_leafWords_le_two_rpow {k α : ℕ} (hk : 2 ≤ k) (hα : 2 ≤ α) (F : Finset (Finset L)) :
    (leafWords k α F).Finite ∧
      ((leafWords k α F).ncard : ℝ) ≤
        (2 : ℝ) ^ (((3 * (k - 1) * pk k : ℕ) : ℝ) * (Fintype.card L : ℝ) *
          Real.logb 2 ((α : ℝ) + 1) / (α : ℝ)) := by
  obtain ⟨hfin, hcard⟩ := card_leafWords_le hk hα F
  refine ⟨hfin, ?_⟩
  have h1 : ((leafWords k α F).ncard : ℝ) ≤
      ∑ j ∈ range (petalBound k α (Fintype.card L) + 1),
        ((pathBound k α (Fintype.card L)).choose j : ℝ) := by
    exact_mod_cast hcard
  exact h1.trans (sum_choose_pathBound_le hk hα _)

end Leaves

/-! ## The choice of the flower threshold -/

/-- `μ = ⌈log₂ (ℓ + 1)⌉`, as a natural number. -/
@[blueprint "def:dense-mu"
  (statement := /-- For a natural number $\ell$, $\mu(\ell):=\lceil\log_2(\ell+1)\rceil$ (the
    least natural number $m$ with $\ell+1\le2^m$). -/)]
noncomputable def denseMu (ℓ : ℕ) : ℕ := ⌈Real.logb 2 ((ℓ : ℝ) + 1)⌉₊

/-- The flower threshold of the general case: `α = max 2 ⌈(ℓ μ)^(1/(p+1))⌉`. -/
@[blueprint "def:dense-alpha"
  (statement := /-- The flower threshold of the general case (proof of
    `lem:uniformtransfer`): for natural numbers $p,\ell$,
    \[ \alpha(p,\ell):=\max\bigl\{2,\ \lceil(\ell\,\mu(\ell))^{1/(p+1)}\rceil\bigr\}, \]
    a natural number (the least integer $a\ge2$ with $a^{p+1}\ge\ell\mu(\ell)$). It is used
    with $p=p_k$ and $\ell=\ell_n$. -/)]
noncomputable def denseAlpha (p ℓ : ℕ) : ℕ :=
  max 2 ⌈((ℓ : ℝ) * (denseMu ℓ : ℝ)) ^ ((1 : ℝ) / ((p : ℝ) + 1))⌉₊

-- HINT: `rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]`; then
-- `(1 : ℝ) ≤ ℓ` by `exact_mod_cast hℓ` and `linarith`.
@[blueprint "aux:exp-one-le-logb-succ"
  (statement := /-- For a natural number $\ell\ge1$: $\log_2(\ell+1)\ge1$. -/)]
lemma one_le_logb_cast_add_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ Real.logb 2 ((ℓ : ℝ) + 1) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  linarith

-- HINT: `Nat.le_ceil _` (after `unfold denseMu`).
@[blueprint "aux:exp-logb-le-mu"
  (statement := /-- $\log_2(\ell+1)\le\mu(\ell)$. -/)]
lemma logb_le_denseMu (ℓ : ℕ) : Real.logb 2 ((ℓ : ℝ) + 1) ≤ (denseMu ℓ : ℝ) := by
  unfold denseMu
  exact Nat.le_ceil _

-- HINT: `unfold denseMu`; `have h1 := one_le_logb_cast_add_one hℓ`;
-- `have h2 := Nat.ceil_lt_add_one (le_trans zero_le_one h1)` (`(⌈a⌉₊ : ℝ) < a + 1` for
-- `0 ≤ a`); `linarith`.
@[blueprint "aux:exp-mu-le-two-logb"
  (statement := /-- For $\ell\ge1$: $\mu(\ell)\le2\log_2(\ell+1)$ (because
    $\mu(\ell)<\log_2(\ell+1)+1$ and $\log_2(\ell+1)\ge1$). -/)]
lemma denseMu_le_two_mul_logb {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (denseMu ℓ : ℝ) ≤ 2 * Real.logb 2 ((ℓ : ℝ) + 1) := by
  unfold denseMu
  have h1 : (1 : ℝ) ≤ Real.logb 2 ((ℓ : ℝ) + 1) := one_le_logb_cast_add_one hℓ
  have h2 : ((⌈Real.logb 2 ((ℓ : ℝ) + 1)⌉₊ : ℕ) : ℝ) < Real.logb 2 ((ℓ : ℝ) + 1) + 1 :=
    Nat.ceil_lt_add_one (le_trans zero_le_one h1)
  linarith

-- HINT: `unfold denseMu`; `rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num)
-- (by positivity), Real.rpow_natCast]`; the goal `(ℓ : ℝ) + 1 ≤ 2 ^ ℓ` is the cast
-- (`exact_mod_cast`) of `ℓ + 1 ≤ 2 ^ ℓ`, which is `Nat.lt_two_pow_self : ℓ < 2 ^ ℓ`.
@[blueprint "aux:exp-mu-le-self"
  (statement := /-- $\mu(\ell)\le\ell$ for every natural number $\ell$ (because
    $\ell+1\le2^{\ell}$). -/)]
lemma denseMu_le_self (ℓ : ℕ) : denseMu ℓ ≤ ℓ := by
  unfold denseMu
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  have h : (ℓ : ℝ) + 1 ≤ (2 : ℝ) ^ ℓ := by
    have := Nat.lt_two_pow_self (n := ℓ)
    exact_mod_cast (by omega : ℓ + 1 ≤ 2 ^ ℓ)
  exact h

-- HINT: `rw [Nat.cast_max]; refine max_le ?_ ?_`. First goal `((2 : ℕ) : ℝ) ≤ 2 * x`:
-- `push_cast; linarith`. Second goal: `Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)` gives
-- `(⌈x⌉₊ : ℝ) < x + 1`; `linarith`.
@[blueprint "aux:exp-max-two-ceil-le"
  (statement := /-- For real $x\ge1$: $\max\{2,\lceil x\rceil\}\le2x$. -/)]
lemma cast_max_two_ceil_le {x : ℝ} (hx : 1 ≤ x) : ((max 2 ⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · push_cast
    linarith
  · have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith

-- HINT: `(Nat.le_ceil x).trans (by exact_mod_cast le_max_right 2 ⌈x⌉₊)`.
@[blueprint "aux:exp-le-max-two-ceil"
  (statement := /-- For real $x$: $x\le\max\{2,\lceil x\rceil\}$ (the ceiling as a natural
    number). -/)]
lemma le_cast_max_two_ceil (x : ℝ) : x ≤ ((max 2 ⌈x⌉₊ : ℕ) : ℝ) := by
  exact (Nat.le_ceil x).trans (by exact_mod_cast le_max_right 2 ⌈x⌉₊)

-- HINT: with `s := 1 / ((p : ℝ) + 1)`: `z ^ s ≤ (a ^ 2) ^ s` (`Real.rpow_le_rpow hz0 hz`);
-- `(a ^ 2) ^ s = a ^ (2 * s)` (`rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]`);
-- `a ^ (2 * s) ≤ a ^ (1 : ℝ)` by `Real.rpow_le_rpow_of_exponent_le ha`, where `2 * s ≤ 1` since
-- `(2 : ℝ) ≤ p + 1` (`rw [mul_one_div, div_le_one (by positivity)]`); finally `Real.rpow_one`.
@[blueprint "aux:exp-rpow-le-of-le-sq"
  (statement := /-- For a natural number $p\ge1$ and real numbers $a\ge1$, $0\le z\le a^2$:
    $z^{1/(p+1)}\le a$. -/)]
lemma rpow_inv_succ_le_of_le_sq {p : ℕ} (hp : 1 ≤ p) {a z : ℝ} (ha : 1 ≤ a) (hz0 : 0 ≤ z)
    (hz : z ≤ a ^ 2) : z ^ ((1 : ℝ) / ((p : ℝ) + 1)) ≤ a := by
  have hp1 : (2 : ℝ) ≤ (p : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hs : (1 : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h2s : 2 * ((1 : ℝ) / ((p : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
  calc z ^ ((1 : ℝ) / ((p : ℝ) + 1))
      ≤ (a ^ 2) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := Real.rpow_le_rpow hz0 hz (by positivity)
    _ = a ^ (2 * ((1 : ℝ) / ((p : ℝ) + 1))) := by
        rw [← Real.rpow_two, ← Real.rpow_mul ha0.le]
    _ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha h2s
    _ = a := Real.rpow_one a

-- HINT: `rw [← Real.rpow_add hx, ← add_div, div_self (by positivity), Real.rpow_one]`.
@[blueprint "aux:exp-rpow-split"
  (statement := /-- For a natural number $p$ and real $x>0$:
    $x^{p/(p+1)}\,x^{1/(p+1)}=x$. -/)]
lemma rpow_mul_rpow_inv_succ (p : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ ((p : ℝ) / ((p : ℝ) + 1)) * x ^ ((1 : ℝ) / ((p : ℝ) + 1)) = x := by
  rw [← Real.rpow_add hx, ← add_div, div_self (by positivity), Real.rpow_one]

-- HINT: `have h := rpow_mul_rpow_inv_succ p hL`;
-- `rw [Real.mul_rpow hx.le hL.le, div_eq_div_iff (by positivity) (by positivity)]`; the goal
-- `L * x ^ s = L ^ (p / (p + 1)) * (x ^ s * L ^ s)` (`s = 1 / (p + 1)`) follows from `h`:
-- `linear_combination (-(x ^ ((1 : ℝ) / ((p : ℝ) + 1)))) * h`.
@[blueprint "aux:exp-balance-algebra-log"
  (statement := /-- For a natural number $p$ and real $x,L>0$:
    $\dfrac{L}{(xL)^{1/(p+1)}}=\dfrac{L^{p/(p+1)}}{x^{1/(p+1)}}$. -/)]
lemma div_mul_rpow_inv_succ (p : ℕ) {x L : ℝ} (hx : 0 < x) (hL : 0 < L) :
    L / (x * L) ^ ((1 : ℝ) / ((p : ℝ) + 1)) =
      L ^ ((p : ℝ) / ((p : ℝ) + 1)) / x ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
  have h := rpow_mul_rpow_inv_succ p hL
  rw [Real.mul_rpow hx.le hL.le, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(x ^ ((1 : ℝ) / ((p : ℝ) + 1)))) * h

-- HINT: `rw [← Real.rpow_natCast, ← Real.rpow_mul hz]`, then `congr 1` and `field_simp` (or
-- `rw [one_div_mul_eq_div]`): the exponent is `1 / (p + 1) * p = p / (p + 1)`.
@[blueprint "aux:exp-rpow-inv-succ-pow"
  (statement := /-- For a natural number $p$ and real $z\ge0$:
    $\bigl(z^{1/(p+1)}\bigr)^{p}=z^{p/(p+1)}$. -/)]
lemma rpow_inv_succ_pow (p : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (z ^ ((1 : ℝ) / ((p : ℝ) + 1))) ^ p = z ^ ((p : ℝ) / ((p : ℝ) + 1)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
  congr 1
  rw [one_div_mul_eq_div]

-- HINT: `rw [Real.mul_rpow (by norm_num) hz]`; `(2 : ℝ) ^ (p / (p + 1)) ≤ 2 ^ (1 : ℝ)` by
-- `Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one (by positivity)).2 (by linarith))`,
-- `Real.rpow_one`; conclude with `mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hz _)`.
@[blueprint "aux:exp-two-mul-rpow-le"
  (statement := /-- For a natural number $p$ and real $z\ge0$:
    $(2z)^{p/(p+1)}\le2\,z^{p/(p+1)}$. -/)]
lemma two_mul_rpow_le (p : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (2 * z) ^ ((p : ℝ) / ((p : ℝ) + 1)) ≤ 2 * z ^ ((p : ℝ) / ((p : ℝ) + 1)) := by
  rw [Real.mul_rpow (by norm_num) hz]
  have hle : (p : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (p : ℝ) + 1)]
    linarith
  have h1 : (2 : ℝ) ^ ((p : ℝ) / ((p : ℝ) + 1)) ≤ 2 ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
  rw [Real.rpow_one] at h1
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hz _)

-- HINT: `have h := rpow_mul_rpow_inv_succ p hx`;
-- `rw [Real.mul_rpow hx.le hL.le, div_eq_div_iff hx.ne' (by positivity)]`; the goal
-- `x ^ r * L ^ r * x ^ s = L ^ r * x` (`r = p / (p + 1)`, `s = 1 / (p + 1)`) follows from `h`:
-- `linear_combination (L ^ ((p : ℝ) / ((p : ℝ) + 1))) * h`.
@[blueprint "aux:exp-balance-algebra-pow"
  (statement := /-- For a natural number $p$ and real $x,L>0$:
    $\dfrac{(xL)^{p/(p+1)}}{x}=\dfrac{L^{p/(p+1)}}{x^{1/(p+1)}}$. -/)]
lemma mul_rpow_div_eq (p : ℕ) {x L : ℝ} (hx : 0 < x) (hL : 0 < L) :
    (x * L) ^ ((p : ℝ) / ((p : ℝ) + 1)) / x =
      L ^ ((p : ℝ) / ((p : ℝ) + 1)) / x ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
  have h := rpow_mul_rpow_inv_succ p hx
  rw [Real.mul_rpow hx.le hL.le, div_eq_div_iff hx.ne' (by positivity)]
  linear_combination (L ^ ((p : ℝ) / ((p : ℝ) + 1))) * h

@[blueprint "lem:dense-alpha-two-le"
  (statement := /-- $\alpha(p,\ell)\ge2$. -/)]
theorem two_le_denseAlpha (p ℓ : ℕ) : 2 ≤ denseAlpha p ℓ :=
  le_max_left _ _

@[blueprint "lem:dense-alpha-le"
  (statement := /-- For $p\ge1$ and $\ell\ge2$: $\alpha(p,\ell)\le\ell$ (because
    $\mu(\ell)\le\ell$, so $(\ell\mu(\ell))^{1/(p+1)}\le(\ell^2)^{1/2}=\ell$). In particular the
    threshold is at most $\ell_n$, polynomially bounded in $n$. -/)]
theorem denseAlpha_le {p ℓ : ℕ} (hp : 1 ≤ p) (hℓ : 2 ≤ ℓ) : denseAlpha p ℓ ≤ ℓ := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hμ : (denseMu ℓ : ℝ) ≤ ℓ := by exact_mod_cast denseMu_le_self ℓ
  have hz : (ℓ : ℝ) * (denseMu ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hμ (by positivity)
  exact max_le hℓ (Nat.ceil_le.2 (rpow_inv_succ_le_of_le_sq hp hℓ1 (by positivity) hz))

@[blueprint "lem:dense-balance-log"
  (statement := /-- \emph{(The balance, first term.)} For $p\ge1$, $\ell\ge2$ and
    $\alpha=\alpha(p,\ell)$:
    \[ \frac{\log_2(\alpha+1)}{\alpha}\le
       \frac{(\log_2(\ell+1))^{p/(p+1)}}{\ell^{1/(p+1)}}. \]
    (Constant $1$: $\alpha\le\ell$ bounds the numerator by $\log_2(\ell+1)$ and
    $\alpha\ge(\ell\log_2(\ell+1))^{1/(p+1)}$ the denominator.) -/)]
theorem logb_denseAlpha_div_le {p ℓ : ℕ} (hp : 1 ≤ p) (hℓ : 2 ≤ ℓ) :
    Real.logb 2 ((denseAlpha p ℓ : ℝ) + 1) / (denseAlpha p ℓ : ℝ) ≤
      Real.logb 2 ((ℓ : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
        (ℓ : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hL1 : 1 ≤ Real.logb 2 ((ℓ : ℝ) + 1) := one_le_logb_cast_add_one (by omega)
  have hL0 : 0 < Real.logb 2 ((ℓ : ℝ) + 1) := lt_of_lt_of_le one_pos hL1
  have ha2 : (2 : ℝ) ≤ (denseAlpha p ℓ : ℝ) := by exact_mod_cast two_le_denseAlpha p ℓ
  have haℓ : (denseAlpha p ℓ : ℝ) ≤ ℓ := by exact_mod_cast denseAlpha_le hp hℓ
  /-- Step 1: the numerator, by $\alpha\le\ell$. -/
  have h1 : Real.logb 2 ((denseAlpha p ℓ : ℝ) + 1) ≤ Real.logb 2 ((ℓ : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  /-- Step 2: the denominator, by
  $\alpha\ge(\ell\mu)^{1/(p+1)}\ge(\ell\log_2(\ell+1))^{1/(p+1)}$. -/
  have h2 : ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ^ ((1 : ℝ) / ((p : ℝ) + 1)) ≤
      (denseAlpha p ℓ : ℝ) :=
    calc ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ^ ((1 : ℝ) / ((p : ℝ) + 1))
        ≤ ((ℓ : ℝ) * (denseMu ℓ : ℝ)) ^ ((1 : ℝ) / ((p : ℝ) + 1)) :=
          Real.rpow_le_rpow (mul_nonneg hℓ0.le hL0.le)
            (mul_le_mul_of_nonneg_left (logb_le_denseMu ℓ) hℓ0.le) (by positivity)
      _ ≤ (denseAlpha p ℓ : ℝ) := le_cast_max_two_ceil _
  have h3 : 0 < ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ^ ((1 : ℝ) / ((p : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (mul_pos hℓ0 hL0) _
  /-- Step 3: divide, and simplify $L/(\ell L)^{1/(p+1)}$. -/
  calc Real.logb 2 ((denseAlpha p ℓ : ℝ) + 1) / (denseAlpha p ℓ : ℝ)
      ≤ Real.logb 2 ((ℓ : ℝ) + 1) /
          ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ^ ((1 : ℝ) / ((p : ℝ) + 1)) :=
        div_le_div₀ hL0.le h1 h3 h2
    _ = Real.logb 2 ((ℓ : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
          (ℓ : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := div_mul_rpow_inv_succ p hℓ0 hL0

@[blueprint "lem:dense-balance-pow"
  (statement := /-- \emph{(The balance, second term.)} For a natural number $p$, $\ell\ge2$
    and $\alpha=\alpha(p,\ell)$:
    \[ \frac{\alpha^{p}}{\ell}\le
       2^{p+1}\,\frac{(\log_2(\ell+1))^{p/(p+1)}}{\ell^{1/(p+1)}}. \]
    (Because $\alpha\le2(\ell\mu)^{1/(p+1)}$ and $\mu\le2\log_2(\ell+1)$.) -/)]
theorem denseAlpha_pow_div_le (p : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (denseAlpha p ℓ : ℝ) ^ p / (ℓ : ℝ) ≤
      2 ^ (p + 1) * (Real.logb 2 ((ℓ : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
        (ℓ : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1))) := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hL1 : 1 ≤ Real.logb 2 ((ℓ : ℝ) + 1) := one_le_logb_cast_add_one (by omega)
  have hL0 : 0 < Real.logb 2 ((ℓ : ℝ) + 1) := lt_of_lt_of_le one_pos hL1
  have hμ1 : (1 : ℝ) ≤ (denseMu ℓ : ℝ) := hL1.trans (logb_le_denseMu ℓ)
  have hμ2 : (denseMu ℓ : ℝ) ≤ 2 * Real.logb 2 ((ℓ : ℝ) + 1) :=
    denseMu_le_two_mul_logb (by omega)
  have hz1 : (1 : ℝ) ≤ (ℓ : ℝ) * (denseMu ℓ : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ (ℓ : ℝ) * (denseMu ℓ : ℝ) := mul_le_mul hℓ1 hμ1 zero_le_one hℓ0.le
  have hz0 : (0 : ℝ) ≤ (ℓ : ℝ) * (denseMu ℓ : ℝ) := le_trans zero_le_one hz1
  have hzL0 : (0 : ℝ) ≤ (ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1) := mul_nonneg hℓ0.le hL0.le
  /-- Step 1: $\alpha\le2(\ell\mu)^{1/(p+1)}$, because $(\ell\mu)^{1/(p+1)}\ge1$. -/
  have h1 : (denseAlpha p ℓ : ℝ) ≤
      2 * ((ℓ : ℝ) * (denseMu ℓ : ℝ)) ^ ((1 : ℝ) / ((p : ℝ) + 1)) :=
    cast_max_two_ceil_le (Real.one_le_rpow hz1 (by positivity))
  /-- Step 2: $\alpha^p\le2^p(\ell\mu)^{p/(p+1)}$. -/
  have h2 : (denseAlpha p ℓ : ℝ) ^ p ≤
      2 ^ p * ((ℓ : ℝ) * (denseMu ℓ : ℝ)) ^ ((p : ℝ) / ((p : ℝ) + 1)) :=
    calc (denseAlpha p ℓ : ℝ) ^ p
        ≤ (2 * ((ℓ : ℝ) * (denseMu ℓ : ℝ)) ^ ((1 : ℝ) / ((p : ℝ) + 1))) ^ p :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h1 p
      _ = 2 ^ p * ((ℓ : ℝ) * (denseMu ℓ : ℝ)) ^ ((p : ℝ) / ((p : ℝ) + 1)) := by
          rw [mul_pow, rpow_inv_succ_pow p hz0]
  /-- Step 3: $(\ell\mu)^{p/(p+1)}\le2(\ell\log_2(\ell+1))^{p/(p+1)}$, because
  $\mu\le2\log_2(\ell+1)$. -/
  have h3 : ((ℓ : ℝ) * (denseMu ℓ : ℝ)) ^ ((p : ℝ) / ((p : ℝ) + 1)) ≤
      2 * ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ^ ((p : ℝ) / ((p : ℝ) + 1)) := by
    have h31 : (ℓ : ℝ) * (denseMu ℓ : ℝ) ≤ 2 * ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) := by
      have := mul_le_mul_of_nonneg_left hμ2 hℓ0.le
      linarith
    exact (Real.rpow_le_rpow hz0 h31 (by positivity)).trans (two_mul_rpow_le p hzL0)
  /-- Step 4: divide by $\ell$ and simplify $(\ell L)^{p/(p+1)}/\ell$. -/
  calc (denseAlpha p ℓ : ℝ) ^ p / (ℓ : ℝ)
      ≤ 2 ^ p * (2 * ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ^ ((p : ℝ) / ((p : ℝ) + 1))) /
          (ℓ : ℝ) :=
        div_le_div_of_nonneg_right
          (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) hℓ0.le
    _ = 2 ^ (p + 1) * (((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) + 1)) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
          (ℓ : ℝ)) := by
        rw [pow_succ]
        ring
    _ = 2 ^ (p + 1) * (Real.logb 2 ((ℓ : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
          (ℓ : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1))) := by
        rw [mul_rpow_div_eq p hℓ0 hL0]

@[blueprint "lem:dense-balance"
  (statement := /-- \emph{(The balance of `eq:densebalance`.)} Let $p\ge1$ and $\ell\ge2$ be
    natural numbers, $\mu=\lceil\log_2(\ell+1)\rceil$ and
    $\alpha=\max\{2,\lceil(\ell\mu)^{1/(p+1)}\rceil\}$. With
    $h:=(\log_2(\ell+1))^{p/(p+1)}/\ell^{1/(p+1)}$,
    \[ \frac{\log_2(\alpha+1)}{\alpha}\le h,\qquad\frac{\alpha^{p}}{\ell}\le2^{p+1}h. \]
    These are the two $O_k$-estimates at the end of the proof of `lem:uniformtransfer`, with
    the explicit constants $1$ and $2^{p+1}$. -/)]
theorem dense_balance {p ℓ : ℕ} (hp : 1 ≤ p) (hℓ : 2 ≤ ℓ) :
    Real.logb 2 ((denseAlpha p ℓ : ℝ) + 1) / (denseAlpha p ℓ : ℝ) ≤
        Real.logb 2 ((ℓ : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
          (ℓ : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1)) ∧
      (denseAlpha p ℓ : ℝ) ^ p / (ℓ : ℝ) ≤
        2 ^ (p + 1) * (Real.logb 2 ((ℓ : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
          (ℓ : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1))) :=
  ⟨logb_denseAlpha_div_le hp hℓ, denseAlpha_pow_div_le p hℓ⟩

/-! ## The balance in terms of `g_k(n)` -/

@[blueprint "lem:bounds-g-eq-mul"
  (statement := /-- $g_k(n)=n\cdot h$ with
    $h=(\log_2(\ell_n+1))^{p_k/(p_k+1)}/\ell_n^{1/(p_k+1)}$. -/)]
theorem g_eq_mul (k n : ℕ) :
    g k n = (n : ℝ) * (Real.logb 2 ((ell n : ℝ) + 1) ^ ((pk k : ℝ) / ((pk k : ℝ) + 1)) /
      (ell n : ℝ) ^ ((1 : ℝ) / ((pk k : ℝ) + 1))) := by
  unfold g
  ring

@[blueprint "lem:dense-balance-g-log"
  (statement := /-- \emph{(First term of `eq:densebalance`, with $u=2n$ literals.)} For all
    $k,n$, with $\alpha=\alpha(p_k,\ell_n)$:
    $2n\,\log_2(\alpha+1)/\alpha\le2\,g_k(n)$. -/)]
theorem two_mul_logb_denseAlpha_le (k n : ℕ) :
    ((2 * n : ℕ) : ℝ) * Real.logb 2 ((denseAlpha (pk k) (ell n) : ℝ) + 1) /
      (denseAlpha (pk k) (ell n) : ℝ) ≤ 2 * g k n := by
  have h := logb_denseAlpha_div_le (pk_pos k) (two_le_ell n)
  have hn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [g_eq_mul, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h hn).trans (le_of_eq ?_)
  push_cast
  ring

@[blueprint "lem:dense-balance-g-pow"
  (statement := /-- \emph{(Second term of `eq:densebalance`.)} For all $k,n$, with
    $\alpha=\alpha(p_k,\ell_n)$ and $p=p_k$: $n\,\alpha^{p}/\ell_n\le2^{p+1}g_k(n)$. -/)]
theorem mul_denseAlpha_pow_div_le (k n : ℕ) :
    (n : ℝ) * (denseAlpha (pk k) (ell n) : ℝ) ^ pk k / (ell n : ℝ) ≤
      2 ^ (pk k + 1) * g k n := by
  have h := denseAlpha_pow_div_le (pk k) (two_le_ell n)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  rw [g_eq_mul, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h hn).trans (le_of_eq ?_)
  ring

section LeavesG

variable {L : Type*} [Fintype L] [LinearOrder L]

@[blueprint "lem:quantipz-leaves-g"
  (statement := /-- \emph{(Number of leaves at the balanced threshold.)} Let $k\ge2$, let $F$
    be a formula over $u=2n$ literals, and $\alpha=\alpha(p_k,\ell_n)$. The tree
    $\mathcal T(F,\alpha)$ is finite and has at most $2^{6(k-1)p_k\,g_k(n)}$ leaves. -/)]
theorem card_leafWords_denseAlpha_le {k n : ℕ} (hk : 2 ≤ k) (hL : Fintype.card L = 2 * n)
    (F : Finset (Finset L)) :
    (leafWords k (denseAlpha (pk k) (ell n)) F).Finite ∧
      ((leafWords k (denseAlpha (pk k) (ell n)) F).ncard : ℝ) ≤
        (2 : ℝ) ^ (((6 * (k - 1) * pk k : ℕ) : ℝ) * g k n) := by
  obtain ⟨hfin, hcard⟩ :=
    card_leafWords_le_two_rpow hk (two_le_denseAlpha (pk k) (ell n)) F
  refine ⟨hfin, hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  rw [hL]
  have h := two_mul_logb_denseAlpha_le k n
  have hc : (0 : ℝ) ≤ ((3 * (k - 1) * pk k : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((3 * (k - 1) * pk k : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) *
        Real.logb 2 ((denseAlpha (pk k) (ell n) : ℝ) + 1) / (denseAlpha (pk k) (ell n) : ℝ)
      = ((3 * (k - 1) * pk k : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) *
          Real.logb 2 ((denseAlpha (pk k) (ell n) : ℝ) + 1) /
            (denseAlpha (pk k) (ell n) : ℝ)) := by ring
    _ ≤ ((3 * (k - 1) * pk k : ℕ) : ℝ) * (2 * g k n) := mul_le_mul_of_nonneg_left h hc
    _ = ((6 * (k - 1) * pk k : ℕ) : ℝ) * g k n := by
        push_cast
        ring

end LeavesG

/-! ## The size of a leaf at the balanced threshold -/

-- HINT: `unfold leafBound; refine Nat.mul_le_mul_left u ?_`. With `X := 4 ^ (2 ^ (k - 2) - 1) *
-- α ^ 2 ^ (k - 2)`: `2 ≤ X` from `Nat.one_le_pow` (`1 ≤ 4 ^ _`), `Nat.le_self_pow (by positivity)
-- α` (`α ≤ α ^ 2 ^ (k - 2)`) and `Nat.mul_le_mul`. Then `2 + (k - 1) * X ≤ k * X`: write
-- `k = m + 2` (`Nat.exists_eq_add_of_le hk`), so `k - 1 = m + 1`; `nlinarith` or `Nat.succ_mul`.
@[blueprint "aux:exp-leaf-bound-le"
  (statement := /-- For $k\ge2$, $\alpha\ge2$, $p=2^{k-2}$:
    $u\bigl(2+(k-1)4^{p-1}\alpha^{p}\bigr)\le u\,k\,4^{p-1}\alpha^{p}$ (because
    $2\le4^{p-1}\alpha^{p}$). -/)]
lemma leafBound_le {k α : ℕ} (hk : 2 ≤ k) (hα : 2 ≤ α) (u : ℕ) :
    leafBound k α u ≤ u * (k * (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2))) := by
  unfold leafBound
  refine Nat.mul_le_mul_left u ?_
  have h4pos : 0 < 4 ^ (2 ^ (k - 2) - 1) := by positivity
  have h4 : 1 ≤ 4 ^ (2 ^ (k - 2) - 1) := by omega
  have hαpow : α ≤ α ^ 2 ^ (k - 2) :=
    Nat.le_self_pow (pow_ne_zero (k - 2) (by norm_num)) α
  have hX : 2 ≤ 4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2) := by
    calc
      2 = 1 * 2 := by norm_num
      _ ≤ 4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2) :=
        Nat.mul_le_mul h4 (hα.trans hαpow)
  have hk' : k = (k - 1) + 1 := by omega
  calc
    2 + (k - 1) * (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2))
        ≤ (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2)) +
          (k - 1) * (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2)) :=
      Nat.add_le_add_right hX _
    _ = ((k - 1) + 1) * (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2)) := by ring
    _ = k * (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2)) := by rw [← hk']

-- HINT: `2 ^ (q + 2) = 2 ^ q * 4` (`pow_add`, `norm_num`), `(8 : ℕ) ^ q = 4 ^ q * 2 ^ q`
-- (`← mul_pow`, `norm_num`) and `8 ^ (q + 1) = 8 ^ q * 8` (`pow_succ`); then `ring`. Or by
-- induction on `q` (`pow_succ`, `nlinarith [ih]`).
@[blueprint "aux:exp-pow-arith"
  (statement := /-- $2\cdot4^{q}\cdot2^{q+2}=8^{q+1}$. -/)]
lemma two_mul_four_pow_mul_two_pow (q : ℕ) : 2 * 4 ^ q * 2 ^ (q + 2) = 8 ^ (q + 1) := by
  have h8 : (8 : ℕ) = 2 * 4 := by norm_num
  rw [h8, mul_pow, pow_add, pow_add]
  ring

@[blueprint "lem:dense-leaf-size"
  (statement := /-- \emph{(Leaf size at the balanced threshold.)} Let $k\ge2$, $p=p_k$ and
    $\alpha=\alpha(p,\ell_n)$. The bound $2n\bigl(2+(k-1)4^{p-1}\alpha^{p}\bigr)$ on the number
    of clauses of a leaf (for $u=2n$ literals) satisfies
    \[ \frac{2n\bigl(2+(k-1)4^{p-1}\alpha^{p}\bigr)}{\ell_n}\le k\,8^{p}\,g_k(n). \]
    This is the term $O_k(n\alpha^p/\ell)$ of `eq:densebalance`. -/)]
theorem leafBound_denseAlpha_div_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (leafBound k (denseAlpha (pk k) (ell n)) (2 * n) : ℝ) / (ell n : ℝ) ≤
      ((k * 8 ^ pk k : ℕ) : ℝ) * g k n := by
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ (k - 2) = q + 1 :=
    ⟨2 ^ (k - 2) - 1, by have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow; omega⟩
  have hpk : pk k = q + 1 := hq
  have hℓ0 : (0 : ℝ) < (ell n : ℝ) := by exact_mod_cast ell_pos n
  have ha2 := two_le_denseAlpha (pk k) (ell n)
  have h2 := mul_denseAlpha_pow_div_le k n
  generalize denseAlpha (pk k) (ell n) = a at ha2 h2 ⊢
  /-- Step 1: $2+(k-1)4^{p-1}\alpha^p\le k\,4^{p-1}\alpha^p$. -/
  have h1 := leafBound_le hk ha2 (2 * n)
  rw [hq, Nat.add_sub_cancel] at h1
  have h1' : (leafBound k a (2 * n) : ℝ) ≤
      2 * (n : ℝ) * ((k : ℝ) * (4 ^ q * (a : ℝ) ^ (q + 1))) := by
    exact_mod_cast h1
  /-- Step 2: the second term of the balance, $n\alpha^p/\ell_n\le2^{p+1}g_k(n)$. -/
  rw [hpk] at h2
  have h3 : (2 : ℝ) * 4 ^ q * 2 ^ (q + 2) = 8 ^ (q + 1) := by
    exact_mod_cast two_mul_four_pow_mul_two_pow q
  have hc : (0 : ℝ) ≤ 2 * (k : ℝ) * 4 ^ q := by positivity
  calc (leafBound k a (2 * n) : ℝ) / (ell n : ℝ)
      ≤ 2 * (n : ℝ) * ((k : ℝ) * (4 ^ q * (a : ℝ) ^ (q + 1))) / (ell n : ℝ) :=
        div_le_div_of_nonneg_right h1' hℓ0.le
    _ = 2 * (k : ℝ) * 4 ^ q * ((n : ℝ) * (a : ℝ) ^ (q + 1) / (ell n : ℝ)) := by ring
    _ ≤ 2 * (k : ℝ) * 4 ^ q * (2 ^ (q + 1 + 1) * g k n) := mul_le_mul_of_nonneg_left h2 hc
    _ = (k : ℝ) * ((2 : ℝ) * 4 ^ q * 2 ^ (q + 2)) * g k n := by ring
    _ = ((k * 8 ^ pk k : ℕ) : ℝ) * g k n := by
        rw [h3, hpk]
        push_cast
        ring

end TC0SubExp.Sparsification
