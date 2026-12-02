import TC0SubExp.Kernel.Global.Counting

/-!
# K7, part 5: counting with `2 ^ (ε M)` terms

`counting_subexponential`: for every `ε > 0` and every degree bound there are parameters for
which the counting identity has at most `C 2 ^ (ε M)` terms and blocks of at most `ε M + C`
bits.

The derivation, with `c = 4 Δ`, `L = 2 ^ ℓ`, `K = L ^ d`, `B = C(L + 1, 2)`,
`β = (2 / √d) log₂ (e √d)`:

1. `ℓ ≥ 1` with `2 / 2 ^ ℓ ≤ ε` (`Kernel.subexp_exists_ell`) and `d ≥ 1` with
   `2 (d² + 3 d) (3 / 4) ^ d + β ≤ ε` (`Kernel.subexp_exists_dim`, the only limits);
2. `#orbits ≤ B ^ d (⌊M / K²⌋ + c) ≤ (3 / 4) ^ d M + c B ^ d`, because `B ≤ (3 / 4) L²` for
   `L ≥ 2` (`Kernel.subexp_cast_numOrbits_le`), and `N ≤ M + c K²`;
3. `#terms ≤ 2 ^ (2 #orbits (d² + 3 d)) (e √d) ^ (2 N / √d) = 2 ^ (2 #orbits (d² + 3 d) + β N)`
   and `2 #orbits (d² + 3 d) + β N ≤ ε M + C₀` with
   `C₀ = 2 (d² + 3 d) c B ^ d + β c K²` (`Kernel.subexp_card_terms_le`);
4. `L · bits ≤ 2 (M + c K²)` and `2 / L ≤ ε` give `bits ≤ ε M + ε c K²`
   (`Kernel.subexp_block_bits_le`);
5. `C = 2 ^ C₀ + ε c K²` (`counting_subexponential_of_params`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

/-! ## The arithmetic of the parameters -/

namespace Kernel

/-! ### The two limits and the choice of `d` and `ℓ` -/

@[blueprint "aux:global-subexp-tendsto-poly-pow"
  (statement := /-- $2(d^2+3d)(3/4)^d\to0$ as $d\to\infty$. -/)]
lemma subexp_tendsto_poly_mul_pow :
    Filter.Tendsto (fun d : ℕ => 2 * ((d : ℝ) ^ 2 + 3 * d) * (3 / 4 : ℝ) ^ d)
      Filter.atTop (nhds 0) := by
  have hr : |(3 / 4 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  /-- Step 1: $d^2r^d\to0$ and $d\,r^d\to0$ for $|r|<1$. -/
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
  /-- Step 2: $2(d^2+3d)r^d=2\,d^2r^d+6\,d\,r^d$. -/
  have h := (h2.const_mul 2).add (h1.const_mul 6)
  simp only [mul_zero, add_zero, pow_one] at h
  refine h.congr fun d => ?_
  ring

@[blueprint "aux:global-subexp-tendsto-log-div"
  (statement := /-- $\log y/y\to0$ as $y\to\infty$. -/)]
lemma subexp_tendsto_log_div_self :
    Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

@[blueprint "aux:global-subexp-logb-split"
  (statement := /-- For $y>0$:
    $\frac2y\log_2(e\,y)=\frac{2}{\ln2}\cdot\frac1y+\frac{2}{\ln2}\cdot\frac{\ln y}{y}$. -/)]
lemma subexp_two_div_mul_logb_eq (y : ℝ) (hy : 0 < y) :
    2 / y * Real.logb 2 (Real.exp 1 * y)
      = 2 / Real.log 2 * (1 / y) + 2 / Real.log 2 * (Real.log y / y) := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.logb, Real.log_mul (Real.exp_pos 1).ne' hy.ne', Real.log_exp]
  field_simp

@[blueprint "aux:global-subexp-tendsto-entropy"
  (statement := /-- $\frac{2}{\sqrt d}\log_2(e\sqrt d)\to0$ as $d\to\infty$. -/)]
lemma subexp_tendsto_two_div_sqrt_mul_logb :
    Filter.Tendsto
      (fun d : ℕ => 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d))
      Filter.atTop (nhds 0) := by
  /-- Step 1: $\frac{2}{\ln2}\cdot\frac1y+\frac{2}{\ln2}\cdot\frac{\ln y}{y}\to0$ as
  $y\to\infty$. -/
  have h1 : Filter.Tendsto (fun y : ℝ => 1 / y) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hy : Filter.Tendsto
      (fun y : ℝ => 2 / Real.log 2 * (1 / y) + 2 / Real.log 2 * (Real.log y / y))
      Filter.atTop (nhds 0) := by
    have h := (h1.const_mul (2 / Real.log 2)).add
      (subexp_tendsto_log_div_self.const_mul (2 / Real.log 2))
    simpa only [mul_zero, add_zero] using h
  /-- Step 2: this function is $\frac2y\log_2(e\,y)$ for $y>0$. -/
  have hy' : Filter.Tendsto (fun y : ℝ => 2 / y * Real.logb 2 (Real.exp 1 * y))
      Filter.atTop (nhds 0) := by
    refine hy.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with y hy0
    exact (subexp_two_div_mul_logb_eq y hy0).symm
  /-- Step 3: substitute $y=\sqrt d\to\infty$. -/
  have hs : Filter.Tendsto (fun d : ℕ => Real.sqrt d) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact hy'.comp hs

@[blueprint "aux:global-subexp-exists-dim"
  (statement := /-- \textbf{Choice of $d$.} For every $\varepsilon>0$ there is $d\ge1$ with
    $$2(d^2+3d)(3/4)^d+\frac{2}{\sqrt d}\log_2(e\sqrt d)\le\varepsilon .$$
    (Both terms tend to $0$. For $\varepsilon=1,\ 0.5,\ 0.1$ the least such $d$ is
    $88,\ 584,\ 31917$.) -/)]
lemma subexp_exists_dim (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧
      2 * ((d : ℝ) ^ 2 + 3 * d) * (3 / 4 : ℝ) ^ d
        + 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d) ≤ ε := by
  have h := subexp_tendsto_poly_mul_pow.add subexp_tendsto_two_div_sqrt_mul_logb
  rw [add_zero] at h
  have h1 := h.eventually_le_const hε
  obtain ⟨d, hd1, hd2⟩ := (h1.and (Filter.eventually_gt_atTop 0)).exists
  exact ⟨d, hd2, hd1⟩

@[blueprint "aux:global-subexp-exists-ell"
  (statement := /-- \textbf{Choice of $\ell$.} For every $\varepsilon>0$ there is $\ell\ge1$
    with $2/2^\ell\le\varepsilon$. -/)]
lemma subexp_exists_ell (ε : ℝ) (hε : 0 < ε) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ 2 / (2 : ℝ) ^ ℓ ≤ ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / ε) (one_lt_two (α := ℝ))
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have h1 : 2 < 2 ^ n * ε := (div_lt_iff₀ hε).1 hn
  rw [div_le_iff₀ (by positivity), pow_succ]
  nlinarith [pow_pos (two_pos (α := ℝ)) n]

/-! ### The number of orbits -/

@[blueprint "aux:global-subexp-choose-two"
  (statement := /-- $\binom{L+1}2\le\tfrac34L^2$ for $L\ge2$ (that is,
    $\eta=(1+1/L)/2\le3/4$). -/)]
lemma subexp_cast_choose_two_le (L : ℕ) (hL : 2 ≤ L) :
    (((L + 1).choose 2 : ℕ) : ℝ) ≤ 3 / 4 * (L : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  rw [Nat.cast_choose_two]
  push_cast
  nlinarith

@[blueprint "aux:global-subexp-choose-two-pow"
  (statement := /-- $\binom{L+1}2^d\le(3/4)^d\,(L^d)^2$ for $L\ge2$. -/)]
lemma subexp_cast_choose_two_pow_le (L d : ℕ) (hL : 2 ≤ L) :
    (((L + 1).choose 2 : ℕ) : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ d * ((L : ℝ) ^ d) ^ 2 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg ((L + 1).choose 2)) (subexp_cast_choose_two_le L hL) d
  calc (((L + 1).choose 2 : ℕ) : ℝ) ^ d ≤ (3 / 4 * (L : ℝ) ^ 2) ^ d := h
    _ = (3 / 4 : ℝ) ^ d * ((L : ℝ) ^ d) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 d]

@[blueprint "aux:global-subexp-orbit-arith"
  (statement := /-- Real numbers: if $K>0$, $M\ge0$, $B\le rK^2$ and $O\le B(M/K^2+c)$, then
    $O\le rM+cB$. -/)]
lemma subexp_orbit_arith (B r K M c O : ℝ) (hK : 0 < K) (hM : 0 ≤ M) (hB : B ≤ r * K ^ 2)
    (hO : O ≤ B * (M / K ^ 2 + c)) : O ≤ r * M + c * B := by
  have h1 : B * (M / K ^ 2) ≤ r * M := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

@[blueprint "aux:global-subexp-num-orbits"
  (statement := /-- \textbf{Number of orbits, linear form.} Let $L\ge2$ and $K=L^d$. If
    $O\le\binom{L+1}2^d\big(\lfloor M/K^2\rfloor+c\big)$ (the bound on the number of orbits of
    an atlas bounded with the constant $c$), then
    $$O\le(3/4)^d\,M+c\,\binom{L+1}2^d .$$ -/)]
lemma subexp_cast_numOrbits_le (L d M c O : ℕ) (hL : 2 ≤ L)
    (hO : O ≤ ((L + 1).choose 2) ^ d * (M / (L ^ d) ^ 2 + c)) :
    (O : ℝ) ≤ (3 / 4 : ℝ) ^ d * M + c * (((L + 1).choose 2 : ℕ) : ℝ) ^ d := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hK : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL0 d
  /-- Step 1: the integer quotient is at most the real quotient. -/
  have h1 : (O : ℝ)
      ≤ (((L + 1).choose 2 : ℕ) : ℝ) ^ d * (((M / (L ^ d) ^ 2 : ℕ) : ℝ) + c) := by
    exact_mod_cast hO
  have h2 : ((M / (L ^ d) ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((L : ℝ) ^ d) ^ 2 := by
    have h := Nat.cast_div_le (α := ℝ) (m := M) (n := (L ^ d) ^ 2)
    push_cast at h
    exact h
  have h3 : (O : ℝ)
      ≤ (((L + 1).choose 2 : ℕ) : ℝ) ^ d * ((M : ℝ) / ((L : ℝ) ^ d) ^ 2 + c) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  /-- Step 2: $\binom{L+1}2^d/K^2\le(3/4)^d$. -/
  exact subexp_orbit_arith _ _ _ _ _ _ hK (Nat.cast_nonneg M)
    (subexp_cast_choose_two_pow_le L d hL) h3

/-! ### The exponent of the number of terms -/

@[blueprint "aux:global-subexp-entropy-nonneg"
  (statement := /-- $\frac{2}{\sqrt d}\log_2(e\sqrt d)\ge0$ for $d\ge1$. -/)]
lemma subexp_two_div_sqrt_mul_logb_nonneg (d : ℕ) (hd : 0 < d) :
    0 ≤ 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d) := by
  have h1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h3 : (1 : ℝ) ≤ Real.exp 1 * Real.sqrt d := one_le_mul_of_one_le_of_one_le h2 h1
  exact mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two h3)

@[blueprint "aux:global-subexp-exponent-arith"
  (statement := /-- Real numbers: if $a,\beta,M\ge0$, $2ar+\beta\le\varepsilon$,
    $O\le rM+c_B$ and $N\le M+c_K$, then
    $$2\,O\,a+\beta N\le\varepsilon M+(2a\,c_B+\beta\,c_K).$$ -/)]
lemma subexp_exponent_arith (ε a r β M O Nc cB cK : ℝ) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hM : 0 ≤ M)
    (hε : 2 * a * r + β ≤ ε) (hO : O ≤ r * M + cB) (hN : Nc ≤ M + cK) :
    2 * O * a + β * Nc ≤ ε * M + (2 * a * cB + β * cK) := by
  have h1 := mul_le_mul_of_nonneg_left hO ha
  have h2 := mul_le_mul_of_nonneg_left hN hβ
  have h3 := mul_le_mul_of_nonneg_right hε hM
  nlinarith

@[blueprint "aux:global-subexp-two-pow-mul-rpow"
  (statement := /-- For $b>0$: if $S\le b^y$ and $n+y\log_2b\le z$, then $2^nS\le2^z$
    (because $b^y=2^{y\log_2b}$). -/)]
lemma subexp_two_pow_mul_le_two_rpow (n : ℕ) (b y z S : ℝ) (hb : 0 < b) (hS : S ≤ b ^ y)
    (hz : (n : ℝ) + Real.logb 2 b * y ≤ z) : (2 : ℝ) ^ n * S ≤ (2 : ℝ) ^ z := by
  calc (2 : ℝ) ^ n * S ≤ (2 : ℝ) ^ n * b ^ y := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) + Real.logb 2 b * y) := by
        rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_mul two_pos.le,
          Real.rpow_logb two_pos (by norm_num) hb]
    _ ≤ (2 : ℝ) ^ z := Real.rpow_le_rpow_of_exponent_le one_le_two hz

@[blueprint "aux:global-subexp-terms-arith"
  (statement := /-- \textbf{Number of terms, exponential form} (arithmetic only). Let
    $d\ge1$, $L\ge2$, $K=L^d$, $B=\binom{L+1}2$, $\beta=\frac{2}{\sqrt d}\log_2(e\sqrt d)$ and
    $2(d^2+3d)(3/4)^d+\beta\le\varepsilon$. If $O\le B^d(\lfloor M/K^2\rfloor+c)$,
    $N\le M+cK^2$ and
    $$T\le2^{\,2O(d^2+3d)}\cdot\sum_{j\le\lfloor2N/\sqrt d\rfloor}\binom Nj2^j,$$
    then $T\le2^{C_0}\,2^{\varepsilon M}$ with $C_0=2(d^2+3d)\,c\,B^d+\beta\,c\,K^2$.
    (By the entropy bound the sum is at most $(e\sqrt d)^{2N/\sqrt d}=2^{\beta N}$, and
    $2O(d^2+3d)+\beta N\le\varepsilon M+C_0$. Checked numerically on 20000 random
    parameters.) -/)]
theorem subexp_card_terms_le (ε : ℝ) (d L M c O Nc T : ℕ) (hd : 0 < d) (hL : 2 ≤ L)
    (hεd : 2 * ((d : ℝ) ^ 2 + 3 * d) * (3 / 4 : ℝ) ^ d
        + 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d) ≤ ε)
    (hO : O ≤ ((L + 1).choose 2) ^ d * (M / (L ^ d) ^ 2 + c))
    (hN : Nc ≤ M + c * (L ^ d) ^ 2)
    (hT : T ≤ 2 ^ (2 * O * (d ^ 2 + 3 * d))
          * ∑ j ∈ Finset.range (⌊2 * (Nc : ℝ) / Real.sqrt d⌋₊ + 1), Nc.choose j * 2 ^ j) :
    (T : ℝ)
      ≤ (2 : ℝ) ^ (2 * ((d : ℝ) ^ 2 + 3 * d) * ((c : ℝ) * (((L + 1).choose 2 : ℕ) : ℝ) ^ d)
            + 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d)
              * ((c : ℝ) * ((L : ℝ) ^ d) ^ 2))
        * (2 : ℝ) ^ (ε * (M : ℝ)) := by
  have hsq : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hb : 0 < Real.exp 1 * Real.sqrt d := mul_pos (Real.exp_pos 1) hsq
  have hβ := subexp_two_div_sqrt_mul_logb_nonneg d hd
  /-- Step 1: $O\le(3/4)^dM+cB^d$ and $N\le M+cK^2$. -/
  have hO' := subexp_cast_numOrbits_le L d M c O hL hO
  have hN' : (Nc : ℝ) ≤ M + (c : ℝ) * ((L : ℝ) ^ d) ^ 2 := by exact_mod_cast hN
  /-- Step 2: the exponent, $2O(d^2+3d)+\beta N\le\varepsilon M+C_0$. -/
  have hexp := subexp_exponent_arith ε ((d : ℝ) ^ 2 + 3 * d) ((3 / 4 : ℝ) ^ d)
    (2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d)) M O Nc
    ((c : ℝ) * (((L + 1).choose 2 : ℕ) : ℝ) ^ d) ((c : ℝ) * ((L : ℝ) ^ d) ^ 2)
    (by positivity) hβ (Nat.cast_nonneg M) hεd hO' hN'
  have hz : ((2 * O * (d ^ 2 + 3 * d) : ℕ) : ℝ)
        + Real.logb 2 (Real.exp 1 * Real.sqrt d) * (2 * (Nc : ℝ) / Real.sqrt d)
      ≤ (2 * ((d : ℝ) ^ 2 + 3 * d) * ((c : ℝ) * (((L + 1).choose 2 : ℕ) : ℝ) ^ d)
            + 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d)
              * ((c : ℝ) * ((L : ℝ) ^ d) ^ 2)) + ε * M := by
    have hring : Real.logb 2 (Real.exp 1 * Real.sqrt d) * (2 * (Nc : ℝ) / Real.sqrt d)
        = 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d) * Nc := by ring
    rw [hring, add_comm _ (ε * (M : ℝ))]
    push_cast
    exact hexp
  /-- Step 3: the entropy bound $\sum_{j\le J}\binom Nj2^j\le(e\sqrt d)^{2N/\sqrt d}$ and
  $2^n\,b^y=2^{n+y\log_2b}$. -/
  have hS := sum_choose_mul_two_pow_le Nc d hd
  have hT' : (T : ℝ) ≤ (2 : ℝ) ^ (2 * O * (d ^ 2 + 3 * d))
      * ((∑ j ∈ Finset.range (⌊2 * (Nc : ℝ) / Real.sqrt d⌋₊ + 1),
          Nc.choose j * 2 ^ j : ℕ) : ℝ) := by
    exact_mod_cast hT
  have h := subexp_two_pow_mul_le_two_rpow _ _ _ _ _ hb hS hz
  rw [Real.rpow_add two_pos] at h
  exact hT'.trans h

@[blueprint "aux:global-subexp-block-arith"
  (statement := /-- \textbf{Size of the blocks, linear form} (arithmetic only). If $L\ge1$,
    $2/L\le\varepsilon$ and $L\,b\le2(M+c')$, then $b\le\varepsilon M+\varepsilon c'$. -/)]
lemma subexp_block_bits_le (ε : ℝ) (L M c' b : ℕ) (hL : 0 < L) (hεL : 2 / (L : ℝ) ≤ ε)
    (h : L * b ≤ 2 * (M + c')) : (b : ℝ) ≤ ε * M + ε * c' := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h' : (L : ℝ) * b ≤ 2 * (M + c') := by exact_mod_cast h
  have h1 : (b : ℝ) ≤ 2 / L * (M + c') := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL']
    linarith
  have h2 : 2 / (L : ℝ) * (M + c') ≤ ε * (M + c') :=
    mul_le_mul_of_nonneg_right hεL (by positivity)
  linarith

end Kernel

/-! ## The counting identity with `2 ^ (ε M)` terms -/

open Kernel Atlas in
@[blueprint "aux:global-subexp-params"
  (statement := /-- \textbf{Counting with $2^{\varepsilon M}$ terms, for given parameters.}
    Let $\varepsilon>0$, $d\ge1$, $\ell\ge1$ with $2/2^\ell\le\varepsilon$ and
    $$2(d^2+3d)(3/4)^d+\frac{2}{\sqrt d}\log_2(e\sqrt d)\le\varepsilon .$$
    Then for every degree bound $\Delta$ there is a constant $C$ (explicitly, with
    $c=4\Delta$, $L=2^\ell$, $K=L^d$, $\beta=\frac{2}{\sqrt d}\log_2(e\sqrt d)$:
    $C=2^{C_0}+\varepsilon cK^2$, $C_0=2(d^2+3d)\,c\binom{L+1}2^d+\beta cK^2$) such that for
    every network of maximum degree at most $\Delta$ with $M$ wires there are an atlas with
    words in $[L]^d$ and a choice of directions for which the counting identity holds with at
    most $C\,2^{\varepsilon M}$ terms, every block having at most $\varepsilon M+C$ endpoint
    bits. -/)]
theorem counting_subexponential_of_params (ε : ℝ) (hε : 0 < ε) (Δ d ℓ : ℕ) (hd : 0 < d)
    (hℓ : 0 < ℓ) (hεℓ : 2 / (2 : ℝ) ^ ℓ ≤ ε)
    (hεd : 2 * ((d : ℝ) ^ 2 + 3 * d) * (3 / 4 : ℝ) ^ d
        + 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d) ≤ ε) :
    ∃ C : ℝ,
      ∀ (U V E : Type) [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V]
        [DecidableEq E] (N : Network U V E), N.MaxDegLE Δ →
        ∀ π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D), IsAdaptedFamily π →
        ∃ (A : Atlas.Atlas N.toBigraph d (2 ^ ℓ)) (dir : A.Index → Fin d),
          N.numSolutions
            = A.globalSign * ∑ lam ∈ A.globalIndex A.sharpCut, ∑ ρ ∈ A.records (dir lam) lam,
                A.recordSign π (dir lam) ρ
                  * ∏ g : Fin (2 ^ ℓ), N.blockSum A π (dir lam) g lam ρ ∧
          ((∑ lam ∈ A.globalIndex A.sharpCut, (A.records (dir lam) lam).card : ℕ) : ℝ)
            ≤ C * (2 : ℝ) ^ (ε * (Fintype.card E : ℝ)) ∧
          ∀ (s : Fin d) (g : Fin (2 ^ ℓ)),
            (((A.blockBitsU s g).card + (A.blockBitsV s g).card : ℕ) : ℝ)
              ≤ ε * (Fintype.card E : ℝ) + C := by
  have hL : 2 ≤ 2 ^ ℓ := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
  refine ⟨(2 : ℝ) ^ (2 * ((d : ℝ) ^ 2 + 3 * d)
          * (((4 * Δ : ℕ) : ℝ) * (((2 ^ ℓ + 1).choose 2 : ℕ) : ℝ) ^ d)
        + 2 / Real.sqrt d * Real.logb 2 (Real.exp 1 * Real.sqrt d)
          * (((4 * Δ : ℕ) : ℝ) * (((2 ^ ℓ : ℕ) : ℝ) ^ d) ^ 2))
      + ε * ((4 * Δ * ((2 ^ ℓ) ^ d) ^ 2 : ℕ) : ℝ), ?_⟩
  intro U V E _ _ _ _ _ _ N hΔ π hπ
  /-- Step 1: the atlas, the directions, the identity and the explicit bounds of the
  fixed-parameter form. -/
  obtain ⟨A, dir, hA, -, hid, hT⟩ := N.counting_fixed_parameter Δ d ℓ hd hΔ π hπ
  refine ⟨A, dir, hid, ?_, ?_⟩
  · /- Step 2: the number of terms. -/
    have h := Kernel.subexp_card_terms_le ε d (2 ^ ℓ) (Fintype.card E) (4 * Δ) A.numOrbits
      A.numCells _ hd hL hεd hA.numOrbits_le hA.numCells_le hT
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg two_pos.le _))
    exact le_add_of_nonneg_right (mul_nonneg hε.le (Nat.cast_nonneg _))
  · /- Step 3: the size of the blocks. -/
    intro s g
    have hb := A.blockBits_le hA s g
    have h := Kernel.subexp_block_bits_le ε (2 ^ ℓ) (Fintype.card E) (4 * Δ * ((2 ^ ℓ) ^ d) ^ 2) _
      (by positivity) (by push_cast; exact hεℓ) hb
    exact h.trans (add_le_add le_rfl (le_add_of_nonneg_left (Real.rpow_nonneg two_pos.le _)))

open Kernel Atlas in
@[blueprint "aux:global-subexponential"
  (statement := /-- \textbf{Counting with $2^{\varepsilon M}$ terms} (the fixed-parameter
    form of the counting claim). For every $\varepsilon>0$ and every degree bound $\Delta$
    there are parameters $d\ge1$, $\ell$ and a constant $C$ such that for every Boolean
    incidence network of maximum degree at most $\Delta$ with $M$ wires there are an atlas
    with words in $[2^\ell]^d$ and a choice of directions for which the counting identity
    $$Z=\varepsilon_A\sum_{\lambda\in\Lambda}\ \sum_{\rho\in\mathrm{Rec}(s(\lambda),\lambda)}
      \operatorname{sgn}(\rho)\prod_{g\in[L]}S_{s(\lambda),g}(\lambda,\rho)$$
    holds with at most $C\,2^{\varepsilon M}$ terms $(\lambda,\rho)$, every block-local sum
    $S_{s,g}$ being a sum over the assignments of at most $\varepsilon M+C$ endpoint bits.
    (Derivation: $\ell\ge1$ with $2/L\le\varepsilon$, then $d\ge1$ with
    $2(d^2+3d)(3/4)^d+\tfrac{2}{\sqrt d}\log_2(e\sqrt d)\le\varepsilon$, using
    $\sum_{j\le J}\binom Nj2^j\le(e\sqrt d)^{2N/\sqrt d}$ for $J=\lfloor 2N/\sqrt d\rfloor$.)
    The statement bounds the sizes of explicit index sets; no cost model and no bound on the
    size of the integers is part of it. (No instance with a saving can be computed; the
    arithmetic of the bound was checked numerically in T5.3 before the proof.) -/)]
theorem counting_subexponential (ε : ℝ) (hε : 0 < ε) (Δ : ℕ) :
    ∃ (d ℓ : ℕ) (C : ℝ), 0 < d ∧
      ∀ (U V E : Type) [Fintype U] [Fintype V] [Fintype E] [DecidableEq U] [DecidableEq V]
        [DecidableEq E] (N : Network U V E), N.MaxDegLE Δ →
        ∀ π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D), IsAdaptedFamily π →
        ∃ (A : Atlas.Atlas N.toBigraph d (2 ^ ℓ)) (dir : A.Index → Fin d),
          N.numSolutions
            = A.globalSign * ∑ lam ∈ A.globalIndex A.sharpCut, ∑ ρ ∈ A.records (dir lam) lam,
                A.recordSign π (dir lam) ρ
                  * ∏ g : Fin (2 ^ ℓ), N.blockSum A π (dir lam) g lam ρ ∧
          ((∑ lam ∈ A.globalIndex A.sharpCut, (A.records (dir lam) lam).card : ℕ) : ℝ)
            ≤ C * (2 : ℝ) ^ (ε * (Fintype.card E : ℝ)) ∧
          ∀ (s : Fin d) (g : Fin (2 ^ ℓ)),
            (((A.blockBitsU s g).card + (A.blockBitsV s g).card : ℕ) : ℝ)
              ≤ ε * (Fintype.card E : ℝ) + C := by
  /-- Step 1: $\ell\ge1$ with $2/2^\ell\le\varepsilon$, so that the blocks are small. -/
  obtain ⟨ℓ, hℓ, hεℓ⟩ := Kernel.subexp_exists_ell ε hε
  /-- Step 2: $d\ge1$ with
  $2(d^2+3d)(3/4)^d+\frac{2}{\sqrt d}\log_2(e\sqrt d)\le\varepsilon$, so that the index
  entropy and the entropy of the crossing rows are small. -/
  obtain ⟨d, hd, hεd⟩ := Kernel.subexp_exists_dim ε hε
  /-- Step 3: the counting identity for these parameters. -/
  obtain ⟨C, hC⟩ := counting_subexponential_of_params ε hε Δ d ℓ hd hℓ hεℓ hεd
  exact ⟨d, ℓ, C, hd, hC⟩

end TC0SubExp
