import TC0SubExp.Uniform.Defs
import TC0SubExp.ArithImpl.MainStrong

/-!
# The inequalities between the pad `2 ^ e` and the two bounds (stage U7, part PB)

The search machine of the top level tries the pads `2 ^ 0, 2 ^ 1, …`
and the completeness proof needs a pad `2 ^ e` below the size bound and below the width bound
once a threshold `T` is known. This file proves the inequalities between real numbers that this
takes; none of them is about machines.

* `g_mono_width`: `k ↦ g k n` is nondecreasing (for all `k`, no hypothesis `2 ≤ k`);
* `exists_pow_two_between`, `exists_pow_two_le_two_mul`: rounding up to a power of two;
* `pad_le_sizeBound`, `pad_le_widthBound`: a threshold `T ≤ 2 ^ (c X) (|F| + 2) ^ c`, with
  `X = m / log₂ log₂ (m + 4)` or `X = g k n`, gives `e` with `T ≤ 2 ^ e` and
  `2 ^ e ≤ 2 ^ ((c+1) X) (|F| + 2) ^ (c+1)`;
* `widthBound_hull`: the bound at `k₀ = max (width F) 2` is below the bound at any `k ≥ width F`
  with the constants `sup_{j ≤ k + 2} C' (max j 2)`.

No junk value is used: `g` and `sparseExponent` are nonnegative (library lemmas), and `k` of
`g k n` below `2` is handled through `g_of_le_two` (`pk` uses a truncated subtraction).
-/

namespace TC0SubExp

/-- **Monotonicity of `g` in the width bound.** For every `n`, `k ↦ g k n` is nondecreasing
(no hypothesis `2 ≤ k`: for `k < 2` the truncated `pk` makes `g k n = g 2 n`). -/
@[blueprint "uni:g-mono-width"
  (statement := /-- For $k\le k'$ and every $n$: $g_k(n)\le g_{k'}(n)$. -/)]
theorem g_mono_width {k k' : ℕ} (hkk' : k ≤ k') (n : ℕ) : g k n ≤ g k' n := by
  have hx : 1 < Real.logb 2 ((ell n : ℝ) + 1) := one_lt_logb_ell_add_one n
  have hl : (2 : ℝ) ≤ (ell n : ℝ) := by exact_mod_cast two_le_ell n
  have key : ∀ p : ℕ, Real.logb 2 ((ell n : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1)) /
      (ell n : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1)) =
      Real.logb 2 ((ell n : ℝ) + 1) *
        (Real.logb 2 ((ell n : ℝ) + 1) * (ell n : ℝ)) ^ (-((1 : ℝ) / ((p : ℝ) + 1))) := by
    intro p
    have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hx0 : 0 < Real.logb 2 ((ell n : ℝ) + 1) := by linarith
    have hl0 : (0 : ℝ) < (ell n : ℝ) := by linarith
    rw [Real.mul_rpow hx0.le hl0.le, Real.rpow_neg hx0.le, Real.rpow_neg hl0.le]
    have h1 : (p : ℝ) / ((p : ℝ) + 1) = 1 - 1 / ((p : ℝ) + 1) := by field_simp; ring
    rw [h1, Real.rpow_sub hx0, Real.rpow_one]
    field_simp
  have hpk : pk k ≤ pk k' := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold g
  rw [mul_div_assoc, mul_div_assoc, key, key]
  have h1 : 1 ≤ Real.logb 2 ((ell n : ℝ) + 1) * (ell n : ℝ) := by nlinarith
  have hexp : -((1 : ℝ) / ((pk k : ℝ) + 1)) ≤ -((1 : ℝ) / ((pk k' : ℝ) + 1)) := by
    have : ((pk k : ℕ) : ℝ) ≤ ((pk k' : ℕ) : ℝ) := by exact_mod_cast hpk
    have hp0 : (0 : ℝ) < (pk k : ℝ) + 1 := by positivity
    exact neg_le_neg (one_div_le_one_div_of_le hp0 (by linarith))
  have hx0 : 0 ≤ Real.logb 2 ((ell n : ℝ) + 1) := by linarith
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hexp) hx0)
    (Nat.cast_nonneg n)

namespace Uniform

/-- Rounding a threshold up to a power of two costs a factor `2` (and `+ 1`). -/
@[blueprint "uni:pow-two-between"
  (statement := /-- For every natural number $T$ there is $e$ with $T\le2^e\le2T+1$. -/)]
theorem exists_pow_two_between (T : ℕ) : ∃ e : ℕ, T ≤ 2 ^ e ∧ 2 ^ e ≤ 2 * T + 1 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨Nat.clog 2 T, Nat.le_pow_clog (by norm_num) T, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.clog 2 T) with h0 | hpos
    · rw [h0]; omega
    · have hlt : 2 ^ (Nat.clog 2 T - 1) < T := by
        have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := T)
        exact this (by
          by_contra hle
          push Not at hle
          interval_cases T
          simp at hpos)
      calc 2 ^ Nat.clog 2 T = 2 * 2 ^ (Nat.clog 2 T - 1) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * T + 1 := by omega

/-- Rounding up to a power of two without the `+ 1`: `T ≤ 2 ^ e ≤ max 1 (2 T)`. -/
@[blueprint "uni:pow-two-le-two-mul"
  (statement := /-- For every natural number $T$ there is $e$ with $T\le2^e\le\max(1,2T)$. -/)]
theorem exists_pow_two_le_two_mul (T : ℕ) : ∃ e : ℕ, T ≤ 2 ^ e ∧ 2 ^ e ≤ max 1 (2 * T) := by
  obtain ⟨e, h1, h2⟩ := exists_pow_two_between T
  refine ⟨e, h1, ?_⟩
  rcases e with _ | e
  · simp
  · rw [pow_succ] at h1 h2 ⊢
    exact le_max_of_le_right (by omega)

/-- The common core of `pad_le_sizeBound` and `pad_le_widthBound`: for `X ≥ 0` and `A ≥ 2`,
a threshold `T ≤ 2 ^ (c X) A ^ c` is rounded to a power of two below `2 ^ ((c+1) X) A ^ (c+1)`. -/
@[blueprint "uni:pad-le-core"
  (statement := /-- For $X\ge0$, $A\ge2$ and a natural number $T\le2^{cX}A^c$ there is $e$ with
    $T\le2^e$ and $2^e\le2^{(c+1)X}A^{c+1}$. -/)]
theorem pad_le_core {X A : ℝ} (hX : 0 ≤ X) (hA : 2 ≤ A) (c T : ℕ)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * X) * A ^ c) :
    ∃ e : ℕ, T ≤ 2 ^ e ∧ ((2 ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((c + 1 : ℕ) : ℝ) * X) * A ^ (c + 1) := by
  obtain ⟨e, h1, h2⟩ := exists_pow_two_le_two_mul T
  refine ⟨e, h1, ?_⟩
  set B : ℝ := (2 : ℝ) ^ ((c : ℝ) * X) * A ^ c with hB
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * X) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h2' : (1 : ℝ) ≤ A ^ c := one_le_pow₀ (by linarith)
    rw [hB]; nlinarith
  have hexp : (2 : ℝ) ^ (((c + 1 : ℕ) : ℝ) * X) * A ^ (c + 1) = (2 : ℝ) ^ X * A * B := by
    have : ((c + 1 : ℕ) : ℝ) * X = (c : ℝ) * X + X := by push_cast; ring
    rw [this, Real.rpow_add (by norm_num), pow_succ, hB]; ring
  rw [hexp]
  have hX1 : 1 ≤ (2 : ℝ) ^ X := Real.one_le_rpow (by norm_num) hX
  have h3 : ((2 ^ e : ℕ) : ℝ) ≤ 2 * B := by
    have h4 : ((2 ^ e : ℕ) : ℝ) ≤ ((max 1 (2 * T) : ℕ) : ℝ) := by exact_mod_cast h2
    refine h4.trans ?_
    push_cast
    exact max_le (by linarith) (by linarith)
  calc ((2 ^ e : ℕ) : ℝ) ≤ 2 * B := h3
    _ ≤ (2 : ℝ) ^ X * A * B := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith

/-- Rounding into the size bound: a threshold `T ≤ 2 ^ (c E) (|F| + 2) ^ c` gives a pad
`2 ^ e ≤ sizeBound (c + 1) F`. -/
@[blueprint "uni:pad-le-size-bound"
  (statement := /-- If $T\le2^{c\,m/\log_2\log_2(m+4)}(|F|+2)^c$ then there is $e$ with
    $T\le2^e$ and $2^e\le$ the size bound with the constant $c+1$. -/)]
theorem pad_le_sizeBound {n : ℕ} (F : CNF n) (c T : ℕ)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.numLits) *
      ((F.encLength : ℝ) + 2) ^ c) :
    ∃ e : ℕ, T ≤ 2 ^ e ∧ ((2 ^ e : ℕ) : ℝ) ≤ sizeBound (c + 1) F := by
  have hA : (2 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  exact pad_le_core (sparseExponent_nonneg _) hA c T hT

/-- The same for the width bound at `k₀`. -/
@[blueprint "uni:pad-le-width-bound"
  (statement := /-- If $T\le2^{c\,g_{k_0}(n)}(|F|+2)^c$ then there is $e$ with $T\le2^e$ and
    $2^e\le$ the width bound at $k_0$ with the constant $c+1$. -/)]
theorem pad_le_widthBound {n : ℕ} (F : CNF n) (k₀ c T : ℕ)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * g k₀ n) * ((F.encLength : ℝ) + 2) ^ c) :
    ∃ e : ℕ, T ≤ 2 ^ e ∧ ((2 ^ e : ℕ) : ℝ) ≤ widthBound (fun _ => c + 1) k₀ F := by
  have hA : (2 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  exact pad_le_core (g_nonneg _ _) hA c T hT

/-- The width bound with a monotone hull of the constants: for `k ≥ width F`, the bound at
`k₀ = max (width F) 2` with the constant `C' k₀` is below the bound at `k` with
`C k = sup_{j ≤ k + 2} C' (max j 2)`. -/
@[blueprint "uni:width-bound-hull"
  (statement := /-- For $k\ge\mathrm{width}(F)$ and $k_0=\max(\mathrm{width}(F),2)$, the width
    bound at $k_0$ with the constants $C'$ is at most the width bound at $k$ with the constants
    $C(k)=\max_{j\le k+2}C'(\max(j,2))$. -/)]
theorem widthBound_hull {n : ℕ} (F : CNF n) (C' : ℕ → ℕ) (k : ℕ) (hk : F.width ≤ k) :
    widthBound C' (max F.width 2) F ≤
      widthBound (fun k => (Finset.range (k + 3)).sup fun j => C' (max j 2)) k F := by
  set k₀ := max F.width 2 with hk₀
  have hk₀k : k₀ ≤ k + 2 := by omega
  have hC : C' k₀ ≤ (Finset.range (k + 3)).sup fun j => C' (max j 2) := by
    have := Finset.le_sup (f := fun j => C' (max j 2)) (Finset.mem_range.2 (by omega : k₀ < k + 3))
    simpa [hk₀] using this
  have hg : g k₀ n ≤ g k n := by
    rcases le_or_gt 2 k with h2 | h2
    · exact g_mono_width (by omega) n
    · have : k₀ = 2 := by omega
      rw [this, ← g_of_le_two (by omega : k ≤ 2)]
  have hA : (1 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  unfold widthBound
  have hCr : (C' k₀ : ℝ) ≤ (((Finset.range (k + 3)).sup fun j => C' (max j 2) : ℕ) : ℝ) := by
    exact_mod_cast hC
  refine mul_le_mul ?_ (pow_le_pow_right₀ hA (by exact_mod_cast hC)) (by positivity)
    (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc (C' k₀ : ℝ) * g k₀ n ≤ (C' k₀ : ℝ) * g k n :=
        mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hCr (g_nonneg _ _)

end Uniform

end TC0SubExp
