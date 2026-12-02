import TC0SubExp.Kernel.Defs

/-!
# Kernel K1: parity windows

The elementary facts about the parity windows of Theorem `thm:integerinput` (claim SC1 of the
digest):

* `window_subset_succ`, `window_top`: the windows are nested and `I_D = {0, …, D}`;
* `winPoly_eq_of_mem`: `p_j(k) = (-1)^k` for `k ∈ I_j` (binomial theorem);
* `winPoly_eq_sum_winCoeff`: `p_j(k) = ∑_{r ≤ j} c_{j,r} (-2)^r binom(k, r)` for every integer
  `k` (Chu-Vandermonde convolution);
* `mem_window_iff_leastWindow_le`: the least window containing a weight.

Since subtraction on `ℕ` is truncated, all statements except the "least window" ones hold for
every `j`, not only for `j ≤ D`.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp.Kernel

open Finset

/-! ## Sanity checks of the conventions -/

example : window 5 2 = {1, 2, 3} := by decide
example : window 4 4 = {0, 1, 2, 3, 4} := by decide
example : (List.range 4).map (fun j => (List.range 4).map fun k => winPoly 3 j k)
    = [[-1, -1, -1, -1], [-3, -1, 1, 3], [1, -1, 1, 7], [1, -1, 1, -1]] := by decide
example : (List.range 4).map (fun j => (List.range (j + 1)).map fun r => winCoeff 3 j r)
    = [[-1], [-3, -1], [1, 1, 1], [1, 1, 1, 1]] := by decide
example : winPoly 4 2 (-3) = -49 := by decide
example : (List.range 6).map (leastWindow 5) = [4, 2, 0, 1, 3, 5] := by decide

/-! ## Nested windows -/

@[blueprint "aux:mem-window"
  (statement := /-- $k\in I_j$ if and only if $a_j\le k\le a_j+j$. -/)]
lemma mem_window {D j k : ℕ} :
    k ∈ window D j ↔ winStart D j ≤ k ∧ k ≤ winStart D j + j := by
  simp [window]

@[blueprint "aux:window-mono-le"
  (statement := /-- The windows are nested: $I_i\subseteq I_j$ for $i\le j$. -/)]
theorem window_subset_of_le {D i j : ℕ} (h : i ≤ j) : window D i ⊆ window D j := by
  /-- Both ends are monotone: $a_j\le a_i$ and $a_i+i\le a_j+j$ (linear arithmetic with
  floors). -/
  unfold window winStart
  apply Finset.Icc_subset_Icc <;> omega

@[blueprint "lem:window-mono"
  (statement := /-- The windows are nested: $I_j\subseteq I_{j+1}$. -/)]
theorem window_subset_succ (D j : ℕ) : window D j ⊆ window D (j + 1) :=
  window_subset_of_le (Nat.le_succ j)

@[blueprint "lem:window-top"
  (statement := /-- The last window is everything: $I_D=\{0,\dots,D\}$. -/)]
theorem window_top (D : ℕ) : window D D = Finset.range (D + 1) := by
  /-- $a_D=0$. -/
  ext k
  simp only [mem_window, winStart, Finset.mem_range]
  omega

@[blueprint "aux:mem-window-top"
  (statement := /-- Every weight $k\le D$ lies in $I_D$. -/)]
lemma mem_window_top {D k : ℕ} (hk : k ≤ D) : k ∈ window D D := by
  rw [window_top, Finset.mem_range]
  omega

/-! ## The least window containing a weight -/

@[blueprint "aux:window-upper-half"
  (statement := /-- Let $j\le D$ and $2k\ge D$. Then $k\in I_j$ if and only if
    $j\ge 2k-D$. -/)]
theorem mem_window_iff_of_le {D j k : ℕ} (hj : j ≤ D) (hk : D ≤ 2 * k) :
    k ∈ window D j ↔ 2 * k ≤ D + j := by
  simp only [mem_window, winStart]
  omega

@[blueprint "aux:window-lower-half"
  (statement := /-- Let $j\le D$ and $2k<D$. Then $k\in I_j$ if and only if
    $j\ge D-2k-1$. -/)]
theorem mem_window_iff_of_lt {D j k : ℕ} (hj : j ≤ D) (hk : 2 * k < D) :
    k ∈ window D j ↔ D ≤ 2 * k + j + 1 := by
  simp only [mem_window, winStart]
  omega

@[blueprint "lem:window-least"
  (statement := /-- For $j\le D$, the weight $k$ lies in $I_j$ if and only if $j$ is at
    least the least window index of $k$, which is $2k-D$ if $2k\ge D$ and $D-2k-1$ if
    $2k<D$. -/)]
theorem mem_window_iff_leastWindow_le {D j k : ℕ} (hj : j ≤ D) :
    k ∈ window D j ↔ leastWindow D k ≤ j := by
  /-- Case distinction on $2k\ge D$, then linear arithmetic with floors. -/
  unfold leastWindow
  split_ifs with hk
  · rw [mem_window_iff_of_le hj hk]
    omega
  · rw [mem_window_iff_of_lt hj (by omega)]
    omega

@[blueprint "aux:least-window-le"
  (statement := /-- For a weight $k\le D$ the least window index is at most $D$. -/)]
lemma leastWindow_le {D k : ℕ} (hk : k ≤ D) : leastWindow D k ≤ D := by
  unfold leastWindow
  split_ifs <;> omega

/-! ## Values on the window: the binomial theorem -/

-- HINT: binomial theorem `add_pow (-2 : ℤ) 1 m`, which reads
-- `(-2 + 1) ^ m = ∑ ℓ ∈ range (m + 1), (-2) ^ ℓ * 1 ^ (m - ℓ) * ↑(m.choose ℓ)`; rewrite the
-- right-hand side of the goal as `(-2 + 1 : ℤ) ^ m` (`norm_num`), then `rw [add_pow]` and
-- `simp` (`one_pow`, `mul_one`).
@[blueprint "aux:neg-two-binomial"
  (statement := /-- $\sum_{\ell=0}^{m}(-2)^\ell\binom{m}{\ell}=(1-2)^m=(-1)^m$. -/)]
lemma sum_neg_two_pow_mul_choose (m : ℕ) :
    ∑ ℓ ∈ Finset.range (m + 1), (-2 : ℤ) ^ ℓ * (m.choose ℓ : ℤ) = (-1) ^ m := by
  have h := add_pow (-2 : ℤ) 1 m
  rw [show ((-2 : ℤ) + 1) = -1 by norm_num, show (-1 : ℤ) ^ m = (-1) ^ m by rfl] at h
  rw [h]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp

-- HINT: symmetric form of `Finset.sum_subset`: `range (m + 1) ⊆ range (j + 1)` by
-- `Finset.range_subset_range.mpr (by omega)`, and for `ℓ ∉ range (m + 1)` the term vanishes
-- because `Nat.choose_eq_zero_of_lt : n < k → n.choose k = 0` (then `simp`).
@[blueprint "aux:binomial-truncate"
  (statement := /-- For $m\le j$,
    $\sum_{\ell=0}^{j}(-2)^\ell\binom{m}{\ell}=\sum_{\ell=0}^{m}(-2)^\ell\binom{m}{\ell}$,
    because $\binom{m}{\ell}=0$ for $\ell>m$. -/)]
lemma sum_neg_two_pow_mul_choose_truncate {m j : ℕ} (h : m ≤ j) :
    ∑ ℓ ∈ Finset.range (j + 1), (-2 : ℤ) ^ ℓ * (m.choose ℓ : ℤ)
      = ∑ ℓ ∈ Finset.range (m + 1), (-2 : ℤ) ^ ℓ * (m.choose ℓ : ℤ) := by
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
  intro ℓ _ hℓ
  have hlt : m < ℓ := by
    simp only [Finset.mem_range, not_lt] at hℓ
    omega
  rw [Nat.choose_eq_zero_of_lt hlt]
  simp

@[blueprint "aux:window-poly-shift"
  (statement := /-- For a natural number $m$,
    $p_j(a_j+m)=(-1)^{a_j}\sum_{\ell=0}^{j}(-2)^\ell\binom{m}{\ell}$ with ordinary binomial
    coefficients. -/)]
lemma winPoly_winStart_add (D j m : ℕ) :
    winPoly D j ((winStart D j : ℤ) + (m : ℤ))
      = (-1) ^ winStart D j * ∑ ℓ ∈ Finset.range (j + 1), (-2 : ℤ) ^ ℓ * (m.choose ℓ : ℤ) := by
  /-- The generalized binomial coefficient of a natural number is the ordinary one. -/
  simp only [winPoly, add_sub_cancel_left, Ring.choose_natCast]

@[blueprint "lem:window-eval"
  (statement := /-- For every $k\in I_j$, $p_j(k)=(-1)^k$. -/)]
theorem winPoly_eq_of_mem {D j k : ℕ} (hk : k ∈ window D j) :
    winPoly D j (k : ℤ) = (-1) ^ k := by
  /-- Write $k=a_j+m$ with $0\le m\le j$. -/
  obtain ⟨h1, h2⟩ := mem_window.mp hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hm : m ≤ j := by omega
  /-- By the binomial theorem
  $p_j(k)=(-1)^{a_j}\sum_{\ell\le j}(-2)^\ell\binom{m}{\ell}=(-1)^{a_j}(1-2)^m=(-1)^k$. -/
  rw [Nat.cast_add, winPoly_winStart_add, sum_neg_two_pow_mul_choose_truncate hm,
    sum_neg_two_pow_mul_choose, pow_add]

@[blueprint "aux:window-eval-top"
  (statement := /-- For every weight $k\le D$, $p_D(k)=(-1)^k$. -/)]
theorem winPoly_top {D k : ℕ} (hk : k ≤ D) : winPoly D D (k : ℤ) = (-1) ^ k :=
  winPoly_eq_of_mem (mem_window_top hk)

/-! ## Expansion in the eigenvalue polynomials: the Vandermonde convolution -/

-- HINT: `rw [sub_eq_add_neg, Ring.add_choose_eq ℓ (Commute.all k (-a))]`, then
-- `Finset.Nat.sum_antidiagonal_eq_sum_range_succ` applied to
-- `fun r m => Ring.choose k r * Ring.choose (-a) m` and `ℓ`
-- (it turns the sum over `antidiagonal ℓ` into `∑ r ∈ range ℓ.succ, f r (ℓ - r)`).
@[blueprint "aux:vandermonde-shift"
  (statement := /-- Chu--Vandermonde convolution for integers $k,a$ and $\ell\ge0$:
    $$\binom{k-a}{\ell}=\sum_{r=0}^{\ell}\binom{k}{r}\binom{-a}{\ell-r}.$$ -/)]
lemma choose_sub_eq_sum (k a : ℤ) (ℓ : ℕ) :
    Ring.choose (k - a) ℓ
      = ∑ r ∈ Finset.range (ℓ + 1), Ring.choose k r * Ring.choose (-a) (ℓ - r) := by
  rw [sub_eq_add_neg, Ring.add_choose_eq ℓ (Commute.all k (-a))]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r m => Ring.choose k r * Ring.choose (-a) m) ℓ]

-- HINT: `Finset.sum_comm'` applied to the equivalence
-- `ℓ ∈ range (j + 1) ∧ r ∈ range (ℓ + 1) ↔ ℓ ∈ Icc r j ∧ r ∈ range (j + 1)`, proved by
-- `simp only [Finset.mem_range, Finset.mem_Icc]; omega`.
@[blueprint "aux:triangle-sum-comm"
  (statement := /-- Exchange of the order of summation over the triangle
    $0\le r\le\ell\le j$:
    $\sum_{\ell=0}^{j}\sum_{r=0}^{\ell}f(\ell,r)=\sum_{r=0}^{j}\sum_{\ell=r}^{j}f(\ell,r)$. -/)]
lemma sum_range_sum_range_comm (j : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ ℓ ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (ℓ + 1), f ℓ r
      = ∑ r ∈ Finset.range (j + 1), ∑ ℓ ∈ Finset.Icc r j, f ℓ r := by
  rw [Finset.sum_comm' (s := Finset.range (j + 1)) (t := fun x => Finset.range (x + 1))
      (s' := fun y => Finset.Icc y j) (t' := Finset.range (j + 1))
      (fun x y => by simp only [Finset.mem_range, Finset.mem_Icc]; omega)]

@[blueprint "lem:window-vandermonde"
  (statement := /-- For every integer $k$,
    $$p_j(k)=\sum_{r=0}^{j}c_{j,r}\,(-2)^r\binom{k}{r},$$
    so $p_j$ is an integer combination of the eigenvalue polynomials $(-2)^r\binom{k}{r}$,
    $r\le j$. -/)]
theorem winPoly_eq_sum_winCoeff (D j : ℕ) (k : ℤ) :
    winPoly D j k
      = ∑ r ∈ Finset.range (j + 1), winCoeff D j r * ((-2) ^ r * Ring.choose k r) := by
  /-- Expand $\binom{k-a_j}{\ell}$ by the Chu--Vandermonde convolution and exchange the two
  sums over the triangle $0\le r\le\ell\le j$. -/
  unfold winPoly winCoeff
  simp only [choose_sub_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [sum_range_sum_range_comm]
  /-- Compare the terms, using $(-2)^\ell=(-2)^{\ell-r}(-2)^r$ for $r\le\ell$. -/
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hr : r ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hpow : (-2 : ℤ) ^ ℓ = (-2) ^ (ℓ - r) * (-2) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [hpow]
  ring

@[blueprint "aux:window-vandermonde-nat"
  (statement := /-- For every natural number $k$,
    $p_j(k)=\sum_{r=0}^{j}c_{j,r}\,(-2)^r\binom{k}{r}$ with ordinary binomial
    coefficients. -/)]
theorem winPoly_natCast_eq_sum_winCoeff (D j k : ℕ) :
    winPoly D j (k : ℤ)
      = ∑ r ∈ Finset.range (j + 1), winCoeff D j r * ((-2) ^ r * (k.choose r : ℤ)) := by
  simp only [winPoly_eq_sum_winCoeff, Ring.choose_natCast]

end TC0SubExp.Kernel
