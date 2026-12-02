import Mathlib
import Architect

/-!
# The bound functions of the main theorem

Definition module: the functions of Theorem 1.1 (`thm:main`) of the paper,
`p_k = 2^(k-2)`, `ℓ_n = ⌈log log (n+16)⌉`,
`g_k(n) = n (log (ℓ_n + 1))^(p_k/(p_k+1)) / ℓ_n^(1/(p_k+1))`,
and the exponent `n / log log (n+4)` of the bounded-occurrence case.

## Conventions

* All logarithms are binary (`Real.logb 2`), as the paper's "Conventions and status" paragraph
  states; they are real-valued and not rounded, except for the ceiling in `ℓ_n`.
* `pk k = 2 ^ (k - 2)` uses truncated subtraction, so `pk 0 = pk 1 = pk 2 = 1`; the theorem is
  stated for `k ≥ 2` only.
* `ell n : ℕ` is `Nat.ceil` of a real number that is at least `2`; equivalently (`ell_le_iff`)
  it is the least `m` with `n + 16 ≤ 2 ^ 2 ^ m`. So `2 ≤ ell n` for every `n`, `ell 0 = 2`, and
  nothing in `g` is a junk value: the base `log₂ (ℓ_n + 1) > 1` of the real power is positive
  and the denominator `ℓ_n^(1/(p_k+1)) ≥ 1` is nonzero.
* In `sparseExponent n = n / log₂ log₂ (n + 4)` the denominator is at least `1`.

The sanity lemmas at the end of the file record these facts.
-/

namespace TC0SubExp

/-- `p_k = 2^(k-2)` (with truncated subtraction: `pk k = 1` for `k ≤ 2`). -/
@[blueprint "def:bounds-pk"
  (statement := /-- For a width bound $k\ge2$, $p_k:=2^{k-2}$. (In Lean the exponent is the
    truncated difference, so $p_k=1$ also for $k<2$.) -/)]
def pk (k : ℕ) : ℕ := 2 ^ (k - 2)

/-- `ℓ_n = ⌈log₂ log₂ (n + 16)⌉`, as a natural number. -/
@[blueprint "def:bounds-ell"
  (statement := /-- $\ell_n:=\lceil\log_2\log_2(n+16)\rceil$. It is the least natural number $m$
    with $n+16\le2^{2^m}$, and $\ell_n\ge2$ for every $n$. -/)]
noncomputable def ell (n : ℕ) : ℕ := ⌈Real.logb 2 (Real.logb 2 ((n : ℝ) + 16))⌉₊

/-- The exponent of the general case of the main theorem:
`g_k(n) = n (log₂ (ℓ_n + 1))^(p_k/(p_k+1)) / ℓ_n^(1/(p_k+1))`. -/
@[blueprint "def:bounds-g"
  (statement := /-- For $k\ge2$ and $n\ge0$,
    \[
      g_k(n):=n\,\frac{(\log_2(\ell_n+1))^{p_k/(p_k+1)}}{\ell_n^{1/(p_k+1)}},
    \]
    with real powers of the positive reals $\log_2(\ell_n+1)>1$ and $\ell_n\ge2$. -/)]
noncomputable def g (k n : ℕ) : ℝ :=
  (n : ℝ) * Real.logb 2 ((ell n : ℝ) + 1) ^ ((pk k : ℝ) / ((pk k : ℝ) + 1)) /
    (ell n : ℝ) ^ ((1 : ℝ) / ((pk k : ℝ) + 1))

/-- The exponent of the bounded-occurrence case of the main theorem: `n / log₂ log₂ (n + 4)`. -/
@[blueprint "def:bounds-sparse"
  (statement := /-- The exponent of the bounded-occurrence case is
    $n/\log_2\log_2(n+4)$; the denominator is at least $1$ for every $n\ge0$. -/)]
noncomputable def sparseExponent (n : ℕ) : ℝ :=
  (n : ℝ) / Real.logb 2 (Real.logb 2 ((n : ℝ) + 4))

/-! ### Sanity lemmas -/

@[blueprint "lem:bounds-pk-pos"
  (statement := /-- $p_k\ge1$. -/)]
theorem pk_pos (k : ℕ) : 0 < pk k := by
  simp [pk]

@[simp, blueprint "lem:bounds-pk-two"
  (statement := /-- $p_2=1$. -/)]
theorem pk_two : pk 2 = 1 := rfl

@[simp, blueprint "lem:bounds-pk-three"
  (statement := /-- $p_3=2$. -/)]
theorem pk_three : pk 3 = 2 := rfl

@[blueprint "lem:bounds-pk-succ"
  (statement := /-- $p_{k+1}=2p_k$ for $k\ge2$. -/)]
theorem pk_succ {k : ℕ} (hk : 2 ≤ k) : pk (k + 1) = 2 * pk k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [pk, pow_succ, Nat.mul_comm, Nat.add_assoc, Nat.add_comm 2 m]

@[blueprint "lem:bounds-ell-le-iff"
  (statement := /-- For natural numbers $n,m$: $\ell_n\le m$ iff $n+16\le2^{2^m}$. Hence $\ell_n$
    is the least $m$ with $n+16\le2^{2^m}$. -/)]
theorem ell_le_iff (n m : ℕ) : ell n ≤ m ↔ n + 16 ≤ 2 ^ 2 ^ m := by
  have hx : (0 : ℝ) < (n : ℝ) + 16 := by positivity
  have hlog : (0 : ℝ) < Real.logb 2 ((n : ℝ) + 16) :=
    Real.logb_pos (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [ell, Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) hlog,
    Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast]
  have h2 : ((2 : ℝ) ^ m) = ((2 ^ m : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

@[blueprint "lem:bounds-two-le-ell"
  (statement := /-- $\ell_n\ge2$ for every $n\ge0$. -/)]
theorem two_le_ell (n : ℕ) : 2 ≤ ell n := by
  by_contra h
  have h1 : ell n ≤ 1 := by omega
  rw [ell_le_iff] at h1
  norm_num at h1

@[blueprint "lem:bounds-ell-pos"
  (statement := /-- $\ell_n>0$. -/)]
theorem ell_pos (n : ℕ) : 0 < ell n :=
  lt_of_lt_of_le (by norm_num) (two_le_ell n)

@[simp, blueprint "lem:bounds-ell-zero"
  (statement := /-- $\ell_0=2$. -/)]
theorem ell_zero : ell 0 = 2 :=
  le_antisymm ((ell_le_iff 0 2).2 (by norm_num)) (two_le_ell 0)

@[blueprint "lem:bounds-ell-mono"
  (statement := /-- $n\mapsto\ell_n$ is nondecreasing. -/)]
theorem ell_mono : Monotone ell := by
  intro a b hab
  rw [ell_le_iff]
  have := (ell_le_iff b (ell b)).1 le_rfl
  omega

@[blueprint "lem:bounds-one-lt-logb-ell"
  (statement := /-- $\log_2(\ell_n+1)>1$; so the base of the real power in $g_k(n)$ is
    positive. -/)]
theorem one_lt_logb_ell_add_one (n : ℕ) : 1 < Real.logb 2 ((ell n : ℝ) + 1) := by
  have h2 : (2 : ℝ) ≤ (ell n : ℝ) := by exact_mod_cast two_le_ell n
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), Real.rpow_one]
  linarith

@[blueprint "lem:bounds-g-nonneg"
  (statement := /-- $g_k(n)\ge0$. -/)]
theorem g_nonneg (k n : ℕ) : 0 ≤ g k n := by
  have h1 := (one_lt_logb_ell_add_one n).le
  have h2 : (0 : ℝ) ≤ (ell n : ℝ) := Nat.cast_nonneg _
  unfold g
  positivity

@[blueprint "lem:bounds-g-pos"
  (statement := /-- $g_k(n)>0$ for $n\ge1$: no factor of $g_k(n)$ degenerates. -/)]
theorem g_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < g k n := by
  have h1 : (0 : ℝ) < Real.logb 2 ((ell n : ℝ) + 1) :=
    lt_trans one_pos (one_lt_logb_ell_add_one n)
  have h2 : (0 : ℝ) < (ell n : ℝ) := by exact_mod_cast ell_pos n
  have h3 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold g
  positivity

@[simp, blueprint "lem:bounds-g-zero"
  (statement := /-- $g_k(0)=0$. -/)]
theorem g_zero (k : ℕ) : g k 0 = 0 := by
  simp [g]

@[blueprint "lem:bounds-one-le-loglog"
  (statement := /-- $\log_2\log_2(n+4)\ge1$ for every $n\ge0$; so the denominator of the
    bounded-occurrence exponent is at least $1$. -/)]
theorem one_le_logb_logb_add_four (n : ℕ) :
    1 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), h4]
    linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  exact h2

@[blueprint "lem:bounds-sparse-nonneg"
  (statement := /-- $n/\log_2\log_2(n+4)\ge0$. -/)]
theorem sparseExponent_nonneg (n : ℕ) : 0 ≤ sparseExponent n :=
  div_nonneg (Nat.cast_nonneg n) (le_trans zero_le_one (one_le_logb_logb_add_four n))

@[blueprint "lem:bounds-sparse-le"
  (statement := /-- $n/\log_2\log_2(n+4)\le n$. -/)]
theorem sparseExponent_le (n : ℕ) : sparseExponent n ≤ n :=
  div_le_self (Nat.cast_nonneg n) (one_le_logb_logb_add_four n)

end TC0SubExp
