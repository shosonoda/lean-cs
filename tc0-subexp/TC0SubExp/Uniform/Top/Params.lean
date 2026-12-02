import TC0SubExp.Sparsification.Exponent
import TC0SubExp.Uniform.Arith.OpsModCert

/-!
# Integer versions of three real-valued parameters (stage U7, part PB)

The search machine of the top level computes only integers; the real-valued parameters of the
library stay in the bounds (`Top/Bounds.lean`). This file gives the integer functions and
proves that they agree with the definitions of the library:

* `ellN n = ⌈log₂ ⌈log₂ (n + 16)⌉⌉` and `ell_eq_ellN : ell n = ellN n`;
* `muN ℓ = ⌈log₂ (ℓ + 1)⌉` and `denseMu_eq_muN : denseMu ℓ = muN ℓ`;
* `alphaN p ℓ`, the least `a ∈ [2, ℓ μ + 2]` with `ℓ μ ≤ a ^ min (p + 1) (ℓ μ)` (`μ = muN ℓ`),
  and `denseAlpha_eq_alphaN : denseAlpha p ℓ = alphaN p ℓ` (for all `p`, `ℓ`).

**Certificates** (`PolyTime` in unary): `ellN_polyTime`, `muN_polyTime`, from
`Nat.clog 2 m = #{i < m | 2 ^ i < m}` and the capped power `min m (2 ^ i)` of
`PolyTimeNatPrims`. There is none for `alphaN`: see the note at the end of the file.

## Junk values

* `Nat.clog 2 m` is `0` at `m = 0` and `m = 1`; `ellN` and `muN` are used at the arguments
  `n + 16 ≥ 16`, `clog 2 (n + 16) ≥ 4`, `ℓ + 1 ≥ 1`; the equalities hold for every `n`, `ℓ`.
* `alphaN` ends with `getD 2`: the default is the value for an empty search, which does not
  happen (`a = ℓ μ + 2` always qualifies); the equality is proved for all `p`, `ℓ`
  (at `ℓ μ = 0` both sides are `2`). No truncated subtraction other than the exponent
  `min (p + 1) (ℓ μ)`, which equals `p + 1` unless `ℓ μ ≤ p`, where both tests are true.
-/

namespace TC0SubExp

open Sparsification

/-- `ℓ_n = ⌈log₂ ⌈log₂ (n + 16)⌉⌉` as an integer function (both arguments are `≥ 4`, so no value
of `Nat.clog` at `0` or `1` is used). -/
@[blueprint "uni:params-ell-n"
  (statement := /-- The integer function $\ell^{\mathbb N}_n:=\lceil\log_2\lceil\log_2(n+16)\rceil
    \rceil$, computed with `Nat.clog`. -/)]
def ellN (n : ℕ) : ℕ := Nat.clog 2 (Nat.clog 2 (n + 16))

/-- `μ(ℓ) = ⌈log₂ (ℓ + 1)⌉` as an integer function. -/
@[blueprint "uni:params-mu-n"
  (statement := /-- The integer function $\mu^{\mathbb N}(\ell):=\lceil\log_2(\ell+1)\rceil$,
    computed with `Nat.clog`. -/)]
def muN (ℓ : ℕ) : ℕ := Nat.clog 2 (ℓ + 1)

/-- `α(p, ℓ)` as an integer search: the least `a ∈ [2, ℓ μ + 2]` with
`ℓ μ ≤ a ^ min (p + 1) (ℓ μ)` (for `a ≥ 2`, `a ^ (p + 1) ≥ ℓ μ` iff `a ^ min (p + 1) (ℓ μ) ≥
ℓ μ`). The default `2` of `getD` is the value of an empty search, which does not happen
(`a = ℓ μ + 2` always qualifies). -/
@[blueprint "uni:params-alpha-n"
  (statement := /-- The integer search $\alpha^{\mathbb N}(p,\ell)$: the least $a\in[2,\ell\mu+2]$
    with $\ell\mu\le a^{\min(p+1,\ell\mu)}$, where $\mu=\mu^{\mathbb N}(\ell)$. -/)]
def alphaN (p ℓ : ℕ) : ℕ :=
  ((List.range (ℓ * muN ℓ + 1)).map (· + 2) |>.find? fun a =>
    decide (ℓ * muN ℓ ≤ a ^ min (p + 1) (ℓ * muN ℓ))).getD 2

/-- The equality for `ℓ_n` (`ell_le_iff` and `Nat.le_pow_iff_clog_le`). -/
@[blueprint "uni:params-ell-eq"
  (statement := /-- For every $n$: $\ell_n=\ell^{\mathbb N}_n$. -/)]
theorem ell_eq_ellN (n : ℕ) : ell n = ellN n := by
  refine le_antisymm ?_ ?_
  · rw [ell_le_iff, ellN]
    have h1 : Nat.clog 2 (n + 16) ≤ 2 ^ Nat.clog 2 (Nat.clog 2 (n + 16)) :=
      Nat.le_pow_clog (by norm_num) _
    calc n + 16 ≤ 2 ^ Nat.clog 2 (n + 16) := Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ 2 ^ Nat.clog 2 (Nat.clog 2 (n + 16)) :=
          Nat.pow_le_pow_right (by norm_num) h1
  · have h := (ell_le_iff n (ell n)).1 le_rfl
    rw [ellN, Nat.clog_le_iff_le_pow (by norm_num), Nat.clog_le_iff_le_pow (by norm_num)]
    exact h

/-- The equality for `μ` (Mathlib's `Real.natCeil_logb_natCast`). -/
@[blueprint "uni:params-mu-eq"
  (statement := /-- For every $\ell$: $\mu(\ell)=\mu^{\mathbb N}(\ell)$. -/)]
theorem denseMu_eq_muN (ℓ : ℕ) : denseMu ℓ = muN ℓ := by
  have h := Real.natCeil_logb_natCast 2 (ℓ + 1)
  push_cast at h
  rw [denseMu, muN, ← h]

/-- The `(p + 1)`-st power of the real root, used for the characterization of `denseAlpha`. -/
@[blueprint "uni:params-root-pow"
  (statement := /-- For natural numbers $L,p$: $(L^{1/(p+1)})^{p+1}=L$. -/)]
theorem root_pow (L p : ℕ) :
    (((L : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1))) ^ (p + 1)) = L := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg L)]
  have : (1 : ℝ) / ((p : ℝ) + 1) * ((p + 1 : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

/-- `denseAlpha p ℓ` is the least `a ≥ 2` with `ℓ μ ≤ a ^ (p + 1)`. -/
@[blueprint "uni:params-alpha-spec"
  (statement := /-- $\alpha(p,\ell)$ is the least integer $a\ge2$ with $\ell\mu(\ell)\le
    a^{p+1}$. -/)]
theorem denseAlpha_spec (p ℓ : ℕ) :
    2 ≤ denseAlpha p ℓ ∧ ℓ * muN ℓ ≤ denseAlpha p ℓ ^ (p + 1) ∧
      ∀ a : ℕ, 2 ≤ a → ℓ * muN ℓ ≤ a ^ (p + 1) → denseAlpha p ℓ ≤ a := by
  have hmu := denseMu_eq_muN ℓ
  have hL : (ℓ : ℝ) * (denseMu ℓ : ℝ) = ((ℓ * muN ℓ : ℕ) : ℝ) := by
    rw [hmu]; push_cast; rfl
  set L := ℓ * muN ℓ with hLdef
  have hd : denseAlpha p ℓ = max 2 ⌈(L : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1))⌉₊ := by
    rw [denseAlpha, hL]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]; exact le_max_left _ _
  · rw [hd]
    have h1 : (L : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1)) ≤
        (max 2 ⌈(L : ℝ) ^ ((1 : ℝ) / ((p : ℝ) + 1))⌉₊ : ℕ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have h2 := pow_le_pow_left₀ (by positivity) h1 (p + 1)
    rw [root_pow] at h2
    exact_mod_cast h2
  · intro a ha hQ
    rw [hd]
    refine max_le ha (Nat.ceil_le.2 ?_)
    have hQ' : ((L : ℝ)) ≤ (a : ℝ) ^ (p + 1) := by exact_mod_cast hQ
    rw [← root_pow L p] at hQ'
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero p) (by positivity) hQ'

/-- The equality for `α`: the integer search returns `denseAlpha`, for all `p`, `ℓ`. -/
@[blueprint "uni:params-alpha-eq"
  (statement := /-- For all $p,\ell$: $\alpha(p,\ell)=\alpha^{\mathbb N}(p,\ell)$. -/)]
theorem denseAlpha_eq_alphaN (p ℓ : ℕ) : denseAlpha p ℓ = alphaN p ℓ := by
  obtain ⟨h2, hQ, hmin⟩ := denseAlpha_spec p ℓ
  set a0 := denseAlpha p ℓ
  set L := ℓ * muN ℓ with hL
  -- the test with the truncated exponent is equivalent for `a ≥ 2`
  have equiv : ∀ a : ℕ, 2 ≤ a → (L ≤ a ^ min (p + 1) L ↔ L ≤ a ^ (p + 1)) := by
    intro a ha
    rcases le_total (p + 1) L with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have : L < a ^ L := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left ha L)
      constructor
      · intro _; exact (this.le).trans (Nat.pow_le_pow_right (by omega) h)
      · intro _; exact this.le
  have hle : a0 ≤ L + 2 := by
    apply hmin _ (by omega)
    calc L ≤ L + 2 := by omega
      _ = (L + 2) ^ 1 := (pow_one _).symm
      _ ≤ (L + 2) ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold alphaN
  rw [List.find?_map]
  have : (List.range (L + 1)).find? ((fun a => decide (L ≤ a ^ min (p + 1) L)) ∘ (· + 2))
      = some (a0 - 2) := by
    rw [List.find?_range_eq_some]
    refine ⟨?_, List.mem_range.2 (by omega), ?_⟩
    · simp only [Function.comp, decide_eq_true_eq]
      rw [equiv _ (by omega)]
      have : a0 - 2 + 2 = a0 := by omega
      rw [this]; exact hQ
    · intro j hj
      simp only [Function.comp, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [equiv _ (by omega)]
      intro hh
      have := hmin _ (by omega) hh
      omega
  rw [this]
  simp only [Option.map_some, Option.getD_some]
  omega

/-! ### Certificates in unary -/

/-- `Nat.clog 2 m` as a count: the number of `i < m` with `2 ^ i < m`. -/
@[blueprint "uni:params-clog-count"
  (statement := /-- For every $m$: $\lceil\log_2m\rceil=\#\{i<m\mid2^i<m\}$ (at $m=0,1$ both
    sides are $0$). -/)]
theorem clog_two_eq_countP (m : ℕ) :
    Nat.clog 2 m = (List.range m).countP fun i => decide (min m (2 ^ i) < m) := by
  have hle : Nat.clog 2 m ≤ m :=
    (Nat.clog_le_iff_le_pow (by norm_num)).2 Nat.lt_two_pow_self.le
  have : ∀ i, decide (min m (2 ^ i) < m) = decide (i < Nat.clog 2 m) := by
    intro i
    rw [decide_eq_decide]
    simp only [min_lt_iff, lt_self_iff_false, false_or]
    rw [← not_le, ← not_le, Nat.clog_le_iff_le_pow (by norm_num)]
  simp only [this]
  rw [PTK.SumLawsCountCert.countP_range_lt, min_eq_right hle]

section

variable [PolyTimeLawModel] [PolyTimeNatPrims] {α : Type} [HasCode α]

/-- **Certificate of `Nat.clog 2`.** The ceiling of the binary logarithm of a unary number is
polynomial-time. -/
@[fun_prop, blueprint "uni:params-clog-poly-time"
  (statement := /-- In a model with the capped power, $x\mapsto\lceil\log_2m(x)\rceil$ is
    polynomial-time for a polynomial-time $m$ (numbers in unary). -/)]
theorem clog_two_polyTime {m : α → ℕ} (hm : PolyTime m) :
    PolyTime fun x => Nat.clog 2 (m x) := by
  have h : PolyTime fun x => (List.range (m x)).countP fun i =>
      decide (min (m x) (2 ^ i) < m x) := by
    fun_prop (disch := skip)
  exact h.congr fun x => (clog_two_eq_countP _).symm

/-- **Certificate of `ellN`.** -/
@[blueprint "uni:params-ell-n-poly-time"
  (statement := /-- $n\mapsto\ell^{\mathbb N}_n$ is polynomial-time for $n$ in unary. -/)]
theorem ellN_polyTime : PolyTime ellN := by
  unfold ellN
  have : PolyTime fun n : ℕ => n + 16 := by fun_prop
  exact clog_two_polyTime (clog_two_polyTime this)

/-- **Certificate of `muN`.** -/
@[blueprint "uni:params-mu-n-poly-time"
  (statement := /-- $\ell\mapsto\mu^{\mathbb N}(\ell)$ is polynomial-time for $\ell$ in unary. -/)]
theorem muN_polyTime : PolyTime muN := by
  unfold muN
  have : PolyTime fun n : ℕ => n + 1 := by fun_prop
  exact clog_two_polyTime this

end

end TC0SubExp
