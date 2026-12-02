import Architect
import TC0SubExp.Main.NetworkParamsArith
import TC0SubExp.Tuple.Weight
import TC0SubExp.Tuple.Count

/-!
# The work of the exhaustive evaluations against the block size

The side layer evaluates two tables exhaustively: the tagged coefficients of an orbit by the
Leibniz expansion (`(2^D)!` terms, `Uniform/Side/PolyDet.lean`) and the defining sums of the
tuple tables (`2^{n_g}` summands). Neither work is inside the cost bound of the certificates
that print the tables (`orb_cert`: `2^{2^{d+1}}` times sizes; `lift_cert`), but both are inside
the bound `2^{O(b)} poly(S)` of `thm:network`, where `b` is the block size: this file proves the
inequalities for the parameters of the paper (`NetAdmissible`, as at `M ≥ netThreshold`).

* `orbitWork_le_block`: `(8d+1) 2^d ≤ b`;
* `orbitBound_le_two_pow_block`: `orbitBound D = (2^D)! E_D^{2^D} ≤ 2^b` for `D ≤ d`;
* `dim_lt_letters`: `d < 2^ℓ`;
* `tupleWork_exp_le`: the exponent `⌊2^k · 2M⁺ / L⌋` of `sum_two_pow_block_bits_le` is at most
  `2 (c+1) b`;
* `orbitBound_le_two_pow_netBlock`: the instance at the parameters of the paper.
-/

namespace TC0SubExp.Uniform.Side

open Kernel

/-- `(8d+1)·2^d ≤ b` for admissible parameters and any `b` with `2M ≤ r b`. -/
@[blueprint "uni:side-orbit-work-le-block"
  (statement := /-- For admissible parameters $(M,\ell,d,r)$ and every $b$ with $2M\le rb$:
    $(8d+1)\,2^d\le b$. -/)]
theorem orbitWork_le_block {M ℓ d r b : ℕ} (h : NetAdmissible M ℓ d r) (hb : 2 * M ≤ r * b) :
    (8 * d + 1) * 2 ^ d ≤ b := by
  have h4 := h.four_pow_dim_le
  have hrd := h.depth_le_dim
  have hd := h.dim_ge
  have hr := h.depth_pos
  -- `(8d+1) d ≤ 2^(d+1)` for `d ≥ 256`
  have hpoly : (8 * d + 1) * d ≤ 2 * 2 ^ d := by
    have h11 := netparams_sq_le_two_pow d (by omega)
    nlinarith
  have h44 : (4 : ℕ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  -- `r (8d+1) 2^d ≤ d (8d+1) 2^d ≤ 2·4^d ≤ 2M ≤ r b`
  have hkey : r * ((8 * d + 1) * 2 ^ d) ≤ r * b := by
    calc r * ((8 * d + 1) * 2 ^ d) ≤ d * ((8 * d + 1) * 2 ^ d) := Nat.mul_le_mul_right _ hrd
      _ = ((8 * d + 1) * d) * 2 ^ d := by ring
      _ ≤ (2 * 2 ^ d) * 2 ^ d := Nat.mul_le_mul_right _ hpoly
      _ = 2 * 4 ^ d := by rw [h44]; ring
      _ ≤ 2 * M := Nat.mul_le_mul_left 2 h4
      _ ≤ r * b := hb
  exact Nat.le_of_mul_le_mul_left hkey hr

/-- **Leibniz is inside `2^b`**: every orbit of an atlas with words in `[L]^d` has
`(2^D)! · E_D^{2^D} ≤ 2^b` (the number of terms of the Leibniz expansion times the entry norm). -/
@[blueprint "uni:side-orbit-bound-le-block"
  (statement := /-- For admissible parameters $(M,\ell,d,r)$, every $b$ with $2M\le rb$ and
    every $D\le d$: $\mathrm{ob}(D)=(2^D)!\,E_D^{\,2^D}\le 2^b$. The Leibniz expansion of a
    tagged determinant of an orbit is inside the bound $2^b$ of the network level. -/)]
theorem orbitBound_le_two_pow_block {M ℓ d r b D : ℕ} (h : NetAdmissible M ℓ d r)
    (hb : 2 * M ≤ r * b) (hD : D ≤ d) : orbitBound D ≤ 2 ^ b := by
  refine (orbitBound_le D).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  refine le_trans ?_ (orbitWork_le_block h hb)
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) hD)

/-- `d < L = 2^ℓ` for admissible parameters. -/
@[blueprint "uni:side-dim-lt-letters"
  (statement := /-- For admissible parameters $(M,\ell,d,r)$: $d<2^\ell$. -/)]
theorem dim_lt_letters {M ℓ d r : ℕ} (h : NetAdmissible M ℓ d r) : d < 2 ^ ℓ := by
  have h1 := h.two_mul_dim_le_log
  have h2 := h.card_le
  have h3 : Nat.log 2 M < 2 ^ ℓ := by
    have hM := h.card_pos
    have : M < 2 ^ 2 ^ ℓ := by omega
    exact Nat.log_lt_of_lt_pow (by omega) this
  omega

/-- **The defining sums of the tuple tables are inside `2^{(c+1) b}`**: for `k ≤ r` descent
blocks, the exponent `⌊2^k · 2M⁺ / L⌋` of the work bound `sum_two_pow_block_bits_le`
is at most `2 (c+1) b`. -/
@[blueprint "uni:side-tuple-work-exp-le"
  (statement := /-- For admissible parameters $(M,\ell,d,r)$, every $b$ with $2M\le rb$,
    every $c$ and every $k\le r$:
    $$\Bigl\lfloor 2^k\cdot 2\bigl(M+c\,((2^\ell)^d)^2\bigr)/2^\ell\Bigr\rfloor
      \le 2(c+1)\,b .$$
    The defining sums of the tuple tables are inside the bound $2^{O(b)}$. -/)]
theorem tupleWork_exp_le {M ℓ d r b c k : ℕ} (h : NetAdmissible M ℓ d r) (hb : 2 * M ≤ r * b)
    (hk : k ≤ r) :
    2 ^ k * (2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2)) / 2 ^ ℓ ≤ 2 * (c + 1) * b := by
  have hpad := h.pad_le c
  have hrT := h.depth_mul_two_pow_le
  have hdL := dim_lt_letters h
  have hr := h.depth_pos
  have hk2 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hk
  have hL : 0 < 2 ^ ℓ := by positivity
  rw [Nat.div_le_iff_le_mul_add_pred hL]
  -- `r · 2^k · 2M⁺ ≤ r 2^r · 2(c+1)M ≤ L · 2(c+1) · r b / ... `
  have h1 : 2 ^ k * (2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2)) ≤ 2 ^ r * (2 * ((c + 1) * M)) :=
    Nat.mul_le_mul hk2 (Nat.mul_le_mul_left 2 hpad)
  have h2 : r * (2 ^ r * (2 * ((c + 1) * M))) ≤ r * (2 ^ ℓ * (2 * (c + 1) * b)) := by
    calc r * (2 ^ r * (2 * ((c + 1) * M))) = (r * 2 ^ r) * ((c + 1) * (2 * M)) := by ring
      _ ≤ 2 ^ ℓ * ((c + 1) * (r * b)) :=
          Nat.mul_le_mul (hrT.trans hdL.le) (Nat.mul_le_mul_left _ hb)
      _ = r * (2 ^ ℓ * (2 * (c + 1) * b)) / 2 * 1 := by
          rw [Nat.mul_one]
          rw [show r * (2 ^ ℓ * (2 * (c + 1) * b)) = 2 * (2 ^ ℓ * ((c + 1) * (r * b))) by ring]
          omega
      _ ≤ r * (2 ^ ℓ * (2 * (c + 1) * b)) := by
          rw [Nat.mul_one]; exact Nat.div_le_self _ _
  have h3 : 2 ^ r * (2 * ((c + 1) * M)) ≤ 2 ^ ℓ * (2 * (c + 1) * b) :=
    Nat.le_of_mul_le_mul_left h2 hr
  calc 2 ^ k * (2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2)) ≤ 2 ^ ℓ * (2 * (c + 1) * b) := h1.trans h3
    _ ≤ 2 ^ ℓ * (2 * (c + 1) * b) + (2 ^ ℓ - 1) := Nat.le_add_right _ _

/-- Instance at the parameters of the paper. -/
@[blueprint "uni:side-orbit-bound-le-net-block"
  (statement := /-- For $M$ at least the threshold of the network parameters and
    $D\le d(M)$: $\mathrm{ob}(D)\le 2^{b(M)}$, where $b(M)$ is the block size of
    Theorem \texttt{thm:network}. -/)]
theorem orbitBound_le_two_pow_netBlock {M D : ℕ} (hM : netThreshold ≤ M) (hD : D ≤ netDim M) :
    orbitBound D ≤ 2 ^ netBlock M :=
  orbitBound_le_two_pow_block (netAdmissible_of_threshold_le hM) (netBlock_spec M).1 hD

end TC0SubExp.Uniform.Side
