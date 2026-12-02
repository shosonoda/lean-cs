import Mathlib
import Architect

/-!
# A linear Chebyshev-type lower bound for the primorial

General number theory, independent of the other modules of the project: an explicit, purely
natural-number form of Chebyshev's lower bound `θ(n) ≥ c n`, in the shape needed to choose a
Chinese-remainder basis of size linear in the number of bits.

* `lcmUpto_le_pow_sqrt_mul_primorial`: `lcm(1, …, n) ≤ n ^ ⌊√n⌋ · n#`
  (a prime `p > √n` occurs in the least common multiple with exponent `1`, a prime `p ≤ √n` with
  a power `≤ n`).
* `two_pow_le_mul_pow_sqrt_mul_primorial`: `2 ^ n ≤ (n + 1) · n ^ ⌊√n⌋ · n#`
  (with Mathlib's `Chebyshev.two_pow_le_mul_lcmUpto`: `2 ^ n ≤ (n + 1) · lcm(1, …, n)`).
* `two_pow_lt_primorial`: `2 ^ N < (4 N + 290)#` for every `N`.
* `primorial_succ_le`: `(n + 1)# ≤ (n + 1) · n#`.

Mathlib has the real-valued bound `Chebyshev.theta_ge`; the statement here avoids real
logarithms and square roots, at the price of the constants `4` and `290`
(any `c > 1` in place of `4` is possible with a larger additive constant).
-/

namespace TC0SubExp.ArithImpl.CRT

open Finset

@[blueprint "aux:arithimpl-crt-lcm-le"
  (statement := /-- For $n\ge1$,
    $\operatorname{lcm}(1,\dots,n)\le n^{\lfloor\sqrt n\rfloor}\cdot n\#$, where
    $n\#=\prod_{p\le n}p$ is the primorial. (The exponent of a prime $p$ in the least common
    multiple is $\lfloor\log_pn\rfloor$; it is $1$ for $p>\sqrt n$, and
    $p^{\lfloor\log_pn\rfloor}\le n$ for the at most $\lfloor\sqrt n\rfloor$ primes
    $p\le\sqrt n$.) -/)]
theorem lcmUpto_le_pow_sqrt_mul_primorial (n : ℕ) (hn : n ≠ 0) :
    Nat.lcmUpto n ≤ n ^ Nat.sqrt n * primorial n := by
  /-- Step 1: prime by prime, $p^{\lfloor\log_pn\rfloor}\le n\cdot p$ if
  $p\le\lfloor\sqrt n\rfloor$ and $p^{\lfloor\log_pn\rfloor}\le p$ otherwise (then $n<p^2$). -/
  have h1 : ∀ p ∈ Nat.primesLE n,
      p ^ Nat.log p n ≤ (if p ≤ Nat.sqrt n then n else 1) * p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    split_ifs with h
    · exact (Nat.pow_log_le_self p hn).trans (Nat.le_mul_of_pos_right _ hpp.pos)
    · have hlog : Nat.log p n < 2 := by
        apply Nat.log_lt_of_lt_pow hn
        have h' : Nat.sqrt n + 1 ≤ p := by omega
        calc n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
          _ ≤ p * p := Nat.mul_le_mul h' h'
          _ = p ^ 2 := (sq p).symm
      calc p ^ Nat.log p n ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos (by omega)
        _ = 1 * p := by ring
  /-- Step 2: at most $\lfloor\sqrt n\rfloor$ primes are $\le\lfloor\sqrt n\rfloor$. -/
  have h2 : ((Nat.primesLE n).filter fun p => p ≤ Nat.sqrt n).card ≤ Nat.sqrt n := by
    have hsub : ((Nat.primesLE n).filter fun p => p ≤ Nat.sqrt n) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp.1).one_le, hp.2⟩
    calc _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card hsub
      _ = Nat.sqrt n := by simp
  /-- Step 3: multiply over the primes $p\le n$. -/
  rw [Nat.lcmUpto_eq_prod_pow_log, primorial_eq_prod_primesLE]
  calc ∏ p ∈ Nat.primesLE n, p ^ Nat.log p n
      ≤ ∏ p ∈ Nat.primesLE n, (if p ≤ Nat.sqrt n then n else 1) * p :=
        Finset.prod_le_prod h1
    _ = (∏ p ∈ Nat.primesLE n, if p ≤ Nat.sqrt n then n else 1) * ∏ p ∈ Nat.primesLE n, p :=
        Finset.prod_mul_distrib
    _ = n ^ ((Nat.primesLE n).filter fun p => p ≤ Nat.sqrt n).card * ∏ p ∈ Nat.primesLE n, p := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    _ ≤ n ^ Nat.sqrt n * ∏ p ∈ Nat.primesLE n, p :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) h2)

@[blueprint "aux:arithimpl-crt-two-pow-le"
  (statement := /-- For $n\ge1$, $2^n\le(n+1)\cdot n^{\lfloor\sqrt n\rfloor}\cdot n\#$.
    (From $2^n=\sum_k\binom nk\le(n+1)\operatorname{lcm}(1,\dots,n)$.) -/)]
theorem two_pow_le_mul_pow_sqrt_mul_primorial (n : ℕ) (hn : n ≠ 0) :
    2 ^ n ≤ (n + 1) * (n ^ Nat.sqrt n * primorial n) :=
  (Chebyshev.two_pow_le_mul_lcmUpto n).trans
    (Nat.mul_le_mul_left _ (lcmUpto_le_pow_sqrt_mul_primorial n hn))

@[blueprint "aux:arithimpl-crt-pow-four-le"
  (statement := /-- For $s\ge17$, $(s+1)^4\le2^s$. -/)]
theorem succ_pow_four_le_two_pow (s : ℕ) (hs : 17 ≤ s) : (s + 1) ^ 4 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have h : (s + 1 + 1) ^ 4 ≤ 2 * (s + 1) ^ 4 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
      ring_nf
      nlinarith [Nat.zero_le d, Nat.zero_le (d ^ 2), Nat.zero_le (d ^ 3), Nat.zero_le (d ^ 4)]
    calc (s + 1 + 1) ^ 4 ≤ 2 * (s + 1) ^ 4 := h
      _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (s + 1) := by ring

@[blueprint "aux:arithimpl-crt-pow-sqrt-lt"
  (statement := /-- For $n\ge289$, $\bigl(n^{\lfloor\sqrt n\rfloor}\bigr)^2<2^n$.
    (With $s=\lfloor\sqrt n\rfloor\ge17$: $n<(s+1)^2$, hence
    $n^{2s}<(s+1)^{4s}\le2^{s^2}\le2^n$.) -/)]
theorem pow_sqrt_sq_lt_two_pow (n : ℕ) (hn : 289 ≤ n) : (n ^ Nat.sqrt n) ^ 2 < 2 ^ n := by
  set s := Nat.sqrt n with hs
  have hs17 : 17 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hlt : n < (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n
    rw [sq]; exact this
  have hle : s ^ 2 ≤ n := by
    have := Nat.sqrt_le n
    rw [sq]; exact this
  calc (n ^ s) ^ 2 = n ^ (2 * s) := by rw [← pow_mul, mul_comm]
    _ < ((s + 1) ^ 2) ^ (2 * s) := Nat.pow_lt_pow_left hlt (by omega)
    _ = ((s + 1) ^ 4) ^ s := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (2 ^ s) ^ s := Nat.pow_le_pow_left (succ_pow_four_le_two_pow s hs17) s
    _ = 2 ^ (s ^ 2) := by rw [← pow_mul, sq]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hle

@[blueprint "lem:arith-crt-primorial"
  (statement := /-- \textbf{Linear lower bound for the primorial.} For every $N\ge0$,
    $$2^N<(4N+290)\#=\prod_{p\le4N+290}p.$$
    (With $n=4N+290$: $2^n\le(n+1)\,n^{\lfloor\sqrt n\rfloor}\,n\#$,
    $n^{\lfloor\sqrt n\rfloor}<2^{n/2}$ and $n+1<2^{N+145}$, so $2^n<2^{n-N}\cdot n\#$.) -/)]
theorem two_pow_lt_primorial (N : ℕ) : 2 ^ N < primorial (4 * N + 290) := by
  set n := 4 * N + 290 with hn
  /-- Step 1: $n^{\lfloor\sqrt n\rfloor}<2^{2N+145}$, from
  $(n^{\lfloor\sqrt n\rfloor})^2<2^n=(2^{2N+145})^2$. -/
  have h1 : n ^ Nat.sqrt n < 2 ^ (2 * N + 145) := by
    have h := pow_sqrt_sq_lt_two_pow n (by omega)
    have h' : (2 : ℕ) ^ n = (2 ^ (2 * N + 145)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [h'] at h
    exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp h
  /-- Step 2: $n+1<2^{N+145}$. -/
  have h2 : n + 1 < 2 ^ (N + 145) := by
    have h : ∀ M : ℕ, 4 * M + 291 < 2 ^ (M + 9) := by
      intro M
      induction M with
      | zero => norm_num
      | succ M ih => rw [show M + 1 + 9 = (M + 9) + 1 by ring, pow_succ]; omega
    calc n + 1 = 4 * N + 291 := by omega
      _ < 2 ^ (N + 9) := h N
      _ ≤ 2 ^ (N + 145) := Nat.pow_le_pow_right (by norm_num) (by omega)
  /-- Step 3: $2^n\le(n+1)\,n^{\lfloor\sqrt n\rfloor}\,n\#$; if $n\#\le2^N$ the right-hand
  side would be $<2^{N+145}\cdot2^{2N+145}\cdot2^N=2^n$. -/
  have h3 := two_pow_le_mul_pow_sqrt_mul_primorial n (by omega)
  have hpos : 0 < primorial n := primorial_pos n
  by_contra hcon
  rw [not_lt] at hcon
  have h4 : (n + 1) * (n ^ Nat.sqrt n * primorial n)
      < 2 ^ (N + 145) * (2 ^ (2 * N + 145) * 2 ^ N) := by
    apply Nat.mul_lt_mul_of_lt_of_le h2 _ (by positivity)
    exact Nat.mul_le_mul h1.le hcon
  have h5 : (2 : ℕ) ^ (N + 145) * (2 ^ (2 * N + 145) * 2 ^ N) = 2 ^ n := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  omega

@[blueprint "aux:arithimpl-crt-primorial-succ-le"
  (statement := /-- $(n+1)\#\le(n+1)\cdot n\#$. -/)]
theorem primorial_succ_le (n : ℕ) : primorial (n + 1) ≤ (n + 1) * primorial n := by
  unfold primorial
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp)]
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)

end TC0SubExp.ArithImpl.CRT
