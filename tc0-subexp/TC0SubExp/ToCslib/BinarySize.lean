/-
Not a port. The three lemmas below have the names that
`size_stageEntryBound_le` of cslib-frontier's `Algorithms/LinearAlgebra/BareissElimination.lean`
(https://github.com/cslib-community/cslib-frontier, commit
572f0a2729a421f7e1b470a11300b9432cb9cac9, Apache 2.0, Samuel Schlesinger) uses from that
repository's `Foundations/Data/Nat/BinarySize.lean`. That file was not consulted: the statements
are the forms needed at the call site (bounds with an additive slack of `1`) and the proofs are
this project's. They live next to the ported files so that the real port can replace them.
-/

import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Bit length of products, powers and factorials

Upper bounds on `Nat.size` (the number of binary digits): `(a * b).size ≤ a.size + b.size`,
`(a ^ k).size ≤ k * a.size + 1` and `n !.size ≤ n * n.size + 1`. They turn a magnitude bound
such as `(r + 1)! (B + 1) ^ (r + 1)` into a bit-length bound that is polynomial in `r` and in
the bit length of `B`.
-/

namespace Nat

/-- The bit length of a product is at most the sum of the bit lengths. -/
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, Nat.pow_add]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Nat.mul_pos (Nat.two_pow_pos a.size) (Nat.two_pow_pos 0)
  · calc a * b < 2 ^ a.size * b := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) hb
      _ ≤ 2 ^ a.size * 2 ^ b.size :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_size_self b))

/-- The bit length of a power: `(a ^ k).size ≤ k * a.size + 1`. -/
theorem size_pow_le (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  rw [Nat.size_le]
  calc a ^ k ≤ (2 ^ a.size) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_size_self a)) k
    _ = 2 ^ (k * a.size) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ < 2 ^ (k * a.size + 1) := Nat.pow_lt_pow_succ (Nat.le_refl 2)

/-- The bit length of a factorial: `n !.size ≤ n * n.size + 1`. -/
theorem size_factorial_le (n : ℕ) : n.factorial.size ≤ n * n.size + 1 :=
  Nat.le_trans (Nat.size_le_size (Nat.factorial_le_pow n)) (size_pow_le n n)

end Nat
