import TC0SubExp.ToTuring.CountKSat.Host
import TC0SubExp.ToTuring.PaddedDescent.Pad
import Architect

/-!
# Padding with a word as output (pilot U0, part P5b)

This file is new work of this project (it is not a port). It combines two ported results of the
precedent: `CountKSat.exists_tmW` (a stepped computation whose result is a word runs on one of
Mathlib's machines, with the size of the states as a free parameter) and the padding machine of
`PaddedDescent.exists_tm_padded` (whose result is one bit).

`Groundwork.exists_tm_padded_word`: let `A` be a polynomial-time function (`PolyT`) of a bit
string `x` and a list of units (the pad) with values in bit strings, and let `e` be a
polynomial-time function from bit strings to numbers. Then one Turing machine of Mathlib with
finite alphabets computes `x ↦ A (x, pad of length 2 ^ e x)` within `q (|x| + 2 ^ e x + 1) ^ q`
steps, for one constant `q`. This is the form of the bridge that is needed: the exponential
objects of the construction are produced by folds over the pad.

The stepped machine `padMW` is `PaddedDescent.padM` with a word as result: it starts with a pad
of length 1, doubles it `e x` times, one doubling per step, and then applies `A` in a single
step. Its last state holds the result, so the size of the states is bounded with the length of
the result, which is polynomial in the length of the padded input because `A` is (`PolyT`
bounds the length of the value).
-/

namespace Groundwork

open Turing PaddedDescent

/-- The stepped machine of the padding, with a word as result: the state is the input with the
present pad, or the result. One step doubles the pad, or, once the pad has length at least
`2 ^ e x`, applies `A`. -/
@[blueprint "uni:pad-machine-word"
  (statement := /-- The \emph{padding machine} of $e$ and $A$ is the stepped computation whose
    states are pairs (input $x$, pad) or results: it starts with the pad of length $1$, doubles
    the pad in each step until its length is $2^{e(x)}$, and then applies $A$ to the input and
    the pad in one step; the value of $A$ (a word of bits) is the result. -/)]
def padMW (e : List Bool → ℕ) (A : List Bool × List Unit → List Bool) :
    Stepped (List Bool) (List Bool) where
  σ := (List Bool × List Unit) ⊕ List Bool
  init x := .inl (x, [()])
  step s := s.elim (fun p => bif decide (e p.1 ≤ Nat.log2 p.2.length) then .inr (A p)
    else .inl (p.1, p.2 ++ p.2)) fun w => .inr w
  out s := s.elim (fun _ => none) fun w => some w

variable {e : List Bool → ℕ} {A : List Bool × List Unit → List Bool}

/-- Every part of the padding machine is polynomial-time if `e` and `A` are. -/
@[instance_reducible] def padMW_isPolyT (he : PolyT e) (hA : PolyT A) : IsPolyT (padMW e A) where
  enc := (inferInstance : Enc ((List Bool × List Unit) ⊕ List Bool))
  carried := (inferInstance : Carried ((List Bool × List Unit) ⊕ List Bool))
  init := (by fun_prop : PolyT fun x : List Bool =>
    (.inl (x, [()]) : (List Bool × List Unit) ⊕ List Bool))
  step := (by fun_prop : PolyT fun s : (List Bool × List Unit) ⊕ List Bool =>
    s.elim (fun p => bif decide (e p.1 ≤ Nat.log2 p.2.length) then
      (.inr (A p) : (List Bool × List Unit) ⊕ List Bool) else .inl (p.1, p.2 ++ p.2))
      fun w => .inr w)
  out := (by fun_prop : PolyT fun s : (List Bool × List Unit) ⊕ List Bool =>
    s.elim (fun _ => none) fun w => some w)

/-- From the pad of length `2 ^ k`, `k ≤ e x`: the remaining doublings and the last step. -/
theorem padMW_reaches (x : List Bool) : ∀ (d k : ℕ), k + d = e x →
    (padMW e A).Reaches (2 * x.length + 2 * 2 ^ e x + 2 * (A (x, pad (e x))).length + 3)
      (A (x, pad (e x))) (.inl (x, pad k)) (d + 1)
  | 0, k, h => by
    obtain rfl : k = e x := by omega
    refine .step rfl ?_ ?_
    · change size x + size (pad (e x)) + 1 ≤ _
      rw [size_bools, size_pad]; omega
    · have hs : (padMW e A).step (.inl (x, pad (e x))) = .inr (A (x, pad (e x))) := by
        simp [padMW, length_pad, Nat.log2_two_pow]
      rw [hs]
      refine .halt rfl ?_
      change size (A (x, pad (e x))) + 1 ≤ _
      rw [size_bools]; omega
  | d + 1, k, h => by
    refine .step rfl ?_ ?_
    · change size x + size (pad k) + 1 ≤ _
      have : 2 ^ k ≤ 2 ^ e x := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [size_bools, size_pad]; omega
    · have hs : (padMW e A).step (.inl (x, pad k)) = .inl (x, pad (k + 1)) := by
        have : ¬ e x ≤ k := by omega
        simp [padMW, length_pad, Nat.log2_two_pow, this, pad_append]
      rw [hs]
      exact padMW_reaches x d (k + 1) (by omega)

/-- The padding machine ends after `e x + 1` steps with `A (x, pad of length 2 ^ e x)`; its
states have size at most `2 |x| + 2 · 2 ^ e x + 2 |A (…)| + 3`. -/
theorem padMW_runs (e : List Bool → ℕ) (A : List Bool × List Unit → List Bool) (x : List Bool) :
    (padMW e A).Runs x (e x + 1)
      (2 * x.length + 2 * 2 ^ e x + 2 * (A (x, pad (e x))).length + 3) (A (x, pad (e x))) :=
  padMW_reaches x (e x) 0 (by omega)

/-- **Polynomial time in the padded input gives a Turing machine with time polynomial in
`|x| + 2 ^ e x`, with a word as output.** Let `e` (from bit strings to numbers) and `A` (from a
bit string and a list of units to bit strings) be polynomial-time. There are a Turing machine
`N` of Mathlib with finite alphabets and a number `q` such that on every bit string `x` the
machine halts with the output `A (x, the list of 2 ^ e x units)` within
`q (|x| + 2 ^ e x + 1) ^ q` steps. -/
@[blueprint "uni:exists-tm-padded-word"
  (statement := /-- Let $e$ map words of bits to numbers and let $A$ map pairs (word of bits,
    list of units) to words of bits, both computed in polynomial time in the sense of the
    certificates (`PolyT`). Then there are a multi-stack Turing machine $N$ of Mathlib
    (`Turing.FinTM2`) with finite alphabets and a constant $q$ such that for every word $x$ the
    machine $N$, started on $x$, halts with $A(x,1^{2^{e(x)}})$ on its output stack after at
    most $q\,(|x|+2^{e(x)}+1)^q$ steps. -/)]
theorem exists_tm_padded_word (he : PolyT e) (hA : PolyT A) :
    ∃ (N : TM2ComputableAux Bool Bool) (q : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ x : List Bool,
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some ((A (x, pad (e x))).map N.outputAlphabet.invFun))
          (q * (x.length + 2 ^ e x + 1) ^ q)) := by
  /- Step 1: the host machine of the padding machine (`exists_tmW`). -/
  have := padMW_isPolyT he hA
  obtain ⟨N, q, hfin, hN⟩ := CountKSat.exists_tmW (padMW e A)
  /- Step 2: the length of the result is polynomial in the length of the padded input, so the
  bound of the host is a polynomial in `|x| + 2 ^ e x`. -/
  obtain ⟨-, t, pT, mT, -, hlen⟩ := hA.elim
  have pN : PB fun n => n + 1 := PB.id'.add (PB.const 1)
  have pB : PB fun n => q * (2 * (n + 1)) * (4 * (n + 1) + 2 * t (6 * (n + 1))) ^ q :=
    ((PB.const q).mul ((PB.const 2).mul pN)).mul
      ((((PB.const 4).mul pN).add ((PB.const 2).mul (pT.comp ((PB.const 6).mul pN)))).pow q)
  obtain ⟨c, hc⟩ := pB
  refine ⟨N, c, hfin, fun x => ?_⟩
  /- Step 3: the run of the padding machine, and the arithmetic. -/
  obtain ⟨ev⟩ := hN x _ _ _ (padMW_runs e A x)
  have h0 : e x < 2 ^ e x := Nat.lt_two_pow_self
  have hw : (A (x, pad (e x))).length ≤ t (6 * (x.length + 2 ^ e x + 1)) := by
    have h1 := hlen (x, pad (e x))
    rw [len_bools, len_pair, len_bools, len_units, length_pad] at h1
    have h2 : 3 * x.length + 2 + (4 * 2 ^ e x + 2) + 2 ≤ 6 * (x.length + 2 ^ e x + 1) := by omega
    have h3 := mT h2
    omega
  have h4 := hc (x.length + 2 ^ e x)
  dsimp only at h4
  exact ⟨⟨ev.toEvalsTo, ev.steps_le_m.trans (le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) q)) h4)⟩⟩

end Groundwork
