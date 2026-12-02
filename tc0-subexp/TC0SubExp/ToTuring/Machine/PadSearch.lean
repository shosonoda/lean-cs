import TC0SubExp.ToTuring.Machine.PadWord

/-!
# The padded search machine (stage P2, part SM)

This file is new work of this project (it is not a port). It is a variant of the padding
machine `Groundwork.padMW` of `Machine/PadWord.lean` whose stopping test is a polynomial-time
test `ok (x, pad)` instead of a comparison with a computed exponent.

`Groundwork.exists_tm_padded_search`: let `ok` (a test) and `A` (a function with values in bit
strings) be polynomial-time functions (`PolyT`) of a bit string `x` and a list of units (the
pad). One Turing machine of Mathlib with finite alphabets tries the pads of length
`2 ^ 0, 2 ^ 1, 2 ^ 2, …` in turn. If `ok (x, pad of length 2 ^ e)` holds for some `e`, the
machine stops at the least such exponent `e₁` with the output `A (x, pad of length 2 ^ e₁)`,
within `q (|x| + 2 ^ e₁ + 1) ^ q` steps, for one constant `q`.

**The time of the failed attempts is paid, not assumed.** The stepped machine `padSM` runs the
test once per step, on its present pad; the host machine of `CountKSat.exists_tmW` charges each
step with a polynomial of the size of the largest state of the run, and there are `e₁ + 1`
steps. The largest state holds the pad of length `2 ^ e₁` or the result, so the sum over the
failed attempts `e < e₁` is at most `(e₁ + 1)` times a polynomial of `|x| + 2 ^ e₁`, and
`e₁ + 1 ≤ 2 ^ e₁`: no geometric sum is even needed, and no hypothesis on the running time
of anything but `ok` and `A` (their certificates) is used.

**Inputs without an accepted pad.** The stepped machine then never reaches a result; the
statement says nothing about such inputs (the machine does not halt on them).
-/

namespace Groundwork

open Turing PaddedDescent

/-- The stepped machine of the padded search: the state is the input with the present pad, or
the result. One step either returns `A` of the input and the present pad, if the test `ok`
accepts them, or doubles the pad. -/
@[blueprint "uni:pad-search-machine"
  (statement := /-- The \emph{padded search machine} of a test $\mathrm{ok}$ and a function
    $A$ is the stepped computation whose states are pairs (input $x$, pad) or results: it starts
    with the pad of length $1$; in each step, if $\mathrm{ok}(x,\mathrm{pad})$ holds it returns
    $A(x,\mathrm{pad})$ (a word of bits) as its result, and otherwise it doubles the pad. -/)]
def padSM (ok : List Bool × List Unit → Bool) (A : List Bool × List Unit → List Bool) :
    Stepped (List Bool) (List Bool) where
  σ := (List Bool × List Unit) ⊕ List Bool
  init x := .inl (x, [()])
  step s := s.elim (fun p => bif ok p then .inr (A p) else .inl (p.1, p.2 ++ p.2))
    fun w => .inr w
  out s := s.elim (fun _ => none) fun w => some w

variable {ok : List Bool × List Unit → Bool} {A : List Bool × List Unit → List Bool}

/-- Every part of the padded search machine is polynomial-time if `ok` and `A` are. -/
@[instance_reducible] def padSM_isPolyT (hok : PolyT ok) (hA : PolyT A) :
    IsPolyT (padSM ok A) where
  enc := (inferInstance : Enc ((List Bool × List Unit) ⊕ List Bool))
  carried := (inferInstance : Carried ((List Bool × List Unit) ⊕ List Bool))
  init := (by fun_prop : PolyT fun x : List Bool =>
    (.inl (x, [()]) : (List Bool × List Unit) ⊕ List Bool))
  step := (by fun_prop : PolyT fun s : (List Bool × List Unit) ⊕ List Bool =>
    s.elim (fun p => bif ok p then (.inr (A p) : (List Bool × List Unit) ⊕ List Bool)
      else .inl (p.1, p.2 ++ p.2)) fun w => .inr w)
  out := (by fun_prop : PolyT fun s : (List Bool × List Unit) ⊕ List Bool =>
    s.elim (fun _ => none) fun w => some w)

/-- From the pad of length `2 ^ k`, `k ≤ e₁`, where `e₁` is the least accepted exponent: the
remaining failed attempts and the last step. -/
theorem padSM_reaches (x : List Bool) (e₁ : ℕ) (hok : ok (x, pad e₁) = true)
    (hmin : ∀ e' < e₁, ok (x, pad e') = false) : ∀ (d k : ℕ), k + d = e₁ →
    (padSM ok A).Reaches (2 * x.length + 2 * 2 ^ e₁ + 2 * (A (x, pad e₁)).length + 3)
      (A (x, pad e₁)) (.inl (x, pad k)) (d + 1)
  | 0, k, h => by
    obtain rfl : k = e₁ := by omega
    refine .step rfl ?_ ?_
    · change size x + size (pad k) + 1 ≤ _
      rw [size_bools, size_pad]; omega
    · have hs : (padSM ok A).step (.inl (x, pad k)) = .inr (A (x, pad k)) := by
        simp [padSM, hok]
      rw [hs]
      refine .halt rfl ?_
      change size (A (x, pad k)) + 1 ≤ _
      rw [size_bools]; omega
  | d + 1, k, h => by
    refine .step rfl ?_ ?_
    · change size x + size (pad k) + 1 ≤ _
      have : 2 ^ k ≤ 2 ^ e₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [size_bools, size_pad]; omega
    · have hs : (padSM ok A).step (.inl (x, pad k)) = .inl (x, pad (k + 1)) := by
        simp [padSM, hmin k (by omega), pad_append]
      rw [hs]
      exact padSM_reaches x e₁ hok hmin d (k + 1) (by omega)

/-- The padded search machine ends after `e₁ + 1` steps with `A (x, pad of length 2 ^ e₁)`, for
the least accepted exponent `e₁`; its states have size at most
`2 |x| + 2 · 2 ^ e₁ + 2 |A (…)| + 3`. -/
theorem padSM_runs (x : List Bool) (e₁ : ℕ) (hok : ok (x, pad e₁) = true)
    (hmin : ∀ e' < e₁, ok (x, pad e') = false) :
    (padSM ok A).Runs x (e₁ + 1)
      (2 * x.length + 2 * 2 ^ e₁ + 2 * (A (x, pad e₁)).length + 3) (A (x, pad e₁)) :=
  padSM_reaches x e₁ hok hmin e₁ 0 (by omega)

/-- **The padded search.** Let `ok` (from a bit string and a list of units to a bit) and `A`
(from a bit string and a list of units to bit strings) be polynomial-time. There are a Turing
machine `N` of Mathlib with finite alphabets and a number `q` such that for every bit string
`x` and every exponent `e` with `ok (x, pad of length 2 ^ e)`: there is a least such exponent
`e₁ ≤ e`, and the machine started on `x` halts with the output `A (x, pad of length 2 ^ e₁)`
within `q (|x| + 2 ^ e₁ + 1) ^ q` steps. The steps of the failed attempts are counted. -/
@[blueprint "uni:exists-tm-padded-search"
  (statement := /-- Let $\mathrm{ok}$ map pairs (word of bits, list of units) to bits and let
    $A$ map such pairs to words of bits, both computed in polynomial time in the sense of the
    certificates (`PolyT`). Then there are a multi-stack Turing machine $N$ of Mathlib
    (`Turing.FinTM2`) with finite alphabets and a constant $q$ such that for every word $x$ and
    every $e$ with $\mathrm{ok}(x,1^{2^e})$ there is a least $e_1\le e$ with
    $\mathrm{ok}(x,1^{2^{e_1}})$, and $N$, started on $x$, halts with $A(x,1^{2^{e_1}})$ on its
    output stack after at most $q\,(|x|+2^{e_1}+1)^q$ steps. The machine tries the pads of
    length $1,2,4,\dots$ in turn; the steps of the failed attempts are included in the
    bound. -/)]
theorem exists_tm_padded_search (hok : PolyT ok) (hA : PolyT A) :
    ∃ (N : TM2ComputableAux Bool Bool) (q : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (x : List Bool) (e : ℕ), ok (x, pad e) = true →
        ∃ e₁ ≤ e, ok (x, pad e₁) = true ∧ (∀ e' < e₁, ok (x, pad e') = false) ∧
          Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
            (some ((A (x, pad e₁)).map N.outputAlphabet.invFun))
            (q * (x.length + 2 ^ e₁ + 1) ^ q)) := by
  /- Step 1: the host machine of the search machine (`exists_tmW`). -/
  have := padSM_isPolyT hok hA
  obtain ⟨N, q, hfin, hN⟩ := CountKSat.exists_tmW (padSM ok A)
  /- Step 2: the length of the result is polynomial in the length of the padded input, so the
  bound of the host is a polynomial in `|x| + 2 ^ e₁`. -/
  obtain ⟨-, t, pT, mT, -, hlen⟩ := hA.elim
  have pN : PB fun n => n + 1 := PB.id'.add (PB.const 1)
  have pB : PB fun n => q * (2 * (n + 1)) * (4 * (n + 1) + 2 * t (6 * (n + 1))) ^ q :=
    ((PB.const q).mul ((PB.const 2).mul pN)).mul
      ((((PB.const 4).mul pN).add ((PB.const 2).mul (pT.comp ((PB.const 6).mul pN)))).pow q)
  obtain ⟨c, hc⟩ := pB
  refine ⟨N, c, hfin, fun x e he => ?_⟩
  /- Step 3: the least accepted exponent. -/
  have hex : ∃ e', ok (x, pad e') = true := ⟨e, he⟩
  classical
  refine ⟨Nat.find hex, Nat.find_min' hex he, Nat.find_spec hex, fun e' he' => ?_, ?_⟩
  · simpa using Nat.find_min hex he'
  /- Step 4: the run of the search machine, and the arithmetic. -/
  obtain ⟨ev⟩ := hN x _ _ _ (padSM_runs (A := A) x (Nat.find hex) (Nat.find_spec hex)
    fun e' he' => by simpa using Nat.find_min hex he')
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = Nat.find hex := ⟨_, rfl⟩
  rw [← he₁] at ev ⊢
  have h0 : e₁ < 2 ^ e₁ := Nat.lt_two_pow_self
  have hw : (A (x, pad e₁)).length ≤ t (6 * (x.length + 2 ^ e₁ + 1)) := by
    have h1 := hlen (x, pad e₁)
    rw [len_bools, len_pair, len_bools, len_units, length_pad] at h1
    have h2 : 3 * x.length + 2 + (4 * 2 ^ e₁ + 2) + 2 ≤ 6 * (x.length + 2 ^ e₁ + 1) := by
      omega
    have h3 := mT h2
    omega
  have h4 := hc (x.length + 2 ^ e₁)
  dsimp only at h4
  exact ⟨⟨ev.toEvalsTo, ev.steps_le_m.trans (le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) q)) h4)⟩⟩

end Groundwork
