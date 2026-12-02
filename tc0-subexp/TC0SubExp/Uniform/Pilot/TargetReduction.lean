import TC0SubExp.Uniform.Pilot.Target
import TC0SubExp.ToTuring.Machine.PadWord

/-!
# From a generator to the machine clause of the uniformity theorem (stage U1a, part D)

`UniformMainTheorem` (`TC0SubExp/Uniform/Defs.lean`) asks for one machine of Mathlib and for a
bound on its number of steps. This file reduces it to statements about **functions on words**:

* `uniformMainTheorem_of_padded` (the form that the construction will use): let
  `e : List Bool → ℕ` and `A : List Bool × List Unit → List Bool` have certificates of
  polynomial time (`Groundwork.PolyT`, the predicate of the bridge to Mathlib's machines), and
  let `A`, applied to the word of an unsatisfiable CNF `F` and to a pad of `2 ^ e` units, be the
  word of a refutation of `F` of depth at most `4546`, where `2 ^ e` is below the two bounds of
  the theorem (with any constants). Then `UniformMainTheorem` holds. The machine is that of
  `Groundwork.exists_tm_padded_word`; nothing else of the bridge is used, and no size bound on
  the refutation is assumed: a certificate of polynomial time bounds the length of the output.
* `uniformMainTheorem_of_gen`: the same from the generator form of the design note
  (`UniformMainTheoremGen`: a function computed by a machine in time polynomial in the lengths
  of the input and of the output, whose output word satisfies the two bounds).

Both rest on one inequality, `steps_le_bound`: a polynomial of (a quantity that is quadratic in
`|F| + 2`) + (a quantity below a bound `2 ^ (c E) (|F| + 2) ^ c`) is below a bound of the same
form with the constant `q (c + 6)`.

What is **not** here: the functions `e` and `A` themselves (the generator of the refutation
composed with a parser of the input word and the printer of the output word); see
`TargetBridge.lean` for the printer.
-/

namespace TC0SubExp

namespace Uniform

open Turing

/-! ### The inequality -/

/-- **A polynomial of the two bounds is a bound of the same form.** If `a ≤ 4 L ^ 2` and
`b ≤ 2 ^ (c E) L ^ c` with `L ≥ 2` and `E ≥ 0`, then
`q (a + b + 1) ^ q ≤ 2 ^ (q (c + 6) E) L ^ (q (c + 6))`. -/
@[blueprint "uni:steps-le-bound"
  (statement := /-- Let $L\ge2$ and $E\ge0$ be real numbers and $q,c,a,b$ natural numbers with
    $a\le4L^2$ and $b\le2^{cE}L^c$. Then
    $q\,(a+b+1)^q\le2^{q(c+6)E}\,L^{q(c+6)}$. (Applied with $L=|F|+2$, $a$ the length of the
    input word, $b$ the length of the pad or of the output word, and $E$ the exponent of one of
    the two bounds of the main theorem.) -/)]
theorem steps_le_bound {q c a b : ℕ} {E L : ℝ} (hE : 0 ≤ E) (hL : 2 ≤ L)
    (ha : (a : ℝ) ≤ 4 * L ^ 2) (hb : (b : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * E) * L ^ c) :
    ((q * (a + b + 1) ^ q : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((q * (c + 6) : ℕ) : ℝ) * E) * L ^ (q * (c + 6)) := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * E) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg c) hE)
  have hP0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * E) := by linarith
  /- Step 1: `a + b + 1 ≤ 2 ^ (c E) L ^ (c + 5)`. -/
  have h1 : (a : ℝ) + b + 1 ≤ (2 : ℝ) ^ ((c : ℝ) * E) * L ^ (c + 5) := by
    have hu : 1 ≤ (2 : ℝ) ^ ((c : ℝ) * E) * L ^ c := one_le_mul_of_one_le_of_one_le hP1
      (one_le_pow₀ hL1)
    have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
    have hL3 : (8 : ℝ) ≤ L ^ 3 := by nlinarith
    obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (2 : ℝ) ^ ((c : ℝ) * E) * L ^ c := ⟨_, rfl⟩
    obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = L ^ 2 := ⟨_, rfl⟩
    rw [← hu'] at hu hb
    rw [← hw'] at hL2 ha
    have h8 : (a : ℝ) + b + 1 ≤ u * (w * 8) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 hL2)]
    calc (a : ℝ) + b + 1 ≤ u * (w * 8) := h8
      _ ≤ u * (w * L ^ 3) := by gcongr
      _ = (2 : ℝ) ^ ((c : ℝ) * E) * L ^ (c + 5) := by rw [hu', hw']; ring
  /- Step 2: the `q`-th power, and `q ≤ 2 ^ q ≤ L ^ q`. -/
  have h2 : ((a : ℝ) + b + 1) ^ q ≤ ((2 : ℝ) ^ ((c : ℝ) * E)) ^ q * L ^ ((c + 5) * q) := by
    calc ((a : ℝ) + b + 1) ^ q ≤ ((2 : ℝ) ^ ((c : ℝ) * E) * L ^ (c + 5)) ^ q :=
          pow_le_pow_left₀ (by positivity) h1 q
      _ = ((2 : ℝ) ^ ((c : ℝ) * E)) ^ q * L ^ ((c + 5) * q) := by rw [mul_pow, ← pow_mul]
  have h3 : (q : ℝ) ≤ L ^ q := by
    calc (q : ℝ) ≤ 2 ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
      _ ≤ L ^ q := pow_le_pow_left₀ (by norm_num) hL q
  /- Step 3: the power of two. -/
  have h5 : ((2 : ℝ) ^ ((c : ℝ) * E)) ^ q ≤ (2 : ℝ) ^ (((q * (c + 6) : ℕ) : ℝ) * E) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hE]
  calc ((q * (a + b + 1) ^ q : ℕ) : ℝ) = (q : ℝ) * ((a : ℝ) + b + 1) ^ q := by push_cast; ring
    _ ≤ L ^ q * (((2 : ℝ) ^ ((c : ℝ) * E)) ^ q * L ^ ((c + 5) * q)) :=
        mul_le_mul h3 h2 (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ ((c : ℝ) * E)) ^ q * L ^ (q * (c + 6)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

section Bounds

variable {n : ℕ} (F : CNF n)

theorem two_le_encLength_add_two : (2 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
  have : (0 : ℝ) ≤ (F.encLength : ℝ) := Nat.cast_nonneg _
  linarith

theorem length_encCNF_le_real :
    ((encCNF F).length : ℝ) ≤ 4 * ((F.encLength : ℝ) + 2) ^ 2 := by
  have h := length_encCNF_le F
  exact_mod_cast h

/-- The inequality for the first bound: `q (|x| + b + 1) ^ q ≤ sizeBound (q (C₀ + 6)) F` if
`b ≤ sizeBound C₀ F`, where `x` is the input word of `F`. -/
theorem steps_le_sizeBound {q C₀ b : ℕ} (hb : (b : ℝ) ≤ sizeBound C₀ F) :
    ((q * ((encCNF F).length + b + 1) ^ q : ℕ) : ℝ) ≤ sizeBound (q * (C₀ + 6)) F :=
  steps_le_bound (sparseExponent_nonneg _) (two_le_encLength_add_two F)
    (length_encCNF_le_real F) hb

/-- The inequality for the second bound. -/
theorem steps_le_widthBound {q b k : ℕ} {C : ℕ → ℕ} (hb : (b : ℝ) ≤ widthBound C k F) :
    ((q * ((encCNF F).length + b + 1) ^ q : ℕ) : ℝ) ≤
      widthBound (fun k => q * (C k + 6)) k F :=
  steps_le_bound (g_nonneg k n) (two_le_encLength_add_two F) (length_encCNF_le_real F) hb

end Bounds

/-! ### The padded form -/

/-- **From a certified function of the input word and a pad to the uniformity theorem.** Let
`e` (the exponent of the pad) and `A` have certificates of polynomial time, and let there be
constants `C₀`, `C` such that for every unsatisfiable CNF `F`, with `x` the input word of `F`:
`A (x, pad of 2 ^ e x units)` is the output word of a refutation of `F` of depth at most `4546`,
and `2 ^ e x` satisfies both bounds. Then `UniformMainTheorem` holds, with the constants
`q (C₀ + 6)` and `q (C k + 6)` for the constant `q` of the machine. -/
@[blueprint "uni:main-of-padded"
  (statement := /-- Let $e$ map words of bits to numbers and $A$ map pairs (word of bits, list
    of units) to words of bits, both with certificates of polynomial time (`PolyT`, the
    predicate of the bridge to Mathlib's machines). Assume that there are $C_0$ and
    $C\colon\mathbb N\to\mathbb N$ such that for every unsatisfiable CNF $F$ with input word
    $x$ there is a PTK refutation $\pi$ of $F$ of depth at most $4546$ with
    $A(x,1^{2^{e(x)}})$ equal to the output word of $\pi$,
    $2^{e(x)}\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ and
    $2^{e(x)}\le2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ for every $k$ that bounds the width of $F$.
    Then the uniformity theorem (machine form) holds. No bound on the size of $\pi$ is
    assumed. -/)]
theorem uniformMainTheorem_of_padded {e : List Bool → ℕ}
    {A : List Bool × List Unit → List Bool} (he : Groundwork.PolyT e) (hA : Groundwork.PolyT A)
    (C₀ : ℕ) (C : ℕ → ℕ)
    (h : ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable → ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
      A (encCNF F, PaddedDescent.pad (e (encCNF F))) = encProof π.lines ∧
      ((2 ^ e (encCNF F) : ℕ) : ℝ) ≤ sizeBound C₀ F ∧
      ∀ k : ℕ, F.width ≤ k → ((2 ^ e (encCNF F) : ℕ) : ℝ) ≤ widthBound C k F) :
    UniformMainTheorem := by
  /- Step 1: the machine of the padded form of the bridge. -/
  obtain ⟨N, q, hfin, hN⟩ := Groundwork.exists_tm_padded_word he hA
  refine ⟨N, q * (C₀ + 6), fun k => q * (C k + 6), hfin, fun n F hF => ?_⟩
  obtain ⟨π, hd, hout, hs, hw⟩ := h n F hF
  /- Step 2: its run on the input word, and the two bounds on the number of steps. -/
  refine ⟨π, q * ((encCNF F).length + 2 ^ e (encCNF F) + 1) ^ q, hd, ?_,
    steps_le_sizeBound F hs, fun k hk => steps_le_widthBound F (hw k hk)⟩
  have hrun := hN (encCNF F)
  rw [hout] at hrun
  exact hrun

/-! ### The generator form -/

/-- `f` is computed by one machine with finite alphabets within `c (|x| + |f x| + 1) ^ c`
steps: time polynomial in the lengths of the input **and of the output**. -/
@[blueprint "uni:output-poly-time"
  (statement := /-- A function $f$ on words of bits is computed \emph{in time polynomial in
    input and output} if there are a multi-stack Turing machine $M$ of Mathlib with finite
    alphabets and a constant $c$ such that for every word $x$ the machine outputs $f(x)$ on $x$
    within $c\,(|x|+|f(x)|+1)^c$ steps. -/)]
def OutputPolyTime (f : List Bool → List Bool) : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (c : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ x : List Bool, OutputsWithin M x (f x) (c * (x.length + (f x).length + 1) ^ c)

/-- **The generator form of the uniformity theorem**: a function on words, computed in time
polynomial in input and output, sends the word of every unsatisfiable CNF to the word of a
refutation of depth at most `4546` whose **word** satisfies the two bounds. -/
@[blueprint "uni:main-theorem-gen"
  (statement := /-- \emph{Generator form.} There are a function $\mathrm{gen}$ on words of
    bits, computed in time polynomial in input and output, a constant $C_0$ and a function $C$
    such that for every unsatisfiable CNF $F$ with input word $x$ there is a PTK refutation
    $\pi$ of $F$ of depth at most $4546$ whose output word is $\mathrm{gen}(x)$ and has length
    at most $2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ and at most
    $2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ for every $k$ that bounds the width of $F$. -/)]
def UniformMainTheoremGen : Prop :=
  ∃ gen : List Bool → List Bool, OutputPolyTime gen ∧ ∃ (C₀ : ℕ) (C : ℕ → ℕ),
    ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧ gen (encCNF F) = encProof π.lines ∧
        ((encProof π.lines).length : ℝ) ≤ sizeBound C₀ F ∧
        ∀ k : ℕ, F.width ≤ k → ((encProof π.lines).length : ℝ) ≤ widthBound C k F

/-- The generator form implies the machine form. -/
@[blueprint "uni:main-of-gen"
  (statement := /-- The generator form of the uniformity theorem implies its machine form,
    with the constants $c\,(C_0+6)$ and $c\,(C(k)+6)$ for the constant $c$ of the machine. -/)]
theorem uniformMainTheorem_of_gen (h : UniformMainTheoremGen) : UniformMainTheorem := by
  obtain ⟨gen, ⟨M, c, hfin, hM⟩, C₀, C, h⟩ := h
  refine ⟨M, c * (C₀ + 6), fun k => c * (C k + 6), hfin, fun n F hF => ?_⟩
  obtain ⟨π, hd, hout, hs, hw⟩ := h n F hF
  refine ⟨π, c * ((encCNF F).length + (encProof π.lines).length + 1) ^ c, hd, ?_,
    steps_le_sizeBound F hs, fun k hk => steps_le_widthBound F (hw k hk)⟩
  have hrun := hM (encCNF F)
  rw [hout] at hrun
  exact hrun

end Uniform

end TC0SubExp
