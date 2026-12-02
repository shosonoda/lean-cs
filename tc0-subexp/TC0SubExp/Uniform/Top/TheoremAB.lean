import TC0SubExp.Uniform.Top.Final
import TC0SubExp.Uniform.Pilot.TargetSanity
import TC0SubExp.Main.GLittleO

/-!
# The uniform theorems in the form of the paper: Theorem A and Theorem B

`uniformMainTheorem` (`Top/Final.lean`) bounds the number of steps of one machine that writes a
refutation of every unsatisfiable CNF. This file restates it in the two forms in which the
paper announces it, with the size of the written refutation beside the time.

* `uniformMainTheorem_sized`: the machine of `uniformMainTheorem`, with both bounds for the
  number of steps **and** for the size of the refutation that it writes (the size is at most
  the length of the output word, which is at most the length of the input word plus a constant
  number of symbols per step: `length_le_of_outputsWithin`, `size_le_length_encProof`).
* `uniformTheorem_arbitrary` (**Theorem A**, arbitrary CNFs): depth at most `4546`, time and
  size at most `2 ^ (C · M / log₂ log₂ (M + 4)) · (|F| + 2) ^ C`, where `M` is the number of
  literal occurrences. No bound on the width or on the occurrences.
* `uniformTheorem_fixedWidth` (**Theorem B**, fixed width): one machine for all `k`; for every
  `k` a constant `C` and a function `f = o(n)` such that for CNFs of width at most `k` on `n`
  declared variables the time and the size are at most `2 ^ f(n) · (|F| + 2) ^ C`. Here
  `f(n) = C · g_k(n)` and `g_k(n) = o(n)` is `g_isLittleO`.

All three are in the promise form: they speak of unsatisfiable CNFs only. The machine is a
multi-stack machine of Mathlib with finite alphabets; a refutation is a `PTK` refutation (the
threshold sequent calculus of the library), its depth counts every connective and its size
every symbol occurrence; `|F| = F.encLength` is the number of declared variables plus the
number of clauses plus the number of literal occurrences (the input word has between `|F| + 1`
and `(|F| + 2) ^ 2` tokens of four bits).
-/

namespace TC0SubExp.Uniform

open Turing Filter Asymptotics

/-- The bound `2 ^ (c E) L ^ c` is nondecreasing in the constant `c`. -/
@[blueprint "uni:ab-bound-mono"
  (statement := /-- For reals $E\ge0$, $L\ge1$ and naturals $c\le c'$:
    $2^{cE}L^{c}\le2^{c'E}L^{c'}$. -/)]
theorem bound_mono_const {c c' : ℕ} {E L : ℝ} (hE : 0 ≤ E) (hL : 1 ≤ L) (h : c ≤ c') :
    (2 : ℝ) ^ ((c : ℝ) * E) * L ^ c ≤ (2 : ℝ) ^ ((c' : ℝ) * E) * L ^ c' := by
  have hc : (c : ℝ) ≤ (c' : ℝ) := by exact_mod_cast h
  have h1 : (2 : ℝ) ^ ((c : ℝ) * E) ≤ (2 : ℝ) ^ ((c' : ℝ) * E) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hc hE)
  have h2 : L ^ c ≤ L ^ c' := pow_le_pow_right₀ hL h
  exact mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (Real.rpow_nonneg (by norm_num) _)

/-- **The uniformity theorem with the size of the written refutation.** The machine of
`uniformMainTheorem`: the number of steps and the size of the refutation that it writes satisfy
both bounds, with the same constants. -/
@[blueprint "uni:main-sized"
  (statement := /-- \emph{Uniform construction, time and size.} There are a multi-stack Turing
    machine $M$ of Mathlib with finite alphabets, a constant $C_0$ and a function
    $C\colon\mathbb N\to\mathbb N$ such that for every unsatisfiable CNF $F$ on $n$ declared
    variables there are a PTK refutation $\pi$ of $F$ of depth at most $4546$ and a number $t$
    such that $M$, started on the input word of $F$, halts after at most $t$ steps with the
    output word of $\pi$, and both $t$ and the size $|\pi|$ are at most
    $2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ ($m$ the number of literal occurrences) and at
    most $2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ for every $k$ that bounds the width of $F$. -/)]
theorem uniformMainTheorem_sized :
    ∃ (M : TM2ComputableAux Bool Bool) (C₀ : ℕ) (C : ℕ → ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
        ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
          OutputsWithin M (encCNF F) (encProof π.lines) t ∧
          (t : ℝ) ≤ sizeBound C₀ F ∧ (π.size : ℝ) ≤ sizeBound C₀ F ∧
          ∀ k : ℕ, F.width ≤ k →
            (t : ℝ) ≤ widthBound C k F ∧ (π.size : ℝ) ≤ widthBound C k F := by
  obtain ⟨M, C₀, C, hfin, hM⟩ := uniformMainTheorem
  refine ⟨M, C₀ + tmPushBound M.tm + 4, fun k => C k + tmPushBound M.tm + 4, hfin,
    fun n F hF => ?_⟩
  obtain ⟨π, t, hd, hrun, hs, hw⟩ := hM n F hF
  /- Step 1: the size of the refutation is at most the length of the output word, which is at
  most the length of the input word plus `K` symbols per step. -/
  have h1 := length_le_of_outputsWithin M hrun
  have h2 := size_le_length_encProof π.lines
  have h3 : π.size ≤ (encCNF F).length + tmPushBound M.tm * t := by
    change PTK.Derivation.size π.lines ≤ _
    omega
  have hL : (1 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    have := two_le_encLength_add_two F
    linarith
  /- Step 2: the four bounds, with the constants enlarged by `K + 4`. -/
  refine ⟨π, t, hd, hrun, ?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · exact hs.trans (bound_mono_const (sparseExponent_nonneg _) hL (by omega))
  · rw [sizeBound]
    exact size_le_bound (sparseExponent_nonneg _) (two_le_encLength_add_two F)
      (length_encCNF_le_real F) hs h3
  · exact (hw k hk).trans (bound_mono_const (g_nonneg k n) hL (by dsimp only; omega))
  · rw [widthBound]
    exact size_le_bound (g_nonneg k n) (two_le_encLength_add_two F)
      (length_encCNF_le_real F) (hw k hk) h3

/-- **Theorem A (arbitrary CNFs).** One machine writes, for every unsatisfiable CNF `F`, a PTK
refutation of depth at most `4546`; the number of steps and the size of the refutation are at
most `2 ^ (C · M / log₂ log₂ (M + 4)) · (|F| + 2) ^ C`, where `M = F.numLits` is the number of
literal occurrences. There is no hypothesis on the width of the clauses or on the number of
occurrences of a variable. -/
@[blueprint "uni:theorem-a"
  (statement := /-- \emph{Theorem A (arbitrary CNFs).} There are a multi-stack Turing machine
    $M$ of Mathlib with finite alphabets and a constant $C$ such that for every unsatisfiable
    CNF $F=C_1\wedge\dots\wedge C_m$, with $L:=\sum_i|C_i|$ literal occurrences, there are a PTK
    refutation $\pi$ of $F$ of depth at most $4546$ and a number $t$ such that $M$, started on
    the input word of $F$, halts after at most $t$ steps with the output word of $\pi$, and
    \[ t\le2^{C\,L/\log_2\log_2(L+4)}(|F|+2)^{C},\qquad
       |\pi|\le2^{C\,L/\log_2\log_2(L+4)}(|F|+2)^{C}. \]
    No bound on the width of the clauses or on the occurrences of the variables is assumed.
    Nothing is claimed for satisfiable formulas. -/)]
theorem uniformTheorem_arbitrary :
    ∃ (M : TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
        ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
          OutputsWithin M (encCNF F) (encProof π.lines) t ∧
          (t : ℝ) ≤
            (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C ∧
          (π.size : ℝ) ≤
            (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C := by
  obtain ⟨M, C₀, C, hfin, hM⟩ := uniformMainTheorem_sized
  refine ⟨M, C₀, hfin, fun n F hF => ?_⟩
  obtain ⟨π, t, hd, hrun, ht, hs, -⟩ := hM n F hF
  exact ⟨π, t, hd, hrun, ht, hs⟩

/-- **Theorem B (fixed width).** One machine, the same for all `k`; for every width bound `k`
there are a constant `C` and a function `f` with `f(n) = o(n)` such that for every unsatisfiable
CNF `F` of width at most `k` on `n` declared variables the machine writes a PTK refutation of
depth at most `4546`, and the number of steps and the size of the refutation are at most
`2 ^ f(n) · (|F| + 2) ^ C`. (`f(n) = C · g_k(n)`.) There is no hypothesis on the number of
clauses or on the number of occurrences of a variable. -/
@[blueprint "uni:theorem-b"
  (statement := /-- \emph{Theorem B (fixed width).} There is a multi-stack Turing machine $M$
    of Mathlib with finite alphabets such that for every $k\ge0$ there are a constant $C$ and a
    function $f\colon\mathbb N\to\mathbb R$ with $f(n)=o(n)$ as $n\to\infty$ with the following
    property. For every unsatisfiable CNF $F$ on $n$ declared variables in which every clause
    has at most $k$ literals there are a PTK refutation $\pi$ of $F$ of depth at most $4546$
    and a number $t$ such that $M$, started on the input word of $F$, halts after at most $t$
    steps with the output word of $\pi$, and
    \[ t\le2^{f(n)}(|F|+2)^{C},\qquad|\pi|\le2^{f(n)}(|F|+2)^{C}. \]
    The machine and the depth do not depend on $k$; $C$ and $f$ depend on $k$ only
    ($f(n)=C\,g_k(n)$). No bound on the number of clauses or on the occurrences of the
    variables is assumed. Nothing is claimed for satisfiable formulas. -/)]
theorem uniformTheorem_fixedWidth :
    ∃ M : TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ k : ℕ, ∃ (C : ℕ) (f : ℕ → ℝ), f =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
        ∀ (n : ℕ) (F : CNF n), F.width ≤ k → ¬ F.Satisfiable →
          ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
            OutputsWithin M (encCNF F) (encProof π.lines) t ∧
            (t : ℝ) ≤ (2 : ℝ) ^ f n * ((F.encLength : ℝ) + 2) ^ C ∧
            (π.size : ℝ) ≤ (2 : ℝ) ^ f n * ((F.encLength : ℝ) + 2) ^ C := by
  obtain ⟨M, _, C, hfin, hM⟩ := uniformMainTheorem_sized
  refine ⟨M, hfin, fun k => ⟨C k, fun n => (C k : ℝ) * g k n,
    (g_isLittleO k).const_mul_left (C k : ℝ), fun n F hk hF => ?_⟩⟩
  obtain ⟨π, t, hd, hrun, -, -, hw⟩ := hM n F hF
  exact ⟨π, t, hd, hrun, (hw k hk).1, (hw k hk).2⟩

end TC0SubExp.Uniform
