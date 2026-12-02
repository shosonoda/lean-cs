import TC0SubExp.Uniform.Pilot.TargetReduction

/-!
# Sanity check of the statement: the uniformity theorem implies the existence theorem

(Stage U1a, part D.) `UniformMainTheorem` (`TC0SubExp/Uniform/Defs.lean`) bounds the number of
steps of a machine that writes the word of a refutation. This file proves that it implies the
statement of the existence theorem `mainTheorem_strong_depth` (one refutation of depth at most
`4546` with both size bounds), with other constants: `mainTheorem_of_uniform`. So the frozen
statement is at least as strong as the theorem of the library; in particular its bounds and its
output encoding cannot be vacuous.

The argument: a machine of Mathlib pushes a bounded number of symbols per step (`pushes`, the
largest number of `push` instructions on a path through a statement; `tmPushBound`, its maximum
over the finitely many labels), so the output word has length at most
`|input| + K · (number of steps)` (`length_le_of_outputsWithin`); the output word has four bits
for every symbol of the refutation (`size_le_length_encProof`); the input word is at most
quadratic in `|F|` (`length_encCNF_le`).
-/

namespace TC0SubExp

namespace Uniform

open Turing

/-! ### A machine pushes a bounded number of symbols per step -/

section Pushes

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- The largest number of symbols that a statement pushes (over all its branches). -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

/-- The largest number of symbols that a machine pushes in one step. -/
def pushBound (M : Λ → TM2.Stmt Γ Λ σ) [Fintype Λ] : ℕ :=
  Finset.univ.sup fun l => pushes (M l)

variable [DecidableEq K]

theorem length_stepAux_le : ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K),
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q
  | .push k' f q, v, S, k => by
    have h := length_stepAux_le q v (Function.update S k' (f v :: S k')) k
    rw [TM2.stepAux, pushes]
    refine h.trans ?_
    by_cases hk : k = k'
    · subst hk
      rw [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne hk]
      omega
  | .peek k' f q, v, S, k => by
    rw [TM2.stepAux, pushes]
    exact length_stepAux_le q _ S k
  | .pop k' f q, v, S, k => by
    have h := length_stepAux_le q (f v (S k').head?) (Function.update S k' (S k').tail) k
    rw [TM2.stepAux, pushes]
    refine h.trans ?_
    by_cases hk : k = k'
    · subst hk
      rw [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne hk]
  | .load a q, v, S, k => by
    rw [TM2.stepAux, pushes]
    exact length_stepAux_le q _ S k
  | .branch f q₁ q₂, v, S, k => by
    have h₁ := length_stepAux_le q₁ v S k
    have h₂ := length_stepAux_le q₂ v S k
    rw [TM2.stepAux, pushes]
    cases f v
    · exact h₂.trans (by omega)
    · exact h₁.trans (by omega)
  | .goto f, v, S, k => by simp [TM2.stepAux, pushes]
  | .halt, v, S, k => by simp [TM2.stepAux, pushes]

variable (M : Λ → TM2.Stmt Γ Λ σ) [Fintype Λ]

theorem length_step_le {c c' : TM2.Cfg Γ Λ σ} (h : TM2.step M c = some c') (k : K) :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact (length_stepAux_le (M l) v S k).trans (Nat.add_le_add_left
      (Finset.le_sup (f := fun l => pushes (M l)) (Finset.mem_univ l)) _)

omit [Fintype Λ] in
theorem iterate_none (t : ℕ) :
    (flip bind (TM2.step M))^[t] (none : Option (TM2.Cfg Γ Λ σ)) = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ, Function.comp_apply]; exact ih

/-- After `t` steps every stack has grown by at most `pushBound M * t` symbols. -/
theorem length_iterate_le : ∀ (t : ℕ) (c c' : TM2.Cfg Γ Λ σ),
    (flip bind (TM2.step M))^[t] (some c) = some c' →
      ∀ k, (c'.stk k).length ≤ (c.stk k).length + pushBound M * t
  | 0, c, c', h, k => by
    obtain rfl : c = c' := Option.some.inj h
    simp
  | t + 1, c, c', h, k => by
    rw [Function.iterate_succ, Function.comp_apply] at h
    cases hs : TM2.step M c with
    | none =>
      have h0 : flip bind (TM2.step M) (some c) = none := hs
      rw [h0, iterate_none] at h
      cases h
    | some c₁ =>
      have h0 : flip bind (TM2.step M) (some c) = some c₁ := hs
      rw [h0] at h
      have h1 := length_step_le M hs k
      have h2 := length_iterate_le t c₁ c' h k
      rw [Nat.mul_succ]
      omega

end Pushes

/-- The stack `k` of a configuration that holds the word `s` on the stack `k₀` and nothing
elsewhere (the form of `Turing.initList` and `Turing.haltList`). -/
theorem length_stk_le {K : Type} [DecidableEq K] {Γ : K → Type} (k k₀ : K) (s : List (Γ k₀)) :
    (@dite (List (Γ k)) (k = k₀) _ (fun h => by rw [h]; exact s) fun _ => []).length ≤
      s.length := by
  split_ifs with h
  · subst h
    exact le_rfl
  · exact Nat.zero_le _

theorem length_stk_eq {K : Type} [DecidableEq K] {Γ : K → Type} {k k₀ : K} (hk : k = k₀)
    (s : List (Γ k₀)) :
    (@dite (List (Γ k)) (k = k₀) _ (fun h => by rw [h]; exact s) fun _ => []).length =
      s.length := by
  subst hk
  split_ifs with h
  · rfl
  · exact absurd rfl h

/-- The largest number of symbols that a machine of Mathlib pushes in one step. -/
@[blueprint "uni:tm-push-bound"
  (statement := /-- For a multi-stack machine of Mathlib, $K$ is the largest number of push
    instructions on a path through one of its finitely many statements: in one step every
    stack grows by at most $K$ symbols. -/)]
def tmPushBound (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  pushBound tm.m

/-- **The output is at most `K` symbols per step longer than the input.** -/
@[blueprint "uni:length-le-of-outputs-within"
  (statement := /-- If a machine $M$ outputs $y$ on $x$ within $t$ steps, then
    $|y|\le|x|+K\,t$, where $K$ is the largest number of symbols that $M$ pushes in one
    step. -/)]
theorem length_le_of_outputsWithin (M : TM2ComputableAux Bool Bool) {x y : List Bool} {t : ℕ}
    (h : OutputsWithin M x y t) : y.length ≤ x.length + tmPushBound M.tm * t := by
  obtain ⟨⟨⟨steps, hsteps⟩, hle⟩⟩ := h
  let := M.tm.kDecidableEq
  let := M.tm.ΛFin
  have h1 := length_iterate_le M.tm.m steps _ _ hsteps M.tm.k₁
  have h2 : ((haltList M.tm (y.map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
      (y.map M.outputAlphabet.invFun).length := length_stk_eq rfl _
  have h3 : ((initList M.tm (x.map M.inputAlphabet.invFun)).stk M.tm.k₁).length ≤
      (x.map M.inputAlphabet.invFun).length := length_stk_le _ _ _
  rw [List.length_map] at h2 h3
  have h4 : pushBound M.tm.m * steps ≤ tmPushBound M.tm * t := Nat.mul_le_mul_left _ hle
  omega

/-! ### The inequality -/

/-- If `a ≤ 4 L ^ 2`, `t ≤ 2 ^ (c E) L ^ c` and `s ≤ a + K t`, then
`s ≤ 2 ^ ((c + K + 4) E) L ^ (c + K + 4)`. -/
theorem size_le_bound {K c a t s : ℕ} {E L : ℝ} (hE : 0 ≤ E) (hL : 2 ≤ L)
    (ha : (a : ℝ) ≤ 4 * L ^ 2) (ht : (t : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * E) * L ^ c)
    (hs : s ≤ a + K * t) :
    (s : ℝ) ≤ (2 : ℝ) ^ (((c + K + 4 : ℕ) : ℝ) * E) * L ^ (c + K + 4) := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * E) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg c) hE)
  have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hs' : (s : ℝ) ≤ a + K * t := by exact_mod_cast hs
  have hK : (K : ℝ) + 4 ≤ L ^ (K + 2) := by
    have h1 : K + 4 ≤ 2 ^ (K + 2) := by
      have := Nat.lt_two_pow_self (n := K)
      have e : 2 ^ (K + 2) = 4 * 2 ^ K := by ring
      omega
    calc (K : ℝ) + 4 ≤ (2 : ℝ) ^ (K + 2) := by exact_mod_cast h1
      _ ≤ L ^ (K + 2) := pow_le_pow_left₀ (by norm_num) hL _
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (2 : ℝ) ^ ((c : ℝ) * E) * L ^ c := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : ℝ, w = L ^ 2 := ⟨_, rfl⟩
  have hu : 1 ≤ u := by
    rw [hu']
    exact one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hL1)
  have hw : 4 ≤ w := by rw [hw']; nlinarith
  rw [← hu'] at ht
  rw [← hw'] at ha
  have h1 : (s : ℝ) ≤ u * w * (K + 4) := by
    have hKt : (K : ℝ) * t ≤ K * u := mul_le_mul_of_nonneg_left ht hKn
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w) (sub_nonneg.2 hu),
      mul_nonneg (mul_nonneg hKn (by linarith : (0 : ℝ) ≤ u)) (by linarith : (0 : ℝ) ≤ w - 1)]
  calc (s : ℝ) ≤ u * w * (K + 4) := h1
    _ ≤ u * w * L ^ (K + 2) :=
        mul_le_mul_of_nonneg_left hK (mul_nonneg (by linarith) (by linarith))
    _ = (2 : ℝ) ^ ((c : ℝ) * E) * L ^ (c + K + 4) := by rw [hu', hw']; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
      push_cast
      nlinarith [mul_nonneg hKn hE]

/-! ### The corollary -/

/-- **The uniformity theorem implies the existence theorem** (the statement of
`mainTheorem_strong_depth`, with other constants): the refutation that the machine writes has
depth at most `4546` and satisfies both size bounds, with the constants `C₀ + K + 4` and
`C k + K + 4`, where `K` is the number of symbols that the machine pushes per step. -/
@[blueprint "uni:main-of-uniform"
  (statement := /-- \emph{Sanity check of the statement.} The uniformity theorem (machine form)
    implies the existence theorem: there are $C_0$ and $C$ such that every unsatisfiable CNF $F$
    on $n$ declared variables has a PTK refutation $\pi$ of depth at most $4546$ with
    $|\pi|\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ and
    $|\pi|\le2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ for every $k$ that bounds the width of $F$. (The
    machine pushes at most $K$ symbols per step, the output word has four bits per symbol of
    $\pi$, and the input word has at most $4(|F|+2)^2$ bits; the constants grow by $K+4$.) -/)]
theorem mainTheorem_of_uniform (h : UniformMainTheorem) :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k := by
  obtain ⟨M, C₀, C, -, hM⟩ := h
  refine ⟨C₀ + tmPushBound M.tm + 4, fun k => C k + tmPushBound M.tm + 4, fun n F hF => ?_⟩
  obtain ⟨π, t, hd, hrun, hs, hw⟩ := hM n F hF
  have h1 := length_le_of_outputsWithin M hrun
  have h2 := size_le_length_encProof π.lines
  have h3 : π.size ≤ (encCNF F).length + tmPushBound M.tm * t := by
    change PTK.Derivation.size π.lines ≤ _
    omega
  exact ⟨π, hd, size_le_bound (sparseExponent_nonneg _) (two_le_encLength_add_two F)
      (length_encCNF_le_real F) hs h3,
    fun k hk => size_le_bound (g_nonneg k n) (two_le_encLength_add_two F)
      (length_encCNF_le_real F) (hw k hk) h3⟩

end Uniform

end TC0SubExp
