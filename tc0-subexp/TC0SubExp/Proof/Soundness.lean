import TC0SubExp.Defs.PTK

/-!
# Soundness of PTK

Theorem module on the definitions of `TC0SubExp.Defs.PTK`.

* `Formula.eval_subst`: the truth value of a substituted formula (a check of `Formula.subst` and
  of the induction principle `Formula.induction`).
* `PTK.Rule.sound`: every rule instance is sound (if its premises are true under an assignment,
  so is its conclusion).
* `PTK.IsDerivation.sound`, `PTK.Derives.sound`: every line of a derivation from hypotheses that
  are true under `σ` is true under `σ`.
* `PTK.Refutation.not_satisfiable`: a CNF with a PTK refutation is unsatisfiable.
* Basic facts on the judgement `PTK.Derives`: monotonicity in the depth bound, the size bound and
  the hypotheses; "last line" may be replaced by "some line"; a hypothesis is derivable; a rule
  instance whose premises are derivable has a derivable conclusion, with additive size
  (`PTK.Derives.of_rule`).
* Non-vacuity checks (explicit derivations, verified line by line): a refutation of the CNF
  `x ∧ ¬x` (`PTK.unitRefutation`), and derivations of `T_{3,2}(a,b,c) ⟹ T_{3,1}(a,b,c)`,
  `a ∨ b ⟹ b ∨ a` and `a, b ⟹ C_{2,2}(a,b)`. Together they use every rule of the calculus at
  least once.
-/

namespace TC0SubExp

universe u v

open Formula

/-! ### Semantics of substitution -/

@[blueprint "lem:formula-eval-subst"
  (statement := /-- For a substitution $\theta\colon V\to\mathrm{Formula}(W)$, an assignment
    $\sigma$ of $W$ and a formula $A$ over $V$: $\sigma(A\theta)=\sigma_\theta(A)$, where
    $\sigma_\theta(v):=\sigma(\theta(v))$. -/)]
theorem Formula.eval_subst {V : Type u} {W : Type v} (σ : W → Bool) (θ : V → Formula W)
    (A : Formula V) : eval σ (subst θ A) = eval (fun v => eval σ (θ v)) A := by
  /-- Induction on the formula. -/
  induction A with
  | var v => simp
  | neg A ih => simp [ih]
  | thr j As ih =>
    have h : (As.map (subst θ)).countP (eval σ) = As.countP (eval fun v => eval σ (θ v)) := by
      rw [List.countP_map]
      exact List.countP_congr fun A hA => by simp [ih A hA]
    simp [h]

namespace PTK

variable {V : Type u} {hyps hyps' : Set (Sequent V)} {π : Derivation V} {S : Sequent V}

/-! ### Soundness -/

@[blueprint "thm:ptk-rule-sound"
  (statement := /-- Every rule of PTK is sound: if all premises of a rule instance are true under
    an assignment $\sigma$, then so is its conclusion. -/)]
theorem Rule.sound (σ : V → Bool) (r : Rule V) (h : ∀ P ∈ r.premises, P.eval σ = true) :
    r.conclusion.eval σ = true := by
  /-- Case analysis on the rule; a sequent $\Gamma\Rightarrow\Delta$ is true iff the truth of
  all formulas of $\Gamma$ implies the truth of some formula of $\Delta$. -/
  cases r with
  | ax A =>
    simp [Rule.conclusion, Sequent.eval_eq_true_iff]
  | top As =>
    simp [Rule.conclusion, Sequent.eval_eq_true_iff]
  | bot j As hj =>
    /-- $T_{m,j}$ with $j>m$ is false, since at most $m$ arguments are true. -/
    simp [Rule.conclusion, Sequent.eval_eq_true_iff, eval_thr_of_length_lt σ hj]
  | struct Γ Δ Γ' Δ' hΓ hΔ =>
    simp only [Rule.premises, Rule.conclusion, List.mem_singleton, forall_eq,
      Sequent.eval_eq_true_iff] at h ⊢
    intro hΓ'
    obtain ⟨B, hB, hB'⟩ := h fun A hA => hΓ' A (hΓ hA)
    exact ⟨B, hΔ hB, hB'⟩
  | negL A Γ Δ =>
    simp only [Rule.premises, Rule.conclusion, List.mem_singleton, forall_eq,
      Sequent.eval_eq_true_iff, List.forall_mem_cons, List.exists_mem_cons_iff, eval_neg,
      Bool.not_eq_true'] at h ⊢
    rintro ⟨hA, hΓ⟩
    rcases h hΓ with h' | h'
    · rw [hA] at h'
      exact absurd h' (by simp)
    · exact h'
  | negR A Γ Δ =>
    simp only [Rule.premises, Rule.conclusion, List.mem_singleton, forall_eq,
      Sequent.eval_eq_true_iff, List.forall_mem_cons, List.exists_mem_cons_iff, eval_neg,
      Bool.not_eq_true'] at h ⊢
    intro hΓ
    cases hA : eval σ A with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h ⟨hA, hΓ⟩)
  | cut A Γ Δ =>
    have h1 := h (Γ ⟹ A :: Δ) (by simp [Rule.premises])
    have h2 := h (A :: Γ ⟹ Δ) (by simp [Rule.premises])
    simp only [Rule.conclusion, Sequent.eval_eq_true_iff, List.forall_mem_cons,
      List.exists_mem_cons_iff] at h1 h2 ⊢
    intro hΓ
    rcases h1 hΓ with hA | hΔ
    · exact h2 ⟨hA, hΓ⟩
    · exact hΔ
  | andL As Γ Δ =>
    /-- A conjunction $T_{m,m}$ is true iff all its arguments are. -/
    simp only [Rule.premises, Rule.conclusion, List.mem_singleton, forall_eq,
      Sequent.eval_eq_true_iff, List.forall_mem_cons, List.mem_append] at h ⊢
    rintro ⟨hAs, hΓ⟩
    have hall : ∀ A ∈ As, eval σ A = true := by
      have := eval_and σ As
      rw [hAs] at this
      exact List.all_eq_true.1 this.symm
    exact h fun A hA => hA.elim (hall A) (hΓ A)
  | andR As Γ Δ =>
    simp only [Rule.premises, Rule.conclusion, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Sequent.eval_eq_true_iff, List.exists_mem_cons_iff] at h ⊢
    intro hΓ
    by_cases hΔ : ∃ B ∈ Δ, eval σ B = true
    · exact Or.inr hΔ
    · refine Or.inl ?_
      have hall : As.all (eval σ) = true :=
        List.all_eq_true.2 fun A hA => (h A hA hΓ).resolve_right hΔ
      rw [← hall]
      exact eval_and σ As
  | orL As Γ Δ =>
    /-- A disjunction $T_{m,1}$ is true iff one of its arguments is. -/
    simp only [Rule.premises, Rule.conclusion, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Sequent.eval_eq_true_iff, List.forall_mem_cons] at h ⊢
    intro hAs hΓ
    have hany : As.any (eval σ) = true := by
      rw [← hAs]
      exact (eval_or σ As).symm
    obtain ⟨A, hA, hA'⟩ := List.any_eq_true.1 hany
    exact h A hA hA' hΓ
  | orR As Γ Δ =>
    simp only [Rule.premises, Rule.conclusion, List.mem_singleton, forall_eq,
      Sequent.eval_eq_true_iff, List.exists_mem_cons_iff, List.mem_append] at h ⊢
    intro hΓ
    obtain ⟨B, hB | hB, hB'⟩ := h hΓ
    · refine Or.inl ?_
      rw [show eval σ (thr 1 As) = As.any (eval σ) from eval_or σ As]
      exact List.any_eq_true.2 ⟨B, hB, hB'⟩
    · exact Or.inr ⟨B, hB, hB'⟩
  | thrL j q p Γ Δ =>
    /-- If at least $j+1$ of $q,\mathbf p$ are true, then at least $j+1$ of $\mathbf p$ are
    true, or $q$ is true and at least $j$ of $\mathbf p$ are true. -/
    have h1 := h (thr (j + 1) p :: Γ ⟹ Δ) (by simp [Rule.premises])
    have h2 := h (q :: thr j p :: Γ ⟹ Δ) (by simp [Rule.premises])
    simp only [Rule.conclusion, Sequent.eval_eq_true_iff, List.forall_mem_cons, eval_thr,
      decide_eq_true_eq, List.countP_cons] at h1 h2 ⊢
    rintro ⟨hc, hΓ⟩
    cases hq : eval σ q with
    | false =>
      rw [hq] at hc
      exact h1 ⟨by simpa using hc, hΓ⟩
    | true =>
      rw [hq] at hc
      exact h2 ⟨hq, by simpa using hc, hΓ⟩
  | thrR j q p Γ Δ =>
    /-- If at least $j$ of $\mathbf p$ are true, and $q$ is true or at least $j+1$ of
    $\mathbf p$ are true, then at least $j+1$ of $q,\mathbf p$ are true. -/
    have h1 := h (Γ ⟹ q :: thr (j + 1) p :: Δ) (by simp [Rule.premises])
    have h2 := h (Γ ⟹ thr j p :: Δ) (by simp [Rule.premises])
    simp only [Rule.conclusion, Sequent.eval_eq_true_iff, List.exists_mem_cons_iff, eval_thr,
      decide_eq_true_eq, List.countP_cons] at h1 h2 ⊢
    intro hΓ
    rcases h2 hΓ with hV | hΔ
    · rcases h1 hΓ with hq | hU | hΔ
      · refine Or.inl ?_
        rw [hq]
        simpa using hV
      · exact Or.inl (le_trans hU (Nat.le_add_right _ _))
      · exact Or.inr hΔ
    · exact Or.inr hΔ

@[blueprint "lem:ptk-step-sound"
  (statement := /-- If a sequent $S$ follows by one inference from a list of sequents that are
    true under $\sigma$, then $S$ is true under $\sigma$. -/)]
theorem Step.sound {prev : List (Sequent V)} (σ : V → Bool) (h : Step prev S)
    (hprev : ∀ P ∈ prev, P.eval σ = true) : S.eval σ = true := by
  obtain ⟨r, rfl, hr⟩ := h
  exact r.sound σ fun P hP => hprev P (hr P hP)

@[blueprint "thm:ptk-sound"
  (statement := /-- \emph{Soundness of PTK.} If $\pi$ is a PTK derivation from $\mathcal H$ and
    every sequent of $\mathcal H$ is true under an assignment $\sigma$, then every line of $\pi$
    is true under $\sigma$. -/)]
theorem IsDerivation.sound (σ : V → Bool) (h : IsDerivation hyps π)
    (hh : ∀ H ∈ hyps, H.eval σ = true) : ∀ S ∈ π, S.eval σ = true := by
  /-- Induction on the number of lines: the last line is a hypothesis or follows by a sound rule
  from earlier lines, which are true by the induction hypothesis. -/
  induction π using List.reverseRecOn with
  | nil => simp
  | append_singleton π T ih =>
    obtain ⟨hπ, hT⟩ := isDerivation_concat_iff.1 h
    have ih' := ih hπ
    intro S hS
    rcases List.mem_append.1 hS with hS | hS
    · exact ih' S hS
    · obtain rfl := List.mem_singleton.1 hS
      rcases hT with hT | hT
      · exact hh _ hT
      · exact hT.sound σ ih'

@[blueprint "thm:ptk-derives-sound"
  (statement := /-- If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$ and every
    sequent of $\mathcal H$ is true under $\sigma$, then $\Gamma\Rightarrow\Delta$ is true under
    $\sigma$. In particular a sequent derivable without hypotheses is valid. -/)]
theorem Derives.sound {d s : ℕ} (σ : V → Bool) (h : Derives hyps d s S)
    (hh : ∀ H ∈ hyps, H.eval σ = true) : S.eval σ = true := by
  obtain ⟨π, hπ, hlast, -, -⟩ := h
  exact hπ.sound σ hh S (List.mem_of_getLast? hlast)

@[blueprint "thm:refutation-sound"
  (statement := /-- A CNF that has a PTK refutation is unsatisfiable. -/)]
theorem Refutation.not_satisfiable {n : ℕ} {F : CNF n} (π : Refutation F) : ¬ F.Satisfiable := by
  /-- A satisfying assignment makes every clause sequent true, hence, by soundness, every line of
  the refutation, including the empty sequent, which is false. -/
  rintro ⟨σ, hσ⟩
  have hh : ∀ H ∈ F.hyps, H.eval σ = true := by
    intro H hH
    obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hH
    rw [Clause.eval_toSequent]
    exact List.all_eq_true.1 hσ C hC
  have hlast : Sequent.empty ∈ π.lines := List.mem_of_getLast? π.last_empty
  have := π.isDerivation.sound σ hh _ hlast
  simp at this

/-! ### Basic facts on the judgement `Derives` -/

@[blueprint "lem:ptk-derives-mono"
  (statement := /-- The judgement $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ is monotone in $d$, in
    $s$ and in $\mathcal H$. -/)]
theorem Derives.mono {d d' s s' : ℕ} (h : Derives hyps d s S) (hd : d ≤ d') (hs : s ≤ s')
    (hsub : hyps ⊆ hyps') : Derives hyps' d' s' S := by
  obtain ⟨π, hπ, hlast, hdepth, hsize⟩ := h
  exact ⟨π, hπ.mono hsub, hlast, hdepth.trans hd, hsize.trans hs⟩

@[blueprint "lem:ptk-derives-iff-mem"
  (statement := /-- $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ iff there is a PTK derivation from
    $\mathcal H$ of depth $\le d$ and size $\le s$ in which $S$ occurs as a line (not
    necessarily the last one). -/)]
theorem derives_iff_exists_mem {d s : ℕ} :
    Derives hyps d s S ↔ ∃ π : Derivation V, IsDerivation hyps π ∧ S ∈ π ∧
      Derivation.depth π ≤ d ∧ Derivation.size π ≤ s := by
  constructor
  · rintro ⟨π, hπ, hlast, hdepth, hsize⟩
    exact ⟨π, hπ, List.mem_of_getLast? hlast, hdepth, hsize⟩
  · /-- Truncate the derivation after the line $S$. -/
    rintro ⟨π, hπ, hmem, hdepth, hsize⟩
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
    have hsplit : pre ++ S :: post = (pre ++ [S]) ++ post := by simp
    rw [hsplit] at hπ hdepth hsize
    refine ⟨pre ++ [S], hπ.of_append_left, by simp, ?_, ?_⟩
    · rw [Derivation.depth_append] at hdepth
      exact (le_max_left _ _).trans hdepth
    · rw [Derivation.size_append] at hsize
      exact (Nat.le_add_right _ _).trans hsize

@[blueprint "lem:ptk-derives-hyp"
  (statement := /-- A hypothesis $S\in\mathcal H$ is derivable from $\mathcal H$ by the one-line
    derivation $(S)$: $\mathsf{PTK}[\mathrm{dp}(S),|S|]\vdash_{\mathcal H}S$. -/)]
theorem Derives.of_hyp (h : S ∈ hyps) : Derives hyps S.depth S.size S :=
  ⟨[S], isDerivation_nil.concat_hyp h, rfl, by simp, by simp⟩

@[blueprint "lem:ptk-derives-collect"
  (statement := /-- If each sequent $P$ of a finite list $L$ satisfies
    $\mathsf{PTK}[d,s_P]\vdash_{\mathcal H}P$, then there is one PTK derivation from
    $\mathcal H$ of depth $\le d$ and size $\le\sum_{P\in L}s_P$ that contains every sequent of
    $L$ as a line. -/)]
theorem exists_isDerivation_of_forall_derives (Ps : List (Sequent V)) {d : ℕ}
    {s : Sequent V → ℕ} (h : ∀ P ∈ Ps, Derives hyps d (s P) P) :
    ∃ π : Derivation V, IsDerivation hyps π ∧ (∀ P ∈ Ps, P ∈ π) ∧
      Derivation.depth π ≤ d ∧ Derivation.size π ≤ (Ps.map s).sum := by
  /-- Concatenate the derivations. -/
  induction Ps with
  | nil => exact ⟨[], isDerivation_nil, by simp, by simp, by simp⟩
  | cons P Ps ih =>
    obtain ⟨π₁, hπ₁, hlast, hd₁, hs₁⟩ := h P (by simp)
    obtain ⟨π₂, hπ₂, hmem, hd₂, hs₂⟩ := ih fun Q hQ => h Q (by simp [hQ])
    refine ⟨π₁ ++ π₂, hπ₁.append hπ₂, ?_, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact List.mem_append_left _ (List.mem_of_getLast? hlast)
      · exact List.mem_append_right _ (hmem Q hQ)
    · rw [Derivation.depth_append]
      exact max_le hd₁ hd₂
    · rw [Derivation.size_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add hs₁ hs₂

@[blueprint "lem:ptk-derives-rule"
  (statement := /-- \emph{Composition by a rule.} Let $r$ be an instance of a rule of PTK with
    premises $P_1,\dots,P_t$ and conclusion $S$. If
    $\mathsf{PTK}[d,s_{P_i}]\vdash_{\mathcal H}P_i$ for all $i$, then
    $\mathsf{PTK}[\max(d,\mathrm{dp}(S)),\ \sum_i s_{P_i}+|S|]\vdash_{\mathcal H}S$: the sizes
    add up. -/)]
theorem Derives.of_rule (r : Rule V) {d : ℕ} {s : Sequent V → ℕ}
    (h : ∀ P ∈ r.premises, Derives hyps d (s P) P) :
    Derives hyps (max d r.conclusion.depth) ((r.premises.map s).sum + r.conclusion.size)
      r.conclusion := by
  /-- Concatenate derivations of the premises and append the conclusion as a new line. -/
  obtain ⟨π, hπ, hmem, hd, hs⟩ := exists_isDerivation_of_forall_derives r.premises h
  refine ⟨π ++ [r.conclusion], hπ.concat_rule r hmem, by simp, ?_, ?_⟩
  · rw [Derivation.depth_concat]
    exact max_le_max hd le_rfl
  · rw [Derivation.size_concat]
    exact Nat.add_le_add_right hs _

@[blueprint "lem:refutation-iff-derives"
  (statement := /-- A CNF $F$ has a PTK refutation of depth $\le d$ and size $\le s$ iff
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_F}\ \Rightarrow$, where $\mathcal H_F$ is the set of the
    clause sequents of $F$. -/)]
theorem exists_refutation_iff_derives {n : ℕ} {F : CNF n} {d s : ℕ} :
    (∃ π : Refutation F, π.depth ≤ d ∧ π.size ≤ s) ↔ Derives F.hyps d s Sequent.empty := by
  constructor
  · rintro ⟨π, hd, hs⟩
    exact ⟨π.lines, π.isDerivation, π.last_empty, hd, hs⟩
  · rintro ⟨π, hπ, hlast, hd, hs⟩
    exact ⟨⟨π, hπ, hlast⟩, hd, hs⟩

/-! ### Non-vacuity checks -/

/-- The CNF `x₀ ∧ ¬x₀` on one variable: the two unit clauses `x₀` and `¬x₀`. -/
@[blueprint "def:ptk-example-unit-cnf"
  (statement := /-- The CNF $x_0\wedge\neg x_0$ on one declared variable, with the two unit
    clauses $(x_0)$ and $(\neg x_0)$. -/)]
def unitCNF : CNF 1 := [[(0, true)], [(0, false)]]

/-- An explicit refutation of `x₀ ∧ ¬x₀` with four lines:
`⟹ x₀` (clause), `⟹ ¬x₀` (clause), `¬x₀ ⟹` (negation left), `⟹` (cut on `¬x₀`). -/
@[blueprint "def:ptk-example-unit-refutation"
  (statement := /-- The CNF $x_0\wedge\neg x_0$ has the four-line PTK refutation
    \[
      \Rightarrow x_0;\qquad \Rightarrow\neg x_0;\qquad \neg x_0\Rightarrow;\qquad\Rightarrow
    \]
    (two clause sequents, negation left from the first line, cut on $\neg x_0$). It has depth
    $1$ and size $9$. -/)]
def unitRefutation : Refutation unitCNF where
  lines := [[] ⟹ [var 0], [] ⟹ [neg (var 0)], [neg (var 0)] ⟹ [], [] ⟹ []]
  isDerivation := by
    have h0 : IsDerivation unitCNF.hyps [] := isDerivation_nil
    have h1 := h0.concat_hyp (S := [] ⟹ [var 0]) (by decide)
    have h2 := h1.concat_hyp (S := [] ⟹ [neg (var 0)]) (by decide)
    have h3 := h2.concat_rule (.negL (var 0) [] []) (by decide)
    have h4 := h3.concat_rule (.cut (neg (var 0)) [] []) (by decide)
    exact h4
  last_empty := rfl

@[blueprint "lem:ptk-example-unit-refutation-size"
  (statement := /-- The refutation of $x_0\wedge\neg x_0$ above has depth $1$ and size $9$. -/)]
theorem unitRefutation_depth_size : unitRefutation.depth = 1 ∧ unitRefutation.size = 9 := by
  decide

@[blueprint "lem:ptk-example-unit-unsat"
  (statement := /-- The CNF $x_0\wedge\neg x_0$ is unsatisfiable (by soundness applied to the
    explicit refutation). -/)]
theorem unitCNF_not_satisfiable : ¬ unitCNF.Satisfiable :=
  unitRefutation.not_satisfiable

/-- The lines of a derivation of `T_{3,2}(a,b,c) ⟹ T_{3,1}(a,b,c)` (with `a, b, c` the three
variables), using the two recursive threshold rules. -/
@[blueprint "def:ptk-example-thr-lines"
  (statement := /-- A ten-line PTK derivation of
    $T_{3,2}(a,b,c)\Rightarrow T_{3,1}(a,b,c)$ without hypotheses. With $T=T_{3,1}(a,b,c)$:
    \begin{enumerate}
    \item $a\Rightarrow a$ (initial);
    \item $a,T_{2,1}(b,c)\Rightarrow a,T_{2,1}(b,c)$ (structural, from 1);
    \item $\Rightarrow T_{2,0}(b,c)$ (initial);
    \item $a,T_{2,1}(b,c)\Rightarrow T_{2,0}(b,c)$ (structural, from 3);
    \item $a,T_{2,1}(b,c)\Rightarrow T$ (threshold right with $j=1$, from 2 and 4);
    \item $b\Rightarrow b$ (initial);
    \item $b,c\Rightarrow a,b,c$ (structural, from 6);
    \item $b,c\Rightarrow T$ (disjunction right, from 7);
    \item $T_{2,2}(b,c)\Rightarrow T$ (conjunction left, from 8);
    \item $T_{3,2}(a,b,c)\Rightarrow T$ (threshold left with $j=2$, from 9 and 5).
    \end{enumerate} -/)]
def thrTwoOneLines : Derivation (Fin 3) :=
  [ [var 0] ⟹ [var 0],
    [var 0, thr 1 [var 1, var 2]] ⟹ [var 0, thr 1 [var 1, var 2]],
    [] ⟹ [thr 0 [var 1, var 2]],
    [var 0, thr 1 [var 1, var 2]] ⟹ [thr 0 [var 1, var 2]],
    [var 0, thr 1 [var 1, var 2]] ⟹ [thr 1 [var 0, var 1, var 2]],
    [var 1] ⟹ [var 1],
    [var 1, var 2] ⟹ [var 0, var 1, var 2],
    [var 1, var 2] ⟹ [thr 1 [var 0, var 1, var 2]],
    [thr 2 [var 1, var 2]] ⟹ [thr 1 [var 0, var 1, var 2]],
    [thr 2 [var 0, var 1, var 2]] ⟹ [thr 1 [var 0, var 1, var 2]] ]

@[blueprint "lem:ptk-example-thr-lines"
  (statement := /-- The ten lines above form a PTK derivation without hypotheses. -/)]
theorem isDerivation_thrTwoOneLines : IsDerivation ∅ thrTwoOneLines := by
  /-- Each line is checked to be the conclusion of the indicated rule instance, with premises
  among the earlier lines. -/
  have h0 : IsDerivation (∅ : Set (Sequent (Fin 3))) [] := isDerivation_nil
  have h1 := h0.concat_rule (.ax (var 0)) (by decide)
  have h2 := h1.concat_rule (.struct [var 0] [var 0] [var 0, thr 1 [var 1, var 2]]
    [var 0, thr 1 [var 1, var 2]] (by decide) (by decide)) (by decide)
  have h3 := h2.concat_rule (.top [var 1, var 2]) (by decide)
  have h4 := h3.concat_rule (.struct [] [thr 0 [var 1, var 2]] [var 0, thr 1 [var 1, var 2]]
    [thr 0 [var 1, var 2]] (by decide) (by decide)) (by decide)
  have h5 := h4.concat_rule (.thrR 0 (var 0) [var 1, var 2] [var 0, thr 1 [var 1, var 2]] [])
    (by decide)
  have h6 := h5.concat_rule (.ax (var 1)) (by decide)
  have h7 := h6.concat_rule (.struct [var 1] [var 1] [var 1, var 2] [var 0, var 1, var 2]
    (by decide) (by decide)) (by decide)
  have h8 := h7.concat_rule (.orR [var 0, var 1, var 2] [var 1, var 2] []) (by decide)
  have h9 := h8.concat_rule (.andL [var 1, var 2] [] [thr 1 [var 0, var 1, var 2]]) (by decide)
  have h10 := h9.concat_rule (.thrL 1 (var 0) [var 1, var 2] [] [thr 1 [var 0, var 1, var 2]])
    (by decide)
  exact h10

@[blueprint "thm:ptk-example-thr"
  (statement := /-- $\mathsf{PTK}[1,66]\vdash T_{3,2}(a,b,c)\Rightarrow T_{3,1}(a,b,c)$ (no
    hypotheses; $a,b,c$ distinct variables). -/)]
theorem derives_thr_two_thr_one :
    Derives (∅ : Set (Sequent (Fin 3))) 1 66
      ([thr 2 [var 0, var 1, var 2]] ⟹ [thr 1 [var 0, var 1, var 2]]) :=
  ⟨thrTwoOneLines, isDerivation_thrTwoOneLines, rfl, by decide, by decide⟩

/-- The lines of a derivation of `a ∨ b ⟹ b ∨ a`. -/
@[blueprint "def:ptk-example-or-lines"
  (statement := /-- A seven-line PTK derivation of $T_{2,1}(a,b)\Rightarrow T_{2,1}(b,a)$:
    $a\Rightarrow a$; $a\Rightarrow b,a$; $a\Rightarrow T_{2,1}(b,a)$ (disjunction right);
    $b\Rightarrow b$; $b\Rightarrow b,a$; $b\Rightarrow T_{2,1}(b,a)$ (disjunction right);
    $T_{2,1}(a,b)\Rightarrow T_{2,1}(b,a)$ (disjunction left, two premises). -/)]
def orCommLines : Derivation (Fin 2) :=
  [ [var 0] ⟹ [var 0],
    [var 0] ⟹ [var 1, var 0],
    [var 0] ⟹ [thr 1 [var 1, var 0]],
    [var 1] ⟹ [var 1],
    [var 1] ⟹ [var 1, var 0],
    [var 1] ⟹ [thr 1 [var 1, var 0]],
    [thr 1 [var 0, var 1]] ⟹ [thr 1 [var 1, var 0]] ]

@[blueprint "lem:ptk-example-or-lines"
  (statement := /-- The seven lines above form a PTK derivation without hypotheses. -/)]
theorem isDerivation_orCommLines : IsDerivation ∅ orCommLines := by
  have h0 : IsDerivation (∅ : Set (Sequent (Fin 2))) [] := isDerivation_nil
  have h1 := h0.concat_rule (.ax (var 0)) (by decide)
  have h2 := h1.concat_rule (.struct [var 0] [var 0] [var 0] [var 1, var 0]
    (by decide) (by decide)) (by decide)
  have h3 := h2.concat_rule (.orR [var 1, var 0] [var 0] []) (by decide)
  have h4 := h3.concat_rule (.ax (var 1)) (by decide)
  have h5 := h4.concat_rule (.struct [var 1] [var 1] [var 1] [var 1, var 0]
    (by decide) (by decide)) (by decide)
  have h6 := h5.concat_rule (.orR [var 1, var 0] [var 1] []) (by decide)
  have h7 := h6.concat_rule (.orL [var 0, var 1] [] [thr 1 [var 1, var 0]]) (by decide)
  exact h7

@[blueprint "thm:ptk-example-or"
  (statement := /-- $\mathsf{PTK}[1,31]\vdash a\vee b\Rightarrow b\vee a$, i.e.
    $T_{2,1}(a,b)\Rightarrow T_{2,1}(b,a)$ (no hypotheses). -/)]
theorem derives_or_comm :
    Derives (∅ : Set (Sequent (Fin 2))) 1 31
      ([Formula.or [var 0, var 1]] ⟹ [Formula.or [var 1, var 0]]) :=
  ⟨orCommLines, isDerivation_orCommLines, rfl, by decide, by decide⟩

/-- The lines of a derivation of `a, b ⟹ C_{2,2}(a, b)`, where
`C_{2,2}(a,b) = T_{2,2}(a,b) ∧ ¬T_{2,3}(a,b)` is the exact-count formula. -/
@[blueprint "def:ptk-example-exact-lines"
  (statement := /-- A nine-line PTK derivation of $a,b\Rightarrow C_{2,2}(a,b)$, where
    $C_{2,2}(a,b)=T_{2,2}(a,b)\wedge\neg T_{2,3}(a,b)$:
    $a\Rightarrow a$; $a,b\Rightarrow a$; $b\Rightarrow b$; $a,b\Rightarrow b$;
    $a,b\Rightarrow T_{2,2}(a,b)$ (conjunction right);
    $T_{2,3}(a,b)\Rightarrow$ (initial, $3>2$); $T_{2,3}(a,b),a,b\Rightarrow$ (structural);
    $a,b\Rightarrow\neg T_{2,3}(a,b)$ (negation right);
    $a,b\Rightarrow C_{2,2}(a,b)$ (conjunction right). -/)]
def exactTwoLines : Derivation (Fin 2) :=
  [ [var 0] ⟹ [var 0],
    [var 0, var 1] ⟹ [var 0],
    [var 1] ⟹ [var 1],
    [var 0, var 1] ⟹ [var 1],
    [var 0, var 1] ⟹ [thr 2 [var 0, var 1]],
    [thr 3 [var 0, var 1]] ⟹ [],
    [thr 3 [var 0, var 1], var 0, var 1] ⟹ [],
    [var 0, var 1] ⟹ [neg (thr 3 [var 0, var 1])],
    [var 0, var 1] ⟹ [exact 2 [var 0, var 1]] ]

@[blueprint "lem:ptk-example-exact-lines"
  (statement := /-- The nine lines above form a PTK derivation without hypotheses. -/)]
theorem isDerivation_exactTwoLines : IsDerivation ∅ exactTwoLines := by
  have h0 : IsDerivation (∅ : Set (Sequent (Fin 2))) [] := isDerivation_nil
  have h1 := h0.concat_rule (.ax (var 0)) (by decide)
  have h2 := h1.concat_rule (.struct [var 0] [var 0] [var 0, var 1] [var 0]
    (by decide) (by decide)) (by decide)
  have h3 := h2.concat_rule (.ax (var 1)) (by decide)
  have h4 := h3.concat_rule (.struct [var 1] [var 1] [var 0, var 1] [var 1]
    (by decide) (by decide)) (by decide)
  have h5 := h4.concat_rule (.andR [var 0, var 1] [var 0, var 1] []) (by decide)
  have h6 := h5.concat_rule (.bot 3 [var 0, var 1] (by decide)) (by decide)
  have h7 := h6.concat_rule (.struct [thr 3 [var 0, var 1]] []
    [thr 3 [var 0, var 1], var 0, var 1] [] (by decide) (by decide)) (by decide)
  have h8 := h7.concat_rule (.negR (thr 3 [var 0, var 1]) [var 0, var 1] []) (by decide)
  have h9 := h8.concat_rule
    (.andR [thr 2 [var 0, var 1], neg (thr 3 [var 0, var 1])] [var 0, var 1] []) (by decide)
  exact h9

@[blueprint "thm:ptk-example-exact"
  (statement := /-- $\mathsf{PTK}[3,48]\vdash a,b\Rightarrow C_{2,2}(a,b)$ (no hypotheses). The
    depth is $3$: a threshold connective, a negation and the outer conjunction. -/)]
theorem derives_exact_two :
    Derives (∅ : Set (Sequent (Fin 2))) 3 48
      ([var 0, var 1] ⟹ [exact 2 [var 0, var 1]]) :=
  ⟨exactTwoLines, isDerivation_exactTwoLines, rfl, by decide, by decide⟩

end PTK

end TC0SubExp
