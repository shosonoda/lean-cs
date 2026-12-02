import TC0SubExp.Proof.Threshold
import TC0SubExp.Proof.TautologyDefs

/-!
# The small-tautology lemma

Theorem module on the definitions of `TC0SubExp.Defs.PTK` and `TC0SubExp.Proof.TautologyDefs`:
a valid sequent that mentions few variables has a short PTK derivation, with no new depth.

With `N = |Γ ⟹ Δ|` (the size of the sequent) and a list `xs` of `q` variables containing the
variables of the sequent:

* `PTK.Derives.of_eval_eq_true`: if `Γ ⟹ Δ` is true under an assignment `σ`, then
  `λ_σ, Γ ⟹ Δ` (with the literals fixing `xs` to `σ`) has a derivation of size
  `78 N^5 (q+1) + 2q + N`: evaluate a false formula of `Γ` or a true formula of `Δ`
  (`Derives.eval_false`, `Derives.eval_true`) and weaken.
* `PTK.Derives.of_valid_nodup`: case split on `xs` (`Derives.caseSplit_uniform`), for a list
  without repetitions.
* `PTK.Derives.of_valid` (**main statement**): if `Γ ⟹ Δ` is valid, then it has a derivation
  from any hypotheses of depth `dp(Γ ⟹ Δ)` (exactly: no new depth, also at depth `0`) and size
  `2^q · 89 N^5 (q+1)`. The list `xs` may contain repetitions and variables that do not occur.
* `PTK.Derives.of_valid_finset`, `PTK.Derives.of_valid_fintype`: the same with a finite set of
  variables (`q` its cardinality), resp. with all variables of a finite type.
* Corollaries: a valid formula (`PTK.Derives.of_valid_formula`), a valid implication
  (`PTK.Derives.of_imp`), a valid equivalence as two sequents (`PTK.Derives.of_equiv`), an
  unsatisfiable list of formulas (`PTK.Derives.of_unsat`).

The file was written as a skeleton: the main statements are proved from small auxiliary lemmas,
each with a `-- HINT:` comment recording the idea of its proof. No hole is left.
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Auxiliary facts on formulas, lists of variables and sequents -/

namespace Formula

variable {V : Type u}

-- HINT: `cases A with | var v => exact ⟨v, rfl⟩ | neg A => simp at h | thr j As => simp at h`
-- (`depth_neg` and `depth_thr` are simp lemmas: the depth of `neg A` and of `thr j As` is a
-- successor).
@[blueprint "aux:taut-depth-zero"
  (statement := /-- A formula of depth $0$ is a variable. -/)]
lemma eq_var_of_depth_eq_zero {A : Formula V} (h : A.depth = 0) : ∃ v, A = var v := by
  cases A with
  | var v => exact ⟨v, rfl⟩
  | neg A => simp at h
  | thr j As => simp at h

-- HINT: `have h' := vars_subset_of_mem 0 h`, then `rwa [vars_thr] at h'`
-- (`vars_subset_of_mem j h : A.vars ⊆ (thr j As).vars` and `vars_thr : (thr j As).vars =
-- varsList As`).
@[blueprint "aux:taut-vars-subset"
  (statement := /-- The variables of an entry of a list of formulas are variables of the
    list. -/)]
lemma vars_subset_varsList {A : Formula V} {As : List (Formula V)} (h : A ∈ As) :
    A.vars ⊆ varsList As := by
  have h' := vars_subset_of_mem 0 h
  rwa [vars_thr] at h'

end Formula

-- HINT: `classical`, then induction on `xs` generalizing `a`.
-- `nil`: `a = []` by `List.length_eq_zero_iff.1 ha`, and any `σ` works.
-- `cons x xs ih`: `cases a with | nil => simp at ha | cons b a => ...`;
-- `obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd`; `obtain ⟨σ, hσ⟩ := ih hnd' (by simpa using ha)`;
-- `refine ⟨Function.update σ x b, ?_⟩`; `rw [List.map_cons, Function.update_self, ← hσ]`;
-- `congr 1`; `exact List.map_congr_left fun y hy =>`
-- `  Function.update_of_ne (by rintro rfl; exact hx hy) b σ`.
@[blueprint "aux:taut-exists-assignment"
  (statement := /-- For a list $x_1,\dots,x_q$ of pairwise distinct variables and
    $a\in\{0,1\}^q$ there is an assignment $\sigma$ with $\sigma(x_i)=a_i$ for all $i$. -/)]
lemma exists_map_eq_of_nodup {V : Type u} {xs : List V} (hnd : xs.Nodup) {a : List Bool}
    (ha : a.length = xs.length) : ∃ σ : V → Bool, xs.map σ = a := by
  classical
  induction xs generalizing a with
  | nil =>
    have ha' : a = [] := List.length_eq_zero_iff.1 ha
    exact ⟨fun _ => false, ha'.symm⟩
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons b a =>
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
      obtain ⟨σ, hσ⟩ := ih hnd' (by simpa using ha)
      refine ⟨Function.update σ x b, ?_⟩
      rw [List.map_cons, Function.update_self, ← hσ]
      congr 1
      exact List.map_congr_left fun y hy =>
        Function.update_of_ne (by rintro rfl; exact hx hy) b σ

namespace Sequent

variable {V : Type u}

@[blueprint "aux:taut-valid-iff"
  (statement := /-- A sequent $\Gamma\Rightarrow\Delta$ is valid iff for every assignment
    $\sigma$: if all formulas of $\Gamma$ are true under $\sigma$, then some formula of $\Delta$
    is true under $\sigma$. -/)]
theorem valid_iff {S : Sequent V} :
    S.Valid ↔
      ∀ σ : V → Bool, (∀ A ∈ S.ante, A.eval σ = true) → ∃ B ∈ S.succ, B.eval σ = true :=
  forall_congr' fun σ => eval_eq_true_iff σ S

-- HINT: `rw [Sequent.eval_eq_true_iff] at h`; `by_cases hall : ∀ A ∈ Γ, A.eval σ = true`.
-- If `hall`: `exact Or.inr (h hall)`. Otherwise `push Not at hall`,
-- `obtain ⟨A, hA, hne⟩ := hall` and `exact Or.inl ⟨A, hA, by simpa using hne⟩`
-- (`Bool.not_eq_true` turns `¬ b = true` into `b = false`).
@[blueprint "aux:taut-eval-dichotomy"
  (statement := /-- If $\Gamma\Rightarrow\Delta$ is true under $\sigma$, then some formula of
    $\Gamma$ is false under $\sigma$ or some formula of $\Delta$ is true under $\sigma$. -/)]
lemma exists_of_eval_eq_true {σ : V → Bool} {Γ Δ : List (Formula V)}
    (h : (Γ ⟹ Δ).eval σ = true) :
    (∃ A ∈ Γ, A.eval σ = false) ∨ ∃ B ∈ Δ, B.eval σ = true := by
  rw [Sequent.eval_eq_true_iff] at h
  by_cases hall : ∀ A ∈ Γ, A.eval σ = true
  · exact Or.inr (h hall)
  · push Not at hall
    obtain ⟨A, hA, hne⟩ := hall
    exact Or.inl ⟨A, hA, by simpa using hne⟩

-- HINT: `have h1 := depth_le_depthList h`, `have h2 := size_le_sizeList h`, then
-- `simp only [Sequent.depth_mk, Sequent.size_mk]` and `constructor <;> omega`.
@[blueprint "aux:taut-mem-ante"
  (statement := /-- A formula $A$ of the antecedent of $\Gamma\Rightarrow\Delta$ satisfies
    $\mathrm{dp}(A)\le\mathrm{dp}(\Gamma\Rightarrow\Delta)$ and
    $|A|\le|\Gamma\Rightarrow\Delta|$. -/)]
lemma le_of_mem_ante {A : Formula V} {Γ : List (Formula V)} (Δ : List (Formula V)) (h : A ∈ Γ) :
    A.depth ≤ (Γ ⟹ Δ).depth ∧ A.size ≤ (Γ ⟹ Δ).size := by
  have h1 := depth_le_depthList h
  have h2 := size_le_sizeList h
  simp only [Sequent.depth_mk, Sequent.size_mk]
  constructor <;> omega

-- HINT: `have h1 := depth_le_depthList h`, `have h2 := size_le_sizeList h`, then
-- `simp only [Sequent.depth_mk, Sequent.size_mk]` and `constructor <;> omega`.
@[blueprint "aux:taut-mem-succ"
  (statement := /-- A formula $B$ of the succedent of $\Gamma\Rightarrow\Delta$ satisfies
    $\mathrm{dp}(B)\le\mathrm{dp}(\Gamma\Rightarrow\Delta)$ and
    $|B|\le|\Gamma\Rightarrow\Delta|$. -/)]
lemma le_of_mem_succ {B : Formula V} (Γ : List (Formula V)) {Δ : List (Formula V)} (h : B ∈ Δ) :
    B.depth ≤ (Γ ⟹ Δ).depth ∧ B.size ≤ (Γ ⟹ Δ).size := by
  have h1 := depth_le_depthList h
  have h2 := size_le_sizeList h
  simp only [Sequent.depth_mk, Sequent.size_mk]
  constructor <;> omega

@[blueprint "aux:taut-depth-zero-common-var"
  (statement := /-- A valid sequent $\Gamma\Rightarrow\Delta$ of depth $0$ (all its formulas
    are variables) has a variable that occurs in $\Gamma$ and in $\Delta$. -/)]
lemma exists_var_mem_of_valid {Γ Δ : List (Formula V)} (hval : Valid (Γ ⟹ Δ))
    (hd : (Γ ⟹ Δ).depth = 0) : ∃ v : V, var v ∈ Γ ∧ var v ∈ Δ := by
  classical
  obtain ⟨hΓ, hΔ⟩ := Sequent.depth_le_iff.1 (le_of_eq hd)
  /-- Take the assignment that makes exactly the variables of $\Gamma$ true: every formula of
  $\Gamma$ is true, so some formula of $\Delta$, a variable, is true, i.e. occurs in
  $\Gamma$. -/
  obtain ⟨B, hB, hBt⟩ :=
    (eval_eq_true_iff (fun v => decide (var v ∈ Γ)) (Γ ⟹ Δ)).1 (hval _) (by
      intro A hA
      obtain ⟨v, rfl⟩ := eq_var_of_depth_eq_zero (Nat.le_zero.1 (hΓ A hA))
      simpa using hA)
  obtain ⟨w, rfl⟩ := eq_var_of_depth_eq_zero (Nat.le_zero.1 (hΔ B hB))
  exact ⟨w, by simpa using hBt, hB⟩

end Sequent

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {Γ Δ : List (Formula V)}

/-! ### One assignment -/

-- HINT: `exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 5))`.
@[blueprint "aux:taut-eval-size-mono"
  (statement := /-- For natural numbers $a\le N$ and $q$:
    $78\,a^5(q+1)\le78\,N^5(q+1)$. -/)]
lemma evalSize_mono {a N : ℕ} (q : ℕ) (h : a ≤ N) :
    78 * a ^ 5 * (q + 1) ≤ 78 * N ^ 5 * (q + 1) := by
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 5))

-- HINT: `have h := depthList_lits_le xs a`, then
-- `simp only [Sequent.depth_mk, depthList_append]` and `omega` (which knows `max`).
@[blueprint "aux:taut-lits-depth"
  (statement := /-- $\mathrm{dp}(\lambda_a,\Gamma\Rightarrow\Delta)\le
    \max(\mathrm{dp}(\Gamma\Rightarrow\Delta),1)$ (a literal has depth at most $1$). -/)]
lemma depth_lits_append_le (xs : List V) (a : List Bool) (Γ Δ : List (Formula V)) :
    Sequent.depth (lits xs a ++ Γ ⟹ Δ) ≤ max (Sequent.depth (Γ ⟹ Δ)) 1 := by
  have h := depthList_lits_le xs a
  simp only [Sequent.depth_mk, depthList_append]
  omega

@[blueprint "lem:taut-eval"
  (statement := /-- \emph{A true sequent under the literals of an assignment.} Let
    $x_1,\dots,x_q$ be a list of variables containing the variables of
    $\Gamma\Rightarrow\Delta$, let $\sigma$ be an assignment under which
    $\Gamma\Rightarrow\Delta$ is true, and let $\lambda_\sigma$ be the list of the literals
    fixing $x_i$ to $\sigma(x_i)$. Then, with $N=|\Gamma\Rightarrow\Delta|$,
    $\mathsf{PTK}[\max(\mathrm{dp}(\Gamma\Rightarrow\Delta),1),\ 78\,N^5(q+1)+2q+N]
    \vdash_{\mathcal H}\lambda_\sigma,\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.of_eval_eq_true (σ : V → Bool) (xs : List V) (hΓ : varsList Γ ⊆ xs)
    (hΔ : varsList Δ ⊆ xs) (h : Sequent.eval σ (Γ ⟹ Δ) = true) :
    Derives hyps (max (Sequent.depth (Γ ⟹ Δ)) 1)
      (78 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1) +
        (2 * xs.length + Sequent.size (Γ ⟹ Δ)))
      (lits xs (xs.map σ) ++ Γ ⟹ Δ) := by
  have hdep := depth_lits_append_le xs (xs.map σ) Γ Δ
  have hsz := size_lits_append_le xs (xs.map σ) Γ Δ
  rcases Sequent.exists_of_eval_eq_true h with ⟨A, hA, hAf⟩ | ⟨B, hB, hBt⟩
  · /-- Some $A\in\Gamma$ is false under $\sigma$: the evaluation lemma gives
    $A,\lambda_\sigma\Rightarrow$; weaken to $\lambda_\sigma,\Gamma\Rightarrow\Delta$. -/
    obtain ⟨hAd, hAs⟩ := Sequent.le_of_mem_ante Δ hA
    have e := (Derives.eval_false (hyps := hyps) σ xs
      (List.Subset.trans (vars_subset_varsList hA) hΓ) hAf).mono_bounds
        (max_le_max hAd le_rfl) (evalSize_mono xs.length hAs)
    exact e.weaken_le
      (List.cons_subset.2 ⟨List.mem_append_right _ hA, List.subset_append_left _ _⟩)
      (List.nil_subset _) hdep hsz
  · /-- Some $B\in\Delta$ is true under $\sigma$: the evaluation lemma gives
    $\lambda_\sigma\Rightarrow B$; weaken to $\lambda_\sigma,\Gamma\Rightarrow\Delta$. -/
    obtain ⟨hBd, hBs⟩ := Sequent.le_of_mem_succ Γ hB
    have e := (Derives.eval_true (hyps := hyps) σ xs
      (List.Subset.trans (vars_subset_varsList hB) hΔ) hBt).mono_bounds
        (max_le_max hBd le_rfl) (evalSize_mono xs.length hBs)
    exact e.weaken_le (List.subset_append_left _ _) (List.cons_subset.2 ⟨hB, List.nil_subset _⟩)
      hdep hsz

/-! ### Case split on the variables -/

@[blueprint "lem:taut-nodup"
  (statement := /-- \emph{Small tautologies, pairwise distinct variables.} Let
    $\Gamma\Rightarrow\Delta$ be a valid sequent of size $N$ and $x_1,\dots,x_q$ a list of
    pairwise distinct variables containing the variables of the sequent. Then
    $\mathsf{PTK}\bigl[\max(\mathrm{dp}(\Gamma\Rightarrow\Delta),1),\
    2^q\bigl(78\,N^5(q+1)+(2q+N)+4(q+N)\bigr)\bigr]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. -/)]
theorem Derives.of_valid_nodup {xs : List V} (hnd : xs.Nodup) (hΓ : varsList Γ ⊆ xs)
    (hΔ : varsList Δ ⊆ xs) (hval : Sequent.Valid (Γ ⟹ Δ)) :
    Derives hyps (max (Sequent.depth (Γ ⟹ Δ)) 1)
      (2 ^ xs.length * (78 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1) +
        (2 * xs.length + Sequent.size (Γ ⟹ Δ)) + 4 * (xs.length + Sequent.size (Γ ⟹ Δ))))
      (Γ ⟹ Δ) := by
  /-- Case split on $x_1,\dots,x_q$: every $a\in\{0,1\}^q$ is the restriction of an assignment
  $\sigma$ (the variables are distinct), and the sequent is true under $\sigma$. -/
  refine Derives.caseSplit_uniform xs fun a ha => ?_
  obtain ⟨σ, rfl⟩ := exists_map_eq_of_nodup hnd ha
  exact Derives.of_eval_eq_true σ xs hΓ hΔ (hval σ)

-- HINT: `have h1 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN`,
-- `have h2 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N`,
-- `have h3 : q ≤ N ^ 5 * q := Nat.le_mul_of_pos_left q (by omega)`; the claim is
-- `6 * q + 5 * N ≤ 11 * (N ^ 5 * (q + 1))`: `nlinarith [h1, h2, h3]` (or expand with
-- `Nat.mul_add`, `Nat.mul_assoc` and `omega`, treating `N ^ 5 * q` and `N ^ 5` as atoms).
@[blueprint "aux:taut-size-inner"
  (statement := /-- For natural numbers $q$ and $N\ge1$:
    $78\,N^5(q+1)+(2q+N)+4(q+N)\le89\,N^5(q+1)$. -/)]
lemma tautSize_inner_le (q : ℕ) {N : ℕ} (hN : 0 < N) :
    78 * N ^ 5 * (q + 1) + (2 * q + N) + 4 * (q + N) ≤ 89 * N ^ 5 * (q + 1) := by
  have h1 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN
  have h2 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
  have h3 : q ≤ N ^ 5 * q := Nat.le_mul_of_pos_left q (by omega)
  nlinarith [h1, h2, h3]

-- HINT: `have h0 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN`,
-- `have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow`,
-- `have h2 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N`,
-- `have h3 : 3 + N ≤ 89 * N ^ 5 * (q + 1) := by nlinarith [h0, h2, Nat.zero_le (N ^ 5 * q)]`,
-- then `calc 3 + N ≤ 1 * (89 * N ^ 5 * (q + 1)) := by omega`
-- `  _ ≤ 2 ^ q * (89 * N ^ 5 * (q + 1)) := Nat.mul_le_mul_right _ h1`.
@[blueprint "aux:taut-size-zero"
  (statement := /-- For natural numbers $q$ and $N\ge1$:
    $3+N\le2^q\cdot89\,N^5(q+1)$. -/)]
lemma tautSize_zero_le (q : ℕ) {N : ℕ} (hN : 0 < N) :
    3 + N ≤ 2 ^ q * (89 * N ^ 5 * (q + 1)) := by
  have h0 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN
  have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have h2 : N ≤ N ^ 5 := Nat.le_self_pow (by norm_num) N
  have h3 : 3 + N ≤ 89 * N ^ 5 * (q + 1) := by nlinarith [h0, h2, Nat.zero_le (N ^ 5 * q)]
  calc 3 + N ≤ 1 * (89 * N ^ 5 * (q + 1)) := by omega
    _ ≤ 2 ^ q * (89 * N ^ 5 * (q + 1)) := Nat.mul_le_mul_right _ h1

@[blueprint "aux:taut-size-le"
  (statement := /-- For natural numbers $q'\le q$ and $N\ge1$:
    $2^{q'}\bigl(78\,N^5(q'+1)+(2q'+N)+4(q'+N)\bigr)\le2^q\cdot89\,N^5(q+1)$. -/)]
lemma tautSize_le {q' q N : ℕ} (hq : q' ≤ q) (hN : 0 < N) :
    2 ^ q' * (78 * N ^ 5 * (q' + 1) + (2 * q' + N) + 4 * (q' + N)) ≤
      2 ^ q * (89 * N ^ 5 * (q + 1)) :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hq)
    ((tautSize_inner_le q' hN).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hq)))

/-! ### The small-tautology lemma -/

@[blueprint "lem:taut"
  (statement := /-- \emph{Small tautologies.} Let $\Gamma\Rightarrow\Delta$ be a valid sequent
    and $x_1,\dots,x_q$ a list of variables (repetitions allowed) containing every variable of
    the formulas of $\Gamma$ and $\Delta$. Then, with $N=|\Gamma\Rightarrow\Delta|$ and for every
    set $\mathcal H$ of hypotheses,
    \[
      \mathsf{PTK}\bigl[\mathrm{dp}(\Gamma\Rightarrow\Delta),\ 2^q\cdot89\,N^5(q+1)\bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow\Delta .
    \]
    The depth of the derivation is the depth of the sequent (no new depth), and its size is
    $2^q$ times a polynomial of degree $5$ in the size of the sequent. -/)]
theorem Derives.of_valid (xs : List V) (hΓ : varsList Γ ⊆ xs) (hΔ : varsList Δ ⊆ xs)
    (hval : Sequent.Valid (Γ ⟹ Δ)) :
    Derives hyps (Sequent.depth (Γ ⟹ Δ))
      (2 ^ xs.length * (89 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1))) (Γ ⟹ Δ) := by
  classical
  have hN := Sequent.size_pos (Γ ⟹ Δ)
  rcases Nat.eq_zero_or_pos (Sequent.depth (Γ ⟹ Δ)) with h0 | hpos
  · /-- Depth $0$: all formulas are variables, and validity gives a variable $v$ on both
    sides; weaken the initial sequent $v\Rightarrow v$ (no literal $\neg x$ is needed). -/
    obtain ⟨v, hvΓ, hvΔ⟩ := Sequent.exists_var_mem_of_valid hval h0
    have a0 : Derives hyps (Sequent.depth (Γ ⟹ Δ)) 3 ([var v] ⟹ [var v]) :=
      Derives.rule₀_le (.ax (var v)) rfl rfl (by seq_arith) (by seq_arith)
    exact (a0.weaken_le (List.cons_subset.2 ⟨hvΓ, List.nil_subset _⟩)
      (List.cons_subset.2 ⟨hvΔ, List.nil_subset _⟩) le_rfl le_rfl).mono_bounds le_rfl
        (tautSize_zero_le xs.length hN)
  · /-- Depth $\ge1$: remove the repetitions from the list of variables (this does not
    increase $q$) and case split; the literals $\neg x$ have depth $1$. -/
    exact (Derives.of_valid_nodup (hyps := hyps) (List.nodup_dedup xs)
      (List.Subset.trans hΓ (List.subset_dedup xs))
      (List.Subset.trans hΔ (List.subset_dedup xs)) hval).mono_bounds
        (by omega) (tautSize_le (List.dedup_sublist xs).length_le hN)

@[blueprint "lem:taut-finset"
  (statement := /-- \emph{Small tautologies, a finite set of variables.} If
    $\Gamma\Rightarrow\Delta$ is valid and all its variables belong to a finite set $X$ of $q$
    variables, then
    $\mathsf{PTK}\bigl[\mathrm{dp}(\Gamma\Rightarrow\Delta),\ 2^q\cdot89\,N^5(q+1)\bigr]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$ with $N=|\Gamma\Rightarrow\Delta|$. -/)]
theorem Derives.of_valid_finset (X : Finset V) (hΓ : ∀ v ∈ varsList Γ, v ∈ X)
    (hΔ : ∀ v ∈ varsList Δ, v ∈ X) (hval : Sequent.Valid (Γ ⟹ Δ)) :
    Derives hyps (Sequent.depth (Γ ⟹ Δ))
      (2 ^ X.card * (89 * Sequent.size (Γ ⟹ Δ) ^ 5 * (X.card + 1))) (Γ ⟹ Δ) := by
  have key := Derives.of_valid (hyps := hyps) X.toList
    (fun v hv => Finset.mem_toList.2 (hΓ v hv)) (fun v hv => Finset.mem_toList.2 (hΔ v hv)) hval
  rwa [Finset.length_toList] at key

@[blueprint "lem:taut-fintype"
  (statement := /-- \emph{Small tautologies over finitely many variables.} If the type $V$ of
    variables is finite with $q$ elements, every valid sequent $\Gamma\Rightarrow\Delta$ of size
    $N$ satisfies
    $\mathsf{PTK}\bigl[\mathrm{dp}(\Gamma\Rightarrow\Delta),\ 2^q\cdot89\,N^5(q+1)\bigr]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.of_valid_fintype [Fintype V] (hval : Sequent.Valid (Γ ⟹ Δ)) :
    Derives hyps (Sequent.depth (Γ ⟹ Δ))
      (2 ^ Fintype.card V * (89 * Sequent.size (Γ ⟹ Δ) ^ 5 * (Fintype.card V + 1)))
      (Γ ⟹ Δ) := by
  have key := Derives.of_valid_finset (hyps := hyps) (Γ := Γ) (Δ := Δ) Finset.univ
    (fun v _ => Finset.mem_univ v) (fun v _ => Finset.mem_univ v) hval
  rwa [Finset.card_univ] at key

/-! ### Corollaries -/

@[blueprint "lem:taut-formula"
  (statement := /-- \emph{A valid formula.} If the formula $A$ is true under every assignment
    and its variables are among $x_1,\dots,x_q$, then
    $\mathsf{PTK}\bigl[\mathrm{dp}(A),\ 2^q\cdot89\,(|A|+1)^5(q+1)\bigr]\vdash_{\mathcal H}\
    \Rightarrow A$. -/)]
theorem Derives.of_valid_formula (xs : List V) {A : Formula V} (hA : A.vars ⊆ xs)
    (hval : ∀ σ : V → Bool, A.eval σ = true) :
    Derives hyps A.depth (2 ^ xs.length * (89 * (A.size + 1) ^ 5 * (xs.length + 1)))
      ([] ⟹ [A]) := by
  have key := Derives.of_valid (hyps := hyps) xs (Γ := []) (Δ := [A]) (by simp)
    (by simpa using hA)
    (fun σ => (Sequent.eval_eq_true_iff σ _).2 fun _ => ⟨A, by simp, hval σ⟩)
  have hsz : Sequent.size ([] ⟹ [A]) = A.size + 1 := by seq_arith
  rw [hsz] at key
  exact key.mono_bounds (by seq_arith) le_rfl

@[blueprint "lem:taut-imp"
  (statement := /-- \emph{A valid implication.} If every assignment that makes $A$ true makes
    $B$ true, and the variables of $A$ and $B$ are among $x_1,\dots,x_q$, then
    $\mathsf{PTK}\bigl[\max(\mathrm{dp}(A),\mathrm{dp}(B)),\ 2^q\cdot89\,(|A|+|B|+1)^5(q+1)\bigr]
    \vdash_{\mathcal H}A\Rightarrow B$. -/)]
theorem Derives.of_imp (xs : List V) {A B : Formula V} (hA : A.vars ⊆ xs) (hB : B.vars ⊆ xs)
    (h : ∀ σ : V → Bool, A.eval σ = true → B.eval σ = true) :
    Derives hyps (max A.depth B.depth)
      (2 ^ xs.length * (89 * (A.size + B.size + 1) ^ 5 * (xs.length + 1))) ([A] ⟹ [B]) := by
  have key := Derives.of_valid (hyps := hyps) xs (Γ := [A]) (Δ := [B]) (by simpa using hA)
    (by simpa using hB)
    (fun σ => (Sequent.eval_eq_true_iff σ _).2 fun hall =>
      ⟨B, by simp, h σ (hall A (by simp))⟩)
  have hsz : Sequent.size ([A] ⟹ [B]) = A.size + B.size + 1 := by seq_arith
  rw [hsz] at key
  exact key.mono_bounds (by seq_arith) le_rfl

@[blueprint "lem:taut-equiv"
  (statement := /-- \emph{A valid equivalence.} If $A$ and $B$ have the same truth value under
    every assignment and their variables are among $x_1,\dots,x_q$, then both sequents
    $A\Rightarrow B$ and $B\Rightarrow A$ have PTK derivations (from any hypotheses) of depth
    $\max(\mathrm{dp}(A),\mathrm{dp}(B))$ and size $2^q\cdot89\,(|A|+|B|+1)^5(q+1)$. -/)]
theorem Derives.of_equiv (xs : List V) {A B : Formula V} (hA : A.vars ⊆ xs) (hB : B.vars ⊆ xs)
    (h : ∀ σ : V → Bool, A.eval σ = B.eval σ) :
    Derives hyps (max A.depth B.depth)
        (2 ^ xs.length * (89 * (A.size + B.size + 1) ^ 5 * (xs.length + 1))) ([A] ⟹ [B]) ∧
      Derives hyps (max A.depth B.depth)
        (2 ^ xs.length * (89 * (A.size + B.size + 1) ^ 5 * (xs.length + 1))) ([B] ⟹ [A]) := by
  refine ⟨Derives.of_imp xs hA hB fun σ hσ => by rw [← h σ]; exact hσ, ?_⟩
  refine (Derives.of_imp (hyps := hyps) xs hB hA fun σ hσ => by rw [h σ]; exact hσ).mono_bounds
    (by omega) (le_of_eq ?_)
  rw [Nat.add_comm B.size A.size]

@[blueprint "lem:taut-unsat"
  (statement := /-- \emph{An unsatisfiable list of formulas.} If under every assignment some
    formula of $\Gamma$ is false, and the variables of $\Gamma$ are among $x_1,\dots,x_q$, then
    $\mathsf{PTK}\bigl[\mathrm{dp}(\Gamma),\ 2^q\cdot89\,(|\Gamma|+1)^5(q+1)\bigr]
    \vdash_{\mathcal H}\Gamma\Rightarrow$. -/)]
theorem Derives.of_unsat (xs : List V) (hΓ : varsList Γ ⊆ xs)
    (h : ∀ σ : V → Bool, ∃ A ∈ Γ, A.eval σ = false) :
    Derives hyps (depthList Γ) (2 ^ xs.length * (89 * (sizeList Γ + 1) ^ 5 * (xs.length + 1)))
      (Γ ⟹ []) := by
  have key := Derives.of_valid (hyps := hyps) xs (Γ := Γ) (Δ := []) hΓ (by simp)
    (fun σ => (Sequent.eval_eq_true_iff σ _).2 fun hall => by
      obtain ⟨A, hA, hAf⟩ := h σ
      rw [hall A hA] at hAf
      cases hAf)
  have hsz : Sequent.size (Γ ⟹ []) = sizeList Γ + 1 := by seq_arith
  rw [hsz] at key
  exact key.mono_bounds (by seq_arith) le_rfl

end PTK

end TC0SubExp
