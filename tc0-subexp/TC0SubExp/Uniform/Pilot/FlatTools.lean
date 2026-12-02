import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.SumLawsCount

/-!
# Flat generators: definitions and correctness (stage U3, part E)

Two generators of the pilot and of the twins are recursions on the tree of a formula (or use an
abstract generator on a type that depends on the input), and no polynomial-time certificate
can be stated for them. This file defines their **flat** versions, every one a `flatMap` over
the subformula occurrences of a formula or a fixed generator followed by a substitution, and
proves that they realize the statements of the generators they replace. The certificates are in
`Pilot/FormulaModel.lean`; this file sits below the twins (`Arith/SumLawsCount.lean` imports
it), so that the twins use the flat generators.

* `Formula.subformulas`: the subformula occurrences in pre-order. Reversed, every occurrence
  comes after the occurrences below it.
* `PTK.evalGenFlat σ xs C`: the evaluation generator. At a threshold node the lines of the
  pilot's `evalThr.gen`, with the derivation of each argument replaced by its conclusion, one
  line (`evalConcl`): that line is a line of the derivation of the argument, which comes
  earlier. `PTK.Realizes.eval_aux_flat` is `Realizes.eval_aux` with the same bounds.
* `PTK.tautNodupGenFlat`: the pilot's small-tautology generator `tautNodupGen` (case split and
  evaluation) with the flat evaluation generator; `Realizes.of_valid_nodup_flat`, the same
  bounds.
* `ArithImpl.tallyAddCoverFlat.gen X a b`: the cover of the minterms of a block, from
  `tautNodupGenFlat` on the atoms `0, …, b - 1` in `ℕ`, substituted.
  `ArithImpl.tallyAdd_cover_realizes_flat` is `tallyAdd_cover_realizes` with the same bounds and
  without a tautology generator.
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Subformula occurrences -/

namespace Formula

variable {V : Type u}

mutual
/-- The subformula occurrences of a formula in pre-order: the formula, then the occurrences of
its arguments from left to right. -/
@[blueprint "uni:formula-subformulas"
  (statement := /-- The list $\mathrm{sub}(C)$ of the subformula occurrences of a formula $C$
    in pre-order: $\mathrm{sub}(v)=(v)$, $\mathrm{sub}(\neg A)=(\neg A)\,\mathrm{sub}(A)$ and
    $\mathrm{sub}(T_j(A_1,\dots,A_m))=(T_j(A_1,\dots,A_m))\,\mathrm{sub}(A_1)\cdots
    \mathrm{sub}(A_m)$. -/)]
def subformulas : Formula V → List (Formula V)
  | var v => [var v]
  | neg A => neg A :: subformulas A
  | thr j As => thr j As :: subformulasList As
/-- The subformula occurrences of the formulas of a list (companion of `subformulas`). -/
def subformulasList : List (Formula V) → List (Formula V)
  | [] => []
  | A :: As => subformulas A ++ subformulasList As
end

theorem subformulasList_eq_flatMap (As : List (Formula V)) :
    subformulasList As = As.flatMap subformulas := by
  induction As with
  | nil => rw [subformulasList, List.flatMap_nil]
  | cons A As ih => rw [subformulasList, ih, List.flatMap_cons]

@[simp] theorem subformulas_var (v : V) : subformulas (var v) = [var v] := by
  rw [subformulas]

@[simp] theorem subformulas_neg (A : Formula V) :
    subformulas (neg A) = neg A :: subformulas A := by
  rw [subformulas]

@[simp] theorem subformulas_thr (j : ℕ) (As : List (Formula V)) :
    subformulas (thr j As) = thr j As :: As.flatMap subformulas := by
  rw [subformulas, subformulasList_eq_flatMap]

/-- A `flatMap` over the reversed occurrences of a negation: the occurrences of the argument,
then the node. -/
theorem flatMap_subformulas_neg {β : Type*} (f : Formula V → List β) (A : Formula V) :
    (neg A).subformulas.reverse.flatMap f = A.subformulas.reverse.flatMap f ++ f (neg A) := by
  simp

/-- A `flatMap` over the reversed occurrences of a threshold: the occurrences of the arguments
from the last to the first, then the node. -/
theorem flatMap_subformulas_thr {β : Type*} (f : Formula V → List β) (j : ℕ)
    (As : List (Formula V)) :
    (thr j As).subformulas.reverse.flatMap f =
      As.reverse.flatMap (fun A => A.subformulas.reverse.flatMap f) ++ f (thr j As) := by
  simp [List.reverse_flatMap, List.flatMap_assoc]

end Formula

/-! ### The evaluation generator, as a `flatMap` over the subformulas -/

namespace PTK

section EvalFlat

variable {V : Type u}

/-- The conclusion of the evaluation lemma for `A` under the literals `Λ`: `Λ ⟹ A` if `A` is
true under `σ`, `A, Λ ⟹` otherwise. -/
def evalConcl (σ : V → Bool) (Λ : List (Formula V)) (A : Formula V) : Sequent V :=
  if eval σ A = true then Λ ⟹ [A] else A :: Λ ⟹ []

theorem lits_map (xs : List V) (σ : V → Bool) :
    lits xs (xs.map σ) = xs.map fun v => ofLit (v, σ v) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [lits, ofClause, List.map_cons, List.zip_cons_cons] at ih ⊢
    rw [ih]

variable [DecidableEq V]

/-- The lines of the evaluation generator at one node: for a variable the whole derivation; for
a negation the negation rule (its premise is the last line of the argument's derivation); for a
threshold the steps of `evalThr.gen`, with the conclusion of each argument (one line) in place
of its derivation. -/
def evalNode (σ : V → Bool) (xs : List V) : Formula V → Derivation V
  | var v => evalGen σ xs (var v)
  | neg A => if eval σ A = true then negL.gen A (lits xs (xs.map σ)) [] []
    else negR.gen A (lits xs (xs.map σ)) [] []
  | thr j As => evalThr.gen σ (lits xs (xs.map σ)) As
      (As.map fun A => [evalConcl σ (lits xs (xs.map σ)) A]) j

/-- **The evaluation generator, restated**: the lines of every subformula occurrence, every
occurrence after the occurrences below it (the reversed pre-order). -/
@[blueprint "uni:eval-gen-flat"
  (statement := /-- The \emph{flat evaluation generator}
    $\mathrm{eval}^\flat_\sigma(x;C)$: the concatenation, over the subformula occurrences $B$
    of $C$ in reversed pre-order (every occurrence after the occurrences below it), of the lines
    of $\mathrm{eval}_\sigma(x;\cdot)$ at the node $B$, with the derivation of each argument
    replaced by its conclusion (one line). -/)]
def evalGenFlat (σ : V → Bool) (xs : List V) (C : Formula V) : Derivation V :=
  C.subformulas.reverse.flatMap (evalNode σ xs)

theorem evalGenFlat_var (σ : V → Bool) (xs : List V) (v : V) :
    evalGenFlat σ xs (var v) = evalGen σ xs (var v) := by
  simp [evalGenFlat, evalNode]

theorem evalGenFlat_neg (σ : V → Bool) (xs : List V) (A : Formula V) :
    evalGenFlat σ xs (neg A) = evalGenFlat σ xs A ++ evalNode σ xs (neg A) := by
  simp [evalGenFlat]

theorem evalGenFlat_thr (σ : V → Bool) (xs : List V) (j : ℕ) (As : List (Formula V)) :
    evalGenFlat σ xs (thr j As) =
      As.reverse.flatMap (evalGenFlat σ xs) ++ evalNode σ xs (thr j As) :=
  flatMap_subformulas_thr _ j As

omit [DecidableEq V] in
theorem negL.gen_eq (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    negL.gen A Γ Δ π = π ++ negL.gen A Γ Δ [] := by
  simp [negL.gen, negL.pack, genRule₁]

omit [DecidableEq V] in
theorem negR.gen_eq (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    negR.gen A Γ Δ π = π ++ negR.gen A Γ Δ [] := by
  simp [negR.gen, negR.pack, genRule₁]

/-- At a negation the pilot's generator is the flat one applied to the argument's generator. -/
theorem evalGen_neg_eq (σ : V → Bool) (xs : List V) (A : Formula V) :
    evalGen σ xs (neg A) = evalGen σ xs A ++ evalNode σ xs (neg A) := by
  rw [evalGen, evalNode]
  split
  · exact negL.gen_eq _ _ _ _
  · exact negR.gen_eq _ _ _ _

omit [DecidableEq V] in
theorem evalConcl_size_le (σ : V → Bool) (xs : List V) (A : Formula V) :
    (evalConcl σ (lits xs (xs.map σ)) A).size ≤ A.size + 2 * xs.length + 1 := by
  have h := sizeList_lits_le xs (xs.map σ)
  unfold evalConcl
  split <;> simp only [Sequent.size, sizeList_cons, sizeList_nil] <;> omega

omit [DecidableEq V] in
theorem sum_evalConcl_size_le (σ : V → Bool) (xs : List V) (As : List (Formula V)) :
    (As.map fun A => (evalConcl σ (lits xs (xs.map σ)) A).size).sum ≤
      sizeList As * (2 * xs.length + 2) := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.sum_cons, sizeList_cons]
    have h := evalConcl_size_le σ xs A
    have hA := size_pos A
    nlinarith

/-- The bound of a threshold node of the flat generator: the arguments, their conclusions and
the steps of the threshold. -/
theorem evalFlat_thr_size_le {n q S₁ S₂ O : ℕ} (h₁ : S₁ ≤ 78 * n ^ 5 * (q + 1))
    (h₂ : S₂ ≤ n * (2 * q + 2)) (h₃ : O ≤ 78 * (n + 1) ^ 4 * (q + 1)) :
    S₁ + (S₂ + O) ≤ 78 * (n + 1) ^ 5 * (q + 1) := by
  have h4 : n ^ 4 + 1 ≤ (n + 1) ^ 4 := by
    have : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
    omega
  have h5 : n ^ 5 + n + (n + 1) ^ 4 ≤ (n + 1) ^ 5 := by
    have e1 : (n + 1) ^ 5 = n * (n + 1) ^ 4 + (n + 1) ^ 4 := by ring
    have e2 : n ^ 5 + n = n * (n ^ 4 + 1) := by ring
    rw [e1, e2]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left n h4) _
  have h6 : 78 * (n ^ 5 + n + (n + 1) ^ 4) * (q + 1) ≤ 78 * (n + 1) ^ 5 * (q + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 78 h5)
  have h7 : n * (2 * q + 2) ≤ 78 * n * (q + 1) := by nlinarith
  nlinarith

/-- **The evaluation lemma with the flat generator** (`Realizes.eval_aux` of `Pilot/TautEval.lean`,
the same bounds). The induction of the library: at a threshold the derivations of the arguments
come first and realize their conclusions; the steps of the threshold use those conclusions as
lines (the repeated conclusion of each argument is justified as its first occurrence). -/
@[blueprint "uni:realizes-eval-flat"
  (statement := /-- \emph{Evaluation, with the flat generator.} Under the hypotheses of the
    evaluation lemma (a list $x_1,\dots,x_q$ of variables containing all variables of $C$), with
    $d=\max(\mathrm{dp}(C),1)$ and $s=78\,|C|^5(q+1)$, the list
    $\mathrm{eval}^\flat_\sigma(x;C)$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\lambda_\sigma\Rightarrow C$ if $\sigma(C)=1$, and
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}C,\lambda_\sigma\Rightarrow$ if $\sigma(C)=0$. -/)]
theorem Realizes.eval_aux_flat {hyps : Set (Sequent V)} (σ : V → Bool) (xs : List V)
    (C : Formula V) (hC : C.vars ⊆ xs) :
    (C.eval σ = true → Realizes (evalGenFlat σ xs C) hyps (max C.depth 1)
        (78 * C.size ^ 5 * (xs.length + 1)) (lits xs (xs.map σ) ⟹ [C])) ∧
      (C.eval σ = false → Realizes (evalGenFlat σ xs C) hyps (max C.depth 1)
        (78 * C.size ^ 5 * (xs.length + 1)) (C :: lits xs (xs.map σ) ⟹ [])) := by
  /-- Induction on the formula. -/
  have hΛs := sizeList_lits_le xs (xs.map σ)
  have hΛd := depthList_lits_le xs (xs.map σ)
  induction C with
  | var v =>
    /-- A variable: the pilot's generator. -/
    rw [evalGenFlat_var]
    exact Realizes.eval_aux σ xs (var v) hC
  | neg A ih =>
    /-- A negation: negation right resp. left on the derivation for $A$. -/
    obtain ⟨iht, ihf⟩ := ih (by simpa using hC)
    have hsz := evalNeg_size_le A.size xs.length (sizeList (lits xs (xs.map σ))) hΛs
    rw [evalGenFlat_neg, evalNode]
    constructor
    · intro h
      have hA : A.eval σ = false := by simpa using h
      rw [ite_eq_right (by simp [hA]), ← negR.gen_eq]
      exact (ihf hA).negR.mono_bounds (by seq_arith) (by seq_arith)
    · intro h
      have hA : A.eval σ = true := by simpa using h
      rw [ite_eq_left hA, ← negL.gen_eq]
      exact (iht hA).negL.mono_bounds (by seq_arith) (by seq_arith)
  | thr j As ih =>
    /-- A threshold: the derivations of the arguments (induction hypothesis) realize their
    conclusions; the steps of the threshold, with the conclusions as hypotheses, are chained
    after them. -/
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = lits xs (xs.map σ) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = depthList As + 1 := ⟨_, rfl⟩
    rw [← hΛ] at hΛs hΛd ⊢
    have hch : ∀ A ∈ As.reverse, Realizes (evalGenFlat σ xs A) hyps D
        (78 * A.size ^ 5 * (xs.length + 1)) (evalConcl σ Λ A) := by
      intro A hA
      rw [List.mem_reverse] at hA
      have hdA := depth_le_depthList hA
      obtain ⟨iht, ihf⟩ := ih A hA (List.Subset.trans (vars_subset_of_mem j hA) hC)
      rw [← hΛ] at iht ihf
      unfold evalConcl
      split
      · next h => exact (iht h).mono_bounds (by omega) le_rfl
      · next h => exact (ihf (by simpa using h)).mono_bounds (by omega) le_rfl
    have hB := realizesAll_flatMap As.reverse hch
    obtain ⟨H, hH⟩ : ∃ H : Set (Sequent V),
        H = hyps ∪ {P | P ∈ As.reverse.map (evalConcl σ Λ)} := ⟨_, rfl⟩
    have hone : ∀ A ∈ As, Realizes [evalConcl σ Λ A] H D (evalConcl σ Λ A).size
        (evalConcl σ Λ A) := by
      intro A hA
      have hmem : evalConcl σ Λ A ∈ H := by
        rw [hH]
        exact Or.inr (List.mem_map.2 ⟨A, List.mem_reverse.2 hA, rfl⟩)
      have hdA := depth_le_depthList hA
      refine (Realizes.of_hyp hmem).mono_bounds ?_ le_rfl
      unfold evalConcl
      split <;> simp only [Sequent.depth_mk, depthList_cons, depthList_nil] <;> omega
    have hAs : List.Forall₂ (fun (ρ : Derivation V) (A : Formula V) =>
        (A.eval σ = true → Realizes ρ H D (evalConcl σ Λ A).size (Λ ⟹ [A])) ∧
        (A.eval σ = false → Realizes ρ H D (evalConcl σ Λ A).size (A :: Λ ⟹ [])))
        (As.map fun A => [evalConcl σ Λ A]) As := by
      rw [List.forall₂_map_left_iff, List.forall₂_same]
      intro A hA
      have h0 := hone A hA
      constructor
      · intro h
        have e : evalConcl σ Λ A = (Λ ⟹ [A]) := ite_eq_left h
        rw [e] at h0 ⊢
        exact h0
      · intro h
        have e : evalConcl σ Λ A = (A :: Λ ⟹ []) := ite_eq_right (by simp [h])
        rw [e] at h0 ⊢
        exact h0
    have key := Realizes.eval_thr_aux (hyps := H) (e := fun A => (evalConcl σ Λ A).size)
      (q := xs.length) (d := D) (by omega) hΛs hD.ge hAs j
    have hsize : (As.reverse.map fun A => 78 * A.size ^ 5 * (xs.length + 1)).sum +
        ((As.map fun A => (evalConcl σ Λ A).size).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * xs.length + 3))) ≤
        78 * (thr j As).size ^ 5 * (xs.length + 1) := by
      rw [size_thr, List.map_reverse, List.sum_reverse]
      refine evalFlat_thr_size_le (sum_map_evalSize_le As xs.length) ?_
        (evalThr_overhead_le xs.length (length_le_sizeList As))
      rw [hΛ]
      exact sum_evalConcl_size_le σ xs As
    have hdepth : D ≤ max (thr j As).depth 1 := by rw [hD]; seq_arith
    rw [evalGenFlat_thr, evalNode, ← hΛ]
    constructor
    · intro h
      exact (Realizes.chain_all hB (hH ▸ key.1 (by simpa using h))).mono_bounds hdepth hsize
    · intro h
      exact (Realizes.chain_all hB (hH ▸ key.2 (by simpa using h))).mono_bounds hdepth hsize

/-- Evaluation, true case, with the flat generator (`Realizes.eval_true`). -/
theorem Realizes.eval_true_flat {hyps : Set (Sequent V)} (σ : V → Bool) (xs : List V)
    {C : Formula V} (hC : C.vars ⊆ xs) (h : C.eval σ = true) :
    Realizes (evalGenFlat σ xs C) hyps (max C.depth 1) (78 * C.size ^ 5 * (xs.length + 1))
      (lits xs (xs.map σ) ⟹ [C]) :=
  (Realizes.eval_aux_flat σ xs C hC).1 h

/-- Evaluation, false case, with the flat generator (`Realizes.eval_false`). -/
theorem Realizes.eval_false_flat {hyps : Set (Sequent V)} (σ : V → Bool) (xs : List V)
    {C : Formula V} (hC : C.vars ⊆ xs) (h : C.eval σ = false) :
    Realizes (evalGenFlat σ xs C) hyps (max C.depth 1) (78 * C.size ^ 5 * (xs.length + 1))
      (C :: lits xs (xs.map σ) ⟹ []) :=
  (Realizes.eval_aux_flat σ xs C hC).2 h

end EvalFlat

/-! ### The small-tautology generator with the flat evaluation -/

section TautFlat

variable {V : Type u} [DecidableEq V] {Γ Δ : List (Formula V)} {hyps : Set (Sequent V)}

/-- `ofEvalEqTrue.gen` (`Pilot/Taut.lean`) with the flat evaluation generator: the first formula
of `Γ` that is false under `σ`, or else the first formula of `Δ` that is true, is evaluated,
and the last line is weakened to `λ_σ, Γ ⟹ Δ`. -/
def ofEvalEqTrueFlat.gen (σ : V → Bool) (xs : List V) (Γ Δ : List (Formula V)) :
    Derivation V :=
  match Γ.find? fun A => !A.eval σ with
  | some A =>
    weakenLe.gen (A :: lits xs (xs.map σ)) [] (lits xs (xs.map σ) ++ Γ) Δ (evalGenFlat σ xs A)
  | none =>
    match Δ.find? fun B => B.eval σ with
    | some B =>
      weakenLe.gen (lits xs (xs.map σ)) [B] (lits xs (xs.map σ) ++ Γ) Δ (evalGenFlat σ xs B)
    | none => []

/-- `Realizes.of_eval_eq_true` (`Pilot/Taut.lean`) with the flat evaluation generator, the same
bounds. -/
theorem Realizes.of_eval_eq_true_flat (σ : V → Bool) (xs : List V)
    (hΓ : varsList Γ ⊆ xs) (hΔ : varsList Δ ⊆ xs) (h : Sequent.eval σ (Γ ⟹ Δ) = true) :
    Realizes (ofEvalEqTrueFlat.gen σ xs Γ Δ) hyps (max (Sequent.depth (Γ ⟹ Δ)) 1)
      (78 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1) +
        (2 * xs.length + Sequent.size (Γ ⟹ Δ)))
      (lits xs (xs.map σ) ++ Γ ⟹ Δ) := by
  have hdep := depth_lits_append_le xs (xs.map σ) Γ Δ
  have hsz := size_lits_append_le xs (xs.map σ) Γ Δ
  rw [ofEvalEqTrueFlat.gen]
  cases hfa : Γ.find? fun A => !A.eval σ with
  | some A =>
    /-- Some $A\in\Gamma$ is false under $\sigma$: evaluate it and weaken. -/
    have hA : A ∈ Γ := List.mem_of_find?_eq_some hfa
    have hAf : A.eval σ = false := by simpa using List.find?_some hfa
    obtain ⟨hAd, hAs⟩ := Sequent.le_of_mem_ante Δ hA
    have e := (Realizes.eval_false_flat (hyps := hyps) σ xs
      (List.Subset.trans (vars_subset_varsList hA) hΓ) hAf).mono_bounds
        (max_le_max hAd le_rfl) (evalSize_mono xs.length hAs)
    exact e.weaken_le
      (List.cons_subset.2 ⟨List.mem_append_right _ hA, List.subset_append_left _ _⟩)
      (List.nil_subset _) hdep hsz
  | none =>
    cases hfb : Δ.find? fun B => B.eval σ with
    | some B =>
      /-- Some $B\in\Delta$ is true under $\sigma$: evaluate it and weaken. -/
      have hB : B ∈ Δ := List.mem_of_find?_eq_some hfb
      have hBt : B.eval σ = true := List.find?_some hfb
      obtain ⟨hBd, hBs⟩ := Sequent.le_of_mem_succ Γ hB
      have e := (Realizes.eval_true_flat (hyps := hyps) σ xs
        (List.Subset.trans (vars_subset_varsList hB) hΔ) hBt).mono_bounds
          (max_le_max hBd le_rfl) (evalSize_mono xs.length hBs)
      exact e.weaken_le (List.subset_append_left _ _)
        (List.cons_subset.2 ⟨hB, List.nil_subset _⟩) hdep hsz
    | none =>
      /-- Otherwise the sequent would be false under $\sigma$. -/
      exfalso
      rcases Sequent.exists_of_eval_eq_true h with ⟨A, hA, hAf⟩ | ⟨B, hB, hBt⟩
      · have := List.find?_eq_none.1 hfa A hA
        simp [hAf] at this
      · exact List.find?_eq_none.1 hfb B hB hBt

/-- `tautNodupGen` (`Pilot/Taut.lean`) with the flat evaluation generator: the case split on
`xs`, with the derivation of `ofEvalEqTrueFlat.gen` for each assignment. -/
def tautNodupGenFlat (xs : List V) (Γ Δ : List (Formula V)) : Derivation V :=
  caseSplit.gen Γ Δ xs fun a => ofEvalEqTrueFlat.gen (assignOf xs a) xs Γ Δ

/-- `Realizes.of_valid_nodup` (`Pilot/Taut.lean`) with the flat evaluation generator, the same
bounds. -/
theorem Realizes.of_valid_nodup_flat {xs : List V} (hnd : xs.Nodup)
    (hΓ : varsList Γ ⊆ xs) (hΔ : varsList Δ ⊆ xs) (hval : Sequent.Valid (Γ ⟹ Δ)) :
    Realizes (tautNodupGenFlat xs Γ Δ) hyps (max (Sequent.depth (Γ ⟹ Δ)) 1)
      (2 ^ xs.length * (78 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1) +
        (2 * xs.length + Sequent.size (Γ ⟹ Δ)) + 4 * (xs.length + Sequent.size (Γ ⟹ Δ))))
      (Γ ⟹ Δ) := by
  refine Realizes.caseSplit_uniform xs fun a ha => ?_
  have h := Realizes.of_eval_eq_true_flat (hyps := hyps) (assignOf xs a) xs hΓ hΔ (hval _)
  rwa [map_assignOf hnd ha] at h

end TautFlat

end PTK

/-! ### The cover of the minterms of a block, over variables in `ℕ` -/

namespace ArithImpl

open PTK

/-- The abstract minterm for the value `ξ` over the atoms `0, …, b - 1`, as variables in `ℕ`
(the erased form of `tallyAddAtomMinterm`, whose variables are `Fin b`). -/
def tallyAddAtomMintermN (b ξ : ℕ) : Formula ℕ :=
  Formula.and ((List.range b).map fun j => if ξ.testBit j then var j else neg (var j))

/-- The succedent of the cover of the abstract minterms over `b` atoms in `ℕ`. -/
def tallyAddCoverN (b : ℕ) : List (Formula ℕ) :=
  (List.range (2 ^ b)).map (tallyAddAtomMintermN b)

/-- The substitution of the bits of the block `[a, a + b)` for the atoms `0, …, b - 1`. -/
def blockSubst {V : Type u} (X : BitSeq V) (a b : ℕ) : ℕ → Formula V :=
  fun j => if j < b then X (a + j) else top

/-- **The concrete generator of the cover of the minterms** (replaces `τ b` on
`tallyAddCoverLaw b`): the case split of the small-tautology generator with the flat
evaluation (`PTK.tautNodupGenFlat`) on the atoms `0, …, b - 1` in `ℕ`, then the bits of the
block substituted into every line. -/
@[blueprint "uni:tally-add-cover-flat-gen"
  (statement := /-- The generator of the cover of the minterms of the block $[a,a+b)$ of $X$:
    the case split on the atoms $0,\dots,b-1$ (variables in $\mathbb N$) of the
    small-tautology generator for $\Rightarrow\mu_0,\dots,\mu_{2^b-1}$, with $X_{a+j}$
    substituted for the atom $j$ in every line. -/)]
def tallyAddCoverFlat.gen {V : Type u} (X : BitSeq V) (a b : ℕ) : PTK.Derivation V :=
  (PTK.tautNodupGenFlat (List.range b) [] (tallyAddCoverN b)).map
    (Sequent.subst (blockSubst X a b))

/-- The literals of a minterm, indexed by `range b` instead of `Fin b`. -/
theorem tallyAddLits_eq_range {V : Type u} (X : BitSeq V) (a b ξ : ℕ) :
    (List.finRange b).map (fun j : Fin b => if ξ.testBit j then X (a + j) else neg (X (a + j))) =
      (List.range b).map fun j => if ξ.testBit j then X (a + j) else neg (X (a + j)) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The substituted cover is the cover of the minterms of the block. -/
theorem tallyAddCoverN_subst {V : Type u} (X : BitSeq V) (a b : ℕ) :
    (tallyAddCoverN b).map (Formula.subst (blockSubst X a b)) =
      (List.range (2 ^ b)).map (tallyAddMinterm X a b) := by
  simp only [tallyAddCoverN, List.map_map]
  refine List.map_congr_left fun ξ _ => ?_
  simp only [Function.comp_apply, tallyAddAtomMintermN, tallyAddMinterm,
    Formula.and, Formula.subst_thr, List.map_map, tallyAddLits_eq_range]
  rw [List.length_map, List.length_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hjb : j < b := List.mem_range.1 hj
  simp only [Function.comp_apply]
  split <;> simp [blockSubst, hjb]

/-- An abstract minterm over `b` atoms in `ℕ` has size `≤ 2b + 1` and depth `≤ 2`. -/
theorem tallyAddAtomMintermN_bdd (b ξ : ℕ) :
    (tallyAddAtomMintermN b ξ).size ≤ 2 * b + 1 ∧ (tallyAddAtomMintermN b ξ).depth ≤ 2 := by
  have hlit : ∀ j : ℕ,
      (if ξ.testBit j then var j else neg (var j)).size ≤ 2 ∧
        (if ξ.testBit j then var j else neg (var j)).depth ≤ 1 := by
    intro j
    split
    · rw [size_var, depth_var]
      omega
    · rw [size_neg, depth_neg, size_var, depth_var]
      omega
  have h1 := sizeList_map_le (List.range b)
    (fun j : ℕ => if ξ.testBit j then var j else neg (var j)) (M := 2)
    fun j _ => (hlit j).1
  have h2 : depthList ((List.range b).map fun j : ℕ =>
      if ξ.testBit j then var j else neg (var j)) ≤ 1 :=
    depthList_le_iff.2 fun A hA => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
      exact (hlit j).2
  rw [List.length_range] at h1
  rw [tallyAddAtomMintermN, Formula.and, size_thr, depth_thr]
  omega

/-- The variables of the cover over `b` atoms are among `0, …, b - 1`. -/
theorem varsList_tallyAddCoverN_subset (b : ℕ) :
    varsList (tallyAddCoverN b) ⊆ List.range b := by
  intro v hv
  rw [tallyAddCoverN, mem_varsList] at hv
  obtain ⟨A, hA, hvA⟩ := hv
  obtain ⟨ξ, -, rfl⟩ := List.mem_map.1 hA
  rw [tallyAddAtomMintermN, Formula.and, vars_thr, mem_varsList] at hvA
  obtain ⟨B, hB, hvB⟩ := hvA
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hB
  split at hvB <;> simp_all

/-- The cover over `b` atoms in `ℕ` is valid. -/
theorem tallyAddCoverN_valid (b : ℕ) : Sequent.Valid ([] ⟹ tallyAddCoverN b) := by
  intro σ
  rw [Sequent.eval_eq_true_iff]
  intro _
  refine ⟨_, List.mem_map.2 ⟨Nat.ofBits fun j : Fin b => σ j,
    List.mem_range.2 (Nat.ofBits_lt_two_pow _), rfl⟩, ?_⟩
  rw [tallyAddAtomMintermN, Formula.eval_and, List.all_eq_true]
  intro A hA
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
  have hjb : j < b := List.mem_range.1 hj
  have ht : (Nat.ofBits fun j : Fin b => σ j).testBit j = σ j := by
    rw [Nat.testBit_ofBits_lt _ _ hjb]
  rw [ht]
  cases h : σ j <;> simp [h]

/-- **The cover of the minterms with the flat generator** (`tallyAdd_cover_realizes` of
`Arith/SumLawsCount.lean`, the same bounds, without a generator of the small-tautology
lemma). -/
@[blueprint "uni:tally-add-cover-realizes-flat"
  (statement := /-- If the bits $X_{a+j}$, $j<b$, have size $\le M$ and depth $\le e$ and
    $2^b\le m$, then $\mathrm{cover}^\flat(X;a;b)$ realizes
    $\mathsf{PTK}[e+4,\ m\cdot2866\,(m(2m+1)+m+2)^6(M+1)]\vdash_{\mathcal H}
    {\Rightarrow}\mu_0,\dots,\mu_{2^b-1}$ for the minterms of the block $[a,a+b)$. -/)]
theorem tallyAdd_cover_realizes_flat {V : Type u} {hyps : Set (Sequent V)} {X : BitSeq V}
    {a b m M e : ℕ} (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e)
    (hb : 2 ^ b ≤ m) :
    Realizes (tallyAddCoverFlat.gen X a b) hyps (e + 4)
      (m * (2866 * (m * (2 * m + 1) + 1 + m + 1) ^ 6) * (M + 1))
      ([] ⟹ (List.range (2 ^ b)).map (tallyAddMinterm X a b)) := by
  /-- The small-tautology lemma on the atoms $0,\dots,b-1$, then the substitution. -/
  have key := Realizes.of_valid_nodup_flat (hyps := (∅ : Set (Sequent ℕ))) (List.nodup_range)
    (Γ := []) (by simp) (varsList_tallyAddCoverN_subset b) (tallyAddCoverN_valid b)
  have hθ : ∀ j, (blockSubst X a b j).size ≤ M + 1 ∧ (blockSubst X a b j).depth ≤ e + 1 := by
    intro j
    unfold blockSubst
    split
    · next h => exact ⟨(hX j h).1.trans (Nat.le_succ M), (hX j h).2.trans (Nat.le_succ e)⟩
    · simp
  have hs := key.subst_of_forall_mem (hyps' := hyps) (θ := blockSubst X a b) (M := M + 1)
    (e := e + 1) (fun j => (hθ j).1) (Nat.succ_pos M) (fun j => (hθ j).2) (by simp)
  rw [Sequent.subst_mk, List.map_nil, tallyAddCoverN_subst] at hs
  have hsz : Sequent.size ([] ⟹ tallyAddCoverN b) ≤ 2 ^ b * (2 * b + 1) + 1 := by
    have h1 := sizeList_map_le (List.range (2 ^ b)) (tallyAddAtomMintermN b) (M := 2 * b + 1)
      fun ξ _ => (tallyAddAtomMintermN_bdd b ξ).1
    rw [List.length_range] at h1
    simp only [Sequent.size, sizeList_nil, tallyAddCoverN]
    omega
  have hdp : Sequent.depth ([] ⟹ tallyAddCoverN b) ≤ 2 := by
    simp only [Sequent.depth_mk, depthList_nil, tallyAddCoverN]
    have : depthList ((List.range (2 ^ b)).map (tallyAddAtomMintermN b)) ≤ 2 :=
      depthList_le_iff.2 fun A hA => by
        obtain ⟨ξ, -, rfl⟩ := List.mem_map.1 hA
        exact (tallyAddAtomMintermN_bdd b ξ).2
    omega
  have hbm : b ≤ m := (Nat.lt_two_pow_self).le.trans hb
  refine hs.mono_bounds (by omega) (Nat.mul_le_mul_right _ ?_)
  rw [List.length_range]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = m * (2 * m + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Sequent.size ([] ⟹ tallyAddCoverN b) := ⟨_, rfl⟩
  rw [← hS]
  have hSZ : S ≤ Z := by
    rw [hS, hZ]
    exact hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul hb (by omega)) 1)
  have hW : Z + m + 1 = m * (2 * m + 1) + 1 + m + 1 := by rw [hZ]
  rw [← hW]
  have hS5 : S ^ 5 ≤ (Z + m + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hW1 : 1 ≤ Z + m + 1 := by omega
  have hlin : Z + m + 1 ≤ (Z + m + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h78 : 78 * S ^ 5 * (b + 1) ≤ 78 * (Z + m + 1) ^ 6 :=
    calc 78 * S ^ 5 * (b + 1) ≤ 78 * (Z + m + 1) ^ 5 * (Z + m + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 78 hS5) (by omega)
      _ = 78 * (Z + m + 1) ^ 6 := by ring
  exact Nat.mul_le_mul hb (by omega)

end ArithImpl

end TC0SubExp
