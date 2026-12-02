import TC0SubExp.Proof.Tautology
import TC0SubExp.Uniform.Pilot.TautEval
import TC0SubExp.Uniform.Pilot.LawStep

/-!
# A computable generator of the small-tautology lemma (stage U1a, part B)

`PTK.Derives.of_valid` (`TC0SubExp/Proof/Tautology.lean`) with its derivation named: the
function `PTK.tautGen xs Γ Δ` is a list program (no choice, no search beyond `List.find?`), and
`PTK.isTautGen_tautGen : IsTautGen tautGen` says that it meets the specification of the pilot
(`IsTautGen`, `LawStep.lean`) with **the bounds of the library**: depth `dp(Γ ⟹ Δ)` exactly and
size `2^q · 89 N^5 (q+1)`. So the parameter `τ` of the law layer is instantiated by
`PTK.tautFam` (`PTK.isTautGen_tautFam`).

The construction is the construction of the library (`Proof/CaseSplit.lean`,
`Proof/Tautology.lean`, the evaluation lemma of `Proof/Threshold.lean`):

* `byCases.pack`: case split on a formula (a plain composition; the proof of the library).
* `caseSplit.gen Γ Δ xs ς`: the case split on a list of variables, a recursion on `xs` whose
  family of derivations `ς` is indexed by the assignments `a : List Bool`.
  `Realizes.caseSplit` is the induction of the library.
* `assignOf xs a`: the assignment with the values `a` on the variables `xs` (the library takes
  it from an existence statement, `exists_map_eq_of_nodup`).
* `ofEvalEqTrue.gen σ xs Γ Δ`: the first formula of `Γ` that is false under `σ`, or else the
  first formula of `Δ` that is true, is evaluated (`evalGen`) and the result is weakened (the
  library takes the formula from an existence statement).
* `tautGen xs Γ Δ`: at depth `0`, a formula that occurs on both sides and one weakening;
  otherwise the case split on `xs.dedup`.

All of it needs decidable equality of the variables (`List.dedup`, `assignOf`, the membership
test at depth `0`, and the monotonicity of thresholds inside `evalGen`).
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {π π₁ π₂ : Derivation V} {d s₁ s₂ : ℕ}
  {A : Formula V} {Γ Δ : List (Formula V)}

/-! ### Case split on one formula (`Proof/CaseSplit.lean`) -/

/-- Case split on a formula (`PTK.Derives.by_cases`). -/
def byCases.pack (A : Formula V) (Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (A :: Γ ⟹ Δ) → Realizes π₂ hyps d s₂ (neg A :: Γ ⟹ Δ) →
      Realizes ρ hyps d (s₁ + s₂ + 2 * Sequent.size (Γ ⟹ Δ) + A.size + 1) (Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    have hA := h₂.depth_le
    rw [Sequent.depth_cons_ante (neg A) Γ Δ, depth_neg] at hA
    have h₁' : Realizes _ hyps d (s₁ + Sequent.size (Γ ⟹ neg A :: Δ)) (Γ ⟹ neg A :: Δ) :=
      h₁.negR.mono_bounds (by omega) le_rfl
    refine (h₁'.cut h₂).mono_bounds le_rfl ?_
    rw [Sequent.size_cons_succ (neg A) Γ Δ, size_neg]
    omega⟩

/-- The generator of `byCases.pack`. -/
def byCases.gen (A : Formula V) (Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) :
    Derivation V :=
  (byCases.pack A Γ Δ π₁ π₂).1

theorem Realizes.by_cases (h₁ : Realizes π₁ hyps d s₁ (A :: Γ ⟹ Δ))
    (h₂ : Realizes π₂ hyps d s₂ (neg A :: Γ ⟹ Δ)) :
    Realizes (byCases.gen A Γ Δ π₁ π₂) hyps d
      (s₁ + s₂ + 2 * Sequent.size (Γ ⟹ Δ) + A.size + 1) (Γ ⟹ Δ) :=
  (byCases.pack A Γ Δ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.by_cases.{u} := fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.by_cases h₂).derives

/-- The lines written by the generator of the case split on a formula: the derivation of the
positive case, one negation rule, the derivation of the negative case, one cut. -/
theorem byCases.gen_eq (A : Formula V) (Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) :
    byCases.gen A Γ Δ π₁ π₂ = π₁ ++ [Γ ⟹ neg A :: Δ] ++ π₂ ++ [Γ ⟹ Δ] := by
  simp [byCases.gen, byCases.pack, cut.gen, cut.pack, negR.gen, negR.pack, genRule₁, genRule₂,
    Rule.conclusion]

/-! ### Case split on a list of variables -/

/-- The generator of the case split on a list `xs` of variables (`PTK.Derives.caseSplit`): the
family `ς` gives, for every assignment `a` of `xs`, a derivation of `lits xs a, Γ ⟹ Δ`; the
variables are eliminated one after the other, the first one innermost. Every `ς a` is used
once. -/
@[blueprint "uni:case-split-gen"
  (statement := /-- The \emph{generator of the case split} on a list $x_1,\dots,x_q$ of
    variables, for a family $\varsigma$ of lists of lines indexed by $a\in\{0,1\}^q$, by
    recursion on the list: $\mathrm{split}((),\varsigma)=\varsigma()$ and
    $\mathrm{split}((x,\mathbf x),\varsigma)=\mathrm{split}(\mathbf x,\varsigma')$, where
    $\varsigma'(a)$ is the case split on the formula $x$ applied to $\varsigma(1,a)$ and
    $\varsigma(0,a)$ (one negation rule and one cut). -/)]
def caseSplit.gen (Γ Δ : List (Formula V)) : List V → (List Bool → Derivation V) → Derivation V
  | [], ς => ς []
  | x :: xs, ς => caseSplit.gen Γ Δ xs fun a =>
      byCases.gen (var x) (lits xs a ++ Γ) Δ (ς (true :: a)) (ς (false :: a))

theorem caseSplit.gen_nil (Γ Δ : List (Formula V)) (ς : List Bool → Derivation V) :
    caseSplit.gen Γ Δ [] ς = ς [] := rfl

theorem caseSplit.gen_cons (Γ Δ : List (Formula V)) (x : V) (xs : List V)
    (ς : List Bool → Derivation V) :
    caseSplit.gen Γ Δ (x :: xs) ς = caseSplit.gen Γ Δ xs fun a =>
      byCases.gen (var x) (lits xs a ++ Γ) Δ (ς (true :: a)) (ς (false :: a)) := rfl

/-- Case split (`PTK.Derives.caseSplit`), with the generator `caseSplit.gen`. The proof is the
induction of the library. -/
@[blueprint "uni:realizes-case-split"
  (statement := /-- \emph{Case split, with its generator.} Let $x_1,\dots,x_q$ be a list of
    variables and $\varsigma$ a family of lists of lines such that $\varsigma(a)$ realizes
    $\mathsf{PTK}[d,s_a]\vdash_{\mathcal H}\lambda_a,\Gamma\Rightarrow\Delta$ for every
    $a\in\{0,1\}^q$. Then $\mathrm{split}(x,\varsigma)$ realizes
    $\mathsf{PTK}\bigl[d,\ \sum_as_a+\mathrm{ov}(q,|\Gamma\Rightarrow\Delta|)\bigr]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Realizes.caseSplit (xs : List V) {ς : List Bool → Derivation V} (s : List Bool → ℕ)
    (h : ∀ a : List Bool, a.length = xs.length →
      Realizes (ς a) hyps d (s a) (lits xs a ++ Γ ⟹ Δ)) :
    Realizes (caseSplit.gen Γ Δ xs ς) hyps d
      (((assignments xs.length).map s).sum +
        caseSplitOverhead xs.length (Sequent.size (Γ ⟹ Δ))) (Γ ⟹ Δ) := by
  /-- Induction on the list of variables, for all families. -/
  induction xs generalizing s ς with
  | nil =>
    have h0 : Realizes (ς []) hyps d (s []) (Γ ⟹ Δ) := h [] rfl
    simpa [caseSplit.gen_nil] using h0
  | cons x xs ih =>
    have key : ∀ a : List Bool, a.length = xs.length →
        Realizes (byCases.gen (var x) (lits xs a ++ Γ) Δ (ς (true :: a)) (ς (false :: a)))
          hyps d
          (s (true :: a) + s (false :: a) + (4 * xs.length + 2 * Sequent.size (Γ ⟹ Δ) + 2))
          (lits xs a ++ Γ ⟹ Δ) := by
      intro a ha
      have ht : Realizes (ς (true :: a)) hyps d (s (true :: a))
          (var x :: (lits xs a ++ Γ) ⟹ Δ) :=
        h (true :: a) (by simp [ha])
      have hf : Realizes (ς (false :: a)) hyps d (s (false :: a))
          (neg (var x) :: (lits xs a ++ Γ) ⟹ Δ) :=
        h (false :: a) (by simp [ha])
      have hsz := size_lits_append_le xs a Γ Δ
      refine (ht.by_cases hf).mono_bounds le_rfl ?_
      rw [size_var]
      omega
    rw [caseSplit.gen_cons]
    refine (ih _ key).mono_bounds le_rfl (le_of_eq ?_)
    rw [List.length_cons, sum_map_add_add_const, length_assignments, sum_map_assignments_succ,
      caseSplitOverhead_succ]
    omega

/-- `PTK.Derives.caseSplit` from the generator: the realizers of the family are chosen (in a
proposition). -/
example : type_of% @Derives.caseSplit.{u} := fun {_ hyps d Γ Δ} xs s h => by
  have hex : ∀ a : List Bool, ∃ π, a.length = xs.length →
      Realizes π hyps d (s a) (lits xs a ++ Γ ⟹ Δ) := fun a => by
    by_cases ha : a.length = xs.length
    · exact (h a ha).imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h ha⟩
  choose ς hς using hex
  exact (Realizes.caseSplit xs s hς).derives

/-- Case split, clean bound (`PTK.Derives.caseSplit_le`): the same generator. -/
theorem Realizes.caseSplit_le (xs : List V) {ς : List Bool → Derivation V} (s : List Bool → ℕ)
    (h : ∀ a : List Bool, a.length = xs.length →
      Realizes (ς a) hyps d (s a) (lits xs a ++ Γ ⟹ Δ)) :
    Realizes (caseSplit.gen Γ Δ xs ς) hyps d
      (((assignments xs.length).map s).sum +
        4 * 2 ^ xs.length * (xs.length + Sequent.size (Γ ⟹ Δ))) (Γ ⟹ Δ) :=
  (Realizes.caseSplit xs s h).mono_bounds le_rfl
    (Nat.add_le_add_left (caseSplitOverhead_le _ _) _)

/-- Case split, uniform size (`PTK.Derives.caseSplit_uniform`): the same generator. -/
theorem Realizes.caseSplit_uniform (xs : List V) {ς : List Bool → Derivation V} {s₀ : ℕ}
    (h : ∀ a : List Bool, a.length = xs.length →
      Realizes (ς a) hyps d s₀ (lits xs a ++ Γ ⟹ Δ)) :
    Realizes (caseSplit.gen Γ Δ xs ς) hyps d
      (2 ^ xs.length * (s₀ + 4 * (xs.length + Sequent.size (Γ ⟹ Δ)))) (Γ ⟹ Δ) := by
  have hsum : ((assignments xs.length).map fun _ => s₀).sum ≤ 2 ^ xs.length * s₀ :=
    sum_map_assignments_le fun _ _ => le_rfl
  refine (Realizes.caseSplit_le xs (fun _ => s₀) h).mono_bounds le_rfl ?_
  calc ((assignments xs.length).map fun _ => s₀).sum +
        4 * 2 ^ xs.length * (xs.length + Sequent.size (Γ ⟹ Δ))
      ≤ 2 ^ xs.length * s₀ + 4 * 2 ^ xs.length * (xs.length + Sequent.size (Γ ⟹ Δ)) :=
        Nat.add_le_add_right hsum _
    _ = 2 ^ xs.length * (s₀ + 4 * (xs.length + Sequent.size (Γ ⟹ Δ))) := by ring

/-! ### The assignment of a list of values -/

/-- The assignment that gives the variables `xs` the values `a`, position by position (`false`
outside `xs`; for a variable that occurs twice the first occurrence counts). The library takes
such an assignment from an existence statement (`exists_map_eq_of_nodup`). -/
@[blueprint "uni:assign-of"
  (statement := /-- For a list $x_1,\dots,x_q$ of variables and $a\in\{0,1\}^q$, the assignment
    $\sigma_a$ with $\sigma_a(x_i)=a_i$ (for the first occurrence of each variable) and
    $\sigma_a(v)=0$ for the variables outside the list. -/)]
def assignOf [DecidableEq V] : List V → List Bool → V → Bool
  | x :: xs, b :: a => Function.update (assignOf xs a) x b
  | [], _ => fun _ => false
  | _ :: _, [] => fun _ => false

/-- On a list of distinct variables the assignment `assignOf xs a` has the values `a`
(the computable form of `exists_map_eq_of_nodup`; the same induction). -/
theorem map_assignOf [DecidableEq V] {xs : List V} (hnd : xs.Nodup) {a : List Bool}
    (ha : a.length = xs.length) : xs.map (assignOf xs a) = a := by
  induction xs generalizing a with
  | nil =>
    have ha' : a = [] := List.length_eq_zero_iff.1 ha
    rw [ha', List.map_nil]
  | cons x xs ih =>
    cases a with
    | nil => simp at ha
    | cons b a =>
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
      have hσ := ih hnd' (a := a) (by simpa using ha)
      rw [assignOf, List.map_cons, Function.update_self]
      congr 1
      conv_rhs => rw [← hσ]
      refine List.map_congr_left fun y hy => ?_
      have hyx : y ≠ x := fun hyx => hx (hyx ▸ hy)
      rw [Function.update_of_ne hyx]

/-! ### One assignment (`Proof/Tautology.lean`) -/

/-- The generator of `PTK.Derives.of_eval_eq_true`: the first formula of `Γ` that is false
under `σ`, or else the first formula of `Δ` that is true, is evaluated, and the last line is
weakened to `λ_σ, Γ ⟹ Δ`. (Empty if there is no such formula, i.e. if the sequent is false
under `σ`.) -/
@[blueprint "uni:of-eval-gen"
  (statement := /-- The generator of the derivation of $\lambda_\sigma,\Gamma\Rightarrow\Delta$
    for a sequent that is true under $\sigma$: the evaluation
    $\mathrm{eval}_\sigma(x;A)$ of the first formula $A$ of $\Gamma$ that is false under
    $\sigma$, or else of the first formula of $\Delta$ that is true, followed by one
    weakening. -/)]
def ofEvalEqTrue.gen [DecidableEq V] (σ : V → Bool) (xs : List V) (Γ Δ : List (Formula V)) :
    Derivation V :=
  match Γ.find? fun A => !A.eval σ with
  | some A =>
    weakenLe.gen (A :: lits xs (xs.map σ)) [] (lits xs (xs.map σ) ++ Γ) Δ (evalGen σ xs A)
  | none =>
    match Δ.find? fun B => B.eval σ with
    | some B =>
      weakenLe.gen (lits xs (xs.map σ)) [B] (lits xs (xs.map σ) ++ Γ) Δ (evalGen σ xs B)
    | none => []

/-- A true sequent under the literals of an assignment (`PTK.Derives.of_eval_eq_true`), with
the generator `ofEvalEqTrue.gen`. -/
theorem Realizes.of_eval_eq_true [DecidableEq V] (σ : V → Bool) (xs : List V)
    (hΓ : varsList Γ ⊆ xs) (hΔ : varsList Δ ⊆ xs) (h : Sequent.eval σ (Γ ⟹ Δ) = true) :
    Realizes (ofEvalEqTrue.gen σ xs Γ Δ) hyps (max (Sequent.depth (Γ ⟹ Δ)) 1)
      (78 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1) +
        (2 * xs.length + Sequent.size (Γ ⟹ Δ)))
      (lits xs (xs.map σ) ++ Γ ⟹ Δ) := by
  have hdep := depth_lits_append_le xs (xs.map σ) Γ Δ
  have hsz := size_lits_append_le xs (xs.map σ) Γ Δ
  rw [ofEvalEqTrue.gen]
  cases hfa : Γ.find? fun A => !A.eval σ with
  | some A =>
    /-- Some $A\in\Gamma$ is false under $\sigma$: the evaluation lemma gives
    $A,\lambda_\sigma\Rightarrow$; weaken to $\lambda_\sigma,\Gamma\Rightarrow\Delta$. -/
    have hA : A ∈ Γ := List.mem_of_find?_eq_some hfa
    have hAf : A.eval σ = false := by simpa using List.find?_some hfa
    obtain ⟨hAd, hAs⟩ := Sequent.le_of_mem_ante Δ hA
    have e := (Realizes.eval_false (hyps := hyps) σ xs
      (List.Subset.trans (vars_subset_varsList hA) hΓ) hAf).mono_bounds
        (max_le_max hAd le_rfl) (evalSize_mono xs.length hAs)
    exact e.weaken_le
      (List.cons_subset.2 ⟨List.mem_append_right _ hA, List.subset_append_left _ _⟩)
      (List.nil_subset _) hdep hsz
  | none =>
    cases hfb : Δ.find? fun B => B.eval σ with
    | some B =>
      /-- Some $B\in\Delta$ is true under $\sigma$: the evaluation lemma gives
      $\lambda_\sigma\Rightarrow B$; weaken to $\lambda_\sigma,\Gamma\Rightarrow\Delta$. -/
      have hB : B ∈ Δ := List.mem_of_find?_eq_some hfb
      have hBt : B.eval σ = true := List.find?_some hfb
      obtain ⟨hBd, hBs⟩ := Sequent.le_of_mem_succ Γ hB
      have e := (Realizes.eval_true (hyps := hyps) σ xs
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

example : type_of% @Derives.of_eval_eq_true.{u} := fun {_ hyps _ _} σ xs hΓ hΔ h => by
  classical exact (Realizes.of_eval_eq_true (hyps := hyps) σ xs hΓ hΔ h).derives

/-! ### The small-tautology lemma -/

/-- The generator of the small-tautology lemma for a list of distinct variables
(`PTK.Derives.of_valid_nodup`): the case split on `xs`, with the derivation of
`ofEvalEqTrue.gen` for each assignment. -/
def tautNodupGen [DecidableEq V] (xs : List V) (Γ Δ : List (Formula V)) : Derivation V :=
  caseSplit.gen Γ Δ xs fun a => ofEvalEqTrue.gen (assignOf xs a) xs Γ Δ

/-- Small tautologies, distinct variables (`PTK.Derives.of_valid_nodup`), with the generator
`tautNodupGen`. -/
theorem Realizes.of_valid_nodup [DecidableEq V] {xs : List V} (hnd : xs.Nodup)
    (hΓ : varsList Γ ⊆ xs) (hΔ : varsList Δ ⊆ xs) (hval : Sequent.Valid (Γ ⟹ Δ)) :
    Realizes (tautNodupGen xs Γ Δ) hyps (max (Sequent.depth (Γ ⟹ Δ)) 1)
      (2 ^ xs.length * (78 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1) +
        (2 * xs.length + Sequent.size (Γ ⟹ Δ)) + 4 * (xs.length + Sequent.size (Γ ⟹ Δ))))
      (Γ ⟹ Δ) := by
  /-- Case split on $x_1,\dots,x_q$: every $a\in\{0,1\}^q$ is the list of the values of the
  assignment $\sigma_a$ (the variables are distinct), and the sequent is true under
  $\sigma_a$. -/
  refine Realizes.caseSplit_uniform xs fun a ha => ?_
  have h := Realizes.of_eval_eq_true (hyps := hyps) (assignOf xs a) xs hΓ hΔ (hval _)
  rwa [map_assignOf hnd ha] at h

/-- **The generator of the small-tautology lemma** (`PTK.Derives.of_valid`). At depth `0`: a
formula that occurs in `Γ` and in `Δ`, its initial sequent and one weakening. Otherwise: the
case split on the variables `xs` without repetitions. -/
@[blueprint "uni:taut-gen"
  (statement := /-- The \emph{generator of the small-tautology lemma}
    $\mathrm{taut}(x;\Gamma;\Delta)$, a list program on a list $x$ of variables with decidable
    equality and two lists of formulas. If $\mathrm{dp}(\Gamma\Rightarrow\Delta)=0$: for the
    first formula $A$ of $\Gamma$ that occurs in $\Delta$, the two lines $A\Rightarrow A$ and
    $\Gamma\Rightarrow\Delta$. Otherwise: the case split on the list $x$ with its repetitions
    removed, applied to the family that maps $a\in\{0,1\}^q$ to the evaluation, under the
    assignment $\sigma_a$, of the first formula of $\Gamma$ that is false or else of the first
    formula of $\Delta$ that is true, followed by one weakening. -/)]
def tautGen [DecidableEq V] (xs : List V) (Γ Δ : List (Formula V)) : Derivation V :=
  if Sequent.depth (Γ ⟹ Δ) = 0 then
    match Γ.find? fun A => decide (A ∈ Δ) with
    | some A => weakenLe.gen [A] [A] Γ Δ (rule₀Le.gen ([A] ⟹ [A]))
    | none => []
  else tautNodupGen xs.dedup Γ Δ

/-- The small-tautology lemma (`PTK.Derives.of_valid`), with the generator `tautGen`: the bounds
of the library, no new depth. -/
@[blueprint "uni:realizes-of-valid"
  (statement := /-- \emph{Small tautologies, with a generator.} Let $\Gamma\Rightarrow\Delta$
    be a valid sequent and $x_1,\dots,x_q$ a list of variables (repetitions allowed) containing
    every variable of $\Gamma$ and $\Delta$. Then, with $N=|\Gamma\Rightarrow\Delta|$ and for
    every set $\mathcal H$ of hypotheses, the list of lines $\mathrm{taut}(x;\Gamma;\Delta)$
    realizes
    $\mathsf{PTK}\bigl[\mathrm{dp}(\Gamma\Rightarrow\Delta),\ 2^q\cdot89\,N^5(q+1)\bigr]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Realizes.of_valid [DecidableEq V] (xs : List V) (hΓ : varsList Γ ⊆ xs)
    (hΔ : varsList Δ ⊆ xs) (hval : Sequent.Valid (Γ ⟹ Δ)) :
    Realizes (tautGen xs Γ Δ) hyps (Sequent.depth (Γ ⟹ Δ))
      (2 ^ xs.length * (89 * Sequent.size (Γ ⟹ Δ) ^ 5 * (xs.length + 1))) (Γ ⟹ Δ) := by
  have hN := Sequent.size_pos (Γ ⟹ Δ)
  rcases Nat.eq_zero_or_pos (Sequent.depth (Γ ⟹ Δ)) with h0 | hpos
  · /-- Depth $0$: all formulas are variables, and validity gives a variable $v$ on both
    sides, so the search finds a formula of $\Gamma$ that occurs in $\Delta$; it is a variable
    $w$; weaken the initial sequent $w\Rightarrow w$. -/
    obtain ⟨v, hvΓ, hvΔ⟩ := Sequent.exists_var_mem_of_valid hval h0
    rw [tautGen, ite_eq_left h0]
    cases hf : Γ.find? fun A => decide (A ∈ Δ) with
    | none => exact absurd (List.find?_eq_none.1 hf (var v) hvΓ) (by simpa using hvΔ)
    | some A =>
      have hAΓ : A ∈ Γ := List.mem_of_find?_eq_some hf
      have hAΔ : A ∈ Δ := by simpa using List.find?_some hf
      obtain ⟨hΓ0, -⟩ := Sequent.depth_le_iff.1 (le_of_eq h0)
      obtain ⟨w, rfl⟩ := eq_var_of_depth_eq_zero (Nat.le_zero.1 (hΓ0 A hAΓ))
      have a0 : Realizes _ hyps (Sequent.depth (Γ ⟹ Δ)) 3 ([var w] ⟹ [var w]) :=
        Realizes.rule₀_le (.ax (var w)) rfl rfl (by seq_arith) (by seq_arith)
      exact (a0.weaken_le (List.cons_subset.2 ⟨hAΓ, List.nil_subset _⟩)
        (List.cons_subset.2 ⟨hAΔ, List.nil_subset _⟩) le_rfl le_rfl).mono_bounds le_rfl
          (tautSize_zero_le xs.length hN)
  · /-- Depth $\ge1$: remove the repetitions from the list of variables (this does not
    increase $q$) and case split; the literals $\neg x$ have depth $1$. -/
    rw [tautGen, ite_eq_right (by omega)]
    exact (Realizes.of_valid_nodup (hyps := hyps) (List.nodup_dedup xs)
      (List.Subset.trans hΓ (List.subset_dedup xs))
      (List.Subset.trans hΔ (List.subset_dedup xs)) hval).mono_bounds
        (by omega) (tautSize_le (List.dedup_sublist xs).length_le hN)

example : type_of% @Derives.of_valid.{u} := fun {_ hyps _ _} xs hΓ hΔ hval => by
  classical exact (Realizes.of_valid (hyps := hyps) xs hΓ hΔ hval).derives

/-- **The specification of the pilot is met without choice**: `tautGen` is a generator of the
small-tautology lemma in the sense of `IsTautGen`. -/
@[blueprint "uni:is-taut-gen-taut-gen"
  (statement := /-- For a type of variables with decidable equality, the list program
    $\mathrm{taut}$ is a generator of the small-tautology lemma: it satisfies the specification
    \texttt{IsTautGen} with the depth and size bounds of the library. -/)]
theorem isTautGen_tautGen [DecidableEq V] : IsTautGen (tautGen (V := V)) :=
  fun _ xs _ _ hΓ hΔ hval => Realizes.of_valid xs hΓ hΔ hval

/-- The family of tautology generators over the atoms `Fin q`: the instance of the parameter
`τ` of the law layer. -/
@[blueprint "uni:taut-fam"
  (statement := /-- The family $\tau_q=\mathrm{taut}$ over the atoms $0,\dots,q-1$: the
    computable instance of the parameter $\tau$ of the law layer. -/)]
def tautFam : TautFam := fun _ => tautGen

/-- Every member of `tautFam` is a generator of the small-tautology lemma. -/
theorem isTautGen_tautFam (q : ℕ) : IsTautGen (tautFam q) := isTautGen_tautGen

end PTK

end TC0SubExp
