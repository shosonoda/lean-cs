import TC0SubExp.Uniform.Pilot.Threshold

/-!
# The evaluation lemma with its generator (stage U1a, part B)

The evaluation part of `TC0SubExp/Proof/Threshold.lean` (the cons rules of the threshold
connective, `PTK.eval_thr_aux`, `PTK.Derives.eval_aux`) with the derivations named. It is the
first half of the generator of the small-tautology lemma (`Taut.lean`).

* `thrConsLeft.pack`, `thrConsPred.pack`, `thrConsIntro.pack`, `thrConsWeaken.pack`: the four
  cons rules that the evaluation uses, as packs (plain compositions: the proofs of the library
  after renaming).
* `evalThr.gen σ Λ As πs j`: the evaluation of the threshold `thr j As` under the literals `Λ`
  from the list `πs` of the evaluations of its arguments, a recursion on `As`. The induction of
  the library (`PTK.eval_thr_aux`) proves two implications at once and distinguishes cases on
  the data (`j = 0`, the truth value of the first argument, the truth value of the threshold);
  each of the seven cases is a pack of its own (`evalThrZero`, `evalThrLt`, `evalThrPosTrue`,
  `evalThrPosFalse`, `evalThrNegTrue`, `evalThrNegFalse`), and the recursion that chooses
  between them is written by hand. `Realizes.eval_thr_aux` is the statement of the library.
* `evalGen σ xs C`: the evaluation of a formula `C` under the literals fixing the variables
  `xs` to their values under `σ`, a structural recursion on the formula (mutual with
  `evalGenList`, since `Formula` is a nested inductive type). `Realizes.eval_aux` is the
  statement of the library; its proof is the induction of the library.

Everything here needs decidable equality of the variables: the cons rules call the
monotonicity of thresholds (`Realizes.thr_succ_le`), whose generator cuts a simultaneous
derivation after a given line (`Derivation.upTo`).
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {π π₁ π₂ : Derivation V} {d s t L : ℕ}
  {A B : Formula V} {Γ Δ : List (Formula V)}

/-! ### Cons rules (`Proof/Threshold.lean`) -/

/-- Cons rule, left (`PTK.Derives.thr_cons_left`). -/
def thrConsLeft.pack (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList (A :: As) + 1) (5 * (2 * sizeList (A :: As) + 3))
        ([thr (j + 1) (A :: As)] ⟹ [thr (j + 1) As, A])} :=
  ⟨_, fun {hyps} => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
    have u0 : Realizes _ hyps D L ([thr (j + 1) As] ⟹ [thr (j + 1) As]) :=
      Realizes.rule₀_le (.ax (thr (j + 1) As)) rfl rfl (by seq_arith) (by seq_arith)
    have u1 : Realizes _ hyps D (L + L) ([thr (j + 1) As] ⟹ [thr (j + 1) As, A]) :=
      u0.weaken_le (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
    have v0 : Realizes _ hyps D L ([A] ⟹ [A]) :=
      Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    have v1 : Realizes _ hyps D (L + L) ([A, thr j As] ⟹ [thr (j + 1) As, A]) :=
      v0.weaken_le (by simp) (by simp) (by seq_arith) (by seq_arith)
    have c : Realizes _ hyps D (L + L + (L + L) + L)
        ([thr (j + 1) (A :: As)] ⟹ [thr (j + 1) As, A]) :=
      Realizes.rule₂_le (.thrL j A As [] [thr (j + 1) As, A]) rfl rfl u1 v1 (by seq_arith)
        (by seq_arith)
    exact c.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `thrConsLeft.pack`. -/
def thrConsLeft.gen (A : Formula V) (As : List (Formula V)) (j : ℕ) : Derivation V :=
  (thrConsLeft.pack A As j).1

theorem Realizes.thr_cons_left (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Realizes (thrConsLeft.gen A As j) hyps (depthList (A :: As) + 1)
      (5 * (2 * sizeList (A :: As) + 3)) ([thr (j + 1) (A :: As)] ⟹ [thr (j + 1) As, A]) :=
  (thrConsLeft.pack A As j).2

example : type_of% @Derives.thr_cons_left.{u} := fun A As j =>
  (Realizes.thr_cons_left A As j).derives

/-- Cons rule, predecessor (`PTK.Derives.thr_cons_pred`). -/
def thrConsPred.pack [DecidableEq V] (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList (A :: As) + 1) (48 * (sizeList (A :: As) + 1) ^ 3)
        ([thr (j + 1) (A :: As)] ⟹ [thr j As])} :=
  ⟨_, fun {hyps} => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
    have m0 : Realizes _ hyps D (48 * (sizeList As + 1) ^ 3) ([thr (j + 1) As] ⟹ [thr j As]) :=
      (Realizes.thr_succ_le As j).mono_bounds (by seq_arith) le_rfl
    have v0 : Realizes _ hyps D L ([thr j As] ⟹ [thr j As]) :=
      Realizes.rule₀_le (.ax (thr j As)) rfl rfl (by seq_arith) (by seq_arith)
    have v1 : Realizes _ hyps D (L + L) ([A, thr j As] ⟹ [thr j As]) :=
      v0.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have c : Realizes _ hyps D (48 * (sizeList As + 1) ^ 3 + (L + L) + L)
        ([thr (j + 1) (A :: As)] ⟹ [thr j As]) :=
      Realizes.rule₂_le (.thrL j A As [] [thr j As]) rfl rfl m0 v1 (by seq_arith) (by seq_arith)
    have hsz := thrCons_size_le A.size (sizeList As) (size_pos A)
    exact c.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `thrConsPred.pack`. -/
def thrConsPred.gen [DecidableEq V] (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derivation V :=
  (thrConsPred.pack A As j).1

theorem Realizes.thr_cons_pred [DecidableEq V] (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Realizes (thrConsPred.gen A As j) hyps (depthList (A :: As) + 1)
      (48 * (sizeList (A :: As) + 1) ^ 3) ([thr (j + 1) (A :: As)] ⟹ [thr j As]) :=
  (thrConsPred.pack A As j).2

example : type_of% @Derives.thr_cons_pred.{u} := fun A As j => by
  classical exact (Realizes.thr_cons_pred A As j).derives

/-- Cons rule, introduction (`PTK.Derives.thr_cons_intro`). -/
def thrConsIntro.pack (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList (A :: As) + 1) (5 * (2 * sizeList (A :: As) + 3))
        ([A, thr j As] ⟹ [thr (j + 1) (A :: As)])} :=
  ⟨_, fun {hyps} => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
    have q0 : Realizes _ hyps D L ([A] ⟹ [A]) :=
      Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    have q1 : Realizes _ hyps D (L + L) ([A, thr j As] ⟹ [A, thr (j + 1) As]) :=
      q0.weaken_le (by simp) (by simp) (by seq_arith) (by seq_arith)
    have r0 : Realizes _ hyps D L ([thr j As] ⟹ [thr j As]) :=
      Realizes.rule₀_le (.ax (thr j As)) rfl rfl (by seq_arith) (by seq_arith)
    have r1 : Realizes _ hyps D (L + L) ([A, thr j As] ⟹ [thr j As]) :=
      r0.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have c : Realizes _ hyps D (L + L + (L + L) + L) ([A, thr j As] ⟹ [thr (j + 1) (A :: As)]) :=
      Realizes.rule₂_le (.thrR j A As [A, thr j As] []) rfl rfl q1 r1 (by seq_arith)
        (by seq_arith)
    exact c.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `thrConsIntro.pack`. -/
def thrConsIntro.gen (A : Formula V) (As : List (Formula V)) (j : ℕ) : Derivation V :=
  (thrConsIntro.pack A As j).1

theorem Realizes.thr_cons_intro (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Realizes (thrConsIntro.gen A As j) hyps (depthList (A :: As) + 1)
      (5 * (2 * sizeList (A :: As) + 3)) ([A, thr j As] ⟹ [thr (j + 1) (A :: As)]) :=
  (thrConsIntro.pack A As j).2

example : type_of% @Derives.thr_cons_intro.{u} := fun A As j =>
  (Realizes.thr_cons_intro A As j).derives

/-- Cons rule, weakening (`PTK.Derives.thr_cons_weaken`). -/
def thrConsWeaken.pack [DecidableEq V] (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList (A :: As) + 1) (48 * (sizeList (A :: As) + 1) ^ 3)
        ([thr (j + 1) As] ⟹ [thr (j + 1) (A :: As)])} :=
  ⟨_, fun {hyps} => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
    have u0 : Realizes _ hyps D L ([thr (j + 1) As] ⟹ [thr (j + 1) As]) :=
      Realizes.rule₀_le (.ax (thr (j + 1) As)) rfl rfl (by seq_arith) (by seq_arith)
    have u1 : Realizes _ hyps D (L + L) ([thr (j + 1) As] ⟹ [A, thr (j + 1) As]) :=
      u0.weaken_le (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
    have m0 : Realizes _ hyps D (48 * (sizeList As + 1) ^ 3) ([thr (j + 1) As] ⟹ [thr j As]) :=
      (Realizes.thr_succ_le As j).mono_bounds (by seq_arith) le_rfl
    have c : Realizes _ hyps D (L + L + 48 * (sizeList As + 1) ^ 3 + L)
        ([thr (j + 1) As] ⟹ [thr (j + 1) (A :: As)]) :=
      Realizes.rule₂_le (.thrR j A As [thr (j + 1) As] []) rfl rfl u1 m0 (by seq_arith)
        (by seq_arith)
    have hsz := thrCons_size_le A.size (sizeList As) (size_pos A)
    exact c.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `thrConsWeaken.pack`. -/
def thrConsWeaken.gen [DecidableEq V] (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derivation V :=
  (thrConsWeaken.pack A As j).1

theorem Realizes.thr_cons_weaken [DecidableEq V] (A : Formula V) (As : List (Formula V))
    (j : ℕ) :
    Realizes (thrConsWeaken.gen A As j) hyps (depthList (A :: As) + 1)
      (48 * (sizeList (A :: As) + 1) ^ 3) ([thr (j + 1) As] ⟹ [thr (j + 1) (A :: As)]) :=
  (thrConsWeaken.pack A As j).2

example : type_of% @Derives.thr_cons_weaken.{u} := fun A As j => by
  classical exact (Realizes.thr_cons_weaken A As j).derives

/-! ### Evaluation of a threshold: the cases of `PTK.eval_thr_aux` -/

/-- Index `0` (the first case of `PTK.eval_thr_aux`, for the empty list and for a nonempty
one): the initial sequent `⟹ thr 0 As`, weakened. -/
def evalThrZero.pack (Λ As : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d q : ℕ}, depthList Λ ≤ d →
      sizeList Λ ≤ 2 * q → depthList As + 1 ≤ d →
      Realizes ρ hyps d (2 * sizeList As + 2 * q + 3 + (2 * sizeList As + 2 * q + 3))
        (Λ ⟹ [thr 0 As])} :=
  ⟨_, fun {hyps d q} hΛd hΛs hd => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList As + 2 * q + 3 := ⟨_, rfl⟩
    have h0 : Realizes _ hyps d L ([] ⟹ [thr 0 As]) :=
      (Realizes.thr_zero As).mono_bounds hd (by seq_arith)
    have h1 : Realizes _ hyps d (L + L) (Λ ⟹ [thr 0 As]) :=
      h0.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds le_rfl (by omega)⟩

/-- The generator of `evalThrZero.pack`. -/
def evalThrZero.gen (Λ As : List (Formula V)) : Derivation V := (evalThrZero.pack Λ As).1

/-- An index above the fan-in (the second case of `PTK.eval_thr_aux`, used for the empty list):
the initial sequent `thr j As ⟹`, weakened. -/
def evalThrLt.pack (Λ As : List (Formula V)) (j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d q : ℕ}, depthList Λ ≤ d →
      sizeList Λ ≤ 2 * q → depthList As + 1 ≤ d → As.length < j →
      Realizes ρ hyps d (2 * sizeList As + 2 * q + 3 + (2 * sizeList As + 2 * q + 3))
        (thr j As :: Λ ⟹ [])} :=
  ⟨_, fun {hyps d q} hΛd hΛs hd hj => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList As + 2 * q + 3 := ⟨_, rfl⟩
    have h0 : Realizes _ hyps d L ([thr j As] ⟹ []) :=
      (Realizes.thr_of_length_lt hj).mono_bounds hd (by seq_arith)
    have h1 := h0.weaken_le (L := L) (Γ' := thr j As :: Λ) (Δ' := [])
      (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds le_rfl (by omega)⟩

/-- The generator of `evalThrLt.pack`. -/
def evalThrLt.gen (Λ As : List (Formula V)) (j : ℕ) : Derivation V := (evalThrLt.pack Λ As j).1

/-- The step of `PTK.eval_thr_aux`, first argument true, threshold true: cut `Λ ⟹ A` and
`Λ ⟹ thr i As` against `A, thr i As ⟹ thr (i + 1) (A :: As)`. -/
def evalThrPosTrue.pack (Λ : List (Formula V)) (A : Formula V) (As : List (Formula V)) (i : ℕ)
    (π₁ πA : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d q S' eA : ℕ}, depthList Λ ≤ d →
      sizeList Λ ≤ 2 * q → depthList (A :: As) + 1 ≤ d →
      Realizes π₁ hyps d S' (Λ ⟹ [thr i As]) → Realizes πA hyps d eA (Λ ⟹ [A]) →
      Realizes ρ hyps d (S' + eA + 48 * (sizeList (A :: As) + 1) ^ 3 +
        10 * (2 * sizeList (A :: As) + 2 * q + 3)) (Λ ⟹ [thr (i + 1) (A :: As)])} :=
  ⟨_, fun {hyps d q S' eA} hΛd hΛs hd d1 dA => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 2 * q + 3 := ⟨_, rfl⟩
    have hcube := two_mul_add_three_le (sizeList (A :: As))
    have r1 : Realizes _ hyps d (5 * (2 * sizeList (A :: As) + 3))
        ([A, thr i As] ⟹ [thr (i + 1) (A :: As)]) :=
      (Realizes.thr_cons_intro A As i).mono_bounds hd le_rfl
    have c1 : Realizes _ hyps d (eA + 5 * (2 * sizeList (A :: As) + 3) + 5 * L)
        (thr i As :: Λ ⟹ [thr (i + 1) (A :: As)]) :=
      dA.cut_le (Γ₁ := Λ) (Δ₁ := []) (Γ₂ := [thr i As]) (Δ₂ := [thr (i + 1) (A :: As)]) r1
        (List.subset_cons_self _ _) (by simp) (List.nil_subset _) (List.Subset.refl _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    have c2 : Realizes _ hyps d (S' + (eA + 5 * (2 * sizeList (A :: As) + 3) + 5 * L) + 5 * L)
        (Λ ⟹ [thr (i + 1) (A :: As)]) :=
      d1.cut_le (Γ₁ := Λ) (Δ₁ := []) (Γ₂ := Λ) (Δ₂ := [thr (i + 1) (A :: As)]) c1
        (List.Subset.refl _) (List.Subset.refl _) (List.nil_subset _) (List.Subset.refl _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    exact c2.mono_bounds le_rfl (by seq_arith)⟩

/-- The generator of `evalThrPosTrue.pack`. -/
def evalThrPosTrue.gen (Λ : List (Formula V)) (A : Formula V) (As : List (Formula V)) (i : ℕ)
    (π₁ πA : Derivation V) : Derivation V :=
  (evalThrPosTrue.pack Λ A As i π₁ πA).1

/-- The step of `PTK.eval_thr_aux`, first argument false, threshold true: cut
`Λ ⟹ thr (i + 1) As` against `thr (i + 1) As ⟹ thr (i + 1) (A :: As)`. -/
def evalThrPosFalse.pack [DecidableEq V] (Λ : List (Formula V)) (A : Formula V)
    (As : List (Formula V)) (i : ℕ) (π₁ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d q S' eA : ℕ}, depthList Λ ≤ d →
      sizeList Λ ≤ 2 * q → depthList (A :: As) + 1 ≤ d →
      Realizes π₁ hyps d S' (Λ ⟹ [thr (i + 1) As]) →
      Realizes ρ hyps d (S' + eA + 48 * (sizeList (A :: As) + 1) ^ 3 +
        10 * (2 * sizeList (A :: As) + 2 * q + 3)) (Λ ⟹ [thr (i + 1) (A :: As)])} :=
  ⟨_, fun {hyps d q S' eA} hΛd hΛs hd d1 => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 2 * q + 3 := ⟨_, rfl⟩
    have r2 : Realizes _ hyps d (48 * (sizeList (A :: As) + 1) ^ 3)
        ([thr (i + 1) As] ⟹ [thr (i + 1) (A :: As)]) :=
      (Realizes.thr_cons_weaken A As i).mono_bounds hd le_rfl
    have c1 : Realizes _ hyps d (S' + 48 * (sizeList (A :: As) + 1) ^ 3 + 5 * L)
        (Λ ⟹ [thr (i + 1) (A :: As)]) :=
      d1.cut_le (Γ₁ := Λ) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr (i + 1) (A :: As)]) r2
        (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    exact c1.mono_bounds le_rfl (by seq_arith)⟩

/-- The generator of `evalThrPosFalse.pack`. -/
def evalThrPosFalse.gen [DecidableEq V] (Λ : List (Formula V)) (A : Formula V)
    (As : List (Formula V)) (i : ℕ) (π₁ : Derivation V) : Derivation V :=
  (evalThrPosFalse.pack Λ A As i π₁).1

/-- The step of `PTK.eval_thr_aux`, first argument true, threshold false: cut
`thr (i + 1) (A :: As) ⟹ thr i As` against `thr i As, Λ ⟹`. -/
def evalThrNegTrue.pack [DecidableEq V] (Λ : List (Formula V)) (A : Formula V)
    (As : List (Formula V)) (i : ℕ) (π₁ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d q S' eA : ℕ}, depthList Λ ≤ d →
      sizeList Λ ≤ 2 * q → depthList (A :: As) + 1 ≤ d →
      Realizes π₁ hyps d S' (thr i As :: Λ ⟹ []) →
      Realizes ρ hyps d (S' + eA + 48 * (sizeList (A :: As) + 1) ^ 3 +
        10 * (2 * sizeList (A :: As) + 2 * q + 3)) (thr (i + 1) (A :: As) :: Λ ⟹ [])} :=
  ⟨_, fun {hyps d q S' eA} hΛd hΛs hd d1 => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 2 * q + 3 := ⟨_, rfl⟩
    have r3 : Realizes _ hyps d (48 * (sizeList (A :: As) + 1) ^ 3)
        ([thr (i + 1) (A :: As)] ⟹ [thr i As]) :=
      (Realizes.thr_cons_pred A As i).mono_bounds hd le_rfl
    have c1 : Realizes _ hyps d (48 * (sizeList (A :: As) + 1) ^ 3 + S' + 5 * L)
        (thr (i + 1) (A :: As) :: Λ ⟹ []) :=
      r3.cut_le (Γ₁ := [thr (i + 1) (A :: As)]) (Δ₁ := []) (Γ₂ := Λ) (Δ₂ := []) d1
        (by simp) (List.subset_cons_self _ _) (List.nil_subset _) (List.nil_subset _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    exact c1.mono_bounds le_rfl (by seq_arith)⟩

/-- The generator of `evalThrNegTrue.pack`. -/
def evalThrNegTrue.gen [DecidableEq V] (Λ : List (Formula V)) (A : Formula V)
    (As : List (Formula V)) (i : ℕ) (π₁ : Derivation V) : Derivation V :=
  (evalThrNegTrue.pack Λ A As i π₁).1

/-- The step of `PTK.eval_thr_aux`, first argument false, threshold false: cut
`thr (i + 1) (A :: As) ⟹ thr (i + 1) As, A` against `thr (i + 1) As, Λ ⟹` and `A, Λ ⟹`. -/
def evalThrNegFalse.pack (Λ : List (Formula V)) (A : Formula V) (As : List (Formula V)) (i : ℕ)
    (π₁ πA : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d q S' eA : ℕ}, depthList Λ ≤ d →
      sizeList Λ ≤ 2 * q → depthList (A :: As) + 1 ≤ d →
      Realizes π₁ hyps d S' (thr (i + 1) As :: Λ ⟹ []) → Realizes πA hyps d eA (A :: Λ ⟹ []) →
      Realizes ρ hyps d (S' + eA + 48 * (sizeList (A :: As) + 1) ^ 3 +
        10 * (2 * sizeList (A :: As) + 2 * q + 3)) (thr (i + 1) (A :: As) :: Λ ⟹ [])} :=
  ⟨_, fun {hyps d q S' eA} hΛd hΛs hd d1 dA => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 2 * q + 3 := ⟨_, rfl⟩
    have hcube := two_mul_add_three_le (sizeList (A :: As))
    have r4 : Realizes _ hyps d (5 * (2 * sizeList (A :: As) + 3))
        ([thr (i + 1) (A :: As)] ⟹ [thr (i + 1) As, A]) :=
      (Realizes.thr_cons_left A As i).mono_bounds hd le_rfl
    have c1 : Realizes _ hyps d (5 * (2 * sizeList (A :: As) + 3) + S' + 5 * L)
        (thr (i + 1) (A :: As) :: Λ ⟹ [A]) :=
      r4.cut_le (Γ₁ := [thr (i + 1) (A :: As)]) (Δ₁ := [A]) (Γ₂ := Λ) (Δ₂ := []) d1
        (by simp) (List.subset_cons_self _ _) (List.Subset.refl _) (List.nil_subset _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    have c2 : Realizes _ hyps d
        (5 * (2 * sizeList (A :: As) + 3) + S' + 5 * L + eA + 5 * L)
        (thr (i + 1) (A :: As) :: Λ ⟹ []) :=
      c1.cut_le (Γ₁ := thr (i + 1) (A :: As) :: Λ) (Δ₁ := []) (Γ₂ := Λ) (Δ₂ := []) dA
        (List.Subset.refl _) (List.subset_cons_self _ _) (List.nil_subset _)
        (List.nil_subset _) (by seq_arith) (by seq_arith) (by seq_arith)
    exact c2.mono_bounds le_rfl (by seq_arith)⟩

/-- The generator of `evalThrNegFalse.pack`. -/
def evalThrNegFalse.gen (Λ : List (Formula V)) (A : Formula V) (As : List (Formula V)) (i : ℕ)
    (π₁ πA : Derivation V) : Derivation V :=
  (evalThrNegFalse.pack Λ A As i π₁ πA).1

/-! ### Evaluation of a threshold: the recursion -/

/-- The generator of the evaluation of a threshold `thr j As` under the literals `Λ`, from the
list `πs` of the evaluations of the arguments (aligned with `As`): a recursion on `As`. Each
step uses the recursive call once, at the index `j` or `j - 1` determined by the truth value of
the first argument, and one cons rule; the truth value of the threshold decides which of the two
sequents `Λ ⟹ thr j As`, `thr j As, Λ ⟹` is derived. -/
@[blueprint "uni:eval-thr-gen"
  (statement := /-- The generator $\mathrm{evalThr}_\sigma(\Lambda;\mathbf A;\boldsymbol\pi;j)$
    of the evaluation of a threshold $T_j(\mathbf A)$ under a list $\Lambda$ of literals, from
    the list $\boldsymbol\pi$ of the evaluations of the arguments: by recursion on $\mathbf A$.
    For $j=0$ it is the initial sequent $\Rightarrow T_0(\mathbf A)$, weakened; for the empty
    list and $j\ge1$ the initial sequent $T_j()\Rightarrow$, weakened; for
    $T_{i+1}(A,\mathbf A)$ it is the recursive call at the index $i$ (if $\sigma(A)=1$) or
    $i+1$ (if $\sigma(A)=0$), followed by one cons rule and one or two cuts, in the form that
    derives $\Lambda\Rightarrow T_{i+1}(A,\mathbf A)$ if the threshold is true under $\sigma$
    and $T_{i+1}(A,\mathbf A),\Lambda\Rightarrow$ otherwise. -/)]
def evalThr.gen [DecidableEq V] (σ : V → Bool) (Λ : List (Formula V)) :
    List (Formula V) → List (Derivation V) → ℕ → Derivation V
  | [], _, 0 => evalThrZero.gen Λ []
  | [], _, j + 1 => evalThrLt.gen Λ [] (j + 1)
  | _ :: _, [], _ => []
  | A :: As, _ :: _, 0 => evalThrZero.gen Λ (A :: As)
  | A :: As, π :: πs, i + 1 =>
    if eval σ A = true then
      if i ≤ As.countP (eval σ) then
        evalThrPosTrue.gen Λ A As i (evalThr.gen σ Λ As πs i) π
      else evalThrNegTrue.gen Λ A As i (evalThr.gen σ Λ As πs i)
    else
      if i + 1 ≤ As.countP (eval σ) then
        evalThrPosFalse.gen Λ A As i (evalThr.gen σ Λ As πs (i + 1))
      else evalThrNegFalse.gen Λ A As i (evalThr.gen σ Λ As πs (i + 1)) π

theorem evalThr.gen_cons_succ [DecidableEq V] (σ : V → Bool) (Λ : List (Formula V))
    (A : Formula V) (As : List (Formula V)) (π : Derivation V) (πs : List (Derivation V))
    (i : ℕ) :
    evalThr.gen σ Λ (A :: As) (π :: πs) (i + 1) =
      if eval σ A = true then
        if i ≤ As.countP (eval σ) then
          evalThrPosTrue.gen Λ A As i (evalThr.gen σ Λ As πs i) π
        else evalThrNegTrue.gen Λ A As i (evalThr.gen σ Λ As πs i)
      else
        if i + 1 ≤ As.countP (eval σ) then
          evalThrPosFalse.gen Λ A As i (evalThr.gen σ Λ As πs (i + 1))
        else evalThrNegFalse.gen Λ A As i (evalThr.gen σ Λ As πs (i + 1)) π := rfl

/-- Evaluation of a threshold from the evaluations of its arguments (`PTK.eval_thr_aux`), with
the generator `evalThr.gen`. The family of the library (`∀ A ∈ As, …`) is a list of
derivations aligned with `As`; the induction is the induction of the library. -/
@[blueprint "uni:realizes-eval-thr"
  (statement := /-- \emph{Evaluation of a threshold, with its generator.} Let $\Lambda$ be a
    list of formulas of depth $\le d$ and size $\le2q$, $\sigma$ an assignment, $\mathbf A$ a
    list of $m$ formulas of total size $n$ with $\mathrm{dp}(\mathbf A)+1\le d$, and
    $\boldsymbol\pi$ a list of lists of lines aligned with $\mathbf A$ such that $\pi_A$
    realizes $\mathsf{PTK}[d,e_A]\vdash_{\mathcal H}\Lambda\Rightarrow A$ if $\sigma(A)=1$ and
    $\mathsf{PTK}[d,e_A]\vdash_{\mathcal H}A,\Lambda\Rightarrow$ if $\sigma(A)=0$. Then, with
    $s=\sum_Ae_A+(m+1)\bigl(48(n+1)^3+10(2n+2q+3)\bigr)$, for every $j$ the list
    $\mathrm{evalThr}_\sigma(\Lambda;\mathbf A;\boldsymbol\pi;j)$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Lambda\Rightarrow T_j(\mathbf A)$ if
    $j\le\#\{A:\sigma(A)=1\}$, and
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}T_j(\mathbf A),\Lambda\Rightarrow$ otherwise. -/)]
theorem Realizes.eval_thr_aux [DecidableEq V] {Λ : List (Formula V)} {σ : V → Bool}
    {e : Formula V → ℕ} {d q : ℕ} (hΛd : depthList Λ ≤ d) (hΛs : sizeList Λ ≤ 2 * q)
    {As : List (Formula V)} {πs : List (Derivation V)} (hd : depthList As + 1 ≤ d)
    (hAs : List.Forall₂ (fun π A => (A.eval σ = true → Realizes π hyps d (e A) (Λ ⟹ [A])) ∧
      (A.eval σ = false → Realizes π hyps d (e A) (A :: Λ ⟹ []))) πs As) (j : ℕ) :
    (j ≤ As.countP (eval σ) → Realizes (evalThr.gen σ Λ As πs j) hyps d
        ((As.map e).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * q + 3))) (Λ ⟹ [thr j As])) ∧
      (As.countP (eval σ) < j → Realizes (evalThr.gen σ Λ As πs j) hyps d
        ((As.map e).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * q + 3)))
        (thr j As :: Λ ⟹ [])) := by
  /-- Induction on the aligned lists, for all $j$. -/
  induction hAs generalizing j with
  | nil =>
    cases j with
    | zero =>
      exact ⟨fun _ => ((evalThrZero.pack Λ []).2 hΛd hΛs hd).mono_bounds le_rfl
        (by simpa using evalThr_size_nil q), fun hj => absurd hj (by simp)⟩
    | succ j =>
      exact ⟨fun hj => absurd hj (by simp), fun _ =>
        ((evalThrLt.pack Λ [] (j + 1)).2 hΛd hΛs hd (by simp)).mono_bounds le_rfl
          (by simpa using evalThr_size_nil q)⟩
  | @cons π A πs As hA _ ih =>
    have hd' : depthList As + 1 ≤ d := by seq_arith
    have ih' := fun i => ih hd' i
    generalize hS' : (As.map e).sum + (As.length + 1) *
      (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * q + 3)) = S' at ih'
    have hcube := two_mul_add_three_le (sizeList (A :: As))
    have fin : ∀ X, X ≤ S' + e A + 48 * (sizeList (A :: As) + 1) ^ 3 +
          10 * (2 * sizeList (A :: As) + 2 * q + 3) →
        X ≤ ((A :: As).map e).sum + ((A :: As).length + 1) *
          (48 * (sizeList (A :: As) + 1) ^ 3 + 10 * (2 * sizeList (A :: As) + 2 * q + 3)) := by
      intro X hX
      refine hX.trans ?_
      simp only [List.map_cons, List.sum_cons, List.length_cons, sizeList_cons]
      exact evalThr_size_step As.length A.size (sizeList As) q S' (e A) ((As.map e).sum) hS'
    cases j with
    | zero =>
      /-- $j=0$: the initial sequent $\Rightarrow T_0(A,\mathbf A)$, weakened. -/
      exact ⟨fun _ => ((evalThrZero.pack Λ (A :: As)).2 hΛd hΛs hd).mono_bounds le_rfl
        (fin _ (by seq_arith)), fun hj => absurd hj (by simp)⟩
    | succ i =>
      rw [evalThr.gen_cons_succ]
      cases hAe : eval σ A with
      | true =>
        have hcnt : (A :: As).countP (eval σ) = As.countP (eval σ) + 1 :=
          List.countP_cons_of_pos (by simpa using hAe)
        rw [ite_eq_left rfl, hcnt]
        by_cases hc : i ≤ As.countP (eval σ)
        · /-- $A$ true, threshold true. -/
          rw [ite_eq_left hc]
          exact ⟨fun _ => ((evalThrPosTrue.pack Λ A As i _ π).2 hΛd hΛs hd ((ih' i).1 hc)
            (hA.1 hAe)).mono_bounds le_rfl (fin _ le_rfl), fun hj => absurd hj (by omega)⟩
        · /-- $A$ true, threshold false. -/
          rw [ite_eq_right hc]
          exact ⟨fun hj => absurd hj (by omega), fun _ =>
            ((evalThrNegTrue.pack Λ A As i _).2 (eA := e A) hΛd hΛs hd
              ((ih' i).2 (by omega))).mono_bounds le_rfl (fin _ le_rfl)⟩
      | false =>
        have hcnt : (A :: As).countP (eval σ) = As.countP (eval σ) :=
          List.countP_cons_of_neg (by simp [hAe])
        rw [ite_eq_right (by simp), hcnt]
        by_cases hc : i + 1 ≤ As.countP (eval σ)
        · /-- $A$ false, threshold true. -/
          rw [ite_eq_left hc]
          exact ⟨fun _ => ((evalThrPosFalse.pack Λ A As i _).2 (eA := e A) hΛd hΛs hd
            ((ih' (i + 1)).1 hc)).mono_bounds le_rfl (fin _ le_rfl),
            fun hj => absurd hj (by omega)⟩
        · /-- $A$ false, threshold false. -/
          rw [ite_eq_right hc]
          exact ⟨fun hj => absurd hj (by omega), fun _ =>
            ((evalThrNegFalse.pack Λ A As i _ π).2 hΛd hΛs hd ((ih' (i + 1)).2 (by omega))
              (hA.2 hAe)).mono_bounds le_rfl (fin _ le_rfl)⟩

/-- `PTK.eval_thr_aux` from the generator: the realizers of the family are chosen (in a
proposition). -/
example {Λ : List (Formula V)} {σ : V → Bool} {e : Formula V → ℕ} {d q : ℕ}
    (hΛd : depthList Λ ≤ d) (hΛs : sizeList Λ ≤ 2 * q) (As : List (Formula V))
    (hd : depthList As + 1 ≤ d)
    (hAs : ∀ A ∈ As, (A.eval σ = true → Derives hyps d (e A) (Λ ⟹ [A])) ∧
      (A.eval σ = false → Derives hyps d (e A) (A :: Λ ⟹ []))) (j : ℕ) :
    (j ≤ As.countP (eval σ) → Derives hyps d
        ((As.map e).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * q + 3))) (Λ ⟹ [thr j As])) ∧
      (As.countP (eval σ) < j → Derives hyps d
        ((As.map e).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * q + 3)))
        (thr j As :: Λ ⟹ [])) := by
  classical
  have hex : ∀ A, ∃ π, A ∈ As → (A.eval σ = true → Realizes π hyps d (e A) (Λ ⟹ [A])) ∧
      (A.eval σ = false → Realizes π hyps d (e A) (A :: Λ ⟹ [])) := fun A => by
    by_cases hA : A ∈ As
    · cases hAe : eval σ A with
      | true =>
        obtain ⟨π, hπ⟩ := ((hAs A hA).1 hAe).exists_realizes
        exact ⟨π, fun _ => ⟨fun _ => hπ, fun h => by simp at h⟩⟩
      | false =>
        obtain ⟨π, hπ⟩ := ((hAs A hA).2 hAe).exists_realizes
        exact ⟨π, fun _ => ⟨fun h => by simp at h, fun _ => hπ⟩⟩
    · exact ⟨[], fun h => absurd h hA⟩
  choose ε hε using hex
  have h := Realizes.eval_thr_aux (hyps := hyps) (πs := As.map ε) hΛd hΛs hd
    (by rw [List.forall₂_map_left_iff, List.forall₂_same]; exact hε) j
  exact ⟨fun hj => (h.1 hj).derives, fun hj => (h.2 hj).derives⟩

/-! ### Evaluation of a formula -/

mutual
/-- The generator of the evaluation lemma: for an assignment `σ`, a list `xs` of variables and
a formula `C`, a derivation of `λ_σ ⟹ C` if `C` is true under `σ` and of `C, λ_σ ⟹` if it is
false, where `λ_σ = lits xs (xs.map σ)`. Structural recursion on the formula. -/
@[blueprint "uni:eval-gen"
  (statement := /-- The \emph{generator of the evaluation lemma}
    $\mathrm{eval}_\sigma(x;C)$, for an assignment $\sigma$, a list $x$ of variables with its
    list $\lambda_\sigma$ of literals and a formula $C$, by recursion on $C$:
    for a variable $v$, the weakening of $v\Rightarrow v$ (if $\sigma(v)=1$) or of
    $\neg v,v\Rightarrow$ (if $\sigma(v)=0$); for $\neg A$, the generator for $A$ followed by
    the negation rule on the other side; for $T_j(\mathbf A)$, the generator
    $\mathrm{evalThr}_\sigma$ of the evaluation of a threshold applied to the generators for
    the arguments. -/)]
def evalGen [DecidableEq V] (σ : V → Bool) (xs : List V) : Formula V → Derivation V
  | var v =>
    if σ v = true then
      weakenLe.gen [var v] [var v] (lits xs (xs.map σ)) [var v]
        (rule₀Le.gen ([var v] ⟹ [var v]))
    else
      weakenLe.gen [neg (var v), var v] [] (var v :: lits xs (xs.map σ)) []
        (negAxLeft.gen (var v))
  | neg A =>
    if eval σ A = true then negL.gen A (lits xs (xs.map σ)) [] (evalGen σ xs A)
    else negR.gen A (lits xs (xs.map σ)) [] (evalGen σ xs A)
  | thr j As => evalThr.gen σ (lits xs (xs.map σ)) As (evalGenList σ xs As) j
/-- The generators of the evaluation lemma for the formulas of a list (companion of
`evalGen`). -/
def evalGenList [DecidableEq V] (σ : V → Bool) (xs : List V) :
    List (Formula V) → List (Derivation V)
  | [] => []
  | A :: As => evalGen σ xs A :: evalGenList σ xs As
end

theorem evalGenList_eq_map [DecidableEq V] (σ : V → Bool) (xs : List V)
    (As : List (Formula V)) : evalGenList σ xs As = As.map (evalGen σ xs) := by
  induction As with
  | nil => rw [evalGenList, List.map_nil]
  | cons A As ih => rw [evalGenList, ih, List.map_cons]

/-- The evaluation lemma (`PTK.Derives.eval_aux`), with the generator `evalGen`. The proof is
the induction of the library. -/
@[blueprint "uni:realizes-eval"
  (statement := /-- \emph{Evaluation, with its generator.} Let $C$ be a formula, $x_1,\dots,x_q$
    a list of variables containing all variables of $C$, $\sigma$ an assignment and
    $\lambda_\sigma$ the list of the literals fixing $x_i$ to $\sigma(x_i)$. Then, with
    $d=\max(\mathrm{dp}(C),1)$ and $s=78\,|C|^5(q+1)$, the list $\mathrm{eval}_\sigma(x;C)$
    realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\lambda_\sigma\Rightarrow C$ if $\sigma(C)=1$,
    and $\mathsf{PTK}[d,s]\vdash_{\mathcal H}C,\lambda_\sigma\Rightarrow$ if $\sigma(C)=0$. -/)]
theorem Realizes.eval_aux [DecidableEq V] (σ : V → Bool) (xs : List V) (C : Formula V)
    (hC : C.vars ⊆ xs) :
    (C.eval σ = true → Realizes (evalGen σ xs C) hyps (max C.depth 1)
        (78 * C.size ^ 5 * (xs.length + 1)) (lits xs (xs.map σ) ⟹ [C])) ∧
      (C.eval σ = false → Realizes (evalGen σ xs C) hyps (max C.depth 1)
        (78 * C.size ^ 5 * (xs.length + 1)) (C :: lits xs (xs.map σ) ⟹ [])) := by
  /-- Induction on the formula. -/
  have hΛs := sizeList_lits_le xs (xs.map σ)
  have hΛd := depthList_lits_le xs (xs.map σ)
  induction C with
  | var v =>
    /-- A variable: its literal is in $\lambda_\sigma$; weaken $v\Rightarrow v$ resp.
    $\neg v,v\Rightarrow$. -/
    have hv : v ∈ xs := hC (by simp)
    have hm := mem_lits_map σ hv
    constructor
    · intro h
      have hσ : σ v = true := by simpa using h
      rw [hσ] at hm
      have hm' : var v ∈ lits xs (xs.map σ) := hm
      have a0 : Realizes _ hyps 1 3 ([var v] ⟹ [var v]) :=
        Realizes.rule₀_le (.ax (var v)) rfl rfl (by seq_arith) (by seq_arith)
      have a1 := a0.weaken_le (L := 2 * xs.length + 2) (Γ' := lits xs (xs.map σ))
        (Δ' := [var v]) (by simpa using hm') (List.Subset.refl _) (by seq_arith) (by seq_arith)
      rw [evalGen, ite_eq_left hσ]
      refine a1.mono_bounds (by simp) ?_
      simp only [size_var, one_pow]
      omega
    · intro h
      have hσ : σ v = false := by simpa using h
      rw [hσ] at hm
      have hm' : neg (var v) ∈ lits xs (xs.map σ) := hm
      have w0 : Realizes _ hyps 1 7 ([neg (var v), var v] ⟹ []) :=
        (Realizes.neg_ax_left (var v)).mono_bounds (by simp) (by simp)
      have w1 := w0.weaken_le (L := 2 * xs.length + 2) (Γ' := var v :: lits xs (xs.map σ))
        (Δ' := []) (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hm', by simp⟩)
        (List.Subset.refl _) (by seq_arith) (by seq_arith)
      rw [evalGen, ite_eq_right (by simp [hσ])]
      refine w1.mono_bounds (by simp) ?_
      simp only [size_var, one_pow]
      omega
  | neg A ih =>
    /-- A negation: negation right resp. left on the derivation for $A$. -/
    obtain ⟨iht, ihf⟩ := ih (by simpa using hC)
    have hsz := evalNeg_size_le A.size xs.length (sizeList (lits xs (xs.map σ))) hΛs
    constructor
    · intro h
      have hA : A.eval σ = false := by simpa using h
      rw [evalGen, ite_eq_right (by simp [hA])]
      exact (ihf hA).negR.mono_bounds (by seq_arith) (by seq_arith)
    · intro h
      have hA : A.eval σ = true := by simpa using h
      rw [evalGen, ite_eq_left hA]
      exact (iht hA).negL.mono_bounds (by seq_arith) (by seq_arith)
  | thr j As ih =>
    /-- A threshold: evaluate the arguments (induction hypothesis), then the threshold. -/
    have hAs : List.Forall₂ (fun π A =>
        (A.eval σ = true → Realizes π hyps (depthList As + 1)
          (78 * A.size ^ 5 * (xs.length + 1)) (lits xs (xs.map σ) ⟹ [A])) ∧
        (A.eval σ = false → Realizes π hyps (depthList As + 1)
          (78 * A.size ^ 5 * (xs.length + 1)) (A :: lits xs (xs.map σ) ⟹ [])))
        (evalGenList σ xs As) As := by
      rw [evalGenList_eq_map, List.forall₂_map_left_iff, List.forall₂_same]
      intro A hA
      have hdA := depth_le_depthList hA
      obtain ⟨iht, ihf⟩ := ih A hA (List.Subset.trans (vars_subset_of_mem j hA) hC)
      exact ⟨fun h => (iht h).mono_bounds (by omega) le_rfl,
        fun h => (ihf h).mono_bounds (by omega) le_rfl⟩
    have key := Realizes.eval_thr_aux (hyps := hyps)
      (e := fun A => 78 * A.size ^ 5 * (xs.length + 1)) (q := xs.length)
      (d := depthList As + 1) (by omega) hΛs le_rfl hAs j
    have hsize : (As.map fun A => 78 * A.size ^ 5 * (xs.length + 1)).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * xs.length + 3)) ≤
        78 * (thr j As).size ^ 5 * (xs.length + 1) := by
      rw [size_thr]
      exact (Nat.add_le_add (sum_map_evalSize_le As xs.length)
        (evalThr_overhead_le xs.length (length_le_sizeList As))).trans
        (evalThr_pow_le (sizeList As) xs.length)
    have hdepth : depthList As + 1 ≤ max (thr j As).depth 1 := by seq_arith
    rw [evalGen]
    constructor
    · intro h
      exact (key.1 (by simpa using h)).mono_bounds hdepth hsize
    · intro h
      exact (key.2 (by simpa using h)).mono_bounds hdepth hsize

example : type_of% @Derives.eval_aux.{u} := fun {_ hyps} σ xs C hC => by
  classical
  have h := Realizes.eval_aux (hyps := hyps) σ xs C hC
  exact ⟨fun hC => (h.1 hC).derives, fun hC => (h.2 hC).derives⟩

/-- Evaluation, true case (`PTK.Derives.eval_true`). -/
theorem Realizes.eval_true [DecidableEq V] (σ : V → Bool) (xs : List V) {C : Formula V}
    (hC : C.vars ⊆ xs) (h : C.eval σ = true) :
    Realizes (evalGen σ xs C) hyps (max C.depth 1) (78 * C.size ^ 5 * (xs.length + 1))
      (lits xs (xs.map σ) ⟹ [C]) :=
  (Realizes.eval_aux σ xs C hC).1 h

/-- Evaluation, false case (`PTK.Derives.eval_false`). -/
theorem Realizes.eval_false [DecidableEq V] (σ : V → Bool) (xs : List V) {C : Formula V}
    (hC : C.vars ⊆ xs) (h : C.eval σ = false) :
    Realizes (evalGen σ xs C) hyps (max C.depth 1) (78 * C.size ^ 5 * (xs.length + 1))
      (C :: lits xs (xs.map σ) ⟹ []) :=
  (Realizes.eval_aux σ xs C hC).2 h

end PTK

end TC0SubExp
