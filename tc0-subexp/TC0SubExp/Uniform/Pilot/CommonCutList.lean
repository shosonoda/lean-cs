import TC0SubExp.Proof.Branch
import TC0SubExp.Uniform.Pilot.Threshold

/-!
# Cutting a list of antecedent formulas as a generator (common to `LawStep` and `TreeNode`)

`cutList.pack` and `cutListUniform.pack` (`PTK.Derives.cut_list`, `PTK.Derives.cut_list_uniform`
of `Proof/Branch.lean`). The two files `LawStep.lean` and `TreeNode.lean` of the pilot both
needed them and neither imports the other, so they live here (stage U1b, part M).
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ}
  {Γ Δ : List (Formula V)} {π : Derivation V}

/-! ### Cutting a list of antecedent formulas -/

/-- Pack of `PTK.Derives.cut_list`, for a family of cut formulas `g i` with derivations `σ i`
indexed by a list. The recursion is the induction of the library proof; it changes the
derivation that is passed on (the cut with the first formula is applied to it). -/
def cutList.pack {ι : Type*} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) : (l : List ι) → (π : Derivation V) →
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ} {t : ι → ℕ},
      (∀ i ∈ l, Realizes (σ i) hyps d (t i) (Γ ⟹ g i :: Δ)) →
      Realizes π hyps d s (l.map g ++ Γ ⟹ Δ) →
      Realizes ρ hyps d (s + (l.map t).sum + l.length * (3 * Sequent.size (l.map g ++ Γ ⟹ Δ)))
        (Γ ⟹ Δ)}
  | [], π => ⟨_, fun {hyps d s t} _ h => by simpa using h⟩
  | i :: l, π => ⟨_, fun {hyps d s t} hAs h => by
      have h' : Realizes π hyps d s (g i :: (l.map g ++ Γ) ⟹ Δ) := h
      have hdep := h'.depth_le
      rw [Sequent.depth_cons_ante (g i) (l.map g ++ Γ) Δ] at hdep
      have c := (hAs i List.mem_cons_self).cut_of_subset (Γ := l.map g ++ Γ) (Δ := Δ) h'
        (List.subset_append_right _ _) (List.Subset.refl _) (List.Subset.refl _)
        (List.Subset.refl _)
      have c' := (cutList.pack g σ Γ Δ l _).2 (fun j hj => hAs j (List.mem_cons_of_mem _ hj))
        (c.mono_bounds (max_le le_rfl ((le_max_right _ _).trans hdep)) le_rfl)
      refine c'.mono_bounds le_rfl ?_
      have e : Sequent.size (g i :: l.map g ++ Γ ⟹ Δ) =
          (g i).size + Sequent.size (l.map g ++ Γ ⟹ Δ) :=
        Sequent.size_cons_ante (g i) (l.map g ++ Γ) Δ
      rw [List.map_cons, List.sum_cons, List.length_cons, List.map_cons, e]
      exact cutList_size_step s (t i) (l.map t).sum l.length
        (Sequent.size (l.map g ++ Γ ⟹ Δ)) (g i).size⟩

/-- The generator of `cutList.pack`. -/
def cutList.gen {ι : Type*} (g : ι → Formula V) (σ : ι → Derivation V) (Γ Δ : List (Formula V))
    (l : List ι) (π : Derivation V) : Derivation V :=
  (cutList.pack g σ Γ Δ l π).1

@[blueprint "uni:realizes-cut-list"
  (statement := /-- \emph{Cutting a list of antecedent formulas, as a generator.} Let $l$ be a
    list of indices with formulas $g(i)$ and lists of lines $\sigma(i)$ realizing
    $\mathsf{PTK}[d,t_i]\vdash_{\mathcal H}\Gamma\Rightarrow g(i),\Delta$, and let $\pi$ realize
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}g(l),\Gamma\Rightarrow\Delta$. The generator, defined
    by recursion on $l$ (cut the first formula, then continue with the result), realizes
    $\mathsf{PTK}[d,\ s+\sum_i t_i+|l|\cdot3\,|g(l),\Gamma\Rightarrow\Delta|]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Realizes.cut_list {ι : Type*} (l : List ι) {g : ι → Formula V} {σ : ι → Derivation V}
    {t : ι → ℕ} (hAs : ∀ i ∈ l, Realizes (σ i) hyps d (t i) (Γ ⟹ g i :: Δ))
    (h : Realizes π hyps d s (l.map g ++ Γ ⟹ Δ)) :
    Realizes (cutList.gen g σ Γ Δ l π) hyps d
      (s + (l.map t).sum + l.length * (3 * Sequent.size (l.map g ++ Γ ⟹ Δ))) (Γ ⟹ Δ) :=
  (cutList.pack g σ Γ Δ l π).2 hAs h

/-- The unfolding equations of the generator of `cut_list`. -/
theorem cutList.gen_nil {ι : Type*} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) (π : Derivation V) : cutList.gen g σ Γ Δ [] π = π := rfl

theorem cutList.gen_cons {ι : Type*} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) (i : ι) (l : List ι) (π : Derivation V) :
    cutList.gen g σ Γ Δ (i :: l) π =
      cutList.gen g σ Γ Δ l
        (cutOfSubset.gen (g i) Γ (l.map g ++ Γ) Δ Δ (l.map g ++ Γ) Δ (σ i) π) := rfl

/-- Pack of `PTK.Derives.cut_list_uniform`. -/
def cutListUniform.pack {ι : Type*} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) (l : List ι) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s t : ℕ},
      (∀ i ∈ l, Realizes (σ i) hyps d t (Γ ⟹ g i :: Δ)) →
      Realizes π hyps d s (l.map g ++ Γ ⟹ Δ) →
      Realizes ρ hyps d (s + l.length * (t + 3 * Sequent.size (l.map g ++ Γ ⟹ Δ))) (Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s t} hAs h => by
    refine (Realizes.cut_list l (t := fun _ => t) hAs h).mono_bounds le_rfl (le_of_eq ?_)
    rw [sum_map_const]
    ring⟩

/-- The generator of `cutListUniform.pack`. -/
def cutListUniform.gen {ι : Type*} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) (l : List ι) (π : Derivation V) : Derivation V :=
  (cutListUniform.pack g σ Γ Δ l π).1

theorem Realizes.cut_list_uniform {ι : Type*} (l : List ι) {g : ι → Formula V}
    {σ : ι → Derivation V} {t : ℕ} (hAs : ∀ i ∈ l, Realizes (σ i) hyps d t (Γ ⟹ g i :: Δ))
    (h : Realizes π hyps d s (l.map g ++ Γ ⟹ Δ)) :
    Realizes (cutListUniform.gen g σ Γ Δ l π) hyps d
      (s + l.length * (t + 3 * Sequent.size (l.map g ++ Γ ⟹ Δ))) (Γ ⟹ Δ) :=
  (cutListUniform.pack g σ Γ Δ l π).2 hAs h

end PTK

end TC0SubExp
