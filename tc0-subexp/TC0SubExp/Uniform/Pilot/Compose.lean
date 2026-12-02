import TC0SubExp.Uniform.Pilot.Realizes

/-!
# `Proof/Compose.lean` as packs (pilot U0 of the uniformity theorem, part P1)

Every derivation-producing theorem `PTK.Derives.X` of `TC0SubExp/Proof/Compose.lean` is stated
again with its derivation named:

* `X.pack data : {ρ // ∀ bounds, hypotheses → Realizes ρ …}`, written
  `⟨_, fun … => by <the proof of the library>⟩`: Lean finds the generator while it checks the
  proof. The data arguments are the formulas, the lists of formulas and the derivations of the
  premises; the bounds and all hypotheses (also inclusions of lists) are quantified inside the
  subtype, so that the generator cannot depend on them.
* `X.gen data`, the generator (the first component of the pack), a named function so that its
  certificate can be a `fun_prop` lemma (`ComposeCert.lean`).
* `PTK.Realizes.X`, the statement in the form of the library (same name, same arguments, with
  `Realizes (X.gen …)` in place of `Derives`): a proof of the library that calls
  `Derives.X` or uses dot notation `h.X` compiles with `Derives` replaced by `Realizes`.
* an `example` of type `type_of% @Derives.X`: the statement of the library, proved from the
  pack in one line (nothing is proved twice).

The seven theorems of the library file that handle a list of lines (`mono_bounds`, `mono_hyps`,
`chain`, `of_rule₀`, `of_rule₁`, `of_rule₂` and `chain_list`) are the primitives of
`Realizes.lean`; their library statements are recovered here as well. One generator is written
by hand: weakening, because the instance of the structural rule contains the two inclusions,
which are hypotheses; its generator `π ++ [Γ' ⟹ Δ']` does not depend on them.
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} {hyps hyps' : Set (Sequent V)} {π π₁ π₂ : Derivation V}
  {S S₁ S₂ : Sequent V} {d d' s s' s₁ s₂ : ℕ} {A B C : Formula V}
  {Γ Δ Γ' Δ' Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)}

/-! ### The primitives: the statements of the library are recovered -/

/-- `PTK.Derives.mono_bounds` from the primitive `Realizes.mono_bounds`. -/
example (h : Derives hyps d s S) (hd : d ≤ d') (hs : s ≤ s') : Derives hyps d' s' S := by
  obtain ⟨π, hπ⟩ := h.exists_realizes
  exact (hπ.mono_bounds hd hs).derives

/-- `PTK.Derives.mono_hyps` from the primitive `Realizes.mono_hyps`. -/
example (h : Derives hyps d s S) (hsub : hyps ⊆ hyps') : Derives hyps' d s S := by
  obtain ⟨π, hπ⟩ := h.exists_realizes
  exact (hπ.mono_hyps hsub).derives

/-- `PTK.Derives.chain` from the primitive `Realizes.chain`. -/
example (h₁ : Derives hyps d s₁ S₁) (h₂ : Derives (insert S₁ hyps) d s₂ S₂) :
    Derives hyps d (s₁ + s₂) S₂ := by
  obtain ⟨π₁, hπ₁⟩ := h₁.exists_realizes
  obtain ⟨π₂, hπ₂⟩ := h₂.exists_realizes
  exact (hπ₁.chain hπ₂).derives

/-- Lemma chaining for a family of derivations indexed by a list (`PTK.Derives.chain_list`):
the generator concatenates the derivations of the family and the last derivation. -/
theorem Realizes.chain_list {ι : Type*} (l : List ι) {f : ι → Sequent V} {σ : ι → Derivation V}
    {t : ι → ℕ} (hPs : ∀ i ∈ l, Realizes (σ i) hyps d (t i) (f i))
    (h : Realizes π₂ (hyps ∪ {P | P ∈ l.map f}) d s₂ S) :
    Realizes (l.flatMap σ ++ π₂) hyps d ((l.map t).sum + s₂) S :=
  Realizes.chain_all (realizesAll_flatMap l hPs) h

/-- `PTK.Derives.chain_list` from `Realizes.chain_list`: the realizers of the family are chosen
(in a proposition), the index list is the list of sequents itself. -/
example (Ps : List (Sequent V)) {t : Sequent V → ℕ} (hPs : ∀ P ∈ Ps, Derives hyps d (t P) P)
    (h : Derives (hyps ∪ {P | P ∈ Ps}) d s₂ S) : Derives hyps d ((Ps.map t).sum + s₂) S := by
  obtain ⟨π₂, hπ₂⟩ := h.exists_realizes
  have hex : ∀ P, ∃ π, P ∈ Ps → Realizes π hyps d (t P) (id P) := fun P => by
    by_cases hP : P ∈ Ps
    · exact (hPs P hP).imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hP⟩
  choose σ hσ using hex
  rw [← List.map_id Ps] at hπ₂
  exact (Realizes.chain_list Ps hσ hπ₂).derives

/-- `PTK.Derives.of_rule₀` from the primitive `Realizes.of_rule₀`. -/
example (r : Rule V) (hr : r.premises = []) :
    Derives hyps r.conclusion.depth r.conclusion.size r.conclusion :=
  (Realizes.of_rule₀ r hr).derives

/-- `PTK.Derives.of_rule₁` from the primitive `Realizes.of_rule₁`. -/
example (r : Rule V) {P : Sequent V} (hr : r.premises = [P]) (h : Derives hyps d s P) :
    Derives hyps (max d r.conclusion.depth) (s + r.conclusion.size) r.conclusion := by
  obtain ⟨π, hπ⟩ := h.exists_realizes
  exact (Realizes.of_rule₁ r hr hπ).derives

/-- `PTK.Derives.of_rule₂` from the primitive `Realizes.of_rule₂`. -/
example (r : Rule V) {P₁ P₂ : Sequent V} (hr : r.premises = [P₁, P₂])
    (h₁ : Derives hyps d s₁ P₁) (h₂ : Derives hyps d s₂ P₂) :
    Derives hyps (max d r.conclusion.depth) (s₁ + s₂ + r.conclusion.size) r.conclusion := by
  obtain ⟨π₁, hπ₁⟩ := h₁.exists_realizes
  obtain ⟨π₂, hπ₂⟩ := h₂.exists_realizes
  exact (Realizes.of_rule₂ r hr hπ₁ hπ₂).derives

/-! ### Weakening -/

/-- Weakening (`PTK.Derives.weaken`). The generator is written by hand: the instance of the
structural rule contains the two inclusions, and the generator does not depend on them. -/
def weaken.pack (Γ Δ Γ' Δ' : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ}, Realizes π hyps d s (Γ ⟹ Δ) →
      Γ ⊆ Γ' → Δ ⊆ Δ' →
      Realizes ρ hyps (max d (Sequent.depth (Γ' ⟹ Δ'))) (s + Sequent.size (Γ' ⟹ Δ'))
        (Γ' ⟹ Δ')} :=
  ⟨π ++ [Γ' ⟹ Δ'], fun h hΓ hΔ => Realizes.of_rule₁ (.struct Γ Δ Γ' Δ' hΓ hΔ) rfl h⟩

/-- The generator of weakening: the derivation of the premise, then the weakened sequent. -/
def weaken.gen (Γ Δ Γ' Δ' : List (Formula V)) (π : Derivation V) : Derivation V :=
  (weaken.pack Γ Δ Γ' Δ' π).1

theorem Realizes.weaken (h : Realizes π hyps d s (Γ ⟹ Δ)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    Realizes (weaken.gen Γ Δ Γ' Δ' π) hyps (max d (Sequent.depth (Γ' ⟹ Δ')))
      (s + Sequent.size (Γ' ⟹ Δ')) (Γ' ⟹ Δ') :=
  (weaken.pack Γ Δ Γ' Δ' π).2 h hΓ hΔ

example : type_of% @Derives.weaken.{u} :=
  fun h hΓ hΔ =>
  let ⟨_, h⟩ := h.exists_realizes
  (h.weaken hΓ hΔ).derives

/-- Weakening without new depth (`PTK.Derives.weaken_of_depth_le`). -/
def weakenOfDepthLe.pack (Γ Δ Γ' Δ' : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ}, Realizes π hyps d s (Γ ⟹ Δ) →
      Γ ⊆ Γ' → Δ ⊆ Δ' → Sequent.depth (Γ' ⟹ Δ') ≤ d →
      Realizes ρ hyps d (s + Sequent.size (Γ' ⟹ Δ')) (Γ' ⟹ Δ')} :=
  ⟨_, fun h hΓ hΔ hd => (h.weaken hΓ hΔ).mono_bounds (max_le le_rfl hd) le_rfl⟩

/-- The generator of `weakenOfDepthLe.pack`. -/
def weakenOfDepthLe.gen (Γ Δ Γ' Δ' : List (Formula V)) (π : Derivation V) : Derivation V :=
  (weakenOfDepthLe.pack Γ Δ Γ' Δ' π).1

theorem Realizes.weaken_of_depth_le (h : Realizes π hyps d s (Γ ⟹ Δ)) (hΓ : Γ ⊆ Γ')
    (hΔ : Δ ⊆ Δ') (hd : Sequent.depth (Γ' ⟹ Δ') ≤ d) :
    Realizes (weakenOfDepthLe.gen Γ Δ Γ' Δ' π) hyps d (s + Sequent.size (Γ' ⟹ Δ'))
      (Γ' ⟹ Δ') :=
  (weakenOfDepthLe.pack Γ Δ Γ' Δ' π).2 h hΓ hΔ hd

example : type_of% @Derives.weaken_of_depth_le.{u} :=
  fun h hΓ hΔ hd =>
  let ⟨_, h⟩ := h.exists_realizes
  (h.weaken_of_depth_le hΓ hΔ hd).derives

/-! ### Cut -/

/-- Cut (`PTK.Derives.cut`). -/
def cut.pack (A : Formula V) (Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (Γ ⟹ A :: Δ) → Realizes π₂ hyps d s₂ (A :: Γ ⟹ Δ) →
      Realizes ρ hyps d (s₁ + s₂ + Sequent.size (Γ ⟹ Δ)) (Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    have hd : (Γ ⟹ Δ).depth ≤ d :=
      (Sequent.depth_le_of_subset (List.Subset.refl Γ) (List.subset_cons_self A Δ)).trans
        h₁.depth_le
    exact (Realizes.of_rule₂ (.cut A Γ Δ) rfl h₁ h₂).mono_bounds (max_le le_rfl hd) le_rfl⟩

/-- The generator of `cut.pack`. -/
def cut.gen (A : Formula V) (Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) : Derivation V :=
  (cut.pack A Γ Δ π₁ π₂).1

theorem Realizes.cut (h₁ : Realizes π₁ hyps d s₁ (Γ ⟹ A :: Δ))
    (h₂ : Realizes π₂ hyps d s₂ (A :: Γ ⟹ Δ)) :
    Realizes (cut.gen A Γ Δ π₁ π₂) hyps d (s₁ + s₂ + Sequent.size (Γ ⟹ Δ)) (Γ ⟹ Δ) :=
  (cut.pack A Γ Δ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.cut.{u} :=
  fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.cut h₂).derives

/-- Cut with contexts (`PTK.Derives.cut_of_subset`). -/
def cutOfSubset.pack (A : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (Γ₁ ⟹ A :: Δ₁) → Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ Δ₂) →
      Γ₁ ⊆ Γ → Γ₂ ⊆ Γ → Δ₁ ⊆ Δ → Δ₂ ⊆ Δ →
      Realizes ρ hyps (max d (Sequent.depth (Γ ⟹ Δ)))
        (s₁ + s₂ + 3 * Sequent.size (Γ ⟹ Δ) + 2 * A.size) (Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ => by
    have hA := h₁.depth_le
    rw [Sequent.depth_cons_succ A Γ₁ Δ₁] at hA
    have w₁ := h₁.weaken hΓ₁ (List.cons_subset_cons A hΔ₁)
    have w₂ := h₂.weaken (List.cons_subset_cons A hΓ₂) hΔ₂
    have hd₁ : max d (Γ ⟹ A :: Δ).depth ≤ max d (Γ ⟹ Δ).depth := by
      rw [Sequent.depth_cons_succ A Γ Δ]
      omega
    have hd₂ : max d (A :: Γ ⟹ Δ).depth ≤ max d (Γ ⟹ Δ).depth := by
      rw [Sequent.depth_cons_ante A Γ Δ]
      omega
    refine ((w₁.mono_bounds hd₁ le_rfl).cut (w₂.mono_bounds hd₂ le_rfl)).mono_bounds le_rfl ?_
    rw [Sequent.size_cons_succ A Γ Δ, Sequent.size_cons_ante A Γ Δ]
    omega⟩

/-- The generator of `cutOfSubset.pack`. -/
def cutOfSubset.gen (A : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) : Derivation V :=
  (cutOfSubset.pack A Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ π₁ π₂).1

theorem Realizes.cut_of_subset (h₁ : Realizes π₁ hyps d s₁ (Γ₁ ⟹ A :: Δ₁))
    (h₂ : Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ Δ₂)) (hΓ₁ : Γ₁ ⊆ Γ) (hΓ₂ : Γ₂ ⊆ Γ) (hΔ₁ : Δ₁ ⊆ Δ)
    (hΔ₂ : Δ₂ ⊆ Δ) :
    Realizes (cutOfSubset.gen A Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ π₁ π₂) hyps (max d (Sequent.depth (Γ ⟹ Δ)))
      (s₁ + s₂ + 3 * Sequent.size (Γ ⟹ Δ) + 2 * A.size) (Γ ⟹ Δ) :=
  (cutOfSubset.pack A Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ π₁ π₂).2 h₁ h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂

example : type_of% @Derives.cut_of_subset.{u} :=
  fun h₁ h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.cut_of_subset h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂).derives

/-- Cut with concatenated contexts (`PTK.Derives.cut_append`). -/
def cutAppend.pack (A : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (Γ₁ ⟹ A :: Δ₁) → Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ Δ₂) →
      Realizes ρ hyps d (s₁ + s₂ + 3 * Sequent.size (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂) + 2 * A.size)
        (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    have hd₁ := h₁.depth_le
    have hd₂ := h₂.depth_le
    rw [Sequent.depth_cons_succ A Γ₁ Δ₁] at hd₁
    rw [Sequent.depth_cons_ante A Γ₂ Δ₂] at hd₂
    refine (h₁.cut_of_subset h₂ (List.subset_append_left Γ₁ Γ₂) (List.subset_append_right Γ₁ Γ₂)
      (List.subset_append_left Δ₁ Δ₂) (List.subset_append_right Δ₁ Δ₂)).mono_bounds ?_ le_rfl
    rw [Sequent.depth_append Γ₁ Γ₂ Δ₁ Δ₂]
    omega⟩

/-- The generator of `cutAppend.pack`. -/
def cutAppend.gen (A : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)) (π₁ π₂ : Derivation V) :
    Derivation V :=
  (cutAppend.pack A Γ₁ Γ₂ Δ₁ Δ₂ π₁ π₂).1

theorem Realizes.cut_append (h₁ : Realizes π₁ hyps d s₁ (Γ₁ ⟹ A :: Δ₁))
    (h₂ : Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ Δ₂)) :
    Realizes (cutAppend.gen A Γ₁ Γ₂ Δ₁ Δ₂ π₁ π₂) hyps d
      (s₁ + s₂ + 3 * Sequent.size (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂) + 2 * A.size) (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂) :=
  (cutAppend.pack A Γ₁ Γ₂ Δ₁ Δ₂ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.cut_append.{u} :=
  fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.cut_append h₂).derives

/-- Cut with concatenated contexts, clean bound (`PTK.Derives.cut_append_le`). -/
def cutAppendLe.pack (A : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (Γ₁ ⟹ A :: Δ₁) → Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ Δ₂) →
      Realizes ρ hyps d (4 * (s₁ + s₂)) (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    have hs₁ := h₁.size_le
    have hs₂ := h₂.size_le
    rw [Sequent.size_cons_succ A Γ₁ Δ₁] at hs₁
    rw [Sequent.size_cons_ante A Γ₂ Δ₂] at hs₂
    have := Sequent.size_append Γ₁ Γ₂ Δ₁ Δ₂
    exact (h₁.cut_append h₂).mono_bounds le_rfl (by omega)⟩

/-- The generator of `cutAppendLe.pack`. -/
def cutAppendLe.gen (A : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)) (π₁ π₂ : Derivation V) :
    Derivation V :=
  (cutAppendLe.pack A Γ₁ Γ₂ Δ₁ Δ₂ π₁ π₂).1

theorem Realizes.cut_append_le (h₁ : Realizes π₁ hyps d s₁ (Γ₁ ⟹ A :: Δ₁))
    (h₂ : Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ Δ₂)) :
    Realizes (cutAppendLe.gen A Γ₁ Γ₂ Δ₁ Δ₂ π₁ π₂) hyps d (4 * (s₁ + s₂))
      (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂) :=
  (cutAppendLe.pack A Γ₁ Γ₂ Δ₁ Δ₂ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.cut_append_le.{u} :=
  fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.cut_append_le h₂).derives

/-! ### Negation rules and identities -/

/-- Negation left (`PTK.Derives.negL`). -/
def negL.pack (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s (Γ ⟹ A :: Δ) →
      Realizes ρ hyps (max d (A.depth + 1)) (s + Sequent.size (neg A :: Γ ⟹ Δ))
        (neg A :: Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s} h => by
    have hd := h.depth_le
    rw [Sequent.depth_cons_succ A Γ Δ] at hd
    have hc : (neg A :: Γ ⟹ Δ).depth = max (A.depth + 1) (Γ ⟹ Δ).depth := by
      rw [Sequent.depth_cons_ante (neg A) Γ Δ, depth_neg]
    refine (Realizes.of_rule₁ (.negL A Γ Δ) rfl h).mono_bounds ?_ le_rfl
    change max d (neg A :: Γ ⟹ Δ).depth ≤ max d (A.depth + 1)
    omega⟩

/-- The generator of `negL.pack`. -/
def negL.gen (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) : Derivation V :=
  (negL.pack A Γ Δ π).1

theorem Realizes.negL (h : Realizes π hyps d s (Γ ⟹ A :: Δ)) :
    Realizes (negL.gen A Γ Δ π) hyps (max d (A.depth + 1))
      (s + Sequent.size (neg A :: Γ ⟹ Δ)) (neg A :: Γ ⟹ Δ) :=
  (negL.pack A Γ Δ π).2 h

example : type_of% @Derives.negL.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizes
  h.negL.derives

/-- Negation right (`PTK.Derives.negR`). -/
def negR.pack (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s (A :: Γ ⟹ Δ) →
      Realizes ρ hyps (max d (A.depth + 1)) (s + Sequent.size (Γ ⟹ neg A :: Δ))
        (Γ ⟹ neg A :: Δ)} :=
  ⟨_, fun {hyps d s} h => by
    have hd := h.depth_le
    rw [Sequent.depth_cons_ante A Γ Δ] at hd
    have hc : (Γ ⟹ neg A :: Δ).depth = max (A.depth + 1) (Γ ⟹ Δ).depth := by
      rw [Sequent.depth_cons_succ (neg A) Γ Δ, depth_neg]
    refine (Realizes.of_rule₁ (.negR A Γ Δ) rfl h).mono_bounds ?_ le_rfl
    change max d (Γ ⟹ neg A :: Δ).depth ≤ max d (A.depth + 1)
    omega⟩

/-- The generator of `negR.pack`. -/
def negR.gen (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) : Derivation V :=
  (negR.pack A Γ Δ π).1

theorem Realizes.negR (h : Realizes π hyps d s (A :: Γ ⟹ Δ)) :
    Realizes (negR.gen A Γ Δ π) hyps (max d (A.depth + 1))
      (s + Sequent.size (Γ ⟹ neg A :: Δ)) (Γ ⟹ neg A :: Δ) :=
  (negR.pack A Γ Δ π).2 h

example : type_of% @Derives.negR.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizes
  h.negR.derives

/-- Identity (`PTK.Derives.ax`). -/
def ax.pack (A : Formula V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps A.depth (2 * A.size + 1) ([A] ⟹ [A])} :=
  ⟨_, fun {hyps} => by
    refine (Realizes.of_rule₀ (hyps := hyps) (.ax A) rfl).mono_bounds ?_ ?_
    · change ([A] ⟹ [A]).depth ≤ A.depth
      simp only [Sequent.depth_mk, depthList_cons, depthList_nil]
      omega
    · change ([A] ⟹ [A]).size ≤ 2 * A.size + 1
      simp only [Sequent.size_mk, sizeList_cons, sizeList_nil]
      omega⟩

/-- The generator of `ax.pack`. -/
def ax.gen (A : Formula V) : Derivation V := (ax.pack A).1

theorem Realizes.ax (A : Formula V) :
    Realizes (ax.gen A) hyps A.depth (2 * A.size + 1) ([A] ⟹ [A]) :=
  (ax.pack A).2

example : type_of% @Derives.ax.{u} := fun A => (Realizes.ax A).derives

/-- Contradiction (`PTK.Derives.neg_ax_left`). -/
def negAxLeft.pack (A : Formula V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (A.depth + 1) (4 * A.size + 3) ([neg A, A] ⟹ [])} :=
  ⟨_, fun {hyps} => by
    refine (Realizes.ax (hyps := hyps) A).negL.mono_bounds ?_ ?_
    · omega
    · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, size_neg]
      omega⟩

/-- The generator of `negAxLeft.pack`. -/
def negAxLeft.gen (A : Formula V) : Derivation V := (negAxLeft.pack A).1

theorem Realizes.neg_ax_left (A : Formula V) :
    Realizes (negAxLeft.gen A) hyps (A.depth + 1) (4 * A.size + 3) ([neg A, A] ⟹ []) :=
  (negAxLeft.pack A).2

example : type_of% @Derives.neg_ax_left.{u} := fun A => (Realizes.neg_ax_left A).derives

/-- Excluded middle (`PTK.Derives.neg_ax_right`). -/
def negAxRight.pack (A : Formula V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (A.depth + 1) (4 * A.size + 3) ([] ⟹ [neg A, A])} :=
  ⟨_, fun {hyps} => by
    refine (Realizes.ax (hyps := hyps) A).negR.mono_bounds ?_ ?_
    · omega
    · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, size_neg]
      omega⟩

/-- The generator of `negAxRight.pack`. -/
def negAxRight.gen (A : Formula V) : Derivation V := (negAxRight.pack A).1

theorem Realizes.neg_ax_right (A : Formula V) :
    Realizes (negAxRight.gen A) hyps (A.depth + 1) (4 * A.size + 3) ([] ⟹ [neg A, A]) :=
  (negAxRight.pack A).2

example : type_of% @Derives.neg_ax_right.{u} := fun A => (Realizes.neg_ax_right A).derives

/-- Double negation elimination (`PTK.Derives.neg_neg_left`). -/
def negNegLeft.pack (A : Formula V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (A.depth + 2) (6 * A.size + 6) ([neg (neg A)] ⟹ [A])} :=
  ⟨_, fun {hyps} => by
    refine (Realizes.neg_ax_right (hyps := hyps) A).negL.mono_bounds ?_ ?_
    · rw [depth_neg]
      omega
    · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, size_neg]
      omega⟩

/-- The generator of `negNegLeft.pack`. -/
def negNegLeft.gen (A : Formula V) : Derivation V := (negNegLeft.pack A).1

theorem Realizes.neg_neg_left (A : Formula V) :
    Realizes (negNegLeft.gen A) hyps (A.depth + 2) (6 * A.size + 6) ([neg (neg A)] ⟹ [A]) :=
  (negNegLeft.pack A).2

example : type_of% @Derives.neg_neg_left.{u} := fun A => (Realizes.neg_neg_left A).derives

/-- Double negation introduction (`PTK.Derives.neg_neg_right`). -/
def negNegRight.pack (A : Formula V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (A.depth + 2) (6 * A.size + 6) ([A] ⟹ [neg (neg A)])} :=
  ⟨_, fun {hyps} => by
    refine (Realizes.neg_ax_left (hyps := hyps) A).negR.mono_bounds ?_ ?_
    · rw [depth_neg]
      omega
    · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, size_neg]
      omega⟩

/-- The generator of `negNegRight.pack`. -/
def negNegRight.gen (A : Formula V) : Derivation V := (negNegRight.pack A).1

theorem Realizes.neg_neg_right (A : Formula V) :
    Realizes (negNegRight.gen A) hyps (A.depth + 2) (6 * A.size + 6) ([A] ⟹ [neg (neg A)]) :=
  (negNegRight.pack A).2

example : type_of% @Derives.neg_neg_right.{u} := fun A => (Realizes.neg_neg_right A).derives

/-- Inversion of negation left (`PTK.Derives.negL_inv`). -/
def negLInv.pack (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s (neg A :: Γ ⟹ Δ) →
      Realizes ρ hyps d (s + 3 * Sequent.size (Γ ⟹ A :: Δ) + 6 * A.size + 5) (Γ ⟹ A :: Δ)} :=
  ⟨_, fun {hyps d s} h => by
    have hd := h.depth_le
    rw [Sequent.depth_cons_ante (neg A) Γ Δ, depth_neg] at hd
    have hem : Realizes _ hyps d (4 * A.size + 3) ([] ⟹ neg A :: [A]) :=
      (Realizes.neg_ax_right A).mono_bounds (by omega) le_rfl
    refine (hem.cut_of_subset h (List.nil_subset Γ) (List.Subset.refl Γ)
      (List.cons_subset_cons A (List.nil_subset Δ)) (List.subset_cons_self A Δ)).mono_bounds ?_ ?_
    · rw [Sequent.depth_cons_succ A Γ Δ]
      omega
    · rw [size_neg]
      omega⟩

/-- The generator of `negLInv.pack`. -/
def negLInv.gen (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) : Derivation V :=
  (negLInv.pack A Γ Δ π).1

theorem Realizes.negL_inv (h : Realizes π hyps d s (neg A :: Γ ⟹ Δ)) :
    Realizes (negLInv.gen A Γ Δ π) hyps d (s + 3 * Sequent.size (Γ ⟹ A :: Δ) + 6 * A.size + 5)
      (Γ ⟹ A :: Δ) :=
  (negLInv.pack A Γ Δ π).2 h

example : type_of% @Derives.negL_inv.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizes
  h.negL_inv.derives

/-- Inversion of negation right (`PTK.Derives.negR_inv`). -/
def negRInv.pack (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s (Γ ⟹ neg A :: Δ) →
      Realizes ρ hyps d (s + 3 * Sequent.size (A :: Γ ⟹ Δ) + 6 * A.size + 5) (A :: Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s} h => by
    have hd := h.depth_le
    rw [Sequent.depth_cons_succ (neg A) Γ Δ, depth_neg] at hd
    have hcontra : Realizes _ hyps d (4 * A.size + 3) (neg A :: [A] ⟹ []) :=
      (Realizes.neg_ax_left A).mono_bounds (by omega) le_rfl
    refine (h.cut_of_subset hcontra (List.subset_cons_self A Γ)
      (List.cons_subset_cons A (List.nil_subset Γ)) (List.Subset.refl Δ)
      (List.nil_subset Δ)).mono_bounds ?_ ?_
    · rw [Sequent.depth_cons_ante A Γ Δ]
      omega
    · rw [size_neg]
      omega⟩

/-- The generator of `negRInv.pack`. -/
def negRInv.gen (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) : Derivation V :=
  (negRInv.pack A Γ Δ π).1

theorem Realizes.negR_inv (h : Realizes π hyps d s (Γ ⟹ neg A :: Δ)) :
    Realizes (negRInv.gen A Γ Δ π) hyps d (s + 3 * Sequent.size (A :: Γ ⟹ Δ) + 6 * A.size + 5)
      (A :: Γ ⟹ Δ) :=
  (negRInv.pack A Γ Δ π).2 h

example : type_of% @Derives.negR_inv.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizes
  h.negR_inv.derives

/-! ### Modus ponens and transitivity -/

/-- Modus ponens (`PTK.Derives.mp`). -/
def mp.pack (A B : Formula V) (Γ : List (Formula V)) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (Γ ⟹ [A]) → Realizes π₂ hyps d s₂ (A :: Γ ⟹ [B]) →
      Realizes ρ hyps d (s₁ + s₂ + 2 * Sequent.size (Γ ⟹ [B]) + A.size) (Γ ⟹ [B])} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    have hd₂ := h₂.depth_le
    rw [Sequent.depth_cons_ante A Γ [B]] at hd₂
    have w : Realizes ?_ hyps d (s₁ + Sequent.size (Γ ⟹ A :: [B])) (Γ ⟹ A :: [B]) := by
      refine h₁.weaken_of_depth_le (Δ' := A :: [B]) (List.Subset.refl Γ) (by simp) ?_
      rw [Sequent.depth_cons_succ A Γ [B]]
      omega
    refine (w.cut h₂).mono_bounds le_rfl ?_
    rw [Sequent.size_cons_succ A Γ [B]]
    omega⟩

/-- The generator of `mp.pack`. -/
def mp.gen (A B : Formula V) (Γ : List (Formula V)) (π₁ π₂ : Derivation V) : Derivation V :=
  (mp.pack A B Γ π₁ π₂).1

theorem Realizes.mp (h₁ : Realizes π₁ hyps d s₁ (Γ ⟹ [A]))
    (h₂ : Realizes π₂ hyps d s₂ (A :: Γ ⟹ [B])) :
    Realizes (mp.gen A B Γ π₁ π₂) hyps d (s₁ + s₂ + 2 * Sequent.size (Γ ⟹ [B]) + A.size)
      (Γ ⟹ [B]) :=
  (mp.pack A B Γ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.mp.{u} := fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.mp h₂).derives

/-- Modus ponens with two contexts (`PTK.Derives.mp_append`). -/
def mpAppend.pack (A B : Formula V) (Γ₁ Γ₂ : List (Formula V)) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (Γ₁ ⟹ [A]) → Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ [B]) →
      Realizes ρ hyps d (s₁ + s₂ + 3 * Sequent.size (Γ₁ ++ Γ₂ ⟹ [B]) + 2 * A.size)
        (Γ₁ ++ Γ₂ ⟹ [B])} :=
  ⟨_, fun h₁ h₂ => h₁.cut_append (Δ₁ := []) h₂⟩

/-- The generator of `mpAppend.pack`. -/
def mpAppend.gen (A B : Formula V) (Γ₁ Γ₂ : List (Formula V)) (π₁ π₂ : Derivation V) :
    Derivation V :=
  (mpAppend.pack A B Γ₁ Γ₂ π₁ π₂).1

theorem Realizes.mp_append (h₁ : Realizes π₁ hyps d s₁ (Γ₁ ⟹ [A]))
    (h₂ : Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ [B])) :
    Realizes (mpAppend.gen A B Γ₁ Γ₂ π₁ π₂) hyps d
      (s₁ + s₂ + 3 * Sequent.size (Γ₁ ++ Γ₂ ⟹ [B]) + 2 * A.size) (Γ₁ ++ Γ₂ ⟹ [B]) :=
  (mpAppend.pack A B Γ₁ Γ₂ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.mp_append.{u} := fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.mp_append h₂).derives

/-- Transitivity (`PTK.Derives.trans`). -/
def trans.pack (A B C : Formula V) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ ([A] ⟹ [B]) → Realizes π₂ hyps d s₂ ([B] ⟹ [C]) →
      Realizes ρ hyps d (s₁ + s₂ + 3 * Sequent.size ([A] ⟹ [C]) + 2 * B.size) ([A] ⟹ [C])} :=
  ⟨_, fun h₁ h₂ =>
    h₁.cut_append (Γ₁ := [A]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [C]) h₂⟩

/-- The generator of `trans.pack`. -/
def trans.gen (A B C : Formula V) (π₁ π₂ : Derivation V) : Derivation V :=
  (trans.pack A B C π₁ π₂).1

theorem Realizes.trans (h₁ : Realizes π₁ hyps d s₁ ([A] ⟹ [B]))
    (h₂ : Realizes π₂ hyps d s₂ ([B] ⟹ [C])) :
    Realizes (trans.gen A B C π₁ π₂) hyps d
      (s₁ + s₂ + 3 * Sequent.size ([A] ⟹ [C]) + 2 * B.size) ([A] ⟹ [C]) :=
  (trans.pack A B C π₁ π₂).2 h₁ h₂

example : type_of% @Derives.trans.{u} := fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.trans h₂).derives

/-! ### What the packs give -/

/-- The generator that Lean found for `negL_inv` is an explicit program over the generators of
the lemmas that the proof calls. -/
example (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    negLInv.gen A Γ Δ π =
      cutOfSubset.gen (neg A) [] (neg A :: Γ) [A] Δ Γ (A :: Δ) (negAxRight.gen A) π := rfl

/-- Unfolded to the lines: the excluded middle (two lines), its weakening, the given
derivation, its weakening, the cut. -/
example (A : Formula V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    negLInv.gen A Γ Δ π =
      [[A] ⟹ [A], [] ⟹ [neg A, A], Γ ⟹ neg A :: A :: Δ] ++ π ++
        [neg A :: Γ ⟹ A :: Δ, Γ ⟹ A :: Δ] := by
  simp [negLInv.gen, negLInv.pack, cutOfSubset.gen, cutOfSubset.pack, cut.gen, cut.pack,
    weaken.gen, weaken.pack, negAxRight.gen, negAxRight.pack, negR.gen, negR.pack, ax.gen,
    ax.pack, genRule₀, genRule₁, genRule₂, Rule.conclusion]

/-- The generator is a computable function: the kernel runs it. -/
example :
    (negLInv.gen (Formula.var (0 : Fin 2)) [] [] [[neg (Formula.var 0)] ⟹ []]).length = 6 := by
  decide

/-! ### Equation lemmas

Several later modules unfold the generators below with `simp`, which realizes their equation
lemmas on the spot; two modules that do not import each other would then both export the same
constant. The equation lemmas are therefore realized once, here (stage U1b, part M). -/

theorem ax_gen_eq_1_realized : True := by
  have _h := @ax.gen.eq_1.{0}
  trivial

theorem ax_pack_eq_1_realized : True := by
  have _h := @ax.pack.eq_1.{0}
  trivial

theorem cut_gen_eq_1_realized : True := by
  have _h := @cut.gen.eq_1.{0}
  trivial

theorem cut_pack_eq_1_realized : True := by
  have _h := @cut.pack.eq_1.{0}
  trivial

theorem cutOfSubset_gen_eq_1_realized : True := by
  have _h := @cutOfSubset.gen.eq_1.{0}
  trivial

theorem cutOfSubset_pack_eq_1_realized : True := by
  have _h := @cutOfSubset.pack.eq_1.{0}
  trivial

theorem negAxRight_gen_eq_1_realized : True := by
  have _h := @negAxRight.gen.eq_1.{0}
  trivial

theorem negAxRight_pack_eq_1_realized : True := by
  have _h := @negAxRight.pack.eq_1.{0}
  trivial

theorem negR_gen_eq_1_realized : True := by
  have _h := @negR.gen.eq_1.{0}
  trivial

theorem negR_pack_eq_1_realized : True := by
  have _h := @negR.pack.eq_1.{0}
  trivial

theorem weaken_gen_eq_1_realized : True := by
  have _h := @weaken.gen.eq_1.{0}
  trivial

theorem weaken_pack_eq_1_realized : True := by
  have _h := @weaken.pack.eq_1.{0}
  trivial

end PTK

end TC0SubExp
