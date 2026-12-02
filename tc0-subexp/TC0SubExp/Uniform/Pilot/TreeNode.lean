import TC0SubExp.Proof.Branch
import TC0SubExp.Uniform.Pilot.CommonCutList
import TC0SubExp.Uniform.Pilot.Threshold

/-!
# One node of the tree refutation as a generator (pilot U0, part P4)

The internal-node case of
`Sparsification.derives_node_of_leaves` (`Main/TreeRefutation.lean`, the induction behind
`Sparsification.exists_refutation_of_leaves`) is one application of the local branching lemma
`PTK.Derives.branch_node` (`Proof/Branch.lean`) to the derivations of the two children. This
file ports that lemma and the chain of theorems below it to realizers.

| library theorem | here | kind |
| --- | --- | --- |
| `PTK.Derives.of_rule` | `Realizes.of_rule`, `genRuleList` | primitive (list of premises) |
| `PTK.Derives.or_intro` | `orIntro.pack` | plain composition |
| `PTK.Derives.or_of_subset_append` | `orSubStep.pack`, `orOfSubsetAppend.pack` | family, split |
| `PTK.Derives.cut_list` | `cutList.pack` | induction that changes the derivation |
| `PTK.Derives.cut_list_uniform` | `cutListUniform.pack` | plain composition |
| `PTK.Derives.branch` (no units) | `branchPetal.pack`, `branchNoUnits.pack` | family, witnesses |
| `PTK.Derives.branch_clauses`, `branch_node` | `branchNode.pack` | plain composition |

`branchNode.gen H PCs Γ Γ₁ Γ₂ π₁ π₂` is the generator of one node: it is given the lines `π₁`,
`π₂` of the refutations of the two children and calls each of them once. By induction over the
tree the generator of the root calls the generator of every leaf once.

## Changes of the statements (all recorded in the notes of part P4)

* **Witnesses become data.** The library assumes `∀ P ∈ Ps, ∃ C, ⋁C ∈ Γ ∧ C ⊆ H ++ P`. The
  clause `C` is used to build the derivation, so the pack takes the list `PCs` of the pairs
  `(P, C)`; the library form is recovered with `choose`.
* **A case split on a proof becomes a test on the data.** `or_of_subset_append` splits
  `c ∈ H ++ P`; the pack tests `c ∈ H` (`orSubStep.pack`, with `[DecidableEq V]`).
* **The member of a family is its own pack** (`orSubStep`, `branchPetal`): the family is then
  realized by a named generator applied to the index.
* **Units.** `PTK.Derives.branch` has a list `U` of units (complements of members of the
  heart), which is empty at a node of the tree. Only the case `U = []` is ported
  (`branchNoUnits.pack`); `PTK.Derives.unit_or` is not ported.
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ : ℕ}
  {Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : List (Formula V)} {π π₁ π₂ : Derivation V}

/-! ### Tools: a rule with a list of premises; choosing the realizers of a family -/

/-- Generator of a rule whose premises are given by a list of indices: the derivations of the
premises, then one line. -/
@[blueprint "uni:gen-rule-list"
  (statement := /-- The generator of an instance $r$ of a rule whose premises are indexed by a
    list $l$, applied to a map $\sigma$ from indices to lists of lines: the concatenation of
    the $\sigma(i)$, $i\in l$, followed by the conclusion of $r$. -/)]
def genRuleList {ι : Type*} (r : Rule V) (l : List ι) (σ : ι → Derivation V) : Derivation V :=
  l.flatMap σ ++ [r.conclusion]

/-- A rule applied to a family of realized premises (`PTK.Derives.of_rule`). -/
@[blueprint "uni:realizes-of-rule"
  (statement := /-- Let $r$ be an instance of a rule with premises $(f(i))_{i\in l}$ and let
    $\sigma(i)$ realize $\mathsf{PTK}[d,t_i]\vdash_{\mathcal H}f(i)$ for every $i\in l$. Then
    the concatenation of the $\sigma(i)$ followed by the conclusion $S$ of $r$ realizes
    $\mathsf{PTK}[\max(d,\mathrm{dp}(S)),\ \sum_{i\in l}t_i+|S|]\vdash_{\mathcal H}S$. -/)]
theorem Realizes.of_rule {ι : Type*} (r : Rule V) (l : List ι) {f : ι → Sequent V}
    {σ : ι → Derivation V} {t : ι → ℕ} (hr : r.premises = l.map f)
    (h : ∀ i ∈ l, Realizes (σ i) hyps d (t i) (f i)) :
    Realizes (genRuleList r l σ) hyps (max d r.conclusion.depth)
      ((l.map t).sum + r.conclusion.size) r.conclusion := by
  obtain ⟨hπ, hmem, hd, hs⟩ := realizesAll_flatMap l h
  refine ⟨hπ.concat_rule r (by rw [hr]; exact hmem), by simp [genRuleList], ?_, ?_⟩
  · rw [genRuleList, Derivation.depth_concat]
    exact max_le_max hd le_rfl
  · rw [genRuleList, Derivation.size_concat]
    exact Nat.add_le_add_right hs _

/-- The realizers of a family of derivable sequents, chosen (in a proposition). -/
theorem exists_realizers {ι : Type*} {l : List ι} {dd t : ι → ℕ} {f : ι → Sequent V}
    (h : ∀ i ∈ l, Derives hyps (dd i) (t i) (f i)) :
    ∃ σ : ι → Derivation V, ∀ i ∈ l, Realizes (σ i) hyps (dd i) (t i) (f i) := by
  classical
  have hex : ∀ i, ∃ ρ, i ∈ l → Realizes ρ hyps (dd i) (t i) (f i) := fun i => by
    by_cases hi : i ∈ l
    · exact (h i hi).imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hi⟩
  choose σ hσ using hex
  exact ⟨σ, hσ⟩

example : type_of% @Derives.of_rule.{u} := fun {V hyps} r {d s} h => by
  obtain ⟨σ, hσ⟩ := exists_realizers (f := id) h
  exact (Realizes.of_rule r r.premises (List.map_id _).symm hσ).derives

/-! ### Disjunction introduction and the local deduction of a petal -/

/-- Pack of `PTK.Derives.or_intro`. -/
def orIntro.pack (A : Formula V) (As : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, A ∈ As →
      Realizes ρ hyps (depthList As + 1) (6 * sizeList As + 6) ([A] ⟹ [thr 1 As])} :=
  ⟨_, fun {hyps} hA => by
    have h1 := size_le_sizeList hA
    have h2 := depth_le_depthList hA
    have a0 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 2) ([A] ⟹ [A]) :=
      Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    have a1 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 2 + (2 * sizeList As + 2))
        ([A] ⟹ As ++ []) :=
      a0.weaken_le (List.Subset.refl _) (by simp [hA]) (by seq_arith) (by seq_arith)
    have c : Realizes _ hyps (depthList As + 1)
        (2 * sizeList As + 2 + (2 * sizeList As + 2) + (2 * sizeList As + 2))
        ([A] ⟹ [thr 1 As]) :=
      Realizes.rule₁_le (.orR As [A] []) rfl rfl a1 (by seq_arith) (by seq_arith)
    exact c.mono_bounds le_rfl (by omega)⟩

/-- The generator of `orIntro.pack`. -/
def orIntro.gen (A : Formula V) (As : List (Formula V)) : Derivation V := (orIntro.pack A As).1

theorem Realizes.or_intro {A : Formula V} {As : List (Formula V)} (hA : A ∈ As) :
    Realizes (orIntro.gen A As) hyps (depthList As + 1) (6 * sizeList As + 6)
      ([A] ⟹ [thr 1 As]) :=
  (orIntro.pack A As).2 hA

example : type_of% @Derives.or_intro.{u} := fun hA => (Realizes.or_intro hA).derives

/-- One premise of the disjunction left in `PTK.Derives.or_of_subset_append`: the member `c`
of `H ++ P` implies `⋁P, ⋁H`. The case split of the library proof on `c ∈ H ++ P` is the test
`c ∈ H` on the data. -/
def orSubStep.pack [DecidableEq V] (c : Formula V) (H P : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, c ∈ H ++ P →
      Realizes ρ hyps (max (depthList H) (depthList P) + 1) (8 * (sizeList H + sizeList P) + 9)
        (c :: [] ⟹ [Formula.or P, Formula.or H])} :=
  if hH : c ∈ H then
    ⟨_, fun {hyps} _ => by
      have hcs := size_le_sizeList hH
      have hcd := depth_le_depthList hH
      have h0 : Realizes _ hyps (max (depthList H) (depthList P) + 1) (6 * sizeList H + 6)
          ([c] ⟹ [Formula.or H]) := (Realizes.or_intro hH).mono_bounds (by omega) le_rfl
      have h1 := h0.weaken_le (Γ' := [c]) (Δ' := [Formula.or P, Formula.or H])
        (L := 2 * (sizeList H + sizeList P) + 3) (List.Subset.refl _) (by simp)
        (by seq_arith) (by seq_arith)
      exact h1.mono_bounds le_rfl (by omega)⟩
  else
    ⟨_, fun {hyps} hc => by
      have hP := (List.mem_append.1 hc).resolve_left hH
      have hcs := size_le_sizeList hP
      have hcd := depth_le_depthList hP
      have h0 : Realizes _ hyps (max (depthList H) (depthList P) + 1) (6 * sizeList P + 6)
          ([c] ⟹ [Formula.or P]) := (Realizes.or_intro hP).mono_bounds (by omega) le_rfl
      have h1 := h0.weaken_le (Γ' := [c]) (Δ' := [Formula.or P, Formula.or H])
        (L := 2 * (sizeList H + sizeList P) + 3) (List.Subset.refl _) (by simp)
        (by seq_arith) (by seq_arith)
      exact h1.mono_bounds le_rfl (by omega)⟩

/-- The generator of `orSubStep.pack`. -/
def orSubStep.gen [DecidableEq V] (c : Formula V) (H P : List (Formula V)) : Derivation V :=
  (orSubStep.pack c H P).1

theorem Realizes.orSub_step [DecidableEq V] {c : Formula V} {H P : List (Formula V)}
    (hc : c ∈ H ++ P) :
    Realizes (orSubStep.gen c H P) hyps (max (depthList H) (depthList P) + 1)
      (8 * (sizeList H + sizeList P) + 9) (c :: [] ⟹ [Formula.or P, Formula.or H]) :=
  (orSubStep.pack c H P).2 hc

/-- Pack of `PTK.Derives.or_of_subset_append`. -/
def orOfSubsetAppend.pack [DecidableEq V] (C H P : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, C ⊆ H ++ P →
      Realizes ρ hyps (max (depthList H) (depthList P) + 1)
        (C.length * (8 * (sizeList H + sizeList P) + 9) +
          (sizeList C + (sizeList H + sizeList P) + 4))
        ([Formula.or C] ⟹ [Formula.or P, Formula.or H])} :=
  ⟨_, fun {hyps} hC => by
    /-- Disjunction left on $\bigvee C$; the premise of the member $c$ is realized by the
    generator of the step. -/
    have key := Realizes.of_rule (hyps := hyps) (.orL C [] [Formula.or P, Formula.or H]) C
      (f := fun c => c :: [] ⟹ [Formula.or P, Formula.or H])
      (t := fun _ => 8 * (sizeList H + sizeList P) + 9) rfl
      fun c hc => Realizes.orSub_step (hC hc)
    have hCd : depthList C ≤ max (depthList H) (depthList P) := by
      have h := depthList_le_of_subset hC
      rwa [depthList_append] at h
    have h1 := sum_map_const C (8 * (sizeList H + sizeList P) + 9)
    have h2 : (Rule.orL C [] [Formula.or P, Formula.or H]).conclusion =
        ([Formula.or C] ⟹ [Formula.or P, Formula.or H]) := rfl
    rw [h1, h2] at key
    exact key.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `orOfSubsetAppend.pack`. -/
def orOfSubsetAppend.gen [DecidableEq V] (C H P : List (Formula V)) : Derivation V :=
  (orOfSubsetAppend.pack C H P).1

theorem Realizes.or_of_subset_append [DecidableEq V] {C H P : List (Formula V)}
    (hC : C ⊆ H ++ P) :
    Realizes (orOfSubsetAppend.gen C H P) hyps (max (depthList H) (depthList P) + 1)
      (C.length * (8 * (sizeList H + sizeList P) + 9) +
        (sizeList C + (sizeList H + sizeList P) + 4))
      ([Formula.or C] ⟹ [Formula.or P, Formula.or H]) :=
  (orOfSubsetAppend.pack C H P).2 hC

example : type_of% @Derives.or_of_subset_append.{u} := fun hC => by
  classical
  exact (Realizes.or_of_subset_append hC).derives

example : type_of% @Derives.cut_list.{u} := fun {V hyps d s Γ Δ} As {t} hAs h => by
  obtain ⟨σ, hσ⟩ := exists_realizers (f := fun A => Γ ⟹ A :: Δ) hAs
  obtain ⟨π, hπ⟩ := h.exists_realizes
  rw [← List.map_id As] at hπ
  simpa using (Realizes.cut_list As hσ hπ).derives

/-! ### Local branching without units -/

/-- The local deduction of one petal in `PTK.Derives.branch` (Step 2 of its proof): from the
clause `⋁C` of the context with `C ⊆ H ++ P`, the sequent `Γ ⟹ ⋁P, ⋁H, Δ`. -/
def branchPetal.pack [DecidableEq V] (C H P Γ Δ : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d N : ℕ},
      Formula.or C ∈ Γ → C ⊆ H ++ P →
      Sequent.depth (Formula.or P :: Γ ⟹ Formula.or H :: Δ) ≤ d →
      Sequent.size (Formula.or P :: Γ ⟹ Formula.or H :: Δ) ≤ N →
      Realizes ρ hyps d (8 * N ^ 2 + N) (Γ ⟹ Formula.or P :: Formula.or H :: Δ)} :=
  ⟨_, fun {hyps d N} hCΓ hCsub hd hN => by
    have hCs := size_le_sizeList hCΓ
    have hCl := length_le_sizeList C
    have b := (Realizes.or_of_subset_append (hyps := hyps) hCsub).mono_bounds (d' := d)
      (s' := 8 * N ^ 2) (by seq_arith) (orSub_size_le hCl (by seq_arith))
    exact b.weaken_le (List.cons_subset.2 ⟨hCΓ, List.nil_subset _⟩)
      (by simp) (by seq_arith) (by seq_arith)⟩

/-- The generator of `branchPetal.pack`. -/
def branchPetal.gen [DecidableEq V] (C H P Γ Δ : List (Formula V)) : Derivation V :=
  (branchPetal.pack C H P Γ Δ).1

theorem Realizes.branch_petal [DecidableEq V] {C H P : List (Formula V)} {N : ℕ}
    (hCΓ : Formula.or C ∈ Γ) (hCsub : C ⊆ H ++ P)
    (hd : Sequent.depth (Formula.or P :: Γ ⟹ Formula.or H :: Δ) ≤ d)
    (hN : Sequent.size (Formula.or P :: Γ ⟹ Formula.or H :: Δ) ≤ N) :
    Realizes (branchPetal.gen C H P Γ Δ) hyps d (8 * N ^ 2 + N)
      (Γ ⟹ Formula.or P :: Formula.or H :: Δ) :=
  (branchPetal.pack C H P Γ Δ).2 hCΓ hCsub hd hN

/-- Pack of `PTK.Derives.branch` in the case without units (`U = []`). The petals are given
with their clauses: `PCs` is the list of the pairs `(P, C)`. -/
def branchNoUnits.pack [DecidableEq V] (H Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : List (Formula V))
    (PCs : List (List (Formula V) × List (Formula V))) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ N : ℕ},
      (∀ PC ∈ PCs, Formula.or PC.2 ∈ Γ ∧ PC.2 ⊆ H ++ PC.1) →
      Realizes π₁ hyps d s₁ (Γ₁ ⟹ Δ₁) → Γ₁ ⊆ Formula.or H :: Γ → Δ₁ ⊆ Δ →
      Realizes π₂ hyps d s₂ (Γ₂ ⟹ Δ₂) →
      Γ₂ ⊆ (PCs.map fun PC => Formula.or PC.1) ++ Γ → Δ₂ ⊆ Formula.or H :: Δ →
      Sequent.depth ((PCs.map fun PC => Formula.or PC.1) ++ Γ ⟹ Formula.or H :: Δ) ≤ d →
      Sequent.size ((PCs.map fun PC => Formula.or PC.1) ++ Γ ⟹ Formula.or H :: Δ) ≤ N →
      Realizes ρ hyps d (s₁ + s₂ + (PCs.length + 1) * (8 * N ^ 2 + 24 * N)) (Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s₁ s₂ N} hC h₁ hΓ₁ hΔ₁ h₂ hΓ₂ hΔ₂ hd hN => by
    /-- Step 1: weaken the two children to $\bigvee H,\Gamma\Rightarrow\Delta$ and to the
    frame $\bigvee P_1,\dots,\bigvee P_t,\Gamma\Rightarrow\bigvee H,\Delta$. -/
    have w₁ : Realizes _ hyps d (s₁ + N) (Formula.or H :: Γ ⟹ Δ) :=
      h₁.weaken_le hΓ₁ hΔ₁ (by seq_arith) (by seq_arith)
    have w₂ : Realizes _ hyps d (s₂ + N)
        ((PCs.map fun PC => Formula.or PC.1) ++ Γ ⟹ Formula.or H :: Δ) :=
      h₂.weaken_le hΓ₂ hΔ₂ hd hN
    /-- Step 2: every petal follows from its clause when the heart fails. -/
    have hP : ∀ PC ∈ PCs, Realizes (branchPetal.gen PC.2 H PC.1 Γ Δ) hyps d (8 * N ^ 2 + N)
        (Γ ⟹ Formula.or PC.1 :: Formula.or H :: Δ) := by
      intro PC hPC
      obtain ⟨hCΓ, hCsub⟩ := hC PC hPC
      have hA : Formula.or PC.1 ∈ PCs.map fun PC => Formula.or PC.1 :=
        List.mem_map.2 ⟨PC, hPC, rfl⟩
      have hPs := size_le_sizeList hA
      have hPd := depth_le_depthList hA
      exact Realizes.branch_petal hCΓ hCsub (by seq_arith) (by seq_arith)
    /-- Step 3: cut the petals out of the second child. -/
    have c₁ := Realizes.cut_list_uniform PCs (g := fun PC => Formula.or PC.1) hP w₂
    /-- Step 5: cut on the heart $\bigvee H$ against the first child. -/
    have c₃ := c₁.cut w₁
    refine c₃.mono_bounds le_rfl ?_
    have key := branch_size_le s₁ s₂ PCs.length 0 (h := 0) (F' := 0) hN (Nat.zero_le N)
      (by seq_arith) (show Sequent.size (Γ ⟹ Δ) ≤ N by seq_arith)
    simpa using key⟩

/-- The generator of `branchNoUnits.pack`. -/
def branchNoUnits.gen [DecidableEq V] (H Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : List (Formula V))
    (PCs : List (List (Formula V) × List (Formula V))) (π₁ π₂ : Derivation V) : Derivation V :=
  (branchNoUnits.pack H Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ PCs π₁ π₂).1

theorem Realizes.branch_noUnits [DecidableEq V] {H : List (Formula V)}
    {PCs : List (List (Formula V) × List (Formula V))} {N : ℕ}
    (hC : ∀ PC ∈ PCs, Formula.or PC.2 ∈ Γ ∧ PC.2 ⊆ H ++ PC.1)
    (h₁ : Realizes π₁ hyps d s₁ (Γ₁ ⟹ Δ₁)) (hΓ₁ : Γ₁ ⊆ Formula.or H :: Γ) (hΔ₁ : Δ₁ ⊆ Δ)
    (h₂ : Realizes π₂ hyps d s₂ (Γ₂ ⟹ Δ₂))
    (hΓ₂ : Γ₂ ⊆ (PCs.map fun PC => Formula.or PC.1) ++ Γ) (hΔ₂ : Δ₂ ⊆ Formula.or H :: Δ)
    (hd : Sequent.depth ((PCs.map fun PC => Formula.or PC.1) ++ Γ ⟹ Formula.or H :: Δ) ≤ d)
    (hN : Sequent.size ((PCs.map fun PC => Formula.or PC.1) ++ Γ ⟹ Formula.or H :: Δ) ≤ N) :
    Realizes (branchNoUnits.gen H Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ PCs π₁ π₂) hyps d
      (s₁ + s₂ + (PCs.length + 1) * (8 * N ^ 2 + 24 * N)) (Γ ⟹ Δ) :=
  (branchNoUnits.pack H Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ PCs π₁ π₂).2 hC h₁ hΓ₁ hΔ₁ h₂ hΓ₂ hΔ₂ hd hN

/-! ### One node of the branching tree -/

/-- Pack of `PTK.Derives.branch_node` (through `PTK.Derives.branch_clauses` with `U = []`):
the refutation of a node from the refutations `π₁`, `π₂` of its two children. `H` is the heart,
`PCs` the list of the pairs (petal, clause of the node that gives the petal). -/
def branchNode.pack [DecidableEq V] (H : List (V × Bool))
    (PCs : List (List (V × Bool) × List (V × Bool))) (Γ Γ₁ Γ₂ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ k : ℕ},
      (∀ PC ∈ PCs, Formula.clause PC.2 ∈ Γ ∧ PC.2 ⊆ H ++ PC.1) →
      Realizes π₁ hyps d s₁ (Γ₁ ⟹ []) → Γ₁ ⊆ Formula.clause H :: Γ →
      Realizes π₂ hyps d s₂ (Γ₂ ⟹ []) →
      Γ₂ ⊆ (PCs.map fun PC => Formula.clause PC.1) ++ Γ →
      H.length ≤ k → (∀ PC ∈ PCs, PC.1.length ≤ k) → 2 ≤ d → depthList Γ ≤ d →
      Realizes ρ hyps d (s₁ + s₂ + 8 * (sizeList Γ + (2 * k + 1) * (PCs.length + 1) + 2) ^ 3)
        (Γ ⟹ [])} :=
  ⟨_, fun {hyps d s₁ s₂ k} hC h₁ hΓ₁ h₂ hΓ₂ hk hPk hd2 hΓd => by
    have e : (PCs.map fun PC => (ofClause PC.1, ofClause PC.2)).map (fun PC => Formula.or PC.1) =
        PCs.map fun PC => Formula.clause PC.1 := by
      rw [List.map_map]
      rfl
    have e' : (PCs.map Prod.fst).map Formula.clause = PCs.map fun PC => Formula.clause PC.1 := by
      rw [List.map_map]
      rfl
    /-- The hypotheses of the general statement, for the lists of literal formulas. -/
    have hC' : ∀ PC ∈ PCs.map fun PC => (ofClause PC.1, ofClause PC.2),
        Formula.or PC.2 ∈ Γ ∧ PC.2 ⊆ ofClause H ++ PC.1 := by
      intro PC' hPC'
      obtain ⟨PC, hPC, rfl⟩ := List.mem_map.1 hPC'
      obtain ⟨hCΓ, hCsub⟩ := hC PC hPC
      exact ⟨hCΓ, by rw [← ofClause_append]; exact ofClause_subset hCsub⟩
    obtain ⟨hfd, hfs⟩ := clauseFrame_bounds (Γ := Γ) (Δ := []) H [] (PCs.map Prod.fst) hk
      (fun P hP => by
        obtain ⟨PC, hPC, rfl⟩ := List.mem_map.1 hP
        exact hPk PC hPC) hd2 (by seq_arith)
    rw [e'] at hfd hfs
    rw [List.length_map] at hfs
    have key := Realizes.branch_noUnits (hyps := hyps) (H := ofClause H) (Γ := Γ) (Δ := [])
      (PCs := PCs.map fun PC => (ofClause PC.1, ofClause PC.2))
      (N := Sequent.size (Γ ⟹ []) + (2 * k + 1) * (PCs.length + 1)) hC' h₁ hΓ₁
      (List.Subset.refl _) h₂ (by rw [e]; exact hΓ₂) (List.nil_subset _)
      (by rw [e]; exact hfd) (by rw [e]; exact hfs)
    refine key.mono_bounds le_rfl (Nat.add_le_add_left ?_ _)
    rw [List.length_map]
    have hN1 : Sequent.size (Γ ⟹ []) + (2 * k + 1) * (PCs.length + 1) + 1 =
        sizeList Γ + (2 * k + 1) * (PCs.length + 1) + 2 := by
      simp only [Sequent.size_mk, sizeList_nil]
      omega
    rw [← hN1]
    have h0 : PCs.length + 0 + 1 ≤ Sequent.size (Γ ⟹ []) + (2 * k + 1) * (PCs.length + 1) :=
      clauseFrame_count_le PCs.length 0 k _
    exact branchClause_size_le PCs.length 0 h0⟩

/-- The generator of `branchNode.pack`: the node step of the tree refutation. -/
def branchNode.gen [DecidableEq V] (H : List (V × Bool))
    (PCs : List (List (V × Bool) × List (V × Bool))) (Γ Γ₁ Γ₂ : List (Formula V))
    (π₁ π₂ : Derivation V) : Derivation V :=
  (branchNode.pack H PCs Γ Γ₁ Γ₂ π₁ π₂).1

@[blueprint "uni:realizes-branch-node"
  (statement := /-- \emph{One node of the branching tree, as a generator.} Let $\Gamma$ be a
    list of formulas of depth $\le d$, $d\ge2$, let $H$ be a clause of width at most $k$ and
    let $(P_1,C_1),\dots,(P_t,C_t)$ be pairs of clauses with $P_i$ of width at most $k$,
    $\bigvee C_i\in\Gamma$ and $C_i\subseteq H\cup P_i$. If $\pi_1$ realizes
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow$ and $\pi_2$ realizes
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\Gamma_2\Rightarrow$ with
    $\Gamma_1\subseteq\{\bigvee H\}\cup\Gamma$ and
    $\Gamma_2\subseteq\{\bigvee P_1,\dots,\bigvee P_t\}\cup\Gamma$, then the generator of the
    node, a function of $H$, the pairs, $\Gamma,\Gamma_1,\Gamma_2$ and $\pi_1,\pi_2$ in which
    $\pi_1$ and $\pi_2$ occur once each, realizes
    $\mathsf{PTK}[d,\ s_1+s_2+8(|\Gamma|+(2k+1)(t+1)+2)^3]
    \vdash_{\mathcal H}\Gamma\Rightarrow$. -/)]
theorem Realizes.branch_node [DecidableEq V] {H : List (V × Bool)}
    {PCs : List (List (V × Bool) × List (V × Bool))} {k : ℕ}
    (hC : ∀ PC ∈ PCs, Formula.clause PC.2 ∈ Γ ∧ PC.2 ⊆ H ++ PC.1)
    (h₁ : Realizes π₁ hyps d s₁ (Γ₁ ⟹ [])) (hΓ₁ : Γ₁ ⊆ Formula.clause H :: Γ)
    (h₂ : Realizes π₂ hyps d s₂ (Γ₂ ⟹ []))
    (hΓ₂ : Γ₂ ⊆ (PCs.map fun PC => Formula.clause PC.1) ++ Γ)
    (hk : H.length ≤ k) (hPk : ∀ PC ∈ PCs, PC.1.length ≤ k) (hd2 : 2 ≤ d)
    (hΓd : depthList Γ ≤ d) :
    Realizes (branchNode.gen H PCs Γ Γ₁ Γ₂ π₁ π₂) hyps d
      (s₁ + s₂ + 8 * (sizeList Γ + (2 * k + 1) * (PCs.length + 1) + 2) ^ 3) (Γ ⟹ []) :=
  (branchNode.pack H PCs Γ Γ₁ Γ₂ π₁ π₂).2 hC h₁ hΓ₁ h₂ hΓ₂ hk hPk hd2 hΓd

/-- `PTK.Derives.branch_node` from `Realizes.branch_node`: the clauses of the petals are
chosen (in a proposition). -/
example : type_of% @Derives.branch_node.{u} :=
    fun {V hyps d s₁ s₂ Γ H Ps Γ₁ Γ₂ k} hC h₁ hΓ₁ h₂ hΓ₂ hk hPk hd2 hΓd => by
  classical
  obtain ⟨π₁, hπ₁⟩ := h₁.exists_realizes
  obtain ⟨π₂, hπ₂⟩ := h₂.exists_realizes
  have hex : ∀ P, ∃ C : List (V × Bool), P ∈ Ps → Formula.clause C ∈ Γ ∧ C ⊆ H ++ P := by
    intro P
    by_cases hP : P ∈ Ps
    · exact (hC P hP).imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hP⟩
  choose Cof hCof using hex
  have e : (Ps.map fun P => (P, Cof P)).map (fun PC => Formula.clause PC.1) =
      Ps.map Formula.clause := by
    rw [List.map_map]
    rfl
  have h := Realizes.branch_node (PCs := Ps.map fun P => (P, Cof P)) (k := k)
    (fun PC hPC => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hPC
      exact hCof P hP)
    hπ₁ hΓ₁ hπ₂ (by rw [e]; exact hΓ₂) hk
    (fun PC hPC => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hPC
      exact hPk P hP)
    hd2 hΓd
  rw [List.length_map] at h
  exact h.derives

/-- The generator of a node, as a term over the named generators that the proofs call: the
two children are weakened, the petals are cut out of the second child by the recursion of
`cut_list`, and the heart is cut against the first child. -/
theorem branchNode.gen_eq [DecidableEq V] (H : List (V × Bool))
    (PCs : List (List (V × Bool) × List (V × Bool))) (Γ Γ₁ Γ₂ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    branchNode.gen H PCs Γ Γ₁ Γ₂ π₁ π₂ =
      branchNoUnits.gen (ofClause H) Γ [] Γ₁ [] Γ₂ []
        (PCs.map fun PC => (ofClause PC.1, ofClause PC.2)) π₁ π₂ := rfl

end PTK

end TC0SubExp
