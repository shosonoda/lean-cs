import TC0SubExp.Sparsification.Defs

/-!
# Quantitative sparsification: one branching step

Facts about a single step of the weak-sunflower branching of Lemma `lem:quantipz`:

* the parameters $\beta_i$, $\theta_i$ (closed form, monotonicity);
* reduction to an antichain and satisfaction (`sat_minimal`, `sat_branch_iff`: the parent is
  equivalent to the disjunction of its two children);
* the added sets are new minimal elements (`added_not_subset`, `added_subset_branch`), so the
  termination measure decreases (`slack_branch_lt`);
* the key lemma `exists_isFlower`: a family of at least $\theta_m$ clauses of size $j$ through a
  set $K$ with $|K|\ge j-m$ yields a flower of type $(j,i)$ with $i\le m$; it gives all the
  degree bounds (`deg_lt_of_no_flower`, `deg_branch_le`);
* the effect of a step on the number of clauses of each size (`card_slice_branch_*`);
* the specification of the search `firstFlower` (`firstFlower_spec`,
  `firstFlower_eq_none_iff`).

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp.Sparsification

open Finset

/-! ## Parameters -/

-- HINT: `induction i using Nat.strong_induction_on`, then `match i` with `0`, `1`, `i + 2`;
-- `0`, `1`: `simp [beta]`. `i + 2`: `simp only [beta, ih (i + 1) (by omega)]`, then
-- `rw [← pow_mul, ← pow_succ']`, `congr 1`; exponents: `(2 ^ i - 1) * 2 + 1 = 2 ^ (i + 1) - 1`
-- by `pow_succ` and `omega` (with `Nat.one_le_two_pow`).
@[blueprint "aux:spars-beta-closed"
  (statement := /-- $\beta_i=(4\alpha)^{2^{i-1}-1}$ for all $i$ (truncated subtraction). -/)]
lemma beta_eq (α i : ℕ) : beta α i = (4 * α) ^ (2 ^ (i - 1) - 1) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => simp [beta]
    | 1 => simp [beta]
    | i + 2 =>
      simp only [beta, ih (i + 1) (by omega)]
      rw [← pow_mul, ← pow_succ']
      congr 1
      have e1 : i + 1 - 1 = i := by omega
      have e2 : i + 2 - 1 = i + 1 := by omega
      rw [e1, e2, pow_succ]
      have h : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      omega

-- HINT: `rw [beta_eq]`; `Nat.one_le_pow _ _ (by omega)` (or `Nat.pos_pow`).
@[blueprint "aux:spars-beta-pos"
  (statement := /-- If $\alpha\ge1$ then $\beta_i\ge1$. -/)]
lemma beta_pos {α : ℕ} (hα : 1 ≤ α) (i : ℕ) : 1 ≤ beta α i := by
  rw [beta_eq]
  exact Nat.one_le_pow _ _ (by omega)

-- HINT: `rw [beta_eq, beta_eq]`; `Nat.pow_le_pow_right (by omega) _` and the exponents are
-- monotone:
-- `Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right h 1)) 1`.
@[blueprint "aux:spars-beta-mono"
  (statement := /-- If $\alpha\ge1$ and $i\le m$ then $\beta_i\le\beta_m$. -/)]
lemma beta_mono {α : ℕ} (hα : 1 ≤ α) {i m : ℕ} (h : i ≤ m) : beta α i ≤ beta α m := by
  rw [beta_eq, beta_eq]
  exact Nat.pow_le_pow_right (by omega)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right h 1)) 1)

@[blueprint "aux:spars-beta-succ"
  (statement := /-- $\beta_{i+1}=4\alpha\beta_i^2$ for $i\ge1$. -/)]
lemma beta_succ (α : ℕ) {i : ℕ} (hi : 1 ≤ i) : beta α (i + 1) = 4 * α * beta α i ^ 2 := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rfl

@[blueprint "aux:spars-theta-zero"
  (statement := /-- $\theta_0=2$. -/)]
lemma theta_zero (α : ℕ) : theta α 0 = 2 := by
  simp [theta]

@[blueprint "aux:spars-theta-of-pos"
  (statement := /-- $\theta_i=\alpha\beta_i$ for $i\ge1$. -/)]
lemma theta_of_pos (α : ℕ) {i : ℕ} (hi : 1 ≤ i) : theta α i = α * beta α i := by
  unfold theta
  split
  · omega
  · rfl

@[blueprint "aux:spars-theta-mono"
  (statement := /-- If $\alpha\ge1$ and $1\le i\le m$ then $\theta_i\le\theta_m$. -/)]
lemma theta_mono {α : ℕ} (hα : 1 ≤ α) {i m : ℕ} (hi : 1 ≤ i) (h : i ≤ m) :
    theta α i ≤ theta α m := by
  rw [theta_of_pos α hi, theta_of_pos α (hi.trans h)]
  exact Nat.mul_le_mul_left α (beta_mono hα h)

-- HINT: `unfold theta`; `split`; first case `omega`; second case
-- `Nat.mul_pos hα (beta_pos hα i)` (`1 ≤ n` is `0 < n`).
@[blueprint "aux:spars-theta-pos"
  (statement := /-- If $\alpha\ge1$ then $\theta_i\ge1$. -/)]
lemma theta_pos {α : ℕ} (hα : 1 ≤ α) (i : ℕ) : 1 ≤ theta α i := by
  unfold theta
  split
  · omega
  · exact Nat.mul_pos hα (beta_pos hα i)

-- HINT: `unfold theta`; `split`; first case `omega`; second case: `2 ≤ α = α * 1 ≤ α * beta α i`
-- by `Nat.mul_le_mul_left α (beta_pos (by omega) i)` (`calc` or `nlinarith [beta_pos ..]`).
@[blueprint "aux:spars-two-le-theta"
  (statement := /-- If $\alpha\ge2$ then $\theta_i\ge2$ for all $i$. -/)]
lemma two_le_theta {α : ℕ} (hα : 2 ≤ α) (i : ℕ) : 2 ≤ theta α i := by
  unfold theta
  split
  · omega
  · have h1 : 1 ≤ beta α i := beta_pos (by omega) i
    calc 2 ≤ α * 1 := by omega
      _ ≤ α * beta α i := Nat.mul_le_mul_left α h1

/-! ## Facts that need no decidable equality -/

section Plain

variable {L : Type*}

-- HINT: `intro C hC hCP`; `C ⊆ C₀` (`hCP.trans hP.subset`), hence `C = C₀` by
-- `hG C₀ hC₀ C hC`; then `C₀ ⊆ P` contradicts `hP : P ⊂ C₀` (`hP.2`, or
-- `Finset.ssubset_iff_subset_ne`).
@[blueprint "aux:spars-not-subset-of-ssubset"
  (statement := /-- In an antichain $\mathcal G$, a proper subset of a clause of $\mathcal G$
    contains no clause of $\mathcal G$. -/)]
lemma not_subset_of_ssubset {G : Finset (Finset L)} (hG : Reduced G) {C₀ P : Finset L}
    (hC₀ : C₀ ∈ G) (hP : P ⊂ C₀) : ∀ C ∈ G, ¬ C ⊆ P := by
  intro C hC hCP
  have hsub : C ⊆ C₀ := hCP.trans hP.1
  have hEq : C = C₀ := hG C₀ hC₀ C hC hsub
  exact hP.2 (hEq ▸ hCP)

-- HINT: `rw [Finset.disjoint_left]`; if `C ∈ slice G m` (so `C ∈ G` by `Finset.mem_slice`) and
-- `C ∈ N`, then `h1 C _ C _ (Finset.Subset.refl C)` is a contradiction.
@[blueprint "aux:spars-disjoint-slice"
  (statement := /-- If no set of $\mathcal N$ contains a clause of $\mathcal G$, then
    $\mathcal N$ is disjoint from $\mathcal G^{(m)}$. -/)]
lemma disjoint_slice_of_not_subset {G N : Finset (Finset L)} (m : ℕ)
    (h1 : ∀ S ∈ N, ∀ C ∈ G, ¬ C ⊆ S) : Disjoint (slice G m) N := by
  rw [Finset.disjoint_left]
  intro C hC hCN
  rw [Finset.mem_slice] at hC
  exact h1 C hCN C hC.1 (Finset.Subset.refl C)

end Plain

/-! ## Reduction and satisfaction -/

section Basic

variable {L : Type*} [DecidableEq L]

@[blueprint "aux:spars-mem-minimal"
  (statement := /-- $C\in\min(F)$ iff $C\in F$ and every clause of $F$ contained in $C$ equals
    $C$. -/)]
lemma mem_minimal {F : Finset (Finset L)} {C : Finset L} :
    C ∈ minimal F ↔ C ∈ F ∧ ∀ D ∈ F, D ⊆ C → D = C := by
  simp [minimal]

@[blueprint "aux:spars-minimal-subset"
  (statement := /-- $\min(F)\subseteq F$. -/)]
lemma minimal_subset (F : Finset (Finset L)) : minimal F ⊆ F :=
  filter_subset _ _

@[blueprint "aux:spars-mem-fam"
  (statement := /-- $C\in\mathcal G^{(j)}_H$ iff $C\in\mathcal G$, $|C|=j$ and
    $H\subseteq C$. -/)]
lemma mem_fam {G : Finset (Finset L)} {j : ℕ} {H C : Finset L} :
    C ∈ fam G j H ↔ C ∈ G ∧ C.card = j ∧ H ⊆ C := by
  simp [fam]

@[blueprint "aux:spars-added-false"
  (statement := /-- The heart child adds the heart only. -/)]
lemma added_false (G : Finset (Finset L)) (j : ℕ) (H : Finset L) : added G j H false = {H} :=
  rfl

@[blueprint "aux:spars-added-true"
  (statement := /-- The petal child adds all the petals. -/)]
lemma added_true (G : Finset (Finset L)) (j : ℕ) (H : Finset L) :
    added G j H true = petals G j H :=
  rfl

@[blueprint "aux:spars-step-size-false"
  (statement := /-- The heart of a flower of type $(j,i)$ has size $j-i$. -/)]
lemma stepSize_false (j i : ℕ) : stepSize j i false = j - i :=
  rfl

@[blueprint "aux:spars-step-size-true"
  (statement := /-- The petals of a flower of type $(j,i)$ have size $i$. -/)]
lemma stepSize_true (j i : ℕ) : stepSize j i true = i :=
  rfl

-- HINT: `intro C hC D hD hDC`; by `mem_minimal`, `C` is minimal in `F` and `D ∈ F`:
-- `exact (mem_minimal.1 hC).2 D (mem_minimal.1 hD).1 hDC`.
@[blueprint "aux:spars-reduced-minimal"
  (statement := /-- $\min(F)$ is an antichain. -/)]
lemma reduced_minimal (F : Finset (Finset L)) : Reduced (minimal F) := by
  intro C hC D hD hDC
  exact (mem_minimal.1 hC).2 D (mem_minimal.1 hD).1 hDC

-- HINT: `Finset.exists_le_minimal F hC` gives `D ≤ C` with `Minimal (· ∈ F) D`, i.e.
-- `D ∈ F ∧ ∀ y, y ∈ F → y ≤ D → D ≤ y` (`≤` on `Finset` is `⊆`); conclude with `mem_minimal`
-- and `Finset.Subset.antisymm`.
@[blueprint "aux:spars-exists-minimal-subset"
  (statement := /-- Every clause of $F$ contains a clause of $\min(F)$. -/)]
lemma exists_minimal_subset {F : Finset (Finset L)} {C : Finset L} (hC : C ∈ F) :
    ∃ D ∈ minimal F, D ⊆ C := by
  obtain ⟨D, hDC, hD⟩ := Finset.exists_le_minimal F hC
  refine ⟨D, ?_, hDC⟩
  rw [mem_minimal]
  refine ⟨hD.1, ?_⟩
  intro E hE hED
  exact Finset.Subset.antisymm hED (hD.2 hE hED)

-- HINT: unfold `Sat`. `←`: `minimal_subset F`. `→`: for `C ∈ F` take `D ∈ minimal F` with
-- `D ⊆ C` (`exists_minimal_subset`); a true literal of `D` lies in `C`.
@[blueprint "aux:spars-sat-minimal"
  (statement := /-- $\sigma\models\min(F)$ iff $\sigma\models F$. -/)]
lemma sat_minimal (σ : L → Prop) (F : Finset (Finset L)) : Sat σ (minimal F) ↔ Sat σ F := by
  unfold Sat
  constructor
  · intro h C hC
    obtain ⟨D, hD, hDC⟩ := exists_minimal_subset hC
    obtain ⟨l, hlD, hl⟩ := h D hD
    exact ⟨l, hDC hlD, hl⟩
  · intro h C hC
    exact h C (minimal_subset F hC)

-- HINT: `simp only [Sat, Finset.mem_union, or_imp, forall_and]`.
@[blueprint "aux:spars-sat-union"
  (statement := /-- $\sigma\models\mathcal G\cup\mathcal N$ iff $\sigma\models\mathcal G$ and
    $\sigma\models\mathcal N$. -/)]
lemma sat_union (σ : L → Prop) (G N : Finset (Finset L)) :
    Sat σ (G ∪ N) ↔ Sat σ G ∧ Sat σ N := by
  simp only [Sat, Finset.mem_union, or_imp, forall_and]

-- HINT: `by_cases h' : ∃ l ∈ H, σ l`. If yes, left: `simpa [Sat] using h'`. If no, right:
-- `intro P hP`; `simp only [petals, Finset.mem_image] at hP` gives `P = C \ H` with
-- `C ∈ fam G j H`, so `C ∈ G` by `mem_fam`; `h C _` gives a true literal `l ∈ C`, and `l ∉ H`
-- by `h'`, so `l ∈ C \ H` (`Finset.mem_sdiff`).
@[blueprint "aux:spars-sat-heart-or-petals"
  (statement := /-- If $\sigma\models\mathcal G$ then $\sigma$ satisfies the heart $H$ or all
    the petals $C\setminus H$, $C\in\mathcal G^{(j)}_H$: when the heart is false, every clause
    through it is satisfied outside the heart. -/)]
lemma sat_heart_or_petals (σ : L → Prop) (G : Finset (Finset L)) (j : ℕ) (H : Finset L)
    (h : Sat σ G) : Sat σ {H} ∨ Sat σ (petals G j H) := by
  by_cases h' : ∃ l ∈ H, σ l
  · left
    simpa [Sat] using h'
  · right
    intro P hP
    simp only [petals, Finset.mem_image] at hP
    obtain ⟨C, hC, rfl⟩ := hP
    obtain ⟨hCG, _, hHC⟩ := mem_fam.1 hC
    obtain ⟨l, hlC, hlσ⟩ := h C hCG
    refine ⟨l, ?_, hlσ⟩
    rw [Finset.mem_sdiff]
    refine ⟨hlC, ?_⟩
    intro hlH
    exact h' ⟨l, hlH, hlσ⟩

@[blueprint "aux:spars-sat-branch-iff"
  (statement := /-- The parent is equivalent to the disjunction of its children:
    $\sigma\models\mathcal G$ iff $\sigma$ satisfies the heart child
    $\min(\mathcal G\cup\{H\})$ or the petal child
    $\min(\mathcal G\cup\{C\setminus H\})$. (No flower condition is needed.) -/)]
theorem sat_branch_iff (σ : L → Prop) (G : Finset (Finset L)) (j : ℕ) (H : Finset L) :
    Sat σ G ↔ Sat σ (branch G j H false) ∨ Sat σ (branch G j H true) := by
  have hb : ∀ b, Sat σ (branch G j H b) ↔ Sat σ G ∧ Sat σ (added G j H b) := fun b => by
    rw [branch, sat_minimal, sat_union]
  rw [hb, hb]
  constructor
  · intro h
    rcases sat_heart_or_petals σ G j H h with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  · rintro (h | h) <;> exact h.1

/-! ## Petals and new minimal sets -/

-- HINT: `unfold petals`; `Finset.card_image_of_injOn`; if `C \ H = C' \ H` with `H ⊆ C` and
-- `H ⊆ C'` (from `mem_fam`), then `C = C'`: rewrite `C = C \ H ∪ H` and `C' = C' \ H ∪ H` with
-- `Finset.sdiff_union_of_subset`.
@[blueprint "aux:spars-card-petals"
  (statement := /-- Distinct clauses through $H$ have distinct petals:
    $|\{C\setminus H : C\in\mathcal G^{(j)}_H\}|=|\mathcal G^{(j)}_H|$. -/)]
lemma card_petals (G : Finset (Finset L)) (j : ℕ) (H : Finset L) :
    (petals G j H).card = (fam G j H).card := by
  unfold petals
  rw [Finset.card_image_of_injOn]
  intro C hC C' hC' h
  rw [Finset.mem_coe, mem_fam] at hC hC'
  obtain ⟨hCG, -, hHC⟩ := hC
  obtain ⟨hC'G, -, hHC'⟩ := hC'
  have h1 : C \ H ∪ H = C := Finset.sdiff_union_of_subset hHC
  have h2 : C' \ H ∪ H = C' := Finset.sdiff_union_of_subset hHC'
  rw [← h1, ← h2]
  exact congrArg (· ∪ H) h

-- HINT: `simp only [petals, Finset.mem_image] at hP`; `P = C \ H` with `C ∈ fam G j H`; by
-- `mem_fam`, `C.card = j` and `H ⊆ C`; `Finset.card_sdiff_of_subset`.
@[blueprint "aux:spars-card-of-mem-petals"
  (statement := /-- Every petal of the heart $H$ among the $j$-clauses has size $j-|H|$. -/)]
lemma card_of_mem_petals {G : Finset (Finset L)} {j : ℕ} {H P : Finset L}
    (hP : P ∈ petals G j H) : P.card = j - H.card := by
  simp only [petals, Finset.mem_image] at hP
  obtain ⟨C, hC, rfl⟩ := hP
  rw [mem_fam] at hC
  obtain ⟨hCG, hCcard, hHC⟩ := hC
  rw [Finset.card_sdiff_of_subset hHC, hCcard]

-- HINT: `simp only [petals, Finset.mem_image] at hP`; `P = C \ H` with `C ∈ fam G j H`, so
-- `C ∈ G` and `H ⊆ C` by `mem_fam`; use `C` and
-- `Finset.sdiff_ssubset : t ⊆ s → t.Nonempty → s \ t ⊂ s`.
@[blueprint "aux:spars-exists-ssubset-of-mem-petals"
  (statement := /-- If $H\ne\emptyset$, every petal $C\setminus H$ is a proper subset of a
    clause of $\mathcal G$. -/)]
lemma exists_ssubset_of_mem_petals {G : Finset (Finset L)} {j : ℕ} {H P : Finset L}
    (hH : H.Nonempty) (hP : P ∈ petals G j H) : ∃ C ∈ G, P ⊂ C := by
  simp only [petals, Finset.mem_image] at hP
  rcases hP with ⟨C, hC, rfl⟩
  rw [mem_fam] at hC
  refine ⟨C, hC.1, ?_⟩
  exact Finset.sdiff_ssubset hC.2.2 hH

-- HINT: `intro S hS`; `rw [mem_minimal]`; `S ∈ G ∪ N` by `Finset.mem_union_right`; for
-- `D ∈ G ∪ N` with `D ⊆ S` (`Finset.mem_union`): if `D ∈ G` this contradicts `h1 S hS D`; if
-- `D ∈ N` then `D.card = S.card` by `h2`, so `D = S` by `Finset.eq_of_subset_of_card_le`.
@[blueprint "aux:spars-subset-minimal-union"
  (statement := /-- If the sets of $\mathcal N$ have one common size and none of them contains
    a clause of $\mathcal G$, then they all survive the reduction:
    $\mathcal N\subseteq\min(\mathcal G\cup\mathcal N)$. -/)]
lemma subset_minimal_union {G N : Finset (Finset L)} {s : ℕ}
    (h1 : ∀ S ∈ N, ∀ C ∈ G, ¬ C ⊆ S) (h2 : ∀ S ∈ N, S.card = s) :
    N ⊆ minimal (G ∪ N) := by
  intro S hS
  rw [mem_minimal]
  refine ⟨Finset.mem_union_right _ hS, ?_⟩
  intro D hD hDS
  rcases Finset.mem_union.mp hD with hDG | hDN
  · exact absurd hDS (h1 S hS D hDG)
  · have hcard : D.card = S.card := by rw [h2 D hDN, h2 S hS]
    exact Finset.eq_of_subset_of_card_le hDS (le_of_eq hcard.symm)

/-! ## The effect of a reduction on the clauses of one size -/

-- HINT: `intro C hC`; `rw [Finset.mem_slice] at hC ⊢`; `rw [mem_minimal]`; `C ∈ G` with
-- `C.card = m`. For `D ∈ G ∪ N` with `D ⊆ C` (`Finset.mem_union`): if `D ∈ G` use
-- `hG C hC.1 D _ _`; if `D ∈ N` then `D.card = s ≥ m = C.card`, so `D = C` by
-- `Finset.eq_of_subset_of_card_le`.
@[blueprint "aux:spars-slice-subset-slice-minimal-union"
  (statement := /-- Adding sets of size $s$ to an antichain $\mathcal G$ and reducing deletes
    no clause of size $m\le s$:
    $\mathcal G^{(m)}\subseteq\min(\mathcal G\cup\mathcal N)^{(m)}$. -/)]
lemma slice_subset_slice_minimal_union {G N : Finset (Finset L)} {s m : ℕ} (hG : Reduced G)
    (h2 : ∀ S ∈ N, S.card = s) (hm : m ≤ s) :
    slice G m ⊆ slice (minimal (G ∪ N)) m := by
  intro C hC
  rw [Finset.mem_slice] at hC ⊢
  rw [mem_minimal]
  refine ⟨⟨Finset.mem_union_left N hC.1, ?_⟩, hC.2⟩
  intro D hD hDC
  rw [Finset.mem_union] at hD
  rcases hD with hD | hD
  · exact hG C hC.1 D hD hDC
  · have hcard : C.card ≤ D.card := by
      rw [h2 D hD, hC.2]
      exact hm
    exact Finset.eq_of_subset_of_card_le hDC hcard

@[blueprint "aux:spars-card-slice-add-card-le"
  (statement := /-- If the sets of $\mathcal N$ have size $s$ and none of them contains a
    clause of the antichain $\mathcal G$, then
    $|\mathcal G^{(s)}|+|\mathcal N|\le|\min(\mathcal G\cup\mathcal N)^{(s)}|$. -/)]
theorem card_slice_add_card_le {G N : Finset (Finset L)} {s : ℕ} (hG : Reduced G)
    (h1 : ∀ S ∈ N, ∀ C ∈ G, ¬ C ⊆ S) (h2 : ∀ S ∈ N, S.card = s) :
    (slice G s).card + N.card ≤ (slice (minimal (G ∪ N)) s).card := by
  have h3 : N ⊆ slice (minimal (G ∪ N)) s := fun S hS =>
    mem_slice.2 ⟨subset_minimal_union h1 h2 hS, h2 S hS⟩
  have h4 : slice G s ⊆ slice (minimal (G ∪ N)) s :=
    slice_subset_slice_minimal_union hG h2 le_rfl
  rw [← card_union_of_disjoint (disjoint_slice_of_not_subset s h1)]
  exact card_le_card (union_subset h4 h3)

-- HINT: `intro C hC`; `rw [Finset.mem_slice] at hC`. `by_cases hmin : C ∈ minimal (G ∪ N)`:
-- then left (`Finset.mem_union_left`, `Finset.mem_slice`). Else `rw [mem_minimal] at hmin;
-- push Not at hmin` gives `D ∈ G ∪ N`, `D ⊆ C`, `D ≠ C`; `D ∈ G` contradicts `hG`, so `D ∈ N`
-- and `C ∈ fam G m D` (`Finset.mem_union_right`, `Finset.mem_biUnion`, `mem_fam`).
@[blueprint "aux:spars-slice-subset-union-biunion"
  (statement := /-- A clause of size $m$ of the antichain $\mathcal G$ that is deleted by the
    reduction of $\mathcal G\cup\mathcal N$ contains a set of $\mathcal N$:
    $\mathcal G^{(m)}\subseteq\min(\mathcal G\cup\mathcal N)^{(m)}\cup
    \bigcup_{S\in\mathcal N}\mathcal G^{(m)}_S$. -/)]
lemma slice_subset_union_biUnion {G N : Finset (Finset L)} (m : ℕ) (hG : Reduced G) :
    slice G m ⊆ slice (minimal (G ∪ N)) m ∪ N.biUnion (fun S => fam G m S) := by
  intro C hC
  rw [Finset.mem_slice] at hC
  by_cases hmin : C ∈ minimal (G ∪ N)
  · exact Finset.mem_union_left _ (Finset.mem_slice.2 ⟨hmin, hC.2⟩)
  · rw [mem_minimal] at hmin
    push Not at hmin
    obtain ⟨D, hD, hDC, hDCne⟩ := hmin (Finset.mem_union_left N hC.1)
    rw [Finset.mem_union] at hD
    rcases hD with hDG | hDN
    · exact absurd (hG C hC.1 D hDG hDC) hDCne
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.2 ⟨D, hDN, ?_⟩
      exact mem_fam.2 ⟨hC.1, hC.2, hDC⟩

-- HINT: `unfold deg`; `Finset.card_le_card`; `fam G m S ⊆ fam G m {x}`: `intro C hC`,
-- `rw [mem_fam] at hC ⊢`, and `S ⊆ C`, `x ∈ S` give `{x} ⊆ C` (`Finset.singleton_subset_iff`).
@[blueprint "aux:spars-card-fam-le-deg"
  (statement := /-- If $x\in S$ then $|\mathcal G^{(m)}_S|\le\deg_m(x)$. -/)]
lemma card_fam_le_deg (G : Finset (Finset L)) (m : ℕ) {S : Finset L} {x : L} (hx : x ∈ S) :
    (fam G m S).card ≤ deg G m x := by
  unfold deg
  apply Finset.card_le_card
  intro C hC
  rw [mem_fam] at hC ⊢
  exact ⟨hC.1, hC.2.1, Finset.singleton_subset_iff.2 (hC.2.2 hx)⟩

-- HINT: `Finset.card_biUnion_le_card_mul N _ Δ`; for `S ∈ N` pick `x ∈ S` (`hN S hS`) and use
-- `(card_fam_le_deg G m hx).trans (hΔ x)`.
@[blueprint "aux:spars-card-biunion-fam-le"
  (statement := /-- If every literal has $m$-degree at most $\Delta$ and the sets of
    $\mathcal N$ are nonempty, then at most $|\mathcal N|\Delta$ clauses of size $m$ contain a
    set of $\mathcal N$. -/)]
lemma card_biUnion_fam_le {G N : Finset (Finset L)} {m Δ : ℕ} (hN : ∀ S ∈ N, S.Nonempty)
    (hΔ : ∀ x, deg G m x ≤ Δ) : (N.biUnion fun S => fam G m S).card ≤ N.card * Δ := by
  refine (Finset.card_biUnion_le_card_mul N (fun S => fam G m S) Δ ?_).trans_eq (by rfl)
  intro S hS
  obtain ⟨x, hx⟩ := hN S hS
  exact (card_fam_le_deg G m hx).trans (hΔ x)

@[blueprint "aux:spars-card-slice-le-add-mul"
  (statement := /-- If every literal has $m$-degree at most $\Delta$ in the antichain
    $\mathcal G$ and the sets of $\mathcal N$ are nonempty, the reduction of
    $\mathcal G\cup\mathcal N$ deletes at most $|\mathcal N|\Delta$ clauses of size $m$:
    $|\mathcal G^{(m)}|\le|\min(\mathcal G\cup\mathcal N)^{(m)}|+|\mathcal N|\Delta$. -/)]
theorem card_slice_le_add_mul {G N : Finset (Finset L)} (m : ℕ) {Δ : ℕ} (hG : Reduced G)
    (hN : ∀ S ∈ N, S.Nonempty) (hΔ : ∀ x, deg G m x ≤ Δ) :
    (slice G m).card ≤ (slice (minimal (G ∪ N)) m).card + N.card * Δ :=
  calc (slice G m).card
      ≤ (slice (minimal (G ∪ N)) m ∪ N.biUnion (fun S => fam G m S)).card :=
        card_le_card (slice_subset_union_biUnion m hG)
    _ ≤ (slice (minimal (G ∪ N)) m).card + (N.biUnion fun S => fam G m S).card :=
        card_union_le _ _
    _ ≤ (slice (minimal (G ∪ N)) m).card + N.card * Δ :=
        Nat.add_le_add_left (card_biUnion_fam_le hN hΔ) _

/-! ## Degrees -/

-- HINT: `unfold deg`. Show `fam G' m {x} ⊆ fam G m {x} ∪ N.filter (fun S => S.card = m ∧ x ∈ S)`
-- (`intro C hC`, `rw [mem_fam] at hC`, `rcases Finset.mem_union.1 (h hC.1)`, `mem_fam`,
-- `Finset.mem_filter`, `Finset.singleton_subset_iff`); conclude with
-- `(Finset.card_le_card this).trans (Finset.card_union_le _ _)`.
@[blueprint "aux:spars-deg-le-add"
  (statement := /-- If $\mathcal G'\subseteq\mathcal G\cup\mathcal N$ then
    $\deg_m(\mathcal G',x)\le\deg_m(\mathcal G,x)+|\{S\in\mathcal N:|S|=m,\ x\in S\}|$. -/)]
lemma deg_le_add {G G' N : Finset (Finset L)} (m : ℕ) (x : L) (h : G' ⊆ G ∪ N) :
    deg G' m x ≤ deg G m x + (N.filter fun S => S.card = m ∧ x ∈ S).card := by
  unfold deg
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro C hC
  rw [mem_fam] at hC
  rcases hC with ⟨hCG', hCcard, hxC⟩
  rcases Finset.mem_union.1 (h hCG') with hCG | hCN
  · exact Finset.mem_union_left _ (mem_fam.2 ⟨hCG, hCcard, hxC⟩)
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hCN, hCcard, ?_⟩)
    exact Finset.singleton_subset_iff.1 hxC

-- HINT: `unfold deg`; `rw [Finset.card_le_one]`; two members `C`, `C'` of `fam G 1 {x}` have
-- card `1` and contain `x` (`mem_fam`, `Finset.singleton_subset_iff`), so both equal `{x}`:
-- `Finset.eq_of_subset_of_card_le` applied to `{x} ⊆ C` (with `Finset.card_singleton`).
@[blueprint "aux:spars-deg-one-le"
  (statement := /-- A literal lies in at most one clause of size $1$. -/)]
lemma deg_one_le (G : Finset (Finset L)) (x : L) : deg G 1 x ≤ 1 := by
  unfold deg
  rw [Finset.card_le_one]
  intro C hC C' hC'
  rw [mem_fam] at hC hC'
  obtain ⟨hCG, hCcard, hxC⟩ := hC
  obtain ⟨hC'G, hC'card, hxC'⟩ := hC'
  have hx_mem_C : x ∈ C := Finset.mem_of_subset hxC (Finset.mem_singleton_self x)
  have hx_mem_C' : x ∈ C' := Finset.mem_of_subset hxC' (Finset.mem_singleton_self x)
  have h1 : C = {x} := by
    apply Finset.eq_singleton_iff_unique_mem.2
    exact ⟨hx_mem_C, fun y hy => Finset.card_le_one.1 (le_of_eq hCcard) y hy x hx_mem_C⟩
  have h2 : C' = {x} := by
    apply Finset.eq_singleton_iff_unique_mem.2
    exact ⟨hx_mem_C', fun y hy => Finset.card_le_one.1 (le_of_eq hC'card) y hy x hx_mem_C'⟩
  rw [h1, h2]

-- HINT: `rw [Finset.filter_eq_empty_iff]`; `intro P hP hxP`;
-- `simp only [petals, Finset.mem_image] at hP`; `P = C \ H`, and `x ∈ C \ H` contradicts `hx`
-- (`Finset.mem_sdiff`).
@[blueprint "aux:spars-filter-mem-petals-eq-empty"
  (statement := /-- A literal of the heart lies in no petal. -/)]
lemma filter_mem_petals_eq_empty {G : Finset (Finset L)} {j : ℕ} {H : Finset L} {x : L}
    (hx : x ∈ H) : (petals G j H).filter (fun P => x ∈ P) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro P hP hxP
  simp only [petals, Finset.mem_image] at hP
  rcases hP with ⟨C, _, rfl⟩
  rw [Finset.mem_sdiff] at hxP
  exact hxP.2 hx

-- HINT: the filtered set is contained in `(fam G j (insert x H)).image (fun C => C \ H)`: a
-- petal `C \ H`, `C ∈ fam G j H` (`petals`, `Finset.mem_image`, `Finset.mem_filter`), containing
-- `x` has `x ∈ C` (`Finset.mem_sdiff`), so `C ∈ fam G j (insert x H)` (`mem_fam`,
-- `Finset.insert_subset_iff`). Then `(Finset.card_le_card this).trans Finset.card_image_le`.
@[blueprint "aux:spars-card-filter-mem-petals-le"
  (statement := /-- The petals of $H$ containing the literal $x$ come from the $j$-clauses
    containing $H\cup\{x\}$: their number is at most $|\mathcal G^{(j)}_{H\cup\{x\}}|$. -/)]
lemma card_filter_mem_petals_le (G : Finset (Finset L)) (j : ℕ) (H : Finset L) (x : L) :
    ((petals G j H).filter fun P => x ∈ P).card ≤ (fam G j (insert x H)).card := by
  have hsub : (petals G j H).filter (fun P => x ∈ P) ⊆
      (fam G j (insert x H)).image (fun C => C \ H) := by
    intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨hPpet, hxP⟩ := hP
    simp only [petals, Finset.mem_image] at hPpet
    obtain ⟨C, hC, rfl⟩ := hPpet
    rw [mem_fam] at hC
    obtain ⟨hCG, hCcard, hHC⟩ := hC
    rw [Finset.mem_image]
    refine ⟨C, ?_, rfl⟩
    rw [mem_fam]
    refine ⟨hCG, hCcard, ?_⟩
    rw [Finset.insert_subset_iff]
    exact ⟨Finset.mem_sdiff.1 hxP |>.1, hHC⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end Basic

/-! ## Flowers -/

section Flower

variable {L : Type*} [DecidableEq L] [Fintype L]
variable {k α : ℕ} {G : Finset (Finset L)} {j i : ℕ} {H : Finset L}

-- HINT: `apply Finset.le_inf`; `intro C hC`; `exact (mem_fam.1 hC).2.2` (`id C = C`, and `≤` on
-- `Finset` is `⊆`).
@[blueprint "aux:spars-subset-inf-fam"
  (statement := /-- $K\subseteq\bigcap\mathcal G^{(j)}_K$. -/)]
lemma subset_inf_fam (G : Finset (Finset L)) (j : ℕ) (K : Finset L) :
    K ⊆ (fam G j K).inf id := by
  apply Finset.le_inf
  intro C hC
  exact (mem_fam.1 hC).2.2

-- HINT: `ext C`; `simp only [mem_fam]`; `constructor`. `→`: `K ⊆ inf ⊆ C` by
-- `(subset_inf_fam G j K).trans`. `←`: if `C ∈ G`, `C.card = j`, `K ⊆ C` then
-- `C ∈ fam G j K` (`mem_fam`), so `(fam G j K).inf id ≤ id C` by `Finset.inf_le`.
@[blueprint "aux:spars-fam-inf-fam"
  (statement := /-- With $H:=\bigcap\mathcal G^{(j)}_K$ one has
    $\mathcal G^{(j)}_H=\mathcal G^{(j)}_K$. -/)]
lemma fam_inf_fam (G : Finset (Finset L)) (j : ℕ) (K : Finset L) :
    fam G j ((fam G j K).inf id) = fam G j K := by
  ext C
  simp only [mem_fam]
  constructor
  · rintro ⟨hCG, hCj, hHC⟩
    refine ⟨hCG, hCj, ?_⟩
    exact (subset_inf_fam G j K).trans hHC
  · rintro ⟨hCG, hCj, hKC⟩
    refine ⟨hCG, hCj, ?_⟩
    exact Finset.inf_le (mem_fam.2 ⟨hCG, hCj, hKC⟩)

-- HINT: `Finset.one_lt_card.1 hT` gives `C₁ ≠ C₂` in `T`; `T.inf id ⊆ C₁` and `T.inf id ⊆ C₂`
-- (`Finset.inf_le (f := id)`). `by_contra hge; push Not at hge`: then `T.inf id = C₁` and
-- `T.inf id = C₂` by `Finset.eq_of_subset_of_card_le` (the cards are `j` by `hj`), so
-- `C₁ = C₂`, a contradiction.
@[blueprint "aux:spars-card-inf-lt"
  (statement := /-- The intersection of at least two distinct sets of size $j$ has fewer than
    $j$ elements. -/)]
lemma card_inf_lt {T : Finset (Finset L)} {j : ℕ} (hT : 2 ≤ T.card)
    (hj : ∀ C ∈ T, C.card = j) : (T.inf id).card < j := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  have h₁ : T.inf id ⊆ C₁ := Finset.inf_le (f := id) hC₁
  have h₂ : T.inf id ⊆ C₂ := Finset.inf_le (f := id) hC₂
  by_contra hge
  push Not at hge
  have e₁ : T.inf id = C₁ :=
    Finset.eq_of_subset_of_card_le h₁ (by rw [hj C₁ hC₁]; exact hge)
  have e₂ : T.inf id = C₂ :=
    Finset.eq_of_subset_of_card_le h₂ (by rw [hj C₂ hC₂]; exact hge)
  exact hne (e₁.symm.trans e₂)

@[blueprint "aux:spars-exists-isflower"
  (statement := /-- \emph{Key lemma.} Let $\alpha\ge2$, $1\le m<j$ and let $K$ be a set of
    literals with $|K|\ge j-m$. If $|\mathcal G^{(j)}_K|\ge\theta_m$, then $\mathcal G$ has a
    flower of type $(j,i)$ for some $i\le m$, namely $H:=\bigcap\mathcal G^{(j)}_K$ with
    $i=j-|H|$. -/)
  (proofUses := ["aux:spars-fam-inf-fam", "aux:spars-card-inf-lt", "aux:spars-subset-inf-fam",
    "aux:spars-theta-mono", "aux:spars-two-le-theta"])]
theorem exists_isFlower (hα : 2 ≤ α) {m : ℕ} {K : Finset L} (hm : 1 ≤ m) (hmj : m < j)
    (hK : j ≤ K.card + m) (h : theta α m ≤ (fam G j K).card) :
    ∃ i H, i ≤ m ∧ IsFlower α G j i H := by
  have hm' : 0 < m := hm
  /-- Step 1: the candidate heart is the intersection of the family; the family through it is
  the same family. -/
  have hfam : fam G j ((fam G j K).inf id) = fam G j K := fam_inf_fam G j K
  have h2 : 2 ≤ (fam G j K).card := (two_le_theta hα m).trans h
  /-- Step 2: its size is at least $|K|\ge j-m$ and less than $j$. -/
  have hlt : ((fam G j K).inf id).card < j := card_inf_lt h2 fun C hC => (mem_fam.1 hC).2.1
  have hKH : K.card ≤ ((fam G j K).inf id).card := card_le_card (subset_inf_fam G j K)
  /-- Step 3: the thresholds are monotone, so the family is large enough for the actual petal
  size $j-|H|\le m$. -/
  refine ⟨j - ((fam G j K).inf id).card, (fam G j K).inf id, by omega, by omega, by omega,
    by omega, ?_, ?_⟩
  · rw [hfam]
    exact (theta_mono (by omega) (by omega) (by omega)).trans h
  · rw [hfam]

@[blueprint "aux:spars-deg-lt-of-no-flower"
  (statement := /-- Let $\alpha\ge2$ and $m\ge2$. If $\mathcal G$ has no flower of type
    $(m,i)$ (for any $i$), then every literal lies in fewer than $\theta_{m-1}$ clauses of size
    $m$. -/)]
theorem deg_lt_of_no_flower (hα : 2 ≤ α) {m : ℕ} (hm : 2 ≤ m)
    (hno : ∀ i H, ¬ IsFlower α G m i H) (x : L) : deg G m x < theta α (m - 1) := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨i, H, -, hf⟩ := exists_isFlower hα (G := G) (j := m) (m := m - 1) (K := {x})
    (by omega) (by omega) (by rw [card_singleton]; omega) hge
  exact hno i H hf

@[blueprint "aux:spars-fam-nonempty"
  (statement := /-- If $\alpha\ge1$, a flower has at least one clause through its heart. -/)]
lemma fam_nonempty_of_isFlower (hα : 1 ≤ α) (h : IsFlower α G j i H) : (fam G j H).Nonempty :=
  card_pos.1 (lt_of_lt_of_le (theta_pos hα i) h.2.2.2.1)

@[blueprint "aux:spars-heart-nonempty"
  (statement := /-- The heart of a flower is nonempty. -/)]
lemma heart_nonempty_of_isFlower (h : IsFlower α G j i H) : H.Nonempty := by
  apply card_pos.1
  have := h.1; have := h.2.1; have := h.2.2.1
  omega

@[blueprint "aux:spars-heart-ssubset"
  (statement := /-- The heart of a flower of type $(j,i)$ is a proper subset of every clause of
    $\mathcal G^{(j)}_H$. -/)]
lemma heart_ssubset (h : IsFlower α G j i H) {C : Finset L} (hC : C ∈ fam G j H) : H ⊂ C := by
  obtain ⟨-, hcard, hsub⟩ := mem_fam.1 hC
  refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩
  intro heq
  rw [← heq] at hcard
  have := h.1; have := h.2.1; have := h.2.2.1
  omega

@[blueprint "aux:spars-step-size-pos"
  (statement := /-- The sets added by a step are nonempty: $j-i\ge1$ and $i\ge1$. -/)]
lemma stepSize_pos (h : IsFlower α G j i H) (b : Bool) : 1 ≤ stepSize j i b := by
  have := h.1; have := h.2.1
  cases b
  · rw [stepSize_false]; omega
  · rw [stepSize_true]; omega

@[blueprint "aux:spars-step-size-lt"
  (statement := /-- The sets added by a step on a flower of $j$-clauses have size less than
    $j$. -/)]
lemma stepSize_lt (h : IsFlower α G j i H) (b : Bool) : stepSize j i b < j := by
  have := h.1; have := h.2.1
  cases b
  · rw [stepSize_false]; omega
  · rw [stepSize_true]; omega

@[blueprint "aux:spars-added-card"
  (statement := /-- The sets added by a step on a flower of type $(j,i)$ have one common
    size: $j-i$ (heart) or $i$ (petals). -/)]
theorem added_card (h : IsFlower α G j i H) (b : Bool) :
    ∀ S ∈ added G j H b, S.card = stepSize j i b := by
  intro S hS
  cases b with
  | false =>
    rw [added_false, mem_singleton] at hS
    rw [hS, stepSize_false]
    exact h.2.2.1
  | true =>
    rw [added_true] at hS
    rw [card_of_mem_petals hS, stepSize_true]
    have := h.2.1; have := h.2.2.1
    omega

@[blueprint "aux:spars-added-not-subset"
  (statement := /-- \emph{(Q1)} In an antichain $\mathcal G$ with a flower $H$ (and
    $\alpha\ge1$), no added set (the heart, or a petal) contains a clause of $\mathcal G$: the
    added sets are proper subsets of clauses of $\mathcal G$. -/)]
theorem added_not_subset (hα : 1 ≤ α) (hG : Reduced G) (h : IsFlower α G j i H) (b : Bool) :
    ∀ S ∈ added G j H b, ∀ C ∈ G, ¬ C ⊆ S := by
  intro S hS
  cases b with
  | false =>
    obtain ⟨C₀, hC₀⟩ := fam_nonempty_of_isFlower hα h
    rw [added_false, mem_singleton] at hS
    rw [hS]
    exact not_subset_of_ssubset hG (mem_fam.1 hC₀).1 (heart_ssubset h hC₀)
  | true =>
    rw [added_true] at hS
    obtain ⟨C₀, hC₀, hlt⟩ := exists_ssubset_of_mem_petals (heart_nonempty_of_isFlower h) hS
    exact not_subset_of_ssubset hG hC₀ hlt

@[blueprint "aux:spars-added-subset-branch"
  (statement := /-- \emph{(Q1)} All added sets belong to the child (they survive the
    reduction). -/)]
theorem added_subset_branch (hα : 1 ≤ α) (hG : Reduced G) (h : IsFlower α G j i H) (b : Bool) :
    added G j H b ⊆ branch G j H b :=
  subset_minimal_union (added_not_subset hα hG h b) (added_card h b)

@[blueprint "aux:spars-card-added-pos"
  (statement := /-- A step adds at least one set (if $\alpha\ge1$). -/)]
lemma card_added_pos (hα : 1 ≤ α) (h : IsFlower α G j i H) (b : Bool) :
    1 ≤ (added G j H b).card := by
  cases b with
  | false => rw [added_false, card_singleton]
  | true =>
    rw [added_true, card_petals]
    exact (theta_pos hα i).trans h.2.2.2.1

@[blueprint "aux:spars-theta-le-card-added"
  (statement := /-- A petal step on a flower of type $(j,i)$ adds at least $\theta_i$ sets. -/)]
lemma theta_le_card_added_true (h : IsFlower α G j i H) :
    theta α i ≤ (added G j H true).card := by
  rw [added_true, card_petals]
  exact h.2.2.2.1

-- HINT: `unfold slack`; `apply Finset.card_lt_card`; prove `⊆` by `Finset.monotone_filter_right`
-- (if `C ∈ G`, `C ⊆ S`, take `D ∈ G'`, `D ⊆ C` from `h1`), then
-- `rw [Finset.ssubset_iff_of_subset hsub]` with the witness `S ∈ G'` of `h2`
-- (`Finset.mem_filter`, `Finset.mem_univ`): it contains no clause of `G` but contains itself.
@[blueprint "aux:spars-slack-lt-slack"
  (statement := /-- If every clause of $\mathcal G$ contains a clause of $\mathcal G'$, and
    some clause of $\mathcal G'$ contains no clause of $\mathcal G$, then the up-closure grows
    strictly: $\mathrm{slack}(\mathcal G')<\mathrm{slack}(\mathcal G)$. -/)]
lemma slack_lt_slack {G G' : Finset (Finset L)} (h1 : ∀ C ∈ G, ∃ D ∈ G', D ⊆ C)
    (h2 : ∃ S ∈ G', ∀ C ∈ G, ¬ C ⊆ S) : slack G' < slack G := by
  unfold slack
  apply Finset.card_lt_card
  constructor
  · intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro C hC hCS
    obtain ⟨D, hD, hDC⟩ := h1 C hC
    exact hS.2 D hD (hDC.trans hCS)
  · intro hsub
    obtain ⟨S, hS, hS'⟩ := h2
    have hS'' : S ∈ univ.filter (fun S : Finset L => ∀ C ∈ G, ¬C ⊆ S) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hS'⟩
    have hS''' := hsub hS''
    rw [Finset.mem_filter] at hS'''
    exact hS'''.2 S hS (Finset.Subset.refl S)

@[blueprint "aux:spars-slack-branch-lt"
  (statement := /-- \emph{(Q1, termination)} Along every edge of the tree the up-closure of
    the clause set grows strictly: for an antichain $\mathcal G$ with a flower $H$ and
    $\alpha\ge1$, both children have smaller slack. -/)]
theorem slack_branch_lt (hα : 1 ≤ α) (hG : Reduced G) (h : IsFlower α G j i H) (b : Bool) :
    slack (branch G j H b) < slack G := by
  apply slack_lt_slack
  · intro C hC
    exact exists_minimal_subset (mem_union_left _ hC)
  · obtain ⟨S, hS⟩ := card_pos.1 (card_added_pos hα h b)
    exact ⟨S, added_subset_branch hα hG h b hS, added_not_subset hα hG h b S hS⟩

/-! ## The effect of a step on degrees and on the number of clauses of each size -/

@[blueprint "aux:spars-card-fam-insert-lt"
  (statement := /-- Let $\alpha\ge2$ and let $(j,i,H)$ be a first flower with $i\ge2$. For a
    literal $x\notin H$, fewer than $\theta_{i-1}$ clauses of size $j$ contain $H\cup\{x\}$
    (otherwise there would be a flower of type $(j,i')$ with $i'<i$). -/)]
theorem card_fam_insert_lt (hα : 2 ≤ α) (h : IsFirstFlower k α G j i H) (hi : 2 ≤ i) {x : L}
    (hx : x ∉ H) : (fam G j (insert x H)).card < theta α (i - 1) := by
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨-, hf, -, hmin⟩ := h
  have hc : (insert x H).card = H.card + 1 := card_insert_of_notMem hx
  have h1 := hf.2.1
  have h2 := hf.2.2.1
  obtain ⟨i', H', hi', hf'⟩ := exists_isFlower hα (G := G) (j := j) (m := i - 1)
    (K := insert x H) (by omega) (by omega) (by omega) hge
  exact hmin i' (by omega) H' hf'

@[blueprint "aux:spars-deg-branch-le"
  (statement := /-- \emph{(Degree after an addition.)} Let $\alpha\ge2$ and let $(j,i,H)$ be a
    first flower of $\mathcal G$; let $s$ be the size of the sets added in a child
    $\mathcal G'$. Then every literal lies in at most $2\theta_{s-1}$ clauses of size $s$ of
    $\mathcal G'$. (Before the step the $s$-degree is less than $\theta_{s-1}$ by the priority
    of smaller clause sizes; the heart adds one set, and the petals through a literal number
    less than $\theta_{s-1}$ by the priority of smaller petal sizes.) -/)]
theorem deg_branch_le (hα : 2 ≤ α) (h : IsFirstFlower k α G j i H) (b : Bool) (x : L) :
    deg (branch G j H b) (stepSize j i b) x ≤ 2 * theta α (stepSize j i b - 1) := by
  obtain ⟨-, hf, hminj, -⟩ := id h
  have hsj := stepSize_lt hf b
  have hle := deg_le_add (stepSize j i b) x (minimal_subset (G ∪ added G j H b))
  rcases Nat.lt_or_ge (stepSize j i b) 2 with hs | hs
  · /-- Step 1: size one is trivial. -/
    have h1 : stepSize j i b = 1 := by have := stepSize_pos hf b; omega
    rw [h1]
    have h3 := deg_one_le (branch G j H b) x
    have h4 := two_le_theta hα (1 - 1)
    omega
  · /-- Step 2: before the step the degree is below the threshold (no flower of smaller clause
    size). -/
    have hdeg := deg_lt_of_no_flower hα hs (hminj _ hsj) x
    /-- Step 3: the new sets through $x$ number at most $\theta_{s-1}$. -/
    have hnew : ((added G j H b).filter fun S => S.card = stepSize j i b ∧ x ∈ S).card ≤
        theta α (stepSize j i b - 1) := by
      cases b with
      | false =>
        calc ((added G j H false).filter fun S => S.card = stepSize j i false ∧ x ∈ S).card
            ≤ (added G j H false).card := card_filter_le _ _
          _ = 1 := by rw [added_false, card_singleton]
          _ ≤ theta α (stepSize j i false - 1) := theta_pos (by omega) _
      | true =>
        have hsub : ((added G j H true).filter fun S => S.card = stepSize j i true ∧ x ∈ S) ⊆
            (petals G j H).filter fun P => x ∈ P := by
          intro S hS
          rw [mem_filter] at hS ⊢
          exact ⟨hS.1, hS.2.2⟩
        refine (card_le_card hsub).trans ?_
        by_cases hx : x ∈ H
        · rw [filter_mem_petals_eq_empty hx, card_empty]
          exact Nat.zero_le _
        · refine (card_filter_mem_petals_le G j H x).trans ?_
          rw [stepSize_true] at hs ⊢
          exact (card_fam_insert_lt hα h hs hx).le
    unfold branch
    omega

@[blueprint "aux:spars-deg-branch-le-of-ne"
  (statement := /-- A step adding sets of size $s$ does not increase the $m$-degree of any
    literal for $m\ne s$. -/)]
theorem deg_branch_le_of_ne (h : IsFlower α G j i H) (b : Bool) {m : ℕ}
    (hm : m ≠ stepSize j i b) (x : L) : deg (branch G j H b) m x ≤ deg G m x := by
  have hle := deg_le_add m x (minimal_subset (G ∪ added G j H b))
  have hemp : ((added G j H b).filter fun S => S.card = m ∧ x ∈ S) = ∅ := by
    apply filter_false_of_mem
    intro S hS hcon
    exact hm (hcon.1.symm.trans (added_card h b S hS))
  rw [hemp, card_empty, add_zero] at hle
  exact hle

@[blueprint "aux:spars-card-slice-branch-add"
  (statement := /-- A step adding the set $\mathcal N$ of sets of size $s$ to an antichain:
    $|\mathcal G^{(s)}|+|\mathcal N|\le|\mathcal G'^{(s)}|$. -/)]
theorem card_slice_branch_add (hα : 1 ≤ α) (hG : Reduced G) (h : IsFlower α G j i H)
    (b : Bool) :
    (slice G (stepSize j i b)).card + (added G j H b).card ≤
      (slice (branch G j H b) (stepSize j i b)).card :=
  card_slice_add_card_le hG (added_not_subset hα hG h b) (added_card h b)

@[blueprint "aux:spars-card-slice-branch-of-le"
  (statement := /-- A step adding sets of size $s$ deletes no clause of size $m\le s$:
    $|\mathcal G^{(m)}|\le|\mathcal G'^{(m)}|$. -/)]
theorem card_slice_branch_of_le (hG : Reduced G) (h : IsFlower α G j i H) (b : Bool) {m : ℕ}
    (hm : m ≤ stepSize j i b) : (slice G m).card ≤ (slice (branch G j H b) m).card :=
  card_le_card (slice_subset_slice_minimal_union hG (added_card h b) hm)

@[blueprint "aux:spars-card-slice-branch-le-add-mul"
  (statement := /-- If every literal has $m$-degree at most $\Delta$ in the antichain
    $\mathcal G$, a step adding the set $\mathcal N$ deletes at most $|\mathcal N|\Delta$
    clauses of size $m$: $|\mathcal G^{(m)}|\le|\mathcal G'^{(m)}|+|\mathcal N|\Delta$. -/)]
theorem card_slice_branch_le_add_mul (hG : Reduced G) (h : IsFlower α G j i H) (b : Bool)
    (m : ℕ) {Δ : ℕ} (hΔ : ∀ x, deg G m x ≤ Δ) :
    (slice G m).card ≤ (slice (branch G j H b) m).card + (added G j H b).card * Δ :=
  card_slice_le_add_mul m hG
    (fun S hS => card_pos.1 (by rw [added_card h b S hS]; exact stepSize_pos h b)) hΔ

@[blueprint "aux:spars-mem-hearts"
  (statement := /-- The set `hearts` consists exactly of the flowers of type $(j,i)$. -/)]
lemma mem_hearts : H ∈ hearts α G j i ↔ IsFlower α G j i H := by
  simp only [hearts, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h.2.2.1, h⟩⟩

end Flower

/-! ## The search for the first flower -/

section LeastSat

-- HINT: induction on `n`. Step: `simp only [leastSat] at h`; `cases h' : leastSat p n`,
-- `rw [h'] at h`: the `some` case contradicts `h` (`simp at h`); in the `none` case
-- `simp only at h; split at h` gives `¬ p n`; for `j < n + 1` either `j < n` (induction
-- hypothesis applied to `h'`) or `j = n` (`Nat.lt_succ_iff_lt_or_eq`).
@[blueprint "aux:spars-least-sat-eq-none"
  (statement := /-- If the search for the least $j<n$ with $p(j)$ fails, then no $j<n$
    satisfies $p$. -/)]
lemma leastSat_eq_none {p : ℕ → Prop} [DecidablePred p] {n : ℕ} (h : leastSat p n = none) :
    ∀ j < n, ¬ p j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    simp only [leastSat] at h
    cases h' : leastSat p n with
    | some j' => rw [h'] at h; simp at h
    | none =>
      rw [h'] at h
      simp only at h
      split at h
      · exact absurd h (by simp)
      · rename_i hn
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjn | rfl
        · exact ih h' j hjn
        · exact hn

-- HINT: induction on `n` generalizing `j`. `n = 0`: `simp [leastSat] at h`. Step:
-- `simp only [leastSat] at h`; `cases h' : leastSat p n`, `rw [h'] at h`. If `some j₀`, then
-- `j₀ = j` and the induction hypothesis applies (`j < n < n + 1`). If `none`:
-- `simp only at h; split at h`, so `p n`, `j = n`, and `leastSat_eq_none h'` gives minimality.
@[blueprint "aux:spars-least-sat-eq-some"
  (statement := /-- If the search returns $j$, then $j<n$, $p(j)$ holds and no $j'<j$
    satisfies $p$. -/)]
lemma leastSat_eq_some {p : ℕ → Prop} [DecidablePred p] {n j : ℕ}
    (h : leastSat p n = some j) : j < n ∧ p j ∧ ∀ j' < j, ¬ p j' := by
  induction n generalizing j with
  | zero => simp [leastSat] at h
  | succ n ih =>
    simp only [leastSat] at h
    cases h' : leastSat p n with
    | some j₀ =>
      rw [h'] at h
      simp only [Option.some.injEq] at h
      obtain rfl : j = j₀ := h.symm
      obtain ⟨hlt, hp, hmin⟩ := ih h'
      exact ⟨by omega, hp, hmin⟩
    | none =>
      rw [h'] at h
      by_cases hp : p n
      · simp only [hp, ite_true, Option.some.injEq] at h
        obtain rfl : j = n := h.symm
        exact ⟨by omega, hp, leastSat_eq_none h'⟩
      · simp only [hp, ite_false] at h
        exact absurd h (by simp)

end LeastSat

section Pick

variable {L : Type*} [LinearOrder L]

-- HINT: `unfold pickHeart at h`; `split at h` (the `else` branch is impossible: `simp at h`);
-- `Option.some.inj h` gives `ofColex (min' ..) = H`; `Finset.min'_mem` puts the minimum in
-- `s.image toColex`; `Finset.mem_image` and `ofColex_toColex` finish.
@[blueprint "aux:spars-pick-heart-mem"
  (statement := /-- The tie-breaking rule returns an element of the given set. -/)]
lemma pickHeart_mem {s : Finset (Finset L)} {H : Finset L} (h : pickHeart s = some H) :
    H ∈ s := by
  unfold pickHeart at h
  split at h
  · rename_i hne
    rw [Option.some.injEq] at h
    rw [← h]
    have hmem : (s.image toColex).min' (hne.image _) ∈ s.image toColex :=
      Finset.min'_mem _ _
    rw [Finset.mem_image] at hmem
    obtain ⟨a, ha, haeq⟩ := hmem
    rw [← haeq, ofColex_toColex]
    exact ha
  · simp at h

@[blueprint "aux:spars-pick-heart-ne-none"
  (statement := /-- The tie-breaking rule succeeds on a nonempty set. -/)]
lemma pickHeart_ne_none {s : Finset (Finset L)} (h : s.Nonempty) : pickHeart s ≠ none := by
  simp [pickHeart, h]

end Pick

section First

variable {L : Type*} [Fintype L] [LinearOrder L]
variable {k α : ℕ} {G : Finset (Finset L)} {j i : ℕ} {H : Finset L}

@[blueprint "aux:spars-first-flower-spec"
  (statement := /-- The triple returned by the search is a first flower: $j\le k$, $H$ is a
    flower of type $(j,i)$, and there is no flower of smaller clause size, nor one of the same
    clause size and smaller petal size. -/)]
theorem firstFlower_spec (h : firstFlower k α G = some (j, i, H)) :
    IsFirstFlower k α G j i H := by
  simp only [firstFlower, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at h
  obtain ⟨j₀, hj, i₀, hi, H₀, hH, rfl, rfl, rfl⟩ := h
  obtain ⟨hjk, -, hjmin⟩ := leastSat_eq_some hj
  obtain ⟨-, -, himin⟩ := leastSat_eq_some hi
  have hfl := mem_hearts.1 (pickHeart_mem hH)
  refine ⟨by omega, hfl, ?_, ?_⟩
  · intro j' hj' i' H' hfl'
    exact hjmin j' hj' ⟨i', hfl'.2.1, H', mem_hearts.2 hfl'⟩
  · intro i' hi' H' hfl'
    exact himin i' hi' ⟨H', mem_hearts.2 hfl'⟩

@[blueprint "aux:spars-first-flower-eq-none-iff"
  (statement := /-- The search fails exactly at the leaves (formulas without flowers of
    clause size at most $k$). -/)]
theorem firstFlower_eq_none_iff : firstFlower k α G = none ↔ IsLeaf k α G := by
  constructor
  · intro h j hj i hi H hfl
    cases hj0 : leastSat (fun j => ∃ i < j, (hearts α G j i).Nonempty) (k + 1) with
    | none => exact leastSat_eq_none hj0 j (by omega) ⟨i, hi, H, mem_hearts.2 hfl⟩
    | some j₀ =>
      obtain ⟨-, ⟨i₁, hi₁, hne⟩, -⟩ := leastSat_eq_some hj0
      cases hi0 : leastSat (fun i => (hearts α G j₀ i).Nonempty) j₀ with
      | none => exact leastSat_eq_none hi0 i₁ hi₁ hne
      | some i₀ =>
        obtain ⟨-, hne₀, -⟩ := leastSat_eq_some hi0
        cases hp : pickHeart (hearts α G j₀ i₀) with
        | none => exact pickHeart_ne_none hne₀ hp
        | some H₀ => simp [firstFlower, hj0, hi0, hp] at h
  · intro h
    by_contra hne
    obtain ⟨⟨j, i, H⟩, hfl⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hjk, hf, -, -⟩ := firstFlower_spec hfl
    exact h j hjk i hf.2.1 H hf

end First

/-! ## Examples (checked by `decide`) -/

section Examples

/-- The parameters for `α = 2`: `β = 1, 8, 512`, `θ = 2, 2, 16`. -/
example : beta 2 1 = 1 ∧ beta 2 2 = 8 ∧ beta 2 3 = 512 ∧
    theta 2 0 = 2 ∧ theta 2 1 = 2 ∧ theta 2 2 = 16 := by decide

/-- The bounds for `k = 3`, `α = 2` and `u = 6` literals. -/
example : pathBound 3 2 6 = 48 ∧ petalBound 3 2 6 = 6 ∧ leafBound 3 2 6 = 204 := by decide

/-- Reduction deletes the proper supersets. -/
example : minimal ({{0, 1}, {0}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) =
    {{0}, {1, 2}} := by decide

/-- In the complete graph on four literals (width 2, `α = 2`) every literal is the heart of a
flower of type `(2, 1)` (three edges through it, intersecting exactly in it); the first one in
the tie-breaking order is `{0}`. -/
example : firstFlower 2 2 (univ.powersetCard 2 : Finset (Finset (Fin 4))) =
    some (2, 1, {0}) := by decide

/-- Two triangles sharing an edge: with `α = 2` the pair `{0, 1}` is a flower of type `(3, 1)`,
and there is no flower of clause size `2`. -/
example : firstFlower 3 2 ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) =
    some (3, 1, {0, 1}) := by decide

/-- A single literal in two triangles that share only this literal is a flower of type
`(3, 2)` only if there are at least `θ_2 = 16` of them: here there is no flower at all. -/
example : IsLeaf 3 2 ({{0, 1, 2}, {0, 3, 4}} : Finset (Finset (Fin 5))) := by decide

/-- The children of the complete graph on four literals. -/
example : branch (univ.powersetCard 2 : Finset (Finset (Fin 4))) 2 {0} false =
      {{0}, {1, 2}, {1, 3}, {2, 3}} ∧
    branch (univ.powersetCard 2 : Finset (Finset (Fin 4))) 2 {0} true =
      {{1}, {2}, {3}} := by decide

end Examples

end TC0SubExp.Sparsification
