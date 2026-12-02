import TC0SubExp.Sparsification.Flower

/-!
# Quantitative sparsification: the branching tree

The tree $\mathcal T(F,\alpha)$ of Lemma `lem:quantipz`: root $\min(F)$, and at every node the
two children obtained by branching on the first flower.

* `exists_leaf`: every path can be continued to a leaf (termination, by the strict growth of
  the up-closure), following a satisfying assignment.
* `sat_iff_exists_leaf` (`lem:quantipz-cover`): the models of $F$ are exactly the models of the
  leaves.
* `leaf_deg_lt`, `leaf_sparse` (`lem:quantipz-sparse`): at a leaf every literal lies in fewer
  than $\theta_{j-1}$ clauses of size $j$, and a leaf has at most
  $u(2+(k-1)4^{p-1}\alpha^p)$ clauses.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp.Sparsification

open Finset

/-! ## Leaf sparsity (no order on the literals needed) -/

section Leaf

variable {L : Type*} [DecidableEq L] [Fintype L]
variable {k α : ℕ} {G : Finset (Finset L)}

@[blueprint "lem:quantipz-sparse-deg"
  (statement := /-- \emph{(Q3, degrees.)} Let $\alpha\ge2$. At a leaf $\mathcal G$ (a formula
    without flowers of clause size at most $k$), for every literal $x$ and every
    $1\le j\le k$, fewer than $\theta_{j-1}$ clauses of size $j$ contain $x$. -/)]
theorem leaf_deg_lt (hα : 2 ≤ α) (hG : IsLeaf k α G) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (x : L) : deg G j x < theta α (j - 1) := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · /-- Step 1: size one. A literal lies in at most one clause of size one, and $\theta_0=2$. -/
    have h1 : j = 1 := by omega
    subst h1
    have h2 := deg_one_le G x
    have h3 : theta α (1 - 1) = 2 := theta_zero α
    omega
  · /-- Step 2: size $j\ge2$. Otherwise the key lemma gives a flower of type $(j,i)$. -/
    exact deg_lt_of_no_flower hα hj (fun i H hf => hG j hjk i hf.2.1 H hf) x

-- HINT: show `slice G j ⊆ univ.biUnion (fun x => fam G j {x})`: `C ∈ slice G j` has card
-- `j ≥ 1`, so an element `x` (`Finset.card_pos`), and `C ∈ fam G j {x}` (`Finset.mem_slice`,
-- `mem_fam`, `Finset.singleton_subset_iff`, `Finset.mem_biUnion`, `Finset.mem_univ`). Then
-- `(Finset.card_le_card this).trans Finset.card_biUnion_le` (`deg` unfolds by `rfl`).
@[blueprint "aux:spars-card-slice-le-sum-deg"
  (statement := /-- For $j\ge1$: $|\mathcal G^{(j)}|\le\sum_x\deg_j(x)$ (every clause of size
    $j$ contains a literal). -/)]
lemma card_slice_le_sum_deg (G : Finset (Finset L)) {j : ℕ} (hj : 1 ≤ j) :
    (slice G j).card ≤ ∑ x, deg G j x := by
  have hsub : slice G j ⊆ univ.biUnion (fun x => fam G j {x}) := by
    intro C hC
    rw [mem_slice] at hC
    obtain ⟨hCG, hCcard⟩ := hC
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < C.card)
    rw [mem_biUnion]
    exact ⟨x, mem_univ x, mem_fam.2 ⟨hCG, hCcard, singleton_subset_iff.2 hx⟩⟩
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le).trans ?_
  simp [deg]

omit [DecidableEq L] in
@[blueprint "aux:spars-card-slice-one-le"
  (statement := /-- A formula has at most $u$ clauses of size one. -/)]
theorem card_slice_one_le (G : Finset (Finset L)) : (slice G 1).card ≤ Fintype.card L := by
  classical
  calc (slice G 1).card ≤ ∑ x, deg G 1 x := card_slice_le_sum_deg G le_rfl
    _ ≤ ∑ _x : L, 1 := sum_le_sum fun x _ => deg_one_le G x
    _ = Fintype.card L := by simp

@[blueprint "aux:spars-card-slice-le-of-isleaf"
  (statement := /-- \emph{(Q3.)} Let $\alpha\ge2$. A leaf has at most $u\,\theta_{j-1}$ clauses
    of size $j$, for $1\le j\le k$. -/)]
theorem card_slice_le_of_isLeaf (hα : 2 ≤ α) (hG : IsLeaf k α G) {j : ℕ} (hj1 : 1 ≤ j)
    (hjk : j ≤ k) : (slice G j).card ≤ Fintype.card L * theta α (j - 1) :=
  calc (slice G j).card ≤ ∑ x, deg G j x := card_slice_le_sum_deg G hj1
    _ ≤ ∑ _x : L, theta α (j - 1) := sum_le_sum fun x _ => (leaf_deg_lt hα hG hj1 hjk x).le
    _ = Fintype.card L * theta α (j - 1) := by rw [sum_const, card_univ, smul_eq_mul]

-- HINT: `Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := range (k + 1))` applied to
-- `fun C hC => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (h C hC)))`; the
-- fibers `{C ∈ G | C.card = j}` are `slice G j` by `rfl` (`Finset.slice` is this filter).
@[blueprint "aux:spars-card-eq-sum-slice"
  (statement := /-- If all clauses have size at most $k$, then
    $|\mathcal G|=\sum_{j=0}^{k}|\mathcal G^{(j)}|$. -/)]
lemma card_eq_sum_slice {L : Type*} {G : Finset (Finset L)} {k : ℕ} (h : ∀ C ∈ G, C.card ≤ k) :
    G.card = ∑ j ∈ range (k + 1), (slice G j).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun C => C.card)
    (t := range (k + 1))
    (fun C hC => Finset.mem_range.2 (Nat.lt_succ_of_le (h C hC)))]
  rfl

-- HINT: `unfold Finset.slice`; `rw [Finset.filter_eq_empty_iff]`; `intro C hC hcard`;
-- `Finset.card_eq_zero.1 hcard : C = ∅` contradicts `h`.
@[blueprint "aux:spars-slice-zero"
  (statement := /-- If $\emptyset\notin\mathcal G$ then $\mathcal G$ has no clause of size
    $0$. -/)]
lemma slice_zero_eq_empty {L : Type*} {G : Finset (Finset L)} (h : ∅ ∉ G) : slice G 0 = ∅ := by
  unfold Finset.slice
  rw [Finset.filter_eq_empty_iff]
  intro C hC hcard
  exact h (Finset.card_eq_zero.1 hcard ▸ hC)

-- HINT: `cases k`. `zero`: `simp`. `succ n`: `rw [Finset.sum_range_succ', theta_zero,
-- Nat.add_sub_cancel]`; `theta α (j + 1) ≤ theta α n` for `j ∈ range n` by `theta_mono hα`
-- (`Finset.mem_range`, `omega`), so `Finset.sum_le_card_nsmul` (with `Finset.card_range`,
-- `smul_eq_mul`) bounds the sum by `n * theta α n`; finish with `omega`.
@[blueprint "aux:spars-sum-theta-le"
  (statement := /-- If $\alpha\ge1$ then
    $\sum_{j=0}^{k-1}\theta_j\le 2+(k-1)\theta_{k-1}$. -/)]
lemma sum_theta_le {α : ℕ} (hα : 1 ≤ α) (k : ℕ) :
    ∑ j ∈ range k, theta α j ≤ 2 + (k - 1) * theta α (k - 1) := by
  cases k with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', theta_zero, Nat.add_sub_cancel]
    have hle : ∑ j ∈ range n, theta α (j + 1) ≤ n * theta α n := by
      calc ∑ j ∈ range n, theta α (j + 1)
          ≤ ∑ _j ∈ range n, theta α n := by
            apply sum_le_sum
            intro j hj
            have hj' : j < n := Finset.mem_range.1 hj
            exact theta_mono hα (by omega) (by omega)
        _ = n * theta α n := by rw [sum_const, card_range, smul_eq_mul]
    omega

-- HINT: `rw [theta_of_pos α (by omega), beta_eq]`; `have h1 : k - 1 - 1 = k - 2 := by omega`;
-- name the exponent: `obtain ⟨e, he⟩ : ∃ e, 2 ^ (k - 2) = e + 1 :=
-- ⟨2 ^ (k - 2) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩`; then
-- `rw [h1, he, Nat.add_sub_cancel, mul_pow, pow_succ]` and `ring`.
@[blueprint "aux:spars-theta-pred-eq"
  (statement := /-- For $k\ge2$ and $p=2^{k-2}$:
    $\theta_{k-1}=\alpha(4\alpha)^{p-1}=4^{p-1}\alpha^{p}$. -/)]
lemma theta_pred_eq (α : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    theta α (k - 1) = 4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2) := by
  rw [theta_of_pos α (by omega), beta_eq]
  have h1 : k - 1 - 1 = k - 2 := by omega
  obtain ⟨e, he⟩ : ∃ e, 2 ^ (k - 2) = e + 1 :=
    ⟨2 ^ (k - 2) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [h1, he, Nat.add_sub_cancel, mul_pow, pow_succ]
  ring

@[blueprint "aux:spars-card-le-of-isleaf"
  (statement := /-- \emph{(Q3, size.)} Let $k\ge2$, $\alpha\ge2$. A leaf $\mathcal G$ without
    the empty clause and with clauses of size at most $k$ has at most
    $u\sum_{j=1}^{k}\theta_{j-1}\le u\bigl(2+(k-1)4^{p-1}\alpha^p\bigr)$ clauses. -/)]
theorem card_le_of_isLeaf (hk : 2 ≤ k) (hα : 2 ≤ α) (hG : IsLeaf k α G) (h0 : ∅ ∉ G)
    (hw : ∀ C ∈ G, C.card ≤ k) : G.card ≤ leafBound k α (Fintype.card L) := by
  have h1 : ∀ j ∈ range k, (slice G (j + 1)).card ≤ Fintype.card L * theta α j := fun j hj =>
    card_slice_le_of_isLeaf hα hG (Nat.succ_le_succ (Nat.zero_le j))
      (Nat.succ_le_of_lt (mem_range.1 hj))
  calc G.card = ∑ j ∈ range (k + 1), (slice G j).card := card_eq_sum_slice hw
    _ = ∑ j ∈ range k, (slice G (j + 1)).card + (slice G 0).card := sum_range_succ' _ _
    _ = ∑ j ∈ range k, (slice G (j + 1)).card := by
        rw [slice_zero_eq_empty h0, card_empty, add_zero]
    _ ≤ ∑ j ∈ range k, Fintype.card L * theta α j := sum_le_sum h1
    _ = Fintype.card L * ∑ j ∈ range k, theta α j := (mul_sum _ _ _).symm
    _ ≤ Fintype.card L * (2 + (k - 1) * theta α (k - 1)) :=
        Nat.mul_le_mul_left _ (sum_theta_le (by omega) k)
    _ = leafBound k α (Fintype.card L) := by rw [theta_pred_eq α hk, leafBound]

end Leaf

/-! ## Following a branch word -/

section Tree

variable {L : Type*} [Fintype L] [LinearOrder L]
variable {k α : ℕ} {G G' : Finset (Finset L)} {j i : ℕ} {H : Finset L}

@[blueprint "aux:spars-run-nil"
  (statement := /-- The empty word stays at the node. -/)]
lemma run_nil (k α : ℕ) (G : Finset (Finset L)) : run k α G [] = some G :=
  rfl

@[blueprint "aux:spars-run-cons"
  (statement := /-- If $(j,i,H)$ is the first flower of $\mathcal G$, the word $b\,w$ leads
    from $\mathcal G$ to where $w$ leads from the child in direction $b$. -/)]
lemma run_cons_of_firstFlower (h : firstFlower k α G = some (j, i, H)) (b : Bool)
    (w : List Bool) : run k α G (b :: w) = run k α (branch G j H b) w := by
  simp [run, child, h]

@[blueprint "aux:spars-run-cons-eq-some"
  (statement := /-- If the word $b\,w$ can be followed from $\mathcal G$, then $\mathcal G$ has
    a first flower $(j,i,H)$ and $w$ can be followed from the child in direction $b$. -/)]
lemma run_cons_eq_some {b : Bool} {w : List Bool} (h : run k α G (b :: w) = some G') :
    ∃ j i H, firstFlower k α G = some (j, i, H) ∧ run k α (branch G j H b) w = some G' := by
  cases hfl : firstFlower k α G with
  | none => simp [run, child, hfl] at h
  | some fl =>
    obtain ⟨j, i, H⟩ := fl
    exact ⟨j, i, H, rfl, by rwa [run_cons_of_firstFlower hfl] at h⟩

@[blueprint "aux:spars-run-cons-of-isleaf"
  (statement := /-- No nonempty word can be followed from a leaf. -/)]
lemma run_cons_of_isLeaf (h : IsLeaf k α G) (b : Bool) (w : List Bool) :
    run k α G (b :: w) = none := by
  simp [run, child, firstFlower_eq_none_iff.2 h]

-- HINT: induction on `w` generalizing `G`. `nil`: `rfl` (or `simp [run]`). `cons b w ih`:
-- `simp only [List.cons_append, run, Option.bind_assoc]`, then
-- `cases child k α G b <;> simp [ih]` (or `congr 1; funext G'; exact ih G'`).
@[blueprint "aux:spars-run-append"
  (statement := /-- Following $w\,v$ is following $w$ and then $v$. -/)]
lemma run_append (k α : ℕ) (G : Finset (Finset L)) (w v : List Bool) :
    run k α G (w ++ v) = (run k α G w).bind fun G' => run k α G' v := by
  induction w generalizing G with
  | nil => rfl
  | cons b w ih =>
    simp only [List.cons_append, run, Option.bind_assoc]
    cases h : child k α G b with
    | none => simp
    | some G' => simp [ih G']

@[blueprint "aux:spars-reduced-of-run"
  (statement := /-- Every node below an antichain is an antichain. -/)]
theorem reduced_of_run (hG : Reduced G) {w : List Bool} (h : run k α G w = some G') :
    Reduced G' := by
  induction w generalizing G with
  | nil =>
    rw [run_nil, Option.some.injEq] at h
    subst h
    exact hG
  | cons b w ih =>
    obtain ⟨j, i, H, -, hrun⟩ := run_cons_eq_some h
    exact ih (G := branch G j H b) (reduced_minimal _) hrun

@[blueprint "aux:spars-sat-of-run"
  (statement := /-- \emph{(Q2.)} Each child implies its parent: an assignment satisfying a
    node below $\mathcal G$ satisfies $\mathcal G$. -/)]
theorem sat_of_run {σ : L → Prop} {w : List Bool} (h : run k α G w = some G')
    (hs : Sat σ G') : Sat σ G := by
  induction w generalizing G with
  | nil =>
    rw [run_nil, Option.some.injEq] at h
    subst h
    exact hs
  | cons b w ih =>
    obtain ⟨j, i, H, -, hrun⟩ := run_cons_eq_some h
    have h1 : Sat σ (branch G j H b) := ih hrun
    rw [branch, sat_minimal, sat_union] at h1
    exact h1.1

@[blueprint "aux:spars-width-of-run"
  (statement := /-- If the clauses of $\mathcal G$ are nonempty and of size at most $k$, so
    are the clauses of every node below $\mathcal G$ (added sets have size between $1$ and
    $k-1$). -/)]
theorem width_of_run {w : List Bool} (h : run k α G w = some G')
    (hG : ∀ C ∈ G, 1 ≤ C.card ∧ C.card ≤ k) : ∀ C ∈ G', 1 ≤ C.card ∧ C.card ≤ k := by
  induction w generalizing G with
  | nil =>
    rw [run_nil, Option.some.injEq] at h
    subst h
    exact hG
  | cons b w ih =>
    obtain ⟨j, i, H, hfl, hrun⟩ := run_cons_eq_some h
    obtain ⟨hjk, hf, -, -⟩ := firstFlower_spec hfl
    refine ih hrun ?_
    intro C hC
    rcases mem_union.1 (minimal_subset (G ∪ added G j H b) hC) with hC' | hC'
    · exact hG C hC'
    · rw [added_card hf b C hC']
      have h1 := stepSize_pos hf b
      have h2 := stepSize_lt hf b
      omega

/-! ## Termination and coverage -/

@[blueprint "aux:spars-exists-leaf"
  (statement := /-- \emph{(Q1, Q2: termination and coverage.)} Let $\alpha\ge1$. Below every
    antichain $\mathcal G$ there is a leaf $\mathcal G'$ of the tree, and for a given
    assignment $\sigma$ the leaf can be chosen such that $\sigma\models\mathcal G$ implies
    $\sigma\models\mathcal G'$. -/)]
theorem exists_leaf (hα : 1 ≤ α) (σ : L → Prop) :
    ∀ (n : ℕ) (G : Finset (Finset L)), slack G = n → Reduced G →
      ∃ w G', run k α G w = some G' ∧ IsLeaf k α G' ∧ (Sat σ G → Sat σ G') := by
  intro n
  /-- Step 1: induction on the termination measure (the slack). -/
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn hG
    cases hfl : firstFlower k α G with
    | none =>
      /-- Step 2: no flower: the node is a leaf. -/
      exact ⟨[], G, rfl, firstFlower_eq_none_iff.1 hfl, id⟩
    | some fl =>
      obtain ⟨j, i, H⟩ := fl
      have hf := (firstFlower_spec hfl).2.1
      /-- Step 3: both children have smaller slack; the induction hypothesis gives a leaf
      below each of them. -/
      have key : ∀ b, ∃ w G', run k α G w = some G' ∧ IsLeaf k α G' ∧
          (Sat σ (branch G j H b) → Sat σ G') := by
        intro b
        have hlt : slack (branch G j H b) < n := by
          rw [← hn]
          exact slack_branch_lt hα hG hf b
        obtain ⟨w, G', hrun, hleaf, hsat⟩ :=
          ih (slack (branch G j H b)) hlt (branch G j H b) rfl (reduced_minimal _)
        exact ⟨b :: w, G', by rw [run_cons_of_firstFlower hfl]; exact hrun, hleaf, hsat⟩
      /-- Step 4: a model of the node is a model of one of the children; follow that child. -/
      by_cases hs : Sat σ G
      · rcases (sat_branch_iff σ G j H).1 hs with h' | h'
        · obtain ⟨w, G', h1, h2, h3⟩ := key false
          exact ⟨w, G', h1, h2, fun _ => h3 h'⟩
        · obtain ⟨w, G', h1, h2, h3⟩ := key true
          exact ⟨w, G', h1, h2, fun _ => h3 h'⟩
      · obtain ⟨w, G', h1, h2, -⟩ := key false
        exact ⟨w, G', h1, h2, fun h => absurd h hs⟩

@[blueprint "aux:spars-exists-leaf-path"
  (statement := /-- \emph{(Termination.)} For $\alpha\ge1$ the tree $\mathcal T(F,\alpha)$
    has a leaf. -/)]
theorem exists_isLeafPath (hα : 1 ≤ α) (F : Finset (Finset L)) :
    ∃ w G, IsLeafPath k α F w G := by
  obtain ⟨w, G, hrun, hleaf, -⟩ :=
    exists_leaf (k := k) hα (fun _ => True) _ (minimal F) rfl (reduced_minimal F)
  exact ⟨w, G, And.intro hrun hleaf⟩

@[blueprint "lem:quantipz-cover"
  (statement := /-- \emph{(Coverage; Q2.)} Let $\alpha\ge1$ and let $F$ be any formula. For
    every assignment $\sigma$ (any predicate on literals): $\sigma\models F$ if and only if
    $\sigma$ satisfies some leaf of the branching tree $\mathcal T(F,\alpha)$. In particular all
    leaves of an unsatisfiable $F$ are unsatisfiable. -/)]
theorem sat_iff_exists_leaf (hα : 1 ≤ α) (F : Finset (Finset L)) (σ : L → Prop) :
    Sat σ F ↔ ∃ G ∈ leaves k α F, Sat σ G := by
  constructor
  · intro hs
    /-- Step 1: follow $\sigma$ down the tree from the root $\min F$. -/
    obtain ⟨w, G, hrun, hleaf, hsat⟩ :=
      exists_leaf (k := k) hα σ _ (minimal F) rfl (reduced_minimal F)
    exact ⟨G, Exists.intro w (And.intro hrun hleaf), hsat ((sat_minimal σ F).2 hs)⟩
  · /-- Step 2: every node implies its ancestors. -/
    rintro ⟨G, ⟨w, hrun, -⟩, hs⟩
    exact (sat_minimal σ F).1 (sat_of_run hrun hs)

/-! ## Leaf sparsity along the tree -/

@[blueprint "lem:quantipz-sparse"
  (statement := /-- \emph{(Leaf sparsity; Q3.)} Let $k\ge2$, $\alpha\ge2$, $p=2^{k-2}$, and
    let $F$ be a formula without the empty clause whose clauses have size at most $k$, over
    $u$ literals. In every leaf $\mathcal G$ of $\mathcal T(F,\alpha)$, every literal lies in
    fewer than $\theta_{j-1}$ clauses of size $j$ ($1\le j\le k$), and $\mathcal G$ has at most
    $u\bigl(2+(k-1)4^{p-1}\alpha^{p}\bigr)$ clauses. -/)]
theorem leaf_sparse (hk : 2 ≤ k) (hα : 2 ≤ α) (F : Finset (Finset L)) (h0 : ∅ ∉ F)
    (hw : ∀ C ∈ F, C.card ≤ k) {G : Finset (Finset L)} (hG : G ∈ leaves k α F) :
    (∀ j, 1 ≤ j → j ≤ k → ∀ x, deg G j x < theta α (j - 1)) ∧
      G.card ≤ leafBound k α (Fintype.card L) := by
  obtain ⟨w, hrun, hleaf⟩ := hG
  refine ⟨fun j hj1 hjk x => leaf_deg_lt hα hleaf hj1 hjk x, ?_⟩
  /-- Step: the clauses of the leaf are nonempty and of size at most `k`. -/
  have hroot : ∀ C ∈ minimal F, 1 ≤ C.card ∧ C.card ≤ k := by
    intro C hC
    have hCF := minimal_subset F hC
    refine ⟨?_, hw C hCF⟩
    rcases Nat.eq_zero_or_pos C.card with hz | hp
    · rw [card_eq_zero] at hz
      exact absurd (hz ▸ hCF) h0
    · exact hp
  have hG' := width_of_run hrun hroot
  refine card_le_of_isLeaf hk hα hleaf ?_ (fun C hC => (hG' C hC).2)
  intro hmem
  have h1 := (hG' ∅ hmem).1
  rw [card_empty] at h1
  omega

end Tree

/-! ## Examples (checked by `decide`) -/

section Examples

/-- The tree of the complete graph on four literals (`k = 2`, `α = 2`) has exactly the three
leaves `00`, `01`, `1` (the same tree as the reference script computes). -/
example : IsLeafPath 2 2 (univ.powersetCard 2 : Finset (Finset (Fin 4))) [false, false]
      {{0}, {1}, {2, 3}} ∧
    IsLeafPath 2 2 (univ.powersetCard 2 : Finset (Finset (Fin 4))) [false, true]
      {{0}, {2}, {3}} ∧
    IsLeafPath 2 2 (univ.powersetCard 2 : Finset (Finset (Fin 4))) [true]
      {{1}, {2}, {3}} := by decide

/-- A word that leaves the tree. -/
example : run 2 2 (univ.powersetCard 2 : Finset (Finset (Fin 4))) [true, false] = none := by
  decide

/-- Coverage on this example, for all `2 ^ 4` assignments of the four literals. -/
example : ∀ σ : Fin 4 → Bool,
    Sat (fun l => σ l = true) (univ.powersetCard 2 : Finset (Finset (Fin 4))) ↔
      (Sat (fun l => σ l = true) ({{0}, {1}, {2, 3}} : Finset (Finset (Fin 4))) ∨
        Sat (fun l => σ l = true) ({{0}, {2}, {3}} : Finset (Finset (Fin 4))) ∨
        Sat (fun l => σ l = true) ({{1}, {2}, {3}} : Finset (Finset (Fin 4)))) := by decide

/-- Leaf sparsity on this example: degrees below `θ_0 = 2` and `θ_1 = 2`. -/
example : ∀ x : Fin 4, deg ({{0}, {1}, {2, 3}} : Finset (Finset (Fin 4))) 1 x < theta 2 0 ∧
    deg ({{0}, {1}, {2, 3}} : Finset (Finset (Fin 4))) 2 x < theta 2 1 := by decide

/-- Width three: the tree of the four triangles on four literals (`k = 3`, `α = 2`). -/
example : IsLeafPath 3 2 (univ.powersetCard 3 : Finset (Finset (Fin 4))) [false, false]
      {{0, 1}, {2, 3}} ∧
    IsLeafPath 3 2 (univ.powersetCard 3 : Finset (Finset (Fin 4))) [false, true]
      {{0}, {1}} ∧
    IsLeafPath 3 2 (univ.powersetCard 3 : Finset (Finset (Fin 4))) [true]
      {{2}, {3}} := by decide

end Examples

end TC0SubExp.Sparsification
