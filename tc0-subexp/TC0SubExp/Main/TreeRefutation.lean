import TC0SubExp.Main.TreeRefutationDefs
import TC0SubExp.Sparsification.Bounds
import TC0SubExp.Proof.Branch

/-!
# From refutations of the leaves of the sparsification tree to a refutation of the CNF

The proof-complexity content of Lemma `lem:quantipz` (Appendix B): "all branches and
simplifications admit the fixed-depth local deductions of Lemma `lem:branch`", hence refutations
of the leaves of the branching tree give a refutation of the input, with one additive
polynomial overhead per internal node and no new depth.

Theorem module on the definitions of `TC0SubExp.Main.TreeRefutationDefs`,
`TC0SubExp.Sparsification.Defs` and `TC0SubExp.Defs.PTK`.

## Statements

Let `e` map the literals of the tree to the literals of a CNF on `n` variables, `k` the width
bound, `α ≥ 1` the flower threshold and `M` a bound on the number of clauses of every node.

* `derives_node_of_leaves` (the induction over the tree, in antecedent form): if for every leaf
  `G'` below a node `G` the sequent `⋁C (C ∈ G') ⟹` has a derivation of size `c G'`, then the
  set `W` of the leaf words below `G` is finite and `⋁C (C ∈ G) ⟹` has a derivation `s` of the
  same depth with `s + P_node ≤ ∑_{w ∈ W} c(leaf at w) + |W| · P_node`: one application of
  `PTK.Derives.branch_node` per internal node, and a tree with `|W|` leaves in which every
  internal node has two children has `|W| - 1` internal nodes.
* `exists_refutation_of_leaf_derivations`: let `F₀` be a CNF and `F` a formula of the tree all
  of whose clauses have at most `k` literals and are weakenings of clauses of `F₀`, and
  `M ≥ 2^k |F|`. If for every leaf `G` of `T(F, α)` the sequent `⋁C (C ∈ G) ⟹` has a derivation
  of depth `≤ d` (`d ≥ 2`) and size `≤ c G` from the clause sequents of `F₀`, then `F₀` has a
  PTK refutation of depth `≤ d` and size `≤ ∑_{leaves} c(leaf) + (#leaves - 1) · P_node +
  P_root`: purely additive.
* `exists_refutation_of_leaves` (**`lem:quantipz-refutation`**): let `F₀` be a CNF and `F` a
  formula of the tree all of whose clauses have at most `k` literals and are weakenings of
  clauses of `F₀`. If every leaf `G` of `T(F, α)` has a PTK refutation of depth `≤ d` and size
  `≤ s G`, then `F₀` has a PTK refutation of depth `≤ max d 2` and size at most
  `∑_{leaves} s(leaf) · P_leaf + (#leaves - 1) · P_node + P_root`, with the explicit polynomials
  `P_leaf = 6((2k+1)M+1)²`, `P_node = 8((2k+1)(2M+1)+2)³`, `P_root = M(2w+1+6((2k+1)M+1))`,
  where `M ≥ 2^k |F|` and `w` is the width of `F₀`. The leaves are counted as leaves of the tree
  (branch words): the same formula at two leaves is counted twice.
* `exists_refutation_of_leaves_uniform`, `exists_refutation_of_leaves_closed`: if all leaves
  have refutations of size `≤ S`: size `≤ N · S · P_leaf + (N - 1) · P_node + P_root
  ≤ N · (S · P_leaf + P_node + P_root)`, `N` the number of leaves; the tree is finite.
* `exists_refutation_of_leaves_cnf`: the same for `F = famOfCNF e F₀`, the set system of a CNF
  of width `≤ k`, with any `M ≥ 2^k · (number of clauses of F₀)`; the number of leaves is then
  bounded by `card_leafWords_le` and its closed forms (`exists_refutation_of_leaves_count`).
* `PTK.Refutation.exists_of_subset`: a refutation of a CNF refutes every CNF that contains its
  clauses (it belongs in `TC0SubExp.Proof.Soundness`).
* What the next step needs about the leaves: `card_eq_two_mul` (`2n` literals),
  `not_satisfiable_nodeCNF_of_mem_leaves` (the leaves of an unsatisfiable CNF are
  unsatisfiable), `nodeCNF_bounds_of_mem_leaves` (a leaf has width `≤ k`, at most
  `leafBound k α (2n)` clauses and at most `k` times as many literal occurrences),
  `nodeCNF_bounds_of_run` (the same with `2^k |F₀|` for every node, without `k ≥ 2`,
  `α ≥ 2`).

## Remarks

* The conversion of a leaf refutation (clauses as hypothesis sequents) into the antecedent form
  of `lem:branch` is multiplicative (`PTK.Refutation.derives_formulas`): this is the factor
  `P_leaf`, paid once per leaf. The overhead of the internal nodes is additive.
* The bound `M` on the size of the nodes is `2^k |F|`, because every clause of every node is a
  subset of a clause of `F` (`subset_of_run`). It does not depend on `α`.
* Nothing is assumed about `k` and about the order of the literals; `α ≥ 1` is needed for the
  termination of the tree.
-/

namespace TC0SubExp.Sparsification

open Finset Formula

/-! ## Clauses and nodes as lists -/

section Translate

variable {n : ℕ} {L : Type*} {e : L → Lit n} {k : ℕ}

@[blueprint "aux:treeref-length-clause-of"
  (statement := /-- The clause of a finite set $C$ of literals has $|C|$ entries. -/)]
lemma length_clauseOf (e : L → Lit n) (C : Finset L) : (clauseOf e C).length = C.card := by
  rw [clauseOf, List.length_map, Finset.length_toList]

@[blueprint "aux:treeref-mem-clause-of"
  (statement := /-- The entries of the clause of $C$ are the $e(x)$, $x\in C$. -/)]
lemma mem_clauseOf {C : Finset L} {l : Lit n} : l ∈ clauseOf e C ↔ ∃ x ∈ C, e x = l := by
  simp [clauseOf]

@[blueprint "aux:treeref-mem-node-cnf"
  (statement := /-- The clauses of the CNF of a node $\mathcal G$ are the clauses of the
    members of $\mathcal G$. -/)]
lemma mem_nodeCNF {G : Finset (Finset L)} {D : Clause n} :
    D ∈ nodeCNF e G ↔ ∃ C ∈ G, clauseOf e C = D := by
  simp [nodeCNF]

@[blueprint "aux:treeref-length-node-cnf"
  (statement := /-- The CNF of a node $\mathcal G$ has $|\mathcal G|$ clauses. -/)]
lemma length_nodeCNF (e : L → Lit n) (G : Finset (Finset L)) :
    (nodeCNF e G).length = G.card := by
  rw [nodeCNF, List.length_map, Finset.length_toList]

@[blueprint "aux:treeref-mem-formulas-node-cnf"
  (statement := /-- The clause formulas of the CNF of a node $\mathcal G$ are the
    disjunctions $\bigvee C$, $C\in\mathcal G$. -/)]
lemma mem_formulas_nodeCNF {G : Finset (Finset L)} {A : Formula (Fin n)} :
    A ∈ (nodeCNF e G).formulas ↔ ∃ C ∈ G, Formula.clause (clauseOf e C) = A := by
  simp [CNF.formulas, nodeCNF]

@[blueprint "aux:treeref-width-node-cnf"
  (statement := /-- If all members of $\mathcal G$ have at most $k$ elements, the CNF of
    $\mathcal G$ has width at most $k$. -/)]
lemma width_nodeCNF_le {G : Finset (Finset L)} (h : ∀ C ∈ G, C.card ≤ k) :
    (nodeCNF e G).width ≤ k := by
  rw [CNF.width_le_iff]
  intro D hD
  obtain ⟨C, hC, rfl⟩ := mem_nodeCNF.1 hD
  rw [length_clauseOf]
  exact h C hC

@[blueprint "aux:treeref-size-formulas-node-cnf"
  (statement := /-- If all members of $\mathcal G$ have at most $k$ elements, the clause
    formulas of the CNF of $\mathcal G$ have total size at most $|\mathcal G|\,(2k+1)$. -/)]
lemma sizeList_formulas_nodeCNF_le {G : Finset (Finset L)} (h : ∀ C ∈ G, C.card ≤ k) :
    sizeList (nodeCNF e G).formulas ≤ G.card * (2 * k + 1) := by
  have h1 := sizeList_map_clause_le (Ps := nodeCNF e G) (k := k)
    ((CNF.width_le_iff _ _).1 (width_nodeCNF_le h))
  rw [length_nodeCNF] at h1
  exact h1

@[blueprint "aux:treeref-clause-of-subset-append"
  (statement := /-- Every literal of the clause of $C$ occurs in the clause of $H$ or in the
    clause of the petal $C\setminus H$. -/)]
lemma clauseOf_subset_append [DecidableEq L] (e : L → Lit n) (C H : Finset L) :
    clauseOf e C ⊆ clauseOf e H ++ clauseOf e (C \ H) := by
  intro l hl
  obtain ⟨x, hx, rfl⟩ := mem_clauseOf.1 hl
  rw [List.mem_append]
  by_cases hxH : x ∈ H
  · exact Or.inl (mem_clauseOf.2 ⟨x, hxH, rfl⟩)
  · exact Or.inr (mem_clauseOf.2 ⟨x, Finset.mem_sdiff.2 ⟨hx, hxH⟩, rfl⟩)

end Translate

/-! ## Refutations and the order of the clauses -/

@[blueprint "aux:treeref-refutation-of-subset"
  (statement := /-- If every clause of the CNF $F$ is a clause of the CNF $F'$, a PTK
    refutation of $F$ is a PTK refutation of $F'$ (the same lines). In particular a refutation
    does not depend on the order and the multiplicities of the clauses. -/)]
theorem _root_.TC0SubExp.PTK.Refutation.exists_of_subset {n : ℕ} {F F' : CNF n} (h : F ⊆ F')
    (π : PTK.Refutation F) :
    ∃ π' : PTK.Refutation F', π'.depth = π.depth ∧ π'.size = π.size := by
  have hsub : F.hyps ⊆ F'.hyps := by
    intro S hS
    obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hS
    exact CNF.mem_hyps_iff.2 ⟨C, h hC, rfl⟩
  exact ⟨⟨π.lines, π.isDerivation.mono hsub, π.last_empty⟩, rfl, rfl⟩

/-! ## The size of the nodes -/

section Nodes

@[blueprint "aux:treeref-card-le-node-bound"
  (statement := /-- If every member of $\mathcal G$ is a subset of a member of $F$ and the
    members of $F$ have at most $k$ elements, then $|\mathcal G|\le2^k|F|$. -/)]
theorem card_le_nodeBound {L : Type*} {F G : Finset (Finset L)} {k : ℕ}
    (hsub : ∀ C ∈ G, ∃ D ∈ F, C ⊆ D) (hw : ∀ D ∈ F, D.card ≤ k) :
    G.card ≤ nodeBound k F.card := by
  classical
  have h1 : G ⊆ F.biUnion Finset.powerset := by
    intro C hC
    obtain ⟨D, hD, hCD⟩ := hsub C hC
    exact Finset.mem_biUnion.2 ⟨D, hD, Finset.mem_powerset.2 hCD⟩
  calc G.card ≤ (F.biUnion Finset.powerset).card := Finset.card_le_card h1
    _ ≤ ∑ D ∈ F, D.powerset.card := Finset.card_biUnion_le
    _ ≤ ∑ _D ∈ F, 2 ^ k := Finset.sum_le_sum fun D hD => by
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right (by norm_num) (hw D hD)
    _ = nodeBound k F.card := by rw [Finset.sum_const, smul_eq_mul, nodeBound, Nat.mul_comm]

variable {L : Type*} [Fintype L] [LinearOrder L]
variable {k α : ℕ} {G G' : Finset (Finset L)} {j i : ℕ} {H : Finset L}

@[blueprint "aux:treeref-superset-of-mem-branch"
  (statement := /-- Let $\alpha\ge1$. Every clause of a child of $\mathcal G$ (branching on a
    flower) is a subset of a clause of $\mathcal G$: it is a clause of $\mathcal G$, the
    heart, or a petal. -/)]
lemma exists_superset_of_mem_branch (hα : 1 ≤ α) (hf : IsFlower α G j i H) (b : Bool) :
    ∀ C ∈ branch G j H b, ∃ D ∈ G, C ⊆ D := by
  intro C hC
  rcases Finset.mem_union.1 (minimal_subset (G ∪ added G j H b) hC) with hCG | hCa
  · exact ⟨C, hCG, Finset.Subset.refl C⟩
  · cases b with
    | false =>
      rw [added_false, Finset.mem_singleton] at hCa
      obtain ⟨C₀, hC₀⟩ := fam_nonempty_of_isFlower hα hf
      obtain ⟨hC₀G, -, hsub⟩ := mem_fam.1 hC₀
      exact ⟨C₀, hC₀G, hCa ▸ hsub⟩
    | true =>
      rw [added_true] at hCa
      obtain ⟨C₀, hC₀, hlt⟩ := exists_ssubset_of_mem_petals (heart_nonempty_of_isFlower hf) hCa
      exact ⟨C₀, hC₀, hlt.subset⟩

@[blueprint "aux:treeref-subset-of-run"
  (statement := /-- Let $\alpha\ge1$. Every clause of a node below $\mathcal G$ is a subset of
    a clause of $\mathcal G$. -/)]
theorem subset_of_run (hα : 1 ≤ α) {w : List Bool} (h : run k α G w = some G') :
    ∀ C ∈ G', ∃ D ∈ G, C ⊆ D := by
  induction w generalizing G with
  | nil =>
    rw [run_nil, Option.some.injEq] at h
    subst h
    exact fun C hC => ⟨C, hC, Finset.Subset.refl C⟩
  | cons b w ih =>
    obtain ⟨j, i, H, hfl, hrun⟩ := run_cons_eq_some h
    intro C hC
    obtain ⟨D, hD, hCD⟩ := ih hrun C hC
    obtain ⟨D', hD', hDD'⟩ :=
      exists_superset_of_mem_branch hα (firstFlower_spec hfl).2.1 b D hD
    exact ⟨D', hD', hCD.trans hDD'⟩

@[blueprint "aux:treeref-node-bounds"
  (statement := /-- Let $\alpha\ge1$ and let the clauses of $F$ have at most $k$ literals.
    Every node of the tree $\mathcal T(F,\alpha)$ has at most $2^k|F|$ clauses, each with at
    most $k$ literals. -/)]
theorem node_bounds (hα : 1 ≤ α) {F : Finset (Finset L)} (hw : ∀ C ∈ F, C.card ≤ k)
    {w : List Bool} (h : run k α (minimal F) w = some G) :
    G.card ≤ nodeBound k F.card ∧ ∀ C ∈ G, C.card ≤ k := by
  have hsub : ∀ C ∈ G, ∃ D ∈ F, C ⊆ D := by
    intro C hC
    obtain ⟨D, hD, hCD⟩ := subset_of_run hα h C hC
    exact ⟨D, minimal_subset F hD, hCD⟩
  refine ⟨card_le_nodeBound hsub hw, fun C hC => ?_⟩
  obtain ⟨D, hD, hCD⟩ := hsub C hC
  exact (Finset.card_le_card hCD).trans (hw D hD)

end Nodes

/-! ## Arithmetic of the overheads -/

@[blueprint "aux:treeref-branch-overhead"
  (statement := /-- If $\gamma\le g(2k+1)$, $g\le M$ and $t\le M$, then
    $8(\gamma+(2k+1)(t+1)+2)^3\le P_{\rm node}(k,M)$: the overhead of the local branching lemma
    at a node with $g$ clauses, of total size $\gamma$, and a flower with $t$ petals. -/)]
lemma branch_overhead_le {k M g t γ : ℕ} (hγ : γ ≤ g * (2 * k + 1)) (hg : g ≤ M) (ht : t ≤ M) :
    8 * (γ + (2 * k + 1) * (t + 1) + 2) ^ 3 ≤ nodeCost k M := by
  unfold nodeCost
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 3)
  have h1 : g * (2 * k + 1) ≤ M * (2 * k + 1) := Nat.mul_le_mul_right _ hg
  have h2 : (2 * k + 1) * (t + 1) ≤ (2 * k + 1) * (M + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ ht)
  linarith

@[blueprint "aux:treeref-leaf-overhead"
  (statement := /-- If $\gamma\le g(2k+1)$ and $g\le M$, then
    $6(\gamma+1)^2\le P_{\rm leaf}(k,M)$. -/)]
lemma leaf_overhead_le {k M g γ : ℕ} (hγ : γ ≤ g * (2 * k + 1)) (hg : g ≤ M) :
    6 * (γ + 1) ^ 2 ≤ leafFactor k M := by
  unfold leafFactor
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)
  have h1 : g * (2 * k + 1) ≤ M * (2 * k + 1) := Nat.mul_le_mul_right _ hg
  linarith

@[blueprint "aux:treeref-root-overhead"
  (statement := /-- If $\gamma\le g(2k+1)$ and $g\le M$, then
    $g\,(2w+1+6(\gamma+1))\le P_{\rm root}(k,M,w)$. -/)]
lemma root_overhead_le {k M g γ : ℕ} (w : ℕ) (hγ : γ ≤ g * (2 * k + 1)) (hg : g ≤ M) :
    g * (2 * w + 1 + 6 * (γ + 1)) ≤ rootCost k M w := by
  unfold rootCost
  refine Nat.mul_le_mul hg ?_
  have h1 : g * (2 * k + 1) ≤ M * (2 * k + 1) := Nat.mul_le_mul_right _ hg
  linarith

@[blueprint "aux:treeref-node-cost-pos"
  (statement := /-- $P_{\rm node}(k,M)>0$. -/)]
lemma nodeCost_pos (k M : ℕ) : 0 < nodeCost k M := by
  unfold nodeCost
  positivity

/-! ## Sets of branch words -/

@[blueprint "aux:treeref-sum-image-cons"
  (statement := /-- For finite sets $W_0,W_1$ of words and a function $f$ on words, the sum of
    $f$ over $\{0w:w\in W_0\}\cup\{1w:w\in W_1\}$ is
    $\sum_{w\in W_0}f(0w)+\sum_{w\in W_1}f(1w)$. -/)]
lemma sum_image_cons_union (W₀ W₁ : Finset (List Bool)) (f : List Bool → ℕ) :
    ∑ w ∈ W₀.image (List.cons false) ∪ W₁.image (List.cons true), f w =
      ∑ w ∈ W₀, f (false :: w) + ∑ w ∈ W₁, f (true :: w) := by
  have hdisj : Disjoint (W₀.image (List.cons false)) (W₁.image (List.cons true)) := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    obtain ⟨w₀, -, rfl⟩ := Finset.mem_image.1 h0
    obtain ⟨w₁, -, h⟩ := Finset.mem_image.1 h1
    simp at h
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => List.cons_injective h),
    Finset.sum_image (fun _ _ _ _ h => List.cons_injective h)]

@[blueprint "aux:treeref-card-image-cons"
  (statement := /-- $|\{0w:w\in W_0\}\cup\{1w:w\in W_1\}|=|W_0|+|W_1|$. -/)]
lemma card_image_cons_union (W₀ W₁ : Finset (List Bool)) :
    (W₀.image (List.cons false) ∪ W₁.image (List.cons true)).card = W₀.card + W₁.card := by
  simpa using sum_image_cons_union W₀ W₁ (fun _ => 1)

/-! ## The induction over the tree -/

section Induction

variable {n : ℕ} {L : Type*} [Fintype L] [LinearOrder L]

@[blueprint "aux:treeref-node-at-of-run"
  (statement := /-- If the branch word $w$ leads from $\mathcal G$ to $\mathcal G'$, the node
    at $w$ below $\mathcal G$ is $\mathcal G'$. -/)]
lemma nodeAt_of_run {k α : ℕ} {G G' : Finset (Finset L)} {w : List Bool}
    (h : run k α G w = some G') : nodeAt k α G w = G' := by
  rw [nodeAt, h, Option.getD_some]

@[blueprint "lem:quantipz-refutation-node"
  (statement := /-- \emph{(Induction over the branching tree, clauses as antecedent
    formulas.)} Let $e$ map the literals of the tree to the literals of a CNF on $n$
    variables, $\alpha\ge1$, $d\ge2$, and let $\mathcal G$ be an antichain such that every node
    below $\mathcal G$ (including $\mathcal G$) has at most $M$ clauses, each with at most $k$
    literals. Write $\Gamma_{\mathcal G'}$ for the list of the clause formulas $\bigvee C$,
    $C\in\mathcal G'$. If for every leaf $\mathcal G'$ below $\mathcal G$
    \[ \mathsf{PTK}[d,\ c(\mathcal G')]\vdash_{\mathcal H}\Gamma_{\mathcal G'}\Rightarrow\ , \]
    then the set $W$ of the branch words from $\mathcal G$ to a leaf is finite and
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma_{\mathcal G}\Rightarrow$ for some $s$ with
    \[ s+P_{\rm node}(k,M)\le\sum_{w\in W}c(\mathcal G_w)+|W|\,P_{\rm node}(k,M), \]
    where $\mathcal G_w$ is the leaf at the end of $w$ and
    $P_{\rm node}(k,M)=8((2k+1)(2M+1)+2)^3$. The set of hypotheses $\mathcal H$ is
    arbitrary. -/)]
theorem derives_node_of_leaves (e : L → Lit n) {k α M d : ℕ} {hyps : Set (Sequent (Fin n))}
    (hα : 1 ≤ α) (hd : 2 ≤ d) (c : Finset (Finset L) → ℕ) :
    ∀ (m : ℕ) (G : Finset (Finset L)), slack G = m → Reduced G →
      (∀ w G', run k α G w = some G' → G'.card ≤ M ∧ ∀ C ∈ G', C.card ≤ k) →
      (∀ w G', run k α G w = some G' → IsLeaf k α G' →
        PTK.Derives hyps d (c G') ((nodeCNF e G').formulas ⟹ [])) →
      ∃ W : Finset (List Bool), (∀ w, w ∈ W ↔ ∃ G', run k α G w = some G' ∧ IsLeaf k α G') ∧
        ∃ s, s + nodeCost k M ≤ ∑ w ∈ W, c (nodeAt k α G w) + W.card * nodeCost k M ∧
          PTK.Derives hyps d s ((nodeCNF e G).formulas ⟹ []) := by
  intro m
  /-- Step 1: induction on the termination measure (the slack) of the node. -/
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm hG hnode hleaf
    cases hfl : firstFlower k α G with
    | none =>
      /-- Step 2: a node without flower is a leaf; the only leaf word is the empty word, and
      the derivation is the given one. -/
      have hGleaf : IsLeaf k α G := firstFlower_eq_none_iff.1 hfl
      refine ⟨{[]}, ?_, c G, ?_, hleaf [] G rfl hGleaf⟩
      · intro w
        rw [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨G, rfl, hGleaf⟩
        · rintro ⟨G', hrun, -⟩
          cases w with
          | nil => rfl
          | cons b w =>
            rw [run_cons_of_isLeaf hGleaf] at hrun
            exact absurd hrun (by simp)
      · simp [nodeAt, run]
    | some fl =>
      obtain ⟨j, i, H⟩ := fl
      obtain ⟨hjk, hf, -, -⟩ := firstFlower_spec hfl
      /-- Step 3: both children have smaller slack; the induction hypothesis refutes them. -/
      have key : ∀ b, ∃ W : Finset (List Bool),
          (∀ w, w ∈ W ↔ ∃ G', run k α (branch G j H b) w = some G' ∧ IsLeaf k α G') ∧
          ∃ s, s + nodeCost k M ≤
              ∑ w ∈ W, c (nodeAt k α (branch G j H b) w) + W.card * nodeCost k M ∧
            PTK.Derives hyps d s ((nodeCNF e (branch G j H b)).formulas ⟹ []) := by
        intro b
        have hlt : slack (branch G j H b) < m := by
          rw [← hm]
          exact slack_branch_lt hα hG hf b
        refine ih _ hlt (branch G j H b) rfl (reduced_minimal _) ?_ ?_
        · intro w G' hrun
          exact hnode (b :: w) G' (by rw [run_cons_of_firstFlower hfl]; exact hrun)
        · intro w G' hrun hl
          exact hleaf (b :: w) G' (by rw [run_cons_of_firstFlower hfl]; exact hrun) hl
      obtain ⟨W₀, hW₀, s₀, hs₀, h₀⟩ := key false
      obtain ⟨W₁, hW₁, s₁, hs₁, h₁⟩ := key true
      obtain ⟨hGM, hGk⟩ := hnode [] G rfl
      /-- Step 4: the hypotheses of the local branching lemma. Every petal $C\setminus H$
      comes from a clause $C\subseteq H\cup(C\setminus H)$ of the node; the clauses of the
      heart child are clauses of the node or the heart, those of the petal child are clauses of
      the node or petals (the reduction only deletes clauses). -/
      have hC : ∀ P ∈ (petals G j H).toList.map (clauseOf e), ∃ C : List (Fin n × Bool),
          Formula.clause C ∈ (nodeCNF e G).formulas ∧ C ⊆ clauseOf e H ++ P := by
        intro P hP
        obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
        rw [Finset.mem_toList, petals, Finset.mem_image] at hP'
        obtain ⟨C, hC, rfl⟩ := hP'
        exact ⟨clauseOf e C, mem_formulas_nodeCNF.2 ⟨C, (mem_fam.1 hC).1, rfl⟩,
          clauseOf_subset_append e C H⟩
      have hΓ₀ : (nodeCNF e (branch G j H false)).formulas ⊆
          Formula.clause (clauseOf e H) :: (nodeCNF e G).formulas := by
        intro A hA
        obtain ⟨C, hC, rfl⟩ := mem_formulas_nodeCNF.1 hA
        rcases Finset.mem_union.1 (minimal_subset (G ∪ added G j H false) hC) with hCG | hCH
        · exact List.mem_cons_of_mem _ (mem_formulas_nodeCNF.2 ⟨C, hCG, rfl⟩)
        · rw [added_false, Finset.mem_singleton] at hCH
          rw [hCH]
          exact List.mem_cons_self
      have hΓ₁ : (nodeCNF e (branch G j H true)).formulas ⊆
          ((petals G j H).toList.map (clauseOf e)).map Formula.clause ++
            (nodeCNF e G).formulas := by
        intro A hA
        obtain ⟨C, hC, rfl⟩ := mem_formulas_nodeCNF.1 hA
        rw [List.mem_append]
        rcases Finset.mem_union.1 (minimal_subset (G ∪ added G j H true) hC) with hCG | hCP
        · exact Or.inr (mem_formulas_nodeCNF.2 ⟨C, hCG, rfl⟩)
        · rw [added_true] at hCP
          exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 hCP)))
      have hk' : (clauseOf e H).length ≤ k := by
        rw [length_clauseOf, hf.2.2.1]
        omega
      have hPk : ∀ P ∈ (petals G j H).toList.map (clauseOf e), P.length ≤ k := by
        intro P hP
        obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
        rw [length_clauseOf, card_of_mem_petals (Finset.mem_toList.1 hP')]
        omega
      have hΓd : depthList (nodeCNF e G).formulas ≤ d :=
        (PTK.depthList_formulas_le _).trans hd
      /-- Step 5: the local branching lemma refutes the node, with an additive overhead of at
      most $P_{\rm node}(k,M)$: the node has size at most $(2k+1)M$ and the flower at most $M$
      petals. -/
      have hstep := PTK.Derives.branch_node hC h₀ hΓ₀ h₁ hΓ₁ hk' hPk hd hΓd
      have hover : 8 * (sizeList (nodeCNF e G).formulas + (2 * k + 1) *
          (((petals G j H).toList.map (clauseOf e)).length + 1) + 2) ^ 3 ≤ nodeCost k M := by
        refine branch_overhead_le (sizeList_formulas_nodeCNF_le hGk) hGM ?_
        rw [List.length_map, Finset.length_toList, card_petals]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hGM
      refine ⟨W₀.image (List.cons false) ∪ W₁.image (List.cons true), ?_, _, ?_, hstep⟩
      · /-- Step 6: the leaf words below the node are the leaf words below its two children,
        with the direction prepended. -/
        intro w
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨w₀, hw₀, rfl⟩ | ⟨w₁, hw₁, rfl⟩)
          · obtain ⟨G', hrun, hl⟩ := (hW₀ w₀).1 hw₀
            exact ⟨G', by rw [run_cons_of_firstFlower hfl]; exact hrun, hl⟩
          · obtain ⟨G', hrun, hl⟩ := (hW₁ w₁).1 hw₁
            exact ⟨G', by rw [run_cons_of_firstFlower hfl]; exact hrun, hl⟩
        · rintro ⟨G', hrun, hl⟩
          cases w with
          | nil =>
            rw [run_nil, Option.some.injEq] at hrun
            rw [hrun, firstFlower_eq_none_iff.2 hl] at hfl
            exact absurd hfl (by simp)
          | cons b w =>
            rw [run_cons_of_firstFlower hfl] at hrun
            cases b with
            | false => exact Or.inl ⟨w, (hW₀ w).2 ⟨G', hrun, hl⟩, rfl⟩
            | true => exact Or.inr ⟨w, (hW₁ w).2 ⟨G', hrun, hl⟩, rfl⟩
      · /-- Step 7: the sizes add up. -/
        have e0 : ∀ b w, nodeAt k α G (b :: w) = nodeAt k α (branch G j H b) w := fun b w => by
          simp only [nodeAt, run_cons_of_firstFlower hfl]
        rw [sum_image_cons_union, card_image_cons_union,
          Nat.add_mul W₀.card W₁.card (nodeCost k M)]
        simp only [e0]
        omega

end Induction

/-! ## From the leaves to the CNF -/

section Main

variable {n : ℕ} {L : Type*} [Fintype L] [LinearOrder L]

@[blueprint "lem:quantipz-refutation-antecedent"
  (statement := /-- \emph{(From the leaves to the CNF, leaves in antecedent form: additive
    overhead.)} Let $F_0$ be a CNF on $n$ variables, $e$ a map from the literal type of the
    branching tree to the literals of $F_0$, and $F$ a formula of the tree such that every
    clause of $F$ has at most $k$ literals and contains (after applying $e$) all literals of
    some clause of $F_0$. Let $\alpha\ge1$, $d\ge2$ and $M\ge2^k|F|$. If for every leaf
    $\mathcal G$ of the branching tree $\mathcal T(F,\alpha)$ the sequent
    $\Gamma_{\mathcal G}\Rightarrow$ (the clause formulas $\bigvee C$, $C\in\mathcal G$, in the
    antecedent) has a PTK derivation of depth at most $d$ and size at most $c(\mathcal G)$
    from the clause sequents of $F_0$, then the tree has finitely many leaves and $F_0$ has a
    PTK refutation of depth at most $d$ and size at most
    \[
      \sum_{\lambda}c(\mathcal G_\lambda)+(\#\text{leaves}-1)\,P_{\rm node}(k,M)
        +P_{\rm root}(k,M,w),
    \]
    where $\lambda$ runs over the leaves of the tree, $\mathcal G_\lambda$ is the formula at
    the leaf $\lambda$ and $w$ is the width of $F_0$. This is the form
    $\sum_\lambda s_\lambda+(\#\text{nodes})\cdot\mathrm{poly}$ of the manuscript. -/)]
theorem exists_refutation_of_leaf_derivations (e : L → Lit n) {k α M d : ℕ} (hα : 1 ≤ α)
    (hd : 2 ≤ d) {F₀ : CNF n} {F : Finset (Finset L)}
    (hF : ∀ C ∈ F, ∃ C₀ ∈ F₀, C₀ ⊆ clauseOf e C) (hw : ∀ C ∈ F, C.card ≤ k)
    (hM : nodeBound k F.card ≤ M) (c : Finset (Finset L) → ℕ)
    (hleaf : ∀ G ∈ leaves k α F,
      PTK.Derives F₀.hyps d (c G) ((nodeCNF e G).formulas ⟹ [])) :
    ∃ W : Finset (List Bool), (↑W : Set (List Bool)) = leafWords k α F ∧
      ∃ π : PTK.Refutation F₀, π.depth ≤ d ∧ π.size ≤
        ∑ w ∈ W, c (nodeAt k α (minimal F) w) +
          (W.card - 1) * nodeCost k M + rootCost k M F₀.width := by
  /-- Step 1: every node of the tree has at most $M$ clauses, each with at most $k$ literals
  (every clause of a node is a subset of a clause of $F$). -/
  have hnode : ∀ w G, run k α (minimal F) w = some G → G.card ≤ M ∧ ∀ C ∈ G, C.card ≤ k :=
    fun w G h => ⟨(node_bounds hα hw h).1.trans hM, (node_bounds hα hw h).2⟩
  /-- Step 2: the induction over the tree (one application of the local branching lemma per
  internal node) refutes the root $\min(F)$ in antecedent form. -/
  obtain ⟨W, hW, s', hs', hder⟩ := derives_node_of_leaves e hα hd c _ (minimal F) rfl
    (reduced_minimal F) hnode (fun w G hrun hGl => hleaf G ⟨w, hrun, hGl⟩)
  have hWset : (↑W : Set (List Bool)) = leafWords k α F := by
    ext w
    rw [Finset.mem_coe, hW]
    rfl
  refine ⟨W, hWset, ?_⟩
  /-- Step 3: the root. Every clause of $\min(F)$ is a clause of $F$, hence a weakening of a
  clause of $F_0$: derive the clause formulas of the root from the clause sequents of $F_0$
  and cut them. -/
  obtain ⟨hRM, hRk⟩ := hnode [] (minimal F) rfl
  have hCs : ∀ C ∈ nodeCNF e (minimal F), ∃ C₀ ∈ F₀, C₀ ⊆ C := by
    intro C hC
    obtain ⟨C', hC', rfl⟩ := mem_nodeCNF.1 hC
    exact hF C' (minimal_subset F hC')
  obtain ⟨π, hπd, hπs⟩ :=
    PTK.exists_refutation_of_clauses (Cs := nodeCNF e (minimal F)) hCs hder
  refine ⟨π, hπd, ?_⟩
  /-- Step 4: the size. The tree has at least one leaf, and one internal node fewer than
  leaves. -/
  have hsz : Sequent.size ((nodeCNF e (minimal F)).map Formula.clause ⟹ []) =
      sizeList (nodeCNF e (minimal F)).formulas + 1 := by
    simp [Sequent.size_mk, CNF.formulas]
  rw [hsz, length_nodeCNF] at hπs
  have hroot := root_overhead_le F₀.width (sizeList_formulas_nodeCNF_le (e := e) hRk) hRM
  obtain ⟨w₀, G₀, hw₀⟩ := exists_isLeafPath (k := k) hα F
  have hw₀W : w₀ ∈ W := (hW w₀).2 ⟨G₀, hw₀.1, hw₀.2⟩
  obtain ⟨c', hc⟩ : ∃ c', W.card = c' + 1 :=
    ⟨W.card - 1, (Nat.sub_add_cancel (Finset.card_pos.2 ⟨w₀, hw₀W⟩)).symm⟩
  rw [hc, Nat.add_mul, Nat.one_mul] at hs'
  rw [hc, Nat.add_sub_cancel]
  omega

@[blueprint "lem:quantipz-refutation"
  (statement := /-- \emph{(From refutations of the leaves to a refutation of the CNF; the
    proof-complexity content of Lemma `lem:quantipz`.)} Let $F_0$ be a CNF on $n$ variables,
    $e$ a map from the literal type of the branching tree to the literals of $F_0$, and $F$ a
    formula of the tree (a finite set of finite sets of literals) such that every clause of
    $F$ has at most $k$ literals and contains (after applying $e$) all literals of some clause
    of $F_0$. Let $\alpha\ge1$ and $M\ge2^k|F|$. If every leaf $\mathcal G$ of the branching
    tree $\mathcal T(F,\alpha)$, as a CNF, has a PTK refutation of depth at most $d$ and size
    at most $s(\mathcal G)$, then the tree has finitely many leaves (branch words) and $F_0$
    has a PTK refutation of depth at most $\max(d,2)$ and size at most
    \[
      \sum_{\lambda}s(\mathcal G_\lambda)\,P_{\rm leaf}(k,M)
        +(\#\text{leaves}-1)\,P_{\rm node}(k,M)+P_{\rm root}(k,M,w),
    \]
    where $\lambda$ runs over the leaves of the tree, $\mathcal G_\lambda$ is the formula at
    the leaf $\lambda$, $w$ is the width of $F_0$, and
    \[
      P_{\rm leaf}=6\bigl((2k+1)M+1\bigr)^2,\quad
      P_{\rm node}=8\bigl((2k+1)(2M+1)+2\bigr)^3,\quad
      P_{\rm root}=M\bigl(2w+1+6((2k+1)M+1)\bigr).
    \]
    The factor $P_{\rm leaf}$ is the cost of moving the clauses of a leaf from the hypothesis
    sequents to the antecedent (once per leaf); $P_{\rm node}$ is the additive overhead of the
    local branching lemma at each of the $\#\text{leaves}-1$ internal nodes; no depth is added
    beyond $2$, the depth of a clause formula. -/)]
theorem exists_refutation_of_leaves (e : L → Lit n) {k α M d : ℕ} (hα : 1 ≤ α)
    {F₀ : CNF n} {F : Finset (Finset L)} (hF : ∀ C ∈ F, ∃ C₀ ∈ F₀, C₀ ⊆ clauseOf e C)
    (hw : ∀ C ∈ F, C.card ≤ k) (hM : nodeBound k F.card ≤ M) (s : Finset (Finset L) → ℕ)
    (hleaf : ∀ G ∈ leaves k α F,
      ∃ π : PTK.Refutation (nodeCNF e G), π.depth ≤ d ∧ π.size ≤ s G) :
    ∃ W : Finset (List Bool), (↑W : Set (List Bool)) = leafWords k α F ∧
      ∃ π : PTK.Refutation F₀, π.depth ≤ max d 2 ∧ π.size ≤
        ∑ w ∈ W, s (nodeAt k α (minimal F) w) * leafFactor k M +
          (W.card - 1) * nodeCost k M + rootCost k M F₀.width := by
  /-- Step 1: the leaves in antecedent form. A leaf $\mathcal G$ has at most $M$ clauses, each
  with at most $k$ literals. Its refutation from its clause sequents becomes a derivation of
  $\Gamma_{\mathcal G}\Rightarrow$ (the clause formulas of the leaf in the antecedent) from
  any hypotheses, of depth $\max(d,2)$; its size is multiplied by $P_{\rm leaf}(k,M)$ (the
  deduction theorem, once per leaf). -/
  have hl : ∀ G ∈ leaves k α F, PTK.Derives F₀.hyps (max d 2) (s G * leafFactor k M)
      ((nodeCNF e G).formulas ⟹ []) := by
    intro G hG
    obtain ⟨π, hπd, hπs⟩ := hleaf G hG
    obtain ⟨w, hrun, -⟩ := hG
    obtain ⟨hGM, hGk⟩ := node_bounds hα hw hrun
    have h1 := π.derives_formulas (hyps := F₀.hyps) (hπd.trans (le_max_left d 2))
      (le_max_right d 2)
    exact h1.mono_bounds le_rfl (Nat.mul_le_mul hπs
      (leaf_overhead_le (sizeList_formulas_nodeCNF_le hGk) (hGM.trans hM)))
  /-- Step 2: the induction over the tree, with one application of the local branching lemma
  per internal node (additive overhead $P_{\rm node}(k,M)$, no new depth), and the cuts at the
  root (Lemma `lem:quantipz-refutation-antecedent`). -/
  exact exists_refutation_of_leaf_derivations e hα (le_max_right d 2) hF hw hM
    (fun G => s G * leafFactor k M) hl

@[blueprint "lem:quantipz-refutation-uniform"
  (statement := /-- \emph{(Uniform leaf size.)} In the situation of
    Lemma `lem:quantipz-refutation`, if every leaf has a PTK refutation of depth at most $d$
    and size at most $S$, then the tree $\mathcal T(F,\alpha)$ has finitely many leaves, say
    $N$, and $F_0$ has a PTK refutation of depth at most $\max(d,2)$ and size at most
    $N\,S\,P_{\rm leaf}(k,M)+(N-1)\,P_{\rm node}(k,M)+P_{\rm root}(k,M,w)$. -/)]
theorem exists_refutation_of_leaves_uniform (e : L → Lit n) {k α M d : ℕ} (hα : 1 ≤ α)
    {F₀ : CNF n} {F : Finset (Finset L)} (hF : ∀ C ∈ F, ∃ C₀ ∈ F₀, C₀ ⊆ clauseOf e C)
    (hw : ∀ C ∈ F, C.card ≤ k) (hM : nodeBound k F.card ≤ M) (S : ℕ)
    (hleaf : ∀ G ∈ leaves k α F,
      ∃ π : PTK.Refutation (nodeCNF e G), π.depth ≤ d ∧ π.size ≤ S) :
    (leafWords k α F).Finite ∧ ∃ π : PTK.Refutation F₀, π.depth ≤ max d 2 ∧ π.size ≤
      (leafWords k α F).ncard * (S * leafFactor k M) +
        ((leafWords k α F).ncard - 1) * nodeCost k M + rootCost k M F₀.width := by
  obtain ⟨W, hW, π, hπd, hπs⟩ := exists_refutation_of_leaves e hα hF hw hM (fun _ => S) hleaf
  have hfin : (leafWords k α F).Finite := hW ▸ W.finite_toSet
  have hcard : (leafWords k α F).ncard = W.card := by rw [← hW, Set.ncard_coe_finset]
  refine ⟨hfin, π, hπd, ?_⟩
  rw [hcard]
  rw [Finset.sum_const, smul_eq_mul] at hπs
  exact hπs

@[blueprint "lem:quantipz-refutation-closed"
  (statement := /-- \emph{(Closed form.)} In the situation of
    Lemma `lem:quantipz-refutation`, if every leaf has a PTK refutation of depth at most $d$
    and size at most $S$, then the tree $\mathcal T(F,\alpha)$ has finitely many leaves, say
    $N$, and $F_0$ has a PTK refutation of depth at most $\max(d,2)$ and size at most
    \[ N\cdot\bigl(S\,P_{\rm leaf}(k,M)+P_{\rm node}(k,M)+P_{\rm root}(k,M,w)\bigr). \] -/)]
theorem exists_refutation_of_leaves_closed (e : L → Lit n) {k α M d : ℕ} (hα : 1 ≤ α)
    {F₀ : CNF n} {F : Finset (Finset L)} (hF : ∀ C ∈ F, ∃ C₀ ∈ F₀, C₀ ⊆ clauseOf e C)
    (hw : ∀ C ∈ F, C.card ≤ k) (hM : nodeBound k F.card ≤ M) (S : ℕ)
    (hleaf : ∀ G ∈ leaves k α F,
      ∃ π : PTK.Refutation (nodeCNF e G), π.depth ≤ d ∧ π.size ≤ S) :
    (leafWords k α F).Finite ∧ ∃ π : PTK.Refutation F₀, π.depth ≤ max d 2 ∧ π.size ≤
      (leafWords k α F).ncard *
        (S * leafFactor k M + nodeCost k M + rootCost k M F₀.width) := by
  obtain ⟨hfin, π, hπd, hπs⟩ := exists_refutation_of_leaves_uniform e hα hF hw hM S hleaf
  refine ⟨hfin, π, hπd, hπs.trans ?_⟩
  obtain ⟨w₀, G₀, hw₀⟩ := exists_isLeafPath (k := k) hα F
  have hpos : 0 < (leafWords k α F).ncard := (Set.ncard_pos hfin).2 ⟨w₀, G₀, hw₀⟩
  obtain ⟨c, hc⟩ : ∃ c, (leafWords k α F).ncard = c + 1 :=
    ⟨(leafWords k α F).ncard - 1, (Nat.sub_add_cancel hpos).symm⟩
  rw [hc, Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (c * rootCost k M F₀.width), Nat.zero_le (nodeCost k M)]

end Main

/-! ## The set system of a CNF -/

section Family

variable {n : ℕ} {L : Type*} [DecidableEq L] (e : L ≃ Lit n)

@[blueprint "aux:treeref-mem-fam-of-cnf"
  (statement := /-- The members of the set system of a CNF $F_0$ are the sets
    $\{e^{-1}(\ell):\ell\in C_0\}$, $C_0\in F_0$. -/)]
lemma mem_famOfCNF {F₀ : CNF n} {C : Finset L} :
    C ∈ famOfCNF e F₀ ↔ ∃ C₀ ∈ F₀, (C₀.map e.symm).toFinset = C := by
  simp [famOfCNF]

@[blueprint "aux:treeref-card-fam-of-cnf"
  (statement := /-- The set system of a CNF has at most as many members as the CNF has
    clauses. -/)]
lemma card_famOfCNF_le (F₀ : CNF n) : (famOfCNF e F₀).card ≤ F₀.length := by
  unfold famOfCNF
  exact (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))

@[blueprint "aux:treeref-card-le-width"
  (statement := /-- Every member of the set system of a CNF $F_0$ has at most
    $\mathrm{width}(F_0)$ elements. -/)]
lemma card_le_width_of_mem_famOfCNF {F₀ : CNF n} {C : Finset L} (hC : C ∈ famOfCNF e F₀) :
    C.card ≤ F₀.width := by
  obtain ⟨C₀, hC₀, rfl⟩ := (mem_famOfCNF e).1 hC
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  exact (CNF.width_le_iff F₀ F₀.width).1 le_rfl C₀ hC₀

@[blueprint "aux:treeref-subset-clause-of-fam"
  (statement := /-- The clause of a member of the set system of $F_0$ contains all literals
    of a clause of $F_0$ (the clause it comes from). -/)]
lemma exists_subset_clauseOf_of_mem_famOfCNF {F₀ : CNF n} {C : Finset L}
    (hC : C ∈ famOfCNF e F₀) : ∃ C₀ ∈ F₀, C₀ ⊆ clauseOf e C := by
  obtain ⟨C₀, hC₀, rfl⟩ := (mem_famOfCNF e).1 hC
  refine ⟨C₀, hC₀, fun l hl => mem_clauseOf.2 ⟨e.symm l, ?_, e.apply_symm_apply l⟩⟩
  exact List.mem_toFinset.2 (List.mem_map_of_mem hl)

@[blueprint "aux:treeref-empty-not-mem-fam"
  (statement := /-- If the CNF $F_0$ does not contain the empty clause, its set system does
    not contain the empty set. -/)]
lemma empty_notMem_famOfCNF {F₀ : CNF n} (h0 : [] ∉ F₀) : ∅ ∉ famOfCNF e F₀ := by
  intro h
  obtain ⟨C₀, hC₀, hC⟩ := (mem_famOfCNF e).1 h
  rw [List.toFinset_eq_empty_iff, List.map_eq_nil_iff] at hC
  exact h0 (hC ▸ hC₀)

omit [DecidableEq L] in
@[blueprint "aux:treeref-card-eq-two-mul"
  (statement := /-- A type in bijection with the literals of a CNF on $n$ variables has $2n$
    elements. -/)]
theorem card_eq_two_mul [Fintype L] (e : L ≃ Lit n) : Fintype.card L = 2 * n := by
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.mul_comm]

omit [DecidableEq L] in
@[blueprint "aux:treeref-sat-node-cnf"
  (statement := /-- An assignment $\sigma$ of the variables satisfies the CNF of a node
    $\mathcal G$ if and only if the induced predicate on literals satisfies $\mathcal G$. -/)]
lemma sat_litSat_iff_eval_nodeCNF (e : L → Lit n) (σ : Fin n → Bool) (G : Finset (Finset L)) :
    Sat (litSat e σ) G ↔ (nodeCNF e G).eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h D hD
    obtain ⟨C, hC, rfl⟩ := mem_nodeCNF.1 hD
    obtain ⟨x, hx, hσ⟩ := h C hC
    exact ⟨e x, mem_clauseOf.2 ⟨x, hx, rfl⟩, (Lit.eval_eq_true_iff σ (e x)).1 hσ⟩
  · intro h C hC
    obtain ⟨l, hl, hσ⟩ := h (clauseOf e C) (mem_nodeCNF.2 ⟨C, hC, rfl⟩)
    obtain ⟨x, hx, rfl⟩ := mem_clauseOf.1 hl
    exact ⟨x, hx, (Lit.eval_eq_true_iff σ (e x)).2 hσ⟩

@[blueprint "aux:treeref-sat-fam-of-cnf"
  (statement := /-- An assignment $\sigma$ of the variables satisfies a CNF $F_0$ if and only
    if the induced predicate on literals satisfies the set system of $F_0$. -/)]
lemma sat_litSat_famOfCNF_iff (σ : Fin n → Bool) (F₀ : CNF n) :
    Sat (litSat e σ) (famOfCNF e F₀) ↔ F₀.eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h C₀ hC₀
    obtain ⟨x, hx, hσ⟩ := h _ ((mem_famOfCNF e).2 ⟨C₀, hC₀, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    refine ⟨l, hl, ?_⟩
    have h1 := (Lit.eval_eq_true_iff σ (e (e.symm l))).1 hσ
    rwa [e.apply_symm_apply] at h1
  · intro h C hC
    obtain ⟨C₀, hC₀, rfl⟩ := (mem_famOfCNF e).1 hC
    obtain ⟨l, hl, hσ⟩ := h C₀ hC₀
    refine ⟨e.symm l, List.mem_toFinset.2 (List.mem_map_of_mem hl), ?_⟩
    change Lit.eval σ (e (e.symm l)) = true
    rw [e.apply_symm_apply]
    exact (Lit.eval_eq_true_iff σ l).2 hσ

omit [DecidableEq L] in
@[blueprint "aux:treeref-numlits-node-cnf"
  (statement := /-- If all members of $\mathcal G$ have at most $k$ elements, the CNF of
    $\mathcal G$ has at most $|\mathcal G|\,k$ literal occurrences. -/)]
lemma numLits_nodeCNF_le {e : L → Lit n} {k : ℕ} {G : Finset (Finset L)}
    (h : ∀ C ∈ G, C.card ≤ k) : (nodeCNF e G).numLits ≤ G.card * k := by
  have h1 : ∀ x ∈ (nodeCNF e G).map Clause.width, x ≤ k := by
    intro x hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hx
    exact (CNF.width_le_iff _ _).1 (width_nodeCNF_le h) D hD
  have h2 := List.sum_le_length_nsmul _ k h1
  rw [List.length_map, length_nodeCNF, smul_eq_mul] at h2
  exact h2

end Family

/-! ## The tree of a CNF -/

section CNFTree

variable {n : ℕ} {L : Type*} [Fintype L] [LinearOrder L] (e : L ≃ Lit n)
variable {k α : ℕ} {F₀ : CNF n} {G : Finset (Finset L)}

@[blueprint "lem:quantipz-refutation-unsat"
  (statement := /-- \emph{(The leaves of an unsatisfiable CNF are unsatisfiable.)} Let
    $\alpha\ge1$. If the CNF $F_0$ is unsatisfiable, then the CNF of every leaf of the
    branching tree of its set system is unsatisfiable. -/)]
theorem not_satisfiable_nodeCNF_of_mem_leaves (hα : 1 ≤ α) (hF₀ : ¬ F₀.Satisfiable)
    (hG : G ∈ leaves k α (famOfCNF e F₀)) : ¬ (nodeCNF e G).Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine hF₀ ⟨σ, (sat_litSat_famOfCNF_iff e σ F₀).1 ?_⟩
  exact (sat_iff_exists_leaf (k := k) hα _ _).2
    ⟨G, hG, (sat_litSat_iff_eval_nodeCNF e σ G).2 hσ⟩

@[blueprint "aux:treeref-leaf-width"
  (statement := /-- Let $\alpha\ge1$ and let $F_0$ have width at most $k$. The CNF of every
    node of the branching tree of the set system of $F_0$ has width at most $k$, at most
    $2^k|F_0|$ clauses and at most $2^k|F_0|\,k$ literal occurrences ($|F_0|$ the number of
    clauses). -/)]
theorem nodeCNF_bounds_of_run (hα : 1 ≤ α) (hw : F₀.width ≤ k) {w : List Bool}
    (h : run k α (minimal (famOfCNF e F₀)) w = some G) :
    (nodeCNF e G).width ≤ k ∧ (nodeCNF e G).length ≤ nodeBound k F₀.length ∧
      (nodeCNF e G).numLits ≤ nodeBound k F₀.length * k := by
  have hwF : ∀ C ∈ famOfCNF e F₀, C.card ≤ k := fun C hC =>
    (card_le_width_of_mem_famOfCNF e hC).trans hw
  obtain ⟨h1, h2⟩ := node_bounds hα hwF h
  have h3 : G.card ≤ nodeBound k F₀.length :=
    h1.trans (Nat.mul_le_mul_left _ (card_famOfCNF_le e F₀))
  refine ⟨width_nodeCNF_le h2, ?_, (numLits_nodeCNF_le h2).trans (Nat.mul_le_mul_right _ h3)⟩
  rw [length_nodeCNF]
  exact h3

@[blueprint "lem:quantipz-refutation-leaf-size"
  (statement := /-- \emph{(Size of the leaves, as CNFs.)} Let $k\ge2$, $\alpha\ge2$,
    $p=2^{k-2}$, and let $F_0$ be a CNF on $n$ variables of width at most $k$ without the empty
    clause. The CNF of every leaf of the branching tree of the set system of $F_0$ has width
    at most $k$, at most $2n\bigl(2+(k-1)4^{p-1}\alpha^p\bigr)$ clauses, and at most $k$ times
    as many literal occurrences. -/)]
theorem nodeCNF_bounds_of_mem_leaves (hk : 2 ≤ k) (hα : 2 ≤ α) (hw : F₀.width ≤ k)
    (h0 : [] ∉ F₀) (hG : G ∈ leaves k α (famOfCNF e F₀)) :
    (nodeCNF e G).width ≤ k ∧ (nodeCNF e G).length ≤ leafBound k α (2 * n) ∧
      (nodeCNF e G).numLits ≤ leafBound k α (2 * n) * k := by
  have hwF : ∀ C ∈ famOfCNF e F₀, C.card ≤ k := fun C hC =>
    (card_le_width_of_mem_famOfCNF e hC).trans hw
  have h1 := (leaf_sparse hk hα (famOfCNF e F₀) (empty_notMem_famOfCNF e h0) hwF hG).2
  rw [card_eq_two_mul e] at h1
  obtain ⟨w, hrun, -⟩ := hG
  have h2 := (node_bounds (by omega) hwF hrun).2
  refine ⟨width_nodeCNF_le h2, ?_, (numLits_nodeCNF_le h2).trans (Nat.mul_le_mul_right _ h1)⟩
  rw [length_nodeCNF]
  exact h1

@[blueprint "lem:quantipz-refutation-cnf"
  (statement := /-- \emph{(From the leaves to the CNF, for the tree of a CNF.)} Let $F_0$ be a
    CNF on $n$ variables of width at most $k$ with $m$ clauses, $e$ a bijection between a
    finite linearly ordered type and the $2n$ literals, $\alpha\ge1$, and $M\ge2^km$. If the
    CNF of every leaf of the branching tree $\mathcal T$ of the set system of $F_0$ has a PTK
    refutation of depth at most $d$ and size at most $S$, then $\mathcal T$ has finitely many
    leaves, say $N$, and $F_0$ has a PTK refutation of depth at most $\max(d,2)$ and size at
    most
    \[ N\cdot\bigl(S\,P_{\rm leaf}(k,M)+P_{\rm node}(k,M)+P_{\rm root}(k,M,k)\bigr), \]
    with $P_{\rm leaf}=6((2k+1)M+1)^2$, $P_{\rm node}=8((2k+1)(2M+1)+2)^3$ and
    $P_{\rm root}(k,M,k)=M(2k+1+6((2k+1)M+1))$. -/)]
theorem exists_refutation_of_leaves_cnf {M d : ℕ} (hα : 1 ≤ α) (hw : F₀.width ≤ k)
    (hM : nodeBound k F₀.length ≤ M) (S : ℕ)
    (hleaf : ∀ G ∈ leaves k α (famOfCNF e F₀),
      ∃ π : PTK.Refutation (nodeCNF e G), π.depth ≤ d ∧ π.size ≤ S) :
    (leafWords k α (famOfCNF e F₀)).Finite ∧
      ∃ π : PTK.Refutation F₀, π.depth ≤ max d 2 ∧ π.size ≤
        (leafWords k α (famOfCNF e F₀)).ncard *
          (S * leafFactor k M + nodeCost k M + rootCost k M k) := by
  have hwF : ∀ C ∈ famOfCNF e F₀, C.card ≤ k := fun C hC =>
    (card_le_width_of_mem_famOfCNF e hC).trans hw
  have hM' : nodeBound k (famOfCNF e F₀).card ≤ M :=
    (Nat.mul_le_mul_left _ (card_famOfCNF_le e F₀)).trans hM
  obtain ⟨hfin, π, hπd, hπs⟩ := exists_refutation_of_leaves_closed (e := (e : L → Lit n)) hα
    (fun C hC => exists_subset_clauseOf_of_mem_famOfCNF e hC) hwF hM' S hleaf
  refine ⟨hfin, π, hπd, hπs.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))⟩
  unfold rootCost
  exact Nat.mul_le_mul_left _ (by omega)

@[blueprint "lem:quantipz-refutation-count"
  (statement := /-- \emph{(From the leaves to the CNF, with the number of leaves.)} Let
    $k\ge2$, $\alpha\ge2$, $p=2^{k-2}$, $D_0=2n(4\alpha)^{p-1}$ and
    $P_0=\lfloor(k-1)2n/\alpha\rfloor$. In the situation of
    Lemma `lem:quantipz-refutation-cnf`, $F_0$ has a PTK refutation of depth at most
    $\max(d,2)$ and size at most
    \[ \sum_{j=0}^{P_0}\binom{D_0}{j}\cdot
       \bigl(S\,P_{\rm leaf}(k,M)+P_{\rm node}(k,M)+P_{\rm root}(k,M,k)\bigr). \] -/)]
theorem exists_refutation_of_leaves_count {M d : ℕ} (hk : 2 ≤ k) (hα : 2 ≤ α)
    (hw : F₀.width ≤ k) (hM : nodeBound k F₀.length ≤ M) (S : ℕ)
    (hleaf : ∀ G ∈ leaves k α (famOfCNF e F₀),
      ∃ π : PTK.Refutation (nodeCNF e G), π.depth ≤ d ∧ π.size ≤ S) :
    ∃ π : PTK.Refutation F₀, π.depth ≤ max d 2 ∧ π.size ≤
      (∑ j ∈ range (petalBound k α (2 * n) + 1), (pathBound k α (2 * n)).choose j) *
        (S * leafFactor k M + nodeCost k M + rootCost k M k) := by
  obtain ⟨-, π, hπd, hπs⟩ := exists_refutation_of_leaves_cnf e (by omega) hw hM S hleaf
  have h1 := (card_leafWords_le hk hα (famOfCNF e F₀)).2
  rw [card_eq_two_mul e] at h1
  exact ⟨π, hπd, hπs.trans (Nat.mul_le_mul_right _ h1)⟩

end CNFTree

/-! ## Example: the literals in lexicographic order -/

section Examples

/-- The statement for the concrete literal type `Lex (Lit n)` (variables first, then the sign)
with `e = ofLex`: the instances are found, and the type has `2n` elements. -/
example {n k α M d : ℕ} (F₀ : CNF n) (hα : 1 ≤ α) (hw : F₀.width ≤ k)
    (hM : nodeBound k F₀.length ≤ M) (S : ℕ)
    (hleaf : ∀ G ∈ leaves k α (famOfCNF (ofLex : Lex (Lit n) ≃ Lit n) F₀),
      ∃ π : PTK.Refutation (nodeCNF (ofLex : Lex (Lit n) ≃ Lit n) G),
        π.depth ≤ d ∧ π.size ≤ S) :
    ∃ π : PTK.Refutation F₀, π.depth ≤ max d 2 ∧ π.size ≤
      (leafWords k α (famOfCNF (ofLex : Lex (Lit n) ≃ Lit n) F₀)).ncard *
        (S * leafFactor k M + nodeCost k M + rootCost k M k) :=
  (exists_refutation_of_leaves_cnf ofLex hα hw hM S hleaf).2

example (n : ℕ) : Fintype.card (Lex (Lit n)) = 2 * n := card_eq_two_mul ofLex

/-- Non-vacuity: the hypotheses can be met. For `x₀ ∧ ¬x₀` (`k = 1`, `α = 1`, `M = 4`) the
root of the tree is its only leaf, its CNF has the two unit clauses, and the four-line
refutation `PTK.unitRefutation` (depth `1`, size `9`) refutes it. -/
example : (leafWords 1 1 (famOfCNF (ofLex : Lex (Lit 1) ≃ Lit 1) PTK.unitCNF)).Finite ∧
    ∃ π : PTK.Refutation PTK.unitCNF, π.depth ≤ max 1 2 ∧ π.size ≤
      (leafWords 1 1 (famOfCNF (ofLex : Lex (Lit 1) ≃ Lit 1) PTK.unitCNF)).ncard *
        (9 * leafFactor 1 4 + nodeCost 1 4 + rootCost 1 4 1) := by
  refine exists_refutation_of_leaves_cnf (ofLex : Lex (Lit 1) ≃ Lit 1) le_rfl (by decide)
    (by decide) 9 ?_
  rintro G ⟨w, hrun, -⟩
  have hroot : IsLeaf 1 1 (minimal (famOfCNF (ofLex : Lex (Lit 1) ≃ Lit 1) PTK.unitCNF)) := by
    intro j hj i hi H hf
    have := hf.1
    omega
  cases w with
  | cons b w =>
    rw [run_cons_of_isLeaf hroot] at hrun
    exact absurd hrun (by simp)
  | nil =>
    rw [run_nil, Option.some.injEq] at hrun
    subst hrun
    have hsub : PTK.unitCNF ⊆ nodeCNF (ofLex : Lex (Lit 1) ≃ Lit 1)
        (minimal (famOfCNF (ofLex : Lex (Lit 1) ≃ Lit 1) PTK.unitCNF)) := by
      intro C hC
      rcases List.mem_pair.1 hC with rfl | rfl
      · exact mem_nodeCNF.2 ⟨{toLex (0, true)}, by decide, by simp [clauseOf]⟩
      · exact mem_nodeCNF.2 ⟨{toLex (0, false)}, by decide, by simp [clauseOf]⟩
    obtain ⟨π', hd', hs'⟩ := PTK.unitRefutation.exists_of_subset hsub
    exact ⟨π', by rw [hd', PTK.unitRefutation_depth_size.1],
      by rw [hs', PTK.unitRefutation_depth_size.2]⟩

/-- The polynomials at `k = 3`, `M = 10`. -/
example : leafFactor 3 10 = 30246 ∧ nodeCost 3 10 = 26463592 ∧ rootCost 3 10 3 = 4330 ∧
    nodeBound 3 5 = 40 := by decide

end Examples

end TC0SubExp.Sparsification
