import TC0SubExp.Uniform.Pilot.TreeNodeStep

/-!
# The induction over the sparsification tree as a generator (stage U1a, part C)

`Sparsification.derives_node_of_leaves` (`Main/TreeRefutation.lean`) is an induction on the
termination measure of a node; at an internal node it applies the local branching lemma to the
derivations of the two children. As a generator this is a recursion over the branching tree
that calls the generator of one node (`nodeStep.gen` of the pilot) at every internal node and a
given generator at every leaf.

## Contents

* `treeGen step node leaf fuel G`: the generic recursion, for an arbitrary type `N` of nodes.
  `step G` is `none` at a leaf and `some (d, G₀, G₁)` at an internal node (the datum of the
  node and its two children); `node d π₀ π₁` is the generator of one node; `fuel` bounds the
  depth of the recursion. Nothing is assumed about `N`: the nodes of the library
  (`Finset (Finset L)`) and any list representation of them are instances, and
  `treeGen_map` says that a representation that commutes with `step`, `node` and `leaf` gives
  the same lines.
* `flowerStep k α`, `sparsTreeGen e k α leaf`: the instance for the branching tree of the
  library, with `nodeStep.gen` at the internal nodes.
* `PTK.Realizes.tree`: the realizer form of `derives_node_of_leaves` (the generator of the
  tree, relative to a generator `leaf` for the leaves; fuel at least the slack of the node).
  The library statement is recovered as an `example`.
* The flat form (`treeGen_eq_flatMap`): if the generator of a node wraps the derivations of its
  children (`node d π₀ π₁ = pre ++ π₁ ++ mid ++ π₀ ++ post`), the value of the generator of the
  tree is the concatenation of one chunk per event of the depth-first traversal `trav`. This is
  the form in which the certificate is stated (`TreeIndCert.lean`): the generator of the tree is
  **not** polynomial-time in `fuel` and the root (its value has up to `2 ^ fuel` chunks); it is
  polynomial-time in the list of the events of the traversal.
  The generator of one node of the pilot has this form (`PTK.branchNode.gen_eq_wrap` in
  `TreeIndCert.lean`).
-/

namespace TC0SubExp

universe u

open Finset Formula

namespace Sparsification

/-! ### The generic recursion over a binary branching tree -/

section Generic

variable {N N' D D' V : Type*}

/-- The generator of a branching tree relative to the generators of its leaves: at an internal
node the generator of the node is applied to the values at the two children. -/
@[blueprint "uni:tree-gen"
  (statement := /-- \emph{The generator of a branching tree.} Let $\mathrm{step}$ map a node to
    nothing (a leaf) or to a datum $d$ and two children $G_0,G_1$; let $\mathrm{node}(d,\pi_0,
    \pi_1)$ and $\mathrm{leaf}(G)$ be list-valued. $T_0(G):=\mathrm{leaf}(G)$, and
    $T_{f+1}(G):=\mathrm{leaf}(G)$ at a leaf,
    $T_{f+1}(G):=\mathrm{node}(d,T_f(G_0),T_f(G_1))$ at an internal node. -/)]
def treeGen (step : N → Option (D × N × N))
    (node : D → PTK.Derivation V → PTK.Derivation V → PTK.Derivation V)
    (leaf : N → PTK.Derivation V) : ℕ → N → PTK.Derivation V
  | 0, G => leaf G
  | fuel + 1, G =>
    match step G with
    | none => leaf G
    | some (d, G₀, G₁) =>
      node d (treeGen step node leaf fuel G₀) (treeGen step node leaf fuel G₁)

variable {step : N → Option (D × N × N)}
  {node : D → PTK.Derivation V → PTK.Derivation V → PTK.Derivation V}
  {leaf : N → PTK.Derivation V}

@[simp] theorem treeGen_zero (G : N) : treeGen step node leaf 0 G = leaf G := rfl

theorem treeGen_succ_none {G : N} (h : step G = none) (fuel : ℕ) :
    treeGen step node leaf (fuel + 1) G = leaf G := by
  rw [treeGen, h]

theorem treeGen_succ_some {G G₀ G₁ : N} {d : D} (h : step G = some (d, G₀, G₁)) (fuel : ℕ) :
    treeGen step node leaf (fuel + 1) G =
      node d (treeGen step node leaf fuel G₀) (treeGen step node leaf fuel G₁) := by
  rw [treeGen, h]

/-- **Change of the representation of the nodes.** If `r` maps the nodes of a second tree
program to the nodes of the first and commutes with the steps, the node generators and the
leaf generators, the two generators have the same value. This is the statement that list
versions of the tree data have to satisfy. -/
@[blueprint "uni:tree-gen-map"
  (statement := /-- Let $(\mathrm{step}',\mathrm{node}',\mathrm{leaf}')$ be a second tree
    program on nodes $N'$ and data $D'$, and $r\colon N'\to N$, $r_D\colon D'\to D$ maps with
    $\mathrm{step}(r(G))=(r_D,r,r)(\mathrm{step}'(G))$,
    $\mathrm{node}'(d,\cdot,\cdot)=\mathrm{node}(r_D(d),\cdot,\cdot)$ and
    $\mathrm{leaf}'=\mathrm{leaf}\circ r$. Then $T'_f(G)=T_f(r(G))$ for all $f$ and $G$. -/)]
theorem treeGen_map {step' : N' → Option (D' × N' × N')}
    {node' : D' → PTK.Derivation V → PTK.Derivation V → PTK.Derivation V}
    {leaf' : N' → PTK.Derivation V} (r : N' → N) (rD : D' → D)
    (hstep : ∀ G, step (r G) = (step' G).map fun t => (rD t.1, r t.2.1, r t.2.2))
    (hnode : ∀ d π₀ π₁, node' d π₀ π₁ = node (rD d) π₀ π₁) (hleaf : ∀ G, leaf' G = leaf (r G))
    (fuel : ℕ) (G : N') :
    treeGen step' node' leaf' fuel G = treeGen step node leaf fuel (r G) := by
  induction fuel generalizing G with
  | zero => exact hleaf G
  | succ fuel ih =>
    cases h : step' G with
    | none =>
      rw [treeGen_succ_none h, treeGen_succ_none (by rw [hstep, h]; rfl), hleaf]
    | some t =>
      obtain ⟨d, G₀, G₁⟩ := t
      rw [treeGen_succ_some h, treeGen_succ_some (by rw [hstep, h]; rfl), hnode, ih, ih]

/-! ### The flat form: one chunk per event of the traversal -/

/-- The events of the depth-first traversal of the tree, to depth `fuel`: `(0, G)` at a leaf;
at an internal node `(1, G)`, the events of the second child, `(2, G)`, the events of the
first child, `(3, G)`. -/
@[blueprint "uni:tree-trav"
  (statement := /-- The \emph{traversal} of a branching tree from a node $G$, to depth $f$: the
    list of events $(0,G)$ if $G$ is a leaf or $f=0$; otherwise $(1,G)$, the traversal of the
    second child to depth $f-1$, $(2,G)$, the traversal of the first child to depth $f-1$,
    $(3,G)$. -/)]
def trav (step : N → Option (D × N × N)) : ℕ → N → List (ℕ × N)
  | 0, G => [(0, G)]
  | fuel + 1, G =>
    match step G with
    | none => [(0, G)]
    | some (_, G₀, G₁) =>
      (1, G) :: (trav step fuel G₁ ++ (2, G) :: (trav step fuel G₀ ++ [(3, G)]))

/-- The lines written at an event of the traversal. -/
def chunk (leaf pre mid post : N → PTK.Derivation V) (tG : ℕ × N) : PTK.Derivation V :=
  if tG.1 = 0 then leaf tG.2 else if tG.1 = 1 then pre tG.2 else
    if tG.1 = 2 then mid tG.2 else post tG.2

/-- **The flat form of the generator of the tree.** If the generator of a node wraps the
values at its children, the value at the root is the concatenation of the chunks of the events
of the traversal. -/
@[blueprint "uni:tree-gen-flat"
  (statement := /-- Assume that at every internal node $G$ with datum $d$:
    $\mathrm{node}(d,\pi_0,\pi_1)=\mathrm{pre}(G)\,\pi_1\,\mathrm{mid}(G)\,\pi_0\,
    \mathrm{post}(G)$ (concatenation) for all $\pi_0,\pi_1$. Then $T_f(G)$ is the concatenation,
    over the events of the traversal from $G$ to depth $f$, of $\mathrm{leaf}(G')$ at an event
    $(0,G')$ and of $\mathrm{pre}(G')$, $\mathrm{mid}(G')$, $\mathrm{post}(G')$ at the events
    $(1,G')$, $(2,G')$, $(3,G')$. -/)]
theorem treeGen_eq_flatMap {pre mid post : N → PTK.Derivation V}
    (hnode : ∀ G d G₀ G₁, step G = some (d, G₀, G₁) → ∀ π₀ π₁,
      node d π₀ π₁ = pre G ++ π₁ ++ mid G ++ π₀ ++ post G) (fuel : ℕ) (G : N) :
    treeGen step node leaf fuel G = (trav step fuel G).flatMap (chunk leaf pre mid post) := by
  induction fuel generalizing G with
  | zero => simp [trav, chunk]
  | succ fuel ih =>
    cases h : step G with
    | none => rw [treeGen_succ_none h, trav, h]; simp [chunk]
    | some t =>
      obtain ⟨d, G₀, G₁⟩ := t
      rw [treeGen_succ_some h, hnode G d G₀ G₁ h, ih, ih, trav, h]
      simp [chunk, List.append_assoc]

end Generic

/-! ### The branching tree of the library -/

section Tree

variable {n : ℕ} {L : Type u} [Fintype L] [LinearOrder L]

/-- The step of the branching tree of the library: at a node with a first flower `(j, i, H)`,
the datum `(G, j, H)` and the heart child and the petal child. -/
@[blueprint "uni:flower-step"
  (statement := /-- The step of the branching tree $\mathcal T(F,\alpha)$ at a node
    $\mathcal G$: nothing if $\mathcal G$ has no flower; otherwise, for the first flower
    $(j,i,H)$, the datum $(\mathcal G,j,H)$, the heart child and the petal child. -/)]
def flowerStep (k α : ℕ) (G : Finset (Finset L)) :
    Option ((Finset (Finset L) × ℕ × Finset L) × Finset (Finset L) × Finset (Finset L)) :=
  (firstFlower k α G).map fun fl =>
    ((G, fl.1, fl.2.2), branch G fl.1 fl.2.2 false, branch G fl.1 fl.2.2 true)

theorem flowerStep_eq_none {k α : ℕ} {G : Finset (Finset L)} (h : firstFlower k α G = none) :
    flowerStep k α G = none := by
  rw [flowerStep, h]
  rfl

theorem flowerStep_eq_some {k α j i : ℕ} {G : Finset (Finset L)} {H : Finset L}
    (h : firstFlower k α G = some (j, i, H)) :
    flowerStep k α G = some ((G, j, H), branch G j H false, branch G j H true) := by
  rw [flowerStep, h]
  rfl

/-- The generator of the tree refutation relative to a generator for the leaves: the generator
of the node step of the pilot at every internal node of the branching tree. -/
@[blueprint "uni:spars-tree-gen"
  (statement := /-- \emph{The generator of the tree refutation, relative to the leaves.} The
    generator of a branching tree for the step of $\mathcal T(F,\alpha)$, with the generator of
    the node step at the internal nodes (applied to the heart, the pairs (petal, clause), the
    clause formulas of the node and of its children, and the values at the children) and a
    given list-valued function $\mathrm{leaf}$ at the leaves. -/)]
noncomputable def sparsTreeGen (e : L → Lit n) (k α : ℕ)
    (leaf : Finset (Finset L) → PTK.Derivation (Fin n)) :
    ℕ → Finset (Finset L) → PTK.Derivation (Fin n) :=
  treeGen (flowerStep k α) (fun d π₀ π₁ => nodeStep.gen e d.1 d.2.1 d.2.2 π₀ π₁) leaf

/-- The leaf case of the tree induction: the only leaf word below a leaf is the empty word. -/
theorem leaf_case {k α M : ℕ} {G : Finset (Finset L)} (c : Finset (Finset L) → ℕ)
    (hGleaf : IsLeaf k α G) :
    (∀ w, w ∈ ({[]} : Finset (List Bool)) ↔ ∃ G', run k α G w = some G' ∧ IsLeaf k α G') ∧
      c G + nodeCost k M ≤ ∑ w ∈ ({[]} : Finset (List Bool)), c (nodeAt k α G w) +
        ({[]} : Finset (List Bool)).card * nodeCost k M := by
  refine ⟨fun w => ?_, by simp [nodeAt, run]⟩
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

end Tree

end Sparsification

open Sparsification in
/-- **The tree induction as a generator** (the realizer form of
`Sparsification.derives_node_of_leaves`). -/
@[blueprint "uni:realizes-tree"
  (statement := /-- \emph{The induction over the branching tree, as a generator.} Let $e$ map
    the literals of the tree to the literals of a CNF on $n$ variables, $\alpha\ge1$, $d\ge2$,
    and let $\mathcal G$ be an antichain such that every node below $\mathcal G$ has at most $M$
    clauses with at most $k$ literals each. Let $\mathrm{leaf}$ be a function from nodes to
    lists of lines such that for every leaf $\mathcal G'$ below $\mathcal G$,
    $\mathrm{leaf}(\mathcal G')$ realizes
    $\mathsf{PTK}[d,c(\mathcal G')]\vdash_{\mathcal H}\Gamma_{\mathcal G'}\Rightarrow$. Then for
    every $f$ at least the termination measure of $\mathcal G$, the value at $\mathcal G$ of
    the generator of the tree refutation relative to $\mathrm{leaf}$, to depth $f$, realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma_{\mathcal G}\Rightarrow$ for some $s$ with
    $s+P_{\rm node}(k,M)\le\sum_{w\in W}c(\mathcal G_w)+|W|\,P_{\rm node}(k,M)$, where $W$ is
    the finite set of the branch words from $\mathcal G$ to a leaf. -/)]
theorem PTK.Realizes.tree {n : ℕ} {L : Type u} [Fintype L] [LinearOrder L] (e : L → Lit n)
    {k α M d : ℕ} {hyps : Set (Sequent (Fin n))} (hα : 1 ≤ α) (hd : 2 ≤ d)
    (c : Finset (Finset L) → ℕ) (leaf : Finset (Finset L) → PTK.Derivation (Fin n)) :
    ∀ (fuel : ℕ) (G : Finset (Finset L)), slack G ≤ fuel → Reduced G →
      (∀ w G', run k α G w = some G' → G'.card ≤ M ∧ ∀ C ∈ G', C.card ≤ k) →
      (∀ w G', run k α G w = some G' → IsLeaf k α G' →
        PTK.Realizes (leaf G') hyps d (c G') ((nodeCNF e G').formulas ⟹ [])) →
      ∃ W : Finset (List Bool), (∀ w, w ∈ W ↔ ∃ G', run k α G w = some G' ∧ IsLeaf k α G') ∧
        ∃ s, s + nodeCost k M ≤ ∑ w ∈ W, c (nodeAt k α G w) + W.card * nodeCost k M ∧
          PTK.Realizes (sparsTreeGen e k α leaf fuel G) hyps d s
            ((nodeCNF e G).formulas ⟹ []) := by
  intro fuel
  /-- Step 1: recursion on the bound for the depth, which is at least the termination measure
  (the slack) of the node. -/
  induction fuel with
  | zero =>
    intro G hm hG hnode hleaf
    /-- A node of slack $0$ has no flower (a child would have smaller slack). -/
    have hGleaf : IsLeaf k α G := by
      rw [← firstFlower_eq_none_iff]
      cases hfl : firstFlower k α G with
      | none => rfl
      | some fl =>
        obtain ⟨j, i, H⟩ := fl
        have := slack_branch_lt hα hG (firstFlower_spec hfl).2.1 false
        omega
    obtain ⟨hW, hs⟩ := leaf_case (M := M) c hGleaf
    exact ⟨{[]}, hW, c G, hs, hleaf [] G rfl hGleaf⟩
  | succ fuel ih =>
    intro G hm hG hnode hleaf
    cases hfl : firstFlower k α G with
    | none =>
      /-- Step 2: a node without flower is a leaf; the only leaf word is the empty word, and
      the derivation is the value of the leaf generator. -/
      have hGleaf : IsLeaf k α G := firstFlower_eq_none_iff.1 hfl
      obtain ⟨hW, hs⟩ := leaf_case (M := M) c hGleaf
      refine ⟨{[]}, hW, c G, hs, ?_⟩
      rw [sparsTreeGen, treeGen_succ_none (flowerStep_eq_none hfl)]
      exact hleaf [] G rfl hGleaf
    | some fl =>
      obtain ⟨j, i, H⟩ := fl
      obtain ⟨hjk, hf, -, -⟩ := firstFlower_spec hfl
      /-- Step 3: both children have smaller slack; the recursive calls refute them. -/
      have key : ∀ b, ∃ W : Finset (List Bool),
          (∀ w, w ∈ W ↔ ∃ G', run k α (branch G j H b) w = some G' ∧ IsLeaf k α G') ∧
          ∃ s, s + nodeCost k M ≤
              ∑ w ∈ W, c (nodeAt k α (branch G j H b) w) + W.card * nodeCost k M ∧
            PTK.Realizes (sparsTreeGen e k α leaf fuel (branch G j H b)) hyps d s
              ((nodeCNF e (branch G j H b)).formulas ⟹ []) := by
        intro b
        have hlt : slack (branch G j H b) ≤ fuel := by
          have := slack_branch_lt hα hG hf b
          omega
        refine ih (branch G j H b) hlt (reduced_minimal _) ?_ ?_
        · intro w G' hrun
          exact hnode (b :: w) G' (by rw [run_cons_of_firstFlower hfl]; exact hrun)
        · intro w G' hrun hl
          exact hleaf (b :: w) G' (by rw [run_cons_of_firstFlower hfl]; exact hrun) hl
      obtain ⟨W₀, hW₀, s₀, hs₀, h₀⟩ := key false
      obtain ⟨W₁, hW₁, s₁, hs₁, h₁⟩ := key true
      obtain ⟨hGM, hGk⟩ := hnode [] G rfl
      /-- Steps 4 and 5: the node step of the pilot refutes the node, with an additive
      overhead of at most $P_{\rm node}(k,M)$. -/
      have hstep := PTK.Realizes.node_step e hf hjk hGM hGk hd h₀ h₁
      refine ⟨W₀.image (List.cons false) ∪ W₁.image (List.cons true), ?_,
        s₀ + s₁ + nodeCost k M, ?_, ?_⟩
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
      · rw [sparsTreeGen, treeGen_succ_some (flowerStep_eq_some hfl)]
        exact hstep

namespace Sparsification

/-- `Sparsification.derives_node_of_leaves` from `PTK.Realizes.tree`: the generator of the
leaves is chosen (in a proposition), the fuel is the slack of the node. -/
example : type_of% @derives_node_of_leaves.{u} := by
  intro n L _ _ e k α M d hyps hα hd c m G _ hG hnode hleaf
  classical
  have hex : ∀ G', ∃ ρ, ∀ w, run k α G w = some G' → IsLeaf k α G' →
      PTK.Realizes ρ hyps d (c G') ((nodeCNF e G').formulas ⟹ []) := by
    intro G'
    by_cases h : ∃ w, run k α G w = some G' ∧ IsLeaf k α G'
    · obtain ⟨w, hw, hl⟩ := h
      obtain ⟨ρ, hρ⟩ := (hleaf w G' hw hl).exists_realizes
      exact ⟨ρ, fun _ _ _ => hρ⟩
    · exact ⟨[], fun w hw hl => absurd ⟨w, hw, hl⟩ h⟩
  choose leaf hleaf' using hex
  obtain ⟨W, hW, s, hs, h⟩ := PTK.Realizes.tree e hα hd c leaf (slack G) G le_rfl hG hnode
    (fun w G' hw hl => hleaf' G' w hw hl)
  exact ⟨W, hW, s, hs, h.derives⟩

end Sparsification

end TC0SubExp
