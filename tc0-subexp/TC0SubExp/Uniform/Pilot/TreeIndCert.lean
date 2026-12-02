import TC0SubExp.Uniform.Pilot.TreeInd
import TC0SubExp.Uniform.Pilot.TreeNodeCert
import TC0SubExp.Uniform.Pilot.CopyUniformCert

/-!
# The certificate of the tree generator, relative to the data (stage U1a, part C)

The generator of the tree refutation (`Sparsification.treeGen`, `TreeInd.lean`) is a recursion
over a binary tree. Its value is not polynomial in the depth bound and the root: the tree has
up to `2 ^ fuel` nodes. Its certificate is therefore stated **relative to the list of the
events of the depth-first traversal** (`Sparsification.trav`), which the top level computes by a
fold over the pad: `Sparsification.treeGen_polyTime`.

## Contents

* `PTK.cutList.gen_eq_wrap`, `PTK.branchNode.gen_eq_wrap`: the generator of one node of the
  pilot wraps the lines of the two children,
  `branchNode.gen H PCs Γ Γ₁ Γ₂ π₁ π₂ = pre ++ π₂ ++ mid ++ π₁ ++ post`, where the three chunks
  `branchNode.pre`, `branchNode.mid`, `branchNode.post` are functions of the heart, the pairs
  (petal, clause) and the clause formulas of the node only.
* The certificates of the three chunks, relative to these data.
* `Sparsification.chunk_flatMap_polyTime`, `Sparsification.treeGen_polyTime`: the generator of
  a branching tree whose node generator wraps is polynomial-time if the list of the events of
  the traversal, the chunks (as functions of the input and a node) and the leaf generator are.
* `Sparsification.sparsTreeGen_eq_flatMap`: the generator of the tree refutation of the library
  is the concatenation of the chunks `Sparsification.nodeChunks` over the traversal.

## Hypotheses that are left (the data of the branching tree)

For the branching tree of the library the statement needs, as polynomial-time functions of
(input, pad): the list of the events of the traversal; for a node, its heart, its pairs
(petal, clause) and its clause formulas; and the leaf generator. The nodes of the library are
finite sets, enumerated by `Finset.toList`; list versions with these certificates and the
equations of `Sparsification.treeGen_map` are not part of this stage (see the notes).
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

/-! ### The generator of one node wraps the lines of the children -/

section Wrap

variable {ι V : Type}

/-- The lines that the recursion of `cut_list` writes before the derivation passed on. -/
def cutPre (g : ι → Formula V) (σ : ι → Derivation V) (Γ Δ : List (Formula V)) :
    List ι → Derivation V
  | [] => []
  | i :: r => cutPre g σ Γ Δ r ++ (σ i ++ [(r.map g ++ Γ) ⟹ g i :: Δ])

/-- The lines that the recursion of `cut_list` writes after the derivation passed on. -/
def cutPost (g : ι → Formula V) (Γ Δ : List (Formula V)) : List ι → Derivation V
  | [] => []
  | i :: r => [g i :: (r.map g ++ Γ) ⟹ Δ, (r.map g ++ Γ) ⟹ Δ] ++ cutPost g Γ Δ r

/-- The generator of `cut_list` in closed form: lines, the derivation passed on, lines. -/
theorem cutList.gen_eq_wrap (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) : ∀ (l : List ι) (π : Derivation V),
    cutList.gen g σ Γ Δ l π = cutPre g σ Γ Δ l ++ π ++ cutPost g Γ Δ l
  | [], π => by simp [cutList.gen_nil, cutPre, cutPost]
  | i :: r, π => by
    rw [cutList.gen_cons, cutOfSubset.gen_eq_wrap, cutList.gen_eq_wrap g σ Γ Δ r]
    simp [cutPre, cutPost, List.append_assoc]

variable [DecidableEq V]

/-- The lines of the generator of a node before the lines of the petal child: the local
deductions of the petals. -/
def branchNode.pre (H : List (V × Bool)) (PCs : List (List (V × Bool) × List (V × Bool)))
    (Γ : List (Formula V)) : Derivation V :=
  cutPre (fun PC : List (Formula V) × List (Formula V) => Formula.or PC.1)
    (fun PC => branchPetal.gen PC.2 (ofClause H) PC.1 Γ []) Γ [Formula.or (ofClause H)]
    (PCs.map fun PC => (ofClause PC.1, ofClause PC.2))

/-- The lines of the generator of a node between the lines of the two children: the frame and
the cuts on the petals. -/
def branchNode.mid (H : List (V × Bool)) (PCs : List (List (V × Bool) × List (V × Bool)))
    (Γ : List (Formula V)) : Derivation V :=
  (((PCs.map fun PC => (ofClause PC.1, ofClause PC.2)).map fun PC => Formula.or PC.1) ++ Γ ⟹
      [Formula.or (ofClause H)]) ::
    cutPost (fun PC : List (Formula V) × List (Formula V) => Formula.or PC.1) Γ
      [Formula.or (ofClause H)] (PCs.map fun PC => (ofClause PC.1, ofClause PC.2))

/-- The lines of the generator of a node after the lines of the heart child: the weakening and
the cut on the heart. -/
def branchNode.post (H : List (V × Bool)) (Γ : List (Formula V)) : Derivation V :=
  [Formula.or (ofClause H) :: Γ ⟹ [], Γ ⟹ []]

/-- **The generator of one node wraps the lines of the two children.** -/
@[blueprint "uni:branch-node-gen-wrap"
  (statement := /-- The value of the generator of one node of the branching tree on the heart
    $H$, the pairs, the contexts and the lists of lines $\pi_1$ (heart child) and $\pi_2$ (petal
    child) is the concatenation
    $\mathrm{pre}\ \pi_2\ \mathrm{mid}\ \pi_1\ \mathrm{post}$, where the three lists
    $\mathrm{pre}$ (the local deductions of the petals), $\mathrm{mid}$ (the frame and the cuts
    on the petals) and $\mathrm{post}$ (the weakening and the cut on the heart) depend only on
    $H$, the pairs and the clause formulas of the node. -/)]
theorem branchNode.gen_eq_wrap (H : List (V × Bool))
    (PCs : List (List (V × Bool) × List (V × Bool))) (Γ Γ₁ Γ₂ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    branchNode.gen H PCs Γ Γ₁ Γ₂ π₁ π₂ =
      branchNode.pre H PCs Γ ++ π₂ ++ branchNode.mid H PCs Γ ++ π₁ ++ branchNode.post H Γ := by
  rw [branchNode.gen_eq]
  simp only [branchNoUnits.gen, branchNoUnits.pack, cut.gen, cut.pack, weakenLe.gen,
    weakenLe.pack, cutListUniform.gen, cutListUniform.pack, genRule₂, Rule.conclusion,
    weakenOfDepthLe.gen, weakenOfDepthLe.pack, weaken.gen, weaken.pack, cutList.gen_eq_wrap,
    branchNode.pre, branchNode.mid, branchNode.post]
  simp [List.append_assoc]

end Wrap

/-! ### The certificates of the chunks of a node -/

section Cert

variable [PolyTimeListModel] {α ι W : Type} [HasCode α] [HasCode ι] [HasCode W]
  {g : α → ι → Formula W} {σ : α → ι → Derivation W} {Γ Δ : α → List (Formula W)}
  {l : α → List ι}

@[fun_prop] theorem cutPre_polyTime (hg : PolyTime fun p : α × ι => g p.1 p.2)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hl : PolyTime l) : PolyTime (fun x => cutPre (g x) (σ x) (Γ x) (Δ x) (l x)) := by
  refine PolyTime.listRecAppend (f := fun x r => cutPre (g x) (σ x) (Γ x) (Δ x) r)
    (b := fun _ => []) (F := fun x i r => σ x i ++ [(r.map (g x) ++ Γ x) ⟹ g x i :: Δ x])
    (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop) ?_ hl
  fun_prop

@[fun_prop] theorem cutPost_polyTime (hg : PolyTime fun p : α × ι => g p.1 p.2)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hl : PolyTime l) :
    PolyTime (fun x => cutPost (g x) (Γ x) (Δ x) (l x)) := by
  have key : ∀ x r, cutPost (g x) (Γ x) (Δ x) r = r.tails.flatMap (PolyTime.chunkOf
      (fun x i r => [g x i :: (r.map (g x) ++ Γ x) ⟹ Δ x, (r.map (g x) ++ Γ x) ⟹ Δ x]) x) := by
    intro x r
    induction r with
    | nil => simp [cutPost, PolyTime.chunkOf]
    | cons i r ih => simp [cutPost, PolyTime.chunkOf, ih]
  have hc := PolyTime.chunkOf_polyTime
    (F := fun x i r => [g x i :: (r.map (g x) ++ Γ x) ⟹ Δ x, (r.map (g x) ++ Γ x) ⟹ Δ x])
    (by fun_prop)
  have h : PolyTime (fun x => (l x).tails.flatMap (PolyTime.chunkOf
      (fun x i r => [g x i :: (r.map (g x) ++ Γ x) ⟹ Δ x, (r.map (g x) ++ Γ x) ⟹ Δ x]) x)) := by
    fun_prop
  exact h.congr fun x => (key x (l x)).symm

variable {H : α → List (W × Bool)} {PCs : α → List (List (W × Bool) × List (W × Bool))}

@[fun_prop] theorem branchNode.mid_polyTime (hH : PolyTime H) (hPCs : PolyTime PCs)
    (hΓ : PolyTime Γ) : PolyTime (fun x => branchNode.mid (H x) (PCs x) (Γ x)) := by
  simp only [branchNode.mid, Formula.or]
  fun_prop

@[fun_prop] theorem branchNode.post_polyTime (hH : PolyTime H) (hΓ : PolyTime Γ) :
    PolyTime (fun x => branchNode.post (H x) (Γ x)) := by
  simp only [branchNode.post, Formula.or]
  fun_prop

@[fun_prop] theorem branchNode.pre_polyTime [DecidableEq W] (hH : PolyTime H)
    (hPCs : PolyTime PCs) (hΓ : PolyTime Γ) :
    PolyTime (fun x => branchNode.pre (H x) (PCs x) (Γ x)) := by
  simp only [branchNode.pre, Formula.or]
  fun_prop

end Cert

end PTK

/-! ### The certificate of the generator of a branching tree -/

namespace Sparsification

section Cert

variable [PolyTimeListModel] {α N D V : Type} [HasCode α] [HasCode N] [HasCode V]
  {leaf pre mid post : α → N → PTK.Derivation V}

/-- The concatenation of the chunks of a list of events is polynomial-time in the list and the
chunk functions. -/
theorem chunk_flatMap_polyTime {ev : α → List (ℕ × N)}
    (hleaf : PolyTime fun p : α × N => leaf p.1 p.2) (hpre : PolyTime fun p : α × N => pre p.1 p.2)
    (hmid : PolyTime fun p : α × N => mid p.1 p.2)
    (hpost : PolyTime fun p : α × N => post p.1 p.2) (hev : PolyTime ev) :
    PolyTime (fun x => (ev x).flatMap (chunk (leaf x) (pre x) (mid x) (post x))) := by
  have h : PolyTime (fun x => (ev x).flatMap fun tG : ℕ × N =>
      if tG.1 = 0 then leaf x tG.2 else if tG.1 = 1 then pre x tG.2 else
        if tG.1 = 2 then mid x tG.2 else post x tG.2) := by fun_prop
  exact h

/-- **The certificate of the generator of a branching tree, relative to the data**: if the
node generator wraps the values at the children, and the list of the events of the traversal,
the three chunks of a node and the leaf generator are polynomial-time, then so is the value of
the generator of the tree. -/
@[blueprint "uni:tree-gen-poly-time"
  (statement := /-- \emph{Certificate of the generator of a branching tree, relative to the
    data.} In a model of polynomial-time computation with lists, let the tree program depend on
    an input $x$, with
    $\mathrm{node}_x(d,\pi_0,\pi_1)=\mathrm{pre}_x(G)\,\pi_1\,\mathrm{mid}_x(G)\,\pi_0\,
    \mathrm{post}_x(G)$ at every internal node $G$ with datum $d$. If the list of the events of
    the traversal from the root $G_x$ to depth $f_x$ is a polynomial-time function of $x$, and
    $(x,G)\mapsto\mathrm{leaf}_x(G),\mathrm{pre}_x(G),\mathrm{mid}_x(G),\mathrm{post}_x(G)$ are
    polynomial-time, then so is $x\mapsto T_{f_x}(G_x)$. (No bound in $f_x$ alone is possible:
    the tree has up to $2^{f_x}$ nodes.) -/)]
theorem treeGen_polyTime {step : α → N → Option (D × N × N)}
    {node : α → D → PTK.Derivation V → PTK.Derivation V → PTK.Derivation V} {fuel : α → ℕ}
    {G : α → N}
    (hnode : ∀ x G d G₀ G₁, step x G = some (d, G₀, G₁) → ∀ π₀ π₁,
      node x d π₀ π₁ = pre x G ++ π₁ ++ mid x G ++ π₀ ++ post x G)
    (htrav : PolyTime fun x => trav (step x) (fuel x) (G x))
    (hleaf : PolyTime fun p : α × N => leaf p.1 p.2) (hpre : PolyTime fun p : α × N => pre p.1 p.2)
    (hmid : PolyTime fun p : α × N => mid p.1 p.2)
    (hpost : PolyTime fun p : α × N => post p.1 p.2) :
    PolyTime (fun x => treeGen (step x) (node x) (leaf x) (fuel x) (G x)) :=
  (chunk_flatMap_polyTime hleaf hpre hmid hpost htrav).congr fun x =>
    (treeGen_eq_flatMap (hnode x) (fuel x) (G x)).symm

end Cert

/-! ### The branching tree of the library in flat form -/

section Library

variable {n : ℕ} {L : Type u} [Fintype L] [LinearOrder L]

/-- The three chunks of a node of the branching tree of the library: the chunks of the
generator of one node on the heart of the first flower, the pairs (petal, clause) and the
clause formulas of the node (empty at a leaf). -/
@[blueprint "uni:node-chunks"
  (statement := /-- The three \emph{chunks} of a node $\mathcal G$ of the branching tree with
    first flower $(j,i,H)$: the lists $\mathrm{pre}$, $\mathrm{mid}$, $\mathrm{post}$ of the
    generator of one node for the heart $H$, the pairs (petal, clause) of the flower and the
    clause formulas of $\mathcal G$. -/)]
noncomputable def nodeChunks (e : L → Lit n) (k α : ℕ) (G : Finset (Finset L)) :
    PTK.Derivation (Fin n) × PTK.Derivation (Fin n) × PTK.Derivation (Fin n) :=
  match firstFlower k α G with
  | none => ([], [], [])
  | some (j, _, H) =>
    (PTK.branchNode.pre (clauseOf e H) (petalPairs e G j H) (nodeCNF e G).formulas,
      PTK.branchNode.mid (clauseOf e H) (petalPairs e G j H) (nodeCNF e G).formulas,
      PTK.branchNode.post (clauseOf e H) (nodeCNF e G).formulas)

/-- **The generator of the tree refutation of the library in flat form**: the concatenation,
over the events of the depth-first traversal of the branching tree, of the value of the leaf
generator at a leaf and of the three chunks of an internal node. -/
@[blueprint "uni:spars-tree-gen-flat"
  (statement := /-- The value of the generator of the tree refutation relative to
    $\mathrm{leaf}$, at a node $\mathcal G$ and to depth $f$, is the concatenation over the
    events of the traversal of $\mathcal T$ from $\mathcal G$ to depth $f$ of:
    $\mathrm{leaf}(\mathcal G')$ at a leaf event, and the first, second and third chunk of
    $\mathcal G'$ at the three events of an internal node $\mathcal G'$ (before the petal
    child, between the children, after the heart child). -/)]
theorem sparsTreeGen_eq_flatMap (e : L → Lit n) (k α : ℕ)
    (leaf : Finset (Finset L) → PTK.Derivation (Fin n)) (fuel : ℕ) (G : Finset (Finset L)) :
    sparsTreeGen e k α leaf fuel G = (trav (flowerStep k α) fuel G).flatMap
      (chunk leaf (fun G => (nodeChunks e k α G).1) (fun G => (nodeChunks e k α G).2.1)
        (fun G => (nodeChunks e k α G).2.2)) := by
  refine treeGen_eq_flatMap (fun G d G₀ G₁ h π₀ π₁ => ?_) fuel G
  cases hfl : firstFlower k α G with
  | none =>
    rw [flowerStep_eq_none hfl] at h
    exact absurd h (by simp)
  | some fl =>
    obtain ⟨j, i, H⟩ := fl
    rw [flowerStep_eq_some hfl, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [nodeChunks, hfl, nodeStep.gen_eq, PTK.branchNode.gen_eq_wrap]

end Library

end Sparsification

end TC0SubExp
