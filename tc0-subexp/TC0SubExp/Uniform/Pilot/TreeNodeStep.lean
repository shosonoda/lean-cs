import TC0SubExp.Main.TreeRefutation
import TC0SubExp.Uniform.Pilot.TreeNode

/-!
# The node step of the tree refutation on the branching tree (pilot U0, part P4)

The internal-node case of `Sparsification.derives_node_of_leaves`
(`Main/TreeRefutation.lean`, Steps 4 and 5 of its proof) as a pack: for a node `G` of the
branching tree with a flower of heart `H` in the layer `j`, the refutation of the node is the
value of the generator `PTK.branchNode.gen` of `TreeNode.lean` on

* the heart `clauseOf e H`,
* the list `petalPairs e G j H` of the pairs (petal `C \ H`, clause `C`) over the clauses `C`
  of the flower (the library proof takes the petals and finds a clause for each petal inside
  the proof; here the clauses are data),
* the clause formulas of the node and of its two children,
* the lines `π₀`, `π₁` of the refutations of the two children.

`nodeStep.pack` is parametrized by the realizers of the children; the induction over the tree
(not ported) calls it once per internal node, so the generator of the root calls the generator
of every leaf once.

The data of this file are finite sets, and `clauseOf`, `nodeCNF` enumerate them with
`Finset.toList` (not computable). The certificate of the step is therefore the certificate of
`PTK.branchNode.gen` (`TreeNodeCert.lean`) relative to list versions of these data; see the
notes of part P4.
-/

namespace TC0SubExp.Sparsification

open Finset Formula

variable {n : ℕ} {L : Type*} [Fintype L] [LinearOrder L]

/-- The pairs (petal, clause) of a flower: for every clause `C` of the layer `j` that contains
the heart `H`, the petal `C \ H` and `C`, as clauses of literals. -/
@[blueprint "uni:petal-pairs"
  (statement := /-- For a node $\mathcal G$, a layer $j$ and a heart $H$: the list of the pairs
    $(C\setminus H,\ C)$ over the clauses $C\in\mathcal G$ with $|C|=j$ and $H\subseteq C$, both
    components translated to clauses of literals. -/)]
noncomputable def petalPairs (e : L → Lit n) (G : Finset (Finset L)) (j : ℕ) (H : Finset L) :
    List (Clause n × Clause n) :=
  (fam G j H).toList.map fun C => (clauseOf e (C \ H), clauseOf e C)

/-- Pack of the node step of the tree refutation: the refutation of a node with a flower from
the refutations `π₀` (heart child) and `π₁` (petal child) of its two children. -/
noncomputable def nodeStep.pack (e : L → Lit n) (G : Finset (Finset L)) (j : ℕ) (H : Finset L)
    (π₀ π₁ : PTK.Derivation (Fin n)) :
    {ρ : PTK.Derivation (Fin n) // ∀ {k α M d i s₀ s₁ : ℕ} {hyps : Set (Sequent (Fin n))},
      IsFlower α G j i H → j ≤ k → G.card ≤ M → (∀ C ∈ G, C.card ≤ k) → 2 ≤ d →
      PTK.Realizes π₀ hyps d s₀ ((nodeCNF e (branch G j H false)).formulas ⟹ []) →
      PTK.Realizes π₁ hyps d s₁ ((nodeCNF e (branch G j H true)).formulas ⟹ []) →
      PTK.Realizes ρ hyps d (s₀ + s₁ + nodeCost k M) ((nodeCNF e G).formulas ⟹ [])} :=
  ⟨_, fun {k α M d i s₀ s₁ hyps} hf hjk hGM hGk hd h₀ h₁ => by
    /-- Step 4: the hypotheses of the local branching lemma. Every petal $C\setminus H$ comes
    with its clause $C\subseteq H\cup(C\setminus H)$ of the node; the clauses of the heart
    child are clauses of the node or the heart, those of the petal child are clauses of the
    node or petals (the reduction only deletes clauses). -/
    have hC : ∀ PC ∈ petalPairs e G j H,
        Formula.clause PC.2 ∈ (nodeCNF e G).formulas ∧ PC.2 ⊆ clauseOf e H ++ PC.1 := by
      intro PC hPC
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hPC
      rw [Finset.mem_toList] at hC
      exact ⟨mem_formulas_nodeCNF.2 ⟨C, (mem_fam.1 hC).1, rfl⟩, clauseOf_subset_append e C H⟩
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
        ((petalPairs e G j H).map fun PC => Formula.clause PC.1) ++
          (nodeCNF e G).formulas := by
      intro A hA
      obtain ⟨C, hC, rfl⟩ := mem_formulas_nodeCNF.1 hA
      rw [List.mem_append]
      rcases Finset.mem_union.1 (minimal_subset (G ∪ added G j H true) hC) with hCG | hCP
      · exact Or.inr (mem_formulas_nodeCNF.2 ⟨C, hCG, rfl⟩)
      · rw [added_true, petals, Finset.mem_image] at hCP
        obtain ⟨C', hC', rfl⟩ := hCP
        exact Or.inl (List.mem_map.2
          ⟨_, List.mem_map_of_mem (Finset.mem_toList.2 hC'), rfl⟩)
    have hk' : (clauseOf e H).length ≤ k := by
      rw [length_clauseOf, hf.2.2.1]
      omega
    have hPk : ∀ PC ∈ petalPairs e G j H, PC.1.length ≤ k := by
      intro PC hPC
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hPC
      rw [Finset.mem_toList] at hC
      rw [length_clauseOf]
      exact (Finset.card_le_card Finset.sdiff_subset).trans ((mem_fam.1 hC).2.1.le.trans hjk)
    have hΓd : depthList (nodeCNF e G).formulas ≤ d :=
      (PTK.depthList_formulas_le _).trans hd
    /-- Step 5: the local branching lemma refutes the node, with an additive overhead of at
    most $P_{\rm node}(k,M)$. -/
    have hstep := PTK.Realizes.branch_node hC h₀ hΓ₀ h₁ hΓ₁ hk' hPk hd hΓd
    have hover : 8 * (sizeList (nodeCNF e G).formulas + (2 * k + 1) *
        ((petalPairs e G j H).length + 1) + 2) ^ 3 ≤ nodeCost k M := by
      refine branch_overhead_le (sizeList_formulas_nodeCNF_le hGk) hGM ?_
      rw [petalPairs, List.length_map, Finset.length_toList]
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hGM
    exact hstep.mono_bounds le_rfl (Nat.add_le_add_left hover _)⟩

/-- The generator of `nodeStep.pack`. -/
noncomputable def nodeStep.gen (e : L → Lit n) (G : Finset (Finset L)) (j : ℕ) (H : Finset L)
    (π₀ π₁ : PTK.Derivation (Fin n)) : PTK.Derivation (Fin n) :=
  (nodeStep.pack e G j H π₀ π₁).1

@[blueprint "uni:realizes-node-step"
  (statement := /-- \emph{The node step of the tree refutation, as a generator.} Let
    $\mathcal G$ be a node with at most $M$ clauses of at most $k$ literals and with a flower of
    heart $H$ in the layer $j\le k$, and let $d\ge2$. If $\pi_0$ realizes
    $\mathsf{PTK}[d,s_0]\vdash_{\mathcal H}\Gamma_{\mathcal G_0}\Rightarrow$ for the heart
    child $\mathcal G_0$ and $\pi_1$ realizes
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_{\mathcal G_1}\Rightarrow$ for the petal child
    $\mathcal G_1$, then the generator of one node, applied to the heart, the pairs (petal,
    clause), the clause formulas of the three nodes and $\pi_0,\pi_1$, realizes
    $\mathsf{PTK}[d,\ s_0+s_1+P_{\rm node}(k,M)]\vdash_{\mathcal H}
    \Gamma_{\mathcal G}\Rightarrow$. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.node_step (e : L → Lit n) {G : Finset (Finset L)}
    {j : ℕ} {H : Finset L} {π₀ π₁ : PTK.Derivation (Fin n)} {k α M d i s₀ s₁ : ℕ}
    {hyps : Set (Sequent (Fin n))} (hf : IsFlower α G j i H) (hjk : j ≤ k) (hGM : G.card ≤ M)
    (hGk : ∀ C ∈ G, C.card ≤ k) (hd : 2 ≤ d)
    (h₀ : PTK.Realizes π₀ hyps d s₀ ((nodeCNF e (branch G j H false)).formulas ⟹ []))
    (h₁ : PTK.Realizes π₁ hyps d s₁ ((nodeCNF e (branch G j H true)).formulas ⟹ [])) :
    PTK.Realizes (nodeStep.gen e G j H π₀ π₁) hyps d (s₀ + s₁ + nodeCost k M)
      ((nodeCNF e G).formulas ⟹ []) :=
  (nodeStep.pack e G j H π₀ π₁).2 hf hjk hGM hGk hd h₀ h₁

/-- The generator of the node step is the generator of one node of `TreeNode.lean` on the list
data of the node. -/
theorem nodeStep.gen_eq (e : L → Lit n) (G : Finset (Finset L)) (j : ℕ) (H : Finset L)
    (π₀ π₁ : PTK.Derivation (Fin n)) :
    nodeStep.gen e G j H π₀ π₁ =
      PTK.branchNode.gen (clauseOf e H) (petalPairs e G j H) (nodeCNF e G).formulas
        (nodeCNF e (branch G j H false)).formulas (nodeCNF e (branch G j H true)).formulas
        π₀ π₁ := rfl

end TC0SubExp.Sparsification
