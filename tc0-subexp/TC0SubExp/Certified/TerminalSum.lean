import TC0SubExp.Certified.TerminalLeaf

/-!
# The certified layer: the terminal expansion, the sum over the indices

Theorem module: `Certified.terminal_core`, the derivation of
`[[P]] = ∑_λ [[G_{r,λ}]]` with the cost a polynomially bounded function of one budget
(`TC0SubExp.Certified.Terminal` chooses the budget). Steps: `orb_core` and
`[[P]] = [[Φ]] · [[W]]`; scalar distributivity for `ε` and for `[[Φ]]` over the sum over
`Λ`; for every index its leaf (`leaf_zero` if some orbit has no record in the direction of
the index, `leaf_expand` and `leaf_reindex` otherwise); the reindexing of the sum from the
indices to the tuples of length one. Operation depth `8`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Cert Certified Kernel Lift

universe u₁ u₂ u₃

namespace Certified

open Atlas

@[blueprint "aux:certified-terminal-enum-empty"
  (statement := /-- The enumeration of an empty type is the empty list. -/)]
theorem enum_eq_nil {α : Type*} [FinEnum α] [IsEmpty α] : enum α = [] := by
  exact List.eq_nil_iff_forall_not_mem.2 fun a _ => isEmptyElim a

/-- **The terminal expansion, with a budget.** -/
@[blueprint "aux:certified-terminal-core"
  (statement := /-- \textbf{The derivation of the terminal expansion.} There is a
    polynomially bounded $p$ such that for every Boolean incidence network with an atlas
    (words in $[L]^d$), family of adapted permutations, cutoffs
    $w_\omega\ge\mathrm{bud}(d_\omega)$ with index set $\Lambda$, directions
    $\lambda\mapsto s(\lambda)$, bound $S_{\max}$ for the sizes of the representations of the
    tuples of length one, every $c\ge8$ and every budget
    $B\ge2^{2^{d+1}},\ |\Lambda|+1,\ S_{\max}+2,\ N_{\mathrm{cells}}+1,\ |[\![P]\!]|+2$:
    $$\mathsf{Cert}[c,\ p(B)]\vdash\ \Rightarrow
      [\![P]\!]=\sum\bigl([\![G_{r,\lambda}]\!]\bigr)_{\lambda\in\Lambda}.$$
    Steps: (1) $[\![P]\!]=[\![\Phi]\!]\cdot[\![W]\!]$ and the orbit-labelled decomposition;
    (2) scalar distributivity:
    $[\![P]\!]=\sum([\![\Phi]\!]\cdot(\underline\varepsilon\cdot[\![A_\lambda]\!]))_\lambda$;
    (3) every leaf: if some orbit has no record for $\lambda$ in the direction
    $s(\lambda)$ the leaf is $\sum()$, the expression of its representation without terms;
    otherwise the representation has a term, so that $L$, the number of records and
    $2^{|X_g|}$ are at most $4S_{\max}+1$, and the leaf is expanded over the records and
    its block products are replaced by the tables; (4) the sum over $\Lambda$ is reindexed
    by the tuples of length one. -/)]
theorem terminal_core : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V]
    [DecidableEq E] (N : Network U V E) (d L : ℕ) (A : Atlas.Atlas N.toBigraph d L)
    [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    [FinEnum ↥(A.globalIndex w)]
    [FinEnum (Tuple ↥(A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)]
    (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] [∀ lam : ↥(A.globalIndex w),
      FinEnum ↥(A.records (dir (Tuple.single lam)) lam.1)]
    (Smax c B : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) →
    (∀ lam, (N.tupleRep A π (dir lam) [] (fun p => (lam p).1)).size ≤ Smax) → 8 ≤ c →
    2 ^ 2 ^ (d + 1) ≤ B → Fintype.card ↥(A.globalIndex w) + 1 ≤ B → Smax + 2 ≤ B →
    A.numCells + 1 ≤ B → N.targetExpr.size + 2 ≤ B →
    Derives H c (p B) ([] ⟹ᶜ [.eq N.targetExpr (N.flatExpr A π w [] dir)]) := by
  obtain ⟨po, hpo, horb⟩ := orb_core
  obtain ⟨pz, hpz, hzero⟩ := leaf_zero
  obtain ⟨pe, hpe, hexp⟩ := leaf_expand
  refine ⟨?p, ?hp, ?main⟩
  case main =>
    intro U V E _ _ _ _ _ _ _ _ _ N d L A _ π w _ _ dir iR iRec Smax c B H hπ hw hS hc hT hΛ hSm hNc
      hP
    let _ : ∀ lam : ↥(A.globalIndex w), FinEnum ↥(A.tupleRecords (dir (Tuple.single lam))
        (Tuple.single lam.1)) := fun lam => iR (Tuple.single lam)
    let _ : ∀ lam : ↥(A.globalIndex w), FinEnum ↥(A.records (dir (Tuple.single lam))
        ((Tuple.single lam.1 : Tuple A.Index 0) default)) := iRec
    have hB : 1 ≤ B := le_trans Nat.one_le_two_pow hT
    have p0 : 1 ≤ B ^ 5 := Nat.one_le_pow _ _ hB
    have p1 : B ≤ B ^ 5 := Nat.le_self_pow (by norm_num) B
    have p2 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right hB (by norm_num)
    have p3 : B ^ 3 ≤ B ^ 5 := Nat.pow_le_pow_right hB (by norm_num)
    have p4 : B ^ 4 ≤ B ^ 5 := Nat.pow_le_pow_right hB (by norm_num)
    /- sizes -/
    have hsP : N.targetExpr.size = N.phiExpr.size + (Network.wireExpr E).size + 1 := by
      simp only [Network.targetExpr, Expr.size]
    have hΦ0 := N.phiExpr.size_pos
    have hW0 := (Network.wireExpr E).size_pos
    have hn : Fintype.card A.Orbit ≤ B := A.card_orbit_le_numCells.trans (by omega)
    have hn' : (enum A.Orbit).length ≤ B := by rw [length_enum]; exact hn
    have hΛ' : (enum ↥(A.globalIndex w)).length ≤ B := by rw [length_enum]; omega
    have hε : (Expr.const A.globalSign : Expr (E ⊕ E)).size ≤ 3 :=
      Atlas.Atlas.size_const_le (by rw [A.natAbs_globalSign])
    have hTT : 2 ^ 2 ^ (d + 1) * ((2 ^ 2 ^ (d + 1)) ^ 2 + 2) ≤ 3 * B ^ 3 := by
      have h1 : 2 ^ 2 ^ (d + 1) * ((2 ^ 2 ^ (d + 1)) ^ 2 + 2) ≤ B * (B ^ 2 + 2) :=
        Nat.mul_le_mul hT (Nat.add_le_add_right (Nat.pow_le_pow_left hT 2) 2)
      have h2 : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
      have h3 : B * (B ^ 2 + 2) = B ^ 3 + 2 * B := by ring
      omega
    have hA : ∀ (lam : A.Index) (ω : A.Orbit), (A.orbitCoeffExpr ω (lam ω)).size ≤ 3 * B ^ 3 :=
      fun lam ω => (A.size_orbitCoeffExpr_le ω _).trans hTT
    have hh : ∀ (s : Fin d) (lam : A.Index) (ω : A.Orbit) (r : OrbitRec (A.orbitDim ω))
        (g : Fin L), (A.blockTermExpr π s lam ω r g).size ≤ 3 * B ^ 3 :=
      fun s lam ω r g => (A.size_blockTermExpr_le π s lam ω r g).trans hTT
    have hco : ∀ lam : A.Index, (A.coeffExpr lam).size ≤ 3 * B ^ 4 + 1 := fun lam => by
      have h1 := sizeList_map_le (enum A.Orbit) (fun ω => A.orbitCoeffExpr ω (lam ω))
        (3 * B ^ 3) (fun ω _ => hA lam ω)
      have h2 := Nat.mul_le_mul_right (3 * B ^ 3) hn'
      have h3 : B * (3 * B ^ 3) = 3 * B ^ 4 := by ring
      simp only [Atlas.Atlas.coeffExpr, Expr.size]
      omega
    have hLb : Expr.sizeList ((enum ↥(A.globalIndex w)).map fun lam => A.coeffExpr lam.1)
        ≤ 4 * B ^ 5 := by
      have h1 := sizeList_map_le (enum ↥(A.globalIndex w)) (fun lam => A.coeffExpr lam.1)
        (3 * B ^ 4 + 1) (fun lam _ => hco lam.1)
      have h2 := Nat.mul_le_mul_right (3 * B ^ 4 + 1) hΛ'
      have h3 : B * (3 * B ^ 4 + 1) = 3 * B ^ 5 + B := by ring
      omega
    have hLb2 : Expr.sizeList ((enum ↥(A.globalIndex w)).map fun lam =>
        Expr.mul (.const A.globalSign) (A.coeffExpr lam.1)) ≤ 8 * B ^ 5 := by
      have h1 := sizeList_map_le (enum ↥(A.globalIndex w))
        (fun lam => Expr.mul (.const A.globalSign) (A.coeffExpr lam.1))
        (3 * B ^ 4 + 5) (fun lam _ => by
          have := hco lam.1
          simp only [Expr.size] at hε ⊢
          omega)
      have h2 := Nat.mul_le_mul_right (3 * B ^ 4 + 5) hΛ'
      have h3 : B * (3 * B ^ 4 + 5) = 3 * B ^ 5 + 5 * B := by ring
      omega
    have hsb : (A.orbSumExpr w).size = (Expr.const A.globalSign : Expr (E ⊕ E)).size
        + (Expr.sizeList ((enum ↥(A.globalIndex w)).map fun lam => A.coeffExpr lam.1) + 1)
        + 1 := by
      simp only [Atlas.Atlas.orbSumExpr, Expr.size]
    /- operation depths -/
    have dΦ := N.opDepth_phiExpr_le
    have dW : (Network.wireExpr E).opDepth ≤ 1 := by
      have : Expr.opDepthList ((enum E).map Network.wireTab) ≤ 0 :=
        opDepthList_map_le _ _ fun e _ => le_of_eq rfl
      simp only [Network.wireExpr, Expr.opDepth]
      omega
    have dco : ∀ lam : A.Index, (A.coeffExpr lam).opDepth ≤ 1 := fun lam => by
      have : Expr.opDepthList ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (lam ω)) ≤ 0 :=
        opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
      simp only [Atlas.Atlas.coeffExpr, Expr.opDepth]
      omega
    have dLb : Expr.opDepthList ((enum ↥(A.globalIndex w)).map fun lam => A.coeffExpr lam.1)
        ≤ 1 := opDepthList_map_le _ _ fun lam _ => dco lam.1
    have dLb2 : Expr.opDepthList ((enum ↥(A.globalIndex w)).map fun lam =>
        Expr.mul (.const A.globalSign) (A.coeffExpr lam.1)) ≤ 2 :=
      opDepthList_map_le _ _ fun lam _ => by
        have := dco lam.1
        simp only [Expr.opDepth]
        omega
    have dLb3 : Expr.opDepthList ((enum ↥(A.globalIndex w)).map fun lam =>
        Expr.mul N.phiExpr (.mul (.const A.globalSign) (A.coeffExpr lam.1))) ≤ 3 :=
      opDepthList_map_le _ _ fun lam _ => by
        have := dco lam.1
        simp only [Expr.opDepth]
        omega
    have dob : (A.orbSumExpr w).opDepth ≤ 3 := by
      simp only [Atlas.Atlas.orbSumExpr, Expr.opDepth]
      omega
    /- (1) the orbit-labelled decomposition -/
    have o1 := horb U V E N.toBigraph d L A w c (80 * B ^ 5) H hw (by omega) (by omega)
      (by omega)
    have t1 := Derives.mul_left₀ N.phiExpr (W := 80 * B ^ 5) (by omega) o1 (by omega)
    /- (2) scalar distributivity -/
    have t2 : Derives H c (5002 * (80 * B ^ 5 + 1) * (80 * B ^ 5 + 2) ^ 2)
        ([] ⟹ᶜ [.eq (Expr.mul (.const A.globalSign) (.sum ((enum ↥(A.globalIndex w)).map
          fun lam => A.coeffExpr lam.1)))
          (.sum ((enum ↥(A.globalIndex w)).map fun lam =>
            Expr.mul (.const A.globalSign) (A.coeffExpr lam.1)))]) := by
      have h := Derives.mul_sum₀ (H := H) (c := c) (Expr.const A.globalSign)
        ((enum ↥(A.globalIndex w)).map fun lam => A.coeffExpr lam.1)
        (W := 80 * B ^ 5) (by omega) (by omega) (by simp only [Expr.opDepth]; omega)
      rw [List.map_map] at h
      exact h
    have t3 := Derives.mul_left₀ N.phiExpr (W := 80 * B ^ 5) (by omega) t2
      (by simp only [Expr.opDepth]; omega)
    have t4 : Derives H c (5002 * (80 * B ^ 5 + 1) * (80 * B ^ 5 + 2) ^ 2)
        ([] ⟹ᶜ [.eq (Expr.mul N.phiExpr (.sum ((enum ↥(A.globalIndex w)).map fun lam =>
          Expr.mul (.const A.globalSign) (A.coeffExpr lam.1))))
          (.sum ((enum ↥(A.globalIndex w)).map fun lam =>
            Expr.mul N.phiExpr (.mul (.const A.globalSign) (A.coeffExpr lam.1))))]) := by
      have h := Derives.mul_sum₀ (H := H) (c := c) N.phiExpr
        ((enum ↥(A.globalIndex w)).map fun lam =>
          Expr.mul (.const A.globalSign) (A.coeffExpr lam.1))
        (W := 80 * B ^ 5) (by omega) (by omega) (by omega)
      rw [List.map_map] at h
      exact h
    /- (3) every leaf -/
    have hper : ∀ lam : ↥(A.globalIndex w),
        Derives H c (pz (80 * B ^ 5) + 13 * (pe (80 * B ^ 5)
          + 600 * (80 * B ^ 5 + 1) ^ 2 * (80 * B ^ 5 + 4)))
        ([] ⟹ᶜ [.eq (Expr.mul N.phiExpr (.mul (.const A.globalSign) (A.coeffExpr lam.1)))
          (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr]) := by
      intro lam
      by_cases hrec : ∀ ω : A.Orbit,
          (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)).Nonempty
      · /- the leaf has records -/
        have hS' : (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).size ≤ Smax :=
          hS (Tuple.single lam)
        have hto := BlockProduct.size_toExpr_le
          (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1))
        have hperm := N.perm_terms_tupleRep_nil A π (dir (Tuple.single lam)) (Tuple.single lam.1)
        have hsl : Expr.sizeList ((enum ↥(A.records (dir (Tuple.single lam)) lam.1)).map
            (N.terminalRep A π (dir (Tuple.single lam)) lam.1).termExpr)
            = Expr.sizeList ((enum ↥(A.tupleRecords (dir (Tuple.single lam))
                (Tuple.single lam.1))).map
                (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr) :=
          Lists.sizeList_perm hperm
        have hsz : (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr.size
            = Expr.sizeList ((enum ↥(A.tupleRecords (dir (Tuple.single lam))
                (Tuple.single lam.1))).map
                (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr)
              + 1 := by
          simp only [BlockProduct.toExpr, Expr.size]
          rfl
        have hterm : ∀ ρ : ↥(A.records (dir (Tuple.single lam)) lam.1),
            ((N.terminalRep A π (dir (Tuple.single lam)) lam.1).termExpr ρ).size ≤ 4 * B :=
          fun ρ => (Expr.size_le_sizeList (List.mem_map_of_mem
            (f := (N.terminalRep A π (dir (Tuple.single lam)) lam.1).termExpr)
            (mem_enum ρ))).trans (by omega)
        have htabs : ∀ ρ : ↥(A.records (dir (Tuple.single lam)) lam.1),
            Expr.sizeList ((List.finRange L).map fun g =>
              (N.terminalRep A π (dir (Tuple.single lam)) lam.1).tabExpr ρ g) ≤ 4 * B :=
          fun ρ => by
            have := hterm ρ
            simp only [BlockProduct.termExpr, Expr.size] at this
            omega
        have htab : ∀ (ρ : ↥(A.records (dir (Tuple.single lam)) lam.1)) (g : Fin L),
            ((N.terminalRep A π (dir (Tuple.single lam)) lam.1).tabExpr ρ g).size ≤ 4 * B :=
          fun ρ g => (Expr.size_le_sizeList (List.mem_map_of_mem
            (f := fun g => (N.terminalRep A π (dir (Tuple.single lam)) lam.1).tabExpr ρ g)
            (List.mem_finRange g))).trans (htabs ρ)
        have hR : Fintype.card ↥(A.records (dir (Tuple.single lam)) lam.1) ≤ 4 * B := by
          have h1 := Expr.length_le_sizeList ((enum ↥(A.records (dir (Tuple.single lam))
            lam.1)).map (N.terminalRep A π (dir (Tuple.single lam)) lam.1).termExpr)
          rw [List.length_map, length_enum] at h1
          omega
        obtain ⟨ρ₀, hρ₀⟩ : (A.records (dir (Tuple.single lam)) lam.1).Nonempty :=
          Fintype.piFinset_nonempty.2 hrec
        have hL : L ≤ 4 * B := by
          have h1 := Expr.length_le_sizeList ((List.finRange L).map fun g =>
            (N.terminalRep A π (dir (Tuple.single lam)) lam.1).tabExpr ⟨ρ₀, hρ₀⟩ g)
          rw [List.length_map, List.length_finRange] at h1
          exact h1.trans (htabs ⟨ρ₀, hρ₀⟩)
        have le := hexp U V E N d L A π (dir (Tuple.single lam)) lam.1 c (80 * B ^ 5) H hπ
          hrec hc (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun ω => (hA lam.1 ω).trans (by omega))
          (fun ω r g => (hh _ lam.1 ω r g).trans (by omega))
          (fun ρ g => (htab ρ g).trans (by omega))
        have lr := leaf_reindex (H := H) N A π (dir (Tuple.single lam)) (Tuple.single lam.1)
          (c := c) (W := 80 * B ^ 5) (by omega) (by omega)
        exact (le.eq_trans₀ lr).mono_cost (Nat.le_add_left _ _)
      · /- some orbit has no record: the leaf is zero and its representation has no term -/
        obtain ⟨ω₀, hω₀⟩ := not_forall.1 hrec
        have h0 := Finset.not_nonempty_iff_eq_empty.1 hω₀
        have hempty : A.tupleRecords (dir (Tuple.single lam)) (Tuple.single lam.1) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.1 fun hne => hω₀ (Fintype.piFinset_nonempty.1
            (Fintype.piFinset_nonempty.1 hne default) ω₀)
        have : IsEmpty ↥(A.tupleRecords (dir (Tuple.single lam)) (Tuple.single lam.1)) :=
          Finset.isEmpty_coe_sort.2 hempty
        have hto : (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr
            = Expr.sum [] := by
          change Expr.sum ((enum ↥(A.tupleRecords (dir (Tuple.single lam))
            (Tuple.single lam.1))).map
              (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).termExpr)
            = Expr.sum []
          rw [enum_eq_nil]
          rfl
        rw [hto]
        exact (hzero U V E N d L A π (dir (Tuple.single lam)) lam.1 ω₀ c (80 * B ^ 5) H hπ h0
          (by omega) (by have := hco lam.1; omega)).mono_cost (Nat.le_add_right _ _)
    have t5 := Derives.congr_sum₀ (H := H) (c := c) (enum ↥(A.globalIndex w))
      (fun lam => Expr.mul N.phiExpr (.mul (.const A.globalSign) (A.coeffExpr lam.1)))
      (fun lam => (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr)
      (W := 80 * B ^ 5) (by omega) (fun lam _ => hper lam)
      (by
        have h2 : Expr.opDepthList ((enum ↥(A.globalIndex w)).map fun lam =>
            (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr) ≤ 3 :=
          opDepthList_map_le _ _ fun lam _ => BlockProduct.opDepth_toExpr_le _
        omega)
    /- (4) from the indices to the tuples of length one -/
    have hbij : Function.Bijective (Tuple.single :
        ↥(A.globalIndex w) → Tuple ↥(A.globalIndex w) ([] : List (Finset (E ⊕ E))).length) :=
      ⟨fun a b h => congrFun h (default : Leaf 0),
        fun lam' => ⟨lam' (default : Leaf 0), funext fun p =>
          congrArg lam' (Subsingleton.elim (α := Leaf 0) _ _)⟩⟩
    have hperm6 : ((enum ↥(A.globalIndex w)).map fun lam =>
        (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr).Perm
        ((enum (Tuple ↥(A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)).map
          fun lam' => (N.tupleRep A π (dir lam') [] (fun p => (lam' p).1)).toExpr) := by
      have h := (perm_map_enum_of_bijective _ hbij).map fun lam' :
          Tuple ↥(A.globalIndex w) ([] : List (Finset (E ⊕ E))).length =>
        (N.tupleRep A π (dir lam') [] (fun p => (lam' p).1)).toExpr
      rw [List.map_map] at h
      exact h
    have hsz6 : Expr.sizeList ((enum ↥(A.globalIndex w)).map fun lam =>
        (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr) ≤ 4 * B ^ 5 := by
      have h1 := sizeList_map_le (enum ↥(A.globalIndex w))
        (fun lam => (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr)
        (4 * B) (fun lam _ => by
          have h2 := BlockProduct.size_toExpr_le
            (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1))
          have h3 : (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).size ≤ Smax :=
            hS (Tuple.single lam)
          omega)
      have h4 := Nat.mul_le_mul_right (4 * B) hΛ'
      have h5 : B * (4 * B) = 4 * B ^ 2 := by ring
      omega
    have t6 := Derives.sum_perm₀ (H := H) (c := c) hperm6 (W := 80 * B ^ 5) (by omega)
      (by
        have h2 : Expr.opDepthList ((enum ↥(A.globalIndex w)).map fun lam =>
            (N.tupleRep A π (dir (Tuple.single lam)) [] (Tuple.single lam.1)).toExpr) ≤ 3 :=
          opDepthList_map_le _ _ fun lam _ => BlockProduct.opDepth_toExpr_le _
        exact le_trans (Nat.add_le_add_right h2 3) (by omega))
    exact ((((t1.eq_trans₀ t3).eq_trans₀ t4).eq_trans₀ t5).eq_trans₀ t6)
  case hp =>
    repeat first
      | assumption
      | exact Order.PolyBdd.id
      | exact Order.PolyBdd.const _
      | apply Order.PolyBdd.pow
      | apply Order.PolyBdd.mul
      | apply Order.PolyBdd.add
      | apply polyBdd_comp

end Certified

end TC0SubExp
