import TC0SubExp.Proof.Threshold
import TC0SubExp.Proof.BranchDefs

/-!
# Local branching (`lem:branch`, Appendix B) and clauses as antecedent formulas

Theorem module on the definitions of `TC0SubExp.Defs.PTK` and `TC0SubExp.Proof.BranchDefs`.

## The form of `lem:branch`

A context of clauses is a list `Γ` of **antecedent formulas** (a clause `C` is the disjunction
`⋁C = thr 1 C` of its literals, `Formula.clause`), and it is refuted by deriving `Γ ⟹`. In this
form the overhead of a branching step is **additive**:

* `PTK.Derives.branch` (**`lem:branch`**): let `H` (the heart) and `P₁, …, P_t` (the petals) be
  lists of formulas such that for every `i` the context `Γ` contains a disjunction `⋁Cᵢ` with
  `Cᵢ ⊆ H ∪ Pᵢ`, and let `U` be a list of units falsifying `H` (each `u ∈ U` is `¬h` or the
  complement of some `h ∈ H`). From derivations of `⋁H, Γ ⟹ Δ` (size `s₁`) and of
  `⋁P₁, …, ⋁P_t, U, Γ ⟹ Δ` (size `s₂`), both of depth `≤ d`, one gets `Γ ⟹ Δ` with depth `d`
  (**no new depth**: the cut formulas are the clause formulas of the two children) and size
  `s₁ + s₂ + (t + |U| + 1)(8 N² + 24 N)`, where `N` bounds the size of the frame
  `⋁P₁, …, ⋁P_t, U, Γ ⟹ ⋁H, Δ`. Each child derivation is used once. The antecedents of the two
  children may be arbitrary sublists (list inclusion), so that subsumed clauses may have been
  deleted in the children.
* `PTK.Derives.branch_clauses`: the same for clauses of literals of width `≤ k`, with the closed
  bound `s₁ + s₂ + 8 (|Γ ⟹ Δ| + (2k+1)(t+1) + 2|U| + 1)³` and depth `d ≥ 2`.
* `PTK.Derives.branch_node`: the case `Δ = ∅`, `U = ∅`, i.e. one node of the sparsification tree:
  refutations `Γ₁ ⟹` and `Γ₂ ⟹` of the heart child and of the petal child give the refutation
  `Γ ⟹` of the node, of size `s₁ + s₂ + 8 (|Γ| + (2k+1)(t+1) + 2)³`.

## Hypothesis sequents and antecedent formulas

`PTK.Refutation F` refutes a CNF from the **hypothesis sequents** `⟹ ℓ₁, …, ℓ_k` of its clauses.
The two conventions are related by:

* `PTK.Derives.discharge_or`, `PTK.exists_refutation_of_clauses` (antecedent formulas to
  hypotheses, additive): if `⋁C₁, …, ⋁C_m, Γ ⟹ Δ` is derivable and every `⟹ Cᵢ` is derivable
  from the hypotheses, then `Γ ⟹ Δ` is derivable (`m` cuts).
* `PTK.Derives.addCtx` (deduction theorem), `PTK.Derives.or_of_hyps`,
  `PTK.Refutation.derives_formulas` (hypotheses to antecedent formulas, **multiplicative**):
  adding a context to every line of a derivation multiplies its size by a polynomial in the
  size of the context. This is applied once, at the leaves of a branching tree, not at every
  node.

The generic tool is `PTK.Derives.cut_list` (cut a list of antecedent formulas one by one).

The file was written as a skeleton: the main statements are proved from small auxiliary lemmas,
each with a `-- HINT:` comment recording the idea of its proof. No hole is left.
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Clause formulas -/

namespace Formula

variable {V : Type u}

-- HINT: `obtain ⟨v, b⟩ := l`, then `cases b <;> simp [ofLit]`.
@[blueprint "aux:branch-oflit-bounds"
  (statement := /-- A literal formula ($x$ or $\neg x$) has size at most $2$ and depth at most
    $1$. -/)]
lemma ofLit_bounds (l : V × Bool) : (ofLit l).size ≤ 2 ∧ (ofLit l).depth ≤ 1 := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [ofLit]

@[blueprint "aux:branch-ofclause-length"
  (statement := /-- The list of the literal formulas of a clause has the length of the
    clause. -/)]
lemma length_ofClause (C : List (V × Bool)) : (ofClause C).length = C.length :=
  List.length_map _

@[blueprint "aux:branch-ofclause-subset"
  (statement := /-- If every literal of the clause $C$ occurs in the clause $D$, then every
    literal formula of $C$ is a literal formula of $D$. -/)]
lemma ofClause_subset {C D : List (V × Bool)} (h : C ⊆ D) : ofClause C ⊆ ofClause D :=
  List.map_subset _ h

@[blueprint "aux:branch-ofclause-append"
  (statement := /-- The literal formulas of a concatenation of two clauses are the literal
    formulas of the first followed by those of the second. -/)]
lemma ofClause_append (C D : List (V × Bool)) : ofClause (C ++ D) = ofClause C ++ ofClause D :=
  List.map_append

-- HINT: induction on `C`. `nil`: `simp [ofClause]`. `cons l C ih`:
-- `have h := (ofLit_bounds l).1`, then
-- `simp only [ofClause, List.map_cons, sizeList_cons, List.length_cons] at ih ⊢` and `omega`.
@[blueprint "aux:branch-ofclause-size"
  (statement := /-- The literal formulas of a clause with $k$ literals have total size at most
    $2k$. -/)]
lemma sizeList_ofClause_le (C : List (V × Bool)) : sizeList (ofClause C) ≤ 2 * C.length := by
  induction C with
  | nil => simp [ofClause]
  | cons l C ih =>
    have h := (ofLit_bounds l).1
    simp only [ofClause, List.map_cons, sizeList_cons, List.length_cons] at ih ⊢
    omega

-- HINT: `rw [depthList_le_iff]`; `intro A hA`; `unfold ofClause at hA`;
-- `obtain ⟨l, -, rfl⟩ := List.mem_map.1 hA`; `exact (ofLit_bounds l).2`.
@[blueprint "aux:branch-ofclause-depth"
  (statement := /-- The literal formulas of a clause have depth at most $1$. -/)]
lemma depthList_ofClause_le (C : List (V × Bool)) : depthList (ofClause C) ≤ 1 := by
  rw [depthList_le_iff]
  intro A hA
  unfold ofClause at hA
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hA
  exact (ofLit_bounds l).2

@[blueprint "aux:branch-clause-size-eq"
  (statement := /-- $|\bigvee C|=1+\sum_{\ell\in C}|\ell|$. -/)]
lemma size_clause (C : List (V × Bool)) : (clause C).size = sizeList (ofClause C) + 1 :=
  size_thr 1 (ofClause C)

@[blueprint "aux:branch-clause-depth-eq"
  (statement := /-- $\mathrm{dp}(\bigvee C)=1+\max_{\ell\in C}\mathrm{dp}(\ell)$. -/)]
lemma depth_clause (C : List (V × Bool)) : (clause C).depth = depthList (ofClause C) + 1 :=
  depth_thr 1 (ofClause C)

-- HINT: `rw [size_clause]`, `have h := sizeList_ofClause_le C`, `omega`.
@[blueprint "aux:branch-clause-size"
  (statement := /-- The clause formula of a clause with $k$ literals has size at most
    $2k+1$. -/)]
lemma size_clause_le (C : List (V × Bool)) : (clause C).size ≤ 2 * C.length + 1 := by
  rw [size_clause]
  have h := sizeList_ofClause_le C
  omega

-- HINT: `rw [depth_clause]`, `have h := depthList_ofClause_le C`, `omega`.
@[blueprint "aux:branch-clause-depth"
  (statement := /-- A clause formula has depth at most $2$. -/)]
lemma depth_clause_le (C : List (V × Bool)) : (clause C).depth ≤ 2 := by
  rw [depth_clause]
  have h := depthList_ofClause_le C
  omega

-- HINT: `cases b <;> simp [ofLit]`.
@[blueprint "aux:branch-oflit-compl"
  (statement := /-- Of two complementary literals $x$, $\neg x$, one is the negation of the
    other (as formulas). -/)]
lemma ofLit_compl (v : V) (b : Bool) :
    ofLit (v, b) = neg (ofLit (v, !b)) ∨ ofLit (v, !b) = neg (ofLit (v, b)) := by
  cases b <;> simp [ofLit]

-- HINT: induction on `Ps`. `nil`: `simp`. `cons P Ps ih`:
-- `have h1 := size_clause_le P`, `have h2 := h P List.mem_cons_self`,
-- `have h3 := ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)`, then
-- `simp only [List.map_cons, sizeList_cons, List.length_cons, Nat.add_mul, Nat.one_mul]` and
-- `omega`.
@[blueprint "aux:branch-map-clause-size"
  (statement := /-- The clause formulas of $t$ clauses of width at most $k$ have total size at
    most $t(2k+1)$. -/)]
lemma sizeList_map_clause_le {Ps : List (List (V × Bool))} {k : ℕ} (h : ∀ P ∈ Ps, P.length ≤ k) :
    sizeList (Ps.map clause) ≤ Ps.length * (2 * k + 1) := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    have h1 := size_clause_le P
    have h2 := h P List.mem_cons_self
    have h3 := ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
    simp only [List.map_cons, sizeList_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- HINT: `rw [depthList_le_iff]`; `intro A hA`; `obtain ⟨P, -, rfl⟩ := List.mem_map.1 hA`;
-- `exact depth_clause_le P`.
@[blueprint "aux:branch-map-clause-depth"
  (statement := /-- A list of clause formulas has depth at most $2$. -/)]
lemma depthList_map_clause_le (Ps : List (List (V × Bool))) : depthList (Ps.map clause) ≤ 2 := by
  rw [depthList_le_iff]
  intro A hA
  obtain ⟨P, -, rfl⟩ := List.mem_map.1 hA
  exact depth_clause_le P

end Formula

/-! ### Sequents with a context -/

namespace Sequent

variable {V : Type u}

@[simp, blueprint "aux:branch-addctx-mk"
  (statement := /-- $(\Gamma\Rightarrow\Delta)$ with the context $(\Gamma_0,\Delta_0)$ is
    $\Gamma,\Gamma_0\Rightarrow\Delta,\Delta_0$ (unfolding equation). -/)]
theorem addCtx_mk (Γ₀ Δ₀ Γ Δ : List (Formula V)) :
    (Γ ⟹ Δ).addCtx Γ₀ Δ₀ = (Γ ++ Γ₀ ⟹ Δ ++ Δ₀) := rfl

-- HINT: `simp only [Sequent.addCtx, Sequent.size, sizeList_append]`, then `omega`.
@[blueprint "aux:branch-addctx-size"
  (statement := /-- Adding the context $(\Gamma_0,\Delta_0)$ to a sequent $S$ increases its
    size by $|\Gamma_0|+|\Delta_0|$. -/)]
lemma size_addCtx (Γ₀ Δ₀ : List (Formula V)) (S : Sequent V) :
    (S.addCtx Γ₀ Δ₀).size = S.size + (sizeList Γ₀ + sizeList Δ₀) := by
  simp only [Sequent.addCtx, Sequent.size, sizeList_append]
  omega

-- HINT: `simp only [Sequent.addCtx, Sequent.depth, depthList_append] at hS ⊢`, then `omega`
-- (which knows `max`).
@[blueprint "aux:branch-addctx-depth"
  (statement := /-- If $S$, $\Gamma_0$ and $\Delta_0$ have depth at most $d$, so has $S$ with
    the context $(\Gamma_0,\Delta_0)$. -/)]
lemma depth_addCtx_le {Γ₀ Δ₀ : List (Formula V)} {S : Sequent V} {d : ℕ} (hS : S.depth ≤ d)
    (hΓ₀ : depthList Γ₀ ≤ d) (hΔ₀ : depthList Δ₀ ≤ d) : (S.addCtx Γ₀ Δ₀).depth ≤ d := by
  simp only [Sequent.addCtx, Sequent.depth, depthList_append] at hS ⊢
  omega

end Sequent

namespace PTK

variable {V : Type u} {hyps hyps' : Set (Sequent V)} {d s s₁ s₂ : ℕ} {Γ Δ : List (Formula V)}

/-! ### Cutting a list of antecedent formulas -/

-- HINT: the two sides differ by `3 * a * l + a ≥ 0`: `ring_nf`, then
-- `nlinarith [Nat.zero_le (a * l), Nat.zero_le a]` (or `have : 0 ≤ l * a := Nat.zero_le _`
-- and `nlinarith`).
@[blueprint "aux:branch-cut-list-size"
  (statement := /-- For natural numbers $s,t_A,S',l,N',a$:
    $t_A+s+3N'+2a+S'+l\cdot3N'\le s+(t_A+S')+(l+1)\cdot3(a+N')$. -/)]
lemma cutList_size_step (s tA S' l N' a : ℕ) :
    tA + s + 3 * N' + 2 * a + S' + l * (3 * N') ≤ s + (tA + S') + (l + 1) * (3 * (a + N')) := by
  ring_nf
  nlinarith [Nat.zero_le (a * l), Nat.zero_le a]

@[blueprint "lem:branch-cut-list"
  (statement := /-- \emph{Cutting a list of antecedent formulas.} Let $A_1,\dots,A_m$ be
    formulas with $\mathsf{PTK}[d,t_{A_i}]\vdash_{\mathcal H}\Gamma\Rightarrow A_i,\Delta$ for
    every $i$. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}A_1,\dots,A_m,\Gamma\Rightarrow\Delta$, then
    \[
      \mathsf{PTK}\Bigl[d,\ s+\sum_i t_{A_i}+m\cdot3\,|A_1,\dots,A_m,\Gamma\Rightarrow\Delta|\Bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow\Delta .
    \]
    The given derivation is used once, and the depth does not grow. -/)]
theorem Derives.cut_list (As : List (Formula V)) {t : Formula V → ℕ}
    (hAs : ∀ A ∈ As, Derives hyps d (t A) (Γ ⟹ A :: Δ)) (h : Derives hyps d s (As ++ Γ ⟹ Δ)) :
    Derives hyps d (s + (As.map t).sum + As.length * (3 * Sequent.size (As ++ Γ ⟹ Δ)))
      (Γ ⟹ Δ) := by
  /-- Induction on the list, for all $s$: cut the first formula $A$ (with the contexts of the
  two premises weakened to $A_2,\dots,A_m,\Gamma\Rightarrow\Delta$), then apply the induction
  hypothesis to the remaining formulas. -/
  induction As generalizing s with
  | nil => simpa using h
  | cons A As ih =>
    have h' : Derives hyps d s (A :: (As ++ Γ) ⟹ Δ) := h
    have hdep := h'.depth_le
    rw [Sequent.depth_cons_ante A (As ++ Γ) Δ] at hdep
    have c := (hAs A List.mem_cons_self).cut_of_subset (Γ := As ++ Γ) (Δ := Δ) h'
      (List.subset_append_right _ _) (List.Subset.refl _) (List.Subset.refl _)
      (List.Subset.refl _)
    have c' := ih (fun B hB => hAs B (List.mem_cons_of_mem _ hB))
      (c.mono_bounds (max_le le_rfl ((le_max_right _ _).trans hdep)) le_rfl)
    refine c'.mono_bounds le_rfl ?_
    have e : Sequent.size (A :: As ++ Γ ⟹ Δ) = A.size + Sequent.size (As ++ Γ ⟹ Δ) :=
      Sequent.size_cons_ante A (As ++ Γ) Δ
    rw [List.map_cons, List.sum_cons, List.length_cons, e]
    exact cutList_size_step s (t A) (As.map t).sum As.length (Sequent.size (As ++ Γ ⟹ Δ)) A.size

@[blueprint "lem:branch-cut-list-uniform"
  (statement := /-- \emph{Cutting a list of antecedent formulas, uniform size.} If
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\Gamma\Rightarrow A_i,\Delta$ for $i=1,\dots,m$ and
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}A_1,\dots,A_m,\Gamma\Rightarrow\Delta$, then
    $\mathsf{PTK}\bigl[d,\ s+m\,(t+3\,|A_1,\dots,A_m,\Gamma\Rightarrow\Delta|)\bigr]
    \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.cut_list_uniform (As : List (Formula V)) {t : ℕ}
    (hAs : ∀ A ∈ As, Derives hyps d t (Γ ⟹ A :: Δ)) (h : Derives hyps d s (As ++ Γ ⟹ Δ)) :
    Derives hyps d (s + As.length * (t + 3 * Sequent.size (As ++ Γ ⟹ Δ))) (Γ ⟹ Δ) := by
  refine (Derives.cut_list As (t := fun _ => t) hAs h).mono_bounds le_rfl (le_of_eq ?_)
  rw [sum_map_const]
  ring

/-! ### The local deductions of a branching step -/

-- HINT: `rw [sum_map_const]`, then `exact congrArg (· * t) (List.length_map _)`
-- (`(Rule.orL C Γ Δ).premises` is `C.map fun A => A :: Γ ⟹ Δ` by definition; alternatively
-- `simp [Rule.premises, sum_map_const]`).
@[blueprint "aux:branch-orl-premises-sum"
  (statement := /-- The rule disjunction left for a list of $m$ formulas has $m$ premises:
    a sum of $m$ equal terms $t$ over its premises is $m\,t$. -/)]
lemma orL_premises_sum (C Γ Δ : List (Formula V)) (t : ℕ) :
    ((Rule.orL C Γ Δ).premises.map fun _ => t).sum = C.length * t := by
  rw [sum_map_const]
  exact congrArg (· * t) (List.length_map _)

@[blueprint "lem:branch-or-sub"
  (statement := /-- \emph{A clause below heart and petal.} Let $C,H,P$ be lists of formulas
    such that every formula of $C$ occurs in $H$ or in $P$. Then, with $M=|H|+|P|$ (total
    sizes),
    $\mathsf{PTK}\bigl[\max(\mathrm{dp}(H),\mathrm{dp}(P))+1,\
    \mathrm{len}(C)\,(8M+9)+|C|+M+4\bigr]\vdash_{\mathcal H}
    \bigvee C\Rightarrow\bigvee P,\bigvee H$. -/)]
theorem Derives.or_of_subset_append {C H P : List (Formula V)} (hC : C ⊆ H ++ P) :
    Derives hyps (max (depthList H) (depthList P) + 1)
      (C.length * (8 * (sizeList H + sizeList P) + 9) +
        (sizeList C + (sizeList H + sizeList P) + 4))
      ([Formula.or C] ⟹ [Formula.or P, Formula.or H]) := by
  /-- For every $c\in C$: disjunction introduction gives $c\Rightarrow\bigvee H$ or
  $c\Rightarrow\bigvee P$; weaken to $c\Rightarrow\bigvee P,\bigvee H$. -/
  have prem : ∀ S ∈ (Rule.orL C [] [Formula.or P, Formula.or H]).premises,
      Derives hyps (max (depthList H) (depthList P) + 1)
        (8 * (sizeList H + sizeList P) + 9) S := by
    intro S hS
    have hS' : S ∈ C.map fun A => A :: [] ⟹ [Formula.or P, Formula.or H] := hS
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS'
    rcases List.mem_append.1 (hC hc) with hH | hP
    · have hcs := size_le_sizeList hH
      have hcd := depth_le_depthList hH
      have h0 : Derives hyps (max (depthList H) (depthList P) + 1) (6 * sizeList H + 6)
          ([c] ⟹ [Formula.or H]) := (Derives.or_intro hH).mono_bounds (by omega) le_rfl
      have h1 := h0.weaken_le (Γ' := [c]) (Δ' := [Formula.or P, Formula.or H])
        (L := 2 * (sizeList H + sizeList P) + 3) (List.Subset.refl _) (by simp)
        (by seq_arith) (by seq_arith)
      exact h1.mono_bounds le_rfl (by omega)
    · have hcs := size_le_sizeList hP
      have hcd := depth_le_depthList hP
      have h0 : Derives hyps (max (depthList H) (depthList P) + 1) (6 * sizeList P + 6)
          ([c] ⟹ [Formula.or P]) := (Derives.or_intro hP).mono_bounds (by omega) le_rfl
      have h1 := h0.weaken_le (Γ' := [c]) (Δ' := [Formula.or P, Formula.or H])
        (L := 2 * (sizeList H + sizeList P) + 3) (List.Subset.refl _) (by simp)
        (by seq_arith) (by seq_arith)
      exact h1.mono_bounds le_rfl (by omega)
  /-- Disjunction left on $\bigvee C$. -/
  have key := Derives.of_rule (hyps := hyps) (.orL C [] [Formula.or P, Formula.or H])
    (s := fun _ => 8 * (sizeList H + sizeList P) + 9) prem
  have hCd : depthList C ≤ max (depthList H) (depthList P) := by
    have h := depthList_le_of_subset hC
    rwa [depthList_append] at h
  have h1 := orL_premises_sum C [] [Formula.or P, Formula.or H]
    (8 * (sizeList H + sizeList P) + 9)
  have h2 : (Rule.orL C [] [Formula.or P, Formula.or H]).conclusion =
      ([Formula.or C] ⟹ [Formula.or P, Formula.or H]) := rfl
  rw [h1, h2] at key
  exact key.mono_bounds (by seq_arith) (by seq_arith)

@[blueprint "lem:branch-unit"
  (statement := /-- \emph{A unit falsifying the heart.} Let $H$ be a list of formulas of total
    size $n$ and let $u$ be a formula such that $u=\neg h$ or $h=\neg u$ for some $h\in H$.
    Then
    $\mathsf{PTK}[\mathrm{dp}(H)+1,\ 20\,n+10]\vdash_{\mathcal H}\ \Rightarrow u,\bigvee H$. -/)]
theorem Derives.unit_or {H : List (Formula V)} {u : Formula V}
    (hu : ∃ h ∈ H, u = neg h ∨ h = neg u) :
    Derives hyps (depthList H + 1) (20 * sizeList H + 10) ([] ⟹ [u, Formula.or H]) := by
  obtain ⟨h, hH, rfl | rfl⟩ := hu
  · /-- $u=\neg h$: disjunction introduction $h\Rightarrow\bigvee H$, then negation right. -/
    have hs := size_le_sizeList hH
    have hdp := depth_le_depthList hH
    have h0 : Derives hyps (depthList H + 1) (6 * sizeList H + 6) ([h] ⟹ [Formula.or H]) :=
      Derives.or_intro hH
    exact h0.negR.mono_bounds (by omega) (by seq_arith)
  · /-- $h=\neg u$: cut $\Rightarrow\neg u,u$ against $\neg u\Rightarrow\bigvee H$. -/
    have hs := size_le_sizeList hH
    have hdp := depth_le_depthList hH
    rw [size_neg] at hs
    rw [depth_neg] at hdp
    have e : Derives hyps (depthList H + 1) (4 * u.size + 3) ([] ⟹ [neg u, u]) :=
      (Derives.neg_ax_right u).mono_bounds (by omega) le_rfl
    have h0 : Derives hyps (depthList H + 1) (6 * sizeList H + 6)
        ([neg u] ⟹ [Formula.or H]) := Derives.or_intro hH
    have c := e.cut_le (Γ₁ := []) (Δ₁ := [u]) (Γ₂ := []) (Δ₂ := [Formula.or H]) (Γ := [])
      (Δ := [u, Formula.or H]) (L := u.size + sizeList H + 2) h0 (List.Subset.refl _)
      (List.Subset.refl _) (by simp) (by simp) (by seq_arith) (by seq_arith) (by seq_arith)
    exact c.mono_bounds le_rfl (by omega)

-- HINT: `have h1 := Nat.mul_le_mul_right (8 * M + 9) hl` (so `l * (8 * M + 9) ≤ c * (8 * M + 9)`),
-- `have h2 : (c + M + 4) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left h 2`, and
-- `c * (8 * M + 9) + (c + M + 4) ≤ 8 * (c + M + 4) ^ 2` by expanding:
-- `nlinarith [h1, h2, Nat.zero_le (c * c), Nat.zero_le (M * M), Nat.zero_le (c * M)]`.
@[blueprint "aux:branch-or-sub-size"
  (statement := /-- For natural numbers with $l\le c$ and $c+M+4\le N$:
    $l\,(8M+9)+(c+M+4)\le8N^2$. -/)]
lemma orSub_size_le {l c M N : ℕ} (hl : l ≤ c) (h : c + M + 4 ≤ N) :
    l * (8 * M + 9) + (c + M + 4) ≤ 8 * N ^ 2 := by
  have h1 := Nat.mul_le_mul_right (8 * M + 9) hl
  have h2 : (c + M + 4) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left h 2
  nlinarith [h1, h2, Nat.zero_le (c * c), Nat.zero_le (M * M), Nat.zero_le (c * M)]

-- HINT: termwise: `t * (8 * N ^ 2 + N + 3 * F) ≤ t * (8 * N ^ 2 + 24 * N)` and
-- `r * (20 * h + 10 + N + 3 * F') ≤ r * (8 * N ^ 2 + 24 * N)` by
-- `Nat.mul_le_mul_left _ (by omega)`, and `(t + r + 1) * X = t * X + r * X + X` with
-- `X = 8 * N ^ 2 + 24 * N` by `ring`; then `omega` (the products are atoms for `omega`).
@[blueprint "aux:branch-size"
  (statement := /-- For natural numbers with $F,F',G\le N$ and $h+1\le N$:
    $s_2+N+t\,(8N^2+N+3F)+r\,(20h+10+N+3F')+(s_1+N)+G\le
    s_1+s_2+(t+r+1)(8N^2+24N)$. -/)]
lemma branch_size_le (s₁ s₂ t r : ℕ) {N F F' h G : ℕ} (hF : F ≤ N) (hF' : F' ≤ N)
    (hh : h + 1 ≤ N) (hG : G ≤ N) :
    s₂ + N + t * (8 * N ^ 2 + N + 3 * F) + r * (20 * h + 10 + N + 3 * F') + (s₁ + N) + G ≤
      s₁ + s₂ + (t + r + 1) * (8 * N ^ 2 + 24 * N) := by
  have h1 : t * (8 * N ^ 2 + N + 3 * F) ≤ t * (8 * N ^ 2 + 24 * N) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : r * (20 * h + 10 + N + 3 * F') ≤ r * (8 * N ^ 2 + 24 * N) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : (t + r + 1) * (8 * N ^ 2 + 24 * N) =
      t * (8 * N ^ 2 + 24 * N) + r * (8 * N ^ 2 + 24 * N) + (8 * N ^ 2 + 24 * N) := by ring
  omega

@[blueprint "lem:branch"
  (statement := /-- \emph{Local branching (corrected form of the paper's Lemma, additive
    overhead).} Let $\Gamma,\Delta$ be lists of formulas, $H$ a list of formulas (the heart),
    $P_1,\dots,P_t$ lists of formulas (the petals) such that for every $i$ the list $\Gamma$
    contains a disjunction $\bigvee C_i$ with $C_i\subseteq H\cup P_i$, and $U$ a list of
    formulas each of which is $\neg h$, or satisfies $h=\neg u$, for some $h\in H$ (units
    falsifying the heart; $U$ may be empty). Let $N$ bound the size and $d$ the depth of the
    frame $\bigvee P_1,\dots,\bigvee P_t,U,\Gamma\Rightarrow\bigvee H,\Delta$. If
    \[
      \mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow\Delta_1,\qquad
      \mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\Gamma_2\Rightarrow\Delta_2
    \]
    with $\Gamma_1\subseteq\{\bigvee H\}\cup\Gamma$, $\Delta_1\subseteq\Delta$ (heart child) and
    $\Gamma_2\subseteq\{\bigvee P_1,\dots,\bigvee P_t\}\cup U\cup\Gamma$,
    $\Delta_2\subseteq\{\bigvee H\}\cup\Delta$ (petal child), then
    \[
      \mathsf{PTK}\bigl[d,\ s_1+s_2+(t+|U|+1)(8N^2+24N)\bigr]\vdash_{\mathcal H}
      \Gamma\Rightarrow\Delta .
    \]
    The overhead is additive, each child derivation is used once, and there is no new depth
    (the cut formulas are the formulas $\bigvee P_i$, $u$ and $\bigvee H$ of the frame). For
    $\Delta=\emptyset$ and clauses of literals this is the refutation of the parent context
    from refutations of the two children. -/)]
theorem Derives.branch {H U Γ₁ Δ₁ Γ₂ Δ₂ : List (Formula V)} {Ps : List (List (Formula V))}
    {N : ℕ} (hC : ∀ P ∈ Ps, ∃ C, Formula.or C ∈ Γ ∧ C ⊆ H ++ P)
    (hU : ∀ u ∈ U, ∃ h ∈ H, u = neg h ∨ h = neg u)
    (h₁ : Derives hyps d s₁ (Γ₁ ⟹ Δ₁)) (hΓ₁ : Γ₁ ⊆ Formula.or H :: Γ) (hΔ₁ : Δ₁ ⊆ Δ)
    (h₂ : Derives hyps d s₂ (Γ₂ ⟹ Δ₂)) (hΓ₂ : Γ₂ ⊆ Ps.map Formula.or ++ (U ++ Γ))
    (hΔ₂ : Δ₂ ⊆ Formula.or H :: Δ)
    (hd : Sequent.depth (Ps.map Formula.or ++ (U ++ Γ) ⟹ Formula.or H :: Δ) ≤ d)
    (hN : Sequent.size (Ps.map Formula.or ++ (U ++ Γ) ⟹ Formula.or H :: Δ) ≤ N) :
    Derives hyps d (s₁ + s₂ + (Ps.length + U.length + 1) * (8 * N ^ 2 + 24 * N)) (Γ ⟹ Δ) := by
  /-- Step 1: weaken the two children to $\bigvee H,\Gamma\Rightarrow\Delta$ and to the frame
  $\bigvee P_1,\dots,\bigvee P_t,U,\Gamma\Rightarrow\bigvee H,\Delta$ (two lines of size
  $\le N$). -/
  have w₁ : Derives hyps d (s₁ + N) (Formula.or H :: Γ ⟹ Δ) :=
    h₁.weaken_le hΓ₁ hΔ₁ (by seq_arith) (by seq_arith)
  have w₂ : Derives hyps d (s₂ + N)
      (Ps.map Formula.or ++ (U ++ Γ) ⟹ Formula.or H :: Δ) := h₂.weaken_le hΓ₂ hΔ₂ hd hN
  /-- Step 2: every petal follows from its clause when the heart fails:
  $U,\Gamma\Rightarrow\bigvee P_i,\bigvee H,\Delta$ by weakening
  $\bigvee C_i\Rightarrow\bigvee P_i,\bigvee H$. -/
  have hP : ∀ A ∈ Ps.map Formula.or,
      Derives hyps d (8 * N ^ 2 + N) (U ++ Γ ⟹ A :: Formula.or H :: Δ) := by
    intro A hA
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hA
    obtain ⟨C, hCΓ, hCsub⟩ := hC P hP
    have hPs := size_le_sizeList hA
    have hPd := depth_le_depthList hA
    have hCs := size_le_sizeList hCΓ
    have hCl := length_le_sizeList C
    have b := (Derives.or_of_subset_append (hyps := hyps) hCsub).mono_bounds (d' := d)
      (s' := 8 * N ^ 2) (by seq_arith) (orSub_size_le hCl (by seq_arith))
    exact b.weaken_le (List.cons_subset.2 ⟨List.mem_append_right _ hCΓ, List.nil_subset _⟩)
      (by simp) (by seq_arith) (by seq_arith)
  /-- Step 3: cut the petals $\bigvee P_1,\dots,\bigvee P_t$ out of the second child. -/
  have c₁ := Derives.cut_list_uniform (Ps.map Formula.or) hP w₂
  /-- Step 4: every unit follows when the heart fails: $\Gamma\Rightarrow u,\bigvee H,\Delta$;
  cut the units. -/
  have hUd : ∀ u ∈ U,
      Derives hyps d (20 * sizeList H + 10 + N) (Γ ⟹ u :: Formula.or H :: Δ) := by
    intro u hu
    have hus := size_le_sizeList hu
    have hud := depth_le_depthList hu
    have b := (Derives.unit_or (hyps := hyps) (hU u hu)).mono_bounds (d' := d) (by seq_arith)
      le_rfl
    exact b.weaken_le (List.nil_subset _) (by simp) (by seq_arith) (by seq_arith)
  have c₂ := Derives.cut_list_uniform U hUd c₁
  /-- Step 5: cut on the heart $\bigvee H$ against the first child. -/
  have c₃ := c₂.cut w₁
  refine c₃.mono_bounds le_rfl ?_
  rw [List.length_map]
  exact branch_size_le s₁ s₂ Ps.length U.length hN (by seq_arith) (by seq_arith) (by seq_arith)

/-! ### Local branching for clauses of literals -/

-- HINT: `have h1 := sizeList_map_clause_le hPk`, `have h2 := depthList_map_clause_le Ps`,
-- `have h3 := sizeList_ofClause_le U`, `have h4 := depthList_ofClause_le U`,
-- `have h5 := size_clause_le H`, `have h6 := depth_clause_le H`,
-- `have h7 : (2 * k + 1) * (Ps.length + 1) = Ps.length * (2 * k + 1) + (2 * k + 1) := by ring`,
-- then `simp only [Sequent.depth_mk, Sequent.size_mk, depthList_append, depthList_cons,`
-- `sizeList_append, sizeList_cons] at hd ⊢` and `constructor <;> omega` (`omega` treats the
-- product `Ps.length * (2 * k + 1)` as an atom).
@[blueprint "aux:branch-clause-frame"
  (statement := /-- For clauses $H,P_1,\dots,P_t$ of width at most $k$ and a clause $U$, the
    frame $\bigvee P_1,\dots,\bigvee P_t,U,\Gamma\Rightarrow\bigvee H,\Delta$ has depth at most
    $\max(2,\mathrm{dp}(\Gamma\Rightarrow\Delta))$ and size at most
    $|\Gamma\Rightarrow\Delta|+(2k+1)(t+1)+2\,\mathrm{len}(U)$. -/)]
lemma clauseFrame_bounds (H U : List (V × Bool)) (Ps : List (List (V × Bool))) {k d : ℕ}
    (hk : H.length ≤ k) (hPk : ∀ P ∈ Ps, P.length ≤ k) (hd2 : 2 ≤ d)
    (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Sequent.depth (Ps.map Formula.clause ++ (ofClause U ++ Γ) ⟹ Formula.clause H :: Δ) ≤ d ∧
      Sequent.size (Ps.map Formula.clause ++ (ofClause U ++ Γ) ⟹ Formula.clause H :: Δ) ≤
        Sequent.size (Γ ⟹ Δ) + (2 * k + 1) * (Ps.length + 1) + 2 * U.length := by
  have h1 := sizeList_map_clause_le hPk
  have h2 := depthList_map_clause_le Ps
  have h3 := sizeList_ofClause_le U
  have h4 := depthList_ofClause_le U
  have h5 := size_clause_le H
  have h6 := depth_clause_le H
  have h7 : (2 * k + 1) * (Ps.length + 1) = Ps.length * (2 * k + 1) + (2 * k + 1) := by ring
  simp only [Sequent.depth_mk, Sequent.size_mk, depthList_append, depthList_cons,
    sizeList_append, sizeList_cons] at hd ⊢
  constructor <;> omega

-- HINT: `have h : t + 1 ≤ (2 * k + 1) * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)`,
-- then `omega`.
@[blueprint "aux:branch-clause-count"
  (statement := /-- For natural numbers $t,r,k,S$:
    $t+r+1\le S+(2k+1)(t+1)+2r$. -/)]
lemma clauseFrame_count_le (t r k S : ℕ) : t + r + 1 ≤ S + (2 * k + 1) * (t + 1) + 2 * r := by
  have h : t + 1 ≤ (2 * k + 1) * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

-- HINT: `(t + r + 1) * X ≤ N * X` (`Nat.mul_le_mul_right _ h`) with `X = 8 * N ^ 2 + 24 * N`,
-- and `N * (8 * N ^ 2 + 24 * N) = 8 * N ^ 3 + 24 * N ^ 2 ≤ 8 * (N + 1) ^ 3`:
-- `calc _ ≤ N * (8 * N ^ 2 + 24 * N) := Nat.mul_le_mul_right _ h`
-- `  _ ≤ 8 * (N + 1) ^ 3 := by nlinarith [Nat.zero_le N]`.
@[blueprint "aux:branch-clause-size-le"
  (statement := /-- For natural numbers with $t+r+1\le N$:
    $(t+r+1)(8N^2+24N)\le8(N+1)^3$. -/)]
lemma branchClause_size_le (t r : ℕ) {N : ℕ} (h : t + r + 1 ≤ N) :
    (t + r + 1) * (8 * N ^ 2 + 24 * N) ≤ 8 * (N + 1) ^ 3 := by
  calc (t + r + 1) * (8 * N ^ 2 + 24 * N) ≤ N * (8 * N ^ 2 + 24 * N) :=
        Nat.mul_le_mul_right _ h
    _ ≤ 8 * (N + 1) ^ 3 := by nlinarith [Nat.zero_le N]

@[blueprint "lem:branch-clauses"
  (statement := /-- \emph{Local branching for clauses.} Let $H$ and $P_1,\dots,P_t$ be clauses
    (lists of literals) of width at most $k$, let $\Gamma$ be a list of formulas that contains,
    for every $i$, the clause formula $\bigvee C_i$ of a clause $C_i\subseteq H\cup P_i$, and
    let $U$ be a list of literals whose complements belong to $H$. Let $d\ge2$ with
    $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$. If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow\Delta_1$ with
    $\Gamma_1\subseteq\{\bigvee H\}\cup\Gamma$, $\Delta_1\subseteq\Delta$, and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\Gamma_2\Rightarrow\Delta_2$ with
    $\Gamma_2\subseteq\{\bigvee P_1,\dots,\bigvee P_t\}\cup U\cup\Gamma$,
    $\Delta_2\subseteq\{\bigvee H\}\cup\Delta$, then
    \[
      \mathsf{PTK}\bigl[d,\ s_1+s_2+
        8\,\bigl(|\Gamma\Rightarrow\Delta|+(2k+1)(t+1)+2\,\mathrm{len}(U)+1\bigr)^3\bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow\Delta .
    \]
    With $\Delta=\emptyset$ and $\Gamma$ the clause formulas of a node of the sparsification
    tree, this is one step of the induction over the tree: the heart child and the petal child
    are refuted with sizes $s_1,s_2$, and the node with size $s_1+s_2$ plus a polynomial in the
    size of the node. -/)]
theorem Derives.branch_clauses {H U : List (V × Bool)} {Ps : List (List (V × Bool))}
    {Γ₁ Δ₁ Γ₂ Δ₂ : List (Formula V)} {k : ℕ}
    (hC : ∀ P ∈ Ps, ∃ C : List (V × Bool), Formula.clause C ∈ Γ ∧ C ⊆ H ++ P)
    (hU : ∀ u ∈ U, (u.1, !u.2) ∈ H)
    (h₁ : Derives hyps d s₁ (Γ₁ ⟹ Δ₁)) (hΓ₁ : Γ₁ ⊆ Formula.clause H :: Γ) (hΔ₁ : Δ₁ ⊆ Δ)
    (h₂ : Derives hyps d s₂ (Γ₂ ⟹ Δ₂))
    (hΓ₂ : Γ₂ ⊆ Ps.map Formula.clause ++ (ofClause U ++ Γ))
    (hΔ₂ : Δ₂ ⊆ Formula.clause H :: Δ) (hk : H.length ≤ k) (hPk : ∀ P ∈ Ps, P.length ≤ k)
    (hd2 : 2 ≤ d) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Derives hyps d
      (s₁ + s₂ +
        8 * (Sequent.size (Γ ⟹ Δ) + (2 * k + 1) * (Ps.length + 1) + 2 * U.length + 1) ^ 3)
      (Γ ⟹ Δ) := by
  have e : (Ps.map ofClause).map Formula.or = Ps.map Formula.clause := by
    rw [List.map_map]
    rfl
  /-- The hypotheses of the general statement, for the lists of literal formulas. -/
  have hC' : ∀ P ∈ Ps.map ofClause, ∃ C, Formula.or C ∈ Γ ∧ C ⊆ ofClause H ++ P := by
    intro P' hP'
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hP'
    obtain ⟨C, hCΓ, hCsub⟩ := hC P hP
    exact ⟨ofClause C, hCΓ, by rw [← ofClause_append]; exact ofClause_subset hCsub⟩
  have hU' : ∀ u ∈ ofClause U, ∃ h ∈ ofClause H, u = neg h ∨ h = neg u := by
    intro u' hu'
    obtain ⟨⟨v, b⟩, hu, rfl⟩ := List.mem_map.1 hu'
    exact ⟨ofLit (v, !b), List.mem_map_of_mem (hU _ hu), ofLit_compl v b⟩
  obtain ⟨hfd, hfs⟩ := clauseFrame_bounds (Γ := Γ) (Δ := Δ) H U Ps hk hPk hd2 hd
  have key := Derives.branch (hyps := hyps) (H := ofClause H) (U := ofClause U)
    (Ps := Ps.map ofClause)
    (N := Sequent.size (Γ ⟹ Δ) + (2 * k + 1) * (Ps.length + 1) + 2 * U.length) hC' hU' h₁ hΓ₁
    hΔ₁ h₂ (by rw [e]; exact hΓ₂) hΔ₂ (by rw [e]; exact hfd) (by rw [e]; exact hfs)
  have hlen : (Ps.map ofClause).length + (ofClause U).length + 1 ≤
      Sequent.size (Γ ⟹ Δ) + (2 * k + 1) * (Ps.length + 1) + 2 * U.length := by
    rw [List.length_map, length_ofClause]
    exact clauseFrame_count_le _ _ _ _
  exact key.mono_bounds le_rfl (Nat.add_le_add_left (branchClause_size_le _ _ hlen) _)

@[blueprint "lem:branch-node"
  (statement := /-- \emph{One node of the branching tree.} Let $\Gamma$ be a list of formulas of
    depth $\le d$, where $d\ge2$ (the clause formulas of a node), let $H$ and $P_1,\dots,P_t$ be
    clauses of width at most $k$ such that for every $i$ the list $\Gamma$ contains the clause
    formula of a clause $C_i\subseteq H\cup P_i$. If the heart child and the petal child are
    refuted,
    \[
      \mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow\ ,\qquad
      \mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\Gamma_2\Rightarrow\ ,
    \]
    with $\Gamma_1\subseteq\{\bigvee H\}\cup\Gamma$ and
    $\Gamma_2\subseteq\{\bigvee P_1,\dots,\bigvee P_t\}\cup\Gamma$, then the node is refuted:
    \[
      \mathsf{PTK}\bigl[d,\ s_1+s_2+8\,\bigl(|\Gamma|+(2k+1)(t+1)+2\bigr)^3\bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow\ .
    \]
    This is the paper's local branching lemma in the form used by the induction over the
    sparsification tree: the overhead of a node is additive and polynomial in the size of the
    node, and the depth does not grow. -/)]
theorem Derives.branch_node {H : List (V × Bool)} {Ps : List (List (V × Bool))}
    {Γ₁ Γ₂ : List (Formula V)} {k : ℕ}
    (hC : ∀ P ∈ Ps, ∃ C : List (V × Bool), Formula.clause C ∈ Γ ∧ C ⊆ H ++ P)
    (h₁ : Derives hyps d s₁ (Γ₁ ⟹ [])) (hΓ₁ : Γ₁ ⊆ Formula.clause H :: Γ)
    (h₂ : Derives hyps d s₂ (Γ₂ ⟹ [])) (hΓ₂ : Γ₂ ⊆ Ps.map Formula.clause ++ Γ)
    (hk : H.length ≤ k) (hPk : ∀ P ∈ Ps, P.length ≤ k) (hd2 : 2 ≤ d) (hΓd : depthList Γ ≤ d) :
    Derives hyps d (s₁ + s₂ + 8 * (sizeList Γ + (2 * k + 1) * (Ps.length + 1) + 2) ^ 3)
      (Γ ⟹ []) := by
  have key := Derives.branch_clauses (hyps := hyps) (Γ := Γ) (Δ := []) (H := H) (U := [])
    (Ps := Ps) (k := k) hC (by simp) h₁ hΓ₁ (List.Subset.refl _) h₂ hΓ₂ (List.nil_subset _) hk
    hPk hd2 (by seq_arith)
  have e : Sequent.size (Γ ⟹ []) + (2 * k + 1) * (Ps.length + 1) +
      2 * ([] : List (V × Bool)).length + 1 = sizeList Γ + (2 * k + 1) * (Ps.length + 1) + 2 := by
    simp only [Sequent.size_mk, sizeList_nil, List.length_nil]
    omega
  rw [e] at key
  exact key

/-! ### From antecedent formulas to hypothesis sequents -/

@[blueprint "lem:branch-discharge"
  (statement := /-- \emph{Discharging disjunctions.} Let $C_1,\dots,C_m$ be lists of formulas
    with $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\ \Rightarrow C_i$ for every $i$ (for instance
    hypotheses). If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\bigvee C_1,\dots,\bigvee C_m,\Gamma\Rightarrow\Delta$,
    then, with $N$ the size of this sequent,
    $\mathsf{PTK}[d,\ s+m\,(t+5N)]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.discharge_or {Cs : List (List (Formula V))} {t : ℕ}
    (hCs : ∀ C ∈ Cs, Derives hyps d t ([] ⟹ C))
    (h : Derives hyps d s (Cs.map Formula.or ++ Γ ⟹ Δ)) :
    Derives hyps d (s + Cs.length * (t + 5 * Sequent.size (Cs.map Formula.or ++ Γ ⟹ Δ)))
      (Γ ⟹ Δ) := by
  have hdep := h.depth_le
  /-- Disjunction right on $\Rightarrow C_i$, then weakening: $\Gamma\Rightarrow\bigvee C_i,
  \Delta$ (two lines of size $\le N$). -/
  have key : ∀ A ∈ Cs.map Formula.or,
      Derives hyps d (t + 2 * Sequent.size (Cs.map Formula.or ++ Γ ⟹ Δ)) (Γ ⟹ A :: Δ) := by
    intro A hA
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hA
    have hs := size_le_sizeList hA
    have hdA := depth_le_depthList hA
    have e0 : Derives hyps d t ([] ⟹ C ++ []) := by
      rw [List.append_nil]
      exact hCs C hC
    have e1 : Derives hyps d (t + Sequent.size (Cs.map Formula.or ++ Γ ⟹ Δ))
        ([] ⟹ [Formula.or C]) :=
      Derives.rule₁_le (.orR C [] []) rfl rfl e0 (by seq_arith) (by seq_arith)
    have e2 := e1.weaken_le (Γ' := Γ) (Δ' := Formula.or C :: Δ)
      (L := Sequent.size (Cs.map Formula.or ++ Γ ⟹ Δ)) (List.nil_subset _)
      (List.cons_subset_cons _ (List.nil_subset _)) (by seq_arith) (by seq_arith)
    exact e2.mono_bounds le_rfl (by omega)
  /-- Cut the formulas $\bigvee C_1,\dots,\bigvee C_m$. -/
  refine (Derives.cut_list_uniform _ key h).mono_bounds le_rfl ?_
  rw [List.length_map]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

@[blueprint "lem:branch-refutation-of-clauses"
  (statement := /-- \emph{From a refutation of clause formulas to a refutation of the CNF.}
    Let $F$ be a CNF and $C_1,\dots,C_m$ clauses each of which contains (as a list) all literals
    of some clause of $F$. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_F}\bigvee C_1,\dots,\bigvee C_m\Rightarrow$ (from the
    clause sequents of $F$, or from no hypotheses), then $F$ has a PTK refutation of depth at
    most $d$ and size at most $s+m\,(2w+1+6N)$, where $w$ is the width of $F$ and
    $N=|\bigvee C_1,\dots,\bigvee C_m\Rightarrow|$. -/)]
theorem exists_refutation_of_clauses {n : ℕ} {F : CNF n} {Cs : List (Clause n)} {d s : ℕ}
    (hCs : ∀ C ∈ Cs, ∃ C₀ ∈ F, C₀ ⊆ C) (h : Derives F.hyps d s (Cs.map Formula.clause ⟹ [])) :
    ∃ π : Refutation F, π.depth ≤ d ∧ π.size ≤
      s + Cs.length * (2 * F.width + 1 + 6 * Sequent.size (Cs.map Formula.clause ⟹ [])) := by
  have e : (Cs.map ofClause).map Formula.or ++ [] = Cs.map Formula.clause := by
    rw [List.append_nil, List.map_map]
    rfl
  have hdep := h.depth_le
  /-- Every $\Rightarrow C_i$ follows from a clause sequent of $F$ by the structural rule. -/
  have hC' : ∀ C' ∈ Cs.map ofClause,
      Derives F.hyps d (2 * F.width + 1 + Sequent.size (Cs.map Formula.clause ⟹ []))
        ([] ⟹ C') := by
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
    obtain ⟨C₀, hC₀, hsub⟩ := hCs C hC
    have hmem : Formula.clause C ∈ Cs.map Formula.clause := List.mem_map_of_mem hC
    have hs := size_le_sizeList hmem
    have hdA := depth_le_depthList hmem
    rw [size_clause] at hs
    rw [depth_clause] at hdA
    have hw := (CNF.width_le_iff F F.width).1 le_rfl C₀ hC₀
    have hs₀ := sizeList_ofClause_le C₀
    have hd₀ := depthList_le_of_subset (ofClause_subset hsub)
    have a0 : Derives F.hyps d (2 * F.width + 1) ([] ⟹ ofClause C₀) :=
      Derives.hyp_le (CNF.mem_hyps_iff.2 ⟨C₀, hC₀, rfl⟩) (by seq_arith) (by seq_arith)
    exact a0.weaken_le (List.Subset.refl _) (ofClause_subset hsub) (by seq_arith)
      (by seq_arith)
  have h' : Derives F.hyps d s ((Cs.map ofClause).map Formula.or ++ [] ⟹ []) := by
    rw [e]
    exact h
  have key := Derives.discharge_or hC' h'
  rw [e, List.length_map] at key
  obtain ⟨π, hπd, hπs⟩ := exists_refutation_iff_derives.2 key
  exact ⟨π, hπd, hπs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)⟩

/-! ### Adding a context to every line (deduction theorem) -/

-- HINT: `cases r <;> simp [Rule.addCtx, Rule.premises, Sequent.addCtx, List.map_map,`
-- `Function.comp_def]` (thirteen cases; the initial sequents have no premises, and for the
-- other rules the context is the tail of the lists: `List.append_assoc`,
-- `List.cons_append`).
@[blueprint "aux:branch-addctx-premises"
  (statement := /-- For every instance $r$ of a rule of PTK, the premises of
    $r[\Gamma_0,\Delta_0]$ are the premises of $r$ with the context $(\Gamma_0,\Delta_0)$, in
    the same order. -/)]
theorem Rule.addCtx_premises (Γ₀ Δ₀ : List (Formula V)) (r : Rule V) :
    (r.addCtx Γ₀ Δ₀).premises = r.premises.map (Sequent.addCtx Γ₀ Δ₀) := by
  cases r <;> simp [Rule.addCtx, Rule.premises, Sequent.addCtx, List.map_map,
    Function.comp_def]

-- HINT: `cases r <;> first | exact absurd rfl hr | rfl` (the three initial sequents have no
-- premises: `hr` is contradictory; for the other rules both sides are, by definition, the
-- conclusion with the lists `Γ ++ Γ₀`, `Δ ++ Δ₀`).
@[blueprint "aux:branch-addctx-conclusion"
  (statement := /-- For every instance $r$ of a rule of PTK with at least one premise, the
    conclusion of $r[\Gamma_0,\Delta_0]$ is the conclusion of $r$ with the context
    $(\Gamma_0,\Delta_0)$. -/)]
theorem Rule.addCtx_conclusion (Γ₀ Δ₀ : List (Formula V)) (r : Rule V) (hr : r.premises ≠ []) :
    (r.addCtx Γ₀ Δ₀).conclusion = r.conclusion.addCtx Γ₀ Δ₀ := by
  cases r <;> first | exact absurd rfl hr | rfl

namespace Derivation

-- HINT: `simp`.
@[blueprint "aux:branch-size-pair"
  (statement := /-- A list of two lines has size $|S|+|S'|$. -/)]
lemma size_pair (S S' : Sequent V) : size [S, S'] = S.size + S'.size := by
  simp

-- HINT: `simp`.
@[blueprint "aux:branch-size-singleton"
  (statement := /-- A list of one line $S$ has size $|S|$. -/)]
lemma size_singleton (S : Sequent V) : size [S] = S.size := by
  simp

-- HINT: `simp only [depth_cons, depth_nil]`, then `omega` (which knows `max`).
@[blueprint "aux:branch-depth-pair"
  (statement := /-- A list of two lines of depth at most $d$ has depth at most $d$. -/)]
lemma depth_pair_le {S S' : Sequent V} {d : ℕ} (h : S.depth ≤ d) (h' : S'.depth ≤ d) :
    depth [S, S'] ≤ d := by
  simp only [depth_cons, depth_nil]
  omega

-- HINT: `simp only [depth_cons, depth_nil]`, then `omega` (which knows `max`).
@[blueprint "aux:branch-depth-singleton"
  (statement := /-- A list of one line of depth at most $d$ has depth at most $d$. -/)]
lemma depth_singleton_le {S : Sequent V} {d : ℕ} (h : S.depth ≤ d) : depth [S] ≤ d := by
  simp only [depth_cons, depth_nil]
  omega

end Derivation

@[blueprint "aux:branch-concat-addctx"
  (statement := /-- A derivation that contains the line $T$ may be extended by the line $T$
    with the context $(\Gamma_0,\Delta_0)$ (structural rule). -/)]
theorem IsDerivation.concat_addCtx (Γ₀ Δ₀ : List (Formula V)) {π : Derivation V}
    {T : Sequent V} (hπ : IsDerivation hyps π) (hT : T ∈ π) :
    IsDerivation hyps (π ++ [T.addCtx Γ₀ Δ₀]) :=
  hπ.concat_rule (.struct T.ante T.succ (T.ante ++ Γ₀) (T.succ ++ Δ₀)
    (List.subset_append_left _ _) (List.subset_append_left _ _)) (by
      intro P hP
      rw [show P = T from List.mem_singleton.1 hP]
      exact hT)

@[blueprint "aux:branch-extend-rule"
  (statement := /-- Let $\pi'$ be a derivation that contains every line of $\pi$ with the
    context $(\Gamma_0,\Delta_0)$, and let $r$ be a rule instance with at least one premise,
    all of whose premises are lines of $\pi$. Then $\pi'$ may be extended by the conclusion of
    $r$ with the context (it follows by the instance $r[\Gamma_0,\Delta_0]$). -/)]
theorem addCtx_extend_rule (Γ₀ Δ₀ : List (Formula V)) {π π' : Derivation V}
    (hπ' : IsDerivation hyps π') (hmem : ∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ π') (r : Rule V)
    (hr : ∀ P ∈ r.premises, P ∈ π) (hne : r.premises ≠ []) :
    IsDerivation hyps (π' ++ [r.conclusion.addCtx Γ₀ Δ₀]) := by
  have h := hπ'.concat_rule (r.addCtx Γ₀ Δ₀) (by
    intro P hP
    rw [Rule.addCtx_premises] at hP
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
    exact hmem Q (hr Q hQ))
  rwa [Rule.addCtx_conclusion Γ₀ Δ₀ r hne] at h

-- HINT: `n * (t + 2 + c) = n * t + 2 * n + n * c` and `n ≥ 1` gives `n * t ≥ t`, `n * c ≥ c`:
-- `have h1 : t ≤ n * t := Nat.le_mul_of_pos_left t hn`,
-- `have h2 : c ≤ n * c := Nat.le_mul_of_pos_left c hn`,
-- `have h3 : n * (t + 2 + c) = n * t + 2 * n + n * c := by ring`, then
-- `refine ⟨?_, ?_, ?_⟩ <;> omega`.
@[blueprint "aux:branch-addctx-size-le"
  (statement := /-- For natural numbers $t,c$ and $n\ge1$: the three numbers $n+(n+c)$, $t$
    and $n+c$ are at most $n\,(t+2+c)$. -/)]
lemma addCtx_size_le (t c : ℕ) {n : ℕ} (hn : 0 < n) :
    n + (n + c) ≤ n * (t + 2 + c) ∧ t ≤ n * (t + 2 + c) ∧ n + c ≤ n * (t + 2 + c) := by
  have h1 : t ≤ n * t := Nat.le_mul_of_pos_left t hn
  have h2 : c ≤ n * c := Nat.le_mul_of_pos_left c hn
  have h3 : n * (t + 2 + c) = n * t + 2 * n + n * c := by ring
  refine ⟨?_, ?_, ?_⟩ <;> omega

@[blueprint "aux:branch-extension"
  (statement := /-- \emph{One line of the deduction theorem.} Let every hypothesis $T$ of
    $\mathcal H'$ be in $\mathcal H$ or satisfy
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}T[\Gamma_0,\Delta_0]$, let $\pi'$ be a derivation from
    $\mathcal H$ containing every line of $\pi$ with the context $(\Gamma_0,\Delta_0)$, and let
    $T$ be in $\mathcal H'$ or follow by one inference from $\pi$. Then $\pi'$ can be extended
    by a list $\rho$ of lines of depth $\le d$ and total size at most
    $|T|\,(t+2+|\Gamma_0|+|\Delta_0|)$ that contains $T[\Gamma_0,\Delta_0]$. -/)]
theorem exists_addCtx_extension (Γ₀ Δ₀ : List (Formula V)) {d t : ℕ}
    (hH : ∀ T ∈ hyps', T ∈ hyps ∨ Derives hyps d t (T.addCtx Γ₀ Δ₀))
    (hΓ₀ : depthList Γ₀ ≤ d) (hΔ₀ : depthList Δ₀ ≤ d) {π π' : Derivation V} {T : Sequent V}
    (hT : T ∈ hyps' ∨ Step π T) (hTd : T.depth ≤ d) (hπ' : IsDerivation hyps π')
    (hmem : ∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ π') :
    ∃ ρ : Derivation V, IsDerivation hyps (π' ++ ρ) ∧ T.addCtx Γ₀ Δ₀ ∈ ρ ∧
      Derivation.depth ρ ≤ d ∧
      Derivation.size ρ ≤ T.size * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)) := by
  have hTd' := Sequent.depth_addCtx_le hTd hΓ₀ hΔ₀
  have hsz := Sequent.size_addCtx Γ₀ Δ₀ T
  obtain ⟨k1, k2, k3⟩ := addCtx_size_le t (sizeList Γ₀ + sizeList Δ₀) T.size_pos
  rcases hT with hT | ⟨r, rfl, hr⟩
  · rcases hH T hT with hT' | ⟨ρ, hρ, hl, hdρ, hsρ⟩
    · /-- A hypothesis that is kept: the line $T$, then the structural rule. -/
      refine ⟨[T, T.addCtx Γ₀ Δ₀], ?_, by simp, Derivation.depth_pair_le hTd hTd', ?_⟩
      · simpa using (hπ'.concat_hyp hT').concat_addCtx Γ₀ Δ₀ (T := T) (by simp)
      · rw [Derivation.size_pair, hsz]
        exact k1
    · /-- A hypothesis that is discharged: the given derivation of $T[\Gamma_0,\Delta_0]$. -/
      exact ⟨ρ, hπ'.append hρ, List.mem_of_getLast? hl, hdρ, hsρ.trans k2⟩
  · by_cases hne : r.premises = []
    · /-- A rule without premises: its conclusion, then the structural rule. -/
      refine ⟨[r.conclusion, r.conclusion.addCtx Γ₀ Δ₀], ?_, by simp,
        Derivation.depth_pair_le hTd hTd', ?_⟩
      · simpa using (hπ'.concat_rule r (by simp [hne])).concat_addCtx Γ₀ Δ₀ (T := r.conclusion)
          (by simp)
      · rw [Derivation.size_pair, hsz]
        exact k1
    · /-- A rule with premises: the same rule with the context added. -/
      refine ⟨[r.conclusion.addCtx Γ₀ Δ₀], addCtx_extend_rule Γ₀ Δ₀ hπ' hmem r hr hne, by simp,
        Derivation.depth_singleton_le hTd', ?_⟩
      rw [Derivation.size_singleton, hsz]
      exact k3

@[blueprint "lem:branch-addctx-derivation"
  (statement := /-- \emph{Adding a context to a derivation.} Let every hypothesis $T$ of
    $\mathcal H'$ be in $\mathcal H$ or satisfy
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}T[\Gamma_0,\Delta_0]$, where $\Gamma_0,\Delta_0$ have
    depth $\le d$. For every derivation $\pi$ from $\mathcal H'$ of depth $\le d$ there is a
    derivation $\pi'$ from $\mathcal H$ of depth $\le d$ and size at most
    $|\pi|\,(t+2+|\Gamma_0|+|\Delta_0|)$ that contains every line of $\pi$ with the context
    $(\Gamma_0,\Delta_0)$. -/)]
theorem exists_isDerivation_addCtx (Γ₀ Δ₀ : List (Formula V)) {d t : ℕ}
    (hH : ∀ T ∈ hyps', T ∈ hyps ∨ Derives hyps d t (T.addCtx Γ₀ Δ₀))
    (hΓ₀ : depthList Γ₀ ≤ d) (hΔ₀ : depthList Δ₀ ≤ d) (π : Derivation V)
    (hπ : IsDerivation hyps' π) (hd : Derivation.depth π ≤ d) :
    ∃ π' : Derivation V, IsDerivation hyps π' ∧ (∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ π') ∧
      Derivation.depth π' ≤ d ∧
      Derivation.size π' ≤ Derivation.size π * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)) := by
  /-- Induction on the number of lines of $\pi$: each line is replaced by at most two lines,
  or by the given derivation of a discharged hypothesis. -/
  induction π using List.reverseRecOn with
  | nil => exact ⟨[], isDerivation_nil, by simp, by simp, by simp⟩
  | append_singleton π T ih =>
    obtain ⟨hπ₀, hT⟩ := isDerivation_concat_iff.1 hπ
    rw [Derivation.depth_concat] at hd
    obtain ⟨π', h1, h2, h3, h4⟩ := ih hπ₀ ((le_max_left _ _).trans hd)
    obtain ⟨ρ, k1, k2, k3, k4⟩ :=
      exists_addCtx_extension Γ₀ Δ₀ hH hΓ₀ hΔ₀ hT ((le_max_right _ _).trans hd) h1 h2
    refine ⟨π' ++ ρ, k1, ?_, ?_, ?_⟩
    · intro P hP
      rcases List.mem_append.1 hP with hP | hP
      · exact List.mem_append_left _ (h2 P hP)
      · rw [List.mem_singleton.1 hP]
        exact List.mem_append_right _ k2
    · rw [Derivation.depth_append]
      exact max_le h3 k3
    · rw [Derivation.size_append, Derivation.size_concat, Nat.add_mul]
      exact Nat.add_le_add h4 k4

@[blueprint "lem:branch-addctx"
  (statement := /-- \emph{Deduction theorem (adding a context).} Let $\Gamma_0,\Delta_0$ be
    lists of formulas of depth $\le d$, and let every hypothesis $T$ of $\mathcal H'$ be in
    $\mathcal H$ or satisfy $\mathsf{PTK}[d,t]\vdash_{\mathcal H}T[\Gamma_0,\Delta_0]$, where
    $T[\Gamma_0,\Delta_0]$ is $T$ with $\Gamma_0$ appended to its antecedent and $\Delta_0$ to
    its succedent. If $\mathsf{PTK}[d,s]\vdash_{\mathcal H'}S$, then
    \[
      \mathsf{PTK}\bigl[d,\ s\,(t+2+|\Gamma_0|+|\Delta_0|)\bigr]\vdash_{\mathcal H}
      S[\Gamma_0,\Delta_0] .
    \]
    The overhead is multiplicative: every line gets the context. -/)]
theorem Derives.addCtx (Γ₀ Δ₀ : List (Formula V)) {t : ℕ} {S : Sequent V}
    (hH : ∀ T ∈ hyps', T ∈ hyps ∨ Derives hyps d t (T.addCtx Γ₀ Δ₀))
    (hΓ₀ : depthList Γ₀ ≤ d) (hΔ₀ : depthList Δ₀ ≤ d) (h : Derives hyps' d s S) :
    Derives hyps d (s * (t + 2 + (sizeList Γ₀ + sizeList Δ₀))) (S.addCtx Γ₀ Δ₀) := by
  obtain ⟨π, hπ, hl, hdπ, hsπ⟩ := h
  obtain ⟨π', h1, h2, h3, h4⟩ := exists_isDerivation_addCtx Γ₀ Δ₀ hH hΓ₀ hΔ₀ π hπ hdπ
  exact derives_iff_exists_mem.2
    ⟨π', h1, h2 S (List.mem_of_getLast? hl), h3, h4.trans (Nat.mul_le_mul_right _ hsπ)⟩

/-! ### From hypothesis sequents to antecedent formulas -/

@[blueprint "lem:branch-or-elim"
  (statement := /-- \emph{Disjunction elimination.} For a list $C$ of $m$ formulas of total
    size $n$: $\mathsf{PTK}[\mathrm{dp}(C)+1,\ m\,(4n+2)+2n+2]\vdash_{\mathcal H}
    \bigvee C\Rightarrow C$ (disjunction left on the weakened initial sequents
    $c\Rightarrow c$). -/)]
theorem Derives.or_elim (C : List (Formula V)) :
    Derives hyps (depthList C + 1) (C.length * (4 * sizeList C + 2) + (2 * sizeList C + 2))
      ([Formula.or C] ⟹ C) := by
  have prem : ∀ S ∈ (Rule.orL C [] C).premises,
      Derives hyps (depthList C + 1) (4 * sizeList C + 2) S := by
    intro S hS
    have hS' : S ∈ C.map fun A => A :: [] ⟹ C := hS
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS'
    have hcs := size_le_sizeList hc
    have hcd := depth_le_depthList hc
    have a0 : Derives hyps (depthList C + 1) (2 * sizeList C + 1) ([c] ⟹ [c]) :=
      Derives.rule₀_le (.ax c) rfl rfl (by seq_arith) (by seq_arith)
    have a1 := a0.weaken_le (Γ' := [c]) (Δ' := C) (L := 2 * sizeList C + 1)
      (List.Subset.refl _) (List.cons_subset.2 ⟨hc, List.nil_subset _⟩) (by seq_arith)
      (by seq_arith)
    exact a1.mono_bounds le_rfl (by omega)
  have key := Derives.of_rule (hyps := hyps) (.orL C [] C) (s := fun _ => 4 * sizeList C + 2)
    prem
  have h1 := orL_premises_sum C [] C (4 * sizeList C + 2)
  have h2 : (Rule.orL C [] C).conclusion = ([Formula.or C] ⟹ C) := rfl
  rw [h1, h2] at key
  exact key.mono_bounds (by seq_arith) (by seq_arith)

-- HINT: with `c ≤ m - 1` and `l ≤ c`: `l * (4 * c + 2) ≤ c * (4 * c + 2)`
-- (`Nat.mul_le_mul_right`), and `c * (4 * c + 2) + (2 * c + 2) + (m + c + 1) ≤ 4 * m ^ 2 + 2`.
-- `obtain ⟨e, rfl⟩ : ∃ e, m = c + 1 + e := ⟨m - (c + 1), by omega⟩`, then
-- `nlinarith [Nat.mul_le_mul_right (4 * c + 2) hl, Nat.zero_le (c * e), Nat.zero_le (e * e),`
-- `Nat.zero_le (c * c)]`.
@[blueprint "aux:branch-or-elim-size"
  (statement := /-- For natural numbers with $l\le c$ and $c+1\le m$:
    $l\,(4c+2)+(2c+2)+(m+c+1)\le4m^2+2$. -/)]
lemma orElim_size_le {l c m : ℕ} (hl : l ≤ c) (hc : c + 1 ≤ m) :
    l * (4 * c + 2) + (2 * c + 2) + (m + c + 1) ≤ 4 * m ^ 2 + 2 := by
  obtain ⟨e, rfl⟩ : ∃ e, m = c + 1 + e := ⟨m - (c + 1), by omega⟩
  nlinarith [Nat.mul_le_mul_right (4 * c + 2) hl, Nat.zero_le (c * e), Nat.zero_le (e * e),
    Nat.zero_le (c * c)]

-- HINT: `nlinarith [Nat.zero_le m]` (the difference is `2 * m ^ 2 + 11 * m + 2`).
@[blueprint "aux:branch-deduction-factor"
  (statement := /-- For every natural number $m$: $4m^2+2+2+(m+0)\le6(m+1)^2$ (written with
    the zero of the empty succedent context). -/)]
lemma deductionFactor_le (m : ℕ) : 4 * m ^ 2 + 2 + 2 + (m + 0) ≤ 6 * (m + 1) ^ 2 := by
  nlinarith [Nat.zero_le m]

@[blueprint "lem:branch-or-of-hyps"
  (statement := /-- \emph{From hypothesis sequents to antecedent disjunctions.} Let
    $C_1,\dots,C_m$ be lists of formulas, $\Gamma_0=(\bigvee C_1,\dots,\bigvee C_m)$ of depth
    $\le d$ and total size $\mu$. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H\cup\{\Rightarrow C_1,\dots,\Rightarrow C_m\}}
    \Gamma\Rightarrow\Delta$, then
    $\mathsf{PTK}[d,\ s\cdot6\,(\mu+1)^2]\vdash_{\mathcal H}\Gamma,\Gamma_0\Rightarrow\Delta$.
    The factor is paid once for the whole derivation. -/)]
theorem Derives.or_of_hyps (Cs : List (List (Formula V)))
    (hd : depthList (Cs.map Formula.or) ≤ d)
    (h : Derives (hyps ∪ {S | ∃ C ∈ Cs, S = ([] ⟹ C)}) d s (Γ ⟹ Δ)) :
    Derives hyps d (s * (6 * (sizeList (Cs.map Formula.or) + 1) ^ 2))
      (Γ ++ Cs.map Formula.or ⟹ Δ) := by
  /-- A discharged hypothesis $\Rightarrow C_i$ with the context is
  $\Gamma_0\Rightarrow C_i$: disjunction elimination $\bigvee C_i\Rightarrow C_i$, weakened. -/
  have hH : ∀ T ∈ hyps ∪ {S | ∃ C ∈ Cs, S = ([] ⟹ C)}, T ∈ hyps ∨
      Derives hyps d (4 * sizeList (Cs.map Formula.or) ^ 2 + 2)
        (T.addCtx (Cs.map Formula.or) []) := by
    rintro T (hT | ⟨C, hC, rfl⟩)
    · exact Or.inl hT
    · right
      have hmem : Formula.or C ∈ Cs.map Formula.or := List.mem_map_of_mem hC
      have hs := size_le_sizeList hmem
      have hdC := depth_le_depthList hmem
      have hl := length_le_sizeList C
      have e : ([] ⟹ C).addCtx (Cs.map Formula.or) [] = (Cs.map Formula.or ⟹ C) := by
        simp [Sequent.addCtx]
      rw [e]
      have b := (Derives.or_elim (hyps := hyps) C).mono_bounds (d' := d) (by seq_arith) le_rfl
      have b' := b.weaken_le (Γ' := Cs.map Formula.or) (Δ' := C)
        (L := sizeList (Cs.map Formula.or) + sizeList C + 1)
        (List.cons_subset.2 ⟨hmem, List.nil_subset _⟩) (List.Subset.refl _) (by seq_arith)
        (by seq_arith)
      exact b'.mono_bounds le_rfl (orElim_size_le hl (by seq_arith))
  /-- The deduction theorem with the context $(\Gamma_0,\emptyset)$. -/
  have key := Derives.addCtx (Cs.map Formula.or) [] hH hd (by simp) h
  rw [Sequent.addCtx_mk, List.append_nil, sizeList_nil] at key
  exact key.mono_bounds le_rfl (Nat.mul_le_mul_left _ (deductionFactor_le _))

-- HINT: `exact depthList_map_clause_le F` (`CNF.formulas F` is `F.map Formula.clause` by
-- definition).
@[blueprint "aux:branch-formulas-depth"
  (statement := /-- The clause formulas of a CNF have depth at most $2$. -/)]
lemma depthList_formulas_le {n : ℕ} (F : CNF n) : depthList F.formulas ≤ 2 := by
  exact depthList_map_clause_le F

@[blueprint "lem:branch-refutation-formulas"
  (statement := /-- \emph{From a refutation of a CNF to a refutation of its clause formulas.}
    Let $\pi$ be a PTK refutation of a CNF $F$ of depth at most $d$, where $d\ge2$, and let
    $\mu$ be the total size of the clause formulas $\bigvee C$, $C\in F$. Then, from any
    hypotheses (in particular from none),
    $\mathsf{PTK}[d,\ |\pi|\cdot6\,(\mu+1)^2]\vdash_{\mathcal H}
    \bigvee C_1,\dots,\bigvee C_m\Rightarrow$. -/)]
theorem Refutation.derives_formulas {n : ℕ} {F : CNF n} {hyps : Set (Sequent (Fin n))}
    (π : Refutation F) {d : ℕ} (hd : π.depth ≤ d) (h2 : 2 ≤ d) :
    Derives hyps d (π.size * (6 * (sizeList F.formulas + 1) ^ 2)) (F.formulas ⟹ []) := by
  have e : (F.map ofClause).map Formula.or = F.formulas := by
    rw [List.map_map]
    rfl
  have h0 : Derives F.hyps d π.size ([] ⟹ []) :=
    exists_refutation_iff_derives.1 ⟨π, hd, le_rfl⟩
  have h1 : Derives (hyps ∪ {S | ∃ C ∈ F.map ofClause, S = ([] ⟹ C)}) d π.size ([] ⟹ []) := by
    refine h0.mono_hyps ?_
    intro S hS
    obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hS
    exact Or.inr ⟨ofClause C, List.mem_map_of_mem hC, rfl⟩
  have key := Derives.or_of_hyps (F.map ofClause)
    (by rw [e]; exact (depthList_formulas_le F).trans h2) h1
  rw [e] at key
  exact key

end PTK

end TC0SubExp
