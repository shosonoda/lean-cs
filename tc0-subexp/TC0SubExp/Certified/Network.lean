import TC0SubExp.Certified.Defs
import TC0SubExp.Certified.Basic
import TC0SubExp.Cert.Lists
import TC0SubExp.Cert.Literals
import TC0SubExp.Cert.Rename
import TC0SubExp.Cert.Compile

/-!
# The certified layer: from `P = 0` to a refutation of the CNF

Statements about the certified calculus `TC0SubExp.Cert` (definitions:
`TC0SubExp.Certified.Defs`). Both are proved.

* `network_refute_cert` (`thm:network`, second part): from `⟹ [[P]] = 0`, the judgement
  `constraints ⟹` (the constraint atoms are contradictory). `K = 13`, cost
  `s + 2000 |[[P]]|²`, no operation depth beyond that of `[[P]]` (which is `2`).
* `cnf_of_network_cert` (proof of `thm:main`, sparse case): from `constraints ⟹` for the
  incidence network of a CNF, the empty judgement from the judgements of the clauses, on the
  variables of the CNF. `K = 4`, cost `(s + 1)⁴`, no operation depth beyond that of the given
  derivation (all the new lines consist of table atoms and literals, of operation depth `0`).

## The first statement

It is a statement about two lists of expressions (`network_refute_prod`): from
`⟹ ∏ es₁ · ∏ es₂ = 0` and the atoms `e = 1`, `e ∈ es₁ ++ es₂`, in the antecedent, the empty
succedent. Under the atoms each product is a product of ones (`network_prod_one`, from
`Cert.Derives.prod_one` and the identity judgement `Cert.Derives.atom_id_ctx`); then
`∏ es₁ · ∏ es₂ = 1 · 1 = 1` by congruence and a closed evaluation, `1 = 0` by symmetry and
transitivity, and `1 = 0 ⟹` is a truth table without variables (`network_refute_mul`).

## The second statement

* `endVar F`: the map of variables that sends the two endpoint bits of a literal occurrence to
  the variable of its literal. The given derivation is renamed along it
  (`Cert.Derives.rename_closed`): same operation depth, same cost.
* After the renaming every constraint atom `P` is derivable from the clause judgements, at the
  cost `(|P| + 2)³` (`network_cnf_atom`): the atom of a variable vertex and the atom of a wire
  are valid on one variable (`network_var_atom`, `network_wire_atom`: one truth table on one
  variable, also for a variable that does not occur); the atom of the clause vertex `j` follows
  from the clause judgement `⟹ ℓ₁, …, ℓ_k` by one truth table `ℓ_i ⟹ P` per literal, on the
  list of the `k` variables of the clause (with repetitions), and `k` cuts
  (`network_clause_atom`, `network_cases_succ`). For the empty clause `P` is the false atom
  `Tab_0() = 1`, obtained from the judgement `⟹` of the clause by weakening.
* The atoms are cut (`Cert.Derives.cut_list`). All sizes are bounded by the cost `s` of the
  given derivation, because a derivation costs at least the weight of its conclusion
  (`Cert.Snoc.weight_le_cost`): the tables of the clause vertices, of `2^k` entries, are part
  of the judgement `constraints ⟹`. The length `|F|` of the CNF is not needed in the bound.

The validity of the judgements is proved in `TC0SubExp.Certified.Valid`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u u₁ u₂ u₃

/-! ### Atoms and truth tables -/

section General

variable {X : Type u} {H : Set (Judgement X)} {c : ℕ}

@[blueprint "aux:certified-network-atom-size-le"
  (statement := /-- An atom of a list of atoms has at most the total size of the list. -/)]
theorem network_atom_size_le {P : Atom X} {Ps : List (Atom X)} (h : P ∈ Ps) :
    P.size ≤ Atom.sizeList Ps := by
  induction Ps with
  | nil => simp at h
  | cons Q Ps ih =>
    rw [Atom.sizeList_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

@[blueprint "aux:certified-network-atom-size-pos"
  (statement := /-- Every atom has size at least $1$. -/)]
theorem network_atom_size_pos (P : Atom X) : 1 ≤ P.size := by
  cases P <;> simp only [Atom.size] <;> omega

@[blueprint "aux:certified-network-length-le-size"
  (statement := /-- A list of $n$ atoms has total size at least $n$. -/)]
theorem network_length_le_sizeList (Ps : List (Atom X)) : Ps.length ≤ Atom.sizeList Ps := by
  induction Ps with
  | nil => simp
  | cons Q Ps ih =>
    have := network_atom_size_pos Q
    rw [Atom.sizeList_cons, List.length_cons]
    omega

@[blueprint "aux:certified-network-size-atoms"
  (statement := /-- The atoms $e=\underline1$, $e$ in a list of $n$ expressions of total size
    $S$, have total size $S+4n$. -/)]
theorem network_sizeList_atoms (es : List (Expr X)) :
    Atom.sizeList (es.map fun e => Atom.eq e (.const 1)) = Expr.sizeList es + 4 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, Atom.sizeList_cons, ih, Expr.sizeList, List.length_cons,
      Atom.size, Expr.size, Int.natAbs_one, Nat.size_one]
    omega

/-- The truth-table axiom as a derivation. -/
@[blueprint "aux:certified-network-tt"
  (statement := /-- \emph{Truth table.} A valid judgement $\Gamma\Rightarrow\Delta$ of
    operation depth $\le c$ all of whose variables lie in a list $Y$ of $q$ variables has a
    certified derivation of cost $2^q\,\mathrm{wt}(\Gamma\Rightarrow\Delta)$: the axiom
    (TT). -/)]
theorem network_tt (Y : List X) (Γ Δ : List (Atom X)) (hΓ : ∀ P ∈ Γ, P.vars ⊆ Y)
    (hΔ : ∀ P ∈ Δ, P.vars ⊆ Y) (hvalid : (Γ ⟹ᶜ Δ).Valid) (hc : (Γ ⟹ᶜ Δ).depth ≤ c) :
    Derives H c (2 ^ Y.length * (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) :=
  Derives.ax (.tt Y Γ Δ hΓ hΔ hvalid) hc

/-- An atom that holds under every assignment, with variables in a list. -/
@[blueprint "aux:certified-network-tt-atom"
  (statement := /-- An atom $P$ of operation depth $\le c$ that holds under every assignment
    and whose variables lie in a list $Y$ of $q$ variables:
    $\mathsf{Cert}[c,\ 2^q(|P|+1)]\vdash_{\mathcal H}\ \Rightarrow P$. -/)]
theorem network_tt_atom (Y : List X) (P : Atom X) (hvars : P.vars ⊆ Y)
    (hvalid : ∀ σ : X → Bool, P.Holds σ) (hc : P.depth ≤ c) :
    Derives H c (2 ^ Y.length * (P.size + 1)) ([] ⟹ᶜ [P]) := by
  refine (network_tt Y [] [P] (by simp) (fun Q hQ => by rwa [List.mem_singleton.1 hQ])
    (fun σ _ => ⟨P, List.mem_singleton_self _, hvalid σ⟩)
    (Judgement.depth_le_iff.2 ⟨by simp, fun Q hQ => by rwa [List.mem_singleton.1 hQ]⟩)).mono_cost
    (Nat.mul_le_mul_left _ ?_)
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil]
  omega

/-- Case analysis on a list of succedent atoms. -/
@[blueprint "aux:certified-network-cases-succ"
  (statement := /-- \emph{Elimination of a disjunction.} Let $\Lambda=(Q_1,\dots,Q_k)$ be
    atoms. From $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\Gamma\Rightarrow\Lambda,\Delta$ and
    $\mathsf{Cert}[c,t]\vdash_{\mathcal H}Q_i,\Gamma\Rightarrow\Delta$ for every $i$:
    $$\mathsf{Cert}\bigl[c,\ s+k\,(t+2\,\mathrm{wt}(\Gamma\Rightarrow\Lambda,\Delta))\bigr]
      \vdash_{\mathcal H}\Gamma\Rightarrow\Delta$$
    ($k$ cuts, each after a weakening of the succedent). For $k=0$ nothing is done. -/)]
theorem network_cases_succ {t : ℕ} {Γ Δ : List (Atom X)} :
    ∀ (Λ : List (Atom X)) {s : ℕ}, Derives H c s (Γ ⟹ᶜ Λ ++ Δ) →
      (∀ Q ∈ Λ, Derives H c t (Q :: Γ ⟹ᶜ Δ)) →
      Derives H c (s + Λ.length * (t + 2 * (Γ ⟹ᶜ Λ ++ Δ).weight)) (Γ ⟹ᶜ Δ) := by
  intro Λ
  induction Λ with
  | nil =>
    intro s h _
    exact h.mono_cost (by simp)
  | cons Q Λ ih =>
    intro s h hΛ
    have h' : Derives H c s (Γ ⟹ᶜ Q :: (Λ ++ Δ)) := h
    have hd := Judgement.depth_le_iff.1 h'.depth_le
    have hQ := hΛ Q List.mem_cons_self
    have hdQ := Judgement.depth_le_iff.1 hQ.depth_le
    have h1 : Derives H c (t + (Q :: Γ ⟹ᶜ Λ ++ Δ).weight) (Q :: Γ ⟹ᶜ Λ ++ Δ) :=
      Derives.struct hQ (List.Subset.refl _) (List.subset_append_right _ _)
        (Judgement.depth_le_iff.2 ⟨hdQ.1, fun R hR => hd.2 R (List.mem_cons_of_mem _ hR)⟩)
    have h3 := ih (Derives.cut Q h' h1) fun R hR => hΛ R (List.mem_cons_of_mem _ hR)
    refine h3.mono_cost ?_
    simp only [Judgement.weight_mk, List.cons_append, Atom.sizeList_cons, Atom.sizeList_append,
      List.length_cons]
    have e1 : Λ.length * (t + 2 * (Atom.sizeList Γ + (Atom.sizeList Λ + Atom.sizeList Δ) + 1))
        ≤ Λ.length * (t + 2 * (Atom.sizeList Γ + (Q.size + (Atom.sizeList Λ + Atom.sizeList Δ))
          + 1)) := Nat.mul_le_mul_left _ (by omega)
    linarith

/-! ### From `∏ · ∏ = 0` to a refutation of the atoms `e = 1` -/

/-- A product is one under a context that contains the atoms `e = 1` of its entries. -/
@[blueprint "aux:certified-network-prod-one"
  (statement := /-- \emph{A product of ones, from the atoms.} Let $\Gamma$ be a context that
    contains the atom $e=\underline1$ for every entry $e$ of a list $\mathbf e$ of $n$
    expressions of operation depth $<c$ and total size $S$. Then
    $$\mathsf{Cert}\bigl[c,\ n\,(14|\Gamma|+6)+80(n+1)(S+|\Gamma|+4)\bigr]\vdash_{\mathcal H}
      \Gamma\Rightarrow\prod(\mathbf e)=\underline1 .$$
    Every $\Gamma\Rightarrow e=\underline1$ is an identity judgement; then the rule ``a product
    of ones''. -/)]
theorem network_prod_one {Γ : List (Atom X)} (es : List (Expr X))
    (hmem : ∀ e ∈ es, Atom.eq e (.const 1) ∈ Γ) (hΓ : Atom.depthList Γ ≤ c)
    (hc : Expr.opDepthList es + 1 ≤ c) :
    Derives H c (es.length * (14 * Atom.sizeList Γ + 6) +
        80 * (es.length + 1) * (Expr.sizeList es + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (.prod es) (.const 1)]) := by
  have h1 : ∀ e ∈ es, Derives H c (14 * Atom.sizeList Γ + 6) (Γ ⟹ᶜ [.eq (id e) (.const 1)]) := by
    intro e he
    have hP := hmem e he
    have hsz := network_atom_size_le hP
    refine (Derives.atom_id_ctx (Atom.eq e (.const 1)) hP (List.mem_singleton_self _)
      (Judgement.depth_le_iff.2 ⟨Atom.depthList_le_iff.1 hΓ, fun Q hQ => ?_⟩)).mono_cost ?_
    · rw [List.mem_singleton.1 hQ]
      exact Atom.depthList_le_iff.1 hΓ _ hP
    · simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil]
      omega
  have h2 := Derives.prod_one es id (fun _ => 14 * Atom.sizeList Γ + 6) h1 hΓ
    (by rwa [List.map_id])
  rw [List.map_id] at h2
  refine h2.mono_cost (le_of_eq ?_)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]

/-- From `a * b = 0`, `a = 1` and `b = 1` under a context: the context is contradictory. -/
@[blueprint "aux:certified-network-refute-mul"
  (statement := /-- \emph{$1\cdot1\ne0$.} From
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\ \Rightarrow a\cdot b=\underline0$,
    $\mathsf{Cert}[c,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow a=\underline1$ and
    $\mathsf{Cert}[c,s_2]\vdash_{\mathcal H}\Gamma\Rightarrow b=\underline1$:
    $$\mathsf{Cert}\bigl[c,\ s+s_1+s_2+50(|a|+|b|)+30|\Gamma|+500\bigr]\vdash_{\mathcal H}
      \Gamma\Rightarrow .$$
    Derivation: $a\cdot b=\underline1\cdot\underline1$ (congruence),
    $\underline1\cdot\underline1=\underline1$ (closed evaluation), so
    $\underline1=a\cdot b=\underline0$ (symmetry, weakening, transitivity); the judgement
    $\underline1=\underline0\Rightarrow$ is a truth table without variables; one cut. No
    operation depth is added. -/)]
theorem network_refute_mul {Γ : List (Atom X)} {s s₁ s₂ : ℕ} {a b : Expr X}
    (h : Derives H c s ([] ⟹ᶜ [.eq (.mul a b) (.const 0)]))
    (ha : Derives H c s₁ (Γ ⟹ᶜ [.eq a (.const 1)]))
    (hb : Derives H c s₂ (Γ ⟹ᶜ [.eq b (.const 1)])) :
    Derives H c (s + s₁ + s₂ + 50 * (a.size + b.size) + 30 * Atom.sizeList Γ + 500)
      (Γ ⟹ᶜ []) := by
  obtain ⟨-, hab, -⟩ := Derives.depth_eq h
  obtain ⟨hΓ, -, -⟩ := Derives.depth_eq ha
  simp only [Expr.opDepth] at hab
  have h1 := Derives.congr_mul ha hb (by simp only [Expr.opDepth]; omega)
  have h2 : Derives H c _ (Γ ⟹ᶜ [.eq (.mul (.const 1) (.const 1)) (.const 1)]) :=
    Derives.closed_eq (.mul (.const 1) (.const 1)) (.const 1) rfl rfl
      (fun σ => by simp [Expr.eval]) hΓ (by simp only [Expr.opDepth]; omega)
  have h3 := Derives.eq_trans h1 h2
  have h4 := Derives.eq_symm h3
  have h5 := Lists.weaken (Γ := Γ) h hΓ
  have h6 := Derives.eq_trans h4 h5
  have h7 : Derives H c _ ([Atom.eq (.const 1 : Expr X) (.const 0)] ⟹ᶜ []) :=
    network_tt [] [.eq (.const 1) (.const 0)] [] (by simp [Atom.vars, Expr.vars]) (by simp)
      (fun σ hσ => absurd (hσ _ (List.mem_singleton_self _)) (by simp [Atom.Holds, Expr.eval]))
      (by simp [Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth])
  have h8 := Derives.weaken_ante (Γ' := Atom.eq (.const 1) (.const 0) :: Γ) h7 (by simp)
    (by simpa [Atom.depthList, Atom.depth, Expr.opDepth] using hΓ)
  refine (Derives.cut _ h6 h8).mono_cost ?_
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size,
    List.length_nil, pow_zero, one_mul, Int.natAbs_one, Int.natAbs_zero, Nat.size_zero,
    Nat.size_one]
  omega

@[blueprint "aux:certified-network-refute-arith"
  (statement := /-- For natural numbers $n_1\le S_1$, $n_2\le S_2$ and
    $G=S_1+S_2+4(n_1+n_2)$:
    $$\sum_{i=1,2}\bigl(n_i(14G+6)+80(n_i+1)(S_i+G+4)\bigr)+50(S_1+S_2+2)+30G+500
      \le2000\,(S_1+S_2+3)^2 .$$ -/)]
theorem network_refute_arith {n₁ n₂ S₁ S₂ G : ℕ} (h₁ : n₁ ≤ S₁) (h₂ : n₂ ≤ S₂)
    (hG : G = S₁ + S₂ + 4 * (n₁ + n₂)) :
    n₁ * (14 * G + 6) + 80 * (n₁ + 1) * (S₁ + G + 4)
        + (n₂ * (14 * G + 6) + 80 * (n₂ + 1) * (S₂ + G + 4))
        + 50 * (S₁ + 1 + (S₂ + 1)) + 30 * G + 500
      ≤ 2000 * (S₁ + 1 + (S₂ + 1) + 1) ^ 2 := by
  have hG' : G ≤ 5 * (S₁ + S₂) := by omega
  have a1 : n₁ * (14 * G + 6) ≤ S₁ * (70 * (S₁ + S₂) + 6) := Nat.mul_le_mul h₁ (by omega)
  have a2 : n₂ * (14 * G + 6) ≤ S₂ * (70 * (S₁ + S₂) + 6) := Nat.mul_le_mul h₂ (by omega)
  have a3 : 80 * (n₁ + 1) * (S₁ + G + 4) ≤ 80 * (S₁ + 1) * (6 * (S₁ + S₂) + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 80 (by omega)) (by omega)
  have a4 : 80 * (n₂ + 1) * (S₂ + G + 4) ≤ 80 * (S₂ + 1) * (6 * (S₁ + S₂) + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 80 (by omega)) (by omega)
  nlinarith [a1, a2, a3, a4, Nat.zero_le (S₁ * S₂), Nat.zero_le (S₁ * S₁), Nat.zero_le (S₂ * S₂)]

/-- **From `∏ es₁ · ∏ es₂ = 0` to a refutation of the atoms `e = 1`.** -/
@[blueprint "aux:certified-network-refute-prod"
  (statement := /-- \textbf{A product of two products that is zero refutes its factors being
    one.} Let $\mathbf e_1,\mathbf e_2$ be two lists of expressions and
    $D:=|\prod(\mathbf e_1)\cdot\prod(\mathbf e_2)|$. From
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\ \Rightarrow
    \prod(\mathbf e_1)\cdot\prod(\mathbf e_2)=\underline0$:
    $$\mathsf{Cert}\bigl[c,\ s+2000\,D^2\bigr]\vdash_{\mathcal H}
      \bigl(e=\underline1\bigr)_{e\in\mathbf e_1,\mathbf e_2}\Rightarrow ,$$
    with the same bound $c$ for the operation depth. -/)]
theorem network_refute_prod {s : ℕ} (es₁ es₂ : List (Expr X))
    (h : Derives H c s ([] ⟹ᶜ [.eq (.mul (.prod es₁) (.prod es₂)) (.const 0)])) :
    Derives H c (s + 2000 * (Expr.mul (.prod es₁) (.prod es₂)).size ^ 2)
      ((es₁ ++ es₂).map (fun e => Atom.eq e (.const 1)) ⟹ᶜ []) := by
  obtain ⟨-, hd, -⟩ := Derives.depth_eq h
  simp only [Expr.opDepth] at hd
  have hΓ : Atom.depthList ((es₁ ++ es₂).map fun e => Atom.eq e (.const 1)) ≤ c :=
    Atom.depthList_le_iff.2 fun P hP => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hP
      have he' : e.opDepth ≤ max (Expr.opDepthList es₁) (Expr.opDepthList es₂) := by
        rcases List.mem_append.1 he with he | he
        · exact (Lists.opDepth_le_opDepthList he).trans (le_max_left _ _)
        · exact (Lists.opDepth_le_opDepthList he).trans (le_max_right _ _)
      simp only [Atom.depth, Expr.opDepth]
      omega
  have p₁ := network_prod_one (H := H) (c := c) es₁
    (fun e he => List.mem_map.2 ⟨e, List.mem_append_left _ he, rfl⟩) hΓ (by omega)
  have p₂ := network_prod_one (H := H) (c := c) es₂
    (fun e he => List.mem_map.2 ⟨e, List.mem_append_right _ he, rfl⟩) hΓ (by omega)
  refine (network_refute_mul h p₁ p₂).mono_cost ?_
  have hG : Atom.sizeList ((es₁ ++ es₂).map fun e => Atom.eq e (.const 1))
      = Expr.sizeList es₁ + Expr.sizeList es₂ + 4 * (es₁.length + es₂.length) := by
    rw [network_sizeList_atoms, Expr.sizeList_append, List.length_append]
  have ha := network_refute_arith (Expr.length_le_sizeList es₁) (Expr.length_le_sizeList es₂) hG
  simp only [Expr.size]
  omega

end General

/-- **`thm:network`, the refutation of the constraints**: from `P = 0`, the constraint atoms
are contradictory. -/
@[blueprint "aux:certified-network-refute"
  (statement := /-- \textbf{From $P=0$ to a refutation of the constraints.} There is an
    absolute constant $K$ such that for every Boolean incidence network: if
    $\Rightarrow[\![P]\!]=\underline0$ has a certified derivation of operation depth $c_\ast$
    and cost $s$, then
    $$\mathsf{Cert}\bigl[c_\ast,\ s+K\,(|[\![P]\!]|+2)^K\bigr]\vdash\
      \bigl(\mathrm{Tab}_{f_u}=\underline1\bigr)_{u},\
      \bigl(\mathrm{Tab}_{f_v}=\underline1\bigr)_{v},\
      \bigl(\mathrm{Tab}_{[x_e=y_e]}=\underline1\bigr)_{e}\ \Rightarrow\ ,$$
    the judgement with the constraint atoms as antecedent and an empty succedent. (Paper,
    Theorem \texttt{thm:network}: ``the local predicates and wire-equality constraints as
    hypotheses yield $\Phi=W=1$, by table verification and the product template. This
    contradicts $P=0$.'') -/)]
theorem network_refute_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃)
    [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq U]
      [DecidableEq V] [DecidableEq E]
    (N : Network U V E) (s : ℕ),
    Derives (∅ : Set (Judgement (E ⊕ E))) certDepth s ([] ⟹ᶜ [.eq N.targetExpr (.const 0)]) →
    Derives (∅ : Set (Judgement (E ⊕ E))) certDepth (s + K * (N.targetExpr.size + 2) ^ K)
      (N.constraintAtoms ⟹ᶜ []) := by
  refine ⟨13, fun U V E _ _ _ _ _ _ _ _ _ N s h => ?_⟩
  /-- Step 1: the constraint atoms are the atoms $T=\underline1$ for the tables $T$ of the two
  products of $[\![P]\!]=\prod(\text{predicate tables})\cdot\prod(\text{wire tables})$. -/
  have hΓ : N.constraintAtoms = (((enum U).map N.predUExpr ++ (enum V).map N.predVExpr) ++
      (enum E).map Network.wireTab).map fun e => Atom.eq e (.const 1) := by
    simp only [Network.constraintAtoms, List.map_append, List.map_map, List.append_assoc]
    rfl
  /-- Step 2: under these atoms each product is a product of ones, so
  $[\![P]\!]=\underline1\cdot\underline1=\underline1$; with $[\![P]\!]=\underline0$ this gives
  $\underline1=\underline0$, which is refuted by a truth table without variables. Cost
  $s+2000\,|[\![P]\!]|^2$; every line has the operation depth of $[\![P]\!]$ at most. -/
  have h' := network_refute_prod ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr)
    ((enum E).map Network.wireTab) h
  rw [hΓ]
  /-- Step 3: the uniform constant, with $D=|[\![P]\!]|$: $2000\le2^{11}\le(D+2)^{11}$, so
  $2000\,D^2\le(D+2)^{13}\le13\,(D+2)^{13}$. -/
  have hD : 2000 * N.targetExpr.size ^ 2 ≤ 13 * (N.targetExpr.size + 2) ^ 13 :=
    calc 2000 * N.targetExpr.size ^ 2 ≤ 2 ^ 11 * (N.targetExpr.size + 2) ^ 2 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_right _ 2) 2)
      _ ≤ (N.targetExpr.size + 2) ^ 11 * (N.targetExpr.size + 2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left 2 _) 11)
      _ = (N.targetExpr.size + 2) ^ 13 := by rw [← pow_add]
      _ ≤ 13 * (N.targetExpr.size + 2) ^ 13 := Nat.le_mul_of_pos_left _ (by norm_num)
  exact h'.mono_cost (Nat.add_le_add_left hD _)

/-! ### Back to the variables of the CNF -/

section CNF

variable {m : ℕ}

/-- The variable of an endpoint bit of the incidence network of a CNF. -/
@[blueprint "aux:certified-network-end-var"
  (statement := /-- For a CNF $F$, the map $\theta_F$ from the endpoint bits of its incidence
    network to its variables: both endpoint bits $x_e$, $y_e$ of a literal occurrence $e$ are
    mapped to the variable of the literal at $e$. It is not injective. (Paper: ``substitute
    the corresponding original variable for every endpoint''.) -/)]
def endVar (F : CNF m) : F.Occ ⊕ F.Occ → Fin m :=
  Sum.elim (fun e => (F.occLit e).1) (fun e => (F.occLit e).1)

/-- The renamed atom of a variable vertex. -/
@[blueprint "aux:certified-network-var-atom"
  (statement := /-- \emph{Variable vertices.} For a variable $x_i$ of a CNF $F$, the renamed
    constraint atom $P=(\mathrm{Tab}_{f_i}(x_i,\dots,x_i)=\underline1)$ of the vertex $i$ of
    the incidence network (the predicate ``all bits at $i$ are equal'' on a list of copies of
    $x_i$) holds under every assignment and has its variables in the list $(x_i)$:
    $\mathsf{Cert}[c,\ 2(|P|+1)]\vdash_{\mathcal H}\ \Rightarrow P$ for every $c$ and
    $\mathcal H$. This includes a variable that does not occur (a table on no variable). -/)]
theorem network_var_atom (F : CNF m) {H : Set (Judgement (Fin m))} {c : ℕ} (i : Fin m) :
    Derives H c (2 * (((Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename (endVar F)).size + 1))
      ([] ⟹ᶜ [(Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename (endVar F)]) := by
  refine network_tt_atom [i] _ ?_ (fun σ => ?_) ?_
  · rw [Atom.vars_rename]
    intro v hv
    simp only [Atom.vars, Network.predUExpr, tabOf, Expr.vars, List.append_nil, Network.varsU,
      List.map_map, List.mem_map, List.mem_filter, mem_enum, decide_eq_true_eq,
      true_and, Function.comp] at hv
    obtain ⟨e, he, rfl⟩ := hv
    exact List.mem_singleton.2 he
  · rw [Atom.holds_rename]
    simp only [Atom.Holds, Network.eval_predUExpr, Expr.eval]
    refine ite_eq_left ((F.evalU_toNetwork_iff i _).2 fun e e' he he' => ?_)
    change σ (F.occLit e).1 = σ (F.occLit e').1
    rw [he, he']
  · rw [Atom.depth_rename]
    exact Nat.zero_le _

/-- The renamed atom of a wire. -/
@[blueprint "aux:certified-network-wire-atom"
  (statement := /-- \emph{Wires.} For a literal occurrence $e$ of a CNF $F$ with variable
    $x$, the renamed constraint atom $P=(\mathrm{Tab}_{[\cdot=\cdot]}(x,x)=\underline1)$ of
    the wire $e$ holds under every assignment and has its variables in the list $(x)$:
    $\mathsf{Cert}[c,\ 2(|P|+1)]\vdash_{\mathcal H}\ \Rightarrow P$. -/)]
theorem network_wire_atom (F : CNF m) {H : Set (Judgement (Fin m))} {c : ℕ} (e : F.Occ) :
    Derives H c (2 * (((Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F)).size + 1))
      ([] ⟹ᶜ [(Atom.eq (Network.wireTab e) (.const 1)).rename (endVar F)]) := by
  refine network_tt_atom [(F.occLit e).1] _ ?_ (fun σ => ?_) ?_
  · rw [Atom.vars_rename]
    intro v hv
    simp only [Atom.vars, Network.wireTab, tabOf, Expr.vars, List.append_nil, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact List.mem_singleton.2 rfl
  · rw [Atom.holds_rename]
    simp only [Atom.Holds, Network.eval_wireTab, Expr.eval]
    exact ite_eq_left rfl
  · rw [Atom.depth_rename]
    exact Nat.zero_le _

@[blueprint "aux:certified-network-clause-arith"
  (statement := /-- For natural numbers $k\le p$ and $Q\le p$:
    $(k+1)+(k+p+1)+k\,\bigl(Q(p+2)+2(k+p+1)\bigr)\le(p+2)^3$. -/)]
theorem network_clause_arith {k p Q : ℕ} (hk : k ≤ p) (hQ : Q ≤ p) :
    k + 1 + (k + p + 1) + k * (Q * (p + 2) + 2 * (k + p + 1)) ≤ (p + 2) ^ 3 := by
  have h1 : Q * (p + 2) + 2 * (k + p + 1) ≤ p * (p + 2) + 2 * (p + p + 1) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hQ) (by omega)
  have h2 := Nat.mul_le_mul hk h1
  nlinarith [h2, Nat.zero_le (p ^ 3), Nat.zero_le (p ^ 2)]

/-- The renamed atom of a clause vertex, from the judgement of the clause. -/
@[blueprint "aux:certified-network-clause-atom"
  (statement := /-- \emph{Clause vertices.} Let $C_j=(\ell_1,\dots,\ell_k)$ be the clause $j$
    of a CNF $F$ and $P=(\mathrm{Tab}_{\mathrm{OR}_j}(v_1,\dots,v_k)=\underline1)$ the renamed
    constraint atom of the vertex $j$ of the incidence network, a table of $2^k$ entries on the
    list of the variables of the literals of $C_j$ (with repetitions). Then, from the
    judgements of the clauses of $F$,
    $$\mathsf{Cert}\bigl[c,\ (|P|+2)^3\bigr]\vdash_{\{\Rightarrow\ell_1,\dots,\ell_k\}}\
      \Rightarrow P$$
    for every $c$: the hypothesis $\Rightarrow\ell_1,\dots,\ell_k$ is weakened to
    $\Rightarrow\ell_1,\dots,\ell_k,P$; for every literal $\ell_i\Rightarrow P$ is a truth
    table on the $k$ variables of the clause, of cost $2^k(|P|+2)\le|P|(|P|+2)$; $k$ cuts.
    For the empty clause $P$ is false and is the weakening of the hypothesis
    $\Rightarrow$. -/)]
theorem network_clause_atom (F : CNF m) {c : ℕ} (j : Fin F.length) :
    Derives (cnfHyps F) c
      ((((Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)).size + 2) ^ 3)
      ([] ⟹ᶜ [(Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)]) := by
  have hPd : ((Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)).depth ≤ c := by
    rw [Atom.depth_rename]
    exact Nat.zero_le _
  have hlen : (F.toNetwork.varsV j).length = (F.get j).length := by
    rw [Network.varsV, List.length_map, length_filter_enum]
    exact F.degV_toNetwork j
  have hsize : 2 ^ (F.toNetwork.varsV j).length
      ≤ ((Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F)).size := by
    rw [Atom.size_rename]
    simp only [Atom.size, Network.predVExpr, tabOf, Expr.size]
    nlinarith [Nat.zero_le (2 ^ (F.toNetwork.varsV j).length)]
  generalize hP : (Atom.eq (F.toNetwork.predVExpr j) (.const 1)).rename (endVar F) = P
    at hPd hsize ⊢
  have hΛ := Literals.isLits_map_pair (F.get j)
  have hΛd : ∀ Q ∈ (F.get j).map (fun l => Atom.lit l.1 l.2), Q.depth ≤ c := fun Q hQ =>
    Atom.depthList_le_iff.1 (hΛ.depthList_le c) Q hQ
  /-- Step 1: the judgement of the clause, a hypothesis, weakened by $P$. -/
  have h0 : Derives (cnfHyps F) c _ ([] ⟹ᶜ (F.get j).map fun l => Atom.lit l.1 l.2) :=
    Derives.hyp (J := clauseJ (F.get j)) ⟨F.get j, List.get_mem F j, rfl⟩
      (Judgement.depth_le_iff.2 ⟨by simp [clauseJ], hΛd⟩)
  have h1 := Derives.struct h0 (List.Subset.refl _)
    (List.subset_append_left _ [P])
    (Judgement.depth_le_iff.2 ⟨by simp, fun Q hQ => by
      rcases List.mem_append.1 hQ with hQ | hQ
      · exact hΛd Q hQ
      · rwa [List.mem_singleton.1 hQ]⟩)
  /-- Step 2: for every literal $\ell$ of the clause, $\ell\Rightarrow P$ is a truth table on
  the variables of the clause. -/
  have h2 : ∀ Q ∈ (F.get j).map (fun l => Atom.lit l.1 l.2), Derives (cnfHyps F) c
      (2 ^ ((F.toNetwork.varsV j).map (endVar F)).length * (P.size + 2)) ([Q] ⟹ᶜ [P]) := by
    intro Q hQ
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨p, rfl⟩ := List.mem_iff_get.1 hl
    refine (network_tt ((F.toNetwork.varsV j).map (endVar F))
      [.lit ((F.get j).get p).1 ((F.get j).get p).2] [P] (fun R hR => ?_) (fun R hR => ?_)
      (fun σ hσ => ⟨P, List.mem_singleton_self _, ?_⟩)
      (Judgement.depth_le_iff.2 ⟨fun R hR => by rw [List.mem_singleton.1 hR]; exact Nat.zero_le _,
        fun R hR => by rwa [List.mem_singleton.1 hR]⟩)).mono_cost (Nat.mul_le_mul_left _ ?_)
    · rw [List.mem_singleton.1 hR]
      intro v hv
      rw [Atom.vars, List.mem_singleton] at hv
      rw [hv]
      exact List.mem_map.2 ⟨Sum.inr ⟨j, p⟩, List.mem_map.2 ⟨⟨j, p⟩,
        List.mem_filter.2 ⟨mem_enum _, decide_eq_true rfl⟩, rfl⟩, rfl⟩
    · rw [List.mem_singleton.1 hR, ← hP, Atom.vars_rename]
      simp only [Atom.vars, Network.predVExpr, tabOf, Expr.vars, List.append_nil]
      exact List.Subset.refl _
    · have hl' : σ ((F.get j).get p).1 = ((F.get j).get p).2 :=
        hσ (.lit _ _) (List.mem_singleton_self _)
      rw [← hP, Atom.holds_rename]
      simp only [Atom.Holds, Network.eval_predVExpr, Expr.eval]
      exact ite_eq_left ((F.evalV_toNetwork_iff j _).2 ⟨p, hl'⟩)
    · simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil]
      change 1 + 0 + (P.size + 0) + 1 ≤ P.size + 2
      omega
  /-- Step 3: the $k$ cuts, and the bound $k<2^k\le|P|$. -/
  refine (network_cases_succ _ h1 h2).mono_cost ?_
  simp only [clauseJ, Judgement.weight_mk, Atom.sizeList_append, Atom.sizeList_cons,
    Atom.sizeList_nil, hΛ.sizeList, List.length_map, Nat.zero_add, Nat.add_zero] at hsize ⊢
  rw [hlen] at hsize ⊢
  exact network_clause_arith ((Nat.lt_two_pow_self).le.trans hsize) hsize

/-- Every renamed constraint atom is derivable from the judgements of the clauses. -/
@[blueprint "aux:certified-network-cnf-atom"
  (statement := /-- \textbf{The renamed constraint atoms follow from the clauses.} Let $F$ be
    a CNF and $P$ a constraint atom of its incidence network, renamed along $\theta_F$ (both
    endpoint bits of an occurrence become its variable). Then
    $\mathsf{Cert}[c,\ (|P|+2)^3]\vdash_{\{\Rightarrow\ell_1,\dots,\ell_k\ :\
    (\ell_1,\dots,\ell_k)\in F\}}\ \Rightarrow P$ for every $c$: the atoms of the variable
    vertices and of the wires are true on one variable, the atom of a clause vertex follows
    from the judgement of the clause. -/)]
theorem network_cnf_atom (F : CNF m) {c : ℕ} :
    ∀ P ∈ F.toNetwork.constraintAtoms.map (Atom.rename (endVar F)),
      Derives (cnfHyps F) c ((P.size + 2) ^ 3) ([] ⟹ᶜ [P]) := by
  intro P hP
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  simp only [Network.constraintAtoms, List.mem_append, List.mem_map] at hQ
  have hle : ∀ p : ℕ, 2 * (p + 1) ≤ (p + 2) ^ 3 := fun p => by
    nlinarith [Nat.zero_le (p ^ 3), Nat.zero_le (p ^ 2)]
  rcases hQ with ⟨i, -, rfl⟩ | ⟨j, -, rfl⟩ | ⟨e, -, rfl⟩
  · exact (network_var_atom F i).mono_cost (hle _)
  · exact network_clause_atom F j
  · exact (network_wire_atom F e).mono_cost (hle _)

end CNF

/-- **From the network to the CNF**: a certified refutation of the constraint atoms of the
incidence network of a CNF gives a certified refutation of the CNF from its clauses. -/
@[blueprint "aux:certified-cnf-of-network"
  (statement := /-- \textbf{Back to the variables of the CNF.} There is an absolute constant
    $K$ such that for every CNF $F$ with incidence network $N_F$: if the constraint atoms of
    $N_F$ have a certified refutation ($\mathrm{constraints}\Rightarrow$) of operation depth
    $c_\ast$ and cost $s$ without hypotheses, then the empty judgement has a certified
    derivation \emph{from the judgements of the clauses of $F$}, on the variables of $F$:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,(s+|F|+2)^K\bigr]\vdash_{\{\Rightarrow\ell_1,\dots,\ell_k\ :\
      (\ell_1,\dots,\ell_k)\in F\}}\ \Rightarrow .$$
    (Paper, proof of the sparse case of Theorem \texttt{thm:main}: ``only after the endpoint
    proof is completed, substitute the corresponding original variable for every endpoint in
    every proof line \dots\ On this substitution every variable-side predicate and wire
    equality is true, and each clause-side predicate equals the original clause
    indicator.'' Here the substitution is made in the certified derivation, before it is
    compiled.) -/)]
theorem cnf_of_network_cert : ∃ K : ℕ, ∀ (m : ℕ) (F : CNF m) (s : ℕ),
    Derives (∅ : Set (Judgement (F.Occ ⊕ F.Occ))) certDepth s
      (F.toNetwork.constraintAtoms ⟹ᶜ []) →
    Derives (cnfHyps F) certDepth (K * (s + F.encLength + 2) ^ K) ([] ⟹ᶜ []) := by
  refine ⟨4, fun m F s h => ?_⟩
  /-- Step 1: rename the endpoint bits to the variables of the CNF, in the whole derivation
  (closure of certified derivations under renaming): same operation depth, same cost. -/
  have h1 : Derives (cnfHyps F) certDepth s
      (F.toNetwork.constraintAtoms.map (Atom.rename (endVar F)) ++ [] ⟹ᶜ []) := by
    rw [List.append_nil]
    exact h.rename_closed (endVar F) (cnfHyps F)
  /-- Step 2: the cost $s$ bounds the weight of the judgement, hence the total size and the
  number of the constraint atoms (in particular the tables of the clause vertices). -/
  have hw := Snoc.weight_le_cost h1
  have hG : Atom.sizeList (F.toNetwork.constraintAtoms.map (Atom.rename (endVar F))) + 1 ≤ s := by
    simpa only [Judgement.weight_mk, List.append_nil, Atom.sizeList_nil, Nat.add_zero] using hw
  have hn := network_length_le_sizeList (F.toNetwork.constraintAtoms.map (Atom.rename (endVar F)))
  /-- Step 3: every renamed constraint atom $P$ is derivable from the clause judgements, at
  the cost $(|P|+2)^3\le(s+1)^3$. -/
  have h2 : List.Forall₂ (fun P t => Derives (cnfHyps F) certDepth t ([] ⟹ᶜ [P]))
      (F.toNetwork.constraintAtoms.map (Atom.rename (endVar F)))
      ((F.toNetwork.constraintAtoms.map (Atom.rename (endVar F))).map fun _ => (s + 1) ^ 3) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun P hP =>
      (network_cnf_atom F P hP).mono_cost (Nat.pow_le_pow_left (by
        have := network_atom_size_le hP
        omega) 3))
  /-- Step 4: cut all the atoms; the total cost is at most $(s+1)^4$. -/
  refine (Derives.cut_list h2 h1).mono_cost ?_
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  generalize (F.toNetwork.constraintAtoms.map (Atom.rename (endVar F))).length = n at hn ⊢
  generalize (F.toNetwork.constraintAtoms.map (Atom.rename (endVar F)) ++ [] ⟹ᶜ []).weight = W
    at hw ⊢
  have hn' : n ≤ s := by omega
  have a1 : n * (s + 1) ^ 3 ≤ s * (s + 1) ^ 3 := Nat.mul_le_mul_right _ hn'
  have a2 : 2 * n * W ≤ 2 * s * s := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn') hw
  have a3 : s + s * (s + 1) ^ 3 + 2 * s * s ≤ (s + 1) ^ 4 := by
    nlinarith [Nat.zero_le (s ^ 3), Nat.zero_le (s ^ 2)]
  have a4 : (s + 1) ^ 4 ≤ (s + F.encLength + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  exact ((Nat.add_le_add (Nat.add_le_add_left a1 s) a2).trans a3).trans
    (a4.trans (Nat.le_mul_of_pos_left _ (by norm_num)))

end Certified

end TC0SubExp
