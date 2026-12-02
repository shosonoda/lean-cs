import TC0SubExp.Kernel.GlobalDefs

/-!
# K7, part 1: the number of solutions of an incidence network

`Network.numSolutions_eq_card`: `∑_X Φ(X) W(X)` is the number of solutions; the incidence
network of a CNF (`CNF.toNetwork_maxDegLE`, `CNF.card_sat_eq`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

/-! ## 1. The incidence network -/

@[blueprint "aux:global-network-wire-eq-ite"
  (statement := /-- The wire-equality function is the indicator of the diagonal:
    $W(x,y)=[x=y]$ for $x,y\in\{0,1\}^E$. -/)]
theorem wireEq_eq_ite {E : Type*} [Fintype E] (x y : E → Bool) :
    wireEq x y = if x = y then 1 else 0 := by
  unfold wireEq
  rw [Finset.prod_ite_zero]
  by_cases h : x = y
  · have h' : ∀ e ∈ (Finset.univ : Finset E), x e = y e := fun e _ => congrFun h e
    rw [ite_eq_left h, ite_eq_left h', Finset.prod_const_one]
  · have h' : ¬ ∀ e ∈ (Finset.univ : Finset E), x e = y e :=
      fun hall => h (funext fun e => hall e (Finset.mem_univ e))
    rw [ite_eq_right h, ite_eq_right h']

namespace Network

section Indicator

variable {U V E : Type*} [Fintype U] [Fintype V]

@[blueprint "aux:global-network-phi-ite"
  (statement := /-- $\Phi$ is the indicator that all the local predicates hold:
    $\Phi(x,y)=[\forall u\ f_u(x_u)=1\ \wedge\ \forall v\ f_v(y_v)=1]$. -/)]
theorem Phi_eq_ite (N : Network U V E) (x y : E → Bool) :
    N.Phi x y = if (∀ u, N.evalU u x = true) ∧ ∀ v, N.evalV v y = true then 1 else 0 := by
  unfold Network.Phi
  rw [Finset.prod_ite_zero, Finset.prod_ite_zero]
  by_cases hA : ∀ u, N.evalU u x = true <;> by_cases hB : ∀ v, N.evalV v y = true <;>
    simp [hA, hB]

end Indicator

variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]

@[blueprint "aux:global-solutions-diag"
  (statement := /-- Only the assignments with $x=y$ contribute:
    $\sum_X\Phi(X)W(X)=\sum_{z\in\{0,1\}^E}\Phi(z,z)$. (Tested: T1.1.) -/)]
theorem numSolutions_eq_sum_diag (N : Network U V E) :
    N.numSolutions = ∑ z : E → Bool, N.Phi z z := by
  /-- Step 1: $W(x,y)=[x=y]$, so the inner sum over $y$ only keeps the term $y=x$. -/
  unfold Network.numSolutions
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ y : E → Bool, N.Phi x y * wireEq x y = if x = y then N.Phi x y else 0 := by
    intro y
    rw [wireEq_eq_ite, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ x)]

@[blueprint "aux:global-solutions-card"
  (statement := /-- The number of solutions $Z=\sum_X\Phi(X)W(X)$ of a network is the number
    of the assignments $z\in\{0,1\}^E$ of one bit per wire that satisfy all the local
    predicates. (Tested: T1.1.) -/)]
theorem numSolutions_eq_card (N : Network U V E) :
    N.numSolutions = (N.solutions.card : ℤ) := by
  /-- Step 1: only the diagonal $x=y$ contributes. -/
  rw [N.numSolutions_eq_sum_diag]
  /-- Step 2: $\Phi(z,z)$ is the indicator that $z$ is a solution; count the solutions. -/
  simp_rw [N.Phi_eq_ite]
  rw [Finset.sum_boole]
  rfl

@[blueprint "aux:global-network-mem-solutions"
  (statement := /-- $z\in\{0,1\}^E$ is a solution of a network iff all the local predicates
    hold at $z$ (unfolding of the definition). -/)]
theorem mem_solutions (N : Network U V E) (z : E → Bool) :
    z ∈ N.solutions ↔ (∀ u, N.evalU u z = true) ∧ ∀ v, N.evalV v z = true := by
  unfold Network.solutions
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ z)

end Network

section CNF

variable {n : ℕ}

@[blueprint "aux:global-cnf-wires"
  (statement := /-- The incidence network of a CNF has one wire for every literal
    occurrence. (Tested: T5.1.) -/)]
theorem CNF.card_occ (F : CNF n) : Fintype.card F.Occ = F.numLits := by
  unfold CNF.numLits
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_fun_getElem F Clause.width

/-! ### Degrees of the incidence network of a CNF -/

@[blueprint "aux:global-network-occ-pos"
  (statement := /-- A variable that has a literal in a clause of $F$ occurs in at least one
    clause: if $\ell\in C\in F$ then $\mathrm{occ}_F(\mathrm{var}\,\ell)\ge1$. -/)]
theorem CNF.occ_pos_of_mem (F : CNF n) {C : Clause n} (hC : C ∈ F) {l : Lit n} (hl : l ∈ C) :
    0 < F.occ l.1 := by
  unfold CNF.occ
  rw [List.countP_pos_iff]
  refine ⟨C, hC, ?_⟩
  unfold Clause.mentions
  rw [List.any_eq_true]
  exact ⟨l, hl, beq_self_eq_true l.1⟩

@[blueprint "aux:global-network-clause-length-le"
  (statement := /-- If $F$ has width at most $k$ and occurrence number at most $\Delta$, every
    clause of $F$ has at most $k\Delta$ literals: at most $k$, and a non-empty clause forces
    $\Delta\ge1$. -/)]
theorem CNF.length_get_le_mul (F : CNF n) (k Δ : ℕ) (hk : F.width ≤ k) (hΔ : F.maxOcc ≤ Δ)
    (j : Fin F.length) : (F.get j).length ≤ k * Δ := by
  have h1 : (F.get j).length ≤ k := (CNF.width_le_iff F k).1 hk _ (List.get_mem F j)
  rcases Nat.eq_zero_or_pos (F.get j).length with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  · have hocc : 0 < F.occ ((F.get j).get ⟨0, h0⟩).1 :=
      F.occ_pos_of_mem (List.get_mem F j) (List.get_mem (F.get j) ⟨0, h0⟩)
    have hΔ' : 0 < Δ := lt_of_lt_of_le hocc ((CNF.maxOcc_le_iff F Δ).1 hΔ _)
    exact h1.trans (Nat.le_mul_of_pos_right k hΔ')

@[blueprint "aux:global-network-deg-clause"
  (statement := /-- In the incidence network of a CNF the degree of the clause vertex $j$ is
    the number of literals of the clause $C_j$. -/)]
theorem CNF.degV_toNetwork (F : CNF n) (j : Fin F.length) :
    F.toNetwork.toBigraph.degV j = (F.get j).length := by
  change (univ.filter fun e : F.Occ => e.1 = j).card = (F.get j).length
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype j), Fintype.card_fin]

@[blueprint "aux:global-network-card-occ-var"
  (statement := /-- The number of the occurrences of the variable $x_i$ in $F$ is the sum over
    the clauses $C_j$ of the number of the positions of $C_j$ that carry $x_i$ or
    $\neg x_i$. -/)]
theorem CNF.card_occ_var (F : CNF n) (i : Fin n) :
    (univ.filter fun e : F.Occ => (F.occLit e).1 = i).card
      = ∑ j : Fin F.length,
          (univ.filter fun p : Fin (F.get j).length => ((F.get j).get p).1 = i).card := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]
  rfl

@[blueprint "aux:global-network-card-var-le-length"
  (statement := /-- The number of the positions of a clause $C$ that carry a given variable is
    at most the number of literals of $C$. -/)]
theorem Clause.card_var_le_length (C : Clause n) (i : Fin n) :
    (univ.filter fun p : Fin C.length => (C.get p).1 = i).card ≤ C.length := by
  calc (univ.filter fun p : Fin C.length => (C.get p).1 = i).card
      ≤ (univ : Finset (Fin C.length)).card := Finset.card_filter_le _ _
    _ = C.length := Finset.card_fin _

@[blueprint "aux:global-network-card-var-eq-zero"
  (statement := /-- A clause that does not mention the variable $x_i$ has no position that
    carries $x_i$ or $\neg x_i$. -/)]
theorem Clause.card_var_eq_zero (C : Clause n) (i : Fin n) (h : C.mentions i = false) :
    (univ.filter fun p : Fin C.length => (C.get p).1 = i).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hm : C.mentions i = true := by
    unfold Clause.mentions
    rw [List.any_eq_true]
    exact ⟨C.get p, List.get_mem C p, beq_iff_eq.2 hp⟩
  rw [h] at hm
  exact Bool.false_ne_true hm

@[blueprint "aux:global-network-sum-map-mentions"
  (statement := /-- $\sum_{C\in F}k\,[C\text{ mentions }x_i]=k\cdot\mathrm{occ}_F(i)$ (sum over
    the list of the clauses). -/)]
theorem CNF.sum_map_mentions (F : CNF n) (i : Fin n) (k : ℕ) :
    (F.map fun C : Clause n => if C.mentions i = true then k else 0).sum = k * F.occ i := by
  unfold CNF.occ
  induction F with
  | nil => simp
  | cons C F ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : C.mentions i = true
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring

@[blueprint "aux:global-network-sum-ite-mentions"
  (statement := /-- $\sum_{j}k\,[C_j\text{ mentions }x_i]=k\cdot\mathrm{occ}_F(i)$ (sum over
    the indices of the clauses). -/)]
theorem CNF.sum_ite_mentions (F : CNF n) (i : Fin n) (k : ℕ) :
    ∑ j : Fin F.length, (if (F.get j).mentions i = true then k else 0) = k * F.occ i := by
  rw [← F.sum_map_mentions i k]
  exact Fin.sum_univ_fun_getElem F fun C : Clause n => if C.mentions i = true then k else 0

@[blueprint "aux:global-network-deg-var"
  (statement := /-- In the incidence network of a CNF of width at most $k$, the degree of the
    variable vertex $i$ is at most $k\cdot\mathrm{occ}_F(i)$: every clause that mentions
    $x_i$ contributes at most $k$ wires, the other clauses none. -/)]
theorem CNF.degU_toNetwork_le (F : CNF n) (k : ℕ) (hk : F.width ≤ k) (i : Fin n) :
    F.toNetwork.toBigraph.degU i ≤ k * F.occ i := by
  have h0 : F.toNetwork.toBigraph.degU i
      = (univ.filter fun e : F.Occ => (F.occLit e).1 = i).card := rfl
  rw [h0, F.card_occ_var i, ← F.sum_ite_mentions i k]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : (F.get j).mentions i = true
  · rw [ite_eq_left h]
    exact (Clause.card_var_le_length (F.get j) i).trans
      ((CNF.width_le_iff F k).1 hk _ (List.get_mem F j))
  · rw [ite_eq_right h]
    exact (Clause.card_var_eq_zero (F.get j) i (by simpa using h)).le

@[blueprint "aux:global-cnf-degree"
  (statement := /-- \textbf{A CNF of bounded occurrence gives a bounded-degree network.} If
    $F$ has width at most $k$ and every variable occurs in at most $\Delta$ clauses, its
    incidence network has maximum degree at most $k\Delta$: a clause vertex has at most $k$
    wires, and a variable vertex has at most $k$ wires for each of the at most $\Delta$
    clauses that mention it (a clause may repeat a variable). (Tested: T5.1.) -/)]
theorem CNF.toNetwork_maxDegLE (F : CNF n) (k Δ : ℕ) (hk : F.width ≤ k) (hΔ : F.maxOcc ≤ Δ) :
    F.toNetwork.MaxDegLE (k * Δ) := by
  change (∀ u, F.toNetwork.toBigraph.degU u ≤ k * Δ) ∧
    ∀ v, F.toNetwork.toBigraph.degV v ≤ k * Δ
  refine ⟨fun i => ?_, fun j => ?_⟩
  · /-- Step 1 (variable vertices): $\deg(i)\le k\cdot\mathrm{occ}_F(i)\le k\Delta$. -/
    exact (F.degU_toNetwork_le k hk i).trans
      (Nat.mul_le_mul_left k ((CNF.maxOcc_le_iff F Δ).1 hΔ i))
  · /-- Step 2 (clause vertices): $\deg(j)=|C_j|\le k\Delta$, because a non-empty clause
    forces $\Delta\ge1$. -/
    rw [F.degV_toNetwork j]
    exact F.length_get_le_mul k Δ hk hΔ j

/-! ### Satisfying assignments and solutions of the incidence network -/

@[blueprint "aux:global-network-eval-var"
  (statement := /-- In the incidence network of a CNF, the predicate of the variable vertex
    $i$ holds at $z\in\{0,1\}^E$ iff all the occurrences of the variable $x_i$ carry the same
    bit. -/)]
theorem CNF.evalU_toNetwork_iff (F : CNF n) (i : Fin n) (z : F.Occ → Bool) :
    F.toNetwork.evalU i z = true
      ↔ ∀ e e' : F.Occ, (F.occLit e).1 = i → (F.occLit e').1 = i → z e = z e' := by
  unfold Network.evalU
  change decide _ = true ↔ _
  rw [decide_eq_true_iff]
  exact ⟨fun h e e' he he' => h ⟨e, he⟩ ⟨e', he'⟩, fun h e e' => h e.1 e'.1 e.2 e'.2⟩

@[blueprint "aux:global-network-eval-clause"
  (statement := /-- In the incidence network of a CNF, the predicate of the clause vertex $j$
    holds at $z\in\{0,1\}^E$ iff some position $p$ of the clause $C_j$, with literal $(v,b)$,
    carries the bit $z_{(j,p)}=b$. -/)]
theorem CNF.evalV_toNetwork_iff (F : CNF n) (j : Fin F.length) (z : F.Occ → Bool) :
    F.toNetwork.evalV j z = true
      ↔ ∃ p : Fin (F.get j).length, z ⟨j, p⟩ = ((F.get j).get p).2 := by
  unfold Network.evalV
  change decide _ = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨j', p⟩, rfl⟩, h⟩
    exact ⟨p, h⟩
  · rintro ⟨p, h⟩
    exact ⟨⟨⟨j, p⟩, rfl⟩, h⟩

@[blueprint "aux:global-network-forall-mem-get"
  (statement := /-- ``Every clause of $F$ contains a literal that is true under $\sigma$'',
    stated over the members of the lists and over the indices $(j,p)$ of the clauses and of
    their positions. -/)]
theorem CNF.forall_mem_iff_forall_get (F : CNF n) (σ : Fin n → Bool) :
    (∀ C ∈ F, ∃ l ∈ C, σ l.1 = l.2)
      ↔ ∀ j : Fin F.length, ∃ p : Fin (F.get j).length,
          σ ((F.get j).get p).1 = ((F.get j).get p).2 := by
  constructor
  · intro h j
    obtain ⟨l, hl, hσ⟩ := h (F.get j) (List.get_mem F j)
    obtain ⟨p, rfl⟩ := List.mem_iff_get.1 hl
    exact ⟨p, hσ⟩
  · intro h C hC
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hC
    obtain ⟨p, hp⟩ := h j
    exact ⟨(F.get j).get p, List.get_mem _ p, hp⟩

@[blueprint "aux:global-network-eval-iff-solution"
  (statement := /-- An assignment $\sigma$ of the declared variables satisfies $F$ iff its
    pull-back $z_e:=\sigma(\mathrm{var}\,e)$ to the literal occurrences is a solution of the
    incidence network (the variable predicates hold for every pull-back). -/)]
theorem CNF.eval_iff_mem_solutions (F : CNF n) (σ : Fin n → Bool) :
    F.eval σ = true ↔ (fun e : F.Occ => σ (F.occLit e).1) ∈ F.toNetwork.solutions := by
  rw [Network.mem_solutions, CNF.eval_eq_true_iff, F.forall_mem_iff_forall_get σ]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [F.evalU_toNetwork_iff]
      intro e e' he he'
      show σ (F.occLit e).1 = σ (F.occLit e').1
      rw [he, he']
    · rw [F.evalV_toNetwork_iff]
      exact h j
  · rintro ⟨-, h⟩ j
    exact (F.evalV_toNetwork_iff j _).1 (h j)

@[blueprint "aux:global-network-exists-assign"
  (statement := /-- An assignment $z$ of the literal occurrences that gives the same bit to
    any two occurrences of the same variable is the pull-back of an assignment $\sigma_0$ of
    the declared variables: $\sigma_0(\mathrm{var}\,e)=z_e$ for every occurrence $e$. -/)]
theorem CNF.exists_assign_of_consistent (F : CNF n) (z : F.Occ → Bool)
    (hz : ∀ e e' : F.Occ, (F.occLit e).1 = (F.occLit e').1 → z e = z e') :
    ∃ σ₀ : Fin n → Bool, ∀ e : F.Occ, σ₀ (F.occLit e).1 = z e := by
  refine ⟨fun i => decide (∃ e : F.Occ, (F.occLit e).1 = i ∧ z e = true), fun e => ?_⟩
  change decide (∃ e' : F.Occ, (F.occLit e').1 = (F.occLit e).1 ∧ z e' = true) = z e
  cases h : z e
  · rw [decide_eq_false_iff_not]
    rintro ⟨e', he', hz'⟩
    rw [hz e' e he', h] at hz'
    exact Bool.false_ne_true hz'
  · rw [decide_eq_true_iff]
    exact ⟨e, rfl, h⟩

@[blueprint "aux:global-network-pull-eq-iff"
  (statement := /-- If $z$ is the pull-back of $\sigma_0$, then $z$ is the pull-back of
    $\sigma$ iff $\sigma$ and $\sigma_0$ agree on every variable that occurs in $F$. -/)]
theorem CNF.pull_eq_iff (F : CNF n) (σ σ₀ : Fin n → Bool) (z : F.Occ → Bool)
    (h₀ : ∀ e : F.Occ, σ₀ (F.occLit e).1 = z e) :
    (fun e : F.Occ => σ (F.occLit e).1) = z
      ↔ ∀ i : Fin n, i ∉ (univ.filter fun i : Fin n => ∀ e : F.Occ, (F.occLit e).1 ≠ i) →
          σ i = σ₀ i := by
  constructor
  · intro h i hi
    rw [Finset.mem_filter] at hi
    have hi' : ∃ e : F.Occ, (F.occLit e).1 = i := by
      by_contra hne
      exact hi ⟨Finset.mem_univ i, fun e he => hne ⟨e, he⟩⟩
    obtain ⟨e, rfl⟩ := hi'
    have hσ : σ (F.occLit e).1 = z e := congrFun h e
    rw [h₀ e]
    exact hσ
  · intro h
    funext e
    show σ (F.occLit e).1 = z e
    rw [← h₀ e]
    apply h
    rw [Finset.mem_filter]
    exact fun hmem => hmem.2 e rfl

@[blueprint "aux:global-network-agree-pi"
  (statement := /-- The assignments $\sigma\in\{0,1\}^\iota$ that agree with $\sigma_0$
    outside a set $S$ form the product set $\prod_{i\in S}\{0,1\}\times
    \prod_{i\notin S}\{\sigma_0(i)\}$. -/)]
theorem filter_agree_off_eq_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (σ₀ : ι → Bool) [DecidablePred fun σ : ι → Bool => ∀ i, i ∉ S → σ i = σ₀ i] :
    (univ.filter fun σ : ι → Bool => ∀ i, i ∉ S → σ i = σ₀ i)
      = Fintype.piFinset fun i => if i ∈ S then (univ : Finset Bool) else {σ₀ i} := by
  ext σ
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨-, h⟩ i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact Finset.mem_univ _
    · rw [ite_eq_right hi, Finset.mem_singleton]
      exact h i hi
  · intro h
    refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
    have hmem := h i
    rw [ite_eq_right hi, Finset.mem_singleton] at hmem
    exact hmem

@[blueprint "aux:global-network-card-pi"
  (statement := /-- The product set $\prod_{i\in S}\{0,1\}\times\prod_{i\notin S}
    \{\sigma_0(i)\}$ has $2^{|S|}$ elements. -/)]
theorem card_piFinset_ite_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (σ₀ : ι → Bool) :
    (Fintype.piFinset fun i => if i ∈ S then (univ : Finset Bool) else {σ₀ i}).card
      = 2 ^ S.card := by
  rw [Fintype.card_piFinset]
  have h : ∀ i, (if i ∈ S then (univ : Finset Bool) else {σ₀ i}).card
      = if i ∈ S then 2 else 1 := by
    intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ite_eq_left hi, Finset.card_univ, Fintype.card_bool]
    · rw [ite_eq_right hi, ite_eq_right hi, Finset.card_singleton]
  simp_rw [h]
  rw [Fintype.prod_ite_mem, Finset.prod_const]

@[blueprint "aux:global-network-card-agree"
  (statement := /-- There are $2^{|S|}$ assignments $\sigma\in\{0,1\}^\iota$ that agree with
    a given $\sigma_0$ outside a set $S$. -/)]
theorem card_filter_agree_off {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (σ₀ : ι → Bool) [DecidablePred fun σ : ι → Bool => ∀ i, i ∉ S → σ i = σ₀ i] :
    (univ.filter fun σ : ι → Bool => ∀ i, i ∉ S → σ i = σ₀ i).card = 2 ^ S.card := by
  rw [filter_agree_off_eq_piFinset, card_piFinset_ite_mem]

@[blueprint "aux:global-network-card-fiber"
  (statement := /-- Every $z\in\{0,1\}^E$ that satisfies the variable predicates of the
    incidence network of $F$ is the pull-back of exactly $2^u$ assignments of the declared
    variables, $u$ the number of the declared variables that do not occur in $F$. -/)]
theorem CNF.card_fiber (F : CNF n) (z : F.Occ → Bool)
    (hz : ∀ i, F.toNetwork.evalU i z = true) :
    (univ.filter fun σ : Fin n → Bool => (fun e : F.Occ => σ (F.occLit e).1) = z).card
      = 2 ^ (univ.filter fun i : Fin n => ∀ e : F.Occ, (F.occLit e).1 ≠ i).card := by
  obtain ⟨σ₀, h₀⟩ := F.exists_assign_of_consistent z fun e e' he =>
    (F.evalU_toNetwork_iff (F.occLit e').1 z).1 (hz (F.occLit e').1) e e' he rfl
  have hfil : (univ.filter fun σ : Fin n → Bool => (fun e : F.Occ => σ (F.occLit e).1) = z)
      = univ.filter fun σ : Fin n → Bool => ∀ i : Fin n,
          i ∉ (univ.filter fun i : Fin n => ∀ e : F.Occ, (F.occLit e).1 ≠ i) → σ i = σ₀ i :=
    Finset.filter_congr fun σ _ => F.pull_eq_iff σ σ₀ z h₀
  rw [hfil]
  exact card_filter_agree_off _ σ₀

@[blueprint "aux:global-network-card-fiberwise"
  (statement := /-- If every fiber of $\varphi:\alpha\to\beta$ over a point of $T\subseteq
    \beta$ has $c$ elements, then $|\varphi^{-1}(T)|=c\,|T|$. -/)]
theorem card_filter_mem_eq_mul {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β)
    (T : Finset β) (c : ℕ) (h : ∀ z ∈ T, (univ.filter fun a : α => φ a = z).card = c) :
    (univ.filter fun a : α => φ a ∈ T).card = c * T.card := by
  have hmaps : Set.MapsTo φ ↑(univ.filter fun a : α => φ a ∈ T) ↑T := by
    intro a ha
    exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have h2 : ∀ z ∈ T,
      ((univ.filter fun a : α => φ a ∈ T).filter fun a => φ a = z).card = c := by
    intro z hz
    rw [← h z hz]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h'.2, fun h' => ⟨by rw [h']; exact hz, h'⟩⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

@[blueprint "aux:global-cnf-solutions"
  (statement := /-- \textbf{Counting through the incidence network.} The number of satisfying
    assignments of a CNF $F$ on $n$ declared variables is $2^{u}$ times the number of
    solutions of its incidence network, where $u$ is the number of the declared variables
    that do not occur in $F$. (Tested: T5.1.) -/)]
theorem CNF.card_sat_eq (F : CNF n) :
    ((univ.filter fun σ : Fin n → Bool => F.eval σ = true).card : ℤ)
      = 2 ^ (univ.filter fun i : Fin n => ∀ e : F.Occ, (F.occLit e).1 ≠ i).card
        * F.toNetwork.numSolutions := by
  /-- Step 1: the number of solutions of the network is the cardinality of its solution
  set. -/
  rw [F.toNetwork.numSolutions_eq_card]
  /-- Step 2: $\sigma$ satisfies $F$ iff its pull-back $e\mapsto\sigma(\mathrm{var}\,e)$
  to the literal occurrences is a solution of the network. -/
  have hfil : (univ.filter fun σ : Fin n → Bool => F.eval σ = true)
      = univ.filter fun σ : Fin n → Bool =>
          (fun e : F.Occ => σ (F.occLit e).1) ∈ F.toNetwork.solutions :=
    Finset.filter_congr fun σ _ => F.eval_iff_mem_solutions σ
  /-- Step 3: every solution is the pull-back of exactly $2^u$ assignments (the variables
  that do not occur are free). -/
  have key := card_filter_mem_eq_mul (fun (σ : Fin n → Bool) (e : F.Occ) => σ (F.occLit e).1)
    F.toNetwork.solutions _ (fun z hz => F.card_fiber z ((F.toNetwork.mem_solutions z).1 hz).1)
  rw [hfil]
  exact_mod_cast key

end CNF

end TC0SubExp
