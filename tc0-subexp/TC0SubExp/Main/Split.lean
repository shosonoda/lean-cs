import TC0SubExp.Main.SplitDefs
import TC0SubExp.Main.CopyReduction
import TC0SubExp.Main.TransferBounds
import TC0SubExp.Proof.Branch

/-!
# Clause splitting and the compression of the variables

Theorem module on the definitions of `TC0SubExp.Main.SplitDefs`.

## Compression of the variables

For a list `R` of clauses over any type of variables, with `N = (occVars R).length`:

* `map_get_compress`: replacing the variable `i` of `compress R` by the `i`-th occurring
  variable gives `R` back; hence `compress R` has the clause lengths of `R`
  (`map_length_compress`, `length_compress`, `width_compress`, `numLits_compress`).
* `length_occVars_le`: `N` is at most the number of literal occurrences of `R`.
* `exists_assignment_of_compress_satisfiable`: a satisfying assignment of `compress R` gives an
  assignment of the variables of `R` under which every clause of `R` has a true literal.
* `PTK.Derives.of_compress`: a PTK derivation from the clause sequents of `compress R` gives a
  derivation of the same depth and size from the sequents of the clauses of `R`.
* For a CNF `F` on `n` declared variables: `CNF.numOccVars_le`, `CNF.rename_compress`,
  `CNF.compress_satisfiable_iff`-direction `CNF.satisfiable_of_compress`,
  `PTK.Refutation.of_compress` (a refutation of `compress F` gives a refutation of `F` of the
  same depth and size).

## Clause splitting (`F.split`, a CNF on `F.splitVars` variables)

* `CNF.width_split_le`: `F.split` has width at most `3`.
* `Clause.size_splitG`, `Clause.splitG_of_length_le_three`: the exact overhead for one clause:
  a clause with `w ≥ 4` literals becomes `w - 2` clauses with three literals each, and a clause
  with at most three literals is kept.
* `CNF.length_split_le`, `CNF.numLits_split_le`, `CNF.splitVars_le`, `CNF.encLength_split_le`:
  at most `|F|_cl + m` clauses, at most `3m` literal occurrences, at most `3m` variables,
  encoding length at most `7 |F|` (`m` the number of literal occurrences of `F`).
* `CNF.satisfiable_of_split`, `CNF.split_satisfiable_iff` (`lem:clausesplit-sat`): `F.split` is
  satisfiable iff `F` is (only the first direction is used).
* `PTK.Derives.of_split`, `PTK.Refutation.of_split` (`lem:clausesplit-refutation`): a PTK
  refutation of `F.split` of depth `d` and size `s` gives a PTK refutation of `F` of depth at
  most `max (d + 2) 3` and size at most `s (2W + 1) + |F.split|_cl (10 (W+1)² + 12 (W+2))`, `W`
  the width of `F`: substitute the disjunction of the suffix for every suffix variable, and
  derive the substituted clauses of the chains from the clause of `F`.
* `exists_refutation_of_sparse_split`: from a refutation bound
  `2^(c m / log₂ log₂ (m+4)) (|H|+2)^c` for CNFs of width three and occurrence number five,
  every unsatisfiable CNF `F` (of any width) with `m` literal occurrences has a refutation of
  size `2^(3c · m / log₂ log₂ (m+4)) (|F|+2)^(16c+19)`.
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Renaming the variables of the literal formulas -/

@[blueprint "aux:split-ofclause-rename"
  (statement := /-- For a clause $C$ over $V$ and a map $f\colon V\to W$ of variables,
    substituting the variable $f(v)$ for every variable $v$ in the literal formulas of $C$
    gives the literal formulas of the renamed clause. -/)]
theorem ofClause_map_subst_var {V W : Type*} (f : V → W) (C : List (V × Bool)) :
    (ofClause C).map (Formula.subst fun v => var (f v)) =
      ofClause (C.map fun l => (f l.1, l.2)) := by
  have h : ∀ l : V × Bool, (ofLit l).subst (fun v => var (f v)) = ofLit (f l.1, l.2) := by
    rintro ⟨v, _ | _⟩ <;> simp [ofLit]
  simp [ofClause, List.map_map, Function.comp_def, h]

@[blueprint "aux:split-ofclause-rename-subst"
  (statement := /-- For a clause $C$ over $V$, a map $f\colon V\to W$ of variables and a
    substitution $\theta$ on $W$: applying $\theta$ to the literal formulas of the renamed
    clause $C[f]$ is applying $\theta\circ f$ to the literal formulas of $C$. -/)]
theorem ofClause_map_subst_comp {V W U : Type*} (f : V → W) (θ : W → Formula U)
    (C : List (V × Bool)) :
    (ofClause (C.map fun l => (f l.1, l.2))).map (Formula.subst θ) =
      (ofClause C).map (Formula.subst fun v => θ (f v)) := by
  have h : ∀ l : V × Bool, (ofLit (f l.1, l.2)).subst θ = (ofLit l).subst fun v => θ (f v) := by
    rintro ⟨v, _ | _⟩ <;> simp [ofLit]
  simp [ofClause, List.map_map, Function.comp_def, h]

/-! ### Compression of the variables -/

section Compress

variable {V : Type u} [DecidableEq V]

@[blueprint "aux:split-occvars-nodup"
  (statement := /-- The list $\mathrm{vars}(R)$ has no repetitions. -/)]
theorem nodup_occVars (R : List (List (V × Bool))) : (occVars R).Nodup :=
  List.nodup_dedup _

@[blueprint "aux:split-occvars-length"
  (statement := /-- The number of variables that occur in $R$ is at most the number of literal
    occurrences of $R$. -/)]
theorem length_occVars_le (R : List (List (V × Bool))) :
    (occVars R).length ≤ (R.map List.length).sum := by
  have h := (List.dedup_sublist (R.flatten.map Prod.fst)).length_le
  rwa [List.length_map, List.length_flatten] at h

@[blueprint "aux:split-compress-get"
  (statement := /-- \emph{Decompression.} Replacing every variable $x_i$ of $R^{\flat}$ by the
    $i$-th variable $v_i$ of $\mathrm{vars}(R)$ gives $R$ back. -/)]
theorem map_get_compress (R : List (List (V × Bool))) :
    (compress R).map (fun C => C.map fun l => ((occVars R).get l.1, l.2)) = R := by
  unfold compress
  rw [List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val R]
  refine List.map_congr_left fun C _ => ?_
  rw [Function.comp_apply, List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val C.1]
  refine List.map_congr_left fun l _ => ?_
  simp [List.getElem_idxOf]

@[blueprint "aux:split-compress-shape"
  (statement := /-- $R^{\flat}$ has the same list of clause lengths as $R$. -/)]
theorem map_length_compress (R : List (List (V × Bool))) :
    (compress R).map List.length = R.map List.length := by
  have h := congrArg (List.map List.length) (map_get_compress R)
  rw [List.map_map] at h
  rw [← h]
  exact List.map_congr_left fun C _ => by simp

@[blueprint "aux:split-compress-length"
  (statement := /-- $R^{\flat}$ has as many clauses as $R$. -/)]
theorem length_compress (R : List (List (V × Bool))) : (compress R).length = R.length := by
  simp [compress]

@[blueprint "aux:split-compress-width"
  (statement := /-- The width of $R^{\flat}$ is the maximal length of a clause of $R$. -/)]
theorem width_compress_le (R : List (List (V × Bool))) {k : ℕ} (h : ∀ C ∈ R, C.length ≤ k) :
    (compress R).width ≤ k := by
  rw [CNF.width_le_iff]
  intro C hC
  have h1 : C.length ∈ (compress R).map List.length := List.mem_map_of_mem hC
  rw [map_length_compress] at h1
  obtain ⟨C', hC', hlen⟩ := List.mem_map.1 h1
  rw [← hlen]
  exact h C' hC'

@[blueprint "aux:split-compress-numlits"
  (statement := /-- $R^{\flat}$ has as many literal occurrences as $R$. -/)]
theorem numLits_compress (R : List (List (V × Bool))) :
    (compress R).numLits = (R.map List.length).sum :=
  congrArg List.sum (map_length_compress R)

@[blueprint "aux:split-compress-sat"
  (statement := /-- \emph{Compression, semantics.} If $R^{\flat}$ is satisfiable, then there
    is an assignment $\tau\colon V\to\{0,1\}$ under which every clause of $R$ has a true
    literal: $\tau(v_i)$ is the value of $x_i$. -/)]
theorem exists_assignment_of_compress_satisfiable {R : List (List (V × Bool))}
    (h : (compress R).Satisfiable) :
    ∃ τ : V → Bool, ∀ C ∈ R, ∃ l ∈ C, τ l.1 = l.2 := by
  obtain ⟨τ₀, hτ₀⟩ := h
  rw [CNF.eval_eq_true_iff] at hτ₀
  refine ⟨fun v => if hv : v ∈ occVars R then
    τ₀ ⟨(occVars R).idxOf v, List.idxOf_lt_length_of_mem hv⟩ else false, fun C hC => ?_⟩
  rw [← map_get_compress R] at hC
  obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.1 hC
  obtain ⟨l, hl, hτl⟩ := hτ₀ C₀ hC₀
  refine ⟨((occVars R).get l.1, l.2), List.mem_map_of_mem hl, ?_⟩
  have hmem : (occVars R).get l.1 ∈ occVars R := List.get_mem _ _
  have hidx : (occVars R).idxOf ((occVars R).get l.1) = l.1.1 :=
    (nodup_occVars R).idxOf_getElem l.1.1 l.1.2
  simp only [hmem, ↓reduceDIte]
  rw [← hτl]
  congr 1
  exact Fin.ext hidx

@[blueprint "aux:split-compress-sat-conv"
  (statement := /-- \emph{Compression, semantics (converse).} If some assignment
    $\tau\colon V\to\{0,1\}$ makes a literal of every clause of $R$ true, then $R^{\flat}$ is
    satisfiable (by $x_i\mapsto\tau(v_i)$). -/)]
theorem compress_satisfiable_of_assignment {R : List (List (V × Bool))} (τ : V → Bool)
    (h : ∀ C ∈ R, ∃ l ∈ C, τ l.1 = l.2) : (compress R).Satisfiable := by
  refine ⟨fun i => τ ((occVars R).get i), (CNF.eval_eq_true_iff _ _).2 fun C₀ hC₀ => ?_⟩
  have hmem := List.mem_map_of_mem
    (f := fun C : Clause (occVars R).length => C.map fun l => ((occVars R).get l.1, l.2)) hC₀
  rw [map_get_compress] at hmem
  obtain ⟨l, hl, hτ⟩ := h _ hmem
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
  exact ⟨l₀, hl₀, hτ⟩

@[blueprint "aux:split-compress-derives"
  (statement := /-- \emph{Compression, derivations.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_{R^{\flat}}}S$, then
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S[x_i\mapsto v_i]$, where $\mathcal H$ is the set of the
    sequents $\Rightarrow\ell_1,\dots,\ell_k$ of the clauses of $R$: rename the variables back.
    Neither the depth nor the size changes. -/)]
theorem PTK.Derives.of_compress {R : List (List (V × Bool))} {d s : ℕ}
    {S : Sequent (Fin (occVars R).length)} (h : PTK.Derives (compress R).hyps d s S) :
    PTK.Derives {T : Sequent V | ∃ C ∈ R, T = ([] ⟹ ofClause C)} d s
      (S.subst fun i => var ((occVars R).get i)) := by
  refine (h.rename fun i => (occVars R).get i).mono_hyps ?_
  rintro _ ⟨H, hH, rfl⟩
  obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hH
  refine ⟨C.map fun l => ((occVars R).get l.1, l.2), ?_, ?_⟩
  · have hmem := List.mem_map_of_mem
      (f := fun C : Clause (occVars R).length => C.map fun l => ((occVars R).get l.1, l.2)) hC
    rwa [map_get_compress] at hmem
  · rw [Clause.toSequent, Sequent.subst_mk, List.map_nil, ofClause_map_subst_var]

end Compress

/-! ### Compression of a CNF to its occurring variables -/

section CompressCNF

variable {n : ℕ}

@[blueprint "aux:split-numoccvars-le"
  (statement := /-- The number of occurring variables of a CNF on $n$ declared variables is at
    most $n$ and at most the number of literal occurrences. -/)]
theorem CNF.numOccVars_le (F : CNF n) : F.numOccVars ≤ n ∧ F.numOccVars ≤ F.numLits := by
  refine ⟨?_, length_occVars_le F⟩
  have h := (nodup_occVars F).length_le_card
  rwa [Fintype.card_fin] at h

@[blueprint "aux:split-compress-rename"
  (statement := /-- For a CNF $F$ with occurring variables $v_0,\dots,v_{N-1}$:
    $F^{\flat}[x_i\mapsto v_i]=F$. -/)]
theorem CNF.rename_compress (F : CNF n) :
    CNF.rename (fun i => (occVars F).get i) (compress F) = F :=
  map_get_compress F

@[blueprint "aux:split-compress-cnf-sat"
  (statement := /-- If the compression $F^{\flat}$ of a CNF $F$ to its occurring variables is
    satisfiable, then $F$ is satisfiable. -/)]
theorem CNF.satisfiable_of_compress {F : CNF n} (h : (compress F).Satisfiable) :
    F.Satisfiable := by
  obtain ⟨τ, hτ⟩ := exists_assignment_of_compress_satisfiable h
  exact (CNF.satisfiable_iff F).2 ⟨τ, hτ⟩

@[blueprint "aux:split-compress-cnf-enclength"
  (statement := /-- The compression $F^{\flat}$ of a CNF $F$ has the clause lengths of $F$; its
    encoding length is $N+|F|_{\rm cl}+m\le|F|$, where $N\le n$ is the number of occurring
    variables. -/)]
theorem CNF.encLength_compress_le (F : CNF n) : (compress F).encLength ≤ F.encLength := by
  have h1 := length_compress F
  have h2 := numLits_compress F
  have h3 := (CNF.numOccVars_le F).1
  simp only [CNF.encLength, CNF.numVars, CNF.numClauses, CNF.numOccVars] at h1 h2 h3 ⊢
  have h4 : F.numLits = (F.map List.length).sum := rfl
  omega

@[blueprint "lem:compress-refutation"
  (statement := /-- \emph{Occurring variables, refutations.} Every PTK refutation of the
    compression $F^{\flat}$ of a CNF $F$ to its occurring variables gives a PTK refutation of
    $F$ of the same depth and size (at most): rename the variables back. -/)]
theorem PTK.Refutation.of_compress {F : CNF n} (π : PTK.Refutation (compress F)) :
    ∃ π' : PTK.Refutation F, π'.depth ≤ π.depth ∧ π'.size ≤ π.size := by
  have h := PTK.Derives.of_compress (PTK.exists_refutation_iff_derives.1 ⟨π, le_rfl, le_rfl⟩)
  refine PTK.exists_refutation_iff_derives.2 (h.mono_hyps ?_)
  rintro _ ⟨C, hC, rfl⟩
  exact CNF.mem_hyps_iff.2 ⟨C, hC, rfl⟩

end CompressCNF

/-! ### The chains of clause splitting: shape and size -/

section Chain

variable {n : ℕ}

@[simp, blueprint "aux:split-chain-nil"
  (statement := /-- The chain of a literal $p$ and the empty list is the unit clause $(p)$
    (unfolding equation). -/)]
theorem Clause.chain_nil (prev : SplitVar n × Bool) :
    Clause.chain prev ([] : Clause n) = [[prev]] := rfl

@[blueprint "aux:split-chain-cons-long"
  (statement := /-- For a list $L=(a,S)$ with at least three literals,
    $\mathrm{ch}(p,L)$ is the clause $(p\vee a\vee y_S)$ followed by $\mathrm{ch}(\neg y_S,S)$
    (unfolding equation). -/)]
theorem Clause.chain_cons_of_two_le (prev : SplitVar n × Bool) (a : Lit n) {rest : Clause n}
    (h : 2 ≤ rest.length) :
    Clause.chain prev (a :: rest) =
      [prev, Lit.toSplit a, (Sum.inr rest, true)] ::
        Clause.chain (Sum.inr rest, false) rest := by
  rw [Clause.chain, ite_eq_left h]

@[blueprint "aux:split-chain-cons-short"
  (statement := /-- For a non-empty list $L$ with at most two literals, $\mathrm{ch}(p,L)$ is
    the single clause $(p\vee L)$ (unfolding equation). -/)]
theorem Clause.chain_cons_of_lt_two (prev : SplitVar n × Bool) (a : Lit n) {rest : Clause n}
    (h : rest.length < 2) :
    Clause.chain prev (a :: rest) = [prev :: (a :: rest).map Lit.toSplit] := by
  rw [Clause.chain, ite_eq_right (by omega)]

@[blueprint "aux:split-chain-width"
  (statement := /-- Every clause of a chain has at most three literals. -/)]
theorem Clause.length_le_of_mem_chain (L : Clause n) :
    ∀ (prev : SplitVar n × Bool), ∀ C' ∈ Clause.chain prev L, C'.length ≤ 3 := by
  induction L with
  | nil =>
    intro prev C' hC'
    rw [Clause.chain_nil, List.mem_singleton] at hC'
    simp [hC']
  | cons a rest ih =>
    intro prev C' hC'
    by_cases h2 : 2 ≤ rest.length
    · rw [Clause.chain_cons_of_two_le prev a h2] at hC'
      rcases List.mem_cons.1 hC' with rfl | hC'
      · simp
      · exact ih _ C' hC'
    · rw [Clause.chain_cons_of_lt_two prev a (by omega), List.mem_singleton] at hC'
      rw [hC']
      simp only [List.length_cons, List.length_map]
      omega

@[blueprint "aux:split-chain-length"
  (statement := /-- The chain of a literal and a list of $m$ literals has at most $m+1$
    clauses (exactly $\max(1,m-1)$). -/)]
theorem Clause.length_chain_le (L : Clause n) :
    ∀ prev : SplitVar n × Bool, (Clause.chain prev L).length ≤ L.length + 1 := by
  induction L with
  | nil => intro prev; simp
  | cons a rest ih =>
    intro prev
    by_cases h2 : 2 ≤ rest.length
    · rw [Clause.chain_cons_of_two_le prev a h2, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (ih _)
    · rw [Clause.chain_cons_of_lt_two prev a (by omega)]
      simp

@[blueprint "aux:split-chain-numlits"
  (statement := /-- The chain of a literal and a list of $m$ literals has at most $3m+1$
    literal occurrences (exactly $m+1$ for $m\le2$ and $3(m-1)$ for $m\ge3$). -/)]
theorem Clause.numLits_chain_le (L : Clause n) :
    ∀ prev : SplitVar n × Bool,
      ((Clause.chain prev L).map List.length).sum ≤ 3 * L.length + 1 := by
  induction L with
  | nil => intro prev; simp
  | cons a rest ih =>
    intro prev
    by_cases h2 : 2 ≤ rest.length
    · have h := ih (Sum.inr rest, false)
      rw [Clause.chain_cons_of_two_le prev a h2]
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]
      omega
    · rw [Clause.chain_cons_of_lt_two prev a (by omega)]
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map, List.map_nil,
        List.sum_nil]
      omega

@[blueprint "aux:split-clause-length"
  (statement := /-- The split of a clause with $w$ literals has at most $w+1$ clauses (exactly
    $\max(1,w-2)$). -/)]
theorem Clause.length_splitG_le (C : Clause n) : (Clause.splitG C).length ≤ C.length + 1 := by
  cases C with
  | nil => simp [Clause.splitG]
  | cons l rest =>
    have h := Clause.length_chain_le rest (Lit.toSplit l)
    simp only [Clause.splitG, List.length_cons]
    omega

@[blueprint "aux:split-clause-numlits"
  (statement := /-- The split of a clause with $w$ literals has at most $3w$ literal
    occurrences (exactly $w$ for $w\le3$ and $3(w-2)$ for $w\ge4$). -/)]
theorem Clause.numLits_splitG_le (C : Clause n) :
    ((Clause.splitG C).map List.length).sum ≤ 3 * C.length := by
  cases C with
  | nil => simp [Clause.splitG]
  | cons l rest =>
    have h := Clause.numLits_chain_le rest (Lit.toSplit l)
    simp only [Clause.splitG, List.length_cons]
    omega

@[blueprint "aux:split-clause-width"
  (statement := /-- Every clause of the split of a clause has at most three literals. -/)]
theorem Clause.length_le_of_mem_splitG {C : Clause n} {C' : List (SplitVar n × Bool)}
    (h : C' ∈ Clause.splitG C) : C'.length ≤ 3 := by
  cases C with
  | nil =>
    rw [Clause.splitG, List.mem_singleton] at h
    simp [h]
  | cons l rest => exact Clause.length_le_of_mem_chain rest _ C' h

@[blueprint "aux:split-chain-length-eq"
  (statement := /-- The chain of a literal and a list of $m$ literals has exactly
    $\max(1,m-1)$ clauses. -/)]
theorem Clause.length_chain (L : Clause n) :
    ∀ prev : SplitVar n × Bool, (Clause.chain prev L).length = max 1 (L.length - 1) := by
  induction L with
  | nil => intro prev; rfl
  | cons a rest ih =>
    intro prev
    by_cases h2 : 2 ≤ rest.length
    · rw [Clause.chain_cons_of_two_le prev a h2, List.length_cons, ih, List.length_cons]
      omega
    · rw [Clause.chain_cons_of_lt_two prev a (by omega)]
      simp only [List.length_cons, List.length_nil]
      omega

@[blueprint "aux:split-chain-numlits-eq"
  (statement := /-- The chain of a literal and a list of $m$ literals has exactly $m+1$
    literal occurrences if $m\le2$ and $3(m-1)$ if $m\ge3$. -/)]
theorem Clause.numLits_chain (L : Clause n) :
    ∀ prev : SplitVar n × Bool, ((Clause.chain prev L).map List.length).sum =
      if L.length ≤ 2 then L.length + 1 else 3 * (L.length - 1) := by
  induction L with
  | nil => intro prev; rfl
  | cons a rest ih =>
    intro prev
    by_cases h2 : 2 ≤ rest.length
    · have h := ih (Sum.inr rest, false)
      rw [Clause.chain_cons_of_two_le prev a h2]
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, h]
      split_ifs <;> omega
    · rw [Clause.chain_cons_of_lt_two prev a (by omega)]
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_map, List.map_nil,
        List.sum_nil]
      split_ifs <;> omega

@[blueprint "lem:clausesplit-exact"
  (statement := /-- \emph{Clause splitting, exact overhead.} The split of a clause with $w$
    literals has exactly $\max(1,w-2)$ clauses and exactly $w$ literal occurrences if $w\le3$
    and $3(w-2)$ if $w\ge4$: a clause with at most three literals is kept, and a clause with
    $w\ge4$ literals becomes $w-2$ clauses of three literals. -/)]
theorem Clause.size_splitG (C : Clause n) :
    (Clause.splitG C).length = max 1 (C.length - 2) ∧
      ((Clause.splitG C).map List.length).sum =
        if C.length ≤ 3 then C.length else 3 * (C.length - 2) := by
  cases C with
  | nil => exact ⟨rfl, rfl⟩
  | cons l rest =>
    have h1 := Clause.length_chain rest (Lit.toSplit l)
    have h2 := Clause.numLits_chain rest (Lit.toSplit l)
    refine ⟨?_, ?_⟩
    · simp only [Clause.splitG, List.length_cons, h1]
      omega
    · simp only [Clause.splitG, List.length_cons, h2]
      split_ifs <;> omega

@[blueprint "aux:split-clause-short"
  (statement := /-- The split of a clause with at most three literals is the clause
    itself. -/)]
theorem Clause.splitG_of_length_le_three {C : Clause n} (h : C.length ≤ 3) :
    Clause.splitG C = [C.map Lit.toSplit] := by
  cases C with
  | nil => rfl
  | cons l rest =>
    cases rest with
    | nil => rfl
    | cons a rest =>
      simp only [List.length_cons] at h
      rw [Clause.splitG, Clause.chain_cons_of_lt_two _ a (by omega)]
      rfl

end Chain

/-! ### The split CNF: size parameters -/

section SplitSize

variable {n : ℕ}

@[blueprint "aux:split-cnf-g-length"
  (statement := /-- The splits of the clauses of a CNF $F$ with $|F|_{\rm cl}$ clauses and $m$
    literal occurrences have at most $|F|_{\rm cl}+m$ clauses in total. -/)]
theorem CNF.length_splitG_le (F : CNF n) : F.splitG.length ≤ F.length + F.numLits := by
  induction F with
  | nil => simp [CNF.splitG]
  | cons C F ih =>
    have h := Clause.length_splitG_le C
    have e : CNF.numLits (C :: F) = C.length + CNF.numLits F := by
      simp [CNF.numLits, Clause.width]
    simp only [CNF.splitG, List.flatMap_cons, List.length_append, List.length_cons, e] at ih ⊢
    omega

@[blueprint "aux:split-cnf-g-numlits"
  (statement := /-- The splits of the clauses of a CNF with $m$ literal occurrences have at
    most $3m$ literal occurrences in total. -/)]
theorem CNF.numLits_splitG_le (F : CNF n) :
    (F.splitG.map List.length).sum ≤ 3 * F.numLits := by
  induction F with
  | nil => simp [CNF.splitG]
  | cons C F ih =>
    have h := Clause.numLits_splitG_le C
    have e : CNF.numLits (C :: F) = C.length + CNF.numLits F := by
      simp [CNF.numLits, Clause.width]
    simp only [CNF.splitG, List.flatMap_cons, List.map_append, List.sum_append, e] at ih ⊢
    omega

@[blueprint "lem:clausesplit-width"
  (statement := /-- \emph{Clause splitting, width.} The split CNF $F^{\mathrm{sp}}$ has width at
    most $3$, for every CNF $F$. -/)]
theorem CNF.width_split_le (F : CNF n) : F.split.width ≤ 3 :=
  width_compress_le _ fun C' hC' => by
    obtain ⟨C, -, hC'⟩ := List.mem_flatMap.1 hC'
    exact Clause.length_le_of_mem_splitG hC'

@[blueprint "aux:split-cnf-length"
  (statement := /-- $F^{\mathrm{sp}}$ has at most $|F|_{\rm cl}+m$ clauses, where $|F|_{\rm cl}$
    is the number of clauses and $m$ the number of literal occurrences of $F$. -/)]
theorem CNF.length_split_le (F : CNF n) : F.split.length ≤ F.length + F.numLits :=
  (length_compress F.splitG).le.trans (CNF.length_splitG_le F)

@[blueprint "aux:split-cnf-numlits"
  (statement := /-- $F^{\mathrm{sp}}$ has at most $3m$ literal occurrences, where $m$ is the
    number of literal occurrences of $F$. -/)]
theorem CNF.numLits_split_le (F : CNF n) : F.split.numLits ≤ 3 * F.numLits :=
  (numLits_compress F.splitG).le.trans (CNF.numLits_splitG_le F)

@[blueprint "aux:split-cnf-numvars"
  (statement := /-- $F^{\mathrm{sp}}$ has at most $3m$ variables, where $m$ is the number of
    literal occurrences of $F$ (every variable of $F^{\mathrm{sp}}$ occurs in it). -/)]
theorem CNF.splitVars_le (F : CNF n) : F.splitVars ≤ 3 * F.numLits :=
  (length_occVars_le F.splitG).trans (CNF.numLits_splitG_le F)

@[blueprint "lem:clausesplit-size"
  (statement := /-- \emph{Clause splitting, size.} Let $F$ be a CNF with $|F|_{\rm cl}$ clauses
    and $m$ literal occurrences. Then $F^{\mathrm{sp}}$ has at most $3m$ variables, at most
    $|F|_{\rm cl}+m$ clauses and at most $3m$ literal occurrences; its encoding length is at
    most $|F|_{\rm cl}+7m\le7|F|$. -/)]
theorem CNF.encLength_split_le (F : CNF n) :
    F.split.encLength ≤ F.length + 7 * F.numLits ∧ F.split.encLength ≤ 7 * F.encLength := by
  have h1 := CNF.length_split_le F
  have h2 := CNF.numLits_split_le F
  have h3 := CNF.splitVars_le F
  have h4 : F.encLength = n + F.length + F.numLits := rfl
  have h5 : F.split.encLength = F.splitVars + F.split.length + F.split.numLits := rfl
  omega

end SplitSize

/-! ### The split CNF: semantics -/

section SplitSem

variable {n : ℕ}

@[blueprint "aux:split-chain-sound"
  (statement := /-- \emph{Chains, semantics.} Let $\tau$ be an assignment of the original
    variables and the suffix variables. If every clause of $\mathrm{ch}(p,L)$ is true under
    $\tau$, then $p$ is true under $\tau$ or some literal of $L$ is. (Induction on $L$: if $p$
    and the first literal are false then $y_S$ is true, and the chain for $\neg y_S$ and $S$
    gives a true literal of $S$.) -/)]
theorem Clause.chain_sound (τ : SplitVar n → Bool) (L : Clause n) :
    ∀ prev : SplitVar n × Bool, (∀ C' ∈ Clause.chain prev L, ∃ l ∈ C', τ l.1 = l.2) →
      τ prev.1 = prev.2 ∨ ∃ l ∈ L, τ (Sum.inl l.1) = l.2 := by
  induction L with
  | nil =>
    intro prev h
    obtain ⟨l, hl, hτ⟩ := h [prev] (by simp)
    rw [List.mem_singleton] at hl
    exact Or.inl (hl ▸ hτ)
  | cons a rest ih =>
    intro prev h
    by_cases h2 : 2 ≤ rest.length
    · rw [Clause.chain_cons_of_two_le prev a h2] at h
      obtain ⟨l, hl, hτ⟩ := h _ List.mem_cons_self
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl hτ
      · exact Or.inr ⟨a, List.mem_cons_self, hτ⟩
      · rcases ih (Sum.inr rest, false) fun C' hC' => h C' (List.mem_cons_of_mem _ hC') with
          h1 | ⟨l, hl, h1⟩
        · have h3 : τ (Sum.inr rest) = true := hτ
          have h4 : τ (Sum.inr rest) = false := h1
          rw [h3] at h4
          exact absurd h4 (by simp)
        · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, h1⟩
    · rw [Clause.chain_cons_of_lt_two prev a (by omega)] at h
      obtain ⟨l, hl, hτ⟩ := h _ (List.mem_singleton.2 rfl)
      rcases List.mem_cons.1 hl with rfl | hl
      · exact Or.inl hτ
      · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
        exact Or.inr ⟨l₀, hl₀, hτ⟩

@[blueprint "lem:clausesplit-sat"
  (statement := /-- \emph{Clause splitting, semantics.} If the split CNF $F^{\mathrm{sp}}$ is
    satisfiable, then $F$ is satisfiable: a satisfying assignment of $F^{\mathrm{sp}}$,
    restricted to the original variables, satisfies $F$. (This is the direction that the
    refutation transfer needs; the converse is the next but one statement.) -/)]
theorem CNF.satisfiable_of_split {F : CNF n} (h : F.split.Satisfiable) : F.Satisfiable := by
  obtain ⟨τ, hτ⟩ := exists_assignment_of_compress_satisfiable (R := F.splitG) h
  refine (CNF.satisfiable_iff F).2 ⟨fun i => τ (Sum.inl i), fun C hC => ?_⟩
  have hsub : ∀ C' ∈ Clause.splitG C, ∃ l ∈ C', τ l.1 = l.2 := fun C' hC' =>
    hτ C' (List.mem_flatMap.2 ⟨C, hC, hC'⟩)
  cases C with
  | nil =>
    obtain ⟨l, hl, -⟩ := hsub [] (by simp [Clause.splitG])
    simp at hl
  | cons l rest =>
    rcases Clause.chain_sound τ rest (Lit.toSplit l) hsub with h1 | ⟨l', hl', h2⟩
    · exact ⟨l, List.mem_cons_self, h1⟩
    · exact ⟨l', List.mem_cons_of_mem _ hl', h2⟩

@[blueprint "aux:split-chain-complete"
  (statement := /-- \emph{Chains, semantics (converse).} Let $\sigma$ be an assignment of the
    original variables and $\tau$ its extension by $\tau(y_S):=1$ iff some literal of $S$ is
    true under $\sigma$. If $p$ is true under $\tau$ or some literal of $L$ is true under
    $\sigma$, then every clause of $\mathrm{ch}(p,L)$ is true under $\tau$. -/)]
theorem Clause.chain_complete (σ : Fin n → Bool) (L : Clause n) :
    ∀ prev : SplitVar n × Bool,
      (Sum.elim σ (Clause.eval σ) prev.1 = prev.2 ∨ ∃ l ∈ L, σ l.1 = l.2) →
      ∀ C' ∈ Clause.chain prev L, ∃ l ∈ C', Sum.elim σ (Clause.eval σ) l.1 = l.2 := by
  induction L with
  | nil =>
    intro prev h C' hC'
    rw [Clause.chain_nil, List.mem_singleton] at hC'
    subst hC'
    rcases h with h | ⟨l, hl, -⟩
    · exact ⟨prev, List.mem_singleton.2 rfl, h⟩
    · simp at hl
  | cons a rest ih =>
    intro prev h C' hC'
    by_cases h2 : 2 ≤ rest.length
    · rw [Clause.chain_cons_of_two_le prev a h2] at hC'
      rcases List.mem_cons.1 hC' with rfl | hC'
      · rcases h with h | ⟨l, hl, hσ⟩
        · exact ⟨prev, by simp, h⟩
        · rcases List.mem_cons.1 hl with rfl | hl
          · exact ⟨Lit.toSplit l, by simp, hσ⟩
          · exact ⟨(Sum.inr rest, true), by simp,
              (Clause.eval_eq_true_iff σ rest).2 ⟨l, hl, hσ⟩⟩
      · refine ih (Sum.inr rest, false) ?_ C' hC'
        cases hr : Clause.eval σ rest
        · exact Or.inl hr
        · exact Or.inr ((Clause.eval_eq_true_iff σ rest).1 hr)
    · rw [Clause.chain_cons_of_lt_two prev a (by omega), List.mem_singleton] at hC'
      subst hC'
      rcases h with h | ⟨l, hl, hσ⟩
      · exact ⟨prev, List.mem_cons_self, h⟩
      · exact ⟨Lit.toSplit l, List.mem_cons_of_mem _ (List.mem_map_of_mem hl), hσ⟩

@[blueprint "lem:clausesplit-sat-iff"
  (statement := /-- \emph{Clause splitting, equisatisfiability.} The split CNF
    $F^{\mathrm{sp}}$ is satisfiable if and only if $F$ is: a satisfying assignment of $F$
    extends by $y_S:=\bigvee S$, and a satisfying assignment of $F^{\mathrm{sp}}$ restricts to
    one of $F$. -/)]
theorem CNF.split_satisfiable_iff (F : CNF n) : F.split.Satisfiable ↔ F.Satisfiable := by
  refine ⟨CNF.satisfiable_of_split, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := (CNF.satisfiable_iff F).1 h
  refine compress_satisfiable_of_assignment (R := F.splitG) (Sum.elim σ (Clause.eval σ))
    fun C' hC' => ?_
  obtain ⟨C, hC, hC'⟩ := List.mem_flatMap.1 hC'
  obtain ⟨l, hl, hlσ⟩ := hσ C hC
  cases C with
  | nil => simp at hl
  | cons l₀ rest =>
    refine Clause.chain_complete σ rest (Lit.toSplit l₀) ?_ C' hC'
    rcases List.mem_cons.1 hl with rfl | hl
    · exact Or.inl hlσ
    · exact Or.inr ⟨l, hl, hlσ⟩

end SplitSem

/-! ### The split CNF: the substituted clauses are derivable -/

section SplitDerives

variable {n : ℕ}

@[blueprint "aux:split-subst-lit"
  (statement := /-- The substitution $\theta_W$ maps the formula of an original literal to
    itself. -/)]
theorem subst_ofLit_toSplit (W : ℕ) (a : Lit n) :
    (ofLit (Lit.toSplit a)).subst (splitSubst W) = ofLit a := by
  obtain ⟨i, _ | _⟩ := a <;> simp [Lit.toSplit, ofLit, splitSubst]

@[blueprint "aux:split-subst-clause"
  (statement := /-- The substitution $\theta_W$ maps the literal formulas of a list of original
    literals to themselves. -/)]
theorem map_subst_ofClause_toSplit (W : ℕ) (L : Clause n) :
    (ofClause (L.map Lit.toSplit)).map (Formula.subst (splitSubst W)) = ofClause L := by
  simp [ofClause, List.map_map, Function.comp_def, subst_ofLit_toSplit]

@[blueprint "aux:split-subst-bounds"
  (statement := /-- Every formula $\theta_W(v)$ has size at most $2W+1$ and depth at most
    $2$. -/)]
theorem splitSubst_bounds (W : ℕ) (v : SplitVar n) :
    (splitSubst W v).size ≤ 2 * W + 1 ∧ (splitSubst W v).depth ≤ 2 := by
  cases v with
  | inl i => simp [splitSubst]
  | inr S =>
    have h1 := size_clause_le (S.take W)
    have h2 := depth_clause_le (S.take W)
    have h3 : (S.take W).length ≤ W := List.length_take_le _ _
    exact ⟨by simp only [splitSubst]; omega, h2⟩

@[blueprint "aux:split-orelim-size"
  (statement := /-- For natural numbers with $q\le2r$ and $r+1\le W$:
    $r(4q+2)+(2q+2)+(2q+3)\le10(W+1)^2$. -/)]
lemma split_orElim_size_le {r q W : ℕ} (hq : q ≤ 2 * r) (hr : r + 1 ≤ W) :
    r * (4 * q + 2) + (2 * q + 2) + (2 * q + 3) ≤ 10 * (W + 1) ^ 2 := by
  have h1 : r * (4 * q + 2) ≤ r * (8 * r + 2) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, W = r + 1 + e := ⟨W - (r + 1), by omega⟩
  nlinarith [Nat.zero_le (r * e), Nat.zero_le (e * e), Nat.zero_le (r * r)]

@[blueprint "aux:split-chain-derives"
  (statement := /-- \emph{Chains, derivations.} Let $W\ge0$, let $L$ be a list of at most $W$
    original literals and $p$ a literal over the variables of clause splitting such that
    $P:=p\,\theta_W$ has depth at most $3$ and size at most $2W+2$. If
    $\mathsf{PTK}[3,t]\vdash_{\mathcal H}\ \Rightarrow P,L$, then for every clause $C'$ of the
    chain $\mathrm{ch}(p,L)$:
    $\mathsf{PTK}[3,\ \max(t,10(W+1)^2)+12(W+2)]\vdash_{\mathcal H}\ \Rightarrow C'\theta_W$.
    (For $L=(a,S)$ with at least three literals: the first clause becomes
    $\Rightarrow P,a,\bigvee S$, which follows by disjunction right; the chain for $\neg y_S$
    and $S$ starts from the tautology $\Rightarrow\neg\bigvee S,S$.) -/)]
theorem Clause.chain_derives {H : Set (Sequent (Fin n))} (W : ℕ) (L : Clause n) :
    ∀ (prev : SplitVar n × Bool) (t : ℕ), L.length ≤ W →
      ((ofLit prev).subst (splitSubst W)).depth ≤ 3 →
      ((ofLit prev).subst (splitSubst W)).size ≤ 2 * W + 2 →
      PTK.Derives H 3 t ([] ⟹ (ofLit prev).subst (splitSubst W) :: ofClause L) →
      ∀ C' ∈ Clause.chain prev L,
        PTK.Derives H 3 (max t (10 * (W + 1) ^ 2) + 12 * (W + 2))
          ([] ⟹ (ofClause C').map (Formula.subst (splitSubst W))) := by
  induction L with
  | nil =>
    intro prev t _ _ _ h C' hC'
    rw [Clause.chain_nil, List.mem_singleton] at hC'
    subst hC'
    exact h.mono_bounds le_rfl (by omega)
  | cons a rest ih =>
    intro prev t hW hPd hPs h C' hC'
    have hr : rest.length + 1 ≤ W := hW
    have hA := ofLit_bounds a
    have hRs := sizeList_ofClause_le rest
    have hRd := depthList_ofClause_le rest
    have hRl := length_ofClause rest
    by_cases h2 : 2 ≤ rest.length
    · /-- Step 1 (a list with at least three literals): $\theta_W(y_S)=\bigvee S$, because
      $S$ has at most $W$ literals. -/
      have htake : rest.take W = rest := List.take_of_length_le (by omega)
      have hy : (ofLit ((Sum.inr rest : SplitVar n), true)).subst (splitSubst W) =
          Formula.or (ofClause rest) := by
        simp [ofLit, splitSubst, htake, Formula.clause]
      have hny : (ofLit ((Sum.inr rest : SplitVar n), false)).subst (splitSubst W) =
          neg (Formula.or (ofClause rest)) := by
        simp [ofLit, splitSubst, htake, Formula.clause]
      rw [Clause.chain_cons_of_two_le prev a h2] at hC'
      rcases List.mem_cons.1 hC' with rfl | hC'
      · /-- Step 2 (the first clause): from $\Rightarrow P,a,S$ by the structural rule,
        disjunction right and the structural rule: $\Rightarrow P,a,\bigvee S$. -/
        have e : (ofClause [prev, Lit.toSplit a, (Sum.inr rest, true)]).map
            (Formula.subst (splitSubst W)) =
            [(ofLit prev).subst (splitSubst W), ofLit a, Formula.or (ofClause rest)] := by
          simp only [ofClause, List.map_cons, List.map_nil, hy, subst_ofLit_toSplit]
        rw [e]
        have h' : PTK.Derives H 3 t
            ([] ⟹ (ofLit prev).subst (splitSubst W) :: ofLit a :: ofClause rest) := h
        generalize (ofLit prev).subst (splitSubst W) = P at hPd hPs h' ⊢
        generalize ofLit a = A at hA h' ⊢
        generalize ofClause rest = Rs at hRs hRd hRl h' ⊢
        have e1 := h'.weaken_le (Γ' := []) (Δ' := Rs ++ [P, A]) (L := 4 * W + 4)
          (List.Subset.refl _) (by intro x hx; simp at hx ⊢; tauto) (by seq_arith)
          (by seq_arith)
        have e2 : PTK.Derives H 3 (t + (4 * W + 4) + (4 * W + 4))
            ([] ⟹ Formula.or Rs :: [P, A]) :=
          PTK.Derives.rule₁_le (.orR Rs [] [P, A]) rfl rfl e1 (by seq_arith) (by seq_arith)
        have e3 := e2.weaken_le (Γ' := []) (Δ' := [P, A, Formula.or Rs]) (L := 4 * W + 4)
          (List.Subset.refl _) (by intro x hx; simp at hx ⊢; tauto) (by seq_arith)
          (by seq_arith)
        exact e3.mono_bounds le_rfl (by omega)
      · /-- Step 3 (the other clauses): $\Rightarrow\neg\bigvee S,S$ by disjunction
        elimination and negation right, of size at most $10(W+1)^2$; then the induction
        hypothesis for $\neg y_S$ and $S$. -/
        have o1 := PTK.Derives.or_elim (hyps := H) (ofClause rest)
        have o2 := o1.negR
        have o3 : PTK.Derives H 3 (10 * (W + 1) ^ 2)
            ([] ⟹ neg (Formula.or (ofClause rest)) :: ofClause rest) := by
          refine o2.mono_bounds ?_ ?_
          · seq_arith
          · have hsz := split_orElim_size_le (r := rest.length) (q := sizeList (ofClause rest))
              (W := W) hRs hr
            rw [hRl]
            seq_arith
        rw [← hny] at o3
        refine (ih (Sum.inr rest, false) _ (by omega) ?_ ?_ o3 C' hC').mono_bounds le_rfl ?_
        · rw [hny]
          seq_arith
        · rw [hny]
          seq_arith
        · exact Nat.add_le_add_right (max_le (le_max_right _ _) (le_max_right _ _)) _
    · /-- Step 4 (a list with at most two literals): the chain is the single clause
      $(p\vee L)$, and its sequent is the given one. -/
      rw [Clause.chain_cons_of_lt_two prev a (by omega), List.mem_singleton] at hC'
      subst hC'
      have e : (ofClause (prev :: (a :: rest).map Lit.toSplit)).map
          (Formula.subst (splitSubst W)) =
          (ofLit prev).subst (splitSubst W) :: ofClause (a :: rest) := by
        have h3 := map_subst_ofClause_toSplit W (a :: rest)
        simp only [ofClause, List.map_cons] at h3 ⊢
        rw [h3]
      rw [e]
      exact h.mono_bounds le_rfl (by omega)

@[blueprint "aux:split-clause-derives"
  (statement := /-- \emph{The substituted split clauses are derivable.} Let $F$ be a CNF of
    width $W$ and $C'$ a clause of the split of a clause $C$ of $F$. Then
    $\mathsf{PTK}[3,\ 10(W+1)^2+12(W+2)]\vdash_{\mathcal H_F}\ \Rightarrow C'\theta_W$: the
    sequent of $C'$ with the disjunction $\bigvee S$ substituted for every suffix variable
    $y_S$ is derivable from the clause sequent of $C$. -/)]
theorem Clause.splitG_derives {F : CNF n} {C : Clause n} (hC : C ∈ F)
    {C' : List (SplitVar n × Bool)} (hC' : C' ∈ Clause.splitG C) :
    PTK.Derives F.hyps 3 (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2))
      ([] ⟹ (ofClause C').map (Formula.subst (splitSubst F.width))) := by
  have hlen : C.length ≤ F.width := (CNF.width_le_iff F F.width).1 le_rfl C hC
  have hmem : C.toSequent ∈ F.hyps := CNF.mem_hyps_iff.2 ⟨C, hC, rfl⟩
  cases C with
  | nil =>
    /-- Step 1: the empty clause is not changed, and its sequent is a hypothesis. -/
    rw [Clause.splitG, List.mem_singleton] at hC'
    subst hC'
    refine PTK.Derives.hyp_le hmem (by simp [ofClause, Sequent.depth]) ?_
    simp only [ofClause, Sequent.size, List.map_nil, sizeList_nil]
    omega
  | cons l rest =>
    /-- Step 2: a clause $(\ell,L)$: the chain lemma for $p=\ell$, starting from the clause
    sequent $\Rightarrow\ell,L$ (a hypothesis of size at most $2W+1$). -/
    have hl := ofLit_bounds l
    have hs := sizeList_ofClause_le (l :: rest)
    have hd := depthList_ofClause_le (l :: rest)
    have h0 : PTK.Derives F.hyps 3 (2 * F.width + 1)
        ([] ⟹ (ofLit (Lit.toSplit l)).subst (splitSubst F.width) :: ofClause rest) := by
      rw [subst_ofLit_toSplit]
      refine PTK.Derives.hyp_le hmem ?_ ?_
      · change Sequent.depth ([] ⟹ ofClause (l :: rest)) ≤ 3
        seq_arith
      · change Sequent.size ([] ⟹ ofClause (l :: rest)) ≤ 2 * F.width + 1
        simp only [List.length_cons] at hlen hs
        seq_arith
    have hlen' : rest.length ≤ F.width := by
      simp only [List.length_cons] at hlen
      omega
    refine (Clause.chain_derives F.width rest (Lit.toSplit l) _ hlen' ?_ ?_ h0 C'
      hC').mono_bounds le_rfl ?_
    · rw [subst_ofLit_toSplit]
      omega
    · rw [subst_ofLit_toSplit]
      omega
    · have h1 : 2 * F.width + 1 ≤ 10 * (F.width + 1) ^ 2 := by nlinarith
      rw [max_eq_right h1]

end SplitDerives

/-! ### The refutation transfer -/

section SplitTransfer

variable {n : ℕ}

@[blueprint "aux:split-derives"
  (statement := /-- \emph{Clause splitting, derivations.} Let $F$ be a CNF of width $W$. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_{F^{\mathrm{sp}}}}\ \Rightarrow$, then
    \[ \mathsf{PTK}\bigl[\max(d+2,3),\ |F^{\mathrm{sp}}|_{\rm cl}\,(10(W+1)^2+12(W+2))
      +s\,(2W+1)\bigr]\vdash_{\mathcal H_F}\ \Rightarrow . \] -/)]
theorem PTK.Derives.of_split {F : CNF n} {d s : ℕ}
    (h : PTK.Derives F.split.hyps d s Sequent.empty) :
    PTK.Derives F.hyps (max (d + 2) 3)
      (F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) +
        s * (2 * F.width + 1)) Sequent.empty := by
  let Ps : List (Sequent (Fin n)) :=
    F.splitG.map fun C' => [] ⟹ (ofClause C').map (Formula.subst (splitSubst F.width))
  /-- Step 1: substitute in every line the formula $\theta_W(v)$ for the variable of
  $F^{\mathrm{sp}}$ that stands for $v$ (an original variable or a suffix variable). The depth
  grows by at most $2$ and the size by the factor $2W+1$; the clause sequents of
  $F^{\mathrm{sp}}$ become the sequents $\Rightarrow C'\theta_W$ of the split clauses. -/
  have h1 : PTK.Derives (F.hyps ∪ {P | P ∈ Ps}) (d + 2) (s * (2 * F.width + 1))
      Sequent.empty := by
    have h0 := PTK.Derives.subst_of_forall_mem (hyps' := F.hyps ∪ {P | P ∈ Ps})
      (θ := fun i => splitSubst F.width ((occVars F.splitG).get i)) (M := 2 * F.width + 1)
      (e := 2) (fun i => (splitSubst_bounds F.width _).1) (by omega)
      (fun i => (splitSubst_bounds F.width _).2) ?_ h
    · exact h0
    · intro T hT
      obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hT
      refine Or.inr (List.mem_map.2
        ⟨C.map fun l => ((occVars F.splitG).get l.1, l.2), ?_, ?_⟩)
      · have hmem := List.mem_map_of_mem
          (f := fun C : Clause (occVars F.splitG).length =>
            C.map fun l => ((occVars F.splitG).get l.1, l.2)) hC
        rwa [CNF.split, map_get_compress] at hmem
      · rw [ofClause_map_subst_comp]
        rfl
  /-- Step 2: each of these sequents is derivable from the clause sequents of $F$, with depth
  $3$ and size at most $10(W+1)^2+12(W+2)$. -/
  have h2 : ∀ P ∈ Ps, PTK.Derives F.hyps (max (d + 2) 3)
      (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) P := by
    intro P hP
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hP
    obtain ⟨C, hC, hC'⟩ := List.mem_flatMap.1 hC'
    exact (Clause.splitG_derives hC hC').mono_bounds (le_max_right _ _) le_rfl
  /-- Step 3: discharge them (one for each clause of $F^{\mathrm{sp}}$). -/
  have h3 := PTK.Derives.chain_list Ps
    (t := fun _ => 10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) h2
    (h1.mono_bounds (le_max_left _ _) le_rfl)
  have hsum : (Ps.map fun _ => 10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)).sum =
      F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, CNF.split, length_compress]
    simp [Ps]
  rwa [hsum] at h3

@[blueprint "lem:clausesplit-refutation"
  (statement := /-- \emph{Clause splitting, refutations.} Let $F$ be a CNF of width $W$. Every
    PTK refutation $\pi$ of the split CNF $F^{\mathrm{sp}}$ gives a PTK refutation $\pi'$ of
    $F$ with
    \[ \mathrm{dp}(\pi')\le\max(\mathrm{dp}(\pi)+2,\ 3),\qquad
       |\pi'|\le|\pi|\,(2W+1)+|F^{\mathrm{sp}}|_{\rm cl}\,\bigl(10(W+1)^2+12(W+2)\bigr): \]
    substitute for every suffix variable $y_S$ the disjunction $\bigvee S$ of its suffix; a
    clause $(\ell_1\vee\ell_2\vee y_2)$ becomes $\ell_1\vee\ell_2\vee\bigvee(\ell_3,\dots)$, which
    follows from the clause of $F$, and a clause $(\neg y_j\vee\ell_{j+1}\vee y_{j+1})$ becomes a
    tautology with a derivation of size $O(W^2)$. -/)]
theorem PTK.Refutation.of_split {F : CNF n} (π : PTK.Refutation F.split) :
    ∃ π' : PTK.Refutation F, π'.depth ≤ max (π.depth + 2) 3 ∧
      π'.size ≤ F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) +
        π.size * (2 * F.width + 1) :=
  PTK.exists_refutation_iff_derives.2
    (PTK.Derives.of_split (PTK.exists_refutation_iff_derives.1 ⟨π, le_rfl, le_rfl⟩))

@[blueprint "aux:split-width-le-numlits"
  (statement := /-- The width of a CNF is at most its number of literal occurrences. -/)]
theorem CNF.width_le_numLits (F : CNF n) : F.width ≤ F.numLits := by
  rw [CNF.width_le_iff]
  intro C hC
  exact List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Clause.width) hC)

@[blueprint "aux:split-arith"
  (statement := /-- Let $x\ge2$, $A\ge1$, $0\le y\le7x$, $0\le M\le2x$, $T\le16x^3$ and
    $s\le A\,y^{4c+4}$. Then $T+sM\le A\,x^{16c+19}$. -/)]
lemma split_arith {A s y x T M : ℝ} {c : ℕ} (hx : 2 ≤ x) (hA : 1 ≤ A)
    (hs : s ≤ A * y ^ (4 * c + 4)) (hy0 : 0 ≤ y) (hy : y ≤ 7 * x) (hM0 : 0 ≤ M)
    (hM : M ≤ 2 * x) (hT : T ≤ x * (16 * x ^ 2)) : T + s * M ≤ A * x ^ (16 * c + 19) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have h3 : (8 : ℝ) ≤ x ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 3
    norm_num at h
    exact h
  have h4 : 7 * x ≤ x ^ 4 := by
    have h : x ^ 4 = x * x ^ 3 := by ring
    rw [h]
    nlinarith
  have hpow : y ^ (4 * c + 4) ≤ x ^ (16 * c + 16) := by
    have h : x ^ (16 * c + 16) = (x ^ 4) ^ (4 * c + 4) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [h]
    exact pow_le_pow_left₀ hy0 (hy.trans h4) _
  have hP0 : (0 : ℝ) ≤ x ^ (16 * c + 16) := by positivity
  have hs' : s * M ≤ A * x ^ (16 * c + 16) * x ^ 2 := by
    have h1 : s ≤ A * x ^ (16 * c + 16) :=
      hs.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
    have h2 : M ≤ x ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 hM0 (by positivity)
  have hT' : T ≤ A * x ^ (16 * c + 16) * x ^ 2 := by
    have h1 : x * (16 * x ^ 2) ≤ x ^ 7 := by
      have h : x ^ 7 = x * x ^ 2 * (x ^ 3 * x) := by ring
      rw [h]
      nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0]
    have h2 : x ^ 7 ≤ x ^ (16 * c + 18) := pow_le_pow_right₀ hx1 (by omega)
    have h3 : x ^ (16 * c + 18) ≤ A * x ^ (16 * c + 18) :=
      le_mul_of_one_le_left (by positivity) hA
    have h4 : A * x ^ (16 * c + 16) * x ^ 2 = A * x ^ (16 * c + 18) := by ring
    linarith
  have hQ0 : (0 : ℝ) ≤ A * x ^ (16 * c + 16) * x ^ 2 := by positivity
  calc T + s * M ≤ 2 * (A * x ^ (16 * c + 16) * x ^ 2) := by linarith
    _ ≤ x * (A * x ^ (16 * c + 16) * x ^ 2) := mul_le_mul_of_nonneg_right hx hQ0
    _ = A * x ^ (16 * c + 19) := by ring

@[blueprint "lem:clausesplit-sparse"
  (statement := /-- \emph{Clause splitting and the occurrence reduction: every width.} Let
    $w\ge3$, $\Delta\ge5$ and $c,D\in\mathbb N$, and assume that every unsatisfiable CNF $H$ of
    width at most $w$ and occurrence number at most $\Delta$ on $m$ declared variables has a
    PTK refutation of depth at most $D$ and size at most $2^{c\,m/\log_2\log_2(m+4)}(|H|+2)^{c}$.
    Then every unsatisfiable CNF $F$, of any width, with $m$ literal occurrences has a PTK
    refutation of depth at most $\max(D+2,3)$ and size at most
    \[ 2^{3c\,m/\log_2\log_2(m+4)}\,(|F|+2)^{16c+19}. \]
    (Split the clauses, apply the occurrence reduction to $F^{\mathrm{sp}}$, which has width at
    most $3$ and at most $3m$ literal occurrences, and transfer the refutation.) -/)]
theorem exists_refutation_of_sparse_split {w Δ D c : ℕ}
    (hS : BoundedOccRefutable w Δ D
      fun m L => (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((L : ℝ) + 2) ^ c)
    (hw : 3 ≤ w) (hΔ : 5 ≤ Δ) (F : CNF n) (hF : ¬ F.Satisfiable) :
    ∃ π : PTK.Refutation F, π.depth ≤ max (D + 2) 3 ∧
      (π.size : ℝ) ≤ (2 : ℝ) ^ (((3 * c : ℕ) : ℝ) * sparseExponent F.numLits) *
        ((F.encLength : ℝ) + 2) ^ (16 * c + 19) := by
  /-- Step 1: the split CNF is unsatisfiable and has width at most $3$; the occurrence
  reduction gives a refutation $\pi_0$ of it, of depth at most $D$ and size at most
  $2^{c\,m'/\log_2\log_2(m'+4)}(|F^{\mathrm{sp}}|+2)^{4c+4}$, $m'\le3m$. -/
  obtain ⟨π₀, hd₀, hs₀⟩ := exists_refutation_of_sparse hS (k := 3) (max_le hw (by omega)) hΔ
    F.split (CNF.width_split_le F) fun h => hF (CNF.satisfiable_of_split h)
  /-- Step 2: transfer it to a refutation of $F$. -/
  obtain ⟨π, hd, hs⟩ := PTK.Refutation.of_split π₀
  refine ⟨π, hd.trans (max_le_max (Nat.add_le_add_right hd₀ 2) le_rfl), ?_⟩
  /-- Step 3: the size. With $x=|F|+2$: $|F^{\mathrm{sp}}|+2\le7x$, $2W+1\le2x$, and the
  overhead is at most $16x^3$. -/
  have he : sparseExponent F.split.numLits ≤ ((3 : ℕ) : ℝ) * sparseExponent F.numLits :=
    sparseExponent_le_mul (CNF.numLits_split_le F)
  have hA : (2 : ℝ) ^ ((c : ℝ) * sparseExponent F.split.numLits) ≤
      (2 : ℝ) ^ (((3 * c : ℕ) : ℝ) * sparseExponent F.numLits) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    calc (c : ℝ) * sparseExponent F.split.numLits
        ≤ (c : ℝ) * (((3 : ℕ) : ℝ) * sparseExponent F.numLits) :=
          mul_le_mul_of_nonneg_left he (Nat.cast_nonneg c)
      _ = ((3 * c : ℕ) : ℝ) * sparseExponent F.numLits := by
          push_cast
          ring
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((3 * c : ℕ) : ℝ) * sparseExponent F.numLits) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (sparseExponent_nonneg _))
  have hL : F.encLength = n + F.length + F.numLits := rfl
  have hW := CNF.width_le_numLits F
  have hlen := CNF.length_split_le F
  have henc := (CNF.encLength_split_le F).2
  have hL0 : (0 : ℝ) ≤ (F.encLength : ℝ) := Nat.cast_nonneg _
  have hy : ((F.split.encLength : ℝ) + 2) ≤ 7 * ((F.encLength : ℝ) + 2) := by
    have h : (F.split.encLength : ℝ) ≤ 7 * (F.encLength : ℝ) := by exact_mod_cast henc
    linarith
  have hWL : (F.width : ℝ) ≤ (F.encLength : ℝ) := by
    exact_mod_cast hW.trans (by omega)
  have hlenL : (F.split.length : ℝ) ≤ (F.encLength : ℝ) := by
    exact_mod_cast hlen.trans (by omega)
  have hW0 : (0 : ℝ) ≤ (F.width : ℝ) := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ (F.split.length : ℝ) := Nat.cast_nonneg _
  have hT : (F.split.length : ℝ) * (10 * ((F.width : ℝ) + 1) ^ 2 + 12 * ((F.width : ℝ) + 2)) ≤
      ((F.encLength : ℝ) + 2) * (16 * ((F.encLength : ℝ) + 2) ^ 2) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    nlinarith
  have hs₀' : (π₀.size : ℝ) ≤ (2 : ℝ) ^ (((3 * c : ℕ) : ℝ) * sparseExponent F.numLits) *
      ((F.split.encLength : ℝ) + 2) ^ (4 * c + 4) :=
    hs₀.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  have key := split_arith (c := c) (M := 2 * (F.width : ℝ) + 1)
    (by linarith : (2 : ℝ) ≤ (F.encLength : ℝ) + 2) hA1 hs₀' (by positivity) hy
    (by positivity) (by linarith) hT
  refine le_trans ?_ key
  have hs' : (π.size : ℝ) ≤ ((F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) +
      π₀.size * (2 * F.width + 1) : ℕ) : ℝ) := Nat.cast_le.2 hs
  push_cast at hs'
  exact hs'

end SplitTransfer

end TC0SubExp
