import TC0SubExp.Main.Split
import TC0SubExp.Uniform.Pilot.CopyUniform
import TC0SubExp.Uniform.Pilot.ProofRest
import TC0SubExp.Uniform.Pilot.Threshold
import TC0SubExp.Uniform.Pilot.LawStep

/-!
# Clause splitting as one function on erased data (stage P2, part RS)

The refutation transfer of clause splitting, `PTK.Refutation.of_split` (`Main/Split.lean`), goes
through the variable type `SplitVar n = Fin n ⊕ Clause n` of the split CNF before compression.
By design, this type is never
encoded: a split variable is represented directly by the formula that the substitution of clause
splitting puts in its place (`x_i` for an original variable, `⋁S` for the suffix variable of
`S`), so the two substitutions of the library proof (decompression, then `splitSubst`) are one
pass `ℕ → Formula ℕ`.

## The erased data (over any type of variables `V`, used at `V = ℕ`)

* `SplitN.litV`, `SplitN.litF`: a literal whose variable is a formula, and its formula;
* `SplitN.chainV p L`: the chain of a clause over formula-variables, written in closed form (the
  first level, then one level for every proper suffix of `L` with at least two literals);
  `SplitN.splitGV C`: the split of one clause;
* `SplitN.chainJobs p σ L`, `SplitN.splitJobs C`: the same lists, with each split clause paired
  with its derivation (the generator of `Clause.chain_derives`, `Clause.splitG_derives`);
* on raw CNFs: `SplitN.splitGN`, `SplitN.jobsN`, `SplitN.occVarsN` (the occurring
  formula-variables), `SplitN.splitSubstN` (the composed substitution), `RawCNF.splitN` (the
  split CNF, compressed), `RawCNF.splitVarsN` (its number of variables).

Twin lemmas: `SplitN.splitGN_erase`, `SplitN.occVarsN_erase`, `RawCNF.splitN_erase` (the
erasure of `F.split` is `splitN` of the erasure of `F`), `RawCNF.splitVarsN_erase`.

## The generator and its specification (design B)

* `PTK.ofSplitN G ρ`: the derivations of all split clauses, then the lines of `ρ` with the
  composed substitution applied.
* `PTK.Realizes.of_splitN`: the untyped specification, proved over the variables `ℕ` by the
  library proof (Steps 1 to 3 of `PTK.Derives.of_split`, the chain induction of
  `Clause.chain_derives`), with the bounds of the library.
* `PTK.ofSplitN_clamp_spec`, `PTK.ofSplitN_spec`: for `0 < n`, the clamped value is the erasure
  of a refutation of `F`; `PTK.Refutation.of_split` is recovered for `0 < n`.

The certificate is in `SplitCert.lean`.
-/

namespace TC0SubExp

universe u

open Formula

namespace SplitN

/-! ### Literals whose variables are formulas -/

section Lits

variable {V : Type u}

/-- An original literal as a literal whose variable is a formula. -/
@[blueprint "uni:split-n-litv"
  (statement := /-- The literal $(v,b)$ as a literal $(x_v,b)$ whose variable is the formula
    $x_v$. -/)]
def litV (a : V × Bool) : Formula V × Bool := (var a.1, a.2)

/-- The formula of a literal whose variable is a formula: `A` or `¬A`. -/
@[blueprint "uni:split-n-litf"
  (statement := /-- For a formula $A$ and a sign $b$: the formula $A$ if $b=1$ and $\neg A$ if
    $b=0$. -/)]
def litF (p : Formula V × Bool) : Formula V := bif p.2 then p.1 else neg p.1

@[simp, blueprint "uni:split-n-litf-litv"
  (statement := /-- The formula of $(x_v,b)$ is the formula of the literal $(v,b)$. -/)]
theorem litF_litV (a : V × Bool) : litF (litV a) = ofLit a := by
  obtain ⟨v, _ | _⟩ := a <;> rfl

@[simp, blueprint "uni:split-n-litf-true"
  (statement := /-- The formula of $(A,1)$ is $A$. -/)]
theorem litF_true (A : Formula V) : litF (A, true) = A := rfl

@[simp, blueprint "uni:split-n-litf-false"
  (statement := /-- The formula of $(A,0)$ is $\neg A$. -/)]
theorem litF_false (A : Formula V) : litF (A, false) = neg A := rfl

@[blueprint "uni:split-n-subst-oflit"
  (statement := /-- A substitution $\theta$ maps the formula of a literal $(v,b)$ to the formula of
    $(\theta(v),b)$. -/)]
theorem subst_ofLit {W : Type*} (θ : V → Formula W) (l : V × Bool) :
    (ofLit l).subst θ = litF (θ l.1, l.2) := by
  obtain ⟨v, _ | _⟩ := l <;> simp [ofLit, litF]

@[blueprint "uni:split-n-map-litf-litv"
  (statement := /-- The formulas of the literals $(x_v,b)$ of a clause are the literal formulas of
    the clause. -/)]
theorem map_litF_litV (L : List (V × Bool)) : (L.map litV).map litF = ofClause L := by
  simp [ofClause, List.map_map, Function.comp_def]

/-- The sequent of a clause whose variables are formulas. -/
@[blueprint "uni:split-n-seqv"
  (statement := /-- For a list $C$ of literals whose variables are formulas, the sequent
    $\Rightarrow$ (the formulas of the literals of $C$). -/)]
def seqV (C : List (Formula V × Bool)) : Sequent V := [] ⟹ C.map litF

end Lits

/-! ### Proper suffixes with at least two elements -/

@[blueprint "uni:split-n-filter-tails"
  (statement := /-- The proper suffixes with at least two elements of $(a,S)$ are $S$ followed
    by those of $S$ if $S$ has at least two elements, and none otherwise. -/)]
theorem filter_tails_tail_cons {β : Type*} (a : β) (rest : List β) :
    ((a :: rest).tails.tail.filter fun S => decide (2 ≤ S.length)) =
      if 2 ≤ rest.length then rest :: (rest.tails.tail.filter fun S => decide (2 ≤ S.length))
      else [] := by
  rw [List.tails_cons, List.tail_cons]
  split_ifs with h
  · cases rest with
    | nil => simp at h
    | cons b r =>
      rw [List.tails_cons, List.tail_cons, List.filter_cons_of_pos (by simpa using h)]
  · rw [List.filter_eq_nil_iff]
    intro S hS
    have := ((List.mem_tails S rest).1 hS).length_le
    simp only [decide_eq_true_eq]
    omega

/-! ### The chains of a clause over formula-variables -/

section Chains

variable {V : Type u}

/-- One level of a chain: for `L = (a, S)` with at least three literals the clause
`(p ∨ a ∨ ⋁S)`, otherwise the clause `(p ∨ L)`. -/
@[blueprint "uni:split-n-level-clause"
  (statement := /-- One level of the chain of a literal $p$ (whose variable is a formula) and a
    list $L$ of literals: for $L=(a,S)$ with $|S|\ge2$ the clause $(p,(x_a),(\bigvee S,1))$,
    otherwise the clause $(p,L)$. -/)]
def levelClause (p : Formula V × Bool) : List (V × Bool) → List (Formula V × Bool)
  | [] => [p]
  | a :: rest => if 2 ≤ rest.length then [p, litV a, (Formula.clause rest, true)]
      else p :: (a :: rest).map litV

/-- The chain of a clause, in closed form: the first level, then for every proper suffix `S` of
`L` with at least two literals the level of `(¬⋁S, S)`. -/
@[blueprint "uni:split-n-chain"
  (statement := /-- The chain of $p$ and $L$ over formula-variables: the level of $(p,L)$, then
    for every proper suffix $S$ of $L$ with $|S|\ge2$ (longest first) the level of
    $((\bigvee S,0),S)$. It is the chain of clause splitting with every split variable replaced
    by the formula that clause splitting substitutes for it. -/)]
def chainV (p : Formula V × Bool) (L : List (V × Bool)) : List (List (Formula V × Bool)) :=
  levelClause p L ::
    (L.tails.tail.filter fun S => decide (2 ≤ S.length)).map fun S =>
      levelClause (Formula.clause S, false) S

@[simp, blueprint "uni:split-n-chain-nil"
  (statement := /-- The chain of $p$ and the empty list is the unit clause $(p)$. -/)]
theorem chainV_nil (p : Formula V × Bool) : chainV p [] = [[p]] := by
  simp [chainV, levelClause]

@[blueprint "uni:split-n-chain-cons-long"
  (statement := /-- For $L=(a,S)$ with $|S|\ge2$: the chain of $p$ and $L$ is the clause
    $(p,(x_a),(\bigvee S,1))$ followed by the chain of $(\bigvee S,0)$ and $S$. -/)]
theorem chainV_cons_of_two_le (p : Formula V × Bool) (a : V × Bool) {rest : List (V × Bool)}
    (h : 2 ≤ rest.length) :
    chainV p (a :: rest) = [p, litV a, (Formula.clause rest, true)] ::
      chainV (Formula.clause rest, false) rest := by
  rw [chainV, filter_tails_tail_cons, ite_eq_left h, chainV, List.map_cons]
  simp [levelClause, h]

@[blueprint "uni:split-n-chain-cons-short"
  (statement := /-- For $L=(a,S)$ with $|S|\le1$: the chain of $p$ and $L$ is the clause
    $(p,L)$. -/)]
theorem chainV_cons_of_lt_two (p : Formula V × Bool) (a : V × Bool) {rest : List (V × Bool)}
    (h : rest.length < 2) : chainV p (a :: rest) = [p :: (a :: rest).map litV] := by
  rw [chainV, filter_tails_tail_cons, ite_eq_right (by omega)]
  simp [levelClause, show ¬ 2 ≤ rest.length by omega]

/-- The split of one clause over formula-variables. -/
@[blueprint "uni:split-n-split-clause"
  (statement := /-- The split of a clause $(\ell,L)$ over formula-variables is the chain of
    $(x_\ell)$ and $L$; the empty clause stays the empty clause. -/)]
def splitGV : List (V × Bool) → List (List (Formula V × Bool))
  | [] => [[]]
  | l :: rest => chainV (litV l) rest

/-- The variables of the clauses of a chain: the variable of `p`, an original variable of `L`,
or a disjunction `⋁S` of a suffix `S` of `L`. -/
@[blueprint "uni:split-n-chain-vars"
  (statement := /-- Every variable of a clause of the chain of $p$ and $L$ is the variable of
    $p$, a variable $x_a$ of a literal $a$ of $L$, or $\bigvee S$ for a suffix $S$ of $L$. -/)]
theorem mem_chainV_vars (L : List (V × Bool)) :
    ∀ (p : Formula V × Bool) (x : Formula V × Bool), x ∈ (chainV p L).flatten →
      x.1 = p.1 ∨ (∃ a ∈ L, x.1 = var a.1) ∨ ∃ S, S <:+ L ∧ x.1 = Formula.clause S := by
  induction L with
  | nil =>
    intro p x hx
    simp only [chainV_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_singleton] at hx
    exact Or.inl (by rw [hx])
  | cons a rest ih =>
    intro p x hx
    by_cases h2 : 2 ≤ rest.length
    · rw [chainV_cons_of_two_le p a h2, List.flatten_cons] at hx
      rcases List.mem_append.1 hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨a, List.mem_cons_self, rfl⟩)
        · exact Or.inr (Or.inr ⟨rest, List.suffix_cons a rest, rfl⟩)
      · rcases ih _ x hx with h | ⟨b, hb, h⟩ | ⟨S, hS, h⟩
        · exact Or.inr (Or.inr ⟨rest, List.suffix_cons a rest, h⟩)
        · exact Or.inr (Or.inl ⟨b, List.mem_cons_of_mem a hb, h⟩)
        · exact Or.inr (Or.inr ⟨S, hS.trans (List.suffix_cons a rest), h⟩)
    · rw [chainV_cons_of_lt_two p a (by omega)] at hx
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
        List.mem_map] at hx
      rcases hx with rfl | ⟨b, hb, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨b, List.mem_cons.2 hb, rfl⟩)

/-- Size and depth of the variables of a split clause: at most `2 |C| + 1` and `2`. -/
@[blueprint "uni:split-n-split-vars-bounds"
  (statement := /-- Every variable $A$ of a clause of the split of a clause $C$ over
    formula-variables has $|A|\le2|C|+1$ and $\mathrm{dp}(A)\le2$. -/)]
theorem splitGV_vars_bounds (C : List (V × Bool)) (x : Formula V × Bool)
    (hx : x ∈ (splitGV C).flatten) : x.1.size ≤ 2 * C.length + 1 ∧ x.1.depth ≤ 2 := by
  cases C with
  | nil => simp [splitGV] at hx
  | cons l rest =>
    rcases mem_chainV_vars rest _ x hx with h | ⟨_, _, h⟩ | ⟨S, hS, h⟩
    · rw [h]
      simp [litV]
    · rw [h]
      simp
    · rw [h]
      have h1 := size_clause_le S
      have h2 := depth_clause_le S
      have h3 := hS.length_le
      simp only [List.length_cons]
      omega

end Chains

/-! ### The derivations of the chains -/

section Jobs

variable {V : Type u} [DecidableEq V]

/-- The derivation of the first clause of a level, `⟹ P, A, ⋁S`, from a derivation of
`⟹ P, A, S` (weakening, disjunction right, weakening: Step 2 of `Clause.chain_derives`). -/
@[blueprint "uni:split-n-first-gen"
  (statement := /-- The generator of the first clause of a level: from a list of lines $\sigma$
    (a derivation of $\Rightarrow P,A,S$), weakening to $\Rightarrow S,P,A$, disjunction right
    to $\Rightarrow\bigvee S,P,A$, and weakening to $\Rightarrow P,A,\bigvee S$. -/)]
def firstGen (P A : Formula V) (Rs : List (Formula V)) (σ : PTK.Derivation V) :
    PTK.Derivation V :=
  PTK.weakenLe.gen [] [Formula.or Rs, P, A] [] [P, A, Formula.or Rs]
    (PTK.rule₁Le.gen ([] ⟹ [Formula.or Rs, P, A])
      (PTK.weakenLe.gen [] (P :: A :: Rs) [] (Rs ++ [P, A]) σ))

/-- The derivation of `⟹ ¬⋁S, S` (disjunction elimination, negation right: Step 3 of
`Clause.chain_derives`). -/
@[blueprint "uni:split-n-neg-gen"
  (statement := /-- The generator of $\Rightarrow\neg\bigvee S,S$: disjunction elimination
    $\bigvee S\Rightarrow S$, then negation right. -/)]
def negGen (Rs : List (Formula V)) : PTK.Derivation V :=
  PTK.negR.gen (Formula.or Rs) [] Rs (PTK.orElim.gen Rs)

/-- The derivation of one level, from the derivation `σ` of its premise `⟹ p, L`. -/
@[blueprint "uni:split-n-level-gen"
  (statement := /-- The generator of one level of a chain: for $L=(a,S)$ with $|S|\ge2$ the
    generator of the first clause applied to $\sigma$, otherwise $\sigma$ itself. -/)]
def levelGen (p : Formula V × Bool) (σ : PTK.Derivation V) :
    List (V × Bool) → PTK.Derivation V
  | [] => σ
  | a :: rest => if 2 ≤ rest.length then firstGen (litF p) (ofLit a) (ofClause rest) σ else σ

/-- The clauses of a chain, each with its derivation. -/
@[blueprint "uni:split-n-chain-jobs"
  (statement := /-- The clauses of the chain of $p$ and $L$ (as sequents), each paired with its
    derivation: the first level from $\sigma$, the level of every proper suffix $S$ from the
    derivation of $\Rightarrow\neg\bigvee S,S$. -/)]
def chainJobs (p : Formula V × Bool) (σ : PTK.Derivation V) (L : List (V × Bool)) :
    List (Sequent V × PTK.Derivation V) :=
  (seqV (levelClause p L), levelGen p σ L) ::
    (L.tails.tail.filter fun S => decide (2 ≤ S.length)).map fun S =>
      (seqV (levelClause (Formula.clause S, false) S),
        levelGen (Formula.clause S, false) (negGen (ofClause S)) S)

@[blueprint "uni:split-n-chain-jobs-fst"
  (statement := /-- The sequents of the jobs of a chain are the sequents of its clauses. -/)]
theorem map_fst_chainJobs (p : Formula V × Bool) (σ : PTK.Derivation V) (L : List (V × Bool)) :
    (chainJobs p σ L).map Prod.fst = (chainV p L).map seqV := by
  simp [chainJobs, chainV, List.map_map, Function.comp_def]

@[blueprint "uni:split-n-chain-jobs-nil"
  (statement := /-- The jobs of the chain of $p$ and the empty list: $(\Rightarrow p)$ with
    $\sigma$. -/)]
theorem chainJobs_nil (p : Formula V × Bool) (σ : PTK.Derivation V) :
    chainJobs p σ [] = [(seqV [p], σ)] := by
  simp [chainJobs, levelClause, levelGen]

@[blueprint "uni:split-n-chain-jobs-cons-long"
  (statement := /-- Unfolding equation of the jobs of a chain, for $L=(a,S)$ with
    $|S|\ge2$. -/)]
theorem chainJobs_cons_of_two_le (p : Formula V × Bool) (σ : PTK.Derivation V) (a : V × Bool)
    {rest : List (V × Bool)} (h : 2 ≤ rest.length) :
    chainJobs p σ (a :: rest) =
      (seqV [p, litV a, (Formula.clause rest, true)],
        firstGen (litF p) (ofLit a) (ofClause rest) σ) ::
      chainJobs (Formula.clause rest, false) (negGen (ofClause rest)) rest := by
  rw [chainJobs, filter_tails_tail_cons, ite_eq_left h, chainJobs, List.map_cons]
  simp [levelClause, levelGen, h]

@[blueprint "uni:split-n-chain-jobs-cons-short"
  (statement := /-- Unfolding equation of the jobs of a chain, for $L=(a,S)$ with
    $|S|\le1$. -/)]
theorem chainJobs_cons_of_lt_two (p : Formula V × Bool) (σ : PTK.Derivation V) (a : V × Bool)
    {rest : List (V × Bool)} (h : rest.length < 2) :
    chainJobs p σ (a :: rest) = [(seqV (p :: (a :: rest).map litV), σ)] := by
  rw [chainJobs, filter_tails_tail_cons, ite_eq_right (by omega)]
  simp [levelClause, levelGen, show ¬ 2 ≤ rest.length by omega]

/-- **The chains are derivable** (`Clause.chain_derives` over any type of variables, every
clause with its own derivation). -/
@[blueprint "uni:split-n-chain-jobs-realize"
  (statement := /-- Let $W\ge|L|$ and let $P$, the formula of $p$, have depth at most $3$ and
    size at most $2W+2$. If $\sigma$ realizes $\mathsf{PTK}[3,t]\vdash_{\mathcal H}\ \Rightarrow
    P,L$, then every job of the chain of $p$ and $L$ realizes its sequent in
    $\mathsf{PTK}[3,\max(t,10(W+1)^2)+12(W+2)]$ from $\mathcal H$. -/)]
theorem realizes_chainJobs {H : Set (Sequent V)} (W : ℕ) (L : List (V × Bool)) :
    ∀ (p : Formula V × Bool) (σ : PTK.Derivation V) (t : ℕ), L.length ≤ W →
      (litF p).depth ≤ 3 → (litF p).size ≤ 2 * W + 2 →
      PTK.Realizes σ H 3 t ([] ⟹ litF p :: ofClause L) →
      ∀ J ∈ chainJobs p σ L,
        PTK.Realizes J.2 H 3 (max t (10 * (W + 1) ^ 2) + 12 * (W + 2)) J.1 := by
  induction L with
  | nil =>
    intro p σ t _ _ _ h J hJ
    rw [chainJobs_nil, List.mem_singleton] at hJ
    subst hJ
    exact h.mono_bounds le_rfl (by omega)
  | cons a rest ih =>
    intro p σ t hW hPd hPs h J hJ
    have hr : rest.length + 1 ≤ W := hW
    have hA := ofLit_bounds a
    have hRs := sizeList_ofClause_le rest
    have hRd := depthList_ofClause_le rest
    have hRl := length_ofClause rest
    by_cases h2 : 2 ≤ rest.length
    · rw [chainJobs_cons_of_two_le p σ a h2] at hJ
      rcases List.mem_cons.1 hJ with rfl | hJ
      · /-- Step 1 (the first clause): from $\Rightarrow P,a,S$ by the structural rule,
        disjunction right and the structural rule: $\Rightarrow P,a,\bigvee S$. -/
        have e : seqV [p, litV a, (Formula.clause rest, true)] =
            ([] ⟹ [litF p, ofLit a, Formula.or (ofClause rest)]) := by
          simp [seqV, Formula.clause]
        dsimp only
        rw [e]
        have h' : PTK.Realizes σ H 3 t ([] ⟹ litF p :: ofLit a :: ofClause rest) := h
        unfold firstGen
        generalize litF p = P at hPd hPs h' ⊢
        generalize ofLit a = A at hA h' ⊢
        generalize ofClause rest = Rs at hRs hRd hRl h' ⊢
        have e1 := h'.weaken_le (Γ' := []) (Δ' := Rs ++ [P, A]) (L := 4 * W + 4)
          (List.Subset.refl _) (by intro x hx; simp at hx ⊢; tauto) (by seq_arith)
          (by seq_arith)
        have e2 := PTK.Realizes.rule₁_le (S := [] ⟹ Formula.or Rs :: [P, A]) (L := 4 * W + 4)
          (.orR Rs [] [P, A]) rfl rfl e1 (by seq_arith) (by seq_arith)
        have e3 := e2.weaken_le (Γ' := []) (Δ' := [P, A, Formula.or Rs]) (L := 4 * W + 4)
          (List.Subset.refl _) (by intro x hx; simp at hx ⊢; tauto) (by seq_arith)
          (by seq_arith)
        exact e3.mono_bounds le_rfl (by omega)
      · /-- Step 2 (the other clauses): $\Rightarrow\neg\bigvee S,S$ by disjunction
        elimination and negation right, of size at most $10(W+1)^2$; then the induction
        hypothesis for $(\bigvee S,0)$ and $S$. -/
        have o3 : PTK.Realizes (negGen (ofClause rest)) H 3 (10 * (W + 1) ^ 2)
            ([] ⟹ litF (Formula.clause rest, false) :: ofClause rest) := by
          have o2 := (PTK.Realizes.or_elim (hyps := H) (ofClause rest)).negR
          refine o2.mono_bounds ?_ ?_
          · seq_arith
          · have hsz := split_orElim_size_le (r := rest.length) (q := sizeList (ofClause rest))
              (W := W) hRs hr
            rw [hRl]
            seq_arith
        refine (ih (Formula.clause rest, false) _ _ (by omega) ?_ ?_ o3 J hJ).mono_bounds
          le_rfl ?_
        · simp only [litF_false, Formula.clause]
          seq_arith
        · simp only [litF_false, Formula.clause]
          seq_arith
        · exact Nat.add_le_add_right (max_le (le_max_right _ _) (le_max_right _ _)) _
    · /-- Step 3 (a list with at most two literals): the chain is the single clause
      $(p\vee L)$, and its sequent is the given one. -/
      rw [chainJobs_cons_of_lt_two p σ a (by omega), List.mem_singleton] at hJ
      subst hJ
      have e : seqV (p :: (a :: rest).map litV) = ([] ⟹ litF p :: ofClause (a :: rest)) := by
        rw [seqV, List.map_cons, map_litF_litV]
      dsimp only
      rw [e]
      exact h.mono_bounds le_rfl (by omega)

/-- The split clauses of one clause, each with its derivation. -/
@[blueprint "uni:split-n-split-jobs"
  (statement := /-- The jobs of the split of a clause $C$: for $C=(\ell,L)$ the jobs of the chain
    of $(x_\ell)$ and $L$ starting from the hypothesis $\Rightarrow C$; for the empty clause the
    hypothesis $\Rightarrow$ itself. -/)]
def splitJobs : List (V × Bool) → List (Sequent V × PTK.Derivation V)
  | [] => [(seqV [], PTK.hypLe.gen ([] ⟹ []))]
  | l :: rest => chainJobs (litV l) (PTK.hypLe.gen ([] ⟹ ofClause (l :: rest))) rest

@[blueprint "uni:split-n-split-jobs-fst"
  (statement := /-- The sequents of the jobs of the split of a clause are the sequents of the
    clauses of its split. -/)]
theorem map_fst_splitJobs (C : List (V × Bool)) :
    (splitJobs C).map Prod.fst = (splitGV C).map seqV := by
  cases C with
  | nil => rfl
  | cons l rest => exact map_fst_chainJobs _ _ _

/-- **The split clauses are derivable** (`Clause.splitG_derives` over any type of variables). -/
@[blueprint "uni:split-n-split-jobs-realize"
  (statement := /-- Let $C$ be a clause with $|C|\le W$ whose sequent $\Rightarrow C$ is in
    $\mathcal H$. Every job of the split of $C$ realizes its sequent in
    $\mathsf{PTK}[3,10(W+1)^2+12(W+2)]$ from $\mathcal H$. -/)]
theorem realizes_splitJobs {H : Set (Sequent V)} {C : List (V × Bool)} {W : ℕ}
    (hC : ([] ⟹ ofClause C) ∈ H) (hW : C.length ≤ W) :
    ∀ J ∈ splitJobs C, PTK.Realizes J.2 H 3 (10 * (W + 1) ^ 2 + 12 * (W + 2)) J.1 := by
  intro J hJ
  cases C with
  | nil =>
    /-- Step 1: the empty clause is not changed, and its sequent is a hypothesis. -/
    simp only [splitJobs, List.mem_singleton] at hJ
    subst hJ
    refine PTK.Realizes.hyp_le hC (by simp [Sequent.depth]) ?_
    simp only [Sequent.size, sizeList_nil]
    omega
  | cons l rest =>
    /-- Step 2: a clause $(\ell,L)$: the chain lemma for $p=\ell$, starting from the clause
    sequent $\Rightarrow\ell,L$ (a hypothesis of size at most $2W+1$). -/
    have hl := ofLit_bounds l
    have hs := sizeList_ofClause_le (l :: rest)
    have hd := depthList_ofClause_le (l :: rest)
    have h0 : PTK.Realizes (PTK.hypLe.gen ([] ⟹ ofClause (l :: rest))) H 3 (2 * W + 1)
        ([] ⟹ litF (litV l) :: ofClause rest) := by
      rw [litF_litV]
      refine PTK.Realizes.hyp_le hC ?_ ?_
      · seq_arith
      · simp only [List.length_cons] at hW hs
        seq_arith
    have hlen' : rest.length ≤ W := by
      simp only [List.length_cons] at hW
      omega
    refine (realizes_chainJobs W rest (litV l) _ _ hlen' ?_ ?_ h0 J hJ).mono_bounds le_rfl ?_
    · rw [litF_litV]
      omega
    · rw [litF_litV]
      omega
    · have h1 : 2 * W + 1 ≤ 10 * (W + 1) ^ 2 := by nlinarith
      rw [max_eq_right h1]

end Jobs

/-! ### Raw CNFs: the split, its variables, its compression -/

/-- The clauses of the splits of all clauses of a raw CNF, over formula-variables. -/
@[blueprint "uni:split-n-split-g"
  (statement := /-- For a raw CNF $G$: the list of the clauses of the splits of its clauses, in
    the order of $G$, over formula-variables. -/)]
def splitGN (G : RawCNF) : List (List (Formula ℕ × Bool)) := G.flatMap splitGV

/-- The split clauses of a raw CNF, each with its derivation. -/
@[blueprint "uni:split-n-jobs"
  (statement := /-- For a raw CNF $G$: the jobs of the splits of its clauses, in the order of
    $G$. -/)]
def jobsN (G : RawCNF) : List (Sequent ℕ × PTK.Derivation ℕ) := G.flatMap splitJobs

/-- The occurring formula-variables of the split of a raw CNF, in the order of their last
occurrence: the variables of the split CNF. -/
@[blueprint "uni:split-n-occ-vars"
  (statement := /-- For a raw CNF $G$: the list of the distinct variables (formulas) of the
    clauses of its split, in the order of their last occurrence. -/)]
def occVarsN (G : RawCNF) : List (Formula ℕ) := occVars (splitGN G)

/-- The composed substitution: the variable `i` of the split CNF is replaced by the `i`-th
occurring formula-variable (`x_0` beyond the last one). -/
@[blueprint "uni:split-n-subst"
  (statement := /-- For a raw CNF $G$, the substitution $i\mapsto$ the $i$-th occurring variable
    of the split of $G$ ($x_0$ if there is none). On the erasure of a CNF $F$ it is the composition
    of the decompression of $F^{\mathrm{sp}}$ with the substitution $\theta_W$ of clause
    splitting. -/)]
def splitSubstN (G : RawCNF) (i : ℕ) : Formula ℕ := (occVarsN G).getD i (var 0)

@[blueprint "uni:split-n-map-fst-jobs"
  (statement := /-- The sequents of the jobs of a raw CNF are the sequents of the clauses of its
    split. -/)]
theorem map_fst_jobsN (G : RawCNF) : (jobsN G).map Prod.fst = (splitGN G).map seqV := by
  rw [jobsN, splitGN, List.map_flatMap, List.map_flatMap]
  exact List.flatMap_congr fun C _ => map_fst_splitJobs C

@[blueprint "uni:split-n-subst-bounds"
  (statement := /-- If every clause of $G$ has at most $W$ literals, every formula of the
    composed substitution has size at most $2W+1$ and depth at most $2$. -/)]
theorem splitSubstN_bounds {G : RawCNF} {W : ℕ} (hG : ∀ C ∈ G, C.length ≤ W) (i : ℕ) :
    (splitSubstN G i).size ≤ 2 * W + 1 ∧ (splitSubstN G i).depth ≤ 2 := by
  rw [splitSubstN, List.getD_eq_getElem?_getD]
  rcases hi : (occVarsN G)[i]? with _ | A
  · simp
  · simp only [Option.getD_some]
    have hA : A ∈ occVarsN G := List.mem_of_getElem? hi
    rw [occVarsN, occVars, List.mem_dedup, List.mem_map] at hA
    obtain ⟨x, hx, rfl⟩ := hA
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
    obtain ⟨C, hC, hl⟩ := List.mem_flatMap.1 hl
    replace hx : x ∈ (splitGV C).flatten := List.mem_flatten.2 ⟨l, hl, hx⟩
    have h := splitGV_vars_bounds C x hx
    have := hG C hC
    omega

/-! ### Compression of lists of clauses to raw CNFs -/

section Compress

variable {V : Type u} [DecidableEq V]

/-- The compression of a list of clauses, as a raw CNF: every variable is replaced by its
position in the list of the occurring variables. -/
@[blueprint "uni:split-n-compress"
  (statement := /-- For a list $R$ of clauses over $V$: the raw CNF in which every literal
    $(v,b)$ is replaced by $(i,b)$, $i$ the position of $v$ in $\mathrm{vars}(R)$; it is the
    erasure of the compression $R^{\flat}$. -/)]
def compressN (R : List (List (V × Bool))) : RawCNF :=
  R.map fun C => C.map fun l => ((occVars R).idxOf l.1, l.2)

@[blueprint "uni:split-n-compress-erase"
  (statement := /-- The erasure of the compression $R^{\flat}$ is the raw compression of
    $R$. -/)]
theorem compress_erase (R : List (List (V × Bool))) : (compress R).erase = compressN R := by
  simp [CNF.erase, compress, compressN, List.map_attach_eq_pmap, List.map_pmap, List.pmap_eq_map]

@[blueprint "uni:split-n-idxof-map"
  (statement := /-- For an injective $f$: the position of $f(a)$ in the image of a list is the
    position of $a$ in the list. -/)]
theorem idxOf_map_of_injective {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (l : List V) (a : V) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    simp [hf.eq_iff]

@[blueprint "uni:split-n-occvars-map"
  (statement := /-- For an injective $f$: the occurring variables of the image of $R$ under $f$
    are the images of the occurring variables of $R$. -/)]
theorem occVars_map_of_injective {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (R : List (List (V × Bool))) :
    occVars (R.map fun C => C.map fun l => (f l.1, l.2)) = (occVars R).map f := by
  rw [occVars, occVars, ← List.dedup_map_of_injective hf, List.map_map]
  congr 1
  rw [← List.map_flatten, List.map_map]
  rfl

@[blueprint "uni:split-n-compress-map"
  (statement := /-- The raw compression does not change under an injective renaming of the
    variables. -/)]
theorem compressN_map_of_injective {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (R : List (List (V × Bool))) :
    compressN (R.map fun C => C.map fun l => (f l.1, l.2)) = compressN R := by
  rw [compressN, compressN, occVars_map_of_injective hf, List.map_map]
  refine List.map_congr_left fun C _ => ?_
  simp [List.map_map, Function.comp_def, idxOf_map_of_injective hf]

end Compress

end SplitN

/-- The split CNF of a raw CNF, as a raw CNF. -/
@[blueprint "uni:split-n-raw-split"
  (statement := /-- The \emph{raw split} of a raw CNF $G$: the raw compression of the split of
    $G$ over formula-variables. On the erasure of a CNF $F$ it is the erasure of $F^{\mathrm{sp}}$
    (`RawCNF.splitN\_erase`). -/)]
def RawCNF.splitN (G : RawCNF) : RawCNF := SplitN.compressN (SplitN.splitGN G)

/-- The number of variables of the split CNF of a raw CNF. -/
@[blueprint "uni:split-n-raw-split-vars"
  (statement := /-- The number of distinct variables of the split of a raw CNF $G$; on the
    erasure of a CNF $F$ it is the number of variables of $F^{\mathrm{sp}}$. -/)]
def RawCNF.splitVarsN (G : RawCNF) : ℕ := (SplitN.occVarsN G).length

namespace SplitN

/-! ### The twins: erased data of a CNF -/

section Twins

variable {n : ℕ}

/-- A split variable as the formula that clause splitting substitutes for it, with numbers as
variables. -/
@[blueprint "uni:split-n-svar"
  (statement := /-- A variable of clause splitting as a formula with numbers as variables: $x_i$
    for an original variable $x_i$, and $\bigvee S$ (the literals of $S$ erased) for the suffix
    variable $y_S$. The map is injective. -/)]
def svar : SplitVar n → Formula ℕ
  | Sum.inl i => var i.val
  | Sum.inr S => Formula.clause (S.map fun l => (l.1.val, l.2))

@[blueprint "uni:split-n-oflit-injective"
  (statement := /-- The formula of a literal determines the literal. -/)]
theorem ofLit_injective {V : Type u} : Function.Injective (ofLit : V × Bool → Formula V) := by
  rintro ⟨v, _ | _⟩ ⟨w, _ | _⟩ h <;> simp_all [ofLit]

@[blueprint "uni:split-n-svar-injective"
  (statement := /-- The map from the variables of clause splitting to formulas is
    injective. -/)]
theorem svar_injective : Function.Injective (svar (n := n)) := by
  have hl : Function.Injective fun l : Lit n => ((l.1.val, l.2) : ℕ × Bool) := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    simp only [Prod.mk.injEq] at h
    rw [Fin.val_inj.1 h.1, h.2]
  rintro (i | S) (j | S') h <;> simp only [svar, Formula.clause, var.injEq, reduceCtorEq] at h
  · rw [Fin.val_inj.1 h]
  · rw [thr.injEq, ofClause, ofClause] at h
    rw [List.map_injective_iff.2 hl (List.map_injective_iff.2 ofLit_injective h.2)]

/-- A literal over the split variables as a literal whose variable is a formula. -/
@[blueprint "uni:split-n-svar-lit"
  (statement := /-- The literal $(v,b)$ of clause splitting as the literal $(\mathrm{svar}(v),b)$
    whose variable is a formula. -/)]
def svarLit (l : SplitVar n × Bool) : Formula ℕ × Bool := (svar l.1, l.2)

@[blueprint "uni:split-n-chain-erase"
  (statement := /-- The chain of clause splitting of $p$ and $L$, with every split variable
    replaced by its formula, is the chain over formula-variables of the replaced $p$ and the
    erased $L$. -/)]
theorem chainV_erase (L : Clause n) :
    ∀ prev : SplitVar n × Bool,
      chainV (svarLit prev) (L.map fun l => (l.1.val, l.2)) =
        (Clause.chain prev L).map (List.map svarLit) := by
  induction L with
  | nil => intro prev; simp
  | cons a rest ih =>
    intro prev
    by_cases h2 : 2 ≤ rest.length
    · rw [List.map_cons, chainV_cons_of_two_le _ _ (by simpa using h2),
        Clause.chain_cons_of_two_le prev a h2, List.map_cons]
      have e := ih (Sum.inr rest, false)
      simp only [svarLit, svar] at e
      rw [e]
      simp [svarLit, svar, litV, Lit.toSplit]
    · rw [List.map_cons, chainV_cons_of_lt_two _ _ (by simp; omega),
        Clause.chain_cons_of_lt_two prev a (by omega)]
      simp [svarLit, svar, litV, Lit.toSplit, Function.comp_def]

@[blueprint "uni:split-n-split-erase"
  (statement := /-- The split of a clause, with every split variable replaced by its formula, is
    the split over formula-variables of the erased clause. -/)]
theorem splitGV_erase (C : Clause n) :
    splitGV (C.map fun l => (l.1.val, l.2)) = (Clause.splitG C).map (List.map svarLit) := by
  cases C with
  | nil => rfl
  | cons l rest =>
    rw [List.map_cons, splitGV, Clause.splitG]
    exact chainV_erase rest (Lit.toSplit l)

/-- **The split of the erasure is the replaced split.** -/
@[blueprint "uni:split-n-split-g-erase"
  (statement := /-- For a CNF $F$: the split over formula-variables of the erasure of $F$ is the
    list of the split clauses of $F$ with every split variable replaced by its formula. -/)]
theorem splitGN_erase (F : CNF n) : splitGN F.erase = F.splitG.map (List.map svarLit) := by
  rw [splitGN, CNF.erase, List.flatMap_map, CNF.splitG, List.map_flatMap]
  exact List.flatMap_congr fun C _ => splitGV_erase C

@[blueprint "uni:split-n-occ-vars-erase"
  (statement := /-- The occurring formula-variables of the erasure of $F$ are the formulas of the
    variables of $F^{\mathrm{sp}}$, in the same order. -/)]
theorem occVarsN_erase (F : CNF n) : occVarsN F.erase = (occVars F.splitG).map svar := by
  rw [occVarsN, splitGN_erase]
  exact occVars_map_of_injective svar_injective _

end Twins

end SplitN

section RawTwins

variable {n : ℕ}

@[blueprint "uni:split-n-raw-split-erase"
  (statement := /-- \emph{Twin of the split CNF.} The erasure of the split CNF $F^{\mathrm{sp}}$
    is the raw split of the erasure of $F$. -/)]
theorem RawCNF.splitN_erase (F : CNF n) : F.split.erase = F.erase.splitN := by
  have e : F.splitG.map (List.map SplitN.svarLit) =
      F.splitG.map fun C => C.map fun l => (SplitN.svar l.1, l.2) := rfl
  rw [RawCNF.splitN, SplitN.splitGN_erase, e, SplitN.compressN_map_of_injective
    SplitN.svar_injective, CNF.split, SplitN.compress_erase]

@[blueprint "uni:split-n-raw-split-vars-erase"
  (statement := /-- \emph{Twin of the number of variables.} The number of variables of
    $F^{\mathrm{sp}}$ is the number of variables of the raw split of the erasure of $F$. -/)]
theorem RawCNF.splitVarsN_erase (F : CNF n) : F.erase.splitVarsN = F.splitVars := by
  rw [RawCNF.splitVarsN, SplitN.occVarsN_erase, List.length_map]

end RawTwins

namespace PTK

/-! ### The erased generator and its specification -/

/-- **The erased generator of clause splitting**: the derivations of all split clauses of the
raw CNF, then the lines `ρ` with the composed substitution applied. -/
@[blueprint "uni:of-split-n"
  (statement := /-- The \emph{erased generator of clause splitting}, for a raw CNF $G$ and a list
    of lines $\rho$ with numbers as variables: the derivations of the split clauses of $G$ (with
    every split variable replaced by its formula), in order, then the lines of $\rho$ with every
    variable $x_i$ replaced by the $i$-th occurring variable of the split of $G$. -/)]
def ofSplitN (G : RawCNF) (ρ : Derivation ℕ) : Derivation ℕ :=
  (SplitN.jobsN G).flatMap Prod.snd ++ ρ.map (Sequent.subst (SplitN.splitSubstN G))

section Spec

variable {n : ℕ}

/-- The clauses of the erasure of `F` have at most `width F` literals. -/
@[blueprint "uni:split-n-width-erase"
  (statement := /-- Every clause of the erasure of a CNF $F$ has at most $\mathrm{width}(F)$
    literals. -/)]
theorem length_le_width_of_mem_erase {F : CNF n} {C : List (ℕ × Bool)} (hC : C ∈ F.erase) :
    C.length ≤ F.width := by
  obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.1 hC
  rw [List.length_map]
  exact (CNF.width_le_iff F F.width).1 le_rfl C₀ hC₀

/-- The composed substitution on the variables of `F.split`: the formula of the occurring split
variable. -/
@[blueprint "uni:split-n-subst-erase"
  (statement := /-- On the erasure of $F$, the composed substitution maps the variable $i$ of
    $F^{\mathrm{sp}}$ to the formula of the $i$-th variable of the split of $F$. -/)]
theorem splitSubstN_erase_val (F : CNF n) (i : Fin F.splitVars) :
    SplitN.splitSubstN F.erase i.val = SplitN.svar ((occVars F.splitG).get i) := by
  have hi : i.val < (SplitN.occVarsN F.erase).length := by
    rw [SplitN.occVarsN_erase, List.length_map]
    exact i.2
  rw [SplitN.splitSubstN, List.getD_eq_getElem _ _ hi]
  simp [SplitN.occVarsN_erase]

/-- The hypotheses of `F.split`, erased and substituted, are clause sequents of `F` or sequents of
split clauses (Step 1 of `PTK.Derives.of_split`, as a statement about sets of sequents). -/
@[blueprint "uni:split-n-subst-hyps"
  (statement := /-- The erased clause sequents of $F^{\mathrm{sp}}$, under the composed
    substitution, are clause sequents of the erasure of $F$ or sequents of split clauses of the
    erasure of $F$. -/)]
theorem subst_erase_split_hyps (F : CNF n) :
    ∀ H ∈ Sequent.erase '' F.split.hyps, Sequent.subst (SplitN.splitSubstN F.erase) H ∈
      Sequent.erase '' F.hyps ∪ {P | P ∈ (SplitN.jobsN F.erase).map Prod.fst} := by
  rintro _ ⟨_, hS, rfl⟩
  obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hS
  refine Or.inr ?_
  change _ ∈ (SplitN.jobsN F.erase).map Prod.fst
  rw [SplitN.map_fst_jobsN, SplitN.splitGN_erase]
  refine List.mem_map.2 ⟨C.map fun l => (SplitN.svar ((occVars F.splitG).get l.1), l.2), ?_, ?_⟩
  · have hmem := List.mem_map_of_mem
      (f := fun C : Clause (occVars F.splitG).length =>
        C.map fun l => ((occVars F.splitG).get l.1, l.2)) hC
    rw [CNF.split, map_get_compress] at hmem
    exact List.mem_map.2 ⟨_, hmem, by simp [SplitN.svarLit, List.map_map, Function.comp_def]⟩
  · rw [Sequent.erase, Sequent.ren_eq_subst, Sequent.subst_subst, Clause.toSequent,
      Sequent.subst_mk]
    simp [SplitN.seqV, ofClause, List.map_map, Function.comp_def, SplitN.subst_ofLit,
      splitSubstN_erase_val]

/-- **Clause splitting over the variables `ℕ`** (untyped specification of the erased
generator). -/
@[blueprint "uni:realizes-of-split-n"
  (statement := /-- \emph{Clause splitting, over numbers as variables.} Let $F$ be a CNF of width
    $W$. If $\rho$, a list of lines with numbers as variables, realizes $\mathsf{PTK}[d,s]$ of
    the empty sequent from the erasure of $\mathcal H_{F^{\mathrm{sp}}}$, then the erased
    generator of clause splitting on the erasure of $F$ and $\rho$ realizes
    \[ \mathsf{PTK}\bigl[\max(d+2,3),\ |F^{\mathrm{sp}}|_{\rm cl}\,(10(W+1)^2+12(W+2))
      +s\,(2W+1)\bigr] \]
    of the empty sequent from the erasure of $\mathcal H_F$. -/)]
theorem Realizes.of_splitN {F : CNF n} {ρ : Derivation ℕ} {d s : ℕ}
    (h : Realizes ρ (Sequent.erase '' F.split.hyps) d s Sequent.empty) :
    Realizes (ofSplitN F.erase ρ) (Sequent.erase '' F.hyps) (max (d + 2) 3)
      (F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) +
        s * (2 * F.width + 1)) Sequent.empty := by
  have hW : ∀ C ∈ F.erase, C.length ≤ F.width := fun C hC => length_le_width_of_mem_erase hC
  /-- Step 1: substitute in every line the formula of the occurring split variable for the
  variable of $F^{\mathrm{sp}}$. The depth grows by at most $2$ and the size by the factor
  $2W+1$; the clause sequents of $F^{\mathrm{sp}}$ become the sequents of the split clauses. -/
  have h1 : Realizes (ρ.map (Sequent.subst (SplitN.splitSubstN F.erase)))
      (Sequent.erase '' F.hyps ∪ {P | P ∈ (SplitN.jobsN F.erase).map Prod.fst}) (d + 2)
      (s * (2 * F.width + 1)) Sequent.empty :=
    h.subst_of_forall_mem (fun i => (SplitN.splitSubstN_bounds hW i).1) (by omega)
      (fun i => (SplitN.splitSubstN_bounds hW i).2) (subst_erase_split_hyps F)
  /-- Step 2: each of these sequents is derived by its job from the clause sequents of $F$, with
  depth $3$ and size at most $10(W+1)^2+12(W+2)$. -/
  have h2 : ∀ J ∈ SplitN.jobsN F.erase, Realizes J.2 (Sequent.erase '' F.hyps) (max (d + 2) 3)
      (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) J.1 := by
    intro J hJ
    obtain ⟨C, hC, hJ⟩ := List.mem_flatMap.1 hJ
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.1 hC
    have hmem : ([] ⟹ ofClause (C₀.map fun l => (l.1.val, l.2))) ∈
        Sequent.erase '' F.hyps := by
      refine ⟨C₀.toSequent, CNF.mem_hyps_iff.2 ⟨C₀, hC₀, rfl⟩, ?_⟩
      rw [Clause.toSequent, Sequent.erase, Sequent.ren_mk, List.map_nil,
        Formula.map_ren_ofClause]
    exact (SplitN.realizes_splitJobs hmem (hW _ hC) J hJ).mono_bounds (le_max_right _ _) le_rfl
  /-- Step 3: discharge them (one for each clause of $F^{\mathrm{sp}}$). -/
  have h3 := Realizes.chain_list (SplitN.jobsN F.erase) (f := Prod.fst) (σ := Prod.snd)
    (t := fun _ => 10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) h2
    (h1.mono_bounds (le_max_left _ _) le_rfl)
  have hlen : (SplitN.jobsN F.erase).length = F.split.length := by
    rw [← List.length_map (f := Prod.fst), SplitN.map_fst_jobsN, List.length_map,
      SplitN.splitGN_erase, List.length_map, CNF.split, length_compress]
  have hsum : ((SplitN.jobsN F.erase).map fun _ =>
      10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)).sum =
      F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hlen]
  rw [hsum] at h3
  exact h3

/-- From the untyped specification back to a refutation of `F` (for `0 < n`): the value of the
erased generator, with its variables clamped to `n - 1`, is the erasure of a refutation of `F`
within the bounds. -/
@[blueprint "uni:of-split-n-clamp-spec"
  (statement := /-- Let $n\ge1$ and $F$ a CNF on $n$ variables of width $W$. If $\rho$ realizes
    $\mathsf{PTK}[d,s]$ of the empty sequent from the erasure of $\mathcal H_{F^{\mathrm{sp}}}$,
    then the value of the erased generator of clause splitting on the erasure of $F$ and $\rho$,
    with every variable $x_v$ replaced by $x_{\min(v,n-1)}$, is the erasure of a PTK refutation
    of $F$ of depth at most $\max(d+2,3)$ and size at most
    $|F^{\mathrm{sp}}|_{\rm cl}(10(W+1)^2+12(W+2))+s(2W+1)$. -/)]
theorem ofSplitN_clamp_spec {F : CNF n} (hn : 0 < n) {ρ : Derivation ℕ} {d s : ℕ}
    (h : Realizes ρ (Sequent.erase '' F.split.hyps) d s Sequent.empty) :
    ∃ π' : Refutation F,
      Derivation.erase π'.lines = Derivation.ren (clampNat n) (ofSplitN F.erase ρ) ∧
      π'.depth ≤ max (d + 2) 3 ∧
      π'.size ≤ F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) +
        s * (2 * F.width + 1) := by
  obtain ⟨π', e, hπ'⟩ := (Realizes.of_splitN h).realizesVia_clamp hn (S := Sequent.empty)
  exact ⟨⟨π', hπ'.1, hπ'.2.1⟩, e, hπ'.2.2.1, hπ'.2.2.2⟩

/-- **Clause splitting, uniform in the formula**: on the erasure of a refutation of `F.split`, the
clamped value of the erased generator is the erasure of a refutation of `F`, with the bounds of
`PTK.Refutation.of_split` (for `0 < n`). -/
@[blueprint "uni:of-split-n-spec"
  (statement := /-- \emph{Clause splitting, uniform in the formula.} For every CNF $F$ on
    $n\ge1$ variables of width $W$ and every PTK refutation $\pi$ of $F^{\mathrm{sp}}$ there is a
    PTK refutation $\pi'$ of $F$ whose erasure is the value of the erased generator of clause
    splitting on the erasures of $F$ and $\pi$, clamped to $n-1$, with
    $\mathrm{dp}(\pi')\le\max(\mathrm{dp}(\pi)+2,3)$ and
    $|\pi'|\le|F^{\mathrm{sp}}|_{\rm cl}(10(W+1)^2+12(W+2))+|\pi|(2W+1)$. -/)]
theorem ofSplitN_spec {F : CNF n} (hn : 0 < n) (π : Refutation F.split) :
    ∃ π' : Refutation F,
      Derivation.erase π'.lines =
        Derivation.ren (clampNat n) (ofSplitN F.erase (Derivation.erase π.lines)) ∧
      π'.depth ≤ max (π.depth + 2) 3 ∧
      π'.size ≤ F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) +
        π.size * (2 * F.width + 1) :=
  ofSplitN_clamp_spec hn ((π.realizes le_rfl le_rfl).ren Fin.val)

/-- `PTK.Refutation.of_split` for `0 < n`, from the specification of the erased generator. -/
example {n : ℕ} (hn : 0 < n) {F : CNF n} (π : Refutation F.split) :
    ∃ π' : Refutation F, π'.depth ≤ max (π.depth + 2) 3 ∧
      π'.size ≤ F.split.length * (10 * (F.width + 1) ^ 2 + 12 * (F.width + 2)) +
        π.size * (2 * F.width + 1) :=
  let ⟨π', _, h⟩ := ofSplitN_spec hn π
  ⟨π', h⟩

end Spec

end PTK

end TC0SubExp
