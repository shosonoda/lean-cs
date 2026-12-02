import TC0SubExp.ArithImpl.MainStrong
import TC0SubExp.Defs.Extensions

/-!
# Extensions of the strengthened main theorem

Theorem module on the definitions of `TC0SubExp.Defs.Extensions`. Three consequences of
`mainTheorem_strong_depth` (`TC0SubExp.ArithImpl.MainStrong`).

* **Derivations instead of refutations** (`mainTheorem_derivation`): if a CNF `F` entails a
  clause `c`, then the sequent of `c` has a PTK derivation from the clause sequents of `F`, of
  depth at most `4546` and within the bounds of the strengthened main theorem for the CNF
  `F ∧ ¬c` (`F` with the complements of the literals of `c` as unit clauses). Proof: a
  refutation of `F ∧ ¬c`, with the literals of `c` added to the succedent of every line
  (`PTK.Derives.addCtx`); the unit clause of a complement becomes a tautology
  (`PTK.Derives.of_negUnits`: the size is multiplied by at most `4 |c| + 16`).
* **Boolean constraint systems** (`mainTheorem_csp`, the paper's `cor:csp`): for every arity
  bound `k` there is `C` such that the canonical CNF of every unsatisfiable constraint system
  `P` of arity at most `k`, with arbitrary predicates, has a PTK refutation of depth at most
  `4546` and size at most `2^(C · M / log₂ log₂ (M+4)) (|P|+2)^C`, `M` the number of
  incidences, and also at most `2^(C g_k(n)) (|P|+2)^C`. No occurrence bound is needed.
  `CSP.eval_toCNF`: the canonical CNF is true under exactly the assignments under which the
  system is.
* **Occurring variables** (`mainTheorem_width_occurring`, `mainTheorem_strong_occurring`): in
  the width form the number `n` of declared variables may be replaced by the number of the
  variables that occur in `F` (compress the variables, refute, rename back).
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Derivations of entailed clauses -/

section Entailment

variable {n : ℕ}

@[blueprint "aux:entail-unsat"
  (statement := /-- If a CNF $F$ entails a clause $c$, then $F\wedge\neg c$ is
    unsatisfiable. -/)]
theorem CNF.not_satisfiable_of_entails {F : CNF n} {c : Clause n} (h : F.Entails c) :
    ¬ (F ++ c.negUnits).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [CNF.eval_eq_true_iff] at hσ
  have hF : F.eval σ = true :=
    (CNF.eval_eq_true_iff σ F).2 fun C hC => hσ C (List.mem_append_left _ hC)
  obtain ⟨l, hl, hlσ⟩ := (Clause.eval_eq_true_iff σ c).1 (h σ hF)
  obtain ⟨l', hl', hl'σ⟩ := hσ [(l.1, !l.2)]
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun l : Lit n => [(l.1, !l.2)]) hl))
  rw [List.mem_singleton] at hl'
  subst hl'
  simp [hlσ] at hl'σ

@[blueprint "aux:entail-numlits"
  (statement := /-- $\neg c$ has as many literal occurrences as $c$ has literals. -/)]
theorem Clause.numLits_negUnits (c : Clause n) : c.negUnits.numLits = c.length := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have h : CNF.numLits (Clause.negUnits (l :: c)) = 1 + CNF.numLits (Clause.negUnits c) := by
      simp [CNF.numLits, Clause.negUnits, Clause.width]
    rw [h, ih, List.length_cons]
    omega

@[blueprint "aux:entail-compl-lit"
  (statement := /-- For a literal $\ell$ with complement $\overline\ell$:
    $\mathsf{PTK}[1,11]\vdash_{\mathcal H}\ \Rightarrow\overline\ell,\ell$. -/)]
theorem PTK.derives_compl_lit {V : Type u} {hyps : Set (Sequent V)} (l : V × Bool) :
    PTK.Derives hyps 1 11 ([] ⟹ [ofLit (l.1, !l.2), ofLit l]) := by
  obtain ⟨v, _ | _⟩ := l
  · have h := PTK.Derives.neg_ax_right (hyps := hyps) (var v)
    have h' := h.weaken_le (Γ' := []) (Δ' := [var v, neg (var v)]) (L := 4)
      (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
    exact h'.mono_bounds (by simp) (by simp)
  · exact (PTK.Derives.neg_ax_right (hyps := hyps) (var v)).mono_bounds (by simp) (by simp)

@[blueprint "lem:entail-derives"
  (statement := /-- \emph{From a refutation of $F\wedge\neg c$ to a derivation of $c$.} Let $F$
    be a CNF, $c$ a clause with $j$ literals and $d\ge1$. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_{F\wedge\neg c}}\ \Rightarrow$, then
    $\mathsf{PTK}[d,\ s\,(4j+16)]\vdash_{\mathcal H_F}\ \Rightarrow c$: add the literals of $c$
    to the succedent of every line; the unit clause $\Rightarrow\overline\ell$ becomes
    $\Rightarrow\overline\ell,c$, which is derivable because $\ell$ is a literal of $c$. -/)]
theorem PTK.Derives.of_negUnits {F : CNF n} {c : Clause n} {d s : ℕ} (hd : 1 ≤ d)
    (h : PTK.Derives (F ++ c.negUnits).hyps d s Sequent.empty) :
    PTK.Derives F.hyps d (s * (4 * c.length + 16)) c.toSequent := by
  have hsz := sizeList_ofClause_le c
  have hdp := depthList_ofClause_le c
  have key := PTK.Derives.addCtx (hyps := F.hyps) (hyps' := (F ++ c.negUnits).hyps) []
    (ofClause c) (t := 2 * c.length + 14) ?_ (by simp) (hdp.trans hd) h
  · refine key.mono_bounds le_rfl (Nat.mul_le_mul_left _ ?_)
    simp only [sizeList_nil]
    omega
  · intro T hT
    obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hT
    rcases List.mem_append.1 hC with hC | hC
    · exact Or.inl (CNF.mem_hyps_iff.2 ⟨C, hC, rfl⟩)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hC
      refine Or.inr ?_
      have h1 := (PTK.derives_compl_lit (hyps := F.hyps) l).mono_bounds hd le_rfl
      have hmem : ofLit l ∈ ofClause c := List.mem_map_of_mem hl
      have hl2 := (ofLit_bounds (l.1, !l.2)).1
      have hl1 := (ofLit_bounds (l.1, !l.2)).2
      have h2 := h1.weaken_le (Γ' := []) (Δ' := ofLit (l.1, !l.2) :: ofClause c)
        (L := 2 * c.length + 3) (List.Subset.refl _) (by simp [hmem]) (by seq_arith)
        (by seq_arith)
      exact h2.mono_bounds le_rfl (by omega)

@[blueprint "aux:entail-arith"
  (statement := /-- Let $e\ge0$, $x\ge2$, $s\le2^{Ce}x^C$ and $0\le q\le8x$. Then
    $s\,q\le2^{(C+4)e}x^{C+4}$. -/)]
lemma entail_arith {C : ℕ} {e x s q : ℝ} (he : 0 ≤ e) (hx : 2 ≤ x)
    (hs : s ≤ (2 : ℝ) ^ ((C : ℝ) * e) * x ^ C) (hq0 : 0 ≤ q) (hq : q ≤ 8 * x) :
    s * q ≤ (2 : ℝ) ^ (((C + 4 : ℕ) : ℝ) * e) * x ^ (C + 4) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h3 : (8 : ℝ) ≤ x ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 3
    norm_num at h
    exact h
  have h4 : 8 * x ≤ x ^ 4 := by
    have h : x ^ 4 = x ^ 3 * x := by ring
    rw [h]
    exact mul_le_mul_of_nonneg_right h3 hx0
  have hB0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * e) * x ^ C := by positivity
  calc s * q ≤ ((2 : ℝ) ^ ((C : ℝ) * e) * x ^ C) * x ^ 4 :=
        mul_le_mul hs (hq.trans h4) hq0 hB0
    _ = (2 : ℝ) ^ ((C : ℝ) * e) * x ^ (C + 4) := by ring
    _ ≤ (2 : ℝ) ^ (((C + 4 : ℕ) : ℝ) * e) * x ^ (C + 4) :=
        mainBound_le (Nat.le_add_right _ _) le_rfl he (by linarith)

/-- **Derivations of entailed clauses.** If a CNF `F` entails a clause `c`, then the sequent of
`c` has a PTK derivation from the clause sequents of `F` of depth at most `4546` and of size
within the bounds of the strengthened main theorem for `F ∧ ¬c`. -/
@[blueprint "thm:main-derivation"
  (statement := /-- \textbf{Derivations of entailed clauses.} There are $C_0\in\mathbb N$ and
    a function $C\colon\mathbb N\to\mathbb N$ such that for every CNF $F$ on $n$ declared
    variables and every clause $c$ with $F\models c$, with $F':=F\wedge\neg c$ ($F$ and the
    complements of the literals of $c$ as unit clauses): there is $s$ with
    $\mathsf{PTK}[4546,s]\vdash_{\mathcal H_F}\ \Rightarrow c$,
    \[ s\le2^{C_0\,m'/\log_2\log_2(m'+4)}\,(|F'|+2)^{C_0} \]
    ($m'$ the number of literal occurrences of $F'$), and
    $s\le2^{C(k)\,g_k(n)}\,(|F'|+2)^{C(k)}$ for every $k$ such that $F'$ has width at most $k$.
    So the main theorem holds for derivations of clauses from CNFs, not only for
    refutations. -/)]
theorem mainTheorem_derivation :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n) (c : Clause n), F.Entails c →
      ∃ s : ℕ, PTK.Derives F.hyps 4546 s c.toSequent ∧
        (s : ℝ) ≤ (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent (F ++ c.negUnits).numLits) *
          (((F ++ c.negUnits).encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, (F ++ c.negUnits).width ≤ k →
          (s : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) *
            (((F ++ c.negUnits).encLength : ℝ) + 2) ^ C k := by
  obtain ⟨C₀, C, h⟩ := mainTheorem_strong_depth
  refine ⟨C₀ + 4, fun k => C k + 4, fun n F c hc => ?_⟩
  /-- Step 1: $F'=F\wedge\neg c$ is unsatisfiable; the strengthened main theorem gives a
  refutation $\pi$ of it. -/
  obtain ⟨π, hd, hs, hk⟩ := h n (F ++ c.negUnits) (CNF.not_satisfiable_of_entails hc)
  /-- Step 2: add the literals of $c$ to every line: a derivation of $\Rightarrow c$ from the
  clause sequents of $F$ of size at most $|\pi|\,(4j+16)$. -/
  have hder := PTK.Derives.of_negUnits (by norm_num)
    (PTK.exists_refutation_iff_derives.1 ⟨π, hd, le_rfl⟩)
  refine ⟨_, hder, ?_⟩
  /-- Step 3: $4j+16\le8(|F'|+2)$, because $j\le|F'|$. -/
  have hj : c.length ≤ (F ++ c.negUnits).encLength := by
    have h1 : (F ++ c.negUnits).numLits = F.numLits + c.length := by
      rw [CNF.numLits_append, Clause.numLits_negUnits]
    have h2 : (F ++ c.negUnits).encLength =
        n + (F ++ c.negUnits).length + (F ++ c.negUnits).numLits := rfl
    omega
  have hq : ((4 * c.length + 16 : ℕ) : ℝ) ≤ 8 * (((F ++ c.negUnits).encLength : ℝ) + 2) := by
    have h1 : (c.length : ℝ) ≤ ((F ++ c.negUnits).encLength : ℝ) := by exact_mod_cast hj
    push_cast
    linarith
  have hx : (2 : ℝ) ≤ ((F ++ c.negUnits).encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg (F ++ c.negUnits).encLength : (0 : ℝ) ≤ _)]
  constructor
  · have key := entail_arith (sparseExponent_nonneg _) hx hs (Nat.cast_nonneg _) hq
    rw [Nat.cast_mul]
    exact key
  · intro k hw
    have key := entail_arith (g_nonneg k n) hx (hk k hw) (Nat.cast_nonneg _) hq
    rw [Nat.cast_mul]
    exact key

end Entailment

/-! ### Boolean constraint systems -/

section CSPSection

variable {n : ℕ}

@[blueprint "aux:csp-boollists-mem"
  (statement := /-- A list of Boolean values is in the list of the lists of length $q$ iff its
    length is $q$. -/)]
theorem mem_boolLists {q : ℕ} {a : List Bool} : a ∈ boolLists q ↔ a.length = q := by
  induction q generalizing a with
  | zero => simp [boolLists]
  | succ q ih =>
    cases a with
    | nil => simp [boolLists]
    | cons b a => cases b <;> simp [boolLists, ih]

@[blueprint "aux:csp-boollists-length"
  (statement := /-- There are $2^q$ lists of Boolean values of length $q$. -/)]
theorem length_boolLists (q : ℕ) : (boolLists q).length = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [boolLists, List.length_flatMap]
    simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul, ih, pow_succ]

@[blueprint "aux:csp-arity-le-iff"
  (statement := /-- A constraint system has arity at most $k$ iff each of its constraints
    has. -/)]
theorem CSP.arity_le_iff (P : CSP n) (k : ℕ) : P.arity ≤ k ↔ ∀ c ∈ P, c.arity ≤ k := by
  induction P with
  | nil => simp [CSP.arity]
  | cons c P ih =>
    have h : CSP.arity (c :: P) = max c.arity (CSP.arity P) := rfl
    rw [h, max_le_iff, ih]
    simp

@[blueprint "aux:csp-excl-length"
  (statement := /-- The clause that excludes a local assignment of a constraint has at most as
    many literals as the arity of the constraint. -/)]
theorem Constraint.length_excl_le (c : Constraint n) (a : List Bool) :
    (c.excl a).length ≤ c.arity := by
  simp only [Constraint.excl, Constraint.arity, List.length_map, List.length_zip]
  exact min_le_left _ _

@[blueprint "aux:csp-constraint-cnf-length"
  (statement := /-- The canonical CNF of a constraint of arity $q$ has at most $2^q$
    clauses. -/)]
theorem Constraint.length_toCNF_le (c : Constraint n) : c.toCNF.length ≤ 2 ^ c.arity := by
  rw [Constraint.toCNF, List.length_map, Constraint.arity, ← length_boolLists]
  exact List.length_filter_le _ _

@[blueprint "aux:csp-constraint-cnf-numlits"
  (statement := /-- The canonical CNF of a constraint of arity $q$ has at most $2^qq$ literal
    occurrences. -/)]
theorem Constraint.numLits_toCNF_le (c : Constraint n) :
    c.toCNF.numLits ≤ 2 ^ c.arity * c.arity := by
  have h1 : c.toCNF.numLits ≤ c.toCNF.length * c.arity := by
    have h := List.sum_le_length_nsmul (c.toCNF.map Clause.width) c.arity (by
      intro x hx
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hC
      exact c.length_excl_le a)
    simpa [CNF.numLits] using h
  exact h1.trans (Nat.mul_le_mul_right _ c.length_toCNF_le)

@[blueprint "aux:csp-cnf-width"
  (statement := /-- The canonical CNF of a constraint system of arity at most $k$ has width at
    most $k$. -/)]
theorem CSP.width_toCNF_le {P : CSP n} {k : ℕ} (hk : P.arity ≤ k) : P.toCNF.width ≤ k := by
  rw [CNF.width_le_iff]
  intro C hC
  obtain ⟨c, hc, hC⟩ := List.mem_flatMap.1 hC
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hC
  exact (c.length_excl_le a).trans ((CSP.arity_le_iff P k).1 hk c hc)

@[blueprint "aux:csp-cnf-size"
  (statement := /-- The canonical CNF of a constraint system of arity at most $k$ with $t$
    constraints and $M$ incidences has at most $2^kt$ clauses and at most $2^kM$ literal
    occurrences. -/)]
theorem CSP.size_toCNF_le {P : CSP n} {k : ℕ} (hk : P.arity ≤ k) :
    P.toCNF.length ≤ 2 ^ k * P.length ∧ P.toCNF.numLits ≤ 2 ^ k * P.numIncidences := by
  induction P with
  | nil => simp [CSP.toCNF, CSP.numIncidences, CNF.numLits]
  | cons c P ih =>
    have hk' := (CSP.arity_le_iff _ k).1 hk
    have hc : c.arity ≤ k := hk' c List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih ((CSP.arity_le_iff P k).2 fun c' hc' =>
      hk' c' (List.mem_cons_of_mem _ hc'))
    have hpow : 2 ^ c.arity ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc
    have h1 := c.length_toCNF_le.trans hpow
    have h2 := c.numLits_toCNF_le.trans (Nat.mul_le_mul_right _ hpow)
    have e1 : CSP.toCNF (c :: P) = c.toCNF ++ CSP.toCNF P := rfl
    have e2 : CSP.numIncidences (c :: P) = c.arity + CSP.numIncidences P := by
      simp [CSP.numIncidences]
    rw [e1, e2, List.length_append, CNF.numLits_append, List.length_cons, Nat.mul_add,
      Nat.mul_add]
    omega

@[blueprint "aux:csp-zip-map"
  (statement := /-- Every entry of the list of pairs $(v_i,\sigma(v_i))$ is a pair
    $(v,\sigma(v))$. -/)]
theorem eq_of_mem_zip_map {α β : Type*} (f : α → β) (l : List α) {p : α × β}
    (h : p ∈ l.zip (l.map f)) : p.2 = f p.1 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact ih h

@[blueprint "aux:csp-eq-map-of-zip"
  (statement := /-- If $a$ has the length of the list $(v_1,\dots,v_q)$ and $\sigma(v_i)=a_i$
    for every $i$, then $a=(\sigma(v_1),\dots,\sigma(v_q))$. -/)]
theorem eq_map_of_forall_mem_zip {α β : Type*} (f : α → β) (l : List α) :
    ∀ a : List β, a.length = l.length → (∀ p ∈ l.zip a, f p.1 = p.2) → a = l.map f := by
  induction l with
  | nil =>
    intro a ha _
    exact List.length_eq_zero_iff.1 ha
  | cons x l ih =>
    intro a ha h
    cases a with
    | nil => simp at ha
    | cons b a =>
      have h1 : f x = b := h (x, b) (by simp)
      have h2 := ih a (by simpa using ha) fun p hp => h p (by
        rw [List.zip_cons_cons]
        exact List.mem_cons_of_mem _ hp)
      rw [List.map_cons, h1, h2]

@[blueprint "aux:csp-constraint-eval"
  (statement := /-- The canonical CNF of a constraint is true under $\sigma$ iff the
    constraint is. -/)]
theorem Constraint.eval_toCNF (σ : Fin n → Bool) (c : Constraint n) :
    c.toCNF.eval σ = c.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
  constructor
  · /-- Step 1: if every clause is true, the local assignment $a=\sigma|_{\rm scope}$ is not
    excluded: otherwise the clause that excludes $a$ would be false under $\sigma$. -/
    intro h
    by_contra hf
    have hf' : c.pred (c.scope.map σ) = false := by simpa [Constraint.eval] using hf
    have hmem : c.excl (c.scope.map σ) ∈ c.toCNF :=
      List.mem_map_of_mem (List.mem_filter.2 ⟨mem_boolLists.2 (by simp), by simp [hf']⟩)
    obtain ⟨l, hl, hlσ⟩ := h _ hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    have hp2 := eq_of_mem_zip_map σ c.scope hp
    simp [hp2] at hlσ
  · /-- Step 2: if the constraint is true and $a$ falsifies the predicate, then $a$ differs
    from $\sigma$ at some variable of the scope, and the literal of this variable in the clause
    that excludes $a$ is true. -/
    intro h C hC
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hC
    obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
    have hlen : a.length = c.scope.length := mem_boolLists.1 ha1
    by_contra hno
    have hall : ∀ p ∈ c.scope.zip a, σ p.1 = p.2 := by
      intro p hp
      by_contra hne
      refine hno ⟨(p.1, !p.2), List.mem_map_of_mem (f := fun vb : Fin n × Bool => (vb.1, !vb.2))
        hp, ?_⟩
      cases hσ : σ p.1 <;> cases hp2 : p.2 <;> simp_all
    have heq := eq_map_of_forall_mem_zip σ c.scope a hlen hall
    rw [heq] at ha2
    have h' : c.pred (c.scope.map σ) = true := h
    simp [h'] at ha2

@[blueprint "lem:csp-cnf-eval"
  (statement := /-- \emph{The canonical CNF, semantics.} The canonical CNF of a constraint
    system $P$ is true under an assignment $\sigma$ iff $P$ is; in particular it is satisfiable
    iff $P$ is. -/)]
theorem CSP.eval_toCNF (σ : Fin n → Bool) (P : CSP n) : P.toCNF.eval σ = P.eval σ := by
  induction P with
  | nil => rfl
  | cons c P ih =>
    have e1 : CSP.toCNF (c :: P) = c.toCNF ++ CSP.toCNF P := rfl
    have e2 : CNF.eval σ (c.toCNF ++ CSP.toCNF P) =
        (c.toCNF.eval σ && (CSP.toCNF P).eval σ) := by
      simp [CNF.eval, List.all_append]
    have e3 : CSP.eval σ (c :: P) = (c.eval σ && CSP.eval σ P) := by
      simp [CSP.eval]
    rw [e1, e2, e3, ih, Constraint.eval_toCNF]

@[blueprint "aux:csp-cnf-sat"
  (statement := /-- The canonical CNF of a constraint system $P$ is satisfiable iff $P$
    is. -/)]
theorem CSP.toCNF_satisfiable_iff (P : CSP n) : P.toCNF.Satisfiable ↔ P.Satisfiable := by
  simp only [CNF.Satisfiable, CSP.Satisfiable, CSP.eval_toCNF]

/-- **Boolean constraint systems** (`cor:csp`). For every arity bound `k` there is `C` such
that the canonical CNF of every unsatisfiable constraint system `P` of arity at most `k` has a
PTK refutation of depth at most `4546` and size at most
`2^(C · M / log₂ log₂ (M+4)) (|P|+2)^C` (`M` incidences) and at most
`2^(C g_k(n)) (|P|+2)^C`. -/
@[blueprint "cor:csp"
  (statement := /-- \textbf{Boolean constraint systems.} For every arity bound $k\ge0$ there is
    $C\in\mathbb N$ such that for every unsatisfiable Boolean constraint system $P$ on $n$
    declared variables with constraints of arity at most $k$ given by arbitrary predicates,
    the canonical CNF of $P$ (one clause for each falsifying local assignment of each
    constraint) has a PTK refutation $\pi$ with $\mathrm{depth}(\pi)\le4546$,
    \[ |\pi|\le2^{C\,M/\log_2\log_2(M+4)}\,(|P|+2)^{C}\qquad\text{and}\qquad
       |\pi|\le2^{C\,g_k(n)}\,(|P|+2)^{C}, \]
    where $M$ is the number of variable-constraint incidences and $|P|=n+t+M$ ($t$ the number
    of constraints). No bound on the number of occurrences of a variable is assumed. (The
    canonical CNF has width at most $k$, at most $2^kM$ literal occurrences and encoding length
    at most $2^k|P|$; the strengthened main theorem.) -/)]
theorem mainTheorem_csp :
    ∀ k : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (P : CSP n), P.arity ≤ k → ¬ P.Satisfiable →
      ∃ π : PTK.Refutation P.toCNF, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * sparseExponent P.numIncidences) *
          ((P.encLength : ℝ) + 2) ^ C ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((P.encLength : ℝ) + 2) ^ C := by
  obtain ⟨C₀, C, h⟩ := mainTheorem_strong_depth
  intro k
  refine ⟨C₀ * 2 ^ k + (k + 1) * C₀ + (k + 1) * C k + C k, fun n P hk hP => ?_⟩
  /-- Step 1: the canonical CNF is unsatisfiable and has width at most $k$; the strengthened
  main theorem gives a refutation $\pi$ with both bounds, in terms of the canonical CNF. -/
  obtain ⟨π, hd, hs, hw⟩ := h n P.toCNF fun hsat => hP ((CSP.toCNF_satisfiable_iff P).1 hsat)
  have hs2 := hw k (CSP.width_toCNF_le hk)
  refine ⟨π, hd, ?_, ?_⟩
  all_goals
    obtain ⟨hlen, hnum⟩ := CSP.size_toCNF_le hk
    have hx : (2 : ℝ) ≤ (P.encLength : ℝ) + 2 := by
      linarith [(Nat.cast_nonneg P.encLength : (0 : ℝ) ≤ _)]
    have hx1 : (1 : ℝ) ≤ (P.encLength : ℝ) + 2 := by linarith
    /-- Step 2: $|F|+2\le2^k(|P|+2)\le(|P|+2)^{k+1}$ for the canonical CNF $F$. -/
    have hy : ((P.toCNF.encLength : ℝ) + 2) ≤ ((P.encLength : ℝ) + 2) ^ (k + 1) := by
      have h1 : P.toCNF.encLength + 2 ≤ 2 ^ k * (P.encLength + 2) := by
        have e1 : P.toCNF.encLength = n + P.toCNF.length + P.toCNF.numLits := rfl
        have e2 : P.encLength = n + P.length + P.numIncidences := rfl
        have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h3 : n + 2 ≤ 2 ^ k * (n + 2) := Nat.le_mul_of_pos_left _ h2
        rw [e1, e2]
        have h4 : 2 ^ k * (n + P.length + P.numIncidences + 2) =
            2 ^ k * (n + 2) + 2 ^ k * P.length + 2 ^ k * P.numIncidences := by ring
        omega
      have h2 : ((P.toCNF.encLength : ℝ) + 2) ≤ (2 : ℝ) ^ k * ((P.encLength : ℝ) + 2) := by
        exact_mod_cast h1
      exact h2.trans (two_pow_mul_le_pow hx k)
    have hy0 : (0 : ℝ) ≤ (P.toCNF.encLength : ℝ) + 2 := by positivity
  · /-- Step 3 (incidences): the canonical CNF has at most $2^kM$ literal occurrences. -/
    have he : sparseExponent P.toCNF.numLits ≤
        ((2 ^ k : ℕ) : ℝ) * sparseExponent P.numIncidences := sparseExponent_le_mul hnum
    have hA : (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent P.toCNF.numLits) ≤
        (2 : ℝ) ^ (((C₀ * 2 ^ k : ℕ) : ℝ) * sparseExponent P.numIncidences) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      calc (C₀ : ℝ) * sparseExponent P.toCNF.numLits
          ≤ (C₀ : ℝ) * (((2 ^ k : ℕ) : ℝ) * sparseExponent P.numIncidences) :=
            mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)
        _ = ((C₀ * 2 ^ k : ℕ) : ℝ) * sparseExponent P.numIncidences := by
            push_cast
            ring
    have hB : ((P.toCNF.encLength : ℝ) + 2) ^ C₀ ≤ ((P.encLength : ℝ) + 2) ^ ((k + 1) * C₀) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hy0 hy C₀
    exact hs.trans ((mul_le_mul hA hB (by positivity) (by positivity)).trans
      (mainBound_le (by omega) (by omega) (sparseExponent_nonneg _) hx1))
  · /-- Step 4 (variables): the bound of the width form. -/
    have hB : ((P.toCNF.encLength : ℝ) + 2) ^ C k ≤
        ((P.encLength : ℝ) + 2) ^ ((k + 1) * C k) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hy0 hy (C k)
    exact hs2.trans ((mul_le_mul_of_nonneg_left hB (by positivity)).trans
      (mainBound_le (by omega) (by omega) (g_nonneg k n) hx1))

end CSPSection

/-! ### Occurring variables -/

section Occurring

variable {n : ℕ}

/-- **The width form in the number of occurring variables.** For every `k` there is `C` such
that every unsatisfiable CNF `F` of width at most `k` has a PTK refutation of depth at most
`4544` and size at most `2^(C g_k(N)) (|F|+2)^C`, where `N` is the number of the variables that
occur in `F`. -/
@[blueprint "thm:main-width-occurring"
  (statement := /-- \textbf{Main theorem, width form, occurring variables.} For every $k\ge0$
    there is $C\in\mathbb N$ such that every unsatisfiable CNF $F$ of width at most $k$ on $n$
    declared variables has a PTK refutation $\pi$ with $\mathrm{depth}(\pi)\le4544$ and
    \[ |\pi|\le2^{C\,g_k(N)}\,(|F|+2)^{C}, \]
    where $N\le n$ is the number of the variables that occur in $F$. (Number the occurring
    variables, refute the compressed CNF, and rename the variables back.) -/)]
theorem mainTheorem_width_occurring :
    ∀ k : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (F : CNF n), F.width ≤ k → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4544 ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k F.numOccVars) *
          ((F.encLength : ℝ) + 2) ^ C := by
  intro k
  obtain ⟨C, hC⟩ := mainTheorem_width_depth k
  refine ⟨C, fun n F hw hF => ?_⟩
  /-- Step 1: the compression of $F$ to its $N$ occurring variables is unsatisfiable and has
  the clause lengths of $F$; the width form gives a refutation $\pi_0$ of it. -/
  obtain ⟨π₀, hd₀, hs₀⟩ := hC _ (compress F)
    (width_compress_le F ((CNF.width_le_iff F k).1 hw))
    fun h => hF (CNF.satisfiable_of_compress h)
  /-- Step 2: rename the variables back: a refutation of $F$ of the same depth and size. -/
  obtain ⟨π, hd, hs⟩ := PTK.Refutation.of_compress π₀
  refine ⟨π, hd.trans hd₀, (Nat.cast_le.2 hs).trans (hs₀.trans ?_)⟩
  /-- Step 3: the encoding length of the compression is at most $|F|$. -/
  have henc : ((compress F).encLength : ℝ) + 2 ≤ (F.encLength : ℝ) + 2 := by
    have h := CNF.encLength_compress_le F
    have h' : ((compress F).encLength : ℝ) ≤ (F.encLength : ℝ) := by exact_mod_cast h
    linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) henc C) (by positivity)

/-- **The strengthened main theorem with all bounds.** Every unsatisfiable CNF has one PTK
refutation of depth at most `4546` with the bound of the size form and, for every `k` that
bounds its width, the bounds of the width form in the number of declared variables and in the
number of occurring variables. -/
@[blueprint "thm:main-strong-occurring"
  (statement := /-- \textbf{Main theorem, strengthened, with occurring variables.} There are
    $C_0\in\mathbb N$ and a function $C\colon\mathbb N\to\mathbb N$ such that every
    unsatisfiable CNF $F$ on $n$ declared variables, with $m$ literal occurrences and $N$
    occurring variables, has one PTK refutation $\pi$ with $\mathrm{depth}(\pi)\le4546$,
    $|\pi|\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$, and for every $k$ such that $F$ has
    width at most $k$:
    \[ |\pi|\le2^{C(k)\,g_k(n)}\,(|F|+2)^{C(k)}\qquad\text{and}\qquad
       |\pi|\le2^{C(k)\,g_k(N)}\,(|F|+2)^{C(k)}. \] -/)]
theorem mainTheorem_strong_occurring :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k ∧
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k F.numOccVars) *
            ((F.encLength : ℝ) + 2) ^ C k := by
  obtain ⟨C₀, hA⟩ := mainTheorem_size_depth
  choose C₁ hB₁ using mainTheorem_width_depth
  choose C₂ hB₂ using mainTheorem_width_occurring
  refine ⟨C₀, fun k => C₁ k + C₂ k, fun n F hF => ?_⟩
  obtain ⟨πA, hdA, hsA⟩ := hA n F hF
  obtain ⟨π, hd, hmin⟩ := PTK.exists_min_refutation ⟨πA, hdA⟩
  have hx1 : (1 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  refine ⟨π, hd, le_trans (Nat.cast_le.2 (hmin πA hdA)) hsA, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨πB, hdB, hsB⟩ := hB₁ k n F hk hF
    exact (le_trans (Nat.cast_le.2 (hmin πB (hdB.trans (by norm_num)))) hsB).trans
      (mainBound_le (Nat.le_add_right _ _) (Nat.le_add_right _ _) (g_nonneg k n) hx1)
  · obtain ⟨πB, hdB, hsB⟩ := hB₂ k n F hk hF
    exact (le_trans (Nat.cast_le.2 (hmin πB (hdB.trans (by norm_num)))) hsB).trans
      (mainBound_le (Nat.le_add_left _ _) (Nat.le_add_left _ _) (g_nonneg k _) hx1)

end Occurring

/-! ## Linear size -/

@[blueprint "cor:linear"
  (statement := /-- \emph{Linear size.} There is an absolute constant $C_0$ such that for every
    $a\in\mathbb N$, every unsatisfiable CNF $F$ on $n$ declared variables with at most $a\,n$
    literal occurrences, of any width, has a PTK refutation of depth at most $4546$ and size at
    most $2^{C_0\,a\,n/\log_2\log_2(n+4)}\,(|F|+2)^{C_0}$. -/)]
theorem mainTheorem_linear :
    ∃ C₀ : ℕ, ∀ (a n : ℕ) (F : CNF n), F.numLits ≤ a * n → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * ((a : ℝ) * sparseExponent n)) *
            ((F.encLength : ℝ) + 2) ^ C₀ := by
  obtain ⟨C₀, h⟩ := mainTheorem_size_depth
  refine ⟨C₀, fun a n F ha hF => ?_⟩
  obtain ⟨π, hd, hs⟩ := h n F hF
  refine ⟨π, hd, hs.trans ?_⟩
  /-- Step: $m/\log_2\log_2(m+4)\le a\,n/\log_2\log_2(n+4)$ for $m\le an$, and the power of
  two is monotone in the exponent. -/
  have hx : (0 : ℝ) ≤ ((F.encLength : ℝ) + 2) ^ C₀ := by positivity
  refine mul_le_mul_of_nonneg_right ?_ hx
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (sparseExponent_le_mul ha) (Nat.cast_nonneg C₀))

end TC0SubExp
