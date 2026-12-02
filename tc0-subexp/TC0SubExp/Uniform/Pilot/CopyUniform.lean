import TC0SubExp.Uniform.Pilot.Erase

/-!
# The copy reduction as one function on erased data (stage U1a, part C)

The generator of the copy reduction of the pilot, `PTK.ofCopy.gen G π`, takes a CNF `G` on `n`
variables and lines over the variables `Fin G.numLits`: both the type of its second argument
and the type of its value depend on the input. This file gives the **erased generator**

`PTK.ofCopyN : RawCNF → Derivation ℕ → Derivation ℕ`,

one function between fixed types, with

* the **naturality theorem** `PTK.ofCopy.gen_erase`: the erasure of the value of the typed
  generator is the value of the erased generator on the erased data;
* the typed specification `PTK.RealizesVia.of_copy` and the form for refutations
  `PTK.ofCopyN_spec`: on the erasure of a refutation of `G.copy` the erased generator returns
  the erasure of a refutation of `G`, with the bounds of the library; `PTK.Refutation.of_copy`
  is recovered from it;
* the untyped specification `PTK.Realizes.of_copyN`, proved directly over the variables `ℕ`
  from the erased hypotheses, without the typed generator and without any naturality lemma
  (the second design; see the notes of the part).

* a generator as a hypothesis: `BoundedOccGen` (the generator form of `BoundedOccRefutable`,
  one function on erased data) and `BoundedOccGen.of_copy` (the occurrence reduction
  `exists_refutation_of_boundedOcc` as a composition of erased generators).

The certificate of `ofCopyN` is in `CopyUniformCert.lean`.

## The erased data

* `RawCNF = List (List (ℕ × Bool))`: a CNF with numbers as variables; `CNF.erase`.
* `RawCNF.numLits`, `RawCNF.occVar`: the number of literal occurrences and the variable of the
  `p`-th occurrence (`0` beyond the last occurrence).
* `pathLinksN m f`: the links of a map `f : ℕ → ℕ` among the numbers below `m`, the list twin
  of `CNF.pathLinks` (`pathLinksN_eq_map`: it is the list of the values of the typed links, in
  the same order).
-/

namespace TC0SubExp

open Formula

/-! ### Raw CNFs -/

/-- A CNF with numbers as variables. -/
@[blueprint "uni:raw-cnf"
  (statement := /-- A \emph{raw CNF} is a list of lists of pairs $(v,b)$ of a number $v$ (the
    variable) and a sign $b$. The \emph{erasure} of a CNF on $n$ variables is the raw CNF with
    the same literals. -/)]
abbrev RawCNF : Type := List (List (ℕ × Bool))

/-- The erasure of a CNF: the same literals with numbers as variables. -/
def CNF.erase {n : ℕ} (G : CNF n) : RawCNF := G.map fun C => C.map fun l => (l.1.val, l.2)

/-- The number of literal occurrences of a raw CNF. -/
def RawCNF.numLits (G : RawCNF) : ℕ := G.flatten.length

/-- The variable of the `p`-th literal occurrence of a raw CNF (`0` if there is none). -/
@[blueprint "uni:raw-occ-var"
  (statement := /-- For a raw CNF $G$ and a number $p$: the variable of the $p$-th literal
    occurrence of $G$, in the order of the clauses ($0$ if $G$ has at most $p$ occurrences).
    On the erasure of a CNF it is the value of $\mathrm{var}_G$. -/)]
def RawCNF.occVar (G : RawCNF) (p : ℕ) : ℕ := (G.flatten.getD p (0, false)).1

section Erase

variable {n : ℕ}

theorem CNF.flatten_erase (G : CNF n) :
    G.erase.flatten = G.flatten.map fun l => (l.1.val, l.2) := by
  rw [CNF.erase, List.map_flatten]

@[simp] theorem CNF.numLits_erase (G : CNF n) : G.erase.numLits = G.numLits := by
  rw [RawCNF.numLits, CNF.flatten_erase, List.length_map, List.length_flatten]
  rfl

/-- The variable of an occurrence, on the erasure of a CNF. -/
theorem CNF.occVar_erase (G : CNF n) (p : Fin G.numLits) :
    G.erase.occVar p.val = (G.occVar p).val := by
  have hp : p.val < G.flatten.length := by
    rw [List.length_flatten]
    exact p.2
  have hp' : p.val < (G.flatten.map fun l => (l.1.val, l.2)).length := by
    rw [List.length_map]
    exact hp
  rw [RawCNF.occVar, CNF.flatten_erase, List.getD_eq_getElem _ _ hp', List.getElem_map]
  rfl

end Erase

/-! ### The links of a map on numbers -/

/-- The test of a link `(p, q)` of a map `f` on numbers: `p < q`, `f p = f q`, and no `r`
strictly between them has `f r = f p`. -/
def linkTestN (f : ℕ → ℕ) (pq : ℕ × ℕ) : Bool :=
  decide (pq.1 < pq.2) && (decide (f pq.1 = f pq.2) &&
    decide (((List.range pq.2).filter fun r =>
      decide (pq.1 < r) && decide (f r = f pq.1)).length < 1))

/-- The links of a map `f` on numbers among `0, …, m - 1`, in lexicographic order. -/
@[blueprint "uni:path-links-n"
  (statement := /-- For $m\in\mathbb N$ and $f\colon\mathbb N\to\mathbb N$: the list of the
    pairs $(p,q)$ with $p<q<m$, $f(p)=f(q)$ and $f(r)\ne f(p)$ for $p<r<q$, in lexicographic
    order. If $f$ extends a map $\{0,\dots,m-1\}\to\{0,\dots,n-1\}$, these are the links of
    that map. -/)]
def pathLinksN (m : ℕ) (f : ℕ → ℕ) : List (ℕ × ℕ) :=
  ((List.range m).flatMap fun p => (List.range m).map fun q => (p, q)).filter (linkTestN f)

section Links

variable {m n : ℕ}

theorem linkTestN_val (f : Fin m → Fin n) (f' : ℕ → ℕ) (hf : ∀ p : Fin m, f' p.val = (f p).val)
    (pq : Fin m × Fin m) :
    linkTestN f' (pq.1.val, pq.2.val) = decide (pq.1 < pq.2 ∧ f pq.1 = f pq.2 ∧
      ∀ r : Fin m, pq.1 < r → r < pq.2 → f r ≠ f pq.1) := by
  obtain ⟨p, q⟩ := pq
  have hval : ∀ a b : Fin m, f' a.val = f' b.val ↔ f a = f b := fun a b => by
    rw [hf, hf, Fin.val_inj]
  rw [Bool.eq_iff_iff]
  simp only [linkTestN, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_one_iff,
    List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range, not_and, hval,
    Fin.lt_def]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h r hpr hrq => ?_,
    fun h r hrq hpr => ?_⟩
  · exact fun e => h r.val hrq hpr ((hval r p).2 e)
  · have hrm : r < m := hrq.trans q.2
    exact fun e => h ⟨r, hrm⟩ hpr hrq ((hval ⟨r, hrm⟩ p).1 e)

/-- The list twin of `CNF.pathLinks`: the links of a map on numbers that extends `f` are the
values of the links of `f`, in the same order. -/
@[blueprint "uni:path-links-n-eq"
  (statement := /-- Let $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$ and
    $f'\colon\mathbb N\to\mathbb N$ with $f'(p)=f(p)$ for $p<m$. Then the list of the links of
    $f'$ below $m$ is the list of the links of $f$, read as pairs of numbers. -/)]
theorem pathLinksN_eq_map (f : Fin m → Fin n) (f' : ℕ → ℕ)
    (hf : ∀ p : Fin m, f' p.val = (f p).val) :
    pathLinksN m f' = (CNF.pathLinks f).map fun pq => (pq.1.val, pq.2.val) := by
  have hl : ((List.range m).flatMap fun p => (List.range m).map fun q => (p, q)) =
      (List.finRange m ×ˢ List.finRange m).map fun pq => (pq.1.val, pq.2.val) := by
    rw [← List.map_coe_finRange_eq_range]
    simp only [SProd.sprod, List.product, List.map_flatMap, List.flatMap_map, List.map_map,
      Function.comp_def]
  rw [pathLinksN, hl, List.filter_map, CNF.pathLinks]
  exact congrArg _ (List.filter_congr fun pq _ => linkTestN_val f f' hf pq)

theorem length_pathLinksN (f : Fin m → Fin n) (f' : ℕ → ℕ)
    (hf : ∀ p : Fin m, f' p.val = (f p).val) :
    (pathLinksN m f').length = (CNF.pathLinks f).length := by
  rw [pathLinksN_eq_map f f' hf, List.length_map]

end Links

namespace PTK

/-! ### The erased generators -/

/-- The erased generator of the identification of variables: the generator of the pilot with
numbers as variables and the list twin of the links. -/
@[blueprint "uni:of-equate-n"
  (statement := /-- The \emph{erased generator of the identification of variables}, for
    $m\in\mathbb N$, $f\colon\mathbb N\to\mathbb N$ and a list of lines $\pi$ with numbers as
    variables: for every link $(p,q)$ of $f$ below $m$ such that
    $\Rightarrow\neg x_{f(p)},x_{f(p)}$ is a line of $\pi[f]$, the two lines
    $x_{f(p)}\Rightarrow x_{f(p)}$ and $\Rightarrow\neg x_{f(p)},x_{f(p)}$; then the lines of
    $\pi[f]$. -/)]
def ofEquateN (m : ℕ) (f : ℕ → ℕ) (π : Derivation ℕ) : Derivation ℕ :=
  dischargeList.gen (pathLinksN m f) (fun pq => [] ⟹ [neg (var (f pq.1)), var (f pq.1)])
    (fun pq => negAxRight.gen (var (f pq.1))) (rename.gen f π)

/-- The erased generator of the copy reduction: one function of a raw CNF and of lines with
numbers as variables. -/
@[blueprint "uni:of-copy-n"
  (statement := /-- The \emph{erased generator of the copy reduction}: for a raw CNF $G$ with
    $m$ literal occurrences and a list of lines $\pi$ with numbers as variables, the erased
    generator of the identification of variables on $m$, the map $p\mapsto$ (variable of the
    $p$-th occurrence of $G$) and $\pi$. -/)]
def ofCopyN (G : RawCNF) (π : Derivation ℕ) : Derivation ℕ := ofEquateN G.numLits G.occVar π

section Naturality

variable {m n : ℕ}

/-- **Naturality of the generator of the identification of variables.** -/
@[blueprint "uni:of-equate-gen-erase"
  (statement := /-- Let $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$ and
    $f'\colon\mathbb N\to\mathbb N$ with $f'(p)=f(p)$ for $p<m$. For every list of lines $\pi$
    over $x_0,\dots,x_{m-1}$, the erasure of the value of the generator of the identification
    of variables on $f$ and $\pi$ is the value of the erased generator on $m$, $f'$ and the
    erasure of $\pi$. -/)]
theorem ofEquate.gen_erase (f : Fin m → Fin n) (f' : ℕ → ℕ)
    (hf : ∀ p : Fin m, f' p.val = (f p).val) (π : Derivation (Fin m)) :
    Derivation.erase (ofEquate.gen f π) = ofEquateN m f' (Derivation.erase π) := by
  have e1 : ∀ pq : Fin m × Fin m,
      ([] ⟹ [neg (var (f pq.1)), var (f pq.1)] : Sequent (Fin n)).ren Fin.val =
        ([] ⟹ [neg (var (f' pq.1.val)), var (f' pq.1.val)]) := fun pq => by simp [hf]
  have e2 : ∀ pq : Fin m × Fin m, Derivation.ren Fin.val (negAxRight.gen (var (f pq.1))) =
      negAxRight.gen (var (f' pq.1.val)) := fun pq => by rw [negAxRight.gen_ren]; simp [hf]
  have e3 : Derivation.ren Fin.val (rename.gen f π) =
      rename.gen f' (Derivation.ren Fin.val π) := by
    rw [rename.gen_ren, rename.gen_eq_ren, Derivation.ren_ren]
    simp only [hf]
  rw [ofEquate.gen_eq, Derivation.erase, dischargeList.gen_ren _ Fin.val_injective, ofEquateN,
    pathLinksN_eq_map f f' hf, dischargeList.gen_map]
  simp only [e1, e2, e3]

/-- **Naturality of the generator of the copy reduction**: the erasure of its value is the
value of the erased generator on the erased CNF and the erased lines. -/
@[blueprint "uni:of-copy-gen-erase"
  (statement := /-- \emph{The copy reduction is one function on erased data.} For every CNF $G$
    and every list of lines $\pi$ over the copy variables of $G$, the erasure of the value of
    the generator of the copy reduction on $G$ and $\pi$ is the value of the erased generator
    on the erasure of $G$ and the erasure of $\pi$. -/)]
theorem ofCopy.gen_erase (G : CNF n) (π : Derivation (Fin G.numLits)) :
    Derivation.erase (ofCopy.gen G π) = ofCopyN G.erase (Derivation.erase π) := by
  rw [ofCopy.gen_eq, ofCopyN, CNF.numLits_erase]
  exact ofEquate.gen_erase G.occVar G.erase.occVar (CNF.occVar_erase G) π

end Naturality

/-! ### The typed specification of the erased generator -/

section Typed

variable {n : ℕ}

/-- The copy reduction on erased data, typed specification (`Realizes.of_copy` through the
naturality theorem). -/
@[blueprint "uni:realizes-via-of-copy"
  (statement := /-- \emph{Copy reduction on erased data.} Let $G$ be a CNF with $L$ links. If a
    list of lines $\rho$ with numbers as variables is the erasure of a realizer of
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_{G^{\mathrm{cp}}}}\ \Rightarrow$, then the value of the
    erased generator of the copy reduction on the erasure of $G$ and $\rho$ is the erasure of a
    realizer of $\mathsf{PTK}[d,\ s+7L]\vdash_{\mathcal H_G}\ \Rightarrow$. -/)]
theorem RealizesVia.of_copy {G : CNF n} {ρ : Derivation ℕ} {d s : ℕ}
    (h : RealizesVia Fin.val ρ G.copy.hyps d s Sequent.empty) :
    RealizesVia Fin.val (ofCopyN G.erase ρ) G.hyps d
      (s + 7 * (CNF.pathLinks G.occVar).length) Sequent.empty := by
  obtain ⟨π, rfl, hπ⟩ := h
  exact ⟨ofCopy.gen G π, ofCopy.gen_erase G π, hπ.of_copy⟩

/-- The lines of `Refutation.ofCopy`, erased. -/
theorem Refutation.erase_ofCopy_lines {G : CNF n} (π : Refutation G.copy) :
    Derivation.erase π.ofCopy.lines = ofCopyN G.erase (Derivation.erase π.lines) :=
  ofCopy.gen_erase G π.lines

/-- **The copy reduction, uniform in the formula**: on the erasure of a refutation of `G.copy`
the erased generator returns the erasure of a refutation of `G`, with the bounds of
`PTK.Refutation.of_copy`. -/
@[blueprint "uni:of-copy-n-spec"
  (statement := /-- \emph{Copy reduction, uniform in the formula.} For every CNF $G$ with $m$
    literal occurrences and $L$ links and every PTK refutation $\pi$ of $G^{\mathrm{cp}}$ there
    is a PTK refutation $\pi'$ of $G$ whose erasure is the value of the erased generator of the
    copy reduction on the erasure of $G$ and the erasure of $\pi$, with
    $\mathrm{dp}(\pi')\le\mathrm{dp}(\pi)$ and $|\pi'|\le|\pi|+7L\le|\pi|+7m$. -/)]
theorem ofCopyN_spec {G : CNF n} (π : Refutation G.copy) :
    ∃ π' : Refutation G,
      Derivation.erase π'.lines = ofCopyN G.erase (Derivation.erase π.lines) ∧
      π'.depth ≤ π.depth ∧ π'.size ≤ π.size + 7 * (CNF.pathLinks G.occVar).length ∧
      π'.size ≤ π.size + 7 * G.numLits :=
  ⟨π.ofCopy, π.erase_ofCopy_lines, π.ofCopy_bounds⟩

/-- `PTK.Refutation.of_copy` from the specification of the erased generator. -/
example : type_of% @Refutation.of_copy := fun π =>
  let ⟨π', _, h⟩ := ofCopyN_spec π
  ⟨π', h⟩

/-- The depth and the size of the value of the erased generator, without reference to a typed
refutation. -/
theorem ofCopyN_bounds {G : CNF n} (π : Refutation G.copy) :
    Derivation.depth (ofCopyN G.erase (Derivation.erase π.lines)) ≤ π.depth ∧
      Derivation.size (ofCopyN G.erase (Derivation.erase π.lines)) ≤ π.size + 7 * G.numLits := by
  obtain ⟨π', e, hd, -, hs⟩ := ofCopyN_spec π
  rw [← e, Derivation.depth_ren, Derivation.size_ren]
  exact ⟨hd, hs⟩

end Typed

/-! ### The untyped specification, proved over the variables `ℕ` -/

section Untyped

variable {m n : ℕ}

/-- The hypotheses of `R.equate f`, renamed along `f`: clause sequents of `CNF.rename f R`, or
the sequents `⟹ ¬x, x` of the links (Step 1 of the proof of `PTK.Derives.of_equate`, as a
statement about sets of sequents). -/
theorem ren_hyps_equate_subset (R : CNF m) (f : Fin m → Fin n) :
    Sequent.ren f '' (R.equate f).hyps ⊆ (CNF.rename f R).hyps ∪
      {P | P ∈ (CNF.pathLinks f).map fun pq => [] ⟹ [neg (var (f pq.1)), var (f pq.1)]} := by
  rintro _ ⟨H, hH, rfl⟩
  obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hH
  rw [Sequent.ren_eq_subst, Clause.toSequent_subst_var]
  rcases List.mem_append.1 hC with hC | hC
  · exact Or.inl (CNF.mem_hyps_iff.2 ⟨_, List.mem_map_of_mem hC, rfl⟩)
  · obtain ⟨⟨p, q⟩, hpq, hCpq⟩ := List.mem_flatMap.1 hC
    have hf := (CNF.mem_pathLinks.1 hpq).2.1
    refine Or.inr (List.mem_map.2 ⟨(p, q), hpq, ?_⟩)
    rcases List.mem_cons.1 hCpq with rfl | hCpq
    · simp [Clause.toSequent, ofClause, ofLit, hf]
    · rw [List.mem_singleton.1 hCpq]
      simp [Clause.toSequent, ofClause, ofLit, hf]

/-- The identification of variables over the variables `ℕ`: the erased generator maps a
derivation from the erased hypotheses of `R.equate f` to a derivation from the erased
hypotheses of `CNF.rename f R`. The proof is the proof of `PTK.Derives.of_equate` with the
packs of the pilot at the variable type `ℕ`; no typed generator and no naturality lemma is
used. -/
@[blueprint "uni:realizes-of-equate-n"
  (statement := /-- \emph{Identification of variables, over numbers as variables.} Let $R$ be a
    CNF on $m$ variables, $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$ and
    $f'\colon\mathbb N\to\mathbb N$ with $f'(p)=f(p)$ for $p<m$. If $\rho$, a list of lines with
    numbers as variables, realizes $\mathsf{PTK}[d,s]$ of the empty sequent from the erasure of
    $\mathcal H_{R^{=f}}$, then the erased generator on $m$, $f'$ and $\rho$ realizes
    $\mathsf{PTK}[d,\ s+7L]$ of the empty sequent from the erasure of $\mathcal H_{R[f]}$. -/)]
theorem Realizes.of_equateN {R : CNF m} {f : Fin m → Fin n} {f' : ℕ → ℕ}
    (hf : ∀ p : Fin m, f' p.val = (f p).val) {ρ : Derivation ℕ} {d s : ℕ}
    (h : Realizes ρ (Sequent.erase '' (R.equate f).hyps) d s Sequent.empty) :
    Realizes (ofEquateN m f' ρ) (Sequent.erase '' (CNF.rename f R).hyps) d
      (s + 7 * (pathLinksN m f').length) Sequent.empty := by
  /-- Step 1: rename along $f'$. A hypothesis is the erasure of $S$ for a clause sequent $S$ of
  $R^{=f}$, and $S[\iota][f']=S[f][\iota]$ for the inclusion $\iota$ of the variables in the
  numbers. -/
  have h1 : Realizes (rename.gen f' ρ) (Sequent.erase '' (CNF.rename f R).hyps ∪
      {P | P ∈ (pathLinksN m f').map
        fun pq => [] ⟹ [neg (var (f' pq.1)), var (f' pq.1)]}) d s Sequent.empty := by
    refine (h.rename f').mono_hyps ?_
    rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    have key : Sequent.subst (fun v => var (f' v)) S.erase = (S.ren f).erase := by
      rw [← Sequent.ren_eq_subst, Sequent.erase, Sequent.erase, Sequent.ren_ren,
        Sequent.ren_ren]
      simp only [hf]
    rw [key]
    rcases ren_hyps_equate_subset R f ⟨S, hS, rfl⟩ with hS' | hS'
    · exact Or.inl ⟨_, hS', rfl⟩
    · obtain ⟨pq, hpq, e⟩ := List.mem_map.1 hS'
      refine Or.inr ?_
      rw [← e, pathLinksN_eq_map f f' hf]
      exact List.mem_map.2 ⟨(pq.1.val, pq.2.val), List.mem_map_of_mem hpq, by simp [hf]⟩
  /-- Step 2: $\Rightarrow\neg x_v,x_v$ has a derivation of its own depth and size $7$. -/
  have h2 : ∀ pq ∈ pathLinksN m f', Realizes (negAxRight.gen (var (f' pq.1)))
      (Sequent.erase '' (CNF.rename f R).hyps)
      ([] ⟹ [neg (var (f' pq.1)), var (f' pq.1)]).depth 7
      ([] ⟹ [neg (var (f' pq.1)), var (f' pq.1)]) := by
    intro pq _
    exact (Realizes.neg_ax_right (var (f' pq.1))).mono_bounds (by simp) (by simp)
  /-- Step 3: discharge these hypotheses. -/
  have hsum : ((pathLinksN m f').map fun _ => 7).sum = 7 * (pathLinksN m f').length := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  refine (Realizes.discharge_list _ h2 h1).mono_bounds le_rfl ?_
  rw [hsum, Nat.add_comm]

/-- **The copy reduction over the variables `ℕ`** (untyped specification of the erased
generator). -/
@[blueprint "uni:realizes-of-copy-n"
  (statement := /-- \emph{Copy reduction, over numbers as variables.} Let $G$ be a CNF with $L$
    links. If $\rho$, a list of lines with numbers as variables, realizes $\mathsf{PTK}[d,s]$
    of the empty sequent from the erasure of $\mathcal H_{G^{\mathrm{cp}}}$, then the erased
    generator of the copy reduction on the erasure of $G$ and $\rho$ realizes
    $\mathsf{PTK}[d,\ s+7L]$ of the empty sequent from the erasure of $\mathcal H_G$. -/)]
theorem Realizes.of_copyN {G : CNF n} {ρ : Derivation ℕ} {d s : ℕ}
    (h : Realizes ρ (Sequent.erase '' G.copy.hyps) d s Sequent.empty) :
    Realizes (ofCopyN G.erase ρ) (Sequent.erase '' G.hyps) d
      (s + 7 * (CNF.pathLinks G.occVar).length) Sequent.empty := by
  have h' := Realizes.of_equateN (R := G.relabel) (f := G.occVar) (CNF.occVar_erase G) h
  rw [CNF.rename_relabel, length_pathLinksN G.occVar _ (CNF.occVar_erase G)] at h'
  rw [ofCopyN, CNF.numLits_erase]
  exact h'

/-- From the untyped specification back to a refutation of `G` (for `0 < n`): the value of the
erased generator, with its variables clamped to `n - 1`, is the erasure of a refutation of `G`
within the bounds. -/
theorem ofCopyN_clamp_spec {G : CNF n} (hn : 0 < n) {ρ : Derivation ℕ} {d s : ℕ}
    (h : Realizes ρ (Sequent.erase '' G.copy.hyps) d s Sequent.empty) :
    ∃ π' : Refutation G,
      Derivation.erase π'.lines = Derivation.ren (clampNat n) (ofCopyN G.erase ρ) ∧
      π'.depth ≤ d ∧ π'.size ≤ s + 7 * (CNF.pathLinks G.occVar).length := by
  obtain ⟨π', e, hπ'⟩ := (Realizes.of_copyN h).realizesVia_clamp hn (S := Sequent.empty)
  exact ⟨⟨π', hπ'.1, hπ'.2.1⟩, e, hπ'.2.2.1, hπ'.2.2.2⟩

end Untyped

end PTK

/-! ### A generator as a hypothesis: the occurrence reduction on erased data -/

section GeneratorParameter

variable {n : ℕ}

/-- The generator form of `BoundedOccRefutable`: one function of the number of variables and of
a raw CNF that returns, on the erasure of every unsatisfiable CNF of width at most `w` and
occurrence number at most `Δ`, the erasure of a refutation within the bounds. The function is
between fixed types, so it can carry a certificate. -/
@[blueprint "uni:bounded-occ-gen"
  (statement := /-- For $w,\Delta,D\in\mathbb N$, $S\colon\mathbb N\times\mathbb N\to
    \mathbb R$ and a function $\mathrm{gen}$ from a number and a raw CNF to lists of lines with
    numbers as variables, $\mathrm{SparseGen}(w,\Delta,D,S,\mathrm{gen})$ is the statement:
    for every unsatisfiable CNF $H$ on $m$ declared variables of width at most $w$ and
    occurrence number at most $\Delta$, the list $\mathrm{gen}(m,\text{erasure of }H)$ is the
    erasure of a PTK refutation of $H$ of depth at most $D$ and size at most $S(m,|H|)$. It
    implies $\mathrm{Sparse}(w,\Delta,D,S)$. -/)]
def BoundedOccGen (w Δ D : ℕ) (S : ℕ → ℕ → ℝ) (gen : ℕ → RawCNF → PTK.Derivation ℕ) : Prop :=
  ∀ (m : ℕ) (H : CNF m), H.width ≤ w → H.maxOcc ≤ Δ → ¬ H.Satisfiable →
    ∃ π : PTK.Refutation H, PTK.Derivation.erase π.lines = gen m H.erase ∧ π.depth ≤ D ∧
      (π.size : ℝ) ≤ S m H.encLength

/-- The generator form implies the existence form of the library. -/
theorem BoundedOccGen.boundedOccRefutable {w Δ D : ℕ} {S : ℕ → ℕ → ℝ}
    {gen : ℕ → RawCNF → PTK.Derivation ℕ} (h : BoundedOccGen w Δ D S gen) :
    BoundedOccRefutable w Δ D S := fun m H h1 h2 h3 =>
  let ⟨π, _, hπ⟩ := h m H h1 h2 h3
  ⟨π, hπ⟩

/-- **The occurrence reduction with a generator as hypothesis**
(`exists_refutation_of_boundedOcc` on erased data): the refutation of `G` is the erasure-level
composition of the erased generator of the copy reduction with the given generator, applied to
the erasure of `G.copy`. -/
@[blueprint "uni:bounded-occ-gen-of-copy"
  (statement := /-- \emph{Occurrence reduction, as a composition of generators.} Let
    $w\ge\max(k,2)$, $\Delta\ge5$ and assume $\mathrm{SparseGen}(w,\Delta,D,S,\mathrm{gen})$.
    For every unsatisfiable CNF $G$ of width at most $k$ with $m$ literal occurrences, the value
    of the erased generator of the copy reduction on the erasure of $G$ and on
    $\mathrm{gen}(m,\text{erasure of }G^{\mathrm{cp}})$ is the erasure of a PTK refutation of
    $G$ of depth at most $D$ and size at most $S(m,|G^{\mathrm{cp}}|)+7m$. -/)]
theorem BoundedOccGen.of_copy {k w Δ D : ℕ} {S : ℕ → ℕ → ℝ}
    {gen : ℕ → RawCNF → PTK.Derivation ℕ} (hS : BoundedOccGen w Δ D S gen) (hw : max k 2 ≤ w)
    (hΔ : 5 ≤ Δ) (G : CNF n) (hk : G.width ≤ k) (hG : ¬ G.Satisfiable) :
    ∃ π : PTK.Refutation G,
      PTK.Derivation.erase π.lines = PTK.ofCopyN G.erase (gen G.numLits G.copy.erase) ∧
      π.depth ≤ D ∧ (π.size : ℝ) ≤ S G.numLits G.copy.encLength + 7 * (G.numLits : ℝ) := by
  obtain ⟨π₀, e₀, hd₀, hs₀⟩ := hS G.numLits G.copy
    ((CNF.width_copy_le G).trans ((max_le_max_right 2 hk).trans hw))
    ((CNF.maxOcc_copy_le G).trans hΔ) (fun h => hG ((CNF.copy_satisfiable_iff G).1 h))
  obtain ⟨π, e, hd, -, hs⟩ := PTK.ofCopyN_spec π₀
  refine ⟨π, by rw [e, e₀], hd.trans hd₀, ?_⟩
  have hs' : (π.size : ℝ) ≤ (π₀.size : ℝ) + 7 * (G.numLits : ℝ) := by exact_mod_cast hs
  linarith

end GeneratorParameter

end TC0SubExp
