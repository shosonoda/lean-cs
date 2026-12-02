import TC0SubExp.Main.CopyReduction
import TC0SubExp.Uniform.Pilot.Compose

/-!
# The occurrence-copy reduction as a generator (pilot U0 of the uniformity theorem, part P4)

The refutation transfer of the copy reduction
(`PTK.Refutation.of_copy` of `Main/CopyReduction.lean`) is ported to realizers, together with
the three theorems it is assembled from.

| library theorem | here | generator |
| --- | --- | --- |
| `PTK.Derives.subst` | `Realizes.subst` (primitive) | `genSubst θ π = π.map (Sequent.subst θ)` |
| `PTK.Derives.rename` | `rename.pack` | `genSubst (fun v => var (f v)) π` |
| `PTK.Derives.discharge_list` | `dischargeList.pack` | `(l.filter (f · ∈ π)).flatMap σ ++ π` |
| `PTK.Derives.of_equate` | `ofEquate.pack` | see `ofEquate.gen_eq` |
| `PTK.Refutation.of_copy` | `ofCopy.pack`, `Refutation.ofCopy` | `ofEquate.gen G.occVar π` |

The generator of the reduction is: the renaming `p ↦ G.occVar p` applied to every line of the
given refutation of `G.copy`, preceded by the two-line derivations of the sequents
`⟹ ¬x_v, x_v` that the equality clauses become, for those links whose sequent is a line of the
renamed refutation (`ofEquate.gen_eq`, by `rfl`).

The library statements are recovered as `example`s. `PTK.Refutation.ofCopy` is the refutation
as data: its list of lines is the value of the generator, by `rfl`.

## Deviations from the library proofs

* `discharge_list` selects the hypotheses that occur in the derivation; the library does this
  with `classical`. The pack has `[DecidableEq (Sequent V)]`, and the family of hypotheses is an
  index list with a function into sequents and a function into derivations (decision D6 of P1).
* The generators are functions of the map of variables and of the lines only: the CNF does not
  enter (`ofEquate.pack` quantifies over `R` inside the subtype).
-/

namespace TC0SubExp

universe u v

open Formula

namespace PTK

/-! ### Substitution -/

section Subst

variable {V : Type u} {W : Type v} {hyps : Set (Sequent V)} {π : Derivation V} {S : Sequent V}

/-- Generator of the substitution theorem: the substitution is applied to every line. -/
@[blueprint "uni:gen-subst"
  (statement := /-- The generator of the substitution theorem, for a substitution
    $\theta\colon V\to\mathrm{Formula}(W)$ and a list of lines $\pi$ over $V$: the list
    $\pi\theta$ of the lines $S\theta$, $S\in\pi$. -/)]
def genSubst (θ : V → Formula W) (π : Derivation V) : Derivation W := π.map (Sequent.subst θ)

/-- The substitution theorem (`PTK.Derives.subst`): the generator applies the substitution to
every line. -/
@[blueprint "uni:realizes-subst"
  (statement := /-- Let $|\theta(v)|\le M$ and $\mathrm{dp}(\theta(v))\le e$ for every variable
    $v$, $M\ge1$. If $\pi$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$, then $\pi\theta$
    realizes $\mathsf{PTK}[d+e,\ s\cdot M]\vdash_{\mathcal H\theta}S\theta$. -/)]
theorem Realizes.subst {θ : V → Formula W} {M e d s : ℕ} (hM : ∀ v, (θ v).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ v, (θ v).depth ≤ e) (h : Realizes π hyps d s S) :
    Realizes (genSubst θ π) (Sequent.subst θ '' hyps) (d + e) (s * M) (S.subst θ) := by
  obtain ⟨hπ, hlast, hd, hs⟩ := h
  refine ⟨hπ.subst θ, ?_, ?_, ?_⟩
  · rw [genSubst, List.getLast?_map, hlast]
    rfl
  · exact (Derivation.depth_map_subst_le he π).trans (Nat.add_le_add_right hd e)
  · exact (Derivation.size_map_subst_le hM h1 π).trans (Nat.mul_le_mul_right M hs)

example : type_of% @Derives.subst.{u, v} := fun hM h1 he h => by
  obtain ⟨π, hπ⟩ := h.exists_realizes
  exact (hπ.subst hM h1 he).derives

/-- Pack of `PTK.Derives.rename`. -/
def rename.pack (f : V → W) (π : Derivation V) :
    {ρ : Derivation W // ∀ {hyps : Set (Sequent V)} {S : Sequent V} {d s : ℕ},
      Realizes π hyps d s S →
      Realizes ρ (Sequent.subst (fun v => var (f v)) '' hyps) d s (S.subst fun v => var (f v))} :=
  ⟨_, fun {hyps S d s} h => by
    have := h.subst (θ := fun v => var (f v)) (M := 1) (e := 0) (fun v => by simp) le_rfl
      (fun v => by simp)
    simpa using this⟩

/-- The generator of `rename.pack`. -/
def rename.gen (f : V → W) (π : Derivation V) : Derivation W := (rename.pack f π).1

theorem Realizes.rename {d s : ℕ} (f : V → W) (h : Realizes π hyps d s S) :
    Realizes (rename.gen f π) (Sequent.subst (fun v => var (f v)) '' hyps) d s
      (S.subst fun v => var (f v)) :=
  (rename.pack f π).2 h

example : type_of% @Derives.rename.{u, v} := fun f h => by
  obtain ⟨π, hπ⟩ := h.exists_realizes
  exact (hπ.rename f).derives

/-- The generator of a renaming applies the renaming to every line. -/
theorem rename.gen_eq (f : V → W) (π : Derivation V) :
    rename.gen f π = π.map (Sequent.subst fun v => var (f v)) := rfl

end Subst

/-! ### Discharging derivable hypotheses -/

section Discharge

variable {V : Type u} {hyps : Set (Sequent V)} {π : Derivation V} {S : Sequent V} {d s : ℕ}

/-- Pack of `PTK.Derives.discharge_list`, for a family of hypotheses given by an index list
`l`, the sequents `f i` and their derivations `σ i`. -/
def dischargeList.pack {ι : Type*} [DecidableEq (Sequent V)] (l : List ι) (f : ι → Sequent V)
    (σ : ι → Derivation V) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {S : Sequent V} {d s : ℕ} {t : ι → ℕ},
      (∀ i ∈ l, Realizes (σ i) hyps (f i).depth (t i) (f i)) →
      Realizes π (hyps ∪ {P | P ∈ l.map f}) d s S →
      Realizes ρ hyps d ((l.map t).sum + s) S} :=
  ⟨_, fun {hyps S d s t} hPs h => by
    obtain ⟨hπ, hlast, hd, hs⟩ := h
    /-- Step 1: only the sequents of the family that are lines of the given derivation $\pi$
    are needed, and these have depth at most $d$; so they are realized with depth $d$. -/
    have hQ : ∀ i ∈ l.filter (fun i => decide (f i ∈ π)), Realizes (σ i) hyps d (t i) (f i) := by
      intro i hi
      obtain ⟨hP1, hP2⟩ := List.mem_filter.1 hi
      exact (hPs i hP1).mono_bounds
        ((Derivation.depth_le_of_mem (of_decide_eq_true hP2)).trans hd) le_rfl
    have hπ' : IsDerivation
        (hyps ∪ {P | P ∈ (l.filter (fun i => decide (f i ∈ π))).map f}) π := by
      refine hπ.restrict.mono ?_
      rintro T ⟨hT | hT, hTπ⟩
      · exact Or.inl hT
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hT
        exact Or.inr (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hi, decide_eq_true hTπ⟩, rfl⟩)
    /-- Step 2: chain their derivations in front of $\pi$. -/
    refine (Realizes.chain_list _ hQ ⟨hπ', hlast, hd, hs⟩).mono_bounds le_rfl
      (Nat.add_le_add_right ?_ _)
    exact (List.filter_sublist.map t).sum_le_sum fun _ _ => Nat.zero_le _⟩

/-- The generator of `dischargeList.pack`. -/
def dischargeList.gen {ι : Type*} [DecidableEq (Sequent V)] (l : List ι) (f : ι → Sequent V)
    (σ : ι → Derivation V) (π : Derivation V) : Derivation V :=
  (dischargeList.pack l f σ π).1

@[blueprint "uni:realizes-discharge-list"
  (statement := /-- \emph{Discharging derivable hypotheses, as a generator.} Let $l$ be a list
    of indices, $f$ a map from indices to sequents and $\sigma$ a map from indices to lists of
    lines such that $\sigma(i)$ realizes
    $\mathsf{PTK}[\mathrm{dp}(f(i)),t_i]\vdash_{\mathcal H}f(i)$ for every $i\in l$. If $\pi$
    realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H\cup f(l)}S$, then the concatenation of the
    $\sigma(i)$ over those $i\in l$ for which $f(i)$ is a line of $\pi$, followed by $\pi$,
    realizes $\mathsf{PTK}[d,\ \sum_{i\in l}t_i+s]\vdash_{\mathcal H}S$. -/)]
theorem Realizes.discharge_list {ι : Type*} [DecidableEq (Sequent V)] (l : List ι)
    {f : ι → Sequent V} {σ : ι → Derivation V} {t : ι → ℕ}
    (hPs : ∀ i ∈ l, Realizes (σ i) hyps (f i).depth (t i) (f i))
    (h : Realizes π (hyps ∪ {P | P ∈ l.map f}) d s S) :
    Realizes (dischargeList.gen l f σ π) hyps d ((l.map t).sum + s) S :=
  (dischargeList.pack l f σ π).2 hPs h

/-- The generator of `discharge_list`: the derivations of the hypotheses that are lines of
`π`, then `π`. -/
theorem dischargeList.gen_eq {ι : Type*} [DecidableEq (Sequent V)] (l : List ι)
    (f : ι → Sequent V) (σ : ι → Derivation V) (π : Derivation V) :
    dischargeList.gen l f σ π = (l.filter fun i => decide (f i ∈ π)).flatMap σ ++ π := rfl

/-- `PTK.Derives.discharge_list` from `Realizes.discharge_list`: the realizers of the family
are chosen (in a proposition), the index list is the list of sequents itself. -/
example : type_of% @Derives.discharge_list.{u} := fun {V hyps S d s} Ps {t} hPs h => by
  classical
  obtain ⟨π, hπ⟩ := h.exists_realizes
  have hex : ∀ P, ∃ ρ, P ∈ Ps → Realizes ρ hyps (id P).depth (t P) (id P) := fun P => by
    by_cases hP : P ∈ Ps
    · exact (hPs P hP).imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hP⟩
  choose σ hσ using hex
  rw [← List.map_id Ps] at hπ
  exact (Realizes.discharge_list Ps hσ hπ).derives

end Discharge

/-! ### Identification of variables -/

section Equate

variable {m n : ℕ}

/-- Pack of `PTK.Derives.of_equate`. The data are the map of variables and the lines; the CNF
enters only through the sets of hypotheses. -/
def ofEquate.pack (f : Fin m → Fin n) (π : Derivation (Fin m)) :
    {ρ : Derivation (Fin n) // ∀ {R : CNF m} {d s : ℕ},
      Realizes π (R.equate f).hyps d s Sequent.empty →
      Realizes ρ (CNF.rename f R).hyps d (s + 7 * (CNF.pathLinks f).length) Sequent.empty} :=
  ⟨_, fun {R d s} h => by
    /-- Step 1: substitute the variable $f(p)$ for every variable $p$ in every line. The
    sequent of a clause $C$ of $R$ becomes the sequent of the clause $C[f]$ of $R[f]$; the
    sequents of the two equality clauses of a link $(p,q)$ both become
    $\Rightarrow\neg x_v,x_v$ with $v=f(p)=f(q)$. -/
    have h1 : Realizes ?_ ((CNF.rename f R).hyps ∪ {P | P ∈ (CNF.pathLinks f).map
        fun pq => [] ⟹ [neg (var (f pq.1)), var (f pq.1)]}) d s Sequent.empty := by
      refine (h.rename f).mono_hyps ?_
      rintro _ ⟨H, hH, rfl⟩
      obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hH
      rw [Clause.toSequent_subst_var]
      rcases List.mem_append.1 hC with hC | hC
      · exact Or.inl (CNF.mem_hyps_iff.2 ⟨_, List.mem_map_of_mem hC, rfl⟩)
      · obtain ⟨⟨p, q⟩, hpq, hCpq⟩ := List.mem_flatMap.1 hC
        have hf := (CNF.mem_pathLinks.1 hpq).2.1
        refine Or.inr (List.mem_map.2 ⟨(p, q), hpq, ?_⟩)
        rcases List.mem_cons.1 hCpq with rfl | hCpq
        · simp [Clause.toSequent, ofClause, ofLit, hf]
        · rw [List.mem_singleton.1 hCpq]
          simp [Clause.toSequent, ofClause, ofLit, hf]
    /-- Step 2: $\Rightarrow\neg x_v,x_v$ has a derivation of depth $1$ (its own depth) and
    size $7$: the initial sequent $x_v\Rightarrow x_v$, then negation right. -/
    have h2 : ∀ pq ∈ CNF.pathLinks f, Realizes (negAxRight.gen (var (f pq.1)))
        (CNF.rename f R).hyps ([] ⟹ [neg (var (f pq.1)), var (f pq.1)]).depth 7
        ([] ⟹ [neg (var (f pq.1)), var (f pq.1)]) := by
      intro pq _
      exact (Realizes.neg_ax_right (var (f pq.1))).mono_bounds (by simp) (by simp)
    /-- Step 3: discharge these $L$ hypotheses (one for each link). -/
    have hsum : ((CNF.pathLinks f).map fun _ => 7).sum = 7 * (CNF.pathLinks f).length := by
      rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    refine (Realizes.discharge_list _ h2 h1).mono_bounds le_rfl ?_
    rw [hsum, Nat.add_comm]⟩

/-- The generator of `ofEquate.pack`. -/
def ofEquate.gen (f : Fin m → Fin n) (π : Derivation (Fin m)) : Derivation (Fin n) :=
  (ofEquate.pack f π).1

@[blueprint "uni:realizes-of-equate"
  (statement := /-- \emph{Identification of variables, as a generator.} Let $R$ be a CNF on $m$
    variables and $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$ with $L$ links. If $\pi$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_{R^{=f}}}\ \Rightarrow$, then the following list of
    lines realizes $\mathsf{PTK}[d,\ s+7L]\vdash_{\mathcal H_{R[f]}}\ \Rightarrow$: for every
    link $(p,q)$ of $f$ such that $\Rightarrow\neg x_{f(p)},x_{f(p)}$ is a line of $\pi[f]$,
    the two lines $x_{f(p)}\Rightarrow x_{f(p)}$ and $\Rightarrow\neg x_{f(p)},x_{f(p)}$; then
    the lines of $\pi[f]$, the list $\pi$ with $x_{f(p)}$ substituted for every variable
    $x_p$. It is a function of $f$ and $\pi$ only. -/)]
theorem Realizes.of_equate {R : CNF m} {f : Fin m → Fin n} {π : Derivation (Fin m)} {d s : ℕ}
    (h : Realizes π (R.equate f).hyps d s Sequent.empty) :
    Realizes (ofEquate.gen f π) (CNF.rename f R).hyps d (s + 7 * (CNF.pathLinks f).length)
      Sequent.empty :=
  (ofEquate.pack f π).2 h

example : type_of% @Derives.of_equate := fun h => by
  obtain ⟨π, hπ⟩ := h.exists_realizes
  exact hπ.of_equate.derives

/-- The generator of the identification of variables, as a term over the named generators
that the proof calls. -/
theorem ofEquate.gen_eq (f : Fin m → Fin n) (π : Derivation (Fin m)) :
    ofEquate.gen f π =
      dischargeList.gen (CNF.pathLinks f) (fun pq => [] ⟹ [neg (var (f pq.1)), var (f pq.1)])
        (fun pq => negAxRight.gen (var (f pq.1))) (rename.gen f π) := rfl

/-- The generator of the identification of variables, unfolded to lines. -/
theorem ofEquate.gen_eq_lines (f : Fin m → Fin n) (π : Derivation (Fin m)) :
    ofEquate.gen f π =
      ((CNF.pathLinks f).filter fun pq => decide
          (([] ⟹ [neg (var (f pq.1)), var (f pq.1)]) ∈
            π.map (Sequent.subst fun v => var (f v)))).flatMap
        (fun pq => [[var (f pq.1)] ⟹ [var (f pq.1)], [] ⟹ [neg (var (f pq.1)), var (f pq.1)]])
        ++ π.map (Sequent.subst fun v => var (f v)) := rfl

end Equate

/-! ### The copy reduction -/

section Copy

variable {n : ℕ}

/-- Pack of the refutation transfer of the copy reduction (`PTK.Refutation.of_copy`), in the
form of a judgement. -/
def ofCopy.pack (G : CNF n) (π : Derivation (Fin G.numLits)) :
    {ρ : Derivation (Fin n) // ∀ {d s : ℕ},
      Realizes π G.copy.hyps d s Sequent.empty →
      Realizes ρ G.hyps d (s + 7 * (CNF.pathLinks G.occVar).length) Sequent.empty} :=
  ⟨_, fun {d s} h => by
    /-- Step 1: by the transfer for identifications of variables, applied to
    $G^{\mathrm{rl}}$ and $\mathrm{var}_G$, with $G^{\mathrm{rl}}[\mathrm{var}_G]=G$. -/
    have h' := Realizes.of_equate (R := G.relabel) (f := G.occVar) h
    rw [CNF.rename_relabel] at h'
    exact h'⟩

/-- The generator of `ofCopy.pack`. -/
def ofCopy.gen (G : CNF n) (π : Derivation (Fin G.numLits)) : Derivation (Fin n) :=
  (ofCopy.pack G π).1

@[blueprint "uni:realizes-of-copy"
  (statement := /-- \emph{Copy reduction, as a generator.} Let $G$ be a CNF with $m$ literal
    occurrences and $L$ links. If $\pi$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_{G^{\mathrm{cp}}}}\ \Rightarrow$, then the generator of
    the identification of variables, applied to $\mathrm{var}_G$ and $\pi$, realizes
    $\mathsf{PTK}[d,\ s+7L]\vdash_{\mathcal H_G}\ \Rightarrow$. -/)]
theorem Realizes.of_copy {G : CNF n} {π : Derivation (Fin G.numLits)} {d s : ℕ}
    (h : Realizes π G.copy.hyps d s Sequent.empty) :
    Realizes (ofCopy.gen G π) G.hyps d (s + 7 * (CNF.pathLinks G.occVar).length)
      Sequent.empty :=
  (ofCopy.pack G π).2 h

/-- The generator of the copy reduction is the generator of the identification of variables
for the map `G.occVar`. -/
theorem ofCopy.gen_eq (G : CNF n) (π : Derivation (Fin G.numLits)) :
    ofCopy.gen G π = ofEquate.gen G.occVar π := rfl

/-- The refutation of `G` obtained from a refutation of `G.copy`, as data: its lines are the
value of the generator. -/
@[blueprint "uni:refutation-of-copy"
  (statement := /-- For a PTK refutation $\pi$ of $G^{\mathrm{cp}}$, the PTK refutation
    $\pi^{\downarrow}$ of $G$ whose list of lines is the value of the generator of the copy
    reduction on the lines of $\pi$. -/)]
def Refutation.ofCopy {G : CNF n} (π : Refutation G.copy) : Refutation G :=
  have h := Realizes.of_copy (G := G) (π := π.lines)
    ⟨π.isDerivation, π.last_empty, le_rfl, le_rfl⟩
  ⟨ofCopy.gen G π.lines, h.1, h.2.1⟩

/-- The lines of `Refutation.ofCopy`. -/
theorem Refutation.ofCopy_lines {G : CNF n} (π : Refutation G.copy) :
    π.ofCopy.lines = ofCopy.gen G π.lines := rfl

@[blueprint "uni:refutation-of-copy-bounds"
  (statement := /-- \emph{Copy reduction, refutations, with the refutation as data.} For every
    PTK refutation $\pi$ of $G^{\mathrm{cp}}$: $\mathrm{dp}(\pi^{\downarrow})\le\mathrm{dp}(\pi)$
    and $|\pi^{\downarrow}|\le|\pi|+7L\le|\pi|+7m$, where $m$ is the number of literal
    occurrences of $G$ and $L\le m$ the number of links. -/)]
theorem Refutation.ofCopy_bounds {G : CNF n} (π : Refutation G.copy) :
    π.ofCopy.depth ≤ π.depth ∧
      π.ofCopy.size ≤ π.size + 7 * (CNF.pathLinks G.occVar).length ∧
      π.ofCopy.size ≤ π.size + 7 * G.numLits := by
  have h := Realizes.of_copy (G := G) (π := π.lines)
    ⟨π.isDerivation, π.last_empty, le_rfl, le_rfl⟩
  /-- $L\le m$. -/
  have hL := CNF.length_pathLinks_le G.occVar
  exact ⟨h.2.2.1, h.2.2.2, h.2.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hL) _)⟩

example : type_of% @Refutation.of_copy := fun π => ⟨π.ofCopy, π.ofCopy_bounds⟩

end Copy

end PTK

end TC0SubExp
