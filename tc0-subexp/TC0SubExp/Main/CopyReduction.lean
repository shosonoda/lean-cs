import TC0SubExp.Main.CopyReductionDefs
import TC0SubExp.Proof.Substitution
import TC0SubExp.Defs.Bounds
import TC0SubExp.Proof.Compose
import TC0SubExp.Proof.Soundness

/-!
# The occurrence-copy reduction

Theorem module on the definitions of `TC0SubExp.Main.CopyReductionDefs`: the copy reduction in
the proof of `lem:uniformtransfer`, which is also the second procedure of the common
constructor of the earlier form of the main theorem (width `k ≥ 2`, with an occurrence bound).

## Identification of variables (general form)

For a CNF `R` on `m` variables and a map `f : Fin m → Fin n` of variables, with `L` links:

* `CNF.equate_satisfiable_iff`: `R.equate f` is satisfiable iff `CNF.rename f R` is.
* `CNF.occ_equate_le`, `CNF.maxOcc_equate_le`: the path clauses add at most `4` to the number
  of occurrences of a variable.
* `CNF.width_equate_le`, `CNF.length_equate`, `CNF.numLits_equate`, `CNF.encLength_equate`:
  width `≤ max (width R) 2`; `2L` more clauses, `4L` more literal occurrences, encoding length
  `+ 6L`.
* `CNF.length_pathLinks_add_card`, `CNF.length_pathLinks_le`: `L = m - |image f| ≤ m`.
* `PTK.Derives.of_equate`, `PTK.Refutation.of_equate`: a PTK refutation of `R.equate f` of depth
  `d` and size `s` gives a PTK refutation of `CNF.rename f R` of depth `d` and size `s + 7L`
  (the depth does not grow, also for `d = 0`).

## The copy reduction (`G.copy`, on `m = G.numLits` variables)

* `CNF.rename_relabel`: `CNF.rename G.occVar G.relabel = G`.
* `CNF.copy_satisfiable_iff` (`lem:copyreduction-sat`): `G.copy` is satisfiable iff `G` is.
* `CNF.maxOcc_copy_le` (`lem:copyreduction-occ`): every variable of `G.copy` occurs in at most
  `5` clauses; `CNF.maxOcc_copy_sharp`: the value `5` is attained.
* `CNF.width_copy_le`, `CNF.size_copy_le` (with the exact values `CNF.length_copy`,
  `CNF.numLits_copy`, `CNF.encLength_copy`): width `≤ max (width G) 2`, at most `|G| + 2m`
  clauses, at most `5m` literal occurrences, encoding length at most
  `|G| + 8m ≤ 8 · encLength G`.
* `PTK.Refutation.of_copy` (`lem:copyreduction-refutation`): a PTK refutation of `G.copy` of
  depth `d` and size `s` gives a PTK refutation of `G` of depth at most `d` and size at most
  `s + 7L ≤ s + 7m`.
* `exists_refutation_of_boundedOcc`, `exists_refutation_of_boundedOcc_mono`: if
  `BoundedOccRefutable w Δ D S` with `max k 2 ≤ w` and `5 ≤ Δ`, then every unsatisfiable CNF
  `G` of width `≤ k` has a refutation of depth `≤ D` and size `≤ S m |G.copy| + 7m`
  (`≤ S m (|G| + 8m) + 7m` and `≤ S m (8 · encLength G) + 7m` if `S m` is monotone),
  `m = G.numLits`.
* `exists_refutation_of_sparse`: for `S m L = 2^(c · m / log₂ log₂ (m+4)) (L+2)^c` (the shape
  of the bounded-occurrence clause of `MainTheoremFor`) the conclusion is the closed bound
  `2^(c · m / log₂ log₂ (m+4)) (encLength G + 2)^(4c+4)`.
* `CNF.numLits_le_mul`: `G.numLits ≤ k · Δ · n` for a CNF of width `≤ k` and occurrence number
  `≤ Δ` on `n` variables (the relation between `m` and `n` in the bounded-occurrence case).

General-purpose lemmas proved here because this module may not edit other files:
`map_map_splitLengths`, `splitLengths_map_length_flatten` (they belong next to
`List.splitLengths` in Mathlib), `PTK.Derives.discharge_list` and `PTK.IsDerivation.restrict`
(they belong in `TC0SubExp.Proof.Compose`, after `PTK.Derives.chain_list`),
`CNF.occ_append`, `CNF.numLits_append`, `CNF.occ_le_count`, `CNF.numLits_le_mul` (they belong
with the lemmas on `TC0SubExp.Defs.CNF`).
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Lists -/

@[blueprint "aux:copy-splitlengths-map"
  (statement := /-- Splitting a list into consecutive blocks of prescribed lengths commutes with
    mapping a function over the elements. -/)]
theorem map_map_splitLengths {α β : Type*} (g : α → β) (sz : List ℕ) (l : List α) :
    (sz.splitLengths l).map (List.map g) = sz.splitLengths (l.map g) := by
  induction sz generalizing l with
  | nil => simp
  | cons a sz ih => simp [List.splitLengths_cons, ih, List.map_take, List.map_drop]

@[blueprint "aux:copy-splitlengths-flatten"
  (statement := /-- Splitting the concatenation of a list of lists into blocks of the lengths of
    these lists gives the list of lists back. -/)]
theorem splitLengths_map_length_flatten {α : Type*} (L : List (List α)) :
    (L.map List.length).splitLengths L.flatten = L := by
  induction L with
  | nil => simp
  | cons C L ih => simp [List.splitLengths_cons, ih]

@[blueprint "aux:copy-countp-le-one"
  (statement := /-- In a list without repetitions, a property that holds for at most one value
    holds for at most one entry. -/)]
theorem countP_le_one_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) (P : α → Bool)
    (hP : ∀ a ∈ l, ∀ b ∈ l, P a = true → P b = true → a = b) : l.countP P ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 fun b hb c hc => hP b (List.mem_cons_of_mem _ hb) c
      (List.mem_cons_of_mem _ hc)
    by_cases ha : P a = true
    · have h0 : l.countP P = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hPb
        exact hl.1 (hP a List.mem_cons_self b (List.mem_cons_of_mem _ hb) ha hPb ▸ hb)
      rw [List.countP_cons_of_pos ha, h0]
    · rw [List.countP_cons_of_neg ha]
      exact ih'

/-! ### Elementary facts on the size parameters of a CNF -/

section CNFBasic

variable {n : ℕ}

@[blueprint "aux:copy-occ-append"
  (statement := /-- $\mathrm{occ}_{F\wedge F'}(i)=\mathrm{occ}_F(i)+\mathrm{occ}_{F'}(i)$ for the
    concatenation of two CNFs. -/)]
theorem CNF.occ_append (F F' : CNF n) (i : Fin n) : CNF.occ (F ++ F') i = F.occ i + F'.occ i :=
  List.countP_append

@[blueprint "aux:copy-numlits-append"
  (statement := /-- The number of literal occurrences of a concatenation of two CNFs is the sum
    of their numbers of literal occurrences. -/)]
theorem CNF.numLits_append (F F' : CNF n) : CNF.numLits (F ++ F') = F.numLits + F'.numLits := by
  simp [CNF.numLits]

@[blueprint "aux:copy-occ-le-count"
  (statement := /-- The number of clauses of $F$ that mention $x_i$ is at most the number of
    literal occurrences of $x_i$ in $F$. -/)]
theorem CNF.occ_le_count (F : CNF n) (i : Fin n) :
    F.occ i ≤ (F.flatten.map Prod.fst).count i := by
  induction F with
  | nil => simp [CNF.occ]
  | cons C F ih =>
    have h1 : CNF.occ (C :: F) i = (if C.mentions i = true then 1 else 0) + CNF.occ F i := by
      simp only [CNF.occ, List.countP_cons]
      omega
    have h2 : (if C.mentions i = true then 1 else 0) ≤ (C.map Prod.fst).count i := by
      split_ifs with h
      · rw [Nat.succ_le_iff, List.count_pos_iff]
        obtain ⟨l, hl, hli⟩ := List.any_eq_true.1 h
        exact List.mem_map.2 ⟨l, hl, by simpa using hli⟩
      · exact Nat.zero_le _
    rw [h1, List.flatten_cons, List.map_append, List.count_append]
    omega

@[blueprint "aux:copy-numlits-le-sum-occ"
  (statement := /-- A CNF $F$ of width at most $k$ has at most $k\sum_{i<n}\mathrm{occ}_F(i)$
    literal occurrences: a non-empty clause has at most $k$ literals and mentions at least one
    variable. -/)]
theorem CNF.numLits_le_mul_sum_occ (F : CNF n) (k : ℕ) (hk : F.width ≤ k) :
    F.numLits ≤ k * ∑ i : Fin n, F.occ i := by
  induction F with
  | nil => simp [CNF.numLits]
  | cons C F ih =>
    have hk' := (CNF.width_le_iff _ k).1 hk
    have hF : CNF.width F ≤ k :=
      (CNF.width_le_iff _ k).2 fun D hD => hk' D (List.mem_cons_of_mem _ hD)
    have hC : C.length ≤ k := hk' C List.mem_cons_self
    have h1 : CNF.numLits (C :: F) = C.length + CNF.numLits F := by
      simp [CNF.numLits, Clause.width]
    have h2 : ∑ i : Fin n, CNF.occ (C :: F) i =
        (∑ i : Fin n, if C.mentions i = true then 1 else 0) + ∑ i : Fin n, CNF.occ F i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [CNF.occ, List.countP_cons]
      omega
    have h3 : C.length ≤ k * ∑ i : Fin n, if C.mentions i = true then 1 else 0 := by
      cases C with
      | nil => simp
      | cons l C =>
        have h4 : 1 ≤ ∑ i : Fin n, if Clause.mentions (l :: C) i = true then 1 else 0 := by
          refine le_trans ?_
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l.1))
          simp [Clause.mentions]
        exact hC.trans (Nat.le_mul_of_pos_right k h4)
    rw [h1, h2, Nat.mul_add]
    exact Nat.add_le_add h3 (ih hF)

@[blueprint "aux:copy-numlits-le"
  (statement := /-- A CNF $F$ on $n$ declared variables of width at most $k$ in which every
    variable occurs in at most $\Delta$ clauses has at most $k\Delta n$ literal occurrences.
    (For clauses without repeated variables the bound is $\Delta n$; here a clause is a list
    and may repeat a variable.) -/)]
theorem CNF.numLits_le_mul (F : CNF n) (k Δ : ℕ) (hk : F.width ≤ k) (hΔ : F.maxOcc ≤ Δ) :
    F.numLits ≤ k * (Δ * n) := by
  refine (CNF.numLits_le_mul_sum_occ F k hk).trans (Nat.mul_le_mul_left k ?_)
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) F.occ Δ
    fun i _ => (CNF.maxOcc_le_iff F Δ).1 hΔ i
  simpa [Nat.mul_comm] using h

end CNFBasic

/-! ### Renaming the variables of a CNF -/

section Rename

variable {m n : ℕ}

@[blueprint "aux:copy-rename-eval"
  (statement := /-- For $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$, a CNF $R$ on $m$ variables
    and an assignment $\sigma$ of the $n$ variables: $R[f]$ is true under $\sigma$ iff $R$ is
    true under $\sigma\circ f$. -/)]
theorem CNF.eval_rename (σ : Fin n → Bool) (f : Fin m → Fin n) (R : CNF m) :
    (CNF.rename f R).eval σ = R.eval (σ ∘ f) := by
  rw [CNF.eval, CNF.rename, List.all_map, CNF.eval]
  congr 1
  funext C
  change (C.map fun l => (f l.1, l.2)).any (Lit.eval σ) = C.any (Lit.eval (σ ∘ f))
  rw [List.any_map]
  rfl

@[blueprint "aux:copy-rename-shape"
  (statement := /-- Renaming variables does not change the list of the clause lengths. -/)]
theorem CNF.map_length_rename (f : Fin m → Fin n) (R : CNF m) :
    (CNF.rename f R).map List.length = R.map List.length := by
  simp [CNF.rename, List.map_map, Function.comp_def]

@[blueprint "aux:copy-rename-length"
  (statement := /-- Renaming variables does not change the number of clauses. -/)]
theorem CNF.length_rename (f : Fin m → Fin n) (R : CNF m) :
    (CNF.rename f R).length = R.length := by
  simp [CNF.rename]

@[blueprint "aux:copy-rename-width"
  (statement := /-- Renaming variables does not change the width. -/)]
theorem CNF.width_rename (f : Fin m → Fin n) (R : CNF m) : (CNF.rename f R).width = R.width :=
  congrArg (fun l : List ℕ => l.foldr max 0) (CNF.map_length_rename f R)

@[blueprint "aux:copy-rename-numlits"
  (statement := /-- Renaming variables does not change the number of literal occurrences. -/)]
theorem CNF.numLits_rename (f : Fin m → Fin n) (R : CNF m) :
    (CNF.rename f R).numLits = R.numLits :=
  congrArg List.sum (CNF.map_length_rename f R)

@[blueprint "aux:copy-rename-sequent"
  (statement := /-- For a clause $C$ on $m$ variables and $f\colon\{0,\dots,m-1\}\to
    \{0,\dots,n-1\}$, substituting the variable $f(p)$ for every variable $p$ in the sequent of
    $C$ gives the sequent of the renamed clause $C[f]$. -/)]
theorem Clause.toSequent_subst_var (f : Fin m → Fin n) (C : Clause m) :
    C.toSequent.subst (fun p => var (f p)) = Clause.toSequent (C.map fun l => (f l.1, l.2)) := by
  have h : ∀ l : Lit m, (ofLit l).subst (fun p => var (f p)) = ofLit (f l.1, l.2) := by
    rintro ⟨p, _ | _⟩ <;> simp [ofLit]
  simp [Clause.toSequent, Sequent.subst, ofClause, List.map_map, Function.comp_def, h]

end Rename

/-! ### The links and the path clauses -/

section Links

variable {m n : ℕ} {f : Fin m → Fin n}

@[blueprint "aux:copy-mem-links"
  (statement := /-- $(p,q)$ is a link of $f$ iff $p<q$, $f(p)=f(q)$ and $f(r)\ne f(p)$ for all
    $p<r<q$ (unfolding equation). -/)]
theorem CNF.mem_pathLinks {p q : Fin m} :
    (p, q) ∈ CNF.pathLinks f ↔
      p < q ∧ f p = f q ∧ ∀ r : Fin m, p < r → r < q → f r ≠ f p := by
  simp [CNF.pathLinks]

@[blueprint "aux:copy-links-nodup"
  (statement := /-- The list of the links of $f$ has no repetitions. -/)]
theorem CNF.nodup_pathLinks (f : Fin m → Fin n) : (CNF.pathLinks f).Nodup :=
  ((List.nodup_finRange m).product (List.nodup_finRange m)).filter _

@[blueprint "aux:copy-links-unique-right"
  (statement := /-- A variable is the first component of at most one link: if $(p,q)$ and
    $(p,q')$ are links of $f$, then $q=q'$. -/)]
theorem CNF.pathLinks_right_unique {p q q' : Fin m} (h : (p, q) ∈ CNF.pathLinks f)
    (h' : (p, q') ∈ CNF.pathLinks f) : q = q' := by
  obtain ⟨hpq, hf, hmin⟩ := CNF.mem_pathLinks.1 h
  obtain ⟨hpq', hf', hmin'⟩ := CNF.mem_pathLinks.1 h'
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exact absurd hf.symm (hmin' q hpq hlt)
  · exact heq
  · exact absurd hf'.symm (hmin q' hpq' hgt)

@[blueprint "aux:copy-links-unique-left"
  (statement := /-- A variable is the second component of at most one link: if $(p,q)$ and
    $(p',q)$ are links of $f$, then $p=p'$. -/)]
theorem CNF.pathLinks_left_unique {p p' q : Fin m} (h : (p, q) ∈ CNF.pathLinks f)
    (h' : (p', q) ∈ CNF.pathLinks f) : p = p' := by
  obtain ⟨hpq, hf, hmin⟩ := CNF.mem_pathLinks.1 h
  obtain ⟨hpq', hf', hmin'⟩ := CNF.mem_pathLinks.1 h'
  rcases lt_trichotomy p p' with hlt | heq | hgt
  · exact absurd (hf'.trans hf.symm) (hmin p' hlt hpq')
  · exact heq
  · exact absurd (hf.trans hf'.symm) (hmin' p hgt hpq)

@[blueprint "aux:copy-links-count-fst"
  (statement := /-- For every variable $r$ at most one link of $f$ has first component $r$. -/)]
theorem CNF.countP_pathLinks_fst_le (f : Fin m → Fin n) (r : Fin m) :
    (CNF.pathLinks f).countP (fun pq => decide (pq.1 = r)) ≤ 1 := by
  refine countP_le_one_of_nodup (CNF.nodup_pathLinks f) _ ?_
  rintro ⟨p, q⟩ h ⟨p', q'⟩ h' hp hp'
  obtain rfl : p = r := by simpa using hp
  obtain rfl : p' = p := by simpa using hp'
  rw [CNF.pathLinks_right_unique h h']

@[blueprint "aux:copy-links-count-snd"
  (statement := /-- For every variable $r$ at most one link of $f$ has second component
    $r$. -/)]
theorem CNF.countP_pathLinks_snd_le (f : Fin m → Fin n) (r : Fin m) :
    (CNF.pathLinks f).countP (fun pq => decide (pq.2 = r)) ≤ 1 := by
  refine countP_le_one_of_nodup (CNF.nodup_pathLinks f) _ ?_
  rintro ⟨p, q⟩ h ⟨p', q'⟩ h' hq hq'
  obtain rfl : q = r := by simpa using hq
  obtain rfl : q' = q := by simpa using hq'
  rw [CNF.pathLinks_left_unique h h']

@[blueprint "aux:copy-links-length"
  (statement := /-- A map $f$ on $m$ variables has at most $m$ links (the second components of
    the links are pairwise distinct). -/)]
theorem CNF.length_pathLinks_le (f : Fin m → Fin n) : (CNF.pathLinks f).length ≤ m := by
  have hnd : ((CNF.pathLinks f).map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ (CNF.nodup_pathLinks f)
    rintro ⟨p, q⟩ h ⟨p', q'⟩ h' hq
    obtain rfl : q = q' := hq
    rw [CNF.pathLinks_left_unique h h']
  simpa using hnd.length_le_card

@[blueprint "aux:copy-links-count"
  (statement := /-- \emph{The number of links.} A map $f$ on $m$ variables has exactly
    $m-|f(\{0,\dots,m-1\})|$ links: every element of a fibre except the least one is the second
    component of exactly one link. -/)]
theorem CNF.length_pathLinks_add_card (f : Fin m → Fin n) :
    (CNF.pathLinks f).length + (Finset.univ.image f).card = m := by
  classical
  /-- Step 1: the number of links is the number of the $q$ that are not the least element of
  their fibre: the second components of the links are pairwise distinct, and for such a $q$ the
  greatest $p<q$ with $f(p)=f(q)$ gives the link $(p,q)$. -/
  have hnd : ((CNF.pathLinks f).map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ (CNF.nodup_pathLinks f)
    rintro ⟨p, q⟩ h ⟨p', q'⟩ h' hq
    obtain rfl : q = q' := hq
    rw [CNF.pathLinks_left_unique h h']
  have hset : ((CNF.pathLinks f).map Prod.snd).toFinset =
      Finset.univ.filter fun q : Fin m => ∃ p, p < q ∧ f p = f q := by
    ext q
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨p, q'⟩, h, rfl⟩
      exact ⟨p, (CNF.mem_pathLinks.1 h).1, (CNF.mem_pathLinks.1 h).2.1⟩
    · rintro ⟨p, hpq, hf⟩
      let S : Finset (Fin m) := Finset.univ.filter fun p' : Fin m => p' < q ∧ f p' = f q
      have hne : S.Nonempty := ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpq, hf⟩⟩
      have hmem := Finset.mem_filter.1 (S.max'_mem hne)
      refine ⟨(S.max' hne, q),
        CNF.mem_pathLinks.2 ⟨hmem.2.1, hmem.2.2, fun r hr hrq hfr => ?_⟩, rfl⟩
      have hle := S.le_max' r
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrq, hfr.trans hmem.2.2⟩)
      exact absurd hr (not_lt.2 hle)
  have h1 : (CNF.pathLinks f).length =
      (Finset.univ.filter fun q : Fin m => ∃ p, p < q ∧ f p = f q).card := by
    rw [← hset, List.toFinset_card_of_nodup hnd, List.length_map]
  /-- Step 2: $f$ maps the least elements of the fibres bijectively onto the image of $f$. -/
  have h2 : (Finset.univ.filter fun q : Fin m => ¬ ∃ p, p < q ∧ f p = f q).card =
      (Finset.univ.image f).card := by
    rw [← Finset.card_image_of_injOn (f := f)]
    · congr 1
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, -, rfl⟩
        exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩
        let S : Finset (Fin m) := Finset.univ.filter fun p : Fin m => f p = f q
        have hne : S.Nonempty := ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
        have hmem := Finset.mem_filter.1 (S.min'_mem hne)
        refine ⟨S.min' hne, ?_, hmem.2⟩
        rintro ⟨r, hr, hfr⟩
        have hle := S.min'_le r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hfr.trans hmem.2⟩)
        exact absurd hr (not_lt.2 hle)
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
      have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
      rcases lt_trichotomy a b with h | h | h
      · exact absurd ⟨a, h, hab⟩ hb'
      · exact h
      · exact absurd ⟨b, h, hab.symm⟩ ha'
  /-- Step 3: every $q$ is of exactly one of the two kinds. -/
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun q : Fin m => ∃ p, p < q ∧ f p = f q)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  omega

@[blueprint "aux:copy-eqclauses-eval"
  (statement := /-- The two equality clauses of $(p,q)$ are true under $\tau$ iff
    $\tau(p)=\tau(q)$. -/)]
theorem CNF.eval_eqClauses (τ : Fin m → Bool) (pq : Fin m × Fin m) :
    (CNF.eqClauses pq).eval τ = true ↔ τ pq.1 = τ pq.2 := by
  cases h1 : τ pq.1 <;> cases h2 : τ pq.2 <;>
    simp [CNF.eval, CNF.eqClauses, Clause.eval, Lit.eval, h1, h2]

@[blueprint "aux:copy-pathclauses-eval"
  (statement := /-- The path clauses of $f$ are true under $\tau$ iff $\tau(p)=\tau(q)$ for
    every link $(p,q)$ of $f$. -/)]
theorem CNF.eval_pathClauses (τ : Fin m → Bool) (f : Fin m → Fin n) :
    (CNF.pathClauses f).eval τ = true ↔ ∀ pq ∈ CNF.pathLinks f, τ pq.1 = τ pq.2 := by
  have h : ∀ pq : Fin m × Fin m,
      (CNF.eqClauses pq).all (Clause.eval τ) = true ↔ τ pq.1 = τ pq.2 :=
    CNF.eval_eqClauses τ
  rw [CNF.eval, CNF.pathClauses, List.all_flatMap, List.all_eq_true]
  exact forall₂_congr fun pq _ => h pq

@[blueprint "aux:copy-links-connected"
  (statement := /-- \emph{The links connect the fibres of $f$.} If $\tau(p)=\tau(q)$ for every
    link $(p,q)$ of $f$, then $\tau$ is constant on every fibre of $f$: $f(p)=f(q)$ implies
    $\tau(p)=\tau(q)$. -/)]
theorem CNF.eq_of_pathLinks {τ : Fin m → Bool}
    (h : ∀ pq ∈ CNF.pathLinks f, τ pq.1 = τ pq.2) (p q : Fin m) (hf : f p = f q) :
    τ p = τ q := by
  /-- Step 1: for $p<q$, induction on $q-p$. If no $r$ with $p<r<q$ has $f(r)=f(p)$, then
  $(p,q)$ is a link; otherwise split at such an $r$. -/
  have key : ∀ k : ℕ, ∀ p q : Fin m, p < q → q.1 - p.1 ≤ k → f p = f q → τ p = τ q := by
    intro k
    induction k with
    | zero =>
      intro p q hpq hk _
      have := Fin.lt_def.1 hpq
      omega
    | succ k ih =>
      intro p q hpq hk hf
      by_cases hr : ∃ r : Fin m, p < r ∧ r < q ∧ f r = f p
      · obtain ⟨r, hpr, hrq, hfr⟩ := hr
        have h1 := Fin.lt_def.1 hpr
        have h2 := Fin.lt_def.1 hrq
        exact (ih p r hpr (by omega) hfr.symm).trans (ih r q hrq (by omega) (hfr.trans hf))
      · exact h (p, q) (CNF.mem_pathLinks.2
          ⟨hpq, hf, fun r hpr hrq hfr => hr ⟨r, hpr, hrq, hfr⟩⟩)
  /-- Step 2: the general case, by symmetry. -/
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact key _ p q hlt le_rfl hf
  · rfl
  · exact (key _ q p hgt le_rfl hf.symm).symm

end Links

/-! ### Equating the copies: semantics and size parameters -/

section Equate

variable {m n : ℕ}

@[blueprint "aux:copy-equate-eval"
  (statement := /-- $R^{=f}$ is true under $\tau$ iff $R$ is true under $\tau$ and
    $\tau(p)=\tau(q)$ for every link $(p,q)$ of $f$. -/)]
theorem CNF.eval_equate (τ : Fin m → Bool) (R : CNF m) (f : Fin m → Fin n) :
    (R.equate f).eval τ = true ↔
      R.eval τ = true ∧ ∀ pq ∈ CNF.pathLinks f, τ pq.1 = τ pq.2 := by
  rw [← CNF.eval_pathClauses, CNF.eval, CNF.equate, List.all_append, Bool.and_eq_true]
  rfl

@[blueprint "aux:copy-equate-sat"
  (statement := /-- \emph{Identification of variables, semantics.} For every CNF $R$ on $m$
    variables and every map $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$: $R^{=f}$ is satisfiable
    iff $R[f]$ is satisfiable. -/)]
theorem CNF.equate_satisfiable_iff (R : CNF m) (f : Fin m → Fin n) :
    (R.equate f).Satisfiable ↔ (CNF.rename f R).Satisfiable := by
  constructor
  · /-- Step 1 ($\Rightarrow$): a satisfying assignment $\tau$ of $R^{=f}$ is constant on the
    fibres of $f$, because the links connect each fibre. Let $\sigma(v):=\tau(p)$ for some $p$
    with $f(p)=v$ (and $\sigma(v):=0$ if there is none). Then $\sigma\circ f=\tau$, so $\sigma$
    satisfies $R[f]$. -/
    rintro ⟨τ, hτ⟩
    obtain ⟨hR, hlinks⟩ := (CNF.eval_equate τ R f).1 hτ
    classical
    let σ : Fin n → Bool := fun v => if hv : ∃ p, f p = v then τ hv.choose else false
    have hσ : σ ∘ f = τ := by
      funext p
      have hv : ∃ p', f p' = f p := ⟨p, rfl⟩
      simp only [Function.comp_apply, σ, dite_eq_left hv]
      exact CNF.eq_of_pathLinks hlinks _ _ hv.choose_spec
    exact ⟨σ, by rw [CNF.eval_rename, hσ]; exact hR⟩
  · /-- Step 2 ($\Leftarrow$): if $\sigma$ satisfies $R[f]$ then $\sigma\circ f$ satisfies $R$
    and is constant on the fibres of $f$. -/
    rintro ⟨σ, hσ⟩
    rw [CNF.eval_rename] at hσ
    refine ⟨σ ∘ f, (CNF.eval_equate _ R f).2 ⟨hσ, ?_⟩⟩
    rintro ⟨p, q⟩ hpq
    exact congrArg σ (CNF.mem_pathLinks.1 hpq).2.1

@[blueprint "aux:copy-eqclauses-occ"
  (statement := /-- The variable $r$ occurs in both equality clauses of $(p,q)$ if
    $r\in\{p,q\}$ and in none otherwise. -/)]
theorem CNF.occ_eqClauses (pq : Fin m × Fin m) (r : Fin m) :
    (CNF.eqClauses pq).occ r = if pq.1 = r ∨ pq.2 = r then 2 else 0 := by
  by_cases h1 : pq.1 = r <;> by_cases h2 : pq.2 = r <;>
    simp [CNF.occ, CNF.eqClauses, Clause.mentions, h1, h2]

@[blueprint "aux:copy-flatmap-occ"
  (statement := /-- For a list $\Lambda$ of pairs of variables, the number of the equality
    clauses of the pairs of $\Lambda$ that mention $r$ is at most twice the number of pairs with
    first component $r$ plus twice the number of pairs with second component $r$. -/)]
theorem CNF.occ_flatMap_eqClauses_le (ls : List (Fin m × Fin m)) (r : Fin m) :
    CNF.occ (ls.flatMap CNF.eqClauses) r ≤
      2 * ls.countP (fun pq => decide (pq.1 = r)) +
        2 * ls.countP (fun pq => decide (pq.2 = r)) := by
  induction ls with
  | nil => simp [CNF.occ]
  | cons pq ls ih =>
    rw [List.flatMap_cons, CNF.occ_append, CNF.occ_eqClauses, List.countP_cons, List.countP_cons]
    by_cases h1 : pq.1 = r <;> by_cases h2 : pq.2 = r <;> simp [h1, h2] <;> omega

@[blueprint "aux:copy-pathclauses-occ"
  (statement := /-- Every variable occurs in at most $4$ path clauses of $f$: in the two
    equality clauses of the link to the next copy and in the two of the link from the previous
    copy. -/)]
theorem CNF.occ_pathClauses_le (f : Fin m → Fin n) (r : Fin m) :
    (CNF.pathClauses f).occ r ≤ 4 := by
  have h := CNF.occ_flatMap_eqClauses_le (CNF.pathLinks f) r
  have h1 := CNF.countP_pathLinks_fst_le f r
  have h2 := CNF.countP_pathLinks_snd_le f r
  unfold CNF.pathClauses
  omega

@[blueprint "aux:copy-equate-occ"
  (statement := /-- \emph{Identification of variables, occurrences.} Every variable $r$ occurs
    in at most $\mathrm{occ}_R(r)+4$ clauses of $R^{=f}$. -/)]
theorem CNF.occ_equate_le (R : CNF m) (f : Fin m → Fin n) (r : Fin m) :
    (R.equate f).occ r ≤ R.occ r + 4 := by
  rw [CNF.equate, CNF.occ_append]
  exact Nat.add_le_add_left (CNF.occ_pathClauses_le f r) _

@[blueprint "aux:copy-equate-maxocc"
  (statement := /-- The occurrence number of $R^{=f}$ is at most that of $R$ plus $4$. -/)]
theorem CNF.maxOcc_equate_le (R : CNF m) (f : Fin m → Fin n) :
    (R.equate f).maxOcc ≤ R.maxOcc + 4 := by
  rw [CNF.maxOcc_le_iff]
  intro r
  exact (CNF.occ_equate_le R f r).trans
    (Nat.add_le_add_right ((CNF.maxOcc_le_iff R R.maxOcc).1 le_rfl r) 4)

@[blueprint "aux:copy-equate-width"
  (statement := /-- The width of $R^{=f}$ is at most $\max(\mathrm{width}(R),2)$. -/)]
theorem CNF.width_equate_le (R : CNF m) (f : Fin m → Fin n) :
    (R.equate f).width ≤ max R.width 2 := by
  rw [CNF.width_le_iff]
  intro C hC
  rcases List.mem_append.1 hC with hC | hC
  · exact ((CNF.width_le_iff R R.width).1 le_rfl C hC).trans (le_max_left _ _)
  · obtain ⟨pq, -, hpq⟩ := List.mem_flatMap.1 hC
    have h2 : C.length = 2 := by
      rcases List.mem_cons.1 hpq with rfl | hpq
      · rfl
      · rw [List.mem_singleton.1 hpq]
        rfl
    exact h2.le.trans (le_max_right _ _)

@[blueprint "aux:copy-pathclauses-length"
  (statement := /-- A map with $L$ links has $2L$ path clauses. -/)]
theorem CNF.length_pathClauses (f : Fin m → Fin n) :
    (CNF.pathClauses f).length = 2 * (CNF.pathLinks f).length := by
  unfold CNF.pathClauses
  induction CNF.pathLinks f with
  | nil => rfl
  | cons pq ls ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp [CNF.eqClauses]
    omega

@[blueprint "aux:copy-pathclauses-numlits"
  (statement := /-- A map with $L$ links has $4L$ literal occurrences in its path clauses. -/)]
theorem CNF.numLits_pathClauses (f : Fin m → Fin n) :
    (CNF.pathClauses f).numLits = 4 * (CNF.pathLinks f).length := by
  unfold CNF.pathClauses
  induction CNF.pathLinks f with
  | nil => rfl
  | cons pq ls ih =>
    rw [List.flatMap_cons, CNF.numLits_append, ih, List.length_cons]
    simp [CNF.eqClauses, CNF.numLits, Clause.width]
    omega

@[blueprint "aux:copy-equate-length"
  (statement := /-- $R^{=f}$ has $|R|+2L$ clauses, where $|R|$ is the number of clauses of $R$
    and $L$ the number of links of $f$. -/)]
theorem CNF.length_equate (R : CNF m) (f : Fin m → Fin n) :
    (R.equate f).length = R.length + 2 * (CNF.pathLinks f).length := by
  rw [CNF.equate, List.length_append, CNF.length_pathClauses]

@[blueprint "aux:copy-equate-numlits"
  (statement := /-- $R^{=f}$ has $4L$ more literal occurrences than $R$, where $L$ is the number
    of links of $f$. -/)]
theorem CNF.numLits_equate (R : CNF m) (f : Fin m → Fin n) :
    (R.equate f).numLits = R.numLits + 4 * (CNF.pathLinks f).length := by
  rw [CNF.equate, CNF.numLits_append, CNF.numLits_pathClauses]

@[blueprint "aux:copy-equate-enclength"
  (statement := /-- $|R^{=f}|=|R|+6L$ for the encoding lengths, where $L$ is the number of links
    of $f$. -/)]
theorem CNF.encLength_equate (R : CNF m) (f : Fin m → Fin n) :
    (R.equate f).encLength = R.encLength + 6 * (CNF.pathLinks f).length := by
  have h1 := CNF.length_equate R f
  have h2 := CNF.numLits_equate R f
  simp only [CNF.encLength, CNF.numVars, CNF.numClauses] at h1 h2 ⊢
  omega

end Equate

/-! ### Discharging derivable hypotheses, and the refutation transfer for `equate` -/

namespace PTK

section Discharge

variable {V : Type u} {hyps : Set (Sequent V)} {π : Derivation V} {S : Sequent V} {d s : ℕ}

@[blueprint "aux:copy-derivation-restrict"
  (statement := /-- A PTK derivation $\pi$ from $\mathcal H$ is a derivation from the set of
    those sequents of $\mathcal H$ that are lines of $\pi$. -/)]
theorem IsDerivation.restrict (h : IsDerivation hyps π) :
    IsDerivation {S | S ∈ hyps ∧ S ∈ π} π :=
  fun i hi => (h i hi).imp_left fun hS => ⟨hS, List.getElem_mem hi⟩

@[blueprint "aux:copy-discharge"
  (statement := /-- \emph{Discharging derivable hypotheses without new depth.} Let $L$ be a
    finite list of sequents such that every $P\in L$ is derivable from $\mathcal H$ with depth
    at most its own depth: $\mathsf{PTK}[\mathrm{dp}(P),t_P]\vdash_{\mathcal H}P$. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H\cup L}S$, then
    $\mathsf{PTK}[d,\ \sum_{P\in L}t_P+s]\vdash_{\mathcal H}S$, for every $d$ (also for $d$
    smaller than the depths of the sequents of $L$). -/)]
theorem Derives.discharge_list (Ps : List (Sequent V)) {t : Sequent V → ℕ}
    (hPs : ∀ P ∈ Ps, Derives hyps P.depth (t P) P)
    (h : Derives (hyps ∪ {P | P ∈ Ps}) d s S) :
    Derives hyps d ((Ps.map t).sum + s) S := by
  classical
  obtain ⟨π, hπ, hlast, hd, hs⟩ := h
  /-- Step 1: only the sequents of $L$ that are lines of the given derivation $\pi$ are
  needed, and these have depth at most $d$; so they are derivable with depth $d$. -/
  have hQ : ∀ P ∈ Ps.filter (fun P => decide (P ∈ π)), Derives hyps d (t P) P := by
    intro P hP
    obtain ⟨hP1, hP2⟩ := List.mem_filter.1 hP
    exact (hPs P hP1).mono_bounds
      ((Derivation.depth_le_of_mem (of_decide_eq_true hP2)).trans hd) le_rfl
  have hπ' : IsDerivation (hyps ∪ {P | P ∈ Ps.filter (fun P => decide (P ∈ π))}) π := by
    refine hπ.restrict.mono ?_
    rintro T ⟨hT | hT, hTπ⟩
    · exact Or.inl hT
    · exact Or.inr (List.mem_filter.2 ⟨hT, decide_eq_true hTπ⟩)
  /-- Step 2: chain their derivations in front of $\pi$. -/
  refine (Derives.chain_list _ hQ ⟨π, hπ', hlast, hd, hs⟩).mono_bounds le_rfl
    (Nat.add_le_add_right ?_ _)
  exact (List.filter_sublist.map t).sum_le_sum fun _ _ => Nat.zero_le _

end Discharge

variable {m n : ℕ}

@[blueprint "aux:copy-equate-refutation"
  (statement := /-- \emph{Identification of variables, refutations.} Let $R$ be a CNF on $m$
    variables and $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$ with $L$ links. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_{R^{=f}}}\ \Rightarrow$, then
    $\mathsf{PTK}[d,\ s+7L]\vdash_{\mathcal H_{R[f]}}\ \Rightarrow$: a refutation of $R^{=f}$
    gives a refutation of $R[f]$ of the same depth and with $7L$ more symbols. -/)]
theorem Derives.of_equate {R : CNF m} {f : Fin m → Fin n} {d s : ℕ}
    (h : Derives (R.equate f).hyps d s Sequent.empty) :
    Derives (CNF.rename f R).hyps d (s + 7 * (CNF.pathLinks f).length) Sequent.empty := by
  let Ps : List (Sequent (Fin n)) :=
    (CNF.pathLinks f).map fun pq => [] ⟹ [neg (var (f pq.1)), var (f pq.1)]
  /-- Step 1: substitute the variable $f(p)$ for every variable $p$ in every line. Neither
  the depth nor the size changes. The sequent of a clause $C$ of $R$ becomes the sequent of the
  clause $C[f]$ of $R[f]$; the sequents of the two equality clauses of a link $(p,q)$ both
  become $\Rightarrow\neg x_v,x_v$ with $v=f(p)=f(q)$. -/
  have h1 : Derives ((CNF.rename f R).hyps ∪ {P | P ∈ Ps}) d s Sequent.empty := by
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
  /-- Step 2: $\Rightarrow\neg x_v,x_v$ has a derivation of depth $1$ (its own depth) and size
  $7$: the initial sequent $x_v\Rightarrow x_v$, then negation right. -/
  have h2 : ∀ P ∈ Ps, Derives (CNF.rename f R).hyps P.depth 7 P := by
    intro P hP
    obtain ⟨pq, -, rfl⟩ := List.mem_map.1 hP
    exact (Derives.neg_ax_right (var (f pq.1))).mono_bounds (by simp) (by simp)
  /-- Step 3: discharge these $L$ hypotheses (one for each link). -/
  have hsum : (Ps.map fun _ => 7).sum = 7 * (CNF.pathLinks f).length := by
    rw [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    simp [Ps]
  refine (Derives.discharge_list Ps h2 h1).mono_bounds le_rfl ?_
  rw [hsum, Nat.add_comm]

@[blueprint "aux:copy-equate-refutation-struct"
  (statement := /-- Every PTK refutation $\pi$ of $R^{=f}$ gives a PTK refutation of $R[f]$ of
    depth at most $\mathrm{dp}(\pi)$ and size at most $|\pi|+7L$, where $L$ is the number of
    links of $f$. -/)]
theorem Refutation.of_equate {R : CNF m} {f : Fin m → Fin n} (π : Refutation (R.equate f)) :
    ∃ π' : Refutation (CNF.rename f R),
      π'.depth ≤ π.depth ∧ π'.size ≤ π.size + 7 * (CNF.pathLinks f).length :=
  exists_refutation_iff_derives.2
    (Derives.of_equate (exists_refutation_iff_derives.1 ⟨π, le_rfl, le_rfl⟩))

end PTK

/-! ### The copy reduction -/

section Copy

variable {n : ℕ}

@[blueprint "aux:copy-map-litat"
  (statement := /-- The list of the literals at the occurrences $0,\dots,m-1$ of $G$ is the
    concatenation of the clauses of $G$. -/)]
theorem CNF.map_litAt (G : CNF n) : (List.finRange G.numLits).map G.litAt = G.flatten := by
  have hlen : G.flatten.length = G.numLits := List.length_flatten
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  simp [CNF.litAt]

@[blueprint "aux:copy-relabel-flatten"
  (statement := /-- The concatenation of the clauses of $G^{\mathrm{rl}}$ is the list of the
    literals $(p,b_p)$, $p=0,\dots,m-1$, where $b_p$ is the sign of the literal of $G$ at the
    occurrence $p$. -/)]
theorem CNF.flatten_relabel (G : CNF n) :
    G.relabel.flatten = (List.finRange G.numLits).map fun p => (p, (G.litAt p).2) := by
  refine List.flatten_splitLengths _ _ ?_
  rw [List.length_map, List.length_finRange]
  exact le_refl G.numLits

@[blueprint "aux:copy-relabel-rename"
  (statement := /-- Replacing every copy variable $p$ of $G^{\mathrm{rl}}$ by the variable
    $\mathrm{var}_G(p)$ of the occurrence $p$ gives $G$ back:
    $G^{\mathrm{rl}}[\mathrm{var}_G]=G$. -/)]
theorem CNF.rename_relabel (G : CNF n) : CNF.rename G.occVar G.relabel = G := by
  have h : ((List.finRange G.numLits).map fun p => (p, (G.litAt p).2)).map
      (fun l : Lit G.numLits => (G.occVar l.1, l.2)) = G.flatten := by
    rw [List.map_map, ← CNF.map_litAt]
    rfl
  rw [CNF.rename, CNF.relabel, map_map_splitLengths, h, splitLengths_map_length_flatten]

@[blueprint "aux:copy-relabel-occ"
  (statement := /-- Every variable occurs in at most one clause of $G^{\mathrm{rl}}$. -/)]
theorem CNF.occ_relabel_le (G : CNF n) (p : Fin G.numLits) : G.relabel.occ p ≤ 1 := by
  refine (CNF.occ_le_count _ p).trans ?_
  have h : (G.relabel.flatten.map Prod.fst) = List.finRange G.numLits := by
    rw [CNF.flatten_relabel, List.map_map]
    exact List.map_id _
  rw [h]
  exact List.nodup_iff_count_le_one.1 (List.nodup_finRange _) p

@[blueprint "aux:copy-relabel-length"
  (statement := /-- $G^{\mathrm{rl}}$ has as many clauses as $G$. -/)]
theorem CNF.length_relabel (G : CNF n) : G.relabel.length = G.length := by
  have h := congrArg List.length (CNF.rename_relabel G)
  rwa [CNF.length_rename] at h

@[blueprint "aux:copy-relabel-width"
  (statement := /-- $G^{\mathrm{rl}}$ has the width of $G$. -/)]
theorem CNF.width_relabel (G : CNF n) : G.relabel.width = G.width := by
  have h := congrArg (CNF.width (n := n)) (CNF.rename_relabel G)
  rwa [CNF.width_rename] at h

@[blueprint "aux:copy-relabel-numlits"
  (statement := /-- $G^{\mathrm{rl}}$ has as many literal occurrences as $G$. -/)]
theorem CNF.numLits_relabel (G : CNF n) : G.relabel.numLits = G.numLits := by
  have h := congrArg (CNF.numLits (n := n)) (CNF.rename_relabel G)
  rwa [CNF.numLits_rename] at h

@[blueprint "lem:copyreduction-sat"
  (statement := /-- \emph{Copy reduction, semantics.} For every CNF $G$: $G^{\mathrm{cp}}$ is
    satisfiable iff $G$ is satisfiable. -/)]
theorem CNF.copy_satisfiable_iff (G : CNF n) : G.copy.Satisfiable ↔ G.Satisfiable := by
  /-- Step 1: $G^{\mathrm{cp}}=(G^{\mathrm{rl}})^{=\mathrm{var}_G}$ is equisatisfiable with
  $G^{\mathrm{rl}}[\mathrm{var}_G]$, which is $G$. -/
  have h := CNF.equate_satisfiable_iff G.relabel G.occVar
  rwa [CNF.rename_relabel] at h

@[blueprint "aux:copy-occ"
  (statement := /-- Every copy variable occurs in at most $5$ clauses of $G^{\mathrm{cp}}$: in
    one rewritten clause of $G$, in the two equality clauses of the link to the next copy of the
    same variable and in the two of the link from the previous copy. -/)]
theorem CNF.occ_copy_le (G : CNF n) (p : Fin G.numLits) : G.copy.occ p ≤ 5 :=
  (CNF.occ_equate_le G.relabel G.occVar p).trans
    (Nat.add_le_add_right (CNF.occ_relabel_le G p) 4)

@[blueprint "lem:copyreduction-occ"
  (statement := /-- \emph{Copy reduction, occurrences.} For every CNF $G$, every variable of
    $G^{\mathrm{cp}}$ occurs in at most $5$ clauses of $G^{\mathrm{cp}}$: the occurrence number
    of $G^{\mathrm{cp}}$ is at most $5$. (The value $5$ is attained by the middle copy of a
    variable with three occurrences.) -/)]
theorem CNF.maxOcc_copy_le (G : CNF n) : G.copy.maxOcc ≤ 5 := by
  rw [CNF.maxOcc_le_iff]
  intro p
  /-- Step 1: the copy variable $p$ occurs in at most one clause of $G^{\mathrm{rl}}$, the
  rewritten clause that contains the occurrence $p$. -/
  have h1 : G.relabel.occ p ≤ 1 := CNF.occ_relabel_le G p
  /-- Step 2: it occurs in at most four path clauses, because at most one link starts at $p$
  and at most one link ends at $p$. -/
  have h2 : (CNF.pathClauses G.occVar).occ p ≤ 4 := CNF.occ_pathClauses_le G.occVar p
  rw [CNF.copy, CNF.equate, CNF.occ_append]
  omega

@[blueprint "aux:copy-occ-sharp"
  (statement := /-- The bound $5$ is attained: for the CNF $G=(x_0)\wedge(x_0)\wedge(x_0)$ on
    one variable, the middle copy occurs in its unit clause and in four equality clauses, so
    the occurrence number of $G^{\mathrm{cp}}$ is exactly $5$. -/)]
theorem CNF.maxOcc_copy_sharp : ∃ G : CNF 1, G.width = 1 ∧ G.copy.maxOcc = 5 :=
  ⟨[[(0, true)], [(0, true)], [(0, true)]], by decide⟩

@[blueprint "aux:copy-width"
  (statement := /-- \emph{Copy reduction, width.} The width of $G^{\mathrm{cp}}$ is at most
    $\max(\mathrm{width}(G),2)$. -/)]
theorem CNF.width_copy_le (G : CNF n) : G.copy.width ≤ max G.width 2 := by
  have h := CNF.width_equate_le G.relabel G.occVar
  rwa [CNF.width_relabel] at h

@[blueprint "aux:copy-length"
  (statement := /-- $G^{\mathrm{cp}}$ has $|G|+2L$ clauses, where $|G|$ is the number of clauses
    of $G$ and $L$ the number of links (pairs of consecutive occurrences of the same
    variable). -/)]
theorem CNF.length_copy (G : CNF n) :
    G.copy.length = G.length + 2 * (CNF.pathLinks G.occVar).length := by
  rw [CNF.copy, CNF.length_equate, CNF.length_relabel]

@[blueprint "aux:copy-numlits"
  (statement := /-- $G^{\mathrm{cp}}$ has $m+4L$ literal occurrences, where $m$ is the number of
    literal occurrences of $G$ and $L$ the number of links. -/)]
theorem CNF.numLits_copy (G : CNF n) :
    G.copy.numLits = G.numLits + 4 * (CNF.pathLinks G.occVar).length := by
  rw [CNF.copy, CNF.numLits_equate, CNF.numLits_relabel]

@[blueprint "aux:copy-enclength"
  (statement := /-- $|G^{\mathrm{cp}}|=2m+|G|+6L$ for the encoding length, where $m$ is the
    number of literal occurrences of $G$, $|G|$ its number of clauses and $L$ the number of
    links. The number of declared variables of $G$ does not enter. -/)]
theorem CNF.encLength_copy (G : CNF n) :
    G.copy.encLength = 2 * G.numLits + G.length + 6 * (CNF.pathLinks G.occVar).length := by
  have h1 := CNF.length_copy G
  have h2 := CNF.numLits_copy G
  simp only [CNF.encLength, CNF.numVars, CNF.numClauses] at h1 h2 ⊢
  omega

@[blueprint "aux:copy-size"
  (statement := /-- \emph{Copy reduction, size.} Let $G$ be a CNF with $m$ literal occurrences
    and $|G|$ clauses. Then $G^{\mathrm{cp}}$ has $m$ variables, at most $|G|+2m$ clauses, at
    most $5m$ literal occurrences, and encoding length at most $|G|+8m$, which is at most $8$
    times the encoding length of $G$. -/)]
theorem CNF.size_copy_le (G : CNF n) :
    G.copy.length ≤ G.length + 2 * G.numLits ∧ G.copy.numLits ≤ 5 * G.numLits ∧
      G.copy.encLength ≤ G.length + 8 * G.numLits ∧ G.copy.encLength ≤ 8 * G.encLength := by
  have hL := CNF.length_pathLinks_le G.occVar
  have h1 := CNF.length_copy G
  have h2 := CNF.numLits_copy G
  have h3 := CNF.encLength_copy G
  have h4 : G.encLength = n + G.length + G.numLits := rfl
  omega

end Copy

/-! ### The refutation transfer -/

section Transfer

variable {n : ℕ}

@[blueprint "lem:copyreduction-refutation"
  (statement := /-- \emph{Copy reduction, refutations.} Let $G$ be a CNF with $m$ literal
    occurrences. Every PTK refutation $\pi$ of $G^{\mathrm{cp}}$ gives a PTK refutation $\pi'$
    of $G$ with $\mathrm{dp}(\pi')\le\mathrm{dp}(\pi)$ and $|\pi'|\le|\pi|+7L\le|\pi|+7m$, where
    $L\le m$ is the number of links: substitute in every line the original variable for each of
    its copies, and derive the sequents $\Rightarrow\neg x,x$ that the equality clauses
    become. -/)]
theorem PTK.Refutation.of_copy {G : CNF n} (π : PTK.Refutation G.copy) :
    ∃ π' : PTK.Refutation G, π'.depth ≤ π.depth ∧
      π'.size ≤ π.size + 7 * (CNF.pathLinks G.occVar).length ∧
      π'.size ≤ π.size + 7 * G.numLits := by
  /-- Step 1: by the transfer for identifications of variables, there is a derivation of the
  empty sequent from the clause sequents of $G^{\mathrm{rl}}[\mathrm{var}_G]=G$, of depth
  $\mathrm{dp}(\pi)$ and size $|\pi|+7L$. -/
  have h := PTK.Derives.of_equate (PTK.exists_refutation_iff_derives.1 ⟨π, le_rfl, le_rfl⟩)
  rw [CNF.rename_relabel] at h
  obtain ⟨π', hd, hs⟩ := PTK.exists_refutation_iff_derives.2 h
  /-- Step 2: $L\le m$. -/
  have hL := CNF.length_pathLinks_le G.occVar
  exact ⟨π', hd, hs, hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hL) _)⟩

@[blueprint "aux:copy-boundedocc-mono"
  (statement := /-- $\mathrm{Sparse}(w,\Delta,D,S)$ is monotone: it implies
    $\mathrm{Sparse}(w',\Delta',D',S')$ for $w'\le w$, $\Delta'\le\Delta$, $D\le D'$ and
    $S\le S'$ pointwise. -/)]
theorem BoundedOccRefutable.mono {w w' Δ Δ' D D' : ℕ} {S S' : ℕ → ℕ → ℝ}
    (h : BoundedOccRefutable w Δ D S) (hw : w' ≤ w) (hΔ : Δ' ≤ Δ) (hD : D ≤ D')
    (hS : ∀ m L, S m L ≤ S' m L) : BoundedOccRefutable w' Δ' D' S' := by
  intro m H hH1 hH2 hH3
  obtain ⟨π, hd, hs⟩ := h m H (hH1.trans hw) (hH2.trans hΔ) hH3
  exact ⟨π, hd.trans hD, hs.trans (hS _ _)⟩

@[blueprint "aux:copy-transfer"
  (statement := /-- \emph{Occurrence reduction.} Let $k\ge0$, $w\ge\max(k,2)$ and $\Delta\ge5$,
    and assume $\mathrm{Sparse}(w,\Delta,D,S)$: every unsatisfiable CNF $H$ of width at most
    $w$ and occurrence number at most $\Delta$ on $m$ declared variables has a PTK refutation of
    depth at most $D$ and size at most $S(m,|H|)$. Then every unsatisfiable CNF $G$ of width at
    most $k$ (on any number of declared variables, with any occurrence number), with $m$ literal
    occurrences, has a PTK refutation of depth at most $D$ and size at most
    $S(m,|G^{\mathrm{cp}}|)+7m$. -/)]
theorem exists_refutation_of_boundedOcc {k w Δ D : ℕ} {S : ℕ → ℕ → ℝ}
    (hS : BoundedOccRefutable w Δ D S) (hw : max k 2 ≤ w) (hΔ : 5 ≤ Δ) (G : CNF n)
    (hk : G.width ≤ k) (hG : ¬ G.Satisfiable) :
    ∃ π : PTK.Refutation G, π.depth ≤ D ∧
      (π.size : ℝ) ≤ S G.numLits G.copy.encLength + 7 * (G.numLits : ℝ) := by
  /-- Step 1: $G^{\mathrm{cp}}$ is unsatisfiable, of width at most $\max(k,2)\le w$ and
  occurrence number at most $5\le\Delta$; the hypothesis gives a refutation $\pi_0$ of it. -/
  obtain ⟨π₀, hd₀, hs₀⟩ := hS G.numLits G.copy
    ((CNF.width_copy_le G).trans ((max_le_max_right 2 hk).trans hw))
    ((CNF.maxOcc_copy_le G).trans hΔ) (fun h => hG ((CNF.copy_satisfiable_iff G).1 h))
  /-- Step 2: transfer $\pi_0$ to a refutation of $G$ of the same depth and $7m$ more
  symbols. -/
  obtain ⟨π, hd, -, hs⟩ := PTK.Refutation.of_copy π₀
  refine ⟨π, hd.trans hd₀, ?_⟩
  have hs' : (π.size : ℝ) ≤ (π₀.size : ℝ) + 7 * (G.numLits : ℝ) := by exact_mod_cast hs
  linarith

@[blueprint "aux:copy-transfer-mono"
  (statement := /-- \emph{Occurrence reduction, monotone bound.} In the situation of the
    occurrence reduction, if $S(m,\cdot)$ is nondecreasing for every $m$, then every
    unsatisfiable CNF $G$ of width at most $k$ with $m$ literal occurrences and $|G|_{\rm cl}$
    clauses has a PTK refutation of depth at most $D$ and size at most
    $S(m,\ |G|_{\rm cl}+8m)+7m\le S(m,\ 8|G|)+7m$, where $|G|$ is the encoding length. -/)]
theorem exists_refutation_of_boundedOcc_mono {k w Δ D : ℕ} {S : ℕ → ℕ → ℝ}
    (hS : BoundedOccRefutable w Δ D S) (hmono : ∀ m, Monotone (S m)) (hw : max k 2 ≤ w)
    (hΔ : 5 ≤ Δ) (G : CNF n) (hk : G.width ≤ k) (hG : ¬ G.Satisfiable) :
    ∃ π : PTK.Refutation G, π.depth ≤ D ∧
      (π.size : ℝ) ≤ S G.numLits (G.length + 8 * G.numLits) + 7 * (G.numLits : ℝ) ∧
      (π.size : ℝ) ≤ S G.numLits (8 * G.encLength) + 7 * (G.numLits : ℝ) := by
  obtain ⟨π, hd, hs⟩ := exists_refutation_of_boundedOcc hS hw hΔ G hk hG
  have h1 := hmono G.numLits (CNF.size_copy_le G).2.2.1
  have h2 := hmono G.numLits (CNF.size_copy_le G).2.2.2
  exact ⟨π, hd, by linarith, by linarith⟩

@[blueprint "aux:copy-transfer-sparse"
  (statement := /-- \emph{Occurrence reduction, for the bound of the bounded-occurrence case.}
    Let $w\ge\max(k,2)$, $\Delta\ge5$ and $c,D\in\mathbb N$, and assume that every
    unsatisfiable CNF $H$ of width at most $w$ and occurrence number at most $\Delta$ on $m$
    declared variables has a PTK refutation of depth at most $D$ and size at most
    $2^{c\,m/\log_2\log_2(m+4)}(|H|+2)^{c}$. Then every unsatisfiable CNF $G$ of width at
    most $k$ with $m$ literal occurrences (and any occurrence number) has a PTK refutation of
    depth at most $D$ and size at most $2^{c\,m/\log_2\log_2(m+4)}(|G|+2)^{4c+4}$. -/)]
theorem exists_refutation_of_sparse {k w Δ D c : ℕ}
    (hS : BoundedOccRefutable w Δ D
      fun m L => (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((L : ℝ) + 2) ^ c)
    (hw : max k 2 ≤ w) (hΔ : 5 ≤ Δ) (G : CNF n) (hk : G.width ≤ k) (hG : ¬ G.Satisfiable) :
    ∃ π : PTK.Refutation G, π.depth ≤ D ∧
      (π.size : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * sparseExponent G.numLits) *
        ((G.encLength : ℝ) + 2) ^ (4 * c + 4) := by
  obtain ⟨π, hd, hs⟩ := exists_refutation_of_boundedOcc hS hw hΔ G hk hG
  refine ⟨π, hd, ?_⟩
  /-- Step 1: with $A:=2^{c\,m/\log_2\log_2(m+4)}\ge1$ and $x:=|G|+2\ge2$, the occurrence
  reduction gives $|\pi|\le A\,(|G^{\mathrm{cp}}|+2)^c+7m$. -/
  have hA1 : 1 ≤ (2 : ℝ) ^ ((c : ℝ) * sparseExponent G.numLits) :=
    Real.one_le_rpow (by norm_num)
      (mul_nonneg (Nat.cast_nonneg c) (sparseExponent_nonneg _))
  generalize (2 : ℝ) ^ ((c : ℝ) * sparseExponent G.numLits) = A at hs hA1 ⊢
  have hs' : (π.size : ℝ) ≤ A * ((G.copy.encLength : ℝ) + 2) ^ c + 7 * (G.numLits : ℝ) := hs
  have hL : (0 : ℝ) ≤ (G.encLength : ℝ) := Nat.cast_nonneg _
  have h8 : (G.copy.encLength : ℝ) ≤ 8 * (G.encLength : ℝ) := by
    exact_mod_cast (CNF.size_copy_le G).2.2.2
  have hm : (G.numLits : ℝ) ≤ (G.encLength : ℝ) := by
    exact_mod_cast (Nat.le_add_left _ _ : G.numLits ≤ n + G.length + G.numLits)
  generalize (G.encLength : ℝ) = L at hL h8 hm ⊢
  /-- Step 2: $|G^{\mathrm{cp}}|+2\le8|G|+2\le8x\le x^4$ and $7m\le7|G|\le x^4-1$, because
  $x\ge2$. -/
  have h3 : (8 : ℝ) ≤ (L + 2) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ L + 2) 3
    norm_num at h
    exact h
  have hx4 : 8 * (L + 2) ≤ (L + 2) ^ 4 := by
    have h : (L + 2) ^ 4 = (L + 2) * (L + 2) ^ 3 := by ring
    rw [h]
    nlinarith
  have hpow : ((G.copy.encLength : ℝ) + 2) ^ c ≤ (L + 2) ^ (4 * c) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) c
  /-- Step 3: hence $|\pi|\le A\,x^{4c}+x^4-1\le A\,x^{4c}\,x^4$, because $A\,x^{4c}\ge1$
  and $x^4\ge1$. -/
  have ha1 : 1 ≤ A * (L + 2) ^ (4 * c) :=
    one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ (by linarith))
  have hy1 : 1 ≤ (L + 2) ^ 4 := one_le_pow₀ (by linarith)
  calc (π.size : ℝ) ≤ A * ((G.copy.encLength : ℝ) + 2) ^ c + 7 * (G.numLits : ℝ) := hs'
    _ ≤ A * (L + 2) ^ (4 * c) + ((L + 2) ^ 4 - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hpow (by linarith)) (by linarith)
    _ ≤ A * (L + 2) ^ (4 * c) * (L + 2) ^ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hy1)]
    _ = A * (L + 2) ^ (4 * c + 4) := by ring

end Transfer

end TC0SubExp
