import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.MainCorollaries
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.SumLaws
import TC0SubExp.Uniform.Arith.ModLaws
import TC0SubExp.Uniform.Arith.ModLawsOrder
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsRing
import TC0SubExp.Uniform.Arith.MulLawsSigned
import TC0SubExp.Uniform.Arith.MulLaws
import TC0SubExp.Uniform.Arith.ProdLawsRes
import TC0SubExp.Uniform.Arith.ProdLawsRecon
import TC0SubExp.Uniform.Arith.ProdLawsMulAux
import TC0SubExp.Uniform.Arith.ProdLawsMulRes
import TC0SubExp.Uniform.Arith.ProdLawsMul
import TC0SubExp.Uniform.Arith.ProdPackage

/-!
# The derivations of `ArithImpl/MainCorollaries.lean` named

The twin of `TC0SubExp/ArithImpl/MainCorollaries.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`) or a hand-written generator
(`X.gen`), the statement with the generator named, and the statement of the library recovered from
it. `PTK.derives_compl_lit`: the generator makes the case distinction on the sign of the literal.
`PTK.Derives.of_negUnits`: the deduction theorem of the pilot (`Realizes.addCtx`) discharges one
hypothesis, so a version for a list of discharged hypotheses is written here
(`PTK.addCtxGenMany`, `PTK.Realizes.addCtxMany`, the proofs of `Pilot/ByCases.lean` with the
discharged hypotheses tested by membership).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `PTK.derives_compl_lit` (`ArithImpl/MainCorollaries.lean`) with the derivations named: a pack
without a constant. The proof is the proof of the library after renaming; the generator makes the
case distinction on the sign of the literal. -/
def PTK.derives_compl_lit.pack :
    {ρ : (V : Type u) → [DecidableEq V] → V × Bool → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (l : V × Bool),
          Realizes (ρ V l) hyps 1 11 ([] ⟹ [ofLit (l.1, !l.2), ofLit l])} :=
  ⟨fun _ _ l => if l.2 then negAxRight.gen (var l.1) else
      weakenLe.gen [] [neg (var l.1), var l.1] [] [var l.1, neg (var l.1)]
        (negAxRight.gen (var l.1)), by
    intro V hyps _ l
    obtain ⟨v, _ | _⟩ := l
    · have h := Realizes.neg_ax_right (hyps := hyps) (var v)
      have h' := h.weaken_le (Γ' := []) (Δ' := [var v, neg (var v)]) (L := 4)
        (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
      exact h'.mono_bounds (by simp) (by simp)
    · exact (Realizes.neg_ax_right (hyps := hyps) (var v)).mono_bounds (by simp) (by simp)⟩

/-- The generator of `PTK.derives_compl_lit.pack`. -/
def PTK.derives_compl_lit.gen (V : Type u) [DecidableEq V] (l : V × Bool) : Derivation V :=
  (PTK.derives_compl_lit.pack).1 V l

/-- `PTK.derives_compl_lit` with the generator named. -/
@[blueprint "uni:ptk-derives-compl-lit-realized"
  (statement := /-- The statement `PTK.derives\_compl\_lit` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem PTK.derives_compl_lit_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (l : V × Bool),
        Realizes (PTK.derives_compl_lit.gen V l) hyps 1 11 ([] ⟹ [ofLit (l.1, !l.2), ofLit l]) :=
  (PTK.derives_compl_lit.pack).2

/-- The statement of the library, `PTK.derives_compl_lit`, from the pack. -/
theorem PTK.derives_compl_lit' : type_of% @TC0SubExp.PTK.derives_compl_lit.{u} := by
  classical
  intro V hyps l
  exact ((PTK.derives_compl_lit_realizes) l).derives

end ArithImpl

namespace PTK

section AddCtxMany

variable {V : Type u} [DecidableEq (Sequent V)]

/-- One line `T` of a derivation, with the context `(Γ₀, Δ₀)` added, for a list `Ds` of
discharged hypotheses with derivations `σ T` of their sequents with the context: the line `T`
and the structural rule if `T` is a kept hypothesis (a member of `hs`) or an initial sequent;
the derivation `σ T` if `T` is discharged; the rule of `T` with the context otherwise. -/
def addCtxLineMany (Γ₀ Δ₀ : List (Formula V)) (Ds : List (Sequent V))
    (σ : Sequent V → Derivation V) (hs : List (Sequent V)) (T : Sequent V) : Derivation V :=
  if T ∈ hs ∨ T.isInitial = true then [T, T.addCtx Γ₀ Δ₀]
  else if T ∈ Ds then σ T
  else [T.addCtx Γ₀ Δ₀]

/-- The generator of the deduction theorem for several discharged hypotheses: every line
replaced by `addCtxLineMany`. -/
@[blueprint "uni:addctx-gen-many"
  (statement := /-- The \emph{generator of the deduction theorem for several discharged
    hypotheses}: for the context $(\Gamma_0,\Delta_0)$, a list $D$ of discharged hypotheses
    with lists of lines $\sigma(T)$, and a list $h$ of kept hypotheses, every line $T$ of a
    list of lines $\pi$ is replaced by $T,T[\Gamma_0,\Delta_0]$ if $T\in h$ or $T$ is
    initial; by $\sigma(T)$ if $T\in D$; and by $T[\Gamma_0,\Delta_0]$ otherwise. -/)]
def addCtxGenMany (Γ₀ Δ₀ : List (Formula V)) (Ds : List (Sequent V))
    (σ : Sequent V → Derivation V) (hs : List (Sequent V)) (π : Derivation V) : Derivation V :=
  π.flatMap (addCtxLineMany Γ₀ Δ₀ Ds σ hs)

variable {hyps hyps' : Set (Sequent V)} {Γ₀ Δ₀ : List (Formula V)} {Ds : List (Sequent V)}
  {σ : Sequent V → Derivation V} {hs : List (Sequent V)} {d t : ℕ}

/-- One line of `addCtxGenMany` (`PTK.exists_addCtx_extension`, with the case distinction made
by the tests of `addCtxLineMany`). -/
theorem addCtxLineMany_spec (hH : ∀ T ∈ hyps', T ∈ Ds ∨ T ∈ hs) (hhs : ∀ T ∈ hs, T ∈ hyps)
    (hσ : ∀ T ∈ Ds, Realizes (σ T) hyps d t (T.addCtx Γ₀ Δ₀)) (hΓ₀ : depthList Γ₀ ≤ d)
    (hΔ₀ : depthList Δ₀ ≤ d) {π π' : Derivation V} {T : Sequent V}
    (hT : T ∈ hyps' ∨ Step π T) (hTd : T.depth ≤ d) (hπ' : IsDerivation hyps π')
    (hmem : ∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ π') :
    IsDerivation hyps (π' ++ addCtxLineMany Γ₀ Δ₀ Ds σ hs T) ∧
      T.addCtx Γ₀ Δ₀ ∈ addCtxLineMany Γ₀ Δ₀ Ds σ hs T ∧
      Derivation.depth (addCtxLineMany Γ₀ Δ₀ Ds σ hs T) ≤ d ∧
      Derivation.size (addCtxLineMany Γ₀ Δ₀ Ds σ hs T) ≤
        T.size * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)) := by
  have hTd' := Sequent.depth_addCtx_le hTd hΓ₀ hΔ₀
  have hsz := Sequent.size_addCtx Γ₀ Δ₀ T
  obtain ⟨k1, k2, k3⟩ := addCtx_size_le t (sizeList Γ₀ + sizeList Δ₀) T.size_pos
  unfold addCtxLineMany
  split_ifs with h2 h1
  · refine ⟨?_, by simp, Derivation.depth_pair_le hTd hTd', ?_⟩
    · have hT₀ : IsDerivation hyps (π' ++ [T]) := by
        rcases h2 with h2 | h2
        · exact hπ'.concat_hyp (hhs T h2)
        · obtain ⟨r, hr, rfl⟩ := exists_rule_of_isInitial h2
          exact hπ'.concat_rule r (by simp [hr])
      simpa using hT₀.concat_addCtx Γ₀ Δ₀ (T := T) (by simp)
    · rw [Derivation.size_pair, hsz]
      exact k1
  · obtain ⟨hρ₁, hl, hdρ, hsρ⟩ := hσ T h1
    exact ⟨hπ'.append hρ₁, List.mem_of_getLast? hl, hdρ, hsρ.trans k2⟩
  · have hstep : Step π T := by
      rcases hT with hT | hT
      · rcases hH T hT with h | h
        · exact absurd h h1
        · exact absurd (Or.inl h) h2
      · exact hT
    obtain ⟨r, rfl, hr⟩ := hstep
    have hne : r.premises ≠ [] := fun h => h2 (Or.inr (Rule.isInitial_conclusion r h))
    refine ⟨addCtx_extend_rule Γ₀ Δ₀ hπ' hmem r hr hne, by simp,
      Derivation.depth_singleton_le hTd', ?_⟩
    rw [Derivation.size_singleton, hsz]
    exact k3

/-- The generator `addCtxGenMany` produces a derivation that contains every line with the
context (`PTK.exists_isDerivation_addCtx`). -/
theorem addCtxGenMany_spec (hH : ∀ T ∈ hyps', T ∈ Ds ∨ T ∈ hs) (hhs : ∀ T ∈ hs, T ∈ hyps)
    (hσ : ∀ T ∈ Ds, Realizes (σ T) hyps d t (T.addCtx Γ₀ Δ₀)) (hΓ₀ : depthList Γ₀ ≤ d)
    (hΔ₀ : depthList Δ₀ ≤ d) (π : Derivation V) (hπ : IsDerivation hyps' π)
    (hd : Derivation.depth π ≤ d) :
    IsDerivation hyps (addCtxGenMany Γ₀ Δ₀ Ds σ hs π) ∧
      (∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ addCtxGenMany Γ₀ Δ₀ Ds σ hs π) ∧
      Derivation.depth (addCtxGenMany Γ₀ Δ₀ Ds σ hs π) ≤ d ∧
      Derivation.size (addCtxGenMany Γ₀ Δ₀ Ds σ hs π) ≤
        Derivation.size π * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)) := by
  induction π using List.reverseRecOn with
  | nil => exact ⟨isDerivation_nil, by simp, by simp [addCtxGenMany],
      by simp [addCtxGenMany]⟩
  | append_singleton π T ih =>
    obtain ⟨hπ₀, hT⟩ := isDerivation_concat_iff.1 hπ
    rw [Derivation.depth_concat] at hd
    obtain ⟨h1, h2, h3, h4⟩ := ih hπ₀ ((le_max_left _ _).trans hd)
    obtain ⟨k1, k2, k3, k4⟩ :=
      addCtxLineMany_spec hH hhs hσ hΓ₀ hΔ₀ hT ((le_max_right _ _).trans hd) h1 h2
    have e : addCtxGenMany Γ₀ Δ₀ Ds σ hs (π ++ [T]) =
        addCtxGenMany Γ₀ Δ₀ Ds σ hs π ++ addCtxLineMany Γ₀ Δ₀ Ds σ hs T := by
      simp [addCtxGenMany]
    rw [e]
    refine ⟨k1, ?_, ?_, ?_⟩
    · intro P hP
      rcases List.mem_append.1 hP with hP | hP
      · exact List.mem_append_left _ (h2 P hP)
      · rw [List.mem_singleton.1 hP]
        exact List.mem_append_right _ k2
    · rw [Derivation.depth_append]
      exact max_le h3 k3
    · rw [Derivation.size_append, Derivation.size_concat, Nat.add_mul]
      exact Nat.add_le_add h4 k4

/-- The last line of `addCtxGenMany` is the last line of the given derivation with the
context. -/
theorem addCtxGenMany_getLast?
    (hσ : ∀ T ∈ Ds, (σ T).getLast? = some (T.addCtx Γ₀ Δ₀)) {π : Derivation V}
    {S : Sequent V} (h : π.getLast? = some S) :
    (addCtxGenMany Γ₀ Δ₀ Ds σ hs π).getLast? = some (S.addCtx Γ₀ Δ₀) := by
  obtain ⟨π₀, rfl⟩ : ∃ π₀, π = π₀ ++ [S] := by
    rcases List.eq_nil_or_concat' π with rfl | ⟨π₀, S', rfl⟩
    · simp at h
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at h
      exact ⟨π₀, by rw [h]⟩
  have e : addCtxGenMany Γ₀ Δ₀ Ds σ hs (π₀ ++ [S]) =
      addCtxGenMany Γ₀ Δ₀ Ds σ hs π₀ ++ addCtxLineMany Γ₀ Δ₀ Ds σ hs S := by
    simp [addCtxGenMany]
  rw [e]
  apply Derivation.getLast?_append_of_getLast?
  unfold addCtxLineMany
  split_ifs with h2 h1
  · rfl
  · exact hσ S h1
  · rfl

/-- **The deduction theorem for several discharged hypotheses, as a generator**
(`PTK.Derives.addCtx`, with the hypotheses of `hyps'` either kept (members of the list `hs` of
members of `hyps`) or discharged (members of `Ds`, with realizers `σ T` of `T` with the
context)). -/
@[blueprint "uni:realizes-addctx-many"
  (statement := /-- Let every member of $\mathcal H'$ be a member of a list $D$ or of a list
    $h$ of members of $\mathcal H$, let $\Gamma_0,\Delta_0$ have depth $\le d$, let
    $\sigma(T)$ realize $\mathsf{PTK}[d,t]\vdash_{\mathcal H}T[\Gamma_0,\Delta_0]$ for
    every $T\in D$, and let $\pi$ realize $\mathsf{PTK}[d,s]\vdash_{\mathcal H'}S$. Then the
    list of lines of the generator of the deduction theorem for several discharged hypotheses
    realizes $\mathsf{PTK}[d,s\,(t+2+|\Gamma_0|+|\Delta_0|)]\vdash_{\mathcal H}
    S[\Gamma_0,\Delta_0]$. -/)]
theorem Realizes.addCtxMany (Γ₀ Δ₀ : List (Formula V)) {S : Sequent V} {π : Derivation V}
    {s : ℕ} (hH : ∀ T ∈ hyps', T ∈ Ds ∨ T ∈ hs) (hhs : ∀ T ∈ hs, T ∈ hyps)
    (hσ : ∀ T ∈ Ds, Realizes (σ T) hyps d t (T.addCtx Γ₀ Δ₀)) (hΓ₀ : depthList Γ₀ ≤ d)
    (hΔ₀ : depthList Δ₀ ≤ d) (h : Realizes π hyps' d s S) :
    Realizes (addCtxGenMany Γ₀ Δ₀ Ds σ hs π) hyps d
      (s * (t + 2 + (sizeList Γ₀ + sizeList Δ₀))) (S.addCtx Γ₀ Δ₀) := by
  obtain ⟨hπ, hl, hdπ, hsπ⟩ := h
  obtain ⟨h1, -, h3, h4⟩ := addCtxGenMany_spec hH hhs hσ hΓ₀ hΔ₀ π hπ hdπ
  exact ⟨h1, addCtxGenMany_getLast? (fun T hT => (hσ T hT).2.1) hl, h3,
    h4.trans (Nat.mul_le_mul_right _ hsπ)⟩

end AddCtxMany

end PTK

namespace ArithImpl

/-- The generator of `PTK.Derives.of_negUnits`: the deduction theorem for several discharged
hypotheses (`PTK.addCtxGenMany`) with the context `(∅, c)`; the unit clauses of `¬c` are
discharged, each by the derivation of `⟹ ¬ℓ, ℓ` (`PTK.derives_compl_lit.gen`) weakened by `c`,
found by the literal `ℓ` of `c` (`PTK.mapLookup.gen`). -/
def PTK.of_negUnits.gen {n : ℕ} (F : CNF n) (c : Clause n) (π₁ : Derivation (Fin n)) :
    Derivation (Fin n) :=
  addCtxGenMany [] (ofClause c) (c.map fun l => Clause.toSequent [(l.1, !l.2)])
    (mapLookup.gen c (fun l => Clause.toSequent [(l.1, !l.2)]) fun l =>
      weakenLe.gen [] [ofLit (l.1, !l.2), ofLit l] [] (ofLit (l.1, !l.2) :: ofClause c)
        (PTK.derives_compl_lit.gen (Fin n) l))
    F.clauseSequents π₁

/-- `PTK.Derives.of_negUnits` (`ArithImpl/MainCorollaries.lean`) with the generator named:
written by hand (the deduction theorem of the pilot discharges one hypothesis; this one
discharges the unit clauses of `¬c` at once). -/
@[blueprint "uni:ptk-derives-of-negunits-realized"
  (statement := /-- The statement `PTK.Derives.of\_negUnits` of the library with its derivations
    named: from a list of lines realizing a refutation of $F\wedge\neg c$ the generator
    computes a list of lines realizing the derivation of $c$ from $F$, with the same bounds. -/)]
theorem PTK.Realizes.of_negUnits {n : ℕ} {π₁ : Derivation (Fin n)} {F : CNF n} {c : Clause n}
    {d s : ℕ} (hd : 1 ≤ d) (h : Realizes π₁ (F ++ c.negUnits).hyps d s Sequent.empty) :
    Realizes (PTK.of_negUnits.gen F c π₁) F.hyps d (s * (4 * c.length + 16)) c.toSequent := by
  have hsz := sizeList_ofClause_le c
  have hdp := depthList_ofClause_le c
  have key := Realizes.addCtxMany (hyps := F.hyps) (hyps' := (F ++ c.negUnits).hyps)
    (Ds := c.map fun l => Clause.toSequent [(l.1, !l.2)]) (hs := F.clauseSequents)
    (σ := mapLookup.gen c (fun l => Clause.toSequent [(l.1, !l.2)]) fun l =>
      weakenLe.gen [] [ofLit (l.1, !l.2), ofLit l] [] (ofLit (l.1, !l.2) :: ofClause c)
        (PTK.derives_compl_lit.gen (Fin n) l)) []
    (ofClause c) (t := 2 * c.length + 14) ?_ (fun T hT => hT) ?_ (by simp) (hdp.trans hd) h
  · refine key.mono_bounds le_rfl (Nat.mul_le_mul_left _ ?_)
    simp only [sizeList_nil]
    omega
  · intro T hT
    obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hT
    rcases List.mem_append.1 hC with hC | hC
    · exact Or.inr (List.mem_map_of_mem hC)
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hC
      exact Or.inl (List.mem_map_of_mem hl)
  · intro T hT
    refine realizes_mapLookup (P := fun T => T.addCtx [] (ofClause c)) (fun l hl => ?_) hT
    have h1 := (PTK.derives_compl_lit_realizes (hyps := F.hyps) l).mono_bounds hd le_rfl
    have hmem : ofLit l ∈ ofClause c := List.mem_map_of_mem hl
    have hl2 := (ofLit_bounds (l.1, !l.2)).1
    have hl1 := (ofLit_bounds (l.1, !l.2)).2
    have h2 := h1.weaken_le (Γ' := []) (Δ' := ofLit (l.1, !l.2) :: ofClause c)
      (L := 2 * c.length + 3) (List.Subset.refl _) (by simp [hmem]) (by seq_arith)
      (by seq_arith)
    exact h2.mono_bounds le_rfl (by omega)

/-- The statement of the library, `PTK.Derives.of_negUnits`, from the realized form. -/
theorem PTK.of_negUnits' : type_of% @TC0SubExp.PTK.Derives.of_negUnits := by
  intro n F c d s hd h
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact (ArithImpl.PTK.Realizes.of_negUnits hd h').derives

end ArithImpl

end TC0SubExp
