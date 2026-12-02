import TC0SubExp.Uniform.Compile.Enc
import TC0SubExp.Uniform.Compile.Clamp
import TC0SubExp.Cert.Compile.TT

/-!
# Compile: the truth-table axioms, with a named generator (stage U4, part QT)

The twin of `Cert.compile_tt` (`Cert/Compile/TT.lean`) on first-order data. A truth-table
axiom `FAxiom.tt X Γ Δ` is derived by the flat small-tautology generator
(`PTK.tautNodupGenFlat`, `Pilot/FlatTools.lean`) on the encoded sequent `encJN k ⟨Γ, Δ⟩`, the
case split running over the variables `X` capped by the pad (`capVars n X`,
`Compile/Clamp.lean`) and with their repetitions removed.

* `Cert.dedupVars X`: the variables of `X`, each at its last occurrence, written as a `flatMap`
  over `List.tails` (the form that the interface certifies); `dedupVars_eq : dedupVars X =
  X.dedup`. An accepted certificate does not exclude repetitions in `X` (`ttOK` does not test
  them), so the generator removes them itself instead of assuming `X.Nodup`.
* `Cert.ttGen k n X Γ Δ`: the generator.
* `Cert.ttHyps_of_mem`: the three hypotheses of the realized statement (`ttOK`, depth at most
  `c`, `2 ^ |X| ≤ n`) hold for every truth-table step of a certificate accepted by
  `FCert.check` with depth at most `c` and cost at most `n`.
* `Cert.compile_tt_realized`: under these hypotheses, `ttGen c n X Γ Δ` realizes the encoded
  judgement with the bounds of `compile_tt` (depth `compileDepth`, size `K * cost ^ K`), for
  the constructed arithmetic package; `Cert.compile_tt_fo`: the library's form
  (`AxiomCompiles` of the translated axiom).

The certificate is in `TC0SubExp/Uniform/Compile/TTCert.lean`.
-/

namespace TC0SubExp

namespace Cert

open CertFO

universe u

variable {V : Type u}

/-! ### Removing repetitions -/

section Dedup

variable [DecidableEq V]

/-- The variables of `X` without repetitions, each kept at its last occurrence: a `flatMap`
over the tails of `X`. -/
@[blueprint "uni:compile-dedup-vars"
  (statement := /-- For a list $X=(x_1,\dots,x_q)$ of variables, the list of the $x_i$ that do
    not occur among $x_{i+1},\dots,x_q$, in order (a $\mathrm{flatMap}$ over the tails of
    $X$). -/)]
def dedupVars (X : List V) : List V :=
  X.tails.flatMap fun s => listChunkAt
    (fun e r => bif (r.filter fun y => decide (y = e)).isEmpty then [e] else []) s

@[blueprint "uni:compile-dedup-vars-eq"
  (statement := /-- The list $\mathrm{dedup}(X)$ is the list $X$ with its repetitions removed
    (Mathlib's $\mathrm{dedup}$, which keeps the last occurrence). -/)]
theorem dedupVars_eq (X : List V) : dedupVars X = X.dedup := by
  induction X with
  | nil => simp [dedupVars, listChunkAt]
  | cons x X ih =>
    rw [dedupVars, List.tails_cons, List.flatMap_cons, ← dedupVars, ih]
    by_cases hx : x ∈ X
    · have hne : (X.filter fun y => decide (y = x)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ne_eq, List.filter_eq_nil_iff]
        exact fun h => h x hx (by simp)
      simp [listChunkAt, hne, List.dedup_cons_of_mem hx]
    · have he : (X.filter fun y => decide (y = x)).isEmpty = true := by
        rw [List.isEmpty_iff, List.filter_eq_nil_iff]
        exact fun y hy hyx => hx (by simpa using (of_decide_eq_true hyx) ▸ hy)
      simp [listChunkAt, he, List.dedup_cons_of_notMem hx]

@[blueprint "uni:compile-dedup-vars-nodup"
  (statement := /-- The list $\mathrm{dedup}(X)$ has no repetitions. -/)]
theorem nodup_dedupVars (X : List V) : (dedupVars X).Nodup := by
  rw [dedupVars_eq]
  exact List.nodup_dedup X

@[blueprint "uni:compile-dedup-vars-length"
  (statement := /-- $|\mathrm{dedup}(X)|\le|X|$. -/)]
theorem length_dedupVars_le (X : List V) : (dedupVars X).length ≤ X.length := by
  rw [dedupVars_eq]
  exact (List.dedup_sublist X).length_le

@[blueprint "uni:compile-dedup-vars-subset"
  (statement := /-- Every entry of $X$ is an entry of $\mathrm{dedup}(X)$. -/)]
theorem subset_dedupVars (X : List V) : X ⊆ dedupVars X := by
  rw [dedupVars_eq]
  exact List.subset_dedup X

end Dedup

/-! ### The generator -/

/-- **The generator of a truth-table axiom** on first-order data: the flat small-tautology
generator on the sequent of `⟨Γ, Δ⟩` with the encodings at depth `k`, the case split over the
variables `X` capped by the pad `n`, without repetitions. -/
@[blueprint "uni:compile-tt-gen"
  (statement := /-- The generator of the derivation of a truth-table axiom $(X;\Gamma;\Delta)$
    at depth bound $k$ and pad $n$: the flat small-tautology derivation of the sequent
    $[\![\Gamma]\!]_k\Rightarrow[\![\Delta]\!]_k$ (the encodings at depth $k$), by the case
    split over the list $\mathrm{dedup}(\mathrm{cap}_n(X))$, where $\mathrm{cap}_n(X)=X$ if
    $2^{|X|}\le n$ and the empty list otherwise. -/)]
def ttGen [DecidableEq V] (k n : ℕ) (X : List V) (Γ Δ : List (FAtom V)) : PTK.Derivation V :=
  PTK.tautNodupGenFlat (dedupVars (capVars n X)) (Γ.map (encAtomN k)) (Δ.map (encAtomN k))

/-! ### The hypotheses hold in an accepted certificate -/

section Accepted

variable [DecidableEq V]

@[blueprint "uni:compile-checkfrom-ok"
  (statement := /-- Every step of a certificate accepted from a list of earlier
    conclusions is admissible for the hypotheses and some list of earlier conclusions. -/)]
theorem FCert.exists_ok_of_checkFrom {H : List (FJudgement V)} :
    ∀ {E : List (FJudgement V)} {t : List (FStep V)}, FCert.checkFrom H E t = true →
      ∀ s ∈ t, ∃ E', s.ok H E' = true
  | _, [], _, s, hs => by simp at hs
  | E, s' :: t, h, s, hs => by
    simp only [FCert.checkFrom, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨E, h.1.1⟩
    · exact FCert.exists_ok_of_checkFrom h.2 s hs

omit [DecidableEq V] in
@[blueprint "uni:compile-cost-le-of-mem"
  (statement := /-- The cost of a step of a flat certificate is at most the cost of
    the certificate. -/)]
theorem FCert.cost_le_of_mem {t : List (FStep V)} {s : FStep V} (hs : s ∈ t) :
    s.cost ≤ FCert.cost t :=
  List.le_sum_of_mem (List.mem_map.2 ⟨s, hs, rfl⟩)

/-- The hypotheses of `compile_tt_realized` are guaranteed by the checker and the bounds. -/
@[blueprint "uni:compile-tt-hyps"
  (statement := /-- If a flat first-order certificate $t$ is accepted (for any hypotheses),
    has operation depth at most $c$ and cost at most $n$, then every truth-table step
    $(X;\Gamma;\Delta)$ of $t$ passes the truth-table check, its judgement has operation depth
    at most $c$, and $2^{|X|}\le n$. -/)]
theorem ttHyps_of_mem {H : List (FJudgement V)} {t : List (FStep V)} {c n : ℕ}
    {X : List V} {Γ Δ : List (FAtom V)} (hchk : FCert.check H t = true)
    (hd : FCert.depth t ≤ c) (hcost : FCert.cost t ≤ n) (hmem : FStep.ax (.tt X Γ Δ) ∈ t) :
    FAxiom.ttOK X Γ Δ = true ∧ (FAxiom.tt X Γ Δ).judgement.depth ≤ c ∧
      2 ^ X.length ≤ n := by
  obtain ⟨E, hok⟩ := FCert.exists_ok_of_checkFrom hchk _ hmem
  refine ⟨hok, (FCert.depth_le_of_mem hmem).trans hd, ?_⟩
  exact ((FStep.pow_ttVars_le_cost (.ax (.tt X Γ Δ) : FStep V)).trans
    (FCert.cost_le_of_mem hmem)).trans hcost

end Accepted

/-! ### The realized statement -/

/-- **Truth-table axioms compile, with a named generator.** -/
@[blueprint "uni:compile-tt-realized"
  (statement := /-- \emph{(TT) compiles, uniformly.} For every $c$ there is $K$ such that for
    every truth-table axiom $(X;\Gamma;\Delta)$ on first-order data that passes the truth-table
    check, whose judgement has operation depth at most $c$, and every pad $n\ge2^{|X|}$, the
    generator $\mathrm{ttGen}_{c,n}(X;\Gamma;\Delta)$ realizes the sequent
    $[\![\Gamma\Rightarrow\Delta]\!]$ of the constructed arithmetic package with depth
    $D(d_0,c)$ and size $K\cdot\mathrm{cost}^K$, $\mathrm{cost}=2^{|X|}\mathrm{wt}$ (the bounds of
    the library's Lemma). -/)]
theorem compile_tt_realized (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (X : List V)
    (Γ Δ : List (FAtom V)) (n : ℕ), FAxiom.ttOK X Γ Δ = true →
    (FAxiom.tt X Γ Δ).judgement.depth ≤ c → 2 ^ X.length ≤ n →
    PTK.Realizes (ttGen c n X Γ Δ) ∅ (compileDepth ArithImpl.arithPackage.d₀ c)
      (K * (FAxiom.tt X Γ Δ).cost ^ K) (encJN c ⟨Γ, Δ⟩) := by
  /-- Step 1. The constant of the size bound of the sequents of depth $\le c$, as in
  `compile\_tt`. -/
  obtain ⟨K₀, hK₀⟩ := size_encJ_le ArithImpl.arithPackage c
  refine ⟨89 * K₀ ^ 5 + 5 * K₀ + 2, fun V _ X Γ Δ n hok hc hn => ?_⟩
  /-- Step 2. Under the hypotheses the cap is the identity and the encodings at depth $c$
  are the library's: the generator is the flat small-tautology generator on
  $\mathrm{dedup}(X)$ and the sequent $[\![J]\!]$ of the translated judgement $J$. -/
  set J : FJudgement V := ⟨Γ, Δ⟩ with hJ
  have hc' : J.toJ.depth ≤ c := by rw [FJudgement.depth_toJ]; exact hc
  have henc : encJN c J = encJ ArithImpl.arithPackage.toArithTemplates J.toJ := encJN_eq hc
  have hgen : ttGen c n X Γ Δ = PTK.tautNodupGenFlat (dedupVars X) (encJN c J).ante
      (encJN c J).succ := by
    rw [ttGen, capVars_eq hn]
    rfl
  rw [hgen, henc]
  /-- Step 3. The sequent is valid and its variables lie in $X$ (`ttOK\_valid`,
  `varsList\_map\_encAtom\_subset`); the flat lemma on the list without repetitions gives depth
  $\max(\mathrm{dp},1)$ and the size of the nodup form. -/
  have hval := valid_encJ ArithImpl.arithPackage (FAxiom.ttOK_valid hok)
  have hder := PTK.Realizes.of_valid_nodup_flat (hyps := (∅ : Set (Sequent V)))
    (nodup_dedupVars X)
    (List.Subset.trans (varsList_map_encAtom_subset ArithImpl.arithPackage.toArithTemplates
      (FAxiom.ttOK_ante hok)) (subset_dedupVars X))
    (List.Subset.trans (varsList_map_encAtom_subset ArithImpl.arithPackage.toArithTemplates
      (FAxiom.ttOK_succ hok)) (subset_dedupVars X)) hval
  /-- Step 4. The bounds: $\max(\mathrm{dp},1)\le D(d_0,c)$ (`depth\_encJ\_le`, and
  $D(d_0,c)\ge8$); the size by `tautSize\_le` ($|\mathrm{dedup}(X)|\le|X|$) and
  `tt\_size\_le`. -/
  have hdep := depth_encJ_le ArithImpl.arithPackage hc'
  have hN := Sequent.size_pos (encJ ArithImpl.arithPackage.toArithTemplates J.toJ)
  have hcost : (FAxiom.tt X Γ Δ).cost = 2 ^ X.length * J.toJ.weight := by
    rw [FJudgement.weight_toJ]; rfl
  refine hder.mono_bounds (max_le hdep (by rw [compileDepth]; omega)) ?_
  rw [hcost]
  exact (PTK.tautSize_le (length_dedupVars_le X) hN).trans
    (tt_size_le X.length J.toJ.one_le_weight (hK₀ V J.toJ hc'))

/-- The library's form: the translated axiom compiles, for the constructed arithmetic
package. -/
@[blueprint "uni:compile-tt-fo"
  (statement := /-- For every $c$ there is $K$ such that every admissible truth-table axiom on
    first-order data, translated to the certified calculus, compiles with constant $K$ (the
    form of the library's Lemma for the constructed arithmetic package); the derivation is the
    one of $\mathrm{ttGen}$. -/)]
theorem compile_tt_fo (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (X : List V)
    (Γ Δ : List (FAtom V)) (h : (FAxiom.tt X Γ Δ).ok = true),
    AxiomCompiles ArithImpl.arithPackage c K ((FAxiom.tt X Γ Δ).toAxiom h) := by
  obtain ⟨K, hK⟩ := compile_tt_realized c
  refine ⟨K, fun V _ X Γ Δ h hc => ?_⟩
  rw [FAxiom.judgement_toAxiom] at hc ⊢
  rw [FJudgement.depth_toJ] at hc
  rw [FAxiom.cost_toAxiom, ← tpl_eq, ← encJN_eq (k := c) hc]
  exact (hK V X Γ Δ _ h hc le_rfl).derives

end Cert

end TC0SubExp
