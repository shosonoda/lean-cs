import TC0SubExp.ArithImpl.AddLaws
import TC0SubExp.ArithImpl.SumSem
import TC0SubExp.ArithImpl.SumLawDefs

/-!
# The iterated-addition package: the counting layer

Theorem module, first of three (`SumLawsCount` ← `SumLawsUnsigned` ← `SumLaws`): the
derivability of the five laws of `TC0SubExp.ArithImpl.SumLawDefs` that connect threshold
counting with binary numbers. All five are proved (no `sorry`); nine small lemmas about sizes,
depths, lengths and inequalities (kind (ii) of the recipe, each with `-- HINT:` lines above it)
were left as holes and filled by the fill pipeline.

1. `exactCoverLaw_derivable`: some count is exact, `⟹ exact 0 As, …, exact ℓ As` (an unrolled
   induction with growing succedents; derivation of depth `e + 5`);
2. `tallyValLaw_derivable`: the tally of a list with a known count is that count in binary
   (every threshold is decided by monotonicity; each disjunct of a tally bit is proved or
   refuted; depth `e + 5`);
3. `wblockCountLaw_derivable`: the count of a list extended by a weighted block of known
   value (a chain over the entries of the block with the cons rules of the threshold
   connective, `Derives.count_thr_append`; depth `e + 1`);
4. `ofNatAddLaw_derivable`: addition of constants (evaluation of closed formulas,
   `Derives.count_of_closed`; depth `8`);
5. `tallyAddLaw_derivable`: **tallies add**, `tally As + block ≡_{2b} tally (wblock ++ As)`
   without carry out: the one law that the windows of the next file need. It is a flat case
   distinction over the `(ℓ + 1) 2^b` states of a window (the count `v` of the list and the
   value `ξ` of the block; `DerivesEach.by_cases_range₂` of `LawCalc`, with the cover 1 of
   the exact counts and the cover `tallyAdd_cover_derives` of the minterms of the block); in
   a state (`tallyAdd_case_derivesEach`) both sides are constants by 2 and 3, and 4 evaluates
   the sum (depth `e + 19`, from the congruence of addition at the tallies).

## Form of the statements

As in `TC0SubExp.ArithImpl.AddLawsUnsigned`: operands whose formulas have size `≤ M` and depth
`≤ e`; a law is derivable with depth `e + K` (`K` an explicit constant of the law, with a
margin of at least `2` over the derivation) and size `c · ((N + 1)(M + 1))^c` for a constant
`c` of the law, where `N` is the sum of the horizon `n`, of the number `m` of operands and of
`2^b` for the block length `b`. A list `As` of formulas is bounded by
`∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e`; the bit sequences of a list `Xs` are bounded up to the
position `n + 2 b` (the tally of a block reads the whole block). Side conditions on the
parameters (`ℓ + 2^b ≤ 2^(2b)`, `m + 1 ≤ 2^b`, `ξ < 2^b`, …) are hypotheses of the
statements; without them the laws are not valid (negative controls in `SumTest`).

## Helpers of general use

Marked `-- GENERAL:` (to be moved to `TC0SubExp.ArithImpl.LawCalc`; the names carry the name of
a law of this file to avoid clashes until then): `Derives.count_dichotomy`,
`DerivesEach.count_dichotomy` (a case distinction in Lean between derivations of different
sizes; the sizes add up); `tallyVal_ofNat_true`, `tallyVal_ofNat_false`, `tallyVal_ofNat_bdd`
(the bits of a constant); `Derives.count_orL_range` (refuting a disjunction over an indexed
family); `Derives.count_of_iff_ofNat`, `DerivesEach.count_iff_ofNat` (a formula has a known
truth value iff it is equivalent to a constant bit); `Derives.count_thr_append`,
`Derives.count_thr_wblock` (the count of a list extended by formulas with known truth
values); `ofNatAdd_vars_of_subst`, `Derives.count_of_closed` (evaluation of closed formulas);
`Derives.count_of_literal`.

Every law is tested for validity on all assignments for small parameters in
`TC0SubExp.ArithImpl.SumTest`. The toolkit and the recipe for the proofs are in the
module docstring of `TC0SubExp.ArithImpl.LawCalc`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### General helpers -/

section General

variable {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ : ℕ}

-- GENERAL: (suggested name `Derives.of_dichotomy`) a case distinction in Lean between two
-- derivations of different sizes; the sizes add up, so that no size has to be written.
@[blueprint "aux:arithimpl-sumc-derives-dichotomy"
  (statement := /-- \emph{Two derivations for the two cases of a proposition.} If the sequent
    $S$ is derivable with size $s_1$ when $p$ holds and with size $s_2$ when $p$ fails (depth
    $d$), then $S$ is derivable with depth $d$ and size $s_1+s_2$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.count_dichotomy (p : Prop) {S : Sequent V}
    (h₁ : p → Derives hyps d s₁ S) (h₂ : ¬p → Derives hyps d s₂ S) :
    Derives hyps d (s₁ + s₂) S := by
  by_cases hp : p
  · exact (h₁ hp).mono_bounds le_rfl (Nat.le_add_right _ _)
  · exact (h₂ hp).mono_bounds le_rfl (Nat.le_add_left _ _)

-- GENERAL: (suggested name `DerivesEach.of_dichotomy`)
@[blueprint "aux:arithimpl-sumc-each-dichotomy"
  (statement := /-- \emph{Two derivations for the two cases of a proposition, for a list of
    sequents.} If each sequent of $L$ is derivable with size $s_1$ when $p$ holds and with
    size $s_2$ when $p$ fails, then each sequent of $L$ is derivable with size $s_1+s_2$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.count_dichotomy (p : Prop) {Ps : List (Sequent V)}
    (h₁ : p → DerivesEach hyps d s₁ Ps) (h₂ : ¬p → DerivesEach hyps d s₂ Ps) :
    DerivesEach hyps d (s₁ + s₂) Ps :=
  fun P hP => Derives.count_dichotomy p (fun hp => h₁ hp P hP) (fun hp => h₂ hp P hP)

end General

/-! ### Some count is exact -/

section ExactCover

variable {V : Type u}

/-- The step of the exact cover: `a ⟹ a ∧ ¬b, b` (at `a = thr v As`, `b = thr (v + 1) As`:
if at least `v` formulas are true, exactly `v` are or at least `v + 1` are). -/
@[blueprint "aux:arithimpl-sumc-exactcoversteplaw"
  (statement := /-- The law (without hypotheses) $\vdash(a\Rightarrow a\wedge\neg b,\ b)$ over
    two formulas. -/)]
def exactCoverStepLaw (a b : Formula V) : Law V where
  hyps := []
  concl := [[a] ⟹ [Formula.and [a, neg b], b]]

/-! #### (i) Validity -/

@[blueprint "aux:arithimpl-sumc-exactcoversteplaw-valid"
  (statement := /-- The step law of the exact cover is valid over two atoms. -/)]
theorem exactCoverStepLaw_valid : (exactCoverStepLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) Instances -/

@[blueprint "aux:arithimpl-sumc-exactcoversteplaw-subst"
  (statement := /-- The step law of the exact cover at the formulas $a,b$ is the instance of
    the abstract law under the substitution of these formulas for the atoms $0,1$. -/)]
theorem exactCoverStepLaw_subst (a b : Formula V) :
    (exactCoverStepLaw (var 0) (var 1) : Law (Fin 2)).subst ![a, b] = exactCoverStepLaw a b :=
  rfl

/-! #### The cut with the line of the invariant -/

@[blueprint "aux:arithimpl-sumc-exactcover-cut"
  (statement := /-- \emph{The structural part of the step.} With
    $C_u=C_u(\mathbf A)$ and $T_u=T_{\ell,u}(\mathbf A)$: from
    $\mathsf{PTK}[D,s_1]\vdash_{\mathcal H}\ \Rightarrow T_v,C_0,\dots,C_{v-1}$ and
    $\mathsf{PTK}[D,s_2]\vdash_{\mathcal H}T_v\Rightarrow C_v,T_{v+1}$ infer
    $\mathsf{PTK}[D,\ s_1+s_2+5L]\vdash_{\mathcal H}\ \Rightarrow T_{v+1},C_0,\dots,C_v$, if
    the conclusion has depth $\le D$ and size $\le L$ and $|T_v|\le L$ (one cut on
    $T_v$). -/)]
theorem exactCover_cut {hyps : Set (Sequent V)} (As : List (Formula V)) (v : ℕ)
    {D s₁ s₂ L : ℕ}
    (h₁ : Derives hyps D s₁ ([] ⟹ thr v As :: (List.range v).map fun u => Formula.exact u As))
    (h₂ : Derives hyps D s₂ ([thr v As] ⟹ [Formula.exact v As, thr (v + 1) As]))
    (hd : ([] ⟹ thr (v + 1) As :: (List.range (v + 1)).map fun u =>
      Formula.exact u As).depth ≤ D)
    (hL : ([] ⟹ thr (v + 1) As :: (List.range (v + 1)).map fun u =>
      Formula.exact u As).size ≤ L)
    (hA : (thr v As).size ≤ L) :
    Derives hyps D (s₁ + s₂ + 5 * L)
      ([] ⟹ thr (v + 1) As :: (List.range (v + 1)).map fun u => Formula.exact u As) :=
  Derives.cut_le (Γ₁ := []) (Δ₁ := (List.range v).map fun u => Formula.exact u As) (Γ₂ := [])
    (Δ₂ := [Formula.exact v As, thr (v + 1) As]) h₁ h₂ (List.Subset.refl _)
    (List.Subset.refl _)
    (fun A hA => List.mem_cons_of_mem _ (by
      rw [List.range_succ, List.map_append]
      exact List.mem_append_left _ hA))
    (fun A hA => by
      rcases List.mem_cons.1 hA with rfl | hA
      · exact List.mem_cons_of_mem _
          (List.mem_map.2 ⟨v, List.mem_range.2 (Nat.lt_succ_self v), rfl⟩)
      · rw [List.mem_singleton.1 hA]
        exact List.mem_cons_self)
    hd hL hA

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-sumc-exactcover-list-bdd"
  (statement := /-- A list $\mathbf A$ of at most $n$ formulas of size $\le M$ and depth
    $\le e$ has total size $\le nM$ and depth $\le e$. -/)]
theorem exactCover_list_bdd {As : List (Formula V)} {n M e : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) :
    sizeList As ≤ n * M ∧ depthList As ≤ e := by
  refine ⟨?_, depthList_le_iff.2 fun A hA => (hAs A hA).2⟩
  have h := sizeList_map_le As id (M := M) fun A hA => (hAs A hA).1
  rw [List.map_id] at h
  exact h.trans (Nat.mul_le_mul_right M hn)

@[blueprint "aux:arithimpl-sumc-exactcover-thr-bdd"
  (statement := /-- For a list $\mathbf A$ of at most $n$ formulas of size $\le M$ and depth
    $\le e$, every threshold formula $T_{\ell,j}(\mathbf A)$ has size $\le nM+1$ and depth
    $\le e+1$. -/)]
theorem exactCover_thr_bdd {As : List (Formula V)} {n M e : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) (j : ℕ) :
    (thr j As).size ≤ n * M + 1 ∧ (thr j As).depth ≤ e + 1 := by
  have h := exactCover_list_bdd hAs hn
  rw [size_thr, depth_thr]
  omega

-- HINT: same shape as `exactCover_thr_bdd` above: start from
-- HINT: `exactCover_list_bdd (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) :
-- HINT:   sizeList As ≤ n * M ∧ depthList As ≤ e`, rewrite the size and the depth of the formula,
-- HINT: finish with `omega`. What differs: the formula is `Formula.exact j As`, which is by
-- HINT: definition `Formula.and [thr j As, neg (thr (j + 1) As)]`, a threshold formula with the
-- HINT: two arguments `thr j As` and `neg (thr (j + 1) As)` (unfold `Formula.exact` first); the
-- HINT: rewriting needs `size_thr`, `size_neg`, `sizeList_cons`, `sizeList_nil`, `depth_thr`,
-- HINT: `depth_neg`, `depthList_cons`, `depthList_nil` (with `simp only`, not `rw`). Count: the
-- HINT: size is `(S + 1) + (S + 1 + 1) + 1` with `S = sizeList As ≤ n * M`; the depth is
-- HINT: `max (e + 1) (e + 2) + 1`.
@[blueprint "aux:arithimpl-sumc-exactcover-exact-bdd"
  (statement := /-- For a list $\mathbf A$ of at most $n$ formulas of size $\le M$ and depth
    $\le e$, every exact-count formula $C_j(\mathbf A)$ has size $\le 2nM+4$ and depth
    $\le e+3$. -/)]
theorem exactCover_exact_bdd {As : List (Formula V)} {n M e : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) (j : ℕ) :
    (Formula.exact j As).size ≤ 2 * (n * M) + 4 ∧ (Formula.exact j As).depth ≤ e + 3 := by
  have h := exactCover_list_bdd hAs hn
  unfold Formula.exact
  simp only [sizeList_cons, sizeList_nil, size_thr, size_neg, depthList_cons, depthList_nil,
    depth_thr, depth_neg]
  omega

@[blueprint "aux:arithimpl-sumc-exactcover-atoms"
  (statement := /-- For a list $\mathbf A$ of at most $n$ formulas of size $\le M$ and depth
    $\le e$: two threshold formulas $T_{\ell,u}(\mathbf A)$, $T_{\ell,u'}(\mathbf A)$ (the atoms
    of the steps about exact counts) have size $\le nM+1$ and depth $\le e+1$. -/)]
theorem exactCover_atoms {As : List (Formula V)} {n M e : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) (u u' : ℕ) :
    ∀ w, (![thr u As, thr u' As] w).size ≤ n * M + 1 ∧
      (![thr u As, thr u' As] w).depth ≤ e + 1 :=
  bdd_vecCons (exactCover_thr_bdd hAs hn u) <|
    bdd_vecCons (exactCover_thr_bdd hAs hn u') bdd_vecEmpty

@[blueprint "aux:arithimpl-sumc-exactcoverinv-bdd"
  (statement := /-- For a list $\mathbf A$ of at most $n$ formulas of size $\le M$ and depth
    $\le e$ and $i\le n+1$: the sequent $\Rightarrow T_i,C_0,\dots,C_{i-1}$ has depth $\le e+3$
    and size $\le nM+1+(n+1)(2nM+4)+1$. -/)]
theorem exactCoverInv_bdd {As : List (Formula V)} {n M e i : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) (hi : i ≤ n + 1) :
    ([] ⟹ thr i As :: (List.range i).map fun u => Formula.exact u As).depth ≤ e + 3 ∧
      ([] ⟹ thr i As :: (List.range i).map fun u => Formula.exact u As).size ≤
        n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1 := by
  have h₁ := exactCover_thr_bdd hAs hn i
  have h₂ := sizeList_depthList_range_map_le (X := fun u => Formula.exact u As) (n := n + 1)
    (M := 2 * (n * M) + 4) (e := e + 3) (fun k _ => exactCover_exact_bdd hAs hn k) hi
  exact ⟨by seq_arith, by seq_arith⟩

end ExactCover

-- PLAN (carried out). `ℓ := As.length`, `E v := Formula.exact v As`.
-- Unrolled induction over `v ≤ ℓ + 1` with growing succedents (as in `ultNonzeroLaw`):
--   `Inv v := [[] ⟹ thr v As :: [E 0, …, E (v-1)]]`.
-- Base: `Derives.thr_zero As`. Step: the valid 2-atom law `exactCoverStepLaw`,
--   `⊢ (a ⟹ Formula.and [a, neg b], b)`
-- at `a ↦ thr v As`, `b ↦ thr (v+1) As` (it is `thr v As ⟹ E v, thr (v+1) As`) and one cut on
-- `thr v As` with the line of `Inv v` (`exactCover_cut`; the succedents have up to `ℓ + 2`
-- formulas of size `≤ 2 ℓ M + 4`).
-- End: cut `thr (ℓ+1) As` of `Inv (ℓ+1)` with `Derives.thr_of_length_lt`.
-- Depth: `E v` has depth `e + 3`; the step: `2 + 2 + (e + 1)`.
@[blueprint "lem:arith-sum-exactcover-derivable"
  (statement := /-- \emph{Some count is exact, in PTK:} for a list $\mathbf A$ of $\ell$
    formulas of size $\le M$ and depth $\le e$, the sequent
    $\Rightarrow C_0(\mathbf A),\dots,C_\ell(\mathbf A)$ is derivable with depth $e+7$ and size
    $c\,((\ell+1)(M+1))^c$. -/)]
theorem exactCoverLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (As : List (Formula V)) (M e : ℕ),
    (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (exactCoverLaw As).Derivable (e + 7) (c * ((As.length + 1) * (M + 1)) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} As M e hAs => ?main⟩
  case main =>
    /-- The horizon is the length $n=\ell$ of the list; all budgets are expressions in $n$
    and $M$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = As.length := ⟨_, rfl⟩
    rw [← hn]
    refine Law.Derivable.of_le ?core le_rfl (hc n M)
    have hℓ : As.length ≤ n := hn.ge
    /-- Notation: $T_v=T_{\ell,v}(\mathbf A)$, $C_v=C_v(\mathbf A)=T_v\wedge\neg T_{v+1}$. The
    invariant at $v\le n+1$ is the sequent $\Rightarrow T_v,C_0,\dots,C_{v-1}$ ("at least $v$
    are true, or the count is one of $0,\dots,v-1$"); the succedents grow with $v$, the
    budget is $L=nM+1+(n+1)(2nM+4)+1$. The derivation has depth $e+5$. -/
    let H : Set (Sequent V) := {H | H ∈ (exactCoverLaw As).hyps}
    let Inv : ℕ → List (Sequent V) := fun v =>
      [[] ⟹ thr v As :: (List.range v).map fun u => Formula.exact u As]
    have bL := exactCover_list_bdd hAs hℓ
    have hline : ∀ i k, i ≤ k → k ≤ n + 1 →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 7) _
          [[] ⟹ thr i As :: (List.range i).map fun u => Formula.exact u As] :=
      fun i k hik hk =>
        (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 3)
          (s := n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1) hik
          (fun P hP => by
            rw [List.mem_singleton.1 hP]
            exact (exactCoverInv_bdd hAs hℓ (hik.trans hk)).1)
          (fun P hP => by
            rw [List.mem_singleton.1 hP]
            exact (exactCoverInv_bdd hAs hℓ (hik.trans hk)).2)).mono_depth
    /-- Base: $\Rightarrow T_0$ is an initial sequent. -/
    have h0 : DerivesEach H (e + 7) _ (Inv 0) :=
      DerivesEach.single ((Derives.thr_zero As).mono_bounds (d' := e + 7) (s' := n * M + 2)
        (by omega) (by omega))
    /-- Step ($v\le n$), propositional part: the step law at $a=T_v$, $b=T_{v+1}$ gives
    $T_v\Rightarrow C_v,T_{v+1}$. -/
    have hS : ∀ i < n + 1, DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 7) _
        [[thr i As] ⟹ [Formula.exact i As, thr (i + 1) As]] := fun i _ =>
      Law.step_of_abstract _ exactCoverStepLaw_valid (k := 4) (by decide) _
        (exactCoverStepLaw_subst (thr i As) (thr (i + 1) As)) (exactCover_atoms hAs hℓ i (i + 1))
        (by omega) DerivesEach.nil
    /-- Step ($v\le n$), structural part: $T_v$ is cut with the line of $\mathrm{Inv}_v$. -/
    have hstep : ∀ i < n + 1,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 7) _ (Inv (i + 1)) := fun i hi =>
      DerivesEach.single (exactCover_cut As i
        (L := n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1)
        (hline i i le_rfl (Nat.le_of_lt hi)).head (hS i hi).head
        ((exactCoverInv_bdd hAs hℓ (Nat.succ_le_of_lt hi)).1.trans (by omega))
        (exactCoverInv_bdd hAs hℓ (Nat.succ_le_of_lt hi)).2
        ((exactCover_thr_bdd hAs hℓ i).1.trans (by omega)))
    /-- End: $T_{n+1}\Rightarrow$ is an initial sequent ($n+1>\ell$); it is cut with the line
    of $\mathrm{Inv}_{n+1}$. -/
    have hend : Derives (H ∪ {P | ∃ j ≤ n + 1, P ∈ Inv j}) (e + 7) (n * M + 2)
        ([thr (n + 1) As] ⟹ []) :=
      (Derives.thr_of_length_lt (As := As) (j := n + 1) (by omega)).mono_bounds (by omega)
        (by omega)
    have hlast : Derives (H ∪ {P | ∃ j ≤ n + 1, P ∈ Inv j}) (e + 7) _
        ([] ⟹ (List.range (n + 1)).map fun u => Formula.exact u As) :=
      Derives.cut_le (Γ₁ := []) (Δ₁ := (List.range (n + 1)).map fun u => Formula.exact u As)
        (Γ₂ := []) (Δ₂ := []) (L := n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1)
        (hline (n + 1) (n + 1) le_rfl le_rfl).head hend (List.Subset.refl _)
        (List.Subset.refl _) (List.Subset.refl _) (List.nil_subset _)
        (by
          have h := (exactCoverInv_bdd hAs hℓ (i := n + 1) le_rfl).1
          seq_arith)
        (by
          have h := (exactCoverInv_bdd hAs hℓ (i := n + 1) le_rfl).2
          seq_arith)
        ((exactCover_thr_bdd hAs hℓ (n + 1)).1.trans (by omega))
    /-- Assembly: the unrolled induction over $v=0,\dots,n+1$ with one sequent per
    invariant. -/
    have fin := DerivesEach.of_invariant Inv (n + 1) (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
      (DerivesEach.single hlast)
    have hconcl : (exactCoverLaw As).concl =
        [[] ⟹ (List.range (n + 1)).map fun u => Formula.exact u As] := by rw [hn]; rfl
    rw [Law.derivable_iff_derivesEach, hconcl]
    exact fin
  case hf => poly_bdd

/-! ### The tally of a known count -/

section TallyVal

variable {V : Type u}

/-! #### The binary digits of a count (arithmetic) -/

@[blueprint "aux:arithimpl-sumc-tallyval-true-index"
  (statement := /-- If $v\le\ell$ has the binary digit $1$ at position $k$, then
    $j_0=\lfloor\lfloor v/2^k\rfloor/2\rfloor$ satisfies
    $j_0<\lfloor(\lfloor\ell/2^k\rfloor+1)/2\rfloor$ and
    $(2j_0+1)2^k\le v<(2j_0+2)2^k$: the disjunct $j_0$ of the $k$-th tally bit is the one
    that is true for the count $v$. -/)]
theorem tallyVal_true_index {ℓ v k : ℕ} (hv : v ≤ ℓ) (hb : v.testBit k = true) :
    v / 2 ^ k / 2 < (ℓ / 2 ^ k + 1) / 2 ∧ (2 * (v / 2 ^ k / 2) + 1) * 2 ^ k ≤ v ∧
      v < (2 * (v / 2 ^ k / 2) + 2) * 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
  have hq : v / 2 ^ k ≤ ℓ / 2 ^ k := Nat.div_le_div_right hv
  have e1 : 2 * (v / 2 ^ k / 2) + 1 = v / 2 ^ k := by omega
  have e2 : 2 * (v / 2 ^ k / 2) + 2 = v / 2 ^ k + 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [e1]
    exact Nat.div_mul_le_self v (2 ^ k)
  · rw [e2, Nat.mul_comm]
    exact Nat.lt_mul_div_succ v hpos

@[blueprint "aux:arithimpl-sumc-tallyval-false-index"
  (statement := /-- If $v$ has the binary digit $0$ at position $k$ and $(2j+1)2^k\le v$, then
    $(2j+2)2^k\le v$: no disjunct of the $k$-th tally bit is true for the count $v$. -/)]
theorem tallyVal_false_index {v k : ℕ} (hb : v.testBit k = false) (j : ℕ)
    (h : (2 * j + 1) * 2 ^ k ≤ v) : (2 * j + 2) * 2 ^ k ≤ v := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hb
  have h1 : 2 * j + 1 ≤ v / 2 ^ k := (Nat.le_div_iff_mul_le hpos).2 h
  have h2 : 2 * j + 2 ≤ v / 2 ^ k := by omega
  exact (Nat.mul_le_mul_right _ h2).trans (Nat.div_mul_le_self v (2 ^ k))

@[blueprint "aux:arithimpl-sumc-tallyval-range-le"
  (statement := /-- The $k$-th tally bit of a list of $\ell$ formulas has at most $\ell$
    disjuncts: $\lfloor(\lfloor\ell/2^k\rfloor+1)/2\rfloor\le\ell$. -/)]
theorem tallyVal_range_le (ℓ k : ℕ) : (ℓ / 2 ^ k + 1) / 2 ≤ ℓ := by
  have h : ℓ / 2 ^ k ≤ ℓ := Nat.div_le_self _ _
  omega

/-! #### The schemas: an exact count from the truth values of two thresholds -/

/-- From `⟹ a` and `b ⟹` conclude `⟹ a ∧ ¬b`. -/
@[blueprint "aux:arithimpl-sumc-tallyvaltruelaw"
  (statement := /-- The law $(\Rightarrow a),\ (b\Rightarrow)\vdash(\Rightarrow a\wedge\neg b)$
    over two formulas. -/)]
def tallyValTrueLaw (a b : Formula V) : Law V where
  hyps := [[] ⟹ [a], [b] ⟹ []]
  concl := [[] ⟹ [Formula.and [a, neg b]]]

/-- From `a ⟹` conclude `a ∧ ¬b ⟹`. -/
@[blueprint "aux:arithimpl-sumc-tallyvalfalselaw"
  (statement := /-- The law $(a\Rightarrow)\vdash(a\wedge\neg b\Rightarrow)$ over two
    formulas. -/)]
def tallyValFalseLaw (a b : Formula V) : Law V where
  hyps := [[a] ⟹ []]
  concl := [[Formula.and [a, neg b]] ⟹ []]

/-- From `⟹ b` conclude `a ∧ ¬b ⟹`. -/
@[blueprint "aux:arithimpl-sumc-tallyvalfalselaw-right"
  (statement := /-- The law $(\Rightarrow b)\vdash(a\wedge\neg b\Rightarrow)$ over two
    formulas. -/)]
def tallyValFalseLaw' (a b : Formula V) : Law V where
  hyps := [[] ⟹ [b]]
  concl := [[Formula.and [a, neg b]] ⟹ []]

@[blueprint "aux:arithimpl-sumc-tallyvaltruelaw-valid"
  (statement := /-- The law $(\Rightarrow a),(b\Rightarrow)\vdash(\Rightarrow a\wedge\neg b)$
    is valid over two atoms. -/)]
theorem tallyValTrueLaw_valid : (tallyValTrueLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-sumc-tallyvalfalselaw-valid"
  (statement := /-- The law $(a\Rightarrow)\vdash(a\wedge\neg b\Rightarrow)$ is valid over two
    atoms. -/)]
theorem tallyValFalseLaw_valid : (tallyValFalseLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-sumc-tallyvalfalselaw-right-valid"
  (statement := /-- The law $(\Rightarrow b)\vdash(a\wedge\neg b\Rightarrow)$ is valid over two
    atoms. -/)]
theorem tallyValFalseLaw'_valid : (tallyValFalseLaw' (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-sumc-tallyvaltruelaw-subst"
  (statement := /-- The law $(\Rightarrow a),(b\Rightarrow)\vdash(\Rightarrow a\wedge\neg b)$
    at the formulas $a,b$ is the instance of the abstract law. -/)]
theorem tallyValTrueLaw_subst (a b : Formula V) :
    (tallyValTrueLaw (var 0) (var 1) : Law (Fin 2)).subst ![a, b] = tallyValTrueLaw a b := rfl

@[blueprint "aux:arithimpl-sumc-tallyvalfalselaw-subst"
  (statement := /-- The law $(a\Rightarrow)\vdash(a\wedge\neg b\Rightarrow)$ at the formulas
    $a,b$ is the instance of the abstract law. -/)]
theorem tallyValFalseLaw_subst (a b : Formula V) :
    (tallyValFalseLaw (var 0) (var 1) : Law (Fin 2)).subst ![a, b] = tallyValFalseLaw a b := rfl

@[blueprint "aux:arithimpl-sumc-tallyvalfalselaw-right-subst"
  (statement := /-- The law $(\Rightarrow b)\vdash(a\wedge\neg b\Rightarrow)$ at the formulas
    $a,b$ is the instance of the abstract law. -/)]
theorem tallyValFalseLaw'_subst (a b : Formula V) :
    (tallyValFalseLaw' (var 0) (var 1) : Law (Fin 2)).subst ![a, b] = tallyValFalseLaw' a b :=
  rfl

/-! #### Constant bits -/

-- GENERAL: (suggested name `BitSeq.ofNat_derives_of_testBit`)
@[blueprint "aux:arithimpl-sumc-tallyval-ofnat-true"
  (statement := /-- If $c$ has the binary digit $1$ at position $i$, the sequent
    $\Rightarrow\underline c_i$ is an initial sequent ($\underline c_i$ is the formula
    $\top$): it is derivable with depth $1$ and size $2$. -/)]
theorem tallyVal_ofNat_true {hyps : Set (Sequent V)} {c i : ℕ} (h : c.testBit i = true) :
    Derives hyps 1 2 ([] ⟹ [(BitSeq.ofNat c : BitSeq V) i]) := by
  have e : (BitSeq.ofNat c : BitSeq V) i = Formula.top := by simp [BitSeq.ofNat, h]
  rw [e]
  exact (Derives.thr_zero ([] : List (Formula V))).mono_bounds (by simp) (by simp)

-- GENERAL: (suggested name `BitSeq.ofNat_derives_of_not_testBit`)
@[blueprint "aux:arithimpl-sumc-tallyval-ofnat-false"
  (statement := /-- If $c$ has the binary digit $0$ at position $i$, the sequent
    $\underline c_i\Rightarrow$ is an initial sequent ($\underline c_i$ is the formula
    $\bot$): it is derivable with depth $1$ and size $2$. -/)]
theorem tallyVal_ofNat_false {hyps : Set (Sequent V)} {c i : ℕ} (h : c.testBit i = false) :
    Derives hyps 1 2 ([(BitSeq.ofNat c : BitSeq V) i] ⟹ []) := by
  have e : (BitSeq.ofNat c : BitSeq V) i = Formula.bot := by simp [BitSeq.ofNat, h]
  rw [e]
  exact Derives.bot_nil

-- GENERAL: (suggested name `BitSeq.bdd_ofNat`)
@[blueprint "aux:arithimpl-sumc-tallyval-ofnat-bdd"
  (statement := /-- Every bit of a constant bit sequence $\underline c$ has size $1$ and
    depth $1$. -/)]
theorem tallyVal_ofNat_bdd (c i : ℕ) :
    ((BitSeq.ofNat c : BitSeq V) i).size ≤ 1 ∧ ((BitSeq.ofNat c : BitSeq V) i).depth ≤ 1 := by
  unfold BitSeq.ofNat
  split <;> simp

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-sumc-tallyval-tallybit-bdd"
  (statement := /-- For a list $\mathbf A$ of at most $n$ formulas of size $\le M$ and depth
    $\le e$, every tally bit $\mathrm{tb}_k(\mathbf A)$ has size $\le n(2nM+4)+1$ and depth
    $\le e+4$. -/)]
theorem tallyVal_tallyBit_bdd {As : List (Formula V)} {n M e : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) (k : ℕ) :
    (tallyBit As k).size ≤ n * (2 * (n * M) + 4) + 1 ∧ (tallyBit As k).depth ≤ e + 4 := by
  have h := exactCover_list_bdd hAs hn
  have h₁ := size_tallyBit_le As k
  have h₂ := depth_tallyBit_le As k
  have h₃ : As.length * (2 * sizeList As + 4) ≤ n * (2 * (n * M) + 4) :=
    Nat.mul_le_mul hn (by omega)
  omega

/-! #### A disjunction over an indexed family -/

-- GENERAL: (suggested name `Derives.orL_range`) the form of `Derives.orL_uniform` for a
-- disjunction over `E 0, …, E (N - 1)`, with empty contexts.
@[blueprint "aux:arithimpl-sumc-orl-range"
  (statement := /-- \emph{Refuting a disjunction over an indexed family.} If
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}E_j\Rightarrow$ for all $j<N$, $N\le m$, and the
    disjunction $\bigvee_{j<N}E_j$ has depth $\le d$ and size $\le L$, then
    $\mathsf{PTK}[d,\ m\,t+L+1]\vdash_{\mathcal H}\bigvee_{j<N}E_j\Rightarrow{}$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.count_orL_range {hyps : Set (Sequent V)}
    (E : ℕ → Formula V) {N m L d t : ℕ} (h : ∀ j < N, Derives hyps d t ([E j] ⟹ []))
    (hm : N ≤ m) (hd : (Formula.or ((List.range N).map E)).depth ≤ d)
    (hL : (Formula.or ((List.range N).map E)).size ≤ L) :
    Derives hyps d (m * t + (L + 1)) ([Formula.or ((List.range N).map E)] ⟹ []) :=
  Derives.orL_uniform (Γ := []) (Δ := [])
    (fun A hA => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
      exact h j (List.mem_range.1 hj))
    (by simpa using hm)
    (by simpa [Sequent.depth_mk] using hd)
    (by simpa [Sequent.size_mk] using hL)

end TallyVal

-- PLAN (carried out). Hypotheses `h₁ : ⟹ thr v As`, `h₂ : thr (v+1) As ⟹`. For every `u`:
-- `⟹ thr u As` if `u ≤ v` (a cut of `h₁` with `Derives.thr_mono As (_ : u ≤ v)`), and
-- `thr u As ⟹` if `v < u` (`Derives.thr_mono` and a cut with `h₂`). Bit `k < n`: the disjuncts
-- of `tallyBit As k` are
-- `D j := Formula.and [thr ((2j+1) 2^k) As, neg (thr ((2j+2) 2^k) As)]`,
-- `j < (ℓ / 2^k + 1) / 2`; put `q := v / 2^k` (`q 2^k ≤ v < (q+1) 2^k`;
-- `v.testBit k ↔ q % 2 = 1`: `tallyVal_true_index`, `tallyVal_false_index`).
--  * `v.testBit k`, `q = 2 j₀ + 1` (and `v ≤ ℓ`, so `j₀` is in the range): `⟹ D j₀` (the
--    schema `tallyValTrueLaw`), then `Derives.or_intro_le`: `⟹ tallyBit As k`; the two
--    sequents of `tallyBit As k ⟺ Formula.top` by weakening and rule `top`.
--  * `¬ v.testBit k`: every `D j` is refuted (`(2j+1) 2^k > v`: `thr … ⟹`, schema
--    `tallyValFalseLaw`; otherwise `(2j+2) 2^k ≤ v`: `⟹ thr …`, schema `tallyValFalseLaw'`);
--    `Derives.count_orL_range` gives `tallyBit As k ⟹`; the two sequents of
--    `tallyBit As k ⟺ Formula.bot` with rule `bot`.
-- If `v > ℓ` the hypotheses are contradictory (`Derives.thr_of_length_lt`, a cut with `h₁`):
-- every conclusion by weakening. The three cases are joined by
-- `DerivesEach.count_dichotomy` (the sizes add up).
@[blueprint "lem:arith-sum-tallyval-derivable"
  (statement := /-- \emph{The tally of a known count, in PTK:} the law
    $(\Rightarrow T_{\ell,v}(\mathbf A)),\ (T_{\ell,v+1}(\mathbf A)\Rightarrow)\vdash
    \mathrm{tally}(\mathbf A)\equiv_n\underline v$ is derivable with depth $e+8$ and size
    $c\,((\ell+n+1)(M+1))^c$, for a list of $\ell$ formulas of size $\le M$ and depth
    $\le e$. -/)]
theorem tallyValLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (As : List (Formula V))
    (v n M e : ℕ), (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (tallyValLaw As v n).Derivable (e + 8) (c * ((As.length + n + 1) * (M + 1)) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} As v n M e hAs => ?main⟩
  case main =>
    /-- The horizon is $m=\ell+n$; all budgets are expressions in $m$ and $M$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = As.length + n := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hℓ : As.length ≤ m := by omega
    let H : Set (Sequent V) := {H | H ∈ (tallyValLaw As v n).hyps}
    have bL := exactCover_list_bdd hAs hℓ
    have bT := fun j => exactCover_thr_bdd hAs hℓ j
    have bB := fun k => tallyVal_tallyBit_bdd hAs hℓ k
    /-- The two hypotheses of the law: at least $v$ and not at least $v+1$ formulas are
    true. -/
    have h₁ : Derives H (e + 8) (m * M + 2) ([] ⟹ [thr v As]) :=
      Derives.hyp_le (by simp [H, tallyValLaw])
        (by
          have := bT v
          seq_arith)
        (by
          have := bT v
          seq_arith)
    have h₂ : Derives H (e + 8) (m * M + 2) ([thr (v + 1) As] ⟹ []) :=
      Derives.hyp_le (by simp [H, tallyValLaw])
        (by
          have := bT (v + 1)
          seq_arith)
        (by
          have := bT (v + 1)
          seq_arith)
    /-- Every threshold is decided: $\Rightarrow T_u$ for $u\le v$ and $T_u\Rightarrow$ for
    $u>v$ (monotonicity in the index and one cut). -/
    have hmono : ∀ {i j : ℕ}, i ≤ j →
        Derives H (e + 8) (63 * (m * M + 1) ^ 4) ([thr j As] ⟹ [thr i As]) := fun h =>
      (Derives.thr_mono As h).mono_bounds (by omega)
        (Nat.mul_le_mul_left 63 (Nat.pow_le_pow_left (by omega) 4))
    have hT : ∀ u, u ≤ v → Derives H (e + 8) _ ([] ⟹ [thr u As]) := fun u hu =>
      h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr u As]) (hmono hu)
    have hF : ∀ u, v < u → Derives H (e + 8) _ ([thr u As] ⟹ []) := fun u hu =>
      (hmono (i := v + 1) (j := u) hu).cut_append_le (Γ₁ := [thr u As]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := []) h₂
    /-- The disjuncts $D=T_a\wedge\neg T_b$ of the tally bits: true if $a\le v<b$, false if
    $v<a$ or $b\le v$ (the three schemas). -/
    have hD₁ : ∀ a b : ℕ, a ≤ v → v < b →
        Derives H (e + 8) _ ([] ⟹ [Formula.and [thr a As, neg (thr b As)]]) :=
      fun a b ha hb =>
        (Law.step_of_abstract _ tallyValTrueLaw_valid (k := 4) (by decide) _
          (tallyValTrueLaw_subst (thr a As) (thr b As)) (exactCover_atoms hAs hℓ a b)
          (by omega) (DerivesEach.cons (hT a ha) (DerivesEach.single (hF b hb)))).head
    have hD₂ : ∀ a b : ℕ, v < a →
        Derives H (e + 8) _ ([Formula.and [thr a As, neg (thr b As)]] ⟹ []) :=
      fun a b ha =>
        (Law.step_of_abstract _ tallyValFalseLaw_valid (k := 4) (by decide) _
          (tallyValFalseLaw_subst (thr a As) (thr b As)) (exactCover_atoms hAs hℓ a b)
          (by omega) (DerivesEach.single (hF a ha))).head
    have hD₃ : ∀ a b : ℕ, b ≤ v →
        Derives H (e + 8) _ ([Formula.and [thr a As, neg (thr b As)]] ⟹ []) :=
      fun a b hb =>
        (Law.step_of_abstract _ tallyValFalseLaw'_valid (k := 4) (by decide) _
          (tallyValFalseLaw'_subst (thr a As) (thr b As)) (exactCover_atoms hAs hℓ a b)
          (by omega) (DerivesEach.single (hT b hb))).head
    /-- Bit $k$ with $v\le\ell$ and digit $1$: the disjunct
    $j_0=\lfloor\lfloor v/2^k\rfloor/2\rfloor$ is true, so $\Rightarrow\mathrm{tb}_k$
    (disjunction introduction and one cut). -/
    have hB₁ : ∀ k, v ≤ As.length → v.testBit k = true →
        Derives H (e + 8) _ ([] ⟹ [tallyBit As k]) := fun k hv hb =>
      (hD₁ _ _ (tallyVal_true_index hv hb).2.1 (tallyVal_true_index hv hb).2.2).cut_append_le
        (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [tallyBit As k])
        (Derives.or_intro_le (N := m * (2 * (m * M) + 4) + 1)
          (List.mem_map.2 ⟨_, List.mem_range.2 (tallyVal_true_index hv hb).1, rfl⟩)
          ((bB k).2.trans (by omega)) (bB k).1)
    /-- Bit $k$ with digit $0$: every disjunct is false, so $\mathrm{tb}_k\Rightarrow$
    (disjunction left). -/
    have hB₀ : ∀ k, v.testBit k = false → Derives H (e + 8) _ ([tallyBit As k] ⟹ []) :=
      fun k hb =>
        Derives.count_orL_range
          (fun j => Formula.and [thr ((2 * j + 1) * 2 ^ k) As, neg (thr ((2 * j + 2) * 2 ^ k) As)])
          (m := m) (L := m * (2 * (m * M) + 4) + 1)
          (fun j _ => Derives.count_dichotomy (v < (2 * j + 1) * 2 ^ k) (fun h => hD₂ _ _ h)
            (fun h => hD₃ _ _ (tallyVal_false_index hb j (not_lt.1 h))))
          ((tallyVal_range_le As.length k).trans hℓ) ((bB k).2.trans (by omega)) (bB k).1
    /-- If $v>\ell$ the hypotheses are contradictory: the empty sequent. -/
    have hE : As.length < v → Derives H (e + 8) _ ([] ⟹ []) := fun hv =>
      h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
        ((Derives.thr_of_length_lt hv).mono_bounds (d' := e + 8) (s' := m * M + 2) (by omega)
          (by omega))
    /-- The bit $k$: $\mathrm{tb}_k\Leftrightarrow\underline v_k$, in the three cases. -/
    have hbit : ∀ k < n, DerivesEach H (e + 8) _
        (Formula.iffSeqs (tally As k) ((BitSeq.ofNat v : BitSeq V) k)) := fun k _ =>
      DerivesEach.count_dichotomy (As.length < v)
        (fun hv => DerivesEach.iffSeqs_of_empty (M := m * (2 * (m * M) + 4) + 1) (hE hv)
          (bdd_mono (bB k)) (bdd_mono (tallyVal_ofNat_bdd v k)))
        fun hv => DerivesEach.count_dichotomy (v.testBit k = true)
          (fun hb => DerivesEach.iffSeqs_of_true (M := m * (2 * (m * M) + 4) + 1)
            (hB₁ k (not_lt.1 hv) hb) (tallyVal_ofNat_true hb).mono_depth (bdd_mono (bB k))
            (bdd_mono (tallyVal_ofNat_bdd v k)))
          (fun hb => DerivesEach.iffSeqs_of_false (M := m * (2 * (m * M) + 4) + 1)
            (hB₀ k (by simpa using hb)) (tallyVal_ofNat_false (by simpa using hb)).mono_depth
            (bdd_mono (bB k)) (bdd_mono (tallyVal_ofNat_bdd v k)))
    have fin := DerivesEach.eqSeqs hbit
    exact fin
  case hf => poly_bdd

/-! ### Counting a weighted block of known value -/

section WblockCount

variable {V : Type u}

/-! #### Constant bits and truth values -/

-- GENERAL: (suggested name `Derives.of_iffSeqs_ofNat`)
@[blueprint "aux:arithimpl-sumc-of-iff-ofnat"
  (statement := /-- \emph{A formula equivalent to a constant bit has a known truth value.}
    From $F\Leftrightarrow\underline c_i$ (size $s$, depth $d\ge1$): the sequent
    $\Rightarrow F$ if $c$ has the digit $1$ at position $i$, and $F\Rightarrow$ otherwise,
    with size $4(s+2)$ (one cut with an initial sequent). -/)]
theorem _root_.TC0SubExp.PTK.Derives.count_of_iff_ofNat {hyps : Set (Sequent V)}
    {F : Formula V} {c i d s : ℕ}
    (h : DerivesEach hyps d s (Formula.iffSeqs F ((BitSeq.ofNat c : BitSeq V) i)))
    (hd : 1 ≤ d) :
    Derives hyps d (4 * (s + 2)) (if c.testBit i then [] ⟹ [F] else [F] ⟹ []) := by
  split
  · next hb =>
    exact (((tallyVal_ofNat_true hb).mono_depth).cut_append_le (Γ₁ := []) (Δ₁ := [])
      (Γ₂ := []) (Δ₂ := [F]) h.iff_mpr).mono_bounds le_rfl (by omega)
  · next hb =>
    exact h.iff_mp.cut_append_le (Γ₁ := [F]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
      (tallyVal_ofNat_false (by simpa using hb)).mono_depth

-- GENERAL: (suggested name `DerivesEach.iffSeqs_ofNat`)
@[blueprint "aux:arithimpl-sumc-iff-ofnat"
  (statement := /-- \emph{A formula with a known truth value is equivalent to a constant
    bit.} From $\Rightarrow F$ if $c$ has the digit $1$ at position $i$, resp. from
    $F\Rightarrow$ otherwise (size $s$, depth $d\ge1$), for $F$ of size $\le M$ ($M\ge1$) and
    depth $\le d$: $F\Leftrightarrow\underline c_i$ with size $s+2+2(2M+1)$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.count_iff_ofNat {hyps : Set (Sequent V)}
    {F : Formula V} {c i d s M : ℕ}
    (h : Derives hyps d s (if c.testBit i then [] ⟹ [F] else [F] ⟹ []))
    (hF : F.size ≤ M ∧ F.depth ≤ d) (hM : 1 ≤ M) (hd : 1 ≤ d) :
    DerivesEach hyps d ((s + (2 * M + 1)) + (2 + (2 * M + 1)))
      (Formula.iffSeqs F ((BitSeq.ofNat c : BitSeq V) i)) := by
  have hG := bdd_mono (tallyVal_ofNat_bdd (V := V) c i) hM hd
  split at h
  · next hb =>
    exact (DerivesEach.iffSeqs_of_true h (tallyVal_ofNat_true hb).mono_depth hF hG).mono_bounds
      le_rfl (by omega)
  · next hb =>
    exact DerivesEach.iffSeqs_of_false h (tallyVal_ofNat_false (by simpa using hb)).mono_depth
      hF hG

/-! #### One more formula with a known truth value -/

@[blueprint "aux:arithimpl-sumc-count-cons-true"
  (statement := /-- \emph{One more true formula.} Let $D$ be a formula and $\mathbf L$ a list
    with $|D,\mathbf L|\le S$. From $\Rightarrow D$ (size $t$), $\Rightarrow T_j(\mathbf L)$
    (size $s_1$) and $T_{j+1}(\mathbf L)\Rightarrow$ (size $s_2$):
    $\Rightarrow T_{j+1}(D,\mathbf L)$ with size $s_1+w$ and
    $T_{j+2}(D,\mathbf L)\Rightarrow$ with size $s_2+w$, where
    $w=t+48(S+1)^3+15(2S+3)$ (the cons rules of the threshold connective and at most two
    cuts; each of the two given sequents about $\mathbf L$ is used once). -/)]
theorem wblockCount_cons_true {hyps : Set (Sequent V)} (D : Formula V) (L : List (Formula V))
    {j d t s₁ s₂ S : ℕ} (hD : Derives hyps d t ([] ⟹ [D]))
    (h₁ : Derives hyps d s₁ ([] ⟹ [thr j L])) (h₂ : Derives hyps d s₂ ([thr (j + 1) L] ⟹ []))
    (hd : depthList (D :: L) + 1 ≤ d) (hS : sizeList (D :: L) ≤ S) :
    Derives hyps d (s₁ + (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (j + 1) (D :: L)]) ∧
      Derives hyps d (s₂ + (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (j + 1 + 1) (D :: L)] ⟹ []) := by
  have hpow : 48 * (sizeList (D :: L) + 1) ^ 3 ≤ 48 * (S + 1) ^ 3 :=
    Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (by omega) 3)
  have hDs := size_pos D
  constructor
  · /-- $D,T_j(\mathbf L)\Rightarrow T_{j+1}(D,\mathbf L)$, cut with $\Rightarrow D$ and with
    $\Rightarrow T_j(\mathbf L)$. -/
    have i0 : Derives hyps d (5 * (2 * S + 3)) ([D, thr j L] ⟹ [thr (j + 1) (D :: L)]) :=
      (Derives.thr_cons_intro D L j).mono_bounds hd (by omega)
    have c1 := Derives.cut_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [thr j L])
      (Δ₂ := [thr (j + 1) (D :: L)]) (Γ := [thr j L]) (Δ := [thr (j + 1) (D :: L)])
      (L := 2 * S + 3) hD i0 (List.nil_subset _) (List.Subset.refl _) (List.nil_subset _)
      (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    have c2 := Derives.cut_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr (j + 1) (D :: L)])
      (Γ := []) (Δ := [thr (j + 1) (D :: L)]) (L := 2 * S + 3) h₁ c1 (List.nil_subset _)
      (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _) (by seq_arith)
      (by seq_arith) (by seq_arith)
    exact c2.mono_bounds le_rfl (by omega)
  · /-- $T_{j+2}(D,\mathbf L)\Rightarrow T_{j+1}(\mathbf L)$, cut with
    $T_{j+1}(\mathbf L)\Rightarrow$. -/
    have p0 : Derives hyps d (48 * (S + 1) ^ 3) ([thr (j + 1 + 1) (D :: L)] ⟹ [thr (j + 1) L]) :=
      (Derives.thr_cons_pred D L (j + 1)).mono_bounds hd hpow
    have c := Derives.cut_le (Γ₁ := [thr (j + 1 + 1) (D :: L)]) (Δ₁ := []) (Γ₂ := [])
      (Δ₂ := []) (Γ := [thr (j + 1 + 1) (D :: L)]) (Δ := []) (L := 2 * S + 3) p0 h₂
      (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.nil_subset _)
      (by seq_arith) (by seq_arith) (by seq_arith)
    exact c.mono_bounds le_rfl (by omega)

@[blueprint "aux:arithimpl-sumc-count-cons-false"
  (statement := /-- \emph{One more false formula.} Let $D$ be a formula and $\mathbf L$ a list
    with $|D,\mathbf L|\le S$. From $D\Rightarrow$ (size $t$), $\Rightarrow T_j(\mathbf L)$
    (size $s_1$) and $T_{j+1}(\mathbf L)\Rightarrow$ (size $s_2$):
    $\Rightarrow T_j(D,\mathbf L)$ with size $s_1+w$ and $T_{j+1}(D,\mathbf L)\Rightarrow$ with
    size $s_2+w$, where $w=t+48(S+1)^3+15(2S+3)$. -/)]
theorem wblockCount_cons_false {hyps : Set (Sequent V)} (D : Formula V) (L : List (Formula V))
    {j d t s₁ s₂ S : ℕ} (hD : Derives hyps d t ([D] ⟹ []))
    (h₁ : Derives hyps d s₁ ([] ⟹ [thr j L])) (h₂ : Derives hyps d s₂ ([thr (j + 1) L] ⟹ []))
    (hd : depthList (D :: L) + 1 ≤ d) (hS : sizeList (D :: L) ≤ S) :
    Derives hyps d (s₁ + (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr j (D :: L)]) ∧
      Derives hyps d (s₂ + (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (j + 1) (D :: L)] ⟹ []) := by
  have hpow : 48 * (sizeList (D :: L) + 1) ^ 3 ≤ 48 * (S + 1) ^ 3 :=
    Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (by omega) 3)
  have hDs := size_pos D
  constructor
  · /-- $T_j(\mathbf L)\Rightarrow T_j(D,\mathbf L)$, cut with $\Rightarrow T_j(\mathbf L)$. -/
    have w0 : Derives hyps d (48 * (S + 1) ^ 3) ([thr j L] ⟹ [thr j (D :: L)]) :=
      (Derives.thr_cons_weaken' D L j).mono_bounds hd hpow
    have c := Derives.cut_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr j (D :: L)])
      (Γ := []) (Δ := [thr j (D :: L)]) (L := 2 * S + 3) h₁ w0 (List.nil_subset _)
      (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _) (by seq_arith)
      (by seq_arith) (by seq_arith)
    exact c.mono_bounds le_rfl (by omega)
  · /-- $T_{j+1}(D,\mathbf L)\Rightarrow T_{j+1}(\mathbf L),D$, cut with
    $T_{j+1}(\mathbf L)\Rightarrow$ and with $D\Rightarrow$. -/
    have l0 : Derives hyps d (5 * (2 * S + 3)) ([thr (j + 1) (D :: L)] ⟹ [thr (j + 1) L, D]) :=
      (Derives.thr_cons_left' D L (j + 1)).mono_bounds hd (by omega)
    have c1 := Derives.cut_le (Γ₁ := [thr (j + 1) (D :: L)]) (Δ₁ := [D]) (Γ₂ := [])
      (Δ₂ := []) (Γ := [thr (j + 1) (D :: L)]) (Δ := [D]) (L := 2 * S + 3) l0 h₂
      (List.Subset.refl _) (List.nil_subset _) (List.Subset.refl _) (List.nil_subset _)
      (by seq_arith) (by seq_arith) (by seq_arith)
    have c2 := Derives.cut_le (Γ₁ := [thr (j + 1) (D :: L)]) (Δ₁ := []) (Γ₂ := [])
      (Δ₂ := []) (Γ := [thr (j + 1) (D :: L)]) (Δ := []) (L := 2 * S + 3) c1 hD
      (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.nil_subset _)
      (by seq_arith) (by seq_arith) (by seq_arith)
    exact c2.mono_bounds le_rfl (by omega)

/-! #### A list of formulas with known truth values -/

-- GENERAL: (suggested name `Derives.thr_append_of_known`) the count of a list extended by
-- formulas with known truth values.
@[blueprint "aux:arithimpl-sumc-count-thr-append"
  (statement := /-- \emph{Counting formulas with known truth values.} Let
    $(D_1,\tau_1),\dots,(D_r,\tau_r)$ be formulas with truth values such that
    $\Rightarrow D_i$ (if $\tau_i=1$) resp. $D_i\Rightarrow$ (if $\tau_i=0$) is derivable with
    size $t$, let $\xi'=\#\{i:\tau_i=1\}$, and let the list
    $\mathbf A'=D_1,\dots,D_r,\mathbf A$ have depth $<d$ and size $\le S$. From
    $\Rightarrow T_v(\mathbf A)$ (size $s_1$) and $T_{v+1}(\mathbf A)\Rightarrow$ (size $s_2$):
    $\Rightarrow T_{v+\xi'}(\mathbf A')$ with size $s_1+r\,w$ and
    $T_{v+\xi'+1}(\mathbf A')\Rightarrow$ with size $s_2+r\,w$, $w=t+48(S+1)^3+15(2S+3)$
    (a chain of $r$ steps: the size is additive). -/)]
theorem _root_.TC0SubExp.PTK.Derives.count_thr_append {hyps : Set (Sequent V)}
    (Ps : List (Formula V × Bool)) (As : List (Formula V)) {v d t s₁ s₂ S : ℕ}
    (hPs : ∀ p ∈ Ps, Derives hyps d t (if p.2 then [] ⟹ [p.1] else [p.1] ⟹ []))
    (h₁ : Derives hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Derives hyps d s₂ ([thr (v + 1) As] ⟹ []))
    (hd : depthList (Ps.map Prod.fst ++ As) + 1 ≤ d)
    (hS : sizeList (Ps.map Prod.fst ++ As) ≤ S) :
    Derives hyps d (s₁ + Ps.length * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (v + Ps.countP (·.2)) (Ps.map Prod.fst ++ As)]) ∧
      Derives hyps d (s₂ + Ps.length * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (v + Ps.countP (·.2) + 1) (Ps.map Prod.fst ++ As)] ⟹ []) := by
  /-- Induction on the list of the formulas with known truth values. -/
  induction Ps with
  | nil => simpa using ⟨h₁, h₂⟩
  | cons p Ps ih =>
    obtain ⟨D, τ⟩ := p
    have hd0 : depthList (D :: (Ps.map Prod.fst ++ As)) + 1 ≤ d := hd
    have hS0 : sizeList (D :: (Ps.map Prod.fst ++ As)) ≤ S := hS
    have hd' : depthList (Ps.map Prod.fst ++ As) + 1 ≤ d := by
      rw [depthList_cons] at hd0
      omega
    have hS' : sizeList (Ps.map Prod.fst ++ As) ≤ S := by
      rw [sizeList_cons] at hS0
      omega
    obtain ⟨ih₁, ih₂⟩ := ih (fun p hp => hPs p (List.mem_cons_of_mem _ hp)) hd' hS'
    have hD := hPs (D, τ) List.mem_cons_self
    have hlen : (((D, τ) :: Ps).length) * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)) =
        Ps.length * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)) +
          (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)) := by
      rw [List.length_cons, Nat.succ_mul]
    cases τ with
    | true =>
      have hc : ((D, true) :: Ps).countP (·.2) = Ps.countP (·.2) + 1 := by simp
      have key := wblockCount_cons_true D (Ps.map Prod.fst ++ As) (by simpa using hD) ih₁ ih₂
        hd0 hS0
      rw [hc, hlen, ← Nat.add_assoc v, ← Nat.add_assoc s₁, ← Nat.add_assoc s₂]
      exact key
    | false =>
      have hc : ((D, false) :: Ps).countP (·.2) = Ps.countP (·.2) := by simp
      have key := wblockCount_cons_false D (Ps.map Prod.fst ++ As) (by simpa using hD) ih₁ ih₂
        hd0 hS0
      rw [hc, hlen, ← Nat.add_assoc s₁, ← Nat.add_assoc s₂]
      exact key

/-! #### The weighted block with the truth values of its entries -/

/-- The weighted block `wblock X a b` with the truth values of its entries when the block has
the value `ξ`: the entry `X (a + j)` is paired with the binary digit `j` of `ξ`. -/
@[blueprint "aux:arithimpl-sumc-wblockcountpairs"
  (statement := /-- For a bit sequence $X$, a position $a$, a block length $b$ and a number
    $\xi$: the weighted block $\mathrm{wb}(X;a,b)$ in which every entry $X_{a+j}$ is paired
    with the $j$-th binary digit of $\xi$ (the truth value of the entry when the block has the
    value $\xi$). -/)]
def wblockCountPairs (X : BitSeq V) (a b ξ : ℕ) : List (Formula V × Bool) :=
  (List.range b).flatMap fun j => List.replicate (2 ^ j) (X (a + j), ξ.testBit j)

@[blueprint "aux:arithimpl-sumc-wblockcountpairs-succ"
  (statement := /-- The paired weighted block of length $b+1$ is the one of length $b$
    followed by $2^b$ copies of the pair of $X_{a+b}$ and the $b$-th digit of $\xi$. -/)]
theorem wblockCountPairs_succ (X : BitSeq V) (a b ξ : ℕ) :
    wblockCountPairs X a (b + 1) ξ =
      wblockCountPairs X a b ξ ++ List.replicate (2 ^ b) (X (a + b), ξ.testBit b) := by
  simp [wblockCountPairs, List.range_succ]

@[blueprint "aux:arithimpl-sumc-wblockcountpairs-fst"
  (statement := /-- The formulas of the paired weighted block are the weighted block
    $\mathrm{wb}(X;a,b)$. -/)]
theorem map_fst_wblockCountPairs (X : BitSeq V) (a b ξ : ℕ) :
    (wblockCountPairs X a b ξ).map Prod.fst = wblock X a b := by
  induction b with
  | zero => simp [wblockCountPairs, wblock]
  | succ b ih => rw [wblockCountPairs_succ, wblock_succ, List.map_append, ih, List.map_replicate]

@[blueprint "aux:arithimpl-sumc-wblockcountpairs-count"
  (statement := /-- The number of entries of the paired weighted block of length $b$ that are
    paired with the digit $1$ is $\xi\bmod2^b$ (the digit $j$ is counted $2^j$ times). -/)]
theorem countP_wblockCountPairs (X : BitSeq V) (a b ξ : ℕ) :
    (wblockCountPairs X a b ξ).countP (·.2) = ξ % 2 ^ b := by
  induction b with
  | zero => simp [wblockCountPairs, Nat.mod_one]
  | succ b ih =>
    rw [wblockCountPairs_succ, List.countP_append, ih, List.countP_replicate,
      Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have h2 : ξ / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : ξ / 2 ^ b % 2 = 1
    · simp [h]
    · have h0 : ξ / 2 ^ b % 2 = 0 := by omega
      simp [h0]

@[blueprint "aux:arithimpl-sumc-wblockcountpairs-mem"
  (statement := /-- Every entry of the paired weighted block is the pair of a bit $X_{a+j}$,
    $j<b$, and the $j$-th binary digit of $\xi$. -/)]
theorem mem_wblockCountPairs {X : BitSeq V} {a b ξ : ℕ} {p : Formula V × Bool}
    (h : p ∈ wblockCountPairs X a b ξ) : ∃ j < b, p = (X (a + j), ξ.testBit j) := by
  simp only [wblockCountPairs, List.mem_flatMap, List.mem_range, List.mem_replicate] at h
  obtain ⟨j, hj, -, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

@[blueprint "aux:arithimpl-sumc-wblockcountpairs-length"
  (statement := /-- The paired weighted block of length $b$ has $2^b-1$ entries. -/)]
theorem length_wblockCountPairs (X : BitSeq V) (a b ξ : ℕ) :
    (wblockCountPairs X a b ξ).length = 2 ^ b - 1 := by
  rw [← length_wblock X a b, ← map_fst_wblockCountPairs X a b ξ, List.length_map]

-- GENERAL: (suggested name `Derives.thr_wblock_append`) the count of a list extended by a
-- weighted block whose bits have known truth values; `wblockCountLaw` is this statement with
-- the truth values given by `shift a X ≡_b ofNat ξ`.
@[blueprint "aux:arithimpl-sumc-count-thr-wblock"
  (statement := /-- \emph{Counting a weighted block whose bits are known.} Let $\xi<2^b\le m$,
    and for every $j<b$ let $\Rightarrow X_{a+j}$ (if $\xi$ has the digit $1$ at $j$) resp.
    $X_{a+j}\Rightarrow$ (otherwise) be derivable with size $t$. Let
    $\mathbf A'=\mathrm{wb}(X;a,b),\mathbf A$ have depth $<d$ and size $\le S$. From
    $\Rightarrow T_v(\mathbf A)$ (size $s_1$) and $T_{v+1}(\mathbf A)\Rightarrow$ (size $s_2$):
    $\Rightarrow T_{v+\xi}(\mathbf A')$ with size $s_1+m\,w$ and
    $T_{v+\xi+1}(\mathbf A')\Rightarrow$ with size $s_2+m\,w$, $w=t+48(S+1)^3+15(2S+3)$. -/)]
theorem _root_.TC0SubExp.PTK.Derives.count_thr_wblock {hyps : Set (Sequent V)} (X : BitSeq V)
    (a b ξ : ℕ) (As : List (Formula V)) {v d t s₁ s₂ S m : ℕ} (hξ : ξ < 2 ^ b)
    (hX : ∀ j < b, Derives hyps d t (if ξ.testBit j then [] ⟹ [X (a + j)] else [X (a + j)] ⟹ []))
    (h₁ : Derives hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Derives hyps d s₂ ([thr (v + 1) As] ⟹ []))
    (hd : depthList (wblock X a b ++ As) + 1 ≤ d) (hS : sizeList (wblock X a b ++ As) ≤ S)
    (hm : 2 ^ b ≤ m) :
    Derives hyps d (s₁ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (v + ξ) (wblock X a b ++ As)]) ∧
      Derives hyps d (s₂ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (v + ξ + 1) (wblock X a b ++ As)] ⟹ []) := by
  have key := Derives.count_thr_append (wblockCountPairs X a b ξ) As (v := v) (t := t) (S := S)
    (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := mem_wblockCountPairs hp
      exact hX j hj)
    h₁ h₂ (by rwa [map_fst_wblockCountPairs]) (by rwa [map_fst_wblockCountPairs])
  rw [map_fst_wblockCountPairs, countP_wblockCountPairs, Nat.mod_eq_of_lt hξ,
    length_wblockCountPairs] at key
  have hlen : 2 ^ b - 1 ≤ m := by omega
  exact ⟨key.1.mono_bounds le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _),
    key.2.mono_bounds le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)⟩

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-sumc-wblockcount-list-bdd"
  (statement := /-- If the formulas of $\mathbf A$ and the bits $X_{a+j}$, $j<b$, have size
    $\le M$ and depth $\le e$, so have the formulas of the list
    $\mathrm{wb}(X;a,b),\mathbf A$. -/)]
theorem wblockCount_list_bdd {X : BitSeq V} {a b : ℕ} {As : List (Formula V)} {M e : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e)
    (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) :
    ∀ A ∈ wblock X a b ++ As, A.size ≤ M ∧ A.depth ≤ e := by
  intro A hA
  rcases List.mem_append.1 hA with hA | hA
  · obtain ⟨j, hj, rfl⟩ := mem_wblock hA
    exact hX j hj
  · exact hAs A hA

@[blueprint "aux:arithimpl-sumc-wblockcount-length-le"
  (statement := /-- The list $\mathrm{wb}(X;a,b),\mathbf A$ has at most $\ell+2^b$ formulas
    ($\ell$ the length of $\mathbf A$). -/)]
theorem wblockCount_length_le (X : BitSeq V) (a b : ℕ) (As : List (Formula V)) {m : ℕ}
    (hm : As.length + 2 ^ b ≤ m) : (wblock X a b ++ As).length ≤ m := by
  have h := Nat.two_pow_pos b
  rw [List.length_append, length_wblock]
  omega

@[blueprint "aux:arithimpl-sumc-wblockcount-bounded-shift"
  (statement := /-- If the bits $X_{a+j}$, $j<b$, have size $\le M$ and depth $\le e$, the
    shifted sequence $(X_a,X_{a+1},\dots)$ is $(b,M+1,e+1)$-bounded. -/)]
theorem wblockCount_bounded_shift {X : BitSeq V} {a b M e : ℕ}
    (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) :
    BitSeq.Bounded (BitSeq.shift a X) b (M + 1) (e + 1) :=
  fun j hj => bdd_mono (hX j hj)

-- HINT: same shape as `wblockCount_bounded_shift` above (a function that gives the bound of the
-- HINT: bit `j` with `bdd_mono`; `BitSeq.Bounded X n M e` is by definition
-- HINT: `∀ k < n, (X k).size ≤ M ∧ (X k).depth ≤ e`). Here the bit is a constant; its bound is
-- HINT: `tallyVal_ofNat_bdd (c i : ℕ) : ((BitSeq.ofNat c : BitSeq V) i).size ≤ 1 ∧
-- HINT:   ((BitSeq.ofNat c : BitSeq V) i).depth ≤ 1` (above in this file), and
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) (hM : M ≤ M' := by omega)
-- HINT:   (he : e ≤ e' := by omega) : A.size ≤ M' ∧ A.depth ≤ e'` (of `LawCalc`) relaxes it; the
-- HINT: two side conditions are `1 ≤ M + 1` and `1 ≤ e + 1`.
@[blueprint "aux:arithimpl-sumc-wblockcount-bounded-ofnat"
  (statement := /-- A constant bit sequence $\underline c$ is $(n,M+1,e+1)$-bounded, for all
    $n,M,e$. -/)]
theorem wblockCount_bounded_ofNat (c n M e : ℕ) :
    BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M + 1) (e + 1) := by
  intro k hk
  exact bdd_mono (tallyVal_ofNat_bdd (V := V) c k) (by omega) (by omega)

end WblockCount

-- PLAN (carried out). A general form (`Derives.count_thr_append`), by induction in Lean on a
-- list of formulas with known truth values (pairs `(D, τ)`; one of the sequents `⟹ D`,
-- `D ⟹` is derivable according to `τ`; `ξ'` the number of the true ones):
--   `⟹ thr (v + ξ') (Ds ++ As)` and `thr (v + ξ' + 1) (Ds ++ As) ⟹`
-- (a chain of `|Ds|` steps, each using the previous two sequents once: the size is additive).
--  * head true (`wblockCount_cons_true`): `Derives.thr_cons_intro D _ j`
--    (`D, thr j L ⟹ thr (j+1) (D :: L)`) and two cuts; `Derives.thr_cons_pred D _ j`
--    (`thr (j+1) (D :: L) ⟹ thr j L`) and one cut.
--  * head false (`wblockCount_cons_false`): `Derives.thr_cons_weaken' D _ j`
--    (`thr j L ⟹ thr j (D :: L)`) and one cut; `Derives.thr_cons_left' D _ j`
--    (`thr j (D :: L) ⟹ thr j L, D`) and two cuts.
-- Then the weighted block with the binary digits of `ξ` as truth values (`wblockCountPairs`,
-- `Derives.count_thr_wblock`): its entries are bits `X (a + j)`, `j < b`, whose truth values
-- are given by the hypotheses `shift a X ≡_b ofNat ξ` (`Derives.count_of_iff_ofNat`: a cut
-- with rule `top`, resp. `bot`); the number of true entries is
-- `Σ_{j<b} 2^j [ξ.testBit j] = ξ` for `ξ < 2^b` (`countP_wblockCountPairs`).
@[blueprint "lem:arith-sum-wblockcount-derivable"
  (statement := /-- \emph{Counting a weighted block of known value, in PTK:} for $\xi<2^b$,
    the law $X'\equiv_b\underline\xi,\ (\Rightarrow T_{\ell,v}(\mathbf A)),\
    (T_{\ell,v+1}(\mathbf A)\Rightarrow)\vdash(\Rightarrow T_{\ell',v+\xi}(\mathbf A')),\
    (T_{\ell',v+\xi+1}(\mathbf A')\Rightarrow)$ with $\mathbf A'=\mathrm{wb}(X;a,b),\mathbf A$
    is derivable with depth $e+6$ and size $c\,((\ell+2^b+1)(M+1))^c$. -/)]
theorem wblockCountLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X : BitSeq V) (a b ξ : ℕ)
    (As : List (Formula V)) (v M e : ℕ), ξ < 2 ^ b → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) →
      (wblockCountLaw X a b ξ As v).Derivable (e + 6)
        (c * ((As.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} X a b ξ As v M e hξ hAs hX => ?main⟩
  case main =>
    /-- The horizon is $m=\ell+2^b$ (the extended list has fewer than $m$ formulas); all
    budgets are expressions in $m$ and $M$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = As.length + 2 ^ b := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hℓ : As.length ≤ m := by omega
    have hb : 2 ^ b ≤ m := by omega
    let H : Set (Sequent V) := {H | H ∈ (wblockCountLaw X a b ξ As v).hyps}
    have bL := exactCover_list_bdd (wblockCount_list_bdd hAs hX)
      (wblockCount_length_le X a b As hm.ge)
    have bT := fun j => exactCover_thr_bdd hAs hℓ j
    /-- The hypotheses of the law: the block has the value $\xi$, and exactly $v$ formulas
    of $\mathbf A$ are true. -/
    have hXeq : DerivesEach H (e + 6) _ (BitSeq.eqSeqs (BitSeq.shift a X) (BitSeq.ofNat ξ) b) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hP => List.mem_append_left _ hP)
        (wblockCount_bounded_shift hX) (wblockCount_bounded_ofNat ξ b M e)).mono_depth
    have h₁ : Derives H (e + 6) (m * M + 2) ([] ⟹ [thr v As]) :=
      Derives.hyp_le (by simp [H, wblockCountLaw])
        (by
          have := bT v
          seq_arith)
        (by
          have := bT v
          seq_arith)
    have h₂ : Derives H (e + 6) (m * M + 2) ([thr (v + 1) As] ⟹ []) :=
      Derives.hyp_le (by simp [H, wblockCountLaw])
        (by
          have := bT (v + 1)
          seq_arith)
        (by
          have := bT (v + 1)
          seq_arith)
    /-- The truth value of every bit of the block (a cut with an initial sequent). -/
    have hXj : ∀ j < b, Derives H (e + 6) _
        (if ξ.testBit j then [] ⟹ [X (a + j)] else [X (a + j)] ⟹ []) := fun j hj =>
      Derives.count_of_iff_ofNat (hXeq.eqSeqs_bit hj) (by omega)
    /-- The chain over the $2^b-1$ entries of the weighted block. -/
    have key := Derives.count_thr_wblock X a b ξ As (S := m * M) (m := m) hξ hXj h₁ h₂
      (by omega) bL.1 hb
    have fin := DerivesEach.cons key.1 (DerivesEach.single key.2)
    exact fin
  case hf => poly_bdd

/-! ### Addition of constants -/

section OfNatAdd

variable {V : Type u}

/-! #### Closed formulas -/

-- GENERAL: (suggested name `Formula.vars_subst_of_isEmpty`) a formula that is a substitution
-- instance of a formula over the empty type has no variables.
@[blueprint "aux:arithimpl-sumc-ofnatadd-vars-subst"
  (statement := /-- A substitution instance $C_0\theta$ of a formula $C_0$ over the empty set
    of variables has no variables. -/)]
theorem ofNatAdd_vars_of_subst (C₀ : Formula PEmpty.{u + 1})
    (θ : PEmpty.{u + 1} → Formula V) : (C₀.subst θ).vars = [] := by
  rw [Formula.vars_subst]
  cases C₀.vars with
  | nil => rfl
  | cons x _ => exact x.elim

@[blueprint "aux:arithimpl-sumc-ofnatadd-vars-carry"
  (statement := /-- The carries of a sum of two constants are closed formulas. -/)]
theorem ofNatAdd_vars_carry (a c n : ℕ) :
    (carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n).vars = [] := by
  have h := ofNatAdd_vars_of_subst (V := V) (carry (BitSeq.ofNat a) (BitSeq.ofNat c) n)
    PEmpty.elim
  rwa [subst_carry, BitSeq.subst_ofNat, BitSeq.subst_ofNat] at h

@[blueprint "aux:arithimpl-sumc-ofnatadd-vars-uadd"
  (statement := /-- The bits of a sum of two constants are closed formulas. -/)]
theorem ofNatAdd_vars_uadd (a c i : ℕ) :
    (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) i).vars = [] := by
  have h := ofNatAdd_vars_of_subst (V := V) (uadd (BitSeq.ofNat a) (BitSeq.ofNat c) i)
    PEmpty.elim
  have e : (uadd (BitSeq.ofNat a) (BitSeq.ofNat c) i).subst (PEmpty.elim : PEmpty → Formula V) =
      BitSeq.subst (PEmpty.elim : PEmpty → Formula V)
        (uadd (BitSeq.ofNat a) (BitSeq.ofNat c)) i := rfl
  rwa [e, subst_uadd, BitSeq.subst_ofNat, BitSeq.subst_ofNat] at h

-- GENERAL: (suggested name `Derives.of_closed`) evaluation of a closed formula.
@[blueprint "aux:arithimpl-sumc-of-closed"
  (statement := /-- \emph{Evaluation of a closed formula.} Let $C$ be a formula without
    variables, of size $\le M$ and depth $\le d$ ($d\ge1$), and let $p$ be a proposition that
    holds iff $C$ is true (under some, hence every, assignment). Then
    $\mathsf{PTK}[d,78M^5]\vdash_{\mathcal H}\ \Rightarrow C$ if $p$ holds, and
    $\mathsf{PTK}[d,78M^5]\vdash_{\mathcal H}C\Rightarrow$ otherwise. -/)]
theorem _root_.TC0SubExp.PTK.Derives.count_of_closed {hyps : Set (Sequent V)} {C : Formula V}
    (hC : C.vars = []) (σ : V → Bool) {p : Prop} [Decidable p] (hp : C.eval σ = true ↔ p)
    {M d : ℕ} (hM : C.size ≤ M) (hd : C.depth ≤ d) (hd1 : 1 ≤ d) :
    Derives hyps d (78 * M ^ 5) (if p then [] ⟹ [C] else [C] ⟹ []) := by
  have hsub : C.vars ⊆ [] := by rw [hC]
  have hpow : 78 * C.size ^ 5 * (([] : List V).length + 1) ≤ 78 * M ^ 5 := by
    simpa using Nat.mul_le_mul_left 78 (Nat.pow_le_pow_left hM 5)
  split
  · next h =>
    exact (Derives.eval_true (hyps := hyps) σ [] hsub (hp.2 h)).mono_bounds (max_le hd hd1) hpow
  · next h =>
    have h' : C.eval σ = false := by
      rw [← Bool.not_eq_true]
      exact fun hc => h (hp.1 hc)
    exact (Derives.eval_false (hyps := hyps) σ [] hsub h').mono_bounds (max_le hd hd1) hpow

/-! #### The truth values (semantics) -/

@[blueprint "aux:arithimpl-sumc-ofnatadd-eval-uadd"
  (statement := /-- The $i$-th bit of $\underline a+\underline c$ has the truth value of the
    $i$-th binary digit of $a+c$ (under every assignment). -/)]
theorem ofNatAdd_eval_uadd (σ : V → Bool) (a c i : ℕ) :
    (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) i).eval σ = (a + c).testBit i := by
  have h1 := BitSeq.testBit_val σ (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c)) (i + 1) i
  have h2 := val_uadd σ (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) (i + 1)
  rw [BitSeq.val_ofNat, BitSeq.val_ofNat] at h2
  have hlt := BitSeq.val_lt σ (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c)) (i + 1)
  have h3 : BitSeq.val σ (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c)) (i + 1) =
      (a + c) % 2 ^ (i + 1) := by
    rw [Nat.add_mod, ← h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [h3, Nat.testBit_mod_two_pow] at h1
  simpa using h1.symm

@[blueprint "aux:arithimpl-sumc-ofnatadd-eval-carry"
  (statement := /-- The carry $C_n(\underline a,\underline c)$ is true (under every
    assignment) iff $a\bmod2^n+c\bmod2^n\ge2^n$. -/)]
theorem ofNatAdd_eval_carry (σ : V → Bool) (a c n : ℕ) :
    (carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n).eval σ = true ↔
      2 ^ n ≤ a % 2 ^ n + c % 2 ^ n := by
  rw [eval_carry, BitSeq.val_ofNat, BitSeq.val_ofNat, decide_eq_true_eq]

/-! #### (ii) Sizes and depths -/

-- HINT: same shape as `wblockCount_bounded_shift` above (a function that gives the bound of
-- HINT: every bit; `BitSeq.Bounded X n M e` is by definition
-- HINT: `∀ k < n, (X k).size ≤ M ∧ (X k).depth ≤ e`). Here the bit is a constant and the bounds
-- HINT: are exactly those of `tallyVal_ofNat_bdd (c i : ℕ) :
-- HINT:   ((BitSeq.ofNat c : BitSeq V) i).size ≤ 1 ∧ ((BitSeq.ofNat c : BitSeq V) i).depth ≤ 1`
-- HINT: (above in this file): nothing has to be relaxed.
@[blueprint "aux:arithimpl-sumc-ofnatadd-bounded-ofnat"
  (statement := /-- A constant bit sequence $\underline c$ is $(n,1,1)$-bounded, for all
    $n$. -/)]
theorem ofNatAdd_bounded_ofNat (c n : ℕ) :
    BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n 1 1 := by
  intro k hk
  exact tallyVal_ofNat_bdd c k

end OfNatAdd

-- PLAN (carried out). The formulas are closed. For `C := uadd (ofNat a) (ofNat c) i` and
-- `D := ofNat (a + c) i` (`C.vars = []` because `C` is a substitution instance of itself over
-- the empty type: `ofNatAdd_vars_uadd`), `Derives.eval_true σ []` / `Derives.eval_false σ []`
-- give `⟹ C` or `C ⟹` according to `C.eval σ` (`Derives.count_of_closed`; depth
-- `max C.depth 1 ≤ 8`, size `78 |C|^5`, `|C| ≤ 12 · 2 · n^2`); the truth values of `C` and
-- `D` agree (`ofNatAdd_eval_uadd`, from `val_uadd`, `BitSeq.val_ofNat`, `BitSeq.testBit_val`;
-- both are the bit `i` of `a + c`), so the two sequents of `C ⟺ D` follow by weakening
-- (`DerivesEach.count_iff_ofNat`). The carry: `ofNatAdd_eval_carry` (`eval_carry`,
-- `BitSeq.val_ofNat`). The size does not depend on `a`, `c`.
@[blueprint "lem:arith-sum-ofnatadd-derivable"
  (statement := /-- \emph{Addition of constants in PTK:}
    $\vdash\underline a+\underline c\equiv_n\underline{a+c}$ and the truth value of the carry
    $C_n(\underline a,\underline c)$ are derivable with depth $10$ and size $c'\,(n+1)^{c'}$
    (evaluation of closed formulas). -/)]
theorem ofNatAddLaw_derivable : ∃ c' : ℕ, ∀ (V : Type u) (a c n : ℕ),
    (ofNatAddLaw V a c n).Derivable 10 (c' * (n + 1) ^ c') := by
  refine PolyBdd.elim (f := ?f) ?hf fun c' hc => ⟨c', fun V a c n => ?main⟩
  case main =>
    /-- The size is a function of the horizon $n$ alone (the second argument of the size
    function is a dummy variable $M=0$). -/
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 0 := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl
      ((hc n M).trans (le_of_eq (by rw [hM, Nat.zero_add, Nat.mul_one])))
    let H : Set (Sequent V) := {H | H ∈ (ofNatAddLaw V a c n).hyps}
    let σ : V → Bool := fun _ => false
    have bU := bounded_uadd (ofNatAdd_bounded_ofNat (V := V) a n) (ofNatAdd_bounded_ofNat c n)
    have bC := size_depth_carry_le (ofNatAdd_bounded_ofNat (V := V) a n)
      (ofNatAdd_bounded_ofNat c n) (le_refl n)
    /-- The bit $i<n$ of the sum is a closed formula with the truth value of the digit $i$
    of $a+c$: evaluation, then the equivalence with the constant bit. -/
    have hbit : ∀ i < n, DerivesEach H 10 _
        (Formula.iffSeqs (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) i)
          ((BitSeq.ofNat (a + c) : BitSeq V) i)) := fun i hi =>
      DerivesEach.count_iff_ofNat (M := 12 * (1 + 1) * n ^ 2 + 1)
        (Derives.count_of_closed (M := 12 * (1 + 1) * n ^ 2 + 1) (ofNatAdd_vars_uadd a c i) σ
          (by rw [ofNatAdd_eval_uadd]) ((bU i hi).1.trans (Nat.le_succ _))
          ((bU i hi).2.trans (by omega)) (by omega))
        ⟨(bU i hi).1.trans (Nat.le_succ _), (bU i hi).2.trans (by omega)⟩ (by omega) (by omega)
    /-- The carry into position $n$ is a closed formula. -/
    have hcarry : Derives H 10 _
        (if 2 ^ n ≤ a % 2 ^ n + c % 2 ^ n then
          [] ⟹ [carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n]
        else [carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n] ⟹ []) :=
      Derives.count_of_closed (ofNatAdd_vars_carry a c n) σ (ofNatAdd_eval_carry σ a c n) bC.1
        (bC.2.trans (by omega)) (by omega)
    have fin := (DerivesEach.eqSeqs hbit).append (DerivesEach.single hcarry)
    exact fin
  case hf => poly_bdd

/-! ### Tallies add -/

section TallyAdd

variable {V : Type u}

/-! #### The minterms of a block -/

/-- The minterm of the block `[a, a + b)` of `X` for the value `ξ`: the conjunction of the
literals `X (a + j)` (if `ξ` has the binary digit `1` at `j`) resp. `¬ X (a + j)`, `j < b`. -/
@[blueprint "aux:arithimpl-sumc-tallyaddminterm"
  (statement := /-- For a bit sequence $X$, a position $a$, a block length $b$ and a number
    $\xi$, the \emph{minterm} $\mu_\xi=\bigwedge_{j<b}\lambda_j$ with $\lambda_j=X_{a+j}$ if
    $\xi$ has the binary digit $1$ at position $j$ and $\lambda_j=\neg X_{a+j}$ otherwise: "the
    block $(X_a,\dots,X_{a+b-1})$ has the value $\xi$" (for $\xi<2^b$). -/)]
def tallyAddMinterm (X : BitSeq V) (a b ξ : ℕ) : Formula V :=
  Formula.and ((List.finRange b).map fun j : Fin b =>
    if ξ.testBit j then X (a + j) else neg (X (a + j)))

@[blueprint "aux:arithimpl-sumc-tallyadd-minterm-bdd"
  (statement := /-- If the bits $X_{a+j}$, $j<b$, have size $\le M$ and depth $\le e$ and
    $b\le m$, every minterm $\mu_\xi$ of the block has size $\le m(M+1)+1$ and depth
    $\le e+2$. -/)]
theorem tallyAdd_minterm_bdd {X : BitSeq V} {a b m M e : ℕ}
    (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) (hb : b ≤ m) (ξ : ℕ) :
    (tallyAddMinterm X a b ξ).size ≤ m * (M + 1) + 1 ∧
      (tallyAddMinterm X a b ξ).depth ≤ e + 2 := by
  have hlit : ∀ j : Fin b,
      (if ξ.testBit j then X (a + j) else neg (X (a + j))).size ≤ M + 1 ∧
        (if ξ.testBit j then X (a + j) else neg (X (a + j))).depth ≤ e + 1 := by
    intro j
    have h := hX j j.2
    split
    · exact bdd_mono h
    · rw [size_neg, depth_neg]
      omega
  have h1 := sizeList_map_le (List.finRange b)
    (fun j : Fin b => if ξ.testBit j then X (a + j) else neg (X (a + j))) (M := M + 1)
    fun j _ => (hlit j).1
  have h2 : depthList ((List.finRange b).map fun j : Fin b =>
      if ξ.testBit j then X (a + j) else neg (X (a + j))) ≤ e + 1 :=
    depthList_le_iff.2 fun A hA => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
      exact (hlit j).2
  rw [List.length_finRange] at h1
  have h3 : b * (M + 1) ≤ m * (M + 1) := Nat.mul_le_mul_right _ hb
  rw [tallyAddMinterm, size_thr, depth_thr]
  omega

/-- The minterm for the value `ξ` over the atoms `0, …, b - 1`. -/
@[blueprint "aux:arithimpl-sumc-tallyaddatomminterm"
  (statement := /-- The \emph{abstract minterm} for the value $\xi$ over the atoms
    $0,\dots,b-1$: the conjunction of the literals $j$ (if $\xi$ has the binary digit $1$ at
    $j$) resp. $\neg j$, $j<b$. -/)]
def tallyAddAtomMinterm (b ξ : ℕ) : Formula (Fin b) :=
  Formula.and ((List.finRange b).map fun j : Fin b => if ξ.testBit j then var j else neg (var j))

-- HINT: same shape as `tallyAdd_minterm_bdd` above: bound every literal (a `have hlit : ∀ j, …`
-- HINT: proved by `split` on the `if`), then the list of the literals with
-- HINT: `sizeList_map_le (l : List ι) (f : ι → Formula V) {M : ℕ} (h : ∀ x ∈ l, (f x).size ≤ M) :
-- HINT:   sizeList (l.map f) ≤ l.length * M` and
-- HINT: `depthList_le_iff : depthList As ≤ d ↔ ∀ A ∈ As, A.depth ≤ d`, then
-- HINT: `rw [List.length_finRange]`, unfold the minterm, rewrite with `size_thr`, `depth_thr`,
-- HINT: and `omega`. What differs: the literals are `var j` (`size_var`: size `1`, `depth_var`:
-- HINT: depth `0`) and `neg (var j)` (`size_neg`, `depth_neg`: size `2`, depth `1`), so a literal
-- HINT: has size `≤ 2` and depth `≤ 1`; there is no hypothesis and no horizon. Count: `b` literals
-- HINT: of size `≤ 2` and `1` for the conjunction; depth `1 + 1`.
@[blueprint "aux:arithimpl-sumc-tallyadd-atomminterm-bdd"
  (statement := /-- An abstract minterm over $b$ atoms has size $\le2b+1$ and depth
    $\le2$. -/)]
theorem tallyAddAtomMinterm_bdd (b ξ : ℕ) :
    (tallyAddAtomMinterm b ξ).size ≤ 2 * b + 1 ∧ (tallyAddAtomMinterm b ξ).depth ≤ 2 := by
  have hlit : ∀ j : Fin b,
      (if ξ.testBit j then var j else neg (var j)).size ≤ 2 ∧
        (if ξ.testBit j then var j else neg (var j)).depth ≤ 1 := by
    intro j
    split
    · rw [size_var, depth_var]
      omega
    · rw [size_neg, depth_neg, size_var, depth_var]
      omega
  have h1 := sizeList_map_le (List.finRange b)
    (fun j : Fin b => if ξ.testBit j then var j else neg (var j)) (M := 2)
    fun j _ => (hlit j).1
  have h2 : depthList ((List.finRange b).map fun j : Fin b =>
      if ξ.testBit j then var j else neg (var j)) ≤ 1 :=
    depthList_le_iff.2 fun A hA => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
      exact (hlit j).2
  rw [List.length_finRange] at h1
  rw [tallyAddAtomMinterm, size_thr, depth_thr]
  omega

/-! #### The cover of the minterms: (i) validity, (iii) instances, (ii) bounds -/

/-- Some minterm is true: `⟹ μ 0, …, μ (2^b - 1)` over the atoms `0, …, b - 1`. -/
@[blueprint "aux:arithimpl-sumc-tallyaddcoverlaw"
  (statement := /-- The law (without hypotheses)
    $\vdash(\Rightarrow\mu_0,\dots,\mu_{2^b-1})$ for the abstract minterms over the atoms
    $0,\dots,b-1$: every assignment of $b$ atoms satisfies one of the $2^b$ minterms. -/)]
def tallyAddCoverLaw (b : ℕ) : Law (Fin b) where
  hyps := []
  concl := [[] ⟹ (List.range (2 ^ b)).map (tallyAddAtomMinterm b)]

@[blueprint "aux:arithimpl-sumc-tallyaddcoverlaw-valid"
  (statement := /-- The cover of the minterms is valid: under an assignment $\sigma$ of the
    atoms $0,\dots,b-1$ the minterm of the number $\xi=\sum_{j<b}2^j\sigma(j)$ is true. -/)]
theorem tallyAddCoverLaw_valid (b : ℕ) : (tallyAddCoverLaw b).Valid := by
  intro σ _ S hS
  rw [List.mem_singleton.1 hS, Sequent.eval_eq_true_iff]
  intro _
  refine ⟨_, List.mem_map.2 ⟨Nat.ofBits σ, List.mem_range.2 (Nat.ofBits_lt_two_pow σ), rfl⟩, ?_⟩
  rw [tallyAddAtomMinterm, Formula.eval_and, List.all_eq_true]
  intro A hA
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
  rw [Nat.testBit_ofBits]
  cases h : σ j <;> simp [h]

@[blueprint "aux:arithimpl-sumc-tallyaddcoverlaw-subst"
  (statement := /-- The instance of the cover of the abstract minterms under the substitution
    $j\mapsto X_{a+j}$ is the sequent $\Rightarrow\mu_0,\dots,\mu_{2^b-1}$ of the minterms of
    the block $[a,a+b)$ of $X$. -/)]
theorem tallyAddCoverLaw_subst (X : BitSeq V) (a b : ℕ) :
    (tallyAddCoverLaw b).subst (fun j : Fin b => X (a + j)) =
      ⟨[], [[] ⟹ (List.range (2 ^ b)).map (tallyAddMinterm X a b)]⟩ := by
  simp [tallyAddCoverLaw, tallyAddAtomMinterm, Law.subst, tallyAddMinterm, Sequent.subst_mk,
    List.map_map, Function.comp_def, apply_ite]

@[blueprint "aux:arithimpl-sumc-tallyaddcoverlaw-bdd"
  (statement := /-- The cover of the abstract minterms over $b$ atoms has size
    $\le2^b(2b+1)+1$ and depth $\le2$. -/)]
theorem tallyAddCoverLaw_bdd (b : ℕ) :
    (tallyAddCoverLaw b).size ≤ 2 ^ b * (2 * b + 1) + 1 ∧ (tallyAddCoverLaw b).depth ≤ 2 := by
  have h1 := sizeList_map_le (List.range (2 ^ b)) (tallyAddAtomMinterm b) (M := 2 * b + 1)
    fun ξ _ => (tallyAddAtomMinterm_bdd b ξ).1
  have h2 : depthList ((List.range (2 ^ b)).map (tallyAddAtomMinterm b)) ≤ 2 :=
    depthList_le_iff.2 fun A hA => by
      obtain ⟨ξ, -, rfl⟩ := List.mem_map.1 hA
      exact (tallyAddAtomMinterm_bdd b ξ).2
  rw [List.length_range] at h1
  constructor
  · simp only [Law.size, tallyAddCoverLaw, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Sequent.size_mk, sizeList_nil]
    omega
  · simp only [Law.depth, tallyAddCoverLaw, List.nil_append, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, Sequent.depth_mk, depthList_nil]
    omega

@[blueprint "aux:arithimpl-sumc-tallyadd-cover-derives"
  (statement := /-- \emph{Some minterm of the block is true, in PTK.} If the bits $X_{a+j}$,
    $j<b$, have size $\le M$ and depth $\le e$ and $2^b\le m$, the sequent
    $\Rightarrow\mu_0,\dots,\mu_{2^b-1}$ is derivable (from any hypotheses) with depth $e+4$
    and size $m\cdot2866\,(m(2m+1)+m+2)^6\,(M+1)$: a valid law over $b$ atoms, whose
    derivation by the small-consequence lemma has size $2^b\cdot\mathrm{poly}(2^b)$. -/)]
theorem tallyAdd_cover_derives {hyps : Set (Sequent V)} {X : BitSeq V} {a b m M e : ℕ}
    (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) (hb : 2 ^ b ≤ m) :
    Derives hyps (e + 4) (m * (2866 * (m * (2 * m + 1) + 1 + m + 1) ^ 6) * (M + 1))
      ([] ⟹ (List.range (2 ^ b)).map (tallyAddMinterm X a b)) := by
  have key := Law.derivable_of_valid (tallyAddCoverLaw b) (List.finRange b)
    (fun v _ => List.mem_finRange v) (tallyAddCoverLaw_valid b)
  rw [List.length_finRange] at key
  have hs := key.subst (θ := fun j : Fin b => X (a + j)) (M := M + 1) (e := e)
    (fun j => (hX j j.2).1.trans (Nat.le_succ M)) (Nat.succ_pos M) (fun j => (hX j j.2).2)
  rw [tallyAddCoverLaw_subst] at hs
  obtain ⟨hsz, hdp⟩ := tallyAddCoverLaw_bdd b
  have hbm : b ≤ m := (Nat.lt_two_pow_self).le.trans hb
  have h1 : 2 ^ b * (2 * b + 1) ≤ m * (2 * m + 1) := Nat.mul_le_mul hb (by omega)
  refine ((hs.of_le (by omega) ?_).apply_nil rfl).head
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hb
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)))

/-! #### The schema and the small steps of a case -/

/-- From `⟹ a ∧ ¬b` conclude `⟹ a` and `b ⟹` (an exact count gives the two thresholds). -/
@[blueprint "aux:arithimpl-sumc-tallyaddexactlaw"
  (statement := /-- The law $(\Rightarrow a\wedge\neg b)\vdash(\Rightarrow a),\ (b\Rightarrow)$
    over two formulas. -/)]
def tallyAddExactLaw (a b : Formula V) : Law V where
  hyps := [[] ⟹ [Formula.and [a, neg b]]]
  concl := [[] ⟹ [a], [b] ⟹ []]

@[blueprint "aux:arithimpl-sumc-tallyaddexactlaw-valid"
  (statement := /-- The law $(\Rightarrow a\wedge\neg b)\vdash(\Rightarrow a),(b\Rightarrow)$ is
    valid over two atoms. -/)]
theorem tallyAddExactLaw_valid : (tallyAddExactLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-sumc-tallyaddexactlaw-subst"
  (statement := /-- The law $(\Rightarrow a\wedge\neg b)\vdash(\Rightarrow a),(b\Rightarrow)$ at
    the formulas $a,b$ is the instance of the abstract law. -/)]
theorem tallyAddExactLaw_subst (a b : Formula V) :
    (tallyAddExactLaw (var 0) (var 1) : Law (Fin 2)).subst ![a, b] = tallyAddExactLaw a b := rfl

-- GENERAL: (suggested name `Derives.of_literal`)
@[blueprint "aux:arithimpl-sumc-of-literal"
  (statement := /-- \emph{The truth value given by a literal.} Let $\lambda$ be $A$ if
    $\tau=1$ and $\neg A$ if $\tau=0$. From $\Rightarrow\lambda$ (size $s$): $\Rightarrow A$ if
    $\tau=1$ and $A\Rightarrow$ if $\tau=0$, with size $4(s+4M+3)$ for $|A|\le M$ (a cut with
    $\neg A,A\Rightarrow$). -/)]
theorem _root_.TC0SubExp.PTK.Derives.count_of_literal {hyps : Set (Sequent V)} {A : Formula V}
    {τ : Bool} {d s M : ℕ} (h : Derives hyps d s ([] ⟹ [if τ then A else neg A]))
    (hA : A.size ≤ M) (hd : A.depth + 1 ≤ d) :
    Derives hyps d (4 * (s + (4 * M + 3))) (if τ then [] ⟹ [A] else [A] ⟹ []) := by
  cases τ with
  | true =>
    have h' : Derives hyps d s ([] ⟹ [A]) := by simpa using h
    simpa using h'.mono_bounds le_rfl (by omega)
  | false =>
    have h' : Derives hyps d s ([] ⟹ [neg A]) := by simpa using h
    have n0 : Derives hyps d (4 * M + 3) ([neg A, A] ⟹ []) :=
      (Derives.neg_ax_left A).mono_bounds hd (by omega)
    simpa using h'.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [A]) (Δ₂ := []) n0

@[blueprint "aux:arithimpl-sumc-tallyadd-take-derives"
  (statement := /-- \emph{The bits of a block of known value, as a number.} Let $\xi<2^b$ and
    let $\Rightarrow X_{a+j}$ resp. $X_{a+j}\Rightarrow$ (according to the digit $j$ of $\xi$)
    be derivable with size $t$ for $j<b$. Then for every position $i$ the bit $x_i$ of the
    block $x=(X_a,\dots,X_{a+b-1},\bot,\dots)$ has the truth value of the digit $i$ of $\xi$:
    $\Rightarrow x_i$ resp. $x_i\Rightarrow$ is derivable with size $t+2$ (for $i\ge b$ the bit
    is $\bot$ and the digit is $0$). -/)]
theorem tallyAdd_take_derives {hyps : Set (Sequent V)} {X : BitSeq V} {a b ξ d t : ℕ}
    (hξ : ξ < 2 ^ b) (hd : 1 ≤ d)
    (hXj : ∀ j < b, Derives hyps d t (if ξ.testBit j then [] ⟹ [X (a + j)] else [X (a + j)] ⟹ []))
    (i : ℕ) :
    Derives hyps d (t + 2)
      (if ξ.testBit i then [] ⟹ [BitSeq.take b (BitSeq.shift a X) i]
        else [BitSeq.take b (BitSeq.shift a X) i] ⟹ []) := by
  by_cases hi : i < b
  · have e : BitSeq.take b (BitSeq.shift a X) i = X (a + i) := by
      simp [BitSeq.take, BitSeq.shift, hi]
    rw [e]
    exact (hXj i hi).mono_bounds le_rfl (Nat.le_add_right _ _)
  · have e : BitSeq.take b (BitSeq.shift a X) i = Formula.bot := by simp [BitSeq.take, hi]
    have hbit : ξ.testBit i = false :=
      Nat.testBit_lt_two_pow (hξ.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))
    rw [e, hbit]
    simpa using (Derives.bot_nil (hyps := hyps) (V := V)).mono_bounds hd (Nat.le_add_left 2 t)

@[blueprint "aux:arithimpl-sumc-tallyadd-carry-false"
  (statement := /-- If the conclusions of the law of addition of constants are derivable and
    $a\bmod2^n+c\bmod2^n<2^n$, then $C_n(\underline a,\underline c)\Rightarrow$ is derivable
    (it is the last conclusion). -/)]
theorem tallyAdd_carry_false {hyps : Set (Sequent V)} {a c n d s : ℕ}
    (h : DerivesEach hyps d s (ofNatAddLaw V a c n).concl)
    (hnc : ¬ 2 ^ n ≤ a % 2 ^ n + c % 2 ^ n) :
    Derives hyps d s ([carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n] ⟹ []) := by
  have h' := h.right.head
  split at h'
  · next hc => exact absurd hc hnc
  · exact h'

/-! #### (ii) Sizes, depths, numbers of hypotheses, inequalities -/

@[blueprint "aux:arithimpl-sumc-tallyadd-take-bdd"
  (statement := /-- If the bits $X_{a+j}$, $j<b$, have size $\le M$ and depth $\le e$, every
    bit of the block $x=(X_a,\dots,X_{a+b-1},\bot,\dots)$ has size $\le M+1$ and depth
    $\le e+1$. -/)]
theorem tallyAdd_take_bdd {X : BitSeq V} {a b M e : ℕ}
    (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) (i : ℕ) :
    (BitSeq.take b (BitSeq.shift a X) i).size ≤ M + 1 ∧
      (BitSeq.take b (BitSeq.shift a X) i).depth ≤ e + 1 := by
  unfold BitSeq.take
  split
  · next hi => exact bdd_mono (hX i hi)
  · simp

-- HINT: same shape as `wblockCount_bounded_shift` above (a function that gives the bound of the
-- HINT: bit `k` with `bdd_mono`; `BitSeq.Bounded X n M e` is by definition
-- HINT: `∀ k < n, (X k).size ≤ M ∧ (X k).depth ≤ e`). Here the bit is `tally As k`, which is by
-- HINT: definition `tallyBit As k`; its bound is
-- HINT: `tallyVal_tallyBit_bdd (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n)
-- HINT:   (k : ℕ) : (tallyBit As k).size ≤ n * (2 * (n * M) + 4) + 1 ∧
-- HINT:   (tallyBit As k).depth ≤ e + 4`
-- HINT: (above in this file, used at `n := m`), relaxed by
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) (hM : M ≤ M' := by omega)
-- HINT:   (he : e ≤ e' := by omega) : A.size ≤ M' ∧ A.depth ≤ e'`. The size bound of the statement
-- HINT: is the one of the tally bit plus `M` (a common bound for the tally and for the block).
@[blueprint "aux:arithimpl-sumc-tallyadd-bounded-tally"
  (statement := /-- For a list $\mathbf A$ of at most $m$ formulas of size $\le M$ and depth
    $\le e$, the tally of $\mathbf A$ is $(n,\ m(2mM+4)+1+M,\ e+4)$-bounded, for every
    $n$. -/)]
theorem tallyAdd_bounded_tally {As : List (Formula V)} {m M e : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hℓ : As.length ≤ m) (n : ℕ) :
    BitSeq.Bounded (tally As) n (m * (2 * (m * M) + 4) + 1 + M) (e + 4) := by
  intro k hk
  have h := tallyVal_tallyBit_bdd hAs hℓ k
  exact bdd_mono h (by omega) (by omega)

-- HINT: same shape as `wblockCount_bounded_shift` above (a function that gives the bound of the
-- HINT: bit `k` with `bdd_mono`). Here the bit is `BitSeq.take b (BitSeq.shift a X) k`; its
-- HINT: bound is `tallyAdd_take_bdd (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e)
-- HINT:   (i : ℕ) : (BitSeq.take b (BitSeq.shift a X) i).size ≤ M + 1 ∧
-- HINT:   (BitSeq.take b (BitSeq.shift a X) i).depth ≤ e + 1` (above in this file), relaxed by
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) (hM : M ≤ M' := by omega)
-- HINT:   (he : e ≤ e' := by omega) : A.size ≤ M' ∧ A.depth ≤ e'`. The side conditions are
-- HINT: `M + 1 ≤ m * (2 * (m * M) + 4) + 1 + M` and `e + 1 ≤ e + 4`.
@[blueprint "aux:arithimpl-sumc-tallyadd-bounded-take"
  (statement := /-- If the bits $X_{a+j}$, $j<b$, have size $\le M$ and depth $\le e$, the
    block $x=(X_a,\dots,X_{a+b-1},\bot,\dots)$ is $(n,\ m(2mM+4)+1+M,\ e+4)$-bounded, for all
    $n$ and $m$. -/)]
theorem tallyAdd_bounded_take {X : BitSeq V} {a b M e : ℕ}
    (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) (n m : ℕ) :
    BitSeq.Bounded (BitSeq.take b (BitSeq.shift a X)) n (m * (2 * (m * M) + 4) + 1 + M)
      (e + 4) := by
  intro k hk
  exact bdd_mono (tallyAdd_take_bdd hX k) (by omega) (by omega)

-- HINT: same shape as `length_uaddCongrLaw_hyps` in `TC0SubExp/ArithImpl/AddLawsUnsigned.lean`:
-- HINT: `theorem length_uaddCongrLaw_hyps (X X' Y Y' : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
-- HINT:   (uaddCongrLaw X X' Y Y' n).hyps.length ≤ 4 * m`, proved by unfolding the law and the
-- HINT: lengths with `simp only [uaddCongrLaw, List.length_append, BitSeq.length_eqSeqs]`, then
-- HINT: `omega`. Here the hypotheses of `tallyValLaw As v n` are the explicit list of two
-- HINT: sequents `[[] ⟹ [thr v As], [thr (v + 1) As] ⟹ []]`: unfold `tallyValLaw` and compute the
-- HINT: length (`List.length_cons`, `List.length_nil`).
@[blueprint "aux:arithimpl-sumc-length-tallyval-hyps"
  (statement := /-- The law of the tally of a known count has two hypothesis sequents. -/)]
theorem length_tallyValLaw_hyps (As : List (Formula V)) (v n : ℕ) :
    (tallyValLaw As v n).hyps.length ≤ 2 := by
  simp [tallyValLaw]

-- HINT: same shape as `length_uaddCongrLaw_hyps` in `TC0SubExp/ArithImpl/AddLawsUnsigned.lean`:
-- HINT: `theorem length_uaddCongrLaw_hyps (X X' Y Y' : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
-- HINT:   (uaddCongrLaw X X' Y Y' n).hyps.length ≤ 4 * m`, proved by unfolding the law and the
-- HINT: lengths with `simp only [uaddCongrLaw, List.length_append, BitSeq.length_eqSeqs]`, then
-- HINT: `omega`. Here the hypotheses of `wblockCountLaw X a b ξ As v` are the list
-- HINT: `BitSeq.eqSeqs (BitSeq.shift a X) (BitSeq.ofNat ξ) b ++
-- HINT:   [[] ⟹ [thr v As], [thr (v + 1) As] ⟹ []]`, and
-- HINT: `BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) : (BitSeq.eqSeqs X Y n).length = 2 * n`.
-- HINT: Count: `2 * b + 2` with `b ≤ m`.
@[blueprint "aux:arithimpl-sumc-length-wblockcount-hyps"
  (statement := /-- The law of the count of a weighted block of length $b\le m$ has at most
    $2m+2$ hypothesis sequents. -/)]
theorem length_wblockCountLaw_hyps (X : BitSeq V) (a ξ : ℕ) (As : List (Formula V)) (v : ℕ)
    {b m : ℕ} (hb : b ≤ m) : (wblockCountLaw X a b ξ As v).hyps.length ≤ 2 * m + 2 := by
  simp only [wblockCountLaw, List.length_append, BitSeq.length_eqSeqs, List.length_cons,
    List.length_nil]
  omega

@[blueprint "aux:arithimpl-sumc-tallyadd-two-mul-le"
  (statement := /-- If $2^b\le m$ then $2b\le2m$ (the horizon $2b$ of a window is at most
    $2m$). -/)]
theorem tallyAdd_two_mul_le {b m : ℕ} (hb : 2 ^ b ≤ m) : 2 * b ≤ 2 * m := by
  have h : b < 2 ^ b := Nat.lt_two_pow_self
  omega

-- HINT: same shape as `tallyVal_range_le` and `tallyAdd_two_mul_le` above: state the auxiliary
-- HINT: facts with `have` and finish with `omega`, for which `2 ^ b`, `2 ^ (2 * b)` and the two
-- HINT: remainders are atoms. The facts: `Nat.mod_le (x y : ℕ) : x % y ≤ x`, once for `v` and
-- HINT: once for `ξ`. Count: `v % N + ξ % N ≤ v + ξ < ℓ + 2 ^ b ≤ N` with `N = 2 ^ (2 * b)`.
@[blueprint "aux:arithimpl-sumc-tallyadd-no-carry"
  (statement := /-- \emph{The capacity of a window.} If $\ell+2^b\le2^{2b}$, $v\le\ell$ and
    $\xi<2^b$, then $v\bmod2^{2b}+\xi\bmod2^{2b}<2^{2b}$: the sum of a count and of the value
    of a block has no carry out of the window. -/)]
theorem tallyAdd_no_carry {ℓ b v ξ : ℕ} (hcap : ℓ + 2 ^ b ≤ 2 ^ (2 * b)) (hv : v < ℓ + 1)
    (hξ : ξ < 2 ^ b) : ¬ 2 ^ (2 * b) ≤ v % 2 ^ (2 * b) + ξ % 2 ^ (2 * b) := by
  have h1 : v % 2 ^ (2 * b) ≤ v := Nat.mod_le _ _
  have h2 : ξ % 2 ^ (2 * b) ≤ ξ := Nat.mod_le _ _
  omega

/-! #### One state of a window -/

@[blueprint "aux:arithimpl-sumc-tallyadd-case"
  (statement := /-- \emph{Tallies add, in one state of the window.} There is a constant $c$
    such that for a list $\mathbf A$ of $\ell$ formulas and a block
    $x=(X_a,\dots,X_{a+b-1})$ of formulas of size $\le M$ and depth $\le e$ with
    $\ell+2^b\le2^{2b}$ and $\ell+2^b\le m$, every count $v\le\ell$ and every value
    $\xi<2^b$: if the set $\mathcal H$ contains the sequents $\Rightarrow C_v(\mathbf A)$
    ("exactly $v$ formulas are true") and $\Rightarrow\mu_\xi$ ("the block has the value
    $\xi$"), then each conclusion of the law
    $\mathrm{tally}(\mathbf A)+x\equiv_{2b}\mathrm{tally}(\mathrm{wb}(X;a,b),\mathbf A)$,
    $(C_{2b}(\mathrm{tally}(\mathbf A),x)\Rightarrow)$ is derivable from $\mathcal H$ with
    depth $e+22$ and size $c\,((m+1)(M+1))^c$. In this state both sides are constants:
    $\mathrm{tally}(\mathbf A)\equiv\underline v$, $x\equiv\underline\xi$, the extended list
    has exactly $v+\xi$ true formulas, so its tally is $\underline{v+\xi}$, and
    $\underline v+\underline\xi\equiv\underline{v+\xi}$ without carry is an evaluation of
    closed formulas. -/)]
theorem tallyAdd_case_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (As : List (Formula V)) (X : BitSeq V) (a b v ξ m M e : ℕ),
    As.length + 2 ^ b ≤ 2 ^ (2 * b) → As.length + 2 ^ b ≤ m →
    (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
    (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) →
    v < As.length + 1 → ξ < 2 ^ b →
    ([] ⟹ [Formula.exact v As]) ∈ hyps → ([] ⟹ [tallyAddMinterm X a b ξ]) ∈ hyps →
    DerivesEach hyps (e + 22) (c * ((m + 1) * (M + 1)) ^ c) (tallyAddLaw As X a b).concl := by
  obtain ⟨c₂, h₂⟩ := tallyValLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := ofNatAddLaw_derivable.{u}
  obtain ⟨c₅, h₅⟩ := uaddCongrLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} H As X a b v ξ m M e hcap hm hAs hX hv hξ hE hμ =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    /-- Notation: $T=\mathrm{tally}(\mathbf A)$, $x$ the block as a number,
    $\mathbf A'=\mathrm{wb}(X;a,b),\mathbf A$, $T'=\mathrm{tally}(\mathbf A')$. The horizon of
    the sizes is $m\ge\ell+2^b$ (so $2b\le2m$ and $\mathbf A'$ has at most $m$ formulas); the
    common size bound of the operands of the addition is $M'=m(2mM+4)+1+M$. -/
    have hℓ : As.length ≤ m := by omega
    have hb : 2 ^ b ≤ m := by omega
    have hbm : 2 * b ≤ 2 * m := tallyAdd_two_mul_le hb
    have hb' : b ≤ m := by omega
    have bE := exactCover_exact_bdd hAs hℓ v
    have bW := wblockCount_list_bdd hAs hX
    have bWl := wblockCount_length_le X a b As hm
    have bL' := exactCover_list_bdd bW bWl
    have bμ := tallyAdd_minterm_bdd hX hb' ξ
    /-- Step 1: the two hypotheses of the state. From "exactly $v$":
    $\Rightarrow T_v(\mathbf A)$ and $T_{v+1}(\mathbf A)\Rightarrow$ (a schema). -/
    have hEx : Derives H (e + 22) (2 * (m * M) + 4 + 1) ([] ⟹ [Formula.exact v As]) :=
      Derives.hyp_le hE (by seq_arith) (by seq_arith)
    have hMu : Derives H (e + 22) (m * (M + 1) + 1 + 1) ([] ⟹ [tallyAddMinterm X a b ξ]) :=
      Derives.hyp_le hμ (by seq_arith) (by seq_arith)
    have hCnt : DerivesEach H (e + 22) _ [[] ⟹ [thr v As], [thr (v + 1) As] ⟹ []] :=
      Law.step_of_abstract _ tallyAddExactLaw_valid (k := 4) (by decide) _
        (tallyAddExactLaw_subst (thr v As) (thr (v + 1) As)) (exactCover_atoms hAs hℓ v (v + 1))
        (by omega) (DerivesEach.single hEx)
    /-- Step 2: from the minterm, the truth value of every bit of the block (conjunction
    elimination; for a negative literal a cut with $\neg A,A\Rightarrow$). -/
    have hXj : ∀ j < b, Derives H (e + 22) _
        (if ξ.testBit j then [] ⟹ [X (a + j)] else [X (a + j)] ⟹ []) := fun j hj =>
      Derives.count_of_literal (M := M)
        (hMu.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := [if ξ.testBit j then X (a + j) else neg (X (a + j))])
          (Derives.and_elim_le (N := m * (M + 1) + 1)
            (List.mem_map.2 ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩) (bμ.2.trans (by omega)) bμ.1))
        (hX j hj).1 ((Nat.succ_le_succ (hX j hj).2).trans (by omega))
    /-- Step 3: $T\equiv_{2b}\underline v$ (the tally of a known count). -/
    have hTv : DerivesEach H (e + 22) _
        (BitSeq.eqSeqs (tally As) (BitSeq.ofNat v) (2 * b)) :=
      ((h₂ As v (2 * b) M e hAs).of_le le_rfl
        (polyBound_mono (n' := 3 * m) (by omega) le_rfl)).apply (r := 2) (by omega)
        (length_tallyValLaw_hyps As v (2 * b)) hCnt
    /-- Step 4: $x\equiv_{2b}\underline\xi$ (bit by bit; above $b$ both sides are false). -/
    have hxξ : DerivesEach H (e + 22) _
        (BitSeq.eqSeqs (BitSeq.take b (BitSeq.shift a X)) (BitSeq.ofNat ξ) (2 * b)) :=
      DerivesEach.eqSeqs fun i _ =>
        DerivesEach.count_iff_ofNat (M := M + 1)
          (tallyAdd_take_derives hξ (by omega) hXj i)
          (bdd_mono (tallyAdd_take_bdd hX i)) (by omega) (by omega)
    /-- Step 5: exactly $v+\xi$ formulas of $\mathbf A'$ are true (the chain over the entries
    of the weighted block). -/
    have key := Derives.count_thr_wblock X a b ξ As (S := m * M) (m := m) hξ hXj hCnt.head
      hCnt.tail.head (by omega) bL'.1 hb
    /-- Step 6: $T'\equiv_{2b}\underline{v+\xi}$ (the tally of a known count, for
    $\mathbf A'$). -/
    have hT'v : DerivesEach H (e + 22) _
        (BitSeq.eqSeqs (tally (wblock X a b ++ As)) (BitSeq.ofNat (v + ξ)) (2 * b)) :=
      ((h₂ (wblock X a b ++ As) (v + ξ) (2 * b) M e bW).of_le le_rfl
        (polyBound_mono (n' := 3 * m) (by omega) le_rfl)).apply (r := 2) (by omega)
        (length_tallyValLaw_hyps _ (v + ξ) (2 * b))
        (DerivesEach.cons key.1 (DerivesEach.single key.2))
    /-- Step 7: congruence of addition, $T+x\equiv_{2b}\underline v+\underline\xi$, and the
    carries into $2b$ are equivalent. -/
    have hcong := ((h₅ (tally As) (BitSeq.ofNat v) (BitSeq.take b (BitSeq.shift a X))
      (BitSeq.ofNat ξ) (2 * b) (m * (2 * (m * M) + 4) + 1 + M) (e + 4)
      (tallyAdd_bounded_tally hAs hℓ (2 * b)) (ofNatAdd_bounded_ofNat v (2 * b)).mono_bdd
      (tallyAdd_bounded_take hX (2 * b) m) (ofNatAdd_bounded_ofNat ξ (2 * b)).mono_bdd).of_le
      le_rfl (polyBound_mono (n' := 2 * m) hbm le_rfl)).apply (r := 4 * (2 * m))
      (D := e + 22) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ hbm) (hTv.append hxξ)
    /-- Step 8: addition of constants, $\underline v+\underline\xi\equiv_{2b}
    \underline{v+\xi}$, and no carry into $2b$ (the capacity of the window). -/
    have hconst : DerivesEach H (e + 22) (c₄ * (2 * m + 1) ^ c₄)
        (ofNatAddLaw V v ξ (2 * b)).concl :=
      ((h₄ V v ξ (2 * b)).of_le (by omega)
        (Nat.mul_le_mul_left c₄ (Nat.pow_le_pow_left (by omega) c₄))).apply_nil rfl
    have hcarry0 := tallyAdd_carry_false hconst (tallyAdd_no_carry hcap hv hξ)
    /-- Step 9: the chain $T+x\equiv\underline v+\underline\xi\equiv\underline{v+\xi}\equiv
    T'$, and the carry by a cut. -/
    have hsum := (hcong.left.eqSeqs_trans hconst.left).eqSeqs_trans hT'v.eqSeqs_symm
    have hcarry := hcong.right.iff_mp.cut_append_le
      (Γ₁ := [carry (tally As) (BitSeq.take b (BitSeq.shift a X)) (2 * b)]) (Δ₁ := [])
      (Γ₂ := []) (Δ₂ := []) hcarry0
    have fin := hsum.append (DerivesEach.single hcarry)
    exact fin
  case hf => poly_bdd

end TallyAdd

-- PLAN (carried out; the one place where counting meets binary addition).
-- `T := tally As`, `x := take b (shift a X)`, `T' := tally (wblock X a b ++ As)`,
-- `ℓ := As.length`, horizon `m := ℓ + 2^b`.
-- Two **flat** case distinctions (nested binary ones are not possible: each level of
-- `Derives.by_cases_hyp` multiplies the size by `3 |A| + 3`):
--  (a) on the count: `exactCoverLaw_derivable As`: `⟹ exact 0 As, …, exact ℓ As`;
--  (b) on the value of the block: `⟹ μ 0, …, μ (2^b - 1)` for the minterms
--      `μ ξ := tallyAddMinterm X a b ξ`, the conjunction over `j : Fin b` of the literals
--      `if ξ.testBit j then X (a + j) else neg (X (a + j))` (`tallyAdd_cover_derives`: the
--      instance of the valid law `tallyAddCoverLaw b` over the atoms `Fin b`, by
--      `Law.derivable_of_valid`, size `2^b · poly(2^b)`, and `Law.Derivable.subst`).
--  Tool (`LawCalc`): `DerivesEach.by_cases_range₂ (fun v => Formula.exact v As) μ cover₁
--  cover₂ (fun v hv ξ hξ => …)` with `k₁ := ℓ + 1`, `k₂ := 2 ^ b`, `m₁ := m + 1`, `m₂ := m`;
--  the case `(v, ξ)` is `tallyAdd_case_derivesEach`, of a size `c ((m+1)(M+1))^c` that does
--  not mention `v`, `ξ`.
-- In the case `(v, ξ)` (hypotheses `⟹ exact v As`, `⟹ μ ξ`; from them `⟹ thr v As`,
-- `thr (v+1) As ⟹` by the schema `tallyAddExactLaw`, and the truth values of the bits of the
-- block by `Derives.and_elim_le` and `Derives.count_of_literal`):
--  1. `T ≡_{2b} ofNat v`                       `tallyValLaw_derivable As v (2b)`
--  2. `x ≡_{2b} ofNat ξ`                       the literals; above `b` both sides are `⊥`
--  3. the count of `wblock X a b ++ As` is `v + ξ`      `Derives.count_thr_wblock`
--  4. `T' ≡_{2b} ofNat (v + ξ)`                `tallyValLaw_derivable (wblock X a b ++ As)`
--  5. `uadd T x ≡_{2b} uadd (ofNat v) (ofNat ξ)`, and the carries into `2b` are equivalent
--                                              `uaddCongrLaw_derivable` (1, 2)
--  6. `uadd (ofNat v) (ofNat ξ) ≡_{2b} ofNat (v + ξ)` and `carry (ofNat v) (ofNat ξ) (2b) ⟹`
--                                              `ofNatAddLaw_derivable`
--     (no carry: `v + ξ ≤ ℓ + 2^b - 1 < 2^(2b)` is the capacity hypothesis)
--  7. `eqSeqs_trans` of 5, 6 and 4 reversed; the carry by a cut.
-- `(ℓ + 1) 2^b` cases, each of polynomial size. Depth: `uaddCongrLaw` at operands of depth
-- `e + 4` (`depth_tallyBit_le`): `e + 19`.
@[blueprint "lem:arith-sum-tallyadd-derivable"
  (statement := /-- \emph{Tallies add, in PTK.} For a list $\mathbf A$ of $\ell$ formulas and
    a block $x=(X_a,\dots,X_{a+b-1})$ of formulas of size $\le M$ and depth $\le e$, with
    $\ell+2^b\le2^{2b}$: the law
    $\vdash\mathrm{tally}(\mathbf A)+x\equiv_{2b}\mathrm{tally}(\mathrm{wb}(X;a,b),\mathbf A)$,
    $(C_{2b}(\mathrm{tally}(\mathbf A),x)\Rightarrow)$ is derivable with depth $e+22$ and size
    $c\,((\ell+2^b+1)(M+1))^c$. -/)]
theorem tallyAddLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (As : List (Formula V)) (X : BitSeq V)
    (a b M e : ℕ), As.length + 2 ^ b ≤ 2 ^ (2 * b) → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) →
      (tallyAddLaw As X a b).Derivable (e + 22)
        (c * ((As.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := exactCoverLaw_derivable.{u}
  obtain ⟨c₀, h₀⟩ := tallyAdd_case_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} As X a b M e hcap hAs hX => ?main⟩
  case main =>
    /-- The horizon is $m=\ell+2^b$: the number of states of the window is
    $(\ell+1)\,2^b\le(m+1)\,m$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = As.length + 2 ^ b := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hℓ : As.length ≤ m := hm ▸ Nat.le_add_right _ _
    have hb : 2 ^ b ≤ m := hm ▸ Nat.le_add_left _ _
    have hb' : b ≤ m := (Nat.lt_two_pow_self).le.trans hb
    let H : Set (Sequent V) := {H | H ∈ (tallyAddLaw As X a b).hyps}
    /-- The two covers: some count $v\le\ell$ is exact, and some minterm $\mu_\xi$,
    $\xi<2^b$, of the block is true. -/
    have cov₁ : Derives H (e + 22) _
        ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As) :=
      (((h₁ As M e hAs).of_le (by omega) (polyBound_mono hℓ le_rfl)).apply_nil rfl).head
    have cov₂ : Derives H (e + 22) _ ([] ⟹ (List.range (2 ^ b)).map (tallyAddMinterm X a b)) :=
      (tallyAdd_cover_derives hX hb).mono_depth
    /-- The flat case distinction over the $(\ell+1)\,2^b$ states $(v,\xi)$ of the window;
    in a state the law is derived from the two sequents of the state. -/
    have fin := DerivesEach.by_cases_range₂ (fun v => Formula.exact v As)
      (tallyAddMinterm X a b) cov₁ cov₂
      (fun v hv ξ hξ => h₀ _ As X a b v ξ m M e hcap hm.ge hAs hX hv hξ
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
      (Nat.succ_pos _) (Nat.two_pow_pos b) (m₁ := m + 1) (m₂ := m) (by omega) hb
      (M := 2 * (m * M) + 4 + (m * (M + 1) + 1))
      (fun v _ => (exactCover_exact_bdd hAs hℓ v).1.trans (by omega))
      (fun ξ _ => (tallyAdd_minterm_bdd hX hb' ξ).1.trans (by omega))
    exact fin
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
