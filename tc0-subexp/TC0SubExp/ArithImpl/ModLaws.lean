import TC0SubExp.ArithImpl.SumLawsUnsigned
import TC0SubExp.ArithImpl.LawCalcInd
import TC0SubExp.ArithImpl.ModSem
import TC0SubExp.ArithImpl.ModLawDefs

/-!
# Reduction modulo constants: the laws of the residues modulo a small constant

Theorem module, first of the law files of milestones A7 and A9 (`ModLaws` and
`ModLawsOrder` are independent of each other; `ProdLawsRes` ← `ModLaws`;
`ProdLawsRecon` ← `ModLaws`, `ModLawsOrder`): the derivability of the eight laws of
`TC0SubExp.ArithImpl.ModLawDefs` about the residue indicators. **All eight are proved**,
together with fifteen small lemmas (the truth value, size and depth of formal formulas, bounds
of the atoms of a step, lengths of lists, identities of residues modulo `q`; listed below) that
were stated with `-- HINT:` lines: fourteen were proved by the fill pipeline, one
(`resShift_index_eq`) by hand. Every law is tested for validity on
all assignments for small parameters in `TC0SubExp.ArithImpl.ProdTest`.

1. `modIsValLaw_derivable`: the residue of a known count. `modIs q r As` is the instance of
   the formal formula `modIsAtom q r ℓ` at the thresholds of `As`, and it is decided by the
   evaluation in a counting state (`Derives.decSeq_subst_count`). `modIsVal_decSeq` is the form
   in which it is used.
2. `modOneHotLaw_derivable`: exactly one residue (a flat case distinction over the exact
   count; in a case the family is decided as an indicator family).
3. `resStepLaw_derivable`: **the prefix recurrence**
   `[X]^{W+1}_q = r ⟺ mux(X_W; [X]^W_q = r - 2^W, [X]^W_q = r)`: a flat case distinction over
   the exact count of the weighted list and two cases on the bit `X_W`; one state is
   `resStep_case_derivesEach` (both sides are decided, with the same truth value).
   `resStep_derivesEach` is the form in which it is used. Every law below is derived from it.
4. `resHighLaw_derivable`: false high bits (an unrolled induction, step `resHighStepLaw`).
5. `resCongrLaw_derivable`: congruence (`DerivesEach.resIs_congr` of `LawCalcInd`).
6. `resOfNatLaw_derivable`: the residue of a constant (evaluation of a closed formula).
7. `resAddLaw_derivable`: **additivity** (an unrolled induction over the positions with an
   invariant of `2 q²` sequents; a step has two stages: the 11-atom laws `resAddStepLaw₀`,
   `resAddStepLaw₁` between the three selections, then three cuts with the prefix recurrences
   of `X`, `Y`, `X + Y`, the 7-atom laws `resAddCutLaw₀`, `resAddCutLaw₁`).
8. `resShiftLaw_derivable`: the residue of `2^j Y` (an unrolled induction with an invariant of
   `q` sequents, step `resShiftStepLaw`).

## Form of the statements

As in `TC0SubExp.ArithImpl.SumLawsCount`: operands whose formulas have size `≤ M` and depth
`≤ e`; a law is derivable with depth `e + K` and size `c · ((N + 1)(M + 1))^c`, where `N` is
the sum of the number of bits (or of the length of the list) and of the modulus `q`. The side
condition `1 ≤ q` is a hypothesis (for `q = 0` the weighted list has `2^W - 1` formulas).

The depths of the derivations (the statements have the offsets `8, 8, 10, 10, 8, 8, 20, 12`),
counted with the stated depths of the laws that are used: 1: `e + 4`; 2: `e + 8`
(`modIsValLaw` as stated); 3: `e + 8`; 4: `e + 10` (the prefix recurrence as stated; the step
itself `e + 9`); 5: `e + 4`; 6: `5`; 7: `e + 17` (the step law at atoms of depth `e + 11`, and
the prefix recurrence of the sum, whose bits have depth `e + 7`); 8: `e + 10`.

## Method

The recipe of the module docstrings of `TC0SubExp.ArithImpl.LawCalc` and
`TC0SubExp.ArithImpl.LawCalcInd` (decided states: `decSeq`, `Derives.decSeq_subst_count`,
`Derives.count_of_exact`, `Derives.count_thr_replicate_decSeq`, `Derives.decSeq_subst_bool`,
`DerivesEach.iffSeqs_of_decSeq`, `DerivesEach.oneHotSeqs_of_decSeq`; the bounds
`size_depth_resIs_le` with `indResIsSize`). The index arithmetic modulo `q` (which line of
the invariant fits which atom) is done in Lean before the atoms of an abstract law are
chosen, so that the abstract laws do not know `q`: the sequents are transported along the
identities `resAdd_index_…`, `resShift_index_eq` with `Derives.of_eq`. Helpers of general use
are marked `-- GENERAL:` (`Derives.resStep_decSeq_mux`, `DerivesEach.resShift_range_map`).

## Lemmas that were left to the fill pipeline

Each of them has `-- HINT:` lines whose first word is its class.

* `[A]` (a template of the same shape is proved above the lemma): `resShiftStep_atoms`,
  `resAddStep_atoms`, `resAddCut_atoms` (bounds of the atoms of a step; template
  `resHighStep_atoms`); `resAddInv_bdd` (bounds of the sequents of an invariant; template
  `resShiftInv_bdd`).
* `[B]` (the template is in another file and is quoted in the hint): `modIsAtom_bdd`
  (templates `size_modIs_le`, `depth_modIs_le`), `resStep_modList_bdd` (template
  `wblockCount_list_bdd`), `resOfNat_vars` (template `ofNatAdd_vars_carry`),
  `length_resAdd_concl_le` (template `length_flatMap_oneHotSeqs_le`).
* `[C]` (structural facts): `modIsAtom_eval` (the truth value of the formal residue formula
  in a counting state); `resStep_length_modList_le` (a length); `resStep_index_iff`,
  `resAdd_index_sub`, `resAdd_index_right`, `resAdd_index_twice`, `resShift_index_eq`
  (identities of residues modulo `q` with truncated subtractions).

Their statements were evaluated on small instances.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### The residue of a known count -/

section ModIsVal

variable {V : Type u}

/-- The formal residue formula over the thresholds of a list of length `ℓ`: the atom `u`
stands for "at least `u` formulas are true". -/
@[blueprint "aux:arithimpl-modl-modisatom"
  (statement := /-- The \emph{formal residue formula} over atoms $t_0,t_1,\dots$ ("at least
    $u$ are true"):
    $\mathrm{Mod}^{\mathrm{at}}_{q,r,\ell}:=\bigvee_{v\le\ell,\ v\bmod q=r}(t_v\wedge\neg
    t_{v+1})$. Its instance at $t_u\mapsto T_{\ell,u}(\mathbf A)$ is
    $\mathrm{Mod}_{q,r}(\mathbf A)$ for a list $\mathbf A$ of length $\ell$. -/)]
def modIsAtom (q r ℓ : ℕ) : Formula ℕ :=
  Formula.or (((List.range (ℓ + 1)).filter fun v => v % q = r).map fun v =>
    Formula.and [var v, neg (var (v + 1))])

/-! #### (iii) The instance -/

@[blueprint "aux:arithimpl-modl-modisatom-subst"
  (statement := /-- The instance of the formal residue formula at the thresholds of a list
    $\mathbf A$ of length $\ell$ is $\mathrm{Mod}_{q,r}(\mathbf A)$. -/)]
theorem modIsAtom_subst (q r : ℕ) (As : List (Formula V)) :
    (modIsAtom q r As.length).subst (fun u => thr u As) = modIs q r As := by
  simp [modIsAtom, modIs, Formula.exact, List.map_map, Function.comp_def]

/-! #### (i) The truth value in a counting state -/

-- HINT: [C] the truth value of a disjunction of exact counts when the atom `u` is true iff
-- HINT: `u ≤ v`. Unfold `modIsAtom`, rewrite with
-- HINT: `Formula.eval_or (σ) (As) : (Formula.or As).eval σ = As.any (Formula.eval σ)` and simplify
-- HINT: with `List.any_map`, `Function.comp_def`,
-- HINT: `eval_and_pair (σ) (a b) : (Formula.and [a, b]).eval σ = (a.eval σ && b.eval σ)`,
-- HINT: `Formula.eval_neg`, `Formula.eval_var`, `List.any_eq_true`, `List.mem_filter`,
-- HINT: `List.mem_range`, `Bool.and_eq_true`, `Bool.not_eq_true'`, `decide_eq_true_eq`,
-- HINT: `decide_eq_false_iff_not` (as in the proof of `eval_modIs` in `ModSem.lean`). What remains
-- HINT: is `(∃ w, (w < ℓ + 1 ∧ w % q = r) ∧ w ≤ v ∧ ¬w + 1 ≤ v) ↔ v ≤ ℓ ∧ v % q = r`: from left
-- HINT: to right `w = v` (by `omega`, then substitute); from right to left the witness is `v`.
@[blueprint "aux:arithimpl-modl-modisatom-eval"
  (statement := /-- Under the assignment $t_u\mapsto[u\le v]$ (the state "exactly $v$ are
    true") the formal residue formula $\mathrm{Mod}^{\mathrm{at}}_{q,r,\ell}$ is true iff
    $v\le\ell$ and $v\bmod q=r$. -/)]
theorem modIsAtom_eval (q r ℓ v : ℕ) :
    (modIsAtom q r ℓ).eval (fun u => decide (u ≤ v)) = true ↔ v ≤ ℓ ∧ v % q = r := by
  simp only [modIsAtom, Formula.eval_or, List.any_map, Function.comp_def,
    eval_and_pair, Formula.eval_neg, Formula.eval_var, List.any_eq_true,
    List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨w, ⟨hwℓ, hwq⟩, hwv, hwv'⟩
    have h : w = v := by omega
    exact ⟨by omega, by simpa [h] using hwq⟩
  · rintro ⟨hvℓ, hvq⟩
    exact ⟨v, ⟨by omega, hvq⟩, le_rfl, by omega⟩

/-! #### (ii) Sizes and depths -/

-- HINT: [B] same shape as `size_modIs_le` and `depth_modIs_le` of
-- HINT: `TC0SubExp/ArithImpl/ModSem.lean`:
-- HINT: `theorem size_modIs_le (q r : ℕ) (As : List (Formula V)) :
-- HINT:   (modIs q r As).size ≤ (As.length + 1) * (2 * sizeList As + 5) + 1` (proved with
-- HINT: `sizeList_map_le (l : List ι) (f : ι → Formula V) {M : ℕ} (h : ∀ x ∈ l, (f x).size ≤ M) :
-- HINT:   sizeList (l.map f) ≤ l.length * M`, `List.length_filter_le`, `List.length_range`, then
-- HINT: `rw [modIs, Formula.size_thr]` and `omega`) and
-- HINT: `theorem depth_modIs_le (q r : ℕ) (As : List (Formula V)) :
-- HINT:   (modIs q r As).depth ≤ depthList As + 4` (proved with `Formula.depthList_le_iff :
-- HINT:   depthList As ≤ d ↔ ∀ A ∈ As, A.depth ≤ d` and `Formula.depth_thr`). What differs: the
-- HINT: disjuncts are `Formula.and [var v, neg (var (v + 1))]` over atoms, of size exactly `4`
-- HINT: (`Formula.size_thr`, `Formula.size_neg`, `Formula.size_var`, `Formula.sizeList_cons`,
-- HINT: `Formula.sizeList_nil`) and depth exactly `2`; there are at most `ℓ + 1 ≤ n + 1` of them,
-- HINT: so the size is at most `(n + 1) * 4 + 1` and the depth at most `3`. Unfold `modIsAtom`.
@[blueprint "aux:arithimpl-modl-modisatom-bdd"
  (statement := /-- For $\ell\le n$ the formal residue formula
    $\mathrm{Mod}^{\mathrm{at}}_{q,r,\ell}$ has size $\le4(n+1)+1$ and depth $\le3$. -/)]
theorem modIsAtom_bdd (q r : ℕ) {ℓ n : ℕ} (h : ℓ ≤ n) :
    (modIsAtom q r ℓ).size ≤ 4 * (n + 1) + 1 ∧ (modIsAtom q r ℓ).depth ≤ 3 := by
  constructor
  · unfold modIsAtom
    have hlen : (((List.range (ℓ + 1)).filter fun v => v % q = r).length) ≤ n + 1 := by
      have := List.length_filter_le (fun v => v % q = r) (List.range (ℓ + 1))
      simp only [List.length_range] at this
      omega
    have h := sizeList_map_le ((List.range (ℓ + 1)).filter fun v => v % q = r)
      (fun v => Formula.and [var v, neg (var (v + 1))]) (M := 4) fun v _ => by
        simp only [Formula.size_thr, Formula.size_neg, Formula.size_var, Formula.sizeList_cons,
          Formula.sizeList_nil]
        omega
    rw [Formula.size_thr]
    have h2 := Nat.mul_le_mul_right 4 hlen
    omega
  · unfold modIsAtom
    rw [Formula.depth_thr]
    have key : depthList (((List.range (ℓ + 1)).filter fun v => v % q = r).map fun v =>
        Formula.and [var v, neg (var (v + 1))]) ≤ 2 := by
      rw [Formula.depthList_le_iff]
      intro A hA
      simp only [List.mem_map] at hA
      obtain ⟨v, -, rfl⟩ := hA
      simp only [Formula.depth_thr, Formula.depth_neg, Formula.depth_var,
        Formula.depthList_cons, Formula.depthList_nil]
      omega
    omega

@[blueprint "aux:arithimpl-modl-modis-bdd"
  (statement := /-- For a list $\mathbf A$ of at most $n$ formulas of size $\le M$ and depth
    $\le e$: $\mathrm{Mod}_{q,r}(\mathbf A)$ has size $\le(n+1)(2nM+5)+1$ and depth
    $\le e+4$. -/)]
theorem modIsVal_modIs_bdd (q r : ℕ) {As : List (Formula V)} {n M e : ℕ}
    (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) (hn : As.length ≤ n) :
    (modIs q r As).size ≤ (n + 1) * (2 * (n * M) + 5) + 1 ∧ (modIs q r As).depth ≤ e + 4 := by
  have h := exactCover_list_bdd hAs hn
  have h1 := size_modIs_le q r As
  have h2 := depth_modIs_le q r As
  have h3 : (As.length + 1) * (2 * sizeList As + 5) ≤ (n + 1) * (2 * (n * M) + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact ⟨by omega, by omega⟩

end ModIsVal

-- PLAN (carried out, with the evaluation tool of `LawCalcInd` in place of the three schemas of
-- `tallyValLaw_derivable`). From the hypotheses `⟹ thr v As` and `thr (v + 1) As ⟹` every
-- threshold is decided (`Derives.decSeq_thr_of_count`), hence every formula in the thresholds:
-- `modIs q r As` is the instance of the formal formula `modIsAtom q r ℓ` at `u ↦ thr u As`
-- (`modIsAtom_subst`), and `Derives.decSeq_subst_count` proves or refutes it according to its
-- truth value under `u ↦ (u ≤ v)`, which is `v ≤ ℓ ∧ v % q = r` (`modIsAtom_eval`).
-- If `v > ℓ` the hypotheses are contradictory (`Derives.thr_of_length_lt` and a cut with the
-- first hypothesis): both sequents by weakening. Depth `e + 4`.
@[blueprint "lem:arith-mod-modisval-derivable"
  (statement := /-- \emph{The residue of a known count, in PTK:} for a list $\mathbf A$ of
    $\ell$ formulas of size $\le M$ and depth $\le e$, the law
    $(\Rightarrow T_{\ell,v}(\mathbf A)),\ (T_{\ell,v+1}(\mathbf A)\Rightarrow)\vdash
    (\Rightarrow\mathrm{Mod}_{q,r}(\mathbf A))$ resp.
    $(\mathrm{Mod}_{q,r}(\mathbf A)\Rightarrow)$ is derivable with depth $e+8$ and size
    $c\,((\ell+1)(M+1))^c$. -/)]
theorem modIsValLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q r : ℕ) (As : List (Formula V))
    (v M e : ℕ), (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (modIsValLaw q r As v).Derivable (e + 8) (c * ((As.length + 1) * (M + 1)) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q r As v M e hAs => ?main⟩
  case main =>
    /-- The horizon is the length $n=\ell$ of the list; all budgets are expressions in $n$
    and $M$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = As.length := ⟨_, rfl⟩
    rw [← hn]
    refine Law.Derivable.of_le ?core le_rfl (hc n M)
    have hℓ : As.length ≤ n := hn.ge
    let H : Set (Sequent V) := {H | H ∈ (modIsValLaw q r As v).hyps}
    have bL := exactCover_list_bdd hAs hℓ
    have bT := fun j => exactCover_thr_bdd hAs hℓ j
    have bmod := modIsVal_modIs_bdd q r hAs hℓ
    /-- The two hypotheses of the law: at least $v$ and not at least $v+1$ formulas are
    true. -/
    have h₁ : Derives H (e + 8) (n * M + 2) ([] ⟹ [thr v As]) :=
      Derives.hyp_le (by simp [H, modIsValLaw])
        (by
          have := bT v
          seq_arith)
        (by
          have := bT v
          seq_arith)
    have h₂ : Derives H (e + 8) (n * M + 2) ([thr (v + 1) As] ⟹ []) :=
      Derives.hyp_le (by simp [H, modIsValLaw])
        (by
          have := bT (v + 1)
          seq_arith)
        (by
          have := bT (v + 1)
          seq_arith)
    /-- Evaluation in the counting state: the residue formula is the instance of the formal
    formula at the thresholds, and it is decided by its truth value under
    $t_u\mapsto[u\le v]$, which is "$v\le\ell$ and $v\bmod q=r$". -/
    have key := Derives.decSeq_subst_count As (modIsAtom q r As.length) h₁ h₂ bL.1
      (e := e + 1) (by omega) (N := 4 * (n + 1) + 1) (k := 3) (modIsAtom_bdd q r hℓ) (by omega)
    rw [modIsAtom_subst] at key
    have key' := key.decSeq_congr (modIsAtom_eval q r As.length v)
    /-- If $v>\ell$ the hypotheses are contradictory: the empty sequent. -/
    have hE : As.length < v → Derives H (e + 8) _ ([] ⟹ []) := fun hv =>
      h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
        ((Derives.thr_of_length_lt hv).mono_bounds (d' := e + 8) (s' := n * M + 2) (by omega)
          (by omega))
    /-- The two cases $v\le\ell$ (the evaluation) and $v>\ell$ (weakening of the empty
    sequent) are joined; the sizes add up. -/
    have hfin : Derives H (e + 8) _ (decSeq (v % q = r) (modIs q r As)) :=
      Derives.count_dichotomy (v ≤ As.length)
        (fun hv => key'.decSeq_congr (and_iff_right hv))
        (fun hv => Derives.decSeq_intro
          (fun _ => (hE (not_le.1 hv)).weaken_le (Γ' := []) (Δ' := [modIs q r As])
            (List.Subset.refl _) (List.nil_subset _)
            (by
              have := bmod.2
              seq_arith)
            (L := (n + 1) * (2 * (n * M) + 5) + 2)
            (by
              have := bmod.1
              seq_arith))
          (fun _ => (hE (not_le.1 hv)).weaken_le (Γ' := [modIs q r As]) (Δ' := [])
            (List.nil_subset _) (List.Subset.refl _)
            (by
              have := bmod.2
              seq_arith)
            (L := (n + 1) * (2 * (n * M) + 5) + 2)
            (by
              have := bmod.1
              seq_arith)))
    have fin := DerivesEach.single hfin
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-modl-modisval-decseq"
  (statement := /-- \emph{The residue of a known count, as it is used.} There is a constant
    $c$ such that for a list $\mathbf A$ of at most $n$ formulas of size $\le M$ and depth
    $\le e$ and every set $\mathcal H$ of hypotheses: from $\Rightarrow T_v(\mathbf A)$ and
    $T_{v+1}(\mathbf A)\Rightarrow$ (derivable with depth $D\ge e+8$ and size $t$) the sequent
    $\mathrm{dec}_{v\bmod q=r}(\mathrm{Mod}_{q,r}(\mathbf A))$ is derivable with depth $D$ and
    size $4t+c\,((n+1)(M+1))^c$. -/)]
theorem modIsVal_decSeq : ∃ c : ℕ, ∀ {V : Type u} {hyps : Set (Sequent V)} (q r : ℕ)
    (As : List (Formula V)) {v n M e D t : ℕ}, (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
    As.length ≤ n → e + 8 ≤ D → Derives hyps D t ([] ⟹ [thr v As]) →
    Derives hyps D t ([thr (v + 1) As] ⟹ []) →
      Derives hyps D (2 * (t + t) + c * ((n + 1) * (M + 1)) ^ c)
        (decSeq (v % q = r) (modIs q r As)) := by
  obtain ⟨c, hc⟩ := modIsValLaw_derivable.{u}
  exact ⟨c, fun {V hyps} q r As {v n M e D t} hAs hn hD h₁ h₂ =>
    ((Law.Derivable.of_le (hc q r As v M e hAs) le_rfl (polyBound_mono hn le_rfl)).apply (r := 2)
      hD (by simp [modIsValLaw]) (DerivesEach.cons h₁ (DerivesEach.single h₂))).head⟩

-- PLAN (carried out; prototype of the author of `LawCalcInd`). Flat case distinction over the
-- exact count (`DerivesEach.by_cases_range` with the cover `exactCoverLaw_derivable`, cases
-- `E v = exact v As`, `v ≤ ℓ`). In the case `v` (`⟹ exact v As`, hence `⟹ thr v As` and
-- `thr (v + 1) As ⟹` by `Derives.count_of_exact`): `modIsVal_decSeq` decides every
-- `modIs q r As` as the indicator of `v % q`, and a family that is decided as an indicator
-- family is one-hot (`DerivesEach.oneHotSeqs_of_decSeq`).
@[blueprint "lem:arith-mod-modonehot-derivable"
  (statement := /-- \emph{Exactly one residue, in PTK:} for $q\ge1$ and a list $\mathbf A$ of
    $\ell$ formulas of size $\le M$ and depth $\le e$, the law
    $\vdash\mathrm{OneHot}_q(r\mapsto\mathrm{Mod}_{q,r}(\mathbf A))$ is derivable with depth
    $e+8$ and size $c\,((\ell+q+1)(M+1))^c$. -/)]
theorem modOneHotLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (As : List (Formula V))
    (M e : ℕ), 1 ≤ q → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (modOneHotLaw q As).Derivable (e + 8) (c * ((As.length + q + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := exactCoverLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := modIsVal_decSeq.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q As M e hq hAs => ?main⟩
  case main =>
    /-- The horizon is $n=\ell+q$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = As.length + q := ⟨_, rfl⟩
    rw [← hn]
    refine Law.Derivable.of_le ?core le_rfl (hc n M)
    have hℓ : As.length ≤ n := by omega
    have hqn : q ≤ n := by omega
    let H : Set (Sequent V) := {H | H ∈ (modOneHotLaw q As).hyps}
    have bL := exactCover_list_bdd hAs hℓ
    have bE := fun j => exactCover_exact_bdd hAs hℓ j
    have bmod : ∀ r < q, (modIs q r As).size ≤ (n + 1) * (2 * (n * M) + 5) + 1 ∧
        (modIs q r As).depth ≤ e + 8 := fun r _ => bdd_mono (modIsVal_modIs_bdd q r hAs hℓ)
    /-- The cover: some count is exact. -/
    have cover : Derives H (e + 8) (c₁ * ((n + 1) * (M + 1)) ^ c₁)
        ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As) :=
      ((h₁ As M e hAs).apply_nil rfl).head.mono_bounds (by omega) (polyBound_mono hℓ le_rfl)
    /-- The case of the exact count $v$: the two thresholds, and the family is decided as the
    indicator family of $v\bmod q$, hence one-hot. -/
    have fin := DerivesEach.by_cases_range (fun v => Formula.exact v As) cover
      (fun v _ =>
        have hex : Derives (insert ([] ⟹ [Formula.exact v As]) H) (e + 8) (2 * (n * M) + 5)
            ([] ⟹ [Formula.exact v As]) :=
          Derives.hyp_le (Set.mem_insert _ _)
            (by
              have := bE v
              seq_arith)
            (by
              have := bE v
              seq_arith)
        have hc := Derives.count_of_exact hex bL.1
        DerivesEach.oneHotSeqs_of_decSeq (b := v % q)
          (fun r _ => (h₂ q r As hAs hℓ le_rfl hc.1 hc.2).decSeq_congr eq_comm)
          (Nat.mod_lt _ hq) bmod hqn)
      (Nat.succ_pos _) (m := n + 1) (by omega) (fun j _ => (bE j).1)
    exact fin
  case hf => poly_bdd

/-! ### The prefix recurrence -/

section ResStep

variable {V : Type u}

/-! #### A selection in a decided state -/

-- GENERAL: (suggested name `Derives.decSeq_mux`) a `mux` of three decided formulas is decided.
@[blueprint "aux:arithimpl-modl-decseq-mux"
  (statement := /-- \emph{A selection in a decided state.} From $\mathrm{dec}_p(c)$,
    $\mathrm{dec}_{p_a}(a)$, $\mathrm{dec}_{p_b}(b)$ (sizes $t_1,t_2,t_3$), for formulas of size
    $\le M$ and depth $\le e$: $\mathrm{dec}_{\text{if }p\text{ then }p_a\text{ else }p_b}
    (\mathrm{mux}(c;a,b))$ with depth $d\ge e+3$ and size
    $8(t_1+t_2+t_3)+200\cdot8^6(M+1)$ (evaluation in a decided state). -/)]
theorem _root_.TC0SubExp.PTK.Derives.resStep_decSeq_mux {hyps : Set (Sequent V)}
    {c a b : Formula V} {p pa pb : Prop} [Decidable p] [Decidable pa] [Decidable pb]
    {M e d t₁ t₂ t₃ : ℕ} (hc : Derives hyps d t₁ (decSeq p c))
    (ha : Derives hyps d t₂ (decSeq pa a)) (hb : Derives hyps d t₃ (decSeq pb b))
    (bc : c.size ≤ M ∧ c.depth ≤ e) (ba : a.size ≤ M ∧ a.depth ≤ e)
    (bb : b.size ≤ M ∧ b.depth ≤ e) (hd : e + 3 ≤ d) :
    Derives hyps d (8 * (t₁ + t₂ + t₃) + 200 * 8 ^ 6 * (M + 1))
      (decSeq (if p then pa else pb) (mux c a b)) := by
  have table : ∀ x y z : Bool,
      (mux (var 0) (var 1) (var 2) : Formula (Fin 3)).eval ![x, y, z] = (if x then y else z) := by
    decide
  have atoms : ∀ v, (![c, a, b] v).size ≤ M ∧ (![c, a, b] v).depth ≤ e :=
    bdd_vecCons bc <| bdd_vecCons ba <| bdd_vecCons bb bdd_vecEmpty
  have key := Derives.decSeq_subst_bool ![decide p, decide pa, decide pb] ![c, a, b]
    (mux (var 0) (var 1) (var 2)) (t := t₁ + t₂ + t₃) (N := 8) (k := 3)
    (fun v _ => by
      fin_cases v
      · exact (hc.mono_bounds le_rfl (by omega)).decSeq_congr (by simp)
      · exact (ha.mono_bounds le_rfl (by omega)).decSeq_congr (by simp)
      · exact (hb.mono_bounds le_rfl (by omega)).decSeq_congr (by simp))
    (fun v _ => atoms v) (by decide) (by omega)
  exact key.decSeq_congr (by
    rw [table]
    by_cases hp : p <;> simp [hp])

/-! #### The arithmetic of the residues -/

-- HINT: [C] a fact about residues modulo `q`. Split on `p` (`by_cases hp : p`, then
-- HINT: `simp only [hp, ↓reduceIte]`, in the second case also `Nat.add_zero`; the second case is
-- HINT: then closed, or is `Iff.rfl`). In the first case the goal is
-- HINT: `(v + c) % q = r ↔ v % q = (r + q - c) % q`. Use
-- HINT: `shiftInd_index_iff {q d r b : ℕ} (hr : r < q) (hb : b < q) :
-- HINT:   (r + q - d % q) % q = b ↔ r = (b + d) % q` (`LawCalcInd.lean`) at `d := c`,
-- HINT: `b := v % q` (`Nat.mod_lt v (by omega) : v % q < q`), with
-- HINT: `Nat.mod_eq_of_lt hc : c % q = c` and `Nat.mod_add_mod (m n k : ℕ) :
-- HINT:   (m % n + k) % n = (m + k) % n`; both sides of the equations have to be exchanged
-- HINT: (`eq_comm`).
@[blueprint "aux:arithimpl-modl-resstep-index"
  (statement := /-- For $c,r<q$ and a proposition $p$: $(v+[p]\,c)\bmod q=r$ iff
    $v\bmod q=(r+q-c)\bmod q$ (if $p$), resp. $v\bmod q=r$ (if not $p$). -/)]
theorem resStep_index_iff {q c r v : ℕ} (p : Prop) [Decidable p] (hc : c < q) (hr : r < q) :
    (v + if p then c else 0) % q = r ↔
      if p then v % q = (r + q - c) % q else v % q = r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    have hcq : c % q = c := Nat.mod_eq_of_lt hc
    have hvq : v % q < q := Nat.mod_lt v (by omega)
    have hkey := shiftInd_index_iff (q := q) (d := c) (r := r) (b := v % q) hr hvq
    rw [hcq] at hkey
    rw [Nat.add_mod, hcq]
    exact ⟨fun h => (hkey.mpr h.symm).symm, fun h => (hkey.mp h.symm).symm⟩
  · simp [hp]

-- HINT: [C] a pure inequality about the length of the weighted list. Use
-- HINT: `length_modList_le {q : ℕ} (hq : 0 < q) (X : BitSeq V) (n : ℕ) :
-- HINT:   (modList q X n).length ≤ n * (q - 1)` (`ModSem.lean`), then
-- HINT: `Nat.mul_le_mul (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d` with `W ≤ m` and
-- HINT: `q - 1 ≤ m` (`omega`), and `le_trans`.
@[blueprint "aux:arithimpl-modl-resstep-length"
  (statement := /-- For $1\le q\le m$ and $W\le m$ the weighted list $\mathrm{ml}_q(X;W)$ has
    at most $m^2$ formulas. -/)]
theorem resStep_length_modList_le {q W m : ℕ} (hq : 1 ≤ q) (X : BitSeq V) (hW : W ≤ m)
    (hqm : q ≤ m) : (modList q X W).length ≤ m * m := by
  have h := length_modList_le (q := q) (by omega) X W
  calc (modList q X W).length ≤ W * (q - 1) := h
    _ ≤ m * m := Nat.mul_le_mul hW (by omega)

/-! #### (ii) Sizes and depths -/

-- HINT: [B] same shape as `wblockCount_list_bdd` of `TC0SubExp/ArithImpl/SumLawsCount.lean`:
-- HINT: `theorem wblockCount_list_bdd {X : BitSeq V} {a b : ℕ} {As : List (Formula V)} {M e : ℕ}
-- HINT:   (hAs : ∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e)
-- HINT:   (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) :
-- HINT:   ∀ A ∈ wblock X a b ++ As, A.size ≤ M ∧ A.depth ≤ e` (introduce `A` and its membership,
-- HINT: obtain the position of `A` in the list, apply the hypothesis on the bits). Here the list
-- HINT: is `modList q X W` and the position comes from
-- HINT: `mem_modList {q : ℕ} {X : BitSeq V} {n : ℕ} {A : Formula V} (h : A ∈ modList q X n) :
-- HINT:   ∃ k < n, A = X k` (`ModSem.lean`); `BitSeq.Bounded X W M e` is by definition
-- HINT: `∀ k < W, (X k).size ≤ M ∧ (X k).depth ≤ e`.
@[blueprint "aux:arithimpl-modl-resstep-modlist-bdd"
  (statement := /-- If $X$ is $(W,M,e)$-bounded, every formula of the weighted list
    $\mathrm{ml}_q(X;W)$ has size $\le M$ and depth $\le e$. -/)]
theorem resStep_modList_bdd (q : ℕ) {X : BitSeq V} {W M e : ℕ} (hX : BitSeq.Bounded X W M e) :
    ∀ A ∈ modList q X W, A.size ≤ M ∧ A.depth ≤ e := by
  intro A hA
  obtain ⟨k, hk, rfl⟩ := mem_modList hA
  exact hX k hk

@[blueprint "aux:arithimpl-modl-resstep-mux-bdd"
  (statement := /-- If $c$ has size $\le M$ and depth $\le e$ and $a,b$ have size $\le R$ and
    depth $\le e+4$, then $\mathrm{mux}(c;a,b)$ has size $\le2M+2R+4$ and depth
    $\le e+6$. -/)]
theorem resStep_mux_bdd {c a b : Formula V} {M R e : ℕ} (hc : c.size ≤ M ∧ c.depth ≤ e)
    (ha : a.size ≤ R ∧ a.depth ≤ e + 4) (hb : b.size ≤ R ∧ b.depth ≤ e + 4) :
    (mux c a b).size ≤ 2 * M + 2 * R + 4 ∧ (mux c a b).depth ≤ e + 6 := by
  rw [size_mux, depth_mux]
  omega

end ResStep

/-! #### One state -/

@[blueprint "aux:arithimpl-modl-resstep-case"
  (statement := /-- \emph{The prefix recurrence in one state.} There is a constant $c$ such
    that for $q\ge1$, a $(W+1,M,e)$-bounded $X$, $W+q\le m$, $r<q$, a count $v$ and a
    proposition $p$: if the set $\mathcal H$ contains the sequents
    $\Rightarrow C_v(\mathrm{ml}_q(X;W))$ ("the weighted list has exactly $v$ true formulas")
    and $\mathrm{dec}_p(X_W)$, then the two sequents of
    $([X]^{W+1}_q=r)\Leftrightarrow\mathrm{mux}(X_W;[X]^W_q=(r-c_W)\bmod q,[X]^W_q=r)$ are
    derivable from $\mathcal H$ with depth $e+10$ and size $c\,((m+1)(M+1))^c$. In this state
    the count of $\mathrm{ml}_q(X;W+1)$ is $v+[p]\,c_W$, so both sides are decided, with the
    same truth value. -/)]
theorem resStep_case_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q : ℕ)
    (X : BitSeq V) (W r v m M e : ℕ) (p : Prop) [Decidable p],
    1 ≤ q → BitSeq.Bounded X (W + 1) M e → W + q ≤ m → r < q →
    ([] ⟹ [Formula.exact v (modList q X W)]) ∈ hyps → decSeq p (X W) ∈ hyps →
    DerivesEach hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
      (Formula.iffSeqs (resIs q X (W + 1) r)
        (mux (X W) (resIs q X W ((r + q - 2 ^ W % q) % q)) (resIs q X W r))) := by
  obtain ⟨c₂, h₂⟩ := modIsVal_decSeq.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
    ⟨c, fun {V} H q X W r v m M e p _ hq hX hm hr hE hP =>
      DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    /-- Notation: $L=\mathrm{ml}_q(X;W)$, $c_W=2^W\bmod q$,
    $L'=\mathrm{ml}_q(X;W+1)=X_W^{(c_W)},L$ (by definition). Both lists have at most $m^2$
    formulas of size $\le M$ and depth $\le e$. -/
    have hW : W + 1 ≤ m := by omega
    have hqm : q ≤ m := by omega
    have hX₀ : BitSeq.Bounded X W M e := hX.mono (Nat.le_succ W) le_rfl le_rfl
    have bA := resStep_modList_bdd q hX₀
    have bA' := resStep_modList_bdd q hX
    have hℓ := resStep_length_modList_le hq X (Nat.le_of_succ_le hW) hqm
    have hℓ' := resStep_length_modList_le hq X hW hqm
    have bL := exactCover_list_bdd bA hℓ
    have bL' := exactCover_list_bdd bA' hℓ'
    have bE := exactCover_exact_bdd bA hℓ v
    have bXW := hX W (Nat.lt_succ_self W)
    have hcq : 2 ^ W % q < q := Nat.mod_lt _ hq
    have bR := fun r' => size_depth_resIs_le hq hX₀ (Nat.le_of_succ_le hW) hqm r'
    have bR' := size_depth_resIs_le hq hX hW hqm r
    /-- The state: the exact count of $L$, hence its two thresholds, and the decided bit. -/
    have hEx : Derives H (e + 10) (2 * (m * m * M) + 4 + 1)
        ([] ⟹ [Formula.exact v (modList q X W)]) :=
      Derives.hyp_le hE (by seq_arith) (by seq_arith)
    have hF : Derives H (e + 10) (M + 1) (decSeq p (X W)) :=
      Derives.hyp_le hP
        (by
          rw [(size_depth_decSeq p (X W)).2]
          omega)
        (by
          rw [(size_depth_decSeq p (X W)).1]
          omega)
    have hcnt := Derives.count_of_exact hEx bL.1
    /-- The count of $L'$: the $c_W$ copies of the decided bit add $[p]\,c_W$. -/
    have hcnt' := Derives.count_thr_replicate_decSeq (X W) (2 ^ W % q) (modList q X W) hF
      hcnt.1 hcnt.2 (S := m * m * M) (le_trans (Nat.succ_le_succ bL'.2) (by omega)) bL'.1
    have hT₁ := hcnt'.1.mono_bounds le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hcq.le.trans hqm)) _)
    have hT₂ := hcnt'.2.mono_bounds le_rfl
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hcq.le.trans hqm)) _)
    /-- The three residue indicators are decided by the counts. -/
    have hA' := h₂ q r (modList q X (W + 1)) bA' hℓ' (by omega) hT₁ hT₂
    have hA₁ := h₂ q ((r + q - 2 ^ W % q) % q) (modList q X W) bA hℓ (by omega) hcnt.1 hcnt.2
    have hA₀ := h₂ q r (modList q X W) bA hℓ (by omega) hcnt.1 hcnt.2
    /-- The selection is decided, and the truth values agree (arithmetic modulo $q$). -/
    have hmux := Derives.resStep_decSeq_mux hF hA₁ hA₀ (M := M + indResIsSize m M) (e := e + 4)
      (bdd_mono bXW) (bdd_mono (bR _)) (bdd_mono (bR _)) (by omega)
    have fin := DerivesEach.iffSeqs_of_decSeq hA' hmux (resStep_index_iff p hcq hr)
      (M := 2 * M + 2 * indResIsSize m M + 4) (bdd_mono bR')
      (bdd_mono (resStep_mux_bdd bXW (bR _) (bR _)))
    exact fin
  case hf => poly_bdd

-- PLAN (carried out). `L := modList q X W`, `c := 2 ^ W % q`, `L' := modList q X (W + 1)`,
-- which is `List.replicate c (X W) ++ L` by `modList_succ` (`rfl`). For every `r < q`: a flat
-- case distinction over the exact count `v ≤ ℓ` of `L` (`DerivesEach.by_cases_range`, cover
-- `exactCoverLaw_derivable`), and in each case two cases on the formula `X W`
-- (`DerivesEach.by_cases_hyp_le`). One state is `resStep_case_derivesEach`:
-- `⟹ thr v L`, `thr (v + 1) L ⟹`; `Derives.count_thr_replicate_decSeq` gives the count
-- `v + c τ` of `L'` (`τ` the truth value of `X W`); `modIsVal_decSeq` decides
-- `resIs q X (W + 1) r` (from the count of `L'`), `resIs q X W r` and
-- `resIs q X W ((r + q - c) % q)` (from `v`); the `mux` is decided by evaluation
-- (`Derives.resStep_decSeq_mux`). The truth values agree: `resStep_index_iff`;
-- `DerivesEach.iffSeqs_of_decSeq`. Depth: the `mux` has depth `e + 6`; the derivation `e + 8`.
@[blueprint "lem:arith-mod-resstep-derivable"
  (statement := /-- \emph{The prefix recurrence of the residues, in PTK:} for $q\ge1$ and a
    bit sequence $X$ whose first $W+1$ bits have size $\le M$ and depth $\le e$, the law
    $\vdash([X]^{W+1}_q=r)\Leftrightarrow\mathrm{mux}(X_W;[X]^W_q=(r-c_W)\bmod q,[X]^W_q=r)$
    ($r<q$) is derivable with depth $e+10$ and size $c\,((W+q+1)(M+1))^c$. -/)]
theorem resStepLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (X : BitSeq V) (W M e : ℕ),
    1 ≤ q → BitSeq.Bounded X (W + 1) M e →
      (resStepLaw q X W).Derivable (e + 10) (c * ((W + q + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := exactCoverLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := resStep_case_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q X W M e hq hX => ?main⟩
  case main =>
    /-- The horizon is $m=W+q$; the weighted list $L=\mathrm{ml}_q(X;W)$ has at most $m^2$
    formulas. -/
    obtain ⟨m, hm⟩ : ∃ m, m = W + q := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hW : W ≤ m := by omega
    have hqm : q ≤ m := by omega
    let H : Set (Sequent V) := {H | H ∈ (resStepLaw q X W).hyps}
    have bA := resStep_modList_bdd q (hX.mono (Nat.le_succ W) le_rfl le_rfl)
    have hℓ := resStep_length_modList_le hq X hW hqm
    have bE := fun j => exactCover_exact_bdd bA hℓ j
    have bXW := hX W (Nat.lt_succ_self W)
    /-- The cover: some count of $L$ is exact. -/
    have cover : Derives H (e + 10) (c₁ * ((m * m + 1) * (M + 1)) ^ c₁)
        ([] ⟹ (List.range ((modList q X W).length + 1)).map fun v =>
          Formula.exact v (modList q X W)) :=
      ((h₁ (modList q X W) M e bA).apply_nil rfl).head.mono_bounds (by omega)
        (polyBound_mono hℓ le_rfl)
    /-- For every residue $r<q$: the flat case distinction over the exact count $v$ of $L$,
    and the two cases of the bit $X_W$; each state is the lemma above. -/
    have fin : DerivesEach H (e + 10) _
        (BitSeq.eqSeqs (resIs q X (W + 1))
          (fun r => mux (X W) (resIs q X W ((r + q - 2 ^ W % q) % q)) (resIs q X W r)) q) :=
      DerivesEach.eqSeqs fun r hr =>
        DerivesEach.by_cases_range (fun v => Formula.exact v (modList q X W)) cover
          (fun v _ => DerivesEach.by_cases_hyp_le (X W) (M := M)
            (h₂ _ q X W r v m M e True hq hX hm.ge hr
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
            (h₂ _ q X W r v m M e False hq hX hm.ge hr
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
            (bdd_mono bXW))
          (Nat.succ_pos _) (m := m * m + 1) (by omega) (fun j _ => (bE j).1)
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-modl-resstep-each"
  (statement := /-- \emph{The prefix recurrence, as it is used.} There is a constant $c$ such
    that for $q\ge1$, an $(i+1,M,e)$-bounded $X$, $i+q\le m$, $r<q$ and every set $\mathcal H$
    of hypotheses, the two sequents of
    $([X]^{i+1}_q=r)\Leftrightarrow\mathrm{mux}(X_i;[X]^i_q=(r-c_i)\bmod q,[X]^i_q=r)$ are
    derivable from $\mathcal H$ with depth $e+10$ and size $c\,((m+1)(M+1))^c$ (a bound that
    does not depend on the position $i$). -/)]
theorem resStep_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q : ℕ)
    (X : BitSeq V) (i m M e r : ℕ), 1 ≤ q → BitSeq.Bounded X (i + 1) M e → i + q ≤ m → r < q →
      DerivesEach hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs (resIs q X (i + 1) r)
          (mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r))) := by
  obtain ⟨c, hc⟩ := resStepLaw_derivable.{u}
  exact ⟨c, fun hyps q X i m M e r hq hX hm hr =>
    (DerivesEach.eqSeqs_bit (X := resIs q X (i + 1))
      (Y := fun r => mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r))
      ((hc q X i M e hq hX).apply_nil rfl) hr).mono_bounds le_rfl (polyBound_mono hm le_rfl)⟩

/-! ### False high bits -/

section ResHigh

variable {V : Type u}

/-- The step of `resHighLaw`: with the new bit false, the prefix recurrence gives the residue
of the shorter prefix, which is the residue of the first `W` bits by the invariant. -/
@[blueprint "aux:arithimpl-modl-reshighsteplaw"
  (statement := /-- The law $(x\Rightarrow),\ u\Leftrightarrow\mathrm{mux}(x;a,b),\
    b\Leftrightarrow w\vdash u\Leftrightarrow w$ over five formulas ($x$: the bit at position
    $k$; $a,b$: residue indicators at $k$; $u$: the indicator at $k+1$; $w$: the indicator at
    $W$). -/)]
def resHighStepLaw (x a b u w : Formula V) : Law V where
  hyps := [[x] ⟹ []] ++ Formula.iffSeqs u (mux x a b) ++ Formula.iffSeqs b w
  concl := Formula.iffSeqs u w

/-! #### (i) Validity, (iii) instances -/

@[blueprint "aux:arithimpl-modl-reshighsteplaw-valid"
  (statement := /-- The step law of the false high bits is valid over five atoms. -/)]
theorem resHighStepLaw_valid :
    (resHighStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-modl-reshighsteplaw-subst"
  (statement := /-- The step law of the false high bits at the formulas $x,a,b,u,w$ is the
    instance of the abstract law. -/)]
theorem resHighStepLaw_subst (x a b u w : Formula V) :
    (resHighStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).subst
      ![x, a, b, u, w] = resHighStepLaw x a b u w := rfl

/-! #### (ii) Sizes and depths -/

@[blueprint "aux:arithimpl-modl-reshighstep-atoms"
  (statement := /-- If $x$ has size $\le M$ and depth $\le e$ and $a,b,u,w$ have size $\le R$
    and depth $\le e+4$, the five formulas $x,a,b,u,w$ have size $\le M+R$ and depth
    $\le e+4$. -/)]
theorem resHighStep_atoms {x a b u w : Formula V} {M R e : ℕ} (hx : x.size ≤ M ∧ x.depth ≤ e)
    (ha : a.size ≤ R ∧ a.depth ≤ e + 4) (hb : b.size ≤ R ∧ b.depth ≤ e + 4)
    (hu : u.size ≤ R ∧ u.depth ≤ e + 4) (hw : w.size ≤ R ∧ w.depth ≤ e + 4) :
    ∀ v, (![x, a, b, u, w] v).size ≤ M + R ∧ (![x, a, b, u, w] v).depth ≤ e + 4 :=
  bdd_vecCons (bdd_mono hx) <| bdd_vecCons (bdd_mono ha) <| bdd_vecCons (bdd_mono hb) <|
    bdd_vecCons (bdd_mono hu) <| bdd_vecCons (bdd_mono hw) bdd_vecEmpty

end ResHigh

-- PLAN (carried out). `W' = W + n`. Unrolled induction over `i ≤ n`
-- (`DerivesEach.of_invariant`) with the invariant
-- `Inv i := BitSeq.eqSeqs (resIs q X (W + i)) (resIs q X W) q` (`2 q` sequents). Base:
-- reflexivity. Step: `resStep_derivesEach` at `k = W + i`, the hypothesis `X k ⟹`, the line of
-- `Inv i` and the 5-atom schema `resHighStepLaw`. Depth `e + 9`.
@[blueprint "lem:arith-mod-reshigh-derivable"
  (statement := /-- \emph{False high bits do not change the residue, in PTK:} for $q\ge1$ and
    $W\le W'$, the law $(X_i\Rightarrow)\ (W\le i<W')\vdash([X]^{W'}_q=r)\Leftrightarrow
    ([X]^W_q=r)$ ($r<q$) is derivable with depth $e+10$ and size
    $c\,((W'+q+1)(M+1))^c$. -/)]
theorem resHighLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (X : BitSeq V) (W W' M e : ℕ),
    1 ≤ q → W ≤ W' → BitSeq.Bounded X W' M e →
      (resHighLaw q X W W').Derivable (e + 10) (c * ((W' + q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cS, hS⟩ := resStep_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q X W W' M e hq hWW' hX => ?main⟩
  case main =>
    /-- $W'=W+n$; the horizon is $m=W'+q$. -/
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hWW'
    obtain ⟨m, hm⟩ : ∃ m, m = W + n + q := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hqm : q ≤ m := by omega
    let H : Set (Sequent V) := {H | H ∈ (resHighLaw q X W (W + n)).hyps}
    let Inv : ℕ → List (Sequent V) := fun i =>
      BitSeq.eqSeqs (resIs q X (W + i)) (resIs q X W) q
    have bR : ∀ k, k ≤ W + n → BitSeq.Bounded (resIs q X k) q (indResIsSize m M) (e + 4) :=
      fun k hk r _ => size_depth_resIs_le hq (hX.mono hk le_rfl le_rfl) (by omega) hqm r
    /-- The hypotheses of the law: the bits $W\le k<W+n$ are false. -/
    have hz : ∀ k : ℕ, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 10) _
        (BitSeq.zeroSeqs X W (W + n)) := fun k =>
      (DerivesEach.zeroSeqs_of_hyps (fun P hP => Or.inl hP)
        (fun k _ hk => hX k hk)).mono_depth
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 10) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.eqSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
        (bR (W + i) (by omega)) (bR W (by omega))).mono_depth
    /-- Base: the two families are the same. -/
    have h0 : DerivesEach H (e + 10) _ (Inv 0) :=
      (DerivesEach.eqSeqs_refl (bR W (by omega))).mono_depth
    /-- Step ($i<n$, $k=W+i$), for every $r<q$: the step law at $x=X_k$,
    $a=([X]^k_q=(r-c_k)\bmod q)$, $b=([X]^k_q=r)$, $u=([X]^{k+1}_q=r)$, $w=([X]^W_q=r)$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 10) _ (Inv (i + 1)) := fun i hi =>
      DerivesEach.eqSeqs fun r hr =>
        Law.step_of_abstract _ resHighStepLaw_valid (k := 5) (by decide) _
          (resHighStepLaw_subst (X (W + i))
            (resIs q X (W + i) ((r + q - 2 ^ (W + i) % q) % q)) (resIs q X (W + i) r)
            (resIs q X (W + i + 1) r) (resIs q X W r))
          (resHighStep_atoms (hX (W + i) (by omega))
            (bR (W + i) (by omega) _ (Nat.mod_lt _ hq)) (bR (W + i) (by omega) r hr)
            (bR (W + i + 1) (by omega) r hr) (bR W (by omega) r hr))
          (by omega)
          (((DerivesEach.single ((hz i).zeroSeqs_bit (i := W + i) (by omega)
              (by omega))).append
            (hS _ q X (W + i) m M e r hq (hX.mono (by omega) le_rfl le_rfl) (by omega)
              hr).mono_depth).append ((hline i i le_rfl hi.le).eqSeqs_bit hr))
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ ($n\le m$ steps) with $2q$
    sequents per invariant. -/
    have fin := (DerivesEach.of_invariant Inv n (ℓ := 2 * m)
      (fun _ _ => by
        rw [BitSeq.length_eqSeqs]
        omega) h0 hstep (hline n n le_rfl le_rfl)).mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show n ≤ m by omega)) _) _)
    exact fin
  case hf => poly_bdd

-- PLAN (carried out): `DerivesEach.resIs_congr` (`LawCalcInd`: `Derives.subst_congr` at the
-- formal bits, with the locality of `resIs`), for every `r < q`. Depth `e + 4`.
@[blueprint "lem:arith-mod-rescongr-derivable"
  (statement := /-- \emph{Congruence of the residue indicators, in PTK:} for $q\ge1$, the law
    $X\equiv_WX'\vdash([X]^W_q=r)\Leftrightarrow([X']^W_q=r)$ ($r<q$) is derivable with depth
    $e+8$ and size $c\,((W+q+1)(M+1))^c$. -/)]
theorem resCongrLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (X X' : BitSeq V)
    (W M e : ℕ), 1 ≤ q → BitSeq.Bounded X W M e → BitSeq.Bounded X' W M e →
      (resCongrLaw q X X' W).Derivable (e + 8) (c * ((W + q + 1) * (M + 1)) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q X X' W M e hq hX hX' => ?main⟩
  case main =>
    /-- The horizon is $m=W+q$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = W + q := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hyp : DerivesEach {H | H ∈ (resCongrLaw q X X' W).hyps} (e + 8) _
        (BitSeq.eqSeqs X X' W) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ h => h) hX hX').mono_depth
    have fin : DerivesEach {H | H ∈ (resCongrLaw q X X' W).hyps} (e + 8) _
        (BitSeq.eqSeqs (resIs q X W) (resIs q X' W) q) :=
      DerivesEach.eqSeqs fun r _ =>
        DerivesEach.resIs_congr (m := m) hq r hyp hX hX' (by omega) (by omega) (by omega)
    exact fin
  case hf => poly_bdd

/-! ### Constants -/

section ResOfNat

variable {V : Type u}

-- HINT: [B] same shape as `ofNatAdd_vars_carry` of `TC0SubExp/ArithImpl/SumLawsCount.lean`:
-- HINT: `theorem ofNatAdd_vars_carry (a c n : ℕ) :
-- HINT:   (carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n).vars = []`, proved from
-- HINT: `ofNatAdd_vars_of_subst (C₀ : Formula PEmpty.{u + 1}) (θ : PEmpty.{u + 1} → Formula V) :
-- HINT:   (C₀.subst θ).vars = []` at the same construction over the empty type and
-- HINT: `θ := PEmpty.elim`, by rewriting the substitution into the construction
-- HINT: (`rwa [subst_carry, BitSeq.subst_ofNat, BitSeq.subst_ofNat] at h`). Here the construction
-- HINT: is `resIs q (BitSeq.ofNat k) W r` and the rewriting uses
-- HINT: `resIs_subst (θ : V → Formula W) (q : ℕ) (X : BitSeq V) (n r : ℕ) :
-- HINT:   (resIs q X n r).subst θ = resIs q (BitSeq.subst θ X) n r` (`ModSem.lean`) and
-- HINT: `BitSeq.subst_ofNat (θ : V → Formula W) (c : ℕ) :
-- HINT:   BitSeq.subst θ (BitSeq.ofNat c) = BitSeq.ofNat c`, once each.
@[blueprint "aux:arithimpl-modl-resofnat-vars"
  (statement := /-- The residue indicators of a constant are closed formulas. -/)]
theorem resOfNat_vars (q k W r : ℕ) :
    (resIs q (BitSeq.ofNat k : BitSeq V) W r).vars = [] := by
  have h := ofNatAdd_vars_of_subst (V := V) (resIs q (BitSeq.ofNat k : BitSeq PEmpty.{u+1}) W r)
    PEmpty.elim
  rwa [resIs_subst, BitSeq.subst_ofNat] at h

end ResOfNat

-- PLAN (carried out). A closed formula (`resOfNat_vars`: an instance of the same construction
-- over the empty type), true by `eval_resIs` and `BitSeq.val_ofNat`:
-- `Derives.count_of_closed`. Size of the formula: `size_depth_resIs_le` with `M = 1`
-- (`bounded_ofNat`); depth `5`.
@[blueprint "lem:arith-mod-resofnat-derivable"
  (statement := /-- \emph{The residue of a constant, in PTK:} for $q\ge1$, the sequent
    $\Rightarrow[\underline k]^W_q=(k\bmod2^W)\bmod q$ is derivable with depth $8$ and size
    $c\,(W+q+1)^c$ (evaluation of a closed formula). -/)]
theorem resOfNatLaw_derivable : ∃ c : ℕ, ∀ (V : Type u) (q k W : ℕ), 1 ≤ q →
    (resOfNatLaw V q k W).Derivable 8 (c * (W + q + 1) ^ c) := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun V q k W hq => ?main⟩
  case main =>
    /-- The horizon is $m=W+q$; the size is a function of $m$ alone (the second argument of
    the size function is a dummy variable $M=0$). -/
    obtain ⟨m, hm⟩ : ∃ m, m = W + q := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 0 := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl
      ((hc m M).trans (le_of_eq (by rw [hM, Nat.zero_add, Nat.mul_one])))
    let H : Set (Sequent V) := {H | H ∈ (resOfNatLaw V q k W).hyps}
    have bR := size_depth_resIs_le (X := (BitSeq.ofNat k : BitSeq V)) hq (bounded_ofNat k W)
      (show W ≤ m by omega) (show q ≤ m by omega) (k % 2 ^ W % q)
    /-- The formula is closed and true: evaluation. -/
    have key : Derives H 8 _
        (decSeq True (resIs q (BitSeq.ofNat k : BitSeq V) W (k % 2 ^ W % q))) :=
      Derives.count_of_closed (resOfNat_vars q k W _) (fun _ => false)
        (by
          rw [eval_resIs, BitSeq.val_ofNat]
          simp)
        bR.1 (bR.2.trans (by omega)) (by omega)
    have fin := DerivesEach.single (key.of_decSeq_pos trivial)
    exact fin
  case hf => poly_bdd

/-! ### The residue of the empty prefix -/

@[blueprint "aux:arithimpl-modl-resis-zero"
  (statement := /-- \emph{The residue of the empty prefix.} There is a constant $c$ such that
    for every modulus $q$, every $r$, every bit sequence $X$ and every set $\mathcal H$:
    $\mathrm{dec}_{r=0}([X]^0_q=r)$ is derivable from $\mathcal H$ with depth $8$ and size $c$
    (the weighted list is empty, its count is $0$). -/)]
theorem resIsZero_decSeq : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q r : ℕ)
    (X : BitSeq V), Derives hyps 8 c (decSeq (r = 0) (resIs q X 0 r)) := by
  obtain ⟨c, hc⟩ := modIsVal_decSeq.{u}
  refine ⟨2 * (2 + 2) + c * ((0 + 1) * (0 + 1)) ^ c, fun {V} hyps q r X => ?_⟩
  have h := hc (hyps := hyps) q r ([] : List (Formula V)) (v := 0) (n := 0) (M := 0) (e := 0)
    (D := 8) (t := 2) (by simp) (by simp) (by omega)
    ((Derives.thr_zero []).mono_bounds (by simp) (by simp))
    ((Derives.thr_succ_nil 0).mono_bounds (by omega) le_rfl)
  exact h.decSeq_congr (by
    rw [Nat.zero_mod]
    exact eq_comm)

/-! ### Additivity -/

section ResAdd

variable {V : Type u}

/-! #### The two steps of additivity -/

/-- The step of `resAddLaw` without a carry out of the position: from the carry recurrence,
the sum bit and the four lines of the invariant with majority `0`, the sequent between the
selections. -/
@[blueprint "aux:arithimpl-modl-resaddsteplaw-zero"
  (statement := /-- The law over eleven formulas ($x,y$: the bits at position $i$; $c,c'$: the
    carries into $i$ and $i+1$; $s$: the sum bit; $a_0,a_1,b_0,b_1,s_0,s_1$: residue indicators
    at $i$) with the hypotheses $c'\Leftrightarrow\mathrm{maj}(x,y,c)$,
    $s\Leftrightarrow x\oplus y\oplus c$, $(a_0,b_0\Rightarrow c,s_0)$,
    $(a_0,b_0,c\Rightarrow s_1)$, $(a_0,b_1\Rightarrow c,s_1)$, $(a_1,b_0\Rightarrow c,s_1)$
    and the conclusion
    $\mathrm{mux}(x;a_1,a_0),\mathrm{mux}(y;b_1,b_0)\Rightarrow c',\mathrm{mux}(s;s_1,s_0)$. -/)]
def resAddStepLaw₀ (x y c c' s a₀ a₁ b₀ b₁ s₀ s₁ : Formula V) : Law V where
  hyps := Formula.iffSeqs c' (maj3 x y c) ++ Formula.iffSeqs s (xor3 x y c) ++
    [[a₀, b₀] ⟹ [c, s₀], [a₀, b₀, c] ⟹ [s₁], [a₀, b₁] ⟹ [c, s₁], [a₁, b₀] ⟹ [c, s₁]]
  concl := [[mux x a₁ a₀, mux y b₁ b₀] ⟹ [c', mux s s₁ s₀]]

/-- The step of `resAddLaw` with a carry out of the position: the four lines of the invariant
with majority `1`. -/
@[blueprint "aux:arithimpl-modl-resaddsteplaw-one"
  (statement := /-- The law over the same eleven formulas with the hypotheses
    $c'\Leftrightarrow\mathrm{maj}(x,y,c)$, $s\Leftrightarrow x\oplus y\oplus c$,
    $(a_1,b_1\Rightarrow c,s_0)$, $(a_1,b_1,c\Rightarrow s_1)$, $(a_1,b_0,c\Rightarrow s_0)$,
    $(a_0,b_1,c\Rightarrow s_0)$ and the conclusion
    $\mathrm{mux}(x;a_1,a_0),\mathrm{mux}(y;b_1,b_0),c'\Rightarrow\mathrm{mux}(s;s_1,s_0)$. -/)]
def resAddStepLaw₁ (x y c c' s a₀ a₁ b₀ b₁ s₀ s₁ : Formula V) : Law V where
  hyps := Formula.iffSeqs c' (maj3 x y c) ++ Formula.iffSeqs s (xor3 x y c) ++
    [[a₁, b₁] ⟹ [c, s₀], [a₁, b₁, c] ⟹ [s₁], [a₁, b₀, c] ⟹ [s₀], [a₀, b₁, c] ⟹ [s₀]]
  concl := [[mux x a₁ a₀, mux y b₁ b₀, c'] ⟹ [mux s s₁ s₀]]

/-- The three cuts with the prefix recurrences, without a carry out. -/
@[blueprint "aux:arithimpl-modl-resaddcutlaw-zero"
  (statement := /-- The law $(a'\Rightarrow m_a),\ (b'\Rightarrow m_b),\ (m_s\Rightarrow s'),\
    (m_a,m_b\Rightarrow c',m_s)\vdash(a',b'\Rightarrow c',s')$ over seven formulas. -/)]
def resAddCutLaw₀ (a' ma b' mb s' ms c' : Formula V) : Law V where
  hyps := [[a'] ⟹ [ma], [b'] ⟹ [mb], [ms] ⟹ [s'], [ma, mb] ⟹ [c', ms]]
  concl := [[a', b'] ⟹ [c', s']]

/-- The three cuts with the prefix recurrences, with a carry out. -/
@[blueprint "aux:arithimpl-modl-resaddcutlaw-one"
  (statement := /-- The law $(a'\Rightarrow m_a),\ (b'\Rightarrow m_b),\ (m_s\Rightarrow s'),\
    (m_a,m_b,c'\Rightarrow m_s)\vdash(a',b',c'\Rightarrow s')$ over seven formulas. -/)]
def resAddCutLaw₁ (a' ma b' mb s' ms c' : Formula V) : Law V where
  hyps := [[a'] ⟹ [ma], [b'] ⟹ [mb], [ms] ⟹ [s'], [ma, mb, c'] ⟹ [ms]]
  concl := [[a', b', c'] ⟹ [s']]

/-! #### (i) Validity of the abstract laws -/

@[blueprint "aux:arithimpl-modl-resaddsteplaw-zero-valid"
  (statement := /-- The step law of additivity without a carry out is valid over eleven
    atoms. -/)]
theorem resAddStepLaw₀_valid :
    (resAddStepLaw₀ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : Law (Fin 11)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-modl-resaddsteplaw-one-valid"
  (statement := /-- The step law of additivity with a carry out is valid over eleven
    atoms. -/)]
theorem resAddStepLaw₁_valid :
    (resAddStepLaw₁ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : Law (Fin 11)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-modl-resaddcutlaw-zero-valid"
  (statement := /-- The cut law of additivity without a carry out is valid over seven
    atoms. -/)]
theorem resAddCutLaw₀_valid :
    (resAddCutLaw₀ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : Law (Fin 7)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-modl-resaddcutlaw-one-valid"
  (statement := /-- The cut law of additivity with a carry out is valid over seven atoms. -/)]
theorem resAddCutLaw₁_valid :
    (resAddCutLaw₁ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : Law (Fin 7)).Valid :=
  Law.valid_of_check (by decide +kernel)

/-! #### (iii) The instances are substitution instances -/

@[blueprint "aux:arithimpl-modl-resaddsteplaw-zero-subst"
  (statement := /-- The step law of additivity without a carry out at eleven formulas is the
    instance of the abstract law. -/)]
theorem resAddStepLaw₀_subst (x y c c' s a₀ a₁ b₀ b₁ s₀ s₁ : Formula V) :
    (resAddStepLaw₀ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : Law (Fin 11)).subst ![x, y, c, c', s, a₀, a₁, b₀, b₁, s₀, s₁] =
      resAddStepLaw₀ x y c c' s a₀ a₁ b₀ b₁ s₀ s₁ := rfl

@[blueprint "aux:arithimpl-modl-resaddsteplaw-one-subst"
  (statement := /-- The step law of additivity with a carry out at eleven formulas is the
    instance of the abstract law. -/)]
theorem resAddStepLaw₁_subst (x y c c' s a₀ a₁ b₀ b₁ s₀ s₁ : Formula V) :
    (resAddStepLaw₁ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) (var 10) : Law (Fin 11)).subst ![x, y, c, c', s, a₀, a₁, b₀, b₁, s₀, s₁] =
      resAddStepLaw₁ x y c c' s a₀ a₁ b₀ b₁ s₀ s₁ := rfl

@[blueprint "aux:arithimpl-modl-resaddcutlaw-zero-subst"
  (statement := /-- The cut law of additivity without a carry out at seven formulas is the
    instance of the abstract law. -/)]
theorem resAddCutLaw₀_subst (a' ma b' mb s' ms c' : Formula V) :
    (resAddCutLaw₀ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : Law (Fin 7)).subst
      ![a', ma, b', mb, s', ms, c'] = resAddCutLaw₀ a' ma b' mb s' ms c' := rfl

@[blueprint "aux:arithimpl-modl-resaddcutlaw-one-subst"
  (statement := /-- The cut law of additivity with a carry out at seven formulas is the
    instance of the abstract law. -/)]
theorem resAddCutLaw₁_subst (a' ma b' mb s' ms c' : Formula V) :
    (resAddCutLaw₁ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : Law (Fin 7)).subst
      ![a', ma, b', mb, s', ms, c'] = resAddCutLaw₁ a' ma b' mb s' ms c' := rfl

/-! #### The arithmetic of the residues -/

-- HINT: [C] a fact about residues modulo `q`, with a truncated subtraction that is exact
-- HINT: (`c ≤ q`). Rewrite both sides with
-- HINT: `Nat.add_sub_assoc {m k : ℕ} (h : k ≤ m) (n : ℕ) : n + m - k = n + (m - k)` (at
-- HINT: `h := hc.le`), then use `Nat.mod_add_mod (m n k : ℕ) : (m % n + k) % n = (m + k) % n`.
@[blueprint "aux:arithimpl-modl-resadd-index-sub"
  (statement := /-- For $c<q$: $(x+q-c)\bmod q=(x\bmod q+q-c)\bmod q$. -/)]
theorem resAdd_index_sub (x : ℕ) {q c : ℕ} (hc : c < q) :
    (x + q - c) % q = (x % q + q - c) % q := by
  rw [Nat.add_sub_assoc hc.le]
  rw [Nat.add_sub_assoc hc.le]
  rw [Nat.mod_add_mod]

-- HINT: [C] a fact about residues modulo `q`. Rewrite the truncated subtractions with
-- HINT: `Nat.add_sub_assoc {m k : ℕ} (h : k ≤ m) (n : ℕ) : n + m - k = n + (m - k)` (at
-- HINT: `h := hc.le`); then the left-hand side is `(a + (b + (q - c)) % q) % q`, which is
-- HINT: `(a + (b + (q - c))) % q` by `Nat.add_mod_mod (m n k : ℕ) : (m + n % k) % k = (m + n) % k`,
-- HINT: and the right-hand side is `((a + b) % q + (q - c)) % q`, which is `(a + b + (q - c)) % q`
-- HINT: by `Nat.mod_add_mod (m n k : ℕ) : (m % n + k) % n = (m + k) % n`; finish with
-- HINT: `Nat.add_assoc`.
@[blueprint "aux:arithimpl-modl-resadd-index-right"
  (statement := /-- For $c<q$: $(a+(b+q-c)\bmod q)\bmod q=((a+b)\bmod q+q-c)\bmod q$. -/)]
theorem resAdd_index_right (a b : ℕ) {q c : ℕ} (hc : c < q) :
    (a + (b + q - c) % q) % q = ((a + b) % q + q - c) % q := by
  have h1 : b + q - c = b + (q - c) := Nat.add_sub_assoc hc.le b
  have h2 : (a + b) % q + q - c = (a + b) % q + (q - c) := Nat.add_sub_assoc hc.le _
  rw [h1, h2]
  rw [Nat.add_mod_mod]
  rw [Nat.mod_add_mod]
  ring_nf

-- HINT: [C] a fact about residues modulo `q`: subtracting `c = 2 ^ i % q` twice is subtracting
-- HINT: `2 ^ (i + 1) % q`. Name `c` (`obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ i % q := ⟨_, rfl⟩`), note
-- HINT: `c < q` (`Nat.mod_lt _ hq`) and `2 ^ (i + 1) % q = (2 * c) % q` (from `Nat.pow_succ`,
-- HINT: `Nat.mul_comm` and `Nat.mul_mod_mod (m n l : ℕ) : m * (n % l) % l = m * n % l`), and
-- HINT: `(2 * c) % q = if 2 * c < q then 2 * c else 2 * c - q` (`Nat.mod_eq_of_lt`, resp.
-- HINT: `Nat.mod_eq_sub_mod` and `Nat.mod_eq_of_lt`). Name `y = x % q` as well (`y < q`, and
-- HINT: `x = q * (x / q) + y` by `Nat.div_add_mod`); every `%` that is left has the form
-- HINT: `(y + k) % q` or `(x + k) % q` with `k` linear: reduce both sides to `(y + k') % q` with
-- HINT: `Nat.add_mul_mod_self_left (x y z : ℕ) : (x + y * z) % y = x % y` and
-- HINT: `Nat.add_mod_right (x z : ℕ) : (x + z) % z = x % z`, or split into the cases
-- HINT: `2 * c < q` / `q ≤ 2 * c` and `y + q - c < q` / `q ≤ y + q - c` and use `omega` on the
-- HINT: resulting linear facts (`Nat.mod_eq_of_lt`, `Nat.mod_eq_sub_mod`).
@[blueprint "aux:arithimpl-modl-resadd-index-twice"
  (statement := /-- For $q\ge1$ and $c=2^i\bmod q$:
    $((x\bmod q+q-c)\bmod q+q-c)\bmod q=(x+q-2^{i+1}\bmod q)\bmod q$. -/)]
theorem resAdd_index_twice {q : ℕ} (hq : 0 < q) (x i : ℕ) :
    ((x % q + q - 2 ^ i % q) % q + q - 2 ^ i % q) % q = (x + q - 2 ^ (i + 1) % q) % q := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ i % q := ⟨_, rfl⟩
  have hcq : c < q := by
    rw [hc]
    exact Nat.mod_lt _ hq
  have hpow : 2 ^ (i + 1) % q = (2 * c) % q := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, hc, Nat.mul_mod_mod]
  simp only [← hc]
  rw [hpow]
  have hdq : (2 * c) % q < q := Nat.mod_lt _ hq
  simp only [Nat.add_sub_assoc hcq.le, Nat.add_sub_assoc hdq.le]
  simp only [Nat.mod_add_mod, Nat.add_assoc]
  by_cases h2c : 2 * c < q
  · rw [Nat.mod_eq_of_lt h2c]
    have h : x + ((q - c) + (q - c)) = x + (q - 2 * c) + q := by
      omega
    rw [h, Nat.add_mod_right]
  · have h2c' : q ≤ 2 * c := by omega
    have hlt : 2 * c - q < q := by omega
    have hd : (2 * c) % q = 2 * c - q := by
      rw [Nat.mod_eq_sub_mod h2c', Nat.mod_eq_of_lt hlt]
    rw [hd]
    have h : x + ((q - c) + (q - c)) = x + (q - (2 * c - q)) := by
      omega
    rw [h]

@[blueprint "aux:arithimpl-modl-resadd-index-left"
  (statement := /-- For $c<q$: $((a+q-c)\bmod q+b)\bmod q=((a+b)\bmod q+q-c)\bmod q$. -/)]
theorem resAdd_index_left (a b : ℕ) {q c : ℕ} (hc : c < q) :
    ((a + q - c) % q + b) % q = ((a + b) % q + q - c) % q := by
  rw [Nat.add_comm, resAdd_index_right b a hc, Nat.add_comm b a]

@[blueprint "aux:arithimpl-modl-resadd-index-both"
  (statement := /-- For $q\ge1$ and $c=2^i\bmod q$:
    $((a+q-c)\bmod q+(b+q-c)\bmod q)\bmod q=(a+b+q-2^{i+1}\bmod q)\bmod q$. -/)]
theorem resAdd_index_both {q : ℕ} (hq : 0 < q) (a b i : ℕ) :
    ((a + q - 2 ^ i % q) % q + (b + q - 2 ^ i % q) % q) % q =
      (a + b + q - 2 ^ (i + 1) % q) % q := by
  have hc := Nat.mod_lt (2 ^ i) hq
  rw [resAdd_index_left a _ hc, resAdd_index_right a b hc, resAdd_index_twice hq]

@[blueprint "aux:arithimpl-modl-resadd-index-both-sub"
  (statement := /-- For $q\ge1$ and $c=2^i\bmod q$:
    $((a+q-c)\bmod q+(b+q-c)\bmod q+q-c)\bmod q=((a+b+q-2^{i+1}\bmod q)\bmod q+q-c)\bmod q$. -/)]
theorem resAdd_index_both_sub {q : ℕ} (hq : 0 < q) (a b i : ℕ) :
    ((a + q - 2 ^ i % q) % q + (b + q - 2 ^ i % q) % q + q - 2 ^ i % q) % q =
      ((a + b + q - 2 ^ (i + 1) % q) % q + q - 2 ^ i % q) % q := by
  rw [resAdd_index_sub _ (Nat.mod_lt (2 ^ i) hq), resAdd_index_both hq]

@[blueprint "aux:arithimpl-modl-resadd-index-left-sub"
  (statement := /-- For $q\ge1$ and $c=2^i\bmod q$:
    $((a+q-c)\bmod q+b+q-c)\bmod q=(a+b+q-2^{i+1}\bmod q)\bmod q$. -/)]
theorem resAdd_index_left_sub {q : ℕ} (hq : 0 < q) (a b i : ℕ) :
    ((a + q - 2 ^ i % q) % q + b + q - 2 ^ i % q) % q = (a + b + q - 2 ^ (i + 1) % q) % q := by
  have hc := Nat.mod_lt (2 ^ i) hq
  rw [resAdd_index_sub _ hc, resAdd_index_left a b hc, resAdd_index_twice hq]

@[blueprint "aux:arithimpl-modl-resadd-index-right-sub"
  (statement := /-- For $q\ge1$ and $c=2^i\bmod q$:
    $(a+(b+q-c)\bmod q+q-c)\bmod q=(a+b+q-2^{i+1}\bmod q)\bmod q$. -/)]
theorem resAdd_index_right_sub {q : ℕ} (hq : 0 < q) (a b i : ℕ) :
    (a + (b + q - 2 ^ i % q) % q + q - 2 ^ i % q) % q = (a + b + q - 2 ^ (i + 1) % q) % q := by
  have hc := Nat.mod_lt (2 ^ i) hq
  rw [resAdd_index_sub _ hc, resAdd_index_right a b hc, resAdd_index_twice hq]

/-! #### The list of the conclusions -/

@[blueprint "aux:arithimpl-modl-resadd-mem-zero"
  (statement := /-- For $a,b<q$ the sequent
    $([X]^i_q=a),([Y]^i_q=b)\Rightarrow C_i,([X+Y]^i_q=(a+b)\bmod q)$ is a conclusion of
    the law of additivity at $i$. -/)]
theorem mem_resAdd_concl₀ {q : ℕ} (X Y : BitSeq V) (i : ℕ) {a b : ℕ} (ha : a < q)
    (hb : b < q) :
    ([resIs q X i a, resIs q Y i b] ⟹
      [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)]) ∈ (resAddLaw q X Y i).concl :=
  List.mem_flatMap.2 ⟨a, List.mem_range.2 ha,
    List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, List.mem_cons_self⟩⟩

@[blueprint "aux:arithimpl-modl-resadd-mem-one"
  (statement := /-- For $a,b<q$ the sequent
    $([X]^i_q=a),([Y]^i_q=b),C_i\Rightarrow([X+Y]^i_q=(a+b-2^i)\bmod q)$ is a conclusion of
    the law of additivity at $i$. -/)]
theorem mem_resAdd_concl₁ {q : ℕ} (X Y : BitSeq V) (i : ℕ) {a b : ℕ} (ha : a < q)
    (hb : b < q) :
    ([resIs q X i a, resIs q Y i b, carry X Y i] ⟹
      [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)]) ∈ (resAddLaw q X Y i).concl :=
  List.mem_flatMap.2 ⟨a, List.mem_range.2 ha,
    List.mem_flatMap.2 ⟨b, List.mem_range.2 hb,
      List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

@[blueprint "aux:arithimpl-modl-resadd-concl-intro"
  (statement := /-- If for all $a,b<q$ the first sequent of the law of additivity at $i$ is
    derivable with size $t_0$ and the second one with size $t_1$, each conclusion of the law
    is derivable with size $t_0+t_1$. -/)]
theorem resAdd_concl_intro {hyps : Set (Sequent V)} {q : ℕ} {X Y : BitSeq V} {i d t₀ t₁ : ℕ}
    (h₀ : ∀ a < q, ∀ b < q, Derives hyps d t₀
      ([resIs q X i a, resIs q Y i b] ⟹ [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)]))
    (h₁ : ∀ a < q, ∀ b < q, Derives hyps d t₁
      ([resIs q X i a, resIs q Y i b, carry X Y i] ⟹
        [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)])) :
    DerivesEach hyps d (t₀ + t₁) (resAddLaw q X Y i).concl := by
  intro S hS
  obtain ⟨a, ha, hS⟩ := List.mem_flatMap.1 hS
  obtain ⟨b, hb, hS⟩ := List.mem_flatMap.1 hS
  rcases List.mem_cons.1 hS with rfl | hS
  · exact (h₀ a (List.mem_range.1 ha) b (List.mem_range.1 hb)).mono_bounds le_rfl
      (Nat.le_add_right _ _)
  · rw [List.mem_singleton.1 hS]
    exact (h₁ a (List.mem_range.1 ha) b (List.mem_range.1 hb)).mono_bounds le_rfl
      (Nat.le_add_left _ _)

-- HINT: [B] same shape as `length_flatMap_oneHotSeqs_le` of
-- HINT: `TC0SubExp/ArithImpl/LawCalcInd.lean`:
-- HINT: `theorem length_flatMap_oneHotSeqs_le (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) {m : ℕ}
-- HINT:   (h : ∀ q ∈ qs, q ≤ m) :
-- HINT:   (qs.flatMap fun q => oneHotSeqs (ρ q) q).length ≤ qs.length * (m * m + 1)`, proved with
-- HINT: `length_flatMap_le (l : List ι) (f : ι → List α) {B : ℕ} (h : ∀ x ∈ l, (f x).length ≤ B) :
-- HINT:   (l.flatMap f).length ≤ l.length * B`. Here `(resAddLaw q X Y i).concl` is by definition
-- HINT: `(List.range q).flatMap fun a => (List.range q).flatMap fun b => [_, _]` (unfold
-- HINT: `resAddLaw` or use `show`): apply `length_flatMap_le` twice (the inner lists have length
-- HINT: `2`, so the middle lists have length `≤ (List.range q).length * 2`), rewrite
-- HINT: `List.length_range`, and conclude `q * (q * 2) ≤ 2 * (m * m)` from `q ≤ m`
-- HINT: (`Nat.mul_le_mul`, then `omega` or `Nat.mul_comm`).
@[blueprint "aux:arithimpl-modl-resadd-length"
  (statement := /-- For $q\le m$ the law of additivity at $i$ has at most $2m^2$
    conclusions. -/)]
theorem length_resAdd_concl_le (q : ℕ) (X Y : BitSeq V) (i : ℕ) {m : ℕ} (hqm : q ≤ m) :
    (resAddLaw q X Y i).concl.length ≤ 2 * (m * m) := by
  unfold resAddLaw
  have hinner : ∀ a ∈ List.range q,
      ((List.range q).flatMap fun b =>
        [[resIs q X i a, resIs q Y i b] ⟹
          [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)],
         [resIs q X i a, resIs q Y i b, carry X Y i] ⟹
          [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)]]).length ≤ q * 2 := by
    intro a _
    have h2 : ∀ b ∈ List.range q,
        ([[resIs q X i a, resIs q Y i b] ⟹
          [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)],
         [resIs q X i a, resIs q Y i b, carry X Y i] ⟹
          [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)]] : List (Sequent V)).length ≤ 2 := by
      intro b _
      simp
    have := length_flatMap_le (List.range q)
      (fun b => [[resIs q X i a, resIs q Y i b] ⟹
          [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)],
         [resIs q X i a, resIs q Y i b, carry X Y i] ⟹
          [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)]]) h2
    rw [List.length_range] at this
    exact this
  have hmain := length_flatMap_le (List.range q)
    (fun a => (List.range q).flatMap fun b =>
        [[resIs q X i a, resIs q Y i b] ⟹
          [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)],
         [resIs q X i a, resIs q Y i b, carry X Y i] ⟹
          [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)]]) hinner
  rw [List.length_range] at hmain
  have h1 : q * (q * 2) ≤ 2 * (m * m) := by
    have := Nat.mul_le_mul hqm hqm
    nlinarith
  exact hmain.trans h1

end ResAdd

/-! ### The residue of a shifted number: schema and bounds -/

section ResShift

variable {V : Type u}

/-- The step of `resShiftLaw`: the two prefix recurrences, the equivalence of the two new bits
and the two lines of the invariant give the line at the next position. -/
@[blueprint "aux:arithimpl-modl-resshiftsteplaw"
  (statement := /-- The law $a'\Leftrightarrow\mathrm{mux}(y;a_1,a_0),\
    b'\Leftrightarrow\mathrm{mux}(p;b_1,b_0),\ p\Leftrightarrow y,\ (a_1\Rightarrow b_1),\
    (a_0\Rightarrow b_0)\vdash(a'\Rightarrow b')$ over eight formulas ($y,p$: the bits $Y_i$,
    $P_{j+i}$; $a_1,a_0,a'$: residue indicators of $Y$; $b_1,b_0,b'$: of $P$). -/)]
def resShiftStepLaw (y p a₁ a₀ b₁ b₀ a' b' : Formula V) : Law V where
  hyps := Formula.iffSeqs a' (mux y a₁ a₀) ++ Formula.iffSeqs b' (mux p b₁ b₀) ++
    Formula.iffSeqs p y ++ [[a₁] ⟹ [b₁], [a₀] ⟹ [b₀]]
  concl := [[a'] ⟹ [b']]

/-! #### (i) Validity, (iii) instances -/

@[blueprint "aux:arithimpl-modl-resshiftsteplaw-valid"
  (statement := /-- The step law of the shifted residue is valid over eight atoms. -/)]
theorem resShiftStepLaw_valid :
    (resShiftStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      Law (Fin 8)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-modl-resshiftsteplaw-subst"
  (statement := /-- The step law of the shifted residue at eight formulas is the instance of
    the abstract law. -/)]
theorem resShiftStepLaw_subst (y p a₁ a₀ b₁ b₀ a' b' : Formula V) :
    (resShiftStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      Law (Fin 8)).subst ![y, p, a₁, a₀, b₁, b₀, a', b'] =
      resShiftStepLaw y p a₁ a₀ b₁ b₀ a' b' := rfl

/-! #### The arithmetic of the residues -/

-- HINT: [C] a fact about residues modulo `q`: multiplication by `2 ^ j` commutes with the
-- HINT: subtraction of a weight. Name `c = 2 ^ i % q` (`c < q` by `Nat.mod_lt _ hq`); the weight
-- HINT: on the right is `2 ^ (j + i) % q = 2 ^ j * c % q` (`Nat.pow_add (a m n : ℕ) :
-- HINT:   a ^ (m + n) = a ^ m * a ^ n` and `Nat.mul_mod_mod (m n l : ℕ) :
-- HINT:   m * (n % l) % l = m * n % l`). Left-hand side: `Nat.mul_mod_mod` removes the inner
-- HINT: `% q`, and `2 ^ j * (s + q - c) = 2 ^ j * s + 2 ^ j * (q - c)` (`Nat.add_sub_assoc`,
-- HINT: `Nat.mul_add`). A proof with congruences: both sides are `≡ 2 ^ j * s + 2 ^ j * (q - c)`
-- HINT: modulo `q`, because `2 ^ j * c % q + 2 ^ j * (q - c) ≡ 2 ^ j * q ≡ 0` (`Nat.ModEq`,
-- HINT: `Nat.ModEq.add`, `Nat.mod_modEq (a n : ℕ) : a % n ≡ a [MOD n]`,
-- HINT: `Nat.ModEq.add_right_cancel'`); an equality `x % q = y % q` is `Nat.ModEq q x y` by
-- HINT: definition.
@[blueprint "aux:arithimpl-modl-resshift-index"
  (statement := /-- For $q\ge1$:
    $2^j\,((s+q-2^i\bmod q)\bmod q)\bmod q=(2^js\bmod q+q-2^{j+i}\bmod q)\bmod q$. -/)]
theorem resShift_index_eq {q : ℕ} (hq : 0 < q) (j i s : ℕ) :
    2 ^ j * ((s + q - 2 ^ i % q) % q) % q = (2 ^ j * s % q + q - 2 ^ (j + i) % q) % q := by
  have hc : 2 ^ i % q ≤ s + q := le_trans (Nat.mod_lt _ hq).le (Nat.le_add_left _ _)
  have hd : 2 ^ (j + i) % q ≤ 2 ^ j * s % q + q :=
    le_trans (Nat.mod_lt _ hq).le (Nat.le_add_left _ _)
  have h1 : 2 ^ j * ((s + q - 2 ^ i % q) % q) + 2 ^ j * (2 ^ i % q) ≡ 2 ^ j * s [MOD q] := by
    have e1 := (Nat.ModEq.mul_left (2 ^ j) (Nat.mod_modEq (s + q - 2 ^ i % q) q)).add_right
      (2 ^ j * (2 ^ i % q))
    have e2 : 2 ^ j * (s + q - 2 ^ i % q) + 2 ^ j * (2 ^ i % q) = 2 ^ j * s + 2 ^ j * q := by
      rw [← Nat.mul_add, ← Nat.mul_add, Nat.sub_add_cancel hc]
    rw [e2] at e1
    have e3 : 2 ^ j * s + 2 ^ j * q ≡ 2 ^ j * s [MOD q] := by
      simp [Nat.ModEq]
    exact e1.trans e3
  have h2 : 2 ^ j * s % q + q - 2 ^ (j + i) % q + 2 ^ j * (2 ^ i % q) ≡ 2 ^ j * s [MOD q] := by
    have e4 : 2 ^ (j + i) % q = 2 ^ j * (2 ^ i % q) % q := by
      rw [Nat.pow_add, Nat.mul_mod_mod]
    have e5 : 2 ^ j * (2 ^ i % q) ≡ 2 ^ (j + i) % q [MOD q] := by
      rw [e4]; exact (Nat.mod_modEq _ _).symm
    have e6 := e5.add_left (2 ^ j * s % q + q - 2 ^ (j + i) % q)
    rw [Nat.sub_add_cancel hd] at e6
    have e7 : 2 ^ j * s % q + q ≡ 2 ^ j * s [MOD q] := by
      simp [Nat.ModEq]
    exact e6.trans e7
  exact Nat.ModEq.add_right_cancel' _ (h1.trans h2.symm)

/-! #### (ii) Sizes and depths -/

-- HINT: [A] same shape as `resHighStep_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has eight entries: the
-- HINT: two bits `y`, `p` (bounds `hy`, `hp`) and six residue indicators (bounds `ha₁`, `ha₀`,
-- HINT: `hb₁`, `hb₀`, `ha'`, `hb'`), in the order of the vector. `bdd_mono (h : A.size ≤ M ∧
-- HINT: A.depth ≤ e) : A.size ≤ M' ∧ A.depth ≤ e'` proves its side conditions `M ≤ M'`, `e ≤ e'`
-- HINT: by `omega`.
@[blueprint "aux:arithimpl-modl-resshiftstep-atoms"
  (statement := /-- If $y,p$ have size $\le M$ and depth $\le e$ and
    $a_1,a_0,b_1,b_0,a',b'$ have size $\le R$ and depth $\le e+4$, the eight formulas have
    size $\le M+R$ and depth $\le e+4$. -/)]
theorem resShiftStep_atoms {y p a₁ a₀ b₁ b₀ a' b' : Formula V} {M R e : ℕ}
    (hy : y.size ≤ M ∧ y.depth ≤ e) (hp : p.size ≤ M ∧ p.depth ≤ e)
    (ha₁ : a₁.size ≤ R ∧ a₁.depth ≤ e + 4) (ha₀ : a₀.size ≤ R ∧ a₀.depth ≤ e + 4)
    (hb₁ : b₁.size ≤ R ∧ b₁.depth ≤ e + 4) (hb₀ : b₀.size ≤ R ∧ b₀.depth ≤ e + 4)
    (ha' : a'.size ≤ R ∧ a'.depth ≤ e + 4) (hb' : b'.size ≤ R ∧ b'.depth ≤ e + 4) :
    ∀ v, (![y, p, a₁, a₀, b₁, b₀, a', b'] v).size ≤ M + R ∧
      (![y, p, a₁, a₀, b₁, b₀, a', b'] v).depth ≤ e + 4 := by
  intro v
  fin_cases v <;>
    first
    | exact bdd_mono hy
    | exact bdd_mono hp
    | exact bdd_mono ha₁
    | exact bdd_mono ha₀
    | exact bdd_mono hb₁
    | exact bdd_mono hb₀
    | exact bdd_mono ha'
    | exact bdd_mono hb'

@[blueprint "aux:arithimpl-modl-resshiftinv-bdd"
  (statement := /-- For $1\le q\le m$, an $(i,M,e)$-bounded $Y$ and a $(j+i,M,e)$-bounded $P$
    with $j+i\le m$: every sequent $([Y]^i_q=s)\Rightarrow([P]^{j+i}_q=2^js\bmod q)$, $s<q$,
    has depth $\le e+4$ and size $\le2\,\mathrm{indResIsSize}(m,M)+1$. -/)]
theorem resShiftInv_bdd {q : ℕ} {Y P : BitSeq V} {j i m M e : ℕ} (hq : 0 < q)
    (hY : BitSeq.Bounded Y i M e) (hP : BitSeq.Bounded P (j + i) M e) (hm : j + i ≤ m)
    (hqm : q ≤ m) :
    ∀ S ∈ (List.range q).map
        (fun s => [resIs q Y i s] ⟹ [resIs q P (j + i) (2 ^ j * s % q)]),
      S.depth ≤ e + 4 ∧ S.size ≤ 2 * indResIsSize m M + 1 := by
  intro S hS
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hS
  have h1 := size_depth_resIs_le hq hY (by omega) hqm s
  have h2 := size_depth_resIs_le hq hP hm hqm (2 ^ j * s % q)
  exact ⟨by seq_arith, by seq_arith⟩

-- GENERAL: (suggested name `DerivesEach.range_map`) a list of sequents indexed by `s < k`.
@[blueprint "aux:arithimpl-modl-each-range-map"
  (statement := /-- If the sequent $f(s)$ is derivable with depth $d$ and size $t$ for every
    $s<k$, each sequent of the list $f(0),\dots,f(k-1)$ is. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.resShift_range_map {hyps : Set (Sequent V)}
    {d t k : ℕ} {f : ℕ → Sequent V} (h : ∀ s < k, Derives hyps d t (f s)) :
    DerivesEach hyps d t ((List.range k).map f) := fun P hP => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hP
  exact h s (List.mem_range.1 hs)

end ResShift

section ResAddBounds

variable {V : Type u}

/-! #### (ii) Sizes and depths of additivity -/

-- HINT: [A] same shape as `resHighStep_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has eleven entries, with
-- HINT: the bounds `hx`, `hy`, `hc`, `hc'`, `hs`, `ha₀`, `ha₁`, `hb₀`, `hb₁`, `hs₀`, `hs₁` in the
-- HINT: order of the vector. `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) :
-- HINT:   A.size ≤ M' ∧ A.depth ≤ e'` proves its side conditions by `omega`; every size bound is
-- HINT: one of the five summands of `M + C + MS + R + RS` and every depth bound is at most
-- HINT: `e + 11`.
@[blueprint "aux:arithimpl-modl-resaddstep-atoms"
  (statement := /-- The eleven formulas of a step of additivity (two bits of size $\le M$ and
    depth $\le e$, two carries of size $\le C$ and depth $\le e+3$, a sum bit of size
    $\le M_S$ and depth $\le e+7$, four residue indicators of size $\le R$ and depth $\le e+4$,
    two of size $\le R_S$ and depth $\le e+11$) have size $\le M+C+M_S+R+R_S$ and depth
    $\le e+11$. -/)]
theorem resAddStep_atoms {x y c c' s a₀ a₁ b₀ b₁ s₀ s₁ : Formula V} {M C MS R RS e : ℕ}
    (hx : x.size ≤ M ∧ x.depth ≤ e) (hy : y.size ≤ M ∧ y.depth ≤ e)
    (hc : c.size ≤ C ∧ c.depth ≤ e + 3) (hc' : c'.size ≤ C ∧ c'.depth ≤ e + 3)
    (hs : s.size ≤ MS ∧ s.depth ≤ e + 7)
    (ha₀ : a₀.size ≤ R ∧ a₀.depth ≤ e + 4) (ha₁ : a₁.size ≤ R ∧ a₁.depth ≤ e + 4)
    (hb₀ : b₀.size ≤ R ∧ b₀.depth ≤ e + 4) (hb₁ : b₁.size ≤ R ∧ b₁.depth ≤ e + 4)
    (hs₀ : s₀.size ≤ RS ∧ s₀.depth ≤ e + 11) (hs₁ : s₁.size ≤ RS ∧ s₁.depth ≤ e + 11) :
    ∀ v, (![x, y, c, c', s, a₀, a₁, b₀, b₁, s₀, s₁] v).size ≤ M + C + MS + R + RS ∧
      (![x, y, c, c', s, a₀, a₁, b₀, b₁, s₀, s₁] v).depth ≤ e + 11 := by
  intro v
  fin_cases v <;> simp <;> omega

-- HINT: [A] same shape as `resHighStep_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has seven entries, with
-- HINT: the bounds `ha'`, `hma`, `hb'`, `hmb`, `hs'`, `hms`, `hc'` in the order of the vector.
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) : A.size ≤ M' ∧ A.depth ≤ e'` proves its side
-- HINT: conditions by `omega`; every size bound is one of the four summands of `R + K + RS + C`
-- HINT: and every depth bound is at most `e + 13`.
@[blueprint "aux:arithimpl-modl-resaddcut-atoms"
  (statement := /-- The seven formulas of the cuts of a step of additivity (two residue
    indicators of size $\le R$ and depth $\le e+4$, two selections of size $\le K$ and depth
    $\le e+6$, an indicator of size $\le R_S$ and depth $\le e+11$, a selection of size $\le K$
    and depth $\le e+13$, a carry of size $\le C$ and depth $\le e+3$) have size
    $\le R+K+R_S+C$ and depth $\le e+13$. -/)]
theorem resAddCut_atoms {a' ma b' mb s' ms c' : Formula V} {R K RS C e : ℕ}
    (ha' : a'.size ≤ R ∧ a'.depth ≤ e + 4) (hma : ma.size ≤ K ∧ ma.depth ≤ e + 6)
    (hb' : b'.size ≤ R ∧ b'.depth ≤ e + 4) (hmb : mb.size ≤ K ∧ mb.depth ≤ e + 6)
    (hs' : s'.size ≤ RS ∧ s'.depth ≤ e + 11) (hms : ms.size ≤ K ∧ ms.depth ≤ e + 13)
    (hc' : c'.size ≤ C ∧ c'.depth ≤ e + 3) :
    ∀ v, (![a', ma, b', mb, s', ms, c'] v).size ≤ R + K + RS + C ∧
      (![a', ma, b', mb, s', ms, c'] v).depth ≤ e + 13 := by
  exact bdd_vecCons (bdd_mono ha') <| bdd_vecCons (bdd_mono hma) <|
    bdd_vecCons (bdd_mono hb') <| bdd_vecCons (bdd_mono hmb) <|
    bdd_vecCons (bdd_mono hs') <| bdd_vecCons (bdd_mono hms) <|
    bdd_vecCons (bdd_mono hc') bdd_vecEmpty

-- HINT: [A] same shape as `resShiftInv_bdd` above (introduce the sequent and its membership,
-- HINT: obtain the indices, take the bounds of the formulas of the sequent, finish with
-- HINT: `exact ⟨by seq_arith, by seq_arith⟩`). What differs: the membership in
-- HINT: `(resAddLaw q X Y i).concl`, which is by definition
-- HINT: `(List.range q).flatMap fun a => (List.range q).flatMap fun b => [S₀, S₁]`, is opened with
-- HINT: `List.mem_flatMap` twice and `List.mem_cons` / `List.mem_singleton` (two cases, as in the
-- HINT: proof of `resAdd_concl_intro` above); the formulas are `resIs q X i a`, `resIs q Y i b`
-- HINT: (`size_depth_resIs_le (hq : 0 < q) (hX : BitSeq.Bounded X W M e) (hW : W ≤ m)
-- HINT:   (hqm : q ≤ m) (r : ℕ) : (resIs q X W r).size ≤ indResIsSize m M ∧
-- HINT:   (resIs q X W r).depth ≤ e + 4`), `resIs q (uadd X Y) i _` (the same lemma with `hS`:
-- HINT: size `≤ indResIsSize m MS`, depth `≤ e + 7 + 4`) and `carry X Y i`
-- HINT: (`size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3` at
-- HINT: `n := i`, then `carrySize_mono_left (h : n ≤ n') (M : ℕ) :
-- HINT:   carrySize n M ≤ carrySize n' M`).
@[blueprint "aux:arithimpl-modl-resaddinv-bdd"
  (statement := /-- For $1\le q\le m$, $i\le m$, $(i,M,e)$-bounded $X,Y$ and $X+Y$
    $(i,M_S,e+7)$-bounded: every conclusion of the law of additivity at $i$ has depth
    $\le e+11$ and size
    $\le2\,\mathrm{indResIsSize}(m,M)+\mathrm{carrySize}(m,M)+\mathrm{indResIsSize}(m,M_S)+1$. -/)]
theorem resAddInv_bdd {q : ℕ} {X Y : BitSeq V} {i m M MS e : ℕ} (hq : 0 < q)
    (hX : BitSeq.Bounded X i M e) (hY : BitSeq.Bounded Y i M e)
    (hS : BitSeq.Bounded (uadd X Y) i MS (e + 7)) (hi : i ≤ m) (hqm : q ≤ m) :
    ∀ S ∈ (resAddLaw q X Y i).concl, S.depth ≤ e + 11 ∧
      S.size ≤ 2 * indResIsSize m M + carrySize m M + indResIsSize m MS + 1 := by
  intro S hmem
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.1 hmem
  obtain ⟨b, hb, hmem⟩ := List.mem_flatMap.1 hmem
  rcases List.mem_cons.1 hmem with rfl | hmem
  · have h1 := size_depth_resIs_le hq hX hi hqm a
    have h2 := size_depth_resIs_le hq hY hi hqm b
    have h3 := size_depth_resIs_le hq hS hi hqm ((a + b) % q)
    have h4 := size_depth_carry_le hX hY (le_refl i)
    have h4s : (carry X Y i).size ≤ carrySize m M := h4.1.trans (carrySize_mono_left hi M)
    exact ⟨by seq_arith, by seq_arith⟩
  · rw [List.mem_singleton.1 hmem]
    have h1 := size_depth_resIs_le hq hX hi hqm a
    have h2 := size_depth_resIs_le hq hY hi hqm b
    have h3 := size_depth_resIs_le hq hS hi hqm ((a + b + q - 2 ^ i % q) % q)
    have h4 := size_depth_carry_le hX hY (le_refl i)
    have h4s : (carry X Y i).size ≤ carrySize m M := h4.1.trans (carrySize_mono_left hi M)
    exact ⟨by seq_arith, by seq_arith⟩

end ResAddBounds

-- PLAN (carried out, with the step in two stages). `S := uadd X Y`, `C i := carry X Y i`,
-- `c i := 2 ^ i % q`. Unrolled induction over the positions `i ≤ n`
-- (`DerivesEach.of_invariant`, `ℓ = 2 q²`) with the invariant
-- `Inv i := (resAddLaw q X Y i).concl`: for all `a, b < q`
--   `resIs X i a, resIs Y i b ⟹ C i, resIs S i ((a + b) % q)`,
--   `resIs X i a, resIs Y i b, C i ⟹ resIs S i ((a + b + q - 2 ^ i % q) % q)`.
-- Base `i = 0`: the residue indicators of the empty prefix are decided (`resIsZero_decSeq`:
-- true for the residue `0` only), `C 0 = ⊥` (`carry_zero_derives`); weakenings.
-- Step `i → i + 1`, target `(a', b', κ')`. Stage 1, the abstract law `resAddStepLaw₀`
-- (`κ' = 0`) or `resAddStepLaw₁` (`κ' = 1`) over the 11 atoms
-- `x, y, cᵢ, cᵢ₊₁, s, A₀, A₁, B₀, B₁, S₀, S₁` (`A₀ = resIs X i a'`,
-- `A₁ = resIs X i ((a' + q - c i) % q)`, likewise `B`, and `S₀ = resIs S i t`,
-- `S₁ = resIs S i ((t + q - c i) % q)` for the target residue `t` of the sum): from
-- `cᵢ₊₁ ⟺ maj3 x y cᵢ` (`carryRec_derivesEach`), `s ⟺ xor3 x y cᵢ` (reflexivity:
-- `S i = xor3 (X i) (Y i) (C i)` by `rfl`) and the four lines of `Inv i` for the `(x, y, κ)`
-- with `maj (x, y, κ) = κ'` it concludes the target sequent between the three selections
-- `mux x A₁ A₀`, `mux y B₁ B₀`, `mux s S₁ S₀`. Why the lines fit: identities of residues modulo
-- `q` (`resAdd_index_…`), proved in Lean before the atoms are chosen, so that the abstract law
-- does not know `q`. Stage 2, the law `resAddCutLaw₀` / `resAddCutLaw₁` over 7 atoms: three
-- cuts with the prefix recurrences `resStep_derivesEach` for `X`, `Y` and `S` at `i`.
-- Validity of the four abstract laws: `decide +kernel` (11 atoms: a few seconds each).
-- Sizes: the atoms are bounded by `size_depth_resIs_le` (at `X`, `Y` and at `uadd X Y`,
-- `bounded_uadd`) and `size_depth_carry_le`; `n` steps of `2 q²` sequents.
-- Depth: `resIs` of `S` has depth `e + 11`, its `mux` `e + 13`; stage 1 `e + 17`, the prefix
-- recurrence of `S` `e + 17`.
@[blueprint "lem:arith-mod-resadd-derivable"
  (statement := /-- \emph{Additivity of the residues, in PTK:} for $q\ge1$ and bit sequences
    $X,Y$ whose first $n$ bits have size $\le M$ and depth $\le e$, the law
    $\vdash([X]^n_q=a),([Y]^n_q=b)\Rightarrow C_n(X,Y),([X+Y]^n_q=(a+b)\bmod q)$ and
    $\vdash([X]^n_q=a),([Y]^n_q=b),C_n(X,Y)\Rightarrow([X+Y]^n_q=(a+b-2^n)\bmod q)$
    ($a,b<q$) is derivable with depth $e+20$ and size $c\,((n+q+1)(M+1))^c$. -/)]
theorem resAddLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (X Y : BitSeq V) (n M e : ℕ),
    1 ≤ q → BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      (resAddLaw q X Y n).Derivable (e + 20) (c * ((n + q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  obtain ⟨cS, hS⟩ := resStep_derivesEach.{u}
  obtain ⟨cZ, hZ⟩ := resIsZero_decSeq.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q X Y n M e hq hX hY => ?main⟩
  case main =>
    /-- The horizon is $m=n+q$; the sum $S=X+Y$ is $(n,M_S,e+7)$-bounded with
    $M_S=12(M+1)m^2$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + q := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hnm : n ≤ m := by omega
    have hqm : q ≤ m := by omega
    have hq0 : 0 < q := hq
    have bS : BitSeq.Bounded (uadd X Y) n (12 * (M + 1) * m ^ 2) (e + 7) :=
      (bounded_uadd hX hY).mono_bdd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm 2)) le_rfl
    obtain ⟨MS, hMS⟩ : ∃ MS, MS = 12 * (M + 1) * m ^ 2 := ⟨_, rfl⟩
    rw [← hMS] at bS
    let H : Set (Sequent V) := {H | H ∈ (resAddLaw q X Y n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i => (resAddLaw q X Y i).concl
    /-- Bounds of the atoms: the residue indicators of $X$, $Y$ and $S$, the carries. -/
    have bRX : ∀ k, k ≤ n → ∀ r, (resIs q X k r).size ≤ indResIsSize m M ∧
        (resIs q X k r).depth ≤ e + 4 := fun k hk r =>
      size_depth_resIs_le hq (hX.mono hk le_rfl le_rfl) (by omega) hqm r
    have bRY : ∀ k, k ≤ n → ∀ r, (resIs q Y k r).size ≤ indResIsSize m M ∧
        (resIs q Y k r).depth ≤ e + 4 := fun k hk r =>
      size_depth_resIs_le hq (hY.mono hk le_rfl le_rfl) (by omega) hqm r
    have bRS : ∀ k, k ≤ n → ∀ r, (resIs q (uadd X Y) k r).size ≤ indResIsSize m MS ∧
        (resIs q (uadd X Y) k r).depth ≤ e + 11 := fun k hk r =>
      bdd_mono (size_depth_resIs_le hq (bS.mono hk le_rfl le_rfl) (by omega) hqm r)
    have bC : ∀ k, k ≤ n → (carry X Y k).size ≤ carrySize m M ∧
        (carry X Y k).depth ≤ e + 3 := fun k hk =>
      bdd_mono (size_depth_carry_le hX hY hk) (carrySize_mono_left hnm M)
    have bInv : ∀ i, i ≤ n → ∀ S ∈ (resAddLaw q X Y i).concl, S.depth ≤ e + 11 ∧
        S.size ≤ 2 * indResIsSize m M + carrySize m M + indResIsSize m MS + 1 := fun i hi =>
      resAddInv_bdd hq0 (hX.mono hi le_rfl le_rfl) (hY.mono hi le_rfl le_rfl)
        (bS.mono hi le_rfl le_rfl) (by omega) hqm
    /-- The lines of the invariants are hypotheses of the later steps. -/
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 11)
        (s := 2 * indResIsSize m M + carrySize m M + indResIsSize m MS + 1) hik
        (fun S hS => (bInv i (hik.trans hk) S hS).1)
        (fun S hS => (bInv i (hik.trans hk) S hS).2)).mono_depth
    have hln₀ : ∀ i k, i ≤ k → k ≤ n → ∀ a < q, ∀ b < q,
        Derives (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
          ([resIs q X i a, resIs q Y i b] ⟹
            [carry X Y i, resIs q (uadd X Y) i ((a + b) % q)]) :=
      fun i k hik hk a ha b hb => hline i k hik hk _ (mem_resAdd_concl₀ X Y i ha hb)
    have hln₁ : ∀ i k, i ≤ k → k ≤ n → ∀ a < q, ∀ b < q,
        Derives (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
          ([resIs q X i a, resIs q Y i b, carry X Y i] ⟹
            [resIs q (uadd X Y) i ((a + b + q - 2 ^ i % q) % q)]) :=
      fun i k hik hk a ha b hb => hline i k hik hk _ (mem_resAdd_concl₁ X Y i ha hb)
    /-- Base: the residue of the empty prefix is $0$, and there is no carry into position
    $0$; every sequent of $\mathrm{Inv}_0$ is a weakening. -/
    have h0 : DerivesEach H (e + 20) _ (Inv 0) :=
      resAdd_concl_intro
        (fun a ha b hb => Derives.count_dichotomy (a = 0)
          (fun ha0 => Derives.count_dichotomy (b = 0)
            (fun hb0 => (((hZ H q ((a + b) % q) (uadd X Y)).mono_bounds (by omega)
                le_rfl).of_decSeq_pos (by
                  rw [ha0, hb0]
                  exact Nat.zero_mod q)).weaken_le
              (Γ' := [resIs q X 0 a, resIs q Y 0 b])
              (Δ' := [carry X Y 0, resIs q (uadd X Y) 0 ((a + b) % q)])
              (List.nil_subset _) (by simp)
              ((bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).1.trans (by omega))
              (bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).2)
            (fun hb0 => (((hZ H q b Y).mono_bounds (by omega) le_rfl).of_decSeq_neg
                hb0).weaken_le
              (Γ' := [resIs q X 0 a, resIs q Y 0 b])
              (Δ' := [carry X Y 0, resIs q (uadd X Y) 0 ((a + b) % q)])
              (by simp) (List.nil_subset _)
              ((bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).1.trans (by omega))
              (bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).2))
          (fun ha0 => (((hZ H q a X).mono_bounds (by omega) le_rfl).of_decSeq_neg
              ha0).weaken_le
            (Γ' := [resIs q X 0 a, resIs q Y 0 b])
            (Δ' := [carry X Y 0, resIs q (uadd X Y) 0 ((a + b) % q)])
            (by simp) (List.nil_subset _)
            ((bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).1.trans (by omega))
            (bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₀ X Y 0 ha hb)).2))
        (fun a ha b hb => ((carry_zero_derives X Y).mono_bounds (by omega) le_rfl).weaken_le
          (Γ' := [resIs q X 0 a, resIs q Y 0 b, carry X Y 0])
          (Δ' := [resIs q (uadd X Y) 0 ((a + b + q - 2 ^ 0 % q) % q)])
          (by simp) (List.nil_subset _)
          ((bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₁ X Y 0 ha hb)).1.trans (by omega))
          (bInv 0 (Nat.zero_le n) _ (mem_resAdd_concl₁ X Y 0 ha hb)).2)
    /-- The ingredients of a step ($i<n$): the three prefix recurrences, the carry
    recurrence, and the sum bit $S_i=X_i\oplus Y_i\oplus C_i$ (the same formula). -/
    have hSX : ∀ i < n, ∀ k : ℕ, ∀ a < q,
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
          (Formula.iffSeqs (resIs q X (i + 1) a)
            (mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a))) :=
      fun i hi k a ha =>
        (hS _ q X i m M e a hq (hX.mono hi le_rfl le_rfl) (by omega) ha).mono_depth
    have hSY : ∀ i < n, ∀ k : ℕ, ∀ b < q,
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
          (Formula.iffSeqs (resIs q Y (i + 1) b)
            (mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b))) :=
      fun i hi k b hb =>
        (hS _ q Y i m M e b hq (hY.mono hi le_rfl le_rfl) (by omega) hb).mono_depth
    have hSS : ∀ i < n, ∀ k : ℕ, ∀ t < q,
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
          (Formula.iffSeqs (resIs q (uadd X Y) (i + 1) t)
            (mux (uadd X Y i) (resIs q (uadd X Y) i ((t + q - 2 ^ i % q) % q))
              (resIs q (uadd X Y) i t))) :=
      fun i hi k t ht =>
        (hS _ q (uadd X Y) i m MS (e + 7) t hq (bS.mono hi le_rfl le_rfl) (by omega)
          ht).mono_depth
    have hC : ∀ i < n, ∀ k : ℕ,
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
          (Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i))) :=
      fun i hi k =>
        (hR _ X Y n M e i hX hY hi).mono_bounds (by omega) (polyBound_mono hnm le_rfl)
    have hxor : ∀ i < n, ∀ k : ℕ,
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 20) _
          (Formula.iffSeqs (uadd X Y i) (xor3 (X i) (Y i) (carry X Y i))) :=
      fun i hi k => (DerivesEach.iffSeqs_refl_le (bS i hi)).mono_depth
    /-- Stage 1 of a step, without a carry out of position $i$: the step law at the target
    residues $a,b$ and $t=(a+b)\bmod q$; its four lines are the lines of $\mathrm{Inv}_i$
    at $(a,b)$ (without and with the carry), $(a,b-c_i)$ and $(a-c_i,b)$. -/
    have st₀ : ∀ i < n, ∀ a < q, ∀ b < q,
        Derives (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 20) _
          ([mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a),
            mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b)] ⟹
            [carry X Y (i + 1),
              mux (uadd X Y i) (resIs q (uadd X Y) i (((a + b) % q + q - 2 ^ i % q) % q))
                (resIs q (uadd X Y) i ((a + b) % q))]) := fun i hi a ha b hb =>
      (Law.step_of_abstract _ resAddStepLaw₀_valid (k := 6) (by decide) _
        (resAddStepLaw₀_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)) (uadd X Y i)
          (resIs q X i a) (resIs q X i ((a + q - 2 ^ i % q) % q))
          (resIs q Y i b) (resIs q Y i ((b + q - 2 ^ i % q) % q))
          (resIs q (uadd X Y) i ((a + b) % q))
          (resIs q (uadd X Y) i (((a + b) % q + q - 2 ^ i % q) % q)))
        (resAddStep_atoms (hX i hi) (hY i hi) (bC i hi.le) (bC (i + 1) hi) (bS i hi)
          (bRX i hi.le _) (bRX i hi.le _) (bRY i hi.le _) (bRY i hi.le _) (bRS i hi.le _)
          (bRS i hi.le _))
        (by omega)
        (((hC i hi i).append (hxor i hi i)).append
          (DerivesEach.cons (hln₀ i i le_rfl hi.le a ha b hb)
            (DerivesEach.cons ((hln₁ i i le_rfl hi.le a ha b hb).of_eq
                (by rw [resAdd_index_sub (a + b) (Nat.mod_lt (2 ^ i) hq0)]))
              (DerivesEach.cons ((hln₀ i i le_rfl hi.le a ha ((b + q - 2 ^ i % q) % q)
                  (Nat.mod_lt _ hq0)).of_eq
                  (by rw [resAdd_index_right a b (Nat.mod_lt (2 ^ i) hq0)]))
                (DerivesEach.single ((hln₀ i i le_rfl hi.le ((a + q - 2 ^ i % q) % q)
                  (Nat.mod_lt _ hq0) b hb).of_eq
                  (by rw [resAdd_index_left a b (Nat.mod_lt (2 ^ i) hq0)])))))))).head
    /-- Stage 1 with a carry out of position $i$: the target residue of the sum is
    $t=(a+b-2^{i+1})\bmod q$; the four lines are those at $(a-c_i,b-c_i)$ (without and with
    the carry), $(a-c_i,b)$ and $(a,b-c_i)$ (with the carry). -/
    have st₁ : ∀ i < n, ∀ a < q, ∀ b < q,
        Derives (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 20) _
          ([mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a),
            mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b),
            carry X Y (i + 1)] ⟹
            [mux (uadd X Y i)
              (resIs q (uadd X Y) i
                (((a + b + q - 2 ^ (i + 1) % q) % q + q - 2 ^ i % q) % q))
              (resIs q (uadd X Y) i ((a + b + q - 2 ^ (i + 1) % q) % q))]) :=
      fun i hi a ha b hb =>
      (Law.step_of_abstract _ resAddStepLaw₁_valid (k := 6) (by decide) _
        (resAddStepLaw₁_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)) (uadd X Y i)
          (resIs q X i a) (resIs q X i ((a + q - 2 ^ i % q) % q))
          (resIs q Y i b) (resIs q Y i ((b + q - 2 ^ i % q) % q))
          (resIs q (uadd X Y) i ((a + b + q - 2 ^ (i + 1) % q) % q))
          (resIs q (uadd X Y) i (((a + b + q - 2 ^ (i + 1) % q) % q + q - 2 ^ i % q) % q)))
        (resAddStep_atoms (hX i hi) (hY i hi) (bC i hi.le) (bC (i + 1) hi) (bS i hi)
          (bRX i hi.le _) (bRX i hi.le _) (bRY i hi.le _) (bRY i hi.le _) (bRS i hi.le _)
          (bRS i hi.le _))
        (by omega)
        (((hC i hi i).append (hxor i hi i)).append
          (DerivesEach.cons ((hln₀ i i le_rfl hi.le ((a + q - 2 ^ i % q) % q)
                (Nat.mod_lt _ hq0) ((b + q - 2 ^ i % q) % q) (Nat.mod_lt _ hq0)).of_eq
                (by rw [resAdd_index_both hq0 a b i]))
            (DerivesEach.cons ((hln₁ i i le_rfl hi.le ((a + q - 2 ^ i % q) % q)
                (Nat.mod_lt _ hq0) ((b + q - 2 ^ i % q) % q) (Nat.mod_lt _ hq0)).of_eq
                (by rw [resAdd_index_both_sub hq0 a b i]))
              (DerivesEach.cons ((hln₁ i i le_rfl hi.le ((a + q - 2 ^ i % q) % q)
                  (Nat.mod_lt _ hq0) b hb).of_eq
                  (by rw [resAdd_index_left_sub hq0 a b i]))
                (DerivesEach.single ((hln₁ i i le_rfl hi.le a ha ((b + q - 2 ^ i % q) % q)
                  (Nat.mod_lt _ hq0)).of_eq
                  (by rw [resAdd_index_right_sub hq0 a b i])))))))).head
    /-- Step ($i<n$), stage 2: the selections are replaced by the residue indicators at
    $i+1$ (three cuts with the prefix recurrences of $X$, $Y$ and $S$). -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 20) _ (Inv (i + 1)) := fun i hi =>
      resAdd_concl_intro
        (fun a ha b hb =>
          (Law.step_of_abstract _ resAddCutLaw₀_valid (k := 2) (by decide) _
            (resAddCutLaw₀_subst (resIs q X (i + 1) a)
              (mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a))
              (resIs q Y (i + 1) b)
              (mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b))
              (resIs q (uadd X Y) (i + 1) ((a + b) % q))
              (mux (uadd X Y i) (resIs q (uadd X Y) i (((a + b) % q + q - 2 ^ i % q) % q))
                (resIs q (uadd X Y) i ((a + b) % q)))
              (carry X Y (i + 1)))
            (resAddCut_atoms
              (K := 2 * M + 2 * indResIsSize m M + 4 + (2 * MS + 2 * indResIsSize m MS + 4))
              (bRX (i + 1) hi _)
              (bdd_mono (resStep_mux_bdd (hX i hi) (bRX i hi.le _) (bRX i hi.le _)))
              (bRY (i + 1) hi _)
              (bdd_mono (resStep_mux_bdd (hY i hi) (bRY i hi.le _) (bRY i hi.le _)))
              (bRS (i + 1) hi _)
              (bdd_mono (resStep_mux_bdd (R := indResIsSize m MS) (e := e + 7) (bS i hi)
                (bdd_mono (bRS i hi.le _)) (bdd_mono (bRS i hi.le _))))
              (bC (i + 1) hi))
            (by omega)
            (DerivesEach.cons (hSX i hi i a ha).iff_mp
              (DerivesEach.cons (hSY i hi i b hb).iff_mp
                (DerivesEach.cons (hSS i hi i _ (Nat.mod_lt _ hq0)).iff_mpr
                  (DerivesEach.single (st₀ i hi a ha b hb)))))).head)
        (fun a ha b hb =>
          (Law.step_of_abstract _ resAddCutLaw₁_valid (k := 2) (by decide) _
            (resAddCutLaw₁_subst (resIs q X (i + 1) a)
              (mux (X i) (resIs q X i ((a + q - 2 ^ i % q) % q)) (resIs q X i a))
              (resIs q Y (i + 1) b)
              (mux (Y i) (resIs q Y i ((b + q - 2 ^ i % q) % q)) (resIs q Y i b))
              (resIs q (uadd X Y) (i + 1) ((a + b + q - 2 ^ (i + 1) % q) % q))
              (mux (uadd X Y i)
                (resIs q (uadd X Y) i
                  (((a + b + q - 2 ^ (i + 1) % q) % q + q - 2 ^ i % q) % q))
                (resIs q (uadd X Y) i ((a + b + q - 2 ^ (i + 1) % q) % q)))
              (carry X Y (i + 1)))
            (resAddCut_atoms
              (K := 2 * M + 2 * indResIsSize m M + 4 + (2 * MS + 2 * indResIsSize m MS + 4))
              (bRX (i + 1) hi _)
              (bdd_mono (resStep_mux_bdd (hX i hi) (bRX i hi.le _) (bRX i hi.le _)))
              (bRY (i + 1) hi _)
              (bdd_mono (resStep_mux_bdd (hY i hi) (bRY i hi.le _) (bRY i hi.le _)))
              (bRS (i + 1) hi _)
              (bdd_mono (resStep_mux_bdd (R := indResIsSize m MS) (e := e + 7) (bS i hi)
                (bdd_mono (bRS i hi.le _)) (bdd_mono (bRS i hi.le _))))
              (bC (i + 1) hi))
            (by omega)
            (DerivesEach.cons (hSX i hi i a ha).iff_mp
              (DerivesEach.cons (hSY i hi i b hb).iff_mp
                (DerivesEach.cons (hSS i hi i _ (Nat.mod_lt _ hq0)).iff_mpr
                  (DerivesEach.single (st₁ i hi a ha b hb)))))).head)
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ ($n\le m$ steps) with $2q^2$
    sequents per invariant. -/
    have fin := (DerivesEach.of_invariant Inv n (ℓ := 2 * (m * m))
      (fun i _ => length_resAdd_concl_le q X Y i hqm) h0 hstep
      (hline n n le_rfl le_rfl)).mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hnm) _) _)
    subst hMS
    exact fin
  case hf => poly_bdd

-- PLAN (carried out). First `⟹ resIs q P j 0` (the first `j` bits of `P` are false:
-- `resHighLaw_derivable` from `W = 0`, and the residue of the empty prefix,
-- `resIsZero_decSeq`). Then an unrolled induction over `i ≤ n` with the invariant
-- `Inv i := (List.range q).map fun s => [resIs q Y i s] ⟹ [resIs q P (j + i) (2 ^ j * s % q)]`.
-- Base: the residue of the empty prefix of `Y` is `0`. Step: `resStep_derivesEach` for `Y` at
-- `i` and for `P` at `j + i`, the hypothesis `P (j + i) ⟺ Y i`, the two lines of `Inv i` at
-- `s` and at `(s + q - 2 ^ i % q) % q`, and the 8-atom schema `resShiftStepLaw`; the weights
-- satisfy `2 ^ (j + i) % q = 2 ^ j * (2 ^ i % q) % q`, so the residue `2 ^ j * s` moves with
-- `s` (`resShift_index_eq`). Depth `e + 10` (the prefix recurrence).
@[blueprint "lem:arith-mod-resshift-derivable"
  (statement := /-- \emph{The residue of a shifted number, in PTK:} for $q\ge1$, the law
    $(P_i\Rightarrow)\ (i<j),\ (P_j,P_{j+1},\dots)\equiv_nY\vdash
    ([Y]^n_q=s)\Rightarrow([P]^{j+n}_q=2^js\bmod q)$ ($s<q$) is derivable with depth $e+12$
    and size $c\,((j+n+q+1)(M+1))^c$. -/)]
theorem resShiftLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (q : ℕ) (Y P : BitSeq V)
    (j n M e : ℕ), 1 ≤ q → BitSeq.Bounded Y n M e → BitSeq.Bounded P (j + n) M e →
      (resShiftLaw q Y P j n).Derivable (e + 12) (c * ((j + n + q + 1) * (M + 1)) ^ c) := by
  obtain ⟨cS, hS⟩ := resStep_derivesEach.{u}
  obtain ⟨cH, hH⟩ := resHighLaw_derivable.{u}
  obtain ⟨cZ, hZ⟩ := resIsZero_decSeq.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} q Y P j n M e hq hY hP => ?main⟩
  case main =>
    /-- The horizon is $m=j+n+q$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = j + n + q := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hqm : q ≤ m := by omega
    have hq0 : 0 < q := hq
    let H : Set (Sequent V) := {H | H ∈ (resShiftLaw q Y P j n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i =>
      (List.range q).map fun s => [resIs q Y i s] ⟹ [resIs q P (j + i) (2 ^ j * s % q)]
    have bY : ∀ k, k ≤ n → ∀ r, (resIs q Y k r).size ≤ indResIsSize m M ∧
        (resIs q Y k r).depth ≤ e + 4 := fun k hk r =>
      size_depth_resIs_le hq (hY.mono hk le_rfl le_rfl) (by omega) hqm r
    have bP : ∀ k, k ≤ j + n → ∀ r, (resIs q P k r).size ≤ indResIsSize m M ∧
        (resIs q P k r).depth ≤ e + 4 := fun k hk r =>
      size_depth_resIs_le hq (hP.mono hk le_rfl le_rfl) (by omega) hqm r
    /-- The hypotheses of the law: the first $j$ bits of $P$ are false, and
    $P_{j+i}\Leftrightarrow Y_i$ for $i<n$. -/
    have hzP : DerivesEach H (e + 12) _ (BitSeq.zeroSeqs P 0 j) :=
      (DerivesEach.zeroSeqs_of_hyps (fun S hS => List.mem_append_left _ hS)
        (fun k _ hk => hP k (by omega))).mono_depth
    have heq : ∀ k : ℕ, DerivesEach (H ∪ {S | ∃ i ≤ k, S ∈ Inv i}) (e + 12) _
        (BitSeq.eqSeqs (BitSeq.shift j P) Y n) := fun k =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inl (List.mem_append_right _ hS))
        (bounded_shift hP le_rfl) hY).mono_depth
    /-- The first $j$ bits of $P$ have the residue $0$: the law of the false high bits from
    $W=0$, and the residue of the empty prefix. -/
    have hhigh : DerivesEach H (e + 12) _ (BitSeq.eqSeqs (resIs q P j) (resIs q P 0) q) :=
      ((hH q P 0 j M e hq (Nat.zero_le j) (hP.mono (Nat.le_add_right j n) le_rfl le_rfl)).of_le
        le_rfl (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m) (by omega)
        (by
          simp only [resHighLaw, BitSeq.length_zeroSeqs]
          omega) hzP
    have hP0 : Derives H (e + 12) _ ([] ⟹ [resIs q P j 0]) :=
      (((hZ H q 0 P).mono_bounds (by omega) le_rfl).of_decSeq_pos rfl).cut_append_le
        (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [resIs q P j 0])
        (hhigh.eqSeqs_bit hq0).iff_mpr
    /-- The lines of the invariants are hypotheses of the later steps. -/
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {S | ∃ i' ≤ k, S ∈ Inv i'}) (e + 12) _ (Inv i) := fun i k hik hk =>
      (DerivesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 4)
        (s := 2 * indResIsSize m M + 1) hik
        (fun S hS => (resShiftInv_bdd hq0 (hY.mono (hik.trans hk) le_rfl le_rfl)
          (hP.mono (by omega) le_rfl le_rfl) (by omega) hqm S hS).1)
        (fun S hS => (resShiftInv_bdd hq0 (hY.mono (hik.trans hk) le_rfl le_rfl)
          (hP.mono (by omega) le_rfl le_rfl) (by omega) hqm S hS).2)).mono_depth
    have hln : ∀ i k, i ≤ k → k ≤ n → ∀ s < q,
        Derives (H ∪ {S | ∃ i' ≤ k, S ∈ Inv i'}) (e + 12) _
          ([resIs q Y i s] ⟹ [resIs q P (j + i) (2 ^ j * s % q)]) :=
      fun i k hik hk s hs =>
        hline i k hik hk _ (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)
    /-- Base: the empty prefix of $Y$ has the residue $0$ only, and $2^j\cdot0\bmod q=0$. -/
    have h0 : DerivesEach H (e + 12) _ (Inv 0) :=
      DerivesEach.resShift_range_map fun s hs =>
        Derives.count_dichotomy (s = 0)
          (fun h => (hP0.weaken_le (Γ' := [resIs q Y 0 s]) (Δ' := [resIs q P j 0])
            (List.nil_subset _) (List.Subset.refl _)
            (by
              have h1 := bY 0 (Nat.zero_le n) s
              have h2 := bP j (Nat.le_add_right j n) 0
              seq_arith)
            (L := 2 * indResIsSize m M + 1)
            (by
              have h1 := bY 0 (Nat.zero_le n) s
              have h2 := bP j (Nat.le_add_right j n) 0
              seq_arith)).of_eq
            (by simp only [h, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]))
          (fun h => (((hZ H q s Y).mono_bounds (by omega) le_rfl).of_decSeq_neg h).weaken_le
            (Γ' := [resIs q Y 0 s]) (Δ' := [resIs q P (j + 0) (2 ^ j * s % q)])
            (List.Subset.refl _) (List.nil_subset _)
            (by
              have h1 := bY 0 (Nat.zero_le n) s
              have h2 := bP (j + 0) (by omega) (2 ^ j * s % q)
              seq_arith)
            (L := 2 * indResIsSize m M + 1)
            (by
              have h1 := bY 0 (Nat.zero_le n) s
              have h2 := bP (j + 0) (by omega) (2 ^ j * s % q)
              seq_arith))
    /-- Step ($i<n$), for every $s<q$: the step law at $y=Y_i$, $p=P_{j+i}$ and the residue
    indicators of $Y$ at $s-c_i$, $s$ and of $P$ at $2^js-c_{j+i}$, $2^js$. -/
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {S | ∃ i' ≤ i, S ∈ Inv i'}) (e + 12) _ (Inv (i + 1)) := fun i hi =>
      DerivesEach.resShift_range_map fun s hs =>
        (Law.step_of_abstract _ resShiftStepLaw_valid (k := 5) (by decide) _
          (resShiftStepLaw_subst (Y i) (P (j + i))
            (resIs q Y i ((s + q - 2 ^ i % q) % q)) (resIs q Y i s)
            (resIs q P (j + i) ((2 ^ j * s % q + q - 2 ^ (j + i) % q) % q))
            (resIs q P (j + i) (2 ^ j * s % q))
            (resIs q Y (i + 1) s) (resIs q P (j + i + 1) (2 ^ j * s % q)))
          (resShiftStep_atoms (hY i hi) (hP (j + i) (by omega)) (bY i hi.le _) (bY i hi.le _)
            (bP (j + i) (by omega) _) (bP (j + i) (by omega) _) (bY (i + 1) hi _)
            (bP (j + i + 1) (by omega) _))
          (by omega)
          ((((hS _ q Y i m M e s hq (hY.mono hi le_rfl le_rfl) (by omega) hs).mono_depth.append
            (hS _ q P (j + i) m M e (2 ^ j * s % q) hq (hP.mono (by omega) le_rfl le_rfl)
              (by omega) (Nat.mod_lt _ hq0)).mono_depth).append
            ((heq i).eqSeqs_bit hi)).append
            (DerivesEach.cons
              ((hln i i le_rfl hi.le ((s + q - 2 ^ i % q) % q) (Nat.mod_lt _ hq0)).of_eq
                (by rw [resShift_index_eq hq0 j i s]))
              (DerivesEach.single (hln i i le_rfl hi.le s hs))))).head
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ ($n\le m$ steps) with $q$
    sequents per invariant. -/
    have fin := (DerivesEach.of_invariant Inv n (ℓ := m)
      (fun i _ => by
        change ((List.range q).map _).length ≤ m
        rw [List.length_map, List.length_range]
        exact hqm) h0 hstep (hline n n le_rfl le_rfl)).mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show n ≤ m by omega)) _) _)
    exact fin
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
