import TC0SubExp.ArithImpl.SumLawsCount
import TC0SubExp.ArithImpl.ProdSem
import TC0SubExp.ArithImpl.ProdLawDefs

/-!
# A calculus for decided states, indicator families and congruence

Theorem module (no `sorry`): the second part of the toolkit for the PTK derivations of the
arithmetic laws, on top of `TC0SubExp.ArithImpl.LawCalc` (read its module docstring first: the
recipe "How to prove a law" is used unchanged). It serves the laws about residues modulo small
numbers, the reduction modulo constants and the iterated product by Chinese remaindering
(`ModLaws`, `ModLawsOrder`, `ProdLawsRes`, `ProdLawsRecon`).

The three devices:

1. **A decided state decides everything.** `decSeq p F` is the sequent `⟹ F` if `p` holds and
   `F ⟹` otherwise. If the atoms of a formula are decided, so is the formula
   (`Derives.decSeq_subst`); two formulas that are decided in the same way are equivalent
   (`DerivesEach.iffSeqs_of_decSeq`).
2. **Indicator families.** From `oneHotSeqs ρ k` and a case `⟹ ρ b` every member is decided,
   `decSeq (r = b) (ρ r)`; the flat case distinction over the family hands this state to the
   derivation of each case (`DerivesEach.by_cases_oneHot_decSeq`); the tables on the family
   (`selSeq`, `geInd`, `mulInd`, `shiftInd`) are decided by their values at `b`.
3. **Congruence of a construction in its families and operands.** If a construction commutes
   with substitution, the equivalence of its values follows from the equivalences of the
   members that it reads (`DerivesEach.iffSeqs_subst_congr_on`, `eqSeqs_subst_congr_on`), with
   instances for `resIs`, `ult`, `umodC`, `mulInd`, `prodRes`, `reconSeq`.

An equivalence of two indicator families, `(List.range q).flatMap fun r => iffSeqs (π r) (ρ r)`
(the conclusions of `resStepLaw`, `prodResConsLaw`, `reconResLaw`, …), is `BitSeq.eqSeqs π ρ q`
**by definition** (`rfl`): the `≡ₙ` calculus of `LawCalc` applies to it (`DerivesEach.eqSeqs`,
`eqSeqs_bit`, `eqSeqs_symm`, `eqSeqs_trans`).

## Contents

Sizes: `t` is the size of the derivations of the state, `s` of the given equivalences, `M`,
`e` bound the members, `N`, `k` bound the formal formula; every size below is closed by
`poly_bdd` when `N` is polynomial.

* **Formulas relative to their variables** (`Formula.`): `subst_eq_subst_of_vars`,
  `eval_eq_eval_of_vars`, `size_subst_le_of_vars`, `depth_subst_le_of_vars`,
  `size_le_size_subst_of_mem_vars`, `length_vars_le_size`, `lits_map_eq`, and
  `mem_of_mem_vars_of_subst_eq` (if `C.subst θ₀` does not depend on `θ₀` outside a set `R`,
  the variables of `C` are in `R`: this is why no lemma about the variables of a construction
  is ever needed).
* **Decided formulas.** `decSeq p F`; `decSeq_pos`, `decSeq_neg`, `decSeq_congr`,
  `size_depth_decSeq`. Derivations: `Derives.of_decSeq_pos`, `of_decSeq_neg` (use),
  `decSeq_of_pos`, `decSeq_of_neg`, `decSeq_intro` (two cases in Lean, sizes add up),
  `decSeq_congr` (change the proposition), `decSeq_inst` (change the `Decidable` instance),
  `decSeq_not` (`¬F`, `+ |F| + 2`), `decSeq_ofNat` (the bits of a constant),
  `decSeq_or_cons` (one more disjunct; for a zero flag). `DerivesEach.iffSeqs_of_decSeq`:
  `F ⟺ G` from `decSeq p F`, `decSeq q G`, `p ↔ q` (`s₁ + s₂ + 2 (2M + 1)`).
* **Evaluation in a decided state.** `Derives.decSeq_subst τ θ C`: from
  `decSeq (τ v) (θ v)` for the variables `v` of `C`: `decSeq (C.eval τ) (C.subst θ)`; depth
  `d ≥ e + max k 1`, size `N t + 200 N^6 (M + 1)`. Variants: `decSeq_subst_bool` (a Boolean
  assignment), `decSeq_subst_on` (for a construction `A` with `C.subst θ₀ = A` whenever `θ₀`
  agrees with `θ` on `R`, and the truth value as a proposition `p`),
  `DerivesEach.decSeq_subst_map` (a list of formulas),
  `DerivesEach.iffSeqs_subst_of_eval_eq` (`C.subst θ ⟺ C'.subst θ` if `C`, `C'` have the same
  truth value; twice the size plus `2 (2 N (M + 1) + 1)`).
* **A list with a known count.** `Derives.count_of_exact` (`⟹ exact v As` gives `⟹ thr v As`
  and `thr (v + 1) As ⟹`), `decSeq_thr_of_count` (every threshold is decided:
  `decSeq (u ≤ v) (thr u As)`, size `4 (s₁ + s₂ + 63 (L + 1)^4)`), `decSeq_subst_count`
  (every formula in the thresholds: exact counts, `modIs`), `count_thr_range_decSeq` (the count
  of `E 0, …, E (m - 1), As` for decided `E a`: the logarithm block),
  `count_thr_replicate_decSeq` (copies of one decided formula: the step of `modList`).
* **Indicator families.** `mem_oneHotSeqs`, `length_oneHotSeqs_le` (`≤ k² + 1`),
  `length_flatMap_oneHotSeqs_le`, `oneHotSeqs_bdd`; `DerivesEach.oneHotSeqs_intro`,
  `oneHotSeqs_of_hyps` (the hypotheses of a law), `oneHot_cover`, `oneHot_excl` (`j < i`),
  `oneHot_excl_ne` (`i ≠ j`, size `2 s`), `oneHot_depth_le`, `oneHot_refute` (in the case
  `⟹ ρ b` every other member is refuted, size `4 (t + 2 s)`), `oneHot_decSeq` (the decided
  state), `oneHot_case_decSeq` (the same from `insert ([] ⟹ [ρ b]) hyps`, size
  `4 (M + 1 + 2 s₀)`), `oneHotSeqs_of_decSeq` (a family that is decided as the indicator of
  `b` is one-hot: the last step of every "exactly one" law). Flat case distinctions:
  `by_cases_oneHot`, `by_cases_oneHot_decSeq` (the case gets the decided state),
  `by_cases_oneHot₂`, `by_cases_oneHot₂_decSeq` (two families); sizes as
  `DerivesEach.by_cases_range`, `by_cases_range₂`. `iffSeqs_of_oneHot_imp`: two indicator
  families with `π b ⟹ ρ b` for all `b` are equivalent.
* **Tables on a family in a decided case** (state `∀ r < k, decSeq (r = b) (ρ r)`):
  `Derives.decSeq_selSeq` (`decSeq ((w b).testBit i) (selSeq k w ρ i)`),
  `DerivesEach.eqSeqs_selSeq_ofNat` (`selSeq k w ρ ≡ₙ ofNat (w b)`), `Derives.decSeq_geInd`
  (`decSeq (a ≤ f b) (geInd k f ρ a)`), `Derives.decSeq_shiftInd`
  (`decSeq (r = (b + c) % q) (shiftInd q c ρ r)`: the shifted family is again in a decided
  state, same size), `Derives.decSeq_mulInd` (`decSeq (a₀ * b₀ % q = r) (mulInd q π ρ r)`);
  sizes `N t + 200 N^6 (M + 1)` with `N = m + 1` (`N = 3 m² + 1` for `mulInd`), `k ≤ m`.
* **Congruence.** `DerivesEach.iffSeqs_subst_congr θ θ' C` (from `θ v ⟺ θ' v` for the
  variables of `C`: `C.subst θ ⟺ C.subst θ'`; depth `d ≥ e + k`, size
  `N s + 3840 N^6 (M + 1)^5`), `iffSeqs_subst_congr_on`, `eqSeqs_subst_congr_on` (for a
  formula-valued, resp. bit-sequence-valued, construction given by its commutation with
  substitution). Instances, with `N` the size of the formal instance: `resIs_congr`
  (`X ≡_W X'`; `N = indResIsSize m 1`, depth `e + 4`), `ult_congr` (`N = carrySize n 2`,
  `e + 4`), `umodC_congr` (`N = indUmodCSize m 1`, `e + 11`), `mulInd_congr`
  (`N = 3 m² + 1`, `e + 2`), `prodRes_congr` (two lists `l.map f`, `l.map f'` of families;
  `N = indProdResSize m 1`, `e + 6`), `reconSeq_congr` (`N = indReconSeqSize m 1`, `e + 22`).
* **Locality, substitution, semantics, bounds of the constructions** (`ArithImpl.`):
  `selSeq_congr_fam`, `geInd_congr_fam`, `mulInd_congr_fam`, `prodRes_congr_fam`,
  `reconSeq_congr_fam`, `resIs_congr_bits`, `umodC_congr_bits` (the construction depends on
  the members that it reads only, as a formula); `mulInd_subst`, `shiftInd_subst`,
  `eval_mulInd`, `shiftInd_index_iff`; the bounds in the form of the toolkit (budget `m` for
  all parameters, registered for `poly_bdd`): `indSize_selSeq_le`, `indSize_geInd_le`,
  `size_depth_mulInd_le`, `size_depth_prodRes_le` (`indProdResSize m M`, `e + 6`),
  `size_depth_resIs_le` (`indResIsSize m M`, `e + 4`), `size_depth_umodC_le`
  (`indUmodCSize m M`, `e + 10`), `size_depth_reconSeq_le` (`indReconSumSize m M`, `e + 12`
  and `indReconSeqSize m M`, `e + 22`), `reconParam_bounds` (the horizon, the number and the
  size of the members and the number of multiples are `≤ reconParam qs`), `sizeList_flatMap_le`,
  `length_flatMap_le`. (`TC0SubExp.ArithImpl.ProdSize` has bounds for the same constructions
  with one size parameter per argument, for the size field of the template; the functions
  here have the two arguments of `PolyBdd`.)

## How to use it in a law

* *A flat case distinction over an indicator family* (`ρ` with `oneHotSeqs ρ k` among the
  hypotheses of the law, or derived by a one-hot law):
  `have hone : DerivesEach H D _ (oneHotSeqs ρ k) := (DerivesEach.oneHotSeqs_of_hyps … hρ
  le_rfl).mono_depth`, then `DerivesEach.by_cases_oneHot_decSeq ρ hone (fun r hr => (hρ r
  hr).1) hk le_rfl fun b hb hst => …`, where `hst r hr : Derives (insert ([] ⟹ [ρ b]) H) D _
  (decSeq (r = b) (ρ r))`. Inside, the tables are decided by `Derives.decSeq_selSeq`, …, and a
  goal `oneHotSeqs (F ρ) k` is closed by `DerivesEach.oneHotSeqs_of_decSeq`.
* *Over the exact count of a list*: `DerivesEach.by_cases_range (fun v => Formula.exact v As)`
  with the cover `exactCoverLaw_derivable` (`SumLawsCount`); in the case,
  `Derives.count_of_exact (Derives.hyp_le (Set.mem_insert _ _) …) hL` gives the two thresholds;
  `modIsValLaw_derivable` (its conclusion is a `decSeq`) or `Derives.decSeq_subst_count`
  decide what is built from the count.
* *Both sides decided*: `DerivesEach.iffSeqs_of_decSeq hF hG (h : p ↔ q) bF bG`; the
  arithmetic is the proof of `p ↔ q`, a fact about natural numbers.
* *A small formula in decided atoms* (a `mux`, `¬Z ∧ M`): the abstract formula over `Fin q`,
  its truth table by `decide` over Booleans, `Derives.decSeq_subst_bool ![decide p, …]
  ![a, …] C (N := …) (k := …) … (by decide) (by omega)`, then `.decSeq_congr (by rw [table];
  simp)`.
* *Congruence for a construction of one's own*: the formal instance `F Formula.var` (for
  several operands the atoms `ℕ ⊕ ℕ` or `ι × ℕ`), the lemma `F_subst`, a locality lemma
  (`F X = F X'` if `X i = X' i` for the `i` that are read), and the bounds of `F` at `M = 1`;
  see `DerivesEach.umodC_congr`.

## Pitfalls

* `decSeq p F` is a definition: it is **equal by definition** to `if p then [] ⟹ [F] else
  [F] ⟹ []`, so the existing lemmas in that form (`Derives.count_thr_append`,
  `Derives.count_of_closed`, `DerivesEach.count_iff_ofNat`, `Derives.count_of_iff_ofNat`, the
  conclusion of `modIsValLaw`) are used with `exact`, without conversion; but `rw` and `simp`
  do not see through it: use `decSeq_pos`, `decSeq_neg`, or the `Derives.…` lemmas.
* **`Decidable` instances.** A lemma that consumes `decSeq p F` takes the instance from the
  hypothesis; a lemma that produces one synthesizes it. Under `classical`, and for an
  assignment `τ` without a computable `DecidablePred` instance (a vector `![p, q, r]`,
  `Sum.elim …`), the instances of the state differ from those of the given derivations:
  convert with `.decSeq_congr Iff.rfl` (the target proposition is equal by definition but not
  syntactically) or `.decSeq_inst` (the same proposition, another instance). The error message
  is "synthesized type class instance is not definitionally equal to expression inferred by
  typing rules". `decide p = decide p` with two instances is `decide_eq_decide.2 Iff.rfl`.
* **Give `(N := …) (k := …)` (and `(M := …) (e := …)` when the bounds are passed as `?_`)
  explicitly** to the evaluation and congruence lemmas. Otherwise they are metavariables
  when the side goals `(by omega)`, `(by decide)` run: `omega` fails with a counterexample
  that mentions `?m`, or a `rw` in the proof of the bound closes the goal by assigning the
  budget to the exact size.
* The truth value in the conclusion of `Derives.decSeq_subst` is `C.eval … = true`: change it
  into the wanted proposition by `.decSeq_congr h` at once; `decSeq_subst_on` takes `h` as its
  last argument. For an explicit abstract formula prove the truth table for Booleans first
  (`∀ x y z : Bool, C.eval ![x, y, z] = … := by decide`): `simp` normalizes `Formula.and
  [a, b]` to a threshold and does not finish.
* After `simp [mulInd, …]` a goal may remain `thr 2 [a, b] = Formula.and [a, b]`: `rfl`.
* `omega` does not know that a quotient by a variable is nonnegative (`2 ^ n / Q`): name the
  quotient (`obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ n / Q := ⟨_, rfl⟩`) or use `Nat.le_add_left`.
* The two states of `Derives.decSeq_mulInd` and the two hypotheses of `ult_congr`,
  `mulInd_congr` may have different sizes (they are added); all other lemmas with several
  derivations of the same kind want one size: relax with `.mono_bounds le_rfl (le_max_left
  _ _)`, or let the sizes be equal by construction.
* The depth of a formal instance is the depth offset of the construction; `depth_umodC_le`
  and `depth_geC_le` want bits of depth `≥ 1`, so the formal bits count as depth `1`
  (`umodC_congr` needs `e + 11`, not `e + 10`).
* In the size of a statement with `reconParam qs`, name the horizon first
  (`obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs := ⟨_, rfl⟩`) and pass `hm.ge`; positivity of the
  members is `fun q hq => (hqs.prime q hq).pos`.
-/

namespace TC0SubExp

universe u v

open Formula

/-! ### Formulas: what depends on the variables of a formula only -/

namespace Formula

variable {U : Type v} {V : Type u}

@[blueprint "aux:arithimpl-ind-subst-eq-of-vars"
  (statement := /-- If two substitutions $\theta,\theta'$ agree on the variables of a formula
    $C$, then $C\theta=C\theta'$. -/)]
theorem subst_eq_subst_of_vars {θ θ' : U → Formula V} (C : Formula U)
    (h : ∀ v ∈ C.vars, θ v = θ' v) : C.subst θ = C.subst θ' := by
  induction C with
  | var v => simpa using h v (by simp)
  | neg A ih => rw [subst_neg, subst_neg, ih (by simpa using h)]
  | thr j As ih =>
    rw [subst_thr, subst_thr]
    exact congrArg (thr j)
      (List.map_congr_left fun A hA => ih A hA fun v hv => h v (vars_subset_of_mem j hA hv))

@[blueprint "aux:arithimpl-ind-eval-eq-of-vars"
  (statement := /-- If two assignments $\sigma,\sigma'$ agree on the variables of a formula $C$,
    then $\sigma(C)=\sigma'(C)$. -/)]
theorem eval_eq_eval_of_vars {σ σ' : U → Bool} (C : Formula U)
    (h : ∀ v ∈ C.vars, σ v = σ' v) : C.eval σ = C.eval σ' := by
  induction C with
  | var v => simpa using h v (by simp)
  | neg A ih => rw [eval_neg, eval_neg, ih (by simpa using h)]
  | thr j As ih =>
    have e : As.countP (eval σ) = As.countP (eval σ') :=
      List.countP_congr fun A hA => by
        rw [ih A hA fun v hv => h v (vars_subset_of_mem j hA hv)]
    simp [e]

@[blueprint "aux:arithimpl-ind-size-subst-of-vars"
  (statement := /-- If $|\theta(v)|\le M$ for every variable $v$ of $C$ and $M\ge1$, then
    $|C\theta|\le|C|\cdot M$. -/)]
theorem size_subst_le_of_vars {θ : U → Formula V} {M : ℕ} (C : Formula U)
    (hM : ∀ v ∈ C.vars, (θ v).size ≤ M) (h1 : 1 ≤ M) : (C.subst θ).size ≤ C.size * M := by
  induction C with
  | var v => simpa using hM v (by simp)
  | neg A ih =>
    have := ih (by simpa using hM)
    rw [subst_neg, size_neg, size_neg, Nat.add_mul, Nat.one_mul]
    omega
  | thr j As ih =>
    have := sizeList_map_subst_le (θ := θ) (M := M) (As := As) fun A hA =>
      ih A hA fun v hv => hM v (vars_subset_of_mem j hA hv)
    rw [subst_thr, size_thr, size_thr, Nat.add_mul, Nat.one_mul]
    omega

@[blueprint "aux:arithimpl-ind-depth-subst-of-vars"
  (statement := /-- If $\mathrm{dp}(\theta(v))\le e$ for every variable $v$ of $C$, then
    $\mathrm{dp}(C\theta)\le\mathrm{dp}(C)+e$. -/)]
theorem depth_subst_le_of_vars {θ : U → Formula V} {e : ℕ} (C : Formula U)
    (he : ∀ v ∈ C.vars, (θ v).depth ≤ e) : (C.subst θ).depth ≤ C.depth + e := by
  induction C with
  | var v => simpa using he v (by simp)
  | neg A ih =>
    have := ih (by simpa using he)
    rw [subst_neg, depth_neg, depth_neg]
    omega
  | thr j As ih =>
    have := depthList_map_subst_le (θ := θ) (e := e) (As := As) fun A hA =>
      ih A hA fun v hv => he v (vars_subset_of_mem j hA hv)
    rw [subst_thr, depth_thr, depth_thr]
    omega

@[blueprint "aux:arithimpl-ind-size-le-size-subst"
  (statement := /-- If $v$ is a variable of $C$, then $|\theta(v)|\le|C\theta|$. -/)]
theorem size_le_size_subst_of_mem_vars {θ : U → Formula V} {C : Formula U} {v : U}
    (hv : v ∈ C.vars) : (θ v).size ≤ (C.subst θ).size := by
  induction C with
  | var w =>
    rw [vars_var, List.mem_singleton] at hv
    rw [hv, subst_var]
  | neg A ih =>
    have := ih (by simpa using hv)
    rw [subst_neg, size_neg]
    omega
  | thr j As ih =>
    rw [vars_thr, mem_varsList] at hv
    obtain ⟨A, hA, hvA⟩ := hv
    have h1 := ih A hA hvA
    have h2 := size_le_sizeList (List.mem_map_of_mem (f := subst θ) hA)
    rw [subst_thr, size_thr]
    omega

@[blueprint "aux:arithimpl-ind-length-vars-le"
  (statement := /-- A formula has at most as many variable occurrences as symbols. -/)]
theorem length_vars_le_size (C : Formula U) : C.vars.length ≤ C.size := by
  induction C with
  | var v => simp
  | neg A ih =>
    rw [vars_neg, size_neg]
    omega
  | thr j As ih =>
    rw [vars_thr, size_thr]
    have key : (varsList As).length ≤ sizeList As := by
      induction As with
      | nil => simp
      | cons B Bs ihB =>
        have h1 := ih B (by simp)
        have h2 := ihB fun A hA => ih A (List.mem_cons_of_mem _ hA)
        simp only [varsList_cons, List.length_append, sizeList_cons]
        omega
    omega

@[blueprint "aux:arithimpl-ind-vars-of-subst-const"
  (statement := /-- \emph{The variables of a formula from the substitutions that do not change
    its instance.} Let $R$ be a set of variables, $\theta$ a substitution and $A$ a formula such
    that $C\theta_0=A$ for every substitution $\theta_0$ that agrees with $\theta$ on $R$. Then
    every variable of $C$ lies in $R$. (Otherwise substitute $\neg A$ for a variable of $C$
    outside $R$: the instance would contain $\neg A$ and be $A$.) -/)]
theorem mem_of_mem_vars_of_subst_eq {R : U → Prop} {θ : U → Formula V} {C : Formula U}
    {A : Formula V} (hA : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ v) → C.subst θ₀ = A)
    {v : U} (hv : v ∈ C.vars) : R v := by
  classical
  by_contra hR
  have h := size_le_size_subst_of_mem_vars (θ := fun u => if R u then θ u else neg A) hv
  rw [hA _ fun u hu => ite_eq_left hu, ite_eq_right hR, size_neg] at h
  omega

@[blueprint "aux:arithimpl-ind-lits-map"
  (statement := /-- The list $\lambda_\sigma$ of the literals fixing $x_1,\dots,x_q$ to
    $\sigma(x_1),\dots,\sigma(x_q)$ is the list of the literals of $(x_i,\sigma(x_i))$. -/)]
theorem lits_map_eq (σ : U → Bool) (xs : List U) :
    lits xs (xs.map σ) = xs.map fun x => ofLit (x, σ x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, lits_cons_cons, ih, List.map_cons]

end Formula

namespace ArithImpl

variable {V : Type u}

/-! ### Decided formulas -/

/-- The sequent that *decides* the formula `F` according to the proposition `p`: `⟹ F` if `p`
holds and `F ⟹` otherwise. (The form of the conclusions of `modIsValLaw`, of the hypotheses of
`PTK.Derives.count_thr_append` and of the conclusion of `PTK.Derives.count_of_closed`, which
are instances of it by definition.) -/
@[blueprint "aux:arithimpl-ind-decseq"
  (statement := /-- For a formula $F$ and a (decidable) proposition $p$, the sequent
    $\mathrm{dec}_p(F)$ is $\Rightarrow F$ if $p$ holds and $F\Rightarrow$ otherwise: the
    formula $F$ is \emph{decided} with the truth value of $p$. A \emph{decided state} is a set
    of formulas each of which is decided by a derivable sequent. -/)]
def decSeq (p : Prop) [Decidable p] (F : Formula V) : Sequent V :=
  if p then [] ⟹ [F] else [F] ⟹ []

section DecSeq

variable {p q : Prop}

@[blueprint "aux:arithimpl-ind-decseq-pos"
  (statement := /-- If $p$ holds, $\mathrm{dec}_p(F)$ is the sequent $\Rightarrow F$. -/)]
theorem decSeq_pos {_ : Decidable p} (hp : p) (F : Formula V) : decSeq p F = ([] ⟹ [F]) :=
  ite_eq_left hp

@[blueprint "aux:arithimpl-ind-decseq-neg"
  (statement := /-- If $p$ fails, $\mathrm{dec}_p(F)$ is the sequent $F\Rightarrow$. -/)]
theorem decSeq_neg {_ : Decidable p} (hp : ¬p) (F : Formula V) : decSeq p F = ([F] ⟹ []) :=
  ite_eq_right hp

@[blueprint "aux:arithimpl-ind-decseq-congr"
  (statement := /-- If $p\leftrightarrow q$, then $\mathrm{dec}_p(F)=\mathrm{dec}_q(F)$. -/)]
theorem decSeq_congr {_ : Decidable p} [Decidable q] (h : p ↔ q) (F : Formula V) :
    decSeq p F = decSeq q F := by
  by_cases hp : p
  · rw [decSeq_pos hp, decSeq_pos (h.1 hp)]
  · rw [decSeq_neg hp, decSeq_neg fun hq => hp (h.2 hq)]

@[simp, blueprint "aux:arithimpl-ind-decseq-size"
  (statement := /-- $|\mathrm{dec}_p(F)|=|F|+1$ and
    $\mathrm{dp}(\mathrm{dec}_p(F))=\mathrm{dp}(F)$. -/)]
theorem size_depth_decSeq (p : Prop) [Decidable p] (F : Formula V) :
    (decSeq p F).size = F.size + 1 ∧ (decSeq p F).depth = F.depth := by
  by_cases hp : p
  · rw [decSeq_pos hp]
    simp [Sequent.size_mk, Sequent.depth_mk]
  · rw [decSeq_neg hp]
    simp [Sequent.size_mk, Sequent.depth_mk]

end DecSeq

end ArithImpl

namespace PTK

open ArithImpl

variable {U : Type v} {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ t : ℕ} {F G : Formula V}

section DecSeq

variable {p q : Prop}

@[blueprint "aux:arithimpl-ind-of-decseq-pos"
  (statement := /-- From a derivation of $\mathrm{dec}_p(F)$ and $p$: a derivation of
    $\Rightarrow F$. -/)]
theorem Derives.of_decSeq_pos {_ : Decidable p} (h : Derives hyps d s (decSeq p F)) (hp : p) :
    Derives hyps d s ([] ⟹ [F]) := by
  rwa [decSeq_pos hp] at h

@[blueprint "aux:arithimpl-ind-of-decseq-neg"
  (statement := /-- From a derivation of $\mathrm{dec}_p(F)$ and $\neg p$: a derivation of
    $F\Rightarrow$. -/)]
theorem Derives.of_decSeq_neg {_ : Decidable p} (h : Derives hyps d s (decSeq p F)) (hp : ¬p) :
    Derives hyps d s ([F] ⟹ []) := by
  rwa [decSeq_neg hp] at h

@[blueprint "aux:arithimpl-ind-decseq-of-pos"
  (statement := /-- From $p$ and a derivation of $\Rightarrow F$: a derivation of
    $\mathrm{dec}_p(F)$. -/)]
theorem Derives.decSeq_of_pos [Decidable p] (hp : p) (h : Derives hyps d s ([] ⟹ [F])) :
    Derives hyps d s (decSeq p F) := by
  rwa [decSeq_pos hp]

@[blueprint "aux:arithimpl-ind-decseq-of-neg"
  (statement := /-- From $\neg p$ and a derivation of $F\Rightarrow$: a derivation of
    $\mathrm{dec}_p(F)$. -/)]
theorem Derives.decSeq_of_neg [Decidable p] (hp : ¬p) (h : Derives hyps d s ([F] ⟹ [])) :
    Derives hyps d s (decSeq p F) := by
  rwa [decSeq_neg hp]

@[blueprint "aux:arithimpl-ind-decseq-intro"
  (statement := /-- \emph{Deciding a formula by a case distinction in the metatheory.} If
    $\Rightarrow F$ is derivable with size $s_1$ when $p$ holds and $F\Rightarrow$ with size
    $s_2$ when $p$ fails, then $\mathrm{dec}_p(F)$ is derivable with size $s_1+s_2$. -/)]
theorem Derives.decSeq_intro [Decidable p] (h₁ : p → Derives hyps d s₁ ([] ⟹ [F]))
    (h₂ : ¬p → Derives hyps d s₂ ([F] ⟹ [])) : Derives hyps d (s₁ + s₂) (decSeq p F) := by
  by_cases hp : p
  · exact Derives.decSeq_of_pos hp ((h₁ hp).mono_bounds le_rfl (Nat.le_add_right _ _))
  · exact Derives.decSeq_of_neg hp ((h₂ hp).mono_bounds le_rfl (Nat.le_add_left _ _))

@[blueprint "aux:arithimpl-ind-decseq-iff"
  (statement := /-- \emph{Changing the proposition.} If $p\leftrightarrow q$, a derivation of
    $\mathrm{dec}_p(F)$ is a derivation of $\mathrm{dec}_q(F)$. -/)]
theorem Derives.decSeq_congr {_ : Decidable p} [Decidable q]
    (h : Derives hyps d s (decSeq p F)) (hpq : p ↔ q) :
    Derives hyps d s (decSeq q F) := by
  rwa [← ArithImpl.decSeq_congr hpq]

@[blueprint "aux:arithimpl-ind-decseq-inst"
  (statement := /-- The sequent $\mathrm{dec}_p(F)$ does not depend on the decision procedure
    for $p$: a derivation of it for one procedure is a derivation of it for any other. -/)]
theorem Derives.decSeq_inst {dp dp' : Decidable p}
    (h : Derives hyps d s (@decSeq V p dp F)) : Derives hyps d s (@decSeq V p dp' F) := by
  rwa [Subsingleton.elim dp' dp]

@[blueprint "aux:arithimpl-ind-decseq-not"
  (statement := /-- From $\mathrm{dec}_p(F)$ (size $s$): $\mathrm{dec}_{\neg p}(\neg F)$ with
    size $s+|F|+2$, if $\mathrm{dp}(F)<d$ (one negation rule). -/)]
theorem Derives.decSeq_not {_ : Decidable p} (h : Derives hyps d s (decSeq p F))
    (hd : F.depth + 1 ≤ d) :
    Derives hyps d (s + F.size + 2) (decSeq (¬p) (neg F)) := by
  by_cases hp : p
  · exact Derives.decSeq_of_neg (not_not_intro hp)
      ((h.of_decSeq_pos hp).negL.mono_bounds (max_le le_rfl hd) (by seq_arith))
  · exact Derives.decSeq_of_pos hp
      ((h.of_decSeq_neg hp).negR.mono_bounds (max_le le_rfl hd) (by seq_arith))

@[blueprint "aux:arithimpl-ind-decseq-ofnat"
  (statement := /-- \emph{The bits of a constant are decided:}
    $\mathrm{dec}_{\mathrm{bit}_i(c)=1}(\underline c_i)$ is an initial sequent (depth $1$,
    size $2$). -/)]
theorem Derives.decSeq_ofNat (c i : ℕ) :
    Derives hyps 1 2 (decSeq (c.testBit i = true) ((BitSeq.ofNat c : BitSeq V) i)) := by
  by_cases h : c.testBit i = true
  · exact Derives.decSeq_of_pos h (tallyVal_ofNat_true h)
  · exact Derives.decSeq_of_neg h (tallyVal_ofNat_false (by simpa using h))

@[blueprint "aux:arithimpl-ind-decseq-or-cons"
  (statement := /-- \emph{One more disjunct.} From $\mathrm{dec}_p(A)$ (size $s_1$) and
    $\mathrm{dec}_q(\bigvee\mathbf A)$ (size $s_2$), for a list $A,\mathbf A$ of depth $<d$
    and total size $\le S$: $\mathrm{dec}_{p\vee q}(\bigvee(A,\mathbf A))$ with size
    $4\,(4\,(s_1+s_2+48(S+1)^3)+s_1+s_2)$ (the cons rules of the threshold connective and at
    most two cuts; for the zero flag of one more family). -/)]
theorem Derives.decSeq_or_cons {A : Formula V} {As : List (Formula V)} {_ : Decidable p}
    {_ : Decidable q} {S : ℕ} (hA : Derives hyps d s₁ (decSeq p A))
    (hAs : Derives hyps d s₂ (decSeq q (Formula.or As))) (hd : depthList (A :: As) + 1 ≤ d)
    (hS : sizeList (A :: As) ≤ S) :
    Derives hyps d (4 * (4 * (s₁ + s₂ + 48 * (S + 1) ^ 3) + s₁ + s₂))
      (decSeq (p ∨ q) (Formula.or (A :: As))) := by
  have hpow : 48 * (sizeList (A :: As) + 1) ^ 3 ≤ 48 * (S + 1) ^ 3 :=
    Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (by omega) 3)
  have hpos : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos S)
  have hS3 : S + 1 ≤ (S + 1) ^ 3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos S) (by norm_num : 1 ≤ 3)
  by_cases hp : p
  · /-- $A$ is true: disjunction introduction. -/
    have i0 : Derives hyps d (6 * (S + 1)) ([A] ⟹ [Formula.or (A :: As)]) :=
      Derives.or_intro_le (List.mem_cons_self) (by seq_arith) (by seq_arith)
    exact Derives.decSeq_of_pos (Or.inl hp)
      (((hA.of_decSeq_pos hp).cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [Formula.or (A :: As)]) i0).mono_bounds le_rfl (by omega))
  · by_cases hq : q
    · /-- The shorter disjunction is true: weakening of the threshold. -/
      have w0 : Derives hyps d (48 * (S + 1) ^ 3) ([Formula.or As] ⟹ [Formula.or (A :: As)]) :=
        (Derives.thr_cons_weaken' A As 1).mono_bounds hd hpow
      exact Derives.decSeq_of_pos (Or.inr hq)
        (((hAs.of_decSeq_pos hq).cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := [Formula.or (A :: As)]) w0).mono_bounds le_rfl (by omega))
    · /-- Both are false: $\bigvee(A,\mathbf A)\Rightarrow\bigvee\mathbf A,A$ and two
      cuts. -/
      have l0 : Derives hyps d (48 * (S + 1) ^ 3)
          ([Formula.or (A :: As)] ⟹ [Formula.or As, A]) :=
        (Derives.thr_cons_left' A As 1).mono_bounds hd (by omega)
      have c1 := l0.cut_append_le (Γ₁ := [Formula.or (A :: As)]) (Δ₁ := [A]) (Γ₂ := [])
        (Δ₂ := []) (hAs.of_decSeq_neg hq)
      have c2 := c1.cut_append_le (Γ₁ := [Formula.or (A :: As)]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := []) (hA.of_decSeq_neg hp)
      exact Derives.decSeq_of_neg (fun h => h.elim hp hq) (c2.mono_bounds le_rfl (by omega))

end DecSeq

@[blueprint "aux:arithimpl-ind-iff-of-decseq"
  (statement := /-- \emph{Two formulas that are decided in the same way are equivalent.} From
    $\mathrm{dec}_p(F)$ (size $s_1$) and $\mathrm{dec}_q(G)$ (size $s_2$) with
    $p\leftrightarrow q$, for $F,G$ of size $\le M$ and depth $\le d$: the two sequents of
    $F\Leftrightarrow G$ with size $s_1+s_2+2(2M+1)$ (weakenings). -/)]
theorem DerivesEach.iffSeqs_of_decSeq {p q : Prop} {_ : Decidable p} {_ : Decidable q}
    {M : ℕ}
    (hF : Derives hyps d s₁ (decSeq p F)) (hG : Derives hyps d s₂ (decSeq q G)) (hpq : p ↔ q)
    (bF : F.size ≤ M ∧ F.depth ≤ d) (bG : G.size ≤ M ∧ G.depth ≤ d) :
    DerivesEach hyps d (s₁ + s₂ + 2 * (2 * M + 1)) (Formula.iffSeqs F G) := by
  by_cases hp : p
  · exact (DerivesEach.iffSeqs_of_true (hF.of_decSeq_pos hp) (hG.of_decSeq_pos (hpq.1 hp)) bF
      bG).mono_bounds le_rfl (by omega)
  · exact (DerivesEach.iffSeqs_of_false (hF.of_decSeq_neg hp)
      (hG.of_decSeq_neg fun hq => hp (hpq.2 hq)) bF bG).mono_bounds le_rfl (by omega)

/-! ### Evaluation in a decided state -/

@[blueprint "aux:arithimpl-ind-eval-arith"
  (statement := /-- The arithmetic of the evaluation in a decided state: for $c,n\le N$,
    $N\ge1$:
    $78c^5(n+1)M+(n(M+1)+NM+1)+n\,(t+(M+2)+(M+NM+2)+3(n(M+1)+NM+1))
    \le N\,t+200\,N^6(M+1)$. -/)]
theorem decSeqSubst_size_le {N M t c n : ℕ} (hc : c ≤ N) (hn : n ≤ N) (hN : 1 ≤ N) :
    78 * c ^ 5 * (n + 1) * M + (n * (M + 1) + N * M + 1) +
        n * (t + (M + 2) + (M + N * M + 2) + 3 * (n * (M + 1) + N * M + 1)) ≤
      N * t + 200 * N ^ 6 * (M + 1) := by
  have h6 : N ^ 2 ≤ N ^ 6 := Nat.pow_le_pow_right hN (by norm_num)
  have h1 : N ≤ N ^ 6 := by simpa using Nat.pow_le_pow_right hN (by norm_num : 1 ≤ 6)
  have e1 : 78 * c ^ 5 * (n + 1) * M ≤ 156 * (N ^ 6 * (M + 1)) := by
    calc 78 * c ^ 5 * (n + 1) * M ≤ 78 * N ^ 5 * (N + N) * (M + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 78 (Nat.pow_le_pow_left hc 5))
            (by omega)) (Nat.le_succ M)
      _ = 156 * (N ^ 6 * (M + 1)) := by ring
  have e2 : N * (M + 1) ≤ N ^ 6 * (M + 1) := Nat.mul_le_mul_right _ h1
  have e3 : N * N * (M + 1) ≤ N ^ 6 * (M + 1) := by
    rw [← pow_two]
    exact Nat.mul_le_mul_right _ h6
  have e4 : n * (M + 1) ≤ N * (M + 1) := Nat.mul_le_mul_right _ hn
  have e5 : N * M ≤ N * (M + 1) := Nat.mul_le_mul_left _ (Nat.le_succ M)
  have e7 : M + 1 ≤ N * (M + 1) := Nat.le_mul_of_pos_left _ hN
  have e8 : n * (t + (M + 2) + (M + N * M + 2) + 3 * (n * (M + 1) + N * M + 1)) ≤
      N * t + 14 * (N ^ 6 * (M + 1)) := by
    calc n * (t + (M + 2) + (M + N * M + 2) + 3 * (n * (M + 1) + N * M + 1))
        ≤ N * (t + 14 * (N * (M + 1))) := Nat.mul_le_mul hn (by omega)
      _ = N * t + 14 * (N * N * (M + 1)) := by ring
      _ ≤ N * t + 14 * (N ^ 6 * (M + 1)) := by omega
  rw [Nat.mul_assoc 200]
  omega

@[blueprint "aux:arithimpl-ind-decseq-subst"
  (statement := /-- \emph{Evaluation in a decided state.} Let $C$ be a formula over formal
    atoms $U$ with $|C|\le N$ and $\mathrm{dp}(C)\le k$, $\theta\colon U\to
    \mathrm{Formula}(V)$ a substitution and $\tau$ a truth assignment of the atoms. If for
    every variable $v$ of $C$ the formula $\theta(v)$ has size $\le M$ and depth $\le e$ and
    is decided according to $\tau(v)$,
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\mathrm{dec}_{\tau(v)}(\theta(v))$, then
    \[ \mathsf{PTK}\bigl[d,\ N\,t+200\,N^6(M+1)\bigr]\vdash_{\mathcal H}
       \mathrm{dec}_{\tau(C)}(C\theta), \]
    provided $d\ge e+\max(k,1)$: the instance $C\theta$ is proved if $C$ is true under
    $\tau$ and refuted otherwise. (The evaluation lemma for $C$ under the literals of $\tau$,
    the substitution theorem, and one cut for each variable occurrence of $C$.) -/)]
theorem Derives.decSeq_subst (τ : U → Prop) [DecidablePred τ] (θ : U → Formula V)
    (C : Formula U) {M e N k : ℕ}
    (hθ : ∀ v ∈ C.vars, Derives hyps d t (decSeq (τ v) (θ v)))
    (hb : ∀ v ∈ C.vars, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d) :
    Derives hyps d (N * t + 200 * N ^ 6 * (M + 1))
      (decSeq (C.eval (fun v => decide (τ v)) = true) (C.subst θ)) := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : U → Bool, σ = fun v => decide (τ v) := ⟨_, rfl⟩
  rw [← hσ]
  have hN1 : 1 ≤ N := Nat.lt_of_lt_of_le (size_pos C) hC.1
  have hlen := (length_vars_le_size C).trans hC.1
  rcases List.eq_nil_or_concat' C.vars with hxs | ⟨xs', v₀, hxs⟩
  · /-- A closed formula: evaluation without hypotheses. -/
    have hv : (C.subst θ).vars = [] := by rw [vars_subst, hxs]; rfl
    have hs := size_subst_le_of_vars (θ := θ) (M := 1) C (by simp [hxs]) le_rfl
    have hdp := depth_subst_le_of_vars (θ := θ) (e := 0) C (by simp [hxs])
    have key := Derives.count_of_closed (hyps := hyps) hv (fun _ => false)
      (p := C.eval σ = true) (M := N) (d := d)
      (by rw [Formula.eval_subst, eval_eq_eval_of_vars C (σ' := σ) (by simp [hxs])])
      (by omega) (by omega) (by omega)
    refine key.mono_bounds le_rfl ?_
    have h5 : N ^ 5 ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
    have h6 : N ^ 6 ≤ N ^ 6 * (M + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
    rw [Nat.mul_assoc 200]
    omega
  · /-- A formula with variables: the substitution is made total and bounded (outside the
    variables of $C$ it does not matter). -/
    have hv₀ : v₀ ∈ C.vars := by rw [hxs]; simp
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : U → Formula V, θ₀ = fun v => if v ∈ C.vars then θ v else θ v₀ :=
      ⟨_, rfl⟩
    have hθ₀v : ∀ v ∈ C.vars, θ₀ v = θ v := fun v hv => by rw [hθ₀]; exact ite_eq_left hv
    have hθ₀b : ∀ v, (θ₀ v).size ≤ M ∧ (θ₀ v).depth ≤ e := fun v => by
      by_cases hv : v ∈ C.vars
      · rw [hθ₀v v hv]
        exact hb v hv
      · have : θ₀ v = θ v₀ := by rw [hθ₀]; exact ite_eq_right hv
        rw [this]
        exact hb v₀ hv₀
    have hM1 : 1 ≤ M := Nat.lt_of_lt_of_le (size_pos (θ v₀)) (hb v₀ hv₀).1
    rw [subst_eq_subst_of_vars C fun v hv => (hθ₀v v hv).symm]
    obtain ⟨C', hC'⟩ : ∃ C', C' = C.subst θ₀ := ⟨_, rfl⟩
    rw [← hC']
    have hC's : C'.size ≤ N * M := by
      rw [hC']
      exact (size_subst_le (fun v => (hθ₀b v).1) hM1 C).trans (Nat.mul_le_mul_right M hC.1)
    have hC'd : C'.depth ≤ k + e := by
      rw [hC']
      exact (depth_subst_le (fun v => (hθ₀b v).2) C).trans (Nat.add_le_add_right hC.2 e)
    /-- The literals of the assignment, substituted: $\theta(x)$ or $\neg\theta(x)$ for the
    variable occurrences $x$ of $C$; each is derivable. -/
    obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ' = (lits C.vars (C.vars.map σ)).map (Formula.subst θ₀) :=
      ⟨_, rfl⟩
    have hΛe : Λ' = C.vars.map fun x => (ofLit (x, σ x)).subst θ₀ := by
      rw [hΛ', lits_map_eq, List.map_map]
      rfl
    have hlit : ∀ x ∈ C.vars, ((ofLit (x, σ x)).subst θ₀).size ≤ M + 1 ∧
        ((ofLit (x, σ x)).subst θ₀).depth ≤ e + 1 ∧
        Derives hyps d (t + (M + 2)) ([] ⟹ [(ofLit (x, σ x)).subst θ₀]) := fun x hx => by
      have hbx := hb x hx
      have hdx := hθ x hx
      cases hσx : σ x with
      | true =>
        have hτ : τ x := by simpa [hσ] using hσx
        simp only [ofLit, subst_var, hθ₀v x hx]
        exact ⟨by omega, by omega, (hdx.of_decSeq_pos hτ).mono_bounds le_rfl (by omega)⟩
      | false =>
        have hτ : ¬τ x := by simpa [hσ] using hσx
        simp only [ofLit, subst_neg, subst_var, hθ₀v x hx, size_neg, depth_neg]
        exact ⟨by omega, by omega,
          (hdx.of_decSeq_neg hτ).negR.mono_bounds (max_le le_rfl (by omega)) (by seq_arith)⟩
    have hΛlen : Λ'.length = C.vars.length := by rw [hΛe, List.length_map]
    have hΛs : sizeList Λ' ≤ C.vars.length * (M + 1) := by
      rw [hΛe]
      exact sizeList_map_le _ _ fun x hx => (hlit x hx).1
    have hΛd : depthList Λ' ≤ e + 1 := by
      rw [hΛe, depthList_le_iff]
      intro A hA
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      exact (hlit x hx).2.1
    have hΛder : ∀ A ∈ Λ', Derives hyps d (t + (M + 2)) ([] ⟹ [A]) := fun A hA => by
      rw [hΛe] at hA
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      exact (hlit x hx).2.2
    have hAsize : ∀ A ∈ Λ', A.size ≤ M + 1 := fun A hA => by
      rw [hΛe] at hA
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      exact (hlit x hx).1
    have hAdepth : ∀ A ∈ Λ', A.depth ≤ e + 1 := fun A hA =>
      (depth_le_depthList hA).trans hΛd
    by_cases hval : C.eval σ = true
    · /-- $C$ is true: $\lambda_\tau\theta\Rightarrow C\theta$, and the literals are cut. -/
      refine Derives.decSeq_of_pos hval ?_
      have h0 := Derives.eval_true (hyps := (∅ : Set (Sequent U))) σ C.vars
        (List.Subset.refl _) hval
      have h1 : Derives hyps d (78 * C.size ^ 5 * (C.vars.length + 1) * M)
          (Λ' ++ [] ⟹ [C']) := by
        have := (h0.subst_of_forall_mem (θ := θ₀) (hyps' := hyps) (fun v => (hθ₀b v).1) hM1
          (fun v => (hθ₀b v).2) fun _ h => absurd h (Set.notMem_empty _)).mono_bounds
            (d' := d) (by omega) le_rfl
        rw [List.append_nil, hΛ', hC']
        exact this
      have key := Derives.cut_list_uniform Λ' (Γ := []) (Δ := [C'])
        (t := t + (M + 2) + (M + N * M + 2))
        (fun A hA => (hΛder A hA).weaken_le (List.Subset.refl _)
          (List.cons_subset_cons _ (List.nil_subset _))
          (by
            have := hAdepth A hA
            seq_arith)
          (by
            have := hAsize A hA
            seq_arith)) h1
      refine key.mono_bounds le_rfl (le_trans ?_ (decSeqSubst_size_le (t := t) hC.1 hlen hN1))
      have hsz : Sequent.size (Λ' ++ [] ⟹ [C']) ≤ C.vars.length * (M + 1) + N * M + 1 := by
        rw [List.append_nil]
        seq_arith
      rw [hΛlen]
      have := Nat.mul_le_mul_left C.vars.length (Nat.add_le_add_left
        (Nat.mul_le_mul_left 3 hsz) (t + (M + 2) + (M + N * M + 2)))
      omega
    · /-- $C$ is false: $C\theta,\lambda_\tau\theta\Rightarrow$, and the literals are cut. -/
      refine Derives.decSeq_of_neg hval ?_
      have hval' : C.eval σ = false := by simpa using hval
      have h0 := Derives.eval_false (hyps := (∅ : Set (Sequent U))) σ C.vars
        (List.Subset.refl _) hval'
      have h1 : Derives hyps d (78 * C.size ^ 5 * (C.vars.length + 1) * M)
          (C' :: Λ' ⟹ []) := by
        have := (h0.subst_of_forall_mem (θ := θ₀) (hyps' := hyps) (fun v => (hθ₀b v).1) hM1
          (fun v => (hθ₀b v).2) fun _ h => absurd h (Set.notMem_empty _)).mono_bounds
            (d' := d) (by omega) le_rfl
        rw [hΛ', hC']
        exact this
      have h2 : Derives hyps d (78 * C.size ^ 5 * (C.vars.length + 1) * M +
          (C.vars.length * (M + 1) + N * M + 1)) (Λ' ++ [C'] ⟹ []) :=
        h1.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
      have key := Derives.cut_list_uniform Λ' (Γ := [C']) (Δ := [])
        (t := t + (M + 2) + (M + N * M + 2))
        (fun A hA => (hΛder A hA).weaken_le (List.nil_subset _) (List.Subset.refl _)
          (by
            have := hAdepth A hA
            seq_arith)
          (by
            have := hAsize A hA
            seq_arith)) h2
      refine key.mono_bounds le_rfl (le_trans ?_ (decSeqSubst_size_le (t := t) hC.1 hlen hN1))
      have hsz : Sequent.size (Λ' ++ [C'] ⟹ []) ≤ C.vars.length * (M + 1) + N * M + 1 := by
        seq_arith
      rw [hΛlen]
      have := Nat.mul_le_mul_left C.vars.length (Nat.add_le_add_left
        (Nat.mul_le_mul_left 3 hsz) (t + (M + 2) + (M + N * M + 2)))
      omega

@[blueprint "aux:arithimpl-ind-decseq-subst-bool"
  (statement := /-- \emph{Evaluation in a decided state, Boolean form.} The same statement
    for an assignment $\sigma\colon U\to\{0,1\}$ of the atoms: if $\theta(v)$ is decided
    according to $\sigma(v)$ for every variable $v$ of $C$, then
    $\mathsf{PTK}[d,\ N\,t+200\,N^6(M+1)]\vdash_{\mathcal H}
    \mathrm{dec}_{\sigma(C)=1}(C\theta)$. -/)]
theorem Derives.decSeq_subst_bool (σ : U → Bool) (θ : U → Formula V) (C : Formula U)
    {M e N k : ℕ}
    (hθ : ∀ v ∈ C.vars, Derives hyps d t (decSeq (σ v = true) (θ v)))
    (hb : ∀ v ∈ C.vars, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d) :
    Derives hyps d (N * t + 200 * N ^ 6 * (M + 1))
      (decSeq (C.eval σ = true) (C.subst θ)) := by
  have key := Derives.decSeq_subst (fun v => σ v = true) θ C hθ hb hC hd
  have e : (fun v => decide (σ v = true)) = σ := funext fun _ => Bool.decide_eq_true
  rwa [e] at key

@[blueprint "aux:arithimpl-ind-decseq-subst-on"
  (statement := /-- \emph{Evaluation in a decided state, for a construction that commutes with
    substitution.} Let $R$ be a set of formal atoms, $C$ a formula over the atoms with
    $|C|\le N$, $\mathrm{dp}(C)\le k$, and $A$ a formula such that $C\theta_0=A$ for every
    substitution $\theta_0$ that agrees with $\theta$ on $R$ (the construction reads the
    members in $R$ only). If $\theta(v)$ is decided according to $\tau(v)$ with size $t$ and has
    size $\le M$ and depth $\le e$ for every $v\in R$, and $C$ is true under $\tau$ iff $p$,
    then $\mathsf{PTK}[d,\ N\,t+200\,N^6(M+1)]\vdash_{\mathcal H}\mathrm{dec}_p(A)$, for
    $d\ge e+\max(k,1)$. -/)]
theorem Derives.decSeq_subst_on (R : U → Prop) (τ : U → Prop) [DecidablePred τ]
    (θ : U → Formula V) (C : Formula U) {A : Formula V} {p : Prop} [Decidable p]
    {M e N k : ℕ}
    (hA : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ v) → C.subst θ₀ = A)
    (hθ : ∀ v, R v → Derives hyps d t (decSeq (τ v) (θ v)))
    (hb : ∀ v, R v → (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d)
    (hp : C.eval (fun v => decide (τ v)) = true ↔ p) :
    Derives hyps d (N * t + 200 * N ^ 6 * (M + 1)) (decSeq p A) := by
  have hR : ∀ v ∈ C.vars, R v := fun v hv => mem_of_mem_vars_of_subst_eq hA hv
  have key := Derives.decSeq_subst τ θ C (fun v hv => hθ v (hR v hv))
    (fun v hv => hb v (hR v hv)) hC hd
  rw [hA θ fun _ _ => rfl] at key
  exact key.decSeq_congr hp

@[blueprint "aux:arithimpl-ind-decseq-subst-map"
  (statement := /-- \emph{Evaluation in a decided state, for a list of formulas.} If the
    variables of the formulas $C_1,\dots,C_r$ (each of size $\le N$ and depth $\le k$) are
    decided, each of the sequents $\mathrm{dec}_{\tau(C_j)}(C_j\theta)$ is derivable with size
    $N\,t+200\,N^6(M+1)$. -/)]
theorem DerivesEach.decSeq_subst_map (τ : U → Prop) [DecidablePred τ] (θ : U → Formula V)
    (Cs : List (Formula U)) {M e N k : ℕ}
    (hθ : ∀ C ∈ Cs, ∀ v ∈ C.vars, Derives hyps d t (decSeq (τ v) (θ v)))
    (hb : ∀ C ∈ Cs, ∀ v ∈ C.vars, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : ∀ C ∈ Cs, C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d) :
    DerivesEach hyps d (N * t + 200 * N ^ 6 * (M + 1))
      (Cs.map fun C => decSeq (C.eval (fun v => decide (τ v)) = true) (C.subst θ)) := by
  intro P hP
  obtain ⟨C, hCs, rfl⟩ := List.mem_map.1 hP
  exact Derives.decSeq_subst τ θ C (hθ C hCs) (hb C hCs) (hC C hCs) hd

@[blueprint "aux:arithimpl-ind-iff-subst-of-eval"
  (statement := /-- \emph{Two formulas with the same truth value in a decided state are
    equivalent.} Let $C,C'$ be formulas over formal atoms, of size $\le N$ and depth $\le k$,
    with $\tau(C)=\tau(C')$. If $\theta(v)$ is decided according to $\tau(v)$ (size $t$) and
    has size $\le M$ and depth $\le e$ for every variable $v$ of $C$ or $C'$, then the two
    sequents of $C\theta\Leftrightarrow C'\theta$ are derivable with depth $d\ge e+\max(k,1)$
    and size $2\,(N\,t+200\,N^6(M+1))+2\,(2N(M+1)+1)$. -/)]
theorem DerivesEach.iffSeqs_subst_of_eval_eq (τ : U → Prop) [DecidablePred τ]
    (θ : U → Formula V) (C C' : Formula U) {M e N k : ℕ}
    (hθ : ∀ v, v ∈ C.vars ∨ v ∈ C'.vars → Derives hyps d t (decSeq (τ v) (θ v)))
    (hb : ∀ v, v ∈ C.vars ∨ v ∈ C'.vars → (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hC' : C'.size ≤ N ∧ C'.depth ≤ k)
    (hd : e + max k 1 ≤ d)
    (heq : C.eval (fun v => decide (τ v)) = C'.eval (fun v => decide (τ v))) :
    DerivesEach hyps d (2 * (N * t + 200 * N ^ 6 * (M + 1)) + 2 * (2 * (N * (M + 1)) + 1))
      (Formula.iffSeqs (C.subst θ) (C'.subst θ)) := by
  have h₁ := Derives.decSeq_subst τ θ C (fun v hv => hθ v (Or.inl hv))
    (fun v hv => hb v (Or.inl hv)) hC hd
  have h₂ := Derives.decSeq_subst τ θ C' (fun v hv => hθ v (Or.inr hv))
    (fun v hv => hb v (Or.inr hv)) hC' hd
  have b₁ : (C.subst θ).size ≤ N * (M + 1) ∧ (C.subst θ).depth ≤ d :=
    ⟨(size_subst_le_of_vars C (fun v hv => (hb v (Or.inl hv)).1.trans (Nat.le_succ M))
        (Nat.succ_pos M)).trans (Nat.mul_le_mul_right _ hC.1),
      (depth_subst_le_of_vars C fun v hv => (hb v (Or.inl hv)).2).trans (by omega)⟩
  have b₂ : (C'.subst θ).size ≤ N * (M + 1) ∧ (C'.subst θ).depth ≤ d :=
    ⟨(size_subst_le_of_vars C' (fun v hv => (hb v (Or.inr hv)).1.trans (Nat.le_succ M))
        (Nat.succ_pos M)).trans (Nat.mul_le_mul_right _ hC'.1),
      (depth_subst_le_of_vars C' fun v hv => (hb v (Or.inr hv)).2).trans (by omega)⟩
  exact (DerivesEach.iffSeqs_of_decSeq h₁ h₂ (by rw [heq]) b₁ b₂).mono_bounds le_rfl (by omega)

/-! ### The state of a list with a known count -/

@[blueprint "aux:arithimpl-ind-count-of-exact"
  (statement := /-- \emph{From an exact count to the two thresholds.} For a list $\mathbf A$
    of total size $\le L$: from $\Rightarrow C_v(\mathbf A)$ (size $s$) the sequents
    $\Rightarrow T_v(\mathbf A)$ and $T_{v+1}(\mathbf A)\Rightarrow$ are derivable with size
    $4(s+6(2L+4))+9L+17$ (conjunction elimination and a cut). -/)]
theorem Derives.count_of_exact {As : List (Formula V)} {v L : ℕ}
    (h : Derives hyps d s ([] ⟹ [Formula.exact v As])) (hL : sizeList As ≤ L) :
    Derives hyps d (4 * (s + 6 * (2 * L + 4)) + 9 * L + 17) ([] ⟹ [thr v As]) ∧
      Derives hyps d (4 * (s + 6 * (2 * L + 4)) + 9 * L + 17) ([thr (v + 1) As] ⟹ []) := by
  have hdp := h.depth_le
  have hN : (Formula.and [thr v As, neg (thr (v + 1) As)]).size ≤ 2 * L + 4 := by seq_arith
  have hdp' : (Formula.and [thr v As, neg (thr (v + 1) As)]).depth ≤ d := by
    unfold Formula.exact at hdp
    seq_arith
  have e₁ : Derives hyps d (6 * (2 * L + 4))
      ([Formula.exact v As] ⟹ [thr v As]) :=
    Derives.and_elim_le (by simp) hdp' hN
  have e₂ : Derives hyps d (6 * (2 * L + 4))
      ([Formula.exact v As] ⟹ [neg (thr (v + 1) As)]) :=
    Derives.and_elim_le (by simp) hdp' hN
  have c₁ := h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr v As]) e₁
  have c₂ := (h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
    (Δ₂ := [neg (thr (v + 1) As)]) e₂).negR_inv
  exact ⟨c₁.mono_bounds le_rfl (by omega), c₂.mono_bounds le_rfl (by seq_arith)⟩

@[blueprint "aux:arithimpl-ind-decseq-thr-of-count"
  (statement := /-- \emph{With a known count every threshold is decided.} For a list
    $\mathbf A$ of total size $\le L$: from $\Rightarrow T_v(\mathbf A)$ (size $s_1$) and
    $T_{v+1}(\mathbf A)\Rightarrow$ (size $s_2$), for every $u$:
    $\mathrm{dec}_{u\le v}(T_u(\mathbf A))$ with size $4\,(s_1+s_2+63(L+1)^4)$ (monotonicity
    in the index and one cut). -/)]
theorem Derives.decSeq_thr_of_count {As : List (Formula V)} {v L : ℕ}
    (h₁ : Derives hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Derives hyps d s₂ ([thr (v + 1) As] ⟹ [])) (hL : sizeList As ≤ L) (u : ℕ) :
    Derives hyps d (4 * (s₁ + s₂ + 63 * (L + 1) ^ 4)) (decSeq (u ≤ v) (thr u As)) := by
  have hdp : depthList As + 1 ≤ d := by
    have := h₁.depth_le
    seq_arith
  have hmono : ∀ {i j : ℕ}, i ≤ j →
      Derives hyps d (63 * (L + 1) ^ 4) ([thr j As] ⟹ [thr i As]) := fun h =>
    (Derives.thr_mono As h).mono_bounds hdp
      (Nat.mul_le_mul_left 63 (Nat.pow_le_pow_left (by omega) 4))
  by_cases hu : u ≤ v
  · exact Derives.decSeq_of_pos hu
      ((h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr u As])
        (hmono hu)).mono_bounds le_rfl (by omega))
  · exact Derives.decSeq_of_neg hu
      (((hmono (i := v + 1) (j := u) (by omega)).cut_append_le (Γ₁ := [thr u As]) (Δ₁ := [])
        (Γ₂ := []) (Δ₂ := []) h₂).mono_bounds le_rfl (by omega))

@[blueprint "aux:arithimpl-ind-decseq-subst-count"
  (statement := /-- \emph{Evaluation in a counting state.} Let $\mathbf A$ be a list of total
    size $\le L$ and of depth $<e$, and $C$ a formula over the atoms $u\in\mathbb N$ with
    $|C|\le N$, $\mathrm{dp}(C)\le k$. From $\Rightarrow T_v(\mathbf A)$ (size $s_1$) and
    $T_{v+1}(\mathbf A)\Rightarrow$ (size $s_2$): the instance of $C$ at the thresholds,
    $C[u\mapsto T_u(\mathbf A)]$, is decided with the truth value of $C$ under
    $u\mapsto(u\le v)$, with depth $d\ge e+\max(k,1)$ and size
    $N\cdot4(s_1+s_2+63(L+1)^4)+200\,N^6(L+2)$. (Exact counts and the formulas
    $\mathrm{Mod}_{q,r}(\mathbf A)$ are such instances.) -/)]
theorem Derives.decSeq_subst_count (As : List (Formula V)) (C : Formula ℕ) {v L e N k : ℕ}
    (h₁ : Derives hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Derives hyps d s₂ ([thr (v + 1) As] ⟹ [])) (hL : sizeList As ≤ L)
    (he : depthList As + 1 ≤ e) (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d) :
    Derives hyps d (N * (4 * (s₁ + s₂ + 63 * (L + 1) ^ 4)) + 200 * N ^ 6 * (L + 1 + 1))
      (decSeq (C.eval (fun u => decide (u ≤ v)) = true) (C.subst fun u => thr u As)) :=
  Derives.decSeq_subst (fun u => u ≤ v) (fun u => thr u As) C
    (fun u _ => Derives.decSeq_thr_of_count h₁ h₂ hL u)
    (fun u _ => ⟨by seq_arith, by seq_arith⟩) hC hd

@[blueprint "aux:arithimpl-ind-count-range"
  (statement := /-- \emph{Counting an indexed family of decided formulas.} Let
    $E_0,\dots,E_{m-1}$ be formulas with $\mathrm{dec}_{\pi(a)}(E_a)$ derivable with size $t$,
    and let the list $\mathbf A'=E_0,\dots,E_{m-1},\mathbf A$ have depth $<d$ and size
    $\le S$. With $\xi=\#\{a<m:\pi(a)\}$: from $\Rightarrow T_v(\mathbf A)$ (size $s_1$) and
    $T_{v+1}(\mathbf A)\Rightarrow$ (size $s_2$): $\Rightarrow T_{v+\xi}(\mathbf A')$ with
    size $s_1+m\,w$ and $T_{v+\xi+1}(\mathbf A')\Rightarrow$ with size $s_2+m\,w$,
    $w=t+48(S+1)^3+15(2S+3)$. -/)]
theorem Derives.count_thr_range_decSeq (E : ℕ → Formula V) (π : ℕ → Prop) [DecidablePred π]
    (m : ℕ) (As : List (Formula V)) {v S : ℕ}
    (hE : ∀ a < m, Derives hyps d t (decSeq (π a) (E a)))
    (h₁ : Derives hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Derives hyps d s₂ ([thr (v + 1) As] ⟹ []))
    (hd : depthList ((List.range m).map E ++ As) + 1 ≤ d)
    (hS : sizeList ((List.range m).map E ++ As) ≤ S) :
    Derives hyps d (s₁ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (v + (List.range m).countP fun a => decide (π a))
          ((List.range m).map E ++ As)]) ∧
      Derives hyps d (s₂ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (v + ((List.range m).countP fun a => decide (π a)) + 1)
          ((List.range m).map E ++ As)] ⟹ []) := by
  have e₁ : ((List.range m).map fun a => (E a, decide (π a))).map Prod.fst =
      (List.range m).map E := by
    rw [List.map_map]
    rfl
  have e₂ : ((List.range m).map fun a => (E a, decide (π a))).countP (·.2) =
      (List.range m).countP fun a => decide (π a) := by
    rw [List.countP_map]
    rfl
  have key := Derives.count_thr_append ((List.range m).map fun a => (E a, decide (π a))) As
    (v := v) (t := t) (S := S)
    (fun p hp => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      exact (hE a (List.mem_range.1 ha)).decSeq_congr (by simp))
    h₁ h₂ (by rwa [e₁]) (by rwa [e₁])
  rw [e₁, e₂, List.length_map, List.length_range] at key
  exact key

@[blueprint "aux:arithimpl-ind-count-replicate"
  (statement := /-- \emph{Counting copies of a decided formula.} Let
    $\mathrm{dec}_p(F)$ be derivable with size $t$, and let the list $\mathbf A'$ of $c$
    copies of $F$ followed by $\mathbf A$ have depth $<d$ and size $\le S$. With $\xi=c$ if
    $p$ and $\xi=0$ otherwise: from $\Rightarrow T_v(\mathbf A)$ (size $s_1$) and
    $T_{v+1}(\mathbf A)\Rightarrow$ (size $s_2$): $\Rightarrow T_{v+\xi}(\mathbf A')$ with
    size $s_1+c\,w$ and $T_{v+\xi+1}(\mathbf A')\Rightarrow$ with size $s_2+c\,w$,
    $w=t+48(S+1)^3+15(2S+3)$. -/)]
theorem Derives.count_thr_replicate_decSeq (F : Formula V) {p : Prop} {_ : Decidable p}
    (c : ℕ)
    (As : List (Formula V)) {v S : ℕ} (hF : Derives hyps d t (decSeq p F))
    (h₁ : Derives hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Derives hyps d s₂ ([thr (v + 1) As] ⟹ []))
    (hd : depthList (List.replicate c F ++ As) + 1 ≤ d)
    (hS : sizeList (List.replicate c F ++ As) ≤ S) :
    Derives hyps d (s₁ + c * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (v + if p then c else 0) (List.replicate c F ++ As)]) ∧
      Derives hyps d (s₂ + c * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (v + (if p then c else 0) + 1) (List.replicate c F ++ As)] ⟹ []) := by
  have e₁ : (List.replicate c (F, decide p)).map Prod.fst = List.replicate c F :=
    List.map_replicate
  have e₂ : (List.replicate c (F, decide p)).countP (·.2) = if p then c else 0 := by
    rw [List.countP_replicate]
    simp
  have key := Derives.count_thr_append (List.replicate c (F, decide p)) As (v := v) (t := t)
    (S := S)
    (fun q hq => by
      rw [List.eq_of_mem_replicate hq]
      exact hF.decSeq_congr (by simp))
    h₁ h₂ (by rwa [e₁]) (by rwa [e₁])
  rw [e₁, e₂, List.length_replicate] at key
  exact key

end PTK

/-! ### Indicator families -/

namespace ArithImpl

variable {V : Type u} {ρ : ℕ → Formula V} {k : ℕ}

@[blueprint "aux:arithimpl-ind-mem-onehotseqs"
  (statement := /-- A sequent belongs to $\mathrm{OneHot}_k(\rho)$ iff it is the cover
    $\Rightarrow\rho_0,\dots,\rho_{k-1}$ or an exclusion $\rho_j,\rho_i\Rightarrow$ with
    $j<i<k$. -/)]
theorem mem_oneHotSeqs {S : Sequent V} :
    S ∈ oneHotSeqs ρ k ↔
      S = ([] ⟹ (List.range k).map ρ) ∨ ∃ i < k, ∃ j < i, S = ([ρ j, ρ i] ⟹ []) := by
  simp only [oneHotSeqs, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨i, hi, j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, j, hj, rfl⟩
  · rintro (h | ⟨i, hi, j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, hi, j, hj, rfl⟩

@[blueprint "aux:arithimpl-ind-length-onehotseqs"
  (statement := /-- The list $\mathrm{OneHot}_k(\rho)$ has at most $k^2+1$ sequents. -/)]
theorem length_oneHotSeqs_le (ρ : ℕ → Formula V) (k : ℕ) :
    (oneHotSeqs ρ k).length ≤ k * k + 1 := by
  have key : ((List.range k).flatMap fun i =>
      (List.range i).map fun j => [ρ j, ρ i] ⟹ ([] : List (Formula V))).length ≤ k * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
        List.length_range]
      nlinarith
  simp only [oneHotSeqs, List.length_cons]
  omega

@[blueprint "aux:arithimpl-ind-onehotseqs-bdd"
  (statement := /-- If the formulas $\rho_r$, $r<k\le m$, have size $\le M$ and depth $\le e$,
    every sequent of $\mathrm{OneHot}_k(\rho)$ has size $\le(m+2)M+1$ and depth $\le e$. -/)]
theorem oneHotSeqs_bdd {m M e : ℕ} (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e)
    (hm : k ≤ m) : ∀ P ∈ oneHotSeqs ρ k, P.size ≤ (m + 2) * M + 1 ∧ P.depth ≤ e := by
  intro P hP
  have hmul : (m + 2) * M = m * M + 2 * M := Nat.add_mul m 2 M
  rcases mem_oneHotSeqs.1 hP with rfl | ⟨i, hi, j, hj, rfl⟩
  · have h := sizeList_depthList_range_map_le (X := ρ) (n := k) (M := M) (e := e) hρ le_rfl
    have h2 : k * M ≤ m * M := Nat.mul_le_mul_right M hm
    exact ⟨by seq_arith, by seq_arith⟩
  · have h1 := hρ i hi
    have h2 := hρ j (hj.trans hi)
    exact ⟨by seq_arith, by seq_arith⟩

end ArithImpl

namespace PTK

open ArithImpl

variable {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ t : ℕ} {ρ ρ' : ℕ → Formula V}
  {k : ℕ} {Ps : List (Sequent V)}

@[blueprint "aux:arithimpl-ind-onehot-intro"
  (statement := /-- From the cover $\Rightarrow\rho_0,\dots,\rho_{k-1}$ (size $s_1$) and the
    exclusions $\rho_j,\rho_i\Rightarrow$, $j<i<k$ (size $s_2$): each sequent of
    $\mathrm{OneHot}_k(\rho)$ with size $s_1+s_2$. -/)]
theorem DerivesEach.oneHotSeqs_intro
    (hcover : Derives hyps d s₁ ([] ⟹ (List.range k).map ρ))
    (hexcl : ∀ i < k, ∀ j < i, Derives hyps d s₂ ([ρ j, ρ i] ⟹ [])) :
    DerivesEach hyps d (s₁ + s₂) (oneHotSeqs ρ k) := by
  intro P hP
  rcases mem_oneHotSeqs.1 hP with rfl | ⟨i, hi, j, hj, rfl⟩
  · exact hcover.mono_bounds le_rfl (Nat.le_add_right _ _)
  · exact (hexcl i hi j hj).mono_bounds le_rfl (Nat.le_add_left _ _)

@[blueprint "aux:arithimpl-ind-onehot-cover"
  (statement := /-- From $\mathrm{OneHot}_k(\rho)$: the cover
    $\Rightarrow\rho_0,\dots,\rho_{k-1}$. -/)]
theorem DerivesEach.oneHot_cover (h : DerivesEach hyps d s (oneHotSeqs ρ k)) :
    Derives hyps d s ([] ⟹ (List.range k).map ρ) :=
  h _ (mem_oneHotSeqs.2 (Or.inl rfl))

@[blueprint "aux:arithimpl-ind-onehot-excl"
  (statement := /-- From $\mathrm{OneHot}_k(\rho)$ and $j<i<k$: the exclusion
    $\rho_j,\rho_i\Rightarrow$. -/)]
theorem DerivesEach.oneHot_excl (h : DerivesEach hyps d s (oneHotSeqs ρ k)) {i j : ℕ}
    (hj : j < i) (hi : i < k) : Derives hyps d s ([ρ j, ρ i] ⟹ []) :=
  h _ (mem_oneHotSeqs.2 (Or.inr ⟨i, hi, j, hj, rfl⟩))

@[blueprint "aux:arithimpl-ind-onehot-excl-ne"
  (statement := /-- From $\mathrm{OneHot}_k(\rho)$ (size $s$) and $i\ne j$, $i,j<k$: the
    exclusion $\rho_i,\rho_j\Rightarrow$ in this order, with size $2s$ (an exchange if
    $j<i$). -/)]
theorem DerivesEach.oneHot_excl_ne (h : DerivesEach hyps d s (oneHotSeqs ρ k)) {i j : ℕ}
    (hij : i ≠ j) (hi : i < k) (hj : j < k) : Derives hyps d (2 * s) ([ρ i, ρ j] ⟹ []) := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact (h.oneHot_excl hlt hj).mono_bounds le_rfl (by omega)
  · have h0 := h.oneHot_excl hgt hi
    have hdp := h0.depth_le
    have hsz := h0.size_le
    exact (h0.weaken_le (Γ' := [ρ i, ρ j]) (Δ' := []) (by simp) (List.Subset.refl _)
      (by seq_arith) (L := s) (by seq_arith)).mono_bounds le_rfl (by omega)

@[blueprint "aux:arithimpl-ind-onehot-refute"
  (statement := /-- \emph{In the case $\Rightarrow\rho_b$ every other member is refuted.}
    From $\mathrm{OneHot}_k(\rho)$ (size $s$) and $\Rightarrow\rho_b$ (size $t$), for
    $r\ne b$, $r,b<k$: $\rho_r\Rightarrow$ with size $4(t+2s)$ (one cut with an
    exclusion). -/)]
theorem DerivesEach.oneHot_refute (h : DerivesEach hyps d s (oneHotSeqs ρ k)) {b r : ℕ}
    (hb : Derives hyps d t ([] ⟹ [ρ b])) (hbk : b < k) (hrk : r < k) (hne : r ≠ b) :
    Derives hyps d (4 * (t + 2 * s)) ([ρ r] ⟹ []) :=
  hb.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [ρ r]) (Δ₂ := [])
    (h.oneHot_excl_ne (Ne.symm hne) hbk hrk)

@[blueprint "aux:arithimpl-ind-onehot-decseq"
  (statement := /-- \emph{The decided state of an indicator family.} From
    $\mathrm{OneHot}_k(\rho)$ (size $s$) and $\Rightarrow\rho_b$ (size $t$), $b<k$: for every
    $r<k$, $\mathrm{dec}_{r=b}(\rho_r)$ with size $4(t+2s)$. -/)]
theorem DerivesEach.oneHot_decSeq (h : DerivesEach hyps d s (oneHotSeqs ρ k)) {b : ℕ}
    (hb : Derives hyps d t ([] ⟹ [ρ b])) (hbk : b < k) {r : ℕ} (hrk : r < k) :
    Derives hyps d (4 * (t + 2 * s)) (decSeq (r = b) (ρ r)) := by
  by_cases hr : r = b
  · subst hr
    exact Derives.decSeq_of_pos rfl (hb.mono_bounds le_rfl (by omega))
  · exact Derives.decSeq_of_neg hr (h.oneHot_refute hb hbk hrk hr)

@[blueprint "aux:arithimpl-ind-onehot-of-hyps"
  (statement := /-- If the sequents of $\mathrm{OneHot}_k(\rho)$ are in $\mathcal H$ and the
    formulas $\rho_r$, $r<k\le m$, have size $\le M$ and depth $\le e$, each of them is
    derivable from $\mathcal H$ with depth $e$ and size $(m+2)M+1$. -/)]
theorem DerivesEach.oneHotSeqs_of_hyps {m M e : ℕ} (hmem : ∀ P ∈ oneHotSeqs ρ k, P ∈ hyps)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hm : k ≤ m) :
    DerivesEach hyps e ((m + 2) * M + 1) (oneHotSeqs ρ k) :=
  DerivesEach.of_hyps hmem (fun P hP => (oneHotSeqs_bdd hρ hm P hP).2)
    fun P hP => (oneHotSeqs_bdd hρ hm P hP).1

@[blueprint "aux:arithimpl-ind-onehot-of-decseq"
  (statement := /-- \emph{A family that is decided as the indicator family of $b$ is an
    indicator family.} If $\mathrm{dec}_{r=b}(\rho_r)$ is derivable with size $t$ for every
    $r<k$, with $b<k\le m$ and $\rho_r$ of size $\le M$ and depth $\le d$, then each sequent of
    $\mathrm{OneHot}_k(\rho)$ is derivable with size $t+(m+2)M+1$ (weakenings of
    $\Rightarrow\rho_b$ and of the refutations). -/)]
theorem DerivesEach.oneHotSeqs_of_decSeq {b m M : ℕ}
    (hst : ∀ r < k, Derives hyps d t (decSeq (r = b) (ρ r))) (hbk : b < k)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ d) (hm : k ≤ m) :
    DerivesEach hyps d (t + ((m + 2) * M + 1)) (oneHotSeqs ρ k) := by
  intro P hP
  have hbd := oneHotSeqs_bdd hρ hm P hP
  rcases mem_oneHotSeqs.1 hP with rfl | ⟨i, hi, j, hj, rfl⟩
  · exact ((hst b hbk).of_decSeq_pos rfl).weaken_le (List.nil_subset _)
      (by
        intro A hA
        rw [List.mem_singleton.1 hA]
        exact List.mem_map_of_mem (List.mem_range.2 hbk)) hbd.2 hbd.1
  · by_cases hjb : j = b
    · exact ((hst i hi).of_decSeq_neg (by omega)).weaken_le (by simp) (List.Subset.refl _)
        hbd.2 hbd.1
    · exact ((hst j (hj.trans hi)).of_decSeq_neg hjb).weaken_le (by simp)
        (List.Subset.refl _) hbd.2 hbd.1

@[blueprint "aux:arithimpl-ind-by-cases-onehot"
  (statement := /-- \emph{Flat case distinction over an indicator family.} If each sequent of
    $\mathrm{OneHot}_k(\rho)$ is derivable with size $s_0$ and, for every $b<k$, each sequent
    of $L$ is derivable from $\mathcal H\cup\{\Rightarrow\rho_b\}$ with size $t$, then each
    sequent of $L$ is derivable from $\mathcal H$ with size
    $s_0+(m+1)(t\,(3M+9)+6mM)$, for $1\le k\le m$ and $|\rho_r|\le M$. -/)]
theorem DerivesEach.by_cases_oneHot (ρ : ℕ → Formula V) {m M s₀ : ℕ}
    (hone : DerivesEach hyps d s₀ (oneHotSeqs ρ k))
    (hcase : ∀ b < k, DerivesEach (insert ([] ⟹ [ρ b]) hyps) d t Ps)
    (hk : 0 < k) (hm : k ≤ m) (hM : ∀ r < k, (ρ r).size ≤ M) :
    DerivesEach hyps d (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps :=
  DerivesEach.by_cases_range ρ hone.oneHot_cover hcase hk hm hM

@[blueprint "aux:arithimpl-ind-case-state"
  (statement := /-- \emph{The decided state in a case of an indicator family.} If each
    sequent of $\mathrm{OneHot}_k(\rho)$ is derivable from $\mathcal H$ with size $s_0$ and
    $|\rho_r|\le M$ for $r<k$, then from $\mathcal H\cup\{\Rightarrow\rho_b\}$, $b<k$:
    $\mathrm{dec}_{r=b}(\rho_r)$ for every $r<k$, with size $4(M+1+2s_0)$. -/)]
theorem DerivesEach.oneHot_case_decSeq {M s₀ : ℕ}
    (hone : DerivesEach hyps d s₀ (oneHotSeqs ρ k)) (hM : ∀ r < k, (ρ r).size ≤ M) {b : ℕ}
    (hbk : b < k) {r : ℕ} (hrk : r < k) :
    Derives (insert ([] ⟹ [ρ b]) hyps) d (4 * (M + 1 + 2 * s₀)) (decSeq (r = b) (ρ r)) := by
  have hdp : (ρ b).depth ≤ d := by
    have h1 := hone.oneHot_cover.depth_le
    have h2 := depth_le_depthList (List.mem_map_of_mem (f := ρ) (List.mem_range.2 hbk))
    seq_arith
  have hb : Derives (insert ([] ⟹ [ρ b]) hyps) d (M + 1) ([] ⟹ [ρ b]) :=
    Derives.hyp_le (Set.mem_insert _ _) (by seq_arith)
      (by
        have := hM b hbk
        seq_arith)
  exact (hone.mono_hyps (Set.subset_insert _ _)).oneHot_decSeq hb hbk hrk

@[blueprint "aux:arithimpl-ind-by-cases-onehot-decseq"
  (statement := /-- \emph{Flat case distinction over an indicator family, with the decided
    state.} As the flat case distinction, but the derivation of the case $b$ may use that
    every member is decided: $\mathrm{dec}_{r=b}(\rho_r)$ for $r<k$, derivable from
    $\mathcal H\cup\{\Rightarrow\rho_b\}$ with size $4(M+1+2s_0)$. -/)]
theorem DerivesEach.by_cases_oneHot_decSeq (ρ : ℕ → Formula V) {m M s₀ : ℕ}
    (hone : DerivesEach hyps d s₀ (oneHotSeqs ρ k)) (hM : ∀ r < k, (ρ r).size ≤ M)
    (hk : 0 < k) (hm : k ≤ m)
    (hcase : ∀ b < k,
      (∀ r < k, Derives (insert ([] ⟹ [ρ b]) hyps) d (4 * (M + 1 + 2 * s₀))
        (decSeq (r = b) (ρ r))) → DerivesEach (insert ([] ⟹ [ρ b]) hyps) d t Ps) :
    DerivesEach hyps d (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps :=
  DerivesEach.by_cases_oneHot ρ hone
    (fun b hb => hcase b hb fun _ hr => hone.oneHot_case_decSeq hM hb hr) hk hm hM

@[blueprint "aux:arithimpl-ind-by-cases-onehot-two"
  (statement := /-- \emph{Flat case distinction over two indicator families.} If each sequent
    of $\mathrm{OneHot}_{k_1}(\rho)$ and of $\mathrm{OneHot}_{k_2}(\rho')$ is derivable (sizes
    $s_1,s_2$) and, for all $a<k_1$, $b<k_2$, each sequent of $L$ is derivable from
    $\mathcal H\cup\{\Rightarrow\rho_a,\ \Rightarrow\rho'_b\}$ with size $t$, then each sequent
    of $L$ is derivable from $\mathcal H$ with size
    $s_1+(m_1+1)((s_2+(m_2+1)(t(3M+9)+6m_2M))(3M+9)+6m_1M)$. -/)]
theorem DerivesEach.by_cases_oneHot₂ (ρ ρ' : ℕ → Formula V) {k₁ k₂ m₁ m₂ M : ℕ}
    (h₁ : DerivesEach hyps d s₁ (oneHotSeqs ρ k₁))
    (h₂ : DerivesEach hyps d s₂ (oneHotSeqs ρ' k₂))
    (hcase : ∀ a < k₁, ∀ b < k₂,
      DerivesEach (insert ([] ⟹ [ρ' b]) (insert ([] ⟹ [ρ a]) hyps)) d t Ps)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : k₁ ≤ m₁) (hm₂ : k₂ ≤ m₂)
    (hρ : ∀ r < k₁, (ρ r).size ≤ M) (hρ' : ∀ r < k₂, (ρ' r).size ≤ M) :
    DerivesEach hyps d (s₁ + (m₁ + 1) *
      ((s₂ + (m₂ + 1) * (t * (3 * M + 9) + 6 * (m₂ * M))) * (3 * M + 9) + 6 * (m₁ * M))) Ps :=
  DerivesEach.by_cases_range₂ ρ ρ' h₁.oneHot_cover h₂.oneHot_cover hcase hk₁ hk₂ hm₁ hm₂ hρ hρ'

@[blueprint "aux:arithimpl-ind-by-cases-onehot-two-decseq"
  (statement := /-- \emph{Flat case distinction over two indicator families, with the decided
    states.} As the flat case distinction over two families, but the derivation of the case
    $(a,b)$ may use $\mathrm{dec}_{r=a}(\rho_r)$ ($r<k_1$, size $4(M+1+2s_1)$) and
    $\mathrm{dec}_{r=b}(\rho'_r)$ ($r<k_2$, size $4(M+1+2s_2)$). -/)]
theorem DerivesEach.by_cases_oneHot₂_decSeq (ρ ρ' : ℕ → Formula V) {k₁ k₂ m₁ m₂ M : ℕ}
    (h₁ : DerivesEach hyps d s₁ (oneHotSeqs ρ k₁))
    (h₂ : DerivesEach hyps d s₂ (oneHotSeqs ρ' k₂))
    (hρ : ∀ r < k₁, (ρ r).size ≤ M) (hρ' : ∀ r < k₂, (ρ' r).size ≤ M)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : k₁ ≤ m₁) (hm₂ : k₂ ≤ m₂)
    (hcase : ∀ a < k₁, ∀ b < k₂,
      (∀ r < k₁, Derives (insert ([] ⟹ [ρ' b]) (insert ([] ⟹ [ρ a]) hyps)) d
        (4 * (M + 1 + 2 * s₁)) (decSeq (r = a) (ρ r))) →
      (∀ r < k₂, Derives (insert ([] ⟹ [ρ' b]) (insert ([] ⟹ [ρ a]) hyps)) d
        (4 * (M + 1 + 2 * s₂)) (decSeq (r = b) (ρ' r))) →
      DerivesEach (insert ([] ⟹ [ρ' b]) (insert ([] ⟹ [ρ a]) hyps)) d t Ps) :
    DerivesEach hyps d (s₁ + (m₁ + 1) *
      ((s₂ + (m₂ + 1) * (t * (3 * M + 9) + 6 * (m₂ * M))) * (3 * M + 9) + 6 * (m₁ * M))) Ps :=
  DerivesEach.by_cases_oneHot₂ ρ ρ' h₁ h₂
    (fun a ha b hb => hcase a ha b hb
      (fun _ hr => (h₁.oneHot_case_decSeq hρ ha hr).mono_hyps (Set.subset_insert _ _))
      (fun _ hr => (h₂.mono_hyps (Set.subset_insert _ _)).oneHot_case_decSeq hρ' hb hr))
    hk₁ hk₂ hm₁ hm₂ hρ hρ'

end PTK

/-! ### Tables on indicator families: locality, substitution, semantics, bounds -/

namespace ArithImpl

variable {V : Type u} {W : Type v}

@[blueprint "aux:arithimpl-ind-sizelist-flatmap"
  (statement := /-- If each of the lists $f(x)$, $x\in l$, has total size $\le B$, their
    concatenation has total size $\le|l|\cdot B$. -/)]
theorem sizeList_flatMap_le {ι : Type*} (l : List ι) (f : ι → List (Formula V)) {B : ℕ}
    (h : ∀ x ∈ l, sizeList (f x) ≤ B) : sizeList (l.flatMap f) ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.flatMap_cons, sizeList_append, List.length_cons, Nat.succ_mul]
    omega

@[blueprint "aux:arithimpl-ind-length-flatmap"
  (statement := /-- If each of the lists $f(x)$, $x\in l$, has at most $B$ entries, their
    concatenation has at most $|l|\cdot B$ entries. -/)]
theorem length_flatMap_le {ι : Type*} {α : Type*} (l : List ι) (f : ι → List α) {B : ℕ}
    (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

@[blueprint "aux:arithimpl-ind-length-flatmap-onehot"
  (statement := /-- For a list $\mathbf q$ of numbers $\le m$, the list of the sequents
    $\mathrm{OneHot}_q(\rho^{(q)})$, $q\in\mathbf q$ (the hypotheses of the laws about the
    reconstruction), has at most $|\mathbf q|\,(m^2+1)$ sequents. -/)]
theorem length_flatMap_oneHotSeqs_le (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) {m : ℕ}
    (h : ∀ q ∈ qs, q ≤ m) :
    (qs.flatMap fun q => oneHotSeqs (ρ q) q).length ≤ qs.length * (m * m + 1) :=
  length_flatMap_le qs _ fun q hq => (length_oneHotSeqs_le (ρ q) q).trans
    (Nat.add_le_add_right (Nat.mul_le_mul (h q hq) (h q hq)) 1)

/-! #### The selected constant and the unary form -/

@[blueprint "aux:arithimpl-ind-selseq-congr"
  (statement := /-- \emph{Locality:} $\mathrm{sel}_w(\rho)$ depends on the members $\rho_r$,
    $r<k$, only (as a formula). -/)]
theorem selSeq_congr_fam {k : ℕ} {ρ ρ' : ℕ → Formula V} (h : ∀ r < k, ρ r = ρ' r)
    (w : ℕ → ℕ) (i : ℕ) : selSeq k w ρ i = selSeq k w ρ' i :=
  congrArg Formula.or
    (List.map_congr_left fun r hr => h r (List.mem_range.1 (List.mem_filter.1 hr).1))

@[blueprint "aux:arithimpl-ind-geind-congr"
  (statement := /-- \emph{Locality:} $(f(\rho)\ge a)$ depends on the members $\rho_r$, $r<k$,
    only. -/)]
theorem geInd_congr_fam {k : ℕ} {ρ ρ' : ℕ → Formula V} (h : ∀ r < k, ρ r = ρ' r)
    (f : ℕ → ℕ) (a : ℕ) : geInd k f ρ a = geInd k f ρ' a :=
  congrArg Formula.or
    (List.map_congr_left fun r hr => h r (List.mem_range.1 (List.mem_filter.1 hr).1))

@[blueprint "aux:arithimpl-ind-size-selseq"
  (statement := /-- If the formulas $\rho_r$, $r<k$, have size $\le M$, the bits of
    $\mathrm{sel}_w(\rho)$ have size $\le kM+1$. -/)]
theorem indSize_selSeq_le {ρ : ℕ → Formula V} {k M : ℕ} (h : ∀ r < k, (ρ r).size ≤ M)
    (w : ℕ → ℕ) (i : ℕ) : (selSeq k w ρ i).size ≤ k * M + 1 := by
  have h1 := sizeList_map_le ((List.range k).filter fun r => (w r).testBit i) ρ (M := M)
    fun r hr => h r (List.mem_range.1 (List.mem_filter.1 hr).1)
  have h2 : ((List.range k).filter fun r => (w r).testBit i).length ≤ k :=
    (List.length_filter_le _ _).trans (by simp)
  have h3 := Nat.mul_le_mul_right M h2
  rw [selSeq, Formula.size_thr]
  omega

@[blueprint "aux:arithimpl-ind-size-geind"
  (statement := /-- If the formulas $\rho_r$, $r<k$, have size $\le M$, the formulas
    $(f(\rho)\ge a)$ have size $\le kM+1$. -/)]
theorem indSize_geInd_le {ρ : ℕ → Formula V} {k M : ℕ} (h : ∀ r < k, (ρ r).size ≤ M)
    (f : ℕ → ℕ) (a : ℕ) : (geInd k f ρ a).size ≤ k * M + 1 := by
  have h1 := sizeList_map_le ((List.range k).filter fun r => a ≤ f r) ρ (M := M)
    fun r hr => h r (List.mem_range.1 (List.mem_filter.1 hr).1)
  have h2 : ((List.range k).filter fun r => a ≤ f r).length ≤ k :=
    (List.length_filter_le _ _).trans (by simp)
  have h3 := Nat.mul_le_mul_right M h2
  rw [geInd, Formula.size_thr]
  omega

/-! #### The product and the shift of indicator families -/

@[blueprint "aux:arithimpl-ind-mulind-congr"
  (statement := /-- \emph{Locality:} $(\pi\cdot_q\rho)_r$ depends on the members $\pi_a$,
    $\rho_b$, $a,b<q$, only. -/)]
theorem mulInd_congr_fam {q : ℕ} {π π' ρ ρ' : ℕ → Formula V} (hπ : ∀ a < q, π a = π' a)
    (hρ : ∀ b < q, ρ b = ρ' b) (r : ℕ) : mulInd q π ρ r = mulInd q π' ρ' r :=
  congrArg Formula.or (List.flatMap_congr fun a ha =>
    List.map_congr_left fun b hb => by
      rw [hπ a (List.mem_range.1 ha), hρ b (List.mem_range.1 (List.mem_filter.1 hb).1)])

@[simp, blueprint "aux:arithimpl-ind-mulind-subst"
  (statement := /-- $(\pi\cdot_q\rho)_r\,\theta=(\pi\theta\cdot_q\rho\theta)_r$. -/)]
theorem mulInd_subst (θ : V → Formula W) (q : ℕ) (π ρ : ℕ → Formula V) (r : ℕ) :
    (mulInd q π ρ r).subst θ =
      mulInd q (fun a => (π a).subst θ) (fun b => (ρ b).subst θ) r := by
  simp only [mulInd, subst_thr, List.map_flatMap, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.length_cons, List.length_nil]
  rfl

@[simp, blueprint "aux:arithimpl-ind-shiftind-subst"
  (statement := /-- $(\rho\oplus_qd)_r\,\theta=(\rho\theta\oplus_qd)_r$. -/)]
theorem shiftInd_subst (θ : V → Formula W) (q d : ℕ) (ρ : ℕ → Formula V) (r : ℕ) :
    (shiftInd q d ρ r).subst θ = shiftInd q d (fun r => (ρ r).subst θ) r := rfl

@[blueprint "aux:arithimpl-ind-eval-mulind"
  (statement := /-- If $\pi,\rho$ are indicator families of $a_0,b_0<q$ under $\sigma$, the
    formula $(\pi\cdot_q\rho)_r$ is true under $\sigma$ iff $a_0b_0\bmod q=r$. -/)]
theorem eval_mulInd {σ : V → Bool} {π ρ : ℕ → Formula V} {q a₀ b₀ : ℕ}
    (hπ : IsInd σ π q a₀) (hρ : IsInd σ ρ q b₀) (ha : a₀ < q) (hb : b₀ < q) (r : ℕ) :
    (mulInd q π ρ r).eval σ = decide (a₀ * b₀ % q = r) := by
  rw [mulInd, Formula.eval_or, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨A, ⟨a, ha', b, ⟨hb', hab⟩, rfl⟩, hA⟩
    rw [eval_and_pair, Bool.and_eq_true, hπ a ha', hρ b hb', decide_eq_true_eq,
      decide_eq_true_eq] at hA
    rw [← hA.1, ← hA.2]
    exact hab
  · intro h
    refine ⟨_, ⟨a₀, ha, b₀, ⟨hb, h⟩, rfl⟩, ?_⟩
    rw [eval_and_pair, hπ a₀ ha, hρ b₀ hb]
    simp

@[blueprint "aux:arithimpl-ind-size-mulind"
  (statement := /-- If the formulas $\pi_a,\rho_b$, $a,b<q$, have size $\le M$ and depth
    $\le e$, the formulas $(\pi\cdot_q\rho)_r$ have size $\le q^2(2M+1)+1$ and depth
    $\le e+2$. -/)]
theorem size_depth_mulInd_le {π ρ : ℕ → Formula V} {q M e : ℕ}
    (hπ : ∀ a < q, (π a).size ≤ M ∧ (π a).depth ≤ e)
    (hρ : ∀ b < q, (ρ b).size ≤ M ∧ (ρ b).depth ≤ e) (r : ℕ) :
    (mulInd q π ρ r).size ≤ q * (q * (2 * M + 1)) + 1 ∧ (mulInd q π ρ r).depth ≤ e + 2 := by
  constructor
  · have h1 := sizeList_flatMap_le (List.range q)
      (fun a => ((List.range q).filter fun b => a * b % q = r).map fun b =>
        Formula.and [π a, ρ b]) (B := q * (2 * M + 1)) fun a ha => by
        have ha' := hπ a (List.mem_range.1 ha)
        have h2 := sizeList_map_le ((List.range q).filter fun b => a * b % q = r)
          (fun b => Formula.and [π a, ρ b]) (M := 2 * M + 1) fun b hb => by
            have hb' := hρ b (List.mem_range.1 (List.mem_filter.1 hb).1)
            seq_arith
        have h3 : ((List.range q).filter fun b => a * b % q = r).length ≤ q :=
          (List.length_filter_le _ _).trans (by simp)
        exact h2.trans (Nat.mul_le_mul_right _ h3)
    rw [List.length_range] at h1
    rw [mulInd, Formula.size_thr]
    omega
  · rw [mulInd, Formula.depth_thr]
    have key : depthList ((List.range q).flatMap fun a =>
        ((List.range q).filter fun b => a * b % q = r).map fun b =>
          Formula.and [π a, ρ b]) ≤ e + 1 := by
      rw [Formula.depthList_le_iff]
      intro A hA
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hA
      obtain ⟨a, ha, b, ⟨hb, -⟩, rfl⟩ := hA
      have h1 := hπ a ha
      have h2 := hρ b hb
      seq_arith
    omega

@[blueprint "aux:arithimpl-ind-shiftind-index"
  (statement := /-- For $r,b<q$: $(r+q-d\bmod q)\bmod q=b$ iff $r=(b+d)\bmod q$ (the member
    $r$ of $\rho\oplus_qd$ is the member $b$ of $\rho$ iff $r$ is $b$ shifted by $d$). -/)]
theorem shiftInd_index_iff {q d r b : ℕ} (hr : r < q) (hb : b < q) :
    (r + q - d % q) % q = b ↔ r = (b + d) % q := by
  have hc : d % q < q := Nat.mod_lt _ (by omega)
  rw [← Nat.add_mod_mod b d q]
  obtain ⟨c, hcd⟩ : ∃ c, c = d % q := ⟨_, rfl⟩
  rw [← hcd] at hc ⊢
  have e1 : (r + q - c) % q = if c ≤ r then r - c else r + q - c := by
    split_ifs with h
    · rw [show r + q - c = r - c + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have e2 : (b + c) % q = if b + c < q then b + c else b + c - q := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2]
  split_ifs <;> omega

/-! #### The product of residues -/

@[blueprint "aux:arithimpl-ind-prodres-congr"
  (statement := /-- \emph{Locality:} for $q\ge1$ the residue of the product of the families
    $g(x)$, $x\in l$, depends on the members $g(x)_a$, $a<q$, only. -/)]
theorem prodRes_congr_fam {ι : Type*} {q : ℕ} (hq : 0 < q) (l : List ι)
    {g g' : ι → ℕ → Formula V} (h : ∀ x ∈ l, ∀ a < q, g x a = g' x a) (r : ℕ) :
    prodRes q (l.map g) r = prodRes q (l.map g') r := by
  have hz : zeroFlag (l.map g) = zeroFlag (l.map g') := by
    unfold zeroFlag
    rw [List.map_map, List.map_map]
    exact congrArg Formula.or (List.map_congr_left fun x hx => h x hx 0 hq)
  have hb : ∀ x ∈ l, logBlock q (g x) = logBlock q (g' x) := fun x hx =>
    List.map_congr_left fun a _ => geInd_congr_fam (h x hx) _ _
  have hl : logList q (l.map g) = logList q (l.map g') := by
    unfold logList
    rw [List.flatMap_map, List.flatMap_map]
    exact List.flatMap_congr hb
  unfold prodRes
  rw [hz, hl]

/-- The size bound of the residue of a product of at most `n` families modulo `q ≤ n` whose
members have size at most `M`. -/
@[blueprint "aux:arithimpl-ind-prodressize"
  (statement := /-- $\mathrm{indProdResSize}(n,M):=(n^2+1)(2n^2(nM+1)+5)+nM+4$: the bound for the
    size of a formula $\pi_r$ of the residue of the product of at most $n$ families modulo
    $q\le n$ with members of size $\le M$. -/)]
def indProdResSize (n M : ℕ) : ℕ := (n * n + 1) * (2 * (n * (n * (n * M + 1))) + 5) + n * M + 4

@[blueprint "aux:arithimpl-ind-polybdd-prodressize"
  (statement := /-- $\mathrm{indProdResSize}$ is polynomially bounded. -/)]
theorem polyBdd_indProdResSize : PolyBdd indProdResSize := by
  unfold indProdResSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_indProdResSize)

@[blueprint "aux:arithimpl-ind-size-prodres"
  (statement := /-- For $1\le q\le m$ and at most $m$ families with members
    $\rho^{(t)}_r$, $r<q$, of size $\le M$ and depth $\le e$: the formulas $\pi_r$ of the
    residue of the product have size $\le\mathrm{indProdResSize}(m,M)$ and depth $\le e+6$. -/)]
theorem size_depth_prodRes_le {q : ℕ} {ρs : List (ℕ → Formula V)} {m M e : ℕ} (hq : 0 < q)
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hl : ρs.length ≤ m)
    (hqm : q ≤ m) (r : ℕ) :
    (prodRes q ρs r).size ≤ indProdResSize m M ∧ (prodRes q ρs r).depth ≤ e + 6 := by
  refine ⟨?_, depth_prodRes_le hq (fun ρ hρ r hr => (h ρ hρ r hr).2) r⟩
  have hqM : q * M ≤ m * M := Nat.mul_le_mul_right M hqm
  have hz : (zeroFlag ρs).size ≤ m * M + 1 := by
    have h1 := sizeList_map_le ρs (fun ρ => ρ 0) (M := M) fun ρ hρ => (h ρ hρ 0 hq).1
    have h2 := Nat.mul_le_mul_right M hl
    rw [zeroFlag, Formula.size_thr]
    omega
  have hblock : ∀ ρ ∈ ρs, sizeList (logBlock q ρ) ≤ m * (m * M + 1) ∧
      (logBlock q ρ).length ≤ m := fun ρ hρ => by
    have h1 := sizeList_map_le (List.range (q - 2))
      (fun a => geInd q (CRT.dlog q) ρ (a + 1)) (M := q * M + 1) fun a _ =>
        indSize_geInd_le (fun r hr => (h ρ hρ r hr).1) _ _
    rw [List.length_range] at h1
    refine ⟨h1.trans (Nat.mul_le_mul (by omega) (by omega)), ?_⟩
    rw [logBlock, List.length_map, List.length_range]
    omega
  have hLs : sizeList (logList q ρs) ≤ m * (m * (m * M + 1)) :=
    (sizeList_flatMap_le ρs (logBlock q) fun ρ hρ => (hblock ρ hρ).1).trans
      (Nat.mul_le_mul_right _ hl)
  have hLl : (logList q ρs).length ≤ m * m :=
    (length_flatMap_le ρs (logBlock q) fun ρ hρ => (hblock ρ hρ).2).trans
      (Nat.mul_le_mul_right _ hl)
  have hmod := size_modIs_le (q - 1) (CRT.dlog q r) (logList q ρs)
  have hmul : ((logList q ρs).length + 1) * (2 * sizeList (logList q ρs) + 5) ≤
      (m * m + 1) * (2 * (m * (m * (m * M + 1))) + 5) := Nat.mul_le_mul (by omega) (by omega)
  unfold prodRes indProdResSize
  split_ifs
  · omega
  · seq_arith

/-! #### The residue indicators, the reduction modulo a constant, the reconstruction -/

@[blueprint "aux:arithimpl-ind-modlist-congr"
  (statement := /-- \emph{Locality:} the weighted list $\mathrm{ml}_q(X;W)$ and the residue
    indicators $[X]^W_q=r$ depend on the bits $X_i$, $i<W$, only. -/)]
theorem resIs_congr_bits {q W : ℕ} {X X' : BitSeq V} (h : ∀ i < W, X i = X' i) (r : ℕ) :
    resIs q X W r = resIs q X' W r := by
  have key : modList q X W = modList q X' W := by
    induction W with
    | zero => rfl
    | succ W ih =>
      rw [modList_succ, modList_succ, h W (Nat.lt_succ_self W),
        ih fun i hi => h i (Nat.lt_succ_of_lt hi)]
  rw [resIs, resIs, key]

/-- The size bound of a residue indicator of `W ≤ n` bits of size at most `M` modulo
`q ≤ n`. -/
@[blueprint "aux:arithimpl-ind-resissize"
  (statement := /-- $\mathrm{indResIsSize}(n,M):=(n^2+1)(2n^2M+5)+1$: the bound for the size of
    a residue indicator $[X]^W_q=r$ with $W,q\le n$ and bits of size $\le M$. -/)]
def indResIsSize (n M : ℕ) : ℕ := (n * n + 1) * (2 * (n * n * M) + 5) + 1

@[blueprint "aux:arithimpl-ind-polybdd-resissize"
  (statement := /-- $\mathrm{indResIsSize}$ is polynomially bounded. -/)]
theorem polyBdd_indResIsSize : PolyBdd indResIsSize := by
  unfold indResIsSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_indResIsSize)

@[blueprint "aux:arithimpl-ind-size-resis"
  (statement := /-- For $1\le q\le m$, $W\le m$ and a bit sequence $X$ whose first $W$ bits
    have size $\le M$ and depth $\le e$: the residue indicators $[X]^W_q=r$ have size
    $\le\mathrm{indResIsSize}(m,M)$ and depth $\le e+4$. -/)]
theorem size_depth_resIs_le {q W m M e : ℕ} {X : BitSeq V} (hq : 0 < q)
    (hX : BitSeq.Bounded X W M e) (hW : W ≤ m) (hqm : q ≤ m) (r : ℕ) :
    (resIs q X W r).size ≤ indResIsSize m M ∧ (resIs q X W r).depth ≤ e + 4 := by
  refine ⟨?_, depth_resIs_le (fun k hk => (hX k hk).2) r⟩
  have h1 := size_resIs_le hq (fun k hk => (hX k hk).1) r
  have h2 : W * q ≤ m * m := Nat.mul_le_mul hW hqm
  have h3 : W * q * M ≤ m * m * M := Nat.mul_le_mul_right M h2
  have h4 : (W * q + 1) * (2 * (W * q * M) + 5) ≤ (m * m + 1) * (2 * (m * m * M) + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold indResIsSize
  omega

@[blueprint "aux:arithimpl-ind-umodc-congr"
  (statement := /-- \emph{Locality:} the bits of $[X]^n_Q$ depend on the bits $X_i$, $i<n$,
    only. -/)]
theorem umodC_congr_bits (Q : ℕ) {n : ℕ} {X X' : BitSeq V} (h : ∀ i < n, X i = X' i)
    (j : ℕ) : umodC Q n X j = umodC Q n X' j := by
  have hg : ∀ c, geC X c n = geC X' c n := fun c => by
    unfold geC ult
    rw [borrow_congr (Y := BitSeq.ofNat c) h fun _ _ => rfl]
  unfold umodC
  split_ifs with hj
  · exact congrArg Formula.or (List.map_congr_left fun i _ => by
      rw [rankIs, rankIs, hg, hg,
        usub_congr (Y := BitSeq.ofNat (i * Q)) (fun k hk => h k (by omega)) fun _ _ => rfl])
  · rfl

/-- The size bound of a bit of the reduction modulo `Q` of `n ≤ m` bits of size at most `M`,
with at most `m` multiples of `Q` below `2^n`. -/
@[blueprint "aux:arithimpl-ind-umodcsize"
  (statement := /-- $\mathrm{indUmodCSize}(m,M):=(m+1)(2m^2(2M+3)+12(M+1)m^2+7)+1$: the bound
    for the size of a bit of $[X]^n_Q$ with $n,\lfloor2^n/Q\rfloor\le m$ and bits of size
    $\le M$. -/)]
def indUmodCSize (m M : ℕ) : ℕ :=
  (m + 1) * (2 * (m ^ 2 * (2 * M + 3)) + 12 * (M + 1) * m ^ 2 + 7) + 1

@[blueprint "aux:arithimpl-ind-polybdd-umodcsize"
  (statement := /-- $\mathrm{indUmodCSize}$ is polynomially bounded. -/)]
theorem polyBdd_indUmodCSize : PolyBdd indUmodCSize := by
  unfold indUmodCSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_indUmodCSize)

@[blueprint "aux:arithimpl-ind-size-umodc"
  (statement := /-- For $n,\lfloor2^n/Q\rfloor\le m$ and a bit sequence $X$ whose first $n$
    bits have size $\le M$ and depth $\le e$, with $M,e\ge1$: every bit of $[X]^n_Q$ has size
    $\le\mathrm{indUmodCSize}(m,M)$ and depth $\le e+10$. -/)]
theorem size_depth_umodC_le {Q n m M e : ℕ} {X : BitSeq V} (hX : BitSeq.Bounded X n M e)
    (hM : 1 ≤ M) (he : 1 ≤ e) (hn : n ≤ m) (hQ : 2 ^ n / Q ≤ m) (j : ℕ) :
    (umodC Q n X j).size ≤ indUmodCSize m M ∧ (umodC Q n X j).depth ≤ e + 10 := by
  refine ⟨?_, depth_umodC_le (fun k hk => (hX k hk).2) he Q j⟩
  have h1 := size_umodC_le (fun k hk => (hX k hk).1) hM Q j
  have h2 : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hn 2
  have h3 : n ^ 2 * (2 * M + 3) ≤ m ^ 2 * (2 * M + 3) := Nat.mul_le_mul_right _ h2
  have h4 : 12 * (M + 1) * n ^ 2 ≤ 12 * (M + 1) * m ^ 2 := Nat.mul_le_mul_left _ h2
  have h5 : (2 ^ n / Q + 1) * (2 * (n ^ 2 * (2 * M + 3)) + 12 * (M + 1) * n ^ 2 + 7) ≤
      (m + 1) * (2 * (m ^ 2 * (2 * M + 3)) + 12 * (M + 1) * m ^ 2 + 7) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold indUmodCSize
  omega

@[blueprint "aux:arithimpl-ind-reconseq-congr"
  (statement := /-- \emph{Locality:} the reconstruction over a basis $\mathbf q$ depends on
    the members $\rho^{(q)}_r$, $q\in\mathbf q$, $r<q$, only. -/)]
theorem reconSeq_congr_fam (qs : List ℕ) {ρ ρ' : ℕ → ℕ → Formula V}
    (h : ∀ q ∈ qs, ∀ r < q, ρ q r = ρ' q r) : reconSeq qs ρ = reconSeq qs ρ' := by
  have key : (qs.map fun q => selSeq q (CRT.crtMul qs q) (ρ q)) =
      qs.map fun q => selSeq q (CRT.crtMul qs q) (ρ' q) :=
    List.map_congr_left fun q hq => funext fun i => selSeq_congr_fam (h q hq) _ i
  rw [reconSeq, reconSeq, reconSum, reconSum, key]

@[blueprint "aux:arithimpl-ind-reconparam-bounds"
  (statement := /-- For a list $\mathbf q$ of positive numbers, the horizon $n_{\mathbf q}$,
    the number of members, every member and $\lfloor2^{n_{\mathbf q}}/Q\rfloor$ are at most
    the size parameter $N_{\mathbf q}$. -/)]
theorem reconParam_bounds {qs : List ℕ} (hpos : ∀ q ∈ qs, 0 < q) :
    reconBits qs ≤ reconParam qs ∧ qs.length ≤ reconParam qs ∧
      (∀ q ∈ qs, q ≤ reconParam qs) ∧ 2 ^ reconBits qs / qs.prod ≤ reconParam qs := by
  have hlen : qs.length ≤ qs.sum := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have h1 := hpos q (by simp)
      have h2 := ih fun q' hq' => hpos q' (by simp [hq'])
      simp only [List.length_cons, List.sum_cons]
      omega
  have hmem : ∀ q ∈ qs, q ≤ qs.sum := fun q hq => List.single_le_sum (by simp) q hq
  unfold reconParam
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ reconBits qs / qs.prod := ⟨_, rfl⟩
  rw [← hD]
  exact ⟨by omega, by omega, fun q hq => (hmem q hq).trans (by omega), by omega⟩

/-- The size bound of a bit of the reconstruction sum over a basis with size parameter at
most `m`, for families whose members have size at most `M`. -/
@[blueprint "aux:arithimpl-ind-reconsumsize"
  (statement := /-- $\mathrm{indReconSumSize}(m,M):=12\,(\ell\,(2\ell(mM+1)+4)+2)\,m^2$ with
    $\ell=m(2m+1)$: the bound for the size of a bit below the horizon of the reconstruction
    sum over a basis with $N_{\mathbf q}\le m$, for members of size $\le M$. -/)]
def indReconSumSize (m M : ℕ) : ℕ :=
  12 * (m * (2 * m + 1) * (2 * (m * (2 * m + 1) * (m * M + 1)) + 4) + 2) * m ^ 2

/-- The size bound of a bit of the reconstruction over a basis with size parameter at most
`m`, for families whose members have size at most `M`. -/
@[blueprint "aux:arithimpl-ind-reconseqsize"
  (statement := /-- $\mathrm{indReconSeqSize}(m,M):=\mathrm{indUmodCSize}(m,
    \mathrm{indReconSumSize}(m,M))$: the bound for the size of a bit of the reconstruction over
    a basis with $N_{\mathbf q}\le m$, for members of size $\le M$. -/)]
def indReconSeqSize (m M : ℕ) : ℕ := indUmodCSize m (indReconSumSize m M)

@[blueprint "aux:arithimpl-ind-polybdd-reconsumsize"
  (statement := /-- $\mathrm{indReconSumSize}$ is polynomially bounded. -/)]
theorem polyBdd_indReconSumSize : PolyBdd indReconSumSize := by
  unfold indReconSumSize
  poly_bdd

@[blueprint "aux:arithimpl-ind-polybdd-reconseqsize"
  (statement := /-- $\mathrm{indReconSeqSize}$ is polynomially bounded. -/)]
theorem polyBdd_indReconSeqSize : PolyBdd indReconSeqSize :=
  polyBdd_indUmodCSize.comp PolyBdd.fst polyBdd_indReconSumSize

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_indReconSumSize)

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_indReconSeqSize)

@[blueprint "aux:arithimpl-ind-size-reconseq"
  (statement := /-- For a list $\mathbf q$ of positive numbers with $N_{\mathbf q}\le m$ and
    families with members $\rho^{(q)}_r$ ($q\in\mathbf q$, $r<q$) of size $\le M$ and depth
    $\le e$: every bit of the reconstruction sum below the horizon has size
    $\le\mathrm{indReconSumSize}(m,M)$ and depth $\le e+12$, and every bit of the reconstruction
    has size $\le\mathrm{indReconSeqSize}(m,M)$ and depth $\le e+22$. -/)]
theorem size_depth_reconSeq_le {qs : List ℕ} {ρ : ℕ → ℕ → Formula V} {m M e : ℕ}
    (hpos : ∀ q ∈ qs, 0 < q) (hm : reconParam qs ≤ m)
    (hρ : ∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M ∧ (ρ q r).depth ≤ e) :
    BitSeq.Bounded (reconSum qs ρ) (reconBits qs) (indReconSumSize m M) (e + 12) ∧
      ∀ j, (reconSeq qs ρ j).size ≤ indReconSeqSize m M ∧ (reconSeq qs ρ j).depth ≤ e + 22 := by
  obtain ⟨hn, hlen, hmem, hQ⟩ := reconParam_bounds hpos
  have hdp := fun j => depth_reconSeq_le (fun q hq r hr => (hρ q hq r hr).2) j
  have hn2 : 2 ≤ reconBits qs := by
    unfold reconBits
    omega
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hsum : BitSeq.Bounded (reconSum qs ρ) (reconBits qs) (indReconSumSize m M) (e + 12) := by
    intro i hi
    refine ⟨?_, (hdp i).1⟩
    have hsel : ∀ X ∈ qs.map (fun q => selSeq q (CRT.crtMul qs q) (ρ q)),
        ∀ k < reconBits qs + sumBlock qs.length, (X k).size ≤ m * M + 1 := fun X hX k _ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hX
      have h1 := indSize_selSeq_le (fun r hr => (hρ q hq r hr).1) (CRT.crtMul qs q) k
      have h2 : q * M ≤ m * M := Nat.mul_le_mul_right M ((hmem q hq).trans hm)
      omega
    have h1 := size_usumB_le hsel hi
    rw [List.length_map] at h1
    have hb := two_pow_sumBlock_le qs.length
    have hl : qs.length * (2 ^ sumBlock qs.length - 1) ≤ m * (2 * m + 1) :=
      Nat.mul_le_mul (hlen.trans hm) (by omega)
    have h2 : qs.length * (2 ^ sumBlock qs.length - 1) * (m * M + 1) ≤
        m * (2 * m + 1) * (m * M + 1) := Nat.mul_le_mul_right _ hl
    have h3 : qs.length * (2 ^ sumBlock qs.length - 1) *
        (2 * (qs.length * (2 ^ sumBlock qs.length - 1) * (m * M + 1)) + 4) ≤
        m * (2 * m + 1) * (2 * (m * (2 * m + 1) * (m * M + 1)) + 4) :=
      Nat.mul_le_mul hl (by omega)
    have h4 : (i + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    unfold reconSum indReconSumSize
    exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega)) h4)
  refine ⟨hsum, fun j => ⟨?_, (hdp j).2⟩⟩
  have hS1 : 1 ≤ indReconSumSize m M := by
    unfold indReconSumSize
    have : 1 ≤ 12 * (m * (2 * m + 1) * (2 * (m * (2 * m + 1) * (m * M + 1)) + 4) + 2) := by
      omega
    exact Nat.mul_pos this hm1
  exact (size_depth_umodC_le (Q := qs.prod) (e := e + 12) hsum hS1 (by omega) (hn.trans hm)
    (hQ.trans hm) j).1

end ArithImpl

namespace PTK

open ArithImpl

variable {U : Type v} {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ t : ℕ}

/-! ### The tables on an indicator family in a decided case -/

@[blueprint "aux:arithimpl-ind-onehot-depth"
  (statement := /-- If the sequents of $\mathrm{OneHot}_k(\rho)$ are derivable with depth $d$,
    the members $\rho_r$, $r<k$, have depth $\le d$. -/)]
theorem DerivesEach.oneHot_depth_le {ρ : ℕ → Formula V} {k : ℕ}
    (h : DerivesEach hyps d s (oneHotSeqs ρ k)) {r : ℕ} (hr : r < k) : (ρ r).depth ≤ d := by
  have h1 := h.oneHot_cover.depth_le
  have h2 := depth_le_depthList (List.mem_map_of_mem (f := ρ) (List.mem_range.2 hr))
  seq_arith

@[blueprint "aux:arithimpl-ind-decseq-selseq"
  (statement := /-- \emph{The selected constant in a decided case.} If $\rho$ is decided as
    the indicator family of $b<k\le m$ (sequents $\mathrm{dec}_{r=b}(\rho_r)$, $r<k$, of size
    $t$) and its members have size $\le M$ and depth $\le e<d$, then the bit $i$ of
    $\mathrm{sel}_w(\rho)$ is decided as the binary digit $i$ of $w(b)$, with size
    $(m+1)\,t+200\,(m+1)^6(M+1)$. -/)]
theorem Derives.decSeq_selSeq {ρ : ℕ → Formula V} {k b m M e : ℕ} (w : ℕ → ℕ) (i : ℕ)
    (hst : ∀ r < k, Derives hyps d t (decSeq (r = b) (ρ r))) (hbk : b < k)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hm : k ≤ m) (hd : e + 1 ≤ d) :
    Derives hyps d ((m + 1) * t + 200 * (m + 1) ^ 6 * (M + 1))
      (decSeq ((w b).testBit i = true) (selSeq k w ρ i)) :=
  Derives.decSeq_subst_on (fun r => r < k) (fun r => r = b) ρ (selSeq k w Formula.var i)
    (fun θ₀ h₀ => (congrFun (selSeq_subst θ₀ k w Formula.var) i).trans
      (selSeq_congr_fam (fun r hr => (subst_var θ₀ r).trans (h₀ r hr)) w i))
    hst hρ
    ⟨(indSize_selSeq_le (M := 1) (fun r _ => by simp) w i).trans (by omega),
      depth_selSeq_le (e := 0) (fun r _ => by simp) w i⟩
    (by omega)
    (by rw [eval_selSeq (σ := fun v => decide (v = b)) (fun r _ => by simp) hbk])

@[blueprint "aux:arithimpl-ind-eqseqs-selseq"
  (statement := /-- \emph{In a decided case the selected constant is a constant.} Under the
    hypotheses of the previous lemma, $\mathrm{sel}_w(\rho)\equiv_n\underline{w(b)}$ for
    every $n$, each sequent with size
    $(m+1)\,t+200\,(m+1)^6(M+1)+2(2(mM+1)+1)+2$. -/)]
theorem DerivesEach.eqSeqs_selSeq_ofNat {ρ : ℕ → Formula V} {k b m M e : ℕ} (w : ℕ → ℕ)
    (n : ℕ) (hst : ∀ r < k, Derives hyps d t (decSeq (r = b) (ρ r))) (hbk : b < k)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hm : k ≤ m) (hd : e + 1 ≤ d) :
    DerivesEach hyps d (((m + 1) * t + 200 * (m + 1) ^ 6 * (M + 1) + (2 * (m * M + 1) + 1)) +
      (2 + (2 * (m * M + 1) + 1))) (BitSeq.eqSeqs (selSeq k w ρ) (BitSeq.ofNat (w b)) n) :=
  DerivesEach.eqSeqs fun i _ =>
    DerivesEach.count_iff_ofNat (M := m * M + 1) (Derives.decSeq_selSeq w i hst hbk hρ hm hd)
      ⟨(indSize_selSeq_le (fun r hr => (hρ r hr).1) w i).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right M hm) 1),
        (depth_selSeq_le (fun r hr => (hρ r hr).2) w i).trans hd⟩
      (by omega) (by omega)

@[blueprint "aux:arithimpl-ind-decseq-geind"
  (statement := /-- \emph{The unary form in a decided case.} If $\rho$ is decided as the
    indicator family of $b<k\le m$ (size $t$) and its members have size $\le M$ and depth
    $\le e<d$, then $(f(\rho)\ge a)$ is decided as $a\le f(b)$, with size
    $(m+1)\,t+200\,(m+1)^6(M+1)$. -/)]
theorem Derives.decSeq_geInd {ρ : ℕ → Formula V} {k b m M e : ℕ} (f : ℕ → ℕ) (a : ℕ)
    (hst : ∀ r < k, Derives hyps d t (decSeq (r = b) (ρ r))) (hbk : b < k)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hm : k ≤ m) (hd : e + 1 ≤ d) :
    Derives hyps d ((m + 1) * t + 200 * (m + 1) ^ 6 * (M + 1))
      (decSeq (a ≤ f b) (geInd k f ρ a)) :=
  Derives.decSeq_subst_on (fun r => r < k) (fun r => r = b) ρ (geInd k f Formula.var a)
    (fun θ₀ h₀ => (geInd_subst θ₀ k f Formula.var a).trans
      (geInd_congr_fam (fun r hr => (subst_var θ₀ r).trans (h₀ r hr)) f a))
    hst hρ
    ⟨(indSize_geInd_le (M := 1) (fun r _ => by simp) f a).trans (by omega),
      depth_geInd_le (e := 0) (fun r _ => by simp) f a⟩
    (by omega)
    (by rw [eval_geInd (σ := fun v => decide (v = b)) (fun r _ => by simp) hbk,
      decide_eq_true_iff])

@[blueprint "aux:arithimpl-ind-decseq-shiftind"
  (statement := /-- \emph{The shifted family in a decided case.} If $\rho$ is decided as the
    indicator family of $b<q$ (size $t$), then $\rho\oplus_qc$ is decided as the indicator
    family of $(b+c)\bmod q$: $\mathrm{dec}_{r=(b+c)\bmod q}((\rho\oplus_qc)_r)$ for $r<q$,
    with the same size. -/)]
theorem Derives.decSeq_shiftInd {ρ : ℕ → Formula V} {q b : ℕ} (c : ℕ)
    (hst : ∀ r < q, Derives hyps d t (decSeq (r = b) (ρ r))) (hbq : b < q) {r : ℕ}
    (hr : r < q) : Derives hyps d t (decSeq (r = (b + c) % q) (shiftInd q c ρ r)) :=
  (hst _ (Nat.mod_lt _ (by omega))).decSeq_congr (shiftInd_index_iff hr hbq)

@[blueprint "aux:arithimpl-ind-decseq-mulind"
  (statement := /-- \emph{The product of two indicator families in a decided case.} If $\pi$
    and $\rho$ are decided as the indicator families of $a_0,b_0<q\le m$ (size $t$) and their
    members have size $\le M$ and depth $\le e$, $e+2\le d$, then $(\pi\cdot_q\rho)_r$ is
    decided as $a_0b_0\bmod q=r$, with size $N\,(t_1+t_2)+200\,N^6(M+1)$, $N=3m^2+1$
    ($t_1,t_2$ the sizes of the two states). -/)]
theorem Derives.decSeq_mulInd {π ρ : ℕ → Formula V} {q a₀ b₀ m M e t₁ t₂ : ℕ} (r : ℕ)
    (hπ : ∀ a < q, Derives hyps d t₁ (decSeq (a = a₀) (π a)))
    (hρ : ∀ b < q, Derives hyps d t₂ (decSeq (b = b₀) (ρ b))) (ha : a₀ < q) (hb : b₀ < q)
    (bπ : ∀ a < q, (π a).size ≤ M ∧ (π a).depth ≤ e)
    (bρ : ∀ b < q, (ρ b).size ≤ M ∧ (ρ b).depth ≤ e) (hm : q ≤ m) (hd : e + 2 ≤ d) :
    Derives hyps d
      ((m * (m * 3) + 1) * (t₁ + t₂) + 200 * (m * (m * 3) + 1) ^ 6 * (M + 1))
      (decSeq (a₀ * b₀ % q = r) (mulInd q π ρ r)) := by
  classical
  have hsz := size_depth_mulInd_le (V := ℕ ⊕ ℕ) (π := fun a => Formula.var (Sum.inl a))
    (ρ := fun b => Formula.var (Sum.inr b)) (q := q) (M := 1) (e := 0) (fun a _ => by simp)
    (fun b _ => by simp) r
  have hmm : q * (q * (2 * 1 + 1)) ≤ m * (m * 3) :=
    Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hm)
  refine Derives.decSeq_subst_on (U := ℕ ⊕ ℕ) (fun v => Sum.elim (· < q) (· < q) v)
    (fun v => Sum.elim (· = a₀) (· = b₀) v) (Sum.elim π ρ)
    (mulInd q (fun a => Formula.var (Sum.inl a)) (fun b => Formula.var (Sum.inr b)) r)
    (fun θ₀ h₀ => (mulInd_subst θ₀ q _ _ r).trans (mulInd_congr_fam
      (fun a ha => (subst_var θ₀ _).trans (h₀ (Sum.inl a) ha))
      (fun b hb => (subst_var θ₀ _).trans (h₀ (Sum.inr b) hb)) r))
    (M := M) (e := e) (N := m * (m * 3) + 1) (k := 2) ?_ ?_ ⟨hsz.1.trans (by omega), hsz.2⟩
    (by omega) ?_
  · rintro (a | b) hv
    · exact ((hπ a hv).mono_bounds le_rfl (Nat.le_add_right _ _)).decSeq_congr Iff.rfl
    · exact ((hρ b hv).mono_bounds le_rfl (Nat.le_add_left _ _)).decSeq_congr Iff.rfl
  · rintro (a | b) hv
    · exact bπ a hv
    · exact bρ b hv
  · rw [eval_mulInd (a₀ := a₀) (b₀ := b₀)
      (fun a _ => by rw [eval_var]; exact decide_eq_decide.2 Iff.rfl)
      (fun b _ => by rw [eval_var]; exact decide_eq_decide.2 Iff.rfl) ha hb,
      decide_eq_true_iff]

/-! ### Congruence of a construction in its families and operands -/

@[blueprint "aux:arithimpl-ind-iff-subst-congr"
  (statement := /-- \emph{Formula congruence, relative to the variables.} Let $C$ be a
    formula over formal atoms with $|C|\le N$, $\mathrm{dp}(C)\le k$, and
    $\theta,\theta'$ substitutions such that for every variable $v$ of $C$ the formulas
    $\theta(v),\theta'(v)$ have size $\le M$ and depth $\le e$ and
    $\theta(v)\Leftrightarrow\theta'(v)$ is derivable with size $s$ (depth $d\ge e+k$). Then
    each of the two sequents of $C\theta\Leftrightarrow C\theta'$ is derivable with depth $d$
    and size $N\,s+3840\,N^6(M+1)^5$. -/)]
theorem DerivesEach.iffSeqs_subst_congr (θ θ' : U → Formula V) (C : Formula U)
    {M e N k : ℕ}
    (h : ∀ v ∈ C.vars, DerivesEach hyps d s (Formula.iffSeqs (θ v) (θ' v)))
    (hb : ∀ v ∈ C.vars, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hb' : ∀ v ∈ C.vars, (θ' v).size ≤ M ∧ (θ' v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + k ≤ d) :
    DerivesEach hyps d (N * s + 3840 * N ^ 6 * (M + 1) ^ 5)
      (Formula.iffSeqs (C.subst θ) (C.subst θ')) := by
  classical
  have hN1 : 1 ≤ N := Nat.lt_of_lt_of_le (size_pos C) hC.1
  rcases List.eq_nil_or_concat' C.vars with hxs | ⟨xs', v₀, hxs⟩
  · /-- A closed formula: both instances are the same formula. -/
    have e : C.subst θ' = C.subst θ := subst_eq_subst_of_vars C (by simp [hxs])
    rw [e]
    have hs := size_subst_le_of_vars (θ := θ) (M := 1) C (by simp [hxs]) le_rfl
    have hdp := depth_subst_le_of_vars (θ := θ) (e := 0) C (by simp [hxs])
    refine (DerivesEach.iffSeqs_refl_le (M := N) (e := d) ⟨by omega, by omega⟩).mono_bounds
      le_rfl ?_
    have h6 : N ≤ N ^ 6 := by simpa using Nat.pow_le_pow_right hN1 (by norm_num : 1 ≤ 6)
    have h5 : 1 ≤ (M + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos M)
    have h7 : N ^ 6 ≤ N ^ 6 * (M + 1) ^ 5 := Nat.le_mul_of_pos_right _ h5
    rw [Nat.mul_assoc 3840]
    omega
  · /-- A formula with variables: the substitutions are made total and bounded. -/
    have hv₀ : v₀ ∈ C.vars := by rw [hxs]; simp
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : U → Formula V, θ₀ = fun v => if v ∈ C.vars then θ v else θ v₀ :=
      ⟨_, rfl⟩
    obtain ⟨θ₀', hθ₀'⟩ : ∃ θ₀' : U → Formula V,
        θ₀' = fun v => if v ∈ C.vars then θ' v else θ' v₀ := ⟨_, rfl⟩
    have hθ₀v : ∀ v ∈ C.vars, θ₀ v = θ v := fun v hv => by rw [hθ₀]; exact ite_eq_left hv
    have hθ₀v' : ∀ v ∈ C.vars, θ₀' v = θ' v := fun v hv => by rw [hθ₀']; exact ite_eq_left hv
    have hθ₀b : ∀ v, (θ₀ v).size ≤ M ∧ (θ₀ v).depth ≤ e := fun v => by
      by_cases hv : v ∈ C.vars
      · rw [hθ₀v v hv]
        exact hb v hv
      · have : θ₀ v = θ v₀ := by rw [hθ₀]; exact ite_eq_right hv
        rw [this]
        exact hb v₀ hv₀
    have hθ₀b' : ∀ v, (θ₀' v).size ≤ M ∧ (θ₀' v).depth ≤ e := fun v => by
      by_cases hv : v ∈ C.vars
      · rw [hθ₀v' v hv]
        exact hb' v hv
      · have : θ₀' v = θ' v₀ := by rw [hθ₀']; exact ite_eq_right hv
        rw [this]
        exact hb' v₀ hv₀
    have hM1 : 1 ≤ M := Nat.lt_of_lt_of_le (size_pos (θ v₀)) (hb v₀ hv₀).1
    rw [subst_eq_subst_of_vars C fun v hv => (hθ₀v v hv).symm,
      subst_eq_subst_of_vars C fun v hv => (hθ₀v' v hv).symm]
    have key := Derives.subst_congr (hyps := hyps) θ₀ θ₀' [] (d := d) (s := s) (M := M)
      (e := e) C
      (fun v hv => by
        rw [hθ₀v v hv, hθ₀v' v hv]
        exact ⟨(h v hv).iff_mp, (h v hv).iff_mpr⟩)
      (fun v => (hθ₀b v).1) (fun v => (hθ₀b' v).1) hM1 (fun v => (hθ₀b v).2)
      (fun v => (hθ₀b' v).2) (by simp)
    have hsize : C.size * s + 3840 * C.size ^ 6 * (M * (sizeList ([] : List (Formula V)) + 1)) ^ 5 ≤
        N * s + 3840 * N ^ 6 * (M + 1) ^ 5 :=
      Nat.add_le_add (Nat.mul_le_mul_right s hC.1)
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3840 (Nat.pow_le_pow_left hC.1 6))
          (Nat.pow_le_pow_left (by simp) 5))
    have hdepth : max d (C.depth + e) ≤ d := max_le le_rfl (by omega)
    intro P hP
    have hP' : P = ([C.subst θ₀] ⟹ [C.subst θ₀']) ∨ P = ([C.subst θ₀'] ⟹ [C.subst θ₀]) := by
      simpa [Formula.iffSeqs] using hP
    rcases hP' with rfl | rfl
    · exact key.1.mono_bounds hdepth hsize
    · exact key.2.mono_bounds hdepth hsize

@[blueprint "aux:arithimpl-ind-iff-subst-congr-on"
  (statement := /-- \emph{Congruence of a formula-valued construction that commutes with
    substitution.} Let $R$ be a set of formal atoms, $C$ a formula over the atoms with
    $|C|\le N$, $\mathrm{dp}(C)\le k$, and $A,A'$ formulas with $C\theta_0=A$ for every
    substitution $\theta_0$ that agrees with $\theta$ on $R$, and $C\theta_0=A'$ for every
    $\theta_0$ that agrees with $\theta'$ on $R$ (the construction reads the members in $R$
    only). If for every $v\in R$ the formulas $\theta(v),\theta'(v)$ have size $\le M$ and
    depth $\le e$ and $\theta(v)\Leftrightarrow\theta'(v)$ is derivable with size $s$, then
    each sequent of $A\Leftrightarrow A'$ is derivable with depth $d\ge e+k$ and size
    $N\,s+3840\,N^6(M+1)^5$. -/)]
theorem DerivesEach.iffSeqs_subst_congr_on (R : U → Prop) (θ θ' : U → Formula V)
    (C : Formula U) {A A' : Formula V} {M e N k : ℕ}
    (hA : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ v) → C.subst θ₀ = A)
    (hA' : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ' v) → C.subst θ₀ = A')
    (h : ∀ v, R v → DerivesEach hyps d s (Formula.iffSeqs (θ v) (θ' v)))
    (hb : ∀ v, R v → (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hb' : ∀ v, R v → (θ' v).size ≤ M ∧ (θ' v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + k ≤ d) :
    DerivesEach hyps d (N * s + 3840 * N ^ 6 * (M + 1) ^ 5) (Formula.iffSeqs A A') := by
  have hR : ∀ v ∈ C.vars, R v := fun v hv => mem_of_mem_vars_of_subst_eq hA hv
  have key := DerivesEach.iffSeqs_subst_congr θ θ' C (fun v hv => h v (hR v hv))
    (fun v hv => hb v (hR v hv)) (fun v hv => hb' v (hR v hv)) hC hd
  rwa [hA θ fun _ _ => rfl, hA' θ' fun _ _ => rfl] at key

@[blueprint "aux:arithimpl-ind-eqseqs-subst-congr-on"
  (statement := /-- \emph{Congruence of a bit-sequence-valued construction that commutes with
    substitution.} Let $R$ be a set of formal atoms, $X$ a bit sequence over the atoms whose
    first $n$ bits have size $\le N$ and depth $\le k$, and $Y,Y'$ bit sequences with
    $X_i\theta_0=Y_i$ ($i<n$) for every substitution $\theta_0$ that agrees with $\theta$ on
    $R$, and likewise for $\theta'$ and $Y'$. If for every $v\in R$ the formulas
    $\theta(v),\theta'(v)$ have size $\le M$ and depth $\le e$ and
    $\theta(v)\Leftrightarrow\theta'(v)$ is derivable with size $s$, then each sequent of
    $Y\equiv_nY'$ is derivable with depth $d\ge e+k$ and size $N\,s+3840\,N^6(M+1)^5$. -/)]
theorem DerivesEach.eqSeqs_subst_congr_on (R : U → Prop) (θ θ' : U → Formula V)
    (X : BitSeq U) {Y Y' : BitSeq V} {n M e N k : ℕ}
    (hY : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ v) → ∀ i < n, (X i).subst θ₀ = Y i)
    (hY' : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ' v) → ∀ i < n, (X i).subst θ₀ = Y' i)
    (h : ∀ v, R v → DerivesEach hyps d s (Formula.iffSeqs (θ v) (θ' v)))
    (hb : ∀ v, R v → (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hb' : ∀ v, R v → (θ' v).size ≤ M ∧ (θ' v).depth ≤ e)
    (hX : BitSeq.Bounded X n N k) (hd : e + k ≤ d) :
    DerivesEach hyps d (N * s + 3840 * N ^ 6 * (M + 1) ^ 5) (BitSeq.eqSeqs Y Y' n) :=
  DerivesEach.eqSeqs fun i hi =>
    DerivesEach.iffSeqs_subst_congr_on R θ θ' (X i) (fun θ₀ h₀ => hY θ₀ h₀ i hi)
      (fun θ₀ h₀ => hY' θ₀ h₀ i hi) h hb hb' (hX i hi) hd

/-! #### Instances: operands -/

@[blueprint "aux:arithimpl-ind-resis-congr"
  (statement := /-- \emph{Congruence of the residue indicators in the operand.} For
    $1\le q\le m$, $W\le m$ and bit sequences $X,X'$ whose first $W$ bits have size $\le M$
    and depth $\le e$: from $X\equiv_WX'$ (each sequent of size $s$) the two sequents of
    $([X]^W_q=r)\Leftrightarrow([X']^W_q=r)$ are derivable with depth $d\ge e+4$ and size
    $N\,s+3840\,N^6(M+1)^5$, $N=\mathrm{indResIsSize}(m,1)$. -/)]
theorem DerivesEach.resIs_congr {q W m M e : ℕ} {X X' : BitSeq V} (hq : 0 < q) (r : ℕ)
    (h : DerivesEach hyps d s (BitSeq.eqSeqs X X' W)) (hX : BitSeq.Bounded X W M e)
    (hX' : BitSeq.Bounded X' W M e) (hW : W ≤ m) (hqm : q ≤ m) (hd : e + 4 ≤ d) :
    DerivesEach hyps d (indResIsSize m 1 * s + 3840 * indResIsSize m 1 ^ 6 * (M + 1) ^ 5)
      (Formula.iffSeqs (resIs q X W r) (resIs q X' W r)) :=
  DerivesEach.iffSeqs_subst_congr_on (fun i => i < W) X X' (resIs q Formula.var W r)
    (fun θ₀ h₀ => (resIs_subst θ₀ q Formula.var W r).trans
      (resIs_congr_bits (fun i hi => (subst_var θ₀ i).trans (h₀ i hi)) r))
    (fun θ₀ h₀ => (resIs_subst θ₀ q Formula.var W r).trans
      (resIs_congr_bits (fun i hi => (subst_var θ₀ i).trans (h₀ i hi)) r))
    (fun i hi => h.eqSeqs_bit hi) hX hX'
    (size_depth_resIs_le (X := Formula.var) (M := 1) (e := 0) hq (fun k _ => by simp) hW hqm r)
    (by omega)

@[blueprint "aux:arithimpl-ind-ult-congr"
  (statement := /-- \emph{Congruence of the comparison.} For bit sequences $X,X',Y,Y'$ whose
    first $n$ bits have size $\le M$ and depth $\le e$: from $X\equiv_nX'$ (size $s_1$)
    and $Y\equiv_nY'$ (size $s_2$) the two sequents of
    $(X<_nY)\Leftrightarrow(X'<_nY')$ are derivable with depth $d\ge e+4$ and size
    $N\,(s_1+s_2)+3840\,N^6(M+1)^5$, $N=\mathrm{carrySize}(n,2)$. (For a comparison with a
    constant take $Y=Y'=\underline c$ and reflexivity.) -/)]
theorem DerivesEach.ult_congr {n M e : ℕ} {X X' Y Y' : BitSeq V}
    (hX : DerivesEach hyps d s₁ (BitSeq.eqSeqs X X' n))
    (hY : DerivesEach hyps d s₂ (BitSeq.eqSeqs Y Y' n)) (bX : BitSeq.Bounded X n M e)
    (bX' : BitSeq.Bounded X' n M e) (bY : BitSeq.Bounded Y n M e)
    (bY' : BitSeq.Bounded Y' n M e) (hd : e + 4 ≤ d) :
    DerivesEach hyps d
      (carrySize n 2 * (s₁ + s₂) + 3840 * carrySize n 2 ^ 6 * (M + 1) ^ 5)
      (Formula.iffSeqs (ult X Y n) (ult X' Y' n)) := by
  have hsz := size_depth_borrow_le (V := ℕ ⊕ ℕ) (X := fun i => Formula.var (Sum.inl i))
    (Y := fun i => Formula.var (Sum.inr i)) (n := n) (M := 1) (e := 0) (i := n)
    (fun k _ => by simp) (fun k _ => by simp) le_rfl
  refine DerivesEach.iffSeqs_subst_congr_on (U := ℕ ⊕ ℕ)
    (fun v => Sum.elim (· < n) (· < n) v) (Sum.elim X Y) (Sum.elim X' Y')
    (ult (fun i => Formula.var (Sum.inl i)) (fun i => Formula.var (Sum.inr i)) n)
    (M := M) (e := e) (N := carrySize n 2) (k := 4)
    (fun θ₀ h₀ => (subst_ult θ₀ _ _ n).trans (borrow_congr
      (fun k hk => (subst_var θ₀ _).trans (h₀ (Sum.inl k) hk))
      (fun k hk => (subst_var θ₀ _).trans (h₀ (Sum.inr k) hk))))
    (fun θ₀ h₀ => (subst_ult θ₀ _ _ n).trans (borrow_congr
      (fun k hk => (subst_var θ₀ _).trans (h₀ (Sum.inl k) hk))
      (fun k hk => (subst_var θ₀ _).trans (h₀ (Sum.inr k) hk))))
    ?_ ?_ ?_ ⟨hsz.1, hsz.2⟩ (by omega)
  · rintro (i | i) hv
    · exact (hX.eqSeqs_bit hv).mono_bounds le_rfl (Nat.le_add_right _ _)
    · exact (hY.eqSeqs_bit hv).mono_bounds le_rfl (Nat.le_add_left _ _)
  · rintro (i | i) hv
    · exact bX i hv
    · exact bY i hv
  · rintro (i | i) hv
    · exact bX' i hv
    · exact bY' i hv

@[blueprint "aux:arithimpl-ind-umodc-congr-derives"
  (statement := /-- \emph{Congruence of the reduction modulo a constant in the operand.} For
    $n,\lfloor2^n/Q\rfloor\le m$ and bit sequences $X,X'$ whose first $n$ bits have size
    $\le M$ and depth $\le e$: from $X\equiv_nX'$ (each sequent of size $s$) each sequent of
    $[X]^n_Q\equiv_{n'}[X']^n_Q$ is derivable with depth $d\ge e+11$ and size
    $N\,s+3840\,N^6(M+1)^5$, $N=\mathrm{indUmodCSize}(m,1)$. -/)]
theorem DerivesEach.umodC_congr (Q : ℕ) {n n' m M e : ℕ} {X X' : BitSeq V}
    (h : DerivesEach hyps d s (BitSeq.eqSeqs X X' n)) (hX : BitSeq.Bounded X n M e)
    (hX' : BitSeq.Bounded X' n M e) (hn : n ≤ m) (hQ : 2 ^ n / Q ≤ m) (hd : e + 11 ≤ d) :
    DerivesEach hyps d (indUmodCSize m 1 * s + 3840 * indUmodCSize m 1 ^ 6 * (M + 1) ^ 5)
      (BitSeq.eqSeqs (umodC Q n X) (umodC Q n X') n') :=
  DerivesEach.eqSeqs_subst_congr_on (fun i => i < n) X X' (umodC Q n Formula.var)
    (fun θ₀ h₀ i _ => (congrFun (umodC_subst θ₀ Q n Formula.var) i).trans
      (umodC_congr_bits Q (fun k hk => (subst_var θ₀ k).trans (h₀ k hk)) i))
    (fun θ₀ h₀ i _ => (congrFun (umodC_subst θ₀ Q n Formula.var) i).trans
      (umodC_congr_bits Q (fun k hk => (subst_var θ₀ k).trans (h₀ k hk)) i))
    (fun i hi => h.eqSeqs_bit hi) hX hX'
    (fun j _ => size_depth_umodC_le (X := Formula.var) (M := 1) (e := 1) (fun k _ => by simp)
      le_rfl le_rfl hn hQ j)
    (by omega)

/-! #### Instances: indicator families -/

@[blueprint "aux:arithimpl-ind-mulind-congr-derives"
  (statement := /-- \emph{Congruence of the product of two families.} For $q\le m$ and
    families $\pi,\pi',\rho,\rho'$ whose members below $q$ have size $\le M$ and depth
    $\le e$: from $\pi_a\Leftrightarrow\pi'_a$ (size $s_1$) and
    $\rho_b\Leftrightarrow\rho'_b$ (size $s_2$), $a,b<q$, the two sequents of
    $(\pi\cdot_q\rho)_r\Leftrightarrow(\pi'\cdot_q\rho')_r$ are derivable with depth
    $d\ge e+2$ and size $N\,(s_1+s_2)+3840\,N^6(M+1)^5$, $N=3m^2+1$. -/)]
theorem DerivesEach.mulInd_congr {π π' ρ ρ' : ℕ → Formula V} {q m M e : ℕ} (r : ℕ)
    (hπ : ∀ a < q, DerivesEach hyps d s₁ (Formula.iffSeqs (π a) (π' a)))
    (hρ : ∀ b < q, DerivesEach hyps d s₂ (Formula.iffSeqs (ρ b) (ρ' b)))
    (bπ : ∀ a < q, (π a).size ≤ M ∧ (π a).depth ≤ e)
    (bπ' : ∀ a < q, (π' a).size ≤ M ∧ (π' a).depth ≤ e)
    (bρ : ∀ b < q, (ρ b).size ≤ M ∧ (ρ b).depth ≤ e)
    (bρ' : ∀ b < q, (ρ' b).size ≤ M ∧ (ρ' b).depth ≤ e) (hm : q ≤ m) (hd : e + 2 ≤ d) :
    DerivesEach hyps d
      ((m * (m * 3) + 1) * (s₁ + s₂) + 3840 * (m * (m * 3) + 1) ^ 6 * (M + 1) ^ 5)
      (Formula.iffSeqs (mulInd q π ρ r) (mulInd q π' ρ' r)) := by
  have hsz := size_depth_mulInd_le (V := ℕ ⊕ ℕ) (π := fun a => Formula.var (Sum.inl a))
    (ρ := fun b => Formula.var (Sum.inr b)) (q := q) (M := 1) (e := 0) (fun a _ => by simp)
    (fun b _ => by simp) r
  have hmm : q * (q * (2 * 1 + 1)) ≤ m * (m * 3) :=
    Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hm)
  refine DerivesEach.iffSeqs_subst_congr_on (U := ℕ ⊕ ℕ)
    (fun v => Sum.elim (· < q) (· < q) v) (Sum.elim π ρ) (Sum.elim π' ρ')
    (mulInd q (fun a => Formula.var (Sum.inl a)) (fun b => Formula.var (Sum.inr b)) r)
    (M := M) (e := e) (N := m * (m * 3) + 1) (k := 2)
    (fun θ₀ h₀ => (mulInd_subst θ₀ q _ _ r).trans (mulInd_congr_fam
      (fun a ha => (subst_var θ₀ _).trans (h₀ (Sum.inl a) ha))
      (fun b hb => (subst_var θ₀ _).trans (h₀ (Sum.inr b) hb)) r))
    (fun θ₀ h₀ => (mulInd_subst θ₀ q _ _ r).trans (mulInd_congr_fam
      (fun a ha => (subst_var θ₀ _).trans (h₀ (Sum.inl a) ha))
      (fun b hb => (subst_var θ₀ _).trans (h₀ (Sum.inr b) hb)) r))
    ?_ ?_ ?_ ⟨hsz.1.trans (by omega), hsz.2⟩ (by omega)
  · rintro (a | b) hv
    · exact (hπ a hv).mono_bounds le_rfl (Nat.le_add_right _ _)
    · exact (hρ b hv).mono_bounds le_rfl (Nat.le_add_left _ _)
  · rintro (a | b) hv
    · exact bπ a hv
    · exact bρ b hv
  · rintro (a | b) hv
    · exact bπ' a hv
    · exact bρ' b hv

@[blueprint "aux:arithimpl-ind-prodres-congr-derives"
  (statement := /-- \emph{Congruence of the residue of the product in its families.} For
    $1\le q\le m$ and two lists of at most $m$ families $(f(x))_{x\in l}$,
    $(f'(x))_{x\in l}$ over the same index list, with members below $q$ of size $\le M$ and
    depth $\le e$: from $f(x)_a\Leftrightarrow f'(x)_a$ ($x\in l$, $a<q$, size $s$) the two
    sequents of $\pi_r\Leftrightarrow\pi'_r$ for the residues $\pi,\pi'$ of the two products
    are derivable with depth $d\ge e+6$ and size $N\,s+3840\,N^6(M+1)^5$,
    $N=\mathrm{indProdResSize}(m,1)$. -/)]
theorem DerivesEach.prodRes_congr {ι : Type v} (l : List ι) (f f' : ι → ℕ → Formula V)
    {q m M e : ℕ} (hq : 0 < q) (r : ℕ)
    (h : ∀ x ∈ l, ∀ a < q, DerivesEach hyps d s (Formula.iffSeqs (f x a) (f' x a)))
    (hf : ∀ x ∈ l, ∀ a < q, (f x a).size ≤ M ∧ (f x a).depth ≤ e)
    (hf' : ∀ x ∈ l, ∀ a < q, (f' x a).size ≤ M ∧ (f' x a).depth ≤ e) (hl : l.length ≤ m)
    (hqm : q ≤ m) (hd : e + 6 ≤ d) :
    DerivesEach hyps d (indProdResSize m 1 * s + 3840 * indProdResSize m 1 ^ 6 * (M + 1) ^ 5)
      (Formula.iffSeqs (prodRes q (l.map f) r) (prodRes q (l.map f') r)) := by
  have hA : ∀ (g : ι → ℕ → Formula V) (θ₀ : ι × ℕ → Formula V),
      (∀ v : ι × ℕ, v.1 ∈ l ∧ v.2 < q → θ₀ v = g v.1 v.2) →
      (prodRes q (l.map fun x a => Formula.var (x, a)) r).subst θ₀ = prodRes q (l.map g) r :=
    fun g θ₀ h₀ => by
      rw [prodRes_subst, List.map_map]
      exact prodRes_congr_fam hq l
        (fun x hx a ha => (subst_var θ₀ _).trans (h₀ (x, a) ⟨hx, ha⟩)) r
  exact DerivesEach.iffSeqs_subst_congr_on (U := ι × ℕ) (fun v => v.1 ∈ l ∧ v.2 < q)
    (fun v => f v.1 v.2) (fun v => f' v.1 v.2)
    (prodRes q (l.map fun x a => Formula.var (x, a)) r) (hA f) (hA f')
    (fun v hv => h v.1 hv.1 v.2 hv.2) (fun v hv => hf v.1 hv.1 v.2 hv.2)
    (fun v hv => hf' v.1 hv.1 v.2 hv.2)
    (size_depth_prodRes_le (M := 1) (e := 0) hq
      (fun ρ hρ a _ => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hρ
        simp)
      (by simpa using hl) hqm r)
    (by omega)

@[blueprint "aux:arithimpl-ind-reconseq-congr-derives"
  (statement := /-- \emph{Congruence of the reconstruction in its families.} For a list
    $\mathbf q$ of positive numbers with $N_{\mathbf q}\le m$ and families $\rho,\rho'$ whose
    members $\rho^{(q)}_r$ ($q\in\mathbf q$, $r<q$) have size $\le M$ and depth $\le e$: from
    $\rho^{(q)}_r\Leftrightarrow\rho'^{(q)}_r$ (size $s$) each sequent of
    $\mathrm{recon}(\rho)\equiv_n\mathrm{recon}(\rho')$ is derivable with depth $d\ge e+22$
    and size $N\,s+3840\,N^6(M+1)^5$, $N=\mathrm{indReconSeqSize}(m,1)$. -/)]
theorem DerivesEach.reconSeq_congr (qs : List ℕ) {ρ ρ' : ℕ → ℕ → Formula V} {n m M e : ℕ}
    (h : ∀ q ∈ qs, ∀ r < q, DerivesEach hyps d s (Formula.iffSeqs (ρ q r) (ρ' q r)))
    (hρ : ∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M ∧ (ρ q r).depth ≤ e)
    (hρ' : ∀ q ∈ qs, ∀ r < q, (ρ' q r).size ≤ M ∧ (ρ' q r).depth ≤ e)
    (hpos : ∀ q ∈ qs, 0 < q) (hm : reconParam qs ≤ m) (hd : e + 22 ≤ d) :
    DerivesEach hyps d (indReconSeqSize m 1 * s + 3840 * indReconSeqSize m 1 ^ 6 * (M + 1) ^ 5)
      (BitSeq.eqSeqs (reconSeq qs ρ) (reconSeq qs ρ') n) :=
  DerivesEach.eqSeqs_subst_congr_on (U := ℕ × ℕ) (fun v => v.1 ∈ qs ∧ v.2 < v.1)
    (fun v => ρ v.1 v.2) (fun v => ρ' v.1 v.2) (reconSeq qs fun q r => Formula.var (q, r))
    (fun θ₀ h₀ i _ => (congrFun (reconSeq_subst θ₀ qs _) i).trans
      (congrFun (reconSeq_congr_fam qs fun q hq r hr =>
        (subst_var θ₀ _).trans (h₀ (q, r) ⟨hq, hr⟩)) i))
    (fun θ₀ h₀ i _ => (congrFun (reconSeq_subst θ₀ qs _) i).trans
      (congrFun (reconSeq_congr_fam qs fun q hq r hr =>
        (subst_var θ₀ _).trans (h₀ (q, r) ⟨hq, hr⟩)) i))
    (fun v hv => h v.1 hv.1 v.2 hv.2) (fun v hv => hρ v.1 hv.1 v.2 hv.2)
    (fun v hv => hρ' v.1 hv.1 v.2 hv.2)
    (fun j _ => (size_depth_reconSeq_le (ρ := fun q r => Formula.var (q, r)) (M := 1) (e := 0)
      hpos hm fun q _ r _ => by simp).2 j)
    (by omega)

/-! ### Two indicator families with implications between their members -/

@[blueprint "aux:arithimpl-ind-iff-of-onehot-imp"
  (statement := /-- \emph{Two indicator families with $\pi_r\Rightarrow\rho_r$ for all $r$
    are equivalent.} If each sequent of $\mathrm{OneHot}_k(\pi)$ (size $s_1$) and of
    $\mathrm{OneHot}_k(\rho)$ (size $s_2$) is derivable, and $\pi_b\Rightarrow\rho_b$ is
    derivable with size $t$ for every $b<k$, then for every $r<k$ the two sequents of
    $\pi_r\Leftrightarrow\rho_r$ are derivable (flat case distinction over $\pi$: in the case
    $b$, $\rho_b$ holds, so $\rho_r$ is refuted for $r\ne b$). The size is polynomial in
    $k\le m$, the size $M$ of the members and $s_1,s_2,t$. -/)]
theorem DerivesEach.iffSeqs_of_oneHot_imp {π ρ : ℕ → Formula V} {k m M : ℕ}
    (hπ : DerivesEach hyps d s₁ (oneHotSeqs π k)) (hρ : DerivesEach hyps d s₂ (oneHotSeqs ρ k))
    (himp : ∀ b < k, Derives hyps d t ([π b] ⟹ [ρ b])) (bπ : ∀ r < k, (π r).size ≤ M)
    (bρ : ∀ r < k, (ρ r).size ≤ M) (hk : k ≤ m) {r : ℕ} (hr : r < k) :
    DerivesEach hyps d (t + (s₁ + (m + 1) * ((M + 1 + (2 * M + 1) +
      (4 * (4 * (M + 1 + t) + 2 * s₂) + (2 * M + 1))) * (3 * M + 9) + 6 * (m * M))))
      (Formula.iffSeqs (π r) (ρ r)) := by
  have dπ := hπ.oneHot_depth_le hr
  have dρ := hρ.oneHot_depth_le hr
  have sπ := bπ r hr
  have sρ := bρ r hr
  have back := (DerivesEach.by_cases_oneHot π (Ps := [[ρ r] ⟹ [π r]]) hπ
    (fun b hb => by
      have hH : hyps ⊆ insert ([] ⟹ [π b]) hyps := Set.subset_insert _ _
      have dπb := hπ.oneHot_depth_le hb
      have sπb := bπ b hb
      have hb' : Derives (insert ([] ⟹ [π b]) hyps) d (M + 1) ([] ⟹ [π b]) :=
        Derives.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
      have hρb := hb'.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [ρ b])
        ((himp b hb).mono_hyps hH)
      exact DerivesEach.single (Derives.count_dichotomy (b = r)
        (fun hbr => by
          subst hbr
          exact hb'.weaken_le (L := 2 * M + 1) (List.nil_subset _) (List.Subset.refl _)
            (by seq_arith) (by seq_arith))
        (fun hbr => ((hρ.mono_hyps hH).oneHot_refute hρb hb hr (Ne.symm hbr)).weaken_le
          (L := 2 * M + 1) (List.Subset.refl _) (List.nil_subset _) (by seq_arith)
          (by seq_arith))))
    (Nat.lt_of_le_of_lt (Nat.zero_le r) hr) hk bπ).head
  exact DerivesEach.iffSeqs (himp r hr) back

end PTK

end TC0SubExp
