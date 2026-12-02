import TC0SubExp.ArithImpl.LawTools

/-!
# A calculus for the PTK derivations of the arithmetic laws

Theorem module (no `sorry`): the common toolkit of the derivability proofs of
`TC0SubExp.ArithImpl.AddLaws*` and `TC0SubExp.ArithImpl.SumLaws*`. It is built on the two
devices of `TC0SubExp.ArithImpl.LawTools` (`Law.derivable_of_valid`,
`PTK.DerivesAll.iterate`) and removes three kinds of bookkeeping from the proofs: the size
constants, the cuts between a few sequents, and the lists of sequents `X ≡ₙ Y`. The two model
proofs are `carryRecLaw_derivable` and `uaddCommLaw_derivable` in
`TC0SubExp.ArithImpl.AddLawsUnsigned`.

## Contents

* **Polynomial bounds.** `ArithImpl.PolyBdd f`: `f n M ≤ c ((n+1)(M+1))^c` for some `c`.
  Closed under constants, the two projections, `+`, `*`, powers with a constant exponent,
  `max`, `-`, composition and domination (`PolyBdd.const`, `fst`, `snd`, `add`, `mul`, `pow`,
  `max`, `sub`, `comp`, `mono`, `bound`); the tactic `poly_bdd` proves `PolyBdd fun n M => …`
  for an explicit expression. It decomposes the expression **syntactically** (powers and
  products, then sums, `max`, `-`, then the leaves); the size functions `carrySize` and
  `uaddSize` are registered, further ones by `macro_rules` for `poly_bdd_step` (see there).
  `PolyBdd.elim` turns "derivable with size `f n M`" into the `∃ c` form of the statements;
  `PolyBdd.elim_one` (and `PolyBdd.elim_diag`) into the form `c * B ^ c` of the package;
  `polyBound_mono`.
* **Lists of derivable sequents.** `PTK.DerivesEach hyps d s Ps`: every sequent of `Ps` is
  derivable from `hyps` with depth `d` and size `s` (`L.Derivable d s` is
  `DerivesEach {H | H ∈ L.hyps} d s L.concl` by definition). Sizes **add up**:
  `DerivesEach.nil`, `single`, `cons`, `append`, `iffSeqs`; projections `head`, `tail`,
  `left`, `right`, `iff_mp`, `iff_mpr`, `of_subset`; `mono`, `mono_bounds`, `mono_depth`,
  `mono_hyps` (`Derives.mono_depth`); hypotheses `of_hyps`, `iffSeqs_of_hyps`, `inv_line`;
  `iffSeqs_refl`, `iffSeqs_refl_le`, `iffSeqs_symm`, `iffSeqs_trans`; equivalences of formulas
  with known truth values `iffSeqs_of_false`, `iffSeqs_of_true`, `iffSeqs_of_empty`.
* **Initial sequents, hypotheses, cuts over a list.** `Derives.bot_nil` (`⊥ ⟹`),
  `derives_zero_of_hyp` (a hypothesis `A ⟹`), `Derives.cut_succ_list_le` and
  `Derives.cut_succ_all_le` (cut every formula of a list `As` out of `Γ ⟹ As, Δ`; one
  derivation per formula; the size is additive).
* **Unrolled inductions.** `DerivesEach.of_invariant`: base, step and conclusions as
  `DerivesEach`; the size is `ℓ t₀ + n ℓ t + t'`.
* **Case distinctions.** On one formula: `Derives.by_cases_hyp`, `DerivesEach.by_cases_hyp`,
  and with a budget (a size that does not mention the formula)
  `DerivesEach.by_cases_hyp_le`; each multiplies the size by `3 |A| + 3`, so they can be
  nested a bounded number of times only. **Flat, over a list of cases**:
  `Derives.by_cases_list`, `DerivesEach.by_cases_list` (from a derivation of the cover
  `⟹ A₁, …, A_k` and a derivation of the goal from `⟹ Aᵢ` for every `i`; size
  `s₀ + (m + 1) (t (3M + 9) + 6 m M)`, additive in the number of cases), the indexed form
  `DerivesEach.by_cases_range` (cases `E 0, …, E (k - 1)`) and the form for the pairs of two
  indexed families `DerivesEach.by_cases_range₂` (`k₁ k₂` cases).
* **Structural rules for long conjunctions and disjunctions** (for the carry recurrence):
  `Derives.and_of_subset`, `Derives.andL_and_of_subset`, `Derives.orL_uniform`,
  `Derives.orL_append`, `Derives.andR_uniform`, `Derives.or_intro_le`, `Derives.and_elim_le`
  (with budgets `N`).
* **Laws.** `Law.derivable_iff_derivesEach`, `Law.Derivable.of_concl_eq` (from the list of
  conclusions to the law); `Law.Derivable.apply_nil` (use a law without hypotheses under any
  hypotheses), `Law.Derivable.apply` (use a law, discharging its hypotheses). **One step from
  an abstract law**: `Law.check` (validity of a law over `Fin q` by enumeration, proved by
  `decide`), `Law.valid_of_check`, `Law.stepConst` (irreducible),
  `Law.derivable_of_abstract`, `Law.step_of_abstract`; the bounds of the substituted formulas
  atom by atom: `bdd_vecCons`, `bdd_vecEmpty`, `bdd_mono`, `bdd_of_mem_thr`, `bdd_thr_pair`.
* **The `≡ₙ` calculus.** `DerivesEach.eqSeqs` / `eqSeqs_bit` (introduction and elimination bit
  by bit), `eqSeqs_split` (two ranges of positions), `eqSeqs_refl`, `eqSeqs_symm`,
  `eqSeqs_trans`, `eqSeqs_mono`, `eqSeqs_congr`; `zeroSeqs`, `zeroSeqs_bit`, `zeroSeqs_mono`,
  `zeroSeqs_succ`, `zeroSeqs_cons_bit`, `zeroSeqs_append_mono`, `zeroSeqs_of_eqSeqs_zeroSeqs`
  (from `X ≡ₙ Y` and `Y_i ⟹` to `X_i ⟹`); hypotheses of the law that is being derived:
  `eqSeqs_of_hyps`, `zeroSeqs_of_hyps`; `BitSeq.length_eqSeqs`, `BitSeq.length_zeroSeqs`; the
  passage to the equality judgement of interfaces `mem_interface_eqSeqs_iff`,
  `DerivesEach.interface_eqSeqs`, `DerivesEach.of_interface_eqSeqs`.
* **Bounds.** `BitSeq.Bounded.mono_bdd`, `sizeList_depthList_range_map_le` (the list
  `X_0, …, X_{i-1}`); carries: `carrySize`, `polyBdd_carrySize`, `size_depth_carry_le`,
  `size_depth_borrow_le`, and the initial sequents `carry_zero_derives`,
  `borrow_zero_derives`; sums as operands: `uaddSize`, `polyBdd_uaddSize`,
  `BitSeq.Bounded.lift_uadd`, `bounded_uadd_common` (and `bounded_uadd`, `bounded_usub` of
  `LawTools`); the tactic `bit_arith` (sizes and depths of explicit sequents, with `maj3`,
  `xor3`, `mux` unfolded).

## How to prove a law

The statement is `∃ c, ∀ operands n M e, bounded → (law …).Derivable (e + K) (c * ((n + 1) *
(M + 1)) ^ c)`.

1. **Schemas.** Write every propositional step as a *schema*: a `Law`-valued function of a
   bounded number of formulas, e.g.
   `stepLaw a b c c' x x' := ⟨iffSeqs x (maj3 a b c) ++ … ++ iffSeqs c c', iffSeqs x x'⟩`.
   State two one-line facts for it:
   (i) validity of the abstract instance,
   `(stepLaw (var 0) … (var 5) : Law (Fin 6)).Valid := Law.valid_of_check (by decide)`
   (`by decide +kernel` from about 8 atoms on; 11 atoms take a few seconds);
   (iii) the instances are substitution instances,
   `(stepLaw (var 0) … (var 5) : Law (Fin 6)).subst ![a, …, x'] = stepLaw a … x' := rfl`.
   A schema also replaces every "cut these few sequents": state the wanted sequent as the
   conclusion and the available ones as hypotheses.
2. **Open the statement** with
   `refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
   Law.Derivable.of_le ?core le_rfl (hc n M)⟩`, prove `case core` first and close
   `case hf` by `poly_bdd` at the end. **The size function is never written**: `?f` is
   assigned when the final `exact` of `core` is checked against the goal
   `(law …).Derivable (e + K) (?f n M)`. In `have` statements write `_` for sizes.
3. **In `core`** fix the depth `D := e + K` and state every intermediate fact as
   `Derives H D _ S` or `DerivesEach H D _ Ps`:
   * bounds of the atoms (ii): `hX i hi`, `size_depth_carry_le`, `bounded_uadd`, …; a common
     bound for the atoms of a schema by `bdd_vecCons (bdd_mono h₁) <| … <| bdd_vecEmpty`
     (stated as a separate lemma `…_atoms`);
   * a step: `Law.step_of_abstract _ stepLaw_valid (k := …) (by decide) _ (stepLaw_subst …)
     atoms (by omega) hyps`, where `k` is the depth of the abstract law plus `2` and `hyps`
     is the `DerivesEach` of the hypotheses of the schema, assembled with `.append`, `.cons`,
     `.single`, `.iffSeqs` in the order of the schema; `.head`, `.iff_mp`, … extract
     conclusions;
   * the carry recurrence: `carryRec_derivesEach`, `borrowRec_derivesEach`
     (`AddLawsUnsigned`); a lemma without hypotheses: `(h …).apply_nil rfl`; with
     hypotheses: `(h …).apply (r := …) (by omega) (length_…_hyps …) hyps` (the number of
     hypotheses of a law is a lemma `length_<law>_hyps` next to the law);
   * an induction over bit positions: `DerivesEach.of_invariant Inv n (ℓ := …) hlen h0 hstep
     hconcl`; the lines of the invariants are hypotheses of the steps
     (`DerivesEach.inv_line`, `DerivesEach.iffSeqs_of_hyps`);
   * equational chains: `eqSeqs_trans`, `eqSeqs_symm`, `eqSeqs_refl`; bit by bit:
     `DerivesEach.eqSeqs fun i hi => …`;
   * cases: on a formula `A` (the sign bit of a normal form): `DerivesEach.by_cases_hyp_le A`,
     with the two derivations from `insert ([] ⟹ [A]) H` and `insert ([A] ⟹ []) H`; on a
     family of `poly(n)` cases (the states of a window): `DerivesEach.by_cases_range₂ E E'
     cover₁ cover₂ (fun i hi j hj => …)`, the case `(i, j)` being derived from
     `insert ([] ⟹ [E' j]) (insert ([] ⟹ [E i]) H)`;
   * a law of the package (`c * B ^ c`): `PolyBdd.elim_one`, the general form of the law at
     the formal inputs, and `Law.Derivable.of_concl_eq` with the identification of the
     conclusions of the law (`…Law_concl`, by `rfl` after `addOf_eq_addI`).
4. **Pitfalls.**
   * A size must be an expression in `n`, `M` and constants: not in the position `i`, the
     operands or `e`. Use the horizon `n` in every bound (`size_depth_carry_le … (hi : i ≤ n)`),
     give lengths of lists as explicit numbers (`(m := n)`, `(r := 4 * n)`), choose the
     budgets `N` of the structural rules as expressions in `n`, `M`. If the final `exact`
     fails with a mismatch `… (?f n M)`, some size still mentions another variable.
   * A `_` **under a binder** (`have h : ∀ i < n, DerivesEach H D _ (Inv (i + 1))`) is a
     function of the bound variables: a size that mentions `i` is accepted there without an
     error, and the failure appears later, where a uniform size is expected
     (`of_invariant`, `DerivesEach.eqSeqs`, the final `exact`), as a metavariable that cannot
     be assigned. Look for the bound that was taken at `i` instead of at the horizon.
   * `have h : Derives H D _ S := by …` is rejected (the `_` must be known before the tactic
     block runs): write `:= (by …)`, a term, or `fun j hj => by …`.
   * The last step of `core` is `have fin := …` (or `have fin : DerivesEach H D _ Ps := …`)
     followed by `exact fin`: the term is elaborated on its own, and only then its type is
     compared with the goal, which assigns `?f`. An `exact` of the same term elaborates it
     against the type with the unknown `?f n M` and fails or postpones.
   * `.mono_depth` finds the new depth from the expected type and proves `d ≤ d'` by
     `omega`. In a `have` without a type there is no expected type: write
     `.mono_depth (d' := e + 9 + 48)`. `omega` does not unfold the constants `addD₀`,
     `sumD₀`: for them pass the proof, `.mono_depth (d' := addD₀) (by decide)`.
   * The arguments of `hc` must be variables. For a statement with base `max W n + 1` or
     `B + B' + 1` name the horizon first (`obtain ⟨m, hm⟩ : ∃ m, m = max W n := ⟨_, rfl⟩`,
     `rw [← hm]`, then `hc m M`) and express all sizes in `m`. The same for a statement whose
     size has extra parameters (sizes `t₁, t₂` of given derivations: base
     `M + t₁ + t₂ + 1`): name `M₁ = M + t₁ + t₂`, use `hc m M₁` and relax every given
     derivation to the size `M₁`. A long common bound may be named inside `core`
     (`obtain ⟨K, hK⟩ : ∃ K, K = … := ⟨_, rfl⟩`) to keep the terms small, with `subst hK`
     before the final `exact fin`.
   * Operands with different bounds (`Z` and `X + Y`) need a common bound: the sum of the
     size bounds (`BitSeq.Bounded.mono_bdd`, `uaddSize`); `M ≤ 12 * (M + 1) * n ^ 2` is false
     for `n = 0`.
   * `poly_bdd` must run after `core` (it would loop on an unassigned `?f`). It does not
     unfold definitions: a size function of your own needs a lemma `PolyBdd g` and a rule
     ``macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp h)``.
     Never register a rule without `with_reducible`: up to unfolding, a product with a
     successor factor is a sum, and the kernel then evaluates the constants `Law.stepConst …`.
   * Nested case distinctions multiply the size by `3 M + 3` per level: more than a bounded
     number of them (one per bit of a block) is not polynomial. Use one flat distinction over
     all the cases (`by_cases_list`), with a derivable cover.
   * `decide` proves closed goals only: validity and depth of an *abstract* law, `addD₀`.
     Lengths of hypothesis lists at actual operands are lemmas proved by `simp only […]` and
     `omega`.
-/

namespace TC0SubExp

universe u v

open Formula

namespace ArithImpl

/-! ### Polynomial bounds -/

/-- `PolyBdd f`: the function `f n M` of the horizon `n` and of the operand size `M` is bounded
by `c ((n + 1) (M + 1)) ^ c` for some constant `c`: the form of the size bounds of the laws of
the addition family. -/
@[blueprint "aux:arithimpl-calc-polybdd"
  (statement := /-- A function $f\colon\mathbb N^2\to\mathbb N$ is \emph{polynomially bounded}
    (in the horizon $n$ and the operand size $M$) if there is $c$ with
    $f(n,M)\le c\,((n+1)(M+1))^c$ for all $n,M$. This is the form of the size bounds of the
    laws of the addition family. -/)]
def PolyBdd (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ n M : ℕ, f n M ≤ c * ((n + 1) * (M + 1)) ^ c

@[blueprint "aux:arithimpl-calc-polybase-pos"
  (statement := /-- $(n+1)(M+1)\ge1$. -/)]
theorem polyBase_pos (n M : ℕ) : 1 ≤ (n + 1) * (M + 1) :=
  Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos M)

@[blueprint "aux:arithimpl-calc-polybound-mono"
  (statement := /-- For $n\le n'$ and $M\le M'$:
    $c\,((n+1)(M+1))^c\le c\,((n'+1)(M'+1))^c$. -/)]
theorem polyBound_mono {c n n' M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') :
    c * ((n + 1) * (M + 1)) ^ c ≤ c * ((n' + 1) * (M' + 1)) ^ c :=
  Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.succ_le_succ hn) (Nat.succ_le_succ hM)) _)

namespace PolyBdd

variable {f g h : ℕ → ℕ → ℕ}

@[blueprint "aux:arithimpl-calc-polybdd-of-le"
  (statement := /-- If $f(n,M)\le a\,((n+1)(M+1))^b$ for all $n,M$, then $f$ is polynomially
    bounded (with $c=a+b$). -/)]
theorem of_le {a b : ℕ} (hf : ∀ n M, f n M ≤ a * ((n + 1) * (M + 1)) ^ b) : PolyBdd f :=
  ⟨a + b, fun n M => (hf n M).trans (Nat.mul_le_mul (Nat.le_add_right a b)
    (Nat.pow_le_pow_right (polyBase_pos n M) (Nat.le_add_left b a)))⟩

@[blueprint "aux:arithimpl-calc-polybdd-mono"
  (statement := /-- A function dominated by a polynomially bounded function is polynomially
    bounded. -/)]
theorem mono (hf : PolyBdd f) (hg : ∀ n M, g n M ≤ f n M) : PolyBdd g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun n M => (hg n M).trans (hc n M)⟩

@[blueprint "aux:arithimpl-calc-polybdd-const"
  (statement := /-- Constant functions are polynomially bounded. -/)]
theorem const (k : ℕ) : PolyBdd fun _ _ => k :=
  of_le (a := k) (b := 0) fun _ _ => by simp

@[blueprint "aux:arithimpl-calc-polybdd-fst"
  (statement := /-- The projection $(n,M)\mapsto n$ is polynomially bounded. -/)]
theorem fst : PolyBdd fun n _ => n :=
  of_le (a := 1) (b := 1) fun n M => by
    rw [one_mul, pow_one]
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))

@[blueprint "aux:arithimpl-calc-polybdd-snd"
  (statement := /-- The projection $(n,M)\mapsto M$ is polynomially bounded. -/)]
theorem snd : PolyBdd fun _ M => M :=
  of_le (a := 1) (b := 1) fun n M => by
    rw [one_mul, pow_one]
    exact (Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))

@[blueprint "aux:arithimpl-calc-polybdd-add"
  (statement := /-- The sum of two polynomially bounded functions is polynomially
    bounded. -/)]
theorem add (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun n M => f n M + g n M := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine of_le (a := a + b) (b := a + b) fun n M => ?_
  have hx := polyBase_pos n M
  calc f n M + g n M
      ≤ a * ((n + 1) * (M + 1)) ^ a + b * ((n + 1) * (M + 1)) ^ b :=
        Nat.add_le_add (ha n M) (hb n M)
    _ ≤ a * ((n + 1) * (M + 1)) ^ (a + b) + b * ((n + 1) * (M + 1)) ^ (a + b) :=
        Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.le_add_right a b)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (Nat.le_add_left b a)))
    _ = (a + b) * ((n + 1) * (M + 1)) ^ (a + b) := (Nat.add_mul _ _ _).symm

@[blueprint "aux:arithimpl-calc-polybdd-mul"
  (statement := /-- The product of two polynomially bounded functions is polynomially
    bounded. -/)]
theorem mul (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun n M => f n M * g n M := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine of_le (a := a * b) (b := a + b) fun n M => ?_
  calc f n M * g n M
      ≤ a * ((n + 1) * (M + 1)) ^ a * (b * ((n + 1) * (M + 1)) ^ b) :=
        Nat.mul_le_mul (ha n M) (hb n M)
    _ = a * b * ((n + 1) * (M + 1)) ^ (a + b) := by
        rw [pow_add]
        ring

@[blueprint "aux:arithimpl-calc-polybdd-pow"
  (statement := /-- A power with a constant exponent of a polynomially bounded function is
    polynomially bounded. -/)]
theorem pow (hf : PolyBdd f) (k : ℕ) : PolyBdd fun n M => f n M ^ k := by
  obtain ⟨a, ha⟩ := hf
  refine of_le (a := a ^ k) (b := a * k) fun n M => ?_
  calc f n M ^ k ≤ (a * ((n + 1) * (M + 1)) ^ a) ^ k := Nat.pow_le_pow_left (ha n M) k
    _ = a ^ k * ((n + 1) * (M + 1)) ^ (a * k) := by rw [mul_pow, ← pow_mul]

@[blueprint "aux:arithimpl-calc-polybdd-max"
  (statement := /-- The maximum of two polynomially bounded functions is polynomially
    bounded. -/)]
theorem max (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun n M => Max.max (f n M) (g n M) :=
  (hf.add hg).mono fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

@[blueprint "aux:arithimpl-calc-polybdd-sub"
  (statement := /-- A truncated difference $f-g$ with $f$ polynomially bounded is
    polynomially bounded. -/)]
theorem sub (hf : PolyBdd f) (g : ℕ → ℕ → ℕ) : PolyBdd fun n M => f n M - g n M :=
  hf.mono fun _ _ => Nat.sub_le _ _

@[blueprint "aux:arithimpl-calc-polybdd-comp"
  (statement := /-- \emph{Composition.} If $f,g,h$ are polynomially bounded, so is
    $(n,M)\mapsto f(g(n,M),h(n,M))$ (no monotonicity of $f$ is needed: the bound of $f$ is
    monotone). -/)]
theorem comp (hf : PolyBdd f) (hg : PolyBdd g) (hh : PolyBdd h) :
    PolyBdd fun n M => f (g n M) (h n M) := by
  obtain ⟨c, hc⟩ := hf
  exact ((const c).mul (((hg.add (const 1)).mul (hh.add (const 1))).pow c)).mono
    fun n M => hc _ _

@[blueprint "aux:arithimpl-calc-polybdd-bound"
  (statement := /-- The bound $(n,M)\mapsto c\,((n+1)(M+1))^c$ itself is polynomially
    bounded. -/)]
theorem bound (c : ℕ) : PolyBdd fun n M => c * ((n + 1) * (M + 1)) ^ c :=
  ⟨c, fun _ _ => le_rfl⟩

@[blueprint "aux:arithimpl-calc-polybdd-elim"
  (statement := /-- \emph{From a size function to the constant of a statement.} To prove a
    statement $P$ it suffices to prove it from
    $\forall n\,M,\ f(n,M)\le c\,((n+1)(M+1))^c$ for an arbitrary $c$, where $f$ is some
    polynomially bounded function. (In the proofs $P$ is
    $\exists c\,\forall\dots$, and $f$ is the size of the derivation that is constructed; it
    is found by unification.) -/)]
theorem elim {P : Prop} (hf : PolyBdd f)
    (hP : ∀ c : ℕ, (∀ n M, f n M ≤ c * ((n + 1) * (M + 1)) ^ c) → P) : P := by
  obtain ⟨c, hc⟩ := hf
  exact hP c hc

@[blueprint "aux:arithimpl-calc-polybdd-elim-diag"
  (statement := /-- \emph{The diagonal form.} If $f$ is polynomially bounded, there is $c$
    with $f(B,B)\le c\,B^c$ for all $B\ge1$ (the form of the size bounds of the package). To
    prove a statement $P$ it suffices to prove it from such a bound. -/)]
theorem elim_diag {P : Prop} (hf : PolyBdd f)
    (hP : ∀ c : ℕ, (∀ B, 1 ≤ B → f B B ≤ c * B ^ c) → P) : P := by
  obtain ⟨c, hc⟩ := hf
  refine hP (c * 4 ^ c + 2 * c) fun B hB => (hc B B).trans ?_
  have h1 : (B + 1) * (B + 1) ≤ 4 * B ^ 2 := by nlinarith
  calc c * ((B + 1) * (B + 1)) ^ c ≤ c * (4 * B ^ 2) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 c)
    _ = c * 4 ^ c * B ^ (2 * c) := by rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ (c * 4 ^ c + 2 * c) * B ^ (c * 4 ^ c + 2 * c) :=
        Nat.mul_le_mul (Nat.le_add_right _ _)
          (Nat.pow_le_pow_right hB (Nat.le_add_left _ _))

@[blueprint "aux:arithimpl-calc-polybdd-elim-one"
  (statement := /-- \emph{The form of the package, one variable.} If $(n,M)\mapsto g(n)$ is
    polynomially bounded, there is $c$ with $g(B)\le c\,B^c$ for all $B\ge1$; to prove a
    statement $P$ it suffices to prove it from such a bound. (For the laws of the package: the
    size of the derivation is a function $g$ of the width $B$ alone, found by
    unification.) -/)]
theorem elim_one {P : Prop} {g : ℕ → ℕ} (hg : PolyBdd fun n _ => g n)
    (hP : ∀ c : ℕ, (∀ B, 1 ≤ B → g B ≤ c * B ^ c) → P) : P :=
  hg.elim_diag hP

end PolyBdd

/-- One step of the tactic `poly_bdd`: a closure property of `PolyBdd` is applied to a goal
`PolyBdd fun n M => e`. The rules are tried in this order: the rules registered later by
`macro_rules` (the last one first), then the structural rules for `^`, `*`, `+`, `max`, `-`,
then the leaves (a constant, `n`, `M`, a hypothesis).

Every rule matches the expression `e` **syntactically** (`with_reducible`): with the default
transparency `apply PolyBdd.add` also succeeds on a product `C * (A + 1)` or on a power
`(W + 1) ^ 3`, by unfolding `Nat.mul` and `Nat.pow` (a successor in the second factor or in
the base is enough); the proof term then makes the kernel evaluate the constants
`Law.stepConst …` (`deep recursion detected` after minutes) or the elaborator time out. A new
rule must be syntactic too:
``macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp h)``
for `h : PolyBdd g` (it applies to `fun n M => g (a n M) (b n M)`, with `g` not unfolded). -/
syntax "poly_bdd_step" : tactic

-- The leaves (tried last).
macro_rules | `(tactic| poly_bdd_step) => `(tactic| assumption)
macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible exact PolyBdd.snd)
macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible exact PolyBdd.fst)
macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible exact PolyBdd.const _)
-- The structural rules: sums after products and powers.
macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.sub)
macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.max)
macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.add)
macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.mul)
macro_rules | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.pow)

/-- `poly_bdd` proves a goal `PolyBdd fun n M => e` for an expression `e` built from `n`, `M`
and constants by `+`, `*`, `^` (constant exponent), `max`, `-` and functions registered by
`macro_rules` for `poly_bdd_step` (`carrySize`, `uaddSize`) or available as hypotheses. The
expression is decomposed syntactically (see `poly_bdd_step`): definitions are not unfolded,
and the proof term has the shape of the expression. -/
macro "poly_bdd" : tactic => `(tactic| repeat' poly_bdd_step)

end ArithImpl

/-! ### Lists of derivable sequents -/

namespace PTK

variable {V : Type u} {hyps hyps' : Set (Sequent V)} {d d' s s' s₁ s₂ t : ℕ}
  {P : Sequent V} {Ps Qs : List (Sequent V)} {A B F G H : Formula V}
  {Γ Δ : List (Formula V)}

/-- `DerivesEach hyps d s Ps`: every sequent of the list `Ps` has a PTK derivation from `hyps`
of depth at most `d` and size at most `s` (one derivation per sequent; compare `DerivesAll`,
where one derivation contains all of them). -/
@[blueprint "aux:arithimpl-calc-deriveseach"
  (statement := /-- For a list $L$ of sequents, $\mathsf{PTK}[d,s]\vdash^{\mathrm{each}}_{
    \mathcal H}L$ means $\mathsf{PTK}[d,s]\vdash_{\mathcal H}P$ for every $P\in L$ (one
    derivation per sequent, each within the bounds). A law $L$ is derivable with depth $d$ and
    size $s$ iff this holds for its conclusions from its hypotheses. -/)]
def DerivesEach (hyps : Set (Sequent V)) (d s : ℕ) (Ps : List (Sequent V)) : Prop :=
  ∀ P ∈ Ps, Derives hyps d s P

namespace DerivesEach

@[blueprint "aux:arithimpl-calc-each-nil"
  (statement := /-- The empty list of sequents is derivable (with size $0$). -/)]
theorem nil : DerivesEach hyps d 0 [] := fun _ h => absurd h List.not_mem_nil

@[blueprint "aux:arithimpl-calc-each-mono"
  (statement := /-- Derivability of each sequent of a list is monotone in the depth, in the
    size and in the hypotheses. -/)]
theorem mono (h : DerivesEach hyps d s Ps) (hd : d ≤ d') (hs : s ≤ s') (hsub : hyps ⊆ hyps') :
    DerivesEach hyps' d' s' Ps :=
  fun P hP => (h P hP).mono hd hs hsub

@[blueprint "aux:arithimpl-calc-each-mono-bounds"
  (statement := /-- Derivability of each sequent of a list is monotone in the depth and in
    the size. -/)]
theorem mono_bounds (h : DerivesEach hyps d s Ps) (hd : d ≤ d') (hs : s ≤ s') :
    DerivesEach hyps d' s' Ps :=
  h.mono hd hs Set.Subset.rfl

@[blueprint "aux:arithimpl-calc-each-mono-depth"
  (statement := /-- Derivability of each sequent of a list is monotone in the depth (the side
    condition $d\le d'$ is discharged by linear arithmetic). -/)]
theorem mono_depth (h : DerivesEach hyps d s Ps) (hd : d ≤ d' := by omega) :
    DerivesEach hyps d' s Ps :=
  h.mono hd le_rfl Set.Subset.rfl

@[blueprint "aux:arithimpl-calc-each-mono-hyps"
  (statement := /-- Derivability of each sequent of a list is monotone in the hypotheses. -/)]
theorem mono_hyps (h : DerivesEach hyps d s Ps) (hsub : hyps ⊆ hyps') :
    DerivesEach hyps' d s Ps :=
  h.mono le_rfl le_rfl hsub

@[blueprint "aux:arithimpl-calc-each-single"
  (statement := /-- A derivable sequent is a derivable list of one sequent. -/)]
theorem single (h : Derives hyps d s P) : DerivesEach hyps d s [P] := fun Q hQ => by
  rw [List.mem_singleton.1 hQ]
  exact h

@[blueprint "aux:arithimpl-calc-each-cons"
  (statement := /-- If $P$ is derivable with size $s_1$ and each sequent of $L$ with size
    $s_2$, then each sequent of $(P,L)$ is derivable with size $s_1+s_2$. -/)]
theorem cons (hP : Derives hyps d s₁ P) (h : DerivesEach hyps d s₂ Ps) :
    DerivesEach hyps d (s₁ + s₂) (P :: Ps) := fun Q hQ => by
  rcases List.mem_cons.1 hQ with rfl | hQ
  · exact hP.mono_bounds le_rfl (Nat.le_add_right _ _)
  · exact (h Q hQ).mono_bounds le_rfl (Nat.le_add_left _ _)

@[blueprint "aux:arithimpl-calc-each-append"
  (statement := /-- If each sequent of $L_1$ is derivable with size $s_1$ and each sequent of
    $L_2$ with size $s_2$, then each sequent of $L_1,L_2$ is derivable with size
    $s_1+s_2$. -/)]
theorem append (h₁ : DerivesEach hyps d s₁ Ps) (h₂ : DerivesEach hyps d s₂ Qs) :
    DerivesEach hyps d (s₁ + s₂) (Ps ++ Qs) := fun Q hQ => by
  rcases List.mem_append.1 hQ with hQ | hQ
  · exact (h₁ Q hQ).mono_bounds le_rfl (Nat.le_add_right _ _)
  · exact (h₂ Q hQ).mono_bounds le_rfl (Nat.le_add_left _ _)

@[blueprint "aux:arithimpl-calc-each-of-subset"
  (statement := /-- If each sequent of $L$ is derivable and every sequent of $L'$ occurs in
    $L$, then each sequent of $L'$ is derivable within the same bounds. -/)]
theorem of_subset (h : DerivesEach hyps d s Ps) (hQ : Qs ⊆ Ps) : DerivesEach hyps d s Qs :=
  fun Q hQ' => h Q (hQ hQ')

@[blueprint "aux:arithimpl-calc-each-left"
  (statement := /-- If each sequent of $L_1,L_2$ is derivable, so is each sequent of
    $L_1$. -/)]
theorem left (h : DerivesEach hyps d s (Ps ++ Qs)) : DerivesEach hyps d s Ps :=
  h.of_subset (List.subset_append_left _ _)

@[blueprint "aux:arithimpl-calc-each-right"
  (statement := /-- If each sequent of $L_1,L_2$ is derivable, so is each sequent of
    $L_2$. -/)]
theorem right (h : DerivesEach hyps d s (Ps ++ Qs)) : DerivesEach hyps d s Qs :=
  h.of_subset (List.subset_append_right _ _)

@[blueprint "aux:arithimpl-calc-each-head"
  (statement := /-- If each sequent of $(P,L)$ is derivable, so is $P$. -/)]
theorem head (h : DerivesEach hyps d s (P :: Ps)) : Derives hyps d s P :=
  h P List.mem_cons_self

@[blueprint "aux:arithimpl-calc-each-tail"
  (statement := /-- If each sequent of $(P,L)$ is derivable, so is each sequent of $L$. -/)]
theorem tail (h : DerivesEach hyps d s (P :: Ps)) : DerivesEach hyps d s Ps :=
  h.of_subset (List.subset_cons_self _ _)

@[blueprint "aux:arithimpl-calc-each-of-hyps"
  (statement := /-- Sequents of $\mathcal H$ of depth $\le d$ and size $\le s$ are derivable
    from $\mathcal H$ with depth $d$ and size $s$ (one-line derivations). -/)]
theorem of_hyps (hmem : ∀ P ∈ Ps, P ∈ hyps) (hd : ∀ P ∈ Ps, P.depth ≤ d)
    (hs : ∀ P ∈ Ps, P.size ≤ s) : DerivesEach hyps d s Ps :=
  fun P hP => Derives.hyp_le (hmem P hP) (hd P hP) (hs P hP)

@[blueprint "aux:arithimpl-calc-each-derivesall"
  (statement := /-- If each of the $\ell$ sequents of $L$ is derivable with size $s$, one
    derivation of size $\ell s$ contains all of them. -/)]
theorem derivesAll (h : DerivesEach hyps d s Ps) : DerivesAll hyps d (Ps.length * s) Ps := by
  have := (derivesAll_nil (hyps := hyps) (d := d)).step (Qs := Ps) (t := s)
    fun Q hQ => (h Q hQ).mono_hyps Set.subset_union_left
  rwa [Nat.zero_add] at this

/-! #### Equivalences `F ⟺ G` -/

@[blueprint "aux:arithimpl-calc-each-iffseqs"
  (statement := /-- From derivations of $F\Rightarrow G$ (size $s_1$) and $G\Rightarrow F$
    (size $s_2$): each sequent of $F\Leftrightarrow G$ is derivable with size $s_1+s_2$. -/)]
theorem iffSeqs (h₁ : Derives hyps d s₁ ([F] ⟹ [G])) (h₂ : Derives hyps d s₂ ([G] ⟹ [F])) :
    DerivesEach hyps d (s₁ + s₂) (Formula.iffSeqs F G) :=
  cons h₁ (single h₂)

@[blueprint "aux:arithimpl-calc-each-iff-mp"
  (statement := /-- From $F\Leftrightarrow G$: the sequent $F\Rightarrow G$. -/)]
theorem iff_mp (h : DerivesEach hyps d s (Formula.iffSeqs F G)) :
    Derives hyps d s ([F] ⟹ [G]) :=
  h _ (by simp [Formula.iffSeqs])

@[blueprint "aux:arithimpl-calc-each-iff-mpr"
  (statement := /-- From $F\Leftrightarrow G$: the sequent $G\Rightarrow F$. -/)]
theorem iff_mpr (h : DerivesEach hyps d s (Formula.iffSeqs F G)) :
    Derives hyps d s ([G] ⟹ [F]) :=
  h _ (by simp [Formula.iffSeqs])

@[blueprint "aux:arithimpl-calc-each-iff-symm"
  (statement := /-- From $F\Leftrightarrow G$: $G\Leftrightarrow F$ (the same two
    sequents). -/)]
theorem iffSeqs_symm (h : DerivesEach hyps d s (Formula.iffSeqs F G)) :
    DerivesEach hyps d s (Formula.iffSeqs G F) :=
  h.of_subset (by simp [Formula.iffSeqs])

@[blueprint "aux:arithimpl-calc-each-iff-refl"
  (statement := /-- $F\Leftrightarrow F$ is derivable with depth $\mathrm{dp}(F)$ and size
    $2|F|+1$ (an initial sequent). -/)]
theorem iffSeqs_refl (F : Formula V) :
    DerivesEach hyps F.depth (2 * F.size + 1) (Formula.iffSeqs F F) :=
  fun P hP => by
    have : P = ([F] ⟹ [F]) := by simpa [Formula.iffSeqs] using hP
    rw [this]
    exact Derives.ax F

@[blueprint "aux:arithimpl-calc-each-iff-refl-le"
  (statement := /-- For a formula $F$ of size $\le M$ and depth $\le e$:
    $F\Leftrightarrow F$ is derivable with depth $e$ and size $2M+1$. -/)]
theorem iffSeqs_refl_le {M e : ℕ} (hF : F.size ≤ M ∧ F.depth ≤ e) :
    DerivesEach hyps e (2 * M + 1) (Formula.iffSeqs F F) :=
  (iffSeqs_refl F).mono_bounds hF.2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hF.1) 1)

@[blueprint "aux:arithimpl-calc-each-iff-trans"
  (statement := /-- From $F\Leftrightarrow G$ (size $s_1$) and $G\Leftrightarrow H$ (size
    $s_2$): $F\Leftrightarrow H$ with size $4(s_1+s_2)$ (one cut per sequent). -/)]
theorem iffSeqs_trans (h₁ : DerivesEach hyps d s₁ (Formula.iffSeqs F G))
    (h₂ : DerivesEach hyps d s₂ (Formula.iffSeqs G H)) :
    DerivesEach hyps d (4 * (s₁ + s₂)) (Formula.iffSeqs F H) := fun P hP => by
  have hP' : P = ([F] ⟹ [H]) ∨ P = ([H] ⟹ [F]) := by simpa [Formula.iffSeqs] using hP
  rcases hP' with rfl | rfl
  · exact h₁.iff_mp.cut_append_le (Γ₁ := [F]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [H]) h₂.iff_mp
  · exact (h₂.iff_mpr.cut_append_le (Γ₁ := [H]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [F])
      h₁.iff_mpr).mono_bounds le_rfl (by omega)

@[blueprint "aux:arithimpl-calc-each-iff-of-hyps"
  (statement := /-- If the two sequents of $F\Leftrightarrow G$ are in $\mathcal H$ and
    $F,G$ have size $\le M$ and depth $\le e$, they are derivable from $\mathcal H$ with
    depth $e$ and size $2M+1$. -/)]
theorem iffSeqs_of_hyps {M e : ℕ} (hmem : ∀ P ∈ Formula.iffSeqs F G, P ∈ hyps)
    (hF : F.size ≤ M ∧ F.depth ≤ e) (hG : G.size ≤ M ∧ G.depth ≤ e) :
    DerivesEach hyps e (2 * M + 1) (Formula.iffSeqs F G) := by
  refine of_hyps hmem (fun P hP => ?_) (fun P hP => ?_) <;>
  · have hP' : P = ([F] ⟹ [G]) ∨ P = ([G] ⟹ [F]) := by simpa [Formula.iffSeqs] using hP
    rcases hP' with rfl | rfl <;> seq_arith

@[blueprint "aux:arithimpl-calc-each-iff-of-false"
  (statement := /-- \emph{Two false formulas are equivalent.} From $F\Rightarrow$ (size
    $s_1$) and $G\Rightarrow$ (size $s_2$), for $F,G$ of size $\le M$ and depth $\le d$:
    $F\Leftrightarrow G$ with size $s_1+s_2+2(2M+1)$ (weakening). -/)]
theorem iffSeqs_of_false {M : ℕ} (hF : Derives hyps d s₁ ([F] ⟹ []))
    (hG : Derives hyps d s₂ ([G] ⟹ [])) (bF : F.size ≤ M ∧ F.depth ≤ d)
    (bG : G.size ≤ M ∧ G.depth ≤ d) :
    DerivesEach hyps d ((s₁ + (2 * M + 1)) + (s₂ + (2 * M + 1))) (Formula.iffSeqs F G) :=
  DerivesEach.iffSeqs
    (hF.weaken_le (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith))
    (hG.weaken_le (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith))

@[blueprint "aux:arithimpl-calc-each-iff-of-true"
  (statement := /-- \emph{Two true formulas are equivalent.} From $\Rightarrow F$ (size
    $s_1$) and $\Rightarrow G$ (size $s_2$), for $F,G$ of size $\le M$ and depth $\le d$:
    $F\Leftrightarrow G$ with size $s_1+s_2+2(2M+1)$ (weakening). -/)]
theorem iffSeqs_of_true {M : ℕ} (hF : Derives hyps d s₁ ([] ⟹ [F]))
    (hG : Derives hyps d s₂ ([] ⟹ [G])) (bF : F.size ≤ M ∧ F.depth ≤ d)
    (bG : G.size ≤ M ∧ G.depth ≤ d) :
    DerivesEach hyps d ((s₂ + (2 * M + 1)) + (s₁ + (2 * M + 1))) (Formula.iffSeqs F G) :=
  DerivesEach.iffSeqs
    (hG.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith))
    (hF.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith))

@[blueprint "aux:arithimpl-calc-each-iff-of-empty"
  (statement := /-- \emph{From the empty sequent.} If the empty sequent is derivable with
    size $s$, then $F\Leftrightarrow G$ is derivable with size $2s+2(2M+1)$, for $F,G$ of size
    $\le M$ and depth $\le d$ (weakening). -/)]
theorem iffSeqs_of_empty {M : ℕ} (h : Derives hyps d s ([] ⟹ []))
    (bF : F.size ≤ M ∧ F.depth ≤ d) (bG : G.size ≤ M ∧ G.depth ≤ d) :
    DerivesEach hyps d ((s + (2 * M + 1)) + (s + (2 * M + 1))) (Formula.iffSeqs F G) :=
  DerivesEach.iffSeqs
    (h.weaken_le (List.nil_subset _) (List.nil_subset _) (by seq_arith) (by seq_arith))
    (h.weaken_le (List.nil_subset _) (List.nil_subset _) (by seq_arith) (by seq_arith))

end DerivesEach

@[blueprint "aux:arithimpl-calc-derivesall-each"
  (statement := /-- If one derivation of depth $\le d$ and size $\le s$ contains all sequents
    of $L$, each of them is derivable with depth $d$ and size $s$. -/)]
theorem DerivesAll.derivesEach (h : DerivesAll hyps d s Ps) : DerivesEach hyps d s Ps :=
  fun _ hP => h.derives hP

@[blueprint "aux:arithimpl-calc-derives-mono-depth"
  (statement := /-- Derivability is monotone in the depth (the side condition $d\le d'$ is
    discharged by linear arithmetic). -/)]
theorem Derives.mono_depth (h : Derives hyps d s P) (hd : d ≤ d' := by omega) :
    Derives hyps d' s P :=
  h.mono_bounds hd le_rfl

/-! ### Initial sequents, hypotheses, cuts over a list -/

@[blueprint "aux:arithimpl-calc-bot-nil"
  (statement := /-- The sequent $\bot\Rightarrow$ is an initial sequent: it is derivable with
    depth $1$ and size $2$. -/)]
theorem Derives.bot_nil : Derives hyps 1 2 ([(Formula.bot : Formula V)] ⟹ []) :=
  Derives.rule₀_le (.bot 1 [] (by simp)) rfl rfl (by seq_arith) (by seq_arith)

@[blueprint "aux:arithimpl-calc-zero-of-hyp"
  (statement := /-- If the sequent $A\Rightarrow$ is in $\mathcal H$ and $A$ has size $\le M$
    and depth $\le e$, it is derivable from $\mathcal H$ with depth $e$ and size $M+1$. -/)]
theorem derives_zero_of_hyp {M e : ℕ} (hmem : ([A] ⟹ []) ∈ hyps)
    (hA : A.size ≤ M ∧ A.depth ≤ e) : Derives hyps e (M + 1) ([A] ⟹ []) :=
  Derives.hyp_le hmem (by seq_arith) (by seq_arith)

@[blueprint "aux:arithimpl-calc-cut-succ-list"
  (statement := /-- \emph{Cutting a list of succedent formulas, with a budget.} If
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$ for each of the at most
    $m$ formulas $A$ of $\mathbf A$,
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathbf A,\Delta$ and
    $|\Gamma\Rightarrow\mathbf A,\Delta|\le L$, then
    $\mathsf{PTK}[d,\ s+m\,(t+5L)]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$ (one cut per
    formula of $\mathbf A$; the given derivation is used once). -/)]
theorem Derives.cut_succ_list_le (As : List (Formula V)) {L m : ℕ}
    (hAs : ∀ A ∈ As, Derives hyps d t (A :: Γ ⟹ Δ)) (h : Derives hyps d s (Γ ⟹ As ++ Δ))
    (hm : As.length ≤ m) (hL : (Γ ⟹ As ++ Δ).size ≤ L) :
    Derives hyps d (s + m * (t + 5 * L)) (Γ ⟹ Δ) := by
  /-- Induction on the list, for all $s$ and $m$: cut the first formula, then apply the
  induction hypothesis to the remaining ones. -/
  induction As generalizing s m with
  | nil => exact (show Derives hyps d s (Γ ⟹ Δ) from h).mono_bounds le_rfl (Nat.le_add_right _ _)
  | cons A As ih =>
    have h' : Derives hyps d s (Γ ⟹ A :: (As ++ Δ)) := h
    have hd := h'.depth_le
    have hL' : (Γ ⟹ A :: (As ++ Δ)).size ≤ L := hL
    simp only [Sequent.size_mk, Sequent.depth_mk, sizeList_cons, depthList_cons] at hd hL'
    have c := h'.cut_le (Γ := Γ) (Δ := As ++ Δ) (L := L) (hAs A List.mem_cons_self)
      (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _)
      (List.subset_append_right _ _)
      (by simp only [Sequent.depth_mk]; omega) (by simp only [Sequent.size_mk]; omega) (by omega)
    have hm' : As.length ≤ m - 1 := by
      simp only [List.length_cons] at hm
      omega
    refine (ih (fun B hB => hAs B (List.mem_cons_of_mem _ hB)) c hm'
      (by simp only [Sequent.size_mk]; omega)).mono_bounds le_rfl ?_
    simp only [List.length_cons] at hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.succ_mul]
    omega

@[blueprint "aux:arithimpl-calc-cut-succ-all"
  (statement := /-- \emph{Cutting the whole succedent.} If
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A,\Gamma\Rightarrow$ for each of the at most $m$
    formulas $A$ of $\mathbf A$, $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathbf A$
    and $|\Gamma\Rightarrow\mathbf A|\le L$, then
    $\mathsf{PTK}[d,\ s+m\,(t+5L)]\vdash_{\mathcal H}\Gamma\Rightarrow{}$. -/)]
theorem Derives.cut_succ_all_le (As : List (Formula V)) {L m : ℕ}
    (hAs : ∀ A ∈ As, Derives hyps d t (A :: Γ ⟹ [])) (h : Derives hyps d s (Γ ⟹ As))
    (hm : As.length ≤ m) (hL : (Γ ⟹ As).size ≤ L) :
    Derives hyps d (s + m * (t + 5 * L)) (Γ ⟹ []) :=
  Derives.cut_succ_list_le As hAs (by rwa [List.append_nil]) hm (by rwa [List.append_nil])

/-! ### Unrolled inductions with an invariant -/

@[blueprint "aux:arithimpl-calc-each-inv-line"
  (statement := /-- In the step of an unrolled induction the lines of the invariants
    $\mathrm{Inv}_j$, $j\le i$, are hypotheses: if the sequents of $\mathrm{Inv}_j$ have
    depth $\le d$ and size $\le s$, each of them is derivable from
    $\mathcal H\cup\mathrm{Inv}_0\cup\dots\cup\mathrm{Inv}_i$ with depth $d$ and size $s$. -/)]
theorem DerivesEach.inv_line {Inv : ℕ → List (Sequent V)} {i j : ℕ} (hj : j ≤ i)
    (hd : ∀ P ∈ Inv j, P.depth ≤ d) (hs : ∀ P ∈ Inv j, P.size ≤ s) :
    DerivesEach (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) d s (Inv j) :=
  DerivesEach.of_hyps (fun _ hP => Or.inr ⟨j, hj, hP⟩) hd hs

@[blueprint "aux:arithimpl-calc-of-invariant"
  (statement := /-- \emph{Unrolled induction with an invariant.} Let
    $\mathrm{Inv}_0,\dots,\mathrm{Inv}_n$ be lists of at most $\ell$ sequents and $L$ a list
    of sequents such that
    \begin{itemize}
    \item each sequent of $\mathrm{Inv}_0$ is derivable from $\mathcal H$ with size $t_0$;
    \item for $i<n$, each sequent of $\mathrm{Inv}_{i+1}$ is derivable from
      $\mathcal H\cup\mathrm{Inv}_0\cup\dots\cup\mathrm{Inv}_i$ with size $t$;
    \item each sequent of $L$ is derivable from
      $\mathcal H\cup\mathrm{Inv}_0\cup\dots\cup\mathrm{Inv}_n$ with size $t'$
    \end{itemize}
    (all with depth $d$). Then each sequent of $L$ is derivable from $\mathcal H$ with depth
    $d$ and size $\ell\,t_0+n\,\ell\,t+t'$. -/)]
theorem DerivesEach.of_invariant {t₀ t' ℓ : ℕ} (Inv : ℕ → List (Sequent V)) (n : ℕ)
    (hlen : ∀ i ≤ n, (Inv i).length ≤ ℓ) (h0 : DerivesEach hyps d t₀ (Inv 0))
    (hstep : ∀ i < n, DerivesEach (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) d t (Inv (i + 1)))
    (hQ : DerivesEach (hyps ∪ {P | ∃ j ≤ n, P ∈ Inv j}) d t' Qs) :
    DerivesEach hyps d (ℓ * t₀ + n * (ℓ * t) + t') Qs := by
  /-- One dag-like derivation contains all the invariants (the unrolled induction); the
  derivation of a sequent of $L$ is appended to it. -/
  have hbase : DerivesAll hyps d (ℓ * t₀) (Inv 0) :=
    h0.derivesAll.mono_bounds le_rfl (Nat.mul_le_mul_right _ (hlen 0 (Nat.zero_le n)))
  have hall := DerivesAll.iterate Inv n hbase (fun i hi => hlen (i + 1) hi) hstep
  intro Q hQ'
  have hsub : hyps ∪ {P | ∃ j ≤ n, P ∈ Inv j} ⊆
      hyps ∪ {P | P ∈ (List.range (n + 1)).flatMap Inv} := by
    rintro P (hP | ⟨j, hj, hP⟩)
    · exact Or.inl hP
    · exact Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), hP⟩)
  have h1 := hall.step (Qs := [Q]) (t := t') fun R hR => by
    rw [List.mem_singleton.1 hR]
    exact (hQ Q hQ').mono_hyps hsub
  exact (h1.derives (List.mem_singleton_self Q)).mono_bounds le_rfl (by simp)

/-! ### Case distinctions -/

@[blueprint "aux:arithimpl-calc-by-cases-hyp"
  (statement := /-- \emph{Case distinction on a formula.} If $S$ is derivable from
    $\mathcal H\cup\{\Rightarrow A\}$ with size $s_1$ and from
    $\mathcal H\cup\{A\Rightarrow\}$ with size $s_2$ (depth $d\ge\mathrm{dp}(A)$), then $S$
    is derivable from $\mathcal H$ with depth $d$ and size
    $(s_1+s_2)(3|A|+3)+5\,(s_1+|A|)$: the deduction theorem for the two additional
    hypotheses, and one cut on $A$. -/)]
theorem Derives.by_cases_hyp (A : Formula V) {S : Sequent V}
    (h₁ : Derives (insert ([] ⟹ [A]) hyps) d s₁ S)
    (h₂ : Derives (insert ([A] ⟹ []) hyps) d s₂ S) (hA : A.depth ≤ d) :
    Derives hyps d ((s₁ + s₂) * (3 * A.size + 3) + 5 * (s₁ + A.size)) S := by
  obtain ⟨Γ, Δ⟩ := S
  have hS := h₁.size_le
  have hSd := h₁.depth_le
  have hAd : depthList [A] ≤ d := by simpa using hA
  /-- Case $A$ true: the hypothesis $\Rightarrow A$ becomes the initial sequent
  $A\Rightarrow A$ when $A$ is added to all antecedents. -/
  have c₁ := Derives.addCtx (hyps := hyps) [A] [] (t := 2 * A.size + 1) (S := Γ ⟹ Δ)
    (fun T hT => by
      rcases hT with rfl | hT
      · exact Or.inr (show Derives hyps d _ ([A] ⟹ [A]) from
          Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith))
      · exact Or.inl hT) hAd (by simp) h₁
  /-- Case $A$ false: the hypothesis $A\Rightarrow$ becomes $A\Rightarrow A$ when $A$ is
  added to all succedents. -/
  have c₂ := Derives.addCtx (hyps := hyps) [] [A] (t := 2 * A.size + 1) (S := Γ ⟹ Δ)
    (fun T hT => by
      rcases hT with rfl | hT
      · exact Or.inr (show Derives hyps d _ ([A] ⟹ [A]) from
          Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith))
      · exact Or.inl hT) (by simp) hAd h₂
  rw [Sequent.addCtx_mk] at c₁ c₂
  /-- One cut on $A$. -/
  have w₁ : Derives hyps d (s₂ * (2 * A.size + 1 + 2 + (sizeList [] + sizeList [A])) +
      (s₁ + A.size)) (Γ ⟹ A :: Δ) :=
    c₂.weaken_le (by simp) (by simp) (by seq_arith) (by seq_arith)
  have w₂ : Derives hyps d (s₁ * (2 * A.size + 1 + 2 + (sizeList [A] + sizeList [])) +
      (s₁ + A.size)) (A :: Γ ⟹ Δ) :=
    c₁.weaken_le (by simp) (by simp) (by seq_arith) (by seq_arith)
  refine (w₁.cut w₂).mono_bounds le_rfl ?_
  simp only [sizeList_cons, sizeList_nil, Sequent.size_mk] at hS ⊢
  have e₁ : (s₁ + s₂) * (3 * A.size + 3) = s₁ * (3 * A.size + 3) + s₂ * (3 * A.size + 3) :=
    Nat.add_mul _ _ _
  have e₂ : 2 * A.size + 1 + 2 + (0 + (A.size + 0)) = 3 * A.size + 3 := by omega
  have e₃ : 2 * A.size + 1 + 2 + (A.size + 0 + 0) = 3 * A.size + 3 := by omega
  rw [e₁, e₂, e₃]
  omega

@[blueprint "aux:arithimpl-calc-each-by-cases-hyp"
  (statement := /-- \emph{Case distinction on a formula, for a list of sequents.} If each
    sequent of $L$ is derivable from $\mathcal H\cup\{\Rightarrow A\}$ with size $s_1$ and from
    $\mathcal H\cup\{A\Rightarrow\}$ with size $s_2$, then each sequent of $L$ is derivable
    from $\mathcal H$ with size $(s_1+s_2)(3|A|+3)+5\,(s_1+|A|)$. -/)]
theorem DerivesEach.by_cases_hyp (A : Formula V)
    (h₁ : DerivesEach (insert ([] ⟹ [A]) hyps) d s₁ Ps)
    (h₂ : DerivesEach (insert ([A] ⟹ []) hyps) d s₂ Ps) (hA : A.depth ≤ d) :
    DerivesEach hyps d ((s₁ + s₂) * (3 * A.size + 3) + 5 * (s₁ + A.size)) Ps :=
  fun P hP => Derives.by_cases_hyp A (h₁ P hP) (h₂ P hP) hA

@[blueprint "aux:arithimpl-calc-each-by-cases-hyp-le"
  (statement := /-- \emph{Case distinction on a formula, with a budget.} If each sequent of
    $L$ is derivable from $\mathcal H\cup\{\Rightarrow A\}$ with size $s_1$ and from
    $\mathcal H\cup\{A\Rightarrow\}$ with size $s_2$ (depth $d$), and $A$ has size $\le M$ and
    depth $\le d$, then each sequent of $L$ is derivable from $\mathcal H$ with depth $d$ and
    size $(s_1+s_2)(3M+3)+5\,(s_1+M)$: a size that does not mention the formula $A$. -/)]
theorem DerivesEach.by_cases_hyp_le (A : Formula V) {M : ℕ}
    (h₁ : DerivesEach (insert ([] ⟹ [A]) hyps) d s₁ Ps)
    (h₂ : DerivesEach (insert ([A] ⟹ []) hyps) d s₂ Ps) (hA : A.size ≤ M ∧ A.depth ≤ d) :
    DerivesEach hyps d ((s₁ + s₂) * (3 * M + 3) + 5 * (s₁ + M)) Ps :=
  (DerivesEach.by_cases_hyp A h₁ h₂ hA.2).mono_bounds le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))

@[blueprint "aux:arithimpl-calc-by-cases-list"
  (statement := /-- \emph{Flat case distinction over a list of cases.} Let
    $\mathbf A=(A_1,\dots,A_k)$ be a nonempty list of at most $m$ formulas of size $\le M$.
    If the cover $\Rightarrow A_1,\dots,A_k$ is derivable from $\mathcal H$ with size $s_0$
    and $S$ is derivable from $\mathcal H\cup\{\Rightarrow A_i\}$ with size $t$ for every
    $i$ (all with depth $d$), then $S$ is derivable from $\mathcal H$ with depth $d$ and size
    \[ s_0+(m+1)\,\bigl(t\,(3M+9)+6\,m\,M\bigr) . \]
    The size is additive in the number of cases: every case pays the deduction theorem once
    (the hypothesis $\Rightarrow A_i$ becomes the antecedent formula $A_i$; factor $3M+3$),
    and the cover is used once, followed by $k$ cuts. Nested binary case distinctions would
    multiply the size by $3M+3$ at every level. -/)]
theorem Derives.by_cases_list (As : List (Formula V)) {S : Sequent V} {m M s₀ : ℕ}
    (hcover : Derives hyps d s₀ ([] ⟹ As))
    (hcase : ∀ A ∈ As, Derives (insert ([] ⟹ [A]) hyps) d t S)
    (hne : As ≠ []) (hm : As.length ≤ m) (hM : ∀ A ∈ As, A.size ≤ M) :
    Derives hyps d (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) S := by
  obtain ⟨Γ, Δ⟩ := S
  /-- The sequent $S$ is a line of the derivation of a case: $|S|\le t$; the cover gives the
  depth of the cases; the list of the cases has size $\le m\,M$. -/
  obtain ⟨A₀, hA₀⟩ := List.exists_mem_of_ne_nil As hne
  have hS := (hcase A₀ hA₀).size_le
  have hSd := (hcase A₀ hA₀).depth_le
  have hcd := hcover.depth_le
  have hsz : sizeList As ≤ m * M := by
    have h := ArithImpl.sizeList_map_le As id (M := M) hM
    rw [List.map_id] at h
    exact h.trans (Nat.mul_le_mul_right M hm)
  simp only [Sequent.size_mk, Sequent.depth_mk, depthList_nil] at hS hSd hcd
  /-- Case $A$: the hypothesis $\Rightarrow A$ becomes the initial sequent $A\Rightarrow A$
  when $A$ is added to all antecedents (the deduction theorem): $A,\Gamma\Rightarrow\Delta$. -/
  have c : ∀ A ∈ As, Derives hyps d (t * (3 * M + 3) + (t + m * M)) (A :: Γ ⟹ Δ) := by
    intro A hA
    have hAs := hM A hA
    have hAs' := size_le_sizeList hA
    have hAd := depth_le_depthList hA
    have c₁ := Derives.addCtx (hyps := hyps) [A] [] (t := 2 * A.size + 1) (S := Γ ⟹ Δ)
      (fun T hT => by
        rcases hT with rfl | hT
        · exact Or.inr (show Derives hyps d _ ([A] ⟹ [A]) from
            Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith))
        · exact Or.inl hT) (by seq_arith) (by simp) (hcase A hA)
    rw [Sequent.addCtx_mk] at c₁
    have c₂ := c₁.weaken_le (Γ' := A :: Γ) (Δ' := Δ) (L := t + m * M) (by simp) (by simp)
      (by seq_arith) (by seq_arith)
    refine c₂.mono_bounds le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left t ?_) _)
    seq_arith
  /-- The cover, weakened to $\Gamma\Rightarrow\mathbf A,\Delta$, and one cut per case. -/
  have w : Derives hyps d (s₀ + (t + m * M)) (Γ ⟹ As ++ Δ) :=
    hcover.weaken_le (List.nil_subset _) (List.subset_append_left _ _) (by seq_arith)
      (by seq_arith)
  refine (Derives.cut_succ_list_le As c w hm (L := t + m * M)
    (by seq_arith)).mono_bounds le_rfl ?_
  have e₁ : t * (3 * M + 3) + (t + m * M) + 5 * (t + m * M) =
      t * (3 * M + 9) + 6 * (m * M) := by ring
  have e₂ : t ≤ t * (3 * M + 9) := Nat.le_mul_of_pos_right _ (by omega)
  rw [e₁, add_one_mul]
  omega

@[blueprint "aux:arithimpl-calc-each-by-cases-list"
  (statement := /-- \emph{Flat case distinction, for a list of sequents.} Let $\mathbf A$ be a
    nonempty list of at most $m$ formulas of size $\le M$. If the cover
    $\Rightarrow\mathbf A$ is derivable from $\mathcal H$ with size $s_0$ and each sequent of
    $L$ is derivable from $\mathcal H\cup\{\Rightarrow A\}$ with size $t$ for every
    $A\in\mathbf A$, then each sequent of $L$ is derivable from $\mathcal H$ with size
    $s_0+(m+1)\,(t\,(3M+9)+6\,m\,M)$. -/)]
theorem DerivesEach.by_cases_list (As : List (Formula V)) {m M s₀ : ℕ}
    (hcover : Derives hyps d s₀ ([] ⟹ As))
    (hcase : ∀ A ∈ As, DerivesEach (insert ([] ⟹ [A]) hyps) d t Ps)
    (hne : As ≠ []) (hm : As.length ≤ m) (hM : ∀ A ∈ As, A.size ≤ M) :
    DerivesEach hyps d (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps :=
  fun P hP => Derives.by_cases_list As hcover (fun A hA => hcase A hA P hP) hne hm hM

@[blueprint "aux:arithimpl-calc-each-by-cases-range"
  (statement := /-- \emph{Flat case distinction over an indexed family of cases.} Let
    $E_0,\dots,E_{k-1}$ be formulas of size $\le M$, $1\le k\le m$. If the cover
    $\Rightarrow E_0,\dots,E_{k-1}$ is derivable from $\mathcal H$ with size $s_0$ and each
    sequent of $L$ is derivable from $\mathcal H\cup\{\Rightarrow E_j\}$ with size $t$ for
    every $j<k$, then each sequent of $L$ is derivable from $\mathcal H$ with size
    $s_0+(m+1)\,(t\,(3M+9)+6\,m\,M)$. -/)]
theorem DerivesEach.by_cases_range (E : ℕ → Formula V) {k m M s₀ : ℕ}
    (hcover : Derives hyps d s₀ ([] ⟹ (List.range k).map E))
    (hcase : ∀ j < k, DerivesEach (insert ([] ⟹ [E j]) hyps) d t Ps)
    (hk : 0 < k) (hm : k ≤ m) (hM : ∀ j < k, (E j).size ≤ M) :
    DerivesEach hyps d (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps :=
  DerivesEach.by_cases_list ((List.range k).map E) hcover
    (fun A hA => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
      exact hcase j (List.mem_range.1 hj))
    (by simpa using hk.ne')
    (by simpa using hm)
    (fun A hA => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
      exact hM j (List.mem_range.1 hj))

@[blueprint "aux:arithimpl-calc-each-by-cases-range-two"
  (statement := /-- \emph{Flat case distinction over the pairs of two indexed families.} Let
    $E_0,\dots,E_{k_1-1}$ and $E'_0,\dots,E'_{k_2-1}$ be formulas of size $\le M$,
    $1\le k_1\le m_1$, $1\le k_2\le m_2$. If the two covers $\Rightarrow E_0,\dots,E_{k_1-1}$
    and $\Rightarrow E'_0,\dots,E'_{k_2-1}$ are derivable from $\mathcal H$ with sizes
    $s_1,s_2$ and each sequent of $L$ is derivable from
    $\mathcal H\cup\{\Rightarrow E_i,\ \Rightarrow E'_j\}$ with size $t$ for all $i<k_1$,
    $j<k_2$, then each sequent of $L$ is derivable from $\mathcal H$ with size
    \[ s_1+(m_1+1)\Bigl(\bigl(s_2+(m_2+1)(t\,(3M+9)+6\,m_2M)\bigr)(3M+9)+6\,m_1M\Bigr): \]
    $k_1k_2$ cases of size $t$, each with the factor $(3M+9)^2$ of the two levels. -/)]
theorem DerivesEach.by_cases_range₂ (E E' : ℕ → Formula V) {k₁ k₂ m₁ m₂ M : ℕ}
    (hcover₁ : Derives hyps d s₁ ([] ⟹ (List.range k₁).map E))
    (hcover₂ : Derives hyps d s₂ ([] ⟹ (List.range k₂).map E'))
    (hcase : ∀ i < k₁, ∀ j < k₂,
      DerivesEach (insert ([] ⟹ [E' j]) (insert ([] ⟹ [E i]) hyps)) d t Ps)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : k₁ ≤ m₁) (hm₂ : k₂ ≤ m₂)
    (hE : ∀ i < k₁, (E i).size ≤ M) (hE' : ∀ j < k₂, (E' j).size ≤ M) :
    DerivesEach hyps d (s₁ + (m₁ + 1) *
      ((s₂ + (m₂ + 1) * (t * (3 * M + 9) + 6 * (m₂ * M))) * (3 * M + 9) + 6 * (m₁ * M))) Ps :=
  DerivesEach.by_cases_range E hcover₁
    (fun i hi => DerivesEach.by_cases_range E' (hcover₂.mono_hyps (Set.subset_insert _ _))
      (fun j hj => hcase i hi j hj) hk₂ hm₂ hE')
    hk₁ hm₁ hE

/-! ### Structural rules for long conjunctions and disjunctions -/

@[blueprint "aux:arithimpl-calc-or-intro-le"
  (statement := /-- \emph{Disjunction introduction with a budget.} For a member $A$ of
    $\mathbf A$, if $\bigvee\mathbf A$ has depth $\le d$ and size $\le N$:
    $\mathsf{PTK}[d,6N]\vdash_{\mathcal H}A\Rightarrow\bigvee\mathbf A$. -/)]
theorem Derives.or_intro_le {As : List (Formula V)} {N : ℕ} (hA : A ∈ As)
    (hd : (Formula.or As).depth ≤ d) (hN : (Formula.or As).size ≤ N) :
    Derives hyps d (6 * N) ([A] ⟹ [Formula.or As]) := by
  rw [depth_thr] at hd
  rw [size_thr] at hN
  exact (Derives.or_intro hA).mono_bounds hd (by omega)

@[blueprint "aux:arithimpl-calc-and-elim-le"
  (statement := /-- \emph{Conjunction elimination with a budget.} For a member $A$ of
    $\mathbf A$, if $\bigwedge\mathbf A$ has depth $\le d$ and size $\le N$:
    $\mathsf{PTK}[d,6N]\vdash_{\mathcal H}\bigwedge\mathbf A\Rightarrow A$. -/)]
theorem Derives.and_elim_le {As : List (Formula V)} {N : ℕ} (hA : A ∈ As)
    (hd : (Formula.and As).depth ≤ d) (hN : (Formula.and As).size ≤ N) :
    Derives hyps d (6 * N) ([Formula.and As] ⟹ [A]) := by
  rw [depth_thr] at hd
  rw [size_thr] at hN
  exact (Derives.and_elim hA).mono_bounds hd (by omega)

@[blueprint "aux:arithimpl-calc-and-of-subset"
  (statement := /-- \emph{A conjunction of formulas of the antecedent.} If every formula of
    $\mathbf B$ occurs in $\Gamma$, the formulas of $\Gamma$ have depth $\le d$, those of
    $\mathbf B$ depth $<d$, and $|\Gamma|+|\mathbf B|+2\le N$, then
    $\mathsf{PTK}[d,4N^2]\vdash_{\mathcal H}\Gamma\Rightarrow\bigwedge\mathbf B$ (conjunction
    right on weakened initial sequents). -/)]
theorem Derives.and_of_subset {Bs : List (Formula V)} {N : ℕ} (hsub : Bs ⊆ Γ)
    (hd : depthList Γ ≤ d) (hd' : depthList Bs + 1 ≤ d)
    (hN : sizeList Γ + sizeList Bs + 2 ≤ N) :
    Derives hyps d (4 * N ^ 2) (Γ ⟹ [Formula.and Bs]) := by
  have prem : ∀ S ∈ (Rule.andR Bs Γ []).premises, Derives hyps d (3 * N) S := by
    intro S hS
    have hS' : S ∈ Bs.map fun A => Γ ⟹ A :: [] := hS
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hS'
    have hAs := size_le_sizeList hA
    have hAd := depth_le_depthList hA
    have a0 : Derives hyps d (2 * N) ([A] ⟹ [A]) :=
      Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    exact (a0.weaken_le (Γ' := Γ) (Δ' := [A]) (L := N)
      (List.cons_subset.2 ⟨hsub hA, List.nil_subset _⟩) (List.Subset.refl _) (by seq_arith)
      (by seq_arith)).mono_bounds le_rfl (by omega)
  have key := Derives.of_rule (hyps := hyps) (.andR Bs Γ []) (s := fun _ => 3 * N) prem
  have h1 : ((Rule.andR Bs Γ []).premises.map fun _ => 3 * N).sum = Bs.length * (3 * N) := by
    rw [sum_map_const]
    exact congrArg (· * (3 * N)) (List.length_map _)
  have h2 : (Rule.andR Bs Γ []).conclusion = (Γ ⟹ [Formula.and Bs]) := rfl
  rw [h1, h2] at key
  have hlen := Formula.length_le_sizeList Bs
  have h3 : Bs.length * (3 * N) ≤ N * (3 * N) := Nat.mul_le_mul_right _ (by omega)
  have h4 : (Γ ⟹ [Formula.and Bs]).size ≤ N := by seq_arith
  have h5 : N ≤ N * N := Nat.le_mul_self N
  have h6 : N * (3 * N) = 3 * (N * N) := by ring
  refine key.mono_bounds (max_le le_rfl (by seq_arith)) ?_
  rw [sq]
  omega

@[blueprint "aux:arithimpl-calc-andl-and-of-subset"
  (statement := /-- \emph{From a conjunction to a conjunction of some of its arguments and
    of formulas of the context.} If every formula of $\mathbf B$ occurs in $\mathbf A$ or in
    $\Gamma$, the formulas of $\mathbf A,\mathbf B$ have depth $<d$, those of $\Gamma$ depth
    $\le d$, and $|\mathbf A|+|\Gamma|+|\mathbf B|+3\le N$, then
    $\mathsf{PTK}[d,5N^2]\vdash_{\mathcal H}\bigwedge\mathbf A,\Gamma\Rightarrow
    \bigwedge\mathbf B$. -/)]
theorem Derives.andL_and_of_subset {As Bs : List (Formula V)} {N : ℕ} (hsub : Bs ⊆ As ++ Γ)
    (hdA : depthList As + 1 ≤ d) (hdΓ : depthList Γ ≤ d) (hdB : depthList Bs + 1 ≤ d)
    (hN : sizeList As + sizeList Γ + sizeList Bs + 3 ≤ N) :
    Derives hyps d (5 * N ^ 2) (Formula.and As :: Γ ⟹ [Formula.and Bs]) := by
  have h := Derives.and_of_subset (hyps := hyps) (d := d) (N := N) hsub (by seq_arith) hdB
    (by seq_arith)
  have h5 : N ≤ N * N := Nat.le_mul_self N
  refine (Derives.rule₁_le (S := Formula.and As :: Γ ⟹ [Formula.and Bs])
    (.andL As Γ [Formula.and Bs]) rfl rfl h (L := N) (by seq_arith)
    (by seq_arith)).mono_bounds le_rfl ?_
  rw [sq]
  omega

@[blueprint "aux:arithimpl-calc-orl-uniform"
  (statement := /-- \emph{Disjunction left with a uniform bound.} If
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$ for each of the at most
    $m$ formulas $A$ of $\mathbf A$, and $\bigvee\mathbf A,\Gamma\Rightarrow\Delta$ has depth
    $\le d$ and size $\le N$, then
    $\mathsf{PTK}[d,\ m\,t+N]\vdash_{\mathcal H}\bigvee\mathbf A,\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.orL_uniform {As : List (Formula V)} {m N : ℕ}
    (h : ∀ A ∈ As, Derives hyps d t (A :: Γ ⟹ Δ)) (hm : As.length ≤ m)
    (hd : (Formula.or As :: Γ ⟹ Δ).depth ≤ d) (hN : (Formula.or As :: Γ ⟹ Δ).size ≤ N) :
    Derives hyps d (m * t + N) (Formula.or As :: Γ ⟹ Δ) := by
  have prem : ∀ S ∈ (Rule.orL As Γ Δ).premises, Derives hyps d t S := by
    intro S hS
    have hS' : S ∈ As.map fun A => A :: Γ ⟹ Δ := hS
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hS'
    exact h A hA
  have key := Derives.of_rule (hyps := hyps) (.orL As Γ Δ) (s := fun _ => t) prem
  rw [orL_premises_sum] at key
  exact key.mono_bounds (max_le le_rfl hd) (Nat.add_le_add (Nat.mul_le_mul_right t hm) hN)

@[blueprint "aux:arithimpl-calc-orl-append"
  (statement := /-- \emph{Disjunction left for a concatenation, with two uniform bounds.} If
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$ for each of the at most
    $m$ formulas of $\mathbf A$ and
    $\mathsf{PTK}[d,t']\vdash_{\mathcal H}B,\Gamma\Rightarrow\Delta$ for each of the at most
    $m'$ formulas of $\mathbf B$, and the conclusion has depth $\le d$ and size $\le N$, then
    $\mathsf{PTK}[d,\ m\,t+m'\,t'+N]\vdash_{\mathcal H}
    \bigvee(\mathbf A,\mathbf B),\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.orL_append {As Bs : List (Formula V)} {t' m m' N : ℕ}
    (hA : ∀ A ∈ As, Derives hyps d t (A :: Γ ⟹ Δ))
    (hB : ∀ B ∈ Bs, Derives hyps d t' (B :: Γ ⟹ Δ)) (hm : As.length ≤ m)
    (hm' : Bs.length ≤ m') (hd : (Formula.or (As ++ Bs) :: Γ ⟹ Δ).depth ≤ d)
    (hN : (Formula.or (As ++ Bs) :: Γ ⟹ Δ).size ≤ N) :
    Derives hyps d (m * t + m' * t' + N) (Formula.or (As ++ Bs) :: Γ ⟹ Δ) := by
  /-- Concatenate derivations of the premises for $\mathbf A$ and for $\mathbf B$ and append
  the conclusion of the rule. -/
  obtain ⟨π₁, hπ₁, hmem₁, hd₁, hs₁⟩ := exists_isDerivation_of_forall_derives
    (As.map fun A => A :: Γ ⟹ Δ) (s := fun _ => t) (hyps := hyps) (d := d) (by
      intro P hP
      obtain ⟨A, hA', rfl⟩ := List.mem_map.1 hP
      exact hA A hA')
  obtain ⟨π₂, hπ₂, hmem₂, hd₂, hs₂⟩ := exists_isDerivation_of_forall_derives
    (Bs.map fun B => B :: Γ ⟹ Δ) (s := fun _ => t') (hyps := hyps) (d := d) (by
      intro P hP
      obtain ⟨B, hB', rfl⟩ := List.mem_map.1 hP
      exact hB B hB')
  rw [sum_map_const, List.length_map] at hs₁ hs₂
  refine ⟨π₁ ++ π₂ ++ [(Rule.orL (As ++ Bs) Γ Δ).conclusion],
    (hπ₁.append hπ₂).concat_rule _ ?_, by simp [Rule.conclusion], ?_, ?_⟩
  · intro P hP
    have hP' : P ∈ (As ++ Bs).map fun A => A :: Γ ⟹ Δ := hP
    rw [List.map_append, List.mem_append] at hP'
    rcases hP' with hP' | hP'
    · exact List.mem_append_left _ (hmem₁ P hP')
    · exact List.mem_append_right _ (hmem₂ P hP')
  · rw [Derivation.depth_concat, Derivation.depth_append]
    exact max_le (max_le hd₁ hd₂) hd
  · rw [Derivation.size_concat, Derivation.size_append]
    have h1 : As.length * t ≤ m * t := Nat.mul_le_mul_right t hm
    have h2 : Bs.length * t' ≤ m' * t' := Nat.mul_le_mul_right t' hm'
    have h3 : (Rule.orL (As ++ Bs) Γ Δ).conclusion.size ≤ N := hN
    omega

@[blueprint "aux:arithimpl-calc-andr-uniform"
  (statement := /-- \emph{Conjunction right with a uniform bound.} If
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\Gamma\Rightarrow A,\Delta$ for each of the at most
    $m$ formulas $A$ of $\mathbf A$, and $\Gamma\Rightarrow\bigwedge\mathbf A,\Delta$ has depth
    $\le d$ and size $\le N$, then
    $\mathsf{PTK}[d,\ m\,t+N]\vdash_{\mathcal H}\Gamma\Rightarrow\bigwedge\mathbf A,\Delta$. -/)]
theorem Derives.andR_uniform {As : List (Formula V)} {m N : ℕ}
    (h : ∀ A ∈ As, Derives hyps d t (Γ ⟹ A :: Δ)) (hm : As.length ≤ m)
    (hd : (Γ ⟹ Formula.and As :: Δ).depth ≤ d) (hN : (Γ ⟹ Formula.and As :: Δ).size ≤ N) :
    Derives hyps d (m * t + N) (Γ ⟹ Formula.and As :: Δ) := by
  have prem : ∀ S ∈ (Rule.andR As Γ Δ).premises, Derives hyps d t S := by
    intro S hS
    have hS' : S ∈ As.map fun A => Γ ⟹ A :: Δ := hS
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hS'
    exact h A hA
  have key := Derives.of_rule (hyps := hyps) (.andR As Γ Δ) (s := fun _ => t) prem
  have h1 : ((Rule.andR As Γ Δ).premises.map fun _ => t).sum = As.length * t := by
    rw [sum_map_const]
    exact congrArg (· * t) (List.length_map _)
  rw [h1] at key
  exact key.mono_bounds (max_le le_rfl hd) (Nat.add_le_add (Nat.mul_le_mul_right t hm) hN)

end PTK

/-! ### Laws: use, and one step from an abstract law -/

namespace Law

variable {V : Type u} {W : Type v}

@[blueprint "aux:arithimpl-calc-derivable-each"
  (statement := /-- A law is derivable with depth $d$ and size $s$ iff each of its
    conclusions is derivable from its hypotheses within these bounds (by definition). -/)]
theorem derivable_iff_derivesEach {L : Law V} {d s : ℕ} :
    L.Derivable d s ↔ PTK.DerivesEach {H | H ∈ L.hyps} d s L.concl :=
  Iff.rfl

@[blueprint "aux:arithimpl-calc-derivable-of-concl"
  (statement := /-- If each sequent of a list $L$ is derivable from the hypotheses of a law
    whose list of conclusions is $L$, the law is derivable (within the same bounds). -/)]
theorem Derivable.of_concl_eq {L : Law V} {d s : ℕ} {Ps : List (Sequent V)}
    (h : PTK.DerivesEach {H | H ∈ L.hyps} d s Ps) (e : L.concl = Ps) : L.Derivable d s :=
  fun S hS => h S (e ▸ hS)

@[blueprint "aux:arithimpl-calc-derivable-apply-nil"
  (statement := /-- \emph{Use of a law without hypotheses.} If a law without hypotheses is
    derivable with depth $d$ and size $s$, each of its conclusions is derivable from every
    set $\mathcal H$ of hypotheses within the same bounds. -/)]
theorem Derivable.apply_nil {L : Law V} {d s : ℕ} {hyps : Set (Sequent V)}
    (h : L.Derivable d s) (hL : L.hyps = []) : PTK.DerivesEach hyps d s L.concl :=
  fun S hS => (h S hS).mono_hyps fun H hH => by
    have hH' : H ∈ L.hyps := hH
    rw [hL] at hH'
    exact absurd hH' List.not_mem_nil

@[blueprint "aux:arithimpl-calc-derivable-apply"
  (statement := /-- \emph{Use of a law.} Let the law $L$ with at most $r$ hypotheses be
    derivable with depth $d\le D$ and size $s$. If each hypothesis of $L$ is derivable from
    $\mathcal H$ with depth $D$ and size $t$, then each conclusion of $L$ is derivable from
    $\mathcal H$ with depth $D$ and size $r\,t+s$. -/)]
theorem Derivable.apply {L : Law V} {d s D t r : ℕ} {hyps : Set (Sequent V)}
    (h : L.Derivable d s) (hD : d ≤ D) (hr : L.hyps.length ≤ r)
    (hH : PTK.DerivesEach hyps D t L.hyps) : PTK.DerivesEach hyps D (r * t + s) L.concl := by
  intro S hS
  have key := (h.of_le hD le_rfl).chain (t := fun _ => t) hH hS
  rw [PTK.sum_map_const] at key
  exact key.mono_bounds le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right t hr) s)

/-- Validity of a law over the atoms `0, …, q - 1` by enumeration of the `2 ^ q` assignments
(a computable check: `Law.check L = true` is proved by `decide`). -/
@[blueprint "aux:arithimpl-calc-law-check"
  (statement := /-- For a law $L$ over the variables $0,\dots,q-1$: the Boolean
    $\mathrm{check}(L)$ is true iff for each of the $2^q$ assignments of the variables, some
    hypothesis sequent of $L$ is false or all conclusion sequents are true. It is computed by
    evaluation. -/)]
def check {q : ℕ} (L : Law (Fin q)) : Bool :=
  (assignments q).all fun a =>
    !(L.hyps.all (Sequent.eval fun v : Fin q => a.getD v false)) ||
      L.concl.all (Sequent.eval fun v : Fin q => a.getD v false)

@[blueprint "aux:arithimpl-calc-law-valid-of-check"
  (statement := /-- A law over the variables $0,\dots,q-1$ that passes the check on all
    $2^q$ assignments is valid. -/)]
theorem valid_of_check {q : ℕ} {L : Law (Fin q)} (h : L.check = true) : L.Valid := by
  intro σ hH S hS
  have ha : List.ofFn σ ∈ assignments q := mem_assignments_iff.2 List.length_ofFn
  have hσ : (fun v : Fin q => (List.ofFn σ).getD v false) = σ := by
    funext v
    simp [List.getD_eq_getElem?_getD]
  have key := List.all_eq_true.1 h _ ha
  rw [hσ, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at key
  rcases key with h1 | h1
  · rw [List.all_eq_false] at h1
    obtain ⟨H, hH', hne⟩ := h1
    exact absurd (hH H hH') hne
  · exact h1 S hS

/-- The size constant of a step from an abstract law over `q` atoms: the number of its
hypotheses plus the size of its derivation by the small-consequence lemma. -/
@[blueprint "aux:arithimpl-calc-law-stepconst"
  (statement := /-- For a law $L$ over the variables $0,\dots,q-1$ with $r$ hypotheses:
    $\mathrm{stepConst}(L):=r+2^q\cdot2866\,(|L|+q+1)^6$. -/)]
def stepConst {q : ℕ} (L : Law (Fin q)) : ℕ :=
  L.hyps.length + 2 ^ q * (2866 * (L.size + q + 1) ^ 6)

@[blueprint "aux:arithimpl-calc-derivable-of-abstract"
  (statement := /-- \emph{Instance of a valid abstract law.} Let $L_a$ be a valid law over
    the atoms $0,\dots,q-1$ with $\mathrm{dp}(L_a)+2\le k$, and let $\theta$ replace the atoms
    by formulas of size $\le M$ and depth $\le e$. Then the instance $L=L_a\theta$ is
    derivable with depth $e+k$ and size $\mathrm{stepConst}(L_a)\,(M+1)$. -/)]
theorem derivable_of_abstract {q : ℕ} (La : Law (Fin q)) (hval : La.Valid) {k : ℕ}
    (hk : La.depth + 2 ≤ k) (θ : Fin q → Formula W) {L : Law W} (hL : La.subst θ = L)
    {M e : ℕ} (hθ : ∀ v, (θ v).size ≤ M ∧ (θ v).depth ≤ e) :
    L.Derivable (e + k) (La.stepConst * (M + 1)) := by
  subst hL
  have key := Law.derivable_of_valid La (List.finRange q) (fun v _ => List.mem_finRange v) hval
  rw [List.length_finRange] at key
  exact (key.subst (M := M + 1) (e := e) (fun v => (hθ v).1.trans (Nat.le_succ M))
    (Nat.succ_pos M) (fun v => (hθ v).2)).of_le (by omega)
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

@[blueprint "aux:arithimpl-calc-step-of-abstract"
  (statement := /-- \emph{One step from an abstract law.} Let $L_a$ be a valid law over the
    atoms $0,\dots,q-1$ with $\mathrm{dp}(L_a)+2\le k$, let $\theta$ replace the atoms by
    formulas of size $\le M$ and depth $\le e$, and let $L=L_a\theta$. If each hypothesis of
    $L$ is derivable from $\mathcal H$ with depth $D\ge e+k$ and size $t$, then each
    conclusion of $L$ is derivable from $\mathcal H$ with depth $D$ and size
    $\mathrm{stepConst}(L_a)\,(t+M+1)$. -/)]
theorem step_of_abstract {q : ℕ} (La : Law (Fin q)) (hval : La.Valid) {k : ℕ}
    (hk : La.depth + 2 ≤ k) (θ : Fin q → Formula W) {L : Law W} (hL : La.subst θ = L)
    {M e D t : ℕ} {hyps : Set (Sequent W)} (hθ : ∀ v, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hD : e + k ≤ D) (hH : PTK.DerivesEach hyps D t L.hyps) :
    PTK.DerivesEach hyps D (La.stepConst * (t + M + 1)) L.concl := by
  have h0 : L.Derivable (e + k) ((2 ^ q * (2866 * (La.size + q + 1) ^ 6)) * (M + 1)) := by
    subst hL
    have key := Law.derivable_of_valid La (List.finRange q) (fun v _ => List.mem_finRange v)
      hval
    rw [List.length_finRange] at key
    exact (key.subst (M := M + 1) (e := e) (fun v => (hθ v).1.trans (Nat.le_succ M))
      (Nat.succ_pos M) (fun v => (hθ v).2)).of_le (by omega) le_rfl
  have hr : L.hyps.length ≤ La.hyps.length := by
    subst hL
    simp [Law.subst]
  refine (h0.apply hD hr hH).mono_bounds le_rfl ?_
  unfold stepConst
  generalize La.hyps.length = r
  generalize 2 ^ q * (2866 * (La.size + q + 1) ^ 6) = C
  nlinarith [Nat.zero_le (r * M), Nat.zero_le (C * t), Nat.zero_le r]

end Law

-- The constants of the steps are astronomically large numbers: they must never be evaluated
-- by the unifier (e.g. inside `poly_bdd`).
attribute [irreducible] Law.stepConst

@[blueprint "aux:arithimpl-calc-bdd-mono"
  (statement := /-- Bounds for the size and the depth of a formula are monotone (the side
    conditions are discharged by linear arithmetic). -/)]
theorem bdd_mono {V : Type u} {A : Formula V} {M e M' e' : ℕ}
    (h : A.size ≤ M ∧ A.depth ≤ e) (hM : M ≤ M' := by omega) (he : e ≤ e' := by omega) :
    A.size ≤ M' ∧ A.depth ≤ e' :=
  ⟨h.1.trans hM, h.2.trans he⟩

@[blueprint "aux:arithimpl-calc-bdd-of-mem-thr"
  (statement := /-- An argument $A$ of a threshold formula $T_{m,j}(\mathbf A)$ of size
    $\le M$ and depth $\le e+1$ has size $\le M$ and depth $\le e$. -/)]
theorem bdd_of_mem_thr {V : Type u} {A : Formula V} {As : List (Formula V)} {j M e : ℕ}
    (hA : A ∈ As) (h : (thr j As).size ≤ M ∧ (thr j As).depth ≤ e + 1) :
    A.size ≤ M ∧ A.depth ≤ e := by
  have h1 := size_le_sizeList hA
  have h2 := depth_le_depthList hA
  rw [size_thr, depth_thr] at h
  exact ⟨by omega, by omega⟩

@[blueprint "aux:arithimpl-calc-bdd-vecempty"
  (statement := /-- The empty vector of atoms is bounded. -/)]
theorem bdd_vecEmpty {V : Type u} {M e : ℕ} :
    ∀ v : Fin 0, ((![] : Fin 0 → Formula V) v).size ≤ M ∧
      ((![] : Fin 0 → Formula V) v).depth ≤ e :=
  fun v => v.elim0

@[blueprint "aux:arithimpl-calc-bdd-veccons"
  (statement := /-- If $A$ and the formulas of a vector $u$ have size $\le M$ and depth
    $\le e$, so have the formulas of the vector $(A,u)$: the bounds of the atoms substituted
    into an abstract law are given atom by atom. -/)]
theorem bdd_vecCons {V : Type u} {M e n : ℕ} {A : Formula V} {u : Fin n → Formula V}
    (hA : A.size ≤ M ∧ A.depth ≤ e) (hu : ∀ v, (u v).size ≤ M ∧ (u v).depth ≤ e) :
    ∀ v, (Matrix.vecCons A u v).size ≤ M ∧ (Matrix.vecCons A u v).depth ≤ e := by
  intro v
  refine Fin.cases ?_ (fun i => ?_) v
  · simpa using hA
  · simpa using hu i

/-! ### The calculus of `X ≡ₙ Y` -/

namespace PTK

namespace DerivesEach

open ArithImpl

variable {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ n : ℕ} {X Y Z X' Y' : BitSeq V}

@[blueprint "aux:arithimpl-calc-eqseqs-intro"
  (statement := /-- \emph{$X\equiv_nY$ bit by bit.} If $X_i\Leftrightarrow Y_i$ is derivable
    with depth $d$ and size $s$ for every $i<n$, then each sequent of $X\equiv_nY$ is. -/)]
theorem eqSeqs (h : ∀ i < n, DerivesEach hyps d s (Formula.iffSeqs (X i) (Y i))) :
    DerivesEach hyps d s (BitSeq.eqSeqs X Y n) := fun P hP => by
  obtain ⟨i, hi, hP'⟩ := BitSeq.mem_eqSeqs.1 hP
  exact h i hi P (by rcases hP' with rfl | rfl <;> simp [Formula.iffSeqs])

@[blueprint "aux:arithimpl-calc-eqseqs-bit"
  (statement := /-- From $X\equiv_nY$ and $i<n$: $X_i\Leftrightarrow Y_i$. -/)]
theorem eqSeqs_bit (h : DerivesEach hyps d s (BitSeq.eqSeqs X Y n)) {i : ℕ} (hi : i < n) :
    DerivesEach hyps d s (Formula.iffSeqs (X i) (Y i)) :=
  fun P hP => h P (BitSeq.mem_eqSeqs.2 ⟨i, hi, by simpa [Formula.iffSeqs] using hP⟩)

@[blueprint "aux:arithimpl-calc-eqseqs-refl"
  (statement := /-- \emph{Reflexivity:} for an $(n,M,e)$-bounded $X$, $X\equiv_nX$ is
    derivable with depth $e$ and size $2M+1$. -/)]
theorem eqSeqs_refl {M e : ℕ} (hX : BitSeq.Bounded X n M e) :
    DerivesEach hyps e (2 * M + 1) (BitSeq.eqSeqs X X n) :=
  eqSeqs fun i hi => (iffSeqs_refl (X i)).mono_bounds (hX i hi).2 (by
    have := (hX i hi).1
    omega)

@[blueprint "aux:arithimpl-calc-eqseqs-symm"
  (statement := /-- \emph{Symmetry:} from $X\equiv_nY$, $Y\equiv_nX$ (the same sequents). -/)]
theorem eqSeqs_symm (h : DerivesEach hyps d s (BitSeq.eqSeqs X Y n)) :
    DerivesEach hyps d s (BitSeq.eqSeqs Y X n) :=
  eqSeqs fun _ hi => (h.eqSeqs_bit hi).iffSeqs_symm

@[blueprint "aux:arithimpl-calc-eqseqs-trans"
  (statement := /-- \emph{Transitivity:} from $X\equiv_nY$ (size $s_1$) and $Y\equiv_nZ$
    (size $s_2$), $X\equiv_nZ$ with size $4(s_1+s_2)$ (one cut per sequent). -/)]
theorem eqSeqs_trans (h₁ : DerivesEach hyps d s₁ (BitSeq.eqSeqs X Y n))
    (h₂ : DerivesEach hyps d s₂ (BitSeq.eqSeqs Y Z n)) :
    DerivesEach hyps d (4 * (s₁ + s₂)) (BitSeq.eqSeqs X Z n) :=
  eqSeqs fun _ hi => (h₁.eqSeqs_bit hi).iffSeqs_trans (h₂.eqSeqs_bit hi)

@[blueprint "aux:arithimpl-calc-eqseqs-mono"
  (statement := /-- From $X\equiv_nY$ and $n'\le n$: $X\equiv_{n'}Y$. -/)]
theorem eqSeqs_mono (h : DerivesEach hyps d s (BitSeq.eqSeqs X Y n)) {n' : ℕ} (hn : n' ≤ n) :
    DerivesEach hyps d s (BitSeq.eqSeqs X Y n') :=
  eqSeqs fun _ hi => h.eqSeqs_bit (lt_of_lt_of_le hi hn)

@[blueprint "aux:arithimpl-calc-eqseqs-congr"
  (statement := /-- $X\equiv_nY$ depends on the first $n$ bits only: if $X_i=X'_i$ and
    $Y_i=Y'_i$ as formulas for $i<n$, then $X\equiv_nY$ gives $X'\equiv_nY'$. -/)]
theorem eqSeqs_congr (h : DerivesEach hyps d s (BitSeq.eqSeqs X Y n))
    (hX : ∀ i < n, X i = X' i) (hY : ∀ i < n, Y i = Y' i) :
    DerivesEach hyps d s (BitSeq.eqSeqs X' Y' n) :=
  eqSeqs fun i hi => by
    rw [← hX i hi, ← hY i hi]
    exact h.eqSeqs_bit hi

@[blueprint "aux:arithimpl-calc-zeroseqs-intro"
  (statement := /-- If $X_i\Rightarrow$ is derivable with depth $d$ and size $s$ for all
    $a\le i<b$, then each sequent of the list $(X_i\Rightarrow)_{a\le i<b}$ is. -/)]
theorem zeroSeqs {a b : ℕ} (h : ∀ i, a ≤ i → i < b → Derives hyps d s ([X i] ⟹ [])) :
    DerivesEach hyps d s (BitSeq.zeroSeqs X a b) := fun P hP => by
  obtain ⟨i, ha, hb, rfl⟩ := BitSeq.mem_zeroSeqs.1 hP
  exact h i ha hb

@[blueprint "aux:arithimpl-calc-zeroseqs-bit"
  (statement := /-- From the list $(X_i\Rightarrow)_{a\le i<b}$ and $a\le i<b$: the sequent
    $X_i\Rightarrow$. -/)]
theorem zeroSeqs_bit {a b : ℕ} (h : DerivesEach hyps d s (BitSeq.zeroSeqs X a b)) {i : ℕ}
    (ha : a ≤ i) (hb : i < b) : Derives hyps d s ([X i] ⟹ []) :=
  h _ (BitSeq.mem_zeroSeqs.2 ⟨i, ha, hb, rfl⟩)

@[blueprint "aux:arithimpl-calc-eqseqs-of-hyps"
  (statement := /-- If the sequents of $X\equiv_nY$ are in $\mathcal H$ (e.g. hypotheses of
    the law that is being derived) and $X,Y$ are $(n,M,e)$-bounded, they are derivable from
    $\mathcal H$ with depth $e$ and size $2M+1$. -/)]
theorem eqSeqs_of_hyps {M e : ℕ} (hmem : ∀ P ∈ BitSeq.eqSeqs X Y n, P ∈ hyps)
    (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e) :
    DerivesEach hyps e (2 * M + 1) (BitSeq.eqSeqs X Y n) :=
  eqSeqs fun i hi => iffSeqs_of_hyps
    (fun P hP => hmem P (BitSeq.mem_eqSeqs.2 ⟨i, hi, by simpa [Formula.iffSeqs] using hP⟩))
    (hX i hi) (hY i hi)

@[blueprint "aux:arithimpl-calc-zeroseqs-of-hyps"
  (statement := /-- If the sequents $X_i\Rightarrow$, $a\le i<b$, are in $\mathcal H$ and
    the $X_i$ have size $\le M$ and depth $\le e$, they are derivable from $\mathcal H$ with
    depth $e$ and size $M+1$. -/)]
theorem zeroSeqs_of_hyps {a b M e : ℕ} (hmem : ∀ P ∈ BitSeq.zeroSeqs X a b, P ∈ hyps)
    (hX : ∀ i, a ≤ i → i < b → (X i).size ≤ M ∧ (X i).depth ≤ e) :
    DerivesEach hyps e (M + 1) (BitSeq.zeroSeqs X a b) :=
  zeroSeqs fun i ha hb => by
    have h := hX i ha hb
    exact Derives.hyp_le (hmem _ (BitSeq.mem_zeroSeqs.2 ⟨i, ha, hb, rfl⟩)) (by seq_arith)
      (by seq_arith)

@[blueprint "aux:arithimpl-calc-zeroseqs-mono"
  (statement := /-- From the list $(X_i\Rightarrow)_{a\le i<b}$ and $a\le a'$, $b'\le b$:
    the list $(X_i\Rightarrow)_{a'\le i<b'}$. -/)]
theorem zeroSeqs_mono {a b a' b' : ℕ} (h : DerivesEach hyps d s (BitSeq.zeroSeqs X a b))
    (ha : a ≤ a') (hb : b' ≤ b) : DerivesEach hyps d s (BitSeq.zeroSeqs X a' b') :=
  zeroSeqs fun _ h1 h2 => h.zeroSeqs_bit (ha.trans h1) (lt_of_lt_of_le h2 hb)

@[blueprint "aux:arithimpl-calc-zeroseqs-succ"
  (statement := /-- If $X_{i+1}\Rightarrow$ is derivable with depth $d$ and size $s$ for all
    $a\le i<b$, then each sequent of the list $(X_j\Rightarrow)_{a+1\le j<b+1}$ is. -/)]
theorem zeroSeqs_succ {a b : ℕ}
    (h : ∀ i, a ≤ i → i < b → Derives hyps d s ([X (i + 1)] ⟹ [])) :
    DerivesEach hyps d s (BitSeq.zeroSeqs X (a + 1) (b + 1)) :=
  zeroSeqs fun j ha hb => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact h i (by omega) (by omega)

@[blueprint "aux:arithimpl-calc-zeroseqs-cons-bit"
  (statement := /-- From $X_a\Rightarrow$ (size $s_1$; needed only if $a<b$) and
    $(X_i\Rightarrow)_{a+1\le i<b}$ (size $s_2$): $(X_i\Rightarrow)_{a\le i<b}$ with size
    $s_1+s_2$. -/)]
theorem zeroSeqs_cons_bit {a b : ℕ} (h₀ : a < b → Derives hyps d s₁ ([X a] ⟹ []))
    (h : DerivesEach hyps d s₂ (BitSeq.zeroSeqs X (a + 1) b)) :
    DerivesEach hyps d (s₁ + s₂) (BitSeq.zeroSeqs X a b) :=
  zeroSeqs fun i ha hb => by
    rcases Nat.eq_or_lt_of_le ha with rfl | h3
    · exact (h₀ hb).mono_bounds le_rfl (Nat.le_add_right _ _)
    · exact (h.zeroSeqs_bit h3 hb).mono_bounds le_rfl (Nat.le_add_left _ _)

@[blueprint "aux:arithimpl-calc-zeroseqs-append-mono"
  (statement := /-- From the two lists $(X_i\Rightarrow)_{a\le i<b}$, $(Y_i\Rightarrow)_{a\le
    i<b}$ and $a\le a'$, $b'\le b$: the two lists for $a'\le i<b'$ (the same sequents). -/)]
theorem zeroSeqs_append_mono {a b a' b' : ℕ}
    (h : DerivesEach hyps d s (BitSeq.zeroSeqs X a b ++ BitSeq.zeroSeqs Y a b)) (ha : a ≤ a')
    (hb : b' ≤ b) :
    DerivesEach hyps d s (BitSeq.zeroSeqs X a' b' ++ BitSeq.zeroSeqs Y a' b') :=
  h.of_subset fun P hP => by
    rcases List.mem_append.1 hP with hP | hP
    · obtain ⟨i, h1, h2, rfl⟩ := BitSeq.mem_zeroSeqs.1 hP
      exact List.mem_append_left _
        (BitSeq.mem_zeroSeqs.2 ⟨i, ha.trans h1, lt_of_lt_of_le h2 hb, rfl⟩)
    · obtain ⟨i, h1, h2, rfl⟩ := BitSeq.mem_zeroSeqs.1 hP
      exact List.mem_append_right _
        (BitSeq.mem_zeroSeqs.2 ⟨i, ha.trans h1, lt_of_lt_of_le h2 hb, rfl⟩)

@[blueprint "aux:arithimpl-calc-zeroseqs-of-eqseqs"
  (statement := /-- From $X\equiv_nY$ (size $s_1$) and $(Y_i\Rightarrow)_{a\le i<n}$ (size
    $s_2$): $(X_i\Rightarrow)_{a\le i<n}$ with size $4(s_1+s_2)$ (one cut per sequent). -/)]
theorem zeroSeqs_of_eqSeqs_zeroSeqs {a : ℕ} (h₁ : DerivesEach hyps d s₁ (BitSeq.eqSeqs X Y n))
    (h₂ : DerivesEach hyps d s₂ (BitSeq.zeroSeqs Y a n)) :
    DerivesEach hyps d (4 * (s₁ + s₂)) (BitSeq.zeroSeqs X a n) :=
  zeroSeqs fun i ha hb =>
    (h₁.eqSeqs_bit hb).iff_mp.cut_append_le (Γ₁ := [X i]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
      (h₂.zeroSeqs_bit ha hb)

@[blueprint "aux:arithimpl-calc-eqseqs-split"
  (statement := /-- \emph{$X\equiv_nY$ in two ranges.} If $X_i\Leftrightarrow Y_i$ is
    derivable with size $s_1$ for $i<n$, $i<W$ and with size $s_2$ for $W\le i<n$, then each
    sequent of $X\equiv_nY$ is derivable with size $s_1+s_2$. -/)]
theorem eqSeqs_split {W : ℕ}
    (h₁ : ∀ i < n, i < W → DerivesEach hyps d s₁ (Formula.iffSeqs (X i) (Y i)))
    (h₂ : ∀ i < n, W ≤ i → DerivesEach hyps d s₂ (Formula.iffSeqs (X i) (Y i))) :
    DerivesEach hyps d (s₁ + s₂) (BitSeq.eqSeqs X Y n) :=
  eqSeqs fun i hi => by
    by_cases hiW : i < W
    · exact (h₁ i hi hiW).mono_bounds le_rfl (Nat.le_add_right _ _)
    · exact (h₂ i hi (not_lt.1 hiW)).mono_bounds le_rfl (Nat.le_add_left _ _)

end DerivesEach

end PTK

namespace ArithImpl

open PTK

variable {V : Type u} {B B' : ℕ}

@[simp, blueprint "aux:arithimpl-calc-length-eqseqs"
  (statement := /-- The list $X\equiv_nY$ has $2n$ sequents. -/)]
theorem BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) :
    (BitSeq.eqSeqs X Y n).length = 2 * n := by
  induction n with
  | zero => simp [BitSeq.eqSeqs]
  | succ n ih =>
    have h : BitSeq.eqSeqs X Y (n + 1) =
        BitSeq.eqSeqs X Y n ++ Formula.iffSeqs (X n) (Y n) := by
      simp [BitSeq.eqSeqs, List.range_succ, List.flatMap_append]
    rw [h, List.length_append, ih]
    simp only [Formula.iffSeqs, List.length_cons, List.length_nil]
    omega

@[simp, blueprint "aux:arithimpl-calc-length-zeroseqs"
  (statement := /-- The list $(X_i\Rightarrow)_{a\le i<b}$ has $b-a$ sequents. -/)]
theorem BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) :
    (BitSeq.zeroSeqs X a b).length = b - a := by
  simp [BitSeq.zeroSeqs]

@[blueprint "aux:arithimpl-calc-mem-interface-eqseqs"
  (statement := /-- For a $B$-interface $w$ and a $B'$-interface $w'$ with magnitude
    sequences $|w|,|w'|$: the sequents of the equality judgement $w\doteq w'$ are those of
    $w^\pm\Leftrightarrow w'^\pm$ and those of $|w|\equiv_{\max(B,B')}|w'|$. -/)]
theorem mem_interface_eqSeqs_iff {w : Interface V B} {w' : Interface V B'} {T : Sequent V} :
    T ∈ (w ≐ w') ↔ T ∈ Formula.iffSeqs w.sign w'.sign ∨
      T ∈ BitSeq.eqSeqs (magSeq w) (magSeq w') (max B B') := by
  have e : T ∈ Formula.iffSeqs w.sign w'.sign ↔
      (T = ([w.sign] ⟹ [w'.sign]) ∨ T = ([w'.sign] ⟹ [w.sign])) := by
    simp [Formula.iffSeqs]
  rw [Cert.mem_eqSeqs_iff, BitSeq.mem_eqSeqs, e]
  exact Iff.rfl

@[blueprint "aux:arithimpl-calc-interface-eqseqs-intro"
  (statement := /-- \emph{From the magnitude sequences to the equality judgement.} If
    $w^\pm\Leftrightarrow w'^\pm$ is derivable with size $s_1$ and
    $|w|\equiv_{\max(B,B')}|w'|$ with size $s_2$, then each sequent of $w\doteq w'$ is
    derivable with size $s_1+s_2$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.interface_eqSeqs {hyps : Set (Sequent V)}
    {d s₁ s₂ : ℕ} {w : Interface V B} {w' : Interface V B'}
    (hs : DerivesEach hyps d s₁ (Formula.iffSeqs w.sign w'.sign))
    (hm : DerivesEach hyps d s₂ (BitSeq.eqSeqs (magSeq w) (magSeq w') (max B B'))) :
    DerivesEach hyps d (s₁ + s₂) (w ≐ w') :=
  (hs.append hm).of_subset fun _ hT =>
    List.mem_append.2 (mem_interface_eqSeqs_iff.1 hT)

@[blueprint "aux:arithimpl-calc-interface-eqseqs-elim"
  (statement := /-- \emph{From the equality judgement to the magnitude sequences.} If each
    sequent of $w\doteq w'$ is derivable, so are $w^\pm\Leftrightarrow w'^\pm$ and
    $|w|\equiv_{\max(B,B')}|w'|$, within the same bounds. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.of_interface_eqSeqs {hyps : Set (Sequent V)}
    {d s : ℕ} {w : Interface V B} {w' : Interface V B'} (h : DerivesEach hyps d s (w ≐ w')) :
    DerivesEach hyps d s (Formula.iffSeqs w.sign w'.sign) ∧
      DerivesEach hyps d s (BitSeq.eqSeqs (magSeq w) (magSeq w') (max B B')) :=
  ⟨h.of_subset fun _ hT => mem_interface_eqSeqs_iff.2 (Or.inl hT),
    h.of_subset fun _ hT => mem_interface_eqSeqs_iff.2 (Or.inr hT)⟩

/-! ### Bounds -/

@[blueprint "aux:arithimpl-calc-bounded-mono-bdd"
  (statement := /-- Boundedness of a bit sequence is monotone in the size bound and in the
    depth bound (the side conditions are discharged by linear arithmetic): operands with
    different bounds are brought to a common bound, e.g. the sum of the size bounds. -/)]
theorem BitSeq.Bounded.mono_bdd {X : BitSeq V} {n M e M' e' : ℕ} (h : BitSeq.Bounded X n M e)
    (hM : M ≤ M' := by omega) (he : e ≤ e' := by omega) : BitSeq.Bounded X n M' e' :=
  h.mono le_rfl hM he

@[blueprint "aux:arithimpl-calc-range-map-bdd"
  (statement := /-- For an $(n,M,e)$-bounded bit sequence $X$ and $i\le n$: the list
    $X_0,\dots,X_{i-1}$ has size $\le nM$ and depth $\le e$. -/)]
theorem sizeList_depthList_range_map_le {X : BitSeq V} {n M e i : ℕ}
    (hX : BitSeq.Bounded X n M e) (hi : i ≤ n) :
    sizeList ((List.range i).map X) ≤ n * M ∧ depthList ((List.range i).map X) ≤ e := by
  refine ⟨?_, ?_⟩
  · have h := sizeList_map_le (List.range i) X (M := M)
      fun j hj => (hX j (lt_of_lt_of_le (List.mem_range.1 hj) hi)).1
    rw [List.length_range] at h
    exact h.trans (Nat.mul_le_mul_right M hi)
  · rw [depthList_le_iff]
    intro A hA
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
    exact (hX j (lt_of_lt_of_le (List.mem_range.1 hj) hi)).2

/-! ### Bounds for the carries -/

/-- The size bound `n² (2M + 1) + 1` of the carries into the positions `≤ n` of a sum of
`(n, M, e)`-bounded bit sequences. -/
@[blueprint "aux:arithimpl-calc-carrysize"
  (statement := /-- $\mathrm{carrySize}(n,M):=n^2(2M+1)+1$: the bound for the size of the
    carries $C_i(X,Y)$, $i\le n$, of $(n,M,e)$-bounded bit sequences. -/)]
def carrySize (n M : ℕ) : ℕ := n * (n * (2 * M + 1)) + 1

@[blueprint "aux:arithimpl-calc-polybdd-carrysize"
  (statement := /-- $\mathrm{carrySize}$ is polynomially bounded. -/)]
theorem polyBdd_carrySize : PolyBdd carrySize := by
  unfold carrySize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_carrySize)

@[blueprint "aux:arithimpl-calc-size-depth-carry"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i\le n$: $|C_i(X,Y)|\le
    \mathrm{carrySize}(n,M)$ and $\mathrm{dp}(C_i(X,Y))\le e+3$. -/)]
theorem size_depth_carry_le {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i ≤ n) :
    (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3 := by
  refine ⟨?_, depth_carry_le (fun k hk => (hX k (lt_of_lt_of_le hk hi)).2)
    (fun k hk => (hY k (lt_of_lt_of_le hk hi)).2)⟩
  have h := size_carry_le (X := X) (Y := Y) (i := i) (M := M)
    (fun k hk => (hX k (lt_of_lt_of_le hk hi)).1) (fun k hk => (hY k (lt_of_lt_of_le hk hi)).1)
  have h2 : i * (i * (2 * M + 1)) ≤ n * (n * (2 * M + 1)) :=
    Nat.mul_le_mul hi (Nat.mul_le_mul_right _ hi)
  unfold carrySize
  omega

@[blueprint "aux:arithimpl-calc-size-depth-borrow"
  (statement := /-- For $(n,M,e)$-bounded $X,Y$ and $i\le n$: $|B_i(X,Y)|\le
    \mathrm{carrySize}(n,M+1)$ and $\mathrm{dp}(B_i(X,Y))\le e+4$. -/)]
theorem size_depth_borrow_le {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) (hi : i ≤ n) :
    (borrow X Y i).size ≤ carrySize n (M + 1) ∧ (borrow X Y i).depth ≤ e + 4 :=
  size_depth_carry_le (bounded_bnot hX) (hY.mono le_rfl (Nat.le_succ M) (Nat.le_succ e)) hi

@[blueprint "aux:arithimpl-calc-carry-zero-derives"
  (statement := /-- $C_0(X,Y)\Rightarrow$ is an initial sequent ($C_0$ is the empty
    disjunction): it is derivable with depth $1$ and size $2$. -/)]
theorem carry_zero_derives {hyps : Set (Sequent V)} (X Y : BitSeq V) :
    Derives hyps 1 2 ([carry X Y 0] ⟹ []) :=
  Derives.rule₀_le (.bot 1 [] (by simp)) rfl rfl (by simp [carry]) (by simp [carry])

@[blueprint "aux:arithimpl-calc-borrow-zero-derives"
  (statement := /-- The borrow into position $0$ is the empty disjunction:
    $\mathsf{PTK}[d,2]\vdash_{\mathcal H}B_0(X,Y)\Rightarrow$ for every $d\ge1$ (an initial
    sequent). -/)]
theorem borrow_zero_derives {hyps : Set (Sequent V)} (X Y : BitSeq V) {d : ℕ} (hd : 1 ≤ d) :
    Derives hyps d 2 ([borrow X Y 0] ⟹ []) :=
  Derives.rule₀_le (.bot 1 [] (by simp)) rfl rfl (by simpa [borrow, carry] using hd)
    (by simp [borrow, carry])

/-! ### Bounds for sums as operands -/

/-- The common size bound `M + 12 (M + 1) n²` of `(n, M, e)`-bounded operands and of their
sums. -/
@[blueprint "aux:arithimpl-calc-uaddsize"
  (statement := /-- $\mathrm{uaddSize}(n,M):=M+12(M+1)n^2$: a common bound for the sizes of
    the bits of $(n,M,e)$-bounded bit sequences and of their sums. -/)]
def uaddSize (n M : ℕ) : ℕ := M + 12 * (M + 1) * n ^ 2

@[blueprint "aux:arithimpl-calc-polybdd-uaddsize"
  (statement := /-- $\mathrm{uaddSize}$ is polynomially bounded. -/)]
theorem polyBdd_uaddSize : PolyBdd uaddSize := by
  unfold uaddSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_uaddSize)

@[blueprint "aux:arithimpl-calc-bounded-lift-uadd"
  (statement := /-- An $(n,M,e)$-bounded bit sequence is
    $(n,\mathrm{uaddSize}(n,M),e+7)$-bounded: the bounds of a sum of two such sequences. -/)]
theorem BitSeq.Bounded.lift_uadd {X : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e) :
    BitSeq.Bounded X n (uaddSize n M) (e + 7) :=
  hX.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _)

@[blueprint "aux:arithimpl-calc-bounded-uadd-common"
  (statement := /-- If $X,Y$ are $(n,M,e)$-bounded then $X+Y$ is
    $(n,\mathrm{uaddSize}(n,M),e+7)$-bounded. -/)]
theorem bounded_uadd_common {X Y : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) : BitSeq.Bounded (uadd X Y) n (uaddSize n M) (e + 7) :=
  (bounded_uadd hX hY).mono le_rfl (Nat.le_add_left _ _) le_rfl

/-- `bit_arith` proves goals about the size and the depth of explicit sequents and formulas
built with `maj3`, `xor3`, `mux` and the connectives from hypotheses about the atoms: it
unfolds the definitions (in the goal and in the hypotheses) and calls `omega`. -/
macro "bit_arith" : tactic =>
  `(tactic| ((try simp only [maj3, xor3, mux, Formula.iffSeqs, Sequent.size_mk,
      Sequent.depth_mk, sizeList_cons, sizeList_nil, sizeList_append, depthList_cons,
      depthList_nil, depthList_append, size_thr, size_neg, size_var, depth_thr, depth_neg,
      depth_var, List.length_cons, List.length_nil] at *) <;> omega))

@[blueprint "aux:arithimpl-calc-bdd-thr-pair"
  (statement := /-- If $a,b$ have size $\le M$ and depth $\le e$, the threshold formula
    $T_{2,j}(a,b)$ has size $\le2M+1$ and depth $\le e+1$. -/)]
theorem bdd_thr_pair {a b : Formula V} {M e : ℕ} (j : ℕ) (ha : a.size ≤ M ∧ a.depth ≤ e)
    (hb : b.size ≤ M ∧ b.depth ≤ e) :
    (thr j [a, b]).size ≤ 2 * M + 1 ∧ (thr j [a, b]).depth ≤ e + 1 := by
  constructor <;> bit_arith

end ArithImpl

end TC0SubExp
