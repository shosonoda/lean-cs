import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsCount

/-!
# Twin of `ArithImpl/LawCalcInd.lean`: decided states, indicator families, congruence

The derivation-producing statements of `TC0SubExp.ArithImpl.LawCalcInd` (and the statement
`PTK.DerivesAll.iterate` of `ArithImpl/LawTools.lean`) with their derivations named, in the order
of the library file. Every statement keeps the binders of the library and their order; the
realizers of the premises are implicit binders, the realizer of the conclusion is a generator
`x.gen` (a function of the data and of the realizers of the premises) or an explicit list
program. The shapes of the library and the forms they take here:

* an implication premise `p → Derives …` becomes `p → Realizes π …`; a case distinction on a
  decidable proposition becomes an `if` in the generator (`decSeqIntro.gen`, `decSeqNot.gen`,
  `iffSeqsOfDecSeq.gen`, …);
* a family premise `∀ v ∈ l, Derives …` becomes `∀ v ∈ l, Realizes (σ v) …` with a function `σ`
  on the indices;
* a conclusion that is a conjunction of judgements is a conjunction of realized judgements with
  one generator for each member (`countOfExact.gen₁`, `countOfExact.gen₂`);
* a member of a list of sequents is taken out by position (`List.headD`) or by the equality test
  on sequents (`lookupGen` of `Pilot/ByCases.lean`), so the packs take `[DecidableEq V]`;
* the case distinctions over indicator families use `Pilot/ByCases.lean`: their hypothesis sets
  are given by lists (`[ListHyps hyps hs]`), as for `RealizesEach.by_cases_range`.

The formula congruence of `Proof/Congruence.lean` (`Derives.subst_congr` and the congruence of
the threshold connective) has no realizer form in the pilot; it is written here, with the bounds
of the substitution theorem required at the variables of the formula only. Its generator is
**flat** (part E, `substCongrFlat.gen`): both directions at every subformula occurrence, a
`flatMap` over the occurrences; the size bounds of the congruence statements are the library's
tripled. The evaluation in a decided state uses the flat evaluation generator `evalGenFlat`
(`Pilot/FlatTools.lean`). No statement is open.
-/

namespace TC0SubExp

universe u v

open Formula ArithImpl

namespace PTK

variable {U : Type v} {V : Type u}

/-! ### Unrolled induction (`ArithImpl/LawTools.lean`) -/

/-- The generator of `PTK.DerivesAll.iterate`: the derivation of the base invariant, then, step
by step, the derivations of the sequents of the next invariant. -/
def iterate.gen (Inv : ℕ → List (Sequent V)) (n : ℕ) (π₀ : Derivation V)
    (σ : ℕ → Sequent V → Derivation V) : Derivation V :=
  π₀ ++ (List.range n).flatMap fun i => (Inv (i + 1)).flatMap (σ i)

/-- `DerivesAll.iterate`: the unrolled induction, one derivation of all the invariants. -/
theorem RealizesAll.iterate {hyps : Set (Sequent V)} {d s₀ t ℓ : ℕ} {π₀ : Derivation V}
    {σ : ℕ → Sequent V → Derivation V} (Inv : ℕ → List (Sequent V)) (n : ℕ)
    (h0 : RealizesAll π₀ hyps d s₀ (Inv 0)) (hlen : ∀ i < n, (Inv (i + 1)).length ≤ ℓ)
    (hstep : ∀ i < n, ∀ Q ∈ Inv (i + 1),
      Realizes (σ i Q) (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) d t Q) :
    RealizesAll (iterate.gen Inv n π₀ σ) hyps d (s₀ + n * (ℓ * t))
      ((List.range (n + 1)).flatMap Inv) := by
  induction n with
  | zero => simpa [iterate.gen] using h0
  | succ n ih =>
    have h1 := ih (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have h2 := realizesAll_flatMap_const (Inv (n + 1)) (f := fun Q => Q)
      (hstep n (Nat.lt_succ_self n))
    rw [List.map_id'] at h2
    have hsub : hyps ∪ {P | ∃ j ≤ n, P ∈ Inv j} ⊆
        hyps ∪ {P | P ∈ (List.range (n + 1)).flatMap Inv} := by
      rintro P (hP | ⟨j, hj, hP⟩)
      · exact Or.inl hP
      · exact Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), hP⟩)
    have h3 := h1.chain_append
      (h2.mono le_rfl (Nat.mul_le_mul_right t (hlen n (Nat.lt_succ_self n))) hsub)
    have e : iterate.gen Inv (n + 1) π₀ σ =
        iterate.gen Inv n π₀ σ ++ (Inv (n + 1)).flatMap (σ n) := by
      simp only [iterate.gen, flatMap_range_succ (fun i => (Inv (i + 1)).flatMap (σ i)),
        List.append_assoc]
    rw [e, flatMap_range_succ Inv (n + 1), Nat.succ_mul, ← Nat.add_assoc]
    exact h3

example : type_of% @DerivesAll.iterate.{u} := fun {V hyps d s₀ t ℓ} Inv n h0 hlen hstep => by
  obtain ⟨_, h0⟩ := h0.exists_realizesAll
  have hex : ∀ i Q, ∃ π, i < n → Q ∈ Inv (i + 1) →
      Realizes π (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) d t Q := fun i Q => by
    by_cases h : i < n ∧ Q ∈ Inv (i + 1)
    · exact (hstep i h.1 Q h.2).exists_realizes.imp fun _ h' _ _ => h'
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose σ hσ using hex
  exact (RealizesAll.iterate Inv n h0 hlen fun i hi Q hQ => hσ i Q hi hQ).derivesAll

variable {hyps : Set (Sequent V)} {d s s₁ s₂ t : ℕ} {F G : Formula V}
  {π π₁ π₂ : Derivation V} {πs πs₁ πs₂ : List (Derivation V)}

/-! ### Decided formulas -/

section DecSeq

variable {p q : Prop}

/-- `Derives.of_decSeq_pos`: the same derivation. -/
theorem Realizes.of_decSeq_pos {_ : Decidable p} (h : Realizes π hyps d s (decSeq p F))
    (hp : p) : Realizes π hyps d s ([] ⟹ [F]) := by
  rwa [decSeq_pos hp] at h

/-- `Derives.of_decSeq_neg`: the same derivation. -/
theorem Realizes.of_decSeq_neg {_ : Decidable p} (h : Realizes π hyps d s (decSeq p F))
    (hp : ¬p) : Realizes π hyps d s ([F] ⟹ []) := by
  rwa [decSeq_neg hp] at h

/-- `Derives.decSeq_of_pos`: the same derivation. -/
theorem Realizes.decSeq_of_pos [Decidable p] (hp : p) (h : Realizes π hyps d s ([] ⟹ [F])) :
    Realizes π hyps d s (decSeq p F) := by
  rwa [decSeq_pos hp]

/-- `Derives.decSeq_of_neg`: the same derivation. -/
theorem Realizes.decSeq_of_neg [Decidable p] (hp : ¬p) (h : Realizes π hyps d s ([F] ⟹ [])) :
    Realizes π hyps d s (decSeq p F) := by
  rwa [decSeq_neg hp]

/-- The generator of `Derives.decSeq_intro`: the derivation of the case that holds. -/
def decSeqIntro.gen (p : Prop) [Decidable p] (π₁ π₂ : Derivation V) : Derivation V :=
  if p then π₁ else π₂

/-- `Derives.decSeq_intro`: the case distinction in the metatheory is an `if` in the
generator. -/
theorem Realizes.decSeq_intro [Decidable p] (h₁ : p → Realizes π₁ hyps d s₁ ([] ⟹ [F]))
    (h₂ : ¬p → Realizes π₂ hyps d s₂ ([F] ⟹ [])) :
    Realizes (decSeqIntro.gen p π₁ π₂) hyps d (s₁ + s₂) (decSeq p F) := by
  by_cases hp : p
  · rw [decSeqIntro.gen, ite_eq_left hp]
    exact Realizes.decSeq_of_pos hp ((h₁ hp).mono_bounds le_rfl (Nat.le_add_right _ _))
  · rw [decSeqIntro.gen, ite_eq_right hp]
    exact Realizes.decSeq_of_neg hp ((h₂ hp).mono_bounds le_rfl (Nat.le_add_left _ _))

/-- `Derives.decSeq_congr`: the same derivation. -/
theorem Realizes.decSeq_congr {_ : Decidable p} [Decidable q]
    (h : Realizes π hyps d s (decSeq p F)) (hpq : p ↔ q) :
    Realizes π hyps d s (decSeq q F) := by
  rwa [← ArithImpl.decSeq_congr hpq]

/-- `Derives.decSeq_inst`: the same derivation. -/
theorem Realizes.decSeq_inst {dp dp' : Decidable p}
    (h : Realizes π hyps d s (@decSeq V p dp F)) : Realizes π hyps d s (@decSeq V p dp' F) := by
  rwa [Subsingleton.elim dp' dp]

/-- The generator of `Derives.decSeq_not`: one negation rule, on the side given by `p`. -/
def decSeqNot.gen (p : Prop) [Decidable p] (F : Formula V) (π : Derivation V) :
    Derivation V :=
  if p then negL.gen F [] [] π else negR.gen F [] [] π

/-- `Derives.decSeq_not`. -/
theorem Realizes.decSeq_not {_ : Decidable p} (h : Realizes π hyps d s (decSeq p F))
    (hd : F.depth + 1 ≤ d) :
    Realizes (decSeqNot.gen p F π) hyps d (s + F.size + 2) (decSeq (¬p) (neg F)) := by
  by_cases hp : p
  · rw [decSeqNot.gen, ite_eq_left hp]
    exact Realizes.decSeq_of_neg (not_not_intro hp)
      ((h.of_decSeq_pos hp).negL.mono_bounds (max_le le_rfl hd) (by seq_arith))
  · rw [decSeqNot.gen, ite_eq_right hp]
    exact Realizes.decSeq_of_pos hp
      ((h.of_decSeq_neg hp).negR.mono_bounds (max_le le_rfl hd) (by seq_arith))

/-- The generator of `Derives.decSeq_ofNat`: one initial sequent (`⟹ ⊤` or `⊥ ⟹`). -/
def decSeqOfNat.gen (V : Type u) (c i : ℕ) : Derivation V :=
  if c.testBit i = true then thrZero.gen [] else rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ [])

/-- `Derives.decSeq_ofNat`: the bits of a constant are initial sequents. -/
theorem Realizes.decSeq_ofNat (c i : ℕ) :
    Realizes (decSeqOfNat.gen V c i) hyps 1 2
      (decSeq (c.testBit i = true) ((BitSeq.ofNat c : BitSeq V) i)) := by
  by_cases h : c.testBit i = true
  · rw [decSeqOfNat.gen, ite_eq_left h]
    have e : (BitSeq.ofNat c : BitSeq V) i = Formula.top := by simp [BitSeq.ofNat, h]
    refine Realizes.decSeq_of_pos h ?_
    rw [e]
    exact (Realizes.thr_zero ([] : List (Formula V))).mono_bounds (by simp) (by simp)
  · rw [decSeqOfNat.gen, ite_eq_right h]
    have e : (BitSeq.ofNat c : BitSeq V) i = Formula.bot := by simp [BitSeq.ofNat, h]
    refine Realizes.decSeq_of_neg h ?_
    rw [e]
    exact Realizes.bot_nil

/-- The generator of `Derives.decSeq_or_cons`: disjunction introduction if `p`, weakening of
the threshold if `q`, two cuts otherwise. -/
def decSeqOrCons.gen [DecidableEq V] (p q : Prop) [Decidable p] [Decidable q] (A : Formula V)
    (As : List (Formula V)) (π₁ π₂ : Derivation V) : Derivation V :=
  if p then
    cutAppendLe.gen A [] [] [] [Formula.or (A :: As)] π₁ (orIntroLe.gen A (A :: As))
  else if q then
    cutAppendLe.gen (Formula.or As) [] [] [] [Formula.or (A :: As)] π₂
      (thrConsWeaken'.gen A As 1)
  else
    cutAppendLe.gen A [Formula.or (A :: As)] [] [] []
      (cutAppendLe.gen (Formula.or As) [Formula.or (A :: As)] [] [A] [] (thrConsLeft'.gen A As 1)
        π₂) π₁

/-- `Derives.decSeq_or_cons`. -/
theorem Realizes.decSeq_or_cons [DecidableEq V] {A : Formula V} {As : List (Formula V)}
    {_ : Decidable p} {_ : Decidable q} {S : ℕ} (hA : Realizes π₁ hyps d s₁ (decSeq p A))
    (hAs : Realizes π₂ hyps d s₂ (decSeq q (Formula.or As))) (hd : depthList (A :: As) + 1 ≤ d)
    (hS : sizeList (A :: As) ≤ S) :
    Realizes (decSeqOrCons.gen p q A As π₁ π₂) hyps d
      (4 * (4 * (s₁ + s₂ + 48 * (S + 1) ^ 3) + s₁ + s₂))
      (decSeq (p ∨ q) (Formula.or (A :: As))) := by
  have hpow : 48 * (sizeList (A :: As) + 1) ^ 3 ≤ 48 * (S + 1) ^ 3 :=
    Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (by omega) 3)
  have hpos : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos S)
  have hS3 : S + 1 ≤ (S + 1) ^ 3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos S) (by norm_num : 1 ≤ 3)
  by_cases hp : p
  · rw [decSeqOrCons.gen, ite_eq_left hp]
    have i0 : Realizes (orIntroLe.gen A (A :: As)) hyps d (6 * (S + 1))
        ([A] ⟹ [Formula.or (A :: As)]) :=
      Realizes.or_intro_le (List.mem_cons_self) (by seq_arith) (by seq_arith)
    exact Realizes.decSeq_of_pos (Or.inl hp)
      (((hA.of_decSeq_pos hp).cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [Formula.or (A :: As)]) i0).mono_bounds le_rfl (by omega))
  · by_cases hq : q
    · rw [decSeqOrCons.gen, ite_eq_right hp, ite_eq_left hq]
      have w0 : Realizes (thrConsWeaken'.gen A As 1) hyps d (48 * (S + 1) ^ 3)
          ([Formula.or As] ⟹ [Formula.or (A :: As)]) :=
        (Realizes.thr_cons_weaken' A As 1).mono_bounds hd hpow
      exact Realizes.decSeq_of_pos (Or.inr hq)
        (((hAs.of_decSeq_pos hq).cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := [Formula.or (A :: As)]) w0).mono_bounds le_rfl (by omega))
    · rw [decSeqOrCons.gen, ite_eq_right hp, ite_eq_right hq]
      have l0 : Realizes (thrConsLeft'.gen A As 1) hyps d (48 * (S + 1) ^ 3)
          ([Formula.or (A :: As)] ⟹ [Formula.or As, A]) :=
        (Realizes.thr_cons_left' A As 1).mono_bounds hd (by omega)
      have c1 := l0.cut_append_le (Γ₁ := [Formula.or (A :: As)]) (Δ₁ := [A]) (Γ₂ := [])
        (Δ₂ := []) (hAs.of_decSeq_neg hq)
      have c2 := c1.cut_append_le (Γ₁ := [Formula.or (A :: As)]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := []) (hA.of_decSeq_neg hp)
      exact Realizes.decSeq_of_neg (fun h => h.elim hp hq) (c2.mono_bounds le_rfl (by omega))

end DecSeq

/-- The generator of `DerivesEach.iffSeqs_of_decSeq`: two weakenings, of the two derivations
of the true or of the false case. -/
def iffSeqsOfDecSeq.gen (p : Prop) [Decidable p] (F G : Formula V) (π₁ π₂ : Derivation V) :
    List (Derivation V) :=
  if p then [weakenLe.gen [] [G] [F] [G] π₂, weakenLe.gen [] [F] [G] [F] π₁]
  else [weakenLe.gen [F] [] [F] [G] π₁, weakenLe.gen [G] [] [G] [F] π₂]

/-- `DerivesEach.iffSeqs_of_decSeq`. -/
theorem RealizesEach.iffSeqs_of_decSeq {p q : Prop} {_ : Decidable p} {_ : Decidable q}
    {M : ℕ}
    (hF : Realizes π₁ hyps d s₁ (decSeq p F)) (hG : Realizes π₂ hyps d s₂ (decSeq q G))
    (hpq : p ↔ q) (bF : F.size ≤ M ∧ F.depth ≤ d) (bG : G.size ≤ M ∧ G.depth ≤ d) :
    RealizesEach (iffSeqsOfDecSeq.gen p F G π₁ π₂) hyps d (s₁ + s₂ + 2 * (2 * M + 1))
      (Formula.iffSeqs F G) := by
  by_cases hp : p
  · rw [iffSeqsOfDecSeq.gen, ite_eq_left hp]
    exact (RealizesEach.iffSeqs_of_true (hF.of_decSeq_pos hp) (hG.of_decSeq_pos (hpq.1 hp)) bF
      bG).mono_bounds le_rfl (by omega)
  · rw [iffSeqsOfDecSeq.gen, ite_eq_right hp]
    exact (RealizesEach.iffSeqs_of_false (hF.of_decSeq_neg hp)
      (hG.of_decSeq_neg fun hq => hp (hpq.2 hq)) bF bG).mono_bounds le_rfl (by omega)

/-! ### Evaluation in a decided state -/

/-- The realizer of the literal of the atom `x` in a decided state: the derivation of
`⟹ θ x` if `τ x`, one negation rule after the derivation of `θ x ⟹` otherwise. -/
def decSeqSubst.lit (τ : U → Prop) [DecidablePred τ] (θ : U → Formula V)
    (σ : U → Derivation V) (x : U) : Derivation V :=
  if τ x then σ x else negR.gen (θ x) [] [] (σ x)

/-- The literal of the atom `x` under the assignment `τ`, substituted. -/
def decSeqSubst.litF (τ : U → Prop) [DecidablePred τ] (θ₀ : U → Formula V) (x : U) :
    Formula V :=
  (ofLit (x, decide (τ x))).subst θ₀

/-- The substitution `θ` made total outside the variables of `C` (by the value at `v₀`). -/
def decSeqSubst.total [DecidableEq U] (θ : U → Formula V) (C : Formula U) (v₀ : U) :
    U → Formula V :=
  fun v => if v ∈ C.vars then θ v else θ v₀

/-- The generator of `Derives.decSeq_subst`: for a closed formula the evaluation without
hypotheses (the flat evaluation generator `evalGenFlat`, part E); otherwise the evaluation
lemma of `C` under the literals of `τ`,
substituted, and one cut for each variable occurrence (`cutListUniform.gen`), on the side
given by the truth value of `C`. -/
def decSeqSubst.gen [DecidableEq U] [DecidableEq V] (τ : U → Prop) [DecidablePred τ]
    (θ : U → Formula V) (C : Formula U) (σ : U → Derivation V) : Derivation V :=
  match C.vars.getLast? with
  | none => evalGenFlat (fun _ => false) [] (C.subst θ)
  | some v₀ =>
    let θ₀ := decSeqSubst.total θ C v₀
    let g := decSeqSubst.litF τ θ₀
    let π := (evalGenFlat (fun v => decide (τ v)) C.vars C).map (Sequent.subst θ₀)
    if C.eval (fun v => decide (τ v)) = true then
      cutListUniform.gen g
        (fun x => weakenLe.gen [] [g x] [] [g x, C.subst θ₀] (decSeqSubst.lit τ θ σ x)) []
        [C.subst θ₀] C.vars π
    else
      cutListUniform.gen g
        (fun x => weakenLe.gen [] [g x] [C.subst θ₀] [g x] (decSeqSubst.lit τ θ σ x))
        [C.subst θ₀] [] C.vars
        (weakenLe.gen (C.subst θ₀ :: C.vars.map g) [] (C.vars.map g ++ [C.subst θ₀]) [] π)

/-- `Derives.decSeq_subst`: evaluation in a decided state. The atoms of the formal formula need
an equality test (`[DecidableEq U]`, for `Realizes.eval_true_flat`). -/
theorem Realizes.decSeq_subst [DecidableEq U] [DecidableEq V] {σ : U → Derivation V}
    (τ : U → Prop) [DecidablePred τ] (θ : U → Formula V) (C : Formula U) {M e N k : ℕ}
    (hθ : ∀ v ∈ C.vars, Realizes (σ v) hyps d t (decSeq (τ v) (θ v)))
    (hb : ∀ v ∈ C.vars, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d) :
    Realizes (decSeqSubst.gen τ θ C σ) hyps d (N * t + 200 * N ^ 6 * (M + 1))
      (decSeq (C.eval (fun v => decide (τ v)) = true) (C.subst θ)) := by
  have hN1 : 1 ≤ N := Nat.lt_of_lt_of_le (size_pos C) hC.1
  have hlen := (length_vars_le_size C).trans hC.1
  rcases List.eq_nil_or_concat' C.vars with hxs | ⟨xs', v₀, hxs⟩
  · /- A closed formula: evaluation without hypotheses. -/
    have hg : C.vars.getLast? = none := by rw [hxs]; rfl
    simp only [decSeqSubst.gen, hg]
    have hv : (C.subst θ).vars = [] := by rw [vars_subst, hxs]; rfl
    have hs := size_subst_le_of_vars (θ := θ) (M := 1) C (by simp [hxs]) le_rfl
    have hdp := depth_subst_le_of_vars (θ := θ) (e := 0) C (by simp [hxs])
    have key := Realizes.count_of_closed (hyps := hyps) hv (fun _ => false)
      (p := C.eval (fun v => decide (τ v)) = true) (M := N) (d := d)
      (by rw [Formula.eval_subst, eval_eq_eval_of_vars C (by simp [hxs])])
      (by omega) (by omega) (by omega)
    refine key.mono_bounds le_rfl ?_
    have h5 : N ^ 5 ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
    have h6 : N ^ 6 ≤ N ^ 6 * (M + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
    rw [Nat.mul_assoc 200]
    omega
  · /- A formula with variables: the substitution is made total and bounded. -/
    have hg : C.vars.getLast? = some v₀ := by rw [hxs]; simp
    simp only [decSeqSubst.gen, hg]
    obtain ⟨σ', hσ'⟩ : ∃ σ' : U → Bool, σ' = fun v => decide (τ v) := ⟨_, rfl⟩
    rw [← hσ']
    have hv₀ : v₀ ∈ C.vars := by rw [hxs]; simp
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : U → Formula V, θ₀ = decSeqSubst.total θ C v₀ := ⟨_, rfl⟩
    rw [← hθ₀]
    have hθ₀v : ∀ v ∈ C.vars, θ₀ v = θ v := fun v hv => by
      rw [hθ₀, decSeqSubst.total]; exact ite_eq_left hv
    have hθ₀b : ∀ v, (θ₀ v).size ≤ M ∧ (θ₀ v).depth ≤ e := fun v => by
      by_cases hv : v ∈ C.vars
      · rw [hθ₀v v hv]
        exact hb v hv
      · have : θ₀ v = θ v₀ := by rw [hθ₀, decSeqSubst.total]; exact ite_eq_right hv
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
    /- The literals of the assignment, substituted. -/
    obtain ⟨g, hg'⟩ : ∃ g, g = decSeqSubst.litF τ θ₀ := ⟨_, rfl⟩
    rw [← hg']
    have hgx : ∀ x, g x = (ofLit (x, σ' x)).subst θ₀ := fun x => by
      rw [hg', decSeqSubst.litF, hσ']
    have hΛ' : C.vars.map g = (lits C.vars (C.vars.map σ')).map (Formula.subst θ₀) := by
      rw [lits_map_eq, List.map_map]
      exact List.map_congr_left fun x _ => hgx x
    have hlit : ∀ x ∈ C.vars, (g x).size ≤ M + 1 ∧ (g x).depth ≤ e + 1 ∧
        Realizes (decSeqSubst.lit τ θ σ x) hyps d (t + (M + 2)) ([] ⟹ [g x]) := fun x hx => by
      have hbx := hb x hx
      have hdx := hθ x hx
      rw [hgx x]
      by_cases hτ : τ x
      · have hσx : σ' x = true := by simp [hσ', hτ]
        rw [decSeqSubst.lit, ite_eq_left hτ]
        simp only [hσx, ofLit, subst_var, hθ₀v x hx]
        exact ⟨by omega, by omega, (hdx.of_decSeq_pos hτ).mono_bounds le_rfl (by omega)⟩
      · have hσx : σ' x = false := by simp [hσ', hτ]
        rw [decSeqSubst.lit, ite_eq_right hτ]
        simp only [hσx, ofLit, subst_neg, subst_var, hθ₀v x hx, size_neg, depth_neg]
        exact ⟨by omega, by omega,
          (hdx.of_decSeq_neg hτ).negR.mono_bounds (max_le le_rfl (by omega)) (by seq_arith)⟩
    have hΛs : sizeList (C.vars.map g) ≤ C.vars.length * (M + 1) :=
      sizeList_map_le _ _ fun x hx => (hlit x hx).1
    have hΛd : depthList (C.vars.map g) ≤ e + 1 := by
      rw [depthList_le_iff]
      intro A hA
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      exact (hlit x hx).2.1
    by_cases hval : C.eval σ' = true
    · /- $C$ is true: $\lambda_\tau\theta\Rightarrow C\theta$, and the literals are cut. -/
      rw [ite_eq_left hval]
      refine Realizes.decSeq_of_pos hval ?_
      have h0 := Realizes.eval_true_flat (hyps := (∅ : Set (Sequent U))) σ' C.vars
        (List.Subset.refl _) hval
      have h1 : Realizes ((evalGenFlat σ' C.vars C).map (Sequent.subst θ₀)) hyps d
          (78 * C.size ^ 5 * (C.vars.length + 1) * M) (C.vars.map g ++ [] ⟹ [C']) := by
        have := (h0.subst_of_forall_mem (θ := θ₀) (hyps' := hyps) (fun v => (hθ₀b v).1) hM1
          (fun v => (hθ₀b v).2) fun _ h => absurd h (Set.notMem_empty _)).mono_bounds
            (d' := d) (by omega) le_rfl
        rw [List.append_nil, hΛ', hC']
        exact this
      have key := Realizes.cut_list_uniform C.vars (g := g) (Γ := []) (Δ := [C'])
        (t := t + (M + 2) + (M + N * M + 2))
        (fun x hx => (hlit x hx).2.2.weaken_le (List.Subset.refl _)
          (List.cons_subset_cons _ (List.nil_subset _))
          (by
            have := (hlit x hx).2.1
            seq_arith)
          (by
            have := (hlit x hx).1
            seq_arith)) h1
      refine key.mono_bounds le_rfl (le_trans ?_ (decSeqSubst_size_le (t := t) hC.1 hlen hN1))
      have hsz : Sequent.size (C.vars.map g ++ [] ⟹ [C']) ≤
          C.vars.length * (M + 1) + N * M + 1 := by
        rw [List.append_nil]
        seq_arith
      have := Nat.mul_le_mul_left C.vars.length (Nat.add_le_add_left
        (Nat.mul_le_mul_left 3 hsz) (t + (M + 2) + (M + N * M + 2)))
      omega
    · /- $C$ is false: $C\theta,\lambda_\tau\theta\Rightarrow$, and the literals are cut. -/
      rw [ite_eq_right hval]
      refine Realizes.decSeq_of_neg hval ?_
      have hval' : C.eval σ' = false := by simpa using hval
      have h0 := Realizes.eval_false_flat (hyps := (∅ : Set (Sequent U))) σ' C.vars
        (List.Subset.refl _) hval'
      have h1 : Realizes ((evalGenFlat σ' C.vars C).map (Sequent.subst θ₀)) hyps d
          (78 * C.size ^ 5 * (C.vars.length + 1) * M) (C' :: C.vars.map g ⟹ []) := by
        have := (h0.subst_of_forall_mem (θ := θ₀) (hyps' := hyps) (fun v => (hθ₀b v).1) hM1
          (fun v => (hθ₀b v).2) fun _ h => absurd h (Set.notMem_empty _)).mono_bounds
            (d' := d) (by omega) le_rfl
        rw [hΛ', hC']
        exact this
      have h2 := h1.weaken_le (Γ' := C.vars.map g ++ [C']) (Δ' := []) (by simp)
        (List.Subset.refl _) (by seq_arith) (L := C.vars.length * (M + 1) + N * M + 1)
        (by seq_arith)
      have key := Realizes.cut_list_uniform C.vars (g := g) (Γ := [C']) (Δ := [])
        (t := t + (M + 2) + (M + N * M + 2))
        (fun x hx => (hlit x hx).2.2.weaken_le (List.nil_subset _) (List.Subset.refl _)
          (by
            have := (hlit x hx).2.1
            seq_arith)
          (by
            have := (hlit x hx).1
            seq_arith)) h2
      refine key.mono_bounds le_rfl (le_trans ?_ (decSeqSubst_size_le (t := t) hC.1 hlen hN1))
      have hsz : Sequent.size (C.vars.map g ++ [C'] ⟹ []) ≤
          C.vars.length * (M + 1) + N * M + 1 := by
        seq_arith
      have := Nat.mul_le_mul_left C.vars.length (Nat.add_le_add_left
        (Nat.mul_le_mul_left 3 hsz) (t + (M + 2) + (M + N * M + 2)))
      omega

/-- `Derives.decSeq_subst_bool`: the generator of `Derives.decSeq_subst` for the assignment
`σ v = true`. -/
theorem Realizes.decSeq_subst_bool [DecidableEq U] [DecidableEq V] {ς : U → Derivation V}
    (σ : U → Bool) (θ : U → Formula V) (C : Formula U) {M e N k : ℕ}
    (hθ : ∀ v ∈ C.vars, Realizes (ς v) hyps d t (decSeq (σ v = true) (θ v)))
    (hb : ∀ v ∈ C.vars, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d) :
    Realizes (decSeqSubst.gen (fun v => σ v = true) θ C ς) hyps d
      (N * t + 200 * N ^ 6 * (M + 1)) (decSeq (C.eval σ = true) (C.subst θ)) := by
  have key := Realizes.decSeq_subst (fun v => σ v = true) θ C hθ hb hC hd
  have e : (fun v => decide (σ v = true)) = σ := funext fun _ => Bool.decide_eq_true
  rwa [e] at key

/-- `Derives.decSeq_subst_on`: the generator of `Derives.decSeq_subst`. -/
theorem Realizes.decSeq_subst_on [DecidableEq U] [DecidableEq V] {ς : U → Derivation V}
    (R : U → Prop) (τ : U → Prop) [DecidablePred τ]
    (θ : U → Formula V) (C : Formula U) {A : Formula V} {p : Prop} [Decidable p]
    {M e N k : ℕ}
    (hA : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ v) → C.subst θ₀ = A)
    (hθ : ∀ v, R v → Realizes (ς v) hyps d t (decSeq (τ v) (θ v)))
    (hb : ∀ v, R v → (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d)
    (hp : C.eval (fun v => decide (τ v)) = true ↔ p) :
    Realizes (decSeqSubst.gen τ θ C ς) hyps d (N * t + 200 * N ^ 6 * (M + 1)) (decSeq p A) := by
  have hR : ∀ v ∈ C.vars, R v := fun v hv => mem_of_mem_vars_of_subst_eq hA hv
  have key := Realizes.decSeq_subst τ θ C (fun v hv => hθ v (hR v hv))
    (fun v hv => hb v (hR v hv)) hC hd
  rw [hA θ fun _ _ => rfl] at key
  exact key.decSeq_congr hp

/-- `DerivesEach.decSeq_subst_map`: the generator of `Derives.decSeq_subst` for each formula. -/
theorem RealizesEach.decSeq_subst_map [DecidableEq U] [DecidableEq V]
    {ς : Formula U → U → Derivation V} (τ : U → Prop) [DecidablePred τ] (θ : U → Formula V)
    (Cs : List (Formula U)) {M e N k : ℕ}
    (hθ : ∀ C ∈ Cs, ∀ v ∈ C.vars, Realizes (ς C v) hyps d t (decSeq (τ v) (θ v)))
    (hb : ∀ C ∈ Cs, ∀ v ∈ C.vars, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : ∀ C ∈ Cs, C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d) :
    RealizesEach (Cs.map fun C => decSeqSubst.gen τ θ C (ς C)) hyps d
      (N * t + 200 * N ^ 6 * (M + 1))
      (Cs.map fun C => decSeq (C.eval (fun v => decide (τ v)) = true) (C.subst θ)) :=
  realizesEach_map Cs fun C hCs => Realizes.decSeq_subst τ θ C (hθ C hCs) (hb C hCs) (hC C hCs) hd

/-- `DerivesEach.iffSeqs_subst_of_eval_eq`: both instances are decided, then
`iffSeqsOfDecSeq.gen`. -/
theorem RealizesEach.iffSeqs_subst_of_eval_eq [DecidableEq U] [DecidableEq V]
    {ς : U → Derivation V} (τ : U → Prop) [DecidablePred τ]
    (θ : U → Formula V) (C C' : Formula U) {M e N k : ℕ}
    (hθ : ∀ v, v ∈ C.vars ∨ v ∈ C'.vars → Realizes (ς v) hyps d t (decSeq (τ v) (θ v)))
    (hb : ∀ v, v ∈ C.vars ∨ v ∈ C'.vars → (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hC' : C'.size ≤ N ∧ C'.depth ≤ k)
    (hd : e + max k 1 ≤ d)
    (heq : C.eval (fun v => decide (τ v)) = C'.eval (fun v => decide (τ v))) :
    RealizesEach (iffSeqsOfDecSeq.gen (C.eval (fun v => decide (τ v)) = true) (C.subst θ)
        (C'.subst θ) (decSeqSubst.gen τ θ C ς) (decSeqSubst.gen τ θ C' ς)) hyps d
      (2 * (N * t + 200 * N ^ 6 * (M + 1)) + 2 * (2 * (N * (M + 1)) + 1))
      (Formula.iffSeqs (C.subst θ) (C'.subst θ)) := by
  have h₁ := Realizes.decSeq_subst τ θ C (fun v hv => hθ v (Or.inl hv))
    (fun v hv => hb v (Or.inl hv)) hC hd
  have h₂ := Realizes.decSeq_subst τ θ C' (fun v hv => hθ v (Or.inr hv))
    (fun v hv => hb v (Or.inr hv)) hC' hd
  have b₁ : (C.subst θ).size ≤ N * (M + 1) ∧ (C.subst θ).depth ≤ d :=
    ⟨(size_subst_le_of_vars C (fun v hv => (hb v (Or.inl hv)).1.trans (Nat.le_succ M))
        (Nat.succ_pos M)).trans (Nat.mul_le_mul_right _ hC.1),
      (depth_subst_le_of_vars C fun v hv => (hb v (Or.inl hv)).2).trans (by omega)⟩
  have b₂ : (C'.subst θ).size ≤ N * (M + 1) ∧ (C'.subst θ).depth ≤ d :=
    ⟨(size_subst_le_of_vars C' (fun v hv => (hb v (Or.inr hv)).1.trans (Nat.le_succ M))
        (Nat.succ_pos M)).trans (Nat.mul_le_mul_right _ hC'.1),
      (depth_subst_le_of_vars C' fun v hv => (hb v (Or.inr hv)).2).trans (by omega)⟩
  exact (RealizesEach.iffSeqs_of_decSeq h₁ h₂ (by rw [heq]) b₁ b₂).mono_bounds le_rfl
    (by omega)

/-! ### The state of a list with a known count -/

/-- The first generator of `Derives.count_of_exact`: conjunction elimination and a cut. -/
def countOfExact.gen₁ (v : ℕ) (As : List (Formula V)) (π : Derivation V) : Derivation V :=
  cutAppendLe.gen (Formula.exact v As) [] [] [] [thr v As] π
    (andElimLe.gen (thr v As) [thr v As, neg (thr (v + 1) As)])

/-- The second generator of `Derives.count_of_exact`: conjunction elimination, a cut and the
inversion of the negation. -/
def countOfExact.gen₂ (v : ℕ) (As : List (Formula V)) (π : Derivation V) : Derivation V :=
  negRInv.gen (thr (v + 1) As) [] []
    (cutAppendLe.gen (Formula.exact v As) [] [] [] [neg (thr (v + 1) As)] π
      (andElimLe.gen (neg (thr (v + 1) As)) [thr v As, neg (thr (v + 1) As)]))

/-- `Derives.count_of_exact`: a conjunction of two realized judgements. -/
theorem Realizes.count_of_exact {As : List (Formula V)} {v L : ℕ}
    (h : Realizes π hyps d s ([] ⟹ [Formula.exact v As])) (hL : sizeList As ≤ L) :
    Realizes (countOfExact.gen₁ v As π) hyps d (4 * (s + 6 * (2 * L + 4)) + 9 * L + 17)
        ([] ⟹ [thr v As]) ∧
      Realizes (countOfExact.gen₂ v As π) hyps d (4 * (s + 6 * (2 * L + 4)) + 9 * L + 17)
        ([thr (v + 1) As] ⟹ []) := by
  have hdp := h.depth_le
  have hN : (Formula.and [thr v As, neg (thr (v + 1) As)]).size ≤ 2 * L + 4 := by seq_arith
  have hdp' : (Formula.and [thr v As, neg (thr (v + 1) As)]).depth ≤ d := by
    unfold Formula.exact at hdp
    seq_arith
  have e₁ : Realizes (andElimLe.gen (thr v As) [thr v As, neg (thr (v + 1) As)]) hyps d
      (6 * (2 * L + 4)) ([Formula.exact v As] ⟹ [thr v As]) :=
    Realizes.and_elim_le (by simp) hdp' hN
  have e₂ : Realizes (andElimLe.gen (neg (thr (v + 1) As)) [thr v As, neg (thr (v + 1) As)])
      hyps d (6 * (2 * L + 4)) ([Formula.exact v As] ⟹ [neg (thr (v + 1) As)]) :=
    Realizes.and_elim_le (by simp) hdp' hN
  have c₁ := h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr v As]) e₁
  have c₂ := (h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
    (Δ₂ := [neg (thr (v + 1) As)]) e₂).negR_inv
  exact ⟨c₁.mono_bounds le_rfl (by omega), c₂.mono_bounds le_rfl (by seq_arith)⟩

/-- The generator of `Derives.decSeq_thr_of_count`: one cut with the monotonicity of the
threshold, on the side given by `u ≤ v`. -/
def decSeqThrOfCount.gen [DecidableEq V] (As : List (Formula V)) (v u : ℕ)
    (π₁ π₂ : Derivation V) : Derivation V :=
  if u ≤ v then cutAppendLe.gen (thr v As) [] [] [] [thr u As] π₁ (thrMono.gen As u v)
  else cutAppendLe.gen (thr (v + 1) As) [thr u As] [] [] [] (thrMono.gen As (v + 1) u) π₂

/-- `Derives.decSeq_thr_of_count`. -/
theorem Realizes.decSeq_thr_of_count [DecidableEq V] {As : List (Formula V)} {v L : ℕ}
    (h₁ : Realizes π₁ hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Realizes π₂ hyps d s₂ ([thr (v + 1) As] ⟹ [])) (hL : sizeList As ≤ L) (u : ℕ) :
    Realizes (decSeqThrOfCount.gen As v u π₁ π₂) hyps d (4 * (s₁ + s₂ + 63 * (L + 1) ^ 4))
      (decSeq (u ≤ v) (thr u As)) := by
  have hdp : depthList As + 1 ≤ d := by
    have := h₁.depth_le
    seq_arith
  have hmono : ∀ {i j : ℕ}, i ≤ j →
      Realizes (thrMono.gen As i j) hyps d (63 * (L + 1) ^ 4) ([thr j As] ⟹ [thr i As]) :=
    fun h => (Realizes.thr_mono As h).mono_bounds hdp
      (Nat.mul_le_mul_left 63 (Nat.pow_le_pow_left (by omega) 4))
  by_cases hu : u ≤ v
  · rw [decSeqThrOfCount.gen, ite_eq_left hu]
    exact Realizes.decSeq_of_pos hu
      ((h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr u As])
        (hmono hu)).mono_bounds le_rfl (by omega))
  · rw [decSeqThrOfCount.gen, ite_eq_right hu]
    exact Realizes.decSeq_of_neg hu
      (((hmono (i := v + 1) (j := u) (by omega)).cut_append_le (Γ₁ := [thr u As]) (Δ₁ := [])
        (Γ₂ := []) (Δ₂ := []) h₂).mono_bounds le_rfl (by omega))

/-- `Derives.decSeq_subst_count`: `Realizes.decSeq_subst` with the thresholds decided by
`decSeqThrOfCount.gen`. -/
theorem Realizes.decSeq_subst_count [DecidableEq V] (As : List (Formula V)) (C : Formula ℕ)
    {v L e N k : ℕ}
    (h₁ : Realizes π₁ hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Realizes π₂ hyps d s₂ ([thr (v + 1) As] ⟹ [])) (hL : sizeList As ≤ L)
    (he : depthList As + 1 ≤ e) (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + max k 1 ≤ d) :
    Realizes (decSeqSubst.gen (fun u => u ≤ v) (fun u => thr u As) C
        (fun u => decSeqThrOfCount.gen As v u π₁ π₂)) hyps d
      (N * (4 * (s₁ + s₂ + 63 * (L + 1) ^ 4)) + 200 * N ^ 6 * (L + 1 + 1))
      (decSeq (C.eval (fun u => decide (u ≤ v)) = true) (C.subst fun u => thr u As)) :=
  Realizes.decSeq_subst (fun u => u ≤ v) (fun u => thr u As) C
    (fun u _ => Realizes.decSeq_thr_of_count h₁ h₂ hL u)
    (fun u _ => ⟨by seq_arith, by seq_arith⟩) hC hd

/-- The realizers of the members `(E a, decide (π a))` of the list of
`Derives.count_thr_append`, found by a search for the first index with that member. -/
def countThrRangeDecSeq.fam [DecidableEq V] (E : ℕ → Formula V) (π : ℕ → Prop)
    [DecidablePred π] (m : ℕ) (σ : ℕ → Derivation V) (P : Formula V × Bool) : Derivation V :=
  match (List.range m).find? (fun a => decide ((E a, decide (π a)) = P)) with
  | some a => σ a
  | none => []

/-- The member found by `countThrRangeDecSeq.fam`. -/
theorem countThrRangeDecSeq.fam_spec [DecidableEq V] (E : ℕ → Formula V) (π : ℕ → Prop)
    [DecidablePred π] (m : ℕ) (σ : ℕ → Derivation V) {a : ℕ} (ha : a < m) :
    ∃ a' < m, (E a', decide (π a')) = (E a, decide (π a)) ∧
      countThrRangeDecSeq.fam E π m σ (E a, decide (π a)) = σ a' := by
  unfold countThrRangeDecSeq.fam
  cases hf : (List.range m).find? (fun a' => decide ((E a', decide (π a')) = (E a, decide (π a))))
    with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf a (List.mem_range.2 ha))
  | some a' =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    exact ⟨a', List.mem_range.1 h2, of_decide_eq_true h1, rfl⟩

/-- Pack of `Derives.count_thr_range_decSeq` (a pair of derivations). -/
def countThrRangeDecSeq.pack [DecidableEq V] (E : ℕ → Formula V) (π : ℕ → Prop)
    [DecidablePred π] (m : ℕ) (As : List (Formula V)) (v : ℕ) (σ : ℕ → Derivation V)
    (π₁ π₂ : Derivation V) :
    {ρ : Derivation V × Derivation V // ∀ {hyps : Set (Sequent V)} {d t s₁ s₂ S : ℕ},
      (∀ a < m, Realizes (σ a) hyps d t (decSeq (π a) (E a))) →
      Realizes π₁ hyps d s₁ ([] ⟹ [thr v As]) →
      Realizes π₂ hyps d s₂ ([thr (v + 1) As] ⟹ []) →
      depthList ((List.range m).map E ++ As) + 1 ≤ d →
      sizeList ((List.range m).map E ++ As) ≤ S →
      Realizes ρ.1 hyps d (s₁ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
          ([] ⟹ [thr (v + (List.range m).countP fun a => decide (π a))
            ((List.range m).map E ++ As)]) ∧
        Realizes ρ.2 hyps d (s₂ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
          ([thr (v + ((List.range m).countP fun a => decide (π a)) + 1)
            ((List.range m).map E ++ As)] ⟹ [])} :=
  ⟨count_thr_append.gen (countThrRangeDecSeq.fam E π m σ) As v π₁ π₂
      ((List.range m).map fun a => (E a, decide (π a))),
    fun {_ _ t _ _ S} hE h₁ h₂ hd hS => by
  have e₁ : ((List.range m).map fun a => (E a, decide (π a))).map Prod.fst =
      (List.range m).map E := by
    rw [List.map_map]
    rfl
  have e₂ : ((List.range m).map fun a => (E a, decide (π a))).countP (·.2) =
      (List.range m).countP fun a => decide (π a) := by
    rw [List.countP_map]
    rfl
  have key := Realizes.count_thr_append (σ := countThrRangeDecSeq.fam E π m σ)
    ((List.range m).map fun a => (E a, decide (π a))) As (v := v) (t := t) (S := S)
    (fun P hP => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hP
      obtain ⟨a', ha', heq, hσ⟩ := countThrRangeDecSeq.fam_spec E π m σ (List.mem_range.1 ha)
      rw [hσ, ← heq]
      exact (hE a' ha').decSeq_congr (by simp))
    h₁ h₂ (by rwa [e₁]) (by rwa [e₁])
  rw [e₁, e₂, List.length_map, List.length_range] at key
  exact key⟩

/-- The first generator of `Derives.count_thr_range_decSeq`. -/
def countThrRangeDecSeq.gen₁ [DecidableEq V] (E : ℕ → Formula V) (π : ℕ → Prop)
    [DecidablePred π] (m : ℕ) (As : List (Formula V)) (v : ℕ) (σ : ℕ → Derivation V)
    (π₁ π₂ : Derivation V) : Derivation V :=
  (countThrRangeDecSeq.pack E π m As v σ π₁ π₂).1.1

/-- The second generator of `Derives.count_thr_range_decSeq`. -/
def countThrRangeDecSeq.gen₂ [DecidableEq V] (E : ℕ → Formula V) (π : ℕ → Prop)
    [DecidablePred π] (m : ℕ) (As : List (Formula V)) (v : ℕ) (σ : ℕ → Derivation V)
    (π₁ π₂ : Derivation V) : Derivation V :=
  (countThrRangeDecSeq.pack E π m As v σ π₁ π₂).1.2

/-- `Derives.count_thr_range_decSeq`: a conjunction of two realized judgements. -/
theorem Realizes.count_thr_range_decSeq [DecidableEq V] {σ : ℕ → Derivation V}
    (E : ℕ → Formula V) (π : ℕ → Prop) [DecidablePred π]
    (m : ℕ) (As : List (Formula V)) {v S : ℕ}
    (hE : ∀ a < m, Realizes (σ a) hyps d t (decSeq (π a) (E a)))
    (h₁ : Realizes π₁ hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Realizes π₂ hyps d s₂ ([thr (v + 1) As] ⟹ []))
    (hd : depthList ((List.range m).map E ++ As) + 1 ≤ d)
    (hS : sizeList ((List.range m).map E ++ As) ≤ S) :
    Realizes (countThrRangeDecSeq.gen₁ E π m As v σ π₁ π₂) hyps d
        (s₁ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (v + (List.range m).countP fun a => decide (π a))
          ((List.range m).map E ++ As)]) ∧
      Realizes (countThrRangeDecSeq.gen₂ E π m As v σ π₁ π₂) hyps d
        (s₂ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (v + ((List.range m).countP fun a => decide (π a)) + 1)
          ((List.range m).map E ++ As)] ⟹ []) :=
  (countThrRangeDecSeq.pack E π m As v σ π₁ π₂).2 hE h₁ h₂ hd hS

/-- Pack of `Derives.count_thr_replicate_decSeq` (a pair of derivations). -/
def countThrReplicateDecSeq.pack [DecidableEq V] (F : Formula V) (p : Prop) [Decidable p]
    (c : ℕ) (As : List (Formula V)) (v : ℕ) (σ π₁ π₂ : Derivation V) :
    {ρ : Derivation V × Derivation V // ∀ {hyps : Set (Sequent V)} {d t s₁ s₂ S : ℕ},
      Realizes σ hyps d t (decSeq p F) →
      Realizes π₁ hyps d s₁ ([] ⟹ [thr v As]) →
      Realizes π₂ hyps d s₂ ([thr (v + 1) As] ⟹ []) →
      depthList (List.replicate c F ++ As) + 1 ≤ d →
      sizeList (List.replicate c F ++ As) ≤ S →
      Realizes ρ.1 hyps d (s₁ + c * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
          ([] ⟹ [thr (v + if p then c else 0) (List.replicate c F ++ As)]) ∧
        Realizes ρ.2 hyps d (s₂ + c * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
          ([thr (v + (if p then c else 0) + 1) (List.replicate c F ++ As)] ⟹ [])} :=
  ⟨count_thr_append.gen (fun _ => σ) As v π₁ π₂ (List.replicate c (F, decide p)),
    fun {_ _ t _ _ S} hF h₁ h₂ hd hS => by
  have e₁ : (List.replicate c (F, decide p)).map Prod.fst = List.replicate c F :=
    List.map_replicate
  have e₂ : (List.replicate c (F, decide p)).countP (·.2) = if p then c else 0 := by
    rw [List.countP_replicate]
    simp
  have key := Realizes.count_thr_append (σ := fun _ => σ) (List.replicate c (F, decide p)) As
    (v := v) (t := t) (S := S)
    (fun q hq => by
      rw [List.eq_of_mem_replicate hq]
      exact hF.decSeq_congr (by simp))
    h₁ h₂ (by rwa [e₁]) (by rwa [e₁])
  rw [e₁, e₂, List.length_replicate] at key
  exact key⟩

/-- The first generator of `Derives.count_thr_replicate_decSeq`. -/
def countThrReplicateDecSeq.gen₁ [DecidableEq V] (F : Formula V) (p : Prop) [Decidable p]
    (c : ℕ) (As : List (Formula V)) (v : ℕ) (σ π₁ π₂ : Derivation V) : Derivation V :=
  (countThrReplicateDecSeq.pack F p c As v σ π₁ π₂).1.1

/-- The second generator of `Derives.count_thr_replicate_decSeq`. -/
def countThrReplicateDecSeq.gen₂ [DecidableEq V] (F : Formula V) (p : Prop) [Decidable p]
    (c : ℕ) (As : List (Formula V)) (v : ℕ) (σ π₁ π₂ : Derivation V) : Derivation V :=
  (countThrReplicateDecSeq.pack F p c As v σ π₁ π₂).1.2

/-- `Derives.count_thr_replicate_decSeq`: a conjunction of two realized judgements. -/
theorem Realizes.count_thr_replicate_decSeq [DecidableEq V] {σ : Derivation V} (F : Formula V)
    {p : Prop} {_ : Decidable p} (c : ℕ)
    (As : List (Formula V)) {v S : ℕ} (hF : Realizes σ hyps d t (decSeq p F))
    (h₁ : Realizes π₁ hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Realizes π₂ hyps d s₂ ([thr (v + 1) As] ⟹ []))
    (hd : depthList (List.replicate c F ++ As) + 1 ≤ d)
    (hS : sizeList (List.replicate c F ++ As) ≤ S) :
    Realizes (countThrReplicateDecSeq.gen₁ F p c As v σ π₁ π₂) hyps d
        (s₁ + c * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (v + if p then c else 0) (List.replicate c F ++ As)]) ∧
      Realizes (countThrReplicateDecSeq.gen₂ F p c As v σ π₁ π₂) hyps d
        (s₂ + c * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (v + (if p then c else 0) + 1) (List.replicate c F ++ As)] ⟹ []) :=
  (countThrReplicateDecSeq.pack F p c As v σ π₁ π₂).2 hF h₁ h₂ hd hS

/-! ### Indicator families -/

section OneHot

variable {ρ ρ' : ℕ → Formula V} {k : ℕ} {Ps : List (Sequent V)}

/-- The generator of `DerivesEach.oneHotSeqs_intro`: the cover, then the exclusions in the order
of `oneHotSeqs`. -/
def oneHotSeqsIntro.gen (k : ℕ) (π₀ : Derivation V) (σ : ℕ → ℕ → Derivation V) :
    List (Derivation V) :=
  π₀ :: (List.range k).flatMap fun i => (List.range i).map (σ i)

/-- `DerivesEach.oneHotSeqs_intro`. -/
theorem RealizesEach.oneHotSeqs_intro {π₀ : Derivation V} {σ : ℕ → ℕ → Derivation V}
    (hcover : Realizes π₀ hyps d s₁ ([] ⟹ (List.range k).map ρ))
    (hexcl : ∀ i < k, ∀ j < i, Realizes (σ i j) hyps d s₂ ([ρ j, ρ i] ⟹ [])) :
    RealizesEach (oneHotSeqsIntro.gen k π₀ σ) hyps d (s₁ + s₂) (oneHotSeqs ρ k) := by
  refine List.Forall₂.cons (hcover.mono_bounds le_rfl (Nat.le_add_right _ _)) ?_
  refine realizesEach_flatMap _ fun i hi => realizesEach_map _ fun j hj => ?_
  exact (hexcl i (List.mem_range.1 hi) j (List.mem_range.1 hj)).mono_bounds le_rfl
    (Nat.le_add_left _ _)

/-- `DerivesEach.oneHot_cover`: the first realizer. -/
theorem RealizesEach.oneHot_cover (h : RealizesEach πs hyps d s (oneHotSeqs ρ k)) :
    Realizes (πs.headD []) hyps d s ([] ⟹ (List.range k).map ρ) :=
  h.head

/-- `DerivesEach.oneHot_excl`: the realizer of the exclusion, found by the equality test. -/
theorem RealizesEach.oneHot_excl [DecidableEq V] (h : RealizesEach πs hyps d s (oneHotSeqs ρ k))
    {i j : ℕ} (hj : j < i) (hi : i < k) :
    Realizes (lookupGen (oneHotSeqs ρ k) πs ([ρ j, ρ i] ⟹ [])) hyps d s ([ρ j, ρ i] ⟹ []) :=
  h.realizes_lookup (mem_oneHotSeqs.2 (Or.inr ⟨i, hi, j, hj, rfl⟩))

/-- The generator of `DerivesEach.oneHot_excl_ne`: the exclusion, exchanged by a weakening if
`j < i`. -/
def oneHotExclNe.gen [DecidableEq V] (ρ : ℕ → Formula V) (k : ℕ) (πs : List (Derivation V))
    (i j : ℕ) : Derivation V :=
  if i < j then lookupGen (oneHotSeqs ρ k) πs ([ρ i, ρ j] ⟹ [])
  else weakenLe.gen [ρ j, ρ i] [] [ρ i, ρ j] [] (lookupGen (oneHotSeqs ρ k) πs ([ρ j, ρ i] ⟹ []))

/-- `DerivesEach.oneHot_excl_ne`. -/
theorem RealizesEach.oneHot_excl_ne [DecidableEq V]
    (h : RealizesEach πs hyps d s (oneHotSeqs ρ k)) {i j : ℕ} (hij : i ≠ j) (hi : i < k)
    (hj : j < k) : Realizes (oneHotExclNe.gen ρ k πs i j) hyps d (2 * s) ([ρ i, ρ j] ⟹ []) := by
  by_cases hlt : i < j
  · rw [oneHotExclNe.gen, ite_eq_left hlt]
    exact (h.oneHot_excl hlt hj).mono_bounds le_rfl (by omega)
  · rw [oneHotExclNe.gen, ite_eq_right hlt]
    have hgt : j < i := by omega
    have h0 := h.oneHot_excl hgt hi
    have hdp := h0.depth_le
    have hsz := h0.size_le
    exact (h0.weaken_le (Γ' := [ρ i, ρ j]) (Δ' := []) (by simp) (List.Subset.refl _)
      (by seq_arith) (L := s) (by seq_arith)).mono_bounds le_rfl (by omega)

/-- The generator of `DerivesEach.oneHot_refute`: one cut with an exclusion. -/
def oneHotRefute.gen [DecidableEq V] (ρ : ℕ → Formula V) (k : ℕ) (πs : List (Derivation V))
    (b r : ℕ) (π : Derivation V) : Derivation V :=
  cutAppendLe.gen (ρ b) [] [ρ r] [] [] π (oneHotExclNe.gen ρ k πs b r)

/-- `DerivesEach.oneHot_refute`. -/
theorem RealizesEach.oneHot_refute [DecidableEq V] (h : RealizesEach πs hyps d s (oneHotSeqs ρ k))
    {b r : ℕ} (hb : Realizes π hyps d t ([] ⟹ [ρ b])) (hbk : b < k) (hrk : r < k)
    (hne : r ≠ b) :
    Realizes (oneHotRefute.gen ρ k πs b r π) hyps d (4 * (t + 2 * s)) ([ρ r] ⟹ []) :=
  hb.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [ρ r]) (Δ₂ := [])
    (h.oneHot_excl_ne (Ne.symm hne) hbk hrk)

/-- The generator of `DerivesEach.oneHot_decSeq`: the case itself for `r = b`, a refutation
otherwise. -/
def oneHotDecSeq.gen [DecidableEq V] (ρ : ℕ → Formula V) (k : ℕ) (πs : List (Derivation V))
    (b r : ℕ) (π : Derivation V) : Derivation V :=
  if r = b then π else oneHotRefute.gen ρ k πs b r π

/-- `DerivesEach.oneHot_decSeq`. -/
theorem RealizesEach.oneHot_decSeq [DecidableEq V] (h : RealizesEach πs hyps d s (oneHotSeqs ρ k))
    {b : ℕ} (hb : Realizes π hyps d t ([] ⟹ [ρ b])) (hbk : b < k) {r : ℕ} (hrk : r < k) :
    Realizes (oneHotDecSeq.gen ρ k πs b r π) hyps d (4 * (t + 2 * s)) (decSeq (r = b) (ρ r)) := by
  by_cases hr : r = b
  · rw [oneHotDecSeq.gen, ite_eq_left hr]
    subst hr
    exact Realizes.decSeq_of_pos rfl (hb.mono_bounds le_rfl (by omega))
  · rw [oneHotDecSeq.gen, ite_eq_right hr]
    exact Realizes.decSeq_of_neg hr (h.oneHot_refute hb hbk hrk hr)

/-- `DerivesEach.oneHotSeqs_of_hyps`: one line per sequent. -/
theorem RealizesEach.oneHotSeqs_of_hyps {m M e : ℕ} (hmem : ∀ P ∈ oneHotSeqs ρ k, P ∈ hyps)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hm : k ≤ m) :
    RealizesEach ((oneHotSeqs ρ k).map hypLe.gen) hyps e ((m + 2) * M + 1) (oneHotSeqs ρ k) :=
  RealizesEach.of_hyps hmem (fun P hP => (oneHotSeqs_bdd hρ hm P hP).2)
    fun P hP => (oneHotSeqs_bdd hρ hm P hP).1

/-- The generator of `DerivesEach.oneHotSeqs_of_decSeq`: the case `⟹ ρ b` weakened to the
cover, and each exclusion weakened from the refutation of one of its members. -/
def oneHotSeqsOfDecSeq.gen (ρ : ℕ → Formula V) (k b : ℕ) (σ : ℕ → Derivation V) :
    List (Derivation V) :=
  weakenLe.gen [] [ρ b] [] ((List.range k).map ρ) (σ b) ::
    (List.range k).flatMap fun i => (List.range i).map fun j =>
      if j = b then weakenLe.gen [ρ i] [] [ρ j, ρ i] [] (σ i)
      else weakenLe.gen [ρ j] [] [ρ j, ρ i] [] (σ j)

/-- `DerivesEach.oneHotSeqs_of_decSeq`. -/
theorem RealizesEach.oneHotSeqs_of_decSeq {σ : ℕ → Derivation V} {b m M : ℕ}
    (hst : ∀ r < k, Realizes (σ r) hyps d t (decSeq (r = b) (ρ r))) (hbk : b < k)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ d) (hm : k ≤ m) :
    RealizesEach (oneHotSeqsOfDecSeq.gen ρ k b σ) hyps d (t + ((m + 2) * M + 1))
      (oneHotSeqs ρ k) := by
  have hbd := oneHotSeqs_bdd hρ hm
  refine List.Forall₂.cons ?_
    (realizesEach_flatMap _ fun i hi => realizesEach_map _ fun j hj => ?_)
  · have h0 := hbd _ (mem_oneHotSeqs.2 (Or.inl rfl))
    exact ((hst b hbk).of_decSeq_pos rfl).weaken_le (List.nil_subset _)
      (by
        intro A hA
        rw [List.mem_singleton.1 hA]
        exact List.mem_map_of_mem (List.mem_range.2 hbk)) h0.2 h0.1
  · have hi' := List.mem_range.1 hi
    have hj' := List.mem_range.1 hj
    have h0 := hbd _ (mem_oneHotSeqs.2 (Or.inr ⟨i, hi', j, hj', rfl⟩))
    by_cases hjb : j = b
    · rw [ite_eq_left hjb]
      exact ((hst i hi').of_decSeq_neg (by omega)).weaken_le (by simp) (List.Subset.refl _)
        h0.2 h0.1
    · rw [ite_eq_right hjb]
      exact ((hst j (hj'.trans hi')).of_decSeq_neg hjb).weaken_le (by simp)
        (List.Subset.refl _) h0.2 h0.1

/-- `DerivesEach.by_cases_oneHot`: `RealizesEach.by_cases_range` with the cover of the family.
The hypotheses are given by a list (`ListHyps`, as for the case distinctions of
`Pilot/ByCases.lean`). -/
theorem RealizesEach.by_cases_oneHot [DecidableEq V] {hs : List (Sequent V)} [ListHyps hyps hs]
    {σ : ℕ → List (Derivation V)} (ρ : ℕ → Formula V) {m M s₀ : ℕ}
    (hone : RealizesEach πs hyps d s₀ (oneHotSeqs ρ k))
    (hcase : ∀ b < k, RealizesEach (σ b) (insert ([] ⟹ [ρ b]) hyps) d t Ps)
    (hk : 0 < k) (hm : k ≤ m) (hM : ∀ r < k, (ρ r).size ≤ M) :
    RealizesEach (byCasesIdxEach.gen (List.range k) ρ hs σ (πs.headD [])) hyps d
      (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps :=
  RealizesEach.by_cases_range ρ hone.oneHot_cover hcase hk hm hM

/-- The generator of `DerivesEach.oneHot_case_decSeq`: `oneHotDecSeq.gen` with the case as a
hypothesis. -/
def oneHotCaseDecSeq.gen [DecidableEq V] (ρ : ℕ → Formula V) (k : ℕ) (πs : List (Derivation V))
    (b r : ℕ) : Derivation V :=
  oneHotDecSeq.gen ρ k πs b r (hypLe.gen ([] ⟹ [ρ b]))

/-- `DerivesEach.oneHot_case_decSeq`. -/
theorem RealizesEach.oneHot_case_decSeq [DecidableEq V] {M s₀ : ℕ}
    (hone : RealizesEach πs hyps d s₀ (oneHotSeqs ρ k)) (hM : ∀ r < k, (ρ r).size ≤ M) {b : ℕ}
    (hbk : b < k) {r : ℕ} (hrk : r < k) :
    Realizes (oneHotCaseDecSeq.gen ρ k πs b r) (insert ([] ⟹ [ρ b]) hyps) d
      (4 * (M + 1 + 2 * s₀)) (decSeq (r = b) (ρ r)) := by
  have hdp : (ρ b).depth ≤ d := by
    have h1 := hone.oneHot_cover.depth_le
    have h2 := depth_le_depthList (List.mem_map_of_mem (f := ρ) (List.mem_range.2 hbk))
    seq_arith
  have hb : Realizes (hypLe.gen ([] ⟹ [ρ b])) (insert ([] ⟹ [ρ b]) hyps) d (M + 1)
      ([] ⟹ [ρ b]) :=
    Realizes.hyp_le (Set.mem_insert _ _) (by seq_arith)
      (by
        have := hM b hbk
        seq_arith)
  exact (hone.mono_hyps (Set.subset_insert _ _)).oneHot_decSeq hb hbk hrk

/-- `DerivesEach.by_cases_oneHot_decSeq`: the case `b` receives the realizers
`oneHotCaseDecSeq.gen ρ k πs b r` of the decided state. -/
theorem RealizesEach.by_cases_oneHot_decSeq [DecidableEq V] {hs : List (Sequent V)}
    [ListHyps hyps hs] {σ : ℕ → List (Derivation V)} (ρ : ℕ → Formula V) {m M s₀ : ℕ}
    (hone : RealizesEach πs hyps d s₀ (oneHotSeqs ρ k)) (hM : ∀ r < k, (ρ r).size ≤ M)
    (hk : 0 < k) (hm : k ≤ m)
    (hcase : ∀ b < k,
      (∀ r < k, Realizes (oneHotCaseDecSeq.gen ρ k πs b r) (insert ([] ⟹ [ρ b]) hyps) d
        (4 * (M + 1 + 2 * s₀)) (decSeq (r = b) (ρ r))) →
      RealizesEach (σ b) (insert ([] ⟹ [ρ b]) hyps) d t Ps) :
    RealizesEach (byCasesIdxEach.gen (List.range k) ρ hs σ (πs.headD [])) hyps d
      (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps :=
  RealizesEach.by_cases_oneHot ρ hone
    (fun b hb => hcase b hb fun _ hr => hone.oneHot_case_decSeq hM hb hr) hk hm hM

/-- `DerivesEach.by_cases_oneHot₂`: `RealizesEach.by_cases_range₂` with the two covers. -/
theorem RealizesEach.by_cases_oneHot₂ [DecidableEq V] {hs : List (Sequent V)} [ListHyps hyps hs]
    {σ : ℕ → ℕ → List (Derivation V)} (ρ ρ' : ℕ → Formula V) {k₁ k₂ m₁ m₂ M : ℕ}
    (h₁ : RealizesEach πs₁ hyps d s₁ (oneHotSeqs ρ k₁))
    (h₂ : RealizesEach πs₂ hyps d s₂ (oneHotSeqs ρ' k₂))
    (hcase : ∀ a < k₁, ∀ b < k₂,
      RealizesEach (σ a b) (insert ([] ⟹ [ρ' b]) (insert ([] ⟹ [ρ a]) hyps)) d t Ps)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : k₁ ≤ m₁) (hm₂ : k₂ ≤ m₂)
    (hρ : ∀ r < k₁, (ρ r).size ≤ M) (hρ' : ∀ r < k₂, (ρ' r).size ≤ M) :
    RealizesEach (byCasesRange₂.gen ρ ρ' k₁ k₂ hs σ (πs₁.headD []) (πs₂.headD [])) hyps d
      (s₁ + (m₁ + 1) *
        ((s₂ + (m₂ + 1) * (t * (3 * M + 9) + 6 * (m₂ * M))) * (3 * M + 9) + 6 * (m₁ * M))) Ps :=
  RealizesEach.by_cases_range₂ ρ ρ' h₁.oneHot_cover h₂.oneHot_cover hcase hk₁ hk₂ hm₁ hm₂ hρ hρ'

/-- `DerivesEach.by_cases_oneHot₂_decSeq`: the case `(a, b)` receives the realizers of the two
decided states. -/
theorem RealizesEach.by_cases_oneHot₂_decSeq [DecidableEq V] {hs : List (Sequent V)}
    [ListHyps hyps hs] {σ : ℕ → ℕ → List (Derivation V)} (ρ ρ' : ℕ → Formula V)
    {k₁ k₂ m₁ m₂ M : ℕ}
    (h₁ : RealizesEach πs₁ hyps d s₁ (oneHotSeqs ρ k₁))
    (h₂ : RealizesEach πs₂ hyps d s₂ (oneHotSeqs ρ' k₂))
    (hρ : ∀ r < k₁, (ρ r).size ≤ M) (hρ' : ∀ r < k₂, (ρ' r).size ≤ M)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : k₁ ≤ m₁) (hm₂ : k₂ ≤ m₂)
    (hcase : ∀ a < k₁, ∀ b < k₂,
      (∀ r < k₁, Realizes (oneHotCaseDecSeq.gen ρ k₁ πs₁ a r)
        (insert ([] ⟹ [ρ' b]) (insert ([] ⟹ [ρ a]) hyps)) d
        (4 * (M + 1 + 2 * s₁)) (decSeq (r = a) (ρ r))) →
      (∀ r < k₂, Realizes (oneHotCaseDecSeq.gen ρ' k₂ πs₂ b r)
        (insert ([] ⟹ [ρ' b]) (insert ([] ⟹ [ρ a]) hyps)) d
        (4 * (M + 1 + 2 * s₂)) (decSeq (r = b) (ρ' r))) →
      RealizesEach (σ a b) (insert ([] ⟹ [ρ' b]) (insert ([] ⟹ [ρ a]) hyps)) d t Ps) :
    RealizesEach (byCasesRange₂.gen ρ ρ' k₁ k₂ hs σ (πs₁.headD []) (πs₂.headD [])) hyps d
      (s₁ + (m₁ + 1) *
        ((s₂ + (m₂ + 1) * (t * (3 * M + 9) + 6 * (m₂ * M))) * (3 * M + 9) + 6 * (m₁ * M))) Ps :=
  RealizesEach.by_cases_oneHot₂ ρ ρ' h₁ h₂
    (fun a ha b hb => hcase a ha b hb
      (fun _ hr => (h₁.oneHot_case_decSeq hρ ha hr).mono_hyps (Set.subset_insert _ _))
      (fun _ hr => (h₂.mono_hyps (Set.subset_insert _ _)).oneHot_case_decSeq hρ' hb hr))
    hk₁ hk₂ hm₁ hm₂ hρ hρ'

/-- `DerivesEach.oneHot_depth_le`, for a realized family (a consumer of the judgement). -/
theorem RealizesEach.oneHot_depth_le (h : RealizesEach πs hyps d s (oneHotSeqs ρ k)) {r : ℕ}
    (hr : r < k) : (ρ r).depth ≤ d :=
  h.derivesEach.oneHot_depth_le hr

end OneHot

/-! ### The tables on an indicator family in a decided case -/

/-- `Derives.decSeq_selSeq`: `Realizes.decSeq_subst_on` for the formal table. -/
theorem Realizes.decSeq_selSeq [DecidableEq V] {σ : ℕ → Derivation V} {ρ : ℕ → Formula V}
    {k b m M e : ℕ} (w : ℕ → ℕ) (i : ℕ)
    (hst : ∀ r < k, Realizes (σ r) hyps d t (decSeq (r = b) (ρ r))) (hbk : b < k)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hm : k ≤ m) (hd : e + 1 ≤ d) :
    Realizes (decSeqSubst.gen (fun r => r = b) ρ (selSeq k w Formula.var i) σ) hyps d
      ((m + 1) * t + 200 * (m + 1) ^ 6 * (M + 1))
      (decSeq ((w b).testBit i = true) (selSeq k w ρ i)) :=
  Realizes.decSeq_subst_on (fun r => r < k) (fun r => r = b) ρ (selSeq k w Formula.var i)
    (fun θ₀ h₀ => (congrFun (selSeq_subst θ₀ k w Formula.var) i).trans
      (selSeq_congr_fam (fun r hr => (subst_var θ₀ r).trans (h₀ r hr)) w i))
    hst hρ
    ⟨(indSize_selSeq_le (M := 1) (fun r _ => by simp) w i).trans (by omega),
      depth_selSeq_le (e := 0) (fun r _ => by simp) w i⟩
    (by omega)
    (by rw [eval_selSeq (σ := fun v => decide (v = b)) (fun r _ => by simp) hbk])

/-- Pack of `DerivesEach.eqSeqs_selSeq_ofNat`. -/
def eqSeqsSelSeqOfNat.pack [DecidableEq V] (ρ : ℕ → Formula V) (k b : ℕ) (w : ℕ → ℕ) (n : ℕ)
    (σ : ℕ → Derivation V) :
    {πs : List (Derivation V) // ∀ {hyps : Set (Sequent V)} {d t m M e : ℕ},
      (∀ r < k, Realizes (σ r) hyps d t (decSeq (r = b) (ρ r))) → b < k →
      (∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) → k ≤ m → e + 1 ≤ d →
      RealizesEach πs hyps d
        (((m + 1) * t + 200 * (m + 1) ^ 6 * (M + 1) + (2 * (m * M + 1) + 1)) +
          (2 + (2 * (m * M + 1) + 1))) (BitSeq.eqSeqs (selSeq k w ρ) (BitSeq.ofNat (w b)) n)} :=
  ⟨_, fun {_ _ _ m M _} hst hbk hρ hm hd => RealizesEach.eqSeqs fun i _ =>
    RealizesEach.count_iff_ofNat (M := m * M + 1) (Realizes.decSeq_selSeq w i hst hbk hρ hm hd)
      ⟨(indSize_selSeq_le (fun r hr => (hρ r hr).1) w i).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right M hm) 1),
        (depth_selSeq_le (fun r hr => (hρ r hr).2) w i).trans hd⟩
      (by omega) (by omega)⟩

/-- The generator of `DerivesEach.eqSeqs_selSeq_ofNat`. -/
def eqSeqsSelSeqOfNat.gen [DecidableEq V] (ρ : ℕ → Formula V) (k b : ℕ) (w : ℕ → ℕ) (n : ℕ)
    (σ : ℕ → Derivation V) : List (Derivation V) :=
  (eqSeqsSelSeqOfNat.pack ρ k b w n σ).1

/-- `DerivesEach.eqSeqs_selSeq_ofNat`. -/
theorem RealizesEach.eqSeqs_selSeq_ofNat [DecidableEq V] {σ : ℕ → Derivation V}
    {ρ : ℕ → Formula V} {k b m M e : ℕ} (w : ℕ → ℕ)
    (n : ℕ) (hst : ∀ r < k, Realizes (σ r) hyps d t (decSeq (r = b) (ρ r))) (hbk : b < k)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hm : k ≤ m) (hd : e + 1 ≤ d) :
    RealizesEach (eqSeqsSelSeqOfNat.gen ρ k b w n σ) hyps d
      (((m + 1) * t + 200 * (m + 1) ^ 6 * (M + 1) + (2 * (m * M + 1) + 1)) +
        (2 + (2 * (m * M + 1) + 1))) (BitSeq.eqSeqs (selSeq k w ρ) (BitSeq.ofNat (w b)) n) :=
  (eqSeqsSelSeqOfNat.pack ρ k b w n σ).2 hst hbk hρ hm hd

/-- `Derives.decSeq_geInd`: `Realizes.decSeq_subst_on` for the formal unary form. -/
theorem Realizes.decSeq_geInd [DecidableEq V] {σ : ℕ → Derivation V} {ρ : ℕ → Formula V}
    {k b m M e : ℕ} (f : ℕ → ℕ) (a : ℕ)
    (hst : ∀ r < k, Realizes (σ r) hyps d t (decSeq (r = b) (ρ r))) (hbk : b < k)
    (hρ : ∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) (hm : k ≤ m) (hd : e + 1 ≤ d) :
    Realizes (decSeqSubst.gen (fun r => r = b) ρ (geInd k f Formula.var a) σ) hyps d
      ((m + 1) * t + 200 * (m + 1) ^ 6 * (M + 1)) (decSeq (a ≤ f b) (geInd k f ρ a)) :=
  Realizes.decSeq_subst_on (fun r => r < k) (fun r => r = b) ρ (geInd k f Formula.var a)
    (fun θ₀ h₀ => (geInd_subst θ₀ k f Formula.var a).trans
      (geInd_congr_fam (fun r hr => (subst_var θ₀ r).trans (h₀ r hr)) f a))
    hst hρ
    ⟨(indSize_geInd_le (M := 1) (fun r _ => by simp) f a).trans (by omega),
      depth_geInd_le (e := 0) (fun r _ => by simp) f a⟩
    (by omega)
    (by rw [eval_geInd (σ := fun v => decide (v = b)) (fun r _ => by simp) hbk,
      decide_eq_true_iff])

/-- `Derives.decSeq_shiftInd`: the realizer of the member that is read. -/
theorem Realizes.decSeq_shiftInd {σ : ℕ → Derivation V} {ρ : ℕ → Formula V} {q b : ℕ} (c : ℕ)
    (hst : ∀ r < q, Realizes (σ r) hyps d t (decSeq (r = b) (ρ r))) (hbq : b < q) {r : ℕ}
    (hr : r < q) :
    Realizes (σ ((r + q - c % q) % q)) hyps d t (decSeq (r = (b + c) % q) (shiftInd q c ρ r)) :=
  (hst _ (Nat.mod_lt _ (by omega))).decSeq_congr (shiftInd_index_iff hr hbq)

/-- The truth assignment of the formal atoms of `mulInd` in a decided case (Boolean, so that
the generator has a computable `DecidablePred` instance). -/
def mulIndAtoms (a₀ b₀ : ℕ) (v : ℕ ⊕ ℕ) : Prop :=
  Sum.elim (fun a => decide (a = a₀)) (fun b => decide (b = b₀)) v = true

instance (a₀ b₀ : ℕ) : DecidablePred (mulIndAtoms a₀ b₀) := fun v => by
  unfold mulIndAtoms
  infer_instance

/-- `Derives.decSeq_mulInd`: `Realizes.decSeq_subst_on` for the formal product over the atoms
`ℕ ⊕ ℕ`. -/
theorem Realizes.decSeq_mulInd [DecidableEq V] {σπ σρ : ℕ → Derivation V} {π ρ : ℕ → Formula V}
    {q a₀ b₀ m M e t₁ t₂ : ℕ} (r : ℕ)
    (hπ : ∀ a < q, Realizes (σπ a) hyps d t₁ (decSeq (a = a₀) (π a)))
    (hρ : ∀ b < q, Realizes (σρ b) hyps d t₂ (decSeq (b = b₀) (ρ b))) (ha : a₀ < q) (hb : b₀ < q)
    (bπ : ∀ a < q, (π a).size ≤ M ∧ (π a).depth ≤ e)
    (bρ : ∀ b < q, (ρ b).size ≤ M ∧ (ρ b).depth ≤ e) (hm : q ≤ m) (hd : e + 2 ≤ d) :
    Realizes (decSeqSubst.gen (mulIndAtoms a₀ b₀) (Sum.elim π ρ)
        (mulInd q (fun a => Formula.var (Sum.inl a)) (fun b => Formula.var (Sum.inr b)) r)
        (Sum.elim σπ σρ)) hyps d
      ((m * (m * 3) + 1) * (t₁ + t₂) + 200 * (m * (m * 3) + 1) ^ 6 * (M + 1))
      (decSeq (a₀ * b₀ % q = r) (mulInd q π ρ r)) := by
  have hsz := size_depth_mulInd_le (V := ℕ ⊕ ℕ) (π := fun a => Formula.var (Sum.inl a))
    (ρ := fun b => Formula.var (Sum.inr b)) (q := q) (M := 1) (e := 0) (fun a _ => by simp)
    (fun b _ => by simp) r
  have hmm : q * (q * (2 * 1 + 1)) ≤ m * (m * 3) :=
    Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hm)
  refine Realizes.decSeq_subst_on (U := ℕ ⊕ ℕ) (fun v => Sum.elim (· < q) (· < q) v)
    (mulIndAtoms a₀ b₀) (Sum.elim π ρ)
    (mulInd q (fun a => Formula.var (Sum.inl a)) (fun b => Formula.var (Sum.inr b)) r)
    (fun θ₀ h₀ => (mulInd_subst θ₀ q _ _ r).trans (mulInd_congr_fam
      (fun a ha => (subst_var θ₀ _).trans (h₀ (Sum.inl a) ha))
      (fun b hb => (subst_var θ₀ _).trans (h₀ (Sum.inr b) hb)) r))
    (M := M) (e := e) (N := m * (m * 3) + 1) (k := 2) ?_ ?_ ⟨hsz.1.trans (by omega), hsz.2⟩
    (by omega) ?_
  · rintro (a | b) hv
    · exact ((hπ a hv).mono_bounds le_rfl (Nat.le_add_right _ _)).decSeq_congr
        (by simp [mulIndAtoms])
    · exact ((hρ b hv).mono_bounds le_rfl (Nat.le_add_left _ _)).decSeq_congr
        (by simp [mulIndAtoms])
  · rintro (a | b) hv
    · exact bπ a hv
    · exact bρ b hv
  · rw [eval_mulInd (a₀ := a₀) (b₀ := b₀)
      (fun a _ => by simp [mulIndAtoms])
      (fun b _ => by simp [mulIndAtoms]) ha hb,
      decide_eq_true_iff]

/-! ### Congruence of a construction in its families and operands -/

/-! #### Formula congruence (`Proof/Congruence.lean`) with generators

The library proof of `DerivesEach.iffSeqs_subst_congr` uses `Derives.subst_congr`, an induction
on the formula through the congruence of the threshold connective (`Derives.thr_congr_map`, a
dag-like family of congruence sequents) and of the negation. Their realizer forms follow; the
substitution theorem is stated with bounds on the variables of the formula only, so that no
total substitution (and no equality test on the atoms) is needed. -/

/-- Pack of `thrCongr_step` (`Proof/Congruence.lean`): one more argument of the threshold. -/
def thrCongrStep.pack [DecidableEq V] (Γ : List (Formula V)) (A B : Formula V)
    (As Bs : List (Formula V)) :
    (i : ℕ) → {ρ : Derivation V // ∀ {H : Set (Sequent V)} {d : ℕ}, (A :: Γ ⟹ [B]) ∈ H →
      (∀ k, k ≤ i → congSeq Γ As Bs k ∈ H) → depthList (A :: As) + 1 ≤ d →
      depthList (B :: Bs) + 1 ≤ d → depthList Γ ≤ d →
      Realizes ρ H d (120 * (sizeList (A :: As) + sizeList (B :: Bs) + sizeList Γ + 1) ^ 3)
        (congSeq Γ (A :: As) (B :: Bs) i)}
  | 0 => ⟨_, fun {H d} _ _ _ hdB hΓ => by
      obtain ⟨L, hL⟩ : ∃ L, L = 2 * (sizeList (A :: As) + sizeList (B :: Bs)) + sizeList Γ + 3 :=
        ⟨_, rfl⟩
      have hsz := thrCongr_size_le (sizeList (A :: As)) (sizeList (B :: Bs)) (sizeList Γ)
      have h0 : Realizes _ H d L ([] ⟹ [thr 0 (B :: Bs)]) :=
        (Realizes.thr_zero (B :: Bs)).mono_bounds hdB (by seq_arith)
      have h1 : Realizes _ H d (L + L) (thr 0 (A :: As) :: Γ ⟹ [thr 0 (B :: Bs)]) :=
        h0.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
      exact h1.mono_bounds le_rfl (by seq_arith)⟩
  | i + 1 => ⟨_, fun {H d} hAB hH hdA hdB hΓ => by
      obtain ⟨L, hL⟩ : ∃ L, L = 2 * (sizeList (A :: As) + sizeList (B :: Bs)) + sizeList Γ + 3 :=
        ⟨_, rfl⟩
      have hsz := thrCongr_size_le (sizeList (A :: As)) (sizeList (B :: Bs)) (sizeList Γ)
      have e1 : Realizes _ H d L (thr (i + 1) As :: Γ ⟹ [thr (i + 1) Bs]) :=
        Realizes.hyp_le (hH (i + 1) le_rfl) (by seq_arith) (by seq_arith)
      have e0 : Realizes _ H d L (thr i As :: Γ ⟹ [thr i Bs]) :=
        Realizes.hyp_le (hH i (Nat.le_succ i)) (by seq_arith) (by seq_arith)
      have eAB : Realizes _ H d L (A :: Γ ⟹ [B]) :=
        Realizes.hyp_le hAB (by seq_arith) (by seq_arith)
      have w : Realizes _ H d (48 * (sizeList (B :: Bs) + 1) ^ 3)
          ([thr (i + 1) Bs] ⟹ [thr (i + 1) (B :: Bs)]) :=
        (Realizes.thr_cons_weaken B Bs i).mono_bounds hdB le_rfl
      have c : Realizes _ H d (5 * (2 * sizeList (B :: Bs) + 3))
          ([B, thr i Bs] ⟹ [thr (i + 1) (B :: Bs)]) :=
        (Realizes.thr_cons_intro B Bs i).mono_bounds hdB le_rfl
      have p1 := e1.cut_le (Γ₁ := thr (i + 1) As :: Γ) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := [thr (i + 1) (B :: Bs)]) (Γ := thr (i + 1) As :: Γ)
          (Δ := [thr (i + 1) (B :: Bs)]) (L := L) w (List.Subset.refl _) (List.nil_subset _)
          (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
      have q1 := eAB.cut_le (Γ₁ := A :: Γ) (Δ₁ := []) (Γ₂ := [thr i Bs])
          (Δ₂ := [thr (i + 1) (B :: Bs)]) (Γ := thr i Bs :: A :: Γ)
          (Δ := [thr (i + 1) (B :: Bs)]) (L := L) c
          (List.subset_cons_self _ _) (by simp) (List.nil_subset _) (List.Subset.refl _)
          (by seq_arith) (by seq_arith) (by seq_arith)
      have q2 := e0.cut_le (Γ₁ := thr i As :: Γ) (Δ₁ := []) (Γ₂ := A :: Γ)
          (Δ₂ := [thr (i + 1) (B :: Bs)]) (Γ := A :: thr i As :: Γ)
          (Δ := [thr (i + 1) (B :: Bs)]) (L := L) q1 (List.subset_cons_self _ _)
          (List.cons_subset_cons A (List.subset_cons_self _ _)) (List.nil_subset _)
          (List.Subset.refl _)
          (by seq_arith) (by seq_arith) (by seq_arith)
      have r := Realizes.rule₂_le (.thrL i A As Γ [thr (i + 1) (B :: Bs)]) rfl rfl p1 q2
        (S := thr (i + 1) (A :: As) :: Γ ⟹ [thr (i + 1) (B :: Bs)]) (L := L) (by seq_arith)
        (by seq_arith)
      exact r.mono_bounds le_rfl (by seq_arith)⟩

/-- The generator of `thrCongrStep.pack`. -/
def thrCongrStep.gen [DecidableEq V] (Γ : List (Formula V)) (A B : Formula V)
    (As Bs : List (Formula V)) (i : ℕ) : Derivation V :=
  (thrCongrStep.pack Γ A B As Bs i).1

/-- Pack of `thrCongr_nil` (`Proof/Congruence.lean`): a weakened identity. -/
def thrCongrNil.pack (Γ : List (Formula V)) (i : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d : ℕ}, 1 ≤ d → depthList Γ ≤ d →
      Realizes ρ hyps d (sizeList Γ + 6) (congSeq Γ [] [] i)} :=
  ⟨_, fun {hyps d} hd hΓ => by
    have a0 : Realizes _ hyps d 3 ([thr i ([] : List (Formula V))] ⟹ [thr i []]) :=
      Realizes.rule₀_le (.ax (thr i [])) rfl rfl (by seq_arith) (by seq_arith)
    have a1 := a0.weaken_le (L := sizeList Γ + 3) (Γ' := thr i [] :: Γ) (Δ' := [thr i []])
      (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact a1.mono_bounds le_rfl (by omega)⟩

/-- The generator of `thrCongrNil.pack`. -/
def thrCongrNil.gen (Γ : List (Formula V)) (i : ℕ) : Derivation V := (thrCongrNil.pack Γ i).1

/-- Pack of `derivesAll_thr_congr_append` (`Proof/Congruence.lean`): the family of congruence
sequents, one more argument at a time (recursion on the list). -/
def congFam.pack [DecidableEq V] {ι : Type*} (f g : ι → Formula V) (σ : ι → Derivation V)
    (Γ X Y : List (Formula V)) (J : ℕ) (πXY : Derivation V) :
    (l : List ι) → {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ} (t : ι → ℕ),
      (∀ x ∈ l, Realizes (σ x) hyps d (t x) (f x :: Γ ⟹ [g x])) →
      RealizesAll πXY hyps d s (congList Γ X Y J) →
      depthList (l.map f ++ X) + 1 ≤ d → depthList (l.map g ++ Y) + 1 ≤ d → depthList Γ ≤ d →
      RealizesAll ρ hyps d
        (s + (l.map t).sum + l.length * (J * (120 *
          (sizeList (l.map f ++ X) + sizeList (l.map g ++ Y) + sizeList Γ + 1) ^ 3)))
        (congList Γ (l.map f ++ X) (l.map g ++ Y) J)}
  | [] => ⟨πXY, fun _ _ hXY _ _ _ => hXY.mono_bounds le_rfl (by simp)⟩
  | x :: l => ⟨(congFam.pack f g σ Γ X Y J πXY l).1 ++ σ x ++ (List.range J).flatMap
      fun i => thrCongrStep.gen Γ (f x) (g x) (l.map f ++ X) (l.map g ++ Y) i,
    fun {hyps d s} t h hXY hdA hdB hΓ => by
      have hdA' : depthList (f x :: (l.map f ++ X)) + 1 ≤ d := hdA
      have hdB' : depthList (g x :: (l.map g ++ Y)) + 1 ≤ d := hdB
      have ih' := (congFam.pack f g σ Γ X Y J πXY l).2 t
        (fun y hy => h y (List.mem_cons_of_mem _ hy)) hXY (by seq_arith) (by seq_arith) hΓ
      have fam := ih'.cons (h x List.mem_cons_self)
      refine (fam.step (l := List.range J)
        (f := congSeq Γ (f x :: (l.map f ++ X)) (g x :: (l.map g ++ Y)))
        (σ := fun i => thrCongrStep.gen Γ (f x) (g x) (l.map f ++ X) (l.map g ++ Y) i)
        (t := 120 * (sizeList (f x :: (l.map f ++ X)) + sizeList (g x :: (l.map g ++ Y)) +
          sizeList Γ + 1) ^ 3) ?_).mono_bounds le_rfl ?_
      · intro i hi
        exact (thrCongrStep.pack Γ (f x) (g x) (l.map f ++ X) (l.map g ++ Y) i).2
          (Or.inr List.mem_cons_self)
          (fun k hk => Or.inr (List.mem_cons_of_mem _
            (mem_congList (lt_of_le_of_lt hk (List.mem_range.1 hi))))) hdA' hdB' hΓ
      · rw [List.length_range]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        exact thrCongr_family_size s (t x) ((l.map t).sum) l.length J
          (sizeList (l.map f ++ X) + sizeList (l.map g ++ Y) + sizeList Γ)
          (sizeList (f x :: (l.map f ++ X)) + sizeList (g x :: (l.map g ++ Y)) + sizeList Γ)
          (by seq_arith)⟩

/-- The generator of `Derives.thr_congr_map`: the initial sequent `T_j(f(l)) ⟹`, weakened, if
`j` exceeds the length; otherwise the family of congruence sequents from the weakened
identities of the empty lists, cut after the sequent of index `j`. -/
def thrCongrMap.gen [DecidableEq V] {ι : Type*} (l : List ι) (f g : ι → Formula V)
    (σ : ι → Derivation V) (Γ : List (Formula V)) (j : ℕ) : Derivation V :=
  if (l.map f).length < j then
    weakenLe.gen [thr j (l.map f)] [] (thr j (l.map f) :: Γ) [thr j (l.map g)]
      (thrOfLengthLt.gen (l.map f) j)
  else
    Derivation.upTo (congSeq Γ (l.map f) (l.map g) j)
      (congFam.pack f g σ Γ [] [] (j + 1)
        ([] ++ (List.range (j + 1)).flatMap (thrCongrNil.gen Γ)) l).1

/-- `Derives.thr_congr_map` (`Proof/Congruence.lean`): congruence of the threshold
connective. -/
theorem Realizes.thr_congr_map [DecidableEq V] {ι : Type*} {σ : ι → Derivation V} (l : List ι)
    (f g : ι → Formula V) (t : ι → ℕ) (Γ : List (Formula V)) (j : ℕ) {d : ℕ}
    (h : ∀ x ∈ l, Realizes (σ x) hyps d (t x) (f x :: Γ ⟹ [g x]))
    (hdA : depthList (l.map f) + 1 ≤ d) (hdB : depthList (l.map g) + 1 ≤ d)
    (hΓ : depthList Γ ≤ d) :
    Realizes (thrCongrMap.gen l f g σ Γ j) hyps d
      ((l.map t).sum + 120 * (sizeList (l.map f) + sizeList (l.map g) + sizeList Γ + 1) ^ 5)
      (thr j (l.map f) :: Γ ⟹ [thr j (l.map g)]) := by
  by_cases hj : (l.map f).length < j
  · rw [thrCongrMap.gen, ite_eq_left hj]
    have h0 : Realizes _ hyps d (sizeList (l.map f) + 2) ([thr j (l.map f)] ⟹ []) :=
      (Realizes.thr_of_length_lt hj).mono_bounds hdA le_rfl
    have h1 := h0.weaken_le
      (L := sizeList (l.map f) + sizeList (l.map g) + sizeList Γ + 3)
      (Γ' := thr j (l.map f) :: Γ) (Δ' := [thr j (l.map g)]) (by simp) (List.nil_subset _)
      (by seq_arith) (by seq_arith)
    have := two_mul_add_five_le (sizeList (l.map f) + sizeList (l.map g) + sizeList Γ)
    exact h1.mono_bounds le_rfl (by omega)
  · rw [thrCongrMap.gen, ite_eq_right hj]
    have hj' : j ≤ (l.map f).length := by omega
    have base := (realizesAll_nil (hyps := hyps) (d := d)).step (l := List.range (j + 1))
      (f := congSeq Γ [] []) (σ := thrCongrNil.gen Γ) (t := sizeList Γ + 6)
      fun i _ => (thrCongrNil.pack Γ i).2 (by omega) hΓ
    rw [List.length_range] at base
    have core := (congFam.pack f g σ Γ [] [] (j + 1)
      ([] ++ (List.range (j + 1)).flatMap (thrCongrNil.gen Γ)) l).2 t h base (by seq_arith)
      (by seq_arith) hΓ
    generalize (congFam.pack f g σ Γ [] [] (j + 1)
      ([] ++ (List.range (j + 1)).flatMap (thrCongrNil.gen Γ)) l).1 = ρc at core ⊢
    rw [List.append_nil, List.append_nil] at core
    have hm : l.length ≤ sizeList (l.map f) := by
      have := length_le_sizeList (l.map f)
      rwa [List.length_map] at this
    rw [List.length_map] at hj'
    exact (core.realizes_upTo (mem_congList (Nat.lt_succ_self j))).mono_bounds le_rfl
      (thrCongr_total_size _ hj' (by omega) (by omega))

/-- Pack of `Derives.neg_congr` (`Proof/Congruence.lean`): negation left, a weakening and
negation right. -/
def negCongr.pack (A B : Formula V) (Γ : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s (A :: Γ ⟹ [B]) →
      Realizes ρ hyps (max d (max A.depth B.depth + 1))
        (s + 3 * (A.size + B.size + sizeList Γ + 3)) (neg B :: Γ ⟹ [neg A])} :=
  ⟨_, fun {hyps d s} h => by
    have hd := h.depth_le
    have h1 := h.negL
    have h2 := h1.weaken (Γ' := A :: neg B :: Γ) (Δ' := [])
      (by
        intro C hC
        simp only [List.mem_cons] at hC ⊢
        rcases hC with hC | hC | hC
        · exact Or.inr (Or.inl hC)
        · exact Or.inl hC
        · exact Or.inr (Or.inr hC)) (List.Subset.refl _)
    exact h2.negR.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `negCongr.pack`. -/
def negCongr.gen (A B : Formula V) (Γ : List (Formula V)) (π : Derivation V) : Derivation V :=
  (negCongr.pack A B Γ π).1

/-! The derivations of the congruence (both directions, part E): a `flatMap` over the subformula
occurrences of the formula (the recursion of the library proof is not node-local; its
certificate is `substCongrFlat.gen_polyTime` of `Pilot/FormulaModel.lean`). -/

section CongrFlat

/-- A family of simultaneous derivations, given by a function on a list of indices, is
concatenated (`realizesAll_flatMap` for lists of sequents). -/
theorem realizesAll_flatMap_all {ι : Type*} (l : List ι) {f : ι → List (Sequent V)}
    {σ : ι → Derivation V} {t : ι → ℕ} {d : ℕ}
    (h : ∀ i ∈ l, RealizesAll (σ i) hyps d (t i) (f i)) :
    RealizesAll (l.flatMap σ) hyps d (l.map t).sum (l.flatMap f) := by
  induction l with
  | nil => exact ⟨isDerivation_nil, by simp, by simp, by simp⟩
  | cons i l ih =>
    have h₁ := h i (by simp)
    have h₂ := ih fun j hj => h j (by simp [hj])
    simpa using h₁.append h₂

/-- The sum of the squares of the sizes is at most the square of the total size. -/
theorem sum_map_size_sq_le (As : List (Formula U)) :
    (As.map fun A => A.size ^ 2).sum ≤ sizeList As ^ 2 := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.sum_cons, sizeList_cons]
    have e : (A.size + sizeList As) ^ 2 =
        A.size ^ 2 + 2 * A.size * sizeList As + sizeList As ^ 2 := by ring
    rw [e]
    linarith [Nat.zero_le (2 * A.size * sizeList As)]

/-- A hypothesis, one line, at a depth bound. -/
theorem Realizes.of_hyp_le {S : Sequent V} {d : ℕ} (h : S ∈ hyps) (hd : S.depth ≤ d) :
    Realizes [S] hyps d S.size S :=
  (Realizes.of_hyp h).mono_bounds hd le_rfl

/-- A sum of terms bounded by `3 |A| K`. -/
theorem sum_map_le_three_size {f : Formula U → ℕ} {K : ℕ} (As : List (Formula U))
    (h : ∀ A ∈ As, f A ≤ 3 * A.size * K) : (As.map f).sum ≤ 3 * (sizeList As * K) := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.sum_cons, sizeList_cons]
    have h1 := h A List.mem_cons_self
    have h2 := ih fun B hB => h B (List.mem_cons_of_mem _ hB)
    nlinarith

/-- A sum of the bounds of the arguments, split. -/
theorem sum_map_two_six (As : List (Formula U)) (F G : Formula U → ℕ) (K : ℕ) :
    (As.map fun A => 2 * F A + 6 * G A * K).sum =
      2 * (As.map F).sum + 6 * K * (As.map G).sum := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The size of one congruence sequent `Cθ, Γ ⟹ Cθ'`. -/
theorem congr_line_size_le {θ θ' : U → Formula V} {Γ : List (Formula V)} {M : ℕ}
    (C : Formula U) (hM : ∀ v ∈ C.vars, (θ v).size ≤ M) (hM' : ∀ v ∈ C.vars, (θ' v).size ≤ M)
    (h1 : 1 ≤ M) :
    (C.subst θ :: Γ ⟹ [C.subst θ']).size ≤ 3 * C.size * (M * (sizeList Γ + 1)) := by
  have hs := size_subst_le_of_vars C hM h1
  have hs' := size_subst_le_of_vars C hM' h1
  have hC := size_pos C
  have hK : sizeList Γ + 1 ≤ M * (sizeList Γ + 1) := Nat.le_mul_of_pos_left _ h1
  have hK' : M ≤ M * (sizeList Γ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [Sequent.size_mk, sizeList_cons, sizeList_nil]
  nlinarith

/-- The depth of one congruence sequent `Cθ, Γ ⟹ Cθ'`. -/
theorem congr_line_depth_le {θ θ' : U → Formula V} {Γ : List (Formula V)} {d e : ℕ}
    (C : Formula U) (he : ∀ v ∈ C.vars, (θ v).depth ≤ e)
    (he' : ∀ v ∈ C.vars, (θ' v).depth ≤ e) (hΓ : depthList Γ ≤ d) :
    (C.subst θ :: Γ ⟹ [C.subst θ']).depth ≤ max d (C.depth + e) := by
  have hd := depth_subst_le_of_vars C he
  have hd' := depth_subst_le_of_vars C he'
  simp only [Sequent.depth_mk, depthList_cons, depthList_nil]
  omega

variable [DecidableEq V]

/-- The lines of the congruence generator at one node, both directions, with the conclusions of
the arguments (one line each) in place of their derivations: the two given derivations at a
variable; the two negation steps at a negation; the two threshold congruences
(`thrCongrMap.gen`, cut after its conclusion) at a threshold. -/
def substCongrNode (θ θ' : U → Formula V) (Γ : List (Formula V)) (ς₁ ς₂ : U → Derivation V) :
    Formula U → Derivation V
  | .var v => ς₁ v ++ ς₂ v
  | .neg A => negCongr.gen (A.subst θ') (A.subst θ) Γ [A.subst θ' :: Γ ⟹ [A.subst θ]] ++
    negCongr.gen (A.subst θ) (A.subst θ') Γ [A.subst θ :: Γ ⟹ [A.subst θ']]
  | .thr j As =>
    thrCongrMap.gen As (Formula.subst θ) (Formula.subst θ')
        (fun A => [A.subst θ :: Γ ⟹ [A.subst θ']]) Γ j ++
      thrCongrMap.gen As (Formula.subst θ') (Formula.subst θ)
        (fun A => [A.subst θ' :: Γ ⟹ [A.subst θ]]) Γ j

/-- **The congruence generator, restated**: the lines of both directions at every subformula
occurrence, every occurrence after the occurrences below it, followed by the conclusion of the
direction asked for (repeated as the last line, `genRestate`). -/
@[blueprint "uni:subst-congr-flat"
  (statement := /-- The \emph{flat congruence generator}: the concatenation, over the
    subformula occurrences $B$ of $C$ in reversed pre-order, of the lines of both directions of
    the congruence $B\theta\Leftrightarrow B\theta'$ at the node $B$ with the derivations of the
    arguments left out, followed by $C\theta,\Gamma\Rightarrow C\theta'$ (first component) or
    $C\theta',\Gamma\Rightarrow C\theta$ (second component). -/)]
def substCongrFlat.gen (θ θ' : U → Formula V) (Γ : List (Formula V))
    (ς₁ ς₂ : U → Derivation V) (C : Formula U) : Derivation V × Derivation V :=
  (genRestate (C.subst θ :: Γ ⟹ [C.subst θ'])
      (C.subformulas.reverse.flatMap (substCongrNode θ θ' Γ ς₁ ς₂)),
    genRestate (C.subst θ' :: Γ ⟹ [C.subst θ])
      (C.subformulas.reverse.flatMap (substCongrNode θ θ' Γ ς₁ ς₂)))

/-- The generator of `DerivesEach.iffSeqs_subst_congr`: the two directions of
`substCongrFlat.gen`, from the two realizers of each given equivalence. -/
def iffSeqsSubstCongrFlat.gen (θ θ' : U → Formula V) (C : Formula U)
    (ς : U → List (Derivation V)) : List (Derivation V) :=
  [(substCongrFlat.gen θ θ' [] (fun v => (ς v).headD []) (fun v => (ς v).tail.headD []) C).1,
    (substCongrFlat.gen θ θ' [] (fun v => (ς v).headD []) (fun v => (ς v).tail.headD []) C).2]

/-- The lines of the flat congruence generator before the restated conclusion: both directions
at every subformula occurrence of `C`, every occurrence after the occurrences below it. -/
def substCongrLines (θ θ' : U → Formula V) (Γ : List (Formula V)) (ς₁ ς₂ : U → Derivation V)
    (C : Formula U) : Derivation V :=
  C.subformulas.reverse.flatMap (substCongrNode θ θ' Γ ς₁ ς₂)

/-- Both directions of the congruence at every subformula occurrence: the lines realize the two
congruence sequents of `C` with the size bound `2 (|C| s + 3840 |C|^6 K^5) + 6 |C|^2 K`,
`K = M (|Γ| + 1)`. -/
theorem realizesAll_substCongrLines {ς₁ ς₂ : U → Derivation V} (θ θ' : U → Formula V)
    (Γ : List (Formula V)) {d s M e : ℕ} (C : Formula U)
    (hθ : ∀ v ∈ C.vars, Realizes (ς₁ v) hyps d s (θ v :: Γ ⟹ [θ' v]) ∧
      Realizes (ς₂ v) hyps d s (θ' v :: Γ ⟹ [θ v]))
    (hM : ∀ v ∈ C.vars, (θ v).size ≤ M) (hM' : ∀ v ∈ C.vars, (θ' v).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ v ∈ C.vars, (θ v).depth ≤ e) (he' : ∀ v ∈ C.vars, (θ' v).depth ≤ e)
    (hΓ : depthList Γ ≤ d) :
    RealizesAll (substCongrLines θ θ' Γ ς₁ ς₂ C) hyps (max d (C.depth + e))
      (2 * (C.size * s + 3840 * C.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5) +
        6 * C.size ^ 2 * (M * (sizeList Γ + 1)))
      [C.subst θ :: Γ ⟹ [C.subst θ'], C.subst θ' :: Γ ⟹ [C.subst θ]] := by
  /-- Induction on the formula. -/
  obtain ⟨K, hK⟩ : ∃ K, K = M * (sizeList Γ + 1) := ⟨_, rfl⟩
  rw [← hK]
  have hK1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 h1) (Nat.succ_ne_zero _))
  induction C with
  | var v =>
    /-- A variable: the two given derivations. -/
    obtain ⟨f1, f2⟩ := hθ v (by simp)
    have hL : substCongrLines θ θ' Γ ς₁ ς₂ (var v) = ς₁ v ++ ς₂ v := by
      simp [substCongrLines, substCongrNode]
    rw [hL, subst_var, subst_var, size_var]
    refine ((f1.realizesAll.append f2.realizesAll).mono_bounds (le_max_left _ _) ?_)
    simp only [one_pow, one_mul, Nat.mul_one]
    omega
  | neg A ih =>
    /-- A negation: the lines of the argument, then the two negation congruences, each from the
    conclusion of the other direction of the argument (a line of the lines of the argument). -/
    have hv : ∀ w ∈ A.vars, w ∈ (neg A).vars := fun w hw => by simpa using hw
    have ihA := ih (fun w h => hθ w (hv w h)) (fun w h => hM w (hv w h))
      (fun w h => hM' w (hv w h)) (fun w h => he w (hv w h)) (fun w h => he' w (hv w h))
    obtain ⟨D, hD⟩ : ∃ D, D = max d ((neg A).depth + e) := ⟨_, rfl⟩
    have hdD : max d (A.depth + e) ≤ D := by rw [hD, depth_neg]; omega
    obtain ⟨H, hH⟩ : ∃ H : Set (Sequent V), H = hyps ∪ {P | P ∈
        [A.subst θ :: Γ ⟹ [A.subst θ'], A.subst θ' :: Γ ⟹ [A.subst θ]]} := ⟨_, rfl⟩
    have hdθ := depth_subst_le_of_vars (θ := θ) A fun w hw => he w (hv w hw)
    have hdθ' := depth_subst_le_of_vars (θ := θ') A fun w hw => he' w (hv w hw)
    have hsθ := size_subst_le_of_vars (θ := θ) A (fun w hw => hM w (hv w hw)) h1
    have hsθ' := size_subst_le_of_vars (θ := θ') A (fun w hw => hM' w (hv w hw)) h1
    have l1 : Realizes [A.subst θ' :: Γ ⟹ [A.subst θ]] H D
        (A.subst θ' :: Γ ⟹ [A.subst θ]).size (A.subst θ' :: Γ ⟹ [A.subst θ]) :=
      (Realizes.of_hyp (by rw [hH]; exact Or.inr (by simp))).mono_bounds
        ((congr_line_depth_le A (fun w h => he' w (hv w h)) (fun w h => he w (hv w h))
          hΓ).trans hdD) le_rfl
    have l2 : Realizes [A.subst θ :: Γ ⟹ [A.subst θ']] H D
        (A.subst θ :: Γ ⟹ [A.subst θ']).size (A.subst θ :: Γ ⟹ [A.subst θ']) :=
      (Realizes.of_hyp (by rw [hH]; exact Or.inr (by simp))).mono_bounds
        ((congr_line_depth_le A (fun w h => he w (hv w h)) (fun w h => he' w (hv w h))
          hΓ).trans hdD) le_rfl
    have n1 := ((negCongr.pack _ _ _ _).2 l1).mono_bounds (d' := D)
      (by rw [hD, depth_neg]; omega) le_rfl
    have n2 := ((negCongr.pack _ _ _ _).2 l2).mono_bounds (d' := D)
      (by rw [hD, depth_neg]; omega) le_rfl
    have node := n1.realizesAll.append n2.realizesAll
    have hc := (ihA.mono_bounds hdD le_rfl).chain (hH ▸ node)
    have hL : substCongrLines θ θ' Γ ς₁ ς₂ (neg A) = substCongrLines θ θ' Γ ς₁ ς₂ A ++
        (negCongr.gen (A.subst θ') (A.subst θ) Γ [A.subst θ' :: Γ ⟹ [A.subst θ]] ++
          negCongr.gen (A.subst θ) (A.subst θ') Γ [A.subst θ :: Γ ⟹ [A.subst θ']]) := by
      rw [substCongrLines, flatMap_subformulas_neg]
      rfl
    rw [hL, subst_neg, subst_neg, ← hD]
    refine hc.mono_bounds le_rfl ?_
    have c1 := congr_line_size_le (Γ := Γ) A (fun w h => hM w (hv w h))
      (fun w h => hM' w (hv w h)) h1
    have c2 := congr_line_size_le (Γ := Γ) A (fun w h => hM' w (hv w h))
      (fun w h => hM w (hv w h)) h1
    rw [← hK] at c1 c2
    have hs1 := substCongr_size_neg A.size s M (sizeList Γ) (A.subst θ').size (A.subst θ).size
      h1 hsθ' hsθ
    have hs2 := substCongr_size_neg A.size s M (sizeList Γ) (A.subst θ).size (A.subst θ').size
      h1 hsθ hsθ'
    rw [← hK] at hs1 hs2
    rw [size_neg]
    nlinarith [Nat.zero_le (A.size * K)]
  | thr j As ih =>
    /-- A threshold: the lines of the arguments, then the two threshold congruences, each from
    the conclusions of the arguments (lines of the lines of the arguments). -/
    obtain ⟨D, hD⟩ : ∃ D, D = max d ((thr j As).depth + e) := ⟨_, rfl⟩
    have hv : ∀ A ∈ As, ∀ w ∈ A.vars, w ∈ (thr j As).vars := fun A hA w hw =>
      vars_subset_of_mem j hA hw
    have hch : ∀ A ∈ As.reverse, RealizesAll (substCongrLines θ θ' Γ ς₁ ς₂ A) hyps D
        (2 * (A.size * s + 3840 * A.size ^ 6 * K ^ 5) + 6 * A.size ^ 2 * K)
        [A.subst θ :: Γ ⟹ [A.subst θ'], A.subst θ' :: Γ ⟹ [A.subst θ]] := by
      intro A hA
      rw [List.mem_reverse] at hA
      have hdA := depth_le_depthList hA
      exact (ih A hA (fun w h => hθ w (hv A hA w h)) (fun w h => hM w (hv A hA w h))
        (fun w h => hM' w (hv A hA w h)) (fun w h => he w (hv A hA w h))
        (fun w h => he' w (hv A hA w h))).mono_bounds
          (by rw [hD, depth_thr]; omega) le_rfl
    have hB := realizesAll_flatMap_all As.reverse hch
    obtain ⟨H, hH⟩ : ∃ H : Set (Sequent V), H = hyps ∪ {P | P ∈ As.reverse.flatMap fun A =>
        [A.subst θ :: Γ ⟹ [A.subst θ'], A.subst θ' :: Γ ⟹ [A.subst θ]]} := ⟨_, rfl⟩
    have hmem : ∀ A ∈ As, (A.subst θ :: Γ ⟹ [A.subst θ']) ∈ H ∧
        (A.subst θ' :: Γ ⟹ [A.subst θ]) ∈ H := by
      intro A hA
      rw [hH]
      exact ⟨Or.inr (List.mem_flatMap.2 ⟨A, List.mem_reverse.2 hA, by simp⟩),
        Or.inr (List.mem_flatMap.2 ⟨A, List.mem_reverse.2 hA, by simp⟩)⟩
    have hdepA : ∀ A ∈ As, (A.subst θ :: Γ ⟹ [A.subst θ']).depth ≤ D ∧
        (A.subst θ' :: Γ ⟹ [A.subst θ]).depth ≤ D := by
      intro A hA
      have hdA := depth_le_depthList hA
      have k1 := congr_line_depth_le (θ := θ) (θ' := θ') A (fun w h => he w (hv A hA w h))
        (fun w h => he' w (hv A hA w h)) hΓ
      have k2 := congr_line_depth_le (θ := θ') (θ' := θ) A (fun w h => he' w (hv A hA w h))
        (fun w h => he w (hv A hA w h)) hΓ
      constructor <;> [refine k1.trans ?_; refine k2.trans ?_] <;>
        (rw [hD, depth_thr]; omega)
    have hdθ : depthList (As.map (Formula.subst θ)) ≤ depthList As + e :=
      depthList_map_subst_le fun A hA => depth_subst_le_of_vars A fun w h =>
        he w (vars_subset_of_mem j hA h)
    have hdθ' : depthList (As.map (Formula.subst θ')) ≤ depthList As + e :=
      depthList_map_subst_le fun A hA => depth_subst_le_of_vars A fun w h =>
        he' w (vars_subset_of_mem j hA h)
    have k1 := Realizes.thr_congr_map (hyps := H) As (Formula.subst θ) (Formula.subst θ')
      (fun A => (A.subst θ :: Γ ⟹ [A.subst θ']).size) Γ j (d := D)
      (σ := fun A => [A.subst θ :: Γ ⟹ [A.subst θ']])
      (fun A hA => Realizes.of_hyp_le (hmem A hA).1 (hdepA A hA).1)
      (by rw [hD, depth_thr]; omega) (by rw [hD, depth_thr]; omega) (by rw [hD]; omega)
    have k2 := Realizes.thr_congr_map (hyps := H) As (Formula.subst θ') (Formula.subst θ)
      (fun A => (A.subst θ' :: Γ ⟹ [A.subst θ]).size) Γ j (d := D)
      (σ := fun A => [A.subst θ' :: Γ ⟹ [A.subst θ]])
      (fun A hA => Realizes.of_hyp_le (hmem A hA).2 (hdepA A hA).2)
      (by rw [hD, depth_thr]; omega) (by rw [hD, depth_thr]; omega) (by rw [hD]; omega)
    have node := k1.realizesAll.append k2.realizesAll
    have hc := hB.chain (hH ▸ node)
    have hL : substCongrLines θ θ' Γ ς₁ ς₂ (thr j As) =
        As.reverse.flatMap (substCongrLines θ θ' Γ ς₁ ς₂) ++
          (thrCongrMap.gen As (Formula.subst θ) (Formula.subst θ')
              (fun A => [A.subst θ :: Γ ⟹ [A.subst θ']]) Γ j ++
            thrCongrMap.gen As (Formula.subst θ') (Formula.subst θ)
              (fun A => [A.subst θ' :: Γ ⟹ [A.subst θ]]) Γ j) := by
      rw [substCongrLines, flatMap_subformulas_thr]
      rfl
    rw [hL, subst_thr, subst_thr, ← hD]
    refine hc.mono_bounds le_rfl ?_
    /-- The bound: the arguments' bounds, the conclusions of the arguments, the two threshold
    congruences. -/
    have hsθ : sizeList (As.map (Formula.subst θ)) ≤ sizeList As * M :=
      sizeList_map_subst_le fun A hA => size_subst_le_of_vars A (fun w h =>
        hM w (vars_subset_of_mem j hA h)) h1
    have hsθ' : sizeList (As.map (Formula.subst θ')) ≤ sizeList As * M :=
      sizeList_map_subst_le fun A hA => size_subst_le_of_vars A (fun w h =>
        hM' w (vars_subset_of_mem j hA h)) h1
    have hsum := sum_map_substCongrSize_le As s K
    have hs1 := substCongr_size_thr (sizeList As) s M (sizeList Γ)
      (sizeList (As.map (Formula.subst θ))) (sizeList (As.map (Formula.subst θ'))) h1 hsθ hsθ'
    have hs2 := substCongr_size_thr (sizeList As) s M (sizeList Γ)
      (sizeList (As.map (Formula.subst θ'))) (sizeList (As.map (Formula.subst θ))) h1 hsθ' hsθ
    rw [← hK] at hs1 hs2
    have hsq := sum_map_size_sq_le As
    have hc1 : (As.map fun A => (A.subst θ :: Γ ⟹ [A.subst θ']).size).sum ≤
        3 * (sizeList As * K) :=
      sum_map_le_three_size As fun A hA => hK ▸ congr_line_size_le A
        (fun w h => hM w (hv A hA w h)) (fun w h => hM' w (hv A hA w h)) h1
    have hc2 : (As.map fun A => (A.subst θ' :: Γ ⟹ [A.subst θ]).size).sum ≤
        3 * (sizeList As * K) :=
      sum_map_le_three_size As fun A hA => hK ▸ congr_line_size_le A
        (fun w h => hM' w (hv A hA w h)) (fun w h => hM w (hv A hA w h)) h1
    have hlin : (As.reverse.map fun A =>
        2 * (A.size * s + 3840 * A.size ^ 6 * K ^ 5) + 6 * A.size ^ 2 * K).sum =
        2 * (As.map fun A => A.size * s + 3840 * A.size ^ 6 * K ^ 5).sum +
          6 * K * (As.map fun A => A.size ^ 2).sum := by
      rw [List.map_reverse, List.sum_reverse]
      exact sum_map_two_six As _ (fun A => A.size ^ 2) K
    rw [hlin, size_thr]
    have hsqK : (As.map fun A => A.size ^ 2).sum * K ≤ sizeList As ^ 2 * K :=
      Nat.mul_le_mul_right K hsq
    nlinarith [Nat.zero_le (sizeList As * K)]

/-- `Derives.subst_congr` (`Proof/Congruence.lean`): formula congruence, both directions, with
the bounds on the substitutions required at the variables of `C` only, **with the flat
generator** (part E): the size bound of the library tripled (both directions at every node are
in one list, and the direction asked for is repeated as the last line). -/
@[blueprint "uni:realizes-subst-congr-flat"
  (statement := /-- \emph{Congruence, with the flat generator.} Under the hypotheses of the
    congruence (derivations of $\theta(v),\Gamma\Rightarrow\theta'(v)$ and
    $\theta'(v),\Gamma\Rightarrow\theta(v)$ of depth $\le d$ and size $\le s$ for the variables
    $v$ of $C$, $|\theta(v)|,|\theta'(v)|\le M$, $\mathrm{dp}(\theta(v)),
    \mathrm{dp}(\theta'(v))\le e$, $M\ge1$, $\mathrm{dp}(\Gamma)\le d$), the two components of
    the flat congruence generator realize $C\theta,\Gamma\Rightarrow C\theta'$ and
    $C\theta',\Gamma\Rightarrow C\theta$ at depth $\max(d,\mathrm{dp}(C)+e)$ and size
    $3\bigl(|C|s+3840|C|^6(M(|\Gamma|+1))^5\bigr)$. -/)]
theorem Realizes.subst_congr {ς₁ ς₂ : U → Derivation V} (θ θ' : U → Formula V)
    (Γ : List (Formula V)) {d s M e : ℕ} (C : Formula U)
    (hθ : ∀ v ∈ C.vars, Realizes (ς₁ v) hyps d s (θ v :: Γ ⟹ [θ' v]) ∧
      Realizes (ς₂ v) hyps d s (θ' v :: Γ ⟹ [θ v]))
    (hM : ∀ v ∈ C.vars, (θ v).size ≤ M) (hM' : ∀ v ∈ C.vars, (θ' v).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ v ∈ C.vars, (θ v).depth ≤ e) (he' : ∀ v ∈ C.vars, (θ' v).depth ≤ e)
    (hΓ : depthList Γ ≤ d) :
    Realizes (substCongrFlat.gen θ θ' Γ ς₁ ς₂ C).1 hyps (max d (C.depth + e))
        (3 * (C.size * s + 3840 * C.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5))
        (C.subst θ :: Γ ⟹ [C.subst θ']) ∧
      Realizes (substCongrFlat.gen θ θ' Γ ς₁ ς₂ C).2 hyps (max d (C.depth + e))
        (3 * (C.size * s + 3840 * C.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5))
        (C.subst θ' :: Γ ⟹ [C.subst θ]) := by
  /-- The lines of both directions, then the direction asked for, repeated. -/
  have hL := realizesAll_substCongrLines (ς₁ := ς₁) (ς₂ := ς₂) θ θ' Γ C hθ hM hM' h1 he he' hΓ
  have c1 := congr_line_size_le (Γ := Γ) C hM hM' h1
  have c2 := congr_line_size_le (Γ := Γ) C hM' hM h1
  obtain ⟨K, hK⟩ : ∃ K, K = M * (sizeList Γ + 1) := ⟨_, rfl⟩
  rw [← hK] at hL c1 c2 ⊢
  have hK1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 h1) (Nat.succ_ne_zero _))
  have hN := size_pos C
  have h2 : C.size ^ 2 * K ≤ C.size ^ 6 * K ^ 5 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hN (by norm_num)) (Nat.le_self_pow (by norm_num) K)
  have h3 : C.size * K ≤ C.size ^ 2 * K :=
    Nat.mul_le_mul_right K (Nat.le_self_pow (by norm_num) _)
  have hb : ∀ c, c ≤ 3 * C.size * K →
      2 * (C.size * s + 3840 * C.size ^ 6 * K ^ 5) + 6 * C.size ^ 2 * K + c ≤
        3 * (C.size * s + 3840 * C.size ^ 6 * K ^ 5) := fun c hc => by nlinarith
  exact ⟨(hL.realizes_restate (by simp)).mono_bounds le_rfl (hb _ c1),
    (hL.realizes_restate (by simp)).mono_bounds le_rfl (hb _ c2)⟩

/-- `DerivesEach.iffSeqs_subst_congr`: formula congruence relative to the variables, with the
flat generator (the size bound of the library tripled). -/
theorem RealizesEach.iffSeqs_subst_congr {ς : U → List (Derivation V)} {d s : ℕ}
    (θ θ' : U → Formula V) (C : Formula U) {M e N k : ℕ}
    (h : ∀ v ∈ C.vars, RealizesEach (ς v) hyps d s (Formula.iffSeqs (θ v) (θ' v)))
    (hb : ∀ v ∈ C.vars, (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hb' : ∀ v ∈ C.vars, (θ' v).size ≤ M ∧ (θ' v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + k ≤ d) :
    RealizesEach (iffSeqsSubstCongrFlat.gen θ θ' C ς) hyps d
      (3 * (N * s + 3840 * N ^ 6 * (M + 1) ^ 5))
      (Formula.iffSeqs (C.subst θ) (C.subst θ')) := by
  have key := Realizes.subst_congr (hyps := hyps) θ θ' [] (d := d) (s := s) (M := M + 1)
    (e := e) C (fun v hv => ⟨(h v hv).iff_mp, (h v hv).iff_mpr⟩)
    (fun v hv => by have := hb v hv; omega) (fun v hv => by have := hb' v hv; omega) (by omega)
    (fun v hv => (hb v hv).2) (fun v hv => (hb' v hv).2) (by simp)
  have hsize : 3 * (C.size * s +
      3840 * C.size ^ 6 * ((M + 1) * (sizeList ([] : List (Formula V)) + 1)) ^ 5) ≤
        3 * (N * s + 3840 * N ^ 6 * (M + 1) ^ 5) := by
    simp only [sizeList_nil, Nat.zero_add, Nat.mul_one]
    exact Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.mul_le_mul_right s hC.1)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3840 (Nat.pow_le_pow_left hC.1 6))))
  have hdepth : max d (C.depth + e) ≤ d := max_le le_rfl (by omega)
  exact List.Forall₂.cons (key.1.mono_bounds hdepth hsize)
    (List.Forall₂.cons (key.2.mono_bounds hdepth hsize) List.Forall₂.nil)

end CongrFlat

/-- `DerivesEach.iffSeqs_subst_congr_on`: the generator of `iffSeqs_subst_congr`. -/
theorem RealizesEach.iffSeqs_subst_congr_on [DecidableEq V] {ς : U → List (Derivation V)}
    (R : U → Prop) (θ θ' : U → Formula V)
    (C : Formula U) {A A' : Formula V} {M e N k : ℕ}
    (hA : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ v) → C.subst θ₀ = A)
    (hA' : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ' v) → C.subst θ₀ = A')
    (h : ∀ v, R v → RealizesEach (ς v) hyps d s (Formula.iffSeqs (θ v) (θ' v)))
    (hb : ∀ v, R v → (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hb' : ∀ v, R v → (θ' v).size ≤ M ∧ (θ' v).depth ≤ e)
    (hC : C.size ≤ N ∧ C.depth ≤ k) (hd : e + k ≤ d) :
    RealizesEach (iffSeqsSubstCongrFlat.gen θ θ' C ς) hyps d
      (3 * (N * s + 3840 * N ^ 6 * (M + 1) ^ 5))
      (Formula.iffSeqs A A') := by
  have hR : ∀ v ∈ C.vars, R v := fun v hv => mem_of_mem_vars_of_subst_eq hA hv
  have key := RealizesEach.iffSeqs_subst_congr θ θ' C (fun v hv => h v (hR v hv))
    (fun v hv => hb v (hR v hv)) (fun v hv => hb' v (hR v hv)) hC hd
  rwa [hA θ fun _ _ => rfl, hA' θ' fun _ _ => rfl] at key

/-- `DerivesEach.eqSeqs_subst_congr_on`: one congruence per position. -/
theorem RealizesEach.eqSeqs_subst_congr_on [DecidableEq V] {ς : U → List (Derivation V)}
    (R : U → Prop) (θ θ' : U → Formula V)
    (X : BitSeq U) {Y Y' : BitSeq V} {n M e N k : ℕ}
    (hY : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ v) → ∀ i < n, (X i).subst θ₀ = Y i)
    (hY' : ∀ θ₀ : U → Formula V, (∀ v, R v → θ₀ v = θ' v) → ∀ i < n, (X i).subst θ₀ = Y' i)
    (h : ∀ v, R v → RealizesEach (ς v) hyps d s (Formula.iffSeqs (θ v) (θ' v)))
    (hb : ∀ v, R v → (θ v).size ≤ M ∧ (θ v).depth ≤ e)
    (hb' : ∀ v, R v → (θ' v).size ≤ M ∧ (θ' v).depth ≤ e)
    (hX : BitSeq.Bounded X n N k) (hd : e + k ≤ d) :
    RealizesEach ((List.range n).flatMap fun i => iffSeqsSubstCongrFlat.gen θ θ' (X i) ς) hyps d
      (3 * (N * s + 3840 * N ^ 6 * (M + 1) ^ 5)) (BitSeq.eqSeqs Y Y' n) :=
  RealizesEach.eqSeqs fun i hi =>
    RealizesEach.iffSeqs_subst_congr_on R θ θ' (X i) (fun θ₀ h₀ => hY θ₀ h₀ i hi)
      (fun θ₀ h₀ => hY' θ₀ h₀ i hi) h hb hb' (hX i hi) hd

/-- `DerivesEach.resIs_congr`: the realizers of the bits are the blocks of the equivalence. -/
theorem RealizesEach.resIs_congr [DecidableEq V] {q W m M e : ℕ} {X X' : BitSeq V} (hq : 0 < q)
    (r : ℕ) (h : RealizesEach πs hyps d s (BitSeq.eqSeqs X X' W)) (hX : BitSeq.Bounded X W M e)
    (hX' : BitSeq.Bounded X' W M e) (hW : W ≤ m) (hqm : q ≤ m) (hd : e + 4 ≤ d) :
    RealizesEach (iffSeqsSubstCongrFlat.gen X X' (resIs q Formula.var W r)
        fun i => (πs.drop (2 * i)).take 2) hyps d
      (3 * (indResIsSize m 1 * s + 3840 * indResIsSize m 1 ^ 6 * (M + 1) ^ 5))
      (Formula.iffSeqs (resIs q X W r) (resIs q X' W r)) :=
  RealizesEach.iffSeqs_subst_congr_on (fun i => i < W) X X' (resIs q Formula.var W r)
    (fun θ₀ h₀ => (resIs_subst θ₀ q Formula.var W r).trans
      (resIs_congr_bits (fun i hi => (subst_var θ₀ i).trans (h₀ i hi)) r))
    (fun θ₀ h₀ => (resIs_subst θ₀ q Formula.var W r).trans
      (resIs_congr_bits (fun i hi => (subst_var θ₀ i).trans (h₀ i hi)) r))
    (fun i hi => h.eqSeqs_bit hi) hX hX'
    (size_depth_resIs_le (X := Formula.var) (M := 1) (e := 0) hq (fun k _ => by simp) hW hqm r)
    (by omega)

/-- `DerivesEach.ult_congr`: the realizers of the bits of the two operands, over the atoms
`ℕ ⊕ ℕ`. -/
theorem RealizesEach.ult_congr [DecidableEq V] {n M e : ℕ} {X X' Y Y' : BitSeq V}
    (hX : RealizesEach πs₁ hyps d s₁ (BitSeq.eqSeqs X X' n))
    (hY : RealizesEach πs₂ hyps d s₂ (BitSeq.eqSeqs Y Y' n)) (bX : BitSeq.Bounded X n M e)
    (bX' : BitSeq.Bounded X' n M e) (bY : BitSeq.Bounded Y n M e)
    (bY' : BitSeq.Bounded Y' n M e) (hd : e + 4 ≤ d) :
    RealizesEach (iffSeqsSubstCongrFlat.gen (Sum.elim X Y) (Sum.elim X' Y')
        (ult (fun i => Formula.var (Sum.inl i)) (fun i => Formula.var (Sum.inr i)) n)
        (Sum.elim (fun i => (πs₁.drop (2 * i)).take 2) fun i => (πs₂.drop (2 * i)).take 2))
      hyps d (3 * (carrySize n 2 * (s₁ + s₂) + 3840 * carrySize n 2 ^ 6 * (M + 1) ^ 5))
      (Formula.iffSeqs (ult X Y n) (ult X' Y' n)) := by
  have hsz := size_depth_borrow_le (V := ℕ ⊕ ℕ) (X := fun i => Formula.var (Sum.inl i))
    (Y := fun i => Formula.var (Sum.inr i)) (n := n) (M := 1) (e := 0) (i := n)
    (fun k _ => by simp) (fun k _ => by simp) le_rfl
  refine RealizesEach.iffSeqs_subst_congr_on (U := ℕ ⊕ ℕ)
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

/-- `DerivesEach.umodC_congr`: the realizers of the bits are the blocks of the equivalence. -/
theorem RealizesEach.umodC_congr [DecidableEq V] (Q : ℕ) {n n' m M e : ℕ} {X X' : BitSeq V}
    (h : RealizesEach πs hyps d s (BitSeq.eqSeqs X X' n)) (hX : BitSeq.Bounded X n M e)
    (hX' : BitSeq.Bounded X' n M e) (hn : n ≤ m) (hQ : 2 ^ n / Q ≤ m) (hd : e + 11 ≤ d) :
    RealizesEach ((List.range n').flatMap fun i =>
        iffSeqsSubstCongrFlat.gen X X' (umodC Q n Formula.var i) fun i => (πs.drop (2 * i)).take 2)
      hyps d (3 * (indUmodCSize m 1 * s + 3840 * indUmodCSize m 1 ^ 6 * (M + 1) ^ 5))
      (BitSeq.eqSeqs (umodC Q n X) (umodC Q n X') n') :=
  RealizesEach.eqSeqs_subst_congr_on (fun i => i < n) X X' (umodC Q n Formula.var)
    (fun θ₀ h₀ i _ => (congrFun (umodC_subst θ₀ Q n Formula.var) i).trans
      (umodC_congr_bits Q (fun k hk => (subst_var θ₀ k).trans (h₀ k hk)) i))
    (fun θ₀ h₀ i _ => (congrFun (umodC_subst θ₀ Q n Formula.var) i).trans
      (umodC_congr_bits Q (fun k hk => (subst_var θ₀ k).trans (h₀ k hk)) i))
    (fun i hi => h.eqSeqs_bit hi) hX hX'
    (fun j _ => size_depth_umodC_le (X := Formula.var) (M := 1) (e := 1) (fun k _ => by simp)
      le_rfl le_rfl hn hQ j)
    (by omega)

/-- `DerivesEach.mulInd_congr`: the two families of realizers, over the atoms `ℕ ⊕ ℕ`. -/
theorem RealizesEach.mulInd_congr [DecidableEq V] {σπ σρ : ℕ → List (Derivation V)}
    {π π' ρ ρ' : ℕ → Formula V} {q m M e : ℕ} (r : ℕ)
    (hπ : ∀ a < q, RealizesEach (σπ a) hyps d s₁ (Formula.iffSeqs (π a) (π' a)))
    (hρ : ∀ b < q, RealizesEach (σρ b) hyps d s₂ (Formula.iffSeqs (ρ b) (ρ' b)))
    (bπ : ∀ a < q, (π a).size ≤ M ∧ (π a).depth ≤ e)
    (bπ' : ∀ a < q, (π' a).size ≤ M ∧ (π' a).depth ≤ e)
    (bρ : ∀ b < q, (ρ b).size ≤ M ∧ (ρ b).depth ≤ e)
    (bρ' : ∀ b < q, (ρ' b).size ≤ M ∧ (ρ' b).depth ≤ e) (hm : q ≤ m) (hd : e + 2 ≤ d) :
    RealizesEach (iffSeqsSubstCongrFlat.gen (Sum.elim π ρ) (Sum.elim π' ρ')
        (mulInd q (fun a => Formula.var (Sum.inl a)) (fun b => Formula.var (Sum.inr b)) r)
        (Sum.elim σπ σρ)) hyps d
      (3 * ((m * (m * 3) + 1) * (s₁ + s₂) + 3840 * (m * (m * 3) + 1) ^ 6 * (M + 1) ^ 5))
      (Formula.iffSeqs (mulInd q π ρ r) (mulInd q π' ρ' r)) := by
  have hsz := size_depth_mulInd_le (V := ℕ ⊕ ℕ) (π := fun a => Formula.var (Sum.inl a))
    (ρ := fun b => Formula.var (Sum.inr b)) (q := q) (M := 1) (e := 0) (fun a _ => by simp)
    (fun b _ => by simp) r
  have hmm : q * (q * (2 * 1 + 1)) ≤ m * (m * 3) :=
    Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hm)
  refine RealizesEach.iffSeqs_subst_congr_on (U := ℕ ⊕ ℕ)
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

/-- `DerivesEach.prodRes_congr`: the family of realizers over the atoms `ι × ℕ`. -/
theorem RealizesEach.prodRes_congr [DecidableEq V] {ι : Type v}
    {σ : ι → ℕ → List (Derivation V)} (l : List ι) (f f' : ι → ℕ → Formula V)
    {q m M e : ℕ} (hq : 0 < q) (r : ℕ)
    (h : ∀ x ∈ l, ∀ a < q, RealizesEach (σ x a) hyps d s (Formula.iffSeqs (f x a) (f' x a)))
    (hf : ∀ x ∈ l, ∀ a < q, (f x a).size ≤ M ∧ (f x a).depth ≤ e)
    (hf' : ∀ x ∈ l, ∀ a < q, (f' x a).size ≤ M ∧ (f' x a).depth ≤ e) (hl : l.length ≤ m)
    (hqm : q ≤ m) (hd : e + 6 ≤ d) :
    RealizesEach (iffSeqsSubstCongrFlat.gen (fun v => f v.1 v.2) (fun v => f' v.1 v.2)
        (prodRes q (l.map fun x a => Formula.var (x, a)) r) fun v => σ v.1 v.2) hyps d
      (3 * (indProdResSize m 1 * s + 3840 * indProdResSize m 1 ^ 6 * (M + 1) ^ 5))
      (Formula.iffSeqs (prodRes q (l.map f) r) (prodRes q (l.map f') r)) := by
  have hA : ∀ (g : ι → ℕ → Formula V) (θ₀ : ι × ℕ → Formula V),
      (∀ v : ι × ℕ, v.1 ∈ l ∧ v.2 < q → θ₀ v = g v.1 v.2) →
      (prodRes q (l.map fun x a => Formula.var (x, a)) r).subst θ₀ = prodRes q (l.map g) r :=
    fun g θ₀ h₀ => by
      rw [prodRes_subst, List.map_map]
      exact prodRes_congr_fam hq l
        (fun x hx a ha => (subst_var θ₀ _).trans (h₀ (x, a) ⟨hx, ha⟩)) r
  exact RealizesEach.iffSeqs_subst_congr_on (U := ι × ℕ) (fun v => v.1 ∈ l ∧ v.2 < q)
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

/-- `DerivesEach.reconSeq_congr`: the family of realizers over the atoms `ℕ × ℕ`. -/
theorem RealizesEach.reconSeq_congr [DecidableEq V] {σ : ℕ → ℕ → List (Derivation V)}
    (qs : List ℕ) {ρ ρ' : ℕ → ℕ → Formula V} {n m M e : ℕ}
    (h : ∀ q ∈ qs, ∀ r < q, RealizesEach (σ q r) hyps d s (Formula.iffSeqs (ρ q r) (ρ' q r)))
    (hρ : ∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M ∧ (ρ q r).depth ≤ e)
    (hρ' : ∀ q ∈ qs, ∀ r < q, (ρ' q r).size ≤ M ∧ (ρ' q r).depth ≤ e)
    (hpos : ∀ q ∈ qs, 0 < q) (hm : reconParam qs ≤ m) (hd : e + 22 ≤ d) :
    RealizesEach ((List.range n).flatMap fun i =>
        iffSeqsSubstCongrFlat.gen (fun v => ρ v.1 v.2) (fun v => ρ' v.1 v.2)
          (reconSeq qs (fun q r => Formula.var (q, r)) i) fun v => σ v.1 v.2) hyps d
      (3 * (indReconSeqSize m 1 * s + 3840 * indReconSeqSize m 1 ^ 6 * (M + 1) ^ 5))
      (BitSeq.eqSeqs (reconSeq qs ρ) (reconSeq qs ρ') n) :=
  RealizesEach.eqSeqs_subst_congr_on (U := ℕ × ℕ) (fun v => v.1 ∈ qs ∧ v.2 < v.1)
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

/-- Pack of `DerivesEach.iffSeqs_of_oneHot_imp`. -/
def iffSeqsOfOneHotImp.pack [DecidableEq V] (hs : List (Sequent V)) (π ρ : ℕ → Formula V)
    (k r : ℕ) (πs₁ πs₂ : List (Derivation V)) (σ : ℕ → Derivation V) :
    {πs : List (Derivation V) // ∀ {hyps : Set (Sequent V)} [ListHyps hyps hs]
      {d s₁ s₂ t m M : ℕ},
      RealizesEach πs₁ hyps d s₁ (oneHotSeqs π k) → RealizesEach πs₂ hyps d s₂ (oneHotSeqs ρ k) →
      (∀ b < k, Realizes (σ b) hyps d t ([π b] ⟹ [ρ b])) → (∀ r < k, (π r).size ≤ M) →
      (∀ r < k, (ρ r).size ≤ M) → k ≤ m → r < k →
      RealizesEach πs hyps d (t + (s₁ + (m + 1) * ((M + 1 + (2 * M + 1) +
        (4 * (4 * (M + 1 + t) + 2 * s₂) + (2 * M + 1))) * (3 * M + 9) + 6 * (m * M))))
        (Formula.iffSeqs (π r) (ρ r))} :=
  ⟨_, fun {hyps} _ {d s₁ s₂ t m M} hπ hρ himp bπ bρ hk hr => by
  have dπ := hπ.oneHot_depth_le hr
  have dρ := hρ.oneHot_depth_le hr
  have sπ := bπ r hr
  have sρ := bρ r hr
  have back := (RealizesEach.by_cases_oneHot π (Ps := [[ρ r] ⟹ [π r]]) hπ
    (fun b hb => by
      have hH : hyps ⊆ insert ([] ⟹ [π b]) hyps := Set.subset_insert _ _
      have dπb := hπ.oneHot_depth_le hb
      have sπb := bπ b hb
      have hb' : Realizes (hypLe.gen ([] ⟹ [π b])) (insert ([] ⟹ [π b]) hyps) d (M + 1)
          ([] ⟹ [π b]) :=
        Realizes.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
      have hρb := hb'.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [ρ b])
        ((himp b hb).mono_hyps hH)
      exact RealizesEach.single (Realizes.count_dichotomy (b = r)
        (fun hbr => hb'.weaken_le (Γ' := [ρ r]) (Δ' := [π r]) (L := 2 * M + 1)
          (List.nil_subset _) (by rw [hbr]) (by seq_arith) (by seq_arith))
        (fun hbr => ((hρ.mono_hyps hH).oneHot_refute hρb hb hr (Ne.symm hbr)).weaken_le
          (L := 2 * M + 1) (List.Subset.refl _) (List.nil_subset _) (by seq_arith)
          (by seq_arith))))
    (Nat.lt_of_le_of_lt (Nat.zero_le r) hr) hk bπ).head
  exact RealizesEach.iffSeqs (himp r hr) back⟩

/-- The generator of `DerivesEach.iffSeqs_of_oneHot_imp`. -/
def iffSeqsOfOneHotImp.gen [DecidableEq V] (hs : List (Sequent V)) (π ρ : ℕ → Formula V)
    (k r : ℕ) (πs₁ πs₂ : List (Derivation V)) (σ : ℕ → Derivation V) : List (Derivation V) :=
  (iffSeqsOfOneHotImp.pack hs π ρ k r πs₁ πs₂ σ).1

/-- `DerivesEach.iffSeqs_of_oneHot_imp`. The hypotheses are given by a list (`ListHyps`). -/
theorem RealizesEach.iffSeqs_of_oneHot_imp [DecidableEq V] {hs : List (Sequent V)}
    [ListHyps hyps hs] {σ : ℕ → Derivation V} {π ρ : ℕ → Formula V} {k m M : ℕ}
    (hπ : RealizesEach πs₁ hyps d s₁ (oneHotSeqs π k))
    (hρ : RealizesEach πs₂ hyps d s₂ (oneHotSeqs ρ k))
    (himp : ∀ b < k, Realizes (σ b) hyps d t ([π b] ⟹ [ρ b])) (bπ : ∀ r < k, (π r).size ≤ M)
    (bρ : ∀ r < k, (ρ r).size ≤ M) (hk : k ≤ m) {r : ℕ} (hr : r < k) :
    RealizesEach (iffSeqsOfOneHotImp.gen hs π ρ k r πs₁ πs₂ σ) hyps d
      (t + (s₁ + (m + 1) * ((M + 1 + (2 * M + 1) +
        (4 * (4 * (M + 1 + t) + 2 * s₂) + (2 * M + 1))) * (3 * M + 9) + 6 * (m * M))))
      (Formula.iffSeqs (π r) (ρ r)) :=
  (iffSeqsOfOneHotImp.pack hs π ρ k r πs₁ πs₂ σ).2 hπ hρ himp bπ bρ hk hr

end PTK

end TC0SubExp
