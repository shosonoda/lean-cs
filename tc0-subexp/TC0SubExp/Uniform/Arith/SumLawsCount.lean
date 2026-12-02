import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.SumLawsCount
import TC0SubExp.Uniform.Pilot.FlatTools

/-!
# Twin of `ArithImpl/SumLawsCount.lean`: the counting layer with generators (stage U3, T2b)

Every statement of `TC0SubExp.ArithImpl.SumLawsCount` that produces a derivation, with its
derivations named (`Realizes`, `RealizesEach`, `Law.Realized`), in the order of the library
file. Every statement takes `[DecidableEq V]` (decision 1 of stage U3). The shapes that the
script cannot write are done by hand, in the style of `Pilot/LawCalc2.lean`:

* an implication premise `p → Derives …` (`count_dichotomy`): `[Decidable p]` and the generator
  `if p then π₁ else π₂`;
* a conclusion `if c.testBit i then … else …` or a premise of that form
  (`count_of_iff_ofNat`, `count_iff_ofNat`, `count_of_literal`, `tallyAdd_take_realizes`): the
  generator is an `if` on the same datum;
* a conclusion that is a conjunction of judgements (`wblockCount_cons_true`, `_false`,
  `count_thr_append`, `count_thr_wblock`): one generator with values in pairs of derivations,
  the two members realizing the two judgements;
* a family premise `∀ j < N, Derives …`: a function `σ : ℕ → Derivation V` (implicit, in
  front), the premise `∀ j < N, Realizes (σ j) …`;
* a family premise indexed by the members of a list that is the image of an index list
  (`count_thr_wblock` calls `count_thr_append` on `wblockCountPairs`): `mapLookup.gen`, the
  realizer of the first index whose image is the member (`realizes_mapLookup`);
* an induction on a list (`count_thr_append`): the generator is a recursion on the list.

Two cons rules of `Proof/Threshold.lean` that the pilot does not have are added at the top
(`Realizes.thr_cons_left'`, `Realizes.thr_cons_weaken'`).

All 23 statements are proved. `[DecidableEq V]` is a binder of every pack and of
every statement whose generator uses it; a statement whose type does not mention it does not
take it (the linter rejects an unused instance in the type). Changes of form against the
script's: the generator of `tallyAdd_case_realizesEach` takes the state `v ξ` of the window.
Flat generators (part E, `Pilot/FlatTools.lean`): the evaluation of a closed formula
(`Realizes.count_of_closed`) is `evalGenFlat`, and the cover of the minterms
(`tallyAdd_cover_realizes`) is `tallyAddCoverFlat.gen`, without a tautology generator.
Every realized statement is followed by the recovery of the library statement (`example` or
a primed theorem).
-/

namespace TC0SubExp

universe u

open Formula PTK

namespace ArithImpl

/-! ### Tools: two cons rules and the lookup in an image list -/

section Tools

variable {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ}

/-- The generator of `PTK.Derives.thr_cons_left'`: a weakening of the initial threshold at
`j = 0`, the cons rule `thrConsLeft.gen` otherwise. -/
def _root_.TC0SubExp.PTK.thrConsLeft'.gen (A : Formula V) (As : List (Formula V)) :
    ℕ → Derivation V
  | 0 => weakenLe.gen [] [thr 0 As] [thr 0 (A :: As)] [thr 0 As, A] (thrZero.gen As)
  | j + 1 => thrConsLeft.gen A As j

/-- `PTK.Derives.thr_cons_left'` (`Proof/Threshold.lean`). -/
theorem _root_.TC0SubExp.PTK.Realizes.thr_cons_left' (A : Formula V) (As : List (Formula V))
    (j : ℕ) :
    Realizes (thrConsLeft'.gen A As j) hyps (depthList (A :: As) + 1)
      (5 * (2 * sizeList (A :: As) + 3)) ([thr j (A :: As)] ⟹ [thr j As, A]) := by
  cases j with
  | zero =>
    have h0 : Realizes (thrZero.gen As) hyps (depthList (A :: As) + 1)
        (2 * sizeList (A :: As) + 3) ([] ⟹ [thr 0 As]) :=
      (Realizes.thr_zero As).mono_bounds (by seq_arith) (by seq_arith)
    have h1 := h0.weaken_le (L := 2 * sizeList (A :: As) + 3) (Γ' := [thr 0 (A :: As)])
      (Δ' := [thr 0 As, A]) (List.nil_subset _) (by simp) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds le_rfl (by omega)
  | succ j => exact Realizes.thr_cons_left A As j

/-- The generator of `PTK.Derives.thr_cons_weaken'`. -/
def _root_.TC0SubExp.PTK.thrConsWeaken'.gen [DecidableEq V] (A : Formula V)
    (As : List (Formula V)) : ℕ → Derivation V
  | 0 => weakenLe.gen [] [thr 0 (A :: As)] [thr 0 As] [thr 0 (A :: As)] (thrZero.gen (A :: As))
  | j + 1 => thrConsWeaken.gen A As j

/-- `PTK.Derives.thr_cons_weaken'` (`Proof/Threshold.lean`). -/
theorem _root_.TC0SubExp.PTK.Realizes.thr_cons_weaken' [DecidableEq V] (A : Formula V)
    (As : List (Formula V)) (j : ℕ) :
    Realizes (thrConsWeaken'.gen A As j) hyps (depthList (A :: As) + 1)
      (48 * (sizeList (A :: As) + 1) ^ 3) ([thr j As] ⟹ [thr j (A :: As)]) := by
  cases j with
  | zero =>
    have h0 : Realizes (thrZero.gen (A :: As)) hyps (depthList (A :: As) + 1)
        (2 * sizeList (A :: As) + 3) ([] ⟹ [thr 0 (A :: As)]) :=
      (Realizes.thr_zero (A :: As)).mono_bounds le_rfl (by omega)
    have h1 := h0.weaken_le (L := 2 * sizeList (A :: As) + 3) (Γ' := [thr 0 As])
      (Δ' := [thr 0 (A :: As)]) (List.nil_subset _) (List.Subset.refl _) (by seq_arith)
      (by seq_arith)
    have := two_mul_add_three_le (sizeList (A :: As))
    exact h1.mono_bounds le_rfl (by omega)
  | succ j => exact Realizes.thr_cons_weaken A As j

/-- The realizer of a family indexed by the members of an image list `l.map f`: the realizer
`σ i` of the first index `i` of `l` with `f i = x` (the empty derivation if there is none). -/
def _root_.TC0SubExp.PTK.mapLookup.gen {ι α : Type*} [DecidableEq α] (l : List ι) (f : ι → α)
    (σ : ι → Derivation V) (x : α) : Derivation V :=
  ((l.find? fun i => decide (f i = x)).map σ).getD []

/-- A family realized over an index list is realized over its image list, by
`mapLookup.gen`. -/
@[blueprint "uni:realizes-maplookup"
  (statement := /-- \emph{A family over an image list.} If $\sigma(i)$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}P(f(i))$ for every member $i$ of a list $l$, then for
    every member $x$ of the list $f(l)$ the realizer $\sigma(i_x)$ of the first $i_x\in l$ with
    $f(i_x)=x$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}P(x)$ (with decidable equality
    on the values of $f$). -/)]
theorem _root_.TC0SubExp.PTK.realizes_mapLookup {ι α : Type*} [DecidableEq α] {l : List ι}
    {f : ι → α} {σ : ι → Derivation V} {P : α → Sequent V}
    (h : ∀ i ∈ l, Realizes (σ i) hyps d s (P (f i))) {x : α} (hx : x ∈ l.map f) :
    Realizes (mapLookup.gen l f σ x) hyps d s (P x) := by
  unfold mapLookup.gen
  cases hf : l.find? fun i => decide (f i = x) with
  | none =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.find?_eq_none.1 hf i hi
    simp at this
  | some i =>
    have hi := List.mem_of_find?_eq_some hf
    have he : f i = x := by simpa using List.find?_some hf
    simpa [he] using h i hi

end Tools

/-! ### General helpers -/

section General

variable {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ : ℕ}

/-- `PTK.Derives.count_dichotomy`: the generator is an `if` on the proposition. -/
theorem _root_.TC0SubExp.PTK.Realizes.count_dichotomy {π₁ π₂ : Derivation V}
    (p : Prop) [Decidable p] {S : Sequent V}
    (h₁ : p → Realizes π₁ hyps d s₁ S) (h₂ : ¬p → Realizes π₂ hyps d s₂ S) :
    Realizes (if p then π₁ else π₂) hyps d (s₁ + s₂) S := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact (h₁ hp).mono_bounds le_rfl (Nat.le_add_right _ _)
  · simp only [hp, ↓reduceIte]
    exact (h₂ hp).mono_bounds le_rfl (Nat.le_add_left _ _)

/-- `PTK.DerivesEach.count_dichotomy`: the generator is an `if` on the proposition. -/
theorem _root_.TC0SubExp.PTK.RealizesEach.count_dichotomy {πs₁ πs₂ : List (Derivation V)}
    (p : Prop) [Decidable p] {Ps : List (Sequent V)}
    (h₁ : p → RealizesEach πs₁ hyps d s₁ Ps) (h₂ : ¬p → RealizesEach πs₂ hyps d s₂ Ps) :
    RealizesEach (if p then πs₁ else πs₂) hyps d (s₁ + s₂) Ps := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact (h₁ hp).mono_bounds le_rfl (Nat.le_add_right _ _)
  · simp only [hp, ↓reduceIte]
    exact (h₂ hp).mono_bounds le_rfl (Nat.le_add_left _ _)

example : type_of% @Derives.count_dichotomy.{u} := by
  intro V hyps d s₁ s₂ p S h₁ h₂
  classical
  by_cases hp : p
  · obtain ⟨_, h⟩ := (h₁ hp).exists_realizes
    exact (Realizes.count_dichotomy (π₂ := []) p (fun _ => h) (fun h' => absurd hp h')).derives
  · obtain ⟨_, h⟩ := (h₂ hp).exists_realizes
    exact (Realizes.count_dichotomy (π₁ := []) p (fun h' => absurd h' hp) (fun _ => h)).derives

example : type_of% @DerivesEach.count_dichotomy.{u} := by
  intro V hyps d s₁ s₂ p Ps h₁ h₂
  classical
  by_cases hp : p
  · obtain ⟨_, h⟩ := (h₁ hp).exists_realizesEach
    exact (RealizesEach.count_dichotomy (πs₂ := []) p (fun _ => h)
      (fun h' => absurd hp h')).derivesEach
  · obtain ⟨_, h⟩ := (h₂ hp).exists_realizesEach
    exact (RealizesEach.count_dichotomy (πs₁ := []) p (fun h' => absurd h' hp)
      (fun _ => h)).derivesEach

end General

/-! ### Some count is exact -/

section ExactCover

variable {V : Type u}

/-- The generator of `exactCover_cut`: one cut on the threshold of the invariant. -/
def exactCover_cut.gen (As : List (Formula V)) (v : ℕ) (π₁ π₂ : Derivation V) :
    Derivation V :=
  cutLe.gen (thr v As) [] [] ((List.range v).map fun u => Formula.exact u As)
    [Formula.exact v As, thr (v + 1) As] []
    (thr (v + 1) As :: (List.range (v + 1)).map fun u => Formula.exact u As) π₁ π₂

/-- `exactCover_cut` with the generator named. -/
theorem exactCover_cut_realizes {π₁ π₂ : Derivation V}
    {hyps : Set (Sequent V)} (As : List (Formula V)) (v : ℕ) {D s₁ s₂ L : ℕ}
    (h₁ : Realizes π₁ hyps D s₁
      ([] ⟹ thr v As :: (List.range v).map fun u => Formula.exact u As))
    (h₂ : Realizes π₂ hyps D s₂ ([thr v As] ⟹ [Formula.exact v As, thr (v + 1) As]))
    (hd : ([] ⟹ thr (v + 1) As :: (List.range (v + 1)).map fun u =>
      Formula.exact u As).depth ≤ D)
    (hL : ([] ⟹ thr (v + 1) As :: (List.range (v + 1)).map fun u =>
      Formula.exact u As).size ≤ L)
    (hA : (thr v As).size ≤ L) :
    Realizes (exactCover_cut.gen As v π₁ π₂) hyps D (s₁ + s₂ + 5 * L)
      ([] ⟹ thr (v + 1) As :: (List.range (v + 1)).map fun u => Formula.exact u As) :=
  Realizes.cut_le (Γ₁ := []) (Δ₁ := (List.range v).map fun u => Formula.exact u As) (Γ₂ := [])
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

example : type_of% @exactCover_cut.{u} := fun {_} {_} As v {_ _ _ _} h₁ h₂ hd hL hA => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (exactCover_cut_realizes As v h₁ h₂ hd hL hA).derives

end ExactCover

/-- `exactCoverLaw_derivable` with the derivations named: a pack with a constant in front. -/
def exactCoverLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → List (Formula V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (As : List (Formula V)) (M e : ℕ),
        (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
          (exactCoverLaw As).Realized (ρ V As) (e + 7) (c * ((As.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ As M e hAs => ?main⟩
    case main =>
      obtain ⟨n, hn⟩ : ∃ n, n = As.length := ⟨_, rfl⟩
      rw [← hn]
      refine Law.Realized.of_le ?core le_rfl (hc n M)
      have hℓ : As.length ≤ n := hn.ge
      let H : Set (Sequent V) := {H | H ∈ (exactCoverLaw As).hyps}
      let Inv : ℕ → List (Sequent V) := fun v =>
        [[] ⟹ thr v As :: (List.range v).map fun u => Formula.exact u As]
      have hline : ∀ i k, i ≤ k → k ≤ As.length + 1 →
          RealizesEach ((Inv i).map hypLe.gen) (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 7)
            (n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1) (Inv i) :=
        fun i k hik hk =>
          (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 3)
            (s := n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1) hik
            (fun P hP => by
              rw [List.mem_singleton.1 hP]
              exact (exactCoverInv_bdd hAs hℓ (by omega : i ≤ n + 1)).1)
            (fun P hP => by
              rw [List.mem_singleton.1 hP]
              exact (exactCoverInv_bdd hAs hℓ (by omega : i ≤ n + 1)).2)).mono_depth
      have h0 : RealizesEach [thrZero.gen As] H (e + 7) (n * M + 2) (Inv 0) :=
        RealizesEach.single ((Realizes.thr_zero As).mono_bounds (d' := e + 7) (s' := n * M + 2)
          (by
            have := (exactCover_list_bdd hAs hℓ).2
            omega)
          (by
            have := (exactCover_list_bdd hAs hℓ).1
            omega))
      have hS : ∀ i < As.length + 1, RealizesEach
          (stepOfAbstract.gen τ (exactCoverStepLaw (var 0) (var 1)) ![thr i As, thr (i + 1) As] [])
          (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 7)
          ((exactCoverStepLaw (var 0) (var 1) : Law (Fin 2)).stepConst * (0 + (n * M + 1) + 1))
          [[thr i As] ⟹ [Formula.exact i As, thr (i + 1) As]] := fun i _ =>
        Law.realizes_step_of_abstract (hτ _) _ exactCoverStepLaw_valid (k := 4) (by decide) _
          (exactCoverStepLaw_subst (thr i As) (thr (i + 1) As))
          (exactCover_atoms hAs hℓ i (i + 1)) (by omega) RealizesEach.nil
      have hstep : ∀ i < As.length + 1,
          RealizesEach [exactCover_cut.gen As i (((Inv i).map hypLe.gen).headD [])
              ((stepOfAbstract.gen τ (exactCoverStepLaw (var 0) (var 1))
                ![thr i As, thr (i + 1) As] []).headD [])]
            (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 7)
            (n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1 +
              (exactCoverStepLaw (var 0) (var 1) : Law (Fin 2)).stepConst *
                (0 + (n * M + 1) + 1) +
              5 * (n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1)) (Inv (i + 1)) :=
        fun i hi =>
          RealizesEach.single (exactCover_cut_realizes As i
            (L := n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1)
            (hline i i le_rfl (Nat.le_of_lt hi)).head (hS i hi).head
            ((exactCoverInv_bdd hAs hℓ (by omega : i + 1 ≤ n + 1)).1.trans (by omega))
            (exactCoverInv_bdd hAs hℓ (by omega : i + 1 ≤ n + 1)).2
            ((exactCover_thr_bdd hAs hℓ i).1.trans (by omega)))
      have hend : Realizes (thrOfLengthLt.gen As (As.length + 1))
          (H ∪ {P | ∃ j ≤ As.length + 1, P ∈ Inv j})
          (e + 7) (n * M + 2) ([thr (As.length + 1) As] ⟹ []) :=
        (Realizes.thr_of_length_lt (As := As) (j := As.length + 1) (by omega)).mono_bounds
          (by
            have := (exactCover_list_bdd hAs hℓ).2
            omega)
          (by
            have := (exactCover_list_bdd hAs hℓ).1
            omega)
      have hlast : Realizes _ (H ∪ {P | ∃ j ≤ As.length + 1, P ∈ Inv j}) (e + 7) _
          ([] ⟹ (List.range (As.length + 1)).map fun u => Formula.exact u As) :=
        Realizes.cut_le (Γ₁ := [])
          (Δ₁ := (List.range (As.length + 1)).map fun u => Formula.exact u As)
          (Γ₂ := []) (Δ₂ := []) (L := n * M + 1 + (n + 1) * (2 * (n * M) + 4) + 1)
          (hline (As.length + 1) (As.length + 1) le_rfl le_rfl).head hend (List.Subset.refl _)
          (List.Subset.refl _) (List.Subset.refl _) (List.nil_subset _)
          (by
            have h := (exactCoverInv_bdd hAs hℓ (i := As.length + 1) (by omega)).1
            seq_arith)
          (by
            have h := (exactCoverInv_bdd hAs hℓ (i := As.length + 1) (by omega)).2
            seq_arith)
          ((exactCover_thr_bdd hAs hℓ (As.length + 1)).1.trans (by omega))
      have fin := RealizesEach.of_invariant Inv (As.length + 1) (ℓ := 1) (fun _ _ => le_rfl) h0
        hstep (RealizesEach.single hlast)
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega : As.length + 1 ≤ n + 1)) _) _)
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `exactCoverLaw.pack`. -/
def exactCoverLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (As : List (Formula V)) :
    List (Derivation V) :=
  (exactCoverLaw.pack τ).1 V As

/-- `exactCoverLaw_derivable` with the generator named. -/
@[blueprint "uni:exactcoverlaw-realized"
  (statement := /-- The statement `exactCoverLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem exactCoverLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (As : List (Formula V)) (M e : ℕ),
      (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
        (exactCoverLaw As).Realized (exactCoverLaw.gen τ V As) (e + 7)
          (c * ((As.length + 1) * (M + 1)) ^ c) :=
  (exactCoverLaw.pack τ).2 hτ

/-- The statement of the library, `exactCoverLaw_derivable`, from the pack. -/
theorem exactCoverLaw' : type_of% @TC0SubExp.ArithImpl.exactCoverLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := exactCoverLaw_realized hτ
  exact ⟨c, fun As M e h1 => (hc As M e h1).derivable⟩

/-! ### The tally of a known count -/

section TallyVal

variable {V : Type u}

/-- The generator of `tallyVal_ofNat_true`: the initial sequent `⟹ ⊤`. -/
def tallyVal_ofNat_true.gen (V : Type u) (_c _i : ℕ) : Derivation V :=
  thrZero.gen ([] : List (Formula V))

/-- `tallyVal_ofNat_true` with the generator named. -/
theorem tallyVal_ofNat_true_realizes {hyps : Set (Sequent V)} {c i : ℕ}
    (h : c.testBit i = true) :
    Realizes (tallyVal_ofNat_true.gen V c i) hyps 1 2 ([] ⟹ [(BitSeq.ofNat c : BitSeq V) i]) := by
  have e : (BitSeq.ofNat c : BitSeq V) i = Formula.top := by simp [BitSeq.ofNat, h]
  rw [e]
  exact (Realizes.thr_zero ([] : List (Formula V))).mono_bounds (by simp) (by simp)

example : type_of% @tallyVal_ofNat_true.{u} := fun h => by
  classical exact (tallyVal_ofNat_true_realizes h).derives

/-- The generator of `tallyVal_ofNat_false`: the initial sequent `⊥ ⟹`. -/
def tallyVal_ofNat_false.gen (V : Type u) (_c _i : ℕ) : Derivation V :=
  rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ [])

/-- `tallyVal_ofNat_false` with the generator named. -/
theorem tallyVal_ofNat_false_realizes {hyps : Set (Sequent V)} {c i : ℕ}
    (h : c.testBit i = false) :
    Realizes (tallyVal_ofNat_false.gen V c i) hyps 1 2
      ([(BitSeq.ofNat c : BitSeq V) i] ⟹ []) := by
  have e : (BitSeq.ofNat c : BitSeq V) i = Formula.bot := by simp [BitSeq.ofNat, h]
  rw [e]
  exact Realizes.bot_nil

example : type_of% @tallyVal_ofNat_false.{u} := fun h => by
  classical exact (tallyVal_ofNat_false_realizes h).derives

/-- `PTK.Derives.count_orL_range`: the family `σ` of the refutations of the disjuncts, then
the disjunction rule. -/
theorem _root_.TC0SubExp.PTK.Realizes.count_orL_range {σ : ℕ → Derivation V}
    {hyps : Set (Sequent V)} (E : ℕ → Formula V) {N m L d t : ℕ}
    (h : ∀ j < N, Realizes (σ j) hyps d t ([E j] ⟹ [])) (hm : N ≤ m)
    (hd : (Formula.or ((List.range N).map E)).depth ≤ d)
    (hL : (Formula.or ((List.range N).map E)).size ≤ L) :
    Realizes ((List.range N).flatMap σ ++ [[Formula.or ((List.range N).map E)] ⟹ []]) hyps d
      (m * t + (L + 1)) ([Formula.or ((List.range N).map E)] ⟹ []) :=
  Realizes.orL_uniform (Γ := []) (Δ := []) (List.range N)
    (fun j hj => h j (List.mem_range.1 hj))
    (by simpa using hm)
    (by simpa [Sequent.depth_mk] using hd)
    (by simpa [Sequent.size_mk] using hL)

example : type_of% @Derives.count_orL_range.{u} := by
  intro V hyps E N m L d t h hm hd hL
  choose σ hσ using fun j (hj : j < _) => (h j hj).exists_realizes
  exact (Realizes.count_orL_range (σ := fun j => if hj : j < _ then σ j hj else []) E
    (fun j hj => by simpa [hj] using hσ j hj) hm hd hL).derives

end TallyVal

/-- `tallyValLaw_derivable` with the derivations named: a pack with a constant in front. -/
def tallyValLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → List (Formula V) → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (As : List (Formula V)) (v n M e : ℕ),
        (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
          (tallyValLaw As v n).Realized (ρ V As v n) (e + 8)
            (c * ((As.length + n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ As v n M e hAs => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = As.length + n := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hℓ : As.length ≤ m := by omega
      let H : Set (Sequent V) := {H | H ∈ (tallyValLaw As v n).hyps}
      have bT := fun j => exactCover_thr_bdd hAs hℓ j
      have bB := fun k => tallyVal_tallyBit_bdd hAs hℓ k
      have h₁ : Realizes _ H (e + 8) (m * M + 2) ([] ⟹ [thr v As]) :=
        Realizes.hyp_le (by simp [H, tallyValLaw])
          (by
            have := bT v
            seq_arith)
          (by
            have := bT v
            seq_arith)
      have h₂ : Realizes _ H (e + 8) (m * M + 2) ([thr (v + 1) As] ⟹ []) :=
        Realizes.hyp_le (by simp [H, tallyValLaw])
          (by
            have := bT (v + 1)
            seq_arith)
          (by
            have := bT (v + 1)
            seq_arith)
      have hmono : ∀ {i j : ℕ}, i ≤ j →
          Realizes (thrMono.gen As i j) H (e + 8) (63 * (m * M + 1) ^ 4)
            ([thr j As] ⟹ [thr i As]) := fun h =>
        (Realizes.thr_mono As h).mono_bounds
          (by
            have := (exactCover_list_bdd hAs hℓ).2
            omega)
          (Nat.mul_le_mul_left 63 (Nat.pow_le_pow_left
            (by
              have := (exactCover_list_bdd hAs hℓ).1
              omega) 4))
      have hT : ∀ u, u ≤ v → Realizes _ H (e + 8) _ ([] ⟹ [thr u As]) := fun u hu =>
        h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr u As]) (hmono hu)
      have hF : ∀ u, v < u → Realizes _ H (e + 8) _ ([thr u As] ⟹ []) := fun u hu =>
        (hmono (i := v + 1) (j := u) hu).cut_append_le (Γ₁ := [thr u As]) (Δ₁ := [])
          (Γ₂ := []) (Δ₂ := []) h₂
      have hD₁ : ∀ a b : ℕ, a ≤ v → v < b →
          Realizes _ H (e + 8) _ ([] ⟹ [Formula.and [thr a As, neg (thr b As)]]) :=
        fun a b ha hb =>
          (Law.realizes_step_of_abstract (hτ _) _ tallyValTrueLaw_valid (k := 4) (by decide) _
            (tallyValTrueLaw_subst (thr a As) (thr b As)) (exactCover_atoms hAs hℓ a b)
            (by omega) (RealizesEach.cons (hT a ha) (RealizesEach.single (hF b hb)))).head
      have hD₂ : ∀ a b : ℕ, v < a →
          Realizes _ H (e + 8) _ ([Formula.and [thr a As, neg (thr b As)]] ⟹ []) :=
        fun a b ha =>
          (Law.realizes_step_of_abstract (hτ _) _ tallyValFalseLaw_valid (k := 4) (by decide) _
            (tallyValFalseLaw_subst (thr a As) (thr b As)) (exactCover_atoms hAs hℓ a b)
            (by omega) (RealizesEach.single (hF a ha))).head
      have hD₃ : ∀ a b : ℕ, b ≤ v →
          Realizes _ H (e + 8) _ ([Formula.and [thr a As, neg (thr b As)]] ⟹ []) :=
        fun a b hb =>
          (Law.realizes_step_of_abstract (hτ _) _ tallyValFalseLaw'_valid (k := 4) (by decide)
            _ (tallyValFalseLaw'_subst (thr a As) (thr b As)) (exactCover_atoms hAs hℓ a b)
            (by omega) (RealizesEach.single (hT b hb))).head
      have hB₁ : ∀ k, v ≤ As.length → v.testBit k = true →
          Realizes _ H (e + 8) _ ([] ⟹ [tallyBit As k]) := fun k hv hb =>
        (hD₁ _ _ (tallyVal_true_index hv hb).2.1 (tallyVal_true_index hv hb).2.2).cut_append_le
          (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [tallyBit As k])
          (Realizes.or_intro_le (N := m * (2 * (m * M) + 4) + 1)
            (List.mem_map.2 ⟨_, List.mem_range.2 (tallyVal_true_index hv hb).1, rfl⟩)
            ((bB k).2.trans (by omega)) (bB k).1)
      have hB₀ : ∀ k, v.testBit k = false →
          Realizes _ H (e + 8) _ ([tallyBit As k] ⟹ []) :=
        fun k hb =>
          Realizes.count_orL_range
            (fun j => Formula.and [thr ((2 * j + 1) * 2 ^ k) As,
              neg (thr ((2 * j + 2) * 2 ^ k) As)])
            (m := m) (L := m * (2 * (m * M) + 4) + 1)
            (fun j _ => Realizes.count_dichotomy (v < (2 * j + 1) * 2 ^ k) (fun h => hD₂ _ _ h)
              (fun h => hD₃ _ _ (tallyVal_false_index hb j (not_lt.1 h))))
            ((tallyVal_range_le As.length k).trans hℓ) ((bB k).2.trans (by omega)) (bB k).1
      have hE : As.length < v → Realizes _ H (e + 8) _ ([] ⟹ []) := fun hv =>
        h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
          ((Realizes.thr_of_length_lt hv).mono_bounds (d' := e + 8) (s' := m * M + 2)
            (by
              have := (exactCover_list_bdd hAs hℓ).2
              omega)
            (by
              have := (exactCover_list_bdd hAs hℓ).1
              omega))
      have hbit : ∀ k < n, RealizesEach _ H (e + 8) _
          (Formula.iffSeqs (tally As k) ((BitSeq.ofNat v : BitSeq V) k)) := fun k _ =>
        RealizesEach.count_dichotomy (As.length < v)
          (fun hv => RealizesEach.iffSeqs_of_empty (M := m * (2 * (m * M) + 4) + 1) (hE hv)
            (bdd_mono (bB k)) (bdd_mono (tallyVal_ofNat_bdd v k)))
          fun hv => RealizesEach.count_dichotomy (v.testBit k = true)
            (fun hb => RealizesEach.iffSeqs_of_true (M := m * (2 * (m * M) + 4) + 1)
              (hB₁ k (not_lt.1 hv) hb) (tallyVal_ofNat_true_realizes hb).mono_depth
              (bdd_mono (bB k)) (bdd_mono (tallyVal_ofNat_bdd v k)))
            (fun hb => RealizesEach.iffSeqs_of_false (M := m * (2 * (m * M) + 4) + 1)
              (hB₀ k (by simpa using hb))
              (tallyVal_ofNat_false_realizes (by simpa using hb)).mono_depth
              (bdd_mono (bB k)) (bdd_mono (tallyVal_ofNat_bdd v k)))
      have fin := RealizesEach.eqSeqs hbit
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `tallyValLaw.pack`. -/
def tallyValLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (As : List (Formula V))
    (v n : ℕ) : List (Derivation V) :=
  (tallyValLaw.pack τ).1 V As v n

/-- `tallyValLaw_derivable` with the generator named. -/
@[blueprint "uni:tallyvallaw-realized"
  (statement := /-- The statement `tallyValLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem tallyValLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (As : List (Formula V)) (v n M e : ℕ),
      (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
        (tallyValLaw As v n).Realized (tallyValLaw.gen τ V As v n) (e + 8)
          (c * ((As.length + n + 1) * (M + 1)) ^ c) :=
  (tallyValLaw.pack τ).2 hτ

/-- The statement of the library, `tallyValLaw_derivable`, from the pack. -/
theorem tallyValLaw' : type_of% @TC0SubExp.ArithImpl.tallyValLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := tallyValLaw_realized hτ
  exact ⟨c, fun As v n M e h1 => (hc As v n M e h1).derivable⟩

/-! ### Counting a weighted block of known value -/

section WblockCount

variable {V : Type u}

/-- The generator of `PTK.Derives.count_of_iff_ofNat`: a cut with the initial sequent of the
constant bit, on the side given by the bit. -/
def _root_.TC0SubExp.PTK.count_of_iff_ofNat.gen (F : Formula V) (c i : ℕ)
    (πs : List (Derivation V)) : Derivation V :=
  if c.testBit i then
    cutAppendLe.gen ((BitSeq.ofNat c : BitSeq V) i) [] [] [] [F]
      (tallyVal_ofNat_true.gen V c i) (πs.tail.headD [])
  else
    cutAppendLe.gen ((BitSeq.ofNat c : BitSeq V) i) [F] [] [] [] (πs.headD [])
      (tallyVal_ofNat_false.gen V c i)

/-- `PTK.Derives.count_of_iff_ofNat` with the generator named. -/
theorem _root_.TC0SubExp.PTK.Realizes.count_of_iff_ofNat {πs : List (Derivation V)}
    {hyps : Set (Sequent V)} {F : Formula V} {c i d s : ℕ}
    (h : RealizesEach πs hyps d s (Formula.iffSeqs F ((BitSeq.ofNat c : BitSeq V) i)))
    (hd : 1 ≤ d) :
    Realizes (count_of_iff_ofNat.gen F c i πs) hyps d (4 * (s + 2))
      (if c.testBit i then [] ⟹ [F] else [F] ⟹ []) := by
  unfold count_of_iff_ofNat.gen
  split
  · next hb =>
    exact (((tallyVal_ofNat_true_realizes hb).mono_depth).cut_append_le (Γ₁ := []) (Δ₁ := [])
      (Γ₂ := []) (Δ₂ := [F]) h.iff_mpr).mono_bounds le_rfl (by omega)
  · next hb =>
    exact h.iff_mp.cut_append_le (Γ₁ := [F]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
      (tallyVal_ofNat_false_realizes (by simpa using hb)).mono_depth

example : type_of% @Derives.count_of_iff_ofNat.{u} := by
  intro V hyps F c i d s h hd
  obtain ⟨_, h⟩ := h.exists_realizesEach
  exact (Realizes.count_of_iff_ofNat h hd).derives

/-- The generator of `PTK.DerivesEach.count_iff_ofNat`: two weakenings, on the side given by
the bit. -/
def _root_.TC0SubExp.PTK.count_iff_ofNat.gen (F : Formula V) (c i : ℕ)
    (π : Derivation V) : List (Derivation V) :=
  if c.testBit i then
    [weakenLe.gen [] [(BitSeq.ofNat c : BitSeq V) i] [F] [(BitSeq.ofNat c : BitSeq V) i]
        (tallyVal_ofNat_true.gen V c i),
      weakenLe.gen [] [F] [(BitSeq.ofNat c : BitSeq V) i] [F] π]
  else
    [weakenLe.gen [F] [] [F] [(BitSeq.ofNat c : BitSeq V) i] π,
      weakenLe.gen [(BitSeq.ofNat c : BitSeq V) i] [] [(BitSeq.ofNat c : BitSeq V) i] [F]
        (tallyVal_ofNat_false.gen V c i)]

/-- `PTK.DerivesEach.count_iff_ofNat` with the generator named. -/
theorem _root_.TC0SubExp.PTK.RealizesEach.count_iff_ofNat {π : Derivation V}
    {hyps : Set (Sequent V)} {F : Formula V} {c i d s M : ℕ}
    (h : Realizes π hyps d s (if c.testBit i then [] ⟹ [F] else [F] ⟹ []))
    (hF : F.size ≤ M ∧ F.depth ≤ d) (hM : 1 ≤ M) (hd : 1 ≤ d) :
    RealizesEach (count_iff_ofNat.gen F c i π) hyps d ((s + (2 * M + 1)) + (2 + (2 * M + 1)))
      (Formula.iffSeqs F ((BitSeq.ofNat c : BitSeq V) i)) := by
  have hG := bdd_mono (tallyVal_ofNat_bdd (V := V) c i) hM hd
  unfold count_iff_ofNat.gen
  split at h
  · next hb =>
    simp only [hb, ↓reduceIte]
    exact (RealizesEach.iffSeqs_of_true h (tallyVal_ofNat_true_realizes hb).mono_depth hF
      hG).mono_bounds le_rfl (by omega)
  · next hb =>
    simp only [hb]
    exact RealizesEach.iffSeqs_of_false h
      (tallyVal_ofNat_false_realizes (by simpa using hb)).mono_depth hF hG

example : type_of% @DerivesEach.count_iff_ofNat.{u} := by
  intro V hyps F c i d s M h hF hM hd
  obtain ⟨_, h⟩ := h.exists_realizes
  exact (RealizesEach.count_iff_ofNat h hF hM hd).derivesEach

/-- The generator of `wblockCount_cons_true`: the pair of the derivations of the two
conclusions (two cuts with the cons rule `thrConsIntro`; one cut with `thrConsPred`). -/
def wblockCount_cons_true.gen [DecidableEq V] (D : Formula V) (L : List (Formula V)) (j : ℕ)
    (πD π₁ π₂ : Derivation V) : Derivation V × Derivation V :=
  (cutLe.gen (thr j L) [] [] [] [thr (j + 1) (D :: L)] [] [thr (j + 1) (D :: L)] π₁
      (cutLe.gen D [] [thr j L] [] [thr (j + 1) (D :: L)] [thr j L] [thr (j + 1) (D :: L)] πD
        (thrConsIntro.gen D L j)),
    cutLe.gen (thr (j + 1) L) [thr (j + 1 + 1) (D :: L)] [] [] [] [thr (j + 1 + 1) (D :: L)] []
      (thrConsPred.gen D L (j + 1)) π₂)

/-- `wblockCount_cons_true` with the generator named: a conjunction, realized by the two
members of a pair. -/
theorem wblockCount_cons_true_realizes {πD π₁ π₂ : Derivation V} [DecidableEq V]
    {hyps : Set (Sequent V)} (D : Formula V) (L : List (Formula V))
    {j d t s₁ s₂ S : ℕ} (hD : Realizes πD hyps d t ([] ⟹ [D]))
    (h₁ : Realizes π₁ hyps d s₁ ([] ⟹ [thr j L]))
    (h₂ : Realizes π₂ hyps d s₂ ([thr (j + 1) L] ⟹ []))
    (hd : depthList (D :: L) + 1 ≤ d) (hS : sizeList (D :: L) ≤ S) :
    Realizes (wblockCount_cons_true.gen D L j πD π₁ π₂).1 hyps d
        (s₁ + (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3))) ([] ⟹ [thr (j + 1) (D :: L)]) ∧
      Realizes (wblockCount_cons_true.gen D L j πD π₁ π₂).2 hyps d
        (s₂ + (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3))) ([thr (j + 1 + 1) (D :: L)] ⟹ []) := by
  have hpow : 48 * (sizeList (D :: L) + 1) ^ 3 ≤ 48 * (S + 1) ^ 3 :=
    Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (by omega) 3)
  have hDs := size_pos D
  constructor
  · have i0 : Realizes (thrConsIntro.gen D L j) hyps d (5 * (2 * S + 3))
        ([D, thr j L] ⟹ [thr (j + 1) (D :: L)]) :=
      (Realizes.thr_cons_intro D L j).mono_bounds hd (by omega)
    have c1 := Realizes.cut_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [thr j L])
      (Δ₂ := [thr (j + 1) (D :: L)]) (Γ := [thr j L]) (Δ := [thr (j + 1) (D :: L)])
      (L := 2 * S + 3) hD i0 (List.nil_subset _) (List.Subset.refl _) (List.nil_subset _)
      (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    have c2 := Realizes.cut_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr (j + 1) (D :: L)])
      (Γ := []) (Δ := [thr (j + 1) (D :: L)]) (L := 2 * S + 3) h₁ c1 (List.nil_subset _)
      (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _) (by seq_arith)
      (by seq_arith) (by seq_arith)
    exact c2.mono_bounds le_rfl (by omega)
  · have p0 : Realizes (thrConsPred.gen D L (j + 1)) hyps d (48 * (S + 1) ^ 3)
        ([thr (j + 1 + 1) (D :: L)] ⟹ [thr (j + 1) L]) :=
      (Realizes.thr_cons_pred D L (j + 1)).mono_bounds hd hpow
    have c := Realizes.cut_le (Γ₁ := [thr (j + 1 + 1) (D :: L)]) (Δ₁ := []) (Γ₂ := [])
      (Δ₂ := []) (Γ := [thr (j + 1 + 1) (D :: L)]) (Δ := []) (L := 2 * S + 3) p0 h₂
      (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.nil_subset _)
      (by seq_arith) (by seq_arith) (by seq_arith)
    exact c.mono_bounds le_rfl (by omega)

example : type_of% @wblockCount_cons_true.{u} := by
  intro V hyps D L j d t s₁ s₂ S hD h₁ h₂ hd hS
  classical
  obtain ⟨_, hD⟩ := hD.exists_realizes
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (wblockCount_cons_true_realizes D L hD h₁ h₂ hd hS).imp Realizes.derives
    Realizes.derives

/-- The generator of `wblockCount_cons_false`: the pair of the derivations of the two
conclusions (one cut with `thrConsWeaken'`; two cuts with `thrConsLeft'`). -/
def wblockCount_cons_false.gen [DecidableEq V] (D : Formula V) (L : List (Formula V)) (j : ℕ)
    (πD π₁ π₂ : Derivation V) : Derivation V × Derivation V :=
  (cutLe.gen (thr j L) [] [] [] [thr j (D :: L)] [] [thr j (D :: L)] π₁
      (thrConsWeaken'.gen D L j),
    cutLe.gen D [thr (j + 1) (D :: L)] [] [] [] [thr (j + 1) (D :: L)] []
      (cutLe.gen (thr (j + 1) L) [thr (j + 1) (D :: L)] [] [D] [] [thr (j + 1) (D :: L)] [D]
        (thrConsLeft'.gen D L (j + 1)) π₂) πD)

/-- `wblockCount_cons_false` with the generator named: a conjunction, realized by the two
members of a pair. -/
theorem wblockCount_cons_false_realizes {πD π₁ π₂ : Derivation V} [DecidableEq V]
    {hyps : Set (Sequent V)} (D : Formula V) (L : List (Formula V))
    {j d t s₁ s₂ S : ℕ} (hD : Realizes πD hyps d t ([D] ⟹ []))
    (h₁ : Realizes π₁ hyps d s₁ ([] ⟹ [thr j L]))
    (h₂ : Realizes π₂ hyps d s₂ ([thr (j + 1) L] ⟹ []))
    (hd : depthList (D :: L) + 1 ≤ d) (hS : sizeList (D :: L) ≤ S) :
    Realizes (wblockCount_cons_false.gen D L j πD π₁ π₂).1 hyps d
        (s₁ + (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3))) ([] ⟹ [thr j (D :: L)]) ∧
      Realizes (wblockCount_cons_false.gen D L j πD π₁ π₂).2 hyps d
        (s₂ + (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3))) ([thr (j + 1) (D :: L)] ⟹ []) := by
  have hpow : 48 * (sizeList (D :: L) + 1) ^ 3 ≤ 48 * (S + 1) ^ 3 :=
    Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (by omega) 3)
  have hDs := size_pos D
  constructor
  · have w0 : Realizes (thrConsWeaken'.gen D L j) hyps d (48 * (S + 1) ^ 3)
        ([thr j L] ⟹ [thr j (D :: L)]) :=
      (Realizes.thr_cons_weaken' D L j).mono_bounds hd hpow
    have c := Realizes.cut_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr j (D :: L)])
      (Γ := []) (Δ := [thr j (D :: L)]) (L := 2 * S + 3) h₁ w0 (List.nil_subset _)
      (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _) (by seq_arith)
      (by seq_arith) (by seq_arith)
    exact c.mono_bounds le_rfl (by omega)
  · have l0 : Realizes (thrConsLeft'.gen D L (j + 1)) hyps d (5 * (2 * S + 3))
        ([thr (j + 1) (D :: L)] ⟹ [thr (j + 1) L, D]) :=
      (Realizes.thr_cons_left' D L (j + 1)).mono_bounds hd (by omega)
    have c1 := Realizes.cut_le (Γ₁ := [thr (j + 1) (D :: L)]) (Δ₁ := [D]) (Γ₂ := [])
      (Δ₂ := []) (Γ := [thr (j + 1) (D :: L)]) (Δ := [D]) (L := 2 * S + 3) l0 h₂
      (List.Subset.refl _) (List.nil_subset _) (List.Subset.refl _) (List.nil_subset _)
      (by seq_arith) (by seq_arith) (by seq_arith)
    have c2 := Realizes.cut_le (Γ₁ := [thr (j + 1) (D :: L)]) (Δ₁ := []) (Γ₂ := [])
      (Δ₂ := []) (Γ := [thr (j + 1) (D :: L)]) (Δ := []) (L := 2 * S + 3) c1 hD
      (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.nil_subset _)
      (by seq_arith) (by seq_arith) (by seq_arith)
    exact c2.mono_bounds le_rfl (by omega)

example : type_of% @wblockCount_cons_false.{u} := by
  intro V hyps D L j d t s₁ s₂ S hD h₁ h₂ hd hS
  classical
  obtain ⟨_, hD⟩ := hD.exists_realizes
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (wblockCount_cons_false_realizes D L hD h₁ h₂ hd hS).imp Realizes.derives
    Realizes.derives

/-- The generator of `PTK.Derives.count_thr_append`: a recursion on the list of the formulas
with known truth values, one step `wblockCount_cons_true.gen` / `_false.gen` per member. -/
def _root_.TC0SubExp.PTK.count_thr_append.gen [DecidableEq V]
    (σ : Formula V × Bool → Derivation V) (As : List (Formula V)) (v : ℕ)
    (π₁ π₂ : Derivation V) : List (Formula V × Bool) → Derivation V × Derivation V
  | [] => (π₁, π₂)
  | (D, τ) :: Ps =>
    let r := TC0SubExp.PTK.count_thr_append.gen σ As v π₁ π₂ Ps
    if τ then
      wblockCount_cons_true.gen D (Ps.map Prod.fst ++ As) (v + Ps.countP (·.2)) (σ (D, τ))
        r.1 r.2
    else
      wblockCount_cons_false.gen D (Ps.map Prod.fst ++ As) (v + Ps.countP (·.2)) (σ (D, τ))
        r.1 r.2

/-- `PTK.Derives.count_thr_append` with the generator named: a conjunction, realized by the
two members of a pair. -/
theorem _root_.TC0SubExp.PTK.Realizes.count_thr_append {σ : Formula V × Bool → Derivation V}
    {π₁ π₂ : Derivation V} [DecidableEq V] {hyps : Set (Sequent V)}
    (Ps : List (Formula V × Bool)) (As : List (Formula V)) {v d t s₁ s₂ S : ℕ}
    (hPs : ∀ p ∈ Ps, Realizes (σ p) hyps d t (if p.2 then [] ⟹ [p.1] else [p.1] ⟹ []))
    (h₁ : Realizes π₁ hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Realizes π₂ hyps d s₂ ([thr (v + 1) As] ⟹ []))
    (hd : depthList (Ps.map Prod.fst ++ As) + 1 ≤ d)
    (hS : sizeList (Ps.map Prod.fst ++ As) ≤ S) :
    Realizes (count_thr_append.gen σ As v π₁ π₂ Ps).1 hyps d
        (s₁ + Ps.length * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (v + Ps.countP (·.2)) (Ps.map Prod.fst ++ As)]) ∧
      Realizes (count_thr_append.gen σ As v π₁ π₂ Ps).2 hyps d
        (s₂ + Ps.length * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (v + Ps.countP (·.2) + 1) (Ps.map Prod.fst ++ As)] ⟹ []) := by
  induction Ps with
  | nil => simpa [count_thr_append.gen] using ⟨h₁, h₂⟩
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
      have key := wblockCount_cons_true_realizes D (Ps.map Prod.fst ++ As) (by simpa using hD)
        ih₁ ih₂ hd0 hS0
      rw [hc, hlen, ← Nat.add_assoc v, ← Nat.add_assoc s₁, ← Nat.add_assoc s₂]
      exact key
    | false =>
      have hc : ((D, false) :: Ps).countP (·.2) = Ps.countP (·.2) := by simp
      have key := wblockCount_cons_false_realizes D (Ps.map Prod.fst ++ As)
        (by simpa using hD) ih₁ ih₂ hd0 hS0
      rw [hc, hlen, ← Nat.add_assoc s₁, ← Nat.add_assoc s₂]
      exact key

example : type_of% @Derives.count_thr_append.{u} := by
  intro V hyps Ps As v d t s₁ s₂ S hPs h₁ h₂ hd hS
  classical
  choose σ hσ using fun p (hp : p ∈ Ps) => (hPs p hp).exists_realizes
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (Realizes.count_thr_append (σ := fun p => if hp : p ∈ Ps then σ p hp else []) Ps As
    (fun p hp => by simpa [hp] using hσ p hp) h₁ h₂ hd hS).imp Realizes.derives
    Realizes.derives

/-- The generator of `PTK.Derives.count_thr_wblock`: `count_thr_append.gen` on the paired
weighted block, the realizer of an entry found by `mapLookup.gen`. -/
def _root_.TC0SubExp.PTK.count_thr_wblock.gen [DecidableEq V] (X : BitSeq V) (a b ξ : ℕ)
    (As : List (Formula V)) (v : ℕ) (σ : ℕ → Derivation V) (π₁ π₂ : Derivation V) :
    Derivation V × Derivation V :=
  count_thr_append.gen (mapLookup.gen (List.range b) (fun j => (X (a + j), ξ.testBit j)) σ) As v
    π₁ π₂ (wblockCountPairs X a b ξ)

/-- `PTK.Derives.count_thr_wblock` with the generator named: a conjunction, realized by the
two members of a pair. -/
theorem _root_.TC0SubExp.PTK.Realizes.count_thr_wblock {σ : ℕ → Derivation V}
    {π₁ π₂ : Derivation V} [DecidableEq V] {hyps : Set (Sequent V)} (X : BitSeq V)
    (a b ξ : ℕ) (As : List (Formula V)) {v d t s₁ s₂ S m : ℕ} (hξ : ξ < 2 ^ b)
    (hX : ∀ j < b,
      Realizes (σ j) hyps d t (if ξ.testBit j then [] ⟹ [X (a + j)] else [X (a + j)] ⟹ []))
    (h₁ : Realizes π₁ hyps d s₁ ([] ⟹ [thr v As]))
    (h₂ : Realizes π₂ hyps d s₂ ([thr (v + 1) As] ⟹ []))
    (hd : depthList (wblock X a b ++ As) + 1 ≤ d) (hS : sizeList (wblock X a b ++ As) ≤ S)
    (hm : 2 ^ b ≤ m) :
    Realizes (count_thr_wblock.gen X a b ξ As v σ π₁ π₂).1 hyps d
        (s₁ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([] ⟹ [thr (v + ξ) (wblock X a b ++ As)]) ∧
      Realizes (count_thr_wblock.gen X a b ξ As v σ π₁ π₂).2 hyps d
        (s₂ + m * (t + 48 * (S + 1) ^ 3 + 15 * (2 * S + 3)))
        ([thr (v + ξ + 1) (wblock X a b ++ As)] ⟹ []) := by
  have key := Realizes.count_thr_append (wblockCountPairs X a b ξ) As (v := v) (t := t)
    (S := S)
    (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := mem_wblockCountPairs hp
      exact realizes_mapLookup (P := fun p : Formula V × Bool =>
          if p.2 then [] ⟹ [p.1] else [p.1] ⟹ [])
        (fun i hi => hX i (List.mem_range.1 hi))
        (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
    h₁ h₂ (by rwa [map_fst_wblockCountPairs]) (by rwa [map_fst_wblockCountPairs])
  rw [map_fst_wblockCountPairs, countP_wblockCountPairs, Nat.mod_eq_of_lt hξ,
    length_wblockCountPairs] at key
  have hlen : 2 ^ b - 1 ≤ m := by omega
  exact ⟨key.1.mono_bounds le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _),
    key.2.mono_bounds le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)⟩

example : type_of% @Derives.count_thr_wblock.{u} := by
  intro V hyps X a b ξ As v d t s₁ s₂ S m hξ hX h₁ h₂ hd hS hm
  classical
  choose σ hσ using fun j (hj : j < b) => (hX j hj).exists_realizes
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (Realizes.count_thr_wblock (σ := fun j => if hj : j < b then σ j hj else []) X a b ξ As
    hξ (fun j hj => by simpa [hj] using hσ j hj) h₁ h₂ hd hS hm).imp Realizes.derives
    Realizes.derives

end WblockCount

/-- `wblockCountLaw_derivable` with the derivations named: a pack with a constant in front. -/
def wblockCountLaw.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → List (Formula V) → ℕ →
        List (Derivation V) //
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (a b ξ : ℕ)
        (As : List (Formula V)) (v M e : ℕ),
        ξ < 2 ^ b → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
        (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) →
          (wblockCountLaw X a b ξ As v).Realized (ρ V X a b ξ As v) (e + 6)
            (c * ((As.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ X a b ξ As v M e hξ hAs hX => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = As.length + 2 ^ b := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hℓ : As.length ≤ m := by omega
      have hb : 2 ^ b ≤ m := by omega
      let H : Set (Sequent V) := {H | H ∈ (wblockCountLaw X a b ξ As v).hyps}
      have bL := exactCover_list_bdd (wblockCount_list_bdd hAs hX)
        (wblockCount_length_le X a b As hm.ge)
      have bT := fun j => exactCover_thr_bdd hAs hℓ j
      have hXeq : RealizesEach _ H (e + 6) _
          (BitSeq.eqSeqs (BitSeq.shift a X) (BitSeq.ofNat ξ) b) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hP => List.mem_append_left _ hP)
          (wblockCount_bounded_shift hX) (wblockCount_bounded_ofNat ξ b M e)).mono_depth
      have h₁ : Realizes _ H (e + 6) (m * M + 2) ([] ⟹ [thr v As]) :=
        Realizes.hyp_le (by simp [H, wblockCountLaw])
          (by
            have := bT v
            seq_arith)
          (by
            have := bT v
            seq_arith)
      have h₂ : Realizes _ H (e + 6) (m * M + 2) ([thr (v + 1) As] ⟹ []) :=
        Realizes.hyp_le (by simp [H, wblockCountLaw])
          (by
            have := bT (v + 1)
            seq_arith)
          (by
            have := bT (v + 1)
            seq_arith)
      have hXj : ∀ j < b, Realizes _ H (e + 6) _
          (if ξ.testBit j then [] ⟹ [X (a + j)] else [X (a + j)] ⟹ []) := fun j hj =>
        Realizes.count_of_iff_ofNat (hXeq.eqSeqs_bit hj) (by omega)
      have key := Realizes.count_thr_wblock X a b ξ As (S := m * M) (m := m) hξ hXj h₁ h₂
        (by omega) bL.1 hb
      have fin := RealizesEach.cons key.1 (RealizesEach.single key.2)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `wblockCountLaw.pack`. -/
def wblockCountLaw.gen (V : Type u) [DecidableEq V] (X : BitSeq V) (a b ξ : ℕ)
    (As : List (Formula V)) (v : ℕ) : List (Derivation V) :=
  (wblockCountLaw.pack).1 V X a b ξ As v

/-- `wblockCountLaw_derivable` with the generator named. -/
@[blueprint "uni:wblockcountlaw-realized"
  (statement := /-- The statement `wblockCountLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it. -/)]
theorem wblockCountLaw_realized :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (a b ξ : ℕ) (As : List (Formula V))
      (v M e : ℕ), ξ < 2 ^ b → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) →
        (wblockCountLaw X a b ξ As v).Realized (wblockCountLaw.gen V X a b ξ As v) (e + 6)
          (c * ((As.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (wblockCountLaw.pack).2

/-- The statement of the library, `wblockCountLaw_derivable`, from the pack. -/
theorem wblockCountLaw' : type_of% @TC0SubExp.ArithImpl.wblockCountLaw_derivable.{u} := by
  classical
  obtain ⟨c, hc⟩ := wblockCountLaw_realized
  exact ⟨c, fun X a b ξ As v M e h1 h2 h3 => (hc X a b ξ As v M e h1 h2 h3).derivable⟩

/-! ### Addition of constants -/

section OfNatAdd

variable {V : Type u}

/-- `PTK.Derives.count_of_closed` with the generator named: the evaluation of the closed
formula (`evalGenFlat` at the empty list of variables), the same generator in both cases. -/
theorem _root_.TC0SubExp.PTK.Realizes.count_of_closed [DecidableEq V] {hyps : Set (Sequent V)}
    {C : Formula V} (hC : C.vars = []) (σ : V → Bool) {p : Prop} [Decidable p]
    (hp : C.eval σ = true ↔ p) {M d : ℕ} (hM : C.size ≤ M) (hd : C.depth ≤ d) (hd1 : 1 ≤ d) :
    Realizes (evalGenFlat σ [] C) hyps d (78 * M ^ 5) (if p then [] ⟹ [C] else [C] ⟹ []) := by
  have hsub : C.vars ⊆ [] := by rw [hC]
  have hpow : 78 * C.size ^ 5 * (([] : List V).length + 1) ≤ 78 * M ^ 5 := by
    simpa using Nat.mul_le_mul_left 78 (Nat.pow_le_pow_left hM 5)
  split
  · next h =>
    exact (Realizes.eval_true_flat (hyps := hyps) σ [] hsub (hp.2 h)).mono_bounds
      (max_le hd hd1)
      hpow
  · next h =>
    have h' : C.eval σ = false := by
      rw [← Bool.not_eq_true]
      exact fun hc => h (hp.1 hc)
    exact (Realizes.eval_false_flat (hyps := hyps) σ [] hsub h').mono_bounds (max_le hd hd1)
      hpow

example : type_of% @Derives.count_of_closed.{u} := by
  intro V hyps C hC σ p _ hp M d hM hd hd1
  classical
  exact (Realizes.count_of_closed hC σ hp hM hd hd1).derives

end OfNatAdd

/-- `ofNatAddLaw_derivable` with the derivations named: a pack with a constant in front. The
proof is the proof of the library after renaming. -/
def ofNatAddLaw.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → List (Derivation V) //
      ∃ c' : ℕ, ∀ (V : Type u) [DecidableEq V] (a c n : ℕ),
          (ofNatAddLaw V a c n).Realized (ρ V a c n) 10 (c' * (n + 1) ^ c')} :=
  ⟨_, by
    refine PolyBdd.elim (f := ?f) ?hf fun c' hc => ⟨c', fun V _ a c n => ?main⟩
    case main =>
      obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 0 := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl
        ((hc n M).trans (le_of_eq (by rw [hM, Nat.zero_add, Nat.mul_one])))
      let H : Set (Sequent V) := {H | H ∈ (ofNatAddLaw V a c n).hyps}
      let σ : V → Bool := fun _ => false
      have bU := bounded_uadd (ofNatAdd_bounded_ofNat (V := V) a n) (ofNatAdd_bounded_ofNat c n)
      have bC := size_depth_carry_le (ofNatAdd_bounded_ofNat (V := V) a n)
        (ofNatAdd_bounded_ofNat c n) (le_refl n)
      have hbit : ∀ i < n, RealizesEach _ H 10 _
          (Formula.iffSeqs (uadd (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) i)
            ((BitSeq.ofNat (a + c) : BitSeq V) i)) := fun i hi =>
        RealizesEach.count_iff_ofNat (M := 12 * (1 + 1) * n ^ 2 + 1)
          (Realizes.count_of_closed (M := 12 * (1 + 1) * n ^ 2 + 1) (ofNatAdd_vars_uadd a c i) σ
            (by rw [ofNatAdd_eval_uadd]) ((bU i hi).1.trans (Nat.le_succ _))
            ((bU i hi).2.trans (by omega)) (by omega))
          ⟨(bU i hi).1.trans (Nat.le_succ _), (bU i hi).2.trans (by omega)⟩ (by omega)
          (by omega)
      have hcarry : Realizes _ H 10 _
          (if 2 ^ n ≤ a % 2 ^ n + c % 2 ^ n then
            [] ⟹ [carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n]
          else [carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n] ⟹ []) :=
        Realizes.count_of_closed (ofNatAdd_vars_carry a c n) σ (ofNatAdd_eval_carry σ a c n)
          bC.1 (bC.2.trans (by omega)) (by omega)
      have fin := (RealizesEach.eqSeqs hbit).append (RealizesEach.single hcarry)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `ofNatAddLaw.pack`. -/
def ofNatAddLaw.gen (V : Type u) [DecidableEq V] (a c n : ℕ) : List (Derivation V) :=
  (ofNatAddLaw.pack).1 V a c n

/-- `ofNatAddLaw_derivable` with the generator named. -/
@[blueprint "uni:ofnataddlaw-realized"
  (statement := /-- The statement `ofNatAddLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it. -/)]
theorem ofNatAddLaw_realized :
    ∃ c' : ℕ, ∀ (V : Type u) [DecidableEq V] (a c n : ℕ),
        (ofNatAddLaw V a c n).Realized (ofNatAddLaw.gen V a c n) 10 (c' * (n + 1) ^ c') :=
  (ofNatAddLaw.pack).2

/-- The statement of the library, `ofNatAddLaw_derivable`, from the pack. -/
theorem ofNatAddLaw' : type_of% @TC0SubExp.ArithImpl.ofNatAddLaw_derivable.{u} := by
  classical
  obtain ⟨c, hc⟩ := ofNatAddLaw_realized
  exact ⟨c, fun V a c n => (hc V a c n).derivable⟩

/-! ### Tallies add -/

section TallyAdd

variable {V : Type u}

/-- The generator of `tallyAdd_cover_derives`: the derivation of the valid cover law of the
abstract minterms, with the bits of the block substituted. Flat (part E): the pilot's
small-tautology generator on the atoms `0, …, b - 1` in `ℕ`, substituted
(`tallyAddCoverFlat.gen`, `Pilot/FlatTools.lean`); no tautology generator. -/
def tallyAdd_cover.gen (X : BitSeq V) (a b : ℕ) : Derivation V :=
  tallyAddCoverFlat.gen X a b

/-- `tallyAdd_cover_derives` with the generator named
(`tallyAdd_cover_realizes_flat`). -/
theorem tallyAdd_cover_realizes {hyps : Set (Sequent V)} {X : BitSeq V} {a b m M e : ℕ}
    (hX : ∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) (hb : 2 ^ b ≤ m) :
    Realizes (tallyAdd_cover.gen X a b) hyps (e + 4)
      (m * (2866 * (m * (2 * m + 1) + 1 + m + 1) ^ 6) * (M + 1))
      ([] ⟹ (List.range (2 ^ b)).map (tallyAddMinterm X a b)) :=
  tallyAdd_cover_realizes_flat hX hb

example : type_of% @tallyAdd_cover_derives.{u} := fun hX hb =>
  (tallyAdd_cover_realizes hX hb).derives

/-- `PTK.Derives.count_of_literal` with the generator named: for a negative literal, a cut
with `¬A, A ⟹`. -/
theorem _root_.TC0SubExp.PTK.Realizes.count_of_literal {π : Derivation V}
    {hyps : Set (Sequent V)} {A : Formula V} {τ : Bool} {d s M : ℕ}
    (h : Realizes π hyps d s ([] ⟹ [if τ then A else neg A]))
    (hA : A.size ≤ M) (hd : A.depth + 1 ≤ d) :
    Realizes (if τ then π else cutAppendLe.gen (neg A) [] [A] [] [] π (negAxLeft.gen A)) hyps d
      (4 * (s + (4 * M + 3))) (if τ then [] ⟹ [A] else [A] ⟹ []) := by
  cases τ with
  | true =>
    have h' : Realizes π hyps d s ([] ⟹ [A]) := by simpa using h
    simpa using h'.mono_bounds le_rfl (by omega)
  | false =>
    have h' : Realizes π hyps d s ([] ⟹ [neg A]) := by simpa using h
    have n0 : Realizes (negAxLeft.gen A) hyps d (4 * M + 3) ([neg A, A] ⟹ []) :=
      (Realizes.neg_ax_left A).mono_bounds hd (by omega)
    simpa using h'.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [A]) (Δ₂ := []) n0

/-- `tallyAdd_take_derives` with the generator named: the given realizer below `b`, the
initial sequent `⊥ ⟹` above. -/
theorem tallyAdd_take_realizes {σ : ℕ → Derivation V}
    {hyps : Set (Sequent V)} {X : BitSeq V} {a b ξ d t : ℕ} (hξ : ξ < 2 ^ b) (hd : 1 ≤ d)
    (hXj : ∀ j < b,
      Realizes (σ j) hyps d t (if ξ.testBit j then [] ⟹ [X (a + j)] else [X (a + j)] ⟹ []))
    (i : ℕ) :
    Realizes (if i < b then σ i else rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ [])) hyps d
      (t + 2)
      (if ξ.testBit i then [] ⟹ [BitSeq.take b (BitSeq.shift a X) i]
        else [BitSeq.take b (BitSeq.shift a X) i] ⟹ []) := by
  by_cases hi : i < b
  · have e : BitSeq.take b (BitSeq.shift a X) i = X (a + i) := by
      simp [BitSeq.take, BitSeq.shift, hi]
    rw [e]
    simp only [hi, ↓reduceIte]
    exact (hXj i hi).mono_bounds le_rfl (Nat.le_add_right _ _)
  · have e : BitSeq.take b (BitSeq.shift a X) i = Formula.bot := by simp [BitSeq.take, hi]
    have hbit : ξ.testBit i = false :=
      Nat.testBit_lt_two_pow (hξ.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))
    rw [e, hbit]
    simp only [hi, ↓reduceIte]
    simpa using (Realizes.bot_nil (hyps := hyps) (V := V)).mono_bounds hd (Nat.le_add_left 2 t)

/-- `tallyAdd_carry_false` with the generator named: the last realizer. -/
theorem tallyAdd_carry_false_realizes {πs : List (Derivation V)}
    {hyps : Set (Sequent V)} {a c n d s : ℕ}
    (h : RealizesEach πs hyps d s (ofNatAddLaw V a c n).concl)
    (hnc : ¬ 2 ^ n ≤ a % 2 ^ n + c % 2 ^ n) :
    Realizes ((πs.drop (2 * n)).headD []) hyps d s
      ([carry (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n] ⟹ []) := by
  have h' := h.right.head
  rw [BitSeq.length_eqSeqs] at h'
  split at h'
  · next hc => exact absurd hc hnc
  · exact h'

example : type_of% @Derives.count_of_literal.{u} := by
  intro V hyps A τ d s M h hA hd
  obtain ⟨_, h⟩ := h.exists_realizes
  exact (Realizes.count_of_literal h hA hd).derives

example : type_of% @tallyAdd_take_derives.{u} := by
  intro V hyps X a b ξ d t hξ hd hXj i
  choose σ hσ using fun j (hj : j < b) => (hXj j hj).exists_realizes
  exact (tallyAdd_take_realizes (σ := fun j => if hj : j < b then σ j hj else []) hξ hd
    (fun j hj => by simpa [hj] using hσ j hj) i).derives

example : type_of% @tallyAdd_carry_false.{u} := by
  intro V hyps a c n d s h hnc
  obtain ⟨_, h⟩ := h.exists_realizesEach
  exact (tallyAdd_carry_false_realizes h hnc).derives

end TallyAdd

/-- `tallyAdd_case_derivesEach` with the derivations named: a pack with a constant in front.
The generator takes the state `(v, ξ)` of the window besides the data of the conclusion. -/
def tallyAdd_case.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List (Formula V) → BitSeq V → ℕ → ℕ → ℕ → ℕ →
        List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (As : List (Formula V))
        (X : BitSeq V) (a b v ξ m M e : ℕ),
        As.length + 2 ^ b ≤ 2 ^ (2 * b) → As.length + 2 ^ b ≤ m →
        (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
        (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) → v < As.length + 1 →
        ξ < 2 ^ b → ([] ⟹ [Formula.exact v As]) ∈ hyps →
        ([] ⟹ [tallyAddMinterm X a b ξ]) ∈ hyps →
          RealizesEach (ρ V As X a b v ξ) hyps (e + 22) (c * ((m + 1) * (M + 1)) ^ c)
            (tallyAddLaw As X a b).concl} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₂, h₂⟩ := tallyValLaw_realized.{u} hτ
    obtain ⟨c₄, h₄⟩ := ofNatAddLaw_realized.{u}
    obtain ⟨c₅, h₅⟩ := uaddCongrLaw_realized.{u} hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ H As X a b v ξ m M e hcap hm hAs hX hv hξ hE hμ =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      have hℓ : As.length ≤ m := by omega
      have hb : 2 ^ b ≤ m := by omega
      have hbm : 2 * b ≤ 2 * m := tallyAdd_two_mul_le hb
      have hb' : b ≤ m := by omega
      have bE := exactCover_exact_bdd hAs hℓ v
      have bW := wblockCount_list_bdd hAs hX
      have bWl := wblockCount_length_le X a b As hm
      have bL' := exactCover_list_bdd bW bWl
      have bμ := tallyAdd_minterm_bdd hX hb' ξ
      have hEx : Realizes _ H (e + 22) (2 * (m * M) + 4 + 1) ([] ⟹ [Formula.exact v As]) :=
        Realizes.hyp_le hE (by seq_arith) (by seq_arith)
      have hMu : Realizes _ H (e + 22) (m * (M + 1) + 1 + 1)
          ([] ⟹ [tallyAddMinterm X a b ξ]) :=
        Realizes.hyp_le hμ (by seq_arith) (by seq_arith)
      have hCnt : RealizesEach _ H (e + 22) _ [[] ⟹ [thr v As], [thr (v + 1) As] ⟹ []] :=
        Law.realizes_step_of_abstract (hτ _) _ tallyAddExactLaw_valid (k := 4) (by decide) _
          (tallyAddExactLaw_subst (thr v As) (thr (v + 1) As))
          (exactCover_atoms hAs hℓ v (v + 1)) (by omega) (RealizesEach.single hEx)
      have hXj : ∀ j < b, Realizes _ H (e + 22) _
          (if ξ.testBit j then [] ⟹ [X (a + j)] else [X (a + j)] ⟹ []) := fun j hj =>
        Realizes.count_of_literal (M := M)
          (hMu.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
            (Δ₂ := [if ξ.testBit j then X (a + j) else neg (X (a + j))])
            (Realizes.and_elim_le (N := m * (M + 1) + 1)
              (List.mem_map.2 ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩) (bμ.2.trans (by omega))
              bμ.1))
          (hX j hj).1 ((Nat.succ_le_succ (hX j hj).2).trans (by omega))
      have hTv : RealizesEach _ H (e + 22) _
          (BitSeq.eqSeqs (tally As) (BitSeq.ofNat v) (2 * b)) :=
        ((h₂ As v (2 * b) M e hAs).of_le le_rfl
          (polyBound_mono (n' := 3 * m) (by omega) le_rfl)).apply (r := 2) (by omega)
          (length_tallyValLaw_hyps As v (2 * b)) hCnt
      have hxξ : RealizesEach _ H (e + 22) _
          (BitSeq.eqSeqs (BitSeq.take b (BitSeq.shift a X)) (BitSeq.ofNat ξ) (2 * b)) :=
        RealizesEach.eqSeqs fun i _ =>
          RealizesEach.count_iff_ofNat (M := M + 1)
            (tallyAdd_take_realizes hξ (by omega) hXj i)
            (bdd_mono (tallyAdd_take_bdd hX i)) (by omega) (by omega)
      have key := Realizes.count_thr_wblock X a b ξ As (S := m * M) (m := m) hξ hXj
        hCnt.head hCnt.tail.head (by omega) bL'.1 hb
      have hT'v : RealizesEach _ H (e + 22) _
          (BitSeq.eqSeqs (tally (wblock X a b ++ As)) (BitSeq.ofNat (v + ξ)) (2 * b)) :=
        ((h₂ (wblock X a b ++ As) (v + ξ) (2 * b) M e bW).of_le le_rfl
          (polyBound_mono (n' := 3 * m) (by omega) le_rfl)).apply (r := 2) (by omega)
          (length_tallyValLaw_hyps _ (v + ξ) (2 * b))
          (RealizesEach.cons key.1 (RealizesEach.single key.2))
      have hcong := ((h₅ (tally As) (BitSeq.ofNat v) (BitSeq.take b (BitSeq.shift a X))
        (BitSeq.ofNat ξ) (2 * b) (m * (2 * (m * M) + 4) + 1 + M) (e + 4)
        (tallyAdd_bounded_tally hAs hℓ (2 * b)) (ofNatAdd_bounded_ofNat v (2 * b)).mono_bdd
        (tallyAdd_bounded_take hX (2 * b) m) (ofNatAdd_bounded_ofNat ξ (2 * b)).mono_bdd).of_le
        le_rfl (polyBound_mono (n' := 2 * m) hbm le_rfl)).apply (r := 4 * (2 * m))
        (D := e + 22) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ hbm) (hTv.append hxξ)
      have hconst : RealizesEach _ H (e + 22) (c₄ * (2 * m + 1) ^ c₄)
          (ofNatAddLaw V v ξ (2 * b)).concl :=
        ((h₄ V v ξ (2 * b)).of_le (by omega)
          (Nat.mul_le_mul_left c₄ (Nat.pow_le_pow_left (by omega) c₄))).apply_nil rfl
      have hcarry0 := tallyAdd_carry_false_realizes hconst (tallyAdd_no_carry hcap hv hξ)
      have hsum := (hcong.left.eqSeqs_trans hconst.left).eqSeqs_trans hT'v.eqSeqs_symm
      have hcarry := hcong.right.iff_mp.cut_append_le
        (Γ₁ := [carry (tally As) (BitSeq.take b (BitSeq.shift a X)) (2 * b)]) (Δ₁ := [])
        (Γ₂ := []) (Δ₂ := []) hcarry0
      have fin := hsum.append (RealizesEach.single hcarry)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `tallyAdd_case.pack`. -/
def tallyAdd_case.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (As : List (Formula V)) (X : BitSeq V) (a b v ξ : ℕ) : List (Derivation V) :=
  (tallyAdd_case.pack τ κ).1 V As X a b v ξ

/-- `tallyAdd_case_derivesEach` with the generator named. -/
@[blueprint "uni:tallyadd-case-realized"
  (statement := /-- The statement `tallyAdd\_case\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and
    of the state of the window, not of its bounds, realizes it, relative to the generators that
    are its parameters. -/)]
theorem tallyAdd_case_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (As : List (Formula V))
      (X : BitSeq V) (a b v ξ m M e : ℕ),
      As.length + 2 ^ b ≤ 2 ^ (2 * b) → As.length + 2 ^ b ≤ m →
      (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) → v < As.length + 1 →
      ξ < 2 ^ b → ([] ⟹ [Formula.exact v As]) ∈ hyps →
      ([] ⟹ [tallyAddMinterm X a b ξ]) ∈ hyps →
        RealizesEach (tallyAdd_case.gen τ κ V As X a b v ξ) hyps (e + 22)
          (c * ((m + 1) * (M + 1)) ^ c) (tallyAddLaw As X a b).concl :=
  (tallyAdd_case.pack τ κ).2 hτ hκ

/-- The statement of the library, `tallyAdd_case_derivesEach`, from the pack. -/
theorem tallyAdd_case' : type_of% @TC0SubExp.ArithImpl.tallyAdd_case_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := tallyAdd_case_realizesEach hτ hκ
  exact ⟨c, fun hyps As X a b v ξ m M e h1 h2 h3 h4 h5 h6 h7 h8 =>
    (hc hyps As X a b v ξ m M e h1 h2 h3 h4 h5 h6 h7 h8).derivesEach⟩

/-- `tallyAddLaw_derivable` with the derivations named: a pack with a constant in front. -/
def tallyAddLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List (Formula V) → BitSeq V → ℕ → ℕ →
        List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (As : List (Formula V)) (X : BitSeq V)
        (a b M e : ℕ),
        As.length + 2 ^ b ≤ 2 ^ (2 * b) → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
        (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) →
          (tallyAddLaw As X a b).Realized (ρ V As X a b) (e + 22)
            (c * ((As.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := exactCoverLaw_realized.{u} hτ
    obtain ⟨c₀, h₀⟩ := tallyAdd_case_realizesEach.{u} hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ As X a b M e hcap hAs hX => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = As.length + 2 ^ b := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hℓ : As.length ≤ m := hm ▸ Nat.le_add_right _ _
      have hb : 2 ^ b ≤ m := hm ▸ Nat.le_add_left _ _
      have hb' : b ≤ m := (Nat.lt_two_pow_self).le.trans hb
      let H : Set (Sequent V) := {H | H ∈ (tallyAddLaw As X a b).hyps}
      have cov₁ : Realizes _ H (e + 22) _
          ([] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As) :=
        (((h₁ As M e hAs).of_le (by omega) (polyBound_mono hℓ le_rfl)).apply_nil rfl).head
      have cov₂ : Realizes _ H (e + 22) _
          ([] ⟹ (List.range (2 ^ b)).map (tallyAddMinterm X a b)) :=
        (tallyAdd_cover_realizes hX hb).mono_depth
      have fin := RealizesEach.by_cases_range₂ (fun v => Formula.exact v As)
        (tallyAddMinterm X a b) cov₁ cov₂
        (fun v hv ξ hξ => h₀ _ As X a b v ξ m M e hcap hm.ge hAs hX hv hξ
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _))
        (Nat.succ_pos _) (Nat.two_pow_pos b) (m₁ := m + 1) (m₂ := m) (by omega) hb
        (M := 2 * (m * M) + 4 + (m * (M + 1) + 1))
        (fun v _ => (exactCover_exact_bdd hAs hℓ v).1.trans (by omega))
        (fun ξ _ => (tallyAdd_minterm_bdd hX hb' ξ).1.trans (by omega))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `tallyAddLaw.pack`. -/
def tallyAddLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (As : List (Formula V)) (X : BitSeq V) (a b : ℕ) : List (Derivation V) :=
  (tallyAddLaw.pack τ κ).1 V As X a b

/-- `tallyAddLaw_derivable` with the generator named. -/
@[blueprint "uni:tallyaddlaw-realized"
  (statement := /-- The statement `tallyAddLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem tallyAddLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (As : List (Formula V)) (X : BitSeq V)
      (a b M e : ℕ),
      As.length + 2 ^ b ≤ 2 ^ (2 * b) → (∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e) →
      (∀ j < b, (X (a + j)).size ≤ M ∧ (X (a + j)).depth ≤ e) →
        (tallyAddLaw As X a b).Realized (tallyAddLaw.gen τ κ V As X a b) (e + 22)
          (c * ((As.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (tallyAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `tallyAddLaw_derivable`, from the pack. -/
theorem tallyAddLaw' : type_of% @TC0SubExp.ArithImpl.tallyAddLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := tallyAddLaw_realized hτ hκ
  exact ⟨c, fun As X a b M e h1 h2 h3 => (hc As X a b M e h1 h2 h3).derivable⟩

end ArithImpl

end TC0SubExp
