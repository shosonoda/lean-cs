import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.MulLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsList

/-!
# The derivations of `ArithImpl/MulLawsUnsigned.lean` named

The twin of `TC0SubExp/ArithImpl/MulLawsUnsigned.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the
statement with the generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming
(completed by hand where needed).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `umulZero_ppList_flatMap_derivesEach` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations
named: a pack without a constant, proved by porting the proof of the library. -/
def umulZero_ppList_flatMap.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → (BitSeq V → List (Sequent V)) →
         (ℕ → List (Derivation V)) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s B : ℕ} {X Y : BitSeq V}
        {F : BitSeq V → List (Sequent V)} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
        (_h : ∀ j, j < B → RealizesEach (π₁ j) hyps d s (F (scaleSeq (X j) j Y))),
          RealizesEach (ρ V B X Y F π₁) hyps d s ((ppList B X Y).flatMap F)} :=
  ⟨fun _ _ B _ _ _ π₁ => (List.range B).reverse.flatMap π₁, fun {V hyps d s B X Y F π₁} _ h => by
    have := realizesEach_flatMap (hyps := hyps) (d := d) (s := s) (List.range B).reverse
      (F := fun j => F (scaleSeq (X j) j Y)) (σ := π₁)
      (fun j hj => h j (List.mem_range.1 (List.mem_reverse.1 hj)))
    rwa [ppList, BitSeq.revList, ← List.map_reverse, List.flatMap_map]⟩

/-- The generator of `umulZero_ppList_flatMap.pack`. -/
def umulZero_ppList_flatMap.gen (V : Type u) [DecidableEq V] (B : ℕ) (X Y : BitSeq V)
    (F : BitSeq V → List (Sequent V)) (π₁ : ℕ → List (Derivation V)) :
    List (Derivation V) :=
  (umulZero_ppList_flatMap.pack).1 V B X Y F π₁

/-- `umulZero_ppList_flatMap_derivesEach` with the generator named. -/
@[blueprint "uni:umulzero-pplist-flatmap-realized"
  (statement := /-- The statement `umulZero\_ppList\_flatMap\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulZero_ppList_flatMap_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s B : ℕ} {X Y : BitSeq V}
      {F : BitSeq V → List (Sequent V)} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
      (_h : ∀ j, j < B → RealizesEach (π₁ j) hyps d s (F (scaleSeq (X j) j Y))),
        RealizesEach (umulZero_ppList_flatMap.gen V B X Y F π₁) hyps d s
          ((ppList B X Y).flatMap F) :=
  (umulZero_ppList_flatMap.pack).2

/-- The statement of the library, `umulZero_ppList_flatMap_derivesEach`, from the pack. -/
theorem umulZero_ppList_flatMap' :
    type_of% @TC0SubExp.ArithImpl.umulZero_ppList_flatMap_derivesEach.{u} := by
  classical
  intro V hyps d s B X Y F h
  choose! π₁' h' using fun u1 u2 => (h u1 u2).exists_realizesEach
  exact ((umulZero_ppList_flatMap_realizesEach) h').derivesEach

/-- `umulCongr_zip_derivesEach` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a
pack without a constant. The proof is the proof of the library after renaming. -/
def umulCongr_zip.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → (ℕ → BitSeq V) → (ℕ → BitSeq V) →
         (ℕ → List (Derivation V)) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s B n : ℕ} {π₁ : ℕ → List (Derivation V)}
        [DecidableEq V] (b : ℕ) {F G : ℕ → BitSeq V}
        (_h : ∀ j, j < B → RealizesEach (π₁ j) hyps d s (BitSeq.eqSeqs (F j) (G j) n)),
          RealizesEach (ρ V B n b F G π₁) hyps d s
            (usumCongrLaw b (BitSeq.revList B F) (BitSeq.revList B G) n).hyps} :=
  ⟨fun _ _ B _ _ _ _ π₁ => (List.range B).reverse.flatMap π₁,
    fun {V hyps d s B n π₁} _ b {F G} h => by
    have := realizesEach_flatMap (hyps := hyps) (d := d) (s := s) (List.range B).reverse
      (F := fun j => BitSeq.eqSeqs (F j) (G j) n) (σ := π₁)
      (fun j hj => h j (List.mem_range.1 (List.mem_reverse.1 hj)))
    have hz : (usumCongrLaw b (BitSeq.revList B F) (BitSeq.revList B G) n).hyps =
        (List.range B).reverse.flatMap fun j => BitSeq.eqSeqs (F j) (G j) n := by
      have zs : ∀ l : List ℕ, l.zip l = l.map fun j => (j, j) := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => simp [ih]
      simp only [usumCongrLaw, BitSeq.revList, ← List.map_reverse, List.zip_map, zs,
        List.map_map, List.flatMap_map]
      rfl
    rwa [hz]⟩

/-- The generator of `umulCongr_zip.pack`. -/
def umulCongr_zip.gen (V : Type u) [DecidableEq V] (B n b : ℕ) (F G : ℕ → BitSeq V)
    (π₁ : ℕ → List (Derivation V)) :
    List (Derivation V) :=
  (umulCongr_zip.pack).1 V B n b F G π₁

/-- `umulCongr_zip_derivesEach` with the generator named. -/
@[blueprint "uni:umulcongr-zip-realized"
  (statement := /-- The statement `umulCongr\_zip\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulCongr_zip_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s B n : ℕ} {π₁ : ℕ → List (Derivation V)}
      [DecidableEq V] (b : ℕ) {F G : ℕ → BitSeq V}
      (_h : ∀ j, j < B → RealizesEach (π₁ j) hyps d s (BitSeq.eqSeqs (F j) (G j) n)),
        RealizesEach (umulCongr_zip.gen V B n b F G π₁) hyps d s
          (usumCongrLaw b (BitSeq.revList B F) (BitSeq.revList B G) n).hyps :=
  (umulCongr_zip.pack).2

/-- The statement of the library, `umulCongr_zip_derivesEach`, from the pack. -/
theorem umulCongr_zip' : type_of% @TC0SubExp.ArithImpl.umulCongr_zip_derivesEach.{u} := by
  classical
  intro V hyps d s B n b F G h
  choose! π₁' h' using fun u1 u2 => (h u1 u2).exists_realizesEach
  exact ((umulCongr_zip_realizesEach) b h').derivesEach

/-- `umulZeroLeft_scale_derives` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a
pack without a constant. The proof is the proof of the library after renaming. -/
def umulZeroLeft_scale.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → ℕ → BitSeq V → ℕ → Derivation V →
         Derivation V //
      (∀ q, IsTautGen (τ q)) →
      ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ : Derivation V} [DecidableEq V] (a : Formula V)
        (j : ℕ) (Y : BitSeq V) {i n M e D s : ℕ} (_ha : a.size ≤ M ∧ a.depth ≤ e)
        (_hY : BitSeq.Bounded Y n M e) (_hi : i < n) (_hD : e + 3 ≤ D)
        (_h : Realizes π₁ hyps D s ([a] ⟹ [])),
          Realizes (ρ V a j Y i π₁) hyps D
            ((umulZeroLeftBitLaw (var 0) (var 1) : Law (Fin 2)).stepConst * (s + M + 1) + 2)
            ([scaleSeq a j Y i] ⟹ [])} :=
  ⟨fun _ _ a j Y i π₁ =>
    if j ≤ i then
      (stepOfAbstract.gen τ (umulZeroLeftBitLaw (var 0) (var 1) : Law (Fin 2)) ![a, Y (i - j)]
        [π₁]).headD []
    else rule₀Le.gen ([(Formula.bot : Formula _)] ⟹ []),
  fun hτ {V hyps π₁ _} a j Y {i n M e D s} ha hY hi hD h => by
    by_cases hji : j ≤ i
    · rw [scaleSeq_of_le a Y hji]
      simp only [hji, ↓reduceIte]
      exact (((Law.realizes_step_of_abstract (hτ _) _ umulZeroLeftBitLaw_valid (k := 3)
        (by decide) _ (umulZeroLeftBitLaw_subst a (Y (i - j)))
        (umulZero_bit_atoms ha (hY (i - j) (by omega))) hD
        (RealizesEach.single h))).head).mono_bounds le_rfl (Nat.le_add_right _ _)
    · rw [scaleSeq_of_lt a Y (Nat.not_le.1 hji)]
      simp only [hji, ↓reduceIte]
      exact Realizes.bot_nil.mono_bounds (by omega) (Nat.le_add_left _ _)⟩

/-- The generator of `umulZeroLeft_scale.pack`. -/
def umulZeroLeft_scale.gen (τ : TautFam) (V : Type u) [DecidableEq V] (a : Formula V) (j : ℕ)
    (Y : BitSeq V) (i : ℕ) (π₁ : Derivation V) :
    Derivation V :=
  (umulZeroLeft_scale.pack τ).1 V a j Y i π₁

/-- `umulZeroLeft_scale_derives` with the generator named. -/
@[blueprint "uni:umulzeroleft-scale-realized"
  (statement := /-- The statement `umulZeroLeft\_scale\_derives` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulZeroLeft_scale_realizes {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ : Derivation V} [DecidableEq V] (a : Formula V)
      (j : ℕ) (Y : BitSeq V) {i n M e D s : ℕ} (_ha : a.size ≤ M ∧ a.depth ≤ e)
      (_hY : BitSeq.Bounded Y n M e) (_hi : i < n) (_hD : e + 3 ≤ D)
      (_h : Realizes π₁ hyps D s ([a] ⟹ [])),
        Realizes (umulZeroLeft_scale.gen τ V a j Y i π₁) hyps D
          ((umulZeroLeftBitLaw (var 0) (var 1) : Law (Fin 2)).stepConst * (s + M + 1) + 2)
          ([scaleSeq a j Y i] ⟹ []) :=
  (umulZeroLeft_scale.pack τ).2 hτ

/-- The statement of the library, `umulZeroLeft_scale_derives`, from the pack. -/
theorem umulZeroLeft_scale' : type_of% @TC0SubExp.ArithImpl.umulZeroLeft_scale_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  intro V hyps a j Y i n M e D s ha hY hi hD h
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((umulZeroLeft_scale_realizes hτ) a j Y ha hY hi hD h').derives

/-- `umulZeroRight_scale_derives` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a
pack without a constant. The proof is the proof of the library after renaming. -/
def umulZeroRight_scale.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → ℕ → BitSeq V → ℕ → Derivation V →
         Derivation V //
      (∀ q, IsTautGen (τ q)) →
      ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ : Derivation V} [DecidableEq V] (a : Formula V)
        (j : ℕ) (Y : BitSeq V) {i n M e D s : ℕ} (_ha : a.size ≤ M ∧ a.depth ≤ e)
        (_hY : BitSeq.Bounded Y n M e) (_hi : i < n) (_hD : e + 3 ≤ D)
        (_h : j ≤ i → Realizes π₁ hyps D s ([Y (i - j)] ⟹ [])),
          Realizes (ρ V a j Y i π₁) hyps D
            ((umulZeroRightBitLaw (var 0) (var 1) : Law (Fin 2)).stepConst * (s + M + 1) + 2)
            ([scaleSeq a j Y i] ⟹ [])} :=
  ⟨fun _ _ a j Y i π₁ =>
    if j ≤ i then
      (stepOfAbstract.gen τ (umulZeroRightBitLaw (var 0) (var 1) : Law (Fin 2)) ![a, Y (i - j)]
        [π₁]).headD []
    else rule₀Le.gen ([(Formula.bot : Formula _)] ⟹ []),
  fun hτ {V hyps π₁ _} a j Y {i n M e D s} ha hY hi hD h => by
    by_cases hji : j ≤ i
    · rw [scaleSeq_of_le a Y hji]
      simp only [hji, ↓reduceIte]
      exact (((Law.realizes_step_of_abstract (hτ _) _ umulZeroRightBitLaw_valid (k := 3)
        (by decide) _ (umulZeroRightBitLaw_subst a (Y (i - j)))
        (umulZero_bit_atoms ha (hY (i - j) (by omega))) hD
        (RealizesEach.single (h hji)))).head).mono_bounds le_rfl (Nat.le_add_right _ _)
    · rw [scaleSeq_of_lt a Y (Nat.not_le.1 hji)]
      simp only [hji, ↓reduceIte]
      exact Realizes.bot_nil.mono_bounds (by omega) (Nat.le_add_left _ _)⟩

/-- The generator of `umulZeroRight_scale.pack`. -/
def umulZeroRight_scale.gen (τ : TautFam) (V : Type u) [DecidableEq V] (a : Formula V) (j : ℕ)
    (Y : BitSeq V) (i : ℕ) (π₁ : Derivation V) :
    Derivation V :=
  (umulZeroRight_scale.pack τ).1 V a j Y i π₁

/-- `umulZeroRight_scale_derives` with the generator named. -/
@[blueprint "uni:umulzeroright-scale-realized"
  (statement := /-- The statement `umulZeroRight\_scale\_derives` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulZeroRight_scale_realizes {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ : Derivation V} [DecidableEq V] (a : Formula V)
      (j : ℕ) (Y : BitSeq V) {i n M e D s : ℕ} (_ha : a.size ≤ M ∧ a.depth ≤ e)
      (_hY : BitSeq.Bounded Y n M e) (_hi : i < n) (_hD : e + 3 ≤ D)
      (_h : j ≤ i → Realizes π₁ hyps D s ([Y (i - j)] ⟹ [])),
        Realizes (umulZeroRight_scale.gen τ V a j Y i π₁) hyps D
          ((umulZeroRightBitLaw (var 0) (var 1) : Law (Fin 2)).stepConst * (s + M + 1) + 2)
          ([scaleSeq a j Y i] ⟹ []) :=
  (umulZeroRight_scale.pack τ).2 hτ

/-- The statement of the library, `umulZeroRight_scale_derives`, from the pack. -/
theorem umulZeroRight_scale' : type_of% @TC0SubExp.ArithImpl.umulZeroRight_scale_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  intro V hyps a j Y i n M e D s ha hY hi hD h
  choose! π₁' h' using fun u1 => (h u1).exists_realizes
  exact ((umulZeroRight_scale_realizes hτ) a j Y ha hY hi hD h').derives

/-- `umulCongr_scale_derivesEach` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a
pack without a constant. The proof is the proof of the library after renaming. -/
def umulCongr_scale.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → ℕ → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ π₂ : List (Derivation V)} [DecidableEq V]
        (a a' : Formula V) (j : ℕ) (Y Y' : BitSeq V) {n M e D s₁ s₂ : ℕ}
        (_ha : a.size ≤ M ∧ a.depth ≤ e) (_ha' : a'.size ≤ M ∧ a'.depth ≤ e)
        (_hY : BitSeq.Bounded Y n M e) (_hY' : BitSeq.Bounded Y' n M e) (_hD : e + 3 ≤ D)
        (_h₁ : RealizesEach π₁ hyps D s₁ (Formula.iffSeqs a a'))
        (_h₂ : RealizesEach π₂ hyps D s₂ (BitSeq.eqSeqs Y Y' n)),
          RealizesEach (ρ V a a' j Y Y' n π₁ π₂) hyps D
            (3 + (umulCongrBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).stepConst *
              (s₁ + s₂ + M + 1)) (BitSeq.eqSeqs (scaleSeq a j Y) (scaleSeq a' j Y') n)} :=
  ⟨fun _ _ a a' j Y Y' n π₁ π₂ =>
    (List.range n).flatMap fun i =>
      if i < j then [ax.gen (Formula.bot : Formula _), ax.gen (Formula.bot : Formula _)]
      else stepOfAbstract.gen τ
        (umulCongrBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4))
        ![a, a', Y (i - j), Y' (i - j)] (π₁ ++ (π₂.drop (2 * (i - j))).take 2),
  fun hτ {V hyps π₁ π₂ _} a a' j Y Y' {n M e D s₁ s₂} ha ha' hY hY' hD h₁ h₂ => by
    refine RealizesEach.eqSeqs_split (W := j)
      (σ₁ := fun _ => [ax.gen (Formula.bot : Formula V), ax.gen (Formula.bot : Formula V)])
      (σ₂ := fun i => stepOfAbstract.gen τ
        (umulCongrBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4))
        ![a, a', Y (i - j), Y' (i - j)] (π₁ ++ (π₂.drop (2 * (i - j))).take 2))
      (fun i _ hij => ?_) (fun i hi hji => ?_)
    · /-- Below the shift both bits are the formula $\bot$. -/
      rw [scaleSeq_of_lt a Y hij, scaleSeq_of_lt a' Y' hij]
      exact (RealizesEach.iffSeqs_refl_le (M := 1) (e := 1)
        ⟨by seq_arith, by seq_arith⟩).mono_depth (by omega)
    · /-- From the shift on: the congruence law of a conjunction. -/
      rw [scaleSeq_of_le a Y hji, scaleSeq_of_le a' Y' hji]
      exact Law.realizes_step_of_abstract (hτ _) _ umulCongrBitLaw_valid (k := 3) (by decide) _
        (umulCongrBitLaw_subst a a' (Y (i - j)) (Y' (i - j)))
        (umulCongr_bit_atoms ha ha' (hY (i - j) (by omega)) (hY' (i - j) (by omega))) hD
        (h₁.append (h₂.eqSeqs_bit (i := i - j) (by omega)))⟩

/-- The generator of `umulCongr_scale.pack`. -/
def umulCongr_scale.gen (τ : TautFam) (V : Type u) [DecidableEq V] (a a' : Formula V) (j : ℕ)
    (Y Y' : BitSeq V) (n : ℕ) (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (umulCongr_scale.pack τ).1 V a a' j Y Y' n π₁ π₂

/-- `umulCongr_scale_derivesEach` with the generator named. -/
@[blueprint "uni:umulcongr-scale-realized"
  (statement := /-- The statement `umulCongr\_scale\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulCongr_scale_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ π₂ : List (Derivation V)} [DecidableEq V]
      (a a' : Formula V) (j : ℕ) (Y Y' : BitSeq V) {n M e D s₁ s₂ : ℕ}
      (_ha : a.size ≤ M ∧ a.depth ≤ e) (_ha' : a'.size ≤ M ∧ a'.depth ≤ e)
      (_hY : BitSeq.Bounded Y n M e) (_hY' : BitSeq.Bounded Y' n M e) (_hD : e + 3 ≤ D)
      (_h₁ : RealizesEach π₁ hyps D s₁ (Formula.iffSeqs a a'))
      (_h₂ : RealizesEach π₂ hyps D s₂ (BitSeq.eqSeqs Y Y' n)),
        RealizesEach (umulCongr_scale.gen τ V a a' j Y Y' n π₁ π₂) hyps D
          (3 + (umulCongrBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).stepConst *
            (s₁ + s₂ + M + 1)) (BitSeq.eqSeqs (scaleSeq a j Y) (scaleSeq a' j Y') n) :=
  (umulCongr_scale.pack τ).2 hτ

/-- The statement of the library, `umulCongr_scale_derivesEach`, from the pack. -/
theorem umulCongr_scale' : type_of% @TC0SubExp.ArithImpl.umulCongr_scale_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  intro V hyps a a' j Y Y' n M e D s₁ s₂ ha ha' hY hY' hD h₁ h₂
  obtain ⟨_, h₁'⟩ := h₁.exists_realizesEach
  obtain ⟨_, h₂'⟩ := h₂.exists_realizesEach
  exact ((umulCongr_scale_realizesEach hτ) a a' j Y Y' ha ha' hY hY' hD h₁' h₂').derivesEach

/-- `umulOne_disjoint_derivesEach` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a
pack without a constant. The proof is the proof of the library after renaming. -/
def umulOne_disjoint.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (X : BitSeq V) (t i : ℕ) {M e D : ℕ}
        (_hXt : (X t).size ≤ M ∧ (X t).depth ≤ e) (_hXi : i < t → (X i).size ≤ M ∧ (X i).depth ≤ e)
        (_hD : e + 4 ≤ D),
          RealizesEach (ρ V X t i) hyps D
            (((uaddDisjointLeftLaw (var 0) : Law (Fin 1)).stepConst +
                (umulOneAtLaw (var 0) : Law (Fin 1)).stepConst +
                (umulOneAboveLaw (var 0) : Law (Fin 1)).stepConst) * (M + 1))
            (uaddDisjointSeqs (BitSeq.take t X i) (scaleSeq (X t) t (BitSeq.ofNat 1) i)
              (BitSeq.take (t + 1) X i))} :=
  ⟨fun _ _ X t i =>
    if i < t then derivableOfAbstract.gen τ (uaddDisjointLeftLaw (var 0) : Law (Fin 1)) ![X i]
    else if i = t then derivableOfAbstract.gen τ (umulOneAtLaw (var 0) : Law (Fin 1)) ![X t]
    else derivableOfAbstract.gen τ (umulOneAboveLaw (var 0) : Law (Fin 1)) ![X t],
  fun hτ {V hyps _} X t i {M e D} hXt hXi hD => by
    rcases Nat.lt_trichotomy i t with h | h | h
    · /-- Below $t$: the operands $X_i$, $\bot$ with disjunction $X_i$. -/
      obtain ⟨h1, h2, h3⟩ := umulOne_bits_below X h
      rw [h1, h2, h3]
      simp only [h, ↓reduceIte]
      exact (((derivableOfAbstract.pack τ _ _).2 (hτ _) uaddDisjointLeftLaw_valid
        (k := 3) (by decide) (uaddDisjointLeftLaw_subst (X i))
        (umulOne_bit_atoms (hXi h))).apply_nil rfl).mono_bounds (by omega)
          (Nat.mul_le_mul_right _ (by omega))
    · /-- At $t$: the operands $\bot$, $X_t\wedge\top$ with disjunction $X_t$. -/
      obtain ⟨h1, h2, h3⟩ := umulOne_bits_at X t
      rw [h, h1, h2, h3]
      simp only [lt_irrefl, ↓reduceIte]
      exact (((derivableOfAbstract.pack τ _ _).2 (hτ _) umulOneAtLaw_valid
        (k := 4) (by decide) (umulOneAtLaw_subst (X t))
        (umulOne_bit_atoms hXt)).apply_nil rfl).mono_bounds hD
          (Nat.mul_le_mul_right _ (by omega))
    · /-- Above $t$: the operands $\bot$, $X_t\wedge\bot$ with disjunction $\bot$. -/
      obtain ⟨h1, h2, h3⟩ := umulOne_bits_above X h
      rw [h1, h2, h3]
      simp only [Nat.not_lt.2 h.le, Nat.ne_of_gt h, ↓reduceIte]
      exact (((derivableOfAbstract.pack τ _ _).2 (hτ _) umulOneAboveLaw_valid
        (k := 4) (by decide) (umulOneAboveLaw_subst (X t))
        (umulOne_bit_atoms hXt)).apply_nil rfl).mono_bounds hD
          (Nat.mul_le_mul_right _ (by omega))⟩

/-- The generator of `umulOne_disjoint.pack`. -/
def umulOne_disjoint.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (t i : ℕ) :
    List (Derivation V) :=
  (umulOne_disjoint.pack τ).1 V X t i

/-- `umulOne_disjoint_derivesEach` with the generator named. -/
@[blueprint "uni:umulone-disjoint-realized"
  (statement := /-- The statement `umulOne\_disjoint\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulOne_disjoint_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (X : BitSeq V) (t i : ℕ) {M e D : ℕ}
      (_hXt : (X t).size ≤ M ∧ (X t).depth ≤ e) (_hXi : i < t → (X i).size ≤ M ∧ (X i).depth ≤ e)
      (_hD : e + 4 ≤ D),
        RealizesEach (umulOne_disjoint.gen τ V X t i) hyps D
          (((uaddDisjointLeftLaw (var 0) : Law (Fin 1)).stepConst +
              (umulOneAtLaw (var 0) : Law (Fin 1)).stepConst +
              (umulOneAboveLaw (var 0) : Law (Fin 1)).stepConst) * (M + 1))
          (uaddDisjointSeqs (BitSeq.take t X i) (scaleSeq (X t) t (BitSeq.ofNat 1) i)
            (BitSeq.take (t + 1) X i)) :=
  (umulOne_disjoint.pack τ).2 hτ

/-- The statement of the library, `umulOne_disjoint_derivesEach`, from the pack. -/
theorem umulOne_disjoint' : type_of% @TC0SubExp.ArithImpl.umulOne_disjoint_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  intro V hyps X t i M e D hXt hXi hD
  exact ((umulOne_disjoint_realizesEach hτ) X t i hXt hXi hD).derivesEach

/-- `umulEqZero_cut_derives` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a pack
without a constant. The proof is the proof of the library after renaming. -/
def umulEqZero_cut.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → Formula V → (ℕ → Derivation V) →
         Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {X : BitSeq V} {B : ℕ} {y : Formula V} {d t m L : ℕ}
        {π₁ : ℕ → Derivation V} [DecidableEq V]
        (_hmem : (([] : List (Formula V)) ⟹ (List.range B).map X) ∈ hyps)
        (_hXy : ∀ j, j < B → Realizes (π₁ j) hyps d t ([X j, y] ⟹ [])) (_hm : B ≤ m)
        (_hd : (([y] : List (Formula V)) ⟹ (List.range B).map X).depth ≤ d)
        (_hL : (([y] : List (Formula V)) ⟹ (List.range B).map X).size ≤ L),
          Realizes (ρ V X B y π₁) hyps d (L + L + m * (t + 5 * L)) ([y] ⟹ [])} :=
  ⟨fun _ _ X B y π₁ =>
    cutSuccList.gen X π₁ [y] [] (List.range B)
      (weakenLe.gen [] ((List.range B).map X) [y] ((List.range B).map X)
        (hypLe.gen (([] : List (Formula _)) ⟹ (List.range B).map X))),
  fun {V hyps X B y d t m L π₁ _} hmem hXy hm hd hL => by
    have := Realizes.cut_succ_all_le (hyps := hyps) (d := d) (List.range B) (g := X) (σ := π₁)
      (Γ := [y]) (t := t) (m := m) (L := L)
      (fun j hj => hXy j (List.mem_range.1 hj))
      ((Realizes.hyp_le (d := d) (L := L) hmem (by seq_arith) (by seq_arith)).weaken_le
        (List.nil_subset _)
        (List.Subset.refl _) hd hL)
      (by rw [List.length_range]; exact hm) hL
    simpa using this⟩

/-- The generator of `umulEqZero_cut.pack`. -/
def umulEqZero_cut.gen (V : Type u) [DecidableEq V] (X : BitSeq V) (B : ℕ) (y : Formula V)
    (π₁ : ℕ → Derivation V) : Derivation V :=
  (umulEqZero_cut.pack).1 V X B y π₁

/-- `umulEqZero_cut_derives` with the generator named. -/
@[blueprint "uni:umuleqzero-cut-realized"
  (statement := /-- The statement `umulEqZero\_cut\_derives` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulEqZero_cut_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {X : BitSeq V} {B : ℕ} {y : Formula V} {d t m L : ℕ}
      {π₁ : ℕ → Derivation V} [DecidableEq V]
      (_hmem : (([] : List (Formula V)) ⟹ (List.range B).map X) ∈ hyps)
      (_hXy : ∀ j, j < B → Realizes (π₁ j) hyps d t ([X j, y] ⟹ [])) (_hm : B ≤ m)
      (_hd : (([y] : List (Formula V)) ⟹ (List.range B).map X).depth ≤ d)
      (_hL : (([y] : List (Formula V)) ⟹ (List.range B).map X).size ≤ L),
        Realizes (umulEqZero_cut.gen V X B y π₁) hyps d (L + L + m * (t + 5 * L)) ([y] ⟹ []) :=
  (umulEqZero_cut.pack).2

/-- The statement of the library, `umulEqZero_cut_derives`, from the pack. -/
theorem umulEqZero_cut' : type_of% @TC0SubExp.ArithImpl.umulEqZero_cut_derives.{u} := by
  classical
  intro V hyps X B y d t m L hmem hXy hm hd hL
  choose! π₁' hXy' using fun u1 u2 => (hXy u1 u2).exists_realizes
  exact ((umulEqZero_cut_realizes) hmem hXy' hm hd hL).derives

/-- `umulCongrLaw_derivable` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umulCongrLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X X' Y Y' : BitSeq V) (n M e : ℕ),
        1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded X' B M e →
        BitSeq.Bounded Y (n + 2 * b) M e → BitSeq.Bounded Y' (n + 2 * b) M e →
          (umulCongrLaw b B X X' Y Y' n).Realized (ρ V b B X X' Y Y' n) (e + 42)
            (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hCg⟩ := usumCongrLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b B X X' Y Y' n M e hb hB hX hX'
      hY hY' => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. The partial
      products are $(n+2b,2M_1+1,e+1)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hBM : B ≤ M₁ := by omega
      have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
      have hX₁' : BitSeq.Bounded X' B M₁ e := hX'.mono_bdd
      have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
      have hY₁' : BitSeq.Bounded Y' (n + 2 * b) M₁ e := hY'.mono_bdd
      have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
      have hYn' : BitSeq.Bounded Y' n M₁ e := hY₁'.mono (by omega) le_rfl le_rfl
      let H : Set (Sequent V) := {H | H ∈ (umulCongrLaw b B X X' Y Y' n).hyps}
      /-- The hypotheses of the law: $X\equiv_BX'$ and $Y\equiv_nY'$. -/
      have hXX : RealizesEach _ H (e + 42) _ (BitSeq.eqSeqs X X' B) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hP => List.mem_append_left _ hP) hX₁ hX₁').mono_depth
      have hYY : RealizesEach _ H (e + 42) _ (BitSeq.eqSeqs Y Y' n) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hP => List.mem_append_right _ hP) hYn hYn').mono_depth
      /-- The partial products are congruent: $X_j2^jY\equiv_nX'_j2^jY'$ for $j<B$ (bit by bit,
      the congruence law of a conjunction). These are the hypotheses of the congruence law of the
      unsigned iterated sum for the two lists of partial products. -/
      have hpair : ∀ j, j < B → RealizesEach _ H (e + 42) _
          (BitSeq.eqSeqs (scaleSeq (X j) j Y) (scaleSeq (X' j) j Y') n) := fun j hj =>
        umulCongr_scale_realizesEach hτ (X j) (X' j) j Y Y' (hX₁ j hj) (hX₁' j hj) hYn hYn'
          (by omega) (hXX.eqSeqs_bit hj) hYY
      have hh : RealizesEach _ H (e + 42) _
          (usumCongrLaw b (ppList B X Y) (ppList B X' Y') n).hyps :=
        umulCongr_zip_realizesEach b (F := fun j => scaleSeq (X j) j Y)
          (G := fun j => scaleSeq (X' j) j Y') hpair
      /-- The congruence law of the unsigned iterated sum at entries of depth $e+1$: depth
      $e+41$. -/
      have fin := ((hCg b (ppList B X Y) (ppList B X' Y') n (2 * M₁ + 1) (e + 1) hb
        (by rw [length_ppList, length_ppList]) (by rw [length_ppList]; exact hB)
        (fun Z hZ => (List.mem_append.1 hZ).elim (umulZero_bounded_ppList hX₁ hY₁ Z)
          (umulZero_bounded_ppList hX₁' hY₁' Z))).of_le (d' := e + 42) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
          (r := M₁ * (2 * n)) le_rfl
          ((umulCongr_length_usumCongrLaw_hyps b _ _ n).trans
            (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM))) hh
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umulCongrLaw.pack`. -/
def umulCongrLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b B : ℕ)
    (X X' Y Y' : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulCongrLaw.pack τ κ).1 V b B X X' Y Y' n

/-- `umulCongrLaw_derivable` with the generator named. -/
@[blueprint "uni:umulcongrlaw-realized"
  (statement := /-- The statement `umulCongrLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulCongrLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X X' Y Y' : BitSeq V) (n M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded X' B M e →
      BitSeq.Bounded Y (n + 2 * b) M e → BitSeq.Bounded Y' (n + 2 * b) M e →
        (umulCongrLaw b B X X' Y Y' n).Realized (umulCongrLaw.gen τ κ V b B X X' Y Y' n) (e + 42)
          (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (umulCongrLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulCongrLaw_derivable`, from the pack. -/
theorem umulCongrLaw' : type_of% @TC0SubExp.ArithImpl.umulCongrLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulCongrLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b B X X' Y Y' n M e h1 h2 h3 h4 h5 h6
  exact (hc b B X X' Y Y' n M e h1 h2 h3 h4 h5 h6).derivable

/-- `umulZeroLeftLaw_derivable` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def umulZeroLeftLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y : BitSeq V) (n M e : ℕ),
        1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
          (umulZeroLeftLaw b B X Y n).Realized (ρ V b B X Y n) (e + 42)
            (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hZr⟩ := usumZeroLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b B X Y n M e hb hB hX hY =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hBM : B ≤ M₁ := by omega
      have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
      have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
      let H : Set (Sequent V) := {H | H ∈ (umulZeroLeftLaw b B X Y n).hyps}
      /-- The hypotheses of the law: $X_j\Rightarrow$ for $j<B$. -/
      have hXz : RealizesEach _ H (e + 42) (M₁ + 1) (BitSeq.zeroSeqs X 0 B) :=
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => hP) (fun i _ hi => hX₁ i hi)).mono_depth
      /-- Every partial product is zero: its bit at $i$ is $\bot$ or $X_j\wedge Y_{i-j}$ with
      $X_j$ false. These are the hypotheses of the law of a sum of zeros. -/
      have hpz : ∀ j, j < B → RealizesEach _ H (e + 42) _
          (BitSeq.zeroSeqs (scaleSeq (X j) j Y) 0 n) := fun j hj =>
        RealizesEach.zeroSeqs fun i _ hi => umulZeroLeft_scale_realizes hτ (X j) j Y (hX₁ j hj) hYn
        hi
          (by omega) (hXz.zeroSeqs_bit (Nat.zero_le j) hj)
      have hh : RealizesEach _ H (e + 42) _ (usumZeroLaw b (ppList B X Y) n).hyps :=
        umulZero_ppList_flatMap_realizesEach (F := fun Z => BitSeq.zeroSeqs Z 0 n) hpz
      /-- The law of a sum of zeros at entries of depth $e+1$: depth $e+41$. -/
      have fin := ((hZr b (ppList B X Y) n (2 * M₁ + 1) (e + 1) hb
        (by rw [length_ppList]; exact hB) (umulZero_bounded_ppList hX₁ hY₁)).of_le
        (d' := e + 42) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
          (r := M₁ * n) le_rfl
          ((umulZero_length_usumZeroLaw_hyps b _ n).trans
            (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM))) hh
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umulZeroLeftLaw.pack`. -/
def umulZeroLeftLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b B : ℕ)
    (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulZeroLeftLaw.pack τ κ).1 V b B X Y n

/-- `umulZeroLeftLaw_derivable` with the generator named. -/
@[blueprint "uni:umulzeroleftlaw-realized"
  (statement := /-- The statement `umulZeroLeftLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulZeroLeftLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y : BitSeq V) (n M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
        (umulZeroLeftLaw b B X Y n).Realized (umulZeroLeftLaw.gen τ κ V b B X Y n) (e + 42)
          (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (umulZeroLeftLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulZeroLeftLaw_derivable`, from the pack. -/
theorem umulZeroLeftLaw' : type_of% @TC0SubExp.ArithImpl.umulZeroLeftLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulZeroLeftLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b B X Y n M e h1 h2 h3 h4
  exact (hc b B X Y n M e h1 h2 h3 h4).derivable

/-- `umulZeroRightLaw_derivable` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def umulZeroRightLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y : BitSeq V) (n M e : ℕ),
        1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
          (umulZeroRightLaw b B X Y n).Realized (ρ V b B X Y n) (e + 42)
            (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hZr⟩ := usumZeroLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b B X Y n M e hb hB hX hY =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hBM : B ≤ M₁ := by omega
      have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
      have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
      let H : Set (Sequent V) := {H | H ∈ (umulZeroRightLaw b B X Y n).hyps}
      /-- The hypotheses of the law: $Y_k\Rightarrow$ for $k<n$. -/
      have hYz : RealizesEach _ H (e + 42) (M₁ + 1) (BitSeq.zeroSeqs Y 0 n) :=
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => hP) (fun i _ hi => hYn i hi)).mono_depth
      /-- Every partial product is zero: its bit at $i$ is $\bot$ or $X_j\wedge Y_{i-j}$ with
      $Y_{i-j}$ false. These are the hypotheses of the law of a sum of zeros. -/
      have hpz : ∀ j, j < B → RealizesEach _ H (e + 42) _
          (BitSeq.zeroSeqs (scaleSeq (X j) j Y) 0 n) := fun j hj =>
        RealizesEach.zeroSeqs fun i _ hi => umulZeroRight_scale_realizes hτ (X j) j Y (hX₁ j hj) hYn
        hi
          (by omega) (fun _ => hYz.zeroSeqs_bit (Nat.zero_le (i - j)) (by omega))
      have hh : RealizesEach _ H (e + 42) _ (usumZeroLaw b (ppList B X Y) n).hyps :=
        umulZero_ppList_flatMap_realizesEach (F := fun Z => BitSeq.zeroSeqs Z 0 n) hpz
      /-- The law of a sum of zeros at entries of depth $e+1$: depth $e+41$. -/
      have fin := ((hZr b (ppList B X Y) n (2 * M₁ + 1) (e + 1) hb
        (by rw [length_ppList]; exact hB) (umulZero_bounded_ppList hX₁ hY₁)).of_le
        (d' := e + 42) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
          (r := M₁ * n) le_rfl
          ((umulZero_length_usumZeroLaw_hyps b _ n).trans
            (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM))) hh
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umulZeroRightLaw.pack`. -/
def umulZeroRightLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b B : ℕ)
    (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulZeroRightLaw.pack τ κ).1 V b B X Y n

/-- `umulZeroRightLaw_derivable` with the generator named. -/
@[blueprint "uni:umulzerorightlaw-realized"
  (statement := /-- The statement `umulZeroRightLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulZeroRightLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y : BitSeq V) (n M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
        (umulZeroRightLaw b B X Y n).Realized (umulZeroRightLaw.gen τ κ V b B X Y n) (e + 42)
          (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (umulZeroRightLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulZeroRightLaw_derivable`, from the pack. -/
theorem umulZeroRightLaw' : type_of% @TC0SubExp.ArithImpl.umulZeroRightLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulZeroRightLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b B X Y n M e h1 h2 h3 h4
  exact (hc b B X Y n M e h1 h2 h3 h4).derivable

/-- `umulAddLaw_derivable` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umulAddLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y Z : BitSeq V) (n M e : ℕ),
        1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
        BitSeq.Bounded Z (n + 2 * b) M e →
          (umulAddLaw b B X Y Z n).Realized (ρ V b B X Y Z n) (e + 50)
            (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hCg⟩ := usumCongrLaw_realized hτ hκ
    obtain ⟨c₂, hAd⟩ := usumAddLaw_realized hτ hκ
    obtain ⟨c₃, hSa⟩ := scaleAddLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b B X Y Z n M e hb hB hX hY hZ =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. Notation:
      $P_j=X_j2^jY$, $Q_j=X_j2^jZ$ ($(n+2b,2M_1+1,e+1)$-bounded). The operands are read up to
      $n+2b\le3M_1$: with $U=\mathrm{uaddSize}(3M_1,2M_1+1)$ the sum $Y+Z$ is
      $(n+2b,U,e+7)$-bounded, and the entries $X_j2^j(Y+Z)$ and $P_j+Q_j$ of the two lists of the
      congruence are $(n+2b,2U+1,e+8)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hBM : B ≤ M₁ := by omega
      have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
      have hnb : n + 2 * b ≤ 3 * M₁ := by omega
      have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
      have hZ₁ : BitSeq.Bounded Z (n + 2 * b) M₁ e := hZ.mono_bdd
      have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
      have hZn : BitSeq.Bounded Z n M₁ e := hZ₁.mono (by omega) le_rfl le_rfl
      obtain ⟨U, hU⟩ : ∃ U, U = uaddSize (3 * M₁) (2 * M₁ + 1) := ⟨_, rfl⟩
      have hU1 : 2 * M₁ + 1 ≤ U := by
        rw [hU]
        exact Nat.le_add_right _ _
      have hUa : uaddSize (n + 2 * b) M₁ ≤ U := by
        rw [hU]
        exact umulAdd_uaddSize_mono hnb (by omega)
      have hUb : uaddSize (n + 2 * b) (2 * M₁ + 1) ≤ U := by
        rw [hU]
        exact umulAdd_uaddSize_mono hnb le_rfl
      have hYZ : BitSeq.Bounded (uadd Y Z) (n + 2 * b) U (e + 7) :=
        (bounded_uadd_common hY₁ hZ₁).mono_bdd hUa
      have hL : ∀ j, j < B →
          BitSeq.Bounded (scaleSeq (X j) j (uadd Y Z)) (n + 2 * b) (2 * U + 1) (e + 8) :=
        fun j hj => (umulZero_bounded_scaleSeq j (bdd_mono (hX₁ j hj)) hYZ).mono_bdd
      have hR : ∀ j, j < B → BitSeq.Bounded (uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z))
          (n + 2 * b) (2 * U + 1) (e + 8) := fun j hj =>
        (bounded_uadd_common (umulZero_bounded_scaleSeq j (hX₁ j hj) hY₁)
          (umulZero_bounded_scaleSeq j (hX₁ j hj) hZ₁)).mono_bdd
      let H : Set (Sequent V) := {H | H ∈ (umulAddLaw b B X Y Z n).hyps}
      /-- The list of the entrywise sums $P_j+Q_j$ of the two lists of partial products. -/
      have e1 : List.zipWith uadd (ppList B X Y) (ppList B X Z) =
          BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z) :=
        umulAdd_zipWith_uadd_ppList B X Y Z
      /-- Scaling distributes over addition: $X_j2^j(Y+Z)\equiv_nP_j+Q_j$ for $j<B$ (depth
      $e+16$). These are the hypotheses of the congruence law of the unsigned iterated sum. -/
      have hpair : ∀ j, j < B → RealizesEach _ H (e + 50) _
          (BitSeq.eqSeqs (scaleSeq (X j) j (uadd Y Z))
            (uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)) n) := fun j hj =>
        ((hSa (X j) j Y Z n M₁ e (hX₁ j hj).1 (hX₁ j hj).2 hYn hZn).apply_nil rfl).mono_depth
      have hh : RealizesEach _ H (e + 50) _
          (usumCongrLaw b (ppList B X (uadd Y Z))
            (BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)) n).hyps :=
        umulCongr_zip_realizesEach b (F := fun j => scaleSeq (X j) j (uadd Y Z))
          (G := fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)) hpair
      /-- Step 1: $\mathrm{usum}_b(X_j2^j(Y+Z))_j\equiv_n\mathrm{usum}_b(P_j+Q_j)_j$, the
      congruence at entries of depth $e+8$ (depth $e+48$). -/
      have s1 : RealizesEach _ H (e + 50) _
          (BitSeq.eqSeqs (usumB b (ppList B X (uadd Y Z)))
            (usumB b (BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)))
            n) :=
        ((hCg b (ppList B X (uadd Y Z))
          (BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)) n
          (2 * U + 1) (e + 8) hb (by rw [length_ppList, BitSeq.length_revList])
          (by rw [length_ppList]; exact hB)
          (fun W hW => (List.mem_append.1 hW).elim
            (fun h => by
              obtain ⟨j, hj, rfl⟩ := mem_ppList.1 h
              exact hL j hj)
            (fun h => by
              obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 h
              exact hR j hj))).of_le (d' := e + 50) (by omega)
          (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
            (r := M₁ * (2 * n)) le_rfl
            ((umulCongr_length_usumCongrLaw_hyps b _ _ n).trans
              (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM))) hh
      /-- Step 2: $\mathrm{usum}_b(P_j+Q_j)_j\equiv_n\mathrm{usum}_b(P_j)_j+\mathrm{usum}_b(Q_j)_j$,
      linearity at entries of depth $e+1$ (depth $e+49$). -/
      have s2 : RealizesEach _ H (e + 50) _
          (BitSeq.eqSeqs (usumB b (List.zipWith uadd (ppList B X Y) (ppList B X Z)))
            (uadd (usumB b (ppList B X Y)) (usumB b (ppList B X Z))) n) :=
        ((hAd b (ppList B X Y) (ppList B X Z) n (2 * M₁ + 1) (e + 1) hb
          (by rw [length_ppList, length_ppList]) (by rw [length_ppList]; exact hB)
          (fun W hW => (List.mem_append.1 hW).elim (umulZero_bounded_ppList hX₁ hY₁ W)
            (umulZero_bounded_ppList hX₁ hZ₁ W))).of_le (d' := e + 50) (by omega)
          (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl
      /-- Transitivity; the left side is $\mathrm{umul}_{b,B}(X,Y+Z)$ by definition. -/
      have fin := s1.eqSeqs_trans (s2.of_eq (congrArg (fun L => BitSeq.eqSeqs (usumB b L)
        (uadd (usumB b (ppList B X Y)) (usumB b (ppList B X Z))) n) e1))
      subst hU
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umulAddLaw.pack`. -/
def umulAddLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b B : ℕ)
    (X Y Z : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulAddLaw.pack τ κ).1 V b B X Y Z n

/-- `umulAddLaw_derivable` with the generator named. -/
@[blueprint "uni:umuladdlaw-realized"
  (statement := /-- The statement `umulAddLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem umulAddLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y Z : BitSeq V) (n M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
      BitSeq.Bounded Z (n + 2 * b) M e →
        (umulAddLaw b B X Y Z n).Realized (umulAddLaw.gen τ κ V b B X Y Z n) (e + 50)
          (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (umulAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulAddLaw_derivable`, from the pack. -/
theorem umulAddLaw' : type_of% @TC0SubExp.ArithImpl.umulAddLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulAddLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b B X Y Z n M e h1 h2 h3 h4 h5
  exact (hc b B X Y Z n M e h1 h2 h3 h4 h5).derivable

/-- `umulHighLaw_derivable` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umulHighLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y : BitSeq V) (B' n M e : ℕ),
        1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
          (umulHighLaw b B X Y B' n).Realized (ρ V b B X Y B' n) (e + 40)
            (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumConsLaw_realized hτ hκ
    obtain ⟨c₂, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨c₃, hHi⟩ := uaddHighLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b B X Y B' n M e hb hB hX hY =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. Notation:
      $P_t=X_t\cdot2^t\cdot Y$ and $S_t=\mathrm{usum}_b(P_{t-1},\dots,P_0)$ for $t\le B$. The
      partial products are $(n+2b,2M_1+1,e+1)$-bounded; the sums $S_t$ and the $P_t$ are
      $(n,K,e+12)$-bounded with $K=12\,(M_1^2(2M_1^2(2M_1+1)+4)+2)\,n^2+2M_1+1$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hBM : B ≤ M₁ := by omega
      have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
      have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (2 * M₁ + 1)) + 4) + 1 + 1) *
          n ^ 2 + (2 * M₁ + 1) := ⟨_, rfl⟩
      have hP : ∀ t, t < B → BitSeq.Bounded (scaleSeq (X t) t Y) (n + 2 * b) (2 * M₁ + 1)
          (e + 1) := fun t ht => umulZero_bounded_scaleSeq t (hX₁ t ht) hY₁
      have hPK : ∀ t, t < B → BitSeq.Bounded (scaleSeq (X t) t Y) n K (e + 12) := fun t ht =>
        ((hP t ht).mono (by omega) le_rfl le_rfl).mono_bdd
      have hS : ∀ t, t ≤ B → BitSeq.Bounded (usumB b (ppList t X Y)) n K (e + 12) := fun t ht =>
        (umulHigh_bounded_usumB_ppList (ℓ := M₁ * M₁) (hX₁.mono ht le_rfl le_rfl)
          (hY₁.mono (by omega) le_rfl le_rfl)
          (Nat.mul_le_mul (ht.trans hBM) (by omega))).mono_bdd
      /-- The invariant at $t\le B$ is $\mathrm{Inv}_t=\bigl((S_t)_i\Rightarrow\bigr)_{t+B'\le
      i<n}$ (at most $n$ sequents): the sum of the first $t$ partial products is below
      $2^{t+B'}$. -/
      let H : Set (Sequent V) := {H | H ∈ (umulHighLaw b B X Y B' n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.zeroSeqs (usumB b (ppList t X Y)) (t + B') n
      have hline : ∀ t k, t ≤ k → t ≤ B → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
          (BitSeq.zeroSeqs (usumB b (ppList t X Y)) (t + B') n) := fun t k htk htB =>
        (RealizesEach.zeroSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩)
          (fun i _ hi => hS t htB i hi)).mono_depth
      /-- The hypotheses of the law: $Y_i\Rightarrow$ for $B'\le i<n$. -/
      have hYz : ∀ k, RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) (M₁ + 1)
          (BitSeq.zeroSeqs Y B' n) := fun k =>
        (RealizesEach.zeroSeqs_of_hyps (fun S hS' => Or.inl hS')
          (fun i _ hi => hYn i hi)).mono_depth
      /-- Base: the empty sum is zero. -/
      have h0 : RealizesEach _ H (e + 40) _ (Inv 0) :=
        (((hNil V b n).apply_nil rfl).mono_depth (d' := e + 40)).zeroSeqs_mono
          (Nat.zero_le (0 + B')) le_rfl
      /-- The recurrence at entries of depth $e+1$: $S_{t+1}\equiv_nS_t+P_t$ (depth $e+39$). -/
      have hrec : ∀ t, t < B → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
          (BitSeq.eqSeqs (usumB b (ppList (t + 1) X Y))
            (uadd (usumB b (ppList t X Y)) (scaleSeq (X t) t Y)) n) := fun t ht =>
        (((hUc b (scaleSeq (X t) t Y) (ppList t X Y) n (2 * M₁ + 1) (e + 1) hb
          (by rw [length_ppList]; omega)
          (fun Z hZ => (List.mem_cons.1 hZ).elim (fun h => h ▸ hP t ht)
            (umulZero_bounded_ppList (hX₁.mono ht.le le_rfl le_rfl) hY₁ Z))).of_le
          (d' := e + 40) (by omega)
          (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl).of_eq
          (congrArg (fun L => BitSeq.eqSeqs (usumB b L)
            (uadd (usumB b (ppList t X Y)) (scaleSeq (X t) t Y)) n) (ppList_succ t X Y).symm)
      /-- The partial product $P_t$ vanishes from $t+B'$ on: its bit at $i\ge t+B'$ is
      $X_t\wedge Y_{i-t}$ with $B'\le i-t<n$. -/
      have hPz : ∀ t, t < B → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
          (BitSeq.zeroSeqs (scaleSeq (X t) t Y) (t + B') n) := fun t ht =>
        RealizesEach.zeroSeqs fun i hi hin => umulZeroRight_scale_realizes hτ (X t) t Y (hX₁ t ht)
        hYn
          hin (by omega) (fun _ => (hYz t).zeroSeqs_bit (i := i - t) (by omega) (by omega))
      /-- The high bits of the sum $S_t+P_t$ of two numbers below $2^{t+B'}$ (operands of depth
      $e+12$: depth $e+27$). -/
      have hhigh : ∀ t, t < B → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
          (BitSeq.zeroSeqs (uadd (usumB b (ppList t X Y)) (scaleSeq (X t) t Y)) (t + B' + 1) n) :=
        fun t ht =>
        ((hHi (usumB b (ppList t X Y)) (scaleSeq (X t) t Y) (t + B') n K (e + 12) (hS t ht.le)
          (hPK t ht)).apply (r := 2 * n) (by omega) (length_uaddHighLaw_hyps _ _ _ le_rfl)
          ((hline t t le_rfl ht.le).append (hPz t ht))).left
      /-- Step ($t<B$): transfer along the recurrence; $2^{t+B'}+2^{t+B'}=2^{t+1+B'}$. -/
      have hstep : ∀ t, t < B → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
          (Inv (t + 1)) := fun t ht =>
        ((hrec t ht).zeroSeqs_of_eqSeqs_zeroSeqs (hhigh t ht)).zeroSeqs_mono (by omega) le_rfl
      /-- Assembly: the unrolled induction over $t=0,\dots,B$ with at most $n$ sequents per
      invariant; the conclusion is the last invariant. -/
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ B, S ∈ Inv j}) (e + 40) _
          (BitSeq.zeroSeqs (usumB b (ppList B X Y)) (B + B') n) := hline B B le_rfl le_rfl
      have fin := RealizesEach.of_invariant Inv B (ℓ := n)
        (fun t _ => (BitSeq.length_zeroSeqs _ _ _).le.trans (Nat.sub_le _ _)) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hBM) _) _)
      subst hK
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `umulHighLaw.pack`. -/
def umulHighLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b B : ℕ)
    (X Y : BitSeq V) (B' n : ℕ) :
    List (Derivation V) :=
  (umulHighLaw.pack τ κ).1 V b B X Y B' n

/-- `umulHighLaw_derivable` with the generator named. -/
@[blueprint "uni:umulhighlaw-realized"
  (statement := /-- The statement `umulHighLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulHighLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y : BitSeq V) (B' n M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
        (umulHighLaw b B X Y B' n).Realized (umulHighLaw.gen τ κ V b B X Y B' n) (e + 40)
          (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (umulHighLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulHighLaw_derivable`, from the pack. -/
theorem umulHighLaw' : type_of% @TC0SubExp.ArithImpl.umulHighLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulHighLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b B X Y B' n M e h1 h2 h3 h4
  exact (hc b B X Y B' n M e h1 h2 h3 h4).derivable

/-- `umulOneLaw_derivable` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umulOneLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X : BitSeq V) (n M e : ℕ),
        1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e →
          (umulOneLaw b B X n).Realized (ρ V b B X n) (e + 42)
            (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumConsLaw_realized hτ hκ
    obtain ⟨c₂, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨c₃, hG⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨c₄, hDj⟩ := uaddDisjoint_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b B X n M e hb hB hX => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. Notation:
      $P_t=X_t\cdot2^t\cdot\underline1$, $S_t=\mathrm{usum}_b(P_{t-1},\dots,P_0)$ and
      $T_t=(X_0,\dots,X_{t-1},\bot,\dots)$ for $t\le B$. The first $B$ bits of $X$ and the bits of
      $\underline1$ have size $\le M_1+1$ and depth $\le e+1$ (the constant bits have depth $1$),
      so the $P_t$ are $(\cdot,2(M_1+1)+1,e+2)$-bounded; $S_t$, $T_t$, $P_t$ are
      $(n,K,e+13)$-bounded with $K=12\,(M_1^2(2M_1^2(2(M_1+1)+1)+4)+2)\,n^2+2(M_1+1)+1$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hBM : B ≤ M₁ := by omega
      have hX₁ : BitSeq.Bounded X B (M₁ + 1) (e + 1) := hX.mono_bdd
      have hI : ∀ m, BitSeq.Bounded (BitSeq.ofNat 1 : BitSeq V) m (M₁ + 1) (e + 1) := fun m =>
        (bounded_ofNat 1 m).mono_bdd
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (2 * (M₁ + 1) + 1)) + 4) + 1 + 1) *
          n ^ 2 + (2 * (M₁ + 1) + 1) := ⟨_, rfl⟩
      have hP : ∀ t, t < B → ∀ m, BitSeq.Bounded (scaleSeq (X t) t (BitSeq.ofNat 1)) m
          (2 * (M₁ + 1) + 1) (e + 2) := fun t ht m =>
        umulZero_bounded_scaleSeq t (hX₁ t ht) (hI m)
      have hPK : ∀ t, t < B → BitSeq.Bounded (scaleSeq (X t) t (BitSeq.ofNat 1)) n K (e + 13) :=
        fun t ht => (hP t ht n).mono_bdd
      have hS : ∀ t, t ≤ B →
          BitSeq.Bounded (usumB b (ppList t X (BitSeq.ofNat 1))) n K (e + 13) := fun t ht =>
        (umulHigh_bounded_usumB_ppList (ℓ := M₁ * M₁) (hX₁.mono ht le_rfl le_rfl) (hI (n + b))
          (Nat.mul_le_mul (ht.trans hBM) (by omega))).mono_bdd
      have hT : ∀ t, t ≤ B → BitSeq.Bounded (BitSeq.take t X) n K (e + 13) := fun t ht =>
        (umulOne_bounded_take hX₁ ht n).mono_bdd
      have hbdc : ∀ t, t < B → ∀ Z ∈ scaleSeq (X t) t (BitSeq.ofNat 1) ::
          ppList t X (BitSeq.ofNat 1), BitSeq.Bounded Z (n + 2 * b) (2 * (M₁ + 1) + 1) (e + 2) :=
        fun t ht Z hZ => by
        rcases List.mem_cons.1 hZ with rfl | hZ
        · exact hP t ht (n + 2 * b)
        · exact umulZero_bounded_ppList (hX₁.mono ht.le le_rfl le_rfl) (hI (n + 2 * b)) Z hZ
      /-- The invariant at $t\le B$ is $\mathrm{Inv}_t=(S_t\equiv_nT_t)$ ($2n$ sequents): the sum
      of the first $t$ bits $X_j2^j$ is the number of the first $t$ bits. -/
      let H : Set (Sequent V) := {H | H ∈ (umulOneLaw b B X n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.eqSeqs (usumB b (ppList t X (BitSeq.ofNat 1))) (BitSeq.take t X) n
      have hline : ∀ t k, t ≤ k → t ≤ B → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 42) _
          (BitSeq.eqSeqs (usumB b (ppList t X (BitSeq.ofNat 1))) (BitSeq.take t X) n) :=
        fun t k htk htB =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩) (hS t htB)
          (hT t htB)).mono_depth
      /-- Base: the empty sum is zero, and the bits of $T_0$ are the formula $\bot$: two false
      formulas are equivalent. -/
      have hz : RealizesEach _ H (e + 42) _
          (BitSeq.zeroSeqs (usumB b ([] : List (BitSeq V))) 0 n) :=
        ((hNil V b n).apply_nil rfl).mono_depth
      have h0 : RealizesEach _ H (e + 42) _ (Inv 0) :=
        RealizesEach.eqSeqs fun i hi => RealizesEach.iffSeqs_of_false (M := K)
          (hz.zeroSeqs_bit (Nat.zero_le i) hi)
          ((Realizes.bot_nil.mono_depth (d' := e + 42)).zero_congr
            (ite_eq_right (Nat.not_lt_zero i)).symm)
          (bdd_mono (hS 0 (Nat.zero_le B) i hi)) (bdd_mono (hT 0 (Nat.zero_le B) i hi))
      /-- The recurrence at entries of depth $e+2$: $S_{t+1}\equiv_nS_t+P_t$ (depth $e+40$). -/
      have hrec : ∀ t, t < B → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
          (BitSeq.eqSeqs (usumB b (ppList (t + 1) X (BitSeq.ofNat 1)))
            (uadd (usumB b (ppList t X (BitSeq.ofNat 1))) (scaleSeq (X t) t (BitSeq.ofNat 1)))
            n) := fun t ht =>
        (((hUc b (scaleSeq (X t) t (BitSeq.ofNat 1)) (ppList t X (BitSeq.ofNat 1)) n
          (2 * (M₁ + 1) + 1) (e + 2) hb (by rw [length_ppList]; omega) (hbdc t ht)).of_le
          (d' := e + 42) (by omega)
          (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl).of_eq
          (congrArg (fun L => BitSeq.eqSeqs (usumB b L)
            (uadd (usumB b (ppList t X (BitSeq.ofNat 1))) (scaleSeq (X t) t (BitSeq.ofNat 1))) n)
            (ppList_succ t X (BitSeq.ofNat 1)).symm)
      /-- Congruence of addition with the lines of $\mathrm{Inv}_t$: $S_t+P_t\equiv_nT_t+P_t$
      (operands of depth $e+13$: depth $e+28$). -/
      have hcg : ∀ t, t < B → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
          (BitSeq.eqSeqs
            (uadd (usumB b (ppList t X (BitSeq.ofNat 1))) (scaleSeq (X t) t (BitSeq.ofNat 1)))
            (uadd (BitSeq.take t X) (scaleSeq (X t) t (BitSeq.ofNat 1))) n) := fun t ht =>
        hG _ (usumB b (ppList t X (BitSeq.ofNat 1))) (BitSeq.take t X)
          (scaleSeq (X t) t (BitSeq.ofNat 1)) (scaleSeq (X t) t (BitSeq.ofNat 1)) n K (e + 13)
          (e + 42) _ _ (hS t ht.le) (hT t ht.le) (hPK t ht) (hPK t ht) (by omega)
          (hline t t le_rfl ht.le) (RealizesEach.eqSeqs_refl (hPK t ht)).mono_depth
      /-- Addition of disjoint operands: $T_t+P_t\equiv_nT_{t+1}$; at every position the four
      sequents are an instance of a valid law over one atom. -/
      have hdj : ∀ t, t < B → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
          (BitSeq.eqSeqs (uadd (BitSeq.take t X) (scaleSeq (X t) t (BitSeq.ofNat 1)))
            (BitSeq.take (t + 1) X) n) := fun t ht =>
        (hDj _ (BitSeq.take t X) (scaleSeq (X t) t (BitSeq.ofNat 1)) (BitSeq.take (t + 1) X) n K
          (e + 13) (e + 42) _ (hT t ht.le) (hPK t ht) (hT (t + 1) ht) (by omega)
          (fun i _ => umulOne_disjoint_realizesEach hτ X t i (hX₁ t ht)
            (fun hit => hX₁ i (hit.trans ht)) (by omega))).left
      /-- Step ($t<B$): $S_{t+1}\equiv S_t+P_t\equiv T_t+P_t\equiv T_{t+1}$. -/
      have hstep : ∀ t, t < B → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
          (Inv (t + 1)) := fun t ht =>
        ((hrec t ht).eqSeqs_trans (hcg t ht)).eqSeqs_trans (hdj t ht)
      /-- Assembly: the unrolled induction over $t=0,\dots,B$ with $2n$ sequents per invariant;
      the conclusion is the last invariant. -/
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ B, S ∈ Inv j}) (e + 42) _
          (BitSeq.eqSeqs (usumB b (ppList B X (BitSeq.ofNat 1))) (BitSeq.take B X) n) :=
        hline B B le_rfl le_rfl
      have fin := RealizesEach.of_invariant Inv B (ℓ := 2 * n)
        (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hBM) _) _)
      subst hK
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `umulOneLaw.pack`. -/
def umulOneLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b B : ℕ)
    (X : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulOneLaw.pack τ κ).1 V b B X n

/-- `umulOneLaw_derivable` with the generator named. -/
@[blueprint "uni:umulonelaw-realized"
  (statement := /-- The statement `umulOneLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem umulOneLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X : BitSeq V) (n M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e →
        (umulOneLaw b B X n).Realized (umulOneLaw.gen τ κ V b B X n) (e + 42)
          (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (umulOneLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulOneLaw_derivable`, from the pack. -/
theorem umulOneLaw' : type_of% @TC0SubExp.ArithImpl.umulOneLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulOneLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b B X n M e h1 h2 h3
  exact (hc b B X n M e h1 h2 h3).derivable

/-- `umulWidthLaw_derivable` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umulWidthLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → ℕ → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' B B' : ℕ) (X Y : BitSeq V) (n M e : ℕ),
        1 ≤ b → 1 ≤ b' → B ≤ B' → B ≤ 2 ^ b → B' ≤ 2 ^ b' → BitSeq.Bounded X B' M e →
        BitSeq.Bounded Y (n + 2 * b + 2 * b') M e →
          (umulWidthLaw b b' B B' X Y n).Realized (ρ V b b' B B' X Y n) (e + 43)
            (c * ((n + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumConsLaw_realized hτ hκ
    obtain ⟨c₂, hZe⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₃, hBl⟩ := usumBlockLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b b' B B' X Y n M e hb hb' hBB
      hB hB' hX hY => ?main⟩
    case main =>
      /-- Write $m=B'-B$. All sizes are expressed in the horizon $n$ and in
      $M_1=M+(n+B'+2^b+2^{b'})$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B' + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hpos' : 0 < 2 ^ b' := Nat.two_pow_pos b'
      have hmM : B' - B ≤ M₁ := by omega
      have hBM : B' ≤ M₁ := by omega
      have hX₁ : BitSeq.Bounded X B' M₁ e := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y (n + 2 * b + 2 * b') M₁ e := hY.mono_bdd
      have hYb' : BitSeq.Bounded Y (n + 2 * b') M₁ e := hY₁.mono (by omega) le_rfl le_rfl
      have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (2 * M₁ + 1)) + 4) + 1 + 1) *
          n ^ 2 + (2 * M₁ + 1) := ⟨_, rfl⟩
      have hP : ∀ t, t < B' → BitSeq.Bounded (scaleSeq (X t) t Y) (n + 2 * b') (2 * M₁ + 1)
          (e + 1) := fun t ht => umulZero_bounded_scaleSeq t (hX₁ t ht) hYb'
      have hPK : ∀ t, t < B' → BitSeq.Bounded (scaleSeq (X t) t Y) n K (e + 12) :=
        fun t ht => ((hP t ht).mono (by omega) le_rfl le_rfl).mono_bdd
      have hS : ∀ t, t ≤ B' → BitSeq.Bounded (usumB b' (ppList t X Y)) n K (e + 12) :=
        fun t ht =>
        (umulHigh_bounded_usumB_ppList (ℓ := M₁ * M₁) (hX₁.mono ht le_rfl le_rfl)
          (hYb'.mono (by omega) le_rfl le_rfl)
          (Nat.mul_le_mul (ht.trans hBM) (by omega))).mono_bdd
      /-- The invariant at $t\le B'-B$ is $\mathrm{Inv}_t=(S_{B+t}\equiv_nS_B)$ ($2n$
      sequents). -/
      let H : Set (Sequent V) := {H | H ∈ (umulWidthLaw b b' B B' X Y n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.eqSeqs (usumB b' (ppList (B + t) X Y)) (usumB b' (ppList B X Y)) n
      have hline : ∀ t k, t ≤ k → t ≤ (B' - B) → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j})
          (e + 43) _
          (BitSeq.eqSeqs (usumB b' (ppList (B + t) X Y)) (usumB b' (ppList B X Y)) n) :=
        fun t k htk htm =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩) (hS (B + t) (by omega))
          (hS B (by omega))).mono_depth
      /-- The hypotheses of the law: $X_j\Rightarrow$ for $B\le j<B'$. -/
      have hXz : ∀ k, RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 43) (M₁ + 1)
          (BitSeq.zeroSeqs X B B') := fun k =>
        (RealizesEach.zeroSeqs_of_hyps (fun S hS' => Or.inl hS')
          (fun i _ hi => hX₁ i hi)).mono_depth
      /-- Base: reflexivity. -/
      have h0 : RealizesEach _ H (e + 43) _ (Inv 0) :=
        (RealizesEach.eqSeqs_refl (hS B (by omega))).mono_depth
      /-- The recurrence at entries of depth $e+1$: $S_{B+t+1}\equiv_nS_{B+t}+P_{B+t}$. -/
      have hrec : ∀ t, t < (B' - B) → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 43) _
          (BitSeq.eqSeqs (usumB b' (ppList (B + t + 1) X Y))
            (uadd (usumB b' (ppList (B + t) X Y)) (scaleSeq (X (B + t)) (B + t) Y)) n) :=
        fun t ht =>
        (((hUc b' (scaleSeq (X (B + t)) (B + t) Y) (ppList (B + t) X Y) n (2 * M₁ + 1) (e + 1)
          hb' (by rw [length_ppList]; omega)
          (fun Z hZ => (List.mem_cons.1 hZ).elim (fun h => h ▸ hP (B + t) (by omega))
            (umulZero_bounded_ppList (hX₁.mono (by omega) le_rfl le_rfl) hYb' Z))).of_le
          (d' := e + 43) (by omega)
          (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil
            rfl).of_eq
          (congrArg (fun L => BitSeq.eqSeqs (usumB b' L)
            (uadd (usumB b' (ppList (B + t) X Y)) (scaleSeq (X (B + t)) (B + t) Y)) n)
            (ppList_succ (B + t) X Y).symm)
      /-- The partial product $P_{B+t}$ is zero: its selector $X_{B+t}$ is false. -/
      have hPz : ∀ t, t < (B' - B) → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 43) _
          (BitSeq.zeroSeqs (scaleSeq (X (B + t)) (B + t) Y) 0 n) := fun t ht =>
        RealizesEach.zeroSeqs fun i _ hi => umulZeroLeft_scale_realizes hτ (X (B + t)) (B + t) Y
          (hX₁ (B + t) (by omega)) hYn hi (by omega)
          ((hXz t).zeroSeqs_bit (Nat.le_add_right B t) (by omega))
      /-- The zero law of addition at operands of depth $e+12$: $S_{B+t}+P_{B+t}\equiv_n
      S_{B+t}$. -/
      have hzero : ∀ t, t < (B' - B) → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 43) _
          (BitSeq.eqSeqs
            (uadd (usumB b' (ppList (B + t) X Y)) (scaleSeq (X (B + t)) (B + t) Y))
            (usumB b' (ppList (B + t) X Y)) n) := fun t ht =>
        ((hZe (usumB b' (ppList (B + t) X Y)) (scaleSeq (X (B + t)) (B + t) Y) n K (e + 12)
          (hS (B + t) (by omega)) (hPK (B + t) (by omega))).apply (r := n) (by omega)
          (length_uaddZeroLaw_hyps _ _ le_rfl) (hPz t ht)).left
      /-- Step ($t<(B' - B)$): $S_{B+t+1}\equiv S_{B+t}+P_{B+t}\equiv S_{B+t}\equiv S_B$. -/
      have hstep : ∀ t, t < (B' - B) → RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 43) _
          (Inv (t + 1)) := fun t ht =>
        ((hrec t ht).eqSeqs_trans (hzero t ht)).eqSeqs_trans (hline t t le_rfl ht.le)
      /-- The change of the block length for the $B$ partial products. -/
      have hblock : RealizesEach _ (H ∪ {S | ∃ j ≤ (B' - B), S ∈ Inv j}) (e + 43) _
          (BitSeq.eqSeqs (usumB b' (ppList B X Y)) (usumB b (ppList B X Y)) n) :=
        ((hBl b' b (ppList B X Y) n (2 * M₁ + 1) (e + 1) hb' hb (by rw [length_ppList]; omega)
          (by rw [length_ppList]; exact hB)
          (umulZero_bounded_ppList (hX₁.mono (by omega) le_rfl le_rfl)
            (hY₁.mono (by omega) le_rfl le_rfl))).of_le (d' := e + 43) (by omega)
          (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl
      /-- Assembly: the unrolled induction over $t=0,\dots,(B' - B)$ with $2n$ sequents per
      invariant; the conclusion is the last invariant followed by the change of the block
      length. -/
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ (B' - B), S ∈ Inv j}) (e + 43) _
          (BitSeq.eqSeqs (usumB b' (ppList (B + (B' - B)) X Y)) (usumB b (ppList B X Y)) n) :=
        (hline (B' - B) (B' - B) le_rfl le_rfl).eqSeqs_trans hblock
      have fin := RealizesEach.of_invariant Inv (B' - B) (ℓ := 2 * n)
        (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hmM) _) _)
      subst hK
      exact fin'.of_eq (congrArg (fun L => BitSeq.eqSeqs (usumB b' (ppList L X Y))
        (usumB b (ppList B X Y)) n) (by omega : B + (B' - B) = B'))
    case hf => poly_bdd⟩

/-- The generator of `umulWidthLaw.pack`. -/
def umulWidthLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b b' B B' : ℕ)
    (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulWidthLaw.pack τ κ).1 V b b' B B' X Y n

/-- `umulWidthLaw_derivable` with the generator named. -/
@[blueprint "uni:umulwidthlaw-realized"
  (statement := /-- The statement `umulWidthLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulWidthLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' B B' : ℕ) (X Y : BitSeq V) (n M e : ℕ),
      1 ≤ b → 1 ≤ b' → B ≤ B' → B ≤ 2 ^ b → B' ≤ 2 ^ b' → BitSeq.Bounded X B' M e →
      BitSeq.Bounded Y (n + 2 * b + 2 * b') M e →
        (umulWidthLaw b b' B B' X Y n).Realized (umulWidthLaw.gen τ κ V b b' B B' X Y n) (e + 43)
          (c * ((n + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) :=
  (umulWidthLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulWidthLaw_derivable`, from the pack. -/
theorem umulWidthLaw' : type_of% @TC0SubExp.ArithImpl.umulWidthLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulWidthLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b b' B B' X Y n M e h1 h2 h3 h4 h5 h6 h7
  exact (hc b b' B B' X Y n M e h1 h2 h3 h4 h5 h6 h7).derivable

/-- `umulEqZeroLaw_derivable` (`ArithImpl/MulLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umulEqZeroLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y : BitSeq V) (B' n M e : ℕ),
        1 ≤ b → B ≤ 2 ^ b → B + B' + Nat.clog 2 (B + 1) + 3 ≤ n → BitSeq.Bounded X B M e →
        BitSeq.Bounded Y (n + 2 * b) M e →
          (umulEqZeroLaw b B X Y B' n).Realized (ρ V b B X Y B' n) (e + 52)
            (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hEz⟩ := usumEqZeroLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b B X Y B' n M e hb hB hn hX
      hY => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. Notation:
      $P_j=X_j\cdot2^j\cdot Y$ ($(n+2b,2M_1+1,e+1)$-bounded); the product is $(n,K,e+12)$-bounded
      with $K=12\,(M_1^2(2M_1^2(2M_1+1)+4)+2)\,n^2+2M_1+1$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hBM : B ≤ M₁ := by omega
      have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
      have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (2 * M₁ + 1)) + 4) + 1 + 1) *
          n ^ 2 + (2 * M₁ + 1) := ⟨_, rfl⟩
      have hS : BitSeq.Bounded (usumB b (ppList B X Y)) n K (e + 12) :=
        (umulHigh_bounded_usumB_ppList (ℓ := M₁ * M₁) hX₁ (hY₁.mono (by omega) le_rfl le_rfl)
          (Nat.mul_le_mul hBM (by omega))).mono_bdd
      let H : Set (Sequent V) := {H | H ∈ (umulEqZeroLaw b B X Y B' n).hyps}
      /-- The hypotheses of the law: the product is zero up to $n$, and $Y_i\Rightarrow$ for
      $B'\le i<n$. -/
      have hUz : RealizesEach _ H (e + 52) _ (BitSeq.zeroSeqs (usumB b (ppList B X Y)) 0 n) :=
        (RealizesEach.zeroSeqs_of_hyps
          (fun S hS' => List.mem_append_left _ (List.mem_append_right _ hS'))
          (fun i _ hi => hS i hi)).mono_depth
      have hYz : RealizesEach _ H (e + 52) (M₁ + 1) (BitSeq.zeroSeqs Y B' n) :=
        (RealizesEach.zeroSeqs_of_hyps (fun S hS' => List.mem_append_right _ hS')
          (fun i _ hi => hYn i hi)).mono_depth
      /-- Every partial product vanishes from $B+B'$ on: the bit of $P_j$ at $i\ge B+B'$ is
      $X_j\wedge Y_{i-j}$ with $B'\le i-j<n$. -/
      have hPhigh : ∀ j, j < B → RealizesEach _ H (e + 52) _
          (BitSeq.zeroSeqs (scaleSeq (X j) j Y) (B + B') n) := fun j hj =>
        RealizesEach.zeroSeqs fun i hi hin => umulZeroRight_scale_realizes hτ (X j) j Y (hX₁ j hj)
        hYn
          hin (by omega) (fun _ => hYz.zeroSeqs_bit (i := i - j) (by omega) (by omega))
      have hh : RealizesEach _ H (e + 52) _ (usumEqZeroLaw b (ppList B X Y) (B + B') n).hyps :=
        hUz.append (umulZero_ppList_flatMap_realizesEach
          (F := fun Z => BitSeq.zeroSeqs Z (B + B') n) hPhigh)
      /-- The summands of a zero sum are zero, at entries of depth $e+1$ and the width $B+B'$
      (depth $e+49$): every partial product is zero up to $n$. -/
      have hall := ((hEz b (ppList B X Y) (B + B') n (2 * M₁ + 1) (e + 1) hb
        (by rw [length_ppList]; exact hB) (by rw [length_ppList]; exact hn)
        (umulZero_bounded_ppList hX₁ hY₁)).of_le (d' := e + 52) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
          (r := n + M₁ * n) le_rfl
          ((umulEqZero_length_usumEqZeroLaw_hyps b _ _ n).trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM)) _)) hh
      have hPz : ∀ j, j < B → RealizesEach _ H (e + 52) _
          (BitSeq.zeroSeqs (scaleSeq (X j) j Y) 0 n) := fun j hj =>
        hall.of_subset fun S hS' => List.mem_flatMap.2 ⟨_, mem_ppList.2 ⟨j, hj, rfl⟩, hS'⟩
      /-- For $j<B$ and $k<B'$ the bit $j+k<n$ of $P_j$ is $X_j\wedge Y_k$: it is false, so
      $X_j,Y_k\Rightarrow$. -/
      have hand : ∀ j, j < B → ∀ k, k < B' →
          Realizes _ H (e + 52) _ ([Formula.and [X j, Y k]] ⟹ []) := fun j hj k hk =>
        ((hPz j hj).zeroSeqs_bit (Nat.zero_le (j + k)) (by omega)).zero_congr
          (by rw [scaleSeq_of_le _ _ (Nat.le_add_right j k), Nat.add_sub_cancel_left])
      have hXY : ∀ j, j < B → ∀ k, k < B' → Realizes _ H (e + 52) _ ([X j, Y k] ⟹ []) :=
        fun j hj k hk =>
        (Law.realizes_step_of_abstract (hτ _) _ umulEqZeroSplitLaw_valid (k := 3) (by decide) _
          (umulEqZeroSplitLaw_subst (X j) (Y k))
          (umulZero_bit_atoms (hX₁ j hj) (hYn k (by omega))) (by omega)
          (RealizesEach.single (hand j hj k hk))).head
      /-- The $B$ cuts with the hypothesis $\Rightarrow X_0,\dots,X_{B-1}$ give
      $Y_k\Rightarrow$ for $k<B'$. -/
      have hcov : ∀ k, k < B' →
          (([Y k] : List (Formula V)) ⟹ (List.range B).map X).depth ≤ e + 52 ∧
            (([Y k] : List (Formula V)) ⟹ (List.range B).map X).size ≤ M₁ + M₁ * M₁ + 1 :=
        fun k hk =>
        have h := umulEqZero_cover_bdd hX₁ (hYn k (by omega))
        ⟨h.1.trans (by omega), h.2.trans (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ hBM) _) _)⟩
      have hcut : ∀ k, k < B' → Realizes _ H (e + 52) _ ([Y k] ⟹ []) := fun k hk =>
        umulEqZero_cut_realizes (m := M₁)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
          (fun j hj => hXY j hj k hk) hBM (hcov k hk).1 (hcov k hk).2
      have fin : RealizesEach _ H (e + 52) _ (BitSeq.zeroSeqs Y 0 B') :=
        RealizesEach.zeroSeqs fun k _ hk => hcut k hk
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umulEqZeroLaw.pack`. -/
def umulEqZeroLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b B : ℕ)
    (X Y : BitSeq V) (B' n : ℕ) :
    List (Derivation V) :=
  (umulEqZeroLaw.pack τ κ).1 V b B X Y B' n

/-- `umulEqZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:umuleqzerolaw-realized"
  (statement := /-- The statement `umulEqZeroLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulEqZeroLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b B : ℕ) (X Y : BitSeq V) (B' n M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → B + B' + Nat.clog 2 (B + 1) + 3 ≤ n → BitSeq.Bounded X B M e →
      BitSeq.Bounded Y (n + 2 * b) M e →
        (umulEqZeroLaw b B X Y B' n).Realized (umulEqZeroLaw.gen τ κ V b B X Y B' n) (e + 52)
          (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (umulEqZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulEqZeroLaw_derivable`, from the pack. -/
theorem umulEqZeroLaw' : type_of% @TC0SubExp.ArithImpl.umulEqZeroLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulEqZeroLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b B X Y B' n M e h1 h2 h3 h4 h5
  exact (hc b B X Y B' n M e h1 h2 h3 h4 h5).derivable

end ArithImpl

end TC0SubExp
