import TC0SubExp.Uniform.Pilot.AddLaw

/-!
# A generator of the carry recurrence (stage U1a, part B)

`carryRecLaw_derivable` and `carryRec_derivesEach` of `ArithImpl/AddLawsUnsigned.lean` with
their derivations named, relative to a family `τ` of generators of the small-tautology lemma:

* `carryRecLaw.pack τ`: the pack of the law (a constant `∃ c` in front, three steps from
  abstract laws, two disjunction rules over the carry terms). The proof is the proof of the
  library after renaming; the generator is found by unification.
* `carryRecGen τ : CarryFam` and `isCarryRecGen_carryRecGen : (∀ q, IsTautGen (τ q)) →
  IsCarryRecGen (carryRecGen τ)`: the specification of the pilot (`IsCarryRecGen`,
  `AddLaw.lean`) is met without choice. With `τ = PTK.tautFam` (`Taut.lean`) the generator is
  closed (`AddLawClosed.lean`).

The generator needs no decidable equality of the variables of the operands: the tautology
generator is applied to the three abstract laws over the atoms `Fin 5`, `Fin 3`, `Fin 4` only.

## The tool lemmas below it (`ArithImpl/LawCalc.lean`, `Proof/Threshold.lean`)

* `Realizes.of_ruleFam`: a rule applied to a family of premises indexed by a list (the
  primitive `PTK.Derives.of_rule`; generator `l.flatMap σ ++ [r.conclusion]`).
* `orIntroLe.pack`, `andElimLe.pack` (`Derives.or_intro_le`, `Derives.and_elim_le` with the
  proofs of `Derives.or_intro`, `Derives.and_elim` inlined): plain compositions.
* `andOfSubset.gen`, `Realizes.and_of_subset` (`Derives.and_of_subset`): a family over the
  list `Bs`, generator by hand; `andLAndOfSubset.pack` (`Derives.andL_and_of_subset`).
* `Realizes.orL_uniform`, `Realizes.orL_append_single` (`Derives.orL_uniform`,
  `Derives.orL_append`): the families of the library are indexed by membership in a list of
  formulas (`∀ A ∈ As, …`); here they are indexed by a list of indices `l` with `As = l.map g`.
  `orL_append` is stated for a second family with one member, the only case that the carry
  recurrence uses.
* `carryArgs`, `carryTerm_succ_eq`: the arguments of a carry term as a term (the library takes
  them from an existence statement, `carryTerm_succ_of_lt`).
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {π π₁ π₂ : Derivation V} {d s t : ℕ}
  {A B : Formula V} {Γ Δ : List (Formula V)}

/-! ### Tools -/

/-- A realizer of a sequent realizes an equal sequent (the realizer form of a rewriting step
`rw [e]` in front of a derivability goal). -/
theorem Realizes.of_eq {S S' : Sequent V} (e : S = S') (h : Realizes π hyps d s S) :
    Realizes π hyps d s S' :=
  e ▸ h

/-- A rule applied to a family of realized premises indexed by a list (`PTK.Derives.of_rule`):
the generator is the concatenation of the derivations of the premises, then one line. -/
theorem Realizes.of_ruleFam {ι : Type*} (r : Rule V) (l : List ι) {f : ι → Sequent V}
    {σ : ι → Derivation V} {t : ι → ℕ} (hr : r.premises = l.map f)
    (h : ∀ i ∈ l, Realizes (σ i) hyps d (t i) (f i)) :
    Realizes (l.flatMap σ ++ [r.conclusion]) hyps (max d r.conclusion.depth)
      ((l.map t).sum + r.conclusion.size) r.conclusion := by
  obtain ⟨hπ, hmem, hd, hs⟩ := realizesAll_flatMap l h
  refine ⟨hπ.concat_rule r (by rw [hr]; exact hmem), by simp, ?_, ?_⟩
  · rw [Derivation.depth_concat]
    exact max_le_max hd le_rfl
  · rw [Derivation.size_concat]
    exact Nat.add_le_add_right hs _

/-- Disjunction introduction with a budget (`PTK.Derives.or_intro_le`, with the proof of
`PTK.Derives.or_intro`). -/
def orIntroLe.pack (A : Formula V) (As : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d N : ℕ}, A ∈ As →
      (Formula.or As).depth ≤ d → (Formula.or As).size ≤ N →
      Realizes ρ hyps d (6 * N) ([A] ⟹ [Formula.or As])} :=
  ⟨_, fun {hyps d N} hA hd hN => by
    rw [depth_thr] at hd
    rw [size_thr] at hN
    have h1 := size_le_sizeList hA
    have h2 := depth_le_depthList hA
    have a0 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 2) ([A] ⟹ [A]) :=
      Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    have a1 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 2 + (2 * sizeList As + 2))
        ([A] ⟹ As ++ []) :=
      a0.weaken_le (List.Subset.refl _) (by simp [hA]) (by seq_arith) (by seq_arith)
    have c : Realizes _ hyps (depthList As + 1)
        (2 * sizeList As + 2 + (2 * sizeList As + 2) + (2 * sizeList As + 2))
        ([A] ⟹ [thr 1 As]) :=
      Realizes.rule₁_le (.orR As [A] []) rfl rfl a1 (by seq_arith) (by seq_arith)
    exact c.mono_bounds hd (by omega)⟩

/-- The generator of `orIntroLe.pack`. -/
def orIntroLe.gen (A : Formula V) (As : List (Formula V)) : Derivation V :=
  (orIntroLe.pack A As).1

theorem Realizes.or_intro_le {As : List (Formula V)} {N : ℕ} (hA : A ∈ As)
    (hd : (Formula.or As).depth ≤ d) (hN : (Formula.or As).size ≤ N) :
    Realizes (orIntroLe.gen A As) hyps d (6 * N) ([A] ⟹ [Formula.or As]) :=
  (orIntroLe.pack A As).2 hA hd hN

example : type_of% @Derives.or_intro_le.{u} := fun hA hd hN =>
  (Realizes.or_intro_le hA hd hN).derives

/-- Conjunction elimination with a budget (`PTK.Derives.and_elim_le`, with the proof of
`PTK.Derives.and_elim`). -/
def andElimLe.pack (A : Formula V) (As : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d N : ℕ}, A ∈ As →
      (Formula.and As).depth ≤ d → (Formula.and As).size ≤ N →
      Realizes ρ hyps d (6 * N) ([Formula.and As] ⟹ [A])} :=
  ⟨_, fun {hyps d N} hA hd hN => by
    rw [depth_thr] at hd
    rw [size_thr] at hN
    have h1 := size_le_sizeList hA
    have h2 := depth_le_depthList hA
    have a0 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 2) ([A] ⟹ [A]) :=
      Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    have a1 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 2 + (2 * sizeList As + 2))
        (As ++ [] ⟹ [A]) :=
      a0.weaken_le (by simp [hA]) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have c : Realizes _ hyps (depthList As + 1)
        (2 * sizeList As + 2 + (2 * sizeList As + 2) + (2 * sizeList As + 2))
        ([thr As.length As] ⟹ [A]) :=
      Realizes.rule₁_le (.andL As [] [A]) rfl rfl a1 (by seq_arith) (by seq_arith)
    exact c.mono_bounds hd (by omega)⟩

/-- The generator of `andElimLe.pack`. -/
def andElimLe.gen (A : Formula V) (As : List (Formula V)) : Derivation V :=
  (andElimLe.pack A As).1

theorem Realizes.and_elim_le {As : List (Formula V)} {N : ℕ} (hA : A ∈ As)
    (hd : (Formula.and As).depth ≤ d) (hN : (Formula.and As).size ≤ N) :
    Realizes (andElimLe.gen A As) hyps d (6 * N) ([Formula.and As] ⟹ [A]) :=
  (andElimLe.pack A As).2 hA hd hN

example : type_of% @Derives.and_elim_le.{u} := fun hA hd hN =>
  (Realizes.and_elim_le hA hd hN).derives

/-- The generator of `PTK.Derives.and_of_subset`: for each formula `A` of `Bs` the initial
sequent `A ⟹ A` weakened to `Γ ⟹ A`, then the conjunction rule. -/
def andOfSubset.gen (Bs Γ : List (Formula V)) : Derivation V :=
  (Bs.flatMap fun A => weakenLe.gen [A] [A] Γ [A] (rule₀Le.gen ([A] ⟹ [A]))) ++
    [Γ ⟹ [Formula.and Bs]]

/-- A conjunction of formulas of the antecedent (`PTK.Derives.and_of_subset`). The family of
premises is indexed by the list `Bs` itself. -/
theorem Realizes.and_of_subset {Bs : List (Formula V)} {N : ℕ} (hsub : Bs ⊆ Γ)
    (hd : depthList Γ ≤ d) (hd' : depthList Bs + 1 ≤ d)
    (hN : sizeList Γ + sizeList Bs + 2 ≤ N) :
    Realizes (andOfSubset.gen Bs Γ) hyps d (4 * N ^ 2) (Γ ⟹ [Formula.and Bs]) := by
  have prem : ∀ A ∈ Bs, Realizes (weakenLe.gen [A] [A] Γ [A] (rule₀Le.gen ([A] ⟹ [A]))) hyps d
      (3 * N) (Γ ⟹ A :: []) := by
    intro A hA
    have hAs := size_le_sizeList hA
    have hAd := depth_le_depthList hA
    have a0 : Realizes _ hyps d (2 * N) ([A] ⟹ [A]) :=
      Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    exact (a0.weaken_le (Γ' := Γ) (Δ' := [A]) (L := N)
      (List.cons_subset.2 ⟨hsub hA, List.nil_subset _⟩) (List.Subset.refl _) (by seq_arith)
      (by seq_arith)).mono_bounds le_rfl (by omega)
  have key := Realizes.of_ruleFam (hyps := hyps) (.andR Bs Γ []) Bs (t := fun _ => 3 * N) rfl
    prem
  have h1 : (Bs.map fun _ => 3 * N).sum = Bs.length * (3 * N) := sum_map_const _ _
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

example : type_of% @Derives.and_of_subset.{u} := fun hsub hd hd' hN =>
  (Realizes.and_of_subset hsub hd hd' hN).derives

/-- From a conjunction to a conjunction of some of its arguments and of formulas of the context
(`PTK.Derives.andL_and_of_subset`). -/
def andLAndOfSubset.pack (As Bs Γ : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d N : ℕ}, Bs ⊆ As ++ Γ →
      depthList As + 1 ≤ d → depthList Γ ≤ d → depthList Bs + 1 ≤ d →
      sizeList As + sizeList Γ + sizeList Bs + 3 ≤ N →
      Realizes ρ hyps d (5 * N ^ 2) (Formula.and As :: Γ ⟹ [Formula.and Bs])} :=
  ⟨_, fun {hyps d N} hsub hdA hdΓ hdB hN => by
    have h := Realizes.and_of_subset (hyps := hyps) (d := d) (N := N) hsub (by seq_arith) hdB
      (by seq_arith)
    have h5 : N ≤ N * N := Nat.le_mul_self N
    refine (Realizes.rule₁_le (S := Formula.and As :: Γ ⟹ [Formula.and Bs])
      (.andL As Γ [Formula.and Bs]) rfl rfl h (L := N) (by seq_arith)
      (by seq_arith)).mono_bounds le_rfl ?_
    rw [sq]
    omega⟩

/-- The generator of `andLAndOfSubset.pack`. -/
def andLAndOfSubset.gen (As Bs Γ : List (Formula V)) : Derivation V :=
  (andLAndOfSubset.pack As Bs Γ).1

theorem Realizes.andL_and_of_subset {As Bs : List (Formula V)} {N : ℕ} (hsub : Bs ⊆ As ++ Γ)
    (hdA : depthList As + 1 ≤ d) (hdΓ : depthList Γ ≤ d) (hdB : depthList Bs + 1 ≤ d)
    (hN : sizeList As + sizeList Γ + sizeList Bs + 3 ≤ N) :
    Realizes (andLAndOfSubset.gen As Bs Γ) hyps d (5 * N ^ 2)
      (Formula.and As :: Γ ⟹ [Formula.and Bs]) :=
  (andLAndOfSubset.pack As Bs Γ).2 hsub hdA hdΓ hdB hN

example : type_of% @Derives.andL_and_of_subset.{u} := fun hsub hdA hdΓ hdB hN =>
  (Realizes.andL_and_of_subset hsub hdA hdΓ hdB hN).derives

/-- Disjunction left with a uniform bound (`PTK.Derives.orL_uniform`), for a family indexed by
a list: the derivations of the premises, then one line. -/
theorem Realizes.orL_uniform {ι : Type*} (l : List ι) {g : ι → Formula V} {σ : ι → Derivation V}
    {m N : ℕ} (h : ∀ i ∈ l, Realizes (σ i) hyps d t (g i :: Γ ⟹ Δ)) (hm : l.length ≤ m)
    (hd : (Formula.or (l.map g) :: Γ ⟹ Δ).depth ≤ d)
    (hN : (Formula.or (l.map g) :: Γ ⟹ Δ).size ≤ N) :
    Realizes (l.flatMap σ ++ [Formula.or (l.map g) :: Γ ⟹ Δ]) hyps d (m * t + N)
      (Formula.or (l.map g) :: Γ ⟹ Δ) := by
  have key := Realizes.of_ruleFam (hyps := hyps) (.orL (l.map g) Γ Δ) l
    (f := fun i => g i :: Γ ⟹ Δ) (t := fun _ => t) (by simp [Rule.premises]) h
  rw [sum_map_const] at key
  exact key.mono_bounds (max_le le_rfl hd) (Nat.add_le_add (Nat.mul_le_mul_right t hm) hN)

/-- Disjunction left for a list with one more formula at the end (`PTK.Derives.orL_append` with
a second family of one member): the derivations of the premises, then one line. -/
theorem Realizes.orL_append_single {ι : Type*} (l : List ι) {g : ι → Formula V}
    {σ : ι → Derivation V} {π' : Derivation V} {t' m N : ℕ}
    (hA : ∀ i ∈ l, Realizes (σ i) hyps d t (g i :: Γ ⟹ Δ))
    (hB : Realizes π' hyps d t' (B :: Γ ⟹ Δ)) (hm : l.length ≤ m)
    (hd : (Formula.or (l.map g ++ [B]) :: Γ ⟹ Δ).depth ≤ d)
    (hN : (Formula.or (l.map g ++ [B]) :: Γ ⟹ Δ).size ≤ N) :
    Realizes (l.flatMap σ ++ π' ++ [Formula.or (l.map g ++ [B]) :: Γ ⟹ Δ]) hyps d
      (m * t + t' + N) (Formula.or (l.map g ++ [B]) :: Γ ⟹ Δ) := by
  obtain ⟨hπ₁, hmem₁, hd₁, hs₁⟩ := realizesAll_flatMap_const l hA
  obtain ⟨hπ₂, hl₂, hd₂, hs₂⟩ := hB
  refine ⟨(hπ₁.append hπ₂).concat_rule (.orL (l.map g ++ [B]) Γ Δ) ?_, by simp, ?_, ?_⟩
  · intro P hP
    have hP' : P ∈ (l.map g ++ [B]).map fun A => A :: Γ ⟹ Δ := hP
    rw [List.map_append, List.mem_append, List.map_map] at hP'
    rcases hP' with hP' | hP'
    · exact List.mem_append_left _ (hmem₁ P hP')
    · rw [List.map_singleton, List.mem_singleton] at hP'
      rw [hP']
      exact List.mem_append_right _ (List.mem_of_getLast? hl₂)
  · rw [Derivation.depth_concat, Derivation.depth_append]
    exact max_le (max_le hd₁ hd₂) hd
  · rw [Derivation.size_concat, Derivation.size_append]
    have h1 : l.length * t ≤ m * t := Nat.mul_le_mul_right t hm
    have h3 : (Formula.or (l.map g ++ [B]) :: Γ ⟹ Δ).size ≤ N := hN
    omega

end PTK

namespace ArithImpl

open PTK

variable {V : Type u}

/-! ### The structural part of the carry recurrence -/

/-- The arguments of the carry term `T_j` of `C_i(X, Y)`: `X_j, Y_j, X_k ∨ Y_k` (`j < k < i`).
(The library takes this list from an existence statement, `carryTerm_succ_of_lt`.) -/
def carryArgs (X Y : BitSeq V) (i j : ℕ) : List (Formula V) :=
  X j :: Y j :: (List.range' (j + 1) (i - (j + 1))).map fun k => Formula.or [X k, Y k]

theorem carryTerm_eq (X Y : BitSeq V) (i j : ℕ) :
    carryTerm X Y i j = Formula.and (carryArgs X Y i j) := rfl

/-- For `j < i` the carry term `T'_j` of `C_{i+1}` is the carry term `T_j` of `C_i` with one
more argument `X_i ∨ Y_i` (`carryTerm_succ_of_lt` with the list named). -/
theorem carryTerm_succ_eq (X Y : BitSeq V) {i j : ℕ} (hj : j < i) :
    carryTerm X Y (i + 1) j = Formula.and (carryArgs X Y i j ++ [Formula.or [X i, Y i]]) := by
  have hr : i + 1 - (j + 1) = (i - (j + 1)) + 1 := by omega
  have hi : j + 1 + (i - (j + 1)) = i := by omega
  rw [carryTerm, hr, List.range'_concat]
  simp only [List.map_append, List.map_cons, List.map_nil, one_mul, hi]
  rfl

/-- The structural part of the carry recurrence (`carryTerm_derives`), with the three
generators named. -/
theorem realizes_carryTerm {hyps : Set (Sequent V)} {X Y : BitSeq V} {i j M e D : ℕ}
    (hX : BitSeq.Bounded X (i + 1) M e) (hY : BitSeq.Bounded Y (i + 1) M e) (hj : j < i)
    (hD : e + 3 ≤ D) :
    Realizes (andLAndOfSubset.gen (carryArgs X Y i j ++ [Formula.or [X i, Y i]])
        (carryArgs X Y i j) []) hyps D (5 * (2 * carrySize (i + 1) M + 2 * M + 4) ^ 2)
        ([carryTerm X Y (i + 1) j] ⟹ [carryTerm X Y i j]) ∧
      Realizes (andElimLe.gen (Formula.or [X i, Y i])
        (carryArgs X Y i j ++ [Formula.or [X i, Y i]])) hyps D (6 * carrySize (i + 1) M)
        ([carryTerm X Y (i + 1) j] ⟹ [Formula.or [X i, Y i]]) ∧
      Realizes (andLAndOfSubset.gen (carryArgs X Y i j)
        (carryArgs X Y i j ++ [Formula.or [X i, Y i]]) [Formula.or [X i, Y i]]) hyps D
        (5 * (2 * carrySize (i + 1) M + 2 * M + 4) ^ 2)
        ([carryTerm X Y i j, Formula.or [X i, Y i]] ⟹ [carryTerm X Y (i + 1) j]) := by
  have hXi := hX i (Nat.lt_succ_self i)
  have hYi := hY i (Nat.lt_succ_self i)
  have h1 := size_depth_carryTerm_le hX hY (Nat.le_succ i) hj
  have h2 := size_depth_carryTerm_le hX hY le_rfl (Nat.lt_succ_of_lt hj)
  /-- $T_j=\bigwedge\mathbf A$ and $T'_j=\bigwedge(\mathbf A,p)$: conjunction left, then
  conjunction right on weakened initial sequents. -/
  rw [carryTerm_succ_eq X Y hj] at h2 ⊢
  rw [carryTerm_eq X Y i j] at h1 ⊢
  generalize carryArgs X Y i j = As at h1 h2 ⊢
  exact ⟨Realizes.andL_and_of_subset (fun A hA => by simp [hA]) (by bit_arith) (by bit_arith)
      (by bit_arith) (by bit_arith),
    Realizes.and_elim_le (by simp) (by bit_arith) h2.1,
    Realizes.andL_and_of_subset (List.Subset.refl _) (by bit_arith) (by bit_arith)
      (by bit_arith) (by bit_arith)⟩

/-! ### The carry recurrence -/

/-- The carry recurrence in PTK (`carryRecLaw_derivable`), with the derivations named: a pack
with a constant in front, relative to a family `τ` of generators of the small-tautology lemma.
The generator is a function of `V, X, Y, i`, found by unification. -/
def carryRecLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (i M e : ℕ),
        BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
          (carryRecLaw X Y i).Realized (ρ V X Y i) (e + 12) (c * ((i + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y i M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc i M)⟩
    case core =>
      let H : Set (Sequent V) := {H | H ∈ (carryRecLaw X Y i).hyps}
      have hXi := hX i (Nat.lt_succ_self i)
      have hYi := hY i (Nat.lt_succ_self i)
      have hC := size_depth_carry_le hX hY (Nat.le_succ i)
      have hC' := size_depth_carry_le hX hY (le_refl (i + 1))
      have hT := fun j (hj : j < i) => size_depth_carryTerm_le hX hY (Nat.le_succ i) hj
      have hT' := fun j (hj : j < i) =>
        size_depth_carryTerm_le hX hY (le_refl (i + 1)) (Nat.lt_succ_of_lt hj)
      have hstr := fun j (hj : j < i) =>
        realizes_carryTerm (hyps := H) (D := e + 12) hX hY hj (by omega)
      have hTC : ∀ j < i, Realizes _ H (e + 12) _ ([carryTerm X Y i j] ⟹ [carry X Y i]) :=
        fun j hj => Realizes.or_intro_le (N := carrySize (i + 1) M)
          (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) (hC.2.trans (by omega)) hC.1
      have hTC' : ∀ j < i,
          Realizes _ H (e + 12) _ ([carryTerm X Y (i + 1) j] ⟹ [carry X Y (i + 1)]) :=
        fun j hj => Realizes.or_intro_le (N := carrySize (i + 1) M)
          (List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_lt hj), rfl⟩)
          (hC'.2.trans (by omega)) hC'.1
      have hfwd : ∀ j < i, Realizes _ H (e + 12) _
          ([carryTerm X Y (i + 1) j] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) := fun j hj =>
        (Law.realizes_step_of_abstract (hτ _) _ carryTermLaw_valid (k := 3) (by decide) _
          (carryTermLaw_subst (X i) (Y i) (carry X Y i) (carryTerm X Y i j)
            (carryTerm X Y (i + 1) j))
          (M := carrySize (i + 1) M + M) (e := e + 3)
          (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
            bdd_vecCons (bdd_mono hC) <| bdd_vecCons (bdd_mono (hT j hj)) <|
            bdd_vecCons (bdd_mono (hT' j hj)) bdd_vecEmpty)
          (by omega)
          (RealizesEach.cons (hstr j hj).1 <| RealizesEach.cons (hTC j hj) <|
            RealizesEach.single (hstr j hj).2.1)).head
      have hgen : Realizes _ H (e + 12) _
          ([Formula.and [X i, Y i]] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) :=
        (Law.realizes_step_of_abstract (hτ _) _ carryGenLaw_valid (k := 3) (by decide) _
          (carryGenLaw_subst (X i) (Y i) (carry X Y i))
          (M := carrySize (i + 1) M + M) (e := e + 3)
          (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
            bdd_vecCons (bdd_mono hC) bdd_vecEmpty)
          (by omega) RealizesEach.nil).head
      have fwd : Realizes _ H (e + 12) _
          ([carry X Y (i + 1)] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) :=
        Realizes.of_eq (by rw [carry_succ])
          (Realizes.orL_append_single (List.range i) (g := carryTerm X Y (i + 1)) (m := i)
            (N := 2 * carrySize (i + 1) M + 2 * M + 4)
            (fun j hj => hfwd j (List.mem_range.1 hj)) hgen (by simp)
            (by rw [← carry_succ]; bit_arith) (by rw [← carry_succ]; bit_arith))
      have hand : Realizes _ H (e + 12) _ ([Formula.and [X i, Y i]] ⟹ [carry X Y (i + 1)]) :=
        Realizes.of_eq (by rw [carry_succ])
          (Realizes.or_intro_le (N := carrySize (i + 1) M) (by simp)
            (by rw [← carry_succ]; exact hC'.2.trans (by omega))
            (by rw [← carry_succ]; exact hC'.1))
      have hback : ∀ j < i, Realizes _ H (e + 12) _
          ([carryTerm X Y i j, Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]) := fun j hj =>
        (hstr j hj).2.2.cut_append_le (Γ₁ := [carryTerm X Y i j, Formula.or [X i, Y i]])
          (Δ₁ := []) (Γ₂ := []) (Δ₂ := [carry X Y (i + 1)]) (hTC' j hj)
      have hpc : Realizes _ H (e + 12) _
          ([Formula.or [X i, Y i], carry X Y i] ⟹ [carry X Y (i + 1)]) :=
        (Realizes.orL_uniform (List.range i) (g := carryTerm X Y i)
          (Γ := [Formula.or [X i, Y i]]) (Δ := [carry X Y (i + 1)]) (m := i)
          (N := 2 * carrySize (i + 1) M + 2 * M + 4)
          (fun j hj => hback j (List.mem_range.1 hj)) (by simp)
          (by
            change (carry X Y i :: [Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]).depth ≤ e + 12
            bit_arith)
          (by
            change (carry X Y i :: [Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]).size ≤ _
            bit_arith)).weaken_le (Γ' := [Formula.or [X i, Y i], carry X Y i])
          (L := 2 * carrySize (i + 1) M + 2 * M + 4)
          (List.cons_subset.2 ⟨by simp [carry], by simp⟩) (List.Subset.refl _) (by bit_arith)
          (by bit_arith)
      have back : Realizes _ H (e + 12) _
          ([maj3 (X i) (Y i) (carry X Y i)] ⟹ [carry X Y (i + 1)]) :=
        (Law.realizes_step_of_abstract (hτ _) _ carryBackLaw_valid (k := 3) (by decide) _
          (carryBackLaw_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)))
          (M := carrySize (i + 1) M + M) (e := e + 3)
          (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
            bdd_vecCons (bdd_mono hC) <| bdd_vecCons (bdd_mono hC') bdd_vecEmpty)
          (by omega) (RealizesEach.cons hand (RealizesEach.single hpc))).head
      exact RealizesEach.iffSeqs fwd back
    case hf => poly_bdd⟩

/-- **The generator of the carry recurrence**, relative to a family `τ` of generators of the
small-tautology lemma: for bit sequences `X`, `Y` and a position `i`, the two derivations of
`C_{i+1}(X, Y) ⟺ maj(X_i, Y_i, C_i(X, Y))`. -/
@[blueprint "uni:carry-rec-gen"
  (statement := /-- The \emph{generator of the carry recurrence}
    $\kappa_\tau(X,Y,i)$, relative to a family $\tau$ of generators of the small-tautology
    lemma: the two lists of lines that the proof of the carry recurrence writes for
    $C_{i+1}(X,Y)\Rightarrow\mathrm{maj}(X_i,Y_i,C_i(X,Y))$ (one step from an abstract law for
    each of the $i+1$ carry terms of $C_{i+1}$, then disjunction left) and for the converse
    (one cut for each carry term of $C_i$, disjunction left, one step from an abstract
    law). -/)]
def carryRecGen (τ : TautFam) : CarryFam.{u} := (carryRecLaw.pack τ).1

/-- The carry recurrence with its generator (`carryRecLaw_derivable`). -/
theorem carryRecLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (i M e : ℕ),
      BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
        (carryRecLaw X Y i).Realized (carryRecGen τ V X Y i) (e + 12)
          (c * ((i + 1) * (M + 1)) ^ c) :=
  (carryRecLaw.pack τ).2 hτ

/-- **The specification of the pilot is met without choice**: `carryRecGen τ` is a generator of
the carry recurrence in the sense of `IsCarryRecGen` (`carryRec_derivesEach`), for every family
`τ` of generators of the small-tautology lemma. -/
@[blueprint "uni:is-carry-rec-gen-carry-rec-gen"
  (statement := /-- If $\tau$ is a family of generators of the small-tautology lemma, then
    $\kappa_\tau$ is a generator of the carry recurrence: it satisfies the specification
    \texttt{IsCarryRecGen} with the depth $e+12$ and a size bound $c((n+1)(M+1))^c$. -/)]
theorem isCarryRecGen_carryRecGen {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    IsCarryRecGen (carryRecGen.{u} τ) := by
  obtain ⟨c, hc⟩ := carryRecLaw_realized.{u} hτ
  exact ⟨c, fun hyps X Y n M e i hX hY hi =>
    ((hc X Y i M e (hX.mono hi le_rfl le_rfl) (hY.mono hi le_rfl le_rfl)).apply_nil
      rfl).mono_bounds le_rfl (polyBound_mono hi.le le_rfl)⟩

/-- The statements of the library, `carryRecLaw_derivable` and `carryRec_derivesEach`, from the
pack. -/
example : type_of% @carryRecLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨c, hc⟩ := carryRecLaw_realized.{u} hτ
  ⟨c, fun X Y i M e hX hY => (hc X Y i M e hX hY).derivable⟩

example : type_of% @carryRec_derivesEach.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨c, hc⟩ := isCarryRecGen_carryRecGen.{u} hτ
  ⟨c, fun hyps X Y n M e i hX hY hi => (hc hyps X Y n M e i hX hY hi).derivesEach⟩

end ArithImpl

end TC0SubExp
