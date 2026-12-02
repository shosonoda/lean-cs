import TC0SubExp.Uniform.Pilot.Law2Tools
import TC0SubExp.Uniform.Pilot.CarryRec

/-!
# The remaining tool lemmas of `LawCalc.lean` with generators (stage U1b, part T)

The statements of `ArithImpl/LawCalc.lean` (and `ArithImpl/LawTools.lean`) that produce
derivations and had no realizer form in the pilot, in the conventions of `LawTools.lean`,
`LawStep.lean` and `Law2Tools.lean` (lists of derivations aligned with lists of sequents,
generators written in the statement, a family `∀ A ∈ As, Derives …` as a list of indices and a
function into derivations). Library theorem and realizer form:

* `iffSeqs_of_false` / `_of_true` / `_of_empty` (`DerivesEach`): two weakenings;
* `DerivesAll.derivesEach`, `Law.Derivable.of_derivesAll`: `Derivation.upTo` on every sequent;
* `Law.Derivable.of_concl_eq`, `derivable_iff_derivesEach`: the same list (the latter is the
  definition of `Law.Realized`);
* `Derives.bot_nil`: one line;
* `Derives.cut_succ_list_le`, `cut_succ_all_le`: `cutSuccList.pack`, a recursion on the list;
* `Derives.andR_uniform`, `Derives.orL_append`: the premises, then one line;
* `DerivesEach.eqSeqs_{mono, congr, split}`, `zeroSeqs_{mono, cons_bit, append_mono,
  of_eqSeqs_zeroSeqs}`: by positions;
* `DerivesEach.interface_eqSeqs`, `of_interface_eqSeqs`: `πs₁ ++ πs₂`, `take`, `drop`.

Not converted (they need a new design): `DerivesEach.of_subset` (no generator: it selects a
member by a proof of membership), and the case distinctions `Derives.by_cases_hyp`,
`DerivesEach.by_cases_hyp`, `by_cases_hyp_le`, `Derives.by_cases_list`,
`DerivesEach.by_cases_list`, `by_cases_range`, `by_cases_range₂` (they use the deduction theorem
`Derives.addCtx`, an induction on a derivation that has to know the rule of every line).

Eleven of the proofs below were left as holes with hints by the agent that wrote the
statements and were filled by language models (each candidate compiled); the others are
the templates.
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {π π₁ π₂ : Derivation V}
  {πs πs₁ πs₂ : List (Derivation V)} {d s s₁ s₂ : ℕ} {F G : Formula V} {X Y : BitSeq V}

/-! ### Equivalences of false, true and unconditional formulas -/

/-- `DerivesEach.iffSeqs_of_false`: two weakenings. -/
theorem RealizesEach.iffSeqs_of_false {M : ℕ} (hF : Realizes π₁ hyps d s₁ ([F] ⟹ []))
    (hG : Realizes π₂ hyps d s₂ ([G] ⟹ [])) (bF : F.size ≤ M ∧ F.depth ≤ d)
    (bG : G.size ≤ M ∧ G.depth ≤ d) :
    RealizesEach [weakenLe.gen [F] [] [F] [G] π₁, weakenLe.gen [G] [] [G] [F] π₂] hyps d
      ((s₁ + (2 * M + 1)) + (s₂ + (2 * M + 1))) (Formula.iffSeqs F G) :=
  RealizesEach.iffSeqs
    (hF.weaken_le (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith))
    (hG.weaken_le (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith))

/-! ### One derivation containing all the sequents: a derivation of each -/

/-- `DerivesAll.derivesEach`: the derivation is truncated after the first occurrence of each
sequent (same bounds; this is the field `upTo` of the model). -/
theorem RealizesAll.realizesEach_upTo [DecidableEq (Sequent V)] {Ps : List (Sequent V)}
    (h : RealizesAll π hyps d s Ps) :
    RealizesEach (Ps.map fun P => Derivation.upTo P π) hyps d s Ps := by
  have := realizesEach_map Ps (f := id) (σ := fun P => Derivation.upTo P π) fun P hP =>
    h.realizes_upTo hP
  rwa [List.map_id] at this

example : type_of% @DerivesAll.derivesEach.{u} := fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizesAll
  exact h.realizesEach_upTo.derivesEach

/-! ### The consequence for laws -/

namespace Law

/-- `Law.Derivable.of_derivesAll`: one derivation that contains all the conclusions, truncated
after each of them. -/
theorem Realized.of_realizesAll [DecidableEq (Sequent V)] {L : Law V} {π : Derivation V}
    (h : RealizesAll π {H | H ∈ L.hyps} d s L.concl) :
    L.Realized (L.concl.map fun P => Derivation.upTo P π) d s :=
  h.realizesEach_upTo

/-- `Law.Derivable.of_concl_eq` (and `Law.derivable_iff_derivesEach`, which is the definition
of `Law.Realized`): the same list. -/
theorem Realized.of_concl_eq {L : Law V} {Ps : List (Sequent V)}
    (h : RealizesEach πs {H | H ∈ L.hyps} d s Ps) (e : L.concl = Ps) : L.Realized πs d s :=
  by subst e; exact h

end Law

/-! ### Cutting a list of succedent formulas -/

/-- Pack of `PTK.Derives.cut_succ_list_le`, for a family of cut formulas `g i` with derivations
`σ i` indexed by a list. The recursion is the induction of the library proof; it changes the
derivation that is passed on (the cut with the first formula is applied to it). -/
def cutSuccList.pack {ι : Type*} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) : (l : List ι) → (π : Derivation V) →
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s t m L : ℕ},
      (∀ i ∈ l, Realizes (σ i) hyps d t (g i :: Γ ⟹ Δ)) →
      Realizes π hyps d s (Γ ⟹ l.map g ++ Δ) → l.length ≤ m →
      Sequent.size (Γ ⟹ l.map g ++ Δ) ≤ L →
      Realizes ρ hyps d (s + m * (t + 5 * L)) (Γ ⟹ Δ)}
  | [], π => ⟨_, fun {hyps d s t m L} _ h _ _ => by
      have h' : Realizes π hyps d s (Γ ⟹ Δ) := by simpa using h
      exact h'.mono_bounds le_rfl (Nat.le_add_right _ _)⟩
  | i :: l, π => ⟨_, fun {hyps d s t m L} hAs h hm hL => by
      have h' : Realizes π hyps d s (Γ ⟹ g i :: (l.map g ++ Δ)) := h
      have hL' : (Γ ⟹ g i :: (l.map g ++ Δ)).size ≤ L := hL
      have hd := h'.depth_le
      simp only [Sequent.size_mk, Sequent.depth_mk, sizeList_cons, depthList_cons] at hd hL'
      have c := h'.cut_le (Γ := Γ) (Δ := l.map g ++ Δ) (L := L) (hAs i List.mem_cons_self)
        (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _)
        (List.subset_append_right _ _) (by simp only [Sequent.depth_mk]; omega)
        (by simp only [Sequent.size_mk]; omega) (by omega)
      have hm' : l.length ≤ m - 1 := by
        simp only [List.length_cons] at hm
        omega
      refine ((cutSuccList.pack g σ Γ Δ l _).2 (m := m - 1) (L := L)
        (fun j hj => hAs j (List.mem_cons_of_mem _ hj)) c hm'
        (by simp only [Sequent.size_mk]; omega)).mono_bounds le_rfl ?_
      simp only [List.length_cons] at hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.succ_mul]
      omega⟩

/-- The generator of `cutSuccList.pack`. -/
def cutSuccList.gen {ι : Type*} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) (l : List ι) (π : Derivation V) : Derivation V :=
  (cutSuccList.pack g σ Γ Δ l π).1

/-- `Derives.cut_succ_list_le`: one cut per formula of the list, with a budget. -/
theorem Realizes.cut_succ_list {ι : Type*} (l : List ι) {g : ι → Formula V}
    {σ : ι → Derivation V} {Γ Δ : List (Formula V)} {t m L : ℕ}
    (hAs : ∀ i ∈ l, Realizes (σ i) hyps d t (g i :: Γ ⟹ Δ))
    (h : Realizes π hyps d s (Γ ⟹ l.map g ++ Δ)) (hm : l.length ≤ m)
    (hL : Sequent.size (Γ ⟹ l.map g ++ Δ) ≤ L) :
    Realizes (cutSuccList.gen g σ Γ Δ l π) hyps d (s + m * (t + 5 * L)) (Γ ⟹ Δ) :=
  (cutSuccList.pack g σ Γ Δ l π).2 hAs h hm hL

/-- The library statement from the realizer form: the family is indexed by the list itself. -/
example : type_of% @Derives.cut_succ_list_le.{u} :=
    fun {V hyps d s t Γ Δ} As {L m} hAs h hm hL => by
  classical
  obtain ⟨π, hπ⟩ := h.exists_realizes
  have hex : ∀ A, ∃ ρ, A ∈ As → Realizes ρ hyps d t (A :: Γ ⟹ Δ) := fun A => by
    by_cases hA : A ∈ As
    · exact (hAs A hA).exists_realizes.imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hA⟩
  choose σ hσ using hex
  rw [← List.map_id As] at hπ
  exact (Realizes.cut_succ_list As (g := id) hσ hπ hm (by simpa using hL)).derives

/-! ### Positional lemmas on equalities and zero sequences -/

/-- `DerivesEach.eqSeqs_mono`: the proof of the library; the realizer of the position `i` is the
block at `2 i`. -/
theorem RealizesEach.eqSeqs_mono {Y : BitSeq V} {n n' : ℕ}
    (h : RealizesEach πs hyps d s (BitSeq.eqSeqs X Y n)) (hn : n' ≤ n) :
    RealizesEach ((List.range n').flatMap fun i => (πs.drop (2 * i)).take 2) hyps d s
      (BitSeq.eqSeqs X Y n') :=
  eqSeqs fun _ hi => h.eqSeqs_bit (lt_of_lt_of_le hi hn)

/-- `DerivesEach.zeroSeqs_mono`: the proof of the library; the realizer of the position `i` is
the member at `i - a`. -/
theorem RealizesEach.zeroSeqs_mono {a b a' b' : ℕ}
    (h : RealizesEach πs hyps d s (BitSeq.zeroSeqs X a b)) (ha : a ≤ a') (hb : b' ≤ b) :
    RealizesEach ((List.range' a' (b' - a')).map fun i => (πs.drop (i - a)).headD []) hyps d s
      (BitSeq.zeroSeqs X a' b') :=
  zeroSeqs fun _ h1 h2 => h.zeroSeqs_bit (ha.trans h1) (lt_of_lt_of_le h2 hb)

/-- `DerivesEach.zeroSeqs_of_eqSeqs_zeroSeqs`: one cut per position. -/
theorem RealizesEach.zeroSeqs_of_eqSeqs_zeroSeqs {Y : BitSeq V} {a n : ℕ}
    (h₁ : RealizesEach πs₁ hyps d s₁ (BitSeq.eqSeqs X Y n))
    (h₂ : RealizesEach πs₂ hyps d s₂ (BitSeq.zeroSeqs Y a n)) :
    RealizesEach ((List.range' a (n - a)).map fun i => cutAppendLe.gen (Y i) [X i] [] [] []
      (((πs₁.drop (2 * i)).take 2).headD []) ((πs₂.drop (i - a)).headD [])) hyps d
      (4 * (s₁ + s₂)) (BitSeq.zeroSeqs X a n) :=
  zeroSeqs fun i ha hb =>
    (h₁.eqSeqs_bit hb).iff_mp.cut_append_le (Γ₁ := [X i]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
      (h₂.zeroSeqs_bit ha hb)

/-! ### The equality judgement of two interfaces -/

/-- The list `w ≐ w'` is the two sign sequents followed by the sequents `|w| ≡ |w'|`
(`Interface.eqSeqs` pads with `finRange`, `BitSeq.eqSeqs` uses `range`). -/
theorem interface_eqSeqs_eq {B B' : ℕ} (w : Interface V B) (w' : Interface V B') :
    Interface.eqSeqs w w' = Formula.iffSeqs w.sign w'.sign ++
      BitSeq.eqSeqs (magSeq w) (magSeq w') (max B B') := by
  unfold Interface.eqSeqs BitSeq.eqSeqs
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  simp [Interface.pad, magSeq]

/-- `DerivesEach.interface_eqSeqs`: the sign sequents, then the sequents of the magnitudes. -/
theorem RealizesEach.interface_eqSeqs {B B' : ℕ} {w : Interface V B} {w' : Interface V B'}
    (hs : RealizesEach πs₁ hyps d s₁ (Formula.iffSeqs w.sign w'.sign))
    (hm : RealizesEach πs₂ hyps d s₂ (BitSeq.eqSeqs (magSeq w) (magSeq w') (max B B'))) :
    RealizesEach (πs₁ ++ πs₂) hyps d (s₁ + s₂) (Interface.eqSeqs w w') := by
  rw [interface_eqSeqs_eq]
  exact hs.append hm

/-! ### Holes: further instances of the shapes above -/

/-- `DerivesEach.iffSeqs_of_true`: two weakenings. -/
theorem RealizesEach.iffSeqs_of_true {M : ℕ} (hF : Realizes π₁ hyps d s₁ ([] ⟹ [F]))
    (hG : Realizes π₂ hyps d s₂ ([] ⟹ [G])) (bF : F.size ≤ M ∧ F.depth ≤ d)
    (bG : G.size ≤ M ∧ G.depth ≤ d) :
    RealizesEach [weakenLe.gen [] [G] [F] [G] π₂, weakenLe.gen [] [F] [G] [F] π₁] hyps d
      ((s₂ + (2 * M + 1)) + (s₁ + (2 * M + 1))) (Formula.iffSeqs F G) := by
  refine RealizesEach.iffSeqs ?_ ?_
  · exact hG.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
  · exact hF.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)

/-- `DerivesEach.iffSeqs_of_empty`: two weakenings of the empty sequent. -/
theorem RealizesEach.iffSeqs_of_empty {M : ℕ} (h : Realizes π hyps d s ([] ⟹ []))
    (bF : F.size ≤ M ∧ F.depth ≤ d) (bG : G.size ≤ M ∧ G.depth ≤ d) :
    RealizesEach [weakenLe.gen [] [] [F] [G] π, weakenLe.gen [] [] [G] [F] π] hyps d
      ((s + (2 * M + 1)) + (s + (2 * M + 1))) (Formula.iffSeqs F G) := by
  refine RealizesEach.iffSeqs ?_ ?_
  · exact h.weaken_le (List.nil_subset _) (List.nil_subset _) (by seq_arith) (by seq_arith)
  · exact h.weaken_le (List.nil_subset _) (List.nil_subset _) (by seq_arith) (by seq_arith)

/-- `Derives.bot_nil`: the initial sequent `⊥ ⟹` is one line. -/
theorem Realizes.bot_nil :
    Realizes (rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ [])) hyps 1 2
      ([(Formula.bot : Formula V)] ⟹ []) := by
  exact Realizes.rule₀_le (.bot 1 [] (by simp)) rfl rfl (by simp) (by simp)

/-- `Derives.cut_succ_all_le`: `cut_succ_list` with an empty succedent. -/
theorem Realizes.cut_succ_all_le {ι : Type*} (l : List ι) {g : ι → Formula V}
    {σ : ι → Derivation V} {Γ : List (Formula V)} {t m L : ℕ}
    (hAs : ∀ i ∈ l, Realizes (σ i) hyps d t (g i :: Γ ⟹ []))
    (h : Realizes π hyps d s (Γ ⟹ l.map g)) (hm : l.length ≤ m)
    (hL : Sequent.size (Γ ⟹ l.map g) ≤ L) :
    Realizes (cutSuccList.gen g σ Γ [] l π) hyps d (s + m * (t + 5 * L)) (Γ ⟹ []) := by
  simpa using Realizes.cut_succ_list l hAs (by simpa using h) hm (by simpa using hL)

/-- `Derives.andR_uniform`: the derivations of the premises, then one line. -/
theorem Realizes.andR_uniform {ι : Type*} (l : List ι) {g : ι → Formula V}
    {σ : ι → Derivation V} {Γ Δ : List (Formula V)} {t m N : ℕ}
    (h : ∀ i ∈ l, Realizes (σ i) hyps d t (Γ ⟹ g i :: Δ)) (hm : l.length ≤ m)
    (hd : (Γ ⟹ Formula.and (l.map g) :: Δ).depth ≤ d)
    (hN : (Γ ⟹ Formula.and (l.map g) :: Δ).size ≤ N) :
    Realizes (l.flatMap σ ++ [Γ ⟹ Formula.and (l.map g) :: Δ]) hyps d (m * t + N)
      (Γ ⟹ Formula.and (l.map g) :: Δ) := by
  have key := Realizes.of_ruleFam (hyps := hyps) (.andR (l.map g) Γ Δ) l
    (f := fun i => Γ ⟹ g i :: Δ) (t := fun _ => t) (by simp [Rule.premises]) h
  rw [sum_map_const] at key
  exact key.mono_bounds (max_le le_rfl hd) (Nat.add_le_add (Nat.mul_le_mul_right t hm) hN)

/-- `Derives.orL_append`: the premises of both families, then one line. -/
theorem Realizes.orL_append {ι κ : Type*} (l : List ι) (l' : List κ) {g : ι → Formula V}
    {g' : κ → Formula V} {σ : ι → Derivation V} {σ' : κ → Derivation V}
    {Γ Δ : List (Formula V)} {t t' m m' N : ℕ}
    (hA : ∀ i ∈ l, Realizes (σ i) hyps d t (g i :: Γ ⟹ Δ))
    (hB : ∀ j ∈ l', Realizes (σ' j) hyps d t' (g' j :: Γ ⟹ Δ)) (hm : l.length ≤ m)
    (hm' : l'.length ≤ m')
    (hd : (Formula.or (l.map g ++ l'.map g') :: Γ ⟹ Δ).depth ≤ d)
    (hN : (Formula.or (l.map g ++ l'.map g') :: Γ ⟹ Δ).size ≤ N) :
    Realizes (l.flatMap σ ++ l'.flatMap σ' ++ [Formula.or (l.map g ++ l'.map g') :: Γ ⟹ Δ])
      hyps d (m * t + m' * t' + N) (Formula.or (l.map g ++ l'.map g') :: Γ ⟹ Δ) := by
  obtain ⟨hπ₁, hmem₁, hd₁, hs₁⟩ := realizesAll_flatMap_const l hA
  obtain ⟨hπ₂, hmem₂, hd₂, hs₂⟩ := realizesAll_flatMap_const l' hB
  refine ⟨(hπ₁.append hπ₂).concat_rule (.orL (l.map g ++ l'.map g') Γ Δ) ?_, by simp, ?_, ?_⟩
  · intro P hP
    have hP' : P ∈ (l.map g ++ l'.map g').map fun A => A :: Γ ⟹ Δ := hP
    simp only [List.map_append, List.mem_append, List.map_map] at hP'
    rcases hP' with hP' | hP'
    · exact List.mem_append_left _ (hmem₁ P hP')
    · exact List.mem_append_right _ (hmem₂ P hP')
  · rw [Derivation.depth_concat, Derivation.depth_append]
    exact max_le (max_le hd₁ hd₂) hd
  · rw [Derivation.size_concat, Derivation.size_append]
    have h1 : l.length * t ≤ m * t := Nat.mul_le_mul_right t hm
    have h2 : l'.length * t' ≤ m' * t' := Nat.mul_le_mul_right t' hm'
    have h3 : (Formula.or (l.map g ++ l'.map g') :: Γ ⟹ Δ).size ≤ N := hN
    omega

/-- `DerivesEach.eqSeqs_congr`: the same blocks of realizers. -/
theorem RealizesEach.eqSeqs_congr {Y X' Y' : BitSeq V} {n : ℕ}
    (h : RealizesEach πs hyps d s (BitSeq.eqSeqs X Y n))
    (hX : ∀ i < n, X i = X' i) (hY : ∀ i < n, Y i = Y' i) :
    RealizesEach ((List.range n).flatMap fun i => (πs.drop (2 * i)).take 2) hyps d s
      (BitSeq.eqSeqs X' Y' n) := by
  apply RealizesEach.eqSeqs
  intro i hi
  rw [← hX i hi, ← hY i hi]
  exact h.eqSeqs_bit hi

/-- `DerivesEach.zeroSeqs_cons_bit`: the first member is the given derivation. -/
theorem RealizesEach.zeroSeqs_cons_bit {a b : ℕ}
    (h₀ : a < b → Realizes π hyps d s₁ ([X a] ⟹ []))
    (h : RealizesEach πs hyps d s₂ (BitSeq.zeroSeqs X (a + 1) b)) :
    RealizesEach ((List.range' a (b - a)).map fun i =>
      if i = a then π else (πs.drop (i - (a + 1))).headD []) hyps d (s₁ + s₂)
      (BitSeq.zeroSeqs X a b) := by
  refine zeroSeqs fun i ha hb => ?_
  rcases Nat.eq_or_lt_of_le ha with rfl | h3
  · simp only [↓reduceIte]
    exact (h₀ hb).mono_bounds le_rfl (Nat.le_add_right _ _)
  · have hne : i ≠ a := by omega
    simp only [hne, ↓reduceIte]
    exact (h.zeroSeqs_bit h3 hb).mono_bounds le_rfl (Nat.le_add_left _ _)

/-- `DerivesEach.zeroSeqs_append_mono`: the two halves of the list, each restricted. -/
theorem RealizesEach.zeroSeqs_append_mono {a b a' b' : ℕ}
    (h : RealizesEach πs hyps d s (BitSeq.zeroSeqs X a b ++ BitSeq.zeroSeqs Y a b))
    (ha : a ≤ a') (hb : b' ≤ b) :
    RealizesEach ((List.range' a' (b' - a')).map
      (fun i => ((πs.take (b - a)).drop (i - a)).headD [])
      ++ (List.range' a' (b' - a')).map (fun i => ((πs.drop (b - a)).drop (i - a)).headD []))
      hyps d s (BitSeq.zeroSeqs X a' b' ++ BitSeq.zeroSeqs Y a' b') := by
  have hlen : (BitSeq.zeroSeqs X a b).length = b - a := BitSeq.length_zeroSeqs X a b
  have h₁ : RealizesEach (πs.take (b - a)) hyps d s (BitSeq.zeroSeqs X a b) := by
    simpa [hlen] using h.left
  have h₂ : RealizesEach (πs.drop (b - a)) hyps d s (BitSeq.zeroSeqs Y a b) := by
    simpa [hlen] using h.right
  exact List.rel_append (h₁.zeroSeqs_mono ha hb) (h₂.zeroSeqs_mono ha hb)

/-- `DerivesEach.eqSeqs_split`: the realizers of two ranges of positions. -/
theorem RealizesEach.eqSeqs_split {Y : BitSeq V} {n W : ℕ} {σ₁ σ₂ : ℕ → List (Derivation V)}
    (h₁ : ∀ i < n, i < W → RealizesEach (σ₁ i) hyps d s₁ (Formula.iffSeqs (X i) (Y i)))
    (h₂ : ∀ i < n, W ≤ i → RealizesEach (σ₂ i) hyps d s₂ (Formula.iffSeqs (X i) (Y i))) :
    RealizesEach ((List.range n).flatMap fun i => if i < W then σ₁ i else σ₂ i) hyps d (s₁ + s₂)
      (BitSeq.eqSeqs X Y n) := by
  refine RealizesEach.eqSeqs fun i hi => ?_
  by_cases hiW : i < W
  · simp only [hiW, ↓reduceIte]
    exact (h₁ i hi hiW).mono_bounds le_rfl (Nat.le_add_right _ _)
  · simp only [hiW, ↓reduceIte]
    exact (h₂ i hi (not_lt.1 hiW)).mono_bounds le_rfl (Nat.le_add_left _ _)

/-- `DerivesEach.of_interface_eqSeqs`: the first two realizers and the rest. -/
theorem RealizesEach.of_interface_eqSeqs {B B' : ℕ} {w : Interface V B} {w' : Interface V B'}
    (h : RealizesEach πs hyps d s (Interface.eqSeqs w w')) :
    RealizesEach (πs.take 2) hyps d s (Formula.iffSeqs w.sign w'.sign) ∧
      RealizesEach (πs.drop 2) hyps d s
        (BitSeq.eqSeqs (magSeq w) (magSeq w') (max B B')) := by
  rw [interface_eqSeqs_eq] at h
  exact ⟨by simpa [Formula.iffSeqs] using h.left, by simpa [Formula.iffSeqs] using h.right⟩


end PTK

end TC0SubExp
