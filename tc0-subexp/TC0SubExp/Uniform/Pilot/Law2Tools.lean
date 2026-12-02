import TC0SubExp.Uniform.Pilot.AddLaw
import TC0SubExp.ArithImpl.AddLawsOrder

/-!
# Tool lemmas for the second measurement of the law layer (stage U1a, part A)

The statements of `ArithImpl/LawCalc.lean` that the laws of `Law2.lean` call and that the pilot
(`LawTools.lean`) did not need, with their generators (explicit list programs, as in
`LawTools.lean`):

| lemma of the library | generator |
| --- | --- |
| `DerivesEach.inv_line` | `(Inv j).map hypLe.gen` (one line each) |
| `DerivesEach.zeroSeqs` (a family over `a ≤ i < b`) | `(List.range' a (b - a)).map σ` |
| `DerivesEach.zeroSeqs_bit` | `(πs.drop (i - a)).headD []` (by position) |
| `DerivesEach.zeroSeqs_of_hyps` | one line per sequent |
| `DerivesEach.zeroSeqs_succ` | `(List.range' (a + 1) …).map fun j => σ (j - 1)` |
| `DerivesEach.eqSeqs_refl` | two initial sequents per position |
| `DerivesEach.iffSeqs_symm`, `eqSeqs_symm` | the two realizers of a position exchanged |
| `DerivesEach.iffSeqs_trans`, `eqSeqs_trans` | two cuts per position (`iffSeqsTrans.pack`) |
| `Derives.mono_depth` | the same lines |
| `derives_zero_of_hyp` | one line (`hypLe.gen`) |
| `carry_zero_derives`, `borrow_zero_derives` | one line (`rule₀Le.gen`) |
| `ultNonzero_cut` (`AddLawsOrder.lean`) | a pack in the form of part P1 (two cuts) |

The names follow one rule, which `script/genpack.py` applies to the proofs of the library:
`DerivesEach.x` becomes `RealizesEach.x`, `x_derives` becomes `x_realizes`, `x_derivesEach`
becomes `x_realizesEach`, `x_derivable` becomes `x_realized`.

Eleven of the fifteen proofs are the proofs of the library after renaming (`zeroSeqs_succ`
keeps its `obtain` of a witness, because the generator is written in the statement). Redesigned
by hand: `zeroSeqs` (the family becomes a map over the list of positions, 4 lines),
`zeroSeqs_bit` (selection by position instead of membership, 6 lines), `iffSeqs_symm` (the
library uses `of_subset`, 1 line) and `iffSeqs_trans` (a case distinction on the membership
becomes the list of the two members, 2 lines changed).
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {πs : List (Derivation V)} {d s : ℕ}
  {X : BitSeq V}

/-- `Derives.mono_depth`: the same lines. -/
theorem Realizes.mono_depth {π : Derivation V} {S : Sequent V} {d' : ℕ}
    (h : Realizes π hyps d s S) (hd : d ≤ d' := by omega) : Realizes π hyps d' s S :=
  h.mono_bounds hd le_rfl

/-- `DerivesEach.iffSeqs_symm`: the two realizers exchanged (the library uses `of_subset`). -/
theorem RealizesEach.iffSeqs_symm {F G : Formula V}
    (h : RealizesEach πs hyps d s (Formula.iffSeqs F G)) :
    RealizesEach [πs.tail.headD [], πs.headD []] hyps d s (Formula.iffSeqs G F) :=
  List.Forall₂.cons h.iff_mpr (List.Forall₂.cons h.iff_mp List.Forall₂.nil)

/-- `DerivesEach.iffSeqs_trans` (two cuts): a pack in the form of part P1. The case distinction
on the membership of the library proof becomes the list of the two members. -/
def iffSeqsTrans.pack (F G H : Formula V) (πs₁ πs₂ : List (Derivation V)) :
    {ρ : List (Derivation V) // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      RealizesEach πs₁ hyps d s₁ (Formula.iffSeqs F G) →
      RealizesEach πs₂ hyps d s₂ (Formula.iffSeqs G H) →
      RealizesEach ρ hyps d (4 * (s₁ + s₂)) (Formula.iffSeqs F H)} :=
  ⟨_, fun h₁ h₂ => List.Forall₂.cons
    (h₁.iff_mp.cut_append_le (Γ₁ := [F]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [H]) h₂.iff_mp)
    (List.Forall₂.cons ((h₂.iff_mpr.cut_append_le (Γ₁ := [H]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [F])
      h₁.iff_mpr).mono_bounds le_rfl (by omega)) List.Forall₂.nil)⟩

/-- The generator of `iffSeqsTrans.pack`. -/
def iffSeqsTrans.gen (F G H : Formula V) (πs₁ πs₂ : List (Derivation V)) : List (Derivation V) :=
  (iffSeqsTrans.pack F G H πs₁ πs₂).1

theorem RealizesEach.iffSeqs_trans {F G H : Formula V} {πs₁ πs₂ : List (Derivation V)}
    {s₁ s₂ : ℕ} (h₁ : RealizesEach πs₁ hyps d s₁ (Formula.iffSeqs F G))
    (h₂ : RealizesEach πs₂ hyps d s₂ (Formula.iffSeqs G H)) :
    RealizesEach (iffSeqsTrans.gen F G H πs₁ πs₂) hyps d (4 * (s₁ + s₂)) (Formula.iffSeqs F H) :=
  (iffSeqsTrans.pack F G H πs₁ πs₂).2 h₁ h₂

/-- `DerivesEach.eqSeqs_symm`: the proof of the library. -/
theorem RealizesEach.eqSeqs_symm {Y : BitSeq V} {n : ℕ}
    (h : RealizesEach πs hyps d s (BitSeq.eqSeqs X Y n)) :
    RealizesEach ((List.range n).flatMap fun i =>
      [((πs.drop (2 * i)).take 2).tail.headD [], ((πs.drop (2 * i)).take 2).headD []]) hyps d s
      (BitSeq.eqSeqs Y X n) :=
  eqSeqs fun _ hi => (h.eqSeqs_bit hi).iffSeqs_symm

/-- `DerivesEach.eqSeqs_trans`: the proof of the library. -/
theorem RealizesEach.eqSeqs_trans {Y Z : BitSeq V} {n s₁ s₂ : ℕ} {πs₁ πs₂ : List (Derivation V)}
    (h₁ : RealizesEach πs₁ hyps d s₁ (BitSeq.eqSeqs X Y n))
    (h₂ : RealizesEach πs₂ hyps d s₂ (BitSeq.eqSeqs Y Z n)) :
    RealizesEach ((List.range n).flatMap fun i => iffSeqsTrans.gen (X i) (Y i) (Z i)
      ((πs₁.drop (2 * i)).take 2) ((πs₂.drop (2 * i)).take 2)) hyps d (4 * (s₁ + s₂))
      (BitSeq.eqSeqs X Z n) :=
  eqSeqs fun _ hi => (h₁.eqSeqs_bit hi).iffSeqs_trans (h₂.eqSeqs_bit hi)

example : type_of% @DerivesEach.eqSeqs_symm.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizesEach
  h.eqSeqs_symm.derivesEach

example : type_of% @DerivesEach.eqSeqs_trans.{u} := fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizesEach
  let ⟨_, h₂⟩ := h₂.exists_realizesEach
  (h₁.eqSeqs_trans h₂).derivesEach

/-- `DerivesEach.inv_line`: one line per sequent of the invariant. -/
theorem RealizesEach.inv_line {Inv : ℕ → List (Sequent V)} {i j : ℕ} (hj : j ≤ i)
    (hd : ∀ P ∈ Inv j, P.depth ≤ d) (hs : ∀ P ∈ Inv j, P.size ≤ s) :
    RealizesEach ((Inv j).map hypLe.gen) (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) d s (Inv j) :=
  RealizesEach.of_hyps (fun _ hP => Or.inr ⟨j, hj, hP⟩) hd hs

example : type_of% @DerivesEach.inv_line.{u} := fun hj hd hs =>
  (RealizesEach.inv_line hj hd hs).derivesEach

/-- The member at a position of an aligned list: the head of the realizers from that position
on. -/
theorem RealizesEach.getElem_drop {Ps : List (Sequent V)} (h : RealizesEach πs hyps d s Ps)
    {k : ℕ} {P : Sequent V} (hP : Ps[k]? = some P) :
    Realizes ((πs.drop k).headD []) hyps d s P := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hP
  have h' := h.drop k
  rw [List.drop_eq_getElem_cons hk] at h'
  exact h'.head

/-- `DerivesEach.zeroSeqs`: a family over the positions `a ≤ i < b`, as a map over the list of
the positions. -/
theorem RealizesEach.zeroSeqs {a b : ℕ} {σ : ℕ → Derivation V}
    (h : ∀ i, a ≤ i → i < b → Realizes (σ i) hyps d s ([X i] ⟹ [])) :
    RealizesEach ((List.range' a (b - a)).map σ) hyps d s (BitSeq.zeroSeqs X a b) :=
  realizesEach_map _ fun i hi => by
    have hi' := List.mem_range'_1.1 hi
    exact h i hi'.1 (by omega)

/-- `DerivesEach.zeroSeqs_bit`: the realizer at the position `i - a`. -/
theorem RealizesEach.zeroSeqs_bit {a b : ℕ}
    (h : RealizesEach πs hyps d s (BitSeq.zeroSeqs X a b)) {i : ℕ} (ha : a ≤ i) (hb : i < b) :
    Realizes ((πs.drop (i - a)).headD []) hyps d s ([X i] ⟹ []) := by
  refine h.getElem_drop ?_
  have h1 : i - a < b - a := by omega
  have h2 : a + (i - a) = i := by omega
  simp [BitSeq.zeroSeqs, h1, h2]

/-- `DerivesEach.zeroSeqs_of_hyps`: one line per sequent. -/
theorem RealizesEach.zeroSeqs_of_hyps {a b M e : ℕ}
    (hmem : ∀ P ∈ BitSeq.zeroSeqs X a b, P ∈ hyps)
    (hX : ∀ i, a ≤ i → i < b → (X i).size ≤ M ∧ (X i).depth ≤ e) :
    RealizesEach ((List.range' a (b - a)).map fun i => hypLe.gen ([X i] ⟹ [])) hyps e (M + 1)
      (BitSeq.zeroSeqs X a b) :=
  zeroSeqs fun i ha hb => by
    have h := hX i ha hb
    exact Realizes.hyp_le (hmem _ (BitSeq.mem_zeroSeqs.2 ⟨i, ha, hb, rfl⟩)) (by seq_arith)
      (by seq_arith)

/-- `DerivesEach.zeroSeqs_succ`: the family at the positions shifted by one. The witness
`j - 1` of the library proof (an `obtain`) is a term of the generator. -/
theorem RealizesEach.zeroSeqs_succ {a b : ℕ} {σ : ℕ → Derivation V}
    (h : ∀ i, a ≤ i → i < b → Realizes (σ i) hyps d s ([X (i + 1)] ⟹ [])) :
    RealizesEach ((List.range' (a + 1) (b + 1 - (a + 1))).map fun j => σ (j - 1)) hyps d s
      (BitSeq.zeroSeqs X (a + 1) (b + 1)) :=
  zeroSeqs fun j ha hb => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact h i (by omega) (by omega)

/-- `DerivesEach.eqSeqs_refl`: two initial sequents per position. -/
theorem RealizesEach.eqSeqs_refl {n M e : ℕ} (hX : BitSeq.Bounded X n M e) :
    RealizesEach ((List.range n).flatMap fun i => [ax.gen (X i), ax.gen (X i)]) hyps e
      (2 * M + 1) (BitSeq.eqSeqs X X n) :=
  eqSeqs fun i hi => (iffSeqs_refl (X i)).mono_bounds (hX i hi).2 (by
    have := (hX i hi).1
    omega)

/-- `derives_zero_of_hyp`: one line. -/
theorem realizes_zero_of_hyp {A : Formula V} {M e : ℕ} (hmem : ([A] ⟹ []) ∈ hyps)
    (hA : A.size ≤ M ∧ A.depth ≤ e) :
    Realizes (hypLe.gen ([A] ⟹ [])) hyps e (M + 1) ([A] ⟹ []) :=
  Realizes.hyp_le hmem (by seq_arith) (by seq_arith)

example : type_of% @DerivesEach.eqSeqs_refl.{u} := fun hX =>
  (RealizesEach.eqSeqs_refl hX).derivesEach

example : type_of% @derives_zero_of_hyp.{u} := fun hmem hA =>
  (realizes_zero_of_hyp hmem hA).derives

example : type_of% @DerivesEach.zeroSeqs_bit.{u} := fun h _ ha hb =>
  let ⟨_, h⟩ := h.exists_realizesEach
  (h.zeroSeqs_bit ha hb).derives

example : type_of% @DerivesEach.zeroSeqs_of_hyps.{u} := fun hmem hX =>
  (RealizesEach.zeroSeqs_of_hyps hmem hX).derivesEach

end PTK

namespace ArithImpl

open PTK

variable {V : Type u}

/-- `carry_zero_derives`: one line. -/
theorem carry_zero_realizes {hyps : Set (Sequent V)} (X Y : BitSeq V) :
    Realizes (rule₀Le.gen ([carry X Y 0] ⟹ [])) hyps 1 2 ([carry X Y 0] ⟹ []) :=
  Realizes.rule₀_le (.bot 1 [] (by simp)) rfl rfl (by simp [carry]) (by simp [carry])

/-- `borrow_zero_derives`: one line. -/
theorem borrow_zero_realizes {hyps : Set (Sequent V)} (X Y : BitSeq V) {d : ℕ} (hd : 1 ≤ d) :
    Realizes (rule₀Le.gen ([borrow X Y 0] ⟹ [])) hyps d 2 ([borrow X Y 0] ⟹ []) :=
  Realizes.rule₀_le (.bot 1 [] (by simp)) rfl rfl (by simpa [borrow, carry] using hd)
    (by simp [borrow, carry])

example : type_of% @carry_zero_derives.{u} := fun X Y => (carry_zero_realizes X Y).derives

/-- `ultNonzero_cut` (`ArithImpl/AddLawsOrder.lean`; two cuts): a pack in the form of pilot part
P1. The statement has no constant in front and its variables are declared by `variable`, so it
is written by hand; the proof is the proof of the library after renaming. -/
def ultNonzeroCut.pack (a b b₂ : Formula V) (F : ℕ → Formula V) (i : ℕ)
    (π π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {D s₁ s₂ s₃ L : ℕ},
      Realizes π hyps D s₁ ([a] ⟹ [b, b₂, F i]) →
      Realizes π₁ hyps D s₂ ([b] ⟹ (List.range i).map F) →
      Realizes π₂ hyps D s₃ ([b₂] ⟹ (List.range i).map F) →
      ([a] ⟹ b₂ :: (List.range (i + 1)).map F).depth ≤ D →
      ([a] ⟹ b₂ :: (List.range (i + 1)).map F).size ≤ L → b.size ≤ L →
      Realizes ρ hyps D (s₁ + s₂ + 5 * L + s₃ + 5 * L) ([a] ⟹ (List.range (i + 1)).map F)} :=
  ⟨_, fun {hyps D s₁ s₂ s₃ L} h h₁ h₂ hd hL hb => by
    have e : (List.range (i + 1)).map F = (List.range i).map F ++ [F i] := by
      rw [List.range_succ, List.map_append]
      rfl
    rw [e] at hd hL ⊢
    /-- Cut on $b$: $a\Rightarrow b_2,F_0,\dots,F_i$. -/
    have c₁ : Realizes _ hyps D (s₁ + s₂ + 5 * L) ([a] ⟹ b₂ :: ((List.range i).map F ++ [F i])) :=
      Realizes.cut_le (Γ₁ := [a]) (Δ₁ := [b₂, F i]) (Γ₂ := []) (Δ₂ := (List.range i).map F) h h₁
        (List.Subset.refl _) (List.nil_subset _) (by simp)
        (fun A hA => List.mem_cons_of_mem _ (List.mem_append_left _ hA)) hd hL hb
    /-- Cut on $b_2$. -/
    exact Realizes.cut_le (Γ₁ := [a]) (Δ₁ := (List.range i).map F ++ [F i]) (Γ₂ := [])
      (Δ₂ := (List.range i).map F) c₁ h₂ (List.Subset.refl _) (List.nil_subset _)
      (List.Subset.refl _) (List.subset_append_left _ _) (by seq_arith) (by seq_arith)
      (by seq_arith)⟩

/-- The generator of `ultNonzeroCut.pack`. -/
def ultNonzeroCut.gen (a b b₂ : Formula V) (F : ℕ → Formula V) (i : ℕ) (π π₁ π₂ : Derivation V) :
    Derivation V :=
  (ultNonzeroCut.pack a b b₂ F i π π₁ π₂).1

theorem ultNonzero_cut_realizes {hyps : Set (Sequent V)} {a b b₂ : Formula V} (F : ℕ → Formula V)
    (i : ℕ) {D s₁ s₂ s₃ L : ℕ} {π π₁ π₂ : Derivation V}
    (h : Realizes π hyps D s₁ ([a] ⟹ [b, b₂, F i]))
    (h₁ : Realizes π₁ hyps D s₂ ([b] ⟹ (List.range i).map F))
    (h₂ : Realizes π₂ hyps D s₃ ([b₂] ⟹ (List.range i).map F))
    (hd : ([a] ⟹ b₂ :: (List.range (i + 1)).map F).depth ≤ D)
    (hL : ([a] ⟹ b₂ :: (List.range (i + 1)).map F).size ≤ L) (hb : b.size ≤ L) :
    Realizes (ultNonzeroCut.gen a b b₂ F i π π₁ π₂) hyps D (s₁ + s₂ + 5 * L + s₃ + 5 * L)
      ([a] ⟹ (List.range (i + 1)).map F) :=
  (ultNonzeroCut.pack a b b₂ F i π π₁ π₂).2 h h₁ h₂ hd hL hb

example : type_of% @ultNonzero_cut.{u} := fun F i _ _ _ _ _ h h₁ h₂ hd hL hb =>
  let ⟨_, h⟩ := h.exists_realizes
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (ultNonzero_cut_realizes F i h h₁ h₂ hd hL hb).derives

example : type_of% @borrow_zero_derives.{u} := fun X Y _ hd =>
  (borrow_zero_realizes X Y hd).derives

/-- `uaddCongr_derivesEach` with the generator of pilot part P2 named, in the form that
`script/genpack.py` gives to the statements it writes and calls (the realizers of the premises
are implicit binders). -/
theorem uaddCongr_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (X X' Y Y' : BitSeq V) (n M e D s₁ s₂ : ℕ)
      {π₁ π₂ : List (Derivation V)},
      BitSeq.Bounded X n M e → BitSeq.Bounded X' n M e → BitSeq.Bounded Y n M e →
      BitSeq.Bounded Y' n M e → e + 15 ≤ D → RealizesEach π₁ hyps D s₁ (BitSeq.eqSeqs X X' n) →
      RealizesEach π₂ hyps D s₂ (BitSeq.eqSeqs Y Y' n) →
        RealizesEach (uaddCongr.gen τ κ V X X' Y Y' n π₁ π₂) hyps D
          (4 * n * (s₁ + s₂) + c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (uadd X Y) (uadd X' Y') n) :=
  let ⟨c, hc⟩ := (uaddCongr.pack τ κ).2 hτ hκ
  ⟨c, fun hyps X X' Y Y' n M e D s₁ s₂ => hc hyps X X' Y Y' n M e D s₁ s₂ _ _⟩

end ArithImpl

end TC0SubExp
