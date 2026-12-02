import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLawsUnsigned

/-!
# The derivations of `ArithImpl/AddLawsSigned.lean` named

The twin of `TC0SubExp/ArithImpl/AddLawsSigned.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the
statement with the generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`, the open packs filled by hand: every pack is the proof of the library after
renaming, with these changes. The parts of an interface (`partsHighLaw`, `partsNonnegLaw`,
`partsNegLaw`) select the instances of their abstract laws by an equality test (`lookupGen`).
Inside `repCaseLaw`, `normRep_neg` and `normRep_nonneg` the unsigned laws and the parts are used
at the horizon `n` of the data instead of the common bound `m`, so that the generator is a
function of the data.
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- The abstract law of `partsHighLaw_derivable`. -/
def partsHighLaw.abs : Law (Fin 1) :=
  ⟨[], [[Formula.and [neg (var 0), Formula.bot]] ⟹ [], [Formula.and [var 0, Formula.bot]] ⟹ []]⟩

/-- The instance of the abstract law at the sign bit. -/
def partsHighLaw.inst (τ : TautFam) {V : Type u} [DecidableEq V] {B : ℕ} (x : Interface V B) :
    List (Derivation V) :=
  (partsHighLaw.abs.validGen (τ 1) [0]).map (List.map (Sequent.subst ![x.sign]))

/-- `partsHighLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the library's. -/
def partsHighLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x : Interface V B) (n M e : ℕ),
        x.size ≤ M → x.depth ≤ e →
          (partsHighLaw x n).Realized (ρ V B x n) (e + 10) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨fun V _ B x n => (partsHighLaw x n).concl.map
      (lookupGen (partsHighLaw.abs.subst ![x.sign]).concl (partsHighLaw.inst τ x)), fun hτ => by
    have hvalid : partsHighLaw.abs.Valid := by
      intro σ _ S hS
      simp only [partsHighLaw.abs, List.mem_cons, List.mem_nil_iff, or_false] at hS
      rcases hS with rfl | rfl <;> cases h0 : σ 0 <;> simp [Sequent.eval, h0]
    have hvars : Formula.varsList partsHighLaw.abs.formulas ⊆ [0] := by
      intro v _
      fin_cases v
      simp
    have key := Law.realized_of_valid (hτ 1) partsHighLaw.abs [0] hvars hvalid
    have hdepth : partsHighLaw.abs.depth = 2 := rfl
    have hsize : partsHighLaw.abs.size = 9 := rfl
    rw [hdepth, hsize] at key
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ [(0 : Fin 1)].length *
        (2866 * (9 + [(0 : Fin 1)].length + 1) ^ 6) := ⟨_, rfl⟩
    rw [← hK] at key
    have hK1 : K ≠ 0 := by rw [hK]; simp
    refine ⟨K, fun {V B} _ x n M e hM he => ?_⟩
    have hbits := size_bits_le x
    have hsd := (Interface.depth_le_iff x e).1 he
    have inst : (partsHighLaw.abs.subst ![x.sign]).Realized (partsHighLaw.inst τ x)
        (2 + 2 + e) (K * (M + 1)) :=
      key.subst (M := M + 1) (e := e)
        (fun v => by fin_cases v; simpa using hbits.1.trans (hM.trans (Nat.le_succ M)))
        (Nat.succ_pos M) (fun v => by fin_cases v; simpa using hsd.1)
    have hsz : K * (M + 1) ≤ K * ((n + 1) * (M + 1)) ^ K :=
      Nat.mul_le_mul_left K ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
        (Nat.le_self_pow hK1 _))
    have := realizesEach_map (hyps := {H | H ∈ (partsHighLaw x n).hyps}) (d := e + 10)
      (s := K * ((n + 1) * (M + 1)) ^ K) (partsHighLaw x n).concl (f := id)
      (σ := lookupGen (partsHighLaw.abs.subst ![x.sign]).concl (partsHighLaw.inst τ x))
      fun S hS => by
        have huse : S ∈ (partsHighLaw.abs.subst ![x.sign]).concl →
            Realizes (lookupGen (partsHighLaw.abs.subst ![x.sign]).concl
              (partsHighLaw.inst τ x) S) {H | H ∈ (partsHighLaw x n).hyps} (e + 10)
              (K * ((n + 1) * (M + 1)) ^ K) S := fun hi =>
          (inst.realizes_lookup hi).mono (by omega) hsz Set.Subset.rfl
        rcases List.mem_append.1 hS with hS | hS
        · obtain ⟨i, hi, -, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
          exact huse (by simp [partsHighLaw.abs, Law.subst, Sequent.subst, posPart,
            magSeq_of_le x hi])
        · obtain ⟨i, hi, -, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
          exact huse (by simp [partsHighLaw.abs, Law.subst, Sequent.subst, negPart,
            magSeq_of_le x hi])
    rwa [List.map_id] at this⟩

/-- The generator of `partsHighLaw.pack`. -/
def partsHighLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B) (n : ℕ)
    :
    List (Derivation V) :=
  (partsHighLaw.pack τ).1 V B x n

/-- `partsHighLaw_derivable` with the generator named. -/
@[blueprint "uni:partshighlaw-realized"
  (statement := /-- The statement `partsHighLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem partsHighLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x : Interface V B) (n M e : ℕ),
      x.size ≤ M → x.depth ≤ e →
        (partsHighLaw x n).Realized (partsHighLaw.gen τ V B x n) (e + 10)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (partsHighLaw.pack τ).2 hτ

/-- The statement of the library, `partsHighLaw_derivable`, from the pack. -/
theorem partsHighLaw' : type_of% @TC0SubExp.ArithImpl.partsHighLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := partsHighLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V B x n M e h1 h2
  exact (hc x n M e h1 h2).derivable

/-- The abstract law of `partsNonnegLaw_derivable`. -/
def partsNonnegLaw.abs : Law (Fin 2) :=
  ⟨[[var 0] ⟹ []], [[Formula.and [neg (var 0), var 1]] ⟹ [var 1],
    [var 1] ⟹ [Formula.and [neg (var 0), var 1]], [Formula.and [var 0, var 1]] ⟹ []]⟩

/-- The instances of the abstract law at the sign bit and the magnitude bits `i < n`, and their
conclusions. -/
def partsNonnegLaw.inst (τ : TautFam) {V : Type u} [DecidableEq V] {B : ℕ} (x : Interface V B)
    (n : ℕ) : List (Sequent V) × List (Derivation V) :=
  ((List.range n).flatMap fun i => (partsNonnegLaw.abs.subst ![x.sign, magSeq x i]).concl,
    (List.range n).flatMap fun i =>
      (partsNonnegLaw.abs.validGen (τ 2) [0, 1]).map
        (List.map (Sequent.subst ![x.sign, magSeq x i])))

/-- `partsNonnegLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the library's. -/
def partsNonnegLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x : Interface V B) (n M e : ℕ),
        x.size ≤ M → x.depth ≤ e →
          (partsNonnegLaw x n).Realized (ρ V B x n) (e + 10) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨fun V _ B x n => (partsNonnegLaw x n).concl.map
      (lookupGen (partsNonnegLaw.inst τ x n).1 (partsNonnegLaw.inst τ x n).2), fun hτ => by
    have hvalid : partsNonnegLaw.abs.Valid := by
      intro σ hH S hS
      have h0 : σ 0 = false := by
        have := hH ([var 0] ⟹ []) (by simp [partsNonnegLaw.abs])
        simpa [Sequent.eval] using this
      simp only [partsNonnegLaw.abs, List.mem_cons, List.mem_nil_iff, or_false] at hS
      rcases hS with rfl | rfl | rfl <;> cases h1 : σ 1 <;> simp [Sequent.eval, h0, h1]
    have hvars : Formula.varsList partsNonnegLaw.abs.formulas ⊆ [0, 1] := by
      intro v _
      fin_cases v <;> simp
    have key := Law.realized_of_valid (hτ 2) partsNonnegLaw.abs [0, 1] hvars hvalid
    have hdepth : partsNonnegLaw.abs.depth = 2 := rfl
    have hsize : partsNonnegLaw.abs.size = 18 := rfl
    rw [hdepth, hsize] at key
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ [(0 : Fin 2), 1].length *
        (2866 * (18 + [(0 : Fin 2), 1].length + 1) ^ 6) := ⟨_, rfl⟩
    rw [← hK] at key
    have hK1 : K ≠ 0 := by rw [hK]; simp
    refine ⟨K, fun {V B} _ x n M e hM he => ?_⟩
    have hbits := size_bits_le x
    have hsd := (Interface.depth_le_iff x e).1 he
    have inst : ∀ i : ℕ, (partsNonnegLaw.abs.subst ![x.sign, magSeq x i]).Realized
        ((partsNonnegLaw.abs.validGen (τ 2) [0, 1]).map
          (List.map (Sequent.subst ![x.sign, magSeq x i]))) (2 + 2 + (e + 1)) (K * (M + 1)) :=
      fun i => key.subst (M := M + 1) (e := e + 1)
        (Fin.forall_fin_two.2 ⟨by simpa using hbits.1.trans (hM.trans (Nat.le_succ M)), by
          by_cases h : i < B
          · simpa [magSeq_of_lt x h] using (hbits.2 ⟨i, h⟩).trans (hM.trans (Nat.le_succ M))
          · simp [magSeq_of_le x (not_lt.1 h)]⟩)
        (Nat.succ_pos M)
        (Fin.forall_fin_two.2 ⟨by simpa using hsd.1.trans (Nat.le_succ e), by
          have := depth_magSeq_le he i
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          omega⟩)
    have hsz : K * (M + 1) ≤ K * ((n + 1) * (M + 1)) ^ K :=
      Nat.mul_le_mul_left K ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
        (Nat.le_self_pow hK1 _))
    have hall : RealizesEach (partsNonnegLaw.inst τ x n).2
        {H | H ∈ (partsNonnegLaw x n).hyps} (e + 10) (K * ((n + 1) * (M + 1)) ^ K)
        (partsNonnegLaw.inst τ x n).1 :=
      realizesEach_flatMap _ fun i _ => (inst i).mono (by omega) hsz Set.Subset.rfl
    have huse : ∀ i < n, ∀ S, S ∈ (partsNonnegLaw.abs.subst ![x.sign, magSeq x i]).concl →
        S ∈ (partsNonnegLaw.inst τ x n).1 := fun i hi S hS =>
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hS⟩
    have := hall.of_subset (Qs := (partsNonnegLaw x n).concl) fun S hS => by
      rcases List.mem_append.1 hS with hS | hS
      · obtain ⟨i, hi, rfl | rfl⟩ := BitSeq.mem_eqSeqs.1 hS
        · exact huse i hi _ (by simp [partsNonnegLaw.abs, Law.subst, Sequent.subst, posPart])
        · exact huse i hi _ (by simp [partsNonnegLaw.abs, Law.subst, Sequent.subst, posPart])
      · obtain ⟨i, -, hi, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
        exact huse i hi _ (by simp [partsNonnegLaw.abs, Law.subst, Sequent.subst, negPart])
    exact this⟩

/-- The generator of `partsNonnegLaw.pack`. -/
def partsNonnegLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B)
    (n : ℕ) :
    List (Derivation V) :=
  (partsNonnegLaw.pack τ).1 V B x n

/-- `partsNonnegLaw_derivable` with the generator named. -/
@[blueprint "uni:partsnonneglaw-realized"
  (statement := /-- The statement `partsNonnegLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem partsNonnegLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x : Interface V B) (n M e : ℕ),
      x.size ≤ M → x.depth ≤ e →
        (partsNonnegLaw x n).Realized (partsNonnegLaw.gen τ V B x n) (e + 10)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (partsNonnegLaw.pack τ).2 hτ

/-- The statement of the library, `partsNonnegLaw_derivable`, from the pack. -/
theorem partsNonnegLaw' : type_of% @TC0SubExp.ArithImpl.partsNonnegLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := partsNonnegLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V B x n M e h1 h2
  exact (hc x n M e h1 h2).derivable

/-- The abstract law of `partsNegLaw_derivable`. -/
def partsNegLaw.abs : Law (Fin 2) :=
  ⟨[[] ⟹ [var 0]], [[Formula.and [var 0, var 1]] ⟹ [var 1],
    [var 1] ⟹ [Formula.and [var 0, var 1]], [Formula.and [neg (var 0), var 1]] ⟹ []]⟩

/-- The instances of the abstract law at the sign bit and the magnitude bits `i < n`, and their
conclusions. -/
def partsNegLaw.inst (τ : TautFam) {V : Type u} [DecidableEq V] {B : ℕ} (x : Interface V B)
    (n : ℕ) : List (Sequent V) × List (Derivation V) :=
  ((List.range n).flatMap fun i => (partsNegLaw.abs.subst ![x.sign, magSeq x i]).concl,
    (List.range n).flatMap fun i =>
      (partsNegLaw.abs.validGen (τ 2) [0, 1]).map
        (List.map (Sequent.subst ![x.sign, magSeq x i])))

/-- `partsNegLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the library's. -/
def partsNegLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x : Interface V B) (n M e : ℕ),
        x.size ≤ M → x.depth ≤ e →
          (partsNegLaw x n).Realized (ρ V B x n) (e + 10) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨fun V _ B x n => (partsNegLaw x n).concl.map
      (lookupGen (partsNegLaw.inst τ x n).1 (partsNegLaw.inst τ x n).2), fun hτ => by
    have hvalid : partsNegLaw.abs.Valid := by
      intro σ hH S hS
      have h0 : σ 0 = true := by
        have := hH ([] ⟹ [var 0]) (by simp [partsNegLaw.abs])
        simpa [Sequent.eval] using this
      simp only [partsNegLaw.abs, List.mem_cons, List.mem_nil_iff, or_false] at hS
      rcases hS with rfl | rfl | rfl <;> cases h1 : σ 1 <;> simp [Sequent.eval, h0, h1]
    have hvars : Formula.varsList partsNegLaw.abs.formulas ⊆ [0, 1] := by
      intro v _
      fin_cases v <;> simp
    have key := Law.realized_of_valid (hτ 2) partsNegLaw.abs [0, 1] hvars hvalid
    have hdepth : partsNegLaw.abs.depth = 2 := rfl
    have hsize : partsNegLaw.abs.size = 17 := rfl
    rw [hdepth, hsize] at key
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 ^ [(0 : Fin 2), 1].length *
        (2866 * (17 + [(0 : Fin 2), 1].length + 1) ^ 6) := ⟨_, rfl⟩
    rw [← hK] at key
    have hK1 : K ≠ 0 := by rw [hK]; simp
    refine ⟨K, fun {V B} _ x n M e hM he => ?_⟩
    have hbits := size_bits_le x
    have hsd := (Interface.depth_le_iff x e).1 he
    have inst : ∀ i : ℕ, (partsNegLaw.abs.subst ![x.sign, magSeq x i]).Realized
        ((partsNegLaw.abs.validGen (τ 2) [0, 1]).map
          (List.map (Sequent.subst ![x.sign, magSeq x i]))) (2 + 2 + (e + 1)) (K * (M + 1)) :=
      fun i => key.subst (M := M + 1) (e := e + 1)
        (Fin.forall_fin_two.2 ⟨by simpa using hbits.1.trans (hM.trans (Nat.le_succ M)), by
          by_cases h : i < B
          · simpa [magSeq_of_lt x h] using (hbits.2 ⟨i, h⟩).trans (hM.trans (Nat.le_succ M))
          · simp [magSeq_of_le x (not_lt.1 h)]⟩)
        (Nat.succ_pos M)
        (Fin.forall_fin_two.2 ⟨by simpa using hsd.1.trans (Nat.le_succ e), by
          have := depth_magSeq_le he i
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          omega⟩)
    have hsz : K * (M + 1) ≤ K * ((n + 1) * (M + 1)) ^ K :=
      Nat.mul_le_mul_left K ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
        (Nat.le_self_pow hK1 _))
    have hall : RealizesEach (partsNegLaw.inst τ x n).2
        {H | H ∈ (partsNegLaw x n).hyps} (e + 10) (K * ((n + 1) * (M + 1)) ^ K)
        (partsNegLaw.inst τ x n).1 :=
      realizesEach_flatMap _ fun i _ => (inst i).mono (by omega) hsz Set.Subset.rfl
    have huse : ∀ i < n, ∀ S, S ∈ (partsNegLaw.abs.subst ![x.sign, magSeq x i]).concl →
        S ∈ (partsNegLaw.inst τ x n).1 := fun i hi S hS =>
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hS⟩
    have := hall.of_subset (Qs := (partsNegLaw x n).concl) fun S hS => by
      rcases List.mem_append.1 hS with hS | hS
      · obtain ⟨i, hi, rfl | rfl⟩ := BitSeq.mem_eqSeqs.1 hS
        · exact huse i hi _ (by simp [partsNegLaw.abs, Law.subst, Sequent.subst, negPart])
        · exact huse i hi _ (by simp [partsNegLaw.abs, Law.subst, Sequent.subst, negPart])
      · obtain ⟨i, -, hi, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
        exact huse i hi _ (by simp [partsNegLaw.abs, Law.subst, Sequent.subst, posPart])
    exact this⟩

/-- The generator of `partsNegLaw.pack`. -/
def partsNegLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B) (n : ℕ) :
    List (Derivation V) :=
  (partsNegLaw.pack τ).1 V B x n

/-- `partsNegLaw_derivable` with the generator named. -/
@[blueprint "uni:partsneglaw-realized"
  (statement := /-- The statement `partsNegLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem partsNegLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x : Interface V B) (n M e : ℕ),
      x.size ≤ M → x.depth ≤ e →
        (partsNegLaw x n).Realized (partsNegLaw.gen τ V B x n) (e + 10)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (partsNegLaw.pack τ).2 hτ

/-- The statement of the library, `partsNegLaw_derivable`, from the pack. -/
theorem partsNegLaw' : type_of% @TC0SubExp.ArithImpl.partsNegLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := partsNegLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V B x n M e h1 h2
  exact (hc x n M e h1 h2).derivable

/-- `partsNonneg_derivesEach` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def partsNonneg.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x : Interface V B)
        (n M e : ℕ),
        x.size ≤ M → x.depth ≤ e → ([x.sign] ⟹ []) ∈ hyps →
          RealizesEach (ρ V B x n) hyps (e + 10) (c * ((n + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (posPart x) (magSeq x) n ++ BitSeq.zeroSeqs (negPart x) 0 n)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := partsNonnegLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x n M e hM he hmem =>
      RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      have hs := size_depth_sign_le hM he
      exact (h₁ x n M e hM he).apply (r := 1) le_rfl (by simp [partsNonnegLaw])
        (RealizesEach.single (Realizes.hyp_le (S := [x.sign] ⟹ []) (L := M + 1) hmem
          (by seq_arith) (by seq_arith)))
    case hf => poly_bdd⟩

/-- The generator of `partsNonneg.pack`. -/
def partsNonneg.gen (τ : TautFam) (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B) (n : ℕ) :
    List (Derivation V) :=
  (partsNonneg.pack τ).1 V B x n

/-- `partsNonneg_derivesEach` with the generator named. -/
@[blueprint "uni:partsnonneg-realized"
  (statement := /-- The statement `partsNonneg\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem partsNonneg_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x : Interface V B)
      (n M e : ℕ),
      x.size ≤ M → x.depth ≤ e → ([x.sign] ⟹ []) ∈ hyps →
        RealizesEach (partsNonneg.gen τ V B x n) hyps (e + 10) (c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (posPart x) (magSeq x) n ++ BitSeq.zeroSeqs (negPart x) 0 n) :=
  (partsNonneg.pack τ).2 hτ

/-- The statement of the library, `partsNonneg_derivesEach`, from the pack. -/
theorem partsNonneg' : type_of% @TC0SubExp.ArithImpl.partsNonneg_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := partsNonneg_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V B hyps x n M e h1 h2 h3
  exact (hc hyps x n M e h1 h2 h3).derivesEach

/-- `partsNeg_derivesEach` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def partsNeg.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x : Interface V B)
        (n M e : ℕ),
        x.size ≤ M → x.depth ≤ e → ([] ⟹ [x.sign]) ∈ hyps →
          RealizesEach (ρ V B x n) hyps (e + 10) (c * ((n + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (negPart x) (magSeq x) n ++ BitSeq.zeroSeqs (posPart x) 0 n)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := partsNegLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x n M e hM he hmem =>
      RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      have hs := size_depth_sign_le hM he
      exact (h₁ x n M e hM he).apply (r := 1) le_rfl (by simp [partsNegLaw])
        (RealizesEach.single (Realizes.hyp_le (S := [] ⟹ [x.sign]) (L := M + 1) hmem
          (by seq_arith) (by seq_arith)))
    case hf => poly_bdd⟩

/-- The generator of `partsNeg.pack`. -/
def partsNeg.gen (τ : TautFam) (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B) (n : ℕ) :
    List (Derivation V) :=
  (partsNeg.pack τ).1 V B x n

/-- `partsNeg_derivesEach` with the generator named. -/
@[blueprint "uni:partsneg-realized"
  (statement := /-- The statement `partsNeg\_derivesEach` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem partsNeg_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x : Interface V B)
      (n M e : ℕ),
      x.size ≤ M → x.depth ≤ e → ([] ⟹ [x.sign]) ∈ hyps →
        RealizesEach (partsNeg.gen τ V B x n) hyps (e + 10) (c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (negPart x) (magSeq x) n ++ BitSeq.zeroSeqs (posPart x) 0 n) :=
  (partsNeg.pack τ).2 hτ

/-- The statement of the library, `partsNeg_derivesEach`, from the pack. -/
theorem partsNeg' : type_of% @TC0SubExp.ArithImpl.partsNeg_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := partsNeg_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V B hyps x n M e h1 h2 h3
  exact (hc hyps x n M e h1 h2 h3).derivesEach

/-- `normCanLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the library's. -/
def normCanLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P N : BitSeq V) (W M e : ℕ),
        BitSeq.Bounded P W M e → BitSeq.Bounded N W M e →
          (normCanLaw P N W).Realized (ρ V P N W) (e + 18) (c * ((W + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cZ, hZ⟩ := ultNonzeroLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ P N W M e hP hN =>
      Law.Realized.of_le ?core le_rfl (hc W M)⟩
    case core =>
      let H : Set (Sequent V) := {H | H ∈ (normCanLaw P N W).hyps}
      have hbd := normCan_seq_bdd hP hN
      have h1 : Realizes _ H (e + 18) _ ([ult P N W] ⟹ (List.range W).map (usub N P)) :=
        (((hZ P N W M e hP hN).apply_nil rfl).mono_depth).head
      have h2 : Realizes _ H (e + 18) _
          ([ult P N W] ⟹ (List.range W).map (usub N P) ++ (normI P N W).mags) :=
        h1.weaken_le (List.Subset.refl _) (List.subset_append_left _ _)
          (hbd.2.trans (by omega)) hbd.1
      have h3 : ∀ i ∈ List.range W,
          Realizes _ H (e + 18) _ (usub N P i :: [ult P N W] ⟹ (normI P N W).mags) :=
        fun i hi => by
          have hi' := List.mem_range.1 hi
          have hb := normCan_cut_bdd hP hN hi'
          exact ((Law.realizes_step_of_abstract (hτ _) _ muxSelLaw_valid (k := 5) (by decide) _
            (muxSelLaw_subst (ult P N W) (usub N P i) (usub P N i))
            (normI_atoms le_rfl hP hN hi') (by omega) RealizesEach.nil).head).weaken_le
            (List.Subset.refl _)
            (List.cons_subset.2 ⟨mux_mem_mags_normI P N hi', List.nil_subset _⟩)
            (hb.2.trans (by omega)) hb.1
      have final : RealizesEach _ H (e + 18) _ [[ult P N W] ⟹ (normI P N W).mags] :=
        RealizesEach.single (Realizes.cut_succ_list (List.range W) h3 h2 (m := W) (by simp)
          hbd.1)
      exact final
    case hf => poly_bdd⟩

/-- The generator of `normCanLaw.pack`. -/
def normCanLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (P N : BitSeq V)
    (W : ℕ) :
    List (Derivation V) :=
  (normCanLaw.pack τ κ).1 V P N W

/-- `normCanLaw_derivable` with the generator named. -/
@[blueprint "uni:normcanlaw-realized"
  (statement := /-- The statement `normCanLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem normCanLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P N : BitSeq V) (W M e : ℕ),
      BitSeq.Bounded P W M e → BitSeq.Bounded N W M e →
        (normCanLaw P N W).Realized (normCanLaw.gen τ κ V P N W) (e + 18)
          (c * ((W + 1) * (M + 1)) ^ c) :=
  (normCanLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `normCanLaw_derivable`, from the pack. -/
theorem normCanLaw' : type_of% @TC0SubExp.ArithImpl.normCanLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := normCanLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V P N W M e h1 h2
  exact (hc P N W M e h1 h2).derivable

/-- `repCaseLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the library's. -/
def repCaseLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q Z X Y : BitSeq V) (W n m M e : ℕ),
        W ≤ m → n ≤ m → BitSeq.Bounded Q m M (e + 12) → BitSeq.Bounded Z m M (e + 12) →
        BitSeq.Bounded X m M e → BitSeq.Bounded Y m M e →
          (repCaseLaw Q Z X Y W n).Realized (ρ V Q Z X Y W n) (e + 28)
            (c * ((m + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hComm⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₂, hZero⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₃, hCongr⟩ := uaddCongrLaw_realized hτ hκ
    obtain ⟨c₄, hSubAdd⟩ := usubAddLaw_realized hτ hκ
    obtain ⟨c₅, hHigh⟩ := uaddHighLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ Q Z X Y W n m M e hW hn hQ hZ hX hY =>
        Law.Realized.of_le ?core le_rfl (hc m M)⟩
    case core =>
      let H : Set (Sequent V) := {H | H ∈ (repCaseLaw Q Z X Y W n).hyps}
      have hX' : BitSeq.Bounded X m M (e + 12) := hX.mono_bdd
      have hY' : BitSeq.Bounded Y m M (e + 12) := hY.mono_bdd
      have hQn := hQ.mono hn le_rfl le_rfl
      have hZn := hZ.mono hn le_rfl le_rfl
      have hXn := hX.mono hn le_rfl le_rfl
      have hYn := hY.mono hn le_rfl le_rfl
      have hXn' := hX'.mono hn le_rfl le_rfl
      have hYn' := hY'.mono hn le_rfl le_rfl
      have hU := bounded_usub_of_le hW hX hY
      have hQW : BitSeq.Bounded Q W (M + 12 * (M + 1) * m ^ 2) (e + 12) :=
        (hQ.mono hW le_rfl le_rfl).mono_bdd
      have hYW : BitSeq.Bounded Y W (M + 12 * (M + 1) * m ^ 2) (e + 12) :=
        (hY.mono hW le_rfl le_rfl).mono_bdd
      have hXW₀ := hX.mono hW le_rfl le_rfl
      have hYW₀ := hY.mono hW le_rfl le_rfl
      have hB := size_depth_borrow_le hX hY hW
      have hzZ : RealizesEach _ H (e + 28) _ (BitSeq.zeroSeqs Z 0 n) :=
        (RealizesEach.zeroSeqs_of_hyps
          (fun _ hP => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ hP)))))
          (fun i _ hb => hZn i hb)).mono_depth
      have heQ : RealizesEach _ H (e + 28) _ (BitSeq.eqSeqs Q (usub X Y) W) :=
        (RealizesEach.eqSeqs_of_hyps
          (fun _ hP => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hP))))) hQW hU).mono_depth
      have hzQ : RealizesEach _ H (e + 28) _ (BitSeq.zeroSeqs Q W n) :=
        (RealizesEach.zeroSeqs_of_hyps
          (fun _ hP => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ hP))))
          (fun i _ hb => hQn i hb)).mono_depth
      have hb : Realizes _ H (e + 28) (carrySize m (M + 1) + 1) ([borrow X Y W] ⟹ []) :=
        Realizes.hyp_le (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self))) (by seq_arith) (by seq_arith)
      have hzX : RealizesEach _ H (e + 28) _ (BitSeq.zeroSeqs X W n) :=
        (RealizesEach.zeroSeqs_of_hyps
          (fun _ hP => List.mem_append_left _ (List.mem_append_right _ hP))
          (fun i _ hb => hXn i hb)).mono_depth
      have hzY : RealizesEach _ H (e + 28) _ (BitSeq.zeroSeqs Y W n) :=
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => List.mem_append_right _ hP)
          (fun i _ hb => hYn i hb)).mono_depth
      have l1 : RealizesEach _ H (e + 28) _ (BitSeq.eqSeqs (uadd Z X) (uadd X Z) n) :=
        (((hComm Z X n M (e + 12) hZn hXn').of_le le_rfl
          (polyBound_mono hn le_rfl)).apply_nil rfl).mono_depth
      have l2 : RealizesEach _ H (e + 28) _ (BitSeq.eqSeqs (uadd X Z) X n) :=
        (((hZero X Z n M (e + 12) hXn' hZn).of_le le_rfl (polyBound_mono hn le_rfl)).apply
          (r := m) (by omega) (length_uaddZeroLaw_hyps _ _ hn) hzZ).left
      have l12 := l1.eqSeqs_trans l2
      have cg : RealizesEach _ H (e + 28) _ (BitSeq.eqSeqs (uadd Q Y) (uadd (usub X Y) Y) W ++
          Formula.iffSeqs (carry Q Y W) (carry (usub X Y) Y W)) :=
        ((hCongr Q (usub X Y) Y Y W _ _ hQW hU hYW hYW).of_le le_rfl
          (polyBound_mono hW le_rfl)).apply (r := 4 * m) (by omega)
          (length_uaddCongrLaw_hyps _ _ _ _ hW)
          (heQ.append (RealizesEach.eqSeqs_refl hYW).mono_depth)
      have sa : RealizesEach _ H (e + 28) _ (BitSeq.eqSeqs (uadd (usub X Y) Y) X W ++
          Formula.iffSeqs (carry (usub X Y) Y W) (borrow X Y W)) :=
        ((hSubAdd X Y W M e hXW₀ hYW₀).apply_nil rfl).mono_bounds (by omega)
          (polyBound_mono hW le_rfl)
      have r1 : RealizesEach _ H (e + 28) _ (BitSeq.eqSeqs (uadd Q Y) X W) :=
        cg.left.eqSeqs_trans sa.left
      have hcW : Realizes _ H (e + 28) _ ([carry Q Y W] ⟹ []) :=
        ((cg.right.iffSeqs_trans sa.right).iff_mp).cut_append_le (Γ₁ := [carry Q Y W])
          (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) hb
      have hi : RealizesEach _ H (e + 28) _ (BitSeq.zeroSeqs (uadd Q Y) (W + 1) n ++
          BitSeq.zeroSeqs (carry Q Y) (W + 1) (n + 1)) :=
        ((hHigh Q Y W n M (e + 12) hQn hYn').of_le le_rfl (polyBound_mono hn le_rfl)).apply
          (r := 2 * m) (by omega) (length_uaddHighLaw_hyps _ _ _ hn) (hzQ.append hzY)
      have hbW : W < n → Realizes _ H (e + 28) _ ([uadd Q Y W] ⟹ []) := fun hWn =>
        (Law.realizes_step_of_abstract (hτ _) _ xorFalseLaw_valid (k := 6) (by decide) _
          (xorFalseLaw_subst (Q W) (Y W) (carry Q Y W))
          (xorFalse_atoms hQ hY' (lt_of_lt_of_le hWn hn)) (by omega)
          (RealizesEach.cons (hzQ.zeroSeqs_bit le_rfl hWn)
            (RealizesEach.cons (hzY.zeroSeqs_bit le_rfl hWn) (RealizesEach.single hcW)))).head
      have hQhigh : RealizesEach _ H (e + 28) _ (BitSeq.zeroSeqs (uadd Q Y) W n) :=
        RealizesEach.zeroSeqs_cons_bit hbW hi.left
      have final : RealizesEach _ H (e + 28) _ (BitSeq.eqSeqs (uadd Z X) (uadd Q Y) n) :=
        RealizesEach.eqSeqs_split
          (fun i hi' hiW => (l12.eqSeqs_bit hi').iffSeqs_trans (r1.eqSeqs_bit hiW).iffSeqs_symm)
          (fun i hi' hWi => RealizesEach.iffSeqs_of_false (M := 12 * (M + 1) * m ^ 2)
            (((l12.eqSeqs_bit hi').iff_mp).cut_append_le (Γ₁ := [uadd Z X i]) (Δ₁ := [])
              (Γ₂ := []) (Δ₂ := []) (hzX.zeroSeqs_bit hWi hi'))
            (hQhigh.zeroSeqs_bit hWi hi')
            (bdd_mono (bounded_uadd hZ hX' i (lt_of_lt_of_le hi' hn)))
            (bdd_mono (bounded_uadd hQ hY' i (lt_of_lt_of_le hi' hn))))
      exact final
    case hf => poly_bdd⟩

/-- The generator of `repCaseLaw.pack`. -/
def repCaseLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (Q Z X Y : BitSeq V) (W n : ℕ) :
    List (Derivation V) :=
  (repCaseLaw.pack τ κ).1 V Q Z X Y W n

/-- `repCaseLaw_derivable` with the generator named. -/
@[blueprint "uni:repcaselaw-realized"
  (statement := /-- The statement `repCaseLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem repCaseLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q Z X Y : BitSeq V) (W n m M e : ℕ),
      W ≤ m → n ≤ m → BitSeq.Bounded Q m M (e + 12) → BitSeq.Bounded Z m M (e + 12) →
      BitSeq.Bounded X m M e → BitSeq.Bounded Y m M e →
        (repCaseLaw Q Z X Y W n).Realized (repCaseLaw.gen τ κ V Q Z X Y W n) (e + 28)
          (c * ((m + 1) * (M + 1)) ^ c) :=
  (repCaseLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `repCaseLaw_derivable`, from the pack. -/
theorem repCaseLaw' : type_of% @TC0SubExp.ArithImpl.repCaseLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := repCaseLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V Q Z X Y W n m M e h1 h2 h3 h4 h5 h6
  exact (hc Q Z X Y W n m M e h1 h2 h3 h4 h5 h6).derivable

/-- `normRep_neg` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with a
constant in front. The proof is the library's. -/
def normRep_neg.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (K : Set (Sequent V)) (P N : BitSeq V)
        (W n m M e : ℕ),
        W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → ([] ⟹ [ult P N W]) ∈ K →
        (∀ S ∈ BitSeq.zeroSeqs P W n, S ∈ K) → (∀ S ∈ BitSeq.zeroSeqs N W n, S ∈ K) →
          RealizesEach (ρ V P N W n) K (e + 28) (c * ((m + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNeg⟩ := partsNeg_realizesEach hτ
    obtain ⟨c₂, hHigh⟩ := partsHighLaw_realized hτ
    obtain ⟨c₃, hAsymm⟩ := ultAsymmLaw_realized hτ hκ
    obtain ⟨c₄, hCase⟩ := repCaseLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ K P N W n m M e hW hn hP hN hL hzP hzN =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      have hu := size_depth_normI_of_le hW hP hN
      have hpu := bounded_parts hu.1 hu.2 m
      have hLb : (ult P N W).size ≤ carrySize m (M + 1) ∧ (ult P N W).depth ≤ e + 4 :=
        size_depth_borrow_le hP hN hW
      have hL' : Realizes _ K (e + 28) (carrySize m (M + 1) + 1) ([] ⟹ [ult P N W]) :=
        Realizes.hyp_le hL (by seq_arith) (by seq_arith)
      have hz0 : RealizesEach _ K (e + 28) _ (BitSeq.zeroSeqs (posPart (normI P N W)) 0 n) :=
        ((hNeg K (normI P N W) n _ _ hu.1 hu.2 hL).mono_depth.right).mono_bounds le_rfl
          (polyBound_mono hn le_rfl)
      have heQ : RealizesEach _ K (e + 28) _
          (BitSeq.eqSeqs (negPart (normI P N W)) (usub N P) W) :=
        RealizesEach.eqSeqs fun i hi => by
          rw [negPart_normI_of_lt P N hi]
          exact Law.realizes_step_of_abstract (hτ _) _ negMuxLaw_valid (k := 6) (by decide) _
            (negMuxLaw_subst (ult P N W) (usub N P i) (usub P N i)) (normI_atoms hW hP hN hi)
            (by omega) (RealizesEach.single hL')
      have hzQ : RealizesEach _ K (e + 28) _ (BitSeq.zeroSeqs (negPart (normI P N W)) W n) :=
        ((((hHigh (normI P N W) n _ _ hu.1 hu.2).apply_nil rfl).mono_depth).right).mono_bounds
          le_rfl (polyBound_mono hn le_rfl)
      have hasym : Realizes _ K (e + 28) _ ([ult P N W, ult N P W] ⟹ []) :=
        (((hAsymm P N W M e (hP.mono hW le_rfl le_rfl) (hN.mono hW le_rfl le_rfl)).apply_nil
          rfl).mono_bounds (by omega) (polyBound_mono hW le_rfl)).head
      have hb : Realizes _ K (e + 28) _ ([ult N P W] ⟹ []) :=
        hL'.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [ult N P W]) (Δ₂ := []) hasym
      have hzN' : RealizesEach _ K (e + 28) _ (BitSeq.zeroSeqs N W n) :=
        (RealizesEach.zeroSeqs_of_hyps hzN
          (fun i _ hb => hN i (lt_of_lt_of_le hb hn))).mono_depth
      have hzP' : RealizesEach _ K (e + 28) _ (BitSeq.zeroSeqs P W n) :=
        (RealizesEach.zeroSeqs_of_hyps hzP
          (fun i _ hb => hP i (lt_of_lt_of_le hb hn))).mono_depth
      exact (hCase (negPart (normI P N W)) (posPart (normI P N W)) N P W n m
        (M + (2 * (30 * (M + 1) * (m + 1) ^ 3) + 2)) e hW hn hpu.2.mono_bdd hpu.1.mono_bdd
        hN.mono_bdd hP.mono_bdd).apply (r := 4 * m + 1) le_rfl
        (length_repCaseLaw_hyps _ _ _ _ hW hn)
        (((((hz0.append heQ).append hzQ).append (RealizesEach.single hb)).append hzN').append hzP')
    case hf => poly_bdd⟩

/-- The generator of `normRep_neg.pack`. -/
def normRep_neg.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (P N : BitSeq V)
    (W n : ℕ) :
    List (Derivation V) :=
  (normRep_neg.pack τ κ).1 V P N W n

/-- `normRep_neg` with the generator named. -/
@[blueprint "uni:normrep-neg-realized"
  (statement := /-- The statement `normRep\_neg` of the library with its derivations named: the
    generator of this pack, a function of the data of the statement and not of its bounds, realizes
    it, relative to the generators that are its parameters. -/)]
theorem normRep_neg_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (K : Set (Sequent V)) (P N : BitSeq V) (W n m M e : ℕ),
      W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → ([] ⟹ [ult P N W]) ∈ K →
      (∀ S ∈ BitSeq.zeroSeqs P W n, S ∈ K) → (∀ S ∈ BitSeq.zeroSeqs N W n, S ∈ K) →
        RealizesEach (normRep_neg.gen τ κ V P N W n) K (e + 28) (c * ((m + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P) n) :=
  (normRep_neg.pack τ κ).2 hτ hκ

/-- The statement of the library, `normRep_neg`, from the pack. -/
theorem normRep_neg' : type_of% @TC0SubExp.ArithImpl.normRep_neg.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := normRep_neg_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V K P N W n m M e h1 h2 h3 h4 h5 h6 h7
  exact (hc K P N W n m M e h1 h2 h3 h4 h5 h6 h7).derivesEach

/-- `normRep_nonneg` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with a
constant in front. The proof is the library's. -/
def normRep_nonneg.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (K : Set (Sequent V)) (P N : BitSeq V)
        (W n m M e : ℕ),
        W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → ([ult P N W] ⟹ []) ∈ K →
        (∀ S ∈ BitSeq.zeroSeqs P W n, S ∈ K) → (∀ S ∈ BitSeq.zeroSeqs N W n, S ∈ K) →
          RealizesEach (ρ V P N W n) K (e + 28) (c * ((m + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNN⟩ := partsNonneg_realizesEach hτ
    obtain ⟨c₂, hHigh⟩ := partsHighLaw_realized hτ
    obtain ⟨c₄, hCase⟩ := repCaseLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ K P N W n m M e hW hn hP hN hL hzP hzN =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      have hu := size_depth_normI_of_le hW hP hN
      have hpu := bounded_parts hu.1 hu.2 m
      have hLb : (ult P N W).size ≤ carrySize m (M + 1) ∧ (ult P N W).depth ≤ e + 4 :=
        size_depth_borrow_le hP hN hW
      have hL' : Realizes _ K (e + 28) (carrySize m (M + 1) + 1) ([ult P N W] ⟹ []) :=
        Realizes.hyp_le hL (by seq_arith) (by seq_arith)
      have hz0 : RealizesEach _ K (e + 28) _ (BitSeq.zeroSeqs (negPart (normI P N W)) 0 n) :=
        ((hNN K (normI P N W) n _ _ hu.1 hu.2 hL).mono_depth.right).mono_bounds le_rfl
          (polyBound_mono hn le_rfl)
      have heQ : RealizesEach _ K (e + 28) _
          (BitSeq.eqSeqs (posPart (normI P N W)) (usub P N) W) :=
        RealizesEach.eqSeqs fun i hi => by
          rw [posPart_normI_of_lt P N hi]
          exact Law.realizes_step_of_abstract (hτ _) _ posMuxLaw_valid (k := 6) (by decide) _
            (posMuxLaw_subst (ult P N W) (usub N P i) (usub P N i)) (normI_atoms hW hP hN hi)
            (by omega) (RealizesEach.single hL')
      have hzQ : RealizesEach _ K (e + 28) _ (BitSeq.zeroSeqs (posPart (normI P N W)) W n) :=
        ((((hHigh (normI P N W) n _ _ hu.1 hu.2).apply_nil rfl).mono_depth).left).mono_bounds
          le_rfl (polyBound_mono hn le_rfl)
      have hzN' : RealizesEach _ K (e + 28) _ (BitSeq.zeroSeqs N W n) :=
        (RealizesEach.zeroSeqs_of_hyps hzN
          (fun i _ hb => hN i (lt_of_lt_of_le hb hn))).mono_depth
      have hzP' : RealizesEach _ K (e + 28) _ (BitSeq.zeroSeqs P W n) :=
        (RealizesEach.zeroSeqs_of_hyps hzP
          (fun i _ hb => hP i (lt_of_lt_of_le hb hn))).mono_depth
      exact ((hCase (posPart (normI P N W)) (negPart (normI P N W)) P N W n m
        (M + (2 * (30 * (M + 1) * (m + 1) ^ 3) + 2)) e hW hn hpu.1.mono_bdd hpu.2.mono_bdd
        hP.mono_bdd hN.mono_bdd).apply (r := 4 * m + 1) le_rfl
        (length_repCaseLaw_hyps _ _ _ _ hW hn)
        (((((hz0.append heQ).append hzQ).append (RealizesEach.single hL')).append hzP').append
          hzN')).eqSeqs_symm
    case hf => poly_bdd⟩

/-- The generator of `normRep_nonneg.pack`. -/
def normRep_nonneg.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (P N : BitSeq V) (W n : ℕ) :
    List (Derivation V) :=
  (normRep_nonneg.pack τ κ).1 V P N W n

/-- `normRep_nonneg` with the generator named. -/
@[blueprint "uni:normrep-nonneg-realized"
  (statement := /-- The statement `normRep\_nonneg` of the library with its derivations named: the
    generator of this pack, a function of the data of the statement and not of its bounds, realizes
    it, relative to the generators that are its parameters. -/)]
theorem normRep_nonneg_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (K : Set (Sequent V)) (P N : BitSeq V) (W n m M e : ℕ),
      W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → ([ult P N W] ⟹ []) ∈ K →
      (∀ S ∈ BitSeq.zeroSeqs P W n, S ∈ K) → (∀ S ∈ BitSeq.zeroSeqs N W n, S ∈ K) →
        RealizesEach (normRep_nonneg.gen τ κ V P N W n) K (e + 28) (c * ((m + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P) n) :=
  (normRep_nonneg.pack τ κ).2 hτ hκ

/-- The statement of the library, `normRep_nonneg`, from the pack. -/
theorem normRep_nonneg' : type_of% @TC0SubExp.ArithImpl.normRep_nonneg.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := normRep_nonneg_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V K P N W n m M e h1 h2 h3 h4 h5 h6 h7
  exact (hc K P N W n m M e h1 h2 h3 h4 h5 h6 h7).derivesEach

/-- `normRepLaw_derivable_of_le` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def normRepLaw_derivable_of_le.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P N : BitSeq V) (W n m M e : ℕ),
        W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e →
          (normRepLaw P N W n).Realized (ρ V P N W n) (e + 28) (c * ((m + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hA⟩ := normRep_neg_realizesEach hτ hκ
    obtain ⟨c₂, hB⟩ := normRep_nonneg_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ P N W n m M e hW hn hP hN =>
      Law.Realized.of_le ?core le_rfl (hc m M)⟩
    case core =>
      /-- The two cases on the sign bit $L=(P<_WN)$ of the normal form are derived from the
      hypotheses of the law and one additional hypothesis sequent each, and joined by a case
      distinction on $L$. -/
      let K₀ : Set (Sequent V) := {H | H ∈ (normRepLaw P N W n).hyps}
      have hzP : ∀ S ∈ BitSeq.zeroSeqs P W n, S ∈ K₀ := fun _ hS => List.mem_append_left _ hS
      have hzN : ∀ S ∈ BitSeq.zeroSeqs N W n, S ∈ K₀ := fun _ hS => List.mem_append_right _ hS
      have hLb : (ult P N W).size ≤ carrySize m (M + 1) ∧ (ult P N W).depth ≤ e + 4 :=
        size_depth_borrow_le hP hN hW
      have final : RealizesEach _ K₀ (e + 28) _ (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N)
          (uadd (negPart (normI P N W)) P) n) :=
        RealizesEach.by_cases_hyp_le (M := carrySize m (M + 1)) (ult P N W)
          (hA _ P N W n m M e hW hn hP hN (Set.mem_insert _ _)
            (fun S hS => Set.mem_insert_of_mem _ (hzP S hS))
            (fun S hS => Set.mem_insert_of_mem _ (hzN S hS)))
          (hB _ P N W n m M e hW hn hP hN (Set.mem_insert _ _)
            (fun S hS => Set.mem_insert_of_mem _ (hzP S hS))
            (fun S hS => Set.mem_insert_of_mem _ (hzN S hS)))
          (bdd_mono hLb)
      exact final
    case hf => poly_bdd⟩

/-- The generator of `normRepLaw_derivable_of_le.pack`. -/
def normRepLaw_derivable_of_le.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (P N : BitSeq V) (W n : ℕ) :
    List (Derivation V) :=
  (normRepLaw_derivable_of_le.pack τ κ).1 V P N W n

/-- `normRepLaw_derivable_of_le` with the generator named. -/
@[blueprint "uni:normreplaw-derivable-of-le-realized"
  (statement := /-- The statement `normRepLaw\_derivable\_of\_le` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem normRepLaw_derivable_of_le_realized {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P N : BitSeq V) (W n m M e : ℕ),
      W ≤ m → n ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e →
        (normRepLaw P N W n).Realized (normRepLaw_derivable_of_le.gen τ κ V P N W n) (e + 28)
          (c * ((m + 1) * (M + 1)) ^ c) :=
  (normRepLaw_derivable_of_le.pack τ κ).2 hτ hκ

/-- The statement of the library, `normRepLaw_derivable_of_le`, from the pack. -/
theorem normRepLaw_derivable_of_le' :
    type_of% @TC0SubExp.ArithImpl.normRepLaw_derivable_of_le.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := normRepLaw_derivable_of_le_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V P N W n m M e h1 h2 h3 h4
  exact (hc P N W n m M e h1 h2 h3 h4).derivable

/-- `normRepLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def normRepLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P N : BitSeq V) (W n M e : ℕ),
        BitSeq.Bounded P (max W n) M e → BitSeq.Bounded N (max W n) M e →
          (normRepLaw P N W n).Realized (ρ V P N W n) (e + 28) (c * ((max W n + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c, hc⟩ := normRepLaw_derivable_of_le_realized hτ hκ
    exact ⟨c, fun {V} _ P N W n M e hP hN =>
      hc P N W n (max W n) M e (le_max_left _ _) (le_max_right _ _) hP hN⟩⟩

/-- The generator of `normRepLaw.pack`. -/
def normRepLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (P N : BitSeq V)
    (W n : ℕ) :
    List (Derivation V) :=
  (normRepLaw.pack τ κ).1 V P N W n

/-- `normRepLaw_derivable` with the generator named. -/
@[blueprint "uni:normreplaw-realized"
  (statement := /-- The statement `normRepLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem normRepLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P N : BitSeq V) (W n M e : ℕ),
      BitSeq.Bounded P (max W n) M e → BitSeq.Bounded N (max W n) M e →
        (normRepLaw P N W n).Realized (normRepLaw.gen τ κ V P N W n) (e + 28)
          (c * ((max W n + 1) * (M + 1)) ^ c) :=
  (normRepLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `normRepLaw_derivable`, from the pack. -/
theorem normRepLaw' : type_of% @TC0SubExp.ArithImpl.normRepLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := normRepLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V P N W n M e h1 h2
  exact (hc P N W n M e h1 h2).derivable

/-- `uaddSwap_derivesEach` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def uaddSwap.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (A B C D : BitSeq V)
        (n M e : ℕ),
        BitSeq.Bounded A n M e → BitSeq.Bounded B n M e → BitSeq.Bounded C n M e →
        BitSeq.Bounded D n M e →
          RealizesEach (ρ V A B C D n) hyps (e + 32) (c * ((n + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd A D) (uadd C B)) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hComm⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₂, hCongr⟩ := uaddCongrLaw_realized hτ hκ
    obtain ⟨c₃, hInter⟩ := uaddInterchangeLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ hyps A B C D n M e hA hB hC hD =>
      RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      have hAB := bounded_uadd hA hB
      have hAD := bounded_uadd hA hD
      have hCD := bounded_uadd hC hD
      have hDC := bounded_uadd hD hC
      have hBC := bounded_uadd hB hC
      have hCB := bounded_uadd hC hB
      /-- $(A+B)+(C+D)\equiv_n(A+B)+(D+C)$: congruence and commutativity of $C,D$. -/
      have s1 : RealizesEach _ hyps (e + 32) _
          (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd A B) (uadd D C)) n) :=
        ((hCongr (uadd A B) (uadd A B) (uadd C D) (uadd D C) n _ _ hAB hAB hCD hDC).apply
          (r := 4 * n) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl)
          ((RealizesEach.eqSeqs_refl hAB).mono_depth.append
            ((hComm C D n M e hC hD).apply_nil rfl).mono_depth)).left
      /-- $(A+B)+(D+C)\equiv_n(A+D)+(B+C)$: interchange. -/
      have s2 : RealizesEach _ hyps (e + 32) _
          (BitSeq.eqSeqs (uadd (uadd A B) (uadd D C)) (uadd (uadd A D) (uadd B C)) n) :=
        (hInter A B D C n M e hA hB hD hC).apply_nil rfl
      /-- $(A+D)+(B+C)\equiv_n(A+D)+(C+B)$: congruence and commutativity of $B,C$. -/
      have s3 : RealizesEach _ hyps (e + 32) _
          (BitSeq.eqSeqs (uadd (uadd A D) (uadd B C)) (uadd (uadd A D) (uadd C B)) n) :=
        ((hCongr (uadd A D) (uadd A D) (uadd B C) (uadd C B) n _ _ hAD hAD hBC hCB).apply
          (r := 4 * n) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl)
          ((RealizesEach.eqSeqs_refl hAD).mono_depth.append
            ((hComm B C n M e hB hC).apply_nil rfl).mono_depth)).left
      exact (s1.eqSeqs_trans s2).eqSeqs_trans s3
    case hf => poly_bdd⟩

/-- The generator of `uaddSwap.pack`. -/
def uaddSwap.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (A B C D : BitSeq V)
    (n : ℕ) :
    List (Derivation V) :=
  (uaddSwap.pack τ κ).1 V A B C D n

/-- `uaddSwap_derivesEach` with the generator named. -/
@[blueprint "uni:uaddswap-realized"
  (statement := /-- The statement `uaddSwap\_derivesEach` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem uaddSwap_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (A B C D : BitSeq V)
      (n M e : ℕ),
      BitSeq.Bounded A n M e → BitSeq.Bounded B n M e → BitSeq.Bounded C n M e →
      BitSeq.Bounded D n M e →
        RealizesEach (uaddSwap.gen τ κ V A B C D n) hyps (e + 32) (c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd A D) (uadd C B)) n) :=
  (uaddSwap.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddSwap_derivesEach`, from the pack. -/
theorem uaddSwap' : type_of% @TC0SubExp.ArithImpl.uaddSwap_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := uaddSwap_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps A B C D n M e h1 h2 h3 h4
  exact (hc hyps A B C D n M e h1 h2 h3 h4).derivesEach

/-- `uaddSwapFirst_derivesEach` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddSwapFirst.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (A B C D : BitSeq V)
        (n M e : ℕ),
        BitSeq.Bounded A n M e → BitSeq.Bounded B n M e → BitSeq.Bounded C n M e →
        BitSeq.Bounded D n M e →
          RealizesEach (ρ V A B C D n) hyps (e + 32) (c * ((n + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd C B) (uadd A D)) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hComm⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₂, hSwap⟩ := uaddSwap_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ hyps A B C D n M e hA hB hC hD =>
      RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      /-- $(A+B)+(C+D)\equiv_n(C+D)+(A+B)$: commutativity at the two sums. -/
      have s1 : RealizesEach _ hyps (e + 32) _
          (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd C D) (uadd A B)) n) :=
        ((hComm (uadd A B) (uadd C D) n _ _ (bounded_uadd hA hB) (bounded_uadd hC hD)).apply_nil
          rfl).mono_depth
      /-- $(C+D)+(A+B)\equiv_n(C+B)+(A+D)$: exchange of the second summands. -/
      exact s1.eqSeqs_trans (hSwap hyps C D A B n M e hC hD hA hB)
    case hf => poly_bdd⟩

/-- The generator of `uaddSwapFirst.pack`. -/
def uaddSwapFirst.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (A B C D : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (uaddSwapFirst.pack τ κ).1 V A B C D n

/-- `uaddSwapFirst_derivesEach` with the generator named. -/
@[blueprint "uni:uaddswapfirst-realized"
  (statement := /-- The statement `uaddSwapFirst\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddSwapFirst_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (A B C D : BitSeq V)
      (n M e : ℕ),
      BitSeq.Bounded A n M e → BitSeq.Bounded B n M e → BitSeq.Bounded C n M e →
      BitSeq.Bounded D n M e →
        RealizesEach (uaddSwapFirst.gen τ κ V A B C D n) hyps (e + 32) (c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd C B) (uadd A D)) n) :=
  (uaddSwapFirst.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddSwapFirst_derivesEach`, from the pack. -/
theorem uaddSwapFirst' : type_of% @TC0SubExp.ArithImpl.uaddSwapFirst_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := uaddSwapFirst_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps A B C D n M e h1 h2 h3 h4
  exact (hc hyps A B C D n M e h1 h2 h3 h4).derivesEach

/-- `pairTransLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def pairTransLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → BitSeq V → BitSeq V → BitSeq V →
         BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P N P' N' P'' N'' : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded P n M e → BitSeq.Bounded N n M e → BitSeq.Bounded P' n M e →
        BitSeq.Bounded N' n M e → BitSeq.Bounded P'' n M e → BitSeq.Bounded N'' n M e →
          (pairTransLaw P N P' N' P'' N'' n).Realized (ρ V P N P' N' P'' N'' n) (e + 34)
            (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hSwap⟩ := uaddSwap_realizesEach hτ hκ
    obtain ⟨c₂, hSwapF⟩ := uaddSwapFirst_realizesEach hτ hκ
    obtain ⟨c₃, hCongr⟩ := uaddCongrLaw_realized hτ hκ
    obtain ⟨c₄, hCancel⟩ := uaddCancelLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ P N P' N' P'' N'' n M e hP hN hP' hN' hP'' hN'' =>
        Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $\mathcal H$ is the set of the hypotheses
      $P+N'\equiv_nP'+N$ and $P'+N''\equiv_nP''+N'$ of the law. All sums of two operands are
      $(n,12(M+1)n^2,e+7)$-bounded. -/
      let H : Set (Sequent V) := {H | H ∈ (pairTransLaw P N P' N' P'' N'' n).hyps}
      have b1 := bounded_uadd hP hN''
      have b2 := bounded_uadd hP' hN'
      have b3 := bounded_uadd hP hN'
      have b4 := bounded_uadd hP' hN''
      have b5 := bounded_uadd hP' hN
      have b6 := bounded_uadd hP'' hN'
      have b7 := bounded_uadd hP'' hN
      have hyp1 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd P N') (uadd P' N) n) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hQ => List.mem_append_left _ hQ) b3 b5).mono_depth
      have hyp2 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd P' N'') (uadd P'' N') n) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hQ => List.mem_append_right _ hQ) b4 b6).mono_depth
      /-- $(P+N'')+(P'+N')\equiv_n(P+N')+(P'+N'')$: exchange of the second summands. -/
      have s1 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P N'') (uadd P' N'))
          (uadd (uadd P N') (uadd P' N'')) n) :=
        (hSwap H P N'' P' N' n M e hP hN'' hP' hN').mono_depth
      /-- $(P+N')+(P'+N'')\equiv_n(P'+N)+(P''+N')$: congruence with the two hypotheses. -/
      have s2 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P N') (uadd P' N''))
          (uadd (uadd P' N) (uadd P'' N')) n) :=
        ((hCongr (uadd P N') (uadd P' N) (uadd P' N'') (uadd P'' N') n _ _ b3 b5 b4 b6).apply
          (r := 4 * n) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl)
          (hyp1.append hyp2)).left
      /-- $(P'+N)+(P''+N')\equiv_n(P''+N)+(P'+N')$: exchange of the first summands. -/
      have s3 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P' N) (uadd P'' N'))
          (uadd (uadd P'' N) (uadd P' N')) n) :=
        (hSwapF H P' N P'' N' n M e hP' hN hP'' hN').mono_depth
      /-- Cancellation of $P'+N'$. -/
      have final : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd P N'') (uadd P'' N) n) :=
        (hCancel (uadd P N'') (uadd P'' N) (uadd P' N') n _ _ b1 b7 b2).apply (r := 2 * n)
          (by omega) (length_uaddCancelLaw_hyps _ _ _ le_rfl)
          ((s1.eqSeqs_trans s2).eqSeqs_trans s3)
      exact final
    case hf => poly_bdd⟩

/-- The generator of `pairTransLaw.pack`. -/
def pairTransLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (P N P' N' P'' N'' : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (pairTransLaw.pack τ κ).1 V P N P' N' P'' N'' n

/-- `pairTransLaw_derivable` with the generator named. -/
@[blueprint "uni:pairtranslaw-realized"
  (statement := /-- The statement `pairTransLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem pairTransLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P N P' N' P'' N'' : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded P n M e → BitSeq.Bounded N n M e → BitSeq.Bounded P' n M e →
      BitSeq.Bounded N' n M e → BitSeq.Bounded P'' n M e → BitSeq.Bounded N'' n M e →
        (pairTransLaw P N P' N' P'' N'' n).Realized (pairTransLaw.gen τ κ V P N P' N' P'' N'' n)
          (e + 34) (c * ((n + 1) * (M + 1)) ^ c) :=
  (pairTransLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `pairTransLaw_derivable`, from the pack. -/
theorem pairTransLaw' : type_of% @TC0SubExp.ArithImpl.pairTransLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := pairTransLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V P N P' N' P'' N'' n M e h1 h2 h3 h4 h5 h6
  exact (hc P N P' N' P'' N'' n M e h1 h2 h3 h4 h5 h6).derivable

/-- `pairAddLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def pairAddLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → BitSeq V → BitSeq V → BitSeq V →
         BitSeq V → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded P₁ n M e → BitSeq.Bounded N₁ n M e → BitSeq.Bounded P₁' n M e →
        BitSeq.Bounded N₁' n M e → BitSeq.Bounded P₂ n M e → BitSeq.Bounded N₂ n M e →
        BitSeq.Bounded P₂' n M e → BitSeq.Bounded N₂' n M e →
          (pairAddLaw P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n).Realized (ρ V P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n)
            (e + 34) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hInter⟩ := uaddInterchangeLaw_realized hτ hκ
    obtain ⟨c₂, hCongr⟩ := uaddCongrLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n M e hP₁ hN₁ hP₁' hN₁' hP₂ hN₂ hP₂' hN₂' =>
        Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $\mathcal H$ is the set of the hypotheses
      $P_1+N_1'\equiv_nP_1'+N_1$ and $P_2+N_2'\equiv_nP_2'+N_2$ of the law. -/
      let H : Set (Sequent V) := {H | H ∈ (pairAddLaw P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n).hyps}
      have b1 := bounded_uadd hP₁ hN₁'
      have b2 := bounded_uadd hP₁' hN₁
      have b3 := bounded_uadd hP₂ hN₂'
      have b4 := bounded_uadd hP₂' hN₂
      have hyp1 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd P₁ N₁') (uadd P₁' N₁) n) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hQ => List.mem_append_left _ hQ) b1 b2).mono_depth
      have hyp2 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd P₂ N₂') (uadd P₂' N₂) n) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hQ => List.mem_append_right _ hQ) b3 b4).mono_depth
      /-- $(P_1+P_2)+(N_1'+N_2')\equiv_n(P_1+N_1')+(P_2+N_2')$: interchange. -/
      have s1 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P₁ P₂) (uadd N₁' N₂'))
          (uadd (uadd P₁ N₁') (uadd P₂ N₂')) n) :=
        ((hInter P₁ P₂ N₁' N₂' n M e hP₁ hP₂ hN₁' hN₂').apply_nil rfl).mono_depth
      /-- $(P_1+N_1')+(P_2+N_2')\equiv_n(P_1'+N_1)+(P_2'+N_2)$: congruence with the two
      hypotheses. -/
      have s2 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P₁ N₁') (uadd P₂ N₂'))
          (uadd (uadd P₁' N₁) (uadd P₂' N₂)) n) :=
        ((hCongr (uadd P₁ N₁') (uadd P₁' N₁) (uadd P₂ N₂') (uadd P₂' N₂) n _ _ b1 b2 b3 b4).apply
          (r := 4 * n) (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl)
          (hyp1.append hyp2)).left
      /-- $(P_1'+N_1)+(P_2'+N_2)\equiv_n(P_1'+P_2')+(N_1+N_2)$: interchange. -/
      have s3 : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P₁' N₁) (uadd P₂' N₂))
          (uadd (uadd P₁' P₂') (uadd N₁ N₂)) n) :=
        ((hInter P₁' N₁ P₂' N₂ n M e hP₁' hN₁ hP₂' hN₂).apply_nil rfl).mono_depth
      have final : RealizesEach _ H (e + 34) _ (BitSeq.eqSeqs (uadd (uadd P₁ P₂) (uadd N₁' N₂'))
          (uadd (uadd P₁' P₂') (uadd N₁ N₂)) n) :=
        (s1.eqSeqs_trans s2).eqSeqs_trans s3
      exact final
    case hf => poly_bdd⟩

/-- The generator of `pairAddLaw.pack`. -/
def pairAddLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (pairAddLaw.pack τ κ).1 V P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n

/-- `pairAddLaw_derivable` with the generator named. -/
@[blueprint "uni:pairaddlaw-realized"
  (statement := /-- The statement `pairAddLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem pairAddLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded P₁ n M e → BitSeq.Bounded N₁ n M e → BitSeq.Bounded P₁' n M e →
      BitSeq.Bounded N₁' n M e → BitSeq.Bounded P₂ n M e → BitSeq.Bounded N₂ n M e →
      BitSeq.Bounded P₂' n M e → BitSeq.Bounded N₂' n M e →
        (pairAddLaw P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n).Realized
          (pairAddLaw.gen τ κ V P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n) (e + 34)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (pairAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `pairAddLaw_derivable`, from the pack. -/
theorem pairAddLaw' : type_of% @TC0SubExp.ArithImpl.pairAddLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := pairAddLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n M e h1 h2 h3 h4 h5 h6 h7 h8
  exact (hc P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' n M e h1 h2 h3 h4 h5 h6 h7 h8).derivable

/-- `sameSignLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def sameSignLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (A Z A' Z' : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded A n M e → BitSeq.Bounded Z n M e → BitSeq.Bounded A' n M e →
        BitSeq.Bounded Z' n M e →
          (sameSignLaw A Z A' Z' n).Realized (ρ V A Z A' Z' n) (e + 15)
            (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hComm⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₂, hZero⟩ := uaddZeroLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ A Z A' Z' n M e hA hZ hA' hZ' =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      let H : Set (Sequent V) := {H | H ∈ (sameSignLaw A Z A' Z' n).hyps}
      have hz : RealizesEach _ H (e + 15) _ (BitSeq.zeroSeqs Z 0 n) :=
        (RealizesEach.zeroSeqs_of_hyps
          (fun _ hP => List.mem_append_left _ (List.mem_append_left _ hP))
          (fun i _ hb => hZ i hb)).mono_depth
      have hz' : RealizesEach _ H (e + 15) _ (BitSeq.zeroSeqs Z' 0 n) :=
        (RealizesEach.zeroSeqs_of_hyps
          (fun _ hP => List.mem_append_left _ (List.mem_append_right _ hP))
          (fun i _ hb => hZ' i hb)).mono_depth
      have hE : RealizesEach _ H (e + 15) _ (BitSeq.eqSeqs (uadd A Z') (uadd Z A') n) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hP => List.mem_append_right _ hP)
          (bounded_uadd hA hZ') (bounded_uadd hZ hA')).mono_depth
      /-- $A+Z'\equiv_nA$ (zero law). -/
      have s1 : RealizesEach _ H (e + 15) _ (BitSeq.eqSeqs (uadd A Z') A n) :=
        ((hZero A Z' n M e hA hZ').apply (r := n) le_rfl (length_uaddZeroLaw_hyps _ _ le_rfl)
          hz').left
      /-- $Z+A'\equiv_nA'+Z$ (commutativity) and $A'+Z\equiv_nA'$ (zero law). -/
      have s2 : RealizesEach _ H (e + 15) _ (BitSeq.eqSeqs (uadd Z A') (uadd A' Z) n) :=
        (hComm Z A' n M e hZ hA').apply_nil rfl
      have s3 : RealizesEach _ H (e + 15) _ (BitSeq.eqSeqs (uadd A' Z) A' n) :=
        ((hZero A' Z n M e hA' hZ).apply (r := n) le_rfl (length_uaddZeroLaw_hyps _ _ le_rfl)
          hz).left
      have final : RealizesEach _ H (e + 15) _ (BitSeq.eqSeqs A A' n) :=
        ((s1.eqSeqs_symm.eqSeqs_trans hE).eqSeqs_trans s2).eqSeqs_trans s3
      exact final
    case hf => poly_bdd⟩

/-- The generator of `sameSignLaw.pack`. -/
def sameSignLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (A Z A' Z' : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (sameSignLaw.pack τ κ).1 V A Z A' Z' n

/-- `sameSignLaw_derivable` with the generator named. -/
@[blueprint "uni:samesignlaw-realized"
  (statement := /-- The statement `sameSignLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem sameSignLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (A Z A' Z' : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded A n M e → BitSeq.Bounded Z n M e → BitSeq.Bounded A' n M e →
      BitSeq.Bounded Z' n M e →
        (sameSignLaw A Z A' Z' n).Realized (sameSignLaw.gen τ κ V A Z A' Z' n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (sameSignLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `sameSignLaw_derivable`, from the pack. -/
theorem sameSignLaw' : type_of% @TC0SubExp.ArithImpl.sameSignLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := sameSignLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V A Z A' Z' n M e h1 h2 h3 h4
  exact (hc A Z A' Z' n M e h1 h2 h3 h4).derivable

/-- The magnitude bits of an interface, as the map of `magSeq` over `List.range B`. -/
theorem mags_eq_map_magSeq {V : Type u} {B : ℕ} (v : Interface V B) :
    v.mags = (List.range B).map (magSeq v) := by
  apply List.ext_getElem
  · simp [Interface.mags]
  · intro i h1 h2
    simp only [Interface.mags, List.length_ofFn] at h1
    simp [Interface.mags, magSeq, h1]

/-- `mixedSignLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the library's. -/
def mixedSignLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (v : Interface V B) (Y : BitSeq V)
        (m M e : ℕ),
        B ≤ m → v.size ≤ M → v.depth ≤ e → BitSeq.Bounded Y (m + 1) (2 * M + 2) (e + 2) →
          (mixedSignLaw v Y m).Realized (ρ V B v Y m) (e + 20) (c * ((m + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNeg⟩ := partsNeg_realizesEach hτ
    obtain ⟨c₂, hHigh⟩ := partsHighLaw_realized hτ
    obtain ⟨c₃, hEqZ⟩ := uaddEqZeroLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ v Y m M e hBm hM he hY =>
      Law.Realized.of_le ?core le_rfl (hc m M)⟩
    case core =>
      let H : Set (Sequent V) := {H | H ∈ (mixedSignLaw v Y m).hyps}
      have hpv := (bounded_parts hM he (m + 1)).2
      have hsb := size_depth_sign_le hM he
      have hcb := size_depth_canSeq_le hM he
      have hYm := hY m (Nat.lt_succ_self m)
      have hs : Realizes _ H (e + 20) (M + 1) ([] ⟹ [v.sign]) :=
        Realizes.hyp_le (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
          (by seq_arith) (by seq_arith)
      have hcan : Realizes _ H (e + 20) (M + 1) v.canSeq :=
        Realizes.hyp_le (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ List.mem_cons_self))) (hcb.2.trans (by omega)) hcb.1
      have hz : RealizesEach _ H (e + 20) _ (BitSeq.zeroSeqs (uadd (negPart v) Y) 0 (m + 1)) :=
        (RealizesEach.zeroSeqs_of_hyps
          (fun _ hP => List.mem_append_left _ (List.mem_append_right _ hP))
          (fun i _ hb => bounded_uadd hpv hY i hb)).mono_depth
      have hym : Realizes _ H (e + 20) (2 * M + 2 + 1) ([Y m] ⟹ []) :=
        Realizes.hyp_le (List.mem_append_right _ List.mem_cons_self) (by seq_arith)
          (by seq_arith)
      have hN : RealizesEach _ H (e + 20) _ (BitSeq.eqSeqs (negPart v) (magSeq v) (m + 1)) :=
        ((hNeg H v (m + 1) M e hM he
          (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))).mono_depth).left
      have hH : RealizesEach _ H (e + 20) _ (BitSeq.zeroSeqs (negPart v) B (m + 1)) :=
        (((hHigh v (m + 1) M e hM he).apply_nil rfl).mono_depth).right
      have hE : RealizesEach _ H (e + 20) _ (BitSeq.zeroSeqs (negPart v) 0 m) :=
        (hEqZ (negPart v) Y m _ _ hpv hY).apply (r := m + 3) (by omega)
          (length_uaddEqZeroLaw_hyps _ _ m)
          (hz.append (RealizesEach.cons (hH.zeroSeqs_bit hBm (Nat.lt_succ_self m))
            (RealizesEach.single hym)))
      have hmag : ∀ i ∈ List.range B, Realizes _ H (e + 20) _ (magSeq v i :: [] ⟹ []) :=
        fun i hiB => by
          have hi : i < m := lt_of_lt_of_le (List.mem_range.1 hiB) hBm
          exact ((hN.eqSeqs_bit (Nat.lt_succ_of_lt hi)).iff_mpr).cut_append_le
            (Γ₁ := [magSeq v i]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
            (hE.zeroSeqs_bit (Nat.zero_le _) hi)
      have hm0 : Realizes _ H (e + 20) _ ([] ⟹ v.mags) :=
        hs.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := v.mags) hcan
      have final : RealizesEach _ H (e + 20) _ [([] : List (Formula V)) ⟹ []] :=
        RealizesEach.single (Realizes.cut_succ_all_le (List.range B) hmag
          (mags_eq_map_magSeq v ▸ hm0) (m := m)
          (by rw [List.length_range]; exact hBm)
          (mags_eq_map_magSeq v ▸ size_nzSeq_le hM))
      exact final
    case hf => poly_bdd⟩

/-- The generator of `mixedSignLaw.pack`. -/
def mixedSignLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (v : Interface V B) (Y : BitSeq V) (m : ℕ) :
    List (Derivation V) :=
  (mixedSignLaw.pack τ κ).1 V B v Y m

/-- `mixedSignLaw_derivable` with the generator named. -/
@[blueprint "uni:mixedsignlaw-realized"
  (statement := /-- The statement `mixedSignLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mixedSignLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (v : Interface V B) (Y : BitSeq V) (m M e : ℕ),
      B ≤ m → v.size ≤ M → v.depth ≤ e → BitSeq.Bounded Y (m + 1) (2 * M + 2) (e + 2) →
        (mixedSignLaw v Y m).Realized (mixedSignLaw.gen τ κ V B v Y m) (e + 20)
          (c * ((m + 1) * (M + 1)) ^ c) :=
  (mixedSignLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mixedSignLaw_derivable`, from the pack. -/
theorem mixedSignLaw' : type_of% @TC0SubExp.ArithImpl.mixedSignLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mixedSignLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V B v Y m M e h1 h2 h3 h4
  exact (hc v Y m M e h1 h2 h3 h4).derivable

/-- `signedUnique_nonneg_nonneg` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def signedUnique_nonneg_nonneg.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (K : Set (Sequent V)) (w : Interface V B)
        (w' : Interface V B') (m M e : ℕ),
        w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → ([w.sign] ⟹ []) ∈ K →
        ([w'.sign] ⟹ []) ∈ K →
        (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
            (m + 1), S ∈ K) →
          RealizesEach (ρ V B B' w w' m) K (e + 20) (c * ((m + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNN⟩ := partsNonneg_realizesEach hτ
    obtain ⟨c₂, hSame⟩ := sameSignLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V B B'} _ K w w' m M e hM hM' he he' h1 h2 hE =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      have hp := bounded_parts hM he (m + 1)
      have hp' := bounded_parts hM' he' (m + 1)
      have hs := size_depth_sign_le hM he
      have hs' := size_depth_sign_le hM' he'
      /-- $w^+\equiv|w|$, $w^-\equiv\underline0$, and the same for $w'$ (horizon $m+1$). -/
      have pn := (hNN K w (m + 1) M e hM he h1).mono_depth (d' := e + 20)
      have pn' := (hNN K w' (m + 1) M e hM' he' h2).mono_depth (d' := e + 20)
      have hE' : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
          (uadd (negPart w) (posPart w')) (m + 1)) :=
        (RealizesEach.eqSeqs_of_hyps hE (bounded_uadd hp.1 hp'.2)
          (bounded_uadd hp.2 hp'.1)).mono_depth
      /-- $w^+\equiv w'^+$ by the law of equal signs, hence $|w|\equiv|w'|$. -/
      have same : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (posPart w) (posPart w') (m + 1)) :=
        (hSame (posPart w) (negPart w) (posPart w') (negPart w') (m + 1) _ _ hp.1 hp.2 hp'.1
          hp'.2).apply (r := 4 * (m + 1)) (by omega) (length_sameSignLaw_hyps _ _ _ _ _)
          ((pn.right.append pn'.right).append hE')
      have hmag : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
        ((pn.left.eqSeqs_symm.eqSeqs_trans same).eqSeqs_trans pn'.left).eqSeqs_mono
          (Nat.le_succ m)
      /-- The sign bits are both false. -/
      have hsign : RealizesEach _ K (e + 20) _ (Formula.iffSeqs w.sign w'.sign) :=
        RealizesEach.iffSeqs_of_false (M := M)
          (Realizes.hyp_le (L := M + 1) h1 (by seq_arith) (by seq_arith))
          (Realizes.hyp_le (L := M + 1) h2 (by seq_arith) (by seq_arith))
          (bdd_mono hs) (bdd_mono hs')
      exact hsign.append hmag
    case hf => poly_bdd⟩

/-- The generator of `signedUnique_nonneg_nonneg.pack`. -/
def signedUnique_nonneg_nonneg.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (B B' : ℕ) (w : Interface V B) (w' : Interface V B') (m : ℕ) :
    List (Derivation V) :=
  (signedUnique_nonneg_nonneg.pack τ κ).1 V B B' w w' m

/-- `signedUnique_nonneg_nonneg` with the generator named. -/
@[blueprint "uni:signedunique-nonneg-nonneg-realized"
  (statement := /-- The statement `signedUnique\_nonneg\_nonneg` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem signedUnique_nonneg_nonneg_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (K : Set (Sequent V)) (w : Interface V B)
      (w' : Interface V B') (m M e : ℕ),
      w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → ([w.sign] ⟹ []) ∈ K →
      ([w'.sign] ⟹ []) ∈ K →
      (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w')) (m + 1),
          S ∈ K) →
        RealizesEach (signedUnique_nonneg_nonneg.gen τ κ V B B' w w' m) K (e + 20)
          (c * ((m + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
  (signedUnique_nonneg_nonneg.pack τ κ).2 hτ hκ

/-- The statement of the library, `signedUnique_nonneg_nonneg`, from the pack. -/
theorem signedUnique_nonneg_nonneg' :
    type_of% @TC0SubExp.ArithImpl.signedUnique_nonneg_nonneg.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := signedUnique_nonneg_nonneg_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' K w w' m M e h1 h2 h3 h4 h5 h6 h7
  exact (hc K w w' m M e h1 h2 h3 h4 h5 h6 h7).derivesEach

/-- `signedUnique_neg_neg` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def signedUnique_neg_neg.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (K : Set (Sequent V)) (w : Interface V B)
        (w' : Interface V B') (m M e : ℕ),
        w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → ([] ⟹ [w.sign]) ∈ K →
        ([] ⟹ [w'.sign]) ∈ K →
        (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
            (m + 1), S ∈ K) →
          RealizesEach (ρ V B B' w w' m) K (e + 20) (c * ((m + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNeg⟩ := partsNeg_realizesEach hτ
    obtain ⟨c₂, hSame⟩ := sameSignLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V B B'} _ K w w' m M e hM hM' he he' h1 h2 hE =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      have hp := bounded_parts hM he (m + 1)
      have hp' := bounded_parts hM' he' (m + 1)
      have hs := size_depth_sign_le hM he
      have hs' := size_depth_sign_le hM' he'
      /-- $w^-\equiv|w|$, $w^+\equiv\underline0$, and the same for $w'$ (horizon $m+1$). -/
      have pg := (hNeg K w (m + 1) M e hM he h1).mono_depth (d' := e + 20)
      have pg' := (hNeg K w' (m + 1) M e hM' he' h2).mono_depth (d' := e + 20)
      have hE' : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
          (uadd (negPart w) (posPart w')) (m + 1)) :=
        (RealizesEach.eqSeqs_of_hyps hE (bounded_uadd hp.1 hp'.2)
          (bounded_uadd hp.2 hp'.1)).mono_depth
      /-- $w^-\equiv w'^-$ by the law of equal signs (with the hypothesis reversed), hence
      $|w|\equiv|w'|$. -/
      have same : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (negPart w) (negPart w') (m + 1)) :=
        (hSame (negPart w) (posPart w) (negPart w') (posPart w') (m + 1) _ _ hp.2 hp.1 hp'.2
          hp'.1).apply (r := 4 * (m + 1)) (by omega) (length_sameSignLaw_hyps _ _ _ _ _)
          ((pg.right.append pg'.right).append hE'.eqSeqs_symm)
      have hmag : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
        ((pg.left.eqSeqs_symm.eqSeqs_trans same).eqSeqs_trans pg'.left).eqSeqs_mono
          (Nat.le_succ m)
      /-- The sign bits are both true. -/
      have hsign : RealizesEach _ K (e + 20) _ (Formula.iffSeqs w.sign w'.sign) :=
        RealizesEach.iffSeqs_of_true (M := M)
          (Realizes.hyp_le (L := M + 1) h1 (by seq_arith) (by seq_arith))
          (Realizes.hyp_le (L := M + 1) h2 (by seq_arith) (by seq_arith))
          (bdd_mono hs) (bdd_mono hs')
      exact hsign.append hmag
    case hf => poly_bdd⟩

/-- The generator of `signedUnique_neg_neg.pack`. -/
def signedUnique_neg_neg.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (B B' : ℕ) (w : Interface V B) (w' : Interface V B') (m : ℕ) :
    List (Derivation V) :=
  (signedUnique_neg_neg.pack τ κ).1 V B B' w w' m

/-- `signedUnique_neg_neg` with the generator named. -/
@[blueprint "uni:signedunique-neg-neg-realized"
  (statement := /-- The statement `signedUnique\_neg\_neg` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem signedUnique_neg_neg_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (K : Set (Sequent V)) (w : Interface V B)
      (w' : Interface V B') (m M e : ℕ),
      w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → ([] ⟹ [w.sign]) ∈ K →
      ([] ⟹ [w'.sign]) ∈ K →
      (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w')) (m + 1),
          S ∈ K) →
        RealizesEach (signedUnique_neg_neg.gen τ κ V B B' w w' m) K (e + 20)
          (c * ((m + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
  (signedUnique_neg_neg.pack τ κ).2 hτ hκ

/-- The statement of the library, `signedUnique_neg_neg`, from the pack. -/
theorem signedUnique_neg_neg' : type_of% @TC0SubExp.ArithImpl.signedUnique_neg_neg.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := signedUnique_neg_neg_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' K w w' m M e h1 h2 h3 h4 h5 h6 h7
  exact (hc K w w' m M e h1 h2 h3 h4 h5 h6 h7).derivesEach

/-- `signedUnique_nonneg_neg` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def signedUnique_nonneg_neg.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (K : Set (Sequent V)) (w : Interface V B)
        (w' : Interface V B') (m M e : ℕ),
        B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
        ([w.sign] ⟹ []) ∈ K → ([] ⟹ [w'.sign]) ∈ K → w'.canSeq ∈ K →
        (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
            (m + 1), S ∈ K) →
          RealizesEach (ρ V B B' w w' m) K (e + 20) (c * ((m + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNN⟩ := partsNonneg_realizesEach hτ
    obtain ⟨c₂, hNeg⟩ := partsNeg_realizesEach hτ
    obtain ⟨c₃, hHigh⟩ := partsHighLaw_realized hτ
    obtain ⟨c₄, hComm⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₅, hZero⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₆, hMixed⟩ := mixedSignLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V B B'} _ K w w' m M e hBm hB'm hM hM' he he' h1 h2 hcan' hE =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      have hp := bounded_parts hM he (m + 1)
      have hp' := bounded_parts hM' he' (m + 1)
      have hs := size_depth_sign_le hM he
      have hs' := size_depth_sign_le hM' he'
      have hcb' := size_depth_canSeq_le hM' he'
      have hmg := magSeq_bounded hM he m
      have hmg' := magSeq_bounded hM' he' m
      /-- $w^-\equiv\underline0$ and $w'^+\equiv\underline0$ (horizon $m+1$). -/
      have pn := (hNN K w (m + 1) M e hM he h1).mono_depth (d' := e + 20)
      have pg' := (hNeg K w' (m + 1) M e hM' he' h2).mono_depth (d' := e + 20)
      have hE' : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
          (uadd (negPart w) (posPart w')) (m + 1)) :=
        (RealizesEach.eqSeqs_of_hyps hE (bounded_uadd hp.1 hp'.2)
          (bounded_uadd hp.2 hp'.1)).mono_depth
      /-- $w'^-+w^+\equiv w^++w'^-\equiv w^-+w'^+\equiv w^-\equiv\underline0$: commutativity,
      the hypothesis, the zero law. -/
      have c1 : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (uadd (negPart w') (posPart w))
          (uadd (posPart w) (negPart w')) (m + 1)) :=
        ((hComm (negPart w') (posPart w) (m + 1) _ _ hp'.2 hp.1).apply_nil rfl).mono_depth
      have c2 : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (uadd (negPart w) (posPart w'))
          (negPart w) (m + 1)) :=
        ((hZero (negPart w) (posPart w') (m + 1) _ _ hp.2 hp'.1).apply (r := m + 1) (by omega)
          (length_uaddZeroLaw_hyps _ _ le_rfl) pg'.right).left
      have hz : RealizesEach _ K (e + 20) _
          (BitSeq.zeroSeqs (uadd (negPart w') (posPart w)) 0 (m + 1)) :=
        ((c1.eqSeqs_trans hE').eqSeqs_trans c2).zeroSeqs_of_eqSeqs_zeroSeqs pn.right
      have hpm : Realizes _ K (e + 20) _ ([posPart w m] ⟹ []) :=
        ((((hHigh w (m + 1) M e hM he).apply_nil rfl).mono_depth).left).zeroSeqs_bit hBm
          (Nat.lt_succ_self m)
      /-- The law of different signs for $w'$ and $Y=w^+$ gives the empty sequent; every
      conclusion follows by weakening. -/
      have hempty : Realizes _ K (e + 20) _ (([] : List (Formula V)) ⟹ []) :=
        ((hMixed w' (posPart w) m M e hB'm hM' he' hp.1).apply (r := m + 4) le_rfl
          (length_mixedSignLaw_hyps _ _ _)
          (((RealizesEach.cons (Realizes.hyp_le (L := M + 1) h2 (by seq_arith) (by seq_arith))
            (RealizesEach.single (Realizes.hyp_le hcan' (hcb'.2.trans (by omega)) hcb'.1))).append
            hz).append (RealizesEach.single hpm))).head
      have hmag : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
        RealizesEach.eqSeqs fun i hi => RealizesEach.iffSeqs_of_empty (M := M + 1) hempty
          (bdd_mono (hmg i hi)) (bdd_mono (hmg' i hi))
      have hsign : RealizesEach _ K (e + 20) _ (Formula.iffSeqs w.sign w'.sign) :=
        RealizesEach.iffSeqs_of_empty (M := M) hempty (bdd_mono hs) (bdd_mono hs')
      exact hsign.append hmag
    case hf => poly_bdd⟩

/-- The generator of `signedUnique_nonneg_neg.pack`. -/
def signedUnique_nonneg_neg.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (B B' : ℕ) (w : Interface V B) (w' : Interface V B') (m : ℕ) :
    List (Derivation V) :=
  (signedUnique_nonneg_neg.pack τ κ).1 V B B' w w' m

/-- `signedUnique_nonneg_neg` with the generator named. -/
@[blueprint "uni:signedunique-nonneg-neg-realized"
  (statement := /-- The statement `signedUnique\_nonneg\_neg` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem signedUnique_nonneg_neg_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (K : Set (Sequent V)) (w : Interface V B)
      (w' : Interface V B') (m M e : ℕ),
      B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → ([w.sign] ⟹ []) ∈ K →
      ([] ⟹ [w'.sign]) ∈ K → w'.canSeq ∈ K →
      (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w')) (m + 1),
          S ∈ K) →
        RealizesEach (signedUnique_nonneg_neg.gen τ κ V B B' w w' m) K (e + 20)
          (c * ((m + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
  (signedUnique_nonneg_neg.pack τ κ).2 hτ hκ

/-- The statement of the library, `signedUnique_nonneg_neg`, from the pack. -/
theorem signedUnique_nonneg_neg' : type_of% @TC0SubExp.ArithImpl.signedUnique_nonneg_neg.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := signedUnique_nonneg_neg_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' K w w' m M e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact (hc K w w' m M e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).derivesEach

/-- `signedUnique_neg_nonneg` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def signedUnique_neg_nonneg.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (K : Set (Sequent V)) (w : Interface V B)
        (w' : Interface V B') (m M e : ℕ),
        B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
        ([] ⟹ [w.sign]) ∈ K → ([w'.sign] ⟹ []) ∈ K → w.canSeq ∈ K →
        (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
            (m + 1), S ∈ K) →
          RealizesEach (ρ V B B' w w' m) K (e + 20) (c * ((m + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNN⟩ := partsNonneg_realizesEach hτ
    obtain ⟨c₂, hNeg⟩ := partsNeg_realizesEach hτ
    obtain ⟨c₃, hHigh⟩ := partsHighLaw_realized hτ
    obtain ⟨c₅, hZero⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₆, hMixed⟩ := mixedSignLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V B B'} _ K w w' m M e hBm hB'm hM hM' he he' h1 h2 hcan hE =>
        RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      have hp := bounded_parts hM he (m + 1)
      have hp' := bounded_parts hM' he' (m + 1)
      have hs := size_depth_sign_le hM he
      have hs' := size_depth_sign_le hM' he'
      have hcb := size_depth_canSeq_le hM he
      have hmg := magSeq_bounded hM he m
      have hmg' := magSeq_bounded hM' he' m
      /-- $w^+\equiv\underline0$ and $w'^-\equiv\underline0$ (horizon $m+1$). -/
      have pg := (hNeg K w (m + 1) M e hM he h1).mono_depth (d' := e + 20)
      have pn' := (hNN K w' (m + 1) M e hM' he' h2).mono_depth (d' := e + 20)
      have hE' : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
          (uadd (negPart w) (posPart w')) (m + 1)) :=
        (RealizesEach.eqSeqs_of_hyps hE (bounded_uadd hp.1 hp'.2)
          (bounded_uadd hp.2 hp'.1)).mono_depth
      /-- $w^-+w'^+\equiv w^++w'^-\equiv w^+\equiv\underline0$: the hypothesis and the zero
      law. -/
      have c2 : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
          (posPart w) (m + 1)) :=
        ((hZero (posPart w) (negPart w') (m + 1) _ _ hp.1 hp'.2).apply (r := m + 1) (by omega)
          (length_uaddZeroLaw_hyps _ _ le_rfl) pn'.right).left
      have hz : RealizesEach _ K (e + 20) _
          (BitSeq.zeroSeqs (uadd (negPart w) (posPart w')) 0 (m + 1)) :=
        (hE'.eqSeqs_symm.eqSeqs_trans c2).zeroSeqs_of_eqSeqs_zeroSeqs pg.right
      have hpm : Realizes _ K (e + 20) _ ([posPart w' m] ⟹ []) :=
        ((((hHigh w' (m + 1) M e hM' he').apply_nil rfl).mono_depth).left).zeroSeqs_bit hB'm
          (Nat.lt_succ_self m)
      /-- The law of different signs for $w$ and $Y=w'^+$ gives the empty sequent; every
      conclusion follows by weakening. -/
      have hempty : Realizes _ K (e + 20) _ (([] : List (Formula V)) ⟹ []) :=
        ((hMixed w (posPart w') m M e hBm hM he hp'.1).apply (r := m + 4) le_rfl
          (length_mixedSignLaw_hyps _ _ _)
          (((RealizesEach.cons (Realizes.hyp_le (L := M + 1) h1 (by seq_arith) (by seq_arith))
            (RealizesEach.single (Realizes.hyp_le hcan (hcb.2.trans (by omega)) hcb.1))).append
            hz).append (RealizesEach.single hpm))).head
      have hmag : RealizesEach _ K (e + 20) _ (BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
        RealizesEach.eqSeqs fun i hi => RealizesEach.iffSeqs_of_empty (M := M + 1) hempty
          (bdd_mono (hmg i hi)) (bdd_mono (hmg' i hi))
      have hsign : RealizesEach _ K (e + 20) _ (Formula.iffSeqs w.sign w'.sign) :=
        RealizesEach.iffSeqs_of_empty (M := M) hempty (bdd_mono hs) (bdd_mono hs')
      exact hsign.append hmag
    case hf => poly_bdd⟩

/-- The generator of `signedUnique_neg_nonneg.pack`. -/
def signedUnique_neg_nonneg.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (B B' : ℕ) (w : Interface V B) (w' : Interface V B') (m : ℕ) :
    List (Derivation V) :=
  (signedUnique_neg_nonneg.pack τ κ).1 V B B' w w' m

/-- `signedUnique_neg_nonneg` with the generator named. -/
@[blueprint "uni:signedunique-neg-nonneg-realized"
  (statement := /-- The statement `signedUnique\_neg\_nonneg` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem signedUnique_neg_nonneg_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (K : Set (Sequent V)) (w : Interface V B)
      (w' : Interface V B') (m M e : ℕ),
      B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → ([] ⟹ [w.sign]) ∈ K →
      ([w'.sign] ⟹ []) ∈ K → w.canSeq ∈ K →
      (∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w')) (m + 1),
          S ∈ K) →
        RealizesEach (signedUnique_neg_nonneg.gen τ κ V B B' w w' m) K (e + 20)
          (c * ((m + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
  (signedUnique_neg_nonneg.pack τ κ).2 hτ hκ

/-- The statement of the library, `signedUnique_neg_nonneg`, from the pack. -/
theorem signedUnique_neg_nonneg' : type_of% @TC0SubExp.ArithImpl.signedUnique_neg_nonneg.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := signedUnique_neg_nonneg_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' K w w' m M e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact (hc K w w' m M e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).derivesEach

/-- `signedUniqueLawAt_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def signedUniqueLawAt.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (w : Interface V B) (w' : Interface V B')
        (m M e : ℕ),
        B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
          (signedUniqueLawAt w w' m).Realized (ρ V B B' w w' m) (e + 20)
            (c * ((m + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hPP⟩ := signedUnique_nonneg_nonneg_realizesEach hτ hκ
    obtain ⟨c₂, hNN⟩ := signedUnique_neg_neg_realizesEach hτ hκ
    obtain ⟨c₃, hPN⟩ := signedUnique_nonneg_neg_realizesEach hτ hκ
    obtain ⟨c₄, hNP⟩ := signedUnique_neg_nonneg_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V B B'} _ w w' m M e hBm hB'm hM hM' he he' =>
        Law.Realized.of_le ?core le_rfl (hc m M)⟩
    case core =>
      /-- Notation: $\mathcal K_0$ is the set of the hypotheses of the law. The four cases on
      the sign bits $w^\pm$, $w'^\pm$ are derived from $\mathcal K_0$ and two additional
      hypothesis sequents each, and joined by two case distinctions. -/
      let K₀ : Set (Sequent V) := {H | H ∈ (signedUniqueLawAt w w' m).hyps}
      have hE₀ : ∀ S ∈ BitSeq.eqSeqs (uadd (posPart w) (negPart w'))
          (uadd (negPart w) (posPart w')) (m + 1), S ∈ K₀ :=
        fun _ hS => List.mem_append_right _ hS
      have hc₀ : w.canSeq ∈ K₀ := List.mem_append_left _ List.mem_cons_self
      have hc₀' : w'.canSeq ∈ K₀ :=
        List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hs := size_depth_sign_le hM he
      have hs' := size_depth_sign_le hM' he'
      have final : RealizesEach _ K₀ (e + 20) _
          (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
        RealizesEach.by_cases_hyp_le (M := M) w.sign
          (RealizesEach.by_cases_hyp_le (M := M) w'.sign
            (hNN _ w w' m M e hM hM' he he' (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
              (Set.mem_insert _ _)
              fun S hS => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hE₀ S hS)))
            (hNP _ w w' m M e hBm hB'm hM hM' he he'
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc₀))
              fun S hS => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hE₀ S hS)))
            (bdd_mono hs'))
          (RealizesEach.by_cases_hyp_le (M := M) w'.sign
            (hPN _ w w' m M e hBm hB'm hM hM' he he'
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc₀'))
              fun S hS => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hE₀ S hS)))
            (hPP _ w w' m M e hM hM' he he' (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
              (Set.mem_insert _ _)
              fun S hS => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hE₀ S hS)))
            (bdd_mono hs'))
          (bdd_mono hs)
      exact final
    case hf => poly_bdd⟩

/-- The generator of `signedUniqueLawAt.pack`. -/
def signedUniqueLawAt.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B B' : ℕ)
    (w : Interface V B) (w' : Interface V B') (m : ℕ) :
    List (Derivation V) :=
  (signedUniqueLawAt.pack τ κ).1 V B B' w w' m

/-- `signedUniqueLawAt_derivable` with the generator named. -/
@[blueprint "uni:signeduniquelawat-realized"
  (statement := /-- The statement `signedUniqueLawAt\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem signedUniqueLawAt_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (w : Interface V B) (w' : Interface V B')
      (m M e : ℕ),
      B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
        (signedUniqueLawAt w w' m).Realized (signedUniqueLawAt.gen τ κ V B B' w w' m) (e + 20)
          (c * ((m + 1) * (M + 1)) ^ c) :=
  (signedUniqueLawAt.pack τ κ).2 hτ hκ

/-- The statement of the library, `signedUniqueLawAt_derivable`, from the pack. -/
theorem signedUniqueLawAt' : type_of% @TC0SubExp.ArithImpl.signedUniqueLawAt_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := signedUniqueLawAt_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' w w' m M e h1 h2 h3 h4 h5 h6
  exact (hc w w' m M e h1 h2 h3 h4 h5 h6).derivable

/-- `signedUniqueLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the library's. -/
def signedUniqueLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (w : Interface V B) (w' : Interface V B')
        (M e : ℕ),
        w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
          (signedUniqueLaw w w').Realized (ρ V B B' w w') (e + 20)
            (c * ((B + B' + 1) * (M + 1)) ^ c)} :=
  ⟨fun V _ B B' w w' => signedUniqueLawAt.gen τ κ V B B' w w' (max B B'), fun hτ hκ => by
    obtain ⟨c, hc⟩ := signedUniqueLawAt_realized hτ hκ
    refine ⟨c, fun {V B B'} _ w w' M e hM hM' he he' => ?_⟩
    have key := hc w w' (max B B') M e (le_max_left _ _) (le_max_right _ _) hM hM' he he'
    change RealizesEach _ {H | H ∈ (signedUniqueLaw w w').hyps} _ _ (Interface.eqSeqs w w')
    rw [interface_eqSeqs_eq]
    exact key.mono_bounds le_rfl
      (polyBound_mono (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) le_rfl)⟩

/-- The generator of `signedUniqueLaw.pack`. -/
def signedUniqueLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B B' : ℕ)
    (w : Interface V B) (w' : Interface V B') :
    List (Derivation V) :=
  (signedUniqueLaw.pack τ κ).1 V B B' w w'

/-- `signedUniqueLaw_derivable` with the generator named. -/
@[blueprint "uni:signeduniquelaw-realized"
  (statement := /-- The statement `signedUniqueLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem signedUniqueLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (w : Interface V B) (w' : Interface V B')
      (M e : ℕ),
      w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
        (signedUniqueLaw w w').Realized (signedUniqueLaw.gen τ κ V B B' w w') (e + 20)
          (c * ((B + B' + 1) * (M + 1)) ^ c) :=
  (signedUniqueLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `signedUniqueLaw_derivable`, from the pack. -/
theorem signedUniqueLaw' : type_of% @TC0SubExp.ArithImpl.signedUniqueLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := signedUniqueLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' w w' M e h1 h2 h3 h4
  exact (hc w w' M e h1 h2 h3 h4).derivable

/-- `repUniqueLawAt_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def repUniqueLawAt.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' →
         BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (w : Interface V B) (w' : Interface V B')
        (P N P' N' : BitSeq V) (m M e : ℕ),
        B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
        BitSeq.Bounded P (m + 1) M e → BitSeq.Bounded N (m + 1) M e →
        BitSeq.Bounded P' (m + 1) M e → BitSeq.Bounded N' (m + 1) M e →
          (repUniqueLawAt w w' P N P' N' m).Realized (ρ V B B' w w' P N P' N' m) (e + 38)
            (c * ((m + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hComm⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₂, hPT⟩ := pairTransLaw_realized hτ hκ
    obtain ⟨c₃, hSU⟩ := signedUniqueLawAt_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V B B'} _ w w' P N P' N' m M e hBm hB'm hM hM' he he' hP hN hP' hN' =>
        Law.Realized.of_le ?core le_rfl (hc m M)⟩
    case core =>
      /-- Notation: $\mathcal H$ is the set of the hypotheses of the law; $R$, $R'$, $E$ are its
      three equivalences (all at the horizon $m+1$). The parts of $w,w'$ and the sequences
      $P,N,P',N'$ are $(m+1,2M+2,e+2)$-bounded. -/
      let H : Set (Sequent V) := {H | H ∈ (repUniqueLawAt w w' P N P' N' m).hyps}
      have hp := bounded_parts hM he (m + 1)
      have hp' := bounded_parts hM' he' (m + 1)
      have hP₁ : BitSeq.Bounded P (m + 1) (2 * M + 2) (e + 2) := hP.mono_bdd
      have hN₁ : BitSeq.Bounded N (m + 1) (2 * M + 2) (e + 2) := hN.mono_bdd
      have hP₁' : BitSeq.Bounded P' (m + 1) (2 * M + 2) (e + 2) := hP'.mono_bdd
      have hN₁' : BitSeq.Bounded N' (m + 1) (2 * M + 2) (e + 2) := hN'.mono_bdd
      have hcb := size_depth_canSeq_le hM he
      have hcb' := size_depth_canSeq_le hM' he'
      have hcan : Realizes _ H (e + 38) (M + 1) w.canSeq :=
        Realizes.hyp_le (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ List.mem_cons_self))) (hcb.2.trans (by omega)) hcb.1
      have hcan' : Realizes _ H (e + 38) (M + 1) w'.canSeq :=
        Realizes.hyp_le (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))
          (hcb'.2.trans (by omega)) hcb'.1
      have hR : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd (posPart w) N) (uadd (negPart w) P) (m + 1)) :=
        (RealizesEach.eqSeqs_of_hyps
          (fun _ hS => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hS)))
          (bounded_uadd hp.1 hN₁) (bounded_uadd hp.2 hP₁)).mono_depth
      have hR' : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd (posPart w') N') (uadd (negPart w') P') (m + 1)) :=
        (RealizesEach.eqSeqs_of_hyps
          (fun _ hS => List.mem_append_left _ (List.mem_append_right _ hS))
          (bounded_uadd hp'.1 hN₁') (bounded_uadd hp'.2 hP₁')).mono_depth
      have hE : RealizesEach _ H (e + 38) _ (BitSeq.eqSeqs (uadd P N') (uadd P' N) (m + 1)) :=
        (RealizesEach.eqSeqs_of_hyps (fun _ hS => List.mem_append_right _ hS)
          (bounded_uadd hP₁ hN₁') (bounded_uadd hP₁' hN₁)).mono_depth
      /-- Step 1: transitivity for the pairs $(w^+,w^-)$, $(P,N)$, $(P',N')$, with $R$ (right
      side commuted) and $E$: $w^++N'\equiv P'+w^-$. -/
      have a1 : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd (posPart w) N) (uadd P (negPart w)) (m + 1)) :=
        hR.eqSeqs_trans ((hComm (negPart w) P (m + 1) _ _ hp.2 hP₁).apply_nil rfl).mono_depth
      have t1 : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd (posPart w) N') (uadd P' (negPart w)) (m + 1)) :=
        (hPT (posPart w) (negPart w) P N P' N' (m + 1) _ _ hp.1 hp.2 hP₁ hN₁ hP₁' hN₁').apply
          (r := 4 * (m + 1)) (by omega) (length_pairTransLaw_hyps _ _ _ _ _ _ _) (a1.append hE)
      /-- Step 2: transitivity for the pairs $(w^+,w^-)$, $(P',N')$, $(w'^+,w'^-)$, with step 1
      and $R'$ (reversed, left side commuted): $w^++w'^-\equiv w'^++w^-$. -/
      have a2 : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd P' (negPart w')) (uadd (posPart w') N') (m + 1)) :=
        (((hComm P' (negPart w') (m + 1) _ _ hP₁' hp'.2).apply_nil rfl).mono_depth).eqSeqs_trans
          hR'.eqSeqs_symm
      have t2 : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (posPart w') (negPart w))
            (m + 1)) :=
        (hPT (posPart w) (negPart w) P' N' (posPart w') (negPart w') (m + 1) _ _ hp.1 hp.2 hP₁'
          hN₁' hp'.1 hp'.2).apply (r := 4 * (m + 1)) (by omega)
          (length_pairTransLaw_hyps _ _ _ _ _ _ _) (t1.append a2)
      /-- Step 3: commute the right side and apply uniqueness of canonical codes. -/
      have t3 : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w'))
            (m + 1)) :=
        t2.eqSeqs_trans
          ((hComm (posPart w') (negPart w) (m + 1) _ _ hp'.1 hp.2).apply_nil rfl).mono_depth
      have final : RealizesEach _ H (e + 38) _
          (Formula.iffSeqs w.sign w'.sign ++ BitSeq.eqSeqs (magSeq w) (magSeq w') m) :=
        (hSU w w' m M e hBm hB'm hM hM' he he').apply (r := 2 * m + 4) (by omega)
          (length_signedUniqueLawAt_hyps w w' m)
          ((RealizesEach.cons hcan (RealizesEach.single hcan')).append t3)
      exact final
    case hf => poly_bdd⟩

/-- The generator of `repUniqueLawAt.pack`. -/
def repUniqueLawAt.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B B' : ℕ)
    (w : Interface V B) (w' : Interface V B') (P N P' N' : BitSeq V) (m : ℕ) :
    List (Derivation V) :=
  (repUniqueLawAt.pack τ κ).1 V B B' w w' P N P' N' m

/-- `repUniqueLawAt_derivable` with the generator named. -/
@[blueprint "uni:repuniquelawat-realized"
  (statement := /-- The statement `repUniqueLawAt\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem repUniqueLawAt_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (w : Interface V B) (w' : Interface V B')
      (P N P' N' : BitSeq V) (m M e : ℕ),
      B ≤ m → B' ≤ m → w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
      BitSeq.Bounded P (m + 1) M e → BitSeq.Bounded N (m + 1) M e → BitSeq.Bounded P' (m + 1) M e →
      BitSeq.Bounded N' (m + 1) M e →
        (repUniqueLawAt w w' P N P' N' m).Realized (repUniqueLawAt.gen τ κ V B B' w w' P N P' N' m)
          (e + 38) (c * ((m + 1) * (M + 1)) ^ c) :=
  (repUniqueLawAt.pack τ κ).2 hτ hκ

/-- The statement of the library, `repUniqueLawAt_derivable`, from the pack. -/
theorem repUniqueLawAt' : type_of% @TC0SubExp.ArithImpl.repUniqueLawAt_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := repUniqueLawAt_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' w w' P N P' N' m M e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact (hc w w' P N P' N' m M e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).derivable

/-- `repUniqueLaw_derivable` (`ArithImpl/AddLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the library's. -/
def repUniqueLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B' →
         BitSeq V → BitSeq V → BitSeq V → BitSeq V → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (w : Interface V B) (w' : Interface V B')
        (P N P' N' : BitSeq V) (M e : ℕ),
        w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e →
        BitSeq.Bounded P (max B B' + 1) M e → BitSeq.Bounded N (max B B' + 1) M e →
        BitSeq.Bounded P' (max B B' + 1) M e → BitSeq.Bounded N' (max B B' + 1) M e →
          (repUniqueLaw w w' P N P' N').Realized (ρ V B B' w w' P N P' N') (e + 38)
            (c * ((B + B' + 1) * (M + 1)) ^ c)} :=
  ⟨fun V _ B B' w w' P N P' N' => repUniqueLawAt.gen τ κ V B B' w w' P N P' N' (max B B'),
    fun hτ hκ => by
    obtain ⟨c, hc⟩ := repUniqueLawAt_realized hτ hκ
    refine ⟨c, fun {V B B'} _ w w' P N P' N' M e hM hM' he he' hP hN hP' hN' => ?_⟩
    have key := hc w w' P N P' N' (max B B') M e (le_max_left _ _) (le_max_right _ _) hM hM'
      he he' hP hN hP' hN'
    change RealizesEach _ {H | H ∈ (repUniqueLaw w w' P N P' N').hyps} _ _
      (Interface.eqSeqs w w')
    rw [interface_eqSeqs_eq]
    exact key.mono_bounds le_rfl
      (polyBound_mono (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) le_rfl)⟩

/-- The generator of `repUniqueLaw.pack`. -/
def repUniqueLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B B' : ℕ)
    (w : Interface V B) (w' : Interface V B') (P N P' N' : BitSeq V) :
    List (Derivation V) :=
  (repUniqueLaw.pack τ κ).1 V B B' w w' P N P' N'

/-- `repUniqueLaw_derivable` with the generator named. -/
@[blueprint "uni:repuniquelaw-realized"
  (statement := /-- The statement `repUniqueLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem repUniqueLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (w : Interface V B) (w' : Interface V B')
      (P N P' N' : BitSeq V) (M e : ℕ),
      w.size ≤ M → w'.size ≤ M → w.depth ≤ e → w'.depth ≤ e → BitSeq.Bounded P (max B B' + 1) M e →
      BitSeq.Bounded N (max B B' + 1) M e → BitSeq.Bounded P' (max B B' + 1) M e →
      BitSeq.Bounded N' (max B B' + 1) M e →
        (repUniqueLaw w w' P N P' N').Realized (repUniqueLaw.gen τ κ V B B' w w' P N P' N') (e + 38)
          (c * ((B + B' + 1) * (M + 1)) ^ c) :=
  (repUniqueLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `repUniqueLaw_derivable`, from the pack. -/
theorem repUniqueLaw' : type_of% @TC0SubExp.ArithImpl.repUniqueLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := repUniqueLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' w w' P N P' N' M e h1 h2 h3 h4 h5 h6 h7 h8
  exact (hc w w' P N P' N' M e h1 h2 h3 h4 h5 h6 h7 h8).derivable

end ArithImpl

end TC0SubExp
