import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.ProdLawsMulRes
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.SumLaws
import TC0SubExp.Uniform.Arith.ModLaws
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsRing
import TC0SubExp.Uniform.Arith.MulLawsSigned
import TC0SubExp.Uniform.Arith.MulLaws

/-!
# The derivations of `ArithImpl/ProdLawsMulRes.lean` named

The twin of `TC0SubExp/ArithImpl/ProdLawsMulRes.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the
statement with the generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming
(completed by hand where needed).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `resMul_concl_intro` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack
without a constant. The proof is the proof of the library after renaming (the generator is the
flat list over the two indices). -/
def resMul_concl_intro.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ → ℕ →
         (ℕ → ℕ → Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {q b K : ℕ} {X Y : BitSeq V} {a a' n d t : ℕ}
        {π₁ : ℕ → ℕ → Derivation V} [DecidableEq V]
        (_h : ∀ a₀ < q, ∀ s < q, Realizes (π₁ a₀ s) hyps d t
          ([resIs q X K a₀, resIs q Y n s] ⟹ [resIs q (umulB b K X Y) n (a₀ * s % q)])),
          RealizesEach (ρ V q b K X Y a a' n π₁) hyps d t (resMulLaw q b K X Y a a' n).concl} :=
  ⟨fun _ _ q _ _ _ _ _ _ _ π₁ => (List.range q).flatMap fun a₀ => (List.range q).map (π₁ a₀),
    fun h => realizesEach_flatMap _ fun a₀ ha₀ => realizesEach_map _ fun s hs =>
      h a₀ (List.mem_range.1 ha₀) s (List.mem_range.1 hs)⟩

/-- The generator of `resMul_concl_intro.pack`. -/
def resMul_concl_intro.gen (V : Type u) [DecidableEq V] (q b K : ℕ) (X Y : BitSeq V) (a a' n : ℕ)
    (π₁ : ℕ → ℕ → Derivation V) :
    List (Derivation V) :=
  (resMul_concl_intro.pack).1 V q b K X Y a a' n π₁

/-- `resMul_concl_intro` with the generator named. -/
@[blueprint "uni:resmul-concl-intro-realized"
  (statement := /-- The statement `resMul\_concl\_intro` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resMul_concl_intro_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {q b K : ℕ} {X Y : BitSeq V} {a a' n d t : ℕ}
      {π₁ : ℕ → ℕ → Derivation V} [DecidableEq V]
      (_h : ∀ a₀ < q, ∀ s < q, Realizes (π₁ a₀ s) hyps d t
          ([resIs q X K a₀, resIs q Y n s] ⟹ [resIs q (umulB b K X Y) n (a₀ * s % q)])),
        RealizesEach (resMul_concl_intro.gen V q b K X Y a a' n π₁) hyps d t
          (resMulLaw q b K X Y a a' n).concl :=
  (resMul_concl_intro.pack).2

/-- The statement of the library, `resMul_concl_intro`, from the pack. -/
theorem resMul_concl_intro' : type_of% @TC0SubExp.ArithImpl.resMul_concl_intro.{u} := by
  classical
  intro V hyps q b K X Y a a' n d t h
  choose! π₁' h' using fun u1 u2 u3 u4 => (h u1 u2 u3 u4).exists_realizes
  exact ((resMul_concl_intro_realizesEach) h').derivesEach

/-- `resMul_resStep_derivesEach` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def resMul_resStep.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q : ℕ) (X : BitSeq V)
        (i m M e r : ℕ),
        1 ≤ q → BitSeq.Bounded X (i + 1) M e → i + q ≤ m → r < q →
          RealizesEach (ρ V q X i r) hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs (resIs q X (i + 1) r)
              (mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r)))} :=
  ⟨_, fun hτ => by
    obtain ⟨c, hc⟩ := resStepLaw_realized hτ
    exact ⟨c, fun hyps q X i m M e r hq hX hm hr =>
      (RealizesEach.eqSeqs_bit (X := resIs q X (i + 1))
        (Y := fun r => mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r))
        ((hc q X i M e hq hX).apply_nil rfl) hr).mono_bounds le_rfl (polyBound_mono hm le_rfl)⟩⟩

/-- The generator of `resMul_resStep.pack`. -/
def resMul_resStep.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ) (X : BitSeq V) (i r : ℕ) :
    List (Derivation V) :=
  (resMul_resStep.pack τ).1 V q X i r

/-- `resMul_resStep_derivesEach` with the generator named. -/
@[blueprint "uni:resmul-resstep-realized"
  (statement := /-- The statement `resMul\_resStep\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem resMul_resStep_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q : ℕ) (X : BitSeq V)
      (i m M e r : ℕ),
      1 ≤ q → BitSeq.Bounded X (i + 1) M e → i + q ≤ m → r < q →
        RealizesEach (resMul_resStep.gen τ V q X i r) hyps (e + 10) (c * ((m + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs (resIs q X (i + 1) r)
            (mux (X i) (resIs q X i ((r + q - 2 ^ i % q) % q)) (resIs q X i r))) :=
  (resMul_resStep.pack τ).2 hτ

/-- The statement of the library, `resMul_resStep_derivesEach`, from the pack. -/
theorem resMul_resStep' : type_of% @TC0SubExp.ArithImpl.resMul_resStep_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := resMul_resStep_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps q X i m M e r h1 h2 h3 h4
  exact (hc hyps q X i m M e r h1 h2 h3 h4).derivesEach

/-- `resMul_resIsZero_decSeq` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def resMul_resIsZero_decSeq.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → Derivation V //
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q r : ℕ) (X : BitSeq V),
          Realizes (ρ V q r X) hyps 8 c (decSeq (r = 0) (resIs q X 0 r))} :=
  ⟨_, by
    obtain ⟨c, hc⟩ := modIsValLaw_realized
    refine ⟨2 * (2 + 2) + c * ((0 + 1) * (0 + 1)) ^ c, fun {V} _ hyps q r X => ?_⟩
    have h : Realizes _ hyps 8 (2 * (2 + 2) + c * ((0 + 1) * (0 + 1)) ^ c)
        (decSeq (0 % q = r) (resIs q X 0 r)) :=
      ((hc q r ([] : List (Formula V)) 0 0 0 (by simp)).apply (r := 2) (D := 8)
        (by omega) (by simp [modIsValLaw])
        (RealizesEach.cons
          ((Realizes.thr_zero []).mono_bounds (d' := 8) (s' := 2) (by simp) (by simp))
          (RealizesEach.single
            ((Realizes.thr_succ_nil 0).mono_bounds (d' := 8) (s' := 2) (by omega) le_rfl)))).head
    exact h.decSeq_congr (by
      rw [Nat.zero_mod]
      exact eq_comm)⟩

/-- The generator of `resMul_resIsZero_decSeq.pack`. -/
def resMul_resIsZero_decSeq.gen (V : Type u) [DecidableEq V] (q r : ℕ) (X : BitSeq V) :
    Derivation V :=
  (resMul_resIsZero_decSeq.pack).1 V q r X

/-- `resMul_resIsZero_decSeq` with the generator named. -/
@[blueprint "uni:resmul-resiszero-decseq-realized"
  (statement := /-- The statement `resMul\_resIsZero\_decSeq` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem resMul_resIsZero_decSeq_realizes :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q r : ℕ) (X : BitSeq V),
        Realizes (resMul_resIsZero_decSeq.gen V q r X) hyps 8 c (decSeq (r = 0) (resIs q X 0 r)) :=
  (resMul_resIsZero_decSeq.pack).2

/-- The statement of the library, `resMul_resIsZero_decSeq`, from the pack. -/
theorem resMul_resIsZero_decSeq' : type_of% @TC0SubExp.ArithImpl.resMul_resIsZero_decSeq.{u} := by
  classical
  obtain ⟨c, hc⟩ := resMul_resIsZero_decSeq_realizes
  refine ⟨c, ?_⟩
  intro V hyps q r X
  exact (hc hyps q r X).derives

/-- `resMul_rec_derivesEach` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def resMul_rec.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (b k : ℕ) (X Y : BitSeq V)
        (n m M e : ℕ),
        1 ≤ b → k + 1 ≤ 2 ^ b → n + k + 2 ^ b ≤ m → BitSeq.Bounded X (k + 1) M e →
        (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
          RealizesEach (ρ V b k X Y n) hyps (e + 39) (c * ((m + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (umulB b (k + 1) X Y) (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumConsLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ hyps b k X Y n m M e hb hk hm hX
      hY => RealizesEach.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      /-- The $k+1$ partial products are $(n+2b,2M+1,e+1)$-bounded. -/
      have hbd : ∀ Z ∈ scaleSeq (X k) k Y :: ppList k X Y,
          BitSeq.Bounded Z (n + 2 * b) (2 * M + 1) (e + 1) := fun Z hZ => by
        rcases List.mem_cons.1 hZ with rfl | hZ
        · exact umulZero_bounded_scaleSeq k (hX k (Nat.lt_succ_self k)) (fun i _ => hY i)
        · exact umulZero_bounded_ppList (hX.mono (Nat.le_succ k) le_rfl le_rfl)
            (fun i _ => hY i) Z hZ
      /-- The unsigned recurrence at the list of the first $k+1$ partial products
      (`ppList\_succ`). -/
      have fin : RealizesEach _ hyps (e + 39) _
          (BitSeq.eqSeqs (umulB b (k + 1) X Y)
            (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n) :=
        (((hUc b (scaleSeq (X k) k Y) (ppList k X Y) n (2 * M + 1) (e + 1) hb
          (by rw [length_ppList]; exact hk) hbd).of_le (d' := e + 39) (by omega)
          (polyBound_mono (n' := m) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl).of_eq
          (congrArg (fun L => BitSeq.eqSeqs (usumB b L)
            (uadd (usumB b (ppList k X Y)) (scaleSeq (X k) k Y)) n) (ppList_succ k X Y).symm)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resMul_rec.pack`. -/
def resMul_rec.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b k : ℕ)
    (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (resMul_rec.pack τ κ).1 V b k X Y n

/-- `resMul_rec_derivesEach` with the generator named. -/
@[blueprint "uni:resmul-rec-realized"
  (statement := /-- The statement `resMul\_rec\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem resMul_rec_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (b k : ℕ) (X Y : BitSeq V)
      (n m M e : ℕ),
      1 ≤ b → k + 1 ≤ 2 ^ b → n + k + 2 ^ b ≤ m → BitSeq.Bounded X (k + 1) M e →
      (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        RealizesEach (resMul_rec.gen τ κ V b k X Y n) hyps (e + 39) (c * ((m + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (umulB b (k + 1) X Y) (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n) :=
  (resMul_rec.pack τ κ).2 hτ hκ

/-- The statement of the library, `resMul_rec_derivesEach`, from the pack. -/
theorem resMul_rec' : type_of% @TC0SubExp.ArithImpl.resMul_rec_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := resMul_rec_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b k X Y n m M e h1 h2 h3 h4 h5
  exact (hc hyps b k X Y n m M e h1 h2 h3 h4 h5).derivesEach

/-- `resMulBase_derives` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def resMulBase.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ → ℕ → Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q b : ℕ) (X Y : BitSeq V)
        (n m M e a₀ s : ℕ),
        1 ≤ q → n + 2 ^ b + q ≤ m → (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
          Realizes (ρ V q b X Y n a₀ s) hyps (e + 46) (c * ((m + 1) * (M + 1)) ^ c)
            ([resIs q X 0 a₀, resIs q Y n s] ⟹ [resIs q (umulB b 0 X Y) n (a₀ * s % q)])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cZ, hZ⟩ := resMul_resIsZero_decSeq_realizes
    obtain ⟨cN, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨cH, hH⟩ := resHighLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ hyps q b X Y n m M e a₀ s hq hm
      hY => Realizes.mono_bounds ?core le_rfl (hc m M)⟩
    case core =>
      /-- Bounds: the empty product is $(n,\mathrm{resMulSize}(m,M),e+12)$-bounded; the three
      residue indicators of the sequent. -/
      have hq0 : 0 < q := hq
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hnm : n ≤ m := by omega
      have hqm : q ≤ m := by omega
      have hX0 : BitSeq.Bounded X 0 M e := fun k hk => absurd hk (Nat.not_lt_zero k)
      have bP : BitSeq.Bounded (umulB b 0 X Y) n (resMulSize m M) (e + 12) :=
        resMul_bounded_umulB hX0 hY hnm (by omega)
      have bRX : (resIs q X 0 a₀).size ≤ indResIsSize m M ∧ (resIs q X 0 a₀).depth ≤ e + 4 :=
        size_depth_resIs_le hq0 hX0 (Nat.zero_le m) hqm a₀
      have bRY : (resIs q Y n s).size ≤ indResIsSize m M ∧ (resIs q Y n s).depth ≤ e + 4 :=
        size_depth_resIs_le hq0 (fun i _ => hY i) hnm hqm s
      have bRP : ∀ r, (resIs q (umulB b 0 X Y) n r).size ≤ indResIsSize m (resMulSize m M) ∧
          (resIs q (umulB b 0 X Y) n r).depth ≤ e + 16 := fun r =>
        size_depth_resIs_le hq0 bP hnm hqm r
      /-- The empty sum is zero. -/
      have hz : RealizesEach _ hyps (e + 46) _ (BitSeq.zeroSeqs (umulB b 0 X Y) 0 n) :=
        ((hNil V b n).of_le (d' := e + 46) (by omega)
          (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (show n + 1 ≤ m + 1 by omega) _))).apply_nil rfl
      /-- Its residue is the residue of its empty prefix, which is $0$. -/
      have hhigh : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (resIs q (umulB b 0 X Y) n) (resIs q (umulB b 0 X Y) 0) q) :=
        ((hH q (umulB b 0 X Y) 0 n (resMulSize m M) (e + 12) hq (Nat.zero_le n) bP).of_le
          (d' := e + 46) (by omega) (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m)
          le_rfl (resMul_length_resHighLaw_hyps q _ 0 hnm) hz
      have hP0 : Realizes _ hyps (e + 46) _ ([] ⟹ [resIs q (umulB b 0 X Y) n 0]) :=
        (((hZ hyps q 0 (umulB b 0 X Y)).mono_bounds (by omega) le_rfl).of_decSeq_pos
          rfl).cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := [resIs q (umulB b 0 X Y) n 0]) (hhigh.eqSeqs_bit hq0).iff_mpr
      /-- Two cases: for $a_0=0$ the succedent is derivable; for $a_0\ne0$ the first formula of
      the antecedent is refuted. Weakenings. -/
      have fin := Realizes.count_dichotomy (a₀ = 0)
        (fun h => (hP0.weaken_le (Γ' := [resIs q X 0 a₀, resIs q Y n s])
            (Δ' := [resIs q (umulB b 0 X Y) n 0]) (List.nil_subset _) (List.Subset.refl _)
            (by
              have h3 := bRP 0
              seq_arith)
            (L := 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1)
            (by
              have h3 := bRP 0
              seq_arith)).of_eq
          (by
            subst h
            simp only [Nat.zero_mul, Nat.zero_mod]))
        (fun h => (((hZ hyps q a₀ X).mono_bounds (by omega) le_rfl).of_decSeq_neg h).weaken_le
          (Γ' := [resIs q X 0 a₀, resIs q Y n s])
          (Δ' := [resIs q (umulB b 0 X Y) n (a₀ * s % q)]) (by simp) (List.nil_subset _)
          (by
            have h3 := bRP (a₀ * s % q)
            seq_arith)
          (L := 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1)
          (by
            have h3 := bRP (a₀ * s % q)
            seq_arith))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resMulBase.pack`. -/
def resMulBase.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (q b : ℕ)
    (X Y : BitSeq V) (n a₀ s : ℕ) :
    Derivation V :=
  (resMulBase.pack τ κ).1 V q b X Y n a₀ s

/-- `resMulBase_derives` with the generator named. -/
@[blueprint "uni:resmulbase-realized"
  (statement := /-- The statement `resMulBase\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resMulBase_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (q b : ℕ) (X Y : BitSeq V)
      (n m M e a₀ s : ℕ),
      1 ≤ q → n + 2 ^ b + q ≤ m → (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        Realizes (resMulBase.gen τ κ V q b X Y n a₀ s) hyps (e + 46) (c * ((m + 1) * (M + 1)) ^ c)
          ([resIs q X 0 a₀, resIs q Y n s] ⟹ [resIs q (umulB b 0 X Y) n (a₀ * s % q)]) :=
  (resMulBase.pack τ κ).2 hτ hκ

/-- The statement of the library, `resMulBase_derives`, from the pack. -/
theorem resMulBase' : type_of% @TC0SubExp.ArithImpl.resMulBase_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := resMulBase_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps q b X Y n m M e a₀ s h1 h2 h3
  exact (hc hyps q b X Y n m M e a₀ s h1 h2 h3).derives

/-- `resMulFalse_derives` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def resMulFalse.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ → ℕ →
         Derivation V → Derivation V → Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
        (q b k : ℕ) (X Y : BitSeq V) (n m M e t a₁ s : ℕ),
        1 ≤ q → 1 ≤ b → k + 1 ≤ 2 ^ b → n + (k + 1) + 2 ^ b + q ≤ m → BitSeq.Bounded X (k + 1) M e →
        (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → a₁ < q →
        Realizes π₁ hyps (e + 46) t ([X k] ⟹ []) →
        Realizes π₂ hyps (e + 46) t
          ([resIs q X k a₁, resIs q Y n s] ⟹ [resIs q (umulB b k X Y) n (a₁ * s % q)]) →
          Realizes (ρ V q b k X Y n a₁ s π₁ π₂) hyps (e + 46) (c * ((m + 1) * (M + t + 1)) ^ c)
            ([resIs q X (k + 1) a₁, resIs q Y n s] ⟹
              [resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)])
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hRec⟩ := resMul_rec_realizesEach hτ hκ
    obtain ⟨c₂, hZe⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₃, hSt⟩ := resMul_resStep_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ hyps q b k X Y n m M e t a₁ s hq
      hb hk hm hX' hY' ha₁ hx' hline' => ?main⟩
    case main =>
      /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation:
      $P_k=\mathrm{umul}_{b,k}(X,Y)$ and $T=X_k\cdot2^k\cdot Y$; both are
      $(n,\mathrm{resMulSize}(m,M_1),e+12)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine Realizes.mono_bounds ?core le_rfl (hc m M₁)
      have hq0 : 0 < q := hq
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hnm : n ≤ m := by omega
      have hqm : q ≤ m := by omega
      have hX : BitSeq.Bounded X (k + 1) M₁ e := hX'.mono_bdd
      have hY : ∀ i, (Y i).size ≤ M₁ ∧ (Y i).depth ≤ e := fun i => bdd_mono (hY' i)
      have hx := hx'.mono_bounds le_rfl (show t ≤ M₁ by omega)
      have hline := hline'.mono_bounds le_rfl (show t ≤ M₁ by omega)
      have hXk := hX k (Nat.lt_succ_self k)
      have hX₀ : BitSeq.Bounded X k M₁ e := hX.mono (Nat.le_succ k) le_rfl le_rfl
      have bP : BitSeq.Bounded (umulB b k X Y) n (resMulSize m M₁) (e + 12) :=
        resMul_bounded_umulB hX₀ hY hnm (by omega)
      have bP' : BitSeq.Bounded (umulB b (k + 1) X Y) n (resMulSize m M₁) (e + 12) :=
        resMul_bounded_umulB hX hY hnm (by omega)
      have bT : BitSeq.Bounded (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) :=
        resMul_bounded_scaleSeq m k hXk hY n
      have bRX : ∀ r, (resIs q X k r).size ≤ indResIsSize m M₁ ∧
          (resIs q X k r).depth ≤ e + 4 := fun r =>
        size_depth_resIs_le hq0 hX₀ (by omega) hqm r
      have bRX' : (resIs q X (k + 1) a₁).size ≤ indResIsSize m M₁ ∧
          (resIs q X (k + 1) a₁).depth ≤ e + 4 :=
        size_depth_resIs_le hq0 hX (by omega) hqm a₁
      have bRY : (resIs q Y n s).size ≤ indResIsSize m M₁ ∧ (resIs q Y n s).depth ≤ e + 4 :=
        size_depth_resIs_le hq0 (fun i _ => hY i) hnm hqm s
      have bRP : (resIs q (umulB b k X Y) n (a₁ * s % q)).size ≤
          indResIsSize m (resMulSize m M₁) ∧
          (resIs q (umulB b k X Y) n (a₁ * s % q)).depth ≤ e + 16 :=
        size_depth_resIs_le hq0 bP hnm hqm _
      have bRP' : (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)).size ≤
          indResIsSize m (resMulSize m M₁) ∧
          (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)).depth ≤ e + 16 :=
        size_depth_resIs_le hq0 bP' hnm hqm _
      /-- The partial product $T$ is zero: its selector $X_k$ is false. -/
      have hTz : RealizesEach _ hyps (e + 46) _ (BitSeq.zeroSeqs (scaleSeq (X k) k Y) 0 n) :=
        RealizesEach.zeroSeqs fun i _ hi => umulZeroLeft_scale_realizes hτ (X k) k Y hXk
          (fun j (_ : j < n) => hY j) hi (by omega) hx
      /-- The zero law of addition at operands of depth $e+12$: $P_k+T\equiv_nP_k$. -/
      have hzero : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) (umulB b k X Y) n) :=
        (((hZe (umulB b k X Y) (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) bP bT).of_le
          (d' := e + 46) (by omega) (polyBound_mono (n' := m) hnm le_rfl)).apply (r := m) le_rfl
          (length_uaddZeroLaw_hyps _ _ hnm) hTz).left
      /-- The recurrence: $P_{k+1}\equiv_nP_k+T\equiv_nP_k$; congruence of the residues. -/
      have hrec := (hRec hyps b k X Y n m M₁ e hb hk (by omega) hX hY).mono_depth (d' := e + 46)
      have hcg := RealizesEach.resIs_congr (m := m) hq0 (a₁ * s % q) (hrec.eqSeqs_trans hzero)
        bP' bP hnm hqm (by omega)
      /-- The prefix recurrence of $X$ at $k$, and the step law. -/
      have hst := (hSt hyps q X k m M₁ e a₁ hq hX (by omega) ha₁).mono_depth (d' := e + 46)
      have fin :=
        (Law.realizes_step_of_abstract (hτ _) _ resMulFalseLaw_valid (k := 5) (by decide) _
        (resMulFalseLaw_subst (X k) (resIs q X (k + 1) a₁)
          (resIs q X k ((a₁ + q - 2 ^ k % q) % q)) (resIs q X k a₁) (resIs q Y n s)
          (resIs q (umulB b k X Y) n (a₁ * s % q)) (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)))
        (resMulFalse_atoms hXk bRX' (bRX _) (bRX _) bRY bRP bRP') (by omega)
        (((RealizesEach.single hx).append hst).append
          (RealizesEach.cons hline (RealizesEach.single hcg.iff_mpr)))).head
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resMulFalse.pack`. -/
def resMulFalse.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (q b k : ℕ)
    (X Y : BitSeq V) (n a₁ s : ℕ) (π₁ π₂ : Derivation V) :
    Derivation V :=
  (resMulFalse.pack τ κ).1 V q b k X Y n a₁ s π₁ π₂

/-- `resMulFalse_derives` with the generator named. -/
@[blueprint "uni:resmulfalse-realized"
  (statement := /-- The statement `resMulFalse\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resMulFalse_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
      (q b k : ℕ) (X Y : BitSeq V) (n m M e t a₁ s : ℕ),
      1 ≤ q → 1 ≤ b → k + 1 ≤ 2 ^ b → n + (k + 1) + 2 ^ b + q ≤ m → BitSeq.Bounded X (k + 1) M e →
      (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → a₁ < q → Realizes π₁ hyps (e + 46) t ([X k] ⟹ []) →
      Realizes π₂ hyps (e + 46) t
        ([resIs q X k a₁, resIs q Y n s] ⟹ [resIs q (umulB b k X Y) n (a₁ * s % q)]) →
        Realizes (resMulFalse.gen τ κ V q b k X Y n a₁ s π₁ π₂) hyps (e + 46)
          (c * ((m + 1) * (M + t + 1)) ^ c)
          ([resIs q X (k + 1) a₁, resIs q Y n s] ⟹
            [resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)]) :=
  (resMulFalse.pack τ κ).2 hτ hκ

/-- The statement of the library, `resMulFalse_derives`, from the pack. -/
theorem resMulFalse' : type_of% @TC0SubExp.ArithImpl.resMulFalse_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := resMulFalse_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps q b k X Y n m M e t a₁ s h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨_, h8'⟩ := h8.exists_realizes
  obtain ⟨_, h9'⟩ := h9.exists_realizes
  exact (hc hyps q b k X Y n m M e t a₁ s h1 h2 h3 h4 h5 h6 h7 h8' h9').derives

/-- `resMulScale_derives` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def resMulScale.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → Formula V → BitSeq V → ℕ → ℕ → ℕ →
         Derivation V → List (Derivation V) → Derivation V //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (q k : ℕ) (x : Formula V) (Y : BitSeq V) (a' n m M e t s : ℕ),
        1 ≤ q → k + a' ≤ n → n + q ≤ m → x.size ≤ M ∧ x.depth ≤ e →
        (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → s < q → Realizes π₁ hyps (e + 46) t ([] ⟹ [x]) →
        RealizesEach π₂ hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
          Realizes (ρ V q k x Y a' n s π₁ π₂) hyps (e + 46) (c * ((m + 1) * (M + t + 1)) ^ c)
            ([resIs q Y n s] ⟹ [resIs q (scaleSeq x k Y) n (2 ^ k * s % q)])} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, hSh⟩ := resShiftLaw_realized hτ
    obtain ⟨c₂, hH⟩ := resHighLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ hyps q k x Y a' n m M e t s
      hq hka hm hx₀ hY' hs hx' hYz' => ?main⟩
    case main =>
      /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation: $T=x\cdot2^k\cdot Y$,
      $(N,2M_1+1,e+1)$-bounded for every $N$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine Realizes.mono_bounds ?core le_rfl (hc m M₁)
      have hq0 : 0 < q := hq
      have hnm : n ≤ m := by omega
      have hkn : k + (n - k) = n := by omega
      have hxb : x.size ≤ M₁ ∧ x.depth ≤ e := bdd_mono hx₀
      have hY : ∀ i, (Y i).size ≤ M₁ ∧ (Y i).depth ≤ e := fun i => bdd_mono (hY' i)
      have hx := hx'.mono_bounds le_rfl (show t ≤ M₁ by omega)
      have hYz := hYz'.mono_bounds le_rfl (show t ≤ M₁ by omega)
      have bT : ∀ N, BitSeq.Bounded (scaleSeq x k Y) N (2 * M₁ + 1) (e + 1) := fun N =>
        umulZero_bounded_scaleSeq k hxb (fun i _ => hY i)
      have bY : ∀ N, BitSeq.Bounded Y N (2 * M₁ + 1) (e + 1) := fun N i _ => bdd_mono (hY i)
      /-- Below the shift the bits of $T$ are the formula $\bot$. -/
      have hz : RealizesEach _ hyps (e + 46) 2 (BitSeq.zeroSeqs (scaleSeq x k Y) 0 k) :=
        RealizesEach.zeroSeqs fun i _ hi =>
          (Realizes.bot_nil.mono_depth (d' := e + 46)).zero_congr (scaleSeq_of_lt x Y hi).symm
      /-- From the shift on: $T_{k+i}=x\wedge Y_i\Leftrightarrow Y_i$, because $x$ is true. -/
      have heq : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (BitSeq.shift k (scaleSeq x k Y)) Y (n - k)) :=
        RealizesEach.eqSeqs fun i _ =>
          (Law.realizes_step_of_abstract (hτ _) _ resMulAndLaw_valid (k := 3) (by decide) _
            (resMulAndLaw_subst x (Y i)) (umulZero_bit_atoms hxb (hY i)) (by omega)
            (RealizesEach.single hx)).of_eq
            (by
              rw [resMul_shift_scaleSeq]
              rfl)
      /-- The residue of a shifted number, on $n-k$ bits of $Y$ (operands of depth $e+1$). -/
      have hsh := ((hSh q Y (scaleSeq x k Y) k (n - k) (2 * M₁ + 1) (e + 1) hq (bY _)
        (bT _)).of_le (d' := e + 46) (by omega)
        (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := 2 * m) le_rfl
        (resMul_length_resShiftLaw_hyps q Y (scaleSeq x k Y) (by omega)) (hz.append heq)
      have hshs : Realizes _ hyps (e + 46) _
          ([resIs q Y (n - k) s] ⟹ [resIs q (scaleSeq x k Y) n (2 ^ k * s % q)]) :=
        (hsh.getElem_drop (k := s) (P := [resIs q Y (n - k) s] ⟹
          [resIs q (scaleSeq x k Y) (k + (n - k)) (2 ^ k * s % q)])
          (by simp [resShiftLaw, hs])).of_eq (by rw [hkn])
      /-- The bits $n-k\le i<n$ of $Y$ are false: its residues on $n$ and on $n-k$ bits
      agree. -/
      have hhi : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (resIs q Y n) (resIs q Y (n - k)) q) :=
        ((hH q Y (n - k) n M₁ e hq (Nat.sub_le n k) (fun i _ => hY i)).of_le (d' := e + 46)
          (by omega) (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m) le_rfl
          (resMul_length_resHighLaw_hyps q Y (n - k) hnm) (hYz.zeroSeqs_mono (by omega) le_rfl)
      have fin := (hhi.eqSeqs_bit hs).iff_mp.cut_append_le (Γ₁ := [resIs q Y n s]) (Δ₁ := [])
        (Γ₂ := []) (Δ₂ := [resIs q (scaleSeq x k Y) n (2 ^ k * s % q)]) hshs
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resMulScale.pack`. -/
def resMulScale.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q k : ℕ) (x : Formula V)
    (Y : BitSeq V) (a' n s : ℕ) (π₁ : Derivation V) (π₂ : List (Derivation V)) :
    Derivation V :=
  (resMulScale.pack τ).1 V q k x Y a' n s π₁ π₂

/-- `resMulScale_derives` with the generator named. -/
@[blueprint "uni:resmulscale-realized"
  (statement := /-- The statement `resMulScale\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resMulScale_realizes {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (q k : ℕ) (x : Formula V) (Y : BitSeq V) (a' n m M e t s : ℕ),
      1 ≤ q → k + a' ≤ n → n + q ≤ m → x.size ≤ M ∧ x.depth ≤ e →
      (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → s < q → Realizes π₁ hyps (e + 46) t ([] ⟹ [x]) →
      RealizesEach π₂ hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
        Realizes (resMulScale.gen τ V q k x Y a' n s π₁ π₂) hyps (e + 46)
          (c * ((m + 1) * (M + t + 1)) ^ c)
          ([resIs q Y n s] ⟹ [resIs q (scaleSeq x k Y) n (2 ^ k * s % q)]) :=
  (resMulScale.pack τ).2 hτ

/-- The statement of the library, `resMulScale_derives`, from the pack. -/
theorem resMulScale' : type_of% @TC0SubExp.ArithImpl.resMulScale_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := resMulScale_realizes hτ
  refine ⟨c, ?_⟩
  intro V hyps q k x Y a' n m M e t s h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨_, h7'⟩ := h7.exists_realizes
  obtain ⟨_, h8'⟩ := h8.exists_realizesEach
  exact (hc hyps q k x Y a' n m M e t s h1 h2 h3 h4 h5 h6 h7' h8').derives

/-- `resMulCarry_derives` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. The generator also
takes the data `a'` of the zero range. -/
def resMulCarry.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ →
         List (Derivation V) → Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
        (b k : ℕ) (X Y : BitSeq V) (a' n m M e t : ℕ),
        1 ≤ b → k + 1 ≤ 2 ^ b → k + a' + 1 ≤ n → n + (k + 1) + 2 ^ b ≤ m →
        BitSeq.Bounded X (k + 1) M e → (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        RealizesEach π₁ hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
          Realizes (ρ V b k X Y a' n π₁) hyps (e + 46) (c * ((m + 1) * (M + t + 1)) ^ c)
            ([carry (umulB b k X Y) (scaleSeq (X k) k Y) n] ⟹ [])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUH⟩ := umulHighLaw_realized hτ hκ
    obtain ⟨c₂, hHi⟩ := uaddHighLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps b k X Y a' n m M e t hb hk
      hka hm hX' hY' hYz' => ?main⟩
    case main =>
      /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation:
      $P_k=\mathrm{umul}_{b,k}(X,Y)$ and $T=X_k\cdot2^k\cdot Y$; both are
      $(n,\mathrm{resMulSize}(m,M_1),e+12)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine Realizes.mono_bounds ?core le_rfl (hc m M₁)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hnm : n ≤ m := by omega
      have hX : BitSeq.Bounded X (k + 1) M₁ e := hX'.mono_bdd
      have hY : ∀ i, (Y i).size ≤ M₁ ∧ (Y i).depth ≤ e := fun i => bdd_mono (hY' i)
      have hYz := hYz'.mono_bounds le_rfl (show t ≤ M₁ by omega)
      have hXk := hX k (Nat.lt_succ_self k)
      have hX₀ : BitSeq.Bounded X k M₁ e := hX.mono (Nat.le_succ k) le_rfl le_rfl
      have bP : BitSeq.Bounded (umulB b k X Y) n (resMulSize m M₁) (e + 12) :=
        resMul_bounded_umulB hX₀ hY hnm (by omega)
      have bT : BitSeq.Bounded (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) :=
        resMul_bounded_scaleSeq m k hXk hY n
      /-- The partial sum $P_k$ has no bits from $k+a'$ on (the exact width of the product). -/
      have hPhi : RealizesEach _ hyps (e + 46) _ (BitSeq.zeroSeqs (umulB b k X Y) (k + a') n) :=
        ((hUH b k X Y a' n M₁ e hb (by omega) hX₀ (fun i _ => hY i)).of_le (d' := e + 46)
          (by omega) (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m) le_rfl
          (resMul_length_umulHighLaw_hyps b k X Y a' hnm) hYz
      /-- Neither has the partial product $T$: its bit at $i\ge k+a'$ is $X_k\wedge Y_{i-k}$
      with $a'\le i-k<n$. -/
      have hThi : RealizesEach _ hyps (e + 46) _
          (BitSeq.zeroSeqs (scaleSeq (X k) k Y) (k + a') n) :=
        RealizesEach.zeroSeqs fun i hi hin => umulZeroRight_scale_realizes hτ (X k) k Y hXk
          (fun j (_ : j < n) => hY j) hin (by omega)
          (fun _ => hYz.zeroSeqs_bit (i := i - k) (by omega) (by omega))
      /-- The high bits of a sum with $W=n-1$ (operands of depth $e+12$): no carry into
      position $n$. -/
      have hhigh := ((hHi (umulB b k X Y) (scaleSeq (X k) k Y) (n - 1) n (resMulSize m M₁)
        (e + 12) bP bT).of_le (d' := e + 46) (by omega)
        (polyBound_mono (n' := m) hnm le_rfl)).apply (r := 2 * m) le_rfl
        (length_uaddHighLaw_hyps _ _ _ hnm)
        ((hPhi.zeroSeqs_mono (by omega) le_rfl).append (hThi.zeroSeqs_mono (by omega) le_rfl))
      have fin := hhigh.right.zeroSeqs_bit (i := n) (by omega) (Nat.lt_succ_self n)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resMulCarry.pack`. -/
def resMulCarry.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b k : ℕ)
    (X Y : BitSeq V) (a' n : ℕ) (π₁ : List (Derivation V)) :
    Derivation V :=
  (resMulCarry.pack τ κ).1 V b k X Y a' n π₁

/-- `resMulCarry_derives` with the generator named. -/
@[blueprint "uni:resmulcarry-realized"
  (statement := /-- The statement `resMulCarry\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resMulCarry_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (b k : ℕ) (X Y : BitSeq V) (a' n m M e t : ℕ),
      1 ≤ b → k + 1 ≤ 2 ^ b → k + a' + 1 ≤ n → n + (k + 1) + 2 ^ b ≤ m →
      BitSeq.Bounded X (k + 1) M e → (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      RealizesEach π₁ hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
        Realizes (resMulCarry.gen τ κ V b k X Y a' n π₁) hyps (e + 46)
          (c * ((m + 1) * (M + t + 1)) ^ c) ([carry (umulB b k X Y) (scaleSeq (X k) k Y) n] ⟹ []) :=
  (resMulCarry.pack τ κ).2 hτ hκ

/-- The statement of the library, `resMulCarry_derives`, from the pack. -/
theorem resMulCarry' : type_of% @TC0SubExp.ArithImpl.resMulCarry_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := resMulCarry_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b k X Y a' n m M e t h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, h7'⟩ := h7.exists_realizesEach
  exact (hc hyps b k X Y a' n m M e t h1 h2 h3 h4 h5 h6 h7').derives

/-- `resMulTrue_derives` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. The generator also takes
the data `a'` of the zero range. -/
def resMulTrue.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ → ℕ → ℕ →
         Derivation V → List (Derivation V) → Derivation V → Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} {π₂ : List (Derivation V)} {π₃ : Derivation V}
        [DecidableEq V] (hyps : Set (Sequent V)) (q b k : ℕ) (X Y : BitSeq V)
        (a' n m M e t a₁ s : ℕ),
        1 ≤ q → 1 ≤ b → k + 1 ≤ 2 ^ b → k + a' + 2 ≤ n → n + (k + 1) + 2 ^ b + q ≤ m →
        BitSeq.Bounded X (k + 1) M e → (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → a₁ < q → s < q →
        Realizes π₁ hyps (e + 46) t ([] ⟹ [X k]) →
        RealizesEach π₂ hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
        Realizes π₃ hyps (e + 46) t
          ([resIs q X k ((a₁ + q - 2 ^ k % q) % q), resIs q Y n s] ⟹
            [resIs q (umulB b k X Y) n ((a₁ + q - 2 ^ k % q) % q * s % q)]) →
          Realizes (ρ V q b k X Y a' n a₁ s π₁ π₂ π₃) hyps (e + 46)
            (c * ((m + 1) * (M + t + 1)) ^ c)
            ([resIs q X (k + 1) a₁, resIs q Y n s] ⟹
              [resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)])
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hRec⟩ := resMul_rec_realizesEach hτ hκ
    obtain ⟨c₂, hSt⟩ := resMul_resStep_realizesEach hτ
    obtain ⟨c₃, hSc⟩ := resMulScale_realizes hτ
    obtain ⟨c₄, hCa⟩ := resMulCarry_realizes hτ hκ
    obtain ⟨c₅, hAdd⟩ := resAddLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ _ hyps q b k X Y a' n m M e t
      a₁ s hq hb hk hka hm hX' hY' ha₁ hs hx' hYz' hline' => ?main⟩
    case main =>
      /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation:
      $P_k=\mathrm{umul}_{b,k}(X,Y)$ and $T=X_k\cdot2^k\cdot Y$, both
      $(n,\mathrm{resMulSize}(m,M_1),e+12)$-bounded; the sum $P_k+T$ and $P_{k+1}$ are
      $(n,\mathrm{uaddSize}(m,\mathrm{resMulSize}(m,M_1)),e+19)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine Realizes.mono_bounds ?core le_rfl (hc m M₁)
      have hq0 : 0 < q := hq
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hnm : n ≤ m := by omega
      have hqm : q ≤ m := by omega
      have hX : BitSeq.Bounded X (k + 1) M₁ e := hX'.mono_bdd
      have hY : ∀ i, (Y i).size ≤ M₁ ∧ (Y i).depth ≤ e := fun i => bdd_mono (hY' i)
      have hx := hx'.mono_bounds le_rfl (show t ≤ M₁ by omega)
      have hYz := hYz'.mono_bounds le_rfl (show t ≤ M₁ by omega)
      have hline := hline'.mono_bounds le_rfl (show t ≤ M₁ by omega)
      have hXk := hX k (Nat.lt_succ_self k)
      have hX₀ : BitSeq.Bounded X k M₁ e := hX.mono (Nat.le_succ k) le_rfl le_rfl
      have bP : BitSeq.Bounded (umulB b k X Y) n (resMulSize m M₁) (e + 12) :=
        resMul_bounded_umulB hX₀ hY hnm (by omega)
      have bP' : BitSeq.Bounded (umulB b (k + 1) X Y) n (resMulSize m M₁) (e + 12) :=
        resMul_bounded_umulB hX hY hnm (by omega)
      have bT : BitSeq.Bounded (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12) :=
        resMul_bounded_scaleSeq m k hXk hY n
      have bU : BitSeq.Bounded (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n
          (uaddSize m (resMulSize m M₁)) (e + 19) :=
        (bounded_uadd_common bP bT).mono le_rfl (umulAdd_uaddSize_mono hnm le_rfl) (by omega)
      have bP'U : BitSeq.Bounded (umulB b (k + 1) X Y) n (uaddSize m (resMulSize m M₁))
          (e + 19) :=
        bP'.mono le_rfl (Nat.le_add_right _ _) (by omega)
      have bRX : ∀ r, (resIs q X k r).size ≤ indResIsSize m M₁ ∧
          (resIs q X k r).depth ≤ e + 4 := fun r =>
        size_depth_resIs_le hq0 hX₀ (by omega) hqm r
      have bRX' : (resIs q X (k + 1) a₁).size ≤ indResIsSize m M₁ ∧
          (resIs q X (k + 1) a₁).depth ≤ e + 4 :=
        size_depth_resIs_le hq0 hX (by omega) hqm a₁
      have bRY : (resIs q Y n s).size ≤ indResIsSize m M₁ ∧ (resIs q Y n s).depth ≤ e + 4 :=
        size_depth_resIs_le hq0 (fun i _ => hY i) hnm hqm s
      have bRP : ∀ r, (resIs q (umulB b k X Y) n r).size ≤ indResIsSize m (resMulSize m M₁) ∧
          (resIs q (umulB b k X Y) n r).depth ≤ e + 16 := fun r =>
        size_depth_resIs_le hq0 bP hnm hqm r
      have bRP' : (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)).size ≤
          indResIsSize m (resMulSize m M₁) ∧
          (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)).depth ≤ e + 16 :=
        size_depth_resIs_le hq0 bP' hnm hqm _
      have bRT : (resIs q (scaleSeq (X k) k Y) n (2 ^ k * s % q)).size ≤
          indResIsSize m (resMulSize m M₁) ∧
          (resIs q (scaleSeq (X k) k Y) n (2 ^ k * s % q)).depth ≤ e + 16 :=
        size_depth_resIs_le hq0 bT hnm hqm _
      have bRU : (resIs q (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n (a₁ * s % q)).size ≤
          indResIsSize m (uaddSize m (resMulSize m M₁)) ∧
          (resIs q (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n (a₁ * s % q)).depth ≤
            e + 23 :=
        size_depth_resIs_le hq0 bU hnm hqm _
      have bC : (carry (umulB b k X Y) (scaleSeq (X k) k Y) n).size ≤
          carrySize m (resMulSize m M₁) ∧
          (carry (umulB b k X Y) (scaleSeq (X k) k Y) n).depth ≤ e + 15 :=
        bdd_mono (size_depth_carry_le bP bT le_rfl) (carrySize_mono_left hnm _)
      /-- The prefix recurrence of $X$ at $k$. -/
      have hst := (hSt hyps q X k m M₁ e a₁ hq hX (by omega) ha₁).mono_depth (d' := e + 46)
      /-- The residue of the partial product: $([Y]^n_q=s)\Rightarrow([T]^n_q=2^ks\bmod q)$. -/
      have hsc := hSc hyps q k (X k) Y a' n m M₁ e M₁ s hq (by omega) (by omega) hXk hY hs hx
        hYz
      /-- No carry out of $P_k+T$. -/
      have hca := hCa hyps b k X Y a' n m M₁ e M₁ hb hk (by omega) (by omega) hX hY hYz
      /-- Additivity of the residues at $(P_k,T)$ (operands of depth $e+12$), first sequent, at
      the residues $a_0s\bmod q$ and $2^ks\bmod q$. -/
      have hadd := ((((hAdd q (umulB b k X Y) (scaleSeq (X k) k Y) n (resMulSize m M₁) (e + 12)
        hq bP bT).of_le (d' := e + 46) (by omega)
        (polyBound_mono (n' := m) (by omega) le_rfl)).apply_nil (hyps := hyps) rfl).realizes_lookup
        (resMul_mem_resAdd_concl (umulB b k X Y) (scaleSeq (X k) k Y) n
          (Nat.mod_lt ((a₁ + q - 2 ^ k % q) % q * s) hq0) (Nat.mod_lt (2 ^ k * s) hq0)))
      /-- The recurrence $P_{k+1}\equiv_nP_k+T$ and congruence of the residues. -/
      have hrec := (hRec hyps b k X Y n m M₁ e hb hk (by omega) hX hY).mono_depth
        (d' := e + 46)
      have hcg := RealizesEach.resIs_congr (m := m) hq0 (a₁ * s % q) hrec bP'U bU hnm hqm
        (by omega)
      /-- The step law; the residues fit: $a_0s+2^ks\equiv a_1s$ modulo $q$. -/
      have fin := (Law.realizes_step_of_abstract (hτ _) _ resMulTrueLaw_valid (k := 5)
        (by decide) _
        (resMulTrueLaw_subst (X k) (resIs q X (k + 1) a₁)
          (resIs q X k ((a₁ + q - 2 ^ k % q) % q)) (resIs q X k a₁) (resIs q Y n s)
          (resIs q (umulB b k X Y) n ((a₁ + q - 2 ^ k % q) % q * s % q))
          (resIs q (scaleSeq (X k) k Y) n (2 ^ k * s % q))
          (carry (umulB b k X Y) (scaleSeq (X k) k Y) n)
          (resIs q (uadd (umulB b k X Y) (scaleSeq (X k) k Y)) n (a₁ * s % q))
          (resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)))
        (resMulTrue_atoms hXk bRX' (bRX _) (bRX _) bRY (bRP _) bRT bC bRU bRP') (by omega)
        (((RealizesEach.single hx).append hst).append
          (RealizesEach.cons hline
            (RealizesEach.cons hsc
              (RealizesEach.cons (hadd.of_eq (by rw [resMul_index_eq hq0 a₁ k s]))
                (RealizesEach.cons hca (RealizesEach.single hcg.iff_mpr))))))).head
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resMulTrue.pack`. -/
def resMulTrue.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (q b k : ℕ)
    (X Y : BitSeq V) (a' n a₁ s : ℕ) (π₁ : Derivation V) (π₂ : List (Derivation V))
    (π₃ : Derivation V) :
    Derivation V :=
  (resMulTrue.pack τ κ).1 V q b k X Y a' n a₁ s π₁ π₂ π₃

/-- `resMulTrue_derives` with the generator named. -/
@[blueprint "uni:resmultrue-realized"
  (statement := /-- The statement `resMulTrue\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resMulTrue_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} {π₂ : List (Derivation V)} {π₃ : Derivation V}
      [DecidableEq V] (hyps : Set (Sequent V)) (q b k : ℕ) (X Y : BitSeq V) (a' n m M e t a₁ s : ℕ),
      1 ≤ q → 1 ≤ b → k + 1 ≤ 2 ^ b → k + a' + 2 ≤ n → n + (k + 1) + 2 ^ b + q ≤ m →
      BitSeq.Bounded X (k + 1) M e → (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → a₁ < q → s < q →
      Realizes π₁ hyps (e + 46) t ([] ⟹ [X k]) →
      RealizesEach π₂ hyps (e + 46) t (BitSeq.zeroSeqs Y a' n) →
      Realizes π₃ hyps (e + 46) t
        ([resIs q X k ((a₁ + q - 2 ^ k % q) % q), resIs q Y n s] ⟹
          [resIs q (umulB b k X Y) n ((a₁ + q - 2 ^ k % q) % q * s % q)]) →
        Realizes (resMulTrue.gen τ κ V q b k X Y a' n a₁ s π₁ π₂ π₃) hyps (e + 46)
          (c * ((m + 1) * (M + t + 1)) ^ c)
          ([resIs q X (k + 1) a₁, resIs q Y n s] ⟹
            [resIs q (umulB b (k + 1) X Y) n (a₁ * s % q)]) :=
  (resMulTrue.pack τ κ).2 hτ hκ

/-- The statement of the library, `resMulTrue_derives`, from the pack. -/
theorem resMulTrue' : type_of% @TC0SubExp.ArithImpl.resMulTrue_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := resMulTrue_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps q b k X Y a' n m M e t a₁ s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨_, h10'⟩ := h10.exists_realizes
  obtain ⟨_, h11'⟩ := h11.exists_realizesEach
  obtain ⟨_, h12'⟩ := h12.exists_realizes
  exact (hc hyps q b k X Y a' n m M e t a₁ s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10' h11' h12').derives

/-- The hypotheses of the invariants up to a step, `{P | ∃ j ≤ k, P ∈ Inv j}`, are given by a list
(for the case distinctions inside an unrolled induction). -/
local instance invUpToListHyps {V : Type u} (Inv : ℕ → List (Sequent V)) (k : ℕ) :
    ListHyps {P | ∃ j ≤ k, P ∈ Inv j} ((List.range (k + 1)).flatMap Inv) :=
  ⟨fun P => by simp⟩

/-- `resMulLaw_derivable` (`ArithImpl/ProdLawsMulRes.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming; the kept hypotheses
of the case distinctions inside the induction are given by a list (`ListHyps`). -/
def resMulLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q b K : ℕ) (X Y : BitSeq V) (a a' n M e : ℕ),
        1 ≤ q → 1 ≤ b → K ≤ 2 ^ b → a + a' < n → BitSeq.Bounded X K M e →
        (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
          (resMulLaw q b K X Y a a' n).Realized (ρ V q b K X Y a a' n) (e + 46)
            (c * ((n + K + 2 ^ b + q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cB, hB⟩ := resMulBase_realizes hτ hκ
    obtain ⟨cF, hF⟩ := resMulFalse_realizes hτ hκ
    obtain ⟨cT, hT⟩ := resMulTrue_realizes hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ q b K X Y a a' n M e hq hb hK haa
      hX hY => ?main⟩
    case main =>
      /-- The horizon is $m=n+K+2^b+q$. The invariant at $k\le K$ is the list of the conclusions
      of the law with $k$ partial products: for all $a_0,s<q$,
      $([X]^k_q=a_0),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,k}(X,Y)]^n_q=a_0s\bmod q)$
      ($q^2$ sequents of size $\le T_0$). -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + K + 2 ^ b + q := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hq0 : 0 < q := hq
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hnm : n ≤ m := by omega
      have hqm : q ≤ m := by omega
      let H : Set (Sequent V) := {H | H ∈ (resMulLaw q b K X Y a a' n).hyps}
      let Inv : ℕ → List (Sequent V) := fun k => (resMulLaw q b k X Y a a' n).concl
      obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = M + 1 +
          (2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1) := ⟨_, rfl⟩
      have bInv : ∀ k, k ≤ K → ∀ S ∈ (resMulLaw q b k X Y a a' n).concl, S.depth ≤ e + 16 ∧
          S.size ≤ 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1 := fun k hk =>
        resMulInv_bdd hq0 (hX.mono hk le_rfl le_rfl) hY hnm (by omega) hqm
      /-- The lines of the invariants are hypotheses of the later steps. -/
      have hline : ∀ i k, i ≤ k → k ≤ K →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) T₀ (Inv i) := fun i k hik hk =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 16)
          (s := 2 * indResIsSize m M + indResIsSize m (resMulSize m M) + 1) hik
          (fun S hS => (bInv i (hik.trans hk) S hS).1)
          (fun S hS => (bInv i (hik.trans hk) S hS).2)).mono_bounds (by omega) (by omega)
      have hln : ∀ k, k ≤ K → ∀ a₀ < q, ∀ s < q,
          Realizes _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) T₀
            ([resIs q X k a₀, resIs q Y n s] ⟹ [resIs q (umulB b k X Y) n (a₀ * s % q)]) :=
        fun k hk a₀ ha₀ s hs =>
          (hline k k le_rfl hk).realizes_lookup (mem_resMul_concl b k X Y a a' n ha₀ hs)
      /-- The hypotheses of the law: $X_i\Rightarrow$ for $a\le i<K$ and $Y_i\Rightarrow$ for
      $a'\le i<n$. -/
      have hXz : ∀ k : ℕ, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) T₀
          (BitSeq.zeroSeqs X a K) := fun k =>
        (RealizesEach.zeroSeqs_of_hyps (fun S hS => Or.inl (List.mem_append_left _ hS))
          (fun i _ hi => hX i hi)).mono_bounds (by omega) (by omega)
      have hYz : ∀ k : ℕ, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) T₀
          (BitSeq.zeroSeqs Y a' n) := fun k =>
        (RealizesEach.zeroSeqs_of_hyps (fun S hS => Or.inl (List.mem_append_right _ hS))
          (fun i _ _ => hY i)).mono_bounds (by omega) (by omega)
      /-- Base: no partial product. -/
      have h0 : RealizesEach _ H (e + 46) _ (Inv 0) :=
        resMul_concl_intro_realizesEach fun a₀ _ s _ =>
          hB H q b X Y n m M e a₀ s hq (by omega) hY
      /-- Step ($k<K$). If $a\le k$ the bit $X_k$ is false by a hypothesis of the law: the step
      at a false bit. Otherwise $k<a$, so $k+a'+2\le n$: a case distinction on the formula
      $X_k$, with the step at a true bit and the step at a false bit. -/
      have hstep : ∀ k < K,
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 46) _ (Inv (k + 1)) := fun k hk =>
        RealizesEach.count_dichotomy (a ≤ k)
          (fun hak => resMul_concl_intro_realizesEach fun a₁ ha₁ s hs =>
            hF _ q b k X Y n m M e T₀ a₁ s hq hb (by omega) (by omega)
              (hX.mono hk le_rfl le_rfl) hY ha₁ ((hXz k).zeroSeqs_bit hak hk)
              (hln k hk.le a₁ ha₁ s hs))
          (fun hak => RealizesEach.by_cases_hyp_le (X k) (M := M)
            (resMul_concl_intro_realizesEach fun a₁ ha₁ s hs =>
              hT _ q b k X Y a' n m M e T₀ a₁ s hq hb (by omega) (by omega) (by omega)
                (hX.mono hk le_rfl le_rfl) hY ha₁ hs
                (Realizes.hyp_le (Set.mem_insert _ _)
                  (by
                    have h1 := hX k hk
                    seq_arith)
                  (by
                    have h1 := hX k hk
                    seq_arith))
                ((hYz k).mono_hyps (Set.subset_insert _ _))
                ((hln k hk.le _ (Nat.mod_lt _ hq0) s hs).mono_hyps (Set.subset_insert _ _)))
            (resMul_concl_intro_realizesEach fun a₁ ha₁ s hs =>
              hF _ q b k X Y n m M e T₀ a₁ s hq hb (by omega) (by omega)
                (hX.mono hk le_rfl le_rfl) hY ha₁
                (Realizes.hyp_le (Set.mem_insert _ _)
                  (by
                    have h1 := hX k hk
                    seq_arith)
                  (by
                    have h1 := hX k hk
                    seq_arith))
                ((hln k hk.le a₁ ha₁ s hs).mono_hyps (Set.subset_insert _ _)))
            (bdd_mono (hX k hk)))
      /-- Assembly: the unrolled induction over $k=0,\dots,K$ ($K\le m$ steps) with $q^2$
      sequents per invariant; the conclusion is the last invariant. -/
      have fin := (RealizesEach.of_invariant Inv K (ℓ := m * m)
        (fun k _ => length_resMul_concl_le q b k X Y a a' n hqm) h0 hstep
        (hline K K le_rfl le_rfl)).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (show K ≤ m by omega)) _) _)
      subst hT₀
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `resMulLaw.pack`. -/
def resMulLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (q b K : ℕ)
    (X Y : BitSeq V) (a a' n : ℕ) :
    List (Derivation V) :=
  (resMulLaw.pack τ κ).1 V q b K X Y a a' n

/-- `resMulLaw_derivable` with the generator named. -/
@[blueprint "uni:resmullaw-realized"
  (statement := /-- The statement `resMulLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem resMulLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (q b K : ℕ) (X Y : BitSeq V) (a a' n M e : ℕ),
      1 ≤ q → 1 ≤ b → K ≤ 2 ^ b → a + a' < n → BitSeq.Bounded X K M e →
      (∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (resMulLaw q b K X Y a a' n).Realized (resMulLaw.gen τ κ V q b K X Y a a' n) (e + 46)
          (c * ((n + K + 2 ^ b + q + 1) * (M + 1)) ^ c) :=
  (resMulLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `resMulLaw_derivable`, from the pack. -/
theorem resMulLaw' : type_of% @TC0SubExp.ArithImpl.resMulLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := resMulLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V q b K X Y a a' n M e h1 h2 h3 h4 h5 h6
  exact (hc q b K X Y a a' n M e h1 h2 h3 h4 h5 h6).derivable

end ArithImpl

end TC0SubExp
