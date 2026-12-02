import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.MulLawsRing
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsUnsigned

/-!
# The derivations of `ArithImpl/MulLawsRing.lean` named

The twin of `TC0SubExp/ArithImpl/MulLawsRing.lean`: for every statement that produces a derivation,
in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming (the two that the
script could not write, `umulRing_usumCongr_revList.pack` and `umulAssocLaw.pack`, are written by
hand: the first selects the derivations of the hypotheses of the law from the concatenated
families by `lookupGen`, the second by `realizes_mapLookup`).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `umulRing_usumCongr_revList_derivesEach` (`ArithImpl/MulLawsRing.lean`) with the derivations
named: a pack with a constant in front. The proof is the proof of the library after renaming; the
derivations of the hypotheses of the law are selected from the concatenation of the families
`π₁ j` by an equality test (`lookupGen`, `RealizesEach.of_subset`). -/
def umulRing_usumCongr_revList.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → (ℕ → BitSeq V) → (ℕ → BitSeq V) → ℕ → ℕ →
         (ℕ → List (Derivation V)) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (b : ℕ) (F G : ℕ → BitSeq V) (r n N M e D s : ℕ),
        1 ≤ b → r ≤ 2 ^ b → n + r + 2 ^ b ≤ N → (∀ j < r, BitSeq.Bounded (F j) (n + 2 * b) M e) →
        (∀ j < r, BitSeq.Bounded (G j) (n + 2 * b) M e) → e + 40 ≤ D →
        (∀ j < r, RealizesEach (π₁ j) hyps D s (BitSeq.eqSeqs (F j) (G j) n)) →
          RealizesEach (ρ V b F G r n π₁) hyps D (N * (2 * n) * s + c * ((N + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (usumB b (BitSeq.revList r F)) (usumB b (BitSeq.revList r G)) n)} :=
  ⟨fun V _ b F G r n π₁ =>
    (usumCongrLaw.gen τ κ V b (BitSeq.revList r F) (BitSeq.revList r G) n).map
      (((usumCongrLaw b (BitSeq.revList r F) (BitSeq.revList r G) n).hyps.map
        (lookupGen ((List.range r).flatMap fun j => BitSeq.eqSeqs (F j) (G j) n)
          ((List.range r).flatMap π₁))).flatten ++ ·),
   fun hτ hκ => by
    obtain ⟨c, hc⟩ := usumCongrLaw_realized hτ hκ
    refine ⟨c, fun {V} π₁ _ hyps b F G r n N M e D s hb hr hN hF hG hD h => ?_⟩
    /-- The congruence law for the two reversed lists (of length $r$), with the size relaxed to
    the base $N$. -/
    have h1 : (usumCongrLaw b (BitSeq.revList r F) (BitSeq.revList r G) n).Realized _ (e + 40)
        (c * ((N + 1) * (M + 1)) ^ c) :=
      (hc b (BitSeq.revList r F) (BitSeq.revList r G) n M e hb
        (by rw [BitSeq.length_revList, BitSeq.length_revList])
        (by rw [BitSeq.length_revList]; exact hr)
        (umulRing_bounded_of_mem_revList_append hF hG)).of_le le_rfl
        (polyBound_mono (by rw [BitSeq.length_revList]; exact hN) le_rfl)
    /-- The derivations of the hypotheses of $F_j\equiv_nG_j$, $j<r$, concatenated. -/
    have hall : ∀ r' ≤ r, RealizesEach ((List.range r').flatMap π₁) hyps D s
        ((List.range r').flatMap fun j => BitSeq.eqSeqs (F j) (G j) n) := by
      intro r' hr'
      induction r' with
      | zero => exact List.Forall₂.nil
      | succ r' ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.rel_append (ih (by omega)) (h r' (by omega))
    /-- Its at most $r\cdot2n$ hypotheses are sequents of $F_j\equiv_nG_j$, $j<r$. -/
    refine h1.apply (r := N * (2 * n)) hD
      ((umulRing_length_usumCongrLaw_hyps b F G r n).trans (Nat.mul_le_mul_right _ (by omega)))
      ((hall r le_rfl).of_subset ?_)
    intro S hS
    obtain ⟨j, hj, hS'⟩ := umulRing_mem_usumCongrLaw_hyps hS
    exact List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hS'⟩⟩

/-- The generator of `umulRing_usumCongr_revList.pack`. -/
def umulRing_usumCongr_revList.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (b : ℕ) (F G : ℕ → BitSeq V) (r n : ℕ) (π₁ : ℕ → List (Derivation V)) :
    List (Derivation V) :=
  (umulRing_usumCongr_revList.pack τ κ).1 V b F G r n π₁

/-- `umulRing_usumCongr_revList_derivesEach` with the generator named. -/
@[blueprint "uni:umulring-usumcongr-revlist-realized"
  (statement := /-- The statement `umulRing\_usumCongr\_revList\_derivesEach` of the library with
    its derivations named: the generator of this pack, a function of the data of the statement and
    not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulRing_usumCongr_revList_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (b : ℕ) (F G : ℕ → BitSeq V) (r n N M e D s : ℕ),
      1 ≤ b → r ≤ 2 ^ b → n + r + 2 ^ b ≤ N → (∀ j < r, BitSeq.Bounded (F j) (n + 2 * b) M e) →
      (∀ j < r, BitSeq.Bounded (G j) (n + 2 * b) M e) → e + 40 ≤ D →
      (∀ j < r, RealizesEach (π₁ j) hyps D s (BitSeq.eqSeqs (F j) (G j) n)) →
        RealizesEach (umulRing_usumCongr_revList.gen τ κ V b F G r n π₁) hyps D
          (N * (2 * n) * s + c * ((N + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (usumB b (BitSeq.revList r F)) (usumB b (BitSeq.revList r G)) n) :=
  (umulRing_usumCongr_revList.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulRing_usumCongr_revList_derivesEach`, from the pack. -/
theorem umulRing_usumCongr_revList' :
    type_of% @TC0SubExp.ArithImpl.umulRing_usumCongr_revList_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulRing_usumCongr_revList_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b F G r n N M e D s h1 h2 h3 h4 h5 h6 h7
  choose! π₁' h7' using fun u1 u2 => (h7 u1 u2).exists_realizesEach
  exact (hc hyps b F G r n N M e D s h1 h2 h3 h4 h5 h6 h7').derivesEach

/-- `umulRing_usumScale_ppList_derivesEach` (`ArithImpl/MulLawsRing.lean`) with the derivations
named: a pack with a constant in front. The proof is the proof of the library after renaming. -/
def umulRing_usumScale_ppList.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → Formula V → ℕ → ℕ → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (b : ℕ) (a : Formula V)
        (j B : ℕ) (Z Y : BitSeq V) (n N M e : ℕ),
        1 ≤ b → B ≤ 2 ^ b → n + B + 2 ^ b ≤ N → a.size ≤ M ∧ a.depth ≤ e → BitSeq.Bounded Z B M e →
        BitSeq.Bounded Y (n + 2 * b) M e →
          RealizesEach (ρ V b a j B Z Y n) hyps (e + 43) (c * ((N + 1) * (2 * M + 1 + 1)) ^ c)
            (BitSeq.eqSeqs (scaleSeq a j (umulB b B Z Y))
              (usumB b (BitSeq.revList B fun k => scaleSeq a j (scaleSeq (Z k) k Y))) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c, hc⟩ := usumScaleLaw_realized hτ hκ
    refine ⟨c, fun {V} _ hyps b a j B Z Y n N M e hb hB hN ha hZ hY => ?_⟩
    /-- Homogeneity for the list of the $B$ partial products, which are
    $(n+2b,2M+1,e+1)$-bounded. -/
    have h1 : RealizesEach _ hyps (e + 43) (c * ((N + 1) * (2 * M + 1 + 1)) ^ c)
        (usumScaleLaw b a j (ppList B Z Y) n).concl :=
      ((hc b a j (ppList B Z Y) n (2 * M + 1) (e + 1) hb (by rw [length_ppList]; exact hB)
        (by have := ha.1; omega) (by have := ha.2; omega)
        (umulRing_bounded_of_mem_ppList hZ hY)).of_le (by omega)
        (polyBound_mono (by rw [length_ppList]; exact hN) le_rfl)).apply_nil rfl
    /-- The scaled list of the partial products is the reversed list of the twice scaled
    sequences. -/
    exact h1.of_eq (by
      change BitSeq.eqSeqs (scaleSeq a j (usumB b (ppList B Z Y)))
        (usumB b ((ppList B Z Y).map (scaleSeq a j))) n = _
      rw [umulRing_map_scaleSeq_ppList]
      rfl)⟩

/-- The generator of `umulRing_usumScale_ppList.pack`. -/
def umulRing_usumScale_ppList.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (b : ℕ) (a : Formula V) (j B : ℕ) (Z Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulRing_usumScale_ppList.pack τ κ).1 V b a j B Z Y n

/-- `umulRing_usumScale_ppList_derivesEach` with the generator named. -/
@[blueprint "uni:umulring-usumscale-pplist-realized"
  (statement := /-- The statement `umulRing\_usumScale\_ppList\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulRing_usumScale_ppList_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (b : ℕ) (a : Formula V)
      (j B : ℕ) (Z Y : BitSeq V) (n N M e : ℕ),
      1 ≤ b → B ≤ 2 ^ b → n + B + 2 ^ b ≤ N → a.size ≤ M ∧ a.depth ≤ e → BitSeq.Bounded Z B M e →
      BitSeq.Bounded Y (n + 2 * b) M e →
        RealizesEach (umulRing_usumScale_ppList.gen τ κ V b a j B Z Y n) hyps (e + 43)
          (c * ((N + 1) * (2 * M + 1 + 1)) ^ c)
          (BitSeq.eqSeqs (scaleSeq a j (umulB b B Z Y))
            (usumB b (BitSeq.revList B fun k => scaleSeq a j (scaleSeq (Z k) k Y))) n) :=
  (umulRing_usumScale_ppList.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulRing_usumScale_ppList_derivesEach`, from the pack. -/
theorem umulRing_usumScale_ppList' :
    type_of% @TC0SubExp.ArithImpl.umulRing_usumScale_ppList_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulRing_usumScale_ppList_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b a j B Z Y n N M e h1 h2 h3 h4 h5 h6
  exact (hc hyps b a j B Z Y n N M e h1 h2 h3 h4 h5 h6).derivesEach

/-- `umulRing_one_derivesEach` (`ArithImpl/MulLawsRing.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umulRing_one.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → ℕ → List (Derivation V) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
        (b B : ℕ) (X : BitSeq V) (n N M e D s : ℕ),
        1 ≤ b → B ≤ 2 ^ b → n + B + 2 ^ b ≤ N → BitSeq.Bounded X (B + n) M e → e + 42 ≤ D →
        RealizesEach π₁ hyps D s (BitSeq.zeroSeqs X B n) →
          RealizesEach (ρ V b B X n π₁) hyps D (4 * (c * ((N + 1) * (M + 1)) ^ c + (s + 6 * M + 9)))
            (BitSeq.eqSeqs (umulB b B X (BitSeq.ofNat 1)) X n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c, hc⟩ := umulOneLaw_realized hτ hκ
    refine ⟨c, fun {V} _ _ hyps b B X n N M e D s hb hB hN hX hD hz => ?_⟩
    /-- The law: $\mathrm{umul}_{b,B}(X,\underline1)\equiv_n(X_0,\dots,X_{B-1},\bot,\dots)$. -/
    have h1 : RealizesEach _ hyps D (c * ((N + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (umulB b B X (BitSeq.ofNat 1)) (BitSeq.take B X) n) :=
      ((hc b B X n M e hb hB (hX.mono (by omega) le_rfl le_rfl)).of_le (by omega)
        (polyBound_mono hN le_rfl)).apply_nil rfl
    /-- The truncation is $X$ up to the horizon: the same formula below $B$, and two false
    formulas ($\bot$ and $X_i$, by the hypothesis) from $B$ on. -/
    have hbot : (Formula.bot : Formula V).size ≤ M + 1 ∧ (Formula.bot : Formula V).depth ≤ D :=
      bdd_mono (bounded_zero (V := V) 1 0 Nat.one_pos)
    have h2 : RealizesEach _ hyps D
        ((2 * M + 1) + ((2 + (2 * (M + 1) + 1)) + (s + (2 * (M + 1) + 1))))
        (BitSeq.eqSeqs (BitSeq.take B X) X n) :=
      RealizesEach.eqSeqs_split (W := B)
        (fun i hi hiB => ((RealizesEach.iffSeqs_refl_le (hX i (by omega))).mono_depth
          (d' := D)).iffSeqs_congr (by simp [BitSeq.take, hiB]) rfl)
        (fun i hi hiB => (RealizesEach.iffSeqs_of_false (M := M + 1)
          (Realizes.bot_nil.mono_depth (d' := D)) (hz.zeroSeqs_bit hiB hi) hbot
          (bdd_mono (hX i (by omega)))).iffSeqs_congr
          (by simp [BitSeq.take, Nat.not_lt.2 hiB]) rfl)
    exact (h1.eqSeqs_trans h2).mono_bounds le_rfl (by omega)⟩

/-- The generator of `umulRing_one.pack`. -/
def umulRing_one.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b B : ℕ)
    (X : BitSeq V) (n : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (umulRing_one.pack τ κ).1 V b B X n π₁

/-- `umulRing_one_derivesEach` with the generator named. -/
@[blueprint "uni:umulring-one-realized"
  (statement := /-- The statement `umulRing\_one\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulRing_one_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (b B : ℕ) (X : BitSeq V) (n N M e D s : ℕ),
      1 ≤ b → B ≤ 2 ^ b → n + B + 2 ^ b ≤ N → BitSeq.Bounded X (B + n) M e → e + 42 ≤ D →
      RealizesEach π₁ hyps D s (BitSeq.zeroSeqs X B n) →
        RealizesEach (umulRing_one.gen τ κ V b B X n π₁) hyps D
          (4 * (c * ((N + 1) * (M + 1)) ^ c + (s + 6 * M + 9)))
          (BitSeq.eqSeqs (umulB b B X (BitSeq.ofNat 1)) X n) :=
  (umulRing_one.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulRing_one_derivesEach`, from the pack. -/
theorem umulRing_one' : type_of% @TC0SubExp.ArithImpl.umulRing_one_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulRing_one_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b B X n N M e D s h1 h2 h3 h4 h5 h6
  obtain ⟨_, h6'⟩ := h6.exists_realizesEach
  exact (hc hyps b B X n N M e D s h1 h2 h3 h4 h5 h6').derivesEach

/-- `umulLeftCommLaw_derivable` (`ArithImpl/MulLawsRing.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umulLeftCommLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → ℕ → BitSeq V → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' B B' : ℕ) (X Z Y : BitSeq V) (n M e : ℕ),
        1 ≤ b → 1 ≤ b' → B ≤ 2 ^ b → B' ≤ 2 ^ b' → BitSeq.Bounded X B M e →
        BitSeq.Bounded Z B' M e → BitSeq.Bounded Y (n + 2 * b + 2 * b') M e →
          (umulLeftCommLaw b b' B B' X Z Y n).Realized (ρ V b b' B B' X Z Y n) (e + 66)
            (c * ((n + B + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hCg⟩ := umulRing_usumCongr_revList_realizesEach hτ hκ
    obtain ⟨c₂, hSc⟩ := umulRing_usumScale_ppList_realizesEach hτ hκ
    obtain ⟨c₃, hSw⟩ := usumSwapLaw_realized hτ hκ
    obtain ⟨c₄, hCm⟩ := scaleCommLaw_realized hτ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b b' B B' X Z Y n M e hb hb' hB
      hB' hX hZ hY => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+B'+2^b+2^{b'})$; the
      horizons of the nested sums are at most $n+2b+2b'\le2M_1$. Notation:
      $T_{j,k}=X_j2^j(Z_k2^kY)$ and $T'_{j,k}=Z_k2^k(X_j2^jY)$, of size $\le4M_1+3$ and depth
      $\le e+2$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + B' + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hh : n + 2 * b + 2 * b' ≤ 2 * M₁ := (umulRing_horizon_le n b b').trans (by omega)
      have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
      have hZ₁ : BitSeq.Bounded Z B' M₁ e := hZ.mono_bdd
      have hY₁ : BitSeq.Bounded Y (n + 2 * b + 2 * b') M₁ e := hY.mono_bdd
      let H : Set (Sequent V) := {H | H ∈ (umulLeftCommLaw b b' B B' X Z Y n).hyps}
      let T : ℕ → ℕ → BitSeq V := fun j k => scaleSeq (X j) j (scaleSeq (Z k) k Y)
      let T' : ℕ → ℕ → BitSeq V := fun j k => scaleSeq (Z k) k (scaleSeq (X j) j Y)
      have hT : ∀ j < B, ∀ k < B', BitSeq.Bounded (T j k) (n + 2 * b + 2 * b')
          (2 * (2 * M₁ + 1) + 1) (e + 2) := fun j hj k hk =>
        umulRing_bounded_scaleSeq_scaleSeq (hX₁ j hj) (hZ₁ k hk) hY₁
      have hT' : ∀ j < B, ∀ k < B', BitSeq.Bounded (T' j k) (n + 2 * b + 2 * b')
          (2 * (2 * M₁ + 1) + 1) (e + 2) := fun j hj k hk =>
        umulRing_bounded_scaleSeq_scaleSeq (hZ₁ k hk) (hX₁ j hj) hY₁
      /-- The inner products are bounded by $K_0$ with depth $e+12$, the entries of the outer
      lists by $K=2K_0+1$ with depth $e+13$. -/
      obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = M₁ + umulRingSize (2 * M₁) (2 * M₁ + 1) +
          umulRingSize (2 * M₁) (2 * (2 * M₁ + 1) + 1) := ⟨_, rfl⟩
      obtain ⟨K, hK⟩ : ∃ K, K = 2 * K₀ + 1 := ⟨_, rfl⟩
      have hV : BitSeq.Bounded (umulB b' B' Z Y) (n + 2 * b) K₀ (e + 12) :=
        (umulRing_bounded_umulB (n := n + 2 * b) (N := 2 * M₁) hZ₁
          (hY₁.mono (by omega) le_rfl le_rfl) (by omega) (by omega) (by omega)).mono_bdd
      have hW : BitSeq.Bounded (umulB b B X Y) (n + 2 * b') K₀ (e + 12) :=
        (umulRing_bounded_umulB (n := n + 2 * b') (N := 2 * M₁) hX₁
          (hY₁.mono (by omega) le_rfl le_rfl) (by omega) (by omega) (by omega)).mono_bdd
      have hF₁ : ∀ j < B, BitSeq.Bounded (scaleSeq (X j) j (umulB b' B' Z Y)) (n + 2 * b) K
          (e + 13) := fun j hj =>
        (umulRing_bounded_scaleSeq (bdd_mono (hX₁ j hj)) hV).mono_bdd
      have hG₁ : ∀ j < B, BitSeq.Bounded (usumB b' (BitSeq.revList B' fun k => T j k))
          (n + 2 * b) K (e + 13) := fun j hj =>
        (umulRing_bounded_usumB_revList (F := fun k => T j k) (n := n + 2 * b) (N := 2 * M₁)
          (fun k hk => (hT j hj k hk).mono (by omega) le_rfl le_rfl) (by omega) (by omega)
          (by omega)).mono_bdd
      have hF₃ : ∀ k < B', BitSeq.Bounded (usumB b (BitSeq.revList B fun j => T j k))
          (n + 2 * b') K (e + 13) := fun k hk =>
        (umulRing_bounded_usumB_revList (F := fun j => T j k) (n := n + 2 * b') (N := 2 * M₁)
          (fun j hj => (hT j hj k hk).mono (by omega) le_rfl le_rfl) (by omega) (by omega)
          (by omega)).mono_bdd
      have hG₃ : ∀ k < B', BitSeq.Bounded (scaleSeq (Z k) k (umulB b B X Y)) (n + 2 * b') K
          (e + 13) := fun k hk =>
        (umulRing_bounded_scaleSeq (bdd_mono (hZ₁ k hk)) hW).mono_bdd
      /-- Step 1: congruence for the block length $b$; its hypotheses are homogeneity for $b'$,
      $X_j2^j\,\mathrm{umul}_{b',B'}(Z,Y)\equiv_n\mathrm{usum}_{b'}(T_{j,k})_{k<B'}$, $j<B$. -/
      have s1 : RealizesEach _ H (e + 66) _
          (BitSeq.eqSeqs (usumB b (BitSeq.revList B fun j => scaleSeq (X j) j (umulB b' B' Z Y)))
            (usumB b (BitSeq.revList B fun j => usumB b' (BitSeq.revList B' fun k => T j k)))
            n) :=
        hCg H b (fun j => scaleSeq (X j) j (umulB b' B' Z Y))
          (fun j => usumB b' (BitSeq.revList B' fun k => T j k)) B n M₁ K (e + 13) (e + 66) _ hb
          hB (by omega) hF₁ hG₁ (by omega) fun j hj =>
            (hSc H b' (X j) j B' Z Y n M₁ M₁ e hb' hB' (by omega) (hX₁ j hj) hZ₁
              (hY₁.mono (by omega) le_rfl le_rfl)).mono_depth (d' := e + 66)
      /-- Step 2: the interchange of the two summations for the matrix $T$. -/
      have s2 : RealizesEach _ H (e + 66) _
          (BitSeq.eqSeqs
            (usumB b (BitSeq.revList B fun j => usumB b' (BitSeq.revList B' fun k => T j k)))
            (usumB b' (BitSeq.revList B' fun k => usumB b (BitSeq.revList B fun j => T j k)))
            n) :=
        ((hSw b b' T B B' n (2 * (2 * M₁ + 1) + 1) (e + 2) hb hb' hB hB' hT).of_le (d' := e + 66)
          (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply_nil rfl
      /-- Step 3: congruence for the block length $b'$; its hypotheses, for $k<B'$, are
      $\mathrm{usum}_b(T_{j,k})_{j<B}\equiv_n\mathrm{usum}_b(T'_{j,k})_{j<B}$ (congruence for $b$
      from the commutation of two scalings) and
      $\mathrm{usum}_b(T'_{j,k})_{j<B}\equiv_nZ_k2^k\,\mathrm{umul}_{b,B}(X,Y)$ (homogeneity for
      $b$, reversed). -/
      have s3 : RealizesEach _ H (e + 66) _
          (BitSeq.eqSeqs
            (usumB b' (BitSeq.revList B' fun k => usumB b (BitSeq.revList B fun j => T j k)))
            (usumB b' (BitSeq.revList B' fun k => scaleSeq (Z k) k (umulB b B X Y))) n) :=
        hCg H b' (fun k => usumB b (BitSeq.revList B fun j => T j k))
          (fun k => scaleSeq (Z k) k (umulB b B X Y)) B' n M₁ K (e + 13) (e + 66) _ hb' hB'
          (by omega) hF₃ hG₃ (by omega) fun k hk =>
            (hCg H b (fun j => T j k) (fun j => T' j k) B n M₁ (2 * (2 * M₁ + 1) + 1) (e + 2)
              (e + 66) _ hb hB (by omega)
              (fun j hj => (hT j hj k hk).mono (by omega) le_rfl le_rfl)
              (fun j hj => (hT' j hj k hk).mono (by omega) le_rfl le_rfl) (by omega) fun j hj =>
                ((hCm (X j) (Z k) j k Y n M₁ e (hX₁ j hj).1 (hX₁ j hj).2 (hZ₁ k hk).1
                  (hZ₁ k hk).2 (hY₁.mono (by omega) le_rfl le_rfl)).apply_nil rfl).mono_depth
                  (d' := e + 66)).eqSeqs_trans
            ((hSc H b (Z k) k B X Y n M₁ M₁ e hb hB (by omega) (hZ₁ k hk) hX₁
              (hY₁.mono (by omega) le_rfl le_rfl)).mono_depth (d' := e + 66)).eqSeqs_symm
      /-- Transitivity: the left side is $\mathrm{umul}_{b,B}(X,\mathrm{umul}_{b',B'}(Z,Y))$ and
      the right side $\mathrm{umul}_{b',B'}(Z,\mathrm{umul}_{b,B}(X,Y))$, by definition. -/
      have fin := (s1.eqSeqs_trans s2).eqSeqs_trans s3
      subst hK
      subst hK₀
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umulLeftCommLaw.pack`. -/
def umulLeftCommLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (b b' B B' : ℕ) (X Z Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulLeftCommLaw.pack τ κ).1 V b b' B B' X Z Y n

/-- `umulLeftCommLaw_derivable` with the generator named. -/
@[blueprint "uni:umulleftcommlaw-realized"
  (statement := /-- The statement `umulLeftCommLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulLeftCommLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' B B' : ℕ) (X Z Y : BitSeq V) (n M e : ℕ),
      1 ≤ b → 1 ≤ b' → B ≤ 2 ^ b → B' ≤ 2 ^ b' → BitSeq.Bounded X B M e → BitSeq.Bounded Z B' M e →
      BitSeq.Bounded Y (n + 2 * b + 2 * b') M e →
        (umulLeftCommLaw b b' B B' X Z Y n).Realized (umulLeftCommLaw.gen τ κ V b b' B B' X Z Y n)
          (e + 66) (c * ((n + B + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) :=
  (umulLeftCommLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulLeftCommLaw_derivable`, from the pack. -/
theorem umulLeftCommLaw' : type_of% @TC0SubExp.ArithImpl.umulLeftCommLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulLeftCommLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b b' B B' X Z Y n M e h1 h2 h3 h4 h5 h6 h7
  exact (hc b b' B B' X Z Y n M e h1 h2 h3 h4 h5 h6 h7).derivable

/-- `umulCommLaw_derivable` (`ArithImpl/MulLawsRing.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def umulCommLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → ℕ → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' B B' : ℕ) (X Y : BitSeq V) (n M e : ℕ),
        1 ≤ b → 1 ≤ b' → B ≤ 2 ^ b → B' ≤ 2 ^ b' →
        BitSeq.Bounded X (B + B' + n + 2 * b + 2 * b') M e →
        BitSeq.Bounded Y (B + B' + n + 2 * b + 2 * b') M e →
          (umulCommLaw b b' B B' X Y n).Realized (ρ V b b' B B' X Y n) (e + 70)
            (c * ((n + B + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hOne⟩ := umulRing_one_realizesEach hτ hκ
    obtain ⟨c₂, hCg⟩ := umulCongrLaw_realized hτ hκ
    obtain ⟨c₃, hLc⟩ := umulLeftCommLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b b' B B' X Y n M e hb hb' hB
      hB' hX hY => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+B'+2^b+2^{b'})$. The
      operands $X$, $Y$ and the constant $\underline1$ are bounded with size $M_1+1$ and depth
      $e+1$; the products with $\underline1$ and the operands with size $K$ and depth $e+13$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + B' + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hh : n + 2 * b + 2 * b' ≤ 2 * M₁ := (umulRing_horizon_le n b b').trans (by omega)
      let H : Set (Sequent V) := {H | H ∈ (umulCommLaw b b' B B' X Y n).hyps}
      let I : BitSeq V := BitSeq.ofNat 1
      have hX₁ : BitSeq.Bounded X (B + B' + n + 2 * b + 2 * b') (M₁ + 1) (e + 1) := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y (B + B' + n + 2 * b + 2 * b') (M₁ + 1) (e + 1) := hY.mono_bdd
      have hI : ∀ m, BitSeq.Bounded I m (M₁ + 1) (e + 1) := fun m =>
        (bounded_ofNat 1 m).mono_bdd
      obtain ⟨K, hK⟩ : ∃ K, K = M₁ + 1 + umulRingSize (2 * M₁) (2 * (M₁ + 1) + 1) := ⟨_, rfl⟩
      have hYI : BitSeq.Bounded (umulB b' B' Y I) (n + 2 * b) K (e + 13) :=
        (umulRing_bounded_umulB (n := n + 2 * b) (N := 2 * M₁)
          (hY₁.mono (by omega) le_rfl le_rfl) (hI _) (by omega) (by omega) (by omega)).mono_bdd
      have hXI : BitSeq.Bounded (umulB b B X I) (n + 2 * b') K (e + 13) :=
        (umulRing_bounded_umulB (n := n + 2 * b') (N := 2 * M₁)
          (hX₁.mono (by omega) le_rfl le_rfl) (hI _) (by omega) (by omega) (by omega)).mono_bdd
      have hXB : BitSeq.Bounded X B K (e + 13) := (hX₁.mono (by omega) le_rfl le_rfl).mono_bdd
      have hYB : BitSeq.Bounded Y B' K (e + 13) := (hY₁.mono (by omega) le_rfl le_rfl).mono_bdd
      have hYn : BitSeq.Bounded Y (n + 2 * b) K (e + 13) :=
        (hY₁.mono (by omega) le_rfl le_rfl).mono_bdd
      have hXn : BitSeq.Bounded X (n + 2 * b') K (e + 13) :=
        (hX₁.mono (by omega) le_rfl le_rfl).mono_bdd
      /-- The hypotheses of the law, and $X\cdot\underline1\equiv_nX$,
      $Y\cdot\underline1\equiv_nY$ from them. -/
      have hzX : RealizesEach _ H (e + 70) _ (BitSeq.zeroSeqs X B n) :=
        (RealizesEach.zeroSeqs_of_hyps (hyps := H) (fun P hP => List.mem_append_left _ hP)
          (fun i _ hi => hX₁ i (by omega))).mono_depth
      have hzY : RealizesEach _ H (e + 70) _ (BitSeq.zeroSeqs Y B' n) :=
        (RealizesEach.zeroSeqs_of_hyps (hyps := H) (fun P hP => List.mem_append_right _ hP)
          (fun i _ hi => hY₁ i (by omega))).mono_depth
      have oX : RealizesEach _ H (e + 70) _ (BitSeq.eqSeqs (umulB b B X I) X n) :=
        hOne H b B X n M₁ (M₁ + 1) (e + 1) (e + 70) _ hb hB (by omega)
          (hX₁.mono (by omega) le_rfl le_rfl) (by omega) hzX
      have oY : RealizesEach _ H (e + 70) _ (BitSeq.eqSeqs (umulB b' B' Y I) Y n) :=
        hOne H b' B' Y n M₁ (M₁ + 1) (e + 1) (e + 70) _ hb' hB' (by omega)
          (hY₁.mono (by omega) le_rfl le_rfl) (by omega) hzY
      /-- Step 1: congruence in the second argument,
      $X\cdot Y\equiv_nX\cdot(Y\cdot\underline1)$. -/
      have s1 : RealizesEach _ H (e + 70) _
          (BitSeq.eqSeqs (umulB b B X Y) (umulB b B X (umulB b' B' Y I)) n) :=
        ((hCg b B X X Y (umulB b' B' Y I) n K (e + 13) hb hB hXB hXB hYn hYI).of_le
          (d' := e + 70) (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply
          (r := 4 * M₁) le_rfl
          (umulRing_length_umulCongrLaw_hyps b B X X Y _ (by omega) (by omega))
          (((RealizesEach.eqSeqs_refl hXB).mono_depth (d' := e + 70)).append oY.eqSeqs_symm)
      /-- Step 2: left commutativity at $(X,Y,\underline1)$,
      $X\cdot(Y\cdot\underline1)\equiv_nY\cdot(X\cdot\underline1)$. -/
      have s2 : RealizesEach _ H (e + 70) _
          (BitSeq.eqSeqs (umulB b B X (umulB b' B' Y I)) (umulB b' B' Y (umulB b B X I)) n) :=
        ((hLc b b' B B' X Y I n (M₁ + 1) (e + 1) hb hb' hB hB'
          (hX₁.mono (by omega) le_rfl le_rfl) (hY₁.mono (by omega) le_rfl le_rfl) (hI _)).of_le
          (d' := e + 70) (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply_nil rfl
      /-- Step 3: congruence in the second argument,
      $Y\cdot(X\cdot\underline1)\equiv_nY\cdot X$. -/
      have s3 : RealizesEach _ H (e + 70) _
          (BitSeq.eqSeqs (umulB b' B' Y (umulB b B X I)) (umulB b' B' Y X) n) :=
        ((hCg b' B' Y Y (umulB b B X I) X n K (e + 13) hb' hB' hYB hYB hXI hXn).of_le
          (d' := e + 70) (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply
          (r := 4 * M₁) le_rfl
          (umulRing_length_umulCongrLaw_hyps b' B' Y Y _ X (by omega) (by omega))
          (((RealizesEach.eqSeqs_refl hYB).mono_depth (d' := e + 70)).append oX)
      have fin := (s1.eqSeqs_trans s2).eqSeqs_trans s3
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umulCommLaw.pack`. -/
def umulCommLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b b' B B' : ℕ)
    (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulCommLaw.pack τ κ).1 V b b' B B' X Y n

/-- `umulCommLaw_derivable` with the generator named. -/
@[blueprint "uni:umulcommlaw-realized"
  (statement := /-- The statement `umulCommLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulCommLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' B B' : ℕ) (X Y : BitSeq V) (n M e : ℕ),
      1 ≤ b → 1 ≤ b' → B ≤ 2 ^ b → B' ≤ 2 ^ b' →
      BitSeq.Bounded X (B + B' + n + 2 * b + 2 * b') M e →
      BitSeq.Bounded Y (B + B' + n + 2 * b + 2 * b') M e →
        (umulCommLaw b b' B B' X Y n).Realized (umulCommLaw.gen τ κ V b b' B B' X Y n) (e + 70)
          (c * ((n + B + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) :=
  (umulCommLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulCommLaw_derivable`, from the pack. -/
theorem umulCommLaw' : type_of% @TC0SubExp.ArithImpl.umulCommLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulCommLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b b' B B' X Y n M e h1 h2 h3 h4 h5 h6
  exact (hc b b' B B' X Y n M e h1 h2 h3 h4 h5 h6).derivable

/-- `umulAssocLaw_derivable` (`ArithImpl/MulLawsRing.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming, with the members of the
nested lists found by `realizes_mapLookup`. -/
def umulAssocLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → ℕ → ℕ → BitSeq V → BitSeq V → BitSeq V → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b₁ b₂ b₃ B₁ B₂ : ℕ) (X Y Z : BitSeq V) (n M e : ℕ),
        1 ≤ b₁ → 1 ≤ b₂ → 1 ≤ b₃ → B₁ ≤ 2 ^ b₁ → B₂ ≤ 2 ^ b₂ → B₁ + B₂ ≤ 2 ^ b₃ →
        BitSeq.Bounded X B₁ M e →
        BitSeq.Bounded Y (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M e →
        BitSeq.Bounded Z (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M e →
          (umulAssocLaw b₁ b₂ b₃ B₁ B₂ X Y Z n).Realized (ρ V b₁ b₂ b₃ B₁ B₂ X Y Z n) (e + 84)
            (c * ((n + B₁ + B₂ + 2 ^ b₁ + 2 ^ b₂ + 2 ^ b₃ + 1) * (M + 1)) ^ c)} := by
  exact ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hCm⟩ := umulCommLaw_realized hτ hκ
    obtain ⟨c₂, hLc⟩ := umulLeftCommLaw_realized hτ hκ
    obtain ⟨c₃, hCg⟩ := umulCongrLaw_realized hτ hκ
    obtain ⟨c₄, hHi⟩ := umulHighLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b₁ b₂ b₃ B₁ B₂ X Y Z n M e hb₁
      hb₂ hb₃ hB₁ hB₂ hB₃ hX hY hZ => ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B₁ + B₂ + 2 ^ b₁ + 2 ^ b₂ + 2 ^ b₃) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hbn1 := one_le_sumBlock n
      have hbn2 := le_two_pow_sumBlock n
      have hbn3 := two_pow_sumBlock_le n
      have hh : B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n) ≤ 6 * M₁ + 4 :=
        (umulAssoc_horizon_le n B₁ B₂ b₁ b₂ b₃).trans (by omega)
      let H : Set (Sequent V) := {H | H ∈ (umulAssocLaw b₁ b₂ b₃ B₁ B₂ X Y Z n).hyps}
      let U : BitSeq V := umulB b₁ B₁ X Y
      have hX₁ : BitSeq.Bounded X B₁ M₁ e := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M₁ e :=
        hY.mono_bdd
      have hZ₁ : BitSeq.Bounded Z (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M₁ e :=
        hZ.mono_bdd
      obtain ⟨K, hK⟩ : ∃ K, K = M₁ + umulRingSize (6 * M₁ + 4) (2 * M₁ + 1) := ⟨_, rfl⟩
      have hU : BitSeq.Bounded U (B₁ + B₂ + n + n + 2 * b₃ + 2 * sumBlock n) K (e + 12) :=
        (umulRing_bounded_umulB (n := B₁ + B₂ + n + n + 2 * b₃ + 2 * sumBlock n)
          (N := 6 * M₁ + 4) hX₁ (hY₁.mono (by omega) le_rfl le_rfl) (by omega) (by omega)
          (by omega)).mono_bdd
      have hZU : BitSeq.Bounded Z (B₁ + B₂ + n + n + 2 * b₃ + 2 * sumBlock n) K (e + 12) :=
        (hZ₁.mono (by omega) le_rfl le_rfl).mono_bdd
      have hV₁ : BitSeq.Bounded (umulB (sumBlock n) n Z Y) (n + 2 * b₁) K (e + 12) :=
        (umulRing_bounded_umulB (n := n + 2 * b₁) (N := 6 * M₁ + 4)
          (hZ₁.mono (by omega) le_rfl le_rfl) (hY₁.mono (by omega) le_rfl le_rfl) (by omega)
          (by omega) (by omega)).mono_bdd
      have hV₂ : BitSeq.Bounded (umulB b₂ B₂ Y Z) (n + 2 * b₁) K (e + 12) :=
        (umulRing_bounded_umulB (n := n + 2 * b₁) (N := 6 * M₁ + 4)
          (hY₁.mono (by omega) le_rfl le_rfl) (hZ₁.mono (by omega) le_rfl le_rfl) (by omega)
          (by omega) (by omega)).mono_bdd
      have hXK : BitSeq.Bounded X B₁ K (e + 12) := hX₁.mono_bdd
      have hzY : RealizesEach _ H (e + 84) _ (BitSeq.zeroSeqs Y B₂ n) :=
        (RealizesEach.zeroSeqs_of_hyps (hyps := H) (fun _ hP => hP)
          (fun i _ hi => hY₁ i (by omega))).mono_depth
      have hnil : RealizesEach _ H (e + 84) 0 (BitSeq.zeroSeqs Z n n) :=
        RealizesEach.zeroSeqs (σ := fun _ => []) fun _ h1 h2 =>
          absurd h2 (Nat.not_lt.2 h1)
      have hzU : RealizesEach _ H (e + 84) _ (BitSeq.zeroSeqs U (B₁ + B₂) n) :=
        ((hHi b₁ B₁ X Y B₂ n M₁ e hb₁ hB₁ hX₁ (hY₁.mono (by omega) le_rfl le_rfl)).of_le
          (d' := e + 84) (by omega) (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply
          (r := M₁) le_rfl (umulRing_length_umulHighLaw_hyps b₁ B₁ X Y B₂ (by omega)) hzY
      have s1 : RealizesEach _ H (e + 84) _
          (BitSeq.eqSeqs (umulB b₃ (B₁ + B₂) U Z) (umulB (sumBlock n) n Z U) n) :=
        ((hCm b₃ (sumBlock n) (B₁ + B₂) n U Z n K (e + 12) hb₃ hbn1 hB₃ hbn2 hU hZU).of_le
          (d' := e + 84) (by omega)
          (polyBound_mono (n' := 6 * M₁ + 4) (by omega) le_rfl)).apply (r := 2 * M₁) le_rfl
          (umulRing_length_umulCommLaw_hyps b₃ (sumBlock n) (B₁ + B₂) n U Z (by omega))
          (hzU.append hnil)
      have s2 : RealizesEach _ H (e + 84) _
          (BitSeq.eqSeqs (umulB (sumBlock n) n Z U)
            (umulB b₁ B₁ X (umulB (sumBlock n) n Z Y)) n) :=
        ((hLc (sumBlock n) b₁ n B₁ Z X Y n M₁ e hbn1 hb₁ hbn2 hB₁
          (hZ₁.mono (by omega) le_rfl le_rfl) hX₁ (hY₁.mono (by omega) le_rfl le_rfl)).of_le
          (d' := e + 84) (by omega)
          (polyBound_mono (n' := 6 * M₁ + 4) (by omega) le_rfl)).apply_nil rfl
      have cZY : RealizesEach _ H (e + 84) _
          (BitSeq.eqSeqs (umulB (sumBlock n) n Z Y) (umulB b₂ B₂ Y Z) n) :=
        ((hCm (sumBlock n) b₂ n B₂ Z Y n M₁ e hbn1 hb₂ hbn2 hB₂
          (hZ₁.mono (by omega) le_rfl le_rfl) (hY₁.mono (by omega) le_rfl le_rfl)).of_le
          (d' := e + 84) (by omega)
          (polyBound_mono (n' := 6 * M₁ + 4) (by omega) le_rfl)).apply (r := 2 * M₁) le_rfl
          (umulRing_length_umulCommLaw_hyps (sumBlock n) b₂ n B₂ Z Y (by omega))
          (hnil.append hzY)
      have s3 : RealizesEach _ H (e + 84) _
          (BitSeq.eqSeqs (umulB b₁ B₁ X (umulB (sumBlock n) n Z Y))
            (umulB b₁ B₁ X (umulB b₂ B₂ Y Z)) n) :=
        ((hCg b₁ B₁ X X (umulB (sumBlock n) n Z Y) (umulB b₂ B₂ Y Z) n K (e + 12) hb₁ hB₁ hXK
          hXK hV₁ hV₂).of_le (d' := e + 84) (by omega)
          (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply (r := 4 * M₁) le_rfl
          (umulRing_length_umulCongrLaw_hyps b₁ B₁ X X _ _ (by omega) (by omega))
          (((RealizesEach.eqSeqs_refl hXK).mono_depth (d' := e + 84)).append cZY)
      have fin := (s1.eqSeqs_trans s2).eqSeqs_trans s3
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umulAssocLaw.pack`. -/
def umulAssocLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (b₁ b₂ b₃ B₁ B₂ : ℕ) (X Y Z : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (umulAssocLaw.pack τ κ).1 V b₁ b₂ b₃ B₁ B₂ X Y Z n

/-- `umulAssocLaw_derivable` with the generator named. -/
@[blueprint "uni:umulassoclaw-realized"
  (statement := /-- The statement `umulAssocLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umulAssocLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b₁ b₂ b₃ B₁ B₂ : ℕ) (X Y Z : BitSeq V) (n M e : ℕ),
      1 ≤ b₁ → 1 ≤ b₂ → 1 ≤ b₃ → B₁ ≤ 2 ^ b₁ → B₂ ≤ 2 ^ b₂ → B₁ + B₂ ≤ 2 ^ b₃ →
      BitSeq.Bounded X B₁ M e →
      BitSeq.Bounded Y (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M e →
      BitSeq.Bounded Z (B₁ + B₂ + 2 * n + 2 * (b₁ + b₂ + b₃ + sumBlock n)) M e →
        (umulAssocLaw b₁ b₂ b₃ B₁ B₂ X Y Z n).Realized
          (umulAssocLaw.gen τ κ V b₁ b₂ b₃ B₁ B₂ X Y Z n) (e + 84)
          (c * ((n + B₁ + B₂ + 2 ^ b₁ + 2 ^ b₂ + 2 ^ b₃ + 1) * (M + 1)) ^ c) :=
  (umulAssocLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umulAssocLaw_derivable`, from the pack. -/
theorem umulAssocLaw' : type_of% @TC0SubExp.ArithImpl.umulAssocLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umulAssocLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b₁ b₂ b₃ B₁ B₂ X Y Z n M e h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact (hc b₁ b₂ b₃ B₁ B₂ X Y Z n M e h1 h2 h3 h4 h5 h6 h7 h8 h9).derivable

end ArithImpl

end TC0SubExp
