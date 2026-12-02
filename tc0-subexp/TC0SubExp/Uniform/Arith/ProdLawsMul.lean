import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.ProdLawsMul
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.SumLaws
import TC0SubExp.Uniform.Arith.ModLaws
import TC0SubExp.Uniform.Arith.ModLawsOrder
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsRing
import TC0SubExp.Uniform.Arith.MulLawsSigned
import TC0SubExp.Uniform.Arith.MulLaws
import TC0SubExp.Uniform.Arith.ProdLawsRes
import TC0SubExp.Uniform.Arith.ProdLawsRecon
import TC0SubExp.Uniform.Arith.ProdLawsMulAux
import TC0SubExp.Uniform.Arith.ProdLawsMulRes

/-!
# The derivations of `ArithImpl/ProdLawsMul.lean` named

The twin of `TC0SubExp/ArithImpl/ProdLawsMul.lean`: for every statement that produces a derivation,
in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py` and completed by hand; every pack is the proof of the library after renaming.

## Changes of the frozen forms

* `prodMagRes_resHighTwo`, `prodMagRes_resProd`: the generator takes the width `a` of the given
  hypotheses as a datum (the law of the high bits of a residue is used at it).
* `prodMagRes_mulInd`: the generator takes the widths `a`, `B` of the two hypotheses (the law of
  the residue of a product is used at them), and the set of hypotheses is given by a list
  (`{hs} [ListHyps hyps hs]`, `hs` a datum of the generator) for the flat case distinction; the
  library statement is recovered for sets given by a list.
* The two inductions over the factors (`prodMagHighLaw`, `prodMagBasisLaw`) use the explicit
  chain of suffixes `reconSuffix` of `Arith/ProdLawsRecon.lean` in place of
  `exists_suffix_chain`.
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `prodMagRes_resHighTwo_derivesEach` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming; the generator
takes the common width `a` of the two hypotheses as a datum (it reads both widths through it). -/
def prodMagRes_resHighTwo.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → ℕ → ℕ → ℕ → List (Derivation V) →
         List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (q : ℕ) (X : BitSeq V) (a W W' m M e D t : ℕ),
        1 ≤ q → a ≤ W → a ≤ W' → W ≤ m → W' ≤ m → q ≤ m → BitSeq.Bounded X W M e →
        BitSeq.Bounded X W' M e → e + 10 ≤ D → RealizesEach π₁ hyps D t (BitSeq.zeroSeqs X a W) →
        RealizesEach π₂ hyps D t (BitSeq.zeroSeqs X a W') →
          RealizesEach (ρ V q X a W W' π₁ π₂) hyps D (c * ((m + 1) * (M + t + 1)) ^ c)
            (BitSeq.eqSeqs (resIs q X W) (resIs q X W') q)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, hH⟩ := resHighLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ hyps q X a W W' m M e D t hq
      haW haW' hWm hWm' hqm hX hX' hD h₁ h₂ => ?main⟩
    case main =>
      /-- All sizes are expressed in $m$ and in $M_1=M+t$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      /-- $([X]^W_q=r)\Leftrightarrow([X]^a_q=r)$ and the same for $W'$. -/
      have s₁ := ((hH q X a W M e hq haW hX).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (M' := M₁) (by omega) (by omega))).apply (r := m) hD
          ((prodMagRes_length_resHighLaw_hyps q X a W).trans hWm)
          (h₁.mono_bounds le_rfl (by omega : t ≤ M₁))
      have s₂ := ((hH q X a W' M e hq haW' hX').of_le le_rfl
          (polyBound_mono (n' := 2 * m) (M' := M₁) (by omega) (by omega))).apply (r := m) hD
          ((prodMagRes_length_resHighLaw_hyps q X a W').trans hWm')
          (h₂.mono_bounds le_rfl (by omega : t ≤ M₁))
      have fin := s₁.eqSeqs_trans s₂.eqSeqs_symm
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagRes_resHighTwo.pack`. -/
def prodMagRes_resHighTwo.gen (τ : TautFam) (V : Type u) [DecidableEq V] (q : ℕ) (X : BitSeq V)
    (a W W' : ℕ) (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (prodMagRes_resHighTwo.pack τ).1 V q X a W W' π₁ π₂

/-- `prodMagRes_resHighTwo_derivesEach` with the generator named. -/
@[blueprint "uni:prodmagres-reshightwo-realized"
  (statement := /-- The statement `prodMagRes\_resHighTwo\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagRes_resHighTwo_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (q : ℕ) (X : BitSeq V) (a W W' m M e D t : ℕ),
      1 ≤ q → a ≤ W → a ≤ W' → W ≤ m → W' ≤ m → q ≤ m → BitSeq.Bounded X W M e →
      BitSeq.Bounded X W' M e → e + 10 ≤ D → RealizesEach π₁ hyps D t (BitSeq.zeroSeqs X a W) →
      RealizesEach π₂ hyps D t (BitSeq.zeroSeqs X a W') →
        RealizesEach (prodMagRes_resHighTwo.gen τ V q X a W W' π₁ π₂) hyps D
          (c * ((m + 1) * (M + t + 1)) ^ c) (BitSeq.eqSeqs (resIs q X W) (resIs q X W') q) :=
  (prodMagRes_resHighTwo.pack τ).2 hτ

/-- The statement of the library, `prodMagRes_resHighTwo_derivesEach`, from the pack. -/
theorem prodMagRes_resHighTwo' :
    type_of% @TC0SubExp.ArithImpl.prodMagRes_resHighTwo_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := prodMagRes_resHighTwo_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps q X a W W' m M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨_, h10'⟩ := h10.exists_realizesEach
  obtain ⟨_, h11'⟩ := h11.exists_realizesEach
  exact (hc hyps q X a W W' m M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10' h11').derivesEach

/-- `prodMagRes_umulHigh_derivesEach` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def prodMagRes_umulHigh.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → ℕ → ℕ →
         List (Derivation V) → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
        (b K : ℕ) (F Z : BitSeq V) (a B n m M e D t : ℕ),
        1 ≤ b → K ≤ 2 ^ b → a ≤ K → n ≤ m → K ≤ m → 2 ^ b ≤ m →
        (∀ i, (F i).size ≤ M ∧ (F i).depth ≤ e) → (∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e) →
        e + 43 ≤ D → RealizesEach π₁ hyps D t (BitSeq.zeroSeqs F a K) →
        RealizesEach π₂ hyps D t (BitSeq.zeroSeqs Z B n) →
          RealizesEach (ρ V b K F Z a B n π₁ π₂) hyps D (c * ((m + 1) * (M + t + 1)) ^ c)
            (BitSeq.zeroSeqs (umulB b K F Z) (a + B) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hW⟩ := umulWidthLaw_realized hτ hκ
    obtain ⟨c₂, hHi⟩ := umulHighLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ hyps b K F Z a B n m M e D t hb
      hK haK hnm hKm hbm hF hZ hD h₁ h₂ => ?main⟩
    case main =>
      /-- All sizes are expressed in $m$ and in $M_1=M+t$; $b_0=b(a)$ is the block length for
      $a$ partial products. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hb0 := one_le_sumBlock a
      have hb1 := le_two_pow_sumBlock a
      have hb2 := two_pow_sumBlock_le a
      /-- $\mathrm{umul}_{b,K}(F,Z)\equiv_n\mathrm{umul}_{b_0,a}(F,Z)$: the bits $a\le i<K$ of
      $F$ are false. -/
      have s₁ := ((hW (sumBlock a) b a K F Z n M e hb0 hb haK hb1 hK (fun i _ => hF i)
        (fun i _ => hZ i)).of_le le_rfl
          (polyBound_mono (n' := 5 * m + 2) (M' := M₁) (by omega) (by omega))).apply
          (hyps := hyps) (D := D) (r := m) (by omega)
          ((mulSigned_length_umulWidthLaw_hyps _ _ _ _ _ _ _).trans hKm)
          (h₁.mono_bounds le_rfl (by omega : t ≤ M₁))
      /-- $\mathrm{umul}_{b_0,a}(F,Z)$ has no bits from $a+B$ on. -/
      have s₂ := ((hHi (sumBlock a) a F Z B n M e hb0 hb1 (fun i _ => hF i)
        (fun i _ => hZ i)).of_le le_rfl
          (polyBound_mono (n' := 5 * m + 2) (M' := M₁) (by omega) (by omega))).apply
          (hyps := hyps) (D := D) (r := m) (by omega)
          ((mulSigned_length_umulHighLaw_hyps _ _ _ _ _ _).trans hnm)
          (h₂.mono_bounds le_rfl (by omega : t ≤ M₁))
      have fin := s₁.zeroSeqs_of_eqSeqs_zeroSeqs s₂
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagRes_umulHigh.pack`. -/
def prodMagRes_umulHigh.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b K : ℕ)
    (F Z : BitSeq V) (a B n : ℕ) (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (prodMagRes_umulHigh.pack τ κ).1 V b K F Z a B n π₁ π₂

/-- `prodMagRes_umulHigh_derivesEach` with the generator named. -/
@[blueprint "uni:prodmagres-umulhigh-realized"
  (statement := /-- The statement `prodMagRes\_umulHigh\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagRes_umulHigh_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (b K : ℕ) (F Z : BitSeq V) (a B n m M e D t : ℕ),
      1 ≤ b → K ≤ 2 ^ b → a ≤ K → n ≤ m → K ≤ m → 2 ^ b ≤ m →
      (∀ i, (F i).size ≤ M ∧ (F i).depth ≤ e) → (∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e) →
      e + 43 ≤ D → RealizesEach π₁ hyps D t (BitSeq.zeroSeqs F a K) →
      RealizesEach π₂ hyps D t (BitSeq.zeroSeqs Z B n) →
        RealizesEach (prodMagRes_umulHigh.gen τ κ V b K F Z a B n π₁ π₂) hyps D
          (c * ((m + 1) * (M + t + 1)) ^ c) (BitSeq.zeroSeqs (umulB b K F Z) (a + B) n) :=
  (prodMagRes_umulHigh.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodMagRes_umulHigh_derivesEach`, from the pack. -/
theorem prodMagRes_umulHigh' :
    type_of% @TC0SubExp.ArithImpl.prodMagRes_umulHigh_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodMagRes_umulHigh_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b K F Z a B n m M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨_, h10'⟩ := h10.exists_realizesEach
  obtain ⟨_, h11'⟩ := h11.exists_realizesEach
  exact (hc hyps b K F Z a B n m M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10' h11').derivesEach

/-- `prodMagRes_zeroSeqs_extend` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a pack
without a constant. The generator reads the bits below the horizon from the given list and derives
the bits beyond it (the formula `⊥`) by one rule. -/
def prodMagRes_zeroSeqs_extend.pack :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → ℕ → List (BitSeq V) → ℕ → ℕ →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ : List (Derivation V)} [DecidableEq V]
        (qs : List ℕ) (W : ℕ) (Zs : List (BitSeq V)) {a D t : ℕ} (K : ℕ) (_ : 1 ≤ D)
        (_ : RealizesEach π₁ hyps D t (BitSeq.zeroSeqs (prodMagW qs W Zs) a (reconBits qs))),
          RealizesEach (ρ V qs W Zs a K π₁) hyps D (t + 2) (BitSeq.zeroSeqs (prodMagW qs W Zs) a K)
    } :=
  ⟨fun V _ qs _ _ a K π₁ => (List.range' a (K - a)).map fun i =>
      if i < reconBits qs then (π₁.drop (i - a)).headD []
      else rule₀Le.gen ([(Formula.bot : Formula V)] ⟹ []),
    fun {V hyps π₁} _ qs W Zs {a D t} K hD h => RealizesEach.zeroSeqs fun i hai _ => by
      by_cases hin : i < reconBits qs
      · simp only [hin, ↓reduceIte]
        exact (h.zeroSeqs_bit hai hin).mono_bounds le_rfl (by omega)
      · simp only [hin, ↓reduceIte]
        rw [prodMagRes_prodMagW_of_le qs W Zs (not_lt.1 hin)]
        exact (Realizes.bot_nil.mono_depth (d' := D)).mono_bounds le_rfl (by omega)⟩

/-- The generator of `prodMagRes_zeroSeqs_extend.pack`. -/
def prodMagRes_zeroSeqs_extend.gen (V : Type u) [DecidableEq V] (qs : List ℕ) (W : ℕ)
    (Zs : List (BitSeq V)) (a K : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (prodMagRes_zeroSeqs_extend.pack).1 V qs W Zs a K π₁

/-- `prodMagRes_zeroSeqs_extend` with the generator named. -/
@[blueprint "uni:prodmagres-zeroseqs-extend-realized"
  (statement := /-- The statement `prodMagRes\_zeroSeqs\_extend` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagRes_zeroSeqs_extend_realizesEach {V : Type u} {hyps : Set (Sequent V)}
    {π₁ : List (Derivation V)} [DecidableEq V] (qs : List ℕ) (W : ℕ) (Zs : List (BitSeq V))
    {a D t : ℕ} (K : ℕ) (hD : 1 ≤ D)
    (h : RealizesEach π₁ hyps D t (BitSeq.zeroSeqs (prodMagW qs W Zs) a (reconBits qs))) :
    RealizesEach (prodMagRes_zeroSeqs_extend.gen V qs W Zs a K π₁) hyps D (t + 2)
      (BitSeq.zeroSeqs (prodMagW qs W Zs) a K) :=
  (prodMagRes_zeroSeqs_extend.pack).2 qs W Zs K hD h

/-- The statement of the library, `prodMagRes_zeroSeqs_extend`, from the pack. -/
theorem prodMagRes_zeroSeqs_extend' :
    type_of% @TC0SubExp.ArithImpl.prodMagRes_zeroSeqs_extend.{u} := by
  classical
  intro V hyps qs W Zs a D t K hD h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((prodMagRes_zeroSeqs_extend_realizesEach) qs W Zs K hD h').derivesEach

/-- `prodMagRes_mulInd_derivesEach` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. The flat case
distinction needs the hypotheses as a list (`ListHyps hyps hs`, the list `hs` is a datum of the
generator), and the generator takes the widths `a`, `B` of the two hypotheses (the law of the
residue of a product is used at them). -/
def prodMagRes_mulInd.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List (Sequent V) → ℕ → ℕ → ℕ → BitSeq V → BitSeq V →
         ℕ → ℕ → ℕ → List (Derivation V) → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) {hs : List (Sequent V)} [ListHyps hyps hs]
        (q b K : ℕ) (F Z : BitSeq V) (a B n m M e D t : ℕ),
        1 ≤ q → 1 ≤ b → K ≤ 2 ^ b → a + B < n → n ≤ m → K ≤ m → 2 ^ b ≤ m → q ≤ m →
        (∀ i, (F i).size ≤ M ∧ (F i).depth ≤ e) → (∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e) →
        e + 46 ≤ D → RealizesEach π₁ hyps D t (BitSeq.zeroSeqs F a K) →
        RealizesEach π₂ hyps D t (BitSeq.zeroSeqs Z B n) →
          RealizesEach (ρ V hs q b K F Z a B n π₁ π₂) hyps D (c * ((m + 1) * (M + t + 1)) ^ c)
            (BitSeq.eqSeqs (mulInd q (resIs q F K) (resIs q Z n))
              (resIs q (umulB b K F Z) n) q)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hRM⟩ := resMulLaw_realized hτ hκ
    obtain ⟨c₂, hOH⟩ := modOneHotLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ hyps _ _ q b K F Z a B n m M
      e D t hq hb hK hab hnm hKm hbm hqm hF hZ hD h₁ h₂ => ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hF₁ : ∀ i, (F i).size ≤ M₁ ∧ (F i).depth ≤ e := fun i => bdd_mono (hF i)
      have hZ₁ : ∀ i, (Z i).size ≤ M₁ ∧ (Z i).depth ≤ e := fun i => bdd_mono (hZ i)
      have bU := prodMagRes_umulB_bdd (b := b) (K := K) (n := n) hF₁ hZ₁ hKm hbm hnm
      obtain ⟨R, hR⟩ : ∃ R, R = indResIsSize m M₁ +
          indResIsSize m (umulRingSize m (2 * M₁ + 1)) := ⟨_, rfl⟩
      have bRF : ∀ r < q, (resIs q F K r).size ≤ R ∧ (resIs q F K r).depth ≤ e + 16 :=
        fun r _ => bdd_mono (size_depth_resIs_le hq (fun i _ => hF₁ i) hKm hqm r)
      have bRZ : ∀ r < q, (resIs q Z n r).size ≤ R ∧ (resIs q Z n r).depth ≤ e + 16 :=
        fun r _ => bdd_mono (size_depth_resIs_le hq (fun i _ => hZ₁ i) hnm hqm r)
      have bRU : ∀ r < q, (resIs q (umulB b K F Z) n r).size ≤ R ∧
          (resIs q (umulB b K F Z) n r).depth ≤ e + 16 :=
        fun r _ => bdd_mono (size_depth_resIs_le hq bU hnm hqm r)
      have bmul : ∀ r < q,
          (mulInd q (resIs q F K) (resIs q Z n) r).size ≤ m * (m * (2 * R + 1)) + 1 + R ∧
            (mulInd q (resIs q F K) (resIs q Z n) r).depth ≤ D := fun r _ =>
        bdd_mono (size_depth_mulInd_le bRF bRZ r)
          ((Nat.add_le_add_right (Nat.mul_le_mul hqm (Nat.mul_le_mul_right _ hqm)) 1).trans
            (Nat.le_add_right _ _)) (by omega)
      have lines := ((hRM q b K F Z a B n M₁ e hq hb hK hab (fun i _ => hF₁ i) hZ₁).of_le le_rfl
        (polyBound_mono (n' := 4 * m) (M' := M₁) (by omega) le_rfl)).apply (hyps := hyps)
        (D := D) (r := 2 * m) hD
        ((prodMagRes_length_resMulLaw_hyps q b K F Z a B n).trans (by omega))
        ((h₁.mono_bounds le_rfl (by omega : t ≤ M₁)).append
          (h₂.mono_bounds le_rfl (by omega : t ≤ M₁)))
      have hlen : ∀ (X : BitSeq V) (k : ℕ), k ≤ m → (modList q X k).length + q ≤ m * m + m :=
        fun X k hk => Nat.add_le_add ((length_modList_le hq X k).trans
          (Nat.mul_le_mul hk ((Nat.sub_le _ _).trans hqm))) hqm
      have oneF := ((hOH q (modList q F K) M₁ e hq
          (prodMagRes_modList_bdd q fun i _ => hF₁ i)).of_le
          (d' := D) (by omega) (polyBound_mono (n' := m * m + m) (hlen F K hKm) le_rfl)).apply_nil
          (hyps := hyps) rfl
      have oneZ := ((hOH q (modList q Z n) M₁ e hq
          (prodMagRes_modList_bdd q fun i _ => hZ₁ i)).of_le
          (d' := D) (by omega) (polyBound_mono (n' := m * m + m) (hlen Z n hnm) le_rfl)).apply_nil
          (hyps := hyps) rfl
      have oneU := ((hOH q (modList q (umulB b K F Z) n) (umulRingSize m (2 * M₁ + 1)) (e + 12) hq
          (prodMagRes_modList_bdd q bU)).of_le (d' := D) (by omega)
          (polyBound_mono (n' := m * m + m) (hlen _ n hnm) le_rfl)).apply_nil (hyps := hyps) rfl
      have fin := RealizesEach.by_cases_oneHot₂_decSeq (resIs q F K) (resIs q Z n) oneF oneZ
        (fun r hr => (bRF r hr).1) (fun r hr => (bRZ r hr).1) hq hq hqm hqm
        fun a₀ ha s hs sa sb =>
          have hH' : hyps ⊆ insert ([] ⟹ [resIs q Z n s])
              (insert ([] ⟹ [resIs q F K a₀]) hyps) :=
            (Set.subset_insert _ _).trans (Set.subset_insert _ _)
          have c1 := ((sa a₀ ha).of_decSeq_pos rfl).cut_append_le (Γ₁ := []) (Δ₁ := [])
            (Γ₂ := [resIs q Z n s]) (Δ₂ := [resIs q (umulB b K F Z) n (a₀ * s % q)])
            ((lines.mono_hyps hH').realizes_lookup
              (prodMagRes_mem_resMulLaw_concl b K F Z a B n ha hs))
          have c2 := ((sb s hs).of_decSeq_pos rfl).cut_append_le (Γ₁ := []) (Δ₁ := [])
            (Γ₂ := []) (Δ₂ := [resIs q (umulB b K F Z) n (a₀ * s % q)]) c1
          RealizesEach.eqSeqs (X := mulInd q (resIs q F K) (resIs q Z n))
            (Y := resIs q (umulB b K F Z) n) (n := q) fun r hr =>
              RealizesEach.iffSeqs_of_decSeq
                (Realizes.decSeq_mulInd (m := m) (M := R) (e := e + 16) r sa sb ha hs bRF bRZ hqm
                  (by omega))
                ((oneU.mono_hyps hH').oneHot_decSeq c2 (Nat.mod_lt _ hq) hr)
                eq_comm (bmul r hr) (bdd_mono (bRU r hr))
      subst hR
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagRes_mulInd.pack`. -/
def prodMagRes_mulInd.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (hs : List (Sequent V)) (q b K : ℕ) (F Z : BitSeq V) (a B n : ℕ)
    (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (prodMagRes_mulInd.pack τ κ).1 V hs q b K F Z a B n π₁ π₂

/-- `prodMagRes_mulInd_derivesEach` with the generator named (hypotheses given by a list). -/
@[blueprint "uni:prodmagres-mulind-realized"
  (statement := /-- The statement `prodMagRes\_mulInd\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters (for a set of
    hypotheses given by a list). -/)]
theorem prodMagRes_mulInd_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) {hs : List (Sequent V)} [ListHyps hyps hs]
      (q b K : ℕ) (F Z : BitSeq V) (a B n m M e D t : ℕ),
      1 ≤ q → 1 ≤ b → K ≤ 2 ^ b → a + B < n → n ≤ m → K ≤ m → 2 ^ b ≤ m → q ≤ m →
      (∀ i, (F i).size ≤ M ∧ (F i).depth ≤ e) → (∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e) →
      e + 46 ≤ D → RealizesEach π₁ hyps D t (BitSeq.zeroSeqs F a K) →
      RealizesEach π₂ hyps D t (BitSeq.zeroSeqs Z B n) →
        RealizesEach (prodMagRes_mulInd.gen τ κ V hs q b K F Z a B n π₁ π₂) hyps D
          (c * ((m + 1) * (M + t + 1)) ^ c)
          (BitSeq.eqSeqs (mulInd q (resIs q F K) (resIs q Z n)) (resIs q (umulB b K F Z) n) q) :=
  (prodMagRes_mulInd.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodMagRes_mulInd_derivesEach`, from the pack, for a set of
hypotheses given by a list. -/
theorem prodMagRes_mulInd' : ∃ c : ℕ, ∀ {V : Type u} (hs : List (Sequent V))
    (q b K : ℕ) (F Z : BitSeq V) (a B n m M e D t : ℕ), 1 ≤ q → 1 ≤ b → K ≤ 2 ^ b →
    a + B < n → n ≤ m → K ≤ m → 2 ^ b ≤ m → q ≤ m →
    (∀ i, (F i).size ≤ M ∧ (F i).depth ≤ e) → (∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e) →
    e + 46 ≤ D → DerivesEach {P | P ∈ hs} D t (BitSeq.zeroSeqs F a K) →
    DerivesEach {P | P ∈ hs} D t (BitSeq.zeroSeqs Z B n) →
    DerivesEach {P | P ∈ hs} D (c * ((m + 1) * (M + t + 1)) ^ c)
      (BitSeq.eqSeqs (mulInd q (resIs q F K) (resIs q Z n))
        (resIs q (umulB b K F Z) n) q) := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodMagRes_mulInd_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hs q b K F Z a B n m M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  obtain ⟨_, h12'⟩ := h12.exists_realizesEach
  obtain ⟨_, h13'⟩ := h13.exists_realizesEach
  exact (hc {P | P ∈ hs} q b K F Z a B n m M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12'
    h13').derivesEach

/-- `prodMagRes_resProd_derivesEach` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming (the family of
the indicator laws by `realizesEach_flatMap`); the generator takes the width `a` of the hypotheses
as a datum. -/
def prodMagRes_resProd.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → ℕ → ℕ → ℕ → ℕ → List (BitSeq V) →
         List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
        (qs : List ℕ) (W K a q : ℕ) (Zs : List (BitSeq V)) (m M e D t : ℕ),
        CRT.IsBasis qs → q ∈ qs → a ≤ K → a ≤ reconBits qs → reconParam qs ≤ m → W ≤ m → K ≤ m →
        Zs.length ≤ m → (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → e + 56 ≤ D →
        RealizesEach π₁ hyps D t (BitSeq.zeroSeqs (prodMagW qs W Zs) a (reconBits qs)) →
          RealizesEach (ρ V qs W K a q Zs π₁) hyps D (c * ((m + 1) * (M + t + 1)) ^ c)
            (BitSeq.eqSeqs (resIs q (prodMagW qs W Zs) K) (prodRes q (Zs.map fun Y => resIs q Y W))
              q)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hT⟩ := prodMagRes_resHighTwo_realizesEach.{u} hτ
    obtain ⟨c₂, hRR⟩ := reconResLaw_realized hτ hκ
    obtain ⟨c₃, hPO⟩ := prodResOneHotLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps qs W K a q Zs m M e D t hqs
      hq haK han hm hWm hKm hl hbd hD h₁ => ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
      obtain ⟨hn, hlen, hmem, -⟩ := reconParam_bounds hpos
      have hbd₁ : ∀ Y ∈ Zs, BitSeq.Bounded Y W M₁ e := fun Y hY i _ => bdd_mono (hbd Y hY i)
      have bF : ∀ i, (prodMagW qs W Zs i).size ≤ prodMagResFSize m M₁ ∧
          (prodMagW qs W Zs i).depth ≤ e + 32 :=
        fun i => prodMagRes_prodMagW_bdd hpos hm hWm hl hbd₁ i
      have bρ : ∀ q' ∈ qs, ∀ r < q',
          (prodRes q' (Zs.map fun Y => resIs q' Y W) r).size ≤
              indProdResSize m (indResIsSize m M₁) ∧
            (prodRes q' (Zs.map fun Y => resIs q' Y W) r).depth ≤ e + 10 :=
        fun q' hq' r _ =>
          prodMagRes_prodRes_bdd (hpos q' hq') ((hmem q' hq').trans hm) hWm hl hbd₁ r
      have s₁ := hT hyps q (prodMagW qs W Zs) a K (reconBits qs) m (prodMagResFSize m M₁)
        (e + 32) D (M₁ + 2) (hpos q hq) haK han hKm (hn.trans hm) ((hmem q hq).trans hm)
        (fun i _ => bF i) (fun i _ => bF i) (by omega)
        (prodMagRes_zeroSeqs_extend_realizesEach qs W Zs K (by omega)
          (h₁.mono_bounds le_rfl (by omega : t ≤ M₁)))
        (h₁.mono_bounds le_rfl (by omega : t ≤ M₁ + 2))
      have hone := realizesEach_flatMap (hyps := hyps) (d := D)
        (s := c₃ * ((2 * m + 1) * (indResIsSize m M₁ + 1)) ^ c₃) qs
        (F := fun q' => oneHotSeqs (prodRes q' (Zs.map fun Y => resIs q' Y W)) q')
        fun q' hq' => by
          have hq'm : q' ≤ m := (hmem q' hq').trans hm
          exact ((hPO q' (Zs.map fun Y => resIs q' Y W) (indResIsSize m M₁) (e + 4)
            (hqs.prime q' hq')
            (fun ρ hρ r _ => by
              obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hρ
              exact size_depth_resIs_le (hpos q' hq') (hbd₁ Y hY) hWm hq'm r)).of_le (d' := D)
            (by omega)
            (polyBound_mono (n' := 2 * m) (by rw [List.length_map]; omega) le_rfl)).apply_nil
            rfl
      have s₂ := ((hRR qs (fun q' => prodRes q' (Zs.map fun Y => resIs q' Y W)) q
          (indProdResSize m (indResIsSize m M₁)) (e + 10) hqs hq bρ).of_le le_rfl
          (polyBound_mono (n' := m) hm le_rfl)).apply (r := m * (m * m + 1)) (by omega)
          ((length_flatMap_oneHotSeqs_le qs _ fun q' hq' => (hmem q' hq').trans hm).trans
            (Nat.mul_le_mul_right _ (hlen.trans hm)))
          hone
      have fin := s₁.eqSeqs_trans s₂
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagRes_resProd.pack`. -/
def prodMagRes_resProd.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (qs : List ℕ) (W K a q : ℕ) (Zs : List (BitSeq V)) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (prodMagRes_resProd.pack τ κ).1 V qs W K a q Zs π₁

/-- `prodMagRes_resProd_derivesEach` with the generator named. -/
@[blueprint "uni:prodmagres-resprod-realized"
  (statement := /-- The statement `prodMagRes\_resProd\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagRes_resProd_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (qs : List ℕ) (W K a q : ℕ) (Zs : List (BitSeq V)) (m M e D t : ℕ),
      CRT.IsBasis qs → q ∈ qs → a ≤ K → a ≤ reconBits qs → reconParam qs ≤ m → W ≤ m → K ≤ m →
      Zs.length ≤ m → (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → e + 56 ≤ D →
      RealizesEach π₁ hyps D t (BitSeq.zeroSeqs (prodMagW qs W Zs) a (reconBits qs)) →
        RealizesEach (prodMagRes_resProd.gen τ κ V qs W K a q Zs π₁) hyps D
          (c * ((m + 1) * (M + t + 1)) ^ c)
          (BitSeq.eqSeqs (resIs q (prodMagW qs W Zs) K)
            (prodRes q (Zs.map fun Y => resIs q Y W)) q) :=
  (prodMagRes_resProd.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodMagRes_resProd_derivesEach`, from the pack. -/
theorem prodMagRes_resProd' : type_of% @TC0SubExp.ArithImpl.prodMagRes_resProd_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodMagRes_resProd_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps qs W K a q Zs m M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨_, h11'⟩ := h11.exists_realizesEach
  exact (hc hyps qs W K a q Zs m M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11').derivesEach

/-- `prodMagResLaw_derivable` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def prodMagResLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → ℕ → ℕ → ℕ → ℕ → BitSeq V → List (BitSeq V) → ℕ →
         ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V)
        (Zs : List (BitSeq V)) (N q M e : ℕ),
        CRT.IsBasis qs → q ∈ qs → 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b →
        Zs.length * B + 1 ≤ K → B ≤ W → max W (reconBits qs) ≤ N →
        (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
          (prodMagResLaw qs W b K B Z Zs N q).Realized (ρ V qs W b K B Z Zs N q) (e + 80)
            (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hMul⟩ := prodMagRes_mulInd_realizesEach hτ hκ
    obtain ⟨c₂, hRF⟩ := prodMagRes_resProd_realizesEach hτ hκ
    obtain ⟨c₃, hT⟩ := prodMagRes_resHighTwo_realizesEach.{u} hτ
    obtain ⟨c₄, hUH⟩ := prodMagRes_umulHigh_realizesEach hτ hκ
    obtain ⟨c₅, hOH⟩ := modOneHotLaw_realized hτ
    obtain ⟨c₆, hPC⟩ := prodResConsLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs W b K B Z Zs N q M e hqs hq hQ
      hb hK hjK hBW hN hbd => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W + K + 2 ^ b + Zs.length := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
      obtain ⟨hn, -, hmem, -⟩ := reconParam_bounds hpos
      have hq0 : 0 < q := hpos q hq
      have hqm : q ≤ m := (hmem q hq).trans (by omega)
      have hn2 := add_two_le_reconBits hQ
      have hn0 := prodMagRes_le_clog hQ
      have hn0n : Nat.clog 2 qs.prod ≤ reconBits qs := by
        unfold reconBits
        omega
      have hjB : (Zs.length + 1) * B = Zs.length * B + B := by rw [Nat.add_mul, Nat.one_mul]
      have hnm : reconBits qs ≤ m := by omega
      have hNW : W ≤ N := (le_max_left _ _).trans hN
      have hNn : reconBits qs ≤ N := (le_max_right _ _).trans hN
      let H : Set (Sequent V) := {H | H ∈ (prodMagResLaw qs W b K B Z Zs N q).hyps}
      obtain ⟨S, hS⟩ : ∃ S, S = M + prodMagResFSize m M := ⟨_, rfl⟩
      obtain ⟨C, hC⟩ : ∃ C, C = indProdResSize m (indResIsSize m M) + indResIsSize m S :=
        ⟨_, rfl⟩
      have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e :=
        fun Y hY => hbd Y (List.mem_cons_of_mem _ hY)
      have bZ₀ : ∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e := hbd Z List.mem_cons_self
      have bF : ∀ i, (prodMagW qs W Zs i).size ≤ S ∧ (prodMagW qs W Zs i).depth ≤ e + 32 :=
        fun i => bdd_mono (prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos (by omega)
          (by omega) (by omega) (fun Y hY i _ => hbdZs Y hY i) i)
      have bZ : ∀ i, (Z i).size ≤ S ∧ (Z i).depth ≤ e + 32 := fun i => bdd_mono (bZ₀ i)
      have bU := prodMagRes_umulB_bdd (b := b) (K := K) (n := reconBits qs) (m := m) bF bZ
        (by omega) (by omega) hnm
      have hF := (RealizesEach.zeroSeqs_of_hyps (hyps := H)
        (X := prodMagW qs W Zs) (a := Zs.length * B + 1) (b := reconBits qs)
        (fun P hP => List.mem_append_left _ hP)
        (fun i _ _ => bF i)).mono_depth (d' := e + 80)
      have hZN := (RealizesEach.zeroSeqs_of_hyps (hyps := H) (X := Z) (a := B) (b := N)
        (fun P hP => List.mem_append_right _ hP)
        (fun i _ _ => bZ i)).mono_depth (d' := e + 80)
      have hFK := prodMagRes_zeroSeqs_extend_realizesEach qs W Zs K (by omega) hF
      have hZn := (hZN.zeroSeqs_mono le_rfl hNn).mono_bounds le_rfl
        (by omega : S + 1 ≤ S + 1 + 2)
      have c_mul := hMul H q b K (prodMagW qs W Zs) Z (Zs.length * B + 1) B (reconBits qs) m S
        (e + 32) (e + 80) (S + 1 + 2) hq0 hb hK (by omega) hnm (by omega) (by omega) hqm bF bZ
        (by omega) hFK hZn
      have c_F := hRF H qs W K (Zs.length * B + 1) q Zs m M e (e + 80) (S + 1) hqs hq hjK
        (by omega) (by omega) (by omega) (by omega) (by omega) hbdZs (by omega) hF
      have c_Z := hT H q Z B (reconBits qs) W m S (e + 32) (e + 80) (S + 1) hq0 (by omega) hBW
        hnm (by omega) hqm (fun i _ => bZ i) (fun i _ => bZ i) (by omega)
        (hZN.zeroSeqs_mono le_rfl hNn) (hZN.zeroSeqs_mono le_rfl hNW)
      have hUhigh := hUH H b K (prodMagW qs W Zs) Z (Zs.length * B + 1) B (reconBits qs) m S
        (e + 32) (e + 80) (S + 1 + 2) hb hK hjK hnm (by omega) (by omega) bF bZ (by omega) hFK
        hZn
      have c_U := hT H q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) (reconBits qs)
        (Nat.clog 2 qs.prod) m (umulRingSize m (2 * S + 1)) (e + 32 + 12) (e + 80) _ hq0 hn0n
        le_rfl hnm (by omega) hqm bU (bU.mono hn0n le_rfl le_rfl) (by omega)
        (hUhigh.zeroSeqs_mono (by omega) le_rfl)
        (RealizesEach.zeroSeqs (σ := fun _ => []) fun i h1 h2 => absurd h2 (not_lt.2 h1))
      have bπ : ∀ r < q, (prodRes q (Zs.map fun Y => resIs q Y W) r).size ≤ C ∧
          (prodRes q (Zs.map fun Y => resIs q Y W) r).depth ≤ e + 36 := fun r _ =>
        bdd_mono (prodMagRes_prodRes_bdd (m := m) (M := M) (e := e) hq0 hqm (by omega)
          (by omega) (fun Y hY i _ => hbdZs Y hY i) r)
      have bRF : ∀ r < q, (resIs q (prodMagW qs W Zs) K r).size ≤ C ∧
          (resIs q (prodMagW qs W Zs) K r).depth ≤ e + 36 := fun r _ =>
        bdd_mono (size_depth_resIs_le hq0 (fun i _ => bF i) (by omega) hqm r)
      have bRZ : ∀ k, k ≤ m → ∀ r < q, (resIs q Z k r).size ≤ C ∧
          (resIs q Z k r).depth ≤ e + 36 := fun k hk r _ =>
        bdd_mono (size_depth_resIs_le hq0 (fun i _ => bZ i) hk hqm r)
      have c_congr := RealizesEach.eqSeqs (hyps := H) (d := e + 80)
        (X := mulInd q (prodRes q (Zs.map fun Y => resIs q Y W)) (resIs q Z W))
        (Y := mulInd q (resIs q (prodMagW qs W Zs) K) (resIs q Z (reconBits qs))) (n := q)
        fun r _ =>
          RealizesEach.mulInd_congr (m := m) (M := C) (e := e + 36) r
            (fun a ha => c_F.eqSeqs_symm.eqSeqs_bit ha)
            (fun s hs => c_Z.eqSeqs_symm.eqSeqs_bit hs)
            bπ bRF (bRZ W (by omega)) (bRZ (reconBits qs) hnm) hqm (by omega)
      have oneZW := ((hOH q (modList q Z W) M e hq0
          (prodMagRes_modList_bdd q fun i _ => bZ₀ i)).of_le
          (d' := e + 80) (by omega)
          (polyBound_mono (n' := m * m + m)
            (Nat.add_le_add ((length_modList_le hq0 Z W).trans
              (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans hqm))) hqm) le_rfl)).apply_nil
          (hyps := H) rfl
      have c_cons := ((hPC q (resIs q Z W) (Zs.map fun Y => resIs q Y W) (indResIsSize m M) (e + 4)
          (hqs.prime q hq)
          (fun r _ => size_depth_resIs_le hq0 (fun i _ => bZ₀ i) (by omega) hqm r)
          (fun ρ hρ r _ => by
            obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hρ
            exact size_depth_resIs_le hq0 (fun i _ => hbdZs Y hY i) (by omega) hqm r)).of_le
          le_rfl (polyBound_mono (n' := 2 * m) (by rw [List.length_map]; omega) le_rfl)).apply
          (r := m * m + 1) (by omega)
          ((length_oneHotSeqs_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul hqm hqm) 1))
          oneZW
      have fin :=
        (((c_cons.eqSeqs_trans c_congr).eqSeqs_trans c_mul).eqSeqs_trans c_U).eqSeqs_symm
      subst hC
      subst hS
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagResLaw.pack`. -/
def prodMagResLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (W b K B : ℕ) (Z : BitSeq V) (Zs : List (BitSeq V)) (N q : ℕ) :
    List (Derivation V) :=
  (prodMagResLaw.pack τ κ).1 V qs W b K B Z Zs N q

/-- `prodMagResLaw_derivable` with the generator named. -/
@[blueprint "uni:prodmagreslaw-realized"
  (statement := /-- The statement `prodMagResLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagResLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V)
      (Zs : List (BitSeq V)) (N q M e : ℕ),
      CRT.IsBasis qs → q ∈ qs → 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b →
      Zs.length * B + 1 ≤ K → B ≤ W → max W (reconBits qs) ≤ N →
      (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (prodMagResLaw qs W b K B Z Zs N q).Realized (prodMagResLaw.gen τ κ V qs W b K B Z Zs N q)
          (e + 80) (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c) :=
  (prodMagResLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodMagResLaw_derivable`, from the pack. -/
theorem prodMagResLaw' : type_of% @TC0SubExp.ArithImpl.prodMagResLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodMagResLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V qs W b K B Z Zs N q M e h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact (hc qs W b K B Z Zs N q M e h1 h2 h3 h4 h5 h6 h7 h8 h9).derivable

/-- `prodMagStepLaw_derivable` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def prodMagStepLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → ℕ → ℕ → ℕ → ℕ → BitSeq V → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V)
        (Zs : List (BitSeq V)) (N M e : ℕ),
        CRT.IsBasis qs → 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b →
        Zs.length * B + 1 ≤ K → B ≤ W → max W (reconBits qs) ≤ N →
        (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
          (prodMagStepLaw qs W b K B Z Zs N).Realized (ρ V qs W b K B Z Zs N) (e + 120)
            (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hRes⟩ := prodMagResLaw_realized hτ hκ
    obtain ⟨c₂, hUH⟩ := prodMagRes_umulHigh_realizesEach hτ hκ
    obtain ⟨c₃, hLow⟩ := ultConstLowLaw_realized hτ
    obtain ⟨c₄, hUniq⟩ := reconUniqueLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs W b K B Z Zs N M e hqs hQ hb
      hK hjK hBW hN hbd => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W + K + 2 ^ b + Zs.length := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
      obtain ⟨hn, -, hmem, -⟩ := reconParam_bounds hpos
      have hn2 := add_two_le_reconBits hQ
      have hn0 := prodMagRes_le_clog hQ
      have hn0n : Nat.clog 2 qs.prod ≤ reconBits qs := by
        unfold reconBits
        omega
      have hjB : (Zs.length + 1) * B = Zs.length * B + B := by rw [Nat.add_mul, Nat.one_mul]
      have hnm : reconBits qs ≤ m := by omega
      have hNn : reconBits qs ≤ N := (le_max_right _ _).trans hN
      have hQlt : qs.prod < 2 ^ reconBits qs := by
        have h1 := four_mul_prod_le qs
        have h2 := hqs.prod_pos
        omega
      let H : Set (Sequent V) := {H | H ∈ (prodMagStepLaw qs W b K B Z Zs N).hyps}
      obtain ⟨S, hS⟩ : ∃ S, S = M + prodMagResFSize m M := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ : ∃ T, T = indResIsSize m (umulRingSize m (2 * S + 1)) +
          indProdResSize m (indResIsSize m M) := ⟨_, rfl⟩
      have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e :=
        fun Y hY => hbd Y (List.mem_cons_of_mem _ hY)
      have bZ₀ : ∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e := hbd Z List.mem_cons_self
      have bF : ∀ i, (prodMagW qs W Zs i).size ≤ S ∧ (prodMagW qs W Zs i).depth ≤ e + 32 :=
        fun i => bdd_mono (prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos (by omega)
          (by omega) (by omega) (fun Y hY i _ => hbdZs Y hY i) i)
      have bZ : ∀ i, (Z i).size ≤ S ∧ (Z i).depth ≤ e + 32 := fun i => bdd_mono (bZ₀ i)
      have bU := prodMagRes_umulB_bdd (b := b) (K := K) (n := reconBits qs) (m := m) bF bZ
        (by omega) (by omega) hnm
      have hF := (RealizesEach.zeroSeqs_of_hyps (hyps := H)
        (X := prodMagW qs W Zs) (a := Zs.length * B + 1) (b := reconBits qs)
        (fun P hP => List.mem_append_left _ hP)
        (fun i _ _ => bF i)).mono_depth (d' := e + 120)
      have hZN := (RealizesEach.zeroSeqs_of_hyps (hyps := H) (X := Z) (a := B) (b := N)
        (fun P hP => List.mem_append_right _ hP)
        (fun i _ _ => bZ i)).mono_depth (d' := e + 120)
      have hFK := prodMagRes_zeroSeqs_extend_realizesEach qs W Zs K (by omega) hF
      have hZn := (hZN.zeroSeqs_mono le_rfl hNn).mono_bounds le_rfl
        (by omega : S + 1 ≤ S + 1 + 2)
      have hUhigh := hUH H b K (prodMagW qs W Zs) Z (Zs.length * B + 1) B (reconBits qs) m S
        (e + 32) (e + 120) (S + 1 + 2) hb hK hjK hnm (by omega) (by omega) bF bZ (by omega) hFK
        hZn
      have hult := (((hLow (umulB b K (prodMagW qs W Zs) Z) ((Zs.length + 1) * B + 1) qs.prod
        (reconBits qs) (umulRingSize m (2 * S + 1)) (e + 32 + 12) hQ hQlt bU).of_le le_rfl
        (polyBound_mono (n' := m) hnm le_rfl)).apply (hyps := H) (D := e + 120) (r := m)
        (by omega) ((prodMagStep_length_ultConstLowLaw_hyps _ _ _ _).trans hnm)
        (hUhigh.zeroSeqs_mono (by omega) le_rfl)).head
      have huniq := ((hUniq qs (umulB b K (prodMagW qs W Zs) Z) (umulRingSize m (2 * S + 1))
          (e + 32 + 12) hqs bU).of_le le_rfl (polyBound_mono (n' := m) (by omega) le_rfl)).apply
          (r := m + 1) (by omega) ((prodMagStep_length_reconUniqueLaw_hyps qs _).trans (by omega))
          ((hUhigh.zeroSeqs_mono (by omega) le_rfl).append (RealizesEach.single hult))
      have hres : ∀ q ∈ qs, RealizesEach (prodMagResLaw.gen τ κ V qs W b K B Z Zs N q) H (e + 120)
          (c₁ * ((m + 1) * (M + 1)) ^ c₁)
          (BitSeq.eqSeqs (resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod))
            (prodRes q ((Z :: Zs).map fun Y => resIs q Y W)) q) := fun q hq => by
        have h := hRes qs W b K B Z Zs N q M e hqs hq hQ hb hK hjK hBW hN hbd
        rw [← hm] at h
        exact h.of_le (by omega) le_rfl
      have bρ : ∀ q ∈ qs, ∀ r < q,
          (resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) r).size ≤ T ∧
            (resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) r).depth ≤ e + 48 :=
        fun q hq r _ => bdd_mono (size_depth_resIs_le (m := m) (hpos q hq)
          (bU.mono hn0n le_rfl le_rfl) (by omega) ((hmem q hq).trans (by omega)) r)
      have bρ' : ∀ q ∈ qs, ∀ r < q,
          (prodRes q ((Z :: Zs).map fun Y => resIs q Y W) r).size ≤ T ∧
            (prodRes q ((Z :: Zs).map fun Y => resIs q Y W) r).depth ≤ e + 48 :=
        fun q hq r _ => bdd_mono (prodMagRes_prodRes_bdd (m := m) (M := M) (e := e) (hpos q hq)
          ((hmem q hq).trans (by omega)) (by omega)
          (by simp only [List.length_cons]; omega) (fun Y hY i _ => hbd Y hY i) r)
      have hcong := RealizesEach.reconSeq_congr qs (n := reconBits qs)
          (ρ := fun q => resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod))
          (ρ' := fun q => prodRes q ((Z :: Zs).map fun Y => resIs q Y W)) (m := m) (M := T)
          (e := e + 48) (fun q hq r hr => (hres q hq).eqSeqs_bit hr) bρ bρ' hpos (by omega)
          (by omega)
      have heq := hcong.eqSeqs_symm.eqSeqs_trans huniq
      have hz : RealizesEach _ H (e + 120) _
          (BitSeq.zeroSeqs (prodMagW qs W (Z :: Zs)) ((Zs.length + 1) * B + 1) (reconBits qs)) :=
        heq.zeroSeqs_of_eqSeqs_zeroSeqs (hUhigh.zeroSeqs_mono (by omega) le_rfl)
      have fin := heq.append hz
      subst hT
      subst hS
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagStepLaw.pack`. -/
def prodMagStepLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (W b K B : ℕ) (Z : BitSeq V) (Zs : List (BitSeq V)) (N : ℕ) :
    List (Derivation V) :=
  (prodMagStepLaw.pack τ κ).1 V qs W b K B Z Zs N

/-- `prodMagStepLaw_derivable` with the generator named. -/
@[blueprint "uni:prodmagsteplaw-realized"
  (statement := /-- The statement `prodMagStepLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagStepLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V)
      (Zs : List (BitSeq V)) (N M e : ℕ),
      CRT.IsBasis qs → 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b →
      Zs.length * B + 1 ≤ K → B ≤ W → max W (reconBits qs) ≤ N →
      (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (prodMagStepLaw qs W b K B Z Zs N).Realized (prodMagStepLaw.gen τ κ V qs W b K B Z Zs N)
          (e + 120) (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c) :=
  (prodMagStepLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodMagStepLaw_derivable`, from the pack. -/
theorem prodMagStepLaw' : type_of% @TC0SubExp.ArithImpl.prodMagStepLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodMagStepLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V qs W b K B Z Zs N M e h1 h2 h3 h4 h5 h6 h7 h8
  exact (hc qs W b K B Z Zs N M e h1 h2 h3 h4 h5 h6 h7 h8).derivable

/-- `prodMagHighLaw_derivable` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming, with the chain of
suffixes given explicitly (`reconSuffix`, `reconSuffix_succ`), so that the generator is a function
of the list. -/
def prodMagHighLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → ℕ → ℕ → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W B : ℕ) (Zs : List (BitSeq V))
        (N M e : ℕ),
        CRT.IsBasis qs → 2 ^ (Zs.length * B + 1) ≤ qs.prod → B ≤ W → max W (reconBits qs) ≤ N →
        (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
          (prodMagHighLaw qs W B Zs N).Realized (ρ V qs W B Zs N) (e + 120)
            (c * ((reconParam qs + W + Zs.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNil⟩ := prodMagNilLaw_realized.{u}
    obtain ⟨c₂, hStep⟩ := prodMagStepLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs W B Zs N M e hqs hQ hBW hN
      hbd => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W + Zs.length := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      let _ : Inhabited (BitSeq V) := ⟨BitSeq.zero⟩
      let Ys : ℕ → List (BitSeq V) := reconSuffix Zs
      obtain ⟨hY0, hYm, -, hsub, hlen⟩ := reconSuffix_spec Zs (Ys := Ys) rfl
      have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
      obtain ⟨hn, -, -, -⟩ := reconParam_bounds hpos
      have hn2 := add_two_le_reconBits hQ
      have hnm : reconBits qs ≤ m := by omega
      have hN' : max W (reconBits qs) ≤ m := max_le (by omega) hnm
      have hQ2 : 2 ≤ qs.prod := by
        have h1 : 2 ^ 1 ≤ 2 ^ (Zs.length * B + 1) := Nat.pow_le_pow_right two_pos (by omega)
        omega
      have hKj : ∀ t, t < Zs.length → ((Ys t).length + 1) * B + 1 ≤ Zs.length * B + 1 :=
        fun t ht => Nat.add_le_add_right (Nat.mul_le_mul_right B (by
          have := (hlen t).1
          omega)) 1
      have hKle : ∀ t, (Ys t).length * B + 1 ≤ Zs.length * B + 1 := fun t =>
        Nat.add_le_add_right (Nat.mul_le_mul_right B (hlen t).2) 1
      have bF : ∀ t i, (prodMagW qs W (Ys t) i).size ≤ prodMagResFSize m M ∧
          (prodMagW qs W (Ys t) i).depth ≤ e + 32 := fun t i =>
        prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos (by omega) (by omega)
          ((hlen t).2.trans (by omega)) (fun Y hY i _ => hbd Y (hsub t Y hY) i) i
      let H : Set (Sequent V) := {H | H ∈ (prodMagHighLaw qs W B Zs N).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.zeroSeqs (prodMagW qs W (Ys t)) ((Ys t).length * B + 1) (reconBits qs)
      have hline : ∀ t k, t ≤ k → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 120) _
          (BitSeq.zeroSeqs (prodMagW qs W (Ys t)) ((Ys t).length * B + 1) (reconBits qs)) :=
        fun t k htk => (RealizesEach.zeroSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩)
          (fun i _ _ => bF t i)).mono_depth
      have hZz : ∀ k, ∀ Z ∈ Zs, RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 120) (M + 1)
          (BitSeq.zeroSeqs Z B (max W (reconBits qs))) := fun k Z hZ =>
        (RealizesEach.zeroSeqs_of_hyps
          (fun S hS' => Or.inl (prodMagHigh_mem_prodFacHyps hZ hN hS'))
          (fun i _ _ => hbd Z hZ i)).mono_depth
      have h0 : RealizesEach _ H (e + 120) _ (Inv 0) :=
        ((((hNil V qs W hqs hQ2).apply_nil (hyps := H) rfl).mono_bounds (d' := e + 120)
          (by omega)
          (Nat.mul_le_mul_left c₁
            (Nat.pow_le_pow_left (show reconParam qs + 1 ≤ m + 1 by omega) c₁))
          ).zeroSeqs_of_eqSeqs_zeroSeqs
          (RealizesEach.zeroSeqs (a := 1) fun i hi _ =>
            (tallyVal_ofNat_false_realizes (prodMagHigh_testBit_one hi)).mono_depth
              (d' := e + 120))).of_eq
          (by
            change _ = BitSeq.zeroSeqs (prodMagW qs W (Ys 0)) ((Ys 0).length * B + 1)
              (reconBits qs)
            simp only [hY0, List.length_nil, Nat.zero_mul, Nat.zero_add])
      have hstep' : ∀ t, ∀ Z ∈ Zs, t < Zs.length →
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 120) _
            (BitSeq.zeroSeqs (prodMagW qs W (Z :: Ys t)) (((Ys t).length + 1) * B + 1)
              (reconBits qs)) :=
        fun t Z hZ ht =>
          (((hStep qs W (sumBlock ((Ys t).length * B + 1)) ((Ys t).length * B + 1) B Z (Ys t)
            (max W (reconBits qs)) M e hqs ((Nat.pow_le_pow_right two_pos (hKj t ht)).trans hQ)
            (one_le_sumBlock _) (le_two_pow_sumBlock _) le_rfl hBW le_rfl
            (List.forall_mem_cons.2 ⟨hbd Z hZ, fun Y hY => hbd Y (hsub t Y hY)⟩)).of_le le_rfl
            (polyBound_mono (n' := 5 * m + 2)
              (by
                have h1 := hKle t
                have h2 := two_pow_sumBlock_le ((Ys t).length * B + 1)
                have h3 := (hlen t).2
                omega) le_rfl)).apply (r := 2 * m) le_rfl
            ((prodMagHigh_length_prodMagStepLaw_hyps _ _ _ _ _ _ _ _).trans (by omega))
            ((hline t t le_rfl).append (hZz t Z hZ))).right
      have hstep : ∀ t < Zs.length,
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 120) _ (Inv (t + 1)) :=
        fun t ht => by
          obtain ⟨heq, hZ⟩ := reconSuffix_succ (Xs := Zs) (Ys := Ys) rfl ht
          exact (hstep' t _ hZ ht).of_eq (by
            change _ = BitSeq.zeroSeqs (prodMagW qs W (Ys (t + 1)))
              ((Ys (t + 1)).length * B + 1) (reconBits qs)
            conv_rhs => rw [heq]
            rw [List.length_cons])
      have hQ' : RealizesEach _ (H ∪ {S | ∃ j ≤ Zs.length, S ∈ Inv j}) (e + 120) _
          (BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs)) :=
        (hline Zs.length Zs.length le_rfl).of_eq (by rw [hYm])
      have fin := RealizesEach.of_invariant Inv Zs.length (ℓ := m)
        (fun t _ => (BitSeq.length_zeroSeqs _ _ _).le.trans (by omega)) h0 hstep hQ'
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show Zs.length ≤ m by omega)) _) _)
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `prodMagHighLaw.pack`. -/
def prodMagHighLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (W B : ℕ) (Zs : List (BitSeq V)) (N : ℕ) :
    List (Derivation V) :=
  (prodMagHighLaw.pack τ κ).1 V qs W B Zs N

/-- `prodMagHighLaw_derivable` with the generator named. -/
@[blueprint "uni:prodmaghighlaw-realized"
  (statement := /-- The statement `prodMagHighLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagHighLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W B : ℕ) (Zs : List (BitSeq V))
      (N M e : ℕ),
      CRT.IsBasis qs → 2 ^ (Zs.length * B + 1) ≤ qs.prod → B ≤ W → max W (reconBits qs) ≤ N →
      (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (prodMagHighLaw qs W B Zs N).Realized (prodMagHighLaw.gen τ κ V qs W B Zs N) (e + 120)
          (c * ((reconParam qs + W + Zs.length + 1) * (M + 1)) ^ c) :=
  (prodMagHighLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodMagHighLaw_derivable`, from the pack. -/
theorem prodMagHighLaw' : type_of% @TC0SubExp.ArithImpl.prodMagHighLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodMagHighLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V qs W B Zs N M e h1 h2 h3 h4 h5
  exact (hc qs W B Zs N M e h1 h2 h3 h4 h5).derivable

/-- `prodMagSuccLaw_derivable` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming (the hypotheses on
the old factors by `realizesEach_flatMap`). -/
def prodMagSuccLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → ℕ → ℕ → ℕ → ℕ → BitSeq V → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V)
        (Zs : List (BitSeq V)) (N M e : ℕ),
        CRT.IsBasis qs → 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b →
        Zs.length * B + 1 ≤ K → B ≤ W → max W (reconBits qs) ≤ N →
        (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
          (prodMagSuccLaw qs W b K B Z Zs N).Realized (ρ V qs W b K B Z Zs N) (e + 120)
            (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hHigh⟩ := prodMagHighLaw_realized hτ hκ
    obtain ⟨c₂, hStep⟩ := prodMagStepLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs W b K B Z Zs N M e hqs hQ hb
      hK hjK hBW hN hbd => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W + K + 2 ^ b + Zs.length := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
      obtain ⟨hn, -, -, -⟩ := reconParam_bounds hpos
      have hnm : reconBits qs ≤ m := by omega
      have hN' : max W (reconBits qs) ≤ m := max_le (by omega) hnm
      have hQ' : 2 ^ (Zs.length * B + 1) ≤ qs.prod :=
        (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right
          (Nat.mul_le_mul_right B (Nat.le_succ _)) 1)).trans hQ
      have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e :=
        fun Y hY => hbd Y (List.mem_cons_of_mem _ hY)
      let H : Set (Sequent V) := {H | H ∈ (prodMagSuccLaw qs W b K B Z Zs N).hyps}
      have hfac : ∀ Y ∈ Z :: Zs, RealizesEach _ H (e + 120) (M + 1)
          (BitSeq.zeroSeqs Y B (max W (reconBits qs))) := fun Y hY =>
        (RealizesEach.zeroSeqs_of_hyps (fun S hS' => prodMagHigh_mem_prodFacHyps hY hN hS')
          (fun i _ _ => hbd Y hY i)).mono_depth
      have hfacs : RealizesEach _ H (e + 120) (M + 1)
          (prodFacHyps Zs B (max W (reconBits qs))) :=
        realizesEach_flatMap Zs fun Y hY => hfac Y (List.mem_cons_of_mem _ hY)
      have hF := ((hHigh qs W B Zs (max W (reconBits qs)) M e hqs hQ' hBW le_rfl hbdZs).of_le
        le_rfl (polyBound_mono (n' := m) (by omega) le_rfl)).apply (hyps := H) (D := e + 120)
        (r := m * m) le_rfl
        ((prodMagHigh_length_prodFacHyps Zs B _).trans (Nat.mul_le_mul (by omega) hN')) hfacs
      have hstep := ((hStep qs W b K B Z Zs (max W (reconBits qs)) M e hqs hQ hb hK hjK hBW
        le_rfl hbd).of_le le_rfl (polyBound_mono (n' := m) hm.ge le_rfl)).apply (hyps := H)
        (D := e + 120) (r := 2 * m) le_rfl
        ((prodMagHigh_length_prodMagStepLaw_hyps _ _ _ _ _ _ _ _).trans (by omega))
        (hF.append (hfac Z List.mem_cons_self))
      have fin := hstep.left
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `prodMagSuccLaw.pack`. -/
def prodMagSuccLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (W b K B : ℕ) (Z : BitSeq V) (Zs : List (BitSeq V)) (N : ℕ) :
    List (Derivation V) :=
  (prodMagSuccLaw.pack τ κ).1 V qs W b K B Z Zs N

/-- `prodMagSuccLaw_derivable` with the generator named. -/
@[blueprint "uni:prodmagsucclaw-realized"
  (statement := /-- The statement `prodMagSuccLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagSuccLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V)
      (Zs : List (BitSeq V)) (N M e : ℕ),
      CRT.IsBasis qs → 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b →
      Zs.length * B + 1 ≤ K → B ≤ W → max W (reconBits qs) ≤ N →
      (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (prodMagSuccLaw qs W b K B Z Zs N).Realized (prodMagSuccLaw.gen τ κ V qs W b K B Z Zs N)
          (e + 120) (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c) :=
  (prodMagSuccLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodMagSuccLaw_derivable`, from the pack. -/
theorem prodMagSuccLaw' : type_of% @TC0SubExp.ArithImpl.prodMagSuccLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodMagSuccLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V qs W b K B Z Zs N M e h1 h2 h3 h4 h5 h6 h7 h8
  exact (hc qs W b K B Z Zs N M e h1 h2 h3 h4 h5 h6 h7 h8).derivable

/-- `prodMagBasisLaw_derivable` (`ArithImpl/ProdLawsMul.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming, with the chain of
suffixes given explicitly (`reconSuffix`, `reconSuffix_succ`) and the hypotheses on the factors by
`realizesEach_flatMap`. -/
def prodMagBasisLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → List ℕ → ℕ → ℕ → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs qs' : List ℕ) (W B : ℕ) (Zs : List (BitSeq V))
        (N M e : ℕ),
        CRT.IsBasis qs → CRT.IsBasis qs' → 2 ^ (Zs.length * B + 1) ≤ qs.prod →
        2 ^ (Zs.length * B + 1) ≤ qs'.prod → B ≤ W →
        max W (max (reconBits qs) (reconBits qs')) ≤ N →
        (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
          (prodMagBasisLaw qs qs' W B Zs N).Realized (ρ V qs qs' W B Zs N) (e + 120)
            (c * ((reconParam qs + reconParam qs' + W + Zs.length + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hNil⟩ := prodMagNilLaw_realized.{u}
    obtain ⟨c₂, hSucc⟩ := prodMagSuccLaw_realized hτ hκ
    obtain ⟨c₃, hHigh⟩ := prodMagHighLaw_realized hτ hκ
    obtain ⟨c₄, hCg⟩ := umulCongrLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs qs' W B Zs N M e hqs hqs' hQ
      hQ' hBW hN hbd => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + reconParam qs' + W + Zs.length := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      let _ : Inhabited (BitSeq V) := ⟨BitSeq.zero⟩
      let Ys : ℕ → List (BitSeq V) := reconSuffix Zs
      obtain ⟨hY0, hYm, -, hsub, hlen⟩ := reconSuffix_spec Zs (Ys := Ys) rfl
      have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
      have hpos' : ∀ q ∈ qs', 0 < q := fun q hq => (hqs'.prime q hq).pos
      obtain ⟨hn, -, -, -⟩ := reconParam_bounds hpos
      obtain ⟨hn', -, -, -⟩ := reconParam_bounds hpos'
      have hn2 := add_two_le_reconBits hQ
      have hn2' := add_two_le_reconBits hQ'
      obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = min (reconBits qs) (reconBits qs') := ⟨_, rfl⟩
      obtain ⟨N', hN'⟩ : ∃ N', N' = max W (max (reconBits qs) (reconBits qs')) := ⟨_, rfl⟩
      have hn₁l : n₁ ≤ reconBits qs := hn₁ ▸ min_le_left _ _
      have hn₁r : n₁ ≤ reconBits qs' := hn₁ ▸ min_le_right _ _
      have hKn : Zs.length * B + 1 ≤ n₁ := hn₁ ▸ le_min (by omega) (by omega)
      have hWN' : W ≤ N' := hN' ▸ le_max_left _ _
      have hnN' : reconBits qs ≤ N' := hN' ▸ (le_max_left _ _).trans (le_max_right _ _)
      have hnN'' : reconBits qs' ≤ N' := hN' ▸ (le_max_right _ _).trans (le_max_right _ _)
      have hN'N : N' ≤ N := hN' ▸ hN
      have hN'm : N' ≤ m := hN' ▸ max_le (by omega) (max_le (by omega) (by omega))
      have hQ2 : 2 ≤ qs.prod := by
        have h1 : 2 ^ 1 ≤ 2 ^ (Zs.length * B + 1) := Nat.pow_le_pow_right two_pos (by omega)
        omega
      have hQ2' : 2 ≤ qs'.prod := by
        have h1 : 2 ^ 1 ≤ 2 ^ (Zs.length * B + 1) := Nat.pow_le_pow_right two_pos (by omega)
        omega
      have hKj : ∀ t, t < Zs.length → ((Ys t).length + 1) * B + 1 ≤ Zs.length * B + 1 :=
        fun t ht => Nat.add_le_add_right (Nat.mul_le_mul_right B (by
          have := (hlen t).1
          omega)) 1
      have hKle : ∀ t, (Ys t).length * B + 1 ≤ Zs.length * B + 1 := fun t =>
        Nat.add_le_add_right (Nat.mul_le_mul_right B (hlen t).2) 1
      obtain ⟨S, hS⟩ : ∃ S, S = M + prodMagResFSize m M := ⟨_, rfl⟩
      have bF : ∀ (L : List (BitSeq V)), (∀ Y ∈ L, Y ∈ Zs) → L.length ≤ m → ∀ i,
          (prodMagW qs W L i).size ≤ S ∧ (prodMagW qs W L i).depth ≤ e + 32 := fun L hL hl i =>
        bdd_mono (prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos (by omega) (by omega)
          hl (fun Y hY i _ => hbd Y (hL Y hY) i) i)
      have bF' : ∀ (L : List (BitSeq V)), (∀ Y ∈ L, Y ∈ Zs) → L.length ≤ m → ∀ i,
          (prodMagW qs' W L i).size ≤ S ∧ (prodMagW qs' W L i).depth ≤ e + 32 := fun L hL hl i =>
        bdd_mono (prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos' (by omega) (by omega)
          hl (fun Y hY i _ => hbd Y (hL Y hY) i) i)
      have bZs : ∀ Z ∈ Zs, ∀ i, (Z i).size ≤ S ∧ (Z i).depth ≤ e + 32 := fun Z hZ i =>
        bdd_mono (hbd Z hZ i)
      have hlm : ∀ t, (Ys t).length ≤ m := fun t => (hlen t).2.trans (by omega)
      let H : Set (Sequent V) := {H | H ∈ (prodMagBasisLaw qs qs' W B Zs N).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.eqSeqs (prodMagW qs W (Ys t)) (prodMagW qs' W (Ys t)) n₁
      have hline : ∀ t k, t ≤ k → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs W (Ys t)) (prodMagW qs' W (Ys t)) n₁) := fun t k htk =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩)
          (fun i _ => bF (Ys t) (hsub t) (hlm t) i)
          (fun i _ => bF' (Ys t) (hsub t) (hlm t) i)).mono_depth
      have hfacL : ∀ k, ∀ L : List (BitSeq V), (∀ Y ∈ L, Y ∈ Zs) →
          RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 120) (M + 1)
            (prodFacHyps L B N') :=
        fun k L hL => realizesEach_flatMap L fun Y hY =>
          (RealizesEach.zeroSeqs_of_hyps (hyps := H ∪ {S | ∃ j ≤ k, S ∈ Inv j})
            (fun S hS' => Or.inl (prodMagHigh_mem_prodFacHyps (hL Y hY) hN'N hS'))
            (fun i _ _ => hbd Y (hL Y hY) i)).mono_depth (d' := e + 120)
      have h0 : RealizesEach _ H (e + 120) _ (Inv 0) :=
        (((((hNil V qs W hqs hQ2).apply_nil (hyps := H) rfl).mono_bounds (d' := e + 120)
          (by omega) (Nat.mul_le_mul_left c₁
            (Nat.pow_le_pow_left (show reconParam qs + 1 ≤ m + 1 by omega) c₁))).eqSeqs_mono
          hn₁l).eqSeqs_trans
          ((((hNil V qs' W hqs' hQ2').apply_nil (hyps := H) rfl).mono_bounds (d' := e + 120)
            (by omega) (Nat.mul_le_mul_left c₁
              (Nat.pow_le_pow_left (show reconParam qs' + 1 ≤ m + 1 by omega) c₁))).eqSeqs_mono
            hn₁r).eqSeqs_symm).of_eq
          (by
            change _ = BitSeq.eqSeqs (prodMagW qs W (Ys 0)) (prodMagW qs' W (Ys 0)) n₁
            rw [hY0])
      have hstep' : ∀ t, ∀ Z ∈ Zs, t < Zs.length →
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 120) _
            (BitSeq.eqSeqs (prodMagW qs W (Z :: Ys t)) (prodMagW qs' W (Z :: Ys t)) n₁) :=
        fun t Z hZ ht => by
          have hsubc : ∀ Y ∈ Z :: Ys t, Y ∈ Zs := List.forall_mem_cons.2 ⟨hZ, hsub t⟩
          have hlc : (Z :: Ys t).length ≤ m := by
            have := (hlen t).1
            simp only [List.length_cons]
            omega
          have h1 := hKle t
          have h2 := two_pow_sumBlock_le ((Ys t).length * B + 1)
          have h3 := (hlen t).2
          have s1 := ((hSucc qs W (sumBlock ((Ys t).length * B + 1)) ((Ys t).length * B + 1) B Z
            (Ys t) N' M e hqs ((Nat.pow_le_pow_right two_pos (hKj t ht)).trans hQ)
            (one_le_sumBlock _) (le_two_pow_sumBlock _) le_rfl hBW (max_le hWN' hnN')
            (fun Y hY => hbd Y (hsubc Y hY))).of_le le_rfl
            (polyBound_mono (n' := 5 * m + 2) (by omega) le_rfl)).apply
            (hyps := H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (D := e + 120) (r := m * m) le_rfl
            ((prodMagHigh_length_prodFacHyps _ B N').trans (Nat.mul_le_mul hlc hN'm))
            (hfacL t _ hsubc)
          have s1' := ((hSucc qs' W (sumBlock ((Ys t).length * B + 1)) ((Ys t).length * B + 1) B
            Z (Ys t) N' M e hqs' ((Nat.pow_le_pow_right two_pos (hKj t ht)).trans hQ')
            (one_le_sumBlock _) (le_two_pow_sumBlock _) le_rfl hBW (max_le hWN' hnN'')
            (fun Y hY => hbd Y (hsubc Y hY))).of_le le_rfl
            (polyBound_mono (n' := 5 * m + 2) (by omega) le_rfl)).apply
            (hyps := H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (D := e + 120) (r := m * m) le_rfl
            ((prodMagHigh_length_prodFacHyps _ B N').trans (Nat.mul_le_mul hlc hN'm))
            (hfacL t _ hsubc)
          have s2 := ((hCg (sumBlock ((Ys t).length * B + 1)) ((Ys t).length * B + 1)
            (prodMagW qs W (Ys t)) (prodMagW qs' W (Ys t)) Z Z n₁ S (e + 32) (one_le_sumBlock _)
            (le_two_pow_sumBlock _) (fun i _ => bF (Ys t) (hsub t) (hlm t) i)
            (fun i _ => bF' (Ys t) (hsub t) (hlm t) i) (fun i _ => bZs Z hZ i)
            (fun i _ => bZs Z hZ i)).of_le le_rfl
            (polyBound_mono (n' := 4 * m + 2) (by omega) le_rfl)).apply
            (hyps := H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (D := e + 120) (r := 4 * m) (by omega)
            ((mulSigned_length_umulCongrLaw_hyps _ _ _ _ _ _ _).trans (by omega))
            (((hline t t le_rfl).eqSeqs_mono (h1.trans hKn)).append
              ((RealizesEach.eqSeqs_refl (n := n₁) (fun i _ => bZs Z hZ i)).mono_depth
                (d' := e + 120)))
          exact (s1.eqSeqs_mono hn₁l).eqSeqs_trans
            (s2.eqSeqs_trans (s1'.eqSeqs_mono hn₁r).eqSeqs_symm)
      have hstep : ∀ t < Zs.length,
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 120) _ (Inv (t + 1)) :=
        fun t ht => by
          obtain ⟨heq, hZ⟩ := reconSuffix_succ (Xs := Zs) (Ys := Ys) rfl ht
          exact (hstep' t _ hZ ht).of_eq (by
            change _ = BitSeq.eqSeqs (prodMagW qs W (Ys (t + 1))) (prodMagW qs' W (Ys (t + 1)))
              n₁
            conv_rhs => rw [heq])
      have hlast : RealizesEach _ (H ∪ {S | ∃ j ≤ Zs.length, S ∈ Inv j}) (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs W Zs) (prodMagW qs' W Zs) n₁) :=
        (hline Zs.length Zs.length le_rfl).of_eq (by rw [hYm])
      have hz := prodMagRes_zeroSeqs_extend_realizesEach qs W Zs
        (max (reconBits qs) (reconBits qs')) (by omega)
        (((hHigh qs W B Zs N' M e hqs hQ hBW (max_le hWN' hnN') hbd).of_le le_rfl
          (polyBound_mono (n' := m) (by omega) le_rfl)).apply
          (hyps := H ∪ {S | ∃ j ≤ Zs.length, S ∈ Inv j}) (D := e + 120) (r := m * m) le_rfl
          ((prodMagHigh_length_prodFacHyps Zs B N').trans (Nat.mul_le_mul (by omega) hN'm))
          (hfacL Zs.length Zs fun _ h => h))
      have hz' := prodMagRes_zeroSeqs_extend_realizesEach qs' W Zs
        (max (reconBits qs) (reconBits qs')) (by omega)
        (((hHigh qs' W B Zs N' M e hqs' hQ' hBW (max_le hWN' hnN'') hbd).of_le le_rfl
          (polyBound_mono (n' := m) (by omega) le_rfl)).apply
          (hyps := H ∪ {S | ∃ j ≤ Zs.length, S ∈ Inv j}) (D := e + 120) (r := m * m) le_rfl
          ((prodMagHigh_length_prodFacHyps Zs B N').trans (Nat.mul_le_mul (by omega) hN'm))
          (hfacL Zs.length Zs fun _ h => h))
      have hQfin := RealizesEach.eqSeqs_split (W := n₁) (X := prodMagW qs W Zs)
        (Y := prodMagW qs' W Zs) (n := max (reconBits qs) (reconBits qs'))
        (fun i _ hiW => hlast.eqSeqs_bit hiW)
        (fun i hi hiW => RealizesEach.iffSeqs_of_false (M := S)
          (hz.zeroSeqs_bit (by omega) hi) (hz'.zeroSeqs_bit (by omega) hi)
          (bdd_mono (bF Zs (fun _ h => h) (by omega) i))
          (bdd_mono (bF' Zs (fun _ h => h) (by omega) i)))
      have fin := RealizesEach.of_invariant Inv Zs.length (ℓ := 2 * m)
        (fun t _ => (BitSeq.length_eqSeqs _ _ _).le.trans (by omega)) h0 hstep hQfin
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show Zs.length ≤ m by omega)) _) _)
      subst hS hn₁ hN'
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `prodMagBasisLaw.pack`. -/
def prodMagBasisLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (qs qs' : List ℕ) (W B : ℕ) (Zs : List (BitSeq V)) (N : ℕ) :
    List (Derivation V) :=
  (prodMagBasisLaw.pack τ κ).1 V qs qs' W B Zs N

/-- `prodMagBasisLaw_derivable` with the generator named. -/
@[blueprint "uni:prodmagbasislaw-realized"
  (statement := /-- The statement `prodMagBasisLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem prodMagBasisLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs qs' : List ℕ) (W B : ℕ) (Zs : List (BitSeq V))
      (N M e : ℕ),
      CRT.IsBasis qs → CRT.IsBasis qs' → 2 ^ (Zs.length * B + 1) ≤ qs.prod →
      2 ^ (Zs.length * B + 1) ≤ qs'.prod → B ≤ W → max W (max (reconBits qs) (reconBits qs')) ≤ N →
      (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
        (prodMagBasisLaw qs qs' W B Zs N).Realized (prodMagBasisLaw.gen τ κ V qs qs' W B Zs N)
          (e + 120) (c * ((reconParam qs + reconParam qs' + W + Zs.length + 1) * (M + 1)) ^ c) :=
  (prodMagBasisLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `prodMagBasisLaw_derivable`, from the pack. -/
theorem prodMagBasisLaw' : type_of% @TC0SubExp.ArithImpl.prodMagBasisLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := prodMagBasisLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V qs qs' W B Zs N M e h1 h2 h3 h4 h5 h6 h7
  exact (hc qs qs' W B Zs N M e h1 h2 h3 h4 h5 h6 h7).derivable

end ArithImpl

end TC0SubExp
