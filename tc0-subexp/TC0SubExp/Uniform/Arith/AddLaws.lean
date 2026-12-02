import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.AddLaws
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned

/-!
# The derivations of `ArithImpl/AddLaws.lean` named

The twin of `TC0SubExp/ArithImpl/AddLaws.lean`: for every statement that produces a derivation, in
the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming
(completed by hand where needed).
-/

namespace TC0SubExp

universe u v

open Formula ArithVar PTK

namespace ArithImpl

/-- The type of variables of a law (the packs of laws over a concrete type of variables). -/
abbrev lawVarOf {W : Type} (_ : Law W) : Type := W

/-- `RealizesEach.zeroSeqs_append_mono` with the split of the list read off its length (the
realizer of the list is a function of the data, not of the horizon `b`). -/
theorem _root_.TC0SubExp.PTK.RealizesEach.zeroSeqs_append_mono_len {V : Type u}
    {hyps : Set (Sequent V)} {d s : ℕ} {πs : List (Derivation V)} {X Y : BitSeq V}
    {a b a' b' : ℕ}
    (h : RealizesEach πs hyps d s (BitSeq.zeroSeqs X a b ++ BitSeq.zeroSeqs Y a b))
    (ha : a ≤ a') (hb : b' ≤ b) :
    RealizesEach ((List.range' a' (b' - a')).map
      (fun i => ((πs.take (πs.length / 2)).drop (i - a)).headD [])
      ++ (List.range' a' (b' - a')).map (fun i => ((πs.drop (πs.length / 2)).drop (i - a)).headD
        []))
      hyps d s (BitSeq.zeroSeqs X a' b' ++ BitSeq.zeroSeqs Y a' b') := by
  have hlen : πs.length = 2 * (b - a) := by
    have := List.Forall₂.length_eq h
    simp only [List.length_append, BitSeq.length_zeroSeqs] at this
    omega
  have h2 : πs.length / 2 = b - a := by omega
  rw [h2]
  exact h.zeroSeqs_append_mono ha hb

/-- `normI_eq_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def normI_eq.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → (W' : ℕ) → BitSeq V → BitSeq V → Interface V W' →
         BitSeq V → BitSeq V → List (Derivation V) → Derivation V → List (Derivation V) →
         List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {W W' : ℕ} {π₁ : List (Derivation V)} {π₂ : Derivation V}
        {π₃ π₄ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V)) (P N : BitSeq V)
        (w' : Interface V W') (P' N' : BitSeq V) (m M e t₁ t₂ t₃ t₄ : ℕ),
        max W W' + 1 ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → w'.size ≤ M →
        w'.depth ≤ e + 10 → BitSeq.Bounded P' m M (e + 10) → BitSeq.Bounded N' m M (e + 10) →
        RealizesEach π₁ hyps (e + 48) t₁ (BitSeq.zeroSeqs P W m ++ BitSeq.zeroSeqs N W m) →
        Realizes π₂ hyps (e + 48) t₂ w'.canSeq →
        RealizesEach π₃ hyps (e + 48) t₃
          (BitSeq.eqSeqs (uadd (posPart w') N') (uadd (negPart w') P') m) →
        RealizesEach π₄ hyps (e + 48) t₄ (BitSeq.eqSeqs (uadd P N') (uadd P' N) m) →
          RealizesEach (ρ V W W' P N w' P' N' π₁ π₂ π₃ π₄) hyps (e + 48)
            (c * ((m + 1) * (M + t₁ + t₂ + t₃ + t₄ + 1)) ^ c) (normI P N W ≐ w')} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := normCanLaw_realized hτ hκ
    obtain ⟨c₂, h₂⟩ := normRepLaw_derivable_of_le_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := repUniqueLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V W W'} _ _ _ _ _ hyps P N w' P' N' m M e
      t₁ t₂ t₃ t₄ hm hP hN hw' hw'd hP' hN' hz hcan hrep heq => ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + t₃ + t₄ := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hM : M ≤ M₁ := by omega
      have hW : W ≤ m := by omega
      have hP₁ : BitSeq.Bounded P m M₁ e := hP.mono_bdd
      have hN₁ : BitSeq.Bounded N m M₁ e := hN.mono_bdd
      have hw := size_depth_normI_of_le hW hP₁ hN₁
      /-- Step 1: $w=\mathrm{norm}_W(P,N)$ is canonical. -/
      have canw : Realizes _ hyps (e + 48) _ (normI P N W).canSeq :=
        (((h₁ P N W M₁ e (hP₁.mono hW le_rfl le_rfl) (hN₁.mono hW le_rfl le_rfl)).apply_nil
          rfl).mono_bounds (by omega) (polyBound_mono (n' := m) hW le_rfl)).head
      /-- Step 2: $w$ represents $(P,N)$ modulo $2^{n}$, $n=\max(W,W')+1$ (the horizon of the
      law is data, the horizon $m$ is a bound). -/
      have repw : RealizesEach _ hyps (e + 48) _
          (BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P)
            (max W W' + 1)) :=
        (h₂ P N W (max W W' + 1) m M₁ e hW hm hP₁ hN₁).apply (r := 2 * m) (by omega)
          ((length_normRepLaw_hyps P N W _).trans (by omega))
          ((RealizesEach.zeroSeqs_append_mono_len hz le_rfl hm).mono_bounds le_rfl
            (by omega : t₁ ≤ M₁))
      /-- Step 3: uniqueness of representations, at the common size bound
      $M_1+30\,(M_1+1)(m+1)^3$ and the depth $e+10$ of $w$. -/
      have key := (h₃ (normI P N W) w' P N P' N' (M₁ + 30 * (M₁ + 1) * (m + 1) ^ 3) (e + 10)
        (hw.1.trans (Nat.le_add_left _ _)) (hw'.trans (hM.trans (Nat.le_add_right _ _))) hw.2 hw'd
        (hP₁.mono hm (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (hN₁.mono hm (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (hP'.mono hm (hM.trans (Nat.le_add_right _ _)) le_rfl)
        (hN'.mono hm (hM.trans (Nat.le_add_right _ _)) le_rfl)).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (by omega) le_rfl)
      exact key.apply (r := 6 * m + 2) (by omega)
        ((length_repUniqueLaw_hyps _ _ _ _ _ _).trans (by omega))
        ((((RealizesEach.cons canw
          (RealizesEach.single (hcan.mono_bounds le_rfl (by omega : t₂ ≤ M₁)))).append
          repw).append
          ((hrep.mono_bounds le_rfl (by omega : t₃ ≤ M₁)).eqSeqs_mono hm)).append
          ((heq.mono_bounds le_rfl (by omega : t₄ ≤ M₁)).eqSeqs_mono hm))
    case hf => poly_bdd⟩

/-- The generator of `normI_eq.pack`. -/
def normI_eq.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (W W' : ℕ)
    (P N : BitSeq V) (w' : Interface V W') (P' N' : BitSeq V)
    (π₁ : List (Derivation V)) (π₂ : Derivation V)
    (π₃ π₄ : List (Derivation V)) :
    List (Derivation V) :=
  (normI_eq.pack τ κ).1 V W W' P N w' P' N' π₁ π₂ π₃ π₄

/-- `normI_eq_derivesEach` with the generator named. -/
@[blueprint "uni:normi-eq-realized"
  (statement := /-- The statement `normI\_eq\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem normI_eq_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {W W' : ℕ} {π₁ : List (Derivation V)} {π₂ : Derivation V}
      {π₃ π₄ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V)) (P N : BitSeq V)
      (w' : Interface V W') (P' N' : BitSeq V) (m M e t₁ t₂ t₃ t₄ : ℕ),
      max W W' + 1 ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → w'.size ≤ M →
      w'.depth ≤ e + 10 → BitSeq.Bounded P' m M (e + 10) → BitSeq.Bounded N' m M (e + 10) →
      RealizesEach π₁ hyps (e + 48) t₁ (BitSeq.zeroSeqs P W m ++ BitSeq.zeroSeqs N W m) →
      Realizes π₂ hyps (e + 48) t₂ w'.canSeq →
      RealizesEach π₃ hyps (e + 48) t₃
        (BitSeq.eqSeqs (uadd (posPart w') N') (uadd (negPart w') P') m) →
      RealizesEach π₄ hyps (e + 48) t₄ (BitSeq.eqSeqs (uadd P N') (uadd P' N) m) →
        RealizesEach (normI_eq.gen τ κ V W W' P N w' P' N' π₁ π₂ π₃ π₄) hyps (e + 48)
          (c * ((m + 1) * (M + t₁ + t₂ + t₃ + t₄ + 1)) ^ c) (normI P N W ≐ w') :=
  (normI_eq.pack τ κ).2 hτ hκ

/-- The statement of the library, `normI_eq_derivesEach`, from the pack. -/
theorem normI_eq' : type_of% @TC0SubExp.ArithImpl.normI_eq_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := normI_eq_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V W W' hyps P N w' P' N' m M e t₁ t₂ t₃ t₄ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨_, h8'⟩ := h8.exists_realizesEach
  obtain ⟨_, h9'⟩ := h9.exists_realizes
  obtain ⟨_, h10'⟩ := h10.exists_realizesEach
  obtain ⟨_, h11'⟩ := h11.exists_realizesEach
  exact (hc hyps P N w' P' N' m M e t₁ t₂ t₃ t₄ h1 h2 h3 h4 h5 h6 h7 h8' h9' h10' h11').derivesEach

/-- `normI_eq_normI_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming; the engine is used at
the horizon `max W W' + 1`, which is a function of the data. -/
def normI_eq_normI.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → BitSeq V → BitSeq V →
         List (Derivation V) → List (Derivation V) → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {W W' : ℕ} {π₁ π₂ π₃ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (P N P' N' : BitSeq V) (m M e t₁ t₂ t₃ : ℕ),
        max W W' + 1 ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e →
        BitSeq.Bounded P' m M e → BitSeq.Bounded N' m M e →
        RealizesEach π₁ hyps (e + 48) t₁ (BitSeq.zeroSeqs P W m ++ BitSeq.zeroSeqs N W m) →
        RealizesEach π₂ hyps (e + 48) t₂ (BitSeq.zeroSeqs P' W' m ++ BitSeq.zeroSeqs N' W' m) →
        RealizesEach π₃ hyps (e + 48) t₃ (BitSeq.eqSeqs (uadd P N') (uadd P' N) m) →
          RealizesEach (ρ V W W' P N P' N' π₁ π₂ π₃) hyps (e + 48)
            (c * ((m + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c) (normI P N W ≐ normI P' N' W')} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := normCanLaw_realized hτ hκ
    obtain ⟨c₂, h₂⟩ := normRepLaw_derivable_of_le_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := normI_eq_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V W W'} _ _ _ _ hyps P N P' N' m M e
      t₁ t₂ t₃ hm hP hN hP' hN' hz hz' heq => ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + t₃ := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hW' : W' ≤ m := by omega
      have hn : max W W' + 1 ≤ m := hm
      have hP₁ : BitSeq.Bounded P m M₁ e := hP.mono_bdd
      have hN₁ : BitSeq.Bounded N m M₁ e := hN.mono_bdd
      have hP'₁ : BitSeq.Bounded P' m M₁ e := hP'.mono_bdd
      have hN'₁ : BitSeq.Bounded N' m M₁ e := hN'.mono_bdd
      have hw' := size_depth_normI_of_le hW' hP'₁ hN'₁
      /-- The second normal form $w'$ is canonical and represents $(P',N')$ modulo
      $2^n$, $n=\max(W,W')+1$. -/
      have canw' : Realizes _ hyps (e + 48) _ (normI P' N' W').canSeq :=
        (((h₁ P' N' W' M₁ e (hP'₁.mono hW' le_rfl le_rfl) (hN'₁.mono hW' le_rfl le_rfl)).apply_nil
          rfl).mono_bounds (by omega) (polyBound_mono (n' := m) hW' le_rfl)).head
      have repw' : RealizesEach _ hyps (e + 48) _
          (BitSeq.eqSeqs (uadd (posPart (normI P' N' W')) N') (uadd (negPart (normI P' N' W')) P')
            (max W W' + 1)) :=
        (h₂ P' N' W' (max W W' + 1) m M₁ e hW' hm hP'₁ hN'₁).apply (r := 2 * m) (by omega)
          ((length_normRepLaw_hyps P' N' W' _).trans (by omega))
          ((RealizesEach.zeroSeqs_append_mono_len hz' le_rfl hn).mono_bounds le_rfl
            (by omega : t₂ ≤ M₁))
      have key := h₃ hyps P N (normI P' N' W') P' N' (max W W' + 1)
        (M₁ + 30 * (M₁ + 1) * (m + 1) ^ 3) e _ _ _ _ le_rfl
        (hP₁.mono hn le_rfl le_rfl).mono_bdd (hN₁.mono hn le_rfl le_rfl).mono_bdd
        (hw'.1.trans (Nat.le_add_left _ _)) hw'.2 (hP'₁.mono hn le_rfl le_rfl).mono_bdd
        (hN'₁.mono hn le_rfl le_rfl).mono_bdd
        ((RealizesEach.zeroSeqs_append_mono_len hz le_rfl hn).mono_bounds le_rfl
          (by omega : t₁ ≤ M₁)) canw' repw'
        ((heq.mono_bounds le_rfl (by omega : t₃ ≤ M₁)).eqSeqs_mono hn)
      have hle : ∀ X : ℕ, c₃ * ((max W W' + 1 + 1) * X) ^ c₃ ≤ c₃ * ((m + 1) * X) ^ c₃ :=
        fun X => by gcongr
      have fin := key.mono_bounds le_rfl (hle (M₁ + 30 * (M₁ + 1) * (m + 1) ^ 3 + M₁ +
        c₁ * ((m + 1) * (M₁ + 1)) ^ c₁ + (2 * m * M₁ + c₂ * ((m + 1) * (M₁ + 1)) ^ c₂) + M₁ + 1))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `normI_eq_normI.pack`. -/
def normI_eq_normI.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (W W' : ℕ)
    (P N P' N' : BitSeq V) (π₁ π₂ π₃ : List (Derivation V)) :
    List (Derivation V) :=
  (normI_eq_normI.pack τ κ).1 V W W' P N P' N' π₁ π₂ π₃

/-- `normI_eq_normI_derivesEach` with the generator named. -/
@[blueprint "uni:normi-eq-normi-realized"
  (statement := /-- The statement `normI\_eq\_normI\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem normI_eq_normI_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {W W' : ℕ} {π₁ π₂ π₃ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (P N P' N' : BitSeq V) (m M e t₁ t₂ t₃ : ℕ),
      max W W' + 1 ≤ m → BitSeq.Bounded P m M e → BitSeq.Bounded N m M e → BitSeq.Bounded P' m M e →
      BitSeq.Bounded N' m M e →
      RealizesEach π₁ hyps (e + 48) t₁ (BitSeq.zeroSeqs P W m ++ BitSeq.zeroSeqs N W m) →
      RealizesEach π₂ hyps (e + 48) t₂ (BitSeq.zeroSeqs P' W' m ++ BitSeq.zeroSeqs N' W' m) →
      RealizesEach π₃ hyps (e + 48) t₃ (BitSeq.eqSeqs (uadd P N') (uadd P' N) m) →
        RealizesEach (normI_eq_normI.gen τ κ V W W' P N P' N' π₁ π₂ π₃) hyps (e + 48)
          (c * ((m + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c) (normI P N W ≐ normI P' N' W') :=
  (normI_eq_normI.pack τ κ).2 hτ hκ

/-- The statement of the library, `normI_eq_normI_derivesEach`, from the pack. -/
theorem normI_eq_normI' : type_of% @TC0SubExp.ArithImpl.normI_eq_normI_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := normI_eq_normI_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V W W' hyps P N P' N' m M e t₁ t₂ t₃ h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨_, h6'⟩ := h6.exists_realizesEach
  obtain ⟨_, h7'⟩ := h7.exists_realizesEach
  obtain ⟨_, h8'⟩ := h8.exists_realizesEach
  exact (hc hyps P N P' N' m M e t₁ t₂ t₃ h1 h2 h3 h4 h5 h6' h7' h8').derivesEach

/-- `sumParts_high_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def sumParts_high.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B₁ : ℕ) → (B₂ : ℕ) → Interface V B₁ → Interface V B₂ →
         ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B₁ B₂ : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (x : Interface V B₁) (y : Interface V B₂) (W n M e : ℕ),
        B₁ ≤ W → B₂ ≤ W → x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          RealizesEach (ρ V B₁ B₂ x y W n) hyps (e + 17) (c * ((n + 1) * (M + 1)) ^ c)
            (BitSeq.zeroSeqs (uadd (posPart x) (posPart y)) (W + 1) n ++ BitSeq.zeroSeqs
              (uadd (negPart x) (negPart y)) (W + 1) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := partsHighLaw_realized hτ
    obtain ⟨c₂, h₂⟩ := uaddHighLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B₁ B₂} _ hyps x y W n M e hB₁ hB₂ hx
      hy hxd hyd => RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      /-- The parts of $x$ and of $y$ vanish from $W$ on (they vanish above the widths). -/
      have px : RealizesEach _ hyps (e + 17) _
          (BitSeq.zeroSeqs (posPart x) B₁ n ++ BitSeq.zeroSeqs (negPart x) B₁ n) :=
        ((h₁ x n M e hx hxd).apply_nil rfl).mono_depth
      have py : RealizesEach _ hyps (e + 17) _
          (BitSeq.zeroSeqs (posPart y) B₂ n ++ BitSeq.zeroSeqs (negPart y) B₂ n) :=
        ((h₁ y n M e hy hyd).apply_nil rfl).mono_depth
      have hbx := bounded_parts hx hxd n
      have hby := bounded_parts hy hyd n
      /-- The high bits of the two sums. -/
      have pos : RealizesEach _ hyps (e + 17) _
          (BitSeq.zeroSeqs (uadd (posPart x) (posPart y)) (W + 1) n ++
            BitSeq.zeroSeqs (carry (posPart x) (posPart y)) (W + 1) (n + 1)) :=
        (h₂ (posPart x) (posPart y) W n (2 * M + 2) (e + 2) hbx.1 hby.1).apply (r := 2 * n)
          (by omega) (length_uaddHighLaw_hyps _ _ _ le_rfl)
          ((px.left.zeroSeqs_mono hB₁ le_rfl).append (py.left.zeroSeqs_mono hB₂ le_rfl))
      have neg : RealizesEach _ hyps (e + 17) _
          (BitSeq.zeroSeqs (uadd (negPart x) (negPart y)) (W + 1) n ++
            BitSeq.zeroSeqs (carry (negPart x) (negPart y)) (W + 1) (n + 1)) :=
        (h₂ (negPart x) (negPart y) W n (2 * M + 2) (e + 2) hbx.2 hby.2).apply (r := 2 * n)
          (by omega) (length_uaddHighLaw_hyps _ _ _ le_rfl)
          ((px.right.zeroSeqs_mono hB₁ le_rfl).append (py.right.zeroSeqs_mono hB₂ le_rfl))
      exact pos.left.append neg.left
    case hf => poly_bdd⟩

/-- The generator of `sumParts_high.pack`. -/
def sumParts_high.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B₁ B₂ : ℕ)
    (x : Interface V B₁) (y : Interface V B₂) (W n : ℕ) :
    List (Derivation V) :=
  (sumParts_high.pack τ κ).1 V B₁ B₂ x y W n

/-- `sumParts_high_derivesEach` with the generator named. -/
@[blueprint "uni:sumparts-high-realized"
  (statement := /-- The statement `sumParts\_high\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem sumParts_high_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B₁ B₂ : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (x : Interface V B₁) (y : Interface V B₂) (W n M e : ℕ),
      B₁ ≤ W → B₂ ≤ W → x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        RealizesEach (sumParts_high.gen τ κ V B₁ B₂ x y W n) hyps (e + 17)
          (c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.zeroSeqs (uadd (posPart x) (posPart y)) (W + 1) n ++ BitSeq.zeroSeqs
            (uadd (negPart x) (negPart y)) (W + 1) n) :=
  (sumParts_high.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumParts_high_derivesEach`, from the pack. -/
theorem sumParts_high' : type_of% @TC0SubExp.ArithImpl.sumParts_high_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := sumParts_high_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B₁ B₂ hyps x y W n M e h1 h2 h3 h4 h5 h6
  exact (hc hyps x y W n M e h1 h2 h3 h4 h5 h6).derivesEach

/-- `addI_can_derives` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a constant
in front. The proof is the proof of the library after renaming. -/
def addI_can.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
        (M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          Realizes (ρ V B x y) hyps (e + 27) (c * ((B + 1) * (M + 1)) ^ c) (addI x y).canSeq} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := normCanLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x y M e hx hy hxd hyd =>
      Realizes.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      have hb := bounded_sumParts hx hy hxd hyd (B + 1)
      exact (((h₁ _ _ (B + 1) _ (e + 9) hb.1 hb.2).apply_nil rfl).mono_depth (d' := e + 27)).head
    case hf => poly_bdd⟩

/-- The generator of `addI_can.pack`. -/
def addI_can.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) :
    Derivation V :=
  (addI_can.pack τ κ).1 V B x y

/-- `addI_can_derives` with the generator named. -/
@[blueprint "uni:addi-can-realized"
  (statement := /-- The statement `addI\_can\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem addI_can_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
      (M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        Realizes (addI_can.gen τ κ V B x y) hyps (e + 27) (c * ((B + 1) * (M + 1)) ^ c)
          (addI x y).canSeq :=
  (addI_can.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_can_derives`, from the pack. -/
theorem addI_can' : type_of% @TC0SubExp.ArithImpl.addI_can_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_can_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y M e h1 h2 h3 h4
  exact (hc hyps x y M e h1 h2 h3 h4).derives

/-- `addCanLaw_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming; the instance of
decidable equality of the type of variables is classical. -/
def addCanLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) → List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addCanLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAdd addTemplate).addCanLaw B).Realized (ρ B) addD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    classical
    obtain ⟨c₁, h₁⟩ := addI_can_realizes hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The formal inputs have size $B+1$ and depth $0$: depth $27\le d_0$. -/
      have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addCanLaw B).hyps} (input 0)
        (input 1) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 1).2.le
        (depth_size_input 0).1.le (depth_size_input 1).1.le
      have fin := Law.Realized.of_concl_eq
        ((RealizesEach.single key).mono_bounds (d' := addD₀) (by decide) le_rfl)
        (addCanLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `addCanLaw.pack`. -/
def addCanLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addCanLaw B))) :=
  (addCanLaw.pack τ κ).1 B

/-- `addCanLaw_derivable` with the generator named. -/
@[blueprint "uni:addcanlaw-realized"
  (statement := /-- The statement `addCanLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem addCanLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAdd addTemplate).addCanLaw B).Realized (addCanLaw.gen τ κ B) addD₀
          (c * B ^ c) :=
  (addCanLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `addCanLaw_derivable`, from the pack. -/
theorem addCanLaw' : type_of% @TC0SubExp.ArithImpl.addCanLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := addCanLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `addI_pad_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addI_pad.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B →
         B ≤ B' → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (x y : Interface V B) (h : B ≤ B') (M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          RealizesEach (ρ V B B' x y h) hyps (e + 57) (c * ((B' + 1) * (M + 1)) ^ c)
            (addI (x.pad h) (y.pad h) ≐ addI x y)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumParts_high_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := normI_eq_normI_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B B'} _ hyps x y h M e hx hy hxd hyd =>
      RealizesEach.mono_bounds ?core le_rfl (hc B' M)⟩
    case core =>
      /-- Both sides are normal forms of the same pair $(P,N)=(x^++y^+,x^-+y^-)$, at the widths
      $B'+1$ and $B+1$; the horizon is $m=B'+2$, and $P,N$ vanish from $B+1$ on. -/
      have hb := bounded_sumParts hx hy hxd hyd (B' + 2)
      have hz : RealizesEach _ hyps (e + 9 + 48) _
          (BitSeq.zeroSeqs (uadd (posPart x) (posPart y)) (B + 1) (B' + 2) ++
            BitSeq.zeroSeqs (uadd (negPart x) (negPart y)) (B + 1) (B' + 2)) :=
        (h₁ hyps x y B (B' + 2) M e le_rfl le_rfl hx hy hxd hyd).mono_depth
      have hrefl := (RealizesEach.eqSeqs_refl (hyps := hyps)
        (bounded_uadd hb.1 hb.2)).mono_depth (d' := e + 9 + 48)
      have key := h₂ hyps _ _ _ _ (B' + 2) _ (e + 9) _ _ _ (W := B' + 1) (W' := B + 1) (by omega)
        hb.1 hb.2 hb.1 hb.2 (hz.zeroSeqs_append_mono (by omega) le_rfl) hz hrefl
      have fin : RealizesEach _ hyps (e + 57) _ (addI (x.pad h) (y.pad h) ≐ addI x y) := (by
        rw [addI_pad_pad]
        exact key.mono_depth)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `addI_pad.pack`. -/
def addI_pad.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B B' : ℕ)
    (x y : Interface V B) (h : B ≤ B') :
    List (Derivation V) :=
  (addI_pad.pack τ κ).1 V B B' x y h

/-- `addI_pad_derivesEach` with the generator named. -/
@[blueprint "uni:addi-pad-realized"
  (statement := /-- The statement `addI\_pad\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addI_pad_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (x y : Interface V B) (h : B ≤ B') (M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        RealizesEach (addI_pad.gen τ κ V B B' x y h) hyps (e + 57) (c * ((B' + 1) * (M + 1)) ^ c)
          (addI (x.pad h) (y.pad h) ≐ addI x y) :=
  (addI_pad.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_pad_derivesEach`, from the pack. -/
theorem addI_pad' : type_of% @TC0SubExp.ArithImpl.addI_pad_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_pad_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' hyps x y h M e h1 h2 h3 h4
  exact (hc hyps x y h M e h1 h2 h3 h4).derivesEach

/-- `addPaddingLaw_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addPaddingLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) → (B' : ℕ) → (h : B ≤ B') →
         List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B B' : ℕ) (h : B ≤ B'),
        1 ≤ B →
          ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).Realized (ρ B B' h) addD₀
            (c * B' ^ c)} :=
  ⟨_, fun hτ hκ => by
    classical
    obtain ⟨c₁, h₁⟩ := addI_pad_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B B' h hB =>
      Law.Realized.of_le ?core le_rfl (hc B' (hB.trans h))⟩
    case core =>
      /-- The formal inputs have size $B+1\le B'+1$ and depth $0$: depth $57\le d_0$. -/
      have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).hyps}
        (input 0) (input 1) h (B' + 1) 0 ((depth_size_input 0).2.le.trans (by omega))
        ((depth_size_input 1).2.le.trans (by omega)) (depth_size_input 0).1.le
        (depth_size_input 1).1.le
      have fin := Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl)
        (addPaddingLaw_concl B B' h)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `addPaddingLaw.pack`. -/
def addPaddingLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B B' : ℕ) (h : B ≤ B') :
    List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h))) :=
  (addPaddingLaw.pack τ κ).1 B B' h

/-- `addPaddingLaw_derivable` with the generator named. -/
@[blueprint "uni:addpaddinglaw-realized"
  (statement := /-- The statement `addPaddingLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addPaddingLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B B' : ℕ) (h : B ≤ B'),
      1 ≤ B →
        ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).Realized
          (addPaddingLaw.gen τ κ B B' h) addD₀ (c * B' ^ c) :=
  (addPaddingLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `addPaddingLaw_derivable`, from the pack. -/
theorem addPaddingLaw' : type_of% @TC0SubExp.ArithImpl.addPaddingLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := addPaddingLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B B' h h1
  exact (hc B B' h h1).derivable

/-- `addI_comm_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addI_comm.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
        (M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          RealizesEach (ρ V B x y) hyps (e + 57) (c * ((B + 1) * (M + 1)) ^ c) (addI x y ≐ addI y x)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumParts_high_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := normI_eq_normI_realizesEach hτ hκ
    obtain ⟨c₃, h₃⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₄, h₄⟩ := uaddCongrLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x y M e hx hy hxd hyd =>
      RealizesEach.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- The two sides are the normal forms at width $B+1$ of $(P,N)=(x^++y^+,x^-+y^-)$ and of
      $(P',N')=(y^++x^+,y^-+x^-)$; horizon $m=B+2$. -/
      have hpx := bounded_parts hx hxd (B + 2)
      have hpy := bounded_parts hy hyd (B + 2)
      have hb := bounded_sumParts hx hy hxd hyd (B + 2)
      have hb' := bounded_sumParts hy hx hyd hxd (B + 2)
      have hz := (h₁ hyps x y B (B + 2) M e le_rfl le_rfl hx hy hxd hyd).mono_depth
        (d' := e + 9 + 48)
      have hz' := (h₁ hyps y x B (B + 2) M e le_rfl le_rfl hy hx hyd hxd).mono_depth
        (d' := e + 9 + 48)
      /-- The pairs are equivalent: $P\equiv_mP'$ and $N'\equiv_mN$ by unsigned commutativity,
      hence $P+N'\equiv_mP'+N$ by congruence. -/
      have cp := ((h₃ (posPart x) (posPart y) (B + 2) _ _ hpx.1 hpy.1).apply_nil
        (hyps := hyps) rfl).mono_depth (d' := e + 9 + 48)
      have cn := ((h₃ (negPart y) (negPart x) (B + 2) _ _ hpy.2 hpx.2).apply_nil
        (hyps := hyps) rfl).mono_depth (d' := e + 9 + 48)
      have heq := ((h₄ _ _ _ _ (B + 2) _ _ hb.1 hb'.1 hb'.2 hb.2).apply (r := 4 * (B + 2))
        (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (cp.append cn)).left
      have key := h₂ hyps _ _ _ _ (B + 2) _ (e + 9) _ _ _ (W := B + 1) (W' := B + 1) (by omega)
        hb.1 hb.2 hb'.1 hb'.2 hz hz' heq
      have fin : RealizesEach _ hyps (e + 57) _ (addI x y ≐ addI y x) := key.mono_depth
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `addI_comm.pack`. -/
def addI_comm.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) :
    List (Derivation V) :=
  (addI_comm.pack τ κ).1 V B x y

/-- `addI_comm_derivesEach` with the generator named. -/
@[blueprint "uni:addi-comm-realized"
  (statement := /-- The statement `addI\_comm\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addI_comm_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
      (M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        RealizesEach (addI_comm.gen τ κ V B x y) hyps (e + 57) (c * ((B + 1) * (M + 1)) ^ c)
          (addI x y ≐ addI y x) :=
  (addI_comm.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_comm_derivesEach`, from the pack. -/
theorem addI_comm' : type_of% @TC0SubExp.ArithImpl.addI_comm_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_comm_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y M e h1 h2 h3 h4
  exact (hc hyps x y M e h1 h2 h3 h4).derivesEach

/-- `addCommLaw_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addCommLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) → List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addCommLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAdd addTemplate).addCommLaw B).Realized (ρ B) addD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    classical
    obtain ⟨c₁, h₁⟩ := addI_comm_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addCommLaw B).hyps} (input 0)
        (input 1) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 1).2.le
        (depth_size_input 0).1.le (depth_size_input 1).1.le
      have fin := Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl)
        (addCommLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `addCommLaw.pack`. -/
def addCommLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addCommLaw B))) :=
  (addCommLaw.pack τ κ).1 B

/-- `addCommLaw_derivable` with the generator named. -/
@[blueprint "uni:addcommlaw-realized"
  (statement := /-- The statement `addCommLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem addCommLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAdd addTemplate).addCommLaw B).Realized (addCommLaw.gen τ κ B) addD₀
          (c * B ^ c) :=
  (addCommLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `addCommLaw_derivable`, from the pack. -/
theorem addCommLaw' : type_of% @TC0SubExp.ArithImpl.addCommLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := addCommLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `addI_assoc_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addI_assoc.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → Interface V B →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (x y z : Interface V B) (M e : ℕ),
        x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
          RealizesEach (ρ V B x y z) hyps (e + 76) (c * ((B + 1) * (M + 1)) ^ c)
            (addI ((addI x y).pad (le_max_left (B + 1) B)) (z.pad (le_max_right (B + 1) B)) ≐ addI
              (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1))))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumParts_high_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := normI_eq_normI_realizesEach hτ hκ
    obtain ⟨c₃, h₃⟩ := normRepLaw_derivable_of_le_realized hτ hκ
    obtain ⟨c₄, h₄⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₅, h₅⟩ := uaddAssocLaw_realized hτ hκ
    obtain ⟨c₆, h₆⟩ := uaddCongrLaw_realized hτ hκ
    obtain ⟨c₇, h₇⟩ := pairAddLaw_realized hτ hκ
    obtain ⟨c₈, h₈⟩ := pairTransLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x y z M e hx hy hz hxd hyd
      hzd => RealizesEach.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- Notation: $u=\mathsf{Add}(x,y)$, $v=\mathsf{Add}(y,z)$ (width $B+1$, depth
      $\le e+19$); $P_{xy}=x^++y^+$, $N_{xy}=x^-+y^-$, $P_{yz}=y^++z^+$, $N_{yz}=y^-+z^-$. The
      two sides are the normal forms of $(P,N)=(u^++z^+,u^-+z^-)$ and of
      $(P',N')=(x^++v^+,x^-+v^-)$, at widths equal to $B+2$; the horizon is $m=B+3$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = B + 3 := ⟨_, rfl⟩
      have hBm : B + 1 ≤ m := by omega
      have hpx := bounded_parts hx hxd m
      have hpy := bounded_parts hy hyd m
      have hpz := bounded_parts hz hzd m
      have hbxy := bounded_sumParts hx hy hxd hyd m
      have hbyz := bounded_sumParts hy hz hyd hzd m
      have hu : (addI x y).size ≤ 30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3 ∧
          (addI x y).depth ≤ e + 9 + 10 := size_depth_normI_of_le hBm hbxy.1 hbxy.2
      have hv : (addI y z).size ≤ 30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3 ∧
          (addI y z).depth ≤ e + 9 + 10 := size_depth_normI_of_le hBm hbyz.1 hbyz.2
      have hpu := bounded_parts hu.1 hu.2 m
      have hpv := bounded_parts hv.1 hv.2 m
      /-- Level A (size $\le K$, depth $\le e+21$): the parts of $x,y,z,u,v$ and the four sums
      $P_{xy},N_{xy},P_{yz},N_{yz}$. -/
      obtain ⟨K, hK⟩ : ∃ K, K = (2 * M + 2) + 12 * (2 * M + 3) * m ^ 2 +
          (2 * (30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3) + 2) := ⟨_, rfl⟩
      have axp : BitSeq.Bounded (posPart x) m K (e + 21) := hpx.1.mono_bdd
      have axn : BitSeq.Bounded (negPart x) m K (e + 21) := hpx.2.mono_bdd
      have ayp : BitSeq.Bounded (posPart y) m K (e + 21) := hpy.1.mono_bdd
      have ayn : BitSeq.Bounded (negPart y) m K (e + 21) := hpy.2.mono_bdd
      have azp : BitSeq.Bounded (posPart z) m K (e + 21) := hpz.1.mono_bdd
      have azn : BitSeq.Bounded (negPart z) m K (e + 21) := hpz.2.mono_bdd
      have aPxy : BitSeq.Bounded (uadd (posPart x) (posPart y)) m K (e + 21) := hbxy.1.mono_bdd
      have aNxy : BitSeq.Bounded (uadd (negPart x) (negPart y)) m K (e + 21) := hbxy.2.mono_bdd
      have aPyz : BitSeq.Bounded (uadd (posPart y) (posPart z)) m K (e + 21) := hbyz.1.mono_bdd
      have aNyz : BitSeq.Bounded (uadd (negPart y) (negPart z)) m K (e + 21) := hbyz.2.mono_bdd
      have aup : BitSeq.Bounded (posPart (addI x y)) m K (e + 21) := hpu.1.mono_bdd
      have aun : BitSeq.Bounded (negPart (addI x y)) m K (e + 21) := hpu.2.mono_bdd
      have avp : BitSeq.Bounded (posPart (addI y z)) m K (e + 21) := hpv.1.mono_bdd
      have avn : BitSeq.Bounded (negPart (addI y z)) m K (e + 21) := hpv.2.mono_bdd
      /-- Level B (depth $\le e+28$): the sums of two sequences of level A: $P,N,P',N'$ and
      the intermediate pairs $(P^a,N^a)=(P_{xy}+z^+,N_{xy}+z^-)$,
      $(P^b,N^b)=(x^++P_{yz},x^-+N_{yz})$. -/
      have bP := bounded_uadd aup azp
      have bN := bounded_uadd aun azn
      have bP' := bounded_uadd axp avp
      have bN' := bounded_uadd axn avn
      have bPa := bounded_uadd aPxy azp
      have bNa := bounded_uadd aNxy azn
      have bPb := bounded_uadd axp aPyz
      have bNb := bounded_uadd axn aNyz
      /-- $u$ represents $(P_{xy},N_{xy})$ and $v$ represents $(P_{yz},N_{yz})$ modulo $2^m$:
      $u^++N_{xy}\equiv_mu^-+P_{xy}$, $v^++N_{yz}\equiv_mv^-+P_{yz}$. -/
      have zxy := (h₁ hyps x y B m M e le_rfl le_rfl hx hy hxd hyd).mono_depth
        (d' := e + 21 + 7 + 48)
      have zyz := (h₁ hyps y z B m M e le_rfl le_rfl hy hz hyd hzd).mono_depth
        (d' := e + 21 + 7 + 48)
      have ru := (h₃ _ _ (B + 1) m m K (e + 21) hBm le_rfl aPxy aNxy).apply (r := 2 * m) (by omega)
        (length_normRepLaw_hyps _ _ _ _) zxy
      have rv := (h₃ _ _ (B + 1) m m K (e + 21) hBm le_rfl aPyz aNyz).apply (r := 2 * m) (by omega)
        (length_normRepLaw_hyps _ _ _ _) zyz
      /-- Step 1, $(P,N)\sim(P^a,N^a)$: add the trivial equivalence of $(z^+,z^-)$ with itself
      to $u^++N_{xy}\equiv_mP_{xy}+u^-$. -/
      have c1 := ((h₄ (negPart (addI x y)) (uadd (posPart x) (posPart y)) m K (e + 21) aun
        aPxy).apply_nil (hyps := hyps) rfl).mono_depth (d' := e + 21 + 7 + 48)
      have e1 := ru.eqSeqs_trans c1
      have rz := (RealizesEach.eqSeqs_refl (hyps := hyps) (bounded_uadd azp azn)).mono_depth
        (d' := e + 21 + 7 + 48)
      have st1 := (h₇ (posPart (addI x y)) (negPart (addI x y)) (uadd (posPart x) (posPart y))
        (uadd (negPart x) (negPart y)) (posPart z) (negPart z) (posPart z) (negPart z) m K
        (e + 21) aup aun aPxy aNxy azp azn azp azn).apply (r := 4 * m) (by omega)
        (length_pairAddLaw_hyps _ _ _ _ _ _ _ _ _) (e1.append rz)
      /-- Step 2, $(P^a,N^a)\sim(P^b,N^b)$: unsigned associativity (twice) and congruence. -/
      have asp := ((h₅ (posPart x) (posPart y) (posPart z) m K (e + 21) axp ayp azp).apply_nil
        (hyps := hyps) rfl).mono_depth (d' := e + 21 + 7 + 48)
      have asn := ((h₅ (negPart x) (negPart y) (negPart z) m K (e + 21) axn ayn azn).apply_nil
        (hyps := hyps) rfl).mono_depth (d' := e + 21 + 7 + 48)
      have st2 := ((h₆ _ _ _ _ m _ _ bPa bPb bNb bNa).apply (r := 4 * m) (by omega)
        (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (asp.append asn.eqSeqs_symm)).left
      /-- Step 3, $(P^b,N^b)\sim(P',N')$: add the trivial equivalence of $(x^+,x^-)$ with
      itself to $P_{yz}+v^-\equiv_mv^++N_{yz}$. -/
      have c3 := ((h₄ (uadd (posPart y) (posPart z)) (negPart (addI y z)) m K (e + 21) aPyz
        avn).apply_nil (hyps := hyps) rfl).mono_depth (d' := e + 21 + 7 + 48)
      have e3 := c3.eqSeqs_trans rv.eqSeqs_symm
      have rx := (RealizesEach.eqSeqs_refl (hyps := hyps) (bounded_uadd axp axn)).mono_depth
        (d' := e + 21 + 7 + 48)
      have st3 := (h₇ (posPart x) (negPart x) (posPart x) (negPart x)
        (uadd (posPart y) (posPart z)) (uadd (negPart y) (negPart z)) (posPart (addI y z))
        (negPart (addI y z)) m K (e + 21) axp axn axp axn aPyz aNyz avp avn).apply (r := 4 * m)
        (by omega) (length_pairAddLaw_hyps _ _ _ _ _ _ _ _ _) (rx.append e3)
      /-- Transitivity, twice: $(P,N)\sim(P',N')$, i.e. $P+N'\equiv_mP'+N$. -/
      have t1 := (h₈ _ _ _ _ _ _ m _ _ bP bN bPa bNa bPb bNb).apply (r := 4 * m) (by omega)
        (length_pairTransLaw_hyps _ _ _ _ _ _ _) (st1.append st2)
      have t2 := (h₈ _ _ _ _ _ _ m _ _ bP bN bPb bNb bP' bN').apply (r := 4 * m) (by omega)
        (length_pairTransLaw_hyps _ _ _ _ _ _ _) (t1.append st3)
      /-- $P,N$ and $P',N'$ vanish from $B+2$ on; conclusion by the engine at depth
      $(e+28)+48$. -/
      have zuz := (h₁ hyps (addI x y) z (B + 1) m
        (30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3 + M) (e + 9 + 10) le_rfl
        (Nat.le_succ B) (hu.1.trans (Nat.le_add_right _ _)) (hz.trans (Nat.le_add_left _ _)) hu.2
        (hzd.trans (by omega))).mono_depth (d' := e + 21 + 7 + 48)
      have zxv := (h₁ hyps x (addI y z) (B + 1) m
        (30 * (12 * (2 * M + 3) * m ^ 2 + 1) * (m + 1) ^ 3 + M) (e + 9 + 10) (Nat.le_succ B)
        le_rfl (hx.trans (Nat.le_add_left _ _)) (hv.1.trans (Nat.le_add_right _ _))
        (hxd.trans (by omega)) hv.2).mono_depth (d' := e + 21 + 7 + 48)
      have key := h₂ hyps _ _ _ _ m _ (e + 21 + 7) _ _ _ (W := max (B + 1) B + 1)
        (W' := max B (B + 1) + 1) (by omega) bP bN bP' bN'
        (zuz.zeroSeqs_append_mono (by omega) le_rfl)
        (zxv.zeroSeqs_append_mono (by omega) le_rfl) t2
      have fin : RealizesEach _ hyps (e + 76) _
          (addI ((addI x y).pad (le_max_left (B + 1) B)) (z.pad (le_max_right (B + 1) B)) ≐
            addI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))) := (by
        rw [addI_pad_pad, addI_pad_pad]
        exact key.mono_depth)
      subst hK
      subst hm
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `addI_assoc.pack`. -/
def addI_assoc.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y z : Interface V B) :
    List (Derivation V) :=
  (addI_assoc.pack τ κ).1 V B x y z

/-- `addI_assoc_derivesEach` with the generator named. -/
@[blueprint "uni:addi-assoc-realized"
  (statement := /-- The statement `addI\_assoc\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addI_assoc_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y z : Interface V B)
      (M e : ℕ),
      x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
        RealizesEach (addI_assoc.gen τ κ V B x y z) hyps (e + 76) (c * ((B + 1) * (M + 1)) ^ c)
          (addI ((addI x y).pad (le_max_left (B + 1) B)) (z.pad (le_max_right (B + 1) B)) ≐ addI
            (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))) :=
  (addI_assoc.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_assoc_derivesEach`, from the pack. -/
theorem addI_assoc' : type_of% @TC0SubExp.ArithImpl.addI_assoc_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_assoc_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y z M e h1 h2 h3 h4 h5 h6
  exact (hc hyps x y z M e h1 h2 h3 h4 h5 h6).derivesEach

/-- `addAssocLaw_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addAssocLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) →
         List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addAssocLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).Realized (ρ B) addD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    classical
    obtain ⟨c₁, h₁⟩ := addI_assoc_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The formal inputs have size $B+1$ and depth $0$: depth $76\le d_0$. -/
      have hin₀ := depth_size_input (m := 3) (B := B) 0
      have hin₁ := depth_size_input (m := 3) (B := B) 1
      have hin₂ := depth_size_input (m := 3) (B := B) 2
      have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).hyps} (input 0)
        (input 1) (input 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le hin₁.1.le hin₂.1.le
      have fin := Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl)
        (addAssocLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `addAssocLaw.pack`. -/
def addAssocLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addAssocLaw B))) :=
  (addAssocLaw.pack τ κ).1 B

/-- `addAssocLaw_derivable` with the generator named. -/
@[blueprint "uni:addassoclaw-realized"
  (statement := /-- The statement `addAssocLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addAssocLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).Realized (addAssocLaw.gen τ κ B) addD₀
          (c * B ^ c) :=
  (addAssocLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `addAssocLaw_derivable`, from the pack. -/
theorem addAssocLaw' : type_of% @TC0SubExp.ArithImpl.addAssocLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := addAssocLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `constZero_parts_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def constZero_parts.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (B n : ℕ),
          RealizesEach (ρ V B n) hyps 11 (c * ((n + 1) * (1 + 1)) ^ c)
            (BitSeq.zeroSeqs (posPart (Interface.const B 0 : Interface V B)) 0 n ++ BitSeq.zeroSeqs
              (negPart (Interface.const B 0 : Interface V B)) 0 n)} :=
  ⟨_, fun hτ => by
    obtain ⟨c, hc⟩ := partsHighLaw_realized hτ
    refine ⟨c, fun {V} _ hyps B n => ?_⟩
    have h0 := size_depth_const_zero (V := V) 0
    rw [(parts_const_zero B).1, (parts_const_zero B).2]
    exact (hc (Interface.const 0 0 : Interface V 0) n 1 1 h0.1 h0.2).apply_nil rfl⟩

/-- The generator of `constZero_parts.pack`. -/
def constZero_parts.gen (τ : TautFam) (V : Type u) [DecidableEq V] (B n : ℕ) :
    List (Derivation V) :=
  (constZero_parts.pack τ).1 V B n

/-- `constZero_parts_derivesEach` with the generator named. -/
@[blueprint "uni:constzero-parts-realized"
  (statement := /-- The statement `constZero\_parts\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem constZero_parts_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (B n : ℕ),
        RealizesEach (constZero_parts.gen τ V B n) hyps 11 (c * ((n + 1) * (1 + 1)) ^ c)
          (BitSeq.zeroSeqs (posPart (Interface.const B 0 : Interface V B)) 0 n ++ BitSeq.zeroSeqs
            (negPart (Interface.const B 0 : Interface V B)) 0 n) :=
  (constZero_parts.pack τ).2 hτ

/-- The statement of the library, `constZero_parts_derivesEach`, from the pack. -/
theorem constZero_parts' : type_of% @TC0SubExp.ArithImpl.constZero_parts_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := constZero_parts_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps B n
  exact (hc hyps B n).derivesEach

/-- `const_zero_can_derives` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack without a
constant. The proof is the proof of the library after renaming. -/
def const_zero_can.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (W : ℕ),
          Realizes (ρ V W) hyps 1 (W + 4) (Interface.const W 0 : Interface V W).canSeq} :=
  ⟨_, by
    intro V hyps _ W
    have h := size_depth_const_zero (V := V) W
    have h' := size_depth_canSeq_le (x := (Interface.const W 0 : Interface V W)) le_rfl le_rfl
    have e : (Interface.const W 0 : Interface V W).canSeq =
        ([Formula.bot] ⟹ (Interface.const W 0 : Interface V W).mags) := by
      rw [Interface.canSeq, (const_zero_bits W).1]
    rw [e] at h' ⊢
    exact (Realizes.bot_nil.weaken_le (L := W + 2) (List.Subset.refl _) (List.nil_subset _)
      (by omega) (by omega)).mono_bounds le_rfl (by omega)⟩

/-- The generator of `const_zero_can.pack`. -/
def const_zero_can.gen (V : Type u) [DecidableEq V] (W : ℕ) : Derivation V :=
  (const_zero_can.pack).1 V W

/-- `const_zero_can_derives` with the generator named. -/
@[blueprint "uni:const-zero-can-realized"
  (statement := /-- The statement `const\_zero\_can\_derives` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem const_zero_can_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (W : ℕ),
        Realizes (const_zero_can.gen V W) hyps 1 (W + 4)
          (Interface.const W 0 : Interface V W).canSeq :=
  (const_zero_can.pack).2

/-- The statement of the library, `const_zero_can_derives`, from the pack. -/
theorem const_zero_can' : type_of% @TC0SubExp.ArithImpl.const_zero_can_derives.{u} := by
  classical
  intro V hyps W
  exact ((const_zero_can_realizes) W).derives

/-- `addI_zero_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addI_zero.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Derivation V →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
        (x : Interface V B) (M e t : ℕ),
        x.size ≤ M → x.depth ≤ e → Realizes π₁ hyps (e + 58) t x.canSeq →
          RealizesEach (ρ V B x π₁) hyps (e + 58) (c * ((B + 1) * (M + t + 1)) ^ c)
            (addI x (Interface.const B 0) ≐ x)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumParts_high_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := normI_eq_realizesEach hτ hκ
    obtain ⟨c₃, h₃⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₄, h₄⟩ := uaddCongrLaw_realized hτ hκ
    obtain ⟨c₅, h₅⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₆, h₆⟩ := constZero_parts_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V B} _ _ hyps x M e t hx hxd hcan => ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc B M₁)
      /-- Notation: $o=\underline0$ of width $B$; $x$ and $o$ have size $\le M_1+B+1$ and depth
      $\le e+1$. The left side is the normal form at width $B+1$ of
      $(P,N)=(x^++o^+,x^-+o^-)$, the right side $x$ represents $(x^+,x^-)$; horizon $m=B+2$;
      $K$ is a common size bound of all operands. -/
      have ho := size_depth_const_zero (V := V) B
      have hx₂ : x.size ≤ M₁ + B + 1 := by omega
      have ho₂ : (Interface.const B 0 : Interface V B).size ≤ M₁ + B + 1 := by omega
      have hxd₂ : x.depth ≤ e + 1 := by omega
      have hod₂ : (Interface.const B 0 : Interface V B).depth ≤ e + 1 := by omega
      have hpx := bounded_parts hx₂ hxd₂ (B + 2)
      have hpo := bounded_parts ho₂ hod₂ (B + 2)
      have hb := bounded_sumParts hx₂ ho₂ hxd₂ hod₂ (B + 2)
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (2 * (M₁ + B + 1) + 3) * (B + 2) ^ 2 +
          (2 * (M₁ + B + 1) + 2) := ⟨_, rfl⟩
      have bP : BitSeq.Bounded (uadd (posPart x) (posPart (Interface.const B 0))) (B + 2) K
          (e + 1 + 9) := hb.1.mono_bdd
      have bN : BitSeq.Bounded (uadd (negPart x) (negPart (Interface.const B 0))) (B + 2) K
          (e + 1 + 9) := hb.2.mono_bdd
      have bxp : BitSeq.Bounded (posPart x) (B + 2) K (e + 1 + 9) := hpx.1.mono_bdd
      have bxn : BitSeq.Bounded (negPart x) (B + 2) K (e + 1 + 9) := hpx.2.mono_bdd
      /-- $P,N$ vanish from $B+1$ on; the parts of $o$ vanish. -/
      have hz := (h₁ hyps x (Interface.const B 0) B (B + 2) (M₁ + B + 1) (e + 1) le_rfl le_rfl hx₂
        ho₂ hxd₂ hod₂).mono_depth (d' := e + 1 + 9 + 48)
      have hzo := (h₆ hyps B (B + 2)).mono_depth (d' := e + 1 + 9 + 48)
      /-- $x^++o^+\equiv_mx^+$ and $x^-+o^-\equiv_mx^-$ (zero law). -/
      have zp := ((h₅ (posPart x) (posPart (Interface.const B 0)) (B + 2) _ _ hpx.1 hpo.1).apply
        (r := B + 2) (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl) hzo.left).left
      have zn := ((h₅ (negPart x) (negPart (Interface.const B 0)) (B + 2) _ _ hpx.2 hpo.2).apply
        (r := B + 2) (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl) hzo.right).left
      /-- The pairs are equivalent: $(x^++o^+)+x^-\equiv_mx^++x^-\equiv_mx^++(x^-+o^-)$
      (congruence, twice). -/
      have rp := (RealizesEach.eqSeqs_refl (hyps := hyps) bxp).mono_depth (d' := e + 1 + 9 + 48)
      have rn := (RealizesEach.eqSeqs_refl (hyps := hyps) bxn).mono_depth (d' := e + 1 + 9 + 48)
      have sa := ((h₄ _ _ _ _ (B + 2) _ _ bP bxp bxn bxn).apply (r := 4 * (B + 2)) (by omega)
        (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (zp.append rn)).left
      have sb := ((h₄ _ _ _ _ (B + 2) _ _ bxp bxp bxn bN).apply (r := 4 * (B + 2)) (by omega)
        (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (rp.append zn.eqSeqs_symm)).left
      have heq := sa.eqSeqs_trans sb
      /-- $x$ represents $(x^+,x^-)$: commutativity. -/
      have hrep := ((h₃ (posPart x) (negPart x) (B + 2) _ _ bxp bxn).apply_nil
        (hyps := hyps) rfl).mono_depth (d' := e + 1 + 9 + 48)
      have key := h₂ hyps _ _ x (posPart x) (negPart x) (B + 2) K (e + 1 + 9) _ _ _ _
        (W := B + 1) (by omega) bP bN (by omega) (by omega) bxp.mono_bdd bxn.mono_bdd hz
        (hcan.mono_bounds (by omega) (by omega : t ≤ M₁)) hrep heq
      have fin : RealizesEach _ hyps (e + 58) _ (addI x (Interface.const B 0) ≐ x) :=
        key.mono_depth
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `addI_zero.pack`. -/
def addI_zero.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x : Interface V B) (π₁ : Derivation V) :
    List (Derivation V) :=
  (addI_zero.pack τ κ).1 V B x π₁

/-- `addI_zero_derivesEach` with the generator named. -/
@[blueprint "uni:addi-zero-realized"
  (statement := /-- The statement `addI\_zero\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addI_zero_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
      (x : Interface V B) (M e t : ℕ),
      x.size ≤ M → x.depth ≤ e → Realizes π₁ hyps (e + 58) t x.canSeq →
        RealizesEach (addI_zero.gen τ κ V B x π₁) hyps (e + 58) (c * ((B + 1) * (M + t + 1)) ^ c)
          (addI x (Interface.const B 0) ≐ x) :=
  (addI_zero.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_zero_derivesEach`, from the pack. -/
theorem addI_zero' : type_of% @TC0SubExp.ArithImpl.addI_zero_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_zero_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x M e t h1 h2 h3
  obtain ⟨_, h3'⟩ := h3.exists_realizes
  exact (hc hyps x M e t h1 h2 h3').derivesEach

/-- `addZeroLaw_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addZeroLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) → List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addZeroLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).Realized (ρ B) addD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    classical
    obtain ⟨c₁, h₁⟩ := addI_zero_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- $\mathrm{Can}(x)$ is a hypothesis of the law (size $B+2$); depth $58\le d_0$. -/
      have hsd := size_depth_canSeq_le (x := (input 0 : Interface (ArithVar 1 B) B)) le_rfl le_rfl
      have hin := depth_size_input (m := 1) (B := B) 0
      have hcan : Realizes _ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).hyps}
          (0 + 58) (B + 2) (input 0 : Interface (ArithVar 1 B) B).canSeq :=
        Realizes.hyp_le (mem_canSeqs 0) (by omega) (by omega)
      have key := h₁ _ (input 0) (B + 1) 0 (B + 2) hin.2.le hin.1.le hcan
      have fin := Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl)
        (addZeroLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `addZeroLaw.pack`. -/
def addZeroLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addZeroLaw B))) :=
  (addZeroLaw.pack τ κ).1 B

/-- `addZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:addzerolaw-realized"
  (statement := /-- The statement `addZeroLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem addZeroLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).Realized (addZeroLaw.gen τ κ B) addD₀
          (c * B ^ c) :=
  (addZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `addZeroLaw_derivable`, from the pack. -/
theorem addZeroLaw' : type_of% @TC0SubExp.ArithImpl.addZeroLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := addZeroLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `magSeq_or_derives` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack without a
constant. The proof is the proof of the library after renaming. -/
def magSeq_or.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → ℕ → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} {x : Interface V B} {M e : ℕ} [DecidableEq V]
        (_hM : x.size ≤ M) (_he : x.depth ≤ e) (i : ℕ),
          Realizes (ρ V B x i) hyps (e + 1) (6 * M + 4) ([magSeq x i] ⟹ [Formula.or x.mags])} :=
  ⟨fun V _ B x i =>
    if h : i < B then orIntroLe.gen (x.mag ⟨i, h⟩) x.mags
    else weakenLe.gen [Formula.bot] [] [Formula.bot] [Formula.or x.mags]
      (rule₀Le.gen ([Formula.bot] ⟹ [])),
  fun {V hyps B x M e} _ hM he i => by
    have ho := size_depth_or_mags x
    by_cases h : i < B
    · simp only [h, ↓reduceDIte]
      rw [magSeq_of_lt x h]
      exact (Realizes.or_intro_le (As := x.mags) (N := M) (List.mem_ofFn.2 ⟨⟨i, h⟩, rfl⟩)
        (by omega) (by omega)).mono_bounds le_rfl (by omega)
    · simp only [h, ↓reduceDIte]
      rw [magSeq_of_le x (not_lt.1 h)]
      have h1 : (Formula.or x.mags).size ≤ M := ho.1.trans hM
      have h2 : (Formula.or x.mags).depth ≤ e + 1 := by omega
      clear ho
      generalize Formula.or x.mags = O at h1 h2 ⊢
      exact ((Realizes.bot_nil.mono_depth (d' := e + 1)).weaken_le (L := M + 2)
        (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)).mono_bounds le_rfl
        (by omega)⟩

/-- The generator of `magSeq_or.pack`. -/
def magSeq_or.gen (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B) (i : ℕ) : Derivation V :=
  (magSeq_or.pack).1 V B x i

/-- `magSeq_or_derives` with the generator named. -/
@[blueprint "uni:magseq-or-realized"
  (statement := /-- The statement `magSeq\_or\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem magSeq_or_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} {x : Interface V B} {M e : ℕ} [DecidableEq V]
      (_hM : x.size ≤ M) (_he : x.depth ≤ e) (i : ℕ),
        Realizes (magSeq_or.gen V B x i) hyps (e + 1) (6 * M + 4)
          ([magSeq x i] ⟹ [Formula.or x.mags]) :=
  (magSeq_or.pack).2

/-- The statement of the library, `magSeq_or_derives`, from the pack. -/
theorem magSeq_or' : type_of% @TC0SubExp.ArithImpl.magSeq_or_derives.{u} := by
  classical
  intro V hyps B x M e hM he i
  exact ((magSeq_or_realizes) hM he i).derives

/-- `addI_neg_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addI_neg.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x : Interface V B)
        (M e : ℕ),
        x.size ≤ M → x.depth ≤ e →
          RealizesEach (ρ V B x) hyps (e + 59) (c * ((B + 1) * (M + 1)) ^ c)
            (addI x x.neg ≐ Interface.const (B + 1) 0)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumParts_high_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := normI_eq_realizesEach hτ hκ
    obtain ⟨c₃, h₃⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₄, h₄⟩ := uaddCongrLaw_realized hτ hκ
    obtain ⟨c₅, h₅⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₆, h₆⟩ := constZero_parts_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x M e hx hxd =>
      RealizesEach.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- Notation: $y=\mathsf{Neg}\,x$ (size $\le2M+3$, depth $\le e+2$), $o=\underline0$ of
      width $B+1$. The left side is the normal form at width $B+1$ of
      $(P,N)=(x^++y^+,x^-+y^-)$ (depth $\le e+11$), the right side $o$ represents
      $(o^+,o^-)$; horizon $m=B+2$; $K$ is a common size bound of all operands. -/
      have hny := size_depth_neg_le x
      have ho := size_depth_const_zero (V := V) (B + 1)
      have hx₂ : x.size ≤ 2 * M + 3 := by omega
      have hy₂ : x.neg.size ≤ 2 * M + 3 := by omega
      have hxd₂ : x.depth ≤ e + 2 := by omega
      have hyd₂ : x.neg.depth ≤ e + 2 := by omega
      have hod₂ : (Interface.const (B + 1) 0 : Interface V (B + 1)).depth ≤ e + 2 := by omega
      have hpx := bounded_parts hx₂ hxd₂ (B + 2)
      have hpy := bounded_parts hy₂ hyd₂ (B + 2)
      have hpo := bounded_parts ho.1 hod₂ (B + 2)
      have hb := bounded_sumParts hx₂ hy₂ hxd₂ hyd₂ (B + 2)
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (2 * (2 * M + 3) + 3) * (B + 2) ^ 2 +
          (2 * (2 * M + 3) + 2) + (2 * (B + 1 + 1) + 2) := ⟨_, rfl⟩
      have bP : BitSeq.Bounded (uadd (posPart x) (posPart x.neg)) (B + 2) K (e + 2 + 9) :=
        hb.1.mono_bdd
      have bN : BitSeq.Bounded (uadd (negPart x) (negPart x.neg)) (B + 2) K (e + 2 + 9) :=
        hb.2.mono_bdd
      have bop : BitSeq.Bounded (posPart (Interface.const (B + 1) 0 : Interface V (B + 1)))
          (B + 2) K (e + 2 + 9) := hpo.1.mono_bdd
      have bon : BitSeq.Bounded (negPart (Interface.const (B + 1) 0 : Interface V (B + 1)))
          (B + 2) K (e + 2 + 9) := hpo.2.mono_bdd
      /-- $P,N$ vanish from $B+1$ on; the parts of $o$ vanish. -/
      have hz := (h₁ hyps x x.neg B (B + 2) (2 * M + 3) (e + 2) le_rfl le_rfl hx₂ hy₂ hxd₂
        hyd₂).mono_depth (d' := e + 2 + 9 + 48)
      have hzo := (h₆ hyps (B + 1) (B + 2)).mono_depth (d' := e + 2 + 9 + 48)
      /-- Bit by bit: $y^+_i\Leftrightarrow x^-_i$ and $y^-_i\Leftrightarrow x^+_i$, from
      $|x|_i\Rightarrow\bigvee_jx_j$. -/
      have hbit : ∀ i, RealizesEach _ hyps (e + 2 + 9 + 48) _
          (Formula.iffSeqs (posPart x.neg i) (negPart x i) ++
            Formula.iffSeqs (negPart x.neg i) (posPart x i)) := fun i =>
        Law.realizes_step_of_abstract (hτ _) _ addNegPartsLaw_valid (k := 6) (by decide) _
          (addNegPartsLaw_subst x.sign (magSeq x i) (Formula.or x.mags))
            (addNegParts_atoms hx hxd i)
          (by omega) (RealizesEach.single (magSeq_or_realizes hx hxd i).mono_depth)
      have yp : RealizesEach _ hyps (e + 2 + 9 + 48) _
          (BitSeq.eqSeqs (posPart x.neg) (negPart x) (B + 2)) :=
        RealizesEach.eqSeqs fun i _ => (hbit i).left
      have yn : RealizesEach _ hyps (e + 2 + 9 + 48) _
          (BitSeq.eqSeqs (negPart x.neg) (posPart x) (B + 2)) :=
        RealizesEach.eqSeqs fun i _ => (hbit i).right
      /-- $P=x^++y^+\equiv_mx^++x^-\equiv_mx^-+x^+\equiv_mx^-+y^-=N$ (congruence,
      commutativity, congruence). -/
      have rp := (RealizesEach.eqSeqs_refl (hyps := hyps) hpx.1).mono_depth
        (d' := e + 2 + 9 + 48)
      have rn := (RealizesEach.eqSeqs_refl (hyps := hyps) hpx.2).mono_depth
        (d' := e + 2 + 9 + 48)
      have s1 := ((h₄ _ _ _ _ (B + 2) _ _ hpx.1 hpx.1 hpy.1 hpx.2).apply (r := 4 * (B + 2))
        (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (rp.append yp)).left
      have s2 := ((h₃ (posPart x) (negPart x) (B + 2) _ _ hpx.1 hpx.2).apply_nil
        (hyps := hyps) rfl).mono_depth (d' := e + 2 + 9 + 48)
      have s3 := ((h₄ _ _ _ _ (B + 2) _ _ hpx.2 hpx.2 hpx.1 hpy.2).apply (r := 4 * (B + 2))
        (by omega) (length_uaddCongrLaw_hyps _ _ _ _ le_rfl) (rn.append yn.eqSeqs_symm)).left
      have hPN := (s1.eqSeqs_trans s2).eqSeqs_trans s3
      /-- The pairs are equivalent: $P+o^-\equiv_mP\equiv_mN\equiv_mN+o^+\equiv_mo^++N$ (zero
      law twice, commutativity). -/
      have a1 := ((h₅ _ _ (B + 2) K (e + 2 + 9) bP bon).apply (r := B + 2) (by omega)
        (length_uaddZeroLaw_hyps _ _ le_rfl) hzo.right).left
      have a2 := ((h₅ _ _ (B + 2) K (e + 2 + 9) bN bop).apply (r := B + 2) (by omega)
        (length_uaddZeroLaw_hyps _ _ le_rfl) hzo.left).left
      have a3 := ((h₃ _ _ (B + 2) K (e + 2 + 9) bop bN).apply_nil (hyps := hyps) rfl).mono_depth
        (d' := e + 2 + 9 + 48)
      have heq := (a1.eqSeqs_trans hPN).eqSeqs_trans
        (a2.eqSeqs_symm.eqSeqs_trans a3.eqSeqs_symm)
      /-- $o$ is canonical and represents $(o^+,o^-)$ (commutativity). -/
      have hrep := ((h₃ _ _ (B + 2) K (e + 2 + 9) bop bon).apply_nil (hyps := hyps)
        rfl).mono_depth (d' := e + 2 + 9 + 48)
      have hcan := (const_zero_can_realizes (V := V) (hyps := hyps) (B + 1)).mono_depth
        (d' := e + 2 + 9 + 48)
      have key := h₂ hyps _ _ (Interface.const (B + 1) 0 : Interface V (B + 1)) _ _ (B + 2) K
        (e + 2 + 9) _ _ _ _ (W := B + 1) (by omega) bP bN (by omega) (by omega) bop.mono_bdd
        bon.mono_bdd hz hcan hrep heq
      have fin : RealizesEach _ hyps (e + 59) _ (addI x x.neg ≐ Interface.const (B + 1) 0) :=
        key.mono_depth
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `addI_neg.pack`. -/
def addI_neg.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x : Interface V B) :
    List (Derivation V) :=
  (addI_neg.pack τ κ).1 V B x

/-- `addI_neg_derivesEach` with the generator named. -/
@[blueprint "uni:addi-neg-realized"
  (statement := /-- The statement `addI\_neg\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addI_neg_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x : Interface V B)
      (M e : ℕ),
      x.size ≤ M → x.depth ≤ e →
        RealizesEach (addI_neg.gen τ κ V B x) hyps (e + 59) (c * ((B + 1) * (M + 1)) ^ c)
          (addI x x.neg ≐ Interface.const (B + 1) 0) :=
  (addI_neg.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_neg_derivesEach`, from the pack. -/
theorem addI_neg' : type_of% @TC0SubExp.ArithImpl.addI_neg_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_neg_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x M e h1 h2
  exact (hc hyps x M e h1 h2).derivesEach

/-- `addNegLaw_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addNegLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) → List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addNegLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAdd addTemplate).addNegLaw B).Realized (ρ B) addD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    classical
    obtain ⟨c₁, h₁⟩ := addI_neg_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      have hin := depth_size_input (m := 1) (B := B) 0
      have key := h₁ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addNegLaw B).hyps} (input 0)
        (B + 1) 0 hin.2.le hin.1.le
      have fin := Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl)
        (addNegLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `addNegLaw.pack`. -/
def addNegLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addNegLaw B))) :=
  (addNegLaw.pack τ κ).1 B

/-- `addNegLaw_derivable` with the generator named. -/
@[blueprint "uni:addneglaw-realized"
  (statement := /-- The statement `addNegLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem addNegLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAdd addTemplate).addNegLaw B).Realized (addNegLaw.gen τ κ B) addD₀
          (c * B ^ c) :=
  (addNegLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `addNegLaw_derivable`, from the pack. -/
theorem addNegLaw' : type_of% @TC0SubExp.ArithImpl.addNegLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := addNegLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `addI_nonneg_aux` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a constant
in front. The proof is the proof of the library after renaming. -/
def addI_nonneg_aux.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → Derivation V →
         Derivation V → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ π₂ : Derivation V} [DecidableEq V]
        (hyps : Set (Sequent V)) (x y : Interface V B) (M e t₁ t₂ : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → Realizes π₁ hyps (e + 32) t₁ x.nnSeq →
        Realizes π₂ hyps (e + 32) t₂ y.nnSeq →
          RealizesEach (ρ V B x y π₁ π₂) hyps (e + 32) (c * ((B + 1) * (M + t₁ + t₂ + 1)) ^ c)
            (BitSeq.zeroSeqs (uadd (negPart x) (negPart y)) 0 (B + 1) ++ [(addI x y).nnSeq])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := partsNonnegLaw_realized hτ
    obtain ⟨c₂, h₂⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := ultZeroLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ _ _ hyps x y M e t₁ t₂ hx hy hxd
      hyd hnx hny => ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc B M₁)
      have hx₁ : x.size ≤ M₁ := by omega
      have hy₁ : y.size ≤ M₁ := by omega
      have hpx := bounded_parts hx₁ hxd (B + 1)
      have hpy := bounded_parts hy₁ hyd (B + 1)
      have hb := bounded_sumParts hx₁ hy₁ hxd hyd (B + 1)
      /-- $x^-\equiv_{B+1}\underline0$ and $y^-\equiv_{B+1}\underline0$ (the parts of a
      nonnegative interface). -/
      have zx := ((h₁ x (B + 1) M₁ e hx₁ hxd).apply (r := 1) (by omega)
        (length_partsNonnegLaw_hyps x (B + 1))
        (RealizesEach.single (hnx.mono_bounds le_rfl (by omega : t₁ ≤ M₁)))).right
      have zy := ((h₁ y (B + 1) M₁ e hy₁ hyd).apply (r := 1) (by omega)
        (length_partsNonnegLaw_hyps y (B + 1))
        (RealizesEach.single (hny.mono_bounds le_rfl (by omega : t₂ ≤ M₁)))).right
      /-- $N=x^-+y^-\equiv_{B+1}x^-$ (zero law), hence $N\equiv_{B+1}\underline0$. -/
      have zN := (((h₂ (negPart x) (negPart y) (B + 1) _ _ hpx.2 hpy.2).apply (r := B + 1)
        (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl) zy).left).zeroSeqs_of_eqSeqs_zeroSeqs zx
      /-- Nothing is below zero: the sign bit $P<_{B+1}N$ of $\mathsf{Add}(x,y)$ is false. -/
      have hL := (h₃ (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (B + 1) _ _
        hb.1 hb.2).apply (r := B + 1) (by omega) (length_ultZeroLaw_hyps _ _ _) zN
      have fin := zN.append hL
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `addI_nonneg_aux.pack`. -/
def addI_nonneg_aux.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (π₁ π₂ : Derivation V) :
    List (Derivation V) :=
  (addI_nonneg_aux.pack τ κ).1 V B x y π₁ π₂

/-- `addI_nonneg_aux` with the generator named. -/
@[blueprint "uni:addi-nonneg-aux-realized"
  (statement := /-- The statement `addI\_nonneg\_aux` of the library with its derivations named: the
    generator of this pack, a function of the data of the statement and not of its bounds, realizes
    it, relative to the generators that are its parameters. -/)]
theorem addI_nonneg_aux_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ π₂ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
      (x y : Interface V B) (M e t₁ t₂ : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → Realizes π₁ hyps (e + 32) t₁ x.nnSeq →
      Realizes π₂ hyps (e + 32) t₂ y.nnSeq →
        RealizesEach (addI_nonneg_aux.gen τ κ V B x y π₁ π₂) hyps (e + 32)
          (c * ((B + 1) * (M + t₁ + t₂ + 1)) ^ c)
          (BitSeq.zeroSeqs (uadd (negPart x) (negPart y)) 0 (B + 1) ++ [(addI x y).nnSeq]) :=
  (addI_nonneg_aux.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_nonneg_aux`, from the pack. -/
theorem addI_nonneg_aux' : type_of% @TC0SubExp.ArithImpl.addI_nonneg_aux.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_nonneg_aux_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y M e t₁ t₂ h1 h2 h3 h4 h5 h6
  obtain ⟨_, h5'⟩ := h5.exists_realizes
  obtain ⟨_, h6'⟩ := h6.exists_realizes
  exact (hc hyps x y M e t₁ t₂ h1 h2 h3 h4 h5' h6').derivesEach

/-- `addI_nonneg_derives` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addI_nonneg.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → Derivation V →
         Derivation V → Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ π₂ : Derivation V} [DecidableEq V]
        (hyps : Set (Sequent V)) (x y : Interface V B) (M e t₁ t₂ : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → Realizes π₁ hyps (e + 32) t₁ x.nnSeq →
        Realizes π₂ hyps (e + 32) t₂ y.nnSeq →
          Realizes (ρ V B x y π₁ π₂) hyps (e + 32) (c * ((B + 1) * (M + t₁ + t₂ + 1)) ^ c)
            (addI x y).nnSeq} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c, hc⟩ := addI_nonneg_aux_realizesEach hτ hκ
    exact ⟨c, fun hyps x y M e t₁ t₂ hx hy hxd hyd h₁ h₂ =>
      (hc hyps x y M e t₁ t₂ hx hy hxd hyd h₁ h₂).right.head⟩⟩

/-- The generator of `addI_nonneg.pack`. -/
def addI_nonneg.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (π₁ π₂ : Derivation V) :
    Derivation V :=
  (addI_nonneg.pack τ κ).1 V B x y π₁ π₂

/-- `addI_nonneg_derives` with the generator named. -/
@[blueprint "uni:addi-nonneg-realized"
  (statement := /-- The statement `addI\_nonneg\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem addI_nonneg_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ π₂ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
      (x y : Interface V B) (M e t₁ t₂ : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → Realizes π₁ hyps (e + 32) t₁ x.nnSeq →
      Realizes π₂ hyps (e + 32) t₂ y.nnSeq →
        Realizes (addI_nonneg.gen τ κ V B x y π₁ π₂) hyps (e + 32)
          (c * ((B + 1) * (M + t₁ + t₂ + 1)) ^ c) (addI x y).nnSeq :=
  (addI_nonneg.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_nonneg_derives`, from the pack. -/
theorem addI_nonneg' : type_of% @TC0SubExp.ArithImpl.addI_nonneg_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_nonneg_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y M e t₁ t₂ h1 h2 h3 h4 h5 h6
  obtain ⟨_, h5'⟩ := h5.exists_realizes
  obtain ⟨_, h6'⟩ := h6.exists_realizes
  exact (hc hyps x y M e t₁ t₂ h1 h2 h3 h4 h5' h6').derives

/-- `addNonnegLaw_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addNonnegLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) →
         List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).Realized (ρ B) addD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    classical
    obtain ⟨c₁, h₁⟩ := addI_nonneg_realizes hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The sequents $x^\pm\Rightarrow$, $y^\pm\Rightarrow$ are hypotheses of the law (size
      $\le B+2$); depth $32\le d_0$. -/
      have hin₀ := depth_size_input (m := 2) (B := B) 0
      have hin₁ := depth_size_input (m := 2) (B := B) 1
      have hs₀ := size_depth_nnSeq (input 0 : Interface (ArithVar 2 B) B)
      have hs₁ := size_depth_nnSeq (input 1 : Interface (ArithVar 2 B) B)
      have hn₀ : Realizes _ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).hyps}
          (0 + 32) (B + 2) (input 0 : Interface (ArithVar 2 B) B).nnSeq :=
        Realizes.hyp_le (by simp [ArithTemplates.addNonnegLaw]) (by omega) (by omega)
      have hn₁ : Realizes _ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).hyps}
          (0 + 32) (B + 2) (input 1 : Interface (ArithVar 2 B) B).nnSeq :=
        Realizes.hyp_le (by simp [ArithTemplates.addNonnegLaw]) (by omega) (by omega)
      have key := h₁ _ (input 0) (input 1) (B + 1) 0 _ _ hin₀.2.le hin₁.2.le hin₀.1.le hin₁.1.le
        hn₀ hn₁
      have fin := Law.Realized.of_concl_eq
        ((RealizesEach.single key).mono_bounds (d' := addD₀) (by decide) le_rfl)
        (addNonnegLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `addNonnegLaw.pack`. -/
def addNonnegLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B))) :=
  (addNonnegLaw.pack τ κ).1 B

/-- `addNonnegLaw_derivable` with the generator named. -/
@[blueprint "uni:addnonneglaw-realized"
  (statement := /-- The statement `addNonnegLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addNonnegLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).Realized (addNonnegLaw.gen τ κ B) addD₀
          (c * B ^ c) :=
  (addNonnegLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `addNonnegLaw_derivable`, from the pack. -/
theorem addNonnegLaw' : type_of% @TC0SubExp.ArithImpl.addNonnegLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := addNonnegLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `addI_eqZero_derivesEach` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addI_eqZero.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B →
         Derivation V → Derivation V → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ π₂ : Derivation V} {π₃ : List (Derivation V)}
        [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B) (M e t₁ t₂ t₃ : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → Realizes π₁ hyps (e + 32) t₁ x.nnSeq →
        Realizes π₂ hyps (e + 32) t₂ y.nnSeq →
        RealizesEach π₃ hyps (e + 32) t₃ (addI x y ≐ Interface.const (B + 1) 0) →
          RealizesEach (ρ V B x y π₁ π₂ π₃) hyps (e + 32)
            (c * ((B + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c) (x ≐ Interface.const B 0)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := addI_nonneg_aux_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := usubAddLaw_realized hτ hκ
    obtain ⟨c₃, h₃⟩ := uaddZeroLaw_realized hτ hκ
    obtain ⟨c₄, h₄⟩ := uaddEqZeroLaw_realized hτ hκ
    obtain ⟨c₅, h₅⟩ := partsHighLaw_realized hτ
    obtain ⟨c₆, h₆⟩ := partsNonnegLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ _ _ _ hyps x y M e t₁ t₂ t₃ hx hy
      hxd hyd hnx hny hw => ?main⟩
    case main =>
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + t₃ := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc B M₁)
      /-- Notation: $P=x^++y^+$, $N=x^-+y^-$, $L=(P<_{B+1}N)$; $\mathsf{Add}(x,y)$ has the sign
      bit $L$ and the magnitude bits $\mathrm{mux}(L;(N-P)_i,(P-N)_i)$. -/
      have hx₁ : x.size ≤ M₁ := by omega
      have hy₁ : y.size ≤ M₁ := by omega
      have hnx₁ := hnx.mono_bounds le_rfl (by omega : t₁ ≤ M₁)
      have hny₁ := hny.mono_bounds le_rfl (by omega : t₂ ≤ M₁)
      have hw₁ := (hw.mono_bounds le_rfl (by omega : t₃ ≤ M₁)).of_interface_eqSeqs.2
      have hpx := bounded_parts hx₁ hxd (B + 1)
      have hpy := bounded_parts hy₁ hyd (B + 1)
      have hb := bounded_sumParts hx₁ hy₁ hxd hyd (B + 1)
      /-- Step 1: $N\equiv_{B+1}\underline0$ and $L\Rightarrow$ (as for O2). -/
      have ha := h₁ hyps x y M₁ e _ _ hx₁ hy₁ hxd hyd hnx₁ hny₁
      have zN := ha.left
      have hL := ha.right.head
      /-- Step 2: the magnitude bits of $\mathsf{Add}(x,y)$ are false (hypothesis, and
      $\bot\Rightarrow$); with $L\Rightarrow$: $(P-N)_i\Rightarrow$ for $i<B+1$. -/
      have mwz : ∀ i (hi : i < B + 1), Realizes _ hyps (e + 32) _
          ([mux (ult (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (B + 1))
            (usub (uadd (negPart x) (negPart y)) (uadd (posPart x) (posPart y)) i)
            (usub (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) i)] ⟹ []) :=
        fun i hi => by
          have h := (hw₁.eqSeqs_bit (i := i) (by omega)).iff_mp
          rw [magSeq_const_zero] at h
          have h2 := h.cut_append_le (Γ₁ := [magSeq (addI x y) i]) (Δ₁ := []) (Γ₂ := [])
            (Δ₂ := []) Realizes.bot_nil.mono_depth
          -- the realizer must not depend on `hi`: transport along the equality of sequents
          have e : ([magSeq (addI x y) i] ⟹ ([] : List (Formula V))) =
              ([mux (ult (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (B + 1))
                (usub (uadd (negPart x) (negPart y)) (uadd (posPart x) (posPart y)) i)
                (usub (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) i)] ⟹ []) := by
            rw [magSeq_of_lt _ hi]; rfl
          rw [← e]
          exact h2
      have hE : RealizesEach _ hyps (e + 32) _
          (BitSeq.zeroSeqs (usub (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y))) 0
            (B + 1)) :=
        RealizesEach.zeroSeqs fun i _ hi =>
          (Law.realizes_step_of_abstract (hτ _) _ addMuxZeroLaw_valid (k := 5) (by decide) _
            (addMuxZeroLaw_subst _ _ _) (addMuxZero_atoms hb.1 hb.2 hi) (by omega)
            (RealizesEach.cons hL (RealizesEach.single (mwz i hi)))).head
      /-- Step 3: $P\equiv_{B+1}(P-N)+N\equiv_{B+1}P-N$ (subtraction and the zero law), hence
      $P\equiv_{B+1}\underline0$. -/
      have ua := ((h₂ (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (B + 1) _ _
        hb.1 hb.2).apply_nil (hyps := hyps) rfl).left.mono_depth (d' := e + 32)
      have hbs := bounded_usub hb.1 hb.2
      have uz := ((h₃ (usub (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)))
        (uadd (negPart x) (negPart y)) (B + 1)
        (12 * (2 * M₁ + 3) * (B + 1) ^ 2 +
          12 * (12 * (2 * M₁ + 3) * (B + 1) ^ 2 + 1) * (B + 1) ^ 2)
        (e + 9 + 8) hbs.mono_bdd hb.2.mono_bdd).apply (r := B + 1) (by omega)
        (length_uaddZeroLaw_hyps _ _ le_rfl) zN).left
      have zP := (ua.eqSeqs_symm.eqSeqs_trans uz).zeroSeqs_of_eqSeqs_zeroSeqs hE
      /-- Step 4: a zero sum of two numbers below $2^B$: $x^+\equiv_B\underline0$; with
      $x^+\equiv_B|x|$: the magnitude bits of $x$ are false. -/
      have hxB := (((h₅ x (B + 1) M₁ e hx₁ hxd).apply_nil (hyps := hyps) rfl).left.zeroSeqs_bit
        le_rfl (Nat.lt_succ_self B)).mono_depth (d' := e + 32)
      have hyB := (((h₅ y (B + 1) M₁ e hy₁ hyd).apply_nil (hyps := hyps) rfl).left.zeroSeqs_bit
        le_rfl (Nat.lt_succ_self B)).mono_depth (d' := e + 32)
      have zxp := (h₄ (posPart x) (posPart y) B _ _ hpx.1 hpy.1).apply (r := B + 3) (by omega)
        (length_uaddEqZeroLaw_hyps _ _ _)
        (zP.append (RealizesEach.cons hxB (RealizesEach.single hyB)))
      have zm := (((h₆ x B M₁ e hx₁ hxd).apply (r := 1) (by omega)
        (length_partsNonnegLaw_hyps x B) (RealizesEach.single hnx₁)).left.eqSeqs_symm
        ).zeroSeqs_of_eqSeqs_zeroSeqs zxp
      /-- Step 5: the sequents of $x\doteq\underline0$: both sides of every equivalence are
      false. -/
      have hbm := magSeq_bounded hx₁ hxd B
      have hsx := (size_bits_le x).1
      have hdx := ((Interface.depth_le_iff x e).1 hxd).1
      have hsign : RealizesEach _ hyps (e + 32) _
          (Formula.iffSeqs x.sign (Interface.const B 0 : Interface V B).sign) := (by
        rw [(const_zero_bits B).1]
        exact RealizesEach.iffSeqs_of_false (M := M₁ + 1) hnx₁ Realizes.bot_nil.mono_depth
          ⟨by omega, by omega⟩ ⟨by simp, by simp⟩)
      have hmag : RealizesEach _ hyps (e + 32) _
          (BitSeq.eqSeqs (magSeq x) (magSeq (Interface.const B 0 : Interface V B)) (max B B)) :=
        RealizesEach.eqSeqs fun i hi => by
          have hi' : i < B := by omega
          have hbi := hbm i hi'
          rw [magSeq_const_zero]
          exact RealizesEach.iffSeqs_of_false (M := M₁ + 1) (zm.zeroSeqs_bit (Nat.zero_le i) hi')
            Realizes.bot_nil.mono_depth ⟨hbi.1, by omega⟩ ⟨by simp, by simp⟩
      have fin := hsign.interface_eqSeqs hmag
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `addI_eqZero.pack`. -/
def addI_eqZero.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (π₁ π₂ : Derivation V) (π₃ : List (Derivation V)) :
    List (Derivation V) :=
  (addI_eqZero.pack τ κ).1 V B x y π₁ π₂ π₃

/-- `addI_eqZero_derivesEach` with the generator named. -/
@[blueprint "uni:addi-eqzero-realized"
  (statement := /-- The statement `addI\_eqZero\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addI_eqZero_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ π₂ : Derivation V} {π₃ : List (Derivation V)}
      [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B) (M e t₁ t₂ t₃ : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → Realizes π₁ hyps (e + 32) t₁ x.nnSeq →
      Realizes π₂ hyps (e + 32) t₂ y.nnSeq →
      RealizesEach π₃ hyps (e + 32) t₃ (addI x y ≐ Interface.const (B + 1) 0) →
        RealizesEach (addI_eqZero.gen τ κ V B x y π₁ π₂ π₃) hyps (e + 32)
          (c * ((B + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c) (x ≐ Interface.const B 0) :=
  (addI_eqZero.pack τ κ).2 hτ hκ

/-- The statement of the library, `addI_eqZero_derivesEach`, from the pack. -/
theorem addI_eqZero' : type_of% @TC0SubExp.ArithImpl.addI_eqZero_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := addI_eqZero_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y M e t₁ t₂ t₃ h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, h5'⟩ := h5.exists_realizes
  obtain ⟨_, h6'⟩ := h6.exists_realizes
  obtain ⟨_, h7'⟩ := h7.exists_realizesEach
  exact (hc hyps x y M e t₁ t₂ t₃ h1 h2 h3 h4 h5' h6' h7').derivesEach

/-- `addEqZeroLaw_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def addEqZeroLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) →
         List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).Realized (ρ B) addD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    classical
    obtain ⟨c₁, h₁⟩ := addI_eqZero_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The hypotheses of the law: $x^\pm\Rightarrow$, $y^\pm\Rightarrow$ (size $\le B+2$)
      and the sequents of $\mathsf{Add}(x,y)\doteq\underline0$ (size $\le2K+3$ and depth
      $\le20$, where $K$ bounds the sizes of $\mathsf{Add}(x,y)$ and of $\underline0$); depth
      $32\le d_0$. -/
      have hH : ∀ P, P ∈ canSeqs 2 B ++ [(input 0).nnSeq, (input 1).nnSeq] ++
          (addI (input 0) (input 1) ≐ Interface.const (B + 1) 0) →
          P ∈ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).hyps} :=
        fun P hP => by
          rw [addEqZeroLaw_hyps]
          exact hP
      have hin₀ := depth_size_input (m := 2) (B := B) 0
      have hin₁ := depth_size_input (m := 2) (B := B) 1
      have hs₀ := size_depth_nnSeq (input 0 : Interface (ArithVar 2 B) B)
      have hs₁ := size_depth_nnSeq (input 1 : Interface (ArithVar 2 B) B)
      have hn₀ : Realizes _ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).hyps}
          (0 + 32) (B + 2) (input 0 : Interface (ArithVar 2 B) B).nnSeq :=
        Realizes.hyp_le (hH _ (by simp)) (by omega) (by omega)
      have hn₁ : Realizes _ {H | H ∈ ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).hyps}
          (0 + 32) (B + 2) (input 1 : Interface (ArithVar 2 B) B).nnSeq :=
        Realizes.hyp_le (hH _ (by simp)) (by omega) (by omega)
      have hb := bounded_sumParts hin₀.2.le hin₁.2.le hin₀.1.le hin₁.1.le (B + 1)
      have hw := size_depth_normI_of_le (le_refl (B + 1)) hb.1 hb.2
      have ho := size_depth_const_zero (V := ArithVar 2 B) (B + 1)
      have hsd := fun S hS => size_depth_of_mem_interface_eqSeqs
        (w := addI (input 0 : Interface (ArithVar 2 B) B) (input 1))
        (w' := (Interface.const (B + 1) 0 : Interface (ArithVar 2 B) (B + 1)))
        (M := 30 * (12 * (2 * (B + 1) + 3) * (B + 1) ^ 2 + 1) * (B + 1 + 1) ^ 3 + (B + 1 + 1))
        (e := 0 + 9 + 10) (S := S) (hw.1.trans (Nat.le_add_right _ _))
        (ho.1.trans (Nat.le_add_left _ _)) hw.2 (ho.2.trans (by omega)) hS
      have hweq := RealizesEach.of_hyps (d := 0 + 32)
        (fun S hS => hH S (List.mem_append_right _ hS)) (fun S hS => (hsd S hS).2.trans (by omega))
        (fun S hS => (hsd S hS).1)
      have key := h₁ _ (input 0) (input 1) (B + 1) 0 _ _ _ hin₀.2.le hin₁.2.le hin₀.1.le hin₁.1.le
        hn₀ hn₁ hweq
      have fin := Law.Realized.of_concl_eq (key.mono_bounds (d' := addD₀) (by decide) le_rfl) rfl
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `addEqZeroLaw.pack`. -/
def addEqZeroLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B))) :=
  (addEqZeroLaw.pack τ κ).1 B

/-- `addEqZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:addeqzerolaw-realized"
  (statement := /-- The statement `addEqZeroLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem addEqZeroLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).Realized (addEqZeroLaw.gen τ κ B) addD₀
          (c * B ^ c) :=
  (addEqZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `addEqZeroLaw_derivable`, from the pack. -/
theorem addEqZeroLaw' : type_of% @TC0SubExp.ArithImpl.addEqZeroLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := addEqZeroLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `addLaws_derivable` (`ArithImpl/AddLaws.lean`) with the derivations named: one constant for
the eight laws of the addition package, each realized by its own generator (`addCanLaw.gen`,
`addPaddingLaw.gen`, ...). The proof is the proof of the library after renaming. -/
@[blueprint "uni:addlaws-realized"
  (statement := /-- The statement `addLaws\_derivable` of the library with its derivations named:
    one constant $c\ge444690$ for which the generators of the eight laws of the addition package
    realize them, relative to the generators that are their parameters. -/)]
theorem addLaws_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, 444690 ≤ c ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addCanLaw B).Realized (addCanLaw.gen τ κ B) addD₀
        (c * B ^ c)) ∧
    (∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addPaddingLaw B B' h).Realized
        (addPaddingLaw.gen τ κ B B' h) addD₀ (c * B' ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addCommLaw B).Realized (addCommLaw.gen τ κ B) addD₀
        (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addAssocLaw B).Realized (addAssocLaw.gen τ κ B) addD₀
        (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addZeroLaw B).Realized (addZeroLaw.gen τ κ B) addD₀
        (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addNegLaw B).Realized (addNegLaw.gen τ κ B) addD₀
        (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addNonnegLaw B).Realized (addNonnegLaw.gen τ κ B) addD₀
        (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAdd addTemplate).addEqZeroLaw B).Realized (addEqZeroLaw.gen τ κ B)
        addD₀ (c * B ^ c)) := by
  obtain ⟨c₁, h₁⟩ := addCanLaw_realized hτ hκ
  obtain ⟨c₂, h₂⟩ := addPaddingLaw_realized hτ hκ
  obtain ⟨c₃, h₃⟩ := addCommLaw_realized hτ hκ
  obtain ⟨c₄, h₄⟩ := addAssocLaw_realized hτ hκ
  obtain ⟨c₅, h₅⟩ := addZeroLaw_realized hτ hκ
  obtain ⟨c₆, h₆⟩ := addNegLaw_realized hτ hκ
  obtain ⟨c₇, h₇⟩ := addNonnegLaw_realized hτ hκ
  obtain ⟨c₈, h₈⟩ := addEqZeroLaw_realized hτ hκ
  refine ⟨444690 + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact fun B hB => (h₁ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B B' h hB =>
      (h₂ B B' h hB).of_le le_rfl (ArithParts.bound_mono (by omega) (hB.trans h))
  · exact fun B hB => (h₃ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₄ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₅ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₆ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₇ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₈ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)

/-- The statement of the library, `addLaws_derivable`, from the realized form. -/
theorem addLaws' : type_of% @TC0SubExp.ArithImpl.addLaws_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := addLaws_realized hτ hκ
  exact ⟨c, hc0, fun B hB => (h1 B hB).derivable, fun B B' h hB => (h2 B B' h hB).derivable,
    fun B hB => (h3 B hB).derivable, fun B hB => (h4 B hB).derivable,
    fun B hB => (h5 B hB).derivable, fun B hB => (h6 B hB).derivable,
    fun B hB => (h7 B hB).derivable, fun B hB => (h8 B hB).derivable⟩

end ArithImpl

end TC0SubExp
