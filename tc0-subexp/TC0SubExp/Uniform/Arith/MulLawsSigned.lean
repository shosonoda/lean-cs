import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.MulLawsSigned
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsUnsigned

/-!
# The derivations of `ArithImpl/MulLawsSigned.lean` named

The twin of `TC0SubExp/ArithImpl/MulLawsSigned.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the
statement with the generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming
(completed by hand where needed).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `mulSigned_zeroSeqs_split` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack
without a constant. The generator picks, at every position, the realizer of the range that
contains it. -/
def mulSigned_zeroSeqs_split.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → BitSeq V → List (Derivation V) →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ a W b : ℕ} {X : BitSeq V}
        {π₁ π₂ : List (Derivation V)} [DecidableEq V]
        (_h₁ : RealizesEach π₁ hyps d s₁ (BitSeq.zeroSeqs X a W))
        (_h₂ : RealizesEach π₂ hyps d s₂ (BitSeq.zeroSeqs X W b)),
          RealizesEach (ρ V a W b X π₁ π₂) hyps d (s₁ + s₂) (BitSeq.zeroSeqs X a b)} :=
  ⟨fun _ _ a W b _ π₁ π₂ => (List.range' a (b - a)).map fun i =>
      if i < W then (π₁.drop (i - a)).headD [] else (π₂.drop (i - W)).headD [], by
    intro V hyps d s₁ s₂ a W b X π₁ π₂ _ h₁ h₂
    refine RealizesEach.zeroSeqs (σ := fun i =>
      if i < W then (π₁.drop (i - a)).headD [] else (π₂.drop (i - W)).headD []) fun i ha hb => ?_
    by_cases h : i < W
    · simp only [h, ↓reduceIte]
      exact (h₁.zeroSeqs_bit ha h).mono_bounds le_rfl (Nat.le_add_right _ _)
    · simp only [h, ↓reduceIte]
      exact (h₂.zeroSeqs_bit (not_lt.1 h) hb).mono_bounds le_rfl (Nat.le_add_left _ _)⟩

/-- The generator of `mulSigned_zeroSeqs_split.pack`. -/
def mulSigned_zeroSeqs_split.gen (V : Type u) [DecidableEq V] (a W b : ℕ) (X : BitSeq V)
    (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (mulSigned_zeroSeqs_split.pack).1 V a W b X π₁ π₂

/-- `mulSigned_zeroSeqs_split` with the generator named. -/
@[blueprint "uni:mulsigned-zeroseqs-split-realized"
  (statement := /-- The statement `mulSigned\_zeroSeqs\_split` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulSigned_zeroSeqs_split_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ a W b : ℕ} {X : BitSeq V}
      {π₁ π₂ : List (Derivation V)} [DecidableEq V]
      (_h₁ : RealizesEach π₁ hyps d s₁ (BitSeq.zeroSeqs X a W))
      (_h₂ : RealizesEach π₂ hyps d s₂ (BitSeq.zeroSeqs X W b)),
        RealizesEach (mulSigned_zeroSeqs_split.gen V a W b X π₁ π₂) hyps d (s₁ + s₂)
          (BitSeq.zeroSeqs X a b) :=
  (mulSigned_zeroSeqs_split.pack).2

/-- The statement of the library, `mulSigned_zeroSeqs_split`, from the pack. -/
theorem mulSigned_zeroSeqs_split' : type_of% @TC0SubExp.ArithImpl.mulSigned_zeroSeqs_split.{u} := by
  classical
  intro V hyps d s₁ s₂ a W b X h₁ h₂
  obtain ⟨_, h₁'⟩ := h₁.exists_realizesEach
  obtain ⟨_, h₂'⟩ := h₂.exists_realizesEach
  exact ((mulSigned_zeroSeqs_split_realizesEach) h₁' h₂').derivesEach

/-- `mulSigned_eqSeqs_of_zeroSeqs` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a
pack without a constant. The proof is the proof of the library after renaming. -/
def mulSigned_eqSeqs_of_zeroSeqs.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → List (Derivation V) →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ n M : ℕ} {X Y : BitSeq V}
        {π₁ π₂ : List (Derivation V)} [DecidableEq V]
        (_hX : RealizesEach π₁ hyps d s₁ (BitSeq.zeroSeqs X 0 n))
        (_hY : RealizesEach π₂ hyps d s₂ (BitSeq.zeroSeqs Y 0 n)) (_bX : BitSeq.Bounded X n M d)
        (_bY : BitSeq.Bounded Y n M d),
          RealizesEach (ρ V n X Y π₁ π₂) hyps d ((s₁ + (2 * M + 1)) + (s₂ + (2 * M + 1)))
            (BitSeq.eqSeqs X Y n)} :=
  ⟨_, by
    intro V hyps d s₁ s₂ n M X Y π₁ π₂ _ hX hY bX bY
    exact (RealizesEach.eqSeqs fun i hi => RealizesEach.iffSeqs_of_false
      (hX.zeroSeqs_bit (Nat.zero_le i) hi) (hY.zeroSeqs_bit (Nat.zero_le i) hi) (bX i hi)
      (bY i hi))⟩

/-- The generator of `mulSigned_eqSeqs_of_zeroSeqs.pack`. -/
def mulSigned_eqSeqs_of_zeroSeqs.gen (V : Type u) [DecidableEq V] (n : ℕ) (X Y : BitSeq V)
    (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (mulSigned_eqSeqs_of_zeroSeqs.pack).1 V n X Y π₁ π₂

/-- `mulSigned_eqSeqs_of_zeroSeqs` with the generator named. -/
@[blueprint "uni:mulsigned-eqseqs-of-zeroseqs-realized"
  (statement := /-- The statement `mulSigned\_eqSeqs\_of\_zeroSeqs` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulSigned_eqSeqs_of_zeroSeqs_realizesEach :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s₁ s₂ n M : ℕ} {X Y : BitSeq V}
      {π₁ π₂ : List (Derivation V)} [DecidableEq V]
      (_hX : RealizesEach π₁ hyps d s₁ (BitSeq.zeroSeqs X 0 n))
      (_hY : RealizesEach π₂ hyps d s₂ (BitSeq.zeroSeqs Y 0 n)) (_bX : BitSeq.Bounded X n M d)
      (_bY : BitSeq.Bounded Y n M d),
        RealizesEach (mulSigned_eqSeqs_of_zeroSeqs.gen V n X Y π₁ π₂) hyps d
          ((s₁ + (2 * M + 1)) + (s₂ + (2 * M + 1))) (BitSeq.eqSeqs X Y n) :=
  (mulSigned_eqSeqs_of_zeroSeqs.pack).2

/-- The statement of the library, `mulSigned_eqSeqs_of_zeroSeqs`, from the pack. -/
theorem mulSigned_eqSeqs_of_zeroSeqs' :
    type_of% @TC0SubExp.ArithImpl.mulSigned_eqSeqs_of_zeroSeqs.{u} := by
  classical
  intro V hyps d s₁ s₂ n M X Y hX hY bX bY
  obtain ⟨_, hX'⟩ := hX.exists_realizesEach
  obtain ⟨_, hY'⟩ := hY.exists_realizesEach
  exact ((mulSigned_eqSeqs_of_zeroSeqs_realizesEach) hX' hY' bX bY).derivesEach

/-- The derivation of one premise of `mulSigned_orMags_congr.pack`: the bit `i` of `w` implies the
bit `i` of `w'` (given), which implies the disjunction. -/
def mulSigned_orMags_congr.step {V : Type u} [DecidableEq V] {W W' : ℕ} (w : Interface V W)
    (w' : Interface V W') (π₁ : List (Derivation V)) (i : Fin W) : Derivation V :=
  cutAppendLe.gen (magSeq w' i) [w.mag i] [] [] [Formula.or w'.mags]
    (((π₁.drop (2 * i)).take 2).headD []) (magSeq_or.gen V W' w' i)

/-- `mulSigned_orMags_congr_derives` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a
pack without a constant. The generator is a disjunction left over the bits of `w`. -/
def mulSigned_orMags_congr.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (W : ℕ) → (W' : ℕ) → Interface V W → Interface V W' → ℕ →
         List (Derivation V) → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {W W' : ℕ} {w : Interface V W} {w' : Interface V W'}
        {M e d s n : ℕ} {π₁ : List (Derivation V)} [DecidableEq V] (_hw : w.size ≤ M)
        (_hw' : w'.size ≤ M) (_hwd : w.depth ≤ e) (_hwd' : w'.depth ≤ e)
        (_hd : e + 1 ≤ d) (_hn : W ≤ n)
        (_h : RealizesEach π₁ hyps d s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)),
          Realizes (ρ V W W' w w' n π₁) hyps d (M * (4 * (s + (6 * M + 4))) + (2 * M + 2))
            ([Formula.or w.mags] ⟹ [Formula.or w'.mags])} :=
  ⟨fun V _ W _ w w' _ π₁ =>
    (List.finRange W).flatMap (mulSigned_orMags_congr.step w w' π₁) ++
      [[Formula.or w.mags] ⟹ [Formula.or w'.mags]], by
    intro V hyps W W' w w' M e d s n π₁ _ hw hw' hwd hwd' hd hn h
    have h1 := Cert.size_eq_sign_add_mags w
    have hpos := Formula.size_pos w.sign
    have ho := size_depth_or_mags w
    have ho' := size_depth_or_mags w'
    have hm : w.mags = (List.finRange W).map w.mag := List.ofFn_eq_map
    have key := Realizes.orL_uniform (hyps := hyps) (d := d) (t := 4 * (s + (6 * M + 4)))
      (List.finRange W) (g := w.mag) (σ := mulSigned_orMags_congr.step w w' π₁)
      (Γ := []) (Δ := [Formula.or w'.mags]) (m := M) (N := 2 * M + 2)
      (fun i _ => by
        have hb := (h.eqSeqs_bit (i := i) (lt_of_lt_of_le i.isLt hn)).iff_mp
        rw [magSeq_of_lt w i.isLt] at hb
        exact (hb.cut_append_le (Γ₁ := [_]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [_])
          ((magSeq_or_realizes hw' hwd' i).mono_bounds hd le_rfl)))
      (by
        rw [List.length_finRange]
        have := (Formula.length_le_sizeList w.mags).trans (by omega : _ ≤ M)
        simpa [Interface.mags] using this)
      (by rw [← hm]; seq_arith) (by rw [← hm]; seq_arith)
    rw [← hm] at key
    exact key⟩

/-- The generator of `mulSigned_orMags_congr.pack`. -/
def mulSigned_orMags_congr.gen (V : Type u) [DecidableEq V] (W W' : ℕ) (w : Interface V W)
    (w' : Interface V W') (n : ℕ) (π₁ : List (Derivation V)) :
    Derivation V :=
  (mulSigned_orMags_congr.pack).1 V W W' w w' n π₁

/-- `mulSigned_orMags_congr_derives` with the generator named. -/
@[blueprint "uni:mulsigned-ormags-congr-realized"
  (statement := /-- The statement `mulSigned\_orMags\_congr\_derives` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulSigned_orMags_congr_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {W W' : ℕ} {w : Interface V W} {w' : Interface V W'}
      {M e d s n : ℕ} {π₁ : List (Derivation V)} [DecidableEq V] (_hw : w.size ≤ M)
      (_hw' : w'.size ≤ M) (_hwd : w.depth ≤ e) (_hwd' : w'.depth ≤ e)
      (_hd : e + 1 ≤ d) (_hn : W ≤ n)
      (_h : RealizesEach π₁ hyps d s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)),
        Realizes (mulSigned_orMags_congr.gen V W W' w w' n π₁) hyps d
           (M * (4 * (s + (6 * M + 4))) + (2 * M + 2))
          ([Formula.or w.mags] ⟹ [Formula.or w'.mags]) :=
  (mulSigned_orMags_congr.pack).2

/-- The statement of the library, `mulSigned_orMags_congr_derives`, from the pack. -/
theorem mulSigned_orMags_congr' :
    type_of% @TC0SubExp.ArithImpl.mulSigned_orMags_congr_derives.{u} := by
  classical
  intro V hyps W W' w w' M e d s n hw hw' hwd hwd' hd hn h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((mulSigned_orMags_congr_realizes) hw hw' hwd hwd' hd hn h').derives

/-- `mulSigned_canSeq_or_derives` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a
pack without a constant. The proof is the proof of the library after renaming. -/
def mulSigned_canSeq_or.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} {x : Interface V B} {M e d s : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_hx : x.size ≤ M) (_hxd : x.depth ≤ e)
        (_hd : e + 1 ≤ d)
        (_h : Realizes π₁ hyps d s x.canSeq),
          Realizes (ρ V B x π₁) hyps d (s + (2 * M + 1)) ([x.sign] ⟹ [Formula.or x.mags])} :=
  ⟨_, by
    intro V hyps B x M e d s π₁ _ hx hxd hd h
    have h1 := Cert.size_eq_sign_add_mags x
    have h2 := Cert.depth_eq_max_sign_mags x
    have hpos := Formula.size_pos x.sign
    exact Realizes.rule₁_le (.orR x.mags [x.sign] []) (by simp [Rule.premises, Interface.canSeq])
      rfl h (by seq_arith) (by seq_arith)⟩

/-- The generator of `mulSigned_canSeq_or.pack`. -/
def mulSigned_canSeq_or.gen (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B)
    (π₁ : Derivation V) :
    Derivation V :=
  (mulSigned_canSeq_or.pack).1 V B x π₁

/-- `mulSigned_canSeq_or_derives` with the generator named. -/
@[blueprint "uni:mulsigned-canseq-or-realized"
  (statement := /-- The statement `mulSigned\_canSeq\_or\_derives` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulSigned_canSeq_or_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {B : ℕ} {x : Interface V B} {M e d s : ℕ}
      {π₁ : Derivation V} [DecidableEq V] (_hx : x.size ≤ M) (_hxd : x.depth ≤ e) (_hd : e + 1 ≤ d)
      (_h : Realizes π₁ hyps d s x.canSeq),
        Realizes (mulSigned_canSeq_or.gen V B x π₁) hyps d (s + (2 * M + 1))
          ([x.sign] ⟹ [Formula.or x.mags]) :=
  (mulSigned_canSeq_or.pack).2

/-- The statement of the library, `mulSigned_canSeq_or_derives`, from the pack. -/
theorem mulSigned_canSeq_or' : type_of% @TC0SubExp.ArithImpl.mulSigned_canSeq_or_derives.{u} := by
  classical
  intro V hyps B x M e d s hx hxd hd h
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((mulSigned_canSeq_or_realizes) hx hxd hd h').derives

/-- `mulSigned_magSeq_derivesEach` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def mulSigned_magSeq.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
        (n M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          RealizesEach (ρ V B x y n) hyps (e + 41) (c * ((n + B + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (magSeq (mulI x y)) (umul B (magSeq x) (magSeq y)) n ++ BitSeq.zeroSeqs
              (umul B (magSeq x) (magSeq y)) (2 * B) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := umulHighLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x y n M e hx hy hxd hyd =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in $m=n+B$ and $M$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
      rw [← hm]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M)
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have bP := mulSigned_bounded_umul (m := m) (n := n) (by omega) (by omega)
        (magSeq_bounded hx hxd B) (magSeq_bounded hy hyd (n + sumBlock B))
      /-- The bits of $|y|$ from $B$ on are the formula $\bot$; so the product vanishes from
      $2B$ on (the exact width). -/
      have hzy : RealizesEach _ hyps (e + 41) 2 (BitSeq.zeroSeqs (magSeq y) B n) :=
        RealizesEach.zeroSeqs fun i hi _ => by
          rw [magSeq_of_le y hi]
          exact Realizes.bot_nil.mono_depth
      have high : RealizesEach _ hyps (e + 41) _
          (BitSeq.zeroSeqs (umul B (magSeq x) (magSeq y)) (2 * B) n) :=
        (((h₁ (sumBlock B) B (magSeq x) (magSeq y) B n (M + 1) (e + 1) hb1 hb2
          (magSeq_bounded hx hxd B) (magSeq_bounded hy hyd _)).of_le le_rfl
            (polyBound_mono (n' := 3 * m + 2) (by omega) le_rfl)).apply (r := m) (by omega)
              ((mulSigned_length_umulHighLaw_hyps _ _ _ _ _ _).trans (by omega))
              hzy).zeroSeqs_mono (by omega) le_rfl
      /-- Below $2B$ the two sequences have the same formulas; from $2B$ on the bit of the
      magnitude sequence is $\bot$ and the bit of the product is false. -/
      have eq : RealizesEach _ hyps (e + 41) _
          (BitSeq.eqSeqs (magSeq (mulI x y)) (umul B (magSeq x) (magSeq y)) n) :=
        RealizesEach.eqSeqs_split (W := 2 * B)
          (fun i hi hiW => by
            rw [magSeq_of_lt (mulI x y) hiW]
            exact (RealizesEach.iffSeqs_refl_le (bP i hi)).mono_depth)
          (fun i hi hWi => by
            rw [magSeq_of_le (mulI x y) hWi]
            exact RealizesEach.iffSeqs_of_false (M := mulSignedBitSize m (M + 1) + 1)
              Realizes.bot_nil.mono_depth (high.zeroSeqs_bit hWi hi) ⟨by simp, by simp⟩
              (bdd_mono (bP i hi)))
      have fin := eq.append high
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulSigned_magSeq.pack`. -/
def mulSigned_magSeq.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (n : ℕ) :
    List (Derivation V) :=
  (mulSigned_magSeq.pack τ κ).1 V B x y n

/-- `mulSigned_magSeq_derivesEach` with the generator named. -/
@[blueprint "uni:mulsigned-magseq-realized"
  (statement := /-- The statement `mulSigned\_magSeq\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulSigned_magSeq_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
      (n M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        RealizesEach (mulSigned_magSeq.gen τ κ V B x y n) hyps (e + 41)
          (c * ((n + B + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (magSeq (mulI x y)) (umul B (magSeq x) (magSeq y)) n ++ BitSeq.zeroSeqs
            (umul B (magSeq x) (magSeq y)) (2 * B) n) :=
  (mulSigned_magSeq.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulSigned_magSeq_derivesEach`, from the pack. -/
theorem mulSigned_magSeq' : type_of% @TC0SubExp.ArithImpl.mulSigned_magSeq_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulSigned_magSeq_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y n M e h1 h2 h3 h4
  exact (hc hyps x y n M e h1 h2 h3 h4).derivesEach

/-- `mulParts_umul_derivesEach` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def mulParts_umul.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → BitSeq V →
         BitSeq V → ℕ → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
        BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
        RealizesEach π₁ hyps (e + 44) t (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
          RealizesEach (ρ V B x y Y₁ Y₂ n π₁) hyps (e + 44) (c * ((n + B + 1) * (M + t + 1)) ^ c)
            (BitSeq.eqSeqs (umul B (magSeq x) Y₁) (umul B (magSeq x) (magSeq y)) n ++
              BitSeq.zeroSeqs (umul B (magSeq x) Y₂) 0 n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := umulCongrLaw_realized hτ hκ
    obtain ⟨c₂, h₂⟩ := umulZeroRightLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ _ hyps x y Y₁ Y₂ n M e t hx hy hxd
      hyd hY₁ hY₂ hY => ?main⟩
    case main =>
      /-- All sizes are expressed in $m=n+B$ and $M_1=M+t$; the operands $|x|,|y|,Y_1,Y_2$ are
      bounded with size $2M_1+2$ and depth $e+2$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hm, ← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have hY' := hY.mono_bounds le_rfl (by omega : t ≤ M₁)
      have bx : BitSeq.Bounded (magSeq x) B (2 * M₁ + 2) (e + 2) :=
        (magSeq_bounded hx hxd B).mono_bdd
      have by' : BitSeq.Bounded (magSeq y) (n + 2 * sumBlock B) (2 * M₁ + 2) (e + 2) :=
        (magSeq_bounded hy hyd _).mono_bdd
      have bY₁ : BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M₁ + 2) (e + 2) := hY₁.mono_bdd
      have bY₂ : BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M₁ + 2) (e + 2) := hY₂.mono_bdd
      /-- Congruence in the second argument (the first arguments are the same sequence). -/
      have rx := (RealizesEach.eqSeqs_refl (hyps := hyps) bx).mono_depth (d' := e + 44)
      have congr : RealizesEach _ hyps (e + 44) _
          (BitSeq.eqSeqs (umul B (magSeq x) Y₁) (umul B (magSeq x) (magSeq y)) n) :=
        ((h₁ (sumBlock B) B (magSeq x) (magSeq x) Y₁ (magSeq y) n (2 * M₁ + 2) (e + 2) hb1 hb2 bx
          bx bY₁ by').of_le le_rfl (polyBound_mono (n' := 3 * m + 2) (by omega) le_rfl)).apply
            (r := 2 * m) (by omega)
            ((mulSigned_length_umulCongrLaw_hyps _ _ _ _ _ _ _).trans (by omega))
            (rx.append hY'.left)
      /-- Zero on the right. -/
      have zero : RealizesEach _ hyps (e + 44) _ (BitSeq.zeroSeqs (umul B (magSeq x) Y₂) 0 n) :=
        ((h₂ (sumBlock B) B (magSeq x) Y₂ n (2 * M₁ + 2) (e + 2) hb1 hb2 bx bY₂).of_le le_rfl
          (polyBound_mono (n' := 3 * m + 2) (by omega) le_rfl)).apply (r := m) (by omega)
            ((mulSigned_length_umulZeroRightLaw_hyps _ _ _ _ _).trans (by omega)) hY'.right
      have fin := congr.append zero
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulParts_umul.pack`. -/
def mulParts_umul.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (mulParts_umul.pack τ κ).1 V B x y Y₁ Y₂ n π₁

/-- `mulParts_umul_derivesEach` with the generator named. -/
@[blueprint "uni:mulparts-umul-realized"
  (statement := /-- The statement `mulParts\_umul\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulParts_umul_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
      BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
      BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
      RealizesEach π₁ hyps (e + 44) t (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
        RealizesEach (mulParts_umul.gen τ κ V B x y Y₁ Y₂ n π₁) hyps (e + 44)
          (c * ((n + B + 1) * (M + t + 1)) ^ c)
          (BitSeq.eqSeqs (umul B (magSeq x) Y₁) (umul B (magSeq x) (magSeq y)) n ++ BitSeq.zeroSeqs
            (umul B (magSeq x) Y₂) 0 n) :=
  (mulParts_umul.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulParts_umul_derivesEach`, from the pack. -/
theorem mulParts_umul' : type_of% @TC0SubExp.ArithImpl.mulParts_umul_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulParts_umul_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y Y₁ Y₂ n M e t h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, h7'⟩ := h7.exists_realizesEach
  exact (hc hyps x y Y₁ Y₂ n M e t h1 h2 h3 h4 h5 h6 h7').derivesEach

/-- `mulParts_same_derivesEach` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def mulParts_same.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → BitSeq V →
         BitSeq V → ℕ → Derivation V → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t₁ t₂ : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
        BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
        Realizes π₁ hyps (e + 44) t₁ ([bxor x.sign y.sign] ⟹ []) →
        RealizesEach π₂ hyps (e + 44) t₂ (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
          RealizesEach (ρ V B x y Y₁ Y₂ n π₁ π₂) hyps (e + 44)
            (c * ((n + B + 1) * (M + t₁ + t₂ + 1)) ^ c)
            (BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) Y₁) n ++ BitSeq.eqSeqs
              (negPart (mulI x y)) (umul B (magSeq x) Y₂) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := mulParts_umul_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ _ _ hyps x y Y₁ Y₂ n M e t₁ t₂
      hx hy hxd hyd hY₁ hY₂ hq hY => ?main⟩
    case main =>
      /-- All sizes are expressed in $m=n+B$ and $M_1=M+t_1+t_2$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ := ⟨_, rfl⟩
      rw [← hm, ← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hx₁ : x.size ≤ M₁ := by omega
      have hy₁ : y.size ≤ M₁ := by omega
      have hq₁ := hq.mono_bounds le_rfl (by omega : t₁ ≤ M₁)
      have hY' := hY.mono_bounds le_rfl (by omega : t₂ ≤ M₁)
      have hu := mulSigned_size_depth_mulI (m := m) (by omega) hx₁ hy₁ hxd hyd
      have hpu := bounded_parts hu.1 hu.2 n
      /-- Step 1, bit by bit ($q=x^\pm\oplus y^\pm$ is false): $u^+_i\Leftrightarrow|u|_i$ and
      $u^-_i\Rightarrow$. -/
      have hbit : ∀ i, RealizesEach _ hyps (e + 44) _
          (Formula.iffSeqs (posPart (mulI x y) i) (magSeq (mulI x y) i) ++
            [[negPart (mulI x y) i] ⟹ []]) := fun i =>
        Law.realizes_step_of_abstract (hτ _) _ mulSignedPartsSameLaw_valid (k := 5) (by decide) _
          (mulSignedPartsSameLaw_subst (bxor x.sign y.sign) (Formula.or (mulI x y).mags)
            (magSeq (mulI x y) i))
          (mulSignedPartsBit_atoms (m := m) (by omega) hx₁ hy₁ hxd hyd i) (by omega)
          (RealizesEach.single hq₁)
      have hpos : RealizesEach _ hyps (e + 44) _
          (BitSeq.eqSeqs (posPart (mulI x y)) (magSeq (mulI x y)) n) :=
        RealizesEach.eqSeqs fun i _ => (hbit i).left
      have hneg : RealizesEach _ hyps (e + 44) _ (BitSeq.zeroSeqs (negPart (mulI x y)) 0 n) :=
        RealizesEach.zeroSeqs fun i _ _ => (hbit i).right.head
      /-- Step 2: $|u|\equiv_n\mathrm{umul}_B(|x|,|y|)$. -/
      have hM := ((h₁ hyps x y n M₁ e hx₁ hy₁ hxd hyd).mono_bounds (by omega : e + 41 ≤ e + 44)
        (polyBound_mono (n' := m) (by omega) le_rfl)).left
      /-- Step 3: the products with $Y_1$ and with $Y_2$. -/
      have hU := (h₂ hyps x y Y₁ Y₂ n M₁ e M₁ hx₁ hy₁ hxd hyd hY₁.mono_bdd hY₂.mono_bdd
        hY').mono_bounds le_rfl (polyBound_mono (n' := m) (by omega) le_rfl)
      have bU₂ := mulSigned_bounded_umul (m := m) (n := n) (M := 2 * M₁ + 2) (e := e + 2)
        (by omega) (by omega) (magSeq_bounded hx₁ hxd B).mono_bdd
        (hY₂.mono (by omega) (by omega) le_rfl)
      /-- Assembly: a chain for the positive part; two zero sequences for the negative part. -/
      have fin := ((hpos.eqSeqs_trans hM).eqSeqs_trans hU.left.eqSeqs_symm).append
        ((mulSigned_eqSeqs_of_zeroSeqs_realizesEach
          (M := 2 * mulSignedSize m M₁ + 2 + mulSignedBitSize m (2 * M₁ + 2)) hneg hU.right
          hpu.2.mono_bdd bU₂.mono_bdd))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulParts_same.pack`. -/
def mulParts_same.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n : ℕ) (π₁ : Derivation V) (π₂ : List (Derivation V))
    :
    List (Derivation V) :=
  (mulParts_same.pack τ κ).1 V B x y Y₁ Y₂ n π₁ π₂

/-- `mulParts_same_derivesEach` with the generator named. -/
@[blueprint "uni:mulparts-same-realized"
  (statement := /-- The statement `mulParts\_same\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulParts_same_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t₁ t₂ : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
      BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
      BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
      Realizes π₁ hyps (e + 44) t₁ ([bxor x.sign y.sign] ⟹ []) →
      RealizesEach π₂ hyps (e + 44) t₂ (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
        RealizesEach (mulParts_same.gen τ κ V B x y Y₁ Y₂ n π₁ π₂) hyps (e + 44)
          (c * ((n + B + 1) * (M + t₁ + t₂ + 1)) ^ c)
          (BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) Y₁) n ++ BitSeq.eqSeqs
            (negPart (mulI x y)) (umul B (magSeq x) Y₂) n) :=
  (mulParts_same.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulParts_same_derivesEach`, from the pack. -/
theorem mulParts_same' : type_of% @TC0SubExp.ArithImpl.mulParts_same_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulParts_same_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y Y₁ Y₂ n M e t₁ t₂ h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨_, h7'⟩ := h7.exists_realizes
  obtain ⟨_, h8'⟩ := h8.exists_realizesEach
  exact (hc hyps x y Y₁ Y₂ n M e t₁ t₂ h1 h2 h3 h4 h5 h6 h7' h8').derivesEach

/-- `mulParts_diff_derivesEach` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def mulParts_diff.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → BitSeq V →
         BitSeq V → ℕ → Derivation V → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t₁ t₂ : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
        BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
        Realizes π₁ hyps (e + 44) t₁ ([] ⟹ [bxor x.sign y.sign]) →
        RealizesEach π₂ hyps (e + 44) t₂ (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
          RealizesEach (ρ V B x y Y₁ Y₂ n π₁ π₂) hyps (e + 44)
            (c * ((n + B + 1) * (M + t₁ + t₂ + 1)) ^ c)
            (BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) Y₁) n ++ BitSeq.eqSeqs
              (posPart (mulI x y)) (umul B (magSeq x) Y₂) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := mulParts_umul_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ _ _ hyps x y Y₁ Y₂ n M e t₁ t₂
      hx hy hxd hyd hY₁ hY₂ hq hY => ?main⟩
    case main =>
      /-- All sizes are expressed in $m=n+B$ and $M_1=M+t_1+t_2$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ := ⟨_, rfl⟩
      rw [← hm, ← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc m M₁)
      have hx₁ : x.size ≤ M₁ := by omega
      have hy₁ : y.size ≤ M₁ := by omega
      have hq₁ := hq.mono_bounds le_rfl (by omega : t₁ ≤ M₁)
      have hY' := hY.mono_bounds le_rfl (by omega : t₂ ≤ M₁)
      have hu := mulSigned_size_depth_mulI (m := m) (by omega) hx₁ hy₁ hxd hyd
      have hpu := bounded_parts hu.1 hu.2 n
      /-- Step 1, bit by bit ($q=x^\pm\oplus y^\pm$ is true): $u^-_i\Leftrightarrow|u|_i$ and
      $u^+_i\Rightarrow$. -/
      have hbit : ∀ i, RealizesEach _ hyps (e + 44) _
          (Formula.iffSeqs (negPart (mulI x y) i) (magSeq (mulI x y) i) ++
            [[posPart (mulI x y) i] ⟹ []]) := fun i =>
        Law.realizes_step_of_abstract (hτ _) _ mulSignedPartsDiffLaw_valid (k := 5) (by decide) _
          (mulSignedPartsDiffLaw_subst (bxor x.sign y.sign) (Formula.or (mulI x y).mags)
            (magSeq (mulI x y) i))
          (mulSignedPartsBit_atoms (m := m) (by omega) hx₁ hy₁ hxd hyd i) (by omega)
          (RealizesEach.cons hq₁ (RealizesEach.single
            ((magSeq_or_realizes hu.1 hu.2 i).mono_depth (d' := e + 44))))
      have hneg : RealizesEach _ hyps (e + 44) _
          (BitSeq.eqSeqs (negPart (mulI x y)) (magSeq (mulI x y)) n) :=
        RealizesEach.eqSeqs fun i _ => (hbit i).left
      have hpos : RealizesEach _ hyps (e + 44) _ (BitSeq.zeroSeqs (posPart (mulI x y)) 0 n) :=
        RealizesEach.zeroSeqs fun i _ _ => (hbit i).right.head
      /-- Step 2: $|u|\equiv_n\mathrm{umul}_B(|x|,|y|)$. -/
      have hM := ((h₁ hyps x y n M₁ e hx₁ hy₁ hxd hyd).mono_bounds (by omega : e + 41 ≤ e + 44)
        (polyBound_mono (n' := m) (by omega) le_rfl)).left
      /-- Step 3: the products with $Y_1$ and with $Y_2$. -/
      have hU := (h₂ hyps x y Y₁ Y₂ n M₁ e M₁ hx₁ hy₁ hxd hyd hY₁.mono_bdd hY₂.mono_bdd
        hY').mono_bounds le_rfl (polyBound_mono (n' := m) (by omega) le_rfl)
      have bU₂ := mulSigned_bounded_umul (m := m) (n := n) (M := 2 * M₁ + 2) (e := e + 2)
        (by omega) (by omega) (magSeq_bounded hx₁ hxd B).mono_bdd
        (hY₂.mono (by omega) (by omega) le_rfl)
      /-- Assembly: a chain for the negative part; two zero sequences for the positive part. -/
      have fin := ((hneg.eqSeqs_trans hM).eqSeqs_trans hU.left.eqSeqs_symm).append
        ((mulSigned_eqSeqs_of_zeroSeqs_realizesEach
          (M := 2 * mulSignedSize m M₁ + 2 + mulSignedBitSize m (2 * M₁ + 2)) hpos hU.right
          hpu.1.mono_bdd bU₂.mono_bdd))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulParts_diff.pack`. -/
def mulParts_diff.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n : ℕ) (π₁ : Derivation V) (π₂ : List (Derivation V))
    :
    List (Derivation V) :=
  (mulParts_diff.pack τ κ).1 V B x y Y₁ Y₂ n π₁ π₂

/-- `mulParts_diff_derivesEach` with the generator named. -/
@[blueprint "uni:mulparts-diff-realized"
  (statement := /-- The statement `mulParts\_diff\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulParts_diff_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t₁ t₂ : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
      BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
      BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
      Realizes π₁ hyps (e + 44) t₁ ([] ⟹ [bxor x.sign y.sign]) →
      RealizesEach π₂ hyps (e + 44) t₂ (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
        RealizesEach (mulParts_diff.gen τ κ V B x y Y₁ Y₂ n π₁ π₂) hyps (e + 44)
          (c * ((n + B + 1) * (M + t₁ + t₂ + 1)) ^ c)
          (BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) Y₁) n ++ BitSeq.eqSeqs
            (posPart (mulI x y)) (umul B (magSeq x) Y₂) n) :=
  (mulParts_diff.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulParts_diff_derivesEach`, from the pack. -/
theorem mulParts_diff' : type_of% @TC0SubExp.ArithImpl.mulParts_diff_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulParts_diff_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y Y₁ Y₂ n M e t₁ t₂ h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨_, h7'⟩ := h7.exists_realizes
  obtain ⟨_, h8'⟩ := h8.exists_realizesEach
  exact (hc hyps x y Y₁ Y₂ n M e t₁ t₂ h1 h2 h3 h4 h5 h6 h7' h8').derivesEach

/-- `mulPartsLaw_derivable` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def mulPartsLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x y : Interface V B) (n M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          (mulPartsLaw x y n).Realized (ρ V B x y n) (e + 48) (c * ((n + B + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hS⟩ := mulParts_same_realizesEach hτ hκ
    obtain ⟨c₂, hD⟩ := mulParts_diff_realizesEach hτ hκ
    obtain ⟨c₃, hNN⟩ := partsNonneg_realizesEach hτ
    obtain ⟨c₄, hNeg⟩ := partsNeg_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ x y n M e hx hy hxd hyd => ?main⟩
    case main =>
      /-- All sizes are expressed in $m=n+B$ and $M$. The two cases on the sign bit of $y$ are
      derived from the hypothesis $x^\pm\Rightarrow$ of the law and one additional hypothesis
      sequent each, and joined by a case distinction on $y^\pm$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      let K₀ : Set (Sequent V) := {H | H ∈ (mulPartsLaw x y n).hyps}
      have hs₀ : ([x.sign] ⟹ []) ∈ K₀ := List.mem_singleton_self _
      have bsx := size_depth_sign_le hx hxd
      have bsy := size_depth_sign_le hy hyd
      have hbp := bounded_parts hy hyd (n + 2 * sumBlock B)
      have hat := mulSignedBxor_atoms hx hy hxd hyd
      /-- Case $y^\pm$ true: $x^\pm\oplus y^\pm$ is true, $y^-\equiv_n|y|$ and
      $y^+\equiv_n\underline0$. -/
      have sxN : Realizes _ (insert ([] ⟹ [y.sign]) K₀) (e + 44) (M + 1) ([x.sign] ⟹ []) :=
        Realizes.hyp_le (Set.mem_insert_of_mem _ hs₀) (by seq_arith) (by seq_arith)
      have syN : Realizes _ (insert ([] ⟹ [y.sign]) K₀) (e + 44) (M + 1) ([] ⟹ [y.sign]) :=
        Realizes.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
      have qN : Realizes _ (insert ([] ⟹ [y.sign]) K₀) (e + 44) _ ([] ⟹ [bxor x.sign y.sign]) :=
        (Law.realizes_step_of_abstract (hτ _) _ (mulSignedBxorLaw_valid false true) (k := 5)
          (by decide) _
          (mulSignedBxorLaw_subst false true x.sign y.sign) hat (by omega)
          (RealizesEach.cons sxN (RealizesEach.single syN))).head
      have yN := (hNeg (insert ([] ⟹ [y.sign]) K₀) y n M e hy hyd (Set.mem_insert _ _)).mono_bounds
        (by omega : e + 10 ≤ e + 44) (polyBound_mono (n' := m) (by omega) le_rfl)
      have kN := (hD _ x y (negPart y) (posPart y) n M e _ _ hx hy hxd hyd hbp.2 hbp.1 qN
        yN).mono_bounds (by omega : e + 44 ≤ e + 48) (polyBound_mono (n' := m) (by omega) le_rfl)
      /-- Case $y^\pm$ false: $x^\pm\oplus y^\pm$ is false, $y^+\equiv_n|y|$ and
      $y^-\equiv_n\underline0$. -/
      have sxP : Realizes _ (insert ([y.sign] ⟹ []) K₀) (e + 44) (M + 1) ([x.sign] ⟹ []) :=
        Realizes.hyp_le (Set.mem_insert_of_mem _ hs₀) (by seq_arith) (by seq_arith)
      have syP : Realizes _ (insert ([y.sign] ⟹ []) K₀) (e + 44) (M + 1) ([y.sign] ⟹ []) :=
        Realizes.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
      have qP : Realizes _ (insert ([y.sign] ⟹ []) K₀) (e + 44) _ ([bxor x.sign y.sign] ⟹ []) :=
        (Law.realizes_step_of_abstract (hτ _) _ (mulSignedBxorLaw_valid false false) (k := 5)
          (by decide) _
          (mulSignedBxorLaw_subst false false x.sign y.sign) hat (by omega)
          (RealizesEach.cons sxP (RealizesEach.single syP))).head
      have yP := (hNN (insert ([y.sign] ⟹ []) K₀) y n M e hy hyd (Set.mem_insert _ _)).mono_bounds
        (by omega : e + 10 ≤ e + 44) (polyBound_mono (n' := m) (by omega) le_rfl)
      have kP := (hS _ x y (posPart y) (negPart y) n M e _ _ hx hy hxd hyd hbp.1 hbp.2 qP
        yP).mono_bounds (by omega : e + 44 ≤ e + 48) (polyBound_mono (n' := m) (by omega) le_rfl)
      /-- The case distinction on $y^\pm$. -/
      have fin : RealizesEach _ K₀ (e + 48) _
          (BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) (posPart y)) n ++
            BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) (negPart y)) n) :=
        RealizesEach.by_cases_hyp_le (M := M) y.sign (kN.right.append kN.left) kP
          ⟨bsy.1, bsy.2.trans (by omega)⟩
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulPartsLaw.pack`. -/
def mulPartsLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (n : ℕ) :
    List (Derivation V) :=
  (mulPartsLaw.pack τ κ).1 V B x y n

/-- `mulPartsLaw_derivable` with the generator named. -/
@[blueprint "uni:mulpartslaw-realized"
  (statement := /-- The statement `mulPartsLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulPartsLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x y : Interface V B) (n M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        (mulPartsLaw x y n).Realized (mulPartsLaw.gen τ κ V B x y n) (e + 48)
          (c * ((n + B + 1) * (M + 1)) ^ c) :=
  (mulPartsLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulPartsLaw_derivable`, from the pack. -/
theorem mulPartsLaw' : type_of% @TC0SubExp.ArithImpl.mulPartsLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulPartsLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V B x y n M e h1 h2 h3 h4
  exact (hc x y n M e h1 h2 h3 h4).derivable

/-- `mulPartsNegLaw_derivable` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def mulPartsNegLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x y : Interface V B) (n M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          (mulPartsNegLaw x y n).Realized (ρ V B x y n) (e + 48) (c * ((n + B + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hS⟩ := mulParts_same_realizesEach hτ hκ
    obtain ⟨c₂, hD⟩ := mulParts_diff_realizesEach hτ hκ
    obtain ⟨c₃, hNN⟩ := partsNonneg_realizesEach hτ
    obtain ⟨c₄, hNeg⟩ := partsNeg_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ x y n M e hx hy hxd hyd => ?main⟩
    case main =>
      /-- The mirror image of the law for a nonnegative first factor: all sizes are expressed
      in $m=n+B$ and $M$; the two cases on the sign bit of $y$ are joined by a case distinction
      on $y^\pm$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      let K₀ : Set (Sequent V) := {H | H ∈ (mulPartsNegLaw x y n).hyps}
      have hs₀ : ([] ⟹ [x.sign]) ∈ K₀ := List.mem_singleton_self _
      have bsx := size_depth_sign_le hx hxd
      have bsy := size_depth_sign_le hy hyd
      have hbp := bounded_parts hy hyd (n + 2 * sumBlock B)
      have hat := mulSignedBxor_atoms hx hy hxd hyd
      /-- Case $y^\pm$ true: $x^\pm\oplus y^\pm$ is false, $y^-\equiv_n|y|$ and
      $y^+\equiv_n\underline0$. -/
      have sxN : Realizes _ (insert ([] ⟹ [y.sign]) K₀) (e + 44) (M + 1) ([] ⟹ [x.sign]) :=
        Realizes.hyp_le (Set.mem_insert_of_mem _ hs₀) (by seq_arith) (by seq_arith)
      have syN : Realizes _ (insert ([] ⟹ [y.sign]) K₀) (e + 44) (M + 1) ([] ⟹ [y.sign]) :=
        Realizes.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
      have qN : Realizes _ (insert ([] ⟹ [y.sign]) K₀) (e + 44) _ ([bxor x.sign y.sign] ⟹ []) :=
        (Law.realizes_step_of_abstract (hτ _) _ (mulSignedBxorLaw_valid true true) (k := 5)
          (by decide) _
          (mulSignedBxorLaw_subst true true x.sign y.sign) hat (by omega)
          (RealizesEach.cons sxN (RealizesEach.single syN))).head
      have yN := (hNeg (insert ([] ⟹ [y.sign]) K₀) y n M e hy hyd (Set.mem_insert _ _)).mono_bounds
        (by omega : e + 10 ≤ e + 44) (polyBound_mono (n' := m) (by omega) le_rfl)
      have kN := (hS _ x y (negPart y) (posPart y) n M e _ _ hx hy hxd hyd hbp.2 hbp.1 qN
        yN).mono_bounds (by omega : e + 44 ≤ e + 48) (polyBound_mono (n' := m) (by omega) le_rfl)
      /-- Case $y^\pm$ false: $x^\pm\oplus y^\pm$ is true, $y^+\equiv_n|y|$ and
      $y^-\equiv_n\underline0$. -/
      have sxP : Realizes _ (insert ([y.sign] ⟹ []) K₀) (e + 44) (M + 1) ([] ⟹ [x.sign]) :=
        Realizes.hyp_le (Set.mem_insert_of_mem _ hs₀) (by seq_arith) (by seq_arith)
      have syP : Realizes _ (insert ([y.sign] ⟹ []) K₀) (e + 44) (M + 1) ([y.sign] ⟹ []) :=
        Realizes.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
      have qP : Realizes _ (insert ([y.sign] ⟹ []) K₀) (e + 44) _ ([] ⟹ [bxor x.sign y.sign]) :=
        (Law.realizes_step_of_abstract (hτ _) _ (mulSignedBxorLaw_valid true false) (k := 5)
          (by decide) _
          (mulSignedBxorLaw_subst true false x.sign y.sign) hat (by omega)
          (RealizesEach.cons sxP (RealizesEach.single syP))).head
      have yP := (hNN (insert ([y.sign] ⟹ []) K₀) y n M e hy hyd (Set.mem_insert _ _)).mono_bounds
        (by omega : e + 10 ≤ e + 44) (polyBound_mono (n' := m) (by omega) le_rfl)
      have kP := (hD _ x y (posPart y) (negPart y) n M e _ _ hx hy hxd hyd hbp.1 hbp.2 qP
        yP).mono_bounds (by omega : e + 44 ≤ e + 48) (polyBound_mono (n' := m) (by omega) le_rfl)
      /-- The case distinction on $y^\pm$. -/
      have fin : RealizesEach _ K₀ (e + 48) _
          (BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) (negPart y)) n ++
            BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) (posPart y)) n) :=
        RealizesEach.by_cases_hyp_le (M := M) y.sign kN (kP.right.append kP.left)
          ⟨bsy.1, bsy.2.trans (by omega)⟩
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulPartsNegLaw.pack`. -/
def mulPartsNegLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (n : ℕ) :
    List (Derivation V) :=
  (mulPartsNegLaw.pack τ κ).1 V B x y n

/-- `mulPartsNegLaw_derivable` with the generator named. -/
@[blueprint "uni:mulpartsneglaw-realized"
  (statement := /-- The statement `mulPartsNegLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulPartsNegLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (x y : Interface V B) (n M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        (mulPartsNegLaw x y n).Realized (mulPartsNegLaw.gen τ κ V B x y n) (e + 48)
          (c * ((n + B + 1) * (M + 1)) ^ c) :=
  (mulPartsNegLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulPartsNegLaw_derivable`, from the pack. -/
theorem mulPartsNegLaw' : type_of% @TC0SubExp.ArithImpl.mulPartsNegLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulPartsNegLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V B x y n M e h1 h2 h3 h4
  exact (hc x y n M e h1 h2 h3 h4).derivable

/-- `mulI_can_derives` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulI_can.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → Derivation V //
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
        (M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          Realizes (ρ V B x y) hyps (e + 18) (c * ((B + 1) * (M + 1)) ^ c) (mulI x y).canSeq} :=
  ⟨_, by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x y M e hx hy hxd hyd =>
      Realizes.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- Notation: $u=\mathsf{Mul}(x,y)$ has size $\le S=\mathrm{mulSignedSize}(B,M)$ and depth
      $\le e+15$; $N=\bigvee_ju_j$; the sign bit of $u$ is $(x^\pm\oplus y^\pm)\wedge N$. -/
      have hu := mulSigned_size_depth_mulI (m := B) le_rfl hx hy hxd hyd
      have h1 := Cert.size_eq_sign_add_mags (mulI x y)
      have h2 := Cert.depth_eq_max_sign_mags (mulI x y)
      have hpos := Formula.size_pos (mulI x y).sign
      have hss : (mulI x y).sign.size ≤ mulSignedSize B M := by omega
      have hsd : (mulI x y).sign.depth ≤ e + 16 := by omega
      have hm : (mulI x y).mags = (List.finRange (2 * B)).map (mulI x y).mag := List.ofFn_eq_map
      /-- Step 1: $N\Rightarrow u_0,\dots,u_{2B-1}$ (disjunction left on weakened initial
      sequents). -/
      have key := Realizes.orL_uniform (hyps := hyps) (d := e + 16)
        (List.finRange (2 * B)) (g := (mulI x y).mag)
        (σ := fun i => weakenLe.gen [(mulI x y).mag i] [(mulI x y).mag i]
          [(mulI x y).mag i] (mulI x y).mags (ax.gen ((mulI x y).mag i)))
        (Γ := []) (Δ := (mulI x y).mags) (m := 2 * B) (N := 2 * mulSignedSize B M)
        (t := (2 * mulSignedSize B M + 1) + 2 * mulSignedSize B M)
        (fun i _ => by
          have hA : (mulI x y).mag i ∈ (mulI x y).mags := List.mem_ofFn.2 ⟨i, rfl⟩
          have hAs := size_le_sizeList hA
          have hAd := depth_le_depthList hA
          have a0 : Realizes (ax.gen ((mulI x y).mag i)) hyps (e + 16)
              (2 * mulSignedSize B M + 1) ([(mulI x y).mag i] ⟹ [(mulI x y).mag i]) :=
            (Realizes.ax _).mono_bounds (by omega) (by omega)
          exact a0.weaken_le (L := 2 * mulSignedSize B M) (List.Subset.refl _)
            (List.cons_subset.2 ⟨hA, List.nil_subset _⟩) (by seq_arith) (by seq_arith))
        (by simp) (by rw [← hm]; seq_arith) (by rw [← hm]; seq_arith)
      rw [← hm] at key
      have hor := key
      /-- Step 2: the sign bit implies $N$ (conjunction elimination); one cut. -/
      have hand : Realizes _ hyps (e + 16) _
          ([(mulI x y).sign] ⟹ [Formula.or (mulI x y).mags]) :=
        Realizes.and_elim_le (As := [bxor x.sign y.sign, Formula.or (mulI x y).mags])
          (N := mulSignedSize B M) (by simp) hsd hss
      have fin : Realizes _ hyps (e + 18) _ (mulI x y).canSeq :=
        (hand.cut_append_le (Γ₁ := [(mulI x y).sign]) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := (mulI x y).mags) hor).mono_depth
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulI_can.pack`. -/
def mulI_can.gen (V : Type u) [DecidableEq V] (B : ℕ) (x y : Interface V B) : Derivation V :=
  (mulI_can.pack).1 V B x y

/-- `mulI_can_derives` with the generator named. -/
@[blueprint "uni:muli-can-realized"
  (statement := /-- The statement `mulI\_can\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem mulI_can_realizes :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B)
      (M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        Realizes (mulI_can.gen V B x y) hyps (e + 18) (c * ((B + 1) * (M + 1)) ^ c)
          (mulI x y).canSeq :=
  (mulI_can.pack).2

/-- The statement of the library, `mulI_can_derives`, from the pack. -/
theorem mulI_can' : type_of% @TC0SubExp.ArithImpl.mulI_can_derives.{u} := by
  classical
  obtain ⟨c, hc⟩ := mulI_can_realizes
  refine ⟨c, ?_⟩
  intro V B hyps x y M e h1 h2 h3 h4
  exact (hc hyps x y M e h1 h2 h3 h4).derives

/-- `mulCanLaw_derivable` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulCanLaw.pack :
    {ρ : (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B))) //
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B).Realized
            (ρ B) mulD₀ (c * B ^ c)} :=
  ⟨_, by
    obtain ⟨c₁, h₁⟩ := mulI_can_realizes.{0}
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The formal inputs have size $B+1$ and depth $0$: depth $18\le d_0$. -/
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw
          B).hyps}
        (ArithVar.input 0) (ArithVar.input 1) (B + 1) 0 (depth_size_input 0).2.le
        (depth_size_input 1).2.le (depth_size_input 0).1.le (depth_size_input 1).1.le
      have fin := Law.Realized.of_concl_eq
        ((RealizesEach.single key).mono_depth (d' := mulD₀) (by decide)) (mulCanLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `mulCanLaw.pack`. -/
def mulCanLaw.gen (B : ℕ) :
    List (Derivation (lawVarOf
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B))) :=
  (mulCanLaw.pack).1 B

/-- `mulCanLaw_derivable` with the generator named. -/
@[blueprint "uni:mulcanlaw-realized"
  (statement := /-- The statement `mulCanLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem mulCanLaw_realized :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B).Realized
          (mulCanLaw.gen B) mulD₀ (c * B ^ c) :=
  (mulCanLaw.pack).2

/-- The statement of the library, `mulCanLaw_derivable`, from the pack. -/
theorem mulCanLaw' : type_of% @TC0SubExp.ArithImpl.mulCanLaw_derivable := by
  obtain ⟨c, hc⟩ := mulCanLaw_realized
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `mulI_pad_derivesEach` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def mulI_pad.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → (B' : ℕ) → Interface V B → Interface V B →
         B ≤ B' → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (x y : Interface V B) (h : B ≤ B') (M e : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
          RealizesEach (ρ V B B' x y h) hyps (e + 46) (c * ((B' + 1) * (M + 1)) ^ c)
            (mulI (x.pad h) (y.pad h) ≐ mulI x y)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := umulWidthLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B B'} _ hyps x y h M e hx hy hxd hyd =>
      RealizesEach.mono_bounds ?core le_rfl (hc B' M)⟩
    case core =>
      /-- Notation: $l=\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,y)$, $r=\mathsf{Mul}(x,y)$.
      The padded interfaces have size $\le M+B'$ and depth $\le e+1$; $l$ and $r$ have size
      $\le S=\mathrm{mulSignedSize}(B',M+B')$ and depth $\le e+16$. The horizon is $2B'$. -/
      have hxp : (x.pad h).size ≤ M + B' := by
        rw [Interface.size_pad]
        omega
      have hyp : (y.pad h).size ≤ M + B' := by
        rw [Interface.size_pad]
        omega
      have hxpd : (x.pad h).depth ≤ e + 1 := (Interface.depth_pad_le x h).trans (by omega)
      have hypd : (y.pad h).depth ≤ e + 1 := (Interface.depth_pad_le y h).trans (by omega)
      have hx' : x.size ≤ M + B' := by omega
      have hy' : y.size ≤ M + B' := by omega
      have hxd' : x.depth ≤ e + 1 := by omega
      have hyd' : y.depth ≤ e + 1 := by omega
      have hl := mulSigned_size_depth_mulI (m := B') le_rfl hxp hyp hxpd hypd
      have hr := mulSigned_size_depth_mulI (m := B') h hx' hy' hxd' hyd'
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have hb1' := one_le_sumBlock B'
      have hb2' := le_two_pow_sumBlock B'
      have hb3' := two_pow_sumBlock_le B'
      /-- Step 1: the magnitude sequences of $l$ and of $r$ are the unsigned products with $B'$
      and with $B$ partial products (padding does not change the magnitude sequences). -/
      have Ml := ((h₁ hyps (x.pad h) (y.pad h) (2 * B') (M + B') (e + 1) hxp hyp hxpd
        hypd).mono_depth (d' := e + 46)).left
      rw [magSeq_pad, magSeq_pad] at Ml
      have Mr := ((h₁ hyps x y (2 * B') M e hx hy hxd hyd).mono_bounds
        (by omega : e + 41 ≤ e + 46) (polyBound_mono (n' := 3 * B') (by omega) le_rfl)).left
      /-- Step 2: the partial products of the bits $B\le j<B'$ of $|x|$ (the formula $\bot$)
      can be dropped. -/
      have hzx : RealizesEach _ hyps (e + 46) 2 (BitSeq.zeroSeqs (magSeq x) B B') :=
        RealizesEach.zeroSeqs fun i hi _ => by
          rw [magSeq_of_le x hi]
          exact Realizes.bot_nil.mono_depth
      have wd : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (umul B' (magSeq x) (magSeq y)) (umul B (magSeq x) (magSeq y))
            (2 * B')) :=
        ((h₂ (sumBlock B) (sumBlock B') B B' (magSeq x) (magSeq y) (2 * B') (M + 1) (e + 1) hb1
          hb1' h hb2 hb2' (magSeq_bounded hx hxd B') (magSeq_bounded hy hyd _)).of_le le_rfl
            (polyBound_mono (n' := 7 * B' + 4) (by omega) le_rfl)).apply (r := B') (by omega)
              (mulSigned_length_umulWidthLaw_hyps _ _ _ _ _ _ _) hzx
      have hmag2 := (Ml.eqSeqs_trans wd).eqSeqs_trans Mr.eqSeqs_symm
      have hmax : max (2 * B') (2 * B) = 2 * B' := by omega
      have hmag : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (magSeq (mulI (x.pad h) (y.pad h))) (magSeq (mulI x y))
            (max (2 * B') (2 * B))) := (by
        rw [hmax]
        exact hmag2)
      /-- Step 3: the disjunctions of the magnitude bits of $l$ and of $r$ are equivalent
      (congruence of the disjunction, in both directions); congruence of the sign bit. -/
      have o1 := mulSigned_orMags_congr_realizes hl.1 hr.1 hl.2 hr.2 (by omega)
        (le_refl (2 * B')) hmag2
      have o2 := mulSigned_orMags_congr_realizes hr.1 hl.1 hr.2 hl.2 (by omega)
        (by omega : 2 * B ≤ 2 * B') hmag2.eqSeqs_symm
      have hq := mulSigned_bxor_bdd hx hy hxd hyd
      have hle := mulSigned_le_size B' (M + B')
      have hsign : RealizesEach _ hyps (e + 46) _
          (Formula.iffSeqs (mulI (x.pad h) (y.pad h)).sign (mulI x y).sign) :=
        Law.realizes_step_of_abstract (hτ _) _ mulSignedSignCongrLaw_valid (k := 3) (by decide) _
          (mulSignedSignCongrLaw_subst (bxor x.sign y.sign)
            (Formula.or (mulI (x.pad h) (y.pad h)).mags) (Formula.or (mulI x y).mags))
          (mulSignedSignCongr_atoms (bdd_mono hq) hl.1 hr.1 hl.2 hr.2) (by omega)
          (RealizesEach.iffSeqs o1 o2)
      have fin := hsign.interface_eqSeqs hmag
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulI_pad.pack`. -/
def mulI_pad.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B B' : ℕ)
    (x y : Interface V B) (h : B ≤ B') :
    List (Derivation V) :=
  (mulI_pad.pack τ κ).1 V B B' x y h

/-- `mulI_pad_derivesEach` with the generator named. -/
@[blueprint "uni:muli-pad-realized"
  (statement := /-- The statement `mulI\_pad\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulI_pad_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (x y : Interface V B) (h : B ≤ B') (M e : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        RealizesEach (mulI_pad.gen τ κ V B B' x y h) hyps (e + 46) (c * ((B' + 1) * (M + 1)) ^ c)
          (mulI (x.pad h) (y.pad h) ≐ mulI x y) :=
  (mulI_pad.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulI_pad_derivesEach`, from the pack. -/
theorem mulI_pad' : type_of% @TC0SubExp.ArithImpl.mulI_pad_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulI_pad_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B B' hyps x y h M e h1 h2 h3 h4
  exact (hc hyps x y h M e h1 h2 h3 h4).derivesEach

/-- `mulPaddingLaw_derivable` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def mulPaddingLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) → (B' : ℕ) → (h : B ≤ B') →
         List
           (Derivation
             (lawVarOf
               ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw
                 B B' h))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B B' : ℕ) (h : B ≤ B'),
        1 ≤ B →
          ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw
            B B' h).Realized
            (ρ B B' h) mulD₀ (c * B' ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulI_pad_realizesEach.{0} hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B B' h hB =>
      Law.Realized.of_le ?core le_rfl (hc B' (hB.trans h))⟩
    case core =>
      /-- The formal inputs have size $B+1\le B'+1$ and depth $0$: depth $46\le d_0$. -/
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw
          B B' h).hyps}
        (ArithVar.input 0) (ArithVar.input 1) h (B' + 1) 0
        ((depth_size_input 0).2.le.trans (by omega))
        ((depth_size_input 1).2.le.trans (by omega)) (depth_size_input 0).1.le
        (depth_size_input 1).1.le
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
        (mulPaddingLaw_concl B B' h)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `mulPaddingLaw.pack`. -/
def mulPaddingLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B B' : ℕ) (h : B ≤ B') :
    List (Derivation (lawVarOf
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw B B' h))) :=
  (mulPaddingLaw.pack τ κ).1 B B' h

/-- `mulPaddingLaw_derivable` with the generator named. -/
@[blueprint "uni:mulpaddinglaw-realized"
  (statement := /-- The statement `mulPaddingLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulPaddingLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B B' : ℕ) (h : B ≤ B'),
      1 ≤ B →
        ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw
          B B' h).Realized
          (mulPaddingLaw.gen τ κ B B' h) mulD₀ (c * B' ^ c) :=
  (mulPaddingLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulPaddingLaw_derivable`, from the pack. -/
theorem mulPaddingLaw' : type_of% @TC0SubExp.ArithImpl.mulPaddingLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := mulPaddingLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B B' h h1
  exact (hc B B' h h1).derivable

/-- `mulI_one_derivesEach` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def mulI_one.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Derivation V →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
        (x : Interface V B) (M e t : ℕ),
        1 ≤ B → x.size ≤ M → x.depth ≤ e → Realizes π₁ hyps (e + 46) t x.canSeq →
          RealizesEach (ρ V B x π₁) hyps (e + 46) (c * ((B + 1) * (M + t + 1)) ^ c)
            (mulI x (Interface.const B 1) ≐ x)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := umulOneLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ _ hyps x M e t hB hx hxd hcan =>
      ?main⟩
    case main =>
      /-- Notation: $o=\underline1$ of width $B$ (size $\le B+1$, depth $\le1$),
      $l=\mathsf{Mul}(x,o)$; all sizes are expressed in $B$ and $M_1=M+t$; $x$ and $o$ have
      size $\le M_1+B+1$ and depth $\le e+1$, and $l$ has size
      $\le S=\mathrm{mulSignedSize}(B,M_1+B+1)$ and depth $\le e+16$. The horizon is $2B$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc B M₁)
      have ho := mulSigned_size_depth_const (V := V) B 1
      have hx₁ : x.size ≤ M₁ := by omega
      have hx₂ : x.size ≤ M₁ + B + 1 := by omega
      have ho₂ : (Interface.const B 1 : Interface V B).size ≤ M₁ + B + 1 := by omega
      have hxd₂ : x.depth ≤ e + 1 := by omega
      have hod₂ : (Interface.const B 1 : Interface V B).depth ≤ e + 1 := by omega
      have hl := mulSigned_size_depth_mulI (m := B) le_rfl hx₂ ho₂ hxd₂ hod₂
      have hle := mulSigned_le_size B (M₁ + B + 1)
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      /-- Step 1: $|l|\equiv_{2B}\mathrm{umul}_B(|x|,\underline1)\equiv_{2B}|x|$ (the magnitude
      sequence of $o$ is $\underline1$; one on the right; the truncation of $|x|$ to $B$ bits is
      $|x|$). -/
      have hM := ((h₁ hyps x (Interface.const B 1) (2 * B) (M₁ + B + 1) (e + 1) hx₂ ho₂ hxd₂
        hod₂).mono_depth (d' := e + 46)).left
      rw [mulSigned_magSeq_const_one hB] at hM
      have hone : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (umul B (magSeq x) (BitSeq.ofNat 1)) (BitSeq.take B (magSeq x))
            (2 * B)) :=
        ((h₂ (sumBlock B) B (magSeq x) (2 * B) (M₁ + 1) (e + 1) hb1 hb2
          (magSeq_bounded hx₁ hxd B)).of_le (by omega : e + 1 + 42 ≤ e + 46)
            (polyBound_mono (n' := 5 * B + 2) (by omega) le_rfl)).apply_nil rfl
      rw [mulSigned_take_magSeq] at hone
      have hmag2 := hM.eqSeqs_trans hone
      have hmax : max (2 * B) B = 2 * B := by omega
      have hmag : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (magSeq (mulI x (Interface.const B 1))) (magSeq x) (max (2 * B) B)) := (by
        rw [hmax]
        exact hmag2)
      /-- Step 2: $x^\pm\Rightarrow\bigvee_jx_j$ (the given $\mathrm{Can}(x)$) and
      $\bigvee_jx_j\Rightarrow\bigvee_jl_j$ (congruence of the disjunction, Step 1), hence
      $x^\pm\Rightarrow\bigvee_jl_j$. -/
      have c1 := mulSigned_canSeq_or_realizes hx₁ hxd (by omega)
        (hcan.mono_bounds le_rfl (by omega : t ≤ M₁))
      have c2 := mulSigned_orMags_congr_realizes (hx₂.trans (by omega)) hl.1
        (hxd₂.trans (by omega)) hl.2 (by omega) (by omega : B ≤ 2 * B) hmag2.eqSeqs_symm
      have hso := c1.cut_append_le (Γ₁ := [x.sign]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [Formula.or (mulI x (Interface.const B 1)).mags]) c2
      /-- Step 3: the sign bit of $l$ is $(x^\pm\oplus\bot)\wedge\bigvee_jl_j$. -/
      have hsign : RealizesEach _ hyps (e + 46) _
          (Formula.iffSeqs (mulI x (Interface.const B 1)).sign x.sign) := (by
        rw [sign_mulI, mulSigned_const_one_sign]
        exact Law.realizes_step_of_abstract (hτ _) _ mulSignedOneSignLaw_valid (k := 7) (by decide)
          _
          (mulSignedOneSignLaw_subst x.sign (Formula.or (mulI x (Interface.const B 1)).mags))
          (mulSignedSignOr_atoms (m := B) le_rfl hx₂ ho₂ hxd₂ hod₂) (by omega)
          (RealizesEach.single hso))
      have fin := hsign.interface_eqSeqs hmag
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulI_one.pack`. -/
def mulI_one.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x : Interface V B) (π₁ : Derivation V) :
    List (Derivation V) :=
  (mulI_one.pack τ κ).1 V B x π₁

/-- `mulI_one_derivesEach` with the generator named. -/
@[blueprint "uni:muli-one-realized"
  (statement := /-- The statement `mulI\_one\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulI_one_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
      (x : Interface V B) (M e t : ℕ),
      1 ≤ B → x.size ≤ M → x.depth ≤ e → Realizes π₁ hyps (e + 46) t x.canSeq →
        RealizesEach (mulI_one.gen τ κ V B x π₁) hyps (e + 46) (c * ((B + 1) * (M + t + 1)) ^ c)
          (mulI x (Interface.const B 1) ≐ x) :=
  (mulI_one.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulI_one_derivesEach`, from the pack. -/
theorem mulI_one' : type_of% @TC0SubExp.ArithImpl.mulI_one_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulI_one_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x M e t h1 h2 h3 h4
  obtain ⟨_, h4'⟩ := h4.exists_realizes
  exact (hc hyps x M e t h1 h2 h3 h4').derivesEach

/-- `mulOneLaw_derivable` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def mulOneLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B).Realized
            (ρ B) mulD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulI_one_realizesEach.{0} hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- $\mathrm{Can}(x)$ is a hypothesis of the law (size $B+2$); depth $46\le d_0$. -/
      have hsd := size_depth_canSeq_le (x := (ArithVar.input 0 : Interface (ArithVar 1 B) B))
        le_rfl le_rfl
      have hin := depth_size_input (m := 1) (B := B) 0
      have hcan : Realizes _
          {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw
            B).hyps}
          (0 + 46) (B + 2) (ArithVar.input 0 : Interface (ArithVar 1 B) B).canSeq :=
        Realizes.hyp_le (mem_canSeqs 0) (by omega) (by omega)
      have key := h₁ _ (ArithVar.input 0) (B + 1) 0 (B + 2) hB hin.2.le hin.1.le hcan
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
        (mulOneLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `mulOneLaw.pack`. -/
def mulOneLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B))) :=
  (mulOneLaw.pack τ κ).1 B

/-- `mulOneLaw_derivable` with the generator named. -/
@[blueprint "uni:mulonelaw-realized"
  (statement := /-- The statement `mulOneLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem mulOneLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B).Realized
          (mulOneLaw.gen τ κ B) mulD₀ (c * B ^ c) :=
  (mulOneLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulOneLaw_derivable`, from the pack. -/
theorem mulOneLaw' : type_of% @TC0SubExp.ArithImpl.mulOneLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := mulOneLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `mulI_sq_nonneg_derives` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def mulI_sq_nonneg.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Derivation V //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x : Interface V B)
        (M e : ℕ),
        x.size ≤ M → x.depth ≤ e →
          Realizes (ρ V B x) hyps (e + 22) (c * ((B + 1) * (M + 1)) ^ c) (mulI x x).nnSeq} :=
  ⟨_, fun hτ => by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} _ hyps x M e hx hxd =>
      Realizes.mono_bounds ?core le_rfl (hc B M)⟩
    case core =>
      /-- The instance of the law of the sign bit of a square at $s=x^\pm$ and
      $o=\bigvee_j\mathsf{Mul}(x,x)_j$. -/
      have fin : Realizes _ hyps (e + 22) _ (mulI x x).nnSeq :=
        (Law.realizes_step_of_abstract (hτ _) _ mulSignedSqSignLaw_valid (k := 6) (by decide) _
          (mulSignedSqSignLaw_subst x.sign (Formula.or (mulI x x).mags))
          (mulSignedSignOr_atoms (m := B) le_rfl hx hx hxd hxd) (by omega) RealizesEach.nil).head
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulI_sq_nonneg.pack`. -/
def mulI_sq_nonneg.gen (τ : TautFam) (V : Type u) [DecidableEq V] (B : ℕ) (x : Interface V B) :
    Derivation V :=
  (mulI_sq_nonneg.pack τ).1 V B x

/-- `mulI_sq_nonneg_derives` with the generator named. -/
@[blueprint "uni:muli-sq-nonneg-realized"
  (statement := /-- The statement `mulI\_sq\_nonneg\_derives` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulI_sq_nonneg_realizes {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} [DecidableEq V] (hyps : Set (Sequent V)) (x : Interface V B)
      (M e : ℕ),
      x.size ≤ M → x.depth ≤ e →
        Realizes (mulI_sq_nonneg.gen τ V B x) hyps (e + 22) (c * ((B + 1) * (M + 1)) ^ c)
          (mulI x x).nnSeq :=
  (mulI_sq_nonneg.pack τ).2 hτ

/-- The statement of the library, `mulI_sq_nonneg_derives`, from the pack. -/
theorem mulI_sq_nonneg' : type_of% @TC0SubExp.ArithImpl.mulI_sq_nonneg_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := mulI_sq_nonneg_realizes hτ
  refine ⟨c, ?_⟩
  intro V B hyps x M e h1 h2
  exact (hc hyps x M e h1 h2).derives

/-- `sqNonnegLaw_derivable` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def sqNonnegLaw.pack (τ : TautFam) :
    {ρ : (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B))) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B).Realized
            (ρ B) mulD₀ (c * B ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, h₁⟩ := mulI_sq_nonneg_realizes.{0} hτ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The formal input has size $B+1$ and depth $0$: depth $22\le d_0$. -/
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw
          B).hyps}
        (ArithVar.input 0) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 0).1.le
      have fin := Law.Realized.of_concl_eq
        ((RealizesEach.single key).mono_depth (d' := mulD₀) (by decide)) (sqNonnegLaw_concl B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `sqNonnegLaw.pack`. -/
def sqNonnegLaw.gen (τ : TautFam) (B : ℕ) :
    List (Derivation (lawVarOf
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B))) :=
  (sqNonnegLaw.pack τ).1 B

/-- `sqNonnegLaw_derivable` with the generator named. -/
@[blueprint "uni:sqnonneglaw-realized"
  (statement := /-- The statement `sqNonnegLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem sqNonnegLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B).Realized
          (sqNonnegLaw.gen τ B) mulD₀ (c * B ^ c) :=
  (sqNonnegLaw.pack τ).2 hτ

/-- The statement of the library, `sqNonnegLaw_derivable`, from the pack. -/
theorem sqNonnegLaw' : type_of% @TC0SubExp.ArithImpl.sqNonnegLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := sqNonnegLaw_realized hτ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

/-- `mulI_eqZero_derivesEach` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def mulI_eqZero.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (B : ℕ) → Interface V B → Interface V B → Derivation V →
         Derivation V → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ π₂ : Derivation V} {π₃ : List (Derivation V)}
        [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B) (M e t₁ t₂ t₃ : ℕ),
        x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
        Realizes π₁ hyps (e + 58) t₁ y.canSeq → Realizes π₂ hyps (e + 58) t₂ x.nzSeq →
        RealizesEach π₃ hyps (e + 58) t₃ (mulI x y ≐ Interface.const (2 * B) 0) →
          RealizesEach (ρ V B x y π₁ π₂ π₃) hyps (e + 58)
            (c * ((B + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c)
            (y ≐ Interface.const B 0)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := umulEqZeroLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B π₁ π₂ π₃} _ hyps x y M e t₁ t₂ t₃
      hx hy hxd hyd hcan hnz hw => ?main⟩
    case main =>
      /-- Notation: $P=\mathrm{umul}_B(|x|,|y|)$; all sizes are expressed in $B$ and
      $M_1=M+t_1+t_2+t_3$; the horizon is $n=2B+\lceil\log_2(B+1)\rceil+3\le3B+3$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + t₃ := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc B M₁)
      have hx₁ : x.size ≤ M₁ := by omega
      have hy₁ : y.size ≤ M₁ := by omega
      have hcan₁ := hcan.mono_bounds le_rfl (by omega : t₁ ≤ M₁)
      have hnz₁ := hnz.mono_bounds le_rfl (by omega : t₂ ≤ M₁)
      have hw₁ := (hw.mono_bounds le_rfl (by omega : t₃ ≤ M₁)).of_interface_eqSeqs.2
      have hb1 := one_le_sumBlock B
      have hb2 := le_two_pow_sumBlock B
      have hb3 := two_pow_sumBlock_le B
      have hL := clog_succ_le B
      obtain ⟨n, hn⟩ : ∃ n, n = 2 * B + Nat.clog 2 (B + 1) + 3 := ⟨_, rfl⟩
      subst hn
      /-- Step 1: the magnitude bits of $\mathsf{Mul}(x,y)$ are false (hypothesis, and
      $\bot\Rightarrow$): $P_i\Rightarrow$ for $i<2B$. -/
      have low : RealizesEach _ hyps (e + 58) _
          (BitSeq.zeroSeqs (umul B (magSeq x) (magSeq y)) 0 (2 * B)) :=
        RealizesEach.zeroSeqs fun i _ hi => by
          have h := (hw₁.eqSeqs_bit (i := i) (by omega)).iff_mp
          rw [magSeq_const_zero, magSeq_of_lt _ hi] at h
          exact h.cut_append_le (Γ₁ := [umul B (magSeq x) (magSeq y) i]) (Δ₁ := []) (Γ₂ := [])
            (Δ₂ := []) Realizes.bot_nil.mono_depth
      /-- Step 2: $P$ vanishes from $2B$ on (the exact width): $P\equiv_n\underline0$. -/
      have hMn := (h₁ hyps x y (2 * B + Nat.clog 2 (B + 1) + 3) M₁ e hx₁ hy₁ hxd hyd).mono_bounds
        (by omega : e + 41 ≤ e + 58) (polyBound_mono (n' := 4 * B + 3) (by omega) le_rfl)
      have Pz := mulSigned_zeroSeqs_split_realizesEach low hMn.right
      /-- Step 3: no zero divisors for the unsigned product, at the horizon $n$: the first
      hypothesis is the given sequent $\Rightarrow x_0,\dots,x_{B-1}$, and the bits of $|y|$ from
      $B$ on are the formula $\bot$. Conclusion: $|y|_k\Rightarrow$ for $k<B$. -/
      have hzy : RealizesEach _ hyps (e + 58) 2
          (BitSeq.zeroSeqs (magSeq y) B (2 * B + Nat.clog 2 (B + 1) + 3)) :=
        RealizesEach.zeroSeqs fun i hi _ => by
          rw [magSeq_of_le y hi]
          exact Realizes.bot_nil.mono_depth
      have hnz' : Realizes π₂ hyps (e + 58) M₁ ([] ⟹ (List.range B).map (magSeq x)) := by
        rw [mulSigned_range_map_magSeq]
        exact hnz₁
      have zy : RealizesEach _ hyps (e + 58) _ (BitSeq.zeroSeqs (magSeq y) 0 B) :=
        ((h₂ (sumBlock B) B (magSeq x) (magSeq y) B (2 * B + Nat.clog 2 (B + 1) + 3) (M₁ + 1)
          (e + 1) hb1 hb2 (by omega) (magSeq_bounded hx₁ hxd B)
          (magSeq_bounded hy₁ hyd _)).of_le le_rfl
            (polyBound_mono (n' := 6 * B + 5) (by omega) le_rfl)).apply (r := 6 * B + 7)
              (by omega) ((mulSigned_length_umulEqZeroLaw_hyps _ _ _ _ _ _).trans (by omega))
              (((RealizesEach.single hnz').append Pz).append hzy)
      /-- Step 4: $y^\pm\Rightarrow$: the given $\mathrm{Can}(y)$ and one cut per magnitude bit
      of $y$. -/
      have h1 := Cert.size_eq_sign_add_mags y
      have h2 := Cert.depth_eq_max_sign_mags y
      have hcb := size_depth_canSeq_le hy₁ hyd
      have hm : y.mags = (List.finRange B).map y.mag := List.ofFn_eq_map
      have hsy := Realizes.cut_succ_all_le (hyps := hyps) (d := e + 58) (List.finRange B)
        (g := y.mag) (Γ := [y.sign]) (m := B) (L := M₁ + 1)
        (fun i _ => by
          have hA : y.mag i ∈ y.mags := List.mem_ofFn.2 ⟨i, rfl⟩
          have hAs := size_le_sizeList hA
          have hAd := depth_le_depthList hA
          have h := zy.zeroSeqs_bit (Nat.zero_le i) i.isLt
          rw [magSeq_of_lt y i.isLt] at h
          exact h.weaken_le (L := M₁ + 1) (by simp) (List.Subset.refl _) (by seq_arith)
            (by seq_arith))
        (by rw [← hm]; exact hcan₁) (by simp) (by rw [← hm]; exact hcb.1)
      /-- Step 5: the sequents of $y\doteq\underline0$: both sides of every equivalence are
      false. -/
      have hbm := magSeq_bounded hy₁ hyd B
      have hsb := size_depth_sign_le hy₁ hyd
      have hsign := RealizesEach.iffSeqs_of_false (M := M₁ + 1) (G := Formula.bot) hsy
        Realizes.bot_nil.mono_depth ⟨by omega, by omega⟩ ⟨by simp, by simp⟩
      rw [← (const_zero_bits B).1] at hsign
      have hmag : RealizesEach _ hyps (e + 58) _
          (BitSeq.eqSeqs (magSeq y) (magSeq (Interface.const B 0 : Interface V B)) (max B B)) :=
        RealizesEach.eqSeqs fun i hi => by
          have hi' : i < B := by omega
          have hbi := hbm i hi'
          rw [magSeq_const_zero]
          exact RealizesEach.iffSeqs_of_false (M := M₁ + 1) (zy.zeroSeqs_bit (Nat.zero_le i) hi')
            Realizes.bot_nil.mono_depth ⟨hbi.1, by omega⟩ ⟨by simp, by simp⟩
      have fin := hsign.interface_eqSeqs hmag
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `mulI_eqZero.pack`. -/
def mulI_eqZero.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (B : ℕ)
    (x y : Interface V B) (π₁ π₂ : Derivation V)
    (π₃ : List (Derivation V)) :
    List (Derivation V) :=
  (mulI_eqZero.pack τ κ).1 V B x y π₁ π₂ π₃

/-- `mulI_eqZero_derivesEach` with the generator named. -/
@[blueprint "uni:muli-eqzero-realized"
  (statement := /-- The statement `mulI\_eqZero\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulI_eqZero_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} {π₁ π₂ : Derivation V} {π₃ : List (Derivation V)}
      [DecidableEq V] (hyps : Set (Sequent V)) (x y : Interface V B) (M e t₁ t₂ t₃ : ℕ),
      x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e → Realizes π₁ hyps (e + 58) t₁ y.canSeq →
      Realizes π₂ hyps (e + 58) t₂ x.nzSeq →
      RealizesEach π₃ hyps (e + 58) t₃ (mulI x y ≐ Interface.const (2 * B) 0) →
        RealizesEach (mulI_eqZero.gen τ κ V B x y π₁ π₂ π₃) hyps (e + 58)
          (c * ((B + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c) (y ≐ Interface.const B 0) :=
  (mulI_eqZero.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulI_eqZero_derivesEach`, from the pack. -/
theorem mulI_eqZero' : type_of% @TC0SubExp.ArithImpl.mulI_eqZero_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := mulI_eqZero_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V B hyps x y M e t₁ t₂ t₃ h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, h5'⟩ := h5.exists_realizes
  obtain ⟨_, h6'⟩ := h6.exists_realizes
  obtain ⟨_, h7'⟩ := h7.exists_realizesEach
  exact (hc hyps x y M e t₁ t₂ t₃ h1 h2 h3 h4 h5' h6' h7').derivesEach

/-- `mulEqZeroLaw_derivable` (`ArithImpl/MulLawsSigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def mulEqZeroLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (B : ℕ) →
         List
           (Derivation
             (lawVarOf
               ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw B)))
           //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw B).Realized
            (ρ B) mulD₀ (c * B ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := mulI_eqZero_realizesEach.{0} hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
      Law.Realized.of_le ?core le_rfl (hc B hB)⟩
    case core =>
      /-- The hypotheses of the law: $\mathrm{Can}(y)$ and $\Rightarrow x_0,\dots,x_{B-1}$ (size
      $\le B+2$) and the sequents of $\mathsf{Mul}(x,y)\doteq\underline0$ (size $\le2K+3$ and
      depth $\le16$, where $K=6539\,(B+1)^7+2B+1$ bounds the sizes of $\mathsf{Mul}_B$ and of
      $\underline0$); depth $58\le d_0$. -/
      have hH : ∀ P, P ∈ ArithVar.canSeqs 2 B ++ [(ArithVar.input 0).nzSeq] ++
          (mulI (ArithVar.input 0) (ArithVar.input 1) ≐ Interface.const (2 * B) 0) →
          P ∈ {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
            mulTemplate).mulEqZeroLaw B).hyps} := fun P hP => by
        rw [mulEqZeroLaw_hyps]
        exact hP
      have hin₀ := depth_size_input (m := 2) (B := B) 0
      have hin₁ := depth_size_input (m := 2) (B := B) 1
      have hsd₁ := size_depth_canSeq_le
        (x := (ArithVar.input 1 : Interface (ArithVar 2 B) B)) le_rfl le_rfl
      have hsd₀ := size_depth_nzSeq (ArithVar.input 0 : Interface (ArithVar 2 B) B)
      have hcan : Realizes _
          {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw
            B).hyps}
          (0 + 58) (B + 2) (ArithVar.input 1 : Interface (ArithVar 2 B) B).canSeq :=
        Realizes.hyp_le
          (hH _ (List.mem_append_left _ (List.mem_append_left _ (mem_canSeqs 1))))
          (by omega) (by omega)
      have hnz : Realizes _
          {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw
            B).hyps}
          (0 + 58) (B + 2) (ArithVar.input 0 : Interface (ArithVar 2 B) B).nzSeq :=
        Realizes.hyp_le (hH _ (by simp)) (by omega) (by omega)
      have hw₁ := size_mulTemplate_le B
      have hw₂ := depth_mulTemplate_le B
      have ho := size_depth_const_zero (V := ArithVar 2 B) (2 * B)
      have hsd := fun S hS => size_depth_of_mem_interface_eqSeqs
        (w := mulI (ArithVar.input 0 : Interface (ArithVar 2 B) B) (ArithVar.input 1))
        (w' := (Interface.const (2 * B) 0 : Interface (ArithVar 2 B) (2 * B)))
        (M := 6539 * (B + 1) ^ 7 + (2 * B + 1)) (e := 15) (S := S)
        (hw₁.trans (Nat.le_add_right _ _)) (ho.1.trans (Nat.le_add_left _ _)) hw₂
        (ho.2.trans (by omega)) hS
      have hweq := RealizesEach.of_hyps (d := 0 + 58)
        (fun S hS => hH S (List.mem_append_right _ hS))
        (fun S hS => (hsd S hS).2.trans (by omega)) (fun S hS => (hsd S hS).1)
      have key := h₁ _ (ArithVar.input 0) (ArithVar.input 1) (B + 1) 0 _ _ _ hin₀.2.le hin₁.2.le
        hin₀.1.le hin₁.1.le hcan hnz hweq
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide)) rfl
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `mulEqZeroLaw.pack`. -/
def mulEqZeroLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (B : ℕ) :
    List (Derivation (lawVarOf
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw B))) :=
  (mulEqZeroLaw.pack τ κ).1 B

/-- `mulEqZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:muleqzerolaw-realized"
  (statement := /-- The statement `mulEqZeroLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem mulEqZeroLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw B).Realized
          (mulEqZeroLaw.gen τ κ B) mulD₀ (c * B ^ c) :=
  (mulEqZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `mulEqZeroLaw_derivable`, from the pack. -/
theorem mulEqZeroLaw' : type_of% @TC0SubExp.ArithImpl.mulEqZeroLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := mulEqZeroLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro B h1
  exact (hc B h1).derivable

end ArithImpl

end TC0SubExp
