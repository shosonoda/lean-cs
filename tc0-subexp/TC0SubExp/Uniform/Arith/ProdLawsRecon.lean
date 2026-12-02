import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.ProdLawsRecon
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.ModLaws
import TC0SubExp.Uniform.Arith.ModLawsOrder

/-!
# The derivations of `ArithImpl/ProdLawsRecon.lean` named

The twin of `TC0SubExp/ArithImpl/ProdLawsRecon.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the
statement with the generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; a pack is the proof of the library after renaming, by the script or by hand.
Statements whose generator needs more data than the script gave it, or whose case distinctions
need the hypotheses as a list (`ListHyps`), are changed accordingly.
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `selSum_cons_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def selSum_cons.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ' : (V : Type u) → [DecidableEq V] → ℕ → ℕ → (ℕ → ℕ) → (ℕ → Formula V) → List (BitSeq V) → ℕ →
         ℕ → (ℕ → Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
        (b k : ℕ) (w : ℕ → ℕ) (ρ : ℕ → Formula V) (Xs : List (BitSeq V)) (b₀ n N M e D t : ℕ),
        1 ≤ b → Xs.length + 1 ≤ 2 ^ b → b₀ < k → n ≤ N → k ≤ N → 2 ^ b ≤ N → e + 39 ≤ D →
        (∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
        (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M (e + 1)) →
        (∀ r < k, Realizes (π₁ r) hyps D t (decSeq (r = b₀) (ρ r))) →
          RealizesEach (ρ' V b k w ρ Xs b₀ n π₁) hyps D (c * ((N + 1) * (M + t + 1)) ^ c)
            (BitSeq.eqSeqs (usumB b (selSeq k w ρ :: Xs)) (uadd (usumB b Xs) (BitSeq.ofNat (w b₀)))
              n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumConsLaw_realized hτ hκ
    obtain ⟨c₂, hGr⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps b k w ρ Xs b₀ n N M e D t
      hb hlen hb₀ hnN hkN hbN hD hρ hXs hst => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+t+N$. The selected constant
      and the numbers are $(n+2b,M_1^2+1,e+1)$-bounded; the sums are $(n,K,e+12)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t + N := ⟨_, rfl⟩
      refine RealizesEach.mono_bounds ?core le_rfl (hc n N (M + t) M₁ hnN hM₁.le)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hsq : M₁ ≤ M₁ * M₁ + 1 := (Nat.le_mul_self M₁).trans (Nat.le_succ _)
      have hρ₁ : ∀ r < k, (ρ r).size ≤ M₁ ∧ (ρ r).depth ≤ e := fun r hr => bdd_mono (hρ r hr)
      have hst₁ : ∀ r < k, Realizes _ hyps D M₁ (decSeq (r = b₀) (ρ r)) := fun r hr =>
        (hst r hr).mono_bounds le_rfl (by omega)
      have hbd : ∀ Y ∈ selSeq k w ρ :: Xs, BitSeq.Bounded Y (n + 2 * b) (M₁ * M₁ + 1) (e + 1) :=
        fun Y hY => by
          rcases List.mem_cons.1 hY with rfl | hY
          · exact fun i _ => reconSel_bdd hρ₁ (by omega) w i
          · exact (hXs Y hY).mono_bdd (by omega) le_rfl
      have hℓ : Xs.length * (2 ^ b - 1) ≤ M₁ * M₁ := Nat.mul_le_mul (by omega) (by omega)
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) *
          n ^ 2 + (M₁ * M₁ + 1) := ⟨_, rfl⟩
      have hS : BitSeq.Bounded (usumB b Xs) n K (e + 12) :=
        (bounded_usumB (fun Y hY => (hbd Y (List.mem_cons_of_mem _ hY)).mono (by omega) le_rfl
          le_rfl) hℓ).mono_bdd
      have hXK : BitSeq.Bounded (selSeq k w ρ) n K (e + 12) := fun i _ =>
        bdd_mono (reconSel_bdd hρ₁ (by omega) w i)
      have hCK : BitSeq.Bounded (BitSeq.ofNat (w b₀) : BitSeq V) n K (e + 12) :=
        (bounded_ofNat _ n).mono_bdd
      /-- The recurrence of the sum, the selected constant in the decided case, congruence. -/
      have r1 : RealizesEach _ hyps D _ (BitSeq.eqSeqs (usumB b (selSeq k w ρ :: Xs))
          (uadd (usumB b Xs) (selSeq k w ρ)) n) :=
        ((hUc b (selSeq k w ρ) Xs n (M₁ * M₁ + 1) (e + 1) hb hlen hbd).of_le (d' := D) (by omega)
          (polyBound_mono (n' := n + 2 * M₁) (by omega) le_rfl)).apply_nil rfl
      have r2 : RealizesEach _ hyps D _ (BitSeq.eqSeqs (selSeq k w ρ) (BitSeq.ofNat (w b₀)) n) :=
        RealizesEach.eqSeqs_selSeq_ofNat w n hst₁ hb₀ hρ₁ (m := M₁) (by omega) (by omega)
      have r3 : RealizesEach _ hyps D _ (BitSeq.eqSeqs (uadd (usumB b Xs) (selSeq k w ρ))
          (uadd (usumB b Xs) (BitSeq.ofNat (w b₀))) n) :=
        hGr hyps (usumB b Xs) (usumB b Xs) (selSeq k w ρ) (BitSeq.ofNat (w b₀)) n K (e + 12) D _ _
          hS hS hXK hCK (by omega) (RealizesEach.eqSeqs_refl hS).mono_depth r2
      have fin := r1.eqSeqs_trans r3
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `selSum_cons.pack`. -/
def selSum_cons.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b k : ℕ)
    (w : ℕ → ℕ) (ρ : ℕ → Formula V) (Xs : List (BitSeq V)) (b₀ n : ℕ) (π₁ : ℕ → Derivation V) :
    List (Derivation V) :=
  (selSum_cons.pack τ κ).1 V b k w ρ Xs b₀ n π₁

/-- `selSum_cons_derivesEach` with the generator named. -/
@[blueprint "uni:selsum-cons-realized"
  (statement := /-- The statement `selSum\_cons\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem selSum_cons_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
      (b k : ℕ) (w : ℕ → ℕ) (ρ : ℕ → Formula V) (Xs : List (BitSeq V)) (b₀ n N M e D t : ℕ),
      1 ≤ b → Xs.length + 1 ≤ 2 ^ b → b₀ < k → n ≤ N → k ≤ N → 2 ^ b ≤ N → e + 39 ≤ D →
      (∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
      (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M (e + 1)) →
      (∀ r < k, Realizes (π₁ r) hyps D t (decSeq (r = b₀) (ρ r))) →
        RealizesEach (selSum_cons.gen τ κ V b k w ρ Xs b₀ n π₁) hyps D
          (c * ((N + 1) * (M + t + 1)) ^ c)
          (BitSeq.eqSeqs (usumB b (selSeq k w ρ :: Xs)) (uadd (usumB b Xs) (BitSeq.ofNat (w b₀)))
              n) :=
  (selSum_cons.pack τ κ).2 hτ hκ

/-- The statement of the library, `selSum_cons_derivesEach`, from the pack. -/
theorem selSum_cons' : type_of% @TC0SubExp.ArithImpl.selSum_cons_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := selSum_cons_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b k w ρ Xs b₀ n N M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  choose! π₁' h10' using fun u1 u2 => (h10 u1 u2).exists_realizes
  exact (hc hyps b k w ρ Xs b₀ n N M e D t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10').derivesEach

/-- `reconUltConst_uadd_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def reconUltConst_uadd.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → Derivation V →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
        (X : BitSeq V) (k a n M e D s : ℕ),
        2 ≤ n → k + a ≤ 2 ^ (n - 2) → a < 2 ^ (n - 2) → 1 ≤ e → e + 19 ≤ D →
        BitSeq.Bounded X n M e → Realizes π₁ hyps D s ([] ⟹ [ult X (BitSeq.ofNat k) n]) →
          RealizesEach (ρ V X k a n π₁) hyps D (c * ((n + 1) * (M + s + 1)) ^ c)
            ((BitSeq.zeroSeqs X (n - 2) n ++ BitSeq.zeroSeqs (uadd X (BitSeq.ofNat a)) (n - 2) n)
              ++
              [[carry X (BitSeq.ofNat a) n] ⟹ [], [] ⟹
                [ult (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat (k + a)) n]])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hHi⟩ := ultConstHighLaw_realized hτ
    obtain ⟨c₂, hUh⟩ := uaddHighLaw_realized hτ hκ
    obtain ⟨c₃, hAc⟩ := ultAddConstLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps X k a n M e D s hn hka ha he
      hD hX h => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=M+s$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc n M₁)
      have hX₁ : BitSeq.Bounded X n (M₁ + 1) e := hX.mono_bdd
      have hA₁ : BitSeq.Bounded (BitSeq.ofNat a : BitSeq V) n (M₁ + 1) e :=
        (bounded_ofNat a n).mono_bdd
      have h₁ := h.mono_bounds le_rfl (by omega : s ≤ M₁)
      have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      /-- The bit length of $X$ (a bound gives the bit length) and of the constant. -/
      have z1 : RealizesEach _ hyps D _ (BitSeq.zeroSeqs X (n - 2) n) :=
        (hHi X (n - 2) k n (M₁ + 1) e (by omega) hX₁).apply (r := 1) (by omega) le_rfl
          (RealizesEach.single h₁)
      have z2 : RealizesEach _ hyps D 2 (BitSeq.zeroSeqs (BitSeq.ofNat a : BitSeq V) (n - 2) n) :=
        RealizesEach.zeroSeqs fun i hi _ => Realizes.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot ha hi).symm
      /-- No carry out of $X+\underline a$; translation of the comparison by the constant. -/
      have z3 := (hUh X (BitSeq.ofNat a) (n - 2) n (M₁ + 1) e hX₁ hA₁).apply (r := 2 * n)
        (by omega) (length_uaddHighLaw_hyps X _ (n - 2) le_rfl) (z1.append z2)
      have hcarry : Realizes _ hyps D _ ([carry X (BitSeq.ofNat a) n] ⟹ []) :=
        z3.right.zeroSeqs_bit (i := n) (by omega) (by omega)
      have h4 := (hAc X k a n (M₁ + 1) e (by omega) hX₁).apply (r := 1) (by omega) le_rfl
        (RealizesEach.single hcarry)
      have h5 : Realizes _ hyps D _
          ([] ⟹ [ult (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat (k + a)) n]) :=
        h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [_]) h4.iff_mpr
      /-- The bit length of the sum. -/
      have z6 : RealizesEach _ hyps D _ (BitSeq.zeroSeqs (uadd X (BitSeq.ofNat a)) (n - 2) n) :=
        (hHi (uadd X (BitSeq.ofNat a)) (n - 2) (k + a) n (uaddSize n (M₁ + 1)) (e + 7) hka
          (bounded_uadd_common hX₁ hA₁)).apply (r := 1) (by omega) le_rfl (RealizesEach.single h5)
      have fin := (z1.append z6).append (RealizesEach.cons hcarry (RealizesEach.single h5))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconUltConst_uadd.pack`. -/
def reconUltConst_uadd.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (X : BitSeq V) (k a n : ℕ) (π₁ : Derivation V) :
    List (Derivation V) :=
  (reconUltConst_uadd.pack τ κ).1 V X k a n π₁

/-- `reconUltConst_uadd_derivesEach` with the generator named. -/
@[blueprint "uni:reconultconst-uadd-realized"
  (statement := /-- The statement `reconUltConst\_uadd\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUltConst_uadd_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} [DecidableEq V] (hyps : Set (Sequent V))
      (X : BitSeq V) (k a n M e D s : ℕ),
      2 ≤ n → k + a ≤ 2 ^ (n - 2) → a < 2 ^ (n - 2) → 1 ≤ e → e + 19 ≤ D → BitSeq.Bounded X n M e →
      Realizes π₁ hyps D s ([] ⟹ [ult X (BitSeq.ofNat k) n]) →
        RealizesEach (reconUltConst_uadd.gen τ κ V X k a n π₁) hyps D
          (c * ((n + 1) * (M + s + 1)) ^ c)
          ((BitSeq.zeroSeqs X (n - 2) n ++ BitSeq.zeroSeqs (uadd X (BitSeq.ofNat a)) (n - 2) n) ++
            [[carry X (BitSeq.ofNat a) n] ⟹ [], [] ⟹
              [ult (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat (k + a)) n]]) :=
  (reconUltConst_uadd.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconUltConst_uadd_derivesEach`, from the pack. -/
theorem reconUltConst_uadd' : type_of% @TC0SubExp.ArithImpl.reconUltConst_uadd_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconUltConst_uadd_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps X k a n M e D s h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, h7'⟩ := h7.exists_realizes
  exact (hc hyps X k a n M e D s h1 h2 h3 h4 h5 h6 h7').derivesEach

/-! ### Tools: the explicit chain of suffixes, hypotheses up to a step as a list -/

/-- The list of the last `t` members of `Xs`: the chain of suffixes of `exists_suffix_chain`
(`ArithImpl/SumLawsUnsigned.lean`) as a function, so that a generator can name it. -/
def reconSuffix {α : Type*} (Xs : List α) (t : ℕ) : List α :=
  Xs.drop (Xs.length - t)

/-- `exists_suffix_chain` for the explicit chain `reconSuffix` (named `Ys` in a proof). -/
theorem reconSuffix_spec {α : Type*} (Xs : List α) {Ys : ℕ → List α} (hY : Ys = reconSuffix Xs) :
    Ys 0 = [] ∧ Ys Xs.length = Xs ∧
      (∀ t < Xs.length, ∃ X ∈ Xs, Ys (t + 1) = X :: Ys t) ∧
      (∀ t, ∀ Z ∈ Ys t, Z ∈ Xs) ∧
      (∀ t, (Ys t).length ≤ t ∧ (Ys t).length ≤ Xs.length) := by
  subst hY
  refine ⟨by simp [reconSuffix], by simp [reconSuffix], ?_, ?_, ?_⟩
  · intro t ht
    have h : Xs.length - (t + 1) < Xs.length := by omega
    refine ⟨Xs[Xs.length - (t + 1)], List.getElem_mem h, ?_⟩
    have e : Xs.length - t = Xs.length - (t + 1) + 1 := by omega
    unfold reconSuffix
    rw [e]
    exact List.drop_eq_getElem_cons h
  · intro t Z hZ
    exact List.mem_of_mem_drop hZ
  · intro t
    simp only [reconSuffix, List.length_drop]
    omega

/-- A step of the chain of suffixes adds its first member. -/
theorem reconSuffix_succ {α : Type*} [Inhabited α] {Xs : List α} {Ys : ℕ → List α}
    (hY : Ys = reconSuffix Xs) {t : ℕ} (ht : t < Xs.length) :
    Ys (t + 1) = (Ys (t + 1)).headD default :: Ys t ∧ (Ys (t + 1)).headD default ∈ Xs := by
  obtain ⟨X, hX, h⟩ := (reconSuffix_spec Xs hY).2.2.1 t ht
  rw [h]
  exact ⟨rfl, hX⟩

/-- The hypotheses of the invariants up to a step, `{S | ∃ i ≤ j, S ∈ Inv i}`, are given by a
list (for the case distinctions inside an unrolled induction). -/
instance ListHyps.reconUpTo {V : Type u} (Inv : ℕ → List (Sequent V)) (j : ℕ) :
    ListHyps {S | ∃ i ≤ j, S ∈ Inv i} ((List.range (j + 1)).flatMap Inv) :=
  ⟨fun P => by simp⟩

/-- `selSum_ult_derives` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack with a
constant in front. The step of the unrolled induction is a flat case distinction, so the set of
hypotheses is given by a list (`ListHyps hyps hs`, an argument `hs` of the generator), and the
chain of suffixes is the function `reconSuffix`. -/
def selSum_ult.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ' : (V : Type u) → [DecidableEq V] → List ℕ → (ℕ → ℕ → Formula V) → List ℕ → ℕ →
         List (Sequent V) → (ℕ → List (Derivation V)) → Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} {hs : List (Sequent V)}
        [DecidableEq V] (hyps : Set (Sequent V)) [ListHyps hyps hs] (qs : List ℕ)
        (ρ : ℕ → ℕ → Formula V) (L : List ℕ) (n N M e D s : ℕ),
        0 < qs.prod → (∀ p ∈ qs, 0 < p) → (∀ p ∈ L, p ∈ qs) → L.length ≤ qs.length → 2 ≤ n →
        L.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → n ≤ N → 2 ^ sumBlock qs.length ≤ N →
        (∀ p ∈ qs, p ≤ N) → e + 39 ≤ D →
        (∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M ∧ (ρ p r).depth ≤ e) →
        (∀ p ∈ qs, RealizesEach (π₁ p) hyps D s (oneHotSeqs (ρ p) p)) →
          Realizes (ρ' V qs ρ L n hs π₁) hyps D (c * ((N + 1) * (M + s + 1)) ^ c)
            ([] ⟹
              [ult (usumB (sumBlock qs.length) (L.map fun p => selSeq p (CRT.crtMul qs p) (ρ p)))
                (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hA⟩ := selSum_cons_realizesEach hτ hκ
    obtain ⟨c₂, hU⟩ := reconUltConst_uadd_realizesEach hτ hκ
    obtain ⟨c₃, hMo⟩ := ultConstMonoLaw_realized hτ
    obtain ⟨c₄, hLo⟩ := ultConstLowLaw_realized hτ
    obtain ⟨c₅, hNil⟩ := usumNilLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} π₁ _ _ hyps _ qs ρ L n N M e D s hQ
      hpos hmem hLt hn hcst hnN hbN hpN hD hρ hone => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+s+N$. Notation:
      $b$ the block length, $L_j$ the list of the last $j$ members of $L$ (`reconSuffix`),
      $A_j$ the sum of their selected constants. The sums are $(n,K,e+12)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s + N := ⟨_, rfl⟩
      refine Realizes.mono_bounds ?core le_rfl (hc n N (M + s) M₁ hnN hM₁.le)
      have hb1 : 1 ≤ sumBlock qs.length := one_le_sumBlock _
      have hbt : qs.length ≤ 2 ^ sumBlock qs.length := le_two_pow_sumBlock _
      let Ys : ℕ → List ℕ := reconSuffix L
      obtain ⟨hY0, hYm, hYs, hsub, hlen⟩ := reconSuffix_spec L (Ys := Ys) rfl
      have hρ₁ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e := fun p hp r hr =>
        bdd_mono (hρ p hp r hr)
      have hone₁ : ∀ p ∈ qs, RealizesEach (π₁ p) hyps D M₁ (oneHotSeqs (ρ p) p) := fun p hp =>
        (hone p hp).mono_bounds le_rfl (by omega)
      have hpM : ∀ p ∈ qs, p ≤ M₁ := fun p hp => (hpN p hp).trans (by omega)
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) *
          n ^ 2 + 1 := ⟨_, rfl⟩
      let Sel : ℕ → BitSeq V := fun p => selSeq p (CRT.crtMul qs p) (ρ p)
      have hSL : ∀ Ls : List ℕ, (∀ p ∈ Ls, p ∈ qs) → Ls.length ≤ qs.length →
          BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel)) n K (e + 12) :=
        fun Ls h1 h2 => (bounded_selSum hρ₁ h1 hpM (by omega) (by omega)).mono_bdd
      have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 12) := fun c =>
        (bounded_ofNat c n).mono_bdd
      have hYmem : ∀ j, ∀ p ∈ Ys j, p ∈ qs := fun j p hp => hmem p (hsub j p hp)
      have hYlen : ∀ j, (Ys j).length ≤ qs.length := fun j => (hlen j).2.trans hLt
      have hXs : ∀ j, ∀ Y ∈ (Ys j).map Sel,
          BitSeq.Bounded Y (n + 2 * sumBlock qs.length) (M₁ * M₁ + 1) (e + 1) :=
        fun j Y hY => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hY
          exact fun i _ => reconSel_bdd (hρ₁ p (hYmem j p hp)) (hpM p (hYmem j p hp)) _ i
      /-- The invariant at $j\le\ell$ is the sequent
      $\Rightarrow A_j<_n\underline{|L_j|\,(Q-1)+1}$. -/
      let Inv : ℕ → List (Sequent V) := fun j =>
        [[] ⟹ [ult (usumB (sumBlock qs.length) ((Ys j).map Sel))
          (BitSeq.ofNat ((Ys j).length * (qs.prod - 1) + 1)) n]]
      have hult : ∀ j c, (ult (usumB (sumBlock qs.length) ((Ys j).map Sel))
          (BitSeq.ofNat c : BitSeq V) n).size ≤ carrySize n (K + 1) ∧
          (ult (usumB (sumBlock qs.length) ((Ys j).map Sel))
            (BitSeq.ofNat c : BitSeq V) n).depth ≤ e + 12 + 4 :=
        fun j c => size_depth_borrow_le (hSL (Ys j) (hYmem j) (hYlen j)) (hC c) (le_refl n)
      have hline : ∀ j i, j ≤ i → Realizes _ (hyps ∪ {S | ∃ j ≤ i, S ∈ Inv j}) D
          (carrySize n (K + 1) + 1)
          ([] ⟹ [ult (usumB (sumBlock qs.length) ((Ys j).map Sel))
            (BitSeq.ofNat ((Ys j).length * (qs.prod - 1) + 1)) n]) :=
        fun j i hji => Realizes.hyp_le (Or.inr ⟨j, hji, List.mem_singleton.2 rfl⟩)
          (by
            have := (hult j ((Ys j).length * (qs.prod - 1) + 1)).2
            seq_arith)
          (by
            have := (hult j ((Ys j).length * (qs.prod - 1) + 1)).1
            seq_arith)
      /-- Base: the empty sum is zero, and zero is below $1$. -/
      have hS0 : BitSeq.Bounded (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n K
          (e + 12) :=
        hSL [] (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
      have hz : RealizesEach _ hyps D _
          (BitSeq.zeroSeqs (usumB (sumBlock qs.length) ([] : List (BitSeq V))) 0 n) :=
        ((hNil V (sumBlock qs.length) n).apply_nil rfl).mono_depth
      have h0 : RealizesEach _ hyps D _ (Inv 0) :=
        ((hLo (usumB (sumBlock qs.length) ([] : List (BitSeq V))) 0 (0 * (qs.prod - 1) + 1) n K
          (e + 12) (by simp)
          (by
            have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
            omega) hS0).apply (r := n) (by omega)
          (reconLength_ultConstLow_hyps _ _ _ _) hz).of_eq (by
            change _ = [[] ⟹ [ult (usumB (sumBlock qs.length) ((Ys 0).map Sel))
              (BitSeq.ofNat ((Ys 0).length * (qs.prod - 1) + 1)) n]]
            rw [hY0]
            rfl)
      /-- Step ($j<\ell$, $L_{j+1}=(p,L_j)$): flat case distinction over the family of $p$. In
      the case $r'$ the new summand is the constant $w=w_p(r')\le Q-1$:
      $A_{j+1}\equiv_nA_j+\underline w$, without carry;
      $A_j+\underline w<\underline{|L_j|(Q-1)+1+w}$ (translation), hence
      $<\underline{|L_j|(Q-1)+1+(Q-1)}$ (monotonicity in the constant); congruence of the
      comparison. -/
      have hstep' : ∀ j p, j < L.length → p ∈ L →
          RealizesEach _ (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}) D _
            [[] ⟹ [ult (usumB (sumBlock qs.length) ((p :: Ys j).map Sel))
              (BitSeq.ofNat ((Ys j).length * (qs.prod - 1) + 1 + (qs.prod - 1))) n]] :=
        fun j p hj hp =>
        RealizesEach.by_cases_oneHot_decSeq (ρ p)
          ((hone₁ p (hmem p hp)).mono_hyps Set.subset_union_left)
          (fun r hr => (hρ₁ p (hmem p hp) r hr).1) (hpos p (hmem p hp)) (hpM p (hmem p hp))
          fun r' hr' hst =>
            have hw : CRT.crtMul qs p r' ≤ qs.prod - 1 := by
              have := CRT.crtMul_lt hQ p r'
              omega
            have hcs := selSum_ult_consts (len := (Ys j).length) (ℓ := L.length)
              (Q₁ := qs.prod - 1) (w := CRT.crtMul qs p r') (n := n)
              (by have := (hlen j).1; omega) hcst hw hn
            have hjq : (p :: Ys j).length ≤ qs.length := by
              have := (hlen j).1
              simp only [List.length_cons]
              omega
            have hpj : ∀ x ∈ p :: Ys j, x ∈ qs := fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hmem x hp
              · exact hYmem j x hx
            have bU := bounded_uadd_common (hSL (Ys j) (hYmem j) (hYlen j))
              (hC (CRT.crtMul qs p r'))
            have hA' := hA (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}))
              (sumBlock qs.length) p (CRT.crtMul qs p) (ρ p) ((Ys j).map Sel) r' n M₁
              (M₁ * M₁ + 1) e D _ hb1
              (by
                have := (hlen j).1
                rw [List.length_map]
                omega) hr' (by omega) (hpM p (hmem p hp)) (by omega) hD
              (fun r hr => bdd_mono (hρ₁ p (hmem p hp) r hr)
                ((Nat.le_mul_self M₁).trans (Nat.le_succ _)) le_rfl) (hXs j) hst
            have hU' := hU (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}))
              (usumB (sumBlock qs.length) ((Ys j).map Sel)) ((Ys j).length * (qs.prod - 1) + 1)
              (CRT.crtMul qs p r') n K (e + 12) D _ hn hcs.1 hcs.2.1 (by omega) (by omega)
              (hSL (Ys j) (hYmem j) (hYlen j))
              ((hline j j le_rfl).mono_hyps (Set.subset_insert _ _))
            have hmono := ((hMo (uadd (usumB (sumBlock qs.length) ((Ys j).map Sel))
              (BitSeq.ofNat (CRT.crtMul qs p r')))
              ((Ys j).length * (qs.prod - 1) + 1 + CRT.crtMul qs p r')
              ((Ys j).length * (qs.prod - 1) + 1 + (qs.prod - 1)) n (uaddSize n K) (e + 12 + 7)
              (by omega) hcs.2.2.1 bU).of_le (d' := D) (by omega) le_rfl).apply_nil
                (hyps := insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i})) rfl
            have h6 := hU'.right.tail.head.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
              (Δ₂ := [_]) hmono.head
            have hcg := RealizesEach.ult_congr hA'
              (RealizesEach.eqSeqs_refl
                (hC ((Ys j).length * (qs.prod - 1) + 1 + (qs.prod - 1))).lift_uadd).mono_depth
              (hSL (p :: Ys j) hpj hjq).lift_uadd bU (hC _).lift_uadd (hC _).lift_uadd
              (by omega)
            RealizesEach.single (h6.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [_])
              hcg.iff_mpr)
      have hstep : ∀ j < L.length,
          RealizesEach _ (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}) D _ (Inv (j + 1)) := fun j hj => by
        obtain ⟨heq, hp⟩ := reconSuffix_succ (Ys := Ys) rfl hj
        exact (hstep' j ((Ys (j + 1)).headD default) hj hp).of_eq (by
          change _ = [[] ⟹ [ult (usumB (sumBlock qs.length) ((Ys (j + 1)).map Sel))
            (BitSeq.ofNat ((Ys (j + 1)).length * (qs.prod - 1) + 1)) n]]
          conv_rhs => rw [heq, List.length_cons, Nat.add_one_mul, Nat.add_right_comm])
      /-- Assembly: the conclusion is the last invariant. -/
      have hQ' : RealizesEach _ (hyps ∪ {S | ∃ j ≤ L.length, S ∈ Inv j}) D _
          [[] ⟹ [ult (usumB (sumBlock qs.length) (L.map Sel))
            (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]] :=
        (RealizesEach.single (hline L.length L.length le_rfl)).of_eq (by
          rw [hYm])
      have fin := (RealizesEach.of_invariant Inv L.length (ℓ := 1) (fun j _ => le_rfl) h0 hstep
        hQ').head
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show L.length ≤ M₁ by omega)) _) _)
      subst hK
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `selSum_ult.pack`. -/
def selSum_ult.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (ρ : ℕ → ℕ → Formula V) (L : List ℕ) (n : ℕ) (hs : List (Sequent V))
    (π₁ : ℕ → List (Derivation V)) : Derivation V :=
  (selSum_ult.pack τ κ).1 V qs ρ L n hs π₁

/-- `selSum_ult_derives` with the generator named (hypotheses given by a list). -/
@[blueprint "uni:selsum-ult-realized"
  (statement := /-- The statement `selSum\_ult\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and of the list of the
    hypotheses and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem selSum_ult_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} {hs : List (Sequent V)}
      [DecidableEq V] (hyps : Set (Sequent V)) [ListHyps hyps hs] (qs : List ℕ)
      (ρ : ℕ → ℕ → Formula V) (L : List ℕ) (n N M e D s : ℕ),
      0 < qs.prod → (∀ p ∈ qs, 0 < p) → (∀ p ∈ L, p ∈ qs) → L.length ≤ qs.length → 2 ≤ n →
      L.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → n ≤ N → 2 ^ sumBlock qs.length ≤ N →
      (∀ p ∈ qs, p ≤ N) → e + 39 ≤ D →
      (∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M ∧ (ρ p r).depth ≤ e) →
      (∀ p ∈ qs, RealizesEach (π₁ p) hyps D s (oneHotSeqs (ρ p) p)) →
        Realizes (selSum_ult.gen τ κ V qs ρ L n hs π₁) hyps D (c * ((N + 1) * (M + s + 1)) ^ c)
          ([] ⟹
            [ult (usumB (sumBlock qs.length) (L.map fun p => selSeq p (CRT.crtMul qs p) (ρ p)))
              (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) :=
  (selSum_ult.pack τ κ).2 hτ hκ

/-- The statement of the library, `selSum_ult_derives`, from the pack, for a set of hypotheses
given by a list. -/
theorem selSum_ult' : ∃ c : ℕ, ∀ {V : Type u} (hs : List (Sequent V)) (qs : List ℕ)
    (ρ : ℕ → ℕ → Formula V) (L : List ℕ) (n N M e D s : ℕ), 0 < qs.prod → (∀ p ∈ qs, 0 < p) →
    (∀ p ∈ L, p ∈ qs) → L.length ≤ qs.length → 2 ≤ n →
    L.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → n ≤ N → 2 ^ sumBlock qs.length ≤ N →
    (∀ p ∈ qs, p ≤ N) → e + 39 ≤ D →
    (∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M ∧ (ρ p r).depth ≤ e) →
    (∀ p ∈ qs, DerivesEach {H | H ∈ hs} D s (oneHotSeqs (ρ p) p)) →
    Derives {H | H ∈ hs} D (c * ((N + 1) * (M + s + 1)) ^ c)
      ([] ⟹ [ult (usumB (sumBlock qs.length)
        (L.map fun p => selSeq p (CRT.crtMul qs p) (ρ p)))
        (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := selSum_ult_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V hs qs ρ L n N M e D s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  choose! π₁' h12' using fun u1 u2 => (h12 u1 u2).exists_realizesEach
  exact (hc _ qs ρ L n N M e D s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12').derives

/-- `_root_.TC0SubExp.PTK.DerivesEach.reconRangeMap` (`ArithImpl/ProdLawsRecon.lean`) with the
derivations named: the realizers of the members, in the order of the range (`realizesEach_map`). -/
def _root_.TC0SubExp.PTK.reconRangeMap_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → (ℕ → Sequent V) → (ℕ → Derivation V) →
         List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s k : ℕ} {f : ℕ → Sequent V}
        {π₁ : ℕ → Derivation V} [DecidableEq V], (∀ r < k, Realizes (π₁ r) hyps d s (f r)) →
          RealizesEach (ρ V k f π₁) hyps d s ((List.range k).map f)} :=
  ⟨fun _ _ k _ π₁ => (List.range k).map π₁, fun h =>
    realizesEach_map _ fun r hr => h r (List.mem_range.1 hr)⟩

/-- The generator of `_root_.TC0SubExp.PTK.reconRangeMap_each.pack`. -/
def _root_.TC0SubExp.PTK.reconRangeMap_each.gen (V : Type u) [DecidableEq V] (k : ℕ)
    (f : ℕ → Sequent V) (π₁ : ℕ → Derivation V) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.reconRangeMap_each.pack).1 V k f π₁

/-- `_root_.TC0SubExp.PTK.DerivesEach.reconRangeMap` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-reconrangemap-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.reconRangeMap` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.reconRangeMap :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s k : ℕ} {f : ℕ → Sequent V}
      {π₁ : ℕ → Derivation V} [DecidableEq V], (∀ r < k, Realizes (π₁ r) hyps d s (f r)) →
        RealizesEach (_root_.TC0SubExp.PTK.reconRangeMap_each.gen V k f π₁) hyps d s
          ((List.range k).map f) :=
  (_root_.TC0SubExp.PTK.reconRangeMap_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.reconRangeMap`, from the
pack. -/
theorem _root_.TC0SubExp.PTK.reconRangeMap_each' :
    type_of% @TC0SubExp.PTK.DerivesEach.reconRangeMap.{u} := by
  classical
  intro V hyps d s k f h
  choose! π₁' h' using fun u1 u2 => (h u1 u2).exists_realizes
  exact ((_root_.TC0SubExp.PTK.RealizesEach.reconRangeMap) h').derivesEach

/-- `reconResAddConst_derives` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack
with a constant in front. The generator takes the number `X` as well (the line of additivity is an
instance of an abstract law at the residues of `X`). -/
def reconResAddConst.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → BitSeq V → Formula V → ℕ → ℕ → ℕ →
         List (Derivation V) → Derivation V → Derivation V → Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} {π₂ π₃ : Derivation V} [DecidableEq V]
        (hyps : Set (Sequent V)) (q : ℕ) (X X' : BitSeq V) (P : Formula V)
        (a w n N M e D s₁ s₂ s₃ : ℕ),
        1 ≤ q → a < q → n ≤ N → q ≤ N → 1 ≤ e → e + 20 ≤ D → BitSeq.Bounded X n M e →
        BitSeq.Bounded X' n M e → P.size ≤ M ∧ P.depth ≤ e + 18 →
        RealizesEach π₁ hyps D s₁ (BitSeq.eqSeqs X' (uadd X (BitSeq.ofNat w)) n) →
        Realizes π₂ hyps D s₂ ([carry X (BitSeq.ofNat w) n] ⟹ []) →
        Realizes π₃ hyps D s₃ ([P] ⟹ [resIs q X n a]) →
          Realizes (ρ V q X X' P a w n π₁ π₂ π₃) hyps D (c * ((N + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
            ([P] ⟹ [resIs q X' n ((a + w % 2 ^ n % q) % q)])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hAdd⟩ := resAddLaw_realized hτ hκ
    obtain ⟨c₂, hOf⟩ := resOfNatLaw_realized.{u}
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ _ hyps q X X' P a w n N M e
      D s₁ s₂ s₃ hq ha hnN hqN he hD hX hX' hP h₁ h₂ h₃ => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=M+s_1+s_2+s_3+N$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + s₃ + N := ⟨_, rfl⟩
      refine Realizes.mono_bounds ?core le_rfl (hc n N (M + s₁ + s₂ + s₃) M₁ hnN hM₁.le)
      have hX₁ : BitSeq.Bounded X n (M₁ + 1) e := hX.mono_bdd
      have hX₁' : BitSeq.Bounded X' n (M₁ + 1) e := hX'.mono_bdd
      have hW : BitSeq.Bounded (BitSeq.ofNat w : BitSeq V) n (M₁ + 1) e :=
        (bounded_ofNat w n).mono_bdd
      have hU := bounded_uadd_common hX₁ hW
      have hbq : w % 2 ^ n % q < q := Nat.mod_lt _ (by omega)
      have hrq : (a + w % 2 ^ n % q) % q < q := Nat.mod_lt _ (by omega)
      /-- Additivity of the residues (one line), the residue of the constant, congruence. -/
      have hadd : Realizes _ hyps D _
          ([resIs q X n a, resIs q (BitSeq.ofNat w) n (w % 2 ^ n % q)] ⟹
          [carry X (BitSeq.ofNat w) n,
            resIs q (uadd X (BitSeq.ofNat w)) n ((a + w % 2 ^ n % q) % q)]) :=
        (((hAdd q X (BitSeq.ofNat w) n (M₁ + 1) e hq hX₁ hW).of_le (d' := D) (by omega)
          (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply_nil rfl).realizes_lookup
          (List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, List.mem_flatMap.2
            ⟨w % 2 ^ n % q, List.mem_range.2 hbq, List.mem_cons_self⟩⟩)
      have hof : Realizes _ hyps D _
          ([] ⟹ [resIs q (BitSeq.ofNat w : BitSeq V) n (w % 2 ^ n % q)]) :=
        (((hOf V q w n hq).of_le (d' := D) (by omega) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (show n + q + 1 ≤ n + M₁ + 1 by omega) _))).apply_nil rfl).head
      have hcg := RealizesEach.resIs_congr (hyps := hyps) (q := q) (m := M₁) (by omega)
        ((a + w % 2 ^ n % q) % q) (h₁.mono_bounds le_rfl (by omega : s₁ ≤ M₁)) hX₁'.lift_uadd hU
        (by omega) (by omega) (by omega : e + 7 + 4 ≤ D)
      have atoms := reconResAddConst_atoms (P := P) hq (by omega : q ≤ M₁) (by omega : n ≤ M₁) he
        hX₁ hX₁' (bdd_mono hP) a w (w % 2 ^ n % q) ((a + w % 2 ^ n % q) % q)
      have fin := (Law.realizes_step_of_abstract (hτ _) _ reconResLineLaw_valid (k := 2)
        (by decide) _
        (reconResLineLaw_subst P (resIs q X n a) (resIs q (BitSeq.ofNat w) n (w % 2 ^ n % q))
          (carry X (BitSeq.ofNat w) n)
          (resIs q (uadd X (BitSeq.ofNat w)) n ((a + w % 2 ^ n % q) % q))
          (resIs q X' n ((a + w % 2 ^ n % q) % q))) atoms (by omega)
        (RealizesEach.cons (h₃.mono_bounds le_rfl (by omega : s₃ ≤ M₁)) (RealizesEach.cons hof
          (RealizesEach.cons (h₂.mono_bounds le_rfl (by omega : s₂ ≤ M₁)) (RealizesEach.cons hadd
            (RealizesEach.single hcg.iff_mpr)))))).head
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconResAddConst.pack`. -/
def reconResAddConst.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (q : ℕ)
    (X X' : BitSeq V) (P : Formula V) (a w n : ℕ) (π₁ : List (Derivation V))
    (π₂ π₃ : Derivation V) : Derivation V :=
  (reconResAddConst.pack τ κ).1 V q X X' P a w n π₁ π₂ π₃

/-- `reconResAddConst_derives` with the generator named. -/
@[blueprint "uni:reconresaddconst-realized"
  (statement := /-- The statement `reconResAddConst\_derives` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconResAddConst_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} {π₂ π₃ : Derivation V} [DecidableEq V]
      (hyps : Set (Sequent V)) (q : ℕ) (X X' : BitSeq V) (P : Formula V)
      (a w n N M e D s₁ s₂ s₃ : ℕ),
      1 ≤ q → a < q → n ≤ N → q ≤ N → 1 ≤ e → e + 20 ≤ D → BitSeq.Bounded X n M e →
      BitSeq.Bounded X' n M e → P.size ≤ M ∧ P.depth ≤ e + 18 →
      RealizesEach π₁ hyps D s₁ (BitSeq.eqSeqs X' (uadd X (BitSeq.ofNat w)) n) →
      Realizes π₂ hyps D s₂ ([carry X (BitSeq.ofNat w) n] ⟹ []) →
      Realizes π₃ hyps D s₃ ([P] ⟹ [resIs q X n a]) →
        Realizes (reconResAddConst.gen τ κ V q X X' P a w n π₁ π₂ π₃) hyps D
          (c * ((N + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
          ([P] ⟹ [resIs q X' n ((a + w % 2 ^ n % q) % q)]) :=
  (reconResAddConst.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconResAddConst_derives`, from the pack. -/
theorem reconResAddConst' : type_of% @TC0SubExp.ArithImpl.reconResAddConst_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconResAddConst_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps q X X' P a w n N M e D s₁ s₂ s₃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨_, h10'⟩ := h10.exists_realizesEach
  obtain ⟨_, h11'⟩ := h11.exists_realizes
  obtain ⟨_, h12'⟩ := h12.exists_realizes
  exact (hc hyps q X X' P a w n N M e D s₁ s₂ s₃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10' h11' h12').derives

/-- `reconSum_res_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack
with a constant in front. The step of the unrolled induction is a flat case distinction, so the
set of hypotheses is given by a list (`ListHyps hyps hs`, an argument `hs` of the generator). -/
def reconSum_res.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ' : (V : Type u) → [DecidableEq V] → List ℕ → (ℕ → ℕ → Formula V) → ℕ → ℕ →
         List (Sequent V) → (ℕ → List (Derivation V)) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} {hs : List (Sequent V)}
        [DecidableEq V] (hyps : Set (Sequent V)) [ListHyps hyps hs] (qs : List ℕ)
        (ρ : ℕ → ℕ → Formula V) (q n N M e D s : ℕ),
        CRT.IsBasis qs → q ∈ qs → 2 ≤ n → qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → n ≤ N →
        2 ^ sumBlock qs.length ≤ N → (∀ p ∈ qs, p ≤ N) → e + 39 ≤ D →
        (∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M ∧ (ρ p r).depth ≤ e) →
        (∀ p ∈ qs, RealizesEach (π₁ p) hyps D s (oneHotSeqs (ρ p) p)) →
          RealizesEach (ρ' V qs ρ q n hs π₁) hyps D (c * ((N + 1) * (M + s + 1)) ^ c)
            ((List.range q).map fun r => [ρ q r] ⟹ [resIs q (reconSum qs ρ) n r])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hA⟩ := selSum_cons_realizesEach hτ hκ
    obtain ⟨c₂, hB⟩ := selSum_ult_realizes hτ hκ
    obtain ⟨c₃, hU⟩ := reconUltConst_uadd_realizesEach hτ hκ
    obtain ⟨c₄, hR⟩ := reconResAddConst_realizes hτ hκ
    obtain ⟨c₅, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨c₆, hOf⟩ := resOfNatLaw_realized.{u}
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} π₁ _ _ hyps _ qs ρ q n N M e D s
      hqs hq hn hcst hnN hbN hpN hD hρ hone => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+s+N$. Notation: $b$ the
      block length, $L_j$ the list of the last $j$ primes (`reconSuffix`), $A_j$ the sum of
      their selected constants ($(n,K,e+12)$-bounded), $g_j(r)=r$ if $q\in L_j$ and $0$
      otherwise. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s + N := ⟨_, rfl⟩
      refine RealizesEach.mono_bounds ?core le_rfl (hc n N (M + s) M₁ hnN hM₁.le)
      have hQ := hqs.prod_pos
      have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
      have hq0 := hpos q hq
      have hb1 : 1 ≤ sumBlock qs.length := one_le_sumBlock _
      have hbt : qs.length ≤ 2 ^ sumBlock qs.length := le_two_pow_sumBlock _
      let Ys : ℕ → List ℕ := reconSuffix qs
      obtain ⟨hY0, hYm, hYs, hsub, hlen⟩ := reconSuffix_spec qs (Ys := Ys) rfl
      have hYnd := reconSuffix_chain_nodup hqs.nodup hYm hYs
      have hρ₁ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e := fun p hp r hr =>
        bdd_mono (hρ p hp r hr)
      have hone₁ : ∀ p ∈ qs, RealizesEach (π₁ p) hyps D M₁ (oneHotSeqs (ρ p) p) := fun p hp =>
        (hone p hp).mono_bounds le_rfl (by omega)
      have hpM : ∀ p ∈ qs, p ≤ M₁ := fun p hp => (hpN p hp).trans (by omega)
      have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) *
          n ^ 2 + 1 := ⟨_, rfl⟩
      let Sel : ℕ → BitSeq V := fun p => selSeq p (CRT.crtMul qs p) (ρ p)
      have hSL : ∀ Ls : List ℕ, (∀ p ∈ Ls, p ∈ qs) → Ls.length ≤ qs.length →
          BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel)) n K (e + 12) :=
        fun Ls h1 h2 => (bounded_selSum hρ₁ h1 hpM (by omega) (by omega)).mono_bdd
      have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 12) := fun c =>
        (bounded_ofNat c n).mono_bdd
      have hYmem : ∀ j, ∀ p ∈ Ys j, p ∈ qs := hsub
      have hYlen : ∀ j, (Ys j).length ≤ qs.length := fun j => (hlen j).2
      have hXs : ∀ j, ∀ Y ∈ (Ys j).map Sel,
          BitSeq.Bounded Y (n + 2 * sumBlock qs.length) (M₁ * M₁ + 1) (e + 1) :=
        fun j Y hY => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hY
          exact fun i _ => reconSel_bdd (hρ₁ p (hYmem j p hp)) (hpM p (hYmem j p hp)) _ i
      have hg : ∀ (Ls : List ℕ) (r : ℕ), r < q → (if q ∈ Ls then r else 0) < q :=
        fun Ls r hr => by split_ifs <;> omega
      have hres : ∀ (Ls : List ℕ), (∀ p ∈ Ls, p ∈ qs) → Ls.length ≤ qs.length → ∀ a,
          (resIs q (usumB (sumBlock qs.length) (Ls.map Sel)) n a).size ≤ indResIsSize M₁ K ∧
          (resIs q (usumB (sumBlock qs.length) (Ls.map Sel)) n a).depth ≤ e + 12 + 4 :=
        fun Ls h1 h2 a => size_depth_resIs_le hq0 (hSL Ls h1 h2) (by omega) (hpM q hq) a
      /-- The invariant at $j\le t$: the sequents $\rho^{(q)}_r\Rightarrow([A_j]^n_q=g_j(r))$,
      $r<q$. -/
      let Inv : ℕ → List (Sequent V) := fun j => (List.range q).map fun r =>
        [ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ((Ys j).map Sel)) n
          (if q ∈ Ys j then r else 0)]
      have hline : ∀ j i, j ≤ i → ∀ r < q, Realizes _ (hyps ∪ {S | ∃ j ≤ i, S ∈ Inv j}) D
          (M₁ + indResIsSize M₁ K + 1)
          ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ((Ys j).map Sel)) n
            (if q ∈ Ys j then r else 0)]) := fun j i hji r hr =>
        Realizes.hyp_le (Or.inr ⟨j, hji, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩)
          (by
            have h1 := (hres (Ys j) (hYmem j) (hYlen j) (if q ∈ Ys j then r else 0)).2
            have h2 := (hρ₁ q hq r hr).2
            seq_arith)
          (by
            have h1 := (hres (Ys j) (hYmem j) (hYlen j) (if q ∈ Ys j then r else 0)).1
            have h2 := (hρ₁ q hq r hr).1
            seq_arith)
      /-- Base: the empty sum is zero, and its residue is $0$ (congruence with the constant
      $\underline0$). -/
      have hS0 : BitSeq.Bounded (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n K
          (e + 12) :=
        hSL [] (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
      have hz : RealizesEach _ hyps D _
          (BitSeq.zeroSeqs (usumB (sumBlock qs.length) ([] : List (BitSeq V))) 0 n) :=
        ((hNil V (sumBlock qs.length) n).apply_nil rfl).mono_depth
      have heq0 : RealizesEach _ hyps D _ (BitSeq.eqSeqs
          (usumB (sumBlock qs.length) ([] : List (BitSeq V))) (BitSeq.ofNat 0) n) :=
        RealizesEach.eqSeqs fun i hi => RealizesEach.iffSeqs_of_false (M := K)
          (hz.zeroSeqs_bit (Nat.zero_le i) hi)
          (Realizes.bot_nil.mono_depth.zero_congr
            (ofNat_eq_bot (by norm_num : 0 < 2 ^ 0) (Nat.zero_le i)).symm)
          (bdd_mono (hS0 i hi)) (bdd_mono (hC 0 i hi))
      have hof0 : Realizes _ hyps D _ ([] ⟹ [resIs q (BitSeq.ofNat 0 : BitSeq V) n 0]) :=
        (((hOf V q 0 n hq0).of_le (d' := D) (by omega) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (show n + q + 1 ≤ n + M₁ + 1 by have := hpM q hq; omega)
            _))).apply_nil rfl).head.of_eq (by rw [Nat.zero_mod, Nat.zero_mod])
      have h00 : Realizes _ hyps D _
          ([] ⟹ [resIs q (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n 0]) :=
        hof0.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [_])
          (RealizesEach.resIs_congr (m := M₁) hq0 0 heq0 hS0 (hC 0) (by omega) (hpM q hq)
            (by omega)).iff_mpr
      have e0 : ∀ r, ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ((Ys 0).map Sel)) n
          (if q ∈ Ys 0 then r else 0)]) =
          ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n 0]) :=
        fun r => by rw [hY0, ite_eq_right List.not_mem_nil, List.map_nil]
      have hres0 : (resIs q (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n 0).size ≤
          indResIsSize M₁ K ∧
          (resIs q (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n 0).depth ≤
            e + 12 + 4 :=
        hres [] (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _) 0
      have h0 : RealizesEach _ hyps D _ (Inv 0) :=
        RealizesEach.reconRangeMap fun r hr => (h00.weaken_le (L := M₁ + indResIsSize M₁ K + 1)
          (List.nil_subset _) (List.Subset.refl _)
          (by
            have h1 := hres0.2
            have h2 := (hρ₁ q hq r hr).2
            seq_arith)
          (by
            have h1 := hres0.1
            have h2 := (hρ₁ q hq r hr).1
            seq_arith)).of_eq (e0 r).symm
      /-- Step ($j<t$, $L_{j+1}=(p,L_j)$): flat case distinction over the family of $p$. In
      the case $r'$ the new summand is the constant $w=w_p(r')$: $A_{j+1}\equiv_nA_j+\underline
      w$ without carry (the magnitude of $A_j$), and each line is the residue of a number plus
      a constant, or its antecedent is refuted ($p=q$, $r\ne r'$). -/
      have hstep' : ∀ j p, j < qs.length → p ∈ qs → p ∉ Ys j →
          RealizesEach _ (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}) D _
            ((List.range q).map fun r => [ρ q r] ⟹
              [resIs q (usumB (sumBlock qs.length) ((p :: Ys j).map Sel)) n
                (if q ∈ p :: Ys j then r else 0)]) := fun j p hj hp hnd =>
        RealizesEach.by_cases_oneHot_decSeq (ρ p) ((hone₁ p hp).mono_hyps Set.subset_union_left)
          (fun r hr => (hρ₁ p hp r hr).1) (hpos p hp) (hpM p hp) fun r' hr' hst =>
            have hw : CRT.crtMul qs p r' ≤ qs.prod - 1 := by
              have := CRT.crtMul_lt hQ p r'
              omega
            have hcs := selSum_ult_consts (len := (Ys j).length) (ℓ := qs.length)
              (Q₁ := qs.prod - 1) (w := CRT.crtMul qs p r') (n := n)
              (by have := (hlen j).1; omega) hcst hw hn
            have hjq : (p :: Ys j).length ≤ qs.length := by
              have := (hlen j).1
              simp only [List.length_cons]
              omega
            have hpj : ∀ x ∈ p :: Ys j, x ∈ qs := fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hp
              · exact hYmem j x hx
            have hA' := hA (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}))
              (sumBlock qs.length) p (CRT.crtMul qs p) (ρ p) ((Ys j).map Sel) r' n M₁
              (M₁ * M₁ + 1) e D _ hb1
              (by
                have := (hlen j).1
                rw [List.length_map]
                omega) hr' (by omega) (hpM p hp) (by omega) hD
              (fun r hr => bdd_mono (hρ₁ p hp r hr)
                ((Nat.le_mul_self M₁).trans (Nat.le_succ _)) le_rfl) (hXs j) hst
            have hB' := hB (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i})) qs ρ
              (Ys j) n M₁ M₁ e D M₁ hQ hpos (hYmem j) (hYlen j) hn (by omega) (by omega)
              (by omega) hpM hD hρ₁
              (fun p' hp' => (hone₁ p' hp').mono_hyps
                (Set.subset_union_left.trans (Set.subset_insert _ _)))
            have hU' := hU (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}))
              (usumB (sumBlock qs.length) ((Ys j).map Sel)) ((Ys j).length * (qs.prod - 1) + 1)
              (CRT.crtMul qs p r') n K (e + 12) D _ hn hcs.1 hcs.2.1 (by omega) (by omega)
              (hSL (Ys j) (hYmem j) (hYlen j)) hB'
            RealizesEach.reconRangeMap fun r hr =>
              Realizes.count_dichotomy (p = q ∧ r ≠ r')
                (fun hc => (((hst r (hc.1 ▸ hr)).of_decSeq_neg hc.2).weaken_le
                  (Γ' := [ρ p r]) (Δ' := [resIs q (usumB (sumBlock qs.length)
                    ((p :: Ys j).map Sel)) n (if q ∈ p :: Ys j then r else 0)])
                  (L := M₁ + indResIsSize M₁ K + 1) (List.Subset.refl _) (List.nil_subset _)
                  (by
                    have h1 := (hres (p :: Ys j) hpj hjq (if q ∈ p :: Ys j then r else 0)).2
                    have h2 := (hρ₁ p hp r (hc.1 ▸ hr)).2
                    seq_arith)
                  (by
                    have h1 := (hres (p :: Ys j) hpj hjq (if q ∈ p :: Ys j then r else 0)).1
                    have h2 := (hρ₁ p hp r (hc.1 ▸ hr)).1
                    seq_arith)).of_eq (by rw [show ρ p r = ρ q r by rw [hc.1]]))
                (fun hc => (hR (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i})) q
                  (usumB (sumBlock qs.length) ((Ys j).map Sel))
                  (usumB (sumBlock qs.length) ((p :: Ys j).map Sel)) (ρ q r)
                  (if q ∈ Ys j then r else 0) (CRT.crtMul qs p r') n M₁ (K + M₁) (e + 12) D _ _ _
                  hq0 (hg (Ys j) r hr) (by omega) (hpM q hq) (by omega) (by omega)
                  (hSL (Ys j) (hYmem j) (hYlen j)).mono_bdd (hSL (p :: Ys j) hpj hjq).mono_bdd
                  (bdd_mono (hρ₁ q hq r hr)) hA' hU'.right.head
                  ((hline j j le_rfl r hr).mono_hyps (Set.subset_insert _ _))).of_eq (by
                    rw [reconRes_index hqs hp hq hnd hr hr' (by omega) hc]))
      have hstep : ∀ j < qs.length,
          RealizesEach _ (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}) D _ (Inv (j + 1)) := fun j hj => by
        obtain ⟨heq, hp⟩ := reconSuffix_succ (Ys := Ys) rfl hj
        have hnd : (Ys (j + 1)).headD default ∉ Ys j := by
          have := hYnd (j + 1) hj
          rw [heq] at this
          exact (List.nodup_cons.1 this).1
        exact (hstep' j ((Ys (j + 1)).headD default) hj hp hnd).of_eq (by
          change _ = (List.range q).map fun r => [ρ q r] ⟹
            [resIs q (usumB (sumBlock qs.length) ((Ys (j + 1)).map Sel)) n
              (if q ∈ Ys (j + 1) then r else 0)]
          conv_rhs => rw [heq])
      /-- Assembly: at $j=t$ the list is the basis, which contains $q$. -/
      have eT : ∀ r, ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ((Ys qs.length).map Sel))
          n (if q ∈ Ys qs.length then r else 0)]) =
          ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) (qs.map Sel)) n r]) :=
        fun r => by rw [hYm, ite_eq_left hq]
      have hQ' : RealizesEach _ (hyps ∪ {S | ∃ j ≤ qs.length, S ∈ Inv j}) D _
          ((List.range q).map fun r =>
            [ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) (qs.map Sel)) n r]) :=
        RealizesEach.reconRangeMap fun r hr =>
          (hline qs.length qs.length le_rfl r hr).of_eq (eT r)
      have fin := RealizesEach.of_invariant Inv qs.length (ℓ := M₁)
        (fun j _ => by
          change ((List.range q).map _).length ≤ M₁
          rw [List.length_map, List.length_range]
          exact hpM q hq) h0 hstep hQ'
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show qs.length ≤ M₁ by
          have := Nat.two_pow_pos (sumBlock qs.length)
          omega)) _) _)
      subst hK
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `reconSum_res.pack`. -/
def reconSum_res.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (ρ : ℕ → ℕ → Formula V) (q n : ℕ) (hs : List (Sequent V)) (π₁ : ℕ → List (Derivation V)) :
    List (Derivation V) :=
  (reconSum_res.pack τ κ).1 V qs ρ q n hs π₁

/-- `reconSum_res_derivesEach` with the generator named (hypotheses given by a list). -/
@[blueprint "uni:reconsum-res-realized"
  (statement := /-- The statement `reconSum\_res\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and of the list of
    the hypotheses and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem reconSum_res_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} {hs : List (Sequent V)}
      [DecidableEq V] (hyps : Set (Sequent V)) [ListHyps hyps hs] (qs : List ℕ)
      (ρ : ℕ → ℕ → Formula V) (q n N M e D s : ℕ),
      CRT.IsBasis qs → q ∈ qs → 2 ≤ n → qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → n ≤ N →
      2 ^ sumBlock qs.length ≤ N → (∀ p ∈ qs, p ≤ N) → e + 39 ≤ D →
      (∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M ∧ (ρ p r).depth ≤ e) →
      (∀ p ∈ qs, RealizesEach (π₁ p) hyps D s (oneHotSeqs (ρ p) p)) →
        RealizesEach (reconSum_res.gen τ κ V qs ρ q n hs π₁) hyps D
          (c * ((N + 1) * (M + s + 1)) ^ c)
          ((List.range q).map fun r => [ρ q r] ⟹ [resIs q (reconSum qs ρ) n r]) :=
  (reconSum_res.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconSum_res_derivesEach`, from the pack, for a set of
hypotheses given by a list. -/
theorem reconSum_res' : ∃ c : ℕ, ∀ {V : Type u} (hs : List (Sequent V))
    (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (q n N M e D s : ℕ), CRT.IsBasis qs → q ∈ qs →
    2 ≤ n → qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → n ≤ N →
    2 ^ sumBlock qs.length ≤ N → (∀ p ∈ qs, p ≤ N) → e + 39 ≤ D →
    (∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M ∧ (ρ p r).depth ≤ e) →
    (∀ p ∈ qs, DerivesEach {H | H ∈ hs} D s (oneHotSeqs (ρ p) p)) →
    DerivesEach {H | H ∈ hs} D (c * ((N + 1) * (M + s + 1)) ^ c)
      ((List.range q).map fun r => [ρ q r] ⟹ [resIs q (reconSum qs ρ) n r]) := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconSum_res_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hs qs ρ q n N M e D s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  choose! π₁' h10' using fun u1 u2 => (h10 u1 u2).exists_realizesEach
  exact (hc _ qs ρ q n N M e D s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10').derivesEach

/-- `reconUmodC_res_imp_derives` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack
with a constant in front. The proof is a flat case distinction over the rank, so the set of
hypotheses is given by a list (`ListHyps hyps hs`, an argument `hs` of the generator). -/
def reconUmodC_res_imp.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → BitSeq V → ℕ → List (Sequent V) →
         Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {hs : List (Sequent V)} [DecidableEq V] (hyps : Set (Sequent V))
        [ListHyps hyps hs] (Q q n : ℕ) (R : BitSeq V) (a N M e D : ℕ),
        1 ≤ Q → 1 ≤ q → q ∣ Q → a < q → n ≤ N → q ≤ N → 2 ^ n / Q ≤ N → 1 ≤ e → e + 28 ≤ D →
        BitSeq.Bounded R n M e →
          Realizes (ρ V Q q n R a hs) hyps D (c * ((N + 1) * (M + 1)) ^ c)
            ([resIs q (umodC Q n R) n a] ⟹ [resIs q R n a])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hRk⟩ := rankOneHotLaw_realized hτ
    obtain ⟨c₂, hCase⟩ := umodCaseLaw_realized hτ
    obtain ⟨c₃, hSa⟩ := usubAddLaw_realized hτ hκ
    obtain ⟨c₄, hR⟩ := reconResAddConst_realizes hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps _ Q q n R a N M e D hQ
      hq hqQ ha hnN hqN hKN he hD hR₀ => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=M+N$. Notation: $F=[R]^n_Q$,
      $F'=R-\underline{iQ}$ in the rank $i$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + N := ⟨_, rfl⟩
      refine Realizes.mono_bounds ?core le_rfl (hc n N M M₁ hnN hM₁.le)
      obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 2 ^ n / Q := ⟨_, rfl⟩
      rw [← hK₀] at hKN
      have hR₁ : BitSeq.Bounded R n (M₁ + 1) e := hR₀.mono_bdd
      have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M₁ + 1) e := fun c =>
        (bounded_ofNat c n).mono_bdd
      obtain ⟨Mc, hMc⟩ : ∃ Mc, Mc = 12 * (M₁ + 1 + 1) * n ^ 2 + indUmodCSize M₁ (M₁ + 1) + M₁ + 1 :=
        ⟨_, rfl⟩
      have bF : BitSeq.Bounded (umodC Q n R) n Mc (e + 10) := fun j _ =>
        bdd_mono (size_depth_umodC_le (m := M₁) hR₁ (by omega) he (by omega)
          (by rw [← hK₀]; omega) j)
      have bF' : ∀ c, BitSeq.Bounded (usub R (BitSeq.ofNat c)) n Mc (e + 8) := fun c =>
        (bounded_usub hR₁ (hC c)).mono_bdd
      have bR : BitSeq.Bounded R n Mc (e + 8) := hR₁.mono_bdd
      have bP : (resIs q (umodC Q n R) n a).size ≤ indResIsSize M₁ Mc ∧
          (resIs q (umodC Q n R) n a).depth ≤ e + 10 + 4 :=
        size_depth_resIs_le (by omega) bF (by omega) (by omega) a
      have bRa : (resIs q R n a).size ≤ indResIsSize M₁ Mc ∧
          (resIs q R n a).depth ≤ e + 8 + 4 :=
        size_depth_resIs_le (by omega) bR (by omega) (by omega) a
      have bRank : ∀ i, (rankIs Q n R i).size ≤ 2 * (n ^ 2 * (2 * (M₁ + 1) + 3)) + 6 ∧
          (rankIs Q n R i).depth ≤ e + 7 := fun i =>
        ⟨size_rankIs_le (fun k hk => (hR₁ k hk).1) (by omega) Q i,
          depth_rankIs_le (fun k hk => (hR₁ k hk).2) he Q i⟩
      have bUlt : ∀ c, (ult R (BitSeq.ofNat c : BitSeq V) n).size ≤ carrySize n (M₁ + 1 + 1) ∧
          (ult R (BitSeq.ofNat c : BitSeq V) n).depth ≤ e + 4 := fun c =>
        size_depth_borrow_le hR₁ (hC c) (le_refl n)
      have bNG : ∀ c, (neg (geC R c n)).size ≤ n ^ 2 * (2 * (M₁ + 1) + 3) + 2 + 1 ∧
          (neg (geC R c n)).depth ≤ e + 5 + 1 := fun c =>
        ⟨by
          have := size_geC_le (fun k hk => (hR₁ k hk).1) (by omega) c
          rw [Formula.size_neg]
          omega, by
          have := depth_geC_le (fun k hk => (hR₁ k hk).2) he c
          rw [Formula.depth_neg]
          omega⟩
      obtain ⟨Mat, hMat⟩ : ∃ Mat, Mat = carrySize n (M₁ + 1 + 1) +
          (n ^ 2 * (2 * (M₁ + 1) + 3) + 2 + 1) + indResIsSize M₁ Mc := ⟨_, rfl⟩
      have hrank : RealizesEach _ hyps D _ (oneHotSeqs (rankIs Q n R) (2 ^ n / Q + 1)) :=
        ((hRk Q n R (M₁ + 1) e hQ hR₁).of_le (d' := D) (by omega)
          (polyBound_mono (n' := n + M₁) (by rw [← hK₀]; omega) le_rfl)).apply_nil rfl
      /-- Flat case distinction over the rank $i$ of $R$. -/
      have fin := (RealizesEach.by_cases_oneHot (rankIs Q n R) (m := M₁ + 1)
        (Ps := [[resIs q (umodC Q n R) n a] ⟹ [resIs q R n a]]) hrank
        (fun i _ =>
          have hcase : Realizes _ (insert ([] ⟹ [rankIs Q n R i]) hyps) D
              (2 * (n ^ 2 * (2 * (M₁ + 1) + 3)) + 6 + 1) ([] ⟹ [rankIs Q n R i]) :=
            Realizes.hyp_le (Set.mem_insert _ _) (by have := (bRank i).2; seq_arith)
              (by have := (bRank i).1; seq_arith)
          RealizesEach.count_dichotomy (i * Q < 2 ^ n)
            (fun hlt =>
              -- a rank below the horizon: the comparison with `i Q` is refuted, so the sum
              -- `F' + i Q ≡ₙ R` has no carry; the residue of `i Q` modulo `q` is `0`
              have eR : rankIs Q n R i = Formula.and [neg (ult R (BitSeq.ofNat (i * Q)) n),
                  neg (geC R ((i + 1) * Q) n)] := by rw [rankIs, reconGeC_cases.1 hlt]
              have hnb := (Law.realizes_step_of_abstract (hτ _) _ reconRankNoBorrowLaw_valid
                (k := 4) (by decide) _
                (reconRankNoBorrowLaw_subst (ult R (BitSeq.ofNat (i * Q)) n)
                  (neg (geC R ((i + 1) * Q) n)))
                (bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 6) (bUlt (i * Q))) <|
                  bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 6) (bNG ((i + 1) * Q)))
                    bdd_vecEmpty) (by omega : e + 6 + 4 ≤ D)
                ((RealizesEach.single hcase).of_eq (by rw [eR]; rfl))).head
              have hcs := ((hCase Q n R i (M₁ + 1) e hQ hR₁).of_le (d' := D) (by omega)
                (polyBound_mono (n' := n + M₁) (by rw [← hK₀]; omega) le_rfl)).apply (r := 1)
                  le_rfl le_rfl (RealizesEach.single hcase)
              have hsa := ((hSa R (BitSeq.ofNat (i * Q)) n (M₁ + 1) e hR₁ (hC _)).of_le
                (d' := D) (by omega) le_rfl).apply_nil
                  (hyps := insert ([] ⟹ [rankIs Q n R i]) hyps) rfl
              have hcarry := hsa.right.iff_mp.cut_append_le (Γ₁ := [_]) (Δ₁ := []) (Γ₂ := [])
                (Δ₂ := []) hnb
              have hPF := (RealizesEach.resIs_congr (m := M₁) (by omega) a hcs bF
                (bF' (i * Q)).mono_bdd (by omega) (by omega) (by omega)).iff_mp
              have hidx : (a + i * Q % 2 ^ n % q) % q = a := by
                rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hqQ i),
                  Nat.add_zero, Nat.mod_eq_of_lt ha]
              RealizesEach.single ((hR (insert ([] ⟹ [rankIs Q n R i]) hyps) q
                (usub R (BitSeq.ofNat (i * Q))) R (resIs q (umodC Q n R) n a) a (i * Q) n M₁
                (Mc + indResIsSize M₁ Mc) (e + 8) D _ _ _ hq ha (by omega) (by omega) (by omega)
                (by omega) (bF' (i * Q)).mono_bdd bR.mono_bdd (bdd_mono bP)
                hsa.left.eqSeqs_symm hcarry hPF).of_eq (by rw [hidx])))
            (fun hge =>
              -- a rank at the horizon: its lower comparison is the formula `⊥`
              have eR : rankIs Q n R i = Formula.and [Formula.bot,
                  neg (geC R ((i + 1) * Q) n)] := by rw [rankIs, reconGeC_cases.2 hge]
              Law.realizes_step_of_abstract (hτ _) _ reconRankBotLaw_valid (k := 4) (by decide) _
                (reconRankBotLaw_subst (neg (geC R ((i + 1) * Q) n))
                  (resIs q (umodC Q n R) n a) (resIs q R n a))
                (bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 14) (bNG ((i + 1) * Q))) <|
                  bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 14) bP) <|
                  bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 14) bRa) bdd_vecEmpty)
                (by omega : e + 14 + 4 ≤ D)
                ((RealizesEach.single hcase).of_eq (by rw [eR]; rfl))))
        (Nat.succ_pos _) (by rw [← hK₀]; omega) (fun r _ => (bRank r).1)).head
      subst hMat hMc
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconUmodC_res_imp.pack`. -/
def reconUmodC_res_imp.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (Q q n : ℕ) (R : BitSeq V) (a : ℕ) (hs : List (Sequent V)) : Derivation V :=
  (reconUmodC_res_imp.pack τ κ).1 V Q q n R a hs

/-- `reconUmodC_res_imp_derives` with the generator named (hypotheses given by a list). -/
@[blueprint "uni:reconumodc-res-imp-realized"
  (statement := /-- The statement `reconUmodC\_res\_imp\_derives` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and of
    the list of the hypotheses and not of its bounds, realizes it, relative to the generators that
    are its parameters. -/)]
theorem reconUmodC_res_imp_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {hs : List (Sequent V)} [DecidableEq V] (hyps : Set (Sequent V))
      [ListHyps hyps hs] (Q q n : ℕ) (R : BitSeq V) (a N M e D : ℕ),
      1 ≤ Q → 1 ≤ q → q ∣ Q → a < q → n ≤ N → q ≤ N → 2 ^ n / Q ≤ N → 1 ≤ e → e + 28 ≤ D →
      BitSeq.Bounded R n M e →
        Realizes (reconUmodC_res_imp.gen τ κ V Q q n R a hs) hyps D
          (c * ((N + 1) * (M + 1)) ^ c)
          ([resIs q (umodC Q n R) n a] ⟹ [resIs q R n a]) :=
  (reconUmodC_res_imp.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconUmodC_res_imp_derives`, from the pack, for a set of
hypotheses given by a list. -/
theorem reconUmodC_res_imp' : ∃ c : ℕ, ∀ {V : Type u} (hs : List (Sequent V)) (Q q n : ℕ)
    (R : BitSeq V) (a N M e D : ℕ), 1 ≤ Q → 1 ≤ q → q ∣ Q → a < q → n ≤ N → q ≤ N →
    2 ^ n / Q ≤ N → 1 ≤ e → e + 28 ≤ D → BitSeq.Bounded R n M e →
    Derives {H | H ∈ hs} D (c * ((N + 1) * (M + 1)) ^ c)
      ([resIs q (umodC Q n R) n a] ⟹ [resIs q R n a]) := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconUmodC_res_imp_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V hs Q q n R a N M e D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact (hc _ Q q n R a N M e D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).derives

/-- `reconResLaw_derivable` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack with
a constant in front. The proof of the library after renaming; a line of a realized list is taken
by `realizes_lookup`, and the horizon is put back into the generator at the end. -/
def reconResLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ' : (V : Type u) → [DecidableEq V] → List ℕ → (ℕ → ℕ → Formula V) → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (q M e : ℕ),
        CRT.IsBasis qs → q ∈ qs → (∀ q' ∈ qs, ∀ r < q', (ρ q' r).size ≤ M ∧ (ρ q' r).depth ≤ e) →
          (reconResLaw qs ρ q).Realized (ρ' V qs ρ q) (e + 46)
            (c * ((reconParam qs + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hA⟩ := reconSum_res_realizesEach hτ hκ
    obtain ⟨c₂, hB⟩ := reconUmodC_res_imp_realizes hτ hκ
    obtain ⟨c₃, hMo⟩ := modOneHotLaw_realized hτ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs ρ q M e hqs hq hρ => ?main⟩
    case main =>
      /-- The horizon $n=n_{\mathbf q}$ is named (it is put back into the generator at the
      end); all sizes are expressed in $n$ and $M_1=M+N_{\mathbf q}$. Notation: $R$ the
      reconstruction sum, $F=[R]^n_Q$ the reconstruction. The derivation has depth $e+40$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = reconBits qs := ⟨_, rfl⟩
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + reconParam qs := ⟨_, rfl⟩
      have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
      obtain ⟨hnN, hlenN, hmemN, hQN⟩ := reconParam_bounds hpos
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (hn.le.trans hnN) hM₁.le)
      have hn2 : 2 ≤ n := hn ▸ two_le_reconBits qs
      have hcst : qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) := hn ▸ reconBits_slack qs
      have hnM : n ≤ M₁ := (hn.le.trans hnN).trans (by omega)
      have hKN : 2 ^ n / qs.prod ≤ M₁ :=
        (hn ▸ hQN : 2 ^ n / qs.prod ≤ reconParam qs).trans (by omega)
      have hbN : 2 ^ sumBlock qs.length ≤ 2 * M₁ + 2 := (two_pow_sumBlock_le _).trans (by omega)
      have hpM : ∀ p ∈ qs, p ≤ M₁ := fun p hp => (hmemN p hp).trans (by omega)
      have hq0 := hpos q hq
      have hρ₁ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e := fun p hp r hr =>
        bdd_mono (hρ p hp r hr)
      have hRb : BitSeq.Bounded (reconSum qs ρ) n (indReconSumSize M₁ M₁) (e + 12) := by
        rw [hn]
        exact (size_depth_reconSeq_le hpos (by omega) hρ₁).1
      have hFb : ∀ j, (umodC qs.prod n (reconSum qs ρ) j).size ≤ indReconSeqSize M₁ M₁ ∧
          (umodC qs.prod n (reconSum qs ρ) j).depth ≤ e + 22 := by
        rw [hn]
        exact (size_depth_reconSeq_le hpos (by omega) hρ₁).2
      obtain ⟨Mx, hMx⟩ : ∃ Mx, Mx = M₁ + indResIsSize M₁ (indReconSeqSize M₁ M₁) +
          indResIsSize M₁ (indReconSumSize M₁ M₁) := ⟨_, rfl⟩
      have bπ : ∀ r < q, (resIs q (umodC qs.prod n (reconSum qs ρ)) n r).size ≤ Mx :=
        fun r _ => (size_depth_resIs_le (e := e + 22) hq0 (fun j _ => hFb j) hnM (hpM q hq)
          r).1.trans (by omega)
      have bR : ∀ r < q, (resIs q (reconSum qs ρ) n r).size ≤ Mx := fun r _ =>
        (size_depth_resIs_le hq0 hRb hnM (hpM q hq) r).1.trans (by omega)
      let H : Set (Sequent V) := {H | H ∈ (reconResLaw qs ρ q).hyps}
      have hone : ∀ p ∈ qs, RealizesEach _ H (e + 46) ((M₁ + 2) * M₁ + 1)
          (oneHotSeqs (ρ p) p) :=
        fun p hp => (RealizesEach.oneHotSeqs_of_hyps (hyps := H)
          (fun P hP => List.mem_flatMap.2 ⟨p, hp, hP⟩) (hρ₁ p hp) (hpM p hp)).mono_depth
      /-- (A) The residue of the reconstruction sum: $\rho^{(q)}_r\Rightarrow([R]^n_q=r)$. -/
      have lines := hA H qs ρ q n (2 * M₁ + 2) M₁ e (e + 46) _ hqs hq hn2 hcst (by omega) hbN
        (fun p hp => (hpM p hp).trans (by omega)) (by omega) hρ₁ hone
      have hlineA : ∀ r < q, Realizes _ H (e + 46) _
          ([ρ q r] ⟹ [resIs q (reconSum qs ρ) n r]) :=
        fun r hr => lines.realizes_lookup (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)
      /-- (B) From the reconstruction to the sum:
      $([F]^n_q=r)\Rightarrow([R]^n_q=r)$. -/
      have hlineB : ∀ r < q, Realizes _ H (e + 46) _
          ([resIs q (umodC qs.prod n (reconSum qs ρ)) n r] ⟹ [resIs q (reconSum qs ρ) n r]) :=
        fun r hr => hB H qs.prod q n (reconSum qs ρ) r M₁ (indReconSumSize M₁ M₁) (e + 12)
          (e + 46) hqs.prod_pos hq0 (List.dvd_prod hq) hr hnM (hpM q hq) hKN (by omega)
          (by omega) hRb
      /-- The residue indicators of $F$ and of $R$ are indicator families. -/
      have hlenF : ∀ X : BitSeq V, (modList q X n).length + q ≤ M₁ * M₁ + M₁ := fun X => by
        have h1 := length_modList_le hq0 X n
        have h2 : n * (q - 1) ≤ M₁ * M₁ :=
          Nat.mul_le_mul hnM ((Nat.sub_le q 1).trans (hpM q hq))
        have := hpM q hq
        omega
      have honeF : RealizesEach _ H (e + 46) _
          (oneHotSeqs (resIs q (umodC qs.prod n (reconSum qs ρ)) n) q) :=
        ((hMo q (modList q (umodC qs.prod n (reconSum qs ρ)) n) (indReconSeqSize M₁ M₁) (e + 22)
          hq0 (fun A hA => by
            obtain ⟨k, -, rfl⟩ := mem_modList hA
            exact hFb k)).of_le (d' := e + 46) (by omega)
          (polyBound_mono (n' := M₁ * M₁ + M₁) (hlenF _) le_rfl)).apply_nil rfl
      have honeR : RealizesEach _ H (e + 46) _ (oneHotSeqs (resIs q (reconSum qs ρ) n) q) :=
        ((hMo q (modList q (reconSum qs ρ) n) (indReconSumSize M₁ M₁) (e + 12) hq0
          (fun A hA => by
            obtain ⟨k, hk, rfl⟩ := mem_modList hA
            exact hRb k hk)).of_le (d' := e + 46) (by omega)
          (polyBound_mono (n' := M₁ * M₁ + M₁) (hlenF _) le_rfl)).apply_nil rfl
      /-- Two indicator families with implications between their members are equivalent:
      $([F]^n_q=r)\Leftrightarrow([R]^n_q=r)\Leftrightarrow\rho^{(q)}_r$. -/
      have fin : RealizesEach _ H (e + 46) _
          (BitSeq.eqSeqs (resIs q (umodC qs.prod n (reconSum qs ρ)) n) (ρ q) q) :=
        RealizesEach.eqSeqs fun r hr =>
          (RealizesEach.iffSeqs_of_oneHot_imp honeF honeR hlineB bπ bR (hpM q hq)
            hr).iffSeqs_trans
          (RealizesEach.iffSeqs_of_oneHot_imp (hone q hq) honeR hlineA
            (fun r hr => (hρ₁ q hq r hr).1.trans (by omega)) bR (hpM q hq) hr).iffSeqs_symm
      have fin' := Law.Realized.of_concl_eq (L := reconResLaw qs ρ q) fin (by subst hn; rfl)
      rw [hn] at fin'
      subst hMx
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `reconResLaw.pack`. -/
def reconResLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (ρ : ℕ → ℕ → Formula V) (q : ℕ) :
    List (Derivation V) :=
  (reconResLaw.pack τ κ).1 V qs ρ q

/-- `reconResLaw_derivable` with the generator named. -/
@[blueprint "uni:reconreslaw-realized"
  (statement := /-- The statement `reconResLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconResLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (q M e : ℕ),
      CRT.IsBasis qs → q ∈ qs → (∀ q' ∈ qs, ∀ r < q', (ρ q' r).size ≤ M ∧ (ρ q' r).depth ≤ e) →
        (reconResLaw qs ρ q).Realized (reconResLaw.gen τ κ V qs ρ q) (e + 46)
          (c * ((reconParam qs + 1) * (M + 1)) ^ c) :=
  (reconResLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconResLaw_derivable`, from the pack. -/
theorem reconResLaw' : type_of% @TC0SubExp.ArithImpl.reconResLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconResLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V qs ρ q M e h1 h2 h3
  exact (hc qs ρ q M e h1 h2 h3).derivable

/-- `reconUlt_ofNat_derives` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack
without a constant. The proof is the proof of the library after renaming. -/
def reconUlt_ofNat.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → ℕ → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {a c n D : ℕ} [DecidableEq V],
        a % 2 ^ n < c % 2 ^ n → 5 ≤ D →
          Realizes (ρ V a c n) hyps D (78 * carrySize n (1 + 1) ^ 5)
            ([] ⟹ [ult (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n])} :=
  ⟨_, by
    intro V hyps a c n D _ h hD
    have hv : (ult (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n).vars = [] := by
      have h := ofNatAdd_vars_of_subst (V := V) (ult (BitSeq.ofNat a) (BitSeq.ofNat c) n)
        PEmpty.elim
      rwa [subst_ult, BitSeq.subst_ofNat, BitSeq.subst_ofNat] at h
    have hb := size_depth_borrow_le (bounded_ofNat (V := V) a n) (bounded_ofNat c n) (le_refl n)
    exact (Realizes.count_of_closed hv (fun _ => false) (p := a % 2 ^ n < c % 2 ^ n)
      (by rw [eval_ult, BitSeq.val_ofNat, BitSeq.val_ofNat, decide_eq_true_iff]) hb.1
      (hb.2.trans hD) (by omega)).of_decSeq_pos h⟩

/-- The generator of `reconUlt_ofNat.pack`. -/
def reconUlt_ofNat.gen (V : Type u) [DecidableEq V] (a c n : ℕ) : Derivation V :=
  (reconUlt_ofNat.pack).1 V a c n

/-- `reconUlt_ofNat_derives` with the generator named. -/
@[blueprint "uni:reconult-ofnat-realized"
  (statement := /-- The statement `reconUlt\_ofNat\_derives` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUlt_ofNat_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {a c n D : ℕ} [DecidableEq V],
      a % 2 ^ n < c % 2 ^ n → 5 ≤ D →
        Realizes (reconUlt_ofNat.gen V a c n) hyps D (78 * carrySize n (1 + 1) ^ 5)
          ([] ⟹ [ult (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n]) :=
  (reconUlt_ofNat.pack).2

/-- The statement of the library, `reconUlt_ofNat_derives`, from the pack. -/
theorem reconUlt_ofNat' : type_of% @TC0SubExp.ArithImpl.reconUlt_ofNat_derives.{u} := by
  classical
  intro V hyps a c n D h hD
  exact ((reconUlt_ofNat_realizes) h hD).derives

/-- `reconUaddConstAssoc_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def reconUaddConstAssoc.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V)
        (a b n M e D : ℕ),
        1 ≤ e → e + 22 ≤ D → BitSeq.Bounded X n M e →
          RealizesEach (ρ V X a b n) hyps D (c * ((n + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (uadd (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat b))
              (uadd X (BitSeq.ofNat (a + b))) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hAs⟩ := uaddAssocLaw_realized hτ hκ
    obtain ⟨c₂, hOn⟩ := ofNatAddLaw_realized
    obtain ⟨c₃, hGr⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ hyps X a b n M e D he hD hX =>
      RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      have hX₁ : BitSeq.Bounded X n (M + 1) e := hX.mono_bdd
      have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M + 1) e := fun c =>
        (bounded_ofNat c n).mono_bdd
      have s1 : RealizesEach _ hyps D _ (BitSeq.eqSeqs
          (uadd (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat b))
          (uadd X (uadd (BitSeq.ofNat a) (BitSeq.ofNat b))) n) :=
        ((hAs X (BitSeq.ofNat a) (BitSeq.ofNat b) n (M + 1) e hX₁ (hC a) (hC b)).of_le (d' := D)
          (by omega) le_rfl).apply_nil rfl
      have on : RealizesEach _ hyps D _ (BitSeq.eqSeqs (uadd (BitSeq.ofNat a : BitSeq V)
          (BitSeq.ofNat b)) (BitSeq.ofNat (a + b)) n) :=
        (((hOn V a b n).of_le (d' := D) (by omega) le_rfl).apply_nil rfl).left
      have s2 := hGr hyps X X (uadd (BitSeq.ofNat a) (BitSeq.ofNat b)) (BitSeq.ofNat (a + b)) n
        (uaddSize n (M + 1)) (e + 7) D _ _ hX₁.lift_uadd hX₁.lift_uadd
        (bounded_uadd_common (hC a) (hC b)) (hC (a + b)).lift_uadd (by omega)
        (RealizesEach.eqSeqs_refl hX₁).mono_depth on
      have fin := s1.eqSeqs_trans s2
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconUaddConstAssoc.pack`. -/
def reconUaddConstAssoc.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (X : BitSeq V) (a b n : ℕ) :
    List (Derivation V) :=
  (reconUaddConstAssoc.pack τ κ).1 V X a b n

/-- `reconUaddConstAssoc_derivesEach` with the generator named. -/
@[blueprint "uni:reconuaddconstassoc-realized"
  (statement := /-- The statement `reconUaddConstAssoc\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUaddConstAssoc_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V)
      (a b n M e D : ℕ),
      1 ≤ e → e + 22 ≤ D → BitSeq.Bounded X n M e →
        RealizesEach (reconUaddConstAssoc.gen τ κ V X a b n) hyps D (c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (uadd (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat b))
            (uadd X (BitSeq.ofNat (a + b))) n) :=
  (reconUaddConstAssoc.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconUaddConstAssoc_derivesEach`, from the pack. -/
theorem reconUaddConstAssoc' : type_of% @TC0SubExp.ArithImpl.reconUaddConstAssoc_derivesEach.{u}
    := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconUaddConstAssoc_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps X a b n M e D h1 h2 h3
  exact (hc hyps X a b n M e D h1 h2 h3).derivesEach

/-- `reconUmodC_addMul_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def reconUmodC_addMul.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → ℕ → ℕ → List (Derivation V) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
        (Q n : ℕ) (X : BitSeq V) (a k N M e D s : ℕ),
        1 ≤ Q → 2 ≤ n → n ≤ N → 2 ^ n / Q ≤ N → 1 ≤ e → e + 31 ≤ D → a < 2 ^ (n - 2) →
        k * Q < 2 ^ (n - 1) → BitSeq.Bounded X n M e →
        RealizesEach π₁ hyps D s (BitSeq.zeroSeqs X (n - 2) n) →
          RealizesEach (ρ V Q n X a k π₁) hyps D (c * ((N + 1) * (M + s + 1)) ^ c)
            (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat (a + k * Q))))
              (umodC Q n (uadd X (BitSeq.ofNat a))) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUh⟩ := uaddHighLaw_realized hτ hκ
    obtain ⟨c₂, hAm⟩ := umodAddMulLaw_realized hτ hκ
    obtain ⟨c₃, hA2⟩ := reconUaddConstAssoc_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps Q n X a k N M e D s hQ
        hn hnN
      hKN he hD ha hk hX hz => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=M+s+N$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s + N := ⟨_, rfl⟩
      refine RealizesEach.mono_bounds ?core le_rfl (hc n N (M + s) M₁ hnN hM₁.le)
      obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 2 ^ n / Q := ⟨_, rfl⟩
      rw [← hK₀] at hKN
      have hX₁ : BitSeq.Bounded X n (M₁ + 1) e := hX.mono_bdd
      have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M₁ + 1) e := fun c =>
        (bounded_ofNat c n).mono_bdd
      have hU := bounded_uadd_common hX₁ (hC a)
      have hz₁ := hz.mono_bounds le_rfl (by omega : s ≤ M₁)
      /-- The sum $X+\underline a$ has no bit $n-1$. -/
      have z2 : RealizesEach _ hyps D 2 (BitSeq.zeroSeqs (BitSeq.ofNat a : BitSeq V) (n - 2) n) :=
        RealizesEach.zeroSeqs fun i hi _ => Realizes.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot ha hi).symm
      have zU : RealizesEach _ hyps D _ (BitSeq.zeroSeqs (uadd X (BitSeq.ofNat a)) (n - 1) n) :=
        ((hUh X (BitSeq.ofNat a) (n - 2) n (M₁ + 1) e hX₁ (hC a)).apply (r := 2 * n) (by omega)
          (length_uaddHighLaw_hyps X _ (n - 2) le_rfl) (hz₁.append z2)).left.zeroSeqs_mono
            (by omega) le_rfl
      /-- The multiple of $Q$ is absorbed; the two constants are added. -/
      have m1 : RealizesEach _ hyps D _ (BitSeq.eqSeqs
          (umodC Q n (uadd (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat (k * Q))))
          (umodC Q n (uadd X (BitSeq.ofNat a))) n) :=
        ((hAm Q n (uadd X (BitSeq.ofNat a)) k (uaddSize n (M₁ + 1)) (e + 7) hQ (by omega) hk
          hU).of_le (d' := D) (by omega)
          (polyBound_mono (n' := n + M₁) (by rw [← hK₀]; omega) le_rfl)).apply (r := n) le_rfl
          (reconLength_umodAddMul_hyps _ _ _ _) zU
      have a2 := hA2 hyps X a (k * Q) n (M₁ + 1) e D he (by omega) hX₁
      have cg := RealizesEach.umodC_congr Q (n' := n) (m := M₁) a2
        (bounded_uadd_common hU (hC (k * Q)).lift_uadd)
        (bounded_uadd_common hX₁ (hC (a + k * Q))).lift_uadd (by omega) (by rw [← hK₀]; omega)
        (by omega : e + 7 + 7 + 11 ≤ D)
      have fin := cg.eqSeqs_symm.eqSeqs_trans m1
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconUmodC_addMul.pack`. -/
def reconUmodC_addMul.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (Q n : ℕ)
    (X : BitSeq V) (a k : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (reconUmodC_addMul.pack τ κ).1 V Q n X a k π₁

/-- `reconUmodC_addMul_derivesEach` with the generator named. -/
@[blueprint "uni:reconumodc-addmul-realized"
  (statement := /-- The statement `reconUmodC\_addMul\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUmodC_addMul_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (Q n : ℕ) (X : BitSeq V) (a k N M e D s : ℕ),
      1 ≤ Q → 2 ≤ n → n ≤ N → 2 ^ n / Q ≤ N → 1 ≤ e → e + 31 ≤ D → a < 2 ^ (n - 2) →
      k * Q < 2 ^ (n - 1) → BitSeq.Bounded X n M e →
      RealizesEach π₁ hyps D s (BitSeq.zeroSeqs X (n - 2) n) →
        RealizesEach (reconUmodC_addMul.gen τ κ V Q n X a k π₁) hyps D
          (c * ((N + 1) * (M + s + 1)) ^ c)
          (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat (a + k * Q))))
            (umodC Q n (uadd X (BitSeq.ofNat a))) n) :=
  (reconUmodC_addMul.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconUmodC_addMul_derivesEach`, from the pack. -/
theorem reconUmodC_addMul' : type_of% @TC0SubExp.ArithImpl.reconUmodC_addMul_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconUmodC_addMul_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps Q n X a k N M e D s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨_, h10'⟩ := h10.exists_realizesEach
  exact (hc hyps Q n X a k N M e D s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10').derivesEach

/-- `reconUmodC_addConst_congr_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations
named: a pack with a constant in front. The proof is the proof of the library after renaming. -/
def reconUmodC_addConst_congr.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → ℕ → List (Derivation V) →
         List (Derivation V) → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ π₃ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (Q n : ℕ) (X Y : BitSeq V) (a N M e D s₁ s₂ s₃ : ℕ),
        1 ≤ Q → 2 ≤ n → n ≤ N → 2 ^ n / Q ≤ N → 1 ≤ e → e + 44 ≤ D → a < 2 ^ (n - 2) →
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        RealizesEach π₁ hyps D s₁ (BitSeq.zeroSeqs X (n - 2) n) →
        RealizesEach π₂ hyps D s₂ (BitSeq.zeroSeqs Y (n - 2) n) →
        RealizesEach π₃ hyps D s₃ (BitSeq.eqSeqs (umodC Q n X) (umodC Q n Y) n) →
          RealizesEach (ρ V Q n X Y a π₁ π₂ π₃) hyps D (c * ((N + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
            (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat a)))
              (umodC Q n (uadd Y (BitSeq.ofNat a))) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hAd⟩ := umodAddLaw_realized hτ hκ
    obtain ⟨c₂, hGr⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ _ hyps Q n X Y a N M e D s₁
        s₂ s₃ hQ
      hn hnN hKN he hD ha hX hY hzX hzY hXY => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=M+s_1+s_2+s_3+N$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + s₃ + N := ⟨_, rfl⟩
      refine RealizesEach.mono_bounds ?core le_rfl (hc n N (M + s₁ + s₂ + s₃) M₁ hnN hM₁.le)
      obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 2 ^ n / Q := ⟨_, rfl⟩
      have hKM : 2 ^ n / Q ≤ M₁ := by omega
      have hX₁ : BitSeq.Bounded X n (M₁ + 1) e := hX.mono_bdd
      have hY₁ : BitSeq.Bounded Y n (M₁ + 1) e := hY.mono_bdd
      have hA₁ : BitSeq.Bounded (BitSeq.ofNat a : BitSeq V) n (M₁ + 1) e :=
        (bounded_ofNat a n).mono_bdd
      have hmod : ∀ Z : BitSeq V, BitSeq.Bounded Z n (M₁ + 1) e →
          BitSeq.Bounded (umodC Q n Z) n (indUmodCSize M₁ (M₁ + 1)) (e + 10) := fun Z hZ j _ =>
        size_depth_umodC_le (m := M₁) hZ (by omega) he (by omega) hKM j
      have z : RealizesEach _ hyps D 2 (BitSeq.zeroSeqs (BitSeq.ofNat a : BitSeq V) (n - 2) n) :=
        RealizesEach.zeroSeqs fun i hi _ => Realizes.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot ha hi).symm
      /-- Addition modulo $Q$ for $X+\underline a$ and for $Y+\underline a$; congruence in
      between. -/
      have uX := ((hAd Q n X (BitSeq.ofNat a) (M₁ + 1) e hQ hn hX₁ hA₁).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 2 * n) le_rfl
          (length_zeroSeqs_append_le X _ (n - 2) n)
          ((hzX.mono_bounds le_rfl (by omega : s₁ ≤ M₁)).append z)
      have uY := ((hAd Q n Y (BitSeq.ofNat a) (M₁ + 1) e hQ hn hY₁ hA₁).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 2 * n) le_rfl
          (length_zeroSeqs_append_le Y _ (n - 2) n)
          ((hzY.mono_bounds le_rfl (by omega : s₂ ≤ M₁)).append z)
      have cg1 := hGr hyps (umodC Q n X) (umodC Q n Y) (umodC Q n (BitSeq.ofNat a))
        (umodC Q n (BitSeq.ofNat a)) n (indUmodCSize M₁ (M₁ + 1)) (e + 10) D _ _ (hmod X hX₁)
        (hmod Y hY₁) (hmod _ hA₁) (hmod _ hA₁) (by omega)
        (hXY.mono_bounds le_rfl (by omega : s₃ ≤ M₁))
        (RealizesEach.eqSeqs_refl (hmod _ hA₁)).mono_depth
      have cg2 := RealizesEach.umodC_congr Q (n' := n) (m := M₁) cg1
        (bounded_uadd_common (hmod X hX₁) (hmod _ hA₁))
        (bounded_uadd_common (hmod Y hY₁) (hmod _ hA₁)) (by omega) hKM
        (by omega : e + 10 + 7 + 11 ≤ D)
      have fin := (uX.eqSeqs_trans cg2).eqSeqs_trans uY.eqSeqs_symm
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconUmodC_addConst_congr.pack`. -/
def reconUmodC_addConst_congr.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (Q n : ℕ) (X Y : BitSeq V) (a : ℕ) (π₁ π₂ π₃ : List (Derivation V)) :
    List (Derivation V) :=
  (reconUmodC_addConst_congr.pack τ κ).1 V Q n X Y a π₁ π₂ π₃

/-- `reconUmodC_addConst_congr_derivesEach` with the generator named. -/
@[blueprint "uni:reconumodc-addconst-congr-realized"
  (statement := /-- The statement `reconUmodC\_addConst\_congr\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUmodC_addConst_congr_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ π₃ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (Q n : ℕ) (X Y : BitSeq V) (a N M e D s₁ s₂ s₃ : ℕ),
      1 ≤ Q → 2 ≤ n → n ≤ N → 2 ^ n / Q ≤ N → 1 ≤ e → e + 44 ≤ D → a < 2 ^ (n - 2) →
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
      RealizesEach π₁ hyps D s₁ (BitSeq.zeroSeqs X (n - 2) n) →
      RealizesEach π₂ hyps D s₂ (BitSeq.zeroSeqs Y (n - 2) n) →
      RealizesEach π₃ hyps D s₃ (BitSeq.eqSeqs (umodC Q n X) (umodC Q n Y) n) →
        RealizesEach (reconUmodC_addConst_congr.gen τ κ V Q n X Y a π₁ π₂ π₃) hyps D
          (c * ((N + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
          (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat a)))
            (umodC Q n (uadd Y (BitSeq.ofNat a))) n) :=
  (reconUmodC_addConst_congr.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconUmodC_addConst_congr_derivesEach`, from the pack. -/
theorem reconUmodC_addConst_congr' : type_of%
    @TC0SubExp.ArithImpl.reconUmodC_addConst_congr_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconUmodC_addConst_congr_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps Q n X Y a N M e D s₁ s₂ s₃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  obtain ⟨_, h10'⟩ := h10.exists_realizesEach
  obtain ⟨_, h11'⟩ := h11.exists_realizesEach
  obtain ⟨_, h12'⟩ := h12.exists_realizesEach
  exact (hc hyps Q n X Y a N M e D s₁ s₂ s₃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10' h11' h12').derivesEach

/-- `reconShift_step_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a
pack with a constant in front. The generator takes the decided index `r` as well (the new
summands are the constants of the case `r`). -/
def reconShift_step.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ' : (V : Type u) → [DecidableEq V] → List ℕ → (ℕ → ℕ → Formula V) → (ℕ → ℕ) → ℕ → List ℕ →
         ℕ → ℕ → (ℕ → Derivation V) → Derivation V → Derivation V → List (Derivation V) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → Derivation V} {π₂ π₃ : Derivation V}
        {π₄ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V)) (qs : List ℕ)
        (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ) (p : ℕ) (L : List ℕ) (r n N M e D t s₁ s₂ s₃ : ℕ),
        CRT.IsBasis qs → p ∈ qs → (∀ x ∈ L, x ∈ qs) → L.length + 1 ≤ qs.length → r < p → 2 ≤ n →
        qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → 2 * qs.prod ≤ 2 ^ (n - 2) → n ≤ N →
        2 ^ sumBlock qs.length ≤ N → (∀ x ∈ qs, x ≤ N) → 2 ^ n / qs.prod ≤ N → e + 63 ≤ D →
        (∀ x ∈ qs, ∀ i < x, (ρ x i).size ≤ M ∧ (ρ x i).depth ≤ e) →
        (∀ i < p, Realizes (π₁ i) hyps D t (decSeq (i = r) (ρ p i))) →
        Realizes π₂ hyps D s₁
          ([] ⟹
            [ult (usumB (sumBlock qs.length) (L.map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
              (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) →
        Realizes π₃ hyps D s₂
          ([] ⟹
            [ult
              (usumB (sumBlock qs.length)
                (L.map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))))
              (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) →
        RealizesEach π₄ hyps D s₃
          (BitSeq.eqSeqs
            (umodC qs.prod n
              (usumB (sumBlock qs.length)
                (L.map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x)))))
            (umodC qs.prod n
              (uadd
                (usumB (sumBlock qs.length) (L.map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
                (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) →
          RealizesEach (ρ' V qs ρ d p L r n π₁ π₂ π₃ π₄) hyps D
            (c * ((N + 1) * (M + t + s₁ + s₂ + s₃ + 1)) ^ c)
            (BitSeq.eqSeqs
              (umodC qs.prod n
                (usumB (sumBlock qs.length)
                  ((p :: L).map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x)))))
              (umodC qs.prod n
                (uadd
                  (usumB (sumBlock qs.length)
                    ((p :: L).map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
                  (BitSeq.ofNat (((p :: L).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hA⟩ := selSum_cons_realizesEach hτ hκ
    obtain ⟨c₂, hU⟩ := reconUltConst_uadd_realizesEach hτ hκ
    obtain ⟨c₃, hK⟩ := reconUmodC_addConst_congr_realizesEach hτ hκ
    obtain ⟨c₄, hCa⟩ := reconUaddConstAssoc_realizesEach hτ hκ
    obtain ⟨c₅, hCm⟩ := reconUmodC_addMul_realizesEach hτ hκ
    obtain ⟨c₆, hGr⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ _ _ hyps qs ρ d p L r n N M
        e D t s₁
      s₂ s₃ hqs hp hL hL1 hr hn hcst h2Q hnN hbN hpN hKN hD hρ hst h₁ h₂ h₃ => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=M+t+s_1+s_2+s_3+N$. Notation: $w=w_p$,
      $a=w(r)$, $\delta=w(d_p)$, $a'=w((r+d_p)\bmod p)=(a+\delta)\bmod Q$, $D=D_L$,
      $D'=D_{(p,L)}=(\delta+D)\bmod Q$, $T=D+a+\delta$. The sums are $(n,K,e+12)$-bounded. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t + s₁ + s₂ + s₃ + N := ⟨_, rfl⟩
      refine RealizesEach.mono_bounds ?core le_rfl (hc n N (M + t + s₁ + s₂ + s₃) M₁ hnN hM₁.le)
      have hD1 : ((p :: L).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod =
          (CRT.crtMul qs p (d p) + (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) %
            qs.prod := by
        rw [List.map_cons, List.sum_cons, Nat.add_mod_mod]
      rw [hD1]
      have hQ := hqs.prod_pos
      have hpos : ∀ x ∈ qs, 0 < x := fun x hx => (hqs.prime x hx).pos
      have hp0 := hpos p hp
      have hb1 : 1 ≤ sumBlock qs.length := one_le_sumBlock _
      have hbt : qs.length ≤ 2 ^ sumBlock qs.length := le_two_pow_sumBlock _
      have hpM : ∀ x ∈ qs, x ≤ M₁ := fun x hx => (hpN x hx).trans (by omega)
      have hKM : 2 ^ n / qs.prod ≤ M₁ := by omega
      have hsq : M₁ ≤ M₁ * M₁ + 1 := (Nat.le_mul_self M₁).trans (Nat.le_succ _)
      have hρ₁ : ∀ x ∈ qs, ∀ i < x, (ρ x i).size ≤ M₁ ∧ (ρ x i).depth ≤ e := fun x hx i hi =>
        bdd_mono (hρ x hx i hi)
      have hρ₁' : ∀ x ∈ qs, ∀ i < x, (shiftInd x (d x) (ρ x) i).size ≤ M₁ ∧
          (shiftInd x (d x) (ρ x) i).depth ≤ e := fun x hx i _ =>
        hρ₁ x hx _ (Nat.mod_lt _ (hpos x hx))
      have hst₁ : ∀ i < p, Realizes _ hyps D M₁ (decSeq (i = r) (ρ p i)) := fun i hi =>
        (hst i hi).mono_bounds le_rfl (by omega)
      have hst₁' : ∀ i < p, Realizes _ hyps D M₁
          (decSeq (i = (r + d p) % p) (shiftInd p (d p) (ρ p) i)) := fun i hi =>
        Realizes.decSeq_shiftInd (d p) hst₁ hr hi
      obtain ⟨K, hK'⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) *
          n ^ 2 + 1 := ⟨_, rfl⟩
      let Sel : ℕ → BitSeq V := fun x => selSeq x (CRT.crtMul qs x) (ρ x)
      let Sel' : ℕ → BitSeq V := fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))
      have hSL : ∀ Ls : List ℕ, (∀ x ∈ Ls, x ∈ qs) → Ls.length ≤ qs.length →
          BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel)) n K (e + 12) := fun Ls h1 h2 =>
        (bounded_selSum hρ₁ h1 hpM (by omega) (by omega)).mono_bdd
      have hSL' : ∀ Ls : List ℕ, (∀ x ∈ Ls, x ∈ qs) → Ls.length ≤ qs.length →
          BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel')) n K (e + 12) := fun Ls h1 h2 =>
        (bounded_selSum (ρ := fun x => shiftInd x (d x) (ρ x)) hρ₁' h1 hpM (by omega)
          (by omega)).mono_bdd
      have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 12) := fun c =>
        (bounded_ofNat c n).mono_bdd
      have hLq : L.length ≤ qs.length := by omega
      have hpL : ∀ x ∈ p :: L, x ∈ qs := fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hp
        · exact hL x hx
      have hpLq : (p :: L).length ≤ qs.length := by
        simp only [List.length_cons]
        omega
      have hXs : ∀ Y ∈ L.map Sel,
          BitSeq.Bounded Y (n + 2 * sumBlock qs.length) (M₁ * M₁ + 1) (e + 1) := fun Y hY => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hY
        exact fun i _ => reconSel_bdd (hρ₁ x (hL x hx)) (hpM x (hL x hx)) _ i
      have hXs' : ∀ Y ∈ L.map Sel',
          BitSeq.Bounded Y (n + 2 * sumBlock qs.length) (M₁ * M₁ + 1) (e + 1) := fun Y hY => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hY
        exact fun i _ => reconSel_bdd (hρ₁' x (hL x hx)) (hpM x (hL x hx)) _ i
      /-- The constants. -/
      obtain ⟨hT1, hT2, hk1, hk2, hc1, hc2, ha''⟩ := reconShift_consts
        (a := CRT.crtMul qs p r) (δ := CRT.crtMul qs p (d p))
        (Dj := (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) (n := n)
        (CRT.crtMul_lt hQ p r) (CRT.crtMul_lt hQ p (d p)) (Nat.mod_lt _ hQ) h2Q hn
      have hDle : (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod ≤ qs.prod - 1 :=
        Nat.le_sub_one_of_lt (Nat.mod_lt _ hQ)
      have hcU := selSum_ult_consts (len := L.length) (ℓ := qs.length) (Q₁ := qs.prod - 1)
        (w := (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) (n := n) hL1 hcst hDle hn
      /-- The new summands are constants: $A'_{(p,L)}\equiv_nA'_L+\underline{a'}$ and
      $A_{(p,L)}\equiv_nA_L+\underline a$. -/
      have hA1 : RealizesEach _ hyps D _ (BitSeq.eqSeqs
          (usumB (sumBlock qs.length) ((p :: L).map Sel'))
          (uadd (usumB (sumBlock qs.length) (L.map Sel'))
            (BitSeq.ofNat ((CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod))) n) :=
        (hA hyps (sumBlock qs.length) p (CRT.crtMul qs p) (shiftInd p (d p) (ρ p)) (L.map Sel')
          ((r + d p) % p) n M₁ (M₁ * M₁ + 1) e D _ hb1
          (by
            rw [List.length_map]
            omega) (Nat.mod_lt _ hp0) (by omega) (hpM p hp) (by omega) (by omega)
          (fun i hi => bdd_mono (hρ₁' p hp i hi) hsq le_rfl) hXs' hst₁').of_eq (by
            rw [CRT.crtMul_add hp r (d p)]
            rfl)
      have hA2 : RealizesEach _ hyps D _ (BitSeq.eqSeqs
          (usumB (sumBlock qs.length) ((p :: L).map Sel))
          (uadd (usumB (sumBlock qs.length) (L.map Sel)) (BitSeq.ofNat (CRT.crtMul qs p r))) n) :=
        hA hyps (sumBlock qs.length) p (CRT.crtMul qs p) (ρ p) (L.map Sel) r n M₁ (M₁ * M₁ + 1) e D
          _ hb1
          (by
            rw [List.length_map]
            omega) hr (by omega) (hpM p hp) (by omega) (by omega)
          (fun i hi => bdd_mono (hρ₁ p hp i hi) hsq le_rfl) hXs hst₁
      /-- The magnitudes: $A_L$, $A_L+\underline D$ and $A'_L$ have no bits from $n-2$ on. -/
      have hU1 := hU hyps (usumB (sumBlock qs.length) (L.map Sel)) (L.length * (qs.prod - 1) + 1)
        ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) n K (e + 12) D _ hn hcU.1 hcU.2.1
        (by omega) (by omega) (hSL L hL hLq) (h₁.mono_bounds le_rfl (by omega : s₁ ≤ M₁))
      have hU2 := hU hyps (usumB (sumBlock qs.length) (L.map Sel')) (L.length * (qs.prod - 1) + 1)
        0 n K (e + 12) D _ hn (by have := hcU.1; omega) (Nat.two_pow_pos _) (by omega) (by omega)
        (hSL' L hL hLq) (h₂.mono_bounds le_rfl (by omega : s₂ ≤ M₁))
      /-- The chain: $[A'_{(p,L)}]\equiv[A'_L+\underline{a'}]\equiv[(A_L+\underline D)+
      \underline{a'}]\equiv[A_L+\underline{D+a'}]\equiv[A_L+\underline T]\equiv
      [A_L+\underline{a+D'}]\equiv[A_{(p,L)}+\underline{D'}]$. -/
      have c1 := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) hA1
        (hSL' (p :: L) hpL hpLq).lift_uadd (bounded_uadd_common (hSL' L hL hLq) (hC _))
        (by omega) hKM (by omega : e + 12 + 7 + 11 ≤ D)
      have k1 := hK hyps qs.prod n (usumB (sumBlock qs.length) (L.map Sel'))
        (uadd (usumB (sumBlock qs.length) (L.map Sel))
          (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))
        ((CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod) M₁ (uaddSize n K) (e + 12 + 7) D
        _ _ _ hQ hn (by omega) hKM (by omega) (by omega) ha'' (hSL' L hL hLq).lift_uadd
        (bounded_uadd_common (hSL L hL hLq) (hC _)) hU2.left.left hU1.left.right
        (h₃.mono_bounds le_rfl (by omega : s₃ ≤ M₁))
      have a2 := hCa hyps (usumB (sumBlock qs.length) (L.map Sel))
        ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)
        ((CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod) n K (e + 12) D (by omega)
        (by omega) (hSL L hL hLq)
      have c4 := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) a2
        (bounded_uadd_common (bounded_uadd_common (hSL L hL hLq) (hC _)) (hC _).lift_uadd)
        (bounded_uadd_common (hSL L hL hLq) (hC _)).lift_uadd (by omega) hKM
        (by omega : e + 12 + 7 + 7 + 11 ≤ D)
      have cT1 : RealizesEach _ hyps D _ (BitSeq.eqSeqs
          (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (L.map Sel))
            (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod +
              CRT.crtMul qs p r + CRT.crtMul qs p (d p)))))
          (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (L.map Sel))
            (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod +
              (CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod)))) n) :=
        (hCm hyps qs.prod n (usumB (sumBlock qs.length) (L.map Sel))
          ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod +
            (CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod)
          ((CRT.crtMul qs p r + CRT.crtMul qs p (d p)) / qs.prod) M₁ K (e + 12) D _ hQ hn
          (by omega) hKM (by omega) (by omega) hc1 hk1 (hSL L hL hLq) hU1.left.left).of_eq
            (by rw [hT1])
      have cT2 : RealizesEach _ hyps D _ (BitSeq.eqSeqs
          (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (L.map Sel))
            (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod +
              CRT.crtMul qs p r + CRT.crtMul qs p (d p)))))
          (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (L.map Sel))
            (BitSeq.ofNat (CRT.crtMul qs p r + (CRT.crtMul qs p (d p) +
              (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod)))) n) :=
        (hCm hyps qs.prod n (usumB (sumBlock qs.length) (L.map Sel))
          (CRT.crtMul qs p r + (CRT.crtMul qs p (d p) +
            (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod)
          ((CRT.crtMul qs p (d p) + (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) /
            qs.prod) M₁ K (e + 12) D _ hQ hn (by omega) hKM (by omega) (by omega) hc2 hk2
          (hSL L hL hLq) hU1.left.left).of_eq (by rw [hT2])
      have a2' := hCa hyps (usumB (sumBlock qs.length) (L.map Sel)) (CRT.crtMul qs p r)
        ((CRT.crtMul qs p (d p) + (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod)
        n K (e + 12) D (by omega) (by omega) (hSL L hL hLq)
      have g8 := hGr hyps (usumB (sumBlock qs.length) ((p :: L).map Sel))
        (uadd (usumB (sumBlock qs.length) (L.map Sel)) (BitSeq.ofNat (CRT.crtMul qs p r)))
        (BitSeq.ofNat ((CRT.crtMul qs p (d p) +
          (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod))
        (BitSeq.ofNat ((CRT.crtMul qs p (d p) +
          (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod)) n (uaddSize n K)
        (e + 12 + 7) D _ _ (hSL (p :: L) hpL hpLq).lift_uadd
        (bounded_uadd_common (hSL L hL hLq) (hC _)) (hC _).lift_uadd (hC _).lift_uadd (by omega)
        hA2 (RealizesEach.eqSeqs_refl (hC _)).mono_depth
      have c87 := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) (g8.eqSeqs_trans a2')
        (bounded_uadd_common (hSL (p :: L) hpL hpLq).lift_uadd (hC _).lift_uadd)
        (bounded_uadd_common (hSL L hL hLq) (hC _)).lift_uadd (by omega) hKM
        (by omega : e + 12 + 7 + 7 + 11 ≤ D)
      have fin := ((((c1.eqSeqs_trans k1).eqSeqs_trans c4).eqSeqs_trans
        cT1.eqSeqs_symm).eqSeqs_trans cT2).eqSeqs_trans c87.eqSeqs_symm
      subst hK'
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconShift_step.pack`. -/
def reconShift_step.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ) (p : ℕ) (L : List ℕ) (r n : ℕ)
    (π₁ : ℕ → Derivation V) (π₂ π₃ : Derivation V) (π₄ : List (Derivation V)) :
    List (Derivation V) :=
  (reconShift_step.pack τ κ).1 V qs ρ d p L r n π₁ π₂ π₃ π₄

/-- `reconShift_step_derivesEach` with the generator named. -/
@[blueprint "uni:reconshift-step-realized"
  (statement := /-- The statement `reconShift\_step\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconShift_step_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → Derivation V} {π₂ π₃ : Derivation V}
      {π₄ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V)) (qs : List ℕ)
      (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ) (p : ℕ) (L : List ℕ) (r n N M e D t s₁ s₂ s₃ : ℕ),
      CRT.IsBasis qs → p ∈ qs → (∀ x ∈ L, x ∈ qs) → L.length + 1 ≤ qs.length → r < p → 2 ≤ n →
      qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → 2 * qs.prod ≤ 2 ^ (n - 2) → n ≤ N →
      2 ^ sumBlock qs.length ≤ N → (∀ x ∈ qs, x ≤ N) → 2 ^ n / qs.prod ≤ N → e + 63 ≤ D →
      (∀ x ∈ qs, ∀ i < x, (ρ x i).size ≤ M ∧ (ρ x i).depth ≤ e) →
      (∀ i < p, Realizes (π₁ i) hyps D t (decSeq (i = r) (ρ p i))) →
      Realizes π₂ hyps D s₁
        ([] ⟹
          [ult (usumB (sumBlock qs.length) (L.map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
            (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) →
      Realizes π₃ hyps D s₂
        ([] ⟹
          [ult
            (usumB (sumBlock qs.length)
              (L.map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))))
            (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) →
      RealizesEach π₄ hyps D s₃
        (BitSeq.eqSeqs
          (umodC qs.prod n
            (usumB (sumBlock qs.length)
              (L.map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x)))))
          (umodC qs.prod n
            (uadd
              (usumB (sumBlock qs.length) (L.map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
              (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) →
        RealizesEach (reconShift_step.gen τ κ V qs ρ d p L r n π₁ π₂ π₃ π₄) hyps D
          (c * ((N + 1) * (M + t + s₁ + s₂ + s₃ + 1)) ^ c)
          (BitSeq.eqSeqs
            (umodC qs.prod n
              (usumB (sumBlock qs.length)
                ((p :: L).map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x)))))
            (umodC qs.prod n
              (uadd
                (usumB (sumBlock qs.length)
                  ((p :: L).map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
                (BitSeq.ofNat
                  (((p :: L).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) :=
  (reconShift_step.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconShift_step_derivesEach`, from the pack. -/
theorem reconShift_step' : type_of% @TC0SubExp.ArithImpl.reconShift_step_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconShift_step_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps qs ρ d p L r n N M e D t s₁ s₂ s₃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      h15 h16 h17 h18
  choose! π₁' h15' using fun u1 u2 => (h15 u1 u2).exists_realizes
  obtain ⟨_, h16'⟩ := h16.exists_realizes
  obtain ⟨_, h17'⟩ := h17.exists_realizes
  obtain ⟨_, h18'⟩ := h18.exists_realizesEach
  exact
    (hc hyps qs ρ d p L r n N M e D t s₁ s₂ s₃ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15'
        h16' h17' h18').derivesEach

/-- `reconShiftLaw_derivable` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack
with a constant in front. The proof of the library after renaming; the chain of suffixes is
`reconSuffix`, and the horizon is put back into the generator at the end. -/
def reconShiftLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ' : (V : Type u) → [DecidableEq V] → List ℕ → (ℕ → ℕ → Formula V) → (ℕ → ℕ) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ)
        (M e : ℕ),
        CRT.IsBasis qs → (∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M ∧ (ρ q r).depth ≤ e) →
          (reconShiftLaw qs ρ d).Realized (ρ' V qs ρ d) (e + 64)
            (c * ((reconParam qs + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hSt⟩ := reconShift_step_realizesEach hτ hκ
    obtain ⟨c₂, hB⟩ := selSum_ult_realizes hτ hκ
    obtain ⟨c₃, hU⟩ := reconUltConst_uadd_realizesEach hτ hκ
    obtain ⟨c₄, hAd⟩ := umodAddLaw_realized hτ hκ
    obtain ⟨c₅, hId⟩ := umodIdLaw_realized hτ
    obtain ⟨c₆, hGr⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨c₇, hZe⟩ := uaddZeroLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs ρ d M e hqs hρ => ?main⟩
    case main =>
      /-- The horizon $n=n_{\mathbf q}$ is named; all sizes are expressed in $n$ and
      $M_1=M+N_{\mathbf q}$. Notation: $L_j$ the list of the last $j$ primes, $A_j$, $A'_j$ the
      sums of the selected constants of $\rho$ and of the shifted families over $L_j$
      ($(n,K,e+12)$-bounded), $D_j=\sum_{x\in L_j}w_x(d_x)\bmod Q$. The derivation has depth
      $e+63$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = reconBits qs := ⟨_, rfl⟩
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + reconParam qs := ⟨_, rfl⟩
      have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
      obtain ⟨hnN, hlenN, hmemN, hQN⟩ := reconParam_bounds hpos
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (hn.le.trans hnN) hM₁.le)
      have hQ := hqs.prod_pos
      have hn2 : 2 ≤ n := hn ▸ two_le_reconBits qs
      have hcst : qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) := hn ▸ reconBits_slack qs
      have hQ2 : qs.prod ≤ 2 ^ (n - 2) := hn ▸ prod_le_two_pow_reconBits qs
      have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hnM : n ≤ M₁ := (hn.le.trans hnN).trans (by omega)
      have hKM : 2 ^ n / qs.prod ≤ M₁ :=
        (hn ▸ hQN : 2 ^ n / qs.prod ≤ reconParam qs).trans (by omega)
      have hbN : 2 ^ sumBlock qs.length ≤ 2 * M₁ + 2 := (two_pow_sumBlock_le _).trans (by omega)
      have hpM : ∀ p ∈ qs, p ≤ M₁ := fun p hp => (hmemN p hp).trans (by omega)
      have hρ₁ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e := fun p hp r hr =>
        bdd_mono (hρ p hp r hr)
      have hρ₁' : ∀ x ∈ qs, ∀ i < x, (shiftInd x (d x) (ρ x) i).size ≤ M₁ ∧
          (shiftInd x (d x) (ρ x) i).depth ≤ e := fun x hx i _ =>
        hρ₁ x hx _ (Nat.mod_lt _ (hpos x hx))
      let Ys : ℕ → List ℕ := reconSuffix qs
      obtain ⟨hY0, hYm, hYs, hsub, hlen⟩ := reconSuffix_spec qs (Ys := Ys) rfl
      obtain ⟨K, hK⟩ : ∃ K, K = 12 * ((2 * M₁ + 2) * (2 * M₁ + 2) * (2 * ((2 * M₁ + 2) *
          (2 * M₁ + 2) * ((2 * M₁ + 2) * (2 * M₁ + 2) + 1)) + 4) + 1 + 1) * n ^ 2 + 1 := ⟨_, rfl⟩
      let Sel : ℕ → BitSeq V := fun x => selSeq x (CRT.crtMul qs x) (ρ x)
      let Sel' : ℕ → BitSeq V := fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))
      have hSL : ∀ Ls : List ℕ, (∀ x ∈ Ls, x ∈ qs) → Ls.length ≤ qs.length →
          BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel)) n K (e + 12) := fun Ls h1 h2 =>
        (bounded_selSum (M₁ := 2 * M₁ + 2) (e := e) (fun x hx i hi => bdd_mono (hρ₁ x hx i hi)) h1
          (fun x hx => (hpM x hx).trans (by omega)) (by omega) hbN).mono_bdd
      have hSL' : ∀ Ls : List ℕ, (∀ x ∈ Ls, x ∈ qs) → Ls.length ≤ qs.length →
          BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel')) n K (e + 12) := fun Ls h1 h2 =>
        (bounded_selSum (ρ := fun x => shiftInd x (d x) (ρ x)) (M₁ := 2 * M₁ + 2) (e := e)
          (fun x hx i hi => bdd_mono (hρ₁' x hx i hi)) h1
          (fun x hx => (hpM x hx).trans (by omega)) (by omega) hbN).mono_bdd
      have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 12) := fun c =>
        (bounded_ofNat c n).mono_bdd
      have hYlen : ∀ j, (Ys j).length ≤ qs.length := fun j => (hlen j).2
      have hmodb : ∀ Z : BitSeq V, BitSeq.Bounded Z n (uaddSize n K) (e + 12 + 7) →
          BitSeq.Bounded (umodC qs.prod n Z) n (indUmodCSize M₁ (uaddSize n K)) (e + 12 + 7 + 10) :=
        fun Z hZ j _ => size_depth_umodC_le (m := M₁) hZ
          (by
            have : 1 ≤ K := by omega
            unfold uaddSize
            omega) (by omega) hnM hKM j
      let H : Set (Sequent V) := {H | H ∈ (reconShiftLaw qs ρ d).hyps}
      /-- The hypotheses; the shifted families are indicator families. -/
      have hone : ∀ p ∈ qs, RealizesEach _ H (e + 64) ((M₁ + 2) * M₁ + 1) (oneHotSeqs (ρ p) p) :=
        fun p hp => (RealizesEach.oneHotSeqs_of_hyps (hyps := H)
          (fun P hP => List.mem_flatMap.2 ⟨p, hp, hP⟩) (hρ₁ p hp) (hpM p hp)).mono_depth
      have hone' : ∀ p ∈ qs, RealizesEach _ H (e + 64) _ (oneHotSeqs (shiftInd p (d p) (ρ p)) p) :=
        fun p hp => RealizesEach.by_cases_oneHot_decSeq (ρ p) (hone p hp)
          (fun r hr => (hρ₁ p hp r hr).1) (hpos p hp) (hpM p hp) fun b hb hst =>
            RealizesEach.oneHotSeqs_of_decSeq (b := (b + d p) % p) (M := M₁)
              (fun r hr => Realizes.decSeq_shiftInd (d p) hst hb hr) (Nat.mod_lt _ (hpos p hp))
              (fun r hr => bdd_mono (hρ₁' p hp r hr)) (hpM p hp)
      /-- The invariant at $j\le t$: $[A'_j]^n_Q\equiv_n[A_j+\underline{D_j}]^n_Q$ ($2n$
      sequents). -/
      let Inv : ℕ → List (Sequent V) := fun j => BitSeq.eqSeqs
        (umodC qs.prod n (usumB (sumBlock qs.length) ((Ys j).map Sel')))
        (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((Ys j).map Sel))
          (BitSeq.ofNat (((Ys j).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n
      have hline : ∀ j i, j ≤ i → RealizesEach _ (H ∪ {S | ∃ j ≤ i, S ∈ Inv j}) (e + 64) _
          (BitSeq.eqSeqs
            (umodC qs.prod n (usumB (sumBlock qs.length) ((Ys j).map Sel')))
            (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((Ys j).map Sel))
              (BitSeq.ofNat (((Ys j).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) :=
        fun j i hji => (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨j, hji, hS⟩)
          (hmodb _ (hSL' (Ys j) (hsub j) (hYlen j)).lift_uadd)
          (hmodb _ (bounded_uadd_common (hSL (Ys j) (hsub j) (hYlen j)) (hC _)))).mono_depth
      /-- Base: the empty sum plus the constant $0$ is the empty sum. -/
      have hS0 : BitSeq.Bounded (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n K (e + 12) :=
        hSL [] (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
      have z0 : RealizesEach _ H (e + 64) 2
          (BitSeq.zeroSeqs (BitSeq.ofNat ((([] : List ℕ).map fun x =>
            CRT.crtMul qs x (d x)).sum % qs.prod) : BitSeq V) 0 n) :=
        RealizesEach.zeroSeqs fun i hi _ => Realizes.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot (W := 0) (by simp) hi).symm
      have uz := ((hZe (usumB (sumBlock qs.length) ([] : List (BitSeq V)))
        (BitSeq.ofNat ((([] : List ℕ).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)) n K
        (e + 12) hS0 (hC _)).apply (r := n) (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl)
        z0).left
      have h0 : RealizesEach _ H (e + 64) _ (Inv 0) :=
        (RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) uz.eqSeqs_symm hS0.lift_uadd
          (bounded_uadd_common hS0 (hC _)) hnM hKM (by omega : e + 12 + 7 + 11 ≤ e + 64)).of_eq (by
            change _ = BitSeq.eqSeqs
              (umodC qs.prod n (usumB (sumBlock qs.length) ((Ys 0).map Sel')))
              (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((Ys 0).map Sel))
                (BitSeq.ofNat (((Ys 0).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n
            rw [hY0]
            rfl)
      /-- Step ($j<t$, $L_{j+1}=(p,L_j)$): flat case distinction over the family of $p$; the
      magnitudes of $A_j$, $A'_j$; one step of the additivity in the decided case. -/
      have hstep' : ∀ j p, j < qs.length → p ∈ qs →
          RealizesEach _ (H ∪ {S | ∃ i ≤ j, S ∈ Inv i}) (e + 64) _ (BitSeq.eqSeqs
            (umodC qs.prod n (usumB (sumBlock qs.length) ((p :: Ys j).map Sel')))
            (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((p :: Ys j).map Sel))
              (BitSeq.ofNat (((p :: Ys j).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod))))
            n) := fun j p hj hp =>
        RealizesEach.by_cases_oneHot_decSeq (ρ p) ((hone p hp).mono_hyps Set.subset_union_left)
          (fun r hr => (hρ₁ p hp r hr).1) (hpos p hp) (hpM p hp) fun r hr hst =>
            have hcj : (Ys j).length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) :=
              (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hYlen j)) 1).trans hcst
            hSt (insert ([] ⟹ [ρ p r]) (H ∪ {S | ∃ i ≤ j, S ∈ Inv i})) qs ρ d p (Ys j) r n
              (2 * M₁ + 2) M₁ e (e + 64) _ _ _ _ hqs hp (hsub j)
              (by have := (hlen j).1; omega) hr hn2 hcst
              (hn ▸ two_mul_prod_le_two_pow_reconBits
                (List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)))
              (by omega) hbN (fun x hx => (hpM x hx).trans (by omega)) (by omega) (by omega) hρ₁
              hst
              (hB (insert ([] ⟹ [ρ p r]) (H ∪ {S | ∃ i ≤ j, S ∈ Inv i})) qs ρ (Ys j) n
                (2 * M₁ + 2) M₁ e (e + 64) _ hQ hpos (hsub j) (hYlen j) hn2 hcj (by omega) hbN
                (fun x hx => (hpM x hx).trans (by omega)) (by omega) hρ₁
                (fun x hx => (hone x hx).mono_hyps
                  (Set.subset_union_left.trans (Set.subset_insert _ _))))
              (hB (insert ([] ⟹ [ρ p r]) (H ∪ {S | ∃ i ≤ j, S ∈ Inv i})) qs
                (fun x => shiftInd x (d x) (ρ x)) (Ys j) n (2 * M₁ + 2) M₁ e (e + 64) _ hQ hpos
                (hsub j) (hYlen j) hn2 hcj (by omega) hbN
                (fun x hx => (hpM x hx).trans (by omega)) (by omega) hρ₁'
                (fun x hx => (hone' x hx).mono_hyps
                  (Set.subset_union_left.trans (Set.subset_insert _ _))))
              ((hline j j le_rfl).mono_hyps (Set.subset_insert _ _))
      have hstep : ∀ j < qs.length,
          RealizesEach _ (H ∪ {S | ∃ i ≤ j, S ∈ Inv i}) (e + 64) _ (Inv (j + 1)) := fun j hj => by
        obtain ⟨heq, hp⟩ := reconSuffix_succ (Ys := Ys) rfl hj
        exact (hstep' j ((Ys (j + 1)).headD default) hj hp).of_eq (by
          change _ = BitSeq.eqSeqs
            (umodC qs.prod n (usumB (sumBlock qs.length) ((Ys (j + 1)).map Sel')))
            (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((Ys (j + 1)).map Sel))
              (BitSeq.ofNat (((Ys (j + 1)).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod))))
            n
          conv_rhs => rw [heq])
      /-- The last invariant: $[R']^n_Q\equiv_n[R+\underline D]^n_Q$. -/
      have hQ' : RealizesEach _ (H ∪ {S | ∃ j ≤ qs.length, S ∈ Inv j}) (e + 64) _ (BitSeq.eqSeqs
          (umodC qs.prod n (usumB (sumBlock qs.length) (qs.map Sel')))
          (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (qs.map Sel))
            (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) :=
        (hline qs.length qs.length le_rfl).of_eq (by rw [hYm])
      have inv := RealizesEach.of_invariant Inv qs.length (ℓ := 2 * n)
        (fun j _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ'
      have inv' := inv.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show qs.length ≤ M₁ by omega)) _) _)
      /-- The end: $[R+\underline D]\equiv[[R]+[\underline D]]$ (addition modulo $Q$; the
      magnitude of $R$), and $[\underline D]\equiv_n\underline D$ because $D<Q$. -/
      have hDQ : (qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod < qs.prod :=
        Nat.mod_lt _ hQ
      have hBq := hB H qs ρ qs n (2 * M₁ + 2) M₁ e (e + 64) _ hQ hpos (fun _ h => h) le_rfl hn2
        hcst (by omega) hbN (fun x hx => (hpM x hx).trans (by omega)) (by omega) hρ₁ hone
      have zR := (hU H (usumB (sumBlock qs.length) (qs.map Sel)) (qs.length * (qs.prod - 1) + 1)
        0 n K (e + 12) (e + 64) _ hn2 (by omega) (Nat.two_pow_pos _) (by omega) (by omega)
        (hSL qs (fun _ h => h) le_rfl) hBq).left.left
      have zD : RealizesEach _ H (e + 64) 2 (BitSeq.zeroSeqs
          (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) : BitSeq V)
          (n - 2) n) :=
        RealizesEach.zeroSeqs fun i hi _ => Realizes.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot (lt_of_lt_of_le hDQ hQ2) hi).symm
      have uA := ((hAd qs.prod n (usumB (sumBlock qs.length) (qs.map Sel))
        (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)) K (e + 12) hQ hn2
        (hSL qs (fun _ h => h) le_rfl) (hC _)).of_le (d' := e + 64) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 2 * n) le_rfl
          (length_zeroSeqs_append_le _ _ (n - 2) n) (zR.append zD)
      have uI := ((hId qs.prod n
        (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) : BitSeq V) K
        (e + 12) hQ (lt_of_le_of_lt hQ2 hlt) (hC _)).of_le (d' := e + 64) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 1) le_rfl le_rfl
          (RealizesEach.single (reconUlt_ofNat_realizes (hyps := H) (D := e + 64)
            (by
              rw [Nat.mod_eq_of_lt (lt_trans hDQ (lt_of_le_of_lt hQ2 hlt)),
                Nat.mod_eq_of_lt (lt_of_le_of_lt hQ2 hlt)]
              exact hDQ) (by omega)))
      have hCu : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n
          (indUmodCSize M₁ (uaddSize n K)) (e + 12 + 7 + 10) := fun c =>
        (bounded_ofNat c n).mono_bdd (by unfold indUmodCSize; omega) (by omega)
      have cg := hGr H (umodC qs.prod n (usumB (sumBlock qs.length) (qs.map Sel)))
        (umodC qs.prod n (usumB (sumBlock qs.length) (qs.map Sel)))
        (umodC qs.prod n (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))
        (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)) n
        (indUmodCSize M₁ (uaddSize n K)) (e + 12 + 7 + 10) (e + 64) _ _
        (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd)
        (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd) (hmodb _ (hC _).lift_uadd)
        (hCu _) (by omega)
        (RealizesEach.eqSeqs_refl (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd)).mono_depth uI
      have cg' := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) cg
        (bounded_uadd_common (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd)
          (hmodb _ (hC _).lift_uadd))
        (bounded_uadd_common (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd) (hCu _)) hnM hKM
        (by omega : e + 12 + 7 + 10 + 7 + 11 ≤ e + 64)
      have fin := (inv'.eqSeqs_trans uA).eqSeqs_trans cg'
      have fin' := Law.Realized.of_concl_eq (L := reconShiftLaw qs ρ d) fin (by subst hn; rfl)
      subst hK
      simp only [Inv, Sel, Sel'] at fin'
      rw [hn] at fin'
      exact Law.Realized.of_le fin' le_rfl (by rw [← hn]; exact Nat.le_refl _)
    case hf => poly_bdd⟩

/-- The generator of `reconShiftLaw.pack`. -/
def reconShiftLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ) :
    List (Derivation V) :=
  (reconShiftLaw.pack τ κ).1 V qs ρ d

/-- `reconShiftLaw_derivable` with the generator named. -/
@[blueprint "uni:reconshiftlaw-realized"
  (statement := /-- The statement `reconShiftLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconShiftLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ)
      (M e : ℕ),
      CRT.IsBasis qs → (∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M ∧ (ρ q r).depth ≤ e) →
        (reconShiftLaw qs ρ d).Realized (reconShiftLaw.gen τ κ V qs ρ d) (e + 64)
          (c * ((reconParam qs + 1) * (M + 1)) ^ c) :=
  (reconShiftLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconShiftLaw_derivable`, from the pack. -/
theorem reconShiftLaw' : type_of% @TC0SubExp.ArithImpl.reconShiftLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconShiftLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V qs ρ d M e h1 h2
  exact (hc qs ρ d M e h1 h2).derivable

/-- `reconResIs_zero_decSeq` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack
without a constant. The proof is the proof of the library after renaming. -/
def reconResIs_zero_decSeq.pack :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (q r : ℕ) (U : BitSeq V) {D : ℕ},
        4 ≤ D →
          Realizes (ρ V q r U) hyps D (78 * 6 ^ 5) (decSeq (r = 0) (resIs q U 0 r))} :=
  ⟨_, by
    intro V hyps _ q r U D hD
    have hv : (modIs q r ([] : List (Formula V))).vars = [] := by
      have h := ofNatAdd_vars_of_subst (V := V) (modIs q r []) PEmpty.elim
      rwa [modIs_subst] at h
    exact Realizes.count_of_closed (C := resIs q U 0 r) hv (fun _ => false) (p := r = 0)
      (by
        change (modIs q r ([] : List (Formula V))).eval _ = true ↔ r = 0
        rw [eval_modIs, decide_eq_true_iff]
        simp [eq_comm])
      (reconResIs_zero_bdd q r U).1 ((reconResIs_zero_bdd q r U).2.trans hD) (by omega)⟩

/-- The generator of `reconResIs_zero_decSeq.pack`. -/
def reconResIs_zero_decSeq.gen (V : Type u) [DecidableEq V] (q r : ℕ) (U : BitSeq V) :
    Derivation V :=
  (reconResIs_zero_decSeq.pack).1 V q r U

/-- `reconResIs_zero_decSeq` with the generator named. -/
@[blueprint "uni:reconresis-zero-decseq-realized"
  (statement := /-- The statement `reconResIs\_zero\_decSeq` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconResIs_zero_decSeq_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (q r : ℕ) (U : BitSeq V) {D : ℕ},
      4 ≤ D →
        Realizes (reconResIs_zero_decSeq.gen V q r U) hyps D (78 * 6 ^ 5)
          (decSeq (r = 0) (resIs q U 0 r)) :=
  (reconResIs_zero_decSeq.pack).2

/-- The statement of the library, `reconResIs_zero_decSeq`, from the pack. -/
theorem reconResIs_zero_decSeq' : type_of% @TC0SubExp.ArithImpl.reconResIs_zero_decSeq.{u} := by
  classical
  intro V hyps q r U D hD
  exact ((reconResIs_zero_decSeq_realizes) q r U hD).derives

/-- `reconUnique_base_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def reconUnique_base.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (qs : List ℕ) (U : BitSeq V)
        (n N D : ℕ),
        CRT.IsBasis qs → 1 ≤ n → qs.prod < 2 ^ n → n ≤ N → reconParam qs ≤ N → 2 ^ n / qs.prod ≤ N →
        26 ≤ D →
          RealizesEach (ρ V qs U n) hyps D (c * (N + 1) ^ c)
            (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U 0) (umodC qs.prod n (BitSeq.take 0 U)) n)
    } :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, hLo⟩ := ultConstLowLaw_realized hτ
    obtain ⟨c₂, hId⟩ := umodIdLaw_realized hτ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ hyps qs U n N D hqs hn hQlt hnN
      hmN hKN hD => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=N$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = 0 + N := ⟨_, rfl⟩
      refine RealizesEach.mono_bounds ?core le_rfl
        ((hc n N 0 M₁ hnN hM₁.le).trans (le_of_eq (by rw [Nat.zero_add, Nat.mul_one])))
      have hQ := hqs.prod_pos
      have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
      have hKM : 2 ^ n / qs.prod ≤ M₁ := by omega
      have hT : ∀ i, BitSeq.take 0 U i = Formula.bot := fun i => (reconTake_bit U).2 (Nat.zero_le i)
      have bT : BitSeq.Bounded (BitSeq.take 0 U) n 1 1 := fun i _ => by
        rw [hT i]
        exact ⟨by seq_arith, by seq_arith⟩
      /-- The right-hand side: the truncation to $0$ bits is zero, hence below $Q$ and its own
      remainder. -/
      have zT : RealizesEach _ hyps D 2 (BitSeq.zeroSeqs (BitSeq.take 0 U) 0 n) :=
        RealizesEach.zeroSeqs fun i _ _ => Realizes.bot_nil.mono_depth.zero_congr (hT i).symm
      have hlow := (hLo (BitSeq.take 0 U) 0 qs.prod n 1 1 (by omega) hQlt bT).apply
        (r := n) (by omega) (reconLength_ultConstLow_hyps _ _ _ _) zT
      have uI := ((hId qs.prod n (BitSeq.take 0 U) 1 1 hQ hQlt bT).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 1) le_rfl le_rfl hlow
      /-- The left-hand side: evaluation of the formal reconstruction in the decided state. -/
      have hF : ∀ i < n, Realizes _ hyps D _ ([reconSeq qs (fun q => resIs q U 0) i] ⟹ []) :=
        fun i _ => (Realizes.decSeq_subst_on (U := ℕ × ℕ) (fun v => v.1 ∈ qs ∧ v.2 < v.1)
          (fun v => v.2 = 0) (fun v => resIs v.1 U 0 v.2)
          (reconSeq qs (fun q r => Formula.var (q, r)) i) (p := False) (M := 6) (e := 4)
          (N := indReconSeqSize M₁ 1) (k := 22)
          (fun θ₀ h₀ => (congrFun (reconSeq_subst θ₀ qs _) i).trans
            (congrFun (reconSeq_congr_fam qs fun q hq r hr =>
              (subst_var θ₀ _).trans (h₀ (q, r) ⟨hq, hr⟩)) i))
          (fun v _ => reconResIs_zero_decSeq_realizes v.1 v.2 U (by omega))
          (fun v _ => reconResIs_zero_bdd v.1 v.2 U)
          ((size_depth_reconSeq_le (ρ := fun q r => Formula.var (q, r)) (M := 1) (e := 0) hpos
            (by omega) fun q _ r _ => by simp).2 i) (by omega)
          (by rw [eval_reconSeq_zero hqs i]; simp)).of_decSeq_neg not_false
      have bF : ∀ i, (reconSeq qs (fun q => resIs q U 0) i).size ≤ indReconSeqSize M₁ 6 ∧
          (reconSeq qs (fun q => resIs q U 0) i).depth ≤ 4 + 22 :=
        (size_depth_reconSeq_le hpos (by omega) fun q _ r _ => reconResIs_zero_bdd q r U).2
      have fin : RealizesEach _ hyps D _ (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U 0)
          (umodC qs.prod n (BitSeq.take 0 U)) n) :=
        RealizesEach.eqSeqs fun i hi => RealizesEach.iffSeqs_of_false
          (M := indReconSeqSize M₁ 6 + indUmodCSize M₁ 1) (hF i hi)
          ((uI.eqSeqs_bit hi).iff_mp.cut_append_le (Γ₁ := [_]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
            (Realizes.bot_nil.mono_depth.zero_congr (hT i).symm))
          (bdd_mono (bF i))
          (bdd_mono (size_depth_umodC_le (m := M₁) bT le_rfl le_rfl (by omega) hKM i))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconUnique_base.pack`. -/
def reconUnique_base.gen (τ : TautFam) (V : Type u) [DecidableEq V] (qs : List ℕ) (U : BitSeq V)
    (n : ℕ) :
    List (Derivation V) :=
  (reconUnique_base.pack τ).1 V qs U n

/-- `reconUnique_base_derivesEach` with the generator named. -/
@[blueprint "uni:reconunique-base-realized"
  (statement := /-- The statement `reconUnique\_base\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUnique_base_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (qs : List ℕ) (U : BitSeq V)
      (n N D : ℕ),
      CRT.IsBasis qs → 1 ≤ n → qs.prod < 2 ^ n → n ≤ N → reconParam qs ≤ N → 2 ^ n / qs.prod ≤ N →
      26 ≤ D →
        RealizesEach (reconUnique_base.gen τ V qs U n) hyps D (c * (N + 1) ^ c)
          (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U 0) (umodC qs.prod n (BitSeq.take 0 U)) n)
              :=
  (reconUnique_base.pack τ).2 hτ

/-- The statement of the library, `reconUnique_base_derivesEach`, from the pack. -/
theorem reconUnique_base' : type_of% @TC0SubExp.ArithImpl.reconUnique_base_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := reconUnique_base_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps qs U n N D h1 h2 h3 h4 h5 h6 h7
  exact (hc hyps qs U n N D h1 h2 h3 h4 h5 h6 h7).derivesEach

/-- `reconUnique_stepFalse_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named:
a pack with a constant in front. The proof is the proof of the library after renaming. -/
def reconUnique_stepFalse.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → BitSeq V → ℕ → ℕ → Derivation V →
         List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (qs : List ℕ) (U : BitSeq V) (k n N M e D s₁ s₂ : ℕ),
        CRT.IsBasis qs → k < n → n ≤ N → reconParam qs ≤ N → 2 ^ n / qs.prod ≤ N → e + 26 ≤ D →
        BitSeq.Bounded U n M e → Realizes π₁ hyps D s₁ ([U k] ⟹ []) →
        RealizesEach π₂ hyps D s₂
          (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U)) n) →
          RealizesEach (ρ V qs U k n π₁ π₂) hyps D (c * ((N + 1) * (M + s₁ + s₂ + 1)) ^ c)
            (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U (k + 1))
              (umodC qs.prod n (BitSeq.take (k + 1) U)) n)} :=
  ⟨_, fun hτ => by
    obtain ⟨c₁, hStep⟩ := resStepLaw_realized hτ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ hyps qs U k n N M e D s₁ s₂
        hqs hk
      hnN hmN hKN hD hU h₁ h₂ => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=M+s_1+s_2+N$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + N := ⟨_, rfl⟩
      refine RealizesEach.mono_bounds ?core le_rfl (hc n N (M + s₁ + s₂) M₁ hnN hM₁.le)
      have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
      obtain ⟨-, -, hmemN, -⟩ := reconParam_bounds hpos
      have hpM : ∀ q ∈ qs, q ≤ M₁ := fun q hq => (hmemN q hq).trans (by omega)
      have hKM : 2 ^ n / qs.prod ≤ M₁ := by omega
      have hU₁ : BitSeq.Bounded U n M₁ e := hU.mono_bdd
      have h₁' := h₁.mono_bounds le_rfl (by omega : s₁ ≤ M₁)
      have hres : ∀ W, W ≤ n → ∀ q ∈ qs, ∀ r, (resIs q U W r).size ≤ indResIsSize M₁ M₁ ∧
          (resIs q U W r).depth ≤ e + 4 := fun W hW q hq r =>
        size_depth_resIs_le (hpos q hq) (hU₁.mono hW le_rfl le_rfl) (by omega) (hpM q hq) r
      have bT : ∀ j, BitSeq.Bounded (BitSeq.take j U) n (M₁ + 1) (e + 1) := fun j =>
        reconBounded_take hU₁ j
      /-- The prefix recurrence collapses: $([U]^{k+1}_q=r)\Leftrightarrow([U]^k_q=r)$. -/
      have hiff : ∀ q ∈ qs, ∀ r < q, RealizesEach _ hyps D _
          (Formula.iffSeqs (resIs q U (k + 1) r) (resIs q U k r)) := fun q hq r hr =>
        have hs : RealizesEach _ hyps D _ (BitSeq.eqSeqs (resIs q U (k + 1))
            (fun r => mux (U k) (resIs q U k ((r + q - 2 ^ k % q) % q)) (resIs q U k r)) q) :=
          ((hStep q U k M₁ e (hpos q hq) (hU₁.mono (by omega) le_rfl le_rfl)).of_le (d' := D)
            (by omega) (polyBound_mono (n' := 2 * M₁) (by have := hpM q hq; omega)
              le_rfl)).apply_nil rfl
        Law.realizes_step_of_abstract (hτ _) _ reconMuxFalseLaw_valid (k := 5) (by decide) _
          (reconMuxFalseLaw_subst (U k) (resIs q U (k + 1) r) (resIs q U k ((r + q - 2 ^ k % q) %
            q))
            (resIs q U k r))
          (reconUnique_mux_atoms (hpos q hq) (hpM q hq) (by omega) hk hU₁ r _)
          (by omega : e + 4 + 5 ≤ D) (RealizesEach.cons h₁' (hs.eqSeqs_bit hr))
      have s1 := RealizesEach.reconSeq_congr qs (n := n) (m := M₁) (M := indResIsSize M₁ M₁)
        (e := e + 4) (ρ := fun q => resIs q U (k + 1)) (ρ' := fun q => resIs q U k) hiff
        (fun q hq r _ => hres (k + 1) (by omega) q hq r) (fun q hq r _ => hres k (by omega) q hq r)
        hpos (by omega) (by omega : e + 4 + 22 ≤ D)
      /-- The truncations agree: $U^{<k+1}\equiv_nU^{<k}$. -/
      have t1 : RealizesEach _ hyps D _
          (BitSeq.eqSeqs (BitSeq.take (k + 1) U) (BitSeq.take k U) n) :=
        RealizesEach.eqSeqs fun i hi => RealizesEach.count_dichotomy (i = k)
          (fun h => (RealizesEach.iffSeqs_of_false (M := M₁ + 1) h₁' Realizes.bot_nil.mono_depth
            (bdd_mono (hU₁ k hk)) ⟨by seq_arith, by seq_arith⟩).of_eq (by
              rw [h, (reconTake_bit U).1 (Nat.lt_succ_self k), (reconTake_bit U).2 (le_refl k)]))
          (fun h => (RealizesEach.iffSeqs_refl_le (bdd_mono (M' := M₁ + 1) (e' := D)
            (bT k i hi))).of_eq (by rw [reconTake_succ_of_ne U h]))
      have t2 := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) t1 (bT (k + 1)) (bT k)
        (by omega) hKM (by omega : e + 1 + 11 ≤ D)
      have fin := (s1.eqSeqs_trans (h₂.mono_bounds le_rfl (by omega : s₂ ≤ M₁))).eqSeqs_trans
        t2.eqSeqs_symm
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconUnique_stepFalse.pack`. -/
def reconUnique_stepFalse.gen (τ : TautFam) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (U : BitSeq V) (k n : ℕ) (π₁ : Derivation V) (π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (reconUnique_stepFalse.pack τ).1 V qs U k n π₁ π₂

/-- `reconUnique_stepFalse_derivesEach` with the generator named. -/
@[blueprint "uni:reconunique-stepfalse-realized"
  (statement := /-- The statement `reconUnique\_stepFalse\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUnique_stepFalse_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (qs : List ℕ) (U : BitSeq V) (k n N M e D s₁ s₂ : ℕ),
      CRT.IsBasis qs → k < n → n ≤ N → reconParam qs ≤ N → 2 ^ n / qs.prod ≤ N → e + 26 ≤ D →
      BitSeq.Bounded U n M e → Realizes π₁ hyps D s₁ ([U k] ⟹ []) →
      RealizesEach π₂ hyps D s₂
        (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U)) n) →
        RealizesEach (reconUnique_stepFalse.gen τ V qs U k n π₁ π₂) hyps D
          (c * ((N + 1) * (M + s₁ + s₂ + 1)) ^ c)
          (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U (k + 1))
            (umodC qs.prod n (BitSeq.take (k + 1) U)) n) :=
  (reconUnique_stepFalse.pack τ).2 hτ

/-- The statement of the library, `reconUnique_stepFalse_derivesEach`, from the pack. -/
theorem reconUnique_stepFalse' : type_of%
    @TC0SubExp.ArithImpl.reconUnique_stepFalse_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := reconUnique_stepFalse_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps qs U k n N M e D s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨_, h8'⟩ := h8.exists_realizes
  obtain ⟨_, h9'⟩ := h9.exists_realizesEach
  exact (hc hyps qs U k n N M e D s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8' h9').derivesEach

/-- `reconUnique_stepTrue_derivesEach` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named:
a pack with a constant in front. The proof of the library after renaming; the hypotheses of the
additivity law are the realized indicator families, concatenated (`realizesEach_flatMap`). -/
def reconUnique_stepTrue.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → BitSeq V → ℕ → ℕ → Derivation V →
         List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (qs : List ℕ) (U : BitSeq V) (k n N M e D s₁ s₂ : ℕ),
        CRT.IsBasis qs → n = reconBits qs → k < Nat.clog 2 qs.prod → n ≤ N → reconParam qs ≤ N →
        2 ^ n / qs.prod ≤ N → e + 68 ≤ D → BitSeq.Bounded U n M e →
        Realizes π₁ hyps D s₁ ([] ⟹ [U k]) →
        RealizesEach π₂ hyps D s₂
          (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U)) n) →
          RealizesEach (ρ V qs U k n π₁ π₂) hyps D (c * ((N + 1) * (M + s₁ + s₂ + 1)) ^ c)
            (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U (k + 1))
              (umodC qs.prod n (BitSeq.take (k + 1) U)) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hStep⟩ := resStepLaw_realized hτ
    obtain ⟨c₂, hShift⟩ := reconShiftLaw_realized hτ hκ
    obtain ⟨c₃, hMo⟩ := modOneHotLaw_realized hτ
    obtain ⟨c₄, hGr⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨c₅, hAd⟩ := umodAddLaw_realized hτ hκ
    obtain ⟨c₆, hId⟩ := umodIdLaw_realized hτ
    obtain ⟨c₇, hDj⟩ := uaddDisjoint_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ _ hyps qs U k n N M e D s₁ s₂
        hqs hn
      hk hnN hmN hKN hD hU h₁ h₂ => ?main⟩
    case main =>
      /-- All sizes are expressed in $n$ and $M_1=M+s_1+s_2+N$. Notation: $F_k$ the
      reconstruction of the residues of the first $k$ bits, $V_k=U^{<k}$, $c=2^k<Q$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + N := ⟨_, rfl⟩
      refine RealizesEach.mono_bounds ?core le_rfl (hc n N (M + s₁ + s₂) M₁ hnN hM₁.le)
      have hQ := hqs.prod_pos
      have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
      obtain ⟨-, hlenN, hmemN, -⟩ := reconParam_bounds hpos
      have hpM : ∀ q ∈ qs, q ≤ M₁ := fun q hq => (hmemN q hq).trans (by omega)
      have hnM : n ≤ M₁ := by omega
      have hKM : 2 ^ n / qs.prod ≤ M₁ := by omega
      have hn2 : 2 ≤ n := hn ▸ two_le_reconBits qs
      have hkn : k + 2 ≤ n := by
        have : Nat.clog 2 qs.prod + 2 ≤ reconBits qs := by
          unfold reconBits
          omega
        omega
      have h2k : 2 ^ k < qs.prod := Nat.pow_lt_of_lt_clog hk
      have hQ2 : qs.prod ≤ 2 ^ (n - 2) := hn ▸ prod_le_two_pow_reconBits qs
      have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hQlt : qs.prod < 2 ^ n := lt_of_le_of_lt hQ2 hlt
      have hU₁ : BitSeq.Bounded U n M₁ e := hU.mono_bdd
      have h₁' := h₁.mono_bounds le_rfl (by omega : s₁ ≤ M₁)
      have hres : ∀ W, W ≤ n → ∀ q ∈ qs, ∀ r, (resIs q U W r).size ≤ indResIsSize M₁ M₁ ∧
          (resIs q U W r).depth ≤ e + 4 := fun W hW q hq r =>
        size_depth_resIs_le (hpos q hq) (hU₁.mono hW le_rfl le_rfl) (by omega) (hpM q hq) r
      have bT : ∀ j, BitSeq.Bounded (BitSeq.take j U) n (M₁ + 1) (e + 1) := fun j =>
        reconBounded_take hU₁ j
      have bc1 : BitSeq.Bounded (BitSeq.ofNat (2 ^ k) : BitSeq V) n (M₁ + 1) (e + 1) :=
        (bounded_ofNat _ n).mono_bdd
      /-- The residues are shifted: $([U]^{k+1}_q=r)\Leftrightarrow
      \bigl(([U]^k_q=\cdot)\oplus_q2^k\bigr)_r$. -/
      have hiff : ∀ q ∈ qs, ∀ r < q, RealizesEach _ hyps D _
          (Formula.iffSeqs (resIs q U (k + 1) r) (shiftInd q (2 ^ k) (resIs q U k) r)) :=
        fun q hq r hr =>
        have hs : RealizesEach _ hyps D _ (BitSeq.eqSeqs (resIs q U (k + 1))
            (fun r => mux (U k) (resIs q U k ((r + q - 2 ^ k % q) % q)) (resIs q U k r)) q) :=
          ((hStep q U k M₁ e (hpos q hq) (hU₁.mono (by omega) le_rfl le_rfl)).of_le (d' := D)
            (by omega) (polyBound_mono (n' := 2 * M₁) (by have := hpM q hq; omega)
              le_rfl)).apply_nil rfl
        Law.realizes_step_of_abstract (hτ _) _ reconMuxTrueLaw_valid (k := 5) (by decide) _
          (reconMuxTrueLaw_subst (U k) (resIs q U (k + 1) r) (resIs q U k ((r + q - 2 ^ k % q) % q))
            (resIs q U k r))
          (reconUnique_mux_atoms (hpos q hq) (hpM q hq) hnM (by omega) hU₁ r _)
          (by omega : e + 4 + 5 ≤ D) (RealizesEach.cons h₁' (hs.eqSeqs_bit hr))
      have s1 := RealizesEach.reconSeq_congr qs (n := n) (m := M₁) (M := indResIsSize M₁ M₁)
        (e := e + 4) (ρ := fun q => resIs q U (k + 1))
        (ρ' := fun q => shiftInd q (2 ^ k) (resIs q U k)) hiff
        (fun q hq r _ => hres (k + 1) (by omega) q hq r)
        (fun q hq r _ => hres k (by omega) q hq _) hpos (by omega) (by omega : e + 4 + 22 ≤ D)
      /-- The reconstruction is additive modulo $Q$ (the residue indicators are indicator
      families); the constant is $2^k$. -/
      have hlenk : ∀ q ∈ qs, (modList q U k).length + q ≤ M₁ * M₁ + M₁ := fun q hq => by
        have h1 := length_modList_le (hpos q hq) U k
        have h2 : k * (q - 1) ≤ M₁ * M₁ :=
          Nat.mul_le_mul (by omega) ((Nat.sub_le q 1).trans (hpM q hq))
        have := hpM q hq
        omega
      have honek : ∀ q ∈ qs, RealizesEach _ hyps D _ (oneHotSeqs (resIs q U k) q) := fun q hq =>
        ((hMo q (modList q U k) M₁ e (hpos q hq) (fun A hA => by
            obtain ⟨j, hj, rfl⟩ := mem_modList hA
            exact hU₁ j (by omega))).of_le (d' := D) (by omega)
          (polyBound_mono (n' := M₁ * M₁ + M₁) (hlenk q hq) le_rfl)).apply_nil rfl
      have s2 : RealizesEach _ hyps D _ (BitSeq.eqSeqs
          (reconSeq qs fun q => shiftInd q (2 ^ k) (resIs q U k))
          (umodC qs.prod n (uadd (reconSeq qs fun q => resIs q U k) (BitSeq.ofNat (2 ^ k))))
          n) :=
        (((hShift qs (fun q => resIs q U k) (fun _ => 2 ^ k) (indResIsSize M₁ M₁) (e + 4) hqs
          (fun q hq r _ => hres k (by omega) q hq r)).of_le (d' := D) (by omega)
          (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply (r := M₁ * (M₁ * M₁ + 1)) le_rfl
          ((length_flatMap_oneHotSeqs_le qs _ hpM).trans
            (Nat.mul_le_mul_right _ (by omega : qs.length ≤ M₁)))
          (realizesEach_flatMap qs fun q hq => honek q hq)).of_eq (by
            subst hn
            exact congrArg (fun c => BitSeq.eqSeqs
              (reconSeq qs fun q => shiftInd q (2 ^ k) (resIs q U k))
              (umodC qs.prod (reconBits qs)
                (uadd (reconSeq qs fun q => resIs q U k) (BitSeq.ofNat c))) (reconBits qs))
              (crtRecon_two_pow hqs h2k))
      /-- The invariant inside the sum: $[F_k+\underline c]\equiv[[V_k]+\underline c]$. -/
      obtain ⟨Mb, hMb⟩ : ∃ Mb, Mb = indReconSeqSize M₁ (indResIsSize M₁ M₁) +
          indUmodCSize M₁ (M₁ + 1) + 1 := ⟨_, rfl⟩
      have bF : BitSeq.Bounded (reconSeq qs fun q => resIs q U k) n Mb (e + 26) := fun j _ =>
        bdd_mono ((size_depth_reconSeq_le hpos (by omega : reconParam qs ≤ M₁)
          (fun q hq r _ => hres k (by omega) q hq r)).2 j)
      have bM : ∀ Z : BitSeq V, BitSeq.Bounded Z n (M₁ + 1) (e + 1) →
          BitSeq.Bounded (umodC qs.prod n Z) n (indUmodCSize M₁ (M₁ + 1)) (e + 1 + 10) :=
        fun Z hZ j _ => size_depth_umodC_le (m := M₁) hZ (by omega) (by omega) hnM hKM j
      have bUV : BitSeq.Bounded (umodC qs.prod n (BitSeq.take k U)) n Mb (e + 26) :=
        (bM _ (bT k)).mono_bdd
      have bC : BitSeq.Bounded (BitSeq.ofNat (2 ^ k) : BitSeq V) n Mb (e + 26) :=
        (bounded_ofNat _ n).mono_bdd
      have g3 := hGr hyps (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U))
        (BitSeq.ofNat (2 ^ k)) (BitSeq.ofNat (2 ^ k)) n Mb (e + 26) D _ _ bF bUV bC bC (by omega)
        (h₂.mono_bounds le_rfl (by omega : s₂ ≤ M₁)) (RealizesEach.eqSeqs_refl bC).mono_depth
      have s3 := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) g3
        (bounded_uadd_common bF bC) (bounded_uadd_common bUV bC) hnM hKM
        (by omega : e + 26 + 7 + 11 ≤ D)
      /-- Addition modulo $Q$: $[[V_k]+\underline c]\equiv[V_k+\underline c]$ ($c<Q$ is its own
      remainder). -/
      have zV : RealizesEach _ hyps D 2 (BitSeq.zeroSeqs (BitSeq.take k U) (n - 2) n) :=
        RealizesEach.zeroSeqs fun i hi _ => Realizes.bot_nil.mono_depth.zero_congr
          ((reconTake_bit U).2 (by omega : k ≤ i)).symm
      have zc : RealizesEach _ hyps D 2
          (BitSeq.zeroSeqs (BitSeq.ofNat (2 ^ k) : BitSeq V) (n - 2) n) :=
        RealizesEach.zeroSeqs fun i hi _ => Realizes.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot (lt_of_lt_of_le h2k hQ2) hi).symm
      have uA := ((hAd qs.prod n (BitSeq.take k U) (BitSeq.ofNat (2 ^ k)) (M₁ + 1) (e + 1) hQ hn2
        (bT k) bc1).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 2 * n) le_rfl
          (length_zeroSeqs_append_le _ _ (n - 2) n) (zV.append zc)
      have uI := ((hId qs.prod n (BitSeq.ofNat (2 ^ k) : BitSeq V) (M₁ + 1) (e + 1) hQ hQlt
        bc1).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 1) le_rfl le_rfl
          (RealizesEach.single (reconUlt_ofNat_realizes (hyps := hyps) (D := D)
            (by
              rw [Nat.mod_eq_of_lt (lt_trans h2k hQlt), Nat.mod_eq_of_lt hQlt]
              exact h2k) (by omega)))
      have bcu : BitSeq.Bounded (BitSeq.ofNat (2 ^ k) : BitSeq V) n
          (indUmodCSize M₁ (M₁ + 1)) (e + 1 + 10) :=
        (bounded_ofNat _ n).mono_bdd (by unfold indUmodCSize; omega) (by omega)
      have g4 := hGr hyps (umodC qs.prod n (BitSeq.take k U)) (umodC qs.prod n (BitSeq.take k U))
        (umodC qs.prod n (BitSeq.ofNat (2 ^ k))) (BitSeq.ofNat (2 ^ k)) n
        (indUmodCSize M₁ (M₁ + 1)) (e + 1 + 10) D _ _ (bM _ (bT k)) (bM _ (bT k)) (bM _ bc1) bcu
        (by omega) (RealizesEach.eqSeqs_refl (bM _ (bT k))).mono_depth uI
      have c4 := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) g4
        (bounded_uadd_common (bM _ (bT k)) (bM _ bc1)) (bounded_uadd_common (bM _ (bT k)) bcu)
        hnM hKM (by omega : e + 1 + 10 + 7 + 11 ≤ D)
      have s4 := (uA.eqSeqs_trans c4).eqSeqs_symm
      /-- Disjoint supports: $V_k+\underline c\equiv_nV_{k+1}$. -/
      have dj := (hDj hyps (BitSeq.take k U) (BitSeq.ofNat (2 ^ k)) (BitSeq.take (k + 1) U) n
        (M₁ + 1) (e + 1) D _ (bT k) bc1 (bT (k + 1)) (by omega)
        (fun i hi => RealizesEach.count_dichotomy (i < k)
          (fun h => (show RealizesEach _ hyps D _ (uaddDisjointSeqs (U i) Formula.bot (U i)) from
            (((derivableOfAbstract.pack τ _ _).2 (hτ _) uaddDisjointLeftLaw_valid (k := 3) (by
                decide)
              (uaddDisjointLeftLaw_subst (U i)) (bdd_vecCons (hU₁ i hi) bdd_vecEmpty)).apply_nil
                rfl).mono_bounds (by omega) le_rfl).of_eq (by
              rw [(reconTake_bit U).1 h, (reconTake_bit U).1 (Nat.lt_succ_of_lt h),
                reconOfNat_two_pow_of_ne (Nat.ne_of_lt h)]))
          (fun h => RealizesEach.count_dichotomy (i = k)
            (fun h' => (show RealizesEach _ hyps D _
                (uaddDisjointSeqs Formula.bot Formula.top (U k)) from
              Law.realizes_step_of_abstract (hτ _) _ reconBitTrueLaw_valid (k := 3) (by decide) _
                (reconBitTrueLaw_subst (U k)) (bdd_vecCons (hU₁ k (by omega)) bdd_vecEmpty)
                (by omega) (RealizesEach.single h₁')).of_eq (by
              rw [h', (reconTake_bit U).2 (le_refl k), (reconTake_bit U).1 (Nat.lt_succ_self k),
                reconOfNat_two_pow_self]))
            (fun h' => (show RealizesEach _ hyps D _
                (uaddDisjointSeqs (Formula.bot : Formula V) Formula.bot Formula.bot) from
              (((derivableOfAbstract.pack τ _ _).2 (hτ _) uaddDisjointLeftLaw_valid (k := 3) (by
                  decide)
                (uaddDisjointLeftLaw_subst (Formula.bot : Formula V))
                (bdd_vecCons (M := M₁ + 1) (e := e + 1) ⟨by seq_arith, by seq_arith⟩
                  bdd_vecEmpty)).apply_nil rfl).mono_bounds (by omega) le_rfl).of_eq (by
              rw [(reconTake_bit U).2 (by omega : k ≤ i), (reconTake_bit U).2 (by omega : k + 1 ≤
                  i),
                reconOfNat_two_pow_of_ne h']))))).left
      have s5 := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) dj
        (bounded_uadd_common (bT k) bc1) (bT (k + 1)).lift_uadd hnM hKM
        (by omega : e + 1 + 7 + 11 ≤ D)
      have fin := (((s1.eqSeqs_trans s2).eqSeqs_trans s3).eqSeqs_trans s4).eqSeqs_trans s5
      subst hMb
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `reconUnique_stepTrue.pack`. -/
def reconUnique_stepTrue.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (qs : List ℕ) (U : BitSeq V) (k n : ℕ) (π₁ : Derivation V) (π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (reconUnique_stepTrue.pack τ κ).1 V qs U k n π₁ π₂

/-- `reconUnique_stepTrue_derivesEach` with the generator named. -/
@[blueprint "uni:reconunique-steptrue-realized"
  (statement := /-- The statement `reconUnique\_stepTrue\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUnique_stepTrue_realizesEach {τ : TautFam} {κ : CarryFam.{u}}
    (hτ : ∀ q, IsTautGen (τ q)) (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : Derivation V} {π₂ : List (Derivation V)} [DecidableEq V]
      (hyps : Set (Sequent V)) (qs : List ℕ) (U : BitSeq V) (k n N M e D s₁ s₂ : ℕ),
      CRT.IsBasis qs → n = reconBits qs → k < Nat.clog 2 qs.prod → n ≤ N → reconParam qs ≤ N →
      2 ^ n / qs.prod ≤ N → e + 68 ≤ D → BitSeq.Bounded U n M e →
      Realizes π₁ hyps D s₁ ([] ⟹ [U k]) →
      RealizesEach π₂ hyps D s₂
        (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U)) n) →
        RealizesEach (reconUnique_stepTrue.gen τ κ V qs U k n π₁ π₂) hyps D
          (c * ((N + 1) * (M + s₁ + s₂ + 1)) ^ c)
          (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U (k + 1))
            (umodC qs.prod n (BitSeq.take (k + 1) U)) n) :=
  (reconUnique_stepTrue.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconUnique_stepTrue_derivesEach`, from the pack. -/
theorem reconUnique_stepTrue' : type_of% @TC0SubExp.ArithImpl.reconUnique_stepTrue_derivesEach.{u}
    := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconUnique_stepTrue_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps qs U k n N M e D s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨_, h9'⟩ := h9.exists_realizes
  obtain ⟨_, h10'⟩ := h10.exists_realizesEach
  exact (hc hyps qs U k n N M e D s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9' h10').derivesEach

/-- `reconUniqueLaw_derivable` (`ArithImpl/ProdLawsRecon.lean`) with the derivations named: a pack
with a constant in front. The proof of the library after renaming; the horizon and the number of
steps are put back into the generator at the end. -/
def reconUniqueLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → List ℕ → BitSeq V → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (U : BitSeq V) (M e : ℕ),
        CRT.IsBasis qs → BitSeq.Bounded U (reconBits qs) M e →
          (reconUniqueLaw qs U).Realized (ρ V qs U) (e + 72)
            (c * ((reconParam qs + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hBase⟩ := reconUnique_base_realizesEach hτ
    obtain ⟨c₂, hF⟩ := reconUnique_stepFalse_realizesEach hτ
    obtain ⟨c₃, hT⟩ := reconUnique_stepTrue_realizesEach hτ hκ
    obtain ⟨c₄, hId⟩ := umodIdLaw_realized hτ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ qs U M e hqs hU => ?main⟩
    case main =>
      /-- The horizon $n=n_{\mathbf q}$ and $n_0=\lceil\log_2Q\rceil$ are named; all sizes are
      expressed in $n$ and $M_1=M+N_{\mathbf q}$. Notation: $F_k$ the reconstruction of the
      residues of the first $k$ bits of $U$, $V_k=U^{<k}$. The derivation has depth $e+68$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = reconBits qs := ⟨_, rfl⟩
      obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = Nat.clog 2 qs.prod := ⟨_, rfl⟩
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + reconParam qs := ⟨_, rfl⟩
      have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
      obtain ⟨hnN, hlenN, hmemN, hQN⟩ := reconParam_bounds hpos
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (hn.le.trans hnN) hM₁.le)
      have hQ := hqs.prod_pos
      have hn2 : 2 ≤ n := hn ▸ two_le_reconBits qs
      have hQ2 : qs.prod ≤ 2 ^ (n - 2) := hn ▸ prod_le_two_pow_reconBits qs
      have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hQlt : qs.prod < 2 ^ n := lt_of_le_of_lt hQ2 hlt
      have hnM : n ≤ M₁ := (hn.le.trans hnN).trans (by omega)
      have hKM : 2 ^ n / qs.prod ≤ M₁ :=
        (hn ▸ hQN : 2 ^ n / qs.prod ≤ reconParam qs).trans (by omega)
      have hn₀n : n₀ + 2 ≤ n := by
        have : Nat.clog 2 qs.prod + 2 ≤ reconBits qs := by
          unfold reconBits
          omega
        omega
      have hU₁ : BitSeq.Bounded U n M₁ e := by
        rw [hn]
        exact hU.mono_bdd
      have bT : ∀ j, BitSeq.Bounded (BitSeq.take j U) n (M₁ + 1) (e + 1) := fun j =>
        reconBounded_take hU₁ j
      have hres : ∀ W, W ≤ n → ∀ q ∈ qs, ∀ r, (resIs q U W r).size ≤ indResIsSize M₁ M₁ ∧
          (resIs q U W r).depth ≤ e + 4 := fun W hW q hq r =>
        size_depth_resIs_le (hpos q hq) (hU₁.mono hW le_rfl le_rfl) (by omega)
          ((hmemN q hq).trans (by omega)) r
      obtain ⟨Mb, hMb⟩ : ∃ Mb, Mb = indReconSeqSize M₁ (indResIsSize M₁ M₁) +
          indUmodCSize M₁ (M₁ + 1) + M₁ + 1 := ⟨_, rfl⟩
      have bF : ∀ W, W ≤ n → BitSeq.Bounded (reconSeq qs fun q => resIs q U W) n Mb (e + 26) :=
        fun W hW j _ => bdd_mono ((size_depth_reconSeq_le hpos (by omega : reconParam qs ≤ M₁)
          (fun q hq r _ => hres W hW q hq r)).2 j)
      have bUV : ∀ Z : BitSeq V, BitSeq.Bounded Z n (M₁ + 1) (e + 1) →
          BitSeq.Bounded (umodC qs.prod n Z) n Mb (e + 26) := fun Z hZ j _ =>
        bdd_mono (size_depth_umodC_le (m := M₁) hZ (by omega) (by omega) hnM hKM j)
      let H : Set (Sequent V) := {H | H ∈ (reconUniqueLaw qs U).hyps}
      /-- The hypotheses of the law. -/
      have hzU : RealizesEach _ H (e + 72) _ (BitSeq.zeroSeqs U n₀ n) :=
        (RealizesEach.zeroSeqs_of_hyps (hyps := H)
          (fun P hP => by
            subst hn hn₀
            exact List.mem_append_left _ hP) (fun i _ hi => hU₁ i hi)).mono_depth
      have bult := size_depth_borrow_le (hU₁.mono_bdd (M' := M₁ + 1) (e' := e + 1))
        ((bounded_ofNat (V := V) qs.prod n).mono_bdd (M' := M₁ + 1) (e' := e + 1)) (le_refl n)
      have hult : Realizes _ H (e + 72) (carrySize n (M₁ + 1 + 1) + 1)
          ([] ⟹ [ult U (BitSeq.ofNat qs.prod) n]) :=
        Realizes.hyp_le
          (by
            subst hn
            exact List.mem_append_right _ (List.mem_singleton.2 rfl))
          (by
            have : (ult U (BitSeq.ofNat qs.prod) n).depth ≤ e + 1 + 4 := bult.2
            seq_arith)
          (by
            have : (ult U (BitSeq.ofNat qs.prod) n).size ≤ carrySize n (M₁ + 1 + 1) := bult.1
            seq_arith)
      /-- The invariant at $k\le n_0$: $F_k\equiv_n[V_k]^n_Q$ ($2n$ sequents). -/
      let Inv : ℕ → List (Sequent V) := fun k => BitSeq.eqSeqs
        (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U)) n
      have hline : ∀ k i, k ≤ i → k ≤ n → RealizesEach _ (H ∪ {S | ∃ j ≤ i, S ∈ Inv j}) (e + 72) _
          (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U))
            n) := fun k i hki hkn =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨k, hki, hS⟩) (bF k hkn)
          (bUV _ (bT k))).mono_depth
      /-- Base ($k=0$): both sides are zero. -/
      have h0 : RealizesEach _ H (e + 72) _ (Inv 0) :=
        hBase H qs U n M₁ (e + 72) hqs (by omega) hQlt hnM (by omega) hKM (by omega)
      /-- Step ($k<n_0$): one case distinction on the bit $U_k$. -/
      have hstep : ∀ k < n₀,
          RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 72) _ (Inv (k + 1)) := fun k hk =>
        RealizesEach.by_cases_hyp_le (U k) (M := M₁)
          (hT (insert ([] ⟹ [U k]) (H ∪ {S | ∃ j ≤ k, S ∈ Inv j})) qs U k n M₁ M₁ e (e + 72)
            (M₁ + 1) _ hqs hn (hn₀ ▸ hk) hnM (by omega) hKM (by omega) hU₁
            (Realizes.hyp_le (Set.mem_insert _ _)
              (by have := (hU₁ k (by omega)).2; seq_arith)
              (by have := (hU₁ k (by omega)).1; seq_arith))
            ((hline k k le_rfl (by omega)).mono_hyps (Set.subset_insert _ _)))
          (hF (insert ([U k] ⟹ []) (H ∪ {S | ∃ j ≤ k, S ∈ Inv j})) qs U k n M₁ M₁ e (e + 72)
            (M₁ + 1) _ hqs (by omega) hnM (by omega) hKM (by omega) hU₁
            (Realizes.hyp_le (Set.mem_insert _ _)
              (by have := (hU₁ k (by omega)).2; seq_arith)
              (by have := (hU₁ k (by omega)).1; seq_arith))
            ((hline k k le_rfl (by omega)).mono_hyps (Set.subset_insert _ _)))
          ⟨(hU₁ k (by omega)).1, (hU₁ k (by omega)).2.trans (by omega)⟩
      /-- The end: $V_{n_0}\equiv_nU$ (the high bits of $U$ are false), and $U<Q$ is its own
      remainder. -/
      have tE : RealizesEach _ (H ∪ {S | ∃ j ≤ n₀, S ∈ Inv j}) (e + 72) _
          (BitSeq.eqSeqs (BitSeq.take n₀ U) U n) :=
        RealizesEach.eqSeqs fun i hi => RealizesEach.count_dichotomy (i < n₀)
          (fun h => (RealizesEach.iffSeqs_refl_le (bdd_mono (M' := M₁ + 1) (e' := e + 72)
            (hU₁ i hi))).of_eq (by rw [(reconTake_bit U).1 h]))
          (fun h => (RealizesEach.iffSeqs_of_false (M := M₁ + 1) Realizes.bot_nil.mono_depth
            ((hzU.zeroSeqs_bit (by omega) hi).mono_hyps Set.subset_union_left)
            ⟨by seq_arith, by seq_arith⟩ (bdd_mono (hU₁ i hi))).of_eq (by
              rw [(reconTake_bit U).2 (by omega : n₀ ≤ i)]))
      have cE := RealizesEach.umodC_congr qs.prod (n' := n) (m := M₁) tE (bT n₀)
        (hU₁.mono_bdd (M' := M₁ + 1) (e' := e + 1)) hnM hKM (by omega : e + 1 + 11 ≤ e + 72)
      have uI := ((hId qs.prod n U M₁ e hQ hQlt hU₁).of_le (d' := e + 72) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 1) le_rfl le_rfl
          (RealizesEach.single (hult.mono_hyps
            (Set.subset_union_left (t := {S | ∃ j ≤ n₀, S ∈ Inv j}))))
      have hQ' := ((hline n₀ n₀ le_rfl (by omega)).eqSeqs_trans cE).eqSeqs_trans uI
      have fin := RealizesEach.of_invariant Inv n₀ (ℓ := 2 * n)
        (fun j _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ'
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show n₀ ≤ n by omega)) _) _)
      have fin'' := Law.Realized.of_concl_eq (L := reconUniqueLaw qs U) fin' (by
        subst hn hn₀
        rfl)
      subst hMb
      simp only [Inv] at fin''
      rw [hn₀, hn] at fin''
      exact Law.Realized.of_le fin'' le_rfl (by rw [← hn]; exact Nat.le_refl _)
    case hf => poly_bdd⟩

/-- The generator of `reconUniqueLaw.pack`. -/
def reconUniqueLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (qs : List ℕ)
    (U : BitSeq V) :
    List (Derivation V) :=
  (reconUniqueLaw.pack τ κ).1 V qs U

/-- `reconUniqueLaw_derivable` with the generator named. -/
@[blueprint "uni:reconuniquelaw-realized"
  (statement := /-- The statement `reconUniqueLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem reconUniqueLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (qs : List ℕ) (U : BitSeq V) (M e : ℕ),
      CRT.IsBasis qs → BitSeq.Bounded U (reconBits qs) M e →
        (reconUniqueLaw qs U).Realized (reconUniqueLaw.gen τ κ V qs U) (e + 72)
          (c * ((reconParam qs + 1) * (M + 1)) ^ c) :=
  (reconUniqueLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `reconUniqueLaw_derivable`, from the pack. -/
theorem reconUniqueLaw' : type_of% @TC0SubExp.ArithImpl.reconUniqueLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := reconUniqueLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V qs U M e h1 h2
  exact (hc qs U M e h1 h2).derivable

end ArithImpl

end TC0SubExp
