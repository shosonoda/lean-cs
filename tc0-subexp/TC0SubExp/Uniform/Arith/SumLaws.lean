import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.SumLaws
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.SumLawsUnsigned

/-!
# The derivations of `ArithImpl/SumLaws.lean` named

The twin of `TC0SubExp/ArithImpl/SumLaws.lean`: for every statement that produces a derivation, in
the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it; at the end the bundle
`sumLaws_realized` (one constant for the three laws of the package). Written by
`script/genpack2.py` and completed by hand.

Where the library proof works at a horizon that is a bound (`k + 3`, `k + 1`, `k + 2` for a size
horizon `k`), the realizer takes the horizon at a function of the data (`max n (m + B) + 3`,
`m + B' + 1`, `m + B + 2`) and the sizes are relaxed to `k` (`polyBound_mono`,
`sumSucc_congr_relax`). The hypotheses of the magnitude bound are realized as a family over the
inputs (`sumPair_usumHighLaw_hyps`, `realizesEach_flatMap`).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- The hypotheses of the magnitude bound for the lists of the parts of `m` interfaces, as a
family over the inputs (in the order of `posList`). -/
theorem sumPair_usumHighLaw_hyps {V : Type u} {m B : ℕ} (xs : Fin m → Interface V B)
    (b B' n : ℕ) :
    (usumHighLaw b (posList xs) B' n).hyps =
        (List.finRange m).reverse.flatMap (fun t => BitSeq.zeroSeqs (posPart (xs t)) B' n) ∧
      (usumHighLaw b (negList xs) B' n).hyps =
        (List.finRange m).reverse.flatMap (fun t => BitSeq.zeroSeqs (negPart (xs t)) B' n) := by
  constructor <;>
  simp only [usumHighLaw, posList, negList, List.ofFn_eq_map, ← List.map_reverse, List.flatMap_map]

/-- `sumI_pair_high_derivesEach` (`ArithImpl/SumLaws.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library; the horizon `k + 3` of the magnitude
bound is taken at `k = max n (m + B)` (a function of the data), and the hypotheses of the magnitude
bound are realized as a family over the inputs. -/
def sumI_pair_high.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (Fin m → Interface V B) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin m → Interface V B) (n k M e : ℕ),
        m + B ≤ k → n ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          RealizesEach (ρ V m B xs n) hyps (e + 48) (c * ((k + 1) * (M + 1)) ^ c)
            (BitSeq.zeroSeqs (usumB (sumBlock m) (posList xs)) (B + Nat.clog 2 (m + 1)) n ++
              BitSeq.zeroSeqs (usumB (sumBlock m) (negList xs)) (B + Nat.clog 2 (m + 1)) n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := partsHighLaw_realized.{u} hτ
    obtain ⟨c₂, h₂⟩ := usumHighLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} _ hyps xs n k M e hk hn hx hxd =>
      RealizesEach.mono_bounds ?core le_rfl
        ((hc (max n (m + B)) M).trans (polyBound_mono (by omega) le_rfl))⟩
    case core =>
      /-- The horizon of the magnitude bound is $H=K+3$, $K=\max(n,m+B)$ (a function of the data);
      the sizes are written in $K$. -/
      obtain ⟨K, hK⟩ : ∃ K, K = max n (m + B) := ⟨_, rfl⟩
      rw [← hK]
      have hL := clog_succ_le m
      have hb1 := one_le_sumBlock m
      have hb2 := le_two_pow_sumBlock m
      have hlen := length_posList xs
      have ph : ∀ t, RealizesEach (partsHighLaw.gen τ V B (xs t) (max n (m + B) + 3)) hyps
          (e + 2 + 46) (c₁ * ((K + 3 + 1) * (M + 1)) ^ c₁)
          (BitSeq.zeroSeqs (posPart (xs t)) B (max n (m + B) + 3) ++
            BitSeq.zeroSeqs (negPart (xs t)) B (max n (m + B) + 3)) := fun t =>
        ((h₁ (xs t) (max n (m + B) + 3) M e (hx t) (hxd t)).apply_nil rfl).mono_bounds (by omega)
          (polyBound_mono (by omega) le_rfl)
      have hp := realizesEach_flatMap (List.finRange m).reverse fun t _ => (ph t).left
      rw [← (sumPair_usumHighLaw_hyps xs (sumBlock m) B (max n (m + B) + 3)).1] at hp
      have hq := realizesEach_flatMap (List.finRange m).reverse fun t _ => (ph t).right
      rw [← (sumPair_usumHighLaw_hyps xs (sumBlock m) B (max n (m + B) + 3)).2] at hq
      have zp := ((h₂ (sumBlock m) (posList xs) B (max n (m + B) + 3) (2 * M + 2) (e + 2) hb1
        (by rw [hlen.1]; exact hb2) (by rw [hlen.1]; omega)
        (sumRep_bounded_of_mem_posList hx hxd _)).of_le le_rfl
          (polyBound_mono (n' := 4 * K + 5)
            (by rw [hlen.1]; have := sumRep_high_horizon_le m K (by omega); omega) le_rfl)).apply
            (r := K * (K + 3)) le_rfl
            ((sumRep_length_usumHighLaw_hyps _ _ _ _).trans
              (Nat.mul_le_mul (by rw [hlen.1]; omega) (by omega))) hp
      have zn := ((h₂ (sumBlock m) (negList xs) B (max n (m + B) + 3) (2 * M + 2) (e + 2) hb1
        (by rw [hlen.2]; exact hb2) (by rw [hlen.2]; omega)
        (sumRep_bounded_of_mem_negList hx hxd _)).of_le le_rfl
          (polyBound_mono (n' := 4 * K + 5)
            (by rw [hlen.2]; have := sumRep_high_horizon_le m K (by omega); omega) le_rfl)).apply
            (r := K * (K + 3)) le_rfl
            ((sumRep_length_usumHighLaw_hyps _ _ _ _).trans
              (Nat.mul_le_mul (by rw [hlen.2]; omega) (by omega))) hq
      rw [(sumRep_usumHighLaw_concl xs _ _).1] at zp
      rw [(sumRep_usumHighLaw_concl xs _ _).2] at zn
      have fin := ((zp.zeroSeqs_mono le_rfl (by omega : n ≤ max n (m + B) + 3)).append
        (zn.zeroSeqs_mono le_rfl (by omega : n ≤ max n (m + B) + 3))).mono_depth (d' := e + 48)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `sumI_pair_high.pack`. -/
def sumI_pair_high.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B : ℕ)
    (xs : Fin m → Interface V B) (n : ℕ) :
    List (Derivation V) :=
  (sumI_pair_high.pack τ κ).1 V m B xs n

/-- `sumI_pair_high_derivesEach` with the generator named. -/
@[blueprint "uni:sumi-pair-high-realized"
  (statement := /-- The statement `sumI\_pair\_high\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem sumI_pair_high_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin m → Interface V B) (n k M e : ℕ),
      m + B ≤ k → n ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        RealizesEach (sumI_pair_high.gen τ κ V m B xs n) hyps (e + 48) (c * ((k + 1) * (M + 1)) ^ c)
          (BitSeq.zeroSeqs (usumB (sumBlock m) (posList xs)) (B + Nat.clog 2 (m + 1)) n ++
            BitSeq.zeroSeqs (usumB (sumBlock m) (negList xs)) (B + Nat.clog 2 (m + 1)) n) :=
  (sumI_pair_high.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumI_pair_high_derivesEach`, from the pack. -/
theorem sumI_pair_high' : type_of% @TC0SubExp.ArithImpl.sumI_pair_high_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := sumI_pair_high_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V m B hyps xs n k M e h1 h2 h3 h4
  exact (hc hyps xs n k M e h1 h2 h3 h4).derivesEach

/-- `sumRepLaw_derivable` (`ArithImpl/SumLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def sumRepLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (Fin m → Interface V B) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (xs : Fin m → Interface V B) (n M e : ℕ),
        (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          (sumRepLaw xs n).Realized (ρ V m B xs n) (e + 50) (c * ((n + m + B + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumI_pair_high_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := normRepLaw_derivable_of_le_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} _ xs n M e hx hxd => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $k=n+m+B$; $W=B+\lceil\log_2(m+1)\rceil\le k$. -/
      obtain ⟨k, hk⟩ : ∃ k, k = n + m + B := ⟨_, rfl⟩
      rw [← hk]
      refine Law.Realized.of_le ?core le_rfl (hc k M)
      have hL := clog_succ_le m
      have hb := two_pow_sumBlock_le m
      /-- $P=\mathrm{usum}_b(x_t^+)$ and $N=\mathrm{usum}_b(x_t^-)$ are
      $(k,\mathrm{sumRepSize}(k,M),e+13)$-bounded and vanish from $W$ on (depth $e+48$). -/
      have bP := sumRep_bounded_usumB_posList hx hxd (b := sumBlock m) (n := k) (by omega)
        (by omega)
      have bN := sumRep_bounded_usumB_negList hx hxd (b := sumBlock m) (n := k) (by omega)
        (by omega)
      have hz := h₁ {H | H ∈ (sumRepLaw xs n).hyps} xs n k M e (by omega) (by omega) hx hxd
      /-- The normal form $\mathrm{norm}_W(P,N)$ represents $(P,N)$ modulo $2^n$ (depth
      $(e+13)+28$). -/
      have rep := (h₂ _ _ (B + Nat.clog 2 (m + 1)) n k _ (e + 13) (by omega) (by omega) bP
        bN).apply (r := 2 * k) (by omega) ((length_normRepLaw_hyps _ _ _ _).trans (by omega)) hz
      have fin : (sumRepLaw xs n).Realized _ (e + 50) _ := rep.mono_depth
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `sumRepLaw.pack`. -/
def sumRepLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B : ℕ)
    (xs : Fin m → Interface V B) (n : ℕ) :
    List (Derivation V) :=
  (sumRepLaw.pack τ κ).1 V m B xs n

/-- `sumRepLaw_derivable` with the generator named. -/
@[blueprint "uni:sumreplaw-realized"
  (statement := /-- The statement `sumRepLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem sumRepLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (xs : Fin m → Interface V B) (n M e : ℕ),
      (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        (sumRepLaw xs n).Realized (sumRepLaw.gen τ κ V m B xs n) (e + 50)
          (c * ((n + m + B + 1) * (M + 1)) ^ c) :=
  (sumRepLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumRepLaw_derivable`, from the pack. -/
theorem sumRepLaw' : type_of% @TC0SubExp.ArithImpl.sumRepLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := sumRepLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V m B xs n M e h1 h2
  exact (hc xs n M e h1 h2).derivable

/-- `sumI_can_derives` (`ArithImpl/SumLaws.lean`) with the derivations named: a pack with a constant
in front. The proof is the proof of the library after renaming. -/
def sumI_can.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (Fin m → Interface V B) →
         Derivation V //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin m → Interface V B) (k M e : ℕ),
        m + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          Realizes (ρ V m B xs) hyps (e + 31) (c * ((k + 1) * (M + 1)) ^ c) (sumI xs).canSeq} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := normCanLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} _ hyps xs k M e hk hx hxd =>
      Realizes.mono_bounds ?core le_rfl (hc k M)⟩
    case core =>
      /-- The sum is the normal form at the width $W=B+\lceil\log_2(m+1)\rceil\le k$ of the
      unsigned sums $P,N$ of the parts, which are $(k,\mathrm{sumRepSize}(k,M),e+13)$-bounded:
      `normCanLaw` at depth $(e+13)+18$. -/
      have hL := clog_succ_le m
      have hb := two_pow_sumBlock_le m
      have hW : B + Nat.clog 2 (m + 1) ≤ k := by omega
      have bP := (sumRep_bounded_usumB_posList hx hxd (b := sumBlock m) (n := k) (by omega)
        (by omega)).mono hW le_rfl le_rfl
      have bN := (sumRep_bounded_usumB_negList hx hxd (b := sumBlock m) (n := k) (by omega)
        (by omega)).mono hW le_rfl le_rfl
      have fin : Realizes _ hyps (e + 31) _ (sumI xs).canSeq :=
        ((((h₁ _ _ (B + Nat.clog 2 (m + 1)) _ (e + 13) bP bN).of_le le_rfl
          (polyBound_mono (n' := k) hW le_rfl)).apply_nil rfl).mono_depth (d' := e + 31)).head
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `sumI_can.pack`. -/
def sumI_can.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B : ℕ)
    (xs : Fin m → Interface V B) :
    Derivation V :=
  (sumI_can.pack τ κ).1 V m B xs

/-- `sumI_can_derives` with the generator named. -/
@[blueprint "uni:sumi-can-realized"
  (statement := /-- The statement `sumI\_can\_derives` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem sumI_can_realizes {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin m → Interface V B) (k M e : ℕ),
      m + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        Realizes (sumI_can.gen τ κ V m B xs) hyps (e + 31) (c * ((k + 1) * (M + 1)) ^ c)
          (sumI xs).canSeq :=
  (sumI_can.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumI_can_derives`, from the pack. -/
theorem sumI_can' : type_of% @TC0SubExp.ArithImpl.sumI_can_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := sumI_can_realizes hτ hκ
  refine ⟨c, ?_⟩
  intro V m B hyps xs k M e h1 h2 h3
  exact (hc hyps xs k M e h1 h2 h3).derives

/-- `sumCanLaw_derivable` (`ArithImpl/SumLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def sumCanLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (m : ℕ) → (B : ℕ) →
         List
           (Derivation (lawVarOf ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B)))
           //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (m B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).Realized (ρ m B) sumD₀
            (c * (m + B) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumI_can_realizes hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
    case main =>
      /-- All sizes are expressed in $k=m+B\ge1$. The formal inputs have size $B+1\le k+1$ and
      depth $0$: depth $31\le d_0$. -/
      obtain ⟨k, hk⟩ : ∃ k, k = m + B := ⟨_, rfl⟩
      rw [← hk]
      refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).hyps}
        (fun t : Fin m => (ArithVar.input t : Interface (ArithVar m B) B)) k (k + 1) 0 (by omega)
        (fun t => (depth_size_input t).2.le.trans (by omega)) (fun t => (depth_size_input t).1.le)
      have fin := Law.Realized.of_concl_eq
        ((RealizesEach.single key).mono_depth (d' := sumD₀) (by decide)) (sumCanLaw_concl m B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `sumCanLaw.pack`. -/
def sumCanLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (m B : ℕ) :
    List (Derivation
      (lawVarOf ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B))) :=
  (sumCanLaw.pack τ κ).1 m B

/-- `sumCanLaw_derivable` with the generator named. -/
@[blueprint "uni:sumcanlaw-realized"
  (statement := /-- The statement `sumCanLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem sumCanLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (m B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).Realized
          (sumCanLaw.gen τ κ m B) sumD₀ (c * (m + B) ^ c) :=
  (sumCanLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumCanLaw_derivable`, from the pack. -/
theorem sumCanLaw' : type_of% @TC0SubExp.ArithImpl.sumCanLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := sumCanLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro m B h1
  exact (hc m B h1).derivable

/-- `sumI_pad_derivesEach` (`ArithImpl/SumLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library; the horizon is taken at
`m + B' + 1`, a function of the data, and the sizes are relaxed to `k` at the end. -/
def sumI_pad.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (B' : ℕ) → (Fin m → Interface V B) →
         B ≤ B' → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ),
        m + B' ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          RealizesEach (ρ V m B B' xs h) hyps (e + 61) (c * ((k + 1) * (M + 1)) ^ c)
            (sumI (fun t => (xs t).pad h) ≐ sumI xs)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumI_pair_high_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := normI_eq_normI_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B B'} _ hyps xs h k M e hk hx hxd =>
      RealizesEach.mono_bounds ?core le_rfl ((hc (m + B') M).trans (polyBound_mono hk le_rfl))⟩
    case core =>
      /-- Both sides are normal forms of the same pair $(P,N)$ of the unsigned sums of the
      parts, at the widths $B'+L$ and $B+L$, $L=\lceil\log_2(m+1)\rceil\le m$; the horizon is
      $K+1$, $K=m+B'$ (a function of the data; the sizes are written in $K$), and $P,N$ are
      $(K+1,\mathrm{sumRepSize}(K+1,M),e+13)$-bounded. -/
      obtain ⟨K, hK⟩ : ∃ K, K = m + B' := ⟨_, rfl⟩
      rw [← hK]
      have hL := clog_succ_le m
      have hb := two_pow_sumBlock_le m
      have bP₀ := sumRep_bounded_usumB_posList hx hxd (b := sumBlock m) (n := K + 1) (by omega)
        (by omega)
      have bN₀ := sumRep_bounded_usumB_negList hx hxd (b := sumBlock m) (n := K + 1) (by omega)
        (by omega)
      have bP := bP₀.mono (n' := m + B' + 1) (by omega) le_rfl le_rfl
      have bN := bN₀.mono (n' := m + B' + 1) (by omega) le_rfl le_rfl
      /-- $P,N$ vanish from $B+L$ on (hence from $B'+L$ on); $P+N\equiv P+N$. -/
      have hz := (h₁ hyps xs (m + B' + 1) (K + 1) M e (by omega) (by omega) hx hxd).mono_depth
        (d' := e + 13 + 48)
      have hrefl := (RealizesEach.eqSeqs_refl (hyps := hyps)
        ((bounded_uadd bP₀ bN₀).mono (n' := m + B' + 1) (by omega) le_rfl le_rfl)).mono_depth
          (d' := e + 13 + 48)
      have key := (h₂ hyps _ _ _ _ (m + B' + 1) _ (e + 13) _ _ _ (W := B' + Nat.clog 2 (m + 1))
        (W' := B + Nat.clog 2 (m + 1)) (by omega) bP bN bP bN
        (hz.zeroSeqs_append_mono (by omega) le_rfl) hz hrefl).mono_bounds le_rfl
          (polyBound_mono (n' := K + 1) (by omega) le_rfl)
      have fin : RealizesEach _ hyps (e + 61) _ (sumI (fun t => (xs t).pad h) ≐ sumI xs) := (by
        rw [sumI_pad_eq]
        exact key.mono_depth)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `sumI_pad.pack`. -/
def sumI_pad.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B B' : ℕ)
    (xs : Fin m → Interface V B) (h : B ≤ B') :
    List (Derivation V) :=
  (sumI_pad.pack τ κ).1 V m B B' xs h

/-- `sumI_pad_derivesEach` with the generator named. -/
@[blueprint "uni:sumi-pad-realized"
  (statement := /-- The statement `sumI\_pad\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem sumI_pad_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ),
      m + B' ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        RealizesEach (sumI_pad.gen τ κ V m B B' xs h) hyps (e + 61) (c * ((k + 1) * (M + 1)) ^ c)
          (sumI (fun t => (xs t).pad h) ≐ sumI xs) :=
  (sumI_pad.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumI_pad_derivesEach`, from the pack. -/
theorem sumI_pad' : type_of% @TC0SubExp.ArithImpl.sumI_pad_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := sumI_pad_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V m B B' hyps xs h k M e h1 h2 h3
  exact (hc hyps xs h k M e h1 h2 h3).derivesEach

/-- `sumPaddingLaw_derivable` (`ArithImpl/SumLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def sumPaddingLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (m : ℕ) → (B : ℕ) → (B' : ℕ) → (h : B ≤ B') →
         List
           (Derivation
             (lawVarOf ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h)))
           //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (m B B' : ℕ) (h : B ≤ B'),
        1 ≤ B →
          ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).Realized
            (ρ m B B' h) sumD₀ (c * (m + B') ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumI_pad_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B B' h hB => ?main⟩
    case main =>
      /-- All sizes are expressed in $k=m+B'\ge1$. The formal inputs have size $B+1\le k+1$ and
      depth $0$: depth $61\le d_0$. -/
      obtain ⟨k, hk⟩ : ∃ k, k = m + B' := ⟨_, rfl⟩
      rw [← hk]
      refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).hyps}
        (fun t : Fin m => (ArithVar.input t : Interface (ArithVar m B) B)) h k (k + 1) 0 (by omega)
        (fun t => (depth_size_input t).2.le.trans (by omega)) (fun t => (depth_size_input t).1.le)
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := sumD₀) (by decide))
        (sumPaddingLaw_concl m B B' h)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `sumPaddingLaw.pack`. -/
def sumPaddingLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (m B B' : ℕ) (h : B ≤ B') :
    List (Derivation
      (lawVarOf ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h))) :=
  (sumPaddingLaw.pack τ κ).1 m B B' h

/-- `sumPaddingLaw_derivable` with the generator named. -/
@[blueprint "uni:sumpaddinglaw-realized"
  (statement := /-- The statement `sumPaddingLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem sumPaddingLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (m B B' : ℕ) (h : B ≤ B'),
      1 ≤ B →
        ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).Realized
          (sumPaddingLaw.gen τ κ m B B' h) sumD₀ (c * (m + B') ^ c) :=
  (sumPaddingLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumPaddingLaw_derivable`, from the pack. -/
theorem sumPaddingLaw' : type_of% @TC0SubExp.ArithImpl.sumPaddingLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := sumPaddingLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro m B B' h h1
  exact (hc m B B' h h1).derivable

/-- The size of the congruence of addition (`uaddCongr_realizesEach`) is monotone in the
horizon. -/
theorem sumSucc_congr_relax {V : Type u} {πs : List (Derivation V)} {hyps : Set (Sequent V)}
    {Ps : List (Sequent V)} {d n n' s c M : ℕ}
    (h : RealizesEach πs hyps d (4 * n * s + c * ((n + 1) * (M + 1)) ^ c) Ps) (hn : n ≤ n') :
    RealizesEach πs hyps d (4 * n' * s + c * ((n' + 1) * (M + 1)) ^ c) Ps :=
  h.mono_bounds le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)) (polyBound_mono hn le_rfl))

/-- `sumI_succ_derivesEach` (`ArithImpl/SumLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library; the horizon is taken at
`m + B + 2`, a function of the data, and the sizes are written in `m + B`. -/
def sumI_succ.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → (m : ℕ) → (B : ℕ) → (Fin (m + 1) → Interface V B) →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
        (xs : Fin (m + 1) → Interface V B) (k M e : ℕ),
        m + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
          RealizesEach (ρ V m B xs) hyps (e + 80) (c * ((k + 1) * (M + 1)) ^ c)
            (sumI xs ≐ addI
              ((sumI fun t : Fin m => xs t.castSucc).pad (le_max_left (B + Nat.clog 2 (m + 1)) B))
              ((xs (Fin.last m)).pad (le_max_right (B + Nat.clog 2 (m + 1)) B)))} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumI_pair_high_realizesEach hτ hκ
    obtain ⟨c₂, h₂⟩ := sumParts_high_realizesEach hτ hκ
    obtain ⟨c₃, h₃⟩ := normI_eq_normI_realizesEach hτ hκ
    obtain ⟨c₄, h₄⟩ := usumConsLaw_realized hτ hκ
    obtain ⟨c₅, h₅⟩ := usumBlockLaw_realized hτ hκ
    obtain ⟨c₆, h₆⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨c₇, h₇⟩ := sumRepLaw_realized hτ hκ
    obtain ⟨c₈, h₈⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₉, h₉⟩ := pairAddLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} _ hyps xs k M e hk hx hxd =>
      RealizesEach.mono_bounds ?core le_rfl
        ((hc (m + B) M).trans (polyBound_mono (n := m + B) hk le_rfl))⟩
    case core =>
      /-- Notation: $y_t=x_t$ ($t<m$) are the first $m$ inputs and $z=x_m$ the last one;
      $b=b(m)$, $b'=b(m+1)$; $P=\mathrm{usum}_b(y_t^+)$, $N=\mathrm{usum}_b(y_t^-)$,
      $u=\mathsf{Sum}_m(\vec y)=\mathrm{norm}_{B+L}(P,N)$, $L=\lceil\log_2(m+1)\rceil$;
      $P'=\mathrm{usum}_{b'}(z^+,y_t^+)$, $N'=\mathrm{usum}_{b'}(z^-,y_t^-)$. The two sides are the
      normal forms of $(P',N')$ at the width $B+\lceil\log_2(m+2)\rceil$ and of
      $(u^++z^+,u^-+z^-)$ at the width $\max(B+L,B)+1$; the horizon is $n=m+B+2$ (a function
      of the data), and the sizes are written in $K=m+B$. -/
      obtain ⟨K, hK⟩ : ∃ K, K = m + B := ⟨_, rfl⟩
      rw [← hK]
      obtain ⟨n, hn⟩ : ∃ n, n = m + B + 2 := ⟨_, rfl⟩
      obtain ⟨ys, hys⟩ : ∃ ys : Fin m → Interface V B, ys = fun t => xs t.castSucc := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z : Interface V B, z = xs (Fin.last m) := ⟨_, rfl⟩
      have ePs : posList xs = posPart z :: posList ys := by
        rw [hys, hz]
        exact (posList_succ xs).1
      have eNs : negList xs = negPart z :: negList ys := by
        rw [hys, hz]
        exact (posList_succ xs).2
      have hy : ∀ t, (ys t).size ≤ M := fun t => by
        rw [hys]
        exact hx _
      have hyd : ∀ t, (ys t).depth ≤ e := fun t => by
        rw [hys]
        exact hxd _
      have hzs : z.size ≤ M := by
        rw [hz]
        exact hx _
      have hzd : z.depth ≤ e := by
        rw [hz]
        exact hxd _
      have hb1 := one_le_sumBlock m
      have hb2 := le_two_pow_sumBlock m
      have hb3 := two_pow_sumBlock_le m
      have hb1' := one_le_sumBlock (m + 1)
      have hb2' := le_two_pow_sumBlock (m + 1)
      have hb3' := two_pow_sumBlock_le (m + 1)
      have hlen := length_posList ys
      have mo : ∀ {X : BitSeq V} {M' e' : ℕ}, BitSeq.Bounded X (K + 2) M' e' →
          BitSeq.Bounded X n M' e' := fun h => h.mono (by omega) le_rfl le_rfl
      /-- Level A (size $\le\mathrm{sumSuccSize}(K+2,M)$, depth $\le e+25$), at the horizon
      $K+2$ and restricted to $n$: $P,N$; the sums $Q=\mathrm{usum}_{b'}(y_t^+)$,
      $Q^-=\mathrm{usum}_{b'}(y_t^-)$; $P',N'$; the parts of $u$ and of $z$. -/
      have aP₀ := sumSucc_bounded_usumB_posList hy hyd (b := sumBlock m) (n := K + 2) (by omega)
        (by omega)
      have aN₀ := sumSucc_bounded_usumB_negList hy hyd (b := sumBlock m) (n := K + 2) (by omega)
        (by omega)
      have aQ₀ := sumSucc_bounded_usumB_posList hy hyd (b := sumBlock (m + 1)) (n := K + 2)
        (by omega) (by omega)
      have aQn₀ := sumSucc_bounded_usumB_negList hy hyd (b := sumBlock (m + 1)) (n := K + 2)
        (by omega) (by omega)
      have aP'₀ := sumSucc_bounded_usumB_posList hx hxd (b := sumBlock (m + 1)) (n := K + 2)
        (by omega) (by omega)
      have aN'₀ := sumSucc_bounded_usumB_negList hx hxd (b := sumBlock (m + 1)) (n := K + 2)
        (by omega) (by omega)
      have aup₀ := sumSucc_bounded_posPart_sumI hy hyd (n := K + 2) (by omega)
      have aun₀ := sumSucc_bounded_negPart_sumI hy hyd (n := K + 2) (by omega)
      have azp₀ := sumSucc_bounded_posPart hzs hzd (K + 2)
      have azn₀ := sumSucc_bounded_negPart hzs hzd (K + 2)
      have aP := mo aP₀
      have aN := mo aN₀
      have aQ := mo aQ₀
      have aQn := mo aQn₀
      have aup := mo aup₀
      have aun := mo aun₀
      have azp := mo azp₀
      have azn := mo azn₀
      /-- Level B (depth $\le e+32$): the operands of the engine $P',N'$, $u^++z^+$, $u^-+z^-$,
      and the sums $P+z^+$, $N+z^-$. -/
      have lP' := mo aP'₀.lift_uadd
      have lN' := mo aN'₀.lift_uadd
      have lSp := mo (bounded_uadd_common aup₀ azp₀)
      have lSn := mo (bounded_uadd_common aun₀ azn₀)
      have lPz := mo (bounded_uadd_common aP₀ azp₀)
      have lNz := mo (bounded_uadd_common aN₀ azn₀)
      /-- Step 1, the unsigned recurrence for the block length $b'$ ($m+1\le2^{b'}$):
      $P'\equiv_nQ+z^+$ and $N'\equiv_nQ^-+z^-$ (depth $(e+2)+38$). -/
      have consP : RealizesEach _ hyps (e + 25 + 7 + 48) _
          (BitSeq.eqSeqs (usumB (sumBlock (m + 1)) (posList xs))
            (uadd (usumB (sumBlock (m + 1)) (posList ys)) (posPart z)) n) := (by
        rw [ePs]
        exact (((h₄ (sumBlock (m + 1)) (posPart z) (posList ys) n (2 * M + 2) (e + 2) hb1'
          (by rw [hlen.1]; exact hb2')
          (fun Y hY => sumRep_bounded_of_mem_posList hx hxd _ Y (by rw [ePs]; exact hY))).of_le
            le_rfl (polyBound_mono (n' := 4 * (K + 2))
              (by rw [hlen.1]; have := sumSucc_cons_horizon_le m (K + 2) (by omega); omega)
              le_rfl)).apply_nil rfl).mono_depth)
      have consN : RealizesEach _ hyps (e + 25 + 7 + 48) _
          (BitSeq.eqSeqs (usumB (sumBlock (m + 1)) (negList xs))
            (uadd (usumB (sumBlock (m + 1)) (negList ys)) (negPart z)) n) := (by
        rw [eNs]
        exact (((h₄ (sumBlock (m + 1)) (negPart z) (negList ys) n (2 * M + 2) (e + 2) hb1'
          (by rw [hlen.2]; exact hb2')
          (fun Y hY => sumRep_bounded_of_mem_negList hx hxd _ Y (by rw [eNs]; exact hY))).of_le
            le_rfl (polyBound_mono (n' := 4 * (K + 2))
              (by rw [hlen.2]; have := sumSucc_cons_horizon_le m (K + 2) (by omega); omega)
              le_rfl)).apply_nil rfl).mono_depth)
      /-- Step 2, independence of the block length ($m\le2^b,2^{b'}$): $Q\equiv_nP$ and
      $Q^-\equiv_nN$ (depth $(e+2)+40$). -/
      have blkP : RealizesEach _ hyps (e + 25 + 7 + 48) _
          (BitSeq.eqSeqs (usumB (sumBlock (m + 1)) (posList ys))
            (usumB (sumBlock m) (posList ys)) n) :=
        (((h₅ (sumBlock (m + 1)) (sumBlock m) (posList ys) n (2 * M + 2) (e + 2) hb1' hb1
          (by rw [hlen.1]; omega) (by rw [hlen.1]; exact hb2)
          (sumRep_bounded_of_mem_posList hy hyd _)).of_le le_rfl
            (polyBound_mono (n' := 6 * (K + 2))
              (by rw [hlen.1]; have := sumSucc_block_horizon_le m (K + 2) (by omega); omega)
              le_rfl)).apply_nil rfl).mono_depth
      have blkN : RealizesEach _ hyps (e + 25 + 7 + 48) _
          (BitSeq.eqSeqs (usumB (sumBlock (m + 1)) (negList ys))
            (usumB (sumBlock m) (negList ys)) n) :=
        (((h₅ (sumBlock (m + 1)) (sumBlock m) (negList ys) n (2 * M + 2) (e + 2) hb1' hb1
          (by rw [hlen.2]; omega) (by rw [hlen.2]; exact hb2)
          (sumRep_bounded_of_mem_negList hy hyd _)).of_le le_rfl
            (polyBound_mono (n' := 6 * (K + 2))
              (by rw [hlen.2]; have := sumSucc_block_horizon_le m (K + 2) (by omega); omega)
              le_rfl)).apply_nil rfl).mono_depth
      /-- Step 3, congruence: $P'\equiv_nP+z^+$ and $N'\equiv_nN+z^-$. -/
      have rzp := (RealizesEach.eqSeqs_refl (hyps := hyps) azp).mono_depth
        (d' := e + 25 + 7 + 48)
      have rzn := (RealizesEach.eqSeqs_refl (hyps := hyps) azn).mono_depth
        (d' := e + 25 + 7 + 48)
      have stepP := consP.eqSeqs_trans (sumSucc_congr_relax
        (h₆ hyps _ _ _ _ n _ (e + 25) (e + 25 + 7 + 48) _ _ aQ aP azp azp (by omega) blkP rzp)
        (n' := K + 2) (by omega))
      have stepN := consN.eqSeqs_trans (sumSucc_congr_relax
        (h₆ hyps _ _ _ _ n _ (e + 25) (e + 25 + 7 + 48) _ _ aQn aN azn azn (by omega) blkN rzn)
        (n' := K + 2) (by omega))
      /-- Step 4: $u$ represents $(P,N)$ modulo $2^n$, $u^++N\equiv_nu^-+P$ (`sumRepLaw`, depth
      $e+50$); commuted, $P+u^-\equiv_nu^++N$. -/
      have rep : RealizesEach _ hyps (e + 25 + 7 + 48) _
          (BitSeq.eqSeqs (uadd (posPart (sumI ys)) (usumB (sumBlock m) (negList ys)))
            (uadd (negPart (sumI ys)) (usumB (sumBlock m) (posList ys))) n) :=
        (((h₇ ys n M e hy hyd).of_le le_rfl
          (polyBound_mono (n' := 2 * (K + 2)) (by omega) le_rfl)).apply_nil rfl).mono_depth
      have comm := (((h₈ (usumB (sumBlock m) (posList ys)) (negPart (sumI ys)) n _ (e + 25) aP
        aun).of_le le_rfl (polyBound_mono (n' := K + 2) (by omega) le_rfl)).apply_nil
          (hyps := hyps) rfl).mono_depth (d' := e + 25 + 7 + 48)
      have e1 := comm.eqSeqs_trans rep.eqSeqs_symm
      /-- Step 5, addition of equivalent pairs: $(P,N)\sim(u^+,u^-)$ and the trivial
      equivalence of $(z^+,z^-)$ with itself give
      $(P+z^+)+(u^-+z^-)\equiv_n(u^++z^+)+(N+z^-)$ (`pairAddLaw`, depth $(e+25)+34$). -/
      have rz := (RealizesEach.eqSeqs_refl (hyps := hyps)
        (mo (bounded_uadd azp₀ azn₀))).mono_depth (d' := e + 25 + 7 + 48)
      have pa := ((h₉ (usumB (sumBlock m) (posList ys)) (usumB (sumBlock m) (negList ys))
        (posPart (sumI ys)) (negPart (sumI ys)) (posPart z) (negPart z) (posPart z) (negPart z) n
        _ (e + 25) aP aN aup aun azp azn azp azn).of_le le_rfl
          (polyBound_mono (n' := K + 2) (by omega) le_rfl)).apply (r := 4 * (K + 2)) (by omega)
        ((length_pairAddLaw_hyps _ _ _ _ _ _ _ _ _).trans (by omega)) (e1.append rz)
      /-- Step 6, the pairs are equivalent:
      $P'+(u^-+z^-)\equiv_n(P+z^+)+(u^-+z^-)\equiv_n(u^++z^+)+(N+z^-)\equiv_n(u^++z^+)+N'$
      (congruence at operands of depth $e+32$, twice). -/
      have rSp := (RealizesEach.eqSeqs_refl (hyps := hyps) lSp).mono_depth
        (d' := e + 25 + 7 + 48)
      have rSn := (RealizesEach.eqSeqs_refl (hyps := hyps) lSn).mono_depth
        (d' := e + 25 + 7 + 48)
      have left := sumSucc_congr_relax (h₆ hyps _ _ _ _ n _ (e + 25 + 7) (e + 25 + 7 + 48) _ _
        lP' lPz lSn lSn (by omega) stepP rSn) (n' := K + 2) (by omega)
      have right := sumSucc_congr_relax (h₆ hyps _ _ _ _ n _ (e + 25 + 7) (e + 25 + 7 + 48) _ _
        lSp lSp lNz lN' (by omega) rSp stepN.eqSeqs_symm) (n' := K + 2) (by omega)
      have heq := (left.eqSeqs_trans pa).eqSeqs_trans right
      /-- Step 7, the high bits: $P',N'$ vanish from $B+\lceil\log_2(m+2)\rceil$ on (the
      magnitude bound for $m+1$ numbers, depth $e+48$), and $u^++z^+$, $u^-+z^-$ from
      $\max(B+L,B)+1$ on ($u$ has width $B+L$ and depth $\le e+23$: depth $(e+23)+17$). -/
      have zP' := (h₁ hyps xs n (K + 2) M e (by omega) (by omega) hx hxd).mono_depth
        (d' := e + 25 + 7 + 48)
      have hu := sumSucc_size_depth_sumI hy hyd (n := K + 2) (by omega)
      have zS := (((h₂ hyps (sumI ys) z (B + Nat.clog 2 (m + 1)) n _ (e + 23) le_rfl
        (Nat.le_add_right _ _) (hu.1.trans (Nat.le_add_right _ M))
        (hzs.trans (Nat.le_add_left _ _)) hu.2 (hzd.trans (by omega))).mono_bounds le_rfl
          (polyBound_mono (n' := K + 2) (by omega) le_rfl)).mono_depth
            (d' := e + 25 + 7 + 48)).zeroSeqs_append_mono
          (a' := max (B + Nat.clog 2 (m + 1)) B + 1) (by omega) le_rfl
      /-- Conclusion by the engine at the operand depth $e+32$: depth $(e+32)+48=e+80$. -/
      have key := (h₃ hyps _ _ _ _ n _ (e + 25 + 7) _ _ _ (W := B + Nat.clog 2 (m + 1 + 1))
        (W' := max (B + Nat.clog 2 (m + 1)) B + 1)
        (by rw [hn]; exact sumSucc_width_le (k := m + B) le_rfl) lP' lN' lSp lSn zP' zS
          heq).mono_bounds le_rfl (polyBound_mono (n' := K + 2) (by omega) le_rfl)
      have fin : RealizesEach _ hyps (e + 80) _
          (sumI xs ≐ addI ((sumI ys).pad (le_max_left (B + Nat.clog 2 (m + 1)) B))
            (z.pad (le_max_right (B + Nat.clog 2 (m + 1)) B))) := (by
        rw [addI_pad_pad]
        exact key.mono_depth)
      subst hys hz hn
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `sumI_succ.pack`. -/
def sumI_succ.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (m B : ℕ)
    (xs : Fin (m + 1) → Interface V B) :
    List (Derivation V) :=
  (sumI_succ.pack τ κ).1 V m B xs

/-- `sumI_succ_derivesEach` with the generator named. -/
@[blueprint "uni:sumi-succ-realized"
  (statement := /-- The statement `sumI\_succ\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem sumI_succ_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} [DecidableEq V] (hyps : Set (Sequent V))
      (xs : Fin (m + 1) → Interface V B) (k M e : ℕ),
      m + B ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
        RealizesEach (sumI_succ.gen τ κ V m B xs) hyps (e + 80) (c * ((k + 1) * (M + 1)) ^ c)
          (sumI xs ≐ addI
            ((sumI fun t : Fin m => xs t.castSucc).pad (le_max_left (B + Nat.clog 2 (m + 1)) B))
            ((xs (Fin.last m)).pad (le_max_right (B + Nat.clog 2 (m + 1)) B))) :=
  (sumI_succ.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumI_succ_derivesEach`, from the pack. -/
theorem sumI_succ' : type_of% @TC0SubExp.ArithImpl.sumI_succ_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := sumI_succ_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V m B hyps xs k M e h1 h2 h3
  exact (hc hyps xs k M e h1 h2 h3).derivesEach

/-- `sumSuccLaw_derivable` (`ArithImpl/SumLaws.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def sumSuccLaw.pack (τ : TautFam) (κ : CarryFam.{0}) :
    {ρ : (m : ℕ) → (B : ℕ) →
         List
           (Derivation
             (lawVarOf ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B))) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (m B : ℕ),
        1 ≤ B →
          ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).Realized (ρ m B) sumD₀
            (c * (m + 1 + B) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := sumI_succ_realizesEach hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
    case main =>
      /-- All sizes are expressed in $k=m+1+B\ge1$. The formal inputs have size $B+1\le k+1$
      and depth $0$: depth $80\le d_0$. -/
      obtain ⟨k, hk⟩ : ∃ k, k = m + 1 + B := ⟨_, rfl⟩
      rw [← hk]
      refine Law.Realized.of_le ?core le_rfl (hc k (by omega))
      have key := h₁
        {H | H ∈ ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).hyps}
        (fun t : Fin (m + 1) => (ArithVar.input t : Interface (ArithVar (m + 1) B) B)) k (k + 1) 0
        (by omega) (fun t => (depth_size_input t).2.le.trans (by omega))
        (fun t => (depth_size_input t).1.le)
      have fin := Law.Realized.of_concl_eq (key.mono_depth (d' := sumD₀) (by decide))
        (sumSuccLaw_concl m B)
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `sumSuccLaw.pack`. -/
def sumSuccLaw.gen (τ : TautFam) (κ : CarryFam.{0}) (m B : ℕ) :
    List (Derivation
      (lawVarOf ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B))) :=
  (sumSuccLaw.pack τ κ).1 m B

/-- `sumSuccLaw_derivable` with the generator named. -/
@[blueprint "uni:sumsucclaw-realized"
  (statement := /-- The statement `sumSuccLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem sumSuccLaw_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (m B : ℕ),
      1 ≤ B →
        ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).Realized
          (sumSuccLaw.gen τ κ m B) sumD₀ (c * (m + 1 + B) ^ c) :=
  (sumSuccLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `sumSuccLaw_derivable`, from the pack. -/
theorem sumSuccLaw' : type_of% @TC0SubExp.ArithImpl.sumSuccLaw_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc⟩ := sumSuccLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro m B h1
  exact (hc m B h1).derivable

/-- `sumLaws_derivable` (`ArithImpl/SumLaws.lean`) with the derivations named: one constant for
the three laws of the iterated-addition package, each realized by its own generator
(`sumCanLaw.gen`, `sumPaddingLaw.gen`, `sumSuccLaw.gen`). The proof is the proof of the
library after renaming. -/
@[blueprint "uni:sumlaws-realized"
  (statement := /-- The statement `sumLaws\_derivable` of the library with its derivations
    named: one constant $c$ (at least $484800$ and the size constant of the addition package)
    for which the generators of the three laws of the iterated-addition package realize them,
    relative to the generators that are their parameters. -/)]
theorem sumLaws_realized {τ : TautFam} {κ : CarryFam.{0}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, 484800 ≤ c ∧ addPackage.c₀ ≤ c ∧
      (∀ m B : ℕ, 1 ≤ B →
        ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).Realized
          (sumCanLaw.gen τ κ m B) sumD₀ (c * (m + B) ^ c)) ∧
      (∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
        ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).Realized
          (sumPaddingLaw.gen τ κ m B B' h) sumD₀ (c * (m + B') ^ c)) ∧
      (∀ m B : ℕ, 1 ≤ B →
        ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).Realized
          (sumSuccLaw.gen τ κ m B) sumD₀ (c * (m + 1 + B) ^ c)) := by
  obtain ⟨c₁, h₁⟩ := sumCanLaw_realized hτ hκ
  obtain ⟨c₂, h₂⟩ := sumPaddingLaw_realized hτ hκ
  obtain ⟨c₃, h₃⟩ := sumSuccLaw_realized hτ hκ
  refine ⟨484800 + addPackage.c₀ + c₁ + c₂ + c₃, by omega, by omega, ?_, ?_, ?_⟩
  · exact fun m B hB => (h₁ m B hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun m B B' h hB => (h₂ m B B' h hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) ((hB.trans h).trans (Nat.le_add_left _ _)))
  · exact fun m B hB => (h₃ m B hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))

/-- The statement of the library, `sumLaws_derivable`, from the realized form. -/
theorem sumLaws' : type_of% @TC0SubExp.ArithImpl.sumLaws_derivable := by
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{0}
  obtain ⟨c, hc0, hc1, hc, hp, hs⟩ := sumLaws_realized hτ hκ
  exact ⟨c, hc0, hc1, fun m B hB => (hc m B hB).derivable,
    fun m B B' h hB => (hp m B B' h hB).derivable, fun m B hB => (hs m B hB).derivable⟩

end ArithImpl

end TC0SubExp
