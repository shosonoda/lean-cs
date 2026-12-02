import TC0SubExp.Uniform.Pilot.Law2

/-!
# Eight further laws with their generators (stage U1a, part A)

Written by `script/genpack.py` from the declarations `uaddAssocLaw_derivable`,
`uaddZeroLaw_derivable`, `uaddCancelLaw_derivable`, `uaddInterchangeLaw_derivable`,
`uaddEqZeroLaw_derivable`, `uaddHighLaw_derivable`, `usubAddLaw_derivable`,
`ultNonzeroLaw_derivable` of the library. The command:

`python3 script/genpack.py --wrap "Eight further laws with their generators (stage U1a, part A)"
--import TC0SubExp.Uniform.Pilot.Law2 --rename ultNonzero_cut=ultNonzero_cut_realizes --lib
TC0SubExp/ArithImpl/AddLawsOrder.lean TC0SubExp/ArithImpl/AddLawsUnsigned.lean
uaddAssocLaw_derivable uaddZeroLaw_derivable uaddCancelLaw_derivable uaddInterchangeLaw_derivable
uaddEqZeroLaw_derivable uaddHighLaw_derivable usubAddLaw_derivable ultNonzeroLaw_derivable`
-/

namespace TC0SubExp

universe u

open Formula PTK

namespace ArithImpl

/-- `uaddAssocLaw_derivable` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddAssocLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y Z : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Z n M e →
          (uaddAssocLaw X Y Z n).Realized (ρ V X Y Z n) (e + 22) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y Z n M e hX hY hZ =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: the four carries $C^1_i=C_i(X,Y)$, $C^2_i=C_i(X+Y,Z)$, $C^3_i=C_i(Y,Z)$,
      $C^4_i=C_i(X,Y+Z)$. The invariant at position $i$ says $C^1_i+C^2_i=C^3_i+C^4_i$ (as
      numbers in $\{0,1,2\}$): four sequents. The operands $X+Y$, $Y+Z$ have depth $e+7$, the
      carries $C^2,C^4$ depth $e+10$; the derivation has depth $e+20$. -/
      let H : Set (Sequent V) := {H | H ∈ (uaddAssocLaw X Y Z n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i =>
        uaddAssocInv (carry X Y i) (carry (uadd X Y) Z i) (carry Y Z i) (carry X (uadd Y Z) i)
      have hXY := bounded_uadd_common hX hY
      have hYZ := bounded_uadd_common hY hZ
      have hX' := hX.lift_uadd
      have hZ' := hZ.lift_uadd
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 22) _ (Inv i) := fun i k hik hk =>
        ((RealizesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, List.mem_append_left _ hP⟩)
            (uaddAssocInv_bdd hX hY hZ (hik.trans hk) 1).1
            (uaddAssocInv_bdd hX hY hZ (hik.trans hk) 1).2).append
          (RealizesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, List.mem_append_right _ hP⟩)
            (uaddAssocInv_bdd hX hY hZ (hik.trans hk) 2).1
            (uaddAssocInv_bdd hX hY hZ (hik.trans hk) 2).2)).mono_depth
      /-- Base: the four carries into the position $0$ are the same formula (the empty
      disjunction). -/
      have h0 : RealizesEach _ H (e + 22) _ (Inv 0) :=
        ((RealizesEach.iffSeqs_refl_le (uaddAssocInv_bdd hX hY hZ (Nat.zero_le n) 1).1).append
          (RealizesEach.iffSeqs_refl_le (uaddAssocInv_bdd hX hY hZ (Nat.zero_le n) 2).1)).mono_depth
      /-- Position $i<n$: the step law at $x=X_i$, $y=Y_i$, $z=Z_i$, the four carries into $i$
      and into $i+1$; its hypotheses are the carry recurrences at $i$ of the four sums $X+Y$,
      $(X+Y)+Z$, $Y+Z$, $X+(Y+Z)$ and the lines of $\mathrm{Inv}_i$. Its conclusions are
      $\mathrm{Inv}_{i+1}$ and $((X+Y)+Z)_i\Leftrightarrow(X+(Y+Z))_i$. -/
      have hall : ∀ i k, i < n → i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 22) _
            (Inv (i + 1) ++ Formula.iffSeqs (uadd (uadd X Y) Z i) (uadd X (uadd Y Z) i)) :=
        fun i k hi hik hk =>
        Law.realizes_step_of_abstract (hτ _) _ uaddAssocStepLaw_valid (k := 10) (by decide) _
          (uaddAssocStepLaw_subst (X i) (Y i) (Z i) (carry X Y i) (carry (uadd X Y) Z i)
            (carry Y Z i) (carry X (uadd Y Z) i) (carry X Y (i + 1)) (carry (uadd X Y) Z (i + 1))
            (carry Y Z (i + 1)) (carry X (uadd Y Z) (i + 1)))
          (uaddAssocStep_atoms hX hY hZ hi) (by omega)
          (((((hR _ X Y n M e i hX hY hi).mono_depth.append
            (hR _ (uadd X Y) Z n _ _ i hXY hZ' hi).mono_depth).append
            (hR _ Y Z n M e i hY hZ hi).mono_depth).append
            (hR _ X (uadd Y Z) n _ _ i hX' hYZ hi).mono_depth).append (hline i k hik hk))
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ with four sequents per
      invariant. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 4) (fun _ _ => le_rfl) h0
        (fun i hi => (hall i i hi le_rfl hi.le).left)
        (RealizesEach.eqSeqs fun i hi => (hall i n hi hi.le le_rfl).right)
    case hf => poly_bdd⟩

/-- The generator of `uaddAssocLaw.pack`. -/
def uaddAssocLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y Z : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (uaddAssocLaw.pack τ κ).1 V X Y Z n

/-- `uaddAssocLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddassoclaw-realized"
  (statement := /-- The statement `uaddAssocLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddAssocLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y Z : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Z n M e →
        (uaddAssocLaw X Y Z n).Realized (uaddAssocLaw.gen τ κ V X Y Z n) (e + 22)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddAssocLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddAssocLaw_derivable`, from the pack. -/
theorem uaddAssocLaw_derivable' : type_of% @uaddAssocLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := uaddAssocLaw_realized hτ hκ
  ⟨c, fun X Y Z n M e h1 h2 h3 =>
    (hc X Y Z n M e h1 h2 h3).derivable⟩

/-- `uaddZeroLaw_derivable` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddZeroLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Z : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Z n M e →
          (uaddZeroLaw X Z n).Realized (ρ V X Z n) (e + 15) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Z n M e hX hZ =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $C_i=C_i(X,Z)$. The invariant at position $i$ is the one sequent
      $\mathrm{Inv}_i=(C_i\Rightarrow)$: no carry occurs. The derivation has depth $e+12$. -/
      let H : Set (Sequent V) := {H | H ∈ (uaddZeroLaw X Z n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i => [[carry X Z i] ⟹ []]
      /-- The hypotheses $Z_i\Rightarrow$ of the law and the lines of the invariants. -/
      have hZ0 : ∀ k, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
          (BitSeq.zeroSeqs Z 0 n) := fun k =>
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl hP) (fun i _ hb => hZ i hb)).mono_depth
      have hline : ∀ i k, i ≤ k → k ≤ n →
          Realizes _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ ([carry X Z i] ⟹ []) :=
        fun i k hik hk => (realizes_zero_of_hyp (Or.inr ⟨i, hik, List.mem_singleton_self _⟩)
          (size_depth_carry_le hX hZ (hik.trans hk))).mono_depth
      /-- Base: $C_0$ is the empty disjunction. -/
      have h0 : RealizesEach _ H (e + 15) _ (Inv 0) :=
        RealizesEach.single (carry_zero_realizes X Z).mono_depth
      /-- Step ($i<n$): the step law at $a=X_i$, $z=Z_i$, $c=C_i$, $x=C_{i+1}$; its hypotheses
      are the carry recurrence at $i$, the hypothesis $Z_i\Rightarrow$ of the law and the line
      of $\mathrm{Inv}_i$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 15) _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ uaddZeroStepLaw_valid (k := 3) (by decide) _
          (uaddZeroStepLaw_subst (X i) (Z i) (carry X Z i) (carry X Z (i + 1)))
          (carryStep_atoms hX hZ hi) (by omega)
          ((hR _ X Z n M e i hX hZ hi).mono_depth.append
            (RealizesEach.cons ((hZ0 i).zeroSeqs_bit (Nat.zero_le i) hi)
              (RealizesEach.single (hline i i le_rfl hi.le))))
      /-- Bits ($i<n$): the bit law gives $(X+Z)_i\Leftrightarrow X_i$ from $Z_i\Rightarrow$ and
      the line of $\mathrm{Inv}_i$. -/
      have hbits : RealizesEach _ (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
          (BitSeq.eqSeqs (uadd X Z) X n) :=
        RealizesEach.eqSeqs fun i hi =>
          Law.realizes_step_of_abstract (hτ _) _ uaddZeroBitLaw_valid (k := 6) (by decide) _
            (uaddZeroBitLaw_subst (X i) (Z i) (carry X Z i))
            (carryBit_atoms hX hZ hi) (by omega)
            (RealizesEach.cons ((hZ0 n).zeroSeqs_bit (Nat.zero_le i) hi)
              (RealizesEach.single (hline i n hi.le le_rfl)))
      /-- Assembly: the unrolled induction with one sequent per invariant; the second conclusion
      is the last invariant. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
        (hbits.append (RealizesEach.single (hline n n le_rfl le_rfl)))
    case hf => poly_bdd⟩

/-- The generator of `uaddZeroLaw.pack`. -/
def uaddZeroLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Z : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (uaddZeroLaw.pack τ κ).1 V X Z n

/-- `uaddZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddzerolaw-realized"
  (statement := /-- The statement `uaddZeroLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddZeroLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Z : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Z n M e →
        (uaddZeroLaw X Z n).Realized (uaddZeroLaw.gen τ κ V X Z n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddZeroLaw_derivable`, from the pack. -/
theorem uaddZeroLaw_derivable' : type_of% @uaddZeroLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := uaddZeroLaw_realized hτ hκ
  ⟨c, fun X Z n M e h1 h2 =>
    (hc X Z n M e h1 h2).derivable⟩

/-- `uaddCancelLaw_derivable` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddCancelLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y Z : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Z n M e →
          (uaddCancelLaw X Y Z n).Realized (ρ V X Y Z n) (e + 15) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y Z n M e hX hY hZ =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $C_i=C_i(X,Z)$, $C'_i=C_i(Y,Z)$. The invariant at position $i$ is
      $\mathrm{Inv}_i=(C_i\Leftrightarrow C'_i)$ (two sequents). The derivation has depth
      $e+12$. -/
      let H : Set (Sequent V) := {H | H ∈ (uaddCancelLaw X Y Z n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i => Formula.iffSeqs (carry X Z i) (carry Y Z i)
      /-- The hypotheses $(X+Z)_i\Leftrightarrow(Y+Z)_i$ of the law and the lines of the
      invariants. -/
      have hhyp : ∀ k, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
          (BitSeq.eqSeqs (uadd X Z) (uadd Y Z) n) := fun k =>
        (RealizesEach.eqSeqs_of_hyps (fun _ hP => Or.inl hP) (bounded_uadd hX hZ)
          (bounded_uadd hY hZ)).mono_depth
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
          (size_depth_carry_le hX hZ (hik.trans hk))
          (size_depth_carry_le hY hZ (hik.trans hk))).mono_depth
      /-- Base: $C_0$ and $C'_0$ are the same formula (the empty disjunction). -/
      have h0 : RealizesEach _ H (e + 15) _ (Inv 0) :=
        (RealizesEach.iffSeqs_refl_le (size_depth_carry_le hX hZ (Nat.zero_le n))).mono_depth
      /-- Step ($i<n$): the step law at $x=X_i$, $y=Y_i$, $z=Z_i$, $c=C_i$, $c'=C'_i$,
      $u=C_{i+1}$, $u'=C'_{i+1}$; its hypotheses are the two carry recurrences at $i$, the
      hypothesis of the law at $i$ and the lines of $\mathrm{Inv}_i$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 15) _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ uaddCancelStepLaw_valid (k := 6) (by decide) _
          (uaddCancelStepLaw_subst (X i) (Y i) (Z i) (carry X Z i) (carry Y Z i)
            (carry X Z (i + 1)) (carry Y Z (i + 1)))
          (uaddCancelStep_atoms hX hY hZ hi) (by omega)
          ((((hR _ X Z n M e i hX hZ hi).mono_depth.append
            (hR _ Y Z n M e i hY hZ hi).mono_depth).append ((hhyp i).eqSeqs_bit hi)).append
            (hline i i le_rfl hi.le))
      /-- Bits ($i<n$): the bit law gives $X_i\Leftrightarrow Y_i$ from the hypothesis of the law
      at $i$ and the lines of $\mathrm{Inv}_i$. -/
      have hbits : RealizesEach _ (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
          (BitSeq.eqSeqs X Y n) :=
        RealizesEach.eqSeqs fun i hi =>
          Law.realizes_step_of_abstract (hτ _) _ uaddCancelBitLaw_valid (k := 6) (by decide) _
            (uaddCancelBitLaw_subst (X i) (Y i) (Z i) (carry X Z i) (carry Y Z i))
            (uaddCancelBit_atoms hX hY hZ hi) (by omega)
            (((hhyp n).eqSeqs_bit hi).append (hline i n hi.le le_rfl))
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ with two sequents per
      invariant. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep hbits
    case hf => poly_bdd⟩

/-- The generator of `uaddCancelLaw.pack`. -/
def uaddCancelLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y Z : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (uaddCancelLaw.pack τ κ).1 V X Y Z n

/-- `uaddCancelLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddcancellaw-realized"
  (statement := /-- The statement `uaddCancelLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddCancelLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y Z : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Z n M e →
        (uaddCancelLaw X Y Z n).Realized (uaddCancelLaw.gen τ κ V X Y Z n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddCancelLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddCancelLaw_derivable`, from the pack. -/
theorem uaddCancelLaw_derivable' : type_of% @uaddCancelLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := uaddCancelLaw_realized hτ hκ
  ⟨c, fun X Y Z n M e h1 h2 h3 =>
    (hc X Y Z n M e h1 h2 h3).derivable⟩

/-- `uaddInterchangeLaw_derivable` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def uaddInterchangeLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (A B C D : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded A n M e → BitSeq.Bounded B n M e → BitSeq.Bounded C n M e →
        BitSeq.Bounded D n M e →
          (uaddInterchangeLaw A B C D n).Realized (ρ V A B C D n) (e + 32)
            (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cA, hAs⟩ := uaddAssocLaw_realized hτ hκ
    obtain ⟨cC, hCm⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨cG, hG⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} A B C D n M e hA hB hC hD =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- An equational chain of five steps (with $\equiv$ for $\equiv_n$). The sums of two
      operands are $(n,\mathrm{uaddSize}(n,M),e+7)$-bounded, the sums of three operands
      $(n,\mathrm{uaddSize}(n,\mathrm{uaddSize}(n,M)),e+14)$-bounded; associativity is used at
      depth $\le e+7+22$ and congruence at depth $\le e+14+15$. -/
      let H : Set (Sequent V) := {H | H ∈ (uaddInterchangeLaw A B C D n).hyps}
      have rA : RealizesEach _ H (e + 32) _ (BitSeq.eqSeqs A A n) :=
        (RealizesEach.eqSeqs_refl hA).mono_depth
      /-- Step 1: $(A+B)+(C+D)\equiv A+(B+(C+D))$, associativity at $A,B,C+D$. -/
      have s1 : RealizesEach _ H (e + 32) _
          (BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd A (uadd B (uadd C D))) n) :=
        ((hAs A B (uadd C D) n _ _ hA.lift_uadd hB.lift_uadd
          (bounded_uadd_common hC hD)).apply_nil rfl).mono_depth
      /-- Step 2: $A+(B+(C+D))\equiv A+((B+C)+D)$, congruence with associativity at $B,C,D$
      (reversed). -/
      have t2 : RealizesEach _ H (e + 32) _
          (BitSeq.eqSeqs (uadd B (uadd C D)) (uadd (uadd B C) D) n) :=
        ((hAs B C D n M e hB hC hD).apply_nil rfl).mono_depth.eqSeqs_symm
      have s2 : RealizesEach _ H (e + 32) _
          (BitSeq.eqSeqs (uadd A (uadd B (uadd C D))) (uadd A (uadd (uadd B C) D)) n) :=
        hG H A A (uadd B (uadd C D)) (uadd (uadd B C) D) n _ _ (e + 32) _ _ hA.lift_uadd₂
          hA.lift_uadd₂ (bounded_uadd_uadd_right hB hC hD) (bounded_uadd_uadd_left hB hC hD)
          (by omega) rA t2
      /-- Step 3: $A+((B+C)+D)\equiv A+((C+B)+D)$, congruence twice with commutativity at
      $B,C$. -/
      have t3 : RealizesEach _ H (e + 32) _
          (BitSeq.eqSeqs (uadd (uadd B C) D) (uadd (uadd C B) D) n) :=
        hG H (uadd B C) (uadd C B) D D n _ _ (e + 32) _ _ (bounded_uadd_common hB hC)
          (bounded_uadd_common hC hB) hD.lift_uadd hD.lift_uadd (by omega)
          ((hCm B C n M e hB hC).apply_nil rfl).mono_depth (RealizesEach.eqSeqs_refl hD).mono_depth
      have s3 : RealizesEach _ H (e + 32) _
          (BitSeq.eqSeqs (uadd A (uadd (uadd B C) D)) (uadd A (uadd (uadd C B) D)) n) :=
        hG H A A (uadd (uadd B C) D) (uadd (uadd C B) D) n _ _ (e + 32) _ _ hA.lift_uadd₂
          hA.lift_uadd₂ (bounded_uadd_uadd_left hB hC hD) (bounded_uadd_uadd_left hC hB hD)
          (by omega) rA t3
      /-- Step 4: $A+((C+B)+D)\equiv A+(C+(B+D))$, congruence with associativity at
      $C,B,D$. -/
      have t4 : RealizesEach _ H (e + 32) _
          (BitSeq.eqSeqs (uadd (uadd C B) D) (uadd C (uadd B D)) n) :=
        ((hAs C B D n M e hC hB hD).apply_nil rfl).mono_depth
      have s4 : RealizesEach _ H (e + 32) _
          (BitSeq.eqSeqs (uadd A (uadd (uadd C B) D)) (uadd A (uadd C (uadd B D))) n) :=
        hG H A A (uadd (uadd C B) D) (uadd C (uadd B D)) n _ _ (e + 32) _ _ hA.lift_uadd₂
          hA.lift_uadd₂ (bounded_uadd_uadd_left hC hB hD) (bounded_uadd_uadd_right hC hB hD)
          (by omega) rA t4
      /-- Step 5: $A+(C+(B+D))\equiv(A+C)+(B+D)$, associativity at $A,C,B+D$ (reversed). -/
      have s5 : RealizesEach _ H (e + 32) _
          (BitSeq.eqSeqs (uadd A (uadd C (uadd B D))) (uadd (uadd A C) (uadd B D)) n) :=
        ((hAs A C (uadd B D) n _ _ hA.lift_uadd hC.lift_uadd
          (bounded_uadd_common hB hD)).apply_nil rfl).mono_depth.eqSeqs_symm
      /-- Transitivity, four times. -/
      exact (((s1.eqSeqs_trans s2).eqSeqs_trans s3).eqSeqs_trans s4).eqSeqs_trans s5
    case hf => poly_bdd⟩

/-- The generator of `uaddInterchangeLaw.pack`. -/
def uaddInterchangeLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (A B C D : BitSeq V)
    (n : ℕ) :
    List (Derivation V) :=
  (uaddInterchangeLaw.pack τ κ).1 V A B C D n

/-- `uaddInterchangeLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddinterchangelaw-realized"
  (statement := /-- The statement `uaddInterchangeLaw\_derivable` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddInterchangeLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (A B C D : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded A n M e → BitSeq.Bounded B n M e → BitSeq.Bounded C n M e →
      BitSeq.Bounded D n M e →
        (uaddInterchangeLaw A B C D n).Realized (uaddInterchangeLaw.gen τ κ V A B C D n) (e + 32)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddInterchangeLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddInterchangeLaw_derivable`, from the pack. -/
theorem uaddInterchangeLaw_derivable' : type_of% @uaddInterchangeLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := uaddInterchangeLaw_realized hτ hκ
  ⟨c, fun A B C D n M e h1 h2 h3 h4 =>
    (hc A B C D n M e h1 h2 h3 h4).derivable⟩

/-- `uaddEqZeroLaw_derivable` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddEqZeroLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X (n + 1) M e → BitSeq.Bounded Y (n + 1) M e →
          (uaddEqZeroLaw X Y n).Realized (ρ V X Y n) (e + 15) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $C_i=C_i(X,Y)$. The induction runs \emph{downwards} from the position $n$:
      the invariant number $k$ is the one sequent $\mathrm{Inv}_k=(C_{n-k}\Rightarrow)$ (no
      carry into the position $n-k$). The derivation has depth $e+12$. -/
      let H : Set (Sequent V) := {H | H ∈ (uaddEqZeroLaw X Y n).hyps}
      let Inv : ℕ → List (Sequent V) := fun k => [[carry X Y (n - k)] ⟹ []]
      /-- The hypotheses of the law: $(X+Y)_i\Rightarrow$ for $i\le n$, $X_n\Rightarrow$,
      $Y_n\Rightarrow$; and the lines of the invariants. -/
      have hS0 : RealizesEach _ H (e + 15) _ (BitSeq.zeroSeqs (uadd X Y) 0 (n + 1)) :=
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => List.mem_append_left _ hP)
          (fun i _ hb => bounded_uadd hX hY i hb)).mono_depth
      have hS : ∀ k, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
          (BitSeq.zeroSeqs (uadd X Y) 0 (n + 1)) := fun k =>
        hS0.mono_hyps Set.subset_union_left
      have hXn : Realizes _ H (e + 15) _ ([X n] ⟹ []) :=
        (realizes_zero_of_hyp (List.mem_append_right _ List.mem_cons_self)
          (hX n (Nat.lt_succ_self n))).mono_depth
      have hYn : Realizes _ H (e + 15) _ ([Y n] ⟹ []) :=
        (realizes_zero_of_hyp (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (hY n (Nat.lt_succ_self n))).mono_depth
      have hline : ∀ m k, m ≤ n → n - m ≤ k →
          Realizes _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ ([carry X Y m] ⟹ []) :=
        fun m k hm hk => (realizes_zero_of_hyp (Or.inr ⟨n - m, hk, uaddEqZeroInv_mem X Y hm⟩)
          (size_depth_carry_le hX hY (Nat.le_succ_of_le hm))).mono_depth
      /-- Base ($\mathrm{Inv}_0$: no carry into the position $n$): the law of the top position
      at $a=X_n$, $b=Y_n$, $c=C_n$, from the hypotheses $(X+Y)_n\Rightarrow$, $X_n\Rightarrow$,
      $Y_n\Rightarrow$ of the law. -/
      have h0 : RealizesEach _ H (e + 15) _ (Inv 0) :=
        Law.realizes_step_of_abstract (hτ _) _ uaddEqZeroEndLaw_valid (k := 6) (by decide) _
          (uaddEqZeroEndLaw_subst (X n) (Y n) (carry X Y n))
          (carryBit_atoms hX hY (Nat.lt_succ_self n)) (by omega)
          (RealizesEach.cons (hS0.zeroSeqs_bit (Nat.zero_le n) (Nat.lt_succ_self n)) <|
            RealizesEach.cons hXn (RealizesEach.single hYn))
      /-- One position down ($i<n$): the step law at $a=X_i$, $b=Y_i$, $c=C_i$, $u=C_{i+1}$
      gives $X_i\Rightarrow$, $Y_i\Rightarrow$ and $C_i\Rightarrow$ from the carry recurrence at
      $i$, the hypothesis $(X+Y)_i\Rightarrow$ of the law and the line $C_{i+1}\Rightarrow$ of
      the invariant number $n-(i+1)$. -/
      have hdown : ∀ i k, i < n → n - (i + 1) ≤ k →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
            [[X i] ⟹ [], [Y i] ⟹ [], [carry X Y i] ⟹ []] := fun i k hi hk =>
        Law.realizes_step_of_abstract (hτ _) _ uaddEqZeroStepLaw_valid (k := 6) (by decide) _
          (uaddEqZeroStepLaw_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)))
          (carryStep_atoms hX hY (Nat.lt_succ_of_lt hi)) (by omega)
          ((hR _ X Y (n + 1) M e i hX hY (Nat.lt_succ_of_lt hi)).mono_depth.append
            (RealizesEach.cons ((hS k).zeroSeqs_bit (Nat.zero_le i) (Nat.lt_succ_of_lt hi))
              (RealizesEach.single (hline (i + 1) k hi hk))))
      /-- Step ($k<n$): $\mathrm{Inv}_{k+1}$ is the third conclusion at the position
      $i=n-(k+1)$. -/
      have hstep : ∀ k < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ (Inv (k + 1)) := fun k hk =>
        (hdown (n - (k + 1)) k (by omega) (by omega)).tail.tail
      /-- Conclusions ($i<n$): $X_i\Rightarrow$ is the first conclusion at the position $i$. -/
      have hconcl : RealizesEach _ (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
          (BitSeq.zeroSeqs X 0 n) :=
        RealizesEach.zeroSeqs fun i _ hi => (hdown i n hi (Nat.sub_le _ _)).head
      /-- Assembly: the unrolled induction with one sequent per invariant. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep hconcl
    case hf => poly_bdd⟩

/-- The generator of `uaddEqZeroLaw.pack`. -/
def uaddEqZeroLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (uaddEqZeroLaw.pack τ κ).1 V X Y n

/-- `uaddEqZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddeqzerolaw-realized"
  (statement := /-- The statement `uaddEqZeroLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddEqZeroLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X (n + 1) M e → BitSeq.Bounded Y (n + 1) M e →
        (uaddEqZeroLaw X Y n).Realized (uaddEqZeroLaw.gen τ κ V X Y n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddEqZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddEqZeroLaw_derivable`, from the pack. -/
theorem uaddEqZeroLaw_derivable' : type_of% @uaddEqZeroLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := uaddEqZeroLaw_realized hτ hκ
  ⟨c, fun X Y n M e h1 h2 =>
    (hc X Y n M e h1 h2).derivable⟩

/-- `uaddHighLaw_derivable` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddHighLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (W n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
          (uaddHighLaw X Y W n).Realized (ρ V X Y W n) (e + 15) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y W n M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- No induction: every position is treated on its own. The derivation has depth
      $e+12$. -/
      let H : Set (Sequent V) := {H | H ∈ (uaddHighLaw X Y W n).hyps}
      /-- The hypotheses $X_i\Rightarrow$, $Y_i\Rightarrow$ ($W\le i<n$) of the law. -/
      have hX0 : RealizesEach _ H (e + 15) _ (BitSeq.zeroSeqs X W n) :=
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => List.mem_append_left _ hP)
          (fun i _ hb => hX i hb)).mono_depth
      have hY0 : RealizesEach _ H (e + 15) _ (BitSeq.zeroSeqs Y W n) :=
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => List.mem_append_right _ hP)
          (fun i _ hb => hY i hb)).mono_depth
      /-- Carries ($W\le i<n$): the step law at $a=X_i$, $b=Y_i$, $c=C_i$, $u=C_{i+1}$ gives
      $C_{i+1}\Rightarrow$ from the carry recurrence at $i$ and the two hypotheses at $i$. -/
      have hcar : RealizesEach _ H (e + 15) _ (BitSeq.zeroSeqs (carry X Y) (W + 1) (n + 1)) :=
        RealizesEach.zeroSeqs_succ fun i hW hi =>
          (Law.realizes_step_of_abstract (hτ _) _ uaddHighStepLaw_valid (k := 3) (by decide) _
            (uaddHighStepLaw_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)))
            (carryStep_atoms hX hY hi) (by omega)
            ((hR _ X Y n M e i hX hY hi).mono_depth.append
              (RealizesEach.cons (hX0.zeroSeqs_bit hW hi)
                (RealizesEach.single (hY0.zeroSeqs_bit hW hi))))).head
      /-- Bits ($W<i<n$): the bit law at $a=X_i$, $b=Y_i$, $c=C_i$ gives $(X+Y)_i\Rightarrow$
      from the two hypotheses at $i$ and $C_i\Rightarrow$. -/
      have hbit : RealizesEach _ H (e + 15) _ (BitSeq.zeroSeqs (uadd X Y) (W + 1) n) :=
        RealizesEach.zeroSeqs fun i hW hi =>
          (Law.realizes_step_of_abstract (hτ _) _ uaddHighBitLaw_valid (k := 6) (by decide) _
            (uaddHighBitLaw_subst (X i) (Y i) (carry X Y i))
            (carryBit_atoms hX hY hi) (by omega)
            (RealizesEach.cons (hX0.zeroSeqs_bit (Nat.le_of_succ_le hW) hi) <|
              RealizesEach.cons (hY0.zeroSeqs_bit (Nat.le_of_succ_le hW) hi) <|
              RealizesEach.single (hcar.zeroSeqs_bit hW (Nat.lt_succ_of_lt hi)))).head
      exact hbit.append hcar
    case hf => poly_bdd⟩

/-- The generator of `uaddHighLaw.pack`. -/
def uaddHighLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y : BitSeq V) (W n : ℕ) :
    List (Derivation V) :=
  (uaddHighLaw.pack τ κ).1 V X Y W n

/-- `uaddHighLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddhighlaw-realized"
  (statement := /-- The statement `uaddHighLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddHighLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (W n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        (uaddHighLaw X Y W n).Realized (uaddHighLaw.gen τ κ V X Y W n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddHighLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddHighLaw_derivable`, from the pack. -/
theorem uaddHighLaw_derivable' : type_of% @uaddHighLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := uaddHighLaw_realized hτ hκ
  ⟨c, fun X Y W n M e h1 h2 =>
    (hc X Y W n M e h1 h2).derivable⟩

/-- `usubAddLaw_derivable` (`ArithImpl/AddLawsOrder.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def usubAddLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
          (usubAddLaw X Y n).Realized (ρ V X Y n) (e + 23) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cB, hB⟩ := borrowRec_realizesEach hκ
    obtain ⟨cC, hC⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $B_i=B_i(X,Y)$ (the borrows of the difference $D=X-Y$),
      $C_i=C_i(D,Y)$ (the carries of the sum $D+Y$). The invariant at position $i$ is
      $\mathrm{Inv}_i=(C_i\Leftrightarrow B_i)$ (two sequents): the carry of $(X-Y)+Y$ is the
      borrow of $X-Y$. The operands $D$ and $Y$ of the sum have the common bound
      $(n,\ M+12(M+1)n^2,\ e+8)$; the derivation has depth $e+21$ (the bit law, of depth $8$,
      at atoms of depth $e+11$). -/
      let H : Set (Sequent V) := {H | H ∈ (usubAddLaw X Y n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i =>
        Formula.iffSeqs (carry (usub X Y) Y i) (borrow X Y i)
      have hD := (usubAdd_bounded hX hY).1
      have hY' := (usubAdd_bounded hX hY).2
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 23) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
          (usubAddInv_atoms hX hY (hik.trans hk)).1
          (usubAddInv_atoms hX hY (hik.trans hk)).2).mono_depth
      /-- Base: $C_0$ and $B_0$ are the same formula (the empty disjunction). -/
      have h0 : RealizesEach _ H (e + 23) _ (Inv 0) :=
        (RealizesEach.iffSeqs_refl_le (usubAddInv_atoms hX hY (Nat.zero_le n)).2).mono_depth
      /-- Step ($i<n$): the step law at $x=X_i$, $y=Y_i$, $b=B_i$, $c=C_i$, $b'=B_{i+1}$,
      $c'=C_{i+1}$; its hypotheses are the borrow recurrence of $X,Y$ at $i$, the carry
      recurrence of $D,Y$ at $i$ (the bit $D_i$ is the formula $X_i\oplus Y_i\oplus B_i$) and
      the lines of $\mathrm{Inv}_i$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 23) _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ usubAddStepLaw_valid (k := 7) (by decide) _
          (usubAddStepLaw_subst (X i) (Y i) (borrow X Y i) (carry (usub X Y) Y i)
            (borrow X Y (i + 1)) (carry (usub X Y) Y (i + 1)))
          (usubAddStep_atoms hX hY hi) (by omega)
          (((hB _ X Y n M e i hX hY hi).mono_depth.append
            (hC _ (usub X Y) Y n _ _ i hD hY' hi).mono_depth).append (hline i i le_rfl hi.le))
      /-- Bits ($i<n$): the bit law at $x=X_i$, $y=Y_i$, $b=B_i$, $c=C_i$ gives
      $((X-Y)+Y)_i\Leftrightarrow X_i$ from the lines of $\mathrm{Inv}_i$. -/
      have hbits : RealizesEach _ (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 23) _
          (BitSeq.eqSeqs (uadd (usub X Y) Y) X n) :=
        RealizesEach.eqSeqs fun i hi =>
          Law.realizes_step_of_abstract (hτ _) _ usubAddBitLaw_valid (k := 10) (by decide) _
            (usubAddBitLaw_subst (X i) (Y i) (borrow X Y i) (carry (usub X Y) Y i))
            (usubAddBit_atoms hX hY hi) (by omega) (hline i n hi.le le_rfl)
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ with two sequents per invariant;
      the conclusions are the bits and the lines of $\mathrm{Inv}_n$. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep
        (hbits.append (hline n n le_rfl le_rfl))
    case hf => poly_bdd⟩

/-- The generator of `usubAddLaw.pack`. -/
def usubAddLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (usubAddLaw.pack τ κ).1 V X Y n

/-- `usubAddLaw_derivable` with the generator named. -/
@[blueprint "uni:usubaddlaw-realized"
  (statement := /-- The statement `usubAddLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem usubAddLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        (usubAddLaw X Y n).Realized (usubAddLaw.gen τ κ V X Y n) (e + 23)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (usubAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usubAddLaw_derivable`, from the pack. -/
theorem usubAddLaw_derivable' : type_of% @usubAddLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := usubAddLaw_realized hτ hκ
  ⟨c, fun X Y n M e h1 h2 =>
    (hc X Y n M e h1 h2).derivable⟩

/-- `ultNonzeroLaw_derivable` (`ArithImpl/AddLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def ultNonzeroLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
          (ultNonzeroLaw X Y n).Realized (ρ V X Y n) (e + 16) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := borrowRec_realizesEach hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $B_i=B_i(X,Y)$, $B'_i=B_i(Y,X)$, $D_j=(Y-X)_j=Y_j\oplus X_j\oplus B'_j$.
      The invariant at position $i$ consists of the two sequents
      $B_i\Rightarrow D_0,\dots,D_{i-1}$ and $B'_i\Rightarrow D_0,\dots,D_{i-1}$: if the low
      parts differ, the low part of $Y-X$ is not zero. The succedents grow with $i$; all
      budgets are taken at the horizon $n$:
      $L=2\,\mathrm{carrySize}(n,M+1)+n\cdot12(M+1)n^2+1$. The derivation has depth $e+13$
      (the borrow recurrence). -/
      let H : Set (Sequent V) := {H | H ∈ (ultNonzeroLaw X Y n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i =>
        [[borrow X Y i] ⟹ (List.range i).map (usub Y X),
          [borrow Y X i] ⟹ (List.range i).map (usub Y X)]
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 16) _
            [[borrow X Y i] ⟹ (List.range i).map (usub Y X),
              [borrow Y X i] ⟹ (List.range i).map (usub Y X)] := fun i k hik hk =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) hik
          (fun P hP => (ultNonzeroInv_bdd hX hY (hik.trans hk) P hP).1)
          (fun P hP => (ultNonzeroInv_bdd hX hY (hik.trans hk) P hP).2)).mono_depth
      /-- Base: $B_0$ and $B'_0$ are the empty disjunction. -/
      have h0 : RealizesEach _ H (e + 16) _ (Inv 0) :=
        RealizesEach.cons (borrow_zero_realizes X Y (by omega))
          (RealizesEach.single (borrow_zero_realizes Y X (by omega)))
      /-- Step ($i<n$), propositional part: the step law at $x=X_i$, $y=Y_i$, $b=B_i$,
      $b_2=B'_i$, $b'=B_{i+1}$, $b_2'=B'_{i+1}$ gives $B_{i+1}\Rightarrow B_i,B'_i,D_i$ and
      $B'_{i+1}\Rightarrow B_i,B'_i,D_i$ from the borrow recurrences of $X,Y$ and of $Y,X$. -/
      have hS : ∀ i < n, RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _
          [[borrow X Y (i + 1)] ⟹ [borrow X Y i, borrow Y X i, usub Y X i],
            [borrow Y X (i + 1)] ⟹ [borrow X Y i, borrow Y X i, usub Y X i]] := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ ultNonzeroStepLaw_valid (k := 6) (by decide) _
          (ultNonzeroStepLaw_subst (X i) (Y i) (borrow X Y i) (borrow Y X i) (borrow X Y (i + 1))
            (borrow Y X (i + 1)))
          (borrowPair_atoms hX hY hi) (by omega)
          ((hR _ X Y n M e i hX hY hi).mono_depth.append (hR _ Y X n M e i hY hX hi).mono_depth)
      /-- Step ($i<n$), structural part: $B_i$ and $B'_i$ are cut with the two lines of
      $\mathrm{Inv}_i$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _ (Inv (i + 1)) := fun i hi =>
        RealizesEach.cons
          (ultNonzero_cut_realizes (usub Y X) i
            (L := 2 * carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1)
            (hS i hi).head (hline i i le_rfl hi.le).head (hline i i le_rfl hi.le).tail.head
            ((ultNonzeroCut_bdd hX hY hi).1.trans (by omega)) (ultNonzeroCut_bdd hX hY hi).2.1
            (ultNonzeroCut_bdd hX hY hi).2.2)
          (RealizesEach.single (ultNonzero_cut_realizes (usub Y X) i
            (L := 2 * carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1)
            (hS i hi).tail.head (hline i i le_rfl hi.le).head
            (hline i i le_rfl hi.le).tail.head
            ((ultNonzeroCut_bdd' hX hY hi).1.trans (by omega)) (ultNonzeroCut_bdd' hX hY hi).2.1
            (ultNonzeroCut_bdd' hX hY hi).2.2))
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ with two sequents per invariant;
      the conclusion is the first line of $\mathrm{Inv}_n$. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep
        (RealizesEach.single (hline n n le_rfl le_rfl).head)
    case hf => poly_bdd⟩

/-- The generator of `ultNonzeroLaw.pack`. -/
def ultNonzeroLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (ultNonzeroLaw.pack τ κ).1 V X Y n

/-- `ultNonzeroLaw_derivable` with the generator named. -/
@[blueprint "uni:ultnonzerolaw-realized"
  (statement := /-- The statement `ultNonzeroLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultNonzeroLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        (ultNonzeroLaw X Y n).Realized (ultNonzeroLaw.gen τ κ V X Y n) (e + 16)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (ultNonzeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `ultNonzeroLaw_derivable`, from the pack. -/
theorem ultNonzeroLaw_derivable' : type_of% @ultNonzeroLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := ultNonzeroLaw_realized hτ hκ
  ⟨c, fun X Y n M e h1 h2 =>
    (hc X Y n M e h1 h2).derivable⟩

end ArithImpl

end TC0SubExp
