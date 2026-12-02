import TC0SubExp.Uniform.Pilot.Law2Tools

/-!
# Three more laws with their generators (stage U1a, part A)

Written by `script/genpack.py` from the declarations `borrowRec_derivesEach`,
`uaddCommLaw_derivable`, `ultZeroLaw_derivable`, `ultAsymmLaw_derivable` of the
library. The command:

`python3 script/genpack.py --wrap "Three more laws with their generators (stage U1a, part A)"
--import TC0SubExp.Uniform.Pilot.Law2Tools --lib TC0SubExp/ArithImpl/AddLawsOrder.lean
TC0SubExp/ArithImpl/AddLawsUnsigned.lean borrowRec_derivesEach uaddCommLaw_derivable
ultZeroLaw_derivable ultAsymmLaw_derivable`
-/

namespace TC0SubExp

universe u

open Formula PTK

namespace ArithImpl

/-- `borrowRec_derivesEach` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def borrowRec.pack (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (X Y : BitSeq V) (n M e i : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → i < n →
          RealizesEach (ρ V X Y i) hyps (e + 13) (c * ((n + 1) * (M + 2)) ^ c)
            (Formula.iffSeqs (borrow X Y (i + 1)) (maj3 (neg (X i)) (Y i) (borrow X Y i)))} :=
  ⟨_, fun hκ => by
    obtain ⟨c, hc⟩ := hκ
    exact ⟨c, fun hyps X Y n M e i hX hY hi =>
      (hc hyps (bnot X) Y n (M + 1) (e + 1) i (bounded_bnot hX)
        (hY.mono le_rfl (Nat.le_succ M) (Nat.le_succ e)) hi).mono_depth⟩⟩

/-- The generator of `borrowRec.pack`. -/
def borrowRec.gen (κ : CarryFam.{u}) (V : Type u) (X Y : BitSeq V) (i : ℕ) : List (Derivation V) :=
  (borrowRec.pack κ).1 V X Y i

/-- `borrowRec_derivesEach` with the generator named. -/
@[blueprint "uni:borrowrec-realized"
  (statement := /-- The statement `borrowRec\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem borrowRec_realizesEach {κ : CarryFam.{u}} (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (X Y : BitSeq V) (n M e i : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → i < n →
        RealizesEach (borrowRec.gen κ V X Y i) hyps (e + 13) (c * ((n + 1) * (M + 2)) ^ c)
          (Formula.iffSeqs (borrow X Y (i + 1)) (maj3 (neg (X i)) (Y i) (borrow X Y i))) :=
  (borrowRec.pack κ).2 hκ

/-- The statement of the library, `borrowRec_derivesEach`, from the pack. -/
theorem borrowRec_derivesEach' : type_of% @borrowRec_derivesEach.{u} :=
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := borrowRec_realizesEach hκ
  ⟨c, fun hyps X Y n M e i h1 h2 h3 =>
    (hc hyps X Y n M e i h1 h2 h3).derivesEach⟩

/-- `uaddCommLaw_derivable` (`ArithImpl/AddLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddCommLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
          (uaddCommLaw X Y n).Realized (ρ V X Y n) (e + 15) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $C_i=C_i(X,Y)$, $C'_i=C_i(Y,X)$. The invariant at position $i$ is
      $\mathrm{Inv}_i=(C_i\Leftrightarrow C'_i)$ (two sequents); its lines are hypotheses of the
      later steps. The derivation has depth $e+12$ (the carry recurrence). -/
      let H : Set (Sequent V) := {H | H ∈ (uaddCommLaw X Y n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i => Formula.iffSeqs (carry X Y i) (carry Y X i)
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
          (size_depth_carry_le hX hY (hik.trans hk))
          (size_depth_carry_le hY hX (hik.trans hk))).mono_depth
      /-- Base: $C_0$ and $C'_0$ are the same formula (the empty disjunction). -/
      have h0 : RealizesEach _ H (e + 15) _ (Inv 0) :=
        (RealizesEach.iffSeqs_refl_le (size_depth_carry_le hX hY (Nat.zero_le n))).mono_depth
      /-- Step ($i<n$): the step law at $a=X_i$, $b=Y_i$, $c=C_i$, $c'=C'_i$, $x=C_{i+1}$,
      $x'=C'_{i+1}$; its hypotheses are the carry recurrences of $X,Y$ and of $Y,X$ at $i$ and
      the lines of $\mathrm{Inv}_i$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 15) _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ commStepLaw_valid (k := 3) (by decide) _
          (commStepLaw_subst (X i) (Y i) (carry X Y i) (carry Y X i) (carry X Y (i + 1))
            (carry Y X (i + 1)))
          (commStep_atoms hX hY hi) (by omega)
          (((hR _ X Y n M e i hX hY hi).mono_depth.append
            (hR _ Y X n M e i hY hX hi).mono_depth).append (hline i i le_rfl hi.le))
      /-- Bits ($i<n$): the bit law at $a=X_i$, $b=Y_i$, $c=C_i$, $c'=C'_i$ gives
      $(X+Y)_i\Leftrightarrow(Y+X)_i$ from the lines of $\mathrm{Inv}_i$. -/
      have hbits : RealizesEach _ (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
          (BitSeq.eqSeqs (uadd X Y) (uadd Y X) n) :=
        RealizesEach.eqSeqs fun i hi =>
          Law.realizes_step_of_abstract (hτ _) _ commBitLaw_valid (k := 6) (by decide) _
            (commBitLaw_subst (X i) (Y i) (carry X Y i) (carry Y X i))
            (commBit_atoms hX hY hi) (by omega) (hline i n hi.le le_rfl)
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ with two sequents per
      invariant. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep hbits
    case hf => poly_bdd⟩

/-- The generator of `uaddCommLaw.pack`. -/
def uaddCommLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (uaddCommLaw.pack τ κ).1 V X Y n

/-- `uaddCommLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddcommlaw-realized"
  (statement := /-- The statement `uaddCommLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddCommLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        (uaddCommLaw X Y n).Realized (uaddCommLaw.gen τ κ V X Y n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddCommLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddCommLaw_derivable`, from the pack. -/
theorem uaddCommLaw_derivable' : type_of% @uaddCommLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := uaddCommLaw_realized hτ hκ
  ⟨c, fun X Y n M e h1 h2 =>
    (hc X Y n M e h1 h2).derivable⟩

/-- `ultZeroLaw_derivable` (`ArithImpl/AddLawsOrder.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def ultZeroLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
          (ultZeroLaw X Y n).Realized (ρ V X Y n) (e + 14) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := borrowRec_realizesEach hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $B_i=B_i(X,Y)$. The invariant at position $i$ is the sequent
      $\mathrm{Inv}_i=(B_i\Rightarrow)$. The derivation has depth $e+13$ (the borrow
      recurrence). -/
      let H : Set (Sequent V) := {H | H ∈ (ultZeroLaw X Y n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i => [[borrow X Y i] ⟹ []]
      /-- The hypotheses $Y_i\Rightarrow$ of the law, and the lines of the invariants. -/
      have hY0 : ∀ k, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 14) _
          (BitSeq.zeroSeqs Y 0 n) := fun k =>
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl hP) (fun i _ hb => hY i hb)).mono_depth
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 14) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) hik
          (fun P hP => (ultZeroInv_bdd hX hY (hik.trans hk) P hP).1)
          (fun P hP => (ultZeroInv_bdd hX hY (hik.trans hk) P hP).2)).mono_depth
      /-- Base: $B_0$ is the empty disjunction. -/
      have h0 : RealizesEach _ H (e + 14) _ (Inv 0) :=
        RealizesEach.single (borrow_zero_realizes X Y (by omega))
      /-- Step ($i<n$): the step law at $x=X_i$, $y=Y_i$, $b=B_i$, $b'=B_{i+1}$; its hypotheses
      are the borrow recurrence at $i$, the hypothesis $Y_i\Rightarrow$ of the law and the line
      of $\mathrm{Inv}_i$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 14) _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ ultZeroStepLaw_valid (k := 4) (by decide) _
          (ultZeroStepLaw_subst (X i) (Y i) (borrow X Y i) (borrow X Y (i + 1)))
          (ultZeroStep_atoms hX hY hi) (by omega)
          ((hR _ X Y n M e i hX hY hi).mono_depth.append
            (RealizesEach.cons ((hY0 i).zeroSeqs_bit (Nat.zero_le i) hi) (hline i i le_rfl hi.le)))
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ with one sequent per invariant;
      the conclusion is the line of $\mathrm{Inv}_n$. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
        (hline n n le_rfl le_rfl)
    case hf => poly_bdd⟩

/-- The generator of `ultZeroLaw.pack`. -/
def ultZeroLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (ultZeroLaw.pack τ κ).1 V X Y n

/-- `ultZeroLaw_derivable` with the generator named. -/
@[blueprint "uni:ultzerolaw-realized"
  (statement := /-- The statement `ultZeroLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem ultZeroLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        (ultZeroLaw X Y n).Realized (ultZeroLaw.gen τ κ V X Y n) (e + 14)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (ultZeroLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `ultZeroLaw_derivable`, from the pack. -/
theorem ultZeroLaw_derivable' : type_of% @ultZeroLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := ultZeroLaw_realized hτ hκ
  ⟨c, fun X Y n M e h1 h2 =>
    (hc X Y n M e h1 h2).derivable⟩

/-- `ultAsymmLaw_derivable` (`ArithImpl/AddLawsOrder.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library after renaming. -/
def ultAsymmLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
          (ultAsymmLaw X Y n).Realized (ρ V X Y n) (e + 14) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := borrowRec_realizesEach hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X Y n M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $B_i=B_i(X,Y)$, $B'_i=B_i(Y,X)$. The invariant at position $i$ is the
      sequent $\mathrm{Inv}_i=(B_i,B'_i\Rightarrow)$. The derivation has depth $e+13$ (the
      borrow recurrence). -/
      let H : Set (Sequent V) := {H | H ∈ (ultAsymmLaw X Y n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i => [[borrow X Y i, borrow Y X i] ⟹ []]
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 14) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) hik
          (fun P hP => (ultAsymmInv_bdd hX hY (hik.trans hk) P hP).1)
          (fun P hP => (ultAsymmInv_bdd hX hY (hik.trans hk) P hP).2)).mono_depth
      /-- Base: $B_0$ is the empty disjunction; weakening. -/
      have h0 : RealizesEach _ H (e + 14) _ (Inv 0) :=
        RealizesEach.single ((borrow_zero_realizes X Y (by omega)).weaken_le
          (Γ' := [borrow X Y 0, borrow Y X 0]) (Δ' := []) (L := 2 * carrySize n (M + 1) + 1)
          (by simp) (List.Subset.refl _)
          ((ultAsymmInv_bdd hX hY (Nat.zero_le n) _ (List.mem_singleton_self _)).1.trans
            (by omega))
          (ultAsymmInv_bdd hX hY (Nat.zero_le n) _ (List.mem_singleton_self _)).2)
      /-- Step ($i<n$): the step law at $x=X_i$, $y=Y_i$, $b=B_i$, $b_2=B'_i$, $b'=B_{i+1}$,
      $b_2'=B'_{i+1}$; its hypotheses are the borrow recurrences of $X,Y$ and of $Y,X$ at $i$
      and the line of $\mathrm{Inv}_i$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 14) _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ ultAsymmStepLaw_valid (k := 4) (by decide) _
          (ultAsymmStepLaw_subst (X i) (Y i) (borrow X Y i) (borrow Y X i) (borrow X Y (i + 1))
            (borrow Y X (i + 1)))
          (borrowPair_atoms hX hY hi) (by omega)
          (((hR _ X Y n M e i hX hY hi).mono_depth.append
            (hR _ Y X n M e i hY hX hi).mono_depth).append (hline i i le_rfl hi.le))
      /-- Assembly: the unrolled induction over $i=0,\dots,n$ with one sequent per invariant;
      the conclusion is the line of $\mathrm{Inv}_n$. -/
      exact RealizesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
        (hline n n le_rfl le_rfl)
    case hf => poly_bdd⟩

/-- The generator of `ultAsymmLaw.pack`. -/
def ultAsymmLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X Y : BitSeq V) (n : ℕ) :
    List (Derivation V) :=
  (ultAsymmLaw.pack τ κ).1 V X Y n

/-- `ultAsymmLaw_derivable` with the generator named. -/
@[blueprint "uni:ultasymmlaw-realized"
  (statement := /-- The statement `ultAsymmLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultAsymmLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} (X Y : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        (ultAsymmLaw X Y n).Realized (ultAsymmLaw.gen τ κ V X Y n) (e + 14)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (ultAsymmLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `ultAsymmLaw_derivable`, from the pack. -/
theorem ultAsymmLaw_derivable' : type_of% @ultAsymmLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := ultAsymmLaw_realized hτ hκ
  ⟨c, fun X Y n M e h1 h2 =>
    (hc X Y n M e h1 h2).derivable⟩

end ArithImpl

end TC0SubExp
