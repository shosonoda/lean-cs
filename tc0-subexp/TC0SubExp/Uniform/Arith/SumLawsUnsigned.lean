import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount

/-!
# The derivations of `ArithImpl/SumLawsUnsigned.lean` named

The twin of `TC0SubExp/ArithImpl/SumLawsUnsigned.lean`: for every statement that produces a
derivation, in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the
statement with the generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming
(completed by hand where needed).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `_root_.TC0SubExp.PTK.DerivesEach.of_eq` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations
named: a pack without a constant. The proof is the proof of the library after renaming. -/
def _root_.TC0SubExp.PTK.of_eq_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → List (Sequent V) → List (Sequent V) →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {Ps Qs : List (Sequent V)}
        {π₁ : List (Derivation V)} [DecidableEq V] (_ : RealizesEach π₁ hyps d s Ps) (_ : Ps = Qs),
          RealizesEach (ρ V Ps Qs π₁) hyps d s Qs} :=
  ⟨_, by
    intro V hyps d s Ps Qs π₁ _ h e
    exact (e ▸ h
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.of_eq_each.pack`. -/
def _root_.TC0SubExp.PTK.of_eq_each.gen (V : Type u) [DecidableEq V] (Ps Qs : List (Sequent V))
    (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.of_eq_each.pack).1 V Ps Qs π₁

/-- `_root_.TC0SubExp.PTK.DerivesEach.of_eq` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-of-eq-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.of\_eq` of the library with
    its derivations named: the generator of this pack, a function of the data of the statement and
    not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.of_eq :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {Ps Qs : List (Sequent V)}
      {π₁ : List (Derivation V)} [DecidableEq V] (_ : RealizesEach π₁ hyps d s Ps) (_ : Ps = Qs),
        RealizesEach (_root_.TC0SubExp.PTK.of_eq_each.gen V Ps Qs π₁) hyps d s Qs :=
  (_root_.TC0SubExp.PTK.of_eq_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.of_eq`, from the pack. -/
theorem _root_.TC0SubExp.PTK.of_eq_each' : type_of% @TC0SubExp.PTK.DerivesEach.of_eq.{u} := by
  classical
  intro V hyps d s Ps Qs h e
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((_root_.TC0SubExp.PTK.RealizesEach.of_eq) h' e).derivesEach

/-- `_root_.TC0SubExp.PTK.DerivesEach.iffSeqs_congr` (`ArithImpl/SumLawsUnsigned.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.iffSeqs_congr_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → Formula V → Formula V →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {F G F' G' : Formula V}
        {π₁ : List (Derivation V)} [DecidableEq V]
        (_ : RealizesEach π₁ hyps d s (Formula.iffSeqs F G)) (_ : F = F') (_ : G = G'),
          RealizesEach (ρ V F G F' G' π₁) hyps d s (Formula.iffSeqs F' G')} :=
  ⟨_, by
    intro V hyps d s F G F' G' π₁ _ h hF hG
    exact (hF ▸ hG ▸ h
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.iffSeqs_congr_each.pack`. -/
def _root_.TC0SubExp.PTK.iffSeqs_congr_each.gen (V : Type u) [DecidableEq V] (F G F' G' : Formula V)
    (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.iffSeqs_congr_each.pack).1 V F G F' G' π₁

/-- `_root_.TC0SubExp.PTK.DerivesEach.iffSeqs_congr` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-iffseqs-congr-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.iffSeqs\_congr` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.iffSeqs_congr :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {F G F' G' : Formula V}
      {π₁ : List (Derivation V)} [DecidableEq V]
      (_ : RealizesEach π₁ hyps d s (Formula.iffSeqs F G)) (_ : F = F') (_ : G = G'),
        RealizesEach (_root_.TC0SubExp.PTK.iffSeqs_congr_each.gen V F G F' G' π₁) hyps d s
          (Formula.iffSeqs F' G') :=
  (_root_.TC0SubExp.PTK.iffSeqs_congr_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.iffSeqs_congr`, from the
pack. -/
theorem _root_.TC0SubExp.PTK.iffSeqs_congr_each' :
    type_of% @TC0SubExp.PTK.DerivesEach.iffSeqs_congr.{u} := by
  classical
  intro V hyps d s F G F' G' h hF hG
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((_root_.TC0SubExp.PTK.RealizesEach.iffSeqs_congr) h' hF hG).derivesEach

/-- `_root_.TC0SubExp.PTK.Derives.zero_congr` (`ArithImpl/SumLawsUnsigned.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.zero_congr.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {A A' : Formula V} {π₁ : Derivation V}
        [DecidableEq V] (_ : Realizes π₁ hyps d s ([A] ⟹ [])) (_ : A = A'),
          Realizes (ρ V A A' π₁) hyps d s ([A'] ⟹ [])} :=
  ⟨_, by
    intro V hyps d s A A' π₁ _ h e
    exact (e ▸ h
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.zero_congr.pack`. -/
def _root_.TC0SubExp.PTK.zero_congr.gen (V : Type u) [DecidableEq V] (A A' : Formula V)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.zero_congr.pack).1 V A A' π₁

/-- `_root_.TC0SubExp.PTK.Derives.zero_congr` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-zero-congr-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.zero\_congr` of the library with
    its derivations named: the generator of this pack, a function of the data of the statement and
    not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.zero_congr :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {A A' : Formula V} {π₁ : Derivation V}
      [DecidableEq V] (_ : Realizes π₁ hyps d s ([A] ⟹ [])) (_ : A = A'),
        Realizes (_root_.TC0SubExp.PTK.zero_congr.gen V A A' π₁) hyps d s ([A'] ⟹ []) :=
  (_root_.TC0SubExp.PTK.zero_congr.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.zero_congr`, from the pack. -/
theorem _root_.TC0SubExp.PTK.zero_congr' : type_of% @TC0SubExp.PTK.Derives.zero_congr.{u} := by
  classical
  intro V hyps d s A A' h e
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.zero_congr) h' e).derives

/-- `uaddSplitLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddSplitLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P R : BitSeq V) (a w M e : ℕ),
        BitSeq.Bounded P (a + w) M e → BitSeq.Bounded R (a + w) M e →
          (uaddSplitLaw P R a w).Realized (ρ V P R a w) (e + 15) (c * ((a + w + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hRec⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ P R a w M e hP hR => ?main⟩
    case main =>
      /-- The horizon is $n=a+w$; all sizes are expressed in $n$ and $M$. -/
      obtain ⟨n, hn⟩ : ∃ n, n = a + w := ⟨_, rfl⟩
      rw [← hn] at hP hR ⊢
      refine Law.Realized.of_le ?core le_rfl (hc n M)
      /-- Notation: $P'=(P_a,P_{a+1},\dots)$, $R'=(R_a,R_{a+1},\dots)$. The invariant at
      position $j\le w$ is $\mathrm{Inv}_j=(C_{a+j}(P,R)\Leftrightarrow C_j(P',R'))$ (two
      sequents). The derivation has depth $e+12$ (the carry recurrence). -/
      have hw : w ≤ n := by omega
      let H : Set (Sequent V) := {H | H ∈ (uaddSplitLaw P R a w).hyps}
      let Inv : ℕ → List (Sequent V) := fun j =>
        Formula.iffSeqs (carry P R (a + j)) (carry (BitSeq.shift a P) (BitSeq.shift a R) j)
      have hP' : BitSeq.Bounded (BitSeq.shift a P) w M e := bounded_shift hP hn.ge
      have hR' : BitSeq.Bounded (BitSeq.shift a R) w M e := bounded_shift hR hn.ge
      have hline : ∀ j k, j ≤ k → k ≤ w →
          RealizesEach _ (H ∪ {S | ∃ i ≤ k, S ∈ Inv i}) (e + 15) _ (Inv j) := fun j k hjk hk =>
        (RealizesEach.iffSeqs_of_hyps (fun S hS => Or.inr ⟨j, hjk, hS⟩)
          (size_depth_carry_le hP hR (by omega : a + j ≤ n))
          (size_depth_carry_shift_le hP hR (by omega : a + j ≤ n))).mono_depth
      /-- Base: $C_a(P,R)\Rightarrow$ is the hypothesis of the law and $C_0(P',R')$ is the
      empty disjunction: two false formulas are equivalent. -/
      have h0 : RealizesEach _ H (e + 15) _ (Inv 0) :=
        RealizesEach.iffSeqs_of_false (M := carrySize n M)
          (realizes_zero_of_hyp (List.mem_singleton_self _)
            (size_depth_carry_le hP hR (by omega : a ≤ n))).mono_depth
          (carry_zero_realizes (BitSeq.shift a P) (BitSeq.shift a R)).mono_depth
          (bdd_mono (size_depth_carry_le hP hR (by omega : a ≤ n)))
          (bdd_mono (size_depth_carry_shift_le hP hR (by omega : a + 0 ≤ n)))
      /-- Step ($j<w$): the step law at $p=P_{a+j}$, $r=R_{a+j}$, $c=C_{a+j}(P,R)$,
      $c'=C_j(P',R')$, $u=C_{a+j+1}(P,R)$, $u'=C_{j+1}(P',R')$; its hypotheses are the carry
      recurrences of $P,R$ at $a+j$ and of $P',R'$ at $j$ and the lines of $\mathrm{Inv}_j$. -/
      have hstep : ∀ j < w,
          RealizesEach _ (H ∪ {S | ∃ i ≤ j, S ∈ Inv i}) (e + 15) _ (Inv (j + 1)) := fun j hj =>
        Law.realizes_step_of_abstract (hτ _) _ uaddSplitStepLaw_valid (k := 3) (by decide) _
          (uaddSplitStepLaw_subst (P (a + j)) (R (a + j)) (carry P R (a + j))
            (carry (BitSeq.shift a P) (BitSeq.shift a R) j) (carry P R (a + j + 1))
            (carry (BitSeq.shift a P) (BitSeq.shift a R) (j + 1)))
          (uaddSplitStep_atoms hP hR (by omega : a + j < n)) (by omega)
          (((hRec _ P R n M e (a + j) hP hR (by omega)).mono_depth.append
            ((hRec _ (BitSeq.shift a P) (BitSeq.shift a R) w M e j hP' hR' hj).mono_bounds
              (by omega) (polyBound_mono hw le_rfl))).append (hline j j le_rfl hj.le))
      /-- Bits ($j<w$): the bit law gives $(P+R)_{a+j}\Leftrightarrow(P'+R')_j$ from the lines
      of $\mathrm{Inv}_j$. -/
      have hbits : RealizesEach _ (H ∪ {S | ∃ i ≤ w, S ∈ Inv i}) (e + 15) _
          (BitSeq.eqSeqs (BitSeq.shift a (uadd P R))
            (uadd (BitSeq.shift a P) (BitSeq.shift a R)) w) :=
        RealizesEach.eqSeqs fun j hj =>
          Law.realizes_step_of_abstract (hτ _) _ uaddSplitBitLaw_valid (k := 6) (by decide) _
            (uaddSplitBitLaw_subst (P (a + j)) (R (a + j)) (carry P R (a + j))
              (carry (BitSeq.shift a P) (BitSeq.shift a R) j))
            (uaddSplitBit_atoms hP hR (by omega : a + j < n)) (by omega)
            (hline j w hj.le le_rfl)
      /-- Assembly: the unrolled induction over $j=0,\dots,w$ with two sequents per invariant;
      the second conclusion is the last invariant. The number $w$ of steps is at most $n$. -/
      have fin := RealizesEach.of_invariant Inv w (ℓ := 2) (fun _ _ => le_rfl) h0 hstep
        (hbits.append (hline w w le_rfl le_rfl))
      have fin' := fin.mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _) _)
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `uaddSplitLaw.pack`. -/
def uaddSplitLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (P R : BitSeq V)
    (a w : ℕ) :
    List (Derivation V) :=
  (uaddSplitLaw.pack τ κ).1 V P R a w

/-- `uaddSplitLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddsplitlaw-realized"
  (statement := /-- The statement `uaddSplitLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddSplitLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (P R : BitSeq V) (a w M e : ℕ),
      BitSeq.Bounded P (a + w) M e → BitSeq.Bounded R (a + w) M e →
        (uaddSplitLaw P R a w).Realized (uaddSplitLaw.gen τ κ V P R a w) (e + 15)
          (c * ((a + w + 1) * (M + 1)) ^ c) :=
  (uaddSplitLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddSplitLaw_derivable`, from the pack. -/
theorem uaddSplitLaw' : type_of% @TC0SubExp.ArithImpl.uaddSplitLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := uaddSplitLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V P R a w M e h1 h2
  exact (hc P R a w M e h1 h2).derivable

/-- `uaddDisjoint_derivesEach` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddDisjoint.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → BitSeq V → ℕ →
         (ℕ → List (Derivation V)) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V]
        (hyps : Set (Sequent V)) (P Q Z : BitSeq V) (n M e D t : ℕ),
        BitSeq.Bounded P n M e → BitSeq.Bounded Q n M e → BitSeq.Bounded Z n M e → e + 12 ≤ D →
        (∀ i < n, RealizesEach (π₁ i) hyps D t (uaddDisjointSeqs (P i) (Q i) (Z i))) →
          RealizesEach (ρ V P Q Z n π₁) hyps D (c * ((n + 1) * (M + t + 1)) ^ c)
            (BitSeq.eqSeqs (uadd P Q) Z n ++ [[carry P Q n] ⟹ []])} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hRec⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ _ hyps P Q Z n M e D t hP hQ hZ hD
      hd => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+t$. The invariant at
      position $i$ is the one sequent $\mathrm{Inv}_i=(C_i(P,Q)\Rightarrow)$: no carry occurs.
      The derivation has depth $e+12$ (the carry recurrence). -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc n M₁)
      have hP₁ : BitSeq.Bounded P n M₁ e := hP.mono_bdd
      have hQ₁ : BitSeq.Bounded Q n M₁ e := hQ.mono_bdd
      have hZ₁ : BitSeq.Bounded Z n M₁ e := hZ.mono_bdd
      let Inv : ℕ → List (Sequent V) := fun i => [[carry P Q i] ⟹ []]
      /-- The given derivations at position $i$ and the lines of the invariants. -/
      have hd' : ∀ k i, i < n → RealizesEach _ (hyps ∪ {S | ∃ j ≤ k, S ∈ Inv j}) D M₁
          (uaddDisjointSeqs (P i) (Q i) (Z i)) := fun k i hi =>
        ((hd i hi).mono_bounds le_rfl (by omega)).mono_hyps Set.subset_union_left
      have hline : ∀ i k, i ≤ k → k ≤ n →
          Realizes _ (hyps ∪ {S | ∃ j ≤ k, S ∈ Inv j}) D _ ([carry P Q i] ⟹ []) :=
        fun i k hik hk => (realizes_zero_of_hyp (Or.inr ⟨i, hik, List.mem_singleton_self _⟩)
          (size_depth_carry_le hP₁ hQ₁ (hik.trans hk))).mono_depth
      /-- Base: $C_0$ is the empty disjunction. -/
      have h0 : RealizesEach _ hyps D _ (Inv 0) :=
        RealizesEach.single (carry_zero_realizes P Q).mono_depth
      /-- Step ($i<n$): the step law at $p=P_i$, $q=Q_i$, $c=C_i$, $u=C_{i+1}$; its hypotheses
      are the carry recurrence at $i$, the given sequent $P_i,Q_i\Rightarrow$ and the line of
      $\mathrm{Inv}_i$. -/
      have hstep : ∀ i < n,
          RealizesEach _ (hyps ∪ {S | ∃ j ≤ i, S ∈ Inv j}) D _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ uaddDisjointStepLaw_valid (k := 3) (by decide) _
          (uaddDisjointStepLaw_subst (P i) (Q i) (carry P Q i) (carry P Q (i + 1)))
          (carryStep_atoms hP₁ hQ₁ hi) (by omega)
          ((hRec _ P Q n M₁ e i hP₁ hQ₁ hi).mono_depth.append
            (RealizesEach.cons (hd' i i hi).head (RealizesEach.single (hline i i le_rfl hi.le))))
      /-- Bits ($i<n$): the bit law gives $(P+Q)_i\Leftrightarrow Z_i$ from the four given
      sequents at $i$ and the line of $\mathrm{Inv}_i$. -/
      have hbits : RealizesEach _ (hyps ∪ {S | ∃ j ≤ n, S ∈ Inv j}) D _
          (BitSeq.eqSeqs (uadd P Q) Z n) :=
        RealizesEach.eqSeqs fun i hi =>
          Law.realizes_step_of_abstract (hτ _) _ uaddDisjointBitLaw_valid (k := 6) (by decide) _
            (uaddDisjointBitLaw_subst (P i) (Q i) (Z i) (carry P Q i))
            (uaddDisjointBit_atoms hP₁ hQ₁ hZ₁ hi) (by omega)
            ((hd' n i hi).append (RealizesEach.single (hline i n hi.le le_rfl)))
      /-- Assembly: the unrolled induction with one sequent per invariant; the second
      conclusion is the last invariant. -/
      have fin := RealizesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
        (hbits.append (RealizesEach.single (hline n n le_rfl le_rfl)))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `uaddDisjoint.pack`. -/
def uaddDisjoint.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (P Q Z : BitSeq V) (n : ℕ) (π₁ : ℕ → List (Derivation V)) :
    List (Derivation V) :=
  (uaddDisjoint.pack τ κ).1 V P Q Z n π₁

/-- `uaddDisjoint_derivesEach` with the generator named. -/
@[blueprint "uni:uadddisjoint-realized"
  (statement := /-- The statement `uaddDisjoint\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddDisjoint_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ : ℕ → List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (P Q Z : BitSeq V) (n M e D t : ℕ),
      BitSeq.Bounded P n M e → BitSeq.Bounded Q n M e → BitSeq.Bounded Z n M e → e + 12 ≤ D →
      (∀ i < n, RealizesEach (π₁ i) hyps D t (uaddDisjointSeqs (P i) (Q i) (Z i))) →
        RealizesEach (uaddDisjoint.gen τ κ V P Q Z n π₁) hyps D (c * ((n + 1) * (M + t + 1)) ^ c)
          (BitSeq.eqSeqs (uadd P Q) Z n ++ [[carry P Q n] ⟹ []]) :=
  (uaddDisjoint.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddDisjoint_derivesEach`, from the pack. -/
theorem uaddDisjoint' : type_of% @TC0SubExp.ArithImpl.uaddDisjoint_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := uaddDisjoint_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps P Q Z n M e D t h1 h2 h3 h4 h5
  choose! π₁' h5' using fun u1 u2 => (h5 u1 u2).exists_realizesEach
  exact (hc hyps P Q Z n M e D t h1 h2 h3 h4 h5').derivesEach

/-- `maskSplit_disjoint_derivesEach` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named:
a pack without a constant. The generator branches on the parity of the block of `i`, as the
library proof does (`blockMask_cases`). -/
def maskSplit_disjoint.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (b : ℕ) (X : BitSeq V) (i : ℕ)
        {M e D : ℕ} (_ : (X i).size ≤ M ∧ (X i).depth ≤ e) (_ : e + 3 ≤ D),
          RealizesEach (ρ V b X i) hyps D
            (((uaddDisjointLeftLaw (var 0) : Law (Fin 1)).stepConst +
                (uaddDisjointRightLaw (var 0) : Law (Fin 1)).stepConst) * (M + 1))
            (uaddDisjointSeqs (blockMask b 0 X i) (blockMask b 1 X i) (X i))} :=
  ⟨fun V _ b X i => if (i / b) % 2 = 0 then
      derivableOfAbstract.gen τ (uaddDisjointLeftLaw (var 0) : Law (Fin 1)) ![X i]
    else derivableOfAbstract.gen τ (uaddDisjointRightLaw (var 0) : Law (Fin 1)) ![X i],
  fun hτ {V} {hyps} _ b X i {M e D} hX hD => by
    by_cases h : (i / b) % 2 = 0
    · have h0 : blockMask b 0 X i = X i := ite_eq_left h
      have h1 : blockMask b 1 X i = Formula.bot := ite_eq_right (by omega)
      simp only [h, ↓reduceIte]
      rw [h0, h1]
      exact (((derivableOfAbstract.pack τ _ ![X i]).2 (hτ _) uaddDisjointLeftLaw_valid (k := 3)
        (by decide) (uaddDisjointLeftLaw_subst (X i)) (bdd_vecCons hX bdd_vecEmpty)).apply_nil
          rfl).mono_bounds hD (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · have h0 : blockMask b 0 X i = Formula.bot := ite_eq_right h
      have h1 : blockMask b 1 X i = X i := ite_eq_left (by omega)
      simp only [h, ↓reduceIte]
      rw [h0, h1]
      exact (((derivableOfAbstract.pack τ _ ![X i]).2 (hτ _) uaddDisjointRightLaw_valid (k := 3)
        (by decide) (uaddDisjointRightLaw_subst (X i)) (bdd_vecCons hX bdd_vecEmpty)).apply_nil
          rfl).mono_bounds hD (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))⟩

/-- The generator of `maskSplit_disjoint.pack`. -/
def maskSplit_disjoint.gen (τ : TautFam) (V : Type u) [DecidableEq V] (b : ℕ) (X : BitSeq V) (i : ℕ)
    :
    List (Derivation V) :=
  (maskSplit_disjoint.pack τ).1 V b X i

/-- `maskSplit_disjoint_derivesEach` with the generator named. -/
@[blueprint "uni:masksplit-disjoint-realized"
  (statement := /-- The statement `maskSplit\_disjoint\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem maskSplit_disjoint_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∀ {V : Type u} {hyps : Set (Sequent V)} [DecidableEq V] (b : ℕ) (X : BitSeq V) (i : ℕ)
      {M e D : ℕ} (_ : (X i).size ≤ M ∧ (X i).depth ≤ e) (_ : e + 3 ≤ D),
        RealizesEach (maskSplit_disjoint.gen τ V b X i) hyps D
          (((uaddDisjointLeftLaw (var 0) : Law (Fin 1)).stepConst +
              (uaddDisjointRightLaw (var 0) : Law (Fin 1)).stepConst) * (M + 1))
          (uaddDisjointSeqs (blockMask b 0 X i) (blockMask b 1 X i) (X i)) :=
  (maskSplit_disjoint.pack τ).2 hτ

/-- The statement of the library, `maskSplit_disjoint_derivesEach`, from the pack. -/
theorem maskSplit_disjoint' : type_of% @TC0SubExp.ArithImpl.maskSplit_disjoint_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  intro V hyps b X i M e D hX hD
  exact ((maskSplit_disjoint_realizesEach hτ) b X i hX hD).derivesEach

/-- `maskSplitLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def maskSplitLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (b n M e : ℕ),
        BitSeq.Bounded X n M e →
          (maskSplitLaw X b n).Realized (ρ V X b n) (e + 15) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cD, hDj⟩ := uaddDisjoint_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ X b n M e hX =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- The two masks are $(n,M+1,e+1)$-bounded and disjoint with disjunction $X$, position
      by position: addition of disjoint operands. The derivation has depth $e+13$. -/
      have fin := (hDj {H | H ∈ (maskSplitLaw X b n).hyps} (blockMask b 0 X) (blockMask b 1 X) X
        n (M + 1) (e + 1) (e + 15) _ (bounded_blockMask hX b 0) (bounded_blockMask hX b 1)
        hX.mono_bdd (by omega)
        (fun i hi => maskSplit_disjoint_realizesEach hτ b X i (hX i hi) (by omega))).left
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `maskSplitLaw.pack`. -/
def maskSplitLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (X : BitSeq V)
    (b n : ℕ) :
    List (Derivation V) :=
  (maskSplitLaw.pack τ κ).1 V X b n

/-- `maskSplitLaw_derivable` with the generator named. -/
@[blueprint "uni:masksplitlaw-realized"
  (statement := /-- The statement `maskSplitLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem maskSplitLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (b n M e : ℕ),
      BitSeq.Bounded X n M e →
        (maskSplitLaw X b n).Realized (maskSplitLaw.gen τ κ V X b n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (maskSplitLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `maskSplitLaw_derivable`, from the pack. -/
theorem maskSplitLaw' : type_of% @TC0SubExp.ArithImpl.maskSplitLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := maskSplitLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V X b n M e h1
  exact (hc X b n M e h1).derivable

/-- `winCatConsLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming; the bits in
the windows are indexed by the position (`hbitw'`). -/
def winCatConsLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b par : ℕ) (X : BitSeq V) (Xs : List (BitSeq V))
        (n M e : ℕ),
        1 ≤ b → par ≤ 1 → Xs.length + 1 ≤ 2 ^ b →
        (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
          (winCatConsLaw b par X Xs n).Realized (ρ V b par X Xs n) (e + 24)
            (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cS, hSp⟩ := uaddSplitLaw_realized hτ hκ
    obtain ⟨cT, hTa⟩ := tallyAddLaw_realized hτ hκ
    obtain ⟨cZ, hZe⟩ := uaddZeroLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc =>
      ⟨c, fun {V} _ b par X Xs n M e hb hpar hm hbd => ?main⟩
    case main =>
      /-- All sizes are expressed in $N=n+m+2^b$ and $M$. Notation:
      $E=\mathrm{cat}_{b,p}(\Lambda)$, $E'=\mathrm{cat}_{b,p}(\Lambda')$, $Y=X|_{b,p}$; they
      are $(n+b,K,e+4)$-bounded with $K=N^2(2N^2M+4)+1+M$. The window of the block $2r+p$
      starts at $a_r=(2r+p)b$. -/
      obtain ⟨N, hN⟩ : ∃ N, N = n + Xs.length + 2 ^ b := ⟨_, rfl⟩
      rw [← hN]
      refine Law.Realized.of_le ?core le_rfl (hc N M)
      have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
      have hn₁N : n + b ≤ N := by omega
      have hpb : par * b ≤ b := by simpa using Nat.mul_le_mul_right b hpar
      have hℓ' : (Xs.length + 1) * (2 ^ b - 1) ≤ N * N := winCatCons_length_le hN
      have hℓ : Xs.length * (2 ^ b - 1) ≤ N * N :=
        (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hℓ'
      have hcap : ∀ a, (wlist Xs a b).length + 2 ^ b ≤ 2 ^ (2 * b) := fun a => by
        rw [length_wlist]
        exact winCatCons_capacity hm
      have hlenN : ∀ a, (wlist Xs a b).length + 2 ^ b ≤ N * N := fun a => by
        rw [length_wlist]
        exact winCatCons_tally_le hN
      have hXb : BitSeq.Bounded X (n + 2 * b) M e := hbd X List.mem_cons_self
      have hXs : ∀ Z ∈ Xs, BitSeq.Bounded Z (n + 2 * b) M e := fun Z hZ =>
        hbd Z (List.mem_cons_of_mem _ hZ)
      obtain ⟨K, hK⟩ : ∃ K, K = N * N * (2 * (N * N * M) + 4) + 1 + M := ⟨_, rfl⟩
      obtain ⟨E, hEd⟩ : ∃ E : BitSeq V, E = winCat b par fun q => wlist Xs (q * b) b :=
        ⟨_, rfl⟩
      obtain ⟨E', hE'd⟩ : ∃ E' : BitSeq V,
          E' = winCat b par fun q => wlist (X :: Xs) (q * b) b := ⟨_, rfl⟩
      obtain ⟨Y, hYd⟩ : ∃ Y : BitSeq V, Y = blockMask b par X := ⟨_, rfl⟩
      have hE : BitSeq.Bounded E (n + b) K (e + 4) := by
        rw [hEd]
        exact (bounded_winCat_wlist par (fun Z hZ => (hXs Z hZ).mono (by omega) le_rfl le_rfl)
          hℓ).mono_bdd
      have hY : BitSeq.Bounded Y (n + b) K (e + 4) := by
        rw [hYd]
        exact ((bounded_blockMask hXb b par).mono (by omega) le_rfl le_rfl).mono_bdd
      /-- The formulas in the window of the block $2r+p$ ($j<2b$), below $pb$, and the
      locality of the addition. -/
      have hEw : ∀ r j, j < 2 * b → E ((2 * r + par) * b + j) =
          tally (wlist Xs ((2 * r + par) * b) b) j := fun r j hj => by
        rw [hEd]
        exact winCat_window b par _ r hj
      have hE'w : ∀ r j, j < 2 * b → E' ((2 * r + par) * b + j) =
          tally (wblock X ((2 * r + par) * b) b ++ wlist Xs ((2 * r + par) * b) b) j :=
        fun r j hj => by
          rw [hE'd]
          exact winCatCons_window b par X Xs r hj
      have hYw : ∀ r j, j < 2 * b → Y ((2 * r + par) * b + j) =
          BitSeq.take b (BitSeq.shift ((2 * r + par) * b) X) j := fun r j hj => by
        rw [hYd]
        exact blockMask_window hpar X r hj
      have hElow : ∀ i, i < par * b → E i = E' i := fun i hi => by
        rw [hEd, hE'd]
        exact (winCat_bot _ hi).trans (winCat_bot _ hi).symm
      have hYlow : ∀ i, i < par * b → Formula.bot = Y i := fun i hi => by
        rw [hYd]
        exact (blockMask_low hpar X hi).symm
      have hloc : ∀ r j, j < 2 * b →
          uadd (tally (wlist Xs ((2 * r + par) * b) b))
            (BitSeq.take b (BitSeq.shift ((2 * r + par) * b) X)) j =
          uadd (BitSeq.shift ((2 * r + par) * b) E) (BitSeq.shift ((2 * r + par) * b) Y) j :=
        fun r j hj => (uadd_congr (fun k hk => hEw r k (by omega))
          (fun k hk => hYw r k (by omega))).symm
      have hlocc : ∀ r,
          carry (tally (wlist Xs ((2 * r + par) * b) b))
            (BitSeq.take b (BitSeq.shift ((2 * r + par) * b) X)) (2 * b) =
          carry (BitSeq.shift ((2 * r + par) * b) E) (BitSeq.shift ((2 * r + par) * b) Y)
            (2 * b) :=
        fun r => (carry_congr (fun k hk => hEw r k hk) (fun k hk => hYw r k hk)).symm
      have hsucc : ∀ r, (2 * r + par) * b + 2 * b = (2 * (r + 1) + par) * b := fun r => by ring
      have hpos : ∀ r, r ≤ n / (2 * b) → (2 * r + par) * b ≤ n + b := fun r hr =>
        winCatCons_start_le hpar hr
      /-- The invariant of the unrolled induction over the windows $r\le\lfloor n/2b\rfloor$
      is the one sequent $\mathrm{Inv}_r=(C_{a_r}(E,Y)\Rightarrow)$: no carry into a
      window. -/
      let H : Set (Sequent V) := {H | H ∈ (winCatConsLaw b par X Xs n).hyps}
      let Inv : ℕ → List (Sequent V) := fun r => [[carry E Y ((2 * r + par) * b)] ⟹ []]
      have hline : ∀ r k, r ≤ k → k ≤ n / (2 * b) →
          Realizes _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 24) _
            ([carry E Y ((2 * r + par) * b)] ⟹ []) := fun r k hrk hk =>
        (realizes_zero_of_hyp (Or.inr ⟨r, hrk, List.mem_singleton_self _⟩)
          (bdd_mono (e' := e + 7) (size_depth_carry_le hE hY (hpos r (hrk.trans hk)))
            (carrySize_mono_left hn₁N K))).mono_depth
      /-- In the window $r$, for a width $w\le2b$ with $a_r+w\le n+b$: the splitting law for
      $E,Y$ at $a_r$ (its hypothesis is the line of $\mathrm{Inv}_r$) and the law of the
      tallies for $\Lambda_{2r+p}$ and the block of $X$ at $a_r$. -/
      have hwin : ∀ r w k, r ≤ k → k ≤ n / (2 * b) → w ≤ 2 * b →
          (2 * r + par) * b + w ≤ n + b →
          RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 24) _
            ((uaddSplitLaw E Y ((2 * r + par) * b) w).concl ++
              (tallyAddLaw (wlist Xs ((2 * r + par) * b) b) X ((2 * r + par) * b) b).concl) :=
        fun r w k hrk hk hw ha =>
        (((hSp E Y ((2 * r + par) * b) w K (e + 4) (hE.mono ha le_rfl le_rfl)
          (hY.mono ha le_rfl le_rfl)).of_le (d' := e + 24) (by omega)
          (polyBound_mono (ha.trans hn₁N) le_rfl)).apply (r := 1) le_rfl le_rfl
          (RealizesEach.single (hline r k hrk hk))).append
        (((hTa (wlist Xs ((2 * r + par) * b) b) X ((2 * r + par) * b) b M e (hcap _)
          (winCatCons_wlist_bdd hXs (by omega)) (fun j hj => hXb _ (by omega))).of_le
          (d' := e + 24) (by omega) (polyBound_mono (hlenN _) le_rfl)).apply_nil rfl)
      /-- Below $pb$ the bits of $Y$ are the formula $\bot$: the zero law at the horizon
      $pb$ gives $E+Y\equiv_{pb}E$ and $C_{pb}(E,Y)\Rightarrow$. -/
      have hYz : RealizesEach _ H (e + 24) 2 (BitSeq.zeroSeqs Y 0 (par * b)) :=
        RealizesEach.zeroSeqs fun i _ hi => Realizes.bot_nil.mono_depth.zero_congr (hYlow i hi)
      have hzero := ((hZe E Y (par * b) K (e + 4) (hE.mono (by omega) le_rfl le_rfl)
        (hY.mono (by omega) le_rfl le_rfl)).of_le (d' := e + 24) (by omega)
        (polyBound_mono (n' := N) (by omega) le_rfl)).apply (r := N) le_rfl
        (length_uaddZeroLaw_hyps E Y (by omega)) hYz
      /-- Base: $a_0=pb$. -/
      have h0 : RealizesEach _ H (e + 24) _ (Inv 0) :=
        RealizesEach.single (hzero.right.head.zero_congr
          (congrArg (carry E Y)
            (by rw [Nat.mul_zero, Nat.zero_add] : par * b = (2 * 0 + par) * b)))
      /-- Step ($r<\lfloor n/2b\rfloor$): the window $r$ at the full width $2b$. -/
      have hstep : ∀ r < n / (2 * b),
          RealizesEach _ (H ∪ {S | ∃ j ≤ r, S ∈ Inv j}) (e + 24) _ (Inv (r + 1)) := fun r hr =>
        RealizesEach.single
          (((hwin r (2 * b) r le_rfl hr.le le_rfl
            ((hsucc r).le.trans (hpos (r + 1) hr))).left.right.iff_mp.cut_append_le
            (Γ₁ := [carry E Y ((2 * r + par) * b + 2 * b)]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
            ((hwin r (2 * b) r le_rfl hr.le le_rfl
              ((hsucc r).le.trans (hpos (r + 1) hr))).right.right.head.zero_congr
              (hlocc r))).zero_congr (congrArg (carry E Y) (hsucc r)))
      /-- Bits in the window $r$, at the position $i=a_r+j<n$: the window at the width
      $j+1$. -/
      have hbitw : ∀ r j, j < 2 * b → (2 * r + par) * b + j < n → r ≤ n / (2 * b) →
          RealizesEach _ (H ∪ {S | ∃ j ≤ n / (2 * b), S ∈ Inv j}) (e + 24) _
            (Formula.iffSeqs (E' ((2 * r + par) * b + j))
              (uadd E Y ((2 * r + par) * b + j))) :=
        fun r j hj hi hr =>
        ((((hwin r (j + 1) (n / (2 * b)) hr le_rfl (by omega) (by omega)).left.left.eqSeqs_bit
          (Nat.lt_succ_self j)).iffSeqs_trans
          (((hwin r (j + 1) (n / (2 * b)) hr le_rfl (by omega) (by omega)).right.left.eqSeqs_bit
            hj).iffSeqs_congr (hloc r j hj) (hE'w r j hj).symm)).iffSeqs_symm)
      /-- A position $i\ge pb$ is $a_r+j$ with $r=\lfloor(i-pb)/2b\rfloor$ and
      $j=(i-pb)\bmod 2b$: the realizer is a function of $i$. -/
      have hbitw' : ∀ i < n, par * b ≤ i →
          RealizesEach _ (H ∪ {S | ∃ j ≤ n / (2 * b), S ∈ Inv j}) (e + 24) _
            (Formula.iffSeqs (E' i) (uadd E Y i)) := fun i hi hW => by
        have h1 : 2 * b * ((i - par * b) / (2 * b)) + (i - par * b) % (2 * b) = i - par * b :=
          Nat.div_add_mod _ _
        have h2 : (2 * ((i - par * b) / (2 * b)) + par) * b =
            2 * b * ((i - par * b) / (2 * b)) + par * b := by ring
        have hi' : (2 * ((i - par * b) / (2 * b)) + par) * b + (i - par * b) % (2 * b) = i := by
          omega
        have hj : (i - par * b) % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
        have hr : (i - par * b) / (2 * b) ≤ n / (2 * b) := Nat.div_le_div_right (by omega)
        exact (hbitw _ _ hj (by omega) hr).iffSeqs_congr (congrArg E' hi')
          (congrArg (uadd E Y) hi')
      /-- Conclusions: a position $i<n$ is below $pb$ (both sides are equivalent to $\bot$)
      or lies in a window. -/
      have hbits : RealizesEach _ (H ∪ {S | ∃ j ≤ n / (2 * b), S ∈ Inv j}) (e + 24) _
          (BitSeq.eqSeqs E' (uadd E Y) n) :=
        RealizesEach.eqSeqs_split (W := par * b)
          (fun i hi hW => (((hzero.mono_hyps Set.subset_union_left).left.eqSeqs_bit
            hW).iffSeqs_symm).iffSeqs_congr (hElow i hW) rfl)
          hbitw'
      /-- Assembly: the unrolled induction over the windows, with one sequent per invariant
      and at most $N$ steps. -/
      have fin := RealizesEach.of_invariant Inv (n / (2 * b)) (ℓ := 1) (fun _ _ => le_rfl) h0
        hstep hbits
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ ((Nat.div_le_self n (2 * b)).trans (by omega : n ≤ N))) _) _)
      subst hK hEd hE'd hYd
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `winCatConsLaw.pack`. -/
def winCatConsLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b par : ℕ)
    (X : BitSeq V) (Xs : List (BitSeq V)) (n : ℕ) :
    List (Derivation V) :=
  (winCatConsLaw.pack τ κ).1 V b par X Xs n

/-- `winCatConsLaw_derivable` with the generator named. -/
@[blueprint "uni:wincatconslaw-realized"
  (statement := /-- The statement `winCatConsLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem winCatConsLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b par : ℕ) (X : BitSeq V) (Xs : List (BitSeq V))
      (n M e : ℕ),
      1 ≤ b → par ≤ 1 → Xs.length + 1 ≤ 2 ^ b → (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
        (winCatConsLaw b par X Xs n).Realized (winCatConsLaw.gen τ κ V b par X Xs n) (e + 24)
          (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (winCatConsLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `winCatConsLaw_derivable`, from the pack. -/
theorem winCatConsLaw' : type_of% @TC0SubExp.ArithImpl.winCatConsLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := winCatConsLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b par X Xs n M e h1 h2 h3 h4
  exact (hc b par X Xs n M e h1 h2 h3 h4).derivable

/-- `usumNilLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def usumNilLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ (V : Type u) [DecidableEq V] (b n : ℕ),
          (usumNilLaw V b n).Realized (ρ V b n) 18 (c * (n + 1) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, h₁⟩ := uaddZeroLaw_realized hτ hκ
    refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun V _ b n => ?main⟩
    case main =>
      /-- The size is expressed in $m=n+1$. The empty sum is the bit sequence
      $\underline0+\underline0$: the zero law gives
      $\underline0+\underline0\equiv_n\underline0$, and the bits of $\underline0$ are the
      formula $\bot$. The derivation has depth $16$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + 1 := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m (by omega))
      have hn : n ≤ m := by omega
      let H : Set (Sequent V) := {H | H ∈ (usumNilLaw V b n).hyps}
      have hz : RealizesEach _ H 18 2 (BitSeq.zeroSeqs (BitSeq.zero : BitSeq V) 0 n) :=
        RealizesEach.zeroSeqs fun i _ _ => Realizes.bot_nil.mono_depth
      have h2 := (((h₁ (BitSeq.zero : BitSeq V) BitSeq.zero n 1 1 (bounded_zero n)
        (bounded_zero n)).of_le (d' := 18) (by omega) (polyBound_mono hn le_rfl)).apply (r := m)
        le_rfl (length_uaddZeroLaw_hyps _ _ hn) hz).left
      have fin := Law.Realized.of_concl_eq (L := usumNilLaw V b n)
        (h2.zeroSeqs_of_eqSeqs_zeroSeqs hz)
        (congrArg (fun X => BitSeq.zeroSeqs X 0 n) (usumB_nil b))
      exact fin
    case hg => poly_bdd⟩

/-- The generator of `usumNilLaw.pack`. -/
def usumNilLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b n : ℕ) :
    List (Derivation V) :=
  (usumNilLaw.pack τ κ).1 V b n

/-- `usumNilLaw_derivable` with the generator named. -/
@[blueprint "uni:usumnillaw-realized"
  (statement := /-- The statement `usumNilLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem usumNilLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ (V : Type u) [DecidableEq V] (b n : ℕ),
        (usumNilLaw V b n).Realized (usumNilLaw.gen τ κ V b n) 18 (c * (n + 1) ^ c) :=
  (usumNilLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumNilLaw_derivable`, from the pack. -/
theorem usumNilLaw' : type_of% @TC0SubExp.ArithImpl.usumNilLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumNilLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b n
  exact (hc V b n).derivable

/-- `usumConsLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def usumConsLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → List (BitSeq V) → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (X : BitSeq V) (Xs : List (BitSeq V))
        (n M e : ℕ),
        1 ≤ b → Xs.length + 1 ≤ 2 ^ b → (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
          (usumConsLaw b X Xs n).Realized (ρ V b X Xs n) (e + 38)
            (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hW⟩ := winCatConsLaw_realized hτ hκ
    obtain ⟨c₂, hMs⟩ := maskSplitLaw_realized hτ hκ
    obtain ⟨c₃, hIc⟩ := uaddInterchangeLaw_realized hτ hκ
    obtain ⟨c₄, hG⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b X Xs n M e hb hm hbd => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. Notation:
      $E_p=\mathrm{cat}_{b,p}(\Lambda)$, $E'_p=\mathrm{cat}_{b,p}(\Lambda')$, $X_p=X|_{b,p}$
      ($p=0,1$); they are $(n,K,e+4)$-bounded with $K=M_1^2(2M_1^3+4)+1+M_1$, and so is $X$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hℓ' : (Xs.length + 1) * (2 ^ b - 1) ≤ M₁ * M₁ := Nat.mul_le_mul (by omega) (by omega)
      have hℓ : Xs.length * (2 ^ b - 1) ≤ M₁ * M₁ :=
        (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hℓ'
      have hbd₁ : ∀ Z ∈ X :: Xs, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ =>
        (hbd Z hZ).mono_bdd
      have hXn : BitSeq.Bounded X n M₁ e :=
        (hbd₁ X List.mem_cons_self).mono (by omega) le_rfl le_rfl
      obtain ⟨K, hK⟩ : ∃ K, K = M₁ * M₁ * (2 * (M₁ * M₁ * M₁) + 4) + 1 + M₁ := ⟨_, rfl⟩
      let H : Set (Sequent V) := {H | H ∈ (usumConsLaw b X Xs n).hyps}
      let E₀ : BitSeq V := winCat b 0 fun q => wlist Xs (q * b) b
      let E₁ : BitSeq V := winCat b 1 fun q => wlist Xs (q * b) b
      let E₀' : BitSeq V := winCat b 0 fun q => wlist (X :: Xs) (q * b) b
      let E₁' : BitSeq V := winCat b 1 fun q => wlist (X :: Xs) (q * b) b
      let X₀ : BitSeq V := blockMask b 0 X
      let X₁ : BitSeq V := blockMask b 1 X
      have hE₀ : BitSeq.Bounded E₀ n K (e + 4) :=
        (bounded_winCat_wlist 0 (fun Z hZ => (hbd₁ Z (List.mem_cons_of_mem _ hZ)).mono (by omega)
          le_rfl le_rfl) hℓ).mono_bdd
      have hE₁ : BitSeq.Bounded E₁ n K (e + 4) :=
        (bounded_winCat_wlist 1 (fun Z hZ => (hbd₁ Z (List.mem_cons_of_mem _ hZ)).mono (by omega)
          le_rfl le_rfl) hℓ).mono_bdd
      have hE₀' : BitSeq.Bounded E₀' n K (e + 4) :=
        (bounded_winCat_wlist 0 (fun Z hZ => (hbd₁ Z hZ).mono (by omega) le_rfl le_rfl)
          hℓ').mono_bdd
      have hE₁' : BitSeq.Bounded E₁' n K (e + 4) :=
        (bounded_winCat_wlist 1 (fun Z hZ => (hbd₁ Z hZ).mono (by omega) le_rfl le_rfl)
          hℓ').mono_bdd
      have hX₀ : BitSeq.Bounded X₀ n K (e + 4) := (bounded_blockMask hXn b 0).mono_bdd
      have hX₁ : BitSeq.Bounded X₁ n K (e + 4) := (bounded_blockMask hXn b 1).mono_bdd
      have hXA : BitSeq.Bounded X n K (e + 4) := hXn.mono_bdd
      have hEE := bounded_uadd_common hE₀ hE₁
      /-- One more number, window by window, for both parities:
      $E'_p\equiv_nE_p+X_p$. -/
      have w₀ : RealizesEach _ H (e + 38) _ (BitSeq.eqSeqs E₀' (uadd E₀ X₀) n) :=
        ((hW b 0 X Xs n M₁ e hb (Nat.zero_le 1) hm hbd₁).of_le (d' := e + 38) (by omega)
          (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply_nil rfl
      have w₁ : RealizesEach _ H (e + 38) _ (BitSeq.eqSeqs E₁' (uadd E₁ X₁) n) :=
        ((hW b 1 X Xs n M₁ e hb le_rfl hm hbd₁).of_le (d' := e + 38) (by omega)
          (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply_nil rfl
      /-- Step 1: $E'_0+E'_1\equiv(E_0+X_0)+(E_1+X_1)$, congruence at operands of depth
      $e+11$. -/
      have s1 : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd E₀' E₁') (uadd (uadd E₀ X₀) (uadd E₁ X₁)) n) :=
        hG H E₀' (uadd E₀ X₀) E₁' (uadd E₁ X₁) n (uaddSize n K) (e + 4 + 7) (e + 38) _ _
          hE₀'.lift_uadd (bounded_uadd_common hE₀ hX₀) hE₁'.lift_uadd
          (bounded_uadd_common hE₁ hX₁) (by omega) w₀ w₁
      /-- Step 2: $(E_0+X_0)+(E_1+X_1)\equiv(E_0+E_1)+(X_0+X_1)$, interchange at operands of
      depth $e+4$. -/
      have s2 : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd (uadd E₀ X₀) (uadd E₁ X₁)) (uadd (uadd E₀ E₁) (uadd X₀ X₁)) n) :=
        ((hIc E₀ X₀ E₁ X₁ n K (e + 4) hE₀ hX₀ hE₁ hX₁).apply_nil rfl).mono_depth
      /-- Step 3: $(E_0+E_1)+(X_0+X_1)\equiv(E_0+E_1)+X$, congruence with the splitting of $X$
      into its two masks. -/
      have s3 : RealizesEach _ H (e + 38) _
          (BitSeq.eqSeqs (uadd (uadd E₀ E₁) (uadd X₀ X₁)) (uadd (uadd E₀ E₁) X) n) :=
        hG H (uadd E₀ E₁) (uadd E₀ E₁) (uadd X₀ X₁) X n (uaddSize n K) (e + 4 + 7) (e + 38) _ _
          hEE hEE (bounded_uadd_common hX₀ hX₁) hXA.lift_uadd (by omega)
          (RealizesEach.eqSeqs_refl hEE).mono_depth
          ((hMs X b n M₁ e hXn).apply_nil rfl).mono_depth
      /-- Transitivity: the left side is $\mathrm{usum}_b(X,X^{(1)},\dots)$ and the right side
      $\mathrm{usum}_b(X^{(1)},\dots)+X$, by definition. -/
      have fin := (s1.eqSeqs_trans s2).eqSeqs_trans s3
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `usumConsLaw.pack`. -/
def usumConsLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (X : BitSeq V) (Xs : List (BitSeq V)) (n : ℕ) :
    List (Derivation V) :=
  (usumConsLaw.pack τ κ).1 V b X Xs n

/-- `usumConsLaw_derivable` with the generator named. -/
@[blueprint "uni:usumconslaw-realized"
  (statement := /-- The statement `usumConsLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumConsLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (X : BitSeq V) (Xs : List (BitSeq V))
      (n M e : ℕ),
      1 ≤ b → Xs.length + 1 ≤ 2 ^ b → (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
        (usumConsLaw b X Xs n).Realized (usumConsLaw.gen τ κ V b X Xs n) (e + 38)
          (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (usumConsLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumConsLaw_derivable`, from the pack. -/
theorem usumConsLaw' : type_of% @TC0SubExp.ArithImpl.usumConsLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumConsLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b X Xs n M e h1 h2 h3
  exact (hc b X Xs n M e h1 h2 h3).derivable

/-- The suffixes of a list (`exists_suffix_chain`) given explicitly: the suffix of length
`t + 1` is its first entry followed by the suffix of length `t`. -/
theorem usumBlock_suffix_step {α : Type*} (Xs : List α) (d : α) {t : ℕ} (ht : t < Xs.length) :
    (Xs.drop (Xs.length - (t + 1))).headD d ∈ Xs ∧
      Xs.drop (Xs.length - (t + 1)) =
        (Xs.drop (Xs.length - (t + 1))).headD d :: Xs.drop (Xs.length - t) := by
  have h : Xs.length - (t + 1) < Xs.length := by omega
  have e : Xs.length - t = Xs.length - (t + 1) + 1 := by omega
  rw [e, List.drop_eq_getElem_cons h, List.headD_cons]
  exact ⟨List.getElem_mem h, rfl⟩

/-- `usumBlockLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming, with the
suffixes of the list given explicitly (`usumBlock_suffix_step`). -/
def usumBlockLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → List (BitSeq V) → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' : ℕ) (Xs : List (BitSeq V)) (n M e : ℕ),
        1 ≤ b → 1 ≤ b' → Xs.length ≤ 2 ^ b → Xs.length ≤ 2 ^ b' →
        (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b + 2 * b') M e) →
          (usumBlockLaw b b' Xs n).Realized (ρ V b b' Xs n) (e + 40)
            (c * ((n + Xs.length + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumConsLaw_realized hτ hκ
    obtain ⟨c₂, hG⟩ := uaddCongr_realizesEach hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b b' Xs n M e hb hb' hmb hmb'
      hbd => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b+2^{b'})$. The
      lists $L_t$ of the last $t$ numbers ($t\le m$): $L_0=()$, $L_{t+1}=(X_t,L_t)$, $L_m$ is
      the whole list; here $L_t$ and $X_t$ are given explicitly (the generator is a function
      of the list). -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      let Ys : ℕ → List (BitSeq V) := fun t => Xs.drop (Xs.length - t)
      let Xn : ℕ → BitSeq V := fun t => (Xs.drop (Xs.length - (t + 1))).headD BitSeq.zero
      have hY0 : Ys 0 = [] := by simp [Ys]
      have hYm : Ys Xs.length = Xs := by simp [Ys]
      have hYs : ∀ t < Xs.length, Xn t ∈ Xs ∧ Ys (t + 1) = Xn t :: Ys t := fun t ht =>
        usumBlock_suffix_step Xs BitSeq.zero ht
      have hsub : ∀ t, ∀ Z ∈ Ys t, Z ∈ Xs := fun t Z hZ => List.mem_of_mem_drop hZ
      have hlen : ∀ t, (Ys t).length ≤ t ∧ (Ys t).length ≤ Xs.length := fun t => by
        simp only [Ys, List.length_drop]
        omega
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hpos' : 0 < 2 ^ b' := Nat.two_pow_pos b'
      have hmM : Xs.length ≤ M₁ := by omega
      have hℓ : ∀ t, (Ys t).length * (2 ^ b - 1) ≤ M₁ * M₁ := fun t =>
        Nat.mul_le_mul ((hlen t).2.trans hmM) (by omega)
      have hℓ' : ∀ t, (Ys t).length * (2 ^ b' - 1) ≤ M₁ * M₁ := fun t =>
        Nat.mul_le_mul ((hlen t).2.trans hmM) (by omega)
      have hlenb : ∀ t < Xs.length, (Ys t).length + 1 ≤ 2 ^ b := fun t ht => by
        have := (hlen t).1
        omega
      have hlenb' : ∀ t < Xs.length, (Ys t).length + 1 ≤ 2 ^ b' := fun t ht => by
        have := (hlen t).1
        omega
      have hszb : ∀ t, n + (Ys t).length + 2 ^ b ≤ M₁ := fun t => by
        have := (hlen t).2
        omega
      have hszb' : ∀ t, n + (Ys t).length + 2 ^ b' ≤ M₁ := fun t => by
        have := (hlen t).2
        omega
      have hbd₁ : ∀ Z ∈ Xs, BitSeq.Bounded Z (n + 2 * b + 2 * b') M₁ e := fun Z hZ =>
        (hbd Z hZ).mono_bdd
      have hbdc : ∀ t Xt, Xt ∈ Xs → ∀ Z ∈ Xt :: Ys t,
          BitSeq.Bounded Z (n + 2 * b + 2 * b') M₁ e := fun t Xt hXt Z hZ =>
        hbd₁ Z (by
          rcases List.mem_cons.1 hZ with rfl | hZ
          · exact hXt
          · exact hsub t Z hZ)
      obtain ⟨K, hK⟩ : ∃ K,
          K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * M₁) + 4) + 1 + 1) * n ^ 2 + M₁ := ⟨_, rfl⟩
      have hS : ∀ t, BitSeq.Bounded (usumB b (Ys t)) n K (e + 11) := fun t =>
        (bounded_usumB (fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono (by omega) le_rfl le_rfl)
          (hℓ t)).mono_bdd
      have hS' : ∀ t, BitSeq.Bounded (usumB b' (Ys t)) n K (e + 11) := fun t =>
        (bounded_usumB (fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono (by omega) le_rfl le_rfl)
          (hℓ' t)).mono_bdd
      have hXK : ∀ Xt ∈ Xs, BitSeq.Bounded Xt n K (e + 11) := fun Xt hXt =>
        ((hbd₁ Xt hXt).mono (by omega) le_rfl le_rfl).mono_bdd
      /-- The invariant at $t\le m$ is
      $\mathrm{Inv}_t=(\mathrm{usum}_b(L_t)\equiv_n\mathrm{usum}_{b'}(L_t))$ ($2n$
      sequents). -/
      let H : Set (Sequent V) := {H | H ∈ (usumBlockLaw b b' Xs n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.eqSeqs (usumB b (Ys t)) (usumB b' (Ys t)) n
      have hline : ∀ t k, t ≤ k → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
          (BitSeq.eqSeqs (usumB b (Ys t)) (usumB b' (Ys t)) n) := fun t k htk =>
        (RealizesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨t, htk, hS⟩) (hS t)
          (hS' t)).mono_depth
      /-- Base: both sums of the empty list are the bit sequence
      $\underline0+\underline0$: reflexivity. -/
      have h0 : RealizesEach _ H (e + 40) _ (Inv 0) :=
        ((RealizesEach.eqSeqs_refl (hS 0)).mono_depth (d' := e + 40)).of_eq (by
          change _ = BitSeq.eqSeqs (usumB b (Ys 0)) (usumB b' (Ys 0)) n
          rw [hY0, usumB_nil, usumB_nil])
      /-- Step ($t<m$, $L_{t+1}=(X_t,L_t)$): the recurrence for the block length $b$, the
      congruence of addition with the lines of $\mathrm{Inv}_t$, and the recurrence for
      $b'$, reversed. -/
      have hstep' : ∀ t Xt, t < Xs.length → Xt ∈ Xs →
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
            (BitSeq.eqSeqs (usumB b (Xt :: Ys t)) (usumB b' (Xt :: Ys t)) n) :=
        fun t Xt ht hXt =>
        ((((hUc b Xt (Ys t) n M₁ e hb (hlenb t ht) (fun Z hZ =>
            (hbdc t Xt hXt Z hZ).mono (by omega) le_rfl le_rfl)).of_le (d' := e + 40)
            (by omega) (polyBound_mono (n' := M₁) (hszb t) le_rfl)).apply_nil rfl).eqSeqs_trans
          (hG _ (usumB b (Ys t)) (usumB b' (Ys t)) Xt Xt n K (e + 11) (e + 40) _ _ (hS t)
            (hS' t) (hXK Xt hXt) (hXK Xt hXt) (by omega) (hline t t le_rfl)
            (RealizesEach.eqSeqs_refl (hXK Xt hXt)).mono_depth)).eqSeqs_trans
          (((hUc b' Xt (Ys t) n M₁ e hb' (hlenb' t ht) (fun Z hZ =>
            (hbdc t Xt hXt Z hZ).mono (by omega) le_rfl le_rfl)).of_le (d' := e + 40)
            (by omega) (polyBound_mono (n' := M₁) (hszb' t) le_rfl)).apply_nil rfl).eqSeqs_symm
      have hstep : ∀ t < Xs.length,
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _ (Inv (t + 1)) :=
        fun t ht =>
        (hstep' t (Xn t) ht (hYs t ht).1).of_eq (by
          change _ = BitSeq.eqSeqs (usumB b (Ys (t + 1))) (usumB b' (Ys (t + 1))) n
          rw [(hYs t ht).2])
      /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $2n$ sequents per
      invariant; the conclusion is the last invariant. -/
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 40) _
          (BitSeq.eqSeqs (usumB b Xs) (usumB b' Xs) n) :=
        (hline Xs.length Xs.length le_rfl).of_eq (by rw [hYm])
      have fin := RealizesEach.of_invariant Inv Xs.length (ℓ := 2 * n)
        (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hmM) _) _)
      subst hK
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `usumBlockLaw.pack`. -/
def usumBlockLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b b' : ℕ)
    (Xs : List (BitSeq V)) (n : ℕ) :
    List (Derivation V) :=
  (usumBlockLaw.pack τ κ).1 V b b' Xs n

/-- `usumBlockLaw_derivable` with the generator named. -/
@[blueprint "uni:usumblocklaw-realized"
  (statement := /-- The statement `usumBlockLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumBlockLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b b' : ℕ) (Xs : List (BitSeq V)) (n M e : ℕ),
      1 ≤ b → 1 ≤ b' → Xs.length ≤ 2 ^ b → Xs.length ≤ 2 ^ b' →
      (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b + 2 * b') M e) →
        (usumBlockLaw b b' Xs n).Realized (usumBlockLaw.gen τ κ V b b' Xs n) (e + 40)
          (c * ((n + Xs.length + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) :=
  (usumBlockLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumBlockLaw_derivable`, from the pack. -/
theorem usumBlockLaw' : type_of% @TC0SubExp.ArithImpl.usumBlockLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumBlockLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b b' Xs n M e h1 h2 h3 h4 h5
  exact (hc b b' Xs n M e h1 h2 h3 h4 h5).derivable

/-- `uaddCompl_disjoint_derivesEach` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named:
a pack without a constant. The generator branches on `i < B`, as the library proof does. -/
def uaddCompl_disjoint.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → Derivation V → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ : Derivation V} [DecidableEq V] (X : BitSeq V)
        (B i : ℕ) {M e D t : ℕ} (_ : (X i).size ≤ M ∧ (X i).depth ≤ e) (_ : e + 3 ≤ D)
        (_ : B ≤ i → Realizes π₁ hyps D t ([X i] ⟹ [])),
          RealizesEach (ρ V X B i π₁) hyps D
            ((uaddDisjointNegLaw (var 0) : Law (Fin 1)).stepConst * (M + 1) +
              (uaddDisjointZeroLaw (var 0) : Law (Fin 1)).stepConst * (t + M + 1))
            (uaddDisjointSeqs (X i) (BitSeq.compl B X i) (BitSeq.ofNat (2 ^ B - 1) i))} :=
  ⟨fun V _ X B i π₁ => if i < B then
      derivableOfAbstract.gen τ (uaddDisjointNegLaw (var 0) : Law (Fin 1)) ![X i]
    else stepOfAbstract.gen τ (uaddDisjointZeroLaw (var 0) : Law (Fin 1)) ![X i] [π₁],
  fun hτ {V} {hyps} {π₁} _ X B i {M e D t} hX hD hz => by
    by_cases h : i < B
    · /-- Below $B$: the bits are $X_i$, $\neg X_i$ and $\top$. -/
      have hG : BitSeq.compl B X i = neg (X i) := ite_eq_left h
      have hT : (BitSeq.ofNat (2 ^ B - 1) : BitSeq V) i = Formula.top :=
        ite_eq_left (by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h)
      simp only [h, ↓reduceIte]
      rw [hG, hT]
      exact (((derivableOfAbstract.pack τ _ ![X i]).2 (hτ _) uaddDisjointNegLaw_valid (k := 3)
        (by decide) (uaddDisjointNegLaw_subst (X i)) (bdd_vecCons hX bdd_vecEmpty)).apply_nil
          rfl).mono_bounds hD (Nat.le_add_right _ _)
    · /-- From $B$ on: the bits are $X_i$ (false by the hypothesis), $\bot$ and $\bot$. -/
      have hG : BitSeq.compl B X i = Formula.bot := ite_eq_right h
      have hT : (BitSeq.ofNat (2 ^ B - 1) : BitSeq V) i = Formula.bot :=
        ite_eq_right (by rw [Nat.testBit_two_pow_sub_one]; simpa using h)
      simp only [h, ↓reduceIte]
      rw [hG, hT]
      exact (Law.realizes_step_of_abstract (hτ _) _ uaddDisjointZeroLaw_valid (k := 3) (by decide)
        _ (uaddDisjointZeroLaw_subst (X i)) (bdd_vecCons hX bdd_vecEmpty) hD
        (RealizesEach.single (hz (not_lt.1 h)))).mono_bounds le_rfl (Nat.le_add_left _ _)⟩

/-- The generator of `uaddCompl_disjoint.pack`. -/
def uaddCompl_disjoint.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (B i : ℕ)
    (π₁ : Derivation V) :
    List (Derivation V) :=
  (uaddCompl_disjoint.pack τ).1 V X B i π₁

/-- `uaddCompl_disjoint_derivesEach` with the generator named. -/
@[blueprint "uni:uaddcompl-disjoint-realized"
  (statement := /-- The statement `uaddCompl\_disjoint\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddCompl_disjoint_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ : Derivation V} [DecidableEq V] (X : BitSeq V)
      (B i : ℕ) {M e D t : ℕ} (_ : (X i).size ≤ M ∧ (X i).depth ≤ e) (_ : e + 3 ≤ D)
      (_ : B ≤ i → Realizes π₁ hyps D t ([X i] ⟹ [])),
        RealizesEach (uaddCompl_disjoint.gen τ V X B i π₁) hyps D
          ((uaddDisjointNegLaw (var 0) : Law (Fin 1)).stepConst * (M + 1) +
            (uaddDisjointZeroLaw (var 0) : Law (Fin 1)).stepConst * (t + M + 1))
          (uaddDisjointSeqs (X i) (BitSeq.compl B X i) (BitSeq.ofNat (2 ^ B - 1) i)) :=
  (uaddCompl_disjoint.pack τ).2 hτ

/-- The statement of the library, `uaddCompl_disjoint_derivesEach`, from the pack. -/
theorem uaddCompl_disjoint' : type_of% @TC0SubExp.ArithImpl.uaddCompl_disjoint_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  intro V hyps X B i M e D t hX hD hz
  choose! π₁' hz' using fun u1 => (hz u1).exists_realizes
  exact ((uaddCompl_disjoint_realizesEach hτ) X B i hX hD hz').derivesEach

/-- `uaddComplLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def uaddComplLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (B n M e : ℕ),
        BitSeq.Bounded X n M e →
          (uaddComplLaw X B n).Realized (ρ V X B n) (e + 15) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cD, hDj⟩ := uaddDisjoint_realizesEach hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ X B n M e hX =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- $X$ and its complement $G$ on $B$ bits are $(n,M+1,e+1)$-bounded and disjoint with
      disjunction $\underline{2^B-1}$, position by position (from $B$ on by the hypotheses
      $X_i\Rightarrow$ of the law): addition of disjoint operands. The derivation has depth
      $e+13$. -/
      have fin := (hDj {H | H ∈ (uaddComplLaw X B n).hyps} X (BitSeq.compl B X)
        (BitSeq.ofNat (2 ^ B - 1)) n (M + 1) (e + 1) (e + 15) _ hX.mono_bdd (bounded_compl hX B)
        (bounded_ofNat _ n).mono_bdd (by omega)
        (fun i hi => uaddCompl_disjoint_realizesEach hτ X B i (hX i hi) (by omega)
          (fun hB => (realizes_zero_of_hyp (BitSeq.mem_zeroSeqs.2 ⟨i, hB, hi, rfl⟩)
            (hX i hi)).mono_depth))).left
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `uaddComplLaw.pack`. -/
def uaddComplLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (X : BitSeq V)
    (B n : ℕ) :
    List (Derivation V) :=
  (uaddComplLaw.pack τ κ).1 V X B n

/-- `uaddComplLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddcompllaw-realized"
  (statement := /-- The statement `uaddComplLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddComplLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (B n M e : ℕ),
      BitSeq.Bounded X n M e →
        (uaddComplLaw X B n).Realized (uaddComplLaw.gen τ κ V X B n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddComplLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddComplLaw_derivable`, from the pack. -/
theorem uaddComplLaw' : type_of% @TC0SubExp.ArithImpl.uaddComplLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := uaddComplLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V X B n M e h1
  exact (hc X B n M e h1).derivable

/-- `uaddHighCancelLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming; the
generator of the case `W < n` is the empty list when `n ≤ W`. -/
def uaddHighCancelLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → BitSeq V → ℕ → ℕ →
         List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (U G Z : BitSeq V) (W n M e : ℕ),
        BitSeq.Bounded U n M e → BitSeq.Bounded G n M e → BitSeq.Bounded Z n M e →
          (uaddHighCancelLaw U G Z W n).Realized (ρ V U G Z W n) (e + 15)
            (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hRec⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ U G Z W n M e hU hG hZ =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      by_cases hWn : W < n
      · /-- The induction runs \emph{downwards} from the position $n-1$: the invariant number
        $k$ is the one sequent $\mathrm{Inv}_k=(U_{n-1-k}\Rightarrow)$, for $k\le n-1-W$. The
        derivation has depth $e+12$ (the carry recurrence). -/
        let H : Set (Sequent V) := {H | H ∈ (uaddHighCancelLaw U G Z W n).hyps}
        let Inv : ℕ → List (Sequent V) := fun k => [[U (n - 1 - k)] ⟹ []]
        /-- The hypotheses of the law: $(U+G)_i\Leftrightarrow Z_i$ ($i<n$),
        $G_i\Rightarrow$, $Z_i\Rightarrow$ ($W\le i<n$), $U_{n-1}\Rightarrow$; and the lines
        of the invariants. -/
        have hS : ∀ k, RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _
            (BitSeq.eqSeqs (uadd U G) Z n) := fun k =>
          (RealizesEach.eqSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ hP))))
            (bounded_uadd_common hU hG) hZ.lift_uadd).mono_depth
        have hG0 : ∀ k, RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _
            (BitSeq.zeroSeqs G W n) := fun k =>
          (RealizesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ hP))))
            (fun i _ hb => hG i hb)).mono_depth
        have hZ0 : ∀ k, RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _
            (BitSeq.zeroSeqs Z W n) := fun k =>
          (RealizesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_left _
            (List.mem_append_right _ hP))) (fun i _ hb => hZ i hb)).mono_depth
        have hline : ∀ m k, m < n → n - 1 - m ≤ k →
            Realizes _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _ ([U m] ⟹ []) :=
          fun m k hm hk => (realizes_zero_of_hyp
            (Or.inr ⟨n - 1 - m, hk, uaddHighCancelInv_mem U (by omega)⟩) (hU m hm)).mono_depth
        /-- Base ($\mathrm{Inv}_0$): the hypothesis $U_{n-1}\Rightarrow$ of the law. -/
        have h0 : RealizesEach _ H (e + 15) _ (Inv 0) :=
          RealizesEach.single (realizes_zero_of_hyp
            (List.mem_append_right _ (List.mem_singleton_self _))
            (hU (n - 1) (by omega))).mono_depth
        /-- One position down ($W\le i$, $i+1<n$): the step law at the bits of $U,G,Z$ and
        the carries at $i$ and $i+1$. -/
        have hdown : ∀ i k, W ≤ i → i + 1 < n → n - 1 - (i + 1) ≤ k →
            RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _ [[U i] ⟹ []] :=
          fun i k hW hi hk =>
          Law.realizes_step_of_abstract (hτ _) _ uaddHighCancelStepLaw_valid (k := 6)
            (by decide) _
            (uaddHighCancelStepLaw_subst (U i) (G i) (Z i) (carry U G i) (carry U G (i + 1))
              (U (i + 1)) (G (i + 1)) (Z (i + 1)))
            (uaddHighCancelStep_atoms hU hG hZ hi) (by omega)
            (((RealizesEach.cons ((hS k).eqSeqs_bit (Nat.lt_of_succ_lt hi)).iff_mp <|
              RealizesEach.cons ((hZ0 k).zeroSeqs_bit hW (Nat.lt_of_succ_lt hi)) <|
              RealizesEach.single ((hG0 k).zeroSeqs_bit hW (Nat.lt_of_succ_lt hi))).append
              (hRec _ U G n M e i hU hG (Nat.lt_of_succ_lt hi)).mono_depth).append
              (RealizesEach.cons ((hS k).eqSeqs_bit hi).iff_mp <|
                RealizesEach.cons ((hZ0 k).zeroSeqs_bit (Nat.le_succ_of_le hW) hi) <|
                RealizesEach.cons ((hG0 k).zeroSeqs_bit (Nat.le_succ_of_le hW) hi) <|
                RealizesEach.single (hline (i + 1) k hi hk)))
        /-- Step ($k<n-1-W$): $\mathrm{Inv}_{k+1}$ at the position $i=n-1-(k+1)$. -/
        have hstep : ∀ k < n - 1 - W,
            RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _ (Inv (k + 1)) :=
          fun k hk => hdown (n - 1 - (k + 1)) k (by omega) (by omega) (by omega)
        /-- Conclusions ($W\le i<n$): $U_i\Rightarrow$ is the line of the invariant number
        $n-1-i$. -/
        have hconcl : RealizesEach _ (H ∪ {S | ∃ j ≤ n - 1 - W, S ∈ Inv j}) (e + 15) _
            (BitSeq.zeroSeqs U W n) :=
          RealizesEach.zeroSeqs fun i hW hi => hline i (n - 1 - W) hi (by omega)
        /-- Assembly: the unrolled induction with one sequent per invariant and at most $n$
        steps. -/
        have fin := RealizesEach.of_invariant Inv (n - 1 - W) (ℓ := 1) (fun _ _ => le_rfl) h0
          hstep hconcl
        have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by omega : n - 1 - W ≤ n)) _) _)
        exact fin'
      · /-- If $n\le W$ the law has no conclusion, and the generator of the first case is the
        empty list. -/
        have h0 : n - W = 0 := by omega
        simp only [Law.Realized, uaddHighCancelLaw, invariantGen, BitSeq.zeroSeqs, h0,
          List.range'_zero, List.map_nil]
        exact RealizesEach.nil.mono_bounds le_rfl (Nat.zero_le _)
    case hf => poly_bdd⟩

/-- The generator of `uaddHighCancelLaw.pack`. -/
def uaddHighCancelLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V]
    (U G Z : BitSeq V) (W n : ℕ) :
    List (Derivation V) :=
  (uaddHighCancelLaw.pack τ κ).1 V U G Z W n

/-- `uaddHighCancelLaw_derivable` with the generator named. -/
@[blueprint "uni:uaddhighcancellaw-realized"
  (statement := /-- The statement `uaddHighCancelLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem uaddHighCancelLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (U G Z : BitSeq V) (W n M e : ℕ),
      BitSeq.Bounded U n M e → BitSeq.Bounded G n M e → BitSeq.Bounded Z n M e →
        (uaddHighCancelLaw U G Z W n).Realized (uaddHighCancelLaw.gen τ κ V U G Z W n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddHighCancelLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddHighCancelLaw_derivable`, from the pack. -/
theorem uaddHighCancelLaw' : type_of% @TC0SubExp.ArithImpl.uaddHighCancelLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := uaddHighCancelLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V U G Z W n M e h1 h2 h3
  exact (hc U G Z W n M e h1 h2 h3).derivable

/-- `usumHigh_step_derivesEach` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. The
generator takes the datum `B` (the complement on `B` bits enters the derivation). -/
def usumHigh_step.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → BitSeq V → List (BitSeq V) → ℕ → ℕ → ℕ → ℕ →
         List (Derivation V) → List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
        (b : ℕ) (X : BitSeq V) (Ys : List (BitSeq V)) (B W a n M e t₁ t₂ : ℕ),
        1 ≤ b → Ys.length + 1 ≤ 2 ^ b → B ≤ W → W + 3 ≤ n → a + (2 ^ B - 1) < 2 ^ W →
        (∀ Y ∈ X :: Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
        RealizesEach π₁ hyps (e + 46) t₁ (BitSeq.zeroSeqs X B n) →
        RealizesEach π₂ hyps (e + 46) t₂
          (BitSeq.zeroSeqs (usumB b Ys) W n ++ BitSeq.zeroSeqs
            (uadd (usumB b Ys) (BitSeq.ofNat (a + (2 ^ B - 1)))) W n) →
          RealizesEach (ρ V b X Ys B W a n π₁ π₂) hyps (e + 46)
            (c * ((n + 1) * (M + t₁ + t₂ + Ys.length + 2 ^ b + 1)) ^ c)
            (BitSeq.zeroSeqs (usumB b (X :: Ys)) W n ++ BitSeq.zeroSeqs
              (uadd (usumB b (X :: Ys)) (BitSeq.ofNat a)) W n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hUc⟩ := usumConsLaw_realized hτ hκ
    obtain ⟨c₂, hHi⟩ := uaddHighLaw_realized hτ hκ
    obtain ⟨c₃, hGr⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨c₄, hAs⟩ := uaddAssocLaw_realized hτ hκ
    obtain ⟨c₅, hIc⟩ := uaddInterchangeLaw_realized hτ hκ
    obtain ⟨c₆, hCo⟩ := uaddComplLaw_realized hτ hκ
    obtain ⟨c₇, hOn⟩ := ofNatAddLaw_realized.{u}
    obtain ⟨c₈, hHc⟩ := uaddHighCancelLaw_realized hτ hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} {π₁ π₂} _ hyps b X Ys B W a n M e
      t₁ t₂ hb hlen hBW hWn ha hbd hX0 hI => ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+t_1+t_2+k+2^b$. Notation:
      $G$ the complement of $X$ on $B$ bits, $C'=\underline a$, $C=\underline{a+2^B-1}$,
      $F=\underline{2^B-1}$, $U=S'+C'$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + Ys.length + 2 ^ b := ⟨_, rfl⟩
      rw [← hM₁]
      refine RealizesEach.mono_bounds ?core le_rfl (hc n M₁)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hℓ' : (Ys.length + 1) * (2 ^ b - 1) ≤ M₁ * M₁ :=
        Nat.mul_le_mul (by omega) (by omega)
      have hℓ : Ys.length * (2 ^ b - 1) ≤ M₁ * M₁ :=
        (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hℓ'
      have hbd₁ : ∀ Z ∈ X :: Ys, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ =>
        (hbd Z hZ).mono_bdd
      have hXn : BitSeq.Bounded X n M₁ e :=
        (hbd₁ X List.mem_cons_self).mono (by omega) le_rfl le_rfl
      have hX0₁ := hX0.mono_bounds le_rfl (by omega : t₁ ≤ M₁)
      have hI₁ := hI.mono_bounds le_rfl (by omega : t₂ ≤ M₁)
      obtain ⟨K, hK⟩ : ∃ K,
          K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * M₁) + 4) + 1 + 1) * n ^ 2 + M₁ + 1 := ⟨_, rfl⟩
      let S : BitSeq V := usumB b Ys
      let S' : BitSeq V := usumB b (X :: Ys)
      let G : BitSeq V := BitSeq.compl B X
      let C' : BitSeq V := BitSeq.ofNat a
      let C : BitSeq V := BitSeq.ofNat (a + (2 ^ B - 1))
      let F : BitSeq V := BitSeq.ofNat (2 ^ B - 1)
      have hS : BitSeq.Bounded S n K (e + 11) :=
        (bounded_usumB (fun Z hZ => (hbd₁ Z (List.mem_cons_of_mem _ hZ)).mono (by omega) le_rfl
          le_rfl) hℓ).mono_bdd
      have hS' : BitSeq.Bounded S' n K (e + 11) :=
        (bounded_usumB (fun Z hZ => (hbd₁ Z hZ).mono (by omega) le_rfl le_rfl) hℓ').mono_bdd
      have hXA : BitSeq.Bounded X n K (e + 11) := hXn.mono_bdd
      have hG : BitSeq.Bounded G n K (e + 11) := (bounded_compl hXn B).mono_bdd
      have hC' : BitSeq.Bounded C' n K (e + 11) := (bounded_ofNat a n).mono_bdd
      have hC : BitSeq.Bounded C n K (e + 11) := (bounded_ofNat _ n).mono_bdd
      have hF : BitSeq.Bounded F n K (e + 11) := (bounded_ofNat _ n).mono_bdd
      /-- Step 1: the recurrence $S'\equiv_nS+X$. -/
      have r1 : RealizesEach _ hyps (e + 46) _ (BitSeq.eqSeqs S' (uadd S X) n) :=
        ((hUc b X Ys n M₁ e hb hlen hbd₁).of_le (d' := e + 46) (by omega)
          (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply_nil rfl
      /-- Step 2: the bits $W+1,\dots,n-1$ of $S'$ are false. -/
      have hXW : RealizesEach _ hyps (e + 46) M₁ (BitSeq.zeroSeqs X W n) :=
        hX0₁.zeroSeqs_mono hBW le_rfl
      have h2 : RealizesEach _ hyps (e + 46) _ (BitSeq.zeroSeqs S' (W + 1) n) :=
        r1.zeroSeqs_of_eqSeqs_zeroSeqs
          ((hHi S X W n K (e + 11) hS hXA).apply (r := 2 * n) (by omega)
            (length_uaddHighLaw_hyps S X W le_rfl) (hI₁.left.append hXW)).left
      /-- Step 3: the bits $W+2,\dots,n-1$ of $U=S'+C'$ are false; in particular the top bit
      $U_{n-1}$, because $n\ge W+3$. -/
      have hC'W : RealizesEach _ hyps (e + 46) 2 (BitSeq.zeroSeqs C' W n) :=
        RealizesEach.zeroSeqs fun i hW _ => Realizes.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot (by omega : a < 2 ^ W) hW).symm
      have h3 : RealizesEach _ hyps (e + 46) _
          (BitSeq.zeroSeqs (uadd S' C') (W + 1 + 1) n) :=
        ((hHi S' C' (W + 1) n K (e + 11) hS' hC').apply (r := 2 * n) (by omega)
          (length_uaddHighLaw_hyps S' C' (W + 1) le_rfl)
          (h2.append (hC'W.zeroSeqs_mono (Nat.le_succ W) le_rfl))).left
      have hUtop : Realizes _ hyps (e + 46) _ ([uadd S' C' (n - 1)] ⟹ []) :=
        h3.zeroSeqs_bit (by omega) (by omega)
      /-- Step 4: $U+G\equiv_nS+C$, an equational chain. -/
      have g1 : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd S' C') (uadd (uadd S X) C') n) :=
        hGr hyps S' (uadd S X) C' C' n (uaddSize n K) (e + 11 + 7) (e + 46) _ _ hS'.lift_uadd
          (bounded_uadd_common hS hXA) hC'.lift_uadd hC'.lift_uadd (by omega) r1
          (RealizesEach.eqSeqs_refl hC').mono_depth
      have g2 : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd (uadd S' C') G) (uadd (uadd (uadd S X) C') G) n) :=
        hGr hyps (uadd S' C') (uadd (uadd S X) C') G G n (uaddSize n (uaddSize n K))
          (e + 11 + 7 + 7) (e + 46) _ _ (bounded_uadd_common hS' hC').lift_uadd
          (bounded_uadd_common (bounded_uadd_common hS hXA) hC'.lift_uadd)
          hG.lift_uadd.lift_uadd hG.lift_uadd.lift_uadd (by omega) g1
          (RealizesEach.eqSeqs_refl hG).mono_depth
      have sb : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd (uadd (uadd S X) C') G) (uadd (uadd S X) (uadd C' G)) n) :=
        ((hAs (uadd S X) C' G n (uaddSize n K) (e + 11 + 7) (bounded_uadd_common hS hXA)
          hC'.lift_uadd hG.lift_uadd).apply_nil rfl).mono_depth
      have sc : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd (uadd S X) (uadd C' G)) (uadd (uadd S C') (uadd X G)) n) :=
        ((hIc S X C' G n K (e + 11) hS hXA hC' hG).apply_nil rfl).mono_depth
      have cm : RealizesEach _ hyps (e + 46) _ (BitSeq.eqSeqs (uadd X G) F n) :=
        (hCo X B n M₁ e hXn).apply (r := n) (by omega) (length_uaddComplLaw_hyps X B n) hX0₁
      have sd : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd (uadd S C') (uadd X G)) (uadd (uadd S C') F) n) :=
        hGr hyps (uadd S C') (uadd S C') (uadd X G) F n (uaddSize n K) (e + 11 + 7) (e + 46)
          _ _ (bounded_uadd_common hS hC') (bounded_uadd_common hS hC')
          (bounded_uadd_common hXA hG) hF.lift_uadd (by omega)
          (RealizesEach.eqSeqs_refl (bounded_uadd_common hS hC')).mono_depth cm
      have se : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd (uadd S C') F) (uadd S (uadd C' F)) n) :=
        ((hAs S C' F n K (e + 11) hS hC' hF).apply_nil rfl).mono_depth
      have on : RealizesEach _ hyps (e + 46) _ (BitSeq.eqSeqs (uadd C' F) C n) :=
        (((hOn V a (2 ^ B - 1) n).apply_nil rfl).mono_depth (d' := e + 46)).left
      have sf : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd S (uadd C' F)) (uadd S C) n) :=
        hGr hyps S S (uadd C' F) C n (uaddSize n K) (e + 11 + 7) (e + 46) _ _ hS.lift_uadd
          hS.lift_uadd (bounded_uadd_common hC' hF) hC.lift_uadd (by omega)
          (RealizesEach.eqSeqs_refl hS).mono_depth on
      have r4 : RealizesEach _ hyps (e + 46) _
          (BitSeq.eqSeqs (uadd (uadd S' C') G) (uadd S C) n) :=
        ((((g2.eqSeqs_trans sb).eqSeqs_trans sc).eqSeqs_trans sd).eqSeqs_trans
          se).eqSeqs_trans sf
      /-- Step 5: the bits $W,\dots,n-1$ of $U$ are false: a summand of the small sum
      $U+G\equiv_nS+C$. -/
      have hGW : RealizesEach _ hyps (e + 46) 2 (BitSeq.zeroSeqs G W n) :=
        RealizesEach.zeroSeqs fun i hW _ => Realizes.bot_nil.mono_depth.zero_congr
          (compl_eq_bot X (hBW.trans hW)).symm
      have h5 : RealizesEach _ hyps (e + 46) _ (BitSeq.zeroSeqs (uadd S' C') W n) :=
        (hHc (uadd S' C') G (uadd S C) W n (uaddSize n K) (e + 11 + 7)
          (bounded_uadd_common hS' hC') hG.lift_uadd (bounded_uadd_common hS hC)).apply
          (r := 4 * n + 1) (by omega) (length_uaddHighCancelLaw_hyps _ _ _ W n)
          (((r4.append hGW).append hI₁.right).append (RealizesEach.single hUtop))
      /-- Step 6: the bits $W,\dots,n-1$ of $S'$ are false: a summand of the small sum
      $S'+C'=U$. -/
      have h6 : RealizesEach _ hyps (e + 46) _ (BitSeq.zeroSeqs S' W n) :=
        (hHc S' C' (uadd S' C') W n (uaddSize n K) (e + 11 + 7) hS'.lift_uadd hC'.lift_uadd
          (bounded_uadd_common hS' hC')).apply (r := 4 * n + 1) (by omega)
          (length_uaddHighCancelLaw_hyps _ _ _ W n)
          (((((RealizesEach.eqSeqs_refl (bounded_uadd_common hS' hC')).mono_depth
            (d' := e + 46)).append hC'W).append h5).append
            (RealizesEach.single (h2.zeroSeqs_bit (by omega) (by omega))))
      have fin := h6.append h5
      subst hK
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `usumHigh_step.pack`. -/
def usumHigh_step.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (X : BitSeq V) (Ys : List (BitSeq V)) (B W a n : ℕ) (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  (usumHigh_step.pack τ κ).1 V b X Ys B W a n π₁ π₂

/-- `usumHigh_step_derivesEach` with the generator named. -/
@[blueprint "uni:usumhigh-step-realized"
  (statement := /-- The statement `usumHigh\_step\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumHigh_step_realizesEach {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} {π₁ π₂ : List (Derivation V)} [DecidableEq V] (hyps : Set (Sequent V))
      (b : ℕ) (X : BitSeq V) (Ys : List (BitSeq V)) (B W a n M e t₁ t₂ : ℕ),
      1 ≤ b → Ys.length + 1 ≤ 2 ^ b → B ≤ W → W + 3 ≤ n → a + (2 ^ B - 1) < 2 ^ W →
      (∀ Y ∈ X :: Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
      RealizesEach π₁ hyps (e + 46) t₁ (BitSeq.zeroSeqs X B n) →
      RealizesEach π₂ hyps (e + 46) t₂
        (BitSeq.zeroSeqs (usumB b Ys) W n ++ BitSeq.zeroSeqs
          (uadd (usumB b Ys) (BitSeq.ofNat (a + (2 ^ B - 1)))) W n) →
        RealizesEach (usumHigh_step.gen τ κ V b X Ys B W a n π₁ π₂) hyps (e + 46)
          (c * ((n + 1) * (M + t₁ + t₂ + Ys.length + 2 ^ b + 1)) ^ c)
          (BitSeq.zeroSeqs (usumB b (X :: Ys)) W n ++ BitSeq.zeroSeqs
            (uadd (usumB b (X :: Ys)) (BitSeq.ofNat a)) W n) :=
  (usumHigh_step.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumHigh_step_derivesEach`, from the pack. -/
theorem usumHigh_step' : type_of% @TC0SubExp.ArithImpl.usumHigh_step_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumHigh_step_realizesEach hτ hκ
  refine ⟨c, ?_⟩
  intro V hyps b X Ys B W a n M e t₁ t₂ h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨_, h7'⟩ := h7.exists_realizesEach
  obtain ⟨_, h8'⟩ := h8.exists_realizesEach
  exact (hc hyps b X Ys B W a n M e t₁ t₂ h1 h2 h3 h4 h5 h6 h7' h8').derivesEach

/-- `usumHighLaw_derivable` (`ArithImpl/SumLawsUnsigned.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming, with the
suffixes of the list given explicitly (`usumBlock_suffix_step`). -/
def usumHighLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → List (BitSeq V) → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs : List (BitSeq V)) (B n M e : ℕ),
        1 ≤ b → Xs.length ≤ 2 ^ b → B + Nat.clog 2 (Xs.length + 1) + 3 ≤ n →
        (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
          (usumHighLaw b Xs B n).Realized (ρ V b Xs B n) (e + 46)
            (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c₁, hSt⟩ := usumHigh_step_realizesEach hτ hκ
    obtain ⟨c₂, hNil⟩ := usumNilLaw_realized hτ hκ
    obtain ⟨c₃, hCm⟩ := uaddCommLaw_realized hτ hκ
    obtain ⟨c₄, hZe⟩ := uaddZeroLaw_realized hτ hκ
    refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ b Xs B n M e hb hmb hWn hbd =>
      ?main⟩
    case main =>
      /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. Notation:
      $W=B+\lceil\log_2(m+1)\rceil$; $L_t$ the list of the last $t$ numbers (given
      explicitly, as in `usumBlockLaw.pack`), $S_t=\mathrm{usum}_b(L_t)$; the slack constants
      $c_t=(m-t)(2^B-1)<2^W$, with $c_t=c_{t+1}+(2^B-1)$. -/
      obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
      refine Law.Realized.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
      obtain ⟨W, hW⟩ : ∃ W, W = B + Nat.clog 2 (Xs.length + 1) := ⟨_, rfl⟩
      rw [← hW] at hWn
      let Ys : ℕ → List (BitSeq V) := fun t => Xs.drop (Xs.length - t)
      let Xn : ℕ → BitSeq V := fun t => (Xs.drop (Xs.length - (t + 1))).headD BitSeq.zero
      have hY0 : Ys 0 = [] := by simp [Ys]
      have hYm : Ys Xs.length = Xs := by simp [Ys]
      have hYs : ∀ t < Xs.length, Xn t ∈ Xs ∧ Ys (t + 1) = Xn t :: Ys t := fun t ht =>
        usumBlock_suffix_step Xs BitSeq.zero ht
      have hsub : ∀ t, ∀ Z ∈ Ys t, Z ∈ Xs := fun t Z hZ => List.mem_of_mem_drop hZ
      have hlen : ∀ t, (Ys t).length ≤ t ∧ (Ys t).length ≤ Xs.length := fun t => by
        simp only [Ys, List.length_drop]
        omega
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      have hBW : B ≤ W := by omega
      have hmM : Xs.length ≤ M₁ := by omega
      have hℓ : ∀ t, (Ys t).length * (2 ^ b - 1) ≤ M₁ * M₁ := fun t =>
        Nat.mul_le_mul ((hlen t).2.trans hmM) (by omega)
      have hlenb : ∀ t < Xs.length, (Ys t).length + 1 ≤ 2 ^ b := fun t ht => by
        have := (hlen t).1
        omega
      have hcl : ∀ t, (Xs.length - t) * (2 ^ B - 1) < 2 ^ W := fun t => by
        rw [hW]
        exact usumHigh_const_lt Xs.length t B
      have hcs : ∀ t < Xs.length, (Xs.length - t) * (2 ^ B - 1) =
          (Xs.length - (t + 1)) * (2 ^ B - 1) + (2 ^ B - 1) := fun t ht =>
        usumHigh_const_succ (2 ^ B - 1) ht
      have hbd₁ : ∀ Z ∈ Xs, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ =>
        (hbd Z hZ).mono_bdd
      have hbdc : ∀ t Xt, Xt ∈ Xs → ∀ Z ∈ Xt :: Ys t, BitSeq.Bounded Z (n + 2 * b) M₁ e :=
        fun t Xt hXt Z hZ => hbd₁ Z (by
          rcases List.mem_cons.1 hZ with rfl | hZ
          · exact hXt
          · exact hsub t Z hZ)
      obtain ⟨K, hK⟩ : ∃ K,
          K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * M₁) + 4) + 1 + 1) * n ^ 2 + M₁ + 1 := ⟨_, rfl⟩
      have hS : ∀ t, BitSeq.Bounded (usumB b (Ys t)) n K (e + 11) := fun t =>
        (bounded_usumB (fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono (by omega) le_rfl le_rfl)
          (hℓ t)).mono_bdd
      have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 11) := fun c =>
        (bounded_ofNat c n).mono_bdd
      /-- The invariant at $t\le m$ ("$S_t\le t\,(2^B-1)$", written with the slack
      constant). -/
      let H : Set (Sequent V) := {H | H ∈ (usumHighLaw b Xs B n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        BitSeq.zeroSeqs (usumB b (Ys t)) W n ++ BitSeq.zeroSeqs
          (uadd (usumB b (Ys t)) (BitSeq.ofNat ((Xs.length - t) * (2 ^ B - 1)))) W n
      have hline : ∀ t k, t ≤ k → RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 46) _
          (BitSeq.zeroSeqs (usumB b (Ys t)) W n ++ BitSeq.zeroSeqs
            (uadd (usumB b (Ys t)) (BitSeq.ofNat ((Xs.length - t) * (2 ^ B - 1)))) W n) :=
        fun t k htk =>
        ((RealizesEach.zeroSeqs_of_hyps
          (fun S hS' => Or.inr ⟨t, htk, List.mem_append_left _ hS'⟩)
          (fun i _ hi => hS t i hi)).mono_depth (d' := e + 46)).append
        ((RealizesEach.zeroSeqs_of_hyps
          (fun S hS' => Or.inr ⟨t, htk, List.mem_append_right _ hS'⟩)
          (fun i _ hi => bounded_uadd_common (hS t) (hC _) i hi)).mono_depth (d' := e + 46))
      /-- The hypotheses of the law for a number $X$ of the list: $X_i\Rightarrow$,
      $B\le i<n$. -/
      have hXz : ∀ k Xt, Xt ∈ Xs →
          RealizesEach _ (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 46) (M₁ + 1)
            (BitSeq.zeroSeqs Xt B n) := fun k Xt hXt =>
        (RealizesEach.zeroSeqs_of_hyps
          (fun S hS' => Or.inl (List.mem_flatMap.2 ⟨Xt, hXt, hS'⟩))
          (fun i _ hi => hbd₁ Xt hXt i (by omega))).mono_depth
      /-- Base ($L_0=()$): the empty sum is zero, so $S_0<2^W$, and
      $S_0+\underline{c_0}\equiv_n\underline{c_0}+S_0\equiv_n\underline{c_0}$. -/
      have hS0z : RealizesEach _ H (e + 46) _ (BitSeq.zeroSeqs (usumB b (Ys 0)) 0 n) :=
        (((hNil V b n).apply_nil rfl).mono_depth (d' := e + 46)).of_eq
          (congrArg (fun L => BitSeq.zeroSeqs (usumB b L) 0 n) hY0.symm)
      have z1 : RealizesEach _ H (e + 46) _
          (BitSeq.eqSeqs (uadd (usumB b (Ys 0)) (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1))))
            (uadd (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1))) (usumB b (Ys 0))) n) :=
        ((hCm _ _ n K (e + 11) (hS 0) (hC _)).apply_nil rfl).mono_depth
      have z2 : RealizesEach _ H (e + 46) _
          (BitSeq.eqSeqs (uadd (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1))) (usumB b (Ys 0)))
            (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1))) n) :=
        ((hZe _ _ n K (e + 11) (hC _) (hS 0)).apply (r := n) (by omega)
          (length_uaddZeroLaw_hyps _ _ le_rfl) hS0z).left
      have hC0W : RealizesEach _ H (e + 46) 2
          (BitSeq.zeroSeqs (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1)) : BitSeq V) W n) :=
        RealizesEach.zeroSeqs fun i hi _ => Realizes.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot (hcl 0) hi).symm
      have h0 : RealizesEach _ H (e + 46) _ (Inv 0) :=
        (hS0z.zeroSeqs_mono (Nat.zero_le W) le_rfl).append
          ((z1.eqSeqs_trans z2).zeroSeqs_of_eqSeqs_zeroSeqs hC0W)
      /-- Step ($t<m$, $L_{t+1}=(X_t,L_t)$): the step of the magnitude bound at $a=c_{t+1}$,
      with the hypotheses of the law for $X_t$ and the lines of $\mathrm{Inv}_t$. -/
      have hstep' : ∀ t Xt, t < Xs.length → Xt ∈ Xs →
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 46) _
            (BitSeq.zeroSeqs (usumB b (Xt :: Ys t)) W n ++ BitSeq.zeroSeqs
              (uadd (usumB b (Xt :: Ys t))
                (BitSeq.ofNat ((Xs.length - (t + 1)) * (2 ^ B - 1)))) W n) :=
        fun t Xt ht hXt =>
        (hSt _ b Xt (Ys t) B W ((Xs.length - (t + 1)) * (2 ^ B - 1)) n M₁ e _ _ hb
          (hlenb t ht) hBW hWn (lt_of_eq_of_lt (hcs t ht).symm (hcl t)) (hbdc t Xt hXt)
          (hXz t Xt hXt) ((hline t t le_rfl).of_eq (by rw [hcs t ht]))).mono_bounds le_rfl
          (polyBound_mono (M' := M₁ + (M₁ + 1) + (K + 1 + (uaddSize n K + 1)) + M₁) le_rfl (by
            have := (hlen t).2
            omega))
      have hstep : ∀ t < Xs.length,
          RealizesEach _ (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 46) _ (Inv (t + 1)) :=
        fun t ht =>
        (hstep' t (Xn t) ht (hYs t ht).1).of_eq (by
          change _ = BitSeq.zeroSeqs (usumB b (Ys (t + 1))) W n ++ BitSeq.zeroSeqs
            (uadd (usumB b (Ys (t + 1)))
              (BitSeq.ofNat ((Xs.length - (t + 1)) * (2 ^ B - 1)))) W n
          rw [(hYs t ht).2])
      /-- Assembly: the unrolled induction over $t=0,\dots,m$; the conclusion is the first
      half of the last invariant. -/
      have hQ : RealizesEach _ (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 46) _
          (BitSeq.zeroSeqs (usumB b Xs) W n) :=
        (hline Xs.length Xs.length le_rfl).left.of_eq (by rw [hYm])
      have fin := RealizesEach.of_invariant Inv Xs.length (ℓ := 2 * n)
        (fun t _ => length_zeroSeqs_append_le _ _ W n) h0 hstep hQ
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hmM) _) _)
      subst hK hW
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `usumHighLaw.pack`. -/
def usumHighLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (b : ℕ)
    (Xs : List (BitSeq V)) (B n : ℕ) :
    List (Derivation V) :=
  (usumHighLaw.pack τ κ).1 V b Xs B n

/-- `usumHighLaw_derivable` with the generator named. -/
@[blueprint "uni:usumhighlaw-realized"
  (statement := /-- The statement `usumHighLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usumHighLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (b : ℕ) (Xs : List (BitSeq V)) (B n M e : ℕ),
      1 ≤ b → Xs.length ≤ 2 ^ b → B + Nat.clog 2 (Xs.length + 1) + 3 ≤ n →
      (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
        (usumHighLaw b Xs B n).Realized (usumHighLaw.gen τ κ V b Xs B n) (e + 46)
          (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) :=
  (usumHighLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `usumHighLaw_derivable`, from the pack. -/
theorem usumHighLaw' : type_of% @TC0SubExp.ArithImpl.usumHighLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := usumHighLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V b Xs B n M e h1 h2 h3 h4
  exact (hc b Xs B n M e h1 h2 h3 h4).derivable

end ArithImpl

end TC0SubExp
