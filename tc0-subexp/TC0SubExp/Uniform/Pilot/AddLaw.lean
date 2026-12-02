import TC0SubExp.Uniform.Pilot.LawStep
import TC0SubExp.ArithImpl.AddLawsUnsigned

/-!
# One law of arithmetic with its generator: congruence of addition (pilot U0, part P2)

`uaddCongrLaw_derivable` and `uaddCongr_derivesEach` of `ArithImpl/AddLawsUnsigned.lean`
(an unrolled induction over the bit positions, with a constant `∃ c` in front) as **packs**:

* `uaddCongrLaw.pack τ κ : {ρ // … → ∃ c, ∀ {V} X X' Y Y' n M e, … →
  (uaddCongrLaw X X' Y Y' n).Realized (ρ V X X' Y Y' n) (e + 15) (c * ((n + 1) * (M + 1)) ^ c)}`.
  The generator `ρ` is a function of the data `V, X, X', Y, Y', n`; it is found by higher-order
  pattern unification while Lean checks the proof of the library, and it cannot depend on the
  constant `c`, on the bounds `M`, `e` or on a hypothesis. The proof is the proof of the
  library with `DerivesEach` replaced by `RealizesEach _` (24 of its 41 proof lines are
  unchanged literally; the other 17 differ by renamings only, see the notes).
* `uaddCongr.pack τ κ`: the form in which the law is used (`uaddCongr_derivesEach`).
* `uaddCongrLaw.gen_eq`: the synthesized generator, unfolded by `rfl`.

## Two parameters

The generator is relative to two families of generators that this pilot does not port:

* `τ`, generators of the small-tautology lemma (`IsTautGen`, see `LawStep.lean`);
* `κ`, a generator of the carry recurrence `carryRec_derivesEach` (`IsCarryRecGen`; its proof
  in the library is one more law, with three abstract steps and the conjunction and
  disjunction lemmas of `Proof/Threshold.lean`).

Both hypotheses stand inside the subtype; `exists_tautFam` and `exists_isCarryRecGen` discharge
them from the library theorems, so the two statements of the library are recovered
(`uaddCongrLaw_derivable'`, `uaddCongr_derivesEach'`).

`exists_isCarryRecGen` shows what a statement `∃ c, ∀ data bounds, … → Derives …` does *not*
say: that one derivation works for all bounds. Here this is recovered from monotonicity (the
derivation for the least bounds `M₀`, `e₀` of the first `i + 1` bits works for all).
-/

namespace TC0SubExp

universe u

open Formula PTK

namespace ArithImpl

/-! ### The carry recurrence as a parameter -/

/-- A family of generators for the carry recurrence: for bit sequences `X`, `Y` and a position
`i`, the two derivations of `C_{i+1}(X, Y) ⟺ maj(X_i, Y_i, C_i(X, Y))`. -/
abbrev CarryFam : Type (u + 1) :=
  (V : Type u) → BitSeq V → BitSeq V → ℕ → List (Derivation V)

/-- `κ` is a generator of the carry recurrence `carryRec_derivesEach`: with one constant `c`,
the list `κ V X Y i` realizes the two sequents of the recurrence at the position `i`, within
the bounds of the library, from every set of hypotheses. -/
@[blueprint "uni:is-carry-rec-gen"
  (statement := /-- A function $\kappa$ from two bit sequences $X,Y$ and a position $i$ to
    lists of two lists of lines is a \emph{generator of the carry recurrence} if there is a
    constant $c$ such that for $(n,M,e)$-bounded $X,Y$, every $i<n$ and every $\mathcal H$ the
    list $\kappa(X,Y,i)$ realizes
    $\mathsf{PTK}[e+12,\ c((n+1)(M+1))^c]\vdash^{\mathrm{each}}_{\mathcal H}
    C_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(X_i,Y_i,C_i(X,Y))$. -/)]
def IsCarryRecGen (κ : CarryFam.{u}) : Prop :=
  ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (X Y : BitSeq V) (n M e i : ℕ),
    BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → i < n →
      RealizesEach (κ V X Y i) hyps (e + 12) (c * ((n + 1) * (M + 1)) ^ c)
        (Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i)))

/-- The carry recurrence of the library gives a generator (by choice). The derivation chosen
for the least bounds of the bits `0, …, i` satisfies the bounds for all `n`, `M`, `e`. -/
@[blueprint "uni:exists-is-carry-rec-gen"
  (statement := /-- There is a generator of the carry recurrence (the carry recurrence of the
    library, with the derivations chosen for the least bounds of the bits $0,\dots,i$; they
    satisfy all larger bounds). -/)]
theorem exists_isCarryRecGen : ∃ κ : CarryFam.{u}, IsCarryRecGen κ := by
  classical
  obtain ⟨c, hc⟩ := carryRec_derivesEach.{u}
  have hex : ∀ (V : Type u) (X Y : BitSeq V) (i : ℕ), ∃ πs : List (Derivation V),
      ∀ (hyps : Set (Sequent V)) (n M e : ℕ), BitSeq.Bounded X n M e →
        BitSeq.Bounded Y n M e → i < n →
        RealizesEach πs hyps (e + 12) (c * ((n + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i))) := by
    intro V X Y i
    obtain ⟨fM, hfM⟩ : ∃ f : ℕ → ℕ, f = fun k => max (X k).size (Y k).size := ⟨_, rfl⟩
    obtain ⟨fe, hfe⟩ : ∃ f : ℕ → ℕ, f = fun k => max (X k).depth (Y k).depth := ⟨_, rfl⟩
    have hM₀ : ∀ k < i + 1, fM k ≤ (Finset.range (i + 1)).sup fM := fun k hk =>
      Finset.le_sup (Finset.mem_range.2 hk)
    have he₀ : ∀ k < i + 1, fe k ≤ (Finset.range (i + 1)).sup fe := fun k hk =>
      Finset.le_sup (Finset.mem_range.2 hk)
    have hX₀ : BitSeq.Bounded X (i + 1) ((Finset.range (i + 1)).sup fM)
        ((Finset.range (i + 1)).sup fe) := fun k hk =>
      ⟨le_trans (by rw [hfM]; exact le_max_left _ _) (hM₀ k hk),
        le_trans (by rw [hfe]; exact le_max_left _ _) (he₀ k hk)⟩
    have hY₀ : BitSeq.Bounded Y (i + 1) ((Finset.range (i + 1)).sup fM)
        ((Finset.range (i + 1)).sup fe) := fun k hk =>
      ⟨le_trans (by rw [hfM]; exact le_max_right _ _) (hM₀ k hk),
        le_trans (by rw [hfe]; exact le_max_right _ _) (he₀ k hk)⟩
    obtain ⟨πs, hπs⟩ := (hc (∅ : Set (Sequent V)) X Y (i + 1) _ _ i hX₀ hY₀
      (Nat.lt_succ_self i)).exists_realizesEach
    refine ⟨πs, fun hyps n M e hX hY hi => ?_⟩
    have hM : (Finset.range (i + 1)).sup fM ≤ M := Finset.sup_le fun k hk => by
      have hk' := lt_of_lt_of_le (Finset.mem_range.1 hk) hi
      rw [hfM]
      exact max_le (hX k hk').1 (hY k hk').1
    have he : (Finset.range (i + 1)).sup fe ≤ e := Finset.sup_le fun k hk => by
      have hk' := lt_of_lt_of_le (Finset.mem_range.1 hk) hi
      rw [hfe]
      exact max_le (hX k hk').2 (hY k hk').2
    exact hπs.mono (Nat.add_le_add_right he 12) (polyBound_mono hi hM) (Set.empty_subset _)
  choose κ hκ using hex
  exact ⟨κ, c, fun {V} hyps X Y n M e i hX hY hi => hκ V X Y i hyps n M e hX hY hi⟩

/-! ### Congruence of addition -/

/-- Congruence of addition in PTK (`uaddCongrLaw_derivable`), with the derivations named: a
pack with a constant in front, relative to generators `τ` of the small-tautology lemma and `κ`
of the carry recurrence. The generator is a function of `V, X, X', Y, Y', n`, found by
unification. -/
def uaddCongrLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (X X' Y Y' : BitSeq V) (n M e : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded X' n M e → BitSeq.Bounded Y n M e →
          BitSeq.Bounded Y' n M e →
          (uaddCongrLaw X X' Y Y' n).Realized (ρ V X X' Y Y' n) (e + 15)
            (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cR, hR⟩ := hκ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X X' Y Y' n M e hX hX' hY hY' =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      let H : Set (Sequent V) := {H | H ∈ (uaddCongrLaw X X' Y Y' n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i => Formula.iffSeqs (carry X Y i) (carry X' Y' i)
      have hXX : ∀ k, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
          (BitSeq.eqSeqs X X' n) := fun k =>
        (RealizesEach.eqSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_left _ hP)) hX
          hX').mono_depth
      have hYY : ∀ k, RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _
          (BitSeq.eqSeqs Y Y' n) := fun k =>
        (RealizesEach.eqSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_right _ hP)) hY
          hY').mono_depth
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 15) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.iffSeqs_of_hyps (fun P hP => Or.inr ⟨i, hik, hP⟩)
          (size_depth_carry_le hX hY (hik.trans hk))
          (size_depth_carry_le hX' hY' (hik.trans hk))).mono_depth
      have h0 : RealizesEach _ H (e + 15) _ (Inv 0) :=
        (RealizesEach.iffSeqs_refl_le (size_depth_carry_le hX hY (Nat.zero_le n))).mono_depth
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 15) _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ uaddCongrStepLaw_valid (k := 3) (by decide) _
          (uaddCongrStepLaw_subst (X i) (X' i) (Y i) (Y' i) (carry X Y i) (carry X' Y' i)
            (carry X Y (i + 1)) (carry X' Y' (i + 1)))
          (uaddCongrStep_atoms hX hX' hY hY' hi) (by omega)
          (((((hR _ X Y n M e i hX hY hi).mono_depth.append
            (hR _ X' Y' n M e i hX' hY' hi).mono_depth).append ((hXX i).eqSeqs_bit hi)).append
            ((hYY i).eqSeqs_bit hi)).append (hline i i le_rfl hi.le))
      have hbits : RealizesEach _ (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 15) _
          (BitSeq.eqSeqs (uadd X Y) (uadd X' Y') n) :=
        RealizesEach.eqSeqs fun i hi =>
          Law.realizes_step_of_abstract (hτ _) _ uaddCongrBitLaw_valid (k := 6) (by decide) _
            (uaddCongrBitLaw_subst (X i) (X' i) (Y i) (Y' i) (carry X Y i) (carry X' Y' i))
            (uaddCongrBit_atoms hX hX' hY hY' hi) (by omega)
            ((((hXX n).eqSeqs_bit hi).append ((hYY n).eqSeqs_bit hi)).append
              (hline i n hi.le le_rfl))
      exact RealizesEach.of_invariant Inv n (ℓ := 2) (fun _ _ => le_rfl) h0 hstep
        (hbits.append (hline n n le_rfl le_rfl))
    case hf => poly_bdd⟩

/-- The generator of congruence of addition: for the data `X, X', Y, Y', n`, one derivation for
each of the `2 n + 2` conclusions of the law. -/
def uaddCongrLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X X' Y Y' : BitSeq V)
    (n : ℕ) : List (Derivation V) :=
  (uaddCongrLaw.pack τ κ).1 V X X' Y Y' n

/-- The generator that Lean synthesized, unfolded (by `rfl`): the unrolled induction with
* base: two copies of the initial sequent for `C_0`;
* step `i`: the step from the abstract law over eight atoms, after the derivations of its ten
  hypotheses (the two carry recurrences from `κ`, the hypotheses of the law at `i` and the
  invariant at `i` as lines);
* conclusions: for each bit `i` the step from the abstract law over six atoms, then the last
  invariant as two lines.

The hypotheses of the law at the position `i` are taken by position out of the list of all
`2 n` one-line derivations (`drop (2 * i)`, `take 2`), as the proof of the library takes them
out of `X ≡ₙ X'`. -/
theorem uaddCongrLaw.gen_eq (τ : TautFam) (κ : CarryFam.{u}) {V : Type u}
    (X X' Y Y' : BitSeq V) (n : ℕ) :
    uaddCongrLaw.gen τ κ V X X' Y Y' n =
      invariantGen [ax.gen (carry X Y 0), ax.gen (carry X Y 0)]
        (fun i => stepOfAbstract.gen τ
          (uaddCongrStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
          ![X i, X' i, Y i, Y' i, carry X Y i, carry X' Y' i, carry X Y (i + 1),
            carry X' Y' (i + 1)]
          (κ V X Y i ++ κ V X' Y' i ++
            (((List.range n).flatMap fun k =>
              (Formula.iffSeqs (X k) (X' k)).map hypLe.gen).drop (2 * i)).take 2 ++
            (((List.range n).flatMap fun k =>
              (Formula.iffSeqs (Y k) (Y' k)).map hypLe.gen).drop (2 * i)).take 2 ++
            (Formula.iffSeqs (carry X Y i) (carry X' Y' i)).map hypLe.gen))
        n
        (((List.range n).flatMap fun i => stepOfAbstract.gen τ
          (uaddCongrBitLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))
          ![X i, X' i, Y i, Y' i, carry X Y i, carry X' Y' i]
          ((((List.range n).flatMap fun k =>
              (Formula.iffSeqs (X k) (X' k)).map hypLe.gen).drop (2 * i)).take 2 ++
            (((List.range n).flatMap fun k =>
              (Formula.iffSeqs (Y k) (Y' k)).map hypLe.gen).drop (2 * i)).take 2 ++
            (Formula.iffSeqs (carry X Y i) (carry X' Y' i)).map hypLe.gen)) ++
          (Formula.iffSeqs (carry X Y n) (carry X' Y' n)).map hypLe.gen) := rfl

/-- Congruence of addition, realized (`uaddCongrLaw_derivable` with the generator named). -/
@[blueprint "uni:uadd-congr-law-realized"
  (statement := /-- \emph{Congruence of addition, with a generator.} Let $\tau$ be a generator
    of the small-tautology lemma and $\kappa$ a generator of the carry recurrence. There is a
    constant $c$ such that for all $(n,M,e)$-bounded bit sequences $X,X',Y,Y'$ the list
    $\mathrm{gen}_{\tau,\kappa}(X,X',Y,Y',n)$ of $2n+2$ lists of lines realizes the
    derivability of the law
    $X\equiv_nX',\ Y\equiv_nY'\vdash X+Y\equiv_nX'+Y',\ C_n(X,Y)\Leftrightarrow C_n(X',Y')$
    with depth $e+15$ and size $c((n+1)(M+1))^c$. The generator depends on the data
    $X,X',Y,Y',n$ only, not on the bounds $M,e$. -/)]
theorem uaddCongrLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) : ∃ c : ℕ, ∀ {V : Type u} (X X' Y Y' : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded X' n M e → BitSeq.Bounded Y n M e →
        BitSeq.Bounded Y' n M e →
        (uaddCongrLaw X X' Y Y' n).Realized (uaddCongrLaw.gen τ κ V X X' Y Y' n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (uaddCongrLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `uaddCongrLaw_derivable`, from the pack. -/
theorem uaddCongrLaw_derivable' : type_of% @uaddCongrLaw_derivable.{u} :=
  let ⟨_, hτ⟩ := exists_tautFam
  let ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := uaddCongrLaw_realized hτ hκ
  ⟨c, fun X X' Y Y' n M e hX hX' hY hY' => (hc X X' Y Y' n M e hX hX' hY hY').derivable⟩

/-- Congruence of addition, as it is used (`uaddCongr_derivesEach`): a pack with a constant in
front whose generator takes the derivations of the two premises. -/
def uaddCongr.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → BitSeq V → BitSeq V → BitSeq V → BitSeq V → ℕ → List (Derivation V) →
        List (Derivation V) → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (X X' Y Y' : BitSeq V)
        (n M e D s₁ s₂ : ℕ) (π₁ π₂ : List (Derivation V)), BitSeq.Bounded X n M e →
        BitSeq.Bounded X' n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Y' n M e → e + 15 ≤ D →
        RealizesEach π₁ hyps D s₁ (BitSeq.eqSeqs X X' n) →
        RealizesEach π₂ hyps D s₂ (BitSeq.eqSeqs Y Y' n) →
        RealizesEach (ρ V X X' Y Y' n π₁ π₂) hyps D
          (4 * n * (s₁ + s₂) + c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (uadd X Y) (uadd X' Y') n)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨c, hc⟩ := uaddCongrLaw_realized hτ hκ
    exact ⟨c, fun hyps X X' Y Y' n M e D s₁ s₂ π₁ π₂ hX hX' hY hY' hD h₁ h₂ =>
      ((hc X X' Y Y' n M e hX hX' hY hY').apply (r := 4 * n) hD
        (length_uaddCongrLaw_hyps X X' Y Y' le_rfl) (h₁.append h₂)).left⟩⟩

/-- The generator of `uaddCongr.pack`. -/
def uaddCongr.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) (X X' Y Y' : BitSeq V) (n : ℕ)
    (π₁ π₂ : List (Derivation V)) : List (Derivation V) :=
  (uaddCongr.pack τ κ).1 V X X' Y Y' n π₁ π₂

/-- The generator of the law as it is used, unfolded (by `rfl`): the derivations of the two
premises, concatenated, in front of each derivation of the law; the first `2 n` of them. -/
theorem uaddCongr.gen_eq (τ : TautFam) (κ : CarryFam.{u}) {V : Type u} (X X' Y Y' : BitSeq V)
    (n : ℕ) (π₁ π₂ : List (Derivation V)) :
    uaddCongr.gen τ κ V X X' Y Y' n π₁ π₂ =
      ((uaddCongrLaw.gen τ κ V X X' Y Y' n).map ((π₁ ++ π₂).flatten ++ ·)).take
        (BitSeq.eqSeqs (uadd X Y) (uadd X' Y') n).length := rfl

/-- The statement of the library, `uaddCongr_derivesEach`, from the pack. -/
theorem uaddCongr_derivesEach' : type_of% @uaddCongr_derivesEach.{u} :=
  let ⟨τ, hτ⟩ := exists_tautFam
  let ⟨κ, hκ⟩ := exists_isCarryRecGen.{u}
  let ⟨c, hc⟩ := (uaddCongr.pack τ κ).2 hτ hκ
  ⟨c, fun hyps X X' Y Y' n M e D s₁ s₂ hX hX' hY hY' hD h₁ h₂ =>
    let ⟨π₁, h₁⟩ := h₁.exists_realizesEach
    let ⟨π₂, h₂⟩ := h₂.exists_realizesEach
    (hc hyps X X' Y Y' n M e D s₁ s₂ π₁ π₂ hX hX' hY hY' hD h₁ h₂).derivesEach⟩

end ArithImpl

end TC0SubExp
