import TC0SubExp.ArithImpl.MulLawDefs
import TC0SubExp.ArithImpl.MulSem
import TC0SubExp.ArithImpl.SumLawsUnsigned

/-!
# The multiplication package: laws of the unsigned iterated sum over lists

Theorem module, first of five (`MulLawsList` ← `MulLawsUnsigned` ← `MulLawsRing`,
`MulLawsSigned` ← `MulLaws`): the derivability statements of the eight **generic** laws of
`TC0SubExp.ArithImpl.MulLawDefs` about the unsigned iterated sum `usumB` of a list of bit
sequences and about the scaling `scaleSeq`. All eight are proved; twenty small lemmas (sizes,
depths, lengths of lists of sequents, structural facts about lists and about `scaleSeq` at an
index; listed below) were stated with `-- HINT:` lines and proved by the fill pipeline. Also
proved here: `BitSeq.forall_eqSeqs_eval_iff` (the sequents of `X ≡ₙ Y` are true iff the two
values agree; the bridge for the semantic validity of the laws).

1. `usumCongrLaw_derivable`: congruence (entrywise `≡ₙ` lists have `≡ₙ` sums);
2. `usumZeroLaw_derivable`: a sum of zeros is zero;
3. `usumAddLaw_derivable`: linearity, `usum (Xs + Ys) ≡ₙ usum Xs + usum Ys`;
4. `usumSwapLaw_derivable`: **interchange of two summations**, by an unrolled induction over
   the columns (from 1, 2, 3 and the recurrence);
5. `scaleAddLaw_derivable`: `a · 2^j · (Y + Z) ≡ₙ a · 2^j · Y + a · 2^j · Z` (an induction over
   the positions, on the model of `uaddCommLaw_derivable`; the invariant says that the carry of
   the scaled operands into `i` is `a ∧ C_{i-j}`);
6. `scaleCommLaw_derivable`: two scalings commute (bit by bit, no induction);
7. `usumScaleLaw_derivable`: homogeneity, `a · 2^j · usum Ls ≡ₙ usum (a · 2^j · L)` (from 5,
   the congruence of scaling `usumScale_congr_derivesEach` and `usumScale_zero_derivesEach`);
8. `usumEqZeroLaw_derivable`: the summands of a zero sum without overflow are zero (a downward
   induction over the list, from the recurrence, `usumHighLaw`, `uaddCommLaw` and
   `uaddEqZeroLaw`).

None of them uses the construction of `usumB`: the laws 1–4, 7, 8 are unrolled inductions over
the list from the unsigned recurrence `usumConsLaw_derivable`
(`usum_b (X :: Xs) ≡ₙ usum_b Xs + X`, used through `usumList_cons_derivesEach`),
`usumNilLaw_derivable` and laws of addition, on the model of `usumBlockLaw_derivable` of
`TC0SubExp.ArithImpl.SumLawsUnsigned`: the chain of suffixes `exists_suffix_chain` (for 1 and 3
the suffixes of the list of pairs `List.zip Xs Ys`), an invariant of at most `2 n` sequents and
`DerivesEach.of_invariant`. A chain of `m` equivalences is never composed with `eqSeqs_trans`.

## Form of the statements

As in `TC0SubExp.ArithImpl.SumLawsUnsigned`: the bit sequences of a list are bounded up to the
position `n + 2 b` (size `≤ M`, depth `≤ e`), a law is derivable with depth `e + K` and size
`c · ((N + 1)(M + 1))^c`, where `N` is the sum of the horizon `n`, of the number of operands
and of `2^b`. Side conditions (`1 ≤ b`, the capacity `m ≤ 2^b`, equal lengths, the horizon of
`usumEqZeroLaw`) are hypotheses of the statements; the negative controls are in
`TC0SubExp.ArithImpl.MulTest`.

The depths of the derivations (the statements have the offsets `40, 40, 48, 62, 16, 6, 42,
48`): 1: `e + 38`; 2: `e + 38`; 3: `e + 45`; 4: `e + 59` (linearity, stated with `e + 48`, at
entries of depth `e + 11`); 5: `e + 13`; 6: `e + 4`; 7: `e + 39`; 8: `e + 46`.

## Method

The recipe of the module docstring of `TC0SubExp.ArithImpl.LawCalc`. In the list laws the size
is a function of the horizon `n` and of `M₁ = M + N` (`PolyBdd.elim_le`); the common bound of
the bits of the numbers and of their iterated sums is `usumListSize n M₁` (registered for
`poly_bdd`). Helpers of general use that are missing from `LawCalc` are marked `-- GENERAL:`
(`DerivesEach.of_lt_or_le`, `DerivesEach.zeroSeqs_of_top`, `usumAdd_uaddSize_mono`,
`usumEqZero_chain_cover`).

## Lemmas proved by the fill pipeline

Each of them has `-- HINT:` lines whose first word is its class.

* `[A]` (a template of the same shape is proved above the lemma): `scaleAddBit_atoms`,
  `scaleAddLowStep_atoms`, `scaleAddLowBit_atoms`, `scaleCommBit_atoms`,
  `usumScaleCongrBit_atoms`, `usumScaleZeroBit_atoms` (bounds of the atoms of a step; template
  `scaleAddStep_atoms`); `usumCongrLaw_hyps_length_le`, `usumHighLaw_hyps_length_le` (numbers of
  hypotheses; template `usumZeroLaw_hyps_length_le`).
* `[B]` (the template is in another file and is quoted in the hint): `usumAdd_uaddSize_mono`
  (template `carrySize_mono_left`), `scaleAdd_bounded_scaleSeq` (template `bounded_blockMask`),
  `scaleAddInvSeqs_bdd` (template `DerivesEach.iffSeqs_of_hyps`).
* `[C]` (structural facts): `scaleAddInv_succ_of_le`, `scaleAdd_uadd_of_lt`,
  `scaleAdd_uadd_of_le`, `scaleComm_scaleSeq_of_le`, `scaleComm_scaleSeq_of_lt` (a definition
  at an index); `usumSwap_zipWith_revList`, `usumSwap_mem_zip_revList` (lists, by induction);
  `usumEqZero_chain_cover` (the suffix chain covers the list); `usumEqZero_horizon` (an
  inequality with `Nat.clog`).

Their statements were evaluated on small instances.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### The judgement `≡ₙ`, semantically (proved) -/

@[blueprint "aux:arithimpl-mul-eqseqs-eval"
  (statement := /-- All sequents of $X\equiv_nY$ are true under $\sigma$ iff
    $\mathrm{val}^n_\sigma(X)=\mathrm{val}^n_\sigma(Y)$. (Used for the semantic validity of
    the laws whose conclusion is such a judgement.) -/)]
theorem BitSeq.forall_eqSeqs_eval_iff {V : Type u} (σ : V → Bool) (X Y : BitSeq V) (n : ℕ) :
    (∀ S ∈ BitSeq.eqSeqs X Y n, S.eval σ = true) ↔ BitSeq.val σ X n = BitSeq.val σ Y n := by
  have h1 : (∀ S ∈ BitSeq.eqSeqs X Y n, S.eval σ = true) ↔
      ∀ i < n, (X i).eval σ = (Y i).eval σ := by
    simp only [BitSeq.eqSeqs, List.mem_flatMap, List.mem_range, forall_exists_index, and_imp]
    constructor
    · intro h i hi
      exact (Formula.forall_iffSeqs_eval σ (X i) (Y i)).1 fun S hS => h S i hi hS
    · intro h S i hi hS
      exact (Formula.forall_iffSeqs_eval σ (X i) (Y i)).2 (h i hi) S hS
  rw [h1]
  constructor
  · exact fun h => BitSeq.val_congr h
  · intro h i hi
    have h2 := congrArg (fun v => v.testBit i) h
    simpa only [BitSeq.testBit_val, hi, decide_true, Bool.true_and] using h2

/-! ### Helpers shared by the unrolled inductions over a list -/

/-- The common size bound of the bits `< n` of the operands of the list laws: of the bit
sequences of a list (size `≤ M`) and of the unsigned iterated sum of at most `M` of them with
`2 ^ b ≤ M`. -/
@[blueprint "aux:arithimpl-mull-usumlistsize"
  (statement := /-- $\mathrm{usumListSize}(n,M):=12\,(M^2(2M^3+4)+2)\,n^2+M$: a common bound for
    the sizes of the first $n$ bits of bit sequences of size $\le M$ and of the unsigned
    iterated sum $\mathrm{usum}_b$ of at most $M$ of them, when $2^b\le M$. -/)]
def usumListSize (n M : ℕ) : ℕ := 12 * (M * M * (2 * (M * M * M) + 4) + 1 + 1) * n ^ 2 + M

@[blueprint "aux:arithimpl-mull-polybdd-usumlistsize"
  (statement := /-- $\mathrm{usumListSize}$ is polynomially bounded. -/)]
theorem polyBdd_usumListSize : PolyBdd usumListSize := by
  unfold usumListSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_usumListSize)

section ListHelpers

variable {V : Type u}

@[blueprint "aux:arithimpl-mull-le-usumlistsize"
  (statement := /-- $M\le\mathrm{usumListSize}(n,M)$. -/)]
theorem le_usumListSize (n M : ℕ) : M ≤ usumListSize n M :=
  Nat.le_add_left _ _

@[blueprint "aux:arithimpl-mull-usumlist-bounded"
  (statement := /-- If the at most $M$ bit sequences of a list are $(n+2b,M,e)$-bounded and
    $2^b\le M$, their unsigned iterated sum $\mathrm{usum}_b$ is
    $(n,\mathrm{usumListSize}(n,M),e+11)$-bounded. -/)]
theorem usumList_bounded {L : List (BitSeq V)} {b n M e : ℕ}
    (hL : ∀ Z ∈ L, BitSeq.Bounded Z (n + 2 * b) M e) (hlen : L.length ≤ M) (hb : 2 ^ b ≤ M) :
    BitSeq.Bounded (usumB b L) n (usumListSize n M) (e + 11) :=
  (bounded_usumB (fun Z hZ => (hL Z hZ).mono (by omega) le_rfl le_rfl)
    (Nat.mul_le_mul hlen (by omega))).mono_bdd (Nat.le_add_right _ _)

@[blueprint "aux:arithimpl-mull-usumlist-entry-bounded"
  (statement := /-- An $(n+2b,M,e)$-bounded bit sequence is
    $(n,\mathrm{usumListSize}(n,M),e+11)$-bounded: the bounds of an iterated sum. -/)]
theorem usumList_entry_bounded {X : BitSeq V} {b n M e : ℕ}
    (hX : BitSeq.Bounded X (n + 2 * b) M e) :
    BitSeq.Bounded X n (usumListSize n M) (e + 11) :=
  hX.mono (Nat.le_add_right _ _) (le_usumListSize n M) (Nat.le_add_right _ _)

end ListHelpers

@[blueprint "aux:arithimpl-mull-usumlist-cons-each"
  (statement := /-- \emph{The unsigned recurrence, as it is used.} There is a constant $c$ such
    that for $b\ge1$, bit sequences $X,X^{(1)},\dots,X^{(m)}$ that are $(n+2b,M,e)$-bounded,
    $m+1\le2^b$ and $n+m+2^b\le M$, and every set $\mathcal H$ of hypotheses:
    $\mathrm{usum}_b(X,X^{(1)},\dots,X^{(m)})\equiv_n\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})+X$ is
    derivable from $\mathcal H$ with depth $e+38$ and size $c\,((M+1)(M+1))^c$. -/)]
theorem usumList_cons_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (b : ℕ)
    (X : BitSeq V) (Xs : List (BitSeq V)) (n M e : ℕ), 1 ≤ b → Xs.length + 1 ≤ 2 ^ b →
      n + Xs.length + 2 ^ b ≤ M → (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
      DerivesEach hyps (e + 38) (c * ((M + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (usumB b (X :: Xs)) (uadd (usumB b Xs) X) n) := by
  obtain ⟨c, hc⟩ := usumConsLaw_derivable.{u}
  exact ⟨c, fun hyps b X Xs n M e hb hlen hM hbd =>
    ((hc b X Xs n M e hb hlen hbd).of_le le_rfl (polyBound_mono hM le_rfl)).apply_nil rfl⟩

/-! ### Congruence, zero, linearity -/

-- PROOF (an unrolled induction over the pairs). `Ps := List.zip Xs Ys`, `Qs t` the list of the
-- last `t` pairs (`exists_suffix_chain`), `Xs = Ps.map Prod.fst`, `Ys = Ps.map Prod.snd`
-- (`List.map_fst_zip`, `List.map_snd_zip`, from the equality of the lengths),
--   `Inv t := BitSeq.eqSeqs (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) n`.
-- Base: both sides are `usumB b []`: reflexivity.
-- Step (`Qs (t+1) = (X, Y) :: Qs t`):
--   `usumB b (X :: …) ≡ uadd (usumB b …) X`           `usumConsLaw_derivable`
--   `               ≡ uadd (usumB b …) Y`           `uaddCongr_derivesEach`, `Inv t`, the
--                                                    hypotheses `X ≡ₙ Y` of the law
--   `               ≡ usumB b (Y :: …)`             `usumConsLaw_derivable`, reversed.
-- Depth: the recurrence `e + 38`; the congruence at operands of depth `e + 11` (`e + 26`).
@[blueprint "lem:arith-mul-usumcongr-derivable"
  (statement := /-- \emph{Congruence of the unsigned iterated sum in PTK:} for $b\ge1$ and two
    lists of the same length $m\le2^b$ of $(n+2b,M,e)$-bounded bit sequences, the law
    $X^{(t)}\equiv_nY^{(t)}\ (t\le m)\vdash\mathrm{usum}_b(\vec X)\equiv_n\mathrm{usum}_b(\vec Y)$
    is derivable with depth $e+40$ and size $c\,((n+m+2^b+1)(M+1))^c$. -/)]
theorem usumCongrLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b : ℕ) (Xs Ys : List (BitSeq V))
    (n M e : ℕ), 1 ≤ b → Xs.length = Ys.length → Xs.length ≤ 2 ^ b →
      (∀ Y ∈ Xs ++ Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
      (usumCongrLaw b Xs Ys n).Derivable (e + 40)
        (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumList_cons_derivesEach.{u}
  obtain ⟨c₂, hG⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b Xs Ys n M e hb hXY hmb hbd =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The list of the
    pairs $(X^{(t)},Y^{(t)})$ and the lists $Q_t$ of its last $t$ pairs: $Q_0=()$,
    $Q_{t+1}=((X,Y),Q_t)$, $Q_m$ is the whole list. Write $\vec X_t$, $\vec Y_t$ for the lists
    of the first and of the second components of $Q_t$. The sums and the numbers are
    $(n,\mathrm{usumListSize}(n,M_1),e+11)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hlenP : (List.zip Xs Ys).length = Xs.length := by
      rw [List.length_zip, ← hXY, Nat.min_self]
    obtain ⟨Qs, hQ0, hQm, hQs, hsub, hlen⟩ := exists_suffix_chain (List.zip Xs Ys)
    rw [hlenP] at hQm hQs hlen
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hmM : Xs.length ≤ M₁ := by omega
    have hp1 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.1 (n + 2 * b) M₁ e := fun p hp =>
      (hbd p.1 (List.mem_append_left _ (List.of_mem_zip (a := p.1) (b := p.2) hp).1)).mono_bdd
    have hp2 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.2 (n + 2 * b) M₁ e := fun p hp =>
      (hbd p.2 (List.mem_append_right _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2)).mono_bdd
    have hfst : ∀ t, ∀ Z ∈ (Qs t).map Prod.fst, BitSeq.Bounded Z (n + 2 * b) M₁ e :=
      fun t Z hZ => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
        exact hp1 p (hsub t p hp)
    have hsnd : ∀ t, ∀ Z ∈ (Qs t).map Prod.snd, BitSeq.Bounded Z (n + 2 * b) M₁ e :=
      fun t Z hZ => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
        exact hp2 p (hsub t p hp)
    have hS : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map Prod.fst)) n (usumListSize n M₁)
        (e + 11) := fun t =>
      usumList_bounded (hfst t) (by rw [List.length_map]; exact (hlen t).2.trans hmM) (by omega)
    have hS' : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map Prod.snd)) n (usumListSize n M₁)
        (e + 11) := fun t =>
      usumList_bounded (hsnd t) (by rw [List.length_map]; exact (hlen t).2.trans hmM) (by omega)
    /-- The invariant at $t\le m$ is
    $\mathrm{Inv}_t=(\mathrm{usum}_b(\vec X_t)\equiv_n\mathrm{usum}_b(\vec Y_t))$ ($2n$
    sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (usumCongrLaw b Xs Ys n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.eqSeqs (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) n
    have hline : ∀ t k, t ≤ k → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
        (BitSeq.eqSeqs (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) n) :=
      fun t k htk =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨t, htk, hS⟩) (hS t) (hS' t)).mono_depth
    /-- The hypotheses $X\equiv_nY$ of the law, for a pair $(X,Y)$ of the list. -/
    have hpair : ∀ k, ∀ p ∈ List.zip Xs Ys, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
        (BitSeq.eqSeqs p.1 p.2 n) := fun k p hp =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inl (List.mem_flatMap.2 ⟨p, hp, hS⟩))
        (usumList_entry_bounded (hp1 p hp)) (usumList_entry_bounded (hp2 p hp))).mono_depth
    /-- Base: both sums are the sum of the empty list: reflexivity. -/
    have h0 : DerivesEach H (e + 40) _ (Inv 0) :=
      ((DerivesEach.eqSeqs_refl (hS 0)).mono_depth (d' := e + 40)).of_eq (by
        change _ = BitSeq.eqSeqs (usumB b ((Qs 0).map Prod.fst))
          (usumB b ((Qs 0).map Prod.snd)) n
        simp only [hQ0, List.map_nil])
    /-- Step ($t<m$, $Q_{t+1}=((X,Y),Q_t)$): the recurrence for $(X,\vec X_t)$, the congruence
    of addition with the lines of $\mathrm{Inv}_t$ and the hypotheses $X\equiv_nY$ of the law,
    and the recurrence for $(Y,\vec Y_t)$, reversed:
    $\mathrm{usum}_b(X,\vec X_t)\equiv\mathrm{usum}_b(\vec X_t)+X\equiv
    \mathrm{usum}_b(\vec Y_t)+Y\equiv\mathrm{usum}_b(Y,\vec Y_t)$. -/
    have hstep' : ∀ t, ∀ p ∈ List.zip Xs Ys, t < Xs.length →
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
          (BitSeq.eqSeqs (usumB b (p.1 :: (Qs t).map Prod.fst))
            (usumB b (p.2 :: (Qs t).map Prod.snd)) n) :=
      fun t p hp ht =>
      (((hUc _ b p.1 ((Qs t).map Prod.fst) n M₁ e hb
          (by rw [List.length_map]; have := (hlen t).1; omega)
          (by rw [List.length_map]; have := (hlen t).2; omega)
          (List.forall_mem_cons.2 ⟨hp1 p hp, hfst t⟩)).mono_depth (d' := e + 40)).eqSeqs_trans
        (hG _ (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) p.1 p.2 n
          (usumListSize n M₁) (e + 11) (e + 40) _ _ (hS t) (hS' t)
          (usumList_entry_bounded (hp1 p hp)) (usumList_entry_bounded (hp2 p hp)) (by omega)
          (hline t t le_rfl) (hpair t p hp))).eqSeqs_trans
        ((hUc _ b p.2 ((Qs t).map Prod.snd) n M₁ e hb
          (by rw [List.length_map]; have := (hlen t).1; omega)
          (by rw [List.length_map]; have := (hlen t).2; omega)
          (List.forall_mem_cons.2 ⟨hp2 p hp, hsnd t⟩)).mono_depth (d' := e + 40)).eqSeqs_symm
    have hstep : ∀ t < Xs.length,
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _ (Inv (t + 1)) := fun t ht => by
      obtain ⟨p, hp, heq⟩ := hQs t ht
      exact (hstep' t p hp ht).of_eq (by
        change _ = BitSeq.eqSeqs (usumB b ((Qs (t + 1)).map Prod.fst))
          (usumB b ((Qs (t + 1)).map Prod.snd)) n
        simp only [heq, List.map_cons])
    /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $2n$ sequents per invariant;
    the conclusion is the last invariant ($\vec X_m$, $\vec Y_m$ are the two lists). -/
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 40) _
        (BitSeq.eqSeqs (usumB b Xs) (usumB b Ys) n) :=
      (hline Xs.length Xs.length le_rfl).of_eq (by
        rw [hQm, List.map_fst_zip hXY.le, List.map_snd_zip hXY.ge])
    have fin := DerivesEach.of_invariant Inv Xs.length (ℓ := 2 * n)
      (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hmM) _) _)
    exact fin'
  case hf => poly_bdd

-- PROOF (an unrolled induction over the numbers). `Ys t` the list of the last `t` numbers
-- (`exists_suffix_chain`),
--   `Inv t := BitSeq.zeroSeqs (usumB b (Ys t)) 0 n`   (`n` sequents).
-- Base: `usumNilLaw_derivable` (depth `18`).
-- Step: `usumB b (X :: Ys t) ≡ₙ uadd (usumB b (Ys t)) X` (`usumConsLaw_derivable`), and
-- `uaddZeroLaw_derivable` at `(usumB b (Ys t), X)` with the hypotheses `X ≡ₙ 0` of the law gives
-- `uadd (usumB b (Ys t)) X ≡ₙ usumB b (Ys t)`, which is `≡ₙ 0` by `Inv t`
-- (`DerivesEach.zeroSeqs_of_eqSeqs_zeroSeqs`).
-- Depth: the recurrence `e + 38`; the zero law at operands of depth `e + 11` (`e + 26`).
@[blueprint "lem:arith-mul-usumzero-derivable"
  (statement := /-- \emph{A sum of zeros is zero, in PTK:} for $b\ge1$ and a list of
    $m\le2^b$ bit sequences that are $(n+2b,M,e)$-bounded, the law
    $X^{(t)}\equiv_n\underline0\ (t\le m)\vdash\mathrm{usum}_b(\vec X)\equiv_n\underline0$ is
    derivable with depth $e+40$ and size $c\,((n+m+2^b+1)(M+1))^c$. -/)]
theorem usumZeroLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b : ℕ) (Xs : List (BitSeq V))
    (n M e : ℕ), 1 ≤ b → Xs.length ≤ 2 ^ b → (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
      (usumZeroLaw b Xs n).Derivable (e + 40)
        (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumList_cons_derivesEach.{u}
  obtain ⟨c₂, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨c₃, hZe⟩ := uaddZeroLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b Xs n M e hb hmb hbd => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The lists $L_t$
    of the last $t$ numbers ($t\le m$): $L_0=()$, $L_{t+1}=(X,L_t)$, $L_m$ is the whole list.
    The sums $\mathrm{usum}_b(L_t)$ and the numbers are
    $(n,\mathrm{usumListSize}(n,M_1),e+11)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain Xs
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hmM : Xs.length ≤ M₁ := by omega
    have hbd₁ : ∀ Z ∈ Xs, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ => (hbd Z hZ).mono_bdd
    have hS : ∀ t, BitSeq.Bounded (usumB b (Ys t)) n (usumListSize n M₁) (e + 11) := fun t =>
      usumList_bounded (fun Z hZ => hbd₁ Z (hsub t Z hZ)) ((hlen t).2.trans hmM) (by omega)
    /-- The invariant at $t\le m$ is
    $\mathrm{Inv}_t=(\mathrm{usum}_b(L_t)_i\Rightarrow)_{i<n}$ ($n$ sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (usumZeroLaw b Xs n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t => BitSeq.zeroSeqs (usumB b (Ys t)) 0 n
    have hline : ∀ t k, t ≤ k → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
        (BitSeq.zeroSeqs (usumB b (Ys t)) 0 n) := fun t k htk =>
      (DerivesEach.zeroSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩)
        (fun i _ hi => hS t i hi)).mono_depth
    /-- The hypotheses of the law for a number $X$ of the list: $X_i\Rightarrow$, $i<n$. -/
    have hXz : ∀ k, ∀ Xt ∈ Xs, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) (M₁ + 1)
        (BitSeq.zeroSeqs Xt 0 n) := fun k Xt hXt =>
      (DerivesEach.zeroSeqs_of_hyps (fun S hS' => Or.inl (List.mem_flatMap.2 ⟨Xt, hXt, hS'⟩))
        (fun i _ hi => hbd₁ Xt hXt i (by omega))).mono_depth
    /-- Base ($L_0=()$): the empty sum is zero. -/
    have h0 : DerivesEach H (e + 40) _ (Inv 0) :=
      (((hNil V b n).apply_nil rfl).mono_depth (d' := e + 40)).of_eq
        (congrArg (fun L => BitSeq.zeroSeqs (usumB b L) 0 n) hY0.symm)
    /-- Step ($t<m$, $L_{t+1}=(X,L_t)$): the recurrence, the zero law of addition with the
    hypotheses $X\equiv_n\underline0$ of the law, and the lines of $\mathrm{Inv}_t$:
    $\mathrm{usum}_b(X,L_t)\equiv\mathrm{usum}_b(L_t)+X\equiv\mathrm{usum}_b(L_t)
    \equiv\underline0$. -/
    have hstep' : ∀ t, ∀ Xt ∈ Xs, t < Xs.length →
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
          (BitSeq.zeroSeqs (usumB b (Xt :: Ys t)) 0 n) :=
      fun t Xt hXt ht =>
      (((hUc _ b Xt (Ys t) n M₁ e hb (by have := (hlen t).1; omega)
          (by have := (hlen t).2; omega)
          (List.forall_mem_cons.2 ⟨hbd₁ Xt hXt, fun Z hZ => hbd₁ Z (hsub t Z hZ)⟩)).mono_depth
          (d' := e + 40)).eqSeqs_trans
        ((hZe (usumB b (Ys t)) Xt n (usumListSize n M₁) (e + 11) (hS t)
          (usumList_entry_bounded (hbd₁ Xt hXt))).apply (r := n) (by omega)
          (length_uaddZeroLaw_hyps _ _ le_rfl) (hXz t Xt hXt)).left).zeroSeqs_of_eqSeqs_zeroSeqs
        (hline t t le_rfl)
    have hstep : ∀ t < Xs.length,
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _ (Inv (t + 1)) := fun t ht => by
      obtain ⟨Xt, hXt, heq⟩ := hYs t ht
      exact (hstep' t Xt hXt ht).of_eq (by
        change _ = BitSeq.zeroSeqs (usumB b (Ys (t + 1))) 0 n
        rw [heq])
    /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $n$ sequents per invariant;
    the conclusion is the last invariant. -/
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 40) _
        (BitSeq.zeroSeqs (usumB b Xs) 0 n) :=
      (hline Xs.length Xs.length le_rfl).of_eq (by rw [hYm])
    have fin := DerivesEach.of_invariant Inv Xs.length (ℓ := n)
      (fun t _ => (BitSeq.length_zeroSeqs _ _ _).le) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hmM) _) _)
    exact fin'
  case hf => poly_bdd

-- GENERAL:
-- HINT: [B] same shape as `carrySize_mono_left` of `TC0SubExp/ArithImpl/SumLawsUnsigned.lean`:
-- HINT: `theorem carrySize_mono_left {n n' : ℕ} (h : n ≤ n') (M : ℕ) :
-- HINT:     carrySize n M ≤ carrySize n' M := by
-- HINT:   unfold carrySize
-- HINT:   exact Nat.add_le_add_right (Nat.mul_le_mul h (Nat.mul_le_mul_right _ h)) 1`.
-- HINT: Here the definition is `uaddSize n M = M + 12 * (M + 1) * n ^ 2` (`unfold uaddSize`): the
-- HINT: first summand is unchanged, the second factor of the product grows by
-- HINT: `Nat.pow_le_pow_left : n ≤ m → ∀ (i : ℕ), n ^ i ≤ m ^ i`; combine with
-- HINT: `Nat.add_le_add_left : n ≤ m → ∀ (k : ℕ), k + n ≤ k + m` and
-- HINT: `Nat.mul_le_mul_left : ∀ {n m : ℕ} (k : ℕ), n ≤ m → k * n ≤ k * m`.
@[blueprint "aux:arithimpl-mull-uaddsize-mono"
  (statement := /-- $\mathrm{uaddSize}(n,M)\le\mathrm{uaddSize}(n',M)$ for $n\le n'$. -/)]
theorem usumAdd_uaddSize_mono {n n' : ℕ} (h : n ≤ n') (M : ℕ) :
    uaddSize n M ≤ uaddSize n' M := by
  unfold uaddSize
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (12 * (M + 1)) (Nat.pow_le_pow_left h 2)) M

-- PROOF (an unrolled induction over the pairs, as for the congruence). `Qs t` the list of the
-- last `t` pairs of `List.zip Xs Ys`; `Zs t`, `Xs t`, `Ys t` the lists of the sums `uadd X Y`,
-- of the first and of the second components of the pairs of `Qs t`,
--   `Inv t := BitSeq.eqSeqs (usumB b (Zs t)) (uadd (usumB b (Xs t)) (usumB b (Ys t))) n`.
-- Base: `usumB b [] ≡ₙ uadd (usumB b []) (usumB b [])`: `usumNilLaw_derivable` and
-- `uaddZeroLaw_derivable`.
-- Step, with `S := usumB b (Xs t)`, `T := usumB b (Ys t)`:
--   `usumB b (uadd X Y :: Zs t) ≡ uadd (usumB b (Zs t)) (uadd X Y)`   `usumConsLaw_derivable`
--   `                 ≡ uadd (uadd S T) (uadd X Y)`             `uaddCongr_derivesEach`, `Inv t`
--   `                 ≡ uadd (uadd S X) (uadd T Y)`             `uaddInterchangeLaw_derivable`
--   `                 ≡ uadd (usumB b (X :: Xs t)) (usumB b (Y :: Ys t))`
--                         `uaddCongr_derivesEach`, `usumConsLaw_derivable` reversed, twice.
-- Depth: the recurrence at entries of depth `e + 7` (`e + 45`); the interchange at operands of
-- depth `e + 11` (`e + 43`); the congruences at operands of depth `e + 18` (`e + 33`).
@[blueprint "lem:arith-mul-usumadd-derivable"
  (statement := /-- \emph{Linearity of the unsigned iterated sum in PTK:} for $b\ge1$ and two
    lists of the same length $m\le2^b$ of $(n+2b,M,e)$-bounded bit sequences,
    $\vdash\mathrm{usum}_b(X^{(t)}+Y^{(t)})_t\equiv_n\mathrm{usum}_b(\vec X)+
    \mathrm{usum}_b(\vec Y)$ is derivable with depth $e+48$ and size
    $c\,((n+m+2^b+1)(M+1))^c$. -/)]
theorem usumAddLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b : ℕ) (Xs Ys : List (BitSeq V))
    (n M e : ℕ), 1 ≤ b → Xs.length = Ys.length → Xs.length ≤ 2 ^ b →
      (∀ Y ∈ Xs ++ Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
      (usumAddLaw b Xs Ys n).Derivable (e + 48)
        (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumList_cons_derivesEach.{u}
  obtain ⟨c₂, hG⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨c₃, hIc⟩ := uaddInterchangeLaw_derivable.{u}
  obtain ⟨c₄, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨c₅, hZe⟩ := uaddZeroLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b Xs Ys n M e hb hXY hmb hbd =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The sums $X+Y$
    of the entries are $(n+2b,M_2,e+7)$-bounded with
    $M_2=M_1+\mathrm{uaddSize}(n+2M_1,M_1)$. The lists $Q_t$ of the last $t$ pairs
    $(X^{(s)},Y^{(s)})$; $\vec X_t$, $\vec Y_t$, $\vec Z_t$ the lists of the first components,
    of the second components and of the sums $X+Y$ of the pairs of $Q_t$. With
    $K=\mathrm{usumListSize}(n,M_2)$: the sums $\mathrm{usum}_b(\vec X_t)$,
    $\mathrm{usum}_b(\vec Y_t)$ and the numbers are $(n,K,e+11)$-bounded, and
    $\mathrm{usum}_b(\vec Z_t)$ and the sums of two of the former are
    $(n,\mathrm{uaddSize}(n,K),e+18)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = M₁ + uaddSize (n + 2 * M₁) M₁ := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = usumListSize n M₂ := ⟨_, rfl⟩
    have hlenP : (List.zip Xs Ys).length = Xs.length := by
      rw [List.length_zip, ← hXY, Nat.min_self]
    obtain ⟨Qs, hQ0, hQm, hQs, hsub, hlen⟩ := exists_suffix_chain (List.zip Xs Ys)
    rw [hlenP] at hQm hQs hlen
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hbM : b ≤ M₁ := by
      have := (Nat.lt_two_pow_self (n := b)).le
      omega
    have hmM : Xs.length ≤ M₂ := by omega
    have hp1 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.1 (n + 2 * b) M₁ e := fun p hp =>
      (hbd p.1 (List.mem_append_left _ (List.of_mem_zip (a := p.1) (b := p.2) hp).1)).mono_bdd
    have hp2 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.2 (n + 2 * b) M₁ e := fun p hp =>
      (hbd p.2 (List.mem_append_right _ (List.of_mem_zip (a := p.1) (b := p.2) hp).2)).mono_bdd
    have hp3 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded (uadd p.1 p.2) (n + 2 * b) M₂ (e + 7) :=
      fun p hp => (bounded_uadd_common (hp1 p hp) (hp2 p hp)).mono le_rfl
        ((usumAdd_uaddSize_mono (n := n + 2 * b) (n' := n + 2 * M₁) (by omega) M₁).trans
          (by omega)) le_rfl
    have hfst : ∀ t, ∀ Z ∈ (Qs t).map Prod.fst, BitSeq.Bounded Z (n + 2 * b) M₂ e :=
      fun t Z hZ => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
        exact (hp1 p (hsub t p hp)).mono_bdd
    have hsnd : ∀ t, ∀ Z ∈ (Qs t).map Prod.snd, BitSeq.Bounded Z (n + 2 * b) M₂ e :=
      fun t Z hZ => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
        exact (hp2 p (hsub t p hp)).mono_bdd
    have hadd : ∀ t, ∀ Z ∈ (Qs t).map (fun p => uadd p.1 p.2),
        BitSeq.Bounded Z (n + 2 * b) M₂ (e + 7) := fun t Z hZ => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hZ
      exact hp3 p (hsub t p hp)
    have hS : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map Prod.fst)) n K (e + 11) := fun t =>
      hK ▸ usumList_bounded (hfst t) (by rw [List.length_map]; exact (hlen t).2.trans hmM)
        (by omega)
    have hT : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map Prod.snd)) n K (e + 11) := fun t =>
      hK ▸ usumList_bounded (hsnd t) (by rw [List.length_map]; exact (hlen t).2.trans hmM)
        (by omega)
    have hZ : ∀ t, BitSeq.Bounded (usumB b ((Qs t).map fun p => uadd p.1 p.2)) n
        (uaddSize n K) (e + 18) := fun t =>
      (hK ▸ usumList_bounded (hadd t) (by rw [List.length_map]; exact (hlen t).2.trans hmM)
        (by omega) : BitSeq.Bounded _ n K (e + 7 + 11)).mono le_rfl (Nat.le_add_right _ _)
        (by omega)
    have hST : ∀ t, BitSeq.Bounded (uadd (usumB b ((Qs t).map Prod.fst))
        (usumB b ((Qs t).map Prod.snd))) n (uaddSize n K) (e + 18) := fun t =>
      bounded_uadd_common (hS t) (hT t)
    have hX1 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.1 n K (e + 11) := fun p hp =>
      hK ▸ usumList_entry_bounded (hp1 p hp).mono_bdd
    have hX2 : ∀ p ∈ List.zip Xs Ys, BitSeq.Bounded p.2 n K (e + 11) := fun p hp =>
      hK ▸ usumList_entry_bounded (hp2 p hp).mono_bdd
    have hS1 : ∀ t, ∀ p ∈ List.zip Xs Ys, t < Xs.length →
        BitSeq.Bounded (usumB b (p.1 :: (Qs t).map Prod.fst)) n K (e + 11) := fun t p hp ht =>
      hK ▸ usumList_bounded (List.forall_mem_cons.2 ⟨(hp1 p hp).mono_bdd, hfst t⟩)
        (by rw [List.length_cons, List.length_map]; have := (hlen t).1; omega) (by omega)
    have hT1 : ∀ t, ∀ p ∈ List.zip Xs Ys, t < Xs.length →
        BitSeq.Bounded (usumB b (p.2 :: (Qs t).map Prod.snd)) n K (e + 11) := fun t p hp ht =>
      hK ▸ usumList_bounded (List.forall_mem_cons.2 ⟨(hp2 p hp).mono_bdd, hsnd t⟩)
        (by rw [List.length_cons, List.length_map]; have := (hlen t).1; omega) (by omega)
    /-- The invariant at $t\le m$ is $\mathrm{Inv}_t=(\mathrm{usum}_b(\vec Z_t)\equiv_n
    \mathrm{usum}_b(\vec X_t)+\mathrm{usum}_b(\vec Y_t))$ ($2n$ sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (usumAddLaw b Xs Ys n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.eqSeqs (usumB b ((Qs t).map fun p => uadd p.1 p.2))
        (uadd (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd))) n
    have hline : ∀ t k, t ≤ k → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 48) _
        (BitSeq.eqSeqs (usumB b ((Qs t).map fun p => uadd p.1 p.2))
          (uadd (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd))) n) :=
      fun t k htk =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨t, htk, hS⟩) (hZ t) (hST t)).mono_depth
    /-- Base: with $N=\mathrm{usum}_b()$, which is zero, the zero law of addition gives
    $N+N\equiv_nN$. -/
    have hN : BitSeq.Bounded (usumB b ([] : List (BitSeq V))) n K (e + 11) :=
      hK ▸ usumList_bounded (fun Z hZ => absurd hZ List.not_mem_nil) (Nat.zero_le _) (by omega)
    have hNz : DerivesEach H (e + 48) _ (BitSeq.zeroSeqs (usumB b ([] : List (BitSeq V))) 0 n) :=
      ((hNil V b n).apply_nil rfl).mono_depth
    have h0 : DerivesEach H (e + 48) _ (Inv 0) :=
      (((hZe (usumB b ([] : List (BitSeq V))) (usumB b ([] : List (BitSeq V))) n K (e + 11) hN
        hN).apply (r := n) (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl) hNz).left.eqSeqs_symm
        ).of_eq (by
        change _ = BitSeq.eqSeqs (usumB b ((Qs 0).map fun p => uadd p.1 p.2))
          (uadd (usumB b ((Qs 0).map Prod.fst)) (usumB b ((Qs 0).map Prod.snd))) n
        simp only [hQ0, List.map_nil])
    /-- Step ($t<m$, $Q_{t+1}=((X,Y),Q_t)$), with $S=\mathrm{usum}_b(\vec X_t)$,
    $T=\mathrm{usum}_b(\vec Y_t)$: the recurrence for $(X+Y,\vec Z_t)$, the congruence of
    addition with the lines of $\mathrm{Inv}_t$, the interchange law, and the congruence of
    addition with the recurrences for $(X,\vec X_t)$ and $(Y,\vec Y_t)$, reversed:
    $\mathrm{usum}_b(X+Y,\vec Z_t)\equiv\mathrm{usum}_b(\vec Z_t)+(X+Y)\equiv(S+T)+(X+Y)
    \equiv(S+X)+(T+Y)\equiv\mathrm{usum}_b(X,\vec X_t)+\mathrm{usum}_b(Y,\vec Y_t)$. -/
    have hstep' : ∀ t, ∀ p ∈ List.zip Xs Ys, t < Xs.length →
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 48) _
          (BitSeq.eqSeqs (usumB b (uadd p.1 p.2 :: (Qs t).map fun p => uadd p.1 p.2))
            (uadd (usumB b (p.1 :: (Qs t).map Prod.fst))
              (usumB b (p.2 :: (Qs t).map Prod.snd))) n) :=
      fun t p hp ht =>
      ((((hUc _ b (uadd p.1 p.2) ((Qs t).map fun p => uadd p.1 p.2) n M₂ (e + 7) hb
          (by rw [List.length_map]; have := (hlen t).1; omega)
          (by rw [List.length_map]; have := (hlen t).2; omega)
          (List.forall_mem_cons.2 ⟨hp3 p hp, hadd t⟩)).mono_depth (d' := e + 48)).eqSeqs_trans
        (hG _ (usumB b ((Qs t).map fun p => uadd p.1 p.2))
          (uadd (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)))
          (uadd p.1 p.2) (uadd p.1 p.2) n (uaddSize n K) (e + 18) (e + 48) _ _ (hZ t) (hST t)
          (bounded_uadd_common (hX1 p hp) (hX2 p hp)) (bounded_uadd_common (hX1 p hp) (hX2 p hp))
          (by omega) (hline t t le_rfl)
          (DerivesEach.eqSeqs_refl (bounded_uadd_common (hX1 p hp) (hX2 p hp))).mono_depth
          )).eqSeqs_trans
        ((hIc (usumB b ((Qs t).map Prod.fst)) (usumB b ((Qs t).map Prod.snd)) p.1 p.2 n K
          (e + 11) (hS t) (hT t) (hX1 p hp) (hX2 p hp)).apply_nil rfl).mono_depth).eqSeqs_trans
        (hG _ (uadd (usumB b ((Qs t).map Prod.fst)) p.1) (usumB b (p.1 :: (Qs t).map Prod.fst))
          (uadd (usumB b ((Qs t).map Prod.snd)) p.2) (usumB b (p.2 :: (Qs t).map Prod.snd)) n
          (uaddSize n K) (e + 11 + 7) (e + 48) _ _ (bounded_uadd_common (hS t) (hX1 p hp))
          (hS1 t p hp ht).lift_uadd (bounded_uadd_common (hT t) (hX2 p hp))
          (hT1 t p hp ht).lift_uadd (by omega)
          ((hUc _ b p.1 ((Qs t).map Prod.fst) n M₂ e hb
            (by rw [List.length_map]; have := (hlen t).1; omega)
            (by rw [List.length_map]; have := (hlen t).2; omega)
            (List.forall_mem_cons.2 ⟨(hp1 p hp).mono_bdd, hfst t⟩)).mono_depth
            (d' := e + 48)).eqSeqs_symm
          ((hUc _ b p.2 ((Qs t).map Prod.snd) n M₂ e hb
            (by rw [List.length_map]; have := (hlen t).1; omega)
            (by rw [List.length_map]; have := (hlen t).2; omega)
            (List.forall_mem_cons.2 ⟨(hp2 p hp).mono_bdd, hsnd t⟩)).mono_depth
            (d' := e + 48)).eqSeqs_symm)
    have hstep : ∀ t < Xs.length,
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 48) _ (Inv (t + 1)) := fun t ht => by
      obtain ⟨p, hp, heq⟩ := hQs t ht
      exact (hstep' t p hp ht).of_eq (by
        change _ = BitSeq.eqSeqs (usumB b ((Qs (t + 1)).map fun p => uadd p.1 p.2))
          (uadd (usumB b ((Qs (t + 1)).map Prod.fst)) (usumB b ((Qs (t + 1)).map Prod.snd))) n
        simp only [heq, List.map_cons])
    /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $2n$ sequents per invariant;
    the conclusion is the last invariant ($\vec Z_m$ is the list of the entrywise sums). -/
    have hzw : (List.zip Xs Ys).map (fun p => uadd p.1 p.2) = List.zipWith uadd Xs Ys :=
      List.map_uncurry_zip_eq_zipWith (f := uadd) (l := Xs) (l' := Ys)
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 48) _
        (BitSeq.eqSeqs (usumB b (List.zipWith uadd Xs Ys)) (uadd (usumB b Xs) (usumB b Ys)) n) :=
      (hline Xs.length Xs.length le_rfl).of_eq (by
        rw [hQm, hzw, List.map_fst_zip hXY.le, List.map_snd_zip hXY.ge])
    have fin := DerivesEach.of_invariant Inv Xs.length (ℓ := 2 * n)
      (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by omega : Xs.length ≤ M₁)) _) _)
    subst hK hM₂
    exact fin'
  case hf => poly_bdd

/-! ### Interchange of two summations -/

section Swap

variable {V : Type u}

@[blueprint "aux:arithimpl-mull-usumlistsize-mono"
  (statement := /-- $\mathrm{usumListSize}(n,M)\le\mathrm{usumListSize}(n',M)$ for
    $n\le n'$. -/)]
theorem usumListSize_mono_left {n n' : ℕ} (h : n ≤ n') (M : ℕ) :
    usumListSize n M ≤ usumListSize n' M := by
  unfold usumListSize
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) _

/-! #### (ii) The numbers of hypotheses of the list laws -/

@[blueprint "aux:arithimpl-mull-usumzero-hyps-length"
  (statement := /-- The law "a sum of zeros is zero" for a list of $m$ numbers at the horizon
    $n$ has at most $m\,n$ hypothesis sequents. -/)]
theorem usumZeroLaw_hyps_length_le (b : ℕ) (Xs : List (BitSeq V)) (n : ℕ) :
    (usumZeroLaw b Xs n).hyps.length ≤ Xs.length * n := by
  change (Xs.flatMap fun X => BitSeq.zeroSeqs X 0 n).length ≤ Xs.length * n
  induction Xs with
  | nil => simp
  | cons X Xs ih =>
    rw [List.flatMap_cons, List.length_append, BitSeq.length_zeroSeqs, List.length_cons,
      Nat.succ_mul]
    omega

-- HINT: [A] same shape as `usumZeroLaw_hyps_length_le` directly above (`change` to the list of
-- HINT: the hypotheses, induction on the list, `rw` with `List.flatMap_cons`,
-- HINT: `List.length_append`, the length of one block, `List.length_cons`, `Nat.succ_mul`, then
-- HINT: `omega`). The hypotheses are `(List.zip Xs Ys).flatMap fun p => BitSeq.eqSeqs p.1 p.2 n`.
-- HINT: What differs: there are two lists, so do the induction on `Xs` with `Ys` generalized
-- HINT: (`induction Xs generalizing Ys`) and split `Ys` in the step (`cases Ys`): for `Ys = []`
-- HINT: the zip is empty (`List.zip_nil_right : l.zip [] = []`), for `Y :: Ys` use
-- HINT: `List.zip_cons_cons : (a :: as).zip (b :: bs) = (a, b) :: as.zip bs`. One block has
-- HINT: `BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) : (BitSeq.eqSeqs X Y n).length = 2 * n`
-- HINT: sequents. Count: `min Xs.length Ys.length` blocks of `2 * n` sequents.
@[blueprint "aux:arithimpl-mull-usumcongr-hyps-length"
  (statement := /-- The congruence law of the iterated sum for two lists, the first of $m$
    numbers, at the horizon $n$ has at most $m\cdot2n$ hypothesis sequents. -/)]
theorem usumCongrLaw_hyps_length_le (b : ℕ) (Xs Ys : List (BitSeq V)) (n : ℕ) :
    (usumCongrLaw b Xs Ys n).hyps.length ≤ Xs.length * (2 * n) := by
  change ((List.zip Xs Ys).flatMap fun p => BitSeq.eqSeqs p.1 p.2 n).length ≤ Xs.length * (2 * n)
  induction Xs generalizing Ys with
  | nil => simp
  | cons X Xs ih =>
    cases Ys with
    | nil => simp
    | cons Y Ys =>
      rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, BitSeq.length_eqSeqs,
        List.length_cons]
      have := ih Ys
      nlinarith

-- HINT: [A] same shape as `usumZeroLaw_hyps_length_le` above (`change` to the list of the
-- HINT: hypotheses, induction on the list, `rw` with `List.flatMap_cons`, `List.length_append`,
-- HINT: `BitSeq.length_zeroSeqs`, `List.length_cons`, `Nat.succ_mul`, then `omega`). The
-- HINT: hypotheses are `Xs.flatMap fun X => BitSeq.zeroSeqs X B n` (unfold `usumHighLaw`). What
-- HINT: differs: the blocks start at `B` instead of `0`, so one block has
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`,
-- HINT: that is `n - B ≤ n`, sequents (`omega` knows `n - B ≤ n`).
@[blueprint "aux:arithimpl-mull-usumhigh-hyps-length"
  (statement := /-- The magnitude bound of the iterated sum for a list of $m$ numbers at the
    horizon $n$ has at most $m\,n$ hypothesis sequents. -/)]
theorem usumHighLaw_hyps_length_le (b : ℕ) (Xs : List (BitSeq V)) (B n : ℕ) :
    (usumHighLaw b Xs B n).hyps.length ≤ Xs.length * n := by
  change (Xs.flatMap fun X => BitSeq.zeroSeqs X B n).length ≤ Xs.length * n
  induction Xs with
  | nil => simp
  | cons X Xs ih =>
    rw [List.flatMap_cons, List.length_append, BitSeq.length_zeroSeqs, List.length_cons,
      Nat.succ_mul]
    omega

/-! #### Lists in reverse order: entrywise sums and pairs -/

-- HINT: [C] an equality of lists by induction on `r`. `BitSeq.revList` is the list in reverse
-- HINT: order, with `BitSeq.revList_zero (F : ℕ → BitSeq V) : BitSeq.revList 0 F = []` (by `rfl`)
-- HINT: and `BitSeq.revList_succ (n : ℕ) (F : ℕ → BitSeq V) :
-- HINT:   BitSeq.revList (n + 1) F = F n :: BitSeq.revList n F`.
-- HINT: Step: rewrite the three lists with `BitSeq.revList_succ`, then
-- HINT: `List.zipWith_cons_cons :
-- HINT:   List.zipWith f (a :: as) (b :: bs) = f a b :: List.zipWith f as bs`
-- HINT: and the induction hypothesis. Base: `List.zipWith_nil_left : List.zipWith f [] l = []`
-- HINT: (or `simp`/`rfl` after `BitSeq.revList_zero`).
@[blueprint "aux:arithimpl-mull-zipwith-revlist"
  (statement := /-- The list of the entrywise sums of the reversed lists $(F_{r-1},\dots,F_0)$
    and $(G_{r-1},\dots,G_0)$ is the reversed list $(F_{r-1}+G_{r-1},\dots,F_0+G_0)$. -/)]
theorem usumSwap_zipWith_revList (r : ℕ) (F G : ℕ → BitSeq V) :
    List.zipWith uadd (BitSeq.revList r F) (BitSeq.revList r G) =
      BitSeq.revList r fun j => uadd (F j) (G j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [BitSeq.revList_succ, BitSeq.revList_succ, BitSeq.revList_succ, List.zipWith_cons_cons, ih]

-- HINT: [C] a fact about lists by induction on `r` (generalize nothing: `p` is fixed).
-- HINT: `BitSeq.revList_zero (F : ℕ → BitSeq V) : BitSeq.revList 0 F = []` and
-- HINT: `BitSeq.revList_succ (n : ℕ) (F : ℕ → BitSeq V) :
-- HINT:   BitSeq.revList (n + 1) F = F n :: BitSeq.revList n F`.
-- HINT: Base: the zip of two empty lists is empty, so `h` is impossible (`simp at h`). Step:
-- HINT: rewrite `h` with `BitSeq.revList_succ` (twice) and
-- HINT: `List.zip_cons_cons : (a :: as).zip (b :: bs) = (a, b) :: as.zip bs`, then
-- HINT: `List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l`: either `p = (F r, G r)` (take `j := r`) or
-- HINT: the induction hypothesis gives `j < r` (then `j < r + 1` by `Nat.lt_succ_of_lt`).
@[blueprint "aux:arithimpl-mull-mem-zip-revlist"
  (statement := /-- Every pair of the zip of the reversed lists $(F_{r-1},\dots,F_0)$ and
    $(G_{r-1},\dots,G_0)$ is a pair $(F_j,G_j)$ with $j<r$. -/)]
theorem usumSwap_mem_zip_revList {r : ℕ} {F G : ℕ → BitSeq V} {p : BitSeq V × BitSeq V}
    (h : p ∈ List.zip (BitSeq.revList r F) (BitSeq.revList r G)) :
    ∃ j < r, p = (F j, G j) := by
  induction r with
  | zero => simp at h
  | succ r ih =>
    rw [BitSeq.revList_succ, BitSeq.revList_succ, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨r, Nat.lt_succ_self r, h⟩
    · obtain ⟨j, hj, hp⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩

end Swap

-- PROOF (an unrolled induction over the columns). Notation: `row j q` the list of the first `q`
-- entries of the row `j` (in reverse order, `BitSeq.revList q fun k => A j k`;
-- `row j (q+1) = A j q :: row j q` by `BitSeq.revList_succ`), `col k` the column `k`,
-- `R q := BitSeq.revList r fun j => usumB b' (row j q)` (the row sums of the first `q` columns),
-- `R⁺ q := BitSeq.revList r fun j => uadd (usumB b' (row j q)) (A j q)`,
-- `C q := BitSeq.revList q fun k => usumB b (col k)` (the first `q` column sums).
--   `Inv q := BitSeq.eqSeqs (usumB b (R q)) (usumB b' (C q)) n`,  `q ≤ s`  (`2 n` sequents).
-- Base (`q = 0`): the entries of `R 0` are `usumB b' []`, which are `≡ 0`
-- (`usumNilLaw_derivable`), so `usumB b (R 0) ≡ₙ 0` (`usumZeroLaw_derivable`); `C 0 = []` and
-- `usumB b' [] ≡ₙ 0`; two false formulas are equivalent.
-- Step (`q < s`):
--   `usumB b (R (q+1)) ≡ usumB b (R⁺ q)`
--          `usumCongrLaw_derivable` (entries of depth `≤ e + 18`); its hypotheses are the
--          recurrences `usumConsLaw_derivable b'` of the `r` rows (`usumSwap_mem_zip_revList`,
--          `Law.Derivable.apply` with at most `r · 2 n` hypotheses)
--   `  ≡ uadd (usumB b (R q)) (usumB b (col q))`
--          `usumAddLaw_derivable` (`List.zipWith uadd (R q) (col q) = R⁺ q`:
--          `usumSwap_zipWith_revList`)
--   `  ≡ uadd (usumB b' (C q)) (usumB b (col q))`      `uaddCongr_derivesEach`, `Inv q`
--   `  ≡ usumB b' (usumB b (col q) :: C q) = usumB b' (C (q+1))`
--          `usumConsLaw_derivable b'`, reversed.
-- The capacities: `r ≤ 2^b` (the lists `R q`, `col k`), `s ≤ 2^b'` (the lists `row j q`, `C q`).
-- Boundedness: the entries of `R q`, `C q` are read up to `n + 2 b` resp. `n + 2 b'`, so the
-- matrix is read up to `n + 2 b + 2 b'`.
-- Depth: the congruence at entries of depth `e + 18` (`e + 58`); linearity at operands of
-- depth `e + 11` (`e + 59`); the recurrence at entries of depth `e + 11` (`e + 49`).
@[blueprint "lem:arith-mul-usumswap-derivable"
  (statement := /-- \emph{Interchange of two summations in PTK:} for $b,b'\ge1$, $r\le2^b$,
    $s\le2^{b'}$ and bit sequences $A_{j,k}$ ($j<r$, $k<s$) that are
    $(n+2b+2b',M,e)$-bounded,
    $\vdash\mathrm{usum}_b(\mathrm{usum}_{b'}(A_{j,k})_{k<s})_{j<r}\equiv_n
    \mathrm{usum}_{b'}(\mathrm{usum}_b(A_{j,k})_{j<r})_{k<s}$ is derivable with depth $e+62$
    and size $c\,((n+r+s+2^b+2^{b'}+1)(M+1))^c$. -/)]
theorem usumSwapLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b b' : ℕ) (A : ℕ → ℕ → BitSeq V)
    (r s n M e : ℕ), 1 ≤ b → 1 ≤ b' → r ≤ 2 ^ b → s ≤ 2 ^ b' →
      (∀ j < r, ∀ k < s, BitSeq.Bounded (A j k) (n + 2 * b + 2 * b') M e) →
      (usumSwapLaw b b' A r s n).Derivable (e + 62)
        (c * ((n + r + s + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumList_cons_derivesEach.{u}
  obtain ⟨c₂, hG⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨c₃, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨c₄, hCg⟩ := usumCongrLaw_derivable.{u}
  obtain ⟨c₅, hZr⟩ := usumZeroLaw_derivable.{u}
  obtain ⟨c₆, hAd⟩ := usumAddLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b b' A r s n M e hb hb' hr hs
    hbd => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+r+s+2^b+2^{b'})$.
    Notation: $\mathrm{row}_j(q)=(A_{j,q-1},\dots,A_{j,0})$, $\mathrm{col}_k=(A_{r-1,k},\dots,
    A_{0,k})$, $R_q=(\mathrm{usum}_{b'}(\mathrm{row}_j(q)))_{j<r}$,
    $R^+_q=(\mathrm{usum}_{b'}(\mathrm{row}_j(q))+A_{j,q})_{j<r}$,
    $C_q=(\mathrm{usum}_b(\mathrm{col}_k))_{k<q}$. The row sums (read up to $n+2b$) and the
    column sums (read up to $n+2b'$) have size $\le P=\mathrm{usumListSize}(n+2M_1,M_1)$ and
    depth $\le e+11$; the entries of $R^+_q$ have size
    $\le M_2=\mathrm{uaddSize}(n+2M_1,P)$ and depth $\le e+18$. With
    $K=\mathrm{usumListSize}(n,M_2)$ the sums $\mathrm{usum}_b(R_q)$,
    $\mathrm{usum}_{b'}(C_q)$, $\mathrm{usum}_b(\mathrm{col}_k)$ are
    $(n,K,e+22)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + r + s + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    obtain ⟨P, hP⟩ : ∃ P, P = usumListSize (n + 2 * M₁) M₁ := ⟨_, rfl⟩
    obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = uaddSize (n + 2 * M₁) P := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = usumListSize n M₂ := ⟨_, rfl⟩
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hpos' : 0 < 2 ^ b' := Nat.two_pow_pos b'
    have hbM : b ≤ M₁ := by
      have := (Nat.lt_two_pow_self (n := b)).le
      omega
    have hbM' : b' ≤ M₁ := by
      have := (Nat.lt_two_pow_self (n := b')).le
      omega
    have hM₁P : M₁ ≤ P := hP ▸ le_usumListSize _ M₁
    have hPM₂ : P ≤ M₂ := by
      rw [hM₂]
      unfold uaddSize
      exact Nat.le_add_right _ _
    have hA : ∀ j < r, ∀ k < s, BitSeq.Bounded (A j k) (n + 2 * b + 2 * b') M₁ e :=
      fun j hj k hk => (hbd j hj k hk).mono_bdd
    /-- Bounds of the row sums and of the column sums, and of the entries of the lists. -/
    have hrow : ∀ j < r, ∀ q ≤ s, BitSeq.Bounded (usumB b' (BitSeq.revList q fun k => A j k))
        (n + 2 * b) P (e + 11) := fun j hj q hq =>
      (usumList_bounded (n := n + 2 * b) (M := M₁) (fun Z hZ => by
          obtain ⟨k, hk, rfl⟩ := BitSeq.mem_revList.1 hZ
          exact hA j hj k (by omega))
        (by rw [BitSeq.length_revList]; omega) (by omega)).mono_bdd (by
          rw [hP]
          exact usumListSize_mono_left (by omega) M₁)
    have hcol : ∀ k < s, BitSeq.Bounded (usumB b (BitSeq.revList r fun j => A j k))
        (n + 2 * b') P (e + 11) := fun k hk =>
      (usumList_bounded (n := n + 2 * b') (M := M₁) (fun Z hZ => by
          obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hZ
          exact (hA j hj k hk).mono (by omega) le_rfl le_rfl)
        (by rw [BitSeq.length_revList]; omega) (by omega)).mono_bdd (by
          rw [hP]
          exact usumListSize_mono_left (by omega) M₁)
    have hRe : ∀ q ≤ s, ∀ Z ∈ BitSeq.revList r
        (fun j => usumB b' (BitSeq.revList q fun k => A j k)),
        BitSeq.Bounded Z (n + 2 * b) M₂ (e + 11) := fun q hq Z hZ => by
      obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hZ
      exact (hrow j hj q hq).mono_bdd
    have hRpe : ∀ q < s, ∀ Z ∈ BitSeq.revList r
        (fun j => uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q)),
        BitSeq.Bounded Z (n + 2 * b) M₂ (e + 11 + 7) := fun q hq Z hZ => by
      obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hZ
      exact (bounded_uadd_common (hrow j hj q hq.le)
        (((hA j hj q hq).mono (by omega) le_rfl le_rfl).mono_bdd (M' := P)
          (e' := e + 11))).mono le_rfl (by
            rw [hM₂]
            exact usumAdd_uaddSize_mono (by omega) P) le_rfl
    have hcole : ∀ k < s, ∀ Z ∈ BitSeq.revList r (fun j => A j k),
        BitSeq.Bounded Z (n + 2 * b) M₂ (e + 11) := fun k hk Z hZ => by
      obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hZ
      exact ((hA j hj k hk).mono (by omega) le_rfl le_rfl).mono_bdd
    have hCe : ∀ q ≤ s, ∀ Z ∈ BitSeq.revList q
        (fun k => usumB b (BitSeq.revList r fun j => A j k)),
        BitSeq.Bounded Z (n + 2 * b') M₂ (e + 11) := fun q hq Z hZ => by
      obtain ⟨k, hk, rfl⟩ := BitSeq.mem_revList.1 hZ
      exact (hcol k (by omega)).mono_bdd
    have hSR : ∀ q ≤ s, BitSeq.Bounded (usumB b (BitSeq.revList r
        fun j => usumB b' (BitSeq.revList q fun k => A j k))) n K (e + 11 + 11) := fun q hq =>
      hK ▸ usumList_bounded (hRe q hq) (by rw [BitSeq.length_revList]; omega) (by omega)
    have hSC : ∀ q ≤ s, BitSeq.Bounded (usumB b' (BitSeq.revList q
        fun k => usumB b (BitSeq.revList r fun j => A j k))) n K (e + 11 + 11) := fun q hq =>
      hK ▸ usumList_bounded (hCe q hq) (by rw [BitSeq.length_revList]; omega) (by omega)
    have hScol : ∀ k < s, BitSeq.Bounded (usumB b (BitSeq.revList r fun j => A j k)) n K
        (e + 11 + 11) := fun k hk =>
      hK ▸ usumList_bounded (hcole k hk) (by rw [BitSeq.length_revList]; omega) (by omega)
    /-- The invariant at $q\le s$ is
    $\mathrm{Inv}_q=(\mathrm{usum}_b(R_q)\equiv_n\mathrm{usum}_{b'}(C_q))$ ($2n$ sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (usumSwapLaw b b' A r s n).hyps}
    let Inv : ℕ → List (Sequent V) := fun q =>
      BitSeq.eqSeqs
        (usumB b (BitSeq.revList r fun j => usumB b' (BitSeq.revList q fun k => A j k)))
        (usumB b' (BitSeq.revList q fun k => usumB b (BitSeq.revList r fun j => A j k))) n
    have hline : ∀ q k, q ≤ k → q ≤ s → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 62) _
        (BitSeq.eqSeqs
          (usumB b (BitSeq.revList r fun j => usumB b' (BitSeq.revList q fun k => A j k)))
          (usumB b' (BitSeq.revList q fun k => usumB b (BitSeq.revList r fun j => A j k))) n) :=
      fun q k hqk hq =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨q, hqk, hS⟩) (hSR q hq)
        (hSC q hq)).mono_depth
    /-- Base ($q=0$): the entries of $R_0$ are empty sums, which are zero, so
    $\mathrm{usum}_b(R_0)$ is zero by the zero law; $C_0$ is empty and its sum is zero; two
    false formulas are equivalent. -/
    have hNz' : DerivesEach H (e + 62) _
        (BitSeq.zeroSeqs (usumB b' ([] : List (BitSeq V))) 0 n) :=
      ((hNil V b' n).apply_nil rfl).mono_depth
    have hR0 : DerivesEach H (e + 62) _ (BitSeq.zeroSeqs (usumB b (BitSeq.revList r
        fun j => usumB b' (BitSeq.revList 0 fun k => A j k))) 0 n) :=
      ((hZr b (BitSeq.revList r fun j => usumB b' (BitSeq.revList 0 fun k => A j k)) n M₂
        (e + 11) hb (by rw [BitSeq.length_revList]; exact hr) (hRe 0 (Nat.zero_le s))).of_le
        (d' := e + 62) (by omega)
        (polyBound_mono (n' := M₁) (by rw [BitSeq.length_revList]; omega) le_rfl)).apply
        (r := M₁ * n) le_rfl
        ((usumZeroLaw_hyps_length_le b _ n).trans
          (Nat.mul_le_mul_right n (by rw [BitSeq.length_revList]; omega)))
        (fun S hS => by
          obtain ⟨X, hX, hS'⟩ := List.mem_flatMap.1 hS
          obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 hX
          exact hNz' S hS')
    have h0 : DerivesEach H (e + 62) _ (Inv 0) :=
      DerivesEach.eqSeqs fun i hi => DerivesEach.iffSeqs_of_false (M := K)
        (hR0.zeroSeqs_bit (Nat.zero_le i) hi) (hNz'.zeroSeqs_bit (Nat.zero_le i) hi)
        (bdd_mono (hSR 0 (Nat.zero_le s) i hi)) (bdd_mono (hSC 0 (Nat.zero_le s) i hi))
    /-- Step ($q<s$), first equivalence: $\mathrm{usum}_b(R_{q+1})\equiv\mathrm{usum}_b(R^+_q)$
    by the congruence law, whose hypotheses are the recurrences
    $\mathrm{usum}_{b'}(\mathrm{row}_j(q+1))\equiv_n\mathrm{usum}_{b'}(\mathrm{row}_j(q))+
    A_{j,q}$ of the $r$ rows. -/
    have hrec : ∀ q < s, ∀ k, ∀ j < r, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 62) _
        (BitSeq.eqSeqs (usumB b' (BitSeq.revList (q + 1) fun k => A j k))
          (uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q)) n) := fun q hq k j hj =>
      ((hUc _ b' (A j q) (BitSeq.revList q fun k => A j k) n M₁ e hb'
        (by rw [BitSeq.length_revList]; omega) (by rw [BitSeq.length_revList]; omega)
        (List.forall_mem_cons.2 ⟨(hA j hj q hq).mono (by omega) le_rfl le_rfl, fun Z hZ => by
          obtain ⟨k', hk', rfl⟩ := BitSeq.mem_revList.1 hZ
          exact (hA j hj k' (by omega)).mono (by omega) le_rfl le_rfl⟩)).mono_depth
        (d' := e + 62)).of_eq (by rw [BitSeq.revList_succ])
    have s1 : ∀ q < s, DerivesEach (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _
        (BitSeq.eqSeqs
          (usumB b (BitSeq.revList r
            fun j => usumB b' (BitSeq.revList (q + 1) fun k => A j k)))
          (usumB b (BitSeq.revList r
            fun j => uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q))) n) :=
      fun q hq =>
      ((hCg b (BitSeq.revList r fun j => usumB b' (BitSeq.revList (q + 1) fun k => A j k))
        (BitSeq.revList r fun j => uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q))
        n M₂ (e + 11 + 7) hb (by simp only [BitSeq.length_revList])
        (by rw [BitSeq.length_revList]; exact hr)
        (fun Z hZ => by
          rcases List.mem_append.1 hZ with hZ | hZ
          · exact (hRe (q + 1) hq Z hZ).mono_bdd
          · exact hRpe q hq Z hZ)).of_le (d' := e + 62) (by omega)
        (polyBound_mono (n' := M₁) (by rw [BitSeq.length_revList]; omega) le_rfl)).apply
        (r := M₁ * (2 * n)) le_rfl
        ((usumCongrLaw_hyps_length_le b _ _ n).trans
          (Nat.mul_le_mul_right _ (by rw [BitSeq.length_revList]; omega)))
        (fun S hS => by
          obtain ⟨p, hp, hS'⟩ := List.mem_flatMap.1 hS
          obtain ⟨j, hj, rfl⟩ := usumSwap_mem_zip_revList hp
          exact hrec q hq q j hj S hS')
    /-- Second equivalence: $\mathrm{usum}_b(R^+_q)\equiv\mathrm{usum}_b(R_q)+
    \mathrm{usum}_b(\mathrm{col}_q)$ by linearity ($R^+_q$ is the list of the entrywise sums
    of $R_q$ and $\mathrm{col}_q$). -/
    have s2 : ∀ q < s, DerivesEach (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _
        (BitSeq.eqSeqs
          (usumB b (BitSeq.revList r
            fun j => uadd (usumB b' (BitSeq.revList q fun k => A j k)) (A j q)))
          (uadd (usumB b (BitSeq.revList r
            fun j => usumB b' (BitSeq.revList q fun k => A j k)))
            (usumB b (BitSeq.revList r fun j => A j q))) n) := fun q hq =>
      (((hAd b (BitSeq.revList r fun j => usumB b' (BitSeq.revList q fun k => A j k))
        (BitSeq.revList r fun j => A j q) n M₂ (e + 11) hb
        (by simp only [BitSeq.length_revList]) (by rw [BitSeq.length_revList]; exact hr)
        (fun Z hZ => by
          rcases List.mem_append.1 hZ with hZ | hZ
          · exact hRe q hq.le Z hZ
          · exact hcole q hq Z hZ)).of_le (d' := e + 62) (by omega)
        (polyBound_mono (n' := M₁) (by rw [BitSeq.length_revList]; omega) le_rfl)).apply_nil
        rfl).of_eq (by
          change BitSeq.eqSeqs (usumB b (List.zipWith uadd _ _)) _ n = _
          rw [usumSwap_zipWith_revList])
    /-- Third and fourth equivalence: the congruence of addition with the lines of
    $\mathrm{Inv}_q$, and the recurrence for $(\mathrm{usum}_b(\mathrm{col}_q),C_q)$,
    reversed: $\mathrm{usum}_b(R_q)+\mathrm{usum}_b(\mathrm{col}_q)\equiv
    \mathrm{usum}_{b'}(C_q)+\mathrm{usum}_b(\mathrm{col}_q)\equiv\mathrm{usum}_{b'}(C_{q+1})$. -/
    have s3 : ∀ q < s, DerivesEach (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _
        (BitSeq.eqSeqs
          (uadd (usumB b (BitSeq.revList r
            fun j => usumB b' (BitSeq.revList q fun k => A j k)))
            (usumB b (BitSeq.revList r fun j => A j q)))
          (uadd (usumB b' (BitSeq.revList q
            fun k => usumB b (BitSeq.revList r fun j => A j k)))
            (usumB b (BitSeq.revList r fun j => A j q))) n) := fun q hq =>
      hG _ _ _ _ _ n K (e + 11 + 11) (e + 62) _ _ (hSR q hq.le) (hSC q hq.le) (hScol q hq)
        (hScol q hq) (by omega) (hline q q le_rfl hq.le)
        (DerivesEach.eqSeqs_refl (hScol q hq)).mono_depth
    have s4 : ∀ q < s, DerivesEach (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _
        (BitSeq.eqSeqs
          (uadd (usumB b' (BitSeq.revList q
            fun k => usumB b (BitSeq.revList r fun j => A j k)))
            (usumB b (BitSeq.revList r fun j => A j q)))
          (usumB b' (BitSeq.revList (q + 1)
            fun k => usumB b (BitSeq.revList r fun j => A j k))) n) := fun q hq =>
      (((hUc _ b' (usumB b (BitSeq.revList r fun j => A j q))
        (BitSeq.revList q fun k => usumB b (BitSeq.revList r fun j => A j k)) n M₂ (e + 11) hb'
        (by rw [BitSeq.length_revList]; omega) (by rw [BitSeq.length_revList]; omega)
        (List.forall_mem_cons.2 ⟨(hcol q hq).mono_bdd, hCe q hq.le⟩)).mono_depth
        (d' := e + 62)).eqSeqs_symm).of_eq (by rw [BitSeq.revList_succ])
    have hstep : ∀ q < s,
        DerivesEach (H ∪ {S | ∃ j ≤ q, S ∈ Inv j}) (e + 62) _ (Inv (q + 1)) := fun q hq =>
      (((s1 q hq).eqSeqs_trans (s2 q hq)).eqSeqs_trans (s3 q hq)).eqSeqs_trans (s4 q hq)
    /-- Assembly: the unrolled induction over $q=0,\dots,s$ with $2n$ sequents per invariant;
    the conclusion is the last invariant. -/
    have fin := DerivesEach.of_invariant Inv s (ℓ := 2 * n)
      (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep (hline s s le_rfl le_rfl)
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by omega : s ≤ M₁)) _) _)
    subst hK hM₂ hP
    exact fin'
  case hf => poly_bdd

/-! ### Scaling -/

section Scale

variable {V : Type u}

-- GENERAL:
@[blueprint "aux:arithimpl-mull-each-of-lt-or-le"
  (statement := /-- \emph{Two ranges of an index.} If each sequent of $L$ is derivable with size
    $s_1$ when $i<j$ and with size $s_2$ when $j\le i$, then each sequent of $L$ is derivable
    with size $s_1+s_2$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.of_lt_or_le {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ}
    {Ps : List (Sequent V)} (i j : ℕ) (h₁ : i < j → DerivesEach hyps d s₁ Ps)
    (h₂ : j ≤ i → DerivesEach hyps d s₂ Ps) : DerivesEach hyps d (s₁ + s₂) Ps := by
  rcases Nat.lt_or_ge i j with h | h
  · exact (h₁ h).mono_bounds le_rfl (Nat.le_add_right _ _)
  · exact (h₂ h).mono_bounds le_rfl (Nat.le_add_left _ _)

/-! #### (ii) Boundedness of a scaled sequence -/

-- HINT: [B] same shape as `bounded_blockMask` of `TC0SubExp/ArithImpl/SumLawsUnsigned.lean`:
-- HINT: `theorem bounded_blockMask {X : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e)
-- HINT:     (b par : ℕ) : BitSeq.Bounded (blockMask b par X) n (M + 1) (e + 1) := by
-- HINT:   intro k hk
-- HINT:   unfold blockMask
-- HINT:   split_ifs
-- HINT:   · exact bdd_mono (hX k hk)
-- HINT:   · exact ⟨by seq_arith, by seq_arith⟩`.
-- HINT: Here `scaleSeq a j Y k` is `if j ≤ k then Formula.and [a, Y (k - j)] else Formula.bot`
-- HINT: (`unfold scaleSeq`). What differs: in the first branch the formula is a conjunction of
-- HINT: two formulas, `a` (bounds `ha`) and `Y (k - j)` (bounds `hY (k - j) (by omega)`, since
-- HINT: `k - j ≤ k < n`); `Formula.and [a, y]` is `thr 2 [a, y]`, of size `a.size + y.size + 1`
-- HINT: `≤ 2 * M + 1` and depth `max a.depth y.depth + 1 ≤ e + 1`. Put the two bounds into the
-- HINT: context with `have`, then `seq_arith` (it rewrites with `size_thr`, `depth_thr`,
-- HINT: `sizeList_cons`, `depthList_cons`, … in the goal and in the hypotheses and calls `omega`)
-- HINT: proves each of the two components. The second branch is the one of the template
-- HINT: (`Formula.bot` is `thr 1 []`, of size `1` and depth `1`). Alternatively, without
-- HINT: unfolding, the two bounds are lemmas of `TC0SubExp/ArithImpl/MulSem.lean`:
-- HINT: `size_scaleSeq_le {a : Formula V} {Y : BitSeq V} {j i M : ℕ} (ha : a.size ≤ M)
-- HINT:   (hY : ∀ k ≤ i, (Y k).size ≤ M) : (scaleSeq a j Y i).size ≤ 2 * M + 1` and
-- HINT: `depth_scaleSeq_le {a : Formula V} {Y : BitSeq V} {j i e : ℕ} (ha : a.depth ≤ e)
-- HINT:   (hY : ∀ k ≤ i, (Y k).depth ≤ e) : (scaleSeq a j Y i).depth ≤ e + 1`.
@[blueprint "aux:arithimpl-mull-bounded-scaleseq"
  (statement := /-- If the formula $a$ has size $\le M$ and depth $\le e$ and $Y$ is
    $(n,M,e)$-bounded, the scaled sequence $a\cdot2^j\cdot Y$ is $(n,2M+1,e+1)$-bounded. -/)]
theorem scaleAdd_bounded_scaleSeq {a : Formula V} {Y : BitSeq V} {n M e : ℕ}
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e) (j : ℕ) :
    BitSeq.Bounded (scaleSeq a j Y) n (2 * M + 1) (e + 1) := by
  intro k hk
  unfold scaleSeq
  split_ifs with h
  · have h1 : (Formula.and [a, Y (k - j)]).size ≤ 2 * M + 1 := by
      have := size_scaleSeq_le (a := a) (Y := Y) (j := j) (i := k) (M := M) ha.1
        (fun k' hk' => (hY k' (by omega)).1)
      rwa [scaleSeq_of_le a Y h] at this
    have h2 : (Formula.and [a, Y (k - j)]).depth ≤ e + 1 := by
      have := depth_scaleSeq_le (a := a) (Y := Y) (j := j) (i := k) (e := e) ha.2
        (fun k' hk' => (hY k' (by omega)).2)
      rwa [scaleSeq_of_le a Y h] at this
    exact ⟨h1, h2⟩
  · exact ⟨by simp [Formula.bot], by simp [Formula.bot]⟩

/-! #### The invariant and the propositional steps of `scaleAddLaw` -/

/-- "The carry `c'` of the scaled operands is `a ∧ c`", as three sequents (no new
connective). -/
@[blueprint "aux:arithimpl-mull-scaleinvseqs"
  (statement := /-- For three formulas $a,c,c'$ the list of the three sequents
    $c'\Rightarrow a$, $c'\Rightarrow c$ and $a,c\Rightarrow c'$: the formula $c'$ is equivalent
    to $a\wedge c$. -/)]
def scaleAddInvSeqs (a c c' : Formula V) : List (Sequent V) :=
  [[c'] ⟹ [a], [c'] ⟹ [c], [a, c] ⟹ [c']]

/-- The invariant of `scaleAddLaw` at the position `i`: the carry into `i` of the sum of the
scaled operands is `a ∧ C (i - j)`, where `C k` is the carry into `k` of `Y + Z` (for `i ≤ j`
the formula `C 0` is `⊥`, so the carry is false). -/
@[blueprint "aux:arithimpl-mull-scaleaddinv"
  (statement := /-- The invariant of the distributivity of scaling at the position $i$: the
    three sequents that say $C_i(a2^jY,a2^jZ)\Leftrightarrow a\wedge C_{i-j}(Y,Z)$ (with
    $i-j=0$ for $i\le j$, where $C_0=\bot$). -/)]
def scaleAddInv (a : Formula V) (j : ℕ) (Y Z : BitSeq V) (i : ℕ) : List (Sequent V) :=
  scaleAddInvSeqs a (carry Y Z (i - j)) (carry (scaleSeq a j Y) (scaleSeq a j Z) i)

/-- The step of `scaleAddLaw` at a position `i ≥ j`: from the carry recurrences of the scaled
operands (bits `a ∧ y`, `a ∧ z`, carries `c'`, `u'`) and of the operands (bits `y`, `z`,
carries `c`, `u`) and the invariant `c' ⟺ a ∧ c` conclude the invariant `u' ⟺ a ∧ u`. -/
@[blueprint "aux:arithimpl-mull-scaleaddsteplaw"
  (statement := /-- The law $u'\Leftrightarrow\mathrm{maj}(a\wedge y,a\wedge z,c'),\
    u\Leftrightarrow\mathrm{maj}(y,z,c),\ (c'\Leftrightarrow a\wedge c)\vdash
    (u'\Leftrightarrow a\wedge u)$ over seven formulas, the equivalences with a conjunction
    written as three sequents. -/)]
def scaleAddStepLaw (a y z c c' u u' : Formula V) : Law V where
  hyps := Formula.iffSeqs u' (maj3 (Formula.and [a, y]) (Formula.and [a, z]) c') ++
    Formula.iffSeqs u (maj3 y z c) ++ scaleAddInvSeqs a c c'
  concl := scaleAddInvSeqs a u u'

/-- The bits of `scaleAddLaw` at a position `i ≥ j`: from the invariant `c' ⟺ a ∧ c` conclude
`a ∧ (y ⊕ z ⊕ c) ⟺ (a ∧ y) ⊕ (a ∧ z) ⊕ c'`. -/
@[blueprint "aux:arithimpl-mull-scaleaddbitlaw"
  (statement := /-- The law $(c'\Leftrightarrow a\wedge c)\vdash a\wedge(y\oplus z\oplus c)
    \Leftrightarrow(a\wedge y)\oplus(a\wedge z)\oplus c'$ over five formulas. -/)]
def scaleAddBitLaw (a y z c c' : Formula V) : Law V where
  hyps := scaleAddInvSeqs a c c'
  concl := Formula.iffSeqs (Formula.and [a, xor3 y z c])
    (xor3 (Formula.and [a, y]) (Formula.and [a, z]) c')

/-- The step of `scaleAddLaw` below the shift: both bits of the scaled operands are `⊥`, so
the next carry `u'` is false, which is the invariant `u' ⟺ a ∧ ⊥`. -/
@[blueprint "aux:arithimpl-mull-scaleaddlowsteplaw"
  (statement := /-- The law $u'\Leftrightarrow\mathrm{maj}(\bot,\bot,c')\vdash
    (u'\Leftrightarrow a\wedge\bot)$ over three formulas. -/)]
def scaleAddLowStepLaw (a c' u' : Formula V) : Law V where
  hyps := Formula.iffSeqs u' (maj3 Formula.bot Formula.bot c')
  concl := scaleAddInvSeqs a Formula.bot u'

/-- The bits of `scaleAddLaw` below the shift: from the invariant `c' ⟺ a ∧ ⊥` conclude
`⊥ ⟺ ⊥ ⊕ ⊥ ⊕ c'`. -/
@[blueprint "aux:arithimpl-mull-scaleaddlowbitlaw"
  (statement := /-- The law $(c'\Leftrightarrow a\wedge\bot)\vdash\bot\Leftrightarrow
    \bot\oplus\bot\oplus c'$ over two formulas. -/)]
def scaleAddLowBitLaw (a c' : Formula V) : Law V where
  hyps := scaleAddInvSeqs a Formula.bot c'
  concl := Formula.iffSeqs Formula.bot (xor3 Formula.bot Formula.bot c')

/-- The invariant of `scaleAddLaw` at the position `0`: both carries are the formula `⊥`. -/
@[blueprint "aux:arithimpl-mull-scaleaddbaselaw"
  (statement := /-- The law $\vdash(\bot\Leftrightarrow a\wedge\bot)$ over one formula (three
    sequents). -/)]
def scaleAddBaseLaw (a : Formula V) : Law V where
  hyps := []
  concl := scaleAddInvSeqs a Formula.bot Formula.bot

/-! #### (i) Validity of the abstract laws -/

@[blueprint "aux:arithimpl-mull-scaleaddsteplaw-valid"
  (statement := /-- The step law of the distributivity of scaling is valid over seven
    atoms. -/)]
theorem scaleAddStepLaw_valid :
    (scaleAddStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mull-scaleaddbitlaw-valid"
  (statement := /-- The bit law of the distributivity of scaling is valid over five atoms. -/)]
theorem scaleAddBitLaw_valid :
    (scaleAddBitLaw (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mull-scaleaddlowsteplaw-valid"
  (statement := /-- The step law below the shift is valid over three atoms. -/)]
theorem scaleAddLowStepLaw_valid :
    (scaleAddLowStepLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-mull-scaleaddlowbitlaw-valid"
  (statement := /-- The bit law below the shift is valid over two atoms. -/)]
theorem scaleAddLowBitLaw_valid : (scaleAddLowBitLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-mull-scaleaddbaselaw-valid"
  (statement := /-- The law of the position $0$ is valid over one atom. -/)]
theorem scaleAddBaseLaw_valid : (scaleAddBaseLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide)

/-! #### (iii) The instances are substitution instances -/

@[blueprint "aux:arithimpl-mull-scaleaddsteplaw-subst"
  (statement := /-- The step law of the distributivity of scaling at $a,y,z,c,c',u,u'$ is the
    instance of the abstract law under the substitution of these formulas for the atoms
    $0,\dots,6$. -/)]
theorem scaleAddStepLaw_subst (a y z c c' u u' : Formula V) :
    (scaleAddStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).subst ![a, y, z, c, c', u, u'] = scaleAddStepLaw a y z c c' u u' := rfl

@[blueprint "aux:arithimpl-mull-scaleaddbitlaw-subst"
  (statement := /-- The bit law of the distributivity of scaling at $a,y,z,c,c'$ is the
    instance of the abstract law. -/)]
theorem scaleAddBitLaw_subst (a y z c c' : Formula V) :
    (scaleAddBitLaw (var 0) (var 1) (var 2) (var 3) (var 4) : Law (Fin 5)).subst
      ![a, y, z, c, c'] = scaleAddBitLaw a y z c c' := rfl

@[blueprint "aux:arithimpl-mull-scaleaddlowsteplaw-subst"
  (statement := /-- The step law below the shift at $a,c',u'$ is the instance of the abstract
    law. -/)]
theorem scaleAddLowStepLaw_subst (a c' u' : Formula V) :
    (scaleAddLowStepLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![a, c', u'] =
      scaleAddLowStepLaw a c' u' := rfl

@[blueprint "aux:arithimpl-mull-scaleaddlowbitlaw-subst"
  (statement := /-- The bit law below the shift at $a,c'$ is the instance of the abstract
    law. -/)]
theorem scaleAddLowBitLaw_subst (a c' : Formula V) :
    (scaleAddLowBitLaw (var 0) (var 1) : Law (Fin 2)).subst ![a, c'] =
      scaleAddLowBitLaw a c' := rfl

@[blueprint "aux:arithimpl-mull-scaleaddbaselaw-subst"
  (statement := /-- The law of the position $0$ at $a$ is the instance of the abstract
    law. -/)]
theorem scaleAddBaseLaw_subst (a : Formula V) :
    (scaleAddBaseLaw (var 0) : Law (Fin 1)).subst ![a] = scaleAddBaseLaw a := rfl

/-! #### (ii) Sizes and depths of the substituted formulas -/

@[blueprint "aux:arithimpl-mull-scaleaddstep-atoms"
  (statement := /-- For a formula $a$ of size $\le M$ and depth $\le e$, $(n,M,e)$-bounded
    $Y,Z$ and $j\le i<n$: the seven formulas $a$, $Y_{i-j}$, $Z_{i-j}$, $C_{i-j}(Y,Z)$,
    $C_i(a2^jY,a2^jZ)$, $C_{i-j+1}(Y,Z)$, $C_{i+1}(a2^jY,a2^jZ)$ have size
    $\le M+\mathrm{carrySize}(n,M)+\mathrm{carrySize}(n,2M+1)$ and depth $\le e+4$. -/)]
theorem scaleAddStep_atoms {a : Formula V} {Y Z : BitSeq V} {n M e i j : ℕ}
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e)
    (hji : j ≤ i) (hi : i < n) :
    ∀ v, (![a, Y (i - j), Z (i - j), carry Y Z (i - j),
        carry (scaleSeq a j Y) (scaleSeq a j Z) i, carry Y Z (i - j + 1),
        carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)] v).size ≤
          M + carrySize n M + carrySize n (2 * M + 1) ∧
      (![a, Y (i - j), Z (i - j), carry Y Z (i - j),
        carry (scaleSeq a j Y) (scaleSeq a j Z) i, carry Y Z (i - j + 1),
        carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)] v).depth ≤ e + 4 := by
  have hY' := scaleAdd_bounded_scaleSeq ha hY j
  have hZ' := scaleAdd_bounded_scaleSeq ha hZ j
  have hk : i - j < n := by omega
  exact bdd_vecCons (bdd_mono ha) <| bdd_vecCons (bdd_mono (hY (i - j) hk)) <|
    bdd_vecCons (bdd_mono (hZ (i - j) hk)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hZ hk.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY' hZ' hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hZ hk)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY' hZ' hi)) bdd_vecEmpty

-- HINT: [A] same shape as `scaleAddStep_atoms` directly above (the two `have`s for the scaled
-- HINT: sequences and `have hk : i - j < n := by omega`, then one
-- HINT: `bdd_vecCons (bdd_mono h) <| …` per entry of the vector, closed by `bdd_vecEmpty`); here
-- HINT: the vector has five entries, the first five of the template: `a`, `Y (i - j)`,
-- HINT: `Z (i - j)`, the carry `carry Y Z (i - j)` and the carry of the scaled sequences into `i`.
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3`,
-- HINT: `scaleAdd_bounded_scaleSeq (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (j : ℕ) : BitSeq.Bounded (scaleSeq a j Y) n (2 * M + 1) (e + 1)`.
@[blueprint "aux:arithimpl-mull-scaleaddbit-atoms"
  (statement := /-- For a formula $a$ of size $\le M$ and depth $\le e$, $(n,M,e)$-bounded
    $Y,Z$ and $j\le i<n$: the five formulas $a$, $Y_{i-j}$, $Z_{i-j}$, $C_{i-j}(Y,Z)$,
    $C_i(a2^jY,a2^jZ)$ have size $\le M+\mathrm{carrySize}(n,M)+\mathrm{carrySize}(n,2M+1)$ and
    depth $\le e+4$. -/)]
theorem scaleAddBit_atoms {a : Formula V} {Y Z : BitSeq V} {n M e i j : ℕ}
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e)
    (hji : j ≤ i) (hi : i < n) :
    ∀ v, (![a, Y (i - j), Z (i - j), carry Y Z (i - j),
        carry (scaleSeq a j Y) (scaleSeq a j Z) i] v).size ≤
          M + carrySize n M + carrySize n (2 * M + 1) ∧
      (![a, Y (i - j), Z (i - j), carry Y Z (i - j),
        carry (scaleSeq a j Y) (scaleSeq a j Z) i] v).depth ≤ e + 4 := by
  have hY' := scaleAdd_bounded_scaleSeq ha hY j
  have hZ' := scaleAdd_bounded_scaleSeq ha hZ j
  have hk : i - j < n := by omega
  exact bdd_vecCons (bdd_mono ha) <| bdd_vecCons (bdd_mono (hY (i - j) hk)) <|
    bdd_vecCons (bdd_mono (hZ (i - j) hk)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY hZ hk.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY' hZ' hi.le)) bdd_vecEmpty

-- HINT: [A] same shape as `scaleAddStep_atoms` above (the two `have`s for the scaled sequences,
-- HINT: then one `bdd_vecCons (bdd_mono h) <| …` per entry of the vector, closed by
-- HINT: `bdd_vecEmpty`); here the vector has three entries: `a` and the carries of the scaled
-- HINT: sequences into `i` (`hi.le : i ≤ n`) and into `i + 1` (`hi : i + 1 ≤ n`). The operands
-- HINT: `Y`, `Z` themselves do not occur, and no relation between `i` and `j` is needed.
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3`,
-- HINT: `scaleAdd_bounded_scaleSeq (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (j : ℕ) : BitSeq.Bounded (scaleSeq a j Y) n (2 * M + 1) (e + 1)`.
@[blueprint "aux:arithimpl-mull-scaleaddlowstep-atoms"
  (statement := /-- For a formula $a$ of size $\le M$ and depth $\le e$, $(n,M,e)$-bounded
    $Y,Z$ and $i<n$: the three formulas $a$, $C_i(a2^jY,a2^jZ)$, $C_{i+1}(a2^jY,a2^jZ)$ have
    size $\le M+\mathrm{carrySize}(n,M)+\mathrm{carrySize}(n,2M+1)$ and depth $\le e+4$. -/)]
theorem scaleAddLowStep_atoms {a : Formula V} {Y Z : BitSeq V} {n M e i : ℕ} (j : ℕ)
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e)
    (hi : i < n) :
    ∀ v, (![a, carry (scaleSeq a j Y) (scaleSeq a j Z) i,
        carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)] v).size ≤
          M + carrySize n M + carrySize n (2 * M + 1) ∧
      (![a, carry (scaleSeq a j Y) (scaleSeq a j Z) i,
        carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)] v).depth ≤ e + 4 := by
  have hY' := scaleAdd_bounded_scaleSeq ha hY j
  have hZ' := scaleAdd_bounded_scaleSeq ha hZ j
  exact bdd_vecCons (bdd_mono ha) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY' hZ' hi.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY' hZ' (Nat.succ_le_of_lt hi))) bdd_vecEmpty

-- HINT: [A] same shape as `scaleAddStep_atoms` above (the two `have`s for the scaled sequences,
-- HINT: then one `bdd_vecCons (bdd_mono h) <| …` per entry of the vector, closed by
-- HINT: `bdd_vecEmpty`); here the vector has two entries: `a` and the carry of the scaled
-- HINT: sequences into `i` (`hi.le : i ≤ n`).
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3`,
-- HINT: `scaleAdd_bounded_scaleSeq (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (j : ℕ) : BitSeq.Bounded (scaleSeq a j Y) n (2 * M + 1) (e + 1)`.
@[blueprint "aux:arithimpl-mull-scaleaddlowbit-atoms"
  (statement := /-- For a formula $a$ of size $\le M$ and depth $\le e$, $(n,M,e)$-bounded
    $Y,Z$ and $i<n$: the two formulas $a$, $C_i(a2^jY,a2^jZ)$ have size
    $\le M+\mathrm{carrySize}(n,M)+\mathrm{carrySize}(n,2M+1)$ and depth $\le e+4$. -/)]
theorem scaleAddLowBit_atoms {a : Formula V} {Y Z : BitSeq V} {n M e i : ℕ} (j : ℕ)
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e)
    (hi : i < n) :
    ∀ v, (![a, carry (scaleSeq a j Y) (scaleSeq a j Z) i] v).size ≤
          M + carrySize n M + carrySize n (2 * M + 1) ∧
      (![a, carry (scaleSeq a j Y) (scaleSeq a j Z) i] v).depth ≤ e + 4 := by
  have hY' := scaleAdd_bounded_scaleSeq ha hY j
  have hZ' := scaleAdd_bounded_scaleSeq ha hZ j
  exact bdd_vecCons (bdd_mono ha) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hY' hZ' hi.le)) bdd_vecEmpty

-- HINT: [A] same shape as `scaleAddStep_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has three entries and no
-- HINT: carry: `a` (bounds `ha`), `c` (bounds `hc`) and the bit `Y (i - (j + k))`, bounded by
-- HINT: `hY (i - (j + k)) (by omega)` since `i - (j + k) ≤ i < n`. The bounds are `M` and `e`
-- HINT: themselves (nothing is added).
@[blueprint "aux:arithimpl-mull-scalecommbit-atoms"
  (statement := /-- For formulas $a,c$ of size $\le M$ and depth $\le e$, an $(n,M,e)$-bounded
    $Y$ and $j+k\le i<n$: the three formulas $a$, $c$, $Y_{i-(j+k)}$ have size $\le M$ and depth
    $\le e$. -/)]
theorem scaleCommBit_atoms {a c : Formula V} {Y : BitSeq V} {n M e i j k : ℕ}
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hc : c.size ≤ M ∧ c.depth ≤ e)
    (hY : BitSeq.Bounded Y n M e) (hjk : j + k ≤ i) (hi : i < n) :
    ∀ v, (![a, c, Y (i - (j + k))] v).size ≤ M ∧ (![a, c, Y (i - (j + k))] v).depth ≤ e := by
  intro v
  have hY' := hY (i - (j + k)) (by omega)
  refine ⟨?_, ?_⟩
  · fin_cases v <;> simp_all
  · fin_cases v <;> simp_all

-- HINT: [A] same shape as `scaleAddStep_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has three entries and no
-- HINT: carry: `a` (bounds `ha`) and the bits `U (i - j)`, `U' (i - j)`, bounded by
-- HINT: `hU (i - j) (by omega)` and `hU' (i - j) (by omega)` since `i - j ≤ i < n`. The bounds are
-- HINT: `M` and `e` themselves (nothing is added).
@[blueprint "aux:arithimpl-mull-scalecongrbit-atoms"
  (statement := /-- For a formula $a$ of size $\le M$ and depth $\le e$, $(n,M,e)$-bounded
    $U,U'$ and $i<n$: the three formulas $a$, $U_{i-j}$, $U'_{i-j}$ have size $\le M$ and depth
    $\le e$. -/)]
theorem usumScaleCongrBit_atoms {a : Formula V} {U U' : BitSeq V} {n M e i : ℕ} (j : ℕ)
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hU : BitSeq.Bounded U n M e)
    (hU' : BitSeq.Bounded U' n M e) (hi : i < n) :
    ∀ v, (![a, U (i - j), U' (i - j)] v).size ≤ M ∧ (![a, U (i - j), U' (i - j)] v).depth ≤ e := by
  have h1 : (U (i - j)).size ≤ M ∧ (U (i - j)).depth ≤ e := hU (i - j) (by omega)
  have h2 : (U' (i - j)).size ≤ M ∧ (U' (i - j)).depth ≤ e := hU' (i - j) (by omega)
  exact bdd_vecCons (bdd_mono ha) <| bdd_vecCons (bdd_mono h1) <|
    bdd_vecCons (bdd_mono h2) bdd_vecEmpty

-- HINT: [A] same shape as `scaleAddStep_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has two entries and no
-- HINT: carry: `a` (bounds `ha`) and the bit `U (i - j)`, bounded by `hU (i - j) (by omega)` since
-- HINT: `i - j ≤ i < n`. The bounds are `M` and `e` themselves (nothing is added).
@[blueprint "aux:arithimpl-mull-scalezerobit-atoms"
  (statement := /-- For a formula $a$ of size $\le M$ and depth $\le e$, an $(n,M,e)$-bounded
    $U$ and $i<n$: the two formulas $a$, $U_{i-j}$ have size $\le M$ and depth $\le e$. -/)]
theorem usumScaleZeroBit_atoms {a : Formula V} {U : BitSeq V} {n M e i : ℕ} (j : ℕ)
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hU : BitSeq.Bounded U n M e) (hi : i < n) :
    ∀ v, (![a, U (i - j)] v).size ≤ M ∧ (![a, U (i - j)] v).depth ≤ e := by
  have hk : i - j < n := by omega
  exact bdd_vecCons (bdd_mono ha) <| bdd_vecCons (bdd_mono (hU (i - j) hk)) bdd_vecEmpty

-- HINT: [B] same shape as `DerivesEach.iffSeqs_of_hyps` of `TC0SubExp/ArithImpl/LawCalc.lean`,
-- HINT: whose proof bounds the two sequents of `Formula.iffSeqs F G` one by one:
-- HINT: `refine of_hyps hmem (fun P hP => ?_) (fun P hP => ?_) <;>
-- HINT:  · have hP' : P = ([F] ⟹ [G]) ∨ P = ([G] ⟹ [F]) := by simpa [Formula.iffSeqs] using hP
-- HINT:    rcases hP' with rfl | rfl <;> seq_arith`.
-- HINT: What differs: the list `scaleAddInvSeqs a c c'` has three sequents, `[c'] ⟹ [a]`,
-- HINT: `[c'] ⟹ [c]` and `[a, c] ⟹ [c']` (unfold `scaleAddInvSeqs`), so the membership is a
-- HINT: disjunction of three equations, and the statement is a conjunction of a size bound and a
-- HINT: depth bound for each of them. `seq_arith` rewrites with `Sequent.size_mk :
-- HINT: (Γ ⟹ Δ).size = sizeList Γ + sizeList Δ + 1`, `Sequent.depth_mk : (Γ ⟹ Δ).depth =
-- HINT: max (depthList Γ) (depthList Δ)`, `sizeList_cons`, `depthList_cons`, … in the goal and in
-- HINT: the hypotheses and calls `omega`; it does not split conjunctions (the hypotheses `ha`,
-- HINT: `hc`, `hc'` and the goal are conjunctions). Count: the largest sequent is `a, c ⟹ c'`, of
-- HINT: size `≤ M + M + M + 1`; every formula has depth `≤ e`.
@[blueprint "aux:arithimpl-mull-scaleinvseqs-bdd"
  (statement := /-- If $a,c,c'$ have size $\le M$ and depth $\le e$, the three sequents of
    $c'\Leftrightarrow a\wedge c$ have size $\le3M+1$ and depth $\le e$. -/)]
theorem scaleAddInvSeqs_bdd {a c c' : Formula V} {M e : ℕ} (ha : a.size ≤ M ∧ a.depth ≤ e)
    (hc : c.size ≤ M ∧ c.depth ≤ e) (hc' : c'.size ≤ M ∧ c'.depth ≤ e) :
    ∀ P ∈ scaleAddInvSeqs a c c', P.size ≤ 3 * M + 1 ∧ P.depth ≤ e := by
  intro P hP
  have hP' : P = ([c'] ⟹ [a]) ∨ P = ([c'] ⟹ [c]) ∨ P = ([a, c] ⟹ [c']) := by
    simpa [scaleAddInvSeqs, scaleAddInvSeqs] using hP
  rcases hP' with rfl | rfl | rfl <;> seq_arith

@[blueprint "aux:arithimpl-mull-scaleaddinv-bdd"
  (statement := /-- For a formula $a$ of size $\le M$ and depth $\le e$, $(n,M,e)$-bounded
    $Y,Z$ and $i\le n$: the three sequents of the invariant at the position $i$ have size
    $\le3\,(M+\mathrm{carrySize}(n,M)+\mathrm{carrySize}(n,2M+1))+1$ and depth $\le e+4$. -/)]
theorem scaleAddInv_bdd {a : Formula V} {Y Z : BitSeq V} {n M e i : ℕ} (j : ℕ)
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e) (hZ : BitSeq.Bounded Z n M e)
    (hi : i ≤ n) :
    ∀ P ∈ scaleAddInv a j Y Z i,
      P.size ≤ 3 * (M + carrySize n M + carrySize n (2 * M + 1)) + 1 ∧ P.depth ≤ e + 4 :=
  scaleAddInvSeqs_bdd (bdd_mono ha)
    (bdd_mono (size_depth_carry_le hY hZ ((Nat.sub_le i j).trans hi)))
    (bdd_mono (size_depth_carry_le (scaleAdd_bounded_scaleSeq ha hY j)
      (scaleAdd_bounded_scaleSeq ha hZ j) hi))

/-! #### The invariant and the bits of the two sides at a position -/

@[blueprint "aux:arithimpl-mull-scaleaddinv-of-le"
  (statement := /-- At a position $i\le j$ the invariant is
    $C_i(a2^jY,a2^jZ)\Leftrightarrow a\wedge\bot$ (the carry $C_0(Y,Z)$ is the formula
    $\bot$). -/)]
theorem scaleAddInv_of_le (a : Formula V) (Y Z : BitSeq V) {i j : ℕ} (h : i ≤ j) :
    scaleAddInv a j Y Z i =
      scaleAddInvSeqs a Formula.bot (carry (scaleSeq a j Y) (scaleSeq a j Z) i) := by
  unfold scaleAddInv
  rw [Nat.sub_eq_zero_of_le h]
  rfl

-- HINT: [C] the unfolding of a definition at an index, no induction. `scaleAddInv a j Y Z i` is
-- HINT: by definition
-- HINT: `scaleAddInvSeqs a (carry Y Z (i - j)) (carry (scaleSeq a j Y) (scaleSeq a j Z) i)`
-- HINT: (the lemma `scaleAddInv_of_le` above unfolds it in the same way for `i ≤ j`); at the
-- HINT: index `i + 1` the first carry is `carry Y Z (i + 1 - j)`, and the two sides differ only
-- HINT: in the index `i + 1 - j = i - j + 1`, an equation of natural numbers that holds because
-- HINT: `j ≤ i` (`Nat.succ_sub : n ≤ m → m.succ - n = (m - n).succ`, or `omega`).
@[blueprint "aux:arithimpl-mull-scaleaddinv-succ"
  (statement := /-- At a position $i+1$ with $j\le i$ the invariant is
    $C_{i+1}(a2^jY,a2^jZ)\Leftrightarrow a\wedge C_{i-j+1}(Y,Z)$. -/)]
theorem scaleAddInv_succ_of_le (a : Formula V) (Y Z : BitSeq V) {i j : ℕ} (h : j ≤ i) :
    scaleAddInv a j Y Z (i + 1) =
      scaleAddInvSeqs a (carry Y Z (i - j + 1))
        (carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)) := by
  unfold scaleAddInv
  rw [Nat.succ_sub h]

-- HINT: [C] the unfolding of two definitions at an index, no induction. `uadd X Y i` is by
-- HINT: definition `xor3 (X i) (Y i) (carry X Y i)`, and
-- HINT: `scaleSeq_of_lt (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : i < j) :
-- HINT:   scaleSeq a j Y i = Formula.bot` gives the two bits. The carry stays as it is: it
-- HINT: contains `scaleSeq a j Y` and `scaleSeq a j Z` as sequences, not their bits at `i`.
@[blueprint "aux:arithimpl-mull-scaleadd-uadd-of-lt"
  (statement := /-- Below the shift ($i<j$) the bit of $a2^jY+a2^jZ$ at the position $i$ is
    the formula $\bot\oplus\bot\oplus C_i(a2^jY,a2^jZ)$. -/)]
theorem scaleAdd_uadd_of_lt (a : Formula V) (Y Z : BitSeq V) {i j : ℕ} (h : i < j) :
    uadd (scaleSeq a j Y) (scaleSeq a j Z) i =
      xor3 Formula.bot Formula.bot (carry (scaleSeq a j Y) (scaleSeq a j Z) i) := by
  unfold uadd
  rw [scaleSeq_of_lt a Y h, scaleSeq_of_lt a Z h]

-- HINT: [C] the unfolding of two definitions at an index, no induction. `uadd X Y i` is by
-- HINT: definition `xor3 (X i) (Y i) (carry X Y i)`, and
-- HINT: `scaleSeq_of_le (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : j ≤ i) :
-- HINT:   scaleSeq a j Y i = Formula.and [a, Y (i - j)]` gives the two bits. The carry stays as it
-- HINT: is: it contains `scaleSeq a j Y` and `scaleSeq a j Z` as sequences, not their bits at `i`.
@[blueprint "aux:arithimpl-mull-scaleadd-uadd-of-le"
  (statement := /-- From the shift on ($j\le i$) the bit of $a2^jY+a2^jZ$ at the position $i$
    is the formula $(a\wedge Y_{i-j})\oplus(a\wedge Z_{i-j})\oplus C_i(a2^jY,a2^jZ)$. -/)]
theorem scaleAdd_uadd_of_le (a : Formula V) (Y Z : BitSeq V) {i j : ℕ} (h : j ≤ i) :
    uadd (scaleSeq a j Y) (scaleSeq a j Z) i =
      xor3 (Formula.and [a, Y (i - j)]) (Formula.and [a, Z (i - j)])
        (carry (scaleSeq a j Y) (scaleSeq a j Z) i) := by
  unfold uadd
  rw [scaleSeq_of_le a Y h, scaleSeq_of_le a Z h]

end Scale

-- PROOF (an unrolled induction over the positions, on the model of `uaddCommLaw_derivable`).
-- `Y' := scaleSeq a j Y`, `Z' := scaleSeq a j Z`, `C i := carry Y Z i`, `C' i := carry Y' Z' i`.
-- Invariant, for `i ≤ n`: `Inv i := scaleAddInv a j Y Z i`, the three sequents
--   `[C' i ⟹ a, C' i ⟹ C (i - j), (a, C (i - j) ⟹ C' i)]`
-- (the carry of the scaled operands is `a ∧ C (i - j)`, written without a new connective; for
-- `i ≤ j` the formula `C (i - j) = C 0` is `⊥`, so the invariant says that `C' i` is false).
-- Base: `C' 0` and `C 0` are the formula `⊥`: `scaleAddBaseLaw`.
-- Step below `j` (`i < j`): the operands are `⊥` at `i` (`scaleSeq_of_lt`), the carry
-- recurrence `carryRec_derivesEach` and `scaleAddLowStepLaw` (the invariant at `i` is not used).
-- Step at `i ≥ j`: the recurrences for `(Y', Z')` at `i` and for `(Y, Z)` at `i - j`
-- (`scaleSeq_of_le`: the operands are `and [a, Y (i - j)]`, `and [a, Z (i - j)]`), the lines of
-- `Inv i` and `scaleAddStepLaw` over seven atoms.
-- Bits: below `j` the two sides are `⊥` and `xor3 ⊥ ⊥ (C' i)`: `scaleAddLowBitLaw`; at `i ≥ j`
-- `scaleAddBitLaw` over five atoms.
-- Depth: the recurrence at operands of depth `e + 1` (`e + 13`); the bits: abstract depth `5`,
-- `+ 2`, atoms of depth `≤ e + 4` (`e + 11`).
@[blueprint "lem:arith-mul-scaleadd-derivable"
  (statement := /-- \emph{Scaling distributes over addition, in PTK:} for a formula $a$ of
    size $\le M$ and depth $\le e$ and $(n,M,e)$-bounded bit sequences $Y,Z$,
    $\vdash a\cdot2^j\cdot(Y+Z)\equiv_na\cdot2^j\cdot Y+a\cdot2^j\cdot Z$ is derivable with
    depth $e+16$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem scaleAddLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (a : Formula V) (j : ℕ)
    (Y Z : BitSeq V) (n M e : ℕ), a.size ≤ M → a.depth ≤ e → BitSeq.Bounded Y n M e →
      BitSeq.Bounded Z n M e →
      (scaleAddLaw a j Y Z n).Derivable (e + 16) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hR⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} a j Y Z n M e haM hae hY hZ =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Notation: $Y'=a2^jY$, $Z'=a2^jZ$ (they are $(n,2M+1,e+1)$-bounded), $C_i=C_i(Y,Z)$,
    $C'_i=C_i(Y',Z')$. The invariant at the position $i\le n$ is
    $\mathrm{Inv}_i=(C'_i\Leftrightarrow a\wedge C_{i-j})$, written as the three sequents
    $C'_i\Rightarrow a$, $C'_i\Rightarrow C_{i-j}$, $a,C_{i-j}\Rightarrow C'_i$ (for $i\le j$:
    $C_{i-j}=C_0=\bot$, the carry $C'_i$ is false). The derivation has depth $e+13$ (the carry
    recurrence of $Y',Z'$). -/
    have ha : a.size ≤ M ∧ a.depth ≤ e := ⟨haM, hae⟩
    have hY' := scaleAdd_bounded_scaleSeq ha hY j
    have hZ' := scaleAdd_bounded_scaleSeq ha hZ j
    let H : Set (Sequent V) := {H | H ∈ (scaleAddLaw a j Y Z n).hyps}
    let Inv : ℕ → List (Sequent V) := fun i => scaleAddInv a j Y Z i
    have hline : ∀ i k, i ≤ k → k ≤ n →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 16) _ (scaleAddInv a j Y Z i) :=
      fun i k hik hk =>
      (DerivesEach.inv_line (Inv := Inv) hik
        (fun P hP => (scaleAddInv_bdd j ha hY hZ (hik.trans hk) P hP).2)
        (fun P hP => (scaleAddInv_bdd j ha hY hZ (hik.trans hk) P hP).1)).mono_depth
    /-- Base: $C'_0$ and $C_0$ are the formula $\bot$ (the empty disjunction). -/
    have h0 : DerivesEach H (e + 16) _ (Inv 0) :=
      (Law.step_of_abstract _ scaleAddBaseLaw_valid (k := 3) (by decide) _
        (scaleAddBaseLaw_subst a) (bdd_vecCons ha bdd_vecEmpty) (by omega)
        DerivesEach.nil).of_eq (scaleAddInv_of_le a Y Z (Nat.zero_le j)).symm
    /-- Step below the shift ($i<n$, $i<j$): the bits $Y'_i$, $Z'_i$ are the formula $\bot$,
    so the carry recurrence of $Y',Z'$ at $i$ gives that $C'_{i+1}$ is false, which is
    $\mathrm{Inv}_{i+1}$ ($i+1\le j$). -/
    have hstepLow : ∀ i < n, i < j →
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _ (Inv (i + 1)) := fun i hi hij =>
      (Law.step_of_abstract _ scaleAddLowStepLaw_valid (k := 4) (by decide) _
        (scaleAddLowStepLaw_subst a (carry (scaleSeq a j Y) (scaleSeq a j Z) i)
          (carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)))
        (scaleAddLowStep_atoms j ha hY hZ hi) (by omega)
        (((hR _ (scaleSeq a j Y) (scaleSeq a j Z) n (2 * M + 1) (e + 1) i hY' hZ' hi).mono_depth
          (d' := e + 16)).iffSeqs_congr rfl
          (by rw [scaleSeq_of_lt a Y hij, scaleSeq_of_lt a Z hij]))).of_eq
        (scaleAddInv_of_le a Y Z (Nat.succ_le_of_lt hij)).symm
    /-- Step from the shift on ($j\le i<n$): the step law at $a$, $y=Y_{i-j}$, $z=Z_{i-j}$,
    $c=C_{i-j}$, $c'=C'_i$, $u=C_{i-j+1}$, $u'=C'_{i+1}$; its hypotheses are the carry
    recurrences of $Y',Z'$ at $i$ (the bits are $a\wedge Y_{i-j}$, $a\wedge Z_{i-j}$) and of
    $Y,Z$ at $i-j$, and the lines of $\mathrm{Inv}_i$. -/
    have hstepHigh : ∀ i < n, j ≤ i →
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _ (Inv (i + 1)) := fun i hi hji =>
      (Law.step_of_abstract _ scaleAddStepLaw_valid (k := 4) (by decide) _
        (scaleAddStepLaw_subst a (Y (i - j)) (Z (i - j)) (carry Y Z (i - j))
          (carry (scaleSeq a j Y) (scaleSeq a j Z) i) (carry Y Z (i - j + 1))
          (carry (scaleSeq a j Y) (scaleSeq a j Z) (i + 1)))
        (scaleAddStep_atoms ha hY hZ hji hi) (by omega)
        (((((hR _ (scaleSeq a j Y) (scaleSeq a j Z) n (2 * M + 1) (e + 1) i hY' hZ'
            hi).mono_depth (d' := e + 16)).iffSeqs_congr rfl
            (by rw [scaleSeq_of_le a Y hji, scaleSeq_of_le a Z hji])).append
          (hR _ Y Z n M e (i - j) hY hZ (by omega)).mono_depth).append
          (hline i i le_rfl hi.le))).of_eq (scaleAddInv_succ_of_le a Y Z hji).symm
    have hstep : ∀ i < n,
        DerivesEach (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 16) _ (Inv (i + 1)) := fun i hi =>
      DerivesEach.of_lt_or_le i j (hstepLow i hi) (hstepHigh i hi)
    /-- Bits ($i<n$). Below the shift both sides are false: the left bit is $\bot$, the right
    bit is $\bot\oplus\bot\oplus C'_i$, and $C'_i$ is false by $\mathrm{Inv}_i$. From the
    shift on: the bit law at $a$, $Y_{i-j}$, $Z_{i-j}$, $C_{i-j}$, $C'_i$ with the lines of
    $\mathrm{Inv}_i$. -/
    have hbits : DerivesEach (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 16) _
        (BitSeq.eqSeqs (scaleSeq a j (uadd Y Z)) (uadd (scaleSeq a j Y) (scaleSeq a j Z)) n) :=
      DerivesEach.eqSeqs_split (W := j)
        (fun i hi hij =>
          (Law.step_of_abstract _ scaleAddLowBitLaw_valid (k := 7) (by decide) _
            (scaleAddLowBitLaw_subst a (carry (scaleSeq a j Y) (scaleSeq a j Z) i))
            (scaleAddLowBit_atoms j ha hY hZ hi) (by omega)
            ((hline i n hi.le le_rfl).of_eq (scaleAddInv_of_le a Y Z hij.le))).iffSeqs_congr
            (scaleSeq_of_lt a (uadd Y Z) hij).symm (scaleAdd_uadd_of_lt a Y Z hij).symm)
        (fun i hi hji =>
          (Law.step_of_abstract _ scaleAddBitLaw_valid (k := 7) (by decide) _
            (scaleAddBitLaw_subst a (Y (i - j)) (Z (i - j)) (carry Y Z (i - j))
              (carry (scaleSeq a j Y) (scaleSeq a j Z) i))
            (scaleAddBit_atoms ha hY hZ hji hi) (by omega)
            (hline i n hi.le le_rfl)).iffSeqs_congr
            (scaleSeq_of_le a (uadd Y Z) hji).symm (scaleAdd_uadd_of_le a Y Z hji).symm)
    /-- Assembly: the unrolled induction over $i=0,\dots,n$ with three sequents per
    invariant. -/
    have fin := DerivesEach.of_invariant Inv n (ℓ := 3) (fun _ _ => le_rfl) h0 hstep hbits
    exact fin
  case hf => poly_bdd

/-! ### Two scalings commute -/

section ScaleComm

variable {V : Type u}

/-- The bits of two scalings in the two orders at a position `i ≥ j + k`:
`p ∧ (q ∧ y) ⟺ q ∧ (p ∧ y)`. -/
@[blueprint "aux:arithimpl-mull-scalecommbitlaw"
  (statement := /-- The law $\vdash p\wedge(q\wedge y)\Leftrightarrow q\wedge(p\wedge y)$ over
    three formulas. -/)]
def scaleCommBitLaw (p q y : Formula V) : Law V where
  hyps := []
  concl := Formula.iffSeqs (Formula.and [p, Formula.and [q, y]])
    (Formula.and [q, Formula.and [p, y]])

/-- A conjunction with `⊥` is false: `p ∧ ⊥ ⟹`. -/
@[blueprint "aux:arithimpl-mull-scaleandbotlaw"
  (statement := /-- The law $\vdash(p\wedge\bot\Rightarrow)$ over one formula. -/)]
def scaleCommAndBotLaw (p : Formula V) : Law V where
  hyps := []
  concl := [[Formula.and [p, Formula.bot]] ⟹ []]

@[blueprint "aux:arithimpl-mull-scalecommbitlaw-valid"
  (statement := /-- The bit law of the commutation of two scalings is valid over three
    atoms. -/)]
theorem scaleCommBitLaw_valid :
    (scaleCommBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-mull-scaleandbotlaw-valid"
  (statement := /-- The law $\vdash(p\wedge\bot\Rightarrow)$ is valid over one atom. -/)]
theorem scaleCommAndBotLaw_valid : (scaleCommAndBotLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-mull-scalecommbitlaw-subst"
  (statement := /-- The bit law of the commutation of two scalings at $p,q,y$ is the instance
    of the abstract law. -/)]
theorem scaleCommBitLaw_subst (p q y : Formula V) :
    (scaleCommBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![p, q, y] =
      scaleCommBitLaw p q y := rfl

@[blueprint "aux:arithimpl-mull-scaleandbotlaw-subst"
  (statement := /-- The law $\vdash(p\wedge\bot\Rightarrow)$ at $p$ is the instance of the
    abstract law. -/)]
theorem scaleCommAndBotLaw_subst (p : Formula V) :
    (scaleCommAndBotLaw (var 0) : Law (Fin 1)).subst ![p] = scaleCommAndBotLaw p := rfl

-- HINT: [C] the unfolding of a definition at an index, twice; no induction.
-- HINT: `scaleSeq_of_le (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : j ≤ i) :
-- HINT:   scaleSeq a j Y i = Formula.and [a, Y (i - j)]` first for the outer scaling (`j ≤ i`,
-- HINT: with `Y := scaleSeq c k Y`), then for the inner one at the index `i - j` (`k ≤ i - j`);
-- HINT: both side conditions follow from `h` by `omega`. The index becomes `i - j - k`, and
-- HINT: `Nat.sub_sub (n m k : ℕ) : n - m - k = n - (m + k)` gives the stated form.
@[blueprint "aux:arithimpl-mull-scaleseq-scaleseq-of-le"
  (statement := /-- At a position $i\ge j+k$ the bit of $a\cdot2^j\cdot(c\cdot2^k\cdot Y)$ is
    the formula $a\wedge(c\wedge Y_{i-(j+k)})$. -/)]
theorem scaleComm_scaleSeq_of_le (a c : Formula V) (Y : BitSeq V) {i j k : ℕ} (h : j + k ≤ i) :
    scaleSeq a j (scaleSeq c k Y) i =
      Formula.and [a, Formula.and [c, Y (i - (j + k))]] := by
  rw [scaleSeq_of_le a (scaleSeq c k Y) (by omega : j ≤ i),
    scaleSeq_of_le c Y (by omega : k ≤ i - j), Nat.sub_sub]

-- HINT: [C] the unfolding of a definition at an index, by cases on `j ≤ i`; no induction.
-- HINT: If `i < j`: `scaleSeq_of_lt (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : i < j) :
-- HINT:   scaleSeq a j Y i = Formula.bot` gives the left alternative. If `j ≤ i`:
-- HINT: `scaleSeq_of_le (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : j ≤ i) :
-- HINT:   scaleSeq a j Y i = Formula.and [a, Y (i - j)]` for the outer scaling, and the inner bit
-- HINT: `scaleSeq c k Y (i - j)` is `Formula.bot` by `scaleSeq_of_lt` (`i - j < k` follows from
-- HINT: `h` by `omega`): the right alternative.
@[blueprint "aux:arithimpl-mull-scaleseq-scaleseq-of-lt"
  (statement := /-- At a position $i<j+k$ the bit of $a\cdot2^j\cdot(c\cdot2^k\cdot Y)$ is the
    formula $\bot$ (if $i<j$) or the formula $a\wedge\bot$ (if $j\le i$). -/)]
theorem scaleComm_scaleSeq_of_lt (a c : Formula V) (Y : BitSeq V) {i j k : ℕ} (h : i < j + k) :
    scaleSeq a j (scaleSeq c k Y) i = Formula.bot ∨
      scaleSeq a j (scaleSeq c k Y) i = Formula.and [a, Formula.bot] := by
  rcases Nat.lt_or_ge i j with hij | hji
  · left
    rw [scaleSeq_of_lt a (scaleSeq c k Y) hij]
  · right
    rw [scaleSeq_of_le a (scaleSeq c k Y) hji]
    rw [scaleSeq_of_lt c Y (by omega)]

end ScaleComm

@[blueprint "aux:arithimpl-mull-scalecomm-low"
  (statement := /-- There is a constant $c_0$ such that for a formula $a$ of size $\le M$ and
    depth $\le e$ and $i<j+k$ the sequent $(a\cdot2^j\cdot(c\cdot2^k\cdot Y))_i\Rightarrow$ is
    derivable from every set of hypotheses with depth $e+4$ and size $c_0\,(M+1)$ (the bit is
    $\bot$ or $a\wedge\bot$). -/)]
theorem scaleComm_low_derives : ∃ c₀ : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (a c : Formula V) (Y : BitSeq V) (i j k M e : ℕ), a.size ≤ M → a.depth ≤ e → i < j + k →
      Derives hyps (e + 4) (c₀ * (M + 1)) ([scaleSeq a j (scaleSeq c k Y) i] ⟹ []) := by
  refine ⟨2 + Law.stepConst (scaleCommAndBotLaw (var 0) : Law (Fin 1)),
    fun {V} hyps a c Y i j k M e haM hae h => ?_⟩
  rcases scaleComm_scaleSeq_of_lt a c Y h with h' | h'
  · rw [h']
    exact Derives.bot_nil.mono_bounds (by omega)
      ((Nat.le_add_right 2 _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos M)))
  · rw [h']
    exact (Law.step_of_abstract _ scaleCommAndBotLaw_valid (k := 4) (by decide) _
      (scaleCommAndBotLaw_subst a) (bdd_vecCons ⟨haM, hae⟩ bdd_vecEmpty) le_rfl
      DerivesEach.nil).head.mono_bounds le_rfl (by
        rw [Nat.zero_add]
        exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

-- PROOF (bit by bit, no induction). At a position `i < n`, by cases in Lean on `j + k ≤ i`:
-- if `i < j + k`, each of the two formulas is `⊥`, `and [a, ⊥]` or `and [c, ⊥]`
-- (`scaleComm_scaleSeq_of_lt`), and all are refutable (`scaleComm_low_derives`: `Derives.bot_nil`
-- and the valid law `⊢ (and [p, ⊥] ⟹)` over one atom); two false formulas are equivalent
-- (`DerivesEach.iffSeqs_of_false`). If `j + k ≤ i`, the two formulas are
-- `and [a, and [c, Y (i - (j + k))]]` and `and [c, and [a, Y (i - (k + j))]]`
-- (`scaleComm_scaleSeq_of_le`): the valid law `⊢ and [p, and [q, y]] ⟺ and [q, and [p, y]]` over
-- three atoms. `DerivesEach.eqSeqs_split`.
-- Depth: the formulas have depth `e + 2`; abstract depth `2`, `+ 2`.
@[blueprint "lem:arith-mul-scalecomm-derivable"
  (statement := /-- \emph{Two scalings commute, in PTK:} for formulas $a,c'$ of size $\le M$
    and depth $\le e$ and an $(n,M,e)$-bounded bit sequence $Y$,
    $\vdash a\cdot2^j\cdot(c'\cdot2^k\cdot Y)\equiv_nc'\cdot2^k\cdot(a\cdot2^j\cdot Y)$ is
    derivable with depth $e+6$ and size $c\,((n+1)(M+1))^c$. -/)]
theorem scaleCommLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (a c' : Formula V) (j k : ℕ)
    (Y : BitSeq V) (n M e : ℕ), a.size ≤ M → a.depth ≤ e → c'.size ≤ M → c'.depth ≤ e →
      BitSeq.Bounded Y n M e →
      (scaleCommLaw a c' j k Y n).Derivable (e + 6) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₀, hLow⟩ := scaleComm_low_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} a c' j k Y n M e haM hae hcM hce hY =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- Both sides are $(n,2(2M+1)+1,e+2)$-bounded. The derivation has depth $e+4$. -/
    have ha : a.size ≤ M ∧ a.depth ≤ e := ⟨haM, hae⟩
    have hc' : c'.size ≤ M ∧ c'.depth ≤ e := ⟨hcM, hce⟩
    have hL : BitSeq.Bounded (scaleSeq a j (scaleSeq c' k Y)) n (2 * (2 * M + 1) + 1)
        (e + 1 + 1) :=
      scaleAdd_bounded_scaleSeq (bdd_mono ha) (scaleAdd_bounded_scaleSeq hc' hY k) j
    have hR : BitSeq.Bounded (scaleSeq c' k (scaleSeq a j Y)) n (2 * (2 * M + 1) + 1)
        (e + 1 + 1) :=
      scaleAdd_bounded_scaleSeq (bdd_mono hc') (scaleAdd_bounded_scaleSeq ha hY j) k
    let H : Set (Sequent V) := {H | H ∈ (scaleCommLaw a c' j k Y n).hyps}
    /-- Positions $i<j+k$: both bits are false (each is $\bot$ or a conjunction with $\bot$),
    and two false formulas are equivalent. Positions $i\ge j+k$: the two bits are
    $a\wedge(c'\wedge Y_{i-(j+k)})$ and $c'\wedge(a\wedge Y_{i-(j+k)})$: the bit law. -/
    have fin : DerivesEach H (e + 6) _
        (BitSeq.eqSeqs (scaleSeq a j (scaleSeq c' k Y)) (scaleSeq c' k (scaleSeq a j Y)) n) :=
      DerivesEach.eqSeqs_split (W := j + k)
        (fun i hi hlt => DerivesEach.iffSeqs_of_false (M := 2 * (2 * M + 1) + 1)
          (hLow H a c' Y i j k M e haM hae hlt).mono_depth
          (hLow H c' a Y i k j M e hcM hce (by omega)).mono_depth
          (bdd_mono (hL i hi)) (bdd_mono (hR i hi)))
        (fun i hi hle =>
          (Law.step_of_abstract _ scaleCommBitLaw_valid (k := 4) (by decide) _
            (scaleCommBitLaw_subst a c' (Y (i - (j + k))))
            (scaleCommBit_atoms ha hc' hY hle hi) (D := e + 6) (by omega)
            DerivesEach.nil).iffSeqs_congr (scaleComm_scaleSeq_of_le a c' Y hle).symm
            (by rw [scaleComm_scaleSeq_of_le c' a Y (by omega : k + j ≤ i), Nat.add_comm k j]))
    exact fin
  case hf => poly_bdd

/-! ### Homogeneity -/

section ScaleCongr

variable {V : Type u}

/-- Congruence of scaling at one position: from `y ⟺ y'` conclude `p ∧ y ⟺ p ∧ y'`. -/
@[blueprint "aux:arithimpl-mull-scalecongrbitlaw"
  (statement := /-- The law $y\Leftrightarrow y'\vdash p\wedge y\Leftrightarrow p\wedge y'$ over
    three formulas. -/)]
def usumScaleCongrBitLaw (p y y' : Formula V) : Law V where
  hyps := Formula.iffSeqs y y'
  concl := Formula.iffSeqs (Formula.and [p, y]) (Formula.and [p, y'])

/-- Scaling a false bit: from `y ⟹` conclude `p ∧ y ⟹`. -/
@[blueprint "aux:arithimpl-mull-scalezerobitlaw"
  (statement := /-- The law $(y\Rightarrow)\vdash(p\wedge y\Rightarrow)$ over two formulas. -/)]
def usumScaleZeroBitLaw (p y : Formula V) : Law V where
  hyps := [[y] ⟹ []]
  concl := [[Formula.and [p, y]] ⟹ []]

@[blueprint "aux:arithimpl-mull-scalecongrbitlaw-valid"
  (statement := /-- The bit law of the congruence of scaling is valid over three atoms. -/)]
theorem usumScaleCongrBitLaw_valid :
    (usumScaleCongrBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-mull-scalezerobitlaw-valid"
  (statement := /-- The law $(y\Rightarrow)\vdash(p\wedge y\Rightarrow)$ is valid over two
    atoms. -/)]
theorem usumScaleZeroBitLaw_valid : (usumScaleZeroBitLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-mull-scalecongrbitlaw-subst"
  (statement := /-- The bit law of the congruence of scaling at $p,y,y'$ is the instance of
    the abstract law. -/)]
theorem usumScaleCongrBitLaw_subst (p y y' : Formula V) :
    (usumScaleCongrBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![p, y, y'] =
      usumScaleCongrBitLaw p y y' := rfl

@[blueprint "aux:arithimpl-mull-scalezerobitlaw-subst"
  (statement := /-- The law $(y\Rightarrow)\vdash(p\wedge y\Rightarrow)$ at $p,y$ is the
    instance of the abstract law. -/)]
theorem usumScaleZeroBitLaw_subst (p y : Formula V) :
    (usumScaleZeroBitLaw (var 0) (var 1) : Law (Fin 2)).subst ![p, y] =
      usumScaleZeroBitLaw p y := rfl

end ScaleCongr

@[blueprint "aux:arithimpl-mull-scalecongr-each"
  (statement := /-- \emph{Congruence of scaling.} There is a constant $c$ such that for a
    formula $a$ of size $\le M$ and depth $\le e$, $(n,M,e)$-bounded $U,U'$, every depth
    $D\ge e+3$ and every set $\mathcal H$ of hypotheses: if $U\equiv_nU'$ is derivable from
    $\mathcal H$ with depth $D$ and size $s$, then $a\cdot2^j\cdot U\equiv_na\cdot2^j\cdot U'$
    is derivable from $\mathcal H$ with depth $D$ and size $c\,(s+M+1)$. -/)]
theorem usumScale_congr_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (a : Formula V) (j : ℕ) (U U' : BitSeq V) (n M e D s : ℕ), a.size ≤ M → a.depth ≤ e →
      BitSeq.Bounded U n M e → BitSeq.Bounded U' n M e → e + 3 ≤ D →
      DerivesEach hyps D s (BitSeq.eqSeqs U U' n) →
      DerivesEach hyps D (c * (s + M + 1))
        (BitSeq.eqSeqs (scaleSeq a j U) (scaleSeq a j U') n) := by
  refine ⟨4 + Law.stepConst (usumScaleCongrBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)),
    fun {V} hyps a j U U' n M e D s haM hae hU hU' hD h => ?_⟩
  /-- Below the shift both bits are the formula $\bot$; from the shift on the bits are
  $a\wedge U_{i-j}$ and $a\wedge U'_{i-j}$: the bit law with $U_{i-j}\Leftrightarrow U'_{i-j}$. -/
  have ha : a.size ≤ M ∧ a.depth ≤ e := ⟨haM, hae⟩
  have key : DerivesEach hyps D (2 * (2 * M + 1) + 1 +
      Law.stepConst (usumScaleCongrBitLaw (var 0) (var 1) (var 2) : Law (Fin 3)) * (s + M + 1))
      (BitSeq.eqSeqs (scaleSeq a j U) (scaleSeq a j U') n) :=
    DerivesEach.eqSeqs_split (W := j)
      (fun i hi hij =>
        ((DerivesEach.iffSeqs_refl_le (scaleAdd_bounded_scaleSeq ha hU j i hi)).mono_depth
          (d' := D)).iffSeqs_congr rfl
          (by rw [scaleSeq_of_lt a U hij, scaleSeq_of_lt a U' hij]))
      (fun i hi hji =>
        (Law.step_of_abstract _ usumScaleCongrBitLaw_valid (k := 3) (by decide) _
          (usumScaleCongrBitLaw_subst a (U (i - j)) (U' (i - j)))
          (usumScaleCongrBit_atoms j ha hU hU' hi) hD
          (h.eqSeqs_bit (by omega : i - j < n))).iffSeqs_congr
          (scaleSeq_of_le a U hji).symm (scaleSeq_of_le a U' hji).symm)
  refine key.mono_bounds le_rfl ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (by omega) _

@[blueprint "aux:arithimpl-mull-scalezero-each"
  (statement := /-- \emph{Scaling zero.} There is a constant $c$ such that for a formula $a$ of
    size $\le M$ and depth $\le e$, an $(n,M,e)$-bounded $U$, every depth $D\ge e+3$ and every
    set $\mathcal H$ of hypotheses: if $U\equiv_n\underline0$ is derivable from $\mathcal H$
    with depth $D$ and size $s$, then $a\cdot2^j\cdot U\equiv_n\underline0$ is derivable from
    $\mathcal H$ with depth $D$ and size $c\,(s+M+1)$. -/)]
theorem usumScale_zero_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (a : Formula V) (j : ℕ) (U : BitSeq V) (n M e D s : ℕ), a.size ≤ M → a.depth ≤ e →
      BitSeq.Bounded U n M e → e + 3 ≤ D → DerivesEach hyps D s (BitSeq.zeroSeqs U 0 n) →
      DerivesEach hyps D (c * (s + M + 1)) (BitSeq.zeroSeqs (scaleSeq a j U) 0 n) := by
  refine ⟨2 + Law.stepConst (usumScaleZeroBitLaw (var 0) (var 1) : Law (Fin 2)),
    fun {V} hyps a j U n M e D s haM hae hU hD h => DerivesEach.zeroSeqs fun i _ hi => ?_⟩
  /-- Below the shift the bit is the formula $\bot$; from the shift on it is
  $a\wedge U_{i-j}$, which is false with $U_{i-j}$. -/
  rcases Nat.lt_or_ge i j with hij | hji
  · exact (Derives.bot_nil.mono_depth.zero_congr (scaleSeq_of_lt a U hij).symm).mono_bounds le_rfl
      ((Nat.le_add_right 2 _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · exact ((Law.step_of_abstract _ usumScaleZeroBitLaw_valid (k := 3) (by decide) _
      (usumScaleZeroBitLaw_subst a (U (i - j))) (usumScaleZeroBit_atoms j ⟨haM, hae⟩ hU hi) hD
      (DerivesEach.single (h.zeroSeqs_bit (Nat.zero_le _) (by omega : i - j < n)))).head.zero_congr
      (scaleSeq_of_le a U hji).symm).mono_bounds le_rfl
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

-- PROOF (an unrolled induction over the numbers). `Ys t` the list of the last `t` numbers of
-- `Ls` (`exists_suffix_chain`),
--   `Inv t := BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys t)))
--               (usumB b ((Ys t).map (scaleSeq a j))) n`.
-- Base: `usumB b [] ≡ₙ 0` (`usumNilLaw_derivable`), so `scaleSeq a j (usumB b []) ≡ₙ 0`
-- (`usumScale_zero_derivesEach`), and the right side is `usumB b []`: two false formulas are
-- equivalent.
-- Step, with `S := usumB b (Ys t)`:
--   `scaleSeq a j (usumB b (X :: Ys t)) ≡ scaleSeq a j (uadd S X)`
--                                   `usumScale_congr_derivesEach`, `usumConsLaw_derivable`
--   `     ≡ uadd (scaleSeq a j S) (scaleSeq a j X)`           `scaleAddLaw_derivable`
--   `     ≡ uadd (usumB b ((Ys t).map (scaleSeq a j))) (scaleSeq a j X)`
--                                   `uaddCongr_derivesEach`, `Inv t`
--   `     ≡ usumB b (scaleSeq a j X :: (Ys t).map (scaleSeq a j))`
--                                   `usumConsLaw_derivable` (entries of depth `e + 1`), reversed.
-- Depth: the recurrences `e + 38`, `e + 39`; `scaleAddLaw` at operands of depth `e + 11`
-- (`e + 27`); the congruence of addition at operands of depth `e + 12` (`e + 27`).
@[blueprint "lem:arith-mul-usumscale-derivable"
  (statement := /-- \emph{Homogeneity of the unsigned iterated sum in PTK:} for $b\ge1$, a
    formula $a$ of size $\le M$ and depth $\le e$ and a list of $m\le2^b$ bit sequences that are
    $(n+2b,M,e)$-bounded,
    $\vdash a\cdot2^j\cdot\mathrm{usum}_b(\vec L)\equiv_n\mathrm{usum}_b(a\cdot2^j\cdot L^{(t)})_t$
    is derivable with depth $e+42$ and size $c\,((n+m+2^b+1)(M+1))^c$. -/)]
theorem usumScaleLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b : ℕ) (a : Formula V) (j : ℕ)
    (Ls : List (BitSeq V)) (n M e : ℕ), 1 ≤ b → Ls.length ≤ 2 ^ b → a.size ≤ M → a.depth ≤ e →
      (∀ L ∈ Ls, BitSeq.Bounded L (n + 2 * b) M e) →
      (usumScaleLaw b a j Ls n).Derivable (e + 42)
        (c * ((n + Ls.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumList_cons_derivesEach.{u}
  obtain ⟨c₂, hG⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨c₃, hSA⟩ := scaleAddLaw_derivable.{u}
  obtain ⟨c₄, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨c₅, hSC⟩ := usumScale_congr_derivesEach.{u}
  obtain ⟨c₆, hSZ⟩ := usumScale_zero_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b a j Ls n M e hb hmb haM hae
    hbd => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The scaled
    numbers are $(n+2b,M_2,e+1)$-bounded with $M_2=2M_1+1$. The lists $L_t$ of the last $t$
    numbers ($t\le m$) and the lists $L'_t$ of their scalings. With
    $K=\mathrm{usumListSize}(n,M_2)$: the sums $S_t=\mathrm{usum}_b(L_t)$, the numbers and the
    formula $a$ are $(n,K,e+11)$-bounded; the scalings of these, and the sums
    $\mathrm{usum}_b(L'_t)$, are $(n,2K+1,e+12)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Ls.length + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    obtain ⟨M₂, hM₂⟩ : ∃ M₂, M₂ = 2 * M₁ + 1 := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K, K = usumListSize n M₂ := ⟨_, rfl⟩
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain Ls
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hmM : Ls.length ≤ M₂ := by omega
    have hM₂K : M₂ ≤ K := hK ▸ le_usumListSize n M₂
    have ha₁ : a.size ≤ M₁ ∧ a.depth ≤ e := ⟨by omega, hae⟩
    have haK : a.size ≤ K ∧ a.depth ≤ e + 11 := ⟨by omega, by omega⟩
    have hbd₁ : ∀ Z ∈ Ls, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ => (hbd Z hZ).mono_bdd
    have hsc : ∀ Z ∈ Ls, BitSeq.Bounded (scaleSeq a j Z) (n + 2 * b) M₂ (e + 1) := fun Z hZ =>
      hM₂ ▸ scaleAdd_bounded_scaleSeq ha₁ (hbd₁ Z hZ) j
    have hmap : ∀ t, ∀ Z ∈ (Ys t).map (scaleSeq a j),
        BitSeq.Bounded Z (n + 2 * b) M₂ (e + 1) := fun t Z hZ => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hZ
      exact hsc X (hsub t X hX)
    have hS : ∀ t, BitSeq.Bounded (usumB b (Ys t)) n K (e + 11) := fun t =>
      hK ▸ usumList_bounded (fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono_bdd)
        ((hlen t).2.trans hmM) (by omega)
    have hXK : ∀ X ∈ Ls, BitSeq.Bounded X n K (e + 11) := fun X hX =>
      hK ▸ usumList_entry_bounded (hbd₁ X hX).mono_bdd
    have hS1 : ∀ t, ∀ X ∈ Ls, t < Ls.length →
        BitSeq.Bounded (usumB b (X :: Ys t)) n K (e + 11) := fun t X hX ht =>
      hK ▸ usumList_bounded (List.forall_mem_cons.2 ⟨(hbd₁ X hX).mono_bdd,
        fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono_bdd⟩)
        (by rw [List.length_cons]; have := (hlen t).1; omega) (by omega)
    have hsS : ∀ t, BitSeq.Bounded (scaleSeq a j (usumB b (Ys t))) n (2 * K + 1) (e + 11 + 1) :=
      fun t => scaleAdd_bounded_scaleSeq haK (hS t) j
    have hS' : ∀ t, BitSeq.Bounded (usumB b ((Ys t).map (scaleSeq a j))) n (2 * K + 1)
        (e + 11 + 1) := fun t =>
      (hK ▸ usumList_bounded (hmap t) (by rw [List.length_map]; exact (hlen t).2.trans hmM)
        (by omega) : BitSeq.Bounded _ n K (e + 1 + 11)).mono le_rfl (by omega) (by omega)
    have hsX : ∀ X ∈ Ls, BitSeq.Bounded (scaleSeq a j X) n (2 * K + 1) (e + 11 + 1) :=
      fun X hX => scaleAdd_bounded_scaleSeq haK (hXK X hX) j
    /-- The invariant at $t\le m$ is $\mathrm{Inv}_t=(a\cdot2^j\cdot\mathrm{usum}_b(L_t)\equiv_n
    \mathrm{usum}_b(L'_t))$ ($2n$ sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (usumScaleLaw b a j Ls n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys t))) (usumB b ((Ys t).map (scaleSeq a j))) n
    have hline : ∀ t k, t ≤ k → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 42) _
        (BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys t)))
          (usumB b ((Ys t).map (scaleSeq a j))) n) := fun t k htk =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨t, htk, hS⟩) (hsS t) (hS' t)).mono_depth
    /-- Base: the empty sum $N$ is zero, so is its scaling, and two false formulas are
    equivalent: $a\cdot2^j\cdot N\equiv_nN$. -/
    have hN : BitSeq.Bounded (usumB b ([] : List (BitSeq V))) n K (e + 11) :=
      hK ▸ usumList_bounded (fun Z hZ => absurd hZ List.not_mem_nil) (Nat.zero_le _) (by omega)
    have hNz : DerivesEach H (e + 42) _ (BitSeq.zeroSeqs (usumB b ([] : List (BitSeq V))) 0 n) :=
      ((hNil V b n).apply_nil rfl).mono_depth
    have hsNz := hSZ H a j (usumB b ([] : List (BitSeq V))) n K (e + 11) (e + 42) _ haK.1 haK.2
      hN (by omega) hNz
    have h0 : DerivesEach H (e + 42) _ (Inv 0) :=
      (DerivesEach.eqSeqs (X := scaleSeq a j (usumB b ([] : List (BitSeq V))))
        (Y := usumB b ([] : List (BitSeq V))) fun i hi =>
        DerivesEach.iffSeqs_of_false (M := 2 * K + 1) (hsNz.zeroSeqs_bit (Nat.zero_le i) hi)
          (hNz.zeroSeqs_bit (Nat.zero_le i) hi)
          (bdd_mono (scaleAdd_bounded_scaleSeq haK hN j i hi)) (bdd_mono (hN i hi))).of_eq (by
        change _ = BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys 0)))
          (usumB b ((Ys 0).map (scaleSeq a j))) n
        simp only [hY0, List.map_nil])
    /-- Step ($t<m$, $L_{t+1}=(X,L_t)$), with $S=\mathrm{usum}_b(L_t)$: the congruence of
    scaling with the recurrence for $(X,L_t)$, the distributivity of scaling, the congruence of
    addition with the lines of $\mathrm{Inv}_t$, and the recurrence for
    $(a2^jX,L'_t)$, reversed:
    $a2^j\,\mathrm{usum}_b(X,L_t)\equiv a2^j(S+X)\equiv a2^jS+a2^jX\equiv
    \mathrm{usum}_b(L'_t)+a2^jX\equiv\mathrm{usum}_b(a2^jX,L'_t)$. -/
    have hstep' : ∀ t, ∀ X ∈ Ls, t < Ls.length →
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
          (BitSeq.eqSeqs (scaleSeq a j (usumB b (X :: Ys t)))
            (usumB b (scaleSeq a j X :: (Ys t).map (scaleSeq a j))) n) :=
      fun t X hX ht =>
      ((((hSC _ a j (usumB b (X :: Ys t)) (uadd (usumB b (Ys t)) X) n (uaddSize n K)
          (e + 11 + 7) (e + 42) _ (haK.1.trans (Nat.le_add_right _ _)) (by omega)
          (hS1 t X hX ht).lift_uadd (bounded_uadd_common (hS t) (hXK X hX)) (by omega)
          ((hUc _ b X (Ys t) n M₂ e hb (by have := (hlen t).1; omega)
            (by have := (hlen t).2; omega)
            (List.forall_mem_cons.2 ⟨(hbd₁ X hX).mono_bdd,
              fun Z hZ => (hbd₁ Z (hsub t Z hZ)).mono_bdd⟩)).mono_depth
            (d' := e + 42))).eqSeqs_trans
        ((hSA a j (usumB b (Ys t)) X n K (e + 11) haK.1 haK.2 (hS t)
          (hXK X hX)).apply_nil rfl).mono_depth).eqSeqs_trans
        (hG _ (scaleSeq a j (usumB b (Ys t))) (usumB b ((Ys t).map (scaleSeq a j)))
          (scaleSeq a j X) (scaleSeq a j X) n (2 * K + 1) (e + 11 + 1) (e + 42) _ _ (hsS t)
          (hS' t) (hsX X hX) (hsX X hX) (by omega) (hline t t le_rfl)
          (DerivesEach.eqSeqs_refl (hsX X hX)).mono_depth)).eqSeqs_trans
        ((hUc _ b (scaleSeq a j X) ((Ys t).map (scaleSeq a j)) n M₂ (e + 1) hb
          (by rw [List.length_map]; have := (hlen t).1; omega)
          (by rw [List.length_map]; have := (hlen t).2; omega)
          (List.forall_mem_cons.2 ⟨hsc X hX, hmap t⟩)).mono_depth (d' := e + 42)).eqSeqs_symm)
    have hstep : ∀ t < Ls.length,
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _ (Inv (t + 1)) := fun t ht => by
      obtain ⟨X, hX, heq⟩ := hYs t ht
      exact (hstep' t X hX ht).of_eq (by
        change _ = BitSeq.eqSeqs (scaleSeq a j (usumB b (Ys (t + 1))))
          (usumB b ((Ys (t + 1)).map (scaleSeq a j))) n
        simp only [heq, List.map_cons])
    /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $2n$ sequents per invariant;
    the conclusion is the last invariant. -/
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ Ls.length, S ∈ Inv j}) (e + 42) _
        (BitSeq.eqSeqs (scaleSeq a j (usumB b Ls)) (usumB b (Ls.map (scaleSeq a j))) n) :=
      (hline Ls.length Ls.length le_rfl).of_eq (by rw [hYm])
    have fin := DerivesEach.of_invariant Inv Ls.length (ℓ := 2 * n)
      (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by omega : Ls.length ≤ M₁)) _) _)
    subst hK hM₂
    exact fin'
  case hf => poly_bdd

/-! ### A zero sum without overflow -/

section EqZero

variable {V : Type u}

-- GENERAL:
@[blueprint "aux:arithimpl-mull-zeroseqs-of-top"
  (statement := /-- From $(X_i\Rightarrow)_{a\le i<n-1}$ (size $s_1$) and $X_{n-1}\Rightarrow$
    (size $s_2$): $(X_i\Rightarrow)_{a\le i<n}$ with size $s_1+s_2$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.zeroSeqs_of_top {hyps : Set (Sequent V)}
    {d s₁ s₂ a n : ℕ} {X : BitSeq V} (h : DerivesEach hyps d s₁ (BitSeq.zeroSeqs X a (n - 1)))
    (h₀ : Derives hyps d s₂ ([X (n - 1)] ⟹ [])) :
    DerivesEach hyps d (s₁ + s₂) (BitSeq.zeroSeqs X a n) :=
  DerivesEach.zeroSeqs fun i ha hb => by
    rcases Nat.lt_or_ge i (n - 1) with h' | h'
    · exact (h.zeroSeqs_bit ha h').mono_bounds le_rfl (Nat.le_add_right _ _)
    · have hi : i = n - 1 := by omega
      rw [hi]
      exact h₀.mono_bounds le_rfl (Nat.le_add_left _ _)

end EqZero

-- GENERAL:
-- HINT: [C] a fact about a chain of lists, by induction on `t` (`intro t`, `induction t`). No
-- HINT: template. Base: `Ys 0 = []` (`h0`), so `Z ∈ Ys 0` is impossible (`rw [h0] at hZ`, then
-- HINT: `List.not_mem_nil`). Step, for `t + 1 ≤ Xs.length`: `hs t (by omega)` gives `X` with
-- HINT: `Ys (t + 1) = X :: Ys t`; rewrite the membership `Z ∈ Ys (t + 1)` with it and split with
-- HINT: `List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l`. If `Z = X`, take `t' := t`. If `Z ∈ Ys t`,
-- HINT: the induction hypothesis (at `t ≤ Xs.length`) gives `t' < t`, hence `t' < t + 1`
-- HINT: (`Nat.lt_succ_of_lt`).
@[blueprint "aux:arithimpl-mull-chain-cover"
  (statement := /-- \emph{Every entry of a suffix is the head of a suffix.} Let $L$ be a list
    of length $m$ and $L_0=(),L_1,\dots$ lists with $L_{t+1}=(x,L_t)$ for some $x$ ($t<m$).
    Then for $t\le m$ every entry $z$ of $L_t$ satisfies $L_{t'+1}=(z,L_{t'})$ for some
    $t'<t$. -/)]
theorem usumEqZero_chain_cover {α : Type*} (Xs : List α) (Ys : ℕ → List α) (h0 : Ys 0 = [])
    (hs : ∀ t < Xs.length, ∃ X ∈ Xs, Ys (t + 1) = X :: Ys t) :
    ∀ t ≤ Xs.length, ∀ Z ∈ Ys t, ∃ t' < t, Ys (t' + 1) = Z :: Ys t' := by
  intro t
  induction t with
  | zero =>
    intro _ Z hZ
    rw [h0] at hZ
    exact absurd hZ (List.not_mem_nil)
  | succ t ih =>
    intro ht Z hZ
    obtain ⟨X, hX, hY⟩ := hs t (by omega)
    rw [hY, List.mem_cons] at hZ
    rcases hZ with rfl | hZ
    · exact ⟨t, Nat.lt_succ_self t, hY⟩
    · obtain ⟨t', ht', hY'⟩ := ih (by omega) Z hZ
      exact ⟨t', Nat.lt_succ_of_lt ht', hY'⟩

-- HINT: [C] a pure inequality over `ℕ` with `Nat.clog`. No template.
-- HINT: `Nat.clog_mono_right (b : ℕ) {n m : ℕ} (h : n ≤ m) : Nat.clog b n ≤ Nat.clog b m`
-- HINT: at `b := 2` and `m' + 1 ≤ m + 1` (from `hm`, e.g. `Nat.succ_le_succ hm`) gives
-- HINT: `Nat.clog 2 (m' + 1) ≤ Nat.clog 2 (m + 1)`; put it into the context with `have` and
-- HINT: finish with `omega` (the two `Nat.clog` terms are atoms for `omega`).
@[blueprint "aux:arithimpl-mull-eqzero-horizon"
  (statement := /-- If $W+\lceil\log_2(m+1)\rceil+3\le n$ and $m'\le m$, then
    $W+\lceil\log_2(m'+1)\rceil+3\le n$ (the horizon condition of the magnitude bound passes
    to shorter lists). -/)]
theorem usumEqZero_horizon {W m m' n : ℕ} (h : W + Nat.clog 2 (m + 1) + 3 ≤ n) (hm : m' ≤ m) :
    W + Nat.clog 2 (m' + 1) + 3 ≤ n := by
  have hmono : Nat.clog 2 (m' + 1) ≤ Nat.clog 2 (m + 1) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ hm)
  omega

-- PROOF (an unrolled induction from the whole list down). `m` the length of the list, `Ys t`
-- the list of its last `t` numbers (`exists_suffix_chain`); the invariant number `k` is
--   `Inv k := BitSeq.zeroSeqs (usumB b (Ys (m - k))) 0 n`  (`n` sequents);  `Inv 0` is a
-- hypothesis of the law. One position down (`Ys (t+1) = X :: Ys t`, `S := usumB b (Ys t)`):
--   `uadd S X ≡ₙ 0`                     `usumConsLaw_derivable` and the invariant for `t + 1`
--   `(S (n-1) ⟹)`                       `usumHighLaw_derivable` for the list `Ys t` at the
--        width `W`: its conclusion covers the positions from `W + ⌈log₂ (t' + 1)⌉ ≤ n - 1` on
--        (`t' ≤ m` the length of `Ys t`, `usumEqZero_horizon`); its hypotheses are hypotheses
--        of the law
--   `(X (n-1) ⟹)`                       a hypothesis of the law (`W ≤ n - 1`)
--   `S ≡_{n-1} 0`                       `uaddEqZeroLaw_derivable` at `(S, X)` and `n - 1`
--   `S ≡ₙ 0`                            with `(S (n-1) ⟹)`: the invariant for `t`
--   `X ≡_{n-1} 0`                       `uaddCommLaw_derivable`, then `uaddEqZeroLaw_derivable`
--        at `(X, S)`; with `(X (n-1) ⟹)` this is `X ≡ₙ 0`: the `n` conclusions for `X`.
-- Every number of the list is the head of some suffix (`usumEqZero_chain_cover`), so the
-- conclusions of the law are derived after the induction, each from one invariant.
-- Depth: `usumHighLaw` (`e + 46`); the recurrence (`e + 38`); the laws of addition at operands
-- of depth `e + 11` (`e + 26`).
@[blueprint "lem:arith-mul-usumeqzero-derivable"
  (statement := /-- \emph{The summands of a zero sum are zero, in PTK:} for $b\ge1$, a list of
    $m\le2^b$ bit sequences that are $(n+2b,M,e)$-bounded and
    $W+\lceil\log_2(m+1)\rceil+3\le n$, the law
    $\mathrm{usum}_b(\vec X)\equiv_n\underline0,\ (X^{(t)}_i\Rightarrow)\ (W\le i<n)\vdash
    X^{(t)}\equiv_n\underline0$ is derivable with depth $e+48$ and size
    $c\,((n+m+2^b+1)(M+1))^c$. -/)]
theorem usumEqZeroLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b : ℕ) (Xs : List (BitSeq V))
    (W n M e : ℕ), 1 ≤ b → Xs.length ≤ 2 ^ b → W + Nat.clog 2 (Xs.length + 1) + 3 ≤ n →
      (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
      (usumEqZeroLaw b Xs W n).Derivable (e + 48)
        (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumList_cons_derivesEach.{u}
  obtain ⟨c₂, hHi⟩ := usumHighLaw_derivable.{u}
  obtain ⟨c₃, hEz⟩ := uaddEqZeroLaw_derivable.{u}
  obtain ⟨c₄, hCm⟩ := uaddCommLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b Xs W n M e hb hmb hWn hbd =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. The lists $L_t$
    of the last $t$ numbers ($t\le m$): $L_0=()$, $L_{t+1}=(X,L_t)$, $L_m$ is the whole list;
    every number of the list is the head $X$ of some $L_{t+1}$. The sums
    $S_t=\mathrm{usum}_b(L_t)$ and the numbers are $(n,K,e+11)$-bounded with
    $K=\mathrm{usumListSize}(n,M_1)$. The horizon satisfies $n\ge3$, and
    $W+\lceil\log_2(|L_t|+1)\rceil\le n-1$ for every $t$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    obtain ⟨K, hK⟩ : ∃ K, K = usumListSize n M₁ := ⟨_, rfl⟩
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain Xs
    have hcov := usumEqZero_chain_cover Xs Ys hY0 hYs
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hmM : Xs.length ≤ M₁ := by omega
    have hn1 : n - 1 + 1 = n := by omega
    have hhor : ∀ t, W + Nat.clog 2 ((Ys t).length + 1) + 3 ≤ n := fun t =>
      usumEqZero_horizon hWn (hlen t).2
    have hbd₁ : ∀ Z ∈ Xs, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ => (hbd Z hZ).mono_bdd
    have hS : ∀ t, BitSeq.Bounded (usumB b (Ys t)) n K (e + 11) := fun t =>
      hK ▸ usumList_bounded (fun Z hZ => hbd₁ Z (hsub t Z hZ)) ((hlen t).2.trans hmM) (by omega)
    have hXK : ∀ X ∈ Xs, BitSeq.Bounded X n K (e + 11) := fun X hX =>
      hK ▸ usumList_entry_bounded (hbd₁ X hX)
    /-- The induction runs \emph{downwards} from the whole list: the invariant number $k$ is
    $\mathrm{Inv}_k=((S_{m-k})_i\Rightarrow)_{i<n}$ ($n$ sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (usumEqZeroLaw b Xs W n).hyps}
    let Inv : ℕ → List (Sequent V) := fun k =>
      BitSeq.zeroSeqs (usumB b (Ys (Xs.length - k))) 0 n
    have hline : ∀ t k, t ≤ Xs.length → Xs.length - t ≤ k →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.zeroSeqs (usumB b (Ys t)) 0 n) := fun t k ht hk =>
      (DerivesEach.zeroSeqs_of_hyps (fun P hP => Or.inr ⟨Xs.length - t, hk, by
          change P ∈ BitSeq.zeroSeqs (usumB b (Ys (Xs.length - (Xs.length - t)))) 0 n
          rw [Nat.sub_sub_self ht]
          exact hP⟩) (fun i _ hi => hS t i hi)).mono_depth
    /-- The hypotheses of the law for a number $X$ of the list: $X_i\Rightarrow$,
    $W\le i<n$. -/
    have hXW : ∀ k, ∀ X ∈ Xs, DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) (M₁ + 1)
        (BitSeq.zeroSeqs X W n) := fun k X hX =>
      (DerivesEach.zeroSeqs_of_hyps
        (fun P hP => Or.inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨X, hX, hP⟩)))
        (fun i _ hi => hbd₁ X hX i (by omega))).mono_depth
    /-- One position down ($t<m$, $L_{t+1}=(X,L_t)$, $S=S_t$), from the invariant for
    $L_{t+1}$: the recurrence gives $S+X\equiv_n\underline0$; the top bit $S_{n-1}$ is false by
    the magnitude bound for $L_t$, and $X_{n-1}$ by a hypothesis of the law; so the law of zero
    sums at the horizon $n-1$ gives $S\equiv_{n-1}\underline0$, and, after commutativity,
    $X\equiv_{n-1}\underline0$; with the two top bits: $S\equiv_n\underline0$ and
    $X\equiv_n\underline0$. -/
    have hdown : ∀ t k, ∀ X ∈ Xs, t < Xs.length → Ys (t + 1) = X :: Ys t →
        Xs.length - (t + 1) ≤ k →
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.zeroSeqs (usumB b (Ys t)) 0 n ++ BitSeq.zeroSeqs X 0 n) :=
      fun t k X hX ht heq hk => by
      have hI : DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.zeroSeqs (usumB b (X :: Ys t)) 0 n) :=
        (hline (t + 1) k ht hk).of_eq (by rw [heq])
      have r1 : DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.eqSeqs (usumB b (X :: Ys t)) (uadd (usumB b (Ys t)) X) n) :=
        (hUc _ b X (Ys t) n M₁ e hb (by have := (hlen t).1; omega)
          (by have := (hlen t).2; omega)
          (List.forall_mem_cons.2 ⟨hbd₁ X hX, fun Z hZ => hbd₁ Z (hsub t Z hZ)⟩)).mono_depth
      have z1 : DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.zeroSeqs (uadd (usumB b (Ys t)) X) 0 n) :=
        r1.eqSeqs_symm.zeroSeqs_of_eqSeqs_zeroSeqs hI
      have high : DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.zeroSeqs (usumB b (Ys t)) (W + Nat.clog 2 ((Ys t).length + 1)) n) :=
        ((hHi b (Ys t) W n M₁ e hb (by have := (hlen t).2; omega) (hhor t)
          (fun Z hZ => hbd₁ Z (hsub t Z hZ))).of_le (d' := e + 48) (by omega)
          (polyBound_mono (n' := M₁) (by have := (hlen t).2; omega) le_rfl)).apply
          (r := M₁ * n) le_rfl
          ((usumHighLaw_hyps_length_le b (Ys t) W n).trans
            (Nat.mul_le_mul_right n ((hlen t).2.trans hmM)))
          (fun P hP => by
            obtain ⟨Z, hZ, hP'⟩ := List.mem_flatMap.1 hP
            exact hXW k Z (hsub t Z hZ) P hP')
      have Stop : Derives (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          ([usumB b (Ys t) (n - 1)] ⟹ []) :=
        high.zeroSeqs_bit (by have := hhor t; omega) (by omega)
      have Xtop : Derives (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _ ([X (n - 1)] ⟹ []) :=
        (hXW k X hX).zeroSeqs_bit (by omega) (by omega)
      have e4 : DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.zeroSeqs (usumB b (Ys t)) 0 (n - 1)) :=
        ((hEz (usumB b (Ys t)) X (n - 1) K (e + 11) ((hS t).mono hn1.le le_rfl le_rfl)
          ((hXK X hX).mono hn1.le le_rfl le_rfl)).of_le (d' := e + 48) (by omega)
          (polyBound_mono (n' := n) (Nat.sub_le n 1) le_rfl)).apply (r := n + 3) le_rfl
          ((length_uaddEqZeroLaw_hyps _ _ (n - 1)).trans (by omega))
          ((z1.of_eq (by rw [hn1])).append (DerivesEach.cons Stop (DerivesEach.single Xtop)))
      have z2 : DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.zeroSeqs (uadd X (usumB b (Ys t))) 0 n) :=
        (((hCm X (usumB b (Ys t)) n K (e + 11) (hXK X hX) (hS t)).apply_nil rfl).mono_depth
          (d' := e + 48)).zeroSeqs_of_eqSeqs_zeroSeqs z1
      have e6 : DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _
          (BitSeq.zeroSeqs X 0 (n - 1)) :=
        ((hEz X (usumB b (Ys t)) (n - 1) K (e + 11) ((hXK X hX).mono hn1.le le_rfl le_rfl)
          ((hS t).mono hn1.le le_rfl le_rfl)).of_le (d' := e + 48) (by omega)
          (polyBound_mono (n' := n) (Nat.sub_le n 1) le_rfl)).apply (r := n + 3) le_rfl
          ((length_uaddEqZeroLaw_hyps _ _ (n - 1)).trans (by omega))
          ((z2.of_eq (by rw [hn1])).append (DerivesEach.cons Xtop (DerivesEach.single Stop)))
      exact (e4.zeroSeqs_of_top Stop).append (e6.zeroSeqs_of_top Xtop)
    /-- Base: $\mathrm{Inv}_0$ is the hypothesis $\mathrm{usum}_b(\vec X)\equiv_n\underline0$
    of the law. -/
    have h0 : DerivesEach H (e + 48) _ (Inv 0) :=
      ((DerivesEach.zeroSeqs_of_hyps (hyps := H) (X := usumB b (Ys Xs.length))
        (fun P hP => List.mem_append_left _ (by rw [hYm] at hP; exact hP))
        (fun i _ hi => hS Xs.length i hi)).mono_depth (d' := e + 48)).of_eq (by
        change _ = BitSeq.zeroSeqs (usumB b (Ys (Xs.length - 0))) 0 n
        rw [Nat.sub_zero])
    /-- Step ($k<m$): $\mathrm{Inv}_{k+1}$ is the first half of one position down at
    $t=m-(k+1)$. -/
    have hstep : ∀ k < Xs.length,
        DerivesEach (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 48) _ (Inv (k + 1)) := fun k hk => by
      obtain ⟨X, hX, heq⟩ := hYs (Xs.length - (k + 1)) (by omega)
      exact (hdown (Xs.length - (k + 1)) k X hX (by omega) heq (by omega)).left
    /-- Conclusions: every number $X$ of the list is the head of some $L_{t+1}$, and
    $X\equiv_n\underline0$ is the second half of one position down at $t$. -/
    have hconcl : DerivesEach (H ∪ {P | ∃ j ≤ Xs.length, P ∈ Inv j}) (e + 48) _
        (Xs.flatMap fun X => BitSeq.zeroSeqs X 0 n) := fun P hP => by
      obtain ⟨X, hX, hP'⟩ := List.mem_flatMap.1 hP
      obtain ⟨t, ht, heq⟩ := hcov Xs.length le_rfl X (by rw [hYm]; exact hX)
      exact (hdown t Xs.length X hX ht heq (Nat.sub_le _ _)).right P hP'
    /-- Assembly: the unrolled induction over $k=0,\dots,m$ with $n$ sequents per
    invariant. -/
    have fin := DerivesEach.of_invariant Inv Xs.length (ℓ := n)
      (fun t _ => (BitSeq.length_zeroSeqs _ _ _).le) h0 hstep hconcl
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hmM) _) _)
    subst hK
    exact fin'
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
