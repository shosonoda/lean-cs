import TC0SubExp.ArithImpl.SumLawsCount

/-!
# The iterated-addition package: windows and the unsigned iterated sum

Theorem module, second of three (`SumLawsCount` ← `SumLawsUnsigned` ← `SumLaws`): the
derivability statements of the nine laws of `TC0SubExp.ArithImpl.SumLawDefs` about the
windows and about the unsigned iterated sum `usumB`. All nine are proved (no `sorry`), from
the statements of `TC0SubExp.ArithImpl.SumLawsCount`. Nine small lemmas of kind (ii) (sizes,
depths, lengths, one inequality; listed below) were left as holes with `-- HINT:` lines and
filled by the fill pipeline.

Windows:

6. `uaddSplitLaw_derivable`: without a carry into position `a`, addition splits at `a` (an
   unrolled induction over the positions; the invariant says that the carries of the sum and
   of the sum of the shifted operands are equivalent);
7. `maskSplitLaw_derivable`: a number is the sum of its even and of its odd blocks;
8. `winCatConsLaw_derivable`: one more number, window by window (an unrolled induction over
   the windows with the invariant "no carry into the window", from `tallyAddLaw` of
   `TC0SubExp.ArithImpl.SumLawsCount` and 6).

The unsigned iterated sum:

9. `usumNilLaw_derivable`: the empty sum is zero;
10. `usumConsLaw_derivable`: the **unsigned recurrence**
    `usum_b (X :: Xs) ≡ₙ usum_b Xs + X` (8 for both parities, 7, and the interchange law of
    addition);
11. `usumBlockLaw_derivable`: **independence of the block length** (the block length of the
    template depends on `m`): an unrolled induction over the numbers, from 10;
12. `uaddComplLaw_derivable`: `X + (2^B − 1 − X) ≡ₙ 2^B − 1`;
13. `uaddHighCancelLaw_derivable`: a summand of a small sum is small (a downward induction
    over the positions);
14. `usumHighLaw_derivable`: the **magnitude bound** (the output width is exact): an unrolled
    induction over the numbers with the slack constants `c_t = (m − t)(2^B − 1)`; its step is
    `usumHigh_step_derivesEach`, from 10 and from laws of addition only (12, 13, `ofNatAddLaw`).

The construction enters the proofs of the next file only through 9, 10, 11 and 14. The laws 6,
7, 12, 13 are laws of unsigned addition that the addition package did not need. The laws 7 and
12 are two instances of one statement, `uaddDisjoint_derivesEach`: if at every position the
bits of two operands are not both true, their sum is their bitwise disjunction and no carry
occurs.

## Form of the statements

As in `TC0SubExp.ArithImpl.AddLawsUnsigned`: operands whose formulas have size `≤ M` and depth
`≤ e`; a law is derivable with depth `e + K` (`K` an explicit constant of the law, with a
margin of at least `2` over the derivation) and size `c · ((N + 1)(M + 1))^c` for a constant
`c` of the law, where `N` is the sum of the horizon `n`, of the number `m` of operands and of
`2^b` for the block length `b`. A list `As` of formulas is bounded by
`∀ A ∈ As, A.size ≤ M ∧ A.depth ≤ e`; the bit sequences of a list `Xs` are bounded up to the
position `n + 2 b` (the tally of a block reads the whole block). Side conditions on the
parameters (`ℓ + 2^b ≤ 2^(2b)`, `m + 1 ≤ 2^b`, `ξ < 2^b`, …) are hypotheses of the statements;
without them the laws are not valid (negative controls in `SumTest`).

The depths of the derivations: 6: `e + 12`; 7 and 12: `e + 13`; 13: `e + 12`; 8: `e + 22`;
9: `16`; 10: `e + 36`; 11: `e + 38`; 14: `e + 43`.

## Method

The recipe of the module docstring of `TC0SubExp.ArithImpl.LawCalc`. In the laws 10, 11 and 14
the size is a function of the horizon `n` and of `M₁ = M + N` (`PolyBdd.elim_le`): the horizon
of every law that is used stays `n`, and the other parameters are bounded by `M₁`. The
unrolled inductions over the numbers run over the lists of the last `t` numbers
(`exists_suffix_chain`). Equalities of formulas (the bits in a window, constant bits) are used
through `DerivesEach.iffSeqs_congr`, `Derives.zero_congr`, `DerivesEach.of_eq`.

Helpers of general use that are missing from `LawCalc` are marked `-- GENERAL:`.

## Lemmas filled by the fill pipeline

Nine lemmas of kind (ii) were proved by the fill pipeline from `-- HINT:` lines that name a
template (a proved lemma of the same shape above it) and state the lemmas to use:
`uaddSplitBit_atoms`, `uaddDisjointBit_atoms`, `uaddHighCancelStep_atoms` (bounds of the atoms
of a step; template `uaddSplitStep_atoms`), `bounded_compl`, `bounded_ofNat` (template
`bounded_blockMask`), `bounded_usumB` (template `bounded_winCat_wlist`),
`winCatCons_tally_le` (template `winCatCons_length_le`), `length_uaddComplLaw_hyps`,
`length_uaddHighCancelLaw_hyps` (template `length_zeroSeqs_append_le`).

Every law is tested for validity on all assignments for small parameters in
`TC0SubExp.ArithImpl.SumTest`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### General helpers -/

section General

variable {V : Type u}

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-each-of-eq"
  (statement := /-- Derivability of each sequent of a list is transported along an equality of
    lists of sequents (the bounds are unchanged). -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.of_eq {hyps : Set (Sequent V)} {d s : ℕ}
    {Ps Qs : List (Sequent V)} (h : DerivesEach hyps d s Ps) (e : Ps = Qs) :
    DerivesEach hyps d s Qs :=
  e ▸ h

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-derives-of-eq"
  (statement := /-- Derivability of a sequent is transported along an equality of sequents
    (the bounds are unchanged). -/)]
theorem _root_.TC0SubExp.PTK.Derives.of_eq {hyps : Set (Sequent V)} {d s : ℕ}
    {P Q : Sequent V} (h : Derives hyps d s P) (e : P = Q) : Derives hyps d s Q :=
  e ▸ h

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-carrysize-mono"
  (statement := /-- $\mathrm{carrySize}(n,M)\le\mathrm{carrySize}(n',M)$ for $n\le n'$. -/)]
theorem carrySize_mono_left {n n' : ℕ} (h : n ≤ n') (M : ℕ) :
    carrySize n M ≤ carrySize n' M := by
  unfold carrySize
  exact Nat.add_le_add_right (Nat.mul_le_mul h (Nat.mul_le_mul_right _ h)) 1

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-bounded-shift"
  (statement := /-- If $X$ is $(n,M,e)$-bounded and $a+w\le n$, the shifted sequence
    $(X_a,X_{a+1},\dots)$ is $(w,M,e)$-bounded. -/)]
theorem bounded_shift {X : BitSeq V} {a w n M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (h : a + w ≤ n) : BitSeq.Bounded (BitSeq.shift a X) w M e :=
  fun j hj => hX (a + j) (by omega)

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-carry-shift-bdd"
  (statement := /-- For $(n,M,e)$-bounded $P,R$ and $a+j\le n$: the carry into position $j$
    of the shifted sequences $(P_a,\dots)$, $(R_a,\dots)$ has size
    $\le\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem size_depth_carry_shift_le {P R : BitSeq V} {a n M e j : ℕ}
    (hP : BitSeq.Bounded P n M e) (hR : BitSeq.Bounded R n M e) (hj : a + j ≤ n) :
    (carry (BitSeq.shift a P) (BitSeq.shift a R) j).size ≤ carrySize n M ∧
      (carry (BitSeq.shift a P) (BitSeq.shift a R) j).depth ≤ e + 3 :=
  bdd_mono (size_depth_carry_le (bounded_shift hP hj) (bounded_shift hR hj) le_rfl)
    (carrySize_mono_left (by omega) M)

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-iffseqs-congr"
  (statement := /-- The sequents of $F\Leftrightarrow G$ depend on the formulas only: if
    $F=F'$ and $G=G'$ as formulas, $F\Leftrightarrow G$ gives $F'\Leftrightarrow G'$ within the
    same bounds. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.iffSeqs_congr {hyps : Set (Sequent V)} {d s : ℕ}
    {F G F' G' : Formula V} (h : DerivesEach hyps d s (Formula.iffSeqs F G)) (hF : F = F')
    (hG : G = G') : DerivesEach hyps d s (Formula.iffSeqs F' G') :=
  hF ▸ hG ▸ h

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-zero-congr"
  (statement := /-- If $A=A'$ as formulas, $A\Rightarrow$ gives $A'\Rightarrow$ within the
    same bounds. -/)]
theorem _root_.TC0SubExp.PTK.Derives.zero_congr {hyps : Set (Sequent V)} {d s : ℕ}
    {A A' : Formula V} (h : Derives hyps d s ([A] ⟹ [])) (e : A = A') :
    Derives hyps d s ([A'] ⟹ []) :=
  e ▸ h

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-polybdd-elim-le"
  (statement := /-- \emph{From a size function to the constant of a statement with several
    parameters.} If $f$ is polynomially bounded, there is $c$ with
    $f(n,M_1)\le c\,((N+1)(M+1))^c$ whenever $n\le N$ and $M_1\le M+N$; to prove a statement
    $P$ it suffices to prove it from such a bound. (For the laws of iterated addition: the
    size of the derivation is a function of the horizon $n$ and of $M_1=M+N$, where
    $N=n+m+2^b$ is the sum of the horizon and of the other parameters.) -/)]
theorem PolyBdd.elim_le {f : ℕ → ℕ → ℕ} {P : Prop} (hf : PolyBdd f)
    (hP : ∀ c : ℕ, (∀ n N M M₁ : ℕ, n ≤ N → M₁ ≤ M + N →
      f n M₁ ≤ c * ((N + 1) * (M + 1)) ^ c) → P) : P := by
  obtain ⟨c, hc⟩ := hf
  refine hP (2 * c) fun n N M M₁ hn hM => (hc n M₁).trans ?_
  have h1 : (n + 1) * (M₁ + 1) ≤ ((N + 1) * (M + 1)) ^ 2 := by
    have a1 : n + 1 ≤ (N + 1) * (M + 1) :=
      (Nat.succ_le_succ hn).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
    have a2 : M₁ + 1 ≤ (N + 1) * (M + 1) := by
      have e : (N + 1) * (M + 1) = N * M + N + M + 1 := by ring
      omega
    rw [sq]
    exact Nat.mul_le_mul a1 a2
  calc c * ((n + 1) * (M₁ + 1)) ^ c ≤ c * (((N + 1) * (M + 1)) ^ 2) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 c)
    _ = c * ((N + 1) * (M + 1)) ^ (2 * c) := by rw [← pow_mul]
    _ ≤ 2 * c * ((N + 1) * (M + 1)) ^ (2 * c) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left c (by omega))

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-suffix-chain"
  (statement := /-- \emph{The suffixes of a list.} For a list $L$ of length $m$ there are
    lists $L_0,L_1,\dots$ with $L_0=()$, $L_m=L$, $L_{t+1}=(x,L_t)$ for some entry $x$ of $L$
    ($t<m$), all entries of $L_t$ are entries of $L$, and $L_t$ has at most $t$ and at most
    $m$ entries: $L_t$ is the list of the last $t$ entries. (The unrolled inductions over the
    numbers of an iterated sum run over these lists.) -/)]
theorem exists_suffix_chain {α : Type*} (Xs : List α) :
    ∃ Ys : ℕ → List α, Ys 0 = [] ∧ Ys Xs.length = Xs ∧
      (∀ t < Xs.length, ∃ X ∈ Xs, Ys (t + 1) = X :: Ys t) ∧
      (∀ t, ∀ Z ∈ Ys t, Z ∈ Xs) ∧ (∀ t, (Ys t).length ≤ t ∧ (Ys t).length ≤ Xs.length) := by
  refine ⟨fun t => Xs.drop (Xs.length - t), by simp, by simp, ?_, ?_, ?_⟩
  · intro t ht
    have h : Xs.length - (t + 1) < Xs.length := by omega
    refine ⟨Xs[Xs.length - (t + 1)], List.getElem_mem h, ?_⟩
    have e : Xs.length - t = Xs.length - (t + 1) + 1 := by omega
    change Xs.drop (Xs.length - (t + 1)) = _ :: Xs.drop (Xs.length - t)
    rw [e]
    exact List.drop_eq_getElem_cons h
  · intro t Z hZ
    exact List.mem_of_mem_drop hZ
  · intro t
    simp only [List.length_drop]
    omega

end General

/-! ### Addition splits at a position without carry -/

section Split

variable {V : Type u}

/-- The step of the splitting law: from the two carry recurrences (the same bits `p`, `r`, the
carries `c`, `c'` of the whole sum and of the sum of the shifted operands) and the invariant
`c ⟺ c'` conclude the invariant `u ⟺ u'` at the next position. -/
@[blueprint "aux:arithimpl-sumu-splitsteplaw"
  (statement := /-- The law $u\Leftrightarrow\mathrm{maj}(p,r,c),\
    u'\Leftrightarrow\mathrm{maj}(p,r,c'),\ c\Leftrightarrow c'\vdash u\Leftrightarrow u'$ over
    six formulas. -/)]
def uaddSplitStepLaw (p r c c' u u' : Formula V) : Law V where
  hyps := Formula.iffSeqs u (maj3 p r c) ++ Formula.iffSeqs u' (maj3 p r c') ++
    Formula.iffSeqs c c'
  concl := Formula.iffSeqs u u'

/-- The bits of the splitting law at one position: from `c ⟺ c'` conclude
`p ⊕ r ⊕ c ⟺ p ⊕ r ⊕ c'`. -/
@[blueprint "aux:arithimpl-sumu-splitbitlaw"
  (statement := /-- The law $c\Leftrightarrow c'\vdash p\oplus r\oplus c\Leftrightarrow
    p\oplus r\oplus c'$ over four formulas. -/)]
def uaddSplitBitLaw (p r c c' : Formula V) : Law V where
  hyps := Formula.iffSeqs c c'
  concl := Formula.iffSeqs (xor3 p r c) (xor3 p r c')

@[blueprint "aux:arithimpl-sumu-splitsteplaw-valid"
  (statement := /-- The step law of the splitting law is valid over six atoms. -/)]
theorem uaddSplitStepLaw_valid :
    (uaddSplitStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-splitbitlaw-valid"
  (statement := /-- The bit law of the splitting law is valid over four atoms. -/)]
theorem uaddSplitBitLaw_valid :
    (uaddSplitBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-splitsteplaw-subst"
  (statement := /-- The step law of the splitting law at $p,r,c,c',u,u'$ is the instance of
    the abstract law under the substitution of these formulas for the atoms $0,\dots,5$. -/)]
theorem uaddSplitStepLaw_subst (p r c c' u u' : Formula V) :
    (uaddSplitStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).subst
      ![p, r, c, c', u, u'] = uaddSplitStepLaw p r c c' u u' := rfl

@[blueprint "aux:arithimpl-sumu-splitbitlaw-subst"
  (statement := /-- The bit law of the splitting law at $p,r,c,c'$ is the instance of the
    abstract law. -/)]
theorem uaddSplitBitLaw_subst (p r c c' : Formula V) :
    (uaddSplitBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![p, r, c, c'] =
      uaddSplitBitLaw p r c c' := rfl

@[blueprint "aux:arithimpl-sumu-splitstep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $P,R$, the shifted sequences $P'=(P_a,\dots)$,
    $R'=(R_a,\dots)$ and $a+j<n$: the six formulas $P_{a+j}$, $R_{a+j}$, $C_{a+j}(P,R)$,
    $C_j(P',R')$, $C_{a+j+1}(P,R)$, $C_{j+1}(P',R')$ have size
    $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem uaddSplitStep_atoms {P R : BitSeq V} {a n M e j : ℕ} (hP : BitSeq.Bounded P n M e)
    (hR : BitSeq.Bounded R n M e) (hj : a + j < n) :
    ∀ v, (![P (a + j), R (a + j), carry P R (a + j),
        carry (BitSeq.shift a P) (BitSeq.shift a R) j, carry P R (a + j + 1),
        carry (BitSeq.shift a P) (BitSeq.shift a R) (j + 1)] v).size ≤ M + carrySize n M ∧
      (![P (a + j), R (a + j), carry P R (a + j),
        carry (BitSeq.shift a P) (BitSeq.shift a R) j, carry P R (a + j + 1),
        carry (BitSeq.shift a P) (BitSeq.shift a R) (j + 1)] v).depth ≤ e + 3 :=
  bdd_vecCons (bdd_mono (hP (a + j) hj)) <| bdd_vecCons (bdd_mono (hR (a + j) hj)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hP hR hj.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_shift_le hP hR hj.le)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hP hR hj)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_shift_le hP hR (j := j + 1) hj)) bdd_vecEmpty

-- HINT: same shape as `uaddSplitStep_atoms` directly above: one `bdd_vecCons (bdd_mono h) <| …`
-- HINT: per entry of the vector, closed by `bdd_vecEmpty`; here the vector has only the first
-- HINT: four entries of that lemma, with the same four bounds: `hP (a + j) hj`, `hR (a + j) hj`,
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3`
-- HINT: (with `hj.le`), and `size_depth_carry_shift_le` above.
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) : A.size ≤ M' ∧ A.depth ≤ e'` proves its side
-- HINT: conditions `M ≤ M'` and `e ≤ e'` by `omega`.
@[blueprint "aux:arithimpl-sumu-splitbit-atoms"
  (statement := /-- For $(n,M,e)$-bounded $P,R$, the shifted sequences $P'$, $R'$ and
    $a+j<n$: the four formulas $P_{a+j}$, $R_{a+j}$, $C_{a+j}(P,R)$, $C_j(P',R')$ have size
    $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem uaddSplitBit_atoms {P R : BitSeq V} {a n M e j : ℕ} (hP : BitSeq.Bounded P n M e)
    (hR : BitSeq.Bounded R n M e) (hj : a + j < n) :
    ∀ v, (![P (a + j), R (a + j), carry P R (a + j),
        carry (BitSeq.shift a P) (BitSeq.shift a R) j] v).size ≤ M + carrySize n M ∧
      (![P (a + j), R (a + j), carry P R (a + j),
        carry (BitSeq.shift a P) (BitSeq.shift a R) j] v).depth ≤ e + 3 := by
  intro v
  fin_cases v <;>
    simp only [Fin.zero_eta] <;>
    first
      | exact bdd_mono (hP (a + j) hj)
      | exact bdd_mono (hR (a + j) hj)
      | exact bdd_mono (size_depth_carry_le hP hR hj.le)
      | exact bdd_mono (size_depth_carry_shift_le hP hR hj.le)

end Split

/-! ### Windows -/

-- PROOF (the model induction of `uaddCommLaw_derivable`). `P' := shift a P`, `R' := shift a R`.
-- Invariant `Inv j := Formula.iffSeqs (carry P R (a + j)) (carry P' R' j)`, `j ≤ w`.
-- Base: `carry P R a ⟹` (the hypothesis of the law) and `carry P' R' 0 = Formula.or []`: two
-- false formulas are equivalent. Step: the two carry recurrences and `uaddSplitStepLaw`
-- (6 atoms). Bits: `uaddSplitBitLaw` (4 atoms). `Inv w` is the second conclusion.
@[blueprint "lem:arith-sum-uaddsplit-derivable"
  (statement := /-- \emph{Addition splits at a position without carry, in PTK:} the law
    $(C_a(P,R)\Rightarrow)\vdash(S_a,S_{a+1},\dots)\equiv_wP'+R',\
    C_{a+w}(P,R)\Leftrightarrow C_w(P',R')$ is derivable with depth $e+15$ and size
    $c\,((a+w+1)(M+1))^c$, for $(a+w,M,e)$-bounded operands. -/)]
theorem uaddSplitLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (P R : BitSeq V) (a w M e : ℕ),
    BitSeq.Bounded P (a + w) M e → BitSeq.Bounded R (a + w) M e →
      (uaddSplitLaw P R a w).Derivable (e + 15) (c * ((a + w + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hRec⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} P R a w M e hP hR => ?main⟩
  case main =>
    /-- The horizon is $n=a+w$; all sizes are expressed in $n$ and $M$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = a + w := ⟨_, rfl⟩
    rw [← hn] at hP hR ⊢
    refine Law.Derivable.of_le ?core le_rfl (hc n M)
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
        DerivesEach (H ∪ {S | ∃ i ≤ k, S ∈ Inv i}) (e + 15) _ (Inv j) := fun j k hjk hk =>
      (DerivesEach.iffSeqs_of_hyps (fun S hS => Or.inr ⟨j, hjk, hS⟩)
        (size_depth_carry_le hP hR (by omega : a + j ≤ n))
        (size_depth_carry_shift_le hP hR (by omega : a + j ≤ n))).mono_depth
    /-- Base: $C_a(P,R)\Rightarrow$ is the hypothesis of the law and $C_0(P',R')$ is the
    empty disjunction: two false formulas are equivalent. -/
    have h0 : DerivesEach H (e + 15) _ (Inv 0) :=
      DerivesEach.iffSeqs_of_false (M := carrySize n M)
        (derives_zero_of_hyp (List.mem_singleton_self _)
          (size_depth_carry_le hP hR (by omega : a ≤ n))).mono_depth
        (carry_zero_derives (BitSeq.shift a P) (BitSeq.shift a R)).mono_depth
        (bdd_mono (size_depth_carry_le hP hR (by omega : a ≤ n)))
        (bdd_mono (size_depth_carry_shift_le hP hR (by omega : a + 0 ≤ n)))
    /-- Step ($j<w$): the step law at $p=P_{a+j}$, $r=R_{a+j}$, $c=C_{a+j}(P,R)$,
    $c'=C_j(P',R')$, $u=C_{a+j+1}(P,R)$, $u'=C_{j+1}(P',R')$; its hypotheses are the carry
    recurrences of $P,R$ at $a+j$ and of $P',R'$ at $j$ and the lines of $\mathrm{Inv}_j$. -/
    have hstep : ∀ j < w,
        DerivesEach (H ∪ {S | ∃ i ≤ j, S ∈ Inv i}) (e + 15) _ (Inv (j + 1)) := fun j hj =>
      Law.step_of_abstract _ uaddSplitStepLaw_valid (k := 3) (by decide) _
        (uaddSplitStepLaw_subst (P (a + j)) (R (a + j)) (carry P R (a + j))
          (carry (BitSeq.shift a P) (BitSeq.shift a R) j) (carry P R (a + j + 1))
          (carry (BitSeq.shift a P) (BitSeq.shift a R) (j + 1)))
        (uaddSplitStep_atoms hP hR (by omega : a + j < n)) (by omega)
        (((hRec _ P R n M e (a + j) hP hR (by omega)).mono_depth.append
          ((hRec _ (BitSeq.shift a P) (BitSeq.shift a R) w M e j hP' hR' hj).mono_bounds
            (by omega) (polyBound_mono hw le_rfl))).append (hline j j le_rfl hj.le))
    /-- Bits ($j<w$): the bit law gives $(P+R)_{a+j}\Leftrightarrow(P'+R')_j$ from the lines
    of $\mathrm{Inv}_j$. -/
    have hbits : DerivesEach (H ∪ {S | ∃ i ≤ w, S ∈ Inv i}) (e + 15) _
        (BitSeq.eqSeqs (BitSeq.shift a (uadd P R))
          (uadd (BitSeq.shift a P) (BitSeq.shift a R)) w) :=
      DerivesEach.eqSeqs fun j hj =>
        Law.step_of_abstract _ uaddSplitBitLaw_valid (k := 6) (by decide) _
          (uaddSplitBitLaw_subst (P (a + j)) (R (a + j)) (carry P R (a + j))
            (carry (BitSeq.shift a P) (BitSeq.shift a R) j))
          (uaddSplitBit_atoms hP hR (by omega : a + j < n)) (by omega)
          (hline j w hj.le le_rfl)
    /-- Assembly: the unrolled induction over $j=0,\dots,w$ with two sequents per invariant;
    the second conclusion is the last invariant. The number $w$ of steps is at most $n$. -/
    have fin := DerivesEach.of_invariant Inv w (ℓ := 2) (fun _ _ => le_rfl) h0 hstep
      (hbits.append (hline w w le_rfl le_rfl))
    have fin' := fin.mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _) _)
    exact fin'
  case hf => poly_bdd

/-! ### Addition of operands with disjoint supports

The laws `maskSplitLaw` and `uaddComplLaw` are instances of one statement: if at every position
the bits `P_i`, `Q_i` are not both true and `Z_i` is their disjunction, then `P + Q ≡ₙ Z`, and
no carry occurs (`uaddDisjoint_derivesEach`). The four sequents at a position are
`uaddDisjointSeqs (P i) (Q i) (Z i)`; in the two laws they are instances of four valid laws
over one atom. -/

section Disjoint

variable {V : Type u}

/-- The four sequents "`p` and `q` are not both true, and `z` is their disjunction". -/
@[blueprint "aux:arithimpl-sumu-disjointseqs"
  (statement := /-- For formulas $p,q,z$ the list of the four sequents
    $(p,q\Rightarrow)$, $(p\Rightarrow z)$, $(q\Rightarrow z)$, $(z\Rightarrow p,q)$: the
    formulas $p,q$ are not both true and $z$ is their disjunction. -/)]
def uaddDisjointSeqs (p q z : Formula V) : List (Sequent V) :=
  [[p, q] ⟹ [], [p] ⟹ [z], [q] ⟹ [z], [z] ⟹ [p, q]]

/-- The step of the addition of disjoint operands: from the carry recurrence
`u ⟺ maj(p, q, c)`, `p, q ⟹` and the invariant `c ⟹` conclude the invariant `u ⟹` at the next
position. -/
@[blueprint "aux:arithimpl-sumu-disjointsteplaw"
  (statement := /-- The law $u\Leftrightarrow\mathrm{maj}(p,q,c),\ (p,q\Rightarrow),\
    (c\Rightarrow)\vdash(u\Rightarrow)$ over four formulas. -/)]
def uaddDisjointStepLaw (p q c u : Formula V) : Law V where
  hyps := Formula.iffSeqs u (maj3 p q c) ++ [[p, q] ⟹ [], [c] ⟹ []]
  concl := [[u] ⟹ []]

/-- The bits of the sum of disjoint operands at one position: from the four sequents of
`uaddDisjointSeqs p q z` and `c ⟹` conclude `p ⊕ q ⊕ c ⟺ z`. -/
@[blueprint "aux:arithimpl-sumu-disjointbitlaw"
  (statement := /-- The law $(p,q\Rightarrow),\ (p\Rightarrow z),\ (q\Rightarrow z),\
    (z\Rightarrow p,q),\ (c\Rightarrow)\vdash p\oplus q\oplus c\Leftrightarrow z$ over four
    formulas. -/)]
def uaddDisjointBitLaw (p q z c : Formula V) : Law V where
  hyps := uaddDisjointSeqs p q z ++ [[c] ⟹ []]
  concl := Formula.iffSeqs (xor3 p q c) z

/-- The operands `a`, `⊥` are disjoint with disjunction `a`. -/
@[blueprint "aux:arithimpl-sumu-disjointleftlaw"
  (statement := /-- The law (without hypotheses) $\vdash(a,\bot\Rightarrow),\ (a\Rightarrow a),\
    (\bot\Rightarrow a),\ (a\Rightarrow a,\bot)$ over one formula. -/)]
def uaddDisjointLeftLaw (a : Formula V) : Law V where
  hyps := []
  concl := uaddDisjointSeqs a Formula.bot a

/-- The operands `⊥`, `a` are disjoint with disjunction `a`. -/
@[blueprint "aux:arithimpl-sumu-disjointrightlaw"
  (statement := /-- The law (without hypotheses) $\vdash(\bot,a\Rightarrow),\
    (\bot\Rightarrow a),\ (a\Rightarrow a),\ (a\Rightarrow\bot,a)$ over one formula. -/)]
def uaddDisjointRightLaw (a : Formula V) : Law V where
  hyps := []
  concl := uaddDisjointSeqs Formula.bot a a

/-- The operands `a`, `¬a` are disjoint with disjunction `⊤`. -/
@[blueprint "aux:arithimpl-sumu-disjointneglaw"
  (statement := /-- The law (without hypotheses) $\vdash(a,\neg a\Rightarrow),\
    (a\Rightarrow\top),\ (\neg a\Rightarrow\top),\ (\top\Rightarrow a,\neg a)$ over one
    formula. -/)]
def uaddDisjointNegLaw (a : Formula V) : Law V where
  hyps := []
  concl := uaddDisjointSeqs a (neg a) Formula.top

/-- If `a` is false, the operands `a`, `⊥` are disjoint with disjunction `⊥`. -/
@[blueprint "aux:arithimpl-sumu-disjointzerolaw"
  (statement := /-- The law $(a\Rightarrow)\vdash(a,\bot\Rightarrow),\ (a\Rightarrow\bot),\
    (\bot\Rightarrow\bot),\ (\bot\Rightarrow a,\bot)$ over one formula. -/)]
def uaddDisjointZeroLaw (a : Formula V) : Law V where
  hyps := [[a] ⟹ []]
  concl := uaddDisjointSeqs a Formula.bot Formula.bot

@[blueprint "aux:arithimpl-sumu-disjointsteplaw-valid"
  (statement := /-- The step law of the addition of disjoint operands is valid over four
    atoms. -/)]
theorem uaddDisjointStepLaw_valid :
    (uaddDisjointStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-disjointbitlaw-valid"
  (statement := /-- The bit law of the addition of disjoint operands is valid over four
    atoms. -/)]
theorem uaddDisjointBitLaw_valid :
    (uaddDisjointBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-disjointleftlaw-valid"
  (statement := /-- The law of the operands $a,\bot$ is valid over one atom. -/)]
theorem uaddDisjointLeftLaw_valid : (uaddDisjointLeftLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-disjointrightlaw-valid"
  (statement := /-- The law of the operands $\bot,a$ is valid over one atom. -/)]
theorem uaddDisjointRightLaw_valid : (uaddDisjointRightLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-disjointneglaw-valid"
  (statement := /-- The law of the operands $a,\neg a$ is valid over one atom. -/)]
theorem uaddDisjointNegLaw_valid : (uaddDisjointNegLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-disjointzerolaw-valid"
  (statement := /-- The law of the operands $a,\bot$ with $a$ false is valid over one
    atom. -/)]
theorem uaddDisjointZeroLaw_valid : (uaddDisjointZeroLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-disjointsteplaw-subst"
  (statement := /-- The step law of the addition of disjoint operands at $p,q,c,u$ is the
    instance of the abstract law. -/)]
theorem uaddDisjointStepLaw_subst (p q c u : Formula V) :
    (uaddDisjointStepLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![p, q, c, u] =
      uaddDisjointStepLaw p q c u := rfl

@[blueprint "aux:arithimpl-sumu-disjointbitlaw-subst"
  (statement := /-- The bit law of the addition of disjoint operands at $p,q,z,c$ is the
    instance of the abstract law. -/)]
theorem uaddDisjointBitLaw_subst (p q z c : Formula V) :
    (uaddDisjointBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![p, q, z, c] =
      uaddDisjointBitLaw p q z c := rfl

@[blueprint "aux:arithimpl-sumu-disjointleftlaw-subst"
  (statement := /-- The law of the operands $a,\bot$ at a formula $a$ is the instance of the
    abstract law. -/)]
theorem uaddDisjointLeftLaw_subst (a : Formula V) :
    (uaddDisjointLeftLaw (var 0) : Law (Fin 1)).subst ![a] = uaddDisjointLeftLaw a := rfl

@[blueprint "aux:arithimpl-sumu-disjointrightlaw-subst"
  (statement := /-- The law of the operands $\bot,a$ at a formula $a$ is the instance of the
    abstract law. -/)]
theorem uaddDisjointRightLaw_subst (a : Formula V) :
    (uaddDisjointRightLaw (var 0) : Law (Fin 1)).subst ![a] = uaddDisjointRightLaw a := rfl

@[blueprint "aux:arithimpl-sumu-disjointneglaw-subst"
  (statement := /-- The law of the operands $a,\neg a$ at a formula $a$ is the instance of the
    abstract law. -/)]
theorem uaddDisjointNegLaw_subst (a : Formula V) :
    (uaddDisjointNegLaw (var 0) : Law (Fin 1)).subst ![a] = uaddDisjointNegLaw a := rfl

@[blueprint "aux:arithimpl-sumu-disjointzerolaw-subst"
  (statement := /-- The law of the operands $a,\bot$ with $a$ false at a formula $a$ is the
    instance of the abstract law. -/)]
theorem uaddDisjointZeroLaw_subst (a : Formula V) :
    (uaddDisjointZeroLaw (var 0) : Law (Fin 1)).subst ![a] = uaddDisjointZeroLaw a := rfl

-- HINT: same shape as `uaddSplitStep_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per entry
-- HINT: of the vector, closed by `bdd_vecEmpty`); here the vector has four entries, with the
-- HINT: bounds `hP i hi`, `hQ i hi`, `hZ i hi`, and for the carry
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3`
-- HINT: (with `hi.le`). `bdd_mono` proves its side conditions by `omega`.
@[blueprint "aux:arithimpl-sumu-disjointbit-atoms"
  (statement := /-- For $(n,M,e)$-bounded $P,Q,Z$ and $i<n$: the four formulas $P_i$, $Q_i$,
    $Z_i$, $C_i(P,Q)$ have size $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem uaddDisjointBit_atoms {P Q Z : BitSeq V} {n M e i : ℕ} (hP : BitSeq.Bounded P n M e)
    (hQ : BitSeq.Bounded Q n M e) (hZ : BitSeq.Bounded Z n M e) (hi : i < n) :
    ∀ v, (![P i, Q i, Z i, carry P Q i] v).size ≤ M + carrySize n M ∧
      (![P i, Q i, Z i, carry P Q i] v).depth ≤ e + 3 := by
  refine bdd_vecCons (bdd_mono (M' := M + carrySize n M) (e' := e + 3) (hP i hi)) <|
    bdd_vecCons (bdd_mono (M' := M + carrySize n M) (e' := e + 3) (hQ i hi)) <|
    bdd_vecCons (bdd_mono (M' := M + carrySize n M) (e' := e + 3) (hZ i hi)) <|
    bdd_vecCons (bdd_mono (M' := M + carrySize n M) (e' := e + 3)
      (size_depth_carry_le hP hQ hi.le)) bdd_vecEmpty

end Disjoint

@[blueprint "aux:arithimpl-sumu-disjoint-each"
  (statement := /-- \emph{Addition of operands with disjoint supports, in PTK.} There is $c$
    such that for $(n,M,e)$-bounded $P,Q,Z$, every depth $D\ge e+12$ and every set
    $\mathcal H$ of hypotheses: if for every $i<n$ the four sequents $(P_i,Q_i\Rightarrow)$,
    $(P_i\Rightarrow Z_i)$, $(Q_i\Rightarrow Z_i)$, $(Z_i\Rightarrow P_i,Q_i)$ are derivable
    from $\mathcal H$ with depth $D$ and size $t$, then $P+Q\equiv_nZ$ and
    $C_n(P,Q)\Rightarrow$ are derivable from $\mathcal H$ with depth $D$ and size
    $c\,((n+1)(M+t+1))^c$. -/)]
theorem uaddDisjoint_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (P Q Z : BitSeq V) (n M e D t : ℕ), BitSeq.Bounded P n M e → BitSeq.Bounded Q n M e →
    BitSeq.Bounded Z n M e → e + 12 ≤ D →
    (∀ i < n, DerivesEach hyps D t (uaddDisjointSeqs (P i) (Q i) (Z i))) →
    DerivesEach hyps D (c * ((n + 1) * (M + t + 1)) ^ c)
      (BitSeq.eqSeqs (uadd P Q) Z n ++ [[carry P Q n] ⟹ []]) := by
  obtain ⟨cR, hRec⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps P Q Z n M e D t hP hQ hZ hD
    hd => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+t$. The invariant at
    position $i$ is the one sequent $\mathrm{Inv}_i=(C_i(P,Q)\Rightarrow)$: no carry occurs.
    The derivation has depth $e+12$ (the carry recurrence). -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc n M₁)
    have hP₁ : BitSeq.Bounded P n M₁ e := hP.mono_bdd
    have hQ₁ : BitSeq.Bounded Q n M₁ e := hQ.mono_bdd
    have hZ₁ : BitSeq.Bounded Z n M₁ e := hZ.mono_bdd
    let Inv : ℕ → List (Sequent V) := fun i => [[carry P Q i] ⟹ []]
    /-- The given derivations at position $i$ and the lines of the invariants. -/
    have hd' : ∀ k i, i < n → DerivesEach (hyps ∪ {S | ∃ j ≤ k, S ∈ Inv j}) D M₁
        (uaddDisjointSeqs (P i) (Q i) (Z i)) := fun k i hi =>
      ((hd i hi).mono_bounds le_rfl (by omega)).mono_hyps Set.subset_union_left
    have hline : ∀ i k, i ≤ k → k ≤ n →
        Derives (hyps ∪ {S | ∃ j ≤ k, S ∈ Inv j}) D _ ([carry P Q i] ⟹ []) :=
      fun i k hik hk => (derives_zero_of_hyp (Or.inr ⟨i, hik, List.mem_singleton_self _⟩)
        (size_depth_carry_le hP₁ hQ₁ (hik.trans hk))).mono_depth
    /-- Base: $C_0$ is the empty disjunction. -/
    have h0 : DerivesEach hyps D _ (Inv 0) :=
      DerivesEach.single (carry_zero_derives P Q).mono_depth
    /-- Step ($i<n$): the step law at $p=P_i$, $q=Q_i$, $c=C_i$, $u=C_{i+1}$; its hypotheses
    are the carry recurrence at $i$, the given sequent $P_i,Q_i\Rightarrow$ and the line of
    $\mathrm{Inv}_i$. -/
    have hstep : ∀ i < n,
        DerivesEach (hyps ∪ {S | ∃ j ≤ i, S ∈ Inv j}) D _ (Inv (i + 1)) := fun i hi =>
      Law.step_of_abstract _ uaddDisjointStepLaw_valid (k := 3) (by decide) _
        (uaddDisjointStepLaw_subst (P i) (Q i) (carry P Q i) (carry P Q (i + 1)))
        (carryStep_atoms hP₁ hQ₁ hi) (by omega)
        ((hRec _ P Q n M₁ e i hP₁ hQ₁ hi).mono_depth.append
          (DerivesEach.cons (hd' i i hi).head (DerivesEach.single (hline i i le_rfl hi.le))))
    /-- Bits ($i<n$): the bit law gives $(P+Q)_i\Leftrightarrow Z_i$ from the four given
    sequents at $i$ and the line of $\mathrm{Inv}_i$. -/
    have hbits : DerivesEach (hyps ∪ {S | ∃ j ≤ n, S ∈ Inv j}) D _
        (BitSeq.eqSeqs (uadd P Q) Z n) :=
      DerivesEach.eqSeqs fun i hi =>
        Law.step_of_abstract _ uaddDisjointBitLaw_valid (k := 6) (by decide) _
          (uaddDisjointBitLaw_subst (P i) (Q i) (Z i) (carry P Q i))
          (uaddDisjointBit_atoms hP₁ hQ₁ hZ₁ hi) (by omega)
          ((hd' n i hi).append (DerivesEach.single (hline i n hi.le le_rfl)))
    /-- Assembly: the unrolled induction with one sequent per invariant; the second
    conclusion is the last invariant. -/
    have fin := DerivesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
      (hbits.append (DerivesEach.single (hline n n le_rfl le_rfl)))
    exact fin
  case hf => poly_bdd

/-! ### A number is the sum of its even and of its odd blocks -/

section MaskSplit

variable {V : Type u}

@[blueprint "aux:arithimpl-sumu-blockmask-cases"
  (statement := /-- At every position $i$ one of the two masks $X|_{b,0}$, $X|_{b,1}$ has the
    bit $X_i$ and the other one the formula $\bot$. -/)]
theorem blockMask_cases (b : ℕ) (X : BitSeq V) (i : ℕ) :
    (blockMask b 0 X i = X i ∧ blockMask b 1 X i = Formula.bot) ∨
      (blockMask b 0 X i = Formula.bot ∧ blockMask b 1 X i = X i) := by
  rcases Nat.mod_two_eq_zero_or_one (i / b) with h | h
  · exact Or.inl ⟨ite_eq_left h, ite_eq_right (by omega)⟩
  · exact Or.inr ⟨ite_eq_right (by omega), ite_eq_left h⟩

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-bounded-blockmask"
  (statement := /-- If $X$ is $(n,M,e)$-bounded, its masks $X|_{b,p}$ are
    $(n,M+1,e+1)$-bounded. -/)]
theorem bounded_blockMask {X : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e)
    (b par : ℕ) : BitSeq.Bounded (blockMask b par X) n (M + 1) (e + 1) := by
  intro k hk
  unfold blockMask
  split_ifs
  · exact bdd_mono (hX k hk)
  · exact ⟨by seq_arith, by seq_arith⟩

@[blueprint "aux:arithimpl-sumu-blockmask-disjoint"
  (statement := /-- For a bit $X_i$ of size $\le M$ and depth $\le e$ and $D\ge e+3$: the
    four sequents that say that $X|_{b,0}$ and $X|_{b,1}$ are disjoint at position $i$ with
    disjunction $X_i$ are derivable with depth $D$ and size $c\,(M+1)$ for a constant $c$. -/)]
theorem maskSplit_disjoint_derivesEach {hyps : Set (Sequent V)} (b : ℕ) (X : BitSeq V) (i : ℕ)
    {M e D : ℕ} (hX : (X i).size ≤ M ∧ (X i).depth ≤ e) (hD : e + 3 ≤ D) :
    DerivesEach hyps D
      (((uaddDisjointLeftLaw (var 0) : Law (Fin 1)).stepConst +
        (uaddDisjointRightLaw (var 0) : Law (Fin 1)).stepConst) * (M + 1))
      (uaddDisjointSeqs (blockMask b 0 X i) (blockMask b 1 X i) (X i)) := by
  rcases blockMask_cases b X i with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
    exact ((Law.derivable_of_abstract _ uaddDisjointLeftLaw_valid (k := 3) (by decide) _
      (uaddDisjointLeftLaw_subst (X i)) (bdd_vecCons hX bdd_vecEmpty)).apply_nil
        rfl).mono_bounds hD (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · rw [h0, h1]
    exact ((Law.derivable_of_abstract _ uaddDisjointRightLaw_valid (k := 3) (by decide) _
      (uaddDisjointRightLaw_subst (X i)) (bdd_vecCons hX bdd_vecEmpty)).apply_nil
        rfl).mono_bounds hD (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end MaskSplit

-- PROOF. `E := blockMask b 0 X`, `O := blockMask b 1 X`. At every position `i` one of `E i`,
-- `O i` is the formula `Formula.bot` and the other one is `X i` (`blockMask_cases`), so the
-- four sequents of `uaddDisjointSeqs (E i) (O i) (X i)` are an instance of one of the laws
-- `uaddDisjointLeftLaw`, `uaddDisjointRightLaw` over one atom
-- (`maskSplit_disjoint_derivesEach`); then `uaddDisjoint_derivesEach`.
@[blueprint "lem:arith-sum-masksplit-derivable"
  (statement := /-- \emph{A number is the sum of its even and of its odd blocks, in PTK:}
    $\vdash X|_{b,0}+X|_{b,1}\equiv_nX$ is derivable with depth $e+15$ and size
    $c\,((n+1)(M+1))^c$, for an $(n,M,e)$-bounded operand. -/)]
theorem maskSplitLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X : BitSeq V) (b n M e : ℕ),
    BitSeq.Bounded X n M e →
      (maskSplitLaw X b n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cD, hDj⟩ := uaddDisjoint_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X b n M e hX =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- The two masks are $(n,M+1,e+1)$-bounded and disjoint with disjunction $X$, position
    by position: addition of disjoint operands. The derivation has depth $e+13$. -/
    have fin := (hDj {H | H ∈ (maskSplitLaw X b n).hyps} (blockMask b 0 X) (blockMask b 1 X) X
      n (M + 1) (e + 1) (e + 15) _ (bounded_blockMask hX b 0) (bounded_blockMask hX b 1)
      hX.mono_bdd (by omega)
      (fun i hi => maskSplit_disjoint_derivesEach b X i (hX i hi) (by omega))).left
    exact fin
  case hf => poly_bdd

/-! ### One more number, window by window -/

section WinCatCons

variable {V : Type u}

/-! #### (iii) The formulas in a window -/

@[blueprint "aux:arithimpl-sumu-blockmask-window"
  (statement := /-- For $p\in\{0,1\}$ and $j<2b$: at the position $(2r+p)b+j$ of the
    window of the block $2r+p$, the mask $X|_{b,p}$ has the $j$-th bit of the block
    $(X_a,\dots,X_{a+b-1},\bot,\dots)$, $a=(2r+p)b$, as a number. -/)]
theorem blockMask_window {b par : ℕ} (hpar : par ≤ 1) (X : BitSeq V) (r : ℕ) {j : ℕ}
    (hj : j < 2 * b) :
    blockMask b par X ((2 * r + par) * b + j) =
      BitSeq.take b (BitSeq.shift ((2 * r + par) * b) X) j := by
  unfold blockMask BitSeq.take BitSeq.shift
  by_cases h : j < b
  · have e : ((2 * r + par) * b + j) / b = 2 * r + par :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_one_mul (2 * r + par) b]; omega)
    rw [e, ite_eq_left (by omega : (2 * r + par) % 2 = par), ite_eq_left h]
  · have e : ((2 * r + par) * b + j) / b = 2 * r + par + 1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.add_one_mul (2 * r + par) b]; omega)
        (by rw [Nat.add_one_mul (2 * r + par + 1) b, Nat.add_one_mul (2 * r + par) b]; omega)
    rw [e, ite_eq_right (by omega : ¬ (2 * r + par + 1) % 2 = par), ite_eq_right h]

@[blueprint "aux:arithimpl-sumu-blockmask-low"
  (statement := /-- For $p\in\{0,1\}$ the mask $X|_{b,p}$ is the formula $\bot$ at the
    positions below $pb$. -/)]
theorem blockMask_low {b par : ℕ} (hpar : par ≤ 1) (X : BitSeq V) {i : ℕ} (hi : i < par * b) :
    blockMask b par X i = Formula.bot := by
  have hp : par = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hpar with h | h
    · rw [h, Nat.zero_mul] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · exact h
  subst hp
  rw [Nat.one_mul] at hi
  exact ite_eq_right (by rw [Nat.div_eq_of_lt hi]; decide)

@[blueprint "aux:arithimpl-sumu-wincat-window-cons"
  (statement := /-- For $j<2b$: at the position $(2r+p)b+j$ the concatenation
    $\mathrm{cat}_{b,p}(\Lambda')$ for the numbers $X,X^{(1)},\dots$ has the $j$-th bit of
    the tally of $\mathrm{wb}(X;a,b),\Lambda_{2r+p}$, $a=(2r+p)b$. -/)]
theorem winCatCons_window (b par : ℕ) (X : BitSeq V) (Xs : List (BitSeq V)) (r : ℕ) {j : ℕ}
    (hj : j < 2 * b) :
    (winCat b par fun q => wlist (X :: Xs) (q * b) b) ((2 * r + par) * b + j) =
      tally (wblock X ((2 * r + par) * b) b ++ wlist Xs ((2 * r + par) * b) b) j := by
  have h : (winCat b par fun q => wlist (X :: Xs) (q * b) b) ((2 * r + par) * b + j) =
      tallyBit (wlist (X :: Xs) ((2 * r + par) * b) b) j := winCat_window b par _ r hj
  rw [wlist_cons] at h
  exact h

/-! #### (ii) Positions, capacities and bounds -/

@[blueprint "aux:arithimpl-sumu-winstart-le"
  (statement := /-- For $p\le1$ and $r\le\lfloor n/2b\rfloor$: the window of the block $2r+p$
    starts at a position $(2r+p)b\le n+b$. -/)]
theorem winCatCons_start_le {b par n r : ℕ} (hpar : par ≤ 1) (hr : r ≤ n / (2 * b)) :
    (2 * r + par) * b ≤ n + b := by
  have h1 : 2 * b * (n / (2 * b)) ≤ n := Nat.mul_div_le n (2 * b)
  have h2 : (2 * r + par) * b ≤ (2 * (n / (2 * b)) + 1) * b := Nat.mul_le_mul_right b (by omega)
  have h3 : (2 * (n / (2 * b)) + 1) * b = 2 * b * (n / (2 * b)) + b := by ring
  omega

@[blueprint "aux:arithimpl-sumu-window-decomp"
  (statement := /-- For $b\ge1$, every position $i<n$ with $i\ge pb$ lies in the window of a
    block $2r+p$ with $r\le\lfloor n/2b\rfloor$: $i=(2r+p)b+j$ with $j<2b$. -/)]
theorem winCatCons_position_decomp {b par n i : ℕ} (hb : 1 ≤ b) (hi : i < n) (hpi : par * b ≤ i) :
    ∃ r j, j < 2 * b ∧ i = (2 * r + par) * b + j ∧ r ≤ n / (2 * b) := by
  refine ⟨(i - par * b) / (2 * b), (i - par * b) % (2 * b), Nat.mod_lt _ (by omega), ?_,
    Nat.div_le_div_right (by omega)⟩
  have h := Nat.div_add_mod (i - par * b) (2 * b)
  have e : (2 * ((i - par * b) / (2 * b)) + par) * b =
      2 * b * ((i - par * b) / (2 * b)) + par * b := by ring
  omega

@[blueprint "aux:arithimpl-sumu-wlist-capacity"
  (statement := /-- For $m+1\le2^b$: $m(2^b-1)+2^b\le2^{2b}$ (the weighted list of $m$ numbers,
    extended by one weighted block, has fewer than $2^{2b}$ formulas). -/)]
theorem winCatCons_capacity {m b : ℕ} (hm : m + 1 ≤ 2 ^ b) :
    m * (2 ^ b - 1) + 2 ^ b ≤ 2 ^ (2 * b) := by
  rw [two_mul, pow_add]
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ b = q + 1 := ⟨2 ^ b - 1, by omega⟩
  rw [hq] at hm ⊢
  have h1 : m * (q + 1 - 1) ≤ q * q := by
    rw [Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right q (by omega)
  have h2 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by ring
  omega

@[blueprint "aux:arithimpl-sumu-wincatcons-length"
  (statement := /-- With $N=n+m+2^b$: $(m+1)(2^b-1)\le N^2$. -/)]
theorem winCatCons_length_le {n m b N : ℕ} (hN : N = n + m + 2 ^ b) :
    (m + 1) * (2 ^ b - 1) ≤ N * N := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  exact Nat.mul_le_mul (by omega) (by omega)

-- HINT: same shape as `winCatCons_length_le` directly above (a product bounded factor by factor
-- HINT: with `Nat.mul_le_mul`, each factor by `omega` after `have hpos : 0 < 2 ^ b :=
-- HINT: Nat.two_pow_pos b`). Here there is one more step first: the left side is at most the
-- HINT: product `(m + 1) * 2 ^ b` (which is `m * 2 ^ b + 2 ^ b` by `Nat.succ_mul (n m : ℕ) :
-- HINT: succ n * m = n * m + m`, and `m * (2 ^ b - 1) ≤ m * 2 ^ b` by `Nat.mul_le_mul_left
-- HINT: (k : ℕ) : m ≤ n → k * m ≤ k * n` with `Nat.sub_le (n m : ℕ) : n - m ≤ n`); then both
-- HINT: factors `m + 1` and `2 ^ b` are at most `N`.
@[blueprint "aux:arithimpl-sumu-wincatcons-tally"
  (statement := /-- With $N=n+m+2^b$: $m(2^b-1)+2^b\le N^2$. -/)]
theorem winCatCons_tally_le {n m b N : ℕ} (hN : N = n + m + 2 ^ b) :
    m * (2 ^ b - 1) + 2 ^ b ≤ N * N := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have h1 : m * (2 ^ b - 1) + 2 ^ b ≤ (m + 1) * 2 ^ b := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left m (Nat.sub_le _ _)) _
  have h2 : (m + 1) * 2 ^ b ≤ N * N :=
    Nat.mul_le_mul (by omega) (by omega)
  exact h1.trans h2

@[blueprint "aux:arithimpl-sumu-wlist-bdd"
  (statement := /-- If the numbers of a list are $(n,M,e)$-bounded and $a+b\le n$, the
    formulas of the weighted list of the block $[a,a+b)$ have size $\le M$ and depth
    $\le e$. -/)]
theorem winCatCons_wlist_bdd {Ys : List (BitSeq V)} {a b n M e : ℕ}
    (hY : ∀ Y ∈ Ys, BitSeq.Bounded Y n M e) (ha : a + b ≤ n) :
    ∀ A ∈ wlist Ys a b, A.size ≤ M ∧ A.depth ≤ e := by
  intro A hA
  obtain ⟨Y, hY', j, hj, rfl⟩ := mem_wlist hA
  exact hY Y hY' (a + j) (by omega)

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-bounded-wincat"
  (statement := /-- If the numbers $X^{(1)},\dots,X^{(m)}$ are $(n+b,M,e)$-bounded and
    $m(2^b-1)\le\ell$, the concatenation $\mathrm{cat}_{b,p}(\Lambda)$ of the tallies of their
    weighted lists is $(n,\ \ell(2\ell M+4)+1,\ e+4)$-bounded. -/)]
theorem bounded_winCat_wlist {Ys : List (BitSeq V)} {b n M e ℓ : ℕ} (par : ℕ)
    (hY : ∀ Y ∈ Ys, BitSeq.Bounded Y (n + b) M e) (hℓ : Ys.length * (2 ^ b - 1) ≤ ℓ) :
    BitSeq.Bounded (winCat b par fun q => wlist Ys (q * b) b) n
      (ℓ * (2 * (ℓ * M) + 4) + 1) (e + 4) := by
  intro i hi
  refine ⟨size_winCat_le (ℓ := ℓ) (S := ℓ * M) fun q hq => ⟨?_, ?_⟩,
    depth_winCat_le fun q hq => depthList_wlist_le fun Y hY' j hj =>
      (hY Y hY' _ (by omega)).2⟩
  · rw [length_wlist]
    exact hℓ
  · exact (sizeList_wlist_le fun Y hY' j hj => (hY Y hY' _ (by omega)).1).trans
      (Nat.mul_le_mul_right M hℓ)

end WinCatCons

-- PROOF. `E := winCat b par Λ`, `E' := winCat b par Λ'` (`Λ' q = wblock X (q b) b ++ Λ q`),
-- `Y := blockMask b par X`. Window `r`: block `2 r + par`, start `a_r := (2 r + par) b`.
-- Lean facts for `j < 2b` (`winCat_window`, `winCatCons_window`, `blockMask_window`):
--   `E (a_r + j) = tally (Λ q_r) j`,  `E' (a_r + j) = tally (wblock X a_r b ++ Λ q_r) j`,
--   `Y (a_r + j) = take b (shift a_r X) j`,
-- hence by locality (`uadd_congr`, `carry_congr`) the bits `< 2b` and the carry into `2b` of
-- `uadd (shift a_r E) (shift a_r Y)` and of `uadd (tally (Λ q_r)) (take b (shift a_r X))` are
-- the same formulas.
-- Invariant (unrolled induction over the windows `r ≤ n / (2b)`):
--   `Inv r := [[carry E Y a_r] ⟹ []]`   (no carry into a window).
-- Base: `Y i = Formula.bot` for `i < par b`, so `uaddZeroLaw_derivable` at the horizon `par b`
-- gives `carry E Y (par b) ⟹` (for both parities).
-- Step: `uaddSplitLaw_derivable E Y a_r (2b)` (its hypothesis is the line of `Inv r`) and
-- `tallyAddLaw_derivable (Λ q_r) X a_r b` (capacity: `winCatCons_capacity`) give
-- `carry E Y (a_r + 2b) ⟹`, which is `Inv (r + 1)`.
-- Conclusions: a position `i < n` is below `par b` (both sides are equivalent to `E i`, by the
-- zero law), or it is `a_r + j` in a window `r ≤ n / (2b)` (`winCatCons_position_decomp`):
-- the splitting law at the width `j + 1` and the law of the tallies.
-- The operands `E`, `Y` are bounded up to `n + b`; the windows start at positions `≤ n + b`.
@[blueprint "lem:arith-sum-wincatcons-derivable"
  (statement := /-- \emph{One more number, window by window, in PTK:} for $b\ge1$,
    $p\in\{0,1\}$ and $m+1\le2^b$, the law
    $\vdash\mathrm{cat}_{b,p}(\Lambda')\equiv_n\mathrm{cat}_{b,p}(\Lambda)+X|_{b,p}$ is
    derivable with depth $e+24$ and size $c\,((n+m+2^b+1)(M+1))^c$, for operands that are
    $(n+2b,M,e)$-bounded. -/)]
theorem winCatConsLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b par : ℕ) (X : BitSeq V)
    (Xs : List (BitSeq V)) (n M e : ℕ), 1 ≤ b → par ≤ 1 → Xs.length + 1 ≤ 2 ^ b →
      (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
      (winCatConsLaw b par X Xs n).Derivable (e + 24)
        (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨cS, hSp⟩ := uaddSplitLaw_derivable.{u}
  obtain ⟨cT, hTa⟩ := tallyAddLaw_derivable.{u}
  obtain ⟨cZ, hZe⟩ := uaddZeroLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} b par X Xs n M e hb hpar hm hbd =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in $N=n+m+2^b$ and $M$. Notation:
    $E=\mathrm{cat}_{b,p}(\Lambda)$, $E'=\mathrm{cat}_{b,p}(\Lambda')$, $Y=X|_{b,p}$; they are
    $(n+b,K,e+4)$-bounded with $K=N^2(2N^2M+4)+1+M$. The window of the block $2r+p$ starts at
    $a_r=(2r+p)b$. -/
    obtain ⟨N, hN⟩ : ∃ N, N = n + Xs.length + 2 ^ b := ⟨_, rfl⟩
    rw [← hN]
    refine Law.Derivable.of_le ?core le_rfl (hc N M)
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
    obtain ⟨E, hEd⟩ : ∃ E : BitSeq V, E = winCat b par fun q => wlist Xs (q * b) b := ⟨_, rfl⟩
    obtain ⟨E', hE'd⟩ : ∃ E' : BitSeq V, E' = winCat b par fun q => wlist (X :: Xs) (q * b) b :=
      ⟨_, rfl⟩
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
    /-- The invariant of the unrolled induction over the windows $r\le\lfloor n/2b\rfloor$ is
    the one sequent $\mathrm{Inv}_r=(C_{a_r}(E,Y)\Rightarrow)$: no carry into a window. -/
    let H : Set (Sequent V) := {H | H ∈ (winCatConsLaw b par X Xs n).hyps}
    let Inv : ℕ → List (Sequent V) := fun r => [[carry E Y ((2 * r + par) * b)] ⟹ []]
    have hline : ∀ r k, r ≤ k → k ≤ n / (2 * b) →
        Derives (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 24) _
          ([carry E Y ((2 * r + par) * b)] ⟹ []) := fun r k hrk hk =>
      (derives_zero_of_hyp (Or.inr ⟨r, hrk, List.mem_singleton_self _⟩)
        (bdd_mono (e' := e + 7) (size_depth_carry_le hE hY (hpos r (hrk.trans hk)))
          (carrySize_mono_left hn₁N K))).mono_depth
    /-- In the window $r$, for a width $w\le2b$ with $a_r+w\le n+b$: the splitting law for
    $E,Y$ at $a_r$ (its hypothesis is the line of $\mathrm{Inv}_r$) and the law of the
    tallies for $\Lambda_{2r+p}$ and the block of $X$ at $a_r$ (the capacity is
    $m(2^b-1)+2^b\le2^{2b}$). -/
    have hwin : ∀ r w k, r ≤ k → k ≤ n / (2 * b) → w ≤ 2 * b → (2 * r + par) * b + w ≤ n + b →
        DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 24) _
          ((uaddSplitLaw E Y ((2 * r + par) * b) w).concl ++
            (tallyAddLaw (wlist Xs ((2 * r + par) * b) b) X ((2 * r + par) * b) b).concl) :=
      fun r w k hrk hk hw ha =>
      (((hSp E Y ((2 * r + par) * b) w K (e + 4) (hE.mono ha le_rfl le_rfl)
        (hY.mono ha le_rfl le_rfl)).of_le (d' := e + 24) (by omega)
        (polyBound_mono (ha.trans hn₁N) le_rfl)).apply (r := 1) le_rfl le_rfl
        (DerivesEach.single (hline r k hrk hk))).append
      (((hTa (wlist Xs ((2 * r + par) * b) b) X ((2 * r + par) * b) b M e (hcap _)
        (winCatCons_wlist_bdd hXs (by omega)) (fun j hj => hXb _ (by omega))).of_le (d' := e + 24)
        (by omega) (polyBound_mono (hlenN _) le_rfl)).apply_nil rfl)
    /-- Below $pb$ the bits of $Y$ are the formula $\bot$: the zero law at the horizon $pb$
    gives $E+Y\equiv_{pb}E$ and $C_{pb}(E,Y)\Rightarrow$. -/
    have hYz : DerivesEach H (e + 24) 2 (BitSeq.zeroSeqs Y 0 (par * b)) :=
      DerivesEach.zeroSeqs fun i _ hi => Derives.bot_nil.mono_depth.zero_congr (hYlow i hi)
    have hzero := ((hZe E Y (par * b) K (e + 4) (hE.mono (by omega) le_rfl le_rfl)
      (hY.mono (by omega) le_rfl le_rfl)).of_le (d' := e + 24) (by omega)
      (polyBound_mono (n' := N) (by omega) le_rfl)).apply (r := N) le_rfl
      (length_uaddZeroLaw_hyps E Y (by omega)) hYz
    /-- Base: $a_0=pb$. -/
    have h0 : DerivesEach H (e + 24) _ (Inv 0) :=
      DerivesEach.single (hzero.right.head.zero_congr
        (congrArg (carry E Y) (by rw [Nat.mul_zero, Nat.zero_add] : par * b = (2 * 0 + par) * b)))
    /-- Step ($r<\lfloor n/2b\rfloor$): the window $r$ at the full width $2b$. The carry of
    $E,Y$ into $a_r+2b=a_{r+1}$ is equivalent to the carry out of the window sum, which is
    the carry of the tally and of the block (locality) and is false. -/
    have hstep : ∀ r < n / (2 * b),
        DerivesEach (H ∪ {S | ∃ j ≤ r, S ∈ Inv j}) (e + 24) _ (Inv (r + 1)) := fun r hr =>
      DerivesEach.single
        (((hwin r (2 * b) r le_rfl hr.le le_rfl
          ((hsucc r).le.trans (hpos (r + 1) hr))).left.right.iff_mp.cut_append_le
          (Γ₁ := [carry E Y ((2 * r + par) * b + 2 * b)]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
          ((hwin r (2 * b) r le_rfl hr.le le_rfl
            ((hsucc r).le.trans (hpos (r + 1) hr))).right.right.head.zero_congr
            (hlocc r))).zero_congr (congrArg (carry E Y) (hsucc r)))
    /-- Bits in the window $r$, at the position $i=a_r+j<n$: the window at the width $j+1$.
    $(E+Y)_i$ is equivalent to the $j$-th bit of the window sum, which is the $j$-th bit of
    the sum of the tally and of the block (locality), equivalent to the $j$-th bit of the
    tally of the extended list, which is $E'_i$. -/
    have hbitw : ∀ r j, j < 2 * b → (2 * r + par) * b + j < n → r ≤ n / (2 * b) →
        DerivesEach (H ∪ {S | ∃ j ≤ n / (2 * b), S ∈ Inv j}) (e + 24) _
          (Formula.iffSeqs (E' ((2 * r + par) * b + j)) (uadd E Y ((2 * r + par) * b + j))) :=
      fun r j hj hi hr =>
      ((((hwin r (j + 1) (n / (2 * b)) hr le_rfl (by omega) (by omega)).left.left.eqSeqs_bit
        (Nat.lt_succ_self j)).iffSeqs_trans
        (((hwin r (j + 1) (n / (2 * b)) hr le_rfl (by omega) (by omega)).right.left.eqSeqs_bit
          hj).iffSeqs_congr (hloc r j hj) (hE'w r j hj).symm)).iffSeqs_symm)
    /-- Conclusions: a position $i<n$ is below $pb$ (both sides are equivalent to $\bot$) or
    lies in a window. -/
    have hbits : DerivesEach (H ∪ {S | ∃ j ≤ n / (2 * b), S ∈ Inv j}) (e + 24) _
        (BitSeq.eqSeqs E' (uadd E Y) n) :=
      DerivesEach.eqSeqs_split (W := par * b)
        (fun i hi hW => (((hzero.mono_hyps Set.subset_union_left).left.eqSeqs_bit
          hW).iffSeqs_symm).iffSeqs_congr (hElow i hW) rfl)
        (fun i hi hW => by
          obtain ⟨r, j, hj, rfl, hr⟩ := winCatCons_position_decomp hb hi hW
          exact hbitw r j hj hi hr)
    /-- Assembly: the unrolled induction over the windows, with one sequent per invariant and
    at most $N$ steps. -/
    have fin := DerivesEach.of_invariant Inv (n / (2 * b)) (ℓ := 1) (fun _ _ => le_rfl) h0
      hstep hbits
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((Nat.div_le_self n (2 * b)).trans (by omega : n ≤ N))) _) _)
    subst hK hEd hE'd hYd
    exact fin'
  case hf => poly_bdd

/-! ### The unsigned iterated sum (specification) -/

section UsumNil

variable {V : Type u}

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-wincat-nil"
  (statement := /-- For the empty list of numbers the concatenation of the window tallies is
    the bit sequence $\underline0$ (every bit is the formula $\bot$). -/)]
theorem winCat_nil (b par : ℕ) :
    (winCat b par fun q => wlist ([] : List (BitSeq V)) (q * b) b) = BitSeq.zero := by
  funext i
  rcases winCat_cases b par (fun q => wlist ([] : List (BitSeq V)) (q * b) b) i with
    h | ⟨q, k, -, h⟩
  · exact h
  · rw [h]
    exact tallyBit_eq_bot (Nat.two_pow_pos k)

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-usumb-nil"
  (statement := /-- The empty unsigned sum is the bit sequence
    $\underline0+\underline0$. -/)]
theorem usumB_nil (b : ℕ) :
    usumB b ([] : List (BitSeq V)) = uadd BitSeq.zero BitSeq.zero := by
  unfold usumB
  rw [winCat_nil, winCat_nil]

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-bounded-zero"
  (statement := /-- The bit sequence $\underline0$ is $(n,1,1)$-bounded for every $n$. -/)]
theorem bounded_zero (n : ℕ) : BitSeq.Bounded (BitSeq.zero : BitSeq V) n 1 1 := by
  intro k _
  unfold BitSeq.zero
  exact ⟨by seq_arith, by seq_arith⟩

end UsumNil

-- PROOF. `winCat b par (fun _ => []) i` is the formula `Formula.bot` for every `i`
-- (`winCat_nil`), so `usumB b [] = uadd BitSeq.zero BitSeq.zero` (`usumB_nil`).
-- `uaddZeroLaw_derivable BitSeq.zero BitSeq.zero n` (its hypotheses by rule `bot`) gives
-- `uadd … i ⟺ Formula.bot`, and a cut with rule `bot` gives `uadd … i ⟹`. Depth `1 + 15`.
@[blueprint "lem:arith-sum-usumnil-derivable"
  (statement := /-- \emph{The empty sum in PTK:} the sequents $\mathrm{usum}_b()_i\Rightarrow$,
    $i<n$, are derivable with depth $18$ and size $c\,(n+1)^c$. -/)]
theorem usumNilLaw_derivable : ∃ c : ℕ, ∀ (V : Type u) (b n : ℕ),
    (usumNilLaw V b n).Derivable 18 (c * (n + 1) ^ c) := by
  obtain ⟨c₁, h₁⟩ := uaddZeroLaw_derivable.{u}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun V b n => ?main⟩
  case main =>
    /-- The size is expressed in $m=n+1$. The empty sum is the bit sequence
    $\underline0+\underline0$: the zero law gives
    $\underline0+\underline0\equiv_n\underline0$, and the bits of $\underline0$ are the
    formula $\bot$. The derivation has depth $16$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + 1 := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m (by omega))
    have hn : n ≤ m := by omega
    let H : Set (Sequent V) := {H | H ∈ (usumNilLaw V b n).hyps}
    have hz : DerivesEach H 18 2 (BitSeq.zeroSeqs (BitSeq.zero : BitSeq V) 0 n) :=
      DerivesEach.zeroSeqs fun i _ _ => Derives.bot_nil.mono_depth
    have h2 := (((h₁ (BitSeq.zero : BitSeq V) BitSeq.zero n 1 1 (bounded_zero n)
      (bounded_zero n)).of_le (d' := 18) (by omega) (polyBound_mono hn le_rfl)).apply (r := m)
      le_rfl (length_uaddZeroLaw_hyps _ _ hn) hz).left
    have fin := Law.Derivable.of_concl_eq (L := usumNilLaw V b n)
      (h2.zeroSeqs_of_eqSeqs_zeroSeqs hz)
      (congrArg (fun X => BitSeq.zeroSeqs X 0 n) (usumB_nil b))
    exact fin
  case hg => poly_bdd

-- PROOF (an equational chain). `E₀, E₁` the two concatenations for `Xs`, `E₀', E₁'` those for
-- `X :: Xs`, `X₀ := blockMask b 0 X`, `X₁ := blockMask b 1 X`. With `≡` for `≡ₙ`:
--   `uadd E₀' E₁' ≡ uadd (uadd E₀ X₀) (uadd E₁ X₁)`   `uaddCongr_derivesEach` with
--                                                     `winCatConsLaw_derivable` (both parities)
--   `            ≡ uadd (uadd E₀ E₁) (uadd X₀ X₁)`   `uaddInterchangeLaw_derivable E₀ X₀ E₁ X₁`
--   `            ≡ uadd (uadd E₀ E₁) X`              `uaddCongr_derivesEach` with
--                                                     `maskSplitLaw_derivable` and reflexivity
-- The left side is `usumB b (X :: Xs)` and the right side `uadd (usumB b Xs) X` by `rfl`.
-- Depth: the congruences at operands of depth `e + 11` (`uadd E₀ X₀`): `e + 26`; the
-- interchange at operands of depth `e + 4`: `e + 36`.
@[blueprint "lem:arith-sum-usumcons-derivable"
  (statement := /-- \emph{The unsigned recurrence in PTK:} for $b\ge1$ and $m+1\le2^b$,
    $\vdash\mathrm{usum}_b(X,X^{(1)},\dots,X^{(m)})\equiv_n
    \mathrm{usum}_b(X^{(1)},\dots,X^{(m)})+X$ is derivable with depth $e+38$ and size
    $c\,((n+m+2^b+1)(M+1))^c$, for operands that are $(n+2b,M,e)$-bounded. -/)]
theorem usumConsLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b : ℕ) (X : BitSeq V)
    (Xs : List (BitSeq V)) (n M e : ℕ), 1 ≤ b → Xs.length + 1 ≤ 2 ^ b →
      (∀ Y ∈ X :: Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
      (usumConsLaw b X Xs n).Derivable (e + 38)
        (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hW⟩ := winCatConsLaw_derivable.{u}
  obtain ⟨c₂, hMs⟩ := maskSplitLaw_derivable.{u}
  obtain ⟨c₃, hIc⟩ := uaddInterchangeLaw_derivable.{u}
  obtain ⟨c₄, hG⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b X Xs n M e hb hm hbd => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. Notation:
    $E_p=\mathrm{cat}_{b,p}(\Lambda)$, $E'_p=\mathrm{cat}_{b,p}(\Lambda')$, $X_p=X|_{b,p}$
    ($p=0,1$); they are $(n,K,e+4)$-bounded with $K=M_1^2(2M_1^3+4)+1+M_1$, and so is $X$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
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
    have w₀ : DerivesEach H (e + 38) _ (BitSeq.eqSeqs E₀' (uadd E₀ X₀) n) :=
      ((hW b 0 X Xs n M₁ e hb (Nat.zero_le 1) hm hbd₁).of_le (d' := e + 38) (by omega)
        (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply_nil rfl
    have w₁ : DerivesEach H (e + 38) _ (BitSeq.eqSeqs E₁' (uadd E₁ X₁) n) :=
      ((hW b 1 X Xs n M₁ e hb le_rfl hm hbd₁).of_le (d' := e + 38) (by omega)
        (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply_nil rfl
    /-- Step 1: $E'_0+E'_1\equiv(E_0+X_0)+(E_1+X_1)$, congruence at operands of depth
    $e+11$. -/
    have s1 : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd E₀' E₁') (uadd (uadd E₀ X₀) (uadd E₁ X₁)) n) :=
      hG H E₀' (uadd E₀ X₀) E₁' (uadd E₁ X₁) n (uaddSize n K) (e + 4 + 7) (e + 38) _ _
        hE₀'.lift_uadd (bounded_uadd_common hE₀ hX₀) hE₁'.lift_uadd
        (bounded_uadd_common hE₁ hX₁) (by omega) w₀ w₁
    /-- Step 2: $(E_0+X_0)+(E_1+X_1)\equiv(E_0+E_1)+(X_0+X_1)$, interchange at operands of
    depth $e+4$. -/
    have s2 : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd (uadd E₀ X₀) (uadd E₁ X₁)) (uadd (uadd E₀ E₁) (uadd X₀ X₁)) n) :=
      ((hIc E₀ X₀ E₁ X₁ n K (e + 4) hE₀ hX₀ hE₁ hX₁).apply_nil rfl).mono_depth
    /-- Step 3: $(E_0+E_1)+(X_0+X_1)\equiv(E_0+E_1)+X$, congruence with the splitting of $X$
    into its two masks. -/
    have s3 : DerivesEach H (e + 38) _
        (BitSeq.eqSeqs (uadd (uadd E₀ E₁) (uadd X₀ X₁)) (uadd (uadd E₀ E₁) X) n) :=
      hG H (uadd E₀ E₁) (uadd E₀ E₁) (uadd X₀ X₁) X n (uaddSize n K) (e + 4 + 7) (e + 38) _ _
        hEE hEE (bounded_uadd_common hX₀ hX₁) hXA.lift_uadd (by omega)
        (DerivesEach.eqSeqs_refl hEE).mono_depth
        ((hMs X b n M₁ e hXn).apply_nil rfl).mono_depth
    /-- Transitivity: the left side is $\mathrm{usum}_b(X,X^{(1)},\dots)$ and the right side
    $\mathrm{usum}_b(X^{(1)},\dots)+X$, by definition. -/
    have fin := (s1.eqSeqs_trans s2).eqSeqs_trans s3
    subst hK
    exact fin
  case hf => poly_bdd

section UsumBounds

variable {V : Type u}

-- GENERAL:
-- HINT: same shape as `bounded_winCat_wlist` above (`intro i hi`, then
-- HINT: `refine ⟨?_, ?_⟩` with the size bound and the depth bound of `SumSem.lean`):
-- HINT: `size_usumB_le (hX : ∀ X ∈ Xs, ∀ k < n + b, (X k).size ≤ M) (hi : i < n) :
-- HINT:   (usumB b Xs i).size ≤ 12 * (Xs.length * (2 ^ b - 1) *
-- HINT:     (2 * (Xs.length * (2 ^ b - 1) * M) + 4) + 1 + 1) * (i + 1) ^ 2` and
-- HINT: `depth_usumB_le (hX : ∀ X ∈ Xs, ∀ k < n + b, (X k).depth ≤ e) (hi : i < n) :
-- HINT:   (usumB b Xs i).depth ≤ e + 11`; their hypotheses are
-- HINT: `fun Y hY' k hk => (hY Y hY' k hk).1` and `… .2`.
-- HINT: What differs from the template: the size bound of `size_usumB_le` has to be
-- HINT: enlarged in two places, `Xs.length * (2 ^ b - 1) ≤ ℓ` (twice; `hℓ`) and
-- HINT: `(i + 1) ^ 2 ≤ n ^ 2` (`Nat.pow_le_pow_left : m ≤ n → ∀ (i : ℕ), m ^ i ≤ n ^ i`, from
-- HINT: `hi`), with `Nat.mul_le_mul : a ≤ b → c ≤ d → a * c ≤ b * d`, `Nat.mul_le_mul_left`,
-- HINT: `Nat.mul_le_mul_right` and `Nat.add_le_add_right` (or `gcongr`).
@[blueprint "aux:arithimpl-sumu-bounded-usumb"
  (statement := /-- If the numbers $X^{(1)},\dots,X^{(m)}$ are $(n+b,M,e)$-bounded and
    $m(2^b-1)\le\ell$, their unsigned sum $\mathrm{usum}_b$ is
    $(n,\ 12\,(\ell(2\ell M+4)+2)\,n^2,\ e+11)$-bounded. -/)]
theorem bounded_usumB {Ys : List (BitSeq V)} {b n M e ℓ : ℕ}
    (hY : ∀ Y ∈ Ys, BitSeq.Bounded Y (n + b) M e) (hℓ : Ys.length * (2 ^ b - 1) ≤ ℓ) :
    BitSeq.Bounded (usumB b Ys) n (12 * (ℓ * (2 * (ℓ * M) + 4) + 1 + 1) * n ^ 2) (e + 11) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · have h1 := size_usumB_le (b := b) (Xs := Ys) (n := n) (M := M)
      (fun Y hY' k hk => (hY Y hY' k hk).1) hi
    have h2 : Ys.length * (2 ^ b - 1) * (2 * (Ys.length * (2 ^ b - 1) * M) + 4) + 1 + 1 ≤
        ℓ * (2 * (ℓ * M) + 4) + 1 + 1 := by
      have h3 : Ys.length * (2 ^ b - 1) * M ≤ ℓ * M := Nat.mul_le_mul_right M hℓ
      have h4 : 2 * (Ys.length * (2 ^ b - 1) * M) + 4 ≤ 2 * (ℓ * M) + 4 := by omega
      have h5 : Ys.length * (2 ^ b - 1) * (2 * (Ys.length * (2 ^ b - 1) * M) + 4) ≤
          ℓ * (2 * (ℓ * M) + 4) := Nat.mul_le_mul hℓ h4
      omega
    have h6 : (i + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (usumB b Ys i).size
        ≤ 12 * (Ys.length * (2 ^ b - 1) * (2 * (Ys.length * (2 ^ b - 1) * M) + 4) + 1 + 1) *
            (i + 1) ^ 2 := h1
      _ ≤ 12 * (ℓ * (2 * (ℓ * M) + 4) + 1 + 1) * n ^ 2 := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h6
  · exact depth_usumB_le (fun Y hY' k hk => (hY Y hY' k hk).2) hi

end UsumBounds

-- PROOF (an unrolled induction over the numbers). `Ys t` the list of the last `t` numbers
-- (`exists_suffix_chain`: `Ys 0 = []`, `Ys (t+1) = X :: Ys t`, `Ys m = Xs`),
--   `Inv t := BitSeq.eqSeqs (usumB b (Ys t)) (usumB b' (Ys t)) n`   (`2 n` sequents).
-- Base: `usumB b [] = usumB b' []` as bit sequences (`usumB_nil`): reflexivity.
-- Step: `usumB b (X :: Ys t) ≡ uadd (usumB b (Ys t)) X`     `usumConsLaw_derivable b`
--       `                   ≡ uadd (usumB b' (Ys t)) X`    `uaddCongr_derivesEach`, `Inv t`
--       `                   ≡ usumB b' (X :: Ys t)`        `usumConsLaw_derivable b'`, reversed.
-- `DerivesEach.of_invariant` with `ℓ := 2 n` and `m` steps: `m` times a polynomial.
-- Depth: `usumConsLaw` (`e + 38`); the congruence at operands of depth `e + 11` (`e + 26`).
@[blueprint "lem:arith-sum-usumblock-derivable"
  (statement := /-- \emph{Independence of the block length in PTK:} for $b,b'\ge1$ and
    $m\le2^b,2^{b'}$, $\vdash\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})\equiv_n
    \mathrm{usum}_{b'}(X^{(1)},\dots,X^{(m)})$ is derivable with depth $e+40$ and size
    $c\,((n+m+2^b+2^{b'}+1)(M+1))^c$, for operands that are $(n+2b+2b',M,e)$-bounded. -/)]
theorem usumBlockLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b b' : ℕ) (Xs : List (BitSeq V))
    (n M e : ℕ), 1 ≤ b → 1 ≤ b' → Xs.length ≤ 2 ^ b → Xs.length ≤ 2 ^ b' →
      (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b + 2 * b') M e) →
      (usumBlockLaw b b' Xs n).Derivable (e + 40)
        (c * ((n + Xs.length + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumConsLaw_derivable.{u}
  obtain ⟨c₂, hG⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b b' Xs n M e hb hb' hmb hmb'
    hbd => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b+2^{b'})$. The lists
    $L_t$ of the last $t$ numbers ($t\le m$): $L_0=()$, $L_{t+1}=(X,L_t)$, $L_m$ is the whole
    list. The sums $\mathrm{usum}_b(L_t)$, $\mathrm{usum}_{b'}(L_t)$ and the numbers are
    $(n,K,e+11)$-bounded with $K=12\,(M_1^2(2M_1^3+4)+2)\,n^2+M_1$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain Xs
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
    have hline : ∀ t k, t ≤ k → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
        (BitSeq.eqSeqs (usumB b (Ys t)) (usumB b' (Ys t)) n) := fun t k htk =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨t, htk, hS⟩) (hS t) (hS' t)).mono_depth
    /-- Base: both sums of the empty list are the bit sequence $\underline0+\underline0$:
    reflexivity. -/
    have h0 : DerivesEach H (e + 40) _ (Inv 0) :=
      ((DerivesEach.eqSeqs_refl (hS 0)).mono_depth (d' := e + 40)).of_eq (by
        change _ = BitSeq.eqSeqs (usumB b (Ys 0)) (usumB b' (Ys 0)) n
        rw [hY0, usumB_nil, usumB_nil])
    /-- Step ($t<m$, $L_{t+1}=(X,L_t)$): the recurrence for the block length $b$, the
    congruence of addition with the lines of $\mathrm{Inv}_t$, and the recurrence for $b'$,
    reversed:
    $\mathrm{usum}_b(X,L_t)\equiv\mathrm{usum}_b(L_t)+X\equiv\mathrm{usum}_{b'}(L_t)+X\equiv
    \mathrm{usum}_{b'}(X,L_t)$. -/
    have hstep' : ∀ t Xt, t < Xs.length → Xt ∈ Xs →
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
          (BitSeq.eqSeqs (usumB b (Xt :: Ys t)) (usumB b' (Xt :: Ys t)) n) :=
      fun t Xt ht hXt =>
      ((((hUc b Xt (Ys t) n M₁ e hb (hlenb t ht) (fun Z hZ =>
          (hbdc t Xt hXt Z hZ).mono (by omega) le_rfl le_rfl)).of_le (d' := e + 40) (by omega)
          (polyBound_mono (n' := M₁) (hszb t) le_rfl)).apply_nil rfl).eqSeqs_trans
        (hG _ (usumB b (Ys t)) (usumB b' (Ys t)) Xt Xt n K (e + 11) (e + 40) _ _ (hS t) (hS' t)
          (hXK Xt hXt) (hXK Xt hXt) (by omega) (hline t t le_rfl)
          (DerivesEach.eqSeqs_refl (hXK Xt hXt)).mono_depth)).eqSeqs_trans
        (((hUc b' Xt (Ys t) n M₁ e hb' (hlenb' t ht) (fun Z hZ =>
          (hbdc t Xt hXt Z hZ).mono (by omega) le_rfl le_rfl)).of_le (d' := e + 40) (by omega)
          (polyBound_mono (n' := M₁) (hszb' t) le_rfl)).apply_nil rfl).eqSeqs_symm
    have hstep : ∀ t < Xs.length,
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _ (Inv (t + 1)) := fun t ht => by
      obtain ⟨Xt, hXt, heq⟩ := hYs t ht
      exact (hstep' t Xt ht hXt).of_eq (by
        change _ = BitSeq.eqSeqs (usumB b (Ys (t + 1))) (usumB b' (Ys (t + 1))) n
        rw [heq])
    /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $2n$ sequents per invariant;
    the conclusion is the last invariant. -/
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 40) _
        (BitSeq.eqSeqs (usumB b Xs) (usumB b' Xs) n) :=
      (hline Xs.length Xs.length le_rfl).of_eq (by rw [hYm])
    have fin := DerivesEach.of_invariant Inv Xs.length (ℓ := 2 * n)
      (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hmM) _) _)
    subst hK
    exact fin'
  case hf => poly_bdd

/-! ### Complement -/

section Compl

variable {V : Type u}

-- GENERAL:
-- HINT: same shape as `bounded_blockMask` above (`intro k hk`, unfold the definition,
-- HINT: `split_ifs`, one bound per branch). `BitSeq.compl B X k` is
-- HINT: `if k < B then neg (X k) else Formula.bot`. In the first branch use `hX k hk` and
-- HINT: `Formula.size_neg : (neg A).size = A.size + 1`, `Formula.depth_neg :
-- HINT: (neg A).depth = A.depth + 1` (the tactic `seq_arith` rewrites with both and calls
-- HINT: `omega`); the second branch is the one of the template (`Formula.bot` is `thr 1 []`,
-- HINT: of size `1` and depth `1`).
@[blueprint "aux:arithimpl-sumu-bounded-compl"
  (statement := /-- If $X$ is $(n,M,e)$-bounded, its complement on $B$ bits is
    $(n,M+1,e+1)$-bounded. -/)]
theorem bounded_compl {X : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e) (B : ℕ) :
    BitSeq.Bounded (BitSeq.compl B X) n (M + 1) (e + 1) := by
  intro k hk
  unfold BitSeq.compl
  split_ifs with h
  · exact ⟨by
      have := (hX k hk).1
      simp only [Formula.size_neg]
      omega, by
      have := (hX k hk).2
      simp only [Formula.depth_neg]
      omega⟩
  · exact ⟨by simp [Formula.bot], by simp [Formula.bot]⟩

-- GENERAL:
-- HINT: same shape as `bounded_blockMask` above (`intro k hk`, unfold the definition,
-- HINT: `split_ifs`, one bound per branch). `BitSeq.ofNat c k` is
-- HINT: `if c.testBit k then Formula.top else Formula.bot`, where `Formula.top` is `thr 0 []` and
-- HINT: `Formula.bot` is `thr 1 []`: both have size `1` and depth `1` (`Formula.size_thr :
-- HINT: (thr j As).size = sizeList As + 1`, `Formula.depth_thr : (thr j As).depth =
-- HINT: depthList As + 1`; the tactic `seq_arith` rewrites with both and calls `omega`). There is
-- HINT: no hypothesis on a bit sequence here: both branches are like the second branch of the
-- HINT: template.
@[blueprint "aux:arithimpl-sumu-bounded-ofnat"
  (statement := /-- The constant bit sequence $\underline c$ is $(n,1,1)$-bounded for every
    $n$. -/)]
theorem bounded_ofNat (c n : ℕ) : BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n 1 1 := by
  intro k _
  unfold BitSeq.ofNat
  split_ifs
  · exact ⟨by seq_arith, by seq_arith⟩
  · exact ⟨by seq_arith, by seq_arith⟩

@[blueprint "aux:arithimpl-sumu-compl-disjoint"
  (statement := /-- For a bit $X_i$ of size $\le M$ and depth $\le e$ and $D\ge e+3$: if
    $X_i\Rightarrow$ is derivable with depth $D$ and size $t$ in the case $i\ge B$, then the
    four sequents that say that $X$ and its complement on $B$ bits are disjoint at position
    $i$ with disjunction the $i$-th bit of $\underline{2^B-1}$ are derivable with depth $D$
    and size $c_1(M+1)+c_2(t+M+1)$ for constants $c_1,c_2$. -/)]
theorem uaddCompl_disjoint_derivesEach {hyps : Set (Sequent V)} (X : BitSeq V) (B i : ℕ)
    {M e D t : ℕ} (hX : (X i).size ≤ M ∧ (X i).depth ≤ e) (hD : e + 3 ≤ D)
    (hz : B ≤ i → Derives hyps D t ([X i] ⟹ [])) :
    DerivesEach hyps D
      ((uaddDisjointNegLaw (var 0) : Law (Fin 1)).stepConst * (M + 1) +
        (uaddDisjointZeroLaw (var 0) : Law (Fin 1)).stepConst * (t + M + 1))
      (uaddDisjointSeqs (X i) (BitSeq.compl B X i) (BitSeq.ofNat (2 ^ B - 1) i)) := by
  by_cases h : i < B
  · /-- Below $B$: the bits are $X_i$, $\neg X_i$ and $\top$. -/
    have hG : BitSeq.compl B X i = neg (X i) := ite_eq_left h
    have hT : (BitSeq.ofNat (2 ^ B - 1) : BitSeq V) i = Formula.top :=
      ite_eq_left (by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h)
    rw [hG, hT]
    exact ((Law.derivable_of_abstract _ uaddDisjointNegLaw_valid (k := 3) (by decide) _
      (uaddDisjointNegLaw_subst (X i)) (bdd_vecCons hX bdd_vecEmpty)).apply_nil
        rfl).mono_bounds hD (Nat.le_add_right _ _)
  · /-- From $B$ on: the bits are $X_i$ (false by the hypothesis), $\bot$ and $\bot$. -/
    have hG : BitSeq.compl B X i = Formula.bot := ite_eq_right h
    have hT : (BitSeq.ofNat (2 ^ B - 1) : BitSeq V) i = Formula.bot :=
      ite_eq_right (by rw [Nat.testBit_two_pow_sub_one]; simpa using h)
    rw [hG, hT]
    exact (Law.step_of_abstract _ uaddDisjointZeroLaw_valid (k := 3) (by decide) _
      (uaddDisjointZeroLaw_subst (X i)) (bdd_vecCons hX bdd_vecEmpty) hD
      (DerivesEach.single (hz (not_lt.1 h)))).mono_bounds le_rfl (Nat.le_add_left _ _)

end Compl

-- PROOF. `G := BitSeq.compl B X`, `F := BitSeq.ofNat (2^B - 1)`. For `i < B` the bits are
-- `X i`, `neg (X i)`, `Formula.top`; for `i ≥ B` they are `X i` (false by the hypothesis of the
-- law), `Formula.bot`, `Formula.bot`: the four sequents of `uaddDisjointSeqs (X i) (G i) (F i)`
-- are an instance of `uaddDisjointNegLaw`, resp. of `uaddDisjointZeroLaw`
-- (`uaddCompl_disjoint_derivesEach`); then `uaddDisjoint_derivesEach`.
-- Depth: `G` has depth `e + 1`: carry recurrence `e + 13`.
@[blueprint "lem:arith-sum-uaddcompl-derivable"
  (statement := /-- \emph{Complement in PTK:} the law
    $(X_i\Rightarrow)\ (B\le i<n)\vdash X+\overline X^{(B)}\equiv_n\underline{2^B-1}$ is
    derivable with depth $e+15$ and size $c\,((n+1)(M+1))^c$, for an $(n,M,e)$-bounded
    operand. -/)]
theorem uaddComplLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (X : BitSeq V) (B n M e : ℕ),
    BitSeq.Bounded X n M e →
      (uaddComplLaw X B n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cD, hDj⟩ := uaddDisjoint_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} X B n M e hX =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    /-- $X$ and its complement $G$ on $B$ bits are $(n,M+1,e+1)$-bounded and disjoint with
    disjunction $\underline{2^B-1}$, position by position (from $B$ on by the hypotheses
    $X_i\Rightarrow$ of the law): addition of disjoint operands. The derivation has depth
    $e+13$. -/
    have fin := (hDj {H | H ∈ (uaddComplLaw X B n).hyps} X (BitSeq.compl B X)
      (BitSeq.ofNat (2 ^ B - 1)) n (M + 1) (e + 1) (e + 15) _ hX.mono_bdd (bounded_compl hX B)
      (bounded_ofNat _ n).mono_bdd (by omega)
      (fun i hi => uaddCompl_disjoint_derivesEach X B i (hX i hi) (by omega)
        (fun hB => (derives_zero_of_hyp (BitSeq.mem_zeroSeqs.2 ⟨i, hB, hi, rfl⟩)
          (hX i hi)).mono_depth))).left
    exact fin
  case hf => poly_bdd

/-! ### A summand of a small sum is small -/

section HighCancel

variable {V : Type u}

/-- The step of the law of the summand of a small sum (downwards): at two consecutive
positions the sum bits imply `z`, `z'`, which are false, as are `g`, `g'`; with the carry
recurrence `k' ⟺ maj(u, g, k)` and the invariant `u' ⟹` at the upper position conclude the
invariant `u ⟹` at the lower position. -/
@[blueprint "aux:arithimpl-sumu-highcancelsteplaw"
  (statement := /-- The law $(u\oplus g\oplus k\Rightarrow z),\ (z\Rightarrow),\
    (g\Rightarrow),\ k'\Leftrightarrow\mathrm{maj}(u,g,k),\ (u'\oplus g'\oplus k'\Rightarrow
    z'),\ (z'\Rightarrow),\ (g'\Rightarrow),\ (u'\Rightarrow)\vdash(u\Rightarrow)$ over eight
    formulas: if $u$ were true, the carry $k'$ would be true, and so would the sum bit at the
    upper position. -/)]
def uaddHighCancelStepLaw (u g z k k' u' g' z' : Formula V) : Law V where
  hyps := [[xor3 u g k] ⟹ [z], [z] ⟹ [], [g] ⟹ []] ++ Formula.iffSeqs k' (maj3 u g k) ++
    [[xor3 u' g' k'] ⟹ [z'], [z'] ⟹ [], [g'] ⟹ [], [u'] ⟹ []]
  concl := [[u] ⟹ []]

@[blueprint "aux:arithimpl-sumu-highcancelsteplaw-valid"
  (statement := /-- The step law of the summand of a small sum is valid over eight atoms. -/)]
theorem uaddHighCancelStepLaw_valid :
    (uaddHighCancelStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      Law (Fin 8)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-sumu-highcancelsteplaw-subst"
  (statement := /-- The step law of the summand of a small sum at $u,g,z,k,k',u',g',z'$ is the
    instance of the abstract law. -/)]
theorem uaddHighCancelStepLaw_subst (u g z k k' u' g' z' : Formula V) :
    (uaddHighCancelStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) :
      Law (Fin 8)).subst ![u, g, z, k, k', u', g', z'] =
      uaddHighCancelStepLaw u g z k k' u' g' z' := rfl

-- HINT: same shape as `uaddSplitStep_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per entry
-- HINT: of the vector, closed by `bdd_vecEmpty`); here the vector has eight entries. The bits at
-- HINT: position `i`: `hU i (Nat.lt_of_succ_lt hi)` and likewise for `G`, `Z`; the bits at
-- HINT: position `i + 1`: `hU (i + 1) hi` and likewise; the two carries:
-- HINT: `size_depth_carry_le (hX : BitSeq.Bounded X n M e) (hY : BitSeq.Bounded Y n M e)
-- HINT:   (hi : i ≤ n) : (carry X Y i).size ≤ carrySize n M ∧ (carry X Y i).depth ≤ e + 3`
-- HINT: at the positions `i` and `i + 1` (both are `≤ n` because `i + 1 < n`; `by omega`).
-- HINT: `bdd_mono` proves its side conditions by `omega`.
@[blueprint "aux:arithimpl-sumu-highcancelstep-atoms"
  (statement := /-- For $(n,M,e)$-bounded $U,G,Z$ and $i+1<n$: the eight formulas $U_i$,
    $G_i$, $Z_i$, $C_i(U,G)$, $C_{i+1}(U,G)$, $U_{i+1}$, $G_{i+1}$, $Z_{i+1}$ have size
    $\le M+\mathrm{carrySize}(n,M)$ and depth $\le e+3$. -/)]
theorem uaddHighCancelStep_atoms {U G Z : BitSeq V} {n M e i : ℕ} (hU : BitSeq.Bounded U n M e)
    (hG : BitSeq.Bounded G n M e) (hZ : BitSeq.Bounded Z n M e) (hi : i + 1 < n) :
    ∀ v, (![U i, G i, Z i, carry U G i, carry U G (i + 1), U (i + 1), G (i + 1),
        Z (i + 1)] v).size ≤ M + carrySize n M ∧
      (![U i, G i, Z i, carry U G i, carry U G (i + 1), U (i + 1), G (i + 1),
        Z (i + 1)] v).depth ≤ e + 3 := by
  intro v
  fin_cases v <;>
    simp only [] <;>
    refine ⟨?_, ?_⟩
  · exact (hU i (by omega)).1.trans (Nat.le_add_right _ _)
  · exact (hU i (by omega)).2.trans (by omega)
  · exact (hG i (by omega)).1.trans (Nat.le_add_right _ _)
  · exact (hG i (by omega)).2.trans (by omega)
  · exact (hZ i (by omega)).1.trans (Nat.le_add_right _ _)
  · exact (hZ i (by omega)).2.trans (by omega)
  · exact (size_depth_carry_le hU hG (by omega)).1.trans (Nat.le_add_left _ _)
  · exact (size_depth_carry_le hU hG (by omega)).2.trans (by omega)
  · exact (size_depth_carry_le hU hG (by omega)).1.trans (Nat.le_add_left _ _)
  · exact (size_depth_carry_le hU hG (by omega)).2.trans (by omega)
  · exact (hU (i + 1) hi).1.trans (Nat.le_add_right _ _)
  · exact (hU (i + 1) hi).2.trans (by omega)
  · exact (hG (i + 1) hi).1.trans (Nat.le_add_right _ _)
  · exact (hG (i + 1) hi).2.trans (by omega)
  · exact (hZ (i + 1) hi).1.trans (Nat.le_add_right _ _)
  · exact (hZ (i + 1) hi).2.trans (by omega)

@[blueprint "aux:arithimpl-sumu-highcancel-inv-mem"
  (statement := /-- For $m\le n-1$ the sequent $U_m\Rightarrow$ is the line of the invariant
    number $n-1-m$ of the downward induction (whose $k$-th invariant is
    $U_{n-1-k}\Rightarrow$). -/)]
theorem uaddHighCancelInv_mem (U : BitSeq V) {m n : ℕ} (hm : m ≤ n - 1) :
    ([U m] ⟹ []) ∈ [[U (n - 1 - (n - 1 - m))] ⟹ ([] : List (Formula V))] := by
  rw [Nat.sub_sub_self hm]
  exact List.mem_singleton_self _

end HighCancel

-- PROOF. `k i := carry U G i`. For `W ≤ i`, `i + 1 < n`, the law `uaddHighCancelStepLaw` over
-- the 8 atoms `u, g, z, k, k', u', g', z'` (the bits of `U`, `G`, `Z` and the carries at `i`
-- and `i + 1`),
--   `(xor3 u g k ⟹ z), (z ⟹), (g ⟹), k' ⟺ maj3 u g k, (xor3 u' g' k' ⟹ z'), (z' ⟹), (g' ⟹),
--    (u' ⟹) ⊢ (u ⟹)`,
-- with the hypotheses of the law and the carry recurrence gives `U i ⟹` from `U (i+1) ⟹`.
-- Downward unrolled induction: `Inv j := [[U (n - 1 - j)] ⟹ []]`, `j ≤ n - 1 - W`; base: the
-- hypothesis `U (n-1) ⟹`. (Nothing to prove if `n ≤ W`.)
@[blueprint "lem:arith-sum-uaddhighcancel-derivable"
  (statement := /-- \emph{A summand of a small sum is small, in PTK:} the law
    $U+G\equiv_nZ,\ (G_i\Rightarrow),(Z_i\Rightarrow)\ (W\le i<n),\ (U_{n-1}\Rightarrow)\vdash
    (U_i\Rightarrow)\ (W\le i<n)$ is derivable with depth $e+15$ and size
    $c\,((n+1)(M+1))^c$, for $(n,M,e)$-bounded operands. -/)]
theorem uaddHighCancelLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (U G Z : BitSeq V)
    (W n M e : ℕ), BitSeq.Bounded U n M e → BitSeq.Bounded G n M e → BitSeq.Bounded Z n M e →
      (uaddHighCancelLaw U G Z W n).Derivable (e + 15) (c * ((n + 1) * (M + 1)) ^ c) := by
  obtain ⟨cR, hRec⟩ := carryRec_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} U G Z W n M e hU hG hZ =>
    Law.Derivable.of_le ?core le_rfl (hc n M)⟩
  case core =>
    by_cases hWn : W < n
    · /-- The induction runs \emph{downwards} from the position $n-1$: the invariant number
      $k$ is the one sequent $\mathrm{Inv}_k=(U_{n-1-k}\Rightarrow)$, for $k\le n-1-W$. The
      derivation has depth $e+12$ (the carry recurrence). -/
      let H : Set (Sequent V) := {H | H ∈ (uaddHighCancelLaw U G Z W n).hyps}
      let Inv : ℕ → List (Sequent V) := fun k => [[U (n - 1 - k)] ⟹ []]
      /-- The hypotheses of the law: $(U+G)_i\Leftrightarrow Z_i$ ($i<n$),
      $G_i\Rightarrow$, $Z_i\Rightarrow$ ($W\le i<n$), $U_{n-1}\Rightarrow$; and the lines of
      the invariants. -/
      have hS : ∀ k, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _
          (BitSeq.eqSeqs (uadd U G) Z n) := fun k =>
        (DerivesEach.eqSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hP))))
          (bounded_uadd_common hU hG) hZ.lift_uadd).mono_depth
      have hG0 : ∀ k, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _
          (BitSeq.zeroSeqs G W n) := fun k =>
        (DerivesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hP))))
          (fun i _ hb => hG i hb)).mono_depth
      have hZ0 : ∀ k, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _
          (BitSeq.zeroSeqs Z W n) := fun k =>
        (DerivesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl (List.mem_append_left _
          (List.mem_append_right _ hP))) (fun i _ hb => hZ i hb)).mono_depth
      have hline : ∀ m k, m < n → n - 1 - m ≤ k →
          Derives (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _ ([U m] ⟹ []) :=
        fun m k hm hk => (derives_zero_of_hyp
          (Or.inr ⟨n - 1 - m, hk, uaddHighCancelInv_mem U (by omega)⟩) (hU m hm)).mono_depth
      /-- Base ($\mathrm{Inv}_0$): the hypothesis $U_{n-1}\Rightarrow$ of the law. -/
      have h0 : DerivesEach H (e + 15) _ (Inv 0) :=
        DerivesEach.single (derives_zero_of_hyp
          (List.mem_append_right _ (List.mem_singleton_self _))
          (hU (n - 1) (by omega))).mono_depth
      /-- One position down ($W\le i$, $i+1<n$): the step law at $u=U_i$, $g=G_i$, $z=Z_i$,
      $k=C_i(U,G)$, $k'=C_{i+1}(U,G)$, $u'=U_{i+1}$, $g'=G_{i+1}$, $z'=Z_{i+1}$ gives
      $U_i\Rightarrow$ from the hypotheses of the law at $i$ and $i+1$, the carry recurrence
      at $i$ and the line $U_{i+1}\Rightarrow$ of the invariant number $n-1-(i+1)$. -/
      have hdown : ∀ i k, W ≤ i → i + 1 < n → n - 1 - (i + 1) ≤ k →
          DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _ [[U i] ⟹ []] :=
        fun i k hW hi hk =>
        Law.step_of_abstract _ uaddHighCancelStepLaw_valid (k := 6) (by decide) _
          (uaddHighCancelStepLaw_subst (U i) (G i) (Z i) (carry U G i) (carry U G (i + 1))
            (U (i + 1)) (G (i + 1)) (Z (i + 1)))
          (uaddHighCancelStep_atoms hU hG hZ hi) (by omega)
          (((DerivesEach.cons ((hS k).eqSeqs_bit (Nat.lt_of_succ_lt hi)).iff_mp <|
            DerivesEach.cons ((hZ0 k).zeroSeqs_bit hW (Nat.lt_of_succ_lt hi)) <|
            DerivesEach.single ((hG0 k).zeroSeqs_bit hW (Nat.lt_of_succ_lt hi))).append
            (hRec _ U G n M e i hU hG (Nat.lt_of_succ_lt hi)).mono_depth).append
            (DerivesEach.cons ((hS k).eqSeqs_bit hi).iff_mp <|
              DerivesEach.cons ((hZ0 k).zeroSeqs_bit (Nat.le_succ_of_le hW) hi) <|
              DerivesEach.cons ((hG0 k).zeroSeqs_bit (Nat.le_succ_of_le hW) hi) <|
              DerivesEach.single (hline (i + 1) k hi hk)))
      /-- Step ($k<n-1-W$): $\mathrm{Inv}_{k+1}$ at the position $i=n-1-(k+1)$. -/
      have hstep : ∀ k < n - 1 - W,
          DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 15) _ (Inv (k + 1)) := fun k hk =>
        hdown (n - 1 - (k + 1)) k (by omega) (by omega) (by omega)
      /-- Conclusions ($W\le i<n$): $U_i\Rightarrow$ is the line of the invariant number
      $n-1-i$. -/
      have hconcl : DerivesEach (H ∪ {S | ∃ j ≤ n - 1 - W, S ∈ Inv j}) (e + 15) _
          (BitSeq.zeroSeqs U W n) :=
        DerivesEach.zeroSeqs fun i hW hi => hline i (n - 1 - W) hi (by omega)
      /-- Assembly: the unrolled induction with one sequent per invariant and at most $n$
      steps. -/
      have fin := DerivesEach.of_invariant Inv (n - 1 - W) (ℓ := 1) (fun _ _ => le_rfl) h0
        hstep hconcl
      have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega : n - 1 - W ≤ n)) _) _)
      exact fin'
    · /-- If $n\le W$ the law has no conclusion. -/
      exact DerivesEach.zeroSeqs fun i hW hi => absurd (lt_of_le_of_lt hW hi) hWn
  case hf => poly_bdd

/-! ### The magnitude bound -/

section UsumHigh

variable {V : Type u}

/-! #### (iii) Constant bits -/

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-ofnat-eq-bot"
  (statement := /-- For $c<2^W$ and $i\ge W$ the $i$-th bit of the constant bit sequence
    $\underline c$ is the formula $\bot$. -/)]
theorem ofNat_eq_bot {c W i : ℕ} (h : c < 2 ^ W) (hi : W ≤ i) :
    (BitSeq.ofNat c : BitSeq V) i = Formula.bot :=
  ite_eq_right (by
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))]
    exact Bool.false_ne_true)

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-compl-eq-bot"
  (statement := /-- For $i\ge B$ the $i$-th bit of the complement of $X$ on $B$ bits is the
    formula $\bot$. -/)]
theorem compl_eq_bot (X : BitSeq V) {B i : ℕ} (hi : B ≤ i) :
    BitSeq.compl B X i = Formula.bot :=
  ite_eq_right (not_lt.2 hi)

/-! #### (ii) Lengths of lists of sequents, and the slack constants -/

-- GENERAL:
@[blueprint "aux:arithimpl-sumu-length-zeroseqs-append"
  (statement := /-- The two lists $(X_i\Rightarrow)_{W\le i<n}$, $(Y_i\Rightarrow)_{W\le i<n}$
    have together at most $2n$ sequents. -/)]
theorem length_zeroSeqs_append_le (X Y : BitSeq V) (W n : ℕ) :
    (BitSeq.zeroSeqs X W n ++ BitSeq.zeroSeqs Y W n).length ≤ 2 * n := by
  simp only [List.length_append, BitSeq.length_zeroSeqs]
  omega

-- HINT: same shape as `length_zeroSeqs_append_le` directly above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`). The hypotheses of the
-- HINT: law are `BitSeq.zeroSeqs X B n` (unfold `uaddComplLaw`); use
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-sumu-length-ucompl-hyps"
  (statement := /-- The complement law at the horizon $n$ has at most $n$ hypothesis
    sequents. -/)]
theorem length_uaddComplLaw_hyps (X : BitSeq V) (B n : ℕ) :
    (uaddComplLaw X B n).hyps.length ≤ n := by
  simp only [uaddComplLaw, BitSeq.length_zeroSeqs]
  omega

-- HINT: same shape as `length_zeroSeqs_append_le` above (`simp only` with the definition of the
-- HINT: law and the lengths of the lists, then `omega`). The hypotheses of the law are
-- HINT: `BitSeq.eqSeqs (uadd U G) Z n ++ BitSeq.zeroSeqs G W n ++ BitSeq.zeroSeqs Z W n ++
-- HINT: [[U (n - 1)] ⟹ []]` (unfold `uaddHighCancelLaw`); use `List.length_append`,
-- HINT: `BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) : (BitSeq.eqSeqs X Y n).length = 2 * n`,
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`,
-- HINT: `List.length_cons`, `List.length_nil`. Count: `2 n + (n - W) + (n - W) + 1`.
@[blueprint "aux:arithimpl-sumu-length-uhighcancel-hyps"
  (statement := /-- The law of the summand of a small sum at the horizon $n$ has at most
    $4n+1$ hypothesis sequents. -/)]
theorem length_uaddHighCancelLaw_hyps (U G Z : BitSeq V) (W n : ℕ) :
    (uaddHighCancelLaw U G Z W n).hyps.length ≤ 4 * n + 1 := by
  simp only [uaddHighCancelLaw, List.length_append, List.length_cons, List.length_nil,
    BitSeq.length_eqSeqs, BitSeq.length_zeroSeqs]
  omega

@[blueprint "aux:arithimpl-sumu-high-const-succ"
  (statement := /-- For $t<m$: $(m-t)\,p=(m-(t+1))\,p+p$ (the slack constants
    $c_t=(m-t)(2^B-1)$ satisfy $c_t=c_{t+1}+(2^B-1)$). -/)]
theorem usumHigh_const_succ {m t : ℕ} (p : ℕ) (ht : t < m) :
    (m - t) * p = (m - (t + 1)) * p + p := by
  rw [← Nat.add_one_mul (m - (t + 1)) p]
  congr 1
  omega

@[blueprint "aux:arithimpl-sumu-high-const-lt"
  (statement := /-- The slack constants are below $2^W$:
    $(m-t)(2^B-1)<2^{B+\lceil\log_2(m+1)\rceil}$. -/)]
theorem usumHigh_const_lt (m t B : ℕ) :
    (m - t) * (2 ^ B - 1) < 2 ^ (B + Nat.clog 2 (m + 1)) :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le m t)) (mul_two_pow_sub_one_lt m B)

end UsumHigh

@[blueprint "aux:arithimpl-sumu-high-step"
  (statement := /-- \emph{The step of the magnitude bound.} There is $c$ such that the
    following holds. Let $b\ge1$, let $X,Y^{(1)},\dots,Y^{(k)}$ ($k+1\le2^b$) be
    $(n+2b,M,e)$-bounded, $S=\mathrm{usum}_b(Y^{(1)},\dots,Y^{(k)})$,
    $S'=\mathrm{usum}_b(X,Y^{(1)},\dots,Y^{(k)})$, $B\le W$, $W+3\le n$ and
    $a+(2^B-1)<2^W$. If from $\mathcal H$ are derivable, with depth $e+46$ and sizes
    $t_1,t_2$: the sequents $X_i\Rightarrow$ ($B\le i<n$), and the sequents $S_i\Rightarrow$,
    $(S+\underline{a+2^B-1})_i\Rightarrow$ ($W\le i<n$); then the sequents $S'_i\Rightarrow$,
    $(S'+\underline a)_i\Rightarrow$ ($W\le i<n$) are derivable from $\mathcal H$ with depth
    $e+46$ and size $c\,((n+1)(M+t_1+t_2+k+2^b+1))^c$. (If $S+a+2^B-1<2^W$ and $X\le2^B-1$,
    then $S'+a=S+X+a<2^W$: with $G=2^B-1-X$ the sum $(S'+a)+G=S+(a+2^B-1)$ is below $2^W$ and
    does not wrap around, because $S'+a<2^{W+2}$.) -/)]
theorem usumHigh_step_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (b : ℕ)
    (X : BitSeq V) (Ys : List (BitSeq V)) (B W a n M e t₁ t₂ : ℕ), 1 ≤ b →
    Ys.length + 1 ≤ 2 ^ b → B ≤ W → W + 3 ≤ n → a + (2 ^ B - 1) < 2 ^ W →
    (∀ Y ∈ X :: Ys, BitSeq.Bounded Y (n + 2 * b) M e) →
    DerivesEach hyps (e + 46) t₁ (BitSeq.zeroSeqs X B n) →
    DerivesEach hyps (e + 46) t₂ (BitSeq.zeroSeqs (usumB b Ys) W n ++
      BitSeq.zeroSeqs (uadd (usumB b Ys) (BitSeq.ofNat (a + (2 ^ B - 1)))) W n) →
    DerivesEach hyps (e + 46) (c * ((n + 1) * (M + t₁ + t₂ + Ys.length + 2 ^ b + 1)) ^ c)
      (BitSeq.zeroSeqs (usumB b (X :: Ys)) W n ++
        BitSeq.zeroSeqs (uadd (usumB b (X :: Ys)) (BitSeq.ofNat a)) W n) := by
  obtain ⟨c₁, hUc⟩ := usumConsLaw_derivable.{u}
  obtain ⟨c₂, hHi⟩ := uaddHighLaw_derivable.{u}
  obtain ⟨c₃, hGr⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨c₄, hAs⟩ := uaddAssocLaw_derivable.{u}
  obtain ⟨c₅, hIc⟩ := uaddInterchangeLaw_derivable.{u}
  obtain ⟨c₆, hCo⟩ := uaddComplLaw_derivable.{u}
  obtain ⟨c₇, hOn⟩ := ofNatAddLaw_derivable.{u}
  obtain ⟨c₈, hHc⟩ := uaddHighCancelLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps b X Ys B W a n M e t₁ t₂ hb hlen
    hBW hWn ha hbd hX0 hI => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+t_1+t_2+k+2^b$. Notation:
    $G$ the complement of $X$ on $B$ bits, $C'=\underline a$, $C=\underline{a+2^B-1}$,
    $F=\underline{2^B-1}$, $U=S'+C'$. Level A: $S,S',X,G,C',C,F$ are $(n,K,e+11)$-bounded with
    $K=12\,(M_1^2(2M_1^3+4)+2)\,n^2+M_1+1$; sums of two sequences of level A have depth
    $e+18$, sums of three depth $e+25$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + Ys.length + 2 ^ b := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc n M₁)
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hℓ' : (Ys.length + 1) * (2 ^ b - 1) ≤ M₁ * M₁ := Nat.mul_le_mul (by omega) (by omega)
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
    have r1 : DerivesEach hyps (e + 46) _ (BitSeq.eqSeqs S' (uadd S X) n) :=
      ((hUc b X Ys n M₁ e hb hlen hbd₁).of_le (d' := e + 46) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply_nil rfl
    /-- Step 2: the bits $W+1,\dots,n-1$ of $S'$ are false (high bits of $S+X$; the bits of
    $S$ and of $X$ from $W$ on are false). -/
    have hXW : DerivesEach hyps (e + 46) M₁ (BitSeq.zeroSeqs X W n) :=
      hX0₁.zeroSeqs_mono hBW le_rfl
    have h2 : DerivesEach hyps (e + 46) _ (BitSeq.zeroSeqs S' (W + 1) n) :=
      r1.zeroSeqs_of_eqSeqs_zeroSeqs
        ((hHi S X W n K (e + 11) hS hXA).apply (r := 2 * n) (by omega)
          (length_uaddHighLaw_hyps S X W le_rfl) (hI₁.left.append hXW)).left
    /-- Step 3: the bits $W+2,\dots,n-1$ of $U=S'+C'$ are false (the bits of $C'$ from $W$ on
    are the formula $\bot$); in particular the top bit $U_{n-1}$, because $n\ge W+3$. -/
    have hC'W : DerivesEach hyps (e + 46) 2 (BitSeq.zeroSeqs C' W n) :=
      DerivesEach.zeroSeqs fun i hW _ => Derives.bot_nil.mono_depth.zero_congr
        (ofNat_eq_bot (by omega : a < 2 ^ W) hW).symm
    have h3 : DerivesEach hyps (e + 46) _ (BitSeq.zeroSeqs (uadd S' C') (W + 1 + 1) n) :=
      ((hHi S' C' (W + 1) n K (e + 11) hS' hC').apply (r := 2 * n) (by omega)
        (length_uaddHighLaw_hyps S' C' (W + 1) le_rfl)
        (h2.append (hC'W.zeroSeqs_mono (Nat.le_succ W) le_rfl))).left
    have hUtop : Derives hyps (e + 46) _ ([uadd S' C' (n - 1)] ⟹ []) :=
      h3.zeroSeqs_bit (by omega) (by omega)
    /-- Step 4: $U+G\equiv_nS+C$, an equational chain:
    $(S'+C')+G\equiv((S+X)+C')+G$ (congruence with the recurrence, twice),
    $\equiv(S+X)+(C'+G)$ (associativity), $\equiv(S+C')+(X+G)$ (interchange),
    $\equiv(S+C')+F$ (congruence with the complement law), $\equiv S+(C'+F)$
    (associativity), $\equiv S+C$ (congruence with the addition of constants). -/
    have g1 : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd S' C') (uadd (uadd S X) C') n) :=
      hGr hyps S' (uadd S X) C' C' n (uaddSize n K) (e + 11 + 7) (e + 46) _ _ hS'.lift_uadd
        (bounded_uadd_common hS hXA) hC'.lift_uadd hC'.lift_uadd (by omega) r1
        (DerivesEach.eqSeqs_refl hC').mono_depth
    have g2 : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd (uadd S' C') G) (uadd (uadd (uadd S X) C') G) n) :=
      hGr hyps (uadd S' C') (uadd (uadd S X) C') G G n (uaddSize n (uaddSize n K))
        (e + 11 + 7 + 7) (e + 46) _ _ (bounded_uadd_common hS' hC').lift_uadd
        (bounded_uadd_common (bounded_uadd_common hS hXA) hC'.lift_uadd)
        hG.lift_uadd.lift_uadd hG.lift_uadd.lift_uadd (by omega) g1
        (DerivesEach.eqSeqs_refl hG).mono_depth
    have sb : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd (uadd (uadd S X) C') G) (uadd (uadd S X) (uadd C' G)) n) :=
      ((hAs (uadd S X) C' G n (uaddSize n K) (e + 11 + 7) (bounded_uadd_common hS hXA)
        hC'.lift_uadd hG.lift_uadd).apply_nil rfl).mono_depth
    have sc : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd (uadd S X) (uadd C' G)) (uadd (uadd S C') (uadd X G)) n) :=
      ((hIc S X C' G n K (e + 11) hS hXA hC' hG).apply_nil rfl).mono_depth
    have cm : DerivesEach hyps (e + 46) _ (BitSeq.eqSeqs (uadd X G) F n) :=
      (hCo X B n M₁ e hXn).apply (r := n) (by omega) (length_uaddComplLaw_hyps X B n) hX0₁
    have sd : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd (uadd S C') (uadd X G)) (uadd (uadd S C') F) n) :=
      hGr hyps (uadd S C') (uadd S C') (uadd X G) F n (uaddSize n K) (e + 11 + 7) (e + 46) _ _
        (bounded_uadd_common hS hC') (bounded_uadd_common hS hC') (bounded_uadd_common hXA hG)
        hF.lift_uadd (by omega)
        (DerivesEach.eqSeqs_refl (bounded_uadd_common hS hC')).mono_depth cm
    have se : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd (uadd S C') F) (uadd S (uadd C' F)) n) :=
      ((hAs S C' F n K (e + 11) hS hC' hF).apply_nil rfl).mono_depth
    have on : DerivesEach hyps (e + 46) _ (BitSeq.eqSeqs (uadd C' F) C n) :=
      (((hOn V a (2 ^ B - 1) n).apply_nil rfl).mono_depth (d' := e + 46)).left
    have sf : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd S (uadd C' F)) (uadd S C) n) :=
      hGr hyps S S (uadd C' F) C n (uaddSize n K) (e + 11 + 7) (e + 46) _ _ hS.lift_uadd
        hS.lift_uadd (bounded_uadd_common hC' hF) hC.lift_uadd (by omega)
        (DerivesEach.eqSeqs_refl hS).mono_depth on
    have r4 : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (uadd (uadd S' C') G) (uadd S C) n) :=
      ((((g2.eqSeqs_trans sb).eqSeqs_trans sc).eqSeqs_trans sd).eqSeqs_trans se).eqSeqs_trans sf
    /-- Step 5: the bits $W,\dots,n-1$ of $U$ are false: a summand of the small sum
    $U+G\equiv_nS+C$ (the bits of $G$ from $B$ on are the formula $\bot$; the bits of $S+C$
    from $W$ on are false by the hypothesis; the top bit of $U$ by step 3). -/
    have hGW : DerivesEach hyps (e + 46) 2 (BitSeq.zeroSeqs G W n) :=
      DerivesEach.zeroSeqs fun i hW _ => Derives.bot_nil.mono_depth.zero_congr
        (compl_eq_bot X (hBW.trans hW)).symm
    have h5 : DerivesEach hyps (e + 46) _ (BitSeq.zeroSeqs (uadd S' C') W n) :=
      (hHc (uadd S' C') G (uadd S C) W n (uaddSize n K) (e + 11 + 7)
        (bounded_uadd_common hS' hC') hG.lift_uadd (bounded_uadd_common hS hC)).apply
        (r := 4 * n + 1) (by omega) (length_uaddHighCancelLaw_hyps _ _ _ W n)
        (((r4.append hGW).append hI₁.right).append (DerivesEach.single hUtop))
    /-- Step 6: the bits $W,\dots,n-1$ of $S'$ are false: a summand of the small sum
    $S'+C'=U$ (step 5; the top bit of $S'$ by step 2). -/
    have h6 : DerivesEach hyps (e + 46) _ (BitSeq.zeroSeqs S' W n) :=
      (hHc S' C' (uadd S' C') W n (uaddSize n K) (e + 11 + 7) hS'.lift_uadd hC'.lift_uadd
        (bounded_uadd_common hS' hC')).apply (r := 4 * n + 1) (by omega)
        (length_uaddHighCancelLaw_hyps _ _ _ W n)
        (((((DerivesEach.eqSeqs_refl (bounded_uadd_common hS' hC')).mono_depth
          (d' := e + 46)).append hC'W).append h5).append
          (DerivesEach.single (h2.zeroSeqs_bit (by omega) (by omega))))
    have fin := h6.append h5
    subst hK
    exact fin
  case hf => poly_bdd

-- PROOF (an unrolled induction over the numbers). Nothing about the construction is used
-- except `usumNilLaw` and `usumConsLaw`.
-- `m := Xs.length`, `W := B + clog 2 (m + 1)`, so `m (2^B - 1) < 2^W`
-- (`mul_two_pow_sub_one_lt`); the horizon satisfies `W + 3 ≤ n` (a hypothesis of the
-- statement: users take a larger horizon and restrict with `zeroSeqs_mono`).
-- Constants `c t := (m - t) * (2^B - 1)` (`c t < 2^W`: `usumHigh_const_lt`;
-- `c t = c (t+1) + (2^B - 1)` for `t < m`: `usumHigh_const_succ`), `C t := BitSeq.ofNat (c t)`
-- (its bits `≥ W` are the formula `Formula.bot`: `ofNat_eq_bot`). `S t := usumB b (Ys t)` for
-- the list `Ys t` of the last `t` numbers (`exists_suffix_chain`).
-- Invariant, `t ≤ m` ("`S t ≤ t (2^B - 1)`", written as "`S t < 2^W` and `S t + c t < 2^W`"):
--   `Inv t := zeroSeqs (S t) W n ++ zeroSeqs (uadd (S t) (C t)) W n`   (`≤ 2 n` sequents).
-- Base: `S 0 ≡ₙ 0` (`usumNilLaw_derivable`); `uadd (S 0) (C 0) ≡ₙ C 0`
-- (`uaddCommLaw_derivable`, `uaddZeroLaw_derivable`).
-- Step: `usumHigh_step_derivesEach` (above) with `S := S t`, `S' := S (t+1)`,
-- `a := c (t+1)`, `X` the next number, `G := BitSeq.compl B X`, `U := uadd S' (ofNat a)`:
--  1. `S' ≡ₙ uadd S X`                                          `usumConsLaw_derivable`
--  2. the bits `W+1, …, n-1` of `S'` are false                  `uaddHighLaw_derivable S X W n`
--  3. the bits `W+2, …, n-1` of `U` are false, so `U (n-1) ⟹` (`n ≥ W + 3`)
--                                                 `uaddHighLaw_derivable S' (ofNat a) (W+1) n`
--  4. `uadd U G ≡ₙ uadd (uadd (uadd S X) (ofNat a)) G`           congruence with 1
--     `         ≡ₙ uadd (uadd S X) (uadd (ofNat a) G)`           `uaddAssocLaw_derivable`
--     `         ≡ₙ uadd (uadd S (ofNat a)) (uadd X G)`           `uaddInterchangeLaw_derivable`
--     `         ≡ₙ uadd (uadd S (ofNat a)) (ofNat (2^B-1))`      congruence, `uaddComplLaw`
--     `         ≡ₙ uadd S (uadd (ofNat a) (ofNat (2^B-1)))`      `uaddAssocLaw_derivable`
--     `         ≡ₙ uadd S (ofNat (a + (2^B-1)))`                 congruence, `ofNatAddLaw`
--  5. the bits `W, …, n-1` of `U` are false     `uaddHighCancelLaw_derivable U G _ W n` (4;
--        `G i = Formula.bot` for `i ≥ B`; the second half of `Inv t`; 3)
--  6. the bits `W, …, n-1` of `S'` are false    `uaddHighCancelLaw_derivable S' (ofNat a) U W n`
--        (reflexivity; the bits `≥ W` of `ofNat a`; 5; the top bit by 2)
-- 6 and 5 are `Inv (t+1)`; the first half of `Inv m` is the conclusion.
-- Depth: the interchange at operands of depth `e + 11` (`S t`): `e + 43`; the associativity at
-- operands of depth `e + 18` and the congruence at operands of depth `e + 25`: `e + 40`.
@[blueprint "lem:arith-sum-usumhigh-derivable"
  (statement := /-- \emph{The magnitude bound in PTK.} For $b\ge1$, $m\le2^b$,
    $W=B+\lceil\log_2(m+1)\rceil$ and a horizon $n\ge W+3$: the law
    $(X^{(t)}_i\Rightarrow)\ (t\le m,\ B\le i<n)\vdash
    (\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})_i\Rightarrow)\ (W\le i<n)$ is derivable with depth
    $e+46$ and size $c\,((n+m+2^b+1)(M+1))^c$, for operands that are
    $(n+2b,M,e)$-bounded. -/)]
theorem usumHighLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b : ℕ) (Xs : List (BitSeq V))
    (B n M e : ℕ), 1 ≤ b → Xs.length ≤ 2 ^ b → B + Nat.clog 2 (Xs.length + 1) + 3 ≤ n →
      (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M e) →
      (usumHighLaw b Xs B n).Derivable (e + 46)
        (c * ((n + Xs.length + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hSt⟩ := usumHigh_step_derivesEach.{u}
  obtain ⟨c₂, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨c₃, hCm⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₄, hZe⟩ := uaddZeroLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b Xs B n M e hb hmb hWn hbd =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+m+2^b)$. Notation:
    $W=B+\lceil\log_2(m+1)\rceil$; $L_t$ the list of the last $t$ numbers ($L_0=()$,
    $L_{t+1}=(X,L_t)$, $L_m$ the whole list), $S_t=\mathrm{usum}_b(L_t)$; the slack constants
    $c_t=(m-t)(2^B-1)<2^W$, with $c_t=c_{t+1}+(2^B-1)$. The sums $S_t$ and the constants are
    $(n,K,e+11)$-bounded with $K=12\,(M_1^2(2M_1^3+4)+2)\,n^2+M_1+1$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + Xs.length + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    obtain ⟨W, hW⟩ : ∃ W, W = B + Nat.clog 2 (Xs.length + 1) := ⟨_, rfl⟩
    rw [← hW] at hWn
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain Xs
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
    have hbd₁ : ∀ Z ∈ Xs, BitSeq.Bounded Z (n + 2 * b) M₁ e := fun Z hZ => (hbd Z hZ).mono_bdd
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
    /-- The invariant at $t\le m$ ("$S_t\le t\,(2^B-1)$", written with the slack constant):
    $\mathrm{Inv}_t=\bigl((S_t)_i\Rightarrow\bigr)_{W\le i<n},\
    \bigl((S_t+\underline{c_t})_i\Rightarrow\bigr)_{W\le i<n}$ (at most $2n$ sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (usumHighLaw b Xs B n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.zeroSeqs (usumB b (Ys t)) W n ++ BitSeq.zeroSeqs
        (uadd (usumB b (Ys t)) (BitSeq.ofNat ((Xs.length - t) * (2 ^ B - 1)))) W n
    have hline : ∀ t k, t ≤ k → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 46) _
        (BitSeq.zeroSeqs (usumB b (Ys t)) W n ++ BitSeq.zeroSeqs
          (uadd (usumB b (Ys t)) (BitSeq.ofNat ((Xs.length - t) * (2 ^ B - 1)))) W n) :=
      fun t k htk =>
      ((DerivesEach.zeroSeqs_of_hyps
        (fun S hS' => Or.inr ⟨t, htk, List.mem_append_left _ hS'⟩)
        (fun i _ hi => hS t i hi)).mono_depth (d' := e + 46)).append
      ((DerivesEach.zeroSeqs_of_hyps
        (fun S hS' => Or.inr ⟨t, htk, List.mem_append_right _ hS'⟩)
        (fun i _ hi => bounded_uadd_common (hS t) (hC _) i hi)).mono_depth (d' := e + 46))
    /-- The hypotheses of the law for a number $X$ of the list: $X_i\Rightarrow$,
    $B\le i<n$. -/
    have hXz : ∀ k Xt, Xt ∈ Xs → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 46) (M₁ + 1)
        (BitSeq.zeroSeqs Xt B n) := fun k Xt hXt =>
      (DerivesEach.zeroSeqs_of_hyps
        (fun S hS' => Or.inl (List.mem_flatMap.2 ⟨Xt, hXt, hS'⟩))
        (fun i _ hi => hbd₁ Xt hXt i (by omega))).mono_depth
    /-- Base ($L_0=()$): the empty sum is zero, so $S_0<2^W$, and
    $S_0+\underline{c_0}\equiv_n\underline{c_0}+S_0\equiv_n\underline{c_0}$ (commutativity,
    zero), whose bits from $W$ on are the formula $\bot$. -/
    have hS0z : DerivesEach H (e + 46) _ (BitSeq.zeroSeqs (usumB b (Ys 0)) 0 n) :=
      (((hNil V b n).apply_nil rfl).mono_depth (d' := e + 46)).of_eq
        (congrArg (fun L => BitSeq.zeroSeqs (usumB b L) 0 n) hY0.symm)
    have z1 : DerivesEach H (e + 46) _
        (BitSeq.eqSeqs (uadd (usumB b (Ys 0)) (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1))))
          (uadd (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1))) (usumB b (Ys 0))) n) :=
      ((hCm _ _ n K (e + 11) (hS 0) (hC _)).apply_nil rfl).mono_depth
    have z2 : DerivesEach H (e + 46) _
        (BitSeq.eqSeqs (uadd (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1))) (usumB b (Ys 0)))
          (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1))) n) :=
      ((hZe _ _ n K (e + 11) (hC _) (hS 0)).apply (r := n) (by omega)
        (length_uaddZeroLaw_hyps _ _ le_rfl) hS0z).left
    have hC0W : DerivesEach H (e + 46) 2
        (BitSeq.zeroSeqs (BitSeq.ofNat ((Xs.length - 0) * (2 ^ B - 1)) : BitSeq V) W n) :=
      DerivesEach.zeroSeqs fun i hi _ => Derives.bot_nil.mono_depth.zero_congr
        (ofNat_eq_bot (hcl 0) hi).symm
    have h0 : DerivesEach H (e + 46) _ (Inv 0) :=
      (hS0z.zeroSeqs_mono (Nat.zero_le W) le_rfl).append
        ((z1.eqSeqs_trans z2).zeroSeqs_of_eqSeqs_zeroSeqs hC0W)
    /-- Step ($t<m$, $L_{t+1}=(X,L_t)$): the step of the magnitude bound at $a=c_{t+1}$
    ($a+(2^B-1)=c_t<2^W$), with the hypotheses of the law for $X$ and the lines of
    $\mathrm{Inv}_t$. -/
    have hstep' : ∀ t Xt, t < Xs.length → Xt ∈ Xs →
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 46) _
          (BitSeq.zeroSeqs (usumB b (Xt :: Ys t)) W n ++ BitSeq.zeroSeqs
            (uadd (usumB b (Xt :: Ys t))
              (BitSeq.ofNat ((Xs.length - (t + 1)) * (2 ^ B - 1)))) W n) :=
      fun t Xt ht hXt =>
      (hSt _ b Xt (Ys t) B W ((Xs.length - (t + 1)) * (2 ^ B - 1)) n M₁ e _ _ hb (hlenb t ht)
        hBW hWn (lt_of_eq_of_lt (hcs t ht).symm (hcl t)) (hbdc t Xt hXt) (hXz t Xt hXt)
        ((hline t t le_rfl).of_eq (by rw [hcs t ht]))).mono_bounds le_rfl
        (polyBound_mono (M' := M₁ + (M₁ + 1) + (K + 1 + (uaddSize n K + 1)) + M₁) le_rfl (by
          have := (hlen t).2
          omega))
    have hstep : ∀ t < Xs.length,
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 46) _ (Inv (t + 1)) := fun t ht => by
      obtain ⟨Xt, hXt, heq⟩ := hYs t ht
      exact (hstep' t Xt ht hXt).of_eq (by
        change _ = BitSeq.zeroSeqs (usumB b (Ys (t + 1))) W n ++ BitSeq.zeroSeqs
          (uadd (usumB b (Ys (t + 1))) (BitSeq.ofNat ((Xs.length - (t + 1)) * (2 ^ B - 1)))) W n
        rw [heq])
    /-- Assembly: the unrolled induction over $t=0,\dots,m$; the conclusion is the first half
    of the last invariant. -/
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ Xs.length, S ∈ Inv j}) (e + 46) _
        (BitSeq.zeroSeqs (usumB b Xs) W n) :=
      (hline Xs.length Xs.length le_rfl).left.of_eq (by rw [hYm])
    have fin := DerivesEach.of_invariant Inv Xs.length (ℓ := 2 * n)
      (fun t _ => length_zeroSeqs_append_le _ _ W n) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hmM) _) _)
    subst hK hW
    exact fin'
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
