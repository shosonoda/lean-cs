import TC0SubExp.ArithImpl.MulLawsList

/-!
# The multiplication package: the unsigned product

Theorem module, second of five (`MulLawsList` ← `MulLawsUnsigned` ← `MulLawsRing`,
`MulLawsSigned` ← `MulLaws`): the derivability statements of the eight laws of
`TC0SubExp.ArithImpl.MulLawDefs` about the unsigned product `umulB` that are obtained
**directly** from the laws of the unsigned iterated sum over lists. All eight are proved from
the statements of `TC0SubExp.ArithImpl.MulLawsList` (as stated there) and from the laws of
`TC0SubExp.ArithImpl.SumLawsUnsigned` and `TC0SubExp.ArithImpl.AddLawsUnsigned`, together with
thirteen small lemmas that were stated with `-- HINT:` lines and proved by the fill pipeline
(listed below). Also proved here: `umulAddLaw_valid` (the semantic validity of unsigned
distributivity, from `val_umulB`).

9. `umulCongrLaw_derivable`: congruence in both arguments;
10. `umulZeroLeftLaw_derivable`, 11. `umulZeroRightLaw_derivable`: zero;
12. `umulAddLaw_derivable`: left distributivity `X · (Y + Z) ≡ₙ X · Y + X · Z` (the sum is in
    the operand that does not select the partial products: congruence and linearity);
13. `umulHighLaw_derivable`: **the exact width**, `Y < 2^B' ⊢ X · Y < 2^(B + B')` (an unrolled
    induction over the partial products with `uaddHighLaw`: the partial sums satisfy
    `Σ_{j<t} X_j 2^j Y < 2^(t + B')`, no slack constant is needed);
14. `umulOneLaw_derivable`: `X · 1 ≡ₙ X mod 2^B` (a number is the sum of its bits: addition of
    disjoint operands);
15. `umulWidthLaw_derivable`: partial products of false bits of the first operand can be
    dropped (the padding law, and the change of the number of partial products);
16. `umulEqZeroLaw_derivable`: no zero divisors (from `usumEqZeroLaw` and 13).

`umulB b B X Y = usumB b (ppList B X Y)` and `ppList (B + 1) X Y = scaleSeq (X B) B Y ::
ppList B X Y` (`ppList_succ`), so the unsigned recurrence `usumConsLaw_derivable` reads
`umulB b (B + 1) X Y ≡ₙ umulB b B X Y + X_B · 2^B · Y`.

## Form of the statements

The first `B` bits of the first operand `X` and the bits `< n + 2 b` of the second operand `Y`
have size `≤ M` and depth `≤ e` (the partial products `scaleSeq (X j) j Y` are then
`(n + 2 b, 2 M + 1, e + 1)`-bounded: `size_scaleSeq_le`, `depth_scaleSeq_le`); a law is
derivable with depth `e + K` and size `c · ((n + B + 2^b + 1)(M + 1))^c`. The side conditions
`1 ≤ b`, `B ≤ 2^b` are hypotheses.

The depths of the derivations: 9, 10, 11: `e + 41`; 12: `e + 49`; 13: `e + 39`; 14: `e + 40`;
15: `e + 41`; 16: `e + 49` (in each case the depth of the list law or of the recurrence that is
used, at entries of depth `e + 1`, `e + 2` or `e + 8`).

## Method

The recipe of the module docstring of `TC0SubExp.ArithImpl.LawCalc`, in the form of
`TC0SubExp.ArithImpl.SumLawsUnsigned`: the size is a function of the horizon `n` and of
`M₁ = M + (n + B + 2^b)` (`PolyBdd.elim_le`). The bit-by-bit facts about a partial product
`scaleSeq a j Y` are instances of six valid laws over at most four atoms (`umulCongrBitLaw`,
`umulZeroLeftBitLaw`, `umulZeroRightBitLaw`, `umulEqZeroSplitLaw`, `umulOneAtLaw`,
`umulOneAboveLaw`), packaged as `umulCongr_scale_derivesEach`, `umulZeroLeft_scale_derives`,
`umulZeroRight_scale_derives`, `umulOne_disjoint_derivesEach` and `umulEqZero_cut_derives`; they
are supplied as hypotheses of the list laws (`Law.Derivable.apply`). The three inductions (13,
14, 15) are unrolled over the lists `ppList t X Y`, `t ≤ B`, which are the suffixes of
`ppList B X Y` (`ppList_succ`). Helpers that belong elsewhere are marked `-- GENERAL:`.

## Lemmas proved by the fill pipeline

Thirteen lemmas were holes (stated with `-- HINT:` lines; the class of the hole is the
first word of the hint):

* `[A]` (a template of the same shape is proved above the hole): `umulCongr_bit_atoms`,
  `umulOne_bit_atoms` (template `umulZero_bit_atoms`), `umulEqZero_length_usumEqZeroLaw_hyps`,
  `umulCongr_length_usumCongrLaw_hyps` (template `umulZero_length_usumZeroLaw_hyps`);
* `[B]` (the template is in another file): `umulZero_bounded_scaleSeq` (template
  `bounded_usumB`), `umulOne_bounded_take` (template `bounded_blockMask`),
  `umulEqZero_cover_bdd` (template `ultNonzeroInv_bdd`);
* `[C]` (structural facts without a template): `umulCongr_mem_zip_revList`,
  `umulAdd_zipWith_uadd_ppList` (lists), `umulAdd_uaddSize_mono` (an inequality),
  `umulOne_bits_below`, `umulOne_bits_at`, `umulOne_bits_above` (definitions at a position).

The statements of the `[C]` holes were evaluated at small parameters.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### The bits of a partial product: schemas -/

section Schemas

variable {V : Type u}

/-- Congruence of a conjunction of two formulas. -/
@[blueprint "aux:arithimpl-mulu-congrbitlaw"
  (statement := /-- The law $x\Leftrightarrow x',\ y\Leftrightarrow y'\vdash
    x\wedge y\Leftrightarrow x'\wedge y'$ over four formulas (the bit of a partial product at a
    position above the shift). -/)]
def umulCongrBitLaw (x x' y y' : Formula V) : Law V where
  hyps := Formula.iffSeqs x x' ++ Formula.iffSeqs y y'
  concl := Formula.iffSeqs (Formula.and [x, y]) (Formula.and [x', y'])

/-- A conjunction with a false first formula is false. -/
@[blueprint "aux:arithimpl-mulu-zeroleftbitlaw"
  (statement := /-- The law $(x\Rightarrow)\vdash(x\wedge y\Rightarrow)$ over two formulas. -/)]
def umulZeroLeftBitLaw (x y : Formula V) : Law V where
  hyps := [[x] ⟹ []]
  concl := [[Formula.and [x, y]] ⟹ []]

/-- A conjunction with a false second formula is false. -/
@[blueprint "aux:arithimpl-mulu-zerorightbitlaw"
  (statement := /-- The law $(y\Rightarrow)\vdash(x\wedge y\Rightarrow)$ over two formulas. -/)]
def umulZeroRightBitLaw (x y : Formula V) : Law V where
  hyps := [[y] ⟹ []]
  concl := [[Formula.and [x, y]] ⟹ []]

/-- If a conjunction is false, its two formulas are not both true. -/
@[blueprint "aux:arithimpl-mulu-eqzerosplitlaw"
  (statement := /-- The law $(x\wedge y\Rightarrow)\vdash(x,y\Rightarrow)$ over two formulas
    (used for the law of zero divisors). -/)]
def umulEqZeroSplitLaw (x y : Formula V) : Law V where
  hyps := [[Formula.and [x, y]] ⟹ []]
  concl := [[x, y] ⟹ []]

/-- The operands `⊥`, `a ∧ ⊤` are disjoint with disjunction `a`. -/
@[blueprint "aux:arithimpl-mulu-oneatlaw"
  (statement := /-- The law (without hypotheses) $\vdash(\bot,a\wedge\top\Rightarrow),\
    (\bot\Rightarrow a),\ (a\wedge\top\Rightarrow a),\ (a\Rightarrow\bot,a\wedge\top)$ over one
    formula: at the position $t$ the truncation to $t$ bits and the partial product
    $X_t\cdot2^t\cdot\underline1$ are disjoint with disjunction $X_t$. -/)]
def umulOneAtLaw (a : Formula V) : Law V where
  hyps := []
  concl := uaddDisjointSeqs Formula.bot (Formula.and [a, Formula.top]) a

/-- The operands `⊥`, `a ∧ ⊥` are disjoint with disjunction `⊥`. -/
@[blueprint "aux:arithimpl-mulu-oneabovelaw"
  (statement := /-- The law (without hypotheses) $\vdash(\bot,a\wedge\bot\Rightarrow),\
    (\bot\Rightarrow\bot),\ (a\wedge\bot\Rightarrow\bot),\ (\bot\Rightarrow\bot,a\wedge\bot)$
    over one formula: above the position $t$ the truncations and the partial product
    $X_t\cdot2^t\cdot\underline1$ are false. -/)]
def umulOneAboveLaw (a : Formula V) : Law V where
  hyps := []
  concl := uaddDisjointSeqs Formula.bot (Formula.and [a, Formula.bot]) Formula.bot

@[blueprint "aux:arithimpl-mulu-congrbitlaw-valid"
  (statement := /-- The congruence law of a conjunction is valid over four atoms. -/)]
theorem umulCongrBitLaw_valid :
    (umulCongrBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mulu-zeroleftbitlaw-valid"
  (statement := /-- The law $(x\Rightarrow)\vdash(x\wedge y\Rightarrow)$ is valid over two
    atoms. -/)]
theorem umulZeroLeftBitLaw_valid : (umulZeroLeftBitLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mulu-zerorightbitlaw-valid"
  (statement := /-- The law $(y\Rightarrow)\vdash(x\wedge y\Rightarrow)$ is valid over two
    atoms. -/)]
theorem umulZeroRightBitLaw_valid : (umulZeroRightBitLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mulu-eqzerosplitlaw-valid"
  (statement := /-- The law $(x\wedge y\Rightarrow)\vdash(x,y\Rightarrow)$ is valid over two
    atoms. -/)]
theorem umulEqZeroSplitLaw_valid : (umulEqZeroSplitLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mulu-oneatlaw-valid"
  (statement := /-- The law of the operands $\bot$, $a\wedge\top$ is valid over one atom. -/)]
theorem umulOneAtLaw_valid : (umulOneAtLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mulu-oneabovelaw-valid"
  (statement := /-- The law of the operands $\bot$, $a\wedge\bot$ is valid over one atom. -/)]
theorem umulOneAboveLaw_valid : (umulOneAboveLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mulu-congrbitlaw-subst"
  (statement := /-- The congruence law of a conjunction at $x,x',y,y'$ is the instance of the
    abstract law. -/)]
theorem umulCongrBitLaw_subst (x x' y y' : Formula V) :
    (umulCongrBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![x, x', y, y'] =
      umulCongrBitLaw x x' y y' := rfl

@[blueprint "aux:arithimpl-mulu-zeroleftbitlaw-subst"
  (statement := /-- The law $(x\Rightarrow)\vdash(x\wedge y\Rightarrow)$ at formulas $x,y$ is
    the instance of the abstract law. -/)]
theorem umulZeroLeftBitLaw_subst (x y : Formula V) :
    (umulZeroLeftBitLaw (var 0) (var 1) : Law (Fin 2)).subst ![x, y] = umulZeroLeftBitLaw x y :=
  rfl

@[blueprint "aux:arithimpl-mulu-zerorightbitlaw-subst"
  (statement := /-- The law $(y\Rightarrow)\vdash(x\wedge y\Rightarrow)$ at formulas $x,y$ is
    the instance of the abstract law. -/)]
theorem umulZeroRightBitLaw_subst (x y : Formula V) :
    (umulZeroRightBitLaw (var 0) (var 1) : Law (Fin 2)).subst ![x, y] =
      umulZeroRightBitLaw x y := rfl

@[blueprint "aux:arithimpl-mulu-eqzerosplitlaw-subst"
  (statement := /-- The law $(x\wedge y\Rightarrow)\vdash(x,y\Rightarrow)$ at formulas $x,y$ is
    the instance of the abstract law. -/)]
theorem umulEqZeroSplitLaw_subst (x y : Formula V) :
    (umulEqZeroSplitLaw (var 0) (var 1) : Law (Fin 2)).subst ![x, y] =
      umulEqZeroSplitLaw x y := rfl

@[blueprint "aux:arithimpl-mulu-oneatlaw-subst"
  (statement := /-- The law of the operands $\bot$, $a\wedge\top$ at a formula $a$ is the
    instance of the abstract law. -/)]
theorem umulOneAtLaw_subst (a : Formula V) :
    (umulOneAtLaw (var 0) : Law (Fin 1)).subst ![a] = umulOneAtLaw a := rfl

@[blueprint "aux:arithimpl-mulu-oneabovelaw-subst"
  (statement := /-- The law of the operands $\bot$, $a\wedge\bot$ at a formula $a$ is the
    instance of the abstract law. -/)]
theorem umulOneAboveLaw_subst (a : Formula V) :
    (umulOneAboveLaw (var 0) : Law (Fin 1)).subst ![a] = umulOneAboveLaw a := rfl

end Schemas

/-! ### The bits of a partial product: bounds, lengths, lists -/

section PartialProducts

variable {V : Type u}

/-! #### (ii) Bounds of the atoms -/

@[blueprint "aux:arithimpl-mulu-zero-bit-atoms"
  (statement := /-- Two formulas $x,y$ of size $\le M$ and depth $\le e$ are a bounded vector
    of atoms (for the laws over two atoms). -/)]
theorem umulZero_bit_atoms {x y : Formula V} {M e : ℕ} (hx : x.size ≤ M ∧ x.depth ≤ e)
    (hy : y.size ≤ M ∧ y.depth ≤ e) :
    ∀ v, (![x, y] v).size ≤ M ∧ (![x, y] v).depth ≤ e :=
  bdd_vecCons hx <| bdd_vecCons hy bdd_vecEmpty

-- HINT: [A] same shape as `umulZero_bit_atoms` above (one `bdd_vecCons h <| …` per entry of the
-- HINT: vector, closed by `bdd_vecEmpty`); here the vector has four entries with the bounds
-- HINT: `hx`, `hx'`, `hy`, `hy'`, in this order. No arithmetic is needed: the four hypotheses
-- HINT: have the bounds `M`, `e` of the goal.
-- HINT: `bdd_vecCons (hA : A.size ≤ M ∧ A.depth ≤ e) (hu : ∀ v, (u v).size ≤ M ∧ (u v).depth ≤ e) :
-- HINT:   ∀ v, (Matrix.vecCons A u v).size ≤ M ∧ (Matrix.vecCons A u v).depth ≤ e`;
-- HINT: `bdd_vecEmpty : ∀ v : Fin 0, ((![] : Fin 0 → Formula V) v).size ≤ M ∧ (… v).depth ≤ e`.
@[blueprint "aux:arithimpl-mulu-congr-bit-atoms"
  (statement := /-- Four formulas $x,x',y,y'$ of size $\le M$ and depth $\le e$ are a bounded
    vector of atoms (for the congruence law of a conjunction). -/)]
theorem umulCongr_bit_atoms {x x' y y' : Formula V} {M e : ℕ} (hx : x.size ≤ M ∧ x.depth ≤ e)
    (hx' : x'.size ≤ M ∧ x'.depth ≤ e) (hy : y.size ≤ M ∧ y.depth ≤ e)
    (hy' : y'.size ≤ M ∧ y'.depth ≤ e) :
    ∀ v, (![x, x', y, y'] v).size ≤ M ∧ (![x, x', y, y'] v).depth ≤ e := by
  intro v
  fin_cases v <;> simp [hx, hx', hy, hy']

-- HINT: [A] same shape as `umulZero_bit_atoms` above (one `bdd_vecCons h <| …` per entry of the
-- HINT: vector, closed by `bdd_vecEmpty`); here the vector has one entry, with the bound `ha`.
-- HINT: `bdd_vecCons (hA : A.size ≤ M ∧ A.depth ≤ e) (hu : ∀ v, (u v).size ≤ M ∧ (u v).depth ≤ e) :
-- HINT:   ∀ v, (Matrix.vecCons A u v).size ≤ M ∧ (Matrix.vecCons A u v).depth ≤ e`;
-- HINT: `bdd_vecEmpty : ∀ v : Fin 0, ((![] : Fin 0 → Formula V) v).size ≤ M ∧ (… v).depth ≤ e`.
@[blueprint "aux:arithimpl-mulu-one-bit-atoms"
  (statement := /-- A formula $a$ of size $\le M$ and depth $\le e$ is a bounded vector of one
    atom (for the laws over one atom). -/)]
theorem umulOne_bit_atoms {a : Formula V} {M e : ℕ} (ha : a.size ≤ M ∧ a.depth ≤ e) :
    ∀ v, (![a] v).size ≤ M ∧ (![a] v).depth ≤ e := by
  intro v
  exact bdd_vecCons ha bdd_vecEmpty v

/-! #### (ii) Bounded operands -/

-- HINT: [B] template: `bounded_usumB` in `TC0SubExp/ArithImpl/SumLawsUnsigned.lean`,
-- HINT:   `theorem bounded_usumB {Ys : List (BitSeq V)} {b n M e ℓ : ℕ}
-- HINT:      (hY : ∀ Y ∈ Ys, BitSeq.Bounded Y (n + b) M e) (hℓ : Ys.length * (2 ^ b - 1) ≤ ℓ) :
-- HINT:      BitSeq.Bounded (usumB b Ys) n (12 * (ℓ * (2 * (ℓ * M) + 4) + 1 + 1) * n ^ 2)
-- HINT:        (e + 11)`,
-- HINT: proved by `intro i hi`, `refine ⟨?_, ?_⟩`, then the size lemma and the depth lemma of the
-- HINT: semantics file. `BitSeq.Bounded X n M e` is `∀ k < n, (X k).size ≤ M ∧ (X k).depth ≤ e`.
-- HINT: Here the two lemmas are (`TC0SubExp/ArithImpl/MulSem.lean`)
-- HINT: `size_scaleSeq_le {a : Formula V} {Y : BitSeq V} {j i M : ℕ} (ha : a.size ≤ M)
-- HINT:   (hY : ∀ k ≤ i, (Y k).size ≤ M) : (scaleSeq a j Y i).size ≤ 2 * M + 1` and
-- HINT: `depth_scaleSeq_le {a : Formula V} {Y : BitSeq V} {j i e : ℕ} (ha : a.depth ≤ e)
-- HINT:   (hY : ∀ k ≤ i, (Y k).depth ≤ e) : (scaleSeq a j Y i).depth ≤ e + 1`.
-- HINT: What differs from the template: no enlargement of the bound is needed (the bounds of the
-- HINT: two lemmas are the bounds of the goal); their hypotheses about `Y k` for `k ≤ i` follow
-- HINT: from `hY k (lt_of_le_of_lt hk hi)` (`k ≤ i < n`), first and second component, and their
-- HINT: hypotheses about `a` are `ha.1 : a.size ≤ M` and `ha.2 : a.depth ≤ e`.
-- GENERAL: (it belongs next to `size_scaleSeq_le` in `MulSem`, or in `MulLawsList`)
@[blueprint "aux:arithimpl-mulu-bounded-scaleseq"
  (statement := /-- If $a$ has size $\le M$ and depth $\le e$ and $Y$ is $(n,M,e)$-bounded, the
    partial product $a\cdot2^j\cdot Y$ is $(n,2M+1,e+1)$-bounded. -/)]
theorem umulZero_bounded_scaleSeq {a : Formula V} {Y : BitSeq V} {n M e : ℕ} (j : ℕ)
    (ha : a.size ≤ M ∧ a.depth ≤ e) (hY : BitSeq.Bounded Y n M e) :
    BitSeq.Bounded (scaleSeq a j Y) n (2 * M + 1) (e + 1) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · exact size_scaleSeq_le ha.1 fun k hk => (hY k (lt_of_le_of_lt hk hi)).1
  · exact depth_scaleSeq_le ha.2 fun k hk => (hY k (lt_of_le_of_lt hk hi)).2

@[blueprint "aux:arithimpl-mulu-bounded-pplist"
  (statement := /-- If the first $B$ bits of $X$ have size $\le M$ and depth $\le e$ and $Y$ is
    $(n,M,e)$-bounded, the $B$ partial products $X_j\cdot2^j\cdot Y$ are
    $(n,2M+1,e+1)$-bounded. -/)]
theorem umulZero_bounded_ppList {X Y : BitSeq V} {B n M e : ℕ} (hX : BitSeq.Bounded X B M e)
    (hY : BitSeq.Bounded Y n M e) :
    ∀ Z ∈ ppList B X Y, BitSeq.Bounded Z n (2 * M + 1) (e + 1) := fun Z hZ => by
  obtain ⟨j, hj, rfl⟩ := mem_ppList.1 hZ
  exact umulZero_bounded_scaleSeq j (hX j hj) hY

@[blueprint "aux:arithimpl-mulu-bounded-usumb-pplist"
  (statement := /-- If the first $t$ bits of $X$ have size $\le M$ and depth $\le e$, $Y$ is
    $(n+b,M,e)$-bounded and $t(2^b-1)\le\ell$, the sum
    $\mathrm{usum}_b(X_{t-1}2^{t-1}Y,\dots,X_02^0Y)$ of the first $t$ partial products is
    $(n,\ 12\,(\ell(2\ell(2M+1)+4)+2)\,n^2,\ e+12)$-bounded. -/)]
theorem umulHigh_bounded_usumB_ppList {X Y : BitSeq V} {b t n M e ℓ : ℕ}
    (hX : BitSeq.Bounded X t M e) (hY : BitSeq.Bounded Y (n + b) M e)
    (hℓ : t * (2 ^ b - 1) ≤ ℓ) :
    BitSeq.Bounded (usumB b (ppList t X Y)) n
      (12 * (ℓ * (2 * (ℓ * (2 * M + 1)) + 4) + 1 + 1) * n ^ 2) (e + 1 + 11) :=
  bounded_usumB (umulZero_bounded_ppList hX hY) (by rw [length_ppList]; exact hℓ)

-- HINT: [B] template: `bounded_blockMask` in `TC0SubExp/ArithImpl/SumLawsUnsigned.lean`,
-- HINT:   `theorem bounded_blockMask {X : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e)
-- HINT:      (b par : ℕ) : BitSeq.Bounded (blockMask b par X) n (M + 1) (e + 1)`,
-- HINT: proved by `intro k hk`, `unfold blockMask`, `split_ifs`, then one bound per branch:
-- HINT: `exact bdd_mono (hX k hk)` for the branch with the bit `X k`, and
-- HINT: `exact ⟨by seq_arith, by seq_arith⟩` for the branch with the formula `Formula.bot`
-- HINT: (`Formula.bot` is `thr 1 []`, of size `1` and depth `1`; the tactic `seq_arith` rewrites
-- HINT: with `Formula.size_thr`, `Formula.depth_thr`, `sizeList_nil`, `depthList_nil` and calls
-- HINT: `omega`). `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) : A.size ≤ M' ∧ A.depth ≤ e'` proves
-- HINT: its side conditions `M ≤ M'`, `e ≤ e'` by `omega`.
-- HINT: Here `BitSeq.take t X k` is `if k < t then X k else Formula.bot` (`unfold BitSeq.take`).
-- HINT: What differs from the template: `X` is bounded up to `B` only, not up to `n`; in the first
-- HINT: branch (name the condition, `split_ifs with h`) the bit is `X k` with `h : k < t`, and
-- HINT: `k < B` follows from `h` and `ht : t ≤ B` (`lt_of_lt_of_le h ht`).
@[blueprint "aux:arithimpl-mulu-bounded-take"
  (statement := /-- If the first $B$ bits of $X$ have size $\le M$ and depth $\le e$ and
    $t\le B$, the truncation $(X_0,\dots,X_{t-1},\bot,\dots)$ is $(n,M+1,e+1)$-bounded for
    every $n$. -/)]
theorem umulOne_bounded_take {X : BitSeq V} {B t M e : ℕ} (hX : BitSeq.Bounded X B M e)
    (ht : t ≤ B) (n : ℕ) : BitSeq.Bounded (BitSeq.take t X) n (M + 1) (e + 1) := by
  intro k hk
  unfold BitSeq.take
  split_ifs with h
  · exact bdd_mono (hX k (lt_of_lt_of_le h ht))
  · exact ⟨by seq_arith, by seq_arith⟩

/-! #### (ii) Lengths of the lists of hypotheses of the list laws -/

-- GENERAL: (it belongs next to `usumZeroLaw_derivable`)
@[blueprint "aux:arithimpl-mulu-length-usumzero-hyps"
  (statement := /-- The law of a sum of zeros for a list of $m$ bit sequences at the horizon
    $n$ has at most $m\,n$ hypothesis sequents. -/)]
theorem umulZero_length_usumZeroLaw_hyps (b : ℕ) (Xs : List (BitSeq V)) (n : ℕ) :
    (usumZeroLaw b Xs n).hyps.length ≤ Xs.length * n := by
  simp only [usumZeroLaw]
  induction Xs with
  | nil => simp
  | cons X Xs ih =>
    rw [List.flatMap_cons, List.length_append, BitSeq.length_zeroSeqs, List.length_cons,
      Nat.succ_mul]
    omega

-- HINT: [A] same shape as `umulZero_length_usumZeroLaw_hyps` above (`simp only` with the name of
-- HINT: the law, then an induction on the list with `List.flatMap_cons`, `List.length_append`,
-- HINT: `BitSeq.length_zeroSeqs`, `List.length_cons`, `Nat.succ_mul` and `omega`).
-- HINT: `usumEqZeroLaw b Xs W n` has the hypotheses
-- HINT:   `BitSeq.zeroSeqs (usumB b Xs) 0 n ++ Xs.flatMap fun X => BitSeq.zeroSeqs X W n`.
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
-- HINT: What differs from the template: there is a first block of `n - 0` sequents in front of
-- HINT: the `flatMap` (`List.length_append` once more; it does not change in the induction, so
-- HINT: first prove `(Xs.flatMap fun X => BitSeq.zeroSeqs X W n).length ≤ Xs.length * n` by the
-- HINT: induction, as a `have`), and every block of the `flatMap` has `n - W ≤ n` sequents.
-- GENERAL: (it belongs next to `usumEqZeroLaw_derivable`)
@[blueprint "aux:arithimpl-mulu-length-usumeqzero-hyps"
  (statement := /-- The law of the summands of a zero sum for a list of $m$ bit sequences at
    the horizon $n$ has at most $n+m\,n$ hypothesis sequents. -/)]
theorem umulEqZero_length_usumEqZeroLaw_hyps (b : ℕ) (Xs : List (BitSeq V)) (W n : ℕ) :
    (usumEqZeroLaw b Xs W n).hyps.length ≤ n + Xs.length * n := by
  have hflat : (Xs.flatMap fun X => BitSeq.zeroSeqs X W n).length ≤ Xs.length * n := by
    induction Xs with
    | nil => simp
    | cons X Xs ih =>
      rw [List.flatMap_cons, List.length_append, BitSeq.length_zeroSeqs, List.length_cons,
        Nat.succ_mul]
      have : n - W ≤ n := Nat.sub_le n W
      omega
  simp only [usumEqZeroLaw, List.length_append, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `umulZero_length_usumZeroLaw_hyps` above (`simp only` with the name of
-- HINT: the law, then an induction on the list with `List.flatMap_cons`, `List.length_append`,
-- HINT: `List.length_cons`, `Nat.succ_mul` and `omega`).
-- HINT: `usumCongrLaw b Xs Ys n` has the hypotheses
-- HINT:   `(List.zip Xs Ys).flatMap fun p => BitSeq.eqSeqs p.1 p.2 n`.
-- HINT: `BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) : (BitSeq.eqSeqs X Y n).length = 2 * n`.
-- HINT: What differs from the template: the list is a `List.zip`, so the induction is on `Xs`
-- HINT: for all `Ys` (`induction Xs generalizing Ys`), with a case distinction on `Ys` in the
-- HINT: step (`cases Ys`): `List.zip_nil_left : [].zip l = []`,
-- HINT: `List.zip_nil_right : l.zip [] = []`,
-- HINT: `List.zip_cons_cons : (a :: as).zip (b :: bs) = (a, b) :: as.zip bs`; every block has
-- HINT: `2 * n` sequents instead of `n - 0`.
-- GENERAL: (it belongs next to `usumCongrLaw_derivable`)
@[blueprint "aux:arithimpl-mulu-length-usumcongr-hyps"
  (statement := /-- The congruence law of the unsigned iterated sum for two lists, the first of
    length $m$, at the horizon $n$ has at most $m\cdot2n$ hypothesis sequents. -/)]
theorem umulCongr_length_usumCongrLaw_hyps (b : ℕ) (Xs Ys : List (BitSeq V)) (n : ℕ) :
    (usumCongrLaw b Xs Ys n).hyps.length ≤ Xs.length * (2 * n) := by
  induction Xs generalizing Ys with
  | nil =>
    cases Ys <;> simp [usumCongrLaw]
  | cons X Xs ih =>
    cases Ys with
    | nil => simp [usumCongrLaw]
    | cons Y Ys =>
      have h := ih Ys
      simp only [usumCongrLaw] at h ⊢
      rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, BitSeq.length_eqSeqs,
          List.length_cons, Nat.add_mul, one_mul]
      omega

/-! #### Structural facts about the lists of partial products -/

-- HINT: [C] induction on `n` (for fixed `F`, `G`, `p`). Both lists are unfolded by
-- HINT: `BitSeq.revList_zero (F : ℕ → BitSeq V) : BitSeq.revList 0 F = []` and
-- HINT: `BitSeq.revList_succ (n : ℕ) (F : ℕ → BitSeq V) :
-- HINT:   BitSeq.revList (n + 1) F = F n :: BitSeq.revList n F`.
-- HINT: Base: the zip is `[]` and has no member. Step: rewrite `h` with `BitSeq.revList_succ`
-- HINT: (twice) and `List.zip_cons_cons : (a :: as).zip (b :: bs) = (a, b) :: as.zip bs`, then
-- HINT: `List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l`: either `p = (F n, G n)` (take `j := n`), or
-- HINT: the induction hypothesis gives `j < n`, and `j < n + 1`.
-- GENERAL: (it belongs next to `BitSeq.mem_revList` in `MulSem`)
@[blueprint "aux:arithimpl-mulu-mem-zip-revlist"
  (statement := /-- The pairs of the zip of the two reversed lists $(F_{n-1},\dots,F_0)$ and
    $(G_{n-1},\dots,G_0)$ are the pairs $(F_j,G_j)$, $j<n$. -/)]
theorem umulCongr_mem_zip_revList {n : ℕ} {F G : ℕ → BitSeq V} {p : BitSeq V × BitSeq V}
    (h : p ∈ List.zip (BitSeq.revList n F) (BitSeq.revList n G)) :
    ∃ j, j < n ∧ p = (F j, G j) := by
  induction n with
  | zero =>
    simp only [BitSeq.revList_zero, List.zip_nil_left, List.not_mem_nil] at h
  | succ n ih =>
    rw [BitSeq.revList_succ, BitSeq.revList_succ, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h⟩
    · obtain ⟨j, hj, hp⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩

-- HINT: [C] induction on `B`. `ppList B X Y` is `BitSeq.revList B fun j => scaleSeq (X j) j Y` by
-- HINT: definition, and the three lists are unfolded by
-- HINT: `ppList_succ (B : ℕ) (X Y : BitSeq V) :
-- HINT:   ppList (B + 1) X Y = scaleSeq (X B) B Y :: ppList B X Y` (twice) and
-- HINT: `BitSeq.revList_succ (n : ℕ) (F : ℕ → BitSeq V) :
-- HINT:   BitSeq.revList (n + 1) F = F n :: BitSeq.revList n F`.
-- HINT: Base: all three lists are `[]` (`rfl`). Step: rewrite with `ppList_succ`, `ppList_succ`,
-- HINT: `List.zipWith_cons_cons :
-- HINT:   List.zipWith f (a :: as) (b :: bs) = f a b :: List.zipWith f as bs`,
-- HINT: `BitSeq.revList_succ` and the induction hypothesis.
@[blueprint "aux:arithimpl-mulu-zipwith-uadd-pplist"
  (statement := /-- The list of the entrywise sums of the partial products of $X\cdot Y$ and of
    $X\cdot Z$ is the reversed list of the sums $X_j2^jY+X_j2^jZ$, $j<B$. -/)]
theorem umulAdd_zipWith_uadd_ppList (B : ℕ) (X Y Z : BitSeq V) :
    List.zipWith uadd (ppList B X Y) (ppList B X Z) =
      BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z) := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [ppList_succ, ppList_succ, List.zipWith_cons_cons, BitSeq.revList_succ, ih]

-- HINT: [C] a pure inequality over `ℕ`. `uaddSize n M` is `M + 12 * (M + 1) * n ^ 2` by definition
-- HINT: (`unfold uaddSize`). Use `Nat.add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d`,
-- HINT: `Nat.mul_le_mul : n₁ ≤ n₂ → m₁ ≤ m₂ → n₁ * m₁ ≤ n₂ * m₂`,
-- HINT: `Nat.mul_le_mul_left (k : ℕ) : m ≤ n → k * m ≤ k * n`,
-- HINT: `Nat.add_le_add_right : n ≤ m → ∀ (k : ℕ), n + k ≤ m + k` and
-- HINT: `Nat.pow_le_pow_left : n ≤ m → ∀ (i : ℕ), n ^ i ≤ m ^ i` (or `gcongr`).
-- GENERAL: (monotonicity of the size bound of a sum; it belongs next to `uaddSize` in `LawCalc`)
@[blueprint "aux:arithimpl-mulu-uaddsize-mono"
  (statement := /-- $\mathrm{uaddSize}(n,M)\le\mathrm{uaddSize}(n',M')$ for $n\le n'$ and
    $M\le M'$, where $\mathrm{uaddSize}(n,M)=M+12(M+1)n^2$. -/)]
theorem umulAdd_uaddSize_mono {n n' M M' : ℕ} (hn : n ≤ n') (hM : M ≤ M') :
    uaddSize n M ≤ uaddSize n' M' := by
  unfold uaddSize
  gcongr

/-! #### The bits of `X · 1` at a position -/

-- HINT: [C] the unfolding of three definitions at the position `i < t`.
-- HINT: `BitSeq.take b X i` is `if i < b then X i else Formula.bot` by definition (`unfold
-- HINT: BitSeq.take` or `simp only [BitSeq.take]`; `ite_eq_left : c → (if c then t else e) = t`),
-- HINT: with the conditions `i < t` (`h`) and `i < t + 1` (`Nat.lt_succ_of_lt h`), and
-- HINT: `scaleSeq_of_lt (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : i < j) :
-- HINT:   scaleSeq a j Y i = Formula.bot`.
@[blueprint "aux:arithimpl-mulu-one-bits-below"
  (statement := /-- Below the position $t$ ($i<t$): the truncations of $X$ to $t$ and to $t+1$
    bits have the bit $X_i$, and the partial product $X_t\cdot2^t\cdot\underline1$ has the
    formula $\bot$. -/)]
theorem umulOne_bits_below (X : BitSeq V) {t i : ℕ} (h : i < t) :
    BitSeq.take t X i = X i ∧ scaleSeq (X t) t (BitSeq.ofNat 1) i = Formula.bot ∧
      BitSeq.take (t + 1) X i = X i := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [BitSeq.take, h, ite_true]
  · exact scaleSeq_of_lt (X t) (BitSeq.ofNat 1) h
  · simp only [BitSeq.take, Nat.lt_succ_of_lt h, ite_true]

-- HINT: [C] the unfolding of three definitions at the position `t`.
-- HINT: `BitSeq.take b X i` is `if i < b then X i else Formula.bot` by definition
-- HINT: (`ite_eq_right : ¬c → (if c then t else e) = e` with `Nat.lt_irrefl t : ¬t < t` for the
-- HINT: first part, `ite_eq_left : c → (if c then t else e) = t` with `Nat.lt_succ_self t` for the
-- HINT: third). For the second part
-- HINT: `scaleSeq_of_le (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : j ≤ i) :
-- HINT:   scaleSeq a j Y i = Formula.and [a, Y (i - j)]` with `le_refl t`,
-- HINT: `Nat.sub_self (n : ℕ) : n - n = 0`, and `BitSeq.ofNat c i` is
-- HINT: `if c.testBit i = true then Formula.top else Formula.bot` by definition, with
-- HINT: `Nat.testBit_one_zero : Nat.testBit 1 0 = true`.
@[blueprint "aux:arithimpl-mulu-one-bits-at"
  (statement := /-- At the position $t$: the truncation of $X$ to $t$ bits has the formula
    $\bot$, the partial product $X_t\cdot2^t\cdot\underline1$ has the formula $X_t\wedge\top$,
    and the truncation of $X$ to $t+1$ bits has the bit $X_t$. -/)]
theorem umulOne_bits_at (X : BitSeq V) (t : ℕ) :
    BitSeq.take t X t = Formula.bot ∧
      scaleSeq (X t) t (BitSeq.ofNat 1) t = Formula.and [X t, Formula.top] ∧
      BitSeq.take (t + 1) X t = X t := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [BitSeq.take]
    rw [ite_eq_right (Nat.lt_irrefl t)]
  · rw [scaleSeq_of_le _ _ (le_refl t), Nat.sub_self]
    simp only [BitSeq.ofNat, Nat.testBit_one_zero]
    rfl
  · simp only [BitSeq.take]
    rw [ite_eq_left (Nat.lt_succ_self t)]

-- HINT: [C] the unfolding of three definitions at a position `i > t`.
-- HINT: `BitSeq.take b X i` is `if i < b then X i else Formula.bot` by definition
-- HINT: (`ite_eq_right : ¬c → (if c then t else e) = e`; the conditions `i < t` and `i < t + 1`
-- HINT: are false by `omega`). For the second part
-- HINT: `scaleSeq_of_le (a : Formula V) (Y : BitSeq V) {j i : ℕ} (h : j ≤ i) :
-- HINT:   scaleSeq a j Y i = Formula.and [a, Y (i - j)]` with `h.le`, and the bit `i - t ≥ 1` of
-- HINT: the constant `1` is `Formula.bot`:
-- HINT: `ofNat_eq_bot {c W i : ℕ} (h : c < 2 ^ W) (hi : W ≤ i) :
-- HINT:   (BitSeq.ofNat c : BitSeq V) i = Formula.bot` with `c := 1`, `W := 1` (`1 < 2 ^ 1` by
-- HINT: `by decide`, `1 ≤ i - t` by `omega`).
@[blueprint "aux:arithimpl-mulu-one-bits-above"
  (statement := /-- Above the position $t$ ($i>t$): the truncations of $X$ to $t$ and to $t+1$
    bits have the formula $\bot$, and the partial product $X_t\cdot2^t\cdot\underline1$ has the
    formula $X_t\wedge\bot$. -/)]
theorem umulOne_bits_above (X : BitSeq V) {t i : ℕ} (h : t < i) :
    BitSeq.take t X i = Formula.bot ∧
      scaleSeq (X t) t (BitSeq.ofNat 1) i = Formula.and [X t, Formula.bot] ∧
      BitSeq.take (t + 1) X i = Formula.bot := by
  refine ⟨?_, ?_, ?_⟩
  · unfold BitSeq.take
    rw [ite_eq_right (by omega : ¬ i < t)]
  · rw [scaleSeq_of_le (X t) (BitSeq.ofNat 1) h.le]
    rw [ofNat_eq_bot (c := 1) (W := 1) (i := i - t) (by decide) (by omega)]
  · unfold BitSeq.take
    rw [ite_eq_right (by omega : ¬ i < t + 1)]

end PartialProducts

/-! ### The bits of a partial product: derivations -/

section PartialProductDerivations

variable {V : Type u}

@[blueprint "aux:arithimpl-mulu-pplist-flatmap-each"
  (statement := /-- If for every $j<B$ every sequent of the list $F(X_j\cdot2^j\cdot Y)$ is
    derivable from $\mathcal H$ with depth $d$ and size $s$, then so is every sequent of the
    concatenation of the lists $F(P)$ over the partial products $P$ of $X\cdot Y$. -/)]
theorem umulZero_ppList_flatMap_derivesEach {hyps : Set (Sequent V)} {d s B : ℕ}
    {X Y : BitSeq V} {F : BitSeq V → List (Sequent V)}
    (h : ∀ j, j < B → DerivesEach hyps d s (F (scaleSeq (X j) j Y))) :
    DerivesEach hyps d s ((ppList B X Y).flatMap F) := fun S hS => by
  obtain ⟨Z, hZ, hS⟩ := List.mem_flatMap.1 hS
  obtain ⟨j, hj, rfl⟩ := mem_ppList.1 hZ
  exact h j hj S hS

-- GENERAL: (it belongs next to `usumCongrLaw_derivable`)
@[blueprint "aux:arithimpl-mulu-zip-revlist-each"
  (statement := /-- If for every $j<B$ the judgement $F_j\equiv_nG_j$ is derivable from
    $\mathcal H$ with depth $d$ and size $s$, then so is every hypothesis of the congruence law
    of the unsigned iterated sum for the lists $(F_{B-1},\dots,F_0)$ and
    $(G_{B-1},\dots,G_0)$. -/)]
theorem umulCongr_zip_derivesEach {hyps : Set (Sequent V)} {d s B n : ℕ} (b : ℕ)
    {F G : ℕ → BitSeq V} (h : ∀ j, j < B → DerivesEach hyps d s (BitSeq.eqSeqs (F j) (G j) n)) :
    DerivesEach hyps d s (usumCongrLaw b (BitSeq.revList B F) (BitSeq.revList B G) n).hyps :=
  fun S hS => by
  obtain ⟨p, hp, hS⟩ := List.mem_flatMap.1 hS
  obtain ⟨j, hj, rfl⟩ := umulCongr_mem_zip_revList hp
  exact h j hj S hS

@[blueprint "aux:arithimpl-mulu-zeroleft-scale"
  (statement := /-- \emph{A partial product with a false selector is false.} For a formula $a$
    of size $\le M$ and depth $\le e$, an $(n,M,e)$-bounded $Y$, $i<n$ and $D\ge e+3$: if
    $a\Rightarrow$ is derivable from $\mathcal H$ with depth $D$ and size $s$, then
    $(a\cdot2^j\cdot Y)_i\Rightarrow$ is derivable with depth $D$ and size $c\,(s+M+1)+2$ for a
    constant $c$. -/)]
theorem umulZeroLeft_scale_derives {hyps : Set (Sequent V)} (a : Formula V) (j : ℕ)
    (Y : BitSeq V) {i n M e D s : ℕ} (ha : a.size ≤ M ∧ a.depth ≤ e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) (hD : e + 3 ≤ D)
    (h : Derives hyps D s ([a] ⟹ [])) :
    Derives hyps D ((umulZeroLeftBitLaw (var 0) (var 1) : Law (Fin 2)).stepConst * (s + M + 1) + 2)
      ([scaleSeq a j Y i] ⟹ []) := by
  by_cases hji : j ≤ i
  · rw [scaleSeq_of_le a Y hji]
    exact ((Law.step_of_abstract _ umulZeroLeftBitLaw_valid (k := 3) (by decide) _
      (umulZeroLeftBitLaw_subst a (Y (i - j)))
      (umulZero_bit_atoms ha (hY (i - j) (by omega))) hD
      (DerivesEach.single h)).head).mono_bounds le_rfl (Nat.le_add_right _ _)
  · rw [scaleSeq_of_lt a Y (Nat.not_le.1 hji)]
    exact Derives.bot_nil.mono_bounds (by omega) (Nat.le_add_left _ _)

@[blueprint "aux:arithimpl-mulu-zeroright-scale"
  (statement := /-- \emph{A partial product is false where the second operand is.} For a
    formula $a$ of size $\le M$ and depth $\le e$, an $(n,M,e)$-bounded $Y$, $i<n$ and
    $D\ge e+3$: if $Y_{i-j}\Rightarrow$ is derivable from $\mathcal H$ with depth $D$ and size
    $s$ (in the case $j\le i$), then $(a\cdot2^j\cdot Y)_i\Rightarrow$ is derivable with depth
    $D$ and size $c\,(s+M+1)+2$ for a constant $c$. -/)]
theorem umulZeroRight_scale_derives {hyps : Set (Sequent V)} (a : Formula V) (j : ℕ)
    (Y : BitSeq V) {i n M e D s : ℕ} (ha : a.size ≤ M ∧ a.depth ≤ e)
    (hY : BitSeq.Bounded Y n M e) (hi : i < n) (hD : e + 3 ≤ D)
    (h : j ≤ i → Derives hyps D s ([Y (i - j)] ⟹ [])) :
    Derives hyps D
      ((umulZeroRightBitLaw (var 0) (var 1) : Law (Fin 2)).stepConst * (s + M + 1) + 2)
      ([scaleSeq a j Y i] ⟹ []) := by
  by_cases hji : j ≤ i
  · rw [scaleSeq_of_le a Y hji]
    exact ((Law.step_of_abstract _ umulZeroRightBitLaw_valid (k := 3) (by decide) _
      (umulZeroRightBitLaw_subst a (Y (i - j)))
      (umulZero_bit_atoms ha (hY (i - j) (by omega))) hD
      (DerivesEach.single (h hji))).head).mono_bounds le_rfl (Nat.le_add_right _ _)
  · rw [scaleSeq_of_lt a Y (Nat.not_le.1 hji)]
    exact Derives.bot_nil.mono_bounds (by omega) (Nat.le_add_left _ _)

@[blueprint "aux:arithimpl-mulu-congr-scale"
  (statement := /-- \emph{Congruence of a partial product.} For formulas $a,a'$ of size
    $\le M$ and depth $\le e$, $(n,M,e)$-bounded $Y,Y'$ and $D\ge e+3$: if
    $a\Leftrightarrow a'$ is derivable from $\mathcal H$ with depth $D$ and size $s_1$ and
    $Y\equiv_nY'$ with size $s_2$, then $a\cdot2^j\cdot Y\equiv_na'\cdot2^j\cdot Y'$ is derivable
    with depth $D$ and size $3+c\,(s_1+s_2+M+1)$ for a constant $c$. -/)]
theorem umulCongr_scale_derivesEach {hyps : Set (Sequent V)} (a a' : Formula V) (j : ℕ)
    (Y Y' : BitSeq V) {n M e D s₁ s₂ : ℕ} (ha : a.size ≤ M ∧ a.depth ≤ e)
    (ha' : a'.size ≤ M ∧ a'.depth ≤ e) (hY : BitSeq.Bounded Y n M e)
    (hY' : BitSeq.Bounded Y' n M e) (hD : e + 3 ≤ D)
    (h₁ : DerivesEach hyps D s₁ (Formula.iffSeqs a a'))
    (h₂ : DerivesEach hyps D s₂ (BitSeq.eqSeqs Y Y' n)) :
    DerivesEach hyps D
      (3 + (umulCongrBitLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).stepConst *
        (s₁ + s₂ + M + 1))
      (BitSeq.eqSeqs (scaleSeq a j Y) (scaleSeq a' j Y') n) := by
  refine DerivesEach.eqSeqs_split (W := j) (fun i _ hij => ?_) (fun i hi hji => ?_)
  · /-- Below the shift both bits are the formula $\bot$. -/
    rw [scaleSeq_of_lt a Y hij, scaleSeq_of_lt a' Y' hij]
    exact (DerivesEach.iffSeqs_refl_le (M := 1) (e := 1)
      ⟨by seq_arith, by seq_arith⟩).mono_depth
  · /-- From the shift on: the congruence law of a conjunction. -/
    rw [scaleSeq_of_le a Y hji, scaleSeq_of_le a' Y' hji]
    exact Law.step_of_abstract _ umulCongrBitLaw_valid (k := 3) (by decide) _
      (umulCongrBitLaw_subst a a' (Y (i - j)) (Y' (i - j)))
      (umulCongr_bit_atoms ha ha' (hY (i - j) (by omega)) (hY' (i - j) (by omega))) hD
      (h₁.append (h₂.eqSeqs_bit (i := i - j) (by omega)))

@[blueprint "aux:arithimpl-mulu-one-disjoint"
  (statement := /-- For a bit sequence $X$ whose bits $X_t$ and $X_i$ (if $i<t$) have size
    $\le M$ and depth $\le e$, and $D\ge e+4$: the four sequents that say that the truncation
    $(X_0,\dots,X_{t-1},\bot,\dots)$ and the partial product $X_t\cdot2^t\cdot\underline1$ are
    disjoint at position $i$ with disjunction the bit $i$ of $(X_0,\dots,X_t,\bot,\dots)$ are
    derivable with depth $D$ and size $c\,(M+1)$ for a constant $c$ (three cases: $i<t$,
    $i=t$, $i>t$; each is an instance of a valid law over one atom). -/)]
theorem umulOne_disjoint_derivesEach {hyps : Set (Sequent V)} (X : BitSeq V) (t i : ℕ)
    {M e D : ℕ} (hXt : (X t).size ≤ M ∧ (X t).depth ≤ e)
    (hXi : i < t → (X i).size ≤ M ∧ (X i).depth ≤ e) (hD : e + 4 ≤ D) :
    DerivesEach hyps D
      (((uaddDisjointLeftLaw (var 0) : Law (Fin 1)).stepConst +
        (umulOneAtLaw (var 0) : Law (Fin 1)).stepConst +
        (umulOneAboveLaw (var 0) : Law (Fin 1)).stepConst) * (M + 1))
      (uaddDisjointSeqs (BitSeq.take t X i) (scaleSeq (X t) t (BitSeq.ofNat 1) i)
        (BitSeq.take (t + 1) X i)) := by
  rcases Nat.lt_trichotomy i t with h | h | h
  · /-- Below $t$: the operands $X_i$, $\bot$ with disjunction $X_i$. -/
    obtain ⟨h1, h2, h3⟩ := umulOne_bits_below X h
    rw [h1, h2, h3]
    exact ((Law.derivable_of_abstract _ uaddDisjointLeftLaw_valid (k := 3) (by decide) _
      (uaddDisjointLeftLaw_subst (X i)) (umulOne_bit_atoms (hXi h))).apply_nil
        rfl).mono_bounds (by omega) (Nat.mul_le_mul_right _ (by omega))
  · /-- At $t$: the operands $\bot$, $X_t\wedge\top$ with disjunction $X_t$. -/
    obtain ⟨h1, h2, h3⟩ := umulOne_bits_at X t
    rw [h, h1, h2, h3]
    exact ((Law.derivable_of_abstract _ umulOneAtLaw_valid (k := 4) (by decide) _
      (umulOneAtLaw_subst (X t)) (umulOne_bit_atoms hXt)).apply_nil
        rfl).mono_bounds hD (Nat.mul_le_mul_right _ (by omega))
  · /-- Above $t$: the operands $\bot$, $X_t\wedge\bot$ with disjunction $\bot$. -/
    obtain ⟨h1, h2, h3⟩ := umulOne_bits_above X h
    rw [h1, h2, h3]
    exact ((Law.derivable_of_abstract _ umulOneAboveLaw_valid (k := 4) (by decide) _
      (umulOneAboveLaw_subst (X t)) (umulOne_bit_atoms hXt)).apply_nil
        rfl).mono_bounds hD (Nat.mul_le_mul_right _ (by omega))

-- HINT: [B] template: `ultNonzeroInv_bdd` in `TC0SubExp/ArithImpl/AddLawsOrder.lean`,
-- HINT:   `theorem ultNonzeroInv_bdd {X Y : BitSeq V} {n M e i : ℕ} (hX : BitSeq.Bounded X n M e)
-- HINT:      (hY : BitSeq.Bounded Y n M e) (hi : i ≤ n) :
-- HINT:      ∀ P ∈ [[borrow X Y i] ⟹ (List.range i).map (usub Y X), …],
-- HINT:        P.depth ≤ e + 8 ∧ P.size ≤ carrySize n (M + 1) + n * (12 * (M + 1) * n ^ 2) + 1`,
-- HINT: proved by stating the bounds of the formulas of the sequent as hypotheses (`have h₁ := …`,
-- HINT: `have h₃ := sizeList_depthList_range_map_le …`) and then
-- HINT: `exact ⟨by seq_arith, by seq_arith⟩` (the tactic `seq_arith` rewrites the size and the
-- HINT: depth of an explicit sequent with `Sequent.size_mk`, `Sequent.depth_mk`, `sizeList_cons`,
-- HINT: `sizeList_nil`, `depthList_cons`, `depthList_nil` in the goal and in all hypotheses, and
-- HINT: calls `omega`; it uses hypotheses that are conjunctions).
-- HINT: `sizeList_depthList_range_map_le {X : BitSeq V} {n M e i : ℕ}
-- HINT:   (hX : BitSeq.Bounded X n M e) (hi : i ≤ n) :
-- HINT:   sizeList ((List.range i).map X) ≤ n * M ∧ depthList ((List.range i).map X) ≤ e`.
-- HINT: What differs from the template: one sequent instead of a list of two (no `intro P hP`, no
-- HINT: case distinction), the antecedent is the given formula `y` with the bound `hy`, and the
-- HINT: lemma above is used with `n := B`, `i := B` (`le_rfl`). Counted: the size of the sequent
-- HINT: is `y.size + sizeList ((List.range B).map X) + 1 ≤ M + B * M + 1`.
@[blueprint "aux:arithimpl-mulu-eqzero-cover-bdd"
  (statement := /-- If the first $B$ bits of $X$ and a formula $y$ have size $\le M$ and depth
    $\le e$, the sequent $y\Rightarrow X_0,\dots,X_{B-1}$ has depth $\le e$ and size
    $\le M+BM+1$. -/)]
theorem umulEqZero_cover_bdd {X : BitSeq V} {B M e : ℕ} {y : Formula V}
    (hX : BitSeq.Bounded X B M e) (hy : y.size ≤ M ∧ y.depth ≤ e) :
    (([y] : List (Formula V)) ⟹ (List.range B).map X).depth ≤ e ∧
      (([y] : List (Formula V)) ⟹ (List.range B).map X).size ≤ M + B * M + 1 := by
  have h₁ : (([y] : List (Formula V)) ⟹ (List.range B).map X).depth ≤ e := by
    have hd := (sizeList_depthList_range_map_le (X := X) (n := B) (M := M) (e := e) hX le_rfl).2
    have hy' := hy.2
    simp only [Sequent.depth_mk, depthList_cons, depthList_nil]
    omega
  have h₂ : (([y] : List (Formula V)) ⟹ (List.range B).map X).size ≤ M + B * M + 1 := by
    have hs := (sizeList_depthList_range_map_le (X := X) (n := B) (M := M) (e := e) hX le_rfl).1
    have hy' := hy.1
    simp only [Sequent.size_mk, sizeList_cons, sizeList_nil]
    omega
  exact ⟨h₁, h₂⟩

@[blueprint "aux:arithimpl-mulu-eqzero-cut"
  (statement := /-- \emph{The cuts of the law of zero divisors.} If
    $\Rightarrow X_0,\dots,X_{B-1}$ is a hypothesis, $X_j,y\Rightarrow$ is derivable from
    $\mathcal H$ with depth $d$ and size $t$ for every $j<B$, $B\le m$, and the sequent
    $y\Rightarrow X_0,\dots,X_{B-1}$ has depth $\le d$ and size $\le L$, then $y\Rightarrow$ is
    derivable with depth $d$ and size $2L+m\,(t+5L)$ (weakening of the hypothesis, then one cut
    per bit of $X$). -/)]
theorem umulEqZero_cut_derives {hyps : Set (Sequent V)} {X : BitSeq V} {B : ℕ} {y : Formula V}
    {d t m L : ℕ} (hmem : (([] : List (Formula V)) ⟹ (List.range B).map X) ∈ hyps)
    (hXy : ∀ j, j < B → Derives hyps d t ([X j, y] ⟹ [])) (hm : B ≤ m)
    (hd : (([y] : List (Formula V)) ⟹ (List.range B).map X).depth ≤ d)
    (hL : (([y] : List (Formula V)) ⟹ (List.range B).map X).size ≤ L) :
    Derives hyps d (L + L + m * (t + 5 * L)) ([y] ⟹ []) :=
  Derives.cut_succ_all_le ((List.range B).map X)
    (fun A hA => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hA
      exact hXy j (List.mem_range.1 hj))
    ((Derives.hyp_le hmem (by seq_arith) (by seq_arith)).weaken_le (List.nil_subset _)
      (List.Subset.refl _) hd hL)
    (by rw [List.length_map, List.length_range]; exact hm) hL

end PartialProductDerivations

/-! ### Congruence and zero -/

-- PROOF. The two lists of partial products have the same length `B` (`length_ppList`), and the
-- members of `List.zip (ppList B X Y) (ppList B X' Y')` are the pairs
-- `(scaleSeq (X j) j Y, scaleSeq (X' j) j Y')`, `j < B` (`umulCongr_mem_zip_revList`). The
-- hypotheses of `usumCongrLaw_derivable` (entries of depth `e + 1`) are, for `j < B`,
--   `scaleSeq (X j) j Y ≡ₙ scaleSeq (X' j) j Y'`   (`umulCongr_scale_derivesEach`):
-- below `j` both bits are `⊥`; at `i = j + k < n` the valid law over four atoms
--   `x ⟺ x', y ⟺ y' ⊢ and [x, y] ⟺ and [x', y']`   (`umulCongrBitLaw`)
-- with `X j ⟺ X' j` (a hypothesis, `j < B`) and `Y k ⟺ Y' k` (a hypothesis, `k < n`).
-- `Law.Derivable.apply` with at most `B · 2 n` hypotheses.
-- Depth: `usumCongrLaw` at entries of depth `e + 1` (`e + 41`).
@[blueprint "lem:arith-mul-umulcongr-derivable"
  (statement := /-- \emph{Congruence of the unsigned product in PTK:} for $b\ge1$, $B\le2^b$
    and operands whose bits ($X_j,X'_j$ for $j<B$; $Y_k,Y'_k$ for $k<n+2b$) have size $\le M$
    and depth $\le e$, the law $X\equiv_BX',\ Y\equiv_nY'\vdash
    \mathrm{umul}_{b,B}(X,Y)\equiv_n\mathrm{umul}_{b,B}(X',Y')$ is derivable with depth $e+42$
    and size $c\,((n+B+2^b+1)(M+1))^c$. -/)]
theorem umulCongrLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b B : ℕ) (X X' Y Y' : BitSeq V)
    (n M e : ℕ), 1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e → BitSeq.Bounded X' B M e →
      BitSeq.Bounded Y (n + 2 * b) M e → BitSeq.Bounded Y' (n + 2 * b) M e →
      (umulCongrLaw b B X X' Y Y' n).Derivable (e + 42)
        (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hCg⟩ := usumCongrLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b B X X' Y Y' n M e hb hB hX hX'
    hY hY' => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. The partial
    products are $(n+2b,2M_1+1,e+1)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hBM : B ≤ M₁ := by omega
    have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
    have hX₁' : BitSeq.Bounded X' B M₁ e := hX'.mono_bdd
    have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
    have hY₁' : BitSeq.Bounded Y' (n + 2 * b) M₁ e := hY'.mono_bdd
    have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
    have hYn' : BitSeq.Bounded Y' n M₁ e := hY₁'.mono (by omega) le_rfl le_rfl
    let H : Set (Sequent V) := {H | H ∈ (umulCongrLaw b B X X' Y Y' n).hyps}
    /-- The hypotheses of the law: $X\equiv_BX'$ and $Y\equiv_nY'$. -/
    have hXX : DerivesEach H (e + 42) _ (BitSeq.eqSeqs X X' B) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hP => List.mem_append_left _ hP) hX₁ hX₁').mono_depth
    have hYY : DerivesEach H (e + 42) _ (BitSeq.eqSeqs Y Y' n) :=
      (DerivesEach.eqSeqs_of_hyps (fun _ hP => List.mem_append_right _ hP) hYn hYn').mono_depth
    /-- The partial products are congruent: $X_j2^jY\equiv_nX'_j2^jY'$ for $j<B$ (bit by bit,
    the congruence law of a conjunction). These are the hypotheses of the congruence law of the
    unsigned iterated sum for the two lists of partial products. -/
    have hpair : ∀ j, j < B → DerivesEach H (e + 42) _
        (BitSeq.eqSeqs (scaleSeq (X j) j Y) (scaleSeq (X' j) j Y') n) := fun j hj =>
      umulCongr_scale_derivesEach (X j) (X' j) j Y Y' (hX₁ j hj) (hX₁' j hj) hYn hYn'
        (by omega) (hXX.eqSeqs_bit hj) hYY
    have hh : DerivesEach H (e + 42) _
        (usumCongrLaw b (ppList B X Y) (ppList B X' Y') n).hyps :=
      umulCongr_zip_derivesEach b (F := fun j => scaleSeq (X j) j Y)
        (G := fun j => scaleSeq (X' j) j Y') hpair
    /-- The congruence law of the unsigned iterated sum at entries of depth $e+1$: depth
    $e+41$. -/
    have fin := ((hCg b (ppList B X Y) (ppList B X' Y') n (2 * M₁ + 1) (e + 1) hb
      (by rw [length_ppList, length_ppList]) (by rw [length_ppList]; exact hB)
      (fun Z hZ => (List.mem_append.1 hZ).elim (umulZero_bounded_ppList hX₁ hY₁ Z)
        (umulZero_bounded_ppList hX₁' hY₁' Z))).of_le (d' := e + 42) (by omega)
      (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
        (r := M₁ * (2 * n)) le_rfl
        ((umulCongr_length_usumCongrLaw_hyps b _ _ n).trans
          (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM))) hh
    exact fin
  case hf => poly_bdd

-- PROOF. `usumZeroLaw_derivable` for the list `ppList B X Y` (entries of depth `e + 1`: depth
-- `e + 41`). Its hypotheses: every partial product is `≡ₙ 0`. The bit of `scaleSeq (X j) j Y`
-- at `i` is `⊥` (`Derives.bot_nil`) or `and [X j, Y (i - j)]`, refuted by the valid law
-- `(x ⟹) ⊢ (and [x, y] ⟹)` from the hypothesis `X j ⟹` (`j < B`):
-- `umulZeroLeft_scale_derives`.
@[blueprint "lem:arith-mul-umulzeroleft-derivable"
  (statement := /-- \emph{Zero on the left, in PTK:} for $b\ge1$, $B\le2^b$ and bounded
    operands, the law $X\equiv_B\underline0\vdash\mathrm{umul}_{b,B}(X,Y)\equiv_n\underline0$ is
    derivable with depth $e+42$ and size $c\,((n+B+2^b+1)(M+1))^c$. -/)]
theorem umulZeroLeftLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b B : ℕ) (X Y : BitSeq V)
    (n M e : ℕ), 1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e →
      BitSeq.Bounded Y (n + 2 * b) M e →
      (umulZeroLeftLaw b B X Y n).Derivable (e + 42)
        (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hZr⟩ := usumZeroLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b B X Y n M e hb hB hX hY =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hBM : B ≤ M₁ := by omega
    have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
    have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
    let H : Set (Sequent V) := {H | H ∈ (umulZeroLeftLaw b B X Y n).hyps}
    /-- The hypotheses of the law: $X_j\Rightarrow$ for $j<B$. -/
    have hXz : DerivesEach H (e + 42) (M₁ + 1) (BitSeq.zeroSeqs X 0 B) :=
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => hP) (fun i _ hi => hX₁ i hi)).mono_depth
    /-- Every partial product is zero: its bit at $i$ is $\bot$ or $X_j\wedge Y_{i-j}$ with
    $X_j$ false. These are the hypotheses of the law of a sum of zeros. -/
    have hpz : ∀ j, j < B → DerivesEach H (e + 42) _
        (BitSeq.zeroSeqs (scaleSeq (X j) j Y) 0 n) := fun j hj =>
      DerivesEach.zeroSeqs fun i _ hi => umulZeroLeft_scale_derives (X j) j Y (hX₁ j hj) hYn hi
        (by omega) (hXz.zeroSeqs_bit (Nat.zero_le j) hj)
    have hh : DerivesEach H (e + 42) _ (usumZeroLaw b (ppList B X Y) n).hyps :=
      umulZero_ppList_flatMap_derivesEach (F := fun Z => BitSeq.zeroSeqs Z 0 n) hpz
    /-- The law of a sum of zeros at entries of depth $e+1$: depth $e+41$. -/
    have fin := ((hZr b (ppList B X Y) n (2 * M₁ + 1) (e + 1) hb
      (by rw [length_ppList]; exact hB) (umulZero_bounded_ppList hX₁ hY₁)).of_le
      (d' := e + 42) (by omega)
      (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
        (r := M₁ * n) le_rfl
        ((umulZero_length_usumZeroLaw_hyps b _ n).trans
          (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM))) hh
    exact fin
  case hf => poly_bdd

-- PROOF. As `umulZeroLeftLaw_derivable`, with the valid law `(y ⟹) ⊢ (and [x, y] ⟹)` and the
-- hypothesis `Y (i - j) ⟹` (`i - j < n`): `umulZeroRight_scale_derives`.
@[blueprint "lem:arith-mul-umulzeroright-derivable"
  (statement := /-- \emph{Zero on the right, in PTK:} for $b\ge1$, $B\le2^b$ and bounded
    operands, the law $Y\equiv_n\underline0\vdash\mathrm{umul}_{b,B}(X,Y)\equiv_n\underline0$ is
    derivable with depth $e+42$ and size $c\,((n+B+2^b+1)(M+1))^c$. -/)]
theorem umulZeroRightLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b B : ℕ) (X Y : BitSeq V)
    (n M e : ℕ), 1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e →
      BitSeq.Bounded Y (n + 2 * b) M e →
      (umulZeroRightLaw b B X Y n).Derivable (e + 42)
        (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hZr⟩ := usumZeroLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b B X Y n M e hb hB hX hY =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hBM : B ≤ M₁ := by omega
    have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
    have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
    let H : Set (Sequent V) := {H | H ∈ (umulZeroRightLaw b B X Y n).hyps}
    /-- The hypotheses of the law: $Y_k\Rightarrow$ for $k<n$. -/
    have hYz : DerivesEach H (e + 42) (M₁ + 1) (BitSeq.zeroSeqs Y 0 n) :=
      (DerivesEach.zeroSeqs_of_hyps (fun _ hP => hP) (fun i _ hi => hYn i hi)).mono_depth
    /-- Every partial product is zero: its bit at $i$ is $\bot$ or $X_j\wedge Y_{i-j}$ with
    $Y_{i-j}$ false. These are the hypotheses of the law of a sum of zeros. -/
    have hpz : ∀ j, j < B → DerivesEach H (e + 42) _
        (BitSeq.zeroSeqs (scaleSeq (X j) j Y) 0 n) := fun j hj =>
      DerivesEach.zeroSeqs fun i _ hi => umulZeroRight_scale_derives (X j) j Y (hX₁ j hj) hYn hi
        (by omega) (fun _ => hYz.zeroSeqs_bit (Nat.zero_le (i - j)) (by omega))
    have hh : DerivesEach H (e + 42) _ (usumZeroLaw b (ppList B X Y) n).hyps :=
      umulZero_ppList_flatMap_derivesEach (F := fun Z => BitSeq.zeroSeqs Z 0 n) hpz
    /-- The law of a sum of zeros at entries of depth $e+1$: depth $e+41$. -/
    have fin := ((hZr b (ppList B X Y) n (2 * M₁ + 1) (e + 1) hb
      (by rw [length_ppList]; exact hB) (umulZero_bounded_ppList hX₁ hY₁)).of_le
      (d' := e + 42) (by omega)
      (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
        (r := M₁ * n) le_rfl
        ((umulZero_length_usumZeroLaw_hyps b _ n).trans
          (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM))) hh
    exact fin
  case hf => poly_bdd

/-! ### Distributivity -/

@[blueprint "lem:arith-mul-umuladd-valid"
  (statement := /-- \emph{Unsigned distributivity is valid:} for $b\ge1$, $B\le2^b$ and
    arbitrary bit sequences, every assignment makes the sequents of
    $\mathrm{umul}_{b,B}(X,Y+Z)\equiv_n\mathrm{umul}_{b,B}(X,Y)+\mathrm{umul}_{b,B}(X,Z)$
    true. -/)]
theorem umulAddLaw_valid {V : Type u} {b B : ℕ} (hb : 1 ≤ b) (hB : B ≤ 2 ^ b)
    (X Y Z : BitSeq V) (n : ℕ) : (umulAddLaw b B X Y Z n).Valid := by
  intro σ _
  change ∀ S ∈ BitSeq.eqSeqs _ _ n, S.eval σ = true
  have hadd : ∀ P Q : BitSeq V, BitSeq.val σ (uadd P Q) n =
      (BitSeq.val σ P n + BitSeq.val σ Q n) % 2 ^ n := fun P Q => by
    rw [← val_uadd σ P Q n, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (BitSeq.val_lt σ (uadd P Q) n)]
  rw [BitSeq.forall_eqSeqs_eval_iff, val_umulB σ hb hB, hadd, hadd, val_umulB σ hb hB,
    val_umulB σ hb hB, Nat.mul_mod_mod, ← Nat.add_mod, Nat.mul_add]

-- PROOF (a chain of two steps). With `Ps := ppList B X Y`, `Qs := ppList B X Z`:
--   `umulB b B X (uadd Y Z) = usumB b (ppList B X (uadd Y Z))`
--   `   ≡ usumB b (List.zipWith uadd Ps Qs)`      `usumCongrLaw_derivable`; its hypotheses are
--            `scaleSeq (X j) j (uadd Y Z) ≡ₙ uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)`,
--            `j < B`: `scaleAddLaw_derivable` (`List.zipWith uadd Ps Qs` is the reversed list
--            of the right sides: `umulAdd_zipWith_uadd_ppList`)
--   `   ≡ uadd (usumB b Ps) (usumB b Qs)`         `usumAddLaw_derivable`.
-- The second operand `uadd Y Z` is read up to `n + 2 b`: `Y`, `Z` are bounded there, and
-- `n + 2 b ≤ 3 M₁` (`b < 2^b`), so the sizes of the sums are bounded by
-- `uaddSize (3 M₁) (2 M₁ + 1)` (`umulAdd_uaddSize_mono`).
-- Depth: the congruence at entries of depth `e + 8` (`e + 48`); `scaleAddLaw` (`e + 16`);
-- linearity at entries of depth `e + 1` (`e + 49`).
@[blueprint "lem:arith-mul-umuladd-derivable"
  (statement := /-- \emph{Unsigned distributivity in PTK:} for $b\ge1$, $B\le2^b$ and bounded
    operands, $\vdash\mathrm{umul}_{b,B}(X,Y+Z)\equiv_n\mathrm{umul}_{b,B}(X,Y)+
    \mathrm{umul}_{b,B}(X,Z)$ is derivable with depth $e+50$ and size
    $c\,((n+B+2^b+1)(M+1))^c$. -/)]
theorem umulAddLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b B : ℕ) (X Y Z : BitSeq V)
    (n M e : ℕ), 1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e →
      BitSeq.Bounded Y (n + 2 * b) M e → BitSeq.Bounded Z (n + 2 * b) M e →
      (umulAddLaw b B X Y Z n).Derivable (e + 50)
        (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hCg⟩ := usumCongrLaw_derivable.{u}
  obtain ⟨c₂, hAd⟩ := usumAddLaw_derivable.{u}
  obtain ⟨c₃, hSa⟩ := scaleAddLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b B X Y Z n M e hb hB hX hY hZ =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. Notation:
    $P_j=X_j2^jY$, $Q_j=X_j2^jZ$ ($(n+2b,2M_1+1,e+1)$-bounded). The operands are read up to
    $n+2b\le3M_1$: with $U=\mathrm{uaddSize}(3M_1,2M_1+1)$ the sum $Y+Z$ is
    $(n+2b,U,e+7)$-bounded, and the entries $X_j2^j(Y+Z)$ and $P_j+Q_j$ of the two lists of the
    congruence are $(n+2b,2U+1,e+8)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hBM : B ≤ M₁ := by omega
    have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
    have hnb : n + 2 * b ≤ 3 * M₁ := by omega
    have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
    have hZ₁ : BitSeq.Bounded Z (n + 2 * b) M₁ e := hZ.mono_bdd
    have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
    have hZn : BitSeq.Bounded Z n M₁ e := hZ₁.mono (by omega) le_rfl le_rfl
    obtain ⟨U, hU⟩ : ∃ U, U = uaddSize (3 * M₁) (2 * M₁ + 1) := ⟨_, rfl⟩
    have hU1 : 2 * M₁ + 1 ≤ U := by
      rw [hU]
      exact Nat.le_add_right _ _
    have hUa : uaddSize (n + 2 * b) M₁ ≤ U := by
      rw [hU]
      exact umulAdd_uaddSize_mono hnb (by omega)
    have hUb : uaddSize (n + 2 * b) (2 * M₁ + 1) ≤ U := by
      rw [hU]
      exact umulAdd_uaddSize_mono hnb le_rfl
    have hYZ : BitSeq.Bounded (uadd Y Z) (n + 2 * b) U (e + 7) :=
      (bounded_uadd_common hY₁ hZ₁).mono_bdd hUa
    have hL : ∀ j, j < B →
        BitSeq.Bounded (scaleSeq (X j) j (uadd Y Z)) (n + 2 * b) (2 * U + 1) (e + 8) :=
      fun j hj => (umulZero_bounded_scaleSeq j (bdd_mono (hX₁ j hj)) hYZ).mono_bdd
    have hR : ∀ j, j < B → BitSeq.Bounded (uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z))
        (n + 2 * b) (2 * U + 1) (e + 8) := fun j hj =>
      (bounded_uadd_common (umulZero_bounded_scaleSeq j (hX₁ j hj) hY₁)
        (umulZero_bounded_scaleSeq j (hX₁ j hj) hZ₁)).mono_bdd
    let H : Set (Sequent V) := {H | H ∈ (umulAddLaw b B X Y Z n).hyps}
    /-- The list of the entrywise sums $P_j+Q_j$ of the two lists of partial products. -/
    have e1 : List.zipWith uadd (ppList B X Y) (ppList B X Z) =
        BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z) :=
      umulAdd_zipWith_uadd_ppList B X Y Z
    /-- Scaling distributes over addition: $X_j2^j(Y+Z)\equiv_nP_j+Q_j$ for $j<B$ (depth
    $e+16$). These are the hypotheses of the congruence law of the unsigned iterated sum. -/
    have hpair : ∀ j, j < B → DerivesEach H (e + 50) _
        (BitSeq.eqSeqs (scaleSeq (X j) j (uadd Y Z))
          (uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)) n) := fun j hj =>
      ((hSa (X j) j Y Z n M₁ e (hX₁ j hj).1 (hX₁ j hj).2 hYn hZn).apply_nil rfl).mono_depth
    have hh : DerivesEach H (e + 50) _
        (usumCongrLaw b (ppList B X (uadd Y Z))
          (BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)) n).hyps :=
      umulCongr_zip_derivesEach b (F := fun j => scaleSeq (X j) j (uadd Y Z))
        (G := fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)) hpair
    /-- Step 1: $\mathrm{usum}_b(X_j2^j(Y+Z))_j\equiv_n\mathrm{usum}_b(P_j+Q_j)_j$, the
    congruence at entries of depth $e+8$ (depth $e+48$). -/
    have s1 : DerivesEach H (e + 50) _
        (BitSeq.eqSeqs (usumB b (ppList B X (uadd Y Z)))
          (usumB b (BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)))
          n) :=
      ((hCg b (ppList B X (uadd Y Z))
        (BitSeq.revList B fun j => uadd (scaleSeq (X j) j Y) (scaleSeq (X j) j Z)) n
        (2 * U + 1) (e + 8) hb (by rw [length_ppList, BitSeq.length_revList])
        (by rw [length_ppList]; exact hB)
        (fun W hW => (List.mem_append.1 hW).elim
          (fun h => by
            obtain ⟨j, hj, rfl⟩ := mem_ppList.1 h
            exact hL j hj)
          (fun h => by
            obtain ⟨j, hj, rfl⟩ := BitSeq.mem_revList.1 h
            exact hR j hj))).of_le (d' := e + 50) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
          (r := M₁ * (2 * n)) le_rfl
          ((umulCongr_length_usumCongrLaw_hyps b _ _ n).trans
            (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM))) hh
    /-- Step 2: $\mathrm{usum}_b(P_j+Q_j)_j\equiv_n\mathrm{usum}_b(P_j)_j+\mathrm{usum}_b(Q_j)_j$,
    linearity at entries of depth $e+1$ (depth $e+49$). -/
    have s2 : DerivesEach H (e + 50) _
        (BitSeq.eqSeqs (usumB b (List.zipWith uadd (ppList B X Y) (ppList B X Z)))
          (uadd (usumB b (ppList B X Y)) (usumB b (ppList B X Z))) n) :=
      ((hAd b (ppList B X Y) (ppList B X Z) n (2 * M₁ + 1) (e + 1) hb
        (by rw [length_ppList, length_ppList]) (by rw [length_ppList]; exact hB)
        (fun W hW => (List.mem_append.1 hW).elim (umulZero_bounded_ppList hX₁ hY₁ W)
          (umulZero_bounded_ppList hX₁ hZ₁ W))).of_le (d' := e + 50) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl
    /-- Transitivity; the left side is $\mathrm{umul}_{b,B}(X,Y+Z)$ by definition. -/
    have fin := s1.eqSeqs_trans (s2.of_eq (congrArg (fun L => BitSeq.eqSeqs (usumB b L)
      (uadd (usumB b (ppList B X Y)) (usumB b (ppList B X Z))) n) e1))
    subst hU
    exact fin
  case hf => poly_bdd

/-! ### The exact width -/

-- PROOF (an unrolled induction over the partial products).
-- `S t := usumB b (ppList t X Y)` for `t ≤ B` (`ppList t X Y` are the suffixes of
-- `ppList B X Y`: `ppList_succ`; no `exists_suffix_chain` is needed),
--   `Inv t := BitSeq.zeroSeqs (S t) (t + B') n`   (at most `n` sequents):
-- the sum of the first `t` partial products is below `2^(t + B')`.
-- Base: `S 0 = usumB b [] ≡ₙ 0` (`usumNilLaw_derivable`).
-- Step: `S (t+1) ≡ₙ uadd (S t) P` with `P := scaleSeq (X t) t Y` (`usumConsLaw_derivable`,
-- `t + 1 ≤ B ≤ 2^b`). `P` vanishes from `t + B'` on: its bit at `i ≥ t + B'` is
-- `and [X t, Y (i - t)]` with `B' ≤ i - t < n`, refuted from the hypothesis `Y (i - t) ⟹` (the
-- valid law `(y ⟹) ⊢ (and [x, y] ⟹)`). `uaddHighLaw_derivable` at `(S t, P)` and the width
-- `t + B'`: the bits of `uadd (S t) P` from `t + B' + 1` on are false; transfer along `≡ₙ`
-- (`DerivesEach.zeroSeqs_of_eqSeqs_zeroSeqs`). The conclusion is `Inv B`.
-- No slack constant and no complement: `2^(t + B') + 2^(t + B') = 2^(t + 1 + B')`.
-- Depth: the recurrence at entries of depth `e + 1` (`e + 39`); `uaddHighLaw` at operands of
-- depth `e + 12` (`e + 27`).
@[blueprint "lem:arith-mul-umulhigh-derivable"
  (statement := /-- \emph{The exact width of the product, in PTK:} for $b\ge1$, $B\le2^b$ and
    bounded operands, the law $(Y_i\Rightarrow)\ (B'\le i<n)\vdash
    (\mathrm{umul}_{b,B}(X,Y)_i\Rightarrow)\ (B+B'\le i<n)$ is derivable with depth $e+40$ and
    size $c\,((n+B+2^b+1)(M+1))^c$. -/)]
theorem umulHighLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b B : ℕ) (X Y : BitSeq V)
    (B' n M e : ℕ), 1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e →
      BitSeq.Bounded Y (n + 2 * b) M e →
      (umulHighLaw b B X Y B' n).Derivable (e + 40)
        (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumConsLaw_derivable.{u}
  obtain ⟨c₂, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨c₃, hHi⟩ := uaddHighLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b B X Y B' n M e hb hB hX hY =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. Notation:
    $P_t=X_t\cdot2^t\cdot Y$ and $S_t=\mathrm{usum}_b(P_{t-1},\dots,P_0)$ for $t\le B$. The
    partial products are $(n+2b,2M_1+1,e+1)$-bounded; the sums $S_t$ and the $P_t$ are
    $(n,K,e+12)$-bounded with $K=12\,(M_1^2(2M_1^2(2M_1+1)+4)+2)\,n^2+2M_1+1$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hBM : B ≤ M₁ := by omega
    have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
    have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (2 * M₁ + 1)) + 4) + 1 + 1) *
        n ^ 2 + (2 * M₁ + 1) := ⟨_, rfl⟩
    have hP : ∀ t, t < B → BitSeq.Bounded (scaleSeq (X t) t Y) (n + 2 * b) (2 * M₁ + 1)
        (e + 1) := fun t ht => umulZero_bounded_scaleSeq t (hX₁ t ht) hY₁
    have hPK : ∀ t, t < B → BitSeq.Bounded (scaleSeq (X t) t Y) n K (e + 12) := fun t ht =>
      ((hP t ht).mono (by omega) le_rfl le_rfl).mono_bdd
    have hS : ∀ t, t ≤ B → BitSeq.Bounded (usumB b (ppList t X Y)) n K (e + 12) := fun t ht =>
      (umulHigh_bounded_usumB_ppList (ℓ := M₁ * M₁) (hX₁.mono ht le_rfl le_rfl)
        (hY₁.mono (by omega) le_rfl le_rfl)
        (Nat.mul_le_mul (ht.trans hBM) (by omega))).mono_bdd
    /-- The invariant at $t\le B$ is $\mathrm{Inv}_t=\bigl((S_t)_i\Rightarrow\bigr)_{t+B'\le
    i<n}$ (at most $n$ sequents): the sum of the first $t$ partial products is below
    $2^{t+B'}$. -/
    let H : Set (Sequent V) := {H | H ∈ (umulHighLaw b B X Y B' n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.zeroSeqs (usumB b (ppList t X Y)) (t + B') n
    have hline : ∀ t k, t ≤ k → t ≤ B → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) _
        (BitSeq.zeroSeqs (usumB b (ppList t X Y)) (t + B') n) := fun t k htk htB =>
      (DerivesEach.zeroSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩)
        (fun i _ hi => hS t htB i hi)).mono_depth
    /-- The hypotheses of the law: $Y_i\Rightarrow$ for $B'\le i<n$. -/
    have hYz : ∀ k, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 40) (M₁ + 1)
        (BitSeq.zeroSeqs Y B' n) := fun k =>
      (DerivesEach.zeroSeqs_of_hyps (fun S hS' => Or.inl hS')
        (fun i _ hi => hYn i hi)).mono_depth
    /-- Base: the empty sum is zero. -/
    have h0 : DerivesEach H (e + 40) _ (Inv 0) :=
      (((hNil V b n).apply_nil rfl).mono_depth (d' := e + 40)).zeroSeqs_mono
        (Nat.zero_le (0 + B')) le_rfl
    /-- The recurrence at entries of depth $e+1$: $S_{t+1}\equiv_nS_t+P_t$ (depth $e+39$). -/
    have hrec : ∀ t, t < B → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
        (BitSeq.eqSeqs (usumB b (ppList (t + 1) X Y))
          (uadd (usumB b (ppList t X Y)) (scaleSeq (X t) t Y)) n) := fun t ht =>
      (((hUc b (scaleSeq (X t) t Y) (ppList t X Y) n (2 * M₁ + 1) (e + 1) hb
        (by rw [length_ppList]; omega)
        (fun Z hZ => (List.mem_cons.1 hZ).elim (fun h => h ▸ hP t ht)
          (umulZero_bounded_ppList (hX₁.mono ht.le le_rfl le_rfl) hY₁ Z))).of_le
        (d' := e + 40) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl).of_eq
        (congrArg (fun L => BitSeq.eqSeqs (usumB b L)
          (uadd (usumB b (ppList t X Y)) (scaleSeq (X t) t Y)) n) (ppList_succ t X Y).symm)
    /-- The partial product $P_t$ vanishes from $t+B'$ on: its bit at $i\ge t+B'$ is
    $X_t\wedge Y_{i-t}$ with $B'\le i-t<n$. -/
    have hPz : ∀ t, t < B → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
        (BitSeq.zeroSeqs (scaleSeq (X t) t Y) (t + B') n) := fun t ht =>
      DerivesEach.zeroSeqs fun i hi hin => umulZeroRight_scale_derives (X t) t Y (hX₁ t ht) hYn
        hin (by omega) (fun _ => (hYz t).zeroSeqs_bit (i := i - t) (by omega) (by omega))
    /-- The high bits of the sum $S_t+P_t$ of two numbers below $2^{t+B'}$ (operands of depth
    $e+12$: depth $e+27$). -/
    have hhigh : ∀ t, t < B → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
        (BitSeq.zeroSeqs (uadd (usumB b (ppList t X Y)) (scaleSeq (X t) t Y)) (t + B' + 1) n) :=
      fun t ht =>
      ((hHi (usumB b (ppList t X Y)) (scaleSeq (X t) t Y) (t + B') n K (e + 12) (hS t ht.le)
        (hPK t ht)).apply (r := 2 * n) (by omega) (length_uaddHighLaw_hyps _ _ _ le_rfl)
        ((hline t t le_rfl ht.le).append (hPz t ht))).left
    /-- Step ($t<B$): transfer along the recurrence; $2^{t+B'}+2^{t+B'}=2^{t+1+B'}$. -/
    have hstep : ∀ t, t < B → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 40) _
        (Inv (t + 1)) := fun t ht =>
      ((hrec t ht).zeroSeqs_of_eqSeqs_zeroSeqs (hhigh t ht)).zeroSeqs_mono (by omega) le_rfl
    /-- Assembly: the unrolled induction over $t=0,\dots,B$ with at most $n$ sequents per
    invariant; the conclusion is the last invariant. -/
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ B, S ∈ Inv j}) (e + 40) _
        (BitSeq.zeroSeqs (usumB b (ppList B X Y)) (B + B') n) := hline B B le_rfl le_rfl
    have fin := DerivesEach.of_invariant Inv B (ℓ := n)
      (fun t _ => (BitSeq.length_zeroSeqs _ _ _).le.trans (Nat.sub_le _ _)) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hBM) _) _)
    subst hK
    exact fin'
  case hf => poly_bdd

/-! ### One, and the number of partial products -/

-- PROOF (an unrolled induction over the bits of `X`).
-- `S t := usumB b (ppList t X (BitSeq.ofNat 1))`,
--   `Inv t := BitSeq.eqSeqs (S t) (BitSeq.take t X) n`,  `t ≤ B`.
-- Base: `usumNilLaw_derivable`, and `BitSeq.take 0 X` is `⊥` everywhere.
-- Step: `S (t+1) ≡ₙ uadd (S t) P`, `P := scaleSeq (X t) t (BitSeq.ofNat 1)`
-- (`usumConsLaw_derivable`) `≡ₙ uadd (BitSeq.take t X) P` (`uaddCongr_derivesEach`, `Inv t`)
-- `≡ₙ BitSeq.take (t+1) X`: addition of disjoint operands, `uaddDisjoint_derivesEach` of
-- `TC0SubExp.ArithImpl.SumLawsUnsigned` with `Z := BitSeq.take (t+1) X`; at a position `i` the
-- four sequents `uaddDisjointSeqs` are instances of valid laws over one atom:
--   `i < t`: `(X i, ⊥)` with disjunction `X i` (`uaddDisjointLeftLaw`);
--   `i = t`: `(⊥, and [X t, ⊤])` with disjunction `X t` (`umulOneAtLaw`);
--   `i > t`: `(⊥, and [X t, ⊥])` with disjunction `⊥` (`umulOneAboveLaw`)
-- (`umulOne_disjoint_derivesEach`; the formulas at a position: `umulOne_bits_below`,
-- `umulOne_bits_at`, `umulOne_bits_above`).
-- Depth: the entries have depth `≤ e + 2` (the constant bits of `BitSeq.ofNat 1` have depth
-- `1`, so `and [X t, ⊤]` has depth `max e 1 + 1`): the recurrence `e + 40`; the congruence at
-- operands of depth `e + 13` (`e + 28`); the disjoint addition at operands of depth `e + 13`
-- (`e + 25`).
@[blueprint "lem:arith-mul-umulone-derivable"
  (statement := /-- \emph{One on the right, in PTK:} for $b\ge1$, $B\le2^b$ and a bit sequence
    $X$ whose first $B$ bits have size $\le M$ and depth $\le e$,
    $\vdash\mathrm{umul}_{b,B}(X,\underline1)\equiv_n(X_0,\dots,X_{B-1},\bot,\dots)$ is
    derivable with depth $e+42$ and size $c\,((n+B+2^b+1)(M+1))^c$. -/)]
theorem umulOneLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b B : ℕ) (X : BitSeq V) (n M e : ℕ),
    1 ≤ b → B ≤ 2 ^ b → BitSeq.Bounded X B M e →
      (umulOneLaw b B X n).Derivable (e + 42) (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumConsLaw_derivable.{u}
  obtain ⟨c₂, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨c₃, hG⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨c₄, hDj⟩ := uaddDisjoint_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b B X n M e hb hB hX => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. Notation:
    $P_t=X_t\cdot2^t\cdot\underline1$, $S_t=\mathrm{usum}_b(P_{t-1},\dots,P_0)$ and
    $T_t=(X_0,\dots,X_{t-1},\bot,\dots)$ for $t\le B$. The first $B$ bits of $X$ and the bits of
    $\underline1$ have size $\le M_1+1$ and depth $\le e+1$ (the constant bits have depth $1$),
    so the $P_t$ are $(\cdot,2(M_1+1)+1,e+2)$-bounded; $S_t$, $T_t$, $P_t$ are
    $(n,K,e+13)$-bounded with $K=12\,(M_1^2(2M_1^2(2(M_1+1)+1)+4)+2)\,n^2+2(M_1+1)+1$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hBM : B ≤ M₁ := by omega
    have hX₁ : BitSeq.Bounded X B (M₁ + 1) (e + 1) := hX.mono_bdd
    have hI : ∀ m, BitSeq.Bounded (BitSeq.ofNat 1 : BitSeq V) m (M₁ + 1) (e + 1) := fun m =>
      (bounded_ofNat 1 m).mono_bdd
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (2 * (M₁ + 1) + 1)) + 4) + 1 + 1) *
        n ^ 2 + (2 * (M₁ + 1) + 1) := ⟨_, rfl⟩
    have hP : ∀ t, t < B → ∀ m, BitSeq.Bounded (scaleSeq (X t) t (BitSeq.ofNat 1)) m
        (2 * (M₁ + 1) + 1) (e + 2) := fun t ht m =>
      umulZero_bounded_scaleSeq t (hX₁ t ht) (hI m)
    have hPK : ∀ t, t < B → BitSeq.Bounded (scaleSeq (X t) t (BitSeq.ofNat 1)) n K (e + 13) :=
      fun t ht => (hP t ht n).mono_bdd
    have hS : ∀ t, t ≤ B →
        BitSeq.Bounded (usumB b (ppList t X (BitSeq.ofNat 1))) n K (e + 13) := fun t ht =>
      (umulHigh_bounded_usumB_ppList (ℓ := M₁ * M₁) (hX₁.mono ht le_rfl le_rfl) (hI (n + b))
        (Nat.mul_le_mul (ht.trans hBM) (by omega))).mono_bdd
    have hT : ∀ t, t ≤ B → BitSeq.Bounded (BitSeq.take t X) n K (e + 13) := fun t ht =>
      (umulOne_bounded_take hX₁ ht n).mono_bdd
    have hbdc : ∀ t, t < B → ∀ Z ∈ scaleSeq (X t) t (BitSeq.ofNat 1) ::
        ppList t X (BitSeq.ofNat 1), BitSeq.Bounded Z (n + 2 * b) (2 * (M₁ + 1) + 1) (e + 2) :=
      fun t ht Z hZ => by
      rcases List.mem_cons.1 hZ with rfl | hZ
      · exact hP t ht (n + 2 * b)
      · exact umulZero_bounded_ppList (hX₁.mono ht.le le_rfl le_rfl) (hI (n + 2 * b)) Z hZ
    /-- The invariant at $t\le B$ is $\mathrm{Inv}_t=(S_t\equiv_nT_t)$ ($2n$ sequents): the sum
    of the first $t$ bits $X_j2^j$ is the number of the first $t$ bits. -/
    let H : Set (Sequent V) := {H | H ∈ (umulOneLaw b B X n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.eqSeqs (usumB b (ppList t X (BitSeq.ofNat 1))) (BitSeq.take t X) n
    have hline : ∀ t k, t ≤ k → t ≤ B → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 42) _
        (BitSeq.eqSeqs (usumB b (ppList t X (BitSeq.ofNat 1))) (BitSeq.take t X) n) :=
      fun t k htk htB =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩) (hS t htB)
        (hT t htB)).mono_depth
    /-- Base: the empty sum is zero, and the bits of $T_0$ are the formula $\bot$: two false
    formulas are equivalent. -/
    have hz : DerivesEach H (e + 42) _
        (BitSeq.zeroSeqs (usumB b ([] : List (BitSeq V))) 0 n) :=
      ((hNil V b n).apply_nil rfl).mono_depth
    have h0 : DerivesEach H (e + 42) _ (Inv 0) :=
      DerivesEach.eqSeqs fun i hi => DerivesEach.iffSeqs_of_false (M := K)
        (hz.zeroSeqs_bit (Nat.zero_le i) hi)
        ((Derives.bot_nil.mono_depth (d' := e + 42)).zero_congr
          (ite_eq_right (Nat.not_lt_zero i)).symm)
        (bdd_mono (hS 0 (Nat.zero_le B) i hi)) (bdd_mono (hT 0 (Nat.zero_le B) i hi))
    /-- The recurrence at entries of depth $e+2$: $S_{t+1}\equiv_nS_t+P_t$ (depth $e+40$). -/
    have hrec : ∀ t, t < B → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
        (BitSeq.eqSeqs (usumB b (ppList (t + 1) X (BitSeq.ofNat 1)))
          (uadd (usumB b (ppList t X (BitSeq.ofNat 1))) (scaleSeq (X t) t (BitSeq.ofNat 1)))
          n) := fun t ht =>
      (((hUc b (scaleSeq (X t) t (BitSeq.ofNat 1)) (ppList t X (BitSeq.ofNat 1)) n
        (2 * (M₁ + 1) + 1) (e + 2) hb (by rw [length_ppList]; omega) (hbdc t ht)).of_le
        (d' := e + 42) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl).of_eq
        (congrArg (fun L => BitSeq.eqSeqs (usumB b L)
          (uadd (usumB b (ppList t X (BitSeq.ofNat 1))) (scaleSeq (X t) t (BitSeq.ofNat 1))) n)
          (ppList_succ t X (BitSeq.ofNat 1)).symm)
    /-- Congruence of addition with the lines of $\mathrm{Inv}_t$: $S_t+P_t\equiv_nT_t+P_t$
    (operands of depth $e+13$: depth $e+28$). -/
    have hcg : ∀ t, t < B → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
        (BitSeq.eqSeqs
          (uadd (usumB b (ppList t X (BitSeq.ofNat 1))) (scaleSeq (X t) t (BitSeq.ofNat 1)))
          (uadd (BitSeq.take t X) (scaleSeq (X t) t (BitSeq.ofNat 1))) n) := fun t ht =>
      hG _ (usumB b (ppList t X (BitSeq.ofNat 1))) (BitSeq.take t X)
        (scaleSeq (X t) t (BitSeq.ofNat 1)) (scaleSeq (X t) t (BitSeq.ofNat 1)) n K (e + 13)
        (e + 42) _ _ (hS t ht.le) (hT t ht.le) (hPK t ht) (hPK t ht) (by omega)
        (hline t t le_rfl ht.le) (DerivesEach.eqSeqs_refl (hPK t ht)).mono_depth
    /-- Addition of disjoint operands: $T_t+P_t\equiv_nT_{t+1}$; at every position the four
    sequents are an instance of a valid law over one atom. -/
    have hdj : ∀ t, t < B → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
        (BitSeq.eqSeqs (uadd (BitSeq.take t X) (scaleSeq (X t) t (BitSeq.ofNat 1)))
          (BitSeq.take (t + 1) X) n) := fun t ht =>
      (hDj _ (BitSeq.take t X) (scaleSeq (X t) t (BitSeq.ofNat 1)) (BitSeq.take (t + 1) X) n K
        (e + 13) (e + 42) _ (hT t ht.le) (hPK t ht) (hT (t + 1) ht) (by omega)
        (fun i _ => umulOne_disjoint_derivesEach X t i (hX₁ t ht)
          (fun hit => hX₁ i (hit.trans ht)) (by omega))).left
    /-- Step ($t<B$): $S_{t+1}\equiv S_t+P_t\equiv T_t+P_t\equiv T_{t+1}$. -/
    have hstep : ∀ t, t < B → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 42) _
        (Inv (t + 1)) := fun t ht =>
      ((hrec t ht).eqSeqs_trans (hcg t ht)).eqSeqs_trans (hdj t ht)
    /-- Assembly: the unrolled induction over $t=0,\dots,B$ with $2n$ sequents per invariant;
    the conclusion is the last invariant. -/
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ B, S ∈ Inv j}) (e + 42) _
        (BitSeq.eqSeqs (usumB b (ppList B X (BitSeq.ofNat 1))) (BitSeq.take B X) n) :=
      hline B B le_rfl le_rfl
    have fin := DerivesEach.of_invariant Inv B (ℓ := 2 * n)
      (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hBM) _) _)
    subst hK
    exact fin'
  case hf => poly_bdd

-- PROOF (an unrolled induction over the additional partial products). First with one block
-- length `b'`:
--   `Inv t := BitSeq.eqSeqs (usumB b' (ppList (B + t) X Y)) (usumB b' (ppList B X Y)) n`,
-- `t ≤ B' - B`. Base: reflexivity. Step (`ppList_succ`): `usumConsLaw_derivable b'`, then
-- `uaddZeroLaw_derivable` (the partial product `scaleSeq (X (B+t)) (B+t) Y` is `≡ₙ 0`, from the
-- hypothesis `X (B + t) ⟹` and the valid law `(x ⟹) ⊢ (and [x, y] ⟹)`), then `Inv t`.
-- Finally `usumBlockLaw_derivable b' b` for the list `ppList B X Y` (`B ≤ 2^b, 2^b'`); this
-- needs the operands up to `n + 2 b + 2 b'`.
-- Depth: the recurrence (`e + 39`); the zero law at operands of depth `e + 12` (`e + 27`);
-- the change of the block length at entries of depth `e + 1` (`e + 41`).
@[blueprint "lem:arith-mul-umulwidth-derivable"
  (statement := /-- \emph{Partial products of false bits can be dropped, in PTK:} for
    $b,b'\ge1$, $B\le B'$, $B\le2^b$, $B'\le2^{b'}$ and bounded operands, the law
    $(X_j\Rightarrow)\ (B\le j<B')\vdash\mathrm{umul}_{b',B'}(X,Y)\equiv_n
    \mathrm{umul}_{b,B}(X,Y)$ is derivable with depth $e+43$ and size
    $c\,((n+B'+2^b+2^{b'}+1)(M+1))^c$. -/)]
theorem umulWidthLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b b' B B' : ℕ) (X Y : BitSeq V)
    (n M e : ℕ), 1 ≤ b → 1 ≤ b' → B ≤ B' → B ≤ 2 ^ b → B' ≤ 2 ^ b' → BitSeq.Bounded X B' M e →
      BitSeq.Bounded Y (n + 2 * b + 2 * b') M e →
      (umulWidthLaw b b' B B' X Y n).Derivable (e + 43)
        (c * ((n + B' + 2 ^ b + 2 ^ b' + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hUc⟩ := usumConsLaw_derivable.{u}
  obtain ⟨c₂, hZe⟩ := uaddZeroLaw_derivable.{u}
  obtain ⟨c₃, hBl⟩ := usumBlockLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b b' B B' X Y n M e hb hb' hBB
    hB hB' hX hY => ?main⟩
  case main =>
    /-- Write $B'=B+m$. All sizes are expressed in the horizon $n$ and in
    $M_1=M+(n+B'+2^b+2^{b'})$. Notation: $P_t=X_t\cdot2^t\cdot Y$ and
    $S_t=\mathrm{usum}_{b'}(P_{t-1},\dots,P_0)$ for $t\le B'$; the partial products are
    $(n+2b',2M_1+1,e+1)$-bounded, the sums $S_t$ and the $P_t$ are $(n,K,e+12)$-bounded with
    $K=12\,(M_1^2(2M_1^2(2M_1+1)+4)+2)\,n^2+2M_1+1$. -/
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hBB
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + (B + m) + 2 ^ b + 2 ^ b') := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hpos' : 0 < 2 ^ b' := Nat.two_pow_pos b'
    have hmM : m ≤ M₁ := by omega
    have hBM : B + m ≤ M₁ := by omega
    have hX₁ : BitSeq.Bounded X (B + m) M₁ e := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y (n + 2 * b + 2 * b') M₁ e := hY.mono_bdd
    have hYb' : BitSeq.Bounded Y (n + 2 * b') M₁ e := hY₁.mono (by omega) le_rfl le_rfl
    have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (2 * M₁ + 1)) + 4) + 1 + 1) *
        n ^ 2 + (2 * M₁ + 1) := ⟨_, rfl⟩
    have hP : ∀ t, t < B + m → BitSeq.Bounded (scaleSeq (X t) t Y) (n + 2 * b') (2 * M₁ + 1)
        (e + 1) := fun t ht => umulZero_bounded_scaleSeq t (hX₁ t ht) hYb'
    have hPK : ∀ t, t < B + m → BitSeq.Bounded (scaleSeq (X t) t Y) n K (e + 12) := fun t ht =>
      ((hP t ht).mono (by omega) le_rfl le_rfl).mono_bdd
    have hS : ∀ t, t ≤ B + m → BitSeq.Bounded (usumB b' (ppList t X Y)) n K (e + 12) :=
      fun t ht =>
      (umulHigh_bounded_usumB_ppList (ℓ := M₁ * M₁) (hX₁.mono ht le_rfl le_rfl)
        (hYb'.mono (by omega) le_rfl le_rfl)
        (Nat.mul_le_mul (ht.trans hBM) (by omega))).mono_bdd
    /-- The invariant at $t\le m$ is $\mathrm{Inv}_t=(S_{B+t}\equiv_nS_B)$ ($2n$ sequents): the
    partial products $P_B,\dots,P_{B+t-1}$ do not contribute. -/
    let H : Set (Sequent V) := {H | H ∈ (umulWidthLaw b b' B (B + m) X Y n).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.eqSeqs (usumB b' (ppList (B + t) X Y)) (usumB b' (ppList B X Y)) n
    have hline : ∀ t k, t ≤ k → t ≤ m → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 43) _
        (BitSeq.eqSeqs (usumB b' (ppList (B + t) X Y)) (usumB b' (ppList B X Y)) n) :=
      fun t k htk htm =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩) (hS (B + t) (by omega))
        (hS B (by omega))).mono_depth
    /-- The hypotheses of the law: $X_j\Rightarrow$ for $B\le j<B'$. -/
    have hXz : ∀ k, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 43) (M₁ + 1)
        (BitSeq.zeroSeqs X B (B + m)) := fun k =>
      (DerivesEach.zeroSeqs_of_hyps (fun S hS' => Or.inl hS')
        (fun i _ hi => hX₁ i hi)).mono_depth
    /-- Base: reflexivity. -/
    have h0 : DerivesEach H (e + 43) _ (Inv 0) :=
      (DerivesEach.eqSeqs_refl (hS B (by omega))).mono_depth
    /-- The recurrence at entries of depth $e+1$: $S_{B+t+1}\equiv_nS_{B+t}+P_{B+t}$ (depth
    $e+39$). -/
    have hrec : ∀ t, t < m → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 43) _
        (BitSeq.eqSeqs (usumB b' (ppList (B + t + 1) X Y))
          (uadd (usumB b' (ppList (B + t) X Y)) (scaleSeq (X (B + t)) (B + t) Y)) n) :=
      fun t ht =>
      (((hUc b' (scaleSeq (X (B + t)) (B + t) Y) (ppList (B + t) X Y) n (2 * M₁ + 1) (e + 1) hb'
        (by rw [length_ppList]; omega)
        (fun Z hZ => (List.mem_cons.1 hZ).elim (fun h => h ▸ hP (B + t) (by omega))
          (umulZero_bounded_ppList (hX₁.mono (by omega) le_rfl le_rfl) hYb' Z))).of_le
        (d' := e + 43) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl).of_eq
        (congrArg (fun L => BitSeq.eqSeqs (usumB b' L)
          (uadd (usumB b' (ppList (B + t) X Y)) (scaleSeq (X (B + t)) (B + t) Y)) n)
          (ppList_succ (B + t) X Y).symm)
    /-- The partial product $P_{B+t}$ is zero: its selector $X_{B+t}$ is false. -/
    have hPz : ∀ t, t < m → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 43) _
        (BitSeq.zeroSeqs (scaleSeq (X (B + t)) (B + t) Y) 0 n) := fun t ht =>
      DerivesEach.zeroSeqs fun i _ hi => umulZeroLeft_scale_derives (X (B + t)) (B + t) Y
        (hX₁ (B + t) (by omega)) hYn hi (by omega)
        ((hXz t).zeroSeqs_bit (Nat.le_add_right B t) (by omega))
    /-- The zero law of addition at operands of depth $e+12$: $S_{B+t}+P_{B+t}\equiv_nS_{B+t}$
    (depth $e+27$). -/
    have hzero : ∀ t, t < m → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 43) _
        (BitSeq.eqSeqs
          (uadd (usumB b' (ppList (B + t) X Y)) (scaleSeq (X (B + t)) (B + t) Y))
          (usumB b' (ppList (B + t) X Y)) n) := fun t ht =>
      ((hZe (usumB b' (ppList (B + t) X Y)) (scaleSeq (X (B + t)) (B + t) Y) n K (e + 12)
        (hS (B + t) (by omega)) (hPK (B + t) (by omega))).apply (r := n) (by omega)
        (length_uaddZeroLaw_hyps _ _ le_rfl) (hPz t ht)).left
    /-- Step ($t<m$): $S_{B+t+1}\equiv S_{B+t}+P_{B+t}\equiv S_{B+t}\equiv S_B$. -/
    have hstep : ∀ t, t < m → DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 43) _
        (Inv (t + 1)) := fun t ht =>
      ((hrec t ht).eqSeqs_trans (hzero t ht)).eqSeqs_trans (hline t t le_rfl ht.le)
    /-- The change of the block length for the $B$ partial products, at entries of depth
    $e+1$ (depth $e+41$). -/
    have hblock : DerivesEach (H ∪ {S | ∃ j ≤ m, S ∈ Inv j}) (e + 43) _
        (BitSeq.eqSeqs (usumB b' (ppList B X Y)) (usumB b (ppList B X Y)) n) :=
      ((hBl b' b (ppList B X Y) n (2 * M₁ + 1) (e + 1) hb' hb (by rw [length_ppList]; omega)
        (by rw [length_ppList]; exact hB)
        (umulZero_bounded_ppList (hX₁.mono (by omega) le_rfl le_rfl)
          (hY₁.mono (by omega) le_rfl le_rfl))).of_le (d' := e + 43) (by omega)
        (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply_nil rfl
    /-- Assembly: the unrolled induction over $t=0,\dots,m$ with $2n$ sequents per invariant;
    the conclusion is the last invariant followed by the change of the block length. -/
    have hQ : DerivesEach (H ∪ {S | ∃ j ≤ m, S ∈ Inv j}) (e + 43) _
        (BitSeq.eqSeqs (usumB b' (ppList (B + m) X Y)) (usumB b (ppList B X Y)) n) :=
      (hline m m le_rfl le_rfl).eqSeqs_trans hblock
    have fin := DerivesEach.of_invariant Inv m (ℓ := 2 * n)
      (fun t _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hmM) _) _)
    subst hK
    exact fin'
  case hf => poly_bdd

/-! ### No zero divisors -/

-- PROOF. `usumEqZeroLaw_derivable` for the list `ppList B X Y`
-- at the width `W := B + B'` (every partial product `scaleSeq (X j) j Y`, `j < B`, vanishes
-- from `j + B'` on, as in `umulHighLaw_derivable`: from the hypotheses `Y k ⟹`, `B' ≤ k < n`),
-- with the hypothesis `umulB b B X Y ≡ₙ 0` of the law: every partial product is `≡ₙ 0`, i.e.
--   `and [X j, Y k] ⟹`   for `j < B`, `j + k < n`.
-- For `k < B'` (so `j + k < B + B' ≤ n`): `X j, Y k ⟹` (the valid law
-- `(and [x, y] ⟹) ⊢ (x, y ⟹)`, `umulEqZeroSplitLaw`), and the `B` cuts with the hypothesis
-- `⟹ X 0, …, X (B-1)`, weakened to `Y k ⟹ X 0, …, X (B-1)` (`Derives.cut_succ_all_le`:
-- `umulEqZero_cut_derives`), give `Y k ⟹`.
-- The horizon `B + B' + ⌈log₂ (B + 1)⌉ + 3 ≤ n` is the one of `usumEqZeroLaw_derivable`; users
-- derive `umulB b B X Y ≡ₙ 0` at such a horizon from the first `B + B'` bits with
-- `umulHighLaw_derivable`.
-- Depth: `usumEqZeroLaw` at entries of depth `e + 1` (`e + 49`).
@[blueprint "lem:arith-mul-umuleqzero-derivable"
  (statement := /-- \emph{No zero divisors, in PTK:} for $b\ge1$, $B\le2^b$, bounded operands
    and $B+B'+\lceil\log_2(B+1)\rceil+3\le n$, the law
    $(\Rightarrow X_0,\dots,X_{B-1}),\ \mathrm{umul}_{b,B}(X,Y)\equiv_n\underline0,\
    (Y_i\Rightarrow)\ (B'\le i<n)\vdash Y\equiv_{B'}\underline0$ is derivable with depth $e+52$
    and size $c\,((n+B+2^b+1)(M+1))^c$. -/)]
theorem umulEqZeroLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (b B : ℕ) (X Y : BitSeq V)
    (B' n M e : ℕ), 1 ≤ b → B ≤ 2 ^ b → B + B' + Nat.clog 2 (B + 1) + 3 ≤ n →
      BitSeq.Bounded X B M e → BitSeq.Bounded Y (n + 2 * b) M e →
      (umulEqZeroLaw b B X Y B' n).Derivable (e + 52)
        (c * ((n + B + 2 ^ b + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hEz⟩ := usumEqZeroLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} b B X Y B' n M e hb hB hn hX
    hY => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+(n+B+2^b)$. Notation:
    $P_j=X_j\cdot2^j\cdot Y$ ($(n+2b,2M_1+1,e+1)$-bounded); the product is $(n,K,e+12)$-bounded
    with $K=12\,(M_1^2(2M_1^2(2M_1+1)+4)+2)\,n^2+2M_1+1$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + (n + B + 2 ^ b) := ⟨_, rfl⟩
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (by omega) hM₁.le)
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hBM : B ≤ M₁ := by omega
    have hX₁ : BitSeq.Bounded X B M₁ e := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y (n + 2 * b) M₁ e := hY.mono_bdd
    have hYn : BitSeq.Bounded Y n M₁ e := hY₁.mono (by omega) le_rfl le_rfl
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (2 * M₁ + 1)) + 4) + 1 + 1) *
        n ^ 2 + (2 * M₁ + 1) := ⟨_, rfl⟩
    have hS : BitSeq.Bounded (usumB b (ppList B X Y)) n K (e + 12) :=
      (umulHigh_bounded_usumB_ppList (ℓ := M₁ * M₁) hX₁ (hY₁.mono (by omega) le_rfl le_rfl)
        (Nat.mul_le_mul hBM (by omega))).mono_bdd
    let H : Set (Sequent V) := {H | H ∈ (umulEqZeroLaw b B X Y B' n).hyps}
    /-- The hypotheses of the law: the product is zero up to $n$, and $Y_i\Rightarrow$ for
    $B'\le i<n$. -/
    have hUz : DerivesEach H (e + 52) _ (BitSeq.zeroSeqs (usumB b (ppList B X Y)) 0 n) :=
      (DerivesEach.zeroSeqs_of_hyps
        (fun S hS' => List.mem_append_left _ (List.mem_append_right _ hS'))
        (fun i _ hi => hS i hi)).mono_depth
    have hYz : DerivesEach H (e + 52) (M₁ + 1) (BitSeq.zeroSeqs Y B' n) :=
      (DerivesEach.zeroSeqs_of_hyps (fun S hS' => List.mem_append_right _ hS')
        (fun i _ hi => hYn i hi)).mono_depth
    /-- Every partial product vanishes from $B+B'$ on: the bit of $P_j$ at $i\ge B+B'$ is
    $X_j\wedge Y_{i-j}$ with $B'\le i-j<n$. -/
    have hPhigh : ∀ j, j < B → DerivesEach H (e + 52) _
        (BitSeq.zeroSeqs (scaleSeq (X j) j Y) (B + B') n) := fun j hj =>
      DerivesEach.zeroSeqs fun i hi hin => umulZeroRight_scale_derives (X j) j Y (hX₁ j hj) hYn
        hin (by omega) (fun _ => hYz.zeroSeqs_bit (i := i - j) (by omega) (by omega))
    have hh : DerivesEach H (e + 52) _ (usumEqZeroLaw b (ppList B X Y) (B + B') n).hyps :=
      hUz.append (umulZero_ppList_flatMap_derivesEach
        (F := fun Z => BitSeq.zeroSeqs Z (B + B') n) hPhigh)
    /-- The summands of a zero sum are zero, at entries of depth $e+1$ and the width $B+B'$
    (depth $e+49$): every partial product is zero up to $n$. -/
    have hall := ((hEz b (ppList B X Y) (B + B') n (2 * M₁ + 1) (e + 1) hb
      (by rw [length_ppList]; exact hB) (by rw [length_ppList]; exact hn)
      (umulZero_bounded_ppList hX₁ hY₁)).of_le (d' := e + 52) (by omega)
      (polyBound_mono (n' := M₁) (by rw [length_ppList]; omega) le_rfl)).apply
        (r := n + M₁ * n) le_rfl
        ((umulEqZero_length_usumEqZeroLaw_hyps b _ _ n).trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by rw [length_ppList]; exact hBM)) _)) hh
    have hPz : ∀ j, j < B → DerivesEach H (e + 52) _
        (BitSeq.zeroSeqs (scaleSeq (X j) j Y) 0 n) := fun j hj =>
      hall.of_subset fun S hS' => List.mem_flatMap.2 ⟨_, mem_ppList.2 ⟨j, hj, rfl⟩, hS'⟩
    /-- For $j<B$ and $k<B'$ the bit $j+k<n$ of $P_j$ is $X_j\wedge Y_k$: it is false, so
    $X_j,Y_k\Rightarrow$. -/
    have hand : ∀ j, j < B → ∀ k, k < B' →
        Derives H (e + 52) _ ([Formula.and [X j, Y k]] ⟹ []) := fun j hj k hk =>
      ((hPz j hj).zeroSeqs_bit (Nat.zero_le (j + k)) (by omega)).zero_congr
        (by rw [scaleSeq_of_le _ _ (Nat.le_add_right j k), Nat.add_sub_cancel_left])
    have hXY : ∀ j, j < B → ∀ k, k < B' → Derives H (e + 52) _ ([X j, Y k] ⟹ []) :=
      fun j hj k hk =>
      (Law.step_of_abstract _ umulEqZeroSplitLaw_valid (k := 3) (by decide) _
        (umulEqZeroSplitLaw_subst (X j) (Y k))
        (umulZero_bit_atoms (hX₁ j hj) (hYn k (by omega))) (by omega)
        (DerivesEach.single (hand j hj k hk))).head
    /-- The $B$ cuts with the hypothesis $\Rightarrow X_0,\dots,X_{B-1}$ give
    $Y_k\Rightarrow$ for $k<B'$. -/
    have hcov : ∀ k, k < B' →
        (([Y k] : List (Formula V)) ⟹ (List.range B).map X).depth ≤ e + 52 ∧
          (([Y k] : List (Formula V)) ⟹ (List.range B).map X).size ≤ M₁ + M₁ * M₁ + 1 :=
      fun k hk =>
      have h := umulEqZero_cover_bdd hX₁ (hYn k (by omega))
      ⟨h.1.trans (by omega), h.2.trans (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hBM) _) _)⟩
    have hcut : ∀ k, k < B' → Derives H (e + 52) _ ([Y k] ⟹ []) := fun k hk =>
      umulEqZero_cut_derives (m := M₁)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
        (fun j hj => hXY j hj k hk) hBM (hcov k hk).1 (hcov k hk).2
    have fin : DerivesEach H (e + 52) _ (BitSeq.zeroSeqs Y 0 B') :=
      DerivesEach.zeroSeqs fun k _ hk => hcut k hk
    subst hK
    exact fin
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
