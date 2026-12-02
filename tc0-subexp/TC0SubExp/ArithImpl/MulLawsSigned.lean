import TC0SubExp.ArithImpl.MulLawsUnsigned

/-!
# The multiplication package: the signed layer (first part)

Theorem module, fourth of five (`MulLawsList` ← `MulLawsUnsigned` ← `MulLawsRing`,
`MulLawsSigned` ← `MulLaws`): the laws of the sign-magnitude product `mulI` that need only the
laws of `TC0SubExp.ArithImpl.MulLawsUnsigned` (not commutativity or associativity), and five of
the eight derivability fields of `MulPackage` for the template `mulTemplate`.

* **Proved here from the statements of `MulLawsUnsigned`** (seven statements, in the general
  form: arbitrary `B`-interfaces of size `≤ M` and depth `≤ e` over any variables, from an
  arbitrary set `hyps` of hypotheses, depth `e + K`; in brackets the depth that the derivation
  uses):

  20. `mulPartsLaw_derivable`, 21. `mulPartsNegLaw_derivable` (`K = 48`; `e + 44`): the parts
      of a product are the products of `|x|` with the parts of `y` (exchanged if `x` is
      negative): the law that connects the sign-magnitude product with the normal forms of
      addition;
  22. `mulI_can_derives` (`K = 18`; `e + 16`): `Can(Mul(x, y))`;
  23. `mulI_pad_derivesEach` (`K = 46`; `e + 44`): `Mul(pad x, pad y) ≐ Mul(x, y)`;
  24. `mulI_one_derivesEach` (`K = 46`; `e + 43`): `Can(x) ⊢ Mul(x, 1) ≐ x`;
  25. `mulI_sq_nonneg_derives` (`K = 22`; `e + 22`): `nn(Mul(x, x))`;
  26. `mulI_eqZero_derivesEach` (`K = 58`; `e + 53`): `Can(y), x ≠ 0, Mul(x, y) ≐ 0 ⊢ y ≐ 0`.

  Intermediate statements: `mulSigned_magSeq_derivesEach` (the magnitude sequence of a
  product is the unsigned product of the magnitudes at every horizon, and the product vanishes
  from `2 B` on), `mulParts_umul_derivesEach`, `mulParts_same_derivesEach`,
  `mulParts_diff_derivesEach` (the parts of a product when the exclusive or of the sign bits
  is false, resp. true).

* **Proved here** from 22–26 (the instances at the formal inputs, of size `B + 1` and depth
  `0`, with `T.mulOf x y = mulI x y`: `mulOf_eq_mulI`): the five laws of the package
  `mulCanLaw_derivable`, `mulPaddingLaw_derivable`, `mulOneLaw_derivable`,
  `sqNonnegLaw_derivable`, `mulEqZeroLaw_derivable` (depth `mulD₀ = 120`, size `c B^c`, resp.
  `c B'^c`), with the identifications `mulCanLaw_concl`, `mulPaddingLaw_concl`,
  `mulOneLaw_concl`, `sqNonnegLaw_concl`, `mulEqZeroLaw_hyps`, and the bound
  `size_depth_nzSeq`.

* **Proved by the fill pipeline** (14 small lemmas, each with `-- HINT:` lines and a
  class tag): `[A]` (a template of the same shape is in this file) `mulSignedBxor_atoms`,
  `mulSignedSignOr_atoms`, `mulSignedSignCongr_atoms`, and the four lengths
  `mulSigned_length_umul{ZeroRight,High,Width,EqZero}Law_hyps`; `[B]` (the template is in
  another file) `mulSigned_bounded_umul`, `mulSigned_size_depth_mulI`,
  `mulSigned_size_depth_const`; `[C]` (structural facts) `mulSigned_block_le`,
  `mulSigned_magSeq_const_one`, `mulSigned_take_magSeq`, `mulSigned_range_map_magSeq`. Their
  statements are evaluated at small parameters.

The signed product is `mulI x y`: magnitude bits `m_i = umul B |x| |y| i` (`i < 2 B`), sign bit
`(x^± ⊕ y^±) ∧ ⋁_i m_i` (`sign_mulI`, `mag_mulI`, `magSeq_mulI`). Every law is one law of the
unsigned product for the magnitudes and propositional reasoning for the sign bits: the schemas
`mulSignedBxorLaw` (the value of `x^± ⊕ y^±` from the values of the sign bits),
`mulSignedPartsSameLaw`, `mulSignedPartsDiffLaw`, `mulSignedSignCongrLaw`,
`mulSignedOneSignLaw`, `mulSignedSqSignLaw`. Four rules of general use are marked
`-- GENERAL:` (`mulSigned_zeroSeqs_split`, `mulSigned_eqSeqs_of_zeroSeqs`,
`mulSigned_orMags_congr_derives`, `mulSigned_canSeq_or_derives`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula ArithVar PTK

/-! ### (ii) Sizes and depths of a product -/

section Bounds

variable {V : Type u} {B : ℕ}

/-- A bound for the size of the bits `i < n` of the unsigned product `umul B X Y`, for
`B, n ≤ m` and operands with bits of size `≤ M`. -/
@[blueprint "aux:arithimpl-muls-bitsize"
  (statement := /-- $\mathrm{mulSignedBitSize}(m,M):=12\,(\ell\,(2\ell(2M+1)+4)+2)\,m^2$ with
    $\ell=m(2m+1)$: a bound for the size of the bits $i<n$ of $\mathrm{umul}_B(X,Y)$ when
    $B,n\le m$ and the bits of $X,Y$ have size $\le M$. -/)]
def mulSignedBitSize (m M : ℕ) : ℕ :=
  12 * (m * (2 * m + 1) * (2 * (m * (2 * m + 1) * (2 * M + 1)) + 4) + 1 + 1) * m ^ 2

@[blueprint "aux:arithimpl-muls-polybdd-bitsize"
  (statement := /-- $\mathrm{mulSignedBitSize}$ is polynomially bounded. -/)]
theorem polyBdd_mulSignedBitSize : PolyBdd mulSignedBitSize := by
  unfold mulSignedBitSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) =>
    `(tactic| with_reducible apply PolyBdd.comp polyBdd_mulSignedBitSize)

/-- A bound for the size of the interface `mulI x y`, for interfaces of width `B ≤ m` and size
`≤ M`. -/
@[blueprint "aux:arithimpl-muls-size"
  (statement := /-- $\mathrm{mulSignedSize}(m,M):=4m\cdot12\,(\ell\,(2\ell(2M+1)+4)+2)\,(2m)^2
    +4M+7$ with $\ell=m(2m+1)$: a bound for the size of $\mathsf{Mul}(x,y)$ for
    $B$-interfaces $x,y$ of size $\le M$, $B\le m$. -/)]
def mulSignedSize (m M : ℕ) : ℕ :=
  4 * m * (12 * (m * (2 * m + 1) * (2 * (m * (2 * m + 1) * (2 * M + 1)) + 4) + 1 + 1) *
    (2 * m) ^ 2) + 4 * M + 7

@[blueprint "aux:arithimpl-muls-polybdd-size"
  (statement := /-- $\mathrm{mulSignedSize}$ is polynomially bounded. -/)]
theorem polyBdd_mulSignedSize : PolyBdd mulSignedSize := by
  unfold mulSignedSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_mulSignedSize)

@[blueprint "aux:arithimpl-muls-le-size"
  (statement := /-- $4M+7\le\mathrm{mulSignedSize}(m,M)$. -/)]
theorem mulSigned_le_size (m M : ℕ) : 4 * M + 7 ≤ mulSignedSize m M := by
  unfold mulSignedSize
  omega

-- HINT: [C] a pure inequality over `ℕ` (no template). The block length satisfies
-- HINT: `two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2` (`SumSem.lean`), so
-- HINT: `2 ^ sumBlock B - 1 ≤ 2 * B + 1 ≤ 2 * m + 1` (linear in the atom `2 ^ sumBlock B`), and
-- HINT: the two factors are multiplied with `Nat.mul_le_mul : a ≤ b → c ≤ d → a * c ≤ b * d`.
@[blueprint "aux:arithimpl-muls-block-le"
  (statement := /-- For $B\le m$ and the block length $b=b(B)$ of $B$ numbers:
    $B\,(2^b-1)\le m\,(2m+1)$ (since $2^b\le2B+2$). -/)]
theorem mulSigned_block_le {B m : ℕ} (hB : B ≤ m) :
    B * (2 ^ sumBlock B - 1) ≤ m * (2 * m + 1) := by
  have h1 : 2 ^ sumBlock B ≤ 2 * B + 2 := two_pow_sumBlock_le B
  have h2 : 2 ^ sumBlock B - 1 ≤ 2 * B + 1 := by omega
  have h3 : B ≤ m := hB
  have h4 : 2 * B + 1 ≤ 2 * m + 1 := by omega
  calc B * (2 ^ sumBlock B - 1) ≤ B * (2 * B + 1) := Nat.mul_le_mul_left B h2
    _ ≤ m * (2 * m + 1) := Nat.mul_le_mul h3 h4

-- HINT: [B] template: `bounded_usumB` in `SumLawsUnsigned.lean`,
-- HINT: `theorem bounded_usumB {Ys : List (BitSeq V)} {b n M e ℓ : ℕ}
-- HINT:     (hY : ∀ Y ∈ Ys, BitSeq.Bounded Y (n + b) M e) (hℓ : Ys.length * (2 ^ b - 1) ≤ ℓ) :
-- HINT:     BitSeq.Bounded (usumB b Ys) n (12 * (ℓ * (2 * (ℓ * M) + 4) + 1 + 1) * n ^ 2) (e + 11)`
-- HINT: (`intro i hi`, the size from `size_usumB_le` enlarged by monotonicity, the depth from
-- HINT: `depth_usumB_le`). Here `umul B X Y = umulB (sumBlock B) B X Y` by definition
-- HINT: (`unfold mulSignedBitSize umul` or `show`), and the two bounds are (`MulSem.lean`)
-- HINT: `size_umulB_le (hX : ∀ j < B, (X j).size ≤ M) (hY : ∀ k < n + b, (Y k).size ≤ M)
-- HINT:   (hi : i < n) : (umulB b B X Y i).size ≤
-- HINT:     12 * (B * (2 ^ b - 1) * (2 * (B * (2 ^ b - 1) * (2 * M + 1)) + 4) + 1 + 1) *
-- HINT:       (i + 1) ^ 2`,
-- HINT: `depth_umulB_le (hX : ∀ j < B, (X j).depth ≤ e) (hY : ∀ k < n + b, (Y k).depth ≤ e)
-- HINT:   (hi : i < n) : (umulB b B X Y i).depth ≤ e + 12`.
-- HINT: What differs from the template: `ℓ` is `m * (2 * m + 1)`, with
-- HINT: `B * (2 ^ sumBlock B - 1) ≤ m * (2 * m + 1)` from `mulSigned_block_le hB` above (used
-- HINT: twice), the inner size is `2 * M + 1`, and `(i + 1) ^ 2 ≤ m ^ 2` from `hi`, `hn`
-- HINT: (`Nat.pow_le_pow_left : m ≤ n → ∀ (i : ℕ), m ^ i ≤ n ^ i`); the factors are combined with
-- HINT: `Nat.mul_le_mul`, `Nat.mul_le_mul_left`, `Nat.mul_le_mul_right`, `Nat.add_le_add_right`.
@[blueprint "aux:arithimpl-muls-bounded-umul"
  (statement := /-- For $B,n\le m$, a bit sequence $X$ whose first $B$ bits and a bit sequence
    $Y$ whose first $n+b(B)$ bits have size $\le M$ and depth $\le e$: the product
    $\mathrm{umul}_B(X,Y)$ is $(n,\mathrm{mulSignedBitSize}(m,M),e+12)$-bounded. -/)]
theorem mulSigned_bounded_umul {X Y : BitSeq V} {B n m M e : ℕ} (hB : B ≤ m) (hn : n ≤ m)
    (hX : BitSeq.Bounded X B M e) (hY : BitSeq.Bounded Y (n + sumBlock B) M e) :
    BitSeq.Bounded (umul B X Y) n (mulSignedBitSize m M) (e + 12) := by
  intro i hi
  have hb1 : 1 ≤ sumBlock B := le_max_left 1 _
  have hblock : B * (2 ^ sumBlock B - 1) ≤ m * (2 * m + 1) := mulSigned_block_le hB
  have hX' : ∀ j < B, (X j).size ≤ M := fun j hj => (hX j (lt_of_lt_of_le hj (le_refl B))).1
  have hY' : ∀ k < n + sumBlock B, (Y k).size ≤ M := fun k hk => (hY k hk).1
  have hXd : ∀ j < B, (X j).depth ≤ e := fun j hj => (hX j (lt_of_lt_of_le hj (le_refl B))).2
  have hYd : ∀ k < n + sumBlock B, (Y k).depth ≤ e := fun k hk => (hY k hk).2
  have hsz := size_umulB_le (b := sumBlock B) (B := B) (X := X) (Y := Y) (M := M) (n := n)
    (i := i) hX' hY' hi
  have hdp := depth_umulB_le (b := sumBlock B) (B := B) (X := X) (Y := Y) (e := e) (n := n)
    (i := i) hXd hYd hi
  constructor
  · change (umulB (sumBlock B) B X Y i).size ≤ mulSignedBitSize m M
    refine le_trans hsz ?_
    unfold mulSignedBitSize
    have h1 : B * (2 ^ sumBlock B - 1) * (2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4) + 1 + 1
        ≤ m * (2 * m + 1) * (2 * (m * (2 * m + 1) * (2 * M + 1)) + 4) + 1 + 1 := by
      have h2 : B * (2 ^ sumBlock B - 1) * (2 * M + 1) ≤ m * (2 * m + 1) * (2 * M + 1) :=
        Nat.mul_le_mul_right _ hblock
      have h3 : 2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4
          ≤ 2 * (m * (2 * m + 1) * (2 * M + 1)) + 4 := by
        have := Nat.mul_le_mul_left 2 h2
        omega
      have h4 := Nat.mul_le_mul hblock h3
      omega
    have h5 : (i + 1) ^ 2 ≤ m ^ 2 := by
      have : i + 1 ≤ m := by omega
      exact Nat.pow_le_pow_left this 2
    have h6 : 12 * (B * (2 ^ sumBlock B - 1) *
        (2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4) + 1 + 1) * (i + 1) ^ 2
        ≤ 12 * (m * (2 * m + 1) * (2 * (m * (2 * m + 1) * (2 * M + 1)) + 4) + 1 + 1) * m ^ 2 := by
      have := Nat.mul_le_mul_left 12 h1
      exact Nat.mul_le_mul this h5
    exact h6
  · change (umulB (sumBlock B) B X Y i).depth ≤ e + 12
    exact hdp

-- HINT: [B] template: `size_depth_normI_of_le` in `AddLawsSigned.lean`,
-- HINT: `theorem size_depth_normI_of_le {P N : BitSeq V} {W m M e : ℕ} (hW : W ≤ m)
-- HINT:     (hP : BitSeq.Bounded P m M e) (hN : BitSeq.Bounded N m M e) :
-- HINT:     (normI P N W).size ≤ 30 * (M + 1) * (m + 1) ^ 3 ∧ (normI P N W).depth ≤ e + 10`
-- HINT: (`refine ⟨?_, ?_⟩`; the size bound of the semantics file enlarged by monotonicity in the
-- HINT: width; the depth bound of the semantics file as it is). Here the two bounds are
-- HINT: (`MulSem.lean`) `depth_mulI_le (hx : x.depth ≤ e) (hy : y.depth ≤ e) :
-- HINT:   (mulI x y).depth ≤ e + 15` and
-- HINT: `size_mulI_le (hxs : x.sign.size ≤ M₀) (hxm : ∀ i : Fin B, (x.mag i).size ≤ M₀)
-- HINT:   (hys : y.sign.size ≤ M₀) (hym : ∀ i : Fin B, (y.mag i).size ≤ M₀) : (mulI x y).size ≤
-- HINT:   4 * B * (12 * (B * (2 ^ sumBlock B - 1) *
-- HINT:     (2 * (B * (2 ^ sumBlock B - 1) * (2 * M₀ + 1)) + 4) + 1 + 1) * (2 * B) ^ 2) +
-- HINT:   4 * M₀ + 7`
-- HINT: with `M₀ := M`; its hypotheses come from
-- HINT: `size_bits_le (x : Interface V B) :
-- HINT:   x.sign.size ≤ x.size ∧ ∀ i : Fin B, (x.mag i).size ≤ x.size`.
-- HINT: What differs from the template: after `unfold mulSignedSize` the bound is enlarged in
-- HINT: `B ≤ m` (three places) and in `B * (2 ^ sumBlock B - 1) ≤ m * (2 * m + 1)`
-- HINT: (`mulSigned_block_le hB` above, twice), with `Nat.mul_le_mul`, `Nat.mul_le_mul_left`,
-- HINT: `Nat.pow_le_pow_left`, `Nat.add_le_add_right` (or `gcongr`).
@[blueprint "aux:arithimpl-muls-size-depth-muli"
  (statement := /-- For $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$ and $B\le m$:
    $|\mathsf{Mul}(x,y)|\le\mathrm{mulSignedSize}(m,M)$ and
    $\mathrm{dp}(\mathsf{Mul}(x,y))\le e+15$. -/)]
theorem mulSigned_size_depth_mulI {x y : Interface V B} {m M e : ℕ} (hB : B ≤ m)
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
    (mulI x y).size ≤ mulSignedSize m M ∧ (mulI x y).depth ≤ e + 15 := by
  refine ⟨?_, ?_⟩
  · have hxs : x.sign.size ≤ M := le_trans (size_bits_le x).1 hx
    have hxm : ∀ i : Fin B, (x.mag i).size ≤ M := fun i =>
      le_trans ((size_bits_le x).2 i) hx
    have hys : y.sign.size ≤ M := le_trans (size_bits_le y).1 hy
    have hym : ∀ i : Fin B, (y.mag i).size ≤ M := fun i =>
      le_trans ((size_bits_le y).2 i) hy
    have h1 := size_mulI_le (B := B) (x := x) (y := y) (M₀ := M) hxs hxm hys hym
    have hbl := mulSigned_block_le hB
    have h2 : B * (2 ^ sumBlock B - 1) * (2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4)
        ≤ m * (2 * m + 1) * (2 * (m * (2 * m + 1) * (2 * M + 1)) + 4) := by
      gcongr
    have h3 : (2 * B) ^ 2 ≤ (2 * m) ^ 2 := by
      gcongr
    have h4 : 4 * B * (12 * (B * (2 ^ sumBlock B - 1) *
        (2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4) + 1 + 1) * (2 * B) ^ 2)
        ≤ 4 * m * (12 * (m * (2 * m + 1) *
        (2 * (m * (2 * m + 1) * (2 * M + 1)) + 4) + 1 + 1) * (2 * m) ^ 2) := by
      gcongr
    unfold mulSignedSize
    omega
  · exact le_trans (depth_mulI_le hxd hyd) (by omega)

-- HINT: [B] template: `size_depth_const_zero` in `AddLaws.lean`,
-- HINT: `theorem size_depth_const_zero (B : ℕ) :
-- HINT:     (Interface.const B 0 : Interface V B).size ≤ B + 1 ∧
-- HINT:     (Interface.const B 0 : Interface V B).depth ≤ 1`
-- HINT: (the size with `Interface.size_eq (x : Interface V B) :
-- HINT:   x.size = x.sign.size + ∑ i : Fin B, (x.mag i).size`, `Finset.sum_const`,
-- HINT: `Finset.card_univ`, `Fintype.card_fin`, `smul_eq_mul`; the depth with
-- HINT: `Interface.depth_le_iff (x : Interface V B) (d : ℕ) :
-- HINT:   x.depth ≤ d ↔ x.sign.depth ≤ d ∧ ∀ i : Fin B, (x.mag i).depth ≤ d`).
-- HINT: What differs from the template: the bits are not rewritten with `const_zero_bits`; by
-- HINT: definition `(Interface.const B c).sign = if c < 0 then Formula.top else Formula.bot` and
-- HINT: `(Interface.const B c).mag i = if c.natAbs.testBit i then Formula.top else Formula.bot`
-- HINT: (two cases for each `if`), and each of `Formula.top = thr 0 []`, `Formula.bot = thr 1 []`
-- HINT: has size `1` and depth `1` (`Formula.size_thr`, `Formula.depth_thr`, the empty list has
-- HINT: size and depth `0`). Counting: `B` bits of size `1` and the sign bit give `B + 1`.
@[blueprint "aux:arithimpl-muls-size-depth-const"
  (statement := /-- The constant interface $\underline c$ of width $B$ has size $\le B+1$ and
    depth $\le1$ (each of its $B+1$ bits is $\top$ or $\bot$). -/)]
theorem mulSigned_size_depth_const (B : ℕ) (c : ℤ) :
    (Interface.const B c : Interface V B).size ≤ B + 1 ∧
      (Interface.const B c : Interface V B).depth ≤ 1 := by
  have htop_size : (Formula.top : Formula V).size = 1 := by
    simp [Formula.top, Formula.size_thr]
  have hbot_size : (Formula.bot : Formula V).size = 1 := by
    simp [Formula.bot, Formula.size_thr]
  have hsign_size : (Interface.const B c : Interface V B).sign.size = 1 := by
    change (if c < 0 then (Formula.top : Formula V) else Formula.bot).size = 1
    split_ifs <;> assumption
  have hmag_size (i : Fin B) :
      ((Interface.const B c : Interface V B).mag i).size = 1 := by
    change (if c.natAbs.testBit (i : ℕ) then (Formula.top : Formula V) else Formula.bot).size = 1
    split_ifs <;> assumption
  have htop_depth : (Formula.top : Formula V).depth ≤ 1 := by
    simp [Formula.top, Formula.depth_thr]
  have hbot_depth : (Formula.bot : Formula V).depth ≤ 1 := by
    simp [Formula.bot, Formula.depth_thr]
  have hsign_depth : (Interface.const B c : Interface V B).sign.depth ≤ 1 := by
    change (if c < 0 then (Formula.top : Formula V) else Formula.bot).depth ≤ 1
    split_ifs <;> assumption
  have hmag_depth (i : Fin B) :
      ((Interface.const B c : Interface V B).mag i).depth ≤ 1 := by
    change (if c.natAbs.testBit (i : ℕ) then (Formula.top : Formula V) else Formula.bot).depth ≤ 1
    split_ifs <;> assumption
  constructor
  · rw [Interface.size_eq, hsign_size]
    simp_rw [hmag_size]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_one]
    omega
  · rw [Interface.depth_le_iff]
    exact ⟨hsign_depth, hmag_depth⟩

@[blueprint "aux:arithimpl-muls-bxor-bdd"
  (statement := /-- For interfaces $x,y$ of size $\le M$ and depth $\le e$: the formula
    $x^\pm\oplus y^\pm$ has size $\le4M+5$ and depth $\le e+3$. -/)]
theorem mulSigned_bxor_bdd {x y : Interface V B} {M e : ℕ} (hx : x.size ≤ M) (hy : y.size ≤ M)
    (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
    (bxor x.sign y.sign).size ≤ 4 * M + 5 ∧ (bxor x.sign y.sign).depth ≤ e + 3 := by
  have hs := size_depth_sign_le hx hxd
  have ht := size_depth_sign_le hy hyd
  rw [size_bxor, depth_bxor]
  omega

@[blueprint "aux:arithimpl-muls-partsbit-atoms"
  (statement := /-- For $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, $B\le m$,
    $u=\mathsf{Mul}(x,y)$ and every $i$: the three formulas $x^\pm\oplus y^\pm$,
    $\bigvee_ju_j$, $|u|_i$ have size $\le\mathrm{mulSignedSize}(m,M)+1$ and depth
    $\le e+16$. -/)]
theorem mulSignedPartsBit_atoms {x y : Interface V B} {m M e : ℕ} (hB : B ≤ m)
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) (i : ℕ) :
    ∀ v, (![bxor x.sign y.sign, Formula.or (mulI x y).mags, magSeq (mulI x y) i] v).size ≤
        mulSignedSize m M + 1 ∧
      (![bxor x.sign y.sign, Formula.or (mulI x y).mags, magSeq (mulI x y) i] v).depth ≤
        e + 16 := by
  have hu := mulSigned_size_depth_mulI hB hx hy hxd hyd
  have hq := mulSigned_bxor_bdd hx hy hxd hyd
  have hle := mulSigned_le_size m M
  exact bdd_vecCons (bdd_mono hq) <|
    bdd_vecCons (bdd_mono (size_depth_or_mags (mulI x y))) <|
    bdd_vecCons (bdd_mono (magSeq_bounded hu.1 hu.2 (i + 1) i (Nat.lt_succ_self i))) bdd_vecEmpty

-- HINT: [A] same shape as `mulSignedPartsBit_atoms` above (one `bdd_vecCons (bdd_mono h) <| …`
-- HINT: per entry of the vector, closed by `bdd_vecEmpty`); here the vector has the two sign
-- HINT: bits, bounded by `size_depth_sign_le (hM : x.size ≤ M) (he : x.depth ≤ e) :
-- HINT:   x.sign.size ≤ M ∧ x.sign.depth ≤ e` for `x` and for `y` (no relaxation is needed).
@[blueprint "aux:arithimpl-muls-bxor-atoms"
  (statement := /-- For interfaces $x,y$ of size $\le M$ and depth $\le e$: the two sign bits
    $x^\pm$, $y^\pm$ have size $\le M$ and depth $\le e$. -/)]
theorem mulSignedBxor_atoms {x y : Interface V B} {M e : ℕ} (hx : x.size ≤ M) (hy : y.size ≤ M)
    (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
    ∀ v, (![x.sign, y.sign] v).size ≤ M ∧ (![x.sign, y.sign] v).depth ≤ e := by
  have hx' := size_depth_sign_le hx hxd
  have hy' := size_depth_sign_le hy hyd
  exact bdd_vecCons (bdd_mono hx') <| bdd_vecCons (bdd_mono hy') bdd_vecEmpty

-- HINT: [A] same shape as `mulSignedPartsBit_atoms` above (one `bdd_vecCons (bdd_mono h) <| …`
-- HINT: per entry, closed by `bdd_vecEmpty`); here the vector has two entries: the sign bit of
-- HINT: `x` (`size_depth_sign_le hx hxd : x.sign.size ≤ M ∧ x.sign.depth ≤ e`, and
-- HINT: `M ≤ mulSignedSize m M` by `mulSigned_le_size m M : 4 * M + 7 ≤ mulSignedSize m M`) and
-- HINT: the disjunction of the magnitude bits of the product, bounded as in the template by
-- HINT: `size_depth_or_mags (x : Interface V B) : (Formula.or x.mags).size ≤ x.size ∧
-- HINT:   (Formula.or x.mags).depth ≤ x.depth + 1` at `mulI x y` and
-- HINT: `mulSigned_size_depth_mulI hB hx hy hxd hyd` (put the facts into the context with `have`
-- HINT: before `exact`: `bdd_mono` proves its side conditions by `omega`).
@[blueprint "aux:arithimpl-muls-signor-atoms"
  (statement := /-- For $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, $B\le m$ and
    $u=\mathsf{Mul}(x,y)$: the two formulas $x^\pm$, $\bigvee_ju_j$ have size
    $\le\mathrm{mulSignedSize}(m,M)$ and depth $\le e+16$. -/)]
theorem mulSignedSignOr_atoms {x y : Interface V B} {m M e : ℕ} (hB : B ≤ m)
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
    ∀ v, (![x.sign, Formula.or (mulI x y).mags] v).size ≤ mulSignedSize m M ∧
      (![x.sign, Formula.or (mulI x y).mags] v).depth ≤ e + 16 := by
  have hu := mulSigned_size_depth_mulI hB hx hy hxd hyd
  have hs := size_depth_sign_le hx hxd
  have hle := mulSigned_le_size m M
  exact bdd_vecCons (bdd_mono hs) <|
    bdd_vecCons (bdd_mono (size_depth_or_mags (mulI x y))) bdd_vecEmpty

-- HINT: [A] same shape as `mulSignedPartsBit_atoms` above (one `bdd_vecCons … <| …` per entry,
-- HINT: closed by `bdd_vecEmpty`); here the vector has three entries: the given formula `q`
-- HINT: (`hq`, as it is) and the disjunctions of the magnitude bits of two interfaces of
-- HINT: arbitrary widths, each bounded by `size_depth_or_mags (x : Interface V B) :
-- HINT:   (Formula.or x.mags).size ≤ x.size ∧ (Formula.or x.mags).depth ≤ x.depth + 1`
-- HINT: (with `hw`, `hwd`, resp. `hw'`, `hwd'` in the context, `bdd_mono` closes the side
-- HINT: conditions by `omega`).
@[blueprint "aux:arithimpl-muls-signcongr-atoms"
  (statement := /-- For a formula $q$ of size $\le S$ and depth $\le e+1$ and interfaces
    $w,w'$ of size $\le S$ and depth $\le e$: the three formulas $q$, $\bigvee_jw_j$,
    $\bigvee_jw'_j$ have size $\le S$ and depth $\le e+1$. -/)]
theorem mulSignedSignCongr_atoms {W W' : ℕ} {q : Formula V} {w : Interface V W}
    {w' : Interface V W'} {S e : ℕ} (hq : q.size ≤ S ∧ q.depth ≤ e + 1) (hw : w.size ≤ S)
    (hw' : w'.size ≤ S) (hwd : w.depth ≤ e) (hwd' : w'.depth ≤ e) :
    ∀ v, (![q, Formula.or w.mags, Formula.or w'.mags] v).size ≤ S ∧
      (![q, Formula.or w.mags, Formula.or w'.mags] v).depth ≤ e + 1 := by
  intro v
  have h1 := size_depth_or_mags w
  have h2 := size_depth_or_mags w'
  have hw1 : (Formula.or w.mags).size ≤ S ∧ (Formula.or w.mags).depth ≤ e + 1 := by
    refine ⟨le_trans h1.1 hw, ?_⟩
    omega
  have hw2 : (Formula.or w'.mags).size ≤ S ∧ (Formula.or w'.mags).depth ≤ e + 1 := by
    refine ⟨le_trans h2.1 hw', ?_⟩
    omega
  exact (bdd_vecCons hq <| bdd_vecCons hw1 <| bdd_vecCons hw2 bdd_vecEmpty) v

end Bounds

/-! ### (ii) The numbers of hypotheses of the unsigned laws that are used -/

section Lengths

variable {V : Type u}

@[blueprint "aux:arithimpl-muls-length-umulcongr"
  (statement := /-- The congruence law of the unsigned product for $B$ partial products at
    horizon $n$ has at most $2(B+n)$ hypotheses. -/)]
theorem mulSigned_length_umulCongrLaw_hyps (b B : ℕ) (X X' Y Y' : BitSeq V) (n : ℕ) :
    (umulCongrLaw b B X X' Y Y' n).hyps.length ≤ 2 * (B + n) := by
  simp only [umulCongrLaw, List.length_append, BitSeq.length_eqSeqs]
  omega

-- HINT: [A] same shape as `mulSigned_length_umulCongrLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`); here the hypotheses
-- HINT: are `BitSeq.zeroSeqs Y 0 n`, and
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-muls-length-umulzeroright"
  (statement := /-- The law ``zero on the right'' of the unsigned product at horizon $n$ has
    at most $n$ hypotheses. -/)]
theorem mulSigned_length_umulZeroRightLaw_hyps (b B : ℕ) (X Y : BitSeq V) (n : ℕ) :
    (umulZeroRightLaw b B X Y n).hyps.length ≤ n := by
  simp only [umulZeroRightLaw, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `mulSigned_length_umulCongrLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`); here the hypotheses
-- HINT: are `BitSeq.zeroSeqs Y B' n`, and
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-muls-length-umulhigh"
  (statement := /-- The law of the exact width of the unsigned product at horizon $n$ has at
    most $n$ hypotheses. -/)]
theorem mulSigned_length_umulHighLaw_hyps (b B : ℕ) (X Y : BitSeq V) (B' n : ℕ) :
    (umulHighLaw b B X Y B' n).hyps.length ≤ n := by
  simp only [umulHighLaw, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `mulSigned_length_umulCongrLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`); here the hypotheses
-- HINT: are `BitSeq.zeroSeqs X B B'`, and
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-muls-length-umulwidth"
  (statement := /-- The law ``partial products of false bits can be dropped'' for $B\le B'$
    partial products has at most $B'$ hypotheses. -/)]
theorem mulSigned_length_umulWidthLaw_hyps (b b' B B' : ℕ) (X Y : BitSeq V) (n : ℕ) :
    (umulWidthLaw b b' B B' X Y n).hyps.length ≤ B' := by
  simp only [umulWidthLaw, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `mulSigned_length_umulCongrLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`); here the hypotheses
-- HINT: are `[[] ⟹ (List.range B).map X] ++ BitSeq.zeroSeqs (umulB b B X Y) 0 n ++
-- HINT: BitSeq.zeroSeqs Y B' n`: add `List.length_cons`, `List.length_nil` to the `simp only` set;
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
-- HINT: Counting: `1 + (n - 0) + (n - B') ≤ 2 * n + 1`.
@[blueprint "aux:arithimpl-muls-length-umuleqzero"
  (statement := /-- The law ``no zero divisors'' of the unsigned product at horizon $n$ has
    at most $2n+1$ hypotheses. -/)]
theorem mulSigned_length_umulEqZeroLaw_hyps (b B : ℕ) (X Y : BitSeq V) (B' n : ℕ) :
    (umulEqZeroLaw b B X Y B' n).hyps.length ≤ 2 * n + 1 := by
  simp only [umulEqZeroLaw, List.length_append, List.length_cons, List.length_nil,
    BitSeq.length_zeroSeqs]
  omega

end Lengths

/-! ### Structural facts about magnitude sequences -/

section Structural

variable {V : Type u} {B : ℕ}

-- HINT: [C] the unfolding of definitions at an index (no template): an equality of functions,
-- HINT: position by position, with the two cases `i < B` and `B ≤ i`.
-- HINT: `magSeq_const (B : ℕ) (c : ℤ) : magSeq (Interface.const B c : Interface V B) =
-- HINT:   BitSeq.take B (BitSeq.ofNat c.natAbs)` (`MulSem.lean`) rewrites the left side, with
-- HINT: `Int.natAbs_one : Int.natAbs 1 = 1`; by definition
-- HINT: `BitSeq.take b X = fun i => if i < b then X i else Formula.bot`. For `i < B` both sides
-- HINT: are the same formula; for `B ≤ i` the left side is `Formula.bot` and so is the right
-- HINT: side, by `ofNat_eq_bot {c W i : ℕ} (h : c < 2 ^ W) (hi : W ≤ i) :
-- HINT:   (BitSeq.ofNat c : BitSeq V) i = Formula.bot` (`SumLawsUnsigned.lean`) with `W := 1`
-- HINT: (`1 < 2 ^ 1`, and `1 ≤ B ≤ i`).
@[blueprint "aux:arithimpl-muls-magseq-const-one"
  (statement := /-- For $B\ge1$ the magnitude sequence of the constant interface
    $\underline1$ of width $B$ is the constant bit sequence $\underline1=(\top,\bot,\bot,\dots)$
    (the truncation to $B\ge1$ bits changes nothing). -/)]
theorem mulSigned_magSeq_const_one (hB : 1 ≤ B) :
    magSeq (Interface.const B 1 : Interface V B) = BitSeq.ofNat 1 := by
  funext i
  rw [magSeq_const, Int.natAbs_one]
  by_cases hi : i < B
  · simp only [BitSeq.take, hi, ite_true]
  · simp only [BitSeq.take, hi, ite_false]
    exact (ofNat_eq_bot (c := 1) (W := 1) (i := i) (by norm_num) (by omega)).symm

-- HINT: [C] the unfolding of definitions at an index (no template): an equality of functions,
-- HINT: position by position, with the two cases `i < B` and `B ≤ i`. By definition
-- HINT: `BitSeq.take b X = fun i => if i < b then X i else Formula.bot`: in the first case the
-- HINT: `if` is the bit of `magSeq x`; in the second case it is `Formula.bot`, and so is the
-- HINT: right side: `magSeq_of_le (x : Interface V B) {i : ℕ} (h : B ≤ i) :
-- HINT:   magSeq x i = Formula.bot` (`AddSem.lean`).
@[blueprint "aux:arithimpl-muls-take-magseq"
  (statement := /-- The truncation to $B$ bits of the magnitude sequence of a $B$-interface is
    the magnitude sequence itself (it is $\bot$ from $B$ on). -/)]
theorem mulSigned_take_magSeq (x : Interface V B) : BitSeq.take B (magSeq x) = magSeq x := by
  funext i
  by_cases hi : i < B
  · simp only [BitSeq.take, hi, ite_true]
  · rw [BitSeq.take, ite_eq_right hi, magSeq_of_le x (Nat.le_of_not_lt hi)]

-- HINT: [C] an equality of lists (no template). By definition `x.mags = List.ofFn x.mag`
-- HINT: (`Interface.mags`), and below the width
-- HINT: `magSeq_of_lt (x : Interface V B) {i : ℕ} (h : i < B) : magSeq x i = x.mag ⟨i, h⟩`
-- HINT: (`AddSem.lean`). Entry by entry: `List.ext_getElem : l₁.length = l₂.length →
-- HINT:   (∀ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), l₁[i] = l₂[i]) → l₁ = l₂`;
-- HINT: both lengths are `B` (`List.length_map : (List.map f as).length = as.length`,
-- HINT: `List.length_range : (List.range n).length = n`,
-- HINT: `List.length_ofFn : (List.ofFn f).length = n`), and the entries are
-- HINT: `List.getElem_map : (List.map f l)[i] = f l[i]`,
-- HINT: `List.getElem_range : (List.range n)[j] = j`,
-- HINT: `List.getElem_ofFn : (List.ofFn f)[i] = f ⟨i, _⟩`.
@[blueprint "aux:arithimpl-muls-range-map-magseq"
  (statement := /-- The list $(|x|_0,\dots,|x|_{B-1})$ of the first $B$ bits of the magnitude
    sequence of a $B$-interface $x$ is the list of its magnitude bits. -/)]
theorem mulSigned_range_map_magSeq (x : Interface V B) :
    (List.range B).map (magSeq x) = x.mags := by
  apply List.ext_getElem
  · simp [Interface.mags]
  · intro i h₁ h₂
    have h₁' : i < B := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range]
    rw [magSeq_of_lt x h₁']
    simp [Interface.mags]

@[blueprint "aux:arithimpl-muls-const-one-sign"
  (statement := /-- The sign bit of the constant interface $\underline1$ is the formula
    $\bot$. -/)]
theorem mulSigned_const_one_sign (B : ℕ) :
    (Interface.const B 1 : Interface V B).sign = Formula.bot := by
  simp [Interface.const]

end Structural

/-! ### General rules (candidates for `LawCalc`) -/

section General

variable {V : Type u} {hyps : Set (Sequent V)}

-- GENERAL:
@[blueprint "aux:arithimpl-muls-zeroseqs-split"
  (statement := /-- \emph{False bits in two ranges.} From $(X_i\Rightarrow)_{a\le i<W}$ (size
    $s_1$) and $(X_i\Rightarrow)_{W\le i<b}$ (size $s_2$): $(X_i\Rightarrow)_{a\le i<b}$ with
    size $s_1+s_2$. -/)]
theorem mulSigned_zeroSeqs_split {d s₁ s₂ a W b : ℕ} {X : BitSeq V}
    (h₁ : DerivesEach hyps d s₁ (BitSeq.zeroSeqs X a W))
    (h₂ : DerivesEach hyps d s₂ (BitSeq.zeroSeqs X W b)) :
    DerivesEach hyps d (s₁ + s₂) (BitSeq.zeroSeqs X a b) :=
  DerivesEach.zeroSeqs fun i ha hb => by
    by_cases h : i < W
    · exact (h₁.zeroSeqs_bit ha h).mono_bounds le_rfl (Nat.le_add_right _ _)
    · exact (h₂.zeroSeqs_bit (not_lt.1 h) hb).mono_bounds le_rfl (Nat.le_add_left _ _)

-- GENERAL:
@[blueprint "aux:arithimpl-muls-eqseqs-of-zeroseqs"
  (statement := /-- \emph{Two zero sequences are equivalent.} From $X\equiv_n\underline0$ (size
    $s_1$) and $Y\equiv_n\underline0$ (size $s_2$), for $(n,M,d)$-bounded $X,Y$:
    $X\equiv_nY$ with size $s_1+s_2+2(2M+1)$ (weakening). -/)]
theorem mulSigned_eqSeqs_of_zeroSeqs {d s₁ s₂ n M : ℕ} {X Y : BitSeq V}
    (hX : DerivesEach hyps d s₁ (BitSeq.zeroSeqs X 0 n))
    (hY : DerivesEach hyps d s₂ (BitSeq.zeroSeqs Y 0 n)) (bX : BitSeq.Bounded X n M d)
    (bY : BitSeq.Bounded Y n M d) :
    DerivesEach hyps d ((s₁ + (2 * M + 1)) + (s₂ + (2 * M + 1))) (BitSeq.eqSeqs X Y n) :=
  DerivesEach.eqSeqs fun i hi => DerivesEach.iffSeqs_of_false
    (hX.zeroSeqs_bit (Nat.zero_le i) hi) (hY.zeroSeqs_bit (Nat.zero_le i) hi) (bX i hi) (bY i hi)

-- GENERAL:
@[blueprint "aux:arithimpl-muls-ormags-congr"
  (statement := /-- \emph{Congruence of the disjunction of the magnitude bits.} For a
    $W$-interface $w$ and an interface $w'$ of size $\le M$ and depth $\le e$, $d\ge e+1$ and
    $n\ge W$: from $|w|\equiv_n|w'|$ (size $s$), the sequent
    $\bigvee_jw_j\Rightarrow\bigvee_jw'_j$ is derivable with depth $d$ and size
    $M\cdot4\,(s+6M+4)+2M+2$ (disjunction left over the bits of $w$; each bit of $w$ implies
    the bit of $w'$ at the same position, which implies the disjunction or is $\bot$). -/)]
theorem mulSigned_orMags_congr_derives {W W' : ℕ} {w : Interface V W} {w' : Interface V W'}
    {M e d s n : ℕ} (hw : w.size ≤ M) (hw' : w'.size ≤ M) (hwd : w.depth ≤ e)
    (hwd' : w'.depth ≤ e) (hd : e + 1 ≤ d) (hn : W ≤ n)
    (h : DerivesEach hyps d s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)) :
    Derives hyps d (M * (4 * (s + (6 * M + 4))) + (2 * M + 2))
      ([Formula.or w.mags] ⟹ [Formula.or w'.mags]) := by
  have h1 := Cert.size_eq_sign_add_mags w
  have hpos := Formula.size_pos w.sign
  have ho := size_depth_or_mags w
  have ho' := size_depth_or_mags w'
  refine Derives.orL_uniform (Γ := []) (Δ := [Formula.or w'.mags]) (m := M) (N := 2 * M + 2)
    (fun A hA => ?_) ((Formula.length_le_sizeList w.mags).trans (by omega)) (by seq_arith)
    (by seq_arith)
  /-- A bit $w_i$ ($i<W$) implies $|w'|_i$ (given), and $|w'|_i\Rightarrow\bigvee_jw'_j$. -/
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
  have hb := (h.eqSeqs_bit (i := i) (lt_of_lt_of_le i.isLt hn)).iff_mp
  rw [magSeq_of_lt w i.isLt] at hb
  exact hb.cut_append_le (Γ₁ := [_]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [_])
    (magSeq_or_derives hw' hwd' i).mono_depth

-- GENERAL:
@[blueprint "aux:arithimpl-muls-canseq-or"
  (statement := /-- \emph{Canonicality with a disjunction.} For an interface $x$ of size
    $\le M$ and depth $\le e$ and $d\ge e+1$: from $\mathrm{Can}(x)$ (size $s$), the sequent
    $x^\pm\Rightarrow\bigvee_jx_j$ is derivable with depth $d$ and size $s+2M+1$ (disjunction
    right). -/)]
theorem mulSigned_canSeq_or_derives {B : ℕ} {x : Interface V B} {M e d s : ℕ} (hx : x.size ≤ M)
    (hxd : x.depth ≤ e) (hd : e + 1 ≤ d) (h : Derives hyps d s x.canSeq) :
    Derives hyps d (s + (2 * M + 1)) ([x.sign] ⟹ [Formula.or x.mags]) := by
  have h1 := Cert.size_eq_sign_add_mags x
  have h2 := Cert.depth_eq_max_sign_mags x
  have hpos := Formula.size_pos x.sign
  exact Derives.rule₁_le (.orR x.mags [x.sign] []) (by simp [Rule.premises, Interface.canSeq])
    rfl h (by seq_arith) (by seq_arith)

end General

/-! ### (i), (iii) The propositional schemas of the signed layer -/

section Schemas

variable {V : Type u}

/-- The hypothesis on a sign bit `A`: `⟹ A` (the sign bit is true) or `A ⟹` (it is false). -/
@[blueprint "aux:arithimpl-muls-signseq"
  (statement := /-- For a truth value $a$ and a formula $A$, the sequent $\Rightarrow A$ if
    $a$ is true and $A\Rightarrow$ if $a$ is false: ``the formula $A$ has the value $a$''. -/)]
def mulSignedSeq : Bool → Formula V → Sequent V
  | true, A => [] ⟹ [A]
  | false, A => [A] ⟹ []

/-- The value of the exclusive or of two sign bits with known values. -/
@[blueprint "aux:arithimpl-muls-bxorlaw"
  (statement := /-- The law ``$s$ has the value $a$, $t$ has the value $b$ $\vdash$
    $s\oplus t$ has the value $a\oplus b$'' over two formulas, for the four pairs of truth
    values $(a,b)$. -/)]
def mulSignedBxorLaw (a b : Bool) (s t : Formula V) : Law V where
  hyps := [mulSignedSeq a s, mulSignedSeq b t]
  concl := [mulSignedSeq (xor a b) (bxor s t)]

@[blueprint "aux:arithimpl-muls-bxorlaw-valid"
  (statement := /-- The law of the exclusive or of two sign bits is valid over two atoms, for
    each of the four pairs of truth values. -/)]
theorem mulSignedBxorLaw_valid (a b : Bool) :
    (mulSignedBxorLaw a b (var 0) (var 1) : Law (Fin 2)).Valid := by
  cases a <;> cases b <;> exact Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-muls-bxorlaw-subst"
  (statement := /-- The law of the exclusive or of two sign bits at $s,t$ is the instance of
    the abstract law. -/)]
theorem mulSignedBxorLaw_subst (a b : Bool) (s t : Formula V) :
    (mulSignedBxorLaw a b (var 0) (var 1) : Law (Fin 2)).subst ![s, t] =
      mulSignedBxorLaw a b s t := by
  cases a <;> cases b <;> rfl

/-- The parts of a product whose factors have equal sign bits: with `q` the exclusive or of the
sign bits (false), `o` the disjunction of the magnitude bits and `m` a magnitude bit, the bit
of the positive part is `m` and the bit of the negative part is false. -/
@[blueprint "aux:arithimpl-muls-partssamelaw"
  (statement := /-- The law $(q\Rightarrow)\vdash\neg(q\wedge o)\wedge m\Leftrightarrow m,\
    ((q\wedge o)\wedge m\Rightarrow)$ over three formulas: if the sign bits of the factors
    agree, the product is nonnegative. -/)]
def mulSignedPartsSameLaw (q o m : Formula V) : Law V where
  hyps := [[q] ⟹ []]
  concl := Formula.iffSeqs (Formula.and [neg (Formula.and [q, o]), m]) m ++
    [[Formula.and [Formula.and [q, o], m]] ⟹ []]

/-- The parts of a product whose factors have different sign bits: with `q` the exclusive or of
the sign bits (true), `o` the disjunction of the magnitude bits and `m` a magnitude bit
(`m ⟹ o`), the bit of the negative part is `m` and the bit of the positive part is false. -/
@[blueprint "aux:arithimpl-muls-partsdifflaw"
  (statement := /-- The law $(\Rightarrow q),\ (m\Rightarrow o)\vdash
    (q\wedge o)\wedge m\Leftrightarrow m,\ (\neg(q\wedge o)\wedge m\Rightarrow)$ over three
    formulas: if the sign bits of the factors differ, the product is nonpositive. -/)]
def mulSignedPartsDiffLaw (q o m : Formula V) : Law V where
  hyps := [[] ⟹ [q], [m] ⟹ [o]]
  concl := Formula.iffSeqs (Formula.and [Formula.and [q, o], m]) m ++
    [[Formula.and [neg (Formula.and [q, o]), m]] ⟹ []]

/-- Congruence of the sign bit of a product in the disjunction of the magnitude bits. -/
@[blueprint "aux:arithimpl-muls-signcongrlaw"
  (statement := /-- The law $o\Leftrightarrow o'\vdash q\wedge o\Leftrightarrow q\wedge o'$
    over three formulas. -/)]
def mulSignedSignCongrLaw (q o o' : Formula V) : Law V where
  hyps := Formula.iffSeqs o o'
  concl := Formula.iffSeqs (Formula.and [q, o]) (Formula.and [q, o'])

/-- The sign bit of a product with the constant one (whose sign bit is the formula `⊥`). -/
@[blueprint "aux:arithimpl-muls-onesignlaw"
  (statement := /-- The law $(s\Rightarrow o)\vdash(s\oplus\bot)\wedge o\Leftrightarrow s$ over
    two formulas. -/)]
def mulSignedOneSignLaw (s o : Formula V) : Law V where
  hyps := [[s] ⟹ [o]]
  concl := Formula.iffSeqs (Formula.and [bxor s Formula.bot, o]) s

/-- The sign bit of a square is false. -/
@[blueprint "aux:arithimpl-muls-sqsignlaw"
  (statement := /-- The law $\vdash((s\oplus s)\wedge o\Rightarrow)$ over two formulas. -/)]
def mulSignedSqSignLaw (s o : Formula V) : Law V where
  hyps := []
  concl := [[Formula.and [bxor s s, o]] ⟹ []]

@[blueprint "aux:arithimpl-muls-partssamelaw-valid"
  (statement := /-- The law of the parts of a product with equal sign bits is valid over three
    atoms. -/)]
theorem mulSignedPartsSameLaw_valid :
    (mulSignedPartsSameLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-muls-partsdifflaw-valid"
  (statement := /-- The law of the parts of a product with different sign bits is valid over
    three atoms. -/)]
theorem mulSignedPartsDiffLaw_valid :
    (mulSignedPartsDiffLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-muls-signcongrlaw-valid"
  (statement := /-- The congruence law of the sign bit of a product is valid over three
    atoms. -/)]
theorem mulSignedSignCongrLaw_valid :
    (mulSignedSignCongrLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-muls-onesignlaw-valid"
  (statement := /-- The law of the sign bit of a product with one is valid over two atoms. -/)]
theorem mulSignedOneSignLaw_valid : (mulSignedOneSignLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-muls-sqsignlaw-valid"
  (statement := /-- The law of the sign bit of a square is valid over two atoms. -/)]
theorem mulSignedSqSignLaw_valid : (mulSignedSqSignLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-muls-partssamelaw-subst"
  (statement := /-- The law of the parts of a product with equal sign bits at $q,o,m$ is the
    instance of the abstract law. -/)]
theorem mulSignedPartsSameLaw_subst (q o m : Formula V) :
    (mulSignedPartsSameLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![q, o, m] =
      mulSignedPartsSameLaw q o m := rfl

@[blueprint "aux:arithimpl-muls-partsdifflaw-subst"
  (statement := /-- The law of the parts of a product with different sign bits at $q,o,m$ is
    the instance of the abstract law. -/)]
theorem mulSignedPartsDiffLaw_subst (q o m : Formula V) :
    (mulSignedPartsDiffLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![q, o, m] =
      mulSignedPartsDiffLaw q o m := rfl

@[blueprint "aux:arithimpl-muls-signcongrlaw-subst"
  (statement := /-- The congruence law of the sign bit of a product at $q,o,o'$ is the
    instance of the abstract law. -/)]
theorem mulSignedSignCongrLaw_subst (q o o' : Formula V) :
    (mulSignedSignCongrLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![q, o, o'] =
      mulSignedSignCongrLaw q o o' := rfl

@[blueprint "aux:arithimpl-muls-onesignlaw-subst"
  (statement := /-- The law of the sign bit of a product with one at $s,o$ is the instance of
    the abstract law. -/)]
theorem mulSignedOneSignLaw_subst (s o : Formula V) :
    (mulSignedOneSignLaw (var 0) (var 1) : Law (Fin 2)).subst ![s, o] =
      mulSignedOneSignLaw s o := rfl

@[blueprint "aux:arithimpl-muls-sqsignlaw-subst"
  (statement := /-- The law of the sign bit of a square at $s,o$ is the instance of the
    abstract law. -/)]
theorem mulSignedSqSignLaw_subst (s o : Formula V) :
    (mulSignedSqSignLaw (var 0) (var 1) : Law (Fin 2)).subst ![s, o] =
      mulSignedSqSignLaw s o := rfl

end Schemas

/-! ### The parts of a product -/

-- PROOF. `u := mulI x y`, `P := umul B |x| |y|`, `N := Formula.or u.mags`, `q := bxor x.sign
-- y.sign`, so `u.sign = and [q, N]`, `posPart u i = and [neg u.sign, magSeq u i]`,
-- `negPart u i = and [u.sign, magSeq u i]`.
-- * `mulSigned_magSeq_derivesEach`: `magSeq u ≡ₙ P` for every horizon `n` (below `2 B` the same
--   formulas; above, `magSeq u i` is `⊥` and `P i` is false by `umulHighLaw_derivable`).
-- * `mulParts_umul_derivesEach`: from `Y₁ ≡ₙ |y|`, `Y₂ ≡ₙ 0`: `umul B |x| Y₁ ≡ₙ P`
--   (`umulCongrLaw_derivable`) and `umul B |x| Y₂ ≡ₙ 0` (`umulZeroRightLaw_derivable`).
-- * `mulParts_same_derivesEach` (from `q ⟹`: bit by bit `posPart u i ⟺ magSeq u i`,
--   `negPart u i ⟹`, the schema `mulSignedPartsSameLaw`) and `mulParts_diff_derivesEach` (from
--   `⟹ q` and `magSeq u i ⟹ N`: `negPart u i ⟺ magSeq u i`, `posPart u i ⟹`, the schema
--   `mulSignedPartsDiffLaw`): the part of `u` that carries the magnitude is `≡ₙ umul B |x| Y₁`,
--   the other part is `≡ₙ umul B |x| Y₂` (two zero sequences).
-- * The two laws: a case distinction on `y.sign` (`DerivesEach.by_cases_hyp_le`); in each of
--   the four cases the value of `q` is an instance of `mulSignedBxorLaw`, and `(Y₁, Y₂)` are the
--   parts of `y` in the order given by `partsNonneg_derivesEach` or `partsNeg_derivesEach`.
-- Depth: the congruence and the zero law at operands of depth `e + 2` (`e + 44`); the schemas
-- have depth `≤ 3` and atoms of depth `≤ e + 16`.

@[blueprint "aux:arithimpl-muls-magseq-muli"
  (statement := /-- \emph{The magnitude sequence of a product is the unsigned product of the
    magnitudes, at every horizon.} There is $c$ such that for $B$-interfaces $x,y$ of size
    $\le M$ and depth $\le e$, every $n$ and every $\mathcal H$: the sequents of
    $|\mathsf{Mul}(x,y)|\equiv_n\mathrm{umul}_B(|x|,|y|)$ and the sequents
    $\mathrm{umul}_B(|x|,|y|)_i\Rightarrow$, $2B\le i<n$, are derivable from $\mathcal H$ with
    depth $e+41$ and size $c\,((n+B+1)(M+1))^c$. -/)]
theorem mulSigned_magSeq_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (n M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
    DerivesEach hyps (e + 41) (c * ((n + B + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs (magSeq (mulI x y)) (umul B (magSeq x) (magSeq y)) n ++
        BitSeq.zeroSeqs (umul B (magSeq x) (magSeq y)) (2 * B) n) := by
  obtain ⟨c₁, h₁⟩ := umulHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y n M e hx hy hxd hyd =>
    ?main⟩
  case main =>
    /-- All sizes are expressed in $m=n+B$ and $M$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
    rw [← hm]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M)
    have hb1 := one_le_sumBlock B
    have hb2 := le_two_pow_sumBlock B
    have hb3 := two_pow_sumBlock_le B
    have bP := mulSigned_bounded_umul (m := m) (n := n) (by omega) (by omega)
      (magSeq_bounded hx hxd B) (magSeq_bounded hy hyd (n + sumBlock B))
    /-- The bits of $|y|$ from $B$ on are the formula $\bot$; so the product vanishes from
    $2B$ on (the exact width). -/
    have hzy : DerivesEach hyps (e + 41) 2 (BitSeq.zeroSeqs (magSeq y) B n) :=
      DerivesEach.zeroSeqs fun i hi _ => by
        rw [magSeq_of_le y hi]
        exact Derives.bot_nil.mono_depth
    have high : DerivesEach hyps (e + 41) _
        (BitSeq.zeroSeqs (umul B (magSeq x) (magSeq y)) (2 * B) n) :=
      (((h₁ (sumBlock B) B (magSeq x) (magSeq y) B n (M + 1) (e + 1) hb1 hb2
        (magSeq_bounded hx hxd B) (magSeq_bounded hy hyd _)).of_le le_rfl
          (polyBound_mono (n' := 3 * m + 2) (by omega) le_rfl)).apply (r := m) (by omega)
            ((mulSigned_length_umulHighLaw_hyps _ _ _ _ _ _).trans (by omega))
            hzy).zeroSeqs_mono (by omega) le_rfl
    /-- Below $2B$ the two sequences have the same formulas; from $2B$ on the bit of the
    magnitude sequence is $\bot$ and the bit of the product is false. -/
    have eq : DerivesEach hyps (e + 41) _
        (BitSeq.eqSeqs (magSeq (mulI x y)) (umul B (magSeq x) (magSeq y)) n) :=
      DerivesEach.eqSeqs_split (W := 2 * B)
        (fun i hi hiW => by
          rw [magSeq_of_lt (mulI x y) hiW]
          exact (DerivesEach.iffSeqs_refl_le (bP i hi)).mono_depth)
        (fun i hi hWi => by
          rw [magSeq_of_le (mulI x y) hWi]
          exact DerivesEach.iffSeqs_of_false (M := mulSignedBitSize m (M + 1) + 1)
            Derives.bot_nil.mono_depth (high.zeroSeqs_bit hWi hi) ⟨by simp, by simp⟩
            (bdd_mono (bP i hi)))
    have fin := eq.append high
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-muls-parts-umul"
  (statement := /-- \emph{Products with the parts of the second factor.} There is $c$ such
    that for $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, bit sequences $Y_1,Y_2$
    that are $(n+2b(B),2M+2,e+2)$-bounded and every $\mathcal H$ from which
    $Y_1\equiv_n|y|$ and $Y_2\equiv_n\underline0$ are derivable with depth $e+44$ and size
    $t$: $\mathrm{umul}_B(|x|,Y_1)\equiv_n\mathrm{umul}_B(|x|,|y|)$ and
    $\mathrm{umul}_B(|x|,Y_2)\equiv_n\underline0$ are derivable from $\mathcal H$ with depth
    $e+44$ and size $c\,((n+B+1)(M+t+1))^c$ (congruence, and zero on the right). -/)]
theorem mulParts_umul_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t : ℕ), x.size ≤ M → y.size ≤ M →
    x.depth ≤ e → y.depth ≤ e → BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
    BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
    DerivesEach hyps (e + 44) t (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
    DerivesEach hyps (e + 44) (c * ((n + B + 1) * (M + t + 1)) ^ c)
      (BitSeq.eqSeqs (umul B (magSeq x) Y₁) (umul B (magSeq x) (magSeq y)) n ++
        BitSeq.zeroSeqs (umul B (magSeq x) Y₂) 0 n) := by
  obtain ⟨c₁, h₁⟩ := umulCongrLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := umulZeroRightLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y Y₁ Y₂ n M e t hx hy hxd
    hyd hY₁ hY₂ hY => ?main⟩
  case main =>
    /-- All sizes are expressed in $m=n+B$ and $M_1=M+t$; the operands $|x|,|y|,Y_1,Y_2$ are
    bounded with size $2M_1+2$ and depth $e+2$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hm, ← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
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
    have rx := (DerivesEach.eqSeqs_refl (hyps := hyps) bx).mono_depth (d' := e + 44)
    have congr : DerivesEach hyps (e + 44) _
        (BitSeq.eqSeqs (umul B (magSeq x) Y₁) (umul B (magSeq x) (magSeq y)) n) :=
      ((h₁ (sumBlock B) B (magSeq x) (magSeq x) Y₁ (magSeq y) n (2 * M₁ + 2) (e + 2) hb1 hb2 bx
        bx bY₁ by').of_le le_rfl (polyBound_mono (n' := 3 * m + 2) (by omega) le_rfl)).apply
          (r := 2 * m) (by omega)
          ((mulSigned_length_umulCongrLaw_hyps _ _ _ _ _ _ _).trans (by omega))
          (rx.append hY'.left)
    /-- Zero on the right. -/
    have zero : DerivesEach hyps (e + 44) _ (BitSeq.zeroSeqs (umul B (magSeq x) Y₂) 0 n) :=
      ((h₂ (sumBlock B) B (magSeq x) Y₂ n (2 * M₁ + 2) (e + 2) hb1 hb2 bx bY₂).of_le le_rfl
        (polyBound_mono (n' := 3 * m + 2) (by omega) le_rfl)).apply (r := m) (by omega)
          ((mulSigned_length_umulZeroRightLaw_hyps _ _ _ _ _).trans (by omega)) hY'.right
    have fin := congr.append zero
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-muls-parts-same"
  (statement := /-- \emph{The parts of a product, equal sign bits.} There is $c$ such that for
    $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, $u=\mathsf{Mul}(x,y)$, bit
    sequences $Y_1,Y_2$ that are $(n+2b(B),2M+2,e+2)$-bounded and every $\mathcal H$ from which
    $(x^\pm\oplus y^\pm\Rightarrow)$ (size $t_1$) and $Y_1\equiv_n|y|$,
    $Y_2\equiv_n\underline0$ (size $t_2$) are derivable with depth $e+44$:
    $u^+\equiv_n\mathrm{umul}_B(|x|,Y_1)$ and $u^-\equiv_n\mathrm{umul}_B(|x|,Y_2)$ are
    derivable from $\mathcal H$ with depth $e+44$ and size $c\,((n+B+1)(M+t_1+t_2+1))^c$. -/)]
theorem mulParts_same_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t₁ t₂ : ℕ), x.size ≤ M → y.size ≤ M →
    x.depth ≤ e → y.depth ≤ e → BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
    BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
    Derives hyps (e + 44) t₁ ([bxor x.sign y.sign] ⟹ []) →
    DerivesEach hyps (e + 44) t₂ (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
    DerivesEach hyps (e + 44) (c * ((n + B + 1) * (M + t₁ + t₂ + 1)) ^ c)
      (BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) Y₁) n ++
        BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) Y₂) n) := by
  obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := mulParts_umul_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y Y₁ Y₂ n M e t₁ t₂ hx hy
    hxd hyd hY₁ hY₂ hq hY => ?main⟩
  case main =>
    /-- All sizes are expressed in $m=n+B$ and $M_1=M+t_1+t_2$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ := ⟨_, rfl⟩
    rw [← hm, ← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hx₁ : x.size ≤ M₁ := by omega
    have hy₁ : y.size ≤ M₁ := by omega
    have hq₁ := hq.mono_bounds le_rfl (by omega : t₁ ≤ M₁)
    have hY' := hY.mono_bounds le_rfl (by omega : t₂ ≤ M₁)
    have hu := mulSigned_size_depth_mulI (m := m) (by omega) hx₁ hy₁ hxd hyd
    have hpu := bounded_parts hu.1 hu.2 n
    /-- Step 1, bit by bit ($q=x^\pm\oplus y^\pm$ is false): $u^+_i\Leftrightarrow|u|_i$ and
    $u^-_i\Rightarrow$. -/
    have hbit : ∀ i, DerivesEach hyps (e + 44) _
        (Formula.iffSeqs (posPart (mulI x y) i) (magSeq (mulI x y) i) ++
          [[negPart (mulI x y) i] ⟹ []]) := fun i =>
      Law.step_of_abstract _ mulSignedPartsSameLaw_valid (k := 5) (by decide) _
        (mulSignedPartsSameLaw_subst (bxor x.sign y.sign) (Formula.or (mulI x y).mags)
          (magSeq (mulI x y) i))
        (mulSignedPartsBit_atoms (m := m) (by omega) hx₁ hy₁ hxd hyd i) (by omega)
        (DerivesEach.single hq₁)
    have hpos : DerivesEach hyps (e + 44) _
        (BitSeq.eqSeqs (posPart (mulI x y)) (magSeq (mulI x y)) n) :=
      DerivesEach.eqSeqs fun i _ => (hbit i).left
    have hneg : DerivesEach hyps (e + 44) _ (BitSeq.zeroSeqs (negPart (mulI x y)) 0 n) :=
      DerivesEach.zeroSeqs fun i _ _ => (hbit i).right.head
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
      (mulSigned_eqSeqs_of_zeroSeqs
        (M := 2 * mulSignedSize m M₁ + 2 + mulSignedBitSize m (2 * M₁ + 2)) hneg hU.right
        hpu.2.mono_bdd bU₂.mono_bdd)
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-muls-parts-diff"
  (statement := /-- \emph{The parts of a product, different sign bits.} There is $c$ such that
    for $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, $u=\mathsf{Mul}(x,y)$, bit
    sequences $Y_1,Y_2$ that are $(n+2b(B),2M+2,e+2)$-bounded and every $\mathcal H$ from which
    $(\Rightarrow x^\pm\oplus y^\pm)$ (size $t_1$) and $Y_1\equiv_n|y|$,
    $Y_2\equiv_n\underline0$ (size $t_2$) are derivable with depth $e+44$:
    $u^-\equiv_n\mathrm{umul}_B(|x|,Y_1)$ and $u^+\equiv_n\mathrm{umul}_B(|x|,Y_2)$ are
    derivable from $\mathcal H$ with depth $e+44$ and size $c\,((n+B+1)(M+t_1+t_2+1))^c$. -/)]
theorem mulParts_diff_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (Y₁ Y₂ : BitSeq V) (n M e t₁ t₂ : ℕ), x.size ≤ M → y.size ≤ M →
    x.depth ≤ e → y.depth ≤ e → BitSeq.Bounded Y₁ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
    BitSeq.Bounded Y₂ (n + 2 * sumBlock B) (2 * M + 2) (e + 2) →
    Derives hyps (e + 44) t₁ ([] ⟹ [bxor x.sign y.sign]) →
    DerivesEach hyps (e + 44) t₂ (BitSeq.eqSeqs Y₁ (magSeq y) n ++ BitSeq.zeroSeqs Y₂ 0 n) →
    DerivesEach hyps (e + 44) (c * ((n + B + 1) * (M + t₁ + t₂ + 1)) ^ c)
      (BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) Y₁) n ++
        BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) Y₂) n) := by
  obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := mulParts_umul_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y Y₁ Y₂ n M e t₁ t₂ hx hy
    hxd hyd hY₁ hY₂ hq hY => ?main⟩
  case main =>
    /-- All sizes are expressed in $m=n+B$ and $M_1=M+t_1+t_2$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ := ⟨_, rfl⟩
    rw [← hm, ← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hx₁ : x.size ≤ M₁ := by omega
    have hy₁ : y.size ≤ M₁ := by omega
    have hq₁ := hq.mono_bounds le_rfl (by omega : t₁ ≤ M₁)
    have hY' := hY.mono_bounds le_rfl (by omega : t₂ ≤ M₁)
    have hu := mulSigned_size_depth_mulI (m := m) (by omega) hx₁ hy₁ hxd hyd
    have hpu := bounded_parts hu.1 hu.2 n
    /-- Step 1, bit by bit ($q=x^\pm\oplus y^\pm$ is true, and
    $|u|_i\Rightarrow\bigvee_ju_j$): $u^-_i\Leftrightarrow|u|_i$ and $u^+_i\Rightarrow$. -/
    have hbit : ∀ i, DerivesEach hyps (e + 44) _
        (Formula.iffSeqs (negPart (mulI x y) i) (magSeq (mulI x y) i) ++
          [[posPart (mulI x y) i] ⟹ []]) := fun i =>
      Law.step_of_abstract _ mulSignedPartsDiffLaw_valid (k := 5) (by decide) _
        (mulSignedPartsDiffLaw_subst (bxor x.sign y.sign) (Formula.or (mulI x y).mags)
          (magSeq (mulI x y) i))
        (mulSignedPartsBit_atoms (m := m) (by omega) hx₁ hy₁ hxd hyd i) (by omega)
        (DerivesEach.cons hq₁
          (DerivesEach.single ((magSeq_or_derives hu.1 hu.2 i).mono_depth (d' := e + 44))))
    have hneg : DerivesEach hyps (e + 44) _
        (BitSeq.eqSeqs (negPart (mulI x y)) (magSeq (mulI x y)) n) :=
      DerivesEach.eqSeqs fun i _ => (hbit i).left
    have hpos : DerivesEach hyps (e + 44) _ (BitSeq.zeroSeqs (posPart (mulI x y)) 0 n) :=
      DerivesEach.zeroSeqs fun i _ _ => (hbit i).right.head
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
      (mulSigned_eqSeqs_of_zeroSeqs
        (M := 2 * mulSignedSize m M₁ + 2 + mulSignedBitSize m (2 * M₁ + 2)) hpos hU.right
        hpu.1.mono_bdd bU₂.mono_bdd)
    exact fin
  case hf => poly_bdd

@[blueprint "lem:arith-mul-mulparts-derivable"
  (statement := /-- \emph{The parts of a product in PTK, first factor nonnegative.} For
    $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, $u=\mathsf{Mul}(x,y)$ and every
    horizon $n$: the law $(x^\pm\Rightarrow)\vdash u^+\equiv_n\mathrm{umul}_B(|x|,y^+),\
    u^-\equiv_n\mathrm{umul}_B(|x|,y^-)$ is derivable with depth $e+48$ and size
    $c\,((n+B+1)(M+1))^c$. -/)]
theorem mulPartsLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (x y : Interface V B)
    (n M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
      (mulPartsLaw x y n).Derivable (e + 48) (c * ((n + B + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hS⟩ := mulParts_same_derivesEach.{u}
  obtain ⟨c₂, hD⟩ := mulParts_diff_derivesEach.{u}
  obtain ⟨c₃, hNN⟩ := partsNonneg_derivesEach.{u}
  obtain ⟨c₄, hNeg⟩ := partsNeg_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} x y n M e hx hy hxd hyd => ?main⟩
  case main =>
    /-- All sizes are expressed in $m=n+B$ and $M$. The two cases on the sign bit of $y$ are
    derived from the hypothesis $x^\pm\Rightarrow$ of the law and one additional hypothesis
    sequent each, and joined by a case distinction on $y^\pm$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    let K₀ : Set (Sequent V) := {H | H ∈ (mulPartsLaw x y n).hyps}
    have hs₀ : ([x.sign] ⟹ []) ∈ K₀ := List.mem_singleton_self _
    have bsx := size_depth_sign_le hx hxd
    have bsy := size_depth_sign_le hy hyd
    have hbp := bounded_parts hy hyd (n + 2 * sumBlock B)
    have hat := mulSignedBxor_atoms hx hy hxd hyd
    /-- Case $y^\pm$ true: $x^\pm\oplus y^\pm$ is true, $y^-\equiv_n|y|$ and
    $y^+\equiv_n\underline0$. -/
    have sxN : Derives (insert ([] ⟹ [y.sign]) K₀) (e + 44) (M + 1) ([x.sign] ⟹ []) :=
      Derives.hyp_le (Set.mem_insert_of_mem _ hs₀) (by seq_arith) (by seq_arith)
    have syN : Derives (insert ([] ⟹ [y.sign]) K₀) (e + 44) (M + 1) ([] ⟹ [y.sign]) :=
      Derives.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
    have qN : Derives (insert ([] ⟹ [y.sign]) K₀) (e + 44) _ ([] ⟹ [bxor x.sign y.sign]) :=
      (Law.step_of_abstract _ (mulSignedBxorLaw_valid false true) (k := 5) (by decide) _
        (mulSignedBxorLaw_subst false true x.sign y.sign) hat (by omega)
        (DerivesEach.cons sxN (DerivesEach.single syN))).head
    have yN := (hNeg (insert ([] ⟹ [y.sign]) K₀) y n M e hy hyd (Set.mem_insert _ _)).mono_bounds
      (by omega : e + 10 ≤ e + 44) (polyBound_mono (n' := m) (by omega) le_rfl)
    have kN := (hD _ x y (negPart y) (posPart y) n M e _ _ hx hy hxd hyd hbp.2 hbp.1 qN
      yN).mono_bounds (by omega : e + 44 ≤ e + 48) (polyBound_mono (n' := m) (by omega) le_rfl)
    /-- Case $y^\pm$ false: $x^\pm\oplus y^\pm$ is false, $y^+\equiv_n|y|$ and
    $y^-\equiv_n\underline0$. -/
    have sxP : Derives (insert ([y.sign] ⟹ []) K₀) (e + 44) (M + 1) ([x.sign] ⟹ []) :=
      Derives.hyp_le (Set.mem_insert_of_mem _ hs₀) (by seq_arith) (by seq_arith)
    have syP : Derives (insert ([y.sign] ⟹ []) K₀) (e + 44) (M + 1) ([y.sign] ⟹ []) :=
      Derives.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
    have qP : Derives (insert ([y.sign] ⟹ []) K₀) (e + 44) _ ([bxor x.sign y.sign] ⟹ []) :=
      (Law.step_of_abstract _ (mulSignedBxorLaw_valid false false) (k := 5) (by decide) _
        (mulSignedBxorLaw_subst false false x.sign y.sign) hat (by omega)
        (DerivesEach.cons sxP (DerivesEach.single syP))).head
    have yP := (hNN (insert ([y.sign] ⟹ []) K₀) y n M e hy hyd (Set.mem_insert _ _)).mono_bounds
      (by omega : e + 10 ≤ e + 44) (polyBound_mono (n' := m) (by omega) le_rfl)
    have kP := (hS _ x y (posPart y) (negPart y) n M e _ _ hx hy hxd hyd hbp.1 hbp.2 qP
      yP).mono_bounds (by omega : e + 44 ≤ e + 48) (polyBound_mono (n' := m) (by omega) le_rfl)
    /-- The case distinction on $y^\pm$. -/
    have fin : DerivesEach K₀ (e + 48) _
        (BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) (posPart y)) n ++
          BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) (negPart y)) n) :=
      DerivesEach.by_cases_hyp_le (M := M) y.sign (kN.right.append kN.left) kP
        ⟨bsy.1, bsy.2.trans (by omega)⟩
    exact fin
  case hf => poly_bdd

@[blueprint "lem:arith-mul-mulpartsneg-derivable"
  (statement := /-- \emph{The parts of a product in PTK, first factor negative.} For
    $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, $u=\mathsf{Mul}(x,y)$ and every
    horizon $n$: the law $(\Rightarrow x^\pm)\vdash u^+\equiv_n\mathrm{umul}_B(|x|,y^-),\
    u^-\equiv_n\mathrm{umul}_B(|x|,y^+)$ is derivable with depth $e+48$ and size
    $c\,((n+B+1)(M+1))^c$. -/)]
theorem mulPartsNegLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (x y : Interface V B)
    (n M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
      (mulPartsNegLaw x y n).Derivable (e + 48) (c * ((n + B + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hS⟩ := mulParts_same_derivesEach.{u}
  obtain ⟨c₂, hD⟩ := mulParts_diff_derivesEach.{u}
  obtain ⟨c₃, hNN⟩ := partsNonneg_derivesEach.{u}
  obtain ⟨c₄, hNeg⟩ := partsNeg_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} x y n M e hx hy hxd hyd => ?main⟩
  case main =>
    /-- The mirror image of the law for a nonnegative first factor: all sizes are expressed
    in $m=n+B$ and $M$; the two cases on the sign bit of $y$ are joined by a case distinction
    on $y^\pm$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = n + B := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    let K₀ : Set (Sequent V) := {H | H ∈ (mulPartsNegLaw x y n).hyps}
    have hs₀ : ([] ⟹ [x.sign]) ∈ K₀ := List.mem_singleton_self _
    have bsx := size_depth_sign_le hx hxd
    have bsy := size_depth_sign_le hy hyd
    have hbp := bounded_parts hy hyd (n + 2 * sumBlock B)
    have hat := mulSignedBxor_atoms hx hy hxd hyd
    /-- Case $y^\pm$ true: $x^\pm\oplus y^\pm$ is false, $y^-\equiv_n|y|$ and
    $y^+\equiv_n\underline0$. -/
    have sxN : Derives (insert ([] ⟹ [y.sign]) K₀) (e + 44) (M + 1) ([] ⟹ [x.sign]) :=
      Derives.hyp_le (Set.mem_insert_of_mem _ hs₀) (by seq_arith) (by seq_arith)
    have syN : Derives (insert ([] ⟹ [y.sign]) K₀) (e + 44) (M + 1) ([] ⟹ [y.sign]) :=
      Derives.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
    have qN : Derives (insert ([] ⟹ [y.sign]) K₀) (e + 44) _ ([bxor x.sign y.sign] ⟹ []) :=
      (Law.step_of_abstract _ (mulSignedBxorLaw_valid true true) (k := 5) (by decide) _
        (mulSignedBxorLaw_subst true true x.sign y.sign) hat (by omega)
        (DerivesEach.cons sxN (DerivesEach.single syN))).head
    have yN := (hNeg (insert ([] ⟹ [y.sign]) K₀) y n M e hy hyd (Set.mem_insert _ _)).mono_bounds
      (by omega : e + 10 ≤ e + 44) (polyBound_mono (n' := m) (by omega) le_rfl)
    have kN := (hS _ x y (negPart y) (posPart y) n M e _ _ hx hy hxd hyd hbp.2 hbp.1 qN
      yN).mono_bounds (by omega : e + 44 ≤ e + 48) (polyBound_mono (n' := m) (by omega) le_rfl)
    /-- Case $y^\pm$ false: $x^\pm\oplus y^\pm$ is true, $y^+\equiv_n|y|$ and
    $y^-\equiv_n\underline0$. -/
    have sxP : Derives (insert ([y.sign] ⟹ []) K₀) (e + 44) (M + 1) ([] ⟹ [x.sign]) :=
      Derives.hyp_le (Set.mem_insert_of_mem _ hs₀) (by seq_arith) (by seq_arith)
    have syP : Derives (insert ([y.sign] ⟹ []) K₀) (e + 44) (M + 1) ([y.sign] ⟹ []) :=
      Derives.hyp_le (Set.mem_insert _ _) (by seq_arith) (by seq_arith)
    have qP : Derives (insert ([y.sign] ⟹ []) K₀) (e + 44) _ ([] ⟹ [bxor x.sign y.sign]) :=
      (Law.step_of_abstract _ (mulSignedBxorLaw_valid true false) (k := 5) (by decide) _
        (mulSignedBxorLaw_subst true false x.sign y.sign) hat (by omega)
        (DerivesEach.cons sxP (DerivesEach.single syP))).head
    have yP := (hNN (insert ([y.sign] ⟹ []) K₀) y n M e hy hyd (Set.mem_insert _ _)).mono_bounds
      (by omega : e + 10 ≤ e + 44) (polyBound_mono (n' := m) (by omega) le_rfl)
    have kP := (hD _ x y (posPart y) (negPart y) n M e _ _ hx hy hxd hyd hbp.1 hbp.2 qP
      yP).mono_bounds (by omega : e + 44 ≤ e + 48) (polyBound_mono (n' := m) (by omega) le_rfl)
    /-- The case distinction on $y^\pm$. -/
    have fin : DerivesEach K₀ (e + 48) _
        (BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) (negPart y)) n ++
          BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) (posPart y)) n) :=
      DerivesEach.by_cases_hyp_le (M := M) y.sign kN (kP.right.append kP.left)
        ⟨bsy.1, bsy.2.trans (by omega)⟩
    exact fin
  case hf => poly_bdd

/-! ### Canonical output -/

-- PROOF (structural). `(mulI x y).canSeq` is `[and [bxor x.sign y.sign, N]] ⟹ (mulI x y).mags`
-- with `N = Formula.or (mulI x y).mags` (`sign_mulI`): from the initial sequents `m ⟹ m`
-- (`m ∈ mags`) by weakening and the rule `orL` over the `2 B` disjuncts
-- (`Derives.orL_uniform`) `N ⟹ mags`; then a cut with `and [p, N] ⟹ N`
-- (`Derives.and_elim_le`). No property of the product is used.
-- Depth: the formulas have depth `≤ e + 16` (the bound `e + 15` of the interface, and `+ 1` for
-- the disjunction, whose depth is in fact `≤ e + 14`).
@[blueprint "aux:arithimpl-mul-muli-can"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$: $\mathrm{Can}(\mathsf{Mul}(x,y))$ is derivable from
    $\mathcal H$ with depth $e+18$ and size $c\,((B+1)(M+1))^c$. (The sign bit is a conjunction
    with the disjunction of the magnitude bits.) -/)]
theorem mulI_can_derives : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
    Derives hyps (e + 18) (c * ((B + 1) * (M + 1)) ^ c) (mulI x y).canSeq := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y M e hx hy hxd hyd =>
    Derives.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- Notation: $u=\mathsf{Mul}(x,y)$ has size $\le S=\mathrm{mulSignedSize}(B,M)$ and depth
    $\le e+15$; $N=\bigvee_ju_j$; the sign bit of $u$ is $(x^\pm\oplus y^\pm)\wedge N$. -/
    have hu := mulSigned_size_depth_mulI (m := B) le_rfl hx hy hxd hyd
    have h1 := Cert.size_eq_sign_add_mags (mulI x y)
    have h2 := Cert.depth_eq_max_sign_mags (mulI x y)
    have hpos := Formula.size_pos (mulI x y).sign
    have hss : (mulI x y).sign.size ≤ mulSignedSize B M := by omega
    have hsd : (mulI x y).sign.depth ≤ e + 16 := by omega
    /-- Step 1: $N\Rightarrow u_0,\dots,u_{2B-1}$ (disjunction left on weakened initial
    sequents). -/
    have hor : Derives hyps (e + 16) _ ([Formula.or (mulI x y).mags] ⟹ (mulI x y).mags) :=
      Derives.orL_uniform (Γ := []) (m := 2 * B) (N := 2 * mulSignedSize B M)
        (fun A hA => by
          have hAs := size_le_sizeList hA
          have hAd := depth_le_depthList hA
          have a0 : Derives hyps (e + 16) (2 * mulSignedSize B M + 1) ([A] ⟹ [A]) :=
            (Derives.ax A).mono_bounds (by omega) (by omega)
          exact a0.weaken_le (L := 2 * mulSignedSize B M) (List.Subset.refl _)
            (List.cons_subset.2 ⟨hA, List.nil_subset _⟩) (by seq_arith) (by seq_arith))
        (by simp [Interface.mags]) (by seq_arith) (by seq_arith)
    /-- Step 2: the sign bit implies $N$ (conjunction elimination); one cut. -/
    have hand : Derives hyps (e + 16) _ ([(mulI x y).sign] ⟹ [Formula.or (mulI x y).mags]) :=
      Derives.and_elim_le (As := [bxor x.sign y.sign, Formula.or (mulI x y).mags])
        (N := mulSignedSize B M) (by simp) hsd hss
    have fin : Derives hyps (e + 18) _ (mulI x y).canSeq :=
      (hand.cut_append_le (Γ₁ := [(mulI x y).sign]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := (mulI x y).mags) hor).mono_depth
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mul-mulcan-concl"
  (statement := /-- The conclusion of the law ``canonical output'' for the multiplication
    template is the sequent $\mathrm{Can}(\mathsf{Mul}(x,y))$ for the formal inputs. -/)]
theorem mulCanLaw_concl (B : ℕ) :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B).concl =
      [(mulI (input 0 : Interface (ArithVar 2 B) B) (input 1)).canSeq] := by
  rw [← mulOf_eq_mulI addTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-mul-can-derivable"
  (statement := /-- \emph{I2 for multiplication (canonical output).} There is $c$ such that
    for every $B\ge1$ the law $\mathrm{Can}(x),\mathrm{Can}(y)\vdash
    \mathrm{Can}(\mathsf{Mul}(x,y))$ for the multiplication template is derivable with depth
    $d_0=120$ and size $c\,B^c$. -/)]
theorem mulCanLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B).Derivable
      mulD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_can_derives.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The formal inputs have size $B+1$ and depth $0$: depth $18\le d_0$. -/
    have key := h₁
      {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B).hyps}
      (input 0) (input 1) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 1).2.le
      (depth_size_input 0).1.le (depth_size_input 1).1.le
    have fin := Law.Derivable.of_concl_eq
      ((DerivesEach.single key).mono_depth (d' := mulD₀) (by decide)) (mulCanLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! ### Padding -/

-- PROOF. `l := mulI (x.pad h) (y.pad h)`, `r := mulI x y`, horizon `2 B'` (`= max (2 B') (2 B)`);
-- the sign bits are `and [bxor x.sign y.sign, N_l]` and `and [bxor x.sign y.sign, N_r]`.
-- 1. `magSeq l ≡ umul B' |x| |y|` and `magSeq r ≡ umul B |x| |y|` at the horizon `2 B'`
--    (`mulSigned_magSeq_derivesEach` at the padded and at the given interfaces; `magSeq_pad`).
-- 2. `umul B' |x| |y| ≡ umul B |x| |y|`: `umulWidthLaw_derivable (sumBlock B) (sumBlock B') B
--    B'`; its hypotheses `magSeq x j ⟹`, `B ≤ j < B'`, hold because `magSeq x j` is the formula
--    `⊥` there (`magSeq_of_le`, `Derives.bot_nil`). So `magSeq l ≡ magSeq r` (a chain of three).
-- 3. The sign sequents: `N_l ⟺ N_r` (`mulSigned_orMags_congr_derives` in both directions:
--    disjunction left, and each magnitude bit implies the bit of the other side, which implies
--    its disjunction or is `⊥`), then the schema `mulSignedSignCongrLaw`.
-- Depth: `umulWidthLaw` at operands of depth `≤ e + 1` (`e + 44`); the truncation at the padded
-- interfaces of depth `≤ e + 1` (`e + 42`).
@[blueprint "aux:arithimpl-mul-muli-pad"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$, $B\le B'$ and every $\mathcal H$: each sequent of
    $\mathsf{Mul}(\mathrm{pad}_{B'}x,\mathrm{pad}_{B'}y)\doteq\mathsf{Mul}(x,y)$ is derivable
    from $\mathcal H$ with depth $e+46$ and size $c\,((B'+1)(M+1))^c$. -/)]
theorem mulI_pad_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B B' : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (h : B ≤ B') (M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e →
    y.depth ≤ e →
    DerivesEach hyps (e + 46) (c * ((B' + 1) * (M + 1)) ^ c)
      (mulI (x.pad h) (y.pad h) ≐ mulI x y) := by
  obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := umulWidthLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B B'} hyps x y h M e hx hy hxd hyd =>
    DerivesEach.mono_bounds ?core le_rfl (hc B' M)⟩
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
    have hzx : DerivesEach hyps (e + 46) 2 (BitSeq.zeroSeqs (magSeq x) B B') :=
      DerivesEach.zeroSeqs fun i hi _ => by
        rw [magSeq_of_le x hi]
        exact Derives.bot_nil.mono_depth
    have wd : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (umul B' (magSeq x) (magSeq y)) (umul B (magSeq x) (magSeq y))
          (2 * B')) :=
      ((h₂ (sumBlock B) (sumBlock B') B B' (magSeq x) (magSeq y) (2 * B') (M + 1) (e + 1) hb1
        hb1' h hb2 hb2' (magSeq_bounded hx hxd B') (magSeq_bounded hy hyd _)).of_le le_rfl
          (polyBound_mono (n' := 7 * B' + 4) (by omega) le_rfl)).apply (r := B') (by omega)
            (mulSigned_length_umulWidthLaw_hyps _ _ _ _ _ _ _) hzx
    have hmag2 := (Ml.eqSeqs_trans wd).eqSeqs_trans Mr.eqSeqs_symm
    have hmax : max (2 * B') (2 * B) = 2 * B' := by omega
    have hmag : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (magSeq (mulI (x.pad h) (y.pad h))) (magSeq (mulI x y))
          (max (2 * B') (2 * B))) := (by
      rw [hmax]
      exact hmag2)
    /-- Step 3: the disjunctions of the magnitude bits of $l$ and of $r$ are equivalent
    (congruence of the disjunction, in both directions); congruence of the sign bit. -/
    have o1 := mulSigned_orMags_congr_derives hl.1 hr.1 hl.2 hr.2 (by omega)
      (le_refl (2 * B')) hmag2
    have o2 := mulSigned_orMags_congr_derives hr.1 hl.1 hr.2 hl.2 (by omega)
      (by omega : 2 * B ≤ 2 * B') hmag2.eqSeqs_symm
    have hq := mulSigned_bxor_bdd hx hy hxd hyd
    have hle := mulSigned_le_size B' (M + B')
    have hsign : DerivesEach hyps (e + 46) _
        (Formula.iffSeqs (mulI (x.pad h) (y.pad h)).sign (mulI x y).sign) :=
      Law.step_of_abstract _ mulSignedSignCongrLaw_valid (k := 3) (by decide) _
        (mulSignedSignCongrLaw_subst (bxor x.sign y.sign)
          (Formula.or (mulI (x.pad h) (y.pad h)).mags) (Formula.or (mulI x y).mags))
        (mulSignedSignCongr_atoms (bdd_mono hq) hl.1 hr.1 hl.2 hr.2) (by omega)
        (DerivesEach.iffSeqs o1 o2)
    have fin := hsign.interface_eqSeqs hmag
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mul-mulpadding-concl"
  (statement := /-- The conclusions of the padding law for the multiplication template are the
    sequents of $\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,y)\doteq\mathsf{Mul}(x,y)$ for the
    formal inputs. -/)]
theorem mulPaddingLaw_concl (B B' : ℕ) (h : B ≤ B') :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw B B'
        h).concl =
      (mulI ((input 0 : Interface (ArithVar 2 B) B).pad h) ((input 1).pad h) ≐
        mulI (input 0) (input 1)) := by
  rw [← mulOf_eq_mulI addTemplate sumTemplate, ← mulOf_eq_mulI addTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-mul-padding-derivable"
  (statement := /-- \emph{I2 for multiplication (padding).} There is $c$ such that for all
    $1\le B\le B'$ the law $\vdash\mathsf{Mul}_{B'}(\mathrm{pad}\,x,\mathrm{pad}\,y)\doteq
    \mathsf{Mul}_B(x,y)$ for the multiplication template is derivable with depth $d_0$ and size
    $c\,B'^c$. -/)]
theorem mulPaddingLaw_derivable : ∃ c : ℕ, ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw B B'
      h).Derivable mulD₀ (c * B' ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_pad_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B B' h hB =>
    Law.Derivable.of_le ?core le_rfl (hc B' (hB.trans h))⟩
  case core =>
    /-- The formal inputs have size $B+1\le B'+1$ and depth $0$: depth $46\le d_0$. -/
    have key := h₁
      {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw
        B B' h).hyps}
      (input 0) (input 1) h (B' + 1) 0 ((depth_size_input 0).2.le.trans (by omega))
      ((depth_size_input 1).2.le.trans (by omega)) (depth_size_input 0).1.le
      (depth_size_input 1).1.le
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
      (mulPaddingLaw_concl B B' h)
    exact fin
  case hg => poly_bdd

/-! ### One -/

-- PROOF. For `B ≥ 1` the magnitude sequence of the constant is
-- `magSeq (Interface.const B 1) = BitSeq.ofNat 1` (`mulSigned_magSeq_const_one`).
-- `l := mulI x (Interface.const B 1)`, horizon `2 B` (`= max (2 B) B`).
-- 1. `magSeq l ≡ umul B |x| (BitSeq.ofNat 1)` (`mulSigned_magSeq_derivesEach`)
--    `≡ BitSeq.take B |x|` (`umulOneLaw_derivable`) `= magSeq x` (`mulSigned_take_magSeq`): the
--    magnitude sequents of `l ≐ x` (`DerivesEach.interface_eqSeqs`).
-- 2. The sign: `l.sign = and [bxor x.sign ⊥, N]` with `N = Formula.or l.mags`
--    (`mulSigned_const_one_sign`). `x.sign ⟹ Formula.or x.mags` from the given `Can(x)`
--    (disjunction right, `mulSigned_canSeq_or_derives`), `Formula.or x.mags ⟹ N` by 1
--    (`mulSigned_orMags_congr_derives`), so `x.sign ⟹ N`; then the schema
--    `mulSignedOneSignLaw`: `(s ⟹ o) ⊢ and [bxor s ⊥, o] ⟺ s`.
-- Depth: `umulOneLaw` at an operand of depth `≤ e + 1` (`e + 43`); the truncation at
-- interfaces of depth `≤ e + 1` (the constant has depth `1`): `e + 42`.
@[blueprint "aux:arithimpl-mul-muli-one"
  (statement := /-- There is $c$ such that for a $B$-interface $x$ ($B\ge1$) of size $\le M$
    and depth $\le e$ and every $\mathcal H$ from which $\mathrm{Can}(x)$ is derivable with
    depth $e+46$ and size $t$: each sequent of $\mathsf{Mul}(x,\underline1)\doteq x$ is
    derivable from $\mathcal H$ with depth $e+46$ and size $c\,((B+1)(M+t+1))^c$. -/)]
theorem mulI_one_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x : Interface V B) (M e t : ℕ), 1 ≤ B → x.size ≤ M → x.depth ≤ e →
    Derives hyps (e + 46) t x.canSeq →
    DerivesEach hyps (e + 46) (c * ((B + 1) * (M + t + 1)) ^ c)
      (mulI x (Interface.const B 1) ≐ x) := by
  obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := umulOneLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x M e t hB hx hxd hcan =>
    ?main⟩
  case main =>
    /-- Notation: $o=\underline1$ of width $B$ (size $\le B+1$, depth $\le1$),
    $l=\mathsf{Mul}(x,o)$; all sizes are expressed in $B$ and $M_1=M+t$; $x$ and $o$ have
    size $\le M_1+B+1$ and depth $\le e+1$, and $l$ has size
    $\le S=\mathrm{mulSignedSize}(B,M_1+B+1)$ and depth $\le e+16$. The horizon is $2B$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc B M₁)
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
    have hone : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (umul B (magSeq x) (BitSeq.ofNat 1)) (BitSeq.take B (magSeq x))
          (2 * B)) :=
      ((h₂ (sumBlock B) B (magSeq x) (2 * B) (M₁ + 1) (e + 1) hb1 hb2
        (magSeq_bounded hx₁ hxd B)).of_le (by omega : e + 1 + 42 ≤ e + 46)
          (polyBound_mono (n' := 5 * B + 2) (by omega) le_rfl)).apply_nil rfl
    rw [mulSigned_take_magSeq] at hone
    have hmag2 := hM.eqSeqs_trans hone
    have hmax : max (2 * B) B = 2 * B := by omega
    have hmag : DerivesEach hyps (e + 46) _
        (BitSeq.eqSeqs (magSeq (mulI x (Interface.const B 1))) (magSeq x) (max (2 * B) B)) := (by
      rw [hmax]
      exact hmag2)
    /-- Step 2: $x^\pm\Rightarrow\bigvee_jx_j$ (the given $\mathrm{Can}(x)$) and
    $\bigvee_jx_j\Rightarrow\bigvee_jl_j$ (congruence of the disjunction, Step 1), hence
    $x^\pm\Rightarrow\bigvee_jl_j$. -/
    have c1 := mulSigned_canSeq_or_derives hx₁ hxd (by omega)
      (hcan.mono_bounds le_rfl (by omega : t ≤ M₁))
    have c2 := mulSigned_orMags_congr_derives (hx₂.trans (by omega)) hl.1
      (hxd₂.trans (by omega)) hl.2 (by omega) (by omega : B ≤ 2 * B) hmag2.eqSeqs_symm
    have hso := c1.cut_append_le (Γ₁ := [x.sign]) (Δ₁ := []) (Γ₂ := [])
      (Δ₂ := [Formula.or (mulI x (Interface.const B 1)).mags]) c2
    /-- Step 3: the sign bit of $l$ is $(x^\pm\oplus\bot)\wedge\bigvee_jl_j$. -/
    have hsign : DerivesEach hyps (e + 46) _
        (Formula.iffSeqs (mulI x (Interface.const B 1)).sign x.sign) := (by
      rw [sign_mulI, mulSigned_const_one_sign]
      exact Law.step_of_abstract _ mulSignedOneSignLaw_valid (k := 7) (by decide) _
        (mulSignedOneSignLaw_subst x.sign (Formula.or (mulI x (Interface.const B 1)).mags))
        (mulSignedSignOr_atoms (m := B) le_rfl hx₂ ho₂ hxd₂ hod₂) (by omega)
        (DerivesEach.single hso))
    have fin := hsign.interface_eqSeqs hmag
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mul-mulone-concl"
  (statement := /-- The conclusions of the law of one for the multiplication template are the
    sequents of $\mathsf{Mul}(x,\underline1)\doteq x$ for the formal input $x$. -/)]
theorem mulOneLaw_concl (B : ℕ) :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B).concl =
      (mulI (input 0 : Interface (ArithVar 1 B) B) (Interface.const B 1) ≐ input 0) := by
  rw [← mulOf_eq_mulI addTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-mul-one-derivable"
  (statement := /-- \emph{I3 for multiplication (one).} There is $c$ such that for every
    $B\ge1$ the law $\mathrm{Can}(x)\vdash\mathsf{Mul}(x,\underline1)\doteq x$ for the
    multiplication template is derivable with depth $d_0$ and size $c\,B^c$. -/)]
theorem mulOneLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B).Derivable
      mulD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_one_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- $\mathrm{Can}(x)$ is a hypothesis of the law (size $B+2$); depth $46\le d_0$. -/
    have hsd := size_depth_canSeq_le (x := (input 0 : Interface (ArithVar 1 B) B)) le_rfl le_rfl
    have hin := depth_size_input (m := 1) (B := B) 0
    have hcan : Derives
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw
          B).hyps}
        (0 + 46) (B + 2) (input 0 : Interface (ArithVar 1 B) B).canSeq :=
      Derives.hyp_le (mem_canSeqs 0) (by omega) (by omega)
    have key := h₁ _ (input 0) (B + 1) 0 (B + 2) hB hin.2.le hin.1.le hcan
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
      (mulOneLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! ### Squares are nonnegative -/

-- PROOF. `(mulI x x).sign = and [bxor x.sign x.sign, N]`, and the law
-- `⊢ (and [bxor s s, o] ⟹)` over two atoms is valid (`mulSignedSqSignLaw`):
-- `Law.step_of_abstract` at `s := x.sign`, `o := N = Formula.or (mulI x x).mags`. No property
-- of the product is used.
-- Depth: abstract depth `4`, `+ 2`, atoms of depth `≤ e + 16` (the bound `e + 15` of the
-- interface and `+ 1` for the disjunction; its depth is in fact `≤ e + 14`): `e + 22`, with
-- no margin for this bound.
@[blueprint "aux:arithimpl-mul-muli-sq-nonneg"
  (statement := /-- There is $c$ such that for a $B$-interface $x$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$: the sequent $\mathsf{Mul}(x,x)^\pm\Rightarrow$ is derivable
    from $\mathcal H$ with depth $e+22$ and size $c\,((B+1)(M+1))^c$. (The sign bit of a square
    is a conjunction with $x^\pm\oplus x^\pm$.) -/)]
theorem mulI_sq_nonneg_derives : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x : Interface V B) (M e : ℕ), x.size ≤ M → x.depth ≤ e →
    Derives hyps (e + 22) (c * ((B + 1) * (M + 1)) ^ c) (mulI x x).nnSeq := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x M e hx hxd =>
    Derives.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- The instance of the law of the sign bit of a square at $s=x^\pm$ and
    $o=\bigvee_j\mathsf{Mul}(x,x)_j$. -/
    have fin : Derives hyps (e + 22) _ (mulI x x).nnSeq :=
      (Law.step_of_abstract _ mulSignedSqSignLaw_valid (k := 6) (by decide) _
        (mulSignedSqSignLaw_subst x.sign (Formula.or (mulI x x).mags))
        (mulSignedSignOr_atoms (m := B) le_rfl hx hx hxd hxd) (by omega) DerivesEach.nil).head
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mul-sqnonneg-concl"
  (statement := /-- The conclusion of the law O1 for the multiplication template is the
    sequent $\mathsf{Mul}(x,x)^\pm\Rightarrow$ for the formal input $x$. -/)]
theorem sqNonnegLaw_concl (B : ℕ) :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B).concl =
      [(mulI (input 0 : Interface (ArithVar 1 B) B) (input 0)).nnSeq] := by
  rw [← mulOf_eq_mulI addTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-mul-sqnonneg-derivable"
  (statement := /-- \emph{I3 for multiplication (O1).} There is $c$ such that for every
    $B\ge1$ the law $\mathrm{Can}(x)\vdash\mathrm{nn}(\mathsf{Mul}(x,x))$ for the
    multiplication template is derivable with depth $d_0$ and size $c\,B^c$. -/)]
theorem sqNonnegLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B).Derivable
      mulD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_sq_nonneg_derives.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The formal input has size $B+1$ and depth $0$: depth $22\le d_0$. -/
    have key := h₁
      {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw
        B).hyps}
      (input 0) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 0).1.le
    have fin := Law.Derivable.of_concl_eq
      ((DerivesEach.single key).mono_depth (d' := mulD₀) (by decide)) (sqNonnegLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! ### No zero divisors -/

-- PROOF. `l := mulI x y`, `P := umul B |x| |y|`, the horizon
-- `n := 2 B + ⌈log₂ (B + 1)⌉ + 3` (`≤ 3 B + 3`: `clog_succ_le`).
-- 1. From the given sequents of `l ≐ 0` (`DerivesEach.of_interface_eqSeqs`,
--    `magSeq_const_zero`): `P i ⟹` for `i < 2 B` (the magnitude bits of `l` are the bits of `P`,
--    and `P i ⟹ ⊥`, `⊥ ⟹` by `Derives.bot_nil`).
-- 2. `P` vanishes from `2 B` on (`mulSigned_magSeq_derivesEach`, second part): `P ≡ₙ 0`
--    (`mulSigned_zeroSeqs_split`).
-- 3. `umulEqZeroLaw_derivable (sumBlock B) B |x| |y| B n`: its hypotheses are the given
--    `x.nzSeq` (`[] ⟹ x.mags`; `(List.range B).map (magSeq x) = x.mags` as lists:
--    `mulSigned_range_map_magSeq`), 2 and `magSeq y i ⟹` for `B ≤ i < n` (the formula `⊥`).
--    Conclusion: `magSeq y k ⟹`, `k < B`.
-- 4. `y.sign ⟹`: the given `Can(y)` is `y.sign ⟹ y.mags`; cut the `B` magnitude bits with 3
--    (`Derives.cut_succ_all_le`).
-- 5. The sequents of `y ≐ 0`: every bit of `y` is false and every bit of the constant is `⊥`
--    (`const_zero_bits`): `DerivesEach.iffSeqs_of_false`, `DerivesEach.interface_eqSeqs`.
-- Depth: `umulEqZeroLaw` at operands of depth `≤ e + 1` (`e + 53`); `umulHighLaw` (`e + 41`).
@[blueprint "aux:arithimpl-mul-muli-eqzero"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$ from which $\mathrm{Can}(y)$, the sequent
    $\Rightarrow x_0,\dots,x_{B-1}$ and the sequents of $\mathsf{Mul}(x,y)\doteq\underline0$ are
    derivable with depth $e+58$ and sizes $t_1,t_2,t_3$: each sequent of $y\doteq\underline0$
    is derivable from $\mathcal H$ with depth $e+58$ and size
    $c\,((B+1)(M+t_1+t_2+t_3+1))^c$. -/)]
theorem mulI_eqZero_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (M e t₁ t₂ t₃ : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → Derives hyps (e + 58) t₁ y.canSeq → Derives hyps (e + 58) t₂ x.nzSeq →
    DerivesEach hyps (e + 58) t₃ (mulI x y ≐ Interface.const (2 * B) 0) →
    DerivesEach hyps (e + 58) (c * ((B + 1) * (M + t₁ + t₂ + t₃ + 1)) ^ c)
      (y ≐ Interface.const B 0) := by
  obtain ⟨c₁, h₁⟩ := mulSigned_magSeq_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := umulEqZeroLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y M e t₁ t₂ t₃ hx hy hxd
    hyd hcan hnz hw => ?main⟩
  case main =>
    /-- Notation: $P=\mathrm{umul}_B(|x|,|y|)$; all sizes are expressed in $B$ and
    $M_1=M+t_1+t_2+t_3$; the horizon is $n=2B+\lceil\log_2(B+1)\rceil+3\le3B+3$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t₁ + t₂ + t₃ := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc B M₁)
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
    /-- Step 1: the magnitude bits of $\mathsf{Mul}(x,y)$ are false (hypothesis, and
    $\bot\Rightarrow$): $P_i\Rightarrow$ for $i<2B$. -/
    have low : DerivesEach hyps (e + 58) _
        (BitSeq.zeroSeqs (umul B (magSeq x) (magSeq y)) 0 (2 * B)) :=
      DerivesEach.zeroSeqs fun i _ hi => by
        have h := (hw₁.eqSeqs_bit (i := i) (by omega)).iff_mp
        rw [magSeq_const_zero, magSeq_of_lt _ hi] at h
        exact h.cut_append_le (Γ₁ := [_]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
          Derives.bot_nil.mono_depth
    /-- Step 2: $P$ vanishes from $2B$ on (the exact width): $P\equiv_n\underline0$. -/
    have hMn := (h₁ hyps x y n M₁ e hx₁ hy₁ hxd hyd).mono_bounds (by omega : e + 41 ≤ e + 58)
      (polyBound_mono (n' := 4 * B + 3) (by omega) le_rfl)
    have Pz := mulSigned_zeroSeqs_split low hMn.right
    /-- Step 3: no zero divisors for the unsigned product, at the horizon $n$: the first
    hypothesis is the given sequent $\Rightarrow x_0,\dots,x_{B-1}$, and the bits of $|y|$ from
    $B$ on are the formula $\bot$. Conclusion: $|y|_k\Rightarrow$ for $k<B$. -/
    have hzy : DerivesEach hyps (e + 58) 2 (BitSeq.zeroSeqs (magSeq y) B n) :=
      DerivesEach.zeroSeqs fun i hi _ => by
        rw [magSeq_of_le y hi]
        exact Derives.bot_nil.mono_depth
    have hnz' : Derives hyps (e + 58) M₁ ([] ⟹ (List.range B).map (magSeq x)) := by
      rw [mulSigned_range_map_magSeq]
      exact hnz₁
    have zy : DerivesEach hyps (e + 58) _ (BitSeq.zeroSeqs (magSeq y) 0 B) :=
      ((h₂ (sumBlock B) B (magSeq x) (magSeq y) B n (M₁ + 1) (e + 1) hb1 hb2 (by omega)
        (magSeq_bounded hx₁ hxd B) (magSeq_bounded hy₁ hyd _)).of_le le_rfl
          (polyBound_mono (n' := 6 * B + 5) (by omega) le_rfl)).apply (r := 6 * B + 7)
            (by omega) ((mulSigned_length_umulEqZeroLaw_hyps _ _ _ _ _ _).trans (by omega))
            (((DerivesEach.single hnz').append Pz).append hzy)
    /-- Step 4: $y^\pm\Rightarrow$: the given $\mathrm{Can}(y)$ and one cut per magnitude bit
    of $y$. -/
    have h1 := Cert.size_eq_sign_add_mags y
    have h2 := Cert.depth_eq_max_sign_mags y
    have hcb := size_depth_canSeq_le hy₁ hyd
    have hsy : Derives hyps (e + 58) _ ([y.sign] ⟹ []) :=
      Derives.cut_succ_all_le y.mags (Γ := [y.sign]) (m := B) (L := M₁ + 1)
        (fun A hA => by
          have hAs := size_le_sizeList hA
          have hAd := depth_le_depthList hA
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
          have h := zy.zeroSeqs_bit (Nat.zero_le i) i.isLt
          rw [magSeq_of_lt y i.isLt] at h
          exact h.weaken_le (L := M₁ + 1) (by simp) (List.Subset.refl _) (by seq_arith)
            (by seq_arith))
        hcan₁ (by simp [Interface.mags]) hcb.1
    /-- Step 5: the sequents of $y\doteq\underline0$: both sides of every equivalence are
    false. -/
    have hbm := magSeq_bounded hy₁ hyd B
    have hsb := size_depth_sign_le hy₁ hyd
    have hsign : DerivesEach hyps (e + 58) _
        (Formula.iffSeqs y.sign (Interface.const B 0 : Interface V B).sign) := (by
      rw [(const_zero_bits B).1]
      exact DerivesEach.iffSeqs_of_false (M := M₁ + 1) hsy Derives.bot_nil.mono_depth
        ⟨by omega, by omega⟩ ⟨by simp, by simp⟩)
    have hmag : DerivesEach hyps (e + 58) _
        (BitSeq.eqSeqs (magSeq y) (magSeq (Interface.const B 0 : Interface V B)) (max B B)) :=
      DerivesEach.eqSeqs fun i hi => by
        have hi' : i < B := by omega
        have hbi := hbm i hi'
        rw [magSeq_const_zero]
        exact DerivesEach.iffSeqs_of_false (M := M₁ + 1) (zy.zeroSeqs_bit (Nat.zero_le i) hi')
          Derives.bot_nil.mono_depth ⟨hbi.1, by omega⟩ ⟨by simp, by simp⟩
    have fin := hsign.interface_eqSeqs hmag
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mul-size-depth-nzseq"
  (statement := /-- The nonvanishing sequent $\Rightarrow x_0,\dots,x_{B-1}$ of an interface
    $x$ has size at most $|x|+1$ and depth at most the depth of $x$. -/)]
theorem size_depth_nzSeq {V : Type u} {B : ℕ} (x : Interface V B) :
    x.nzSeq.size ≤ x.size + 1 ∧ x.nzSeq.depth ≤ x.depth := by
  simp only [Interface.nzSeq, Interface.size, Interface.depth, Interface.bits, Sequent.size_mk,
    Sequent.depth_mk, sizeList_cons, sizeList_nil, depthList_cons, depthList_nil]
  omega

@[blueprint "aux:arithimpl-mul-muleqzero-hyps"
  (statement := /-- The hypotheses of the law O4 for the multiplication template are
    $\mathrm{Can}(x)$, $\mathrm{Can}(y)$, $\Rightarrow x_0,\dots,x_{B-1}$ and the sequents of
    $\mathsf{Mul}(x,y)\doteq\underline0$ for the formal inputs. -/)]
theorem mulEqZeroLaw_hyps (B : ℕ) :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw B).hyps =
      canSeqs 2 B ++ [(input 0).nzSeq] ++
        (mulI (input 0) (input 1) ≐ Interface.const (2 * B) 0) := by
  rw [← mulOf_eq_mulI addTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-mul-eqzero-derivable"
  (statement := /-- \emph{I3 for multiplication (O4).} There is $c$ such that for every
    $B\ge1$ the law $x\ne0,\ \mathsf{Mul}(x,y)\doteq\underline0\vdash y\doteq\underline0$ for
    the multiplication template is derivable with depth $d_0$ and size $c\,B^c$. -/)]
theorem mulEqZeroLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw B).Derivable
      mulD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_eqZero_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The hypotheses of the law: $\mathrm{Can}(y)$ and $\Rightarrow x_0,\dots,x_{B-1}$ (size
    $\le B+2$) and the sequents of $\mathsf{Mul}(x,y)\doteq\underline0$ (size $\le2K+3$ and
    depth $\le16$, where $K=6539\,(B+1)^7+2B+1$ bounds the sizes of $\mathsf{Mul}_B$ and of
    $\underline0$); depth $58\le d_0$. -/
    have hH : ∀ P, P ∈ canSeqs 2 B ++ [(input 0).nzSeq] ++
        (mulI (input 0) (input 1) ≐ Interface.const (2 * B) 0) →
        P ∈ {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate
          mulTemplate).mulEqZeroLaw B).hyps} := fun P hP => by
      rw [mulEqZeroLaw_hyps]
      exact hP
    have hin₀ := depth_size_input (m := 2) (B := B) 0
    have hin₁ := depth_size_input (m := 2) (B := B) 1
    have hsd₁ := size_depth_canSeq_le (x := (input 1 : Interface (ArithVar 2 B) B)) le_rfl le_rfl
    have hsd₀ := size_depth_nzSeq (input 0 : Interface (ArithVar 2 B) B)
    have hcan : Derives
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw
          B).hyps}
        (0 + 58) (B + 2) (input 1 : Interface (ArithVar 2 B) B).canSeq :=
      Derives.hyp_le (hH _ (List.mem_append_left _ (List.mem_append_left _ (mem_canSeqs 1))))
        (by omega) (by omega)
    have hnz : Derives
        {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw
          B).hyps}
        (0 + 58) (B + 2) (input 0 : Interface (ArithVar 2 B) B).nzSeq :=
      Derives.hyp_le (hH _ (by simp)) (by omega) (by omega)
    have hw₁ := size_mulTemplate_le B
    have hw₂ := depth_mulTemplate_le B
    have ho := size_depth_const_zero (V := ArithVar 2 B) (2 * B)
    have hsd := fun S hS => size_depth_of_mem_interface_eqSeqs
      (w := mulI (input 0 : Interface (ArithVar 2 B) B) (input 1))
      (w' := (Interface.const (2 * B) 0 : Interface (ArithVar 2 B) (2 * B)))
      (M := 6539 * (B + 1) ^ 7 + (2 * B + 1)) (e := 15) (S := S)
      (hw₁.trans (Nat.le_add_right _ _)) (ho.1.trans (Nat.le_add_left _ _)) hw₂
      (ho.2.trans (by omega)) hS
    have hweq := DerivesEach.of_hyps (d := 0 + 58)
      (fun S hS => hH S (List.mem_append_right _ hS)) (fun S hS => (hsd S hS).2.trans (by omega))
      (fun S hS => (hsd S hS).1)
    have key := h₁ _ (input 0) (input 1) (B + 1) 0 _ _ _ hin₀.2.le hin₁.2.le hin₀.1.le hin₁.1.le
      hcan hnz hweq
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide)) rfl
    exact fin
  case hg => poly_bdd

end ArithImpl

end TC0SubExp
