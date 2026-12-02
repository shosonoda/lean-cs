import TC0SubExp.ArithImpl.MulLawsRing
import TC0SubExp.ArithImpl.MulLawsSigned
import TC0SubExp.ArithImpl.SumLaws

/-!
# The multiplication package (the signed layer, second part, and the assembly)

Theorem module, fifth of five (`MulLawsList` ← `MulLawsUnsigned` ← `MulLawsRing`,
`MulLawsSigned` ← `MulLaws`): the three derivability fields of `MulPackage` that need
commutativity and associativity of the unsigned product or the laws of addition, and the
package `mulPackage : MulPackage` assembled from the eight laws, from `sumPackage` and from the
proved fields I0, I1 (`TC0SubExp.ArithImpl.MulSem`).

* **Proved here**: the eight laws of the package are *valid* (`mulLaws_valid`: consequences of
  I1 alone, by the sanity module); the three general forms (arbitrary `B`-interfaces of size
  `≤ M` and depth `≤ e` over any variables, from an arbitrary set `hyps` of hypotheses)

  27. `mulI_comm_derivesEach` (`K = 74`; the derivation has depth `e + 71`):
      `Mul(x, y) ≐ Mul(y, x)`;
  28. `mulI_assoc_derivesEach` (`K = 90`; depth `e + 85`):
      `Mul(Mul(x, y), z) ≐ Mul(x, Mul(y, z))`, from `mulAssoc_mag_derivesEach` (the magnitudes)
      and `mulAssoc_sign_derivesEach` (the sign bits);
  29. `mulI_add_derivesEach` (`K = 78`; depth `e + 72`):
      `Mul(x, Add(y, z)) ≐ Add(Mul(x, y), Mul(x, z))`, from `mulAdd_rep_derivesEach` (the left
      side represents the pair of the right side), which rests on the unsigned core
      `mulAdd_core_derivesEach`, `mulAdd_half_derivesEach`;

  the three laws `mulCommLaw_derivable`, `mulAssocLaw_derivable`, `mulAddLaw_derivable` of the
  package from these general forms (the instances at the formal inputs); `mulLaws_derivable`
  (one constant for the eight laws, the size bound and the constant of the iterated-addition
  package); the assembly `mulPackage`.
* **Schemas** (valid abstract laws, by enumeration): `mulCommSignLaw` (four atoms),
  `mulAssocSignLaw`, `mulAssocZeroLaw` (seven atoms).
* **Proved by the fill pipeline**: 24 small lemmas, each with `-- HINT:` lines (the class of
  such a lemma is the first word of its hint: `[A]` a template in this file, `[B]` a
  template in another file, `[C]` a structural fact):
  sizes and depths (`polyBdd_mulPkgISize`, `mulPkg_bounded_umul`, `mulPkg_size_depth_mulI`,
  `mulAssoc_sign_atoms`, `mulAssoc_size_depth_right`, `polyBdd_mulAddSize`,
  `mulAdd_size_depth_left`, `mulAdd_bounded_magSeq`, `mulAdd_bounded_parts_addI`,
  `mulAdd_bounded_sumParts`, `mulAdd_bounded_parts_mulI`, `mulAdd_bounded_parts_left`), numbers
  of hypotheses (`mulAssoc_length_umulCongrLaw_hyps`, `mulAssoc_length_umulAssocLaw_hyps`,
  `mulAssoc_length_umulHighLaw_hyps`, `mulAssoc_length_umulWidthLaw_hyps`,
  `mulAssoc_length_umulZeroLaw_hyps`, `mulAdd_length_mulPartsLaw_hyps`), and structural facts
  (`mulPkg_sumBlock_le`, `mulPkg_magSeq_mulI_of_lt`, `mulComm_horizon_le`,
  `mulAssoc_magSeq_left`, `mulAssoc_magSeq_right`, `mulAdd_umul_pad`).

`mulPackage` depends on these lemmas and on the 26 statements of the four files `MulLawsList`,
`MulLawsUnsigned`, `MulLawsRing`, `MulLawsSigned`; all of them are proved, so `mulPackage` is
complete (no `sorry`, the standard axioms only). The depth constant is `mulD₀ = 120`: the
constants of `sumPackage` (`sumD₀ = 100` and its size constant) are relaxed with
`SumPackage.relax`, as `sumPackage` relaxes those of `addPackage`.

## The route to the three laws

* **Commutativity.** Magnitudes: `umulCommLaw` (both magnitude sequences vanish from `B` on).
  Signs: `bxor` is commutative and the two disjunctions of magnitude bits are equivalent.
* **Associativity.** Magnitudes: one instance of `umulAssocLaw` at `(|x|, |y|, |z|)` with
  `B₁ = B₂ = B`, between congruences that replace the magnitude sequence of an inner product
  (its first `2 B` bits, `⊥` above) by the unsigned product, and `umulWidthLaw` for the padded
  first factor `x`. Signs: if an inner product is zero both sides are zero (`umulZeroLeftLaw`,
  `umulZeroRightLaw`); otherwise both signs are `x^± ⊕ y^± ⊕ z^±` normalized by equivalent
  disjunctions.
* **Distributivity.** The right side is the normal form of `(u⁺ + v⁺, u⁻ + v⁻)` for
  `u = Mul(x, y)`, `v = Mul(x, z)`, so the engine `normI_eq_derivesEach` of
  `TC0SubExp.ArithImpl.AddLaws` applies once the left side `l = Mul(x, w)`, `w = Add(y, z)`, is
  canonical (`mulI_can_derives`) and represents this pair, `l⁺ + (u⁻ + v⁻) ≡ l⁻ + (u⁺ + v⁺)`.
  This follows, in each of the two cases of the sign of `x`, from the parts of the three
  products (`mulPartsLaw`, `mulPartsNegLaw`), from the representation
  `w⁺ + (y⁻ + z⁻) ≡ w⁻ + (y⁺ + z⁺)` of the sum (`normRepLaw`) multiplied by `|x|`
  (`umulCongrLaw`, `umulAddLaw`), and from congruence of addition.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula ArithVar PTK

/-! ### Validity of the eight laws (proved) -/

@[blueprint "lem:arith-mul-correct-completion"
  (statement := /-- The addition, multiplication and iterated-addition templates together with
    the truth-table template for iterated multiplication are correct (they satisfy I1). The
    laws of $\mathsf{Mul}$ for these templates are the laws for the completion by a dummy
    template. -/)]
theorem correct_mulTemplate :
    (⟨addTemplate, mulTemplate, sumTemplate, ArithTemplates.table.prod⟩ :
      ArithTemplates).Correct where
  val_add B _ σ := val_addTemplate B σ
  isCan_add B _ σ := isCan_addTemplate B σ
  val_mul B _ σ := val_mulTemplate B σ
  isCan_mul B _ σ := isCan_mulTemplate B σ
  val_sum m B _ σ := val_sumTemplate m B σ
  isCan_sum m B _ σ := isCan_sumTemplate m B σ
  val_prod := ArithTemplates.table_correct.val_prod
  isCan_prod := ArithTemplates.table_correct.isCan_prod

@[blueprint "lem:arith-mul-laws-valid"
  (statement := /-- \emph{The eight laws of the multiplication package are valid} for the
    templates $\mathsf{Add}_B$, $\mathsf{Sum}_{m,B}$, $\mathsf{Mul}_B$, for all $B\ge1$ (and
    $B'\ge B$): canonical output, padding, commutativity, associativity, one, distributivity,
    O1 and O4. (Consequences of I1.) -/)]
theorem mulLaws_valid {B : ℕ} (hB : 1 ≤ B) :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B).Valid ∧
    (∀ (B' : ℕ) (h : B ≤ B'),
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw B B'
        h).Valid) ∧
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B).Valid ∧
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B).Valid ∧
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B).Valid ∧
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B).Valid ∧
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B).Valid ∧
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw B).Valid :=
  ⟨correct_mulTemplate.mulCanLaw_valid hB,
    fun _ h => correct_mulTemplate.mulPaddingLaw_valid h hB,
    correct_mulTemplate.mulCommLaw_valid hB,
    correct_mulTemplate.mulAssocLaw_valid hB,
    correct_mulTemplate.mulOneLaw_valid hB,
    correct_mulTemplate.mulAddLaw_valid hB,
    correct_mulTemplate.sqNonnegLaw_valid hB,
    correct_mulTemplate.mulEqZeroLaw_valid hB⟩

/-! ### Auxiliary lemmas of the three laws -/

section MulPkgAux

variable {V : Type u}

/-! #### General helpers -/

-- GENERAL:
@[blueprint "aux:arithimpl-mulp-interface-eqseqs-symm"
  (statement := /-- \emph{Symmetry of the equality judgement:} if each sequent of
    $w\doteq w'$ is derivable, so is each sequent of $w'\doteq w$, within the same bounds (the
    two lists consist of the same sequents). -/)]
theorem mulPkg_interface_eqSeqs_symm {hyps : Set (Sequent V)} {d s B B' : ℕ}
    {w : Interface V B} {w' : Interface V B'} (h : DerivesEach hyps d s (w ≐ w')) :
    DerivesEach hyps d s (w' ≐ w) := by
  obtain ⟨hs, hm⟩ := h.of_interface_eqSeqs
  intro T hT
  rcases mem_interface_eqSeqs_iff.1 hT with hT | hT
  · exact hs.iffSeqs_symm T hT
  · rw [max_comm] at hT
    exact hm.eqSeqs_symm T hT

-- GENERAL:
@[blueprint "aux:arithimpl-mulp-magseq-high"
  (statement := /-- The magnitude sequence of a $B$-interface $x$ vanishes from $B$ on: for
    $a\ge B$ the sequents $|x|_i\Rightarrow$, $a\le i<n$, are initial sequents ($|x|_i$ is the
    formula $\bot$), derivable with depth $1$ and size $2$. -/)]
theorem mulPkg_magSeq_high_derivesEach {hyps : Set (Sequent V)} {B : ℕ} (x : Interface V B)
    {a : ℕ} (ha : B ≤ a) (n : ℕ) : DerivesEach hyps 1 2 (BitSeq.zeroSeqs (magSeq x) a n) :=
  DerivesEach.zeroSeqs fun i hi _ => by
    rw [magSeq_of_le x (ha.trans hi)]
    exact Derives.bot_nil

-- GENERAL:
@[blueprint "aux:arithimpl-mulp-or-mags"
  (statement := /-- \emph{Congruence of the disjunction of the magnitude bits.} Let $w$ be a
    $B$-interface and $w'$ a $B'$-interface of size $\le M$ and depth $\le e$, and $n\ge B$. If
    $|w|\equiv_n|w'|$ is derivable with depth $D\ge e+1$ and size $s$, then
    $\bigvee_iw_i\Rightarrow\bigvee_iw'_i$ is derivable with depth $D$ and size
    $n\cdot4\,(s+6M+4)+2M+1$ (disjunction left: every $w_i$ implies $|w'|_i$, which implies
    the disjunction of the bits of $w'$ or is the formula $\bot$). -/)]
theorem mulPkg_or_mags_derives {hyps : Set (Sequent V)} {B B' : ℕ} {w : Interface V B}
    {w' : Interface V B'} {n M e D s : ℕ} (hw : w.size ≤ M) (hw' : w'.size ≤ M)
    (hwd : w.depth ≤ e) (hwd' : w'.depth ≤ e) (hB : B ≤ n) (hD : e + 1 ≤ D)
    (h : DerivesEach hyps D s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)) :
    Derives hyps D (n * (4 * (s + (6 * M + 4))) + (2 * M + 1))
      ([Formula.or w.mags] ⟹ [Formula.or w'.mags]) := by
  have ho := size_depth_or_mags w
  have ho' := size_depth_or_mags w'
  refine Derives.orL_uniform (As := w.mags) (Γ := []) (Δ := [Formula.or w'.mags])
    (fun A hA => ?_) ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
    have h1 := (h.eqSeqs_bit (lt_of_lt_of_le i.isLt hB)).iff_mp
    rw [magSeq_of_lt w i.isLt] at h1
    exact h1.cut_append_le (Γ₁ := [w.mag i]) (Δ₁ := []) (Γ₂ := [])
      (Δ₂ := [Formula.or w'.mags]) (magSeq_or_derives hw' hwd' i).mono_depth
  · simpa [Interface.mags] using hB
  · seq_arith
  · seq_arith

-- GENERAL:
@[blueprint "aux:arithimpl-mulp-or-mags-iff"
  (statement := /-- For interfaces $w,w'$ of widths $\le n$, size $\le M$ and depth $\le e$:
    if $|w|\equiv_n|w'|$ is derivable with depth $D\ge e+1$ and size $s$, then
    $\bigvee_iw_i\Leftrightarrow\bigvee_iw'_i$ is derivable with depth $D$ and size
    $2\,(n\cdot4\,(s+6M+4)+2M+1)$. -/)]
theorem mulPkg_or_mags_iff {hyps : Set (Sequent V)} {B B' : ℕ} {w : Interface V B}
    {w' : Interface V B'} {n M e D s : ℕ} (hw : w.size ≤ M) (hw' : w'.size ≤ M)
    (hwd : w.depth ≤ e) (hwd' : w'.depth ≤ e) (hB : B ≤ n) (hB' : B' ≤ n) (hD : e + 1 ≤ D)
    (h : DerivesEach hyps D s (BitSeq.eqSeqs (magSeq w) (magSeq w') n)) :
    DerivesEach hyps D ((n * (4 * (s + (6 * M + 4))) + (2 * M + 1)) +
        (n * (4 * (s + (6 * M + 4))) + (2 * M + 1)))
      (Formula.iffSeqs (Formula.or w.mags) (Formula.or w'.mags)) :=
  DerivesEach.iffSeqs (mulPkg_or_mags_derives hw hw' hwd hwd' hB hD h)
    (mulPkg_or_mags_derives hw' hw hwd' hwd hB' hD h.eqSeqs_symm)

-- GENERAL:
@[blueprint "aux:arithimpl-mulp-magseq-zero-of-or"
  (statement := /-- For an interface $w$ of size $\le M$ and depth $\le e$: if
    $\bigvee_iw_i\Rightarrow$ is derivable with depth $D\ge e+1$ and size $s$, then every
    sequent $|w|_i\Rightarrow$ ($a\le i<n$) is derivable with depth $D$ and size
    $4\,(6M+4+s)$ (a cut with $|w|_i\Rightarrow\bigvee_jw_j$). -/)]
theorem mulPkg_magSeq_zero_of_or {hyps : Set (Sequent V)} {B : ℕ} {w : Interface V B}
    {M e D s : ℕ} (hw : w.size ≤ M) (hwd : w.depth ≤ e) (hD : e + 1 ≤ D)
    (h : Derives hyps D s ([Formula.or w.mags] ⟹ [])) (a n : ℕ) :
    DerivesEach hyps D (4 * (6 * M + 4 + s)) (BitSeq.zeroSeqs (magSeq w) a n) :=
  DerivesEach.zeroSeqs fun i _ _ =>
    (magSeq_or_derives hw hwd i).mono_depth.cut_append_le (Γ₁ := [magSeq w i]) (Δ₁ := [])
      (Γ₂ := []) (Δ₂ := []) h

-- GENERAL:
@[blueprint "aux:arithimpl-mulp-or-mags-zero"
  (statement := /-- For a $B$-interface $w$ of size $\le M$ and depth $\le e$ and $n\ge B$: if
    the sequents $|w|_i\Rightarrow$, $i<n$, are derivable with depth $D\ge e+1$ and size $s$,
    then $\bigvee_iw_i\Rightarrow$ is derivable with depth $D$ and size $n\,s+M+1$
    (disjunction left). -/)]
theorem mulPkg_or_mags_zero {hyps : Set (Sequent V)} {B : ℕ} {w : Interface V B}
    {n M e D s : ℕ} (hw : w.size ≤ M) (hwd : w.depth ≤ e) (hB : B ≤ n) (hD : e + 1 ≤ D)
    (h : DerivesEach hyps D s (BitSeq.zeroSeqs (magSeq w) 0 n)) :
    Derives hyps D (n * s + (M + 1)) ([Formula.or w.mags] ⟹ []) := by
  have ho := size_depth_or_mags w
  refine Derives.orL_uniform (As := w.mags) (Γ := []) (Δ := []) (fun A hA => ?_) ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA
    have h1 := h.zeroSeqs_bit (Nat.zero_le _) (lt_of_lt_of_le i.isLt hB)
    rwa [magSeq_of_lt w i.isLt] at h1
  · simpa [Interface.mags] using hB
  · seq_arith
  · seq_arith

/-! #### (ii) Sizes and depths of products -/

/-- The size bound of the bits `i < k` of an unsigned product `umul B X Y` with `B ≤ k`
partial products, for operands whose bits have size `≤ M`. -/
@[blueprint "aux:arithimpl-mulp-bitsize"
  (statement := /-- $\mathrm{mulBitSize}(k,M):=12\,(\ell\,(2\ell\,(2M+1)+4)+2)\,k^2$ with
    $\ell=k(2k+1)$: the bound for the size of the bits $i<n$ of $\mathrm{umul}_B(X,Y)$ for
    $B,n\le k$ and operands whose bits have size $\le M$ (the block length $b(B)$ satisfies
    $2^{b(B)}\le2B+2$). -/)]
def mulPkgBitSize (k M : ℕ) : ℕ :=
  12 * (k * (2 * k + 1) * (2 * (k * (2 * k + 1) * (2 * M + 1)) + 4) + 2) * k ^ 2

@[blueprint "aux:arithimpl-mulp-polybdd-bitsize"
  (statement := /-- $\mathrm{mulBitSize}$ is polynomially bounded. -/)]
theorem polyBdd_mulPkgBitSize : PolyBdd mulPkgBitSize := by
  unfold mulPkgBitSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) =>
    `(tactic| with_reducible apply PolyBdd.comp polyBdd_mulPkgBitSize)

/-- The size bound of a signed product `mulI x y` of two interfaces of width `B ≤ k` and size
`≤ M`. -/
@[blueprint "aux:arithimpl-mulp-isize"
  (statement := /-- $\mathrm{mulISize}(k,M):=4k\cdot12\,(\ell\,(2\ell\,(2M+1)+4)+2)\,(2k)^2+
    4M+7$ with $\ell=k(2k+1)$: the bound for the size of $\mathsf{Mul}(x,y)$ for
    $B$-interfaces $x,y$ of size $\le M$, $B\le k$. -/)]
def mulPkgISize (k M : ℕ) : ℕ :=
  4 * k * (12 * (k * (2 * k + 1) * (2 * (k * (2 * k + 1) * (2 * M + 1)) + 4) + 2) *
    (2 * k) ^ 2) + 4 * M + 7

-- HINT: [A] same shape as `polyBdd_mulPkgBitSize` above (unfold the definition of the size
-- HINT: function, then the tactic `poly_bdd`, which proves `PolyBdd fun n M => e` for an
-- HINT: expression `e` built from `n`, `M` and constants with `+`, `*` and `^`); here the
-- HINT: function is `mulPkgISize`. `PolyBdd f` means
-- HINT: `∃ c, ∀ n M, f n M ≤ c * ((n + 1) * (M + 1)) ^ c`.
@[blueprint "aux:arithimpl-mulp-polybdd-isize"
  (statement := /-- $\mathrm{mulISize}$ is polynomially bounded. -/)]
theorem polyBdd_mulPkgISize : PolyBdd mulPkgISize := by
  unfold mulPkgISize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) =>
    `(tactic| with_reducible apply PolyBdd.comp polyBdd_mulPkgISize)

-- GENERAL:
-- HINT: [C] no induction: a number is below its power of two, and the power of two of the block
-- HINT: length is small. `Nat.lt_two_pow_self : n < 2 ^ n` (the exponent `n` is implicit) at
-- HINT: `n := sumBlock B`, and `two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2`; the
-- HINT: rest is linear arithmetic with `2 ^ sumBlock B` as an atom.
@[blueprint "aux:arithimpl-mulp-sumblock-le"
  (statement := /-- The block length of $B$ numbers is at most $2B+1$:
    $b(B)<2^{b(B)}\le2B+2$. -/)]
theorem mulPkg_sumBlock_le (B : ℕ) : sumBlock B ≤ 2 * B + 1 := by
  have h1 : sumBlock B < 2 ^ sumBlock B := Nat.lt_two_pow_self
  have h2 : 2 ^ sumBlock B ≤ 2 * B + 2 := two_pow_sumBlock_le B
  omega

-- GENERAL:
-- HINT: [B] same shape as `sumRep_bounded_usumB` of `TC0SubExp/ArithImpl/SumLaws.lean`, which is
-- HINT:   theorem sumRep_bounded_usumB {b : ℕ} {Xs : List (BitSeq V)} {n M e : ℕ}
-- HINT:       (hX : ∀ Y ∈ Xs, BitSeq.Bounded Y (n + b) M e) (hlen : Xs.length ≤ n)
-- HINT:       (hb : 2 ^ b ≤ 2 * n + 2) :
-- HINT:       BitSeq.Bounded (usumB b Xs) n
-- HINT:         (12 * (n * (2 * n + 1) * (2 * (n * (2 * n + 1) * M) + 4) + 2) * n ^ 2)
-- HINT:         (e + 11) := by
-- HINT:     intro i hi
-- HINT:     refine ⟨?_, depth_usumB_le (fun X hXs k hk => (hX X hXs k hk).2) hi⟩
-- HINT:     have h1 := size_usumB_le (fun X hXs k hk => (hX X hXs k hk).1) hi
-- HINT:     have hl : Xs.length * (2 ^ b - 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul hlen (by omega)
-- HINT:     have h2 : Xs.length * (2 ^ b - 1) * M ≤ n * (2 * n + 1) * M :=
-- HINT:       Nat.mul_le_mul_right M hl
-- HINT:     have h3 : Xs.length * (2 ^ b - 1) * (2 * (Xs.length * (2 ^ b - 1) * M) + 4) ≤
-- HINT:         n * (2 * n + 1) * (2 * (n * (2 * n + 1) * M) + 4) := Nat.mul_le_mul hl (by omega)
-- HINT:     have h4 : (i + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hi 2
-- HINT:     exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega)) h4)
-- HINT: Here the sum is a product: `umul B X Y = umulB (sumBlock B) B X Y` by definition, and the
-- HINT: two bounds of `TC0SubExp/ArithImpl/MulSem.lean` are used instead of those of `usumB`:
-- HINT: `size_umulB_le (hX : ∀ j < B, (X j).size ≤ M) (hY : ∀ k < n + b, (Y k).size ≤ M)
-- HINT:   (hi : i < n) : (umulB b B X Y i).size ≤
-- HINT:   12 * (B * (2 ^ b - 1) * (2 * (B * (2 ^ b - 1) * (2 * M + 1)) + 4) + 1 + 1) *
-- HINT:     (i + 1) ^ 2`,
-- HINT: `depth_umulB_le (hX : ∀ j < B, (X j).depth ≤ e) (hY : ∀ k < n + b, (Y k).depth ≤ e)
-- HINT:   (hi : i < n) : (umulB b B X Y i).depth ≤ e + 12`.
-- HINT: What differs: the number of summands is `B ≤ k` and the horizon is `n ≤ k`; the block
-- HINT: length is `sumBlock B` with `two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2`,
-- HINT: so `B * (2 ^ sumBlock B - 1) ≤ k * (2 * k + 1)` and `(i + 1) ^ 2 ≤ k ^ 2`; the size of an
-- HINT: entry is `2 * M + 1` (inside `size_umulB_le`); unfold `mulPkgBitSize` first.
@[blueprint "aux:arithimpl-mulp-bounded-umul"
  (statement := /-- If $X$ is $(B,M,e)$-bounded, $Y$ is $(n+b(B),M,e)$-bounded and $B,n\le k$,
    then the unsigned product $\mathrm{umul}_B(X,Y)$ is
    $(n,\mathrm{mulBitSize}(k,M),e+12)$-bounded. -/)]
theorem mulPkg_bounded_umul {B : ℕ} {X Y : BitSeq V} {n k M e : ℕ} (hB : B ≤ k) (hn : n ≤ k)
    (hX : BitSeq.Bounded X B M e) (hY : BitSeq.Bounded Y (n + sumBlock B) M e) :
    BitSeq.Bounded (umul B X Y) n (mulPkgBitSize k M) (e + 12) := by
  intro i hi
  refine ⟨?_, ?_⟩
  · have h1 := size_umulB_le (b := sumBlock B) (B := B) (X := X) (Y := Y) (n := n) (M := M)
      (fun j _ => (hX j ‹j < B›).1) (fun k _ => (hY k ‹k < n + sumBlock B›).1) hi
    have hb : 2 ^ sumBlock B ≤ 2 * B + 2 := two_pow_sumBlock_le B
    have hBk : B * (2 ^ sumBlock B - 1) ≤ k * (2 * k + 1) := by
      have h1 : 2 ^ sumBlock B - 1 ≤ 2 * B + 1 := by omega
      calc B * (2 ^ sumBlock B - 1) ≤ B * (2 * B + 1) := Nat.mul_le_mul_left B h1
        _ ≤ k * (2 * k + 1) := by
            have : B * (2 * B + 1) ≤ k * (2 * k + 1) := by nlinarith
            exact this
    have h2 : B * (2 ^ sumBlock B - 1) * (2 * M + 1) ≤ k * (2 * k + 1) * (2 * M + 1) :=
      Nat.mul_le_mul_right _ hBk
    have h3 : B * (2 ^ sumBlock B - 1) * (2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4) ≤
        k * (2 * k + 1) * (2 * (k * (2 * k + 1) * (2 * M + 1)) + 4) :=
      Nat.mul_le_mul hBk (by nlinarith)
    have h4 : (i + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    refine h1.trans ?_
    unfold mulPkgBitSize
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by nlinarith)) h4
  · exact depth_umulB_le (b := sumBlock B) (B := B) (X := X) (Y := Y) (n := n) (e := e)
      (fun j _ => (hX j ‹j < B›).2) (fun k _ => (hY k ‹k < n + sumBlock B›).2) hi

-- GENERAL:
-- HINT: [B] the size part has the shape of `sumRep_bounded_usumB` of
-- HINT: `TC0SubExp/ArithImpl/SumLaws.lean` (a bound of the semantics module is enlarged factor by
-- HINT: factor), which is
-- HINT:   theorem sumRep_bounded_usumB {b : ℕ} {Xs : List (BitSeq V)} {n M e : ℕ}
-- HINT:       (hX : ∀ Y ∈ Xs, BitSeq.Bounded Y (n + b) M e) (hlen : Xs.length ≤ n)
-- HINT:       (hb : 2 ^ b ≤ 2 * n + 2) :
-- HINT:       BitSeq.Bounded (usumB b Xs) n
-- HINT:         (12 * (n * (2 * n + 1) * (2 * (n * (2 * n + 1) * M) + 4) + 2) * n ^ 2)
-- HINT:         (e + 11) := by
-- HINT:     intro i hi
-- HINT:     refine ⟨?_, depth_usumB_le (fun X hXs k hk => (hX X hXs k hk).2) hi⟩
-- HINT:     have h1 := size_usumB_le (fun X hXs k hk => (hX X hXs k hk).1) hi
-- HINT:     have hl : Xs.length * (2 ^ b - 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul hlen (by omega)
-- HINT:     have h2 : Xs.length * (2 ^ b - 1) * M ≤ n * (2 * n + 1) * M :=
-- HINT:       Nat.mul_le_mul_right M hl
-- HINT:     have h3 : Xs.length * (2 ^ b - 1) * (2 * (Xs.length * (2 ^ b - 1) * M) + 4) ≤
-- HINT:         n * (2 * n + 1) * (2 * (n * (2 * n + 1) * M) + 4) := Nat.mul_le_mul hl (by omega)
-- HINT:     have h4 : (i + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hi 2
-- HINT:     exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega)) h4)
-- HINT: Here the two bounds of `TC0SubExp/ArithImpl/MulSem.lean` for the interface `mulI x y` are
-- HINT: `depth_mulI_le (hx : x.depth ≤ e) (hy : y.depth ≤ e) : (mulI x y).depth ≤ e + 15` and
-- HINT: `size_mulI_le (hxs : x.sign.size ≤ M₀) (hxm : ∀ i : Fin B, (x.mag i).size ≤ M₀)
-- HINT:   (hys : y.sign.size ≤ M₀) (hym : ∀ i : Fin B, (y.mag i).size ≤ M₀) : (mulI x y).size ≤
-- HINT:   4 * B * (12 * (B * (2 ^ sumBlock B - 1) *
-- HINT:     (2 * (B * (2 ^ sumBlock B - 1) * (2 * M₀ + 1)) + 4) + 1 + 1) * (2 * B) ^ 2) +
-- HINT:     4 * M₀ + 7`;
-- HINT: its hypotheses come from `size_bits_le (x : Interface V B) :
-- HINT:   x.sign.size ≤ x.size ∧ ∀ i : Fin B, (x.mag i).size ≤ x.size`.
-- HINT: What differs: three factors are enlarged, `B * (2 ^ sumBlock B - 1) ≤ k * (2 * k + 1)`
-- HINT: (from `two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2` and `hk`),
-- HINT: `(2 * B) ^ 2 ≤ (2 * k) ^ 2` and `4 * B ≤ 4 * k`, and the two summands `4 * M + 7` stay
-- HINT: (`Nat.add_le_add_right`); unfold `mulPkgISize` first.
@[blueprint "aux:arithimpl-mulp-size-depth-muli"
  (statement := /-- For $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$ and $k\ge B$:
    $|\mathsf{Mul}(x,y)|\le\mathrm{mulISize}(k,M)$ and
    $\mathrm{dp}(\mathsf{Mul}(x,y))\le e+15$. -/)]
theorem mulPkg_size_depth_mulI {B : ℕ} {x y : Interface V B} {k M e : ℕ} (hk : B ≤ k)
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
    (mulI x y).size ≤ mulPkgISize k M ∧ (mulI x y).depth ≤ e + 15 := by
  obtain ⟨hxs, hxm⟩ := size_bits_le x
  obtain ⟨hys, hym⟩ := size_bits_le y
  refine ⟨?_, depth_mulI_le hxd hyd⟩
  refine (size_mulI_le (le_trans hxs hx) (fun i => le_trans (hxm i) hx)
    (le_trans hys hy) (fun i => le_trans (hym i) hy)).trans ?_
  unfold mulPkgISize
  have h1 : B * (2 ^ sumBlock B - 1) ≤ k * (2 * k + 1) := by
    have h2 : 2 ^ sumBlock B ≤ 2 * B + 2 := two_pow_sumBlock_le B
    have h3 : 2 ^ sumBlock B - 1 ≤ 2 * B + 1 := by omega
    calc B * (2 ^ sumBlock B - 1) ≤ B * (2 * B + 1) := Nat.mul_le_mul_left B h3
      _ ≤ k * (2 * k + 1) := by
        have : 2 * B + 1 ≤ 2 * k + 1 := by omega
        exact Nat.mul_le_mul hk this
  have h4 : (2 * B) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h5 : 4 * B ≤ 4 * k := by omega
  have h6 : B * (2 ^ sumBlock B - 1) * (2 * M + 1) ≤ k * (2 * k + 1) * (2 * M + 1) :=
    Nat.mul_le_mul_right _ h1
  have h7 : B * (2 ^ sumBlock B - 1) * (2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4) ≤
      k * (2 * k + 1) * (2 * (k * (2 * k + 1) * (2 * M + 1)) + 4) :=
    Nat.mul_le_mul h1 (by omega)
  have h8 : 12 * (B * (2 ^ sumBlock B - 1) *
      (2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4) + 1 + 1) * (2 * B) ^ 2 ≤
      12 * (k * (2 * k + 1) * (2 * (k * (2 * k + 1) * (2 * M + 1)) + 4) + 1 + 1) *
        (2 * k) ^ 2 := by
    apply Nat.mul_le_mul
    · exact Nat.mul_le_mul_left 12 (by omega)
    · exact h4
  calc 4 * B * (12 * (B * (2 ^ sumBlock B - 1) *
        (2 * (B * (2 ^ sumBlock B - 1) * (2 * M + 1)) + 4) + 1 + 1) * (2 * B) ^ 2) + 4 * M + 7
      ≤ 4 * k * (12 * (k * (2 * k + 1) *
        (2 * (k * (2 * k + 1) * (2 * M + 1)) + 4) + 1 + 1) * (2 * k) ^ 2) + 4 * M + 7 := by
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul h5 h8) _) _
    _ = 4 * k * (12 * (k * (2 * k + 1) * (2 * (k * (2 * k + 1) * (2 * M + 1)) + 4) + 2) *
        (2 * k) ^ 2) + 4 * M + 7 := by ring

-- GENERAL:
@[blueprint "aux:arithimpl-mulp-size-depth-pad"
  (statement := /-- For a $B$-interface $x$ of size $\le M$ and depth $\le e$, $e\ge1$, and
    $B\le B'$: $|\mathrm{pad}_{B'}x|\le M+(B'-B)$ and $\mathrm{dp}(\mathrm{pad}_{B'}x)\le e$
    (the new bits are the formula $\bot$ of size and depth $1$). -/)]
theorem mulPkg_size_depth_pad {B B' : ℕ} (x : Interface V B) (h : B ≤ B') {M e : ℕ}
    (hx : x.size ≤ M) (hxd : x.depth ≤ e) (he : 1 ≤ e) :
    (x.pad h).size ≤ M + (B' - B) ∧ (x.pad h).depth ≤ e := by
  have h1 := Interface.size_pad x h
  have h2 := Interface.depth_pad_le x h
  exact ⟨by omega, by omega⟩

-- GENERAL:
-- HINT: [C] the unfolding of two definitions at a position below the width; no induction.
-- HINT: `magSeq_of_lt (x : Interface V B) {i : ℕ} (h : i < B) : magSeq x i = x.mag ⟨i, h⟩` at the
-- HINT: interface `mulI x y` of width `2 * B`, and
-- HINT: `mag_mulI (x y : Interface V B) (i : Fin (2 * B)) :
-- HINT:   (mulI x y).mag i = umul B (magSeq x) (magSeq y) i` (which holds by `rfl`).
@[blueprint "aux:arithimpl-mulp-magseq-muli-lt"
  (statement := /-- For $i<2B$ the bit $i$ of the magnitude sequence of $\mathsf{Mul}(x,y)$ is
    the formula $\mathrm{umul}_B(|x|,|y|)_i$. -/)]
theorem mulPkg_magSeq_mulI_of_lt {B : ℕ} (x y : Interface V B) {i : ℕ} (hi : i < 2 * B) :
    magSeq (mulI x y) i = umul B (magSeq x) (magSeq y) i := by
  rw [magSeq_of_lt (mulI x y) hi, mag_mulI]

end MulPkgAux

/-! ### Commutativity -/

section MulComm

variable {V : Type u}

/-- The sign bits of the two sides of commutativity: with equivalent disjunctions `o`, `o'` of
the magnitude bits, `(s ⊕ t) ∧ o ⟺ (t ⊕ s) ∧ o'`. -/
@[blueprint "aux:arithimpl-mulp-commsignlaw"
  (statement := /-- The law $o\Leftrightarrow o'\vdash(s\oplus t)\wedge o\Leftrightarrow
    (t\oplus s)\wedge o'$ over four formulas ($s,t$: the sign bits of the factors; $o,o'$: the
    disjunctions of the magnitude bits of the two products). -/)]
def mulCommSignLaw (s t o o' : Formula V) : Law V where
  hyps := Formula.iffSeqs o o'
  concl := Formula.iffSeqs (Formula.and [bxor s t, o]) (Formula.and [bxor t s, o'])

@[blueprint "aux:arithimpl-mulp-commsignlaw-valid"
  (statement := /-- The law of the sign bits of commutativity is valid over four atoms. -/)]
theorem mulCommSignLaw_valid :
    (mulCommSignLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-mulp-commsignlaw-subst"
  (statement := /-- The law of the sign bits of commutativity at the formulas $s,t,o,o'$ is the
    instance of the abstract law. -/)]
theorem mulCommSignLaw_subst (s t o o' : Formula V) :
    (mulCommSignLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![s, t, o, o'] =
      mulCommSignLaw s t o o' := rfl

@[blueprint "aux:arithimpl-mulp-comm-sign-atoms"
  (statement := /-- For $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$ and interfaces
    $u,v$ (of any widths) of size $\le M$ and depth $\le e$: the four formulas $x^\pm$,
    $y^\pm$, $\bigvee_iu_i$, $\bigvee_iv_i$ have size $\le M$ and depth $\le e+1$. -/)]
theorem mulComm_sign_atoms {B W W' : ℕ} {x y : Interface V B} {u : Interface V W}
    {v : Interface V W'} {M e : ℕ} (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e)
    (hyd : y.depth ≤ e) (hu : u.size ≤ M) (hv : v.size ≤ M) (hud : u.depth ≤ e)
    (hvd : v.depth ≤ e) :
    ∀ a, (![x.sign, y.sign, Formula.or u.mags, Formula.or v.mags] a).size ≤ M ∧
      (![x.sign, y.sign, Formula.or u.mags, Formula.or v.mags] a).depth ≤ e + 1 :=
  bdd_vecCons (bdd_mono (size_depth_sign_le hx hxd)) <|
    bdd_vecCons (bdd_mono (size_depth_sign_le hy hyd)) <|
    bdd_vecCons (bdd_mono (size_depth_or_mags u)) <|
    bdd_vecCons (bdd_mono (size_depth_or_mags v)) bdd_vecEmpty

@[blueprint "aux:arithimpl-mulp-length-umulcomm-hyps"
  (statement := /-- The law of unsigned commutativity at the horizon $n$ has at most $2n$
    hypothesis sequents. -/)]
theorem mulComm_length_umulCommLaw_hyps (b b' B B' : ℕ) (X Y : BitSeq V) (n : ℕ) :
    (umulCommLaw b b' B B' X Y n).hyps.length ≤ 2 * n := by
  simp only [umulCommLaw, List.length_append, BitSeq.length_zeroSeqs]
  omega

-- HINT: [C] a pure inequality over `ℕ` with powers of two; no induction.
-- HINT: `two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2` at `m := B`; then linear
-- HINT: arithmetic with `2 ^ sumBlock B` as an atom
-- HINT: (`2 * B + 2 * B + 2 * (2 * B + 2) = 8 * B + 4`).
@[blueprint "aux:arithimpl-mulp-comm-horizon"
  (statement := /-- $2B+B+B+2^{b(B)}+2^{b(B)}\le8B+4$ (the base of the size of unsigned
    commutativity for two products with $B$ partial products at the horizon $2B$). -/)]
theorem mulComm_horizon_le (B : ℕ) :
    2 * B + B + B + 2 ^ sumBlock B + 2 ^ sumBlock B ≤ 8 * B + 4 := by
  have h := two_pow_sumBlock_le B
  omega

end MulComm

-- PROOF. `u := mulI x y`, `v := mulI y x`, both of width `2 B`; `b := sumBlock B`.
-- 1. `umul B |x| |y| ≡_{2 B} umul B |y| |x|`: `umulCommLaw_derivable b b B B` at
--    `(magSeq x, magSeq y)` and the horizon `2 B`; its hypotheses `magSeq x i ⟹`,
--    `magSeq y i ⟹` (`B ≤ i < 2 B`) hold because these bits are the formula `⊥`
--    (`mulPkg_magSeq_high_derivesEach`). Below `2 B` these are the magnitude sequents of
--    `u ≐ v` (`mulPkg_magSeq_mulI_of_lt`, `DerivesEach.interface_eqSeqs`).
-- 2. The sign sequents: `N_u ⟺ N_v` for the two disjunctions of magnitude bits (from 1:
--    `mulPkg_or_mags_iff`), and the valid law over four atoms `mulCommSignLaw`,
--    `o ⟺ o' ⊢ and [bxor s t, o] ⟺ and [bxor t s, o']`.
-- Depth: `umulCommLaw` at operands of depth `≤ e + 1` (`e + 71`); the sign law at atoms of
-- depth `≤ e + 16` (`e + 22`).
@[blueprint "aux:arithimpl-mul-muli-comm"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y$ of size $\le M$ and depth
    $\le e$ and every $\mathcal H$: each sequent of $\mathsf{Mul}(x,y)\doteq\mathsf{Mul}(y,x)$
    is derivable from $\mathcal H$ with depth $e+74$ and size $c\,((B+1)(M+1))^c$. -/)]
theorem mulI_comm_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y : Interface V B) (M e : ℕ), x.size ≤ M → y.size ≤ M → x.depth ≤ e → y.depth ≤ e →
    DerivesEach hyps (e + 74) (c * ((B + 1) * (M + 1)) ^ c) (mulI x y ≐ mulI y x) := by
  obtain ⟨c₁, h₁⟩ := umulCommLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y M e hx hy hxd hyd =>
    DerivesEach.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- Notation: $u=\mathsf{Mul}(x,y)$, $v=\mathsf{Mul}(y,x)$ (width $2B$, size
    $\le\mathrm{mulISize}(B,M)$, depth $\le e+15$); the magnitude sequences $|x|,|y|$ are
    bounded at every position (size $\le M+1$, depth $\le e+1$). -/
    have hb1 := one_le_sumBlock B
    have hb2 := le_two_pow_sumBlock B
    have hX := magSeq_bounded hx hxd (B + B + 2 * B + 2 * sumBlock B + 2 * sumBlock B)
    have hY := magSeq_bounded hy hyd (B + B + 2 * B + 2 * sumBlock B + 2 * sumBlock B)
    have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
    have hv := mulPkg_size_depth_mulI (k := B) le_rfl hy hx hyd hxd
    /-- Step 1: unsigned commutativity at $(|x|,|y|)$ and the horizon $2B$; its hypotheses
    $|x|_i\Rightarrow$, $|y|_i\Rightarrow$ ($B\le i<2B$) are initial sequents. -/
    have key : DerivesEach hyps (e + 74) _
        (BitSeq.eqSeqs (umul B (magSeq x) (magSeq y)) (umul B (magSeq y) (magSeq x)) (2 * B)) :=
      ((h₁ (sumBlock B) (sumBlock B) B B (magSeq x) (magSeq y) (2 * B) (M + 1) (e + 1) hb1 hb1
        hb2 hb2 hX hY).of_le le_rfl
          (polyBound_mono (n' := 8 * B + 4) (mulComm_horizon_le B) le_rfl)).apply
        (r := 2 * (2 * B)) (by omega) (mulComm_length_umulCommLaw_hyps _ _ _ _ _ _ _)
        (((mulPkg_magSeq_high_derivesEach x le_rfl (2 * B)).append
          (mulPkg_magSeq_high_derivesEach y le_rfl (2 * B))).mono_depth (d' := e + 74))
    /-- The magnitude sequents of $u\doteq v$: below $2B$ the magnitude bits of the products
    are the bits of the unsigned products. -/
    have hmag : DerivesEach hyps (e + 74) _
        (BitSeq.eqSeqs (magSeq (mulI x y)) (magSeq (mulI y x)) (2 * B)) :=
      key.eqSeqs_congr (fun i hi => (mulPkg_magSeq_mulI_of_lt x y hi).symm)
        (fun i hi => (mulPkg_magSeq_mulI_of_lt y x hi).symm)
    /-- Step 2, the sign sequents: the disjunctions of the magnitude bits are equivalent, and
    $\oplus$ is commutative. -/
    have hor := mulPkg_or_mags_iff hu.1 hv.1 hu.2 hv.2 le_rfl le_rfl (by omega) hmag
    have hsign : DerivesEach hyps (e + 74) _
        (Formula.iffSeqs (mulI x y).sign (mulI y x).sign) :=
      Law.step_of_abstract _ mulCommSignLaw_valid (k := 6) (by decide) _
        (mulCommSignLaw_subst x.sign y.sign (Formula.or (mulI x y).mags)
          (Formula.or (mulI y x).mags))
        (mulComm_sign_atoms (M := M + mulPkgISize B M) (e := e + 15) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hu.2 hv.2)
        (by omega) hor
    have fin : DerivesEach hyps (e + 74) _ (mulI x y ≐ mulI y x) :=
      DerivesEach.interface_eqSeqs hsign (hmag.eqSeqs_mono (by omega))
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mul-mulcomm-concl"
  (statement := /-- The conclusions of the commutativity law for the multiplication template
    are the sequents of $\mathsf{Mul}(x,y)\doteq\mathsf{Mul}(y,x)$ for the formal inputs. -/)]
theorem mulCommLaw_concl (B : ℕ) :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B).concl =
      (mulI (input 0 : Interface (ArithVar 2 B) B) (input 1) ≐ mulI (input 1) (input 0)) := by
  rw [← mulOf_eq_mulI addTemplate sumTemplate, ← mulOf_eq_mulI addTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-mul-comm-derivable"
  (statement := /-- \emph{I3 for multiplication (commutativity).} There is $c$ such that for
    every $B\ge1$ the law $\vdash\mathsf{Mul}(x,y)\doteq\mathsf{Mul}(y,x)$ for the
    multiplication template is derivable with depth $d_0=120$ and size $c\,B^c$. -/)]
theorem mulCommLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B).Derivable
      mulD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_comm_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The formal inputs have size $B+1$ and depth $0$: depth $74\le d_0$. -/
    have key := h₁
      {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw
        B).hyps}
      (input 0) (input 1) (B + 1) 0 (depth_size_input 0).2.le (depth_size_input 1).2.le
      (depth_size_input 0).1.le (depth_size_input 1).1.le
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
      (mulCommLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! ### Associativity -/

section MulAssoc

variable {V : Type u}

/-- The sign bits of the two sides of associativity when both inner products are not zero:
with `o₁`, `o₂` the disjunctions of the magnitude bits of the inner products and `o`, `o'` those
of the two sides, `((s ⊕ t) ∧ o₁ ⊕ r) ∧ o ⟺ (s ⊕ (t ⊕ r) ∧ o₂) ∧ o'`. -/
@[blueprint "aux:arithimpl-mulp-assocsignlaw"
  (statement := /-- The law $(\Rightarrow o_1),\ (\Rightarrow o_2),\ o\Leftrightarrow o'\vdash
    (((s\oplus t)\wedge o_1)\oplus r)\wedge o\Leftrightarrow
    (s\oplus((t\oplus r)\wedge o_2))\wedge o'$ over seven formulas ($s,t,r$: the sign bits of
    the three factors; $o_1,o_2$: the disjunctions of the magnitude bits of the two inner
    products; $o,o'$: those of the two sides). -/)]
def mulAssocSignLaw (s t r o₁ o₂ o o' : Formula V) : Law V where
  hyps := [[] ⟹ [o₁], [] ⟹ [o₂]] ++ Formula.iffSeqs o o'
  concl := Formula.iffSeqs (Formula.and [bxor (Formula.and [bxor s t, o₁]) r, o])
    (Formula.and [bxor s (Formula.and [bxor t r, o₂]), o'])

/-- The sign bits of the two sides of associativity when both sides are zero: both sign bits
are false. -/
@[blueprint "aux:arithimpl-mulp-assoczerolaw"
  (statement := /-- The law $(o\Rightarrow),\ (o'\Rightarrow)\vdash
    (((s\oplus t)\wedge o_1)\oplus r)\wedge o\Leftrightarrow
    (s\oplus((t\oplus r)\wedge o_2))\wedge o'$ over seven formulas: if the magnitudes of both
    sides vanish, both sign bits are false. -/)]
def mulAssocZeroLaw (s t r o₁ o₂ o o' : Formula V) : Law V where
  hyps := [[o] ⟹ [], [o'] ⟹ []]
  concl := Formula.iffSeqs (Formula.and [bxor (Formula.and [bxor s t, o₁]) r, o])
    (Formula.and [bxor s (Formula.and [bxor t r, o₂]), o'])

@[blueprint "aux:arithimpl-mulp-assocsignlaw-valid"
  (statement := /-- The law of the sign bits of associativity (inner products not zero) is
    valid over seven atoms. -/)]
theorem mulAssocSignLaw_valid :
    (mulAssocSignLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mulp-assoczerolaw-valid"
  (statement := /-- The law of the sign bits of associativity (both sides zero) is valid over
    seven atoms. -/)]
theorem mulAssocZeroLaw_valid :
    (mulAssocZeroLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-mulp-assocsignlaw-subst"
  (statement := /-- The law of the sign bits of associativity (inner products not zero) at
    seven formulas is the instance of the abstract law. -/)]
theorem mulAssocSignLaw_subst (s t r o₁ o₂ o o' : Formula V) :
    (mulAssocSignLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).subst ![s, t, r, o₁, o₂, o, o'] = mulAssocSignLaw s t r o₁ o₂ o o' := rfl

@[blueprint "aux:arithimpl-mulp-assoczerolaw-subst"
  (statement := /-- The law of the sign bits of associativity (both sides zero) at seven
    formulas is the instance of the abstract law. -/)]
theorem mulAssocZeroLaw_subst (s t r o₁ o₂ o o' : Formula V) :
    (mulAssocZeroLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) :
      Law (Fin 7)).subst ![s, t, r, o₁, o₂, o, o'] = mulAssocZeroLaw s t r o₁ o₂ o o' := rfl

-- HINT: [A] same shape as `mulComm_sign_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has seven entries: the
-- HINT: three sign bits `x.sign`, `y.sign`, `z.sign` and the four disjunctions of the magnitude
-- HINT: bits of `u`, `v`, `l`, `r`.
-- HINT: `size_depth_sign_le (hM : x.size ≤ M) (he : x.depth ≤ e) :
-- HINT:   x.sign.size ≤ M ∧ x.sign.depth ≤ e`;
-- HINT: `size_depth_or_mags (x : Interface V B) :
-- HINT:   (Formula.or x.mags).size ≤ x.size ∧ (Formula.or x.mags).depth ≤ x.depth + 1`;
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) (hM : M ≤ M' := by omega)
-- HINT:   (he : e ≤ e' := by omega) : A.size ≤ M' ∧ A.depth ≤ e'` (the two side conditions are
-- HINT: closed by `omega` from the hypotheses in the context).
@[blueprint "aux:arithimpl-mulp-assoc-sign-atoms"
  (statement := /-- For $B$-interfaces $x,y,z$ and interfaces $u,v,l,r$ (of any widths), all
    of size $\le M$ and depth $\le e$: the seven formulas $x^\pm$, $y^\pm$, $z^\pm$,
    $\bigvee_iu_i$, $\bigvee_iv_i$, $\bigvee_il_i$, $\bigvee_ir_i$ have size $\le M$ and depth
    $\le e+1$. -/)]
theorem mulAssoc_sign_atoms {B W₁ W₂ W₃ W₄ : ℕ} {x y z : Interface V B} {u : Interface V W₁}
    {v : Interface V W₂} {l : Interface V W₃} {r : Interface V W₄} {M e : ℕ}
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hz : z.size ≤ M) (hxd : x.depth ≤ e)
    (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) (hu : u.size ≤ M) (hv : v.size ≤ M)
    (hl : l.size ≤ M) (hr : r.size ≤ M) (hud : u.depth ≤ e) (hvd : v.depth ≤ e)
    (hld : l.depth ≤ e) (hrd : r.depth ≤ e) :
    ∀ a, (![x.sign, y.sign, z.sign, Formula.or u.mags, Formula.or v.mags, Formula.or l.mags,
        Formula.or r.mags] a).size ≤ M ∧
      (![x.sign, y.sign, z.sign, Formula.or u.mags, Formula.or v.mags, Formula.or l.mags,
        Formula.or r.mags] a).depth ≤ e + 1 := by
  intro a
  fin_cases a <;>
    simp only [Matrix.vecCons, Matrix.vecEmpty,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    first
      | exact bdd_mono (size_depth_sign_le hx hxd)
      | exact bdd_mono (size_depth_sign_le hy hyd)
      | exact bdd_mono (size_depth_sign_le hz hzd)
      | exact bdd_mono (size_depth_or_mags u)
      | exact bdd_mono (size_depth_or_mags v)
      | exact bdd_mono (size_depth_or_mags l)
      | exact bdd_mono (size_depth_or_mags r)

@[blueprint "aux:arithimpl-mulp-assoc-size-depth-left"
  (statement := /-- For $B$-interfaces $x,y,z$ of size $\le M$ and depth $\le e$: the left side
    $\mathsf{Mul}(\mathrm{pad}\,\mathsf{Mul}(x,y),\mathrm{pad}\,z)$ of associativity has size
    $\le\mathrm{mulISize}(2B,\ \mathrm{mulISize}(B,M)+M+B)$ and depth $\le e+30$. -/)]
theorem mulAssoc_size_depth_left {B : ℕ} {x y z : Interface V B} {M e : ℕ} (hx : x.size ≤ M)
    (hy : y.size ≤ M) (hz : z.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e)
    (hzd : z.depth ≤ e) :
    (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).size ≤
        mulPkgISize (2 * B) (mulPkgISize B M + M + B) ∧
      (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).depth ≤
        e + 15 + 15 := by
  have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
  have h1 := mulPkg_size_depth_pad (mulI x y) (le_max_left (2 * B) B) hu.1 hu.2 (by omega)
  have h2 := mulPkg_size_depth_pad z (le_max_right (2 * B) B) hz
    (hzd.trans (by omega : e ≤ e + 15)) (by omega)
  exact mulPkg_size_depth_mulI (k := 2 * B) (by omega) (h1.1.trans (by omega))
    (h2.1.trans (by omega)) h1.2 h2.2

-- HINT: [A] same shape as `mulAssoc_size_depth_left` above (the bounds of the inner product
-- HINT: from `mulPkg_size_depth_mulI` at `k := B`, the bounds of the two padded operands from
-- HINT: `mulPkg_size_depth_pad`, then `mulPkg_size_depth_mulI` at `k := 2 * B`); here the inner
-- HINT: product `mulI y z` is the second operand and `x` the first, and the widths are
-- HINT: `max B (2 * B)`: the padded `x` has size `≤ M + (max B (2 * B) - B)` and the padded
-- HINT: product size `≤ mulPkgISize B M + (max B (2 * B) - 2 * B)`, both
-- HINT: `≤ mulPkgISize B M + M + B` by `omega`.
-- HINT: `mulPkg_size_depth_mulI (hk : B ≤ k) (hx : x.size ≤ M) (hy : y.size ≤ M)
-- HINT:   (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
-- HINT:   (mulI x y).size ≤ mulPkgISize k M ∧ (mulI x y).depth ≤ e + 15`;
-- HINT: `mulPkg_size_depth_pad (x : Interface V B) (h : B ≤ B') (hx : x.size ≤ M)
-- HINT:   (hxd : x.depth ≤ e) (he : 1 ≤ e) : (x.pad h).size ≤ M + (B' - B) ∧ (x.pad h).depth ≤ e`.
@[blueprint "aux:arithimpl-mulp-assoc-size-depth-right"
  (statement := /-- For $B$-interfaces $x,y,z$ of size $\le M$ and depth $\le e$: the right
    side $\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Mul}(y,z))$ of associativity has
    size $\le\mathrm{mulISize}(2B,\ \mathrm{mulISize}(B,M)+M+B)$ and depth $\le e+30$. -/)]
theorem mulAssoc_size_depth_right {B : ℕ} {x y z : Interface V B} {M e : ℕ} (hx : x.size ≤ M)
    (hy : y.size ≤ M) (hz : z.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e)
    (hzd : z.depth ≤ e) :
    (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))).size ≤
        mulPkgISize (2 * B) (mulPkgISize B M + M + B) ∧
      (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))).depth ≤
        e + 15 + 15 := by
  have hv := mulPkg_size_depth_mulI (k := B) le_rfl hy hz hyd hzd
  have h1 := mulPkg_size_depth_pad x (le_max_left B (2 * B)) hx
    (hxd.trans (by omega : e ≤ e + 15)) (by omega)
  have h2 := mulPkg_size_depth_pad (mulI y z) (le_max_right B (2 * B)) hv.1 hv.2 (by omega)
  exact mulPkg_size_depth_mulI (k := 2 * B) (by omega) (h1.1.trans (by omega))
    (h2.1.trans (by omega)) h1.2 h2.2

-- HINT: [C] the unfolding of definitions at a position, and the rewriting of a number; no
-- HINT: induction. The interface on the left has the width `2 * max (2 * B) B`, and
-- HINT: `i < 2 * max (2 * B) B` follows from `hi` by `omega`. Use
-- HINT: `mulPkg_magSeq_mulI_of_lt (x y : Interface V B) (hi : i < 2 * B) :
-- HINT:   magSeq (mulI x y) i = umul B (magSeq x) (magSeq y) i` at the two padded operands, then
-- HINT: `magSeq_pad (x : Interface V B) (h : B ≤ B') : magSeq (x.pad h) = magSeq x` twice; after
-- HINT: that the number `max (2 * B) B` occurs only as the first argument of `umul` (not in a
-- HINT: type any more) and can be rewritten with `(by omega : max (2 * B) B = B + B)`.
@[blueprint "aux:arithimpl-mulp-assoc-magseq-left"
  (statement := /-- For $i<4B$ the bit $i$ of the magnitude sequence of the left side
    $\mathsf{Mul}(\mathrm{pad}\,u,\mathrm{pad}\,z)$ of associativity, $u=\mathsf{Mul}(x,y)$, is
    the formula $\mathrm{umul}_{B+B}(|u|,|z|)_i$ (padding does not change the magnitude
    sequences, and the width $\max(2B,B)$ is $B+B$). -/)]
theorem mulAssoc_magSeq_left {B : ℕ} (x y z : Interface V B) {i : ℕ} (hi : i < 4 * B) :
    magSeq (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))) i =
      umul (B + B) (magSeq (mulI x y)) (magSeq z) i := by
  have hi' : i < 2 * max (2 * B) B := by omega
  rw [mulPkg_magSeq_mulI_of_lt _ _ hi']
  rw [magSeq_pad, magSeq_pad]
  congr 1
  omega

-- HINT: [C] the unfolding of definitions at a position, and the rewriting of a number; no
-- HINT: induction. The interface on the left has the width `2 * max B (2 * B)`, and
-- HINT: `i < 2 * max B (2 * B)` follows from `hi` by `omega`. Use
-- HINT: `mulPkg_magSeq_mulI_of_lt (x y : Interface V B) (hi : i < 2 * B) :
-- HINT:   magSeq (mulI x y) i = umul B (magSeq x) (magSeq y) i` at the two padded operands, then
-- HINT: `magSeq_pad (x : Interface V B) (h : B ≤ B') : magSeq (x.pad h) = magSeq x` twice; after
-- HINT: that the number `max B (2 * B)` occurs only as the first argument of `umul` (not in a
-- HINT: type any more) and can be rewritten with `(by omega : max B (2 * B) = B + B)`.
@[blueprint "aux:arithimpl-mulp-assoc-magseq-right"
  (statement := /-- For $i<4B$ the bit $i$ of the magnitude sequence of the right side
    $\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,v)$ of associativity, $v=\mathsf{Mul}(y,z)$, is
    the formula $\mathrm{umul}_{B+B}(|x|,|v|)_i$. -/)]
theorem mulAssoc_magSeq_right {B : ℕ} (x y z : Interface V B) {i : ℕ} (hi : i < 4 * B) :
    magSeq (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))) i =
      umul (B + B) (magSeq x) (magSeq (mulI y z)) i := by
  have hi' : i < 2 * max B (2 * B) := by omega
  rw [mulPkg_magSeq_mulI_of_lt _ _ hi']
  rw [magSeq_pad, magSeq_pad]
  congr 1
  omega

-- HINT: [A] same shape as `mulComm_length_umulCommLaw_hyps` above (unfold the law, the lengths
-- HINT: of the lists by `simp only`, then `omega`); here the hypotheses are
-- HINT: `BitSeq.eqSeqs X X' B ++ BitSeq.eqSeqs Y Y' n`, of lengths `2 * B` and `2 * n`.
-- HINT: `BitSeq.length_eqSeqs (X Y : BitSeq V) (n : ℕ) : (BitSeq.eqSeqs X Y n).length = 2 * n`;
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-mulp-length-umulcongr-hyps"
  (statement := /-- The congruence law of the unsigned product with $B$ partial products at
    the horizon $n$ has at most $2B+2n$ hypothesis sequents. -/)]
theorem mulAssoc_length_umulCongrLaw_hyps (b B : ℕ) (X X' Y Y' : BitSeq V) (n : ℕ) :
    (umulCongrLaw b B X X' Y Y' n).hyps.length ≤ 2 * B + 2 * n := by
  unfold umulCongrLaw
  simp only [List.length_append, BitSeq.length_eqSeqs]
  omega

-- HINT: [A] same shape as `mulComm_length_umulCommLaw_hyps` above (unfold the law, the length
-- HINT: of the list by `simp only`, then `omega`); here the law is `umulAssocLaw`, with the
-- HINT: hypotheses `BitSeq.zeroSeqs Y B₂ n`, of length `n - B₂`.
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-mulp-length-umulassoc-hyps"
  (statement := /-- The law of unsigned associativity at the horizon $n$ has at most $n$
    hypothesis sequents. -/)]
theorem mulAssoc_length_umulAssocLaw_hyps (b₁ b₂ b₃ B₁ B₂ : ℕ) (X Y Z : BitSeq V) (n : ℕ) :
    (umulAssocLaw b₁ b₂ b₃ B₁ B₂ X Y Z n).hyps.length ≤ n := by
  unfold umulAssocLaw
  simp only [BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `mulComm_length_umulCommLaw_hyps` above (unfold the law, the length
-- HINT: of the list by `simp only`, then `omega`); here the law is `umulHighLaw`, with the
-- HINT: hypotheses `BitSeq.zeroSeqs Y B' n`, of length `n - B'`.
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-mulp-length-umulhigh-hyps"
  (statement := /-- The law of the exact width of the unsigned product at the horizon $n$ has
    at most $n$ hypothesis sequents. -/)]
theorem mulAssoc_length_umulHighLaw_hyps (b B : ℕ) (X Y : BitSeq V) (B' n : ℕ) :
    (umulHighLaw b B X Y B' n).hyps.length ≤ n := by
  simp only [umulHighLaw, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `mulComm_length_umulCommLaw_hyps` above (unfold the law, the length
-- HINT: of the list by `simp only`, then `omega`); here the law is `umulWidthLaw`, with the
-- HINT: hypotheses `BitSeq.zeroSeqs X B B'`, of length `B' - B`.
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-mulp-length-umulwidth-hyps"
  (statement := /-- The law of the number of partial products (from $B'$ down to $B$) has at
    most $B'$ hypothesis sequents. -/)]
theorem mulAssoc_length_umulWidthLaw_hyps (b b' B B' : ℕ) (X Y : BitSeq V) (n : ℕ) :
    (umulWidthLaw b b' B B' X Y n).hyps.length ≤ B' := by
  unfold umulWidthLaw
  simp only [BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `mulComm_length_umulCommLaw_hyps` above (unfold the two laws, the
-- HINT: lengths of the lists by `simp only`, then `omega` for each of the two parts); here the
-- HINT: laws are `umulZeroLeftLaw`, with the hypotheses `BitSeq.zeroSeqs X 0 B` (length `B`),
-- HINT: and `umulZeroRightLaw`, with the hypotheses `BitSeq.zeroSeqs Y 0 n` (length `n`).
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-mulp-length-umulzero-hyps"
  (statement := /-- The zero laws of the unsigned product with $B$ partial products at the
    horizon $n$ have at most $B$ (zero on the left) and at most $n$ (zero on the right)
    hypothesis sequents. -/)]
theorem mulAssoc_length_umulZeroLaw_hyps (b B : ℕ) (X Y : BitSeq V) (n : ℕ) :
    (umulZeroLeftLaw b B X Y n).hyps.length ≤ B ∧
      (umulZeroRightLaw b B X Y n).hyps.length ≤ n := by
  constructor
  · unfold umulZeroLeftLaw
    simp only [BitSeq.length_zeroSeqs]
    omega
  · unfold umulZeroRightLaw
    simp only [BitSeq.length_zeroSeqs]
    omega

end MulAssoc

@[blueprint "aux:arithimpl-mulp-assoc-mag"
  (statement := /-- \emph{The magnitudes of the two sides of associativity.} There is $c$ such
    that for $B$-interfaces $x,y,z$ of size $\le M$ and depth $\le e$ and every $\mathcal H$:
    $|L|\equiv_{4B}|R|$ for the two sides
    $L=\mathsf{Mul}(\mathrm{pad}\,\mathsf{Mul}(x,y),\mathrm{pad}\,z)$,
    $R=\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Mul}(y,z))$ is derivable from
    $\mathcal H$ with depth $e+85$ and size $c\,((B+1)(M+1))^c$ (congruence, unsigned
    associativity, congruence with the exact width, the number of partial products). -/)]
theorem mulAssoc_mag_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y z : Interface V B) (M e : ℕ), x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → z.depth ≤ e →
    DerivesEach hyps (e + 85) (c * ((B + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs
        (magSeq (mulI ((mulI x y).pad (le_max_left (2 * B) B))
          (z.pad (le_max_right (2 * B) B))))
        (magSeq (mulI (x.pad (le_max_left B (2 * B)))
          ((mulI y z).pad (le_max_right B (2 * B))))) (4 * B)) := by
  obtain ⟨c₁, h₁⟩ := umulAssocLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := umulCongrLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := umulHighLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := umulWidthLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y z M e hx hy hz hxd hyd
    hzd => DerivesEach.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- Notation: $u=\mathsf{Mul}(x,y)$, $v=\mathsf{Mul}(y,z)$ (width $2B$, depth $\le e+15$);
    $b=b(B)$, $b'=b(B+B)$; the horizon is $n=4B$. All operands of the unsigned laws except
    those of associativity have size $\le K$ and depth $\le e+16$. -/
    have hb1 := one_le_sumBlock B
    have hb2 := le_two_pow_sumBlock B
    have hb3 := two_pow_sumBlock_le B
    have hb1' := one_le_sumBlock (B + B)
    have hb2' := le_two_pow_sumBlock (B + B)
    have hb3' := two_pow_sumBlock_le (B + B)
    have hbl := mulPkg_sumBlock_le B
    have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
    have hv := mulPkg_size_depth_mulI (k := B) le_rfl hy hz hyd hzd
    obtain ⟨K, hK⟩ : ∃ K, K = M + 1 + (mulPkgISize B M + 1) +
        mulPkgBitSize (8 * B + 2) (M + 1) := ⟨_, rfl⟩
    have bX : ∀ k, BitSeq.Bounded (magSeq x) k K (e + 16) := fun k =>
      (magSeq_bounded hx hxd k).mono_bdd
    have bZ : ∀ k, BitSeq.Bounded (magSeq z) k K (e + 16) := fun k =>
      (magSeq_bounded hz hzd k).mono_bdd
    have bmu : ∀ k, BitSeq.Bounded (magSeq (mulI x y)) k K (e + 16) := fun k =>
      (magSeq_bounded hu.1 hu.2 k).mono_bdd
    have bmv : ∀ k, BitSeq.Bounded (magSeq (mulI y z)) k K (e + 16) := fun k =>
      (magSeq_bounded hv.1 hv.2 k).mono_bdd
    have bUy : BitSeq.Bounded (umul B (magSeq x) (magSeq y)) (B + B) K (e + 16) :=
      (mulPkg_bounded_umul (k := 8 * B + 2) (by omega) (by omega) (magSeq_bounded hx hxd B)
        (magSeq_bounded hy hyd _)).mono_bdd
    have bVz : BitSeq.Bounded (umul B (magSeq y) (magSeq z)) (4 * B + 2 * sumBlock B) K
        (e + 16) :=
      (mulPkg_bounded_umul (k := 8 * B + 2) (by omega) (by omega) (magSeq_bounded hy hyd B)
        (magSeq_bounded hz hzd _)).mono_bdd
    /-- Step 1: $\mathrm{umul}_{B+B}(|u|,|z|)\equiv_n\mathrm{umul}_{B+B}(|x|\cdot|y|,|z|)$, by
    congruence in the first argument: $|u|$ and $\mathrm{umul}_B(|x|,|y|)$ have the same first
    $2B$ bits. -/
    have r1 : DerivesEach hyps (e + 85) _ (BitSeq.eqSeqs (magSeq (mulI x y))
        (umul B (magSeq x) (magSeq y)) (B + B)) :=
      ((DerivesEach.eqSeqs_refl (hyps := hyps) bUy).eqSeqs_congr
        (fun i hi => (mulPkg_magSeq_mulI_of_lt x y (by omega)).symm) (fun _ _ => rfl)).mono_depth
    have rZ := (DerivesEach.eqSeqs_refl (hyps := hyps) (bZ (4 * B))).mono_depth (d' := e + 85)
    have s1 := ((h₂ (sumBlock (B + B)) (B + B) (magSeq (mulI x y))
      (umul B (magSeq x) (magSeq y)) (magSeq z) (magSeq z) (4 * B) K (e + 16) hb1' hb2' (bmu _)
      bUy (bZ _) (bZ _)).of_le le_rfl (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
        (D := e + 85) (r := 2 * (B + B) + 2 * (4 * B)) (by omega)
        (mulAssoc_length_umulCongrLaw_hyps _ _ _ _ _ _ _) (r1.append rZ)
    /-- Step 2: unsigned associativity at $(|x|,|y|,|z|)$ with $B_1=B_2=B$; its hypotheses
    $|y|_i\Rightarrow$, $B\le i<n$, are initial sequents. -/
    have s2 := ((h₁ (sumBlock B) (sumBlock B) (sumBlock (B + B)) B B (magSeq x) (magSeq y)
      (magSeq z) (4 * B) (M + 1) (e + 1) hb1 hb1 hb1' hb2 hb2 hb2' (magSeq_bounded hx hxd B)
      (magSeq_bounded hy hyd _) (magSeq_bounded hz hzd _)).of_le le_rfl
        (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
        (hyps := hyps) (D := e + 85) (r := 4 * B) (by omega)
        (mulAssoc_length_umulAssocLaw_hyps _ _ _ _ _ _ _ _ _)
        ((mulPkg_magSeq_high_derivesEach y le_rfl (4 * B)).mono_depth (d' := e + 85))
    /-- Step 3: $\mathrm{umul}_B(|x|,|y|\cdot|z|)\equiv_n\mathrm{umul}_B(|x|,|v|)$, by congruence
    in the second argument: $|v|$ and $\mathrm{umul}_B(|y|,|z|)$ have the same bits below
    $2B$, and both are false from $2B$ on (the exact width of the product). -/
    have hVhigh := ((h₃ (sumBlock B) B (magSeq y) (magSeq z) B (4 * B) (M + 1) (e + 1) hb1 hb2
      (magSeq_bounded hy hyd B) (magSeq_bounded hz hzd _)).of_le le_rfl
        (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
        (hyps := hyps) (D := e + 85) (r := 4 * B) (by omega)
        (mulAssoc_length_umulHighLaw_hyps _ _ _ _ _ _)
        ((mulPkg_magSeq_high_derivesEach z le_rfl (4 * B)).mono_depth (d' := e + 85))
    have r3 : DerivesEach hyps (e + 85) _ (BitSeq.eqSeqs (umul B (magSeq y) (magSeq z))
        (magSeq (mulI y z)) (4 * B)) :=
      DerivesEach.eqSeqs_split (W := 2 * B)
        (fun i hi hiW => ((DerivesEach.iffSeqs_refl_le (hyps := hyps)
          (bVz i (by omega))).iffSeqs_congr rfl
            (mulPkg_magSeq_mulI_of_lt y z hiW).symm).mono_depth)
        (fun i hi hiW => DerivesEach.iffSeqs_of_false (M := K)
          (hVhigh.zeroSeqs_bit (by omega) hi)
          ((Derives.bot_nil.mono_depth (d' := e + 85)).zero_congr (magSeq_of_le _ hiW).symm)
          (bdd_mono (bVz i (by omega))) (bdd_mono (bmv (4 * B) i hi)))
    have rX := (DerivesEach.eqSeqs_refl (hyps := hyps) (bX B)).mono_depth (d' := e + 85)
    have s3 := ((h₂ (sumBlock B) B (magSeq x) (magSeq x) (umul B (magSeq y) (magSeq z))
      (magSeq (mulI y z)) (4 * B) K (e + 16) hb1 hb2 (bX _) (bX _) bVz (bmv _)).of_le le_rfl
        (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
        (D := e + 85) (r := 2 * B + 2 * (4 * B)) (by omega)
        (mulAssoc_length_umulCongrLaw_hyps _ _ _ _ _ _ _) (rX.append r3)
    /-- Step 4: the number of partial products of the outer product on the right is lowered
    from $B+B$ to $B$ ($|x|_i$ is $\bot$ for $B\le i<B+B$). -/
    have s4 := ((h₄ (sumBlock B) (sumBlock (B + B)) B (B + B) (magSeq x) (magSeq (mulI y z))
      (4 * B) K (e + 16) hb1 hb1' (Nat.le_add_right B B) hb2 hb2' (bX _) (bmv _)).of_le le_rfl
        (polyBound_mono (n' := 14 * B + 6) (by omega) le_rfl)).apply
        (hyps := hyps) (D := e + 85) (r := B + B) (by omega)
        (mulAssoc_length_umulWidthLaw_hyps _ _ _ _ _ _ _)
        ((mulPkg_magSeq_high_derivesEach x le_rfl (B + B)).mono_depth (d' := e + 85))
    /-- The chain of the four steps; below $4B$ the magnitude bits of the two sides are the
    bits of the two outer unsigned products. -/
    have chain : DerivesEach hyps (e + 85) _
        (BitSeq.eqSeqs (umul (B + B) (magSeq (mulI x y)) (magSeq z))
          (umul (B + B) (magSeq x) (magSeq (mulI y z))) (4 * B)) :=
      ((s1.eqSeqs_trans s2).eqSeqs_trans s3).eqSeqs_trans s4.eqSeqs_symm
    have fin : DerivesEach hyps (e + 85) _ (BitSeq.eqSeqs
        (magSeq (mulI ((mulI x y).pad (le_max_left (2 * B) B))
          (z.pad (le_max_right (2 * B) B))))
        (magSeq (mulI (x.pad (le_max_left B (2 * B)))
          ((mulI y z).pad (le_max_right B (2 * B))))) (4 * B)) :=
      chain.eqSeqs_congr (fun i hi => (mulAssoc_magSeq_left x y z hi).symm)
        (fun i hi => (mulAssoc_magSeq_right x y z hi).symm)
    subst hK
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mulp-assoc-sign"
  (statement := /-- \emph{The sign bits of the two sides of associativity.} There is $c$ such
    that for $B$-interfaces $x,y,z$ of size $\le M$ and depth $\le e$, the two sides $L,R$ of
    associativity, $D\ge e+58$ and every $\mathcal H$ from which $|L|\equiv_{4B}|R|$ is
    derivable with depth $D$ and size $t$: $L^\pm\Leftrightarrow R^\pm$ is derivable from
    $\mathcal H$ with depth $D$ and size $c\,((B+1)(M+t+1))^c$. (Two case distinctions on the
    disjunctions of the magnitude bits of the inner products: if an inner product is zero, both
    sides are zero and both sign bits are false; otherwise a valid law over seven atoms.) -/)]
theorem mulAssoc_sign_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y z : Interface V B) (M e D t : ℕ), x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → z.depth ≤ e → e + 58 ≤ D →
    DerivesEach hyps D t
      (BitSeq.eqSeqs
        (magSeq (mulI ((mulI x y).pad (le_max_left (2 * B) B))
          (z.pad (le_max_right (2 * B) B))))
        (magSeq (mulI (x.pad (le_max_left B (2 * B)))
          ((mulI y z).pad (le_max_right B (2 * B))))) (4 * B)) →
    DerivesEach hyps D (c * ((B + 1) * (M + t + 1)) ^ c)
      (Formula.iffSeqs
        (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
        (mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))).sign) := by
  obtain ⟨c₅, h₅⟩ := umulZeroLeftLaw_derivable.{u}
  obtain ⟨c₆, h₆⟩ := umulZeroRightLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y z M e D t hx' hy' hz' hxd
    hyd hzd hD hmag' => ?main⟩
  case main =>
    /-- All sizes are expressed in $B$ and in $M_1=M+t$. Notation: $u=\mathsf{Mul}(x,y)$,
    $v=\mathsf{Mul}(y,z)$; $N_u,N_v,N_L,N_R$ the disjunctions of the magnitude bits of
    $u,v,L,R$; $b'=b(B+B)$; the horizon is $n=4B$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc B M₁)
    have hx : x.size ≤ M₁ := by omega
    have hy : y.size ≤ M₁ := by omega
    have hz : z.size ≤ M₁ := by omega
    have hmag := hmag'.mono_bounds le_rfl (by omega : t ≤ M₁)
    have hb1' := one_le_sumBlock (B + B)
    have hb2' := le_two_pow_sumBlock (B + B)
    have hb3' := two_pow_sumBlock_le (B + B)
    have hu := mulPkg_size_depth_mulI (k := B) le_rfl hx hy hxd hyd
    have hv := mulPkg_size_depth_mulI (k := B) le_rfl hy hz hyd hzd
    have hL := mulAssoc_size_depth_left hx hy hz hxd hyd hzd
    have hR := mulAssoc_size_depth_right hx hy hz hxd hyd hzd
    obtain ⟨K, hK⟩ : ∃ K, K = M₁ + 1 + (mulPkgISize B M₁ + 1) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = M₁ + mulPkgISize B M₁ +
        mulPkgISize (2 * B) (mulPkgISize B M₁ + M₁ + B) := ⟨_, rfl⟩
    have bX : ∀ k, BitSeq.Bounded (magSeq x) k K (e + 16) := fun k =>
      (magSeq_bounded hx hxd k).mono_bdd
    have bZ : ∀ k, BitSeq.Bounded (magSeq z) k K (e + 16) := fun k =>
      (magSeq_bounded hz hzd k).mono_bdd
    have bmu : ∀ k, BitSeq.Bounded (magSeq (mulI x y)) k K (e + 16) := fun k =>
      (magSeq_bounded hu.1 hu.2 k).mono_bdd
    have bmv : ∀ k, BitSeq.Bounded (magSeq (mulI y z)) k K (e + 16) := fun k =>
      (magSeq_bounded hv.1 hv.2 k).mono_bdd
    /-- $N_L\Leftrightarrow N_R$, from the magnitudes. -/
    have hor := mulPkg_or_mags_iff hL.1 hR.1 hL.2 hR.2 (n := 4 * B) (by omega) (by omega)
      (D := D) (by omega) hmag
    have atoms := mulAssoc_sign_atoms (x := x) (y := y) (z := z) (u := mulI x y)
      (v := mulI y z)
      (l := mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B)))
      (r := mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B))))
      (M := S) (e := e + 30) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hL.2 hR.2
    have bNu : (Formula.or (mulI x y).mags).size ≤ S ∧
        (Formula.or (mulI x y).mags).depth ≤ D := bdd_mono (atoms 3)
    have bNv : (Formula.or (mulI y z).mags).size ≤ S ∧
        (Formula.or (mulI y z).mags).depth ≤ D := bdd_mono (atoms 4)
    /-- Case $N_u\Rightarrow$: every bit of $|u|$ is false, so the left side vanishes (zero
    on the left), hence $N_L\Rightarrow$ and $N_R\Rightarrow$: both sign bits are false. -/
    have caseA : DerivesEach (insert ([Formula.or (mulI x y).mags] ⟹ []) hyps) D _
        (Formula.iffSeqs
          (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
          (mulI (x.pad (le_max_left B (2 * B)))
            ((mulI y z).pad (le_max_right B (2 * B)))).sign) :=
      have nu := derives_zero_of_hyp (hyps := insert ([Formula.or (mulI x y).mags] ⟹ []) hyps)
        (Set.mem_insert _ _) bNu
      have muz := mulPkg_magSeq_zero_of_or hu.1 hu.2 (D := D) (by omega) nu 0 (B + B)
      have Lz0 := ((h₅ (sumBlock (B + B)) (B + B) (magSeq (mulI x y)) (magSeq z) (4 * B) K
        (e + 16) hb1' hb2' (bmu _) (bZ _)).of_le le_rfl
          (polyBound_mono (n' := 10 * B + 2) (by omega) le_rfl)).apply
          (D := D) (r := B + B) (by omega) (mulAssoc_length_umulZeroLaw_hyps _ _ _ _ _).1 muz
      have NL0 := mulPkg_or_mags_zero hL.1 hL.2 (n := 4 * B) (by omega) (D := D) (by omega)
        (DerivesEach.zeroSeqs fun i _ hi => (Lz0.zeroSeqs_bit (Nat.zero_le i) hi).zero_congr
          (mulAssoc_magSeq_left x y z hi).symm)
      have NR0 := (hor.mono_hyps (Set.subset_insert _ _)).iff_mpr.cut_append_le
        (Γ₁ := [Formula.or (mulI (x.pad (le_max_left B (2 * B)))
          ((mulI y z).pad (le_max_right B (2 * B)))).mags]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) NL0
      Law.step_of_abstract _ mulAssocZeroLaw_valid (k := 10) (by decide) _
        (mulAssocZeroLaw_subst x.sign y.sign z.sign (Formula.or (mulI x y).mags)
          (Formula.or (mulI y z).mags) _ _) atoms (by omega)
        (DerivesEach.cons NL0 (DerivesEach.single NR0))
    /-- Case $\Rightarrow N_u$, $N_v\Rightarrow$: every bit of $|v|$ is false, so the right
    side vanishes (zero on the right): both sign bits are false. -/
    have caseB1 : DerivesEach (insert ([Formula.or (mulI y z).mags] ⟹ [])
        (insert ([] ⟹ [Formula.or (mulI x y).mags]) hyps)) D _
        (Formula.iffSeqs
          (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
          (mulI (x.pad (le_max_left B (2 * B)))
            ((mulI y z).pad (le_max_right B (2 * B)))).sign) :=
      have nv := derives_zero_of_hyp (hyps := insert ([Formula.or (mulI y z).mags] ⟹ [])
        (insert ([] ⟹ [Formula.or (mulI x y).mags]) hyps)) (Set.mem_insert _ _) bNv
      have mvz := mulPkg_magSeq_zero_of_or hv.1 hv.2 (D := D) (by omega) nv 0 (4 * B)
      have Rz0 := ((h₆ (sumBlock (B + B)) (B + B) (magSeq x) (magSeq (mulI y z)) (4 * B) K
        (e + 16) hb1' hb2' (bX _) (bmv _)).of_le le_rfl
          (polyBound_mono (n' := 10 * B + 2) (by omega) le_rfl)).apply
          (D := D) (r := 4 * B) (by omega) (mulAssoc_length_umulZeroLaw_hyps _ _ _ _ _).2 mvz
      have NR0 := mulPkg_or_mags_zero hR.1 hR.2 (n := 4 * B) (by omega) (D := D) (by omega)
        (DerivesEach.zeroSeqs fun i _ hi => (Rz0.zeroSeqs_bit (Nat.zero_le i) hi).zero_congr
          (mulAssoc_magSeq_right x y z hi).symm)
      have NL0 := (hor.mono_hyps ((Set.subset_insert _ _).trans
        (Set.subset_insert _ _))).iff_mp.cut_append_le
        (Γ₁ := [Formula.or (mulI ((mulI x y).pad (le_max_left (2 * B) B))
          (z.pad (le_max_right (2 * B) B))).mags]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) NR0
      Law.step_of_abstract _ mulAssocZeroLaw_valid (k := 10) (by decide) _
        (mulAssocZeroLaw_subst x.sign y.sign z.sign (Formula.or (mulI x y).mags)
          (Formula.or (mulI y z).mags) _ _) atoms (by omega)
        (DerivesEach.cons NL0 (DerivesEach.single NR0))
    /-- Case $\Rightarrow N_u$, $\Rightarrow N_v$: the valid law over seven atoms. -/
    have caseB2 : DerivesEach (insert ([] ⟹ [Formula.or (mulI y z).mags])
        (insert ([] ⟹ [Formula.or (mulI x y).mags]) hyps)) D _
        (Formula.iffSeqs
          (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B))).sign
          (mulI (x.pad (le_max_left B (2 * B)))
            ((mulI y z).pad (le_max_right B (2 * B)))).sign) :=
      Law.step_of_abstract _ mulAssocSignLaw_valid (k := 10) (by decide) _
        (mulAssocSignLaw_subst x.sign y.sign z.sign (Formula.or (mulI x y).mags)
          (Formula.or (mulI y z).mags) _ _) atoms (by omega)
        ((DerivesEach.cons
          (Derives.hyp_le (S := [] ⟹ [Formula.or (mulI x y).mags]) (L := S + 1)
            (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by seq_arith) (by seq_arith))
          (DerivesEach.single
            (Derives.hyp_le (S := [] ⟹ [Formula.or (mulI y z).mags]) (L := S + 1)
              (Set.mem_insert _ _) (by seq_arith) (by seq_arith)))).append
          (hor.mono_hyps ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))
    /-- The two nested case distinctions. -/
    have fin := DerivesEach.by_cases_hyp_le (M := S) (Formula.or (mulI x y).mags)
      (DerivesEach.by_cases_hyp_le (M := S) (Formula.or (mulI y z).mags) caseB2 caseB1 bNv)
      caseA bNu
    subst hK
    subst hS
    exact fin
  case hf => poly_bdd

-- PROOF. `u := mulI x y`, `v := mulI y z` (width `2 B`, depth `≤ e + 15`), `L`, `R` the two
-- sides (widths `2 * max (2 B) B` and `2 * max B (2 B)`, both equal to `4 B`: the numbers are
-- rewritten to `B + B` in the bit sequences, never in the type of an interface:
-- `mulAssoc_magSeq_left`, `mulAssoc_magSeq_right`); the horizon is `n := 4 B`.
-- `mulAssoc_mag_derivesEach` (depth `e + 85`), a chain of four steps at the horizon `n`:
--   `umul (B + B) (magSeq u) |z|`
--   `  ≡ umul (B + B) (umul B |x| |y|) |z|`      `umulCongrLaw_derivable` in the first argument:
--          `magSeq u` and `umul B |x| |y|` have the same first `2 B` bits (reflexivity)
--   `  ≡ umul B |x| (umul B |y| |z|)`            `umulAssocLaw_derivable b b (sumBlock (B + B))
--          B B` at `(|x|, |y|, |z|)`; hypothesis: `magSeq y i ⟹`, `B ≤ i < n` (the formula `⊥`)
--   `  ≡ umul B |x| (magSeq v)`                  `umulCongrLaw_derivable` in the second argument:
--          `magSeq v ≡ₙ umul B |y| |z|`, the same bits below `2 B` and both false above
--          (`⊥`, and `umulHighLaw_derivable` with `B' := B`)
--   `  ≡ umul (B + B) |x| (magSeq v)`            `umulWidthLaw_derivable`, reversed (`magSeq x`
--          is `⊥` from `B` on).
-- `mulAssoc_sign_derivesEach` (depth `e + 58`), from the magnitudes: `N_u`, `N_v`, `N_L`, `N_R`
-- the disjunctions of the magnitude bits; `N_L ⟺ N_R` (`mulPkg_or_mags_iff`);
-- `L.sign = and [bxor (and [bxor sx sy, N_u]) sz, N_L]` and
-- `R.sign = and [bxor sx (and [bxor sy sz, N_v]), N_R]`. Two nested case distinctions
-- (`DerivesEach.by_cases_hyp_le` on `N_u`, then on `N_v`):
-- * `N_u ⟹`: every bit of `magSeq u` is false, so `umul (B + B) (magSeq u) |z| ≡ₙ 0`
--   (`umulZeroLeftLaw_derivable`), `N_L ⟹`, `N_R ⟹`: both signs are false (`mulAssocZeroLaw`).
-- * `⟹ N_u`, `N_v ⟹`: `umul (B + B) |x| (magSeq v) ≡ₙ 0` (`umulZeroRightLaw_derivable`): both
--   signs are false.
-- * `⟹ N_u`, `⟹ N_v`: the valid law over seven atoms `mulAssocSignLaw`,
--   `(⟹ o₁), (⟹ o₂), o ⟺ o' ⊢
--      and [bxor (and [bxor s t, o₁]) r, o] ⟺ and [bxor s (and [bxor t r, o₂]), o']`.
-- Depth: `umulAssocLaw` at operands of depth `≤ e + 1` (`e + 85`); the congruences, the zero
-- laws and `umulWidthLaw` at operands of depth `≤ e + 16` (`≤ e + 59`); the sign laws have
-- depth `8`, `+ 2`, and atoms of depth `≤ e + 31`.
@[blueprint "aux:arithimpl-mul-muli-assoc"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y,z$ of size $\le M$ and
    depth $\le e$ and every $\mathcal H$: each sequent of
    $\mathsf{Mul}(\mathsf{Mul}(x,y),z)\doteq\mathsf{Mul}(x,\mathsf{Mul}(y,z))$ (the outer
    multiplications at width $2B$, after padding) is derivable from $\mathcal H$ with depth
    $e+90$ and size $c\,((B+1)(M+1))^c$. -/)]
theorem mulI_assoc_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y z : Interface V B) (M e : ℕ), x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → z.depth ≤ e →
    DerivesEach hyps (e + 90) (c * ((B + 1) * (M + 1)) ^ c)
      (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B)) ≐
        mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))) := by
  obtain ⟨c₁, h₁⟩ := mulAssoc_mag_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := mulAssoc_sign_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y z M e hx hy hz hxd hyd
    hzd => DerivesEach.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- The magnitude sequents at the horizon $4B$ (the two widths are equal to $4B$), then
    the sign sequents from them. -/
    have hmag := (h₁ hyps x y z M e hx hy hz hxd hyd hzd).mono_depth (d' := e + 90)
    have hsign := h₂ hyps x y z M e (e + 90) _ hx hy hz hxd hyd hzd (by omega) hmag
    have fin : DerivesEach hyps (e + 90) _
        (mulI ((mulI x y).pad (le_max_left (2 * B) B)) (z.pad (le_max_right (2 * B) B)) ≐
          mulI (x.pad (le_max_left B (2 * B))) ((mulI y z).pad (le_max_right B (2 * B)))) :=
      DerivesEach.interface_eqSeqs hsign (hmag.eqSeqs_mono (by omega))
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mul-mulassoc-concl"
  (statement := /-- The conclusions of the associativity law for the multiplication template
    are the sequents of $\mathsf{Mul}(\mathrm{pad}\,\mathsf{Mul}(x,y),\mathrm{pad}\,z)\doteq
    \mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Mul}(y,z))$ for the formal inputs. -/)]
theorem mulAssocLaw_concl (B : ℕ) :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B).concl =
      (mulI ((mulI (input 0 : Interface (ArithVar 3 B) B) (input 1)).pad
            (le_max_left (2 * B) B))
          ((input 2).pad (le_max_right (2 * B) B)) ≐
        mulI ((input 0).pad (le_max_left B (2 * B)))
          ((mulI (input 1) (input 2)).pad (le_max_right B (2 * B)))) := by
  simp only [ArithTemplates.mulAssocLaw, ArithTemplates.mulPad, mulOf_eq_mulI]

@[blueprint "lem:arith-mul-assoc-derivable"
  (statement := /-- \emph{I3 for multiplication (associativity).} There is $c$ such that for
    every $B\ge1$ the law $\vdash\mathsf{Mul}(\mathsf{Mul}(x,y),z)\doteq
    \mathsf{Mul}(x,\mathsf{Mul}(y,z))$ for the multiplication template is derivable with depth
    $d_0$ and size $c\,B^c$. -/)]
theorem mulAssocLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B).Derivable
      mulD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_assoc_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The formal inputs have size $B+1$ and depth $0$: depth $90\le d_0$. -/
    have hin₀ := depth_size_input (m := 3) (B := B) 0
    have hin₁ := depth_size_input (m := 3) (B := B) 1
    have hin₂ := depth_size_input (m := 3) (B := B) 2
    have key := h₁
      {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw
        B).hyps}
      (input 0) (input 1) (input 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le hin₁.1.le
      hin₂.1.le
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
      (mulAssocLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! ### Distributivity -/

/-! #### The unsigned core: an identity of sums of products -/

@[blueprint "aux:arithimpl-mulp-add-half"
  (statement := /-- \emph{One side of the representation.} There is $c$ such that the
    following holds. Let $B\le m$, let $X$ be $(B,M,a)$-bounded, $W,Y,Z$ and $Y+Z$ be
    $(5m+2,M,a)$-bounded, $L,U,T$ be $(m,M,a+15)$-bounded and $D\ge a+50$. If
    $L\equiv_m\mathrm{umul}_B(X,W)$, $U\equiv_m\mathrm{umul}_B(X,Y)$ and
    $T\equiv_m\mathrm{umul}_B(X,Z)$ are derivable from $\mathcal H$ with depth $D$ and sizes
    $s_1,s_2,s_3$, then
    \[ L+(U+T)\equiv_m\mathrm{umul}_B\bigl(X,\ W+(Y+Z)\bigr) \]
    is derivable from $\mathcal H$ with depth $D$ and size $c\,((m+1)(M+s_1+s_2+s_3+1))^c$
    (congruence of addition twice, unsigned distributivity twice). -/)]
theorem mulAdd_half_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (B : ℕ)
    (X L U T W Y Z : BitSeq V) (m M a D s₁ s₂ s₃ : ℕ), B ≤ m → a + 50 ≤ D →
    BitSeq.Bounded X B M a → BitSeq.Bounded W (5 * m + 2) M a →
    BitSeq.Bounded Y (5 * m + 2) M a → BitSeq.Bounded Z (5 * m + 2) M a →
    BitSeq.Bounded (uadd Y Z) (5 * m + 2) M a → BitSeq.Bounded L m M (a + 15) →
    BitSeq.Bounded U m M (a + 15) → BitSeq.Bounded T m M (a + 15) →
    DerivesEach hyps D s₁ (BitSeq.eqSeqs L (umul B X W) m) →
    DerivesEach hyps D s₂ (BitSeq.eqSeqs U (umul B X Y) m) →
    DerivesEach hyps D s₃ (BitSeq.eqSeqs T (umul B X Z) m) →
    DerivesEach hyps D (c * ((m + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
      (BitSeq.eqSeqs (uadd L (uadd U T)) (umul B X (uadd W (uadd Y Z))) m) := by
  obtain ⟨c₁, h₁⟩ := umulAddLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps B X L U T W Y Z m M a D s₁ s₂
    s₃ hB hD hX hW hY hZ hYZ hL hU hT eL' eU' eT' => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $m$ and in $M_1=M+s_1+s_2+s_3$; $b=b(B)$,
    $m+2b\le5m+2$. The products are $(m,\mathrm{mulBitSize}(m,M_1),a+12)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + s₃ := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hb1 := one_le_sumBlock B
    have hb2 := le_two_pow_sumBlock B
    have hb3 := two_pow_sumBlock_le B
    have hbl := mulPkg_sumBlock_le B
    have eL := eL'.mono_bounds le_rfl (by omega : s₁ ≤ M₁)
    have eU := eU'.mono_bounds le_rfl (by omega : s₂ ≤ M₁)
    have eT := eT'.mono_bounds le_rfl (by omega : s₃ ≤ M₁)
    have hX₁ : BitSeq.Bounded X B M₁ a := hX.mono_bdd
    have hW₁ : BitSeq.Bounded W (m + 2 * sumBlock B) M₁ a := hW.mono (by omega) (by omega) le_rfl
    have hY₁ : BitSeq.Bounded Y (m + 2 * sumBlock B) M₁ a := hY.mono (by omega) (by omega) le_rfl
    have hZ₁ : BitSeq.Bounded Z (m + 2 * sumBlock B) M₁ a := hZ.mono (by omega) (by omega) le_rfl
    have hYZ₁ : BitSeq.Bounded (uadd Y Z) (m + 2 * sumBlock B) M₁ a :=
      hYZ.mono (by omega) (by omega) le_rfl
    have pW := mulPkg_bounded_umul (k := m) hB le_rfl hX₁ (hW₁.mono (by omega) le_rfl le_rfl)
    have pY := mulPkg_bounded_umul (k := m) hB le_rfl hX₁ (hY₁.mono (by omega) le_rfl le_rfl)
    have pZ := mulPkg_bounded_umul (k := m) hB le_rfl hX₁ (hZ₁.mono (by omega) le_rfl le_rfl)
    have pYZ := mulPkg_bounded_umul (k := m) hB le_rfl hX₁ (hYZ₁.mono (by omega) le_rfl le_rfl)
    obtain ⟨K, hK⟩ : ∃ K, K = M₁ + mulPkgBitSize m M₁ := ⟨_, rfl⟩
    obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = K + 12 * (K + 1) * m ^ 2 := ⟨_, rfl⟩
    have bU : BitSeq.Bounded U m K (a + 15) := hU.mono_bdd
    have bT : BitSeq.Bounded T m K (a + 15) := hT.mono_bdd
    have bpY : BitSeq.Bounded (umul B X Y) m K (a + 15) := pY.mono_bdd
    have bpZ : BitSeq.Bounded (umul B X Z) m K (a + 15) := pZ.mono_bdd
    have bUT : BitSeq.Bounded (uadd U T) m K₂ (a + 22) := (bounded_uadd bU bT).mono_bdd
    have bPP : BitSeq.Bounded (uadd (umul B X Y) (umul B X Z)) m K₂ (a + 22) :=
      (bounded_uadd bpY bpZ).mono_bdd
    have bL : BitSeq.Bounded L m K₂ (a + 22) := hL.mono_bdd
    have bpW : BitSeq.Bounded (umul B X W) m K₂ (a + 22) := pW.mono_bdd
    have bpYZ : BitSeq.Bounded (umul B X (uadd Y Z)) m K₂ (a + 22) := pYZ.mono_bdd
    /-- $U+T\equiv_mXY+XZ$ and $L+(U+T)\equiv_mXW+(XY+XZ)$: congruence of addition. -/
    have inner := h₂ hyps U (umul B X Y) T (umul B X Z) m K (a + 15) D _ _ bU bpY bT bpZ
      (by omega) eU eT
    have outer := h₂ hyps L (umul B X W) (uadd U T) (uadd (umul B X Y) (umul B X Z)) m K₂
      (a + 22) D _ _ bL bpW bUT bPP (by omega) eL inner
    /-- $X(Y+Z)\equiv_mXY+XZ$ and $X(W+(Y+Z))\equiv_mXW+X(Y+Z)$: unsigned distributivity. -/
    have d1 : DerivesEach hyps D _ (BitSeq.eqSeqs (umul B X (uadd Y Z))
        (uadd (umul B X Y) (umul B X Z)) m) :=
      (((h₁ (sumBlock B) B X Y Z m M₁ a hb1 hb2 hX₁ hY₁ hZ₁).of_le le_rfl
        (polyBound_mono (n' := 4 * m + 2) (by omega) le_rfl)).apply_nil rfl).mono_depth
    have d2 : DerivesEach hyps D _ (BitSeq.eqSeqs (umul B X (uadd W (uadd Y Z)))
        (uadd (umul B X W) (umul B X (uadd Y Z))) m) :=
      (((h₁ (sumBlock B) B X W (uadd Y Z) m M₁ a hb1 hb2 hX₁ hW₁ hYZ₁).of_le le_rfl
        (polyBound_mono (n' := 4 * m + 2) (by omega) le_rfl)).apply_nil rfl).mono_depth
    have rW := (DerivesEach.eqSeqs_refl (hyps := hyps) bpW).mono_depth (d' := D)
    have d3 := h₂ hyps (umul B X W) (umul B X W) (umul B X (uadd Y Z))
      (uadd (umul B X Y) (umul B X Z)) m K₂ (a + 22) D _ _ bpW bpW bpYZ bPP (by omega) rW d1
    have fin : DerivesEach hyps D _
        (BitSeq.eqSeqs (uadd L (uadd U T)) (umul B X (uadd W (uadd Y Z))) m) :=
      outer.eqSeqs_trans (d2.eqSeqs_trans d3).eqSeqs_symm
    subst hK₂
    subst hK
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mulp-add-core"
  (statement := /-- \emph{The unsigned core of distributivity.} There is $c$ such that the
    following holds. Let $B\le m$, let $X$ be $(B,M,a)$-bounded, let
    $W^\pm,Y^\pm,Z^\pm$ and the sums $Y^++Z^+$, $Y^-+Z^-$ be $(5m+2,M,a)$-bounded, let
    $L^\pm,U^\pm,T^\pm$ be $(m,M,a+15)$-bounded and $D\ge a+50$. If from $\mathcal H$ are
    derivable, with depth $D$ and sizes $s_1,\dots,s_4$:
    $L^\pm\equiv_m\mathrm{umul}_B(X,W^\pm)$; $U^\pm\equiv_m\mathrm{umul}_B(X,Y^\pm)$;
    $T^\pm\equiv_m\mathrm{umul}_B(X,Z^\pm)$; and $W^++(Y^-+Z^-)\equiv_mW^-+(Y^++Z^+)$; then
    \[ L^++(U^-+T^-)\equiv_mL^-+(U^++T^+) \]
    is derivable from $\mathcal H$ with depth $D$ and size
    $c\,((m+1)(M+s_1+s_2+s_3+s_4+1))^c$. (Both sides are the product of $X$ with the two sides
    of the given identity: congruence of the product.) -/)]
theorem mulAdd_core_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (B : ℕ)
    (X Lp Ln Up Un Tp Tn Wp Wn Yp Yn Zp Zn : BitSeq V) (m M a D s₁ s₂ s₃ s₄ : ℕ), B ≤ m →
    a + 50 ≤ D → BitSeq.Bounded X B M a →
    BitSeq.Bounded Wp (5 * m + 2) M a → BitSeq.Bounded Wn (5 * m + 2) M a →
    BitSeq.Bounded Yp (5 * m + 2) M a → BitSeq.Bounded Yn (5 * m + 2) M a →
    BitSeq.Bounded Zp (5 * m + 2) M a → BitSeq.Bounded Zn (5 * m + 2) M a →
    BitSeq.Bounded (uadd Yp Zp) (5 * m + 2) M a → BitSeq.Bounded (uadd Yn Zn) (5 * m + 2) M a →
    BitSeq.Bounded Lp m M (a + 15) → BitSeq.Bounded Ln m M (a + 15) →
    BitSeq.Bounded Up m M (a + 15) → BitSeq.Bounded Un m M (a + 15) →
    BitSeq.Bounded Tp m M (a + 15) → BitSeq.Bounded Tn m M (a + 15) →
    DerivesEach hyps D s₁
      (BitSeq.eqSeqs Lp (umul B X Wp) m ++ BitSeq.eqSeqs Ln (umul B X Wn) m) →
    DerivesEach hyps D s₂
      (BitSeq.eqSeqs Up (umul B X Yp) m ++ BitSeq.eqSeqs Un (umul B X Yn) m) →
    DerivesEach hyps D s₃
      (BitSeq.eqSeqs Tp (umul B X Zp) m ++ BitSeq.eqSeqs Tn (umul B X Zn) m) →
    DerivesEach hyps D s₄
      (BitSeq.eqSeqs (uadd Wp (uadd Yn Zn)) (uadd Wn (uadd Yp Zp)) m) →
    DerivesEach hyps D (c * ((m + 1) * (M + s₁ + s₂ + s₃ + s₄ + 1)) ^ c)
      (BitSeq.eqSeqs (uadd Lp (uadd Un Tn)) (uadd Ln (uadd Up Tp)) m) := by
  obtain ⟨c₁, h₁⟩ := mulAdd_half_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := umulCongrLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps B X Lp Ln Up Un Tp Tn Wp Wn Yp
    Yn Zp Zn m M a D s₁ s₂ s₃ s₄ hB hD hX hWp hWn hYp hYn hZp hZn hSp hSn hLp hLn hUp hUn hTp
    hTn eL' eU' eT' eW' => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $m$ and in $M_1=M+s_1+s_2+s_3+s_4$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + s₃ + s₄ := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hb1 := one_le_sumBlock B
    have hb2 := le_two_pow_sumBlock B
    have hb3 := two_pow_sumBlock_le B
    have hbl := mulPkg_sumBlock_le B
    have eL := eL'.mono_bounds le_rfl (by omega : s₁ ≤ M₁)
    have eU := eU'.mono_bounds le_rfl (by omega : s₂ ≤ M₁)
    have eT := eT'.mono_bounds le_rfl (by omega : s₃ ≤ M₁)
    have eW := eW'.mono_bounds le_rfl (by omega : s₄ ≤ M₁)
    /-- The two sides: $L^++(U^-+T^-)\equiv_mX\,(W^++(Y^-+Z^-))$ and
    $L^-+(U^++T^+)\equiv_mX\,(W^-+(Y^++Z^+))$. -/
    have left := h₁ hyps B X Lp Un Tn Wp Yn Zn m M₁ a D _ _ _ hB hD hX.mono_bdd hWp.mono_bdd
      hYn.mono_bdd hZn.mono_bdd hSn.mono_bdd hLp.mono_bdd hUn.mono_bdd hTn.mono_bdd eL.left
      eU.right eT.right
    have right := h₁ hyps B X Ln Up Tp Wn Yp Zp m M₁ a D _ _ _ hB hD hX.mono_bdd hWn.mono_bdd
      hYp.mono_bdd hZp.mono_bdd hSp.mono_bdd hLn.mono_bdd hUp.mono_bdd hTp.mono_bdd eL.right
      eU.left eT.left
    /-- The middle: congruence of the product in the second argument, at the given
    identity. -/
    have bl : BitSeq.Bounded (uadd Wp (uadd Yn Zn)) (m + 2 * sumBlock B)
        (12 * (M₁ + 1) * (5 * m + 2) ^ 2) (a + 7) :=
      (bounded_uadd (hWp.mono_bdd (M' := M₁) (e' := a)) (hSn.mono_bdd (M' := M₁) (e' := a))).mono
        (by omega) le_rfl le_rfl
    have br : BitSeq.Bounded (uadd Wn (uadd Yp Zp)) (m + 2 * sumBlock B)
        (12 * (M₁ + 1) * (5 * m + 2) ^ 2) (a + 7) :=
      (bounded_uadd (hWn.mono_bdd (M' := M₁) (e' := a)) (hSp.mono_bdd (M' := M₁) (e' := a))).mono
        (by omega) le_rfl le_rfl
    have bX : BitSeq.Bounded X B (12 * (M₁ + 1) * (5 * m + 2) ^ 2 + M₁) (a + 7) := hX.mono_bdd
    have rX := (DerivesEach.eqSeqs_refl (hyps := hyps) bX).mono_depth (d' := D)
    have mid := ((h₂ (sumBlock B) B X X (uadd Wp (uadd Yn Zn)) (uadd Wn (uadd Yp Zp)) m
      (12 * (M₁ + 1) * (5 * m + 2) ^ 2 + M₁) (a + 7) hb1 hb2 bX bX bl.mono_bdd
      br.mono_bdd).of_le le_rfl (polyBound_mono (n' := 4 * m + 2) (by omega) le_rfl)).apply
        (D := D) (r := 4 * m) (by omega)
        ((mulAssoc_length_umulCongrLaw_hyps _ _ _ _ _ _ _).trans (by omega)) (rX.append eW)
    have fin : DerivesEach hyps D _
        (BitSeq.eqSeqs (uadd Lp (uadd Un Tn)) (uadd Ln (uadd Up Tp)) m) :=
      left.eqSeqs_trans (mid.eqSeqs_trans right.eqSeqs_symm)
    exact fin
  case hf => poly_bdd

/-! #### (ii) Sizes and depths of the operands of distributivity -/

section MulAddBounds

variable {V : Type u}

/-- The size bound of a sum `addI y z` of two interfaces of width `< k` and size `≤ M`. -/
@[blueprint "aux:arithimpl-mulp-add-sumsize"
  (statement := /-- $\mathrm{mulAddSumSize}(k,M):=30\,(12\,(2M+3)\,k^2+1)(k+1)^3$: the bound
    for the size of $\mathsf{Add}(y,z)$ for $B$-interfaces $y,z$ of size $\le M$,
    $B+1\le k$. -/)]
def mulAddSumSize (k M : ℕ) : ℕ := 30 * (12 * (2 * M + 3) * k ^ 2 + 1) * (k + 1) ^ 3

/-- The common size bound of the operands of the distributive law: the magnitude sequence of
`x`, the parts of `y`, `z`, of their sum `w`, of the three products, and the sums of the parts
of `y` and `z`. -/
@[blueprint "aux:arithimpl-mulp-add-size"
  (statement := /-- $\mathrm{mulAddSize}(k,M):=2\,\mathrm{mulISize}(k,s+M+1)+
    2\,\mathrm{mulISize}(k,M)+2s+12\,(2M+3)(5k+2)^2+2M+4$ with
    $s=\mathrm{mulAddSumSize}(k,M)$: a common bound for the sizes of the bits of the operands
    of the distributive law (the magnitude sequence of $x$; the parts of $y$, $z$,
    $w=\mathsf{Add}(y,z)$, $\mathsf{Mul}(x,y)$, $\mathsf{Mul}(x,z)$,
    $\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,w)$; the sums $y^\pm+z^\pm$ below $5k+2$). -/)]
def mulAddSize (k M : ℕ) : ℕ :=
  2 * mulPkgISize k (mulAddSumSize k M + M + 1) + 2 * mulPkgISize k M + 2 * mulAddSumSize k M +
    12 * (2 * M + 3) * (5 * k + 2) ^ 2 + 2 * M + 4

@[blueprint "aux:arithimpl-mulp-polybdd-add-sumsize"
  (statement := /-- $\mathrm{mulAddSumSize}$ is polynomially bounded. -/)]
theorem polyBdd_mulAddSumSize : PolyBdd mulAddSumSize := by
  unfold mulAddSumSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) =>
    `(tactic| with_reducible apply PolyBdd.comp polyBdd_mulAddSumSize)

-- HINT: [A] same shape as `polyBdd_mulAddSumSize` above (unfold the definition of the size
-- HINT: function, then the tactic `poly_bdd`); here the function is `mulAddSize`, whose
-- HINT: definition contains `mulPkgISize` and `mulAddSumSize`: both are registered with
-- HINT: `poly_bdd` (the `macro_rules` above), so they are not unfolded.
@[blueprint "aux:arithimpl-mulp-polybdd-add-size"
  (statement := /-- $\mathrm{mulAddSize}$ is polynomially bounded. -/)]
theorem polyBdd_mulAddSize : PolyBdd mulAddSize := by
  unfold mulAddSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_mulAddSize)

@[blueprint "aux:arithimpl-mulp-add-size-depth-addi"
  (statement := /-- For $B$-interfaces $y,z$ of size $\le M$ and depth $\le e$ and
    $k\ge B+1$: $|\mathsf{Add}(y,z)|\le\mathrm{mulAddSumSize}(k,M)$ and
    $\mathrm{dp}(\mathsf{Add}(y,z))\le e+19$. -/)]
theorem mulAdd_size_depth_addI {B : ℕ} {y z : Interface V B} {k M e : ℕ} (hk : B + 1 ≤ k)
    (hy : y.size ≤ M) (hz : z.size ≤ M) (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) :
    (addI y z).size ≤ mulAddSumSize k M ∧ (addI y z).depth ≤ e + 19 := by
  have hb := bounded_sumParts hy hz hyd hzd k
  have h := size_depth_normI_of_le hk hb.1 hb.2
  exact ⟨h.1, h.2⟩

@[blueprint "aux:arithimpl-mulp-add-size-depth-pad"
  (statement := /-- For $B$-interfaces $x,y,z$ of size $\le M$ and depth $\le e$ and
    $k\ge B+1$: the two padded operands $\mathrm{pad}\,x$ and
    $\mathrm{pad}\,\mathsf{Add}(y,z)$ of the left side of distributivity (width
    $\max(B,B+1)$) have size $\le\mathrm{mulAddSumSize}(k,M)+M+1$ and depth $\le e+19$. -/)]
theorem mulAdd_size_depth_pad {B : ℕ} {x y z : Interface V B} {k M e : ℕ} (hk : B + 1 ≤ k)
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hz : z.size ≤ M) (hxd : x.depth ≤ e)
    (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) :
    ((x.pad (le_max_left B (B + 1))).size ≤ mulAddSumSize k M + M + 1 ∧
        (x.pad (le_max_left B (B + 1))).depth ≤ e + 19) ∧
      (((addI y z).pad (le_max_right B (B + 1))).size ≤ mulAddSumSize k M + M + 1 ∧
        ((addI y z).pad (le_max_right B (B + 1))).depth ≤ e + 19) := by
  have hw := mulAdd_size_depth_addI hk hy hz hyd hzd
  have h1 := mulPkg_size_depth_pad x (le_max_left B (B + 1)) hx
    (hxd.trans (by omega : e ≤ e + 19)) (by omega)
  have h2 := mulPkg_size_depth_pad (addI y z) (le_max_right B (B + 1)) hw.1 hw.2 (by omega)
  exact ⟨⟨h1.1.trans (by omega), h1.2⟩, ⟨h2.1.trans (by omega), h2.2⟩⟩

-- HINT: [A] same shape as `mulAssoc_size_depth_left` above (the bounds of the two padded
-- HINT: operands, then `mulPkg_size_depth_mulI` for their product); here the two operands are
-- HINT: bounded together by `mulAdd_size_depth_pad`, at the size
-- HINT: `mulAddSumSize k M + M + 1` and the depth `e + 19`, their width is
-- HINT: `max B (B + 1) ≤ k` (by `omega` from `hk`), and `e + 19 + 15 = e + 34`.
-- HINT: `mulAdd_size_depth_pad (hk : B + 1 ≤ k) (hx : x.size ≤ M) (hy : y.size ≤ M)
-- HINT:   (hz : z.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) :
-- HINT:   ((x.pad (le_max_left B (B + 1))).size ≤ mulAddSumSize k M + M + 1 ∧
-- HINT:     (x.pad (le_max_left B (B + 1))).depth ≤ e + 19) ∧
-- HINT:   (((addI y z).pad (le_max_right B (B + 1))).size ≤ mulAddSumSize k M + M + 1 ∧
-- HINT:     ((addI y z).pad (le_max_right B (B + 1))).depth ≤ e + 19)`;
-- HINT: `mulPkg_size_depth_mulI (hk : B ≤ k) (hx : x.size ≤ M) (hy : y.size ≤ M)
-- HINT:   (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
-- HINT:   (mulI x y).size ≤ mulPkgISize k M ∧ (mulI x y).depth ≤ e + 15`.
@[blueprint "aux:arithimpl-mulp-add-size-depth-left"
  (statement := /-- For $B$-interfaces $x,y,z$ of size $\le M$ and depth $\le e$ and
    $k\ge B+1$: the left side
    $l=\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Add}(y,z))$ of distributivity has
    size $\le\mathrm{mulISize}(k,\mathrm{mulAddSumSize}(k,M)+M+1)$ and depth $\le e+34$. -/)]
theorem mulAdd_size_depth_left {B : ℕ} {x y z : Interface V B} {k M e : ℕ} (hk : B + 1 ≤ k)
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hz : z.size ≤ M) (hxd : x.depth ≤ e)
    (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) :
    (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))).size ≤
        mulPkgISize k (mulAddSumSize k M + M + 1) ∧
      (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))).depth ≤
        e + 34 := by
  obtain ⟨hx', hw'⟩ := mulAdd_size_depth_pad hk hx hy hz hxd hyd hzd
  exact mulPkg_size_depth_mulI (k := k) (by omega) hx'.1 hw'.1 hx'.2 hw'.2

@[blueprint "aux:arithimpl-mulp-add-bounded-parts"
  (statement := /-- For an interface $y$ of size $\le M$ and depth $\le e$ and all $k,n$: the
    parts $y^+,y^-$ are $(n,\mathrm{mulAddSize}(k,M),e+21)$-bounded. -/)]
theorem mulAdd_bounded_parts {B : ℕ} {y : Interface V B} {M e : ℕ} (hy : y.size ≤ M)
    (hyd : y.depth ≤ e) (k n : ℕ) :
    BitSeq.Bounded (posPart y) n (mulAddSize k M) (e + 21) ∧
      BitSeq.Bounded (negPart y) n (mulAddSize k M) (e + 21) := by
  have h := bounded_parts hy hyd n
  have hs : 2 * M + 2 ≤ mulAddSize k M := by
    unfold mulAddSize
    omega
  exact ⟨h.1.mono le_rfl hs (by omega), h.2.mono le_rfl hs (by omega)⟩

-- HINT: [A] same shape as `mulAdd_bounded_parts` above (a bound that holds at every horizon,
-- HINT: relaxed with `BitSeq.Bounded.mono`; the size inequality after `unfold mulAddSize` is
-- HINT: linear arithmetic, `omega`); here the sequence is the magnitude sequence of `x`:
-- HINT: `magSeq_bounded (hM : x.size ≤ M) (he : x.depth ≤ e) (n : ℕ) :
-- HINT:   BitSeq.Bounded (magSeq x) n (M + 1) (e + 1)`.
-- HINT: Counting: `M + 1 ≤ 2 * M + 4`, the last two summands of `mulAddSize k M`, and
-- HINT: `e + 1 ≤ e + 21`.
-- HINT: `BitSeq.Bounded.mono (h : BitSeq.Bounded X n M e) (hn : n' ≤ n) (hM : M ≤ M')
-- HINT:   (he : e ≤ e') : BitSeq.Bounded X n' M' e'`.
@[blueprint "aux:arithimpl-mulp-add-bounded-magseq"
  (statement := /-- For an interface $x$ of size $\le M$ and depth $\le e$ and all $k,n$: the
    magnitude sequence $|x|$ is $(n,\mathrm{mulAddSize}(k,M),e+21)$-bounded. -/)]
theorem mulAdd_bounded_magSeq {B : ℕ} {x : Interface V B} {M e : ℕ} (hx : x.size ≤ M)
    (hxd : x.depth ≤ e) (k n : ℕ) :
    BitSeq.Bounded (magSeq x) n (mulAddSize k M) (e + 21) := by
  have h := magSeq_bounded hx hxd n
  have hs : M + 1 ≤ mulAddSize k M := by
    unfold mulAddSize
    omega
  exact h.mono le_rfl hs (by omega)

-- HINT: [A] same shape as `mulAdd_bounded_parts` above (the bound `bounded_parts` of the
-- HINT: parts of an interface, relaxed with `BitSeq.Bounded.mono`; the size inequality after
-- HINT: `unfold mulAddSize` is linear arithmetic); here the interface is `addI y z`, whose
-- HINT: size and depth come from
-- HINT: `mulAdd_size_depth_addI (hk : B + 1 ≤ k) (hy : y.size ≤ M) (hz : z.size ≤ M)
-- HINT:   (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) :
-- HINT:   (addI y z).size ≤ mulAddSumSize k M ∧ (addI y z).depth ≤ e + 19`.
-- HINT: Counting: `bounded_parts` gives the size `2 * mulAddSumSize k M + 2`, at most the third
-- HINT: summand of `mulAddSize k M` plus `4`, and the depth `e + 19 + 2 = e + 21`.
-- HINT: `bounded_parts (hM : x.size ≤ M) (he : x.depth ≤ e) (n : ℕ) :
-- HINT:   BitSeq.Bounded (posPart x) n (2 * M + 2) (e + 2) ∧
-- HINT:   BitSeq.Bounded (negPart x) n (2 * M + 2) (e + 2)`;
-- HINT: `BitSeq.Bounded.mono (h : BitSeq.Bounded X n M e) (hn : n' ≤ n) (hM : M ≤ M')
-- HINT:   (he : e ≤ e') : BitSeq.Bounded X n' M' e'`.
@[blueprint "aux:arithimpl-mulp-add-bounded-parts-addi"
  (statement := /-- For $B$-interfaces $y,z$ of size $\le M$ and depth $\le e$, $k\ge B+1$ and
    every $n$: the parts of $w=\mathsf{Add}(y,z)$ are
    $(n,\mathrm{mulAddSize}(k,M),e+21)$-bounded. -/)]
theorem mulAdd_bounded_parts_addI {B : ℕ} {y z : Interface V B} {k M e : ℕ} (hk : B + 1 ≤ k)
    (hy : y.size ≤ M) (hz : z.size ≤ M) (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) (n : ℕ) :
    BitSeq.Bounded (posPart (addI y z)) n (mulAddSize k M) (e + 21) ∧
      BitSeq.Bounded (negPart (addI y z)) n (mulAddSize k M) (e + 21) := by
  have h := mulAdd_size_depth_addI hk hy hz hyd hzd
  have hb := bounded_parts h.1 h.2 n
  have hs : 2 * mulAddSumSize k M + 2 ≤ mulAddSize k M := by
    unfold mulAddSize
    omega
  exact ⟨hb.1.mono le_rfl hs (by omega), hb.2.mono le_rfl hs (by omega)⟩

-- HINT: [A] same shape as `mulAdd_bounded_parts` above (a bound of the library, relaxed with
-- HINT: `BitSeq.Bounded.mono`; the size inequality after `unfold mulAddSize` is linear
-- HINT: arithmetic); here the sequences are the sums of the parts of `y` and `z`, at the
-- HINT: horizon `5 * k + 2`:
-- HINT: `bounded_sumParts (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e)
-- HINT:   (hyd : y.depth ≤ e) (n : ℕ) :
-- HINT:   BitSeq.Bounded (uadd (posPart x) (posPart y)) n (12 * (2 * M + 3) * n ^ 2) (e + 9) ∧
-- HINT:   BitSeq.Bounded (uadd (negPart x) (negPart y)) n (12 * (2 * M + 3) * n ^ 2) (e + 9)`.
-- HINT: Counting: at `n := 5 * k + 2` the size `12 * (2 * M + 3) * (5 * k + 2) ^ 2` is the fourth
-- HINT: summand of `mulAddSize k M`, and `e + 9 ≤ e + 21`.
-- HINT: `BitSeq.Bounded.mono (h : BitSeq.Bounded X n M e) (hn : n' ≤ n) (hM : M ≤ M')
-- HINT:   (he : e ≤ e') : BitSeq.Bounded X n' M' e'`.
@[blueprint "aux:arithimpl-mulp-add-bounded-sumparts"
  (statement := /-- For interfaces $y,z$ of size $\le M$ and depth $\le e$ and every $k$: the
    sums $y^++z^+$ and $y^-+z^-$ are $(5k+2,\mathrm{mulAddSize}(k,M),e+21)$-bounded. -/)]
theorem mulAdd_bounded_sumParts {B : ℕ} {y z : Interface V B} {M e : ℕ} (hy : y.size ≤ M)
    (hz : z.size ≤ M) (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) (k : ℕ) :
    BitSeq.Bounded (uadd (posPart y) (posPart z)) (5 * k + 2) (mulAddSize k M) (e + 21) ∧
      BitSeq.Bounded (uadd (negPart y) (negPart z)) (5 * k + 2) (mulAddSize k M) (e + 21) := by
  have h := bounded_sumParts hy hz hyd hzd (5 * k + 2)
  have hs : 12 * (2 * M + 3) * (5 * k + 2) ^ 2 ≤ mulAddSize k M := by
    unfold mulAddSize
    omega
  exact ⟨h.1.mono le_rfl hs (by omega), h.2.mono le_rfl hs (by omega)⟩

-- HINT: [A] same shape as `mulAdd_bounded_parts` above (the bound `bounded_parts` of the
-- HINT: parts of an interface, relaxed with `BitSeq.Bounded.mono`; the size inequality after
-- HINT: `unfold mulAddSize` is linear arithmetic); here the interface is the product `mulI x y`,
-- HINT: whose size and depth come from
-- HINT: `mulPkg_size_depth_mulI (hk : B ≤ k) (hx : x.size ≤ M) (hy : y.size ≤ M)
-- HINT:   (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
-- HINT:   (mulI x y).size ≤ mulPkgISize k M ∧ (mulI x y).depth ≤ e + 15`.
-- HINT: Counting: `bounded_parts` gives the size `2 * mulPkgISize k M + 2`, at most the second
-- HINT: summand of `mulAddSize k M` plus `4`, and the depth `e + 15 + 2 = e + 17 ≤ e + 36`.
-- HINT: `bounded_parts (hM : x.size ≤ M) (he : x.depth ≤ e) (n : ℕ) :
-- HINT:   BitSeq.Bounded (posPart x) n (2 * M + 2) (e + 2) ∧
-- HINT:   BitSeq.Bounded (negPart x) n (2 * M + 2) (e + 2)`;
-- HINT: `BitSeq.Bounded.mono (h : BitSeq.Bounded X n M e) (hn : n' ≤ n) (hM : M ≤ M')
-- HINT:   (he : e ≤ e') : BitSeq.Bounded X n' M' e'`.
@[blueprint "aux:arithimpl-mulp-add-bounded-parts-muli"
  (statement := /-- For $B$-interfaces $x,y$ of size $\le M$ and depth $\le e$, $k\ge B$ and
    every $n$: the parts of $\mathsf{Mul}(x,y)$ are
    $(n,\mathrm{mulAddSize}(k,M),e+36)$-bounded. -/)]
theorem mulAdd_bounded_parts_mulI {B : ℕ} {x y : Interface V B} {k M e : ℕ} (hk : B ≤ k)
    (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) (n : ℕ) :
    BitSeq.Bounded (posPart (mulI x y)) n (mulAddSize k M) (e + 36) ∧
      BitSeq.Bounded (negPart (mulI x y)) n (mulAddSize k M) (e + 36) := by
  have h := mulPkg_size_depth_mulI hk hx hy hxd hyd
  have hb := bounded_parts h.1 h.2 n
  have hs : 2 * mulPkgISize k M + 2 ≤ mulAddSize k M := by
    unfold mulAddSize
    omega
  exact ⟨hb.1.mono le_rfl hs (by omega), hb.2.mono le_rfl hs (by omega)⟩

-- HINT: [A] same shape as `mulAdd_bounded_parts` above (the bound `bounded_parts` of the
-- HINT: parts of an interface, relaxed with `BitSeq.Bounded.mono`; the size inequality after
-- HINT: `unfold mulAddSize` is linear arithmetic); here the interface is the left side of
-- HINT: distributivity, whose size and depth come from
-- HINT: `mulAdd_size_depth_left (hk : B + 1 ≤ k) (hx : x.size ≤ M) (hy : y.size ≤ M)
-- HINT:   (hz : z.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) :
-- HINT:   (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))).size ≤
-- HINT:     mulPkgISize k (mulAddSumSize k M + M + 1) ∧
-- HINT:   (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))).depth ≤
-- HINT:     e + 34`.
-- HINT: Counting: `bounded_parts` gives the size
-- HINT: `2 * mulPkgISize k (mulAddSumSize k M + M + 1) + 2`, at most the first summand of
-- HINT: `mulAddSize k M` plus `4`, and the depth `e + 34 + 2 = e + 36`.
-- HINT: `bounded_parts (hM : x.size ≤ M) (he : x.depth ≤ e) (n : ℕ) :
-- HINT:   BitSeq.Bounded (posPart x) n (2 * M + 2) (e + 2) ∧
-- HINT:   BitSeq.Bounded (negPart x) n (2 * M + 2) (e + 2)`;
-- HINT: `BitSeq.Bounded.mono (h : BitSeq.Bounded X n M e) (hn : n' ≤ n) (hM : M ≤ M')
-- HINT:   (he : e ≤ e') : BitSeq.Bounded X n' M' e'`.
@[blueprint "aux:arithimpl-mulp-add-bounded-parts-left"
  (statement := /-- For $B$-interfaces $x,y,z$ of size $\le M$ and depth $\le e$, $k\ge B+1$
    and every $n$: the parts of the left side
    $l=\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Add}(y,z))$ of distributivity are
    $(n,\mathrm{mulAddSize}(k,M),e+36)$-bounded. -/)]
theorem mulAdd_bounded_parts_left {B : ℕ} {x y z : Interface V B} {k M e : ℕ}
    (hk : B + 1 ≤ k) (hx : x.size ≤ M) (hy : y.size ≤ M) (hz : z.size ≤ M) (hxd : x.depth ≤ e)
    (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) (n : ℕ) :
    BitSeq.Bounded
        (posPart (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))))
        n (mulAddSize k M) (e + 36) ∧
      BitSeq.Bounded
        (negPart (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))))
        n (mulAddSize k M) (e + 36) := by
  have h := mulAdd_size_depth_left hk hx hy hz hxd hyd hzd
  have hb := bounded_parts h.1 h.2 n
  have hs : 2 * mulPkgISize k (mulAddSumSize k M + M + 1) + 2 ≤ mulAddSize k M := by
    unfold mulAddSize
    omega
  exact ⟨hb.1.mono le_rfl hs (by omega), hb.2.mono le_rfl hs (by omega)⟩

-- HINT: [B] same shape as `length_partsNonnegLaw_hyps` of `TC0SubExp/ArithImpl/AddLaws.lean`
-- HINT: (the hypotheses of the law are a list with one entry), which is
-- HINT:   theorem length_partsNonnegLaw_hyps {B : ℕ} (x : Interface V B) (n : ℕ) :
-- HINT:       (partsNonnegLaw x n).hyps.length ≤ 1 := by
-- HINT:     simp only [partsNonnegLaw, List.length_cons, List.length_nil]
-- HINT:     omega
-- HINT: Here two laws are treated at once (a conjunction: one such argument for each part): the
-- HINT: laws `mulPartsLaw x y n`, with the hypotheses `[x.nnSeq]`, and `mulPartsNegLaw x y n`,
-- HINT: with the hypotheses `[[] ⟹ [x.sign]]`.
@[blueprint "aux:arithimpl-mulp-length-mulparts-hyps"
  (statement := /-- The two laws of the parts of a product have one hypothesis sequent
    each. -/)]
theorem mulAdd_length_mulPartsLaw_hyps {B : ℕ} (x y : Interface V B) (n : ℕ) :
    (mulPartsLaw x y n).hyps.length ≤ 1 ∧ (mulPartsNegLaw x y n).hyps.length ≤ 1 := by
  constructor <;>
    simp only [mulPartsLaw, mulPartsNegLaw, List.length_cons, List.length_nil] <;>
    omega

-- HINT: [C] rewriting below a function symbol, and the rewriting of a number; no induction.
-- HINT: `magSeq_pad (x : Interface V B) (h : B ≤ B') : magSeq (x.pad h) = magSeq x`,
-- HINT: `posPart_pad (x : Interface V B) (h : B ≤ B') : posPart (x.pad h) = posPart x`,
-- HINT: `negPart_pad (x : Interface V B) (h : B ≤ B') : negPart (x.pad h) = negPart x`; after
-- HINT: these rewritings the number `max B (B + 1)` occurs only as the first argument of `umul`
-- HINT: (not in a type any more) and can be rewritten with
-- HINT: `max_eq_right : a ≤ b → max a b = b` at `Nat.le_succ B : B ≤ B + 1`.
@[blueprint "aux:arithimpl-mulp-add-umul-pad"
  (statement := /-- For a $B$-interface $x$ and a $(B+1)$-interface $w$: the unsigned products
    $\mathrm{umul}_{\max(B,B+1)}(|\mathrm{pad}\,x|,(\mathrm{pad}\,w)^\pm)$ of the left side of
    distributivity are the bit sequences $\mathrm{umul}_{B+1}(|x|,w^\pm)$ (padding does not
    change the magnitude sequence and the parts, and $\max(B,B+1)=B+1$). -/)]
theorem mulAdd_umul_pad {B : ℕ} (x : Interface V B) (w : Interface V (B + 1)) :
    umul (max B (B + 1)) (magSeq (x.pad (le_max_left B (B + 1))))
        (posPart (w.pad (le_max_right B (B + 1)))) = umul (B + 1) (magSeq x) (posPart w) ∧
      umul (max B (B + 1)) (magSeq (x.pad (le_max_left B (B + 1))))
        (negPart (w.pad (le_max_right B (B + 1)))) = umul (B + 1) (magSeq x) (negPart w) := by
  rw [magSeq_pad, posPart_pad, negPart_pad, max_eq_right (Nat.le_succ B)]
  exact ⟨rfl, rfl⟩

end MulAddBounds

@[blueprint "aux:arithimpl-mulp-add-rep"
  (statement := /-- \emph{The left side of distributivity represents the pair of the right
    side.} There is $c$ such that for $B$-interfaces $x,y,z$ of size $\le M$ and depth $\le e$,
    $m\ge B+1$ and every $\mathcal H$: with
    $l=\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Add}(y,z))$, $u=\mathsf{Mul}(x,y)$,
    $v=\mathsf{Mul}(x,z)$,
    \[ l^++(u^-+v^-)\equiv_ml^-+(u^++v^+) \]
    is derivable from $\mathcal H$ with depth $e+71$ and size $c\,((m+1)(M+1))^c$. (A case
    distinction on $x^\pm$: the parts of the three products are the products of $|x|$ with the
    parts of the second factors, exchanged if $x^\pm$ is true; the sum
    $w=\mathsf{Add}(y,z)$ represents $(y^++z^+,y^-+z^-)$; the unsigned core.) -/)]
theorem mulAdd_rep_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y z : Interface V B) (m M e : ℕ), B + 1 ≤ m → x.size ≤ M → y.size ≤ M → z.size ≤ M →
    x.depth ≤ e → y.depth ≤ e → z.depth ≤ e →
    DerivesEach hyps (e + 71) (c * ((m + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs
        (uadd (posPart (mulI (x.pad (le_max_left B (B + 1)))
            ((addI y z).pad (le_max_right B (B + 1)))))
          (uadd (negPart (mulI x y)) (negPart (mulI x z))))
        (uadd (negPart (mulI (x.pad (le_max_left B (B + 1)))
            ((addI y z).pad (le_max_right B (B + 1)))))
          (uadd (posPart (mulI x y)) (posPart (mulI x z)))) m) := by
  obtain ⟨c₁, h₁⟩ := mulPartsLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := mulPartsNegLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := umulWidthLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := normRepLaw_derivable_of_le.{u}
  obtain ⟨c₅, h₅⟩ := sumParts_high_derivesEach.{u}
  obtain ⟨c₆, h₆⟩ := mulAdd_core_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y z m M e hm hx hy hz hxd
    hyd hzd => DerivesEach.mono_bounds ?core le_rfl (hc m M)⟩
  case core =>
    /-- Notation: $w=\mathsf{Add}(y,z)$ (width $B+1$, depth $\le e+19$), $l$ the left side
    (depth $\le e+34$), $u=\mathsf{Mul}(x,y)$, $v=\mathsf{Mul}(x,z)$, $X=|x|$; $b=b(B)$,
    $b'=b(B+1)$. All operands have size $\le\mathrm{mulAddSize}(m,M)$; $X$ and the parts of
    $w,y,z$ have depth $\le e+21$, the parts of $l,u,v$ depth $\le e+36$. -/
    have hb1 := one_le_sumBlock B
    have hb2 := le_two_pow_sumBlock B
    have hb3 := two_pow_sumBlock_le B
    have hb1' := one_le_sumBlock (B + 1)
    have hb2' := le_two_pow_sumBlock (B + 1)
    have hb3' := two_pow_sumBlock_le (B + 1)
    have hpad := mulAdd_size_depth_pad (k := m) hm hx hy hz hxd hyd hzd
    have bX := mulAdd_bounded_magSeq hx hxd m
    have bw := mulAdd_bounded_parts_addI (k := m) hm hy hz hyd hzd
    have by' := mulAdd_bounded_parts hy hyd m
    have bz := mulAdd_bounded_parts hz hzd m
    have bs := mulAdd_bounded_sumParts hy hz hyd hzd m
    have bl := mulAdd_bounded_parts_left (k := m) hm hx hy hz hxd hyd hzd m
    have bu := mulAdd_bounded_parts_mulI (k := m) (by omega) hx hy hxd hyd m
    have bv := mulAdd_bounded_parts_mulI (k := m) (by omega) hx hz hxd hzd m
    /-- The number of partial products of the left side is lowered from $B+1$ to $B$ ($X_B$ is
    the formula $\bot$): $\mathrm{umul}_{B+1}(X,Q)\equiv_m\mathrm{umul}_B(X,Q)$ for
    $Q=w^+,w^-$. -/
    have wd : ∀ Q : BitSeq V, (∀ n, BitSeq.Bounded Q n (mulAddSize m M) (e + 21)) →
        DerivesEach hyps (e + 71) (m * 2 + c₃ * ((6 * m + 2 + 1) * (mulAddSize m M + 1)) ^ c₃)
          (BitSeq.eqSeqs (umul (B + 1) (magSeq x) Q) (umul B (magSeq x) Q) m) := fun Q hQ =>
      ((h₃ (sumBlock B) (sumBlock (B + 1)) B (B + 1) (magSeq x) Q m (mulAddSize m M) (e + 21)
        hb1 hb1' (Nat.le_succ B) hb2 hb2' (bX _) (hQ _)).of_le le_rfl
          (polyBound_mono (n' := 6 * m + 2) (by omega) le_rfl)).apply
        (hyps := hyps) (D := e + 71) (r := m) (by omega)
        ((mulAssoc_length_umulWidthLaw_hyps _ _ _ _ _ _ _).trans hm)
        ((mulPkg_magSeq_high_derivesEach x le_rfl (B + 1)).mono_depth (d' := e + 71))
    have wdp := wd (posPart (addI y z)) fun n => (bw n).1
    have wdn := wd (negPart (addI y z)) fun n => (bw n).2
    /-- The sum $w$ is the normal form of $(y^++z^+,y^-+z^-)$ at the width $B+1$ and
    represents this pair: $w^++(y^-+z^-)\equiv_mw^-+(y^++z^+)$. -/
    have hzyz := (h₅ hyps y z B m M e le_rfl le_rfl hy hz hyd hzd).mono_depth (d' := e + 71)
    have repw : DerivesEach hyps (e + 71) _
        (BitSeq.eqSeqs (uadd (posPart (addI y z)) (uadd (negPart y) (negPart z)))
          (uadd (negPart (addI y z)) (uadd (posPart y) (posPart z))) m) :=
      (h₄ (uadd (posPart y) (posPart z)) (uadd (negPart y) (negPart z)) (B + 1) m m
        (mulAddSize m M) (e + 21) hm le_rfl (bs.1.mono (by omega) le_rfl le_rfl)
        (bs.2.mono (by omega) le_rfl le_rfl)).apply (r := 2 * m) (by omega)
        (length_normRepLaw_hyps _ _ _ _) hzyz
    /-- Case $x^\pm\Rightarrow$: the parts of the three products are the products of $X$ with
    the parts of the second factors. -/
    have caseP : DerivesEach (insert ([x.sign] ⟹ []) hyps) (e + 71) _
        (BitSeq.eqSeqs
          (uadd (posPart (mulI (x.pad (le_max_left B (B + 1)))
              ((addI y z).pad (le_max_right B (B + 1)))))
            (uadd (negPart (mulI x y)) (negPart (mulI x z))))
          (uadd (negPart (mulI (x.pad (le_max_left B (B + 1)))
              ((addI y z).pad (le_max_right B (B + 1)))))
            (uadd (posPart (mulI x y)) (posPart (mulI x z)))) m) :=
      have hs : DerivesEach (insert ([x.sign] ⟹ []) hyps) (e + 71) (M + 1) [[x.sign] ⟹ []] :=
        DerivesEach.single (derives_zero_of_hyp (Set.mem_insert _ _)
          (bdd_mono (size_depth_sign_le hx hxd)))
      have pl := ((h₁ (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))
        m (mulAddSumSize m M + M + 1) (e + 19) hpad.1.1 hpad.2.1 hpad.1.2 hpad.2.2).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
          (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).1 hs
      have pu := ((h₁ x y m M e hx hy hxd hyd).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
          (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).1 hs
      have pv := ((h₁ x z m M e hx hz hxd hzd).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
          (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).1 hs
      h₆ _ B (magSeq x) _ _ _ _ _ _ (posPart (addI y z)) (negPart (addI y z)) (posPart y)
        (negPart y) (posPart z) (negPart z) m (mulAddSize m M) (e + 21) (e + 71) _ _ _ _
        (by omega) (by omega) (bX _) (bw _).1 (bw _).2 (by' _).1 (by' _).2 (bz _).1 (bz _).2
        bs.1 bs.2 bl.1 bl.2 bu.1 bu.2 bv.1 bv.2
        (((pl.left.eqSeqs_congr (fun _ _ => rfl)
            (fun i _ => congrFun (mulAdd_umul_pad x (addI y z)).1 i)).eqSeqs_trans
              (wdp.mono_hyps (Set.subset_insert _ _))).append
          ((pl.right.eqSeqs_congr (fun _ _ => rfl)
            (fun i _ => congrFun (mulAdd_umul_pad x (addI y z)).2 i)).eqSeqs_trans
              (wdn.mono_hyps (Set.subset_insert _ _))))
        pu pv (repw.mono_hyps (Set.subset_insert _ _))
    /-- Case $\Rightarrow x^\pm$: the two parts are exchanged in each of the three products,
    and the identity of $w$ is read from right to left. -/
    have caseN : DerivesEach (insert ([] ⟹ [x.sign]) hyps) (e + 71) _
        (BitSeq.eqSeqs
          (uadd (posPart (mulI (x.pad (le_max_left B (B + 1)))
              ((addI y z).pad (le_max_right B (B + 1)))))
            (uadd (negPart (mulI x y)) (negPart (mulI x z))))
          (uadd (negPart (mulI (x.pad (le_max_left B (B + 1)))
              ((addI y z).pad (le_max_right B (B + 1)))))
            (uadd (posPart (mulI x y)) (posPart (mulI x z)))) m) :=
      have hs : DerivesEach (insert ([] ⟹ [x.sign]) hyps) (e + 71) (M + 1) [[] ⟹ [x.sign]] :=
        DerivesEach.single (Derives.hyp_le (S := [] ⟹ [x.sign]) (L := M + 1)
          (Set.mem_insert _ _)
          (by have := size_depth_sign_le hx hxd; seq_arith)
          (by have := size_depth_sign_le hx hxd; seq_arith))
      have pl := ((h₂ (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))
        m (mulAddSumSize m M + M + 1) (e + 19) hpad.1.1 hpad.2.1 hpad.1.2 hpad.2.2).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
          (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).2 hs
      have pu := ((h₂ x y m M e hx hy hxd hyd).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
          (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).2 hs
      have pv := ((h₂ x z m M e hx hz hxd hzd).of_le le_rfl
          (polyBound_mono (n' := 2 * m) (by omega) le_rfl)).apply (D := e + 71) (r := 1)
          (by omega) (mulAdd_length_mulPartsLaw_hyps _ _ _).2 hs
      h₆ _ B (magSeq x) _ _ _ _ _ _ (negPart (addI y z)) (posPart (addI y z)) (negPart y)
        (posPart y) (negPart z) (posPart z) m (mulAddSize m M) (e + 21) (e + 71) _ _ _ _
        (by omega) (by omega) (bX _) (bw _).2 (bw _).1 (by' _).2 (by' _).1 (bz _).2 (bz _).1
        bs.2 bs.1 bl.1 bl.2 bu.1 bu.2 bv.1 bv.2
        (((pl.left.eqSeqs_congr (fun _ _ => rfl)
            (fun i _ => congrFun (mulAdd_umul_pad x (addI y z)).2 i)).eqSeqs_trans
              (wdn.mono_hyps (Set.subset_insert _ _))).append
          ((pl.right.eqSeqs_congr (fun _ _ => rfl)
            (fun i _ => congrFun (mulAdd_umul_pad x (addI y z)).1 i)).eqSeqs_trans
              (wdp.mono_hyps (Set.subset_insert _ _))))
        pu pv ((repw.mono_hyps (Set.subset_insert _ _)).eqSeqs_symm)
    /-- The case distinction on the sign bit of $x$. -/
    have fin := DerivesEach.by_cases_hyp_le (M := M) x.sign caseN caseP
      (bdd_mono (size_depth_sign_le hx hxd))
    exact fin
  case hf => poly_bdd

-- PROOF. `w := addI y z` (width `B + 1`, depth `≤ e + 19`), `l := mulI (x.pad _) (w.pad _)`
-- (width `2 W`, `W := max B (B + 1)`, depth `≤ e + 34`), `u := mulI x y`, `v := mulI x z` (width
-- `2 B`, depth `≤ e + 15`), `P := uadd (posPart u) (posPart v)`,
-- `N := uadd (negPart u) (negPart v)` (depth `≤ e + 24`). The right side is
-- `addI u v = normI P N (2 B + 1)`. `X := magSeq x`, the horizon `m := 2 B + 3`.
-- The engine `normI_eq_derivesEach` (at `(P, N)`, `w' := l`, `(P', N') := (P, N)` and
-- `e' = e + 24`; `l` has depth `≤ e' + 10`) gives `addI u v ≐ l`, and the symmetry of `≐`
-- (`mulPkg_interface_eqSeqs_symm`) the statement. Its four hypotheses:
-- (a) `P`, `N` vanish from `2 B + 1` on: `sumParts_high_derivesEach` for `u`, `v`.
-- (b) `Can(l)`: `mulI_can_derives`.
-- (c) `P + N ≡ₘ P + N`: reflexivity.
-- (d) `l` represents `(P, N)`, `uadd (posPart l) N ≡ₘ uadd (negPart l) P`:
--     `mulAdd_rep_derivesEach` (depth `e + 71`). One case distinction on `x.sign`
--     (`DerivesEach.by_cases_hyp_le`).
--     Case `x.sign ⟹` (the sign bit of `x.pad _` is `x.sign`, and `magSeq (x.pad _) = X`):
--       `posPart l ≡ umul (B + 1) X (posPart w) ≡ umul B X (posPart w)`, the same for `negPart`
--            `mulPartsLaw_derivable` (`mulAdd_umul_pad`), then `umulWidthLaw_derivable` (`X` is
--            `⊥` at `B`)
--       `posPart u ≡ umul B X (posPart y)`, …, `negPart v ≡ umul B X (negPart z)`
--            `mulPartsLaw_derivable`
--       `uadd (posPart w) (uadd (negPart y) (negPart z)) ≡
--          uadd (negPart w) (uadd (posPart y) (posPart z))`
--            `normRepLaw_derivable_of_le` for `w = normI (y⁺ + z⁺) (y⁻ + z⁻) (B + 1)`; its
--            hypotheses: `sumParts_high_derivesEach` for `y`, `z`
--       the unsigned core `mulAdd_core_derivesEach` (generic bit sequences): both sides of (d)
--       are the product of `X` with the two sides of the identity of `w`
--       (`mulAdd_half_derivesEach`: `uaddCongr_derivesEach` twice, `umulAddLaw_derivable`
--       twice; then `umulCongrLaw_derivable` in the second argument).
--     Case `⟹ x.sign`: `mulPartsNegLaw_derivable` exchanges the two parts in each of the three
--       products; the same core with the parts of `w`, `y`, `z` exchanged and the identity of
--       `w` read from right to left (`DerivesEach.eqSeqs_symm`).
-- Depth: the engine at `e' = e + 24` (`e + 72`); in (d): the parts of `l` at operands of depth
-- `e + 19` (`e + 67`); `umulWidthLaw` at operands of depth `e + 21` (`e + 64`); the core at
-- `a = e + 21`: `umulAddLaw` (`a + 50 = e + 71`), the congruence of the product at operands of
-- depth `a + 7` (`e + 70`), the congruences of addition (`≤ a + 37`); `normRepLaw` at a pair of
-- depth `≤ e + 21` (`e + 49`).
@[blueprint "aux:arithimpl-mul-muli-add"
  (statement := /-- There is $c$ such that for $B$-interfaces $x,y,z$ of size $\le M$ and
    depth $\le e$ and every $\mathcal H$: each sequent of
    $\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Add}(y,z))\doteq
    \mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))$ (the multiplication on the left at width
    $B+1$) is derivable from $\mathcal H$ with depth $e+78$ and size $c\,((B+1)(M+1))^c$. -/)]
theorem mulI_add_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {B : ℕ} (hyps : Set (Sequent V))
    (x y z : Interface V B) (M e : ℕ), x.size ≤ M → y.size ≤ M → z.size ≤ M → x.depth ≤ e →
    y.depth ≤ e → z.depth ≤ e →
    DerivesEach hyps (e + 78) (c * ((B + 1) * (M + 1)) ^ c)
      (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1))) ≐
        addI (mulI x y) (mulI x z)) := by
  obtain ⟨c₁, h₁⟩ := mulAdd_rep_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := normI_eq_derivesEach.{u}
  obtain ⟨c₃, h₃⟩ := sumParts_high_derivesEach.{u}
  obtain ⟨c₄, h₄⟩ := mulI_can_derives.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V B} hyps x y z M e hx hy hz hxd hyd
    hzd => DerivesEach.mono_bounds ?core le_rfl (hc B M)⟩
  case core =>
    /-- Notation: $l$ the left side (width $2\max(B,B+1)=2B+2$, depth $\le e+34$),
    $u=\mathsf{Mul}(x,y)$, $v=\mathsf{Mul}(x,z)$ (width $2B$, depth $\le e+15$),
    $P=u^++v^+$, $N=u^-+v^-$ (depth $\le e+24$); the right side is
    $\mathrm{norm}_{2B+1}(P,N)$; the horizon is $m=2B+3$. -/
    have hu := mulPkg_size_depth_mulI (k := 2 * B + 3) (by omega) hx hy hxd hyd
    have hv := mulPkg_size_depth_mulI (k := 2 * B + 3) (by omega) hx hz hxd hzd
    have hl := mulAdd_size_depth_left (k := 2 * B + 3) (by omega) hx hy hz hxd hyd hzd
    have hpad := mulAdd_size_depth_pad (k := 2 * B + 3) (by omega) hx hy hz hxd hyd hzd
    have hb := bounded_sumParts hu.1 hv.1 hu.2 hv.2 (2 * B + 3)
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (2 * mulPkgISize (2 * B + 3) M + 3) * (2 * B + 3) ^ 2 +
        mulPkgISize (2 * B + 3) (mulAddSumSize (2 * B + 3) M + M + 1) := ⟨_, rfl⟩
    have bP : BitSeq.Bounded (uadd (posPart (mulI x y)) (posPart (mulI x z))) (2 * B + 3) K
        (e + 24) := hb.1.mono_bdd
    have bN : BitSeq.Bounded (uadd (negPart (mulI x y)) (negPart (mulI x z))) (2 * B + 3) K
        (e + 24) := hb.2.mono_bdd
    /-- (a) $P$ and $N$ vanish from $2B+1$ on. -/
    have hzero := (h₃ hyps (mulI x y) (mulI x z) (2 * B) (2 * B + 3) (mulPkgISize (2 * B + 3) M)
      (e + 15) le_rfl le_rfl hu.1 hv.1 hu.2 hv.2).mono_depth (d' := e + 24 + 48)
    /-- (b) The left side is canonical. -/
    have hcan := (h₄ hyps (x.pad (le_max_left B (B + 1)))
      ((addI y z).pad (le_max_right B (B + 1))) (mulAddSumSize (2 * B + 3) M + M + 1) (e + 19)
      hpad.1.1 hpad.2.1 hpad.1.2 hpad.2.2).mono_bounds (by omega : e + 19 + 18 ≤ e + 24 + 48)
      (polyBound_mono (n' := 2 * B + 3) (by omega) le_rfl)
    /-- (c) The pair $(P,N)$ is equivalent to itself, and (d) the left side represents it. -/
    have hrefl := (DerivesEach.eqSeqs_refl (hyps := hyps) (bounded_uadd bP bN)).mono_depth
      (d' := e + 24 + 48)
    have hrep := (h₁ hyps x y z (2 * B + 3) M e (by omega) hx hy hz hxd hyd hzd).mono_depth
      (d' := e + 24 + 48)
    /-- The engine: the normal form of $(P,N)$ is equal to the canonical interface $l$ that
    represents $(P,N)$; then the symmetry of the equality judgement. -/
    have key := h₂ hyps _ _
      (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1)))) _ _
      (2 * B + 3) K (e + 24) _ _ _ _ (W := 2 * B + 1) (by omega) bP bN (hl.1.trans (by omega))
      (hl.2.trans (by omega)) bP.mono_bdd bN.mono_bdd hzero hcan hrep hrefl
    have fin : DerivesEach hyps (e + 78) _
        (mulI (x.pad (le_max_left B (B + 1))) ((addI y z).pad (le_max_right B (B + 1))) ≐
          addI (mulI x y) (mulI x z)) :=
      (mulPkg_interface_eqSeqs_symm key).mono_depth
    subst hK
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-mul-muladd-concl"
  (statement := /-- The conclusions of the distributive law for the addition template and the
    multiplication template are the sequents of
    $\mathsf{Mul}(\mathrm{pad}\,x,\mathrm{pad}\,\mathsf{Add}(y,z))\doteq
    \mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))$ for the formal inputs. -/)]
theorem mulAddLaw_concl (B : ℕ) :
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B).concl =
      (mulI ((input 0 : Interface (ArithVar 3 B) B).pad (le_max_left B (B + 1)))
          ((addI (input 1) (input 2)).pad (le_max_right B (B + 1))) ≐
        addI (mulI (input 0) (input 1)) (mulI (input 0) (input 2))) := by
  rw [← mulOf_eq_mulI addTemplate sumTemplate, ← mulOf_eq_mulI addTemplate sumTemplate,
    ← mulOf_eq_mulI addTemplate sumTemplate, ← addOf_eq_addI, ← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-mul-add-derivable"
  (statement := /-- \emph{I3 for multiplication (distributivity).} There is $c$ such that for
    every $B\ge1$ the law $\vdash\mathsf{Mul}(x,\mathsf{Add}(y,z))\doteq
    \mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))$ for the addition template and the
    multiplication template is derivable with depth $d_0$ and size $c\,B^c$. -/)]
theorem mulAddLaw_derivable : ∃ c : ℕ, ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B).Derivable
      mulD₀ (c * B ^ c) := by
  obtain ⟨c₁, h₁⟩ := mulI_add_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun B hB =>
    Law.Derivable.of_le ?core le_rfl (hc B hB)⟩
  case core =>
    /-- The formal inputs have size $B+1$ and depth $0$: depth $78\le d_0$. -/
    have hin₀ := depth_size_input (m := 3) (B := B) 0
    have hin₁ := depth_size_input (m := 3) (B := B) 1
    have hin₂ := depth_size_input (m := 3) (B := B) 2
    have key := h₁
      {H | H ∈ ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw
        B).hyps}
      (input 0) (input 1) (input 2) (B + 1) 0 hin₀.2.le hin₁.2.le hin₂.2.le hin₀.1.le hin₁.1.le
      hin₂.1.le
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := mulD₀) (by decide))
      (mulAddLaw_concl B)
    exact fin
  case hg => poly_bdd

/-! ### The assembly -/

@[blueprint "lem:arith-mul-laws-derivable"
  (statement := /-- \emph{One constant for the multiplication package.} There is $c$, at least
    $836992$ and at least the size constant of the iterated-addition package, such that for all
    $1\le B\le B'$ the eight laws of the multiplication template are derivable with depth
    $d_0=120$ and size $c\,B^c$ ($c\,B'^c$ for the padding law). (From the eight statements,
    by the monotonicity $c\,n^c\le c'\,n^{c'}$ for $c\le c'$.) -/)]
theorem mulLaws_derivable : ∃ c : ℕ, 836992 ≤ c ∧ sumPackage.c₀ ≤ c ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B).Derivable
        mulD₀ (c * B ^ c)) ∧
    (∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw B B'
        h).Derivable mulD₀ (c * B' ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B).Derivable
        mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw B).Derivable
        mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B).Derivable
        mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAddLaw B).Derivable
        mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B).Derivable
        mulD₀ (c * B ^ c)) ∧
    (∀ B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw
        B).Derivable mulD₀ (c * B ^ c)) := by
  obtain ⟨c₁, h₁⟩ := mulCanLaw_derivable
  obtain ⟨c₂, h₂⟩ := mulPaddingLaw_derivable
  obtain ⟨c₃, h₃⟩ := mulCommLaw_derivable
  obtain ⟨c₄, h₄⟩ := mulAssocLaw_derivable
  obtain ⟨c₅, h₅⟩ := mulOneLaw_derivable
  obtain ⟨c₆, h₆⟩ := mulAddLaw_derivable
  obtain ⟨c₇, h₇⟩ := sqNonnegLaw_derivable
  obtain ⟨c₈, h₈⟩ := mulEqZeroLaw_derivable
  refine ⟨836992 + sumPackage.c₀ + c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun B hB => (h₁ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B B' h hB => (h₂ B B' h hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans h))
  · exact fun B hB => (h₃ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₄ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₅ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₆ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₇ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)
  · exact fun B hB => (h₈ B hB).of_le le_rfl (ArithParts.bound_mono (by omega) hB)

/-- The multiplication package of the template `mulTemplate` over the iterated-addition package
`sumPackage`, with the depth constant `mulD₀ = 120`. Its fields I0 and I1 are proved; its eight
derivability fields are the statements of the modules `MulLaws*` (29 derivations, all
proved), and the fields of the iterated-addition package are those of `sumPackage` with the
larger constants. -/
@[blueprint "def:arith-mul-package"
  (statement := /-- The \emph{multiplication package}: the iterated-addition package of the
    templates $\mathsf{Add}_B$, $\mathsf{Sum}_{m,B}$ with the constants enlarged to $d_0=120$
    and to a size constant $c_0\ge836992$, the sign-magnitude template
    $\mathsf{Mul}_B$ (magnitude $\mathrm{umul}_B(|x|,|y|)$, the unsigned iterated sum of the
    partial products), I0 ($\mathrm{dp}\le15$, size $\le836992\,B^7$) and I1 proved, and the
    eight laws of I2, I3 from the statements of the modules on the laws of multiplication. -/)]
noncomputable def mulPackage : MulPackage where
  toSumPackage := sumPackage.relax (d := mulD₀) (c := Classical.choose mulLaws_derivable)
    (show sumD₀ ≤ mulD₀ by decide) (Classical.choose_spec mulLaws_derivable).2.1
  mul := mulTemplate
  depth_mul_le := fun B _ => (depth_mulTemplate_le B).trans (by decide)
  size_mul_le := fun B hB =>
    (size_mulTemplate_le_of_pos hB).trans
      (Nat.mul_le_mul (Classical.choose_spec mulLaws_derivable).1
        (Nat.pow_le_pow_right hB
          ((by decide : 7 ≤ 836992).trans (Classical.choose_spec mulLaws_derivable).1)))
  val_mul := fun B _ σ => val_mulTemplate B σ
  isCan_mul := fun B _ σ => isCan_mulTemplate B σ
  mulCanLaw_derivable := (Classical.choose_spec mulLaws_derivable).2.2.1
  mulPaddingLaw_derivable := (Classical.choose_spec mulLaws_derivable).2.2.2.1
  mulCommLaw_derivable := (Classical.choose_spec mulLaws_derivable).2.2.2.2.1
  mulAssocLaw_derivable := (Classical.choose_spec mulLaws_derivable).2.2.2.2.2.1
  mulOneLaw_derivable := (Classical.choose_spec mulLaws_derivable).2.2.2.2.2.2.1
  mulAddLaw_derivable := (Classical.choose_spec mulLaws_derivable).2.2.2.2.2.2.2.1
  sqNonnegLaw_derivable := (Classical.choose_spec mulLaws_derivable).2.2.2.2.2.2.2.2.1
  mulEqZeroLaw_derivable := (Classical.choose_spec mulLaws_derivable).2.2.2.2.2.2.2.2.2

@[blueprint "lem:arith-mul-package-templates"
  (statement := /-- The templates of the constructed multiplication package are the computable
    families $\mathsf{Add}_B$, $\mathsf{Sum}_{m,B}$ and $\mathsf{Mul}_B$ of the definition
    modules, and its depth constant is $120$ (by definition). -/)]
theorem mulPackage_templates :
    mulPackage.add = addTemplate ∧ mulPackage.sum = sumTemplate ∧
      mulPackage.mul = mulTemplate ∧ mulPackage.d₀ = mulD₀ :=
  ⟨rfl, rfl, rfl, rfl⟩

end ArithImpl

end TC0SubExp
