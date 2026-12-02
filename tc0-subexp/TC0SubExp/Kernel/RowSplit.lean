import TC0SubExp.Kernel.Tagged
import TC0SubExp.Kernel.RowSplitDefs
import TC0SubExp.ToMathlib.DetSplit

/-!
# Kernel K6: row splitting of the tagged determinant along one direction

The single-orbit, single-copy core of Lemma `lem:tuple` (claim SC6 of the digest). One orbit with
`D` active directions, a direction `s : Fin D`, row labels `x` and column labels `y`; the ring is
`Polynomial (MvPolynomial (Fin D) ℤ)` and `z_s = Polynomial.C (MvPolynomial.X s)`. The
definitions are in `TC0SubExp.Kernel.RowSplitDefs`.

(b) `taggedPencil_eq_stay_add_cross`:
    `taggedPencil D x y = stayMat D s x y + z_s • crossMat D s x y` (each row is its staying part
    plus `z_s` times its crossing part); the two parts do not involve `z_s`
    (`readBounded_stayMat_apply`, `readBounded_crossMat_apply`).
(c) `det_taggedPencil_eq_sum_mixed`: `det = ∑ C, z_s ^ C.card * det (mixedMat D s x y C)`, the sum
    over all sets `C` of crossing rows.
(d) `det_mixedMat_eq_zero`: the mixed determinant vanishes unless `C` is balanced
    (`C ∈ balancedSets s`); `det_taggedPencil_eq_sum_balanced` is (c) restricted to balanced sets.
(e) `det_taggedPencil_rowSplit`: for every choice of permutations `π C` adapted to the balanced
    sets `C` (`RowAdapted s C (π C)`; they exist by `exists_rowAdapted`),
    `det = ∑ C ∈ balancedSets s, ∑ c ∈ pinSet C,
       sign (π C) * z_s ^ C.card * blockFactor D s false x y C c (π C)
         * blockFactor D s true x y C c (π C)`.
    The sign is explicit: it is the sign of the row permutation that brings the rows with
    destination `g` in front of the columns of the block `g`.
    `blockMat_apply_eq`: the entries of the block matrices are the masked stripped entries, with
    the pinned labels. `blockFactor_congr` (locality): the factor of the block `g` depends on `x`
    and `y` only through their restrictions to the positions of the block `g`;
    `readBounded_blockFactor`: it does not involve `z_s`; `card_pinSet`: there are `2 ^ C.card`
    pins.

The sign is explicit rather than existential: any adapted permutation gives the identity with
its own sign (for an involution exchanging `C ∩ R_0` and `C ∩ R_1` pairwise the sign is
`(-1) ^ (C.card / 2)`); `exists_det_taggedPencil_rowSplit` is the existential form. The pins are
handled by the collapse `sum_pinSet_test_mul`: among the `2 ^ C.card` pins of `C` only the one
read off the labels passes all the tests `[x_p = c_p]`, which is equivalent to the entrywise
rewriting `[x_p = y_{p'}] = ∑_c [x_p = c] [c = y_{p'}]` of the crossing rows.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
Notes: `side s p` is the Boolean `decide (s ∈ p)`; in this
toolchain `if_pos` / `if_neg` are deprecated aliases of `ite_eq_left` / `ite_eq_right` (both
still work); `Matrix.toSquareBlock M b k` is `Matrix.of fun i j : {a // b a = k} => M ↑i ↑j`.
-/

namespace TC0SubExp.Kernel

open Finset Matrix TC0SubExp.ToMathlib

/-! ## Sanity checks of the conventions -/

-- `D = 1`: two positions, the balanced sets are `∅` and the whole set.
example : (balancedSets (0 : Fin 1)).card = 2 := by decide
example : (pinSet ({∅} : Finset (Pos 1))).card = 2 := by decide
-- `D = 2`: four positions, `1 + 2 * 2 + 1 = 6` balanced sets in each direction.
example : (balancedSets (1 : Fin 2)).card = 6 := by decide

/-! ## Unfolding lemmas -/

@[blueprint "aux:rowsplit-stay-apply"
  (statement := /-- The entries of the staying part:
    $\mathrm{Stay}_{p,p'}=[x_p=y_{p'}]\,E^{(s)}_{p,p'}$ if $p_s=p'_s$, and $0$ otherwise. -/)]
lemma stayMat_apply (D : ℕ) (s : Fin D) (x y : Pos D → Bool) (p p' : Pos D) :
    stayMat D s x y p p'
      = if side s p = side s p' then (if x p = y p' then strippedEntry D s p p' else 0)
        else 0 := rfl

@[blueprint "aux:rowsplit-cross-apply"
  (statement := /-- The entries of the crossing part:
    $\mathrm{Cross}_{p,p'}=[x_p=y_{p'}]\,E^{(s)}_{p,p'}$ if $p_s\ne p'_s$, and $0$
    otherwise. -/)]
lemma crossMat_apply (D : ℕ) (s : Fin D) (x y : Pos D → Bool) (p p' : Pos D) :
    crossMat D s x y p p'
      = if side s p = side s p' then 0
        else (if x p = y p' then strippedEntry D s p p' else 0) := rfl

@[blueprint "aux:rowsplit-mixed-apply"
  (statement := /-- The entries of the mixed matrix: $(\mathrm{Mix}_C)_{p,p'}$ is
    $\mathrm{Cross}_{p,p'}$ if $p\in C$ and $\mathrm{Stay}_{p,p'}$ otherwise. -/)]
lemma mixedMat_apply (D : ℕ) (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D))
    (p p' : Pos D) :
    mixedMat D s x y C p p'
      = if p ∈ C then crossMat D s x y p p' else stayMat D s x y p p' := rfl

/-! ## (b) The staying and the crossing part of a row -/

-- HINT: `rw [Finset.mem_symmDiff]` (`a ∈ s ∆ t ↔ a ∈ s ∧ a ∉ t ∨ a ∈ t ∧ a ∉ s`), `unfold side`,
-- then `by_cases h : s ∈ p <;> by_cases h' : s ∈ p' <;> simp [h, h']`.
@[blueprint "aux:rowsplit-mem-symmdiff-side"
  (statement := /-- The direction $s$ belongs to $p\oplus p'$ iff the positions $p$ and $p'$
    lie in different blocks of direction $s$: $s\in p\oplus p'\iff p_s\ne p'_s$. -/)]
lemma mem_symmDiff_iff_side_ne {D : ℕ} (s : Fin D) (p p' : Pos D) :
    s ∈ symmDiff p p' ↔ side s p ≠ side s p' := by
  rw [Finset.mem_symmDiff]
  unfold side
  by_cases h : s ∈ p <;> by_cases h' : s ∈ p' <;> simp [h, h']

-- HINT: `unfold tagMon`, then `exact (Finset.mul_prod_erase S (fun i => MvPolynomial.X i) h).symm`
-- (`mul_prod_erase s f (h : a ∈ s) : f a * ∏ x ∈ s.erase a, f x = ∏ x ∈ s, f x`).
@[blueprint "aux:rowsplit-tag-erase"
  (statement := /-- If $s\in S$, then $z^S=z_s\,z^{S\setminus\{s\}}$. -/)]
lemma tagMon_eq_X_mul_erase {D : ℕ} {S : Pos D} {s : Fin D} (h : s ∈ S) :
    tagMon S = MvPolynomial.X s * tagMon (S.erase s) := by
  unfold tagMon
  exact (Finset.mul_prod_erase S (fun i => MvPolynomial.X i) h).symm

@[blueprint "lem:rowsplit-entry-stay"
  (statement := /-- An entry in the block of its row does not read across direction $s$: if
    $p_s=p'_s$, then $z^{p\oplus p'}e_{|p\oplus p'|}(t)=E^{(s)}_{p,p'}$. -/)]
theorem tagMon_mul_entryPoly_of_side_eq {D : ℕ} (s : Fin D) (p p' : Pos D)
    (h : side s p = side s p') :
    Polynomial.C (tagMon (symmDiff p p')) * (entryPoly D (symmDiff p p').card).map MvPolynomial.C
      = strippedEntry D s p p' := by
  have hs : s ∉ symmDiff p p' := fun hmem => (mem_symmDiff_iff_side_ne s p p').mp hmem h
  rw [strippedEntry, Finset.erase_eq_of_notMem hs]

@[blueprint "lem:rowsplit-entry-cross"
  (statement := /-- An entry in the other block reads across direction $s$ exactly once: if
    $p_s\ne p'_s$, then $z^{p\oplus p'}e_{|p\oplus p'|}(t)=z_s\,E^{(s)}_{p,p'}$. -/)]
theorem tagMon_mul_entryPoly_of_side_ne {D : ℕ} (s : Fin D) (p p' : Pos D)
    (h : side s p ≠ side s p') :
    Polynomial.C (tagMon (symmDiff p p')) * (entryPoly D (symmDiff p p').card).map MvPolynomial.C
      = Polynomial.C (MvPolynomial.X s : MvPolynomial (Fin D) ℤ) * strippedEntry D s p p' := by
  rw [strippedEntry, tagMon_eq_X_mul_erase ((mem_symmDiff_iff_side_ne s p p').mpr h),
    Polynomial.C_mul, mul_assoc]

@[blueprint "lem:rowsplit-decompose"
  (statement := /-- Staying and crossing parts. For a direction $s$, every row of the tagged
    pencil is the sum of its staying part and of $z_s$ times its crossing part:
    $$M(t,z)=\mathrm{Stay}+z_s\,\mathrm{Cross},$$
    where $\mathrm{Stay}_{p,p'}=[p_s=p'_s][x_p=y_{p'}]E^{(s)}_{p,p'}$ and
    $\mathrm{Cross}_{p,p'}=[p_s\ne p'_s][x_p=y_{p'}]E^{(s)}_{p,p'}$ do not involve $z_s$
    (`lem:rowsplit-free`). -/)]
theorem taggedPencil_eq_stay_add_cross (D : ℕ) (s : Fin D) (x y : Pos D → Bool) :
    taggedPencil D x y
      = stayMat D s x y
        + Polynomial.C (MvPolynomial.X s : MvPolynomial (Fin D) ℤ) • crossMat D s x y := by
  /-- Entrywise, by the formula for the entries of the tagged pencil and the two cases
  $p_s=p'_s$, $p_s\ne p'_s$. -/
  refine Matrix.ext fun p p' => ?_
  rw [taggedPencil_apply_eq, Matrix.add_apply, Matrix.smul_apply, stayMat_apply, crossMat_apply,
    smul_eq_mul]
  by_cases hxy : x p = y p'
  · by_cases hs : side s p = side s p'
    · rw [ite_eq_left hxy, ite_eq_left hs, ite_eq_left hs, ite_eq_left hxy, mul_zero, add_zero]
      exact tagMon_mul_entryPoly_of_side_eq s p p' hs
    · rw [ite_eq_left hxy, ite_eq_right hs, ite_eq_right hs, ite_eq_left hxy, zero_add]
      exact tagMon_mul_entryPoly_of_side_ne s p p' hs
  · by_cases hs : side s p = side s p'
    · rw [ite_eq_right hxy, ite_eq_left hs, ite_eq_left hs, ite_eq_right hxy, mul_zero, add_zero]
    · rw [ite_eq_right hxy, ite_eq_right hs, ite_eq_right hs, ite_eq_right hxy, mul_zero, add_zero]

/-! ## The parts do not involve `z_s` -/

-- HINT: `rw [degreeOf_tagMon, ite_eq_right (Finset.notMem_erase s S)]`
-- (`degreeOf_tagMon S s : (tagMon S).degreeOf s = if s ∈ S then 1 else 0`, in
-- `TC0SubExp/Kernel/Tagged.lean`).
@[blueprint "aux:rowsplit-tag-erase-degree"
  (statement := /-- The tag $z^{S\setminus\{s\}}$ has degree $0$ in $z_s$. -/)]
lemma degreeOf_tagMon_erase {D : ℕ} (S : Pos D) (s : Fin D) :
    (tagMon (S.erase s)).degreeOf s = 0 := by
  rw [degreeOf_tagMon, ite_eq_right (Finset.notMem_erase s S)]

-- HINT: `refine Finset.prod_induction f (ReadBounded s 0) (fun a b ha hb => ?_)
-- (readBounded_one s) h`; the remaining goal `ReadBounded s 0 (a * b)` is
-- `readBounded_mul ha hb : ReadBounded s (0 + 0) (a * b)` (`exact readBounded_mul ha hb`, or
-- `simpa using readBounded_mul ha hb`); both lemmas are in `TC0SubExp/Kernel/Tagged.lean`.
@[blueprint "aux:rowsplit-read-zero-prod"
  (statement := /-- A product of polynomials that do not involve $z_s$ (read degree $0$ in
    direction $s$) does not involve $z_s$. -/)]
lemma readBounded_zero_prod {D : ℕ} {ι : Type*} (s : Fin D) (t : Finset ι)
    (f : ι → Polynomial (MvPolynomial (Fin D) ℤ)) (h : ∀ i ∈ t, ReadBounded s 0 (f i)) :
    ReadBounded s 0 (∏ i ∈ t, f i) := by
  refine Finset.prod_induction f (ReadBounded s 0) (fun a b ha hb => ?_) (readBounded_one s) h
  simpa using readBounded_mul ha hb

@[blueprint "aux:rowsplit-read-zero-det"
  (statement := /-- The determinant of a matrix whose entries do not involve $z_s$ does not
    involve $z_s$. -/)]
theorem readBounded_zero_det {D : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (s : Fin D)
    (M : Matrix n n (Polynomial (MvPolynomial (Fin D) ℤ)))
    (h : ∀ i j, ReadBounded s 0 (M i j)) : ReadBounded s 0 M.det := by
  /-- Leibniz formula. -/
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (ReadBounded s 0) (fun _ _ => readBounded_add)
    (readBounded_zero s 0) fun σ _ => ?_
  exact readBounded_units_smul _
    (readBounded_zero_prod s Finset.univ (fun i => M (σ i) i) fun i _ => h _ _)

@[blueprint "lem:rowsplit-free"
  (statement := /-- The stripped entry $E^{(s)}_{p,p'}$ does not involve $z_s$: every
    monomial $t^kz^\alpha$ occurring in it has $\alpha_s=0$. -/)]
theorem readBounded_strippedEntry (D : ℕ) (s : Fin D) (p p' : Pos D) :
    ReadBounded s 0 (strippedEntry D s p p') :=
  readBounded_C_mul_map s 0 _ _ (degreeOf_tagMon_erase _ s).le

@[blueprint "lem:rowsplit-free-stay"
  (statement := /-- The staying part does not involve $z_s$. -/)]
theorem readBounded_stayMat_apply (D : ℕ) (s : Fin D) (x y : Pos D → Bool) (p p' : Pos D) :
    ReadBounded s 0 (stayMat D s x y p p') := by
  rw [stayMat_apply]
  split_ifs
  · exact readBounded_strippedEntry D s p p'
  · exact readBounded_zero s 0
  · exact readBounded_zero s 0

@[blueprint "lem:rowsplit-free-cross"
  (statement := /-- The crossing part does not involve $z_s$. -/)]
theorem readBounded_crossMat_apply (D : ℕ) (s : Fin D) (x y : Pos D → Bool) (p p' : Pos D) :
    ReadBounded s 0 (crossMat D s x y p p') := by
  rw [crossMat_apply]
  split_ifs
  · exact readBounded_zero s 0
  · exact readBounded_strippedEntry D s p p'
  · exact readBounded_zero s 0

@[blueprint "lem:rowsplit-free-mixed"
  (statement := /-- The mixed matrices do not involve $z_s$. -/)]
theorem readBounded_mixedMat_apply (D : ℕ) (s : Fin D) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (p p' : Pos D) :
    ReadBounded s 0 (mixedMat D s x y C p p') := by
  rw [mixedMat_apply]
  split_ifs
  · exact readBounded_crossMat_apply D s x y p p'
  · exact readBounded_stayMat_apply D s x y p p'

/-! ## (c) Expansion over the sets of crossing rows -/

@[blueprint "lem:rowsplit-expand"
  (statement := /-- Expansion over the crossing rows. For a direction $s$,
    $$\det M(t,z)=\sum_{C}z_s^{|C|}\det\mathrm{Mix}_C ,$$
    the sum over all sets $C$ of rows, where $\mathrm{Mix}_C$ has the crossing part of the
    rows of $C$ and the staying part of the other rows; $\det\mathrm{Mix}_C$ does not involve
    $z_s$. -/)]
theorem det_taggedPencil_eq_sum_mixed (D : ℕ) (s : Fin D) (x y : Pos D → Bool) :
    (taggedPencil D x y).det
      = ∑ C : Finset (Pos D),
          Polynomial.C (MvPolynomial.X s : MvPolynomial (Fin D) ℤ) ^ C.card
            * (mixedMat D s x y C).det := by
  /-- Row-multilinearity applied to $M=\mathrm{Stay}+z_s\,\mathrm{Cross}$. -/
  rw [taggedPencil_eq_stay_add_cross D s x y, det_add_smul_eq_sum]
  rfl

/-! ## (d) Vanishing unless balanced -/

-- HINT: `rw [mixedMat_apply]`, `unfold destSide at h`, `by_cases hp : p ∈ C`. If `p ∈ C`:
-- `rw [ite_eq_left hp] at h ⊢`, `rw [crossMat_apply]`; `h : (!side s p) ≠ side s p'` gives
-- `side s p = side s p'` (`cases hsp : side s p <;> cases hsp' : side s p' <;> simp_all`), then
-- `ite_eq_left`. If `p ∉ C`: `rw [ite_eq_right hp] at h ⊢`, `rw [stayMat_apply, ite_eq_right h]`.
@[blueprint "aux:rowsplit-mixed-support"
  (statement := /-- The row $p$ of $\mathrm{Mix}_C$ is supported in the columns of its
    destination: $(\mathrm{Mix}_C)_{p,p'}=0$ unless the destination of $p$ ($1-p_s$ if
    $p\in C$, $p_s$ otherwise) is $p'_s$. -/)]
lemma mixedMat_apply_eq_zero {D : ℕ} (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D))
    (p p' : Pos D) (h : destSide s C p ≠ side s p') : mixedMat D s x y C p p' = 0 := by
  rw [mixedMat_apply]
  unfold destSide at h
  by_cases hp : p ∈ C
  · rw [ite_eq_left hp] at h ⊢
    rw [crossMat_apply]
    have hsp : side s p = side s p' := by
      cases hsp : side s p <;> cases hsp' : side s p' <;> simp_all
    rw [ite_eq_left hsp]
  · rw [ite_eq_right hp] at h ⊢
    rw [stayMat_apply, ite_eq_right h]

-- HINT: `rw [mixedMat_apply]`, `unfold destSide at h`, `by_cases hp : p ∈ C`. If `p ∈ C`:
-- `rw [ite_eq_left hp] at h ⊢`, `rw [crossMat_apply]`; `h : (!side s p) = side s p'` gives
-- `side s p ≠ side s p'` (`cases hsp : side s p <;> cases hsp' : side s p' <;> simp_all`), then
-- `ite_eq_right`. If `p ∉ C`: `rw [ite_eq_right hp] at h ⊢`, `rw [stayMat_apply, ite_eq_left h]`.
@[blueprint "aux:rowsplit-mixed-dest"
  (statement := /-- In the columns of the destination of the row $p$, the entries of
    $\mathrm{Mix}_C$ are the masked stripped entries:
    $(\mathrm{Mix}_C)_{p,p'}=[x_p=y_{p'}]\,E^{(s)}_{p,p'}$ if the destination of $p$ is
    $p'_s$. -/)]
lemma mixedMat_apply_of_destSide_eq {D : ℕ} (s : Fin D) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (p p' : Pos D) (h : destSide s C p = side s p') :
    mixedMat D s x y C p p' = if x p = y p' then strippedEntry D s p p' else 0 := by
  rw [mixedMat_apply]
  unfold destSide at h
  by_cases hp : p ∈ C
  · rw [ite_eq_left hp] at h ⊢
    rw [crossMat_apply]
    have hne : side s p ≠ side s p' := by
      cases hsp : side s p <;> cases hsp' : side s p' <;> simp_all
    rw [ite_eq_right hne]
  · rw [ite_eq_right hp] at h ⊢
    rw [stayMat_apply, ite_eq_left h]

-- HINT: `rw [← Finset.card_union_of_disjoint, ← Finset.filter_union,
-- Finset.sdiff_union_of_subset (Finset.subset_univ C)]`; the disjointness goal is
-- `Finset.disjoint_filter_filter Finset.sdiff_disjoint`
-- (`sdiff_disjoint : Disjoint (t \ s) s`).
@[blueprint "aux:rowsplit-card-filter-split"
  (statement := /-- For a subset $C$ of a finite type and a predicate $P$,
    $\#\{i : P(i)\}=\#\{i\notin C : P(i)\}+\#\{i\in C : P(i)\}$. -/)]
lemma card_filter_univ_eq_add {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Finset ι)
    (P : ι → Prop) [DecidablePred P] :
    (univ.filter P).card = ((univ \ C).filter P).card + (C.filter P).card := by
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union,
    Finset.sdiff_union_of_subset (Finset.subset_univ C)]
  exact Finset.disjoint_filter_filter Finset.sdiff_disjoint

-- HINT: `refine Finset.filter_congr fun p hp => ?_`; `hp : p ∈ univ \ C` gives `p ∉ C`
-- (`(Finset.mem_sdiff.mp hp).2`), so `destSide s C p = side s p` (`unfold destSide`,
-- `rw [ite_eq_right]`).
@[blueprint "aux:rowsplit-dest-outside"
  (statement := /-- Outside $C$ the destination of a row is its own block:
    $\{p\notin C : \text{the destination of }p\text{ is }g\}=\{p\notin C : p_s=g\}$. -/)]
lemma filter_sdiff_destSide {D : ℕ} (s : Fin D) (C : Finset (Pos D)) (g : Bool) :
    ((univ \ C).filter fun p => destSide s C p = g)
      = (univ \ C).filter fun p => side s p = g := by
  refine Finset.filter_congr fun p hp => ?_
  have hpC : p ∉ C := (Finset.mem_sdiff.mp hp).2
  unfold destSide
  rw [ite_eq_right hpC]

-- HINT: `refine Finset.filter_congr fun p hp => ?_`; `unfold destSide`, `rw [ite_eq_left hp]`; the
-- goal `(!side s p) = g ↔ side s p = !g` follows by
-- `cases side s p <;> cases g <;> simp` (or `decide` after the case split).
@[blueprint "aux:rowsplit-dest-inside"
  (statement := /-- The destination of a crossing row is the other block:
    $\{p\in C : \text{the destination of }p\text{ is }g\}=\{p\in C : p_s=1-g\}$. -/)]
lemma filter_destSide_of_mem {D : ℕ} (s : Fin D) (C : Finset (Pos D)) (g : Bool) :
    (C.filter fun p => destSide s C p = g) = C.filter fun p => side s p = !g := by
  refine Finset.filter_congr fun p hp => ?_
  unfold destSide
  rw [ite_eq_left hp]
  cases side s p <;> cases g <;> simp

@[blueprint "lem:rowsplit-card-dest"
  (statement := /-- The number of rows with destination $g$ is
    $|R_g\setminus C|+|C\cap R_{1-g}|$. -/)]
theorem card_filter_destSide {D : ℕ} (s : Fin D) (C : Finset (Pos D)) (g : Bool) :
    (univ.filter fun p => destSide s C p = g).card
      = ((univ \ C).filter fun p => side s p = g).card
        + (C.filter fun p => side s p = !g).card := by
  rw [card_filter_univ_eq_add C, filter_sdiff_destSide, filter_destSide_of_mem]

@[blueprint "lem:rowsplit-card-dest-iff"
  (statement := /-- For each block $g$: the number of rows with destination $g$ equals the
    number $|R_g|$ of columns of the block $g$ if and only if $C$ is balanced,
    $|C\cap R_0|=|C\cap R_1|$. -/)]
theorem card_destSide_eq_iff {D : ℕ} (s : Fin D) (C : Finset (Pos D)) (g : Bool) :
    (univ.filter fun p => destSide s C p = g).card = (univ.filter fun p => side s p = g).card
      ↔ C ∈ balancedSets s := by
  rw [card_filter_destSide, card_filter_univ_eq_add C (fun p => side s p = g),
    Nat.add_left_cancel_iff, balancedSets, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  cases g
  · simp only [Bool.not_false]
    exact eq_comm
  · simp only [Bool.not_true]

@[blueprint "lem:rowsplit-balanced"
  (statement := /-- Vanishing unless balanced. If the set $C$ of crossing rows is not
    balanced, $|C\cap R_0|\ne|C\cap R_1|$, then $\det\mathrm{Mix}_C=0$: the rows with
    destination $g$ are supported in the columns of the block $g$, and their numbers
    differ. -/)]
theorem det_mixedMat_eq_zero (D : ℕ) (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D))
    (hC : C ∉ balancedSets s) : (mixedMat D s x y C).det = 0 :=
  det_eq_zero_of_card_fiber_ne _ (destSide s C) (side s)
    (fun p p' h => mixedMat_apply_eq_zero s x y C p p' h) true
    (fun h => hC ((card_destSide_eq_iff s C true).mp h))

@[blueprint "lem:rowsplit-expand-balanced"
  (statement := /-- Expansion over the balanced sets of crossing rows:
    $$\det M(t,z)=\sum_{C:\ |C\cap R_0|=|C\cap R_1|}z_s^{|C|}\det\mathrm{Mix}_C .$$ -/)]
theorem det_taggedPencil_eq_sum_balanced (D : ℕ) (s : Fin D) (x y : Pos D → Bool) :
    (taggedPencil D x y).det
      = ∑ C ∈ balancedSets s,
          Polynomial.C (MvPolynomial.X s : MvPolynomial (Fin D) ℤ) ^ C.card
            * (mixedMat D s x y C).det := by
  rw [det_taggedPencil_eq_sum_mixed D s x y]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun C _ hC => ?_
  rw [det_mixedMat_eq_zero D s x y C hC, mul_zero]

/-! ## Adapted row permutations -/

@[blueprint "lem:rowsplit-adapted-exists"
  (statement := /-- For a balanced set $C$ of crossing rows there is a permutation $\pi$ of
    the positions adapted to $C$: the row $\pi(p)$ has destination $p_s$ for every $p$. -/)]
theorem exists_rowAdapted {D : ℕ} (s : Fin D) (C : Finset (Pos D)) (hC : C ∈ balancedSets s) :
    ∃ π : Equiv.Perm (Pos D), RowAdapted s C π :=
  exists_perm_of_card_fiber_eq (destSide s C) (side s)
    fun g => (card_destSide_eq_iff s C g).mpr hC

@[blueprint "lem:rowsplit-adapted-balanced"
  (statement := /-- Conversely, a set $C$ of crossing rows that has an adapted permutation
    is balanced. -/)]
theorem mem_balancedSets_of_rowAdapted {D : ℕ} (s : Fin D) (C : Finset (Pos D))
    (π : Equiv.Perm (Pos D)) (hπ : RowAdapted s C π) : C ∈ balancedSets s :=
  (card_destSide_eq_iff s C true).mp (card_fiber_eq_of_perm (destSide s C) (side s) π hπ true)

/-! ## Pins -/

-- HINT: `unfold pinSet pinOf`, `rw [Fintype.mem_piFinset]`, `intro p`,
-- `by_cases h : p ∈ C <;> simp [h]`.
@[blueprint "aux:rowsplit-pinof-mem"
  (statement := /-- The pins read off the labels, $c_p=x_p$ ($p\in C$), are pins of $C$. -/)]
lemma pinOf_mem_pinSet {D : ℕ} (x : Pos D → Bool) (C : Finset (Pos D)) :
    pinOf x C ∈ pinSet C := by
  unfold pinSet pinOf
  rw [Fintype.mem_piFinset]
  intro p
  by_cases h : p ∈ C <;> simp [h]

-- HINT: `funext p`, `unfold pinLabel pinOf`, `by_cases h : p ∈ C <;> simp [h]`.
@[blueprint "aux:rowsplit-pinlabel-pinof"
  (statement := /-- Pinning the crossing rows to their own labels does not change the
    labels. -/)]
lemma pinLabel_pinOf {D : ℕ} (x : Pos D → Bool) (C : Finset (Pos D)) :
    pinLabel x C (pinOf x C) = x := by
  funext p
  unfold pinLabel pinOf
  by_cases h : p ∈ C <;> simp [h]

-- HINT: `refine Finset.prod_eq_one fun p hp => ?_`, `unfold pinOf`, `simp [hp]`
-- (`rw [ite_eq_left hp, ite_eq_left rfl]`).
@[blueprint "aux:rowsplit-pintest-pinof"
  (statement := /-- The pins read off the labels pass all the pin tests:
    $\prod_{p\in C}[x_p=c_p]=1$ for $c_p=x_p$. -/)]
lemma prod_pinTest_pinOf {D : ℕ} {R : Type*} [CommSemiring R] (x : Pos D → Bool)
    (C : Finset (Pos D)) :
    ∏ p ∈ C, (if x p = pinOf x C p then (1 : R) else 0) = 1 := by
  refine Finset.prod_eq_one fun p hp => ?_
  unfold pinOf
  rw [ite_eq_left hp, ite_eq_left rfl]

-- HINT: `obtain ⟨p, hp⟩ := Function.ne_iff.mp hne` (`hp : c p ≠ pinOf x C p`), `unfold pinSet at
-- hc`, `have hcp := Fintype.mem_piFinset.mp hc p`, `unfold pinOf at hp`, `by_cases h : p ∈ C`. If
-- `p ∈ C`: `rw [ite_eq_left h] at hp`, `exact ⟨p, h, Ne.symm hp⟩`. If `p ∉ C`: `rw [ite_eq_right h]
-- at hp hcp` and `Finset.mem_singleton.mp hcp : c p = false` contradicts `hp`.
@[blueprint "aux:rowsplit-pin-ne"
  (statement := /-- A pin $c$ of $C$ different from the pins read off the labels fails a pin
    test: there is $p\in C$ with $x_p\ne c_p$. -/)]
lemma exists_mem_ne_of_mem_pinSet {D : ℕ} (x : Pos D → Bool) (C : Finset (Pos D))
    (c : Pos D → Bool) (hc : c ∈ pinSet C) (hne : c ≠ pinOf x C) : ∃ p ∈ C, x p ≠ c p := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
  unfold pinSet at hc
  have hcp := Fintype.mem_piFinset.mp hc p
  unfold pinOf at hp
  by_cases h : p ∈ C
  · rw [ite_eq_left h] at hp
    exact ⟨p, h, Ne.symm hp⟩
  · rw [ite_eq_right h] at hp hcp
    exact absurd (Finset.mem_singleton.mp hcp) hp

@[blueprint "lem:rowsplit-pin-collapse"
  (statement := /-- Pinning. For every function $G$ of the row labels with values in a
    commutative semiring,
    $$G(x)=\sum_{c\in\{0,1\}^C}\ \prod_{p\in C}[x_p=c_p]\cdot G(x^{C,c}),$$
    where $x^{C,c}$ are the labels $x$ with the label of each $p\in C$ replaced by $c_p$.
    (Entrywise this is $[x_p=y_{p'}]=\sum_{c_p}[x_p=c_p][c_p=y_{p'}]$ in the crossing
    rows.) -/)]
theorem sum_pinSet_test_mul {D : ℕ} {R : Type*} [CommSemiring R] (x : Pos D → Bool)
    (C : Finset (Pos D)) (G : (Pos D → Bool) → R) :
    ∑ c ∈ pinSet C, (∏ p ∈ C, if x p = c p then (1 : R) else 0) * G (pinLabel x C c)
      = G x := by
  /-- Only the pin $c_p=x_p$ passes all the tests, and it does not change the labels. -/
  rw [Finset.sum_eq_single (pinOf x C)]
  · rw [prod_pinTest_pinOf, one_mul, pinLabel_pinOf]
  · intro c hc hne
    obtain ⟨p, hp, hpx⟩ := exists_mem_ne_of_mem_pinSet x C c hc hne
    rw [Finset.prod_eq_zero hp (ite_eq_right hpx), zero_mul]
  · intro h
    exact absurd (pinOf_mem_pinSet x C) h

@[blueprint "lem:rowsplit-pins"
  (statement := /-- The mixed determinant with pins:
    $$\det\mathrm{Mix}_C=\sum_{c\in\{0,1\}^C}\ \prod_{p\in C}[x_p=c_p]\cdot
      \det\mathrm{Mix}_C^{\,c},$$
    where $\mathrm{Mix}_C^{\,c}$ is the mixed matrix for the pinned row labels (the label of
    each crossing row replaced by its pin). -/)]
theorem det_mixedMat_eq_sum_pins (D : ℕ) (s : Fin D) (x y : Pos D → Bool)
    (C : Finset (Pos D)) :
    (mixedMat D s x y C).det
      = ∑ c ∈ pinSet C, (∏ p ∈ C, if x p = c p then 1 else 0)
          * (mixedMat D s (pinLabel x C c) y C).det :=
  (sum_pinSet_test_mul x C fun x' => (mixedMat D s x' y C).det).symm

-- HINT: `unfold pinSet`, `rw [Fintype.card_piFinset]`
-- (`#(piFinset s) = ∏ i, #(s i)`), `refine Finset.prod_congr rfl fun p _ => ?_`,
-- `split_ifs <;> simp` (`Finset.card_univ`, `Fintype.card_bool`, `Finset.card_singleton`).
@[blueprint "aux:rowsplit-card-pins-prod"
  (statement := /-- The number of pins of $C$ is $\prod_p(2\text{ if }p\in C\text{, else }
    1)$. -/)]
lemma card_pinSet_eq_prod {D : ℕ} (C : Finset (Pos D)) :
    (pinSet C).card = ∏ p : Pos D, (if p ∈ C then 2 else 1) := by
  unfold pinSet
  rw [Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> simp

@[blueprint "lem:rowsplit-card-pins"
  (statement := /-- A set $C$ of crossing rows has $2^{|C|}$ pins. -/)]
theorem card_pinSet {D : ℕ} (C : Finset (Pos D)) : (pinSet C).card = 2 ^ C.card := by
  rw [card_pinSet_eq_prod, prod_ite_mem_const]

/-! ## (e) Factorization -/

-- HINT: `rw [← Finset.prod_filter_mul_prod_filter_not C (fun p => side s p = false) f]`, then
-- identify the second filter: `Finset.filter_congr fun p _ => by simp` proves
-- `(C.filter fun p => ¬side s p = false) = C.filter fun p => side s p = true`
-- (`Bool.not_eq_false b : (¬b = false) = (b = true)`). `congr 2`, `ext p`, `simp` is another route.
@[blueprint "aux:rowsplit-prod-split"
  (statement := /-- A product over $C$ is the product over $C\cap R_0$ times the product
    over $C\cap R_1$. -/)]
lemma prod_eq_prod_filter_side_mul {D : ℕ} {R : Type*} [CommMonoid R] (s : Fin D)
    (C : Finset (Pos D)) (f : Pos D → R) :
    ∏ p ∈ C, f p
      = (∏ p ∈ C.filter (fun p => side s p = false), f p)
        * ∏ p ∈ C.filter (fun p => side s p = true), f p := by
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun p => side s p = false) f]
  congr 2
  ext p
  simp [Bool.not_eq_false]

@[blueprint "lem:rowsplit-factor"
  (statement := /-- Factorization of a mixed determinant. If the permutation $\pi$ is adapted
    to $C$, then, for all row labels $x$ and column labels $y$,
    $$\det\mathrm{Mix}_C=\operatorname{sgn}(\pi)\,\det\bigl((\mathrm{Mix}_C)_{\pi(p),p'}
      \bigr)_{p,p'\in R_0}\,\det\bigl((\mathrm{Mix}_C)_{\pi(p),p'}\bigr)_{p,p'\in R_1} :$$
    after the row permutation $\pi$ the matrix is block-diagonal for the two blocks of
    direction $s$. -/)]
theorem det_mixedMat_eq_sign_mul (D : ℕ) (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D))
    (π : Equiv.Perm (Pos D)) (hπ : RowAdapted s C π) :
    (mixedMat D s x y C).det
      = (((Equiv.Perm.sign π : ℤˣ) : ℤ) : Polynomial (MvPolynomial (Fin D) ℤ))
        * (((mixedMat D s x y C).submatrix π id).toSquareBlock (side s) false).det
        * (((mixedMat D s x y C).submatrix π id).toSquareBlock (side s) true).det := by
  rw [det_eq_sign_mul_prod_det_block (mixedMat D s x y C) (destSide s C) (side s)
    (fun p p' h => mixedMat_apply_eq_zero s x y C p p' h.ne') π hπ, Fintype.prod_bool]
  ring

@[blueprint "aux:rowsplit-block-apply"
  (statement := /-- The entries of the block matrix: $(N_g)_{p,p'}$ is the entry
    $(\pi(p),p')$ of the mixed matrix for the pinned row labels ($p,p'\in R_g$). -/)]
lemma blockMat_apply (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool) (C : Finset (Pos D))
    (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (p p' : {p : Pos D // side s p = g}) :
    blockMat D s g x y C c π p p' = mixedMat D s (pinLabel x C c) y C (π p) p' := rfl

@[blueprint "lem:rowsplit-block-entry"
  (statement := /-- The entries of the block matrix, explicitly. If $\pi$ is adapted to $C$,
    then for $p,p'\in R_g$
    $$(N_g)_{p,p'}=[\ell_{\pi(p)}=y_{p'}]\,E^{(s)}_{\pi(p),p'},$$
    where $\ell_r$ is the pin $c_r$ if the row $r$ crosses ($r\in C$) and the label $x_r$
    otherwise: the entries of the tagged pencil with $z_s$ stripped and with the label of each
    crossing row replaced by its pin. -/)]
theorem blockMat_apply_eq (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (hπ : RowAdapted s C π)
    (p p' : {p : Pos D // side s p = g}) :
    blockMat D s g x y C c π p p'
      = if pinLabel x C c (π p) = y p' then strippedEntry D s (π p) p' else 0 :=
  mixedMat_apply_of_destSide_eq s _ y C (π p) p' ((hπ p).trans (p.2.trans p'.2.symm))

@[blueprint "lem:rowsplit"
  (statement := /-- Row splitting of the tagged determinant (single orbit, single copy; the
    core of Lemma `lem:tuple`). Let $s$ be a direction, $R_g=\{p : p_s=g\}$, and for every
    balanced set $C$ of rows ($|C\cap R_0|=|C\cap R_1|$) let $\pi_C$ be a permutation of the
    positions adapted to $C$ (it sends $R_g$ onto the rows
    $(R_g\setminus C)\cup(C\cap R_{1-g})$ with destination $g$). Then
    $$\det M(t,z)=\sum_{C\text{ balanced}}\ \sum_{c\in\{0,1\}^C}\operatorname{sgn}(\pi_C)\,
      z_s^{|C|}\,F_0^{C,c}\,F_1^{C,c},\qquad
      F_g^{C,c}=\prod_{p\in C\cap R_g}[x_p=c_p]\cdot\det N_g ,$$
    where $N_g$ is the square matrix with rows $\pi_C(R_g)$ and columns $R_g$ whose entries
    are those of the tagged pencil with $z_s$ stripped and with the label of each crossing
    row replaced by its pin. The factor $F_g^{C,c}$ does not involve $z_s$
    (`lem:rowsplit-factor-free`) and depends only on the labels $x_p,y_p$ with $p\in R_g$
    (`lem:rowsplit-local`). -/)]
theorem det_taggedPencil_rowSplit (D : ℕ) (s : Fin D) (x y : Pos D → Bool)
    (π : Finset (Pos D) → Equiv.Perm (Pos D))
    (hπ : ∀ C ∈ balancedSets s, RowAdapted s C (π C)) :
    (taggedPencil D x y).det
      = ∑ C ∈ balancedSets s, ∑ c ∈ pinSet C,
          (((Equiv.Perm.sign (π C) : ℤˣ) : ℤ) : Polynomial (MvPolynomial (Fin D) ℤ))
            * Polynomial.C (MvPolynomial.X s : MvPolynomial (Fin D) ℤ) ^ C.card
            * blockFactor D s false x y C c (π C) * blockFactor D s true x y C c (π C) := by
  /-- Step 1: expansion over the balanced sets of crossing rows. -/
  rw [det_taggedPencil_eq_sum_balanced D s x y]
  refine Finset.sum_congr rfl fun C hC => ?_
  /-- Step 2: pins of the crossing rows. -/
  rw [det_mixedMat_eq_sum_pins D s x y C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  /-- Step 3: the pinned mixed determinant factors after the row permutation $\pi_C$, and the
  pin tests are distributed to the source blocks. -/
  rw [det_mixedMat_eq_sign_mul D s (pinLabel x C c) y C (π C) (hπ C hC),
    prod_eq_prod_filter_side_mul s C]
  unfold blockFactor blockMat
  ring

@[blueprint "lem:rowsplit-exists"
  (statement := /-- Row splitting, existential form: for every direction $s$ there are
    adapted permutations $\pi_C$ (hence signs $\varepsilon(C)=\operatorname{sgn}\pi_C$) for
    all balanced sets $C$ such that, for all labels $x,y$,
    $$\det M(t,z)=\sum_{C\text{ balanced}}\ \sum_{c\in\{0,1\}^C}\varepsilon(C)\,
      z_s^{|C|}\,F_0^{C,c}\,F_1^{C,c} .$$ -/)]
theorem exists_det_taggedPencil_rowSplit (D : ℕ) (s : Fin D) :
    ∃ π : Finset (Pos D) → Equiv.Perm (Pos D),
      (∀ C ∈ balancedSets s, RowAdapted s C (π C)) ∧
      ∀ x y : Pos D → Bool,
        (taggedPencil D x y).det
          = ∑ C ∈ balancedSets s, ∑ c ∈ pinSet C,
              (((Equiv.Perm.sign (π C) : ℤˣ) : ℤ) : Polynomial (MvPolynomial (Fin D) ℤ))
                * Polynomial.C (MvPolynomial.X s : MvPolynomial (Fin D) ℤ) ^ C.card
                * blockFactor D s false x y C c (π C)
                * blockFactor D s true x y C c (π C) := by
  have h : ∀ C : Finset (Pos D), ∃ π : Equiv.Perm (Pos D),
      C ∈ balancedSets s → RowAdapted s C π := fun C => by
    by_cases hC : C ∈ balancedSets s
    · obtain ⟨π, hπ⟩ := exists_rowAdapted s C hC
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨1, fun h => absurd h hC⟩
  choose π hπ using h
  exact ⟨π, hπ, fun x y => det_taggedPencil_rowSplit D s x y π hπ⟩

/-! ## Locality of the block factors -/

-- HINT: `simp only [mixedMat_apply, crossMat_apply, stayMat_apply, hx, hy]` (the entry depends
-- on the labels only through `x p` and `y p'`).
@[blueprint "aux:rowsplit-mixed-congr"
  (statement := /-- The entry $(p,p')$ of a mixed matrix depends on the labels only through
    $x_p$ and $y_{p'}$. -/)]
lemma mixedMat_apply_congr {D : ℕ} (s : Fin D) {x x' y y' : Pos D → Bool} (C : Finset (Pos D))
    (p p' : Pos D) (hx : x p = x' p) (hy : y p' = y' p') :
    mixedMat D s x y C p p' = mixedMat D s x' y' C p p' := by
  simp only [mixedMat_apply, crossMat_apply, stayMat_apply, hx, hy]

-- HINT: `unfold pinLabel`, `by_cases h : π p ∈ C`. If `π p ∈ C`: `rw [ite_eq_left h,
-- ite_eq_left h]`. If `π p ∉ C`: `rw [ite_eq_right h, ite_eq_right h]`; `have h1 := hπ p`
-- (`RowAdapted` unfolds to `∀ p, destSide s C (π p) = side s p`), `unfold destSide at h1`,
-- `rw [ite_eq_right h] at h1` (`h1 : side s (π p) = side s p`), `exact hx (π p) (h1.trans hp)`.
@[blueprint "aux:rowsplit-pinlabel-local"
  (statement := /-- Let $\pi$ be adapted to $C$ and $p\in R_g$. The pinned label of the row
    $\pi(p)$ is its pin if $\pi(p)\in C$, and the label $x_{\pi(p)}$ with $\pi(p)\in R_g$
    otherwise; so it depends on $x$ only through the labels of the block $g$. -/)]
lemma pinLabel_apply_of_rowAdapted {D : ℕ} (s : Fin D) (g : Bool) {x x' : Pos D → Bool}
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (hπ : RowAdapted s C π)
    (hx : ∀ p, side s p = g → x p = x' p) (p : Pos D) (hp : side s p = g) :
    pinLabel x C c (π p) = pinLabel x' C c (π p) := by
  unfold pinLabel
  by_cases h : π p ∈ C
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    have h1 := hπ p
    unfold RowAdapted destSide at h1
    rw [ite_eq_right h] at h1
    exact hx (π p) (h1.trans hp)

-- HINT: `refine Finset.prod_congr rfl fun p hp => ?_`,
-- `rw [hx p (Finset.mem_filter.mp hp).2]`.
@[blueprint "aux:rowsplit-pintest-local"
  (statement := /-- The pin tests of the crossing rows with source $g$ depend on $x$ only
    through the labels of the block $g$. -/)]
lemma prod_pinTest_congr {D : ℕ} {R : Type*} [CommSemiring R] (s : Fin D) (g : Bool)
    {x x' : Pos D → Bool} (C : Finset (Pos D)) (c : Pos D → Bool)
    (hx : ∀ p, side s p = g → x p = x' p) :
    ∏ p ∈ C.filter (fun p => side s p = g), (if x p = c p then (1 : R) else 0)
      = ∏ p ∈ C.filter (fun p => side s p = g), (if x' p = c p then (1 : R) else 0) := by
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [hx p (Finset.mem_filter.mp hp).2]

@[blueprint "lem:rowsplit-local-mat"
  (statement := /-- Locality of the block matrices. If $\pi$ is adapted to $C$, the matrix
    $N_g$ depends on the labels only through $x_p$, $y_p$ with $p\in R_g$ (and through the
    pins). -/)]
theorem blockMat_congr (D : ℕ) (s : Fin D) (g : Bool) {x x' y y' : Pos D → Bool}
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (hπ : RowAdapted s C π)
    (hx : ∀ p, side s p = g → x p = x' p) (hy : ∀ p, side s p = g → y p = y' p) :
    blockMat D s g x y C c π = blockMat D s g x' y' C c π := by
  refine Matrix.ext fun p p' => ?_
  exact mixedMat_apply_congr s C (π p) p'
    (pinLabel_apply_of_rowAdapted s g C c π hπ hx p p.2) (hy p' p'.2)

@[blueprint "lem:rowsplit-local"
  (statement := /-- Locality of the block factors. If $\pi$ is adapted to $C$, the factor
    $F_g^{C,c}$ depends on the labels only through the variables of the block $g$: if
    $x_p=x'_p$ and $y_p=y'_p$ for all $p\in R_g$, then
    $F_g^{C,c}(x,y)=F_g^{C,c}(x',y')$. -/)]
theorem blockFactor_congr (D : ℕ) (s : Fin D) (g : Bool) {x x' y y' : Pos D → Bool}
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (hπ : RowAdapted s C π)
    (hx : ∀ p, side s p = g → x p = x' p) (hy : ∀ p, side s p = g → y p = y' p) :
    blockFactor D s g x y C c π = blockFactor D s g x' y' C c π := by
  unfold blockFactor
  rw [blockMat_congr D s g C c π hπ hx hy, prod_pinTest_congr s g C c hx]

@[blueprint "lem:rowsplit-factor-free"
  (statement := /-- The block factors do not involve $z_s$: every monomial $t^kz^\alpha$
    occurring in $F_g^{C,c}$ has $\alpha_s=0$. Hence in the row splitting the power of $z_s$
    is exactly the number $|C|$ of crossing rows. -/)]
theorem readBounded_blockFactor (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) :
    ReadBounded s 0 (blockFactor D s g x y C c π) := by
  have h1 : ReadBounded s 0
      (∏ p ∈ C.filter (fun p => side s p = g),
        (if x p = c p then (1 : Polynomial (MvPolynomial (Fin D) ℤ)) else 0)) := by
    refine readBounded_zero_prod s _ _ fun p _ => ?_
    split_ifs
    · exact readBounded_one s
    · exact readBounded_zero s 0
  have h2 : ReadBounded s 0 (blockMat D s g x y C c π).det :=
    readBounded_zero_det s _ fun p p' => readBounded_mixedMat_apply D s _ y C (π p) p'
  exact readBounded_mul h1 h2

end TC0SubExp.Kernel
