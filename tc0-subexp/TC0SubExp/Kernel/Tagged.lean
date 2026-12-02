import TC0SubExp.Kernel.Degree
import TC0SubExp.Kernel.TaggedDefs

/-!
# Kernel K4: the tagged decomposition

The tagged pencil of one orbit (claim SC4 of the digest; Theorem `thm:integerinput`, Lemma 21.2
of the companion, and the per-orbit part of Lemma `lem:orb`). For row labels `x` and column
labels `y`, `taggedPencil D x y` has entries
`[x_p = y_{p'}] ∑_{j ≤ D} t^j L_j(z)_{p,p'}` in `ℤ[z_1..z_D][t]`
(`Polynomial (MvPolynomial (Fin D) ℤ)`, see `TC0SubExp.Kernel.TaggedDefs` for the choice of
the representation), where `L_j(z) = ∑_{|S| ≤ j} g_j(|S|) z^S τ_S`.

1. `taggedPencil_map`, `det_taggedPencil_map` (specialization): `z = 1` gives `pencil D x y`
   and its determinant.
2. `taggedPencil_apply_eq` (reads): the entry `(p, p')` is
   `[x_p = y_{p'}] z^{p △ p'} e_{|p △ p'|}(t)`, with `t^m ∣ e_m(t)` (`X_pow_dvd_entryPoly`);
   `X_dvd_taggedPencil_apply`, `readBounded_taggedPencil_apply`: it has a factor `z_s` if
   `s ∈ p △ p'`, and does not involve `z_s` otherwise.
3. `tagBounded_det_taggedPencil` (tag degree at most layer number): every monomial `t^k z^α` of
   the determinant has `|α|_1 ≤ k`; `readBounded_det_taggedPencil`: and `α_s ≤ 2^D`.
4. `tagTrunc_spec` (Lemma 21.2): for `degBudget D ≤ W`, the truncation
   `P_W = ∑_{k ≤ W} [t^k] det` has `P_W(1) = sign · ∏_p [x_p = y_{antipode p}]` and total degree
   at most `W`; `orbit_decomposition`: the signed wire-equality indicator is the sum of the
   tagged coefficients over the orbit-labelled index `tagIndex D W`.

Individual tagged coefficients `[t^k z^α] det` with `k` above the cutoff are in general nonzero
(410 of them over all labels for `D = 2`); only their sum over `α` vanishes. Nothing below
asserts that they vanish.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
Note: in this version of Mathlib `MvPolynomial σ R` is the
structure `AddMonoidAlgebra R (σ →₀ ℕ)`; the coefficient of `α` in `f` is written `f.coeff α`
(there is no constant `MvPolynomial.coeff`), and the lemmas are still named
`MvPolynomial.coeff_mul`, `MvPolynomial.mem_support_iff`, ….
-/

namespace TC0SubExp.Kernel

open Finset Matrix

/-! ## Sanity checks of the conventions -/

-- `g_j(m) = 0` for `m > j`, and the entry polynomials for `D = 1`: `e_0 = 1 - t`, `e_1 = t`.
example : ∀ j ∈ Finset.range 4, ∀ m ∈ Finset.range 5, j < m → layerCoeff 3 j m = 0 := by decide
example : (List.range 2).map (fun m => (List.range 2).map fun j => layerCoeff 1 j m)
    = [[1, -1], [0, 1]] := by decide
-- The index set: for `D = 1` (`q = 2`), `W = 2`: `(0,0), (1,0), (1,1), (2,0), (2,1), (2,2)`.
example : (tagIndex 1 2).card = 6 := by decide
example : (tagIndex 0 3).card = 4 := by decide
example : (tagBox 2 1).card = 3 := by decide

/-! ## Unfolding lemmas -/

@[blueprint "aux:tagged-pencil-apply"
  (statement := /-- The entries of the tagged pencil:
    $M(t,z)_{p,p'}=\sum_{j=0}^{D}L_j(z)_{p,p'}t^j$ if $x_p=y_{p'}$, and $0$ otherwise. -/)]
lemma taggedPencil_apply (D : ℕ) (x y : Pos D → Bool) (p p' : Pos D) :
    taggedPencil D x y p p'
      = if x p = y p' then
          ∑ j ∈ Finset.range (D + 1), Polynomial.C (taggedLayer D j p p') * Polynomial.X ^ j
        else 0 := rfl

/-! ## The layers entrywise -/

-- HINT: `cases j` (or `rcases j with _ | j`). `layerCoeff D 0 m = swapCoeff D 0 m` and
-- `layerCoeff D (j + 1) m = swapCoeff D (j + 1) m - swapCoeff D j m` hold by `rfl`
-- (`simp only [layerCoeff]` or `show`). Then `swapCoeff_eq_zero_of_lt` (`Kernel/Swap.lean`:
-- `{D j m : ℕ} (h : j < m) : swapCoeff D j m = 0`) with `(by omega)`, twice, and `sub_zero`.
@[blueprint "aux:tagged-layer-coeff-zero"
  (statement := /-- $g_j(m)=0$ for $m>j$: the layer $L_j$ contains only swaps of length at
    most $j$. -/)]
lemma layerCoeff_eq_zero_of_lt {D j m : ℕ} (h : j < m) : layerCoeff D j m = 0 := by
  rcases j with _ | j
  · simp only [layerCoeff]
    exact swapCoeff_eq_zero_of_lt (by omega)
  · simp only [layerCoeff]
    rw [swapCoeff_eq_zero_of_lt (D := D) (j := j + 1) (m := m) (by omega),
      swapCoeff_eq_zero_of_lt (D := D) (j := j) (m := m) (by omega), sub_zero]

-- HINT: `rw [layer_eq_sum_tau]`, then `Finset.sum_subset (Finset.filter_subset _ _) ?_`: for
-- `S` outside the filter, `j < S.card`
-- (`simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS`), so
-- `rw [layerCoeff_eq_zero_of_lt hS, zero_smul]`.
@[blueprint "aux:tagged-layer-sum-univ"
  (statement := /-- Since $g_j(m)=0$ for $m>j$, the layer is the sum over all swaps:
    $L_j=\sum_{S\subseteq[D]}g_j(|S|)\,\tau_S$. -/)]
lemma layer_eq_sum_univ (D j : ℕ) :
    layer D j = ∑ S : Pos D, layerCoeff D j S.card • tau S := by
  rw [layer_eq_sum_tau]
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro S _ hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
  rw [layerCoeff_eq_zero_of_lt hS, zero_smul]

@[blueprint "lem:layer-apply"
  (statement := /-- The entries of a layer depend only on the Hamming distance of the
    positions: $(L_j)_{p,p'}=g_j(|p\oplus p'|)$. -/)]
theorem layer_apply (D j : ℕ) (p p' : Pos D) :
    layer D j p p' = layerCoeff D j (symmDiff p p').card := by
  rw [layer_eq_sum_univ]
  exact sum_smul_tau_apply (fun S => layerCoeff D j S.card) p p'

-- HINT: `unfold taggedLayer`, then `Finset.sum_subset (Finset.filter_subset _ _) ?_`: for `S`
-- outside the filter, `j < S.card`
-- (`simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS`), so
-- `rw [layerCoeff_eq_zero_of_lt hS, map_zero, zero_mul, zero_smul]`.
@[blueprint "aux:tagged-layer-sum-univ-z"
  (statement := /-- Since $g_j(m)=0$ for $m>j$, the tagged layer is the sum over all swaps:
    $L_j(z)=\sum_{S\subseteq[D]}g_j(|S|)\,z^S\,\tau_S$. -/)]
lemma taggedLayer_eq_sum_univ (D j : ℕ) :
    taggedLayer D j
      = ∑ S : Pos D, (MvPolynomial.C (layerCoeff D j S.card) * tagMon S) •
          (tau S).map (MvPolynomial.C : ℤ → MvPolynomial (Fin D) ℤ) := by
  unfold taggedLayer
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro S _ hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
  rw [layerCoeff_eq_zero_of_lt hS, map_zero, zero_mul, zero_smul]

-- HINT: as `sum_smul_tau_apply` in `Kernel/Swap.lean`: `rw [Matrix.sum_apply]`,
-- `simp only [Matrix.smul_apply, Matrix.map_apply, tau_apply, smul_eq_mul]`,
-- `rw [Finset.sum_eq_single (symmDiff p p')]`; the main term by
-- `simp [symmDiff_symmDiff_cancel_left]`; for `S ≠ symmDiff p p'` one has `symmDiff p S ≠ p'`
-- (else `symmDiff p p' = symmDiff p (symmDiff p S) = S`), so `simp [h]`; the last goal by
-- `absurd (Finset.mem_univ _)`. (`tau_apply : tau S p p' = if symmDiff p S = p' then 1 else 0`.)
@[blueprint "aux:tagged-sum-tau-apply"
  (statement := /-- The entries of a combination of swaps with polynomial coefficients:
    $\big(\sum_{S\subseteq[D]}g(S)\,\tau_S\big)_{p,p'}=g(p\oplus p')$ for
    $g(S)\in\mathbb Z[z_1,\dots,z_D]$. -/)]
lemma sum_smul_tau_map_apply {D : ℕ} (g : Pos D → MvPolynomial (Fin D) ℤ) (p p' : Pos D) :
    (∑ S : Pos D, g S • (tau S).map (MvPolynomial.C : ℤ → MvPolynomial (Fin D) ℤ)) p p'
      = g (symmDiff p p') := by
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, tau_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (symmDiff p p')]
  · simp [symmDiff_symmDiff_cancel_left]
  · intro S _ hS
    have h : symmDiff p S ≠ p' := by
      intro hc
      apply hS
      rw [← hc, symmDiff_symmDiff_cancel_left]
    simp [h]
  · intro h
    exact absurd (Finset.mem_univ _) h

@[blueprint "lem:tagged-layer-apply"
  (statement := /-- The entries of a tagged layer: only the swap $S=p\oplus p'$ contributes
    to the entry $(p,p')$,
    $$L_j(z)_{p,p'}=g_j(|p\oplus p'|)\,z^{p\oplus p'} .$$ -/)]
theorem taggedLayer_apply (D j : ℕ) (p p' : Pos D) :
    taggedLayer D j p p'
      = MvPolynomial.C (layerCoeff D j (symmDiff p p').card) * tagMon (symmDiff p p') := by
  rw [taggedLayer_eq_sum_univ]
  exact sum_smul_tau_map_apply (fun S => MvPolynomial.C (layerCoeff D j S.card) * tagMon S) p p'

/-! ## 1. Specialization `z = 1` -/

-- HINT: `unfold tagMon`, `rw [MvPolynomial.eval_prod]`, then `simp` (`MvPolynomial.eval_X`,
-- `Finset.prod_const_one`).
@[blueprint "aux:tagged-mon-eval-one"
  (statement := /-- The tag $z^S$ takes the value $1$ at $z=\mathbf 1$. -/)]
lemma eval_one_tagMon {D : ℕ} (S : Pos D) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (tagMon S) = 1 := by
  unfold tagMon
  rw [MvPolynomial.eval_prod]
  simp

@[blueprint "lem:tagged-layer-specialize"
  (statement := /-- At $z=\mathbf 1$ the tagged layers are the layers:
    $L_j(\mathbf 1)_{p,p'}=(L_j)_{p,p'}$. -/)]
theorem eval_one_taggedLayer (D j : ℕ) (p p' : Pos D) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (taggedLayer D j p p') = layer D j p p' := by
  rw [taggedLayer_apply, layer_apply, map_mul, MvPolynomial.eval_C, eval_one_tagMon, mul_one]

@[blueprint "lem:tagged-specialize"
  (statement := /-- Specialization. The substitution $z_s\mapsto1$ (applied to the
    coefficients of the powers of $t$) sends the tagged pencil to the masked layer pencil:
    $M(t,\mathbf 1)=\tilde M(t)$. -/)]
theorem taggedPencil_map (D : ℕ) (x y : Pos D → Bool) :
    (taggedPencil D x y).map (Polynomial.map (MvPolynomial.eval fun _ => (1 : ℤ)))
      = pencil D x y := by
  /-- Entrywise, by the specialization of the tagged layers. -/
  refine Matrix.ext fun p p' => ?_
  rw [Matrix.map_apply, taggedPencil_apply, pencil_apply]
  split_ifs
  · rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      eval_one_taggedLayer]
  · exact Polynomial.map_zero _

@[blueprint "lem:tagged-specialize-det"
  (statement := /-- The substitution $z_s\mapsto1$ sends the determinant of the tagged pencil
    to the determinant of the masked layer pencil:
    $\det M(t,\mathbf 1)=\det\tilde M(t)$. -/)]
theorem det_taggedPencil_map (D : ℕ) (x y : Pos D → Bool) :
    (taggedPencil D x y).det.map (MvPolynomial.eval fun _ => (1 : ℤ)) = (pencil D x y).det := by
  /-- Ring homomorphisms commute with determinants. -/
  have h := RingHom.map_det (Polynomial.mapRingHom (MvPolynomial.eval fun _ => (1 : ℤ)))
    (taggedPencil D x y)
  rw [RingHom.mapMatrix_apply, Polynomial.coe_mapRingHom, taggedPencil_map] at h
  exact h

/-! ## 2. Reads -/

-- HINT: `unfold entryPoly`, `refine Finset.dvd_sum fun j _ => ?_`, `by_cases h : j < m`:
-- if `j < m`, `rw [layerCoeff_eq_zero_of_lt h, map_zero, zero_mul]` and `dvd_zero _`;
-- otherwise `Dvd.dvd.mul_left (pow_dvd_pow _ (not_lt.mp h)) _`.
@[blueprint "aux:tagged-entry-poly-dvd"
  (statement := /-- The entry polynomial at Hamming distance $m$ is divisible by $t^m$:
    $t^m\mid e_m(t)=\sum_{j}g_j(m)t^j$, because $g_j(m)=0$ for $j<m$. -/)]
lemma X_pow_dvd_entryPoly (D m : ℕ) : (Polynomial.X : Polynomial ℤ) ^ m ∣ entryPoly D m := by
  unfold entryPoly
  refine Finset.dvd_sum fun j _ => ?_
  by_cases h : j < m
  · rw [layerCoeff_eq_zero_of_lt h, map_zero, zero_mul]
    exact dvd_zero _
  · exact Dvd.dvd.mul_left (pow_dvd_pow _ (not_lt.mp h)) _

@[blueprint "lem:tagged-reads"
  (statement := /-- Reads. Each entry of the tagged pencil is a single square-free tag times
    a polynomial in $t$:
    $$M(t,z)_{p,p'}=[x_p=y_{p'}]\;z^{p\oplus p'}\,e_{|p\oplus p'|}(t),\qquad
      e_m(t)=\sum_{j=0}^{D}g_j(m)\,t^j,\quad t^m\mid e_m(t).$$
    So the entry $(p,p')$ involves exactly the variables $z_s$ with $s\in p\oplus p'$, each to
    the first power, and its lowest $t$-exponent is at least its tag degree
    $|p\oplus p'|$. -/)]
theorem taggedPencil_apply_eq (D : ℕ) (x y : Pos D → Bool) (p p' : Pos D) :
    taggedPencil D x y p p'
      = if x p = y p' then
          Polynomial.C (tagMon (symmDiff p p'))
            * (entryPoly D (symmDiff p p').card).map MvPolynomial.C
        else 0 := by
  rw [taggedPencil_apply]
  split_ifs
  · rw [entryPoly, Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [taggedLayer_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.C_mul]
    ring
  · rfl

-- HINT: `unfold tagMon`, `rw [MvPolynomial.monomial_sum_one]`
-- (`monomial (∑ i ∈ s, f i) 1 = ∏ i ∈ s, monomial (f i) 1`), then `rfl`
-- (`MvPolynomial.X s` is by definition `monomial (Finsupp.single s 1) 1`).
@[blueprint "aux:tagged-mon-monomial"
  (statement := /-- The tag $z^S$ is the monomial with coefficient $1$ and exponent vector
    the indicator $\mathbf 1_S=\sum_{s\in S}e_s$ of $S$. -/)]
lemma tagMon_eq_monomial {D : ℕ} (S : Pos D) :
    tagMon S = MvPolynomial.monomial (∑ s ∈ S, Finsupp.single s 1) 1 := by
  unfold tagMon
  rw [MvPolynomial.monomial_sum_one]
  rfl

-- HINT: `rw [tagMon_eq_monomial, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero,
-- Finsupp.finsetSum_apply]`, `simp only [Finsupp.single_apply]`, then `Finset.sum_ite_eq'`
-- (or `Finset.sum_ite_eq`, depending on the side of the equality `i = s`); `simp` may finish.
@[blueprint "aux:tagged-mon-degree-of"
  (statement := /-- The tag $z^S$ has degree $1$ in $z_s$ if $s\in S$, and $0$
    otherwise. -/)]
lemma degreeOf_tagMon {D : ℕ} (S : Pos D) (s : Fin D) :
    (tagMon S).degreeOf s = if s ∈ S then 1 else 0 := by
  rw [tagMon_eq_monomial, MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero,
    Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

-- HINT: `rw [tagMon_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero]`; the goal is
-- `((∑ s ∈ S, Finsupp.single s 1).sum fun _ e => e) = S.card`. Use
-- `Finsupp.sum_fintype _ _ (fun _ => rfl)`, `Finsupp.finsetSum_apply`, `Finsupp.single_apply`,
-- `Finset.sum_comm`, `Finset.sum_ite_eq`, `Finset.sum_const`, `smul_eq_mul`, `mul_one`
-- (or: the left side is `Finsupp.degree _`, `map_sum`, `Finsupp.degree_single`).
@[blueprint "aux:tagged-mon-total-degree"
  (statement := /-- The tag $z^S$ has total degree $|S|$. -/)]
lemma totalDegree_tagMon {D : ℕ} (S : Pos D) : (tagMon S).totalDegree = S.card := by
  rw [tagMon_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, Finset.sum_const, smul_eq_mul]

@[blueprint "lem:tagged-reads-factor"
  (statement := /-- An entry that reads across direction $s$ has a factor $z_s$: if
    $s\in p\oplus p'$ (the row position and the column position differ in the coordinate
    $s$), then $z_s\mid M(t,z)_{p,p'}$. -/)]
theorem X_dvd_taggedPencil_apply (D : ℕ) (x y : Pos D → Bool) (p p' : Pos D) {s : Fin D}
    (hs : s ∈ symmDiff p p') :
    Polynomial.C (MvPolynomial.X s : MvPolynomial (Fin D) ℤ) ∣ taggedPencil D x y p p' := by
  rw [taggedPencil_apply_eq]
  split_ifs
  · exact Dvd.dvd.mul_right
      (map_dvd Polynomial.C (Finset.dvd_prod_of_mem (fun s => MvPolynomial.X s) hs)) _
  · exact dvd_zero _

/-! ## 3. Tag degree at most layer number -/

-- HINT: `intro k`, `rw [Polynomial.coeff_zero, MvPolynomial.totalDegree_zero]`,
-- `exact Nat.zero_le k`.
@[blueprint "aux:tagged-bounded-zero"
  (statement := /-- $0$ is tag-bounded. -/)]
lemma tagBounded_zero {D : ℕ} : TagBounded (0 : Polynomial (MvPolynomial (Fin D) ℤ)) := by
  intro k
  rw [Polynomial.coeff_zero, MvPolynomial.totalDegree_zero]
  exact Nat.zero_le k

-- HINT: `intro k`, `rw [Polynomial.coeff_one]` (`coeff 1 k = if k = 0 then 1 else 0`),
-- `split_ifs`, then `MvPolynomial.totalDegree_one` resp. `MvPolynomial.totalDegree_zero` and
-- `Nat.zero_le` (`simp` closes both cases).
@[blueprint "aux:tagged-bounded-one"
  (statement := /-- $1$ is tag-bounded. -/)]
lemma tagBounded_one {D : ℕ} : TagBounded (1 : Polynomial (MvPolynomial (Fin D) ℤ)) := by
  intro k
  rw [Polynomial.coeff_one]
  split_ifs with h
  · subst h
    simp
  · simp

-- HINT: `intro k`, `rw [Polynomial.coeff_add]`,
-- `exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf k) (hg k))`.
@[blueprint "aux:tagged-bounded-add"
  (statement := /-- Sums of tag-bounded polynomials are tag-bounded. -/)]
lemma tagBounded_add {D : ℕ} {f g : Polynomial (MvPolynomial (Fin D) ℤ)}
    (hf : TagBounded f) (hg : TagBounded g) : TagBounded (f + g) := by
  intro k
  rw [Polynomial.coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf k) (hg k))

-- HINT: `intro k`, `rw [Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]`, `exact hf k`.
@[blueprint "aux:tagged-bounded-neg"
  (statement := /-- The negative of a tag-bounded polynomial is tag-bounded. -/)]
lemma tagBounded_neg {D : ℕ} {f : Polynomial (MvPolynomial (Fin D) ℤ)}
    (hf : TagBounded f) : TagBounded (-f) := by
  intro k
  rw [Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]
  exact hf k

-- HINT: `intro k`, `rw [Polynomial.coeff_mul]` (a sum over `Finset.antidiagonal k`),
-- `refine MvPolynomial.totalDegree_finsetSum_le fun ij hij => ?_`,
-- `have h := Finset.mem_antidiagonal.mp hij` (`ij.1 + ij.2 = k`),
-- `exact (MvPolynomial.totalDegree_mul _ _).trans (by have := hf ij.1; have := hg ij.2; omega)`.
@[blueprint "aux:tagged-bounded-mul"
  (statement := /-- Products of tag-bounded polynomials are tag-bounded: the coefficient of
    $t^k$ in $fg$ is $\sum_{i+j=k}f_ig_j$, of total degree at most $i+j=k$. -/)]
lemma tagBounded_mul {D : ℕ} {f g : Polynomial (MvPolynomial (Fin D) ℤ)}
    (hf : TagBounded f) (hg : TagBounded g) : TagBounded (f * g) := by
  intro k
  rw [Polynomial.coeff_mul]
  refine MvPolynomial.totalDegree_finsetSum_le fun ij hij => ?_
  have h : ij.1 + ij.2 = k := by
    simpa using hij
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    have h1 := hf ij.1
    have h2 := hg ij.2
    omega)

-- HINT: `intro k`, `rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]`; `by_cases hk :
-- k < g.totalDegree`. If so, `Polynomial.X_pow_dvd_iff.mp h k hk : e.coeff k = 0`, rewrite and
-- `simp` (`map_zero`, `mul_zero`, `MvPolynomial.totalDegree_zero`). Otherwise
-- `(MvPolynomial.totalDegree_mul _ _).trans` and `MvPolynomial.totalDegree_C`, `add_zero`,
-- `not_lt.mp hk`.
@[blueprint "aux:tagged-bounded-entry"
  (statement := /-- If $g\in\mathbb Z[z]$ and $e\in\mathbb Z[t]$ is divisible by
    $t^{\deg g}$, then $g\cdot e(t)$ is tag-bounded: its coefficient of $t^k$ is $e_k\,g$,
    which is $0$ for $k<\deg g$. -/)]
lemma tagBounded_C_mul_map {D : ℕ} (g : MvPolynomial (Fin D) ℤ) (e : Polynomial ℤ)
    (h : (Polynomial.X : Polynomial ℤ) ^ g.totalDegree ∣ e) :
    TagBounded (Polynomial.C g * e.map MvPolynomial.C) := by
  intro k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases hk : k < g.totalDegree
  · rw [Polynomial.X_pow_dvd_iff.mp h k hk]
    simp
  · rw [not_lt] at hk
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, add_zero]; exact hk)

@[blueprint "aux:tagged-bounded-units-smul"
  (statement := /-- A tag-bounded polynomial multiplied by a sign $\pm1$ is tag-bounded. -/)]
lemma tagBounded_units_smul {D : ℕ} (u : ℤˣ) {f : Polynomial (MvPolynomial (Fin D) ℤ)}
    (hf : TagBounded f) : TagBounded (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rwa [one_smul]
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact tagBounded_neg hf

@[blueprint "lem:tagged-bounded-det"
  (statement := /-- The determinant of a matrix with tag-bounded entries is tag-bounded
    (the tag-bounded polynomials form a subring: the monomials of weight
    $k-|\alpha|_1\ge0$ for the weights $\mathrm{wt}(t)=1$, $\mathrm{wt}(z_s)=-1$). -/)]
theorem tagBounded_det {D : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (Polynomial (MvPolynomial (Fin D) ℤ))) (h : ∀ i j, TagBounded (M i j)) :
    TagBounded M.det := by
  /-- Leibniz formula: a signed sum of products of entries. -/
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ TagBounded (fun _ _ => tagBounded_add) tagBounded_zero
    fun σ _ => ?_
  exact tagBounded_units_smul _
    (Finset.prod_induction _ TagBounded (fun _ _ => tagBounded_mul) tagBounded_one
      fun i _ => h _ _)

@[blueprint "lem:tagged-bounded-entry"
  (statement := /-- Every entry of the tagged pencil is tag-bounded: it is
    $z^{p\oplus p'}e_m(t)$ with $m=|p\oplus p'|$ and $t^m\mid e_m$ (layer $j$ uses reads of
    length at most $j$). -/)]
theorem tagBounded_taggedPencil_apply (D : ℕ) (x y : Pos D → Bool) (p p' : Pos D) :
    TagBounded (taggedPencil D x y p p') := by
  rw [taggedPencil_apply_eq]
  split_ifs
  · refine tagBounded_C_mul_map _ _ ?_
    rw [totalDegree_tagMon]
    exact X_pow_dvd_entryPoly D _
  · exact tagBounded_zero

@[blueprint "lem:tagged-degree"
  (statement := /-- Tag degree at most layer number. For every $k$, the coefficient of $t^k$
    in $\det M(t,z)$ has total degree at most $k$ in $z$: every monomial $t^kz^\alpha$
    occurring in the determinant of the tagged pencil has $|\alpha|_1\le k$. -/)]
theorem tagBounded_det_taggedPencil (D : ℕ) (x y : Pos D → Bool) :
    TagBounded (taggedPencil D x y).det :=
  tagBounded_det _ fun p p' => tagBounded_taggedPencil_apply D x y p p'

@[blueprint "lem:tagged-degree-coeff"
  (statement := /-- The same statement on coefficients: if
    $[t^kz^\alpha]\det M(t,z)\ne0$, then $|\alpha|_1=\sum_s\alpha_s\le k$. -/)]
theorem sum_le_of_coeff_det_taggedPencil_ne_zero (D : ℕ) (x y : Pos D → Bool) (k : ℕ)
    (α : Fin D →₀ ℕ) (h : ((taggedPencil D x y).det.coeff k).coeff α ≠ 0) :
    ∑ s, α s ≤ k := by
  have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  exact h1.trans (tagBounded_det_taggedPencil D x y k)

/-! ## Read degree in one direction -/

-- HINT: `intro k`, `rw [Polynomial.coeff_zero, MvPolynomial.degreeOf_zero]`,
-- `exact Nat.zero_le n`.
@[blueprint "aux:tagged-read-zero"
  (statement := /-- $0$ has read degree at most $n$ in every direction. -/)]
lemma readBounded_zero {D : ℕ} (s : Fin D) (n : ℕ) :
    ReadBounded s n (0 : Polynomial (MvPolynomial (Fin D) ℤ)) := by
  intro k
  rw [Polynomial.coeff_zero, MvPolynomial.degreeOf_zero]
  exact Nat.zero_le n

-- HINT: `intro k`, `rw [Polynomial.coeff_one]`, `split_ifs`, then
-- `MvPolynomial.degreeOf_one` resp. `MvPolynomial.degreeOf_zero` (`simp` closes both cases).
@[blueprint "aux:tagged-read-one"
  (statement := /-- $1$ has read degree $0$ in every direction. -/)]
lemma readBounded_one {D : ℕ} (s : Fin D) :
    ReadBounded s 0 (1 : Polynomial (MvPolynomial (Fin D) ℤ)) := by
  intro k
  rw [Polynomial.coeff_one]
  split_ifs
  · rw [MvPolynomial.degreeOf_one]
  · rw [MvPolynomial.degreeOf_zero]

-- HINT: `intro k`, `rw [Polynomial.coeff_add]`,
-- `exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (hf k) (hg k))`.
@[blueprint "aux:tagged-read-add"
  (statement := /-- Sums of polynomials of read degree at most $n$ in direction $s$ have
    read degree at most $n$ in direction $s$. -/)]
lemma readBounded_add {D : ℕ} {s : Fin D} {n : ℕ} {f g : Polynomial (MvPolynomial (Fin D) ℤ)}
    (hf : ReadBounded s n f) (hg : ReadBounded s n g) : ReadBounded s n (f + g) := by
  intro k
  rw [Polynomial.coeff_add]
  exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (hf k) (hg k))

-- HINT: `intro k`, `rw [Polynomial.coeff_neg, MvPolynomial.degreeOf_neg]`, `exact hf k`.
@[blueprint "aux:tagged-read-neg"
  (statement := /-- The negative of a polynomial of read degree at most $n$ in direction $s$
    has read degree at most $n$ in direction $s$. -/)]
lemma readBounded_neg {D : ℕ} {s : Fin D} {n : ℕ} {f : Polynomial (MvPolynomial (Fin D) ℤ)}
    (hf : ReadBounded s n f) : ReadBounded s n (-f) := by
  intro k
  rw [Polynomial.coeff_neg, MvPolynomial.degreeOf_neg]
  exact hf k

-- HINT: `intro k`, `rw [Polynomial.coeff_mul]`,
-- `refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun ij _ => ?_)`,
-- `exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hf ij.1) (hg ij.2))`.
@[blueprint "aux:tagged-read-mul"
  (statement := /-- Read degrees add under products: if $f$ has read degree at most $a$ and
    $g$ at most $b$ in direction $s$, then $fg$ has read degree at most $a+b$. -/)]
lemma readBounded_mul {D : ℕ} {s : Fin D} {a b : ℕ}
    {f g : Polynomial (MvPolynomial (Fin D) ℤ)}
    (hf : ReadBounded s a f) (hg : ReadBounded s b g) : ReadBounded s (a + b) (f * g) := by
  intro k
  rw [Polynomial.coeff_mul]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun ij _ => ?_)
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hf ij.1) (hg ij.2))

-- HINT: `classical`, `induction t using Finset.induction_on with`; `empty`:
-- `simpa using readBounded_one s` (`Finset.prod_empty`, `Finset.card_empty`); `insert a t ha ih`:
-- `rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]`, then
-- `exact readBounded_mul (h a (Finset.mem_insert_self a t))
--   (ih fun i hi => h i (Finset.mem_insert_of_mem hi))`.
@[blueprint "aux:tagged-read-prod"
  (statement := /-- A product of $|T|$ polynomials of read degree at most $1$ in direction
    $s$ has read degree at most $|T|$ in direction $s$. -/)]
lemma readBounded_prod_card {D : ℕ} {ι : Type*} (s : Fin D) (t : Finset ι)
    (f : ι → Polynomial (MvPolynomial (Fin D) ℤ)) (h : ∀ i ∈ t, ReadBounded s 1 (f i)) :
    ReadBounded s t.card (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using readBounded_one s
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact readBounded_mul (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

-- HINT: `intro k`, `rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]`,
-- `exact (MvPolynomial.degreeOf_mul_C_le g s _).trans h`
-- (`degreeOf_mul_C_le p i c : degreeOf i (p * C c) ≤ degreeOf i p`).
@[blueprint "aux:tagged-read-entry"
  (statement := /-- If $g\in\mathbb Z[z]$ has degree at most $n$ in $z_s$ and
    $e\in\mathbb Z[t]$, then $g\cdot e(t)$ has read degree at most $n$ in direction $s$. -/)]
lemma readBounded_C_mul_map {D : ℕ} (s : Fin D) (n : ℕ) (g : MvPolynomial (Fin D) ℤ)
    (e : Polynomial ℤ) (h : g.degreeOf s ≤ n) :
    ReadBounded s n (Polynomial.C g * e.map MvPolynomial.C) := by
  intro k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  exact (MvPolynomial.degreeOf_mul_C_le g s _).trans h

@[blueprint "aux:tagged-read-mono"
  (statement := /-- Read degree bounds are monotone in the bound. -/)]
lemma ReadBounded.mono {D : ℕ} {s : Fin D} {m n : ℕ}
    {f : Polynomial (MvPolynomial (Fin D) ℤ)} (hf : ReadBounded s m f) (hmn : m ≤ n) :
    ReadBounded s n f := fun k => (hf k).trans hmn

@[blueprint "aux:tagged-read-units-smul"
  (statement := /-- Multiplication by a sign $\pm1$ preserves read degree bounds. -/)]
lemma readBounded_units_smul {D : ℕ} {s : Fin D} {n : ℕ} (u : ℤˣ)
    {f : Polynomial (MvPolynomial (Fin D) ℤ)} (hf : ReadBounded s n f) :
    ReadBounded s n (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rwa [one_smul]
  · rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact readBounded_neg hf

@[blueprint "lem:tagged-read-det"
  (statement := /-- The determinant of an $n\times n$ matrix whose entries have read degree
    at most $1$ in direction $s$ has read degree at most $n$ in direction $s$. -/)]
theorem readBounded_det {D : ℕ} {n : Type*} [Fintype n] [DecidableEq n] (s : Fin D)
    (M : Matrix n n (Polynomial (MvPolynomial (Fin D) ℤ))) (h : ∀ i j, ReadBounded s 1 (M i j)) :
    ReadBounded s (Fintype.card n) M.det := by
  /-- Leibniz formula: a signed sum of products of $n$ entries. -/
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (ReadBounded s (Fintype.card n)) (fun _ _ => readBounded_add)
    (readBounded_zero s _) fun σ _ => ?_
  exact readBounded_units_smul _
    (readBounded_prod_card s Finset.univ (fun i => M (σ i) i) fun i _ => h _ _)

@[blueprint "lem:tagged-reads-degree"
  (statement := /-- Individual read degree at most one. The entry $(p,p')$ of the tagged
    pencil has degree at most $1$ in $z_s$ if $s\in p\oplus p'$, and does not involve $z_s$
    if $s\notin p\oplus p'$: an entry reads across direction $s$ only with a factor
    $z_s$. -/)]
theorem readBounded_taggedPencil_apply (D : ℕ) (x y : Pos D → Bool) (s : Fin D) (p p' : Pos D) :
    ReadBounded s (if s ∈ symmDiff p p' then 1 else 0) (taggedPencil D x y p p') := by
  have h := readBounded_C_mul_map s _ (tagMon (symmDiff p p'))
    (entryPoly D (symmDiff p p').card) (degreeOf_tagMon (symmDiff p p') s).le
  rw [taggedPencil_apply_eq]
  by_cases hxy : x p = y p'
  · simp only [hxy, ↓reduceIte]
    exact h
  · simp only [hxy, ↓reduceIte]
    exact readBounded_zero s _

@[blueprint "lem:tagged-read-degree"
  (statement := /-- Read degree of the determinant. Every monomial $t^kz^\alpha$ occurring
    in the determinant of the tagged pencil has $\alpha_s\le q=2^D$ for every direction
    $s$ (each of the $q$ rows reads across $s$ at most once). -/)]
theorem readBounded_det_taggedPencil (D : ℕ) (x y : Pos D → Bool) (s : Fin D) :
    ReadBounded s (2 ^ D) (taggedPencil D x y).det := by
  rw [← card_pos D]
  refine readBounded_det s _ fun p p' => ?_
  refine (readBounded_taggedPencil_apply D x y s p p').mono ?_
  split_ifs <;> simp

@[blueprint "lem:tagged-read-degree-coeff"
  (statement := /-- The same statement on coefficients: if
    $[t^kz^\alpha]\det M(t,z)\ne0$, then $\alpha_s\le 2^D$ for every direction $s$. -/)]
theorem le_of_coeff_det_taggedPencil_ne_zero (D : ℕ) (x y : Pos D → Bool) (k : ℕ)
    (α : Fin D →₀ ℕ) (h : ((taggedPencil D x y).det.coeff k).coeff α ≠ 0) (s : Fin D) :
    α s ≤ 2 ^ D :=
  (MvPolynomial.monomial_le_degreeOf s (MvPolynomial.mem_support_iff.mpr h)).trans
    (readBounded_det_taggedPencil D x y s k)

/-! ## 4. Truncation (Lemma 21.2) -/

-- HINT: `rw [Polynomial.eval_eq_sum_range' h 1]`
-- (`eval x p = ∑ i ∈ range n, p.coeff i * x ^ i` for `p.natDegree < n`), then `simp`
-- (`one_pow`, `mul_one`).
@[blueprint "aux:tagged-sum-coeff-eval-one"
  (statement := /-- For $f\in\mathbb Z[t]$ of degree less than $n$, the sum of the
    coefficients of $t^0,\dots,t^{n-1}$ is $f(1)$. -/)]
lemma sum_range_coeff_eq_eval_one {f : Polynomial ℤ} {n : ℕ} (h : f.natDegree < n) :
    ∑ k ∈ Finset.range n, f.coeff k = f.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' h 1]
  simp

@[blueprint "lem:tagged-trunc-eval"
  (statement := /-- Lemma 21.2 (a). For a cutoff $W\ge\mathrm{bud}(D)$, the truncation
    $P_W(z)=\sum_{k\le W}[t^k]\det M(t,z)$ satisfies $P_W(\mathbf 1)=\det\tilde M(1)$: the
    truncation in $t$ does not change the value at $z=\mathbf 1$, $t=1$. -/)]
theorem eval_one_tagTrunc (D : ℕ) (x y : Pos D → Bool) {W : ℕ} (hW : degBudget D ≤ W) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (tagTrunc D x y W) = (pencil D x y).det.eval 1 := by
  /-- At $z=\mathbf 1$ the coefficient of $t^k$ becomes the coefficient of $t^k$ in
  $\det\tilde M(t)$, a polynomial of degree at most $\mathrm{bud}(D)\le W$. -/
  rw [tagTrunc, map_sum, ← sum_range_coeff_eq_eval_one
    (Nat.lt_succ_of_le ((natDegree_det_pencil_le D x y).trans hW)), ← det_taggedPencil_map]
  exact Finset.sum_congr rfl fun k _ => (Polynomial.coeff_map _ _).symm

@[blueprint "lem:tagged-trunc-degree"
  (statement := /-- Lemma 21.2 (b). For every cutoff $W$, the truncation $P_W$ has total
    degree at most $W$ in $z$, because every monomial $t^kz^\alpha$ of the determinant has
    $|\alpha|_1\le k$. -/)]
theorem totalDegree_tagTrunc_le (D : ℕ) (x y : Pos D → Bool) (W : ℕ) :
    (tagTrunc D x y W).totalDegree ≤ W :=
  MvPolynomial.totalDegree_finsetSum_le fun k hk =>
    (tagBounded_det_taggedPencil D x y k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

@[blueprint "atlas:lem-21-2"
  (statement := /-- Lemma 21.2 for one orbit (integer read-degree projection). Let
    $W\ge\mathrm{bud}(D)$ and
    $P_W(z):=\mathrm{Trunc}_{t,\le W}\det M(t,z)\big|_{t=1}$. Then
    $$P_W(\mathbf 1)=\operatorname{sgn}(p\mapsto\bar p)\prod_{p}[x_p=y_{\bar p}]
      \qquad\text{and}\qquad\deg P_W\le W .$$
    (The companion takes $W=\lceil 2q(\sqrt{d'}+1)\rceil\ge\mathrm{bud}(D)$.) -/)]
theorem tagTrunc_spec (D : ℕ) (x y : Pos D → Bool) {W : ℕ} (hW : degBudget D ≤ W) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (tagTrunc D x y W)
        = ((Equiv.Perm.sign (swapPerm (Finset.univ : Pos D)) : ℤˣ) : ℤ)
          * ∏ p : Pos D, (if x p = y (antipode p) then 1 else 0)
      ∧ (tagTrunc D x y W).totalDegree ≤ W :=
  ⟨(eval_one_tagTrunc D x y hW).trans (det_pencil_eval_one D x y),
    totalDegree_tagTrunc_le D x y W⟩

/-! ## The orbit-labelled index and the decomposition -/

-- HINT: `unfold tagIndex tagBox`, `rw [Finset.sum_filter, Finset.sum_product]`,
-- `refine Finset.sum_congr rfl fun k _ => ?_`, `rw [Finset.sum_filter]`.
@[blueprint "aux:tagged-sum-index"
  (statement := /-- A sum over the index set is an iterated sum:
    $\sum_{(k,\alpha)\in\Lambda(D,W)}F(k,\alpha)
      =\sum_{k=0}^{W}\ \sum_{\alpha_s\le q,\ |\alpha|_1\le k}F(k,\alpha)$. -/)]
lemma sum_tagIndex (D W : ℕ) (F : ℕ × (Fin D → ℕ) → ℤ) :
    ∑ β ∈ tagIndex D W, F β = ∑ k ∈ Finset.range (W + 1), ∑ a ∈ tagBox D k, F (k, a) := by
  unfold tagIndex tagBox
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter]

-- HINT: `rw [MvPolynomial.eval_eq]`
-- (`eval X f = ∑ d ∈ f.support, f.coeff d * ∏ i ∈ d.support, X i ^ d i`), then
-- `refine Finset.sum_congr rfl fun α _ => ?_` and `simp` (`one_pow`, `Finset.prod_const_one`,
-- `mul_one`).
@[blueprint "aux:tagged-eval-one-support"
  (statement := /-- The value of $f\in\mathbb Z[z_1,\dots,z_D]$ at $z=\mathbf 1$ is the sum
    of its coefficients. -/)]
lemma eval_one_eq_sum_support {D : ℕ} (f : MvPolynomial (Fin D) ℤ) :
    MvPolynomial.eval (fun _ => (1 : ℤ)) f = ∑ α ∈ f.support, f.coeff α := by
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp

-- HINT: let `e := (Finsupp.equivFunOnFinite (α := Fin D) (M := ℕ)).symm.toEmbedding`. By
-- `Finset.sum_map`, `∑ a ∈ T, f.coeff (Finsupp.equivFunOnFinite.symm a) = ∑ α ∈ T.map e,
-- f.coeff α`; then `Finset.sum_subset` with `f.support ⊆ T.map e` (`Finset.mem_map`, witness
-- `⇑α`, `h α hα`, `Finsupp.equivFunOnFinite_symm_coe α : equivFunOnFinite.symm ⇑α = α`) and
-- `MvPolynomial.notMem_support_iff : m ∉ p.support ↔ p.coeff m = 0` for the other terms.
@[blueprint "aux:tagged-sum-coeff-support"
  (statement := /-- If $T$ is a finite set of exponent vectors containing the support of
    $f\in\mathbb Z[z_1,\dots,z_D]$, then $\sum_{\alpha\in T}[z^\alpha]f$ is the sum of all
    coefficients of $f$. -/)]
lemma sum_coeff_eq_sum_support {D : ℕ} (f : MvPolynomial (Fin D) ℤ) (T : Finset (Fin D → ℕ))
    (h : ∀ α ∈ f.support, (⇑α : Fin D → ℕ) ∈ T) :
    ∑ a ∈ T, f.coeff (Finsupp.equivFunOnFinite.symm a) = ∑ α ∈ f.support, f.coeff α := by
  classical
  let e : (Fin D → ℕ) ↪ (Fin D →₀ ℕ) :=
    (Finsupp.equivFunOnFinite (α := Fin D) (M := ℕ)).symm.toEmbedding
  have hmap : ∑ a ∈ T, f.coeff (Finsupp.equivFunOnFinite.symm a)
      = ∑ α ∈ T.map e, f.coeff α := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro α hα
    rw [Finset.mem_map]
    refine ⟨(⇑α : Fin D → ℕ), h α hα, ?_⟩
    exact Finsupp.equivFunOnFinite_symm_coe α
  · intro α hαT hαsupp
    rw [MvPolynomial.notMem_support_iff] at hαsupp
    exact hαsupp

-- HINT: `simp only [tagBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]`,
-- `constructor`. First part: `fun s => Nat.lt_succ_of_le
-- ((MvPolynomial.monomial_le_degreeOf s hα).trans (h2 s))`. Second part:
-- `have h := MvPolynomial.le_totalDegree hα` (`(α.sum fun _ e => e) ≤ f.totalDegree`),
-- `rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h`, `exact h.trans h1`.
@[blueprint "aux:tagged-mem-box"
  (statement := /-- If $f\in\mathbb Z[z_1,\dots,z_D]$ has total degree at most $k$ and
    degree at most $q=2^D$ in each variable, then every exponent vector $\alpha$ of its
    support satisfies $\alpha_s\le q$ for all $s$ and $|\alpha|_1\le k$. -/)]
lemma coe_mem_tagBox {D k : ℕ} {f : MvPolynomial (Fin D) ℤ} (h1 : f.totalDegree ≤ k)
    (h2 : ∀ s, f.degreeOf s ≤ 2 ^ D) {α : Fin D →₀ ℕ} (hα : α ∈ f.support) :
    (⇑α : Fin D → ℕ) ∈ tagBox D k := by
  simp only [tagBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro s
    exact Nat.lt_succ_of_le
      ((MvPolynomial.monomial_le_degreeOf s hα).trans (h2 s))
  · have h := MvPolynomial.le_totalDegree hα
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans h1

@[blueprint "lem:tagged-sum-box"
  (statement := /-- For every $k$, the tagged coefficients with layer number $k$ in the
    index set sum to the value at $z=\mathbf 1$ of the coefficient of $t^k$:
    $$\sum_{\alpha_s\le q,\ |\alpha|_1\le k}[t^kz^\alpha]\det M(t,z)
      =\bigl([t^k]\det M(t,z)\bigr)(\mathbf 1),$$
    because every monomial $t^kz^\alpha$ of the determinant has $|\alpha|_1\le k$ and
    $\alpha_s\le q$. -/)]
theorem sum_tagBox_tagCoeff (D : ℕ) (x y : Pos D → Bool) (k : ℕ) :
    ∑ a ∈ tagBox D k, tagCoeff D x y (k, a)
      = MvPolynomial.eval (fun _ => (1 : ℤ)) ((taggedPencil D x y).det.coeff k) := by
  rw [eval_one_eq_sum_support]
  exact sum_coeff_eq_sum_support _ _ fun α hα =>
    coe_mem_tagBox (tagBounded_det_taggedPencil D x y k)
      (fun s => readBounded_det_taggedPencil D x y s k) hα

@[blueprint "lem:orb-decomposition"
  (statement := /-- Tagged decomposition of one orbit (Lemma \texttt{lem:orb}, identity, per
    orbit). For a cutoff $W\ge\mathrm{bud}(D)$, the signed wire-equality indicator is the sum
    of the tagged coefficients over the orbit-labelled index
    $\Lambda(D,W)=\{(k,\alpha):0\le k\le W,\ 0\le\alpha_s\le q,\ |\alpha|_1\le k\}$:
    $$\operatorname{sgn}(p\mapsto\bar p)\prod_{p}[x_p=y_{\bar p}]
      =\sum_{(k,\alpha)\in\Lambda(D,W)}[t^kz^\alpha]\det M(t,z).$$
    Zero coefficients are allowed. Differences with the paper's $\Lambda_\omega$: the cutoff
    $W$ is a parameter (any $W\ge\mathrm{bud}(D)$; the paper takes
    $w_\omega=\lceil 2q(\sqrt{d'}+1)\rceil$, see the next statement), and the orbit sign is
    kept on the left-hand side instead of being absorbed in the determinant. -/)]
theorem orbit_decomposition (D : ℕ) (x y : Pos D → Bool) {W : ℕ} (hW : degBudget D ≤ W) :
    ((Equiv.Perm.sign (swapPerm (Finset.univ : Pos D)) : ℤˣ) : ℤ)
        * ∏ p : Pos D, (if x p = y (antipode p) then 1 else 0)
      = ∑ β ∈ tagIndex D W, tagCoeff D x y β := by
  /-- Both sides are $P_W(\mathbf 1)$: the left one by Lemma 21.2 (a), the right one layer by
  layer. -/
  rw [sum_tagIndex, ← det_pencil_eval_one, ← eval_one_tagTrunc D x y hW, tagTrunc, map_sum]
  exact Finset.sum_congr rfl fun k _ => (sum_tagBox_tagCoeff D x y k).symm

@[blueprint "aux:deg-budget-le-ceil"
  (statement := /-- $\mathrm{bud}(D)\le\lceil 2q(\sqrt D+1)\rceil$, $q=2^D$. -/)]
lemma degBudget_le_ceil (D : ℕ) : degBudget D ≤ ⌈2 * (2 : ℝ) ^ D * (Real.sqrt D + 1)⌉₊ := by
  refine Nat.cast_le (α := ℝ).mp ?_
  have h1 := degBudget_le_sqrt D
  have h2 : 2 * (2 : ℝ) ^ D * Real.sqrt D ≤ 2 * (2 : ℝ) ^ D * (Real.sqrt D + 1) := by
    have : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ D := by positivity
    nlinarith
  exact (h1.trans h2).trans (Nat.le_ceil _)

@[blueprint "lem:orb-decomposition-paper"
  (statement := /-- Tagged decomposition with the paper's index set: for
    $w_\omega=\lceil 2q(\sqrt{d'}+1)\rceil$, $q=2^{d'}$, $D=d'$, and
    $\Lambda_\omega=\{(k,\alpha):0\le k\le w_\omega,\ 0\le\alpha_s\le q,\ |\alpha|_1\le k\}$,
    $$\operatorname{sgn}(p\mapsto\bar p)\prod_{p}[x_p=y_{\bar p}]
      =\sum_{(k,\alpha)\in\Lambda_\omega}[t^kz^\alpha]\det M_\omega(t,z).$$ -/)]
theorem orbit_decomposition_ceil (D : ℕ) (x y : Pos D → Bool) :
    ((Equiv.Perm.sign (swapPerm (Finset.univ : Pos D)) : ℤˣ) : ℤ)
        * ∏ p : Pos D, (if x p = y (antipode p) then 1 else 0)
      = ∑ β ∈ tagIndex D ⌈2 * (2 : ℝ) ^ D * (Real.sqrt D + 1)⌉₊, tagCoeff D x y β :=
  orbit_decomposition D x y (degBudget_le_ceil D)

@[blueprint "lem:orb-decomposition-signed"
  (statement := /-- The same decomposition with the orbit sign absorbed in the coefficients,
    as in the paper: for $W\ge\mathrm{bud}(D)$ and
    $A_\beta:=\operatorname{sgn}(p\mapsto\bar p)\,[t^kz^\alpha]\det M(t,z)$,
    $$\prod_{p}[x_p=y_{\bar p}]=\sum_{\beta\in\Lambda(D,W)}A_\beta .$$ -/)]
theorem orbit_decomposition_signed (D : ℕ) (x y : Pos D → Bool) {W : ℕ}
    (hW : degBudget D ≤ W) :
    ∏ p : Pos D, (if x p = y (antipode p) then (1 : ℤ) else 0)
      = ∑ β ∈ tagIndex D W,
          ((Equiv.Perm.sign (swapPerm (Finset.univ : Pos D)) : ℤˣ) : ℤ) * tagCoeff D x y β := by
  rw [← Finset.mul_sum, ← orbit_decomposition D x y hW, ← mul_assoc, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_mul]

end TC0SubExp.Kernel
