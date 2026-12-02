import TC0SubExp.Kernel.GlobalDefs
import TC0SubExp.Kernel.RowSplit

/-!
# K7, part 2: row splitting with allocations (one orbit)

`Kernel.tagCoeff_eq_sum_orbitRecs`: a coefficient of the tagged determinant of an orbit is a
signed sum over the row-splitting records of products of two side coefficients;
`Kernel.sideCoeff_congr`: a side coefficient reads the labels of its side only.

## Organization of the proof of `Kernel.tagCoeff_eq_sum_orbitRecs`

* coefficients of sums and of integer multiples (`tagCoeffOf_sum`, `tagCoeffOf_intCast_mul`);
* (G1) the coefficient of `z_i ^ m * G` when `G` does not involve `z_i`
  (`mvCoeff_X_pow_mul_of_degreeOf`, `tagCoeffOf_C_X_pow_mul`);
* (G2) the convolution formula for the coefficient of a product at an exponent whose `i`-th
  coordinate is `0`, as a sum over the allocations (`polyCoeff_mul_eq_sum_range`,
  `mvCoeff_mul_update`, `tagCoeffOf_mul_update`);
* one term of the row splitting (`tagCoeffOf_rowSplit_term`);
* a sum over the records as an iterated sum (`mem_orbitRecs_some`, `sum_orbitRecs_some`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Kernel

/-! ## 6. Row splitting with allocations (one orbit) -/

@[blueprint "aux:global-adapted-exists"
  (statement := /-- There is a family of adapted permutations. (Tested: T3.1, by the explicit
    family that exchanges the $j$-th crossing row of one block with the $j$-th crossing row
    of the other.) -/)]
theorem exists_isAdaptedFamily :
    ∃ π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D), IsAdaptedFamily π := by
  /-- For every balanced set there is an adapted permutation (`lem:rowsplit-adapted-exists`);
  for the other sets take the identity. -/
  have h : ∀ (D : ℕ) (i : Fin D) (C : Finset (Pos D)), ∃ π : Equiv.Perm (Pos D),
      C ∈ balancedSets i → RowAdapted i C π := fun D i C => by
    by_cases hC : C ∈ balancedSets i
    · obtain ⟨π, hπ⟩ := exists_rowAdapted i C hC
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨1, fun h => absurd h hC⟩
  choose π hπ using h
  exact ⟨π, fun D i C hC => hπ D i C hC⟩

/-! ### Coefficients of sums and of integer multiples -/

@[blueprint "aux:global-split-coeff-sum"
  (statement := /-- The coefficient of $t^kz^\alpha$ is additive:
    $[t^kz^\alpha]\sum_{j\in S}f_j=\sum_{j\in S}[t^kz^\alpha]f_j$. -/)]
lemma tagCoeffOf_sum {D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial (Fin D) ℤ)) (β : ℕ × (Fin D → ℕ)) :
    tagCoeffOf (∑ j ∈ s, f j) β = ∑ j ∈ s, tagCoeffOf (f j) β := by
  unfold tagCoeffOf
  rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]

@[blueprint "aux:global-split-coeff-int-mul"
  (statement := /-- The coefficient of $t^kz^\alpha$ commutes with the multiplication by an
    integer $n$: $[t^kz^\alpha](nF)=n\,[t^kz^\alpha]F$. -/)]
lemma tagCoeffOf_intCast_mul {D : ℕ} (n : ℤ) (F : Polynomial (MvPolynomial (Fin D) ℤ))
    (β : ℕ × (Fin D → ℕ)) :
    tagCoeffOf ((n : Polynomial (MvPolynomial (Fin D) ℤ)) * F) β = n * tagCoeffOf F β := by
  unfold tagCoeffOf
  rw [← zsmul_eq_mul, Polynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul]

/-! ### (G1) The coefficient of `z_i ^ m * G` when `G` does not involve `z_i` -/

@[blueprint "aux:global-split-coeff-free"
  (statement := /-- If $q\in\mathbb Z[z_1,\dots,z_D]$ has degree $0$ in $z_i$, then
    $[z^a]q=0$ for every exponent $a$ with $a_i\ne0$. -/)]
lemma mvCoeff_eq_zero_of_degreeOf_le_zero {D : ℕ} {i : Fin D} {q : MvPolynomial (Fin D) ℤ}
    (hq : q.degreeOf i ≤ 0) (a : Fin D →₀ ℕ) (ha : a i ≠ 0) : q.coeff a = 0 := by
  by_contra hne
  have h := MvPolynomial.degreeOf_le_iff.mp hq a (MvPolynomial.mem_support_iff.mpr hne)
  exact ha (Nat.le_zero.mp h)

@[blueprint "aux:global-split-coeff-xpow"
  (statement := /-- For $q\in\mathbb Z[z_1,\dots,z_D]$ and an exponent $a$:
    $[z^a](z_i^mq)=[z^{a-me_i}]q$ if $m\le a_i$, and $0$ otherwise. -/)]
lemma mvCoeff_X_pow_mul {D : ℕ} (i : Fin D) (m : ℕ) (q : MvPolynomial (Fin D) ℤ)
    (a : Fin D →₀ ℕ) :
    (MvPolynomial.X i ^ m * q).coeff a
      = if m ≤ a i then q.coeff (a - Finsupp.single i m) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]
  simp only [Finsupp.single_le_iff]

@[blueprint "aux:global-split-sub-single"
  (statement := /-- For an exponent vector $\alpha$ with $\alpha_i=m$: $\alpha-me_i$ is
    $\alpha$ with the $i$-th coordinate set to $0$. -/)]
lemma equivFunOnFinite_symm_sub_single {D : ℕ} (i : Fin D) (m : ℕ) (α : Fin D → ℕ)
    (h : α i = m) :
    Finsupp.equivFunOnFinite.symm α - Finsupp.single i m
      = Finsupp.equivFunOnFinite.symm (Function.update α i 0) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [h]
  · simp [hj]

@[blueprint "aux:global-split-coeff-xpow-free"
  (statement := /-- If $q\in\mathbb Z[z_1,\dots,z_D]$ has degree $0$ in $z_i$, then for every
    exponent vector $\alpha$: $[z^\alpha](z_i^mq)=[z^{\alpha'}]q$ if $\alpha_i=m$, where
    $\alpha'$ is $\alpha$ with the $i$-th coordinate set to $0$, and $[z^\alpha](z_i^mq)=0$
    if $\alpha_i\ne m$. -/)]
lemma mvCoeff_X_pow_mul_of_degreeOf {D : ℕ} (i : Fin D) (m : ℕ) {q : MvPolynomial (Fin D) ℤ}
    (hq : q.degreeOf i ≤ 0) (α : Fin D → ℕ) :
    (MvPolynomial.X i ^ m * q).coeff (Finsupp.equivFunOnFinite.symm α)
      = if α i = m then q.coeff (Finsupp.equivFunOnFinite.symm (Function.update α i 0))
        else 0 := by
  rw [mvCoeff_X_pow_mul]
  have hα : (Finsupp.equivFunOnFinite.symm α) i = α i := rfl
  rw [hα]
  rcases lt_trichotomy (α i) m with h | h | h
  · /-- If $\alpha_i<m$ the monomial $z_i^m$ does not divide $z^\alpha$. -/
    rw [ite_eq_right (not_le.mpr h), ite_eq_right (ne_of_lt h)]
  · /-- If $\alpha_i=m$ the quotient is $z^{\alpha'}$. -/
    rw [ite_eq_left (le_of_eq h.symm), ite_eq_left h, equivFunOnFinite_symm_sub_single i m α h]
  · /-- If $\alpha_i>m$ the quotient involves $z_i$, and $q$ does not. -/
    rw [ite_eq_left (le_of_lt h), ite_eq_right (ne_of_gt h)]
    refine mvCoeff_eq_zero_of_degreeOf_le_zero hq _ ?_
    have h2 : (Finsupp.equivFunOnFinite.symm α - Finsupp.single i m) i = α i - m := by
      simp
    rw [h2]
    exact Nat.sub_ne_zero_of_lt h

@[blueprint "aux:global-split-coeff-tag-pow"
  (statement := /-- (G1) If $G\in\mathbb Z[z_1,\dots,z_D][t]$ does not involve $z_i$, then for
    $\beta=(k,\alpha)$:
    $$[t^kz^\alpha](z_i^mG)=\begin{cases}[t^kz^{\alpha'}]G&\alpha_i=m,\\0&\alpha_i\ne m,
      \end{cases}$$
    where $\alpha'$ is $\alpha$ with the $i$-th coordinate set to $0$. -/)]
lemma tagCoeffOf_C_X_pow_mul {D : ℕ} (i : Fin D) (m : ℕ)
    {G : Polynomial (MvPolynomial (Fin D) ℤ)} (hG : ReadBounded i 0 G)
    (β : ℕ × (Fin D → ℕ)) :
    tagCoeffOf (Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin D) ℤ) ^ m * G) β
      = if β.2 i = m then tagCoeffOf G (β.1, Function.update β.2 i 0) else 0 := by
  unfold tagCoeffOf
  rw [← Polynomial.C_pow, Polynomial.coeff_C_mul]
  exact mvCoeff_X_pow_mul_of_degreeOf i m (hG β.1) β.2

/-! ### (G2) The convolution formula at an exponent with `i`-th coordinate `0` -/

@[blueprint "aux:global-split-poly-conv"
  (statement := /-- The coefficient of $t^k$ of a product:
    $[t^k](FG)=\sum_{k^0=0}^{k}[t^{k^0}]F\cdot[t^{k-k^0}]G$. -/)]
lemma polyCoeff_mul_eq_sum_range {R : Type*} [Semiring R] (F G : Polynomial R) (k : ℕ) :
    (F * G).coeff k = ∑ k0 ∈ Finset.range (k + 1), F.coeff k0 * G.coeff (k - k0) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => F.coeff a * G.coeff b) k

@[blueprint "aux:global-split-antidiag-apply"
  (statement := /-- If two exponents $u,v$ have sum $\alpha'$ ($\alpha$ with the $i$-th
    coordinate set to $0$), then $u_j+v_j=0$ for $j=i$ and $u_j+v_j=\alpha_j$ for
    $j\ne i$. -/)]
lemma antidiag_update_apply {D : ℕ} (i : Fin D) (α : Fin D → ℕ)
    (x : (Fin D →₀ ℕ) × (Fin D →₀ ℕ))
    (h : x.1 + x.2 = Finsupp.equivFunOnFinite.symm (Function.update α i 0)) (j : Fin D) :
    x.1 j + x.2 j = if j = i then 0 else α j := by
  have hj := DFunLike.congr_fun h j
  rw [Finsupp.add_apply] at hj
  rw [hj]
  change Function.update α i 0 j = _
  rw [Function.update_apply]

@[blueprint "aux:global-split-antidiag-mem"
  (statement := /-- If two exponents $u,v$ have sum $\alpha'$ ($\alpha$ with the $i$-th
    coordinate set to $0$), then $u_i=0$ and $u_j\le\alpha_j$ for $j\ne i$: $u$ lies in the
    box of the allocations. -/)]
lemma antidiag_update_fst_mem {D : ℕ} (i : Fin D) (α : Fin D → ℕ)
    (x : (Fin D →₀ ℕ) × (Fin D →₀ ℕ))
    (h : x.1 + x.2 = Finsupp.equivFunOnFinite.symm (Function.update α i 0)) :
    (⇑x.1 : Fin D → ℕ) ∈ Fintype.piFinset fun j =>
      if j = i then ({0} : Finset ℕ) else Finset.range (α j + 1) := by
  rw [Fintype.mem_piFinset]
  intro j
  have hj := antidiag_update_apply i α x h j
  by_cases hji : j = i
  · rw [ite_eq_left hji] at hj ⊢
    exact Finset.mem_singleton.mpr (Nat.eq_zero_of_add_eq_zero_right hj)
  · rw [ite_eq_right hji] at hj ⊢
    exact Finset.mem_range.mpr (by omega)

@[blueprint "aux:global-split-antidiag-snd"
  (statement := /-- If two exponents $u,v$ have sum $\alpha'$ ($\alpha$ with the $i$-th
    coordinate set to $0$), then $v$ is the rest of the allocation $u$: $v_i=0$ and
    $v_j=\alpha_j-u_j$ for $j\ne i$. -/)]
lemma antidiag_update_snd_eq {D : ℕ} (i : Fin D) (α : Fin D → ℕ)
    (x : (Fin D →₀ ℕ) × (Fin D →₀ ℕ))
    (h : x.1 + x.2 = Finsupp.equivFunOnFinite.symm (Function.update α i 0)) :
    (Finsupp.equivFunOnFinite.symm fun j => if j = i then 0 else α j - x.1 j) = x.2 := by
  ext j
  have hj := antidiag_update_apply i α x h j
  change (if j = i then 0 else α j - x.1 j) = x.2 j
  by_cases hji : j = i
  · rw [ite_eq_left hji] at hj ⊢
    omega
  · rw [ite_eq_right hji] at hj ⊢
    omega

@[blueprint "aux:global-split-box-add"
  (statement := /-- An allocation $b$ of the box ($b_i=0$, $b_j\le\alpha_j$ for $j\ne i$)
    and its rest ($0$ at $i$, $\alpha_j-b_j$ at $j\ne i$) have sum $\alpha'$ ($\alpha$ with
    the $i$-th coordinate set to $0$). -/)]
lemma box_add_rest_eq {D : ℕ} (i : Fin D) (α b : Fin D → ℕ)
    (hb : b ∈ Fintype.piFinset fun j =>
      if j = i then ({0} : Finset ℕ) else Finset.range (α j + 1)) :
    Finsupp.equivFunOnFinite.symm b
        + (Finsupp.equivFunOnFinite.symm fun j => if j = i then 0 else α j - b j)
      = Finsupp.equivFunOnFinite.symm (Function.update α i 0) := by
  ext j
  have hbj := Fintype.mem_piFinset.mp hb j
  change b j + (if j = i then 0 else α j - b j) = Function.update α i 0 j
  rw [Function.update_apply]
  by_cases hji : j = i
  · rw [ite_eq_left hji] at hbj ⊢
    rw [ite_eq_left hji, Finset.mem_singleton.mp hbj]
  · rw [ite_eq_right hji] at hbj ⊢
    rw [ite_eq_right hji]
    have := Finset.mem_range.mp hbj
    omega

@[blueprint "aux:global-split-mv-conv"
  (statement := /-- The convolution formula in $\mathbb Z[z_1,\dots,z_D]$ at an exponent
    $\alpha'$ whose $i$-th coordinate is $0$ ($\alpha'$ is $\alpha$ with the $i$-th coordinate
    set to $0$):
    $$[z^{\alpha'}](pq)=\sum_{b}[z^{b}]p\cdot[z^{\alpha'-b}]q,$$
    the sum over the exponents $b$ with $b_i=0$ and $b_j\le\alpha_j$ ($j\ne i$). -/)]
lemma mvCoeff_mul_update {D : ℕ} (i : Fin D) (p q : MvPolynomial (Fin D) ℤ)
    (α : Fin D → ℕ) :
    (p * q).coeff (Finsupp.equivFunOnFinite.symm (Function.update α i 0))
      = ∑ b ∈ Fintype.piFinset fun j =>
            if j = i then ({0} : Finset ℕ) else Finset.range (α j + 1),
          p.coeff (Finsupp.equivFunOnFinite.symm b)
            * q.coeff (Finsupp.equivFunOnFinite.symm fun j => if j = i then 0 else α j - b j) := by
  rw [MvPolynomial.coeff_mul]
  /-- The pairs $(u,v)$ with $u+v=\alpha'$ correspond to the allocations $b=u$ of the box. -/
  refine Finset.sum_nbij' (fun x => (⇑x.1 : Fin D → ℕ))
    (fun b => (Finsupp.equivFunOnFinite.symm b,
      Finsupp.equivFunOnFinite.symm fun j => if j = i then 0 else α j - b j)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact antidiag_update_fst_mem i α x (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
  · intro b hb
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (box_add_rest_eq i α b hb)
  · intro x hx
    exact Prod.ext (Finsupp.equivFunOnFinite_symm_coe x.1)
      (antidiag_update_snd_eq i α x (Finset.HasAntidiagonal.mem_antidiagonal.mp hx))
  · intro b _
    rfl
  · intro x hx
    have h2 := antidiag_update_snd_eq i α x (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    change p.coeff x.1 * q.coeff x.2
      = p.coeff (Finsupp.equivFunOnFinite.symm (⇑x.1 : Fin D → ℕ))
        * q.coeff (Finsupp.equivFunOnFinite.symm fun j => if j = i then 0 else α j - x.1 j)
    rw [h2, Finsupp.equivFunOnFinite_symm_coe]

@[blueprint "aux:global-split-coeff-conv"
  (statement := /-- (G2) For $F,G\in\mathbb Z[z_1,\dots,z_D][t]$ and $\beta=(k,\alpha)$, with
    $\alpha'$ the exponent $\alpha$ with the $i$-th coordinate set to $0$:
    $$[t^kz^{\alpha'}](FG)=\sum_{a=(k^0,\alpha^0)\in\mathrm{Alloc}_i(\beta)}
      [t^{k^0}z^{\alpha^0}]F\cdot[t^{k-k^0}z^{\alpha'-\alpha^0}]G .$$ -/)]
lemma tagCoeffOf_mul_update {D : ℕ} (i : Fin D) (F G : Polynomial (MvPolynomial (Fin D) ℤ))
    (β : ℕ × (Fin D → ℕ)) :
    tagCoeffOf (F * G) (β.1, Function.update β.2 i 0)
      = ∑ a ∈ allocSet i β, tagCoeffOf F a * tagCoeffOf G (allocRest i β a) := by
  /-- Step 1: the convolution in $t$. -/
  have h1 : tagCoeffOf (F * G) (β.1, Function.update β.2 i 0)
      = ∑ k0 ∈ Finset.range (β.1 + 1),
          (F.coeff k0 * G.coeff (β.1 - k0)).coeff
            (Finsupp.equivFunOnFinite.symm (Function.update β.2 i 0)) := by
    change ((F * G).coeff β.1).coeff (Finsupp.equivFunOnFinite.symm (Function.update β.2 i 0)) = _
    rw [polyCoeff_mul_eq_sum_range, MvPolynomial.coeff_sum]
  rw [h1]
  /-- Step 2: the convolution in $z$ for every $k^0$. -/
  unfold allocSet
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k0 _ => ?_
  exact mvCoeff_mul_update i (F.coeff k0) (G.coeff (β.1 - k0)) β.2

/-! ### One term of the row splitting -/

@[blueprint "aux:global-split-term"
  (statement := /-- The coefficient of one term of the row splitting. If $F,G$ do not involve
    $z_i$, $n\in\mathbb Z$ and $\beta=(k,\alpha)$, then
    $$[t^kz^\alpha]\bigl(n\,z_i^m\,F\,G\bigr)=[m=\alpha_i]\sum_{a\in\mathrm{Alloc}_i(\beta)}
      n\,[t^{k^0}z^{\alpha^0}]F\cdot[t^{k-k^0}z^{\alpha'}]G ,$$
    where $(k-k^0,\alpha')$ is the rest of the allocation $a=(k^0,\alpha^0)$. -/)]
lemma tagCoeffOf_rowSplit_term {D : ℕ} (i : Fin D) (n : ℤ) (m : ℕ)
    {F G : Polynomial (MvPolynomial (Fin D) ℤ)} (hF : ReadBounded i 0 F)
    (hG : ReadBounded i 0 G) (β : ℕ × (Fin D → ℕ)) :
    tagCoeffOf ((n : Polynomial (MvPolynomial (Fin D) ℤ))
        * Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin D) ℤ) ^ m * F * G) β
      = if m = β.2 i then
          ∑ a ∈ allocSet i β, n * tagCoeffOf F a * tagCoeffOf G (allocRest i β a)
        else 0 := by
  have hFG : ReadBounded i 0 (F * G) := readBounded_mul hF hG
  rw [mul_assoc, mul_assoc, tagCoeffOf_intCast_mul, tagCoeffOf_C_X_pow_mul i m hFG β]
  by_cases h : m = β.2 i
  · rw [ite_eq_left h, ite_eq_left h.symm, tagCoeffOf_mul_update, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

/-! ### Sums over the records -/

@[blueprint "aux:global-split-mem-recs"
  (statement := /-- A triple $(C,c,a)$ is a record of an orbit in an active direction $i$ for
    the exponent $\beta=(k,\alpha)$ iff $C$ is balanced with $|C|=\alpha_i$, $c$ is a pin of
    $C$ and $a\in\mathrm{Alloc}_i(\beta)$. -/)]
lemma mem_orbitRecs_some {D : ℕ} (i : Fin D) (β : ℕ × (Fin D → ℕ)) (r : OrbitRec D) :
    r ∈ orbitRecs (some i) β
      ↔ r.1 ∈ (balancedSets i).filter (fun C => C.card = β.2 i)
        ∧ r.2 ∈ pinSet r.1 ×ˢ allocSet i β := by
  simp only [orbitRecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  tauto

@[blueprint "aux:global-split-sum-recs"
  (statement := /-- A sum over the records of an orbit in an active direction $i$ is an
    iterated sum:
    $$\sum_{(C,c,a)}f(C,c,a)=\sum_{C\text{ balanced}}\ \sum_{c\in\{0,1\}^C}[|C|=\alpha_i]
      \sum_{a\in\mathrm{Alloc}_i(\beta)}f(C,c,a).$$ -/)]
lemma sum_orbitRecs_some {D : ℕ} (i : Fin D) (β : ℕ × (Fin D → ℕ)) (f : OrbitRec D → ℤ) :
    ∑ r ∈ orbitRecs (some i) β, f r
      = ∑ C ∈ balancedSets i, ∑ c ∈ pinSet C,
          if C.card = β.2 i then ∑ a ∈ allocSet i β, f (C, c, a) else 0 := by
  rw [Finset.sum_finset_product (orbitRecs (some i) β)
      ((balancedSets i).filter fun C => C.card = β.2 i) (fun C => pinSet C ×ˢ allocSet i β)
      (mem_orbitRecs_some i β),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases h : C.card = β.2 i
  · simp only [ite_eq_left h]
    rw [Finset.sum_product]
  · simp only [ite_eq_right h, Finset.sum_const_zero]

@[blueprint "aux:global-coeff-split"
  (statement := /-- \textbf{Row splitting of one tagged coefficient.} Let $\pi$ be adapted
    permutations of one cube $\{0,1\}^D$. For all labels $x,y$, every exponent
    $\beta=(k,\alpha)$ and every direction (active with local index $i$, or not active),
    $$[t^kz^\alpha]\det M(t,z)=\sum_{(C,c,a)}\operatorname{sgn}\pi_i(C)\;
      [t^{k^0}z^{\alpha^0}]F_0^{C,c}\;[t^{k-k^0}z^{\alpha'}]F_1^{C,c},$$
    the sum over the records: balanced sets $C$ with $|C|=\alpha_i$, pins $c\in\{0,1\}^C$ and
    allocations $a=(k^0,\alpha^0)$; $\alpha'$ is $\alpha-\alpha^0$ with the $i$-th coordinate
    set to $0$. (If the direction is not active there is one record and the identity is
    trivial.) It follows from the row splitting of the determinant by extracting the
    coefficient of $t^kz^\alpha$ from $z_i^{|C|}F_0F_1$, in which $F_0,F_1$ do not involve
    $z_i$. (Tested: T3.1.) -/)]
theorem tagCoeff_eq_sum_orbitRecs (D : ℕ) (o : Option (Fin D)) (x y : Pos D → Bool)
    (β : ℕ × (Fin D → ℕ)) (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (hπ : ∀ i, ∀ C ∈ balancedSets i, RowAdapted i C (π i C)) :
    tagCoeff D x y β
      = ∑ r ∈ orbitRecs o β,
          orbitRecSign o π r * sideCoeff D o false x y β r π * sideCoeff D o true x y β r π := by
  cases o with
  | none =>
    /-- The direction is not active: one record, with sign $1$ and scalars
    $[t^kz^\alpha]\det M$ and $1$. -/
    simp [orbitRecs, orbitRecSign, sideCoeff]
  | some i =>
    /-- Step 1: the sum over the records is an iterated sum over the crossing sets, the pins
    and the allocations. -/
    rw [sum_orbitRecs_some]
    /-- Step 2: the row splitting of the determinant, coefficient by coefficient. -/
    change tagCoeffOf (taggedPencil D x y).det β = _
    rw [det_taggedPencil_rowSplit D i x y (π i) (hπ i), tagCoeffOf_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [tagCoeffOf_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    /-- Step 3: the coefficient of one term $\operatorname{sgn}\pi_i(C)\,z_i^{|C|}F_0F_1$;
    the factors $F_0,F_1$ do not involve $z_i$. -/
    rw [tagCoeffOf_rowSplit_term i _ C.card (readBounded_blockFactor D i false x y C c (π i C))
      (readBounded_blockFactor D i true x y C c (π i C)) β]
    rfl

/-! ### Parity of the reads -/

@[blueprint "aux:global-split-balanced-even"
  (statement := /-- A balanced set of crossing rows has an even number of elements:
    $|C|=|C\cap R_0|+|C\cap R_1|=2|C\cap R_0|$. -/)]
lemma even_card_of_mem_balancedSets {D : ℕ} {i : Fin D} {C : Finset (Pos D)}
    (hC : C ∈ balancedSets i) : Even C.card := by
  have h := (Finset.mem_filter.mp hC).2
  have h2 := Finset.card_filter_add_card_filter_not (s := C) (fun p => side i p = false)
  have h3 : (C.filter fun p => ¬side i p = false) = C.filter fun p => side i p = true :=
    Finset.filter_congr fun p _ => by simp
  rw [h3, ← h] at h2
  exact ⟨_, h2.symm⟩

@[blueprint "aux:global-split-recs-odd"
  (statement := /-- If $\alpha_i$ is odd there is no record in the direction $i$ for the
    exponent $(k,\alpha)$: a balanced set does not have $\alpha_i$ elements. -/)]
lemma orbitRecs_some_eq_empty_of_odd {D : ℕ} (i : Fin D) (β : ℕ × (Fin D → ℕ))
    (h : Odd (β.2 i)) : orbitRecs (some i) β = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun r hr => ?_
  obtain ⟨h1, -⟩ := (mem_orbitRecs_some i β r).mp hr
  obtain ⟨hb, hc⟩ := Finset.mem_filter.mp h1
  have he := even_card_of_mem_balancedSets hb
  rw [hc] at he
  exact (Nat.not_even_iff_odd.mpr h) he

@[blueprint "aux:global-coeff-odd"
  (statement := /-- Parity of the reads. A balanced set of crossing rows has an even number
    of elements, so there is no record when $\alpha_i$ is odd: every monomial
    $t^kz^\alpha$ of the tagged determinant has all its exponents $\alpha_i$ even.
    (Tested: T3.1.) -/)]
theorem tagCoeff_eq_zero_of_odd (D : ℕ) (x y : Pos D → Bool) (β : ℕ × (Fin D → ℕ)) (i : Fin D)
    (h : Odd (β.2 i)) : orbitRecs (some i) β = ∅ ∧ tagCoeff D x y β = 0 := by
  have h0 := orbitRecs_some_eq_empty_of_odd i β h
  refine ⟨h0, ?_⟩
  /-- The coefficient is a sum over the records in the direction $i$, and there is none. -/
  obtain ⟨π, hπ⟩ := exists_isAdaptedFamily
  rw [tagCoeff_eq_sum_orbitRecs D (some i) x y β (π D) (fun j C hC => hπ D j C hC), h0,
    Finset.sum_empty]

@[blueprint "aux:global-side-local"
  (statement := /-- \textbf{Locality of the side coefficients.} If $\pi_i(C)$ is adapted to
    $C$, the scalar of the side $g$ of the direction $i$ only depends on the labels $x_p,y_p$
    of the positions with $p_i=g$. (Tested: T3.2.) -/)]
theorem sideCoeff_congr (D : ℕ) (i : Fin D) (g : Bool) {x x' y y' : Pos D → Bool}
    (β : ℕ × (Fin D → ℕ)) (r : OrbitRec D) (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (hπ : RowAdapted i r.1 (π i r.1)) (hx : ∀ p, side i p = g → x p = x' p)
    (hy : ∀ p, side i p = g → y p = y' p) :
    sideCoeff D (some i) g x y β r π = sideCoeff D (some i) g x' y' β r π := by
  /-- The side coefficient is a coefficient of the block factor $F_g^{C,c}$, which is local
  (`lem:rowsplit-local`). -/
  change tagCoeffOf (blockFactor D i g x y r.1 r.2.1 (π i r.1)) _
    = tagCoeffOf (blockFactor D i g x' y' r.1 r.2.1 (π i r.1)) _
  rw [blockFactor_congr D i g r.1 r.2.1 (π i r.1) hπ hx hy]

@[blueprint "aux:global-card-orbit-recs-none"
  (statement := /-- If the direction is not active in an orbit, the orbit has exactly one
    (trivial) record. (Tested: T4.2.) -/)]
theorem card_orbitRecs_none {D : ℕ} (β : ℕ × (Fin D → ℕ)) :
    (orbitRecs (none : Option (Fin D)) β).card = 1 := by
  simp [orbitRecs]

/-! ### Counting the records -/

@[blueprint "aux:global-split-card-recs-eq"
  (statement := /-- The number of the records of one orbit in an active direction $i$ for
    $\beta=(k,\alpha)$ is
    $$\#\{C\text{ balanced}:\ |C|=\alpha_i\}\cdot 2^{\alpha_i}\cdot
      |\mathrm{Alloc}_i(\beta)| .$$ -/)]
lemma card_orbitRecs_some_eq {D : ℕ} (i : Fin D) (β : ℕ × (Fin D → ℕ)) :
    (orbitRecs (some i) β).card
      = ((balancedSets i).filter fun C => C.card = β.2 i).card
          * (2 ^ β.2 i * (allocSet i β).card) := by
  have h : ∀ C ∈ (balancedSets i).filter (fun C => C.card = β.2 i),
      ∑ _b ∈ pinSet C ×ˢ allocSet i β, 1 = 2 ^ β.2 i * (allocSet i β).card := by
    intro C hC
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, card_pinSet,
      (Finset.mem_filter.mp hC).2]
  rw [Finset.card_eq_sum_ones,
    Finset.sum_finset_product (orbitRecs (some i) β)
      ((balancedSets i).filter fun C => C.card = β.2 i) (fun C => pinSet C ×ˢ allocSet i β)
      (mem_orbitRecs_some i β),
    Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

@[blueprint "aux:global-split-card-balanced"
  (statement := /-- There are at most $\binom{2^D}{m}$ balanced sets with $m$ elements
    (they are subsets with $m$ elements of the $2^D$ positions). -/)]
lemma card_filter_balancedSets_le {D : ℕ} (i : Fin D) (m : ℕ) :
    ((balancedSets i).filter fun C => C.card = m).card ≤ (2 ^ D).choose m := by
  have hsub : ((balancedSets i).filter fun C => C.card = m)
      ⊆ Finset.powersetCard m (Finset.univ : Finset (Pos D)) := by
    intro C hC
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ C, (Finset.mem_filter.mp hC).2⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

@[blueprint "aux:global-split-card-alloc"
  (statement := /-- For $\beta=(k,\alpha)\in\Lambda(D,W)$ there are at most
    $(W+1)(2^D+1)^D$ allocations in every direction: $k^0\le k\le W$ and
    $\alpha^0_j\le\alpha_j\le2^D$. -/)]
lemma card_allocSet_le {D : ℕ} (i : Fin D) (W : ℕ) (β : ℕ × (Fin D → ℕ))
    (hβ : β ∈ tagIndex D W) : (allocSet i β).card ≤ (W + 1) * (2 ^ D + 1) ^ D := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hβ).1
  have hk : β.1 + 1 ≤ W + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp h1)
  have hα : ∀ j, β.2 j + 1 ≤ 2 ^ D + 1 := fun j =>
    Nat.succ_le_of_lt (Finset.mem_range.mp (Fintype.mem_piFinset.mp h2 j))
  unfold allocSet
  rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
  refine Nat.mul_le_mul hk ?_
  calc ∏ j : Fin D, (if j = i then ({0} : Finset ℕ) else Finset.range (β.2 j + 1)).card
      ≤ ∏ _j : Fin D, (2 ^ D + 1) := by
        refine Finset.prod_le_prod fun j _ => ?_
        by_cases hji : j = i
        · rw [ite_eq_left hji, Finset.card_singleton]
          exact Nat.le_add_left 1 _
        · rw [ite_eq_right hji, Finset.card_range]
          exact hα j
    _ = (2 ^ D + 1) ^ D := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

@[blueprint "aux:global-card-orbit-recs"
  (statement := /-- The number of the records of one orbit in an active direction with local
    index $i$: for $\beta=(k,\alpha)\in\Lambda(D,W)$ there are at most
    $$\binom{2^D}{\alpha_i}\,2^{\alpha_i}\,(W+1)(2^D+1)^D$$
    records (crossing sets, pins, allocations). (Tested: T4.2.) -/)]
theorem card_orbitRecs_some_le {D : ℕ} (i : Fin D) (W : ℕ) (β : ℕ × (Fin D → ℕ))
    (hβ : β ∈ tagIndex D W) :
    (orbitRecs (some i) β).card
      ≤ (2 ^ D).choose (β.2 i) * 2 ^ β.2 i * ((W + 1) * (2 ^ D + 1) ^ D) := by
  rw [card_orbitRecs_some_eq, ← mul_assoc]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (card_filter_balancedSets_le i (β.2 i)) le_rfl)
    (card_allocSet_le i W β hβ)

end Kernel

end TC0SubExp
