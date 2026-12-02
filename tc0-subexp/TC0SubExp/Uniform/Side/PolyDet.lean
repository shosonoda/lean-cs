import Architect
import Mathlib.Data.FinEnum
import TC0SubExp.Kernel.GlobalDefs
import TC0SubExp.Kernel.RowSplit

/-!
# Tagged determinants by the Leibniz expansion

Computable twins of the coefficients of the tagged determinant of one orbit
(`Kernel.tagCoeff`), with their equalities with the library's definitions for all arguments.

The library's tagged pencil has entries in `ℤ[z_1, …, z_D][t]`, a noncomputable ring. Every
entry is a monomial in the tags times a polynomial in `t` (`Kernel.taggedPencil_apply_eq`):
`M_{p,p'} = [x_p = y_{p'}] z^{p △ p'} e_{|p △ p'|}(t)`. A term of the Leibniz expansion is
therefore `sgn σ · [x ∘ σ = y] · z^{α(σ)} · ∏_p e_{|σ p △ p|}(t)`, where the exponent `α(σ)`
counts, for every direction `s`, the positions `p` with `s ∈ σ p △ p`. The coefficient of
`t^k z^α` of the determinant is the sum over the permutations with `α(σ) = α` of the
`k`-th coefficient of the product of the entry polynomials, which is computed on integer
lists truncated at degree `k`.

* Polynomials in `t`: lists of integer coefficients (`coeffL`); `mulTrunc k` is the product
  truncated at degree `k`, `prodTrunc k` the product of a list of polynomials.
* Enumerations: `IsEnum l` (no repetition, complete); `posEnum D` (from `FinEnum`) for the
  positions, `sideEnum s g` for the positions of a block; permutations: Mathlib's computable
  list `permsOfList l`, or `permsSign l` with the signs carried along the recursion.
* The generic expansion: `leibnizCoeff` for any matrix whose entries are
  `[ok i j] z^{T i j} e_{m i j}(t)`, with `leibnizCoeff_eq` (the coefficient of the
  determinant) and `leibnizCoeffS_eq` (the variant with carried signs).
* `tagCoeffC_eq : tagCoeffC D x y β = Kernel.tagCoeff D x y β`;
  `blockDetCoeffC_eq`, `blockFactorCoeffC_eq` (coefficients of `det N_g` and of
  `Kernel.blockFactor`, for every permutation `π`, adapted or not), `sideCoeffC_eq`,
  `Atlas.blockTermC_eq`, `Atlas.blockWeightC_eq`. All for all arguments.
-/

namespace TC0SubExp.Uniform.Side

open Kernel Finset

/-! ## Polynomials in `t` as coefficient lists -/

@[blueprint "uni:side-sum-range-eq-list"
  (statement := /-- A sum over $\{0,\dots,m-1\}$ is the sum of the list of its terms in
    increasing order. -/)]
theorem sum_range_eq_list {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ i ∈ range m, g i = ((List.range m).map g).sum := rfl

@[blueprint "uni:side-coeff-l"
  (statement := /-- The $n$-th coefficient of a polynomial in $t$ given by the list
    $(a_0,\dots,a_{m-1})$ of its coefficients: $a_n$ for $n<m$ and $0$ beyond. -/)]
def coeffL (a : List ℤ) (n : ℕ) : ℤ := a.getD n 0

@[blueprint "uni:side-mul-trunc"
  (statement := /-- The product of two polynomials given by coefficient lists, truncated at
    degree $k$: the list $\bigl(\sum_{i=0}^{n}a_ib_{n-i}\bigr)_{n=0}^{k}$. -/)]
def mulTrunc (k : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range (k + 1)).map fun n =>
    ((List.range (n + 1)).map fun i => coeffL a i * coeffL b (n - i)).sum

@[blueprint "uni:side-prod-trunc"
  (statement := /-- The product of a list of polynomials given by coefficient lists, truncated
    at degree $k$ (the empty product is the list $(1)$). -/)]
def prodTrunc (k : ℕ) (l : List (List ℤ)) : List ℤ := l.foldr (mulTrunc k) [1]

@[blueprint "uni:side-coeff-l-mul-trunc"
  (statement := /-- If the lists $a,b$ agree with the polynomials $P,Q\in\mathbb Z[t]$ up to
    degree $k$, then $\mathrm{mulTrunc}_k(a,b)$ agrees with $PQ$ up to degree $k$. -/)]
theorem coeffL_mulTrunc (k : ℕ) (a b : List ℤ) (P Q : Polynomial ℤ)
    (ha : ∀ n ≤ k, coeffL a n = P.coeff n) (hb : ∀ n ≤ k, coeffL b n = Q.coeff n) :
    ∀ n ≤ k, coeffL (mulTrunc k a b) n = (P * Q).coeff n := by
  intro n hn
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_eq_list]
  have hl : n < ((List.range (k + 1)).map fun n =>
      ((List.range (n + 1)).map fun i => coeffL a i * coeffL b (n - i)).sum).length := by
    simp; omega
  rw [mulTrunc, coeffL, List.getD_eq_getElem _ _ hl, List.getElem_map, List.getElem_range]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [ha i (by omega), hb (n - i) (by omega)]

@[blueprint "uni:side-coeff-l-prod-trunc"
  (statement := /-- If for every $i$ the list $a_i$ agrees with the polynomial
    $P_i\in\mathbb Z[t]$ up to degree $k$, then for every list $(i_1,\dots,i_m)$ the truncated
    product $\mathrm{prodTrunc}_k(a_{i_1},\dots,a_{i_m})$ agrees with $P_{i_1}\cdots P_{i_m}$
    up to degree $k$. -/)]
theorem coeffL_prodTrunc {ι : Type*} (k : ℕ) (a : ι → List ℤ) (P : ι → Polynomial ℤ)
    (h : ∀ i, ∀ n ≤ k, coeffL (a i) n = (P i).coeff n) (l : List ι) :
    ∀ n ≤ k, coeffL (prodTrunc k (l.map a)) n = (l.map P).prod.coeff n := by
  induction l with
  | nil =>
    intro n _
    rcases n with _ | n <;> simp [prodTrunc, coeffL, Polynomial.coeff_one]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact coeffL_mulTrunc k _ _ _ _ (h i) ih

@[blueprint "uni:side-entry-list"
  (statement := /-- The coefficient list of the entry polynomial $e_m(t)$:
    $(g_0(m),\dots,g_D(m))$. -/)]
def entryList (D m : ℕ) : List ℤ := (List.range (D + 1)).map fun j => layerCoeff D j m

@[blueprint "uni:side-coeff-l-entry-list"
  (statement := /-- The list $\mathrm{entryList}(D,m)$ represents the entry polynomial
    $e_m(t)$: its $n$-th coefficient is $[t^n]\,e_m(t)$ for every $n$. -/)]
theorem coeffL_entryList (D m n : ℕ) : coeffL (entryList D m) n = (entryPoly D m).coeff n := by
  rw [entryPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, coeffL, entryList]
  by_cases hn : n < D + 1
  · rw [ite_eq_left (Finset.mem_range.2 hn), List.getD_eq_getElem _ _ (by simpa using hn)]
    simp
  · rw [ite_eq_right (by simpa using hn), List.getD_eq_default _ _ (by simpa using hn)]

/-! ## Enumerations as lists -/

section Enum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[blueprint "uni:side-is-enum"
  (statement := /-- A list $l$ enumerates a finite type $\iota$ if it has no repetition and
    contains every element of $\iota$. -/)]
def IsEnum (l : List ι) : Prop := l.Nodup ∧ ∀ i, i ∈ l

@[blueprint "uni:side-is-enum-to-finset"
  (statement := /-- The set of the elements of an enumeration is the whole type. -/)]
theorem IsEnum.toFinset_eq {l : List ι} (hl : IsEnum l) : l.toFinset = univ := by
  ext i
  simp [hl.2 i]

omit [DecidableEq ι] in
@[blueprint "uni:side-is-enum-sum"
  (statement := /-- A sum over a finite type is the sum over an enumeration. -/)]
theorem IsEnum.sum_eq {M : Type*} [AddCommMonoid M] {l : List ι} (hl : IsEnum l) (f : ι → M) :
    ∑ i, f i = (l.map f).sum := by
  classical
  rw [← hl.toFinset_eq, List.sum_toFinset _ hl.1]

omit [DecidableEq ι] in
@[blueprint "uni:side-is-enum-prod"
  (statement := /-- A product over a finite type is the product over an enumeration. -/)]
theorem IsEnum.prod_eq {M : Type*} [CommMonoid M] {l : List ι} (hl : IsEnum l) (f : ι → M) :
    ∏ i, f i = (l.map f).prod := by
  classical
  rw [← hl.toFinset_eq, List.prod_toFinset _ hl.1]

@[blueprint "uni:side-is-enum-sum-perm"
  (statement := /-- A sum over all permutations of a finite type $\iota$ is the sum over the
    list $\mathrm{permsOfList}(l)$ of an enumeration $l$ of $\iota$ (Mathlib's computable list
    of the permutations supported in a list, without repetition). -/)]
theorem IsEnum.sum_perm_eq {M : Type*} [AddCommMonoid M] {l : List ι} (hl : IsEnum l)
    (f : Equiv.Perm ι → M) : ∑ σ, f σ = ((permsOfList l).map f).sum := by
  rw [← List.sum_toFinset _ (nodup_permsOfList hl.1)]
  congr 1
  ext σ
  simp [mem_permsOfList_iff, hl.2]

end Enum

@[blueprint "uni:side-pos-enum"
  (statement := /-- The list of all positions $p\subseteq[D]$ of the cube, without
    repetition, in the order of the enumeration of $\mathrm{Finset}(\mathrm{Fin}\,D)$. -/)]
def posEnum (D : ℕ) : List (Pos D) := FinEnum.toList (Pos D)

@[blueprint "uni:side-pos-enum-spec"
  (statement := /-- The list of positions enumerates the positions. -/)]
theorem isEnum_posEnum (D : ℕ) : IsEnum (posEnum D) :=
  ⟨FinEnum.nodup_toList, FinEnum.mem_toList⟩

/-! ## The Leibniz expansion of a pencil with monomial entries

A matrix over `ℤ[z_1, …, z_D][t]` whose entry `(i, j)` is either `0` or
`z^{T_{ij}} e_{m_{ij}}(t)` (`ok i j` decides which). The tagged pencil and the block matrices
of the row splitting are of this form. -/

section Leibniz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[blueprint "uni:side-tag-exp"
  (statement := /-- The tag exponent of a permutation $\sigma$ for the tag sets $T_{ij}$:
    for every direction $s$, the number of indices $i$ with $s\in T_{\sigma(i),i}$. The term
    of $\sigma$ in the Leibniz expansion is a multiple of $z^{\alpha(\sigma)}$. -/)]
def tagExp {D : ℕ} (l : List ι) (T : ι → ι → Finset (Fin D)) (σ : Equiv.Perm ι) :
    Fin D → ℕ := fun s =>
  (l.map fun i => if s ∈ T (σ i) i then 1 else 0).sum

@[blueprint "uni:side-leibniz-term"
  (statement := /-- The contribution of a permutation $\sigma$ to the coefficient of
    $t^kz^\alpha$ of the determinant of the matrix with entries
    $[\mathrm{ok}_{ij}]\,z^{T_{ij}}e_{m_{ij}}(t)$:
    $$\operatorname{sgn}\sigma\cdot\Bigl[\textstyle\bigwedge_i\mathrm{ok}_{\sigma(i),i}\Bigr]
      \cdot[\alpha(\sigma)=\alpha]\cdot[t^k]\prod_i e_{m_{\sigma(i),i}}(t),$$
    the coefficient computed on coefficient lists truncated at degree $k$. -/)]
def leibnizTerm (D : ℕ) (l : List ι) (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D))
    (m : ι → ι → ℕ) (k : ℕ) (α : Fin D → ℕ) (σ : Equiv.Perm ι) : ℤ :=
  if (l.all fun i => ok (σ i) i) = true ∧ tagExp l T σ = α then
    (Equiv.Perm.sign σ : ℤ) * coeffL (prodTrunc k (l.map fun i => entryList D (m (σ i) i))) k
  else 0

@[blueprint "uni:side-leibniz-coeff"
  (statement := /-- The coefficient of $t^kz^\alpha$ of the determinant of the matrix with
    entries $[\mathrm{ok}_{ij}]\,z^{T_{ij}}e_{m_{ij}}(t)$, computed by the Leibniz expansion:
    the sum of the contributions of the permutations in the list
    $\mathrm{permsOfList}(l)$. -/)]
def leibnizCoeff (D : ℕ) (l : List ι) (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D))
    (m : ι → ι → ℕ) (k : ℕ) (α : Fin D → ℕ) : ℤ :=
  ((permsOfList l).map (leibnizTerm D l ok T m k α)).sum

@[blueprint "uni:side-tag-mon-eq"
  (statement := /-- The tag of a set $S$ is the monomial with exponent the indicator of
    $S$: $z^S=z^{\sum_{s\in S}\mathbf 1_s}$. -/)]
theorem tagMon_eq_monomial {D : ℕ} (S : Pos D) :
    tagMon S = MvPolynomial.monomial (∑ s ∈ S, Finsupp.single s 1) 1 := by
  rw [MvPolynomial.monomial_sum_one, tagMon]
  rfl

omit [DecidableEq ι] in
@[blueprint "uni:side-prod-monomial-entries"
  (statement := /-- The product of the entries along a permutation $\sigma$ of a matrix with
    entries $[\mathrm{ok}_{ij}]\,z^{T_{ij}}e_{m_{ij}}(t)$:
    $\prod_iN_{\sigma(i),i}=[\bigwedge_i\mathrm{ok}_{\sigma(i),i}]\;z^{e(\sigma)}
      \prod_ie_{m_{\sigma(i),i}}(t)$ with $e(\sigma)=\sum_i\mathbf 1_{T_{\sigma(i),i}}$. -/)]
theorem prod_monomial_entries {D : ℕ} (N : Matrix ι ι (Polynomial (MvPolynomial (Fin D) ℤ)))
    (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D)) (m : ι → ι → ℕ)
    (hN : ∀ i j, N i j = if ok i j = true then
      Polynomial.C (tagMon (T i j)) * (entryPoly D (m i j)).map MvPolynomial.C else 0)
    (σ : Equiv.Perm ι) :
    ∏ i, N (σ i) i =
      if ∀ i, ok (σ i) i = true then
        Polynomial.C (MvPolynomial.monomial (∑ i, ∑ s ∈ T (σ i) i, Finsupp.single s 1) 1) *
          (∏ i, entryPoly D (m (σ i) i)).map MvPolynomial.C
      else 0 := by
  split_ifs with h
  · simp_rw [hN, ite_eq_left (h _)]
    rw [Finset.prod_mul_distrib, ← map_prod, Polynomial.map_prod, MvPolynomial.monomial_sum_one]
    simp_rw [← tagMon_eq_monomial]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hN, ite_eq_right hi])

@[blueprint "uni:side-coeff-monomial-term"
  (statement := /-- The coefficient of $t^kz^a$ of $\varepsilon\cdot z^m P(t)$, for
    $\varepsilon\in\mathbb Z$ and $P\in\mathbb Z[t]$, is $\varepsilon\,[m=a]\,[t^k]P$. -/)]
theorem coeff_intCast_mul_monomial {D : ℕ} (k : ℕ) (ε : ℤ) (m a : Fin D →₀ ℕ)
    (P : Polynomial ℤ) :
    (((ε : Polynomial (MvPolynomial (Fin D) ℤ)) * (Polynomial.C (MvPolynomial.monomial m 1) *
      P.map MvPolynomial.C)).coeff k).coeff a = ε * if m = a then P.coeff k else 0 := by
  have hε : (ε : MvPolynomial (Fin D) ℤ) = MvPolynomial.C ε := by simp
  rw [← Polynomial.C_eq_intCast, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_map, hε, MvPolynomial.C_mul_monomial, mul_comm,
    MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp [mul_comm]

omit [DecidableEq ι] in
@[blueprint "uni:side-tag-exp-iff"
  (statement := /-- The tag exponent $\alpha(\sigma)$ is the exponent
    $e(\sigma)=\sum_i\mathbf 1_{T_{\sigma(i),i}}$ of the monomial of the term of $\sigma$:
    $\alpha(\sigma)=\alpha$ iff $e(\sigma)=\alpha$. -/)]
theorem tagExp_eq_iff {D : ℕ} {l : List ι} (hl : IsEnum l) (T : ι → ι → Finset (Fin D))
    (σ : Equiv.Perm ι) (α : Fin D → ℕ) :
    tagExp l T σ = α ↔
      (∑ i, ∑ s ∈ T (σ i) i, Finsupp.single s 1) = Finsupp.equivFunOnFinite.symm α := by
  rw [Equiv.eq_symm_apply]
  have : Finsupp.equivFunOnFinite (∑ i, ∑ s ∈ T (σ i) i, Finsupp.single s 1) =
      tagExp l T σ := by
    funext s
    simp only [Finsupp.equivFunOnFinite_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq', tagExp]
    rw [hl.sum_eq]
  rw [this]

@[blueprint "uni:side-leibniz-coeff-eq"
  (statement := /-- \textbf{The Leibniz evaluation is exact}: for a matrix $N$ indexed by a
    finite type with an enumeration $l$, whose entries are
    $N_{ij}=[\mathrm{ok}_{ij}]\,z^{T_{ij}}e_{m_{ij}}(t)$, and for all $k,\alpha$:
    $\mathrm{leibnizCoeff}=[t^kz^\alpha]\det N$. -/)]
theorem leibnizCoeff_eq {D : ℕ} {l : List ι} (hl : IsEnum l)
    (N : Matrix ι ι (Polynomial (MvPolynomial (Fin D) ℤ)))
    (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D)) (m : ι → ι → ℕ)
    (hN : ∀ i j, N i j = if ok i j = true then
      Polynomial.C (tagMon (T i j)) * (entryPoly D (m i j)).map MvPolynomial.C else 0)
    (k : ℕ) (α : Fin D → ℕ) :
    leibnizCoeff D l ok T m k α =
      (N.det.coeff k).coeff (Finsupp.equivFunOnFinite.symm α) := by
  rw [leibnizCoeff, Matrix.det_apply', ← hl.sum_perm_eq, Polynomial.finsetSum_coeff,
    MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hall : (l.all fun i => ok (σ i) i) = true ↔ ∀ i, ok (σ i) i = true := by
    simp [List.all_eq_true, hl.2]
  rw [prod_monomial_entries N ok T m hN, leibnizTerm]
  by_cases h : ∀ i, ok (σ i) i = true
  · rw [ite_eq_left h, coeff_intCast_mul_monomial]
    have hc : ((l.all fun i => ok (σ i) i) = true ∧ tagExp l T σ = α) ↔
        (∑ i, ∑ s ∈ T (σ i) i, Finsupp.single s 1) = Finsupp.equivFunOnFinite.symm α := by
      rw [hall, tagExp_eq_iff hl]
      exact and_iff_right h
    split_ifs with h1 h2 h2
    · rw [hl.prod_eq]
      congr 1
      exact coeffL_prodTrunc k _ _ (fun i n _ => coeffL_entryList D _ n) _ k le_rfl
    · exact absurd (hc.1 h1) h2
    · exact absurd (hc.2 h2) h1
    · simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hall.1 h'.1)]
    simp

end Leibniz

/-! ## Signs carried along the list of permutations -/

section Signs

variable {ι : Type*} [DecidableEq ι]

@[blueprint "uni:side-perms-sign"
  (statement := /-- The list $\mathrm{permsOfList}(l)$ with the sign of every permutation
    carried along the recursion: $[(1,1)]$ for the empty list, and for $a::l$ the pairs of
    $l$ followed by $(\tau_{ab}\,f,\,-\varepsilon)$ for every $b\in l$ and every pair
    $(f,\varepsilon)$ of $l$. No sign is recomputed. -/)]
def permsSign : List ι → List (Equiv.Perm ι × ℤ)
  | [] => [(1, 1)]
  | a :: l => permsSign l ++ l.flatMap fun b =>
      (permsSign l).map fun fe => (Equiv.swap a b * fe.1, -fe.2)

@[blueprint "uni:side-perms-sign-fst"
  (statement := /-- The permutations of $\mathrm{permsSign}(l)$ are those of
    $\mathrm{permsOfList}(l)$, in the same order. -/)]
theorem map_fst_permsSign (l : List ι) : (permsSign l).map Prod.fst = permsOfList l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [permsSign, permsOfList, List.map_append, List.map_flatMap, List.map_map, ih]
    congr 1
    refine List.flatMap_congr fun b _ => ?_
    rw [← ih, List.map_map]
    rfl

@[blueprint "uni:side-perms-sign-snd"
  (statement := /-- For a list $l$ without repetition, the integer carried with every
    permutation of $\mathrm{permsSign}(l)$ is its sign. -/)]
theorem snd_eq_sign_of_mem_permsSign [Fintype ι] {l : List ι} (hl : l.Nodup) :
    ∀ fe ∈ permsSign l, fe.2 = (Equiv.Perm.sign fe.1 : ℤ) := by
  induction l with
  | nil => simp [permsSign]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    intro fe hfe
    simp only [permsSign, List.mem_append, List.mem_flatMap, List.mem_map] at hfe
    rcases hfe with hfe | ⟨b, hb, fe', hfe', rfl⟩
    · exact ih hl.2 fe hfe
    · have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
      simp [Equiv.Perm.sign_swap hab, ih hl.2 fe' hfe']

@[blueprint "uni:side-sum-perms-sign"
  (statement := /-- A sum over $\mathrm{permsOfList}(l)$ of terms $\operatorname{sgn}\sigma
    \cdot h(\sigma)$ can be taken over $\mathrm{permsSign}(l)$ with the carried signs. -/)]
theorem sum_permsSign [Fintype ι] {l : List ι} (hl : l.Nodup) (h : Equiv.Perm ι → ℤ) :
    ((permsSign l).map fun fe => fe.2 * h fe.1).sum =
      ((permsOfList l).map fun σ => (Equiv.Perm.sign σ : ℤ) * h σ).sum := by
  rw [← map_fst_permsSign, List.map_map]
  congr 1
  refine List.map_congr_left fun fe hfe => ?_
  simp [snd_eq_sign_of_mem_permsSign hl fe hfe]

end Signs

@[blueprint "uni:side-leibniz-coeff-s"
  (statement := /-- The Leibniz evaluation with the signs carried along the list of
    permutations ($\mathrm{permsSign}$ in place of $\mathrm{permsOfList}$ and of the sign
    function). -/)]
def leibnizCoeffS {ι : Type*} [DecidableEq ι] (D : ℕ) (l : List ι) (ok : ι → ι → Bool)
    (T : ι → ι → Finset (Fin D)) (m : ι → ι → ℕ) (k : ℕ) (α : Fin D → ℕ) : ℤ :=
  ((permsSign l).map fun fe =>
    fe.2 * if (l.all fun i => ok (fe.1 i) i) = true ∧ tagExp l T fe.1 = α then
      coeffL (prodTrunc k (l.map fun i => entryList D (m (fe.1 i) i))) k else 0).sum

@[blueprint "uni:side-leibniz-coeff-s-eq"
  (statement := /-- For a list without repetition, the evaluation with carried signs equals
    the Leibniz evaluation. -/)]
theorem leibnizCoeffS_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℕ) {l : List ι}
    (hl : l.Nodup) (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D)) (m : ι → ι → ℕ) (k : ℕ)
    (α : Fin D → ℕ) : leibnizCoeffS D l ok T m k α = leibnizCoeff D l ok T m k α := by
  have h : leibnizTerm D l ok T m k α = fun σ => (Equiv.Perm.sign σ : ℤ) *
      if (l.all fun i => ok (σ i) i) = true ∧ tagExp l T σ = α then
        coeffL (prodTrunc k (l.map fun i => entryList D (m (σ i) i))) k else 0 := by
    funext σ
    rw [leibnizTerm]
    split_ifs <;> simp
  rw [leibnizCoeffS, leibnizCoeff, h]
  exact sum_permsSign hl fun σ =>
    if (l.all fun i => ok (σ i) i) = true ∧ tagExp l T σ = α then
      coeffL (prodTrunc k (l.map fun i => entryList D (m (σ i) i))) k else 0

/-! ## The tagged coefficients -/

@[blueprint "uni:side-tag-coeff-c"
  (statement := /-- The tagged coefficient of index $\beta=(k,\alpha)$ computed by the Leibniz
    expansion over the list of positions: the entries of the tagged pencil are
    $[x_p=y_{p'}]\,z^{p\oplus p'}e_{|p\oplus p'|}(t)$. -/)]
def tagCoeffC (D : ℕ) (x y : Pos D → Bool) (β : ℕ × (Fin D → ℕ)) : ℤ :=
  leibnizCoeff D (posEnum D) (fun p p' => x p == y p') (fun p p' => symmDiff p p')
    (fun p p' => (symmDiff p p').card) β.1 β.2

@[blueprint "uni:side-tag-coeff-c-eq"
  (statement := /-- \textbf{The Leibniz evaluation of the tagged coefficients is exact}: for
    all $D$, all labels $x,y$ and every index $\beta=(k,\alpha)$,
    $\mathrm{tagCoeffC}(D,x,y,\beta)=A_\beta(x,y)=[t^kz^\alpha]\det M(t,z)$. -/)]
theorem tagCoeffC_eq (D : ℕ) (x y : Pos D → Bool) (β : ℕ × (Fin D → ℕ)) :
    tagCoeffC D x y β = tagCoeff D x y β := by
  rw [tagCoeffC, tagCoeff]
  refine leibnizCoeff_eq (isEnum_posEnum D) _ _ _ _ (fun p p' => ?_) _ _
  rw [taggedPencil_apply_eq]
  simp

/-! ## The block factors of the row splitting -/

@[blueprint "uni:side-side-enum"
  (statement := /-- The list of the positions of the block $R_g=\{p : p_s=g\}$ of direction
    $s$, in the order of the list of positions. -/)]
def sideEnum {D : ℕ} (s : Fin D) (g : Bool) : List {p : Pos D // side s p = g} :=
  (posEnum D).filterMap fun p => if h : side s p = g then some ⟨p, h⟩ else none

@[blueprint "uni:side-side-enum-spec"
  (statement := /-- The list of the positions of a block enumerates the block. -/)]
theorem isEnum_sideEnum {D : ℕ} (s : Fin D) (g : Bool) : IsEnum (sideEnum s g) := by
  refine ⟨List.Nodup.filterMap ?_ (isEnum_posEnum D).1, fun p => ?_⟩
  · intro a a' b hb hb'
    split_ifs at hb hb' <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hb'
    rw [← hb'] at hb
    exact congrArg Subtype.val hb
  · simp only [sideEnum, List.mem_filterMap]
    exact ⟨p.1, (isEnum_posEnum D).2 _, by simp [p.2]⟩

@[blueprint "uni:side-mixed-ok"
  (statement := /-- The support test of the entry $(r,p')$ of the mixed matrix
    $\mathrm{Mix}_C$ with row labels $x'$: the column $p'$ is in the destination block of the
    row $r$ ($p'_s\ne r_s$ if $r\in C$, $p'_s=r_s$ otherwise) and $x'_r=y_{p'}$. -/)]
def mixedOk {D : ℕ} (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D)) (r p' : Pos D) :
    Bool :=
  (if r ∈ C then side s r != side s p' else side s r == side s p') && (x r == y p')

@[blueprint "uni:side-mixed-mat-apply"
  (statement := /-- Every entry of the mixed matrix is $0$ or the stripped entry:
    $(\mathrm{Mix}_C)_{r,p'}=[\mathrm{ok}_{r,p'}]\,z^{(r\oplus p')\setminus\{s\}}
      e_{|r\oplus p'|}(t)$. -/)]
theorem mixedMat_apply_ok {D : ℕ} (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D))
    (r p' : Pos D) :
    mixedMat D s x y C r p' =
      if mixedOk s x y C r p' = true then
        Polynomial.C (tagMon ((symmDiff r p').erase s)) *
          (entryPoly D (symmDiff r p').card).map MvPolynomial.C
      else 0 := by
  simp only [mixedMat, crossMat, stayMat, Matrix.of_apply, mixedOk, strippedEntry]
  by_cases hC : r ∈ C <;> by_cases hs : side s r = side s p' <;> by_cases hl : x r = y p' <;>
    simp [hC, hs, hl]

@[blueprint "uni:side-block-coeff-c"
  (statement := /-- The coefficient of $t^kz^\alpha$ of $\det N_g$ (the block matrix of the
    block $g$ of direction $s$, for the crossing rows $C$, the pins $c$ and the permutation
    $\pi$), computed by the Leibniz expansion over the positions of the block. -/)]
def blockDetCoeffC (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool) (C : Finset (Pos D))
    (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (k : ℕ) (α : Fin D → ℕ) : ℤ :=
  leibnizCoeff D (sideEnum s g) (fun p p' => mixedOk s (pinLabel x C c) y C (π p.1) p'.1)
    (fun p p' => (symmDiff (π p.1) p'.1).erase s) (fun p p' => (symmDiff (π p.1) p'.1).card)
    k α

@[blueprint "uni:side-block-coeff-c-eq"
  (statement := /-- The Leibniz evaluation of the coefficients of the determinant of a block
    matrix is exact: $\mathrm{blockDetCoeffC}=[t^kz^\alpha]\det N_g$, for all arguments (the
    permutation $\pi$ need not be adapted). -/)]
theorem blockDetCoeffC_eq (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (k : ℕ) (α : Fin D → ℕ) :
    blockDetCoeffC D s g x y C c π k α = tagCoeffOf (blockMat D s g x y C c π).det (k, α) := by
  rw [blockDetCoeffC, tagCoeffOf]
  refine leibnizCoeff_eq (isEnum_sideEnum s g) _ _ _ _ (fun p p' => ?_) _ _
  rw [← mixedMat_apply_ok]
  rfl

@[blueprint "uni:side-pin-ok"
  (statement := /-- The pin tests of the block $g$: $[x_p=c_p$ for every crossing row
    $p\in C$ with $p_s=g]$. -/)]
def pinOk {D : ℕ} (s : Fin D) (g : Bool) (x : Pos D → Bool) (C : Finset (Pos D))
    (c : Pos D → Bool) : Bool :=
  (posEnum D).all fun p => !(decide (p ∈ C) && side s p == g) || (x p == c p)

@[blueprint "uni:side-block-factor-coeff-c"
  (statement := /-- The coefficient of $t^kz^\alpha$ of the block factor $F_g^{C,c}$: the pin
    tests of the block times the Leibniz evaluation of the coefficient of $\det N_g$. -/)]
def blockFactorCoeffC (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D))
    (β : ℕ × (Fin D → ℕ)) : ℤ :=
  if pinOk s g x C c = true then blockDetCoeffC D s g x y C c π β.1 β.2 else 0

@[blueprint "uni:side-block-factor-coeff-c-eq"
  (statement := /-- The coefficients of the block factors are computed exactly:
    $\mathrm{blockFactorCoeffC}=[t^kz^\alpha]\,F_g^{C,c}$ for all arguments. -/)]
theorem blockFactorCoeffC_eq (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (β : ℕ × (Fin D → ℕ)) :
    blockFactorCoeffC D s g x y C c π β = tagCoeffOf (blockFactor D s g x y C c π) β := by
  have hpin : pinOk s g x C c = true ↔ ∀ p ∈ C.filter (fun p => side s p = g), x p = c p := by
    simp only [pinOk, List.all_eq_true, Finset.mem_filter]
    constructor
    · intro h p hp
      simpa [hp.1, hp.2] using h p ((isEnum_posEnum D).2 p)
    · intro h p _
      by_cases hp : p ∈ C ∧ side s p = g
      · simp [h p hp]
      · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
        left
        tauto
  rw [blockFactorCoeffC, blockFactor, Finset.prod_boole]
  by_cases h : ∀ p ∈ C.filter (fun p => side s p = g), x p = c p
  · rw [ite_eq_left (hpin.2 h), ite_eq_left h, one_mul, blockDetCoeffC_eq]
  · rw [ite_eq_right (fun h' => h (hpin.1 h')), ite_eq_right h, zero_mul, tagCoeffOf]
    simp

@[blueprint "uni:side-side-coeff-c"
  (statement := /-- The scalar of one orbit in the block of its smaller ($g=0$) or larger
    ($g=1$) letter, computed: the computed tagged coefficient (direction not active, $g=0$),
    $1$ (direction not active, $g=1$), or the computed coefficient of the block factor at
    the allocated exponent (direction active). -/)]
def sideCoeffC (D : ℕ) (o : Option (Fin D)) (g : Bool) (x y : Pos D → Bool)
    (β : ℕ × (Fin D → ℕ)) (r : OrbitRec D)
    (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) : ℤ :=
  match o, g with
  | none, false => tagCoeffC D x y β
  | none, true => 1
  | some i, g =>
    blockFactorCoeffC D i g x y r.1 r.2.1 (π i r.1) (if g then allocRest i β r.2.2 else r.2.2)

@[blueprint "uni:side-side-coeff-c-eq"
  (statement := /-- The scalars of the orbits are computed exactly:
    $\mathrm{sideCoeffC}=\mathrm{sideCoeff}$ for all arguments. -/)]
theorem sideCoeffC_eq (D : ℕ) (o : Option (Fin D)) (g : Bool) (x y : Pos D → Bool)
    (β : ℕ × (Fin D → ℕ)) (r : OrbitRec D)
    (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) :
    sideCoeffC D o g x y β r π = sideCoeff D o g x y β r π := by
  rcases o with _ | i
  · cases g
    · exact tagCoeffC_eq D x y β
    · rfl
  · exact blockFactorCoeffC_eq D i g x y _ _ _ _

/-! ## Block terms and block weights of an atlas -/

namespace Atlas

open TC0SubExp.Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E]

@[blueprint "uni:side-block-term-c"
  (statement := /-- The factor of the orbit $\omega$ in the physical block $(s,g)$, computed:
    the definition of the block term with the computed scalars $\mathrm{sideCoeffC}$. -/)]
def blockTermC (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) (ω : A.Orbit) : ℤ :=
  (if (ω.signature s).inf = g then
      sideCoeffC (A.orbitDim ω) (ω.signature.dirIndex s) false (A.rowLabel ω x)
        (A.colLabel ω y) (lam ω) (ρ ω) (π (A.orbitDim ω))
    else 1) *
  (if (ω.signature s).sup = g then
      sideCoeffC (A.orbitDim ω) (ω.signature.dirIndex s) true (A.rowLabel ω x)
        (A.colLabel ω y) (lam ω) (ρ ω) (π (A.orbitDim ω))
    else 1)

@[blueprint "uni:side-block-term-c-eq"
  (statement := /-- The block terms are computed exactly: $\mathrm{blockTermC}=
    \mathrm{blockTerm}$ for all arguments. -/)]
theorem blockTermC_eq (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) (ω : A.Orbit) :
    blockTermC A π s g lam ρ x y ω = A.blockTerm π s g lam ρ x y ω := by
  simp only [blockTermC, Atlas.blockTerm, sideCoeffC_eq]

@[blueprint "uni:side-block-weight-c"
  (statement := /-- The determinantal weight of the physical block $(s,g)$, computed: the
    product of the computed block terms over the orbits. -/)]
def blockWeightC (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) : ℤ :=
  ∏ ω, blockTermC A π s g lam ρ x y ω

@[blueprint "uni:side-block-weight-c-eq"
  (statement := /-- The block weights are computed exactly: $\mathrm{blockWeightC}=
    \mathrm{blockWeight}$ for all arguments. -/)]
theorem blockWeightC_eq (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) :
    blockWeightC A π s g lam ρ x y = A.blockWeight π s g lam ρ x y := by
  simp only [blockWeightC, Atlas.blockWeight, blockTermC_eq]

end Atlas

end TC0SubExp.Uniform.Side
