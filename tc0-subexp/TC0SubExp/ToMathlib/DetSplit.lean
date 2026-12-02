import Mathlib
import Architect

/-!
# Determinants: row-sum expansion and block splitting after a row permutation

General-purpose material (no project imports) for the row splitting of the tagged determinant
(`TC0SubExp.Kernel.RowSplit`, claim SC6 of the digest, the core of Lemma `lem:tuple`).

* `det_add_smul_eq_sum` (row-sum expansion): for square matrices `A`, `B` over a commutative
  ring and a scalar `z`,
  `det (A + z • B) = ∑ C : Finset n, z ^ C.card * det (rows of C from B, the other rows from A)`.
* `det_eq_zero_of_card_fiber_ne` (block mismatch): if the rows are distributed into blocks by
  `r : n → α`, the columns by `c : n → α`, and `M i j = 0` unless `r i = c j`, then `det M = 0`
  as soon as one block has a different number of rows and of columns.
* `det_eq_sign_mul_prod_det_block` (block splitting): if `M i j = 0` whenever `c j < r i` and the
  permutation `σ` aligns the row blocks with the column blocks (`r (σ j) = c j`), then
  `det M = sign σ * ∏ k, det (block k of the row-permuted matrix)`, the block `k` being the
  square matrix `(M.submatrix σ id).toSquareBlock c k` indexed by `{j // c j = k}`.
* `exists_perm_of_card_fiber_eq`: such a permutation exists as soon as every block has as many
  rows as columns.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp.ToMathlib

open Finset

/-! ## Row-sum expansion -/

section RowSum

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

-- HINT: `Matrix.det M` is by definition `Matrix.detRowAlternating M`. After `rw [add_comm]` use
-- `MultilinearMap.map_add_univ f B A : f (B + A) = ∑ s : Finset n, f (s.piecewise B A)` for
-- `f := (Matrix.detRowAlternating (R := R) (n := n)).toMultilinearMap`, then
-- `Finset.sum_congr rfl`; `C.piecewise B A i = if i ∈ C then B i else A i` (`ext i j`, `simp`).
@[blueprint "aux:det-add-rows"
  (statement := /-- Row-multilinearity of the determinant: for square matrices $A,B$ over a
    commutative ring,
    $$\det(A+B)=\sum_{C\subseteq n}\det\bigl(\text{the matrix whose row }i\text{ is the row }i
    \text{ of }B\text{ if }i\in C\text{, and of }A\text{ otherwise}\bigr).$$ -/)]
lemma det_add_eq_sum_ite (A B : Matrix n n R) :
    (A + B).det
      = ∑ C : Finset n, (Matrix.of fun i j => if i ∈ C then B i j else A i j).det := by
  classical
  have h := MultilinearMap.map_add_univ
    (Matrix.detRowAlternating (R := R) (n := n)).toMultilinearMap (fun i => B i) (fun i => A i)
  have e : (A + B).det = (Matrix.detRowAlternating (R := R) (n := n)).toMultilinearMap
      ((fun i => B i) + fun i => A i) := by
    rw [add_comm A B]; rfl
  rw [e, h]
  refine Finset.sum_congr rfl fun C _ => ?_
  change Matrix.det (Matrix.of (C.piecewise (fun i => B i) fun i => A i)) = _
  congr 1
  ext i j
  by_cases hi : i ∈ C <;> simp [Finset.piecewise, hi]

-- HINT: `rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]`
-- (`prod_ite_mem s t f : ∏ i ∈ s, (if i ∈ t then f i else 1) = ∏ i ∈ s ∩ t, f i`); `simp` may
-- also do it.
@[blueprint "aux:prod-ite-mem-const"
  (statement := /-- For a subset $C$ of a finite type and an element $z$ of a commutative
    monoid, $\prod_i(z\text{ if }i\in C\text{, else }1)=z^{|C|}$. -/)]
lemma prod_ite_mem_const {M : Type*} [CommMonoid M] (C : Finset n) (z : M) :
    ∏ i : n, (if i ∈ C then z else 1) = z ^ C.card := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

-- HINT: the matrix on the left is `Matrix.of fun i j => v i * N i j` with
-- `v i := if i ∈ C then z else 1` and `N := Matrix.of fun i j => if i ∈ C then B i j else A i j`
-- (prove this with `congrArg Matrix.det (by ext i j; by_cases h : i ∈ C <;> simp [h])`, or
-- `have : … = Matrix.of fun i j => v i * N i j`), then
-- `Matrix.det_mul_column v N : det (of fun i j => v i * N i j) = (∏ i, v i) * det N`.
@[blueprint "aux:det-scale-rows"
  (statement := /-- Multiplying the rows $i\in C$ of a matrix by $z$ multiplies its
    determinant by $\prod_i(z\text{ if }i\in C\text{, else }1)$: for square matrices $A,B$,
    the matrix with rows $z\,B_i$ ($i\in C$) and $A_i$ ($i\notin C$) has determinant
    $\prod_i(z\text{ if }i\in C\text{, else }1)$ times that of the matrix with rows $B_i$
    ($i\in C$) and $A_i$ ($i\notin C$). -/)]
lemma det_ite_smul_row (A B : Matrix n n R) (z : R) (C : Finset n) :
    (Matrix.of fun i j => if i ∈ C then (z • B) i j else A i j).det
      = (∏ i : n, (if i ∈ C then z else 1))
        * (Matrix.of fun i j => if i ∈ C then B i j else A i j).det := by
  have h : (Matrix.of fun i j => if i ∈ C then (z • B) i j else A i j)
      = Matrix.of fun i j => (if i ∈ C then z else 1)
          * (Matrix.of fun i j => if i ∈ C then B i j else A i j) i j := by
    ext i j
    by_cases hi : i ∈ C <;> simp [hi]
  rw [h, Matrix.det_mul_column]

@[blueprint "lem:det-row-sum-expand"
  (statement := /-- Row-sum expansion. For square matrices $A,B$ over a commutative ring and
    a scalar $z$,
    $$\det(A+zB)=\sum_{C\subseteq n}z^{|C|}\det\bigl(B_C\,|\,A_{C^c}\bigr),$$
    where $(B_C\,|\,A_{C^c})$ is the matrix whose row $i$ is the row $i$ of $B$ if $i\in C$
    and the row $i$ of $A$ otherwise. -/)]
theorem det_add_smul_eq_sum (A B : Matrix n n R) (z : R) :
    (A + z • B).det
      = ∑ C : Finset n,
          z ^ C.card * (Matrix.of fun i j => if i ∈ C then B i j else A i j).det := by
  /-- Row-multilinearity, then the factor $z$ is taken out of each row of $C$. -/
  rw [det_add_eq_sum_ite]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [det_ite_smul_row, prod_ite_mem_const]

end RowSum

/-! ## Block mismatch -/

section Block

-- HINT: `σ` restricts to an equivalence `e : {j // c j = k} ≃ {i // r i = k}`, namely
-- `σ.subtypeEquiv (fun j => by rw [hσ j])` (`Equiv.subtypeEquiv (e : α ≃ β)
-- (h : ∀ a, p a ↔ q (e a)) : {a // p a} ≃ {b // q b}`). Use `Fintype.card_congr e` and, for both
-- sides, `Fintype.card_subtype : Fintype.card {x // p x} = #{x | p x}`; or `Finset.card_nbij'`.
@[blueprint "aux:det-card-fiber-perm"
  (statement := /-- If a permutation $\sigma$ of a finite set satisfies
    $r(\sigma(j))=c(j)$ for all $j$, then for every $k$ the fibres $r^{-1}(k)$ and
    $c^{-1}(k)$ have the same cardinality. -/)]
lemma card_fiber_eq_of_perm {n : Type*} [Fintype n] {α : Type*} [DecidableEq α]
    (r c : n → α) (σ : Equiv.Perm n) (hσ : ∀ j, r (σ j) = c j) (k : α) :
    (univ.filter fun i => r i = k).card = (univ.filter fun j => c j = k).card := by
  have h : ∀ j, r (σ j) = k ↔ c j = k := fun j => by rw [hσ j]
  have e : {j // c j = k} ≃ {i // r i = k} :=
    σ.subtypeEquiv (fun j => (h j).symm)
  have h1 : (univ.filter fun i => r i = k).card = Fintype.card {i // r i = k} := by
    rw [Fintype.card_subtype]
  have h2 : (univ.filter fun j => c j = k).card = Fintype.card {j // c j = k} := by
    rw [Fintype.card_subtype]
  rw [h1, h2, Fintype.card_congr e]

-- HINT: `exact Finset.prod_eq_zero (Finset.mem_univ j) (hM _ _ hj)`.
@[blueprint "aux:det-leibniz-term-zero"
  (statement := /-- If $M_{i,j}=0$ unless $r(i)=c(j)$, and $r(\sigma(j))\ne c(j)$ for some
    $j$, then the Leibniz term $\prod_iM_{\sigma(i),i}$ vanishes. -/)]
lemma prod_perm_eq_zero_of_block_ne {n : Type*} [Fintype n] {R : Type*} [CommRing R]
    {α : Type*} (M : Matrix n n R) (r c : n → α) (hM : ∀ i j, r i ≠ c j → M i j = 0)
    (σ : Equiv.Perm n) (j : n) (hj : r (σ j) ≠ c j) :
    ∏ i : n, M (σ i) i = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hM _ _ hj)

@[blueprint "lem:det-block-mismatch"
  (statement := /-- Block mismatch. Let $M$ be a square matrix over a commutative ring whose
    rows are distributed into blocks by $r$ and whose columns are distributed into blocks by
    $c$, with $M_{i,j}=0$ unless $r(i)=c(j)$ (block-diagonal with rectangular blocks). If
    some block $k$ has a different number of rows and of columns,
    $|r^{-1}(k)|\ne|c^{-1}(k)|$, then $\det M=0$. -/)]
theorem det_eq_zero_of_card_fiber_ne {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] {α : Type*} [DecidableEq α] (M : Matrix n n R) (r c : n → α)
    (hM : ∀ i j, r i ≠ c j → M i j = 0) (k : α)
    (hk : (univ.filter fun i => r i = k).card ≠ (univ.filter fun j => c j = k).card) :
    M.det = 0 := by
  /-- Leibniz formula: a permutation $\sigma$ with a nonzero term would satisfy
  $r(\sigma(j))=c(j)$ for all $j$, hence map $c^{-1}(k)$ bijectively onto $r^{-1}(k)$. -/
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have h : ∃ j, r (σ j) ≠ c j := by
    by_contra hcon
    exact hk (card_fiber_eq_of_perm r c σ
      (fun j => by_contra fun hj => hcon ⟨j, hj⟩) k)
  obtain ⟨j, hj⟩ := h
  rw [prod_perm_eq_zero_of_block_ne M r c hM σ j hj, smul_zero]

/-! ## Block splitting after a row permutation -/

-- HINT: `rw [Matrix.det_permute, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self,
-- Int.cast_one, one_mul]` (`det_permute σ M : (M.submatrix σ id).det = Perm.sign σ * M.det`,
-- `Int.units_coe_mul_self u : (u * u : ℤ) = 1`).
@[blueprint "aux:det-sign-submatrix"
  (statement := /-- Permuting the rows of a square matrix $M$ by $\sigma$ multiplies the
    determinant by $\operatorname{sgn}\sigma$:
    $\det M=\operatorname{sgn}(\sigma)\det\bigl((M_{\sigma(i),j})_{i,j}\bigr)$. -/)]
lemma det_eq_sign_mul_det_submatrix {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] (M : Matrix n n R) (σ : Equiv.Perm n) :
    M.det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (M.submatrix σ id).det := by
  rw [Matrix.det_permute, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
    one_mul]

-- HINT: `Matrix.BlockTriangular N b` unfolds to `∀ ⦃i j⦄, b j < b i → N i j = 0`. So
-- `intro i j hij`, then `exact hM (σ i) j (by rw [hσ i]; exact hij)`
-- (`(M.submatrix σ id) i j` is `M (σ i) j` by `rfl` / `Matrix.submatrix_apply`, `id_eq`).
@[blueprint "aux:det-block-triangular-submatrix"
  (statement := /-- If $M_{i,j}=0$ whenever $c(j)<r(i)$ and $r(\sigma(j))=c(j)$ for all $j$,
    then the row-permuted matrix $(M_{\sigma(i),j})_{i,j}$ is block triangular with respect to
    $c$ (for rows and columns). -/)]
lemma blockTriangular_submatrix_of_perm {n : Type*} {R : Type*} [CommRing R] {α : Type*}
    [LinearOrder α] (M : Matrix n n R) (r c : n → α) (hM : ∀ i j, c j < r i → M i j = 0)
    (σ : Equiv.Perm n) (hσ : ∀ j, r (σ j) = c j) :
    (M.submatrix σ id).BlockTriangular c := by
  intro i j hij
  exact hM (σ i) j (by rw [hσ i]; exact hij)

@[blueprint "lem:det-block-split"
  (statement := /-- Block splitting. Let $M$ be a square matrix over a commutative ring whose
    rows are distributed into blocks by $r$ and whose columns by $c$ (blocks indexed by a
    finite linear order), with $M_{i,j}=0$ whenever $c(j)<r(i)$ (in particular if
    $M_{i,j}=0$ unless $r(i)=c(j)$). If the permutation $\sigma$ aligns the row blocks with
    the column blocks, $r(\sigma(j))=c(j)$ for all $j$, then
    $$\det M=\operatorname{sgn}(\sigma)\prod_k\det N_k,\qquad
      N_k:=\bigl(M_{\sigma(i),j}\bigr)_{i,j\in c^{-1}(k)} .$$
    By `lem:det-block-mismatch` and `lem:det-block-perm-exists`, in the block-diagonal case
    $\det M=0$ if no such $\sigma$ exists. -/)]
theorem det_eq_sign_mul_prod_det_block {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] {α : Type*} [DecidableEq α] [Fintype α] [LinearOrder α] (M : Matrix n n R)
    (r c : n → α) (hM : ∀ i j, c j < r i → M i j = 0) (σ : Equiv.Perm n)
    (hσ : ∀ j, r (σ j) = c j) :
    M.det = ((Equiv.Perm.sign σ : ℤˣ) : ℤ)
      * ∏ k : α, ((M.submatrix σ id).toSquareBlock c k).det := by
  /-- Permute the rows by $\sigma$; the result is block triangular with square diagonal
  blocks. -/
  rw [det_eq_sign_mul_det_submatrix M σ,
    (blockTriangular_submatrix_of_perm M r c hM σ hσ).det_fintype]

/-! ## Existence of an aligning permutation -/

-- HINT: `Fintype.card_eq : card α = card β ↔ Nonempty (α ≃ β)`; so
-- `exact Fintype.card_eq.mp (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h.symm)`
-- (`Fintype.card_subtype p : Fintype.card {x // p x} = #{x | p x}`; `simp [Fintype.card_subtype]`
-- or `convert h.symm` may be needed to match the filters).
@[blueprint "aux:det-fiber-equiv"
  (statement := /-- If the fibres $r^{-1}(k)$ and $c^{-1}(k)$ of two maps on a finite set
    have the same cardinality, there is a bijection $c^{-1}(k)\to r^{-1}(k)$. -/)]
lemma nonempty_fiber_equiv {n : Type*} [Fintype n] {α : Type*} [DecidableEq α]
    (r c : n → α) (k : α)
    (h : (univ.filter fun i => r i = k).card = (univ.filter fun j => c j = k).card) :
    Nonempty ({j : n // c j = k} ≃ {i : n // r i = k}) := by
  refine Fintype.card_eq.mp ?_
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact h.symm

@[blueprint "lem:det-block-perm-exists"
  (statement := /-- If every block has as many rows as columns,
    $|r^{-1}(k)|=|c^{-1}(k)|$ for all $k$, there is a permutation $\sigma$ with
    $r(\sigma(j))=c(j)$ for all $j$. -/)]
theorem exists_perm_of_card_fiber_eq {n : Type*} [Fintype n] {α : Type*} [DecidableEq α]
    (r c : n → α)
    (h : ∀ k, (univ.filter fun i => r i = k).card = (univ.filter fun j => c j = k).card) :
    ∃ σ : Equiv.Perm n, ∀ j, r (σ j) = c j := by
  /-- Glue the bijections $c^{-1}(k)\to r^{-1}(k)$ of the fibres. -/
  have e : ∀ k, {j : n // c j = k} ≃ {i : n // r i = k} :=
    fun k => (nonempty_fiber_equiv r c k (h k)).some
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv r)), fun j => ?_⟩
  exact (e (c j) ⟨j, rfl⟩).2

end Block

end TC0SubExp.ToMathlib
