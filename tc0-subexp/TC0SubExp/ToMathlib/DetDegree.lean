import Mathlib
import Architect

/-!
# The degree of the determinant of a matrix pencil with nested row spaces

General-purpose material (no project imports) for the degree bound of Theorem
`thm:integerinput`.

Let `B 0, …, B m` be `n × n` matrices over a field `K` and consider the pencil
`∑ j ≤ m, X ^ j • B j` over `K[X]`. The trivial bound for the degree of its determinant is
`m * card n`. If the rows of all the high layers `B ℓ`, `j ≤ ℓ ≤ m`, lie in a common subspace
`W j` (for every `1 ≤ j ≤ m`), then

`natDegree (det (∑ j ≤ m, X ^ j • B j)) ≤ ∑ j ∈ [1, m], min (card n) (finrank (W j))`

(`natDegree_det_sum_X_pow_smul_le`; `natDegree_det_sum_X_pow_smul_le_int` for integer matrices
with subspaces over `ℚ`). The proof is the row-multilinear expansion of the determinant
(`det_sum_X_pow_smul_eq`): the coefficient of the choice `r : n → {0, …, m}` of one layer per row
is a mixed determinant, and a nonzero mixed determinant has linearly independent rows, so at most
`finrank (W j)` of its rows come from the layers `≥ j`.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp.ToMathlib

open Finset Polynomial

/-! ## Row-multilinear expansion -/

-- HINT: `have h := MultilinearMap.map_sum_finset (Matrix.detRowAlternating (R := R)
-- (n := n)).toMultilinearMap (fun p j => G j p) (fun _ => s)` (`Matrix.det M` is by definition
-- `Matrix.detRowAlternating M`); `have e : (∑ j ∈ s, G j) = fun p => ∑ j ∈ s, G j p := by
-- funext p; exact Finset.sum_apply p s G`; then `rw [e]; exact h`.
@[blueprint "aux:det-sum-rows"
  (statement := /-- Row-multilinearity of the determinant: for square matrices $G_j$,
    $j\in s$, over a commutative ring,
    $$\det\Bigl(\sum_{j\in s}G_j\Bigr)=\sum_{r\colon n\to s}\det\bigl(\text{the matrix whose
    row }p\text{ is the row }p\text{ of }G_{r(p)}\bigr).$$ -/)]
lemma det_sum_eq_sum_piFinset {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (s : Finset ℕ) (G : ℕ → Matrix n n R) :
    (∑ j ∈ s, G j).det
      = ∑ r ∈ Fintype.piFinset (fun _ : n => s), (Matrix.of fun p => G (r p) p).det := by
  classical
  have h := MultilinearMap.map_sum_finset
    (Matrix.detRowAlternating (R := R) (n := n)).toMultilinearMap
    (fun p j => G j p) (fun _ => s)
  have e : (∑ j ∈ s, G j) = fun p => ∑ j ∈ s, G j p := by
    funext p
    exact Finset.sum_apply p s G
  rw [e]
  exact h

-- HINT: the matrix on the left is `Matrix.of fun p q => X ^ r p * (M.map C) p q` with
-- `M := Matrix.of fun p => B (r p) p` (prove this by `ext p q; simp`, or use `show`), then
-- `rw [Matrix.det_mul_column, Finset.prod_pow_eq_pow_sum, mul_comm]` and
-- `(RingHom.map_det C M)`, `RingHom.mapMatrix_apply` identify `(M.map C).det` with `C M.det`.
@[blueprint "aux:det-scaled-rows"
  (statement := /-- If row $p$ of a matrix over $R[X]$ is $X^{r(p)}$ times the row $p$ of the
    constant matrix $B_{r(p)}$, its determinant is
    $\det(\mathrm{mixed}_r)\,X^{\sum_pr(p)}$, where $\mathrm{mixed}_r$ is the matrix over $R$
    whose row $p$ is the row $p$ of $B_{r(p)}$. -/)]
lemma det_of_X_pow_smul_map_C {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (B : ℕ → Matrix n n R) (r : n → ℕ) :
    (Matrix.of fun p => ((X : R[X]) ^ r p • (B (r p)).map C) p).det
      = C (Matrix.of fun p => B (r p) p).det * X ^ ∑ p, r p := by
  let M := Matrix.of fun p => B (r p) p
  have hA : (Matrix.of fun p => ((X : R[X]) ^ r p • (B (r p)).map C) p) =
      (Matrix.diagonal fun p => X ^ r p) * (M.map C) := by
    ext p q
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
    aesop
  rw [hA, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]
  rw [RingHom.map_det C M]
  rfl

@[blueprint "lem:det-pencil-expansion"
  (statement := /-- Row-multilinear expansion of the determinant of a pencil: for square
    matrices $B_0,\dots,B_m$ over a commutative ring $R$,
    $$\det\Bigl(\sum_{j=0}^{m}X^jB_j\Bigr)
      =\sum_{r\colon n\to\{0,\dots,m\}}\det(\mathrm{mixed}_r)\,X^{\sum_pr(p)},$$
    where the mixed matrix $\mathrm{mixed}_r$ has the row $p$ of $B_{r(p)}$ as its row $p$. -/)]
theorem det_sum_X_pow_smul_eq {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (m : ℕ) (B : ℕ → Matrix n n R) :
    (∑ j ∈ Finset.range (m + 1), (X : R[X]) ^ j • (B j).map C).det
      = ∑ r ∈ Fintype.piFinset (fun _ : n => Finset.range (m + 1)),
          C (Matrix.of fun p => B (r p) p).det * X ^ ∑ p, r p := by
  /-- Expand by multilinearity in the rows, then pull the factor $X^{r(p)}$ out of row $p$. -/
  rw [det_sum_eq_sum_piFinset]
  exact Finset.sum_congr rfl fun r _ => det_of_X_pow_smul_map_C B r

/-! ## Counting rows by layers -/

-- HINT: the filter is `Finset.Icc 1 k`: `ext j; simp only [Finset.mem_filter, Finset.mem_Icc];
-- omega`; then `Nat.card_Icc : (Finset.Icc a b).card = b + 1 - a` and `omega` (or `simp`).
@[blueprint "aux:card-filter-Icc-le"
  (statement := /-- For $k\le m$, $\#\{j\in\{1,\dots,m\} : j\le k\}=k$. -/)]
lemma card_filter_Icc_le {m k : ℕ} (hk : k ≤ m) :
    ((Finset.Icc 1 m).filter fun j => j ≤ k).card = k := by
  have h : (Finset.Icc 1 m).filter (fun j => j ≤ k) = Finset.Icc 1 k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [h, Nat.card_Icc]
  omega

-- HINT: `simp only [Finset.card_filter]` turns the cardinalities into sums of `if j ≤ r p then
-- 1 else 0`; `rw [Finset.sum_comm]`; then `Finset.sum_congr rfl fun p _ => ?_` and
-- `rw [← Finset.card_filter, card_filter_Icc_le (hr p)]`.
@[blueprint "aux:sum-eq-sum-card-ge"
  (statement := /-- Layer-cake formula: if $r(p)\le m$ for all $p$, then
    $\sum_pr(p)=\sum_{j=1}^{m}\#\{p : r(p)\ge j\}$. -/)]
lemma sum_eq_sum_card_filter_le {n : Type*} [Fintype n] (m : ℕ) (r : n → ℕ)
    (hr : ∀ p, r p ≤ m) :
    ∑ p, r p = ∑ j ∈ Finset.Icc 1 m, ((Finset.univ : Finset n).filter fun p => j ≤ r p).card := by
  have h1 : ∀ p : n, r p = ((Finset.Icc 1 m).filter fun j => j ≤ r p).card := by
    intro p
    have hsub : (Finset.Icc 1 m).filter (fun j => j ≤ r p) = Finset.Icc 1 (r p) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 (hr p)⟩, h2⟩
    rw [hsub, Nat.card_Icc]
    omega
  calc ∑ p, r p
      = ∑ p, ((Finset.Icc 1 m).filter fun j => j ≤ r p).card :=
          Finset.sum_congr rfl fun p _ => h1 p
    _ = ∑ p ∈ (Finset.univ : Finset n),
          ∑ j ∈ Finset.Icc 1 m, (if j ≤ r p then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_filter]
    _ = ∑ j ∈ Finset.Icc 1 m,
          ∑ p ∈ (Finset.univ : Finset n), (if j ≤ r p then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 m,
          ((Finset.univ : Finset n).filter fun p => j ≤ r p).card := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.card_filter]

/-! ## Independent vectors in a subspace -/

-- HINT: `rw [← finrank_span_eq_card hv]`, then `Submodule.finrank_mono` applied to
-- `Submodule.span_le.mpr` (the range of `v` is contained in `W`:
-- `rintro _ ⟨i, rfl⟩; exact h i`).
@[blueprint "aux:card-le-finrank-of-mem"
  (statement := /-- A linearly independent family of vectors of a subspace $W$ of a
    finite-dimensional space has at most $\dim W$ members. -/)]
lemma card_le_finrank_of_linearIndependent_of_mem {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] {v : ι → V} (hv : LinearIndependent K v)
    (W : Submodule K V) (h : ∀ i, v i ∈ W) : Fintype.card ι ≤ Module.finrank K W := by
  rw [← finrank_span_eq_card hv]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h i

-- HINT: `Matrix.linearIndependent_rows_of_det_ne_zero hM : LinearIndependent K fun i => M i`;
-- restrict it to the subtype `s` by `.comp (Subtype.val : s → n) Subtype.val_injective`, apply
-- `card_le_finrank_of_linearIndependent_of_mem` (membership: `fun i => h i.1 i.2`) and rewrite
-- the cardinality with `Fintype.card_coe`.
@[blueprint "aux:card-rows-le-finrank"
  (statement := /-- If $\det M\ne0$ and the rows $M_p$, $p\in s$, of the square matrix $M$
    over a field lie in a subspace $W$, then $\#s\le\dim W$. -/)]
lemma card_rows_le_finrank {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
    {M : Matrix n n K} (hM : M.det ≠ 0) (s : Finset n) (W : Submodule K (n → K))
    (h : ∀ p ∈ s, M p ∈ W) :
    s.card ≤ Module.finrank K W := by
  have hli : LinearIndependent K fun i : s => M i.1 :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hM).comp
      (Subtype.val : s → n) Subtype.val_injective
  have hmem : ∀ i : s, M i.1 ∈ W := fun i => h i.1 i.2
  have := card_le_finrank_of_linearIndependent_of_mem hli W hmem
  rwa [Fintype.card_coe] at this

/-! ## The degree bound -/

@[blueprint "lem:det-degree-layers"
  (statement := /-- Let $B_0,\dots,B_m$ be $n\times n$ matrices over a field $K$ and let
    $W_1,\dots,W_m\subseteq K^n$ be subspaces such that for all $1\le j\le\ell\le m$ every row
    of $B_\ell$ lies in $W_j$. Then
    $$\deg_X\det\Bigl(\sum_{j=0}^{m}X^jB_j\Bigr)\le\sum_{j=1}^{m}\min\{n,\dim W_j\}.$$ -/)]
theorem natDegree_det_sum_X_pow_smul_le {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    [Field K] (m : ℕ) (B : ℕ → Matrix n n K) (W : ℕ → Submodule K (n → K))
    (hW : ∀ j ℓ, 1 ≤ j → j ≤ ℓ → ℓ ≤ m → ∀ p, B ℓ p ∈ W j) :
    (∑ j ∈ Finset.range (m + 1), (X : K[X]) ^ j • (B j).map C).det.natDegree
      ≤ ∑ j ∈ Finset.Icc 1 m, min (Fintype.card n) (Module.finrank K (W j)) := by
  /-- Step 1. Expand the determinant by multilinearity in the rows: it is the sum over the
  choices $r\colon n\to\{0,\dots,m\}$ of one layer per row of
  $\det(\mathrm{mixed}_r)X^{\sum_pr(p)}$. It suffices to bound the degree of each term. -/
  rw [det_sum_X_pow_smul_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  have hr' : ∀ p, r p ≤ m := fun p =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr p))
  by_cases h0 : (Matrix.of fun p => B (r p) p).det = 0
  · /-- Step 2. Terms with a vanishing mixed determinant do not contribute. -/
    rw [h0, map_zero, zero_mul, natDegree_zero]
    exact Nat.zero_le _
  · /-- Step 3. If $\det(\mathrm{mixed}_r)\ne0$, the rows of the mixed matrix are linearly
    independent. For $1\le j\le m$ the rows $p$ with $r(p)\ge j$ are rows of layers
    $B_\ell$, $\ell\ge j$, hence lie in $W_j$: there are at most $\min\{n,\dim W_j\}$ of
    them. By the layer-cake formula
    $\sum_pr(p)=\sum_{j=1}^{m}\#\{p : r(p)\ge j\}\le\sum_{j=1}^{m}\min\{n,\dim W_j\}$. -/
    calc (C (Matrix.of fun p => B (r p) p).det * X ^ ∑ p, r p).natDegree
        ≤ ∑ p, r p := natDegree_C_mul_X_pow_le _ _
      _ = ∑ j ∈ Finset.Icc 1 m, ((Finset.univ : Finset n).filter fun p => j ≤ r p).card :=
          sum_eq_sum_card_filter_le m r hr'
      _ ≤ ∑ j ∈ Finset.Icc 1 m, min (Fintype.card n) (Module.finrank K (W j)) := by
          refine Finset.sum_le_sum fun j hj => le_min (Finset.card_le_univ _) ?_
          refine card_rows_le_finrank h0 _ (W j) fun p hp => ?_
          exact hW j (r p) (Finset.mem_Icc.mp hj).1 (Finset.mem_filter.mp hp).2 (hr' p) p

/-! ## Integer matrices -/

-- HINT: `ext p q`, then `simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
-- smul_eq_mul, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
-- Polynomial.map_C]` (plain `simp [Matrix.sum_apply, Polynomial.map_sum]` also works).
@[blueprint "aux:pencil-map"
  (statement := /-- Base change of a pencil along a ring homomorphism $f\colon R\to S$:
    applying $f$ to the coefficients of the entries of $\sum_{j\le m}X^jB_j$ gives
    $\sum_{j\le m}X^jf(B_j)$. -/)]
lemma map_sum_X_pow_smul_map_C {n : Type*} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m : ℕ) (B : ℕ → Matrix n n R) :
    (∑ j ∈ Finset.range (m + 1), (X : R[X]) ^ j • (B j).map C).map (Polynomial.map f)
      = ∑ j ∈ Finset.range (m + 1), (X : S[X]) ^ j • ((B j).map f).map C := by
  ext p q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

-- HINT: `rw [← Polynomial.natDegree_map_eq_of_injective hf M.det]`;
-- `have h := RingHom.map_det (Polynomial.mapRingHom f) M` (base change commutes with `det`),
-- `rw [RingHom.mapMatrix_apply, Polynomial.coe_mapRingHom] at h`, `rw [h]`.
@[blueprint "aux:natDegree-det-map"
  (statement := /-- For an injective ring homomorphism $f\colon R\to S$ and a square matrix
    $M$ over $R[X]$, $\deg\det f(M)=\deg\det M$. -/)]
lemma natDegree_det_map_of_injective {n : Type*} [Fintype n] [DecidableEq n] {R S : Type*}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : Function.Injective f) (M : Matrix n n R[X]) :
    (M.map (Polynomial.map f)).det.natDegree = M.det.natDegree := by
  rw [← Polynomial.natDegree_map_eq_of_injective hf M.det]
  have h := RingHom.map_det (Polynomial.mapRingHom f) M
  rw [RingHom.mapMatrix_apply, Polynomial.coe_mapRingHom] at h
  rw [h]

@[blueprint "lem:det-degree-layers-int"
  (statement := /-- The same for integer matrices: let $B_0,\dots,B_m$ be $n\times n$ integer
    matrices and $W_1,\dots,W_m\subseteq\mathbb Q^n$ subspaces such that for all
    $1\le j\le\ell\le m$ every row of $B_\ell$ lies in $W_j$. Then
    $$\deg_X\det\Bigl(\sum_{j=0}^{m}X^jB_j\Bigr)
      \le\sum_{j=1}^{m}\min\{n,\dim_{\mathbb Q}W_j\}.$$ -/)]
theorem natDegree_det_sum_X_pow_smul_le_int {n : Type*} [Fintype n] [DecidableEq n] (m : ℕ)
    (B : ℕ → Matrix n n ℤ) (W : ℕ → Submodule ℚ (n → ℚ))
    (hW : ∀ j ℓ, 1 ≤ j → j ≤ ℓ → ℓ ≤ m → ∀ p, (fun q => (B ℓ p q : ℚ)) ∈ W j) :
    (∑ j ∈ Finset.range (m + 1), (X : ℤ[X]) ^ j • (B j).map C).det.natDegree
      ≤ ∑ j ∈ Finset.Icc 1 m, min (Fintype.card n) (Module.finrank ℚ (W j)) := by
  /-- The degree of the determinant does not change under the injection
  $\mathbb Z[X]\to\mathbb Q[X]$; apply the bound over the field $\mathbb Q$. -/
  rw [← natDegree_det_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective,
    map_sum_X_pow_smul_map_C]
  exact natDegree_det_sum_X_pow_smul_le m (fun j => (B j).map (Int.castRingHom ℚ)) W hW

/-! ## Evaluation -/

-- HINT: `have h := RingHom.map_det (Polynomial.evalRingHom a) M`, then
-- `rw [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom] at h` and `exact h`.
@[blueprint "aux:eval-det"
  (statement := /-- Evaluation commutes with the determinant: for a square matrix $M$ over
    $R[X]$ and $a\in R$, $(\det M)(a)=\det\bigl(M(a)\bigr)$. -/)]
lemma eval_det_eq_det_map_eval {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n R[X]) (a : R) :
    M.det.eval a = (M.map (Polynomial.eval a)).det := by
  have h := RingHom.map_det (Polynomial.evalRingHom a) M
  rw [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom] at h
  exact h

end TC0SubExp.ToMathlib
