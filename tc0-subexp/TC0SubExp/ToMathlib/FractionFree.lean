import Mathlib
import Architect

/-!
# Fraction-free bases of sets of integer vectors

General linear algebra behind Lemma `lem:basis` of the sequel, independent of block-product
representations. For integer vectors `b_0, …, b_{r-1} ∈ ℤ^ι` and
row indices `row_0, …, row_{r-1} ∈ ι` let `C = (b_h (row_k))_{k,h}` be the selected square
matrix.

* `exists_basis`: every set `S ⊆ ℤ^ι` (`ι` finite) contains vectors `b_h` and there are rows
  with `det C ≠ 0` such that every element of `S` lies in the `ℚ`-span of the `b_h`
  (a maximal independent subfamily and independent rows; Mathlib's `exists_linearIndependent`,
  used twice).
* `det_mul_eq_sum`: if `v` lies in the `ℚ`-span of the `b_h` then, over `ℤ` and without
  division, `det C • v = ∑ h, (adj C *ᵥ (v ∘ row)) h • b h`.
* `linearIndependent_of_det_ne_zero`, `row_injective_of_det_ne_zero`: `det C ≠ 0` implies
  that the `b_h` are linearly independent over `ℚ` and that the rows are distinct.
* Leibniz bounds (from Mathlib's `Matrix.det_le`): if `|C k h| ≤ V` then `|det C| ≤ r! V^r`,
  `|adj C| ≤ (r-1)! V^(r-1)` entrywise and `|adj C *ᵥ w| ≤ r! V^r` for `|w| ≤ V` (Cramer);
  in bits, `r! ((2^w - 1)^m)^r ≤ 2^(r (size r + m w))`.
* `det_sq_le_prod_sum_sq`: Hadamard's inequality for integer matrices,
  `(det C)^2 ≤ ∏ h, ∑ k, (C k h)^2`. Mathlib has it only for the volume form of an oriented
  real inner product space (`Orientation.abs_volumeForm_apply_le`); the lemma transfers it
  to `Matrix.det`.
-/

namespace TC0SubExp.FractionFree

open Finset Matrix

variable {ι : Type*}

@[blueprint "aux:bp-ff-identity"
  (statement := /-- \textbf{Fraction-free coordinates.} Let $b_0,\dots,b_{r-1}\in\mathbb Z^I$,
    let $i_0,\dots,i_{r-1}\in I$ and $C:=(b_h(i_k))_{k,h}\in\mathbb Z^{r\times r}$. If
    $v\in\mathbb Z^I$ lies in the $\mathbb Q$-span of $b_0,\dots,b_{r-1}$, then for every
    $i\in I$
    $$\det C\cdot v_i=\sum_{h<r}b_h(i)\,\sum_{k<r}\operatorname{adj}(C)_{hk}\,v_{i_k},$$
    an identity over $\mathbb Z$ without division. ($\det C\ne0$ is not needed.) -/)]
theorem det_mul_eq_sum {r : ℕ} (b : Fin r → ι → ℤ) (row : Fin r → ι) (v : ι → ℤ)
    (hv : (fun i => (v i : ℚ)) ∈
      Submodule.span ℚ (Set.range fun (h : Fin r) (i : ι) => (b h i : ℚ))) (i : ι) :
    (Matrix.of fun k h => b h (row k)).det * v i
      = ∑ h, b h i * ∑ k, (Matrix.of fun k h => b h (row k)).adjugate h k * v (row k) := by
  set C : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun k h => b h (row k) with hC
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
  have hvq : ∀ m : ι, (v m : ℚ) = ∑ h, c h * (b h m : ℚ) := by
    intro m
    have := congrFun hc m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have key : ∀ h h' : Fin r,
      ∑ k, (C.adjugate h k : ℚ) * (C k h' : ℚ) = if h = h' then (C.det : ℚ) else 0 := by
    intro h h'
    have := congrFun (congrFun (Matrix.adjugate_mul C) h) h'
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at this
    exact_mod_cast this
  have hq : (C.det : ℚ) * (v i : ℚ)
      = ∑ h, (b h i : ℚ) * ∑ k, (C.adjugate h k : ℚ) * (v (row k) : ℚ) := by
    calc (C.det : ℚ) * (v i : ℚ)
        = ∑ h, (b h i : ℚ) * (c h * (C.det : ℚ)) := by
          rw [hvq i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ h, (b h i : ℚ) * ∑ h', c h' * (if h = h' then (C.det : ℚ) else 0) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          simp
      _ = ∑ h, (b h i : ℚ) * ∑ h', c h' * ∑ k, (C.adjugate h k : ℚ) * (C k h' : ℚ) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          congr 1
          exact Finset.sum_congr rfl fun h' _ => by rw [key h h']
      _ = ∑ h, (b h i : ℚ) * ∑ k, (C.adjugate h k : ℚ) * (v (row k) : ℚ) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hvq (row k), Finset.mul_sum]
          refine Finset.sum_congr rfl fun h' _ => ?_
          simp only [hC, Matrix.of_apply]
          ring
  have hcast : ((C.det * v i : ℤ) : ℚ)
      = ((∑ h, b h i * ∑ k, C.adjugate h k * v (row k) : ℤ) : ℚ) := by
    rw [Int.cast_mul, hq]
    simp only [Int.cast_sum, Int.cast_mul]
  exact Int.cast_injective hcast

@[blueprint "aux:bp-ff-row-injective"
  (statement := /-- If $\det(b_h(i_k))_{k,h}\ne0$ then the row indices $i_0,\dots,i_{r-1}$
    are pairwise distinct; in particular $r\le|I|$. -/)]
theorem row_injective_of_det_ne_zero {r : ℕ} (b : Fin r → ι → ℤ) (row : Fin r → ι)
    (hdet : (Matrix.of fun k h => b h (row k)).det ≠ 0) : Function.Injective row := by
  intro k k' hkk
  by_contra hne
  exact hdet (Matrix.det_zero_of_row_eq hne (by funext h; simp [hkk]))

@[blueprint "aux:bp-ff-linear-independent"
  (statement := /-- If $\det(b_h(i_k))_{k,h}\ne0$ then $b_0,\dots,b_{r-1}$ are linearly
    independent over $\mathbb Q$. -/)]
theorem linearIndependent_of_det_ne_zero {r : ℕ} (b : Fin r → ι → ℤ) (row : Fin r → ι)
    (hdet : (Matrix.of fun k h => b h (row k)).det ≠ 0) :
    LinearIndependent ℚ fun (h : Fin r) (i : ι) => (b h i : ℚ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set C : Matrix (Fin r) (Fin r) ℚ :=
    (Matrix.of fun k h => b h (row k) : Matrix (Fin r) (Fin r) ℤ).map (Int.cast : ℤ → ℚ)
    with hC
  have hCdet : C.det ≠ 0 := by
    rw [hC, ← Int.cast_det]
    exact_mod_cast hdet
  have hmul : C *ᵥ c = 0 := by
    funext k
    have := congrFun hc (row k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, hC, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun h _ => by ring
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hCdet hmul
  exact fun h => congrFun hzero h

@[blueprint "aux:bp-ff-exists-basis"
  (statement := /-- \textbf{Existence of a fraction-free basis.} Let $I$ be finite and
    $S\subseteq\mathbb Z^I$ any set of integer vectors. There are $r\in\mathbb N$, vectors
    $b_0,\dots,b_{r-1}\in S$ and indices $i_0,\dots,i_{r-1}\in I$ such that
    $\det(b_h(i_k))_{k,h}\ne0$ and every $v\in S$ lies in the $\mathbb Q$-span of
    $b_0,\dots,b_{r-1}$. (A maximal linearly independent subfamily of $S$ and $r$ independent
    rows of the matrix of its vectors.) -/)]
theorem exists_basis [Finite ι] (S : Set (ι → ℤ)) :
    ∃ (r : ℕ) (b : Fin r → ι → ℤ) (row : Fin r → ι), (∀ h, b h ∈ S) ∧
      (Matrix.of fun k h => b h (row k)).det ≠ 0 ∧
      ∀ v ∈ S, (fun i => (v i : ℚ)) ∈
        Submodule.span ℚ (Set.range fun (h : Fin r) (i : ι) => (b h i : ℚ)) := by
  classical
  have := Fintype.ofFinite ι
  let cast : (ι → ℤ) → (ι → ℚ) := fun v i => (v i : ℚ)
  /-- Step 1: a maximal linearly independent subfamily of the image of $S$ in
  $\mathbb Q^I$; it is finite. -/
  obtain ⟨B, hBS, hspan, hli⟩ := exists_linearIndependent ℚ (cast '' S)
  have : Finite B := hli.setFinite.to_subtype
  let e : B ≃ Fin (Nat.card B) := Finite.equivFin B
  have hmem : ∀ h : Fin (Nat.card B), ∃ v ∈ S, cast v = (e.symm h).1 := fun h =>
    hBS (e.symm h).2
  choose bz hbzS hbz using hmem
  have hliw : LinearIndependent ℚ (fun h : Fin (Nat.card B) => cast (bz h)) := by
    have h1 := hli.comp e.symm e.symm.injective
    have h2 : (fun h : Fin (Nat.card B) => cast (bz h)) = (Subtype.val ∘ e.symm) := by
      funext h
      exact hbz h
    rw [h2]
    exact h1
  /-- Step 2: the matrix $W$ with rows $b_h$ has independent rows, so its columns span
  $\mathbb Q^r$; a basis among the columns gives the row indices. -/
  let W : Matrix (Fin (Nat.card B)) ι ℚ := Matrix.of fun h i => cast (bz h) i
  have hsurj : Function.Surjective W.mulVec :=
    LinearIndependent.mulVec_surjective (M := W) hliw
  have hcolspan : Submodule.span ℚ (Set.range W.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.mpr hsurj
  obtain ⟨c, hcS, hcspan, hcli⟩ := exists_linearIndependent ℚ (Set.range W.col)
  have : Finite c := hcli.setFinite.to_subtype
  have := Fintype.ofFinite c
  let bas : Module.Basis c ℚ (Fin (Nat.card B) → ℚ) :=
    Module.Basis.mk hcli (by rw [Subtype.range_coe, hcspan, hcolspan])
  have hcard : Fintype.card c = Nat.card B := by
    have h1 := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e2 : Fin (Nat.card B) ≃ c := (Fintype.equivFinOfCardEq hcard).symm
  have hrow : ∀ k : Fin (Nat.card B), ∃ i : ι, W.col i = (e2 k).1 := fun k => hcS (e2 k).2
  choose row hrowk using hrow
  refine ⟨Nat.card B, bz, row, hbzS, ?_, ?_⟩
  · /-- Step 3: the selected square matrix has independent rows over $\mathbb Q$, hence a
    nonzero determinant. -/
    have hli2 : LinearIndependent ℚ (fun k : Fin (Nat.card B) => W.col (row k)) := by
      have h1 := hcli.comp e2 e2.injective
      have h2 : (fun k : Fin (Nat.card B) => W.col (row k)) = (Subtype.val ∘ e2) := by
        funext k
        exact hrowk k
      rw [h2]
      exact h1
    have hunit : IsUnit ((Matrix.of fun k h => bz h (row k) :
        Matrix (Fin (Nat.card B)) (Fin (Nat.card B)) ℤ).map (Int.cast : ℤ → ℚ)) := by
      rw [← Matrix.linearIndependent_row_iff_isUnit]
      exact hli2
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [← Int.cast_det] at hdet
    intro h0
    rw [h0] at hdet
    simp at hdet
  · /-- Step 4: the span of the subfamily is the span of the image of $S$. -/
    intro v hv
    have hvs : cast v ∈ Submodule.span ℚ (cast '' S) := Submodule.subset_span ⟨v, hv, rfl⟩
    rw [← hspan] at hvs
    have hrange : (Set.range fun h : Fin (Nat.card B) => cast (bz h)) = B := by
      ext w
      constructor
      · rintro ⟨h, rfl⟩
        change cast (bz h) ∈ B
        rw [hbz h]
        exact (e.symm h).2
      · intro hw
        refine ⟨e ⟨w, hw⟩, ?_⟩
        change cast (bz (e ⟨w, hw⟩)) = w
        rw [hbz, Equiv.symm_apply_apply]
    have hgoal : (Set.range fun (h : Fin (Nat.card B)) (i : ι) => (bz h i : ℚ)) = B := hrange
    rw [hgoal]
    exact hvs

/-! ## Leibniz bounds -/

@[blueprint "aux:bp-ff-abs-det-le"
  (statement := /-- \textbf{Leibniz bound.} If all entries of $C\in\mathbb Z^{n\times n}$
    satisfy $|C_{kh}|\le V$ then $|\det C|\le n!\,V^n$. (Mathlib's
    \texttt{Matrix.det\_le}.) -/)]
theorem abs_det_le {n : Type*} [Fintype n] [DecidableEq n] (C : Matrix n n ℤ) {V : ℤ}
    (hC : ∀ k h, |C k h| ≤ V) :
    |C.det| ≤ (Fintype.card n).factorial * V ^ Fintype.card n := by
  have := Matrix.det_le (A := C) (abv := AbsoluteValue.abs) (x := V) hC
  simpa [nsmul_eq_mul] using this

@[blueprint "aux:bp-ff-abs-adjugate-le"
  (statement := /-- If all entries of $C\in\mathbb Z^{r\times r}$ satisfy $|C_{kh}|\le V$
    then every entry of the adjugate satisfies
    $|\operatorname{adj}(C)_{ab}|\le(r-1)!\,V^{r-1}$ (it is a signed minor of order $r-1$). -/)]
theorem abs_adjugate_le {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) {V : ℤ}
    (hC : ∀ k h, |C k h| ≤ V) (a b : Fin r) :
    |C.adjugate a b| ≤ (r - 1).factorial * V ^ (r - 1) := by
  cases r with
  | zero => exact a.elim0
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]
    have := abs_det_le (C.submatrix b.succAbove a.succAbove) (V := V) (fun k h => hC _ _)
    simpa using this

@[blueprint "aux:bp-ff-abs-cramer-le"
  (statement := /-- If all entries of $C\in\mathbb Z^{r\times r}$ and of $w\in\mathbb Z^r$ are
    bounded by $V$ in absolute value then $|(\operatorname{adj}(C)\,w)_a|\le r!\,V^r$
    (Cramer: the entry is the determinant of $C$ with column $a$ replaced by $w$). -/)]
theorem abs_adjugate_mulVec_le {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) {V : ℤ}
    (hC : ∀ k h, |C k h| ≤ V) (w : Fin r → ℤ) (hw : ∀ k, |w k| ≤ V) (a : Fin r) :
    |(C.adjugate *ᵥ w) a| ≤ r.factorial * V ^ r := by
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  have := abs_det_le (C.updateCol a w) (V := V) (fun k h => by
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hw k
    · exact hC k h)
  simpa using this

@[blueprint "aux:bp-ff-hadamard"
  (statement := /-- \textbf{Hadamard's inequality} for integer matrices: for
    $C\in\mathbb Z^{n\times n}$, $(\det C)^2\le\prod_{h<n}\sum_{k<n}C_{kh}^2$ (the product of
    the squared Euclidean norms of the columns). Transferred from Mathlib's bound for the
    volume form of an oriented Euclidean space. -/)]
theorem det_sq_le_prod_sum_sq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) :
    C.det ^ 2 ≤ ∏ h, ∑ k, C k h ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Fact (Module.finrank ℝ E = n) := ⟨finrank_euclideanSpace_fin⟩
  let b : OrthonormalBasis (Fin n) ℝ E := EuclideanSpace.basisFun (Fin n) ℝ
  let o : Orientation ℝ E (Fin n) := b.toBasis.orientation
  let v : Fin n → E := fun h => WithLp.toLp 2 (fun k => (C k h : ℝ))
  have h1 : |o.volumeForm v| ≤ ∏ h, ‖v h‖ := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b v] at h1
  have h2 : b.toBasis.det v = ((C.det : ℤ) : ℝ) := by
    rw [Module.Basis.det_apply, Int.cast_det]
    congr 1
  rw [h2] at h1
  have h3 : ((C.det : ℤ) : ℝ) ^ 2 ≤ ∏ h, ‖v h‖ ^ 2 := by
    rw [← sq_abs, Finset.prod_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : ∀ h, ‖v h‖ ^ 2 = ((∑ k, C k h ^ 2 : ℤ) : ℝ) := by
    intro h
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v]
  simp_rw [h4] at h3
  exact_mod_cast h3

@[blueprint "aux:bp-ff-leibniz-bits"
  (statement := /-- The Leibniz bound in bits: for $r,m,w\in\mathbb N$,
    $r!\,\bigl((2^w-1)^m\bigr)^r\le2^{\,r(\beta(r)+mw)}$, where $\beta(r)$ is the number of
    binary digits of $r$. -/)]
theorem factorial_mul_pow_le_two_pow (r m w : ℕ) :
    (r.factorial : ℤ) * (((2 : ℤ) ^ w - 1) ^ m) ^ r ≤ 2 ^ (r * (r.size + m * w)) := by
  have h0 : (0 : ℤ) ≤ 2 ^ w - 1 := by
    have : (1 : ℤ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
    linarith
  have h1 : (r.factorial : ℤ) ≤ (2 : ℤ) ^ (r * r.size) := by
    have ha : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
    have hb : r ^ r ≤ (2 ^ r.size) ^ r := Nat.pow_le_pow_left (Nat.lt_size_self r).le r
    have hc : r.factorial ≤ 2 ^ (r * r.size) := by
      rw [mul_comm, pow_mul]
      exact ha.trans hb
    exact_mod_cast hc
  have h2 : (((2 : ℤ) ^ w - 1) ^ m) ^ r ≤ 2 ^ (r * (m * w)) := by
    calc (((2 : ℤ) ^ w - 1) ^ m) ^ r ≤ ((2 ^ w) ^ m) ^ r :=
          pow_le_pow_left₀ (pow_nonneg h0 m) (pow_le_pow_left₀ h0 (by linarith) m) r
      _ = 2 ^ (r * (m * w)) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
  calc (r.factorial : ℤ) * (((2 : ℤ) ^ w - 1) ^ m) ^ r
      ≤ 2 ^ (r * r.size) * 2 ^ (r * (m * w)) :=
        mul_le_mul h1 h2 (pow_nonneg (pow_nonneg h0 _) _) (by positivity)
    _ = 2 ^ (r * (r.size + m * w)) := by
        rw [← pow_add]
        congr 1
        ring

end TC0SubExp.FractionFree
