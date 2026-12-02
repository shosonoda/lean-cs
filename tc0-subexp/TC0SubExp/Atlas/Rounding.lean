import TC0SubExp.Atlas.Defs

/-!
# Atlas: the weighted rounding lemma (companion Lemma 6.1)

For a nonnegative rational matrix `A : R → C → ℚ` whose column sums are at most `d`:

* `exists_two_coloring` (`atlas:lem-6-1`): there is a two-colouring `ψ : C → Bool` of the
  columns such that, in every row, the load of each colour differs from half the row sum by at
  most `d`;
* `exists_coloring` (`atlas:lem-6-1-pow`): for every `Q` there is a colouring
  `χ : C → (Fin Q → Bool)` with `2 ^ Q` colours such that the load of each colour differs from
  `2⁻Q` times the row sum by at most `d * (2 - 2 / 2 ^ Q)`, which is `< 2 * d` if `0 < d`.

The hypothesis `0 ≤ d` is needed (it is implicit in the companion): without columns the column
sum condition is empty and the conclusion `|0 - 0| ≤ d` fails for `d < 0`.

Proof of the two-colouring (the companion's iterative rounding, organised as an induction on
the number of fractional coordinates plus the number of retained rows, `rounding_aux`): for a
point `x ∈ [0,1]^C` and a set `S` of retained rows there is a `0/1` point `y`, equal to `x` on
the non-fractional coordinates, with `|∑ j, A i j * (y j - x j)| ≤ d` for every `i ∈ S`.
If there are fewer retained rows than fractional coordinates, move `x` along a kernel vector of
the retained rows supported on the fractional coordinates until a coordinate reaches `0` or
`1`; otherwise some retained row has weight at most `d` on the fractional coordinates, and it is
dropped. (The companion compares the number of fractional coordinates with the rank of the
retained rows; comparing with their number is enough.) The polynomial running time claimed in
the companion is not formalized.
-/

set_option linter.dupNamespace false

namespace TC0SubExp.Atlas

open Finset

/-! ## Scalar facts -/

-- HINT: unfold `wallTime` and split on `0 < v` (`split_ifs with h`). In the first case use
-- `div_pos` with `sub_pos.mpr hx1`; in the second `v < 0` follows from `hv` and `not_lt.mp h`
-- (`lt_of_le_of_ne`), and `div_pos hx0 (neg_pos.mpr _)` closes the goal.
@[blueprint "aux:atlas-wall-time-pos"
  (statement := /-- If $0<x<1$ and $v\neq0$ then the wall time of $(x,v)$ is positive. -/)]
lemma wallTime_pos (x v : ℚ) (hx0 : 0 < x) (hx1 : x < 1) (hv : v ≠ 0) : 0 < wallTime x v := by
  unfold wallTime
  split_ifs with h
  · exact div_pos (sub_pos.mpr hx1) h
  · have hvneg : v < 0 := lt_of_le_of_ne (not_lt.mp h) hv
    exact div_pos hx0 (neg_pos.mpr hvneg)

-- HINT: unfold `wallTime` and split on `0 < v`. If `0 < v` the right alternative holds:
-- `x + (1 - x) / v * v = 1` by `div_mul_cancel₀` (or `field_simp` then `ring`). Otherwise the
-- left alternative holds: `x + x / (-v) * v = 0` by `field_simp` (use `hv`) and `ring`.
@[blueprint "aux:atlas-wall-time-hit"
  (statement := /-- If $v\neq0$ and $t$ is the wall time of $(x,v)$ then $x+tv\in\{0,1\}$. -/)]
lemma wallTime_hit (x v : ℚ) (hv : v ≠ 0) :
    x + wallTime x v * v = 0 ∨ x + wallTime x v * v = 1 := by
  unfold wallTime
  split_ifs with h
  · right
    rw [div_mul_cancel₀ _ hv]
    ring
  · left
    field_simp
    ring

-- HINT: unfold `wallTime` at `ht` and split on `0 < v`. If `0 < v`: `ht` gives `t * v ≤ 1 - x`
-- (`(le_div_iff₀ h).mp ht`), and `0 ≤ t * v` by `mul_nonneg`; conclude with `linarith`.
-- Otherwise `v < 0`: `ht` gives `t * (-v) ≤ x` (`(le_div_iff₀ (neg_pos.mpr _)).mp ht`) and
-- `t * v ≤ 0` (`mul_nonpos_of_nonneg_of_nonpos`); conclude with `linarith`/`nlinarith`.
@[blueprint "aux:atlas-wall-time-safe"
  (statement := /-- If $0\le x\le1$, $v\neq0$ and $0\le t\le$ the wall time of $(x,v)$, then
    $0\le x+tv\le1$. -/)]
lemma mem_unit_of_le_wallTime (x v t : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hv : v ≠ 0)
    (ht0 : 0 ≤ t) (ht : t ≤ wallTime x v) : 0 ≤ x + t * v ∧ x + t * v ≤ 1 := by
  unfold wallTime at ht
  split_ifs at ht with h
  · have h1 : t * v ≤ 1 - x := by
      rw [le_div_iff₀ h] at ht
      linarith
    have h2 : 0 ≤ t * v := mul_nonneg ht0 (le_of_lt h)
    constructor <;> linarith
  · have hvneg : v < 0 := by
      rcases lt_or_gt_of_ne hv with h' | h'
      · exact h'
      · exact absurd h' h
    have h1 : t * (-v) ≤ x := by
      rw [le_div_iff₀ (neg_pos.mpr hvneg)] at ht
      linarith
    have h2 : t * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_lt hvneg)
    constructor <;> linarith

-- HINT: `rw [abs_mul, abs_of_nonneg ha]`, then `|y - x| ≤ 1` (`abs_le.mpr`, cases on `hy`,
-- `linarith`), and `mul_le_of_le_one_right ha`.
@[blueprint "aux:atlas-abs-mul-sub-le"
  (statement := /-- If $a\ge0$, $0\le x\le1$ and $y\in\{0,1\}$ then $|a(y-x)|\le a$. -/)]
lemma abs_mul_sub_le (a x y : ℚ) (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : y = 0 ∨ y = 1) : |a * (y - x)| ≤ a := by
  rw [abs_mul, abs_of_nonneg ha]
  have h1 : |y - x| ≤ 1 := by
    rcases hy with rfl | rfl
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  calc a * |y - x| ≤ a * 1 := mul_le_mul_of_nonneg_left h1 ha
    _ = a := mul_one a

-- HINT: `x - T / 2 ^ (Q + 1) = (x - y / 2) + (y - T / 2 ^ Q) / 2` (by `pow_succ`,
-- `field_simp`, `ring`), so by `abs_add_le` and `abs_div` the left side is at most
-- `d + d * (2 - 2 / 2 ^ Q) / 2`, which equals the right side (`pow_succ`, `field_simp`, `ring`).
-- No sign condition on `d` is needed.
@[blueprint "aux:atlas-halving-step"
  (statement := /-- If $|x-y/2|\le d$ and $|y-T/2^Q|\le d(2-2/2^Q)$ then
    $|x-T/2^{Q+1}|\le d(2-2/2^{Q+1})$. -/)]
lemma abs_sub_le_halving_step (x y T d : ℚ) (Q : ℕ) (h1 : |x - y / 2| ≤ d)
    (h2 : |y - T / 2 ^ Q| ≤ d * (2 - 2 / 2 ^ Q)) :
    |x - T / 2 ^ (Q + 1)| ≤ d * (2 - 2 / 2 ^ (Q + 1)) := by
  have hx : x - T / 2 ^ (Q + 1) = (x - y / 2) + (y - T / 2 ^ Q) / 2 := by
    have h2Q : (2 : ℚ) ^ (Q + 1) = 2 ^ Q * 2 := by rw [pow_succ]
    rw [h2Q]
    have h2Q0 : (2 : ℚ) ^ Q ≠ 0 := by positivity
    field_simp
    ring
  rw [hx]
  have h3 : |(y - T / 2 ^ Q) / 2| = |y - T / 2 ^ Q| / 2 := by
    rw [abs_div]
    norm_num
  calc |(x - y / 2) + (y - T / 2 ^ Q) / 2|
      ≤ |x - y / 2| + |(y - T / 2 ^ Q) / 2| := abs_add_le _ _
    _ = |x - y / 2| + |y - T / 2 ^ Q| / 2 := by rw [h3]
    _ ≤ d + d * (2 - 2 / 2 ^ Q) / 2 := by
        have h4 : |y - T / 2 ^ Q| / 2 ≤ d * (2 - 2 / 2 ^ Q) / 2 := by
          rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 2)]
          exact h2
        linarith
    _ = d * (2 - 2 / 2 ^ (Q + 1)) := by
        have h2Q : (2 : ℚ) ^ (Q + 1) = 2 ^ Q * 2 := by rw [pow_succ]
        rw [h2Q]
        have h2Q0 : (2 : ℚ) ^ Q ≠ 0 := by positivity
        field_simp
        ring

/-! ## The fractional set -/

section Frac

variable {C : Type*} [Fintype C]

@[blueprint "aux:atlas-mem-frac-set"
  (statement := /-- $j$ is a fractional coordinate of $x$ iff $0<x_j<1$. -/)]
lemma mem_fracSet (x : C → ℚ) (j : C) : j ∈ fracSet x ↔ 0 < x j ∧ x j < 1 := by
  simp [fracSet]

-- HINT: `rw [mem_fracSet] at hj`, `push_neg at hj` (or `not_and_or`), then compare with
-- `(hx j).1`, `(hx j).2`: if `x j ≤ 0` then `x j = 0` (`le_antisymm`); if `1 ≤ x j` then
-- `x j = 1`. `rcases (hx j).1.eq_or_lt` is a convenient case split.
@[blueprint "aux:atlas-not-frac"
  (statement := /-- A coordinate of a point of $[0,1]^C$ which is not fractional is $0$ or
    $1$. -/)]
lemma eq_zero_or_one_of_not_mem_fracSet (x : C → ℚ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (j : C)
    (hj : j ∉ fracSet x) : x j = 0 ∨ x j = 1 := by
  rw [mem_fracSet] at hj
  simp only [not_and_or, not_lt] at hj
  rcases hj with hle | hge
  · left
    exact le_antisymm hle (hx j).1
  · right
    exact le_antisymm (hx j).2 hge

-- HINT: use `Finset.ssubset_iff_of_subset` with the witness `j₀` (it is in `fracSet x` and,
-- by `h₀` and `mem_fracSet`, not in `fracSet y`). Inclusion: if `j ∈ fracSet y` and
-- `j ∉ fracSet x` then `y j = x j` by `hxy`, so `j ∈ fracSet x` by `mem_fracSet`, contradiction.
@[blueprint "aux:atlas-frac-ssubset"
  (statement := /-- If $y$ agrees with $x$ outside the fractional coordinates of $x$ and some
    fractional coordinate $j_0$ of $x$ has $y_{j_0}\in\{0,1\}$, then the set of the fractional
    coordinates of $y$ is a proper subset of that of $x$. -/)]
lemma fracSet_ssubset (x y : C → ℚ) (hxy : ∀ j, j ∉ fracSet x → y j = x j) (j₀ : C)
    (hj₀ : j₀ ∈ fracSet x) (h₀ : y j₀ = 0 ∨ y j₀ = 1) : fracSet y ⊂ fracSet x := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro j hj
    rw [mem_fracSet] at hj ⊢
    by_contra hcon
    have hnotmem : j ∉ fracSet x := by
      rw [mem_fracSet]; exact hcon
    have hyx : y j = x j := hxy j hnotmem
    rw [hyx] at hj
    exact hcon hj
  · intro heq
    have hmem : j₀ ∈ fracSet y := heq ▸ hj₀
    rw [mem_fracSet] at hmem
    rcases h₀ with h | h <;> linarith [hmem.1, hmem.2]

@[blueprint "aux:atlas-exists-move"
  (statement := /-- Let $x\in[0,1]^C$ and let $v\neq0$ be supported on the fractional
    coordinates of $x$. Then there is $t\in\mathbb Q$ such that $x+tv\in[0,1]^C$ and some
    fractional coordinate $j$ of $x$ has $x_j+tv_j\in\{0,1\}$. -/)]
theorem exists_move (x v : C → ℚ) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (hv : ∃ j, v j ≠ 0)
    (hsupp : ∀ j, j ∉ fracSet x → v j = 0) :
    ∃ t : ℚ, (∀ j, 0 ≤ x j + t * v j ∧ x j + t * v j ≤ 1) ∧
      ∃ j ∈ fracSet x, x j + t * v j = 0 ∨ x j + t * v j = 1 := by
  classical
  /- Step 1: among the moving coordinates take one, `j₀`, with the least wall time. -/
  obtain ⟨j₁, hj₁⟩ := hv
  have hT : (univ.filter fun j => v j ≠ 0).Nonempty := ⟨j₁, by simp [hj₁]⟩
  obtain ⟨j₀, hj₀, hmin⟩ :=
    Finset.exists_min_image _ (fun j => wallTime (x j) (v j)) hT
  have hv₀ : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
  have hF₀ : j₀ ∈ fracSet x := by
    by_contra h
    exact hv₀ (hsupp j₀ h)
  have hfr : 0 < x j₀ ∧ x j₀ < 1 := (mem_fracSet x j₀).mp hF₀
  /- Step 2: move for that time; no coordinate leaves `[0,1]` and `j₀` reaches a wall. -/
  refine ⟨wallTime (x j₀) (v j₀), fun j => ?_, j₀, hF₀, wallTime_hit _ _ hv₀⟩
  by_cases hvj : v j = 0
  · simpa [hvj] using hx j
  · exact mem_unit_of_le_wallTime _ _ _ (hx j).1 (hx j).2 hvj
      (wallTime_pos _ _ hfr.1 hfr.2 hv₀).le (hmin j (by simp [hvj]))

-- HINT: `Finset.abs_sum_le_sum_abs`, then bound the sum of `|a j * (y j - x j)|`: the terms
-- with `j ∉ fracSet x` are `0` (`hxy`, `sub_self`), so the sum over `univ` equals the sum over
-- `fracSet x` (`Finset.sum_subset (Finset.subset_univ _)` used right to left), and
-- `Finset.sum_le_sum` with `abs_mul_sub_le` finishes.
@[blueprint "aux:atlas-dropped-row"
  (statement := /-- Let $a\ge0$ be a row, $x\in[0,1]^C$, and let $y\in\{0,1\}^C$ agree with
    $x$ outside the set $F$ of the fractional coordinates of $x$. Then
    $\big|\sum_j a_j(y_j-x_j)\big|\le\sum_{j\in F}a_j$. -/)]
lemma abs_sum_mul_sub_le (a x y : C → ℚ) (ha : ∀ j, 0 ≤ a j) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    (hy : ∀ j, y j = 0 ∨ y j = 1) (hxy : ∀ j, j ∉ fracSet x → y j = x j) :
    |∑ j, a j * (y j - x j)| ≤ ∑ j ∈ fracSet x, a j := by
  classical
  calc |∑ j, a j * (y j - x j)| ≤ ∑ j, |a j * (y j - x j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ fracSet x, |a j * (y j - x j)| := by
        rw [← Finset.sum_subset (Finset.subset_univ (fracSet x))]
        intro j _ hj
        rw [hxy j hj, sub_self, mul_zero, abs_zero]
    _ ≤ ∑ j ∈ fracSet x, a j := by
        apply Finset.sum_le_sum
        intro j _
        exact abs_mul_sub_le (a j) (x j) (y j) (ha j) (hx j).1 (hx j).2 (hy j)

end Frac

/-! ## Linear algebra and averaging -/

section Matrix

variable {R C : Type*}

-- HINT: `LinearMap.ker_ne_bot_of_finrank_lt` for `Matrix.mulVecLin (Matrix.of B)`, the two
-- `finrank`s being the cardinalities by `Module.finrank_fintype_fun_eq_card`. Then
-- `Submodule.exists_mem_ne_zero_of_ne_bot` gives `w ≠ 0` in the kernel (`Function.ne_iff` for a
-- nonzero coordinate; `LinearMap.mem_ker`, `Matrix.mulVecLin_apply`, `congrFun`, `Matrix.mulVec`).
@[blueprint "aux:atlas-kernel-types"
  (statement := /-- A rational matrix with fewer rows than columns has a nonzero kernel
    vector: if $|m|<|n|$ and $B\in\mathbb Q^{m\times n}$, there is $w\in\mathbb Q^n$, $w\neq0$,
    with $\sum_jB_{ij}w_j=0$ for every $i$. -/)]
lemma exists_ne_zero_sum_mul_eq_zero {m n : Type*} [Fintype m] [Fintype n] (B : m → n → ℚ)
    (h : Fintype.card m < Fintype.card n) :
    ∃ w : n → ℚ, (∃ j, w j ≠ 0) ∧ ∀ i, ∑ j, B i j * w j = 0 := by
  classical
  have hker : LinearMap.ker (Matrix.mulVecLin (Matrix.of B)) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact_mod_cast h
  obtain ⟨w, hwmem, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨w, ?_, ?_⟩
  · rw [Function.ne_iff] at hwne
    exact hwne
  · intro i
    have h0 : (Matrix.mulVecLin (Matrix.of B)) w = 0 := hwmem
    have := congrFun h0 i
    rwa [Matrix.mulVecLin_apply, Matrix.mulVec] at this

-- HINT: `classical`; apply `exists_ne_zero_sum_mul_eq_zero` to `fun (i : S) (j : F) => A i j`
-- (`Fintype.card_coe`), getting `w : F → ℚ`; take `v j := if hj : j ∈ F then w ⟨j, hj⟩ else 0`.
-- Sums: `∑ j, A i j * v j = ∑ j ∈ F, A i j * v j` (`Finset.sum_subset`, terms off `F` vanish)
-- and `∑ j ∈ F, f j = ∑ j : F, f j` (`Finset.sum_coe_sort` or `Finset.sum_attach`), then `simp`.
@[blueprint "aux:atlas-kernel-vector"
  (statement := /-- If a set $S$ of rows has fewer elements than a set $F$ of columns, there
    is a vector $v\in\mathbb Q^C$, $v\neq0$, supported on $F$, with $\sum_jA_{ij}v_j=0$ for
    every $i\in S$. -/)]
lemma exists_kernel_vector [Fintype C] (A : R → C → ℚ) (S : Finset R) (F : Finset C)
    (h : S.card < F.card) :
    ∃ v : C → ℚ, (∃ j, v j ≠ 0) ∧ (∀ j, j ∉ F → v j = 0) ∧ ∀ i ∈ S, ∑ j, A i j * v j = 0 := by
  classical
  obtain ⟨w, hwne, hw⟩ := exists_ne_zero_sum_mul_eq_zero (fun (i : S) (j : F) => A i j)
    (by rw [Fintype.card_coe, Fintype.card_coe]; exact h)
  refine ⟨fun j => if hj : j ∈ F then w ⟨j, hj⟩ else 0, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hwne
    exact ⟨j, by simp [hj]⟩
  · intro j hj
    simp [hj]
  · intro i hi
    have h1 : ∑ j, A i j * (if hj : j ∈ F then w ⟨j, hj⟩ else 0)
        = ∑ j ∈ F, A i j * (if hj : j ∈ F then w ⟨j, hj⟩ else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      intro j _ hj
      simp [hj]
    rw [h1]
    have h2 : ∑ j ∈ F, A i j * (if hj : j ∈ F then w ⟨j, hj⟩ else 0)
        = ∑ j : F, A i j * w j := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro j _
      simp
    rw [h2]
    exact hw ⟨i, hi⟩

-- HINT: `rw [Finset.sum_comm]`; for every `j`, `∑ i ∈ S, A i j ≤ ∑ i, A i j ≤ d`
-- (`Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)` with `hA`, then `hd j`);
-- `Finset.sum_le_card_nsmul` and `nsmul_eq_mul` finish.
@[blueprint "aux:atlas-weight-count"
  (statement := /-- If $A\ge0$ has all column sums at most $d$, then for every set $S$ of rows
    and every set $F$ of columns $\sum_{i\in S}\sum_{j\in F}A_{ij}\le|F|\,d$. -/)]
lemma sum_sum_le_card_mul [Fintype R] (A : R → C → ℚ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ)
    (hd : ∀ j, ∑ i, A i j ≤ d) (S : Finset R) (F : Finset C) :
    ∑ i ∈ S, ∑ j ∈ F, A i j ≤ F.card * d := by
  rw [Finset.sum_comm]
  calc ∑ j ∈ F, ∑ i ∈ S, A i j
      ≤ ∑ j ∈ F, ∑ i, A i j := by
        apply Finset.sum_le_sum
        intro j _
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun i _ _ => hA i j)
    _ ≤ ∑ j ∈ F, d := by
        apply Finset.sum_le_sum
        intro j _
        exact hd j
    _ = F.card * d := by
        rw [Finset.sum_const, nsmul_eq_mul]

-- HINT: `Finset.exists_le_of_sum_le hS` applied to `f := w` and `g := fun _ => d`; the sum of
-- the constant is `S.card * d` by `Finset.sum_const` and `nsmul_eq_mul`.
@[blueprint "aux:atlas-averaging"
  (statement := /-- If $S\neq\emptyset$ and $\sum_{i\in S}w_i\le|S|\,d$ then $w_i\le d$ for
    some $i\in S$. -/)]
lemma exists_le_of_sum_le_card_mul (S : Finset R) (w : R → ℚ) (d : ℚ) (hS : S.Nonempty)
    (h : ∑ i ∈ S, w i ≤ S.card * d) : ∃ i ∈ S, w i ≤ d := by
  classical
  by_contra hcon
  push Not at hcon
  have hle : S.card * d < ∑ i ∈ S, w i := by
    have : ∀ i ∈ S, d < w i := hcon
    calc S.card * d = ∑ _i ∈ S, d := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ i ∈ S, w i := Finset.sum_lt_sum_of_nonempty hS this
  linarith

@[blueprint "aux:atlas-light-row"
  (statement := /-- Let $A\ge0$ have all column sums at most $d$. If a nonempty set $S$ of
    rows has at least as many elements as a nonempty set $F$ of columns, some row $i\in S$
    has weight $\sum_{j\in F}A_{ij}\le d$ on $F$. -/)]
theorem exists_light_row [Fintype R] (A : R → C → ℚ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ)
    (hd : ∀ j, ∑ i, A i j ≤ d) (S : Finset R) (F : Finset C) (hS : S.Nonempty)
    (hF : F.Nonempty) (hFS : F.card ≤ S.card) : ∃ i ∈ S, ∑ j ∈ F, A i j ≤ d := by
  /- Step 1: `d ≥ 0`, because some column exists. -/
  obtain ⟨j, -⟩ := hF
  have hd0 : 0 ≤ d := (Finset.sum_nonneg fun i _ => hA i j).trans (hd j)
  /- Step 2: the total weight of `S` on `F` is at most `|F| d ≤ |S| d`; average. -/
  have h1 := sum_sum_le_card_mul A hA d hd S F
  have h2 : (F.card : ℚ) * d ≤ S.card * d :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hFS) hd0
  exact exists_le_of_sum_le_card_mul S (fun i => ∑ j ∈ F, A i j) d hS (h1.trans h2)

/-! ## Iterative rounding -/

@[blueprint "aux:atlas-rounding-aux"
  (statement := /-- Let $A\in\mathbb Q_{\ge0}^{R\times C}$ have all column sums at most
    $d\ge0$. For every $x\in[0,1]^C$ and every set $S$ of rows there is $y\in\{0,1\}^C$ which
    agrees with $x$ outside the fractional coordinates of $x$ and satisfies
    $\big|\sum_jA_{ij}(y_j-x_j)\big|\le d$ for every $i\in S$. -/)]
theorem rounding_aux [Fintype R] [Fintype C] (A : R → C → ℚ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ)
    (hd0 : 0 ≤ d)
    (hd : ∀ j, ∑ i, A i j ≤ d) :
    ∀ (n : ℕ) (x : C → ℚ) (S : Finset R), (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      (fracSet x).card + S.card ≤ n →
      ∃ y : C → ℚ, (∀ j, y j = 0 ∨ y j = 1) ∧ (∀ j, j ∉ fracSet x → y j = x j) ∧
        ∀ i ∈ S, |∑ j, A i j * (y j - x j)| ≤ d := by
  classical
  /- Induction on a bound `n` for the number of fractional coordinates plus the number of
  retained rows. -/
  intro n
  induction n with
  | zero =>
    intro x S hx hn
    have hF : fracSet x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨x, fun j => eq_zero_or_one_of_not_mem_fracSet x hx j (by simp [hF]),
      fun _ _ => rfl, fun i hi => ?_⟩
    simp [hS] at hi
  | succ n ih =>
    intro x S hx hn
    by_cases hF : fracSet x = ∅
    · /- Case 1: no fractional coordinate; `y = x`. -/
      refine ⟨x, fun j => eq_zero_or_one_of_not_mem_fracSet x hx j (by simp [hF]),
        fun _ _ => rfl, fun i _ => ?_⟩
      simpa using hd0
    · have hFne : (fracSet x).Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
      by_cases hlt : S.card < (fracSet x).card
      · /- Case 2: fewer retained rows than fractional coordinates. Move along a kernel
        vector until a coordinate reaches `0` or `1`; the retained row sums do not change. -/
        obtain ⟨v, hv, hsupp, hker⟩ := exists_kernel_vector A S (fracSet x) hlt
        obtain ⟨t, ht, j₀, hj₀, hhit⟩ := exists_move x v hx hv hsupp
        have hx₁' : ∀ j, j ∉ fracSet x → x j + t * v j = x j := fun j hj => by
          simp [hsupp j hj]
        have hss : fracSet (fun j => x j + t * v j) ⊂ fracSet x :=
          fracSet_ssubset x (fun j => x j + t * v j) hx₁' j₀ hj₀ hhit
        have hcard : (fracSet fun j => x j + t * v j).card + S.card ≤ n := by
          have := Finset.card_lt_card hss
          omega
        obtain ⟨y, hy01, hyx, hyS⟩ := ih (fun j => x j + t * v j) S ht hcard
        refine ⟨y, hy01, fun j hj => ?_, fun i hi => ?_⟩
        · rw [hyx j (fun h => hj (hss.subset h)), hx₁' j hj]
        · have e : ∑ j, A i j * (y j - x j)
              = ∑ j, A i j * (y j - (x j + t * v j)) + t * ∑ j, A i j * v j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [e, hker i hi, mul_zero, add_zero]
          exact hyS i hi
      · /- Case 3: at least as many retained rows as fractional coordinates. Some retained
        row has weight at most `d` on the fractional coordinates; drop it. Whatever happens to
        the fractional coordinates later, its error stays at most `d`. -/
        have hle : (fracSet x).card ≤ S.card := not_lt.mp hlt
        have hSne : S.Nonempty :=
          Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hFne) hle)
        obtain ⟨i₀, hi₀, hlight⟩ := exists_light_row A hA d hd S (fracSet x) hSne hFne hle
        have hcard : (fracSet x).card + (S.erase i₀).card ≤ n := by
          rw [Finset.card_erase_of_mem hi₀]
          have := Finset.card_pos.mpr hSne
          omega
        obtain ⟨y, hy01, hyx, hyS⟩ := ih x (S.erase i₀) hx hcard
        refine ⟨y, hy01, hyx, fun i hi => ?_⟩
        by_cases hii : i = i₀
        · subst hii
          exact (abs_sum_mul_sub_le (A i) x y (hA i) hx hy01 hyx).trans hlight
        · exact hyS i (Finset.mem_erase.mpr ⟨hii, hi⟩)

@[blueprint "aux:atlas-integral-point"
  (statement := /-- Let $A\in\mathbb Q_{\ge0}^{R\times C}$ have all column sums at most
    $d\ge0$. There is $y\in\{0,1\}^C$ with $\big|\sum_jA_{ij}(y_j-\tfrac12)\big|\le d$ for
    every row $i$. -/)]
theorem exists_integral_point [Fintype R] [Fintype C] (A : R → C → ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (d : ℚ) (hd0 : 0 ≤ d) (hd : ∀ j, ∑ i, A i j ≤ d) :
    ∃ y : C → ℚ, (∀ j, y j = 0 ∨ y j = 1) ∧ ∀ i, |∑ j, A i j * (y j - 1 / 2)| ≤ d := by
  /- Start the rounding at `x ≡ 1/2` with all rows retained. -/
  obtain ⟨y, hy01, -, hy⟩ := rounding_aux A hA d hd0 hd _ (fun _ => (1 / 2 : ℚ)) univ
    (fun _ => by norm_num) le_rfl
  exact ⟨y, hy01, fun i => hy i (Finset.mem_univ i)⟩

end Matrix

/-! ## From `0/1` points to colourings -/

section Coloring

variable {R C : Type*} [Fintype C]

-- HINT: `simp only [decide_eq_true_eq]`, then `Finset.sum_filter`: the left side is
-- `∑ j, (if y j = 1 then a j else 0) - (∑ j, a j) / 2`. Rewrite `(∑ j, a j) / 2` with
-- `Finset.sum_div` and combine with `← Finset.sum_sub_distrib`; then `Finset.sum_congr rfl`
-- and, for every `j`, `rcases hy j with h | h <;> simp [h] <;> ring`.
@[blueprint "aux:atlas-colour-true"
  (statement := /-- For $y\in\{0,1\}^C$ and $a\in\mathbb Q^C$:
    $\sum_{j:\,y_j=1}a_j-\tfrac12\sum_ja_j=\sum_ja_j(y_j-\tfrac12)$. -/)]
lemma sum_filter_true_sub_half (a y : C → ℚ) (hy : ∀ j, y j = 0 ∨ y j = 1) :
    ∑ j with decide (y j = 1) = true, a j - (∑ j, a j) / 2 = ∑ j, a j * (y j - 1 / 2) := by
  simp only [decide_eq_true_eq]
  rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hy j with h | h <;> simp [h] <;> ring

-- HINT: `simp only [decide_eq_false_iff_not]`, then `Finset.sum_filter`: the left side is
-- `∑ j, (if ¬ y j = 1 then a j else 0) - (∑ j, a j) / 2`. Rewrite with `Finset.sum_div`,
-- `← Finset.sum_sub_distrib`, `← Finset.sum_neg_distrib`; then `Finset.sum_congr rfl` and, for
-- every `j`, `rcases hy j with h | h <;> simp [h] <;> ring`.
@[blueprint "aux:atlas-colour-false"
  (statement := /-- For $y\in\{0,1\}^C$ and $a\in\mathbb Q^C$:
    $\sum_{j:\,y_j\neq1}a_j-\tfrac12\sum_ja_j=-\sum_ja_j(y_j-\tfrac12)$. -/)]
lemma sum_filter_false_sub_half (a y : C → ℚ) (hy : ∀ j, y j = 0 ∨ y j = 1) :
    ∑ j with decide (y j = 1) = false, a j - (∑ j, a j) / 2
      = -∑ j, a j * (y j - 1 / 2) := by
  simp only [decide_eq_false_iff_not]
  rw [Finset.sum_filter]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases hy j with h | h <;> simp [h] <;> ring

@[blueprint "atlas:lem-6-1"
  (statement := /-- \textbf{Weighted rounding, two colours} (companion Lemma 6.1). Let
    $A\in\mathbb Q_{\ge0}^{R\times C}$ be a nonnegative rational matrix with every column sum
    at most $d$ ($d\ge0$). There is a two-colouring $\psi:C\to\{0,1\}$ of the columns such
    that for every row $i$ and each colour $c$
    $$\Big|\sum_{j:\,\psi(j)=c}A_{ij}-\tfrac12\sum_jA_{ij}\Big|\le d .$$ -/)]
theorem exists_two_coloring [Fintype R] (A : R → C → ℚ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ)
    (hd0 : 0 ≤ d) (hd : ∀ j, ∑ i, A i j ≤ d) :
    ∃ ψ : C → Bool, ∀ i c, |∑ j with ψ j = c, A i j - (∑ j, A i j) / 2| ≤ d := by
  /- Step 1: a `0/1` point `y` with small row errors relative to the point `1/2`. -/
  obtain ⟨y, hy01, hy⟩ := exists_integral_point A hA d hd0 hd
  /- Step 2: colour a column by `y j = 1`; the two colour loads are `∑ A y` and
  `∑ A (1 - y)`. -/
  refine ⟨fun j => decide (y j = 1), fun i c => ?_⟩
  cases c
  · rw [sum_filter_false_sub_half (A i) y hy01, abs_neg]
    exact hy i
  · rw [sum_filter_true_sub_half (A i) y hy01]
    exact hy i

-- HINT: `rw [Fintype.sum_prod_type]`; the inner sum `∑ k, if χ j = k then A i j else 0` is
-- `A i j` by `Finset.sum_ite_eq` (with `Finset.mem_univ`); `simp` does both steps.
@[blueprint "aux:atlas-refined-colsum"
  (statement := /-- For a colouring $\chi:C\to X$ the matrix with rows $R\times X$ and
    entries $[\chi(j)=k]\,A_{ij}$ has the same column sums as $A$. -/)]
lemma sum_prod_indicator {R C X : Type*} [Fintype R] [Fintype X] [DecidableEq X]
    (A : R → C → ℚ) (χ : C → X) (j : C) :
    ∑ p : R × X, (if χ j = p.2 then A p.1 j else 0) = ∑ i, A i j := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq]

-- HINT: `rw [← Finset.sum_filter, Finset.filter_filter]`, then `Finset.sum_congr` after
-- `Finset.filter_congr`: for every `j`,
-- `Fin.cons (ψ j) (χ j) = k ↔ ψ j = k 0 ∧ χ j = Fin.tail k`. For `→` substitute and use
-- `Fin.cons_zero`, `Fin.tail_cons`; for `←` rewrite both and use `Fin.cons_self_tail`.
@[blueprint "aux:atlas-refined-class"
  (statement := /-- For $\psi:C\to\{0,1\}$, $\chi:C\to\{0,1\}^Q$ and
    $k\in\{0,1\}^{Q+1}$, the columns $j$ with $(\psi(j),\chi(j))=k$ are those with
    $\psi(j)=k_0$ and $\chi(j)=(k_1,\dots,k_Q)$:
    $$\sum_{j:\,(\psi(j),\chi(j))=k}a_j
      =\sum_{j:\,\psi(j)=k_0}[\chi(j)=\mathrm{tail}\,k]\,a_j .$$ -/)]
lemma sum_filter_cons (a : C → ℚ) (Q : ℕ) (ψ : C → Bool) (χ : C → (Fin Q → Bool))
    (k : Fin (Q + 1) → Bool) :
    ∑ j with (Fin.cons (ψ j) (χ j) : Fin (Q + 1) → Bool) = k, a j
      = ∑ j with ψ j = k 0, (if χ j = Fin.tail k then a j else 0) := by
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr (Finset.filter_congr ?_) fun j _ => rfl
  intro j _
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrFun h 0
      simpa using this
    · funext i
      have := congrFun h i.succ
      simpa [Fin.tail] using this
  · rintro ⟨h1, h2⟩
    funext i
    cases i using Fin.cases with
    | zero => simpa using h1
    | succ i => simpa [Fin.tail] using congrFun h2 i

-- HINT: `Fin 0 → Bool` is a subsingleton, so the filter is everything:
-- `Finset.filter_true_of_mem fun j _ => Subsingleton.elim _ _`.
@[blueprint "aux:atlas-one-colour"
  (statement := /-- With $Q=0$ there is one colour: the load of the colour is the row
    sum. -/)]
lemma sum_filter_fin_zero (a : C → ℚ) (χ : C → (Fin 0 → Bool)) (k : Fin 0 → Bool) :
    ∑ j with χ j = k, a j = ∑ j, a j := by
  rw [Finset.filter_true_of_mem]
  intro j _
  exact Subsingleton.elim _ _

@[blueprint "atlas:lem-6-1-pow"
  (statement := /-- \textbf{Weighted rounding, $2^Q$ colours} (companion Lemma 6.1,
    ``consequently''). Let $A\in\mathbb Q_{\ge0}^{R\times C}$ have every column sum at most
    $d$ ($d\ge0$). For every $Q$ there is a colouring $\chi:C\to\{0,1\}^Q$ of the columns such
    that for every row $i$ and every colour $k$
    $$\Big|\sum_{j:\,\chi(j)=k}A_{ij}-\frac1{2^Q}\sum_jA_{ij}\Big|
      \le d\Big(2-\frac{2}{2^Q}\Big)=d\big(1+\tfrac12+\dots+2^{-(Q-1)}\big),$$
    which is $<2d$ if $d>0$. -/)]
theorem exists_coloring [Fintype R] (A : R → C → ℚ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ)
    (hd0 : 0 ≤ d) (hd : ∀ j, ∑ i, A i j ≤ d) (Q : ℕ) :
    ∃ χ : C → (Fin Q → Bool),
      ∀ i k, |∑ j with χ j = k, A i j - (∑ j, A i j) / 2 ^ Q| ≤ d * (2 - 2 / 2 ^ Q) := by
  induction Q with
  | zero =>
    /- One colour: the error is `0`. -/
    refine ⟨fun _ _ => false, fun i k => ?_⟩
    rw [sum_filter_fin_zero]
    simp
  | succ Q ih =>
    /- Step 1: a colouring `χ` with `2 ^ Q` colours. -/
    obtain ⟨χ, hχ⟩ := ih
    /- Step 2: split all the classes of `χ` at once, by the two-colouring lemma applied to the
    matrix with rows `(i, k)` and entries `[χ j = k] A i j`; its column sums are those of
    `A`. -/
    have hB : ∀ (p : R × (Fin Q → Bool)) (j : C),
        0 ≤ (if χ j = p.2 then A p.1 j else 0) := fun p j => by
      split_ifs
      · exact hA _ _
      · exact le_rfl
    have hBd : ∀ j, ∑ p : R × (Fin Q → Bool), (if χ j = p.2 then A p.1 j else 0) ≤ d :=
      fun j => by
        rw [sum_prod_indicator A χ j]
        exact hd j
    obtain ⟨ψ, hψ⟩ := exists_two_coloring
      (fun (p : R × (Fin Q → Bool)) (j : C) => if χ j = p.2 then A p.1 j else 0) hB d hd0 hBd
    /- Step 3: the new colour of `j` is `(ψ j, χ j)`; the errors add up as `d + e_Q / 2`. -/
    refine ⟨fun j => Fin.cons (ψ j) (χ j), fun i k => ?_⟩
    have h1 := hψ (i, Fin.tail k) (k 0)
    have h2 := hχ i (Fin.tail k)
    have e : ∑ j, (if χ j = Fin.tail k then A i j else 0)
        = ∑ j with χ j = Fin.tail k, A i j := (Finset.sum_filter _ _).symm
    simp only [e] at h1
    rw [sum_filter_cons]
    exact abs_sub_le_halving_step _ _ _ d Q h1 h2

@[blueprint "aux:atlas-coloring-lt"
  (statement := /-- In the situation of the weighted rounding lemma with $d>0$, the $2^Q$
    colours can be chosen with all errors $<2d$ (the form stated in the companion). -/)]
theorem exists_coloring_lt [Fintype R] (A : R → C → ℚ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ)
    (hd0 : 0 < d) (hd : ∀ j, ∑ i, A i j ≤ d) (Q : ℕ) :
    ∃ χ : C → (Fin Q → Bool),
      ∀ i k, |∑ j with χ j = k, A i j - (∑ j, A i j) / 2 ^ Q| < 2 * d := by
  obtain ⟨χ, hχ⟩ := exists_coloring A hA d hd0.le hd Q
  refine ⟨χ, fun i k => lt_of_le_of_lt (hχ i k) ?_⟩
  have h : (0 : ℚ) < 2 / 2 ^ Q := by positivity
  nlinarith

end Coloring

end TC0SubExp.Atlas
