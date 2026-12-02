import TC0SubExp.BlockProduct.Basic
import TC0SubExp.ToMathlib.FractionFree

/-!
# Fraction-free prefix bases (`lem:basis`, semantic part)

For a block-product representation `F` and a prefix length `j`, a prefix basis
`B : F.PrefixBasis j` (`TC0SubExp.BlockProduct.Defs`) gives the paper's objects
`B_j = B.mat`, `Δ_j = B.den`, `M_j = B.inv`, `c_j(x) = B.coord x`. This file proves, for
**every** prefix basis (not only for the one constructed in the paper):

* `PrefixBasis.den_ne_zero`, `inv_mul_mat`: `Δ_j ≠ 0`, `M_j B_j = Δ_j I`;
* `PrefixBasis.den_smul_vec`: `Δ_j • v_j(x) = B_j (M_j v_j(x))` for every assignment `x`;
  `PrefixBasis.smul_vec_of_mul_mat`: the same for any integer `M`, `Δ` with `M B_j = Δ I`;
* `PrefixBasis.step`: `Δ_{j+1} • D_j(x) B_j = B_{j+1} M_{j+1} D_j(x) B_j`, and
  `PrefixBasis.trans_mulVec_coord`: `M_{j+1} D_j(x) B_j c_j(x) = Δ_j • c_{j+1}(x)`;
* `PrefixBasis.linearIndependent`, `span_eq`, `rank_le_card`: the columns are a basis of the
  `ℚ`-span of the reachable vectors, and there are at most `s` of them;
* Leibniz bounds `abs_den_le`, `abs_inv_le`, `abs_coord_le` in terms of a bound `T` for the
  table entries: `|Δ_j| ≤ r! (T^j)^r`, `|M_j| ≤ (r-1)! (T^j)^(r-1)`, `|c_j| ≤ r! (T^j)^r`;
  in bits (`natAbs_den_le`, `natAbs_inv_le`, `natAbs_coord_le`): at most
  `2^(r (size r + j * width))`; Hadamard's bound for `Δ_j` is `den_sq_le`;

and the existence: `exists_prefixBasis` (any `j`), `exists_extension` (a basis of length
`j+1` whose columns are columns of the matrices `D_j(a) B_j`), `exists_nested` (the paper's
nested family). `prefixBasis_iff` characterizes prefix bases by the scaled identity.
The main statement is `prefix_bases` (`lem:basis-sem`).
-/

namespace TC0SubExp

open Finset Matrix

namespace BlockProduct

open Layout

variable {X : Type*} {L : ℕ} {blk : X → Fin L} {ι : Type*}

namespace PrefixBasis

variable {F : BlockProduct blk ι} {j : ℕ}

/-! ## Algebraic properties of a prefix basis -/

@[blueprint "aux:bp-basis-den-ne-zero"
  (statement := /-- $\Delta_j\ne0$ for every prefix basis. -/)]
theorem den_ne_zero (B : F.PrefixBasis j) : B.den ≠ 0 := B.det_ne_zero

@[blueprint "aux:bp-basis-row-injective"
  (statement := /-- The selected rows of a prefix basis are pairwise distinct. -/)]
theorem row_injective (B : F.PrefixBasis j) : Function.Injective B.row :=
  FractionFree.row_injective_of_det_ne_zero (fun h => F.vec j (B.pre h)) B.row B.det_ne_zero

@[blueprint "aux:bp-basis-rank-le"
  (statement := /-- The number of columns of $B_j$ is at most the number $s$ of terms. -/)]
theorem rank_le_card [Fintype ι] (B : F.PrefixBasis j) : B.rank ≤ Fintype.card ι := by
  simpa using Fintype.card_le_of_injective _ B.row_injective

@[blueprint "aux:bp-basis-linear-independent"
  (statement := /-- The columns $v_j(p_{j,h})$ of $B_j$ are linearly independent over
    $\mathbb Q$. -/)]
theorem linearIndependent (B : F.PrefixBasis j) :
    LinearIndependent ℚ fun (h : Fin B.rank) (i : ι) => (F.vec j (B.pre h) i : ℚ) :=
  FractionFree.linearIndependent_of_det_ne_zero (fun h => F.vec j (B.pre h)) B.row
    B.det_ne_zero

@[blueprint "aux:bp-basis-span-eq"
  (statement := /-- The $\mathbb Q$-span of the columns of $B_j$ is the $\mathbb Q$-span of
    all reachable vectors of length $j$. Together with the linear independence: the columns
    of $B_j$ are a basis of the reachable span. -/)]
theorem span_eq (B : F.PrefixBasis j) :
    Submodule.span ℚ (Set.range fun (h : Fin B.rank) (i : ι) => (F.vec j (B.pre h) i : ℚ))
      = Submodule.span ℚ (Set.range fun (x : X → Bool) (i : ι) => (F.vec j x i : ℚ)) := by
  apply le_antisymm
  · refine Submodule.span_mono ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨B.pre h, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact B.mem_span x

section Algebra

variable [Fintype ι] [DecidableEq ι]

@[blueprint "aux:bp-basis-inv-mulvec"
  (statement := /-- $M_jw=\operatorname{adj}(C_j)\,(w_{i_k})_k$ for every $w\in\mathbb Z^I$:
    $M_j$ is the adjugate of $C_j$ composed with the selection of the rows. -/)]
theorem inv_mulVec (B : F.PrefixBasis j) (w : ι → ℤ) (h : Fin B.rank) :
    (B.inv *ᵥ w) h = ∑ k, B.sq.adjugate h k * w (B.row k) := by
  simp only [Matrix.mulVec, dotProduct, inv, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

@[blueprint "aux:bp-basis-coord-apply"
  (statement := /-- $c_j(x)_h=\sum_k\operatorname{adj}(C_j)_{hk}\,v_j(x)_{i_k}$. -/)]
theorem coord_apply (B : F.PrefixBasis j) (x : X → Bool) (h : Fin B.rank) :
    B.coord x h = ∑ k, B.sq.adjugate h k * F.vec j x (B.row k) :=
  B.inv_mulVec _ h

@[blueprint "aux:bp-basis-inv-mul-mat"
  (statement := /-- $M_jB_j=\Delta_jI$. -/)]
theorem inv_mul_mat (B : F.PrefixBasis j) :
    B.inv * B.mat = B.den • (1 : Matrix (Fin B.rank) (Fin B.rank) ℤ) := by
  ext h h'
  have h1 : (B.inv * B.mat) h h' = (B.inv *ᵥ (fun i => B.mat i h')) h := rfl
  rw [h1, B.inv_mulVec]
  have h2 := congrFun (congrFun (Matrix.adjugate_mul B.sq) h) h'
  rw [Matrix.mul_apply] at h2
  exact h2

@[blueprint "aux:bp-basis-den-mul-vec"
  (statement := /-- Entrywise form of the scaled identity:
    $\Delta_j\,v_j(x)_i=\sum_hv_j(p_{j,h})_i\,c_j(x)_h$. -/)]
theorem den_mul_vec (B : F.PrefixBasis j) (x : X → Bool) (i : ι) :
    B.den * F.vec j x i = ∑ h, F.vec j (B.pre h) i * B.coord x h := by
  have h := FractionFree.det_mul_eq_sum (fun h => F.vec j (B.pre h)) B.row (F.vec j x)
    (B.mem_span x) i
  simp only [B.coord_apply]
  exact h

@[blueprint "aux:bp-basis-den-smul-vec"
  (statement := /-- \textbf{The scaled prefix identity.} For every prefix basis and every
    assignment $x$: $\Delta_j\,v_j(x)=B_j\,(M_jv_j(x))$, an identity of integer vectors
    without division. -/)]
theorem den_smul_vec (B : F.PrefixBasis j) (x : X → Bool) :
    B.den • F.vec j x = B.mat *ᵥ (B.inv *ᵥ F.vec j x) := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, B.den_mul_vec x i]
  rfl

omit [DecidableEq ι] in
@[blueprint "aux:bp-basis-any-left-inverse"
  (statement := /-- \textbf{The scaled identity for any fraction-free left inverse.} Let
    $B_j$ be the matrix of a prefix basis, and let $M\in\mathbb Z^{r\times I}$ and
    $\Delta\in\mathbb Z$ be \emph{any} matrix and integer with $MB_j=\Delta I$ (for instance
    from fraction-free elimination, or $M=\operatorname{adj}(B_j^TB_j)B_j^T$). Then
    $\Delta\,v_j(x)=B_j\,(Mv_j(x))$ for every assignment $x$. So the identity of
    \texttt{lem:basis} does not depend on the construction of $M_j$. -/)]
theorem smul_vec_of_mul_mat (B : F.PrefixBasis j) (M : Matrix (Fin B.rank) ι ℤ) (Δ : ℤ)
    (hM : M * B.mat = Δ • (1 : Matrix (Fin B.rank) (Fin B.rank) ℤ)) (x : X → Bool) :
    Δ • F.vec j x = B.mat *ᵥ (M *ᵥ F.vec j x) := by
  classical
  have h1 := B.den_smul_vec x
  have h2 : B.den • (M *ᵥ F.vec j x) = Δ • (B.inv *ᵥ F.vec j x) := by
    rw [← Matrix.mulVec_smul, h1, Matrix.mulVec_mulVec, hM, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have h3 : B.den • (B.mat *ᵥ (M *ᵥ F.vec j x)) = B.den • (Δ • F.vec j x) := by
    rw [← Matrix.mulVec_smul, h2, Matrix.mulVec_smul, ← h1, smul_comm]
  funext i
  have h4 := congrFun h3 i
  simp only [Pi.smul_apply, smul_eq_mul] at h4 ⊢
  exact (mul_left_cancel₀ B.den_ne_zero h4).symm

@[blueprint "aux:bp-basis-coord-pre"
  (statement := /-- The coordinates of a basis prefix: $c_j(p_{j,h'})=\Delta_je_{h'}$. -/)]
theorem coord_pre (B : F.PrefixBasis j) (h h' : Fin B.rank) :
    B.coord (B.pre h') h = if h = h' then B.den else 0 := by
  have h1 : B.coord (B.pre h') h = (B.inv * B.mat) h h' := rfl
  rw [h1, B.inv_mul_mat]
  simp [Matrix.one_apply]

/-! ## The step from `j` to `j + 1` -/

@[blueprint "aux:bp-basis-diag-mul-mat"
  (statement := /-- The column $k$ of $D_j(x)B_j$ is the reachable vector
    $v_{j+1}(p_{j,k},x_{\ge j})$ of length $j+1$. -/)]
theorem diagonal_mul_mat_apply (B : F.PrefixBasis j) (x : X → Bool) (i : ι) (k : Fin B.rank) :
    (Matrix.diagonal (F.diag j x) * B.mat) i k = F.vec (j + 1) (mix blk j (B.pre k) x) i := by
  rw [Matrix.diagonal_mul, F.vec_succ_mix]
  rfl

@[blueprint "aux:bp-basis-trans-apply"
  (statement := /-- The coefficients of the transition test are coordinates:
    $(M_{j+1}D_j(x)B_j)_{hk}=c_{j+1}(p_{j,k},x_{\ge j})_h$. -/)]
theorem trans_apply (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) (x : X → Bool)
    (h : Fin B'.rank) (k : Fin B.rank) :
    (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k
      = B'.coord (mix blk j (B.pre k) x) h := by
  rw [Matrix.mul_apply]
  simp only [B.diagonal_mul_mat_apply]
  rfl

@[blueprint "aux:bp-basis-step"
  (statement := /-- \textbf{The step identity} of the paper's induction: for prefix bases of
    lengths $j$ and $j+1$ and every assignment $x$ (of which only the block $j$ matters),
    $$\Delta_{j+1}\,D_j(x)B_j=B_{j+1}\,M_{j+1}\,D_j(x)B_j ,$$
    a constant identity of integer matrices for every value $a=x|_{X_j}$. -/)]
theorem step (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) (x : X → Bool) :
    B'.den • (Matrix.diagonal (F.diag j x) * B.mat)
      = B'.mat * (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) := by
  ext i k
  rw [Matrix.smul_apply, smul_eq_mul, B.diagonal_mul_mat_apply, B'.den_mul_vec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [B.trans_apply B']
  rfl

@[blueprint "aux:bp-basis-trans-coord"
  (statement := /-- \textbf{Transport of the coordinates}: for prefix bases of lengths $j$
    and $j+1$ and every assignment $x$,
    $$M_{j+1}\,D_j(x)\,B_j\,c_j(x)=\Delta_j\,c_{j+1}(x).$$
    (Paper, proof of \texttt{thm:two}: $M_jD_j(X_j)B_{j-1}c_{j-1}=\Delta_{j-1}c_j$.) -/)]
theorem trans_mulVec_coord (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) (x : X → Bool) :
    (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) *ᵥ B.coord x = B.den • B'.coord x := by
  have h1 : B.mat *ᵥ B.coord x = B.den • F.vec j x := (B.den_smul_vec x).symm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  congr 1
  unfold coord
  congr 1
  funext i
  rw [Matrix.mulVec_diagonal]
  rfl

end Algebra

/-! ## Bounds -/

section Bounds

@[blueprint "aux:bp-basis-pow-nonneg"
  (statement := /-- If the table entries are bounded by $T$ and there is at least one term
    then $T^{\min(j,L)}\ge0$. -/)]
theorem pow_nonneg_of_tabBound {T : ℤ} (hT : F.TabBound T) (j : ℕ) (i : ι) :
    0 ≤ T ^ min j L :=
  le_trans (abs_nonneg _) (F.abs_vec_le hT j (fun _ => false) i)

@[blueprint "aux:bp-basis-abs-den-le"
  (statement := /-- \textbf{Bound on $\Delta_j$} (Leibniz). If all table entries satisfy
    $|f_{ik}(a)|\le T$ then $|\Delta_j|\le r!\,\bigl(T^{\min(j,L)}\bigr)^r$, $r\le s$ the
    number of columns of $B_j$. -/)]
theorem abs_den_le (B : F.PrefixBasis j) {T : ℤ} (hT : F.TabBound T) :
    |B.den| ≤ B.rank.factorial * (T ^ min j L) ^ B.rank := by
  have h : |B.sq.det| ≤ B.rank.factorial * (T ^ min j L) ^ B.rank := by
    simpa using FractionFree.abs_det_le B.sq (V := T ^ min j L)
      (fun k h => F.abs_vec_le hT j (B.pre h) (B.row k))
  exact h

@[blueprint "aux:bp-basis-den-hadamard"
  (statement := /-- \textbf{Bound on $\Delta_j$} (Hadamard):
    $\Delta_j^2\le\prod_{h<r}\sum_{k<r}v_j(p_{j,h})_{i_k}^2$, the product of the squared
    Euclidean norms of the columns of $C_j$. -/)]
theorem den_sq_le (B : F.PrefixBasis j) :
    B.den ^ 2 ≤ ∏ h, ∑ k, F.vec j (B.pre h) (B.row k) ^ 2 :=
  FractionFree.det_sq_le_prod_sum_sq B.sq

variable [DecidableEq ι]

@[blueprint "aux:bp-basis-abs-inv-le"
  (statement := /-- \textbf{Bound on $M_j$} (Leibniz). If all table entries satisfy
    $|f_{ik}(a)|\le T$ then every entry of $M_j$ satisfies
    $|(M_j)_{hi}|\le(r-1)!\,\bigl(T^{\min(j,L)}\bigr)^{r-1}$. -/)]
theorem abs_inv_le (B : F.PrefixBasis j) {T : ℤ} (hT : F.TabBound T) (h : Fin B.rank)
    (i : ι) :
    |B.inv h i| ≤ (B.rank - 1).factorial * (T ^ min j L) ^ (B.rank - 1) := by
  have hadj : ∀ k, |B.sq.adjugate h k| ≤ (B.rank - 1).factorial * (T ^ min j L) ^ (B.rank - 1) :=
    fun k => FractionFree.abs_adjugate_le B.sq
      (fun k h => F.abs_vec_le hT j (B.pre h) (B.row k)) h k
  have hnn : (0 : ℤ) ≤ (B.rank - 1).factorial * (T ^ min j L) ^ (B.rank - 1) :=
    mul_nonneg (by positivity) (pow_nonneg (pow_nonneg_of_tabBound hT j i) _)
  change |∑ k : Fin B.rank, if B.row k = i then B.sq.adjugate h k else 0| ≤ _
  by_cases hex : ∃ k, B.row k = i
  · obtain ⟨k0, hk0⟩ := hex
    rw [Finset.sum_eq_single k0]
    · simpa [hk0] using hadj k0
    · intro k _ hk
      have hne : B.row k ≠ i := fun hki => hk (B.row_injective (hki.trans hk0.symm))
      simp [hne]
    · intro hk
      exact absurd (Finset.mem_univ k0) hk
  · rw [Finset.sum_eq_zero]
    · simpa using hnn
    · intro k _
      have hne : B.row k ≠ i := fun hk => hex ⟨k, hk⟩
      simp [hne]

@[blueprint "aux:bp-basis-abs-coord-le"
  (statement := /-- \textbf{Bound on the coordinates} (Cramer and Leibniz). If all table
    entries satisfy $|f_{ik}(a)|\le T$ then
    $|c_j(x)_h|\le r!\,\bigl(T^{\min(j,L)}\bigr)^r$ for every assignment $x$. -/)]
theorem abs_coord_le [Fintype ι] (B : F.PrefixBasis j) {T : ℤ} (hT : F.TabBound T)
    (x : X → Bool) (h : Fin B.rank) :
    |B.coord x h| ≤ B.rank.factorial * (T ^ min j L) ^ B.rank := by
  have h1 : B.coord x h = (B.sq.adjugate *ᵥ fun k => F.vec j x (B.row k)) h :=
    B.coord_apply x h
  rw [h1]
  exact FractionFree.abs_adjugate_mulVec_le B.sq
    (fun k h => F.abs_vec_le hT j (B.pre h) (B.row k)) _
    (fun k => F.abs_vec_le hT j x (B.row k)) h

omit [DecidableEq ι] in
@[blueprint "aux:bp-basis-den-bits"
  (statement := /-- \textbf{Bit length of $\Delta_j$.} For a representation of width $w$
    (all table entries $<2^w$ in absolute value) and a prefix basis with $r\le s$ columns:
    $|\Delta_j|\le2^{\,r(\beta(r)+\min(j,L)\,w)}$, $\beta(r)$ the number of binary digits of
    $r$. So $\Delta_j$ has at most $s(\beta(s)+Lw)+1$ magnitude bits: polynomial in the
    explicit size. -/)]
theorem natAbs_den_le [Fintype X] [DecidableEq X] [Fintype ι] (B : F.PrefixBasis j) :
    B.den.natAbs ≤ 2 ^ (B.rank * (B.rank.size + min j L * F.width)) := by
  have h := (B.abs_den_le F.tabBound_width).trans
    (FractionFree.factorial_mul_pow_le_two_pow _ _ _)
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

@[blueprint "aux:bp-basis-inv-bits"
  (statement := /-- \textbf{Bit length of $M_j$.} For a representation of width $w$ and a
    prefix basis with $r$ columns, every entry of $M_j$ satisfies
    $|(M_j)_{hi}|\le2^{\,r(\beta(r)+\min(j,L)\,w)}$. -/)]
theorem natAbs_inv_le [Fintype X] [DecidableEq X] [Fintype ι] (B : F.PrefixBasis j)
    (h : Fin B.rank) (i : ι) :
    (B.inv h i).natAbs ≤ 2 ^ (B.rank * (B.rank.size + min j L * F.width)) := by
  have h1 := (B.abs_inv_le F.tabBound_width h i).trans
    (FractionFree.factorial_mul_pow_le_two_pow _ _ _)
  have h2 : (2 : ℤ) ^ ((B.rank - 1) * ((B.rank - 1).size + min j L * F.width))
      ≤ 2 ^ (B.rank * (B.rank.size + min j L * F.width)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (Nat.sub_le _ _)
      (Nat.add_le_add_right (Nat.size_le_size (Nat.sub_le _ _)) _))
  have h3 := h1.trans h2
  rw [Int.abs_eq_natAbs] at h3
  exact_mod_cast h3

@[blueprint "aux:bp-basis-coord-bits"
  (statement := /-- \textbf{Bit length of the coordinates.} For a representation of width $w$
    and a prefix basis with $r$ columns, $|c_j(x)_h|\le2^{\,r(\beta(r)+\min(j,L)\,w)}$ for
    every assignment $x$. -/)]
theorem natAbs_coord_le [Fintype X] [DecidableEq X] [Fintype ι] (B : F.PrefixBasis j)
    (x : X → Bool) (h : Fin B.rank) :
    (B.coord x h).natAbs ≤ 2 ^ (B.rank * (B.rank.size + min j L * F.width)) := by
  have h1 := (B.abs_coord_le F.tabBound_width x h).trans
    (FractionFree.factorial_mul_pow_le_two_pow _ _ _)
  rw [Int.abs_eq_natAbs] at h1
  exact_mod_cast h1

end Bounds

end PrefixBasis

/-! ## Characterization and existence -/

@[blueprint "aux:bp-prefix-basis-iff"
  (statement := /-- \textbf{Characterization of prefix bases by the scaled identity.} Let
    $p_0,\dots,p_{r-1}$ be prefixes and $i_0,\dots,i_{r-1}$ term indices with
    $\Delta:=\det C\ne0$, $C=(v_j(p_h)_{i_k})_{k,h}$. Then every reachable vector of length
    $j$ lies in the $\mathbb Q$-span of the $v_j(p_h)$ if and only if for all $x$ and $i$
    $$\Delta\,v_j(x)_i=\sum_hv_j(p_h)_i\sum_k\operatorname{adj}(C)_{hk}\,v_j(x)_{i_k}.$$
    So a candidate basis is verified by integer identities. -/)]
theorem prefixBasis_iff (F : BlockProduct blk ι) (j : ℕ) {r : ℕ} (pre : Fin r → X → Bool)
    (row : Fin r → ι)
    (hdet : (Matrix.of fun k h : Fin r => F.vec j (pre h) (row k)).det ≠ 0) :
    (∀ x : X → Bool, (fun i => (F.vec j x i : ℚ)) ∈
        Submodule.span ℚ (Set.range fun (h : Fin r) (i : ι) => (F.vec j (pre h) i : ℚ)))
      ↔ ∀ (x : X → Bool) (i : ι),
          (Matrix.of fun k h : Fin r => F.vec j (pre h) (row k)).det * F.vec j x i
            = ∑ h, F.vec j (pre h) i * ∑ k,
                (Matrix.of fun k h : Fin r => F.vec j (pre h) (row k)).adjugate h k
                  * F.vec j x (row k) := by
  constructor
  · intro hspan x i
    exact FractionFree.det_mul_eq_sum (fun h => F.vec j (pre h)) row (F.vec j x) (hspan x) i
  · intro hid x
    set C : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun k h : Fin r => F.vec j (pre h) (row k)
      with hC
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun h => ((∑ k, C.adjugate h k * F.vec j x (row k) : ℤ) : ℚ) / (C.det : ℚ), ?_⟩
    funext i
    have hq : ((C.det * F.vec j x i : ℤ) : ℚ)
        = ((∑ h, F.vec j (pre h) i * ∑ k, C.adjugate h k * F.vec j x (row k) : ℤ) : ℚ) := by
      rw [hid x i]
    have hne : (C.det : ℚ) ≠ 0 := by exact_mod_cast hdet
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.cast_mul] at hq
    rw [← mul_right_inj' hne, hq, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Int.cast_mul]
    field_simp

section Existence

variable [Finite ι]

@[blueprint "aux:bp-exists-prefix-basis"
  (statement := /-- Every representation has a prefix basis of every length $j$. -/)]
theorem exists_prefixBasis (F : BlockProduct blk ι) (j : ℕ) : Nonempty (F.PrefixBasis j) := by
  obtain ⟨r, b, row, hbS, hdet, hspan⟩ := FractionFree.exists_basis (Set.range (F.vec j))
  choose pre hpre using hbS
  have hb : b = fun h => F.vec j (pre h) := funext fun h => (hpre h).symm
  subst hb
  exact ⟨⟨r, pre, row, hdet, fun x => hspan _ ⟨x, rfl⟩⟩⟩

@[blueprint "aux:bp-exists-extension"
  (statement := /-- \textbf{Extension of a prefix basis} (the paper's construction). For
    every prefix basis $B_j$ of length $j$ there is a prefix basis $B_{j+1}$ of length $j+1$
    all of whose basis prefixes extend basis prefixes of $B_j$:
    $p_{j+1,h}=(p_{j,k},x_{\ge j})$ for some $k$ and $x$. Equivalently, the columns of
    $B_{j+1}$ are chosen among the columns of the matrices $D_j(a)B_j$,
    $a\in\{0,1\}^{X_j}$; their span is the reachable span by linearity. -/)]
theorem exists_extension {F : BlockProduct blk ι} {j : ℕ} (B : F.PrefixBasis j) :
    ∃ B' : F.PrefixBasis (j + 1), ∀ h : Fin B'.rank, ∃ (k : Fin B.rank) (x : X → Bool),
      B'.pre h = mix blk j (B.pre k) x := by
  obtain ⟨r, b, row, hbS, hdet, hspan⟩ := FractionFree.exists_basis
    {v : ι → ℤ | ∃ (k : Fin B.rank) (x : X → Bool), v = F.vec (j + 1) (mix blk j (B.pre k) x)}
  choose kk xx hb using hbS
  have hb' : b = fun h => F.vec (j + 1) (mix blk j (B.pre (kk h)) (xx h)) := funext hb
  subst hb'
  refine ⟨⟨r, fun h => mix blk j (B.pre (kk h)) (xx h), row, hdet, fun x => ?_⟩,
    fun h => ⟨kk h, xx h, rfl⟩⟩
  /-- Step: $v_{j+1}(x)=D_j(x)v_j(x)$ and $v_j(x)$ is a rational combination of the
  $v_j(p_{j,k})$, so $v_{j+1}(x)$ is the same combination of the vectors
  $D_j(x)v_j(p_{j,k})=v_{j+1}(p_{j,k},x_{\ge j})$, which lie in the span of the new basis. -/
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (B.mem_span x)
  have hx : (fun i => (F.vec (j + 1) x i : ℚ))
      = ∑ k, c k • fun i => (F.vec (j + 1) (mix blk j (B.pre k) x) i : ℚ) := by
    funext i
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢
    rw [F.vec_succ, Int.cast_mul, ← hci, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [F.vec_succ_mix, Int.cast_mul]
    ring
  rw [hx]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hspan _ ⟨k, x, rfl⟩)

@[blueprint "aux:bp-exists-nested"
  (statement := /-- Every representation has a nested family of prefix bases
    $(B_j)_{j\in\mathbb N}$: the basis prefixes of length $j+1$ extend basis prefixes of
    length $j$ (the family constructed in the proof of \texttt{lem:basis}). -/)]
theorem exists_nested (F : BlockProduct blk ι) :
    ∃ B : (j : ℕ) → F.PrefixBasis j, F.Nested B := by
  classical
  let B : (j : ℕ) → F.PrefixBasis j := fun j =>
    Nat.rec (motive := fun j => F.PrefixBasis j) (Classical.choice (exists_prefixBasis F 0))
      (fun _ Bj => Classical.choose (exists_extension Bj)) j
  exact ⟨B, fun j h => Classical.choose_spec (exists_extension (B j)) h⟩

end Existence

/-! ## The main statement -/

@[blueprint "lem:basis-sem"
  (statement := /-- \textbf{Fraction-free prefix bases, semantic part} (Lemma
    \texttt{lem:basis}). Let $f=u^Tv_L$ be an explicit integer block-product representation
    with $s$ terms. For every prefix length $j$ there are prefixes $p_{j,0},\dots,p_{j,r_j-1}$
    with $r_j\le s$, the matrix $B_j=(v_j(p_{j,h}))_h$ of actual reachable vectors, a nonzero
    integer $\Delta_j$ and an integer matrix $M_j$ such that
    \begin{enumerate}
    \item the columns of $B_j$ are a basis of the $\mathbb Q$-span of the reachable vectors
      of length $j$;
    \item $M_jB_j=\Delta_jI$;
    \item $\Delta_j\,v_j(x)=B_jM_jv_j(x)$ for every assignment $x$;
    \item $\Delta_{j+1}D_j(x)B_j=B_{j+1}M_{j+1}D_j(x)B_j$ for every $x$ (the constant
      identity of the paper's induction);
    \item the family is nested: every $p_{j+1,h}$ extends some $p_{j,k}$;
    \item if all table entries are bounded by $T$ in absolute value, then
      $|\Delta_j|\le r_j!\,T^{\min(j,L)r_j}$ and
      $|(M_j)_{hi}|\le(r_j-1)!\,T^{\min(j,L)(r_j-1)}$ (Leibniz bounds; polynomial bit length).
    \end{enumerate}
    Here $\Delta_j=\det C_j$ and $M_j=\operatorname{adj}(C_j)\circ(\text{row selection})$ for
    an invertible square submatrix $C_j$ of $B_j$. Items 1--4 and 6 hold for \emph{every}
    prefix basis. -/)]
theorem prefix_bases [Fintype ι] [DecidableEq ι] (F : BlockProduct blk ι) :
    ∃ B : (j : ℕ) → F.PrefixBasis j, F.Nested B ∧ ∀ j : ℕ,
      (B j).rank ≤ Fintype.card ι ∧
      LinearIndependent ℚ (fun (h : Fin (B j).rank) (i : ι) => (F.vec j ((B j).pre h) i : ℚ)) ∧
      Submodule.span ℚ
          (Set.range fun (h : Fin (B j).rank) (i : ι) => (F.vec j ((B j).pre h) i : ℚ))
        = Submodule.span ℚ (Set.range fun (x : X → Bool) (i : ι) => (F.vec j x i : ℚ)) ∧
      (B j).den ≠ 0 ∧
      (B j).inv * (B j).mat = (B j).den • (1 : Matrix (Fin (B j).rank) (Fin (B j).rank) ℤ) ∧
      (∀ x : X → Bool, (B j).den • F.vec j x = (B j).mat *ᵥ ((B j).inv *ᵥ F.vec j x)) ∧
      (∀ x : X → Bool, (B (j + 1)).den • (Matrix.diagonal (F.diag j x) * (B j).mat)
        = (B (j + 1)).mat
          * ((B (j + 1)).inv * (Matrix.diagonal (F.diag j x) * (B j).mat))) ∧
      ∀ T : ℤ, F.TabBound T →
        |(B j).den| ≤ (B j).rank.factorial * (T ^ min j L) ^ (B j).rank ∧
        ∀ (h : Fin (B j).rank) (i : ι),
          |(B j).inv h i| ≤ ((B j).rank - 1).factorial * (T ^ min j L) ^ ((B j).rank - 1) := by
  /-- Step 1: a nested family of prefix bases exists (a maximal independent family among
  the columns of $D_j(a)B_j$, and independent rows). -/
  obtain ⟨B, hB⟩ := exists_nested F
  refine ⟨B, hB, fun j => ⟨(B j).rank_le_card, (B j).linearIndependent, (B j).span_eq,
    (B j).den_ne_zero, (B j).inv_mul_mat, (B j).den_smul_vec, ?_, ?_⟩⟩
  · /-- Step 2: the step identity, because the columns of $D_j(x)B_j$ are reachable vectors
    of length $j+1$. -/
    exact fun x => (B j).step (B (j + 1)) x
  · /-- Step 3: the Leibniz bounds for the determinant and the adjugate of $C_j$. -/
    exact fun T hT => ⟨(B j).abs_den_le hT, fun h i => (B j).abs_inv_le hT h i⟩

end BlockProduct

end TC0SubExp
