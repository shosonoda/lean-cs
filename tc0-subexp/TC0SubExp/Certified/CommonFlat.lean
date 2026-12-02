import TC0SubExp.Certified.CommonLin
import TC0SubExp.BlockProduct.Common

/-!
# The certified layer: the flattened prefix identities (helper of `Certified.Common`)

Theorem module. For a block-product representation `F` with prefix bases `B_j`, let
`P_j := B_j M_j` (`PrefixBasis.proj`, an integer `ι × ι` matrix; `P_j / Δ_j` is a projector
onto the reachable span). The scaled prefix identity `Δ_j v_j = B_j M_j v_j` of `lem:basis`
reads, entrywise and without the intermediate coordinates,

`Δ_j · V_{j,i} = ∑_{i'} (P_j)_{ii'} · V_{j,i'}`    (`BlockProduct.flatJ F B j i`).

This module derives these *flattened* judgements for all `j ≤ L` in the certified calculus, at
operation depth `6` and polynomial cost (`BlockProduct.flat_levels`):

* level `0`: a closed identity (`flat_base`);
* step `j → j + 1` (`flat_step`): `Lin.basis_step` with the recurrence
  `V_{j+1,i} = V_{j,i} · Tab_{f_{ij}}(X_j)` (one axiom, `flat_rec`), the lines of level `j`
  (hypotheses, `flat_hyp`), and the local identities
  `(Δ_{j+1} · T_{ij}) · (P_j)_{ii'} = ∑_{i''} ((P_{j+1})_{ii''} · T_{i''j}) · (P_j)_{i''i'}`,
  truth tables on the variables of the block `j` (`flat_tt`; semantically
  `Δ_{j+1} D_j(a) B_j = B_{j+1} M_{j+1} D_j(a) B_j` multiplied by `M_j`);
* the levels are shared lines (`Lin.chain_levels`): the cost is additive in `j`.

`flat_line` is one flattened line without hypotheses; `stated_of_flat` converts a flattened
line into the form of the statement of `lem:basis`
(`∑_h (B_j)_{ih} · C_{j,h}`, with the coordinate expressions `C_{j,h}`).

The budget of all sizes is `BlockProduct.flatBudget F` (number of terms, number of blocks,
width, table sizes, numbers of binary digits of `Δ_j`, `M_j`, `B_j`, `P_j`); it is polynomial
in `size F` (`flatBudget_le`). The bounds on the constants hold for every prefix basis (the
Leibniz bounds of `BlockProduct.Basis`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace BlockProduct

open Certified Cert Matrix

universe u v

/-! ## Lists of blocks -/

@[blueprint "aux:certified-common-filter-range"
  (statement := /-- For $j\le L$, the numbers $k<L$ with $k<j$, in increasing order, are
    $0,\dots,j-1$. -/)]
theorem filter_lt_range (j L : ℕ) (h : j ≤ L) :
    (List.range L).filter (fun k => decide (k < j)) = List.range j := by
  induction L with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ L ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge j (L + 1) with hlt | hge
    · rw [ih (by omega)]
      have : ¬ L < j := by omega
      simp [this]
    · obtain rfl : j = L + 1 := by omega
      rw [List.range_succ]
      have h1 : (List.range L).filter (fun k => decide (k < L + 1)) = List.range L :=
        List.filter_eq_self.2 fun k hk => by
          have := List.mem_range.1 hk
          simp only [decide_eq_true_eq]
          omega
      rw [h1]
      simp

@[blueprint "aux:certified-common-filter-finrange"
  (statement := /-- For $j<L$, the list of the blocks $k<j+1$ is the list of the blocks
    $k<j$ followed by the block $j$. -/)]
theorem filter_lt_finRange_succ {L j : ℕ} (hj : j < L) :
    (List.finRange L).filter (fun k : Fin L => (k : ℕ) < j + 1)
      = (List.finRange L).filter (fun k : Fin L => (k : ℕ) < j) ++ [⟨j, hj⟩] := by
  have key : ∀ m, m ≤ L →
      ((List.finRange L).filter fun k : Fin L => (k : ℕ) < m).map Fin.val = List.range m :=
    fun m hm => by
      rw [← filter_lt_range m L hm, ← List.map_coe_finRange_eq_range, List.filter_map]
      rfl
  apply List.map_injective_iff.2 Fin.val_injective
  rw [List.map_append, key (j + 1) hj, key j (by omega), List.range_succ]
  rfl

variable {X : Type u} {L : ℕ} {blk : X → Fin L} {ι : Type v}

section Vec

variable [Fintype X] [FinEnum X] [DecidableEq X]

/-! ## The prefix products -/

omit [Fintype X] in
@[blueprint "aux:certified-common-vec-zero"
  (statement := /-- $V_{0,i}$ is the empty product. -/)]
theorem vecExpr_zero (F : BlockProduct blk ι) (i : ι) : F.vecExpr 0 i = .prod [] := by
  simp [vecExpr]

omit [Fintype X] in
@[blueprint "aux:certified-common-vec-succ"
  (statement := /-- For $j<L$, the list of the factors of $V_{j+1,i}$ is the list of the
    factors of $V_{j,i}$ followed by the table term $\mathrm{Tab}_{f_{ij}}(X_j)$. -/)]
theorem vecExpr_succ (F : BlockProduct blk ι) {j : ℕ} (hj : j < L) (i : ι) :
    F.vecExpr (j + 1) i = .prod ((((List.finRange L).filter fun k : Fin L => (k : ℕ) < j).map
      fun k => F.tabExpr i k) ++ [F.tabExpr i ⟨j, hj⟩]) := by
  rw [vecExpr, filter_lt_finRange_succ hj, List.map_append]
  rfl

omit [Fintype X] in
@[blueprint "aux:certified-common-vec-last"
  (statement := /-- $V_{L,i}$ is the product of all the tables of the term $i$: the
    expression of the term $i$ is $\underline{u_i}\cdot V_{L,i}$. -/)]
theorem termExpr_eq (F : BlockProduct blk ι) (i : ι) :
    F.termExpr i = .mul (.const (F.coeff i)) (F.vecExpr L i) := by
  have h : ((List.finRange L).filter fun k : Fin L => (k : ℕ) < L) = List.finRange L :=
    List.filter_eq_self.2 fun k _ => by simp
  rw [vecExpr, h]
  rfl

omit [Fintype X] in
@[blueprint "aux:certified-common-depth-tab"
  (statement := /-- A table term has operation depth $0$. -/)]
theorem opDepth_tabExpr (F : BlockProduct blk ι) (i : ι) (k : Fin L) :
    (F.tabExpr i k).opDepth = 0 := rfl

omit [Fintype X] in
@[blueprint "aux:certified-common-vars-tab"
  (statement := /-- The variables of the table term $\mathrm{Tab}_{f_{ik}}(X_k)$ are the
    variables of the block $k$. -/)]
theorem vars_tabExpr (F : BlockProduct blk ι) (i : ι) (k : Fin L) :
    (F.tabExpr i k).vars = Layout.blockVars blk k := rfl

omit [Fintype X] in
@[blueprint "aux:certified-common-depth-vec"
  (statement := /-- $\mathrm{od}(V_{j,i})\le1$. -/)]
theorem opDepth_vecExpr_le (F : BlockProduct blk ι) (j : ℕ) (i : ι) :
    (F.vecExpr j i).opDepth ≤ 1 := by
  have h := Od.list_map (l := (List.finRange L).filter fun k : Fin L => (k : ℕ) < j)
    (f := fun k => F.tabExpr i k) (n := 0) fun _ => le_rfl
  simp only [vecExpr, Expr.opDepth]
  omega

end Vec

/-! ## The budget and the sizes -/

section Sizes

variable [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι] [FinEnum ι]

/-- The budget for the sizes of all the data of the prefix identities. -/
@[blueprint "aux:certified-common-budget"
  (statement := /-- The \emph{budget} of a block-product representation with $s$ terms, $L$
    blocks, width $w$ and $\mathrm{cells}=\sum_j2^{|X_j|}$:
    $$\mathrm{bud}(F):=s+L+w+Lw+s\,(s+Lw)+\mathrm{cells}\cdot(w+2)+2 .$$
    It bounds the number of terms, the sizes of the table terms and of the prefix products
    $V_{j,i}$, the numbers $2^{|X_j|}$ of rows of the local truth tables, and the numbers of
    binary digits of the coefficients and of the constants $\Delta_j$, $(M_j)_{hi}$,
    $(B_j)_{ih}$, $(B_jM_j)_{ii'}$ of every prefix basis. -/)]
noncomputable def flatBudget (F : BlockProduct blk ι) : ℕ :=
  Fintype.card ι + L + F.width + L * F.width +
    Fintype.card ι * (Fintype.card ι + L * F.width) + Layout.cells blk * (F.width + 2) + 2

omit [FinEnum X] [FinEnum ι] in
@[blueprint "aux:certified-common-budget-pos"
  (statement := /-- $\mathrm{bud}(F)\ge1$. -/)]
theorem one_le_flatBudget (F : BlockProduct blk ι) : 1 ≤ F.flatBudget := by
  unfold flatBudget
  omega

omit [FinEnum X] in
omit [DecidableEq X] in
@[blueprint "aux:certified-common-pow-le-cells"
  (statement := /-- $2^{|X_k|}\le\mathrm{cells}$ for every block $k$. -/)]
theorem two_pow_le_cells (k : Fin L) :
    2 ^ Fintype.card {v : X // blk v = k} ≤ Layout.cells blk :=
  Finset.single_le_sum (f := fun j : Fin L => 2 ^ Fintype.card {v : X // blk v = j})
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

omit [FinEnum X] in
omit [DecidableEq X] in
@[blueprint "aux:certified-common-blocks-le-cells"
  (statement := /-- $L\le\mathrm{cells}$. -/)]
theorem blocks_le_cells : L ≤ Layout.cells blk := by
  have h : ∑ _j : Fin L, 1 ≤ ∑ j : Fin L, 2 ^ Fintype.card {v : X // blk v = j} :=
    Finset.sum_le_sum fun j _ => Nat.one_le_two_pow
  simpa [Layout.cells] using h

omit [FinEnum X] in
@[blueprint "aux:certified-common-card-le-budget"
  (statement := /-- The enumeration of the terms has at most $\mathrm{bud}(F)$ entries. -/)]
theorem length_enum_le_flatBudget (F : BlockProduct blk ι) :
    (enum ι).length ≤ F.flatBudget := by
  rw [length_enum]
  unfold flatBudget
  omega

omit [FinEnum X] [FinEnum ι] in
@[blueprint "aux:certified-common-blocks-le-budget"
  (statement := /-- $L\le\mathrm{bud}(F)$. -/)]
theorem blocks_le_flatBudget (F : BlockProduct blk ι) : L ≤ F.flatBudget := by
  unfold flatBudget
  omega

omit [FinEnum ι] in
@[blueprint "aux:certified-common-rows-le-budget"
  (statement := /-- $2^{|X_k|}\le\mathrm{bud}(F)$: the number of rows of a truth table on
    the block $k$. -/)]
theorem two_pow_blockVars_le_flatBudget (F : BlockProduct blk ι) (k : Fin L) :
    2 ^ (Layout.blockVars blk k).length ≤ F.flatBudget := by
  have h1 := two_pow_le_cells (blk := blk) k
  have h2 : Layout.cells blk ≤ Layout.cells blk * (F.width + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Layout.length_blockVars]
  unfold flatBudget
  omega

@[blueprint "aux:certified-common-tab-le-budget"
  (statement := /-- $|\mathrm{Tab}_{f_{ik}}(X_k)|\le\mathrm{bud}(F)$. -/)]
theorem size_tabExpr_le_flatBudget (F : BlockProduct blk ι) (i : ι) (k : Fin L) :
    (F.tabExpr i k).size ≤ F.flatBudget := by
  have h1 := F.size_tabExpr_le i k
  have h2 : 2 ^ Fintype.card {v : X // blk v = k} * (F.width + 2)
      ≤ Layout.cells blk * (F.width + 2) := Nat.mul_le_mul_right _ (two_pow_le_cells k)
  unfold flatBudget
  omega

@[blueprint "aux:certified-common-vec-le-budget"
  (statement := /-- $|V_{j,i}|\le\mathrm{bud}(F)$ for every $j$. -/)]
theorem size_vecExpr_le_flatBudget (F : BlockProduct blk ι) (j : ℕ) (i : ι) :
    (F.vecExpr j i).size ≤ F.flatBudget := by
  have hsub : (((List.finRange L).filter fun k : Fin L => (k : ℕ) < j).map fun k =>
      (F.tabExpr i k).size).Sublist ((List.finRange L).map fun k => (F.tabExpr i k).size) :=
    List.filter_sublist.map _
  have h1 := hsub.sum_le_sum fun a _ => Nat.zero_le a
  have h2 : ((List.finRange L).map fun k => (F.tabExpr i k).size).sum
      ≤ Layout.cells blk * (F.width + 2) := by
    unfold Layout.cells
    rw [Finset.sum_mul, Fin.sum_univ_def]
    exact List.sum_le_sum fun k _ => F.size_tabExpr_le i k
  have h3 : (F.vecExpr j i).size
      = (((List.finRange L).filter fun k : Fin L => (k : ℕ) < j).map fun k =>
        (F.tabExpr i k).size).sum + 1 := by
    simp only [vecExpr, Expr.size, Expr.sizeList_eq_sum, List.map_map]
    rfl
  unfold flatBudget
  omega

omit [FinEnum X] [FinEnum ι] in
@[blueprint "aux:certified-common-coeff-le-budget"
  (statement := /-- Every coefficient $u_i$ has at most $\mathrm{bud}(F)$ binary digits. -/)]
theorem size_coeff_le_flatBudget (F : BlockProduct blk ι) (i : ι) :
    (F.coeff i).natAbs.size ≤ F.flatBudget := by
  have h : (F.coeff i).natAbs.size ≤ F.width := Nat.size_le.2 (F.natAbs_coeff_lt i)
  unfold flatBudget
  omega

/-- The budget is polynomial in the explicit size. -/
@[blueprint "aux:certified-common-budget-le"
  (statement := /-- There are absolute constants $C,K$ such that for every representation
    with at least one term: $\mathrm{bud}(F)\le C\,(\mathrm{size}(F)+2)^K$. (The number of
    terms, the number of blocks, the width and $\mathrm{cells}$ are at most
    $\mathrm{size}(F)=s\,(1+\mathrm{cells})(w+1)$.) -/)]
theorem flatBudget_le : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι),
    0 < Fintype.card ι → F.flatBudget ≤ C * (F.size + 2) ^ K :=
  ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ F hs => by
    have hR : 1 ≤ F.size + 2 := by omega
    have e : F.size = Fintype.card ι * ((1 + Layout.cells blk) * (F.width + 1)) := by
      unfold BlockProduct.size
      ring
    have h0 : 1 ≤ (1 + Layout.cells blk) * (F.width + 1) := Nat.mul_pos (by omega) (by omega)
    have h1 : (1 + Layout.cells blk) * (F.width + 1) ≤ F.size := by
      rw [e]
      exact Nat.le_mul_of_pos_left _ hs
    have h2 : 1 + Layout.cells blk ≤ (1 + Layout.cells blk) * (F.width + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h3 : F.width + 1 ≤ (1 + Layout.cells blk) * (F.width + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hcard : Fintype.card ι ≤ F.size + 2 := by
      have : Fintype.card ι ≤ F.size := by
        rw [e]
        exact Nat.le_mul_of_pos_right _ h0
      omega
    have hcells : Layout.cells blk ≤ F.size + 2 := by omega
    have hw : F.width ≤ F.size + 2 := by omega
    have hL : L ≤ F.size + 2 := (blocks_le_cells (blk := blk)).trans hcells
    unfold flatBudget
    clear e h0 h1 h2 h3
    cert_bd⟩

end Sizes

/-! ## The constants of a prefix basis -/

section Constants

variable {F : BlockProduct blk ι} {j : ℕ}

/-- The matrix `P_j = B_j M_j` of a prefix basis. -/
@[blueprint "aux:certified-common-proj"
  (statement := /-- For a prefix basis of length $j$, the integer matrix
    $P_j:=B_jM_j\in\mathbb Z^{I\times I}$. The scaled prefix identity is
    $\Delta_jv_j(x)=P_jv_j(x)$ ($P_j/\Delta_j$ is a projector onto the reachable span). -/)]
def PrefixBasis.proj [DecidableEq ι] (B : F.PrefixBasis j) (i i' : ι) : ℤ :=
  (B.mat * B.inv) i i'

@[blueprint "aux:certified-common-proj-apply"
  (statement := /-- $(P_j)_{ii'}=\sum_h(B_j)_{ih}(M_j)_{hi'}$, the sum over the list of the
    $r_j$ column indices. -/)]
theorem PrefixBasis.proj_eq_sum [DecidableEq ι] (B : F.PrefixBasis j) (i i' : ι) :
    ((List.finRange B.rank).map fun h => B.mat i h * B.inv h i').sum = B.proj i i' := by
  rw [PrefixBasis.proj, Matrix.mul_apply, Fin.sum_univ_def]

/-- The flattened scaled identity, semantically. -/
@[blueprint "aux:certified-common-proj-vec"
  (statement := /-- $\Delta_j\,v_j(x)_i=\sum_{i'}(P_j)_{ii'}\,v_j(x)_{i'}$ for every
    assignment $x$ (the scaled prefix identity, with $P_j=B_jM_j$). -/)]
theorem PrefixBasis.den_mul_vec_eq_proj [FinEnum ι] [DecidableEq ι] (B : F.PrefixBasis j)
    (x : X → Bool) (i : ι) :
    B.den * F.vec j x i = ((enum ι).map fun i' => B.proj i i' * F.vec j x i').sum := by
  have h := congrFun (B.den_smul_vec x) i
  rw [Matrix.mulVec_mulVec] at h
  rw [sum_map_enum]
  simpa [Matrix.mulVec, dotProduct, PrefixBasis.proj] using h

/-- The local identity of the step, semantically. -/
@[blueprint "aux:certified-common-proj-step"
  (statement := /-- \emph{The local identity.} For prefix bases of lengths $j<L$ and $j+1$,
    every local assignment $a$ of the block $j$ and all terms $i,i'$:
    $$\bigl(\Delta_{j+1}\,f_{ij}(a)\bigr)\,(P_j)_{ii'}
      =\sum_{i''}\bigl((P_{j+1})_{ii''}\,f_{i''j}(a)\bigr)\,(P_j)_{i''i'} ,$$
    that is $\Delta_{j+1}D_j(a)P_j=P_{j+1}D_j(a)P_j$: the step identity
    $\Delta_{j+1}D_jB_j=B_{j+1}M_{j+1}D_jB_j$ multiplied by $M_j$ on the right. -/)]
theorem PrefixBasis.proj_step [FinEnum ι] [DecidableEq ι] (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (hj : j < L) (x : X → Bool) (i i' : ι) :
    B'.den * F.tab i ⟨j, hj⟩ (Layout.restr blk ⟨j, hj⟩ x) * B.proj i i'
      = ((enum ι).map fun i'' =>
        B'.proj i i'' * F.tab i'' ⟨j, hj⟩ (Layout.restr blk ⟨j, hj⟩ x) * B.proj i'' i').sum := by
  have h : ((B'.den • (Matrix.diagonal (F.diag j x) * B.mat)) * B.inv) i i'
      = ((B'.mat * (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat))) * B.inv) i i' := by
    rw [B.step B' x]
  have e1 : (B'.den • (Matrix.diagonal (F.diag j x) * B.mat)) * B.inv
      = B'.den • (Matrix.diagonal (F.diag j x) * (B.mat * B.inv)) := by
    rw [Matrix.smul_mul, Matrix.mul_assoc]
  have e2 : (B'.mat * (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat))) * B.inv
      = (B'.mat * B'.inv) * (Matrix.diagonal (F.diag j x) * (B.mat * B.inv)) := by
    simp only [Matrix.mul_assoc]
  rw [e1, e2, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply (M := B'.mat * B'.inv)] at h
  simp only [Matrix.diagonal_mul, F.diag_of_lt hj] at h
  rw [sum_map_enum]
  simp only [PrefixBasis.proj]
  rw [mul_assoc, h]
  exact Finset.sum_congr rfl fun i'' _ => (mul_assoc _ _ _).symm

/-- The zero test, semantically. -/
@[blueprint "aux:certified-common-proj-zero"
  (statement := /-- If $f\equiv0$ then $u^TP_L=0$ for every prefix basis of length $L$:
    $\sum_iu_i(P_L)_{ii'}=0$ for all $i'$ (from $u^TB_L=0$). -/)]
theorem PrefixBasis.coeff_proj_eq_zero [Fintype ι] [FinEnum ι] [DecidableEq ι] (B : F.PrefixBasis L)
    (h0 : ∀ x, F.eval x = 0) (i' : ι) :
    ((enum ι).map fun i => F.coeff i * B.proj i i').sum = 0 := by
  have h1 : F.coeff ᵥ* (B.mat * B.inv) = 0 := by
    rw [← Matrix.vecMul_vecMul, (F.eval_eq_zero_iff B).1 h0, Matrix.zero_vecMul]
  have h2 := congrFun h1 i'
  rw [sum_map_enum]
  simpa [Matrix.vecMul, dotProduct, PrefixBasis.proj] using h2

@[blueprint "aux:certified-common-size-of-le-pow"
  (statement := /-- An integer $z$ with $|z|\le2^e$ has at most $e+1$ binary digits. -/)]
theorem natAbs_size_le_of_le_two_pow {z : ℤ} {e : ℕ} (h : z.natAbs ≤ 2 ^ e) :
    z.natAbs.size ≤ e + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e)))

@[blueprint "aux:certified-common-exponent-le"
  (statement := /-- The exponent of the Leibniz bounds is at most $s\,(s+Lw)$:
    $r\,(\beta(r)+\min(j,L)\,w)\le s\,(s+Lw)$ for $r\le s$. -/)]
theorem PrefixBasis.exponent_le [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι] [FinEnum ι]
    (B : F.PrefixBasis j) :
    B.rank * (B.rank.size + min j L * F.width)
      ≤ Fintype.card ι * (Fintype.card ι + L * F.width) := by
  have hr := B.rank_le_card
  have hs : B.rank.size ≤ B.rank := Nat.size_le.2 Nat.lt_two_pow_self
  exact Nat.mul_le_mul hr (Nat.add_le_add (hs.trans hr)
    (Nat.mul_le_mul_right _ (min_le_right j L)))

@[blueprint "aux:certified-common-den-pow"
  (statement := /-- $|\Delta_j|\le2^{s(s+Lw)}$. -/)]
theorem PrefixBasis.natAbs_den_le_pow [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι]
    (B : F.PrefixBasis j) :
    B.den.natAbs ≤ 2 ^ (Fintype.card ι * (Fintype.card ι + L * F.width)) :=
  B.natAbs_den_le.trans (Nat.pow_le_pow_right (by norm_num) B.exponent_le)

@[blueprint "aux:certified-common-inv-pow"
  (statement := /-- $|(M_j)_{hi}|\le2^{s(s+Lw)}$. -/)]
theorem PrefixBasis.natAbs_inv_le_pow [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι] [DecidableEq ι]
    (B : F.PrefixBasis j) (h : Fin B.rank) (i : ι) :
    (B.inv h i).natAbs ≤ 2 ^ (Fintype.card ι * (Fintype.card ι + L * F.width)) :=
  (B.natAbs_inv_le h i).trans (Nat.pow_le_pow_right (by norm_num) B.exponent_le)

@[blueprint "aux:certified-common-mat-pow"
  (statement := /-- $|(B_j)_{ih}|\le2^{Lw}$: the entries of $B_j$ are entries of reachable
    vectors, products of at most $L$ table entries. -/)]
theorem PrefixBasis.natAbs_mat_le_pow [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι]
    (B : F.PrefixBasis j) (i : ι) (h : Fin B.rank) :
    (B.mat i h).natAbs ≤ 2 ^ (L * F.width) := by
  have h1 : |F.vec j (B.pre h) i| ≤ (2 ^ F.width - 1 : ℤ) ^ min j L :=
    F.abs_vec_le F.tabBound_width j (B.pre h) i
  have h2 : (0 : ℤ) ≤ 2 ^ F.width - 1 := by
    have : (1 : ℤ) ≤ 2 ^ F.width := one_le_pow₀ (by norm_num)
    omega
  have h3 : (2 ^ F.width - 1 : ℤ) ^ min j L ≤ (2 ^ F.width) ^ min j L :=
    pow_le_pow_left₀ h2 (by omega) _
  have h4 : ((2 : ℤ) ^ F.width) ^ min j L ≤ (2 ^ F.width) ^ L :=
    pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (min_le_right j L)
  have h5 : |F.vec j (B.pre h) i| ≤ (2 : ℤ) ^ (L * F.width) := by
    rw [mul_comm, pow_mul]
    exact h1.trans (h3.trans h4)
  rw [Int.abs_eq_natAbs] at h5
  have h6 : B.mat i h = F.vec j (B.pre h) i := rfl
  rw [h6]
  exact_mod_cast h5

@[blueprint "aux:certified-common-proj-pow"
  (statement := /-- $|(P_j)_{ii'}|\le2^{s+Lw+s(s+Lw)}$. -/)]
theorem PrefixBasis.natAbs_proj_le_pow [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι] [DecidableEq ι]
    (B : F.PrefixBasis j) (i i' : ι) :
    (B.proj i i').natAbs
      ≤ 2 ^ (Fintype.card ι + L * F.width + Fintype.card ι * (Fintype.card ι + L * F.width)) := by
  have h1 : (B.proj i i').natAbs ≤ ∑ h : Fin B.rank, (B.mat i h * B.inv h i').natAbs := by
    rw [PrefixBasis.proj, Matrix.mul_apply]
    exact Int.natAbs_sum_le _ _
  have h2 : ∑ h : Fin B.rank, (B.mat i h * B.inv h i').natAbs
      ≤ ∑ _h : Fin B.rank, 2 ^ (L * F.width) *
        2 ^ (Fintype.card ι * (Fintype.card ι + L * F.width)) :=
    Finset.sum_le_sum fun h _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (B.natAbs_mat_le_pow i h) (B.natAbs_inv_le_pow h i')
  have h3 : B.rank ≤ 2 ^ Fintype.card ι := B.rank_le_card.trans Nat.lt_two_pow_self.le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  calc (B.proj i i').natAbs
      ≤ B.rank * (2 ^ (L * F.width) * 2 ^ (Fintype.card ι * (Fintype.card ι + L * F.width))) :=
        h1.trans h2
    _ ≤ 2 ^ Fintype.card ι *
        (2 ^ (L * F.width) * 2 ^ (Fintype.card ι * (Fintype.card ι + L * F.width))) :=
        Nat.mul_le_mul_right _ h3
    _ = 2 ^ (Fintype.card ι + L * F.width +
        Fintype.card ι * (Fintype.card ι + L * F.width)) := by
        rw [pow_add, pow_add, mul_assoc]

@[blueprint "aux:certified-common-den-le-budget"
  (statement := /-- $\Delta_j$ has at most $\mathrm{bud}(F)$ binary digits. -/)]
theorem PrefixBasis.size_den_le_flatBudget [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι]
    (B : F.PrefixBasis j) :
    B.den.natAbs.size ≤ F.flatBudget := by
  have h := natAbs_size_le_of_le_two_pow B.natAbs_den_le_pow
  unfold flatBudget
  omega

@[blueprint "aux:certified-common-inv-le-budget"
  (statement := /-- Every entry of $M_j$ has at most $\mathrm{bud}(F)$ binary digits. -/)]
theorem PrefixBasis.size_inv_le_flatBudget [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι]
    [DecidableEq ι] (B : F.PrefixBasis j) (h : Fin B.rank) (i : ι) :
    (B.inv h i).natAbs.size ≤ F.flatBudget := by
  have h := natAbs_size_le_of_le_two_pow (B.natAbs_inv_le_pow h i)
  unfold flatBudget
  omega

@[blueprint "aux:certified-common-mat-le-budget"
  (statement := /-- Every entry of $B_j$ has at most $\mathrm{bud}(F)$ binary digits. -/)]
theorem PrefixBasis.size_mat_le_flatBudget [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι]
    (B : F.PrefixBasis j) (i : ι) (h : Fin B.rank) :
    (B.mat i h).natAbs.size ≤ F.flatBudget := by
  have h := natAbs_size_le_of_le_two_pow (B.natAbs_mat_le_pow i h)
  unfold flatBudget
  omega

@[blueprint "aux:certified-common-proj-le-budget"
  (statement := /-- Every entry of $P_j$ has at most $\mathrm{bud}(F)$ binary digits. -/)]
theorem PrefixBasis.size_proj_le_flatBudget [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι]
    [DecidableEq ι] (B : F.PrefixBasis j) (i i' : ι) :
    (B.proj i i').natAbs.size ≤ F.flatBudget := by
  have h := natAbs_size_le_of_le_two_pow (B.natAbs_proj_le_pow i i')
  unfold flatBudget
  omega

@[blueprint "aux:certified-common-rank-le-budget"
  (statement := /-- The number $r_j$ of columns of $B_j$ is at most $\mathrm{bud}(F)$. -/)]
theorem PrefixBasis.rank_le_flatBudget [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι]
    [FinEnum ι]
    (B : F.PrefixBasis j) :
    (List.finRange B.rank).length ≤ F.flatBudget := by
  have h := B.rank_le_card
  rw [List.length_finRange]
  unfold flatBudget
  omega

end Constants

/-! ## The flattened judgements -/

section Flat

variable [Fintype X] [FinEnum X] [DecidableEq X]

/-- The flattened scaled prefix identity `Δ_j · V_{j,i} = ∑_{i'} (P_j)_{ii'} · V_{j,i'}`. -/
@[blueprint "aux:certified-common-flat-judgement"
  (statement := /-- The \emph{flattened prefix identity} of level $j$ and term $i$, for a
    family of prefix bases: the judgement
    $$\Rightarrow\underline{\Delta_j}\cdot V_{j,i}
      =\sum\bigl(\underline{(P_j)_{ii'}}\cdot V_{j,i'}\bigr)_{i'\in I},\qquad P_j=B_jM_j .$$
    It is the entry $i$ of $\Delta_jv_j=B_jM_jv_j$ with the two matrices multiplied; its
    expressions have operation depth $\le3$. -/)]
noncomputable def flatJ [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι) : Judgement X :=
  [] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
    (.sum ((enum ι).map fun i' => .mul (.const ((B j).proj i i')) (F.vecExpr j i')))]

omit [Fintype X] in
/-- The recurrence `V_{j+1,i} = V_{j,i} · Tab_{f_{ij}}(X_j)`: one axiom. -/
@[blueprint "aux:certified-common-flat-rec"
  (statement := /-- For $j<L$ and $c\ge2$:
    $\mathsf{Cert}[c,\ 2|V_{j,i}|+2|\mathrm{Tab}_{f_{ij}}(X_j)|+3]\vdash_{\mathcal H}\
    \Rightarrow V_{j+1,i}=V_{j,i}\cdot\mathrm{Tab}_{f_{ij}}(X_j)$ (the recurrence axiom for a
    product with one more factor; the prefix products are flat products, not nested
    ones). -/)]
theorem flat_rec (F : BlockProduct blk ι) {j : ℕ} (hj : j < L) (i : ι)
    (H : Set (Judgement X)) {c : ℕ} (hc : 2 ≤ c) :
    Derives H c (2 * (F.vecExpr j i).size + 2 * (F.tabExpr i ⟨j, hj⟩).size + 3)
      ([] ⟹ᶜ [.eq (F.vecExpr (j + 1) i) (.mul (F.vecExpr j i) (F.tabExpr i ⟨j, hj⟩))]) := by
  have hd := Od.list_map (l := (List.finRange L).filter fun k : Fin L => (k : ℕ) < j)
    (f := fun k => F.tabExpr i k) (n := 0) fun _ => le_rfl
  have h := Derives.ax (H := H) (c := c)
    (.prodSnoc (((List.finRange L).filter fun k : Fin L => (k : ℕ) < j).map
      fun k => F.tabExpr i k) (F.tabExpr i ⟨j, hj⟩))
    (by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth,
        Expr.opDepthList_append, Expr.opDepthList, opDepth_tabExpr]
      omega)
  rw [vecExpr_succ F hj i]
  refine h.mono_cost ?_
  simp only [Axiom.cost, Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons,
    Atom.sizeList_nil, Atom.size, Expr.size, Expr.sizeList_append, Expr.sizeList, vecExpr]
  omega

/-- A line of level `j`, from the hypotheses. -/
@[blueprint "aux:certified-common-flat-hyp"
  (statement := /-- There are absolute constants $C,K$ such that, if the flattened prefix
    identity of level $j$ and term $i$ is a hypothesis of $\mathcal H$:
    $\mathsf{Cert}[6,\ C\,\mathrm{bud}(F)^K]\vdash_{\mathcal H}\ \Rightarrow
    \underline{\Delta_j}\cdot V_{j,i}=\sum(\underline{(P_j)_{ii'}}\cdot V_{j,i'})_{i'}$ (the
    cost is the weight of the judgement). -/)]
theorem flat_hyp : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (H : Set (Judgement X)) (i : ι),
    flatJ F B j i ∈ H →
    Derives H 6 (C * F.flatBudget ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
        (.sum ((enum ι).map fun i' => .mul (.const ((B j).proj i i')) (F.vecExpr j i')))]) :=
  ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j H i hH => by
    have hW := F.one_le_flatBudget
    have hl := F.length_enum_le_flatBudget
    have hΔ := (B j).size_den_le_flatBudget
    have hP := (B j).size_proj_le_flatBudget
    have hV := F.size_vecExpr_le_flatBudget j
    have hdV := F.opDepth_vecExpr_le j
    refine (Lin.hyp_eq hH (by cert_od) (by cert_od)).mono_cost ?_
    cert_bd⟩

/-- Level `0`: a closed identity. -/
@[blueprint "aux:certified-common-flat-base"
  (statement := /-- \emph{Level $0$.} There are absolute constants $C,K$ with
    $\mathsf{Cert}[6,\ C\,\mathrm{bud}(F)^K]\vdash_{\mathcal H}$ the flattened prefix identity
    of level $0$, for every term $i$: all the $V_{0,i'}$ are empty products, so the identity
    is closed and is one truth-table axiom without variables. -/)]
theorem flat_base : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (i : ι),
    Derives H 6 (C * F.flatBudget ^ K) (flatJ F B 0 i) :=
  ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B H i => by
    have hW := F.one_le_flatBudget
    have hl := F.length_enum_le_flatBudget
    have hΔ := (B 0).size_den_le_flatBudget
    have hP := (B 0).size_proj_le_flatBudget
    have hV := F.size_vecExpr_le_flatBudget 0
    have hdV := F.opDepth_vecExpr_le 0
    have hv : ∀ i' : ι, (F.vecExpr 0 i').vars = [] := fun i' => by
      rw [vecExpr_zero]
      rfl
    have h := Derives.closed_eq (H := H) (c := 6) (Γ := [])
      (.mul (.const (B 0).den) (F.vecExpr 0 i))
      (.sum ((enum ι).map fun i' => .mul (.const ((B 0).proj i i')) (F.vecExpr 0 i')))
      (by simp only [Expr.vars, hv, List.append_nil])
      (Lin.varsList_map_eq_nil _ _ fun i' => by simp only [Expr.vars, hv, List.append_nil])
      (fun σ => by
        rw [Lin.eval_sum_map]
        simp only [Expr.eval, eval_vecExpr]
        exact (B 0).den_mul_vec_eq_proj σ i)
      (Example.depthList_nil_le 6) (by cert_od)
    refine h.mono_cost ?_
    cert_bd⟩

/-- The local identity of the step: a truth table on the variables of the block `j`. -/
@[blueprint "aux:certified-common-flat-tt"
  (statement := /-- \emph{The local truth tables.} There are absolute constants $C,K$ such
    that for $j<L$ and all terms $i,i'$:
    $$\mathsf{Cert}[6,\ C\,\mathrm{bud}(F)^K]\vdash_{\mathcal H}\ \Rightarrow
      (\underline{\Delta_{j+1}}\cdot T_{ij})\cdot\underline{(P_j)_{ii'}}
      =\sum\bigl((\underline{(P_{j+1})_{ii''}}\cdot T_{i''j})\cdot\underline{(P_j)_{i''i'}}
      \bigr)_{i''\in I},\qquad T_{ij}=\mathrm{Tab}_{f_{ij}}(X_j):$$
    one truth-table axiom on the $|X_j|$ variables of the block $j$ (cost $2^{|X_j|}$ times
    the weight). (Paper: ``the identities have polynomial-size, fixed-depth
    integer-arithmetic derivations from local truth-table equalities''.) -/)]
theorem flat_tt : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L) (H : Set (Judgement X)) (i i' : ι),
    Derives H 6 (C * F.flatBudget ^ K)
      ([] ⟹ᶜ [.eq
        (.mul (.mul (.const (B (j + 1)).den) (F.tabExpr i ⟨j, hj⟩)) (.const ((B j).proj i i')))
        (.sum ((enum ι).map fun i'' =>
          .mul (.mul (.const ((B (j + 1)).proj i i'')) (F.tabExpr i'' ⟨j, hj⟩))
            (.const ((B j).proj i'' i'))))]) :=
  ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j hj H i i' => by
    have hW := F.one_le_flatBudget
    have hl := F.length_enum_le_flatBudget
    have hΔ := (B (j + 1)).size_den_le_flatBudget
    have hP := (B j).size_proj_le_flatBudget
    have hP' := (B (j + 1)).size_proj_le_flatBudget
    have hT : ∀ i, (F.tabExpr i ⟨j, hj⟩).size ≤ F.flatBudget :=
      fun i => F.size_tabExpr_le_flatBudget i _
    have h2 := F.two_pow_blockVars_le_flatBudget ⟨j, hj⟩
    have hdT : ∀ i, (F.tabExpr i ⟨j, hj⟩).opDepth ≤ 0 := fun i => le_rfl
    have h := Derives.tt_eq (H := H) (c := 6) (Layout.blockVars blk ⟨j, hj⟩)
      (.mul (.mul (.const (B (j + 1)).den) (F.tabExpr i ⟨j, hj⟩)) (.const ((B j).proj i i')))
      (.sum ((enum ι).map fun i'' =>
        .mul (.mul (.const ((B (j + 1)).proj i i'')) (F.tabExpr i'' ⟨j, hj⟩))
          (.const ((B j).proj i'' i'))))
      (by simp [Expr.vars, vars_tabExpr])
      (Lin.varsList_map_subset _ _ _ fun i'' => by simp [Expr.vars, vars_tabExpr])
      (fun σ => by
        rw [Lin.eval_sum_map]
        simp only [Expr.eval, eval_tabExpr]
        exact (B j).proj_step (B (j + 1)) hj σ i i')
      (by cert_od)
    refine h.mono_cost ?_
    cert_bd⟩

/-- The step `j → j + 1` of the flattened prefix identities. -/
@[blueprint "aux:certified-common-flat-step"
  (statement := /-- \textbf{The step of the flattened prefix identities.} There are absolute
    constants $C,K$ such that for $j<L$: if the flattened prefix identities of level $j$ (all
    terms) are hypotheses of $\mathcal H$, then for every term $i$
    $$\mathsf{Cert}[6,\ C\,\mathrm{bud}(F)^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline{\Delta_{j+1}}\cdot V_{j+1,i}
      =\sum\bigl(\underline{(P_{j+1})_{ii''}}\cdot V_{j+1,i''}\bigr)_{i''\in I}.$$
    This is the abstract step with the recurrence axiom, the lines of level $j$ and the local
    truth tables on the block $j$; one cancellation of $\Delta_j\ne0$. -/)]
theorem flat_step : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ), j < L → ∀ (H : Set (Judgement X)),
    (∀ i, flatJ F B j i ∈ H) → ∀ i, Derives H 6 (C * F.flatBudget ^ K) (flatJ F B (j + 1) i) := by
  obtain ⟨C₁, K₁, hstep⟩ := Lin.basis_step.{u, v}
  obtain ⟨C₂, K₂, hhyp⟩ := flat_hyp.{u, v}
  obtain ⟨C₃, K₃, htt⟩ := flat_tt.{u, v}
  exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j hj H hH i => by
    have hW := F.one_le_flatBudget
    have hl := F.length_enum_le_flatBudget
    have hV := F.size_vecExpr_le_flatBudget
    have hT := F.size_tabExpr_le_flatBudget
    have hle : F.flatBudget ≤ 4 * F.flatBudget + 3 +
        (C₂ * F.flatBudget ^ K₂ + C₃ * F.flatBudget ^ K₃) := by omega
    have h := hstep H 6 (enum ι) (B j).den (B (j + 1)).den (B j).proj (B (j + 1)).proj
      (F.vecExpr j) (F.vecExpr (j + 1)) (fun i => F.tabExpr i ⟨j, hj⟩)
      (4 * F.flatBudget + 3 + (C₂ * F.flatBudget ^ K₂ + C₃ * F.flatBudget ^ K₃))
      (by omega) le_rfl (hl.trans hle) ((B j).size_den_le_flatBudget.trans hle)
      ((B (j + 1)).size_den_le_flatBudget.trans hle)
      (fun i i' => ((B j).size_proj_le_flatBudget i i').trans hle)
      (fun i i' => ((B (j + 1)).size_proj_le_flatBudget i i').trans hle)
      (fun i => (hV j i).trans hle) (fun i => (hV (j + 1) i).trans hle)
      (fun i => (hT i ⟨j, hj⟩).trans hle) (F.opDepth_vecExpr_le j)
      (F.opDepth_vecExpr_le (j + 1)) (fun i => le_rfl) (B j).den_ne_zero
      (fun i => (F.flat_rec hj i H (by norm_num)).mono_cost (by
        have := hV j i
        have := hT i ⟨j, hj⟩
        omega))
      (fun i => (hhyp F B j H i (hH i)).mono_cost (by omega))
      (fun i i' => (htt F B j hj H i i').mono_cost (by omega))
      i
    refine h.mono_cost ?_
    clear hle h
    cert_bd⟩

/-- **All levels of the flattened prefix identities**, with sharing. -/
@[blueprint "aux:certified-common-flat-levels"
  (statement := /-- \textbf{The flattened prefix identities of all levels.} There are
    absolute constants $C,K$ such that for every representation $F$ with $L$ blocks, every
    family of prefix bases and every $j\le L$: whatever is derivable (at operation depth $6$,
    cost $s$) from the flattened prefix identities of level $j$ as hypotheses is derivable
    without hypotheses at the cost $C\,\mathrm{bud}(F)^K+s$. Induction on $j$ in which the
    identities of a level are derived once and are lines for the next level: the cost is
    $s\cdot t_0+j\cdot s\cdot t$ for the costs $t_0$, $t$ of level $0$ and of one step, and no
    expression grows with $j$ (the prefix products are flat). -/)]
theorem flat_levels : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ), j ≤ L → ∀ (G : Judgement X) (s : ℕ),
    Derives (∅ ∪ {J' | J' ∈ (enum ι).map (flatJ F B j)}) 6 s G →
    Derives ∅ 6 (C * F.flatBudget ^ K + s) G := by
  obtain ⟨C₀, K₀, hbase⟩ := flat_base.{u, v}
  obtain ⟨C₁, K₁, hstep⟩ := flat_step.{u, v}
  exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j hj G s hG => by
    have hW := F.one_le_flatBudget
    have hl := F.length_enum_le_flatBudget
    have hjW : j ≤ F.flatBudget := hj.trans F.blocks_le_flatBudget
    have h := Lin.chain_levels (H := (∅ : Set (Judgement X))) (c := 6)
      (fun j => (enum ι).map (flatJ F B j)) (C₀ * F.flatBudget ^ K₀) (C₁ * F.flatBudget ^ K₁)
      L (enum ι).length (fun j _ => by simp)
      (fun J hJ => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hJ
        exact hbase F B ∅ i)
      (fun j hj J hJ => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hJ
        exact hstep F B j hj _
          (fun i => Or.inr (List.mem_map.2 ⟨i, mem_enum i, rfl⟩)) i)
      j hj G s hG
    refine h.mono_cost (Nat.add_le_add_right ?_ s)
    cert_bd⟩

/-- Every flattened prefix identity of a level `j ≤ L`, without hypotheses. -/
@[blueprint "aux:certified-common-flat-line"
  (statement := /-- There are absolute constants $C,K$ such that for every representation
    $F$ with $L$ blocks, every family of prefix bases, every $j\le L$ and every term $i$:
    $$\mathsf{Cert}[6,\ C\,\mathrm{bud}(F)^K]\vdash\ \Rightarrow
      \underline{\Delta_j}\cdot V_{j,i}
      =\sum\bigl(\underline{(P_j)_{ii'}}\cdot V_{j,i'}\bigr)_{i'\in I}$$
    (the induction with sharing, and the line $(j,i)$ as a hypothesis). -/)]
theorem flat_line : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ), j ≤ L → ∀ i : ι,
    Derives (∅ : Set (Judgement X)) 6 (C * F.flatBudget ^ K) (flatJ F B j i) := by
  obtain ⟨C₁, K₁, hlev⟩ := flat_levels.{u, v}
  obtain ⟨C₂, K₂, hhyp⟩ := flat_hyp.{u, v}
  exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j hj i => by
    have hW := F.one_le_flatBudget
    refine (hlev F B j hj _ _ (hhyp F B j _ i
      (Or.inr (List.mem_map.2 ⟨i, mem_enum i, rfl⟩)))).mono_cost ?_
    cert_bd⟩

/-- From a flattened line to the form of the statement of `lem:basis`. -/
@[blueprint "aux:certified-common-stated-of-flat"
  (statement := /-- \emph{From the flattened identity to the statement of
    \texttt{lem:basis}.} There are absolute constants $C,K$ such that, if the flattened
    prefix identity of level $j$ and term $i$ is a hypothesis of $\mathcal H$:
    $$\mathsf{Cert}[6,\ C\,\mathrm{bud}(F)^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline{\Delta_j}\cdot V_{j,i}
      =\sum\bigl(\underline{(B_j)_{ih}}\cdot C_{j,h}\bigr)_{h<r_j},\qquad
      C_{j,h}=\sum\bigl(\underline{(M_j)_{hi'}}\cdot V_{j,i'}\bigr)_{i'\in I}:$$
    the composition of the two constant linear combinations is the linear combination with
    the matrix $P_j=B_jM_j$. -/)]
theorem stated_of_flat : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (H : Set (Judgement X)) (i : ι),
    flatJ F B j i ∈ H →
    Derives H 6 (C * F.flatBudget ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
        (.sum ((List.finRange (B j).rank).map fun h =>
          .mul (.const ((B j).mat i h)) (F.coordExpr (B j) h)))]) := by
  obtain ⟨C₁, K₁, hhyp⟩ := flat_hyp.{u, v}
  obtain ⟨C₂, K₂, hcomp⟩ := Lin.lincomb_comp.{u, 0, v}
  exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j H i hH => by
    have hW := F.one_le_flatBudget
    have e1 := hhyp F B j H i hH
    have e2 := hcomp H 6 1 [] (List.finRange (B j).rank) (enum ι) (fun h => (B j).mat i h)
      (fun h i' => (B j).inv h i') (F.vecExpr j) (fun i' => (B j).proj i i') F.flatBudget hW
      (by norm_num) (Example.depthList_nil_le 6) (by simp) (B j).rank_le_flatBudget
      F.length_enum_le_flatBudget (fun h => (B j).size_mat_le_flatBudget i h)
      (fun h i' => (B j).size_inv_le_flatBudget h i')
      (fun i' => (B j).size_proj_le_flatBudget i i') (F.size_vecExpr_le_flatBudget j)
      (F.opDepth_vecExpr_le j) (fun i' => (B j).proj_eq_sum i i')
    refine (Derives.eq_trans e1 (Derives.eq_symm e2)).mono_cost ?_
    clear e1 e2
    have hl := F.length_enum_le_flatBudget
    have hr := (B j).rank_le_flatBudget
    have hΔ := (B j).size_den_le_flatBudget
    have hP := (B j).size_proj_le_flatBudget
    have hM := (B j).size_mat_le_flatBudget
    have hI := (B j).size_inv_le_flatBudget
    have hV := F.size_vecExpr_le_flatBudget j
    cert_bd⟩

end Flat

end BlockProduct

end TC0SubExp
