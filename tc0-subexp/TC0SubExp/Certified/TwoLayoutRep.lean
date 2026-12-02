import TC0SubExp.Certified.TwoLayoutLin
import TC0SubExp.Certified.Common
import TC0SubExp.Certified.RepAlgebra
import TC0SubExp.Certified.Descent
import TC0SubExp.BlockProduct.TwoLayout

/-!
# The certified layer: the levels of the two-layout certificate

Theorem module (helper of `TC0SubExp.Certified.TwoLayout`). Let `F` be a block-product
representation in a layout `blk` with `L` blocks and prefix bases `B_j`, and `G` a
representation of the same function in another layout. With `g^{p}` the syntactic restriction
`[[G]]^{prefixAssign blk j p}` of the expression of `G` to a prefix assignment of the layout of
`F`, the *invariant of level `j`* is the judgement (`BlockProduct.twoJ F G B j`)

`⟹ Δ_j · [[G]] = ∑_h C_{j,h} · [[G]]^{p_{j,h}}`,

with the coordinate expressions `C_{j,h}` of `F` (`BlockProduct.coordExpr`). This module
derives

* `two_test`: the transition tests, `Δ_{j+1} · [[G]]^{(p_{j,k},a)} = ∑_h e_{hk}(a) ·
  [[G]]^{p_{j+1,h}}` with the constants `e_{hk}(a) = (M_{j+1} D_j(a) B_j)_{hk}`: the zero test
  of `thm:common` for `BlockProduct.transDiff` in the layout of `G`, rewritten by the
  representation algebra;
* `two_trans`: the symbolic transitions `Δ_{j+1} · [[G]]^{p_{j,k}} = ∑_h E_{kh} ·
  [[G]]^{p_{j+1,h}}`, where `E_{kh}` (`BlockProduct.transTab`) is the table term of
  `a ↦ e_{hk}(a)` on the variables of the block `j` of `F`: a case split over the assignments
  of that block;
* `two_coord`: the coordinate identities `∑_k C_{j,k} · E_{kh} = Δ_j · C_{j+1,h}`;
* `two_level_succ`: the invariant of level `j + 1` from the invariant of level `j`;
* `two_level_zero`: the invariant of level `0`;
* `two_level_last`: `[[F]] = [[G]]` from the invariant of level `L`
  (`toExpr_restrict_total`: a restriction of `[[G]]` to a total assignment is certifiably the
  constant `g(p)`).

All costs are `C * W ^ K` for a budget `W ≥ max(bud(F), size(G))`
(`BlockProduct.flatBudget`); the operation depth is `Certified.certDepth` because
`Certified.common_cert` is stated with it (the lines of this module have operation depth
`≤ 8`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace BlockProduct

open Certified Cert Matrix

universe u v v'

variable {X : Type u} {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v}
  {κ : Type v'}

/-! ## Constants of the transition -/

section Constants

variable [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι] [FinEnum ι] [DecidableEq ι]
    {F : BlockProduct blk ι}
  {j : ℕ}

@[blueprint "aux:certified-two-coord-le-budget"
  (statement := /-- Every scaled coordinate $c_{j,h}(x)$ has at most $\mathrm{bud}(F)$ binary
    digits. -/)]
theorem PrefixBasis.size_coord_le_flatBudget (B : F.PrefixBasis j) (x : X → Bool)
    (h : Fin B.rank) : (B.coord x h).natAbs.size ≤ F.flatBudget := by
  have h := natAbs_size_le_of_le_two_pow
    ((B.natAbs_coord_le x h).trans (Nat.pow_le_pow_right (by norm_num) B.exponent_le))
  unfold flatBudget
  omega

@[blueprint "aux:certified-two-trans-le-budget"
  (statement := /-- Every entry $(M_{j+1}D_j(x)B_j)_{hk}$ of a transition matrix has at most
    $\mathrm{bud}(F)$ binary digits (it is a scaled coordinate of level $j+1$). -/)]
theorem PrefixBasis.size_trans_le_flatBudget (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (x : X → Bool) (h : Fin B'.rank) (k : Fin B.rank) :
    ((B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k).natAbs.size ≤ F.flatBudget := by
  rw [B.trans_apply B']
  exact B'.size_coord_le_flatBudget _ h

omit [FinEnum X] in
omit [DecidableEq ι] in
@[blueprint "aux:certified-two-rank-enum-le-budget"
  (statement := /-- The enumeration of the $r_j$ columns of a prefix basis has at most
    $\mathrm{bud}(F)$ entries. -/)]
theorem PrefixBasis.length_enum_le_flatBudget (B : F.PrefixBasis j) :
    (enum (Fin B.rank)).length ≤ F.flatBudget := by
  rw [length_enum, Fintype.card_fin]
  exact B.rank_le_card.trans ((length_enum ι).symm.le.trans F.length_enum_le_flatBudget)

end Constants

section Semantic

variable [Fintype ι] [FinEnum ι] [DecidableEq ι] {F : BlockProduct blk ι} {j : ℕ}

/-- The local identity of the coordinate step, semantically. -/
@[blueprint "aux:certified-two-trans-inv"
  (statement := /-- \emph{The local identity of the coordinate step.} For prefix bases of
    lengths $j<L$ and $j+1$, every assignment $x$, every column $h$ of $B_{j+1}$ and every
    term $i$:
    $$\sum_k\bigl(M_{j+1}D_j(x)B_j\bigr)_{hk}\,(M_j)_{ki}
      =\sum_{i'}\bigl((M_{j+1})_{hi'}\,f_{i'j}(x)\bigr)\,(P_j)_{i'i},\qquad P_j=B_jM_j$$
    (associativity of the matrix product). -/)]
theorem PrefixBasis.trans_mul_inv (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1))
    (hj : j < L) (x : X → Bool) (h : Fin B'.rank) (i : ι) :
    ((enum (Fin B.rank)).map fun k =>
        (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k * B.inv k i).sum
      = ((enum ι).map fun i' =>
        B'.inv h i' * F.tab i' ⟨j, hj⟩ (Layout.restr blk ⟨j, hj⟩ x) * B.proj i' i).sum := by
  rw [sum_map_enum, sum_map_enum]
  have h1 : ∑ k, (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k * B.inv k i
      = (B'.inv * (Matrix.diagonal (F.diag j x) * (B.mat * B.inv))) h i := by
    rw [← Matrix.mul_assoc (Matrix.diagonal (F.diag j x)) B.mat B.inv,
      ← Matrix.mul_assoc B'.inv (Matrix.diagonal (F.diag j x) * B.mat) B.inv, Matrix.mul_apply]
  rw [h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Matrix.diagonal_mul, F.diag_of_lt hj, PrefixBasis.proj, mul_assoc]

/-- The two expansions of `uᵀ P_L`. -/
@[blueprint "aux:certified-two-coeff-proj"
  (statement := /-- For a prefix basis of length $L$ and every term $i'$:
    $\sum_iu_i(P_L)_{ii'}=\sum_hf(p_{L,h})\,(M_L)_{hi'}$ (both are $(u^TB_LM_L)_{i'}$, and
    $(u^TB_L)_h=f(p_{L,h})$). -/)]
theorem PrefixBasis.coeff_proj_eq (B : F.PrefixBasis L) (i' : ι) :
    ((enum ι).map fun i => F.coeff i * B.proj i i').sum
      = ((enum (Fin B.rank)).map fun h => F.eval (B.pre h) * B.inv h i').sum := by
  rw [sum_map_enum, sum_map_enum]
  have h1 := congrFun (Matrix.vecMul_vecMul F.coeff B.mat B.inv) i'
  have h2 : ((F.coeff ᵥ* B.mat) ᵥ* B.inv) i' = ∑ h, F.eval (B.pre h) * B.inv h i' := rfl
  have h3 : (F.coeff ᵥ* (B.mat * B.inv)) i' = ∑ i, F.coeff i * B.proj i i' := rfl
  rw [← h2, ← h3, h1]

omit [FinEnum ι] in
@[blueprint "aux:certified-two-sum-coord-zero"
  (statement := /-- For a prefix basis of length $0$ of a representation with at least one
    term, $\sum_hc_{0,h}(x)=\Delta_0$, the sum over the enumeration of the columns. -/)]
theorem PrefixBasis.sum_coord_zero_enum [Nonempty ι] (B : F.PrefixBasis 0) (x : X → Bool) :
    ((enum (Fin B.rank)).map fun h => B.coord x h).sum = B.den := by
  rw [sum_map_enum]
  exact B.sum_coord_zero x

omit [FinEnum ι] in
@[blueprint "aux:certified-two-trans-diff-zero"
  (statement := /-- If $F$ and $G$ represent the same function, every difference
    representation of a transition test is identically zero (completeness of the transition
    tests). -/)]
theorem eval_transDiff_eq_zero [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ)
    (hFG : ∀ x, F.eval x = G.eval x) {j : ℕ} (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (k : Fin B.rank) (y z : X → Bool) :
    (F.transDiff B B' G k y).eval z = 0 := by
  have hfun : F.eval = G.eval := funext hFG
  have hT : F.TransitionTest B B' G.eval := hfun ▸ transitionTest_eval B B'
  exact (transitionTest_iff_transDiff F B B' G).1 hT k y z

end Semantic

/-! ## Sizes -/

section Sizes

variable [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι] [FinEnum ι] [DecidableEq ι]

@[blueprint "aux:certified-two-size-coord"
  (statement := /-- $|C_{j,h}|\le\mathrm{bud}(F)\,(2\,\mathrm{bud}(F)+3)+1$. -/)]
theorem size_coordExpr_le (F : BlockProduct blk ι) {j : ℕ} (B : F.PrefixBasis j)
    (h : Fin B.rank) :
    (F.coordExpr B h).size ≤ F.flatBudget * (2 * F.flatBudget + 3) + 1 := by
  have h1 := sizeList_map_le (enum ι)
    (fun i => Expr.mul (.const (B.inv h i)) (F.vecExpr j i)) (2 * F.flatBudget + 3)
    fun i _ => by
      have := B.size_inv_le_flatBudget h i
      have := F.size_vecExpr_le_flatBudget j i
      simp only [Expr.size]
      omega
  have h2 := Nat.mul_le_mul_right (2 * F.flatBudget + 3) F.length_enum_le_flatBudget
  simp only [coordExpr, Expr.size]
  omega

omit [Fintype X] in
@[blueprint "aux:certified-two-depth-coord"
  (statement := /-- $\mathrm{od}(C_{j,h})\le3$. -/)]
theorem opDepth_coordExpr_le (F : BlockProduct blk ι) {j : ℕ} (B : F.PrefixBasis j)
    (h : Fin B.rank) : (F.coordExpr B h).opDepth ≤ 3 := by
  have hdV := F.opDepth_vecExpr_le j
  unfold coordExpr
  cert_od

omit [Fintype X] in
@[blueprint "aux:certified-two-vars-coord-zero"
  (statement := /-- The coordinate expressions of level $0$ are closed (the prefix products
    of length $0$ are empty products). -/)]
theorem vars_coordExpr_zero (F : BlockProduct blk ι) (B : F.PrefixBasis 0) (h : Fin B.rank) :
    (F.coordExpr B h).vars = [] :=
  Lin.varsList_map_eq_nil _ _ fun i => by
    simp only [Expr.vars, vecExpr_zero, Expr.varsList, List.append_nil]

omit [Fintype X] in
omit [DecidableEq ι] in
@[blueprint "aux:certified-two-size-eval-rep"
  (statement := /-- Every value $f(x)$ of a representation has at most $|[\![F]\!]|^4$ binary
    digits. -/)]
theorem natAbs_size_eval_le (F : BlockProduct blk ι) (x : X → Bool) :
    (F.eval x).natAbs.size ≤ F.toExpr.size ^ 4 := by
  have h := Lin.natAbs_size_eval_le F.toExpr x
  rw [eval_toExpr] at h
  exact h.trans (Nat.pow_le_pow_right (Expr.size_pos _) (by have := F.opDepth_toExpr_le; omega))

@[blueprint "aux:certified-two-size-coeff-proj"
  (statement := /-- Every entry of $u^TP_j$ has at most
    $(\mathrm{bud}(F)\,(2\,\mathrm{bud}(F)+5)+1)^3$ binary digits (it is the value of the
    closed expression $\sum(\underline{u_i}\cdot\underline{(P_j)_{ii'}})_i$). -/)]
theorem PrefixBasis.size_coeff_proj_le {F : BlockProduct blk ι} {j : ℕ} (B : F.PrefixBasis j)
    (i' : ι) :
    ((enum ι).map fun i => F.coeff i * B.proj i i').sum.natAbs.size
      ≤ (F.flatBudget * (2 * F.flatBudget + 5) + 1) ^ 3 := by
  let ex : Expr X := .sum ((enum ι).map fun i => .mul (.const (F.coeff i)) (.const (B.proj i i')))
  have hval : ex.eval (fun _ => false) = ((enum ι).map fun i => F.coeff i * B.proj i i').sum := by
    rw [Lin.eval_sum_map]
    rfl
  have hsize : ex.size ≤ F.flatBudget * (2 * F.flatBudget + 5) + 1 := by
    have h1 := sizeList_map_le (enum ι)
      (fun i => (Expr.mul (.const (F.coeff i)) (.const (B.proj i i')) : Expr X))
      (2 * F.flatBudget + 5) fun i _ => by
        have := F.size_coeff_le_flatBudget i
        have := B.size_proj_le_flatBudget i i'
        simp only [Expr.size]
        omega
    have h2 := Nat.mul_le_mul_right (2 * F.flatBudget + 5) F.length_enum_le_flatBudget
    simp only [ex, Expr.size]
    omega
  have hdepth : ex.opDepth ≤ 2 := by
    simp only [ex]
    cert_od
  have h := Lin.natAbs_size_eval_le ex (fun _ => false)
  rw [hval] at h
  calc _ ≤ ex.size ^ (ex.opDepth + 1) := h
    _ ≤ ex.size ^ 3 := Nat.pow_le_pow_right (Expr.size_pos _) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hsize 3

end Sizes

/-! ## The tables of the transition coefficients -/

section TransTab

variable [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι] [FinEnum ι] [DecidableEq ι]

/-- The table term of the entry `(M_{j+1} D_j(X_j) B_j)_{hk}` of the transition matrix, on
the variables of the block `j`. -/
@[blueprint "aux:certified-two-trans-tab"
  (statement := /-- For prefix bases of lengths $j<L$ and $j+1$, a column $k$ of $B_j$ and a
    column $h$ of $B_{j+1}$: the table term
    $E_{kh}:=\mathrm{Tab}_{a\mapsto(M_{j+1}D_j(a)B_j)_{hk}}(X_j)$ on the variables of the
    block $j$, the symbolic coefficient of the transition
    $\Delta_{j+1}\,g(p_{j,k},X_j,z)=\sum_h(M_{j+1}D_j(X_j)B_j)_{hk}\,g(p_{j+1,h},z)$.
    Operation depth $0$. -/)]
noncomputable def transTab (F : BlockProduct blk ι) {j : ℕ} (hj : j < L) (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (k : Fin B.rank) (h : Fin B'.rank) : Expr X :=
  tabOf (Layout.blockVars blk ⟨j, hj⟩) fun x =>
    (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k

variable (F : BlockProduct blk ι) {j : ℕ} (hj : j < L) (B : F.PrefixBasis j)
  (B' : F.PrefixBasis (j + 1))

omit [Fintype X] [FinEnum ι] in
@[blueprint "aux:certified-two-trans-tab-eval"
  (statement := /-- $\mathrm{eval}_\sigma(E_{kh})=(M_{j+1}D_j(\sigma)B_j)_{hk}$. -/)]
theorem eval_transTab (k : Fin B.rank) (h : Fin B'.rank) (σ : X → Bool) :
    (F.transTab hj B B' k h).eval σ
      = (B'.inv * (Matrix.diagonal (F.diag j σ) * B.mat)) h k := by
  refine eval_tabOf _ _ (fun x y hxy => ?_) σ
  rw [F.diag_congr fun v hv => hxy v ((Layout.mem_blockVars blk ⟨j, hj⟩ v).2 (Fin.ext hv))]

omit [Fintype X] [FinEnum ι] in
@[blueprint "aux:certified-two-trans-tab-vars"
  (statement := /-- The variables of $E_{kh}$ are the variables of the block $j$. -/)]
theorem vars_transTab (k : Fin B.rank) (h : Fin B'.rank) :
    (F.transTab hj B B' k h).vars = Layout.blockVars blk ⟨j, hj⟩ := rfl

omit [Fintype X] [FinEnum ι] in
@[blueprint "aux:certified-two-trans-tab-depth"
  (statement := /-- $\mathrm{od}(E_{kh})=0$. -/)]
theorem opDepth_transTab (k : Fin B.rank) (h : Fin B'.rank) :
    (F.transTab hj B B' k h).opDepth = 0 := rfl

@[blueprint "aux:certified-two-trans-tab-size"
  (statement := /-- $|E_{kh}|\le\mathrm{bud}(F)\,(\mathrm{bud}(F)+2)$. -/)]
theorem size_transTab_le (k : Fin B.rank) (h : Fin B'.rank) :
    (F.transTab hj B B' k h).size ≤ F.flatBudget * (F.flatBudget + 2) := by
  simp only [transTab, tabOf, Expr.size]
  refine Nat.mul_le_mul (F.two_pow_blockVars_le_flatBudget ⟨j, hj⟩)
    (Nat.add_le_add_right (Finset.sup_le fun a _ => ?_) 2)
  exact B.size_trans_le_flatBudget B' _ h k

end TransTab

/-! ## The difference representations of the transition tests -/

section TransDiff

variable [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι] [FinEnum ι] [DecidableEq ι]
    [Fintype κ] [FinEnum κ]

omit [FinEnum X] [FinEnum ι] [FinEnum κ] in
@[blueprint "aux:certified-two-trans-diff-width"
  (statement := /-- If $\Delta_{j+1}$ and the entries of the transition matrix have at most
    $b$ binary digits, the difference representation of a transition test has width at most
    $w(G)+b$. -/)]
theorem width_transDiff_le (F : BlockProduct blk ι) (G : BlockProduct blk' κ) {j : ℕ}
    (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) (k : Fin B.rank) (y : X → Bool) (b : ℕ)
    (hΔ : B'.den.natAbs.size ≤ b)
    (hk : ∀ h, ((B'.inv * (Matrix.diagonal (F.diag j y) * B.mat)) h k).natAbs.size ≤ b) :
    (F.transDiff B B' G k y).width ≤ G.width + b := by
  have hpow : 2 ^ G.width ≤ 2 ^ (G.width + b) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  rw [width_le_iff]
  constructor
  · rintro (i | ⟨h, i⟩)
    · change (B'.den * G.coeff i).natAbs < _
      rw [Int.natAbs_mul, pow_add, mul_comm]
      exact Nat.mul_lt_mul'' (G.natAbs_coeff_lt i) (Nat.size_le.1 hΔ)
    · change (-1 * ((B'.inv * (Matrix.diagonal (F.diag j y) * B.mat)) h k * G.coeff i)).natAbs
        < _
      rw [neg_one_mul, Int.natAbs_neg, Int.natAbs_mul, pow_add, mul_comm]
      exact Nat.mul_lt_mul'' (G.natAbs_coeff_lt i) (Nat.size_le.1 (hk h))
  · rintro (i | ⟨h, i⟩) j' a
    · exact lt_of_lt_of_le (G.natAbs_tab_lt i j' _) hpow
    · exact lt_of_lt_of_le (G.natAbs_tab_lt i j' _) hpow

omit [FinEnum κ] in
@[blueprint "aux:certified-two-trans-diff-size"
  (statement := /-- The difference representation of a transition test of level $j$ has
    explicit size at most $(r_{j+1}+1)\,(\mathrm{bud}(F)+1)\,\mathrm{size}(G)$: it has
    $(1+r_{j+1})\,s_G$ terms in the layout of $G$, and its width is at most
    $w(G)+\mathrm{bud}(F)$. -/)]
theorem size_transDiff_le (F : BlockProduct blk ι) (G : BlockProduct blk' κ) {j : ℕ}
    (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) (k : Fin B.rank) (y : X → Bool) :
    (F.transDiff B B' G k y).size ≤ (B'.rank + 1) * (F.flatBudget + 1) * G.size := by
  have hw := width_transDiff_le F G B B' k y F.flatBudget B'.size_den_le_flatBudget
    fun h => B.size_trans_le_flatBudget B' y h k
  have hcard : Fintype.card (κ ⊕ (Σ _ : Fin B'.rank, κ)) = (B'.rank + 1) * Fintype.card κ := by
    rw [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  have h1 : (F.transDiff B B' G k y).width + 1 ≤ (F.flatBudget + 1) * (G.width + 1) := by
    nlinarith [Nat.zero_le (F.flatBudget * G.width)]
  unfold size
  rw [hcard]
  calc (B'.rank + 1) * Fintype.card κ * (1 + Layout.cells blk')
        * ((F.transDiff B B' G k y).width + 1)
      ≤ (B'.rank + 1) * Fintype.card κ * (1 + Layout.cells blk')
        * ((F.flatBudget + 1) * (G.width + 1)) := Nat.mul_le_mul_left _ h1
    _ = (B'.rank + 1) * (F.flatBudget + 1)
        * (Fintype.card κ * (1 + Layout.cells blk') * (G.width + 1)) := by ring

end TransDiff

/-! ## Restrictions of the expression of a representation -/

section Restrictions

@[blueprint "aux:certified-two-prefix-or-block"
  (statement := /-- For $j<L$, a prefix assignment $p$ of length $j$ and an assignment $a$:
    fixing the blocks $<j$ to $p$ and then the block $j$ to $a$ is fixing the blocks $<j+1$
    to $(p_{<j},a_j)$. -/)]
theorem prefixAssign_or_block (blk : X → Fin L) {j : ℕ} (hj : j < L) (p a : X → Bool) :
    (fun v => (Layout.prefixAssign blk j p v).or
        (if blk v = ⟨j, hj⟩ then some (a v) else none))
      = Layout.prefixAssign blk (j + 1) (Layout.mix blk j p a) := by
  funext v
  simp only [Layout.prefixAssign, Layout.mix]
  by_cases h1 : (blk v : ℕ) < j
  · have h2 : (blk v : ℕ) < j + 1 := by omega
    simp [h1, h2]
  · by_cases h3 : blk v = ⟨j, hj⟩
    · simp [h3]
    · have h2 : ¬ (blk v : ℕ) < j + 1 := fun h => h3 (Fin.ext (by simp only; omega))
      simp [h1, h2, h3]

variable [Fintype X] [FinEnum X] [DecidableEq X]

/-- The expression of a representation equals its restriction by the empty assignment. -/
@[blueprint "aux:certified-two-restrict-none"
  (statement := /-- There are absolute constants $C,K$ such that for every representation
    $G$, every partial assignment $\rho$ that fixes no variable, every $c\ge3$ and every
    $W\ge\max(1,\mathrm{size}(G))$:
    $\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow[\![G]\!]=[\![G]\!]^\rho$
    (congruence under no literal: the two expressions differ in the table functions on lists
    of the wrong length only). -/)]
theorem toExpr_eq_restrict_none : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L' : ℕ} {blk' : X → Fin L'} {κ : Type v'} [Fintype κ] [FinEnum κ] (G : BlockProduct blk' κ)
    (H : Set (Judgement X)) (c : ℕ) (ρ : X → Option Bool) (W : ℕ),
    1 ≤ W → 3 ≤ c → G.size ≤ W → (∀ v, ρ v = none) →
    Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq G.toExpr (G.toExpr.restrict ρ)]) :=
  ⟨_, _, fun {X} _ _ _ {L'} {blk'} {κ} _ _ G H c ρ W hW hc hG hρ => by
    have hd := G.opDepth_toExpr_le
    have h := Derives.restrict_eq (H := H) (c := c) (Γ := []) G.toExpr ρ
      (fun v _ b hb => by rw [hρ v] at hb; exact absurd hb (by simp))
      (Example.depthList_nil_le c) (by omega)
    refine h.mono_cost ?_
    have hs := G.size_toExpr_le
    cert_bd⟩

/-- A restriction of the expression of a representation to a total assignment is certifiably
the constant value. -/
@[blueprint "aux:certified-two-restrict-total"
  (statement := /-- \textbf{Closed restrictions.} There are absolute constants $C,K$ such
    that for every representation $G$, every assignment $p$ of all variables (as a partial
    assignment $\rho$), every $c\ge3$ and every $W\ge\max(1,\mathrm{size}(G))$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      [\![G]\!]^{\rho}=\underline{g(p)} .$$
    The restricted expression still contains all variables; $[\![G]\!]^\rho=[\![G^\rho]\!]$,
    every table of $G^\rho$ is a constant function (one truth table per table), and the
    resulting closed expression is evaluated. (Paper, proof of \texttt{thm:two}: ``at $j=L$
    the right side contains only the constants $g(p_{L,h})$''.) -/)]
theorem toExpr_restrict_total : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L' : ℕ} {blk' : X → Fin L'} {κ : Type v'} [Fintype κ] [FinEnum κ] (G : BlockProduct blk' κ)
    (H : Set (Judgement X)) (c : ℕ) (ρ : X → Option Bool) (p : X → Bool) (W : ℕ),
    1 ≤ W → 3 ≤ c → G.size ≤ W → (∀ v, ρ v = some (p v)) →
    Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq (G.toExpr.restrict ρ) (.const (G.eval p))]) :=
  ⟨_, _, fun {X} _ _ _ {L'} {blk'} {κ} _ _ G H c ρ p W hW hc hG hρ => by
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ c := Example.depthList_nil_le c
    have hconst : ∀ i j a b, (G.restrict ρ).tab i j a = (G.restrict ρ).tab i j b :=
      fun i j a b => by simp only [restrict_tab, hρ, Option.getD_some]
    /- `[[G]]^ρ = [[G^ρ]]` -/
    have c1 := G.toExpr_restrict (H := H) (c := c) (Γ := []) ρ hΓ hc
    /- `[[G^ρ]]` equals its closed expression -/
    have c2 := toExpr_eq_constExpr_cert (H := H) (c := c) hc (G.restrict ρ) hconst
    /- the closed expression has the value `g(p)` (soundness of the previous line) -/
    have hval : ∀ σ : X → Bool, (G.restrict ρ).constExpr.eval σ = G.eval p := fun σ => by
      have hv := Derives.valid (toExpr_eq_constExpr_cert (H := (∅ : Set (Judgement X)))
        (c := c) hc (G.restrict ρ) hconst) σ
      obtain ⟨Q, hQ, hQh⟩ := hv fun P hP => absurd hP List.not_mem_nil
      obtain rfl := List.mem_singleton.1 hQ
      have hQ' : (G.restrict ρ).toExpr.eval σ = (G.restrict ρ).constExpr.eval σ := hQh
      rw [← hQ', eval_toExpr, BlockProduct.eval_restrict]
      congr 1
      funext v
      simp only [Layout.override, hρ, Option.getD_some]
    have hdc := opDepth_constExpr_le (G.restrict ρ)
    have c3 := Derives.closed_eq (H := H) (c := c) (Γ := []) (G.restrict ρ).constExpr
      (.const (G.eval p)) (vars_constExpr _) rfl hval hΓ (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans c1 c2) c3).mono_cost ?_
    have hs := G.size_toExpr_le
    have hsr := Literals.size_restrict_le ρ G.toExpr
    have hr := G.size_restrict_le ρ
    have hrs := (G.restrict ρ).size_toExpr_le
    have hce := size_constExpr_le (G.restrict ρ)
    have hq := G.natAbs_size_eval_le p
    cert_bd⟩

end Restrictions

/-! ## The transition tests, the symbolic transitions and the coordinate identities -/

/-- **The transition tests**: zero tests in the layout of `G`, as identities between
restrictions of `[[G]]`. -/
@[blueprint "aux:certified-two-test"
  (statement := /-- \textbf{The transition tests.} There are absolute constants $C,K$ such
    that for representations $F$ (prefix bases $B_j$) and $G$ of the same function, every
    level $j$, column $k$ of $B_j$, assignment $y$ and
    $W\ge\max(\mathrm{bud}(F),\mathrm{size}(G),1)$:
    $$\mathsf{Cert}[c_\ast,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline{\Delta_{j+1}}\cdot[\![G]\!]^{(p_{j,k},y_j)}
      =\sum\bigl(\underline{(M_{j+1}D_j(y)B_j)_{hk}}\cdot[\![G]\!]^{p_{j+1,h}}
      \bigr)_{h<r_{j+1}}.$$
    The difference representation of the test, in the layout of $G$, is identically zero
    (completeness of the tests), so $\Rightarrow[\![\cdot]\!]=\underline0$ by
    \texttt{thm:common}; the representation algebra rewrites its expression as the
    difference of the two sides. (Paper: ``each test is a zero test in the layout of $g$,
    decided by Theorem \texttt{thm:common}''.) -/)]
theorem two_test : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (j : ℕ) (k : Fin (B j).rank)
    (y : X → Bool) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) →
    Derives H certDepth (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.mul (.const (B (j + 1)).den) (G.toExpr.restrict
          (Layout.prefixAssign blk (j + 1) (Layout.mix blk j ((B j).pre k) y))))
        (.sum ((enum (Fin (B (j + 1)).rank)).map fun h =>
          .mul (.const (((B (j + 1)).inv * (Matrix.diagonal (F.diag j y) * (B j).mat)) h k))
            (G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))))]) := by
  obtain ⟨K₀, hcommon⟩ := Certified.common_cert.{u, v'}
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H j k y W hW hF hG hFG => by
    have hcd : certDepth = 16 := rfl
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ certDepth := Example.depthList_nil_le _
    /- the zero test of `thm:common` for the difference representation -/
    have hz := (hcommon X L' blk' _ (F.transDiff (B j) (B (j + 1)) G k y)
      (eval_transDiff_eq_zero F G hFG (B j) (B (j + 1)) k y)).mono_hyps (Set.empty_subset H)
    /- its expression is the difference of the two sides -/
    have halg := toExpr_sub_sigma_smul_restrict (H := H) (c := certDepth) (Γ := [])
      (B (j + 1)).den (Layout.prefixAssign blk (j + 1) (Layout.mix blk j ((B j).pre k) y))
      (fun h => ((B (j + 1)).inv * (Matrix.diagonal (F.diag j y) * (B j).mat)) h k)
      (fun h => Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)) G F.flatBudget
      (B (j + 1)).size_den_le_flatBudget
      (fun h => (B j).size_trans_le_flatBudget (B (j + 1)) y h k) hΓ (by decide)
    have hdr : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have halg' : Derives H certDepth _
        ([] ⟹ᶜ [.eq (F.transDiff (B j) (B (j + 1)) G k y).toExpr _]) := halg
    have h := Derives.eq_of_sub_eq_zero (Derives.eq_trans (Derives.eq_symm halg') hz)
      (by cert_od)
    refine h.mono_cost ?_
    clear h halg' halg hz
    have htd := size_transDiff_le F G (B j) (B (j + 1)) k y
    have htde := (F.transDiff (B j) (B (j + 1)) G k y).size_toExpr_le
    have hr : (B (j + 1)).rank ≤ F.flatBudget := by
      have := (B (j + 1)).length_enum_le_flatBudget
      rwa [length_enum, Fintype.card_fin] at this
    have hcard : Fintype.card (Fin (B (j + 1)).rank) ≤ F.flatBudget := by
      rw [Fintype.card_fin]
      exact hr
    have hlen := (B (j + 1)).length_enum_le_flatBudget
    have hΔ := (B (j + 1)).size_den_le_flatBudget
    have hkW := fun h => (B j).size_trans_le_flatBudget (B (j + 1)) y h k
    have hs := G.size_toExpr_le
    have hsr : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).size ≤ G.toExpr.size :=
      fun ρ => Literals.size_restrict_le ρ _
    cert_bd⟩

/-- **The symbolic transitions**, by a case split over the assignments of a block of `F`. -/
@[blueprint "aux:certified-two-trans"
  (statement := /-- \textbf{The symbolic transitions.} There are absolute constants $C,K$
    such that for representations $F$ (prefix bases $B_j$) and $G$ of the same function,
    every level $j<L$, column $k$ of $B_j$ and
    $W\ge\max(\mathrm{bud}(F),\mathrm{size}(G),1)$:
    $$\mathsf{Cert}[c_\ast,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline{\Delta_{j+1}}\cdot[\![G]\!]^{p_{j,k}}
      =\sum\bigl(E_{kh}\cdot[\![G]\!]^{p_{j+1,h}}\bigr)_{h<r_{j+1}},$$
    $E_{kh}$ the table term of $(M_{j+1}D_j(X_j)B_j)_{hk}$ on the block $j$ of $F$. The
    $2^{|X_j|}\le\mathrm{bud}(F)$ transition tests for the assignments $a$ of the block,
    $([\![G]\!]^{p_{j,k}})^{X_j\mapsto a}$ being the expression $[\![G]\!]^{(p_{j,k},a)}$,
    and the case split over the block. -/)]
theorem two_trans : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (j : ℕ) (hj : j < L)
    (k : Fin (B j).rank) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) →
    Derives H certDepth (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.mul (.const (B (j + 1)).den)
          (G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre k))))
        (.sum ((enum (Fin (B (j + 1)).rank)).map fun h =>
          .mul (F.transTab hj (B j) (B (j + 1)) k h)
            (G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))))]) := by
  obtain ⟨C₁, K₁, hcases⟩ := Lin.two_trans_cases.{u, 0}
  obtain ⟨C₂, K₂, htest⟩ := two_test.{u, v, v'}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b * (b + 2) + (4 * b + 1) + C₂ * b ^ K₂ ≤ Cw * b ^ Kw := ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H j hj k W hW hF hG hFG => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hsG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).size ≤ Cw * W ^ Kw := fun ρ => by
      have h1 := Literals.size_restrict_le ρ G.toExpr
      have h2 := G.size_toExpr_le
      omega
    have hdG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have h := hcases H certDepth 3 (Layout.blockVars blk ⟨j, hj⟩)
      (enum (Fin (B (j + 1)).rank)) (B (j + 1)).den
      (G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre k)))
      (fun a v => if blk v = ⟨j, hj⟩ then some (a v) else none)
      (fun h => G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))
      (fun h => F.transTab hj (B j) (B (j + 1)) k h)
      (fun a h => ((B (j + 1)).inv * (Matrix.diagonal (F.diag j a) * (B j).mat)) h k)
      (Cw * W ^ Kw) (by omega) (by decide)
      ((F.two_pow_blockVars_le_flatBudget ⟨j, hj⟩).trans hbW)
      ((B (j + 1)).length_enum_le_flatBudget.trans hbW)
      ((B (j + 1)).size_den_le_flatBudget.trans hbW) (hsG _) (fun h => hsG _)
      (fun h => (F.size_transTab_le hj (B j) (B (j + 1)) k h).trans
        ((Nat.mul_le_mul hF (Nat.add_le_add_right hF 2)).trans (by omega)))
      (fun a h => ((B j).size_trans_le_flatBudget (B (j + 1)) a h k).trans hbW)
      (hdG _) (fun h => hdG _) (fun h => Nat.zero_le _)
      (fun a v b hb => by
        split_ifs at hb with hv
        exact ⟨(Layout.mem_blockVars blk ⟨j, hj⟩ v).2 hv, (Option.some.inj hb).symm⟩)
      (fun h => List.Subset.refl _)
      (fun a σ h hσ => by
        rw [eval_transTab, F.diag_congr fun v hv =>
          hσ v ((Layout.mem_blockVars blk ⟨j, hj⟩ v).2 (Fin.ext hv))])
      (fun a => by
        rw [Expr.restrict_restrict, prefixAssign_or_block blk hj]
        exact (htest F G B H j k a W hW hF hG hFG).mono_cost (by omega))
    refine h.mono_cost ?_
    clear h
    cert_bd⟩

/-- The local truth tables of the coordinate identity. -/
@[blueprint "aux:certified-two-coord-tt"
  (statement := /-- \emph{The local truth tables of the coordinate identity.} There are
    absolute constants $C,K$ such that for $j<L$, a column $h$ of $B_{j+1}$, a term $i$,
    $c\ge3$ and $W\ge\max(\mathrm{bud}(F),1)$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\bigl(E_{kh}\cdot\underline{(M_j)_{ki}}\bigr)_{k<r_j}
      =\sum\bigl((\underline{(M_{j+1})_{hi'}}\cdot T_{i'j})\cdot\underline{(P_j)_{i'i}}
      \bigr)_{i'\in I}:$$
    one truth-table axiom on the variables of the block $j$. -/)]
theorem two_coord_tt : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (c j : ℕ) (hj : j < L)
    (h : Fin (B (j + 1)).rank) (i : ι) (W : ℕ),
    1 ≤ W → 3 ≤ c → F.flatBudget ≤ W →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.sum ((enum (Fin (B j).rank)).map fun k =>
          .mul (F.transTab hj (B j) (B (j + 1)) k h) (.const ((B j).inv k i))))
        (.sum ((enum ι).map fun i' =>
          .mul (.mul (.const ((B (j + 1)).inv h i')) (F.tabExpr i' ⟨j, hj⟩))
            (.const ((B j).proj i' i))))]) :=
  ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B H c j hj h i W hW hc hF => by
    have hl := F.length_enum_le_flatBudget
    have hr := (B j).length_enum_le_flatBudget
    have hM := fun k => (B j).size_inv_le_flatBudget k i
    have hM' := (B (j + 1)).size_inv_le_flatBudget h
    have hP := fun i' => (B j).size_proj_le_flatBudget i' i
    have hT : ∀ i', (F.tabExpr i' ⟨j, hj⟩).size ≤ F.flatBudget :=
      fun i' => F.size_tabExpr_le_flatBudget i' _
    have hE := fun k => F.size_transTab_le hj (B j) (B (j + 1)) k h
    have h2 := F.two_pow_blockVars_le_flatBudget ⟨j, hj⟩
    have hdT : ∀ i', (F.tabExpr i' ⟨j, hj⟩).opDepth ≤ 0 := fun _ => le_rfl
    have hdE : ∀ k, (F.transTab hj (B j) (B (j + 1)) k h).opDepth ≤ 0 := fun _ => le_rfl
    have htt := Derives.tt_eq (H := H) (c := c) (Layout.blockVars blk ⟨j, hj⟩)
      (.sum ((enum (Fin (B j).rank)).map fun k =>
        .mul (F.transTab hj (B j) (B (j + 1)) k h) (.const ((B j).inv k i))))
      (.sum ((enum ι).map fun i' =>
        .mul (.mul (.const ((B (j + 1)).inv h i')) (F.tabExpr i' ⟨j, hj⟩))
          (.const ((B j).proj i' i))))
      (Lin.varsList_map_subset _ _ _ fun k => by simp [Expr.vars, vars_transTab])
      (Lin.varsList_map_subset _ _ _ fun i' => by simp [Expr.vars, vars_tabExpr])
      (fun σ => by
        rw [Lin.eval_sum_map, Lin.eval_sum_map]
        simp only [Expr.eval, eval_tabExpr, eval_transTab]
        exact (B j).trans_mul_inv (B (j + 1)) hj σ h i)
      (by cert_od)
    refine htt.mono_cost ?_
    cert_bd⟩

/-- **The coordinate identities** `∑_k C_{j,k} · E_{kh} = Δ_j · C_{j+1,h}`. -/
@[blueprint "aux:certified-two-coord"
  (statement := /-- \textbf{The coordinate identities.} There are absolute constants $C,K$
    such that for every representation $F$ with at least one term, prefix bases $B_j$,
    $j<L$, every column $h$ of $B_{j+1}$, $c\ge6$ and $W\ge\max(\mathrm{bud}(F),1)$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\bigl(C_{j,k}\cdot E_{kh}\bigr)_{k<r_j}=\underline{\Delta_j}\cdot C_{j+1,h}.$$
    This is $M_{j+1}D_j(X_j)B_j\,c_j=\Delta_j\,c_{j+1}$, from the recurrence axioms for the
    prefix products, the flattened prefix identities of level $j$ (\texttt{lem:basis}) and
    one truth table per term on the block $j$. -/)]
theorem two_coord : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (c j : ℕ) (hj : j < L) (_i₀ : ι)
    (h : Fin (B (j + 1)).rank) (W : ℕ),
    1 ≤ W → 6 ≤ c → F.flatBudget ≤ W →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq
        (.sum ((enum (Fin (B j).rank)).map fun k =>
          .mul (F.coordExpr (B j) k) (F.transTab hj (B j) (B (j + 1)) k h)))
        (.mul (.const (B j).den) (F.coordExpr (B (j + 1)) h))]) := by
  obtain ⟨C₁, K₁, hstep⟩ := Lin.two_coord_step.{u, v, 0}
  obtain ⟨C₂, K₂, hline⟩ := flat_line.{u, v}
  obtain ⟨C₃, K₃, htt⟩ := two_coord_tt.{u, v}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b * (b + 2) + (4 * b + 3) + C₂ * b ^ K₂ + C₃ * b ^ K₃ ≤ Cw * b ^ Kw :=
    ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B H c j hj i₀ h W hW hc hF => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hst := hstep H c (enum ι) (enum (Fin (B j).rank)) i₀ (B j).den (B j).proj
      (fun k i => (B j).inv k i) (fun i => (B (j + 1)).inv h i) (F.vecExpr j)
      (F.vecExpr (j + 1)) (fun i => F.tabExpr i ⟨j, hj⟩)
      (fun k => F.transTab hj (B j) (B (j + 1)) k h) (Cw * W ^ Kw) (by omega) hc
      (F.length_enum_le_flatBudget.trans hbW) ((B j).length_enum_le_flatBudget.trans hbW)
      ((B j).size_den_le_flatBudget.trans hbW)
      (fun i i' => ((B j).size_proj_le_flatBudget i i').trans hbW)
      (fun k i => ((B j).size_inv_le_flatBudget k i).trans hbW)
      (fun i => ((B (j + 1)).size_inv_le_flatBudget h i).trans hbW)
      (fun i => (F.size_vecExpr_le_flatBudget j i).trans hbW)
      (fun i => (F.size_vecExpr_le_flatBudget (j + 1) i).trans hbW)
      (fun i => (F.size_tabExpr_le_flatBudget i ⟨j, hj⟩).trans hbW)
      (fun k => (F.size_transTab_le hj (B j) (B (j + 1)) k h).trans
        ((Nat.mul_le_mul hF (Nat.add_le_add_right hF 2)).trans (by omega)))
      (F.opDepth_vecExpr_le j) (F.opDepth_vecExpr_le (j + 1)) (fun _ => le_rfl)
      (fun _ => le_rfl)
      (fun i => (F.flat_rec hj i H (by omega)).mono_cost (by
        have := F.size_vecExpr_le_flatBudget j i
        have := F.size_tabExpr_le_flatBudget i ⟨j, hj⟩
        omega))
      (fun i => ((hline F B j hj.le i).mono_hyps (Set.empty_subset H)).mono hc
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF _)).trans (by omega)))
      (fun i => (htt F B H c j hj h i W hW (by omega) hF).mono_cost (by omega))
    refine hst.mono_cost ?_
    clear hst
    cert_bd⟩

/-! ## The invariant and its levels -/

/-- The invariant of level `j` of the two-layout certificate. -/
@[blueprint "aux:certified-two-invariant"
  (statement := /-- \textbf{The invariant of level $j$.} For a representation $F$ with
    prefix bases $B_j$ and a representation $G$ (in any layout), the judgement
    $$\Rightarrow\underline{\Delta_j}\cdot[\![G]\!]
      =\sum\bigl(C_{j,h}\cdot[\![G]\!]^{p_{j,h}}\bigr)_{h<r_j},$$
    where $[\![G]\!]^{p}$ is the syntactic restriction of the expression of $G$ to the prefix
    assignment $p$ of length $j$ of the layout of $F$ and $C_{j,h}$ are the coordinate
    expressions of $F$. Its expressions have operation depth $\le5$. (Paper, proof of
    \texttt{thm:two}: $\Delta_jg(X)=\sum_hc_{j,h}(X_{<j})\,g(p_{j,h},X_{\ge j})$.) -/)]
noncomputable def twoJ [Fintype X] [FinEnum X] [DecidableEq X] [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ]
    (F : BlockProduct blk ι) (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (j : ℕ) : Judgement X :=
  [] ⟹ᶜ [.eq (.mul (.const (B j).den) G.toExpr)
    (.sum ((enum (Fin (B j).rank)).map fun h =>
      .mul (F.coordExpr (B j) h)
        (G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre h)))))]

/-- **The step**: the invariant of level `j + 1` from the invariant of level `j`. -/
@[blueprint "aux:certified-two-level-succ"
  (statement := /-- \textbf{The step of the levels.} There are absolute constants $C,K$ such
    that for representations $F$ (at least one term, prefix bases $B_j$) and $G$ of the same
    function, $j<L$ and $W\ge\max(\mathrm{bud}(F),\mathrm{size}(G),1)$: if the invariant of
    level $j$ is a hypothesis of $\mathcal H$, then
    $\mathsf{Cert}[c_\ast,\ C\,W^K]\vdash_{\mathcal H}$ the invariant of level $j+1$ (the
    abstract step with the $r_j$ symbolic transitions and the $r_{j+1}$ coordinate
    identities; one cancellation of $\Delta_j\ne0$). -/)]
theorem two_level_succ : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (j : ℕ) (_i₀ : ι) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) → j < L →
    twoJ F G B j ∈ H → Derives H certDepth (C * W ^ K) (twoJ F G B (j + 1)) := by
  obtain ⟨C₁, K₁, hstep⟩ := Lin.two_step.{u, 0, 0}
  obtain ⟨C₂, K₂, htrans⟩ := two_trans.{u, v, v'}
  obtain ⟨C₃, K₃, hcoord⟩ := two_coord.{u, v}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b * (2 * b + 3) + 1 + b * (b + 2) + (4 * b + 1) + C₂ * b ^ K₂ + C₃ * b ^ K₃
        ≤ Cw * b ^ Kw := ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H j i₀ W hW hF hG hFG hj
      hI => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hsg : G.toExpr.size ≤ Cw * W ^ Kw := by
      have := G.size_toExpr_le
      omega
    have hsG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).size ≤ Cw * W ^ Kw :=
      fun ρ => (Literals.size_restrict_le ρ G.toExpr).trans hsg
    have hdG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have hsC : ∀ {j : ℕ} (h : Fin (B j).rank), (F.coordExpr (B j) h).size ≤ Cw * W ^ Kw :=
      fun h => (F.size_coordExpr_le _ h).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul hF
          (show 2 * F.flatBudget + 3 ≤ 2 * W + 3 by omega)) 1).trans (by omega))
    have h := hstep H certDepth 3 (enum (Fin (B j).rank)) (enum (Fin (B (j + 1)).rank))
      (B j).den (B (j + 1)).den G.toExpr (fun k => F.coordExpr (B j) k)
      (fun k => G.toExpr.restrict (Layout.prefixAssign blk j ((B j).pre k)))
      (fun h => F.coordExpr (B (j + 1)) h)
      (fun h => G.toExpr.restrict (Layout.prefixAssign blk (j + 1) ((B (j + 1)).pre h)))
      (fun k h => F.transTab hj (B j) (B (j + 1)) k h) (Cw * W ^ Kw) (by omega) (by decide)
      ((B j).length_enum_le_flatBudget.trans hbW)
      ((B (j + 1)).length_enum_le_flatBudget.trans hbW)
      ((B j).size_den_le_flatBudget.trans hbW) ((B (j + 1)).size_den_le_flatBudget.trans hbW)
      hsg (fun k => hsC k) (fun k => hsG _) (fun h => hsC h) (fun h => hsG _)
      (fun k h => (F.size_transTab_le hj (B j) (B (j + 1)) k h).trans
        ((Nat.mul_le_mul hF (Nat.add_le_add_right hF 2)).trans (by omega)))
      G.opDepth_toExpr_le (fun k => F.opDepth_coordExpr_le _ k) (fun k => hdG _)
      (fun h => F.opDepth_coordExpr_le _ h) (fun h => hdG _) (fun k h => Nat.zero_le _)
      (B j).den_ne_zero hI
      (fun k => (htrans F G B H j hj k W hW hF hG hFG).mono_cost (by omega))
      (fun h => (hcoord F B H certDepth j hj i₀ h W hW (by decide) hF).mono_cost (by omega))
    refine h.mono_cost ?_
    clear h
    cert_bd⟩

/-- **Level `0`** of the invariant. -/
@[blueprint "aux:certified-two-level-zero"
  (statement := /-- \textbf{The invariant of level $0$.} There are absolute constants $C,K$
    such that for a representation $F$ with at least one term, prefix bases $B_j$, a
    representation $G$ and $W\ge\max(\mathrm{bud}(F),\mathrm{size}(G),1)$:
    $\mathsf{Cert}[c_\ast,\ C\,W^K]\vdash_{\mathcal H}$ the invariant of level $0$. (No
    variable is fixed at level $0$: $[\![G]\!]^{p_{0,h}}=[\![G]\!]$; the coordinates
    $C_{0,h}$ are closed and $\sum_hc_{0,h}=\Delta_0$.) -/)]
theorem two_level_zero : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] [Nonempty ι] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W →
    Derives H certDepth (C * W ^ K) (twoJ F G B 0) := by
  obtain ⟨C₁, K₁, hbase⟩ := Lin.two_base.{u, 0}
  obtain ⟨C₂, K₂, hnone⟩ := toExpr_eq_restrict_none.{u, v'}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b * (2 * b + 3) + 1 + (4 * b + 1) + C₂ * b ^ K₂ ≤ Cw * b ^ Kw :=
    ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ _ F G B H W hW hF hG => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hsg : G.toExpr.size ≤ Cw * W ^ Kw := by
      have := G.size_toExpr_le
      omega
    have hdG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have h := hbase H certDepth 3 (enum (Fin (B 0).rank)) (B 0).den G.toExpr
      (fun h => F.coordExpr (B 0) h)
      (fun h => G.toExpr.restrict (Layout.prefixAssign blk 0 ((B 0).pre h))) (Cw * W ^ Kw)
      (by omega) (by decide) ((B 0).length_enum_le_flatBudget.trans hbW)
      ((B 0).size_den_le_flatBudget.trans hbW) hsg
      (fun h => (F.size_coordExpr_le _ h).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul hF
          (show 2 * F.flatBudget + 3 ≤ 2 * W + 3 by omega)) 1).trans (by omega)))
      (fun h => (Literals.size_restrict_le _ G.toExpr).trans hsg) G.opDepth_toExpr_le
      (fun h => F.opDepth_coordExpr_le _ h) (fun h => hdG _)
      (fun h => F.vars_coordExpr_zero (B 0) h)
      (fun σ => by
        simp only [eval_coordExpr]
        exact (B 0).sum_coord_zero_enum σ)
      (fun h => (hnone G H certDepth _ W hW (by decide) hG
        (fun v => by simp [Layout.prefixAssign])).mono_cost (by omega))
    refine h.mono_cost ?_
    clear h
    cert_bd⟩

/-- **The last level**: from the invariant of level `L` to `[[F]] = [[G]]`. -/
@[blueprint "aux:certified-two-level-last"
  (statement := /-- \textbf{The last level.} There are absolute constants $C,K$ such that
    for representations $F$ ($L$ blocks, prefix bases $B_j$) and $G$ of the same function
    and $W\ge\max(\mathrm{bud}(F),\mathrm{size}(G),1)$: if the invariant of level $L$ is a
    hypothesis of $\mathcal H$, then
    $$\mathsf{Cert}[c_\ast,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow[\![F]\!]=[\![G]\!].$$
    The restrictions $[\![G]\!]^{p_{L,h}}$ fix all variables and are certifiably the
    constants $g(p_{L,h})=f(p_{L,h})$; the comparison at the last level with the flattened
    prefix identities of level $L$ of $F$; one cancellation of $\Delta_L\ne0$. -/)]
theorem two_level_last : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (W : ℕ),
    1 ≤ W → F.flatBudget ≤ W → G.size ≤ W → (∀ x, F.eval x = G.eval x) →
    twoJ F G B L ∈ H → Derives H certDepth (C * W ^ K) ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨C₁, K₁, hfinal⟩ := Lin.two_final.{u, v, 0}
  obtain ⟨C₂, K₂, hclosed⟩ := toExpr_restrict_total.{u, v'}
  obtain ⟨C₃, K₃, hline⟩ := flat_line.{u, v}
  obtain ⟨Cw, Kw, hw⟩ : ∃ Cw Kw : ℕ, ∀ b : ℕ, 1 ≤ b →
      b + (4 * b + 1) + (4 * b + 1) ^ 4 + (b * (2 * b + 5) + 1) ^ 3 + C₂ * b ^ K₂
        + C₃ * b ^ K₃ ≤ Cw * b ^ Kw := ⟨_, _, fun b hb => by cert_bd⟩
  exact ⟨_, _, fun {X} _ _ _ {L L'} {blk blk'} {ι κ} _ _ _ _ _ F G B H W hW hF hG hFG hI => by
    have hWw := hw W hW
    have hbW : F.flatBudget ≤ Cw * W ^ Kw := by omega
    have hs := G.size_toExpr_le
    have hs' : G.toExpr.size ≤ 4 * W + 1 := by omega
    have hsg : G.toExpr.size ≤ Cw * W ^ Kw := by omega
    have hdG : ∀ ρ : X → Option Bool, (G.toExpr.restrict ρ).opDepth ≤ 3 := fun ρ => by
      rw [Literals.opDepth_restrict]
      exact G.opDepth_toExpr_le
    have e : F.toExpr
        = .sum ((enum ι).map fun i => .mul (.const (F.coeff i)) (F.vecExpr L i)) := by
      unfold BlockProduct.toExpr
      congr 1
      exact List.map_congr_left fun i _ => F.termExpr_eq i
    rw [e]
    have hwv : ∀ i', ((enum (Fin (B L).rank)).map fun h =>
        G.eval ((B L).pre h) * (B L).inv h i').sum
        = ((enum ι).map fun i => F.coeff i * (B L).proj i i').sum := fun i' => by
      rw [(B L).coeff_proj_eq i']
      simp only [hFG]
    have hwb : ∀ i', ((enum (Fin (B L).rank)).map fun h =>
        G.eval ((B L).pre h) * (B L).inv h i').sum.natAbs.size ≤ Cw * W ^ Kw := fun i' => by
      rw [hwv i']
      exact ((B L).size_coeff_proj_le i').trans ((Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul hF
          (show 2 * F.flatBudget + 5 ≤ 2 * W + 5 by omega)) 1) 3).trans (by omega))
    have h := hfinal H certDepth 3 (enum ι) (enum (Fin (B L).rank)) (B L).den G.toExpr F.coeff
      (B L).proj (fun h i => (B L).inv h i) (fun h => G.eval ((B L).pre h))
      (fun i' => ((enum (Fin (B L).rank)).map fun h =>
        G.eval ((B L).pre h) * (B L).inv h i').sum)
      (F.vecExpr L) (fun h => G.toExpr.restrict (Layout.prefixAssign blk L ((B L).pre h)))
      (Cw * W ^ Kw) (by omega) (by decide) le_rfl (F.length_enum_le_flatBudget.trans hbW)
      ((B L).length_enum_le_flatBudget.trans hbW) ((B L).size_den_le_flatBudget.trans hbW) hsg
      (fun i => (F.size_coeff_le_flatBudget i).trans hbW)
      (fun i i' => ((B L).size_proj_le_flatBudget i i').trans hbW)
      (fun h i => ((B L).size_inv_le_flatBudget h i).trans hbW)
      (fun h => (G.natAbs_size_eval_le _).trans
        ((Nat.pow_le_pow_left hs' 4).trans (by omega)))
      hwb (fun i => (F.size_vecExpr_le_flatBudget L i).trans hbW)
      (fun h => (Literals.size_restrict_le _ G.toExpr).trans hsg) G.opDepth_toExpr_le
      (F.opDepth_vecExpr_le L) (fun h => hdG _) (B L).den_ne_zero
      (fun i' => (hwv i').symm) (fun i' => rfl) hI
      (fun h => (hclosed G H certDepth _ ((B L).pre h) W hW (by decide) hG
        (fun v => by simp [Layout.prefixAssign])).mono_cost (by omega))
      (fun i => ((hline F B L le_rfl i).mono_hyps (Set.empty_subset H)).mono (by decide)
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF _)).trans (by omega)))
    refine h.mono_cost ?_
    clear h
    cert_bd⟩

end BlockProduct

end TC0SubExp
