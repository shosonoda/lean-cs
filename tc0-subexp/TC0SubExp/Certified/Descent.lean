import TC0SubExp.Certified.Defs
import TC0SubExp.Certified.Basic
import TC0SubExp.Cert.Literals
import TC0SubExp.Cert.Lists

/-!
# The certified layer: the descent (`prop:abstractlift`, generic part)

Statements about the certified calculus `TC0SubExp.Cert` (definitions:
`TC0SubExp.Certified.Defs`).

* `root_cert`: `⟹ Flat_0 = 0` when the descent blocks cover all endpoint bits and `P ≡ 0`.
* `descent_cert`: from `⟹ h_0 = 0`, the adjacent-level judgements
  `⟹ h_i = SqSum_{B_{i+1}}(h_{i+1})` and `⟹ P = h_r`, derive `⟹ P = 0`, for arbitrary
  expressions; the operation depth is `max od(h_i) + 3`, whatever the number of levels.

`descent_cert` is proved, with `K = 12`: one level (`descent_level`: from the line `⟹ h = 0`
and `⟹ h = SqSum_S(h')` to `⟹ h' = 0`, by `Cert.Example.eq_zero_of_sum_sq` and
`Cert.Derives.eq_of_forall_restrict`, at the cost
`2^|S| (s₁ + s₂ + 20|h| + 4200 (2^|S|)³ (|h'| + 3)²)`), then the induction over the list of
blocks (`descent_chain`): every zero `h_i = 0` becomes a hypothesis by `Derives.chain`, so that
the costs of the levels add up (`4300 (2^b)⁴ (M + 3)²` per level, `M` a bound for the sizes of
the `h_i`), and the terminal step.

`root_cert` is proved, with `K = 12`, at operation depth `4`:

* semantics (`Lift.treeRead_isSome_iff`, `Network.tupleBlock_eq_of_cover`,
  `Network.tab_tupleRep_eq_of_cover`): a leaf of the squaring tree reads a variable from a
  summed variable iff the variable lies in a descent block; so, when the blocks cover all
  endpoint bits, every table of every tuple representation is a constant function. (These
  lemmas belong to `TC0SubExp.Lift.Sharing` and `TC0SubExp.Tuple.Rep`; they are proved here
  because this module is their only user so far.)
* calculus (`BlockProduct.toExpr_eq_constExpr_cert`): a representation `F` all of whose tables
  are constant equals its closed expression `F.constExpr` (every table term replaced by a
  constant), at the cost `240 (size(F) + 1)³` and operation depth `3`: one truth table per
  table on the variables of one block (`Cert.Derives.tab_const`, `4 W²` with
  `W = (1 + cells)(B + 1)`; `2^|X_j| ≤ cells ≤ size(F)` as soon as there is a term), then
  congruence of the product over the blocks, of the product with the coefficient and of the
  sum over the terms.
* the root: congruence of the sum over the tuples (depth `4`), the closed expression has the
  value of the flat expression by soundness, which is `H_0 = 0`
  (`Network.eval_flatExpr_eq_sqLift`, `Lift.forall_sqLift_eq_zero_iff`), closed evaluation and
  transitivity; total cost at most `360 Y³ ≤ 12 Y¹²`, `Y = (|Λ|^T + 1)(S_max + 2)`.

The validity of the judgements is proved in `TC0SubExp.Certified.Valid`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

/-! ## The root: the tables of a covered level are constant -/

namespace Lift

universe u

section Cover

variable {X : Type u} [DecidableEq X]

@[blueprint "aux:certified-root-join-read-left-is-some"
  (statement := /-- In a join under the root block $S$, a left copy reads a variable $x$ from
    a summed variable if and only if its own pattern does, or $x\in S$. -/)]
theorem joinRead_inl_isSome {JL JR VL VR : Type*} (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) (j : JL) (x : X) :
    (joinRead S ρL ρR (Sum.inl j) x).isSome ↔ (ρL j x).isSome ∨ x ∈ S := by
  rcases h : ρL j x with _ | v
  · by_cases hx : x ∈ S
    · rw [joinRead_inl_none_mem S ρL ρR h hx]
      simp [hx]
    · rw [joinRead_inl_none_not_mem S ρL ρR h hx]
      simp [hx]
  · rw [joinRead_inl_some S ρL ρR h]
    simp

@[blueprint "aux:certified-root-join-read-right-is-some"
  (statement := /-- In a join under the root block $S$, a right copy reads a variable $x$ from
    a summed variable if and only if its own pattern does, or $x\in S$. -/)]
theorem joinRead_inr_isSome {JL JR VL VR : Type*} (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) (j : JR) (x : X) :
    (joinRead S ρL ρR (Sum.inr j) x).isSome ↔ (ρR j x).isSome ∨ x ∈ S := by
  rcases h : ρR j x with _ | v
  · by_cases hx : x ∈ S
    · rw [joinRead_inr_none_mem S ρL ρR h hx]
      simp [hx]
    · rw [joinRead_inr_none_not_mem S ρL ρR h hx]
      simp [hx]
  · rw [joinRead_inr_some S ρL ρR h]
    simp

@[blueprint "aux:certified-root-tree-read-is-some"
  (statement := /-- \textbf{The summed variables of the squaring tree.} Over the descent
    blocks $D_1,\dots,D_k$, a leaf $p$ reads the variable $x$ from a summed variable if and
    only if $x\in D_1\cup\dots\cup D_k$; it reads the retained value $\xi(x)$ exactly for the
    variables in no block. (Induction on the list of blocks, with the join of two
    patterns.) -/)]
theorem treeRead_isSome_iff : ∀ (Bs : List (Finset X)) (p : Leaf Bs.length) (x : X),
    (treeRead Bs p x).isSome ↔ ∃ S ∈ Bs, x ∈ S
  | [], _, x => by simp [treeRead]
  | S :: Bs, Sum.inl p, x => by
    have h := joinRead_inl_isSome S (treeRead Bs) (treeRead Bs) p x
    rw [treeRead_isSome_iff Bs p x] at h
    refine Iff.trans h ?_
    simp [or_comm]
  | S :: Bs, Sum.inr p, x => by
    have h := joinRead_inr_isSome S (treeRead Bs) (treeRead Bs) p x
    rw [treeRead_isSome_iff Bs p x] at h
    refine Iff.trans h ?_
    simp [or_comm]

omit [DecidableEq X] in
@[blueprint "aux:certified-root-copy-assign-const"
  (statement := /-- If a copy reads every variable from a summed variable ($\rho(x)\ne\ast$
    for all $x$), the assignment it sees does not depend on the retained assignment:
    $x^{(\rho)}(\xi,y)=x^{(\rho)}(\xi',y)$. -/)]
theorem copyAssign_eq_of_forall_isSome {V : Type*} {ρ : X → Option V}
    (h : ∀ x, (ρ x).isSome) (ξ ξ' : X → Bool) (y : V → Bool) :
    copyAssign ρ ξ y = copyAssign ρ ξ' y := by
  funext x
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h x)
  rw [copyAssign_apply_some hv, copyAssign_apply_some hv]

end Cover

end Lift

namespace Network

open Kernel Atlas Lift

variable {U V E : Type*} {d L : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
    [FinEnum E] [DecidableEq E]

omit [FinEnum U] [FinEnum V] [FinEnum E] in
@[blueprint "aux:certified-root-tuple-block-const"
  (statement := /-- \textbf{The block-local sums of a covered level are constants.} If the
    descent blocks $D_1,\dots,D_k$ cover all endpoint bits, then for every direction $s$,
    tuple $\boldsymbol\lambda$, family of records $\boldsymbol\rho$ and letter $g$ the
    block-local sum $S_g(\boldsymbol\lambda,\boldsymbol\rho;\xi)$ does not depend on $\xi$:
    every copy reads every bit from a summed variable. -/)]
theorem tupleBlock_eq_of_cover (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (hcov : ∀ v, ∃ S ∈ Bs, v ∈ S) (lam : Tuple A.Index Bs.length)
    (ρ : Leaf Bs.length → A.Record) (g : Fin L) (ξ ξ' : E ⊕ E → Bool) :
    N.tupleBlock A π s Bs lam ρ g ξ = N.tupleBlock A π s Bs lam ρ g ξ' := by
  unfold Network.tupleBlock
  refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun p _ => ?_
  rw [copyAssign_eq_of_forall_isSome (fun x => (treeRead_isSome_iff Bs p x).2 (hcov x)) ξ ξ' y]

omit [FinEnum U] [FinEnum V] [FinEnum E] in
@[blueprint "aux:certified-root-tuple-rep-const"
  (statement := /-- If the descent blocks cover all endpoint bits, every table of the
    representation $R_s(\boldsymbol\lambda)$ of a tuple contraction is a constant function of
    the local assignment of its block. -/)]
theorem tab_tupleRep_eq_of_cover (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (hcov : ∀ v, ∃ S ∈ Bs, v ∈ S) (lam : Tuple A.Index Bs.length)
    (ρ : A.tupleRecords s lam) (g : Fin L) (a b : {v : E ⊕ E // A.physLayout s v = g} → Bool) :
    (N.tupleRep A π s Bs lam).tab ρ g a = (N.tupleRep A π s Bs lam).tab ρ g b :=
  N.tupleBlock_eq_of_cover A π s Bs hcov lam ρ.1 g _ _

end Network


/-! ## The root: a representation with constant tables equals a closed expression -/

namespace Layout

variable {X : Type*} [Fintype X] [FinEnum X] {L : ℕ}

omit [FinEnum X] in
@[blueprint "aux:certified-root-le-cells"
  (statement := /-- A layout with $L$ blocks has $\mathrm{cells}=\sum_{j<L}2^{|X_j|}\ge L$. -/)]
theorem le_cells (blk : X → Fin L) : L ≤ cells blk := by
  unfold cells
  calc L = ∑ _j : Fin L, 1 := by simp
    _ ≤ ∑ j : Fin L, 2 ^ Fintype.card {v : X // blk v = j} :=
      Finset.sum_le_sum fun j _ => Nat.one_le_two_pow

omit [FinEnum X] in
@[blueprint "aux:certified-root-pow-le-cells"
  (statement := /-- $2^{|X_j|}\le\mathrm{cells}$ for every block $j$ of a layout. -/)]
theorem two_pow_card_le_cells (blk : X → Fin L) (j : Fin L) :
    2 ^ Fintype.card {v : X // blk v = j} ≤ cells blk :=
  Finset.single_le_sum (f := fun j : Fin L => 2 ^ Fintype.card {v : X // blk v = j})
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

end Layout

namespace Certified

@[blueprint "aux:certified-root-tab-arith"
  (statement := /-- For natural numbers $Q\le C$, $T\le Q(B+2)$ and $k\le B$:
    $(Q+1)(T+k+4)\le4\,\bigl((1+C)(B+1)\bigr)^2$. -/)]
theorem root_tab_arith {Q C B T k : ℕ} (hT : T ≤ Q * (B + 2)) (hQ : Q ≤ C) (hk : k ≤ B) :
    (Q + 1) * (T + (k + 2) + 2) ≤ 4 * ((1 + C) * (B + 1)) ^ 2 := by
  obtain ⟨W, hW⟩ : ∃ W, W = (1 + C) * (B + 1) := ⟨_, rfl⟩
  rw [← hW]
  have hWe : W = 1 + C + B + C * B := by rw [hW]; ring
  have h1 : Q * (B + 2) ≤ C * (B + 2) := Nat.mul_le_mul_right _ hQ
  have h2 : C * (B + 2) = C * B + 2 * C := by ring
  calc (Q + 1) * (T + (k + 2) + 2) ≤ W * (4 * W) := Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * W ^ 2 := by ring

@[blueprint "aux:certified-root-term-arith"
  (statement := /-- For natural numbers $L\le C$, $W=(1+C)(B+1)$, $A\le C(B+2)$,
    $A'\le L(B+2)$ and $u\le B$:
    $$(4(u+2)+4)+\bigl(4LW^2+(2L+2)(2(A+A')+L+4)\bigr)+12\,(2(u+2)+A+A'+2)+36
      \le200\,W^3 .$$ -/)]
theorem root_term_arith {W C B L A A' u : ℕ} (hW : W = (1 + C) * (B + 1)) (hL : L ≤ C)
    (hA : A ≤ C * (B + 2)) (hA' : A' ≤ L * (B + 2)) (hu : u ≤ B) :
    (4 * (u + 2) + 4) + (L * (4 * W ^ 2) + (2 * L + 2) * (2 * (A + A') + L + 4))
      + 12 * ((u + 2) + (u + 2) + (A + 1) + (A' + 1)) + 36 ≤ 200 * W ^ 3 := by
  have hWe : W = 1 + C + B + C * B := by rw [hW]; ring
  have h0 : L * (B + 2) ≤ C * (B + 2) := Nat.mul_le_mul_right _ hL
  have h2 : C * (B + 2) = C * B + 2 * C := by ring
  have hW1 : 1 ≤ W := by omega
  have h3 : L * (4 * W ^ 2) ≤ 4 * W ^ 3 :=
    calc L * (4 * W ^ 2) ≤ W * (4 * W ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * W ^ 3 := by ring
  have h4 : (2 * L + 2) * (2 * (A + A') + L + 4) ≤ 18 * W ^ 2 :=
    calc (2 * L + 2) * (2 * (A + A') + L + 4) ≤ (2 * W) * (9 * W) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 18 * W ^ 2 := by ring
  have h5 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  have h6 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW1 (by norm_num)
  have h7 : 4 * (u + 2) + 4 + 12 * ((u + 2) + (u + 2) + (A + 1) + (A' + 1)) + 36 ≤ 120 * W := by
    omega
  linarith

@[blueprint "aux:certified-root-rep-arith"
  (statement := /-- For natural numbers $W\ge1$, $M=sW$ and $A,A'\le4sW$:
    $200\,sW^3+(2s+2)(2(A+A')+s+4)\le240\,(M+1)^3$. -/)]
theorem root_rep_arith {s W M A A' : ℕ} (hW : 1 ≤ W) (hM : M = s * W) (hA : A ≤ s * (4 * W))
    (hA' : A' ≤ s * (4 * W)) :
    s * (200 * W ^ 3) + (2 * s + 2) * (2 * (A + A') + s + 4) ≤ 240 * (M + 1) ^ 3 := by
  have hs : s ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_right _ hW
  have h1 : s * W ^ 3 ≤ M ^ 3 :=
    calc s * W ^ 3 ≤ s ^ 3 * W ^ 3 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) s)
      _ = M ^ 3 := by rw [hM]; ring
  have h2 : s * (4 * W) = 4 * M := by rw [hM]; ring
  have h3 : (2 * s + 2) * (2 * (A + A') + s + 4) ≤ 34 * (M + 1) ^ 2 :=
    calc (2 * s + 2) * (2 * (A + A') + s + 4) ≤ (2 * (M + 1)) * (17 * (M + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 34 * (M + 1) ^ 2 := by ring
  have h4 : M ^ 3 ≤ (M + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h5 : (M + 1) ^ 2 ≤ (M + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  linarith

@[blueprint "aux:certified-root-final-arith"
  (statement := /-- For natural numbers $T,S$ and $A,A'\le T(4S+1)$, with $Y=(T+1)(S+2)$:
    $$\bigl(240\,T(S+1)^3+(2T+2)(2(A+A')+T+4)\bigr)+(2(A'+3)+4)+12\,(A+A'+4)+24
      \le12\,Y^{12}.$$ -/)]
theorem root_final_arith {T S A A' : ℕ} (hA : A ≤ T * (4 * S + 1)) (hA' : A' ≤ T * (4 * S + 1)) :
    (T * (240 * (S + 1) ^ 3) + (2 * T + 2) * (2 * (A + A') + T + 4))
      + (2 * ((A' + 1) + 2) + 4) + 12 * ((A + 1) + (A' + 1) + 2) + 24
      ≤ 12 * ((T + 1) * (S + 2)) ^ 12 := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (T + 1) * (S + 2) := ⟨_, rfl⟩
  rw [← hY]
  have hYe : Y = T * S + 2 * T + S + 2 := by rw [hY]; ring
  have h0 : T * (4 * S + 1) = 4 * (T * S) + T := by ring
  have hY2 : 2 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have h1 : T * (S + 1) ^ 3 ≤ Y ^ 3 :=
    calc T * (S + 1) ^ 3 ≤ (T + 1) ^ 3 * (S + 2) ^ 3 :=
          Nat.mul_le_mul ((Nat.le_succ T).trans (Nat.le_self_pow (by norm_num) _))
            (Nat.pow_le_pow_left (by omega) 3)
      _ = Y ^ 3 := by rw [hY]; ring
  have h2 : (2 * T + 2) * (2 * (A + A') + T + 4) ≤ 16 * Y ^ 2 :=
    calc (2 * T + 2) * (2 * (A + A') + T + 4) ≤ Y * (16 * Y) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 16 * Y ^ 2 := by ring
  have h3 : (2 * ((A' + 1) + 2) + 4) + 12 * ((A + 1) + (A' + 1) + 2) + 24 ≤ 104 * Y := by omega
  have h4 : Y ≤ Y ^ 3 := Nat.le_self_pow (by norm_num) Y
  have h5 : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY1 (by norm_num)
  have h6 : 512 * Y ^ 3 ≤ Y ^ 12 :=
    calc 512 * Y ^ 3 = 2 ^ 9 * Y ^ 3 := by norm_num
      _ ≤ Y ^ 9 * Y ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hY2 9)
      _ = Y ^ 12 := by ring
  linarith

end Certified

namespace BlockProduct

open Cert Certified

universe u

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type*}

/-- The closed expression of one term of a representation with constant tables. -/
@[blueprint "aux:certified-root-const-term"
  (statement := /-- The \emph{closed expression of a term} $i$ of a block-product
    representation: $\underline{u_i}\cdot\prod\bigl(\underline{f_{ij}(0)}\bigr)_{j<L}$, the
    expression of the term with every table term replaced by the constant of the entry of the
    table at the zero assignment. It has no variable. -/)]
def constTermExpr (F : BlockProduct blk ι) (i : ι) : Expr X :=
  .mul (.const (F.coeff i))
    (.prod ((List.finRange L).map fun j => .const (F.tab i j fun _ => false)))

/-- The closed expression of a representation with constant tables. -/
@[blueprint "aux:certified-root-const-expr"
  (statement := /-- The \emph{closed expression} of a block-product representation:
    $\sum\bigl(\underline{u_i}\cdot\prod(\underline{f_{ij}(0)})_{j<L}\bigr)_{i\in I}$. If
    every table of the representation is a constant function, it has the value of the
    representation. -/)]
noncomputable def constExpr [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) : Expr X :=
  .sum ((enum ι).map F.constTermExpr)

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-root-const-term-vars"
  (statement := /-- The closed expression of a term has no variable occurrence. -/)]
theorem vars_constTermExpr (F : BlockProduct blk ι) (i : ι) : (F.constTermExpr i).vars = [] := by
  simp only [constTermExpr, Expr.vars, List.nil_append]
  refine Lists.varsList_eq_nil_iff.2 fun e he => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  rfl

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-root-const-expr-vars"
  (statement := /-- The closed expression of a representation has no variable occurrence. -/)]
theorem vars_constExpr [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) : F.constExpr.vars =
    [] := by
  simp only [constExpr, Expr.vars]
  refine Lists.varsList_eq_nil_iff.2 fun e he => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact F.vars_constTermExpr i

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-root-const-list-depth"
  (statement := /-- The list of the constants of the tables of a term has operation depth
    $0$. -/)]
theorem opDepthList_constTabs (F : BlockProduct blk ι) (i : ι) :
    Expr.opDepthList ((List.finRange L).map fun j =>
      (Expr.const (F.tab i j fun _ => false) : Expr X)) ≤ 0 :=
  Expr.opDepthList_le_iff.2 fun e he => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    exact le_of_eq rfl

omit [Fintype X] in
@[blueprint "aux:certified-root-tab-list-depth"
  (statement := /-- The list of the table terms of a term has operation depth $0$. -/)]
theorem opDepthList_tabExprs (F : BlockProduct blk ι) (i : ι) :
    Expr.opDepthList ((List.finRange L).map fun j => F.tabExpr i j) ≤ 0 :=
  Expr.opDepthList_le_iff.2 fun e he => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    exact le_of_eq rfl

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-root-const-term-depth"
  (statement := /-- The closed expression of a term has operation depth at most $2$. -/)]
theorem opDepth_constTermExpr_le (F : BlockProduct blk ι) (i : ι) :
    (F.constTermExpr i).opDepth ≤ 2 := by
  have h := F.opDepthList_constTabs (X := X) i
  simp only [constTermExpr, Expr.opDepth]
  omega

omit [Fintype X] [FinEnum X] [DecidableEq X] in
@[blueprint "aux:certified-root-const-expr-depth"
  (statement := /-- The closed expression of a representation has operation depth at most
    $3$. -/)]
theorem opDepth_constExpr_le [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) : F.constExpr.opDepth ≤ 3 := by
  have h : Expr.opDepthList ((enum ι).map F.constTermExpr) ≤ 2 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      exact F.opDepth_constTermExpr_le i
  simp only [constExpr, Expr.opDepth]
  omega

omit [FinEnum X] in
@[blueprint "aux:certified-root-const-list-size"
  (statement := /-- The constants of the tables of a term of a representation of width $B$
    in a layout with $L$ blocks have total size at most $L(B+2)$. -/)]
theorem sizeList_constTabs_le [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (i : ι) :
    Expr.sizeList ((List.finRange L).map fun j =>
      (Expr.const (F.tab i j fun _ => false) : Expr X)) ≤ L * (F.width + 2) := by
  have h := sizeList_map_le (List.finRange L)
    (fun j => (Expr.const (F.tab i j fun _ => false) : Expr X)) (F.width + 2) (fun j _ => by
      have := Nat.size_le.2 (F.natAbs_tab_lt i j fun _ => false)
      simp only [Expr.size]
      omega)
  rwa [List.length_finRange] at h

@[blueprint "aux:certified-root-tab-list-size"
  (statement := /-- The table terms of a term of a representation of width $B$ have total
    size at most $\mathrm{cells}\cdot(B+2)$. -/)]
theorem sizeList_tabExprs_le [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (i : ι) :
    Expr.sizeList ((List.finRange L).map fun j => F.tabExpr i j)
      ≤ Layout.cells blk * (F.width + 2) := by
  unfold Layout.cells
  rw [Expr.sizeList_eq_sum, List.map_map, Finset.sum_mul, Fin.sum_univ_def]
  exact List.sum_le_sum fun j _ => F.size_tabExpr_le i j

omit [FinEnum X] in
@[blueprint "aux:certified-root-const-term-size"
  (statement := /-- The closed expression of a term of a representation of width $B$ has
    size at most $4\,(1+\mathrm{cells})(B+1)$. -/)]
theorem size_constTermExpr_le [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (i : ι) :
    (F.constTermExpr i).size ≤ 4 * ((1 + Layout.cells blk) * (F.width + 1)) := by
  have hc : (F.coeff i).natAbs.size ≤ F.width := Nat.size_le.2 (F.natAbs_coeff_lt i)
  have hl := F.sizeList_constTabs_le i
  have hL : L * (F.width + 2) ≤ Layout.cells blk * (F.width + 2) :=
    Nat.mul_le_mul_right _ (Layout.le_cells blk)
  simp only [constTermExpr, Expr.size]
  nlinarith

omit [FinEnum X] in
@[blueprint "aux:certified-root-const-expr-size"
  (statement := /-- The closed expression of a representation has size at most
    $4\,\mathrm{size}(F)+1$. -/)]
theorem size_constExpr_le [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) :
    F.constExpr.size ≤ 4 * F.size + 1 := by
  have h := sizeList_map_le (enum ι) F.constTermExpr _ fun i _ => F.size_constTermExpr_le i
  rw [length_enum] at h
  simp only [constExpr, Expr.size, BlockProduct.size]
  nlinarith

section Derivations

variable {H : Set (Judgement X)} {c : ℕ}

/-- A constant table equals its constant: one truth table on the block. -/
@[blueprint "aux:certified-root-tab-cert"
  (statement := /-- Let $F$ be a block-product representation all of whose tables are
    constant functions, and $W=(1+\mathrm{cells})(B+1)$ ($B$ the width). For every term $i$
    and block $j$ and every $c$:
    $$\mathsf{Cert}[c,\ 4W^2]\vdash_{\mathcal H}\ \Rightarrow
      \mathrm{Tab}_{f_{ij}}(X_j)=\underline{f_{ij}(0)} .$$
    One truth table on the $|X_j|$ variables of the block (rule \texttt{tab\_const}); its
    cost $2^{|X_j|}$ times the size of the table is at most the square of the size of the
    table. -/)]
theorem tabExpr_eq_const_cert [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (hF : ∀ i j a b, F.tab i j a = F.tab i j b) (i : ι) (j : Fin L) :
    Derives H c (4 * ((1 + Layout.cells blk) * (F.width + 1)) ^ 2)
      ([] ⟹ᶜ [.eq (F.tabExpr i j) (.const (F.tab i j fun _ => false))]) := by
  have h : Derives H c
      ((2 ^ (Layout.blockVars blk j).length + 1) * ((F.tabExpr i j).size
        + (Expr.const (F.tab i j fun _ => false) : Expr X).size + 2) + Atom.sizeList [])
      ([] ⟹ᶜ [.eq (F.tabExpr i j) (.const (F.tab i j fun _ => false))]) :=
    Derives.tab_const (Layout.blockVars blk j) _ _ (fun a _ => hF i j _ _) (Nat.zero_le c)
  refine h.mono_cost ?_
  have hk : (F.tab i j fun _ => false).natAbs.size ≤ F.width :=
    Nat.size_le.2 (F.natAbs_tab_lt i j _)
  have key := root_tab_arith (F.size_tabExpr_le i j) (Layout.two_pow_card_le_cells blk j) hk
  rw [Layout.length_blockVars]
  simp only [Expr.size, Atom.sizeList_nil, Nat.add_zero]
  exact key

/-- A term with constant tables equals its closed expression. -/
@[blueprint "aux:certified-root-term-cert"
  (statement := /-- Let $F$ be a block-product representation all of whose tables are
    constant functions, $W=(1+\mathrm{cells})(B+1)$ and $c\ge2$. For every term $i$:
    $$\mathsf{Cert}[c,\ 200\,W^3]\vdash_{\mathcal H}\ \Rightarrow
      \underline{u_i}\cdot\prod\bigl(\mathrm{Tab}_{f_{ij}}(X_j)\bigr)_{j<L}=
      \underline{u_i}\cdot\prod\bigl(\underline{f_{ij}(0)}\bigr)_{j<L} .$$
    The $L\le\mathrm{cells}$ tables, congruence of the iterated product and of the product
    with the coefficient. -/)]
theorem termExpr_eq_constTermExpr_cert [Fintype ι] [FinEnum ι] (hc : 2 ≤ c) (F : BlockProduct blk ι)
    (hF : ∀ i j a b, F.tab i j a = F.tab i j b) (i : ι) :
    Derives H c (200 * ((1 + Layout.cells blk) * (F.width + 1)) ^ 3)
      ([] ⟹ᶜ [.eq (F.termExpr i) (F.constTermExpr i)]) := by
  obtain ⟨W, hW⟩ : ∃ W, W = (1 + Layout.cells blk) * (F.width + 1) := ⟨_, rfl⟩
  rw [← hW]
  have hd₁ := F.opDepthList_tabExprs i
  have hd₂ := F.opDepthList_constTabs (X := X) i
  /-- Step 1: every table equals its constant, and the products over the blocks are equal by
  congruence. -/
  have hprod := Derives.congr_prod_map (H := H) (c := c) (Γ := []) (List.finRange L)
    (fun j => F.tabExpr i j) (fun j => (Expr.const (F.tab i j fun _ => false) : Expr X))
    (fun _ => 4 * W ^ 2) (fun j _ => by rw [hW]; exact F.tabExpr_eq_const_cert hF i j)
    (Nat.zero_le c) (by omega)
  /-- Step 2: congruence of the product with the coefficient. -/
  have hcoef := Derives.eq_refl (H := H) (c := c) (Γ := []) (Expr.const (F.coeff i) : Expr X)
    (Nat.zero_le c) (Nat.zero_le c)
  have hmul := Derives.congr_mul hcoef hprod (by simp only [Expr.opDepth]; omega)
  /-- Step 3: the cost. -/
  refine hmul.mono_cost ?_
  have hu : (F.coeff i).natAbs.size ≤ F.width := Nat.size_le.2 (F.natAbs_coeff_lt i)
  have key := root_term_arith hW (Layout.le_cells blk) (F.sizeList_tabExprs_le i)
    (F.sizeList_constTabs_le i) hu
  simp only [Expr.size, Atom.sizeList_nil, List.map_const', List.sum_replicate,
    List.length_finRange, smul_eq_mul]
  linarith

/-- **A representation with constant tables equals its closed expression.** -/
@[blueprint "aux:certified-root-rep-cert"
  (statement := /-- \textbf{A representation with constant tables is closed.} Let $F$ be a
    block-product representation all of whose tables are constant functions, and $c\ge3$.
    Then
    $$\mathsf{Cert}\bigl[c,\ 240\,(\mathrm{size}(F)+1)^3\bigr]\vdash_{\mathcal H}\ \Rightarrow
      [\![F]\!]=\sum\bigl(\underline{u_i}\cdot\prod(\underline{f_{ij}(0)})_{j<L}\bigr)_{i\in I},$$
    an expression without variables on the right. One truth table per table (each on the
    variables of one block: $2^{|X_j|}\le\mathrm{cells}\le\mathrm{size}(F)$ as soon as there
    is a term) and three congruences; for a representation without terms both sides are the
    empty sum. -/)]
theorem toExpr_eq_constExpr_cert [Fintype ι] [FinEnum ι] (hc : 3 ≤ c) (F : BlockProduct blk ι)
    (hF : ∀ i j a b, F.tab i j a = F.tab i j b) :
    Derives H c (240 * (F.size + 1) ^ 3) ([] ⟹ᶜ [.eq F.toExpr F.constExpr]) := by
  obtain ⟨W, hW⟩ : ∃ W, W = (1 + Layout.cells blk) * (F.width + 1) := ⟨_, rfl⟩
  have hd₁ : Expr.opDepthList ((enum ι).map F.termExpr) ≤ 2 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      exact F.opDepth_termExpr_le i
  have hd₂ : Expr.opDepthList ((enum ι).map F.constTermExpr) ≤ 2 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      exact F.opDepth_constTermExpr_le i
  /-- Step 1: every term equals its closed expression; congruence of the sum over the
  terms. -/
  have hsum := Derives.congr_sum_map (H := H) (c := c) (Γ := []) (enum ι) F.termExpr
    F.constTermExpr (fun _ => 200 * W ^ 3)
    (fun i _ => by rw [hW]; exact F.termExpr_eq_constTermExpr_cert (by omega) hF i)
    (Nat.zero_le c) (by omega)
  /-- Step 2: the cost, with $\mathrm{size}(F)=|I|\,W$. -/
  refine hsum.mono_cost ?_
  have hA := sizeList_map_le (enum ι) F.termExpr _ fun i _ => F.size_termExpr_le i
  have hA' := sizeList_map_le (enum ι) F.constTermExpr _ fun i _ => F.size_constTermExpr_le i
  rw [← hW] at hA hA'
  have hW1 : 1 ≤ W := by rw [hW]; exact Nat.mul_pos (by omega) (by omega)
  have hM : F.size = (enum ι).length * W := by
    rw [hW, length_enum, BlockProduct.size, Nat.mul_assoc]
  have key := root_rep_arith hW1 hM hA hA'
  simp only [Atom.sizeList_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  linarith

end Derivations

end BlockProduct

namespace Certified

open Cert Kernel Atlas Lift

universe u u₁ u₂ u₃

/-- **The root of the descent**: if the descent blocks cover all endpoint bits and the network
has no solution, the flat expression of the level is certifiably `0`. -/
@[blueprint "aux:certified-root"
  (statement := /-- \textbf{The root expression evaluates to zero.} There is an absolute
    constant $K$ such that for every network with $P\equiv0$, every atlas, family of adapted
    permutations, cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$, descent blocks
    $D_1,\dots,D_k$ \emph{covering all endpoint bits}, directions, and every bound $S_{\max}$
    for the sizes of the representations of the tuples:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,\bigl((|\Lambda|^{2^k}+1)(S_{\max}+2)\bigr)^K\bigr]\vdash\
      \Rightarrow\mathrm{Flat}_{[D_1,\dots,D_k]}=\underline0 .$$
    (Paper: ``the root expression is constant, so explicit evaluation proves its value zero on
    the promise''. All bits are summed, so every table of the root level is a constant
    function.) -/)]
theorem root_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃) [Fintype U] [FinEnum U]
    [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E] (N : Network U V E) (d L : ℕ)
    (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (Bs : List (Finset (E ⊕ E))) [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] (Smax : ℕ),
    IsAdaptedFamily π → (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) → (∀ v, ∃ S ∈ Bs, v ∈ S) →
    (∀ ξ, N.target ξ = 0) →
    (∀ lam, (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).size ≤ Smax) →
    Derives (∅ : Set (Judgement (E ⊕ E))) certDepth
      (K * ((Fintype.card (Tuple (A.globalIndex w) Bs.length) + 1) * (Smax + 2)) ^ K)
      ([] ⟹ᶜ [.eq (N.flatExpr A π w Bs dir) (.const 0)]) := by
  refine ⟨12, fun U V E _ _ _ _ _ _ _ N d L A π w Bs _ dir _ Smax hπ hw hcov h0 hS => ?_⟩
  have hcd : certDepth = 16 := rfl
  /-- Step 1 (semantics): the blocks cover all endpoint bits, so every leaf of the squaring
  tree reads every bit from a summed variable, and every table of every representation
  $R_{s(\boldsymbol\lambda)}(\boldsymbol\lambda)$ is a constant function. -/
  have hconst : ∀ (lam : Tuple (A.globalIndex w) Bs.length)
      (i : A.tupleRecords (dir lam) fun p => (lam p).1) (j : Fin L)
      (a b : {v : E ⊕ E // A.physLayout (dir lam) v = j} → Bool),
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).tab i j a
        = (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).tab i j b :=
    fun lam i j a b => N.tab_tupleRep_eq_of_cover A π (dir lam) Bs hcov _ i j a b
  /-- Step 2: every representation equals its closed expression (one truth table per table,
  on the variables of one physical block, and congruences), at a cost polynomial in its
  size. -/
  have hrep : ∀ lam ∈ enum (Tuple (A.globalIndex w) Bs.length),
      Derives (∅ : Set (Judgement (E ⊕ E))) certDepth (240 * (Smax + 1) ^ 3)
        ([] ⟹ᶜ [.eq (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr
          (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr]) := fun lam _ =>
    (BlockProduct.toExpr_eq_constExpr_cert (by omega) _ (hconst lam)).mono_cost
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hS lam)) 3))
  have hd₁ : Expr.opDepthList ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr) ≤ 3 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨lam, -, rfl⟩ := List.mem_map.1 he
      exact BlockProduct.opDepth_toExpr_le _
  have hd₂ : Expr.opDepthList ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr) ≤ 3 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨lam, -, rfl⟩ := List.mem_map.1 he
      exact BlockProduct.opDepth_constExpr_le _
  /-- Step 3: congruence of the sum over the tuples: the flat expression equals a closed
  expression. Operation depth $4$. -/
  have hflat := Derives.congr_sum_map (H := (∅ : Set (Judgement (E ⊕ E)))) (c := certDepth)
    (Γ := []) (enum (Tuple (A.globalIndex w) Bs.length))
    (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr)
    (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)
    (fun _ => 240 * (Smax + 1) ^ 3) hrep (Nat.zero_le _) (by omega)
  /-- Step 4: the closed expression has the value of the flat expression (soundness of the
  derivation of Step 3), which is $H_0=0$ because $P\equiv0$; a closed evaluation gives
  $\Rightarrow(\text{closed})=\underline0$. -/
  have hvars : (Expr.sum ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)).vars = [] := by
    simp only [Expr.vars]
    refine Lists.varsList_eq_nil_iff.2 fun e he => ?_
    obtain ⟨lam, -, rfl⟩ := List.mem_map.1 he
    exact BlockProduct.vars_constExpr _
  have hval : ∀ σ : E ⊕ E → Bool,
      (Expr.sum ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
        (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)).eval σ
        = (Expr.const 0 : Expr (E ⊕ E)).eval σ := fun σ => by
    obtain ⟨Q, hQ, hQh⟩ := hflat.valid σ (fun P hP => absurd hP List.not_mem_nil)
    rw [List.mem_singleton] at hQ
    subst hQ
    have h1 : (N.flatExpr A π w Bs dir).eval σ = _ := hQh
    rw [← h1, N.eval_flatExpr_eq_sqLift A π hπ w hw Bs dir σ]
    exact (forall_sqLift_eq_zero_iff N.target Bs).2 h0 σ
  have hclosed := Derives.closed_eq (H := (∅ : Set (Judgement (E ⊕ E)))) (c := certDepth)
    (Γ := []) _ (.const 0) hvars rfl hval (Nat.zero_le _)
    (by simp only [Expr.opDepth]; omega)
  /-- Step 5: transitivity, and the cost: with $Y=(|\Lambda|^{T}+1)(S_{\max}+2)$ the total is
  at most $240\,Y^3+16\,Y^2+104\,Y\le360\,Y^3\le12\,Y^{12}$ ($Y\ge2$): $K=12$. -/
  refine (Derives.eq_trans hflat hclosed).mono_cost ?_
  have hA := sizeList_map_le (enum (Tuple (A.globalIndex w) Bs.length))
    (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr) (4 * Smax + 1)
    fun lam _ => (BlockProduct.size_toExpr_le _).trans (by have := hS lam; omega)
  have hA' := sizeList_map_le (enum (Tuple (A.globalIndex w) Bs.length))
    (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr) (4 * Smax + 1)
    fun lam _ => (BlockProduct.size_constExpr_le _).trans (by have := hS lam; omega)
  have key := root_final_arith hA hA'
  rw [length_enum] at key
  simp only [Expr.size, Atom.sizeList_nil, List.map_const', List.sum_replicate, smul_eq_mul,
    Int.natAbs_zero, Nat.size_zero, length_enum]
  linarith

/-! ### The descent: one level, the induction over the blocks -/

section Descent

variable {X : Type u} [DecidableEq X] [FinEnum X]

/-- The number of the assignments of a block. -/
@[blueprint "aux:certified-descent-length-enum"
  (statement := /-- A finite set $S$ of variables has $2^{|S|}$ assignments: the enumeration
    of $\{0,1\}^S$ has $2^{|S|}$ entries. -/)]
theorem descent_length_enum (S : Finset X) : (enum (S → Bool)).length = 2 ^ S.card := by
  rw [length_enum, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- The size of a square sum. -/
@[blueprint "aux:certified-descent-size-sqsum"
  (statement := /-- The total size of the squares of the restrictions of $e$ to the
    assignments of $S$ is at most $2^{|S|}(2|e|+1)$; so
    $|\mathrm{SqSum}_S(e)|\le2^{|S|}(2|e|+1)+1$. -/)]
theorem descent_sizeList_sqSum_le (S : Finset X) (e : Expr X) :
    Expr.sizeList (((enum (S → Bool)).map fun a => e.restrict (Layout.fix S a)).map
      fun g => Expr.mul g g) ≤ 2 ^ S.card * (2 * e.size + 1) := by
  rw [List.map_map]
  have h := sizeList_map_le (enum (S → Bool))
    ((fun g => Expr.mul g g) ∘ fun a => e.restrict (Layout.fix S a)) (2 * e.size + 1)
    (fun a _ => by
      have := Literals.size_restrict_le (Layout.fix S a) e
      simp only [Function.comp, Expr.size]
      omega)
  rwa [descent_length_enum] at h

/-- The polynomial inequality of one level of the descent. -/
@[blueprint "aux:certified-descent-level-arith"
  (statement := /-- For natural numbers $m\ge1$, $q\le m$, $a$ and $Q\le m(2a+1)$:
    $$20Q+80+500\,(m+1)^2\bigl(m(2a+1)+4\bigr)+100\,(a+2+q)^2\le4200\,m^3(a+3)^2 .$$ -/)]
theorem descent_level_arith {m q a Q : ℕ} (hm : 1 ≤ m) (hq : q ≤ m)
    (hQ : Q ≤ m * (2 * a + 1)) :
    20 * Q + 80 + 500 * (m + 1) ^ 2 * (m * (2 * a + 1) + 4) + 100 * (a + 2 + q) ^ 2
      ≤ 4200 * m ^ 3 * (a + 3) ^ 2 := by
  have hW : m * (2 * a + 1) + 4 ≤ 2 * (m * (a + 3)) := by nlinarith
  have h1 : (m + 1) ^ 2 ≤ 4 * m ^ 2 := by nlinarith
  have h2 : (m + 1) ^ 2 * (m * (2 * a + 1) + 4) ≤ 8 * (m ^ 3 * (a + 3)) :=
    calc (m + 1) ^ 2 * (m * (2 * a + 1) + 4) ≤ 4 * m ^ 2 * (2 * (m * (a + 3))) :=
          Nat.mul_le_mul h1 hW
      _ = 8 * (m ^ 3 * (a + 3)) := by ring
  have h3 : a + 2 + q ≤ m * (a + 3) := by nlinarith
  have h4 : (a + 2 + q) ^ 2 ≤ m ^ 2 * (a + 3) ^ 2 :=
    calc (a + 2 + q) ^ 2 ≤ (m * (a + 3)) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = m ^ 2 * (a + 3) ^ 2 := by ring
  have h5 : m * (a + 3) ≤ m ^ 3 * (a + 3) ^ 2 :=
    Nat.mul_le_mul (Nat.le_self_pow (by norm_num) m) (Nat.le_self_pow (by norm_num) _)
  have h6 : m ^ 3 * (a + 3) ≤ m ^ 3 * (a + 3) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  have h7 : m ^ 2 * (a + 3) ^ 2 ≤ m ^ 3 * (a + 3) ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hm (by norm_num))
  have h8 : 20 * Q + 80 ≤ 40 * (m * (a + 3)) := by nlinarith
  linarith

/-- **One level of the descent**: from `h = 0` and `h = SqSum_S(h')`, derive `h' = 0`. -/
@[blueprint "aux:certified-descent-level"
  (statement := /-- \textbf{One level of the descent.} Let $S$ be a finite set of $q$
    variables and $h,h'$ expressions with $\mathrm{od}(h')+3\le c$. From
    $\mathsf{Cert}[c,s_1]\vdash_{\mathcal H}\ \Rightarrow h=\underline0$ and
    $\mathsf{Cert}[c,s_2]\vdash_{\mathcal H}\ \Rightarrow h=\mathrm{SqSum}_S(h')$:
    $$\mathsf{Cert}\bigl[c,\ 2^q\bigl(s_1+s_2+20|h|+4200\,(2^q)^3(|h'|+3)^2\bigr)\bigr]
      \vdash_{\mathcal H}\ \Rightarrow h'=\underline0 .$$
    Derivation: $\mathrm{SqSum}_S(h')=\underline0$ by symmetry and transitivity; every
    restricted zero $h'^{S\mapsto a}=\underline0$ by the nonnegative-square template
    (a sum of $2^q$ squares); $h'=\underline0$ by the case split over the variables of $S$
    (equality from all restrictions). The $2^q$ cases each pay $s_1+s_2$: in the descent
    both premises are hypotheses, so that $s_1,s_2$ are weights. -/)]
theorem descent_level {H : Set (Judgement X)} {c : ℕ} (S : Finset X) (h h' : Expr X)
    (hc : h'.opDepth + 3 ≤ c) {s₁ s₂ : ℕ}
    (h₁ : Derives H c s₁ ([] ⟹ᶜ [.eq h (.const 0)]))
    (h₂ : Derives H c s₂ ([] ⟹ᶜ [.eq h (sqSumExpr S h')])) :
    Derives H c
      (2 ^ S.card * (s₁ + s₂ + 20 * h.size + 4200 * (2 ^ S.card) ^ 3 * (h'.size + 3) ^ 2))
      ([] ⟹ᶜ [.eq h' (.const 0)]) := by
  obtain ⟨gs, hgs⟩ : ∃ gs, gs = (enum (S → Bool)).map fun a => h'.restrict (Layout.fix S a) :=
    ⟨_, rfl⟩
  have hQ : sqSumExpr S h' = .sum (gs.map fun g => .mul g g) := by rw [hgs]; rfl
  have hlen : gs.length = 2 ^ S.card := by rw [hgs, List.length_map, descent_length_enum]
  have hsz : Expr.sizeList (gs.map fun g => Expr.mul g g) ≤ 2 ^ S.card * (2 * h'.size + 1) := by
    rw [hgs]
    exact descent_sizeList_sqSum_le S h'
  have hdep : Expr.opDepthList gs + 3 ≤ c := by
    have : Expr.opDepthList gs ≤ h'.opDepth := Expr.opDepthList_le_iff.2 fun g hg => by
      rw [hgs] at hg
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
      exact le_of_eq (opDepth_restrict _ _)
    omega
  rw [hQ] at h₂
  /-- Step 1: $\mathrm{SqSum}_S(h')=\underline0$, by symmetry and transitivity. -/
  have e2 := Derives.eq_trans (Derives.eq_symm h₂) h₁
  /-- Step 2: every restricted zero $h'^{S\mapsto a}=\underline0$, by the nonnegative-square
  template for the $2^{|S|}$ squares. -/
  have hz : ∀ a : S → Bool, Derives H c _
      ([] ⟹ᶜ [.eq (h'.restrict (Layout.fix S a)) (.const 0)]) := fun a =>
    Example.eq_zero_of_sum_sq gs (W := 2 ^ S.card * (2 * h'.size + 1) + 4) (by omega) hdep e2 _
      (by rw [hgs]; exact List.mem_map.2 ⟨a, mem_enum a, rfl⟩)
  /-- Step 3: $h'=\underline0$, by the case split over the variables of $S$ (equality from
  all restrictions). -/
  have hfin := Derives.eq_of_forall_restrict (H := H) (c := c) S.toList (Γ := []) h' (.const 0)
    (fun a => Layout.fix S fun v => a v.1)
    (fun a v _ b hb => by
      unfold Layout.fix at hb
      split_ifs at hb with hv
      exact ⟨Finset.mem_toList.2 hv, (Option.some.inj hb).symm⟩)
    (fun a => hz _)
  /-- Step 4: the cost. -/
  refine hfin.mono_cost ?_
  rw [Finset.length_toList, hlen]
  refine Nat.mul_le_mul_left _ ?_
  have hq : S.card ≤ 2 ^ S.card := Nat.lt_two_pow_self.le
  have hm : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  have key := descent_level_arith (a := h'.size) hm hq hsz
  simp only [Expr.size, Atom.sizeList_nil, Int.natAbs_zero, Nat.size_zero, Nat.zero_add,
    Nat.add_zero]
  omega

omit [FinEnum X] in
omit [DecidableEq X] in
/-- A hypothesis `⟹ a = b`, with its weight as the cost. -/
@[blueprint "aux:certified-descent-hyp-eq"
  (statement := /-- If $\Rightarrow a=b$ is a hypothesis of $\mathcal H$ and
    $\mathrm{od}(a),\mathrm{od}(b)\le c$, then
    $\mathsf{Cert}[c,\ |a|+|b|+2]\vdash_{\mathcal H}\ \Rightarrow a=b$ (the cost is the weight
    of the judgement). -/)]
theorem descent_hyp_eq {H : Set (Judgement X)} {c : ℕ} {a b : Expr X}
    (hJ : ([] ⟹ᶜ [.eq a b]) ∈ H) (ha : a.opDepth ≤ c) (hb : b.opDepth ≤ c) :
    Derives H c (a.size + b.size + 2) ([] ⟹ᶜ [.eq a b]) := by
  refine (Derives.hyp hJ ?_).mono_cost ?_
  · simp only [Judgement.depth, Atom.depthList, Atom.depth]
    omega
  · simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size]
    omega

/-- The cost of one level is at most the uniform bound of the levels. -/
@[blueprint "aux:certified-descent-chain-arith"
  (statement := /-- For natural numbers $1\le m\le B$, $g,a\le M$ and $Q\le m(2a+1)+1$:
    $$m\bigl((g+4)+(g+Q+2)+20g+4200\,m^3(a+3)^2\bigr)\le4300\,B^4(M+3)^2 .$$ -/)]
theorem descent_chain_arith {m B g a M Q : ℕ} (hm : 1 ≤ m) (hmB : m ≤ B) (hg : g ≤ M)
    (ha : a ≤ M) (hQ : Q ≤ m * (2 * a + 1) + 1) :
    m * ((g + 2 + 2) + (g + Q + 2) + 20 * g + 4200 * m ^ 3 * (a + 3) ^ 2)
      ≤ 4300 * B ^ 4 * (M + 3) ^ 2 := by
  have h1 : m ^ 3 * (a + 3) ^ 2 ≤ m ^ 3 * (M + 3) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 1 * (M + 3) ≤ m ^ 3 * (M + 3) ^ 2 :=
    Nat.mul_le_mul (Nat.one_le_pow _ _ hm) (Nat.le_self_pow (by norm_num) _)
  have h3 : m * (M + 3) ≤ m ^ 3 * (M + 3) ^ 2 :=
    Nat.mul_le_mul (Nat.le_self_pow (by norm_num) m) (Nat.le_self_pow (by norm_num) _)
  have h4 : m * (2 * a + 1) ≤ 2 * (m * (M + 3)) := by nlinarith
  have h5 : (g + 2 + 2) + (g + Q + 2) + 20 * g + 4200 * m ^ 3 * (a + 3) ^ 2
      ≤ 4300 * (m ^ 3 * (M + 3) ^ 2) := by linarith
  calc m * ((g + 2 + 2) + (g + Q + 2) + 20 * g + 4200 * m ^ 3 * (a + 3) ^ 2)
      ≤ m * (4300 * (m ^ 3 * (M + 3) ^ 2)) := Nat.mul_le_mul_left _ h5
    _ = 4300 * m ^ 4 * (M + 3) ^ 2 := by ring
    _ ≤ 4300 * B ^ 4 * (M + 3) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmB 4))

/-- **All levels of the descent**, every zero a shared line. -/
@[blueprint "aux:certified-descent-chain"
  (statement := /-- \textbf{The levels of the descent.} Let $B_1,\dots,B_r$ be finite sets of
    at most $b$ variables and $h_0,\dots,h_r$ expressions of size at most $M$ with
    $\mathrm{od}(h_i)+3\le c$. If the adjacent-level judgements
    $\Rightarrow h_i=\mathrm{SqSum}_{B_{i+1}}(h_{i+1})$ and the root $\Rightarrow h_0=\underline0$
    are hypotheses of $\mathcal H$, then
    $$\mathsf{Cert}\bigl[c,\ (r+1)\cdot4300\,(2^b)^4(M+3)^2\bigr]\vdash_{\mathcal H}\
      \Rightarrow h_r=\underline0 .$$
    Induction on the list of blocks: one level derives $\Rightarrow h_1=\underline0$ from the
    hypotheses, and by the chain rule this judgement is a hypothesis of the remaining levels,
    so that the costs of the levels add up and no zero is derived twice. For $r=0$ the
    conclusion is the root hypothesis. -/)]
theorem descent_chain {c : ℕ} (b M : ℕ) : ∀ (Ss : List (Finset X)) (hs : List (Expr X))
    (H : Set (Judgement X)), hs.length = Ss.length + 1 → (∀ S ∈ Ss, S.card ≤ b) →
    (∀ h ∈ hs, h.opDepth + 3 ≤ c) → (∀ h ∈ hs, h.size ≤ M) →
    (∀ J ∈ descentHyps Ss hs, J ∈ H) →
    ([] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)]) ∈ H →
    Derives H c (hs.length * (4300 * (2 ^ b) ^ 4 * (M + 3) ^ 2))
      ([] ⟹ᶜ [.eq (hs.getLastD (.const 0)) (.const 0)])
  | [], hs, H, hlen, _, hdep, hsize, _, hroot => by
    /-- No block: $h_r=h_0$ and the conclusion is the root hypothesis. -/
    obtain ⟨h₀, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hd := hdep h₀ (by simp)
    have hM := hsize h₀ (by simp)
    refine (descent_hyp_eq hroot (by simp only [List.headD_cons]; omega)
      (Nat.zero_le c)).mono_cost ?_
    have h1 : 1 * (M + 3) ≤ (2 ^ b) ^ 4 * (M + 3) ^ 2 :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ Nat.one_le_two_pow) (Nat.le_self_pow (by norm_num) _)
    simp only [List.headD_cons, Expr.size, Int.natAbs_zero, Nat.size_zero, List.length_cons,
      List.length_nil]
    linarith
  | S :: Ss, hs, H, hlen, hb, hdep, hsize, hH, hroot => by
    rcases hs with _ | ⟨h, _ | ⟨h', hs'⟩⟩
    · simp at hlen
    · simp at hlen
    have hd := hdep h (by simp)
    have hd' := hdep h' (by simp)
    /-- Step 1: the first level, from the hypotheses $h_0=\underline0$ and
    $h_0=\mathrm{SqSum}_{B_1}(h_1)$: the line $h_1=\underline0$. -/
    have hJ₀ : ([] ⟹ᶜ [.eq h (sqSumExpr S h')]) ∈ H := hH _ (by simp [descentHyps])
    have r₁ := descent_hyp_eq (c := c) hroot (by simp only [List.headD_cons]; omega)
      (Nat.zero_le c)
    have r₂ := descent_hyp_eq (c := c) hJ₀ (by omega)
      (by have := opDepth_sqSumExpr_le S h'; omega)
    simp only [List.headD_cons] at r₁
    have lev := descent_level S h h' hd' r₁ r₂
    /-- Step 2: the remaining levels, with the line $h_1=\underline0$ as a hypothesis (chain
    rule). -/
    have ih := descent_chain (c := c) b M Ss (h' :: hs')
      (insert ([] ⟹ᶜ [.eq h' (.const 0)]) H) (by simpa using hlen)
      (fun S' hS' => hb S' (List.mem_cons_of_mem _ hS'))
      (fun x hx => hdep x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsize x (List.mem_cons_of_mem _ hx))
      (fun J hJ => Set.mem_insert_of_mem _ (hH J (by simp [descentHyps, hJ])))
      (Set.mem_insert _ _)
    have hfin := Derives.chain lev ih
    simp only [List.getLastD_cons] at hfin ⊢
    /-- Step 3: the cost of the first level is at most the uniform bound. -/
    refine hfin.mono_cost ?_
    have hQ : (sqSumExpr S h').size ≤ 2 ^ S.card * (2 * h'.size + 1) + 1 := by
      have := descent_sizeList_sqSum_le S h'
      simp only [sqSumExpr, Expr.size]
      omega
    have hlev := descent_chain_arith (g := h.size) (M := M) Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (hb S (by simp)))
      (hsize h (by simp)) (hsize h' (by simp)) hQ
    simp only [Expr.size, Int.natAbs_zero, Nat.size_zero, List.length_cons] at hlev ⊢
    linarith

/-- The final cost bound of the descent. -/
@[blueprint "aux:certified-descent-final-arith"
  (statement := /-- For natural numbers $B,p\ge1$, $L\le M$ and $l\le M+2$:
    $$(p+l+2)+L\cdot4300\,B^4(M+3)^2+12\,(p+l+2)+24\le12\,\bigl(B(M+p+2)\bigr)^{12}.$$ -/)]
theorem descent_final_arith {B M p L l : ℕ} (hB : 1 ≤ B) (hp : 1 ≤ p) (hL : L ≤ M)
    (hl : l ≤ M + 2) :
    (p + l + 2) + L * (4300 * B ^ 4 * (M + 3) ^ 2) + 12 * (p + l + 2) + 24
      ≤ 12 * (B * (M + p + 2)) ^ 12 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = M + p + 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B * Z := ⟨_, rfl⟩
  rw [← hZ, ← hY]
  have hYZ : Z ≤ Y := by rw [hY]; exact Nat.le_mul_of_pos_left _ hB
  have h1 : L * (4300 * B ^ 4 * (M + 3) ^ 2) ≤ 4300 * Y ^ 4 :=
    calc L * (4300 * B ^ 4 * (M + 3) ^ 2) ≤ Z * (4300 * B ^ 4 * Z ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
      _ = 4300 * (B ^ 4 * Z ^ 3) := by ring
      _ ≤ 4300 * (B ^ 4 * Z ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (by norm_num)))
      _ = 4300 * Y ^ 4 := by rw [hY]; ring
  have h2 : Y ≤ Y ^ 4 := Nat.le_self_pow (by norm_num) Y
  have h3 : 6561 * Y ^ 4 ≤ Y ^ 12 :=
    calc 6561 * Y ^ 4 = 3 ^ 8 * Y ^ 4 := by norm_num
      _ ≤ Y ^ 8 * Y ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 8)
      _ = Y ^ 12 := by ring
  linarith

end Descent

/-- **The descent** (`prop:abstractlift`, generic form): from the root `h_0 = 0`, the
adjacent-level identities and the terminal identity `P = h_r`, derive `P = 0`. -/
@[blueprint "aux:certified-descent"
  (statement := /-- \textbf{The descent.} There is an absolute constant $K$ such that for all
    finite sets $B_1,\dots,B_r$ of at most $b$ variables, all expressions $h_0,\dots,h_r$ and
    $P$ with $\mathrm{od}(h_i)+3\le c$ and $\mathrm{od}(P)\le c$: from the hypotheses
    $$\Rightarrow h_0=\underline0,\qquad
      \Rightarrow h_i=\mathrm{SqSum}_{B_{i+1}}(h_{i+1})\ (0\le i<r),\qquad
      \Rightarrow P=h_r$$
    the judgement $\Rightarrow P=\underline0$ has a certified derivation of operation depth
    $c$ and cost $K\,(2^b(\sum_i|h_i|+|P|+2))^K$. The depth is the depth of the level
    expressions plus $3$, whatever $r$. (Paper, proof of Proposition
    \texttt{prop:abstractlift}: ``at each level combine the already proved $H_i=0$ with the
    certified square identity and the nonnegative-square template to derive all next-block
    restricted zeros \dots\ The exhaustive case deduction and cuts produce the next zero
    without specializing the proof of the previous zero.'') -/)]
theorem descent_cert : ∃ K : ℕ, ∀ (X : Type u) [DecidableEq X] [FinEnum X] (Ss : List (Finset X))
    (hs : List (Expr X)) (P : Expr X) (b c : ℕ), hs.length = Ss.length + 1 →
    (∀ S ∈ Ss, S.card ≤ b) → (∀ h ∈ hs, h.opDepth + 3 ≤ c) → P.opDepth ≤ c →
    Derives ({J | J ∈ descentHyps Ss hs} ∪
        {[] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)],
          [] ⟹ᶜ [.eq P (hs.getLastD (.const 0))]}) c
      (K * (2 ^ b * (Expr.sizeList hs + P.size + 2)) ^ K) ([] ⟹ᶜ [.eq P (.const 0)]) := by
  refine ⟨12, fun X _ _ Ss hs P b c hlen hb hdep hP => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H : Set (Judgement X), H = {J | J ∈ descentHyps Ss hs} ∪
      {[] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)],
        [] ⟹ᶜ [.eq P (hs.getLastD (.const 0))]} := ⟨_, rfl⟩
  rw [← hH]
  /-- Step 1: all levels (`descent\_chain`): from the root hypothesis and the adjacent-level
  hypotheses, $\Rightarrow h_r=\underline0$ at the cost $(r+1)\cdot4300\,(2^b)^4(M+3)^2$ with
  $M=\sum_i|h_i|$. One level derives all restricted zeros $h_{i+1}^{B_{i+1}\mapsto a}
  =\underline0$ by the nonnegative-square template and $h_{i+1}=\underline0$ by the case
  split over $B_{i+1}$; every zero $h_i=\underline0$ is a shared line (chain rule), never
  derived twice, and no expression grows with $r$. -/
  have hlast := descent_chain (c := c) b (Expr.sizeList hs) Ss hs H hlen hb hdep
    (fun h hh => Expr.size_le_sizeList hh) (fun J hJ => by rw [hH]; exact Or.inl hJ)
    (by rw [hH]; exact Or.inr (Or.inl rfl))
  /-- Step 2: the terminal hypothesis $\Rightarrow P=h_r$ (its expressions have operation
  depth at most $c$) and transitivity: $\Rightarrow P=\underline0$. -/
  have hmem : hs.getLastD (.const 0) ∈ Expr.const 0 :: hs := List.getLastD_mem_cons
  have hld : (hs.getLastD (.const 0)).opDepth ≤ c := by
    rcases List.mem_cons.1 hmem with h | h
    · rw [h]; exact Nat.zero_le c
    · have := hdep _ h; omega
  have hls : (hs.getLastD (.const 0)).size ≤ Expr.sizeList hs + 2 := by
    rcases List.mem_cons.1 hmem with h | h
    · rw [h]; simp [Expr.size]
    · have := Expr.size_le_sizeList h; omega
  have hterm := descent_hyp_eq (c := c) (H := H) (a := P) (b := hs.getLastD (.const 0))
    (by rw [hH]; exact Or.inr (Or.inr rfl)) hP hld
  /-- Step 3: the cost. With $Y=2^b(\sum_i|h_i|+|P|+2)\ge3$ the total is at most
  $4400\,Y^4\le12\,Y^{12}$: $K=12$. -/
  refine (Derives.eq_trans hterm hlast).mono_cost ?_
  have hfin := descent_final_arith (B := 2 ^ b) (M := Expr.sizeList hs) (p := P.size)
    (L := hs.length) Nat.one_le_two_pow (Expr.size_pos P) (Expr.length_le_sizeList hs) hls
  simp only [Expr.size, Atom.sizeList_nil, Int.natAbs_zero, Nat.size_zero]
  omega

end Certified

end TC0SubExp
