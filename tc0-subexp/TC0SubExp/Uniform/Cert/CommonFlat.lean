import TC0SubExp.Uniform.Cert.CommonLin
import TC0SubExp.Certified.CommonFlat

/-!
# The flattened prefix identities, with the lists named (stage U5, parts M)

Every producing statement of `Certified/CommonFlat.lean` (namespace `BlockProduct`) as a pack
`P.X.pack` whose witness is the generator `P.X.gen` (namespace `P`: `L` is the number of
blocks here), the realized statement `LRealizes.X`, and the library's statement recovered
(`example : type_of% @BlockProduct.X`).

* The generators are functions of the typed data: the representation `F`, the family of prefix
  bases `B`, the level `j` (with `j < L` where the library's statement has it) and the terms.
* `flat_levels`: the lists of the levels are `P.flatZs F B`, the flattened identities of a
  level paired with their generators (level `0`: `flat_base`; level `j + 1`: `flat_step`,
  which needs `j < L`; for `j ≥ L` the list `[]`, never used: the realized statement of
  `chain_levels` reads the levels `j + 1 ≤ L` only).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace BlockProduct

open Certified Cert CertFO Matrix

universe u v

/-! ### The recurrence and a line from the hypotheses -/

namespace P

/-- `BlockProduct.flat_rec`. -/
noncomputable def flatRec.pack {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} (F : BlockProduct blk ι) {j : ℕ} (hj : j < L) (i : ι) :
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ}, 2 ≤ c →
      LRealizes ρ H c (2 * (F.vecExpr j i).size + 2 * (F.tabExpr i ⟨j, hj⟩).size + 3)
        ([] ⟹ᶜ [.eq (F.vecExpr (j + 1) i) (.mul (F.vecExpr j i) (F.tabExpr i ⟨j, hj⟩))])} :=
  ⟨_, fun {H c} hc => by
    have hd := Od.list_map (l := (List.finRange L).filter fun k : Fin L => (k : ℕ) < j)
      (f := fun k => F.tabExpr i k) (n := 0) fun _ => le_rfl
    have h := LRealizes.ax (H := H) (c := c)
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
    omega⟩

/-- The generator of `flat_rec`: one axiom. -/
noncomputable def flatRec.gen {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} (F : BlockProduct blk ι) {j : ℕ} (hj : j < L) (i : ι) :
    List (FStep X) :=
  (flatRec.pack F hj i).1

end P

@[blueprint "uni:flat-rec"
  (statement := /-- \emph{The recurrence of the prefix products, with the list named}: under
    the hypotheses and with the cost of \texttt{BlockProduct.flat\_rec}, the one-step list
    (the axiom of a product with one more factor) realizes
    $\Rightarrow V_{j+1,i}=V_{j,i}\cdot\mathrm{Tab}_{f_{ij}}(X_j)$. -/)]
theorem LRealizes.flat_rec {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L}
    {ι : Type v} (F : BlockProduct blk ι) {j : ℕ} (hj : j < L) (i : ι)
    (H : Set (Judgement X)) {c : ℕ} (hc : 2 ≤ c) :
    LRealizes (P.flatRec.gen F hj i) H c
      (2 * (F.vecExpr j i).size + 2 * (F.tabExpr i ⟨j, hj⟩).size + 3)
      ([] ⟹ᶜ [.eq (F.vecExpr (j + 1) i) (.mul (F.vecExpr j i) (F.tabExpr i ⟨j, hj⟩))]) :=
  (P.flatRec.pack F hj i).2 hc

example : type_of% @BlockProduct.flat_rec.{u, v} := fun {_ _ _ _} _ _ F {_} hj i H {_} hc => by
  classical
  exact (LRealizes.flat_rec F hj i H hc).derives

namespace P

/-- `BlockProduct.flat_hyp`. -/
noncomputable def flatHyp.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
      {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → ℕ → ι → List (FStep X) //
    ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
      {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ)
      (H : Set (Judgement X)) (i : ι),
      flatJ F B j i ∈ H →
      LRealizes (σ F B j i) H 6 (C * F.flatBudget ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
          (.sum ((enum ι).map fun i' => .mul (.const ((B j).proj i i')) (F.vecExpr j i')))])} :=
  ⟨_, ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j H i hH => by
    have hW := F.one_le_flatBudget
    have hl := F.length_enum_le_flatBudget
    have hΔ := (B j).size_den_le_flatBudget
    have hP := (B j).size_proj_le_flatBudget
    have hV := F.size_vecExpr_le_flatBudget j
    have hdV := F.opDepth_vecExpr_le j
    refine (Lin.LRealizes.hyp_eq hH (by cert_od) (by cert_od)).mono_cost ?_
    cert_bd⟩⟩

/-- The generator of `flat_hyp`: one hypothesis step. -/
noncomputable def flatHyp.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι) :
    List (FStep X) :=
  flatHyp.pack.1 F B j i

end P

@[blueprint "uni:flat-hyp"
  (statement := /-- \emph{A line of level $j$ from the hypotheses, with the list named}: the
    generator realizes the conclusion of \texttt{BlockProduct.flat\_hyp}, with absolute
    constants $C,K$, under its hypothesis. -/)]
theorem LRealizes.flat_hyp : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (H : Set (Judgement X))
    (i : ι),
    flatJ F B j i ∈ H →
    LRealizes (P.flatHyp.gen F B j i) H 6 (C * F.flatBudget ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
        (.sum ((enum ι).map fun i' => .mul (.const ((B j).proj i i')) (F.vecExpr j i')))]) :=
  P.flatHyp.pack.2

example : type_of% @BlockProduct.flat_hyp.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.flat_hyp.{u, v}
  exact ⟨C, K, fun F B j H i hH => (h F B j H i hH).derives⟩

/-! ### Level `0` and the local truth tables -/

namespace P

/-- `BlockProduct.flat_base`. -/
noncomputable def flatBase.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
      {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → ι → List (FStep X) //
    ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
      {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (i : ι),
      LRealizes (σ F B i) H 6 (C * F.flatBudget ^ K) (flatJ F B 0 i)} :=
  ⟨_, ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B H i => by
    have hW := F.one_le_flatBudget
    have hl := F.length_enum_le_flatBudget
    have hΔ := (B 0).size_den_le_flatBudget
    have hP := (B 0).size_proj_le_flatBudget
    have hV := F.size_vecExpr_le_flatBudget 0
    have hdV := F.opDepth_vecExpr_le 0
    have hv : ∀ i' : ι, (F.vecExpr 0 i').vars = [] := fun i' => by
      rw [vecExpr_zero]
      rfl
    have h := LRealizes.closed_eq (H := H) (c := 6) (Γ := [])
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
    cert_bd⟩⟩

/-- The generator of `flat_base`: one closed evaluation. -/
noncomputable def flatBase.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (i : ι) : List (FStep X) :=
  flatBase.pack.1 F B i

end P

@[blueprint "uni:flat-base"
  (statement := /-- \emph{Level $0$, with the list named}: the generator (one truth-table
    axiom without variables and a weakening) realizes the conclusion of
    \texttt{BlockProduct.flat\_base}, with absolute constants $C,K$. -/)]
theorem LRealizes.flat_base : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (H : Set (Judgement X)) (i : ι),
    LRealizes (P.flatBase.gen F B i) H 6 (C * F.flatBudget ^ K) (flatJ F B 0 i) :=
  P.flatBase.pack.2

example : type_of% @BlockProduct.flat_base.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.flat_base.{u, v}
  exact ⟨C, K, fun F B H i => (h F B H i).derives⟩

namespace P

/-- `BlockProduct.flat_tt`. -/
noncomputable def flatTt.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
      {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → (j : ℕ) → j < L → ι → ι →
      List (FStep X) //
    ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
      {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L)
      (H : Set (Judgement X)) (i i' : ι),
      LRealizes (σ F B j hj i i') H 6 (C * F.flatBudget ^ K)
        ([] ⟹ᶜ [.eq
          (.mul (.mul (.const (B (j + 1)).den) (F.tabExpr i ⟨j, hj⟩)) (.const ((B j).proj i i')))
          (.sum ((enum ι).map fun i'' =>
            .mul (.mul (.const ((B (j + 1)).proj i i'')) (F.tabExpr i'' ⟨j, hj⟩))
              (.const ((B j).proj i'' i'))))])} :=
  ⟨_, ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j hj H i i' => by
    have hW := F.one_le_flatBudget
    have hl := F.length_enum_le_flatBudget
    have hΔ := (B (j + 1)).size_den_le_flatBudget
    have hP := (B j).size_proj_le_flatBudget
    have hP' := (B (j + 1)).size_proj_le_flatBudget
    have hT : ∀ i, (F.tabExpr i ⟨j, hj⟩).size ≤ F.flatBudget :=
      fun i => F.size_tabExpr_le_flatBudget i _
    have h2 := F.two_pow_blockVars_le_flatBudget ⟨j, hj⟩
    have hdT : ∀ i, (F.tabExpr i ⟨j, hj⟩).opDepth ≤ 0 := fun i => le_rfl
    have h := LRealizes.tt_eq (H := H) (c := 6) (Layout.blockVars blk ⟨j, hj⟩)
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
    cert_bd⟩⟩

/-- The generator of `flat_tt`: one truth-table axiom on the variables of the block `j`. -/
noncomputable def flatTt.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L) (i i' : ι) :
    List (FStep X) :=
  flatTt.pack.1 F B j hj i i'

end P

@[blueprint "uni:flat-tt"
  (statement := /-- \emph{The local truth tables, with the lists named}: the generator (one
    truth-table axiom on the variables of the block $j$) realizes the conclusion of
    \texttt{BlockProduct.flat\_tt}, with absolute constants $C,K$. -/)]
theorem LRealizes.flat_tt : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L)
    (H : Set (Judgement X)) (i i' : ι),
    LRealizes (P.flatTt.gen F B j hj i i') H 6 (C * F.flatBudget ^ K)
      ([] ⟹ᶜ [.eq
        (.mul (.mul (.const (B (j + 1)).den) (F.tabExpr i ⟨j, hj⟩)) (.const ((B j).proj i i')))
        (.sum ((enum ι).map fun i'' =>
          .mul (.mul (.const ((B (j + 1)).proj i i'')) (F.tabExpr i'' ⟨j, hj⟩))
            (.const ((B j).proj i'' i'))))]) :=
  P.flatTt.pack.2

example : type_of% @BlockProduct.flat_tt.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.flat_tt.{u, v}
  exact ⟨C, K, fun F B j hj H i i' => (h F B j hj H i i').derives⟩

/-! ### The step, the levels and the lines -/

namespace P

/-- `BlockProduct.flat_step`; the premises of `Lin.basis_step` are the generators of
`flat_rec`, `flat_hyp` and `flat_tt`. -/
noncomputable def flatStep.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
      {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → (j : ℕ) → j < L → ι →
      List (FStep X) //
    ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
      {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L)
      (H : Set (Judgement X)), (∀ i, flatJ F B j i ∈ H) →
      ∀ i, LRealizes (σ F B j hj i) H 6 (C * F.flatBudget ^ K) (flatJ F B (j + 1) i)} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hstep⟩ := Lin.LRealizes.basis_step.{u, v}
    obtain ⟨C₂, K₂, hhyp⟩ := LRealizes.flat_hyp.{u, v}
    obtain ⟨C₃, K₃, htt⟩ := LRealizes.flat_tt.{u, v}
    exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j hj H hH i => by
      have hW := F.one_le_flatBudget
      have hl := F.length_enum_le_flatBudget
      have hV := F.size_vecExpr_le_flatBudget
      have hT := F.size_tabExpr_le_flatBudget
      have hle : F.flatBudget ≤ 4 * F.flatBudget + 3 +
          (C₂ * F.flatBudget ^ K₂ + C₃ * F.flatBudget ^ K₃) := by omega
      have h := hstep H 6 (enum ι) (B j).den (B (j + 1)).den (B j).proj (B (j + 1)).proj
        (F.vecExpr j) (F.vecExpr (j + 1)) (fun i => F.tabExpr i ⟨j, hj⟩)
        (4 * F.flatBudget + 3 + (C₂ * F.flatBudget ^ K₂ + C₃ * F.flatBudget ^ K₃)) _ _ _
        (by omega) le_rfl (hl.trans hle) ((B j).size_den_le_flatBudget.trans hle)
        ((B (j + 1)).size_den_le_flatBudget.trans hle)
        (fun i i' => ((B j).size_proj_le_flatBudget i i').trans hle)
        (fun i i' => ((B (j + 1)).size_proj_le_flatBudget i i').trans hle)
        (fun i => (hV j i).trans hle) (fun i => (hV (j + 1) i).trans hle)
        (fun i => (hT i ⟨j, hj⟩).trans hle) (F.opDepth_vecExpr_le j)
        (F.opDepth_vecExpr_le (j + 1)) (fun i => le_rfl) (B j).den_ne_zero
        (fun i => (LRealizes.flat_rec F hj i H (by norm_num)).mono_cost (by
          have := hV j i
          have := hT i ⟨j, hj⟩
          omega))
        (fun i => (hhyp F B j H i (hH i)).mono_cost (by omega))
        (fun i i' => (htt F B j hj H i i').mono_cost (by omega))
        i
      refine h.mono_cost ?_
      clear hle h
      cert_bd⟩⟩

/-- The generator of `flat_step`. -/
noncomputable def flatStep.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L) (i : ι) :
    List (FStep X) :=
  flatStep.pack.1 F B j hj i

end P

@[blueprint "uni:flat-step"
  (statement := /-- \emph{The step of the flattened prefix identities, with the lists
    named}: the generator (the abstract step on the generators of the recurrence, of the
    lines of level $j$ and of the local truth tables) realizes the conclusion of
    \texttt{BlockProduct.flat\_step}, with absolute constants $C,K$. -/)]
theorem LRealizes.flat_step : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (hj : j < L)
    (H : Set (Judgement X)), (∀ i, flatJ F B j i ∈ H) →
    ∀ i, LRealizes (P.flatStep.gen F B j hj i) H 6 (C * F.flatBudget ^ K) (flatJ F B (j + 1) i) :=
  P.flatStep.pack.2

example : type_of% @BlockProduct.flat_step.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.flat_step.{u, v}
  exact ⟨C, K, fun F B j hj H hH i => (h F B j hj H hH i).derives⟩

namespace P

/-- The lists of the levels of `flat_levels`: the flattened identities of the level `j`, in
the enumeration of the terms, paired with their generators (`flat_base` at the level `0`,
`flat_step` at a level `j + 1` with `j < L`; the list `[]` otherwise, never read). -/
noncomputable def flatZs {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) :
    ℕ → List (Judgement X × List (FStep X))
  | 0 => (enum ι).map fun i => (flatJ F B 0 i, flatBase.gen F B i)
  | j + 1 => (enum ι).map fun i =>
    (flatJ F B (j + 1) i, if hj : j < L then flatStep.gen F B j hj i else [])

theorem flatZs_fst {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) :
    (flatZs F B j).map Prod.fst = (enum ι).map (flatJ F B j) := by
  cases j <;> simp [flatZs, Function.comp_def]

/-- `BlockProduct.flat_levels`. -/
noncomputable def flatLevels.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X]
      [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι]
      [DecidableEq ι] (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → ℕ →
      Judgement X → List (FStep X) → List (FStep X) //
    ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
      {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ), j ≤ L →
      ∀ (G : Judgement X) (s : ℕ) (π : List (FStep X)),
      LRealizes π (∅ ∪ {J' | J' ∈ (enum ι).map (flatJ F B j)}) 6 s G →
      LRealizes (σ F B j G π) ∅ 6 (C * F.flatBudget ^ K + s) G} :=
  ⟨_, by
    obtain ⟨C₀, K₀, hbase⟩ := LRealizes.flat_base.{u, v}
    obtain ⟨C₁, K₁, hstep⟩ := LRealizes.flat_step.{u, v}
    exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j hj G s π hG => by
      have hW := F.one_le_flatBudget
      have hl := F.length_enum_le_flatBudget
      have hjW : j ≤ F.flatBudget := hj.trans F.blocks_le_flatBudget
      have h := Lin.LRealizes.chain_levels (H := (∅ : Set (Judgement X))) (c := 6)
        (flatZs F B) (C₀ * F.flatBudget ^ K₀) (C₁ * F.flatBudget ^ K₁)
        L (enum ι).length (fun j _ => by cases j <;> simp [flatZs])
        (fun z hz => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
          exact hbase F B ∅ i)
        (fun j hj z hz => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
          simp only [hj, dite_true]
          exact hstep F B j hj _
            (fun i => Or.inr (by
              rw [flatZs_fst]
              exact List.mem_map.2 ⟨i, mem_enum i, rfl⟩)) i)
        j hj G s π (by rw [flatZs_fst]; exact hG)
      refine h.mono_cost (Nat.add_le_add_right ?_ s)
      cert_bd⟩⟩

/-- The generator of `flat_levels`: the generator of `chain_levels` on the lists of the
levels. -/
noncomputable def flatLevels.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (G : Judgement X)
    (π : List (FStep X)) : List (FStep X) :=
  flatLevels.pack.1 F B j G π

end P

@[blueprint "uni:flat-levels"
  (statement := /-- \textbf{The flattened prefix identities of all levels, with the lists
    named}: if $\pi$ realizes a judgement $G$ from the flattened identities of level
    $j\le L$, the generator (the lists of the levels $0,\dots,j$, then $\pi$) realizes $G$
    without hypotheses, at the cost of \texttt{BlockProduct.flat\_levels}. -/)]
theorem LRealizes.flat_levels : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ), j ≤ L →
    ∀ (G : Judgement X) (s : ℕ) (π : List (FStep X)),
    LRealizes π (∅ ∪ {J' | J' ∈ (enum ι).map (flatJ F B j)}) 6 s G →
    LRealizes (P.flatLevels.gen F B j G π) ∅ 6 (C * F.flatBudget ^ K + s) G :=
  P.flatLevels.pack.2

example : type_of% @BlockProduct.flat_levels.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.flat_levels.{u, v}
  exact ⟨C, K, fun F B j hj G s hG => by
    obtain ⟨π, hπ⟩ := hG.exists_lrealizes
    exact (h F B j hj G s π hπ).derives⟩

namespace P

/-- `BlockProduct.flat_line`. -/
noncomputable def flatLine.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
      {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → ℕ → ι → List (FStep X) //
    ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
      {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ), j ≤ L → ∀ i : ι,
      LRealizes (σ F B j i) (∅ : Set (Judgement X)) 6 (C * F.flatBudget ^ K)
        (flatJ F B j i)} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hlev⟩ := LRealizes.flat_levels.{u, v}
    obtain ⟨C₂, K₂, hhyp⟩ := LRealizes.flat_hyp.{u, v}
    exact ⟨_, _, fun {X} _ _ _ {L} {blk} {ι} _ _ _ F B j hj i => by
      have hW := F.one_le_flatBudget
      refine (hlev F B j hj _ _ _ (hhyp F B j _ i
        (Or.inr (List.mem_map.2 ⟨i, mem_enum i, rfl⟩)))).mono_cost ?_
      cert_bd⟩⟩

/-- The generator of `flat_line`. -/
noncomputable def flatLine.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι) :
    List (FStep X) :=
  flatLine.pack.1 F B j i

end P

@[blueprint "uni:flat-line"
  (statement := /-- \emph{A flattened prefix identity without hypotheses, with the list
    named}: the generator realizes the conclusion of \texttt{BlockProduct.flat\_line}, with
    absolute constants $C,K$. -/)]
theorem LRealizes.flat_line : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ), j ≤ L → ∀ i : ι,
    LRealizes (P.flatLine.gen F B j i) (∅ : Set (Judgement X)) 6 (C * F.flatBudget ^ K)
      (flatJ F B j i) :=
  P.flatLine.pack.2

example : type_of% @BlockProduct.flat_line.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.flat_line.{u, v}
  exact ⟨C, K, fun F B j hj i => (h F B j hj i).derives⟩

namespace P

/-- `BlockProduct.stated_of_flat`. -/
noncomputable def statedOfFlat.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X]
      [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι]
      [DecidableEq ι] (F : BlockProduct blk ι), ((j : ℕ) → F.PrefixBasis j) → ℕ → ι →
      List (FStep X) //
    ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ}
      {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
      (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (H : Set (Judgement X))
      (i : ι), flatJ F B j i ∈ H →
      LRealizes (σ F B j i) H 6 (C * F.flatBudget ^ K)
        ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
          (.sum ((List.finRange (B j).rank).map fun h =>
            .mul (.const ((B j).mat i h)) (F.coordExpr (B j) h)))])} :=
  ⟨_, by
    obtain ⟨C₁, K₁, hhyp⟩ := LRealizes.flat_hyp.{u, v}
    obtain ⟨C₂, K₂, hcomp⟩ := Lin.LRealizes.lincomb_comp.{u, 0, v}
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
      refine (LRealizes.eq_trans e1 (LRealizes.eq_symm e2)).mono_cost ?_
      clear e1 e2
      have hl := F.length_enum_le_flatBudget
      have hr := (B j).rank_le_flatBudget
      have hΔ := (B j).size_den_le_flatBudget
      have hP := (B j).size_proj_le_flatBudget
      have hM := (B j).size_mat_le_flatBudget
      have hI := (B j).size_inv_le_flatBudget
      have hV := F.size_vecExpr_le_flatBudget j
      cert_bd⟩⟩

/-- The generator of `stated_of_flat`. -/
noncomputable def statedOfFlat.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι) :
    List (FStep X) :=
  statedOfFlat.pack.1 F B j i

end P

@[blueprint "uni:flat-stated-of-flat"
  (statement := /-- \emph{From the flattened identity to the statement of
    \texttt{lem:basis}, with the list named}: the generator (the line from the hypotheses,
    and the composition of two constant linear combinations backwards) realizes the
    conclusion of \texttt{BlockProduct.stated\_of\_flat}, with absolute constants $C,K$. -/)]
theorem LRealizes.stated_of_flat : ∃ C K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X]
    [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ)
    (H : Set (Judgement X)) (i : ι), flatJ F B j i ∈ H →
    LRealizes (P.statedOfFlat.gen F B j i) H 6 (C * F.flatBudget ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
        (.sum ((List.finRange (B j).rank).map fun h =>
          .mul (.const ((B j).mat i h)) (F.coordExpr (B j) h)))]) :=
  P.statedOfFlat.pack.2

example : type_of% @BlockProduct.stated_of_flat.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.stated_of_flat.{u, v}
  exact ⟨C, K, fun F B j H i hH => (h F B j H i hH).derives⟩

end BlockProduct

end TC0SubExp
