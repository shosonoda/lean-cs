import TC0SubExp.Certified.Defs
import TC0SubExp.Certified.CommonFlat

/-!
# The certified layer: prefix bases and the common-layout certificate

Statements about the certified calculus `TC0SubExp.Cert` (definitions:
`TC0SubExp.Certified.Defs`).

* `basis_cert` (**`lem:basis`**): the scaled prefix identities
  `⟹ Δ_j · V_{j,i} = ∑_h (B_j)_{ih} · C_{j,h}`.
* `common_cert` (**`thm:common`**): `⟹ [[F]] = 0` for an identically vanishing representation.

Both statements are proved; the validity of their judgements is also proved directly in
`TC0SubExp.Certified.Valid`.

## The derivation

The derivations work with the *flattened* identities
`Δ_j · V_{j,i} = ∑_{i'} (P_j)_{ii'} · V_{j,i'}`, `P_j = B_j M_j`
(`BlockProduct.flatJ`, module `TC0SubExp.Certified.CommonFlat`), which do not contain the
coordinate expressions `C_{j,h}`:

* level `0` is a closed identity; the step `j → j + 1` uses the recurrence axiom
  `V_{j+1,i} = V_{j,i} · T_{ij}`, the lines of level `j`, one truth table per pair of terms on
  the variables of the block `j` for the local identity
  `Δ_{j+1} D_j(a) P_j = P_{j+1} D_j(a) P_j`, the rules for linear combinations of
  `TC0SubExp.Certified.CommonLin`, and one cancellation of `Δ_j ≠ 0`
  (`BlockProduct.flat_levels`: the lines of a level are shared, the cost is additive in `j`);
* `basis_cert`: the line `(j, i)` and the composition of the two constant linear combinations
  `∑_h (B_j)_{ih} · ∑_{i'} (M_j)_{hi'} · V_{j,i'} = ∑_{i'} (P_j)_{ii'} · V_{j,i'}`
  (`BlockProduct.stated_of_flat`);
* `common_cert`: the lines of level `L`, `uᵀ P_L = 0` (closed evaluations) and one
  cancellation of `Δ_L ≠ 0` (`Certified.Lin.common_zero`).

**Operation depth `6`** (the statements are stated with `certDepth = 16`): the deepest lines
are `∑_{i'} (∑_{i''} (P'_{ii''} · T_{i''}) · P_{i''i'}) · V_{i'}` (depth `5`) and the lines of
the derived rules for sums over them (depth `6`). **Cost** `C · bud(F)^K` with
`bud(F) ≤ C' · (size F + 2)^{K'}` (`BlockProduct.flatBudget`); the constants are absolute and
not made explicit.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u v

/-- **`lem:basis`, certified**: the scaled prefix identities `Δ_j v_j = B_j M_j v_j`,
entrywise. -/
@[blueprint "lem:basis"
  (statement := /-- \textbf{Fraction-free prefix bases, certified} (Lemma \texttt{lem:basis}).
    There is an absolute constant $K$ such that for every block-product representation $F$
    with $L$ blocks, every family $(B_j)_j$ of prefix bases, every $j\le L$ and every term
    $i$:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,(\mathrm{size}(F)+2)^K\bigr]\vdash\ \Rightarrow
      \underline{\Delta_j}\cdot V_{j,i}
      =\sum\bigl(\underline{(B_j)_{i,h}}\cdot C_{j,h}\bigr)_{h<r_j},
      \qquad C_{j,h}=\sum\bigl(\underline{(M_j)_{h,i'}}\cdot V_{j,i'}\bigr)_{i'\in I},$$
    where $V_{j,i}$ is the flat product of the tables of the term $i$ over the blocks $<j$.
    This is the entry $i$ of $\Delta_jv_j=B_jM_jv_j$. (Paper: ``the identities
    $\Delta_jv_j=B_jM_jv_j$ have polynomial-size, fixed-depth integer-arithmetic derivations
    from local truth-table equalities''. The bit lengths of $\Delta_j$, $M_j$ are polynomial
    in the size for \emph{every} prefix basis, by the Leibniz bound.) -/)]
theorem basis_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X] (L : ℕ)
    (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι)
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι), j ≤ L →
    Derives (∅ : Set (Judgement X)) certDepth (K * (F.size + 2) ^ K)
      ([] ⟹ᶜ [.eq (.mul (.const (B j).den) (F.vecExpr j i))
        (.sum ((List.finRange (B j).rank).map fun h =>
          .mul (.const ((B j).mat i h)) (F.coordExpr (B j) h)))]) := by
  obtain ⟨C₁, K₁, hlev⟩ := BlockProduct.flat_levels.{u, v}
  obtain ⟨C₂, K₂, hst⟩ := BlockProduct.stated_of_flat.{u, v}
  obtain ⟨C₃, K₃, hbud⟩ := BlockProduct.flatBudget_le.{u, v}
  /-- Step 0 (the constant): the total cost $C_1b^{K_1}+C_2b^{K_2}$, for a budget
  $b\le C_3R^{K_3}$, is at most $C\,R^K$ for constants $C,K$; take $\max(C,K)$. -/
  obtain ⟨C, K, hCK⟩ : ∃ C K : ℕ, ∀ R b : ℕ, 1 ≤ R → b ≤ C₃ * R ^ K₃ →
      C₁ * b ^ K₁ + C₂ * b ^ K₂ ≤ C * R ^ K := ⟨_, _, fun R b hR hb => by cert_bd⟩
  refine ⟨max C K, fun X _ _ _ L blk ι _ _ _ F B j i hj => ?_⟩
  /-- Step 1 (the flattened identities): work with the lines
  $\underline{\Delta_j}\cdot V_{j,i}=\sum_{i'}\underline{(P_j)_{ii'}}\cdot V_{j,i'}$,
  $P_j=B_jM_j$, as hypotheses. From the line $(j,i)$, the statement follows by the
  composition of the two constant linear combinations,
  $\sum_h\underline{(B_j)_{ih}}\cdot\sum_{i'}\underline{(M_j)_{hi'}}\cdot V_{j,i'}
  =\sum_{i'}\underline{(P_j)_{ii'}}\cdot V_{j,i'}$ (interchange of the two sums and closed
  evaluations of $\sum_h\underline{(B_j)_{ih}}\cdot\underline{(M_j)_{hi'}}$). -/
  have hline := hst F B j (∅ ∪ {J' | J' ∈ (enum ι).map (BlockProduct.flatJ F B j)}) i
    (Or.inr (List.mem_map.2 ⟨i, mem_enum i, rfl⟩))
  /-- Step 2 (induction on $j$ with sharing): the lines of level $0$ are closed identities
  (empty products). For $j<L$, the lines of level $j+1$ follow from those of level $j$:
  $V_{j+1,i}=V_{j,i}\cdot T_{ij}$ (recurrence axiom), the local truth tables
  $(\underline{\Delta_{j+1}}\cdot T_{ij})\cdot\underline{(P_j)_{ii'}}
  =\sum_{i''}(\underline{(P_{j+1})_{ii''}}\cdot T_{i''j})\cdot\underline{(P_j)_{i''i'}}$ on the
  variables of the block $j$ (the constant identity
  $\Delta_{j+1}D_j(a)B_j=B_{j+1}M_{j+1}D_j(a)B_j$ for every $a$), the rules for linear
  combinations, and one cancellation of $\Delta_j\ne0$. The lines of a level are derived once
  (chain rule), so the costs of the levels add up; the prefix products are flat, so the
  operation depth is $6$ for every $j$. -/
  have hall := hlev F B j hj _ _ hline
  /-- Step 3 (cost): the budget $\mathrm{bud}(F)$ is polynomial in $\mathrm{size}(F)$ (there
  is a term $i$), and $6\le c_\ast$. -/
  have hR : 1 ≤ F.size + 2 := by omega
  exact hall.mono (by decide)
    ((hCK _ _ hR (hbud F (Fintype.card_pos_iff.2 ⟨i⟩))).trans (Bd.final C K hR))

/-- **`thm:common`, certified**: an identically vanishing block-product representation is
certifiably zero. -/
@[blueprint "thm:common"
  (statement := /-- \textbf{Common-layout identity certificate} (Theorem \texttt{thm:common}).
    There is an absolute constant $K$ such that for every block-product representation $F$
    with $f\equiv0$:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,(\mathrm{size}(F)+2)^K\bigr]\vdash\
      \Rightarrow[\![F]\!]=\underline0 .$$
    (Paper: ``if $f=0$ everywhere, a fixed-depth threshold-Frege proof of this identity is
    constructible with polynomial overhead''. Equality of two representations in the same
    layout is the case of equal layouts of \texttt{thm:two}.) -/)]
theorem common_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X] (L : ℕ)
    (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι),
    (∀ x, F.eval x = 0) →
    Derives (∅ : Set (Judgement X)) certDepth (K * (F.size + 2) ^ K)
      ([] ⟹ᶜ [.eq F.toExpr (.const 0)]) := by
  obtain ⟨C₁, K₁, hlev⟩ := BlockProduct.flat_levels.{u, v}
  obtain ⟨C₂, K₂, hhyp⟩ := BlockProduct.flat_hyp.{u, v}
  obtain ⟨C₃, K₃, hzero⟩ := Lin.common_zero.{u, v}
  obtain ⟨C₄, K₄, hbud⟩ := BlockProduct.flatBudget_le.{u, v}
  /-- Step 0 (the constant): the total cost
  $C_1b^{K_1}+C_3(b+C_2b^{K_2})^{K_3}$, for a budget $b\le C_4R^{K_4}$, is at most $C\,R^K$;
  take $\max(C,K,12)$ ($12$ for a representation without terms). -/
  obtain ⟨C, K, hCK⟩ : ∃ C K : ℕ, ∀ R b : ℕ, 1 ≤ R → b ≤ C₄ * R ^ K₄ →
      C₁ * b ^ K₁ + C₃ * (b + C₂ * b ^ K₂) ^ K₃ ≤ C * R ^ K :=
    ⟨_, _, fun R b hR hb => by cert_bd⟩
  refine ⟨max (max C K) 12, fun X _ _ _ L blk ι _ _ F h0 => ?_⟩
  have hR : 1 ≤ F.size + 2 := by omega
  have hpow : 1 ≤ (F.size + 2) ^ max (max C K) 12 := Nat.one_le_pow _ _ hR
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · /-- Step 1 (no terms): $[\![F]\!]$ is the empty sum, and $\sum()=\underline0$ is a closed
    evaluation. -/
    have he : enum ι = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_enum, Fintype.card_eq_zero])
    have e : F.toExpr = .sum [] := by
      unfold BlockProduct.toExpr
      rw [he]
      rfl
    rw [e]
    refine (Derives.sum_nil (Example.depthList_nil_le _) (by decide)).mono_cost ?_
    calc Atom.sizeList ([] : List (Atom X)) + 12 = 12 * 1 := by simp
      _ ≤ max (max C K) 12 * (F.size + 2) ^ max (max C K) 12 :=
        Nat.mul_le_mul (le_max_right _ _) hpow
  · /-- Step 2 (prefix bases): choose a prefix basis of every length; the expression of the
    term $i$ is $\underline{u_i}\cdot V_{L,i}$, with $V_{L,i}$ the product of all the tables
    of the term. -/
    have B : (j : ℕ) → F.PrefixBasis j :=
      fun j => Classical.choice (BlockProduct.exists_prefixBasis F j)
    have e : F.toExpr
        = .sum ((enum ι).map fun i => .mul (.const (F.coeff i)) (F.vecExpr L i)) := by
      unfold BlockProduct.toExpr
      congr 1
      exact List.map_congr_left fun i _ => F.termExpr_eq i
    rw [e]
    /-- Step 3 (the zero test): from the lines
    $\underline{\Delta_L}\cdot V_{L,i}=\sum_{i'}\underline{(P_L)_{ii'}}\cdot V_{L,i'}$ of
    level $L$ (hypotheses), $\underline{\Delta_L}\cdot\sum_i\underline{u_i}\cdot V_{L,i}
    =\sum_i\underline{u_i}\cdot\sum_{i'}\underline{(P_L)_{ii'}}\cdot V_{L,i'}
    =\sum_{i'}\underline{(u^TP_L)_{i'}}\cdot V_{L,i'}=\underline0$, because
    $u^TP_L=(u^TB_L)M_L=0$ (the zero test $f\equiv0\Leftrightarrow u^TB_L=0$; closed
    evaluations), and one cancellation of $\Delta_L\ne0$. -/
    have hb1 : F.flatBudget ≤ F.flatBudget + C₂ * F.flatBudget ^ K₂ := Nat.le_add_right _ _
    have hz := hzero (∅ ∪ {J' | J' ∈ (enum ι).map (BlockProduct.flatJ F B L)}) 6 (enum ι)
      (B L).den F.coeff (B L).proj (F.vecExpr L) (F.flatBudget + C₂ * F.flatBudget ^ K₂)
      (F.one_le_flatBudget.trans hb1) le_rfl (F.length_enum_le_flatBudget.trans hb1)
      ((B L).size_den_le_flatBudget.trans hb1)
      (fun i => (F.size_coeff_le_flatBudget i).trans hb1)
      (fun i i' => ((B L).size_proj_le_flatBudget i i').trans hb1)
      (fun i => (F.size_vecExpr_le_flatBudget L i).trans hb1) (F.opDepth_vecExpr_le L)
      (B L).den_ne_zero ((B L).coeff_proj_eq_zero h0)
      (fun i => (hhyp F B L _ i (Or.inr (List.mem_map.2 ⟨i, mem_enum i, rfl⟩))).mono_cost
        (Nat.le_add_left _ _))
    /-- Step 4 (the lines of level $L$): the flattened prefix identities of all levels
    $j\le L$, by the induction with sharing of \texttt{lem:basis} (operation depth $6$). -/
    have hall := hlev F B L le_rfl _ _ hz
    /-- Step 5 (cost): the budget is polynomial in $\mathrm{size}(F)$, and
    $6\le c_\ast$. -/
    refine hall.mono (by decide) ?_
    calc C₁ * F.flatBudget ^ K₁ + C₃ * (F.flatBudget + C₂ * F.flatBudget ^ K₂) ^ K₃
        ≤ C * (F.size + 2) ^ K := hCK _ _ hR (hbud F (Fintype.card_pos_iff.2 ⟨i₀⟩))
      _ ≤ max C K * (F.size + 2) ^ max C K := Bd.final C K hR
      _ ≤ max (max C K) 12 * (F.size + 2) ^ max (max C K) 12 :=
        Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hR (le_max_left _ _))

end Certified

end TC0SubExp
