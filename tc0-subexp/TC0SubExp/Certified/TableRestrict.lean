import TC0SubExp.Certified.Defs
import TC0SubExp.Cert.Literals
import TC0SubExp.Certified.RepAlgebra

/-!
# The certified layer: restrictions of explicit tables (`lem:tablerestrict`)

Statements about the certified calculus `TC0SubExp.Cert` (definitions:
`TC0SubExp.Certified.Defs`).

* `restrict_eq_cert`: congruence under literals, `lits(ρ) ⟹ e = e^ρ`, for every expression.
* `tablerestrict_cert` (**`lem:tablerestrict`**): `lits(ρ) ⟹ [[F]] = [[F^ρ]]` for a
  block-product representation and its restricted representation.
* `tablerestrict_syn_cert`: `⟹ [[F]]^ρ = [[F^ρ]]`, the restricted representation is the
  syntactic substitution of the constants.

All three statements are proved. `restrict_eq_cert` is the derived rule
`Cert.Derives.restrict_eq` of `TC0SubExp.Cert.Literals` (cost `40 |e| (|e| + p + 1)`,
operation depth that of `e`). `tablerestrict_syn_cert` is `BlockProduct.toExpr_restrict` of
`TC0SubExp.Certified.RepAlgebra` (one truth-table axiom per table, congruence; operation
depth `3`, cost `40 |[[F]]|³`, `K = 12`), and `tablerestrict_cert` is
`BlockProduct.toExpr_restrict_lits` (the two together; operation depth `3`, cost
`200 (|[[F]]| + p)³`, `K = 14`). The validity of the judgements is also proved
semantically in `TC0SubExp.Certified.Valid`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert Kernel Atlas Lift

universe u v

/-- **Congruence under literals** (generic form of `lem:tablerestrict`): under the literals
of a partial assignment an expression equals its restriction. -/
@[blueprint "aux:certified-restrict-eq"
  (statement := /-- \textbf{Congruence under literals.} There is an absolute constant $K$
    such that for every expression $e$ of operation depth $\le c$, every partial assignment
    $\rho$ and every list $\Gamma$ of $p$ literals that contains the literal $v=\rho(v)$ for
    every variable fixed by $\rho$:
    $$\mathsf{Cert}\bigl[c,\ K\,(|e|\,(p+1))^K\bigr]\vdash\ \Gamma\Rightarrow e=e^\rho .$$
    (Paper: ``formula congruence under its defining literals gives the unrestricted bit
    formula in that case''; Lemma \texttt{lem:tablerestrict} for an arbitrary expression. The
    leaf case is one truth table per table term.) -/)]
theorem restrict_eq_cert : ∃ K : ℕ, ∀ (X : Type u) (e : Expr X) (ρ : X → Option Bool)
    (ps : List (X × Bool)) (c : ℕ), (∀ v b, ρ v = some b → (v, b) ∈ ps) → e.opDepth ≤ c →
    Derives (∅ : Set (Judgement X)) c (K * (e.size * (ps.length + 1)) ^ K)
      ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq e (e.restrict ρ)]) := by
  /- `Cert.Derives.restrict_eq` (structural induction on `e`: one truth-table axiom per table
  term, congruence rules at the nodes; all lines have the operation depth of a subexpression
  of `e`), whose cost is `40 |e| (|e| + p + 1) ≤ 80 (|e| (p + 1))²`. -/
  refine ⟨80, fun X e ρ ps c hρ hc => ?_⟩
  have hlits := Literals.isLits_map_pair ps
  have h := Derives.restrict_eq (H := (∅ : Set (Judgement X))) (c := c)
    (Γ := ps.map fun p => Atom.lit p.1 p.2) e ρ
    (fun v _ b hb => List.mem_map.2 ⟨(v, b), hρ v b hb, rfl⟩) (hlits.depthList_le c) hc
  refine h.mono_cost ?_
  rw [hlits.sizeList, List.length_map]
  have hn := Expr.size_pos e
  have h1 : e.size + ps.length + 1 ≤ 2 * (e.size * (ps.length + 1)) := by nlinarith
  have h2 : e.size ≤ e.size * (ps.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  calc 40 * e.size * (e.size + ps.length + 1)
      ≤ 40 * (e.size * (ps.length + 1)) * (2 * (e.size * (ps.length + 1))) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h1
    _ = 80 * (e.size * (ps.length + 1)) ^ 2 := by ring
    _ ≤ 80 * (e.size * (ps.length + 1)) ^ 80 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos hn (Nat.succ_pos _))
          (by norm_num))

/-- **`lem:tablerestrict`, under the literals**: a block-product representation equals its
restricted representation under the literals of the partial assignment. -/
@[blueprint "lem:tablerestrict"
  (statement := /-- \textbf{Certified restrictions of explicit tables} (Lemma
    \texttt{lem:tablerestrict}). There is an absolute constant $K$ such that for every
    block-product representation $F$, every partial assignment $\rho$ and every list
    $\Gamma$ of $p$ literals that contains the literal $v=\rho(v)$ for every variable fixed
    by $\rho$:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,((\mathrm{size}(F)+2)(p+1))^K\bigr]\vdash\
      \Gamma\Rightarrow[\![F]\!]=[\![F^\rho]\!],$$
    where $F^\rho$ is the restricted representation (every local factor re-tabulated on its
    own block, the layout kept). (Paper: ``the resulting expression $f^\rho$ agrees with the
    syntactic substitution $f[\rho]$ \dots\ with a fixed-depth threshold proof of size
    polynomial in the original representation size''.) -/)]
theorem tablerestrict_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X] (L : ℕ)
    (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool)
    (ps : List (X × Bool)), (∀ v b, ρ v = some b → (v, b) ∈ ps) →
    Derives (∅ : Set (Judgement X)) certDepth (K * ((F.size + 2) * (ps.length + 1)) ^ K)
      ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq F.toExpr (F.restrict ρ).toExpr]) := by
  /- `BlockProduct.toExpr_restrict_lits`: congruence under literals for the expression
  `[[F]]` (`Cert.Derives.restrict_eq`, operation depth `od([[F]]) ≤ 3`) gives
  `lits ⟹ [[F]] = [[F]]^ρ`, the syntactic form `BlockProduct.toExpr_restrict` gives
  `lits ⟹ [[F]]^ρ = [[F^ρ]]`, then transitivity; cost `200 (|[[F]]| + p)³`, and
  `|[[F]]| ≤ 4 size(F) + 1` (`BlockProduct.size_toExpr_le`), so
  `|[[F]]| + p ≤ 4 (size(F) + 2)(p + 1)`. -/
  refine ⟨14, fun X _ _ _ L blk ι _ _ F ρ ps hρ => ?_⟩
  have hlits := Literals.isLits_map_pair ps
  have h := F.toExpr_restrict_lits (H := (∅ : Set (Judgement X))) (c := certDepth)
    (Γ := ps.map fun p => Atom.lit p.1 p.2) ρ
    (fun v b hb => List.mem_map.2 ⟨(v, b), hρ v b hb, rfl⟩) (hlits.depthList_le _)
    (by unfold certDepth; norm_num)
  refine h.mono_cost ?_
  rw [hlits.sizeList, List.length_map]
  have hs := F.size_toExpr_le
  have h1 : F.toExpr.size + ps.length ≤ 4 * ((F.size + 2) * (ps.length + 1)) := by
    nlinarith [Nat.zero_le (F.size * ps.length)]
  have h2 : 2 ≤ (F.size + 2) * (ps.length + 1) :=
    Nat.mul_le_mul (show 2 ≤ F.size + 2 by omega) (show 1 ≤ ps.length + 1 by omega)
  calc 200 * (F.toExpr.size + ps.length) ^ 3
      ≤ 200 * (4 * ((F.size + 2) * (ps.length + 1))) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3)
    _ = 12800 * ((F.size + 2) * (ps.length + 1)) ^ 3 := by ring
    _ ≤ 14 * 2 ^ 11 * ((F.size + 2) * (ps.length + 1)) ^ 3 :=
        Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 14 * ((F.size + 2) * (ps.length + 1)) ^ 11 * ((F.size + 2) * (ps.length + 1)) ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 11))
    _ = 14 * ((F.size + 2) * (ps.length + 1)) ^ 14 := by ring

/-- **`lem:tablerestrict`, syntactic form**: the restriction of the expression of a
representation is the expression of the restricted representation. -/
@[blueprint "aux:certified-tablerestrict-syn"
  (statement := /-- \textbf{Restricted representations are substituted formulas.} There is an
    absolute constant $K$ such that for every block-product representation $F$ and every
    partial assignment $\rho$:
    $$\mathsf{Cert}\bigl[c_\ast,\ K\,(\mathrm{size}(F)+2)^K\bigr]\vdash\
      \Rightarrow[\![F]\!]^\rho=[\![F^\rho]\!].$$
    The left side is the substitution of the constants of $\rho$ into the expression of $F$,
    the right side the expression of the re-tabulated representation: ``the compared functions
    really are the syntactic restrictions of the chosen bit formulas, not unrelated formulas
    for the same values''. The two expressions differ only in the tables, which have the same
    entries. -/)]
theorem tablerestrict_syn_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X]
    (L : ℕ)
    (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool),
    Derives (∅ : Set (Judgement X)) certDepth (K * (F.size + 2) ^ K)
      ([] ⟹ᶜ [.eq (F.toExpr.restrict ρ) (F.restrict ρ).toExpr]) := by
  /- `BlockProduct.toExpr_restrict`: both sides are
  `sum (terms.map fun i => mul (const u_i) (prod (blocks.map tab)))` with the same constants;
  the tables `(tabExpr i j).restrict ρ` and `(F.restrict ρ).tabExpr i j` have the same value
  under every assignment, so one truth-table axiom on `Layout.blockVars blk j` per table
  (`Cert.Example.prod_congr_tt`; cost at most the square of the size of the term), then
  congruence for the constant factor and for the sum. (The two table functions agree on
  lists of the right length only, so the expressions are not syntactically equal.) Operation
  depth `3`; cost `40 |[[F]]|³` and `|[[F]]| ≤ 4 size(F) + 1`. -/
  refine ⟨12, fun X _ _ _ L blk ι _ _ F ρ => ?_⟩
  have h := F.toExpr_restrict (H := (∅ : Set (Judgement X))) (c := certDepth) (Γ := []) ρ
    (Example.depthList_nil_le _) (by unfold certDepth; norm_num)
  refine h.mono_cost ?_
  have hs := F.size_toExpr_le
  rw [Atom.sizeList_nil, Nat.add_zero]
  calc 40 * F.toExpr.size ^ 3 ≤ 40 * (4 * (F.size + 2)) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    _ = 2560 * (F.size + 2) ^ 3 := by ring
    _ ≤ 12 * 2 ^ 9 * (F.size + 2) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 12 * (F.size + 2) ^ 9 * (F.size + 2) ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 9))
    _ = 12 * (F.size + 2) ^ 12 := by ring

end Certified

end TC0SubExp
