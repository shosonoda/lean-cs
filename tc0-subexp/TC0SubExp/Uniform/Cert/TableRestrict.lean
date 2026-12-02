import TC0SubExp.Uniform.Cert.RepAlgebraA
import TC0SubExp.Certified.TableRestrict

/-!
# Restrictions of explicit tables, with the lists named (stage U5, parts M4)

The three producing statements of `Certified/TableRestrict.lean` as packs `P.X.pack` whose
witness is the generator `P.X.gen`, the realized statements `LRealizes.X`, and the library
statements recovered (`example : type_of% @Certified.X`).

* `restrict_eq_cert`: the generator of `Cert.Derives.restrict_eq` (`L.restrictEq.gen`) at the
  context of the literals of the list of pairs.
* `tablerestrict_cert` (`lem:tablerestrict`): the generator of `toExpr_restrict_lits`
  (`BlockProduct.P.toExprRestrictLits.gen`) at the same context.
* `tablerestrict_syn_cert`: the generator of `toExpr_restrict`
  (`BlockProduct.P.toExprRestrict.gen`) at the empty context.

The packs are the library's proofs with the callees replaced by their realized forms; the
generators do not depend on the depth bound `c` of `restrict_eq_cert` (it only enters the
hypotheses). The twin of `restrict_eq_cert` takes `[DecidableEq X]` (the realized congruence
under literals decides equality of variables); the library's statement is recovered with
`classical`. Certificates: `Uniform/Cert/TableRestrictCert.lean`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift BlockProduct

universe u v

namespace P

/-- `Certified.restrict_eq_cert`. -/
def restrictEqCert.pack : {σ : ∀ {X : Type u} [DecidableEq X] (_e : Expr X) (_ρ : X → Option Bool)
      (_ps : List (X × Bool)), List (FStep X) //
    ∃ K : ℕ, ∀ (X : Type u) [DecidableEq X] (e : Expr X) (ρ : X → Option Bool)
      (ps : List (X × Bool)) (c : ℕ), (∀ v b, ρ v = some b → (v, b) ∈ ps) → e.opDepth ≤ c →
      LRealizes (σ e ρ ps) (∅ : Set (Judgement X)) c (K * (e.size * (ps.length + 1)) ^ K)
        ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq e (e.restrict ρ)])} :=
  ⟨_, by
    refine ⟨80, fun X _ e ρ ps c hρ hc => ?_⟩
    have hlits := Literals.isLits_map_pair ps
    have h := LRealizes.restrict_eq (H := (∅ : Set (Judgement X))) (c := c)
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
            (by norm_num))⟩

/-- The generator of `restrict_eq_cert`: the congruence under literals at the context of the
literals of `ps`. -/
def restrictEqCert.gen {X : Type u} [DecidableEq X] (e : Expr X) (ρ : X → Option Bool)
    (ps : List (X × Bool)) : List (FStep X) :=
  restrictEqCert.pack.1 e ρ ps

@[blueprint "uni:tr-restrict-eq-cert-gen-eq"
  (statement := /-- The generator of \texttt{restrict\_eq\_cert} is the congruence under
    literals at the literals of the list of pairs. -/)]
theorem restrictEqCert.gen_eq {X : Type u} [DecidableEq X] (e : Expr X) (ρ : X → Option Bool)
    (ps : List (X × Bool)) :
    restrictEqCert.gen e ρ ps = L.restrictEq.gen (ps.map fun p => Atom.lit p.1 p.2) e ρ :=
  rfl

/-- `Certified.tablerestrict_cert`. -/
noncomputable def tablerestrictCert.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X]
      [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι]
      (_F : BlockProduct blk ι) (_ρ : X → Option Bool) (_ps : List (X × Bool)), List (FStep X) //
    ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X] (L : ℕ)
      (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
      (ρ : X → Option Bool) (ps : List (X × Bool)), (∀ v b, ρ v = some b → (v, b) ∈ ps) →
      LRealizes (σ F ρ ps) (∅ : Set (Judgement X)) certDepth
        (K * ((F.size + 2) * (ps.length + 1)) ^ K)
        ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq F.toExpr (F.restrict ρ).toExpr])} :=
  ⟨_, by
    refine ⟨14, fun X _ _ _ L blk ι _ _ F ρ ps hρ => ?_⟩
    have hlits := Literals.isLits_map_pair ps
    have h := LRealizes.toExpr_restrict_lits F (H := (∅ : Set (Judgement X)))
      (c := certDepth) (Γ := ps.map fun p => Atom.lit p.1 p.2) ρ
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
      _ = 14 * ((F.size + 2) * (ps.length + 1)) ^ 14 := by ring⟩

/-- The generator of `tablerestrict_cert`: the rule `toExpr_restrict_lits` at the context of
the literals of `ps`. -/
noncomputable def tablerestrictCert.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool) (ps : List (X × Bool)) : List (FStep X) :=
  tablerestrictCert.pack.1 F ρ ps

@[blueprint "uni:tr-tablerestrict-cert-gen-eq"
  (statement := /-- The generator of \texttt{tablerestrict\_cert} is the rule
    \texttt{toExpr\_restrict\_lits} at the literals of the list of pairs. -/)]
theorem tablerestrictCert.gen_eq {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool) (ps : List (X × Bool)) :
    tablerestrictCert.gen F ρ ps =
      BlockProduct.P.toExprRestrictLits.gen (ps.map fun p => Atom.lit p.1 p.2) F ρ :=
  rfl

/-- `Certified.tablerestrict_syn_cert`. -/
noncomputable def tablerestrictSynCert.pack : {σ : ∀ {X : Type u} [Fintype X] [FinEnum X]
      [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι]
      (_F : BlockProduct blk ι) (_ρ : X → Option Bool), List (FStep X) //
    ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X] [DecidableEq X] (L : ℕ)
      (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
      (ρ : X → Option Bool),
      LRealizes (σ F ρ) (∅ : Set (Judgement X)) certDepth (K * (F.size + 2) ^ K)
        ([] ⟹ᶜ [.eq (F.toExpr.restrict ρ) (F.restrict ρ).toExpr])} :=
  ⟨_, by
    refine ⟨12, fun X _ _ _ L blk ι _ _ F ρ => ?_⟩
    have h := LRealizes.toExpr_restrict F (H := (∅ : Set (Judgement X))) (c := certDepth)
      (Γ := []) ρ (Example.depthList_nil_le _) (by unfold certDepth; norm_num)
    refine h.mono_cost ?_
    have hs := F.size_toExpr_le
    rw [Atom.sizeList_nil, Nat.add_zero]
    calc 40 * F.toExpr.size ^ 3 ≤ 40 * (4 * (F.size + 2)) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
      _ = 2560 * (F.size + 2) ^ 3 := by ring
      _ ≤ 12 * 2 ^ 9 * (F.size + 2) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 12 * (F.size + 2) ^ 9 * (F.size + 2) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 9))
      _ = 12 * (F.size + 2) ^ 12 := by ring⟩

/-- The generator of `tablerestrict_syn_cert`: the rule `toExpr_restrict` at the empty
context. -/
noncomputable def tablerestrictSynCert.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool) : List (FStep X) :=
  tablerestrictSynCert.pack.1 F ρ

@[blueprint "uni:tr-tablerestrict-syn-cert-gen-eq"
  (statement := /-- The generator of \texttt{tablerestrict\_syn\_cert} is the rule
    \texttt{toExpr\_restrict} at the empty context. -/)]
theorem tablerestrictSynCert.gen_eq {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {ι : Type v} [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool) :
    tablerestrictSynCert.gen F ρ = BlockProduct.P.toExprRestrict.gen [] F ρ :=
  rfl

end P

@[blueprint "uni:tr-restrict-eq-cert"
  (statement := /-- \textbf{Congruence under literals, with the list named}: there is an
    absolute constant $K$ such that for every expression $e$ of operation depth $\le c$, every
    partial assignment $\rho$ and every list of pairs $ps$ that contains $(v,\rho(v))$ for every
    variable fixed by $\rho$, the generator (the congruence under literals at the literals of
    $ps$) realizes the conclusion of \texttt{Certified.restrict\_eq\_cert}. -/)]
theorem LRealizes.restrict_eq_cert : ∃ K : ℕ, ∀ (X : Type u) [DecidableEq X] (e : Expr X)
    (ρ : X → Option Bool) (ps : List (X × Bool)) (c : ℕ),
    (∀ v b, ρ v = some b → (v, b) ∈ ps) → e.opDepth ≤ c →
    LRealizes (P.restrictEqCert.gen e ρ ps) (∅ : Set (Judgement X)) c
      (K * (e.size * (ps.length + 1)) ^ K)
      ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq e (e.restrict ρ)]) :=
  P.restrictEqCert.pack.2

example : type_of% @Certified.restrict_eq_cert.{u} := by
  obtain ⟨K, h⟩ := LRealizes.restrict_eq_cert.{u}
  exact ⟨K, fun X e ρ ps c hρ hc => by classical exact (h X e ρ ps c hρ hc).derives⟩

@[blueprint "uni:tr-tablerestrict-cert"
  (statement := /-- \textbf{\texttt{lem:tablerestrict}, with the list named}: there is an
    absolute constant $K$ such that for every block-product representation $F$, every partial
    assignment $\rho$ and every list of pairs $ps$ that contains $(v,\rho(v))$ for every
    variable fixed by $\rho$, the generator (the rule \texttt{toExpr\_restrict\_lits} at the
    literals of $ps$) realizes the conclusion of \texttt{Certified.tablerestrict\_cert}. -/)]
theorem LRealizes.tablerestrict_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X]
    [DecidableEq X] (L : ℕ) (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) (ρ : X → Option Bool) (ps : List (X × Bool)),
    (∀ v b, ρ v = some b → (v, b) ∈ ps) →
    LRealizes (P.tablerestrictCert.gen F ρ ps) (∅ : Set (Judgement X)) certDepth
      (K * ((F.size + 2) * (ps.length + 1)) ^ K)
      ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq F.toExpr (F.restrict ρ).toExpr]) :=
  P.tablerestrictCert.pack.2

example : type_of% @Certified.tablerestrict_cert.{u, v} := by
  obtain ⟨K, h⟩ := LRealizes.tablerestrict_cert.{u, v}
  exact ⟨K, fun X _ _ _ L blk ι _ _ F ρ ps hρ => (h X L blk ι F ρ ps hρ).derives⟩

@[blueprint "uni:tr-tablerestrict-syn-cert"
  (statement := /-- \textbf{Restricted representations are substituted formulas, with the list
    named}: there is an absolute constant $K$ such that for every block-product representation
    $F$ and every partial assignment $\rho$, the generator (the rule \texttt{toExpr\_restrict}
    at the empty context) realizes the conclusion of
    \texttt{Certified.tablerestrict\_syn\_cert}. -/)]
theorem LRealizes.tablerestrict_syn_cert : ∃ K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X]
    [DecidableEq X] (L : ℕ) (blk : X → Fin L) (ι : Type v) [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) (ρ : X → Option Bool),
    LRealizes (P.tablerestrictSynCert.gen F ρ) (∅ : Set (Judgement X)) certDepth
      (K * (F.size + 2) ^ K)
      ([] ⟹ᶜ [.eq (F.toExpr.restrict ρ) (F.restrict ρ).toExpr]) :=
  P.tablerestrictSynCert.pack.2

example : type_of% @Certified.tablerestrict_syn_cert.{u, v} := by
  obtain ⟨K, h⟩ := LRealizes.tablerestrict_syn_cert.{u, v}
  exact ⟨K, fun X _ _ _ L blk ι _ _ F ρ => (h X L blk ι F ρ).derives⟩

end Certified

end TC0SubExp
