import TC0SubExp.Cert.Compile
import TC0SubExp.Uniform.CertFO.Flat
import TC0SubExp.Uniform.Compile.TT
import TC0SubExp.Uniform.Compile.Equality
import TC0SubExp.Uniform.Compile.CongrD
import TC0SubExp.Uniform.Compile.Order
import TC0SubExp.Uniform.Compile.RingB
import TC0SubExp.Uniform.Compile.Snoc

/-!
# The compile function for flat first-order certificates (stage P2, part QM)

The assembly of the compile layer. The generators of the six groups of axioms (truth tables
`TT.lean`, equality `Equality.lean`, congruence `CongrD.lean`, order `Order.lean`, ring
`RingB.lean`, recurrences `Snoc.lean`) are joined into one generator of the 24 kinds of raw
axioms, and a flat certificate is compiled step by step.

* `Cert.axGen c n a`: the derivation of the raw axiom `a`, by the generator of its group at the
  encodings of depth `c`; the pad `n` caps the case split of a truth-table axiom.
* `Cert.axGen_realizes`: one constant `K` for all 24 kinds: if `a` is admissible, full, of
  depth at most `c` and of cost at most `n`, then `axGen c n a` realizes the encoded judgement
  `encJN c a.judgement` with depth `compileDepth d₀ c` and size `K * cost ^ K`. The hypotheses
  of the seven end statements of the groups are derived from these four
  (`FAxiom.full_args_*`); `Cert.axHyps_of_mem` derives the four from an accepted certificate
  within the bounds.
* `Cert.compileStep c n`, `Cert.compileGen c n t := t.flatMap (compileStep c n)`: a hypothesis,
  a structural step and a cut write one line (the encoded conclusion); an axiom writes its
  derivation.
* `Cert.compileGen_realizesAll`: **the flat compile theorem**: for an accepted certificate of
  depth at most `c` and cost at most `n`, `compileGen c n t` realizes all the encoded
  conclusions from the encoded hypotheses with the bounds of the library's compile theorem
  (depth `compileDepth d₀ c`, size `K * cost ^ K`). The proof is an induction over the steps
  (the premises of a structural step or a cut are earlier lines), not over a derivation tree.
* `Cert.compileGen_refutes`: an accepted certificate with the empty judgement among its
  conclusions gives a realizer of the empty sequent (the prefix up to its first occurrence).

The certificate of `compileGen` and the machine are in `Compile/MainCert.lean`.
-/

namespace TC0SubExp

namespace Cert

open CertFO ArithImpl

universe u

/-! ### The generator of the raw axioms -/

section Gen

variable {V : Type u} [DecidableEq V]

/-- **The generator of the raw axioms**: the 24 kinds, each by the generator of its group at
the encodings of depth `c`. -/
@[blueprint "uni:compile-ax-gen"
  (statement := /-- The generator of the derivation of a raw axiom $a$ at depth bound $c$ and
    pad $n$: for a truth-table axiom $\mathrm{ttGen}_{c,n}$; for reflexivity, symmetry,
    transitivity, the congruence of negation and the transport of nonnegativity the PTK
    generators of the equality formula at the encodings $[\![\cdot]\!]_c$; for the congruences
    of $+,\cdot,\sum,\prod$, the eight ring axioms, the two recurrences and the four order
    axioms the generators of their groups for the constructed package with law
    generators. -/)]
noncomputable def axGen (c n : ℕ) : FAxiom V → PTK.Derivation V
  | .tt X Γ Δ => ttGen c n X Γ Δ
  | .refl a => PTK.eqFormulaRefl.gen (encN c a).2
  | .symm a b => PTK.eqFormulaSymm.gen (encN c a).2 (encN c b).2
  | .trans a b d => PTK.eqFormulaTrans.gen (encN c a).2 (encN c b).2 (encN c d).2
  | .congrNeg a b => PTK.eqFormulaNeg.gen (encN c a).2 (encN c b).2
  | .congrAdd a a' b b' => Congr.congrAddGen arithPackageGen c a a' b b'
  | .congrMul a a' b b' => Congr.congrMulGen arithPackageGen c a a' b b'
  | .congrSum es es' => Congr.congrSumGen arithPackageGen c es es'
  | .congrProd es es' => Congr.congrProdGen arithPackageGen c es es'
  | .congrNonneg a b => PTK.eqFormulaNonneg.gen (encN c a).2 (encN c b).2
  | .addComm a b => Ring.ringAddComm.gen arithPackageGen c a b
  | .addAssoc a b d => Ring.ringAddAssoc.gen arithPackageGen c a b d
  | .addZero a => Ring.ringAddZero.gen arithPackageGen c a
  | .addNeg a => Ring.ringAddNeg.gen arithPackageGen c a
  | .mulComm a b => Ring.ringMulComm.gen arithPackageGen c a b
  | .mulAssoc a b d => Ring.ringMulAssoc.gen arithPackageGen c a b d
  | .mulOne a => Ring.ringMulOne.gen arithPackageGen c a
  | .mulAdd a b d => Ring.ringMulAdd.gen arithPackageGen c a b d
  | .sumSnoc es e => Snoc.snocSum.gen arithPackageGen c es e
  | .prodSnoc es e => Snoc.snocProd.gen arithPackageGen c es e
  | .sqNonneg a => Order.orderSq.gen arithPackageGen c a
  | .addNonneg a b => Order.orderAddNonneg.gen arithPackageGen c a b
  | .addEqZero a b => Order.orderAddEqZero.gen arithPackageGen c a b
  | .mulEqZero a b => Order.orderMulEqZero.gen arithPackageGen c a b

/-- The derivation of one step: one line (the encoded conclusion) for a hypothesis, a
structural step and a cut; the derivation of the axiom for an axiom. -/
@[blueprint "uni:compile-step"
  (statement := /-- The lines written for one step of a flat certificate at depth bound $c$
    and pad $n$: the sequent $[\![J]\!]_c$ of the conclusion $J$ for a hypothesis, a
    structural step and a cut; the derivation $\mathrm{axGen}_{c,n}(a)$ for an axiom
    $a$. -/)]
noncomputable def compileStep (c n : ℕ) : FStep V → PTK.Derivation V
  | .hyp J => [encJN c J]
  | .ax a => axGen c n a
  | .struct _ J => [encJN c J]
  | .cut _ J => [encJN c J]

/-- **The compile generator** for flat certificates: one `flatMap` over the steps. -/
@[blueprint "uni:compile-gen"
  (statement := /-- The \emph{compile generator} at depth bound $c$ and pad $n$: the
    concatenation of the lines written for the steps of a flat certificate, in order. -/)]
noncomputable def compileGen (c n : ℕ) (t : List (FStep V)) : PTK.Derivation V :=
  t.flatMap (compileStep c n)

end Gen

/-! ### The hypotheses of the groups from admissible full axioms -/

namespace FAxiom

variable {V : Type u}

open FExpr in
/-- The operands of the ring axioms are full when the axiom is. -/
@[blueprint "uni:compile-full-args-ring"
  (statement := /-- If a ring axiom on $a,b,d$ is full, then so are its operands. -/)]
theorem full_args_ring {a b d : FExpr V} :
    ((FAxiom.addComm a b).full = true → a.full = true ∧ b.full = true) ∧
    ((FAxiom.addAssoc a b d).full = true → a.full = true ∧ b.full = true ∧ d.full = true) ∧
    ((FAxiom.addZero a).full = true → a.full = true) ∧
    ((FAxiom.addNeg a).full = true → a.full = true) ∧
    ((FAxiom.mulComm a b).full = true → a.full = true ∧ b.full = true) ∧
    ((FAxiom.mulAssoc a b d).full = true → a.full = true ∧ b.full = true ∧ d.full = true) ∧
    ((FAxiom.mulOne a).full = true → a.full = true) ∧
    ((FAxiom.mulAdd a b d).full = true → a.full = true ∧ b.full = true ∧ d.full = true) := by
  simp +contextual [FAxiom.full, FJudgement.full, FAxiom.judgement, FAtom.full, FExpr.full]

open FExpr in
/-- The operands of the order axioms are full when the axiom is. -/
@[blueprint "uni:compile-full-args-order"
  (statement := /-- If an order axiom on $a,b$ is full, then so are its operands. -/)]
theorem full_args_order {a b : FExpr V} :
    ((FAxiom.sqNonneg a).full = true → a.full = true) ∧
    ((FAxiom.addNonneg a b).full = true → a.full = true ∧ b.full = true) ∧
    ((FAxiom.addEqZero a b).full = true → a.full = true ∧ b.full = true) ∧
    ((FAxiom.mulEqZero a b).full = true → a.full = true ∧ b.full = true) := by
  simp +contextual [FAxiom.full, FJudgement.full, FAxiom.judgement, FAtom.full, FExpr.full]

end FAxiom

/-! ### One constant for the 24 kinds -/

section Axioms

variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- The cost of a raw axiom is at least `1`. -/
@[blueprint "uni:compile-faxiom-one-le-cost"
  (statement := /-- Every raw axiom has cost at least $1$. -/)]
theorem FAxiom.one_le_cost (a : FAxiom V) : 1 ≤ a.cost :=
  (FJudgement.one_le_weight' _).trans (FAxiom.weight_le_cost a)

/-- The translated judgement and cost of an admissible raw axiom: a realizer of the library's
form of the compiled axiom realizes the first-order form. -/
@[blueprint "uni:compile-realizes-encjn-of-toaxiom"
  (statement := /-- If $f$ is an admissible raw axiom of depth at most $c$ with translation
    $g$, a realizer of the library's compiled form of $g$ (the sequent $[\![\cdot]\!]$ of its
    judgement, size $K\,\mathrm{cost}(g)^K$) realizes $[\![J]\!]_c$ for the judgement $J$ of
    $f$ with size $K\,\mathrm{cost}(f)^K$. -/)]
theorem realizes_encJN_of_toAxiom {c K : ℕ} {f : FAxiom V} {g : Axiom V} (hf : f.ok = true)
    {π : PTK.Derivation V} (hg : f.toAxiom hf = g) (hc : f.judgement.depth ≤ c)
    (h : g.judgement.depth ≤ c → PTK.Realizes π ∅ (compileDepth arithPackage.d₀ c)
      (K * g.cost ^ K) (encJ arithPackage.toArithTemplates g.judgement)) :
    PTK.Realizes π ∅ (compileDepth arithPackage.d₀ c) (K * f.cost ^ K)
      (encJN c f.judgement) := by
  have hJ : f.judgement.toJ = g.judgement := by rw [← hg, FAxiom.judgement_toAxiom]
  have hd : g.judgement.depth ≤ c := by rwa [← hJ, FJudgement.depth_toJ]
  rw [encJN_eq hc, hJ, tpl_eq, ← FAxiom.cost_toAxiom f hf, hg]
  exact h hd

omit [DecidableEq V] in
/-- The operation depths of the operands of an equality axiom, from the depth of its
judgement. -/
@[blueprint "uni:compile-opdepth-le-of-judgement"
  (statement := /-- The operands of an equality axiom (reflexivity, symmetry, transitivity,
    congruence of negation, transport of nonnegativity) whose judgement has operation depth at
    most $c$ have operation depth at most $c$. -/)]
theorem FAxiom.opDepth_le_of_judgement {c : ℕ} {a b d : FExpr V} :
    ((FAxiom.refl a).judgement.depth ≤ c → a.opDepth ≤ c) ∧
    ((FAxiom.symm a b).judgement.depth ≤ c → a.opDepth ≤ c ∧ b.opDepth ≤ c) ∧
    ((FAxiom.trans a b d).judgement.depth ≤ c →
      a.opDepth ≤ c ∧ b.opDepth ≤ c ∧ d.opDepth ≤ c) ∧
    ((FAxiom.congrNeg a b).judgement.depth ≤ c → a.opDepth ≤ c ∧ b.opDepth ≤ c) ∧
    ((FAxiom.congrNonneg a b).judgement.depth ≤ c → a.opDepth ≤ c ∧ b.opDepth ≤ c) := by
  simp +contextual [FAxiom.judgement, FJudgement.depth, FAtom.depthList, FAtom.depth,
    FExpr.opDepth]
  all_goals omega

/-- **The raw axioms compile, with one generator and one constant.** -/
@[blueprint "uni:compile-ax-gen-realizes"
  (statement := /-- For every $c$ there is $K$ such that for every raw axiom $a$ that is
    admissible, full, of operation depth at most $c$ and of cost at most $n$, the generator
    $\mathrm{axGen}_{c,n}(a)$ realizes the sequent $[\![J]\!]_c$ of its judgement $J$ without
    hypotheses, with depth $D(d_0,c)$ and size $K\cdot\mathrm{cost}(a)^K$, for the constructed
    arithmetic package. ($K$ is the sum of the constants of the six groups.) -/)]
theorem axGen_realizes (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V] (a : FAxiom V) (n : ℕ),
    a.ok = true → a.full = true → a.judgement.depth ≤ c → a.cost ≤ n →
      PTK.Realizes (axGen c n a) ∅ (compileDepth arithPackage.d₀ c) (K * a.cost ^ K)
        (encJN c a.judgement) := by
  /-- Step 1. The constants of the six groups; their sum serves for every kind. -/
  obtain ⟨K₁, h₁⟩ := compile_tt_realized c
  obtain ⟨K₂, h₂⟩ := compile_equality_realized arithPackage c
  obtain ⟨K₃, h₃⟩ := Congr.compile_congr_fo_realized c
  obtain ⟨K₄, h₄⟩ := Ring.compile_ring_fo c
  obtain ⟨K₅, h₅⟩ := Snoc.compile_snoc_fo c
  obtain ⟨K₆, h₆⟩ := Order.compile_order_fo c
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅ + K₆, fun V _ a n hok hf hc hn => ?_⟩
  have up : ∀ {K' : ℕ} {π : PTK.Derivation V}, K' ≤ K₁ + K₂ + K₃ + K₄ + K₅ + K₆ →
      PTK.Realizes π ∅ (compileDepth arithPackage.d₀ c) (K' * a.cost ^ K')
        (encJN c a.judgement) →
      PTK.Realizes π ∅ (compileDepth arithPackage.d₀ c)
        ((K₁ + K₂ + K₃ + K₄ + K₅ + K₆) * a.cost ^ (K₁ + K₂ + K₃ + K₄ + K₅ + K₆))
        (encJN c a.judgement) := fun hK h =>
    h.mono_bounds le_rfl (mul_pow_le_mul_pow (FAxiom.one_le_cost a) hK)
  /-- Step 2. The hypotheses of each group: the truth-table check and $2^{|X|}\le n$ (from
  the cost); for the equality group the depths of the operands, so that the encodings at
  depth $c$ are the library's; for the congruences and the recurrences the fullness of the
  axiom; for the ring and order axioms the fullness of the operands
  (`FAxiom.full\_args\_ring`, `FAxiom.full\_args\_order`). -/
  cases a with
  | tt X Γ Δ =>
    have h2 : 2 ^ X.length ≤ n := (Nat.le_mul_of_pos_right _
      (FJudgement.one_le_weight' (⟨Γ, Δ⟩ : FJudgement V))).trans hn
    exact up (by omega) (h₁ V X Γ Δ n hok hc h2)
  | refl a =>
    have ha := (FAxiom.opDepth_le_of_judgement (b := a) (d := a)).1 hc
    refine up (K' := K₂) (by omega) ?_
    simp only [axGen]
    rw [encN_eq c a ha]
    exact realizes_encJN_of_toAxiom hok rfl hc (h₂ V a.toExpr a.toExpr a.toExpr).1
  | symm a b =>
    have ha := (FAxiom.opDepth_le_of_judgement (d := a)).2.1 hc
    refine up (K' := K₂) (by omega) ?_
    simp only [axGen]
    rw [encN_eq c a ha.1, encN_eq c b ha.2]
    exact realizes_encJN_of_toAxiom hok rfl hc (h₂ V a.toExpr b.toExpr a.toExpr).2.1
  | trans a b d =>
    have ha := (FAxiom.opDepth_le_of_judgement).2.2.1 hc
    refine up (K' := K₂) (by omega) ?_
    simp only [axGen]
    rw [encN_eq c a ha.1, encN_eq c b ha.2.1, encN_eq c d ha.2.2]
    exact realizes_encJN_of_toAxiom hok rfl hc (h₂ V a.toExpr b.toExpr d.toExpr).2.2.1
  | congrNeg a b =>
    have ha := (FAxiom.opDepth_le_of_judgement (d := a)).2.2.2.1 hc
    refine up (K' := K₂) (by omega) ?_
    simp only [axGen]
    rw [encN_eq c a ha.1, encN_eq c b ha.2]
    exact realizes_encJN_of_toAxiom hok rfl hc (h₂ V a.toExpr b.toExpr a.toExpr).2.2.2.1
  | congrNonneg a b =>
    have ha := (FAxiom.opDepth_le_of_judgement (d := a)).2.2.2.2 hc
    refine up (K' := K₂) (by omega) ?_
    simp only [axGen]
    rw [encN_eq c a ha.1, encN_eq c b ha.2]
    exact realizes_encJN_of_toAxiom hok rfl hc (h₂ V a.toExpr b.toExpr a.toExpr).2.2.2.2
  | congrAdd a a' b b' => exact up (by omega) ((h₃ V).1 a a' b b' hf hc)
  | congrMul a a' b b' => exact up (by omega) ((h₃ V).2.1 a a' b b' hf hc)
  | congrSum es es' => exact up (by omega) ((h₃ V).2.2.1 es es' hok hf hc)
  | congrProd es es' => exact up (by omega) ((h₃ V).2.2.2 es es' hok hf hc)
  | addComm a b =>
    have h := (FAxiom.full_args_ring (d := a)).1 hf
    exact up (by omega) ((h₄ V a b a h.1 h.2 h.1).1 hc)
  | addAssoc a b d =>
    have h := (FAxiom.full_args_ring).2.1 hf
    exact up (by omega) ((h₄ V a b d h.1 h.2.1 h.2.2).2.1 hc)
  | addZero a =>
    have h := (FAxiom.full_args_ring (b := a) (d := a)).2.2.1 hf
    exact up (by omega) ((h₄ V a a a h h h).2.2.1 hc)
  | addNeg a =>
    have h := (FAxiom.full_args_ring (b := a) (d := a)).2.2.2.1 hf
    exact up (by omega) ((h₄ V a a a h h h).2.2.2.1 hc)
  | mulComm a b =>
    have h := (FAxiom.full_args_ring (d := a)).2.2.2.2.1 hf
    exact up (by omega) ((h₄ V a b a h.1 h.2 h.1).2.2.2.2.1 hc)
  | mulAssoc a b d =>
    have h := (FAxiom.full_args_ring).2.2.2.2.2.1 hf
    exact up (by omega) ((h₄ V a b d h.1 h.2.1 h.2.2).2.2.2.2.2.1 hc)
  | mulOne a =>
    have h := (FAxiom.full_args_ring (b := a) (d := a)).2.2.2.2.2.2.1 hf
    exact up (by omega) ((h₄ V a a a h h h).2.2.2.2.2.2.1 hc)
  | mulAdd a b d =>
    have h := (FAxiom.full_args_ring).2.2.2.2.2.2.2 hf
    exact up (by omega) ((h₄ V a b d h.1 h.2.1 h.2.2).2.2.2.2.2.2.2 hc)
  | sumSnoc es e => exact up (by omega) ((h₅ V).1 es e hf hc)
  | prodSnoc es e => exact up (by omega) ((h₅ V).2 es e hf hc)
  | sqNonneg a =>
    have h := (FAxiom.full_args_order (b := a)).1 hf
    exact up (by omega) ((h₆ V a a h h).1 hc)
  | addNonneg a b =>
    have h := (FAxiom.full_args_order).2.1 hf
    exact up (by omega) ((h₆ V a b h.1 h.2).2.1 hc)
  | addEqZero a b =>
    have h := (FAxiom.full_args_order).2.2.1 hf
    exact up (by omega) ((h₆ V a b h.1 h.2).2.2.1 hc)
  | mulEqZero a b =>
    have h := (FAxiom.full_args_order).2.2.2 hf
    exact up (by omega) ((h₆ V a b h.1 h.2).2.2.2 hc)

/-- The four hypotheses of `axGen_realizes` hold for every axiom step of an accepted
certificate of depth at most `c` and cost at most `n`. -/
@[blueprint "uni:compile-ax-hyps"
  (statement := /-- If a flat first-order certificate $t$ is accepted (for any hypotheses),
    has operation depth at most $c$ and cost at most $n$, then every raw axiom $a$ of a step
    of $t$ is admissible and full, its judgement has operation depth at most $c$ and its cost
    is at most $n$. -/)]
theorem axHyps_of_mem {H : List (FJudgement V)} {t : List (FStep V)} {c n : ℕ} {a : FAxiom V}
    (hchk : FCert.check H t = true) (hd : FCert.depth t ≤ c) (hcost : FCert.cost t ≤ n)
    (hmem : FStep.ax a ∈ t) :
    a.ok = true ∧ a.full = true ∧ a.judgement.depth ≤ c ∧ a.cost ≤ n := by
  obtain ⟨E, hok⟩ := FCert.exists_ok_of_checkFrom hchk _ hmem
  have hf := FCert.full_of_check hchk
  simp only [FCert.full, List.all_eq_true] at hf
  exact ⟨hok, hf _ hmem, (FCert.depth_le_of_mem hmem).trans hd,
    (FCert.cost_le_of_mem hmem).trans hcost⟩

end Axioms

/-! ### The flat compile theorem -/

section Flat

variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
/-- The size of a one-line derivation. -/
@[blueprint "uni:compile-deriv-size-singleton"
  (statement := /-- The size of the one-line list $(S)$ is $|S|$. -/)]
theorem derivSize_singleton (S : Sequent V) : PTK.Derivation.size [S] = S.size := by
  simp [PTK.Derivation.size]

omit [DecidableEq V] in
/-- The depth of a one-line derivation. -/
@[blueprint "uni:compile-deriv-depth-singleton"
  (statement := /-- The depth of the one-line list $(S)$ is the depth of $S$. -/)]
theorem derivDepth_singleton (S : Sequent V) : PTK.Derivation.depth [S] = S.depth := by
  simp [PTK.Derivation.depth]

/-- The lines of one step extend a derivation: the premises of a structural step and of a cut
are earlier lines. -/
@[blueprint "uni:compile-step-is-derivation"
  (statement := /-- Let every admissible full raw axiom of depth $\le c$ and cost $\le n$ be
    realized by $\mathrm{axGen}_{c,n}$, and let $[\![J]\!]_c$ be a hypothesis for every
    $J\in\mathcal H$ of depth $\le c$. If $\pi$ is a derivation that contains $[\![J]\!]_c$
    for every $J\in E$, and the step $s$ is admissible for $\mathcal H$ and $E$, full, of
    depth $\le c$ and cost $\le n$, then $\pi$ followed by the lines of $s$ is a derivation
    that contains the sequent of the conclusion of $s$. -/)]
theorem compileStep_isDerivation {c n K : ℕ} {hy : Set (Sequent V)} {H E : List (FJudgement V)}
    (hax : ∀ a : FAxiom V, a.ok = true → a.full = true → a.judgement.depth ≤ c → a.cost ≤ n →
      PTK.Realizes (axGen c n a) ∅ (compileDepth arithPackage.d₀ c) (K * a.cost ^ K)
        (encJN c a.judgement))
    (hH : ∀ J ∈ H, J.depth ≤ c → encJN c J ∈ hy) {π : PTK.Derivation V}
    (hπ : PTK.IsDerivation hy π) (hE : ∀ J ∈ E, encJN c J ∈ π) {s : FStep V}
    (hok : s.ok H E = true) (hf : s.full = true) (hc : s.depth ≤ c) (hn : s.cost ≤ n) :
    PTK.IsDerivation hy (π ++ compileStep c n s) ∧ encJN c s.concl ∈ π ++ compileStep c n s := by
  cases s with
  | hyp J =>
    simp only [FStep.ok, Bool.or_eq_true, decide_eq_true_eq] at hok
    refine ⟨?_, by simp [compileStep, FStep.concl]⟩
    rcases hok with hJ | hJ
    · exact hπ.concat_hyp (hH J hJ hc)
    · exact hπ.concat_rule (.struct (encJN c J).ante (encJN c J).succ (encJN c J).ante
        (encJN c J).succ (List.Subset.refl _) (List.Subset.refl _))
        (by simpa [PTK.Rule.premises] using hE J hJ)
  | ax a =>
    have h := hax a hok hf hc hn
    exact ⟨hπ.append (h.isDerivation.mono (Set.empty_subset _)),
      List.mem_append_right _ h.mem⟩
  | struct J₀ J =>
    simp only [FStep.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨?_, by simp [compileStep, FStep.concl]⟩
    exact hπ.concat_rule (.struct (encJN c J₀).ante (encJN c J₀).succ (encJN c J).ante
      (encJN c J).succ (List.map_subset _ hok.2.1) (List.map_subset _ hok.2.2))
      (by simpa [PTK.Rule.premises] using hE J₀ hok.1)
  | cut P J =>
    simp only [FStep.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine ⟨?_, by simp [compileStep, FStep.concl]⟩
    have h1 := hE _ hok.1
    have h2 := hE _ hok.2
    simp only [encJN, FStep.cutLeft, FStep.cutRight, List.map_cons] at h1 h2
    exact hπ.concat_rule (.cut (encAtomN c P) (J.ante.map (encAtomN c))
      (J.succ.map (encAtomN c))) (by simp [PTK.Rule.premises, h1, h2])

/-- The derivation of the steps, by induction over the list of steps. -/
@[blueprint "uni:compile-gen-is-derivation"
  (statement := /-- Under the hypotheses of the previous lemma, for a certificate accepted
    from the earlier conclusions $E$ whose steps have depth $\le c$ and cost $\le n$: $\pi$
    followed by $\mathrm{compileGen}_{c,n}(t)$ is a derivation that contains the sequent of
    the conclusion of every step of $t$ (induction over the steps). -/)]
theorem compileGen_isDerivation {c n K : ℕ} {hy : Set (Sequent V)} {H : List (FJudgement V)}
    (hax : ∀ a : FAxiom V, a.ok = true → a.full = true → a.judgement.depth ≤ c → a.cost ≤ n →
      PTK.Realizes (axGen c n a) ∅ (compileDepth arithPackage.d₀ c) (K * a.cost ^ K)
        (encJN c a.judgement))
    (hH : ∀ J ∈ H, J.depth ≤ c → encJN c J ∈ hy) :
    ∀ (t : List (FStep V)) (E : List (FJudgement V)) (π : PTK.Derivation V),
      PTK.IsDerivation hy π → (∀ J ∈ E, encJN c J ∈ π) → FCert.checkFrom H E t = true →
      (∀ s ∈ t, s.depth ≤ c ∧ s.cost ≤ n) →
      PTK.IsDerivation hy (π ++ compileGen c n t) ∧
        ∀ s ∈ t, encJN c s.concl ∈ π ++ compileGen c n t
  | [], _, π, hπ, _, _, _ => ⟨by simpa [compileGen] using hπ, by simp⟩
  | s :: t, E, π, hπ, hE, h, hb => by
    simp only [FCert.checkFrom, Bool.and_eq_true] at h
    obtain ⟨d1, m1⟩ := compileStep_isDerivation hax hH hπ hE h.1.1 h.1.2
      (hb s (by simp)).1 (hb s (by simp)).2
    have hE' : ∀ J ∈ s.concl :: E, encJN c J ∈ π ++ compileStep c n s := by
      intro J hJ
      rcases List.mem_cons.1 hJ with rfl | hJ
      · exact m1
      · exact List.mem_append_left _ (hE J hJ)
    obtain ⟨d2, m2⟩ := compileGen_isDerivation hax hH t (s.concl :: E) _ d1 hE' h.2
      fun s' hs' => hb s' (List.mem_cons_of_mem _ hs')
    have heq : π ++ compileGen c n (s :: t) = π ++ compileStep c n s ++ compileGen c n t := by
      simp [compileGen, List.flatMap_cons, List.append_assoc]
    rw [heq]
    refine ⟨d2, fun s' hs' => ?_⟩
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact List.mem_append_left _ m1
    · exact m2 s' hs'

/-- The depth and size bounds of one step. -/
@[blueprint "uni:compile-step-bounds"
  (statement := /-- The lines of an admissible full step $s$ of depth $\le c$ and cost $\le n$
    have depth at most $D(d_0,c)$ and size at most $K\,\mathrm{cost}(s)^K$, for $K$ at least
    the constant of the encoded judgements and of the axioms. -/)]
theorem compileStep_bounds {c n K K₀ : ℕ} (hK₀ : K₀ ≤ K)
    (hsz : ∀ J : Judgement V, J.depth ≤ c →
      (encJ arithPackage.toArithTemplates J).size ≤ K₀ * J.weight ^ K₀)
    (hax : ∀ a : FAxiom V, a.ok = true → a.full = true → a.judgement.depth ≤ c → a.cost ≤ n →
      PTK.Realizes (axGen c n a) ∅ (compileDepth arithPackage.d₀ c) (K * a.cost ^ K)
        (encJN c a.judgement))
    {H E : List (FJudgement V)} {s : FStep V}
    (hok : s.ok H E = true) (hf : s.full = true) (hc : s.depth ≤ c) (hn : s.cost ≤ n) :
    PTK.Derivation.depth (compileStep c n s) ≤ compileDepth arithPackage.d₀ c ∧
      PTK.Derivation.size (compileStep c n s) ≤ K * s.cost ^ K := by
  /-- A line `[[J]]_c` of a step that is not an axiom: depth by `depth\_encJ\_le`, size by the
  size of the encodings and `wt(J) ≤ cost(s)`. -/
  have line : ∀ J : FJudgement V, J.depth ≤ c → J.weight ≤ s.cost →
      PTK.Derivation.depth [encJN c J] ≤ compileDepth arithPackage.d₀ c ∧
        PTK.Derivation.size [encJN c J] ≤ K * s.cost ^ K := by
    intro J hJ hw
    have hJ' : J.toJ.depth ≤ c := by rwa [FJudgement.depth_toJ]
    rw [derivDepth_singleton, derivSize_singleton, encJN_eq hJ, tpl_eq]
    refine ⟨depth_encJ_le arithPackage hJ', (hsz _ hJ').trans ?_⟩
    rw [FJudgement.weight_toJ]
    exact (mul_pow_le_mul_pow (FJudgement.one_le_weight' J) hK₀).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))
  have hcd := (FStep.concl_depth_le s).trans hc
  cases s with
  | ax a =>
    have h := hax a hok hf hc hn
    exact ⟨h.2.2.1, h.2.2.2⟩
  | hyp J => exact line J hcd le_rfl
  | struct J₀ J => exact line J hcd (by simp only [FStep.cost]; omega)
  | cut P J => exact line J hcd (by simp only [FStep.cost]; omega)

/-- The bounds of the lines of a list of steps: the largest depth, the sum of the sizes. -/
@[blueprint "uni:compile-gen-bounds"
  (statement := /-- If the lines of every step $s$ of $t$ have depth $\le D$ and size $\le
    K\,\mathrm{cost}(s)^K$ ($K\ge1$), then $\mathrm{compileGen}_{c,n}(t)$ has depth $\le D$
    and size $\le K\,\mathrm{cost}(t)^K$ (since $\sum a_i^K\le(\sum a_i)^K$). -/)]
theorem compileGen_bounds {c n K : ℕ} (hK : 1 ≤ K) (D : ℕ) :
    ∀ t : List (FStep V), (∀ s ∈ t, PTK.Derivation.depth (compileStep c n s) ≤ D ∧
      PTK.Derivation.size (compileStep c n s) ≤ K * s.cost ^ K) →
      PTK.Derivation.depth (compileGen c n t) ≤ D ∧
        PTK.Derivation.size (compileGen c n t) ≤ K * FCert.cost t ^ K
  | [], _ => by simp [compileGen, PTK.Derivation.depth, PTK.Derivation.size]
  | s :: t, h => by
    obtain ⟨d1, s1⟩ := h s (by simp)
    obtain ⟨d2, s2⟩ := compileGen_bounds hK D t fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    have heq : compileGen c n (s :: t) = compileStep c n s ++ compileGen c n t := by
      simp [compileGen, List.flatMap_cons]
    rw [heq, PTK.Derivation.depth_append, PTK.Derivation.size_append, FCert.cost_cons]
    refine ⟨max_le d1 d2, ?_⟩
    calc PTK.Derivation.size (compileStep c n s) + PTK.Derivation.size (compileGen c n t)
        ≤ K * s.cost ^ K + K * FCert.cost t ^ K := Nat.add_le_add s1 s2
      _ = K * (s.cost ^ K + FCert.cost t ^ K) := by ring
      _ ≤ K * (s.cost + FCert.cost t) ^ K := Nat.mul_le_mul_left _ (pow_add_pow_le _ _ hK)

/-- **The flat compile theorem.** -/
@[blueprint "uni:compile-gen-realizes-all"
  (statement := /-- \textbf{From a flat certificate to a threshold proof, uniformly.} For every
    $c$ there is $K$ such that for every list $\mathcal H$ of first-order judgements, every
    flat certificate $t$ accepted for $\mathcal H$ with $\mathrm{od}(t)\le c$ and every pad
    $n\ge\mathrm{cost}(t)$, the list of lines $\mathrm{compileGen}_{c,n}(t)$ is a PTK
    derivation from the sequents $[\![J]\!]$, $J\in\mathcal H$, of depth $D(d_0,c)=
    (c+2)(d_0+2)+8$ and size $K\,\mathrm{cost}(t)^K$ that contains the sequent of every
    conclusion of $t$ (the constructed arithmetic package). The proof runs over the steps:
    the premises of a structural step and of a cut are earlier lines. -/)]
theorem compileGen_realizesAll (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V]
    (H : List (FJudgement V)) (t : List (FStep V)) (n : ℕ), FCert.check H t = true →
      FCert.depth t ≤ c → FCert.cost t ≤ n →
        PTK.RealizesAll (compileGen c n t)
          (encJ arithPackage.toArithTemplates '' (FJudgement.toJ '' {J | J ∈ H}))
          (compileDepth arithPackage.d₀ c) (K * FCert.cost t ^ K)
          (t.map fun s => encJ arithPackage.toArithTemplates s.concl.toJ) := by
  /-- Step 1. The constants: $K_0$ of the size of the encoded judgements, $K_1$ of the
  axioms; $K=\max(K_0,K_1)+1$. -/
  obtain ⟨K₀, hK₀⟩ := size_encJ_le arithPackage c
  obtain ⟨K₁, hK₁⟩ := axGen_realizes c
  refine ⟨max K₀ K₁ + 1, fun V _ H t n hchk hd hn => ?_⟩
  set K := max K₀ K₁ + 1 with hK
  set hy := encJ arithPackage.toArithTemplates '' (FJudgement.toJ '' {J | J ∈ H})
  have hax : ∀ a : FAxiom V, a.ok = true → a.full = true → a.judgement.depth ≤ c →
      a.cost ≤ n → PTK.Realizes (axGen c n a) ∅ (compileDepth arithPackage.d₀ c)
        (K * a.cost ^ K) (encJN c a.judgement) := fun a h1 h2 h3 h4 =>
    (hK₁ V a n h1 h2 h3 h4).mono_bounds le_rfl
      (mul_pow_le_mul_pow (FAxiom.one_le_cost a) (by omega))
  have hH : ∀ J ∈ H, J.depth ≤ c → encJN c J ∈ hy := fun J hJ hc => by
    rw [encJN_eq hc]
    exact ⟨J.toJ, ⟨J, hJ, rfl⟩, rfl⟩
  have hb : ∀ s ∈ t, s.depth ≤ c ∧ s.cost ≤ n := fun s hs =>
    ⟨(FCert.depth_le_of_mem hs).trans hd, (FCert.cost_le_of_mem hs).trans hn⟩
  /-- Step 2. The lines form a derivation from the encoded hypotheses that contains the
  encoded conclusion of every step (induction over the steps). -/
  obtain ⟨hder, hmem⟩ := compileGen_isDerivation hax hH t [] [] PTK.isDerivation_nil
    (by simp) hchk hb
  rw [List.nil_append] at hder hmem
  /-- Step 3. The bounds, step by step: the depth of every line, and the sum of the sizes
  $\sum_s K\,\mathrm{cost}(s)^K\le K\,\mathrm{cost}(t)^K$. -/
  have hf := FCert.full_of_check hchk
  simp only [FCert.full, List.all_eq_true] at hf
  obtain ⟨hdep, hsize⟩ := compileGen_bounds (c := c) (n := n) (K := K) (by omega)
    (compileDepth arithPackage.d₀ c) t fun s hs => by
      obtain ⟨E, hok⟩ := FCert.exists_ok_of_checkFrom hchk s hs
      exact compileStep_bounds (by omega) (hK₀ V) hax hok (hf s hs) (hb s hs).1 (hb s hs).2
  refine ⟨hder, fun P hP => ?_, hdep, hsize⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hP
  have := hmem s hs
  rwa [encJN_eq ((FStep.concl_depth_le s).trans (hb s hs).1)] at this

/-- **Refutations**: an accepted certificate with the empty judgement among its conclusions
compiles to a realizer of the empty sequent. -/
@[blueprint "uni:compile-gen-refutes"
  (statement := /-- For every $c$ there is $K$ such that if the flat certificate $t$ is
    accepted for $\mathcal H$, $\mathrm{od}(t)\le c$, $\mathrm{cost}(t)\le n$ and the empty
    judgement is a conclusion of a step of $t$, then the lines of
    $\mathrm{compileGen}_{c,n}(t)$ up to the first empty sequent form a PTK derivation of the
    empty sequent from the sequents of $\mathcal H$, of depth $D(d_0,c)$ and size
    $K\,\mathrm{cost}(t)^K$. -/)]
theorem compileGen_refutes (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V]
    (H : List (FJudgement V)) (t : List (FStep V)) (n : ℕ), FCert.check H t = true →
      FCert.depth t ≤ c → FCert.cost t ≤ n → (⟨[], []⟩ : FJudgement V) ∈ t.map FStep.concl →
        PTK.Realizes (PTK.Derivation.upTo ([] ⟹ []) (compileGen c n t))
          (encJ arithPackage.toArithTemplates '' (FJudgement.toJ '' {J | J ∈ H}))
          (compileDepth arithPackage.d₀ c) (K * FCert.cost t ^ K) ([] ⟹ []) := by
  obtain ⟨K, hK⟩ := compileGen_realizesAll c
  refine ⟨K, fun V _ H t n hchk hd hn hmem => ?_⟩
  refine (hK V H t n hchk hd hn).realizes_upTo ?_
  obtain ⟨s, hs, he⟩ := List.mem_map.1 hmem
  exact List.mem_map.2 ⟨s, hs, by rw [he]; rfl⟩

end Flat

end Cert

end TC0SubExp
