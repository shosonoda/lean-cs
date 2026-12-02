import TC0SubExp.Uniform.Reduce.SizeGen
import TC0SubExp.Uniform.Reduce.SplitCert
import TC0SubExp.Uniform.Pilot.CopyUniformCert
import TC0SubExp.Uniform.Pilot.LawToolsCert

/-!
# Certificates of the size construction (stage P2, part TS)

In the classes with a machine instance (`PolyTimeLawModel` for the raw copy,
`PolyTimeFormulaModel` for the size construction; instance `Bridge.formulaModel`), with no
hypothesis on the data:

* `RawCNF.copyN_polyTime`: the raw twin of the copy reduction (the relabelling in closed form:
  `range`, `drop`, `take`, `flatten`, `getD`; the links `pathLinksN`);
* `Uniform.trivialGen_polyTime`;
* `Uniform.sizeGen_polyTime`: from `PolyTime boGen`, the size construction (`decide (n = 0)`,
  `RawCNF.splitN`, `RawCNF.copyN`, the generator, `PTK.ofCopyN`, `PTK.ofSplitN`, the clamp as a
  renaming);
* bridge forms `Uniform.sizeGen_polyTime_bridge`, `Uniform.sizeTopGen_polyTime_bridge` (the
  latter with the verifier, `Bridge.depthPrims`).

These certificates are unconditional; what the size construction computes is conditional on
`BOGenSpec` (`SizeGen.lean`).
-/

namespace TC0SubExp

open Formula

section Cert

variable [PolyTimeLawModel] {α : Type} [HasCode α]

/-- Certificate of the literals of the raw relabelling. -/
@[fun_prop, blueprint "uni:ts-lits-n-poly-time"
  (statement := /-- The literals of the raw relabelling are polynomial-time in the raw
    CNF. -/)]
theorem RawCNF.litsN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => (G x).litsN) := by
  simp only [RawCNF.litsN]
  fun_prop

/-- Certificate of the raw relabelling. -/
@[fun_prop, blueprint "uni:ts-relabel-n-poly-time"
  (statement := /-- The raw relabelling is polynomial-time in the raw CNF. -/)]
theorem RawCNF.relabelN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => (G x).relabelN) := by
  simp only [RawCNF.relabelN]
  fun_prop

/-- Certificate of the equality clauses of a pair. -/
@[fun_prop, blueprint "uni:ts-eq-clauses-n-poly-time"
  (statement := /-- The two equality clauses of a pair of numbers are polynomial-time in the
    pair. -/)]
theorem RawCNF.eqClausesN_polyTime {pq : α → ℕ × ℕ} (hpq : PolyTime pq) :
    PolyTime (fun x => RawCNF.eqClausesN (pq x)) := by
  simp only [RawCNF.eqClausesN]
  fun_prop

/-- **Certificate of the raw copy reduction**: polynomial-time in the raw CNF, no hypothesis. -/
@[fun_prop, blueprint "uni:ts-copy-n-poly-time"
  (statement := /-- In a model with lists and \texttt{take}: if $x\mapsto G_x$ (a raw CNF) is
    polynomial-time, then so is the raw copy reduction of $G_x$. -/)]
theorem RawCNF.copyN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => (G x).copyN) := by
  simp only [RawCNF.copyN]
  fun_prop

end Cert

namespace Uniform

section Cert

variable [PolyTimeFormulaModel]

/-- Certificate of the trivial candidate. -/
@[blueprint "uni:ts-trivial-gen-poly-time"
  (statement := /-- The trivial candidate is polynomial-time (a constant). -/)]
theorem trivialGen_polyTime : PolyTime trivialGen :=
  PolyTime.const _

/-- The trivial candidate at a polynomial-time argument (form for `fun_prop`). -/
@[fun_prop, blueprint "uni:ts-trivial-gen-poly-time-comp"
  (statement := /-- The trivial candidate at a polynomial-time argument is polynomial-time. -/)]
theorem trivialGen_polyTime' {α : Type} [HasCode α]
    {p : α → (ℕ × RawCNF) × List Unit} (_hp : PolyTime p) :
    PolyTime fun x => trivialGen (p x) :=
  PolyTime.const _

/-- The clamp `v ↦ min v (n - 1)` as a function of `n` and `v`. -/
@[blueprint "uni:ts-clamp-nat-poly-time"
  (statement := /-- In a model for formulas: $(x,v)\mapsto\min(v,n_x-1)$ is polynomial-time if
    $x\mapsto n_x$ is (numbers in unary). -/)]
theorem clampNat_polyTime {α : Type} [HasCode α] {n : α → ℕ} (hn : PolyTime n) :
    PolyTime fun p : α × ℕ => PTK.clampNat (n p.1) p.2 := by
  have h : PolyTime fun p : α × ℕ => if p.2 < n p.1 - 1 then p.2 else n p.1 - 1 := by
    fun_prop
  refine h.congr fun p => ?_
  simp only [PTK.clampNat]
  split_ifs with hlt
  · exact (min_eq_left hlt.le).symm
  · exact (min_eq_right (Nat.not_lt.1 hlt)).symm

/-- **Certificate of the size construction** from a certificate of the bounded-occurrence
generator, with no hypothesis on the data. -/
@[blueprint "uni:ts-size-gen-poly-time"
  (statement := /-- In a model for formulas: if $\mathrm{boGen}$ is polynomial-time, so is the
    size construction for $\mathrm{boGen}$, as a function of the parsed input and the pad. -/)]
theorem sizeGen_polyTime {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) : PolyTime (sizeGen boGen) := by
  have h : PolyTime fun p : (ℕ × RawCNF) × List Unit =>
      if p.1.1 = 0 then trivialGen p else
        PTK.rename.gen (PTK.clampNat p.1.1)
          (PTK.ofSplitN p.1.2 (PTK.ofCopyN p.1.2.splitN
            (boGen ((p.1.2.splitN.numLits, p.1.2.splitN.copyN), p.2)))) := by
    have hc := clampNat_polyTime (n := fun p : (ℕ × RawCNF) × List Unit => p.1.1) (by fun_prop)
    have hd : PolyTime fun p : (ℕ × RawCNF) × List Unit => decide (p.1.1 = 0) :=
      PolyTime.decide_natEq (by fun_prop) (by fun_prop)
    fun_prop
  exact h.congr fun _ => rfl

end Cert

/-! ### On the machine -/

/-- The size construction is polynomial-time in the bridge model if the generator is. -/
@[blueprint "uni:ts-size-gen-poly-time-bridge"
  (statement := /-- In the bridge model: if $\mathrm{boGen}$ is polynomial-time, so is the size
    construction for $\mathrm{boGen}$. -/)]
theorem sizeGen_polyTime_bridge {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) : PolyTime (sizeGen boGen) := by
  let := Bridge.formulaModel
  exact sizeGen_polyTime hb

/-- The first accepted of the trivial candidate and the size construction is polynomial-time in
the bridge model if the generator is (the certificate of the verifier). -/
@[blueprint "uni:ts-size-top-gen-poly-time-bridge"
  (statement := /-- In the bridge model: if $\mathrm{boGen}$ is polynomial-time, so is the first
    accepted of the trivial candidate and the size construction. -/)]
theorem sizeTopGen_polyTime_bridge {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) : PolyTime (sizeTopGen boGen) := by
  let := Bridge.formulaModel
  have := Bridge.depthPrims
  have hs := sizeGen_polyTime hb
  have ht : PolyTime fun p : (ℕ × RawCNF) × List Unit => trivialGen p := trivialGen_polyTime
  have h : PolyTime fun p : (ℕ × RawCNF) × List Unit =>
      if Verifier.accept 4546 p.1.1 p.1.2 (trivialGen p) = true then trivialGen p else
        if Verifier.accept 4546 p.1.1 p.1.2 (sizeGen boGen p) = true then sizeGen boGen p
        else [] := by
    have h1 := Verifier.accept_polyTime (PolyTime.const 4546)
      (by fun_prop : PolyTime fun p : (ℕ × RawCNF) × List Unit => p.1.1)
      (by fun_prop : PolyTime fun p : (ℕ × RawCNF) × List Unit => p.1.2) ht
    have h2 := Verifier.accept_polyTime (PolyTime.const 4546)
      (by fun_prop : PolyTime fun p : (ℕ × RawCNF) × List Unit => p.1.1)
      (by fun_prop : PolyTime fun p : (ℕ × RawCNF) × List Unit => p.1.2) hs
    fun_prop
  exact h.congr fun _ => rfl

end Uniform

end TC0SubExp
