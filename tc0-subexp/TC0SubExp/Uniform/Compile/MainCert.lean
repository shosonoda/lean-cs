import TC0SubExp.Uniform.Compile.Main
import TC0SubExp.Uniform.Compile.TTCert
import TC0SubExp.Uniform.Compile.EqualityCert
import TC0SubExp.Uniform.Compile.CongrCertD
import TC0SubExp.Uniform.Compile.OrderCert
import TC0SubExp.Uniform.Compile.RingCert
import TC0SubExp.Uniform.Compile.SnocCert
import TC0SubExp.Uniform.Pilot.BridgeCertFO
import TC0SubExp.Uniform.Pilot.BridgeModPrims
import TC0SubExp.Uniform.Pilot.BridgeCRTData
import TC0SubExp.ToTuring.Machine.Word

/-!
# The certificate of the compile function, and the first milestone (stage P2, part QM)

* `Cert.axGen_polyTime`, `Cert.compileStep_polyTime`, `Cert.compileGen_polyTime`: the compile
  generator is polynomial-time in the certificate and the pad (in unary), for every constant
  `c`, **on every input**, in the model classes that have machine instances
  (`PolyTimeCertFOModel`, `PolyTimeModPrims`, `PolyTimeCRTData`). Every group's generator is
  total-polynomial (no clamp of the data); the pad enters only through the cap of the case
  split of a truth-table axiom.
-/

namespace TC0SubExp

namespace Cert

open CertFO ArithImpl

section Certs

variable [PolyTimeCertFOModel] [PolyTimeModPrims] [PolyTimeCRTData] {α W : Type} [HasCode α]
  [HasCode W] [DecidableEq W] [Inhabited W]

/-- **The certificate of the axiom generator**, on every input. -/
@[fun_prop, blueprint "uni:compile-ax-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and
    the data of the Chinese remaindering, for every constant $c$: if $x\mapsto n_x$ (in
    unary) and $x\mapsto a_x$ (a raw axiom) are polynomial-time, so is
    $x\mapsto\mathrm{axGen}_{c,n_x}(a_x)$. -/)]
theorem axGen_polyTime (c : ℕ) {n : α → ℕ} {a : α → FAxiom W} (hn : PolyTime n)
    (ha : PolyTime a) : PolyTime fun x => axGen c (n x) (a x) := by
  refine PolyTime.faxiomCases (F := fun x a => axGen c (n x) a)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [axGen]
  all_goals try fun_prop
  · exact (Congr.congrAddMulGen_arithPackageGen_polyTime c (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)).1
  · exact (Congr.congrAddMulGen_arithPackageGen_polyTime c (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)).2
  · exact (Congr.congrGen_arithPackageGen_polyTime c (PolyTime.const (FExpr.const 0))
      (PolyTime.const (FExpr.const 0)) (PolyTime.const (FExpr.const 0))
      (PolyTime.const (FExpr.const 0)) (by fun_prop) (by fun_prop)).2.2.1
  · exact (Congr.congrGen_arithPackageGen_polyTime c (PolyTime.const (FExpr.const 0))
      (PolyTime.const (FExpr.const 0)) (PolyTime.const (FExpr.const 0))
      (PolyTime.const (FExpr.const 0)) (by fun_prop) (by fun_prop)).2.2.2
  · exact (Snoc.snocGen_arithPackageGen_polyTime c (by fun_prop) (by fun_prop)).1
  · exact (Snoc.snocGen_arithPackageGen_polyTime c (by fun_prop) (by fun_prop)).2

/-- The certificate of the lines of one step, on every input. -/
@[fun_prop, blueprint "uni:compile-step-poly-time"
  (statement := /-- Under the same hypotheses, if $x\mapsto n_x$ and $x\mapsto s_x$ (a step)
    are polynomial-time, so is $x\mapsto\mathrm{compileStep}_{c,n_x}(s_x)$. -/)]
theorem compileStep_polyTime (c : ℕ) {n : α → ℕ} {s : α → FStep W} (hn : PolyTime n)
    (hs : PolyTime s) : PolyTime fun x => compileStep c (n x) (s x) := by
  refine PolyTime.fstepCases (F := fun x s => compileStep c (n x) s)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hs ?_ ?_ ?_ ?_ <;>
    simp only [compileStep] <;> fun_prop

/-- The certificate of the compile generator for inputs given as functions. -/
@[fun_prop, blueprint "uni:compile-gen-poly-time-of"
  (statement := /-- Under the same hypotheses, if $x\mapsto n_x$ and $x\mapsto t_x$ (a flat
    certificate) are polynomial-time, so is $x\mapsto\mathrm{compileGen}_{c,n_x}(t_x)$. -/)]
theorem compileGen_polyTime_of (c : ℕ) {n : α → ℕ} {t : α → List (FStep W)} (hn : PolyTime n)
    (ht : PolyTime t) : PolyTime fun x => compileGen c (n x) (t x) := by
  unfold compileGen
  exact PolyTime.flatMap (compileStep_polyTime c (by fun_prop) (by fun_prop)) ht

/-- **The certificate of the compile generator**: polynomial-time in the certificate and the
pad (in unary), for every constant `c`, on every input. -/
@[blueprint "uni:compile-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the modular primitives and
    the data of the Chinese remaindering, for every constant $c$ the map
    $(t,n)\mapsto\mathrm{compileGen}_{c,n}(t)$ from a flat certificate and a pad in unary to a
    list of lines is polynomial-time, on every input. -/)]
theorem compileGen_polyTime (c : ℕ) :
    PolyTime fun p : List (FStep W) × ℕ => compileGen c p.2 p.1 :=
  compileGen_polyTime_of c (by fun_prop) (by fun_prop)

end Certs

/-! ### The first milestone: one machine of Mathlib -/

open Groundwork Turing in
/-- **The compile function on a Turing machine of Mathlib** (first milestone). -/
@[blueprint "uni:compile-machine"
  (statement := /-- \textbf{The compile function on a machine.} For every $c$ there are a
    multi-stack Turing machine $N$ of Mathlib (\texttt{Turing.FinTM2}) with finite alphabets
    and constants $q,K$ such that for every list $\mathcal H$ of first-order judgements over
    $\mathbb N$, every flat certificate $t$ over $\mathbb N$ and every pad $1^n$: the machine
    started on the word of $(t,1^n)$, two bits per symbol, halts with the word of the list of
    lines $\mathrm{compileGen}_{c,n}(t)$ after at most $q(\ell+1)^q$ steps, $\ell$ the length
    of the word of the input; and if $t$ is accepted for $\mathcal H$, $\mathrm{od}(t)\le c$
    and $\mathrm{cost}(t)\le n$, these lines form a PTK derivation from the sequents of
    $\mathcal H$ of depth $(c+2)(d_0+2)+8$ and size $K\,\mathrm{cost}(t)^K$ that contains
    the sequent of every conclusion of $t$. The words are those of the tree encodings of the
    bridge: numbers (variables) in binary, integers in binary, expressions as token words of
    formulas, atoms, raw axioms and steps as their shapes, judgements as pairs, the pad as a
    list of units, sequents as pairs of lists of token words of formulas. -/)]
theorem compile_machine (c : ℕ) :
    ∃ (N : TM2ComputableAux Bool Bool) (q K : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (H : List (FJudgement ℕ)) (t : List (FStep ℕ)) (pad : List Unit),
        Nonempty (TM2OutputsInTime N.tm ((wdBits (t, pad)).map N.inputAlphabet.invFun)
          (some ((wdBits (compileGen c pad.length t)).map N.outputAlphabet.invFun))
          (q * (len (t, pad) + 1) ^ q)) ∧
        (FCert.check H t = true → FCert.depth t ≤ c → FCert.cost t ≤ pad.length →
          PTK.RealizesAll (compileGen c pad.length t)
            (encJ arithPackage.toArithTemplates '' (FJudgement.toJ '' {J | J ∈ H}))
            (compileDepth arithPackage.d₀ c) (K * FCert.cost t ^ K)
            (t.map fun s => encJ arithPackage.toArithTemplates s.concl.toJ)) := by
  /- Step 1: the certificate in the machine model (variables in binary). -/
  let := Bridge.certFOModel
  have := Bridge.modPrims
  have := Bridge.crtData
  let : HasCode ℕ := Bridge.hasCode ℕ
  have h0 : PolyTime (fun p : List (FStep ℕ) × List Unit => compileGen c p.2.length p.1) :=
    compileGen_polyTime_of c (PolyTime.length (PolyTime.snd PolyTime.id'))
      (PolyTime.fst PolyTime.id')
  have hcert : PolyT (fun p : List (FStep ℕ) × List Unit => compileGen c p.2.length p.1) := h0
  /- Step 2: the machine, and the correctness of the flat compile theorem. -/
  obtain ⟨N, q, hfin, hrun⟩ := exists_tm_of_polyT_wd hcert
  obtain ⟨K, hK⟩ := compileGen_realizesAll.{0} c
  exact ⟨N, q, K, hfin, fun H t pad => ⟨hrun (t, pad), hK ℕ H t pad.length⟩⟩

end Cert

end TC0SubExp
