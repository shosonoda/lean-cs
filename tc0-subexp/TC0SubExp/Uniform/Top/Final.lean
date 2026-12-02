import TC0SubExp.Uniform.Top.GateCert
import TC0SubExp.Uniform.Cert.MainGenCertB
import TC0SubExp.Uniform.Cert.Rename
import TC0SubExp.Uniform.Compile.Main
import TC0SubExp.Uniform.Compile.MainCert
import TC0SubExp.Uniform.Compile.AssumptionsCheck
import TC0SubExp.Uniform.Reduce.SizeGen
import TC0SubExp.Uniform.Reduce.SizeGenCert
import TC0SubExp.Uniform.Reduce.Spec
import TC0SubExp.Uniform.Reduce.WidthGenCert

/-!
# The generator of the bounded-occurrence case and the uniformity theorem (part I-gate, step 2)

* `certN p`: the erased certificate of the CNF of the gated input (`Gate.gate`);
* `boGenT p`: the trivial refutation when `m = 0`, else the compiled certificate (`compileGen`
  at the depth `certDepth` with the pad of `p`), clamped to the variables `< m`;
* `certN_polyTime`: from `cnfCertGen_polyTime_of` at the gated input, the large branch at
  `Gate.gateL` (`largeBranch_polyTime_input`), every hypothesis from the gate;
* `boGenT_spec : BOGenSpec 4544 boGenT`: under the threshold the gate passes
  (`Gate.gateOk_of_threshold`), so `certN` is the erased typed certificate, whose cost fits
  under the pad (`Threshold.cost_le_of_threshold`), and the compile theorem applies;
* `uniformMainTheorem : UniformMainTheorem`, by `uniformMainTheorem_of_boGen`.

The pad of the fallback input of the gate is `[()]`, not the pad of `p`: it enters only the
CNF of `certN`; the compile step uses the pad of `p` itself.
-/

open TC0SubExp TC0SubExp.Cert TC0SubExp.CertFO TC0SubExp.Certified TC0SubExp.PTK
open TC0SubExp.Uniform

namespace TC0SubExp.Uniform

namespace Final

open Gate

/-! ## The generator -/

/-- The erased certificate at the gated, normalized input. -/
@[blueprint "uni:final-cert-n"
  (statement := /-- The erased certificate of the CNF of the gated input:
    $\mathrm{cnfCertGen}(\mathrm{normCNF}(\mathrm{gate}(p)))$ with the variables erased to
    their numbers. -/)]
noncomputable def certN (p : (ℕ × RawCNF) × List Unit) : List (FStep ℕ) :=
  (cnfCertGen (normCNF (gate p).1.1 (gate p).1.2)).map (FStep.map Fin.val)

/-- **The bounded-occurrence generator.** -/
@[blueprint "uni:final-bo-gen-t"
  (statement := /-- \textbf{The generator of the bounded-occurrence case.} On
    $p=((m,R),\mathit{pad})$: the trivial derivation if $m=0$; else the derivation compiled
    from $\mathrm{certN}(p)$ at the depth $c_\ast$ with $|\mathit{pad}|$, cut at the empty
    sequent and clamped to the variables $<m$. -/)]
noncomputable def boGenT (p : (ℕ × RawCNF) × List Unit) : PTK.Derivation ℕ :=
  if p.1.1 = 0 then trivialGen p else
    PTK.Derivation.ren (PTK.clampNat p.1.1)
      (PTK.Derivation.upTo ([] ⟹ []) (compileGen certDepth p.2.length (certN p)))

/-! ## The specification -/

/-- The clause judgements of a raw CNF over `ℕ`, first-order. -/
@[blueprint "uni:final-raw-hyps"
  (statement := /-- The first-order clause judgements $\Rightarrow\ell_1,\dots,\ell_j$ of a
    raw CNF. -/)]
def rawHyps (R : RawCNF) : List (FJudgement ℕ) :=
  R.map fun C => ofJ ([] ⟹ᶜ C.map fun l => Atom.lit l.1 l.2)

@[blueprint "uni:final-enc-raw-hyps"
  (statement := /-- The encoded clause judgements of the erasure of a CNF are erased clause
    sequents of the CNF. -/)]
theorem encJ_rawHyps_subset {m : ℕ} (H : CNF m) :
    encJ ArithImpl.arithPackage.toArithTemplates ''
        (FJudgement.toJ '' {J | J ∈ rawHyps H.erase}) ⊆
      Sequent.erase '' H.hyps := by
  rintro _ ⟨_, ⟨J, hJ, rfl⟩, rfl⟩
  obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hJ
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
  rw [encJ_toJ_ofJ]
  refine ⟨C.toSequent, CNF.mem_hyps_iff.2 ⟨C, hC, rfl⟩, ?_⟩
  simp [encJ, encAtom, Clause.toSequent, Formula.ofClause, Formula.ofLit, Formula.ren]

/-- **The specification of the generator.** -/
@[blueprint "uni:final-bo-gen-t-spec"
  (statement := /-- \textbf{The generator meets the specification} $\mathrm{BOGenSpec}(4544)$:
    the constant of the width $w$ is $\max(c_1(w),5wK_e+K_q+1)$ with $K_e,K_q$ of
    \texttt{aux:certified-cnf} for the width $w$. -/)]
theorem boGenT_spec : BOGenSpec 4544 boGenT := by
  intro w
  obtain ⟨Ke, Kq, hK⟩ := lrealizes_cnf_cert w
  obtain ⟨c₁, hc₁⟩ := gateOk_of_threshold w
  obtain ⟨c₂, hc₂⟩ := Threshold.cost_le_of_threshold w Ke Kq
  obtain ⟨K, hKc⟩ := compileGen_refutes.{0} certDepth
  refine ⟨max c₁ c₂, fun m H hw ho hu e he => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨ρ, hd, hρ⟩ := trivialGen_spec (nil_mem_of_not_satisfiable_zero hu)
      ((0, H.erase), PaddedDescent.pad e)
    exact ⟨ρ, by omega, by simp only [boGenT, ↓reduceIte]; exact hρ⟩
  /- Step 1: the gate passes, the normalized CNF is `H`, the certificate is the erased typed
  generator. -/
  have hg := hc₁ _ (le_max_left _ _) m H hw ho e he
  have hcert : certN ((m, H.erase), PaddedDescent.pad e) =
      (cnfCertGen H).map (FStep.map Fin.val) := by
    rw [certN, gate_of_ok hg, normCNF_erase]
  /- Step 2: the realized statement, renamed to `ℕ`, and the Boolean checker. -/
  obtain ⟨s, hs, hsb⟩ := hK m H hw ho hu
  have hr := LRealizes.rename_clauses Fin.val (F := H) hs
  obtain ⟨hchk, hmem, hdep, hcost⟩ := hr.check (Hs := H.erase.map fun C =>
    ([] ⟹ᶜ C.map fun l => Atom.lit l.1 l.2)) (by
      intro J
      constructor
      · rintro ⟨C, hC, rfl⟩
        exact List.mem_map.2 ⟨C, by simpa [CNF.erase, Prod.map_def] using hC, rfl⟩
      · intro hJ
        obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hJ
        exact ⟨C, by simpa [CNF.erase, Prod.map_def] using hC, rfl⟩)
  /- Step 3: the compile theorem at `ℕ` and the clamp. -/
  have hn : FCert.cost (L.renameClauses.gen Fin.val (cnfCertGen H)) ≤
      (PaddedDescent.pad e).length := by
    rw [PaddedDescent.length_pad]
    exact hcost.trans (hc₂ _ (le_max_right _ _) m H hw ho s e hsb he)
  have hc := hKc ℕ (rawHyps H.erase) _ (PaddedDescent.pad e).length (by
      simpa only [rawHyps, List.map_map, Function.comp_def] using hchk) hdep hn hmem
  have hc' := (hc.mono_hyps (encJ_rawHyps_subset H))
  obtain ⟨π', e', hπ'⟩ := hc'.realizesVia_clamp hm (S := Sequent.empty)
  refine ⟨⟨π', hπ'.1, hπ'.2.1⟩, ?_, ?_⟩
  · have := hπ'.2.2.1
    rw [compileDepth_arithPackage] at this
    exact this
  · have hm0 : m ≠ 0 := by omega
    simp only [boGenT, hm0, ↓reduceIte, hcert]
    exact e'.symm

/-! ## Polynomial time -/

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]

/-- **The erased certificate is polynomial-time.** -/
@[blueprint "uni:final-cert-n-poly-time"
  (statement := /-- \textbf{The certificate is polynomial-time}: $p\mapsto\mathrm{certN}(p)$,
    from the certificate of the CNF generator at the gated input, its large branch at the input
    of the large branch, and the gate. -/)]
theorem certN_polyTime : PolyTime certN := by
  have hpL : PolyTime fun x => (gateL x).2.length :=
    PolyTime.comp (f := fun y : GateIn => y.2.length) (by fun_prop) gateL_polyTime
  have hmL : PolyTime fun x => (gateL x).1.1 :=
    PolyTime.comp (f := fun y : GateIn => y.1.1) (by fun_prop) gateL_polyTime
  have hRL : PolyTime fun x => (gateL x).1.2 :=
    PolyTime.comp (f := fun y : GateIn => y.1.2) (by fun_prop) gateL_polyTime
  have hp : PolyTime fun x => (gate x).2.length :=
    PolyTime.comp (f := fun y : GateIn => y.2.length) (by fun_prop) gate_polyTime
  have hm : PolyTime fun x => (gate x).1.1 :=
    PolyTime.comp (f := fun y : GateIn => y.1.1) (by fun_prop) gate_polyTime
  have hR : PolyTime fun x => (gate x).1.2 :=
    PolyTime.comp (f := fun y : GateIn => y.1.2) (by fun_prop) gate_polyTime
  have hlarge := largeBranch_polyTime_input (xL := gateL) (fun x => numLits_gateL x)
    (padL := fun x => (gateL x).2.length) (S := fun x => (gateL x).2.length)
    (Δ := fun x => (gH (gateL x)).width * 5)
    (fun x => gate_hNC (gateOk_gateL x)) (fun x => gate_hNV (gateOk_gateL x))
    (fun x => gate_padAtlas (gateOk_gateL x) (numLits_gateL x))
    (fun x => gate_maxDeg (gateOk_gateL x))
    (fun x => gate_padBlock (gateOk_gateL x) (numLits_gateL x))
    (fun x => gate_net_hSo (gateOk_gateL x) (numLits_gateL x))
    (fun x => gate_net_hS (gateOk_gateL x) (numLits_gateL x))
    (fun x => gate_net_hH (gateOk_gateL x) (numLits_gateL x))
    gateL_polyTime hpL hpL
  exact cnfCertGen_polyTime_of (m := fun x => (gate x).1.1) (R := fun x => (gate x).1.2)
    (N := fun x => (gate x).2.length)
    (fun x => gate_hNC (gateOk_gate x)) (fun x => gate_hNV (gateOk_gate x))
    (mL := fun x => (gateL x).1.1) (RL := fun x => (gateL x).1.2) (fun x => numLits_gateL x)
    (fun x h => by rw [gateL_of_large x h]) (fun x h => by rw [gateL_of_large x h])
    hm hR hp hmL hRL hlarge

end Cert

attribute [local irreducible] certN in
/-- **The generator is polynomial-time** (bridge model). -/
@[blueprint "uni:final-bo-gen-t-poly-time"
  (statement := /-- \textbf{The generator is polynomial-time} in the bridge model (the machine
    instances of the classes). -/)]
theorem boGenT_polyTime : PolyTime boGenT := by
  let := Bridge.certFOModel
  have := Bridge.modPrims
  have := Bridge.crtData
  have hcN : PolyTime certN := @certN_polyTime Bridge.certFOModel Bridge.intDiv Bridge.boundedFold
  have hcomp := compileGen_polyTime_of certDepth
    (n := fun p : (ℕ × RawCNF) × List Unit => p.2.length) (by fun_prop) hcN
  have hc := TC0SubExp.Uniform.clampNat_polyTime (n := fun p : (ℕ × RawCNF) × List Unit => p.1.1)
    (by fun_prop)
  have hd : PolyTime fun p : (ℕ × RawCNF) × List Unit => decide (p.1.1 = 0) :=
    PolyTime.decide_natEq (by fun_prop) (by fun_prop)
  have h : PolyTime fun p : (ℕ × RawCNF) × List Unit =>
      if p.1.1 = 0 then trivialGen p else
        PTK.rename.gen (PTK.clampNat p.1.1)
          (PTK.Derivation.upTo ([] ⟹ []) (compileGen certDepth p.2.length (certN p))) := by
    fun_prop
  exact h.congr fun _ => rfl

end Final

/-- **The uniformity theorem.** -/
@[blueprint "uni:final-uniform-main-theorem"
  (statement := /-- \textbf{The uniformity theorem} (`UniformMainTheorem`): no hypothesis, no
    class argument. -/)]
theorem uniformMainTheorem : UniformMainTheorem :=
  uniformMainTheorem_of_boGen Final.boGenT_polyTime Final.boGenT_spec

end TC0SubExp.Uniform
