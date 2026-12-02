import TC0SubExp.Uniform.Compile.TT
import TC0SubExp.Uniform.Compile.EncCert
import TC0SubExp.Uniform.Pilot.TautFlatCert

/-!
# Compile: the certificate of the truth-table generator (stage U4, part QT)

The generator `Cert.ttGen k n X Γ Δ` (`Compile/TT.lean`) is polynomial-time in the pad `n` and
the data `X`, `Γ`, `Δ` **on every input**, for every constant `k`: the flat tautology generator
is polynomial-time relative to `2 ^ q` in unary (`PTK.tautNodupGenFlat_polyTime`), and
`2 ^ q` for the capped list without repetitions is at most `max n 1` on every input
(`capVars_pow2_polyTime`, `length_dedupVars_le`, `PolyTime.pow2_of_le`). No hypothesis on
`2 ^ |X|` is needed.

* `Cert.dedupVars_polyTime`: removing the repetitions of a list of variables, from `tails`,
  `filter` and the equality test of variables.
* `Cert.ttGen_polyTime`: the certificate, in the model classes that have a machine instance
  (`PolyTimeCertFOModel`, `PolyTimeCRTData`).
-/

namespace TC0SubExp

namespace Cert

open CertFO ArithImpl

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-- Removing the repetitions of a list of variables is polynomial-time. -/
@[fun_prop, blueprint "uni:compile-dedup-vars-poly-time"
  (statement := /-- In a model for formulas (variables with an equality test), if
    $x\mapsto X_x$ is polynomial-time then so is $x\mapsto\mathrm{dedup}(X_x)$. -/)]
theorem dedupVars_polyTime {l : α → List W} (hl : PolyTime l) :
    PolyTime fun x => dedupVars (l x) := by
  unfold dedupVars
  refine PolyTime.flatMap ?_ (PolyTime.tails hl)
  refine PTK.listChunkAt_input_polyTime
    (F := fun (_ : α × List W) e r =>
      bif (r.filter fun y => decide (y = e)).isEmpty then [e] else [])
    ?_ (PolyTime.snd PolyTime.id')
  refine PolyTime.cond (PolyTime.isEmpty (PolyTime.filter ?_ (by fun_prop))) (by fun_prop)
    (PolyTime.const _)
  exact PTK.LawCalcIndCert.decide_varEq_polyTime (by fun_prop) (by fun_prop)

variable [PolyTimeCRTData] [Inhabited W]

/-- **The certificate of the generator of a truth-table axiom**, on every input. -/
@[fun_prop, blueprint "uni:compile-tt-gen-poly-time"
  (statement := /-- In a model for first-order certificates with the data of the Chinese
    remaindering, for every constant $k$: if $x\mapsto n_x$ (in unary), $X_x$, $\Gamma_x$ and
    $\Delta_x$ are polynomial-time, then so is $x\mapsto\mathrm{ttGen}_{k,n_x}(X_x;\Gamma_x;
    \Delta_x)$, with no hypothesis on $2^{|X_x|}$: the cap by the pad bounds the number of
    assignments of the case split by $\max(n_x,1)$. -/)]
theorem ttGen_polyTime (k : ℕ) {n : α → ℕ} {X : α → List W} {Γ Δ : α → List (FAtom W)}
    (hn : PolyTime n) (hX : PolyTime X) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime fun x => ttGen k (n x) (X x) (Γ x) (Δ x) := by
  have hcap : PolyTime fun x => capVars (n x) (X x) := capVars_polyTime hn hX
  have hpow : PolyTime fun x => 2 ^ (dedupVars (capVars (n x) (X x))).length :=
    PolyTime.pow2_of_le (capVars_pow2_polyTime hn hX)
      (PolyTime.length (dedupVars_polyTime hcap))
      fun x => Nat.pow_le_pow_right (by norm_num) (length_dedupVars_le _)
  unfold ttGen
  exact PTK.tautNodupGenFlat_polyTime (dedupVars_polyTime hcap)
    (PolyTime.map (encAtomN_polyTime k (PolyTime.snd PolyTime.id')) hΓ)
    (PolyTime.map (encAtomN_polyTime k (PolyTime.snd PolyTime.id')) hΔ) hpow

end Certs

end Cert

end TC0SubExp
