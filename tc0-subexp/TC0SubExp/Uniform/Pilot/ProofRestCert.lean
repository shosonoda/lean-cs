import TC0SubExp.Uniform.Pilot.ProofRest
import TC0SubExp.Uniform.Pilot.TreeNodeCert

/-!
# Certificates of the generators of `ProofRest.lean` (stage U4, part PR)

Every generator of `TC0SubExp/Uniform/Pilot/ProofRest.lean` is polynomial-time in every
`PolyTimeListModel` as a function of its data (relative to the certificates of the derivations
that it is given). The certificates are local `fun_prop` lemmas proved by `gen_cert`, as in
`ThresholdCert.lean`.
-/

namespace TC0SubExp

open Formula

namespace PTK

variable [PolyTimeListModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]
  {A B : α → Formula W} {As C Γ Δ : α → List (Formula W)} {π π₁ π₂ : α → Derivation W}

/-! ### Conjunction and disjunction -/

@[fun_prop] theorem andElim.gen_polyTime (hA : PolyTime A) (hAs : PolyTime As) :
    PolyTime (fun x => andElim.gen (A x) (As x)) := by
  gen_cert [andElim.gen, andElim.pack]

@[fun_prop] theorem andRight₂.gen_polyTime (hA : PolyTime A) (hB : PolyTime B)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => andRight₂.gen (A x) (B x) (Γ x) (Δ x) (π₁ x) (π₂ x)) := by
  gen_cert [andRight₂.gen, andRight₂.pack]

@[fun_prop] theorem andLeft₂.gen_polyTime (hA : PolyTime A) (hB : PolyTime B)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hπ : PolyTime π) :
    PolyTime (fun x => andLeft₂.gen (A x) (B x) (Γ x) (Δ x) (π x)) := by
  gen_cert [andLeft₂.gen, andLeft₂.pack]

@[fun_prop] theorem orLeft₂.gen_polyTime (hA : PolyTime A) (hB : PolyTime B)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => orLeft₂.gen (A x) (B x) (Γ x) (Δ x) (π₁ x) (π₂ x)) := by
  gen_cert [orLeft₂.gen, orLeft₂.pack]

@[fun_prop] theorem orRight₂.gen_polyTime (hA : PolyTime A) (hB : PolyTime B)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hπ : PolyTime π) :
    PolyTime (fun x => orRight₂.gen (A x) (B x) (Γ x) (Δ x) (π x)) := by
  gen_cert [orRight₂.gen, orRight₂.pack]

@[fun_prop] theorem orElimStep.gen_polyTime (hA : PolyTime A) (hC : PolyTime C) :
    PolyTime (fun x => orElimStep.gen (A x) (C x)) := by
  gen_cert [orElimStep.gen, orElimStep.pack]

@[fun_prop] theorem orElim.gen_polyTime (hC : PolyTime C) :
    PolyTime (fun x => orElim.gen (C x)) := by
  gen_cert [orElim.gen, orElim.pack, orElimStep.gen, orElimStep.pack, genRuleList, Formula.or]

/-! ### Discharging disjunctions -/

@[fun_prop] theorem dischargeOrStep.gen_polyTime {ρ : α → Derivation W} (hC : PolyTime C)
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hρ : PolyTime ρ) :
    PolyTime (fun x => dischargeOrStep.gen (As x) (C x) (Γ x) (Δ x) (ρ x)) := by
  gen_cert [dischargeOrStep.gen, dischargeOrStep.pack, Formula.or]

/-- The derivation of a discharged hypothesis with the context. -/
@[fun_prop] theorem orHypStep.gen_polyTime {Cs : α → List (List (Formula W))}
    (hCs : PolyTime Cs) (hC : PolyTime C) :
    PolyTime (fun x => orHypStep.gen (Cs x) (C x)) := by
  gen_cert [orHypStep.gen, orHypStep.pack, Formula.or]

section Family

variable {ι : Type} [HasCode ι]

@[fun_prop] theorem dischargeOr.gen_polyTime {l : α → List ι} {Cf : α → ι → List (Formula W)}
    {σ : α → ι → Derivation W} (hl : PolyTime l) (hCf : PolyTime fun p : α × ι => Cf p.1 p.2)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hπ : PolyTime π) :
    PolyTime (fun x => dischargeOr.gen (l x) (Cf x) (σ x) (Γ x) (Δ x) (π x)) := by
  gen_cert [dischargeOr.gen, dischargeOr.pack, Formula.or]

end Family

/-! ### Refutations -/

section Refutations

variable {n : ℕ} [HasCode (Fin n)] {Cs : α → List (Clause n)} {C₀ C' : α → Clause n}
  {π' : α → Derivation (Fin n)}

@[fun_prop] theorem refutationOfRealizes.gen_polyTime (hπ : PolyTime π') :
    PolyTime (fun x => refutationOfRealizes.gen (π' x)) := by
  simpa only [refutationOfRealizes.gen, refutationOfRealizes.pack] using hπ

@[fun_prop] theorem clauseStep.gen_polyTime (hC₀ : PolyTime C₀) (hC : PolyTime C') :
    PolyTime (fun x => clauseStep.gen (Cs x) (C₀ x) (C' x)) := by
  gen_cert [clauseStep.gen, clauseStep.pack, Formula.or]

@[fun_prop] theorem refutationOfClauses.gen_polyTime {Wit : α → Clause n → Clause n}
    (hCs : PolyTime Cs) (hW : PolyTime fun p : α × Clause n => Wit p.1 p.2)
    (hπ : PolyTime π') :
    PolyTime (fun x => refutationOfClauses.gen (Cs x) (Wit x) (π' x)) := by
  simp only [refutationOfClauses.gen, refutationOfClauses.pack]
  fun_prop

end Refutations

end PTK

namespace PTK

/-! ### The deduction theorem with several discharged hypotheses

These certificates need the model with `take` and `drop` and the three primitives on sequents
(`PolyTimeSeqPrims`, `ByCases.lean`). -/

section Context

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]
  [PolyTimeSeqPrims U]
  {T : α → Sequent U} {Ds hs : α → List (Sequent U)} {Γ₀ Δ₀ : α → List (Formula U)}
  {ρs : α → Sequent U → Derivation U} {π' : α → Derivation U}

/-- One line of the generator of the deduction theorem with several discharged hypotheses. -/
@[fun_prop] theorem addCtxLineN.gen_polyTime (hΓ₀ : PolyTime Γ₀) (hΔ₀ : PolyTime Δ₀)
    (hDs : PolyTime Ds) (hρ : PolyTime fun p : α × Sequent U => ρs p.1 p.2)
    (hhs : PolyTime hs) (hT : PolyTime T) :
    PolyTime fun x => addCtxLineN (Γ₀ x) (Δ₀ x) (Ds x) (ρs x) (hs x) (T x) := by
  simp only [addCtxLineN]
  fun_prop

/-- Certificate of the generator of the deduction theorem with several discharged
hypotheses. -/
@[fun_prop, blueprint "uni:addctx-gen-n-poly-time"
  (statement := /-- In a model with lists and the primitives on sequents: the generator of the
    deduction theorem with several discharged hypotheses is polynomial-time in
    $\Gamma_0,\Delta_0,\mathbf D,h,\pi$ and in the map $D\mapsto\rho_D$. -/)]
theorem addCtxGenN.gen_polyTime (hΓ₀ : PolyTime Γ₀) (hΔ₀ : PolyTime Δ₀)
    (hDs : PolyTime Ds) (hρ : PolyTime fun p : α × Sequent U => ρs p.1 p.2)
    (hhs : PolyTime hs) (hπ : PolyTime π') :
    PolyTime fun x => addCtxGenN (Γ₀ x) (Δ₀ x) (Ds x) (ρs x) (hs x) (π' x) := by
  simp only [addCtxGenN]
  fun_prop

variable {Cs : α → List (List (Formula U))}

@[fun_prop] theorem orOfHyps.gen_polyTime (hCs : PolyTime Cs) (hhs : PolyTime hs)
    {Γ' Δ' : α → List (Formula U)} (hπ : PolyTime π') :
    PolyTime (fun x => orOfHyps.gen (Cs x) (hs x) (Γ' x) (Δ' x) (π' x)) := by
  simp only [orOfHyps.gen, orOfHyps.pack]
  fun_prop

/-- Certificate of the generator of `Refutation.derives_formulas`: the clause formulas of the
CNF are the discharged hypotheses. -/
@[fun_prop, blueprint "uni:derives-formulas-poly-time"
  (statement := /-- In a model with lists and the primitives on sequents (for the type of
    variables $\{0,\dots,n-1\}$): the generator of the passage from a refutation of a CNF $F$
    to its clause formulas is polynomial-time in $F$ and the lines of the refutation. -/)]
theorem derivesFormulas.gen_polyTime {n : ℕ} [HasCode (Fin n)] [PolyTimeSeqPrims (Fin n)]
    {F : α → CNF n} {π'' : α → Derivation (Fin n)} (hF : PolyTime F) (hπ : PolyTime π'') :
    PolyTime (fun x => derivesFormulas.gen (F x) (π'' x)) := by
  simp only [derivesFormulas.gen, derivesFormulas.pack]
  fun_prop

end Context

end PTK

end TC0SubExp
