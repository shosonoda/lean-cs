import TC0SubExp.Uniform.Reduce.Split
import TC0SubExp.Uniform.Pilot.ProofRestCert
import TC0SubExp.Uniform.Top.AcceptCert
import TC0SubExp.Uniform.Pilot.BridgeFormulaInstance

/-!
# The certificate of the erased clause splitting (stage P2, part RS)

`PTK.ofSplitN_polyTime`: in every model for formulas (`PolyTimeFormulaModel`, whose machine
instance is `Bridge.formulaModel`), the erased generator of clause splitting,
`(G, ρ) ↦ PTK.ofSplitN G ρ`, is polynomial-time as a function of the raw CNF **and** the lines,
with no hypothesis on the data. The same holds for the raw split `RawCNF.splitN` and its number
of variables `RawCNF.splitVarsN`. The forms on the machine are `PTK.ofSplitN_polyTime_bridge`,
`RawCNF.splitN_polyTime_bridge`, `RawCNF.splitVarsN_polyTime_bridge`.

Derived closure lemmas (no new field of the interface):

* `List.dedup` of a list of formulas: a `flatMap` over the suffixes (`List.dedup_eq_flatMap_tails`),
  with the membership test of formulas;
* `List.idxOf` of a formula in a list of formulas: the number of `i < |l|` such that the formula
  is not among the first `i + 1` entries (`List.idxOf_eq_length_filter`);

The chains are written in closed form in `Split.lean` (a level for every proper suffix of the
clause), so no recursion scheme is needed: every certificate is `fun_prop` after unfolding, or one
case distinction on a list.
-/

namespace TC0SubExp

open Formula

/-! ### List lemmas -/

/-- The contribution of a suffix to the list without repetitions: its head, unless the head
occurs again later. -/
@[blueprint "uni:split-n-dedup-step"
  (statement := /-- For a list $(a,r)$: the list $(a)$ if $a\notin r$, and the empty list
    otherwise (empty for the empty list). -/)]
def List.dedupStep {β : Type*} [DecidableEq β] : List β → List β
  | [] => []
  | a :: r => if a ∈ r then [] else [a]

/-- `List.dedup` (which keeps the last occurrence) as a `flatMap` over the suffixes. -/
@[blueprint "uni:split-n-dedup-eq"
  (statement := /-- Removing the repetitions of a list (keeping last occurrences) is the
    concatenation, over the suffixes $(a,r)$ of the list, of $(a)$ if $a\notin r$. -/)]
theorem List.dedup_eq_flatMap_tails {β : Type*} [DecidableEq β] (l : List β) :
    l.dedup = l.tails.flatMap List.dedupStep := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.tails_cons, List.flatMap_cons, ← ih]
    by_cases ha : a ∈ l
    · simp [List.dedupStep, ha, List.dedup_cons_of_mem ha]
    · simp [List.dedupStep, ha, List.dedup_cons_of_notMem ha]

/-- `List.idxOf` as the number of positions before the first occurrence. -/
@[blueprint "uni:split-n-idxof-eq"
  (statement := /-- The position of $a$ in a list $l$ ($|l|$ if $a\notin l$) is the number of
    $i<|l|$ such that $a$ is not among the first $i+1$ entries of $l$. -/)]
theorem List.idxOf_eq_length_filter {β : Type*} [DecidableEq β] (a : β) (l : List β) :
    l.idxOf a = ((List.range l.length).filter fun i => !decide (a ∈ l.take (i + 1))).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hp : ∀ i, (!decide (a ∈ (b :: l).take (i + 1 + 1))) =
        (decide (b ≠ a) && !decide (a ∈ l.take (i + 1))) := by
      intro i
      rw [List.take_succ_cons]
      by_cases hb : b = a
      · simp [hb]
      · simp [hb, Ne.symm hb]
    have hfil : ((List.range l.length).map Nat.succ).filter
        (fun i => !decide (a ∈ (b :: l).take (i + 1))) =
        ((List.range l.length).filter fun i =>
          decide (b ≠ a) && !decide (a ∈ l.take (i + 1))).map Nat.succ := by
      rw [List.filter_map]
      exact congrArg _ (List.filter_congr fun i _ => hp i)
    rw [List.idxOf_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons, hfil]
    by_cases hb : b = a
    · subst hb
      simp
    · simp [hb, Ne.symm hb, ih]

namespace PolyTime

section Lists

variable [PolyTimeFormulaModel] {α β W : Type} [HasCode α] [HasCode β] [HasCode W]

variable [DecidableEq W]

/-- The list of formulas without repetitions (derived from the membership test). -/
@[fun_prop, blueprint "uni:split-n-dedup-poly-time"
  (statement := /-- In a model for formulas: if $x\mapsto l_x$ (a list of formulas) is
    polynomial-time, then so is $x\mapsto l_x$ without repetitions (last occurrences kept): it is
    the concatenation over the suffixes $(a,r)$ of $l_x$ of $a$ if $a\notin r$. -/)]
theorem dedupFormula {l : α → List (Formula W)} (hl : PolyTime l) :
    PolyTime (fun x => (l x).dedup) := by
  have hs : PolyTime fun p : α × List (Formula W) => List.dedupStep p.2 :=
    PolyTime.listCases (F := fun _ t => List.dedupStep t) (d := fun _ => [])
      (f := fun _ a r => if a ∈ r then [] else [a]) (fun _ => rfl) (fun _ _ _ => rfl)
      (PolyTime.snd PolyTime.id') (PolyTime.const _) (by fun_prop)
  have h : PolyTime fun x => (l x).tails.flatMap List.dedupStep :=
    PolyTime.flatMap hs (PolyTime.tails hl)
  exact h.congr fun x => (List.dedup_eq_flatMap_tails (l x)).symm

/-- The position of a formula in a list of formulas (derived from `take` and the membership
test). -/
@[fun_prop, blueprint "uni:split-n-idxof-poly-time"
  (statement := /-- In a model for formulas: the position of a formula $A_x$ in a list of
    formulas $l_x$ ($|l_x|$ if it does not occur) is polynomial-time: it is the number of
    $i<|l_x|$ such that $A_x$ is not among the first $i+1$ entries. -/)]
theorem idxOfFormula {A : α → Formula W} {l : α → List (Formula W)} (hA : PolyTime A)
    (hl : PolyTime l) : PolyTime (fun x => (l x).idxOf (A x)) := by
  have h : PolyTime fun x => ((List.range (l x).length).filter fun i =>
      !decide (A x ∈ (l x).take (i + 1))).length := by
    fun_prop
  exact h.congr fun x => (List.idxOf_eq_length_filter (A x) (l x)).symm

end Lists

end PolyTime

namespace SplitN

/-! ### The literals, the levels and the chains -/

section Generic

variable [PolyTimeFormulaModel] {α W : Type} [HasCode α] [HasCode W]

@[fun_prop, blueprint "uni:split-n-lit-v-poly-time"
  (statement := /-- In a model for formulas, the literal $(x_v,b)$ of a literal $(v,b)$ is
    polynomial-time in its (polynomial-time) data. -/)]
theorem litV_polyTime {a : α → W × Bool} (ha : PolyTime a) :
    PolyTime (fun x => litV (a x)) := by
  simp only [litV]
  fun_prop

@[fun_prop, blueprint "uni:split-n-lit-f-poly-time"
  (statement := /-- In a model for formulas, the formula of a literal whose variable is a formula is
    polynomial-time in its (polynomial-time) data. -/)]
theorem litF_polyTime {p : α → Formula W × Bool} (hp : PolyTime p) :
    PolyTime (fun x => litF (p x)) := by
  simp only [litF]
  fun_prop

@[fun_prop, blueprint "uni:split-n-of-lit-pair-poly-time"
  (statement := /-- In a model for formulas, the formula of a literal is polynomial-time in its
    (polynomial-time) data. -/)]
theorem ofLit_pair_polyTime {l : α → W × Bool} (hl : PolyTime l) :
    PolyTime (fun x => ofLit (l x)) :=
  PTK.ofLit_polyTime (PolyTime.fst hl) (PolyTime.snd hl)

@[fun_prop, blueprint "uni:split-n-of-clause-poly-time"
  (statement := /-- In a model for formulas, the list of the literal formulas of a clause is
    polynomial-time in its (polynomial-time) data. -/)]
theorem ofClause_polyTime {L : α → List (W × Bool)} (hL : PolyTime L) :
    PolyTime (fun x => ofClause (L x)) := by
  simp only [ofClause]
  fun_prop

@[fun_prop, blueprint "uni:split-n-clause-poly-time"
  (statement := /-- In a model for formulas, the disjunction $\bigvee C$ of a clause $C$ is
    polynomial-time in its (polynomial-time) data. -/)]
theorem clause_polyTime {L : α → List (W × Bool)} (hL : PolyTime L) :
    PolyTime (fun x => Formula.clause (L x)) := by
  simp only [Formula.clause, Formula.or]
  fun_prop

@[fun_prop, blueprint "uni:split-n-seq-v-poly-time"
  (statement := /-- In a model for formulas, the sequent of a clause over formula-variables is
    polynomial-time in its (polynomial-time) data. -/)]
theorem seqV_polyTime {C : α → List (Formula W × Bool)} (hC : PolyTime C) :
    PolyTime (fun x => seqV (C x)) := by
  simp only [seqV]
  fun_prop

@[fun_prop, blueprint "uni:split-n-level-clause-poly-time"
  (statement := /-- In a model for formulas, one level of a chain is polynomial-time in its
    (polynomial-time) data. -/)]
theorem levelClause_polyTime {p : α → Formula W × Bool} {L : α → List (W × Bool)}
    (hp : PolyTime p) (hL : PolyTime L) : PolyTime (fun x => levelClause (p x) (L x)) :=
  PolyTime.listCases (F := fun x L => levelClause (p x) L) (d := fun x => [p x])
    (f := fun x a rest => if 2 ≤ rest.length then [p x, litV a, (Formula.clause rest, true)]
      else p x :: (a :: rest).map litV) (fun _ => rfl) (fun _ _ _ => rfl) hL (by fun_prop)
    (by fun_prop)

@[fun_prop, blueprint "uni:split-n-chain-v-poly-time"
  (statement := /-- In a model for formulas, the chain of a literal and a list of literals over
    formula-variables is polynomial-time in its (polynomial-time) data. -/)]
theorem chainV_polyTime {p : α → Formula W × Bool} {L : α → List (W × Bool)}
    (hp : PolyTime p) (hL : PolyTime L) : PolyTime (fun x => chainV (p x) (L x)) := by
  simp only [chainV]
  fun_prop

@[fun_prop, blueprint "uni:split-n-split-g-v-poly-time"
  (statement := /-- In a model for formulas, the split of a clause over formula-variables is
    polynomial-time in its (polynomial-time) data. -/)]
theorem splitGV_polyTime {C : α → List (W × Bool)} (hC : PolyTime C) :
    PolyTime (fun x => splitGV (C x)) :=
  PolyTime.listCases (F := fun _ C => splitGV C) (d := fun _ => [[]])
    (f := fun _ l rest => chainV (litV l) rest) (fun _ => rfl) (fun _ _ _ => rfl) hC
    (PolyTime.const _) (by fun_prop)

@[fun_prop, blueprint "uni:split-n-first-gen-poly-time"
  (statement := /-- In a model for formulas, the generator of the first clause of a level is
    polynomial-time in its (polynomial-time) data. -/)]
theorem firstGen_polyTime {P A : α → Formula W} {Rs : α → List (Formula W)}
    {σ : α → PTK.Derivation W} (hP : PolyTime P) (hA : PolyTime A) (hRs : PolyTime Rs)
    (hσ : PolyTime σ) : PolyTime (fun x => firstGen (P x) (A x) (Rs x) (σ x)) := by
  simp only [firstGen]
  fun_prop

@[fun_prop, blueprint "uni:split-n-level-gen-poly-time"
  (statement := /-- In a model for formulas, the generator of one level of a chain is
    polynomial-time in its (polynomial-time) data. -/)]
theorem levelGen_polyTime {p : α → Formula W × Bool} {σ : α → PTK.Derivation W}
    {L : α → List (W × Bool)} (hp : PolyTime p) (hσ : PolyTime σ) (hL : PolyTime L) :
    PolyTime (fun x => levelGen (p x) (σ x) (L x)) :=
  PolyTime.listCases (F := fun x L => levelGen (p x) (σ x) L) (d := σ)
    (f := fun x a rest => if 2 ≤ rest.length then
      firstGen (litF (p x)) (ofLit a) (ofClause rest) (σ x) else σ x)
    (fun _ => rfl) (fun _ _ _ => rfl) hL hσ (by fun_prop)

variable [DecidableEq W]

@[fun_prop, blueprint "uni:split-n-neg-gen-poly-time"
  (statement := /-- In a model for formulas, the generator of $\Rightarrow\neg\bigvee S,S$ is
    polynomial-time in its (polynomial-time) data. -/)]
theorem negGen_polyTime {Rs : α → List (Formula W)} (hRs : PolyTime Rs) :
    PolyTime (fun x => negGen (Rs x)) := by
  simp only [negGen]
  fun_prop

@[fun_prop, blueprint "uni:split-n-chain-jobs-poly-time"
  (statement := /-- In a model for formulas, the jobs of a chain is polynomial-time in its
    (polynomial-time) data. -/)]
theorem chainJobs_polyTime {p : α → Formula W × Bool} {σ : α → PTK.Derivation W}
    {L : α → List (W × Bool)} (hp : PolyTime p) (hσ : PolyTime σ) (hL : PolyTime L) :
    PolyTime (fun x => chainJobs (p x) (σ x) (L x)) := by
  simp only [chainJobs]
  fun_prop

@[fun_prop, blueprint "uni:split-n-split-jobs-poly-time"
  (statement := /-- In a model for formulas, the jobs of the split of a clause is polynomial-time in
    its (polynomial-time) data. -/)]
theorem splitJobs_polyTime {C : α → List (W × Bool)} (hC : PolyTime C) :
    PolyTime (fun x => splitJobs (C x)) :=
  PolyTime.listCases (F := fun _ C => splitJobs C) (d := fun _ => [(seqV [], PTK.hypLe.gen
      ([] ⟹ []))])
    (f := fun _ l rest => chainJobs (litV l) (PTK.hypLe.gen ([] ⟹ ofClause (l :: rest))) rest)
    (fun _ => rfl) (fun _ _ _ => rfl) hC (PolyTime.const _) (by fun_prop)

end Generic

/-! ### Raw CNFs -/

section Raw

variable [PolyTimeFormulaModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:split-n-split-g-n-poly-time"
  (statement := /-- In a model for formulas, the split of a raw CNF over formula-variables is
    polynomial-time in its (polynomial-time) data. -/)]
theorem splitGN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => splitGN (G x)) := by
  simp only [splitGN]
  fun_prop

@[fun_prop, blueprint "uni:split-n-jobs-n-poly-time"
  (statement := /-- In a model for formulas, the jobs of the split of a raw CNF is polynomial-time
    in its (polynomial-time) data. -/)]
theorem jobsN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => jobsN (G x)) := by
  simp only [jobsN]
  fun_prop

@[fun_prop, blueprint "uni:split-n-occ-vars-n-poly-time"
  (statement := /-- In a model for formulas, the occurring formula-variables of the split of a raw
    CNF is polynomial-time in its (polynomial-time) data. -/)]
theorem occVarsN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => occVarsN (G x)) := by
  simp only [occVarsN, occVars]
  fun_prop

/-- The composed substitution, as a function of the input and the variable. -/
@[fun_prop, blueprint "uni:split-n-split-subst-n-poly-time"
  (statement := /-- In a model for formulas, the composed substitution of clause splitting, as a
    function of the input and the variable is polynomial-time in its (polynomial-time) data. -/)]
theorem splitSubstN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun p : α × ℕ => splitSubstN (G p.1) p.2) := by
  simp only [splitSubstN]
  fun_prop

@[fun_prop, blueprint "uni:split-n-compress-n-poly-time"
  (statement := /-- In a model for formulas, the raw compression of a list of clauses over
    formula-variables is polynomial-time in its (polynomial-time) data. -/)]
theorem compressN_polyTime {R : α → List (List (Formula ℕ × Bool))}
    (hR : PolyTime R) : PolyTime (fun x => compressN (R x)) := by
  simp only [compressN, occVars]
  fun_prop

end Raw

end SplitN

section RawCert

variable [PolyTimeFormulaModel] {α : Type} [HasCode α]

/-- Certificate of the raw split. -/
@[fun_prop, blueprint "uni:split-n-raw-split-poly-time"
  (statement := /-- In a model for formulas: if $x\mapsto G_x$ (a raw CNF) is polynomial-time,
    then so is the raw split of $G_x$. -/)]
theorem RawCNF.splitN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => (G x).splitN) := by
  simp only [RawCNF.splitN]
  fun_prop

/-- Certificate of the number of variables of the raw split. -/
@[fun_prop, blueprint "uni:split-n-raw-split-vars-poly-time"
  (statement := /-- In a model for formulas: if $x\mapsto G_x$ (a raw CNF) is polynomial-time,
    then so is the number of variables of the raw split of $G_x$ (in unary). -/)]
theorem RawCNF.splitVarsN_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime (fun x => (G x).splitVarsN) := by
  simp only [RawCNF.splitVarsN]
  fun_prop

end RawCert

namespace PTK

section Cert

variable [PolyTimeFormulaModel] {α : Type} [HasCode α]

/-- **The certificate of clause splitting, uniform in the formula**: the erased generator is
polynomial-time as a function of the raw CNF and the lines. -/
@[fun_prop, blueprint "uni:of-split-n-poly-time"
  (statement := /-- \emph{Certificate of clause splitting, uniform in the formula.} In a model
    for formulas: if the raw CNF $G_x$ and the list of lines $\rho_x$ (with numbers as
    variables) are polynomial-time functions of the input $x$, then so is the value of the
    erased generator of clause splitting on $G_x$ and $\rho_x$. -/)]
theorem ofSplitN_polyTime {G : α → RawCNF} {ρ : α → Derivation ℕ} (hG : PolyTime G)
    (hρ : PolyTime ρ) : PolyTime (fun x => ofSplitN (G x) (ρ x)) := by
  have h : PolyTime fun x => (SplitN.jobsN (G x)).flatMap Prod.snd ++
      genSubst (SplitN.splitSubstN (G x)) (ρ x) := by
    fun_prop
  exact h.congr fun _ => rfl

end Cert

/-! ### On the machine -/

/-- The erased generator of clause splitting is polynomial-time in the bridge model. -/
@[blueprint "uni:of-split-n-poly-time-bridge"
  (statement := /-- In the bridge model (the machine instance of the model for formulas), the map
    $(G,\rho)\mapsto$ the value of the erased generator of clause splitting is
    polynomial-time. -/)]
theorem ofSplitN_polyTime_bridge :
    PolyTime (fun x : RawCNF × Derivation ℕ => ofSplitN x.1 x.2) := by
  let := Bridge.formulaModel
  exact ofSplitN_polyTime (PolyTime.fst PolyTime.id') (PolyTime.snd PolyTime.id')

end PTK

/-- The raw split is polynomial-time in the bridge model. -/
@[blueprint "uni:split-n-raw-split-poly-time-bridge"
  (statement := /-- In the bridge model, the raw split of a raw CNF is polynomial-time. -/)]
theorem RawCNF.splitN_polyTime_bridge : PolyTime (fun G : RawCNF => G.splitN) := by
  let := Bridge.formulaModel
  exact RawCNF.splitN_polyTime PolyTime.id'

/-- The number of variables of the raw split is polynomial-time in the bridge model. -/
@[blueprint "uni:split-n-raw-split-vars-poly-time-bridge"
  (statement := /-- In the bridge model, the number of variables of the raw split of a raw CNF
    (in unary) is polynomial-time. -/)]
theorem RawCNF.splitVarsN_polyTime_bridge : PolyTime (fun G : RawCNF => G.splitVarsN) := by
  let := Bridge.formulaModel
  exact RawCNF.splitVarsN_polyTime PolyTime.id'

end TC0SubExp
