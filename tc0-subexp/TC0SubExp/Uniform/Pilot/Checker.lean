import TC0SubExp.Defs.PTK

/-!
# A Boolean checker for PTK derivations (pilot U0 of the uniformity theorem, part P2)

`PTK.check hyps π : Bool` decides, for a list `hyps` of hypothesis sequents and a list of lines
`π` over variables with decidable equality, whether every line of `π` is a hypothesis or
follows by one rule of PTK from earlier lines. It is **sound**
(`PTK.isDerivation_of_check`: `check hyps π = true → IsDerivation {H | H ∈ hyps} π`); it covers
all thirteen rules of the system.

## How a line is justified

A line `S` at position `i` is accepted if it is in `hyps`, or if one of the following finds a
rule instance `r` with `r.conclusion = S` and all premises among the earlier lines:

* `ruleCandidates S`: the instances whose conclusion can be `S` with the principal formula in
  front (initial sequents, the negation rules, conjunction, disjunction and threshold rules on
  the first formula of the antecedent or of the succedent);
* `structOk`: an earlier line whose antecedent and succedent are included in those of `S`
  (structural rule: weakening, exchange, contraction);
* `cutCandidates`: a cut on a formula `A` taken from an earlier line `Γ ⟹ A, Δ`.

Every candidate is tested by `ruleOk` (the conclusion is `S`; the premises are earlier lines),
so the soundness proof does not depend on how the candidates are produced.

The earlier lines are kept in a list, the most recent first, and a premise is searched from
the most recent line. The cost is quadratic in the number of lines in the worst case (a list
scan for each premise); this is a checker for experiments, not an efficient one.
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} [DecidableEq V]

/-- The rule instances, other than structural rules and cuts, whose conclusion can be the
sequent `S` (the principal formula is the first formula of its side). -/
def ruleCandidates : Sequent V → List (Rule V)
  | ⟨Γ, Δ⟩ =>
    (match Γ, Δ with
      | [A], [_] => [Rule.ax A]
      | _, _ => []) ++
    (match Γ, Δ with
      | [], [thr _ As] => [Rule.top As]
      | _, _ => []) ++
    (match Γ, Δ with
      | [thr j As], [] => if h : As.length < j then [Rule.bot j As h] else []
      | _, _ => []) ++
    (match Γ with
      | neg A :: Γ' => [Rule.negL A Γ' Δ]
      | thr j As :: Γ' => [Rule.andL As Γ' Δ, Rule.orL As Γ' Δ] ++
          (match j, As with
            | j' + 1, q :: p => [Rule.thrL j' q p Γ' Δ]
            | _, _ => [])
      | _ => []) ++
    (match Δ with
      | neg A :: Δ' => [Rule.negR A Γ Δ']
      | thr j As :: Δ' => [Rule.andR As Γ Δ', Rule.orR As Γ Δ'] ++
          (match j, As with
            | j' + 1, q :: p => [Rule.thrR j' q p Γ Δ']
            | _, _ => [])
      | _ => [])

/-- The cuts that can conclude `S`: one for each earlier line `S.ante ⟹ A, S.succ`. -/
def cutCandidates (prev : List (Sequent V)) (S : Sequent V) : List (Rule V) :=
  prev.filterMap fun P =>
    match P.succ with
    | A :: Δ' => if P.ante = S.ante ∧ Δ' = S.succ then some (Rule.cut A S.ante S.succ) else none
    | [] => none

/-- The rule instance `r` concludes `S` and all its premises are in `prev`. -/
def ruleOk (prev : List (Sequent V)) (S : Sequent V) (r : Rule V) : Bool :=
  decide (r.conclusion = S) && r.premises.all fun P => decide (P ∈ prev)

/-- Some sequent of `prev` gives `S` by the structural rule. -/
def structOk (prev : List (Sequent V)) (S : Sequent V) : Bool :=
  prev.any fun P =>
    (P.ante.all fun A => decide (A ∈ S.ante)) && P.succ.all fun A => decide (A ∈ S.succ)

/-- A cheap necessary condition for the fast path: the rule instance has no premise, or its
last premise is the first sequent of `prev` (the most recent line). -/
def lastPremiseFirst (prev : List (Sequent V)) (r : Rule V) : Bool :=
  match r.premises.getLast?, prev with
  | none, _ => true
  | some P, Q :: _ => decide (P = Q)
  | some _, [] => false

/-- The sequent `S` follows by one rule from sequents of `prev` (a sound test). The cheap tests
come first: the structural rule from the first sequent of `prev`; the rules determined by the
first formulas of `S` whose last premise is the first sequent of `prev`; a repetition of a
sequent of `prev`. Then the general tests: cuts, the rules determined by the first formulas of
`S`, the structural rule from any sequent of `prev`. -/
@[blueprint "uni:check-step"
  (statement := /-- The Boolean $\mathrm{checkStep}(L,S)$ for a list $L$ of sequents and a
    sequent $S$: it is true if a rule instance with conclusion $S$ and all premises in $L$ is
    found among the candidates (the instances determined by the first formula of the antecedent
    or of the succedent of $S$; the structural rule from a sequent of $L$; a cut on the first
    succedent formula of a sequent of $L$). -/)]
def checkStep (prev : List (Sequent V)) (S : Sequent V) : Bool :=
  structOk (prev.take 1) S ||
    (ruleCandidates S).any (fun r => lastPremiseFirst prev r && ruleOk prev S r) ||
    decide (S ∈ prev) || (cutCandidates prev S).any (ruleOk prev S) ||
    (ruleCandidates S).any (ruleOk prev S) || structOk prev S

theorem step_of_ruleOk {prev : List (Sequent V)} {S : Sequent V} {r : Rule V}
    (h : ruleOk prev S r = true) : Step prev S := by
  simp only [ruleOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨r, h.1, h.2⟩

theorem step_of_structOk {prev : List (Sequent V)} {S : Sequent V}
    (h : structOk prev S = true) : Step prev S := by
  simp only [structOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨P, hP, h1, h2⟩ := h
  refine ⟨.struct P.ante P.succ S.ante S.succ (fun A hA => h1 A hA) (fun A hA => h2 A hA), rfl,
    fun Q hQ => ?_⟩
  simp only [Rule.premises, List.mem_singleton] at hQ
  subst hQ
  exact hP

@[blueprint "uni:step-of-check-step"
  (statement := /-- If $\mathrm{checkStep}(L,S)$ is true, then $S$ follows by one rule of PTK
    from sequents of $L$. -/)]
theorem step_of_checkStep {prev : List (Sequent V)} {S : Sequent V}
    (h : checkStep prev S = true) : Step prev S := by
  simp only [checkStep, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.and_eq_true] at h
  rcases h with ((((h | ⟨r, -, -, hr⟩) | h) | ⟨r, -, hr⟩) | ⟨r, -, hr⟩) | h
  · exact (step_of_structOk h).mono (List.take_subset 1 prev)
  · exact step_of_ruleOk hr
  · exact ⟨.struct S.ante S.succ S.ante S.succ (List.Subset.refl _) (List.Subset.refl _), rfl,
      fun Q hQ => by
        simp only [Rule.premises, List.mem_singleton] at hQ
        subst hQ
        exact h⟩
  · exact step_of_ruleOk hr
  · exact step_of_ruleOk hr
  · exact step_of_structOk h

/-- The lines `rest` are checked one after the other; `prev` are the lines before them, the
most recent first. -/
def checkFrom (hyps : List (Sequent V)) : List (Sequent V) → List (Sequent V) → Bool
  | _, [] => true
  | prev, S :: rest =>
    (decide (S ∈ hyps) || checkStep prev S) && checkFrom hyps (S :: prev) rest

/-- The Boolean checker: every line of `π` is in `hyps` or follows by one rule from earlier
lines. -/
@[blueprint "uni:check"
  (statement := /-- The Boolean $\mathrm{check}(H,\pi)$ for a list $H$ of sequents and a list
    of lines $\pi=(S_0,\dots,S_{t-1})$ over variables with decidable equality: it is true if
    for every $i<t$ the line $S_i$ belongs to $H$ or
    $\mathrm{checkStep}((S_{i-1},\dots,S_0),S_i)$ is true. -/)]
def check (hyps : List (Sequent V)) (π : Derivation V) : Bool :=
  checkFrom hyps [] π

theorem isDerivation_of_checkFrom {hyps : List (Sequent V)} :
    ∀ (rest prev : List (Sequent V)), IsDerivation {H | H ∈ hyps} prev.reverse →
      checkFrom hyps prev rest = true → IsDerivation {H | H ∈ hyps} (prev.reverse ++ rest)
  | [], prev, hprev, _ => by simpa using hprev
  | S :: rest, prev, hprev, h => by
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hS : S ∈ {H | H ∈ hyps} ∨ Step prev.reverse S :=
      h.1.imp id fun h1 => (step_of_checkStep h1).mono fun P hP => List.mem_reverse.2 hP
    have := isDerivation_of_checkFrom rest (S :: prev)
      (by simpa using hprev.concat hS) h.2
    simpa using this

/-- Soundness of the checker. -/
@[blueprint "uni:is-derivation-of-check"
  (statement := /-- \emph{Soundness of the checker.} If $\mathrm{check}(H,\pi)$ is true, then
    $\pi$ is a PTK derivation from the set of the sequents of $H$. -/)]
theorem isDerivation_of_check {hyps : List (Sequent V)} {π : Derivation V}
    (h : check hyps π = true) : IsDerivation {H | H ∈ hyps} π := by
  simpa using isDerivation_of_checkFrom π [] isDerivation_nil h

end PTK

end TC0SubExp
