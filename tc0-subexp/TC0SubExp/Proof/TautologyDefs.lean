import TC0SubExp.Defs.PTK

/-!
# Validity of sequents

Definition module for `TC0SubExp.Proof.Tautology` (the small-tautology lemma): a sequent is
*valid* if it is true under every assignment of its variables.

* `Sequent.Valid S`: `S.eval σ = true` for every `σ : V → Bool`.

The variables of a formula (`Formula.vars`, `Formula.varsList`) are defined in
`TC0SubExp.Proof.Threshold`.
-/

namespace TC0SubExp

universe u

namespace Sequent

variable {V : Type u}

/-- A sequent `Γ ⟹ Δ` is valid if it is true under every assignment: whenever all formulas of
`Γ` are true, some formula of `Δ` is true. -/
@[blueprint "def:taut-valid"
  (statement := /-- A sequent $\Gamma\Rightarrow\Delta$ is \emph{valid} if it is true under
    every assignment $\sigma\colon V\to\{0,1\}$: whenever all formulas of $\Gamma$ are true
    under $\sigma$, some formula of $\Delta$ is true under $\sigma$. -/)]
def Valid (S : Sequent V) : Prop := ∀ σ : V → Bool, S.eval σ = true

end Sequent

end TC0SubExp
