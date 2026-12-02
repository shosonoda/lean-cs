import TC0SubExp.Defs.PTK

/-!
# Clause formulas and sequents with a context

Definition module for `TC0SubExp.Proof.Branch` (local branching, `lem:branch`).

* `Formula.clause C`: a clause (a list of literals) as **one formula**, the disjunction
  `thr 1 [ℓ₁, …, ℓ_k]` of its literal formulas. A clause of a CNF is used in two ways:
  as the hypothesis sequent `⟹ ℓ₁, …, ℓ_k` (`Clause.toSequent`, the convention of
  `PTK.Refutation`) and as the antecedent formula `Formula.clause C` (the convention of
  `lem:branch`, where a context of clauses is refuted by deriving `Γ ⟹`).
* `CNF.formulas F`: the list of the clause formulas of a CNF.
* `Sequent.addCtx Γ₀ Δ₀ S`: the sequent `S` with the lists `Γ₀`, `Δ₀` appended to its
  antecedent and to its succedent.
* `PTK.Rule.addCtx Γ₀ Δ₀ r`: the instance of the same rule with the side formulas `Γ₀`, `Δ₀`
  added to the contexts of the premises and of the conclusion. For the three initial sequents
  (which have no context) it returns the rule unchanged.
-/

namespace TC0SubExp

universe u

open Formula

namespace Formula

variable {V : Type u}

/-- A clause as one formula: the disjunction `thr 1 [ℓ₁, …, ℓ_k]` of its literal formulas, in
the order of the clause. The empty clause is `thr 1 []` (false). -/
@[blueprint "def:branch-clause"
  (statement := /-- The \emph{clause formula} of a clause $C=(\ell_1,\dots,\ell_k)$ is the
    disjunction $\bigvee C:=T_{k,1}(\ell_1,\dots,\ell_k)$ of its literals ($x_i$ or
    $\neg x_i$), in the order of the clause. It has depth at most $2$ and size at most
    $2k+1$. -/)]
def clause (C : List (V × Bool)) : Formula V := Formula.or (ofClause C)

end Formula

/-- The list of the clause formulas of a CNF. -/
@[blueprint "def:branch-cnf-formulas"
  (statement := /-- The \emph{clause formulas} of a CNF $F$: the list of the disjunctions
    $\bigvee C$ for the clauses $C$ of $F$, in the order of $F$. -/)]
def CNF.formulas {n : ℕ} (F : CNF n) : List (Formula (Fin n)) := F.map Formula.clause

namespace Sequent

variable {V : Type u}

/-- The sequent `S` with the context `Γ₀`, `Δ₀` appended: `Γ, Γ₀ ⟹ Δ, Δ₀` for `S = Γ ⟹ Δ`. -/
@[blueprint "def:branch-addctx"
  (statement := /-- For lists $\Gamma_0,\Delta_0$ of formulas, the sequent
    $\Gamma\Rightarrow\Delta$ \emph{with the context} $(\Gamma_0,\Delta_0)$ is
    $\Gamma,\Gamma_0\Rightarrow\Delta,\Delta_0$ (the lists are appended at the end). -/)]
def addCtx (Γ₀ Δ₀ : List (Formula V)) (S : Sequent V) : Sequent V :=
  S.ante ++ Γ₀ ⟹ S.succ ++ Δ₀

end Sequent

namespace PTK

variable {V : Type u}

/-- The rule instance `r` with the side formulas `Γ₀`, `Δ₀` appended to the contexts `Γ`, `Δ`
of the rule. For the rules with a context its premises and its conclusion are those of `r` with
the context `(Γ₀, Δ₀)` added (`Sequent.addCtx`). The initial sequents have no context and are
returned unchanged. -/
@[blueprint "def:branch-rule-addctx"
  (statement := /-- For an instance $r$ of a rule of PTK with context $\Gamma,\Delta$ (every
    rule except the three initial sequents) and lists $\Gamma_0,\Delta_0$, the instance
    $r[\Gamma_0,\Delta_0]$ of the same rule has the context $\Gamma,\Gamma_0$ and
    $\Delta,\Delta_0$; for the structural rule both the premise and the conclusion get the
    additional formulas. For an initial sequent, $r[\Gamma_0,\Delta_0]:=r$. -/)]
def Rule.addCtx (Γ₀ Δ₀ : List (Formula V)) : Rule V → Rule V
  | .ax A => .ax A
  | .top As => .top As
  | .bot j As h => .bot j As h
  | .struct Γ Δ Γ' Δ' hΓ hΔ =>
    .struct (Γ ++ Γ₀) (Δ ++ Δ₀) (Γ' ++ Γ₀) (Δ' ++ Δ₀)
      (List.append_subset.2
        ⟨List.subset_append_of_subset_left _ hΓ, List.subset_append_right _ _⟩)
      (List.append_subset.2
        ⟨List.subset_append_of_subset_left _ hΔ, List.subset_append_right _ _⟩)
  | .negL A Γ Δ => .negL A (Γ ++ Γ₀) (Δ ++ Δ₀)
  | .negR A Γ Δ => .negR A (Γ ++ Γ₀) (Δ ++ Δ₀)
  | .cut A Γ Δ => .cut A (Γ ++ Γ₀) (Δ ++ Δ₀)
  | .andL As Γ Δ => .andL As (Γ ++ Γ₀) (Δ ++ Δ₀)
  | .andR As Γ Δ => .andR As (Γ ++ Γ₀) (Δ ++ Δ₀)
  | .orL As Γ Δ => .orL As (Γ ++ Γ₀) (Δ ++ Δ₀)
  | .orR As Γ Δ => .orR As (Γ ++ Γ₀) (Δ ++ Δ₀)
  | .thrL j q p Γ Δ => .thrL j q p (Γ ++ Γ₀) (Δ ++ Δ₀)
  | .thrR j q p Γ Δ => .thrR j q p (Γ ++ Γ₀) (Δ ++ Δ₀)

end PTK

end TC0SubExp
