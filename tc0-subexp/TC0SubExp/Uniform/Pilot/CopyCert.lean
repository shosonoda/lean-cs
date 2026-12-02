import TC0SubExp.Uniform.Pilot.Copy
import TC0SubExp.Uniform.Pilot.ComposeCert

/-!
# Certificates of the generators of the copy reduction (pilot U0, part P4)

For the generators of `TC0SubExp/Uniform/Pilot/Copy.lean`: the generator is polynomial-time in
the abstract model if its data are. The interface of part P1 (`Interface.lean`) has no closure
property for substitution; this file adds the one that is needed, in a new class.

## The class `PolyTimeSubstModel`

It extends `PolyTimeListModel` by **one** field:

* `seqSubst`: if `(x, v) ↦ θ x v` is polynomial-time (formula-valued, on pairs of an input and
  a variable) and `x ↦ S x` is polynomial-time (sequent-valued), then `x ↦ (S x).subst (θ x)`
  is polynomial-time. A machine realizes it by one pass over the word of `S x`: every token is
  copied, except that at a variable `v` the machine for `θ` is run on `(x, v)` and its output
  is written in place of the variable. The time is at most the length of the word of `S x`
  times the time of `θ`, and the output has at most that length times the length of the longest
  `θ x v`.

Everything else that the generators of this file use is **derived** in `PolyTimeListModel`:

* `PolyTime.filter`: `l.filter p = l.flatMap fun i => bif p i then [i] else []`;
* `PolyTime.decide_mem_derivation`: the test `S ∈ π` on a list of lines, from the truncation
  `PTK.Derivation.upTo` (the one equality test of the interface): `S ∈ π` iff the truncation
  of `π ++ [S]` after the first `S` has at most as many lines as `π`.

## The certificates

`genSubst`, `rename.gen`, `dischargeList.gen` for arbitrary encoded variable types;
`ofEquate.gen` and `ofCopy.gen` for fixed numbers of variables, relative to the certificates of
the data (the map of variables as a function of the input and the variable; the list of
links). All are proved by the standard tactic `gen_cert` (after the unfolding, `fun_prop`).

The generator of `PTK.Refutation.of_copy` takes a CNF `G` and lines over the variables
`Fin G.numLits`: the type of the lines depends on the input. The interface speaks about
functions between fixed types, so the certificate `ofCopy.gen_polyTime` is stated for a fixed
`G` (its content is the dependence on the lines). See the notes of part P4 for what the
dependent form needs.
-/

namespace TC0SubExp

open Formula

/-! ### A list lemma: membership from truncation -/

/-- The truncation of `π ++ [S]` after the first `S` is longer than `π` iff `S` is not a line
of `π`. -/
theorem PTK.Derivation.length_upTo_concat_lt_iff {W : Type*} [DecidableEq (Sequent W)]
    (S : Sequent W) (π : PTK.Derivation W) :
    (PTK.Derivation.upTo S (π ++ [S])).length < π.length + 1 ↔ S ∈ π := by
  induction π with
  | nil => simp [PTK.Derivation.upTo]
  | cons T π ih =>
    by_cases hT : T = S
    · simp [PTK.Derivation.upTo, hT]
    · have hT' : ¬ S = T := fun h => hT h.symm
      rw [Nat.lt_succ_iff] at ih
      simp [PTK.Derivation.upTo, hT, hT', ih]

/-! ### The extension of the interface: substitution -/

/-- A model of polynomial-time computation with lists in which substitution into a sequent is
polynomial-time. -/
@[blueprint "uni:poly-time-subst-model"
  (statement := /-- A \emph{model of polynomial-time computation with substitution} is a model
    with lists whose predicate is also closed under substitution into a sequent: if
    $(x,v)\mapsto\theta_x(v)$ (a formula for every input $x$ and variable $v$) and
    $x\mapsto S_x$ (a sequent) are polynomial-time, then so is $x\mapsto S_x\theta_x$. -/)]
class PolyTimeSubstModel extends PolyTimeListModel where
  /-- Substitution into a sequent; the substitution may depend on the input. -/
  seqSubst : ∀ {α V W : Type} {a : Code α} {v : Code V} {w : Code W} {θ : α → V → Formula W}
    {S : α → Sequent V}, P (codeProd a v) (codeFormula w) (fun p => θ p.1 p.2) →
      P a (codeSequent v) S → P a (codeSequent w) (fun x => (S x).subst (θ x))

namespace PolyTime

section Lists

variable [PolyTimeListModel] {α β W : Type} [HasCode α] [HasCode β] [HasCode W]

/-- `List.filter` with a test that may depend on the input (derived: a `flatMap` over the
list with a case distinction). -/
@[fun_prop, blueprint "uni:poly-time-filter"
  (statement := /-- In a model with lists: if $(x,i)\mapsto p_x(i)$ (a Boolean) and
    $x\mapsto l_x$ (a list) are polynomial-time, then so is the map from $x$ to the list of the
    $i\in l_x$ with $p_x(i)$ true. -/)]
theorem filter {p : α → β → Bool} {l : α → List β}
    (hp : PolyTime fun q : α × β => p q.1 q.2) (hl : PolyTime l) :
    PolyTime (fun x => (l x).filter (p x)) := by
  have h : PolyTime (fun x => (l x).flatMap fun i => bif p x i then [i] else []) := by fun_prop
  refine h.congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons i r ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases p x i <;> rfl

/-- The test whether a sequent is a line of a list of lines (derived from the truncation
`PTK.Derivation.upTo`). -/
@[fun_prop, blueprint "uni:poly-time-mem-derivation"
  (statement := /-- In a model with lists: if $x\mapsto S_x$ (a sequent) and $x\mapsto\pi_x$ (a
    list of lines) are polynomial-time, then so is the truth value of $S_x\in\pi_x$. -/)]
theorem decide_mem_derivation [DecidableEq (Sequent W)] {S : α → Sequent W}
    {π : α → PTK.Derivation W} (hS : PolyTime S) (hπ : PolyTime π) :
    PolyTime (fun x => decide (S x ∈ π x)) := by
  have h : PolyTime (fun x => decide
      ((PTK.Derivation.upTo (S x) (π x ++ [S x])).length < (π x).length + 1)) := by fun_prop
  refine h.congr fun x => ?_
  rw [decide_eq_decide]
  exact PTK.Derivation.length_upTo_concat_lt_iff (S x) (π x)

end Lists

section Subst

variable [PolyTimeSubstModel] {α V W : Type} [HasCode α] [HasCode V] [HasCode W]

@[fun_prop] theorem seqSubst {θ : α → V → Formula W} {S : α → Sequent V}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hS : PolyTime S) :
    PolyTime (fun x => (S x).subst (θ x)) := PolyTimeSubstModel.seqSubst hθ hS

end Subst

end PolyTime

namespace PTK

/-! ### Substitution and renaming -/

section Subst

variable [PolyTimeSubstModel] {α V W : Type} [HasCode α] [HasCode V] [HasCode W]
  {π : α → Derivation V}

/-- Certificate of the generator of the substitution theorem. -/
@[fun_prop] theorem genSubst_polyTime {θ : α → V → Formula W}
    (hθ : PolyTime fun p : α × V => θ p.1 p.2) (hπ : PolyTime π) :
    PolyTime (fun x => genSubst (θ x) (π x)) := by
  simp only [genSubst]
  fun_prop

@[fun_prop] theorem rename.gen_polyTime {f : α → V → W}
    (hf : PolyTime fun p : α × V => f p.1 p.2) (hπ : PolyTime π) :
    PolyTime (fun x => rename.gen (f x) (π x)) := by
  gen_cert [rename.gen, rename.pack]

end Subst

/-! ### Discharging hypotheses -/

section Discharge

variable [PolyTimeListModel] {α ι W : Type} [HasCode α] [HasCode ι] [HasCode W]
  [DecidableEq (Sequent W)]

@[fun_prop] theorem dischargeList.gen_polyTime {l : α → List ι} {f : α → ι → Sequent W}
    {σ : α → ι → Derivation W} {π : α → Derivation W} (hl : PolyTime l)
    (hf : PolyTime fun p : α × ι => f p.1 p.2) (hσ : PolyTime fun p : α × ι => σ p.1 p.2)
    (hπ : PolyTime π) :
    PolyTime (fun x => dischargeList.gen (l x) (f x) (σ x) (π x)) := by
  gen_cert [dischargeList.gen, dischargeList.pack]

end Discharge

/-! ### Identification of variables and the copy reduction -/

section Equate

variable [PolyTimeSubstModel] {α : Type} [HasCode α] {m n : ℕ} [HasCode (Fin m)]
  [HasCode (Fin n)]

/-- Certificate of the generator of the identification of variables, relative to the
certificates of the data: the map of variables (as a function of the input and the variable)
and its list of links. -/
@[fun_prop, blueprint "uni:of-equate-poly-time"
  (statement := /-- In a model of polynomial-time computation with substitution: if the map
    $(x,p)\mapsto f_x(p)$ of variables, the list of the links of $f_x$ and the list of lines
    $\pi_x$ are polynomial-time functions of the input $x$, then so is the value of the
    generator of the identification of variables on $f_x$ and $\pi_x$. -/)]
theorem ofEquate.gen_polyTime {f : α → Fin m → Fin n} {π : α → Derivation (Fin m)}
    (hf : PolyTime fun p : α × Fin m => f p.1 p.2)
    (hlinks : PolyTime fun x => CNF.pathLinks (f x)) (hπ : PolyTime π) :
    PolyTime (fun x => ofEquate.gen (f x) (π x)) := by
  gen_cert [ofEquate.gen, ofEquate.pack]

end Equate

section Copy

variable [PolyTimeSubstModel] {α : Type} [HasCode α] {n : ℕ} (G : CNF n)
  [HasCode (Fin G.numLits)] [HasCode (Fin n)]

/-- Certificate of the generator of the copy reduction for a fixed CNF `G`, as a function of
the lines of the refutation of `G.copy`. -/
@[fun_prop] theorem ofCopy.gen_polyTime {π : α → Derivation (Fin G.numLits)}
    (hocc : PolyTime G.occVar) (hπ : PolyTime π) :
    PolyTime (fun x => ofCopy.gen G (π x)) := by
  gen_cert [ofCopy.gen, ofCopy.pack]

end Copy

end PTK

end TC0SubExp
