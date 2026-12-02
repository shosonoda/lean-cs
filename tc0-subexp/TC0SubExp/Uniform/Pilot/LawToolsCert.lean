import TC0SubExp.Uniform.Pilot.CopyUniformCert
import TC0SubExp.Uniform.Pilot.LawStep
import TC0SubExp.Uniform.Pilot.ThresholdCert

/-!
# Certificates of the generators of the law tools (pilot U0, part P2)

The generators of `LawTools.lean` and `LawStep.lean` are polynomial-time in every model that
has, in addition to the closure properties of part P1, `List.take` and `List.drop` with a
unary index (`PolyTimeLawModel`; two new fields in a class that extends `PolyTimeListModel`).

* Derived closure properties: `List.flatten`, `List.headD`, `List.tail`.
* `PolyTime.subst_const`: the substitution `x ↦ A.subst (θ x)` into a **constant** template
  `A` is polynomial-time if every `x ↦ θ x v` is (a mutual induction on the template; no
  encoding of the variables of the template is needed). This is what makes the certificate of
  a step from an abstract law independent of the generator of the small-tautology lemma: the
  derivation of the abstract law is a constant.
* `invariantGen_polyTime` (the unrolled induction: the family of the steps is given as a
  function `σ : α → ℕ → _` with `(x, i) ↦ σ x i` polynomial-time, the index in unary),
  `stepOfAbstract.gen_polyTime`, and the list forms of `Law.Realized.apply` and
  `Law.Realized.subst`.

Not certified here: the two recursive generators `cutList.gen` and `negRList.gen` of
`LawStep.lean` (and with them `Law.validGen` on a law that depends on the input). They are
recursions with an accumulator, not of the two forms of `Interface.lean`; a closed form is in
the notes. The law of the pilot uses abstract laws that are constants, so it does not need
them.
-/

namespace TC0SubExp

open Formula ArithImpl

/-- A model of polynomial-time computation with lists and with the prefix and the suffix of a
list at a unary index. -/
@[blueprint "uni:poly-time-law-model"
  (statement := /-- A \emph{model of polynomial-time computation for the law tools} is a model
    with lists whose predicate is also closed under taking the first $n$ elements and under
    removing the first $n$ elements of a list ($n$ in unary). -/)]
class PolyTimeLawModel extends PolyTimeListModel where
  /-- The first `n` elements of a list (`n` in unary). -/
  take : ∀ {α β : Type} {a : Code α} {b : Code β} {n : α → ℕ} {l : α → List β},
    P a codeNat n → P a (codeList b) l → P a (codeList b) (fun x => (l x).take (n x))
  /-- The list without its first `n` elements (`n` in unary). -/
  drop : ∀ {α β : Type} {a : Code α} {b : Code β} {n : α → ℕ} {l : α → List β},
    P a codeNat n → P a (codeList b) l → P a (codeList b) (fun x => (l x).drop (n x))

section

variable [PolyTimeLawModel] {α β γ W U : Type} [HasCode α] [HasCode β] [HasCode γ] [HasCode W]

namespace PolyTime

@[fun_prop] theorem take {n : α → ℕ} {l : α → List β} (hn : PolyTime n) (hl : PolyTime l) :
    PolyTime (fun x => (l x).take (n x)) := PolyTimeLawModel.take hn hl

/-- `List.drop` for the interface `PolyTimeLawModel` (argument order: the number first; see
`PolyTime.drop` of `CopyUniformCert.lean` for the derived version in `PolyTimeListModel`). -/
@[fun_prop] theorem dropLaw {n : α → ℕ} {l : α → List β} (hn : PolyTime n) (hl : PolyTime l) :
    PolyTime (fun x => (l x).drop (n x)) := PolyTimeLawModel.drop hn hl

@[fun_prop] theorem tail {l : α → List β} (hl : PolyTime l) : PolyTime (fun x => (l x).tail) :=
  PolyTime.listCases (F := fun _ l => l.tail) (d := fun _ => []) (f := fun _ _ r => r)
    (fun _ => rfl) (fun _ _ _ => rfl) hl (by fun_prop) (by fun_prop)

/-- A doubled unary number (the interface has addition, not multiplication). -/
@[fun_prop] theorem two_mul {n : α → ℕ} (hn : PolyTime n) : PolyTime (fun x => 2 * n x) := by
  have h : PolyTime (fun x => n x + n x) := by fun_prop
  exact h.congr fun x => (Nat.two_mul _).symm

/-! ### Substitution into a constant template -/

mutual

/-- Substitution into a constant formula. -/
theorem subst_const {θ : α → U → Formula W} (hθ : ∀ v, PolyTime fun x => θ x v) :
    ∀ A : Formula U, PolyTime (fun x => A.subst (θ x))
  | .var v => by simpa only [Formula.subst] using hθ v
  | .neg A => by simpa only [Formula.subst] using PolyTime.neg (subst_const hθ A)
  | .thr j As => by
    simpa only [Formula.subst] using PolyTime.thr (PolyTime.const j) (substList_const hθ As)

/-- Substitution into a constant list of formulas. -/
theorem substList_const {θ : α → U → Formula W} (hθ : ∀ v, PolyTime fun x => θ x v) :
    ∀ As : List (Formula U), PolyTime (fun x => Formula.substList (θ x) As)
  | [] => by simpa only [Formula.substList] using PolyTime.const (α := α) ([] : List (Formula W))
  | A :: As => by
    simpa only [Formula.substList] using PolyTime.cons (subst_const hθ A) (substList_const hθ As)

end

/-- Substitution into a constant list of lines. -/
theorem substDerivation_const {θ : α → U → Formula W} (hθ : ∀ v, PolyTime fun x => θ x v) :
    ∀ π : PTK.Derivation U, PolyTime (fun x => π.map (Sequent.subst (θ x)))
  | [] => PolyTime.const _
  | S :: π => by
    have h1 := substList_const hθ S.ante
    have h2 := substList_const hθ S.succ
    have h3 := substDerivation_const hθ π
    have h : PolyTime (fun x => (Formula.substList (θ x) S.ante ⟹ Formula.substList (θ x) S.succ)
        :: π.map (Sequent.subst (θ x))) := by fun_prop
    exact h.congr fun x => by simp [Sequent.subst, Formula.substList_eq_map]

/-- Substitution into a constant list of derivations (the generator of `Law.Realized.subst` on
a constant law). -/
@[blueprint "uni:poly-time-subst-const"
  (statement := /-- Let $D$ be a fixed list of lists of lines over variables $U$ and let
    $\theta_x\colon U\to\mathrm{Formula}(W)$ depend on the input $x$ so that
    $x\mapsto\theta_x(v)$ is polynomial-time for every $v$. Then $x\mapsto D\theta_x$ (the
    substitution applied to every line) is polynomial-time. No encoding of $U$ is needed. -/)]
theorem substEach_const {θ : α → U → Formula W} (hθ : ∀ v, PolyTime fun x => θ x v) :
    ∀ D : List (PTK.Derivation U),
      PolyTime (fun x => D.map (List.map (Sequent.subst (θ x))))
  | [] => PolyTime.const _
  | π :: D => by
    have h1 := substDerivation_const hθ π
    have h2 := substEach_const hθ D
    have h : PolyTime (fun x => π.map (Sequent.subst (θ x)) ::
        D.map (List.map (Sequent.subst (θ x)))) := by fun_prop
    exact h.congr fun x => by simp

end PolyTime

/-! ### The generators of `LawTools.lean` and `LawStep.lean` -/

namespace PTK

/-- Certificate of `RealizesEach.of_hyps`: one line per sequent. -/
@[fun_prop] theorem map_hypLe_gen_polyTime {Ps : α → List (Sequent W)} (hPs : PolyTime Ps) :
    PolyTime (fun x => (Ps x).map hypLe.gen) :=
  PolyTime.map (f := fun _ S => hypLe.gen S) (by fun_prop) hPs

/-- Certificate of `RealizesEach.chain_all` and `Law.Realized.apply`: a common prefix in front
of every member. -/
@[fun_prop] theorem map_append_left_polyTime {β₀ : α → Derivation W}
    {πs : α → List (Derivation W)} (hβ : PolyTime β₀) (hπs : PolyTime πs) :
    PolyTime (fun x => (πs x).map (β₀ x ++ ·)) :=
  PolyTime.map (f := fun x π => β₀ x ++ π) (by fun_prop) hπs

/-- Certificate of the generator of the unrolled induction. The family of the steps is a
function of the input and of a unary index. -/
@[fun_prop, blueprint "uni:invariant-gen-poly-time"
  (statement := /-- The generator of an unrolled induction is polynomial-time, if the
    derivations of the base, of the conclusions and the number $n$ of steps (in unary) are
    polynomial-time functions of the input $x$ and the derivations of step $i$ are a
    polynomial-time function of $(x,i)$, $i$ in unary. -/)]
theorem invariantGen_polyTime {π₀ πQ : α → List (Derivation W)}
    {σ : α → ℕ → List (Derivation W)} {n : α → ℕ} (hπ₀ : PolyTime π₀)
    (hσ : PolyTime fun p : α × ℕ => σ p.1 p.2) (hn : PolyTime n) (hπQ : PolyTime πQ) :
    PolyTime (fun x => invariantGen (π₀ x) (σ x) (n x) (πQ x)) := by
  have h1 : PolyTime (fun p : α × ℕ => (σ p.1 p.2).flatten) := hσ.flatten
  have h2 : PolyTime (fun x => (List.range (n x)).flatMap fun i => (σ x i).flatten) :=
    PolyTime.flatMap (f := fun x i => (σ x i).flatten) h1 (by fun_prop)
  have h3 : PolyTime (fun x => (π₀ x).flatten ++
      (List.range (n x)).flatMap fun i => (σ x i).flatten) := by fun_prop
  exact map_append_left_polyTime h3 hπQ

/-- Certificate of a step from an abstract law. The derivations of the abstract law are a
constant, so nothing is assumed about the generator `τ` of the small-tautology lemma. -/
@[blueprint "uni:step-of-abstract-poly-time"
  (statement := /-- The generator of a step from an abstract law $L_a$ is a polynomial-time
    function of the input $x$, if the substituted formulas $x\mapsto\theta_x(v)$ (for each of
    the $q$ atoms $v$) and the derivations of the hypotheses are. Nothing is assumed about the
    generator of the small-tautology lemma: the derivations of $L_a$ do not depend on
    $x$. -/)]
theorem stepOfAbstract.gen_polyTime (τ : TautFam) {q : ℕ} (La : Law (Fin q))
    {θ : α → Fin q → Formula W} {πsH : α → List (Derivation W)}
    (hθ : ∀ v, PolyTime fun x => θ x v) (hH : PolyTime πsH) :
    PolyTime (fun x => stepOfAbstract.gen τ La (θ x) (πsH x)) := by
  simp only [stepOfAbstract.gen_eq]
  exact map_append_left_polyTime hH.flatten
    (PolyTime.substEach_const hθ (La.validGen (τ q) (List.finRange q)))

end PTK

end

end TC0SubExp
