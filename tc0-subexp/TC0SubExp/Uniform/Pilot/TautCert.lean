import TC0SubExp.Uniform.Pilot.Taut
import TC0SubExp.Uniform.Pilot.ThresholdCert

/-!
# Certificates for the composition steps of the tautology generator (stage U1a, part B)

The generators of `TautEval.lean` and `Taut.lean` that are packs (plain compositions) are
polynomial-time functions of their data in every `PolyTimeListModel`: the four cons rules, the
six cases of the evaluation of a threshold, the case split on a formula. Each certificate is
the standard tactic `gen_cert` (one line).

**Not certified here**: the
recursions `evalThr.gen`, `evalGen`, `caseSplit.gen` and the generator `tautGen` on
input-dependent sequents. They need closure properties that the model classes of the pilot do
not have (the truth value of an input formula under a fixed assignment, a recursion on the
tree of an input formula). In the law layer the tautology generator is applied to constant
sequents only, where no certificate is needed (`stepOfAbstract.gen_polyTime` assumes nothing
about it).
-/

namespace TC0SubExp

open Formula

namespace PTK

variable [PolyTimeListModel] {α W : Type} [HasCode α] [HasCode W]
  {A : α → Formula W} {As Γ Δ Λ : α → List (Formula W)} {π₁ π₂ πA : α → Derivation W}
  {i j : α → ℕ}

/-! ### Cons rules -/

@[fun_prop] theorem thrConsLeft.gen_polyTime (hA : PolyTime A) (hAs : PolyTime As)
    (hj : PolyTime j) : PolyTime (fun x => thrConsLeft.gen (A x) (As x) (j x)) := by
  gen_cert [thrConsLeft.gen, thrConsLeft.pack]

@[fun_prop] theorem thrConsPred.gen_polyTime [DecidableEq W] (hA : PolyTime A)
    (hAs : PolyTime As) (hj : PolyTime j) :
    PolyTime (fun x => thrConsPred.gen (A x) (As x) (j x)) := by
  gen_cert [thrConsPred.gen, thrConsPred.pack]

@[fun_prop] theorem thrConsIntro.gen_polyTime (hA : PolyTime A) (hAs : PolyTime As)
    (hj : PolyTime j) : PolyTime (fun x => thrConsIntro.gen (A x) (As x) (j x)) := by
  gen_cert [thrConsIntro.gen, thrConsIntro.pack]

@[fun_prop] theorem thrConsWeaken.gen_polyTime [DecidableEq W] (hA : PolyTime A)
    (hAs : PolyTime As) (hj : PolyTime j) :
    PolyTime (fun x => thrConsWeaken.gen (A x) (As x) (j x)) := by
  gen_cert [thrConsWeaken.gen, thrConsWeaken.pack]

/-! ### The cases of the evaluation of a threshold -/

@[fun_prop] theorem evalThrZero.gen_polyTime (hΛ : PolyTime Λ) (hAs : PolyTime As) :
    PolyTime (fun x => evalThrZero.gen (Λ x) (As x)) := by
  gen_cert [evalThrZero.gen, evalThrZero.pack]

@[fun_prop] theorem evalThrLt.gen_polyTime (hΛ : PolyTime Λ) (hAs : PolyTime As)
    (hj : PolyTime j) : PolyTime (fun x => evalThrLt.gen (Λ x) (As x) (j x)) := by
  gen_cert [evalThrLt.gen, evalThrLt.pack]

@[fun_prop] theorem evalThrPosTrue.gen_polyTime (hΛ : PolyTime Λ) (hA : PolyTime A)
    (hAs : PolyTime As) (hi : PolyTime i) (hπ₁ : PolyTime π₁) (hπA : PolyTime πA) :
    PolyTime (fun x => evalThrPosTrue.gen (Λ x) (A x) (As x) (i x) (π₁ x) (πA x)) := by
  gen_cert [evalThrPosTrue.gen, evalThrPosTrue.pack]

@[fun_prop] theorem evalThrPosFalse.gen_polyTime [DecidableEq W] (hΛ : PolyTime Λ)
    (hA : PolyTime A) (hAs : PolyTime As) (hi : PolyTime i) (hπ₁ : PolyTime π₁) :
    PolyTime (fun x => evalThrPosFalse.gen (Λ x) (A x) (As x) (i x) (π₁ x)) := by
  gen_cert [evalThrPosFalse.gen, evalThrPosFalse.pack]

@[fun_prop] theorem evalThrNegTrue.gen_polyTime [DecidableEq W] (hΛ : PolyTime Λ)
    (hA : PolyTime A) (hAs : PolyTime As) (hi : PolyTime i) (hπ₁ : PolyTime π₁) :
    PolyTime (fun x => evalThrNegTrue.gen (Λ x) (A x) (As x) (i x) (π₁ x)) := by
  gen_cert [evalThrNegTrue.gen, evalThrNegTrue.pack]

@[fun_prop] theorem evalThrNegFalse.gen_polyTime (hΛ : PolyTime Λ) (hA : PolyTime A)
    (hAs : PolyTime As) (hi : PolyTime i) (hπ₁ : PolyTime π₁) (hπA : PolyTime πA) :
    PolyTime (fun x => evalThrNegFalse.gen (Λ x) (A x) (As x) (i x) (π₁ x) (πA x)) := by
  gen_cert [evalThrNegFalse.gen, evalThrNegFalse.pack]

/-! ### Case split on a formula -/

@[fun_prop] theorem byCases.gen_polyTime (hA : PolyTime A) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => byCases.gen (A x) (Γ x) (Δ x) (π₁ x) (π₂ x)) := by
  gen_cert [byCases.gen, byCases.pack]

end PTK

end TC0SubExp
