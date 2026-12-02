import TC0SubExp.Uniform.Pilot.CarryRecCert2
import TC0SubExp.Uniform.Pilot.ByCases
import TC0SubExp.Uniform.Arith.SumLawsCountCert
import TC0SubExp.ArithImpl.ModLawsOrder

/-!
# Certificate tools: interface operands and closed forms of the pilot's callees (stage U3, part T)

Two defects of the certificate tactic met by the certificate files of the twins:

1. **Interface operands.** A certificate with an operand `x : (ξ : α) → Interface U (B ξ)` has the
   hypotheses `hx_sign : PolyTime fun ξ => (x ξ).sign` and `hx_mags : … (x ξ).mags`. The argument
   `x ξ` has no code, so `cert_params` turns them into opaque functions `hx_sign_fn` and clears
   the hypotheses; a callee whose certificate has the same hypotheses on its own operand then
   finds nothing. `fun_prop` itself uses such a hypothesis directly (it indexes local hypotheses
   by the head constant `Interface.sign`). `cert_params2` is `cert_params` that keeps every
   hypothesis whose head is a constant, next to its opaque form; `bitseq_cert2` uses it.
   The derived sequents `canSeq`, `nnSeq`, `nzSeq` and the formula `nn` get `fun_prop` lemmas
   from the two hypotheses.
2. **Callees of the pilot.** The pilot's certificates of the laws of unsigned addition are
   relative to the carry generator `κ` and untagged; here they are restated at
   `κ = carryRecGen τ` with no hypothesis about a generator and tagged `@[fun_prop]` (as
   `CarryRecCert2.lean` does for four of them).
3. **Steps from abstract laws chosen by bits of the input.** `stepOfAbstract.gen τ La θ π` is
   certified for a constant law `La`; the twins choose the law by Booleans of the input
   (`L (testBit a i) …`). The simprocs `stepOfAbstract_boolSplit` and
   `derivableOfAbstract_boolSplit` split such a generator into the cases of those Booleans
   (`bif c then gen τ (L true …) … else …`), each with a constant law; `bitseq_cert2` runs them.
   The Boolean recursions that choose the laws in `ArithImpl/ModLawsOrder.lean` get closed
   forms (`boolRec_closed`) and `fun_prop` lemmas.
4. **Decided propositions.** `bitseq_cert2` rewrites `if p then a else b` to
   `bif decide p then a else b` before `cert_params2`, so that a hypothesis
   `PolyTime fun q => decide (p q.1 q.2)` becomes an opaque function and its instances are
   rewritten (`fun_prop` cannot reindex it, and the `fun_prop` lemma `decide_eq_true_polyTime`
   of `Arith/SumLawsCountCert.lean` makes it build an ill-typed `decide`).
5. **Positivity of a modulus.** Operations that are polynomial only for a positive modulus
   (`resIs`, `modList`, `2 ^ k % q`) have certificates with a hypothesis `∀ x, 1 ≤ q x`, which
   `fun_prop` cannot discharge by itself; `bitseq_cert2` calls `fun_prop` with the discharger
   `cert_disch` (an assumption up to the point, or `omega`).
-/

open Lean Meta Elab Tactic

namespace TC0SubExp.Uniform.Cert

/-- `cert_params` that keeps the hypotheses whose head is a constant: every hypothesis
`h : PolyTime fun p => F (a₁ p) … (aₖ p)` with an argument without a code gets the opaque form
`h : PolyTime h_fn` (and the goal is rewritten with `h_fn`, as in `certParams`); the original
hypothesis is cleared only if `F` is a free variable (a parameter such as `κ`, which `fun_prop`
cannot use), and otherwise stays in the context (inaccessible), where `fun_prop` finds it as a
local theorem for a callee whose certificate assumes it (`PolyTime fun ξ => (w ξ).sign`). -/
def certParams2 (goal : MVarId) : MetaM MVarId := goal.withContext do
  let mut ps : Array Param := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some prm ← mkParam? decl.fvarId (← instantiateMVars decl.type) then ps := ps.push prm
  if ps.isEmpty then return goal
  let mut infos : Array (Name × (Array Expr → MetaM Expr)) := #[]
  for prm in ps do
    let hn ← prm.hyp.getUserName
    let fty ← inferType prm.fn
    infos := infos.push (hn.appendAfter "_fn", fun _ => pure fty)
    infos := infos.push (hn, fun xs => pure (mkApp prm.type.appFn! xs.back!))
  let goalTy ← instantiateMVars (← goal.getType)
  let newTy ← withLocalDeclsD infos fun xs => do
    let Fs := (Array.range ps.size).map fun k => xs[2 * k]!
    mkForallFVars xs (← rewriteParams ps Fs goalTy)
  let newGoal ← mkFreshExprSyntheticOpaqueMVar newTy (← goal.getTag)
  let mut pf := newGoal
  for prm in ps do
    pf := mkApp2 pf prm.fn (.fvar prm.hyp)
  unless ← isDefEq (← inferType pf) goalTy do
    throwError "cert_params2: the rewritten goal is not definitionally equal to the goal"
  goal.assign pf
  let (_, g) ← newGoal.mvarId!.introNP (2 * ps.size)
  let mut g := g
  for prm in ps do
    if prm.head.isFVar then g ← g.tryClear prm.hyp
  return g

/-- `cert_params2`: `cert_params` that keeps the hypotheses on constants applied to arguments
without a code (projections of an `Interface` operand, generators), see `certParams2`. -/
elab "cert_params2" : tactic => liftMetaTactic fun g => return [← certParams2 g]

/-- A case distinction on a Boolean, as an equation: `F c = bif c then F true else F false`. -/
theorem bool_split_eq {β : Sort*} (F : Bool → β) (c : Bool) :
    F c = bif c then F true else F false := by
  cases c <;> rfl

/-- The first argument of the head application of the abstract law `La` that is a Boolean, not
a literal, and contains a free variable (a bit of the input, after `simp` entered the binders). -/
def lawBoolArg? (La : Expr) : MetaM (Option Expr) := do
  for a in La.getAppArgs do
    if a.hasLooseBVars || !a.hasFVar then continue
    if a.isConstOf ``Bool.true || a.isConstOf ``Bool.false then continue
    if (← whnfR (← inferType a)).isConstOf ``Bool then return some a
  return none

/-- Split the generator `e` of an abstract law `La` (argument number `k` of `e`) on the first
Boolean argument of `La` that depends on the input. -/
def splitLawGen (e : Expr) (k : Nat) : SimpM Simp.Step := do
  let some La := e.getAppArgs[k]? | return .continue
  let some c ← lawBoolArg? La | return .continue
  let body ← kabstract e c
  unless body.hasLooseBVars do return .continue
  let F := Expr.lam `b (mkConst ``Bool) body .default
  let rhs ← mkAppM ``cond #[c, F.beta #[mkConst ``Bool.true], F.beta #[mkConst ``Bool.false]]
  let pf ← mkAppM ``bool_split_eq #[F, c]
  return .visit { expr := rhs, proof? := some pf }

end TC0SubExp.Uniform.Cert

open TC0SubExp.Uniform.Cert in
/-- A step from an abstract law whose law depends on bits of the input (`L (testBit (a x) i) …`)
is split into the cases of those bits: `bif c then gen τ (L true …) … else gen τ (L false …) …`.
The law of each case is a constant, so `stepOfAbstract.gen_polyTime` applies to it. -/
simproc_decl stepOfAbstract_boolSplit (TC0SubExp.PTK.stepOfAbstract.gen _ _ _ _) := fun e =>
  splitLawGen e 3

open TC0SubExp.Uniform.Cert in
/-- `stepOfAbstract_boolSplit` for the derivations of an instance of an abstract law. -/
simproc_decl derivableOfAbstract_boolSplit (TC0SubExp.PTK.derivableOfAbstract.gen _ _ _) :=
  fun e => splitLawGen e 3

namespace TC0SubExp.Uniform.Cert

end TC0SubExp.Uniform.Cert

namespace TC0SubExp

/-- The discharger of `bitseq_cert2` for the side conditions of `fun_prop` lemmas that are not
statements `PolyTime …`: the positivity of a modulus, `∀ x, 1 ≤ q x`, at the data of the lemma
(`fun_prop` instantiates it after reindexing, `∀ p, 1 ≤ q p.1`, `∀ y, 1 ≤ q (g y)`, or at a
guarded modulus, `1 ≤ q x - 1 + 1`). It closes such a goal from a hypothesis of the context
(`solve_by_elim` unifies the point), or by `omega`. -/
macro "cert_disch" : tactic => `(tactic|
  first
    | assumption
    | (intros; first | assumption | solve_by_elim (maxDepth := 3) | omega))

/-- `bitseq_cert2 [lemmas]`: `bitseq_cert` with `cert_params2` in place of `cert_params`
(the hypotheses on projections of interface operands stay usable by `fun_prop`), and with the
discharger `cert_disch` for the side conditions `∀ x, 1 ≤ q x` of the lemmas. -/
syntax "bitseq_cert2" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| bitseq_cert2) => `(tactic|
      (cert_model_check;
       try simp only [← Bool.cond_decide, stepOfAbstract_boolSplit,
         derivableOfAbstract_boolSplit];
       cert_params2; fun_prop (disch := cert_disch)))
  | `(tactic| bitseq_cert2 [$ts,*]) => `(tactic|
      (cert_model_check;
       simp only [$ts,*, ← Bool.cond_decide, stepOfAbstract_boolSplit,
         derivableOfAbstract_boolSplit];
       cert_params2; fun_prop (disch := cert_disch)))

open Formula PTK

namespace ArithImpl

section

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-! ### Sequents and formulas of an interface operand -/

section Interface

variable {B : α → ℕ} {x : (ξ : α) → Interface U (B ξ)}

/-- The canonicity sequent `x^± ⟹ x_0, …, x_{B-1}` of an interface operand. -/
@[fun_prop] theorem Interface.canSeq_polyTime (hs : PolyTime fun ξ => (x ξ).sign)
    (hm : PolyTime fun ξ => (x ξ).mags) : PolyTime fun ξ => (x ξ).canSeq := by
  unfold Interface.canSeq
  fun_prop

/-- The nonnegativity formula `¬x^±` of an interface operand. -/
@[fun_prop] theorem Interface.nn_polyTime (hs : PolyTime fun ξ => (x ξ).sign) :
    PolyTime fun ξ => (x ξ).nn := by
  unfold Interface.nn
  fun_prop

/-- The nonnegativity sequent `x^± ⟹` of an interface operand. -/
@[fun_prop] theorem Interface.nnSeq_polyTime (hs : PolyTime fun ξ => (x ξ).sign) :
    PolyTime fun ξ => (x ξ).nnSeq := by
  unfold Interface.nnSeq
  fun_prop

/-- The nonzero sequent `⟹ x_0, …, x_{B-1}` of an interface operand. -/
@[fun_prop] theorem Interface.nzSeq_polyTime (hm : PolyTime fun ξ => (x ξ).mags) :
    PolyTime fun ξ => (x ξ).nzSeq := by
  unfold Interface.nzSeq
  fun_prop

end Interface

/-! ### Instances of abstract laws -/

/-- Certificate of the derivations of an instance of an abstract law (`derivableOfAbstract.gen`):
the derivations of the abstract law are a constant, the substitution is a vector of atoms. -/
@[fun_prop] theorem _root_.TC0SubExp.PTK.derivableOfAbstract.gen_polyTime (τ : TautFam) {q : ℕ}
    (La : Law (Fin q)) {θ : α → Fin q → Formula U} (hθ : ∀ v, PolyTime fun x => θ x v) :
    PolyTime (fun x => derivableOfAbstract.gen τ La (θ x)) :=
  PolyTime.substEach_const hθ _

/-! ### The laws of unsigned addition at the carry generator `carryRecGen τ`

The certificates of `Law2Cert.lean`, `Law2MoreCert.lean` and `AddLawCert.lean` are relative to
hypotheses about the carry generator `κ` on the operands that occur; at `κ = carryRecGen τ` each
such hypothesis is one `fun_prop` call (`carryRecGen_polyTime`). -/

section Closed

variable {X Y Z X' Y' : α → BitSeq U} {i n W : α → ℕ}

/-- `borrowRec.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem borrowRec.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hi : PolyTime i) :
    PolyTime (fun x => borrowRec.gen (carryRecGen.{0} τ) U (X x) (Y x) (i x)) :=
  borrowRec.gen_polyTime _ hi (by fun_prop)

/-- `ultZeroLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem ultZeroLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime (fun x => ultZeroLaw.gen τ (carryRecGen.{0} τ) U (X x) (Y x) (n x)) :=
  ultZeroLaw.gen_polyTime τ _ hX hY hn (by fun_prop)

/-- `ultAsymmLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem ultAsymmLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime (fun x => ultAsymmLaw.gen τ (carryRecGen.{0} τ) U (X x) (Y x) (n x)) :=
  ultAsymmLaw.gen_polyTime τ _ hX hY hn (by fun_prop) (by fun_prop)

/-- `uaddZeroLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem uaddZeroLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hn : PolyTime n) :
    PolyTime (fun x => uaddZeroLaw.gen τ (carryRecGen.{0} τ) U (X x) (Z x) (n x)) :=
  uaddZeroLaw.gen_polyTime τ _ hX hZ hn (by fun_prop)

/-- `uaddCancelLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem uaddCancelLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2) (hn : PolyTime n) :
    PolyTime (fun x => uaddCancelLaw.gen τ (carryRecGen.{0} τ) U (X x) (Y x) (Z x) (n x)) :=
  uaddCancelLaw.gen_polyTime τ _ hX hY hZ hn (by fun_prop) (by fun_prop)

/-- `uaddEqZeroLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem uaddEqZeroLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime (fun x => uaddEqZeroLaw.gen τ (carryRecGen.{0} τ) U (X x) (Y x) (n x)) :=
  uaddEqZeroLaw.gen_polyTime τ _ hX hY hn (by fun_prop)

/-- `uaddHighLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem uaddHighLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hW : PolyTime W) (hn : PolyTime n) :
    PolyTime (fun x => uaddHighLaw.gen τ (carryRecGen.{0} τ) U (X x) (Y x) (W x) (n x)) :=
  uaddHighLaw.gen_polyTime τ _ hX hY hW hn (by fun_prop)

/-- `usubAddLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem usubAddLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime (fun x => usubAddLaw.gen τ (carryRecGen.{0} τ) U (X x) (Y x) (n x)) :=
  usubAddLaw.gen_polyTime τ _ hX hY hn (by fun_prop) (by fun_prop)

/-- `ultNonzeroLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem ultNonzeroLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime (fun x => ultNonzeroLaw.gen τ (carryRecGen.{0} τ) U (X x) (Y x) (n x)) :=
  ultNonzeroLaw.gen_polyTime τ _ hX hY hn (by fun_prop) (by fun_prop)

end Closed

/-! ### Boolean recursions on the position (generate, kill, propagate)

`ultConstLowFlag`, `ultAddConstCarry` and `ultConstMonoDir` (`ArithImpl/ModLawsOrder.lean`) are
recursions `s (i + 1) = step (bits at i) (s i)` in which each position either sets the state,
or keeps it. The state at `i` is then the value set by the last position below `i` that sets
it, or the initial value: a `flatMap` over `range i`, reversed, and its head. -/

omit [PolyTimeLawModel] in
/-- A Boolean recursion in which position `i` sets the state to the entry of `e i` (a list of
length at most one) or keeps it: its value at `i` is the last entry below `i`, or `s 0`. -/
theorem boolRec_closed {s : ℕ → Bool} (e : ℕ → List Bool) (he : ∀ i, (e i).length ≤ 1)
    (hs : ∀ i, s (i + 1) = (e i).headD (s i)) (i : ℕ) :
    s i = (((List.range i).flatMap e).reverse).headD (s 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [hs, ih, List.range_succ, List.flatMap_append, List.reverse_append, List.flatMap_singleton]
    have := he i
    match h : e i with
    | [] => simp
    | [b] => simp
    | _ :: _ :: _ => simp [h] at this

/-- The entry of position `i` of a recursion `s (i + 1) = bif g then true else bif k then false
else s i`. -/
def gkEntry (g k : Bool) : List Bool := bif g then [true] else bif k then [false] else []

omit [PolyTimeLawModel] in
/-- An entry has at most one element. -/
theorem gkEntry_length (g k : Bool) : (gkEntry g k).length ≤ 1 := by
  cases g <;> cases k <;> simp [gkEntry]

@[fun_prop] theorem gkEntry_polyTime {g k : α → Bool} (hg : PolyTime g) (hk : PolyTime k) :
    PolyTime fun x => gkEntry (g x) (k x) := by
  unfold gkEntry
  fun_prop

/-- The flag of `ultConstLowLaw`: some bit of `k` at a position `W + s` with `s < t` is set. -/
@[fun_prop] theorem ultConstLowFlag_polyTime [PolyTimeNatPrims] {k W t : α → ℕ}
    (hk : PolyTime k) (hW : PolyTime W) (ht : PolyTime t) :
    PolyTime fun x => ultConstLowFlag (k x) (W x) (t x) := by
  have e (x : α) := boolRec_closed (s := ultConstLowFlag (k x) (W x))
    (fun j => gkEntry ((k x).testBit (W x + j)) false) (fun _ => gkEntry_length _ _)
    (fun i => by cases h : (k x).testBit (W x + i) <;> simp [ultConstLowFlag, gkEntry, h]) (t x)
  refine PolyTime.congr ?_ fun x => (e x).symm
  simp only [ultConstLowFlag]
  fun_prop

/-- The carry into position `i` of the sum of the constants `a` and `k`. -/
@[fun_prop] theorem ultAddConstCarry_polyTime [PolyTimeNatPrims] {a k i : α → ℕ}
    (ha : PolyTime a) (hk : PolyTime k) (hi : PolyTime i) :
    PolyTime fun x => ultAddConstCarry (a x) (k x) (i x) := by
  have e (x : α) := boolRec_closed (s := ultAddConstCarry (a x) (k x))
    (fun j => gkEntry (bif (a x).testBit j then (k x).testBit j else false)
      (bif (a x).testBit j then false else bif (k x).testBit j then false else true))
    (fun _ => gkEntry_length _ _)
    (fun j => by
      cases h₁ : (a x).testBit j <;> cases h₂ : (k x).testBit j <;>
        simp [ultAddConstCarry, gkEntry, h₁, h₂]) (i x)
  refine PolyTime.congr ?_ fun x => (e x).symm
  simp only [ultAddConstCarry]
  fun_prop

/-- The direction of the comparison of the constants `a`, `a'` modulo `2 ^ i`. -/
@[fun_prop] theorem ultConstMonoDir_polyTime [PolyTimeNatPrims] {a a' i : α → ℕ}
    (ha : PolyTime a) (ha' : PolyTime a') (hi : PolyTime i) :
    PolyTime fun x => ultConstMonoDir (a x) (a' x) (i x) := by
  have e (x : α) := boolRec_closed (s := ultConstMonoDir (a x) (a' x))
    (fun j => gkEntry (bif (a x).testBit j then false else (a' x).testBit j)
      (bif (a x).testBit j then (bif (a' x).testBit j then false else true) else false))
    (fun _ => gkEntry_length _ _)
    (fun j => by
      cases h₁ : (a x).testBit j <;> cases h₂ : (a' x).testBit j <;>
        simp [ultConstMonoDir, ultConstNextDir, gkEntry, h₁, h₂]) (i x)
  refine PolyTime.congr ?_ fun x => (e x).symm
  simp only [ultConstMonoDir]
  fun_prop

/-- The line of the invariant of `ultConstMonoLaw` in the direction `d`. -/
@[fun_prop] theorem ultConstDirSeq_polyTime {d : α → Bool} {b b' : α → Formula U}
    (hd : PolyTime d) (hb : PolyTime b) (hb' : PolyTime b') :
    PolyTime fun x => ultConstDirSeq (d x) (b x) (b' x) := by
  refine (PolyTime.cond (f := fun x => [b x] ⟹ [b' x]) (g := fun x => [b' x] ⟹ [b x]) hd
    (by fun_prop) (by fun_prop)).congr fun x => ?_
  cases d x <;> rfl

/-- The invariant of `ultAddConstInv.gen` with the carry flag `σ`. -/
@[fun_prop] theorem ultAddConstInv_polyTime {σ : α → Bool} {β β' κ : α → Formula U}
    (hσ : PolyTime σ) (hβ : PolyTime β) (hβ' : PolyTime β') (hκ : PolyTime κ) :
    PolyTime fun x => ultAddConstInv (σ x) (β x) (β' x) (κ x) := by
  refine (PolyTime.cond
    (f := fun x => Formula.iffSeqs (β' x) (Formula.and [β x, κ x]) ++ [[] ⟹ [β x, κ x]])
    (g := fun x => Formula.iffSeqs (β' x) (Formula.or [β x, κ x]) ++ [[β x, κ x] ⟹ []])
    hσ (by fun_prop) (by fun_prop)).congr fun x => ?_
  cases σ x <;> rfl

/-- `tallyVal_ofNat_false.gen` is a constant (the initial sequent `⊥ ⟹`). -/
@[fun_prop] theorem tallyVal_ofNat_false.gen_polyTime {c i : α → ℕ} :
    PolyTime (fun x => tallyVal_ofNat_false.gen U (c x) (i x)) :=
  (PolyTime.const _).congr fun _ => rfl

end

end ArithImpl

end TC0SubExp
