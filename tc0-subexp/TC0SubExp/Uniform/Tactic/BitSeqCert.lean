import TC0SubExp.Uniform.Pilot.Interface

/-!
# The certificate tactic for generators with families and bit sequences (stage U1a, part A)

`bitseq_cert [lemmas]` proves a certificate `PolyTime fun x => gen (X x) … (n x)` of a generator
whose data are bit sequences given as functions (`X : α → ℕ → Formula W` with
`(x, i) ↦ X x i` polynomial-time, the index in unary), families of steps, and parameters that
are generators themselves (`κ W (X x) (Y x) i`). It is

1. `simp only [lemmas]`: unfold the generator (`X.gen, X.pack`, or a lemma `X.gen_eq`);
2. `cert_params`: every hypothesis `h : PolyTime fun p => F (a₁ p) … (aₖ p)` whose function is
   applied to an argument without a code (a bit sequence `X p.1`, a function) is replaced by an
   opaque function `F'` of the tuple of the components of `p`, with `h : PolyTime F'`, and every
   instance of the pattern `F (a₁ ?) … (aₖ ?)` in the goal becomes `F' (…)`;
3. `fun_prop`.

## Why this is enough

`fun_prop` finds the reindexed forms of a hypothesis `PolyTime fun p : α × ℕ => X p.1 p.2` by
itself (`fun q : (α × ℕ) × ℕ => X q.1.1 q.2` is decomposed into the hypothesis and a tuple), and
it infers the function of `PolyTime.map` / `PolyTime.flatMap`. What it cannot do:

* use a lemma about an operation on bit sequences that is stated for the special index
  `(x, i) ↦ op (X x) (Y x) i`: such a lemma has to be stated in **compositional form**
  (`PolyTime fun x => op (X x) (Y x) (i x)`, the bit sequences with uncurried hypotheses
  `PolyTime fun p : α × ℕ => X p.1 p.2`) and tagged `@[fun_prop]`; then the reindexing is done by
  unification (`TC0SubExp/Uniform/Tactic/BitSeqLemmas.lean`);
* use a *local* hypothesis whose function has an argument without a code: `fun_prop` decomposes
  `κ W (X p.1) (Y p.1) p.2` into `κ W` and the tuple `(X p.1, Y p.1, p.2)`, which has no code.
  This is step 2.
-/

open Lean Meta Elab Tactic

namespace TC0SubExp.Uniform.Cert

/-- A chain of projections of a pair: `1` for the first and `2` for the second component, the
innermost projection first. -/
abbrev Path := List Nat

/-- The path of `e`, if `e` is a chain of projections of the free variable `p`. -/
partial def projPath? (p : FVarId) (e : Expr) : Option Path :=
  match e with
  | .fvar q => if q == p then some [] else none
  | .mdata _ e => projPath? p e
  | .proj ``Prod i e => (projPath? p e).map (· ++ [i + 1])
  | _ =>
    if e.isAppOfArity ``Prod.fst 3 then (projPath? p e.appArg!).map (· ++ [1])
    else if e.isAppOfArity ``Prod.snd 3 then (projPath? p e.appArg!).map (· ++ [2])
    else none

/-- The maximal chains of projections of `p` that occur in `e`. -/
partial def collectPaths (p : FVarId) (e : Expr) (acc : Array Path) : Array Path :=
  match projPath? p e with
  | some path => if acc.contains path then acc else acc.push path
  | none =>
    match e with
    | .app f a => collectPaths p a (collectPaths p f acc)
    | .lam _ d b _ | .forallE _ d b _ => collectPaths p b (collectPaths p d acc)
    | .letE _ t v b _ => collectPaths p b (collectPaths p v (collectPaths p t acc))
    | .mdata _ e | .proj _ _ e => collectPaths p e acc
    | _ => acc

/-- The type of the component of a (nested) pair type at a path. -/
def typeAt (ty : Expr) : Path → MetaM (Option Expr)
  | [] => return some ty
  | i :: path => do
    let ty ← whnfR ty
    if ty.isAppOfArity ``Prod 2 then
      typeAt (if i == 1 then ty.appFn!.appArg! else ty.appArg!) path
    else return none

/-- The tuple of the variables `vars` (one for each path of `leaves`) of the pair type `ty`. -/
partial def mkTuple (leaves : Array Path) (vars : Array Expr) (ty : Expr) (path : Path) :
    MetaM (Option Expr) := do
  if let some k := leaves.findIdx? (· == path) then return some vars[k]!
  unless leaves.any (fun l => path.isPrefixOf l) do return none
  let ty ← whnfR ty
  unless ty.isAppOfArity ``Prod 2 do return none
  let some a ← mkTuple leaves vars ty.appFn!.appArg! (path ++ [1]) | return none
  let some b ← mkTuple leaves vars ty.appArg! (path ++ [2]) | return none
  return some (← mkAppM ``Prod.mk #[a, b])

/-- Replace the chains of projections of `p` in `t` by the variables of their components. -/
def substPaths (p : FVarId) (leaves : Array Path) (vars : Array Expr) (t : Expr) : MetaM Expr :=
  Meta.transform t (pre := fun e => do
    match projPath? p e with
    | none => return .continue
    | some path =>
      let some k := leaves.findIdx? (fun l => l.isPrefixOf path) | return .continue
      let mut r := vars[k]!
      for i in path.drop leaves[k]!.length do
        r ← mkAppM (if i == 1 then ``Prod.fst else ``Prod.snd) #[r]
      return .done r)

/-- A hypothesis `hyp : PolyTime fun p => t` that `cert_params` replaces. -/
structure Param where
  /-- The hypothesis. -/
  hyp : FVarId
  /-- Its type `PolyTime fn`. -/
  type : Expr
  /-- The function `fun p => t`. -/
  fn : Expr
  /-- The head symbol of `t`. -/
  head : Expr
  /-- The number of arguments of `t`. -/
  nargs : Nat
  /-- The pattern `fun v₁ … vₖ => t[p := tuple]`. -/
  lhsFn : Expr
  /-- `fun v₁ … vₖ => tuple`. -/
  tupFn : Expr

/-- Analyse a hypothesis: it is a parameter if it is `PolyTime fun p => F a₁ … aₙ` with `F` a
free variable or a constant and some `aᵢ` that depends on `p` and whose type has no code. -/
def mkParam? (hyp : FVarId) (type : Expr) : MetaM (Option Param) := do
  unless type.isAppOfArity ``TC0SubExp.PolyTime 6 do return none
  let inst := type.getAppArgs[0]!
  let fn := type.appArg!
  let .lam n d b bi := fn | return none
  withLocalDecl n bi d fun p => do
    let t := b.instantiate1 p
    let head := t.getAppFn
    unless head.isFVar || head.isConst do return none
    if head == p then return none
    let args := t.getAppArgs
    let mut coded := true
    for a in args do
      if a.containsFVar p.fvarId! then
        let ty ← inferType a
        let c := mkApp2 (mkConst ``TC0SubExp.HasCode) inst ty
        unless (← synthInstance? c).isSome do coded := false
    if coded then return none
    let paths := collectPaths p.fvarId! t #[]
    let leaves := paths.filter fun q =>
      !paths.any fun r => r.length < q.length && r.isPrefixOf q
    let mut decls : Array (Name × Expr) := #[]
    for l in leaves do
      let some ty ← typeAt d l | return none
      decls := decls.push (`v, ty)
    withLocalDeclsDND decls fun vars => do
      let some tup ← mkTuple leaves vars d [] | return none
      let lhs ← substPaths p.fvarId! leaves vars t
      if lhs.containsFVar p.fvarId! then return none
      return some { hyp, type, fn, head, nargs := args.size
                    lhsFn := ← mkLambdaFVars vars lhs, tupFn := ← mkLambdaFVars vars tup }

/-- Replace the instances of the patterns of the parameters in `e` by the opaque functions. -/
def rewriteParams (ps : Array Param) (Fs : Array Expr) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    for prm in ps, F in Fs do
      if e.getAppNumArgs == prm.nargs && e.getAppFn == prm.head then
        let (ms, _, lhs) ← lambdaMetaTelescope prm.lhsFn
        if ← withReducible (isDefEq lhs e) then
          let tup ← instantiateMVars (prm.tupFn.beta ms)
          unless tup.hasExprMVar do
            return .continue (some (mkApp F tup))
    return .continue)

/-- The implementation of `cert_params`. -/
def certParams (goal : MVarId) : MetaM MVarId := goal.withContext do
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
    throwError "cert_params: the rewritten goal is not definitionally equal to the goal"
  goal.assign pf
  let (_, g) ← newGoal.mvarId!.introNP (2 * ps.size)
  let mut g := g
  for prm in ps do
    g ← g.tryClear prm.hyp
  return g

/-- `cert_params` prepares a certificate goal for `fun_prop`: every hypothesis
`h : PolyTime fun p => F (a₁ p) … (aₖ p)` in which some argument that depends on `p` has no code
(a bit sequence `X p.1`, a function) is replaced by `h : PolyTime h_fn` for a new opaque function
`h_fn` of the tuple of the components of `p`, and every instance of the pattern in the goal
(`κ W (X x) (Y x) i` for `fun p => κ W (X p.1) (Y p.1) p.2`) becomes `h_fn (x, i)`. -/
elab "cert_params" : tactic => liftMetaTactic fun g => return [← certParams g]

/-- The structure `C` is the class of the models of polynomial-time computation or extends
it. -/
partial def extendsModel (env : Environment) (C : Name) : Bool :=
  C == ``TC0SubExp.PolyTimeModel || (isStructure env C &&
    (getStructureParentInfo env C).any fun p => extendsModel env p.structName)

/-- `cert_model_check` fails if the goal `PolyTime f` is stated in a model without free
variables (a global instance) although the context has a model: then a global instance of a
model class has been found before the parent projection of the local instance, and no
`fun_prop` lemma of the class of the context applies to the goal. -/
elab "cert_model_check" : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  unless ty.isAppOfArity ``TC0SubExp.PolyTime 6 do return
  let model := ty.getAppArgs[0]!
  if model.hasFVar then return
  let env ← getEnv
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some C := (← instantiateMVars decl.type).getAppFn.constName? | continue
    if extendsModel env C then
      throwError "cert_model_check: the goal is stated in the model{indentExpr model}\n\
        and not in the model `{decl.toExpr} : {C}` of the context: a global instance of a model \
        class is found before the parent projection of a local instance. Lower its priority or \
        remove it (`attribute [-instance] …`) before the variables of the certificates are \
        declared."

end TC0SubExp.Uniform.Cert

namespace TC0SubExp

/-- `bitseq_cert [X.gen, X.pack]` (or `bitseq_cert [X.gen_eq]`, or `bitseq_cert`) proves the
certificate of a generator with bit sequences, families and parameters: `simp only` with the
given lemmas, `cert_params`, `fun_prop`. The operations on bit sequences that occur need
`fun_prop` lemmas in compositional form (see the module docstring). -/
syntax "bitseq_cert" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| bitseq_cert) => `(tactic| (cert_model_check; cert_params; fun_prop))
  | `(tactic| bitseq_cert [$ts,*]) =>
    `(tactic| (cert_model_check; simp only [$ts,*]; cert_params; fun_prop))

end TC0SubExp
