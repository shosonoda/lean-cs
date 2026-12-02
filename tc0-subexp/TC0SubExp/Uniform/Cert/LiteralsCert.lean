import TC0SubExp.Uniform.Cert.LiteralsCertB

/-!
# Certificates of the generators of the rules about Boolean side conditions (stage U5, part M)

The generators of `Uniform/Cert/Literals.lean` are polynomial-time functions of the first-order
images of their data in every `PolyTimeCertFOModel`, with the conventions of
`Uniform/Cert/ListsACert.lean` (`lcertL`, the simp set `lcert_unfold`).

* A partial assignment `ρ` enters through its view `r : PView` with `ρ v = r.get v` (variables
  `ℕ`, the convention of `Uniform/Cert/RestrictCert.lean`).
* `atom_id` is a case distinction on the atom: one certificate per constructor (the callers
  know the constructor).
* A case split over a list `X` of variables has `2 ^ |X|` cases: its certificates take a unary
  bound `N ≥ 2 ^ |X|` among the data, and the family of the cases as a function of the input
  and the list of values (`PolyTime fun p : α × List Bool => π p.1 p.2`); a family indexed by
  assignments is read at `Literals.assignOfLits`. The list without repetitions of
  `cases_assign` is a datum `Y` with `Y = X.dedup`.

* The two recursive generators are certified through the tools of
  `Uniform/Cert/LiteralsCertB.lean`: the congruence under literals at a depth bound
  (`L.restrictEqAux.genN`, induction on the bound through `PolyTime.fexprCases`) and the case
  split in closed form (`L.casesListSharp.gen_closed`, a `flatMap` over the leaves).
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

attribute [lcert_unfold] L.weakenAnte.gen L.weakenAnte.pack L.weakenLits.gen L.weakenLits.pack
  L.atomIdCtx.gen L.atomIdCtx.pack L.litContra.gen L.litContra.pack L.tabRestrictCtx.gen
  L.tabRestrictCtx.pack L.restrictEq.gen L.eqOfRestrictEq.gen L.eqOfRestrictEq.pack
  L.restrictEqOfEq.gen L.restrictEqOfEq.pack L.eqOfRestrictEqLits.gen L.eqOfRestrictEqLits.pack
  L.restrictEqOfEqLits.gen L.restrictEqOfEqLits.pack L.casesList.gen L.casesListLe.gen
  L.casesAssignNodup.gen L.casesAssign.gen L.eqOfForallRestrict.gen

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-! ### Weakening, identity, contradiction -/

@[blueprint "uni:weakenante-gen-poly-time"
  (statement := /-- The generator of the weakening of the antecedent is polynomial-time in the
    first-order images of its data. -/)]
theorem L.weakenAnte.gen_polyTime {Γ Γ' Δ : α → List (Atom W)} {π : α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΓ' : PolyTime fun x => (Γ' x).map ofAtom)
    (hΔ : PolyTime fun x => (Δ x).map ofAtom) (hπ : PolyTime π) :
    PolyTime fun x => L.weakenAnte.gen (Γ x) (Γ' x) (Δ x) (π x) := by
  lcertL [L.weakenAnte.gen]

@[blueprint "uni:weakenlits-gen-poly-time"
  (statement := /-- The generator of the weakening by literals is polynomial-time in the
    first-order images of its data. -/)]
theorem L.weakenLits.gen_polyTime {Λ Γ Δ : α → List (Atom W)} {π : α → List (FStep W)}
    (hΛ : PolyTime fun x => (Λ x).map ofAtom) (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (hΔ : PolyTime fun x => (Δ x).map ofAtom) (hπ : PolyTime π) :
    PolyTime fun x => L.weakenLits.gen (Λ x) (Γ x) (Δ x) (π x) := by
  lcertL [L.weakenLits.gen]

@[blueprint "uni:atomid-gen-poly-time-lit"
  (statement := /-- The generator of the identity on a literal is polynomial-time in the
    variable and the value. -/)]
theorem L.atomId.gen_polyTime_lit {v : α → W} {b : α → Bool} (hv : PolyTime v)
    (hb : PolyTime b) : PolyTime fun x => L.atomId.gen (Atom.lit (v x) (b x)) := by
  lcertL [L.atomId.gen, L.atomId.pack]

@[blueprint "uni:atomid-gen-poly-time-eq"
  (statement := /-- The generator of the identity on an equation is polynomial-time in the
    first-order images of the two sides. -/)]
theorem L.atomId.gen_polyTime_eq {a b : α → Expr W} (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.atomId.gen (Atom.eq (a x) (b x)) := by
  lcertL [L.atomId.gen, L.atomId.pack]

@[blueprint "uni:atomid-gen-poly-time-nonneg"
  (statement := /-- The generator of the identity on a sign condition is polynomial-time in
    the first-order image of the expression. -/)]
theorem L.atomId.gen_polyTime_nonneg {a : α → Expr W} (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.atomId.gen (Atom.nonneg (a x)) := by
  lcertL [L.atomId.gen, L.atomId.pack]

@[blueprint "uni:atomidctx-gen-poly-time"
  (statement := /-- The generator of the identity under a context is polynomial-time in the
    first-order images of its data, given the certificate of the identity on the atom. -/)]
theorem L.atomIdCtx.gen_polyTime {Γ Δ : α → List (Atom W)} {P : α → Atom W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hP : PolyTime fun x => ofAtom (P x)) (hid : PolyTime fun x => L.atomId.gen (P x)) :
    PolyTime fun x => L.atomIdCtx.gen (Γ x) (Δ x) (P x) := by
  simp only [L.atomIdCtx.gen, L.atomIdCtx.pack, ofJ, List.map_cons, List.map_nil]
  fun_prop

@[blueprint "uni:litcontra-gen-poly-time"
  (statement := /-- The generator of the contradictory literals is polynomial-time in the
    first-order images of its data. -/)]
theorem L.litContra.gen_polyTime {Γ Δ : α → List (Atom W)} {v : α → W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hv : PolyTime v) : PolyTime fun x => L.litContra.gen (Γ x) (Δ x) (v x) := by
  lcertL [L.litContra.gen]

/-! ### Congruence under literals (variables `ℕ`) -/

section Nat

variable {Γ : α → List (Atom ℕ)} {ρ : α → ℕ → Option Bool} {r : α → PView}

@[blueprint "uni:tabrestrictctx-gen-poly-time"
  (statement := /-- Over the variables $\mathbb N$: the generator of the restriction of a table
    under a context is polynomial-time in the first-order images of the context, the
    variables, the tabulation of the table and the view $r$ of the partial assignment
    ($\rho(v)=r(v)$). -/)]
theorem L.tabRestrictCtx.gen_polyTime {xs : α → List ℕ} {f : α → List Bool → ℤ}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hxs : PolyTime xs)
    (hf : PolyTime fun x => tabulate (xs x).length (f x)) (hr : PolyTime r)
    (hρ : ∀ x v, ρ x v = (r x).get v) :
    PolyTime fun x => L.tabRestrictCtx.gen (Γ x) (xs x) (f x) (ρ x) := by
  have h1 : PolyTime fun x => ofExpr ((tab (xs x) (f x)).restrict (ρ x)) :=
    (show PolyTime fun x =>
      (FExpr.tab (xs x) (restrictVals (r x) (xs x) (tabulate (xs x).length (f x))) : FExpr ℕ)
      by fun_prop).congr fun x => (ofExpr_tab_restrict (hρ x) (xs x) (f x)).symm
  have h2 : PolyTime fun x => (L.tabRestrictCtx.lits (xs x) (ρ x)).map ofAtom :=
    (show PolyTime fun x => (xs x).flatMap fun v =>
        if ((r x).getD v (false, false)).1 then [FAtom.lit v ((r x).getD v (false, false)).2]
        else [] by fun_prop).congr fun x => (map_ofAtom_lits (hρ x) (xs x)).symm
  have h3 : PolyTime fun x => ofExpr (tab (xs x) (f x)) := by simp only [ofExpr]; fun_prop
  simp only [L.tabRestrictCtx.gen, L.tabRestrictCtx.pack, ofJ, ofAtom, List.map_cons,
    List.map_nil]
  fun_prop

@[fun_prop, blueprint "uni:restricteqaux-gen-poly-time"
  (statement := /-- Over the variables $\mathbb N$, for every constant $k$: on expressions of
    operation depth at most $k$, the generator of the congruence under literals is
    polynomial-time in the first-order images of the context and of the expression and the
    view $r$ of the partial assignment. -/)]
theorem L.restrictEqAux.gen_polyTime (k : ℕ) {e : α → Expr ℕ}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hr : PolyTime r)
    (hρ : ∀ x v, ρ x v = (r x).get v) (he : PolyTime fun x => ofExpr (e x))
    (hk : ∀ x, (e x).opDepth ≤ k) :
    PolyTime fun x => L.restrictEqAux.gen (Γ x) (ρ x) (e x) :=
  (L.restrictEqAux.genN_polyTime k hΓ hr hρ he).congr fun x =>
    (L.restrictEqAux.gen_eq_genN k (Γ x) (ρ x) (e x) (hk x)).symm

@[blueprint "uni:restricteq-gen-poly-time"
  (statement := /-- Over $\mathbb N$, for every constant $k$: the generator of the congruence
    under literals on expressions of operation depth at most $k$ is polynomial-time. -/)]
theorem L.restrictEq.gen_polyTime (k : ℕ) {e : α → Expr ℕ}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hr : PolyTime r)
    (hρ : ∀ x v, ρ x v = (r x).get v) (he : PolyTime fun x => ofExpr (e x))
    (hk : ∀ x, (e x).opDepth ≤ k) :
    PolyTime fun x => L.restrictEq.gen (Γ x) (e x) (ρ x) :=
  L.restrictEqAux.gen_polyTime k hΓ hr hρ he hk

/-- The first-order image of a restriction, for the certificates. -/
theorem img_restrict_polyTime (k : ℕ) {e : α → Expr ℕ} (hr : PolyTime r)
    (hρ : ∀ x v, ρ x v = (r x).get v) (he : PolyTime fun x => ofExpr (e x))
    (hk : ∀ x, (e x).opDepth ≤ k) : PolyTime fun x => ofExpr ((e x).restrict (ρ x)) :=
  (show PolyTime fun x => restrictN k (r x) (ofExpr (e x)) by fun_prop).congr fun x =>
    (ofExpr_restrict_eq_restrictN (hρ x) (e x) (hk x)).symm

@[blueprint "uni:eqofrestricteq-gen-poly-time"
  (statement := /-- Over $\mathbb N$, for every constant $k$: the generator of the removal of a
    restriction is polynomial-time on expressions $a$ of operation depth at most $k$. -/)]
theorem L.eqOfRestrictEq.gen_polyTime (k : ℕ) {a b : α → Expr ℕ} {π : α → List (FStep ℕ)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hr : PolyTime r) (hρ : ∀ x v, ρ x v = (r x).get v)
    (hπ : PolyTime π) (hk : ∀ x, (a x).opDepth ≤ k) :
    PolyTime fun x => L.eqOfRestrictEq.gen (Γ x) (a x) (b x) (ρ x) (π x) := by
  have h1 := L.restrictEqAux.gen_polyTime k hΓ hr hρ ha hk
  have h2 := img_restrict_polyTime k hr hρ ha hk
  lcertL [L.eqOfRestrictEq.gen]

@[blueprint "uni:restricteqofeq-gen-poly-time"
  (statement := /-- Over $\mathbb N$, for every constant $k$: the generator of the introduction
    of a restriction is polynomial-time on expressions $a$ of operation depth at most $k$. -/)]
theorem L.restrictEqOfEq.gen_polyTime (k : ℕ) {a b : α → Expr ℕ} {π : α → List (FStep ℕ)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hr : PolyTime r) (hρ : ∀ x v, ρ x v = (r x).get v)
    (hπ : PolyTime π) (hk : ∀ x, (a x).opDepth ≤ k) :
    PolyTime fun x => L.restrictEqOfEq.gen (Γ x) (a x) (b x) (ρ x) (π x) := by
  have h1 := L.restrictEqAux.gen_polyTime k hΓ hr hρ ha hk
  have h2 := img_restrict_polyTime k hr hρ ha hk
  lcertL [L.restrictEqOfEq.gen]

@[blueprint "uni:eqofrestricteqlits-gen-poly-time"
  (statement := /-- Over $\mathbb N$, for every constant $k$: the generator of the removal of a
    restriction under its literals is polynomial-time on expressions $a$ of operation depth at
    most $k$. -/)]
theorem L.eqOfRestrictEqLits.gen_polyTime (k : ℕ) {a b : α → Expr ℕ} {Λ : α → List (Atom ℕ)}
    {π : α → List (FStep ℕ)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hr : PolyTime r) (hρ : ∀ x v, ρ x v = (r x).get v)
    (hΛ : PolyTime fun x => (Λ x).map ofAtom) (hπ : PolyTime π) (hk : ∀ x, (a x).opDepth ≤ k) :
    PolyTime fun x => L.eqOfRestrictEqLits.gen (Γ x) (a x) (b x) (ρ x) (Λ x) (π x) := by
  have hΛΓ : PolyTime fun x => (Λ x ++ Γ x).map ofAtom := by
    simp only [List.map_append]; fun_prop
  have h1 := L.restrictEqAux.gen_polyTime k hΛΓ hr hρ ha hk
  have h2 := img_restrict_polyTime k hr hρ ha hk
  lcertL [L.eqOfRestrictEqLits.gen]

@[blueprint "uni:restricteqofeqlits-gen-poly-time"
  (statement := /-- Over $\mathbb N$, for every constant $k$: the generator of the introduction
    of a restriction under its literals is polynomial-time on expressions $a$ of operation
    depth at most $k$. -/)]
theorem L.restrictEqOfEqLits.gen_polyTime (k : ℕ) {a b : α → Expr ℕ} {Λ : α → List (Atom ℕ)}
    {π : α → List (FStep ℕ)} (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hr : PolyTime r) (hρ : ∀ x v, ρ x v = (r x).get v)
    (hΛ : PolyTime fun x => (Λ x).map ofAtom) (hπ : PolyTime π) (hk : ∀ x, (a x).opDepth ≤ k) :
    PolyTime fun x => L.restrictEqOfEqLits.gen (Γ x) (a x) (b x) (ρ x) (Λ x) (π x) := by
  have hΛΓ : PolyTime fun x => (Λ x ++ Γ x).map ofAtom := by
    simp only [List.map_append]; fun_prop
  have h1 := L.restrictEqAux.gen_polyTime k hΛΓ hr hρ ha hk
  have h2 := img_restrict_polyTime k hr hρ ha hk
  lcertL [L.restrictEqOfEqLits.gen]

end Nat

/-! ### Case split over a list of variables -/

@[blueprint "uni:caseslistsharp-gen-poly-time"
  (statement := /-- The generator of the case split over a list $X$ of variables is
    polynomial-time in $X$, the first-order images of the context and the succedent, the
    family of the cases (as a function of the input and the list of values) and a unary bound
    $N\ge2^{|X|}$. -/)]
theorem L.casesListSharp.gen_polyTime {X : α → List W} {Γ Δ : α → List (Atom W)}
    {π : α → List Bool → List (FStep W)} {N : α → ℕ} (hX : PolyTime X)
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hπ : PolyTime fun p : α × List Bool => π p.1 p.2) (hN : PolyTime N)
    (hXN : ∀ x, 2 ^ (X x).length ≤ N x) :
    PolyTime fun x => L.casesListSharp.gen (X x) (Γ x) (Δ x) (π x) :=
  L.casesListSharp.gen_polyTime_closed hX hΓ hΔ hπ hN hXN

theorem L.casesList.gen_polyTime {X : α → List W} {Γ Δ : α → List (Atom W)}
    {π : α → List Bool → List (FStep W)} {N : α → ℕ} (hX : PolyTime X)
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hπ : PolyTime fun p : α × List Bool => π p.1 p.2) (hN : PolyTime N)
    (hXN : ∀ x, 2 ^ (X x).length ≤ N x) :
    PolyTime fun x => L.casesList.gen (X x) (Γ x) (Δ x) (π x) :=
  L.casesListSharp.gen_polyTime hX hΓ hΔ hπ hN hXN

theorem L.casesListLe.gen_polyTime {X : α → List W} {Γ Δ : α → List (Atom W)}
    {π : α → List Bool → List (FStep W)} {N : α → ℕ} (hX : PolyTime X)
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hπ : PolyTime fun p : α × List Bool => π p.1 p.2) (hN : PolyTime N)
    (hXN : ∀ x, 2 ^ (X x).length ≤ N x) :
    PolyTime fun x => L.casesListLe.gen (X x) (Γ x) (Δ x) (π x) :=
  L.casesListSharp.gen_polyTime hX hΓ hΔ hπ hN hXN

@[blueprint "uni:casesassignnodup-gen-poly-time"
  (statement := /-- The generator of the case split over the assignments of a list without
    repetition is polynomial-time, the family of the cases read at the assignment of a list
    of values, given a unary bound $N\ge2^{|X|}$. -/)]
theorem L.casesAssignNodup.gen_polyTime {X : α → List W} {Γ Δ : α → List (Atom W)}
    {π : α → (W → Bool) → List (FStep W)} {N : α → ℕ} (hX : PolyTime X)
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hπ : PolyTime fun p : α × List Bool => π p.1 (Literals.assignOfLits (X p.1) p.2))
    (hN : PolyTime N) (hXN : ∀ x, 2 ^ (X x).length ≤ N x) :
    PolyTime fun x => L.casesAssignNodup.gen (X x) (Γ x) (Δ x) (π x) :=
  L.casesListSharp.gen_polyTime (π := fun x bs => π x (Literals.assignOfLits (X x) bs)) hX hΓ
    hΔ hπ hN hXN

theorem polyTime_assignOfLits {Y : α → List W} {bs : α → List Bool} {v : α → W}
    (hY : PolyTime Y) (hbs : PolyTime bs) (hv : PolyTime v) :
    PolyTime fun x => Literals.assignOfLits (Y x) (bs x) (v x) := by
  have := idxOf_polyTime hv hY
  unfold Literals.assignOfLits
  fun_prop

@[blueprint "uni:casesassign-gen-poly-time"
  (statement := /-- The generator of the case split over the assignments of a list $X$ is
    polynomial-time, given the list $Y$ of the variables of $X$ without repetition, the family
    of the cases read at the assignment of a list of values on $Y$, and a unary bound
    $N\ge2^{|Y|}$. -/)]
theorem L.casesAssign.gen_polyTime {X Y : α → List W} {Γ Δ : α → List (Atom W)}
    {π : α → (W → Bool) → List (FStep W)} {N : α → ℕ} (hX : PolyTime X) (hY : PolyTime Y)
    (hXY : ∀ x, Y x = (X x).dedup)
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hΔ : PolyTime fun x => (Δ x).map ofAtom)
    (hπ : PolyTime fun p : α × List Bool => π p.1 (Literals.assignOfLits (Y p.1) p.2))
    (hN : PolyTime N) (hXN : ∀ x, 2 ^ (Y x).length ≤ N x) :
    PolyTime fun x => L.casesAssign.gen (X x) (Γ x) (Δ x) (π x) := by
  have hleaf : PolyTime fun p : α × List Bool => L.weakenAnte.gen
      ((X p.1).map (fun v => Atom.lit v (Literals.assignOfLits (Y p.1) p.2 v)) ++ Γ p.1)
      ((Y p.1).map (fun v => Atom.lit v (Literals.assignOfLits (Y p.1) p.2 v)) ++ Γ p.1) (Δ p.1)
      (π p.1 (Literals.assignOfLits (Y p.1) p.2)) := by
    have hX' := polyTime_fst (β := List Bool) hX
    have hY' := polyTime_fst (β := List Bool) hY
    have hΓ' := polyTime_fst (β := List Bool) hΓ
    have hΔ' := polyTime_fst (β := List Bool) hΔ
    have ha : ∀ {l : α × List Bool → List W}, PolyTime l → PolyTime fun p : α × List Bool =>
        ((l p).map fun v => Atom.lit v (Literals.assignOfLits (Y p.1) p.2 v)).map ofAtom :=
      fun {l} hl => by
        simp only [List.map_map, Function.comp_def, ofAtom]
        exact PolyTime.map (f := fun (p : α × List Bool) v =>
          FAtom.lit v (Literals.assignOfLits (Y p.1) p.2 v)) (by
            have := polyTime_assignOfLits (Y := fun q : (α × List Bool) × W => Y q.1.1)
              (bs := fun q => q.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop)
              (by fun_prop)
            fun_prop) hl
    refine L.weakenAnte.gen_polyTime ?_ ?_ hΔ' hπ
    · simp only [List.map_append]
      have := ha hX'
      fun_prop
    · simp only [List.map_append]
      have := ha hY'
      fun_prop
  have h := L.casesAssignNodup.gen_polyTime (X := Y) (Γ := Γ) (Δ := Δ)
    (π := fun x a => L.weakenAnte.gen ((X x).map (fun v => Atom.lit v (a v)) ++ Γ x)
      ((Y x).map (fun v => Atom.lit v (a v)) ++ Γ x) (Δ x) (π x a)) hY hΓ hΔ hleaf hN hXN
  refine h.congr fun x => ?_
  simp only [L.casesAssign.gen, hXY]

@[blueprint "uni:eqofforallrestrict-gen-poly-time"
  (statement := /-- Over $\mathbb N$, for every constant $k$: the generator of the descent step
    is polynomial-time on expressions $e$ of operation depth at most $k$, given the list $Y$
    of the variables of $X$ without repetition, for every list of values $b$ the view
    $r(b)$ of the partial assignment $\rho_a$ of the assignment $a$ of $b$ on $Y$ and the list
    $\pi(a)$ of its case (both polynomial-time in the input and $b$), and a unary bound
    $N\ge2^{|Y|}$. -/)]
theorem L.eqOfForallRestrict.gen_polyTime (k : ℕ) {X Y : α → List ℕ} {Γ : α → List (Atom ℕ)}
    {e d : α → Expr ℕ} {ρ : α → (ℕ → Bool) → ℕ → Option Bool} {r : α → List Bool → PView}
    {π : α → (ℕ → Bool) → List (FStep ℕ)} {N : α → ℕ} (hX : PolyTime X) (hY : PolyTime Y)
    (hXY : ∀ x, Y x = (X x).dedup) (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (he : PolyTime fun x => ofExpr (e x)) (hd : PolyTime fun x => ofExpr (d x))
    (hk : ∀ x, (e x).opDepth ≤ k)
    (hr : PolyTime fun p : α × List Bool => r p.1 p.2)
    (hρ : ∀ x bs v, ρ x (Literals.assignOfLits (Y x) bs) v = (r x bs).get v)
    (hπ : PolyTime fun p : α × List Bool => π p.1 (Literals.assignOfLits (Y p.1) p.2))
    (hN : PolyTime N) (hXN : ∀ x, 2 ^ (Y x).length ≤ N x) :
    PolyTime fun x => L.eqOfForallRestrict.gen (X x) (Γ x) (e x) (d x) (ρ x) (π x) := by
  have hX' := polyTime_fst (β := List Bool) hX
  have hY' := polyTime_fst (β := List Bool) hY
  have hΛ : PolyTime fun p : α × List Bool =>
      ((X p.1).map fun v => Atom.lit v (Literals.assignOfLits (Y p.1) p.2 v)).map ofAtom := by
    simp only [List.map_map, Function.comp_def, ofAtom]
    exact PolyTime.map (f := fun (p : α × List Bool) v =>
      FAtom.lit v (Literals.assignOfLits (Y p.1) p.2 v)) (by
        have := polyTime_assignOfLits (Y := fun q : (α × List Bool) × ℕ => Y q.1.1)
          (bs := fun q => q.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
        fun_prop) hX'
  have hleaf := L.eqOfRestrictEqLits.gen_polyTime k (α := α × List Bool) (Γ := fun p => Γ p.1)
    (ρ := fun p => ρ p.1 (Literals.assignOfLits (Y p.1) p.2)) (r := fun p => r p.1 p.2)
    (a := fun p => e p.1) (b := fun p => d p.1)
    (Λ := fun p => (X p.1).map fun v => Atom.lit v (Literals.assignOfLits (Y p.1) p.2 v))
    (π := fun p => π p.1 (Literals.assignOfLits (Y p.1) p.2))
    (polyTime_fst hΓ) (polyTime_fst he) (polyTime_fst hd) hr (fun p v => hρ p.1 p.2 v) hΛ hπ
    (fun p => hk p.1)
  have hed : PolyTime fun x => ([Atom.eq (e x) (d x)] : List (Atom ℕ)).map ofAtom := by
    simp only [List.map_cons, List.map_nil, ofAtom]; fun_prop
  exact L.casesAssign.gen_polyTime (Δ := fun x => [Atom.eq (e x) (d x)])
    (π := fun x a => L.eqOfRestrictEqLits.gen (Γ x) (e x) (d x) (ρ x a)
      ((X x).map fun v => Atom.lit v (a v)) (π x a)) hX hY hXY hΓ hed hleaf hN hXN

end Certs

end Cert

end TC0SubExp
