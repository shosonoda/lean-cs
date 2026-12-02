import TC0SubExp.Uniform.Cert.ViewOps

/-!
# The restriction of a first-order expression by a recursion of bounded depth (stage U5, VT2)

The right-hand side of `Certified.restrict_eq_cert` (congruence under literals,
`lits(ρ) ⟹ e = e^ρ`) is the restriction `e^ρ` of an arbitrary expression. Its first-order
image is a recursion over the expression, and every table is re-tabulated: `FExpr.restrict`
produces `2 ^ q` values for a table on `q` variables whatever the length of its list, so it is
not polynomial-time on every input. This module gives the form that is:

* `CertFO.restrictN k r e`: the restriction at depth bound `k` (the scheme of `Cert.encN` in
  `Uniform/Compile/Enc.lean`), with the partial assignment as a view `r : PView` (pairs
  (fixed, value), the variables beyond the list are free) and every list of values restricted
  by `restrictVals` (as many values as the list has; the entry of an assignment is found by a
  search over the positions). An operation at bound `0` gives the constant `0`, a value that
  no statement uses: every equation carries `opDepth e ≤ k`.
* `restrictN_ofExpr`: for every expression `e` of the certified calculus with `opDepth e ≤ k`
  and every partial assignment `ρ` with `ρ v = r.get (f v)`, the restriction at bound `k` of
  the renamed first-order form of `e` is the renamed first-order form of `e^ρ`.
* `ofExpr_restrict`: the first-order form of `e^ρ` is the restriction (`FExpr.restrict`) of
  the first-order form of `e`, for every `e`.
* `restrictN_polyTime`: for every constant `k`, `restrictN k` is polynomial-time on every
  input (induction on `k` through `PolyTime.fexprCases`).
-/

namespace TC0SubExp

namespace CertFO

open Cert Certified

universe u

/-- The restriction of a first-order expression over `ℕ` by the view `r` of a partial
assignment, by a recursion of depth `k`. -/
@[blueprint "uni:restrictcert-restrictn"
  (statement := /-- For a bound $k$, the view $r$ of a partial assignment and a first-order
    expression $e$ over $\mathbb N$, the \emph{restriction at depth $k$} $e^{r}_k$: a constant
    is kept; a table term on $\mathbf x$ with the list of values $\mathbf z$ becomes the table
    term on $\mathbf x$ with the restricted list of values of $\mathbf z$ by $r$ (the same
    number of entries); an operation at bound $0$ gives the constant $0$; at bound $k+1$ the
    operation is applied to the restrictions at depth $k$ of its arguments. -/)]
def restrictN : ℕ → PView → FExpr ℕ → FExpr ℕ
  | _, _, .const c => .const c
  | _, r, .tab xs vals => .tab xs (restrictVals r xs vals)
  | 0, _, .neg _ => .const 0
  | 0, _, .add _ _ => .const 0
  | 0, _, .mul _ _ => .const 0
  | 0, _, .sum _ => .const 0
  | 0, _, .prod _ => .const 0
  | k + 1, r, .neg a => .neg (restrictN k r a)
  | k + 1, r, .add a b => .add (restrictN k r a) (restrictN k r b)
  | k + 1, r, .mul a b => .mul (restrictN k r a) (restrictN k r b)
  | k + 1, r, .sum es => .sum (es.map (restrictN k r))
  | k + 1, r, .prod es => .prod (es.map (restrictN k r))

section Eq

variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
@[blueprint "uni:restrictcert-override-map"
  (statement := /-- The override by the view $r$ on the renamed variables is the override by $\rho$,
    if $\rho(v)=r(\theta(v))$. -/)]
theorem overrideN_map_eq_overrideList {f : V → ℕ} {ρ : V → Option Bool} {r : PView}
    (hr : ∀ v, ρ v = r.get (f v)) (xs : List V) (a : List Bool) :
    overrideN r (xs.map f) a = Expr.overrideList ρ xs a := by
  simp only [overrideN, Expr.overrideList, List.zipWith_map_left, hr, PView.get]
  congr 1
  funext v b
  split_ifs <;> rfl

omit [DecidableEq V] in
@[blueprint "uni:restrictcert-restrict-vals-tabulate"
  (statement := /-- The restriction by $r$ of the tabulation of a table $f$ on the renamed
    variables $\theta(\mathbf x)$ is the tabulation of $a\mapsto f(a[\rho])$, if
    $\rho(v)=r(\theta(v))$ for every variable $v$. -/)]
theorem restrictVals_tabulate {f : V → ℕ} {ρ : V → Option Bool} {r : PView}
    (hr : ∀ v, ρ v = r.get (f v)) (xs : List V) (g : List Bool → ℤ) :
    restrictVals r (xs.map f) (tabulate xs.length g) =
      tabulate xs.length fun a => g (Expr.overrideList ρ xs a) := by
  have hlen : (Cert.assignments xs.length).length = 2 ^ xs.length :=
    Cert.EncSize.length_assignments _
  apply List.ext_getElem (by simp [tabulate])
  intro k h₁ h₂
  simp only [restrictVals, List.getElem_map, List.getElem_range, tabulate, List.length_map]
  have hk : k < (Cert.assignments xs.length).length := by
    simpa [tabulate, restrictVals] using h₂
  rw [asgIdx_eq_getElem hk, overrideN_map_eq_overrideList hr]
  have hl : (Expr.overrideList ρ xs (Cert.assignments xs.length)[k]).length = xs.length := by
    simp [Expr.overrideList, Cert.mem_assignments.1 (List.getElem_mem hk)]
  exact (tabAt_eq (by simp [hlen]) hl).trans (tabFun_tabulate hl)

omit [DecidableEq V] in
/-- **The restriction at depth `k` is the restriction of the expression**: on the renamed
first-order form of an expression of operation depth at most `k`. -/
@[blueprint "uni:restrictcert-restrictn-ofexpr"
  (statement := /-- For an expression $e$ of the certified calculus over $V$ with
    $\mathrm{od}(e)\le k$, a map $\theta\colon V\to\mathbb N$, a partial assignment $\rho$ and
    the view $r$ of a partial assignment with $\rho(v)=r(\theta(v))$ for every $v$: the
    restriction at depth $k$ by $r$ of the renamed first-order form of $e$ is the renamed
    first-order form of $e^\rho$. -/)]
theorem restrictN_ofExpr {f : V → ℕ} {ρ : V → Option Bool} {r : PView}
    (hr : ∀ v, ρ v = r.get (f v)) :
    ∀ (e : Expr V) (k : ℕ), e.opDepth ≤ k →
      restrictN k r ((ofExpr e).map f) = (ofExpr (e.restrict ρ)).map f := by
  intro e
  induction e using Expr.induction with
  | const c => intro k _; cases k <;> rfl
  | tab xs g =>
    intro k _
    have e1 : restrictN k r ((ofExpr (.tab xs g)).map f) =
        .tab (xs.map f) (restrictVals r (xs.map f) (tabulate xs.length g)) := by
      cases k <;> simp [ofExpr, FExpr.map, restrictN]
    rw [e1, restrictVals_tabulate hr]
    simp [ofExpr, FExpr.map, Expr.restrict]
  | neg a ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth] at hk
    simp only [ofExpr, FExpr.map, restrictN, Expr.restrict, ih k (by omega)]
  | add a b iha ihb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth] at hk
    simp only [ofExpr, FExpr.map, restrictN, Expr.restrict, iha k (by omega), ihb k (by omega)]
  | mul a b iha ihb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth] at hk
    simp only [ofExpr, FExpr.map, restrictN, Expr.restrict, iha k (by omega), ihb k (by omega)]
  | sum es ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth, Nat.add_le_add_iff_right, Expr.opDepthList_le_iff] at hk
    simp only [ofExpr, FExpr.map, restrictN, Expr.restrict, ofExprList_eq_map,
      FExpr.mapList_eq_map, Expr.restrictList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he k (hk e he)
  | prod es ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Expr.opDepth] at hk; omega⟩
    simp only [Expr.opDepth, Nat.add_le_add_iff_right, Expr.opDepthList_le_iff] at hk
    simp only [ofExpr, FExpr.map, restrictN, Expr.restrict, ofExprList_eq_map,
      FExpr.mapList_eq_map, Expr.restrictList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he k (hk e he)

omit [DecidableEq V] in
/-- The image of the judgement of `restrict_eq_cert`. -/
@[blueprint "uni:restrictcert-img-restrict-eq"
  (statement := /-- The renamed first-order form of the judgement
    $\ell_1,\dots,\ell_p\Rightarrow e=e^\rho$ of congruence under literals (for
    $\mathrm{od}(e)\le k$ and $\rho(v)=r(\theta(v))$) is the judgement with the renamed
    literals and the equation of the renamed first-order form $E$ of $e$ with its restriction
    $E^r_k$ at depth $k$. -/)]
theorem img_restrictEq {f : V → ℕ} {ρ : V → Option Bool} {r : PView}
    (hr : ∀ v, ρ v = r.get (f v)) (ps : List (V × Bool)) (e : Expr V) {k : ℕ}
    (hk : e.opDepth ≤ k) :
    (ofJ ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq e (e.restrict ρ)])).map f =
      ⟨ps.map fun p => .lit (f p.1) p.2,
        [.eq ((ofExpr e).map f) (restrictN k r ((ofExpr e).map f))]⟩ := by
  rw [restrictN_ofExpr hr e k hk]
  simp [ofJ, FJudgement.map, ofAtom, FAtom.map]

omit [DecidableEq V] in
@[blueprint "uni:restrictcert-ofexpr-restrict"
  (statement := /-- The first-order form of $e^\rho$ is the restriction of the first-order
    form of $e$, for every expression $e$ and every partial assignment $\rho$. -/)]
theorem ofExpr_restrict (ρ : V → Option Bool) (e : Expr V) :
    ofExpr (e.restrict ρ) = (ofExpr e).restrict ρ := by
  induction e using Expr.induction with
  | const c => rfl
  | tab xs g =>
    simp only [Expr.restrict, ofExpr, FExpr.restrict]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    exact (tabFun_tabulate (by simp [Expr.overrideList, Cert.mem_assignments.1 ha])).symm
  | neg a ih => simp only [Expr.restrict, ofExpr, FExpr.restrict, ih]
  | add a b iha ihb => simp only [Expr.restrict, ofExpr, FExpr.restrict, iha, ihb]
  | mul a b iha ihb => simp only [Expr.restrict, ofExpr, FExpr.restrict, iha, ihb]
  | sum es ih =>
    simp only [Expr.restrict, ofExpr, FExpr.restrict, ofExprList_eq_map,
      Expr.restrictList_eq_map, FExpr.restrictList_eq_map, List.map_map]
    exact congrArg FExpr.sum (List.map_congr_left fun e he => ih e he)
  | prod es ih =>
    simp only [Expr.restrict, ofExpr, FExpr.restrict, ofExprList_eq_map,
      Expr.restrictList_eq_map, FExpr.restrictList_eq_map, List.map_map]
    exact congrArg FExpr.prod (List.map_congr_left fun e he => ih e he)

end Eq

/-! ### The certificate -/

section Cert

variable [PolyTimeCertFOModel]

/-- **The restriction at depth `k` is polynomial-time**, for every constant `k`, on every
input. -/
@[blueprint "uni:restrictcert-restrictn-polytime"
  (statement := /-- In a model for first-order certificates, for every constant $k$ the
    restriction at depth $k$ is a polynomial-time function of the view of the partial
    assignment and of the first-order expression. -/)]
theorem restrictN_polyTime (k : ℕ) : ∀ {α : Type} [HasCode α] {r : α → PView}
    {e : α → FExpr ℕ}, PolyTime r → PolyTime e →
      PolyTime fun x => restrictN k (r x) (e x) := by
  induction k with
  | zero =>
    intro α _ r e hr he
    exact PolyTime.fexprCases (F := fun x e => restrictN 0 (r x) e)
      (f1 := fun _ c => .const c)
      (f2 := fun x xs vals => .tab xs (restrictVals (r x) xs vals))
      (f3 := fun _ _ => .const 0) (f4 := fun _ _ _ => .const 0) (f5 := fun _ _ _ => .const 0)
      (f6 := fun _ _ => .const 0) (f7 := fun _ _ => .const 0)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) he (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  | succ k ih =>
    intro α _ r e hr he
    have h1 := ih (α := α × FExpr ℕ) (r := fun q => r q.1) (e := fun q => q.2) (by fun_prop)
      (by fun_prop)
    have h2 := ih (α := α × (FExpr ℕ × FExpr ℕ)) (r := fun q => r q.1) (e := fun q => q.2.1)
      (by fun_prop) (by fun_prop)
    have h3 := ih (α := α × (FExpr ℕ × FExpr ℕ)) (r := fun q => r q.1) (e := fun q => q.2.2)
      (by fun_prop) (by fun_prop)
    have h4 := ih (α := (α × List (FExpr ℕ)) × FExpr ℕ) (r := fun q => r q.1.1)
      (e := fun q => q.2) (by fun_prop) (by fun_prop)
    have h5 : PolyTime fun q : α × List (FExpr ℕ) => q.2.map (restrictN k (r q.1)) :=
      PolyTime.map (f := fun (q : α × List (FExpr ℕ)) e => restrictN k (r q.1) e) h4
        (by fun_prop)
    exact PolyTime.fexprCases (F := fun x e => restrictN (k + 1) (r x) e)
      (f1 := fun _ c => .const c)
      (f2 := fun x xs vals => .tab xs (restrictVals (r x) xs vals))
      (f3 := fun x a => .neg (restrictN k (r x) a))
      (f4 := fun x a b => .add (restrictN k (r x) a) (restrictN k (r x) b))
      (f5 := fun x a b => .mul (restrictN k (r x) a) (restrictN k (r x) b))
      (f6 := fun x es => .sum (es.map (restrictN k (r x))))
      (f7 := fun x es => .prod (es.map (restrictN k (r x))))
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) he (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- `restrictN` with operands (the form used by `fun_prop`). -/
@[fun_prop, blueprint "uni:restrictcert-restrictn-polytime-fp"
  (statement := /-- The same, with the bound a constant and the operands polynomial-time
    functions. -/)]
theorem restrictN_polyTime' (k : ℕ) {α : Type} [HasCode α] {r : α → PView}
    {e : α → FExpr ℕ} (hr : PolyTime r) (he : PolyTime e) :
    PolyTime fun x => restrictN k (r x) (e x) :=
  restrictN_polyTime k hr he

end Cert

end CertFO

end TC0SubExp
