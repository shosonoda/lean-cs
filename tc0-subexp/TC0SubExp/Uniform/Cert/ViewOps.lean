import TC0SubExp.Uniform.Cert.Erase
import TC0SubExp.Uniform.Compile.EncCert

/-!
# Operations on views of block products (stage U5, part VT)

`Uniform/Cert/View.lean` gives the view `(ℓ, t)` of a block product, the typed representation
`ofView ℓ h t` and the images of its expressions and of `add`, `mul`. The statements of
`Certified/RepAlgebra.lean` and `TableRestrict.lean` apply the operations `restrict`, `smul`,
`neg`, `sub`, `sigma` and `sumRestrict` to such representations, often composed. This module
handles all of them through one predicate:

* `TermIs ℓ h F i a`: the term `i` of a representation `F` (in the layout of the view `ℓ`, over
  any index type) has the first-order view `a` (its coefficient, and for every block the list
  of the `2 ^ q` values of its table, in the order of `Cert.assignments`). From it the images
  of the expressions are first-order: `img_tabExpr_termIs`, `img_termExpr_termIs`,
  `img_toExpr_termIs` (the expression of `F` is `toF ℓ ((enum ι).map v)` for a view `v` of every
  term).
* `TermIs` is preserved by every operation, with a first-order function on the view of the
  term: `termIs_ofView`, `termIs_smul`, `termIs_neg`, `termIs_add_inl/inr`,
  `termIs_sub_inl/inr`, `termIs_mul`, `termIs_sigma`, `termIs_restrict`, `termIs_sumRestrict`.
* The restriction of an expression (`Expr.restrict`, the left side of `toExpr_restrict`) has
  the image of the restricted representation: `ofExpr_restrict_tabExpr`,
  `ofExpr_restrict_termExpr`, `ofExpr_restrict_toExpr` (for every representation; the
  two expressions differ, their first-order forms do not).
* The restriction is first-order through `TView.restrictTerm ℓ r`, with the partial assignment
  as a list `r` of pairs (fixed, value) (`ρ v = r.get v`: a variable beyond the list is free).
  The restricted table is read through `tabAt` (the entry at the position of an assignment in
  the enumeration, found by a search over the positions, so no power of two is computed).
* The views of the operations on `ofView`: `img_toExpr_smul`, `img_toExpr_neg`,
  `img_toExpr_sub`, `img_toExpr_restrict`, `img_restrict_toExpr`, `img_toExpr_sigma` (a family
  of views as a list), with the certificates of the first-order functions.
-/

namespace TC0SubExp

namespace CertFO

open Cert Certified

universe u w

/-! ### Tables: restriction and products on lists of values -/

section Tables

/-- The entry of a list of values at the position of an assignment `b` of `q` variables in
`Cert.assignments q`, found by a search over the positions of the list. -/
@[blueprint "uni:viewops-tab-at"
  (statement := /-- The entry of a list of values $(z_0,z_1,\dots)$ at an assignment
    $b\in\{0,1\}^q$: $z_m$ for the first position $m$ of the list with $a^{(m)}=b$ (the closed
    form of the $m$-th assignment of the enumeration), $0$ if there is none. On a list of
    $2^q$ values it is the table function. -/)]
def tabAt (q : ℕ) (vals : List ℤ) (b : List Bool) : ℤ :=
  (((List.range vals.length).filter fun m => decide (Cert.asgIdx q m = b)).map
    fun m => vals.getD m 0).headD 0

/-- The view of a partial assignment: for every variable a pair (fixed, value). -/
@[blueprint "uni:viewops-pview"
  (statement := /-- The \emph{view of a partial assignment} of the variables $0,1,\dots$ is a
    list of pairs $(\phi_v,b_v)$ of truth values: the variable $v$ is fixed to $b_v$ if
    $\phi_v=1$, and free if $\phi_v=0$ or if $v$ is beyond the list. -/)]
abbrev PView : Type := List (Bool × Bool)

/-- The partial assignment of a view. -/
@[blueprint "uni:viewops-pview-get"
  (statement := /-- The value in $\{0,1,\ast\}$ of the variable $v$ under the view of a
    partial assignment. -/)]
def PView.get (r : PView) (v : ℕ) : Option Bool :=
  if (r.getD v (false, false)).1 then some (r.getD v (false, false)).2 else none

/-- The values of the variables `xs` (as numbers) under the partial assignment `r`,
overriding `a`. -/
@[blueprint "uni:viewops-override-n"
  (statement := /-- For a partial assignment given as a list $r$ of values in
    $\{0,1,\ast\}$ (the variables beyond the list are free), a list of variables
    $x_1,\dots,x_q$ and $a\in\{0,1\}^q$: the list $a[r]$ with the entries $r_{x_i}$ for the
    fixed variables and $a_i$ otherwise. -/)]
def overrideN (r : PView) (xs : List ℕ) (a : List Bool) : List Bool :=
  List.zipWith (fun x b => if (r.getD x (false, false)).1 then (r.getD x (false, false)).2 else b)
    xs a

/-- The list of values of a table on the variables `xs` restricted by `r`. -/
@[blueprint "uni:viewops-restrict-vals"
  (statement := /-- The restriction of a list of values on the variables $x_1,\dots,x_q$ by a
    partial assignment $r$: the entry at the $k$-th assignment $a^{(k)}$ is the entry of the
    list at $a^{(k)}[r]$. -/)]
def restrictVals (r : PView) (xs : List ℕ) (vals : List ℤ) : List ℤ :=
  (List.range vals.length).map fun k =>
    tabAt xs.length vals (overrideN r xs (Cert.asgIdx xs.length k))

@[simp, blueprint "uni:viewops-length-restrict-vals"
  (statement := /-- A restricted list of values has the length of the list. -/)]
theorem length_restrictVals (r : PView) (xs : List ℕ) (vals : List ℤ) :
    (restrictVals r xs vals).length = vals.length := by
  simp [restrictVals]

theorem asgIdx_eq_getElem {q k : ℕ} (hk : k < (Cert.assignments q).length) :
    Cert.asgIdx q k = (Cert.assignments q)[k] := by
  simp [Cert.assignments_eq_map]

@[blueprint "uni:viewops-tab-at-eq"
  (statement := /-- On a list of $2^q$ values and an assignment of $q$ variables, the search
    gives the table function. -/)]
theorem tabAt_eq {q : ℕ} {vals : List ℤ} {b : List Bool} (hv : vals.length = 2 ^ q)
    (hb : b.length = q) : tabAt q vals b = tabFun q vals b := by
  have hlen : (Cert.assignments q).length = 2 ^ q := Cert.EncSize.length_assignments q
  obtain ⟨m, hm, hmb⟩ := List.getElem_of_mem (Cert.mem_assignments.2 hb)
  have hmem : m ∈ (List.range vals.length).filter fun m => decide (Cert.asgIdx q m = b) := by
    rw [List.mem_filter, List.mem_range, asgIdx_eq_getElem hm, hmb]
    exact ⟨by omega, by simp⟩
  cases hl : (List.range vals.length).filter fun m => decide (Cert.asgIdx q m = b) with
  | nil => rw [hl] at hmem; simp at hmem
  | cons m' l =>
    have hm' : m' ∈ (List.range vals.length).filter fun m => decide (Cert.asgIdx q m = b) := by
      rw [hl]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range, decide_eq_true_iff] at hm'
    have hm'' : m' < (Cert.assignments q).length := by omega
    simp only [tabAt, hl, List.map_cons, List.headD_cons]
    rw [← hm'.2, asgIdx_eq_getElem hm'', tabFun_getElem hm'',
      List.take_of_length_le (by omega)]

@[blueprint "uni:viewops-tab-fun-restrict-vals"
  (statement := /-- The table function of a restricted list of $2^q$ values at an assignment
    $b$ is the table function of the list at $b[r]$. -/)]
theorem tabFun_restrictVals {r : PView} {xs : List ℕ} {vals : List ℤ}
    {b : List Bool} (hv : vals.length = 2 ^ xs.length) (hb : b.length = xs.length) :
    tabFun xs.length (restrictVals r xs vals) b = tabFun xs.length vals (overrideN r xs b) := by
  have hlen : (Cert.assignments xs.length).length = 2 ^ xs.length :=
    Cert.EncSize.length_assignments _
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Cert.mem_assignments.2 hb)
  rw [tabFun_getElem hk, List.take_of_length_le (by simp [hv]), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
  simp only [restrictVals, List.getElem_map, List.getElem_range]
  rw [asgIdx_eq_getElem hk, tabAt_eq hv (by simp [overrideN, hb])]

@[blueprint "uni:viewops-tab-fun-zip-with"
  (statement := /-- The product of the table functions of two lists of $2^q$ values is the
    table function of the entrywise product. -/)]
theorem tabFun_zipWith_mul {q : ℕ} {u w : List ℤ} {b : List Bool} (hu : u.length = 2 ^ q)
    (hw : w.length = 2 ^ q) (hb : b.length = q) :
    tabFun q u b * tabFun q w b = tabFun q (List.zipWith (· * ·) u w) b := by
  have hlen : (Cert.assignments q).length = 2 ^ q := Cert.EncSize.length_assignments q
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Cert.mem_assignments.2 hb)
  rw [tabFun_getElem hk, tabFun_getElem hk, tabFun_getElem hk,
    List.take_of_length_le (by omega), List.take_of_length_le (by omega),
    List.take_of_length_le (by simp; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

@[blueprint "uni:viewops-override-n-map"
  (statement := /-- The override of the values of a list of variables of
    $\{0,\dots,n-1\}$ under an assignment $\sigma$, as numbers. -/)]
theorem overrideN_map {n : ℕ} (r : PView) (xs : List (Fin n)) (σ : Fin n → Bool) :
    overrideN r (xs.map Fin.val) (xs.map σ) = xs.map fun v => (r.get v.1).getD (σ v) := by
  simp only [overrideN, List.zipWith_map, List.zipWith_self, PView.get]
  refine List.map_congr_left fun v _ => ?_
  split_ifs <;> rfl

end Tables

/-! ### The restriction of the expression of a representation -/

section RestrictExpr

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L}
  {ι : Type w}

omit [Fintype X] [FinEnum X] in
@[blueprint "uni:viewops-assign-of-override"
  (statement := /-- For a variable $v$ of the list $\mathbf x$ and $a\in\{0,1\}^{|\mathbf x|}$,
    the assignment $\mathbf x\mapsto a[\rho]$ takes at $v$ the value $\rho(v)$ if $v$ is fixed
    and the value of $\mathbf x\mapsto a$ otherwise. -/)]
theorem assignOf_overrideList (ρ : X → Option Bool) {xs : List X} {a : List Bool}
    (ha : a.length = xs.length) {v : X} (hv : v ∈ xs) :
    assignOf xs (Expr.overrideList ρ xs a) v = (ρ v).getD (assignOf xs a v) := by
  have hi : xs.idxOf v < xs.length := List.idxOf_lt_length_iff.2 hv
  simp only [assignOf, Expr.overrideList, List.getElem?_zipWith, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show xs.idxOf v < a.length by omega)]
  simp [List.getElem_idxOf hi]

omit [Fintype X] in
@[simp, blueprint "uni:viewops-of-expr-restrict-tab"
  (statement := /-- The first-order form of the restriction $\mathrm{Tab}_{f_{ij}}(X_j)^\rho$
    of a table term of a representation is the first-order form of the table term of the
    restricted representation. -/)]
theorem ofExpr_restrict_tabExpr (F : BlockProduct blk ι) (ρ : X → Option Bool) (i : ι)
    (j : Fin L) : ofExpr ((F.tabExpr i j).restrict ρ) = ofExpr ((F.restrict ρ).tabExpr i j) := by
  simp only [BlockProduct.tabExpr, tabOf, Expr.restrict, ofExpr, tabulate]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have hal := Cert.mem_assignments.1 ha
  simp only [BlockProduct.restrict]
  congr 1
  funext v
  exact assignOf_overrideList ρ hal ((Layout.mem_blockVars _ _ _).2 v.2)

omit [Fintype X] in
@[simp, blueprint "uni:viewops-of-expr-restrict-term"
  (statement := /-- The first-order form of the restriction of the expression of a term is
    the first-order form of the term of the restricted representation. -/)]
theorem ofExpr_restrict_termExpr (F : BlockProduct blk ι) (ρ : X → Option Bool) (i : ι) :
    ofExpr ((F.termExpr i).restrict ρ) = ofExpr ((F.restrict ρ).termExpr i) := by
  simp only [BlockProduct.termExpr, Expr.restrict, Expr.restrictList_eq_map, ofExpr,
    ofExprList_eq_map, List.map_map]
  refine congrArg (FExpr.mul _) (congrArg FExpr.prod (List.map_congr_left fun j _ => ?_))
  exact ofExpr_restrict_tabExpr F ρ i j

omit [Fintype X] in
@[simp, blueprint "uni:viewops-of-expr-restrict-to-expr"
  (statement := /-- The first-order form of the restriction $[\![F]\!]^\rho$ is the
    first-order form of $[\![F^\rho]\!]$. -/)]
theorem ofExpr_restrict_toExpr [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool) : ofExpr (F.toExpr.restrict ρ) = ofExpr (F.restrict ρ).toExpr := by
  simp only [BlockProduct.toExpr, Expr.restrict, Expr.restrictList_eq_map, ofExpr,
    ofExprList_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  exact ofExpr_restrict_termExpr F ρ i

end RestrictExpr

/-! ### Views of terms -/

namespace TView

/-- The scalar multiple of a term: the coefficient multiplied by `c`. -/
@[blueprint "uni:viewops-smul-term"
  (statement := /-- The view of the term of $c\cdot F$: the coefficient multiplied by $c$, the
    tables unchanged. -/)]
def smulTerm (c : ℤ) (a : ℤ × List (List ℤ)) : ℤ × List (List ℤ) := (c * a.1, a.2)

/-- The view of a scalar multiple. -/
@[blueprint "uni:viewops-tview-smul"
  (statement := /-- The view of $c\cdot F$: every term multiplied by $c$. -/)]
def smul (c : ℤ) (t : TView) : TView := t.map (smulTerm c)

/-- The restriction of a term by a partial assignment given as a list. -/
@[blueprint "uni:viewops-restrict-term"
  (statement := /-- The view of the term of the restriction $F^r$: the same coefficient and, for
    every block $j<L$, the restriction by $r$ of the list of values on the variables of the
    block. -/)]
def restrictTerm (ℓ : LView) (r : PView) (a : ℤ × List (List ℤ)) :
    ℤ × List (List ℤ) :=
  (a.1, (List.range ℓ.1).map fun j => restrictVals r (ℓ.blockVarsN j) (a.2.getD j []))

/-- The view of a restriction. -/
@[blueprint "uni:viewops-tview-restrict"
  (statement := /-- The view of the restriction $F^r$: every term restricted. -/)]
def restrict (ℓ : LView) (r : PView) (t : TView) : TView :=
  t.map (restrictTerm ℓ r)

@[blueprint "uni:viewops-wf-smul"
  (statement := /-- A scalar multiple of a well-formed view is well formed. -/)]
theorem WF.smul {ℓ : LView} {t : TView} (ht : WF ℓ t) (c : ℤ) : WF ℓ (TView.smul c t) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact ht b hb

theorem getD_map_range {β : Type u} (n j : ℕ) (g : ℕ → β) (d : β) (hj : j < n) :
    ((List.range n).map g).getD j d = g j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hj]

@[blueprint "uni:viewops-wf-restrict"
  (statement := /-- A restriction of a well-formed view is well formed. -/)]
theorem WF.restrict {ℓ : LView} {t : TView} (ht : WF ℓ t) (r : PView) :
    WF ℓ (TView.restrict ℓ r t) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  refine ⟨by simp [restrictTerm], fun j hj => ?_⟩
  simp only [restrictTerm]
  rw [getD_map_range _ _ _ _ hj, length_restrictVals]
  exact (ht b hb).2 j hj

end TView

section TermIs

variable (ℓ : LView) (h : ℓ.OK)

/-- The term `i` of a representation in the layout of `ℓ` has the view `a`: its coefficient is
`a.1`, and the table of every block `j` is the table function of the list `a.2.getD j []` of
`2 ^ q` values, read on the variables of the block. -/
@[blueprint "uni:viewops-term-is"
  (statement := /-- The term $i$ of a representation $F$ in the layout of a view $(L,\mathbf b)$
    \emph{has the view} $(u,(\mathbf f_j)_j)$ if $u_i=u$ and, for every block $j<L$, the list
    $\mathbf f_j$ has $2^{|X_j|}$ entries and $f_{ij}(x|_{X_j})$ is the entry of
    $\mathbf f_j$ at the values $x(X_j)$ of the variables of the block. -/)]
def TermIs {ι : Type w} (F : BlockProduct (ℓ.blk h) ι) (i : ι) (a : ℤ × List (List ℤ)) :
    Prop :=
  F.coeff i = a.1 ∧ ∀ j : Fin ℓ.1, (a.2.getD j []).length = 2 ^ (ℓ.blockVarsN j).length ∧
    ∀ σ : Fin ℓ.2.length → Bool, F.tab i j (Layout.restr (ℓ.blk h) j σ) =
      tabFun (ℓ.blockVarsN j).length (a.2.getD j []) ((Layout.blockVars (ℓ.blk h) j).map σ)

variable {ℓ h}

/-! #### Images of the expressions -/

@[blueprint "uni:viewops-img-tab-term-is"
  (statement := /-- If the term $i$ has the view $(u,(\mathbf f_j)_j)$, the erased first-order
    form of $\mathrm{Tab}_{f_{ij}}(X_j)$ is the table term on the variables of the block with
    the list $\mathbf f_j$. -/)]
theorem img_tabExpr_termIs {ι : Type w} {F : BlockProduct (ℓ.blk h) ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a) (j : Fin ℓ.1) :
    (ofExpr (F.tabExpr i j)).map Fin.val = .tab (ℓ.blockVarsN j) (a.2.getD j []) := by
  rw [img_tabExpr_of ℓ h F i j (tabFun (ℓ.blockVarsN j).length (a.2.getD j []))
    fun σ => (hF.2 j).2 σ, tabulate_tabFun (hF.2 j).1]

@[blueprint "uni:viewops-img-term-term-is"
  (statement := /-- If the term $i$ has the view $a$, its erased first-order form is the
    expression of the term $a$. -/)]
theorem img_termExpr_termIs {ι : Type w} {F : BlockProduct (ℓ.blk h) ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a) :
    (ofExpr (F.termExpr i)).map Fin.val = termOf ℓ a := by
  rw [img_termExpr_of ℓ h F i (fun j => a.2.getD j []) fun j => img_tabExpr_termIs hF j, hF.1]
  simp only [termOf]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  rw [TView.getD_map_range _ _ _ _ (List.mem_range.1 hj)]

@[blueprint "uni:viewops-img-to-expr-term-is"
  (statement := /-- If every term $i$ of $F$ has the view $v(i)$, the erased first-order form of
    $[\![F]\!]$ is the expression of the view $(v(i))_i$ in the enumeration of the terms. -/)]
theorem img_toExpr_termIs {ι : Type w} [Fintype ι] [FinEnum ι] {F : BlockProduct (ℓ.blk h) ι}
    {v : ι → ℤ × List (List ℤ)} (hF : ∀ i, TermIs ℓ h F i (v i)) :
    (ofExpr F.toExpr).map Fin.val = toF ℓ ((enum ι).map v) := by
  simp only [BlockProduct.toExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map, toF]
  congr 1
  exact List.map_congr_left fun i _ => img_termExpr_termIs (hF i)

@[blueprint "uni:viewops-img-to-expr-map"
  (statement := /-- If the term $i$ of a representation over $\{0,\dots,|t|-1\}$ has the view
    $g(t_i)$ for a view $t$ and a first-order function $g$ of terms, the erased form of its
    expression is the expression of the view $(g(t_i))_i$. -/)]
theorem img_toExpr_map {t : TView} {F : BlockProduct (ℓ.blk h) (Fin t.length)}
    (g : ℤ × List (List ℤ) → ℤ × List (List ℤ)) (hF : ∀ i, TermIs ℓ h F i (g t[i])) :
    (ofExpr F.toExpr).map Fin.val = toF ℓ (t.map g) := by
  rw [img_toExpr_termIs hF, enum_fin, map_finRange_getElem]

@[blueprint "uni:viewops-img-to-expr-map-sum"
  (statement := /-- The same for a representation over the disjoint union of the index sets of
    two views $t$, $t'$, with first-order functions $g$, $g'$: the view
    $(g(t_i))_i$ followed by $(g'(t'_i))_i$. -/)]
theorem img_toExpr_map_sum {t t' : TView}
    {F : BlockProduct (ℓ.blk h) (Fin t.length ⊕ Fin t'.length)}
    (g g' : ℤ × List (List ℤ) → ℤ × List (List ℤ))
    (hF : ∀ i, TermIs ℓ h F (.inl i) (g t[i])) (hF' : ∀ i, TermIs ℓ h F (.inr i) (g' t'[i])) :
    (ofExpr F.toExpr).map Fin.val = toF ℓ (t.map g ++ t'.map g') := by
  rw [img_toExpr_termIs (v := Sum.elim (fun i => g t[i]) fun i => g' t'[i])
    fun i => i.rec hF hF', enum_sum, enum_fin, enum_fin, List.map_append, List.map_map,
    List.map_map]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, map_finRange_getElem]

/-! #### The operations -/

@[blueprint "uni:viewops-term-is-of-view"
  (statement := /-- The term $i$ of the representation of a well-formed view $t$ has the view
    $t_i$. -/)]
theorem termIs_ofView {t : TView} (ht : TView.WF ℓ t) (i : Fin t.length) :
    TermIs ℓ h (ofView ℓ h t) i t[i] := by
  refine ⟨rfl, fun j => ⟨(ht t[i] (List.getElem_mem _)).2 j j.2, fun σ => ?_⟩⟩
  simp only [ofView, LView.length_blockVars]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp [Layout.extend, Layout.restr, (Layout.mem_blockVars _ _ _).1 hx]

@[blueprint "uni:viewops-term-is-smul"
  (statement := /-- The term $i$ of $c\cdot F$ has the view of the term $i$ of $F$ with the
    coefficient multiplied by $c$. -/)]
theorem termIs_smul {ι : Type w} {F : BlockProduct (ℓ.blk h) ι} {i : ι} {a : ℤ × List (List ℤ)}
    (hF : TermIs ℓ h F i a) (c : ℤ) : TermIs ℓ h (F.smul c) i (TView.smulTerm c a) :=
  ⟨by simp [BlockProduct.smul, TView.smulTerm, hF.1], hF.2⟩

@[blueprint "uni:viewops-term-is-neg"
  (statement := /-- The term $i$ of $-F$ has the view of the term $i$ of $F$ with the
    coefficient multiplied by $-1$. -/)]
theorem termIs_neg {ι : Type w} {F : BlockProduct (ℓ.blk h) ι} {i : ι} {a : ℤ × List (List ℤ)}
    (hF : TermIs ℓ h F i a) : TermIs ℓ h F.neg i (TView.smulTerm (-1) a) :=
  termIs_smul hF (-1)

@[blueprint "uni:viewops-term-is-add-inl"
  (statement := /-- A term of $F+G$ that comes from $F$ has the view of that term of $F$. -/)]
theorem termIs_add_inl {ι κ : Type w} {F : BlockProduct (ℓ.blk h) ι}
    (G : BlockProduct (ℓ.blk h) κ) {i : ι} {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a) :
    TermIs ℓ h (F.add G) (.inl i) a := hF

@[blueprint "uni:viewops-term-is-add-inr"
  (statement := /-- A term of $F+G$ that comes from $G$ has the view of that term of $G$. -/)]
theorem termIs_add_inr {ι κ : Type w} (F : BlockProduct (ℓ.blk h) ι)
    {G : BlockProduct (ℓ.blk h) κ} {i : κ} {a : ℤ × List (List ℤ)} (hG : TermIs ℓ h G i a) :
    TermIs ℓ h (F.add G) (.inr i) a := hG

@[blueprint "uni:viewops-term-is-sub-inl"
  (statement := /-- A term of $F-G$ that comes from $F$ has the view of that term of $F$. -/)]
theorem termIs_sub_inl {ι κ : Type w} {F : BlockProduct (ℓ.blk h) ι}
    (G : BlockProduct (ℓ.blk h) κ) {i : ι} {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a) :
    TermIs ℓ h (F.sub G) (.inl i) a := hF

@[blueprint "uni:viewops-term-is-sub-inr"
  (statement := /-- A term of $F-G$ that comes from $G$ has the view of that term of $G$ with
    the coefficient multiplied by $-1$. -/)]
theorem termIs_sub_inr {ι κ : Type w} (F : BlockProduct (ℓ.blk h) ι)
    {G : BlockProduct (ℓ.blk h) κ} {i : κ} {a : ℤ × List (List ℤ)} (hG : TermIs ℓ h G i a) :
    TermIs ℓ h (F.sub G) (.inr i) (TView.smulTerm (-1) a) := termIs_neg hG

@[blueprint "uni:viewops-term-is-sigma"
  (statement := /-- The term $(k,i)$ of $\sum_kF_k$ has the view of the term $i$ of
    $F_k$. -/)]
theorem termIs_sigma {κ : Type w} {ι : κ → Type w} (F : (k : κ) → BlockProduct (ℓ.blk h) (ι k))
    {k : κ} {i : ι k} {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h (F k) i a) :
    TermIs ℓ h (BlockProduct.sigma F) ⟨k, i⟩ a := hF

theorem getD_zipWith_of_length {u w : List (List ℤ)} {j q : ℕ}
    (hu : (u.getD j []).length = 2 ^ q) (hw : (w.getD j []).length = 2 ^ q) :
    (List.zipWith (List.zipWith (· * ·)) u w).getD j [] =
      List.zipWith (· * ·) (u.getD j []) (w.getD j []) := by
  have hpos : 0 < 2 ^ q := Nat.two_pow_pos q
  have hju : j < u.length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at hu
    simp at hu
    omega
  have hjw : j < w.length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at hw
    simp at hw
    omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hju,
    List.getElem?_eq_getElem hjw]
  rfl

@[blueprint "uni:viewops-term-is-mul"
  (statement := /-- The term $(i,i')$ of $F\cdot G$ has the product of the views of the terms
    $i$ of $F$ and $i'$ of $G$. -/)]
theorem termIs_mul {ι κ : Type w} {F : BlockProduct (ℓ.blk h) ι} {G : BlockProduct (ℓ.blk h) κ}
    {i : ι} {i' : κ} {a b : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a)
    (hG : TermIs ℓ h G i' b) : TermIs ℓ h (F.mul G) (i, i') (TView.mulTerm a b) := by
  refine ⟨by simp [BlockProduct.mul, TView.mulTerm, hF.1, hG.1], fun j => ?_⟩
  have e := getD_zipWith_of_length (hF.2 j).1 (hG.2 j).1
  refine ⟨?_, fun σ => ?_⟩
  · simp only [TView.mulTerm, e, List.length_zipWith, (hF.2 j).1, (hG.2 j).1, min_self]
  · simp only [BlockProduct.mul, TView.mulTerm, e]
    rw [(hF.2 j).2 σ, (hG.2 j).2 σ,
      tabFun_zipWith_mul (hF.2 j).1 (hG.2 j).1 (by simp [LView.length_blockVars])]

@[blueprint "uni:viewops-term-is-restrict"
  (statement := /-- For a partial assignment $\rho$ given by the list $r$
    ($\rho(v)=r_v$, free beyond the list), the term $i$ of $F^\rho$ has the restriction by $r$
    of the view of the term $i$ of $F$. -/)]
theorem termIs_restrict {ι : Type w} {F : BlockProduct (ℓ.blk h) ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a) {ρ : Fin ℓ.2.length → Option Bool}
    {r : PView} (hr : ∀ v, ρ v = r.get v.1) :
    TermIs ℓ h (F.restrict ρ) i (TView.restrictTerm ℓ r a) := by
  refine ⟨hF.1, fun j => ?_⟩
  have e : (TView.restrictTerm ℓ r a).2.getD j [] =
      restrictVals r (ℓ.blockVarsN j) (a.2.getD j []) := TView.getD_map_range _ _ _ _ j.2
  rw [e, length_restrictVals]
  refine ⟨(hF.2 j).1, fun σ => ?_⟩
  change F.tab i j (Layout.restr (ℓ.blk h) j fun v => (ρ v).getD (σ v)) = _
  rw [(hF.2 j).2, tabFun_restrictVals (hF.2 j).1 (by simp [LView.length_blockVars]),
    ← LView.map_blockVars ℓ h j, overrideN_map]
  simp only [hr]

@[blueprint "uni:viewops-term-is-sum-restrict"
  (statement := /-- The term $(a,i)$ of $\sum_af^{S\mapsto a}$ has the restriction by $r$ of
    the view of the term $i$ of $F$, for the list $r$ of the partial assignment
    $S\mapsto a$. -/)]
theorem termIs_sumRestrict {ι : Type w} {F : BlockProduct (ℓ.blk h) ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a) (S : Finset (Fin ℓ.2.length))
    (α : S → Bool) {r : PView} (hr : ∀ v, Layout.fix S α v = r.get v.1) :
    TermIs ℓ h (F.sumRestrict S) ⟨α, i⟩ (TView.restrictTerm ℓ r a) :=
  termIs_restrict hF hr

end TermIs

/-! ### The enumeration of a dependent sum -/

@[simp, blueprint "uni:viewops-enum-sigma"
  (statement := /-- The enumeration of a dependent sum $\Sigma_{k}\iota_k$ is the concatenation
    over the enumeration of the $k$ of the enumerations of $\iota_k$. -/)]
theorem enum_sigma {κ : Type u} (ι : κ → Type w) [FinEnum κ] [∀ k, FinEnum (ι k)] :
    enum (Σ k, ι k) = (enum κ).flatMap fun k => (enum (ι k)).map (Sigma.mk k) := by
  rw [enum, FinEnum.instSigma, toList_ofList, List.Nodup.dedup]
  · rfl
  · refine List.nodup_flatMap.2 ⟨fun k _ => (nodup_enum _).map sigma_mk_injective, ?_⟩
    refine (nodup_enum κ).imp fun {k k'} hne => List.disjoint_left.2 fun {x} hx hy => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, _, hb⟩ := List.mem_map.1 hy
    exact hne (congrArg Sigma.fst hb).symm

/-! ### The operations on the representations of views -/

section OfView

variable (ℓ : LView) (h : ℓ.OK)

@[simp, blueprint "uni:viewops-img-to-expr-smul"
  (statement := /-- The erased form of $[\![c\cdot F]\!]$ for the representation $F$ of a
    well-formed view $t$ is the expression of the view $c\cdot t$. -/)]
theorem img_toExpr_smul {t : TView} (ht : TView.WF ℓ t) (c : ℤ) :
    (ofExpr ((ofView ℓ h t).smul c).toExpr).map Fin.val = toF ℓ (TView.smul c t) := by
  rw [img_toExpr_termIs (v := fun i => TView.smulTerm c t[i])
    fun i => termIs_smul (termIs_ofView ht i) c, enum_fin, map_finRange_getElem]
  rfl

@[simp, blueprint "uni:viewops-img-to-expr-neg"
  (statement := /-- The erased form of $[\![-F]\!]$ for the representation $F$ of a
    well-formed view $t$ is the expression of the view $(-1)\cdot t$. -/)]
theorem img_toExpr_neg {t : TView} (ht : TView.WF ℓ t) :
    (ofExpr (ofView ℓ h t).neg.toExpr).map Fin.val = toF ℓ (TView.smul (-1) t) :=
  img_toExpr_smul ℓ h ht (-1)

@[simp, blueprint "uni:viewops-img-to-expr-sub"
  (statement := /-- The erased form of $[\![F-G]\!]$ for the representations of two
    well-formed views $t$, $t'$ is the expression of the view $t$ followed by
    $(-1)\cdot t'$. -/)]
theorem img_toExpr_sub {t t' : TView} (ht : TView.WF ℓ t) (ht' : TView.WF ℓ t') :
    (ofExpr ((ofView ℓ h t).sub (ofView ℓ h t')).toExpr).map Fin.val =
      toF ℓ (t ++ TView.smul (-1) t') := by
  rw [img_toExpr_termIs (v := Sum.elim (fun i => t[i]) fun i => TView.smulTerm (-1) t'[i])
    fun i => i.rec (fun i => termIs_sub_inl _ (termIs_ofView ht i))
      fun i => termIs_sub_inr _ (termIs_ofView ht' i), enum_sum, enum_fin, enum_fin,
    List.map_append, List.map_map, List.map_map]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, map_finRange_getElem]
  rw [show (List.finRange t.length).map (fun i => t[i]) = t from
    (map_finRange_getElem t id).trans (List.map_id t)]
  rfl

@[simp, blueprint "uni:viewops-img-to-expr-restrict"
  (statement := /-- The erased form of $[\![F^\rho]\!]$ for the representation $F$ of a
    well-formed view $t$ and a partial assignment $\rho$ given by the list $r$ is the
    expression of the restricted view. -/)]
theorem img_toExpr_restrict {t : TView} (ht : TView.WF ℓ t) {ρ : Fin ℓ.2.length → Option Bool}
    {r : PView} (hr : ∀ v, ρ v = r.get v.1) :
    (ofExpr ((ofView ℓ h t).restrict ρ).toExpr).map Fin.val = toF ℓ (TView.restrict ℓ r t) := by
  rw [img_toExpr_termIs (v := fun i => TView.restrictTerm ℓ r t[i])
    fun i => termIs_restrict (termIs_ofView ht i) hr, enum_fin, map_finRange_getElem]
  rfl

@[simp, blueprint "uni:viewops-img-restrict-to-expr"
  (statement := /-- The erased form of the restriction $[\![F]\!]^\rho$ of the expression of
    the representation of a well-formed view is the expression of the restricted view. -/)]
theorem img_restrict_toExpr {t : TView} (ht : TView.WF ℓ t) {ρ : Fin ℓ.2.length → Option Bool}
    {r : PView} (hr : ∀ v, ρ v = r.get v.1) :
    (ofExpr ((ofView ℓ h t).toExpr.restrict ρ)).map Fin.val = toF ℓ (TView.restrict ℓ r t) := by
  rw [ofExpr_restrict_toExpr, img_toExpr_restrict ℓ h ht hr]

@[simp, blueprint "uni:viewops-img-term-restrict"
  (statement := /-- The erased forms of the term $i$ of $F^\rho$ and of the restriction of the
    term $i$ of $F$, for the representation $F$ of a well-formed view, are the expression of
    the restricted term of the view. -/)]
theorem img_termExpr_restrict {t : TView} (ht : TView.WF ℓ t) {ρ : Fin ℓ.2.length → Option Bool}
    {r : PView} (hr : ∀ v, ρ v = r.get v.1) (i : Fin t.length) :
    (ofExpr (((ofView ℓ h t).restrict ρ).termExpr i)).map Fin.val =
        termOf ℓ (TView.restrictTerm ℓ r t[i]) ∧
      (ofExpr (((ofView ℓ h t).termExpr i).restrict ρ)).map Fin.val =
        termOf ℓ (TView.restrictTerm ℓ r t[i]) := by
  have e := img_termExpr_termIs (termIs_restrict (termIs_ofView (h := h) ht i) hr)
  exact ⟨e, by rw [ofExpr_restrict_termExpr, e]⟩

@[blueprint "uni:viewops-img-to-expr-sigma"
  (statement := /-- For a family $(F_k)_{k<m}$ of representations whose term $i$ of $F_k$ has
    the view $v_k(i)$, the erased form of $[\![\sum_kF_k]\!]$ is the expression of the
    concatenation of the views $(v_k(i))_{i}$ over $k<m$. -/)]
theorem img_toExpr_sigma {m : ℕ} {n : Fin m → ℕ}
    {F : (k : Fin m) → BlockProduct (ℓ.blk h) (Fin (n k))}
    {v : (k : Fin m) → Fin (n k) → ℤ × List (List ℤ)} (hF : ∀ k i, TermIs ℓ h (F k) i (v k i)) :
    (ofExpr (BlockProduct.sigma F).toExpr).map Fin.val =
      toF ℓ ((List.finRange m).flatMap fun k => (List.finRange (n k)).map (v k)) := by
  rw [img_toExpr_termIs (v := fun p => v p.1 p.2) fun p => termIs_sigma F (hF p.1 p.2),
    enum_sigma, enum_fin, List.map_flatMap]
  simp only [enum_fin, List.map_map, Function.comp_def]

@[simp, blueprint "uni:viewops-img-to-expr-sigma-views"
  (statement := /-- The erased form of $[\![\sum_kF_k]\!]$ for the representations $F_k$ of a
    list of well-formed views $t_0,\dots,t_{m-1}$ is the expression of their
    concatenation. -/)]
theorem img_toExpr_sigma_views {ts : List TView} (hts : ∀ t ∈ ts, TView.WF ℓ t) :
    (ofExpr (BlockProduct.sigma fun k : Fin ts.length => ofView ℓ h ts[k]).toExpr).map
      Fin.val = toF ℓ ts.flatten := by
  rw [img_toExpr_sigma ℓ h (v := fun k i => ts[k][i])
    fun k i => termIs_ofView (hts _ (List.getElem_mem _)) i]
  congr 1
  have e : ts = (List.finRange ts.length).map fun k => ts[k] :=
    ((map_finRange_getElem ts id).trans (List.map_id _)).symm
  conv_rhs => rw [← List.flatMap_id, e]
  rw [List.flatMap_map]
  refine congrArg (fun g => List.flatMap g _) (funext fun k : Fin ts.length => ?_)
  exact (map_finRange_getElem ts[k] id).trans (List.map_id _)

end OfView

/-! ### Certificates of the first-order functions -/

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:viewops-tab-at-poly-time"
  (statement := /-- The search of the entry of an assignment is polynomial-time. -/)]
theorem tabAt_polyTime {q : α → ℕ} {vals : α → List ℤ} {b : α → List Bool} (hq : PolyTime q)
    (hv : PolyTime vals) (hb : PolyTime b) :
    PolyTime fun x => tabAt (q x) (vals x) (b x) := by
  unfold tabAt
  have hf : PolyTime fun x => (List.range (vals x).length).filter
      fun m => decide (Cert.asgIdx (q x) m = b x) :=
    PolyTime.filter (p := fun x m => decide (Cert.asgIdx (q x) m = b x)) (by fun_prop)
      (by fun_prop)
  fun_prop

@[fun_prop, blueprint "uni:viewops-override-n-poly-time"
  (statement := /-- The override of a list of values by a partial assignment given as a list
    is polynomial-time. -/)]
theorem overrideN_polyTime {r : α → PView} {xs : α → List ℕ} {a : α → List Bool}
    (hr : PolyTime r) (hxs : PolyTime xs) (ha : PolyTime a) :
    PolyTime fun x => overrideN (r x) (xs x) (a x) := by
  unfold overrideN
  fun_prop

@[fun_prop, blueprint "uni:viewops-restrict-vals-poly-time"
  (statement := /-- The restriction of a list of values is polynomial-time. -/)]
theorem restrictVals_polyTime {r : α → PView} {xs : α → List ℕ}
    {vals : α → List ℤ} (hr : PolyTime r) (hxs : PolyTime xs) (hv : PolyTime vals) :
    PolyTime fun x => restrictVals (r x) (xs x) (vals x) := by
  unfold restrictVals
  fun_prop

@[fun_prop, blueprint "uni:viewops-restrict-term-poly-time"
  (statement := /-- The restriction of a term of a view is polynomial-time. -/)]
theorem restrictTerm_polyTime {ℓ : α → LView} {r : α → PView}
    {a : α → ℤ × List (List ℤ)} (hℓ : PolyTime ℓ) (hr : PolyTime r) (ha : PolyTime a) :
    PolyTime fun x => TView.restrictTerm (ℓ x) (r x) (a x) := by
  unfold TView.restrictTerm
  fun_prop

@[fun_prop, blueprint "uni:viewops-tview-restrict-poly-time"
  (statement := /-- The restriction of a view is polynomial-time. -/)]
theorem tviewRestrict_polyTime {ℓ : α → LView} {r : α → PView} {t : α → TView}
    (hℓ : PolyTime ℓ) (hr : PolyTime r) (ht : PolyTime t) :
    PolyTime fun x => TView.restrict (ℓ x) (r x) (t x) := by
  unfold TView.restrict
  fun_prop

@[fun_prop, blueprint "uni:viewops-smul-term-poly-time"
  (statement := /-- The scalar multiple of a term of a view is polynomial-time. -/)]
theorem smulTerm_polyTime {c : α → ℤ} {a : α → ℤ × List (List ℤ)} (hc : PolyTime c)
    (ha : PolyTime a) : PolyTime fun x => TView.smulTerm (c x) (a x) := by
  unfold TView.smulTerm
  fun_prop

@[fun_prop, blueprint "uni:viewops-tview-smul-poly-time"
  (statement := /-- The scalar multiple of a view is polynomial-time. -/)]
theorem tviewSmul_polyTime {c : α → ℤ} {t : α → TView} (hc : PolyTime c) (ht : PolyTime t) :
    PolyTime fun x => TView.smul (c x) (t x) := by
  unfold TView.smul
  fun_prop

end Certs

end CertFO

end TC0SubExp
