import TC0SubExp.Uniform.Cert.ViewOps
import TC0SubExp.Certified.TwoLayoutRep

/-!
# Views of prefix bases (stage U5, part VT)

A prefix basis `B : F.PrefixBasis j` has proof fields, so it has no representation built from a
view: its view goes the other
way. A certificate takes the typed basis together with a first-order datum `p : PBView` and the
hypothesis `PBIs F B p` that the datum is the view of the basis:

* `p.1`: the basis prefixes `p_{j,0}, …, p_{j,r-1}`, each as the list of its values on the
  variables `0, …, n - 1`;
* `p.2.1`: the denominator `Δ_j = det C_j`;
* `p.2.2.1`: the rows `h < r` of `M_j` (the adjugate composed with the selection of the rows),
  each over the terms in the enumeration of `ι`;
* `p.2.2.2`: the rows `i` of `P_j = B_j M_j`, in the enumeration of `ι`, each over the terms.

The images of the expressions that the statements of `Certified/Common.lean`,
`CommonFlat.lean` and `TwoLayoutRep.lean` build from a basis are then first-order:

* `img_vecExpr_termIs` (the prefix products `V_{j,i}`, `vecOf`), `img_coordExpr` (the
  coordinates `C_{j,h}`, `coordOf`), `img_flatJ` and `img_flatJ_map` (the flattened prefix
  identities, `flatJF`);
* `img_tabOf_of`: the image of a table term `tabOf xs φ` of a function that only depends on the
  variables `xs`, from the list of its values (`img_transTab` for the transition tables
  `E_{kh}`, whose entries are given with an equation, as the datum of the producer);
* the partial assignments of the prefixes, `prefixAssign blk j p` (`prefixPView`), and the
  mixed assignments `mix blk j p x` (`mixN`), as first-order functions of the lists of values.
-/

namespace TC0SubExp

namespace CertFO

open Cert Certified

universe u w

/-- The view of a prefix basis: the prefixes (lists of values), the denominator, the rows of
`M_j` and the rows of `P_j`. -/
@[blueprint "uni:viewbasis-pbview"
  (statement := /-- The \emph{view of a prefix basis} of length $j$ is a quadruple
    $(\mathbf p,\Delta,\mathbf M,\mathbf P)$: the list of the basis prefixes $p_{j,h}$ ($h<r$),
    each as the list of its values on the variables $0,\dots,n-1$; the denominator
    $\Delta_j$; the rows of $M_j$ and the rows of $P_j=B_jM_j$, the terms in the order of
    their enumeration. -/)]
abbrev PBView : Type := List (List Bool) × ℤ × List (List ℤ) × List (List ℤ)

variable (ℓ : LView) (h : ℓ.OK)

/-- The datum `p` is the view of the prefix basis `B`. -/
@[blueprint "uni:viewbasis-pbis"
  (statement := /-- A quadruple $(\mathbf p,\Delta,\mathbf M,\mathbf P)$ is the view of a prefix
    basis $B$ of a representation in the layout of a view if $\mathbf p$ is the list of the
    prefixes of $B$ (each as its list of values), $\Delta=\Delta_j$, $\mathbf M$ is the list
    of the rows of $M_j$ and $\mathbf P$ the list of the rows of $P_j$, the terms in the order
    of their enumeration. -/)]
def PBIs {ι : Type w} [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct (ℓ.blk h) ι)
    {j : ℕ} (B : F.PrefixBasis j) (p : PBView) : Prop :=
  (List.finRange B.rank).map (fun k => (List.finRange ℓ.2.length).map (B.pre k)) = p.1 ∧
    B.den = p.2.1 ∧ (List.finRange B.rank).map (fun k => (enum ι).map (B.inv k)) = p.2.2.1 ∧
    (enum ι).map (fun i => (enum ι).map (B.proj i)) = p.2.2.2

variable {ℓ h}

section PBIs

variable {ι : Type w} [Fintype ι] [FinEnum ι] [DecidableEq ι] {F : BlockProduct (ℓ.blk h) ι}
  {j : ℕ} {B : F.PrefixBasis j} {p : PBView}

@[blueprint "uni:viewbasis-pbis-rank"
  (statement := /-- The rank of a prefix basis is the number of prefixes of its view. -/)]
theorem PBIs.rank_eq (hp : PBIs ℓ h F B p) : B.rank = p.1.length := by
  rw [← hp.1, List.length_map, List.length_finRange]

theorem getD_map_finRange {β : Type u} {m : ℕ} (g : Fin m → β) (k : Fin m) (d : β) :
    ((List.finRange m).map g).getD k d = g k := by
  simp [List.getD_eq_getElem?_getD]

@[blueprint "uni:viewbasis-pbis-pre"
  (statement := /-- The values of the prefix $p_{j,k}$ are the entry $k$ of the view. -/)]
theorem PBIs.pre_row (hp : PBIs ℓ h F B p) (k : Fin B.rank) :
    (List.finRange ℓ.2.length).map (B.pre k) = p.1.getD k [] := by
  rw [← hp.1, getD_map_finRange]

@[blueprint "uni:viewbasis-pbis-inv"
  (statement := /-- The row $k$ of $M_j$ is the entry $k$ of the view. -/)]
theorem PBIs.inv_row (hp : PBIs ℓ h F B p) (k : Fin B.rank) :
    (enum ι).map (B.inv k) = p.2.2.1.getD k [] := by
  rw [← hp.2.2.1, getD_map_finRange]

end PBIs

/-! ### Prefix products and coordinates -/

/-- The first-order image of the prefix product `V_{j,i}` of a term. -/
@[blueprint "uni:viewbasis-vec-of"
  (statement := /-- The first-order expression of the prefix product of length $j$ of a term of
    a view: the product of its table terms on the blocks $k<j$. -/)]
def vecOf (ℓ : LView) (j : ℕ) (a : ℤ × List (List ℤ)) : FExpr ℕ :=
  .prod (((List.range ℓ.1).filter fun k => decide (k < j)).map
    fun k => .tab (ℓ.blockVarsN k) (a.2.getD k []))

/-- The first-order image of a coordinate `C_{j,h} = ∑_i (M_j)_{hi} · V_{j,i}`. -/
@[blueprint "uni:viewbasis-coord-of"
  (statement := /-- The first-order expression $\sum_i\underline{m_i}\cdot V_{j,i}$ of a row
    $(m_i)_i$ against the prefix products of length $j$ of the terms of a view. -/)]
def coordOf (ℓ : LView) (j : ℕ) (row : List ℤ) (vs : List (ℤ × List (List ℤ))) : FExpr ℕ :=
  .sum (List.zipWith (fun c a => .mul (.const c) (vecOf ℓ j a)) row vs)

/-- The first-order image of a flattened prefix identity. -/
@[blueprint "uni:viewbasis-flat-jf"
  (statement := /-- The first-order judgement
    $\Rightarrow\underline\Delta\cdot V_{j,i}=\sum_{i'}\underline{P_{ii'}}\cdot V_{j,i'}$ for a
    denominator, a row $(P_{ii'})_{i'}$, the views of all terms and the view of the term
    $i$. -/)]
def flatJF (ℓ : LView) (j : ℕ) (den : ℤ) (row : List ℤ) (vs : List (ℤ × List (List ℤ)))
    (a : ℤ × List (List ℤ)) : FJudgement ℕ :=
  ⟨[], [.eq (.mul (.const den) (vecOf ℓ j a)) (coordOf ℓ j row vs)]⟩

theorem map_filter_finRange_lt {β : Type u} (L j : ℕ) (g : ℕ → β) :
    ((List.finRange L).filter fun k : Fin L => (k : ℕ) < j).map (fun k => g k.val) =
      ((List.range L).filter fun k => decide (k < j)).map g := by
  rw [← map_val_finRange, List.filter_map, List.map_map]
  rfl

@[blueprint "uni:viewbasis-img-vec"
  (statement := /-- If the term $i$ has the view $a$, the erased form of its prefix product of
    length $j$ is the prefix product of $a$. -/)]
theorem img_vecExpr_termIs {ι : Type w} {F : BlockProduct (ℓ.blk h) ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a) (j : ℕ) :
    (ofExpr (F.vecExpr j i)).map Fin.val = vecOf ℓ j a := by
  simp only [BlockProduct.vecExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map, vecOf]
  congr 1
  rw [← map_filter_finRange_lt]
  refine List.map_congr_left fun k _ => ?_
  exact img_tabExpr_termIs hF k

@[blueprint "uni:viewbasis-img-coord"
  (statement := /-- If every term $i$ has the view $v(i)$ and $(\mathbf p,\Delta,\mathbf M,
    \mathbf P)$ is the view of the prefix basis, the erased form of the coordinate $C_{j,h}$ is
    the expression of the row $h$ of $\mathbf M$ against the views of the terms. -/)]
theorem img_coordExpr {ι : Type w} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIs ℓ h F i (v i))
    {j : ℕ} {B : F.PrefixBasis j} {p : PBView} (hp : PBIs ℓ h F B p) (k : Fin B.rank) :
    (ofExpr (F.coordExpr B k)).map Fin.val = coordOf ℓ j (p.2.2.1.getD k []) ((enum ι).map v) := by
  simp only [BlockProduct.coordExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map, coordOf, ← hp.inv_row k, List.zipWith_map, List.zipWith_self]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [ofExpr, FExpr.map, img_vecExpr_termIs (hv i)]

@[blueprint "uni:viewbasis-img-flat-j"
  (statement := /-- If every term has a view and $(\mathbf p,\Delta,\mathbf M,\mathbf P)$ is the
    view of the basis of length $j$ of a family, the erased form of the flattened prefix
    identity of the term $i$ is the first-order judgement of $\Delta$, the row $i$ of
    $\mathbf P$, the views of the terms and the view of the term $i$. -/)]
theorem img_flatJ {ι : Type w} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIs ℓ h F i (v i))
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) (i : ι) {row : List ℤ}
    (hrow : (enum ι).map ((B j).proj i) = row) :
    (ofJ (F.flatJ B j i)).map Fin.val = flatJF ℓ j (B j).den row ((enum ι).map v) (v i) := by
  have hvec : ∀ i', (ofExpr (F.vecExpr j i')).map Fin.val = vecOf ℓ j (v i') :=
    fun i' => img_vecExpr_termIs (hv i') j
  simp only [BlockProduct.flatJ, ofJ, FJudgement.map, List.map_cons, List.map_nil, flatJF,
    ofAtom, FAtom.map, ofExpr, FExpr.map, hvec, ofExprList_eq_map, FExpr.mapList_eq_map,
    List.map_map, Function.comp_def, coordOf, ← hrow, List.zipWith_map, List.zipWith_self]

@[blueprint "uni:viewbasis-img-flat-j-map"
  (statement := /-- The erased forms of the flattened prefix identities of all terms, in the
    enumeration of the terms, from the view of the basis. -/)]
theorem img_flatJ_map {ι : Type w} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIs ℓ h F i (v i))
    (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ) {p : PBView} (hp : PBIs ℓ h F (B j) p) :
    ((enum ι).map (F.flatJ B j)).map (fun J => (ofJ J).map Fin.val) =
      List.zipWith (flatJF ℓ j p.2.1 · ((enum ι).map v) ·) p.2.2.2 ((enum ι).map v) := by
  rw [← hp.2.2.2, List.zipWith_map, List.zipWith_self, List.map_map, ← hp.2.1]
  exact List.map_congr_left fun i _ => img_flatJ hv B j i rfl

/-! ### Table terms of functions of the variables of a list -/

@[blueprint "uni:viewbasis-img-tab-of"
  (statement := /-- For a list $\mathbf x$ of distinct variables and a function $\varphi$ of the
    assignments with $\varphi(\sigma)=g(\sigma(\mathbf x))$ for the table function $g$ of a
    list of $2^{|\mathbf x|}$ values, the erased form of $\mathrm{Tab}_\varphi(\mathbf x)$ is the
    table term on the variables of $\mathbf x$ with that list. -/)]
theorem img_tabOf_of {n : ℕ} {xs : List (Fin n)} (hxs : xs.Nodup) {φ : (Fin n → Bool) → ℤ}
    {vals : List ℤ} (hv : vals.length = 2 ^ xs.length)
    (hφ : ∀ σ, φ σ = tabFun xs.length vals (xs.map σ)) :
    (ofExpr (tabOf xs φ)).map Fin.val = .tab (xs.map Fin.val) vals := by
  simp only [tabOf, ofExpr, FExpr.map]
  congr 1
  rw [← tabulate_tabFun hv]
  refine List.map_congr_left fun a ha => ?_
  rw [hφ, map_assignOf hxs (Cert.mem_assignments.1 ha)]

@[blueprint "uni:viewbasis-img-trans-tab"
  (statement := /-- If the entry $(M_{j+1}D_j(\sigma)B_j)_{hk}$ is the table function of a list
    of $2^{|X_j|}$ values at the values of the variables of the block $j$, the erased form of
    the transition table $E_{kh}$ is the table term on the variables of the block with that
    list. -/)]
theorem img_transTab {ι : Type w} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    (F : BlockProduct (ℓ.blk h) ι) {j : ℕ} (hj : j < ℓ.1) (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (k : Fin B.rank) (k' : Fin B'.rank) {vals : List ℤ}
    (hv : vals.length = 2 ^ (ℓ.blockVarsN j).length)
    (hT : ∀ σ, (B'.inv * (Matrix.diagonal (F.diag j σ) * B.mat)) k' k =
      tabFun (ℓ.blockVarsN j).length vals ((Layout.blockVars (ℓ.blk h) ⟨j, hj⟩).map σ)) :
    (ofExpr (F.transTab hj B B' k k')).map Fin.val = .tab (ℓ.blockVarsN j) vals := by
  have hb := LView.length_blockVars ℓ h ⟨j, hj⟩
  have hm := LView.map_blockVars ℓ h ⟨j, hj⟩
  simp only at hb hm
  have hnd : (Layout.blockVars (ℓ.blk h) ⟨j, hj⟩).Nodup := (nodup_enum _).filter _
  rw [BlockProduct.transTab, img_tabOf_of hnd (by rw [hb]; exact hv) fun σ => by rw [hT, hb],
    hm]

/-! ### Prefix assignments and mixed assignments -/

/-- The view of the partial assignment of a prefix: the variables of the blocks `< j` fixed to
their values in `p`. -/
@[blueprint "uni:viewbasis-prefix-pview"
  (statement := /-- The view of the partial assignment that fixes the variables of the blocks
    $<j$ of a layout view to their values in a list $p$ and leaves the others free. -/)]
def prefixPView (ℓ : LView) (j : ℕ) (p : List Bool) : PView :=
  (List.range ℓ.2.length).map fun v => (decide (ℓ.2.getD v 0 < j), p.getD v false)

@[blueprint "uni:viewbasis-prefix-assign"
  (statement := /-- The partial assignment of a prefix $p$ of length $j$ is the partial
    assignment of the view of the prefix, for the list of the values of $p$. -/)]
theorem prefixAssign_eq (j : ℕ) (pre : Fin ℓ.2.length → Bool) (v : Fin ℓ.2.length) :
    Layout.prefixAssign (ℓ.blk h) j pre v =
      (prefixPView ℓ j ((List.finRange ℓ.2.length).map pre)).get v := by
  by_cases hc : ℓ.2[v.1] < j <;>
    simp [Layout.prefixAssign, prefixPView, PView.get, LView.blk, hc, List.getD_eq_getElem?_getD]

/-- The values of the mixed assignment `(p_{<j}, x_{≥j})` as a list. -/
@[blueprint "uni:viewbasis-mix-n"
  (statement := /-- The list of the values of the mixed assignment $(p_{<j},x_{\ge j})$: the
    value in $p$ for a variable of a block $<j$, the value in $x$ otherwise. -/)]
def mixN (ℓ : LView) (j : ℕ) (p x : List Bool) : List Bool :=
  (List.range ℓ.2.length).map fun v =>
    if ℓ.2.getD v 0 < j then p.getD v false else x.getD v false

@[blueprint "uni:viewbasis-mix"
  (statement := /-- The list of the values of the mixed assignment is the mixed list of the
    lists of values. -/)]
theorem map_mix (j : ℕ) (pre x : Fin ℓ.2.length → Bool) :
    (List.finRange ℓ.2.length).map (Layout.mix (ℓ.blk h) j pre x) =
      mixN ℓ j ((List.finRange ℓ.2.length).map pre) ((List.finRange ℓ.2.length).map x) := by
  rw [mixN, ← map_val_finRange, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [Layout.mix, LView.blk]
  simp [List.getD_eq_getElem?_getD]
  rfl

/-! ### Certificates -/

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:viewbasis-vec-of-poly-time"
  (statement := /-- The prefix product of a term of a view is polynomial-time. -/)]
theorem vecOf_polyTime {ℓ : α → LView} {j : α → ℕ} {a : α → ℤ × List (List ℤ)}
    (hℓ : PolyTime ℓ) (hj : PolyTime j) (ha : PolyTime a) :
    PolyTime fun x => vecOf (ℓ x) (j x) (a x) := by
  unfold vecOf
  have hf : PolyTime fun x => (List.range (ℓ x).1).filter fun k => decide (k < j x) :=
    PolyTime.filter (p := fun x k => decide (k < j x)) (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop, blueprint "uni:viewbasis-coord-of-poly-time"
  (statement := /-- The expression of a coordinate is polynomial-time in the row and the views
    of the terms. -/)]
theorem coordOf_polyTime {ℓ : α → LView} {j : α → ℕ} {row : α → List ℤ}
    {vs : α → List (ℤ × List (List ℤ))} (hℓ : PolyTime ℓ) (hj : PolyTime j)
    (hrow : PolyTime row) (hvs : PolyTime vs) :
    PolyTime fun x => coordOf (ℓ x) (j x) (row x) (vs x) := by
  unfold coordOf
  fun_prop

@[fun_prop, blueprint "uni:viewbasis-flat-jf-poly-time"
  (statement := /-- The first-order flattened prefix identity is polynomial-time. -/)]
theorem flatJF_polyTime {ℓ : α → LView} {j : α → ℕ} {den : α → ℤ} {row : α → List ℤ}
    {vs : α → List (ℤ × List (List ℤ))} {a : α → ℤ × List (List ℤ)} (hℓ : PolyTime ℓ)
    (hj : PolyTime j) (hden : PolyTime den) (hrow : PolyTime row) (hvs : PolyTime vs)
    (ha : PolyTime a) :
    PolyTime fun x => flatJF (ℓ x) (j x) (den x) (row x) (vs x) (a x) := by
  unfold flatJF
  fun_prop

@[fun_prop, blueprint "uni:viewbasis-prefix-pview-poly-time"
  (statement := /-- The view of the partial assignment of a prefix is polynomial-time. -/)]
theorem prefixPView_polyTime {ℓ : α → LView} {j : α → ℕ} {p : α → List Bool}
    (hℓ : PolyTime ℓ) (hj : PolyTime j) (hp : PolyTime p) :
    PolyTime fun x => prefixPView (ℓ x) (j x) (p x) := by
  unfold prefixPView
  fun_prop

@[fun_prop, blueprint "uni:viewbasis-mix-n-poly-time"
  (statement := /-- The list of the values of a mixed assignment is polynomial-time. -/)]
theorem mixN_polyTime {ℓ : α → LView} {j : α → ℕ} {p y : α → List Bool}
    (hℓ : PolyTime ℓ) (hj : PolyTime j) (hp : PolyTime p) (hy : PolyTime y) :
    PolyTime fun x => mixN (ℓ x) (j x) (p x) (y x) := by
  unfold mixN
  fun_prop

end Certs

end CertFO

end TC0SubExp
