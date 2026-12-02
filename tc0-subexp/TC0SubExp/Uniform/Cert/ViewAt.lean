import TC0SubExp.Uniform.Side.TupleView

/-!
# Block products reindexed along a layout view

A representation `F : BlockProduct blk ι` over any variable type `X` with an enumeration, whose
layout `blk : X → Fin L` has the layout view `ℓ` along an erasure `θ` (`LayoutIs blk θ ℓ`,
`Uniform/Side/TupleView.lean`), is moved to the variables `Fin n` (`n = |ℓ.2|`) in the layout
`ℓ.blk h` of the view, where the block-product certificates of the certificate layer live
(`TermIs`, `PBIs`, `P.commonCert.gen_polyTime`).

* `layoutFin hL : X → Fin n`, `x ↦ θ x`: order-preserving (`map_layoutFin_enum`), a bijection
  (`layoutEquiv hL`, inverse `layoutFinInv hL y = (enum X)[y]`).
* `reindexAt h hL F : BlockProduct (ℓ.blk h) ι`: the same coefficients, the table of the block
  `j` read through `layoutFin` (no inverse is needed in the definition).
* `termIs_reindexAt_iff`: `TermIs` of the reindexed representation is `TermIsAt` of `F`.
* `toExpr_reindexAt`: `[[reindexAt F]] = [[F]].rename (layoutFin hL)` as typed expressions;
  `rename_toExpr_reindexAt`: renamed back along `layoutFinInv`, it is `[[F]]`;
  `img_toExpr_reindexAt`: the erased forms agree (`Fin.val` against `θ`).
* `eval_reindexAt`, `size_reindexAt`: value and size are those of `F`; `LayoutIs.ok`: the
  layout view is well formed.
* `reindexEquiv e hb F`: the same along any bijection `e : X ≃ Y` into any layout `blk'` with
  `blk' ∘ e = blk`; `toExpr_reindexEquiv` for an order-preserving `e`; with `layoutEquiv hL`
  it moves a representation in a second layout `blk₂` of `X` to `blk₂ ∘ layoutFinInv hL`
  (`img_toExpr_reindexLayout`: the image equation `hgE` of the two-layout certificates).
-/

namespace TC0SubExp.Uniform.Side

open CertFO Certified

variable {X : Type*} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ}
  {ℓ : LView}

/-! ## The bijection of the variables -/

section Layout

omit [DecidableEq X]

@[blueprint "uni:vat-layout-fin"
  (statement := /-- The variable of $\{0,\dots,n-1\}$ of a variable $x$ of a layout with the
    layout view $(L,\mathbf b)$ along $\theta$: the number $\theta(x)<n$. -/)]
def layoutFin (hL : LayoutIs blk θ ℓ) (x : X) : Fin ℓ.2.length := ⟨θ x, hL.lt x⟩

@[simp, blueprint "uni:vat-val-layout-fin"
  (statement := /-- The value of $\theta'(x)$ is $\theta(x)$. -/)]
theorem val_layoutFin (hL : LayoutIs blk θ ℓ) (x : X) : (layoutFin hL x : ℕ) = θ x := rfl

@[blueprint "uni:vat-layout-fin-inj"
  (statement := /-- The map $\theta'$ is injective. -/)]
theorem layoutFin_injective (hL : LayoutIs blk θ ℓ) : Function.Injective (layoutFin hL) :=
  fun _ _ e => hL.inj (congrArg Fin.val e)

@[blueprint "uni:vat-length-enum"
  (statement := /-- The number of variables is the length of the layout view. -/)]
theorem LayoutIs.length_enum (hL : LayoutIs blk θ ℓ) : (enum X).length = ℓ.2.length := by
  rw [← List.length_map (f := θ), hL.2.1, List.length_range]

@[blueprint "uni:vat-layout-is-ok"
  (statement := /-- The layout view of a layout is well formed. -/)]
theorem LayoutIs.ok (hL : LayoutIs blk θ ℓ) : ℓ.OK := by
  intro b hb
  obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hb
  have hy' : y ∈ (enum X).map θ := by rw [hL.2.1]; exact List.mem_range.2 hy
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy'
  have e := hL.2.2 x
  rw [List.getD_eq_getElem _ _ hy] at e
  rw [e, hL.1]
  exact (blk x).2

@[blueprint "uni:vat-map-layout-fin-enum"
  (statement := /-- The map $\theta'$ is order-preserving: it maps the enumeration of $X$ to
    $0,\dots,n-1$ in order. -/)]
theorem map_layoutFin_enum (hL : LayoutIs blk θ ℓ) :
    (enum X).map (layoutFin hL) = List.finRange ℓ.2.length := by
  apply List.map_injective_iff.2 Fin.val_injective
  rw [List.map_map, map_val_finRange]
  exact hL.2.1

@[blueprint "uni:vat-layout-fin-inv"
  (statement := /-- The inverse of $\theta'$: the variable $y<n$ is the entry $y$ of the
    enumeration of $X$. -/)]
def layoutFinInv (hL : LayoutIs blk θ ℓ) (y : Fin ℓ.2.length) : X :=
  (enum X)[y.1]'(by rw [hL.length_enum]; exact y.2)

@[simp, blueprint "uni:vat-layout-fin-inv-right"
  (statement := /-- $\theta'(\theta'^{-1}(y))=y$. -/)]
theorem layoutFin_layoutFinInv (hL : LayoutIs blk θ ℓ) (y : Fin ℓ.2.length) :
    layoutFin hL (layoutFinInv hL y) = y := by
  have hy : y.1 < (enum X).length := by rw [hL.length_enum]; exact y.2
  have h := congrArg (fun l => l[y.1]?) (map_layoutFin_enum hL)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hy, Option.map_some] at h
  rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange] at h
  exact (Option.some_injective _ h).trans (Fin.ext rfl)

@[simp, blueprint "uni:vat-layout-fin-inv-left"
  (statement := /-- $\theta'^{-1}(\theta'(x))=x$. -/)]
theorem layoutFinInv_layoutFin (hL : LayoutIs blk θ ℓ) (x : X) :
    layoutFinInv hL (layoutFin hL x) = x :=
  layoutFin_injective hL (layoutFin_layoutFinInv hL _)

@[blueprint "uni:vat-layout-equiv"
  (statement := /-- The order-preserving bijection $X\simeq\{0,\dots,n-1\}$ of a layout
    view. -/)]
def layoutEquiv (hL : LayoutIs blk θ ℓ) : X ≃ Fin ℓ.2.length where
  toFun := layoutFin hL
  invFun := layoutFinInv hL
  left_inv := layoutFinInv_layoutFin hL
  right_inv := layoutFin_layoutFinInv hL

@[blueprint "uni:vat-val-comp-layout-fin"
  (statement := /-- The erasure $\theta$ is $\mathrm{val}\circ\theta'$. -/)]
theorem val_comp_layoutFin (hL : LayoutIs blk θ ℓ) : Fin.val ∘ layoutFin hL = θ := rfl

@[blueprint "uni:vat-blk-layout-fin"
  (statement := /-- The block of $\theta'(x)$ in the layout of the view is the block of
    $x$. -/)]
theorem blk_layoutFin (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (x : X) :
    (ℓ.blk h (layoutFin hL x) : ℕ) = blk x := by
  have e := hL.2.2 x
  rw [List.getD_eq_getElem _ _ (hL.lt x)] at e
  exact e

@[blueprint "uni:vat-block-vars-layout"
  (statement := /-- The variables of the block $j$ of the layout of the view are the images
    under $\theta'$ of the variables of the block $j$ of $\mathrm{blk}$, in the same
    order. -/)]
theorem blockVars_layoutFin (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (j : Fin ℓ.1) :
    Layout.blockVars (ℓ.blk h) j =
      (Layout.blockVars blk (Fin.cast hL.1 j)).map (layoutFin hL) := by
  apply List.map_injective_iff.2 Fin.val_injective
  rw [LView.map_blockVars, List.map_map, val_comp_layoutFin, hL.map_blockVars]
  rfl

end Layout

/-! ## Renaming twice -/

section RenameTwice

universe u v w

variable {V : Type u} {W : Type v} {Z : Type w}

@[blueprint "uni:vat-rename-rename"
  (statement := /-- Renaming an expression twice is renaming along the composition. -/)]
theorem rename_rename_vat (f : V → W) (g : W → Z) (e : Cert.Expr V) :
    (e.rename f).rename g = e.rename (g ∘ f) := by
  induction e with
  | const c => rfl
  | tab xs t => simp [Cert.Expr.rename]
  | neg a ih => simp only [Cert.Expr.rename, ih]
  | add a b iha ihb => rw [Cert.Expr.rename, Cert.Expr.rename, iha, ihb]; rfl
  | mul a b iha ihb => rw [Cert.Expr.rename, Cert.Expr.rename, iha, ihb]; rfl
  | sum es ih =>
    simp only [Cert.Expr.rename, Cert.Expr.renameList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)
  | prod es ih =>
    simp only [Cert.Expr.rename, Cert.Expr.renameList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)

@[blueprint "uni:vat-rename-left-inv"
  (statement := /-- Renaming along $f$ and then along a left inverse of $f$ is the
    identity. -/)]
theorem rename_rename_of_leftInverse {f : V → W} {g : W → V} (hgf : ∀ x, g (f x) = x)
    (e : Cert.Expr V) : (e.rename f).rename g = e := by
  rw [rename_rename_vat]
  have hid : g ∘ f = id := funext hgf
  rw [hid]
  induction e with
  | const c => rfl
  | tab xs t => simp [Cert.Expr.rename]
  | neg a ih => simp only [Cert.Expr.rename, ih]
  | add a b iha ihb => rw [Cert.Expr.rename, iha, ihb]
  | mul a b iha ihb => rw [Cert.Expr.rename, iha, ihb]
  | sum es ih =>
    simp only [Cert.Expr.rename, Cert.Expr.renameList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))
  | prod es ih =>
    simp only [Cert.Expr.rename, Cert.Expr.renameList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))

end RenameTwice

/-! ## The reindexed representation -/

section Reindex

variable {ι : Type*}

omit [DecidableEq X] in
@[blueprint "uni:vat-blk-layout-fin-eq"
  (statement := /-- If $x$ is in the block $j$ of $\mathrm{blk}$, then $\theta'(x)$ is in the
    block $j$ of the layout of the view. -/)]
theorem blk_layoutFin_eq (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) {j : Fin ℓ.1} {x : X}
    (hx : blk x = Fin.cast hL.1 j) : ℓ.blk h (layoutFin hL x) = j :=
  Fin.ext (by rw [blk_layoutFin h hL, hx, Fin.val_cast])

omit [DecidableEq X] in
@[blueprint "uni:vat-reindex-at"
  (statement := /-- \textbf{The representation reindexed along a layout view.} For a layout
    $\mathrm{blk}:X\to[L]$ with the layout view $(L,\mathbf b)$ along $\theta$: the
    representation over the variables $\{0,\dots,n-1\}$ in the layout of the view with the
    same coefficients and the tables $f'_{ij}(a):=f_{ij}(a\circ\theta')$. -/)]
def reindexAt (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (F : BlockProduct blk ι) :
    BlockProduct (ℓ.blk h) ι where
  coeff := F.coeff
  tab i j a := F.tab i (Fin.cast hL.1 j) fun v => a ⟨layoutFin hL v.1, blk_layoutFin_eq h hL v.2⟩

omit [DecidableEq X] in
@[simp, blueprint "uni:vat-reindex-at-coeff"
  (statement := /-- The coefficients of the reindexed representation are those of $F$. -/)]
theorem reindexAt_coeff (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (F : BlockProduct blk ι) (i : ι) :
    (reindexAt h hL F).coeff i = F.coeff i := rfl

omit [DecidableEq X] in
@[blueprint "uni:vat-reindex-at-tab-restr"
  (statement := /-- The table of the reindexed representation at the restriction of an
    assignment $\sigma$ of $\{0,\dots,n-1\}$ is the table of $F$ at the restriction of
    $\sigma\circ\theta'$. -/)]
theorem reindexAt_tab_restr (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (F : BlockProduct blk ι)
    (i : ι) (j : Fin ℓ.1) (σ : Fin ℓ.2.length → Bool) :
    (reindexAt h hL F).tab i j (Layout.restr (ℓ.blk h) j σ) =
      F.tab i (Fin.cast hL.1 j) (Layout.restr blk (Fin.cast hL.1 j) (σ ∘ layoutFin hL)) := rfl

omit [DecidableEq X] in
@[blueprint "uni:vat-term-is-reindex-at"
  (statement := /-- \textbf{Views of the reindexed representation.} The term $i$ of the
    reindexed representation has the view $a$ (\texttt{TermIs}) if and only if the term $i$ of
    $F$ has the view $a$ through the layout view along $\theta$ (\texttt{TermIsAt}). -/)]
theorem termIs_reindexAt_iff (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (F : BlockProduct blk ι)
    (i : ι) (a : ℤ × List (List ℤ)) :
    TermIs ℓ h (reindexAt h hL F) i a ↔ TermIsAt blk ℓ F i a := by
  obtain ⟨L', bs⟩ := ℓ
  obtain rfl : L' = L := hL.1
  have hσ : ∀ σ : X → Bool, (σ ∘ layoutFinInv hL) ∘ layoutFin hL = σ := fun σ => by
    funext x
    simp
  refine and_congr Iff.rfl ⟨fun H j => ?_, fun H j => ?_⟩
  · refine ⟨(H j).1, fun σ => ?_⟩
    have e := (H j).2 (σ ∘ layoutFinInv hL)
    rw [reindexAt_tab_restr, hσ, blockVars_layoutFin h hL, List.map_map, hσ] at e
    simpa using e
  · refine ⟨(H j).1, fun σ => ?_⟩
    rw [reindexAt_tab_restr, (H _).2, blockVars_layoutFin h hL, List.map_map]
    rfl

omit [DecidableEq X] in
@[blueprint "uni:vat-term-is-reindex-at-mp"
  (statement := /-- Views of the terms of $F$ through the layout view are views of the terms of
    the reindexed representation. -/)]
theorem TermIsAt.reindexAt {h : ℓ.OK} (hL : LayoutIs blk θ ℓ) {F : BlockProduct blk ι}
    {i : ι} {a : ℤ × List (List ℤ)} (hF : TermIsAt blk ℓ F i a) :
    TermIs ℓ h (reindexAt h hL F) i a :=
  (termIs_reindexAt_iff h hL F i a).2 hF

@[blueprint "uni:vat-idx-of-map-inj"
  (statement := /-- The index of $f(a)$ in the image of a list under an injective map is
    the index of $a$. -/)]
theorem idxOf_map_injective_vat {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (a : α) :
    ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    by_cases h : b = a
    · subst h
      simp [List.idxOf_cons_self]
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun e => h (hf e)), List.idxOf_cons_ne _ h,
        idxOf_map_injective_vat hf a l]

@[blueprint "uni:vat-assign-of-map"
  (statement := /-- The assignment $\theta'(\mathbf x)\mapsto b$ at $\theta'(x)$ is the assignment
    $\mathbf x\mapsto b$ at $x$. -/)]
theorem assignOf_map_layoutFin (hL : LayoutIs blk θ ℓ) (xs : List X) (b : List Bool) (x : X) :
    Certified.assignOf (xs.map (layoutFin hL)) b (layoutFin hL x) = Certified.assignOf xs b x := by
  simp only [Certified.assignOf, idxOf_map_injective_vat (layoutFin_injective hL)]

@[blueprint "uni:vat-tab-expr-reindex-at"
  (statement := /-- The table term of the block $j$ of the term $i$ of the reindexed
    representation is the table term of $F$ renamed along $\theta'$. -/)]
theorem tabExpr_reindexAt (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (F : BlockProduct blk ι) (i : ι)
    (j : Fin ℓ.1) :
    (reindexAt h hL F).tabExpr i j = (F.tabExpr i (Fin.cast hL.1 j)).rename (layoutFin hL) := by
  simp only [BlockProduct.tabExpr, Certified.tabOf, Cert.Expr.rename]
  rw [blockVars_layoutFin h hL]
  congr 1
  funext b
  rw [reindexAt_tab_restr]
  congr 2
  funext x
  exact assignOf_map_layoutFin hL _ b x

@[blueprint "uni:vat-term-expr-reindex-at"
  (statement := /-- The expression of the term $i$ of the reindexed representation is the
    expression of the term $i$ of $F$ renamed along $\theta'$. -/)]
theorem termExpr_reindexAt (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (F : BlockProduct blk ι)
    (i : ι) : (reindexAt h hL F).termExpr i = (F.termExpr i).rename (layoutFin hL) := by
  obtain ⟨L', bs⟩ := ℓ
  obtain rfl : L' = L := hL.1
  simp only [BlockProduct.termExpr, Cert.Expr.rename, Cert.Expr.renameList_eq_map, List.map_map,
    reindexAt_coeff]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  rw [tabExpr_reindexAt]
  rfl

@[blueprint "uni:vat-to-expr-reindex-at"
  (statement := /-- \textbf{The expression of the reindexed representation.}
    $[\![F']\!]=[\![F]\!]^{\theta'}$ as typed expressions (the renaming of the certified
    calculus). -/)]
theorem toExpr_reindexAt [Fintype ι] [FinEnum ι] (h : ℓ.OK) (hL : LayoutIs blk θ ℓ)
    (F : BlockProduct blk ι) :
    (reindexAt h hL F).toExpr = F.toExpr.rename (layoutFin hL) := by
  simp only [BlockProduct.toExpr, Cert.Expr.rename, Cert.Expr.renameList_eq_map, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => termExpr_reindexAt h hL F i

@[blueprint "uni:vat-rename-to-expr-reindex-at"
  (statement := /-- Renamed back along $\theta'^{-1}$, the expression of the reindexed
    representation is $[\![F]\!]$. -/)]
theorem rename_toExpr_reindexAt [Fintype ι] [FinEnum ι] (h : ℓ.OK) (hL : LayoutIs blk θ ℓ)
    (F : BlockProduct blk ι) :
    (reindexAt h hL F).toExpr.rename (layoutFinInv hL) = F.toExpr := by
  rw [toExpr_reindexAt]
  exact rename_rename_of_leftInverse (layoutFinInv_layoutFin hL) _

@[blueprint "uni:vat-img-to-expr-reindex-at"
  (statement := /-- \textbf{The image of the expression.} The first-order form of
    $[\![F']\!]$ erased along $\mathrm{val}$ is the first-order form of $[\![F]\!]$ erased
    along $\theta$. -/)]
theorem img_toExpr_reindexAt [Fintype ι] [FinEnum ι] (h : ℓ.OK) (hL : LayoutIs blk θ ℓ)
    (F : BlockProduct blk ι) :
    (ofExpr (reindexAt h hL F).toExpr).map Fin.val = (ofExpr F.toExpr).map θ := by
  rw [← ofExpr_rename, ← ofExpr_rename, toExpr_reindexAt, rename_rename_vat]
  rfl

omit [DecidableEq X] in
@[blueprint "uni:vat-eval-reindex-at"
  (statement := /-- The value of the reindexed representation at $\sigma$ is the value of $F$
    at $\sigma\circ\theta'$. -/)]
theorem eval_reindexAt [Fintype ι] [FinEnum ι] (h : ℓ.OK) (hL : LayoutIs blk θ ℓ)
    (F : BlockProduct blk ι) (σ : Fin ℓ.2.length → Bool) :
    (reindexAt h hL F).eval σ = F.eval (σ ∘ layoutFin hL) := by
  classical
  rw [← BlockProduct.eval_toExpr, ← BlockProduct.eval_toExpr, toExpr_reindexAt,
    Cert.Expr.eval_rename]

omit [DecidableEq X] in
@[blueprint "uni:vat-card-block"
  (statement := /-- The block $j$ of the layout of the view has as many variables as the
    block $j$ of $\mathrm{blk}$. -/)]
theorem card_block_layoutFin (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (j : Fin ℓ.1) :
    Fintype.card {y : Fin ℓ.2.length // ℓ.blk h y = j} =
      Fintype.card {v : X // blk v = Fin.cast hL.1 j} := by
  refine Fintype.card_congr (Equiv.subtypeEquiv (layoutEquiv hL).symm fun y => ?_)
  change ℓ.blk h y = j ↔ blk (layoutFinInv hL y) = Fin.cast hL.1 j
  constructor
  · intro hy
    apply Fin.ext
    rw [Fin.val_cast, ← blk_layoutFin h hL, layoutFin_layoutFinInv, hy]
  · intro hv
    rw [← layoutFin_layoutFinInv hL y]
    exact blk_layoutFin_eq h hL hv

omit [DecidableEq X] in
@[blueprint "uni:vat-cells-reindex-at"
  (statement := /-- The layout of the view has the same number of table cells as
    $\mathrm{blk}$. -/)]
theorem cells_layout (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) :
    Layout.cells (ℓ.blk h) = Layout.cells blk := by
  obtain ⟨L', bs⟩ := ℓ
  obtain rfl : L' = L := hL.1
  unfold Layout.cells
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [card_block_layoutFin h hL j]
  rfl

omit [DecidableEq X] in
@[blueprint "uni:vat-surj-restr"
  (statement := /-- Every local assignment of a block of $\mathrm{blk}$ is read from a local
    assignment of the same block of the layout of the view. -/)]
theorem surjective_restrAt (h : ℓ.OK) (hL : LayoutIs blk θ ℓ) (j : Fin ℓ.1) :
    Function.Surjective fun (a : {y : Fin ℓ.2.length // ℓ.blk h y = j} → Bool)
      (v : {v : X // blk v = Fin.cast hL.1 j}) =>
      a ⟨layoutFin hL v.1, blk_layoutFin_eq h hL v.2⟩ := by
  intro b
  refine ⟨fun y => b ⟨layoutFinInv hL y.1, ?_⟩, ?_⟩
  · apply Fin.ext
    rw [Fin.val_cast, ← blk_layoutFin h hL, layoutFin_layoutFinInv, y.2]
  · funext v
    simp only [layoutFinInv_layoutFin]

@[blueprint "uni:vat-width-reindex-at"
  (statement := /-- The reindexed representation has the width of $F$. -/)]
theorem width_reindexAt [Fintype ι] (h : ℓ.OK) (hL : LayoutIs blk θ ℓ)
    (F : BlockProduct blk ι) : (reindexAt h hL F).width = F.width := by
  obtain ⟨L', bs⟩ := ℓ
  obtain rfl : L' = L := hL.1
  unfold BlockProduct.width
  congr 1
  refine Finset.sup_congr rfl fun i _ => Finset.sup_congr rfl fun j _ => ?_
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    exact Finset.le_sup (f := fun b => (F.tab i j b).natAbs.size) (Finset.mem_univ _)
  · refine Finset.sup_le fun b _ => ?_
    obtain ⟨a, rfl⟩ := surjective_restrAt h hL j b
    exact Finset.le_sup (f := fun a => ((reindexAt h hL F).tab i j a).natAbs.size)
      (Finset.mem_univ a)

@[blueprint "uni:vat-size-reindex-at"
  (statement := /-- The reindexed representation has the size of $F$. -/)]
theorem size_reindexAt [Fintype ι] (h : ℓ.OK) (hL : LayoutIs blk θ ℓ)
    (F : BlockProduct blk ι) : (reindexAt h hL F).size = F.size := by
  unfold BlockProduct.size
  rw [cells_layout h hL, width_reindexAt h hL]

end Reindex

/-! ## Reindexing along an order-preserving bijection, into any layout -/

section ReindexEquiv

variable {ι : Type*} {Y : Type*} [FinEnum Y] [DecidableEq Y]

omit [DecidableEq X] [FinEnum X] [DecidableEq Y] [FinEnum Y] in
@[blueprint "uni:vat-reindex-equiv"
  (statement := /-- \textbf{Reindexing along a bijection of the variables.} For a bijection
    $e:X\simeq Y$ and a layout $\mathrm{blk}'$ of $Y$ with $\mathrm{blk}'\circ e=\mathrm{blk}$:
    the representation over $Y$ with the same coefficients and the tables
    $f'_{ij}(a):=f_{ij}(a\circ e)$. -/)]
def reindexEquiv (e : X ≃ Y) {blk' : Y → Fin L} (hb : ∀ x, blk' (e x) = blk x)
    (F : BlockProduct blk ι) : BlockProduct blk' ι where
  coeff := F.coeff
  tab i j a := F.tab i j fun v => a ⟨e v.1, (hb v.1).trans v.2⟩

omit [DecidableEq X] [DecidableEq Y] in
@[blueprint "uni:vat-block-vars-reindex-equiv"
  (statement := /-- For an order-preserving bijection $e$ with
    $\mathrm{blk}'\circ e=\mathrm{blk}$, the variables of the block $j$ of $\mathrm{blk}'$ are
    the images of those of $\mathrm{blk}$. -/)]
theorem blockVars_reindexEquiv (e : X ≃ Y) (he : (enum X).map e = enum Y) {blk' : Y → Fin L}
    (hb : ∀ x, blk' (e x) = blk x) (j : Fin L) :
    Layout.blockVars blk' j = (Layout.blockVars blk j).map e := by
  rw [Layout.blockVars, Layout.blockVars, ← he, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp_apply, hb]

@[blueprint "uni:vat-tab-expr-reindex-equiv"
  (statement := /-- The table terms of $F^e$ are those of $F$ renamed along $e$. -/)]
theorem tabExpr_reindexEquiv (e : X ≃ Y) (he : (enum X).map e = enum Y) {blk' : Y → Fin L}
    (hb : ∀ x, blk' (e x) = blk x) (F : BlockProduct blk ι) (i : ι) (j : Fin L) :
    (reindexEquiv e hb F).tabExpr i j = (F.tabExpr i j).rename e := by
  simp only [BlockProduct.tabExpr, Certified.tabOf, Cert.Expr.rename]
  rw [blockVars_reindexEquiv e he hb]
  congr 1
  funext b
  change F.tab i j _ = F.tab i j _
  congr 1
  funext v
  simp only [Layout.restr, Certified.assignOf, idxOf_map_injective_vat e.injective]

@[blueprint "uni:vat-to-expr-reindex-equiv"
  (statement := /-- For an order-preserving bijection ($e$ maps the enumeration of $X$ to the
    enumeration of $Y$), $[\![F^e]\!]=[\![F]\!]^e$ as typed expressions. -/)]
theorem toExpr_reindexEquiv [Fintype ι] [FinEnum ι] (e : X ≃ Y) (he : (enum X).map e = enum Y)
    {blk' : Y → Fin L} (hb : ∀ x, blk' (e x) = blk x) (F : BlockProduct blk ι) :
    (reindexEquiv e hb F).toExpr = F.toExpr.rename e := by
  simp only [BlockProduct.toExpr, Cert.Expr.rename, Cert.Expr.renameList_eq_map, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, BlockProduct.termExpr, Cert.Expr.rename,
    Cert.Expr.renameList_eq_map, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, tabExpr_reindexEquiv e he hb]

@[blueprint "uni:vat-img-to-expr-reindex-equiv"
  (statement := /-- The first-order forms: $[\![F^e]\!]$ erased along $\theta'$ is $[\![F]\!]$
    erased along $\theta'\circ e$. -/)]
theorem img_toExpr_reindexEquiv [Fintype ι] [FinEnum ι] {Z : Type*} (e : X ≃ Y)
    (he : (enum X).map e = enum Y) {blk' : Y → Fin L} (hb : ∀ x, blk' (e x) = blk x)
    (F : BlockProduct blk ι) (θ' : Y → Z) :
    (ofExpr (reindexEquiv e hb F).toExpr).map θ' = (ofExpr F.toExpr).map (θ' ∘ e) := by
  rw [← ofExpr_rename, ← ofExpr_rename, toExpr_reindexEquiv e he hb, rename_rename_vat]

omit [DecidableEq X] [DecidableEq Y] in
@[blueprint "uni:vat-eval-reindex-equiv"
  (statement := /-- The value of $F^e$ at $\sigma$ is the value of $F$ at $\sigma\circ e$. -/)]
theorem eval_reindexEquiv [Fintype ι] [FinEnum ι] (e : X ≃ Y) (he : (enum X).map e = enum Y)
    {blk' : Y → Fin L} (hb : ∀ x, blk' (e x) = blk x) (F : BlockProduct blk ι)
    (σ : Y → Bool) : (reindexEquiv e hb F).eval σ = F.eval (σ ∘ e) := by
  classical
  rw [← BlockProduct.eval_toExpr, ← BlockProduct.eval_toExpr, toExpr_reindexEquiv e he hb,
    Cert.Expr.eval_rename]

omit [DecidableEq X] [DecidableEq Y] in
@[blueprint "uni:vat-layout-equiv-order"
  (statement := /-- The bijection of a layout view is order-preserving. -/)]
theorem map_layoutEquiv_enum (hL : LayoutIs blk θ ℓ) :
    (enum X).map (layoutEquiv hL) = enum (Fin ℓ.2.length) := by
  rw [enum_fin]
  exact map_layoutFin_enum hL

omit [DecidableEq X] [DecidableEq Y] [FinEnum Y] in
@[blueprint "uni:vat-layout-equiv-blk"
  (statement := /-- A second layout $\mathrm{blk}_2$ of $X$ moved to $\{0,\dots,n-1\}$ along
    the bijection of a layout view: $\mathrm{blk}_2\circ\theta'^{-1}$. -/)]
theorem layoutEquiv_blk (hL : LayoutIs blk θ ℓ) {L₂ : ℕ} (blk₂ : X → Fin L₂) (x : X) :
    (blk₂ ∘ layoutFinInv hL) (layoutEquiv hL x) = blk₂ x := by
  simp [layoutEquiv]

@[blueprint "uni:vat-img-to-expr-reindex-layout"
  (statement := /-- \textbf{A second layout through the bijection of a layout view.} For a
    representation $G$ over $X$ in any layout $\mathrm{blk}_2$, moved to
    $\{0,\dots,n-1\}$ along the bijection of a layout view of $\mathrm{blk}$ (layout
    $\mathrm{blk}_2\circ\theta'^{-1}$): its expression erased along $\mathrm{val}$ is the
    expression of $G$ erased along $\theta$ (the hypothesis \texttt{hgE} of the two-layout
    certificates). -/)]
theorem img_toExpr_reindexLayout [Fintype ι] [FinEnum ι] (hL : LayoutIs blk θ ℓ) {L₂ : ℕ}
    {blk₂ : X → Fin L₂} (G : BlockProduct blk₂ ι) :
    (ofExpr (reindexEquiv (layoutEquiv hL) (layoutEquiv_blk hL blk₂) G).toExpr).map Fin.val =
      (ofExpr G.toExpr).map θ :=
  img_toExpr_reindexEquiv _ (map_layoutEquiv_enum hL) _ G Fin.val

end ReindexEquiv

end TC0SubExp.Uniform.Side
