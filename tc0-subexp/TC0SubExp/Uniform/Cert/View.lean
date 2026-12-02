import TC0SubExp.Uniform.CertFO.Flat
import TC0SubExp.Certified.Basic
import TC0SubExp.Cert.Rename

/-!
# First-order views of semantic objects (stage U5, pilot P2)

The generators of the certificate layer are functions of typed semantic data: a block product
`F : BlockProduct blk ι` over a finite type of variables, with tables as functions. A
certificate is about a function of first-order data into lists of flat steps over `ℕ`. This
module gives the two bridges, as definitions and proved equations (no certificate):

* **Erasure.** `FExpr.map`, `FAtom.map`, `FJudgement.map`, `FAxiom.map`, `FStep.map` rename the
  variables of first-order data; the erasure of a list over `Fin n` is
  `π.map (FStep.map Fin.val)`. The first-order forms commute with renaming
  (`ofExpr_rename`, `ofAtom_rename`, `ofJ_rename`, `ofAxiom_rename`).
* **Enumerations.** `enum (Fin n) = List.finRange n`; the enumerations of a sum and of a product
  are the concatenation and the product of the enumerations (`enum_fin`, `enum_sum`,
  `enum_prod`).
* **Views of block products.** A layout is viewed as `ℓ = (L, blk)` (the number of blocks and
  the block of every variable), the terms as a list `t` of pairs (coefficient, for every block
  the list of the values of its table in the order of `Cert.assignments`). `ofView ℓ h t` is the
  typed representation over `Fin ℓ.2.length` with index type `Fin t.length`. The images of the
  library's expressions of `ofView ℓ h t`, erased to `ℕ`, are first-order functions of the
  views: `img_tabExpr_ofView`, `img_termExpr_ofView`, `img_toExpr_ofView`, and for the
  operations `add`, `mul` of `BlockProduct` the views `t ++ t'` and `TView.mul t t'`
  (`img_toExpr_add`, `img_termExpr_mul`, `img_toExpr_mul`).

The equations carry the well-formedness of the views (`TView.WF`: every table has `2 ^ q`
values for its `q` variables); the first-order functions read lists with defaults (`getD`),
which no equation evaluates outside its hypotheses.
-/

namespace TC0SubExp

namespace CertFO

open Cert

universe u v w

/-! ### Renaming of first-order data -/

section Map

variable {V : Type u} {W : Type v}

mutual
/-- Renaming of the variables of a first-order expression. -/
@[blueprint "uni:view-fexpr-map"
  (statement := /-- The renaming $e^\theta$ of a first-order expression along a map
    $\theta\colon V\to W$ of variables: the variable list of every table is renamed, the
    lists of values are kept. -/)]
def FExpr.map (f : V → W) : FExpr V → FExpr W
  | .const c => .const c
  | .tab xs vals => .tab (xs.map f) vals
  | .neg a => .neg (FExpr.map f a)
  | .add a b => .add (FExpr.map f a) (FExpr.map f b)
  | .mul a b => .mul (FExpr.map f a) (FExpr.map f b)
  | .sum es => .sum (FExpr.mapList f es)
  | .prod es => .prod (FExpr.mapList f es)
/-- Renaming of a list of first-order expressions. -/
def FExpr.mapList (f : V → W) : List (FExpr V) → List (FExpr W)
  | [] => []
  | e :: es => FExpr.map f e :: FExpr.mapList f es
end

@[simp, blueprint "uni:view-fexpr-maplist"
  (statement := /-- The renaming of a list of expressions is the list of the renamings. -/)]
theorem FExpr.mapList_eq_map (f : V → W) (es : List (FExpr V)) :
    FExpr.mapList f es = es.map (FExpr.map f) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [FExpr.mapList, ih]

/-- Renaming on the constructors (the simp set of the erasure). -/
@[simp, blueprint "uni:view-fexpr-map-ctor"
  (statement := /-- Renaming commutes with the constructors of first-order expressions. -/)]
theorem FExpr.map_ctor (f : V → W) (c : ℤ) (xs : List V) (vals : List ℤ) (a b : FExpr V)
    (es : List (FExpr V)) :
    (FExpr.const c).map f = .const c ∧ (FExpr.tab xs vals).map f = .tab (xs.map f) vals ∧
      a.neg.map f = (a.map f).neg ∧ (a.add b).map f = (a.map f).add (b.map f) ∧
      (a.mul b).map f = (a.map f).mul (b.map f) ∧
      (FExpr.sum es).map f = .sum (es.map (FExpr.map f)) ∧
      (FExpr.prod es).map f = .prod (es.map (FExpr.map f)) := by
  simp [FExpr.map]

/-- Renaming of the variables of a first-order atom. -/
@[blueprint "uni:view-fatom-map"
  (statement := /-- The renaming of a first-order atom: the variable of a literal and the
    expressions of an equation or of a sign condition are renamed. -/)]
def FAtom.map (f : V → W) : FAtom V → FAtom W
  | .lit x b => .lit (f x) b
  | .eq a b => .eq (a.map f) (b.map f)
  | .nonneg a => .nonneg (a.map f)

/-- Renaming of the variables of a first-order judgement. -/
@[blueprint "uni:view-fjudgement-map"
  (statement := /-- The renaming of a first-order judgement, atom by atom. -/)]
def FJudgement.map (f : V → W) (J : FJudgement V) : FJudgement W :=
  ⟨J.ante.map (FAtom.map f), J.succ.map (FAtom.map f)⟩

/-- Renaming of the variables of a raw axiom. -/
@[blueprint "uni:view-faxiom-map"
  (statement := /-- The renaming of a raw axiom: the axiom of the same kind on the renamed
    parameters. -/)]
def FAxiom.map (f : V → W) : FAxiom V → FAxiom W
  | .tt X Γ Δ => .tt (X.map f) (Γ.map (FAtom.map f)) (Δ.map (FAtom.map f))
  | .refl a => .refl (a.map f)
  | .symm a b => .symm (a.map f) (b.map f)
  | .trans a b c => .trans (a.map f) (b.map f) (c.map f)
  | .congrNeg a a' => .congrNeg (a.map f) (a'.map f)
  | .congrAdd a a' b b' => .congrAdd (a.map f) (a'.map f) (b.map f) (b'.map f)
  | .congrMul a a' b b' => .congrMul (a.map f) (a'.map f) (b.map f) (b'.map f)
  | .congrSum es es' => .congrSum (es.map (FExpr.map f)) (es'.map (FExpr.map f))
  | .congrProd es es' => .congrProd (es.map (FExpr.map f)) (es'.map (FExpr.map f))
  | .congrNonneg a b => .congrNonneg (a.map f) (b.map f)
  | .addComm a b => .addComm (a.map f) (b.map f)
  | .addAssoc a b c => .addAssoc (a.map f) (b.map f) (c.map f)
  | .addZero a => .addZero (a.map f)
  | .addNeg a => .addNeg (a.map f)
  | .mulComm a b => .mulComm (a.map f) (b.map f)
  | .mulAssoc a b c => .mulAssoc (a.map f) (b.map f) (c.map f)
  | .mulOne a => .mulOne (a.map f)
  | .mulAdd a b c => .mulAdd (a.map f) (b.map f) (c.map f)
  | .sumSnoc es e => .sumSnoc (es.map (FExpr.map f)) (e.map f)
  | .prodSnoc es e => .prodSnoc (es.map (FExpr.map f)) (e.map f)
  | .sqNonneg a => .sqNonneg (a.map f)
  | .addNonneg a b => .addNonneg (a.map f) (b.map f)
  | .addEqZero a b => .addEqZero (a.map f) (b.map f)
  | .mulEqZero a b => .mulEqZero (a.map f) (b.map f)

/-- Renaming of the variables of a flat step. -/
@[blueprint "uni:view-fstep-map"
  (statement := /-- The renaming of a flat step; the \emph{erasure} of a list of flat steps
    over $\{0,\dots,n-1\}$ is its renaming along $\mathrm{Fin}\,n\to\mathbb N$. -/)]
def FStep.map (f : V → W) : FStep V → FStep W
  | .hyp J => .hyp (J.map f)
  | .ax a => .ax (a.map f)
  | .struct J₀ J => .struct (J₀.map f) (J.map f)
  | .cut P J => .cut (P.map f) (J.map f)

/-- A default atom (`0 = 0`), for the extensions by a default value of the reindexing lemmas. -/
@[blueprint "uni:view-fatom-default"
  (statement := /-- The default first-order atom is $\underline0=\underline0$. -/)]
instance : Inhabited (FAtom V) := ⟨.eq (.const 0) (.const 0)⟩

/-! ### The first-order forms commute with renaming -/

/-- The first-order form of a renamed expression is the renamed first-order form. -/
@[simp, blueprint "uni:view-ofexpr-rename"
  (statement := /-- The first-order form of the renaming $e^\theta$ of an expression is the
    renaming of its first-order form. -/)]
theorem ofExpr_rename (f : V → W) (e : Expr V) : ofExpr (e.rename f) = (ofExpr e).map f := by
  induction e with
  | const c => rfl
  | tab xs g => simp [Expr.rename, ofExpr, FExpr.map]
  | neg a ih => simp [Expr.rename, ofExpr, FExpr.map, ih]
  | add a b iha ihb => simp [Expr.rename, ofExpr, FExpr.map, iha, ihb]
  | mul a b iha ihb => simp [Expr.rename, ofExpr, FExpr.map, iha, ihb]
  | sum es ih =>
    simp only [Expr.rename, ofExpr, FExpr.map, Expr.renameList_eq_map, ofExprList_eq_map,
      FExpr.mapList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)
  | prod es ih =>
    simp only [Expr.rename, ofExpr, FExpr.map, Expr.renameList_eq_map, ofExprList_eq_map,
      FExpr.mapList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)

@[simp, blueprint "uni:view-ofatom-rename"
  (statement := /-- The first-order form of a renamed atom is the renamed first-order
    form. -/)]
theorem ofAtom_rename (f : V → W) (P : Atom V) : ofAtom (P.rename f) = (ofAtom P).map f := by
  cases P <;> simp [Atom.rename, ofAtom, FAtom.map]

@[simp, blueprint "uni:view-ofj-rename"
  (statement := /-- The first-order form of a renamed judgement is the renamed first-order
    form. -/)]
theorem ofJ_rename (f : V → W) (J : Judgement V) : ofJ (J.rename f) = (ofJ J).map f := by
  simp [Judgement.rename, ofJ, FJudgement.map, Function.comp_def]

@[simp, blueprint "uni:view-ofaxiom-rename"
  (statement := /-- The raw form of a renamed axiom is the renamed raw form. -/)]
theorem ofAxiom_rename (f : V → W) (a : Axiom V) : ofAxiom (a.rename f) = (ofAxiom a).map f := by
  cases a <;> simp [Axiom.rename, ofAxiom, FAxiom.map, ofExprList_eq_map, Function.comp_def]

end Map

/-! ### Enumerations of `Fin n`, sums and products -/

section Enum

open Certified

/-- The list of an enumeration built from a list is the list without duplicates. -/
@[blueprint "uni:view-tolist-oflist"
  (statement := /-- The enumeration of a type given by an exhaustive list is that list without
    its repetitions. -/)]
theorem toList_ofList {α : Type u} [DecidableEq α] (xs : List α) (h : ∀ x : α, x ∈ xs) :
    @FinEnum.toList α (FinEnum.ofList xs h) = xs.dedup := by
  change (List.finRange xs.dedup.length).map xs.dedup.get = xs.dedup
  rw [← List.ofFn_eq_map, List.ofFn_get]

@[simp, blueprint "uni:view-enum-fin"
  (statement := /-- The enumeration of $\{0,\dots,n-1\}$ is $(0,\dots,n-1)$. -/)]
theorem enum_fin (n : ℕ) : enum (Fin n) = List.finRange n := by
  rw [enum, FinEnum.fin, toList_ofList, (List.nodup_finRange n).dedup]

@[simp, blueprint "uni:view-enum-sum"
  (statement := /-- The enumeration of a disjoint union $\alpha\sqcup\beta$ is the enumeration
    of $\alpha$ followed by the enumeration of $\beta$. -/)]
theorem enum_sum (α : Type u) (β : Type v) [FinEnum α] [FinEnum β] :
    enum (α ⊕ β) = (enum α).map Sum.inl ++ (enum β).map Sum.inr := by
  rw [enum, FinEnum.sum, toList_ofList, List.Nodup.dedup]
  · rfl
  · refine List.Nodup.append ((nodup_enum α).map Sum.inl_injective)
      ((nodup_enum β).map Sum.inr_injective) ?_
    simp [List.disjoint_left]

@[simp, blueprint "uni:view-enum-prod"
  (statement := /-- The enumeration of a product $\alpha\times\beta$ is the product of the
    enumerations, the first factor outside. -/)]
theorem enum_prod (α : Type u) (β : Type v) [FinEnum α] [FinEnum β] :
    enum (α × β) = (enum α) ×ˢ (enum β) := by
  rw [enum, FinEnum.prod, toList_ofList, List.Nodup.dedup]
  · rfl
  · exact (nodup_enum α).product (nodup_enum β)

@[blueprint "uni:view-map-fin-range-get"
  (statement := /-- A map over the indices of a list, of a function of the entries, is the map
    over the list. -/)]
theorem map_finRange_getElem {β : Type u} {γ : Type v} (l : List β) (g : β → γ) :
    (List.finRange l.length).map (fun i => g l[i]) = l.map g := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

@[simp, blueprint "uni:view-map-val-fin-range"
  (statement := /-- The values of $(0,\dots,n-1)$ in $\mathrm{Fin}\,n$ are
    $(0,\dots,n-1)$. -/)]
theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp

@[simp, blueprint "uni:view-map-fin-range-val"
  (statement := /-- A map over $\{0,\dots,n-1\}$ of a function of the value of the index is the
    map over $(0,\dots,n-1)$. -/)]
theorem map_finRange_val {β : Type u} (n : ℕ) (g : ℕ → β) :
    (List.finRange n).map (fun j => g j.val) = (List.range n).map g := by
  rw [← map_val_finRange, List.map_map]
  rfl

@[blueprint "uni:view-map-fin-range-eq-range"
  (statement := /-- A map over $\{0,\dots,n-1\}$ is the map over $(0,\dots,n-1)$ of the
    extension of the function by a default value above $n$ (which is never read). -/)]
theorem map_finRange_eq_range {β : Type u} [Inhabited β] (n : ℕ) (f : Fin n → β) :
    (List.finRange n).map f =
      (List.range n).map fun k => if h : k < n then f ⟨k, h⟩ else default := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_map, List.length_finRange] at h₁
  simp [h₁]

@[blueprint "uni:view-map-fin-product-eq-range"
  (statement := /-- A map over the pairs of $\{0,\dots,n-1\}\times\{0,\dots,m-1\}$ (first
    factor outside) is the corresponding concatenation over $(0,\dots,n-1)$ and
    $(0,\dots,m-1)$ of the extension by a default value (which is never read). -/)]
theorem map_finRange_product_eq_range {β : Type u} [Inhabited β] (n m : ℕ)
    (f : Fin n × Fin m → β) :
    (List.finRange n ×ˢ List.finRange m).map f =
      (List.range n).flatMap fun a => (List.range m).map fun b =>
        if h : a < n ∧ b < m then f (⟨a, h.1⟩, ⟨b, h.2⟩) else default := by
  simp only [SProd.sprod, List.product, List.map_flatMap, List.map_map]
  rw [← map_val_finRange n, List.flatMap_map]
  congr 1
  funext a
  rw [← map_val_finRange m, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp

end Enum

/-! ### Tables as lists of values -/

section Tables

open Certified

@[blueprint "uni:view-tabulate-tabfun"
  (statement := /-- The tabulation of the table function of a list of $2^q$ values is that
    list. -/)]
theorem tabulate_tabFun {q : ℕ} {vals : List ℤ} (h : vals.length = 2 ^ q) :
    tabulate q (tabFun q vals) = vals := by
  apply List.ext_getElem (by simp [tabulate, Cert.EncSize.length_assignments, h])
  intro i h₁ h₂
  simp only [tabulate, List.getElem_map]
  rw [tabFun_getElem (by simpa [tabulate] using h₁), List.take_of_length_le (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

@[blueprint "uni:view-tabulate-mul"
  (statement := /-- The tabulation of a product of two functions is the entrywise product of
    the tabulations. -/)]
theorem tabulate_mul (q : ℕ) (f g : List Bool → ℤ) :
    tabulate q (fun a => f a * g a) = List.zipWith (· * ·) (tabulate q f) (tabulate q g) := by
  simp [tabulate, List.zipWith_map, List.zipWith_self]

@[blueprint "uni:view-map-assign-of"
  (statement := /-- For a list $\mathbf x$ of $q$ distinct variables and $a\in\{0,1\}^q$, the
    values of the assignment $\mathbf x\mapsto a$ on $\mathbf x$ are $a$. -/)]
theorem map_assignOf {X : Type u} [DecidableEq X] {xs : List X} (hxs : xs.Nodup)
    {a : List Bool} (ha : a.length = xs.length) : xs.map (assignOf xs a) = a := by
  apply List.ext_getElem (by simp [ha])
  intro i h₁ h₂
  simp only [List.getElem_map, assignOf, hxs.idxOf_getElem, List.getElem?_eq_getElem h₂,
    Option.getD_some]

end Tables

/-! ### Views of layouts and of block products -/

/-- The view of a layout: the number `L` of blocks and the list of the blocks of the variables
`0, …, n - 1`. -/
@[blueprint "uni:view-lview"
  (statement := /-- The \emph{view of a layout} is a pair $(L,\mathbf b)$: the number of blocks
    and the list $\mathbf b=(b_0,\dots,b_{n-1})$ of the blocks of the variables
    $0,\dots,n-1$. -/)]
abbrev LView : Type := ℕ × List ℕ

/-- The view of the terms of a block product: for every term its coefficient and, for every
block, the list of the values of its table in the order of `Cert.assignments`. -/
@[blueprint "uni:view-tview"
  (statement := /-- The \emph{view of the terms} of a block product is a list of pairs
    $(u_i,(\mathbf f_{i0},\dots,\mathbf f_{i,L-1}))$: the coefficient of the term and, for
    every block $j$, the list $\mathbf f_{ij}$ of the $2^{|X_j|}$ values of its table, in the
    enumeration of $\{0,1\}^{|X_j|}$ of the encoding of table terms. -/)]
abbrev TView : Type := List (ℤ × List (List ℤ))

namespace LView

/-- A layout view is well formed if every block number is below the number of blocks. -/
@[blueprint "uni:view-lview-ok"
  (statement := /-- A layout view $(L,\mathbf b)$ is \emph{well formed} if $b_x<L$ for every
    variable $x$. -/)]
def OK (ℓ : LView) : Prop := ∀ b ∈ ℓ.2, b < ℓ.1

/-- The layout map of a well-formed view. -/
@[blueprint "uni:view-lview-blk"
  (statement := /-- The layout $x\mapsto b_x$ of a well-formed view, on the variables
    $\{0,\dots,n-1\}$. -/)]
def blk (ℓ : LView) (h : ℓ.OK) : Fin ℓ.2.length → Fin ℓ.1 :=
  fun x => ⟨ℓ.2[x], h _ (List.getElem_mem _)⟩

/-- The variables of a block, as numbers. -/
@[blueprint "uni:view-block-vars-n"
  (statement := /-- The list of the variables of the block $j$ of a layout view, in
    increasing order. -/)]
def blockVarsN (ℓ : LView) (j : ℕ) : List ℕ :=
  (List.range ℓ.2.length).filter fun x => ℓ.2.getD x 0 = j

@[simp, blueprint "uni:view-map-block-vars"
  (statement := /-- The variables of the block $j$ of the layout of a well-formed view, as
    numbers, are the variables of the block $j$ of the view. -/)]
theorem map_blockVars (ℓ : LView) (h : ℓ.OK) (j : Fin ℓ.1) :
    (Layout.blockVars (ℓ.blk h) j).map Fin.val = ℓ.blockVarsN j := by
  rw [Layout.blockVars, enum_fin, blockVarsN, ← map_val_finRange, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp [blk, Fin.ext_iff, List.getD_eq_getElem?_getD]

@[simp, blueprint "uni:view-length-block-vars"
  (statement := /-- The two lists of the variables of a block have the same length. -/)]
theorem length_blockVars (ℓ : LView) (h : ℓ.OK) (j : Fin ℓ.1) :
    (Layout.blockVars (ℓ.blk h) j).length = (ℓ.blockVarsN j).length := by
  rw [← map_blockVars ℓ h j, List.length_map]

end LView

namespace TView

/-- The well-formedness of a terms view: every term has `L` tables, the table of block `j`
with `2 ^ q` values for the `q` variables of the block. -/
@[blueprint "uni:view-tview-wf"
  (statement := /-- A terms view is \emph{well formed} for a layout view $(L,\mathbf b)$ if
    every term has $L$ lists of values and the list of the block $j$ has $2^{|X_j|}$
    entries. -/)]
def WF (ℓ : LView) (t : TView) : Prop :=
  ∀ a ∈ t, a.2.length = ℓ.1 ∧ ∀ j < ℓ.1, (a.2.getD j []).length = 2 ^ (ℓ.blockVarsN j).length

/-- The product of two terms: product of the coefficients, entrywise products of the
tables. -/
@[blueprint "uni:view-mul-term"
  (statement := /-- The product of two terms: the product of the coefficients and, block by
    block, the entrywise product of the lists of values. -/)]
def mulTerm (a b : ℤ × List (List ℤ)) : ℤ × List (List ℤ) :=
  (a.1 * b.1, List.zipWith (List.zipWith (· * ·)) a.2 b.2)

/-- The view of the product of two representations: the products of all pairs of terms, the
first factor outside (the order of the enumeration of a product). -/
@[blueprint "uni:view-tview-mul"
  (statement := /-- The view of a product $F\cdot G$: the products of the pairs of terms, in
    the order of the enumeration of the product of the index sets. -/)]
def mul (t t' : TView) : TView := (t ×ˢ t').map fun p => mulTerm p.1 p.2

@[blueprint "uni:view-wf-append"
  (statement := /-- The concatenation of two well-formed terms views is well formed. -/)]
theorem WF.append {ℓ : LView} {t t' : TView} (h : WF ℓ t) (h' : WF ℓ t') : WF ℓ (t ++ t') :=
  fun a ha => (List.mem_append.1 ha).elim (h a) (h' a)

@[blueprint "uni:view-wf-mul"
  (statement := /-- The product of two well-formed terms views is well formed. -/)]
theorem WF.mul {ℓ : LView} {t t' : TView} (h : WF ℓ t) (h' : WF ℓ t') : WF ℓ (mul t t') := by
  intro c hc
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hc
  obtain ⟨ha, hb⟩ := List.mem_product.1 hab
  obtain ⟨ha1, ha2⟩ := h a ha
  obtain ⟨hb1, hb2⟩ := h' b hb
  refine ⟨by simp [mulTerm, ha1, hb1], fun j hj => ?_⟩
  have e1 := ha2 j hj
  have e2 := hb2 j hj
  rw [List.getD_eq_getElem?_getD] at e1 e2 ⊢
  simp only [mulTerm, List.getElem?_zipWith]
  rw [List.getElem?_eq_getElem (by omega)] at e1 ⊢
  rw [List.getElem?_eq_getElem (by omega)] at e2 ⊢
  simp only [Option.getD_some] at e1 e2 ⊢
  simp [e1, e2]

end TView

open Certified

/-- The typed block product of a view: variables `Fin n`, the layout of the view, terms
`Fin t.length`. -/
@[blueprint "uni:view-of-view"
  (statement := /-- The block-product representation of a view: the variables
    $\{0,\dots,n-1\}$ in the layout of the view, the terms $\{0,\dots,|t|-1\}$, the
    coefficients of the view and as table $f_{ij}$ the table function of the list of values of
    the term $i$ and the block $j$, read on the variables of the block in their order. -/)]
noncomputable def ofView (ℓ : LView) (h : ℓ.OK) (t : TView) :
    BlockProduct (ℓ.blk h) (Fin t.length) where
  coeff i := t[i].1
  tab i j b := tabFun (Layout.blockVars (ℓ.blk h) j).length (t[i].2.getD j [])
    ((Layout.blockVars (ℓ.blk h) j).map (Layout.extend (ℓ.blk h) j b))

@[simp, blueprint "uni:view-of-view-coeff"
  (statement := /-- The coefficient of the term $i$ of the representation of a view is the
    coefficient of the term $i$ of the view. -/)]
theorem ofView_coeff (ℓ : LView) (h : ℓ.OK) (t : TView) (i : Fin t.length) :
    (ofView ℓ h t).coeff i = t[i].1 := rfl

@[simp, blueprint "uni:view-getelem-eq-getd"
  (statement := /-- The entry of a terms view at an index below its length, as an access with
    a default (the default is never read). -/)]
theorem TView.getElem_eq_getD (t : TView) (i : Fin t.length) : t[i] = t.getD i.1 (0, []) := by
  simp [List.getD_eq_getElem?_getD]

/-- The first-order image of one term of a view (variables as numbers). -/
@[blueprint "uni:view-term-of"
  (statement := /-- The first-order expression of a term of a view:
    $\underline{u}\cdot\prod(\mathrm{Tab}_{\mathbf f_j}(X_j))_{j<L}$ with the variables of the
    blocks as numbers. -/)]
def termOf (ℓ : LView) (a : ℤ × List (List ℤ)) : FExpr ℕ :=
  .mul (.const a.1) (.prod ((List.range ℓ.1).map fun j => .tab (ℓ.blockVarsN j) (a.2.getD j [])))

/-- The first-order image of the expression of a view. -/
@[blueprint "uni:view-to-f"
  (statement := /-- The first-order expression of a view: the sum of the expressions of its
    terms. -/)]
def toF (ℓ : LView) (t : TView) : FExpr ℕ := .sum (t.map (termOf ℓ))

section Images

variable (ℓ : LView) (h : ℓ.OK)

/-- **The image of a table term**, for any representation whose table is a function of the
values of the variables of the block. -/
@[blueprint "uni:view-img-tab-expr-of"
  (statement := /-- If the table $f_{ij}$ of a representation in the layout of a view is
    $f_{ij}(x|_{X_j})=g(x(X_j))$, the erased first-order form of
    $\mathrm{Tab}_{f_{ij}}(X_j)$ is the table term on the variables of the block $j$ of the
    view with the tabulation of $g$. -/)]
theorem img_tabExpr_of {ι : Type w} (F : BlockProduct (ℓ.blk h) ι) (i : ι) (j : Fin ℓ.1)
    (g : List Bool → ℤ)
    (hF : ∀ σ, F.tab i j (Layout.restr (ℓ.blk h) j σ) = g ((Layout.blockVars (ℓ.blk h) j).map σ)) :
    (ofExpr (F.tabExpr i j)).map Fin.val =
      .tab (ℓ.blockVarsN j) (tabulate (ℓ.blockVarsN j).length g) := by
  rw [BlockProduct.tabExpr, tabOf, ofExpr, FExpr.map, LView.map_blockVars,
    LView.length_blockVars]
  congr 1
  have hnd : (Layout.blockVars (ℓ.blk h) j).Nodup := (nodup_enum _).filter _
  refine List.map_congr_left fun a ha => ?_
  rw [hF, map_assignOf hnd]
  rw [Cert.mem_assignments.1 ha, LView.length_blockVars]

/-- The image of a table term of a view. -/
@[simp, blueprint "uni:view-img-tab-expr"
  (statement := /-- The erased first-order form of the table term $\mathrm{Tab}_{f_{ij}}(X_j)$
    of the representation of a well-formed view is the table term on the variables of the
    block with the list of values of the view. -/)]
theorem img_tabExpr_ofView {t : TView} (ht : TView.WF ℓ t) (i : Fin t.length) (j : Fin ℓ.1) :
    (ofExpr ((ofView ℓ h t).tabExpr i j)).map Fin.val =
      .tab (ℓ.blockVarsN j) (t[i].2.getD j []) := by
  have hw := (ht t[i] (List.getElem_mem _)).2 j j.2
  rw [img_tabExpr_of ℓ h _ i j (tabFun (ℓ.blockVarsN j).length (t[i].2.getD j [])) fun σ => ?_]
  · rw [tabulate_tabFun hw]
  simp only [ofView, LView.length_blockVars]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp [Layout.extend, Layout.restr, (Layout.mem_blockVars _ _ _).1 hx]

/-- **The image of a term**, from the images of its tables. -/
@[blueprint "uni:view-img-term-expr-of"
  (statement := /-- If every table term of the term $i$ has the erased first-order form
    $\mathrm{Tab}_{\mathbf f_j}(X_j)$, the erased form of the term is
    $\underline{u_i}\cdot\prod(\mathrm{Tab}_{\mathbf f_j}(X_j))_{j<L}$. -/)]
theorem img_termExpr_of {ι : Type w} (F : BlockProduct (ℓ.blk h) ι) (i : ι)
    (vals : ℕ → List ℤ)
    (hF : ∀ j : Fin ℓ.1, (ofExpr (F.tabExpr i j)).map Fin.val = .tab (ℓ.blockVarsN j) (vals j)) :
    (ofExpr (F.termExpr i)).map Fin.val = termOf ℓ (F.coeff i, (List.range ℓ.1).map vals) := by
  simp only [BlockProduct.termExpr, termOf, ofExpr, ofExprList_eq_map, FExpr.map,
    FExpr.mapList_eq_map, List.map_map]
  congr 2
  rw [← map_val_finRange, List.map_map, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp [hF j, List.getD_eq_getElem?_getD, List.getElem?_map, j.2]

/-- The image of a term of a view. -/
@[simp, blueprint "uni:view-img-term-expr"
  (statement := /-- The erased first-order form of the expression of the term $i$ of the
    representation of a well-formed view is the expression of the term $i$ of the view. -/)]
theorem img_termExpr_ofView {t : TView} (ht : TView.WF ℓ t) (i : Fin t.length) :
    (ofExpr ((ofView ℓ h t).termExpr i)).map Fin.val = termOf ℓ t[i] := by
  rw [img_termExpr_of ℓ h _ i (fun j => t[i].2.getD j []) fun j => img_tabExpr_ofView ℓ h ht i j]
  simp only [termOf, ofView]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  simp [List.getD_eq_getElem?_getD, List.mem_range.1 hj]

/-- The image of the expression of a view. -/
@[simp, blueprint "uni:view-img-to-expr"
  (statement := /-- The erased first-order form of the expression $[\![F]\!]$ of the
    representation of a well-formed view is the first-order expression of the view. -/)]
theorem img_toExpr_ofView {t : TView} (ht : TView.WF ℓ t) :
    (ofExpr (ofView ℓ h t).toExpr).map Fin.val = toF ℓ t := by
  simp only [BlockProduct.toExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map, enum_fin, toF]
  congr 1
  rw [← map_finRange_getElem t (termOf ℓ)]
  refine List.map_congr_left fun i _ => ?_
  exact img_termExpr_ofView ℓ h ht i

/-! #### Sums and products of views -/

variable {t t' : TView}

@[simp, blueprint "uni:view-img-term-add-inl"
  (statement := /-- The erased form of a term of $F+G$ that comes from $F$ is the expression of
    that term of the view of $F$. -/)]
theorem img_termExpr_add_inl (ht : TView.WF ℓ t) (i : Fin t.length) :
    (ofExpr (((ofView ℓ h t).add (ofView ℓ h t')).termExpr (.inl i))).map Fin.val =
      termOf ℓ t[i] :=
  img_termExpr_ofView ℓ h ht i

@[simp, blueprint "uni:view-img-term-add-inr"
  (statement := /-- The erased form of a term of $F+G$ that comes from $G$ is the expression of
    that term of the view of $G$. -/)]
theorem img_termExpr_add_inr (ht' : TView.WF ℓ t') (i : Fin t'.length) :
    (ofExpr (((ofView ℓ h t).add (ofView ℓ h t')).termExpr (.inr i))).map Fin.val =
      termOf ℓ t'[i] :=
  img_termExpr_ofView ℓ h ht' i

@[simp, blueprint "uni:view-img-to-expr-add"
  (statement := /-- The erased form of the expression $[\![F+G]\!]$ of the sum of the
    representations of two well-formed views is the expression of the concatenated view. -/)]
theorem img_toExpr_add (ht : TView.WF ℓ t) (ht' : TView.WF ℓ t') :
    (ofExpr ((ofView ℓ h t).add (ofView ℓ h t')).toExpr).map Fin.val = toF ℓ (t ++ t') := by
  simp only [BlockProduct.toExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map, enum_sum, enum_fin, toF, List.map_append]
  congr 2
  · rw [← map_finRange_getElem t (termOf ℓ)]
    exact List.map_congr_left fun i _ => img_termExpr_add_inl ℓ h ht i
  · rw [← map_finRange_getElem t' (termOf ℓ)]
    exact List.map_congr_left fun i _ => img_termExpr_add_inr ℓ h ht' i

@[simp, blueprint "uni:view-img-tab-mul"
  (statement := /-- The erased form of the table term of block $j$ of the term $(i,i')$ of
    $F\cdot G$ (two well-formed views) is the table term with the entrywise product of the two
    lists of values. -/)]
theorem img_tabExpr_mul (ht : TView.WF ℓ t) (ht' : TView.WF ℓ t')
    (p : Fin t.length × Fin t'.length) (j : Fin ℓ.1) :
    (ofExpr (((ofView ℓ h t).mul (ofView ℓ h t')).tabExpr p j)).map Fin.val =
      .tab (ℓ.blockVarsN j)
        (List.zipWith (· * ·) (t[p.1].2.getD j []) (t'[p.2].2.getD j [])) := by
  have hw := ht t[p.1] (List.getElem_mem _)
  have hw' := ht' t'[p.2] (List.getElem_mem _)
  rw [img_tabExpr_of ℓ h _ p j (fun a => tabFun (ℓ.blockVarsN j).length (t[p.1].2.getD j []) a *
    tabFun (ℓ.blockVarsN j).length (t'[p.2].2.getD j []) a) fun σ => ?_]
  · rw [tabulate_mul, tabulate_tabFun (hw.2 j j.2), tabulate_tabFun (hw'.2 j j.2)]
  · simp only [BlockProduct.mul, ofView, LView.length_blockVars]
    congr 1 <;> congr 1 <;> refine List.map_congr_left fun x hx => ?_ <;>
      simp [Layout.extend, Layout.restr, (Layout.mem_blockVars _ _ _).1 hx]

@[simp, blueprint "uni:view-img-term-mul"
  (statement := /-- The erased form of the term $(i,i')$ of the product $F\cdot G$ of the
    representations of two well-formed views is the expression of the product of the two
    terms of the views. -/)]
theorem img_termExpr_mul (ht : TView.WF ℓ t) (ht' : TView.WF ℓ t')
    (p : Fin t.length × Fin t'.length) :
    (ofExpr (((ofView ℓ h t).mul (ofView ℓ h t')).termExpr p)).map Fin.val =
      termOf ℓ (TView.mulTerm t[p.1] t'[p.2]) := by
  have hw := ht t[p.1] (List.getElem_mem _)
  have hw' := ht' t'[p.2] (List.getElem_mem _)
  rw [img_termExpr_of ℓ h _ p (fun j => List.zipWith (· * ·) (t[p.1].2.getD j [])
    (t'[p.2].2.getD j [])) fun j => img_tabExpr_mul ℓ h ht ht' p j]
  simp only [termOf, TView.mulTerm]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.1 hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj',
    Option.map_some, Option.getD_some, List.getElem?_zipWith]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  rfl

@[blueprint "uni:view-map-product-get"
  (statement := /-- A map over the pairs of indices of two lists, of a function of the
    entries, is the map over the product of the lists. -/)]
theorem map_product_getElem {β γ δ : Type u} (l : List β) (l' : List γ) (g : β → γ → δ) :
    (List.finRange l.length ×ˢ List.finRange l'.length).map (fun p => g l[p.1] l'[p.2]) =
      (l ×ˢ l').map fun p => g p.1 p.2 := by
  simp only [SProd.sprod, List.product, List.map_flatMap, List.map_map, Function.comp_def]
  have e : ∀ i : Fin l.length, (List.finRange l'.length).map (fun x => g l[i] l'[x]) =
      l'.map (g l[i]) := fun i => map_finRange_getElem l' (g l[i])
  simp only [e]
  rw [List.flatMap_def, List.flatMap_def, map_finRange_getElem l (fun a => l'.map (g a))]

@[simp, blueprint "uni:view-img-to-expr-mul"
  (statement := /-- The erased form of the expression $[\![F\cdot G]\!]$ of the product of the
    representations of two well-formed views is the expression of the product view. -/)]
theorem img_toExpr_mul (ht : TView.WF ℓ t) (ht' : TView.WF ℓ t') :
    (ofExpr ((ofView ℓ h t).mul (ofView ℓ h t')).toExpr).map Fin.val = toF ℓ (TView.mul t t') := by
  simp only [BlockProduct.toExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map, enum_prod, enum_fin, toF, TView.mul]
  congr 1
  rw [show List.map (termOf ℓ ∘ fun p => TView.mulTerm p.1 p.2) (t ×ˢ t') =
    (t ×ˢ t').map (fun p => termOf ℓ (TView.mulTerm p.1 p.2)) from rfl,
    ← map_product_getElem t t' fun a b => termOf ℓ (TView.mulTerm a b)]
  exact List.map_congr_left fun p _ => img_termExpr_mul ℓ h ht ht' p

end Images

/-! ### Views of the tables of a network -/

@[simp, blueprint "uni:view-ofexpr-wire-tab"
  (statement := /-- The first-order form of the table term of a wire $e$ is the table term on
    $(x_e,y_e)$ with the values $(1,0,0,1)$. -/)]
theorem ofExpr_wireTab {E : Type u} [DecidableEq E] (e : E) :
    ofExpr (Network.wireTab e) = .tab [.inl e, .inr e] [1, 0, 0, 1] := by
  simp [Network.wireTab, tabOf, ofExpr, tabulate, Cert.assignments, assignOf]

@[blueprint "uni:view-occ-lit-val"
  (statement := /-- The variable of the literal at an occurrence $(j,i)$ of a CNF, as a number,
    is read from the CNF with its variables as numbers. -/)]
theorem occLit_val {m : ℕ} (F : CNF m) (e : F.Occ) :
    ((F.occLit e).1 : ℕ) =
      (((F.map fun C => C.map fun l => ((l.1 : ℕ), l.2)).getD e.1 []).getD e.2 (0, false)).1 := by
  simp [CNF.occLit, List.getD_eq_getElem?_getD]

end CertFO

end TC0SubExp
