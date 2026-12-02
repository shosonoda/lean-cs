import TC0SubExp.Uniform.Cert.TwoLayout
import TC0SubExp.Uniform.Cert.ViewAt
import TC0SubExp.Uniform.Side.Basis
import TC0SubExp.Uniform.Cert.Rename
import TC0SubExp.Certified.Lift

/-!
# The lifting step (`lem:lift`) with its lists named (stage U5, part H)

The four producing statements of `Certified/Lift.lean` (`restrict_transport`, `parent_cert`,
`assembly`, `lift_cert`): generators, realized statements (`Cert.LRealizes`), the library
statements recovered.

**Design D4.** The block-product rules are applied to representations over any
variable type `X` (the tuple representations live over the endpoint bits `E ⊕ E`); their
certificates are about representations over numbered variables `Fin n` in the layout of a
layout view. So every block-product rule is called on moved representations and the list is
renamed back along `θ'⁻¹ = layoutFinInv hL`:

* `LiftU.twoAt.gen`: `thm:two` at `reindexAt hL.ok hL F` and `termsFin (moveSnd hL G)` (the
  second representation, in any layout of `X`, moved along the same bijection and with its
  terms renumbered) with the computed prefix bases of the three families; at universe `0` it is
  definitionally the generator of `two_layout_cert_at` (`secondRep`, `bdOf`;
  `LiftU.P.twoAt.gen_eq` in `LiftCert.lean`).
* `LiftU.prepAt hL F = termsFin (reindexAt hL.ok hL F)`: the restriction rule
  (`restrictAt.gen`) and the rule `toExpr_sumRestrict_mul` run at prepared representations
  (terms `Fin m`), so that their certificates over `Fin n` apply.
* The parent identity runs over `Fin n` for `F`, `F₁`, `F₂` (one layout) with the moved set
  `moveSet hL S`; the sum over its assignments is the library's sum over the assignments of
  `S` (`map_fix_enum_moveSet`). The children `G₁`, `G₂` are reached through their own layout
  views (the child transport takes a layout view of each of its two layouts).
* `LiftU.twoAt.gen`, `LiftU.LRealizes.two_at`: `thm:two` through a layout view.
* `LiftU.LRealizes.restrict_transport`, `LiftU.LRealizes.parent_cert`: the library's proofs
  with this generator; the layout view is an argument (one view of the layout of `F`).
* `LiftU.LRealizes.assembly`: at the level of expressions (no layout).
* `LiftU.LRealizes.lift_cert`: the layout views of the physical layouts of the directions are
  a family `hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)`; for the network over numbered
  types this is `physLView` along `bitNum` (`layoutIs_physLView`).
* The library statements are recovered with the canonical layout view of any layout
  (`LiftU.layoutIs_canon`: the numbering of the enumeration). The library takes no list by
  choice in these four statements (all sums are over enumeration instances), so no statement
  is restated on explicit lists.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift BlockProduct Uniform.Side

universe u v v' u₁ u₂ u₃

namespace LiftU

/-! ## The canonical layout view of a layout -/

section Canon

variable {X : Type u} [FinEnum X] {L : ℕ}

/-- The canonical numbering of the variables: the position in the enumeration. -/
@[blueprint "uni:lift-canon-theta"
  (statement := /-- The canonical numbering of a type with an enumeration: $x\mapsto$ its
    position in the enumeration. -/)]
def canonTheta (x : X) : ℕ := (FinEnum.equiv x : ℕ)

/-- The canonical layout view of a layout: the blocks of the enumerated variables. -/
@[blueprint "uni:lift-canon-view"
  (statement := /-- The canonical layout view of a layout $\mathrm{blk}:X\to[L]$: $(L,\mathbf b)$
    with $\mathbf b$ the blocks of the variables in the order of the enumeration. -/)]
def canonView (blk : X → Fin L) : LView := (L, (enum X).map fun x => (blk x : ℕ))

@[blueprint "uni:lift-layout-is-canon"
  (statement := /-- \textbf{Every layout has a layout view}: the canonical view along the
    canonical numbering. -/)]
theorem layoutIs_canon (blk : X → Fin L) : LayoutIs blk canonTheta (canonView blk) := by
  have he : enum X = (List.finRange (FinEnum.card X)).map FinEnum.equiv.symm := rfl
  refine ⟨rfl, ?_, fun x => ?_⟩
  · simp only [canonView, List.length_map, he, List.map_map, List.length_finRange]
    rw [← map_val_finRange]
    refine List.map_congr_left fun i _ => ?_
    simp [canonTheta]
  · simp only [canonView, canonTheta, he, List.map_map]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    simp

end Canon

/-! ## Size of a representation moved along a bijection of the variables -/

section SizeEquiv

variable {X : Type u} {Y : Type u₁} [Fintype X] [Fintype Y] {L : ℕ} {blk : X → Fin L}
  {ι : Type v} [Fintype ι]

@[blueprint "uni:lift-cells-equiv"
  (statement := /-- A layout moved along a bijection of the variables has the same number of
    table cells. -/)]
theorem cells_reindexEquiv (e : X ≃ Y) {blk' : Y → Fin L} (hb : ∀ x, blk' (e x) = blk x) :
    Layout.cells blk' = Layout.cells blk := by
  unfold Layout.cells
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Fintype.card_congr (Equiv.subtypeEquiv e.symm fun y => ?_)
  rw [← hb (e.symm y), Equiv.apply_symm_apply]

@[blueprint "uni:lift-width-equiv"
  (statement := /-- A representation moved along a bijection of the variables has the same
    width. -/)]
theorem width_reindexEquiv [DecidableEq X] [DecidableEq Y] [FinEnum X] (e : X ≃ Y)
    {blk' : Y → Fin L} (hb : ∀ x, blk' (e x) = blk x) (F : BlockProduct blk ι) :
    (reindexEquiv e hb F).width = F.width := by
  unfold BlockProduct.width
  congr 1
  refine Finset.sup_congr rfl fun i _ => Finset.sup_congr rfl fun j _ => ?_
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    exact Finset.le_sup (f := fun b => (F.tab i j b).natAbs.size) (Finset.mem_univ _)
  · refine Finset.sup_le fun b _ => ?_
    have hy : ∀ y : {y : Y // blk' y = j}, blk (e.symm y.1) = j := fun y => by
      rw [← hb (e.symm y.1), Equiv.apply_symm_apply]; exact y.2
    have hab : (fun v : {v : X // blk v = j} =>
        (fun y : {y : Y // blk' y = j} => b ⟨e.symm y.1, hy y⟩)
          ⟨e v.1, (hb v.1).trans v.2⟩) = b := by
      funext v
      simp
    refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun a =>
      ((reindexEquiv e hb F).tab i j a).natAbs.size)
      (Finset.mem_univ fun y : {y : Y // blk' y = j} => b ⟨e.symm y.1, hy y⟩))
    change _ = (F.tab i j _).natAbs.size
    rw [hab]

@[blueprint "uni:lift-size-equiv"
  (statement := /-- A representation moved along a bijection of the variables has the same
    size. -/)]
theorem size_reindexEquiv [DecidableEq X] [DecidableEq Y] [FinEnum X] (e : X ≃ Y) {blk' : Y → Fin L}
    (hb : ∀ x, blk' (e x) = blk x) (F : BlockProduct blk ι) :
    (reindexEquiv e hb F).size = F.size := by
  unfold BlockProduct.size
  rw [cells_reindexEquiv e hb, width_reindexEquiv e hb]

end SizeEquiv

/-! ## The terms renumbered by their positions -/

section TermsFin

variable {X : Type u} {L : ℕ} {blk : X → Fin L} {ι : Type v}

/-- The terms of a representation renumbered by their positions in the enumeration. -/
@[blueprint "uni:lift-terms-fin"
  (statement := /-- The representation with the terms renumbered by their positions in the
    enumeration of the index type: the term $k$ is the term at position $k$ (the operation
    \texttt{termsFin} of the two-layout certificates, for any universe). -/)]
def termsFin [FinEnum ι] (F : BlockProduct blk ι) : BlockProduct blk (Fin (enum ι).length) where
  coeff k := F.coeff (enum ι)[k]
  tab k := F.tab (enum ι)[k]

@[blueprint "uni:lift-map-fin-range-get"
  (statement := /-- The entries of a list at the positions $0,\dots,|l|-1$ form the list. -/)]
theorem map_finRange_getElem_lift {γ : Type*} (l : List γ) :
    (List.finRange l.length).map (fun k => l[k]) = l := by
  simp

@[blueprint "uni:lift-terms-fin-expr"
  (statement := /-- Renumbering the terms does not change the expression. -/)]
theorem toExpr_termsFin [FinEnum X] [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) :
    (termsFin F).toExpr = F.toExpr := by
  simp only [BlockProduct.toExpr, enum_fin]
  congr 1
  conv_rhs => rw [← map_finRange_getElem_lift (enum ι), List.map_map]
  rfl

@[blueprint "uni:lift-terms-fin-eval"
  (statement := /-- Renumbering the terms does not change the value. -/)]
theorem eval_termsFin [FinEnum X] [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (σ : X → Bool) : (termsFin F).eval σ = F.eval σ := by
  classical
  rw [← BlockProduct.eval_toExpr, ← BlockProduct.eval_toExpr, toExpr_termsFin]

@[blueprint "uni:lift-sup-enum"
  (statement := /-- The supremum over the positions of the enumeration is the supremum over the
    elements. -/)]
theorem sup_enum_getElem_lift [Fintype ι] [FinEnum ι] (g : ι → ℕ) :
    (Finset.univ : Finset (Fin (enum ι).length)).sup (fun i => g (enum ι)[i]) =
      Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_enum k)
    exact Finset.le_sup (f := fun i : Fin (enum ι).length => g (enum ι)[i])
      (Finset.mem_univ ⟨i, hi⟩)

@[blueprint "uni:lift-terms-fin-size"
  (statement := /-- Renumbering the terms does not change the size. -/)]
theorem size_termsFin [Fintype X] [DecidableEq X] [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) : (termsFin F).size = F.size := by
  unfold BlockProduct.size
  congr 1
  · rw [Fintype.card_fin, length_enum]
  · unfold BlockProduct.width
    exact congrArg (· + 1) (congrArg₂ max (sup_enum_getElem_lift fun k => (F.coeff k).natAbs.size)
      (sup_enum_getElem_lift fun k =>
        Finset.univ.sup fun j => Finset.univ.sup fun a => (F.tab k j a).natAbs.size))

end TermsFin

/-! ## The two-layout generator through a layout view -/

namespace P

/-- The generator of `thm:two` at the computed prefix bases of the three families. -/
@[blueprint "uni:lift-two-comp-gen"
  (statement := /-- The generator of \texttt{thm:two} at the computed prefix bases: of $F$, of
    $G$ and of every difference representation of a transition test. -/)]
noncomputable def twoComp.gen {Y : Type u} [Fintype Y] [FinEnum Y] [DecidableEq Y] {L L' : ℕ}
    {blk : Y → Fin L} {blk' : Y → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk' κ) : List (FStep Y) :=
  Certified.P.twoLayoutCert.gen F G (prefixBasisOf F) (prefixBasisOf G)
    fun j k y j' =>
      prefixBasisOf (F.transDiff (prefixBasisOf F j) (prefixBasisOf F (j + 1)) G k y) j'

/-- The second representation moved to the numbered variables of a layout view. -/
@[blueprint "uni:lift-move-snd"
  (statement := /-- A representation $G$ in any layout $\mathrm{blk}'$ of $X$, moved to
    $\{0,\dots,n-1\}$ along the bijection $\theta'$ of a layout view of another layout of
    $X$ (layout $\mathrm{blk}'\circ\theta'^{-1}$). -/)]
noncomputable def moveSnd {X : Type u} [FinEnum X] {L L' : ℕ} {blk : X → Fin L} {θ : X → ℕ}
    {ℓ : LView} (hL : LayoutIs blk θ ℓ) {blk' : X → Fin L'} {κ : Type v'}
    (G : BlockProduct blk' κ) : BlockProduct (blk' ∘ layoutFinInv hL) κ :=
  reindexEquiv (layoutEquiv hL) (layoutEquiv_blk hL blk') G

/-- **The generator of `thm:two` through a layout view.** -/
@[blueprint "uni:lift-two-at-gen"
  (statement := /-- \textbf{The two-layout generator through a layout view.} For $F$ in a
    layout with the layout view $\ell$ along $\theta$ and $G$ in any layout of the same
    variables: the generator of \texttt{thm:two} at the computed prefix bases for the moved
    representations $F'=\mathrm{reindexAt}(F)$ and $G'$, renamed back along
    $\theta'^{-1}$. -/)]
noncomputable def twoAt.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ) {blk' : X → Fin L'}
    {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ]
    [DecidableEq κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ) : List (FStep X) :=
  (twoComp.gen (reindexAt hL.ok hL F) (termsFin (moveSnd hL G))).map
    (FStep.map (layoutFinInv hL))

end P

section TwoAt

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L L' : ℕ} {blk : X → Fin L}
  {θ : X → ℕ} {ℓ : LView}

omit [Fintype X] in
@[blueprint "uni:lift-move-snd-expr"
  (statement := /-- Renamed back along $\theta'^{-1}$, the expression of the moved second
    representation is $[\![G]\!]$. -/)]
theorem rename_toExpr_moveSnd (hL : LayoutIs blk θ ℓ) {blk' : X → Fin L'} {κ : Type v'}
    [Fintype κ] [FinEnum κ] (G : BlockProduct blk' κ) :
    (P.moveSnd hL G).toExpr.rename (layoutFinInv hL) = G.toExpr := by
  rw [P.moveSnd, toExpr_reindexEquiv _ (map_layoutEquiv_enum hL)]
  exact rename_rename_of_leftInverse (layoutFinInv_layoutFin hL) _

@[blueprint "uni:lift-move-snd-size"
  (statement := /-- The moved second representation has the size of $G$. -/)]
theorem size_moveSnd (hL : LayoutIs blk θ ℓ) {blk' : X → Fin L'} {κ : Type v'} [Fintype κ]
    (G : BlockProduct blk' κ) : (P.moveSnd hL G).size = G.size :=
  size_reindexEquiv _ _ G

omit [Fintype X] [DecidableEq X] in
@[blueprint "uni:lift-move-snd-eval"
  (statement := /-- The value of the moved second representation at $\sigma$ is the value of
    $G$ at $\sigma\circ\theta'$. -/)]
theorem eval_moveSnd (hL : LayoutIs blk θ ℓ) {blk' : X → Fin L'} {κ : Type v'} [Fintype κ]
    [FinEnum κ] (G : BlockProduct blk' κ) (σ : Fin ℓ.2.length → Bool) :
    (P.moveSnd hL G).eval σ = G.eval (σ ∘ layoutFin hL) :=
  eval_reindexEquiv _ (map_layoutEquiv_enum hL) _ G σ

end TwoAt

@[blueprint "uni:lift-two-at"
  (statement := /-- \textbf{\texttt{thm:two} through a layout view.} There is an absolute
    constant $K$ such that for all representations $F$, $G$ of the same function in two
    layouts of a type $X$ and every layout view of the layout of $F$, the generator
    $\mathrm{twoAt}$ realizes $\Rightarrow[\![F]\!]=[\![G]\!]$ over $X$ with the cost
    $K(\mathrm{size}(F)+\mathrm{size}(G)+2)^K$ (the moved representations have the sizes of
    $F$ and $G$). -/)]
theorem LRealizes.two_at : ∃ K : ℕ, ∀ {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ)
    {blk' : X → Fin L'} {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ),
    (∀ x, F.eval x = G.eval x) →
    LRealizes (P.twoAt.gen hL F G) (∅ : Set (Judgement X)) certDepth
      (K * (F.size + G.size + 2) ^ K) ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨K, hK⟩ := Certified.LRealizes.two_layout_cert.{0, v, 0}
  refine ⟨K, fun {X} _ _ _ {L L'} {blk θ ℓ} hL {blk'} {ι κ} _ _ _ _ _ _ F G hFG => ?_⟩
  have hev : ∀ σ, (reindexAt hL.ok hL F).eval σ = (termsFin (P.moveSnd hL G)).eval σ :=
    fun σ => by rw [eval_reindexAt, eval_termsFin, eval_moveSnd, hFG]
  have hR := Cert.LRealizes.rename_closed (layoutFinInv hL)
    (hK _ _ _ _ _ _ _ (reindexAt hL.ok hL F) (termsFin (P.moveSnd hL G)) (prefixBasisOf _)
      (prefixBasisOf _) (fun j k y j' => prefixBasisOf _ j') hev) ∅
  change Cert.LRealizes (P.twoAt.gen hL F G) _ _ _ _ at hR
  rw [Judgement.rename_mk] at hR
  simp only [List.map_nil, List.map_cons, Atom.rename_eq, rename_toExpr_reindexAt,
    toExpr_termsFin, rename_toExpr_moveSnd, size_reindexAt, size_termsFin, size_moveSnd] at hR
  convert hR using 6

/-! ## Representations prepared for the certificates over numbered variables -/

section Prep

variable {X : Type u} [FinEnum X] {L : ℕ} {blk : X → Fin L} {ι : Type v}

/-- **The representation prepared for the certificates**: moved along a layout view, terms
renumbered. -/
@[blueprint "uni:lift-prep-at"
  (statement := /-- The representation prepared for the certificates over numbered variables:
    moved along a layout view (\texttt{reindexAt}) and with its terms renumbered by their
    positions ($F'' := \mathrm{termsFin}(\mathrm{reindexAt}(F))$, a representation over
    $\{0,\dots,n-1\}$ in the layout of the view with the terms $\{0,\dots,s-1\}$). -/)]
noncomputable def prepAt {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ) [FinEnum ι]
    (F : BlockProduct blk ι) : BlockProduct (ℓ.blk hL.ok) (Fin (enum ι).length) :=
  termsFin (reindexAt hL.ok hL F)

variable {θ : X → ℕ} {ℓ : LView}

@[blueprint "uni:lift-prep-at-expr"
  (statement := /-- The expression of the prepared representation is $[\![F]\!]$ renamed along
    $\theta'$. -/)]
theorem toExpr_prepAt [DecidableEq X] (hL : LayoutIs blk θ ℓ) [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) : (prepAt hL F).toExpr = F.toExpr.rename (layoutFin hL) := by
  rw [prepAt, toExpr_termsFin, toExpr_reindexAt]

@[blueprint "uni:lift-prep-at-rename"
  (statement := /-- Renamed back along $\theta'^{-1}$, the expression of the prepared
    representation is $[\![F]\!]$. -/)]
theorem rename_toExpr_prepAt [DecidableEq X] (hL : LayoutIs blk θ ℓ) [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) : (prepAt hL F).toExpr.rename (layoutFinInv hL) = F.toExpr := by
  rw [prepAt, toExpr_termsFin, rename_toExpr_reindexAt]

@[blueprint "uni:lift-prep-at-size"
  (statement := /-- The prepared representation has the size of $F$. -/)]
theorem size_prepAt [Fintype X] [DecidableEq X] (hL : LayoutIs blk θ ℓ) [Fintype ι]
    [FinEnum ι] (F : BlockProduct blk ι) : (prepAt hL F).size = F.size := by
  rw [prepAt, size_termsFin, size_reindexAt]
  convert rfl

@[blueprint "uni:lift-prep-at-restrict"
  (statement := /-- Restricting the prepared representation by $\rho\circ\theta'^{-1}$ is
    preparing the restriction $F^\rho$. -/)]
theorem restrict_prepAt (hL : LayoutIs blk θ ℓ) [FinEnum ι] (F : BlockProduct blk ι)
    (ρ : X → Option Bool) :
    (prepAt hL F).restrict (ρ ∘ layoutFinInv hL) = prepAt hL (F.restrict ρ) := by
  simp only [prepAt, termsFin, reindexAt, BlockProduct.restrict, Function.comp_apply,
    layoutFinInv_layoutFin]

end Prep

/-! ## The sum over the assignments of a set moved along a layout view -/

section MoveSet

variable {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ}
  {ℓ : LView}

/-- A set of variables moved to the numbered variables of a layout view. -/
@[blueprint "uni:lift-move-set"
  (statement := /-- A set $S$ of variables moved to $\{0,\dots,n-1\}$ along $\theta'$. -/)]
def moveSet (hL : LayoutIs blk θ ℓ) (S : Finset X) : Finset (Fin ℓ.2.length) :=
  S.map (layoutEquiv hL).toEmbedding

omit [DecidableEq X] in
@[blueprint "uni:lift-mem-move-set"
  (statement := /-- $\theta'(x)\in S'$ iff $x\in S$. -/)]
theorem mem_moveSet (hL : LayoutIs blk θ ℓ) (S : Finset X) (x : X) :
    layoutFin hL x ∈ moveSet hL S ↔ x ∈ S := by
  simp only [moveSet, Finset.mem_map_equiv]
  change layoutFinInv hL (layoutFin hL x) ∈ S ↔ x ∈ S
  rw [layoutFinInv_layoutFin]

omit [DecidableEq X] in
@[blueprint "uni:lift-card-move-set"
  (statement := /-- The moved set has as many elements as $S$. -/)]
theorem card_moveSet (hL : LayoutIs blk θ ℓ) (S : Finset X) :
    (moveSet hL S).card = S.card := Finset.card_map _

@[blueprint "uni:lift-map-val-enum-move-set"
  (statement := /-- The enumeration of the moved set is the image of the enumeration of $S$. -/)]
theorem map_val_enum_moveSet (hL : LayoutIs blk θ ℓ) (S : Finset X) :
    (enum (moveSet hL S)).map Subtype.val = ((enum S).map Subtype.val).map (layoutFin hL) := by
  rw [map_val_enum_finset, map_val_enum_finset, enum_fin, ← map_layoutFin_enum hL,
    List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp_apply, mem_moveSet]

@[blueprint "uni:lift-idx-move-set"
  (statement := /-- The position of $\theta'(x)$ in the enumeration of the moved set is the
    position of $x$ in the enumeration of $S$. -/)]
theorem idxOf_enum_moveSet (hL : LayoutIs blk θ ℓ) (S : Finset X) (x : X) (hx : x ∈ S) :
    (enum (moveSet hL S)).idxOf ⟨layoutFin hL x, (mem_moveSet hL S x).2 hx⟩ =
      (enum S).idxOf ⟨x, hx⟩ := by
  have h1 := idxOf_map_injective_vat (l := enum (moveSet hL S)) Subtype.val_injective
    ⟨layoutFin hL x, (mem_moveSet hL S x).2 hx⟩
  have h2 := idxOf_map_injective_vat (l := enum S) Subtype.val_injective ⟨x, hx⟩
  have h3 := idxOf_map_injective_vat (l := (enum S).map Subtype.val)
    (layoutFin_injective hL) x
  rw [← h1, ← h2, ← h3, map_val_enum_moveSet]

@[blueprint "uni:lift-length-enum-move-set"
  (statement := /-- The enumeration of the moved set has the length of that of $S$. -/)]
theorem length_enum_moveSet (hL : LayoutIs blk θ ℓ) (S : Finset X) :
    (enum (moveSet hL S)).length = (enum S).length := by
  have h := congrArg List.length (map_val_enum_moveSet hL S)
  simpa using h

@[blueprint "uni:lift-fix-move-set"
  (statement := /-- \textbf{The assignments of the moved set.} In the order of the
    enumerations, the assignments $a'$ of $S'$ read through $\theta'$ are the assignments of
    $S$: $(\mathrm{fix}_{S'}(a')\circ\theta')_{a'}=(\mathrm{fix}_S(a))_a$. -/)]
theorem map_fix_enum_moveSet (hL : LayoutIs blk θ ℓ) (S : Finset X) :
    (enum (moveSet hL S → Bool)).map (fun a => Layout.fix (moveSet hL S) a ∘ layoutFin hL) =
      (enum (S → Bool)).map (Layout.fix S) := by
  rw [enum_pi_bool, enum_pi_bool, length_enum_moveSet, List.map_map, List.map_map]
  refine List.map_congr_left fun m _ => ?_
  funext x
  simp only [Function.comp_apply, Layout.fix]
  by_cases hx : x ∈ S
  · have hx' := (mem_moveSet hL S x).2 hx
    simp only [hx, hx', ↓reduceDIte, funAt, length_enum_moveSet]
    convert congrArg (fun t => some (m.testBit ((enum ↥S).length - 1 - t)))
      (idxOf_enum_moveSet hL S x hx) using 5 <;> exact lawful_beq_subsingleton _ _
  · have hx' : layoutFin hL x ∉ moveSet hL S := fun h => hx ((mem_moveSet hL S x).1 h)
    simp only [hx, hx', ↓reduceDIte]

end MoveSet

/-! ## Realized rules through layout views -/

@[blueprint "uni:lift-to-expr-restrict-at"
  (statement := /-- \textbf{The restriction rule through a layout view.} The generator of
    \texttt{toExpr\_restrict} at the prepared representation and the partial assignment
    $\rho\circ\theta'^{-1}$, renamed back along $\theta'^{-1}$, realizes
    $\Rightarrow[\![F]\!]^\rho=[\![F^\rho]\!]$ with the cost of the library's rule. -/)]
theorem LRealizes.toExpr_restrict_at {X : Type u} [FinEnum X] [DecidableEq X]
    {L : ℕ} {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ) {ι : Type v}
    [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (ρ : X → Option Bool) :
    LRealizes ((BlockProduct.P.toExprRestrict.gen [] (prepAt hL F) (ρ ∘ layoutFinInv hL)).map
        (FStep.map (layoutFinInv hL))) (∅ : Set (Judgement X)) certDepth
      (40 * (F.toExpr.size + Atom.sizeList ([] : List (Atom X))) ^ 3)
      ([] ⟹ᶜ [.eq (F.toExpr.restrict ρ) (F.restrict ρ).toExpr]) := by
  have h := BlockProduct.LRealizes.toExpr_restrict (H := (∅ : Set (Judgement _)))
    (c := certDepth) (Γ := []) (prepAt hL F) (ρ ∘ layoutFinInv hL) (Nat.zero_le _) (by decide)
  have hR := Cert.LRealizes.rename_closed (layoutFinInv hL) h ∅
  change Cert.LRealizes ((BlockProduct.P.toExprRestrict.gen [] (prepAt hL F)
    (ρ ∘ layoutFinInv hL)).map (FStep.map (layoutFinInv hL))) _ _ _ _ at hR
  rw [Judgement.rename_mk] at hR
  have e1 : ((prepAt hL F).toExpr.restrict (ρ ∘ layoutFinInv hL)).rename (layoutFinInv hL) =
      F.toExpr.restrict ρ := by
    rw [← Expr.restrict_rename, rename_toExpr_prepAt]
  simp only [List.map_nil, List.map_cons, Atom.rename_eq, e1, restrict_prepAt,
    rename_toExpr_prepAt, Atom.sizeList_nil] at hR
  rw [toExpr_prepAt, Expr.size_rename] at hR
  simpa using hR

/-! ## Child transport -/

namespace P

/-- The restriction rule through a layout view. -/
@[blueprint "uni:lift-restrict-at-gen"
  (statement := /-- The generator of the restriction rule through a layout view: the
    generator of \texttt{toExpr\_restrict} at the prepared representation and
    $\rho\circ\theta'^{-1}$, renamed back along $\theta'^{-1}$. -/)]
noncomputable def restrictAt.gen {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ) {ι : Type v}
    [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (ρ : X → Option Bool) : List (FStep X) :=
  (BlockProduct.P.toExprRestrict.gen [] (prepAt hL F) (ρ ∘ layoutFinInv hL)).map
    (FStep.map (layoutFinInv hL))

/-- The generator of `restrict_transport`. -/
@[blueprint "uni:lift-restrict-transport-gen"
  (statement := /-- The generator of the child transport: the restriction rule for $F$
    (through the layout view of $F$), the two-layout generator through the layout view of $F$
    for $F^\rho$, $G^\rho$, the restriction rule for $G$ (through the layout view of $G$)
    backwards, chained by transitivity. -/)]
noncomputable def restrictTransport.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L' : ℕ} {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ)
    {blk' : X → Fin L'} {θ' : X → ℕ} {ℓ' : LView} (hL' : LayoutIs blk' θ' ℓ')
    {ι : Type v} {κ : Type v'} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (ρ : X → Option Bool) : List (FStep X) :=
  Cert.L.eqTrans.gen [] (F.toExpr.restrict ρ) (F.restrict ρ).toExpr (G.toExpr.restrict ρ)
    (restrictAt.gen hL F ρ)
    (Cert.L.eqTrans.gen [] (F.restrict ρ).toExpr (G.restrict ρ).toExpr (G.toExpr.restrict ρ)
      (twoAt.gen hL (F.restrict ρ) (G.restrict ρ))
      (Cert.L.eqSymm.gen [] (G.toExpr.restrict ρ) (G.restrict ρ).toExpr
        (restrictAt.gen hL' G ρ)))

end P

@[blueprint "uni:lift-restrict-transport"
  (statement := /-- \texttt{restrict\_transport}, with the list named: for layout views of the
    layouts of $F$ and $G$ the generator realizes
    $\Rightarrow[\![F]\!]^{\rho}=[\![G]\!]^{\rho}$ with the constants of the library. -/)]
theorem LRealizes.restrict_transport : ∃ C K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X]
    [DecidableEq X] (L L' : ℕ) (blk : X → Fin L) (blk' : X → Fin L') (θ : X → ℕ) (ℓ : LView)
    (hL : LayoutIs blk θ ℓ) (θ' : X → ℕ) (ℓ' : LView) (hL' : LayoutIs blk' θ' ℓ')
    (ι : Type v) (κ : Type v') [Fintype ι] [FinEnum ι] [DecidableEq ι]
    [Fintype κ] [FinEnum κ] [DecidableEq κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ)
    (ρ : X → Option Bool) (W : ℕ), 1 ≤ W → F.size ≤ W → G.size ≤ W →
    (∀ x, F.eval x = G.eval x) →
    LRealizes (P.restrictTransport.gen hL hL' F G ρ) (∅ : Set (Judgement X)) certDepth
      (C * W ^ K) ([] ⟹ᶜ [.eq (F.toExpr.restrict ρ) (G.toExpr.restrict ρ)]) := by
  obtain ⟨K₀, h₀⟩ := LRealizes.two_at.{u, v, v'}
  exact ⟨_, _, fun X _ _ _ L L' blk blk' θ ℓ hL θ' ℓ' hL' ι κ _ _ _ _ _ _ F G ρ W hW hF hG h =>
    by
    have s1 := LRealizes.toExpr_restrict_at hL F ρ
    have s2 := h₀ hL (F.restrict ρ) (G.restrict ρ) fun x => by
      rw [BlockProduct.eval_restrict, BlockProduct.eval_restrict, h]
    have s3 := LRealizes.eq_symm (LRealizes.toExpr_restrict_at hL' G ρ)
    have b1 := F.size_toExpr_le
    have b2 := G.size_toExpr_le
    have b3 := F.size_restrict_le ρ
    have b4 := G.size_restrict_le ρ
    have b5 := Literals.size_restrict_le ρ F.toExpr
    have b6 := Literals.size_restrict_le ρ G.toExpr
    have b7 := F.size_toExpr_restrict_le ρ
    have b8 := G.size_toExpr_restrict_le ρ
    refine (LRealizes.eq_trans s1 (LRealizes.eq_trans s2 s3)).mono_cost ?_
    cert_bd⟩

/-- The library statement, recovered at the canonical layout views. -/
example : type_of% @LiftCert.restrict_transport.{u, v, v'} := by
  obtain ⟨C, K, h⟩ := LRealizes.restrict_transport.{u, v, v'}
  exact ⟨C, K, fun X _ _ _ L L' blk blk' ι κ _ _ _ _ F G ρ W hW hF hG hFG => by
    classical
    exact (h X L L' blk blk' _ _ (layoutIs_canon blk) _ _ (layoutIs_canon blk') ι κ F G ρ W hW
      hF hG hFG).derives⟩

/-! ## The parent identity -/

section ParentEval

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L}
  {θ : X → ℕ} {ℓ : LView}

omit [Fintype X] [DecidableEq X] in
@[blueprint "uni:lift-sum-univ-enum"
  (statement := /-- A sum over all elements of a finite type with an enumeration is the sum of
    the list of the values in the enumeration. -/)]
theorem sum_univ_eq_enum {α : Type*} [Fintype α] [FinEnum α] (f : α → ℤ) :
    ∑ a, f a = ((enum α).map f).sum := by
  have hu : (Finset.univ : Finset α) = (enum α).toFinset := by
    ext a
    simp [mem_enum]
  rw [hu, List.sum_toFinset _ (nodup_enum α)]

omit [Fintype X] [DecidableEq X] in
@[blueprint "uni:lift-prep-at-eval"
  (statement := /-- The value of the prepared representation at $\sigma$ is the value of $F$ at
    $\sigma\circ\theta'$. -/)]
theorem eval_prepAt (hL : LayoutIs blk θ ℓ) {ι : Type v} [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) (σ : Fin ℓ.2.length → Bool) :
    (prepAt hL F).eval σ = F.eval (σ ∘ layoutFin hL) := by
  rw [← BlockProduct.eval_toExpr, toExpr_prepAt, Cert.Expr.eval_rename,
    BlockProduct.eval_toExpr]

omit [Fintype X] in
@[blueprint "uni:lift-eval-sum-restrict-prep"
  (statement := /-- The value of $\sum_{a'}(F_1''F_2'')^{S'\mapsto a'}$ at $\sigma$ is the value
    of $\sum_a(F_1F_2)^{S\mapsto a}$ at $\sigma\circ\theta'$. -/)]
theorem eval_sumRestrict_prepAt (hL : LayoutIs blk θ ℓ) {κ₁ κ₂ : Type v} [Fintype κ₁]
    [FinEnum κ₁] [Fintype κ₂] [FinEnum κ₂] (F₁ : BlockProduct blk κ₁)
    (F₂ : BlockProduct blk κ₂) (S : Finset X) (σ : Fin ℓ.2.length → Bool) :
    (((prepAt hL F₁).mul (prepAt hL F₂)).sumRestrict (moveSet hL S)).eval σ =
      ((F₁.mul F₂).sumRestrict S).eval (σ ∘ layoutFin hL) := by
  rw [BlockProduct.eval_sumRestrict, BlockProduct.eval_sumRestrict, sum_univ_eq_enum,
    sum_univ_eq_enum]
  have e : ∀ a : moveSet hL S → Bool,
      ((prepAt hL F₁).mul (prepAt hL F₂)).eval (Layout.override (Layout.fix (moveSet hL S) a) σ)
        = (fun ρ => (F₁.mul F₂).eval (Layout.override ρ (σ ∘ layoutFin hL)))
          (Layout.fix (moveSet hL S) a ∘ layoutFin hL) := fun a => by
    simp only [BlockProduct.eval_mul, eval_prepAt]
    rfl
  rw [List.map_congr_left fun a _ => e a]
  have h := congrArg (List.map fun ρ => (F₁.mul F₂).eval (Layout.override ρ (σ ∘ layoutFin hL)))
    (map_fix_enum_moveSet hL S)
  rw [List.map_map, List.map_map] at h
  exact congrArg List.sum h

end ParentEval

namespace P

/-- The parent identity over the numbered variables of the layout view. -/
@[blueprint "uni:lift-parent-fin-gen"
  (statement := /-- The part of the parent identity over the numbered variables of the layout
    view of $F$: the two-layout generator through the layout view of the layout of the view
    (equal layouts) for $F'$ and
    $\sum_{a'}(F_1''F_2'')^{S'\mapsto a'}$, then the rule \texttt{toExpr\_sumRestrict\_mul}
    for the prepared children $F_1''$, $F_2''$ and the moved set $S'$. -/)]
noncomputable def parentFin.gen {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ) {ι κ₁ κ₂ : Type v}
    [Fintype ι] [FinEnum ι] [DecidableEq ι] [Fintype κ₁] [FinEnum κ₁] [Fintype κ₂]
    [FinEnum κ₂] (F : BlockProduct blk ι) (F₁ : BlockProduct blk κ₁) (F₂ : BlockProduct blk κ₂)
    (S : Finset X) : List (FStep (Fin ℓ.2.length)) :=
  Cert.L.eqTrans.gen [] (reindexAt hL.ok hL F).toExpr
    (((prepAt hL F₁).mul (prepAt hL F₂)).sumRestrict (moveSet hL S)).toExpr
    (.sum ((enum (moveSet hL S → Bool)).map fun a =>
      .mul ((prepAt hL F₁).toExpr.restrict (Layout.fix (moveSet hL S) a))
        ((prepAt hL F₂).toExpr.restrict (Layout.fix (moveSet hL S) a))))
    (twoAt.gen (layoutIs_blk ℓ hL.ok) (reindexAt hL.ok hL F)
      (((prepAt hL F₁).mul (prepAt hL F₂)).sumRestrict (moveSet hL S)))
    (BlockProduct.P.toExprSumRestrictMul.gen [] (prepAt hL F₁) (prepAt hL F₂) (moveSet hL S))

/-- The generator of `parent_cert`. -/
@[blueprint "uni:lift-parent-gen"
  (statement := /-- The generator of the parent identity: the part over the numbered variables
    of the layout view of $F$, renamed back, then the congruence of the sum over the assignments
    $a'$ of the moved set of the products of the child transports at the partial assignments
    $\mathrm{fix}_{S'}(a')\circ\theta'$. -/)]
noncomputable def parent.gen {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X]
    {L L₁ L₂ : ℕ} {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ)
    {blk₁ : X → Fin L₁} {θ₁ : X → ℕ} {ℓ₁ : LView} (hL₁ : LayoutIs blk₁ θ₁ ℓ₁)
    {blk₂ : X → Fin L₂} {θ₂ : X → ℕ} {ℓ₂ : LView} (hL₂ : LayoutIs blk₂ θ₂ ℓ₂)
    {ι κ₁ κ₂ η₁ η₂ : Type v}
    [Fintype ι] [FinEnum ι] [DecidableEq ι] [Fintype κ₁] [FinEnum κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [FinEnum κ₂] [DecidableEq κ₂] [Fintype η₁] [FinEnum η₁] [DecidableEq η₁]
    [Fintype η₂] [FinEnum η₂] [DecidableEq η₂] (F : BlockProduct blk ι)
    (F₁ : BlockProduct blk κ₁) (F₂ : BlockProduct blk κ₂) (G₁ : BlockProduct blk₁ η₁)
    (G₂ : BlockProduct blk₂ η₂) (S : Finset X) : List (FStep X) :=
  Cert.L.eqTrans.gen [] F.toExpr
    (.sum ((enum (moveSet hL S → Bool)).map fun a =>
      .mul (F₁.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (F₂.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))))
    (.sum ((enum (moveSet hL S → Bool)).map fun a =>
      .mul (G₁.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (G₂.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))))
    ((parentFin.gen hL F F₁ F₂ S).map (FStep.map (layoutFinInv hL)))
    (Cert.L.congrSumMap.gen [] (enum (moveSet hL S → Bool))
      (fun a => Expr.mul (F₁.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (F₂.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL)))
      (fun a => Expr.mul (G₁.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (G₂.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL)))
      fun a => Cert.L.congrMul.gen []
        (F₁.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (G₁.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (F₂.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (G₂.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (restrictTransport.gen hL hL₁ F₁ G₁ (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (restrictTransport.gen hL hL₂ F₂ G₂ (Layout.fix (moveSet hL S) a ∘ layoutFin hL)))

end P

@[blueprint "uni:lift-restrict-prep-rename"
  (statement := /-- A restriction of the expression of a prepared representation, renamed back,
    is the restriction of $[\![F]\!]$ by the partial assignment read through $\theta'$. -/)]
theorem rename_restrict_prepAt {X : Type u} [FinEnum X] [DecidableEq X] {L : ℕ}
    {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ) {ι : Type v}
    [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) (ρ : Fin ℓ.2.length → Option Bool) :
    ((prepAt hL F).toExpr.restrict ρ).rename (layoutFinInv hL) =
      F.toExpr.restrict (ρ ∘ layoutFin hL) := by
  rw [toExpr_prepAt, Expr.restrict_rename, rename_rename_of_leftInverse]
  exact layoutFinInv_layoutFin hL

@[blueprint "uni:lift-parent"
  (statement := /-- \texttt{parent\_cert}, with the list named: for layout views of the layouts
    of $F$ (and $F_1$, $F_2$), $G_1$ and $G_2$ the generator realizes the parent identity with
    the constants of the library. -/)]
theorem LRealizes.parent_cert : ∃ C K : ℕ, ∀ (X : Type u) [Fintype X] [FinEnum X]
    [DecidableEq X] (L L₁ L₂ : ℕ)
    (blk : X → Fin L) (blk₁ : X → Fin L₁) (blk₂ : X → Fin L₂) (θ : X → ℕ) (ℓ : LView)
    (hL : LayoutIs blk θ ℓ) (θ₁ : X → ℕ) (ℓ₁ : LView) (hL₁ : LayoutIs blk₁ θ₁ ℓ₁)
    (θ₂ : X → ℕ) (ℓ₂ : LView) (hL₂ : LayoutIs blk₂ θ₂ ℓ₂) (ι κ₁ κ₂ η₁ η₂ : Type v)
    [Fintype ι] [FinEnum ι] [DecidableEq ι] [Fintype κ₁] [FinEnum κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [FinEnum κ₂] [DecidableEq κ₂] [Fintype η₁] [FinEnum η₁] [DecidableEq η₁]
    [Fintype η₂] [FinEnum η₂] [DecidableEq η₂] (F : BlockProduct blk ι)
    (F₁ : BlockProduct blk κ₁) (F₂ : BlockProduct blk κ₂) (G₁ : BlockProduct blk₁ η₁)
    (G₂ : BlockProduct blk₂ η₂) (S : Finset X) (W : ℕ),
    1 ≤ W → 2 ^ S.card ≤ W → F.size ≤ W → F₁.size ≤ W → F₂.size ≤ W → G₁.size ≤ W →
    G₂.size ≤ W → (∀ x, ((F₁.mul F₂).sumRestrict S).eval x = F.eval x) →
    (∀ x, F₁.eval x = G₁.eval x) → (∀ x, F₂.eval x = G₂.eval x) →
    LRealizes (P.parent.gen hL hL₁ hL₂ F F₁ F₂ G₁ G₂ S) (∅ : Set (Judgement X)) certDepth
      (C * W ^ K)
      ([] ⟹ᶜ [.eq F.toExpr (.sum ((enum (S → Bool)).map fun a =>
        .mul (G₁.toExpr.restrict (Layout.fix S a))
          (G₂.toExpr.restrict (Layout.fix S a))))]) := by
  obtain ⟨K₀, h₀⟩ := LRealizes.two_at.{0, v, 0}
  obtain ⟨C₁, K₁, h₁⟩ := LRealizes.restrict_transport.{u, v, v}
  exact ⟨_, _, fun X _ _ _ L L₁ L₂ blk blk₁ blk₂ θ ℓ hL θ₁ ℓ₁ hL₁ θ₂ ℓ₂ hL₂ ι κ₁ κ₂ η₁ η₂
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F F₁ F₂ G₁ G₂ S W hW hS hF hF₁ hF₂ hG₁ hG₂ hpar h1 h2 => by
    have hcd : certDepth = 16 := rfl
    have hΓ0 : Atom.depthList ([] : List (Atom (Fin ℓ.2.length))) ≤ certDepth := Nat.zero_le _
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ certDepth := Nat.zero_le _
    -- the part over the numbered variables of the layout view of `F`
    have heval : ∀ σ, (reindexAt hL.ok hL F).eval σ =
        (((prepAt hL F₁).mul (prepAt hL F₂)).sumRestrict (moveSet hL S)).eval σ := fun σ => by
      rw [eval_reindexAt, eval_sumRestrict_prepAt, hpar]
    have f1 := h₀ (layoutIs_blk ℓ hL.ok) (reindexAt hL.ok hL F)
      (((prepAt hL F₁).mul (prepAt hL F₂)).sumRestrict (moveSet hL S)) heval
    have f2 := BlockProduct.LRealizes.toExpr_sumRestrict_mul
      (H := (∅ : Set (Judgement (Fin ℓ.2.length)))) (c := certDepth) (Γ := [])
      (prepAt hL F₁) (prepAt hL F₂) (moveSet hL S) hΓ0 (by omega)
    have f12 : LRealizes (P.parentFin.gen hL F F₁ F₂ S) _ _ _ _ := LRealizes.eq_trans f1 f2
    have fR := Cert.LRealizes.rename_closed (layoutFinInv hL) f12 ∅
    unfold Cert.L.renameClosed.gen at fR
    rw [Cert.L.rename.gen_eq] at fR
    rw [Judgement.rename_mk] at fR
    simp only [List.map_nil, List.map_cons, Atom.rename_eq, rename_toExpr_reindexAt,
      Expr.rename, Expr.renameList_eq_map, List.map_map, Function.comp_def,
      rename_restrict_prepAt] at fR
    -- the child transports
    have hla : (enum (moveSet hL S → Bool)).length ≤ W := by
      rw [length_enum, BlockProduct.card_assign, card_moveSet]
      exact hS
    have hdF₁ : ∀ ρ : X → Option Bool, (F₁.toExpr.restrict ρ).opDepth ≤ 3 :=
      fun ρ => by rw [Literals.opDepth_restrict]; exact F₁.opDepth_toExpr_le
    have hdF₂ : ∀ ρ : X → Option Bool, (F₂.toExpr.restrict ρ).opDepth ≤ 3 :=
      fun ρ => by rw [Literals.opDepth_restrict]; exact F₂.opDepth_toExpr_le
    have hdG₁ : ∀ ρ : X → Option Bool, (G₁.toExpr.restrict ρ).opDepth ≤ 3 :=
      fun ρ => by rw [Literals.opDepth_restrict]; exact G₁.opDepth_toExpr_le
    have hdG₂ : ∀ ρ : X → Option Bool, (G₂.toExpr.restrict ρ).opDepth ≤ 3 :=
      fun ρ => by rw [Literals.opDepth_restrict]; exact G₂.opDepth_toExpr_le
    have s3 := LRealizes.congr_sum_map (H := (∅ : Set (Judgement X))) (c := certDepth)
      (Γ := []) (enum (moveSet hL S → Bool))
      (fun a => Expr.mul (F₁.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (F₂.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL)))
      (fun a => Expr.mul (G₁.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
        (G₂.toExpr.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))) _ _
      (fun a _ => LRealizes.congr_mul
        (h₁ X L L₁ blk blk₁ θ ℓ hL θ₁ ℓ₁ hL₁ κ₁ η₁ F₁ G₁
          (Layout.fix (moveSet hL S) a ∘ layoutFin hL) W hW hF₁ hG₁ h1)
        (h₁ X L L₂ blk blk₂ θ ℓ hL θ₂ ℓ₂ hL₂ κ₂ η₂ F₂ G₂
          (Layout.fix (moveSet hL S) a ∘ layoutFin hL) W hW hF₂ hG₂ h2) (by cert_od))
      hΓ (by cert_od)
    -- the sum over the assignments of the moved set is the library's sum
    have hb : ∀ f₁ f₂ : Expr X,
        (enum (moveSet hL S → Bool)).map (fun a =>
          Expr.mul (f₁.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))
            (f₂.restrict (Layout.fix (moveSet hL S) a ∘ layoutFin hL))) =
        (enum (S → Bool)).map (fun a =>
          Expr.mul (f₁.restrict (Layout.fix S a)) (f₂.restrict (Layout.fix S a))) := by
      intro f₁ f₂
      have h := congrArg (List.map fun ρ => Expr.mul (f₁.restrict ρ) (f₂.restrict ρ))
        (map_fix_enum_moveSet hL S)
      rw [List.map_map, List.map_map] at h
      exact h
    rw [← hb]
    have fs : LRealizes (P.parent.gen hL hL₁ hL₂ F F₁ F₂ G₁ G₂ S) _ _ _ _ :=
      LRealizes.eq_trans fR s3
    -- sizes
    have b0 := LiftCert.size_sumRestrict_mul_le (prepAt hL F₁) (prepAt hL F₂) (moveSet hL S)
    rw [size_prepAt, size_prepAt, card_moveSet] at b0
    have b0' := (((prepAt hL F₁).mul (prepAt hL F₂)).sumRestrict (moveSet hL S)).size_toExpr_le
    have b1 := F.size_toExpr_le
    have b1' : (reindexAt hL.ok hL F).size ≤ F.size :=
      le_of_eq (by convert size_reindexAt hL.ok hL F)
    have b1'' := (reindexAt hL.ok hL F).size_toExpr_le
    have b2 := F₁.size_toExpr_le
    have b3 := F₂.size_toExpr_le
    have b2' : (prepAt hL F₁).toExpr.size ≤ F₁.toExpr.size := by
      rw [toExpr_prepAt, Expr.size_rename]
    have b3' : (prepAt hL F₂).toExpr.size ≤ F₂.toExpr.size := by
      rw [toExpr_prepAt, Expr.size_rename]
    have b4 := G₁.size_toExpr_le
    have b5 := G₂.size_toExpr_le
    have hS' : 2 ^ (moveSet hL S).card ≤ W := by rw [card_moveSet]; exact hS
    have hla' : (enum (moveSet hL S → Bool)).length ≤ W := hla
    have b7 : ∀ ρ, ((prepAt hL F₁).toExpr.restrict ρ).size ≤ (prepAt hL F₁).toExpr.size :=
      fun ρ => Literals.size_restrict_le _ _
    have b8 : ∀ ρ, ((prepAt hL F₂).toExpr.restrict ρ).size ≤ (prepAt hL F₂).toExpr.size :=
      fun ρ => Literals.size_restrict_le _ _
    have b9 : ∀ ρ : X → Option Bool, (F₁.toExpr.restrict ρ).size ≤ F₁.toExpr.size :=
      fun ρ => Literals.size_restrict_le _ _
    have b10 : ∀ ρ : X → Option Bool, (F₂.toExpr.restrict ρ).size ≤ F₂.toExpr.size :=
      fun ρ => Literals.size_restrict_le _ _
    have b11 : ∀ ρ : X → Option Bool, (G₁.toExpr.restrict ρ).size ≤ G₁.toExpr.size :=
      fun ρ => Literals.size_restrict_le _ _
    have b12 : ∀ ρ : X → Option Bool, (G₂.toExpr.restrict ρ).size ≤ G₂.toExpr.size :=
      fun ρ => Literals.size_restrict_le _ _
    refine fs.mono_cost ?_
    cert_bd⟩

/-- The library statement, recovered at the canonical layout views. -/
example : type_of% @LiftCert.parent_cert.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.parent_cert.{u, v}
  exact ⟨C, K, fun X _ _ _ L L₁ L₂ blk blk₁ blk₂ ι κ₁ κ₂ η₁ η₂ _ _ _ _ _ _ _ _ _ _ F F₁ F₂ G₁
      G₂ S W hW hS hF hF₁ hF₂ hG₁ hG₂ hpar h1 h2 => by
    classical
    exact (h X L L₁ L₂ blk blk₁ blk₂ _ _ (layoutIs_canon blk) _ _ (layoutIs_canon blk₁) _ _
      (layoutIs_canon blk₂) ι κ₁ κ₂ η₁ η₂ F F₁ F₂ G₁ G₂ S W
      hW hS hF hF₁ hF₂ hG₁ hG₂ hpar h1 h2).derives⟩

/-! ## The sum over the parents -/

namespace P

/-- The generator of one assignment `a` in `assembly`: reindexing along the bijection, the
double sum as a sum over pairs, and the rectangular distributivity backwards. -/
@[blueprint "uni:lift-assembly-step-gen"
  (statement := /-- The generator of one assignment $a$ in the sum over the parents: the
    reindexing along $\lambda\mapsto(\lambda_L,\lambda_R)$, the double sum over $Q$ as a sum
    over $Q\times Q$ backwards, and the rectangular distributivity backwards. -/)]
noncomputable def assemblyStep.gen {X : Type u} [DecidableEq X] [FinEnum X] {P Q : Type v}
    [FinEnum P] [Fintype Q] [FinEnum Q] (e : P ≃ Q × Q) (S : Finset X) (g : Q → Expr X)
    (a : S → Bool) : List (FStep X) :=
  Cert.L.eqTrans.gen []
    (.sum ((enum P).map fun lam => Expr.mul ((g (e lam).1).restrict (Layout.fix S a))
      ((g (e lam).2).restrict (Layout.fix S a))))
    (.sum ((enum (Q × Q)).map fun q => Expr.mul ((g q.1).restrict (Layout.fix S a))
      ((g q.2).restrict (Layout.fix S a))))
    (.mul (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))
      (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a))))
    (Certified.L.sumEnumEquiv.gen [] e fun q : Q × Q => Expr.mul
      ((g q.1).restrict (Layout.fix S a)) ((g q.2).restrict (Layout.fix S a)))
    (Cert.L.eqTrans.gen []
      (.sum ((enum (Q × Q)).map fun q => Expr.mul ((g q.1).restrict (Layout.fix S a))
        ((g q.2).restrict (Layout.fix S a))))
      (.sum ((enum Q).map fun mu => .sum ((enum Q).map fun nu =>
        Expr.mul ((g mu).restrict (Layout.fix S a)) ((g nu).restrict (Layout.fix S a)))))
      (.mul (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))
        (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a))))
      (Cert.L.eqSymm.gen []
        (.sum ((enum Q).map fun mu => .sum ((enum Q).map fun nu =>
          Expr.mul ((g mu).restrict (Layout.fix S a)) ((g nu).restrict (Layout.fix S a)))))
        (.sum ((enum (Q × Q)).map fun q => Expr.mul ((g q.1).restrict (Layout.fix S a))
          ((g q.2).restrict (Layout.fix S a))))
        (Certified.L.sumEnumProd.gen [] fun q : Q × Q => Expr.mul
          ((g q.1).restrict (Layout.fix S a)) ((g q.2).restrict (Layout.fix S a))))
      (Cert.L.eqSymm.gen []
        (.mul (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))
          (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a))))
        (.sum ((enum Q).map fun mu => .sum ((enum Q).map fun nu =>
          Expr.mul ((g mu).restrict (Layout.fix S a)) ((g nu).restrict (Layout.fix S a)))))
        (Cert.Example.L.sumMulSum.gen ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a))
          ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))))

/-- The generator of `assembly`. -/
@[blueprint "uni:lift-assembly-gen"
  (statement := /-- The generator of the sum over the parents: the congruence of the sum over
    the parents (the generators of the parent identities), the interchange of the two sums,
    and the congruence of the sum over the assignments of the steps. -/)]
noncomputable def assembly.gen {X : Type u} [DecidableEq X] [FinEnum X] {P Q : Type v}
    [FinEnum P] [Fintype Q] [FinEnum Q] (e : P ≃ Q × Q) (S : Finset X) (p : P → Expr X)
    (g : Q → Expr X) (πp : P → List (FStep X)) : List (FStep X) :=
  Cert.L.eqTrans.gen [] (.sum ((enum P).map p))
    (.sum ((enum P).map fun lam => .sum ((enum (S → Bool)).map fun a =>
      .mul ((g (e lam).1).restrict (Layout.fix S a)) ((g (e lam).2).restrict (Layout.fix S a)))))
    (.sum ((enum (S → Bool)).map fun a =>
      .mul (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))
        (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))))
    (Cert.L.congrSumMap.gen [] (enum P) p
      (fun lam => .sum ((enum (S → Bool)).map fun a =>
        .mul ((g (e lam).1).restrict (Layout.fix S a))
          ((g (e lam).2).restrict (Layout.fix S a)))) πp)
    (Cert.L.eqTrans.gen []
      (.sum ((enum P).map fun lam => .sum ((enum (S → Bool)).map fun a =>
        .mul ((g (e lam).1).restrict (Layout.fix S a))
          ((g (e lam).2).restrict (Layout.fix S a)))))
      (.sum ((enum (S → Bool)).map fun a => .sum ((enum P).map fun lam =>
        .mul ((g (e lam).1).restrict (Layout.fix S a))
          ((g (e lam).2).restrict (Layout.fix S a)))))
      (.sum ((enum (S → Bool)).map fun a =>
        .mul (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))
          (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))))
      (Cert.L.sumComm.gen [] (enum P) (enum (S → Bool)) fun lam a =>
        Expr.mul ((g (e lam).1).restrict (Layout.fix S a))
          ((g (e lam).2).restrict (Layout.fix S a)))
      (Cert.L.congrSumMap.gen [] (enum (S → Bool))
        (fun a => .sum ((enum P).map fun lam =>
          Expr.mul ((g (e lam).1).restrict (Layout.fix S a))
            ((g (e lam).2).restrict (Layout.fix S a))))
        (fun a => .mul (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))
          (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a))))
        (assemblyStep.gen e S g)))

end P

@[blueprint "uni:lift-assembly"
  (statement := /-- \texttt{assembly}, with the lists named: if $\pi_\lambda$ realizes the
    parent identity of $\lambda$ for every parent $\lambda$, the generator realizes
    $\Rightarrow\sum(p_\lambda)_\lambda=\mathrm{SqSum}_S(\sum(g_\mu)_\mu)$ with the constants
    of the library. -/)]
theorem LRealizes.assembly : ∃ C K : ℕ, ∀ {X : Type u} [DecidableEq X] [FinEnum X]
    {P Q : Type v} [Fintype P] [FinEnum P] [Fintype Q] [FinEnum Q] (H : Set (Judgement X))
    (c : ℕ) (e : P ≃ Q × Q) (S : Finset X) (p : P → Expr X) (g : Q → Expr X)
    (πp : P → List (FStep X)) (W : ℕ),
    1 ≤ W → 8 ≤ c → 2 ^ S.card ≤ W → Fintype.card P ≤ W → (∀ lam, (p lam).size ≤ W) →
    (∀ mu, (g mu).size ≤ W) → (∀ lam, (p lam).opDepth ≤ 3) → (∀ mu, (g mu).opDepth ≤ 3) →
    (∀ lam, LRealizes (πp lam) H c W ([] ⟹ᶜ [.eq (p lam) (.sum ((enum (S → Bool)).map fun a =>
      .mul ((g (e lam).1).restrict (Layout.fix S a))
        ((g (e lam).2).restrict (Layout.fix S a))))])) →
    LRealizes (LiftU.P.assembly.gen e S p g πp) H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.sum ((enum P).map p)) (sqSumExpr S (.sum ((enum Q).map g)))]) :=
  ⟨_, _, fun {X} _ _ {P Q} _ _ _ _ H c e S p g πp W hW hc hS hP hp hg hdp hdg hpar => by
    have hΓ : Atom.depthList ([] : List (Atom X)) ≤ c := Nat.zero_le _
    have hlP : (enum P).length ≤ W := by
      rw [length_enum]
      exact hP
    have hQQ : Fintype.card (Q × Q) ≤ W := by
      rw [← Fintype.card_congr e]
      exact hP
    have hQ : Fintype.card Q ≤ W := by
      refine le_trans ?_ hQQ
      rw [Fintype.card_prod]
      exact Nat.le_mul_self _
    have hlQ : (enum Q).length ≤ W := by
      rw [length_enum]
      exact hQ
    have hlQQ : (enum (Q × Q)).length ≤ W := by
      rw [length_enum]
      exact hQQ
    have hla : (enum (S → Bool)).length ≤ W := by
      rw [length_enum, BlockProduct.card_assign]
      exact hS
    have hgr : ∀ (mu : Q) (a : S → Bool), ((g mu).restrict (Layout.fix S a)).size ≤ W :=
      fun mu a => (Literals.size_restrict_le _ _).trans (hg mu)
    have hdgr : ∀ (mu : Q) (a : S → Bool), ((g mu).restrict (Layout.fix S a)).opDepth ≤ 3 :=
      fun mu a => by rw [Literals.opDepth_restrict]; exact hdg mu
    -- (1) the parent identities, summed over the parents
    have s1 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) (enum P) p
      (fun lam => .sum ((enum (S → Bool)).map fun a =>
        .mul ((g (e lam).1).restrict (Layout.fix S a))
          ((g (e lam).2).restrict (Layout.fix S a))))
      πp (fun _ => W) (fun lam _ => hpar lam) hΓ (by cert_od)
    -- (2) interchange of the sums over the parents and over the assignments
    have s2 := LRealizes.sum_comm (H := H) (c := c) (Γ := []) (enum P) (enum (S → Bool))
      (fun lam a => Expr.mul ((g (e lam).1).restrict (Layout.fix S a))
        ((g (e lam).2).restrict (Layout.fix S a)))
      (d := 4) (fun lam _ a _ => by cert_od) hΓ (by omega)
    -- (3) for every assignment: reindexing, pairs, rectangular distributivity backwards
    have s3 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) (enum (S → Bool))
      (fun a => .sum ((enum P).map fun lam =>
        Expr.mul ((g (e lam).1).restrict (Layout.fix S a))
          ((g (e lam).2).restrict (Layout.fix S a))))
      (fun a => .mul (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)))
        (.sum ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a))))
      (LiftU.P.assemblyStep.gen e S g) _
      (fun a _ => by
        have q1 := LRealizes.sum_enum_equiv (H := H) (c := c) (Γ := []) e
          (fun q : Q × Q => Expr.mul ((g q.1).restrict (Layout.fix S a))
            ((g q.2).restrict (Layout.fix S a)))
          (d := 4) (fun q => by cert_od) hΓ (by omega)
        have q2 := LRealizes.sum_enum_prod (H := H) (c := c) (Γ := [])
          (fun q : Q × Q => Expr.mul ((g q.1).restrict (Layout.fix S a))
            ((g q.2).restrict (Layout.fix S a)))
          (d := 4) (fun q => by cert_od) hΓ (by omega)
        have q3 := Example.LRealizes.sum_mul_sum (H := H) (c := c)
          ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a))
          ((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)) (by cert_od)
        have e3 : (((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)).map fun x =>
            Expr.sum (((enum Q).map fun mu => (g mu).restrict (Layout.fix S a)).map
              (Expr.mul x))) =
            (enum Q).map fun mu => Expr.sum ((enum Q).map fun nu =>
              Expr.mul ((g mu).restrict (Layout.fix S a))
                ((g nu).restrict (Layout.fix S a))) := by
          simp only [List.map_map]
          rfl
        rw [e3] at q3
        exact LRealizes.eq_trans q1
          (LRealizes.eq_trans (LRealizes.eq_symm q2) (LRealizes.eq_symm q3)))
      hΓ (by cert_od)
    rw [LiftCert.sqSumExpr_sum_map]
    refine (LRealizes.eq_trans s1 (LRealizes.eq_trans s2 s3)).mono_cost ?_
    cert_bd⟩

/-- The library statement, recovered (the derivations of the parent identities given by
choice). -/
example : type_of% @LiftCert.assembly.{u, v} := by
  obtain ⟨C, K, h⟩ := LRealizes.assembly.{u, v}
  refine ⟨C, K, fun {X} _ _ {P Q} _ _ _ _ H c e S p g W hW hc hS hP hp hg hdp hdg hpar => ?_⟩
  choose πp hπp using fun lam => (hpar lam).exists_lrealizes
  exact (h H c e S p g πp W hW hc hS hP hp hg hdp hdg hπp).derives

/-! ## The lifting step -/

namespace P

/-- The generator of `lift_cert`. -/
@[blueprint "uni:lift-lift-gen"
  (statement := /-- The generator of \texttt{lem:lift}: the sum over the parents (along the
    split $\boldsymbol\lambda\mapsto(\boldsymbol\lambda_L,\boldsymbol\lambda_R)$) of the
    generators of the parent identities, each through the layout view of the physical layout
    of the direction of the parent. -/)]
noncomputable def lift.gen {U : Type u₁} {V : Type u₂} {E : Type u₃} [Fintype U] [FinEnum U]
    [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E] (N : Network U V E)
    {d L : ℕ} (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E)))
    [FinEnum (Tuple (A.globalIndex w) (S :: Bs).length)]
    [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) (S :: Bs).length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)]
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (Tuple.left lam p).1)]
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (Tuple.right lam p).1)]
    (dir' : Tuple (A.globalIndex w) Bs.length → Fin d)
    [∀ mu, FinEnum (A.tupleRecords (dir' mu) fun p => (mu p).1)]
    (θ : E ⊕ E → ℕ) (ℓ : Fin d → LView) (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)) :
    List (FStep (E ⊕ E)) :=
  assembly.gen (Tuple.splitEquiv (A.globalIndex w) Bs.length) S
    (fun lam => (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1)).toExpr)
    (fun mu => (N.tupleRep A π (dir' mu) Bs (fun p => (mu p).1)).toExpr)
    fun lam => parent.gen (hL (dir lam)) (hL (dir' (Tuple.left lam)))
      (hL (dir' (Tuple.right lam)))
      (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1))
      (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.left lam p).1))
      (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.right lam p).1))
      (N.tupleRep A π (dir' (Tuple.left lam)) Bs (fun p => (Tuple.left lam p).1))
      (N.tupleRep A π (dir' (Tuple.right lam)) Bs (fun p => (Tuple.right lam p).1)) S

end P

/-- **`lem:lift`, with the list named.** -/
@[blueprint "uni:lift-lift"
  (statement := /-- \textbf{\texttt{lem:lift}, with the list named.} With the constant of the
    library: for every family of layout views $\ell(s)$ of the physical layouts of the
    directions along one numbering $\theta$ of the endpoint bits, the generator realizes
    $\Rightarrow\mathrm{Flat}_{[D_1,\dots,D_{k+1}]}=\mathrm{SqSum}_{D_1}(
    \mathrm{Flat}_{[D_2,\dots,D_{k+1}]})$. -/)]
theorem LRealizes.lift_cert : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃) [Fintype U]
    [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E]
    (N : Network U V E) (d L : ℕ) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E)))
      [FinEnum (Tuple (A.globalIndex w) (S :: Bs).length)]
    [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) (S :: Bs).length → Fin d)
      [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)]
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (Tuple.left lam p).1)]
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (Tuple.right lam p).1)]
    (dir' : Tuple (A.globalIndex w) Bs.length → Fin d)
      [∀ mu, FinEnum (A.tupleRecords (dir' mu) fun p => (mu p).1)] (Smax : ℕ)
    (θ : E ⊕ E → ℕ) (ℓ : Fin d → LView) (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)),
    IsAdaptedFamily π →
    (∀ lam, (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1)).size ≤ Smax) →
    (∀ lam, (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.left lam p).1)).size ≤ Smax) →
    (∀ lam, (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.right lam p).1)).size ≤ Smax) →
    (∀ mu, (N.tupleRep A π (dir' mu) Bs (fun p => (mu p).1)).size ≤ Smax) →
    LRealizes (P.lift.gen N A π w S Bs dir dir' θ ℓ hL) (∅ : Set (Judgement (E ⊕ E))) certDepth
      (K * (2 ^ S.card * (Fintype.card (Tuple (A.globalIndex w) (S :: Bs).length) + 1)
        * (Smax + 2)) ^ K)
      ([] ⟹ᶜ [.eq (N.flatExpr A π w (S :: Bs) dir)
        (sqSumExpr S (N.flatExpr A π w Bs dir'))]) := by
  obtain ⟨C₁, K₁, hpar⟩ := LRealizes.parent_cert.{u₃, 0}
  obtain ⟨C₂, K₂, hasm⟩ := LRealizes.assembly.{u₃, 0}
  /-- Step 0 (the constant), as in the library. -/
  obtain ⟨C, K, hCK⟩ : ∃ C K : ℕ, ∀ W : ℕ, 1 ≤ W →
      C₂ * (4 * W + 1 + C₁ * W ^ K₁) ^ K₂ ≤ C * W ^ K := ⟨_, _, fun W hW => by cert_bd⟩
  refine ⟨max C K, fun U V E _ _ _ _ _ _ _ N d L A π w S Bs _ _ dir _ _ _ dir' _ Smax θ ℓ hL hπ
    hP hL' hR hC => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card (Tuple (A.globalIndex w) (S :: Bs).length) :=
    ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = 2 ^ S.card * (n + 1) * (Smax + 2) := ⟨_, rfl⟩
  rw [← hn, ← hWdef]
  have h2 : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  have hWe : W = 2 ^ S.card * ((n + 1) * (Smax + 2)) := by rw [hWdef, Nat.mul_assoc]
  have hSW : 2 ^ S.card ≤ W := by
    rw [hWe]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hnm : (n + 1) * (Smax + 2) ≤ W := by
    rw [hWe]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hnW : n ≤ W :=
    le_trans (le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ (by omega))) hnm
  have hmW : Smax ≤ W :=
    le_trans (le_trans (by omega) (Nat.le_mul_of_pos_left (Smax + 2) (Nat.succ_pos n))) hnm
  have hW : 1 ≤ W := le_trans h2 hSW
  /-- Step 1 (the parent identities), as in the library, each through the layout view of
  the direction of the parent. -/
  have hstep : ∀ lam : Tuple (A.globalIndex w) (S :: Bs).length,
      LRealizes (P.parent.gen (hL (dir lam)) (hL (dir' (Tuple.left lam)))
        (hL (dir' (Tuple.right lam)))
        (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1))
        (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.left lam p).1))
        (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.right lam p).1))
        (N.tupleRep A π (dir' (Tuple.left lam)) Bs (fun p => (Tuple.left lam p).1))
        (N.tupleRep A π (dir' (Tuple.right lam)) Bs (fun p => (Tuple.right lam p).1)) S)
        (∅ : Set (Judgement (E ⊕ E))) certDepth (4 * W + 1 + C₁ * W ^ K₁)
        ([] ⟹ᶜ [.eq (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1)).toExpr
          (.sum ((enum (S → Bool)).map fun a => .mul
            ((N.tupleRep A π (dir' (Tuple.left lam)) Bs
              (fun p => (Tuple.left lam p).1)).toExpr.restrict (Layout.fix S a))
            ((N.tupleRep A π (dir' (Tuple.right lam)) Bs
              (fun p => (Tuple.right lam p).1)).toExpr.restrict (Layout.fix S a))))]) :=
    fun lam => (hpar (E ⊕ E) L L L (A.physLayout (dir lam))
      (A.physLayout (dir' (Tuple.left lam))) (A.physLayout (dir' (Tuple.right lam))) θ
      (ℓ (dir lam)) (hL (dir lam)) θ (ℓ (dir' (Tuple.left lam))) (hL (dir' (Tuple.left lam)))
      θ (ℓ (dir' (Tuple.right lam))) (hL (dir' (Tuple.right lam))) _ _ _ _ _
      (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1))
      (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.left lam p).1))
      (N.tupleRep A π (dir lam) Bs (fun p => (Tuple.right lam p).1))
      (N.tupleRep A π (dir' (Tuple.left lam)) Bs (fun p => (Tuple.left lam p).1))
      (N.tupleRep A π (dir' (Tuple.right lam)) Bs (fun p => (Tuple.right lam p).1))
      S W hW hSW ((hP lam).trans hmW) ((hL' lam).trans hmW) ((hR lam).trans hmW)
      ((hC (Tuple.left lam)).trans hmW) ((hC (Tuple.right lam)).trans hmW)
      (fun x => N.eval_parent_rep A π hπ (dir lam) S Bs (fun p => (lam p).1) x)
      (fun x => by rw [N.eval_tupleRep A π hπ, N.eval_tupleRep A π hπ])
      (fun x => by rw [N.eval_tupleRep A π hπ, N.eval_tupleRep A π hπ])).mono_cost
        (Nat.le_add_left _ _)
  /-- Step 2 (the sum over the parents), as in the library. -/
  have key := hasm (∅ : Set (Judgement (E ⊕ E))) certDepth
    (Tuple.splitEquiv (A.globalIndex w) Bs.length) S
    (fun lam : Tuple (A.globalIndex w) (S :: Bs).length =>
      (N.tupleRep A π (dir lam) (S :: Bs) (fun p => (lam p).1)).toExpr)
    (fun mu : Tuple (A.globalIndex w) Bs.length =>
      (N.tupleRep A π (dir' mu) Bs (fun p => (mu p).1)).toExpr) _
    (4 * W + 1 + C₁ * W ^ K₁) (by omega) (by decide) (by omega)
    ((le_of_eq hn.symm).trans (by omega))
    (fun lam => (BlockProduct.size_toExpr_le _).trans (by have := hP lam; omega))
    (fun mu => (BlockProduct.size_toExpr_le _).trans (by have := hC mu; omega))
    (fun lam => BlockProduct.opDepth_toExpr_le _) (fun mu => BlockProduct.opDepth_toExpr_le _)
    hstep
  /-- Step 3 (cost), as in the library. -/
  exact key.mono_cost ((hCK W hW).trans (Bd.final C K hW))

/-- **`lem:lift`, recovered** at the canonical layout views. -/
example : type_of% @lift_cert.{u₁, u₂, u₃} := by
  obtain ⟨K, h⟩ := LRealizes.lift_cert.{u₁, u₂, u₃}
  refine ⟨K, fun U V E _ _ _ _ _ _ _ N d L A π w S Bs _ _ dir _ _ _ dir' _ Smax hπ hP hL hR
    hC => ?_⟩
  exact (h U V E N d L A π w S Bs dir dir' Smax canonTheta (fun s => canonView (A.physLayout s))
    (fun s => layoutIs_canon _) hπ hP hL hR hC).derives

end LiftU

end Certified

end TC0SubExp
