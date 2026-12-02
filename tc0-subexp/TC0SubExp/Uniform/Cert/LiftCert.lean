import TC0SubExp.Uniform.Cert.Lift
import TC0SubExp.Uniform.Cert.RepAlgebraBCert2
import TC0SubExp.Uniform.Cert.NetworkCert
import TC0SubExp.Uniform.Cert.TwoLayoutCert

/-!
# Certificates of the generators of the lifting step (stage U5, part H)

The generators of `Uniform/Cert/Lift.lean` erased along the numbering `θ` of a layout view, as
polynomial-time functions of first-order data. Representations over any variable type `X x`
(the endpoint bits of a network) enter through `TermIsAt` views along a layout view
`LayoutIs (blk x) (θ x) (ℓ x)` (for the tuple representations: `termIsAt_tupleRep`), as the list
of the views of the terms in the enumeration of the index type; partial assignments through a
view `r` with `ρ x y = (r x).get (θ x y)`; sets of variables through their image `s` under `θ`.

* The rules of the representation algebra are called at the prepared representations
  (`prepAt`, over `Fin n` in the layout of the view, terms renumbered), so that their existing
  certificates over numbered variables apply (`P.toExprRestrict.gen_polyTime`,
  `P.toExprSumRestrictMul.gen_polyTime`); the erasure along `θ` of the list renamed back along
  `θ'⁻¹` is the erasure along `Fin.val` of the list (`map_back_erase`).
* The certificates that contain the two-layout generator are stated relative to the
  certificate of the family of its calls (a hypothesis `htwo`), to be discharged by the end
  certificate of `thm:two` through a layout view.
-/

namespace TC0SubExp

namespace Certified

namespace LiftU

open Cert CertFO Uniform.Side

/-! ## Erasure of a list renamed back along a layout view -/

section Back

variable {X : Type} [FinEnum X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView}

@[blueprint "uni:liftc-map-back-erase"
  (statement := /-- A list over $\{0,\dots,n-1\}$ renamed back along $\theta'^{-1}$ and erased
    along $\theta$ is the list erased along $\mathrm{val}$. -/)]
theorem map_back_erase (hL : LayoutIs blk θ ℓ) (π : List (FStep (Fin ℓ.2.length))) :
    (π.map (FStep.map (layoutFinInv hL))).map (FStep.map θ) = π.map (FStep.map Fin.val) := by
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  rw [Function.comp_apply, Certified.FStep.map_map]
  congr 1
  funext y
  exact congrArg Fin.val (layoutFin_layoutFinInv hL y)

@[blueprint "uni:liftc-theta-inv"
  (statement := /-- $\theta(\theta'^{-1}(y))=y$. -/)]
theorem theta_layoutFinInv (hL : LayoutIs blk θ ℓ) (y : Fin ℓ.2.length) :
    θ (layoutFinInv hL y) = y.1 :=
  congrArg Fin.val (layoutFin_layoutFinInv hL y)

@[blueprint "uni:liftc-term-is-prep"
  (statement := /-- \textbf{Views of the terms of the prepared representation.} If the terms of
    $F$ have the views $v(i)$ through the layout view, the term $k$ of the prepared
    representation has the view at position $k$ of the list $(v(i))_i$ in the enumeration. -/)]
theorem termIs_prepAt (hL : LayoutIs blk θ ℓ) {ι : Type} [FinEnum ι] {F : BlockProduct blk ι}
    {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIsAt blk ℓ F i (v i))
    (k : Fin (enum ι).length) :
    TermIs ℓ hL.ok (prepAt hL F) k (((enum ι).map v).getD k (0, [])) := by
  have hk : ((enum ι).map v).getD k (0, []) = v (enum ι)[k] := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]; rfl
  rw [hk]
  exact (hv _).reindexAt hL

end Back

/-! ## The restriction rule through a layout view -/

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:liftc-restrict-at-gen-poly-time"
  (statement := /-- \textbf{The restriction rule through a layout view, certified.} The
    generator of $[\![F]\!]^\rho=[\![F^\rho]\!]$ through the layout view, erased along $\theta$,
    is polynomial-time in the layout view, the list of the views of the terms (through the
    layout view, in the enumeration) and the view $r$ of the partial assignment. -/)]
theorem P.restrictAt.gen_polyTime {X : α → Type} [∀ x, FinEnum (X x)] [∀ x, DecidableEq (X x)]
    {L : α → ℕ} {blk : (x : α) → X x → Fin (L x)} {θ : (x : α) → X x → ℕ} {ℓ : α → LView}
    (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x)) {ι : α → Type} [∀ x, Fintype (ι x)]
    [∀ x, FinEnum (ι x)] {F : (x : α) → BlockProduct (blk x) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {ρ : (x : α) → X x → Option Bool} {r : α → PView} (hr : ∀ x y, ρ x y = (r x).get (θ x y))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hrp : PolyTime r) :
    PolyTime fun x => (P.restrictAt.gen (hL x) (F x) (ρ x)).map (FStep.map (θ x)) := by
  have hm : PolyTime fun x => (enum (ι x)).length :=
    (show PolyTime fun x => (vs x).length by fun_prop).congr fun x => by
      rw [← hvs, List.length_map]
  have h := BlockProduct.P.toExprRestrict.gen_polyTime (fun x => (hL x).ok)
    (m := fun x => (enum (ι x)).length) (Γ := fun _ => []) (F := fun x => prepAt (hL x) (F x))
    (v := fun x k => (vs x).getD k (0, []))
    (fun x k => by rw [← hvs]; exact termIs_prepAt (hL x) (hv x) k)
    (ρ := fun x => ρ x ∘ layoutFinInv (hL x)) (r := r)
    (fun x y => by rw [Function.comp_apply, hr, theta_layoutFinInv (hL x)]) (ΓN := fun _ => [])
    (fun _ => rfl) hℓp hm (by fun_prop) hrp (by fun_prop)
  exact h.congr fun x => (map_back_erase (hL x) _).symm

end Certs

/-! ## The two-layout generator through a layout view -/

section TwoAt

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:liftc-two-at-eq"
  (statement := /-- The generator $\mathrm{twoAt}$ is the generator of
    \texttt{two\_layout\_cert\_at} (the second representation moved by \texttt{secondRep}, the
    computed families \texttt{prefixBasisOf}, \texttt{bdOf}), renamed back. -/)]
theorem P.twoAt.gen_eq {X : Type} [Fintype X] [FinEnum X] [DecidableEq X] {L L₂ : ℕ}
    {blk : X → Fin L} {blk₂ : X → Fin L₂} {θ : X → ℕ} {ℓ : LView} (hL : LayoutIs blk θ ℓ)
    {ι κ : Type} [Fintype ι] [FinEnum ι] [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ]
    (F : BlockProduct blk ι) (G : BlockProduct blk₂ κ) :
    P.twoAt.gen hL F G = (Certified.P.twoLayoutCert.gen (reindexAt hL.ok hL F)
      (BlockProduct.secondRep hL G) (prefixBasisOf (reindexAt hL.ok hL F))
      (prefixBasisOf (BlockProduct.secondRep hL G))
      (BlockProduct.bdOf (reindexAt hL.ok hL F) (BlockProduct.secondRep hL G))).map
        (FStep.map (layoutFinInv hL)) := rfl

@[blueprint "uni:liftc-two-at-gen-poly-time"
  (statement := /-- \textbf{The two-layout generator through a layout view, certified}: erased
    along $\theta$ it is polynomial-time in the two layout views (along the same numbering) and
    the lists of the views of the terms of $F$ and $G$ (the end certificate
    \texttt{two\_layout\_cert\_at}). -/)]
theorem P.twoAt.gen_polyTime {X : α → Type} [∀ x, Fintype (X x)] [∀ x, FinEnum (X x)]
    [∀ x, DecidableEq (X x)] {L L₂ : α → ℕ} {blk : (x : α) → X x → Fin (L x)}
    {blk₂ : (x : α) → X x → Fin (L₂ x)} {θ : (x : α) → X x → ℕ} {ℓ ℓG : α → LView}
    (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x)) (hL₂ : ∀ x, LayoutIs (blk₂ x) (θ x) (ℓG x))
    {ι κ : α → Type} [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)] [∀ x, DecidableEq (κ x)]
    {F : (x : α) → BlockProduct (blk x) (ι x)} {G : (x : α) → BlockProduct (blk₂ x) (κ x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {w : (x : α) → κ x → ℤ × List (List ℤ)}
    (hw : ∀ x k, TermIsAt (blk₂ x) (ℓG x) (G x) k (w x k))
    {ws : α → TView} (hws : ∀ x, (enum (κ x)).map (w x) = ws x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hwsp : PolyTime ws) :
    PolyTime fun x => (P.twoAt.gen (hL x) (F x) (G x)).map (FStep.map (θ x)) :=
  (BlockProduct.P.twoLayoutCert.gen_polyTime_at_back hL hL₂ hv hvs hw hws hℓp hvsp hℓGp
    hwsp).congr fun x => by rw [P.twoAt.gen_eq]

end TwoAt

/-! ## Restricted representations through a layout view -/

section RestrictAt

variable {X : Type} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ}
  {ℓ : LView}

omit [DecidableEq X] in
@[blueprint "uni:liftc-reindex-at-restrict"
  (statement := /-- Moving a restricted representation along a layout view is restricting the
    moved representation by $\rho\circ\theta'^{-1}$. -/)]
theorem reindexAt_restrict (hL : LayoutIs blk θ ℓ) {ι : Type} (F : BlockProduct blk ι)
    (ρ : X → Option Bool) :
    reindexAt hL.ok hL (F.restrict ρ) = (reindexAt hL.ok hL F).restrict (ρ ∘ layoutFinInv hL) := by
  simp only [reindexAt, BlockProduct.restrict, Function.comp_apply, layoutFinInv_layoutFin]

omit [DecidableEq X] in
@[blueprint "uni:liftc-term-is-at-restrict"
  (statement := /-- \textbf{Views of a restricted representation through a layout view.} If
    the term $i$ of $F$ has the view $a$ and $\rho(y)=r(\theta(y))$, the term $i$ of
    $F^\rho$ has the view $\mathrm{restrictTerm}(\ell,r,a)$. -/)]
theorem termIsAt_restrict (hL : LayoutIs blk θ ℓ) {ι : Type} {F : BlockProduct blk ι} {i : ι}
    {a : ℤ × List (List ℤ)} (h : TermIsAt blk ℓ F i a) {ρ : X → Option Bool} {r : PView}
    (hr : ∀ y, ρ y = r.get (θ y)) :
    TermIsAt blk ℓ (F.restrict ρ) i (TView.restrictTerm ℓ r a) := by
  rw [← termIs_reindexAt_iff hL.ok hL, reindexAt_restrict]
  exact termIs_restrict ((termIs_reindexAt_iff hL.ok hL F i a).2 h)
    fun y => by rw [Function.comp_apply, hr, theta_layoutFinInv hL]

@[blueprint "uni:liftc-img-to-expr-restrict"
  (statement := /-- The image of $[\![F]\!]^\rho$ erased along $\theta$:
    $\mathrm{restrictN}_3(r,\mathrm{toF}(\ell,t))$. -/)]
theorem img_toExpr_restrict_at (hL : LayoutIs blk θ ℓ) {ι : Type} [Fintype ι] [FinEnum ι]
    {F : BlockProduct blk ι} {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIsAt blk ℓ F i (v i))
    {ρ : X → Option Bool} {r : PView} (hr : ∀ y, ρ y = r.get (θ y)) :
    (ofExpr (F.toExpr.restrict ρ)).map θ = restrictN 3 r (toF ℓ ((enum ι).map v)) := by
  rw [← img_toExpr_termIsAt hL hv, restrictN_ofExpr hr _ 3 F.opDepth_toExpr_le]

@[blueprint "uni:liftc-img-restrict-to-expr"
  (statement := /-- The image of $[\![F^\rho]\!]$ erased along $\theta$:
    $\mathrm{toF}(\ell,(\mathrm{restrictTerm}(\ell,r,v_i))_i)$. -/)]
theorem img_restrict_toExpr_at (hL : LayoutIs blk θ ℓ) {ι : Type} [Fintype ι] [FinEnum ι]
    {F : BlockProduct blk ι} {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIsAt blk ℓ F i (v i))
    {ρ : X → Option Bool} {r : PView} (hr : ∀ y, ρ y = r.get (θ y)) :
    (ofExpr (F.restrict ρ).toExpr).map θ =
      toF ℓ (((enum ι).map v).map (TView.restrictTerm ℓ r)) := by
  rw [img_toExpr_termIsAt hL fun i => termIsAt_restrict hL (hv i) hr, List.map_map]
  rfl

end RestrictAt

/-! ## Images for the parent identity -/

section ParentImages

variable {X : Type} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ}
  {ℓ : LView}

@[blueprint "uni:liftc-img-to-expr-prep"
  (statement := /-- The expression of the prepared representation erased along
    $\mathrm{val}$ is $[\![F]\!]$ erased along $\theta$. -/)]
theorem img_toExpr_prepAt (hL : LayoutIs blk θ ℓ) {ι : Type} [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) :
    (ofExpr (prepAt hL F).toExpr).map Fin.val = (ofExpr F.toExpr).map θ := by
  rw [← ofExpr_rename, ← ofExpr_rename, toExpr_prepAt, rename_rename_vat]
  rfl

omit [DecidableEq X] in
@[blueprint "uni:liftc-fix-move-set-get"
  (statement := /-- The assignment number $m$ of the moved set, read through $\theta'$, is the
    partial assignment $\mathrm{fixPV}(n,s,m)$ read at $\theta$. -/)]
theorem fix_moveSet_get (hL : LayoutIs blk θ ℓ) (S : Finset X) {s : List ℕ}
    (hs : finsetView ℓ.2.length (moveSet hL S) = s) (m : ℕ) (y : X) :
    (Layout.fix (moveSet hL S) (funAt _ m) ∘ layoutFin hL) y =
      (fixPV ℓ.2.length s m).get (θ y) := by
  rw [Function.comp_apply, fix_enum_get _ hs]
  rfl

end ParentImages

@[blueprint "uni:liftc-views-sum-restrict-mul"
  (statement := /-- The views of the terms of $\sum_{a}(F_1F_2)^{S\mapsto a}$ for
    representations with terms $\{0,\dots,m_i-1\}$ of views $t_1$, $t_2$, in the order of the
    enumeration: the concatenation over $m<N$ of the restricted products. -/)]
theorem map_enum_sumRestrict_mul_views {n : ℕ} (ℓ : LView) (S : Finset (Fin n)) {s : List ℕ}
    (hs : finsetView n S = s) {N : ℕ} (hN : N = 2 ^ s.length) (t₁ t₂ : TView) {m₁ m₂ : ℕ}
    (h₁ : t₁.length = m₁) (h₂ : t₂.length = m₂) :
    (enum (Σ _ : S → Bool, Fin m₁ × Fin m₂)).map (fun p =>
      TView.restrictTerm ℓ (pvOf S p.1)
        (TView.mulTerm (t₁.getD p.2.1 (0, [])) (t₂.getD p.2.2 (0, [])))) =
      (List.range N).flatMap fun m => t₁.flatMap fun a => t₂.map fun b =>
        TView.restrictTerm ℓ (fixPV n s m) (TView.mulTerm a b) := by
  subst h₁ h₂
  rw [enum_sigma, enum_pi_bool, length_enum_finset S hs, ← hN, List.flatMap_map,
    List.map_flatMap]
  refine List.flatMap_congr fun m _ => ?_
  simp only [List.map_map, Function.comp_def, pvOf_funAt S hs, enum_prod, enum_fin,
    SProd.sprod, List.product, List.map_flatMap]
  conv_rhs => rw [← map_finRange_getElem_lift t₁, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  conv_rhs => rw [← map_finRange_getElem_lift t₂, List.map_map]
  refine List.map_congr_left fun j' _ => ?_
  simp

/-! ## The child transport -/

section TransportCert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

set_option maxHeartbeats 1000000 in
-- the unfolded chain of two transitivities
@[blueprint "uni:liftc-restrict-transport-gen-poly-time"
  (statement := /-- \textbf{The child transport, certified.} For representations $F(x)$,
    $G(x)$ over any variable type in two layouts with layout views along the same numbering
    $\theta(x)$, with terms of views $v$, $w$ (lists $t$, $t_G$) and a partial assignment with
    view $r(x)$: the erased generator of \texttt{restrict\_transport} is polynomial-time in
    $(\ell,t,\ell_G,t_G,r)$. -/)]
theorem P.restrictTransport.gen_polyTime {X : α → Type} [∀ x, Fintype (X x)]
    [∀ x, FinEnum (X x)] [∀ x, DecidableEq (X x)] {L L₂ : α → ℕ}
    {blk : (x : α) → X x → Fin (L x)} {blk₂ : (x : α) → X x → Fin (L₂ x)}
    {θ : (x : α) → X x → ℕ} {ℓ ℓG : α → LView}
    (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x)) (hL₂ : ∀ x, LayoutIs (blk₂ x) (θ x) (ℓG x))
    {ι κ : α → Type} [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)] [∀ x, DecidableEq (κ x)]
    {F : (x : α) → BlockProduct (blk x) (ι x)} {G : (x : α) → BlockProduct (blk₂ x) (κ x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {w : (x : α) → κ x → ℤ × List (List ℤ)}
    (hw : ∀ x k, TermIsAt (blk₂ x) (ℓG x) (G x) k (w x k))
    {ws : α → TView} (hws : ∀ x, (enum (κ x)).map (w x) = ws x)
    {ρ : (x : α) → X x → Option Bool} {r : α → PView} (hr : ∀ x y, ρ x y = (r x).get (θ x y))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hwsp : PolyTime ws)
    (hrp : PolyTime r) :
    PolyTime fun x => (P.restrictTransport.gen (hL x) (hL₂ x) (F x) (G x) (ρ x)).map
      (FStep.map (θ x)) := by
  have c1 := P.restrictAt.gen_polyTime hL hv hvs hr hℓp hvsp hrp
  have c2 := P.restrictAt.gen_polyTime hL₂ hw hws hr hℓGp hwsp hrp
  have c3 := P.twoAt.gen_polyTime hL hL₂ (F := fun x => (F x).restrict (ρ x))
    (G := fun x => (G x).restrict (ρ x))
    (vs := fun x => (vs x).map (TView.restrictTerm (ℓ x) (r x)))
    (ws := fun x => (ws x).map (TView.restrictTerm (ℓG x) (r x)))
    (fun x i => termIsAt_restrict (hL x) (hv x i) (hr x))
    (fun x => by rw [← hvs x, List.map_map]; rfl)
    (fun x k => termIsAt_restrict (hL₂ x) (hw x k) (hr x))
    (fun x => by rw [← hws x, List.map_map]; rfl) hℓp (by fun_prop) hℓGp (by fun_prop)
  obtain ⟨B1, hB1, eB1⟩ := BlockProduct.polyTime_abstract c1
  obtain ⟨B2, hB2, eB2⟩ := BlockProduct.polyTime_abstract c2
  obtain ⟨B3, hB3, eB3⟩ := BlockProduct.polyTime_abstract c3
  clear c1 c2 c3
  erase_simp [P.restrictTransport.gen, eB1, eB2, eB3,
    fun x => img_toExpr_restrict_at (hL x) (hv x) (hr x),
    fun x => img_restrict_toExpr_at (hL x) (hv x) (hr x),
    fun x => img_toExpr_restrict_at (hL₂ x) (hw x) (hr x),
    fun x => img_restrict_toExpr_at (hL₂ x) (hw x) (hr x), hvs, hws]
  fun_prop

end TransportCert

/-! ## The parent identity -/

section ParentCert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

set_option maxHeartbeats 4000000 in
-- the unfolded parent identity with five families of boxes
@[blueprint "uni:liftc-parent-gen-poly-time"
  (statement := /-- \textbf{The parent identity, certified.} For representations $F$, $F_1$,
    $F_2$ in one layout and $G_1$, $G_2$ in two other layouts of any variable type, all with
    layout views along the same numbering $\theta$, with terms of views (lists $t$, $t_1$,
    $t_2$, $u_1$, $u_2$ in the enumerations), and a set $S$ of variables given by the view $s$
    of the moved set and $N=2^{|s|}$ in unary: the erased generator of \texttt{parent\_cert} is
    polynomial-time in the layout views, the lists of views, $s$ and $N$. -/)]
theorem P.parent.gen_polyTime {X : α → Type} [∀ x, Fintype (X x)]
    [∀ x, FinEnum (X x)] [∀ x, DecidableEq (X x)] {L L₁ L₂ : α → ℕ}
    {blk : (x : α) → X x → Fin (L x)} {blk₁ : (x : α) → X x → Fin (L₁ x)}
    {blk₂ : (x : α) → X x → Fin (L₂ x)} {θ : (x : α) → X x → ℕ} {ℓ ℓ₁ ℓ₂ : α → LView}
    (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x)) (hL₁ : ∀ x, LayoutIs (blk₁ x) (θ x) (ℓ₁ x))
    (hL₂ : ∀ x, LayoutIs (blk₂ x) (θ x) (ℓ₂ x))
    {ι κ₁ κ₂ η₁ η₂ : α → Type} [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)]
    [∀ x, DecidableEq (ι x)] [∀ x, Fintype (κ₁ x)] [∀ x, FinEnum (κ₁ x)]
    [∀ x, DecidableEq (κ₁ x)] [∀ x, Fintype (κ₂ x)] [∀ x, FinEnum (κ₂ x)]
    [∀ x, DecidableEq (κ₂ x)] [∀ x, Fintype (η₁ x)] [∀ x, FinEnum (η₁ x)]
    [∀ x, DecidableEq (η₁ x)] [∀ x, Fintype (η₂ x)] [∀ x, FinEnum (η₂ x)]
    [∀ x, DecidableEq (η₂ x)]
    {F : (x : α) → BlockProduct (blk x) (ι x)} {F₁ : (x : α) → BlockProduct (blk x) (κ₁ x)}
    {F₂ : (x : α) → BlockProduct (blk x) (κ₂ x)} {G₁ : (x : α) → BlockProduct (blk₁ x) (η₁ x)}
    {G₂ : (x : α) → BlockProduct (blk₂ x) (η₂ x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {v₁ : (x : α) → κ₁ x → ℤ × List (List ℤ)}
    (hv₁ : ∀ x i, TermIsAt (blk x) (ℓ x) (F₁ x) i (v₁ x i))
    {vs₁ : α → TView} (hvs₁ : ∀ x, (enum (κ₁ x)).map (v₁ x) = vs₁ x)
    {v₂ : (x : α) → κ₂ x → ℤ × List (List ℤ)}
    (hv₂ : ∀ x i, TermIsAt (blk x) (ℓ x) (F₂ x) i (v₂ x i))
    {vs₂ : α → TView} (hvs₂ : ∀ x, (enum (κ₂ x)).map (v₂ x) = vs₂ x)
    {w₁ : (x : α) → η₁ x → ℤ × List (List ℤ)}
    (hw₁ : ∀ x i, TermIsAt (blk₁ x) (ℓ₁ x) (G₁ x) i (w₁ x i))
    {ws₁ : α → TView} (hws₁ : ∀ x, (enum (η₁ x)).map (w₁ x) = ws₁ x)
    {w₂ : (x : α) → η₂ x → ℤ × List (List ℤ)}
    (hw₂ : ∀ x i, TermIsAt (blk₂ x) (ℓ₂ x) (G₂ x) i (w₂ x i))
    {ws₂ : α → TView} (hws₂ : ∀ x, (enum (η₂ x)).map (w₂ x) = ws₂ x)
    {S : (x : α) → Finset (X x)} {s : α → List ℕ}
    (hs : ∀ x, finsetView (ℓ x).2.length (moveSet (hL x) (S x)) = s x) {N : α → ℕ}
    (hN : ∀ x, N x = 2 ^ (s x).length)
    (hℓp : PolyTime ℓ) (hℓ₁p : PolyTime ℓ₁) (hℓ₂p : PolyTime ℓ₂) (hvsp : PolyTime vs)
    (hvs₁p : PolyTime vs₁) (hvs₂p : PolyTime vs₂) (hws₁p : PolyTime ws₁)
    (hws₂p : PolyTime ws₂) (hsp : PolyTime s) (hNp : PolyTime N) :
    PolyTime fun x => (P.parent.gen (hL x) (hL₁ x) (hL₂ x) (F x) (F₁ x) (F₂ x) (G₁ x) (G₂ x)
      (S x)).map (FStep.map (θ x)) := by
  -- the child transports, as a family over the assignments of the moved set
  have hr : ∀ (q : α × ℕ) (y : X q.1),
      (Layout.fix (moveSet (hL q.1) (S q.1)) (funAt _ q.2) ∘ layoutFin (hL q.1)) y =
        (fixPV (ℓ q.1).2.length (s q.1) q.2).get (θ q.1 y) :=
    fun q y => fix_moveSet_get (hL q.1) (S q.1) (hs q.1) q.2 y
  have hℓ₁' := polyTime_fst (β := ℕ) hℓp
  have hs₁' := polyTime_fst (β := ℕ) hsp
  have cT₁ := P.restrictTransport.gen_polyTime (α := α × ℕ) (X := fun q => X q.1)
    (fun q => hL q.1) (fun q => hL₁ q.1) (F := fun q => F₁ q.1) (G := fun q => G₁ q.1)
    (fun q i => hv₁ q.1 i) (fun q => hvs₁ q.1) (fun q i => hw₁ q.1 i) (fun q => hws₁ q.1) hr
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have cT₂ := P.restrictTransport.gen_polyTime (α := α × ℕ) (X := fun q => X q.1)
    (fun q => hL q.1) (fun q => hL₂ q.1) (F := fun q => F₂ q.1) (G := fun q => G₂ q.1)
    (fun q i => hv₂ q.1 i) (fun q => hvs₂ q.1) (fun q i => hw₂ q.1 i) (fun q => hws₂ q.1) hr
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  -- the part over the numbered variables
  have hm₁ : ∀ x, (vs₁ x).length = (enum (κ₁ x)).length := fun x => by rw [← hvs₁, List.length_map]
  have hm₂ : ∀ x, (vs₂ x).length = (enum (κ₂ x)).length := fun x => by rw [← hvs₂, List.length_map]
  have hP₁ : ∀ x (k : Fin (enum (κ₁ x)).length), TermIs (ℓ x) (hL x).ok (prepAt (hL x) (F₁ x)) k
      ((vs₁ x).getD k (0, [])) := fun x k => by rw [← hvs₁]; exact termIs_prepAt (hL x) (hv₁ x) k
  have hP₂ : ∀ x (k : Fin (enum (κ₂ x)).length), TermIs (ℓ x) (hL x).ok (prepAt (hL x) (F₂ x)) k
      ((vs₂ x).getD k (0, [])) := fun x k => by rw [← hvs₂]; exact termIs_prepAt (hL x) (hv₂ x) k
  have cF := P.twoAt.gen_polyTime (X := fun x => Fin (ℓ x).2.length) (θ := fun _ => Fin.val)
    (fun x => layoutIs_blk (ℓ x) (hL x).ok) (fun x => layoutIs_blk (ℓ x) (hL x).ok)
    (F := fun x => reindexAt (hL x).ok (hL x) (F x))
    (G := fun x => ((prepAt (hL x) (F₁ x)).mul (prepAt (hL x) (F₂ x))).sumRestrict
      (moveSet (hL x) (S x)))
    (fun x i => (hv x i).reindexAt (hL x)) hvs
    (w := fun x p => TView.restrictTerm (ℓ x) (pvOf _ p.1)
      (TView.mulTerm ((vs₁ x).getD p.2.1 (0, [])) ((vs₂ x).getD p.2.2 (0, []))))
    (fun x p => termIs_sumRestrict (termIs_mul (hP₁ x p.2.1) (hP₂ x p.2.2)) _ p.1
      fun y => fix_get_pvOf _ p.1 y)
    (fun x => map_enum_sumRestrict_mul_views (ℓ x) _ (hs x) (hN x) (vs₁ x) (vs₂ x) (hm₁ x)
      (hm₂ x)) hℓp hvsp hℓp (by fun_prop)
  have cM := BlockProduct.P.toExprSumRestrictMul.gen_polyTime (fun x => (hL x).ok)
    (m := fun x => (enum (κ₁ x)).length) (m' := fun x => (enum (κ₂ x)).length)
    (Γ := fun _ => []) (F := fun x => prepAt (hL x) (F₁ x)) (G := fun x => prepAt (hL x) (F₂ x))
    (v := fun x k => (vs₁ x).getD k (0, [])) (w := fun x k => (vs₂ x).getD k (0, []))
    hP₁ hP₂ (S := fun x => moveSet (hL x) (S x)) hs hN (ΓN := fun _ => []) (fun _ => rfl) hℓp
    ((show PolyTime fun x => (vs₁ x).length by fun_prop).congr hm₁)
    ((show PolyTime fun x => (vs₂ x).length by fun_prop).congr hm₂)
    (by fun_prop) (by fun_prop) hsp hNp (by fun_prop)
  obtain ⟨BF, hBF, eBF⟩ := BlockProduct.polyTime_abstract cF
  obtain ⟨BM, hBM, eBM⟩ := BlockProduct.polyTime_abstract cM
  clear cF cM
  have iA : ∀ x, (ofExpr (reindexAt (hL x).ok (hL x) (F x)).toExpr).map Fin.val =
      toF (ℓ x) (vs x) := fun x => by
    rw [img_toExpr_reindexAt, img_toExpr_termIsAt (hL x) (hv x), hvs]
  have iB : ∀ x, (ofExpr (((prepAt (hL x) (F₁ x)).mul (prepAt (hL x) (F₂ x))).sumRestrict
      (moveSet (hL x) (S x))).toExpr).map Fin.val = toF (ℓ x) ((List.range (N x)).flatMap
        fun m => (vs₁ x).flatMap fun a => (vs₂ x).map fun b =>
          TView.restrictTerm (ℓ x) (fixPV (ℓ x).2.length (s x) m) (TView.mulTerm a b)) :=
    fun x => by
      rw [img_toExpr_termIs (fun p => termIs_sumRestrict (termIs_mul (hP₁ x p.2.1)
        (hP₂ x p.2.2)) _ p.1 fun y => fix_get_pvOf _ p.1 y),
        map_enum_sumRestrict_mul_views (ℓ x) _ (hs x) (hN x) (vs₁ x) (vs₂ x) (hm₁ x) (hm₂ x)]
  have iD₁ : ∀ x m, (ofExpr ((prepAt (hL x) (F₁ x)).toExpr.restrict
      (Layout.fix (moveSet (hL x) (S x)) (funAt _ m)))).map Fin.val =
        restrictN 3 (fixPV (ℓ x).2.length (s x) m) (toF (ℓ x) (vs₁ x)) := fun x m => by
    rw [← restrictN_ofExpr (fun y => fix_enum_get _ (hs x) m y) _ 3
      (prepAt (hL x) (F₁ x)).opDepth_toExpr_le, img_toExpr_prepAt, img_toExpr_termIsAt (hL x)
      (hv₁ x), hvs₁]
  have iD₂ : ∀ x m, (ofExpr ((prepAt (hL x) (F₂ x)).toExpr.restrict
      (Layout.fix (moveSet (hL x) (S x)) (funAt _ m)))).map Fin.val =
        restrictN 3 (fixPV (ℓ x).2.length (s x) m) (toF (ℓ x) (vs₂ x)) := fun x m => by
    rw [← restrictN_ofExpr (fun y => fix_enum_get _ (hs x) m y) _ 3
      (prepAt (hL x) (F₂ x)).opDepth_toExpr_le, img_toExpr_prepAt, img_toExpr_termIsAt (hL x)
      (hv₂ x), hvs₂]
  have cPF : PolyTime fun x => (P.parentFin.gen (hL x) (F x) (F₁ x) (F₂ x) (S x)).map
      (FStep.map Fin.val) := by
    erase_simp [P.parentFin.gen, eBF, eBM, iA, iB, enum_pi_bool,
      fun x => length_enum_finset _ (hs x), fun x => (hN x).symm, iD₁, iD₂]
    fun_prop
  obtain ⟨BP, hBP, eBP⟩ := BlockProduct.polyTime_abstract cPF
  obtain ⟨B₁, hB₁, eB₁⟩ := BlockProduct.polyTime_abstract cT₁
  obtain ⟨B₂, hB₂, eB₂⟩ := BlockProduct.polyTime_abstract cT₂
  clear cPF cT₁ cT₂ eBF eBM
  have eBP' : ∀ x, ((P.parentFin.gen (hL x) (F x) (F₁ x) (F₂ x) (S x)).map
      (FStep.map (layoutFinInv (hL x)))).map (FStep.map (θ x)) = BP x := fun x => by
    rw [map_back_erase, eBP]
  have eBP'' : ∀ x, (P.parentFin.gen (hL x) (F x) (F₁ x) (F₂ x) (S x)).map
      (fun st => FStep.map (θ x) (FStep.map (layoutFinInv (hL x)) st)) = BP x := fun x => by
    rw [← eBP' x, List.map_map]
    rfl
  have eB₁' : ∀ x m, (P.restrictTransport.gen (hL x) (hL₁ x) (F₁ x) (G₁ x)
      fun y => Layout.fix (moveSet (hL x) (S x)) (funAt _ m) (layoutFin (hL x) y)).map
        (FStep.map (θ x)) = B₁ (x, m) := fun x m => eB₁ (x, m)
  have eB₂' : ∀ x m, (P.restrictTransport.gen (hL x) (hL₂ x) (F₂ x) (G₂ x)
      fun y => Layout.fix (moveSet (hL x) (S x)) (funAt _ m) (layoutFin (hL x) y)).map
        (FStep.map (θ x)) = B₂ (x, m) := fun x m => eB₂ (x, m)
  clear eB₁ eB₂ eBP
  have jF₁ : ∀ x m, (ofExpr ((F₁ x).toExpr.restrict fun y =>
      Layout.fix (moveSet (hL x) (S x)) (funAt _ m) (layoutFin (hL x) y))).map (θ x) =
        restrictN 3 (fixPV (ℓ x).2.length (s x) m) (toF (ℓ x) (vs₁ x)) := fun x m =>
    (img_toExpr_restrict_at (hL x) (hv₁ x) (hr (x, m))).trans (by rw [hvs₁])
  have jF₂ : ∀ x m, (ofExpr ((F₂ x).toExpr.restrict fun y =>
      Layout.fix (moveSet (hL x) (S x)) (funAt _ m) (layoutFin (hL x) y))).map (θ x) =
        restrictN 3 (fixPV (ℓ x).2.length (s x) m) (toF (ℓ x) (vs₂ x)) := fun x m =>
    (img_toExpr_restrict_at (hL x) (hv₂ x) (hr (x, m))).trans (by rw [hvs₂])
  have jG₁ : ∀ x m, (ofExpr ((G₁ x).toExpr.restrict fun y =>
      Layout.fix (moveSet (hL x) (S x)) (funAt _ m) (layoutFin (hL x) y))).map (θ x) =
        restrictN 3 (fixPV (ℓ x).2.length (s x) m) (toF (ℓ₁ x) (ws₁ x)) := fun x m =>
    (img_toExpr_restrict_at (hL₁ x) (hw₁ x) (hr (x, m))).trans (by rw [hws₁])
  have jG₂ : ∀ x m, (ofExpr ((G₂ x).toExpr.restrict fun y =>
      Layout.fix (moveSet (hL x) (S x)) (funAt _ m) (layoutFin (hL x) y))).map (θ x) =
        restrictN 3 (fixPV (ℓ x).2.length (s x) m) (toF (ℓ₂ x) (ws₂ x)) := fun x m =>
    (img_toExpr_restrict_at (hL₂ x) (hw₂ x) (hr (x, m))).trans (by rw [hws₂])
  erase_simp [P.parent.gen, eBP', eBP'', eB₁', eB₂', enum_pi_bool,
    fun x => length_enum_finset _ (hs x), fun x => (hN x).symm, jF₁, jF₂, jG₁, jG₂,
    fun x => img_toExpr_termIsAt (hL x) (hv x), hvs, hvs₁, hvs₂, hws₁, hws₂]
  have hℓ₁'' := polyTime_fst (β := ℕ) hℓ₁p
  have hℓ₂'' := polyTime_fst (β := ℕ) hℓ₂p
  have h1 := polyTime_fst (β := ℕ) hvs₁p
  have h2 := polyTime_fst (β := ℕ) hvs₂p
  have h3 := polyTime_fst (β := ℕ) hws₁p
  have h4 := polyTime_fst (β := ℕ) hws₂p
  fun_prop

end ParentCert

end LiftU

end Certified

end TC0SubExp
