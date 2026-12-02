import TC0SubExp.Uniform.Cert.TwoLayoutRepCertB
import TC0SubExp.Uniform.Cert.RepAlgebraBCert2
import TC0SubExp.Uniform.Side.BasisViewAnyCert
import TC0SubExp.Uniform.Cert.DescentRootCert

/-!
# Certificates of the levels of the two-layout certificate, the second representation
(stage U5, parts H)

The certificates of the generators of the two-layout chain that read the second representation
`G` beyond the image of its expression: the transition tests on the difference representations
(`P.tdTest.gen_polyTime`, at the computed prefix bases of the difference representation), the
closed restrictions of the last level (`P.restrictTotal.gen_polyTime`), and the families of them
that the levels read.
-/

namespace TC0SubExp

namespace BlockProduct

open Certified Cert CertFO CFB Uniform.Side

/-! ### The views of the terms of a difference representation -/

/-- The view of the terms of the difference representation `k₀ · G^{ρ₀} - ∑_{h<M} k_h · G^{ρ_h}`
from the views of the terms of `G`, in the order of the enumeration of its index type. -/
@[blueprint "uni:tlc-td-views"
  (statement := /-- The first-order view of the terms of the difference representation
    $k_0\cdot G^{\rho_0}-\sum_{h<M}k_h\cdot G^{\rho_h}$: the terms of $k_0\cdot G^{\rho_0}$,
    then for every $h<M$ the terms of $-(k_h\cdot G^{\rho_h})$, from the views of the terms of
    $G$, of the partial assignments and the scalars. -/)]
def tdViews (ℓ : LView) (k₀ : ℤ) (r₀ : PView) (M : ℕ) (kN : ℕ → ℤ) (rs : ℕ → PView)
    (ws : TView) : TView :=
  ws.map (fun a => TView.smulTerm k₀ (TView.restrictTerm ℓ r₀ a)) ++
    (List.range M).flatMap fun h =>
      ws.map fun a => TView.smulTerm (-1) (TView.smulTerm (kN h) (TView.restrictTerm ℓ (rs h) a))

section TdViews

variable {ℓ : LView} {h : ℓ.OK}

@[blueprint "uni:tlc-term-is-td-rep"
  (statement := /-- The terms of the difference representation have the views of
    \texttt{tdViews}, term by term. -/)]
theorem termIs_tdRep {m M : ℕ} {G : BlockProduct (ℓ.blk h) (Fin m)} {w : ℕ → ℤ × List (List ℤ)}
    (hG : ∀ i : Fin m, TermIs ℓ h G i (w i)) (k₀ : ℤ) (r₀ : PView) (kN : ℕ → ℤ)
    (rs : ℕ → PView) :
    ∀ i, TermIs ℓ h (tdRep G k₀ (fun v => r₀.get v.1) (fun h : Fin M => kN h)
      (fun h v => (rs h).get v.1)) i
      (Sum.elim (fun i : Fin m => TView.smulTerm k₀ (TView.restrictTerm ℓ r₀ (w i)))
        (fun p => TView.smulTerm (-1)
          (TView.smulTerm (kN p.1) (TView.restrictTerm ℓ (rs p.1) (w p.2)))) i)
  | .inl i => termIs_sub_inl _ (termIs_smul (termIs_restrict (hG i) fun _ => rfl) _)
  | .inr p => termIs_sub_inr _ (termIs_sigma _ (termIs_smul
      (termIs_restrict (hG p.2) fun _ => rfl) _))

omit h in
@[blueprint "uni:tlc-map-enum-td-views"
  (statement := /-- The list of the views of the terms of the difference representation in the
    enumeration of its index type is \texttt{tdViews}. -/)]
theorem map_enum_tdViews {m M : ℕ} (w : ℕ → ℤ × List (List ℤ)) (k₀ : ℤ) (r₀ : PView)
    (kN : ℕ → ℤ) (rs : ℕ → PView) :
    (enum (Fin m ⊕ (Σ _ : Fin M, Fin m))).map
      (Sum.elim (fun i : Fin m => TView.smulTerm k₀ (TView.restrictTerm ℓ r₀ (w i)))
        (fun p => TView.smulTerm (-1)
          (TView.smulTerm (kN p.1) (TView.restrictTerm ℓ (rs p.1) (w p.2))))) =
      tdViews ℓ k₀ r₀ M kN rs ((List.range m).map w) := by
  simp only [tdViews, ← map_val_finRange, enum_sum, enum_sigma, enum_fin, List.map_append,
    List.map_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr, List.flatMap_def,
    List.map_flatten]

end TdViews

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:tlc-td-views-poly-time"
  (statement := /-- The view of the terms of the difference representation is
    polynomial-time. -/)]
theorem tdViews_polyTime {ℓ : α → LView} {k₀ : α → ℤ} {r₀ : α → PView} {M : α → ℕ}
    {kN : α → ℕ → ℤ} {rs : α → ℕ → PView} {ws : α → TView} (hℓ : PolyTime ℓ)
    (hk₀ : PolyTime k₀) (hr₀ : PolyTime r₀) (hM : PolyTime M)
    (hkN : PolyTime fun q : α × ℕ => kN q.1 q.2) (hrs : PolyTime fun q : α × ℕ => rs q.1 q.2)
    (hws : PolyTime ws) :
    PolyTime fun x => tdViews (ℓ x) (k₀ x) (r₀ x) (M x) (kN x) (rs x) (ws x) := by
  unfold tdViews
  have hℓ₁ := polyTime_fst (β := ℕ) hℓ
  have hws₁ := polyTime_fst (β := ℕ) hws
  have hℓ₂ := polyTime_fst (β := ℤ × List (List ℤ)) hℓ
  have hk₂ := polyTime_fst (β := ℤ × List (List ℤ)) hk₀
  have hr₂ := polyTime_fst (β := ℤ × List (List ℤ)) hr₀
  have hℓ₃ := polyTime_fst (β := ℤ × List (List ℤ)) hℓ₁
  have hkN₃ : PolyTime fun q : (α × ℕ) × ℤ × List (List ℤ) => kN q.1.1 q.1.2 :=
    hkN.comp (g := fun q : (α × ℕ) × ℤ × List (List ℤ) => q.1) (by fun_prop)
  have hrs₃ : PolyTime fun q : (α × ℕ) × ℤ × List (List ℤ) => rs q.1.1 q.1.2 :=
    hrs.comp (g := fun q : (α × ℕ) × ℤ × List (List ℤ) => q.1) (by fun_prop)
  fun_prop

set_option maxHeartbeats 1000000 in
-- the unfolded generator carries the images of the difference representation
@[blueprint "uni:tlc-td-test-gen-poly-time"
  (statement := /-- \textbf{The erased generator of a transition test in the layout of $G$ is
    polynomial-time} at the computed prefix bases of the difference representation, in the
    layout view of $G$, the views of its terms (as a function of their positions), $k_0$, the
    view of $\rho_0$, the number $M$ of the restrictions, the scalars $k_h$ and the views of the
    $\rho_h$ (as functions of $h$). -/)]
theorem P.tdTest.gen_polyTime [PolyTimeIntDiv] [PolyTimeBoundedFold] {ℓ : α → LView}
    (hℓ : ∀ x, (ℓ x).OK) {m M : α → ℕ}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hG : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (G x) i (w x i))
    {k₀ : α → ℤ} {r₀ : α → PView} {kN : α → ℕ → ℤ} {rs : α → ℕ → PView}
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hMp : PolyTime M) (hk₀p : PolyTime k₀)
    (hr₀p : PolyTime r₀) (hkp : PolyTime fun q : α × ℕ => kN q.1 q.2)
    (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) (hrp : PolyTime fun q : α × ℕ => rs q.1 q.2) :
    PolyTime fun x => (P.tdTest.gen (G x) (k₀ x) (fun v => (r₀ x).get v.1)
      (fun h : Fin (M x) => kN x h) (fun h v => (rs x h).get v.1)
      (prefixBasisOf (tdRep (G x) (k₀ x) (fun v => (r₀ x).get v.1)
        (fun h : Fin (M x) => kN x h) (fun h v => (rs x h).get v.1)))).map
          (FStep.map Fin.val) := by
  have hws : PolyTime fun x => (List.range (m x)).map (w x) := by
    have := polyTime_fst (β := ℕ) hmp
    fun_prop
  have h1 := P.toExprSubSigmaSmulRestrict.gen_polyTime hℓ (Γ := fun _ => []) (k₀ := k₀)
    (ρ₀ := fun x v => (r₀ x).get v.1) (r₀ := r₀) (fun _ _ => rfl)
    (k := fun x (h : Fin (M x)) => kN x h) (kN := kN) (fun _ _ => rfl)
    (ρ := fun x (h : Fin (M x)) v => (rs x h).get v.1) (r := rs) (fun _ _ _ => rfl) hG
    (ΓN := fun _ => []) (fun _ => rfl) hℓp hmp hMp hk₀p hr₀p hkp hwp hrp (by fun_prop)
  have h2 := P.commonCert.gen_polyTime_any hℓ
    (F := fun x => tdRep (G x) (k₀ x) (fun v => (r₀ x).get v.1) (fun h : Fin (M x) => kN x h)
      (fun h v => (rs x h).get v.1))
    (fun x => termIs_tdRep (hG x) (k₀ x) (r₀ x) (kN x) (rs x))
    (fun x => map_enum_tdViews (w x) (k₀ x) (r₀ x) (kN x) (rs x)) hℓp
    (tdViews_polyTime hℓp hk₀p hr₀p hMp hkp hrp hws)
  obtain ⟨B1, hB1, eB1⟩ := polyTime_abstract h1
  obtain ⟨B2, hB2, eB2⟩ := polyTime_abstract h2
  clear h1 h2
  have e1 := fun x => img_toExpr_termIs (termIs_tdRep (hG x) (k₀ x) (r₀ x) (kN x) (rs x)
    (M := M x))
  erase_simp [P.tdTest.gen, lcert_unfold, eB1, eB2, e1, map_enum_tdViews,
    ofExpr_restrict_toExpr,
    fun x => img_toExpr_termIs fun i => termIs_restrict (hG x i)
      (fun v => (rfl : (r₀ x).get v.1 = (r₀ x).get v.1)),
    fun x (h : Fin (M x)) => img_toExpr_termIs fun i => termIs_restrict (hG x i)
      (fun v => (rfl : (rs x h).get v.1 = (rs x h).get v.1))]
  simp only [enum_fin]
  simp only [map_finRange_eq_range, dite_eq_ite]
  have hℓ₂ := polyTime_fst (β := ℕ) hℓp
  have hm₂ := polyTime_fst (β := ℕ) hmp
  have hw₂ := polyTime_fst (β := ℕ) hwp
  have hw₃ : PolyTime fun q : (α × ℕ) × ℕ => w q.1.1 q.2 :=
    hwp.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
  have hrs₃ : PolyTime fun q : (α × ℕ) × ℕ => rs q.1.1 q.1.2 :=
    hrp.comp (g := fun q : (α × ℕ) × ℕ => q.1) (by fun_prop)
  have hm₃ := polyTime_fst (β := ℕ) hm₂
  have hℓ₃ := polyTime_fst (β := ℕ) hℓ₂
  have hr₀₂ := polyTime_fst (β := ℕ) hr₀p
  clear e1 eB1 eB2 hG
  fun_prop

end Certs

/-! ### A second layout of the same numbered variables -/

section Layout

@[blueprint "uni:tlc-reindex-at-self"
  (statement := /-- Reindexing a representation in the layout of a view along that view is the
    identity. -/)]
theorem reindexAt_self {ℓ : LView} {h : ℓ.OK} (hL : LayoutIs (ℓ.blk h) Fin.val ℓ) {ι : Type}
    (G : BlockProduct (ℓ.blk h) ι) : reindexAt hL.ok hL G = G := rfl

@[blueprint "uni:tlc-layout-is-val"
  (statement := /-- A layout of $\{0,\dots,n-1\}$ with a layout view along $\mathrm{val}$ is the
    layout of the view: $L'=L$, $n=|\mathbf b|$ and $\mathrm{blk}'=\mathrm{blk}_{\mathbf b}$
    (stated as a transfer principle for every property of the layout). -/)]
theorem LayoutIs.val_induction {ℓ : LView}
    (motive : ∀ {n L' : ℕ} (blk' : Fin n → Fin L'), LayoutIs blk' Fin.val ℓ → Prop)
    (base : ∀ (h : ℓ.OK) (hL : LayoutIs (ℓ.blk h) Fin.val ℓ), motive (ℓ.blk h) hL)
    {n L' : ℕ} {blk' : Fin n → Fin L'} (hL : LayoutIs blk' Fin.val ℓ) : motive blk' hL := by
  have hok : ℓ.OK := hL.ok
  obtain ⟨h1, h2, h3⟩ := id hL
  subst h1
  have hn : n = ℓ.2.length := by simpa using congrArg List.length h2
  subst hn
  have hb : blk' = ℓ.blk hok := funext fun x => Fin.ext (by
    rw [← h3 x]
    simp [LView.blk, List.getD_eq_getElem?_getD])
  subst hb
  exact base hok hL

@[blueprint "uni:tlc-td-test-reindex-at"
  (statement := /-- The erased transition test of a representation $G$ of
    $\{0,\dots,n-1\}$ in a layout with a layout view along $\mathrm{val}$ is the erased
    transition test of $G$ reindexed along the view (the partial assignments given by their
    views). -/)]
theorem tdTest_reindexAt {n L' : ℕ} {blk' : Fin n → Fin L'} {ℓG : LView}
    (hL : LayoutIs blk' Fin.val ℓG) {m M : ℕ} (G : BlockProduct blk' (Fin m)) (k₀ : ℤ)
    (r₀ : PView) (kN : ℕ → ℤ) (rs : ℕ → PView) :
    (P.tdTest.gen G k₀ (fun v => r₀.get v.1) (fun h : Fin M => kN h) (fun h v => (rs h).get v.1)
      (prefixBasisOf (tdRep G k₀ (fun v => r₀.get v.1) (fun h : Fin M => kN h)
        (fun h v => (rs h).get v.1)))).map (FStep.map Fin.val) =
    (P.tdTest.gen (reindexAt hL.ok hL G) k₀ (fun v => r₀.get v.1) (fun h : Fin M => kN h)
      (fun h v => (rs h).get v.1)
      (prefixBasisOf (tdRep (reindexAt hL.ok hL G) k₀ (fun v => r₀.get v.1)
        (fun h : Fin M => kN h) (fun h v => (rs h).get v.1)))).map (FStep.map Fin.val) := by
  induction hL using LayoutIs.val_induction with
  | base h hL => rfl

@[blueprint "uni:tlc-td-test-congr"
  (statement := /-- The transition test at the computed prefix bases depends on the partial
    assignments and the scalars only through their values. -/)]
theorem tdTest_congr {X : Type} [Fintype X] [FinEnum X] [DecidableEq X] {L' : ℕ}
    {blk' : X → Fin L'} {κ : Type} [Fintype κ] [FinEnum κ] [DecidableEq κ]
    (G : BlockProduct blk' κ) {r : ℕ} (k₀ : ℤ) {ρ₀ ρ₀' : X → Option Bool} {k k' : Fin r → ℤ}
    {ρ ρ' : Fin r → X → Option Bool} (e0 : ρ₀ = ρ₀') (ek : k = k') (eρ : ρ = ρ') :
    P.tdTest.gen G k₀ ρ₀ k ρ (prefixBasisOf (tdRep G k₀ ρ₀ k ρ)) =
      P.tdTest.gen G k₀ ρ₀' k' ρ' (prefixBasisOf (tdRep G k₀ ρ₀' k' ρ')) := by
  subst e0 ek eρ
  rfl

end Layout

/-! ### The family of the transition tests of a level -/

section TestFamily

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

open Uniform.Side in
@[blueprint "uni:tlc-two-test-family-poly-time"
  (statement := /-- \textbf{The erased transition tests of a level are polynomial-time}, as a
    family over the positions of the columns and the lists of values of the assignments of the
    block, at the computed prefix bases of the difference representations: in the layout view
    of $F$, the views of its prefix bases, the level, the lists of values of the transition
    tables, and the layout view and the views of the terms of $G$ (a second layout of the same
    numbered variables, with terms over $\{0,\dots,m-1\}$). This is the hypothesis
    \texttt{htest} of the certificates of the symbolic transitions and of the level step. -/)]
theorem P.twoTest.gen_polyTime_family [PolyTimeIntDiv] [PolyTimeBoundedFold] {ℓ : α → LView}
    (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {tv : α → ℕ → ℕ → List ℤ}
    (htv : ∀ x (k : Fin (B x (j x)).rank) (h : Fin (B x (j x + 1)).rank),
      (tv x k h).length = 2 ^ ((ℓ x).blockVarsN (j x)).length ∧
      ∀ σ : Fin (ℓ x).2.length → Bool,
        ((B x (j x + 1)).inv * (Matrix.diagonal ((F x).diag (j x) σ) * (B x (j x)).mat)) h k =
          tabFun ((ℓ x).blockVarsN (j x)).length (tv x k h)
            ((Layout.blockVars ((ℓ x).blk (hℓ x)) ⟨j x, hj x⟩).map σ))
    (hℓp : PolyTime ℓ) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2) (hℓGp : PolyTime ℓG)
    (hmp : PolyTime m) (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) (hjp : PolyTime j)
    (htvp : PolyTime fun q : α × ℕ × ℕ => tv q.1 q.2.1 q.2.2) :
    PolyTime fun q : (α × ℕ) × List Bool => posF (enum (Fin (B q.1.1 (j q.1.1)).rank))
      (fun k => (P.twoTest.gen (F q.1.1) (G q.1.1) (B q.1.1)
        (fun j k y j' => prefixBasisOf ((F q.1.1).transDiff (B q.1.1 j) (B q.1.1 (j + 1))
          (G q.1.1) k y) j') (j q.1.1) k
        (Literals.assignOfLits ((ℓ q.1.1).blockVarsN (j q.1.1)) q.2 ∘ Fin.val)).map
          (FStep.map Fin.val)) [] q.1.2 := by
  -- the first-order data of the test at `q = ((x, k), bs)`
  let Y : (α × ℕ) × List Bool → List ℕ := fun q => (ℓ q.1.1).blockVarsN (j q.1.1)
  let yv : (α × ℕ) × List Bool → List Bool := fun q =>
    (List.range (ℓ q.1.1).2.length).map (Literals.assignOfLits (Y q) q.2)
  let r₀ : (α × ℕ) × List Bool → PView := fun q => prefixPView (ℓ q.1.1) (j q.1.1 + 1)
    (mixN (ℓ q.1.1) (j q.1.1) ((p q.1.1 (j q.1.1)).1.getD q.1.2 []) (yv q))
  let kk : (α × ℕ) × List Bool → ℕ → ℤ := fun q h =>
    tabAt (Y q).length (tv q.1.1 q.1.2 h) ((Y q).map (Literals.assignOfLits (Y q) q.2))
  let rs : (α × ℕ) × List Bool → ℕ → PView := fun q h =>
    prefixPView (ℓ q.1.1) (j q.1.1 + 1) ((p q.1.1 (j q.1.1 + 1)).1.getD h [])
  have hY : PolyTime Y := by simp only [Y]; fun_prop
  have hyv : PolyTime yv := by
    have := polyTime_assignOfLits (Y := fun q : ((α × ℕ) × List Bool) × ℕ => Y q.1)
      (bs := fun q => q.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
    simp only [yv]
    fun_prop
  have hp₀ : PolyTime fun q : (α × ℕ) × List Bool => p q.1.1 (j q.1.1) :=
    hpp.comp (g := fun q : (α × ℕ) × List Bool => (q.1.1, j q.1.1)) (by fun_prop)
  have hp₁ : PolyTime fun q : (α × ℕ) × List Bool => p q.1.1 (j q.1.1 + 1) :=
    hpp.comp (g := fun q : (α × ℕ) × List Bool => (q.1.1, j q.1.1 + 1)) (by fun_prop)
  have hr₀ : PolyTime r₀ := by simp only [r₀]; fun_prop
  have hkk : PolyTime fun q : ((α × ℕ) × List Bool) × ℕ => kk q.1 q.2 := by
    have hA := polyTime_assignOfLits (Y := fun q : (((α × ℕ) × List Bool) × ℕ) × ℕ => Y q.1.1)
      (bs := fun q => q.1.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
    have htv' := htvp.comp (g := fun q : ((α × ℕ) × List Bool) × ℕ => (q.1.1.1, q.1.1.2, q.2))
      (by fun_prop)
    have hY' := polyTime_fst (β := ℕ) hY
    simp only [kk]
    fun_prop
  have hrs : PolyTime fun q : ((α × ℕ) × List Bool) × ℕ => rs q.1 q.2 := by
    have hp₁' := polyTime_fst (β := ℕ) hp₁
    simp only [rs]
    fun_prop
  have hM : PolyTime fun q : (α × ℕ) × List Bool => (B q.1.1 (j q.1.1 + 1)).rank :=
    (show PolyTime fun q : (α × ℕ) × List Bool => (p q.1.1 (j q.1.1 + 1)).1.length by
      fun_prop).congr fun q => ((hp _ _).rank_eq).symm
  have hk₀ : PolyTime fun q : (α × ℕ) × List Bool => (B q.1.1 (j q.1.1 + 1)).den :=
    (show PolyTime fun q : (α × ℕ) × List Bool => (p q.1.1 (j q.1.1 + 1)).2.1 by
      fun_prop).congr fun q => ((hp _ _).2.1).symm
  have hT := P.tdTest.gen_polyTime (α := (α × ℕ) × List Bool) (fun q => (hLG q.1.1).ok)
    (G := fun q => reindexAt (hLG q.1.1).ok (hLG q.1.1) (G q.1.1)) (w := fun q => w q.1.1)
    (fun q i => (hw q.1.1 i).reindexAt (hLG q.1.1)) (k₀ := fun q => (B q.1.1 (j q.1.1 + 1)).den)
    (r₀ := r₀) (kN := kk) (rs := rs) (M := fun q => (B q.1.1 (j q.1.1 + 1)).rank)
    (by fun_prop) (by fun_prop) hM hk₀ hr₀ hkk
    (hwp.comp (g := fun q : ((α × ℕ) × List Bool) × ℕ => (q.1.1.1, q.2)) (by fun_prop)) hrs
  refine (PolyTime.ite (c := fun q : (α × ℕ) × List Bool => q.1.2 < (p q.1.1 (j q.1.1)).1.length)
    (by fun_prop) hT (PolyTime.const [])).congr fun q => ?_
  simp only [posF, enum_fin, List.length_finRange, ← (hp q.1.1 (j q.1.1)).rank_eq]
  by_cases hk : q.1.2 < (B q.1.1 (j q.1.1)).rank
  · simp only [hk, dite_true, ite_true, List.getElem_finRange, Fin.cast_mk]
    rw [← tdTest_reindexAt (hLG q.1.1)]
    unfold P.twoTest.gen
    have e0 : Layout.prefixAssign ((ℓ q.1.1).blk (hℓ q.1.1)) (j q.1.1 + 1)
        (Layout.mix ((ℓ q.1.1).blk (hℓ q.1.1)) (j q.1.1) ((B q.1.1 (j q.1.1)).pre ⟨q.1.2, hk⟩)
          (Literals.assignOfLits ((ℓ q.1.1).blockVarsN (j q.1.1)) q.2 ∘ Fin.val)) =
        fun v => (r₀ q).get v.1 := funext fun v => by
      rw [prefixAssign_eq, map_mix, (hp _ _).pre_row, ← List.map_map, map_val_finRange]
    have ek : (fun h : Fin (B q.1.1 (j q.1.1 + 1)).rank => ((B q.1.1 (j q.1.1 + 1)).inv *
        (Matrix.diagonal ((F q.1.1).diag (j q.1.1)
          (Literals.assignOfLits ((ℓ q.1.1).blockVarsN (j q.1.1)) q.2 ∘ Fin.val)) *
          (B q.1.1 (j q.1.1)).mat)) h ⟨q.1.2, hk⟩) = fun h => kk q h.val := funext fun h => by
      rw [(htv q.1.1 _ _).2, ← List.map_map, LView.map_blockVars]
      exact (tabAt_eq (htv q.1.1 _ _).1 (by simp)).symm
    have eρ : (fun h : Fin (B q.1.1 (j q.1.1 + 1)).rank =>
        Layout.prefixAssign ((ℓ q.1.1).blk (hℓ q.1.1)) (j q.1.1 + 1)
          ((B q.1.1 (j q.1.1 + 1)).pre h)) =
          fun (h : Fin (B q.1.1 (j q.1.1 + 1)).rank) (v : Fin (ℓ q.1.1).2.length) =>
            (rs q h.val).get v.1 :=
      funext fun h => funext fun v => by rw [prefixAssign_eq, (hp _ _).pre_row]
    exact congrArg (List.map (FStep.map Fin.val)) (tdTest_congr _ _ e0 ek eρ).symm
  · simp only [hk, dite_false, ite_false]

end TestFamily

/-! ### The value of a representation at an assignment, from the views -/

/-- The value of the representation of a view at the assignment with the list of values `σs`:
`∑_i u_i ∏_j f_{ij}(σ|_{X_j})`, the tables read by `tabAt`. -/
@[blueprint "uni:tlc-eval-v"
  (statement := /-- The value $\sum_iu_i\prod_jf_{ij}(\sigma|_{X_j})$ of the representation of
    a view at the assignment with the list of values $\sigma$, the tables read by
    \texttt{tabAt}. -/)]
def evalV (ℓ : LView) (ws : TView) (σs : List Bool) : ℤ :=
  (ws.map fun a => a.1 * ((List.range ℓ.1).map fun j => tabAt (ℓ.blockVarsN j).length
    (a.2.getD j []) ((ℓ.blockVarsN j).map fun v => σs.getD v false)).prod).sum

section EvalV

variable {ℓ : LView} {h : ℓ.OK}

@[blueprint "uni:tlc-eval-eq-eval-v"
  (statement := /-- If the terms of $F$ have views, the value of $F$ at $\sigma$ is
    \texttt{evalV} of the views at the list of the values of $\sigma$. -/)]
theorem eval_eq_evalV {ι : Type} [Fintype ι] [FinEnum ι] {F : BlockProduct (ℓ.blk h) ι}
    {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIs ℓ h F i (v i)) (σ : Fin ℓ.2.length → Bool) :
    F.eval σ = evalV ℓ ((enum ι).map v) ((List.finRange ℓ.2.length).map σ) := by
  set τ : ℕ → Bool := fun n => ((List.finRange ℓ.2.length).map σ).getD n false with hτ
  have hτσ : τ ∘ Fin.val = σ := funext fun v => getD_map_finRange σ v false
  rw [← eval_toExpr]
  conv_lhs => rw [← hτσ]
  rw [← Cert.Expr.eval_rename, ← eval_ofExpr, ofExpr_rename,
    img_toExpr_termIs hv]
  simp only [toF, termOf, FExpr.eval, FExpr.evalList_eq_map, List.map_map, evalV,
    Function.comp_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < ℓ.1 := List.mem_range.1 hj
  rw [tabAt_eq ((hv i).2 ⟨j, hj'⟩).1 (by simp)]

end EvalV

section EvalCerts

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:tlc-eval-v-poly-time"
  (statement := /-- \texttt{evalV} is polynomial-time. -/)]
theorem evalV_polyTime {ℓ : α → LView} {ws : α → TView} {σs : α → List Bool}
    (hℓ : PolyTime ℓ) (hws : PolyTime ws) (hσ : PolyTime σs) :
    PolyTime fun x => evalV (ℓ x) (ws x) (σs x) := by
  unfold evalV
  have hℓ₁ := polyTime_fst (β := ℤ × List (List ℤ)) hℓ
  have hσ₁ := polyTime_fst (β := ℤ × List (List ℤ)) hσ
  have hℓ₂ := polyTime_fst (β := ℕ) hℓ₁
  have hσ₂ := polyTime_fst (β := ℕ) hσ₁
  have hℓ₃ := polyTime_fst (β := ℕ) hℓ₂
  have hσ₃ := polyTime_fst (β := ℕ) hσ₂
  have hb : PolyTime fun q : (α × ℤ × List (List ℤ)) × ℕ =>
      ((ℓ q.1.1).blockVarsN q.2).map fun v => (σs q.1.1).getD v false := by fun_prop
  have ht : PolyTime fun q : (α × ℤ × List (List ℤ)) × ℕ =>
      tabAt ((ℓ q.1.1).blockVarsN q.2).length (q.1.2.2.getD q.2 [])
        (((ℓ q.1.1).blockVarsN q.2).map fun v => (σs q.1.1).getD v false) :=
    tabAt_polyTime (by fun_prop) (by fun_prop) hb
  fun_prop

set_option maxHeartbeats 1000000 in
-- the unfolded generator carries the images of the restriction and of its closed expression
@[blueprint "uni:tlc-restrict-total-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{toExpr\_restrict\_total} is
    polynomial-time} in the layout view of $G$, the views of its terms (as a function of their
    positions), the view of the total partial assignment and the list of values of the
    assignment. -/)]
theorem P.restrictTotal.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hG : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (G x) i (w x i)) {r : α → PView}
    {ps : α → List Bool} (hℓp : PolyTime ℓ) (hmp : PolyTime m)
    (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) (hrp : PolyTime r) (hpsp : PolyTime ps) :
    PolyTime fun x => (P.restrictTotal.gen (G x) (fun v => (r x).get v.1)
      (fun v => (ps x).getD v.1 false)).map (FStep.map Fin.val) := by
  have hm₁ := polyTime_fst (β := ℕ) hmp
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hr₁ := polyTime_fst (β := ℕ) hrp
  have h1 := P.toExprRestrict.gen_polyTime hℓ (Γ := fun _ => []) hG
    (ρ := fun x v => (r x).get v.1) (r := r) (fun _ _ => rfl) (ΓN := fun _ => []) (fun _ => rfl)
    hℓp hmp hwp hrp (by fun_prop)
  have hR : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) ((G x).restrict fun v => (r x).get v.1) i
      (TView.restrictTerm (ℓ x) (r x) (w x i)) :=
    fun x i => termIs_restrict (hG x i) fun _ => rfl
  have hvs : ∀ x, (enum (Fin (m x))).map (fun i : Fin (m x) =>
      TView.restrictTerm (ℓ x) (r x) (w x i)) =
      (List.range (m x)).map fun i => TView.restrictTerm (ℓ x) (r x) (w x i) := fun x => by
    rw [enum_fin, ← map_val_finRange, List.map_map]
    rfl
  have hws : ∀ x, (enum (Fin (m x))).map (fun i : Fin (m x) => w x i) =
      (List.range (m x)).map (w x) := fun x => by
    rw [enum_fin, ← map_val_finRange, List.map_map]
    rfl
  have hps : ∀ x, (List.finRange (ℓ x).2.length).map (fun v => (ps x).getD v.1 false) =
      (List.range (ℓ x).2.length).map fun v => (ps x).getD v false := fun x => by
    rw [← map_val_finRange, List.map_map]
    rfl
  have h2 := L.toExprEqConstExprCert.gen_polyTime_fin hℓ
    (F := fun x => (G x).restrict fun v => (r x).get v.1) hR hvs hℓp (by fun_prop)
  obtain ⟨B1, hB1, eB1⟩ := polyTime_abstract h1
  obtain ⟨B2, hB2, eB2⟩ := polyTime_abstract h2
  clear h1 h2
  have eC := fun x => img_constExpr_termIsAt (layoutIs_blk _ (hℓ x)) (hR x) (hvs x)
  have eV := fun x => eval_eq_evalV (hG x) (fun v => (ps x).getD v.1 false)
  erase_simp [P.restrictTotal.gen, lcert_unfold, eB1, eB2, eC, eV, hws, hps,
    ofExpr_restrict_toExpr, fun x => img_toExpr_termIs (hR x), hvs]
  clear eC eV eB1 eB2 hR hG hvs hws hps
  fun_prop

end EvalCerts

/-! ### The second representation at the last level, in a second layout -/

section Layout2

@[blueprint "uni:tlc-restrict-total-reindex-at"
  (statement := /-- The erased closed restriction of a representation of $\{0,\dots,n-1\}$ in a
    layout with a layout view along $\mathrm{val}$ is that of the representation reindexed along
    the view. -/)]
theorem restrictTotal_reindexAt {n L' : ℕ} {blk' : Fin n → Fin L'} {ℓG : LView}
    (hL : LayoutIs blk' Fin.val ℓG) {m : ℕ} (G : BlockProduct blk' (Fin m)) (r : PView)
    (ps : List Bool) :
    (P.restrictTotal.gen G (fun v => r.get v.1) (fun v => ps.getD v.1 false)).map
      (FStep.map Fin.val) =
    (P.restrictTotal.gen (reindexAt hL.ok hL G) (fun v => r.get v.1)
      (fun v => ps.getD v.1 false)).map (FStep.map Fin.val) := by
  induction hL using LayoutIs.val_induction with
  | base h hL => rfl

@[blueprint "uni:tlc-eval-eq-eval-v-at"
  (statement := /-- The value of a representation of $\{0,\dots,n-1\}$ in a layout with a
    layout view along $\mathrm{val}$, with terms of views through the layout view, is
    \texttt{evalV} of the views. -/)]
theorem eval_eq_evalV_at {n L' : ℕ} {blk' : Fin n → Fin L'} {ℓG : LView}
    (hL : LayoutIs blk' Fin.val ℓG) {m : ℕ} {G : BlockProduct blk' (Fin m)}
    {w : ℕ → ℤ × List (List ℤ)} (hw : ∀ i : Fin m, TermIsAt blk' ℓG G i (w i)) (ps : List Bool) :
    G.eval (fun v => ps.getD v.1 false) =
      evalV ℓG ((List.range m).map w) ((List.range ℓG.2.length).map fun v => ps.getD v false) := by
  induction hL using LayoutIs.val_induction with
  | base h hL =>
    rw [eval_eq_evalV (v := fun i : Fin m => w i) hw, enum_fin, ← map_val_finRange,
      ← map_val_finRange, List.map_map, List.map_map]
    rfl

end Layout2

end BlockProduct

namespace Certified

open Cert CertFO CFB

section Transport

variable {V W : Type} [DecidableEq V] [DecidableEq W]

@[blueprint "uni:tlc-two-final-pos"
  (statement := /-- The erased generator of the last level over two lists of indices is the
    generator over the positions of the two lists, with the families read at the
    positions. -/)]
theorem Lin.L.twoFinal_pos {f : V → W} (hf : Function.Injective f) {ι β : Type}
    (l : List ι) (l₁ : List β) (Δ : ℤ) (g : Expr V) (u : ι → ℤ) (P : ι → ι → ℤ)
    (M : β → ι → ℤ) (q : β → ℤ) (wv : ι → ℤ) (Vx : ι → Expr V) (gy : β → Expr V)
    (πq : β → List (FStep V)) (πI : ι → List (FStep V)) :
    (Lin.L.twoFinal.gen l l₁ Δ g u P M q wv Vx gy πq πI).map (FStep.map f) =
      Lin.L.twoFinal.gen (List.range l.length) (List.range l₁.length) Δ (g.rename f)
        (posF l u 0) (posF2 l P 0) (posF2' l₁ l M 0) (posF l₁ q 0) (posF l wv 0)
        (posF l (fun i => (Vx i).rename f) (.const 0))
        (posF l₁ (fun b => (gy b).rename f) (.const 0))
        (posF l₁ (fun b => (πq b).map (FStep.map f)) [])
        (posF l (fun i => (πI i).map (FStep.map f)) []) := by
  have h1 := Lin.L.twoFinal.gen_transport hf (fun k : Fin l.length => l[k])
    (fun k : Fin l₁.length => l₁[k]) (List.finRange l.length) (List.finRange l₁.length)
    Δ g u P M q wv Vx gy πq πI
  rw [map_finRange_getElem_id, map_finRange_getElem_id] at h1
  have h2 := Lin.L.twoFinal.gen_transport (f := (id : W → W)) Function.injective_id Fin.val
    Fin.val (List.finRange l.length) (List.finRange l₁.length) Δ (g.rename f)
    (posF l u 0) (posF2 l P 0) (posF2' l₁ l M 0) (posF l₁ q 0) (posF l wv 0)
    (posF l (fun i => (Vx i).rename f) (.const 0))
    (posF l₁ (fun b => (gy b).rename f) (.const 0))
    (posF l₁ (fun b => (πq b).map (FStep.map f)) [])
    (posF l (fun i => (πI i).map (FStep.map f)) [])
  simp only [map_val_finRange, fstep_map_id_fun, List.map_id_fun, id_eq, expr_rename_id,
    posF_val, posF2_val, posF2'_val] at h2
  exact h1.trans h2.symm

end Transport

end Certified

namespace BlockProduct

open Certified Cert CertFO CFB Uniform.Side

section LastCerts

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[blueprint "uni:tlc-restrict-total-family-poly-time"
  (statement := /-- \textbf{The erased closed restrictions of $G$ at the prefixes of a basis are
    polynomial-time}, as a family over the positions of the prefixes: in the layout view of $F$,
    the view of the basis, and the layout view and the views of the terms of $G$ (a second
    layout of the same numbered variables). -/)]
theorem P.restrictTotal.gen_polyTime_family {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)} {j : α → ℕ}
    {B : (x : α) → (F x).PrefixBasis (j x)} {p : α → PBView}
    (hp : ∀ x, PBIs (ℓ x) (hℓ x) (F x) (B x) (p x))
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    (hℓp : PolyTime ℓ) (hjp : PolyTime j) (hpp : PolyTime p) (hℓGp : PolyTime ℓG)
    (hmp : PolyTime m) (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) :
    PolyTime fun q : α × ℕ => posF (enum (Fin (B q.1).rank))
      (fun h => (P.restrictTotal.gen (G q.1)
        (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1)) (j q.1) ((B q.1).pre h))
        ((B q.1).pre h)).map (FStep.map Fin.val)) [] q.2 := by
  have hT := P.restrictTotal.gen_polyTime (α := α × ℕ) (fun q => (hLG q.1).ok)
    (G := fun q => reindexAt (hLG q.1).ok (hLG q.1) (G q.1)) (w := fun q => w q.1)
    (fun q i => (hw q.1 i).reindexAt (hLG q.1))
    (r := fun q => prefixPView (ℓ q.1) (j q.1) ((p q.1).1.getD q.2 []))
    (ps := fun q => (p q.1).1.getD q.2 []) (by fun_prop) (by fun_prop)
    (hwp.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)) (by fun_prop)
    (by fun_prop)
  refine (PolyTime.ite (c := fun q : α × ℕ => q.2 < (p q.1).1.length) (by fun_prop) hT
    (PolyTime.const [])).congr fun q => ?_
  simp only [posF, enum_fin, List.length_finRange, ← (hp q.1).rank_eq]
  by_cases hk : q.2 < (B q.1).rank
  · simp only [hk, dite_true, ite_true, List.getElem_finRange, Fin.cast_mk]
    rw [← restrictTotal_reindexAt (hLG q.1)]
    have e1 : Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1)) (j q.1) ((B q.1).pre ⟨q.2, hk⟩) =
        fun v => (prefixPView (ℓ q.1) (j q.1) ((p q.1).1.getD q.2 [])).get v.1 :=
      funext fun v => by rw [prefixAssign_eq, (hp q.1).pre_row]
    have e2 : (B q.1).pre ⟨q.2, hk⟩ = fun v => ((p q.1).1.getD q.2 []).getD v.1 false :=
      funext fun v => by rw [← (hp q.1).pre_row ⟨q.2, hk⟩, CertFO.getD_map_finRange]
    rw [e1, e2]
  · simp only [hk, dite_false, ite_false]

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] [HasCode α] in
@[blueprint "uni:tlc-pbis-pre-eq"
  (statement := /-- The prefix $p_k$ of a basis with a view is the assignment read from the
    $k$-th list of values of the view. -/)]
theorem _root_.TC0SubExp.CertFO.PBIs.pre_eq {ℓ : LView} {h : ℓ.OK} {ι : Type} [Fintype ι]
    [FinEnum ι] [DecidableEq ι] {F : BlockProduct (ℓ.blk h) ι} {j : ℕ} {B : F.PrefixBasis j}
    {p : PBView} (hp : PBIs ℓ h F B p) (k : Fin B.rank) :
    B.pre k = fun v => (p.1.getD k []).getD v.1 false :=
  funext fun v => by rw [← hp.pre_row k, CertFO.getD_map_finRange]

set_option maxHeartbeats 1000000 in
-- the families of the last level are large terms
open CFB Uniform.Side in
@[blueprint "uni:tlc-level-last-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{two\_level\_last} is
    polynomial-time} in the layout view of $F$, the views of its terms and prefix bases, the
    position of a term $i_0$, and the layout view and the views of the terms of $G$ (a second
    layout of the same numbered variables): the comparison of the last level over the positions
    of the terms and of the prefixes, with the values of $G$ at the prefixes (\texttt{evalV}), the
    closed restrictions of $G$ and the flattened prefix identities. -/)]
theorem P.levelLast.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    {i₀ : (x : α) → ι x} {i0N : α → ℕ} (hi₀ : ∀ x, (enum (ι x))[i0N x]? = some (i₀ x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hℓGp : PolyTime ℓG) (hmp : PolyTime m) (hwp : PolyTime fun q : α × ℕ => w q.1 q.2)
    (hi0p : PolyTime i0N) :
    PolyTime fun x => (P.levelLast.gen (F x) (G x) (B x)).map (FStep.map Fin.val) := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  have hpos : ∀ x a (ha : a < (enum (ι x)).length), (enum (ι x))[a]? = some (enum (ι x))[a] :=
    fun x a ha => List.getElem?_eq_getElem ha
  have hview : ∀ x a (ha : a < (enum (ι x)).length),
      v x (enum (ι x))[a] = (vs x).getD a (0, []) :=
    fun x a ha => view_eq_getD (0, []) (hvs x) (hpos x a ha)
  have hpL : PolyTime fun x => p x (ℓ x).1 :=
    PolyTime.comp (g := fun x => (x, (ℓ x).1)) hpp (by fun_prop)
  have hr : ∀ x, (B x (ℓ x).1).rank = (p x (ℓ x).1).1.length := fun x => (hp x _).rank_eq
  have hws : ∀ x, (enum (Fin (m x))).map (fun i : Fin (m x) => w x i) =
      (List.range (m x)).map (w x) := fun x => by
    rw [enum_fin, ← map_val_finRange, List.map_map]
    rfl
  have hwsp : PolyTime fun x => (List.range (m x)).map (w x) := by
    have := polyTime_fst (β := ℕ) hmp
    fun_prop
  have hgE : ∀ x, (ofExpr (G x).toExpr).map Fin.val =
      toF (ℓG x) ((List.range (m x)).map (w x)) := fun x =>
    img_toExpr_termIsAt' (hLG x) (hw x) (hws x)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hi0₁ := polyTime_fst (β := ℕ) hi0p
  have hpL₁ := polyTime_fst (β := ℕ) hpL
  have hℓG₁ := polyTime_fst (β := ℕ) hℓGp
  have hws₁ := polyTime_fst (β := ℕ) hwsp
  have hvs₂ := polyTime_fst (β := ℕ × ℕ) hvsp
  have hpL₂ := polyTime_fst (β := ℕ × ℕ) hpL
  have hl : PolyTime fun x => List.range (enum (ι x)).length :=
    (show PolyTime fun x => List.range (vs x).length by fun_prop).congr fun x => by rw [hlen]
  have hl₁ : PolyTime fun x => List.range (enum (Fin (B x (ℓ x).1).rank)).length :=
    (show PolyTime fun x => List.range (p x (ℓ x).1).1.length by fun_prop).congr fun x => by
      rw [enum_fin, List.length_finRange, hr]
  have hΔ : PolyTime fun x => (B x (ℓ x).1).den :=
    (show PolyTime fun x => (p x (ℓ x).1).2.1 by fun_prop).congr fun x => ((hp x _).2.1).symm
  have hg : PolyTime fun x => ofExpr ((G x).toExpr.rename Fin.val) :=
    (show PolyTime fun x => toF (ℓG x) ((List.range (m x)).map (w x)) by fun_prop).congr
      fun x => by rw [ofExpr_rename, hgE]
  have hu : PolyTime fun q : α × ℕ => posF (enum (ι q.1)) (F q.1).coeff 0 q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        ((vs q.1).getD q.2 (0, [])).1 else 0 by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (fun a ha => by rw [(hv _ _).1, hview _ a ha]), hlen]
  have hP : PolyTime fun q : α × ℕ × ℕ =>
      posF2 (enum (ι q.1)) (B q.1 (ℓ q.1).1).proj 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (vs q.1).length then
        (if q.2.2 < (vs q.1).length then
          ((p q.1 (ℓ q.1).1).2.2.2.getD q.2.1 []).getD q.2.2 0 else 0) else 0 by
      fun_prop).congr fun q => ?_
    rw [posF2_eq_ite (fun a b ha hb => (hp _ _).proj_entry (hpos _ a ha) (hpos _ b hb)), hlen]
  have hM : PolyTime fun q : α × ℕ × ℕ =>
      posF2' (enum (Fin (B q.1 (ℓ q.1).1).rank)) (enum (ι q.1))
        (fun h i => (B q.1 (ℓ q.1).1).inv h i) 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (p q.1 (ℓ q.1).1).1.length then
        (if q.2.2 < (vs q.1).length then
          ((p q.1 (ℓ q.1).1).2.2.1.getD q.2.1 []).getD q.2.2 0
          else 0) else 0 by fun_prop).congr fun q => ?_
    rw [enum_fin, posF2'_eq_ite (fun a b ha hb => by
      simp only [List.getElem_finRange, Fin.cast_mk]
      exact pbIs_inv_entry (hp _ _) _ hb), List.length_finRange, (hp _ _).rank_eq, hlen]
  -- the values of `G` at the prefixes of the last level
  let ev : α → ℕ → ℤ := fun x a => evalV (ℓG x) ((List.range (m x)).map (w x))
    ((List.range (ℓG x).2.length).map fun u => ((p x (ℓ x).1).1.getD a []).getD u false)
  have hev : PolyTime fun q : α × ℕ => ev q.1 q.2 := by
    simp only [ev]
    fun_prop
  have hevE : ∀ x (h : Fin (B x (ℓ x).1).rank), (G x).eval ((B x (ℓ x).1).pre h) = ev x h := by
    intro x h
    rw [(hp x _).pre_eq h, eval_eq_evalV_at (hLG x) (hw x)]
  have hq : PolyTime fun q : α × ℕ => posF (enum (Fin (B q.1 (ℓ q.1).1).rank))
      (fun h => (G q.1).eval ((B q.1 (ℓ q.1).1).pre h)) 0 q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (ℓ q.1).1).1.length then
        ev q.1 q.2 else 0 by fun_prop).congr fun q => ?_
    rw [enum_fin, posF_eq_ite (fun a ha => by
      simp only [List.getElem_finRange, Fin.cast_mk]
      rw [hevE]), List.length_finRange, hr]
  have hwv : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i' => ((enum (Fin (B q.1 (ℓ q.1).1).rank)).map fun h =>
        (G q.1).eval ((B q.1 (ℓ q.1).1).pre h) * (B q.1 (ℓ q.1).1).inv h i').sum) 0 q.2 := by
    have hev₂ : PolyTime fun q : (α × ℕ) × ℕ => ev q.1.1 q.2 :=
      hev.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
    have hpL₃ := polyTime_fst (β := ℕ) hpL₁
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        ((List.range (p q.1 (ℓ q.1).1).1.length).map fun h =>
          ev q.1 h * ((p q.1 (ℓ q.1).1).2.2.1.getD h []).getD q.2 0).sum else 0 by
      fun_prop).congr fun q => ?_
    rw [posF_eq_ite (G := fun a => ((List.range (p q.1 (ℓ q.1).1).1.length).map fun h =>
          ev q.1 h * ((p q.1 (ℓ q.1).1).2.2.1.getD h []).getD a 0).sum) (fun a ha => by
      rw [enum_fin, ← hr q.1, ← map_val_finRange, List.map_map]
      congr 1
      refine List.map_congr_left fun h _ => ?_
      simp only [Function.comp_apply]
      rw [hevE, (hp _ _).inv_entry h (hpos _ a ha)]), hlen]
  have hV : PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (fun i => ((F q.1).vecExpr (ℓ q.1).1 i).rename Fin.val)
        (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        vecOf (ℓ q.1) (ℓ q.1).1 ((vs q.1).getD q.2 (0, [])) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite
      (G := fun a => vecOf (ℓ q.1) (ℓ q.1).1 ((vs q.1).getD a (0, [])))
      (fun a ha => by rw [ofExpr_rename, img_vecExpr_termIs (hv _ _), hview _ a ha]), hlen]
    rfl
  have hgy : PolyTime fun q : α × ℕ => ofExpr (posF (enum (Fin (B q.1 (ℓ q.1).1).rank))
      (fun h => ((G q.1).toExpr.restrict (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1)) (ℓ q.1).1
        ((B q.1 (ℓ q.1).1).pre h))).rename Fin.val) (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (ℓ q.1).1).1.length then
        restrictN 3 (prefixPView (ℓ q.1) (ℓ q.1).1 ((p q.1 (ℓ q.1).1).1.getD q.2 []))
          (toF (ℓG q.1) ((List.range (m q.1)).map (w q.1))) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => restrictN 3 (prefixPView (ℓ q.1) (ℓ q.1).1 ((p q.1 (ℓ q.1).1).1.getD a []))
        (toF (ℓG q.1) ((List.range (m q.1)).map (w q.1))))
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, img_restrict_prefix, (hp _ _).pre_row, hgE]),
      List.length_finRange, hr]
    rfl
  have hπq := P.restrictTotal.gen_polyTime_family hℓ (j := fun x => (ℓ x).1)
    (B := fun x => B x (ℓ x).1) (fun x => hp x _) hLG hw hℓp (by fun_prop) hpL hℓGp hmp hwp
  have hπI : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i => (P.flatLine.gen (F q.1) (B q.1) (ℓ q.1).1 i).map (FStep.map Fin.val)) [] q.2 := by
    have hG := P.flatLine.gen_polyTime (α := α × ℕ) (fun q => hℓ q.1) (ι := fun q => ι q.1)
      (F := fun q => F q.1) (B := fun q => B q.1) (v := fun q => v q.1) (fun q => hv q.1)
      (vs := fun q => vs q.1) (fun q => hvs q.1) (p := fun q => p q.1) (fun q => hp q.1)
      (j := fun q => (ℓ q.1).1) (i := fun q => termAt (i₀ q.1) q.2)
      (iN := fun q => if q.2 < (vs q.1).length then q.2 else i0N q.1)
      (fun q => by rw [← hlen]; exact getElem?_termAt (hi₀ q.1) q.2)
      (by fun_prop) (by fun_prop)
      (PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hpp (by fun_prop))
      (by fun_prop) (by fun_prop)
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        (P.flatLine.gen (F q.1) (B q.1) (ℓ q.1).1 (termAt (i₀ q.1) q.2)).map
          (FStep.map Fin.val) else [] by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (G := fun a => (P.flatLine.gen (F q.1) (B q.1) (ℓ q.1).1
      (termAt (i₀ q.1) a)).map (FStep.map Fin.val)) (fun a ha => by
        simp only [termAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
          Option.getD_some]), hlen]
  refine (Lin.L.twoFinal.gen_polyTime (W := ℕ)
    (u := fun x => posF (enum (ι x)) (F x).coeff 0)
    (P := fun x => posF2 (enum (ι x)) (B x (ℓ x).1).proj 0)
    (M := fun x => posF2' (enum (Fin (B x (ℓ x).1).rank)) (enum (ι x))
      (fun h i => (B x (ℓ x).1).inv h i) 0)
    (q := fun x => posF (enum (Fin (B x (ℓ x).1).rank))
      (fun h => (G x).eval ((B x (ℓ x).1).pre h)) 0)
    (wv := fun x => posF (enum (ι x)) (fun i' => ((enum (Fin (B x (ℓ x).1).rank)).map fun h =>
        (G x).eval ((B x (ℓ x).1).pre h) * (B x (ℓ x).1).inv h i').sum) 0)
    (Vx := fun x => posF (enum (ι x)) (fun i => ((F x).vecExpr (ℓ x).1 i).rename Fin.val)
      (.const 0))
    (gy := fun x => posF (enum (Fin (B x (ℓ x).1).rank))
      (fun h => ((G x).toExpr.restrict (Layout.prefixAssign ((ℓ x).blk (hℓ x)) (ℓ x).1
        ((B x (ℓ x).1).pre h))).rename Fin.val) (.const 0))
    (πq := fun x => posF (enum (Fin (B x (ℓ x).1).rank))
      (fun h => (P.restrictTotal.gen (G x)
        (Layout.prefixAssign ((ℓ x).blk (hℓ x)) (ℓ x).1 ((B x (ℓ x).1).pre h))
        ((B x (ℓ x).1).pre h)).map (FStep.map Fin.val)) [])
    (πI := fun x => posF (enum (ι x))
      (fun i => (P.flatLine.gen (F x) (B x) (ℓ x).1 i).map (FStep.map Fin.val)) [])
    hl hl₁ hΔ hg hu hP hM hq hwv hV hgy hπq hπI).congr fun x => ?_
  unfold P.levelLast.gen
  rw [Lin.L.twoFinal_pos Fin.val_injective]

end LastCerts

end BlockProduct

end TC0SubExp
