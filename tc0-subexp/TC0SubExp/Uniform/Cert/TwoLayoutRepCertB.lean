import TC0SubExp.Uniform.Cert.TwoLayoutRepCert

/-!
# Certificates of the levels of the two-layout certificate, families (stage U5, parts M4)

The symbolic transitions of all columns of a level, as a family over the positions of the
columns (`P.twoTrans.gen_polyTime_pos`), and the step of the levels
(`P.levelSucc.gen_polyTime`), for a representation `G` in any layout on the same variables,
relative to the certificate of the family of the transition tests (the generator of `two_test`
at the column of a position and at the assignment of a list of values of the block).
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO CFB

section Transport

variable {V W : Type} [DecidableEq V] [DecidableEq W]

@[blueprint "uni:tl-two-step-pos"
  (statement := /-- The erased generator of the step of the levels over two lists of indices is
    the generator over the positions of the two lists, with the families read at the
    positions. -/)]
theorem Lin.L.twoStep_pos {f : V → W} (hf : Function.Injective f) {α β : Type}
    (l₁ : List α) (l₂ : List β) (Δ Δ' : ℤ) (g : Expr V) (Cx gx : α → Expr V)
    (Cy gy : β → Expr V) (E : α → β → Expr V) (πT : α → List (FStep V))
    (πC : β → List (FStep V)) :
    (Lin.L.twoStep.gen l₁ l₂ Δ Δ' g Cx gx Cy gy E πT πC).map (FStep.map f) =
      Lin.L.twoStep.gen (List.range l₁.length) (List.range l₂.length) Δ Δ' (g.rename f)
        (posF l₁ (fun k => (Cx k).rename f) (.const 0))
        (posF l₁ (fun k => (gx k).rename f) (.const 0))
        (posF l₂ (fun h => (Cy h).rename f) (.const 0))
        (posF l₂ (fun h => (gy h).rename f) (.const 0))
        (posF2' l₁ l₂ (fun k h => (E k h).rename f) (.const 0))
        (posF l₁ (fun k => (πT k).map (FStep.map f)) [])
        (posF l₂ (fun h => (πC h).map (FStep.map f)) []) := by
  have h1 := Lin.L.twoStep.gen_transport hf (fun k : Fin l₁.length => l₁[k])
    (fun k : Fin l₂.length => l₂[k]) (List.finRange l₁.length) (List.finRange l₂.length)
    Δ Δ' g Cx gx Cy gy E πT πC
  rw [map_finRange_getElem_id, map_finRange_getElem_id] at h1
  have h2 := Lin.L.twoStep.gen_transport (f := (id : W → W)) Function.injective_id Fin.val
    Fin.val (List.finRange l₁.length) (List.finRange l₂.length) Δ Δ' (g.rename f)
    (posF l₁ (fun k => (Cx k).rename f) (.const 0))
    (posF l₁ (fun k => (gx k).rename f) (.const 0))
    (posF l₂ (fun h => (Cy h).rename f) (.const 0))
    (posF l₂ (fun h => (gy h).rename f) (.const 0))
    (posF2' l₁ l₂ (fun k h => (E k h).rename f) (.const 0))
    (posF l₁ (fun k => (πT k).map (FStep.map f)) [])
    (posF l₂ (fun h => (πC h).map (FStep.map f)) [])
  simp only [map_val_finRange, fstep_map_id_fun, List.map_id_fun, id_eq, expr_rename_id,
    posF_val, posF2'_val] at h2
  exact h1.trans h2.symm

end Transport

end Certified

namespace BlockProduct

open Certified Cert CertFO

section CertsG

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

open CFB Uniform.Side in
@[blueprint "uni:tl-two-trans-gen-poly-time-pos"
  (statement := /-- \textbf{The erased generators of \texttt{two\_trans} of all columns of a
    level are polynomial-time}, as a family over the positions of the columns, given the
    certificate of the family of the transition tests (over the positions of the columns and the
    lists of values of the assignments of the block). -/)]
theorem P.twoTrans.gen_polyTime_pos {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {κ : α → Type}
    [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)] [∀ x, DecidableEq (κ x)]
    {G : (x : α) → BlockProduct (blk' x) (κ x)}
    {gE : α → FExpr ℕ} (hgE : ∀ x, (ofExpr (G x).toExpr).map Fin.val = gE x)
    {Bd : (x : α) → (j : ℕ) → (k : Fin (B x j).rank) → (y : Fin (ℓ x).2.length → Bool) →
      (j' : ℕ) → ((F x).transDiff (B x j) (B x (j + 1)) (G x) k y).PrefixBasis j'}
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {tv : α → ℕ → ℕ → List ℤ}
    (htv : ∀ x (k : Fin (B x (j x)).rank) (h : Fin (B x (j x + 1)).rank),
      (tv x k h).length = 2 ^ ((ℓ x).blockVarsN (j x)).length ∧
      ∀ σ : Fin (ℓ x).2.length → Bool,
        ((B x (j x + 1)).inv * (Matrix.diagonal ((F x).diag (j x) σ) * (B x (j x)).mat)) h k =
          tabFun ((ℓ x).blockVarsN (j x)).length (tv x k h)
            ((Layout.blockVars ((ℓ x).blk (hℓ x)) ⟨j x, hj x⟩).map σ))
    (htest : PolyTime fun q : (α × ℕ) × List Bool => posF (enum (Fin (B q.1.1 (j q.1.1)).rank))
      (fun k => (P.twoTest.gen (F q.1.1) (G q.1.1) (B q.1.1) (Bd q.1.1) (j q.1.1) k
        (Literals.assignOfLits ((ℓ q.1.1).blockVarsN (j q.1.1)) q.2 ∘ Fin.val)).map
          (FStep.map Fin.val)) [] q.1.2)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hgEp : PolyTime gE) (hjp : PolyTime j)
    (htvp : PolyTime fun q : α × ℕ × ℕ => tv q.1 q.2.1 q.2.2) :
    PolyTime fun q : α × ℕ => posF (enum (Fin (B q.1 (j q.1)).rank))
      (fun k => (P.twoTrans.gen (F q.1) (G q.1) (B q.1) (Bd q.1) (j q.1) (hj q.1) k).map
        (FStep.map Fin.val)) [] q.2 := by
  have hp₀ : PolyTime fun x => p x (j x) :=
    PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  have hp₁ : PolyTime fun x => p x (j x + 1) :=
    PolyTime.comp (g := fun x => (x, j x + 1)) hpp (by fun_prop)
  have hr₀ : ∀ x, (B x (j x)).rank = (p x (j x)).1.length := fun x => (hp x _).rank_eq
  have hrank : ∀ x, (B x (j x + 1)).rank = (p x (j x + 1)).1.length := fun x =>
    (hp x _).rank_eq
  have hXs : ∀ x, (Layout.blockVars ((ℓ x).blk (hℓ x)) ⟨j x, hj x⟩).map Fin.val =
      (ℓ x).blockVarsN (j x) := fun x => LView.map_blockVars _ _ _
  have hnd : ∀ x, ((ℓ x).blockVarsN (j x)).Nodup := fun x => List.nodup_range.filter _
  -- the list of the block: empty if there is no term (then there is no column)
  let Y : α × ℕ → List ℕ := fun q =>
    if 0 < (vs q.1).length then (ℓ q.1).blockVarsN (j q.1) else []
  have hY : ∀ q : α × ℕ, q.2 < (B q.1 (j q.1)).rank → Y q = (ℓ q.1).blockVarsN (j q.1) := by
    intro q hq
    have hcard := (B q.1 (j q.1)).rank_le_card
    have : 0 < (vs q.1).length := by rw [← hvs, List.length_map, length_enum]; omega
    simp [Y, this]
  let ρ' : α × ℕ → (ℕ → Bool) → ℕ → Option Bool := fun q a' w =>
    if w < (ℓ q.1).2.length ∧ (ℓ q.1).2.getD w 0 = j q.1 then some (a' w) else none
  have hρ : ∀ q : α × ℕ, ∀ (a' : ℕ → Bool) (w : Fin (ℓ q.1).2.length),
      (if (ℓ q.1).blk (hℓ q.1) w = ⟨j q.1, hj q.1⟩ then some ((a' ∘ Fin.val) w) else none) =
        ρ' q a' w := fun q a' w => by
    have hg : (ℓ q.1).2.getD w 0 = (ℓ q.1).2[w.1] := by simp [List.getD_eq_getElem?_getD]
    have e : ((ℓ q.1).blk (hℓ q.1) w = ⟨j q.1, hj q.1⟩) ↔ (ℓ q.1).2[w.1] = j q.1 := by
      simp [LView.blk, Fin.ext_iff]
    simp only [ρ', hg, w.2, true_and]
    by_cases hw : (ℓ q.1).2[w.1] = j q.1
    · simp [hw, e.2 hw]
    · simp [hw, mt e.1 hw]
  let r : α × ℕ → List Bool → PView := fun q bs => (List.range (ℓ q.1).2.length).map fun w =>
    (decide ((ℓ q.1).2.getD w 0 = j q.1), Literals.assignOfLits (Y q) bs w)
  have hYp : PolyTime Y := by simp only [Y]; fun_prop
  have hr : PolyTime fun q : (α × ℕ) × List Bool => r q.1 q.2 := by
    have := polyTime_assignOfLits (Y := fun q : ((α × ℕ) × List Bool) × ℕ => Y q.1.1)
      (bs := fun q => q.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
    simp only [r]
    fun_prop
  have hρr : ∀ q bs w, ρ' q (Literals.assignOfLits (Y q) bs) w = (r q bs).get w := by
    intro q bs w
    by_cases hw : w < (ℓ q.1).2.length
    · simp [ρ', r, PView.get, hw, List.getD_eq_getElem?_getD]
    · have hn : (r q bs)[w]? = none := List.getElem?_eq_none (by simpa [r] using hw)
      simp [ρ', PView.get, hw, List.getD_eq_getElem?_getD, hn]
  let N : α × ℕ → ℕ := fun q => max 1 (((vs q.1).getD 0 (0, [])).2.getD (j q.1) []).length
  have hN : PolyTime N := by simp only [N]; fun_prop
  have hXN : ∀ q, 2 ^ (Y q).length ≤ N q := by
    intro q
    by_cases h0 : 0 < (vs q.1).length
    · have hpos : 0 < (enum (ι q.1)).length := by rw [← hvs, List.length_map] at h0; exact h0
      have h0' : (enum (ι q.1))[0]? = some (enum (ι q.1))[0] := List.getElem?_eq_getElem hpos
      have hview := view_eq_getD (0, []) (hvs q.1) h0'
      have hT := ((hv q.1 (enum (ι q.1))[0]).2 ⟨j q.1, hj q.1⟩).1
      simp only at hT
      simp only [Y, N, h0, ite_true, ← hview, hT]
      exact le_max_right _ _
    · simp [Y, N, h0]
  -- the families at a column given by its position
  have hgk : PolyTime fun q : α × ℕ => ofExpr (if h : q.2 < (B q.1 (j q.1)).rank then
      ((G q.1).toExpr.restrict (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1)) (j q.1)
        ((B q.1 (j q.1)).pre ⟨q.2, h⟩))).rename Fin.val else .const 0) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (j q.1)).1.length then
        restrictN 3 (prefixPView (ℓ q.1) (j q.1) ((p q.1 (j q.1)).1.getD q.2 [])) (gE q.1)
        else FExpr.const 0 by fun_prop).congr fun q => ?_
    by_cases h : q.2 < (B q.1 (j q.1)).rank
    · have h' : q.2 < (p q.1 (j q.1)).1.length := by rwa [← hr₀]
      simp only [h, h', dite_true, ite_true]
      rw [ofExpr_rename, img_restrict_prefix, (hp _ _).pre_row, hgE]
    · have h' : ¬ q.2 < (p q.1 (j q.1)).1.length := by rwa [← hr₀]
      simp only [h, h', dite_false, ite_false]
      rfl
  have hgy : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (posF (enum (Fin (B q.1.1 (j q.1.1 + 1)).rank))
      (fun h => ((G q.1.1).toExpr.restrict (Layout.prefixAssign ((ℓ q.1.1).blk (hℓ q.1.1))
        (j q.1.1 + 1) ((B q.1.1 (j q.1.1 + 1)).pre h))).rename Fin.val) (.const 0) q.2) := by
    refine (show PolyTime fun q : (α × ℕ) × ℕ => if q.2 < (p q.1.1 (j q.1.1 + 1)).1.length then
        restrictN 3 (prefixPView (ℓ q.1.1) (j q.1.1 + 1)
          ((p q.1.1 (j q.1.1 + 1)).1.getD q.2 [])) (gE q.1.1) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => restrictN 3 (prefixPView (ℓ q.1.1) (j q.1.1 + 1)
        ((p q.1.1 (j q.1.1 + 1)).1.getD a [])) (gE q.1.1))
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, img_restrict_prefix, (hp _ _).pre_row, hgE]),
      List.length_finRange, hrank]
    rfl
  have hE : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (posF (enum (Fin (B q.1.1 (j q.1.1 + 1)).rank))
      (fun h => if hk : q.1.2 < (B q.1.1 (j q.1.1)).rank then
        ((F q.1.1).transTab (hj q.1.1) (B q.1.1 (j q.1.1)) (B q.1.1 (j q.1.1 + 1)) ⟨q.1.2, hk⟩
          h).rename Fin.val else .const 0) (.const 0) q.2) := by
    have htv' := PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) htvp
      (by fun_prop)
    refine (show PolyTime fun q : (α × ℕ) × ℕ => if q.2 < (p q.1.1 (j q.1.1 + 1)).1.length then
        (if q.1.2 < (p q.1.1 (j q.1.1)).1.length then
          FExpr.tab ((ℓ q.1.1).blockVarsN (j q.1.1)) (tv q.1.1 q.1.2 q.2) else FExpr.const 0)
        else FExpr.const 0 by fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => if q.1.2 < (p q.1.1 (j q.1.1)).1.length then
        FExpr.tab ((ℓ q.1.1).blockVarsN (j q.1.1)) (tv q.1.1 q.1.2 a) else FExpr.const 0)
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk, ← hr₀]
        split_ifs with hk
        · rw [ofExpr_rename, img_transTab _ (hj _) _ _ _ _ (htv _ _ _).1 (htv _ _ _).2]
        · rfl), List.length_finRange, hrank]
    rfl
  have he : PolyTime fun q : ((α × ℕ) × List Bool) × ℕ =>
      posF (enum (Fin (B q.1.1.1 (j q.1.1.1 + 1)).rank))
        (fun h => if hk : q.1.1.2 < (B q.1.1.1 (j q.1.1.1)).rank then
          ((B q.1.1.1 (j q.1.1.1 + 1)).inv * (Matrix.diagonal ((F q.1.1.1).diag (j q.1.1.1)
            (Literals.assignOfLits (Y q.1.1) q.1.2 ∘ Fin.val)) * (B q.1.1.1 (j q.1.1.1)).mat)) h
              ⟨q.1.1.2, hk⟩ else 0) 0 q.2 := by
    have hA := polyTime_assignOfLits
      (Y := fun q : (((α × ℕ) × List Bool) × ℕ) × ℕ => Y q.1.1.1)
      (bs := fun q => q.1.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
    have htv' := PolyTime.comp
      (g := fun q : ((α × ℕ) × List Bool) × ℕ => (q.1.1.1, q.1.1.2, q.2)) htvp (by fun_prop)
    refine (show PolyTime fun q : ((α × ℕ) × List Bool) × ℕ =>
        if q.2 < (p q.1.1.1 (j q.1.1.1 + 1)).1.length then
          (if q.1.1.2 < (p q.1.1.1 (j q.1.1.1)).1.length then
            tabAt ((ℓ q.1.1.1).blockVarsN (j q.1.1.1)).length (tv q.1.1.1 q.1.1.2 q.2)
              (((ℓ q.1.1.1).blockVarsN (j q.1.1.1)).map (Literals.assignOfLits (Y q.1.1) q.1.2))
          else 0)
        else 0 by fun_prop).congr fun q => ?_
    rw [enum_fin, posF_eq_ite (G := fun a =>
        if q.1.1.2 < (p q.1.1.1 (j q.1.1.1)).1.length then
          tabAt ((ℓ q.1.1.1).blockVarsN (j q.1.1.1)).length (tv q.1.1.1 q.1.1.2 a)
            (((ℓ q.1.1.1).blockVarsN (j q.1.1.1)).map (Literals.assignOfLits (Y q.1.1) q.1.2))
        else 0)
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk, ← hr₀]
        split_ifs with hk
        · rw [(htv q.1.1.1 _ _).2, ← List.map_map, hXs]
          refine (tabAt_eq (htv q.1.1.1 _ _).1 ?_).symm
          simp
        · rfl), List.length_finRange, hrank]
  have hπ : PolyTime fun q : (α × ℕ) × List Bool =>
      (if hk : q.1.2 < (B q.1.1 (j q.1.1)).rank then
        (P.twoTest.gen (F q.1.1) (G q.1.1) (B q.1.1) (Bd q.1.1) (j q.1.1) ⟨q.1.2, hk⟩
          (Literals.assignOfLits (Y q.1) q.2 ∘ Fin.val)).map (FStep.map Fin.val) else []) := by
    refine htest.congr fun q => ?_
    simp only [posF, enum_fin, List.length_finRange, List.getElem_finRange, Fin.cast_mk]
    by_cases hk : q.1.2 < (B q.1.1 (j q.1.1)).rank
    · simp only [hk, dite_true, hY q.1 hk]
    · simp only [hk, dite_false]
  have hTC := Lin.L.twoTransCases.gen_polyTime 3 (α := α × ℕ)
    (Xs := fun q => Y q) (Y := Y)
    (l := fun q => List.range (enum (Fin (B q.1 (j q.1 + 1)).rank)).length)
    (Δ' := fun q => (B q.1 (j q.1 + 1)).den)
    (gk := fun q => if h : q.2 < (B q.1 (j q.1)).rank then
      ((G q.1).toExpr.restrict (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1)) (j q.1)
        ((B q.1 (j q.1)).pre ⟨q.2, h⟩))).rename Fin.val else .const 0)
    (ρ := ρ') (r := r)
    (gy := fun q => posF (enum (Fin (B q.1 (j q.1 + 1)).rank))
      (fun h => ((G q.1).toExpr.restrict (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1))
        (j q.1 + 1) ((B q.1 (j q.1 + 1)).pre h))).rename Fin.val) (.const 0))
    (E := fun q => posF (enum (Fin (B q.1 (j q.1 + 1)).rank))
      (fun h => if hk : q.2 < (B q.1 (j q.1)).rank then
        ((F q.1).transTab (hj q.1) (B q.1 (j q.1)) (B q.1 (j q.1 + 1)) ⟨q.2, hk⟩
          h).rename Fin.val else .const 0) (.const 0))
    (e := fun q a' => posF (enum (Fin (B q.1 (j q.1 + 1)).rank))
      (fun h => if hk : q.2 < (B q.1 (j q.1)).rank then
        ((B q.1 (j q.1 + 1)).inv * (Matrix.diagonal ((F q.1).diag (j q.1) (a' ∘ Fin.val)) *
          (B q.1 (j q.1)).mat)) h ⟨q.2, hk⟩ else 0) 0)
    (πt := fun q a' => if hk : q.2 < (B q.1 (j q.1)).rank then
      (P.twoTest.gen (F q.1) (G q.1) (B q.1) (Bd q.1) (j q.1) ⟨q.2, hk⟩
        (a' ∘ Fin.val)).map (FStep.map Fin.val) else []) (N := N)
    hYp hYp (fun q => by
      by_cases h0 : 0 < (vs q.1).length
      · simp [Y, h0, (hnd q.1).dedup]
      · simp [Y, h0])
    ((show PolyTime fun q : α × ℕ => List.range (p q.1 (j q.1 + 1)).1.length by
      fun_prop).congr fun q => by rw [enum_fin, List.length_finRange, hrank])
    ((show PolyTime fun q : α × ℕ => (p q.1 (j q.1 + 1)).2.1 by fun_prop).congr fun q =>
      ((hp q.1 _).2.1).symm)
    hgk (fun q => by
      split_ifs
      · rw [Expr.opDepth_rename, Literals.opDepth_restrict]
        exact (G q.1).opDepth_toExpr_le
      · exact Nat.zero_le _) hgy hE hr hρr he hπ hN hXN
  refine (PolyTime.ite (c := fun q : α × ℕ => q.2 < (p q.1 (j q.1)).1.length)
    (by fun_prop) hTC (PolyTime.const [])).congr fun q => ?_
  simp only [posF, enum_fin, List.length_finRange]
  by_cases hk : q.2 < (B q.1 (j q.1)).rank
  · have hk' : q.2 < (p q.1 (j q.1)).1.length := by rwa [← hr₀]
    simp only [hk, hk', dite_true, ite_true, List.getElem_finRange, Fin.cast_mk, hY q hk]
    unfold P.twoTrans.gen
    rw [Lin.L.twoTransCases_pos Fin.val_injective _ _ _ _ _ (ρ' q) (fun a' w => hρ q a' w), hXs]
    simp only [enum_fin, List.length_finRange]
  · have hk' : ¬ q.2 < (p q.1 (j q.1)).1.length := by rwa [← hr₀]
    simp only [hk, hk', dite_false, ite_false]

open CFB Uniform.Side in
@[blueprint "uni:tl-level-succ-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{two\_level\_succ} is
    polynomial-time} in the layout view of $F$, the views of its terms and prefix bases, the
    image of $[\![G]\!]$ (any layout on the same variables), the level, the lists of values of
    the transition tables and the position of the term $i_0$, given the certificate of the family
    of the transition tests of the level. -/)]
theorem P.levelSucc.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {κ : α → Type}
    [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)] [∀ x, DecidableEq (κ x)]
    {G : (x : α) → BlockProduct (blk' x) (κ x)}
    {gE : α → FExpr ℕ} (hgE : ∀ x, (ofExpr (G x).toExpr).map Fin.val = gE x)
    {Bd : (x : α) → (j : ℕ) → (k : Fin (B x j).rank) → (y : Fin (ℓ x).2.length → Bool) →
      (j' : ℕ) → ((F x).transDiff (B x j) (B x (j + 1)) (G x) k y).PrefixBasis j'}
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1) {tv : α → ℕ → ℕ → List ℤ}
    (htv : ∀ x (k : Fin (B x (j x)).rank) (h : Fin (B x (j x + 1)).rank),
      (tv x k h).length = 2 ^ ((ℓ x).blockVarsN (j x)).length ∧
      ∀ σ : Fin (ℓ x).2.length → Bool,
        ((B x (j x + 1)).inv * (Matrix.diagonal ((F x).diag (j x) σ) * (B x (j x)).mat)) h k =
          tabFun ((ℓ x).blockVarsN (j x)).length (tv x k h)
            ((Layout.blockVars ((ℓ x).blk (hℓ x)) ⟨j x, hj x⟩).map σ))
    {i₀ : (x : α) → ι x} {i0N : α → ℕ} (hi₀ : ∀ x, (enum (ι x))[i0N x]? = some (i₀ x))
    (htest : PolyTime fun q : (α × ℕ) × List Bool => posF (enum (Fin (B q.1.1 (j q.1.1)).rank))
      (fun k => (P.twoTest.gen (F q.1.1) (G q.1.1) (B q.1.1) (Bd q.1.1) (j q.1.1) k
        (Literals.assignOfLits ((ℓ q.1.1).blockVarsN (j q.1.1)) q.2 ∘ Fin.val)).map
          (FStep.map Fin.val)) [] q.1.2)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hgEp : PolyTime gE) (hjp : PolyTime j)
    (htvp : PolyTime fun q : α × ℕ × ℕ => tv q.1 q.2.1 q.2.2) (hi0p : PolyTime i0N) :
    PolyTime fun x => (P.levelSucc.gen (F x) (G x) (B x) (Bd x) (j x) (hj x) (i₀ x)).map
      (FStep.map Fin.val) := by
  have htvI : ∀ x (k : Fin (B x (j x)).rank) (h : Fin (B x (j x + 1)).rank),
      (ofExpr ((F x).transTab (hj x) (B x (j x)) (B x (j x + 1)) k h)).map Fin.val =
        .tab ((ℓ x).blockVarsN (j x)) (tv x k h) := fun x k h =>
    img_transTab _ (hj x) _ _ _ _ (htv x k h).1 (htv x k h).2
  have hπT := P.twoTrans.gen_polyTime_pos hℓ hv hvs hp hgE (Bd := Bd) hj htv htest hℓp hvsp hpp
    hgEp hjp htvp
  have hπC := P.twoCoord.gen_polyTime_pos hℓ hv hvs hp hj htvI hi₀ hℓp hvsp hpp hjp htvp hi0p
  have hr : ∀ x d, (B x (j x + d)).rank = (p x (j x + d)).1.length := fun x d =>
    (hp x _).rank_eq
  have hl : ∀ d : ℕ, PolyTime fun x => List.range (enum (Fin (B x (j x + d)).rank)).length :=
    fun d => (show PolyTime fun x => List.range (p x (j x + d)).1.length by
      have := PolyTime.comp (g := fun x => (x, j x + d)) hpp (by fun_prop)
      fun_prop).congr fun x => by rw [enum_fin, List.length_finRange, hr]
  have hΔ : ∀ d : ℕ, PolyTime fun x => (B x (j x + d)).den := fun d =>
    (show PolyTime fun x => (p x (j x + d)).2.1 by
      have := PolyTime.comp (g := fun x => (x, j x + d)) hpp (by fun_prop)
      fun_prop).congr fun x => ((hp x _).2.1).symm
  have hg : PolyTime fun x => ofExpr ((G x).toExpr.rename Fin.val) :=
    hgEp.congr fun x => by rw [ofExpr_rename, hgE]
  have hC : ∀ d : ℕ, PolyTime fun q : α × ℕ => ofExpr (posF (enum (Fin (B q.1 (j q.1 + d)).rank))
      (fun k => ((F q.1).coordExpr (B q.1 (j q.1 + d)) k).rename Fin.val) (.const 0) q.2) :=
    fun d => by
    have := PolyTime.comp (g := fun q : α × ℕ => (q.1, j q.1 + d)) hpp (by fun_prop)
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (j q.1 + d)).1.length then
        coordOf (ℓ q.1) (j q.1 + d) ((p q.1 (j q.1 + d)).2.2.1.getD q.2 []) (vs q.1)
        else FExpr.const 0 by fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => coordOf (ℓ q.1) (j q.1 + d) ((p q.1 (j q.1 + d)).2.2.1.getD a []) (vs q.1))
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, img_coordExpr (hv q.1) (hp q.1 _), hvs]), List.length_finRange, hr]
    rfl
  have hgr : ∀ d : ℕ, PolyTime fun q : α × ℕ => ofExpr (posF (enum (Fin (B q.1 (j q.1 + d)).rank))
      (fun k => ((G q.1).toExpr.restrict (Layout.prefixAssign ((ℓ q.1).blk (hℓ q.1)) (j q.1 + d)
        ((B q.1 (j q.1 + d)).pre k))).rename Fin.val) (.const 0) q.2) := fun d => by
    have := PolyTime.comp (g := fun q : α × ℕ => (q.1, j q.1 + d)) hpp (by fun_prop)
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (j q.1 + d)).1.length then
        restrictN 3 (prefixPView (ℓ q.1) (j q.1 + d) ((p q.1 (j q.1 + d)).1.getD q.2 []))
          (gE q.1) else FExpr.const 0 by fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, enum_fin, posF_eq_ite
      (G := fun a => restrictN 3 (prefixPView (ℓ q.1) (j q.1 + d)
        ((p q.1 (j q.1 + d)).1.getD a [])) (gE q.1))
      (fun a ha => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, img_restrict_prefix, (hp _ _).pre_row, hgE]), List.length_finRange,
      hr]
    rfl
  have hE : PolyTime fun q : α × ℕ × ℕ => ofExpr (posF2' (enum (Fin (B q.1 (j q.1)).rank))
      (enum (Fin (B q.1 (j q.1 + 1)).rank))
      (fun k h => ((F q.1).transTab (hj q.1) (B q.1 (j q.1)) (B q.1 (j q.1 + 1)) k h).rename
        Fin.val) (.const 0) q.2.1 q.2.2) := by
    have h0 := PolyTime.comp (g := fun q : α × ℕ × ℕ => (q.1, j q.1)) hpp (by fun_prop)
    have h1 := PolyTime.comp (g := fun q : α × ℕ × ℕ => (q.1, j q.1 + 1)) hpp (by fun_prop)
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (p q.1 (j q.1)).1.length then
        (if q.2.2 < (p q.1 (j q.1 + 1)).1.length then
          FExpr.tab ((ℓ q.1).blockVarsN (j q.1)) (tv q.1 q.2.1 q.2.2) else FExpr.const 0)
        else FExpr.const 0 by fun_prop).congr fun q => ?_
    have e : ofExpr (posF2' (enum (Fin (B q.1 (j q.1)).rank))
        (enum (Fin (B q.1 (j q.1 + 1)).rank))
        (fun k h => ((F q.1).transTab (hj q.1) (B q.1 (j q.1)) (B q.1 (j q.1 + 1)) k h).rename
          Fin.val) (.const 0) q.2.1 q.2.2) =
        posF2' (enum (Fin (B q.1 (j q.1)).rank)) (enum (Fin (B q.1 (j q.1 + 1)).rank))
          (fun k h => ofExpr (((F q.1).transTab (hj q.1) (B q.1 (j q.1)) (B q.1 (j q.1 + 1))
            k h).rename Fin.val)) (ofExpr (.const 0)) q.2.1 q.2.2 := by
      unfold posF2'
      split_ifs <;> rfl
    rw [e, enum_fin, enum_fin, posF2'_eq_ite
      (G := fun a b => FExpr.tab ((ℓ q.1).blockVarsN (j q.1)) (tv q.1 a b))
      (fun a b ha hb => by
        simp only [List.getElem_finRange, Fin.cast_mk]
        rw [ofExpr_rename, htvI]), List.length_finRange, List.length_finRange,
      (hp q.1 (j q.1)).rank_eq, (hp q.1 (j q.1 + 1)).rank_eq]
    rfl
  have hC₀ := hC 0
  have hgr₀ := hgr 0
  simp only [Nat.add_zero] at hC₀ hgr₀
  have hl₀ := hl 0
  have hΔ₀ := hΔ 0
  simp only [Nat.add_zero] at hl₀ hΔ₀
  refine (Lin.L.twoStep.gen_polyTime (W := ℕ)
    (Cx := fun x => posF (enum (Fin (B x (j x)).rank))
      (fun k => ((F x).coordExpr (B x (j x)) k).rename Fin.val) (.const 0))
    (gx := fun x => posF (enum (Fin (B x (j x)).rank))
      (fun k => ((G x).toExpr.restrict (Layout.prefixAssign ((ℓ x).blk (hℓ x)) (j x)
        ((B x (j x)).pre k))).rename Fin.val) (.const 0))
    (Cy := fun x => posF (enum (Fin (B x (j x + 1)).rank))
      (fun k => ((F x).coordExpr (B x (j x + 1)) k).rename Fin.val) (.const 0))
    (gy := fun x => posF (enum (Fin (B x (j x + 1)).rank))
      (fun k => ((G x).toExpr.restrict (Layout.prefixAssign ((ℓ x).blk (hℓ x)) (j x + 1)
        ((B x (j x + 1)).pre k))).rename Fin.val) (.const 0))
    (E := fun x => posF2' (enum (Fin (B x (j x)).rank)) (enum (Fin (B x (j x + 1)).rank))
      (fun k h => ((F x).transTab (hj x) (B x (j x)) (B x (j x + 1)) k h).rename Fin.val)
      (.const 0))
    (πT := fun x => posF (enum (Fin (B x (j x)).rank))
      (fun k => (P.twoTrans.gen (F x) (G x) (B x) (Bd x) (j x) (hj x) k).map
        (FStep.map Fin.val)) [])
    (πC := fun x => posF (enum (Fin (B x (j x + 1)).rank))
      (fun h => (P.twoCoord.gen (F x) (B x) (j x) (hj x) (i₀ x) h).map (FStep.map Fin.val)) [])
    hl₀ (hl 1) hΔ₀ (hΔ 1) hg hC₀ hgr₀ (hC 1) (hgr 1) hE hπT hπC).congr fun x => ?_
  unfold P.levelSucc.gen
  rw [Lin.L.twoStep_pos Fin.val_injective]

end CertsG

end BlockProduct

end TC0SubExp
