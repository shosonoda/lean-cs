import TC0SubExp.Uniform.Cert.TwoLayout
import TC0SubExp.Uniform.Cert.TwoLayoutRepCertC

/-!
# The end certificate of the two-layout certificate (`thm:two`) (stage U5, parts H)

The certificates of the levels at the computed prefix bases of the three families (of `F`, of
`G`, of the difference representations of the transition tests), the levels together, the main
and the empty case, and the end certificate of `two_layout_cert`: for a representation `F` in the
layout of a view with terms of views and a representation `G` in a second layout of the same
numbered variables (with a layout view along `Fin.val` and terms of views over `Fin m`), the
erased generator is a polynomial-time function of the views alone. Then its form for
representations over any variable type (`_at`, `_at_back`) and the realized statement in that
form (`LRealizes.two_layout_cert_at`).

* **Families over the levels.** The step of a level `j` needs `j < L`; a family over all
  `(x, j)` is a total function only through a test, and the certificate of the step needs a
  valid level for every input. The inputs with `j ≥ L` are sent to a fixed small instance (one
  block, no variable, one term), bundled with the data and the facts that the certificates read
  (`TLLevel`): the family is the step at the bundle `if j < L then (data of x, level j) else
  dummy`, read only where `j < L`.
* **The empty case** is a test on the length of the view of the terms of `F`; the main branch
  is certified at the bundle `if 0 < |t| then (data of x, first term) else dummy` (`TLData`).
-/

namespace TC0SubExp

namespace BlockProduct

open Certified Cert CertFO CFB Uniform.Side

section Computed

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

/-- The computed family of prefix bases of the difference representations. -/
@[blueprint "uni:tlk-bd-of"
  (statement := /-- The computed family of prefix bases of the difference representations of
    the transition tests: $B^d_{j,k,y}=\mathrm{prefixBasisOf}(F.\mathrm{transDiff}(B_j,B_{j+1},
    G,k,y))$ for $B=\mathrm{prefixBasisOf}(F)$. -/)]
noncomputable def bdOf {X : Type} [Fintype X] [FinEnum X] [DecidableEq X] {L L' : ℕ}
    {blk : X → Fin L} {blk' : X → Fin L'} {ι κ : Type} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    [Fintype κ] [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk' κ) :
    (j : ℕ) → (k : Fin (prefixBasisOf F j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (prefixBasisOf F j) (prefixBasisOf F (j + 1)) G k y).PrefixBasis j' :=
  fun j k y => prefixBasisOf (F.transDiff (prefixBasisOf F j) (prefixBasisOf F (j + 1)) G k y)

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] [HasCode α] in
@[blueprint "uni:tlk-img-to-expr-g"
  (statement := /-- The image of $[\![G]\!]$ for a representation $G$ of $\{0,\dots,n-1\}$ in a
    layout with a layout view along $\mathrm{val}$ and terms with views over
    $\{0,\dots,m-1\}$. -/)]
theorem img_toExpr_g {n L' : ℕ} {blk' : Fin n → Fin L'} {ℓG : LView}
    (hL : LayoutIs blk' Fin.val ℓG) {m : ℕ} {G : BlockProduct blk' (Fin m)}
    {w : ℕ → ℤ × List (List ℤ)} (hw : ∀ i : Fin m, TermIsAt blk' ℓG G i (w i)) :
    (ofExpr G.toExpr).map Fin.val = toF ℓG ((List.range m).map w) :=
  img_toExpr_termIsAt' hL hw (by rw [enum_fin, ← map_val_finRange, List.map_map]; rfl)

@[blueprint "uni:tlk-level-succ-gen-poly-time-comp"
  (statement := /-- \textbf{The erased step of a level at the computed prefix bases is
    polynomial-time} in the layout view of $F$, the views of its terms, the level, the position
    of a term $i_0$, and the layout view and the views of the terms of $G$. -/)]
theorem P.levelSucc.gen_polyTime_comp {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    {j : α → ℕ} (hj : ∀ x, j x < (ℓ x).1)
    {i₀ : (x : α) → ι x} {i0N : α → ℕ} (hi₀ : ∀ x, (enum (ι x))[i0N x]? = some (i₀ x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hmp : PolyTime m)
    (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) (hjp : PolyTime j) (hi0p : PolyTime i0N) :
    PolyTime fun x => (P.levelSucc.gen (F x) (G x) (prefixBasisOf (F x)) (bdOf (F x) (G x))
      (j x) (hj x) (i₀ x)).map (FStep.map Fin.val) := by
  have hpp := pbView_family_polyTime hℓp hvsp
  have hp := fun x j => pbIs_pbView_of_views (hv x) (hvs x) j
  have htv := transVals_family_spec hℓ hv hvs hj
  have htvp := transVals_family_polyTime hℓp hvsp hjp
  have htest := P.twoTest.gen_polyTime_family hℓ hp hLG hw hj htv hℓp hpp hℓGp hmp hwp hjp htvp
  have hgEp : PolyTime fun x => toF (ℓG x) ((List.range (m x)).map (w x)) := by
    have := polyTime_fst (β := ℕ) hmp
    fun_prop
  exact P.levelSucc.gen_polyTime hℓ hv hvs hp (fun x => img_toExpr_g (hLG x) (hw x))
    (Bd := fun x => bdOf (F x) (G x)) hj htv hi₀ htest hℓp hvsp hpp hgEp hjp htvp hi0p

@[blueprint "uni:tlk-level-zero-gen-poly-time-comp"
  (statement := /-- The erased level $0$ at the computed prefix bases is polynomial-time in the
    layout view of $F$, the views of its terms, and the layout view and the views of the terms
    of $G$. -/)]
theorem P.levelZero.gen_polyTime_comp {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hmp : PolyTime m)
    (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) :
    PolyTime fun x => (P.levelZero.gen (F x) (G x) (prefixBasisOf (F x))).map
      (FStep.map Fin.val) := by
  have hgEp : PolyTime fun x => toF (ℓG x) ((List.range (m x)).map (w x)) := by
    have := polyTime_fst (β := ℕ) hmp
    fun_prop
  exact P.levelZero.gen_polyTime hℓ hv hvs (fun x j => pbIs_pbView_of_views (hv x) (hvs x) j)
    (fun x => img_toExpr_g (hLG x) (hw x)) hℓp hvsp (pbView_family_polyTime hℓp hvsp) hgEp

@[blueprint "uni:tlk-level-last-gen-poly-time-comp"
  (statement := /-- The erased last level at the computed prefix bases is polynomial-time in the
    layout view of $F$, the views of its terms, the position of a term $i_0$, and the layout
    view and the views of the terms of $G$. -/)]
theorem P.levelLast.gen_polyTime_comp {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    {i₀ : (x : α) → ι x} {i0N : α → ℕ} (hi₀ : ∀ x, (enum (ι x))[i0N x]? = some (i₀ x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hmp : PolyTime m)
    (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) (hi0p : PolyTime i0N) :
    PolyTime fun x => (P.levelLast.gen (F x) (G x) (prefixBasisOf (F x))).map
      (FStep.map Fin.val) :=
  P.levelLast.gen_polyTime hℓ hv hvs (fun x j => pbIs_pbView_of_views (hv x) (hvs x) j) hLG hw
    hi₀ hℓp hvsp (pbView_family_polyTime hℓp hvsp) hℓGp hmp hwp hi0p

end Computed

/-! ### Bundles of the data of an instance, with a small dummy instance -/

/-- The data of an instance of the two-layout certificate that the certificates read, with
their facts: the layout view and the terms of `F` with their views, the second layout of `G`
with its view and the views of its terms over `Fin m`, and a term `i₀` with its position. -/
@[blueprint "uni:tlk-tl-data"
  (statement := /-- A bundle of the data of an instance of the two-layout certificate with the
    facts that its certificates read (views of the terms, the layout view of the second layout,
    a term with its position). -/)]
structure TLData : Type 1 where
  /-- The layout view of `F`. -/
  ℓ : LView
  hℓ : ℓ.OK
  /-- The index type of `F`. -/
  ι : Type
  [fι : Fintype ι]
  [eι : FinEnum ι]
  [dι : DecidableEq ι]
  /-- The first representation. -/
  F : BlockProduct (ℓ.blk hℓ) ι
  /-- The views of the terms of `F`. -/
  v : ι → ℤ × List (List ℤ)
  hv : ∀ i, TermIs ℓ hℓ F i (v i)
  /-- The list of the views of the terms of `F`. -/
  vs : TView
  hvs : (enum ι).map v = vs
  /-- The number of blocks of the second layout. -/
  L' : ℕ
  /-- The second layout. -/
  blk' : Fin ℓ.2.length → Fin L'
  /-- The layout view of the second layout. -/
  ℓG : LView
  hLG : LayoutIs blk' Fin.val ℓG
  /-- The number of terms of `G`. -/
  m : ℕ
  /-- The second representation. -/
  G : BlockProduct blk' (Fin m)
  /-- The views of the terms of `G`. -/
  w : ℕ → ℤ × List (List ℤ)
  hw : ∀ i : Fin m, TermIsAt blk' ℓG G i (w i)
  /-- A term of `F`. -/
  i₀ : ι
  /-- The position of `i₀`. -/
  i0N : ℕ
  hi₀ : (enum ι)[i0N]? = some i₀

attribute [instance] TLData.fι TLData.eι TLData.dι

/-- A bundle with a level `j < L`. -/
@[blueprint "uni:tlk-tl-level"
  (statement := /-- A bundle of the data of an instance with a level $j<L$. -/)]
structure TLLevel extends TLData where
  /-- The level. -/
  j : ℕ
  hj : j < ℓ.1

/-- The layout view of the dummy instance: one block, no variable. -/
@[blueprint "uni:tlk-dummy-lview"
  (statement := /-- The layout view $(1,())$: one block and no variable. -/)]
def dummyLView : LView := (1, [])

@[blueprint "uni:tlk-dummy-lview-ok"
  (statement := /-- The layout view $(1,())$ is well formed. -/)]
theorem dummyLView_ok : dummyLView.OK := fun b hb => by simp [dummyLView] at hb

@[blueprint "uni:tlk-dummy-data"
  (statement := /-- The dummy instance: one block, no variable, one term with coefficient $0$
    and the zero table, and a second representation without terms. -/)]
noncomputable def dummyData : TLData where
  ℓ := dummyLView
  hℓ := dummyLView_ok
  ι := Fin 1
  F := ⟨fun _ => 0, fun _ _ _ => 0⟩
  v := fun _ => (0, [[0]])
  hv := fun _ => ⟨rfl, fun j => by
    obtain ⟨j, hj⟩ := j
    have hj0 : j = 0 := by simp [dummyLView] at hj; omega
    subst hj0
    refine ⟨by simp [LView.blockVarsN, dummyLView], fun σ => ?_⟩
    have h0 : ∀ k n : ℕ, (List.take k ([0] : List ℤ)).getD n 0 = 0 := fun k n => by
      cases k <;> cases n <;> simp
    exact (h0 _ _).symm⟩
  vs := [(0, [[0]])]
  hvs := by simp [enum_fin]
  L' := 1
  blk' := dummyLView.blk dummyLView_ok
  ℓG := dummyLView
  hLG := layoutIs_blk _ _
  m := 0
  G := ⟨Fin.elim0, fun i => i.elim0⟩
  w := fun _ => (0, [])
  hw := fun i => i.elim0
  i₀ := 0
  i0N := 0
  hi₀ := by simp [enum_fin]

/-- The dummy instance with the level `0`. -/
@[blueprint "uni:tlk-dummy-level"
  (statement := /-- The dummy instance with the level $0<1$. -/)]
noncomputable def dummyLevel : TLLevel :=
  { dummyData with j := 0, hj := by simp [dummyData, dummyLView] }

section Families

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[blueprint "uni:tlk-level-family-poly-time"
  (statement := /-- \textbf{The erased steps of all levels are polynomial-time}, as a family over
    $(x,j)$: the step of the level $j$ at the computed prefix bases if $j<L$, the empty list
    otherwise. -/)]
theorem P.levelSucc.gen_polyTime_family {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    {i₀ : (x : α) → ι x} {i0N : α → ℕ} (hi₀ : ∀ x, (enum (ι x))[i0N x]? = some (i₀ x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hmp : PolyTime m)
    (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) (hi0p : PolyTime i0N) :
    PolyTime fun q : α × ℕ => if hj : q.2 < (ℓ q.1).1 then
      (P.levelSucc.gen (F q.1) (G q.1) (prefixBasisOf (F q.1)) (bdOf (F q.1) (G q.1)) q.2 hj
        (i₀ q.1)).map (FStep.map Fin.val) else [] := by
  let D : α × ℕ → TLLevel := fun q => if hj : q.2 < (ℓ q.1).1 then
    { ℓ := ℓ q.1, hℓ := hℓ q.1, ι := ι q.1, F := F q.1, v := v q.1, hv := hv q.1,
      vs := vs q.1, hvs := hvs q.1, L' := L' q.1, blk' := blk' q.1, ℓG := ℓG q.1,
      hLG := hLG q.1, m := m q.1, G := G q.1, w := w q.1, hw := hw q.1, i₀ := i₀ q.1,
      i0N := i0N q.1, hi₀ := hi₀ q.1, j := q.2, hj := hj } else dummyLevel
  have hc : PolyTime fun q : α × ℕ => decide (q.2 < (ℓ q.1).1) := by fun_prop
  have eℓ : ∀ q, (D q).ℓ = if q.2 < (ℓ q.1).1 then ℓ q.1 else dummyLView := fun q => by
    simp only [D]; split <;> rfl
  have evs : ∀ q, (D q).vs = if q.2 < (ℓ q.1).1 then vs q.1 else [(0, [[0]])] := fun q => by
    simp only [D]; split <;> rfl
  have eℓG : ∀ q, (D q).ℓG = if q.2 < (ℓ q.1).1 then ℓG q.1 else dummyLView := fun q => by
    simp only [D]; split <;> rfl
  have em : ∀ q, (D q).m = if q.2 < (ℓ q.1).1 then m q.1 else 0 := fun q => by
    simp only [D]; split <;> rfl
  have ew : ∀ q : (α × ℕ) × ℕ, (D q.1).w q.2 =
      if q.1.2 < (ℓ q.1.1).1 then w q.1.1 q.2 else (0, []) := fun q => by
    simp only [D]; split <;> rfl
  have ej : ∀ q, (D q).j = if q.2 < (ℓ q.1).1 then q.2 else 0 := fun q => by
    simp only [D]; split <;> rfl
  have ei : ∀ q, (D q).i0N = if q.2 < (ℓ q.1).1 then i0N q.1 else 0 := fun q => by
    simp only [D]; split <;> rfl
  have hw₂ : PolyTime fun q : (α × ℕ) × ℕ => w q.1.1 q.2 :=
    hwp.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
  have hc₂ : PolyTime fun q : (α × ℕ) × ℕ => decide (q.1.2 < (ℓ q.1.1).1) := by fun_prop
  have hS := P.levelSucc.gen_polyTime_comp (α := α × ℕ) (fun q => (D q).hℓ)
    (F := fun q => (D q).F) (fun q => (D q).hv) (fun q => (D q).hvs) (fun q => (D q).hLG)
    (G := fun q => (D q).G) (fun q => (D q).hw) (fun q => (D q).hj) (fun q => (D q).hi₀)
    ((show PolyTime fun q : α × ℕ => if q.2 < (ℓ q.1).1 then ℓ q.1 else dummyLView by
      fun_prop).congr fun q => (eℓ q).symm)
    ((show PolyTime fun q : α × ℕ => if q.2 < (ℓ q.1).1 then vs q.1 else [(0, [[0]])] by
      fun_prop).congr fun q => (evs q).symm)
    ((show PolyTime fun q : α × ℕ => if q.2 < (ℓ q.1).1 then ℓG q.1 else dummyLView by
      fun_prop).congr fun q => (eℓG q).symm)
    ((show PolyTime fun q : α × ℕ => if q.2 < (ℓ q.1).1 then m q.1 else 0 by
      fun_prop).congr fun q => (em q).symm)
    ((show PolyTime fun q : (α × ℕ) × ℕ =>
        if q.1.2 < (ℓ q.1.1).1 then w q.1.1 q.2 else (0, []) by
      fun_prop).congr fun q => (ew q).symm)
    ((show PolyTime fun q : α × ℕ => if q.2 < (ℓ q.1).1 then q.2 else 0 by
      fun_prop).congr fun q => (ej q).symm)
    ((show PolyTime fun q : α × ℕ => if q.2 < (ℓ q.1).1 then i0N q.1 else 0 by
      fun_prop).congr fun q => (ei q).symm)
  refine (PolyTime.ite (c := fun q : α × ℕ => q.2 < (ℓ q.1).1) (by fun_prop) hS
    (PolyTime.const [])).congr fun q => ?_
  by_cases hj : q.2 < (ℓ q.1).1
  · simp only [hj, dite_true, ite_true]
    rw [show D q = _ from dite_eq_left_of_eq_true (eq_true hj)]
  · simp only [hj, dite_false, ite_false]

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] [HasCode α] in
@[blueprint "uni:tlk-two-levels-erase"
  (statement := /-- The erased levels $0,\dots,n$: the erased level $0$, then the erased steps
    of the levels $j<n$ (the empty list for $j\ge L$). -/)]
theorem twoLevels_erase {X : Type} [Fintype X] [FinEnum X] [DecidableEq X] {W : Type}
    {L L' : ℕ} {blk : X → Fin L} {blk' : X → Fin L'} {ι κ : Type} [Fintype ι] [FinEnum ι]
    [DecidableEq ι] [Fintype κ] [FinEnum κ] [DecidableEq κ] (f : X → W)
    (F : BlockProduct blk ι) (G : BlockProduct blk' κ) (B : (j : ℕ) → F.PrefixBasis j)
    (Bd : (j : ℕ) → (k : Fin (B j).rank) → (y : X → Bool) → (j' : ℕ) →
      (F.transDiff (B j) (B (j + 1)) G k y).PrefixBasis j') (i₀ : ι) (n : ℕ) :
    (P.twoLevels.gen F G B Bd i₀ n).map (FStep.map f) =
      (P.levelZero.gen F G B).map (FStep.map f) ++ (List.range n).flatMap fun j =>
        if hj : j < L then (P.levelSucc.gen F G B Bd j hj i₀).map (FStep.map f) else [] := by
  induction n with
  | zero => simp [P.twoLevels.gen]
  | succ n ih =>
    rw [P.twoLevels.gen, List.map_append, ih, List.range_succ, List.flatMap_append,
      List.append_assoc]
    congr 2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split <;> rfl

@[blueprint "uni:tlk-two-main-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{two\_layout\_main} at the computed
    prefix bases is polynomial-time} in the layout view of $F$, the views of its terms, the
    position of a term $i_0$, and the layout view and the views of the terms of $G$: the levels
    $0,\dots,L$ and the last level. -/)]
theorem P.twoMain.gen_polyTime_comp {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    {i₀ : (x : α) → ι x} {i0N : α → ℕ} (hi₀ : ∀ x, (enum (ι x))[i0N x]? = some (i₀ x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hmp : PolyTime m)
    (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) (hi0p : PolyTime i0N) :
    PolyTime fun x => (Certified.P.twoMain.gen (F x) (G x) (prefixBasisOf (F x))
      (bdOf (F x) (G x)) (i₀ x)).map (FStep.map Fin.val) := by
  have h0 := P.levelZero.gen_polyTime_comp hℓ hv hvs hLG hw hℓp hvsp hℓGp hmp hwp
  have hS := P.levelSucc.gen_polyTime_family hℓ hv hvs hLG hw hi₀ hℓp hvsp hℓGp hmp hwp hi0p
  have hl := P.levelLast.gen_polyTime_comp hℓ hv hvs hLG hw hi₀ hℓp hvsp hℓGp hmp hwp hi0p
  obtain ⟨S, hSp, eS⟩ := polyTime_abstract hS
  obtain ⟨Z, hZp, eZ⟩ := polyTime_abstract h0
  obtain ⟨T, hTp, eT⟩ := polyTime_abstract hl
  clear hS h0 hl
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  refine (show PolyTime fun x => (Z x ++ (List.range (ℓ x).1).flatMap fun j => S (x, j)) ++ T x by
    fun_prop).congr fun x => ?_
  unfold Certified.P.twoMain.gen
  rw [List.map_append, twoLevels_erase, eZ, eT]
  congr 2
  exact congrArg (fun g => List.flatMap g (List.range (ℓ x).1)) (funext fun j => (eS (x, j)).symm)

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] [HasCode α] in
@[blueprint "uni:tlk-common-cert-reindex-at"
  (statement := /-- The erased generator of \texttt{common\_cert} at the computed prefix bases of a
    representation of $\{0,\dots,n-1\}$ in a layout with a layout view along $\mathrm{val}$ is
    that of the representation reindexed along the view. -/)]
theorem commonCert_reindexAt {n L' : ℕ} {blk' : Fin n → Fin L'} {ℓG : LView}
    (hL : LayoutIs blk' Fin.val ℓG) {κ : Type} [Fintype κ] [FinEnum κ] [DecidableEq κ]
    (G : BlockProduct blk' κ) :
    (Certified.P.commonCert.gen G (prefixBasisOf G)).map (FStep.map Fin.val) =
      (Certified.P.commonCert.gen (reindexAt hL.ok hL G)
        (prefixBasisOf (reindexAt hL.ok hL G))).map (FStep.map Fin.val) := by
  induction hL using LayoutIs.val_induction with
  | base h hL => rfl

@[blueprint "uni:tlk-two-empty-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{two\_layout\_empty} at the computed
    prefix bases of $G$ is polynomial-time} in the layout view and the views of the terms of
    $G$ (any layout of $\{0,\dots,n-1\}$ with a layout view along $\mathrm{val}$). -/)]
theorem P.twoEmpty.gen_polyTime_comp {n L' : α → ℕ} {blk' : (x : α) → Fin (n x) → Fin (L' x)}
    {ℓG : α → LView} (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    (hℓGp : PolyTime ℓG) (hmp : PolyTime m) (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) :
    PolyTime fun x => (Certified.P.twoEmpty.gen (G x) (prefixBasisOf (G x))).map
      (FStep.map Fin.val) := by
  have hws : PolyTime fun x => (List.range (m x)).map (w x) := by
    have := polyTime_fst (β := ℕ) hmp
    fun_prop
  have hC := CFB.P.commonCert.gen_polyTime_at hLG (v := fun x (i : Fin (m x)) => w x i) hw
    (vs := fun x => (List.range (m x)).map (w x))
    (fun x => by rw [enum_fin, ← map_val_finRange, List.map_map]; rfl) hℓGp hws
  obtain ⟨C, hCp, eC⟩ := polyTime_abstract hC
  clear hC
  have eC' : ∀ x, (Certified.P.commonCert.gen (G x) (prefixBasisOf (G x))).map
      (FStep.map Fin.val) = C x := fun x => (commonCert_reindexAt (hLG x) (G x)).trans (eC x)
  have hsn : ∀ k : ℕ, (Cert.L.sumNil.gen ([] : List (Atom (Fin k)))).map (FStep.map Fin.val) =
      Cert.L.sumNil.gen ([] : List (Atom ℕ)) := fun k => sumNil_erase k
  erase_simp [Certified.P.twoEmpty.gen, eC', hsn, fun x => img_toExpr_g (hLG x) (hw x)]
  clear eC' eC hw
  fun_prop

set_option maxHeartbeats 1000000 in
-- the bundle of the data of every input is a large term
@[blueprint "uni:tlk-two-layout-cert-gen-poly-time-view"
  (statement := /-- \textbf{The end certificate of \texttt{thm:two}.} For a representation $F(x)$
    in the layout of a view $\ell(x)$ with terms of views $v(x,i)$, $(v(x,i))_i=t(x)$, and a
    representation $G(x)$ of the same numbered variables in a second layout with a layout view
    $\ell_G(x)$ along $\mathrm{val}$ and terms over $\{0,\dots,m(x)-1\}$ of views $w(x,i)$:
    the erased generator of \texttt{two\_layout\_cert} at the computed prefix bases of $F$, of
    $G$ and of the difference representations is a polynomial-time function of
    $(\ell(x),t(x),\ell_G(x),m(x),w(x,\cdot))$. No hypothesis about a prefix basis is left; the
    number of terms and the ranks may be zero. -/)]
theorem P.twoLayoutCert.gen_polyTime_view {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {L' : α → ℕ} {blk' : (x : α) → Fin (ℓ x).2.length → Fin (L' x)} {ℓG : α → LView}
    (hLG : ∀ x, LayoutIs (blk' x) Fin.val (ℓG x)) {m : α → ℕ}
    {G : (x : α) → BlockProduct (blk' x) (Fin (m x))} {w : α → ℕ → ℤ × List (List ℤ)}
    (hw : ∀ x (i : Fin (m x)), TermIsAt (blk' x) (ℓG x) (G x) i (w x i))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hmp : PolyTime m)
    (hwp : PolyTime fun q : α × ℕ => w q.1 q.2) :
    PolyTime fun x => (Certified.P.twoLayoutCert.gen (F x) (G x) (prefixBasisOf (F x))
      (prefixBasisOf (G x)) (bdOf (F x) (G x))).map (FStep.map Fin.val) := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  let E : α → TLData := fun x => if h : 0 < (vs x).length then
    { ℓ := ℓ x, hℓ := hℓ x, ι := ι x, F := F x, v := v x, hv := hv x, vs := vs x,
      hvs := hvs x, L' := L' x, blk' := blk' x, ℓG := ℓG x, hLG := hLG x, m := m x, G := G x,
      w := w x, hw := hw x, i₀ := (enum (ι x))[0]'(by rw [hlen]; exact h), i0N := 0,
      hi₀ := List.getElem?_eq_getElem _ } else dummyData
  have eℓ : ∀ x, (E x).ℓ = if 0 < (vs x).length then ℓ x else dummyLView := fun x => by
    simp only [E]; split <;> rfl
  have evs : ∀ x, (E x).vs = if 0 < (vs x).length then vs x else [(0, [[0]])] := fun x => by
    simp only [E]; split <;> rfl
  have eℓG : ∀ x, (E x).ℓG = if 0 < (vs x).length then ℓG x else dummyLView := fun x => by
    simp only [E]; split <;> rfl
  have em : ∀ x, (E x).m = if 0 < (vs x).length then m x else 0 := fun x => by
    simp only [E]; split <;> rfl
  have ew : ∀ q : α × ℕ, (E q.1).w q.2 =
      if 0 < (vs q.1).length then w q.1 q.2 else (0, []) := fun q => by
    simp only [E]; split <;> rfl
  have ei : ∀ x, (E x).i0N = 0 := fun x => by
    simp only [E]; split <;> rfl
  have hM := P.twoMain.gen_polyTime_comp (α := α) (fun x => (E x).hℓ)
    (F := fun x => (E x).F) (fun x => (E x).hv) (fun x => (E x).hvs) (fun x => (E x).hLG)
    (G := fun x => (E x).G) (fun x => (E x).hw) (fun x => (E x).hi₀)
    ((show PolyTime fun x => if 0 < (vs x).length then ℓ x else dummyLView by
      fun_prop).congr fun x => (eℓ x).symm)
    ((show PolyTime fun x => if 0 < (vs x).length then vs x else [(0, [[0]])] by
      fun_prop).congr fun x => (evs x).symm)
    ((show PolyTime fun x => if 0 < (vs x).length then ℓG x else dummyLView by
      fun_prop).congr fun x => (eℓG x).symm)
    ((show PolyTime fun x => if 0 < (vs x).length then m x else 0 by
      fun_prop).congr fun x => (em x).symm)
    ((show PolyTime fun q : α × ℕ => if 0 < (vs q.1).length then w q.1 q.2 else (0, []) by
      fun_prop).congr fun q => (ew q).symm)
    ((PolyTime.const 0).congr fun x => (ei x).symm)
  have hE := P.twoEmpty.gen_polyTime_comp hLG hw hℓGp hmp hwp
  refine (PolyTime.ite (c := fun x => 0 < (vs x).length) (by fun_prop) hM hE).congr
    fun x => ?_
  unfold Certified.P.twoLayoutCert.gen
  by_cases h : 0 < (vs x).length
  · have he : ¬ enum (ι x) = [] := fun he => by
      have := hlen x
      rw [he] at this
      simp at this
      omega
    simp only [h, ite_true, he, dite_false]
    rw [show E x = _ from dite_eq_left_of_eq_true (eq_true h), List.head_eq_getElem]
  · have he : enum (ι x) = [] := List.eq_nil_of_length_eq_zero (by rw [hlen]; omega)
    simp only [h, ite_false, he, dite_true]

end Families

/-! ### A representation over any variable type and any index type, moved to `Fin` types -/

section TermsFin

variable {X : Type} {L : ℕ} {blk : X → Fin L} {κ : Type} [FinEnum κ]

/-- The terms of a representation reindexed by their positions in the enumeration. -/
@[blueprint "uni:tlk-terms-fin"
  (statement := /-- The representation with the terms of $H$ indexed by their positions in the
    enumeration of the index type: the term $i$ is the term $\mathrm{enum}_i$ of $H$. -/)]
def termsFin (H : BlockProduct blk κ) : BlockProduct blk (Fin (enum κ).length) where
  coeff i := H.coeff (enum κ)[i]
  tab i := H.tab (enum κ)[i]

@[blueprint "uni:tlk-term-is-at-terms-fin"
  (statement := /-- The term $i$ of \texttt{termsFin} has the view of the term
    $\mathrm{enum}_i$. -/)]
theorem termIsAt_termsFin [FinEnum X] (ℓ : LView) (H : BlockProduct blk κ) (i : Fin (enum κ).length)
    (a : ℤ × List (List ℤ)) :
    TermIsAt blk ℓ (termsFin H) i a ↔ TermIsAt blk ℓ H (enum κ)[i] a := Iff.rfl

@[blueprint "uni:tlk-to-expr-terms-fin"
  (statement := /-- \texttt{termsFin} has the expression of $H$. -/)]
theorem toExpr_termsFin [Fintype κ] [FinEnum X] [DecidableEq X] (H : BlockProduct blk κ) :
    (termsFin H).toExpr = H.toExpr := by
  simp only [BlockProduct.toExpr, enum_fin]
  congr 1
  conv_rhs => rw [← map_finRange_getElem_id (enum κ), List.map_map]
  rfl

@[blueprint "uni:tlk-eval-terms-fin"
  (statement := /-- \texttt{termsFin} has the values of $H$. -/)]
theorem eval_termsFin [Fintype κ] [FinEnum X] (H : BlockProduct blk κ)
    (σ : X → Bool) : (termsFin H).eval σ = H.eval σ := by
  classical
  rw [← eval_toExpr, ← eval_toExpr, toExpr_termsFin]

omit [FinEnum κ] in
@[blueprint "uni:tlk-sup-enum"
  (statement := /-- A supremum over the positions of the enumeration is the supremum over the
    index type. -/)]
theorem sup_enum_getElem [Fintype κ] [FinEnum κ] (g : κ → ℕ) :
    (Finset.univ : Finset (Fin (enum κ).length)).sup (fun i => g (enum κ)[i]) =
      Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_enum k)
    exact Finset.le_sup (f := fun i : Fin (enum κ).length => g (enum κ)[i])
      (Finset.mem_univ ⟨i, hi⟩)

@[blueprint "uni:tlk-size-terms-fin"
  (statement := /-- \texttt{termsFin} has the size of $H$. -/)]
theorem size_termsFin [Fintype κ] [Fintype X] [DecidableEq X] (H : BlockProduct blk κ) :
    (termsFin H).size = H.size := by
  unfold BlockProduct.size
  congr 1
  · rw [Fintype.card_fin, length_enum]
  · unfold BlockProduct.width
    exact congrArg (· + 1) (congrArg₂ max (sup_enum_getElem fun k => (H.coeff k).natAbs.size)
      (sup_enum_getElem fun k =>
        Finset.univ.sup fun j => Finset.univ.sup fun a => (H.tab k j a).natAbs.size))

end TermsFin

section ReindexEquiv

variable {X Y : Type} [FinEnum X] [DecidableEq X] [FinEnum Y] [DecidableEq Y] {L : ℕ}
  {blk : X → Fin L} {ι : Type}

omit [DecidableEq X] [DecidableEq Y] in
@[blueprint "uni:tlk-term-is-at-reindex-equiv"
  (statement := /-- Along an order-preserving bijection, the views of the terms through a layout
    view are kept. -/)]
theorem TermIsAt.reindexEquiv' {ℓ : LView} (e : X ≃ Y) (he : (enum X).map e = enum Y)
    {blk' : Y → Fin L} (hb : ∀ x, blk' (e x) = blk x) {H : BlockProduct blk ι} {i : ι}
    {a : ℤ × List (List ℤ)} (hH : TermIsAt blk ℓ H i a) :
    TermIsAt blk' ℓ (reindexEquiv e hb H) i a :=
  ⟨hH.1, fun j => ⟨(hH.2 j).1, fun σ => by
    rw [blockVars_reindexEquiv e he hb, List.map_map]
    exact (hH.2 j).2 (σ ∘ e)⟩⟩

@[blueprint "uni:tlk-size-reindex-equiv"
  (statement := /-- Along a bijection of the variables, the size is kept. -/)]
theorem size_reindexEquiv {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    [DecidableEq Y'] {blk : X' → Fin L} [Fintype ι] (e : X' ≃ Y') {blk' : Y' → Fin L}
    (hb : ∀ x, blk' (e x) = blk x) (H : BlockProduct blk ι) :
    (reindexEquiv e hb H).size = H.size := by
  have hcard : ∀ j : Fin L, Fintype.card {y : Y' // blk' y = j} =
      Fintype.card {x : X' // blk x = j} := fun j =>
    (Fintype.card_congr (Equiv.subtypeEquiv e fun x => by rw [hb])).symm
  have hsurj : ∀ j : Fin L, Function.Surjective fun (a : {y : Y' // blk' y = j} → Bool)
      (v : {x : X' // blk x = j}) => a ⟨e v.1, (hb v.1).trans v.2⟩ := fun j b => by
    refine ⟨fun y => b ⟨e.symm y.1, by rw [← hb, Equiv.apply_symm_apply]; exact y.2⟩, ?_⟩
    funext v
    simp only [Equiv.symm_apply_apply]
  unfold BlockProduct.size BlockProduct.width Layout.cells
  simp only [hcard]
  congr 3
  refine Finset.sup_congr rfl fun i _ => Finset.sup_congr rfl fun j _ => ?_
  apply le_antisymm
  · refine Finset.sup_le fun a _ => ?_
    exact Finset.le_sup (f := fun b => (H.tab i j b).natAbs.size) (Finset.mem_univ _)
  · refine Finset.sup_le fun b _ => ?_
    obtain ⟨a, rfl⟩ := hsurj j b
    exact Finset.le_sup (f := fun a => ((reindexEquiv e hb H).tab i j a).natAbs.size)
      (Finset.mem_univ a)

end ReindexEquiv

section Second

variable {X : Type} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ}
  {ℓ : LView}

omit [DecidableEq X] in
@[blueprint "uni:tlk-layout-is-second"
  (statement := /-- A second layout $\mathrm{blk}_2$ of $X$ with a layout view along the same
    erasure $\theta$, moved to $\{0,\dots,n-1\}$ along the bijection of the first layout view,
    has its layout view along $\mathrm{val}$. -/)]
theorem layoutIs_second (hL : LayoutIs blk θ ℓ) {L₂ : ℕ} {blk₂ : X → Fin L₂} {ℓG : LView}
    (hL₂ : LayoutIs blk₂ θ ℓG) : LayoutIs (blk₂ ∘ layoutFinInv hL) Fin.val ℓG := by
  refine ⟨hL₂.1, ?_, fun y => ?_⟩
  · rw [enum_fin, map_val_finRange, ← hL.length_enum, hL₂.length_enum]
  · have h1 := hL₂.2.2 (layoutFinInv hL y)
    have h2 : θ (layoutFinInv hL y) = y.1 := congrArg Fin.val (layoutFin_layoutFinInv hL y)
    rw [h2] at h1
    exact h1

/-- The second representation moved to the variables `{0, …, n - 1}` of the first layout view
and to the positions of its terms. -/
@[blueprint "uni:tlk-second-rep"
  (statement := /-- The second representation $G$ over $X$ (any layout $\mathrm{blk}_2$, any
    index type) moved to $\{0,\dots,n-1\}$ along the bijection of the layout view of the first
    layout (layout $\mathrm{blk}_2\circ\theta'^{-1}$) and to the positions of its terms. -/)]
noncomputable def secondRep (hL : LayoutIs blk θ ℓ) {L₂ : ℕ} {blk₂ : X → Fin L₂} {κ : Type}
    [FinEnum κ] (G : BlockProduct blk₂ κ) :
    BlockProduct (blk₂ ∘ layoutFinInv hL) (Fin (enum κ).length) :=
  termsFin (reindexEquiv (layoutEquiv hL) (layoutEquiv_blk hL blk₂) G)

omit [DecidableEq X] in
@[blueprint "uni:tlk-term-is-at-second-rep"
  (statement := /-- The term $i$ of the second representation has the view of the term
    $\mathrm{enum}_i$ of $G$. -/)]
theorem termIsAt_secondRep (hL : LayoutIs blk θ ℓ) {L₂ : ℕ} {blk₂ : X → Fin L₂} {ℓG : LView}
    {κ : Type} [FinEnum κ] {G : BlockProduct blk₂ κ} {w : κ → ℤ × List (List ℤ)}
    (hw : ∀ k, TermIsAt blk₂ ℓG G k (w k)) (i : Fin (enum κ).length) :
    TermIsAt (blk₂ ∘ layoutFinInv hL) ℓG (secondRep hL G) i (((enum κ).map w).getD i (0, [])) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.2,
    Option.map, Option.getD_some]
  exact TermIsAt.reindexEquiv' (layoutEquiv hL) (map_layoutEquiv_enum hL)
    (layoutEquiv_blk hL blk₂) (hw _)

@[blueprint "uni:tlk-rename-to-expr-second-rep"
  (statement := /-- Renamed back along $\theta'^{-1}$, the expression of the second
    representation is $[\![G]\!]$. -/)]
theorem rename_toExpr_secondRep (hL : LayoutIs blk θ ℓ) {L₂ : ℕ} {blk₂ : X → Fin L₂}
    {κ : Type} [Fintype κ] [FinEnum κ] (G : BlockProduct blk₂ κ) :
    (secondRep hL G).toExpr.rename (layoutFinInv hL) = G.toExpr := by
  rw [secondRep, toExpr_termsFin, toExpr_reindexEquiv _ (map_layoutEquiv_enum hL)]
  exact rename_rename_of_leftInverse (layoutFinInv_layoutFin hL) _

omit [DecidableEq X] in
@[blueprint "uni:tlk-eval-second-rep"
  (statement := /-- The value of the second representation at $\sigma$ is the value of $G$ at
    $\sigma\circ\theta'$. -/)]
theorem eval_secondRep (hL : LayoutIs blk θ ℓ) {L₂ : ℕ} {blk₂ : X → Fin L₂}
    {κ : Type} [Fintype κ] [FinEnum κ] (G : BlockProduct blk₂ κ) (σ : Fin ℓ.2.length → Bool) :
    (secondRep hL G).eval σ = G.eval (σ ∘ layoutFin hL) := by
  rw [secondRep, eval_termsFin, eval_reindexEquiv _ (map_layoutEquiv_enum hL)]
  rfl

@[blueprint "uni:tlk-size-second-rep"
  (statement := /-- The second representation has the size of $G$. -/)]
theorem size_secondRep (hL : LayoutIs blk θ ℓ) {L₂ : ℕ} {blk₂ : X → Fin L₂}
    {κ : Type} [Fintype κ] [FinEnum κ] (G : BlockProduct blk₂ κ) :
    (secondRep hL G).size = G.size := by
  rw [secondRep, size_termsFin, size_reindexEquiv]

end Second

section AtCerts

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[blueprint "uni:tlk-two-layout-cert-gen-poly-time-at"
  (statement := /-- \textbf{The end certificate of \texttt{thm:two} through layout views.} For
    representations $F(x)$, $G(x)$ over any variable type $X(x)$ in two layouts with layout views
    $\ell(x)$, $\ell_G(x)$ along the same erasure $\theta(x)$, over any index types, with terms
    of views $v$, $w$ through the layout views and $(v(x,i))_i=t(x)$, $(w(x,k))_k=t_G(x)$: the
    erased generator of \texttt{two\_layout\_cert} at the reindexed representations
    ($F'=\mathrm{reindexAt}(F)$, $G'=\mathrm{secondRep}(G)$) and their computed prefix bases is a
    polynomial-time function of $(\ell(x),t(x),\ell_G(x),t_G(x))$. -/)]
theorem P.twoLayoutCert.gen_polyTime_at {X : α → Type} [∀ x, FinEnum (X x)] {L L₂ : α → ℕ}
    {blk : (x : α) → X x → Fin (L x)}
    {blk₂ : (x : α) → X x → Fin (L₂ x)} {θ : (x : α) → X x → ℕ} {ℓ ℓG : α → LView}
    (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x)) (hL₂ : ∀ x, LayoutIs (blk₂ x) (θ x) (ℓG x))
    {ι κ : α → Type} [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    [∀ x, FinEnum (κ x)] {F : (x : α) → BlockProduct (blk x) (ι x)}
    {G : (x : α) → BlockProduct (blk₂ x) (κ x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {w : (x : α) → κ x → ℤ × List (List ℤ)}
    (hw : ∀ x k, TermIsAt (blk₂ x) (ℓG x) (G x) k (w x k))
    {ws : α → TView} (hws : ∀ x, (enum (κ x)).map (w x) = ws x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hwsp : PolyTime ws) :
    PolyTime fun x => (Certified.P.twoLayoutCert.gen (reindexAt (hL x).ok (hL x) (F x))
      (secondRep (hL x) (G x)) (prefixBasisOf (reindexAt (hL x).ok (hL x) (F x)))
      (prefixBasisOf (secondRep (hL x) (G x)))
      (bdOf (reindexAt (hL x).ok (hL x) (F x)) (secondRep (hL x) (G x)))).map
        (FStep.map Fin.val) := by
  have hws₁ := polyTime_fst (β := ℕ) hwsp
  exact P.twoLayoutCert.gen_polyTime_view (fun x => (hL x).ok)
    (fun x i => (hv x i).reindexAt (hL x)) hvs (fun x => layoutIs_second (hL x) (hL₂ x))
    (m := fun x => (enum (κ x)).length) (G := fun x => secondRep (hL x) (G x))
    (w := fun x n => (ws x).getD n (0, []))
    (fun x i => by rw [← hws x]; exact termIsAt_secondRep (hL x) (hw x) i) hℓp hvsp hℓGp
    ((show PolyTime fun x => (ws x).length by fun_prop).congr fun x => by
      rw [← hws x, List.length_map]) (by fun_prop)

@[blueprint "uni:tlk-two-layout-cert-gen-poly-time-at-back"
  (statement := /-- The same generator renamed back to the variables $X(x)$ (along
    $\theta'^{-1}$) and erased along $\theta(x)$ is the same list of first-order steps, hence
    polynomial-time. -/)]
theorem P.twoLayoutCert.gen_polyTime_at_back {X : α → Type} [∀ x, FinEnum (X x)] {L L₂ : α → ℕ}
    {blk : (x : α) → X x → Fin (L x)}
    {blk₂ : (x : α) → X x → Fin (L₂ x)} {θ : (x : α) → X x → ℕ} {ℓ ℓG : α → LView}
    (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x)) (hL₂ : ∀ x, LayoutIs (blk₂ x) (θ x) (ℓG x))
    {ι κ : α → Type} [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    [∀ x, FinEnum (κ x)] {F : (x : α) → BlockProduct (blk x) (ι x)}
    {G : (x : α) → BlockProduct (blk₂ x) (κ x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {w : (x : α) → κ x → ℤ × List (List ℤ)}
    (hw : ∀ x k, TermIsAt (blk₂ x) (ℓG x) (G x) k (w x k))
    {ws : α → TView} (hws : ∀ x, (enum (κ x)).map (w x) = ws x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hℓGp : PolyTime ℓG) (hwsp : PolyTime ws) :
    PolyTime fun x => ((Certified.P.twoLayoutCert.gen (reindexAt (hL x).ok (hL x) (F x))
      (secondRep (hL x) (G x)) (prefixBasisOf (reindexAt (hL x).ok (hL x) (F x)))
      (prefixBasisOf (secondRep (hL x) (G x)))
      (bdOf (reindexAt (hL x).ok (hL x) (F x)) (secondRep (hL x) (G x)))).map
        (FStep.map (layoutFinInv (hL x)))).map (FStep.map (θ x)) := by
  refine (P.twoLayoutCert.gen_polyTime_at hL hL₂ hv hvs hw hws hℓp hvsp hℓGp hwsp).congr
    fun x => ?_
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  rw [Function.comp_apply, Certified.FStep.map_map]
  congr 1
  funext y
  exact (congrArg Fin.val (layoutFin_layoutFinInv (hL x) y)).symm

end AtCerts

end BlockProduct

open BlockProduct Uniform.Side Cert CertFO in
@[blueprint "uni:tlk-two-layout-cert-at-realized"
  (statement := /-- \textbf{\texttt{thm:two} through layout views.} There is an absolute
    constant $K$ such that for all representations $F$, $G$ of the same function over a variable
    type $X$ in two layouts, the first with a layout view along $\theta$, over any index types:
    the generator of \texttt{two\_layout\_cert} at the reindexed representations
    $F'=\mathrm{reindexAt}(F)$, $G'=\mathrm{secondRep}(G)$ and their computed prefix bases,
    renamed back along $\theta'^{-1}$, realizes $\Rightarrow[\![F]\!]=[\![G]\!]$ over $X$
    with the cost $K(\mathrm{size}(F)+\mathrm{size}(G)+2)^K$. -/)]
theorem Certified.LRealizes.two_layout_cert_at : ∃ K : ℕ, ∀ (X : Type) [FinEnum X]
    [DecidableEq X] (L L₂ : ℕ) (blk : X → Fin L) (blk₂ : X → Fin L₂) (θ : X → ℕ) (ℓ : LView)
    (hL : LayoutIs blk θ ℓ) (ι κ : Type) [Fintype ι] [FinEnum ι] [DecidableEq ι] [Fintype κ]
    [FinEnum κ] (F : BlockProduct blk ι) (G : BlockProduct blk₂ κ),
    (∀ σ, F.eval σ = G.eval σ) →
    LRealizes ((Certified.P.twoLayoutCert.gen (reindexAt hL.ok hL F) (secondRep hL G)
        (prefixBasisOf (reindexAt hL.ok hL F)) (prefixBasisOf (secondRep hL G))
        (bdOf (reindexAt hL.ok hL F) (secondRep hL G))).map (FStep.map (layoutFinInv hL)))
      (∅ : Set (Judgement X)) certDepth (K * (F.size + G.size + 2) ^ K)
      ([] ⟹ᶜ [.eq F.toExpr G.toExpr]) := by
  obtain ⟨K, hK⟩ := Certified.LRealizes.two_layout_cert.{0, 0, 0}
  refine ⟨K, fun X _ _ L L₂ blk blk₂ θ ℓ hL ι κ _ _ _ _ _ F G hFG => ?_⟩
  have hFG' : ∀ σ, (reindexAt hL.ok hL F).eval σ = (secondRep hL G).eval σ := fun σ => by
    rw [eval_reindexAt, eval_secondRep]
    exact hFG _
  have hR := (hK (Fin ℓ.2.length) ℓ.1 L₂ (ℓ.blk hL.ok) (blk₂ ∘ layoutFinInv hL) ι
    (Fin (enum κ).length) (reindexAt hL.ok hL F) (secondRep hL G) (prefixBasisOf _)
    (prefixBasisOf _) (bdOf _ _) hFG').rename_closed (layoutFinInv hL) ∅
  rw [Judgement.rename_mk] at hR
  simp only [List.map_nil, List.map_cons, Atom.rename_eq, rename_toExpr_reindexAt,
    rename_toExpr_secondRep, size_reindexAt, size_secondRep] at hR
  exact hR

end TC0SubExp
