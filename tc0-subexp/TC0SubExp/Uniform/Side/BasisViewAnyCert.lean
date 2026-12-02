import TC0SubExp.Uniform.Cert.CommonCert
import TC0SubExp.Uniform.Cert.NetworkCert
import TC0SubExp.Uniform.Cert.ViewAt
import TC0SubExp.Uniform.Side.BasisViewAny

/-!
# Certificates at the computed prefix bases of any representation with views

The end certificates of `Common` (`P.commonCert.gen_polyTime`, `P.basisCert.gen_polyTime` of
`Uniform/Cert/CommonCert.lean`) at the computed family `prefixBasisOf F` for **every**
representation `F` whose terms have views (`TermIs`), not only for `ofView`: the hypotheses
`hp` (`PBIs`) and `hpp` (the views of the bases are polynomial-time) are discharged by
`pbIs_pbView_of_views` and `pbView_polyTime`. Then the same for a representation over any
variable type read through a layout view (`TermIsAt`, `LayoutIs`): the certificate of the
generator at the reindexed representation `reindexAt`, erased along `Fin.val`, and of the
generator renamed back to the variables of `F`, erased along `θ` (the two erasures agree).
Finally the family of the transition values at the views `pbView` (the hypotheses `htv`, `htvp`
of the two-layout certificates) and the realized statement of `thm:common` for a
representation over any variable type, at the reindexed computed prefix bases renamed back.
-/

namespace TC0SubExp

namespace CFB

open Cert CertFO Certified BlockProduct Uniform.Side

section Certs

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[blueprint "uni:bvac-pb-view-family"
  (statement := /-- The views of the computed prefix bases of all levels,
    $(x,j)\mapsto\mathrm{pbView}(\ell(x),t(x),j)$, are polynomial-time ($j$ in unary). -/)]
theorem pbView_family_polyTime {ℓ : α → LView} {vs : α → TView} (hℓp : PolyTime ℓ)
    (hvsp : PolyTime vs) : PolyTime fun q : α × ℕ => pbView (ℓ q.1) (vs q.1) q.2 :=
  PolyTime.comp (g := fun q : α × ℕ => (ℓ q.1, vs q.1, q.2)) pbView_polyTime (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:bvac-common-cert-any"
  (statement := /-- \textbf{The end certificate of \texttt{thm:common} for any representation
    with views.} If the terms of $F(x)$ (in the layout of $\ell(x)$, over any index type with an
    enumeration) have the views $v(x,i)$ and $(v(x,i))_i=t(x)$, the erased generator of
    \texttt{common\_cert} at $F(x)$ and its computed prefix bases is a polynomial-time function
    of $(\ell(x),t(x))$. No hypothesis on a prefix basis is left. -/)]
theorem P.commonCert.gen_polyTime_any [PolyTimeIntDiv] [PolyTimeBoundedFold]
    {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) :
    PolyTime fun x =>
      (Certified.P.commonCert.gen (F x) (prefixBasisOf (F x))).map (FStep.map Fin.val) :=
  P.commonCert.gen_polyTime hℓ hv hvs (p := fun x j => pbView (ℓ x) (vs x) j)
    (fun x j => pbIs_pbView_of_views (hv x) (hvs x) j) hℓp hvsp
    (pbView_family_polyTime hℓp hvsp)

@[blueprint "uni:bvac-basis-cert-any"
  (statement := /-- \textbf{The end certificate of \texttt{lem:basis} for any representation
    with views}: at the computed prefix bases, a level $j$ and a term $i$ given by its
    position. -/)]
theorem P.basisCert.gen_polyTime_any {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {j : α → ℕ} {i : (x : α) → ι x} {iN : α → ℕ} (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hjp : PolyTime j) (hip : PolyTime iN) :
    PolyTime fun x => (Certified.P.basisCert.gen (F x) (prefixBasisOf (F x)) (j x) (i x)).map
      (FStep.map Fin.val) :=
  P.basisCert.gen_polyTime hℓ hv hvs (p := fun x j => pbView (ℓ x) (vs x) j)
    (fun x j => pbIs_pbView_of_views (hv x) (hvs x) j) hi hℓp hvsp
    (pbView_family_polyTime hℓp hvsp) hjp hip

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:bvac-common-cert-at"
  (statement := /-- \textbf{The end certificate of \texttt{thm:common} through a layout view.}
    For representations $F(x)$ over any variable type $X(x)$ whose layout has the layout view
    $\ell(x)$ along $\theta(x)$, with terms of views $v(x,i)$ through the layout view and
    $(v(x,i))_i=t(x)$: the erased generator of \texttt{common\_cert} at the reindexed
    representation $F'(x)$ and its computed prefix bases is polynomial-time in
    $(\ell(x),t(x))$. -/)]
theorem P.commonCert.gen_polyTime_at [PolyTimeIntDiv] [PolyTimeBoundedFold]
    {X : α → Type} [∀ x, FinEnum (X x)] {L : α → ℕ}
    {blk : (x : α) → X x → Fin (L x)} {θ : (x : α) → X x → ℕ} {ℓ : α → LView}
    (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x)) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct (blk x) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) :
    PolyTime fun x => (Certified.P.commonCert.gen (reindexAt (hL x).ok (hL x) (F x))
      (prefixBasisOf (reindexAt (hL x).ok (hL x) (F x)))).map (FStep.map Fin.val) :=
  P.commonCert.gen_polyTime_any (fun x => (hL x).ok) (fun x i => (hv x i).reindexAt (hL x)) hvs
    hℓp hvsp

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:bvac-common-cert-at-back"
  (statement := /-- The same generator renamed back to the variables of $F(x)$ (along
    $\theta'^{-1}$) and erased along $\theta(x)$ is the same list of first-order steps, hence
    polynomial-time. -/)]
theorem P.commonCert.gen_polyTime_at_back [PolyTimeIntDiv] [PolyTimeBoundedFold]
    {X : α → Type} [∀ x, FinEnum (X x)] {L : α → ℕ}
    {blk : (x : α) → X x → Fin (L x)} {θ : (x : α) → X x → ℕ} {ℓ : α → LView}
    (hL : ∀ x, LayoutIs (blk x) (θ x) (ℓ x)) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct (blk x) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIsAt (blk x) (ℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) :
    PolyTime fun x => ((Certified.P.commonCert.gen (reindexAt (hL x).ok (hL x) (F x))
      (prefixBasisOf (reindexAt (hL x).ok (hL x) (F x)))).map
        (FStep.map (layoutFinInv (hL x)))).map (FStep.map (θ x)) := by
  refine (P.commonCert.gen_polyTime_at hL hv hvs hℓp hvsp).congr fun x => ?_
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  rw [Function.comp_apply, Certified.FStep.map_map]
  congr 1
  funext y
  exact (congrArg Fin.val (layoutFin_layoutFinInv (hL x) y)).symm

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] [HasCode α] in
@[blueprint "uni:bvac-trans-vals-family"
  (statement := /-- \textbf{The transition values at the computed prefix bases, as a family.}
    For $F(x)$ with views and a level $j(x)<L$, the family
    $tv(x,k,k')=\mathrm{transValsOf}(\ell(x),t(x),j(x),\mathrm{pbView}(\cdot,j(x)),
    \mathrm{pbView}(\cdot,j(x)+1),k,k')$ satisfies the hypothesis \texttt{htv} of the
    two-layout certificates at $B=\mathrm{prefixBasisOf}(F)$. -/)]
theorem transVals_family_spec {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → TView} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x) {j : α → ℕ}
    (hj : ∀ x, j x < (ℓ x).1) :
    ∀ x (k : Fin (prefixBasisOf (F x) (j x)).rank) (h : Fin (prefixBasisOf (F x) (j x + 1)).rank),
      (transValsOf (ℓ x) (vs x) (j x) (pbView (ℓ x) (vs x) (j x))
          (pbView (ℓ x) (vs x) (j x + 1)) k h).length = 2 ^ ((ℓ x).blockVarsN (j x)).length ∧
      ∀ σ : Fin (ℓ x).2.length → Bool,
        ((prefixBasisOf (F x) (j x + 1)).inv * (Matrix.diagonal ((F x).diag (j x) σ) *
          (prefixBasisOf (F x) (j x)).mat)) h k =
          tabFun ((ℓ x).blockVarsN (j x)).length
            (transValsOf (ℓ x) (vs x) (j x) (pbView (ℓ x) (vs x) (j x))
              (pbView (ℓ x) (vs x) (j x + 1)) k h)
            ((Layout.blockVars ((ℓ x).blk (hℓ x)) ⟨j x, hj x⟩).map σ) :=
  fun x k h => transValsOf_spec_views (hv x) (hvs x) (hj x) k h

@[blueprint "uni:bvac-trans-vals-family-poly"
  (statement := /-- The family of the transition values at the views $\mathrm{pbView}$ is
    polynomial-time in $x$, $k$ and $k'$ (the hypothesis \texttt{htvp}). -/)]
theorem transVals_family_polyTime {ℓ : α → LView} {vs : α → TView} {j : α → ℕ}
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hjp : PolyTime j) :
    PolyTime fun q : α × ℕ × ℕ => transValsOf (ℓ q.1) (vs q.1) (j q.1)
      (pbView (ℓ q.1) (vs q.1) (j q.1)) (pbView (ℓ q.1) (vs q.1) (j q.1 + 1)) q.2.1 q.2.2 := by
  fun_prop

end Certs

end CFB

open Uniform.Side Cert CertFO in
@[blueprint "uni:bvac-common-cert-at-realized"
  (statement := /-- \textbf{\texttt{thm:common} through a layout view.} There is an absolute
    constant $K$ such that for every representation $F$ over a variable type $X$ whose layout
    has a layout view along $\theta$ and with $f\equiv0$: the generator of
    \texttt{common\_cert} at the reindexed representation $F'$ and its computed prefix bases,
    renamed back along $\theta'^{-1}$, realizes $\Rightarrow[\![F]\!]=\underline0$ over $X$
    with the cost $K(\mathrm{size}(F)+2)^K$ (the reindexed representation has the size of
    $F$). -/)]
theorem Certified.LRealizes.common_cert_at : ∃ K : ℕ, ∀ (X : Type) [FinEnum X] [DecidableEq X]
    (L : ℕ) (blk : X → Fin L) (θ : X → ℕ) (ℓ : LView) (hL : LayoutIs blk θ ℓ)
    (ι : Type) [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι),
    (∀ σ, F.eval σ = 0) →
    LRealizes ((Certified.P.commonCert.gen (reindexAt hL.ok hL F)
        (prefixBasisOf (reindexAt hL.ok hL F))).map (FStep.map (layoutFinInv hL)))
      (∅ : Set (Judgement X)) certDepth (K * (F.size + 2) ^ K)
      ([] ⟹ᶜ [.eq F.toExpr (.const 0)]) := by
  obtain ⟨K, hK⟩ := Certified.LRealizes.common_cert.{0, 0}
  refine ⟨K, fun X _ _ L blk θ ℓ hL ι _ _ _ F h0 => ?_⟩
  have h0' : ∀ σ, (reindexAt hL.ok hL F).eval σ = 0 := fun σ => by
    rw [eval_reindexAt]
    exact h0 _
  have hR := (hK _ _ _ _ _ (prefixBasisOf (reindexAt hL.ok hL F)) h0').rename_closed
    (layoutFinInv hL) ∅
  rw [Judgement.rename_mk] at hR
  simp only [List.map_nil, List.map_cons, Atom.rename_eq, rename_toExpr_reindexAt,
    size_reindexAt] at hR
  exact hR

end TC0SubExp
