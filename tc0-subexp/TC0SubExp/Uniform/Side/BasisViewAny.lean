import TC0SubExp.Uniform.Side.BasisView

/-!
# The computed prefix bases of any representation whose terms have views

`Uniform/Side/BasisView.lean` proves that the first-order datum `pbView ℓ t j` is the view
(`PBIs`) of the computed prefix basis `prefixBasisOf (ofView ℓ h t) j` of the representation
`ofView ℓ h t` of a view. Here the same first-order function is the view of
`prefixBasisOf F j` for **every** representation `F : BlockProduct (ℓ.blk h) ι` over any index
type with an enumeration whose terms have views `v i` (`TermIs`), with `t = (enum ι).map v`.
No well-formedness of `t` is needed (the views of the terms give the lengths that matter).

The proofs follow those of `BasisView.lean`: the basis selection on lists `selL_eq` holds for
the list of the elements of any enumeration, and the rows of a basis are numbered by
`FinEnum.equiv` (the position in the enumeration).

* `vecRowN_eq_any`, `pbRowsAny`, `selStep_eq_any`, `pbState_eq_any`;
* `pbIs_pbViewOfAny` (any prefix basis of `F`), **`pbIs_pbView_any`** (the computed family),
  `pbIs_pbView_of_views` (with an equation `(enum ι).map v = t`, the form of the certificates);
* **`transValsOf_spec_any`**: the transition values `transValsOf` with the equations that
  `img_transTab` reads, for prefix bases of `F` with views.

Two representations with the same views have the same computed prefix bases' views (both are
`pbView ℓ t j`), whatever their index types, as long as the enumerations list the terms in
the order of `t`.
-/

namespace TC0SubExp.Uniform.Side

open Matrix BlockProduct CertFO Certified

section Enum

variable {ι : Type*} [FinEnum ι]

@[blueprint "uni:bva-equiv-get-to-list"
  (statement := /-- The position of the entry $c$ of the enumeration is $c$. -/)]
theorem equiv_getElem_toList (c : ℕ) (hc : c < (FinEnum.toList ι).length) :
    ((FinEnum.equiv (FinEnum.toList ι)[c] : Fin (FinEnum.card ι)) : ℕ) = c := by
  simp [FinEnum.toList]

@[blueprint "uni:bva-equiv-eq-iff"
  (statement := /-- The position of $x$ in the enumeration is $c$ if and only if $x$ is the
    entry $c$ of the enumeration. -/)]
theorem equiv_val_eq_iff (x : ι) {c : ℕ} (hc : c < (enum ι).length) :
    ((FinEnum.equiv x : Fin (FinEnum.card ι)) : ℕ) = c ↔ x = (enum ι)[c] := by
  constructor
  · rintro rfl
    simp [Certified.enum, FinEnum.toList]
  · rintro rfl
    exact equiv_getElem_toList c hc

@[simp, blueprint "uni:bva-get-enum-equiv"
  (statement := /-- The entry of the enumeration at the position of $i$ is $i$. -/)]
theorem getElem?_enum_equiv (i : ι) : (enum ι)[(FinEnum.equiv i : ℕ)]? = some i := by
  simp [Certified.enum, FinEnum.toList]

@[blueprint "uni:bva-get-d-map-enum"
  (statement := /-- The entry of $(f(i))_{i}$, in the order of the enumeration, at the position
    of $i$ is $f(i)$. -/)]
theorem getD_map_enum_equiv {β : Type*} (f : ι → β) (i : ι) (d : β) :
    ((enum ι).map f).getD (FinEnum.equiv i) d = f i := by
  simp [Certified.enum, FinEnum.toList, List.getD_eq_getElem?_getD]

@[blueprint "uni:bva-length-enum"
  (statement := /-- The enumeration has $|I|$ entries. -/)]
theorem length_enum_eq_card : (enum ι).length = FinEnum.card ι := by
  simp [Certified.enum, FinEnum.toList]

@[blueprint "uni:bva-sum-enum"
  (statement := /-- A sum over a finite type is the sum of the list of the values in the order of
    the enumeration. -/)]
theorem sum_univ_eq_enum [Fintype ι] {β : Type*} [AddCommMonoid β] (f : ι → β) :
    ∑ i, f i = ((enum ι).map f).sum := by
  rw [← List.sum_toFinset _ (nodup_enum ι)]
  congr 1
  ext i
  simp [mem_enum]

end Enum

section Any

variable {ℓ : CertFO.LView} {h : ℓ.OK} {ι : Type*} [FinEnum ι]

@[blueprint "uni:bva-vec-row-n-eq"
  (statement := /-- If the terms of $F$ have the views $v(i)$, the vector from the lists of the
    view $(v(i))_i$ (in the order of the enumeration) is the list of the entries of
    $v_j(x)$. -/)]
theorem vecRowN_eq_any {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)}
    (hv : ∀ i, TermIs ℓ h F i (v i)) (j : ℕ) (x : Fin ℓ.2.length → Bool) :
    vecRowN ℓ ((enum ι).map v) j (toL x) = (enum ι).map (F.vec j x) := by
  rw [vecRowN, List.map_map]
  exact List.map_congr_left fun i _ => vecN_eq (hv i) x j

@[blueprint "uni:bva-pb-rows"
  (statement := /-- The prefixes of a prefix basis, as lists of values, and its rows, as their
    positions in the enumeration of the terms. -/)]
def pbRowsAny {F : BlockProduct (ℓ.blk h) ι} {j : ℕ} (B : F.PrefixBasis j) :
    List (List Bool) × List ℕ :=
  ((List.finRange B.rank).map fun k => toL (B.pre k),
    (List.finRange B.rank).map fun k => (FinEnum.equiv (B.row k) : ℕ))

@[blueprint "uni:bva-sel-step-eq"
  (statement := /-- For a representation whose terms have views and a list of candidates whose
    vectors span every reachable vector of length $j$: the basis selection on lists of the
    candidates gives the prefixes and the rows of \texttt{basisOfCands}. -/)]
theorem selStep_eq_any {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)}
    (hv : ∀ i, TermIs ℓ h F i (v i)) (j : ℕ) (cands : List (Fin ℓ.2.length → Bool)) (hc) :
    selStep ℓ ((enum ι).map v) j (cands.map toL) = pbRowsAny (basisOfCands F j cands hc) := by
  set w : Fin cands.length → ι → ℤ := fun a => F.vec j cands[a]
  have hw : (cands.map toL).map (vecRowN ℓ ((enum ι).map v) j) =
      (List.finRange cands.length).map fun a => (FinEnum.toList ι).map (w a) := by
    rw [List.map_map]
    conv_lhs => rw [← map_finRange_getElem cands]
    rw [List.map_map]
    exact List.map_congr_left fun a _ => vecRowN_eq_any hv j cands[a]
  have hsel : selL cands.length ((enum ι).map v).length
      ((List.finRange cands.length).map fun a => (FinEnum.toList ι).map (w a)) =
      ((selState (FinEnum.toList ι) w).pivotRows, (selState (FinEnum.toList ι) w).pivotCols) := by
    rw [List.length_map]
    exact selL_eq (FinEnum.toList ι) w
  have inv := selState_inv (FinEnum.toList ι) w
  rw [selStep, List.length_map (as := cands), hw, hsel]
  refine Prod.ext ?_ ?_
  · apply List.ext_getElem
    · simp only [List.length_map, pbRowsAny, List.length_finRange]
      rfl
    intro k h1 h2
    have hk : (selState (FinEnum.toList ι) w).pivotRows[k]'(by simpa using h1) < cands.length :=
      inv.row_lt _ (List.getElem_mem _)
    simp only [List.getElem_map, pbRowsAny, List.getElem_finRange]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    rfl
  · apply List.ext_getElem
    · simp only [List.length_map, pbRowsAny, List.length_finRange]
      exact inv.len_eq.symm
    intro k h1 h2
    simp only [pbRowsAny, List.getElem_map, List.getElem_finRange]
    exact (equiv_getElem_toList _ _).symm

@[blueprint "uni:bva-two-pow-le-cells"
  (statement := /-- If the terms of $F$ have views and there is a term, $2^{|X_j|}\le
    \mathrm{cells}(t)+1$ for the view $t$ of the terms and every $j$. -/)]
theorem two_pow_le_cellsN_any {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)}
    (hv : ∀ i, TermIs ℓ h F i (v i)) (i₀ : ι) (j : ℕ) :
    2 ^ (ℓ.blockVarsN j).length ≤ cellsN ((enum ι).map v) + 1 := by
  by_cases hj : j < ℓ.1
  · have hw := ((hv i₀).2 ⟨j, hj⟩).1
    simp only at hw
    have hlt : j < (v i₀).2.length := by
      by_contra hn
      rw [List.getD_eq_default _ _ (by omega)] at hw
      have := Nat.two_pow_pos (ℓ.blockVarsN j).length
      simp only [List.length_nil] at hw
      omega
    have hm : (v i₀).2.getD j [] ∈ (v i₀).2 := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem _
    have h1 : ((v i₀).2.getD j []).length ≤ ((v i₀).2.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hm)
    have h2 : ((v i₀).2.map List.length).sum ≤ cellsN ((enum ι).map v) :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℤ × List (List ℤ) =>
        (a.2.map List.length).sum) (List.mem_map_of_mem (mem_enum i₀)))
    omega
  · rw [blockVarsN_of_ge ℓ h (by omega)]
    simp

@[blueprint "uni:bva-pb-state-eq"
  (statement := /-- \textbf{The fold computes the prefix bases of any representation with
    views.} If the terms of $F$ have the views $v(i)$, the state of the fold on the view
    $t=(v(i))_i$ after $j$ levels is the list of the prefixes and of the positions of the rows
    of $\mathrm{prefixBasisOf}(F,j)$. -/)]
theorem pbState_eq_any {F : BlockProduct (ℓ.blk h) ι} {v : ι → ℤ × List (List ℤ)}
    (hv : ∀ i, TermIs ℓ h F i (v i)) :
    ∀ j : ℕ, pbState ℓ ((enum ι).map v) j = pbRowsAny (prefixBasisOf F j)
  | 0 => by
    have e : [List.replicate ℓ.2.length false] =
        [fun _ : Fin ℓ.2.length => false].map toL := by
      simp [toL, List.map_const']
    rw [pbState, List.range_zero, List.foldl_nil, pbStart, e]
    exact selStep_eq_any hv 0 [fun _ => false] fun _ =>
      Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | j + 1 => by
    rw [pbState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← pbState,
      pbState_eq_any hv j, pbStep, pbRowsAny, extCandsN_eq ℓ h j]
    · exact selStep_eq_any hv (j + 1) _ (extCands_span _ (prefixBasisOf F j))
    · rcases Nat.eq_zero_or_pos (prefixBasisOf F j).rank with hr | hr
      · exact Or.inl hr
      · exact Or.inr (two_pow_le_cellsN_any hv ((prefixBasisOf F j).row ⟨0, hr⟩) j)

section Basis

variable [Fintype ι] [DecidableEq ι] {F : BlockProduct (ℓ.blk h) ι}
  {v : ι → ℤ × List (List ℤ)} {j : ℕ} (B : F.PrefixBasis j)

omit [Fintype ι] [DecidableEq ι] in
@[blueprint "uni:bva-vecs-n-eq"
  (statement := /-- The columns from the lists are the columns of $B_j$. -/)]
theorem vecsN_eq_any (hv : ∀ i, TermIs ℓ h F i (v i)) :
    vecsN ℓ ((enum ι).map v) j (pbRowsAny B).1 =
      (List.finRange B.rank).map fun k => (enum ι).map (F.vec j (B.pre k)) := by
  rw [vecsN, pbRowsAny, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  rw [Function.comp_apply, vecRowN_eq_any hv]

omit [Fintype ι] [DecidableEq ι] in
@[blueprint "uni:bva-mat-l-sq"
  (statement := /-- The square matrix read from the lists is $C_j$. -/)]
theorem matL_sqN_any (hv : ∀ i, TermIs ℓ h F i (v i)) :
    matL B.rank (sqN (vecsN ℓ ((enum ι).map v) j (pbRowsAny B).1) (pbRowsAny B).2) = B.sq := by
  ext k k'
  rw [vecsN_eq_any B hv]
  simp only [matL, entryL, sqN, pbRowsAny, of_apply, PrefixBasis.sq]
  simp [List.getD_eq_getElem?_getD]

omit [Fintype ι] [DecidableEq ι] in
@[blueprint "uni:bva-pb-view-of-den"
  (statement := /-- The denominator from the lists is $\Delta_j$. -/)]
theorem pbViewOf_den_any (hv : ∀ i, TermIs ℓ h F i (v i)) :
    (pbViewOf ℓ ((enum ι).map v) j (pbRowsAny B)).2.1 = B.den := by
  have hl : (pbRowsAny B).1.length = B.rank := by simp [pbRowsAny]
  rw [pbViewOf]
  simp only
  rw [hl, detL_eq, matL_sqN_any B hv]
  rfl

omit [Fintype ι] in
@[blueprint "uni:bva-pb-view-of-inv"
  (statement := /-- The rows of $M_j$ from the lists are the rows of $M_j$, the terms in the
    order of the enumeration. -/)]
theorem pbViewOf_inv_any (hv : ∀ i, TermIs ℓ h F i (v i)) :
    (pbViewOf ℓ ((enum ι).map v) j (pbRowsAny B)).2.2.1 =
      (List.finRange B.rank).map fun k => (enum ι).map (B.inv k) := by
  have hl : (pbRowsAny B).1.length = B.rank := by simp [pbRowsAny]
  rw [pbViewOf]
  simp only
  rw [hl]
  apply List.ext_getElem (by simp [invN, adjTabL, tabL])
  intro a h1 h2
  have ha : a < B.rank := by simpa using h2
  apply List.ext_getElem (by simp [invN, adjTabL, tabL])
  intro i h3 h4
  have hi : i < (enum ι).length := by simpa using h4
  simp only [invN, adjTabL, tabL, List.getElem_map, List.getElem_range, List.getElem_finRange]
  simp only [PrefixBasis.inv, of_apply]
  rw [Fin.sum_univ_def, pbRowsAny, ← map_val_finRange B.rank,
    List.map_map, List.zipWith_map, List.zipWith_self]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  have hsq : matL B.rank (sqN (vecsN ℓ ((enum ι).map v) j
      ((List.finRange B.rank).map fun k => toL (B.pre k)))
      ((List.finRange B.rank).map fun k => (FinEnum.equiv (B.row k) : ℕ))) = B.sq :=
    matL_sqN_any B hv
  rw [adjL_eq B.rank _ ⟨a, ha⟩ k, hsq]
  by_cases hk : (FinEnum.equiv (B.row k) : ℕ) = i
  · rw [ite_eq_left hk, ite_eq_left ((equiv_val_eq_iff _ hi).1 hk)]
    rfl
  · rw [ite_eq_right hk, ite_eq_right fun e => hk ((equiv_val_eq_iff _ hi).2 e)]

omit [Fintype ι] in
@[blueprint "uni:bva-pb-view-of-proj"
  (statement := /-- The rows of $P_j$ from the lists are the rows of $P_j$, the terms in the
    order of the enumeration. -/)]
theorem pbViewOf_proj_any (hv : ∀ i, TermIs ℓ h F i (v i)) :
    (pbViewOf ℓ ((enum ι).map v) j (pbRowsAny B)).2.2.2 =
      (enum ι).map fun i => (enum ι).map (B.proj i) := by
  have hinv := pbViewOf_inv_any B hv
  rw [pbViewOf] at hinv ⊢
  simp only at hinv ⊢
  rw [hinv, vecsN_eq_any B hv]
  apply List.ext_getElem (by simp [projN])
  intro i h1 h2
  have hi : i < (enum ι).length := by simpa using h2
  apply List.ext_getElem (by simp [projN])
  intro i' h3 h4
  have hi' : i' < (enum ι).length := by simpa using h4
  simp only [projN, List.getElem_map, List.getElem_range, List.zipWith_map, List.zipWith_self]
  rw [← PrefixBasis.proj_eq_sum]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp [List.getD_eq_getElem?_getD, hi, hi', PrefixBasis.mat]

@[blueprint "uni:bva-pb-is-of"
  (statement := /-- For every prefix basis $B$ of a representation whose terms have the views
    $v(i)$, the first-order datum computed from the prefixes and rows of $B$ is the view of
    $B$. -/)]
theorem pbIs_pbViewOfAny (hv : ∀ i, TermIs ℓ h F i (v i)) :
    PBIs ℓ h F B (pbViewOf ℓ ((enum ι).map v) j (pbRowsAny B)) :=
  ⟨rfl, (pbViewOf_den_any B hv).symm, (pbViewOf_inv_any B hv).symm,
    (pbViewOf_proj_any B hv).symm⟩

end Basis

@[blueprint "uni:bva-pb-is"
  (statement := /-- \textbf{The producer of the prefix bases, for any representation with
    views.} If the terms $i$ of $F$ (in the layout of a view, over any index type with an
    enumeration) have the views $v(i)$, then for every $j$ the datum
    $\mathrm{pbView}(\ell,(v(i))_i,j)$ is the view of the computed prefix basis
    $\mathrm{prefixBasisOf}(F,j)$. -/)]
theorem pbIs_pbView_any [Fintype ι] [DecidableEq ι] {F : BlockProduct (ℓ.blk h) ι}
    {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIs ℓ h F i (v i)) (j : ℕ) :
    PBIs ℓ h F (prefixBasisOf F j) (pbView ℓ ((enum ι).map v) j) := by
  rw [pbView, pbState_eq_any hv]
  exact pbIs_pbViewOfAny _ hv

@[blueprint "uni:bva-pb-is-views"
  (statement := /-- The same with the view of the terms given by an equation
    $(v(i))_{i}=t$ (the form of the hypotheses of the certificates). -/)]
theorem pbIs_pbView_of_views [Fintype ι] [DecidableEq ι] {F : BlockProduct (ℓ.blk h) ι}
    {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIs ℓ h F i (v i)) {t : TView}
    (ht : (enum ι).map v = t) (j : ℕ) :
    PBIs ℓ h F (prefixBasisOf F j) (pbView ℓ t j) := by
  subst ht
  exact pbIs_pbView_any hv j

@[blueprint "uni:bva-trans-vals-spec"
  (statement := /-- \textbf{The integers of the transition tables, for any representation with
    views.} If the terms of $F$ have the views $v(i)$, $t=(v(i))_i$, $B$, $B'$ are prefix bases
    of lengths $j<L$ and $j+1$ with views $p$, $p'$, and $k<r_j$, $k'<r_{j+1}$: the list
    $\mathrm{transValsOf}(\ell,t,j,p,p',k,k')$ has $2^{|X_j|}$ entries and its table function at
    $\sigma(X_j)$ is $(M_{j+1}D_j(\sigma)B_j)_{k'k}$ (the hypotheses of
    \texttt{img\_transTab}). -/)]
theorem transValsOf_spec_any [Fintype ι] [DecidableEq ι] {F : BlockProduct (ℓ.blk h) ι}
    {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIs ℓ h F i (v i)) {j : ℕ} (hj : j < ℓ.1)
    (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) {p p' : PBView}
    (hp : PBIs ℓ h F B p) (hp' : PBIs ℓ h F B' p') (k : Fin B.rank) (k' : Fin B'.rank) :
    (transValsOf ℓ ((enum ι).map v) j p p' k k').length = 2 ^ (ℓ.blockVarsN j).length ∧
      ∀ σ : Fin ℓ.2.length → Bool,
        (B'.inv * (Matrix.diagonal (F.diag j σ) * B.mat)) k' k =
          tabFun (ℓ.blockVarsN j).length (transValsOf ℓ ((enum ι).map v) j p p' k k')
            ((Layout.blockVars (ℓ.blk h) ⟨j, hj⟩).map σ) := by
  set q := (ℓ.blockVarsN j).length
  have hmin : min (cellsN ((enum ι).map v) + 1) (2 ^ q) = 2 ^ q :=
    min_eq_right (two_pow_le_cellsN_any hv (B.row k) j)
  have htab : transValsOf ℓ ((enum ι).map v) j p p' k k' =
      tabulate q (transAt ℓ ((enum ι).map v) j (p.1.getD k []) (p'.2.2.1.getD k' [])) := by
    rw [transValsOf, transValsN, hmin, tabulate]
    apply List.ext_getElem (by simp [Cert.EncSize.length_assignments])
    intro m h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [asgIdx_eq_getElem (by simpa using h2)]
  refine ⟨by rw [htab]; simp [tabulate, Cert.EncSize.length_assignments], fun σ => ?_⟩
  rw [htab, tabFun_tabulate (by simp [q])]
  rw [Matrix.mul_apply, sum_univ_eq_enum, transAt, ← hp'.inv_row k', ← hp.pre_row k,
    List.zipWith_map, List.zipWith_self]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have hT := hv i
  have hd : F.diag j σ i =
      tabAt q ((v i).2.getD j []) ((Layout.blockVars (ℓ.blk h) ⟨j, hj⟩).map σ) := by
    rw [F.diag_of_lt hj, (hT.2 ⟨j, hj⟩).2 σ]
    exact (tabAt_eq (hT.2 ⟨j, hj⟩).1 (by simp)).symm
  rw [Matrix.diagonal_mul, hd, ← toL, vecN_eq hT]
  rfl

@[blueprint "uni:bva-trans-vals-views"
  (statement := /-- \textbf{The transition values at the computed prefix bases.} With
    $(v(i))_i=t$, $B=\mathrm{prefixBasisOf}(F)$ and the views $\mathrm{pbView}(\ell,t,\cdot)$:
    the family $tv(k,k'):=\mathrm{transValsOf}(\ell,t,j,\mathrm{pbView}(\ell,t,j),
    \mathrm{pbView}(\ell,t,j+1),k,k')$ satisfies the equations of \texttt{img\_transTab} (the
    hypothesis \texttt{htv} of the certificates of the two-layout chain). -/)]
theorem transValsOf_spec_views [Fintype ι] [DecidableEq ι] {F : BlockProduct (ℓ.blk h) ι}
    {v : ι → ℤ × List (List ℤ)} (hv : ∀ i, TermIs ℓ h F i (v i)) {t : TView}
    (ht : (enum ι).map v = t) {j : ℕ} (hj : j < ℓ.1) (k : Fin (prefixBasisOf F j).rank)
    (k' : Fin (prefixBasisOf F (j + 1)).rank) :
    (transValsOf ℓ t j (pbView ℓ t j) (pbView ℓ t (j + 1)) k k').length =
        2 ^ (ℓ.blockVarsN j).length ∧
      ∀ σ : Fin ℓ.2.length → Bool,
        ((prefixBasisOf F (j + 1)).inv * (Matrix.diagonal (F.diag j σ) *
          (prefixBasisOf F j).mat)) k' k =
          tabFun (ℓ.blockVarsN j).length
            (transValsOf ℓ t j (pbView ℓ t j) (pbView ℓ t (j + 1)) k k')
            ((Layout.blockVars (ℓ.blk h) ⟨j, hj⟩).map σ) := by
  subst ht
  exact transValsOf_spec_any hv hj _ _ (pbIs_pbView_any hv j) (pbIs_pbView_any hv (j + 1)) k k'

end Any

end TC0SubExp.Uniform.Side
