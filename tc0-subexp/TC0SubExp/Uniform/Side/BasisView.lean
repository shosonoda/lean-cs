import Architect
import TC0SubExp.Uniform.Side.Basis
import TC0SubExp.Uniform.Side.LinAlgList
import TC0SubExp.Uniform.Cert.ViewBasis

/-!
# The computed prefix bases of a view, on first-order data

The list twin of `prefixBasisOf` (`Uniform/Side/Basis.lean`) for the block product
`ofView ℓ h t` of a view (`Uniform/Cert/View.lean`), and the first-order datum `PBView` of each
of its prefix bases (`Uniform/Cert/ViewBasis.lean`), with the proof that it is the view of the
basis (`PBIs`). This is the producer of the data that the certificate layer reads.

* `subAt l m`: the `m`-th sublist of `l` in the order of `List.sublists`
  (`sublists_eq_map_subAt`); `subAtZ`, its closed form (`subAt_eq_subAtZ`).
* `candN`, `extCandsN`: the candidates of the extension of a list of prefixes, as lists of
  values; `extCandsN_eq`: they are the candidates `extCands` of `Basis.lean`. The number of
  sublists per prefix is `min N (2 ^ q)` for an explicit bound `N`; the producer uses
  `N = cellsN t + 1` (the number of table cells of the view, plus one), which is at least
  `2 ^ q` on every well-formed nonempty view.
* `diagN`, `vecN`, `vecRowN`: the reachable vectors from the lists of values;
  `vecN_eq`: they are `F.vec` (for every representation whose terms have the views).
* `selStep`: the basis selection of a list of candidates by one run of the elimination on lists;
  `selStep_eq`: it gives the prefixes and the rows of `basisOfCands`.
* `pbState ℓ t j`: the fold over the levels, state = (prefixes, rows); `pbState_eq`: it is the
  view of `prefixBasisOf (ofView ℓ h t) j`.
* `pbViewOf`, `pbView ℓ t j`: the first-order datum (prefixes, denominator, rows of `M_j`, rows
  of `P_j`) computed by `detL` and `adjTabL`; **`pbIs_pbView`**: `PBIs` for the computed prefix
  basis, on every well-formed view.
* `transValsN`, `transValsN_spec`: the integers of the transition tables `E_{kh}` as a list of
  `2 ^ q` values with the equation that `img_transTab` reads.
-/

namespace TC0SubExp.Uniform.Side

open Matrix BlockProduct CertFO Certified

/-! ## Sublists by index -/

section Sublists

variable {α β : Type*}

@[blueprint "uni:bview-sub-at"
  (statement := /-- The $m$-th sublist of a list $l=(a_0,\dots,a_{k-1})$: the elements $a_i$ with
    bit $i$ of $m$ equal to $1$, in their order. -/)]
def subAt : List α → ℕ → List α
  | [], _ => []
  | a :: l, m => if m.testBit 0 then a :: subAt l (m / 2) else subAt l (m / 2)

@[blueprint "uni:bview-map-range-two-mul"
  (statement := /-- $(f(0),\dots,f(2K-1))$ is the concatenation of the pairs
    $(f(2i),f(2i+1))$, $i<K$. -/)]
theorem map_range_two_mul_pairs (f : ℕ → β) (K : ℕ) :
    (List.range (2 * K)).map f = (List.range K).flatMap fun i => [f (2 * i), f (2 * i + 1)] := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ, List.map_append, List.map_append, ih, List.flatMap_append]
    simp

@[blueprint "uni:bview-sublists-sub-at"
  (statement := /-- The sublists of a list $l$ in the order of \texttt{List.sublists} are the
    $m$-th sublists, $m<2^{|l|}$. -/)]
theorem sublists_eq_map_subAt (l : List α) :
    l.sublists = (List.range (2 ^ l.length)).map (subAt l) := by
  induction l with
  | nil => simp [subAt]
  | cons a l ih =>
    rw [List.sublists_cons, ih, List.length_cons, pow_succ', map_range_two_mul_pairs]
    change List.flatMap (fun x => [x, a :: x]) (List.map (subAt l) _) = _
    rw [List.flatMap_map]
    congr 1
    funext i
    simp [subAt, Nat.testBit_zero, Nat.mul_add_div]

@[blueprint "uni:bview-sub-at-map"
  (statement := /-- The $m$-th sublist commutes with maps. -/)]
theorem subAt_map (f : α → β) : ∀ (l : List α) (m : ℕ), subAt (l.map f) m = (subAt l m).map f
  | [], _ => rfl
  | a :: l, m => by
    simp only [List.map_cons, subAt, subAt_map f l]
    split <;> rfl

@[blueprint "uni:bview-sub-at-z"
  (statement := /-- The closed form of the $m$-th sublist: the elements of the list paired with
    their positions, filtered by the bits of $m$. -/)]
def subAtZ (l : List ℕ) (m : ℕ) : List ℕ :=
  ((l.zip (List.range l.length)).filter fun p => m.testBit p.2).map Prod.fst

@[blueprint "uni:bview-sub-at-eq"
  (statement := /-- The $m$-th sublist is its closed form. -/)]
theorem subAt_eq_subAtZ : ∀ (l : List ℕ) (m : ℕ), subAt l m = subAtZ l m
  | [], _ => rfl
  | a :: l, m => by
    have ih := subAt_eq_subAtZ l (m / 2)
    have hz : (a :: l).zip (List.range (a :: l).length) =
        (a, 0) :: (l.zip (List.range l.length)).map fun p => (p.1, p.2 + 1) := by
      rw [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, List.zip_map_right]
      rfl
    have hf : ((l.zip (List.range l.length)).map fun p => (p.1, p.2 + 1)).filter
        (fun p => m.testBit p.2) = ((l.zip (List.range l.length)).filter
          fun p => (m / 2).testBit p.2).map fun p => (p.1, p.2 + 1) := by
      rw [List.filter_map]
      congr 1
      refine List.filter_congr fun p _ => ?_
      simp [Function.comp, Nat.testBit_div_two]
    simp only [subAt, subAtZ, hz, List.filter_cons, hf, ih, subAtZ]
    split <;> simp_all [Function.comp_def]

end Sublists

/-! ## Candidates as lists of values -/

section Candidates

variable (ℓ : CertFO.LView)

@[blueprint "uni:bview-set-asg-n"
  (statement := /-- The list of the values on the variables $0,\dots,n-1$ of the assignment that
    is $1$ exactly on the elements of a list $S$. -/)]
def setAsgN (n : ℕ) (S : List ℕ) : List Bool := (List.range n).map fun v => decide (v ∈ S)

@[blueprint "uni:bview-cand-n"
  (statement := /-- The candidate number $m$ of the extension of a prefix $p$ of length $j$: the
    mixed assignment $(p_{<j},(x_S)_{\ge j})$ for the $m$-th sublist $S$ of the variables of the
    block $j$, as its list of values. -/)]
def candN (j : ℕ) (p : List Bool) (m : ℕ) : List Bool :=
  mixN ℓ j p (setAsgN ℓ.2.length (subAtZ (ℓ.blockVarsN j) m))

@[blueprint "uni:bview-ext-cands-n"
  (statement := /-- The candidates of the extension of a list of prefixes of length $j$, as lists
    of values: for every prefix the candidates number $m<\min(N,2^{|X_j|})$. -/)]
def extCandsN (N j : ℕ) (pre : List (List Bool)) : List (List Bool) :=
  pre.flatMap fun p => (List.range (min N (2 ^ (ℓ.blockVarsN j).length))).map (candN ℓ j p)

end Candidates

@[blueprint "uni:bview-map-fin-range-get"
  (statement := /-- A list is the list of its entries at the positions $0,\dots,|l|-1$. -/)]
theorem map_finRange_getElem {α : Type*} (l : List α) :
    (List.finRange l.length).map (fun i => l[i]) = l :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

@[blueprint "uni:bview-zip-with-fin-range"
  (statement := /-- Zipping a list indexed by the positions of $l$ with $l$. -/)]
theorem zipWith_map_finRange {α β γ : Type*} (l : List β) (f : Fin l.length → α)
    (g : α → β → γ) :
    List.zipWith g ((List.finRange l.length).map f) l =
      (List.finRange l.length).map fun i => g (f i) l[i] :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

/-- The list of the values of an assignment of the variables `0, …, n - 1`. -/
@[blueprint "uni:bview-to-l"
  (statement := /-- The list of the values of an assignment of $\{0,\dots,n-1\}$. -/)]
def toL {n : ℕ} (x : Fin n → Bool) : List Bool := (List.finRange n).map x

@[blueprint "uni:bview-get-d-to-l"
  (statement := /-- The entry $v$ of the list of the values of $x$ is $x(v)$. -/)]
theorem getD_toL {n : ℕ} (x : Fin n → Bool) (v : Fin n) : (toL x).getD v false = x v := by
  simp [toL, List.getD_eq_getElem?_getD]

@[blueprint "uni:bview-length-to-l"
  (statement := /-- The list of the values of an assignment of $\{0,\dots,n-1\}$ has length
    $n$. -/)]
theorem length_toL {n : ℕ} (x : Fin n → Bool) : (toL x).length = n := by simp [toL]

section Layout

variable (ℓ : CertFO.LView) (h : ℓ.OK)

@[blueprint "uni:bview-finenum-fin"
  (statement := /-- The enumeration of $\{0,\dots,n-1\}$ lists $0,\dots,n-1$. -/)]
theorem finEnum_toList_fin (n : ℕ) : FinEnum.toList (Fin n) = List.finRange n := enum_fin n

@[blueprint "uni:bview-block-vars-val"
  (statement := /-- The variables of the block $j$ of the layout of a well-formed view (in the
    enumeration of the variables) are, as numbers, the variables of the block $j$ of the
    view, for every $j\in\mathbb N$. -/)]
theorem map_val_blockVars (j : ℕ) :
    (Side.blockVars (ℓ.blk h) j).map Fin.val = ℓ.blockVarsN j := by
  rw [Side.blockVars, finEnum_toList_fin, LView.blockVarsN, ← map_val_finRange, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [LView.blk, List.getD_eq_getElem?_getD, Function.comp_apply]
  simp only [List.getElem?_eq_getElem x.isLt, Option.getD_some]
  exact decide_eq_decide.mpr Iff.rfl

include h in
@[blueprint "uni:bview-block-vars-n-ge"
  (statement := /-- A well-formed view has no variable in a block $j\ge L$. -/)]
theorem blockVarsN_of_ge {j : ℕ} (hj : ℓ.1 ≤ j) : ℓ.blockVarsN j = [] := by
  rw [LView.blockVarsN, List.filter_eq_nil_iff]
  intro x hx
  have hx' := List.mem_range.1 hx
  have := h _ (List.getElem_mem hx')
  simp [List.getD_eq_getElem?_getD, hx']
  omega

@[blueprint "uni:bview-to-l-set-asg"
  (statement := /-- The values of the assignment $x_S$ of a sublist $S$ of variables are the
    values of the assignment of the list of their numbers. -/)]
theorem toL_setAsg (S : List (Fin ℓ.2.length)) :
    toL (setAsg S) = setAsgN ℓ.2.length (S.map Fin.val) := by
  rw [toL, setAsgN, ← map_val_finRange, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp [setAsg, Fin.val_inj]

@[blueprint "uni:bview-cand-n-eq"
  (statement := /-- The candidate number $m$ of the extension of a prefix $p$ is the mixed
    assignment of $p$ with the $m$-th sublist of the variables of the block $j$. -/)]
theorem candN_eq (j : ℕ) (pre : Fin ℓ.2.length → Bool) (m : ℕ) :
    candN ℓ j (toL pre) m =
      toL (Layout.mix (ℓ.blk h) j pre (setAsg (subAt (Side.blockVars (ℓ.blk h) j) m))) := by
  simp only [candN]
  rw [toL, toL, map_mix]
  congr 1
  rw [← toL, toL_setAsg, ← subAt_map, map_val_blockVars ℓ h, subAt_eq_subAtZ]

@[blueprint "uni:bview-ext-cands-n-eq"
  (statement := /-- If there is no prefix or $2^{|X_j|}\le N$, the candidates of the extension
    of a list of prefixes, as lists of values, are the candidates \texttt{extCands} of the
    prefixes. -/)]
theorem extCandsN_eq {N : ℕ} (j : ℕ) {r : ℕ} (pre : Fin r → Fin ℓ.2.length → Bool)
    (hN : r = 0 ∨ 2 ^ (ℓ.blockVarsN j).length ≤ N) :
    extCandsN ℓ N j ((List.finRange r).map fun k => toL (pre k)) =
      (extCands (ℓ.blk h) j pre).map toL := by
  rcases hN with rfl | hN
  · simp [extCandsN, extCands]
  rw [extCandsN, extCands, List.flatMap_map, List.map_flatMap, min_eq_right hN]
  congr 1
  funext k
  rw [sublists_eq_map_subAt, List.map_map, List.map_map, ← map_val_blockVars ℓ h,
    List.length_map]
  refine List.map_congr_left fun m _ => ?_
  exact candN_eq ℓ h j (pre k) m

end Layout

/-! ## Reachable vectors from lists of values -/

section Vectors

variable (ℓ : CertFO.LView)

@[blueprint "uni:bview-diag-n"
  (statement := /-- The entry of the diagonal $D_k$ at an assignment given by its list of values
    $y$, for a term with the view $a$: the entry of the table of the block $k$ at the values of
    $y$ on the variables of the block. -/)]
def diagN (k : ℕ) (y : List Bool) (a : ℤ × List (List ℤ)) : ℤ :=
  tabAt (ℓ.blockVarsN k).length (a.2.getD k []) ((ℓ.blockVarsN k).map fun v => y.getD v false)

@[blueprint "uni:bview-vec-n"
  (statement := /-- The entry of the reachable vector $v_j$ at an assignment given by its list of
    values, for a term with the view $a$: the product of the diagonal entries of the blocks
    $k<\min(j,L)$. -/)]
def vecN (j : ℕ) (y : List Bool) (a : ℤ × List (List ℤ)) : ℤ :=
  ((List.range (min j ℓ.1)).map fun k => diagN ℓ k y a).prod

@[blueprint "uni:bview-vec-row-n"
  (statement := /-- The reachable vector $v_j$ at an assignment given by its list of values, over
    the terms of a view. -/)]
def vecRowN (t : TView) (j : ℕ) (y : List Bool) : List ℤ := t.map (vecN ℓ j y)

variable {ℓ} {h : ℓ.OK}

@[blueprint "uni:bview-diag-n-eq"
  (statement := /-- If the term $i$ of a representation in the layout of a view has the view
    $a$, the diagonal entry from the lists is $D_k(x)_{ii}$, for $k<L$. -/)]
theorem diagN_eq {ι : Type*} {F : BlockProduct (ℓ.blk h) ι} {i : ι} {a : ℤ × List (List ℤ)}
    (hF : TermIs ℓ h F i a) {k : ℕ} (hk : k < ℓ.1) (x : Fin ℓ.2.length → Bool) :
    diagN ℓ k (toL x) a = F.diag k x i := by
  have hk' := hF.2 ⟨k, hk⟩
  rw [F.diag_of_lt hk, hk'.2 x, diagN, tabAt_eq hk'.1 (by simp)]
  congr 1
  rw [← LView.map_blockVars ℓ h ⟨k, hk⟩, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  exact getD_toL x v

@[blueprint "uni:bview-vec-n-eq"
  (statement := /-- If the term $i$ of a representation in the layout of a view has the view
    $a$, the vector entry from the lists is $v_j(x)_i$. -/)]
theorem vecN_eq {ι : Type*} {F : BlockProduct (ℓ.blk h) ι} {i : ι} {a : ℤ × List (List ℤ)}
    (hF : TermIs ℓ h F i a) (x : Fin ℓ.2.length → Bool) : ∀ j : ℕ,
    vecN ℓ j (toL x) a = F.vec j x i
  | 0 => by simp [vecN, F.vec_zero]
  | j + 1 => by
    rw [F.vec_succ, ← vecN_eq hF x j]
    by_cases hj : j < ℓ.1
    · rw [vecN, vecN, show min (j + 1) ℓ.1 = min j ℓ.1 + 1 by omega, List.range_succ,
        List.map_append, List.prod_append, show min j ℓ.1 = j by omega]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [diagN_eq hF hj, mul_comm]
    · rw [F.diag_of_ge (by omega), one_mul, vecN, vecN,
        show min (j + 1) ℓ.1 = min j ℓ.1 by omega]

@[blueprint "uni:bview-vec-row-n-eq"
  (statement := /-- For the representation of a well-formed view, the vector from the lists is
    the list of the entries of $v_j(x)$ over the terms. -/)]
theorem vecRowN_eq {t : TView} (ht : TView.WF ℓ t) (j : ℕ) (x : Fin ℓ.2.length → Bool) :
    vecRowN ℓ t j (toL x) = (FinEnum.toList (Fin t.length)).map ((ofView ℓ h t).vec j x) := by
  rw [finEnum_toList_fin, vecRowN]
  conv_lhs => rw [← map_finRange_getElem t]
  rw [List.map_map]
  exact List.map_congr_left fun i _ => vecN_eq (termIs_ofView ht i) x j

end Vectors

/-! ## The basis selection of a list of candidates -/

section Select

variable (ℓ : CertFO.LView)

@[blueprint "uni:bview-sel-step"
  (statement := /-- The basis selection of a list of candidates $y_0,\dots,y_{c-1}$ (lists of
    values) at the length $j$: the elimination on lists of the $c\times|t|$ table of the vectors
    $v_j(y_a)$; the prefixes are the candidates of the pivot rows, the rows are the pivot
    columns. -/)]
def selStep (t : TView) (j : ℕ) (cands : List (List Bool)) : List (List Bool) × List ℕ :=
  ((selL cands.length t.length (cands.map (vecRowN ℓ t j))).1.map fun a => cands.getD a [],
    (selL cands.length t.length (cands.map (vecRowN ℓ t j))).2)

variable {ℓ}

@[blueprint "uni:bview-pb-rows"
  (statement := /-- The prefixes of a prefix basis of a representation with the terms
    $\{0,\dots,m-1\}$, as lists of values, and its rows, as numbers. -/)]
def pbRows {h : ℓ.OK} {m : ℕ} {F : BlockProduct (ℓ.blk h) (Fin m)} {j : ℕ}
    (B : F.PrefixBasis j) : List (List Bool) × List ℕ :=
  ((List.finRange B.rank).map fun k => toL (B.pre k), (List.finRange B.rank).map fun k => B.row k)

@[blueprint "uni:bview-val-get-fin-enum"
  (statement := /-- The entry $i$ of the enumeration of $\{0,\dots,m-1\}$ is $i$. -/)]
theorem val_getElem_finEnum {m i : ℕ} (hi : i < (FinEnum.toList (Fin m)).length) :
    ((FinEnum.toList (Fin m))[i]'hi : ℕ) = i := by
  rw [List.getElem_of_eq (finEnum_toList_fin m)]
  simp

@[blueprint "uni:bview-sel-step-eq"
  (statement := /-- For the representation of a well-formed view and a list of candidates whose
    vectors span every reachable vector of length $j$: the basis selection on lists of the
    candidates gives the prefixes and the rows of \texttt{basisOfCands}. -/)]
theorem selStep_eq (h : ℓ.OK) {t : TView} (ht : TView.WF ℓ t) (j : ℕ)
    (cands : List (Fin ℓ.2.length → Bool)) (hc) :
    selStep ℓ t j (cands.map toL) = pbRows (basisOfCands (ofView ℓ h t) j cands hc) := by
  set v : Fin cands.length → Fin t.length → ℤ := fun a => (ofView ℓ h t).vec j cands[a]
  have hv : (cands.map toL).map (vecRowN ℓ t j) =
      (List.finRange cands.length).map fun a => (FinEnum.toList (Fin t.length)).map (v a) := by
    rw [List.map_map]
    conv_lhs => rw [← map_finRange_getElem cands]
    rw [List.map_map]
    exact List.map_congr_left fun a _ => vecRowN_eq ht j cands[a]
  have hsel := selL_eq (FinEnum.toList (Fin t.length)) v
  have hlen : (FinEnum.toList (Fin t.length)).length = t.length := by
    simp [finEnum_toList_fin]
  rw [hlen] at hsel
  have inv := selState_inv (FinEnum.toList (Fin t.length)) v
  simp only [selStep, List.length_map, hv, hsel]
  refine Prod.ext ?_ ?_
  · apply List.ext_getElem
    · simp only [List.length_map, pbRows, List.length_finRange]
      rfl
    intro k h1 h2
    have h1' : k < (selState (FinEnum.toList (Fin t.length)) v).pivotRows.length := by
      simpa using h1
    have hk : (selState (FinEnum.toList (Fin t.length)) v).pivotRows[k] < cands.length :=
      inv.row_lt _ (List.getElem_mem _)
    simp only [List.getElem_map, pbRows, List.getElem_finRange]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    rfl
  · apply List.ext_getElem
    · simp only [List.length_map, pbRows, List.length_finRange]
      exact inv.len_eq.symm
    intro k h1 h2
    simp only [pbRows, List.getElem_map, List.getElem_finRange]
    exact (val_getElem_finEnum _).symm

end Select

/-! ## The fold over the levels -/

section Fold

variable (ℓ : CertFO.LView)

@[blueprint "uni:bview-cells-n"
  (statement := /-- The number of table cells of a terms view: the total length of its lists of
    values. -/)]
def cellsN (t : TView) : ℕ := (t.map fun a => (a.2.map List.length).sum).sum

@[blueprint "uni:bview-pb-start"
  (statement := /-- The prefixes and rows of length $0$: the basis selection of the single
    candidate $x=0$. -/)]
def pbStart (t : TView) : List (List Bool) × List ℕ :=
  selStep ℓ t 0 [List.replicate ℓ.2.length false]

@[blueprint "uni:bview-pb-step"
  (statement := /-- The step of the fold over the levels: from the prefixes of length $k$, the
    basis selection of length $k+1$ of the candidates of their extension (at most $N$ sublists
    per prefix). -/)]
def pbStep (t : TView) (N : ℕ) (st : List (List Bool) × List ℕ) (k : ℕ) :
    List (List Bool) × List ℕ :=
  selStep ℓ t (k + 1) (extCandsN ℓ N k st.1)

@[blueprint "uni:bview-pb-state"
  (statement := /-- \textbf{The prefix bases of a view, level by level.} The left fold of the
    step over the levels $0,\dots,j-1$ from the prefixes of length $0$, with
    $N=\mathrm{cells}(t)+1$. -/)]
def pbState (t : TView) (j : ℕ) : List (List Bool) × List ℕ :=
  (List.range j).foldl (pbStep ℓ t (cellsN t + 1)) (pbStart ℓ t)

variable {ℓ}

@[blueprint "uni:bview-two-pow-le-cells"
  (statement := /-- For a nonempty well-formed terms view, $2^{|X_j|}\le\mathrm{cells}(t)+1$ for
    every $j$. -/)]
theorem two_pow_le_cellsN (h : ℓ.OK) {t : TView} (ht : TView.WF ℓ t) (hne : t ≠ []) (j : ℕ) :
    2 ^ (ℓ.blockVarsN j).length ≤ cellsN t + 1 := by
  by_cases hj : j < ℓ.1
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil t hne
    obtain ⟨hl, hw⟩ := ht a ha
    rw [← hw j hj]
    have hm : a.2.getD j [] ∈ a.2 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have h1 : (a.2.getD j []).length ≤ (a.2.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hm)
    have h2 : (a.2.map List.length).sum ≤ cellsN t :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℤ × List (List ℤ) =>
        (a.2.map List.length).sum) ha)
    omega
  · rw [blockVarsN_of_ge ℓ h (by omega)]
    simp

@[blueprint "uni:bview-pb-state-eq"
  (statement := /-- \textbf{The fold computes the prefix bases.} For a well-formed view, the
    state of the fold after $j$ levels is the list of the prefixes (as lists of values) and of
    the rows of the computed prefix basis $\mathrm{prefixBasisOf}(F,j)$ of the representation
    $F$ of the view. -/)]
theorem pbState_eq (h : ℓ.OK) {t : TView} (ht : TView.WF ℓ t) :
    ∀ j : ℕ, pbState ℓ t j = pbRows (prefixBasisOf (ofView ℓ h t) j)
  | 0 => by
    have e : [List.replicate ℓ.2.length false] =
        [fun _ : Fin ℓ.2.length => false].map toL := by
      simp [toL, List.map_const']
    rw [pbState, List.range_zero, List.foldl_nil, pbStart, e]
    exact selStep_eq h ht 0 [fun _ => false] fun _ =>
      Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | j + 1 => by
    rw [pbState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← pbState,
      pbState_eq h ht j, pbStep, pbRows, extCandsN_eq ℓ h j]
    · exact selStep_eq h ht (j + 1) _ (extCands_span _ (prefixBasisOf (ofView ℓ h t) j))
    · rcases Nat.eq_zero_or_pos (prefixBasisOf (ofView ℓ h t) j).rank with hr | hr
      · exact Or.inl hr
      · refine Or.inr (two_pow_le_cellsN h ht ?_ j)
        have := (prefixBasisOf (ofView ℓ h t) j).rank_le_card
        rw [Fintype.card_fin] at this
        intro he
        simp [he] at this
        omega

end Fold

/-! ## The first-order datum of a prefix basis -/

section View

variable (ℓ : CertFO.LView)

@[blueprint "uni:bview-vecs-n"
  (statement := /-- The columns $v_j(p_h)$ of $B_j$ for a list of prefixes (lists of values),
    each over the terms of a view. -/)]
def vecsN (t : TView) (j : ℕ) (pre : List (List Bool)) : List (List ℤ) := pre.map (vecRowN ℓ t j)

@[blueprint "uni:bview-sq-n"
  (statement := /-- The rows $k$ of the square matrix $C_j=(v_j(p_h)_{i_k})_{k,h}$ from the
    columns of $B_j$ and the list of the rows $i_k$. -/)]
def sqN (vecs : List (List ℤ)) (cols : List ℕ) : List (List ℤ) :=
  cols.map fun i => vecs.map fun w => w.getD i 0

@[blueprint "uni:bview-inv-n"
  (statement := /-- The rows of $M_j$ from the rows of the adjugate of $C_j$ and the list of the
    rows $i_k$: $(M_j)_{hi}=\sum_{k:\,i_k=i}\operatorname{adj}(C_j)_{hk}$, $i<m$. -/)]
def invN (m : ℕ) (cols : List ℕ) (adj : List (List ℤ)) : List (List ℤ) :=
  adj.map fun arow => (List.range m).map fun i =>
    (List.zipWith (fun c a => if c = i then a else 0) cols arow).sum

@[blueprint "uni:bview-proj-n"
  (statement := /-- The rows of $P_j=B_jM_j$ from the columns of $B_j$ and the rows of $M_j$:
    $(P_j)_{ii'}=\sum_h(B_j)_{ih}(M_j)_{hi'}$, $i,i'<m$. -/)]
def projN (m : ℕ) (vecs inv : List (List ℤ)) : List (List ℤ) :=
  (List.range m).map fun i => (List.range m).map fun i' =>
    (List.zipWith (fun w r => w.getD i 0 * r.getD i' 0) vecs inv).sum

@[blueprint "uni:bview-pb-view-of"
  (statement := /-- The first-order datum of the prefixes and rows of a prefix basis: the
    prefixes, $\Delta_j=\det C_j$ (by \texttt{detL}), the rows of $M_j$ (from the adjugate on
    lists) and the rows of $P_j$. -/)]
def pbViewOf (t : TView) (j : ℕ) (st : List (List Bool) × List ℕ) : PBView :=
  (st.1, detL st.1.length (sqN (vecsN ℓ t j st.1) st.2),
    invN t.length st.2 (adjTabL st.1.length (sqN (vecsN ℓ t j st.1) st.2)),
    projN t.length (vecsN ℓ t j st.1)
      (invN t.length st.2 (adjTabL st.1.length (sqN (vecsN ℓ t j st.1) st.2))))

@[blueprint "uni:bview-pb-view"
  (statement := /-- \textbf{The view of the computed prefix basis.} The first-order datum of the
    state of the fold after $j$ levels. -/)]
def pbView (t : TView) (j : ℕ) : PBView := pbViewOf ℓ t j (pbState ℓ t j)

variable {ℓ}

section Basis

variable {h : ℓ.OK} {t : TView} {j : ℕ} (B : (ofView ℓ h t).PrefixBasis j)

@[blueprint "uni:bview-vecs-n-eq"
  (statement := /-- The columns from the lists are the columns of $B_j$. -/)]
theorem vecsN_eq (ht : TView.WF ℓ t) :
    vecsN ℓ t j (pbRows B).1 =
      (List.finRange B.rank).map fun k => (List.finRange t.length).map
        ((ofView ℓ h t).vec j (B.pre k)) := by
  rw [vecsN, pbRows, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  rw [Function.comp_apply, vecRowN_eq ht, finEnum_toList_fin]

@[blueprint "uni:bview-mat-l-sq"
  (statement := /-- The square matrix read from the lists is $C_j$. -/)]
theorem matL_sqN (ht : TView.WF ℓ t) :
    matL B.rank (sqN (vecsN ℓ t j (pbRows B).1) (pbRows B).2) = B.sq := by
  ext k k'
  rw [vecsN_eq B ht]
  simp [matL, entryL, sqN, pbRows, List.getD_eq_getElem?_getD, PrefixBasis.sq]

@[blueprint "uni:bview-pb-view-of-den"
  (statement := /-- The denominator from the lists is $\Delta_j$. -/)]
theorem pbViewOf_den (ht : TView.WF ℓ t) : (pbViewOf ℓ t j (pbRows B)).2.1 = B.den := by
  have hl : (pbRows B).1.length = B.rank := by simp [pbRows]
  rw [pbViewOf]
  simp only
  rw [hl, detL_eq, matL_sqN B ht]
  rfl

@[blueprint "uni:bview-pb-view-of-inv"
  (statement := /-- The rows of $M_j$ from the lists are the rows of $M_j$. -/)]
theorem pbViewOf_inv (ht : TView.WF ℓ t) :
    (pbViewOf ℓ t j (pbRows B)).2.2.1 =
      (List.finRange B.rank).map fun k => (List.finRange t.length).map (B.inv k) := by
  have hl : (pbRows B).1.length = B.rank := by simp [pbRows]
  rw [pbViewOf]
  simp only
  rw [hl]
  apply List.ext_getElem (by simp [invN, adjTabL, tabL])
  intro a h1 h2
  have ha : a < B.rank := by simpa using h2
  apply List.ext_getElem (by simp [invN, adjTabL, tabL])
  intro i h3 h4
  have hi : i < t.length := by simpa using h4
  simp only [invN, adjTabL, tabL, List.getElem_map, List.getElem_range, List.getElem_finRange]
  simp only [PrefixBasis.inv, of_apply]
  rw [Fin.sum_univ_def, pbRows, ← map_val_finRange B.rank,
    List.map_map, List.zipWith_map, List.zipWith_self]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  have hsq : matL B.rank (sqN (vecsN ℓ t j ((List.finRange B.rank).map fun k => toL (B.pre k)))
      ((List.finRange B.rank).map fun k => (B.row k : ℕ))) = B.sq := matL_sqN B ht
  rw [adjL_eq B.rank _ ⟨a, ha⟩ k, hsq]
  by_cases hk : (B.row k : ℕ) = i
  · rw [ite_eq_left hk, ite_eq_left (Fin.ext (by simpa using hk))]
    rfl
  · rw [ite_eq_right hk, ite_eq_right fun e => hk (by rw [e]; simp)]

@[blueprint "uni:bview-pb-view-of-proj"
  (statement := /-- The rows of $P_j$ from the lists are the rows of $P_j$. -/)]
theorem pbViewOf_proj (ht : TView.WF ℓ t) :
    (pbViewOf ℓ t j (pbRows B)).2.2.2 =
      (List.finRange t.length).map fun i => (List.finRange t.length).map (B.proj i) := by
  have hinv := pbViewOf_inv B ht
  rw [pbViewOf] at hinv ⊢
  simp only at hinv ⊢
  rw [hinv, vecsN_eq B ht]
  apply List.ext_getElem (by simp [projN])
  intro i h1 h2
  have hi : i < t.length := by simpa using h2
  apply List.ext_getElem (by simp [projN])
  intro i' h3 h4
  have hi' : i' < t.length := by simpa using h4
  simp only [projN, List.getElem_map, List.getElem_range, List.getElem_finRange,
    List.zipWith_map, List.zipWith_self]
  rw [← PrefixBasis.proj_eq_sum]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  simp [List.getD_eq_getElem?_getD, hi, hi', PrefixBasis.mat]

@[blueprint "uni:bview-pb-is-of"
  (statement := /-- For every prefix basis $B$ of the representation of a well-formed view, the
    first-order datum computed from the prefixes and rows of $B$ is the view of $B$. -/)]
theorem pbIs_pbViewOf (ht : TView.WF ℓ t) :
    PBIs ℓ h (ofView ℓ h t) B (pbViewOf ℓ t j (pbRows B)) := by
  refine ⟨rfl, (pbViewOf_den B ht).symm, ?_, ?_⟩
  · rw [pbViewOf_inv B ht, enum_fin]
  · rw [pbViewOf_proj B ht, enum_fin]

end Basis

@[blueprint "uni:bview-pb-is"
  (statement := /-- \textbf{The producer of the prefix bases.} For a well-formed view $(\ell,t)$
    and every $j$, $\mathrm{pbView}(\ell,t,j)$ is the view of the computed prefix basis
    $\mathrm{prefixBasisOf}(F,j)$ of the representation $F$ of the view. -/)]
theorem pbIs_pbView (h : ℓ.OK) {t : TView} (ht : TView.WF ℓ t) (j : ℕ) :
    PBIs ℓ h (ofView ℓ h t) (prefixBasisOf (ofView ℓ h t) j) (pbView ℓ t j) := by
  rw [pbView, pbState_eq h ht]
  exact pbIs_pbViewOf _ ht

end View

/-! ## The integers of the transition tables -/

section Trans

variable (ℓ : CertFO.LView)

@[blueprint "uni:bview-trans-at"
  (statement := /-- The entry $(M_{j+1}D_j(a)B_j)_{k'k}$ at an assignment $a$ of the variables of
    the block $j$, from the row $k'$ of $M_{j+1}$ (over the terms) and the prefix $p_{j,k}$ (a
    list of values): $\sum_i(M_{j+1})_{k'i}\,f_{ij}(a)\,v_j(p_{j,k})_i$. -/)]
def transAt (t : TView) (j : ℕ) (pre : List Bool) (irow : List ℤ) (a : List Bool) : ℤ :=
  (List.zipWith (fun c ai => c * (tabAt (ℓ.blockVarsN j).length (ai.2.getD j []) a *
    vecN ℓ j pre ai)) irow t).sum

@[blueprint "uni:bview-trans-vals"
  (statement := /-- The list of the values of the transition table $E_{kk'}$: the entries
    $(M_{j+1}D_j(a)B_j)_{k'k}$ at the assignments $a^{(m)}$ of the variables of the block $j$,
    $m<\min(N,2^{|X_j|})$. -/)]
def transValsN (t : TView) (N j : ℕ) (pre : List Bool) (irow : List ℤ) : List ℤ :=
  (List.range (min N (2 ^ (ℓ.blockVarsN j).length))).map fun m =>
    transAt ℓ t j pre irow (Cert.asgIdx (ℓ.blockVarsN j).length m)

@[blueprint "uni:bview-trans-vals-of"
  (statement := /-- The values of the transition table $E_{kk'}$ from the views $p$ and $p'$ of
    prefix bases of lengths $j$ and $j+1$, with $N=\mathrm{cells}(t)+1$. -/)]
def transValsOf (t : TView) (j : ℕ) (p p' : PBView) (k k' : ℕ) : List ℤ :=
  transValsN ℓ t (cellsN t + 1) j (p.1.getD k []) (p'.2.2.1.getD k' [])

variable {ℓ}

@[blueprint "uni:bview-trans-vals-spec"
  (statement := /-- \textbf{The integers of the transition tables.} For the representation $F$ of
    a well-formed view, prefix bases $B$, $B'$ of lengths $j<L$ and $j+1$ with views $p$, $p'$, and
    $k<r_j$, $k'<r_{j+1}$: the list of values of $E_{kk'}$ has $2^{|X_j|}$ entries, and its table
    function at the values $\sigma(X_j)$ is $(M_{j+1}D_j(\sigma)B_j)_{k'k}$ for every
    assignment $\sigma$ (the hypotheses of \texttt{img\_transTab}). -/)]
theorem transValsOf_spec (h : ℓ.OK) {t : TView} (ht : TView.WF ℓ t) {j : ℕ} (hj : j < ℓ.1)
    (B : (ofView ℓ h t).PrefixBasis j) (B' : (ofView ℓ h t).PrefixBasis (j + 1)) {p p' : PBView}
    (hp : PBIs ℓ h (ofView ℓ h t) B p) (hp' : PBIs ℓ h (ofView ℓ h t) B' p')
    (k : Fin B.rank) (k' : Fin B'.rank) :
    (transValsOf ℓ t j p p' k k').length = 2 ^ (ℓ.blockVarsN j).length ∧
      ∀ σ : Fin ℓ.2.length → Bool,
        (B'.inv * (Matrix.diagonal ((ofView ℓ h t).diag j σ) * B.mat)) k' k =
          tabFun (ℓ.blockVarsN j).length (transValsOf ℓ t j p p' k k')
            ((Layout.blockVars (ℓ.blk h) ⟨j, hj⟩).map σ) := by
  set q := (ℓ.blockVarsN j).length
  have hne : t ≠ [] := by
    intro he
    subst he
    have h1 := B.rank_le_card
    simp only [Fintype.card_fin, List.length_nil] at h1
    have := k.isLt
    omega
  have hmin : min (cellsN t + 1) (2 ^ q) = 2 ^ q := min_eq_right (two_pow_le_cellsN h ht hne j)
  have htab : transValsOf ℓ t j p p' k k' =
      tabulate q (transAt ℓ t j (p.1.getD k []) (p'.2.2.1.getD k' [])) := by
    rw [transValsOf, transValsN, hmin, tabulate]
    apply List.ext_getElem (by simp [Cert.EncSize.length_assignments])
    intro m h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [asgIdx_eq_getElem (by simpa using h2)]
  refine ⟨by rw [htab]; simp [tabulate, Cert.EncSize.length_assignments], fun σ => ?_⟩
  rw [htab, tabFun_tabulate (by simp [q])]
  rw [Matrix.mul_apply, Fin.sum_univ_def, transAt, ← hp'.inv_row k', enum_fin, ← hp.pre_row k]
  rw [zipWith_map_finRange]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have hT := termIs_ofView (h := h) ht i
  have hd : (ofView ℓ h t).diag j σ i =
      tabAt q (t[i].2.getD j []) ((Layout.blockVars (ℓ.blk h) ⟨j, hj⟩).map σ) := by
    rw [(ofView ℓ h t).diag_of_lt hj, (hT.2 ⟨j, hj⟩).2 σ]
    exact (tabAt_eq (hT.2 ⟨j, hj⟩).1 (by simp)).symm
  rw [Matrix.diagonal_mul, hd, ← toL, vecN_eq hT]
  rfl

end Trans

end TC0SubExp.Uniform.Side
