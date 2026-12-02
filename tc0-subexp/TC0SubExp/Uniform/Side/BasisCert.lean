import TC0SubExp.Uniform.Side.BasisView
import TC0SubExp.Uniform.Side.FoldTools

/-!
# Certificates of the determinants, the basis selection and the prefix bases of a view

The functions of `Uniform/Side/LinAlgList.lean` and `Uniform/Side/BasisView.lean` are
polynomial-time in the abstract model for first-order certificates with integer division and
bounded folds (`[PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]`, all with machine
instances, `Uniform/Pilot/BridgeIntDiv.lean`). Every certificate holds on every input.

* `PolyTime.detL'`, `adjL'`, `adjTabL'`, `selL'`, `listSign'`: one run of the elimination on
  lists (`elimL_polyTime`) and list passes.
* `PolyTime.candN'`, `extCandsN'`, `vecRowN'`, `selStep'`: the candidates (at most `N` per
  prefix, `N` in unary), the reachable vectors (products of table lookups) and the basis
  selection of a list of candidates.
* `pbState_polyTime`: the fold over the levels, by `PolyTime.foldlPoly`; the word of the state
  is bounded by the number of terms and of variables of the view (`selStep_bound`), whatever the
  input. The number `2 ^ q` of sublists per prefix is capped by `cellsN t + 1`, the number of
  table cells of the view (in unary, as the lists of the view have it).
* `pbView_polyTime`, `transValsOf_polyTime`: the first-order datum of the computed prefix basis
  and the integers of the transition tables.
-/

namespace TC0SubExp

open Uniform.Side CertFO

/-! ## The size invariant of the basis selection -/

@[blueprint "uni:bcert-elim-l-pivots"
  (statement := /-- The elimination on lists of an $m\times n$ table finds at most $\min(m,n)$
    pivot rows, as many pivot columns, and every pivot column is below $n$. -/)]
theorem elimL_pivots (m n : ℕ) (rows : List (List ℤ)) :
    (elimL m n rows).2.2.1.length ≤ min m n ∧
      (elimL m n rows).2.2.1.length = (elimL m n rows).2.2.2.length ∧
      ∀ c ∈ (elimL m n rows).2.2.2, c < n := by
  rw [elimL_eq]
  have inv := Cslib.LinearAlgebra.bareissElim_inv (normT_wellFormed m n rows)
  exact ⟨Cslib.LinearAlgebra.bareissInv_pivotRows_length_le inv, inv.len_eq, inv.col_dim⟩

@[blueprint "uni:bcert-sel-step-bound"
  (statement := /-- \textbf{Size invariant of the basis selection.} If every candidate has at
    most $n$ values, the basis selection gives at most $|t|$ prefixes, each with at most $n$
    values, and at most $|t|$ rows, each below $|t|$. -/)]
theorem selStep_bound (ℓ : LView) (t : TView) (lev n : ℕ) (cands : List (List Bool))
    (hc : ∀ y ∈ cands, y.length ≤ n) :
    (selStep ℓ t lev cands).1.length ≤ t.length ∧
      (∀ p ∈ (selStep ℓ t lev cands).1, p.length ≤ n) ∧
      (selStep ℓ t lev cands).2.length ≤ t.length ∧
      ∀ i ∈ (selStep ℓ t lev cands).2, i < t.length := by
  obtain ⟨h1, h2, h3⟩ := elimL_pivots cands.length t.length (cands.map (vecRowN ℓ t lev))
  simp only [selStep, selL, List.length_map]
  refine ⟨by omega, fun p hp => ?_, by omega, h3⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
  rcases Nat.lt_or_ge a cands.length with ha | ha
  · rw [List.getD_eq_getElem _ _ ha]
    exact hc _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ ha]
    exact Nat.zero_le _

/-! ## The fold over the levels -/

@[blueprint "uni:bcert-foldl-inv"
  (statement := /-- A property of the start that every step establishes holds after a left
    fold. -/)]
theorem foldl_inv {β γ : Type*} (P : γ → Prop) (g : γ → β → γ) (hg : ∀ s b, P (g s b)) :
    ∀ (l : List β) (s : γ), P s → P (l.foldl g s)
  | [], _, hs => hs
  | b :: l, s, _ => foldl_inv P g hg l (g s b) (hg s b)

@[blueprint "uni:bcert-length-cand-n"
  (statement := /-- A candidate of the extension has $n$ values. -/)]
theorem length_candN (ℓ : LView) (j : ℕ) (p : List Bool) (m : ℕ) :
    (candN ℓ j p m).length = ℓ.2.length := by
  simp [candN, mixN]

@[blueprint "uni:bcert-pb-state-bound"
  (statement := /-- \textbf{The size invariant of the fold over the levels.} After any number of
    levels, the state has at most $|t|$ prefixes, each with at most $n$ values, and at most
    $|t|$ rows, each below $|t|$, for every view (no hypothesis). -/)]
theorem pbState_prefix_bound (ℓ : LView) (t : TView) (L j : ℕ) :
    let st := ((List.range L).take j).foldl (pbStep ℓ t (cellsN t + 1)) (pbStart ℓ t)
    st.1.length ≤ t.length ∧ (∀ p ∈ st.1, p.length ≤ ℓ.2.length) ∧ st.2.length ≤ t.length ∧
      ∀ i ∈ st.2, i < t.length := by
  intro st
  let P : List (List Bool) × List ℕ → Prop := fun st =>
    st.1.length ≤ t.length ∧ (∀ p ∈ st.1, p.length ≤ ℓ.2.length) ∧ st.2.length ≤ t.length ∧
      ∀ i ∈ st.2, i < t.length
  refine foldl_inv P (pbStep ℓ t (cellsN t + 1))
    (fun s k => selStep_bound ℓ t (k + 1) ℓ.2.length (extCandsN ℓ (cellsN t + 1) k s.1)
      fun y hy => ?_) _ (pbStart ℓ t)
    (selStep_bound ℓ t 0 ℓ.2.length [List.replicate ℓ.2.length false] fun y hy => ?_)
  · obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hy
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp
    exact (length_candN ℓ k p m).le
  · rw [List.mem_singleton.1 hy, List.length_replicate]

/-! ## Determinants, adjugates and basis selection -/

section LinAlg

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

@[fun_prop, blueprint "uni:bcert-elim-l"
  (statement := /-- The elimination on lists, composed with polynomial-time functions, is
    polynomial-time. -/)]
theorem elimL' {m n : α → ℕ} {rows : α → List (List ℤ)} (hm : PolyTime m) (hn : PolyTime n)
    (hr : PolyTime rows) : PolyTime fun x => elimL (m x) (n x) (rows x) :=
  comp elimL_polyTime (prodMk hm (prodMk hn hr))

@[blueprint "uni:bcert-sign-head"
  (statement := /-- The factor of the first element of a sequence in its sign is
    polynomial-time. -/)]
theorem signHead_id : PolyTime fun l : List ℕ => signHead l :=
  listCases (F := fun _ l => signHead l) (d := fun _ => (1 : ℤ))
    (f := fun _ a r => (r.map fun b => if a < b then (1 : ℤ) else -1).prod)
    (fun _ => rfl) (fun _ _ _ => rfl) id' (const 1) (by fun_prop)

@[fun_prop, blueprint "uni:bcert-list-sign"
  (statement := /-- The sign of a sequence of numbers (in unary) is polynomial-time. -/)]
theorem listSign' {l : α → List ℕ} (hl : PolyTime l) : PolyTime fun x => listSign (l x) := by
  have h : PolyTime fun x => ((l x).tails.map signHead).prod :=
    intProd (map (f := fun _ s => signHead s) (comp signHead_id (snd id')) (tails hl))
  exact h.congr fun x => (listSign_eq_tails _).symm

@[fun_prop, blueprint "uni:bcert-det-l"
  (statement := /-- \textbf{The determinant on lists is polynomial-time} (the dimension in unary,
    the entries in binary). -/)]
theorem detL' {n : α → ℕ} {rows : α → List (List ℤ)} (hn : PolyTime n) (hr : PolyTime rows) :
    PolyTime fun x => detL (n x) (rows x) := by
  unfold detL
  fun_prop

@[fun_prop, blueprint "uni:bcert-adj-l"
  (statement := /-- The adjugate entry on lists is polynomial-time. -/)]
theorem adjL' {n i j : α → ℕ} {rows : α → List (List ℤ)} (hn : PolyTime n) (hr : PolyTime rows)
    (hi : PolyTime i) (hj : PolyTime j) : PolyTime fun x => adjL (n x) (rows x) (i x) (j x) := by
  unfold adjL updRowL
  exact detL' hn (tabL' hn hn (by fun_prop))

@[fun_prop, blueprint "uni:bcert-adj-tab-l"
  (statement := /-- \textbf{The adjugate on lists is polynomial-time.} -/)]
theorem adjTabL' {n : α → ℕ} {rows : α → List (List ℤ)} (hn : PolyTime n) (hr : PolyTime rows) :
    PolyTime fun x => adjTabL (n x) (rows x) := by
  unfold adjTabL
  exact tabL' hn hn (by fun_prop)

@[fun_prop, blueprint "uni:bcert-sel-l"
  (statement := /-- \textbf{The basis selection on lists is polynomial-time.} -/)]
theorem selL' {c m : α → ℕ} {vs : α → List (List ℤ)} (hc : PolyTime c) (hm : PolyTime m)
    (hv : PolyTime vs) : PolyTime fun x => selL (c x) (m x) (vs x) := by
  unfold selL
  fun_prop

end PolyTime

@[blueprint "uni:bcert-det-l-poly-time"
  (statement := /-- \textbf{The determinant is polynomial-time.} In a model for first-order
    certificates with integer division and bounded folds, $(n,\mathit{rows})\mapsto
    \mathrm{detL}(n,\mathit{rows})$ is polynomial-time; it is the determinant of the $n\times n$
    matrix read from the rows (`uni:lal-det-l-eq`). -/)]
theorem detL_polyTime : PolyTime fun x : ℕ × List (List ℤ) => detL x.1 x.2 := by fun_prop

@[blueprint "uni:bcert-adj-tab-l-poly-time"
  (statement := /-- \textbf{The adjugate is polynomial-time:} $(n,\mathit{rows})\mapsto
    \mathrm{adjTabL}(n,\mathit{rows})$, the table of the adjugate (`uni:lal-adj-tab-l-eq`). -/)]
theorem adjTabL_polyTime : PolyTime fun x : ℕ × List (List ℤ) => adjTabL x.1 x.2 := by fun_prop

@[blueprint "uni:bcert-sel-l-poly-time"
  (statement := /-- \textbf{The basis selection is polynomial-time:} $(c,m,\mathit{vs})\mapsto
    \mathrm{selL}(c,m,\mathit{vs})$, whose components are the selected vectors and the positions
    of the selected rows of \texttt{basisSel} (`uni:lal-basis-sel-sel`,
    `uni:lal-basis-sel-row`). -/)]
theorem selL_polyTime : PolyTime fun x : ℕ × ℕ × List (List ℤ) => selL x.1 x.2.1 x.2.2 := by
  fun_prop

end LinAlg

/-! ## Candidates, vectors and the basis selection of a view -/

section Views

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:bcert-sub-at-z"
  (statement := /-- The $m$-th sublist (closed form) is polynomial-time ($m$ in unary). -/)]
theorem subAtZ' {l : α → List ℕ} {m : α → ℕ} (hl : PolyTime l) (hm : PolyTime m) :
    PolyTime fun x => subAtZ (l x) (m x) := by
  unfold subAtZ
  have hz : PolyTime fun x => (l x).zip (List.range (l x).length) :=
    (zipWithFO (f := fun _ (a b : ℕ) => (a, b)) (by fun_prop) hl (by fun_prop)).congr
      fun _ => rfl
  have hf : PolyTime fun x => ((l x).zip (List.range (l x).length)).filter
      fun p => (m x).testBit p.2 :=
    filter (p := fun x (p : ℕ × ℕ) => (m x).testBit p.2) (by fun_prop) hz
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:bcert-set-asg-n"
  (statement := /-- The values of the assignment of a list of variables are polynomial-time. -/)]
theorem setAsgN' {n : α → ℕ} {S : α → List ℕ} (hn : PolyTime n) (hS : PolyTime S) :
    PolyTime fun x => setAsgN (n x) (S x) := by
  unfold setAsgN
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:bcert-cand-n"
  (statement := /-- A candidate of the extension is polynomial-time. -/)]
theorem candN' {ℓ : α → LView} {j m : α → ℕ} {p : α → List Bool} (hℓ : PolyTime ℓ)
    (hj : PolyTime j) (hp : PolyTime p) (hm : PolyTime m) :
    PolyTime fun x => candN (ℓ x) (j x) (p x) (m x) := by
  unfold candN
  have := blockVarsN_polyTime hℓ hj
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:bcert-ext-cands-n"
  (statement := /-- The candidates of the extension of a list of prefixes are polynomial-time
    ($N$ in unary). -/)]
theorem extCandsN' {ℓ : α → LView} {N j : α → ℕ} {pre : α → List (List Bool)}
    (hℓ : PolyTime ℓ) (hN : PolyTime N) (hj : PolyTime j) (hp : PolyTime pre) :
    PolyTime fun x => extCandsN (ℓ x) (N x) (j x) (pre x) := by
  unfold extCandsN
  have hmin : PolyTime fun x => min (N x) (2 ^ ((ℓ x).blockVarsN (j x)).length) :=
    minPow hN (const 2) (by fun_prop)
  exact flatMap (f := fun x p => (List.range (min (N x) (2 ^ ((ℓ x).blockVarsN (j x)).length))).map
    (candN (ℓ x) (j x) p)) (map (f := fun (q : α × List Bool) m => candN (ℓ q.1) (j q.1) q.2 m)
      (by fun_prop) (range (comp hmin (fst id')))) hp

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:bcert-diag-n"
  (statement := /-- A diagonal entry from the lists is polynomial-time. -/)]
theorem diagN' {ℓ : α → LView} {k : α → ℕ} {y : α → List Bool} {a : α → ℤ × List (List ℤ)}
    (hℓ : PolyTime ℓ) (hk : PolyTime k) (hy : PolyTime y) (ha : PolyTime a) :
    PolyTime fun x => diagN (ℓ x) (k x) (y x) (a x) := by
  unfold diagN
  fun_prop

@[fun_prop, blueprint "uni:bcert-vec-n"
  (statement := /-- An entry of a reachable vector from the lists is polynomial-time. -/)]
theorem vecN' {ℓ : α → LView} {j : α → ℕ} {y : α → List Bool} {a : α → ℤ × List (List ℤ)}
    (hℓ : PolyTime ℓ) (hj : PolyTime j) (hy : PolyTime y) (ha : PolyTime a) :
    PolyTime fun x => vecN (ℓ x) (j x) (y x) (a x) := by
  unfold vecN
  fun_prop

@[fun_prop, blueprint "uni:bcert-vec-row-n"
  (statement := /-- A reachable vector from the lists is polynomial-time. -/)]
theorem vecRowN' {ℓ : α → LView} {t : α → TView} {j : α → ℕ} {y : α → List Bool}
    (hℓ : PolyTime ℓ) (ht : PolyTime t) (hj : PolyTime j) (hy : PolyTime y) :
    PolyTime fun x => vecRowN (ℓ x) (t x) (j x) (y x) := by
  unfold vecRowN
  fun_prop

@[fun_prop, blueprint "uni:bcert-sel-step"
  (statement := /-- The basis selection of a list of candidates is polynomial-time. -/)]
theorem selStep' {ℓ : α → LView} {t : α → TView} {j : α → ℕ} {cands : α → List (List Bool)}
    (hℓ : PolyTime ℓ) (ht : PolyTime t) (hj : PolyTime j) (hc : PolyTime cands) :
    PolyTime fun x => selStep (ℓ x) (t x) (j x) (cands x) := by
  unfold selStep
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:bcert-cells-n"
  (statement := /-- The number of table cells of a terms view is polynomial-time (in unary). -/)]
theorem cellsN' {t : α → TView} (ht : PolyTime t) : PolyTime fun x => cellsN (t x) := by
  unfold cellsN
  fun_prop

@[fun_prop, blueprint "uni:bcert-pb-start"
  (statement := /-- The prefixes and rows of length $0$ are polynomial-time. -/)]
theorem pbStart' {ℓ : α → LView} {t : α → TView} (hℓ : PolyTime ℓ) (ht : PolyTime t) :
    PolyTime fun x => pbStart (ℓ x) (t x) := by
  unfold pbStart
  fun_prop

@[fun_prop, blueprint "uni:bcert-pb-step"
  (statement := /-- The step of the fold over the levels is polynomial-time. -/)]
theorem pbStep' {ℓ : α → LView} {t : α → TView} {N k : α → ℕ}
    {st : α → List (List Bool) × List ℕ} (hℓ : PolyTime ℓ) (ht : PolyTime t) (hN : PolyTime N)
    (hst : PolyTime st) (hk : PolyTime k) :
    PolyTime fun x => pbStep (ℓ x) (t x) (N x) (st x) (k x) := by
  unfold pbStep
  fun_prop

end PolyTime

@[blueprint "uni:bcert-pb-state-poly-time"
  (statement := /-- \textbf{The prefix bases of a view are polynomial-time.} In a model for
    first-order certificates with integer division and bounded folds,
    $(\ell,t,j)\mapsto\mathrm{pbState}(\ell,t,j)$ is polynomial-time ($j$ in unary); on a
    well-formed view it is the list of the prefixes and rows of the computed prefix basis of
    length $j$ (`uni:bview-pb-state-eq`). -/)]
theorem pbState_polyTime :
    PolyTime fun x : LView × TView × ℕ => pbState x.1 x.2.1 x.2.2 := by
  obtain ⟨cB, hB⟩ := codeLen_boolList_le
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  obtain ⟨cN, hN⟩ := codeLen_natList_le
  obtain ⟨cP, hP⟩ := codeLen_prod_le
  unfold pbState
  refine PolyTime.foldlPoly (l := fun x : LView × TView × ℕ => List.range x.2.2)
    (s := fun x => pbStart x.1 x.2.1) (g := fun x => pbStep x.1 x.2.1 (cellsN x.2.1 + 1))
    (by fun_prop) (by fun_prop) (by fun_prop) ⟨cB + cL + cN + cP, 2, fun x j => ?_⟩
  obtain ⟨ℓ, t, L⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := pbState_prefix_bound ℓ t L j
  set st := ((List.range L).take j).foldl (pbStep ℓ t (cellsN t + 1)) (pbStart ℓ t)
  set Q := codeLen (ℓ, t, L) + 1
  have hm : t.length + 1 ≤ Q := by
    have := (length_le_codeLen t).trans ((codeLen_fst_le t L).trans (codeLen_snd_le ℓ (t, L)))
    omega
  have hn : ℓ.2.length + 1 ≤ Q := by
    have := (length_le_codeLen ℓ.2).trans ((codeLen_snd_le ℓ.1 ℓ.2).trans
      (codeLen_fst_le ℓ (t, L)))
    omega
  have hpre : codeLen st.1 ≤ Q * (cB * Q + cL) :=
    (hL st.1 t.length (cB * (ℓ.2.length + 1)) h1 fun p hp =>
      (hB p).trans (Nat.mul_le_mul_left _ (by have := h2 p hp; omega))).trans
      (Nat.mul_le_mul (by omega) (by nlinarith))
  have hcols : codeLen st.2 ≤ cN * (Q * Q) :=
    (hN st.2 t.length t.length h3 fun i hi => (h4 i hi).le).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
  have hst : codeLen st ≤ codeLen st.1 + codeLen st.2 + cP := hP st.1 st.2
  have hQ : 1 ≤ Q := by omega
  have a1 : cL * Q ≤ cL * Q ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  have a2 : cP ≤ cP * Q ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  calc codeLen st ≤ Q * (cB * Q + cL) + cN * (Q * Q) + cP := by omega
    _ = cB * Q ^ 2 + cL * Q + cN * Q ^ 2 + cP := by ring
    _ ≤ cB * Q ^ 2 + cL * Q ^ 2 + cN * Q ^ 2 + cP * Q ^ 2 := by omega
    _ = (cB + cL + cN + cP) * Q ^ 2 := by ring

/-! ## The first-order datum and the transition tables -/

namespace PolyTime

@[fun_prop, blueprint "uni:bcert-vecs-n"
  (statement := /-- The columns of $B_j$ from the lists are polynomial-time. -/)]
theorem vecsN' {ℓ : α → LView} {t : α → TView} {j : α → ℕ} {pre : α → List (List Bool)}
    (hℓ : PolyTime ℓ) (ht : PolyTime t) (hj : PolyTime j) (hp : PolyTime pre) :
    PolyTime fun x => vecsN (ℓ x) (t x) (j x) (pre x) := by
  unfold vecsN
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:bcert-sq-n"
  (statement := /-- The square matrix $C_j$ from the lists is polynomial-time. -/)]
theorem sqN' {vecs : α → List (List ℤ)} {cols : α → List ℕ} (hv : PolyTime vecs)
    (hc : PolyTime cols) : PolyTime fun x => sqN (vecs x) (cols x) := by
  unfold sqN
  fun_prop

@[fun_prop, blueprint "uni:bcert-inv-n"
  (statement := /-- The rows of $M_j$ from the lists are polynomial-time. -/)]
theorem invN' {m : α → ℕ} {cols : α → List ℕ} {adj : α → List (List ℤ)} (hm : PolyTime m)
    (hc : PolyTime cols) (ha : PolyTime adj) : PolyTime fun x => invN (m x) (cols x) (adj x) := by
  unfold invN
  fun_prop

@[fun_prop, blueprint "uni:bcert-proj-n"
  (statement := /-- The rows of $P_j$ from the lists are polynomial-time. -/)]
theorem projN' {m : α → ℕ} {vecs inv : α → List (List ℤ)} (hm : PolyTime m)
    (hv : PolyTime vecs) (hi : PolyTime inv) : PolyTime fun x => projN (m x) (vecs x) (inv x) := by
  unfold projN
  fun_prop

@[fun_prop, blueprint "uni:bcert-pb-view-of"
  (statement := /-- The first-order datum of a list of prefixes and rows is polynomial-time. -/)]
theorem pbViewOf' {ℓ : α → LView} {t : α → TView} {j : α → ℕ}
    {st : α → List (List Bool) × List ℕ} (hℓ : PolyTime ℓ) (ht : PolyTime t) (hj : PolyTime j)
    (hst : PolyTime st) : PolyTime fun x => pbViewOf (ℓ x) (t x) (j x) (st x) := by
  unfold pbViewOf
  fun_prop

@[fun_prop, blueprint "uni:bcert-pb-state"
  (statement := /-- The fold over the levels, composed with polynomial-time functions, is
    polynomial-time. -/)]
theorem pbState' {ℓ : α → LView} {t : α → TView} {j : α → ℕ} (hℓ : PolyTime ℓ)
    (ht : PolyTime t) (hj : PolyTime j) : PolyTime fun x => pbState (ℓ x) (t x) (j x) :=
  comp (f := fun x : LView × TView × ℕ => pbState x.1 x.2.1 x.2.2)
    (g := fun x => (ℓ x, t x, j x)) pbState_polyTime (prodMk hℓ (prodMk ht hj))

@[fun_prop, blueprint "uni:bcert-pb-view"
  (statement := /-- The view of the computed prefix basis, composed with polynomial-time
    functions, is polynomial-time. -/)]
theorem pbView' {ℓ : α → LView} {t : α → TView} {j : α → ℕ} (hℓ : PolyTime ℓ)
    (ht : PolyTime t) (hj : PolyTime j) : PolyTime fun x => pbView (ℓ x) (t x) (j x) := by
  unfold pbView
  fun_prop

@[fun_prop, blueprint "uni:bcert-trans-at"
  (statement := /-- An entry of a transition matrix at an assignment is polynomial-time. -/)]
theorem transAt' {ℓ : α → LView} {t : α → TView} {j : α → ℕ} {pre a : α → List Bool}
    {irow : α → List ℤ} (hℓ : PolyTime ℓ) (ht : PolyTime t) (hj : PolyTime j)
    (hp : PolyTime pre) (hi : PolyTime irow) (ha : PolyTime a) :
    PolyTime fun x => transAt (ℓ x) (t x) (j x) (pre x) (irow x) (a x) := by
  unfold transAt
  fun_prop

@[fun_prop, blueprint "uni:bcert-trans-vals-n"
  (statement := /-- The list of values of a transition table is polynomial-time ($N$ in
    unary). -/)]
theorem transValsN' {ℓ : α → LView} {t : α → TView} {N j : α → ℕ} {pre : α → List Bool}
    {irow : α → List ℤ} (hℓ : PolyTime ℓ) (ht : PolyTime t) (hN : PolyTime N) (hj : PolyTime j)
    (hp : PolyTime pre) (hi : PolyTime irow) :
    PolyTime fun x => transValsN (ℓ x) (t x) (N x) (j x) (pre x) (irow x) := by
  unfold transValsN
  have hmin : PolyTime fun x => min (N x) (2 ^ ((ℓ x).blockVarsN (j x)).length) :=
    minPow hN (const 2) (by fun_prop)
  exact map (f := fun x m => transAt (ℓ x) (t x) (j x) (pre x) (irow x)
    (Cert.asgIdx ((ℓ x).blockVarsN (j x)).length m)) (by fun_prop) (range hmin)

@[fun_prop, blueprint "uni:bcert-trans-vals-of"
  (statement := /-- The list of values of a transition table from the views of two prefix bases
    is polynomial-time. -/)]
theorem transValsOf' {ℓ : α → LView} {t : α → TView} {j k k' : α → ℕ} {p p' : α → PBView}
    (hℓ : PolyTime ℓ) (ht : PolyTime t) (hj : PolyTime j) (hp : PolyTime p) (hp' : PolyTime p')
    (hk : PolyTime k) (hk' : PolyTime k') :
    PolyTime fun x => transValsOf (ℓ x) (t x) (j x) (p x) (p' x) (k x) (k' x) := by
  unfold transValsOf
  fun_prop

end PolyTime

@[blueprint "uni:bcert-pb-view-poly-time"
  (statement := /-- \textbf{The view of the computed prefix basis is polynomial-time.} In a model
    for first-order certificates with integer division and bounded folds,
    $(\ell,t,j)\mapsto\mathrm{pbView}(\ell,t,j)$ is polynomial-time ($j$ in unary); on a
    well-formed view it is the view of $\mathrm{prefixBasisOf}(F,j)$ (`uni:bview-pb-is`). -/)]
theorem pbView_polyTime : PolyTime fun x : LView × TView × ℕ => pbView x.1 x.2.1 x.2.2 := by
  fun_prop

@[blueprint "uni:bcert-trans-vals-of-poly-time"
  (statement := /-- \textbf{The integers of the transition tables are polynomial-time:}
    $(\ell,t,j,p,p',k,k')\mapsto\mathrm{transValsOf}(\ell,t,j,p,p',k,k')$, the list of values of
    the transition table $E_{kk'}$ (`uni:bview-trans-vals-spec`). -/)]
theorem transValsOf_polyTime :
    PolyTime fun x : (LView × TView × ℕ) × (PBView × PBView) × ℕ × ℕ =>
      transValsOf x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by
  fun_prop

end Views

end TC0SubExp
