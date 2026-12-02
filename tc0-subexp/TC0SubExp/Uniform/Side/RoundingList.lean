import Architect
import TC0SubExp.Uniform.Side.Coloring
import TC0SubExp.Uniform.Side.ElimList

/-!
# The rounding walk on first-order data

The list twin of the rounding walk `roundWalk` (`Rounding.lean`): the state is first-order data
`(D, Xs, S)`, the common denominator `D : ℤ`, the numerators `Xs : List ℤ` over the columns and
the retained rows `S : List (List ℤ)` (row vectors over the columns). One step
(`walkStepL`) is a filter (the fractional columns), one integer elimination (`kerVecL` of
`ElimList.lean`) on the retained rows restricted to the fractional columns, a scatter of the
kernel vector back to the columns, a search for the first coordinate to hit a wall
(`firstByL`, a fold) and a map; or a search for the light row and `List.erase`.

* `firstByL`: the one-pass search `firstBy` of `RoundMove.lean` as a left fold with a list
  state (at most one element); `firstByL_eq`.
* `walkStepT`: the step of `roundWalk` as a function; `roundWalk_eq_iterate`.
* `toWL`, `walkStepL_toWL`: one list step is one typed step read on the columns
  (`Xs = cols.map X`, `S = rows.map (fun i => cols.map (A i))`), for every integer matrix and
  every duplicate-free list of columns. Hence `walkL_toWL` for every number of steps and
  `roundPointL_eq` for the rounded point.
* `walkStepT_inv`, `iterate_walkStepT_inv`: the invariant of the typed walk on **every**
  integer matrix with entries at most `a` (no sign or column-sum hypothesis): `0 < D`,
  `0 ≤ X ≤ D` and the potential `D · W ^ |F|` does not increase, so that
  `D ≤ D₀ · W ^ m` after any number of steps. This is the size invariant of the certificate
  (`RoundingCert.lean`).
* `twoColoringL`, `twoColoringL_eq`: the two-colouring as a list of Booleans over the
  columns.
-/

namespace TC0SubExp.Uniform.Side

open Finset TC0SubExp.Atlas

/-! ## The one-pass search as a fold -/

section FirstL

variable {β γ : Type*}

@[blueprint "uni:rl-first-step-l"
  (statement := /-- One step of the one-pass search from the end of a list: the state is a list
    with at most one element (the current choice); an element with $\mathrm{mv}$ replaces the
    current choice unless the choice is strictly smaller for $\mathrm{lt}$. -/)]
def firstStepL (mv : β → Bool) (lt : β → β → Bool) (acc : List β) (j : β) : List β :=
  if mv j then
    match acc with
    | [] => [j]
    | k :: _ => if lt k j then [k] else [j]
  else acc

@[blueprint "uni:rl-first-by-l"
  (statement := /-- The one-pass search as a left fold over the reversed list, with a list
    state. -/)]
def firstByL (mv : β → Bool) (lt : β → β → Bool) (l : List β) : List β :=
  l.reverse.foldl (firstStepL mv lt) []

@[blueprint "uni:rl-first-by-l-eq"
  (statement := /-- The fold is the one-pass search: $\mathrm{firstByL}=$ the list of the
    result of $\mathrm{firstBy}$ (empty for none). -/)]
theorem firstByL_eq (mv : β → Bool) (lt : β → β → Bool) (l : List β) :
    firstByL mv lt l = (firstBy mv lt l).toList := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    unfold firstByL at ih ⊢
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, firstBy, firstStepL]
    by_cases hm : mv j = true
    · simp only [hm, ↓reduceIte]
      cases firstBy mv lt l with
      | none => rfl
      | some k =>
        simp only [Option.toList_some]
        split_ifs <;> rfl
    · simp [hm]

@[blueprint "uni:rl-first-by-map"
  (statement := /-- The search commutes with a map: searching the image list with tests on the
    images gives the image of the search with the pulled-back tests. -/)]
theorem firstBy_map (mv : γ → Bool) (lt : γ → γ → Bool) (φ : β → γ) :
    ∀ l : List β, firstBy mv lt (l.map φ) =
      (firstBy (fun j => mv (φ j)) (fun a b => lt (φ a) (φ b)) l).map φ
  | [] => rfl
  | j :: l => by
    simp only [List.map_cons, firstBy]
    rw [firstBy_map mv lt φ l]
    by_cases hm : mv (φ j) = true
    · simp only [hm, ↓reduceIte]
      cases firstBy (fun j => mv (φ j)) (fun a b => lt (φ a) (φ b)) l with
      | none => rfl
      | some k =>
        simp only [Option.map_some]
        split_ifs <;> rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]

@[blueprint "uni:rl-first-by-split"
  (statement := /-- The element $j_0$ found by the search stands at a position of the list
    such that every earlier element with $\mathrm{mv}$ satisfies $\mathrm{lt}(j_0,k)$ (the
    search returns the first minimal element). -/)]
theorem firstBy_split (mv : β → Bool) (lt : β → β → Bool) :
    ∀ (l : List β) (j₀ : β), firstBy mv lt l = some j₀ →
      ∃ l₁ l₂, l = l₁ ++ j₀ :: l₂ ∧ ∀ k ∈ l₁, mv k = true → lt j₀ k = true
  | [], _, h => by simp [firstBy] at h
  | j :: l, j₀, h => by
    by_cases hm : mv j = true
    · simp only [firstBy, hm, ↓reduceIte] at h
      cases hk : firstBy mv lt l with
      | none =>
        simp only [hk, Option.some.injEq] at h
        subst h
        exact ⟨[], l, rfl, by simp⟩
      | some k =>
        simp only [hk] at h
        split_ifs at h with hkj
        · simp only [Option.some.injEq] at h
          subst h
          obtain ⟨l₁, l₂, rfl, hl₁⟩ := firstBy_split mv lt l _ hk
          refine ⟨j :: l₁, l₂, rfl, fun k' hk' hmk' => ?_⟩
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact hkj
          · exact hl₁ k' hk' hmk'
        · simp only [Option.some.injEq] at h
          subst h
          exact ⟨[], l, rfl, by simp⟩
    · simp only [firstBy, hm, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨l₁, l₂, rfl, hl₁⟩ := firstBy_split mv lt l j₀ h
      refine ⟨j :: l₁, l₂, rfl, fun k' hk' hmk' => ?_⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact absurd hmk' hm
      · exact hl₁ k' hk' hmk'

@[blueprint "uni:rl-map-erase-split"
  (statement := /-- If $j_0$ stands after a prefix $l_1$ that contains neither $j_0$ nor an
    element with the same image, erasing the image of $j_0$ from the image list is the image
    of erasing $j_0$. -/)]
theorem map_erase_of_split [DecidableEq β] [BEq γ] [LawfulBEq γ] (f : β → γ)
    (l₁ l₂ : List β)
    (j₀ : β) (h₁ : j₀ ∉ l₁) (h₂ : ∀ k ∈ l₁, f k ≠ f j₀) :
    ((l₁ ++ j₀ :: l₂).map f).erase (f j₀) = ((l₁ ++ j₀ :: l₂).erase j₀).map f := by
  have h₃ : f j₀ ∉ l₁.map f := fun h => by
    obtain ⟨k, hk, hkf⟩ := List.mem_map.mp h
    exact h₂ k hk hkf
  rw [List.erase_append_right _ h₁, List.erase_cons_head, List.map_append, List.map_cons,
    List.erase_append_right _ h₃, List.erase_cons_head, List.map_append]

end FirstL

/-! ## The walk on first-order data -/

/-- A state of the walk on first-order data: the common denominator, the numerators over the
columns and the retained rows (row vectors over the columns). -/
abbrev WalkSt := ℤ × List ℤ × List (List ℤ)

@[blueprint "uni:rl-is-frac"
  (statement := /-- The numerator $x$ is fractional for the denominator $D$: $0<x<D$. -/)]
def isFrac (D x : ℤ) : Bool := decide (0 < x) && decide (x < D)

@[blueprint "uni:rl-sub-row"
  (statement := /-- The entries of a row vector at the fractional columns of $X/D$. -/)]
def subRow (D : ℤ) (Xs r : List ℤ) : List ℤ :=
  ((r.zip Xs).filter fun p => isFrac D p.2).map Prod.fst

@[blueprint "uni:rl-num-frac"
  (statement := /-- The number of fractional columns of $X/D$. -/)]
def numFrac (D : ℤ) (Xs : List ℤ) : ℕ := (Xs.filter (isFrac D)).length

@[blueprint "uni:rl-rank-frac"
  (statement := /-- The number of fractional columns of $X/D$ before column $b$. -/)]
def rankFrac (D : ℤ) (Xs : List ℤ) (b : ℕ) : ℕ := ((Xs.take b).filter (isFrac D)).length

@[blueprint "uni:rl-scatter"
  (statement := /-- A vector $w$ over the fractional columns written back over all columns:
    the entry of $w$ at the rank of $b$ for a fractional column $b$, and $0$ otherwise. -/)]
def scatter (D : ℤ) (Xs w : List ℤ) : List ℤ :=
  (List.range Xs.length).map fun b =>
    if isFrac D (Xs.getD b 0) then w.getD (rankFrac D Xs b) 0 else 0

@[blueprint "uni:rl-walk-dir"
  (statement := /-- The direction of a move: the integer kernel vector (`kerVecL`) of the
    retained rows restricted to the fractional columns, written back over all columns. -/)]
def walkDir (D : ℤ) (Xs : List ℤ) (S : List (List ℤ)) : List ℤ :=
  scatter D Xs (kerVecL S.length (numFrac D Xs) (S.map (subRow D Xs)))

@[blueprint "uni:rl-hits-l"
  (statement := /-- Of two (numerator, velocity) pairs, the first reaches its wall strictly
    before the second (integer comparison of the cross-multiplied wall times). -/)]
def hitsL (D : ℤ) (p q : ℤ × ℤ) : Bool :=
  decide (wallNum D p.1 p.2 * |q.2| < wallNum D q.1 q.2 * |p.2|)

@[blueprint "uni:rl-move-cands"
  (statement := /-- The (numerator, velocity) pairs of the fractional columns. -/)]
def moveCands (D : ℤ) (Xs v : List ℤ) : List (ℤ × ℤ) :=
  (Xs.zip v).filter fun p => isFrac D p.1

@[blueprint "uni:rl-move-case"
  (statement := /-- The move on the list of the first coordinate to hit a wall: the state
    itself for the empty list; for $(x_0,v_0)$ first, the denominator $D|v_0|$ and the
    numerators $X|v_0|+\mathrm{wallNum}(D,x_0,v_0)\,v$. -/)]
def moveCase (s : WalkSt) (v : List ℤ) : List (ℤ × ℤ) → WalkSt
  | [] => s
  | p :: _ =>
    (s.1 * |p.2|, (s.2.1.zip v).map fun q => q.1 * |p.2| + wallNum s.1 p.1 p.2 * q.2, s.2.2)

@[blueprint "uni:rl-row-w"
  (statement := /-- The weight of a row vector on the fractional columns. -/)]
def rowW (D : ℤ) (Xs r : List ℤ) : ℤ := (subRow D Xs r).sum

@[blueprint "uni:rl-drop-case"
  (statement := /-- Dropping the row found by the search: the state itself for the empty list,
    the first occurrence of the row erased otherwise. -/)]
def dropCase (s : WalkSt) : List (List ℤ) → WalkSt
  | [] => s
  | r :: _ => (s.1, s.2.1, s.2.2.erase r)

@[blueprint "uni:rl-walk-step-l"
  (statement := /-- \textbf{One step of the walk on first-order data.} With $F$ the
    fractional columns: keep the state if $F=\emptyset$; if $|S|<|F|$ move along the
    direction to the first wall; otherwise erase the first row of minimal weight on $F$. -/)]
def walkStepL (s : WalkSt) : WalkSt :=
  if numFrac s.1 s.2.1 = 0 then s
  else if s.2.2.length < numFrac s.1 s.2.1 then
    moveCase s (walkDir s.1 s.2.1 s.2.2)
      (firstByL (fun p => p.2 != 0) (hitsL s.1) (moveCands s.1 s.2.1 (walkDir s.1 s.2.1 s.2.2)))
  else
    dropCase s (firstByL (fun _ => true)
      (fun r t => decide (rowW s.1 s.2.1 r < rowW s.1 s.2.1 t)) s.2.2)

@[blueprint "uni:rl-walk-l"
  (statement := /-- The walk on first-order data with fuel $n$: $n$ steps (a fold over
    $0,\dots,n-1$). -/)]
def walkL (n : ℕ) (s : WalkSt) : WalkSt := (List.range n).foldl (fun c _ => walkStepL c) s

@[blueprint "uni:rl-norm-rows-w"
  (statement := /-- A list of rows read as row vectors of length $m$ ($0$ for a missing
    entry). -/)]
def normRowsW (m : ℕ) (M : List (List ℤ)) : List (List ℤ) :=
  M.map fun r => (List.range m).map fun b => r.getD b 0

@[blueprint "uni:rl-round-point-l"
  (statement := /-- \textbf{The rounded point on first-order data.} For $m$ columns and a
    list $M$ of rows: the walk with fuel $m+|M|$ from $D=2$, $X\equiv1$ and all rows (read as
    vectors of length $m$); the final denominator and numerators. -/)]
def roundPointL (m : ℕ) (M : List (List ℤ)) : ℤ × List ℤ :=
  ((walkL (m + M.length) (2, List.replicate m 1, normRowsW m M)).1,
    (walkL (m + M.length) (2, List.replicate m 1, normRowsW m M)).2.1)

@[blueprint "uni:rl-two-coloring-l"
  (statement := /-- The two-colouring on first-order data: the column $b$ has colour
    $X_b=D$ at the rounded point. -/)]
def twoColoringL (m : ℕ) (M : List (List ℤ)) : List Bool :=
  (roundPointL m M).2.map fun x => decide (x = (roundPointL m M).1)

/-! ## The step of the typed walk as a function -/

section Typed

variable {R C : Type*}

@[blueprint "uni:rl-walk-step-t"
  (statement := /-- One step of `roundWalk` as a function of the state $(D,X,S)$: keep the
    state if there is no fractional column; if $|S|<|F|$ move (`walkMove`); otherwise drop the
    light row. The state is kept in the two impossible branches. -/)]
def walkStepT [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (cols : List C)
    (t : ℕ × (C → ℤ) × List R) : ℕ × (C → ℤ) × List R :=
  if fracCols cols t.1 t.2.1 = [] then t
  else if t.2.2.length < (fracCols cols t.1 t.2.1).length then
    match walkMove A t.2.2 t.1 t.2.1 (fracCols cols t.1 t.2.1) with
    | some p => (p.1, p.2, t.2.2)
    | none => t
  else
    match lightRow A (fracCols cols t.1 t.2.1) t.2.2 with
    | some i => (t.1, t.2.1, t.2.2.erase i)
    | none => t

@[blueprint "uni:rl-round-walk-eq-iterate"
  (statement := /-- The walk with fuel $n$ is the $n$-th iterate of its step (read on the
    denominator and the numerators). -/)]
theorem roundWalk_eq_iterate [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (cols : List C) :
    ∀ (n D : ℕ) (X : C → ℤ) (S : List R), roundWalk A cols n D X S =
      (((walkStepT A cols)^[n] (D, X, S)).1, ((walkStepT A cols)^[n] (D, X, S)).2.1)
  | 0, _, _, _ => rfl
  | n + 1, D, X, S => by
    rw [Function.iterate_succ_apply]
    have hfix : ∀ t, walkStepT A cols t = t → (walkStepT A cols)^[n] t = t :=
      fun t ht => Function.iterate_fixed ht n
    simp only [roundWalk]
    by_cases hF : fracCols cols D X = []
    · have h : walkStepT A cols (D, X, S) = (D, X, S) := by simp [walkStepT, hF]
      rw [ite_eq_left hF, h, hfix _ h]
    · rw [ite_eq_right hF]
      by_cases hlt : S.length < (fracCols cols D X).length
      · rw [ite_eq_left hlt]
        cases hm : walkMove A S D X (fracCols cols D X) with
        | none =>
          have h : walkStepT A cols (D, X, S) = (D, X, S) := by simp [walkStepT, hF, hlt, hm]
          rw [h, hfix _ h]
        | some p =>
          have h : walkStepT A cols (D, X, S) = (p.1, p.2, S) := by
            simp [walkStepT, hF, hlt, hm]
          rw [h]
          exact roundWalk_eq_iterate A cols n p.1 p.2 S
      · rw [ite_eq_right hlt]
        cases hl : lightRow A (fracCols cols D X) S with
        | none =>
          have h : walkStepT A cols (D, X, S) = (D, X, S) := by simp [walkStepT, hF, hlt, hl]
          rw [h, hfix _ h]
        | some i =>
          have h : walkStepT A cols (D, X, S) = (D, X, S.erase i) := by
            simp [walkStepT, hF, hlt, hl]
          rw [h]
          exact roundWalk_eq_iterate A cols n D X (S.erase i)

/-! ## One list step is one typed step -/

@[blueprint "uni:rl-to-wl"
  (statement := /-- A typed state read on a list of columns: the denominator, the numerators
    over the columns, and the row vectors of the retained rows. -/)]
def toWL (A : R → C → ℤ) (cols : List C) (t : ℕ × (C → ℤ) × List R) : WalkSt :=
  ((t.1 : ℤ), cols.map t.2.1, t.2.2.map fun i => cols.map (A i))

@[blueprint "uni:rl-filter-frac-map"
  (statement := /-- The fractional numerators are the numerators of the fractional
    columns. -/)]
theorem filter_isFrac_map (cols : List C) (D : ℕ) (X : C → ℤ) :
    (cols.map X).filter (isFrac D) = (fracCols cols D X).map X := by
  rw [List.filter_map]
  rfl

@[blueprint "uni:rl-sub-row-map"
  (statement := /-- The row vector of a row restricted to the fractional columns is the row
    on the list of fractional columns. -/)]
theorem subRow_map (A : R → C → ℤ) (cols : List C) (D : ℕ) (X : C → ℤ) (i : R) :
    subRow D (cols.map X) (cols.map (A i)) = (fracCols cols D X).map (A i) := by
  unfold subRow fracCols
  rw [List.zip_map', List.filter_map, List.map_map]
  rfl

@[blueprint "uni:rl-idx-of-filter"
  (statement := /-- In a duplicate-free list, the index of the element at position $b$ in the
    sublist of the elements with a property $p$ (which it has) is the number of elements with
    $p$ before position $b$. -/)]
theorem idxOf_filter_getElem [DecidableEq C] (l : List C) (hn : l.Nodup) (p : C → Bool)
    (b : ℕ) (hb : b < l.length) (hp : p l[b] = true) :
    (l.filter p).idxOf l[b] = ((l.take b).filter p).length := by
  obtain ⟨x, hx⟩ : ∃ x, l[b] = x := ⟨_, rfl⟩
  have hsplit : l = l.take b ++ x :: l.drop (b + 1) := by
    rw [← hx, ← List.drop_eq_getElem_cons hb, List.take_append_drop]
  rw [hx] at hp ⊢
  have hnot : x ∉ (l.take b).filter p := fun h => by
    have hmem := (List.mem_filter.mp h).1
    have hnd : (l.take b ++ x :: l.drop (b + 1)).Nodup := hsplit ▸ hn
    rw [List.nodup_append] at hnd
    exact hnd.2.2 _ hmem _ List.mem_cons_self rfl
  conv_lhs => rw [hsplit]
  rw [List.filter_append, List.filter_cons_of_pos hp, List.idxOf_append_of_notMem hnot,
    List.idxOf_cons_self, add_zero]

@[blueprint "uni:rl-walk-dir-eq"
  (statement := /-- The direction on first-order data is the kernel vector `kerVecOn` of the
    retained rows on the fractional columns, read on the columns. -/)]
theorem walkDir_eq [DecidableEq C] (A : R → C → ℤ) (cols : List C) (hcn : cols.Nodup)
    (D : ℕ) (X : C → ℤ) (S : List R) :
    walkDir D (cols.map X) (S.map fun i => cols.map (A i)) =
      cols.map (kerVecOn A S (fracCols cols D X)) := by
  set F := fracCols cols D X with hFdef
  set M : Matrix (Fin S.length) (Fin F.length) ℤ := Matrix.of fun a b => A S[a] F[b] with hM
  have hrows : (Cslib.RowTable.ofMatrix M).rows = S.map fun i => F.map (A i) := by
    change (List.ofFn fun a : Fin S.length => List.ofFn fun b : Fin F.length => A S[a] F[b]) = _
    rw [← List.ofFn_getElem_eq_map]
    congr 1
    funext a
    exact List.ofFn_getElem_eq_map F (A S[a])
  have hker := kerVecL_eq M
  rw [hrows] at hker
  have hnum : numFrac D (cols.map X) = F.length := by
    rw [numFrac, filter_isFrac_map, List.length_map]
  have hsub : (S.map fun i => cols.map (A i)).map (subRow D (cols.map X)) =
      S.map fun i => F.map (A i) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => subRow_map A cols D X i
  unfold walkDir
  rw [List.length_map, hnum, hsub, hker]
  apply List.ext_getElem (by simp [scatter])
  intro b h1 h2
  have hb : b < cols.length := by simpa using h2
  simp only [scatter, List.getElem_map, List.getElem_range]
  have hXb : (cols.map X).getD b 0 = X cols[b] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map]
  rw [hXb]
  have hmemF : cols[b] ∈ F ↔ isFrac D (X cols[b]) = true := by
    rw [hFdef, fracCols, List.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨List.getElem_mem _, h⟩⟩
  unfold kerVecOn
  by_cases hfr : isFrac D (X cols[b]) = true
  · have hmem : cols[b] ∈ F := hmemF.mpr hfr
    rw [ite_eq_left hfr, dite_eq_left hmem]
    have hidx : F.idxOf cols[b] = rankFrac D (cols.map X) b := by
      rw [hFdef, fracCols, idxOf_filter_getElem cols hcn _ b hb hfr, rankFrac, ← List.map_take,
        List.filter_map, List.length_map]
      rfl
    rw [← hidx, List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hmem),
      List.getElem_ofFn]
  · rw [ite_eq_right hfr, dite_eq_right (fun h => hfr (hmemF.mp h))]

@[blueprint "uni:rl-walk-step-l-to-wl"
  (statement := /-- \textbf{One list step is one typed step.} For every integer matrix
    $A\in\mathbb Z^{R\times C}$, every duplicate-free list of columns and every typed state $t$,
    the list step of the state read on the columns is the typed step read on the columns. -/)]
theorem walkStepL_toWL [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (cols : List C)
    (hcn : cols.Nodup) (t : ℕ × (C → ℤ) × List R) :
    walkStepL (toWL A cols t) = toWL A cols (walkStepT A cols t) := by
  obtain ⟨D, X, S⟩ := t
  set F := fracCols cols D X with hFdef
  set rv : R → List ℤ := fun i => cols.map (A i) with hrv
  have hnum : numFrac D (cols.map X) = F.length := by
    rw [numFrac, filter_isFrac_map, List.length_map]
  have hdir := walkDir_eq A cols hcn D X S
  set v := kerVecOn A S F with hv
  have hcand : moveCands D (cols.map X) (cols.map v) = F.map fun j => (X j, v j) := by
    unfold moveCands
    rw [List.zip_map', List.filter_map]
    rfl
  have hw : ∀ i, rowW D (cols.map X) (rv i) = rowWeight A F i := fun i => by
    rw [rowW, hrv, subRow_map, rowWeight]
  unfold walkStepL walkStepT toWL
  simp only [List.length_map]
  rw [hnum, hdir]
  by_cases hF0 : F = []
  · have hl : F.length = 0 := by rw [hF0]; rfl
    rw [ite_eq_left hl, ite_eq_left hF0]
  · have hl : F.length ≠ 0 := fun h => hF0 (List.eq_nil_of_length_eq_zero h)
    rw [ite_eq_right hl, ite_eq_right hF0]
    by_cases hlt : S.length < F.length
    · rw [ite_eq_left hlt, ite_eq_left hlt, hcand, firstByL_eq, firstBy_map]
      change moveCase _ _ (Option.toList (Option.map _
        (firstBy (fun j => v j != 0) (hitsBefore D X v) F))) = _
      unfold walkMove roundMove
      rw [← hv]
      cases hfb : firstBy (fun j => v j != 0) (hitsBefore D X v) F with
      | none => rfl
      | some j₀ =>
        simp only [Option.map_some, Option.toList_some, moveCase]
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · simp
        · simp only [List.zip_map', List.map_map]
          rfl
    · rw [ite_eq_right hlt, ite_eq_right hlt, firstByL_eq, firstBy_map]
      have hlt' : (fun a b => decide (rowW D (cols.map X) (rv a) < rowW D (cols.map X) (rv b)))
          = fun a b => decide (rowWeight A F a < rowWeight A F b) := by
        funext a b
        rw [hw, hw]
      change dropCase _ (Option.toList (Option.map rv (firstBy (fun _ => true)
        (fun a b => decide (rowW D (cols.map X) (rv a) < rowW D (cols.map X) (rv b))) S))) = _
      rw [hlt']
      unfold lightRow
      cases hfb : firstBy (fun _ => true)
          (fun i k => decide (rowWeight A F i < rowWeight A F k)) S with
      | none => rfl
      | some i₀ =>
        simp only [Option.map_some, Option.toList_some, dropCase]
        obtain ⟨l₁, l₂, hS, hl₁⟩ := firstBy_split _ _ S i₀ hfb
        have hlt₁ : ∀ k ∈ l₁, rowWeight A F i₀ < rowWeight A F k := fun k hk => by
          simpa using hl₁ k hk rfl
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change (S.map rv).erase (rv i₀) = (S.erase i₀).map rv
        rw [hS]
        refine map_erase_of_split rv l₁ l₂ i₀ (fun h => lt_irrefl _ (hlt₁ i₀ h))
          fun k hk he => ?_
        have := hlt₁ k hk
        rw [← hw, ← hw, he] at this
        exact lt_irrefl _ this

@[blueprint "uni:rl-iterate-walk-step-l-to-wl"
  (statement := /-- The list walk read on the columns is the typed walk, for every number of
    steps. -/)]
theorem iterate_walkStepL_toWL [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (cols : List C)
    (hcn : cols.Nodup) (n : ℕ) (t : ℕ × (C → ℤ) × List R) :
    walkStepL^[n] (toWL A cols t) = toWL A cols ((walkStepT A cols)^[n] t) :=
  ((Function.Semiconj.iterate_right (f := toWL A cols) (ga := walkStepT A cols)
    (gb := walkStepL) (fun t => (walkStepL_toWL A cols hcn t).symm) n) t).symm

@[blueprint "uni:rl-walk-l-iterate"
  (statement := /-- The walk with fuel $n$ is the $n$-th iterate of the step. -/)]
theorem walkL_eq_iterate (n : ℕ) (s : WalkSt) : walkL n s = walkStepL^[n] s := by
  unfold walkL
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']
    rfl

@[blueprint "uni:rl-norm-rows-w-eq"
  (statement := /-- Reading rows of length $m$ as vectors of length $m$ changes nothing. -/)]
theorem normRowsW_of_length (m : ℕ) (M : List (List ℤ)) (h : ∀ r ∈ M, r.length = m) :
    normRowsW m M = M := by
  unfold normRowsW
  conv_rhs => rw [← List.map_id M]
  refine List.map_congr_left fun r hr => ?_
  apply List.ext_getElem (by simp [h r hr])
  intro b h1 h2
  simp only [List.getElem_map, List.getElem_range, id]
  exact List.getD_eq_getElem _ _ _

@[blueprint "uni:rl-round-point-l-eq"
  (statement := /-- \textbf{The rounded point on first-order data is the rounded point.} For
    an integer matrix $A\in\mathbb Z^{R\times C}$, a list of rows and a duplicate-free list
    of columns, the rounded point of the list of row vectors is the rounded point $(D,X)$ of
    $A$, with $X$ read on the columns. -/)]
theorem roundPointL_eq [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (rows : List R)
    (cols : List C) (hcn : cols.Nodup) :
    roundPointL cols.length (rows.map fun i => cols.map (A i)) =
      (((roundPoint A rows cols).1 : ℤ), cols.map (roundPoint A rows cols).2) := by
  have hnorm : normRowsW cols.length (rows.map fun i => cols.map (A i)) =
      rows.map fun i => cols.map (A i) :=
    normRowsW_of_length _ _ fun r hr => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      exact List.length_map _
  have hstart : ((2 : ℤ), List.replicate cols.length (1 : ℤ),
      rows.map fun i => cols.map (A i)) = toWL A cols (2, fun _ => 1, rows) := by
    simp [toWL, List.map_const']
  unfold roundPointL
  rw [hnorm, List.length_map, hstart, walkL_eq_iterate, iterate_walkStepL_toWL A cols hcn,
    roundPoint, roundWalk_eq_iterate]
  rfl

@[blueprint "uni:rl-two-coloring-l-eq"
  (statement := /-- The two-colouring on first-order data is the computed two-colouring read
    on the columns. -/)]
theorem twoColoringL_eq [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (rows : List R)
    (cols : List C) (hcn : cols.Nodup) :
    twoColoringL cols.length (rows.map fun i => cols.map (A i)) =
      cols.map (twoColoring A rows cols) := by
  unfold twoColoringL
  rw [roundPointL_eq A rows cols hcn, List.map_map]
  rfl

/-! ## The invariant of the walk on every integer matrix -/

@[blueprint "uni:rl-walk-step-t-inv"
  (statement := /-- \textbf{One step keeps the invariant.} Let $A\in\mathbb Z^{R\times C}$
    have entries at most $a$ in absolute value (no other hypothesis) and let the
    duplicate-free list $L$ contain every column, $m=|L|$, $W=m!(a+1)^m$. If $0<D$ and
    $0\le X\le D$, the step returns $(D',X',S')$ with $0<D'$, $0\le X'\le D'$ and
    $D'\,W^{|F'|}\le D\,W^{|F|}$, $F$, $F'$ the fractional columns. -/)]
theorem walkStepT_inv [Finite C] [DecidableEq R] [DecidableEq C] (A : R → C → ℤ)
    (cols : List C) (hcn : cols.Nodup) (hcc : ∀ j, j ∈ cols) {a : ℕ}
    (ha : ∀ i j, |A i j| ≤ a) (t : ℕ × (C → ℤ) × List R) (hD : 0 < t.1)
    (hX : ∀ j, 0 ≤ t.2.1 j ∧ t.2.1 j ≤ t.1) :
    0 < (walkStepT A cols t).1 ∧
      (∀ j, 0 ≤ (walkStepT A cols t).2.1 j ∧
        (walkStepT A cols t).2.1 j ≤ (walkStepT A cols t).1) ∧
      (walkStepT A cols t).1 * walkBound cols.length a ^
          (fracCols cols (walkStepT A cols t).1 (walkStepT A cols t).2.1).length ≤
        t.1 * walkBound cols.length a ^ (fracCols cols t.1 t.2.1).length := by
  cases nonempty_fintype C
  obtain ⟨D, X, S⟩ := t
  simp only at hD hX
  set F := fracCols cols D X with hFdef
  have hW1 := one_le_walkBound cols.length a
  by_cases hF0 : F = []
  · have h : walkStepT A cols (D, X, S) = (D, X, S) := by simp [walkStepT, ← hFdef, hF0]
    rw [h]
    exact ⟨hD, hX, le_rfl⟩
  · by_cases hlt : S.length < F.length
    · have hFn : F.Nodup := hcn.filter _
      have hFmem := mem_fracCols cols hcc D X hD
      obtain ⟨D₁, X₁, hmove, hD₁, hD₁le, hX₁, -, hss, -⟩ :=
        walkMove_spec A S D X F hD hX hFn hFmem hlt (a := a) fun i _ j _ => ha i j
      have h : walkStepT A cols (D, X, S) = (D₁, X₁, S) := by
        simp [walkStepT, ← hFdef, hF0, hlt, hmove]
      rw [h]
      refine ⟨hD₁, hX₁, ?_⟩
      simp only
      have hc := Finset.card_lt_card hss
      rw [card_fracSet cols hcn hcc D₁ X₁ hD₁, card_fracSet cols hcn hcc D X hD] at hc
      change _ < F.length at hc
      have hFle : F.length ≤ cols.length := List.length_filter_le _ _
      have h1 : D₁ ≤ D * walkBound cols.length a :=
        hD₁le.trans (Nat.mul_le_mul_left D (walkBound_mono a (by omega)))
      calc D₁ * walkBound cols.length a ^ (fracCols cols D₁ X₁).length
          ≤ D * walkBound cols.length a * walkBound cols.length a ^
              (fracCols cols D₁ X₁).length := Nat.mul_le_mul_right _ h1
        _ = D * walkBound cols.length a ^ ((fracCols cols D₁ X₁).length + 1) := by ring
        _ ≤ D * walkBound cols.length a ^ F.length :=
            Nat.mul_le_mul_left D (Nat.pow_le_pow_right hW1 (by omega))
    · cases hl : lightRow A F S with
      | none =>
        have h : walkStepT A cols (D, X, S) = (D, X, S) := by
          simp [walkStepT, ← hFdef, hF0, hlt, hl]
        rw [h]
        exact ⟨hD, hX, le_rfl⟩
      | some i =>
        have h : walkStepT A cols (D, X, S) = (D, X, S.erase i) := by
          simp [walkStepT, ← hFdef, hF0, hlt, hl]
        rw [h]
        exact ⟨hD, hX, le_rfl⟩

@[blueprint "uni:rl-iterate-walk-step-t-inv"
  (statement := /-- \textbf{The invariant along the walk.} Under the hypotheses of the
    previous statement, after any number of steps $0<D'$, $0\le X'\le D'$ and
    $D'\le D\,W^{|F|}\le D\,W^m$. -/)]
theorem iterate_walkStepT_inv [Finite C] [DecidableEq R] [DecidableEq C] (A : R → C → ℤ)
    (cols : List C) (hcn : cols.Nodup) (hcc : ∀ j, j ∈ cols) {a : ℕ}
    (ha : ∀ i j, |A i j| ≤ a) :
    ∀ (k : ℕ) (t : ℕ × (C → ℤ) × List R), 0 < t.1 →
      (∀ j, 0 ≤ t.2.1 j ∧ t.2.1 j ≤ t.1) →
      0 < ((walkStepT A cols)^[k] t).1 ∧
        (∀ j, 0 ≤ ((walkStepT A cols)^[k] t).2.1 j ∧
          ((walkStepT A cols)^[k] t).2.1 j ≤ ((walkStepT A cols)^[k] t).1) ∧
        ((walkStepT A cols)^[k] t).1 ≤ t.1 * walkBound cols.length a ^ cols.length := by
  have hW1 := one_le_walkBound cols.length a
  have hpot : ∀ (k : ℕ) (t : ℕ × (C → ℤ) × List R), 0 < t.1 →
      (∀ j, 0 ≤ t.2.1 j ∧ t.2.1 j ≤ t.1) →
      0 < ((walkStepT A cols)^[k] t).1 ∧
        (∀ j, 0 ≤ ((walkStepT A cols)^[k] t).2.1 j ∧
          ((walkStepT A cols)^[k] t).2.1 j ≤ ((walkStepT A cols)^[k] t).1) ∧
        ((walkStepT A cols)^[k] t).1 * walkBound cols.length a ^
            (fracCols cols ((walkStepT A cols)^[k] t).1 ((walkStepT A cols)^[k] t).2.1).length ≤
          t.1 * walkBound cols.length a ^ (fracCols cols t.1 t.2.1).length := by
    intro k
    induction k with
    | zero => intro t hD hX; exact ⟨hD, hX, le_rfl⟩
    | succ k ih =>
      intro t hD hX
      obtain ⟨hD₁, hX₁, hP₁⟩ := walkStepT_inv A cols hcn hcc ha t hD hX
      obtain ⟨hD₂, hX₂, hP₂⟩ := ih _ hD₁ hX₁
      rw [Function.iterate_succ_apply]
      exact ⟨hD₂, hX₂, hP₂.trans hP₁⟩
  intro k t hD hX
  obtain ⟨hD', hX', hP⟩ := hpot k t hD hX
  refine ⟨hD', hX', ?_⟩
  have hFle : (fracCols cols t.1 t.2.1).length ≤ cols.length := List.length_filter_le _ _
  calc ((walkStepT A cols)^[k] t).1
      ≤ ((walkStepT A cols)^[k] t).1 * walkBound cols.length a ^
          (fracCols cols ((walkStepT A cols)^[k] t).1 ((walkStepT A cols)^[k] t).2.1).length :=
        Nat.le_mul_of_pos_right _ (Nat.pow_pos hW1)
    _ ≤ t.1 * walkBound cols.length a ^ (fracCols cols t.1 t.2.1).length := hP
    _ ≤ t.1 * walkBound cols.length a ^ cols.length :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 hFle)

end Typed

/-! ## The colourings as tables -/

@[blueprint "uni:rl-all-vecs-l"
  (statement := /-- All bit lists of length $Q$, in the order of `allVecs`: for $Q+1$, each
    list $k$ of length $Q$ gives $0k$ and $1k$. -/)]
def allVecsL : ℕ → List (List Bool)
  | 0 => [[]]
  | Q + 1 => (allVecsL Q).flatMap fun k => [false :: k, true :: k]

@[blueprint "uni:rl-of-fn-cons"
  (statement := /-- The bit list of $\mathrm{cons}(b,k)$ is $b$ followed by the bit list
    of $k$. -/)]
theorem ofFn_finCons {Q : ℕ} (b : Bool) (k : Fin Q → Bool) :
    List.ofFn (Fin.cons b k : Fin (Q + 1) → Bool) = b :: List.ofFn k := by
  rw [List.ofFn_succ]
  simp

@[blueprint "uni:rl-all-vecs-l-eq"
  (statement := /-- The bit lists are the lists of the vectors of `allVecs`. -/)]
theorem allVecsL_eq : ∀ Q : ℕ, allVecsL Q = (allVecs Q).map List.ofFn
  | 0 => rfl
  | Q + 1 => by
    rw [allVecsL, allVecs, allVecsL_eq Q, List.flatMap_map, List.map_flatMap]
    congr 1
    funext k
    simp

@[blueprint "uni:rl-refined-rows-l"
  (statement := /-- The rows of the refined matrix on first-order data: for every row $r$ and
    every bit list $k$ (in this order), the row $r$ with the entries of the columns of colour
    other than $k$ replaced by $0$. -/)]
def refinedRowsL (M : List (List ℤ)) (χ vecs : List (List Bool)) : List (List ℤ) :=
  M.flatMap fun r => vecs.map fun k => (r.zip χ).map fun p => if p.2 = k then p.1 else 0

@[blueprint "uni:rl-color-step-l"
  (statement := /-- One round of the colouring on first-order data: the two-colouring of the
    refined matrix, prepended to the colour of each column. -/)]
def colorStepL (m : ℕ) (M : List (List ℤ)) (vecs χ : List (List Bool)) : List (List Bool) :=
  ((twoColoringL m (refinedRowsL M χ vecs)).zip χ).map fun p => p.1 :: p.2

@[blueprint "uni:rl-color-round-l"
  (statement := /-- One round on the pair (table of colours, list of bit lists). -/)]
def colorRoundL (m : ℕ) (M : List (List ℤ)) (st : List (List Bool) × List (List Bool)) :
    List (List Bool) × List (List Bool) :=
  (colorStepL m M st.2 st.1, st.2.flatMap fun k => [false :: k, true :: k])

@[blueprint "uni:rl-coloring-l"
  (statement := /-- \textbf{The colouring with $2^Q$ colours as a table.} $Q$ rounds from the
    empty colours of the $m$ columns; the colour of a column is a list of $Q$ bits, the newest
    first. Each round reads the table of the previous one. -/)]
def coloringL (m : ℕ) (M : List (List ℤ)) (Q : ℕ) : List (List Bool) :=
  ((colorRoundL m M)^[Q] (List.replicate m [], [[]])).1

section ColorTyped

variable {R C : Type*}

@[blueprint "uni:rl-refined-rows-l-eq"
  (statement := /-- The rows of the refined matrix on first-order data are the row vectors of
    the refined matrix, rows listed as $L_R\times\{0,1\}^Q$. -/)]
theorem refinedRowsL_eq {Q : ℕ} (A : R → C → ℤ) (rows : List R) (cols : List C)
    (χ : C → (Fin Q → Bool)) :
    refinedRowsL (rows.map fun i => cols.map (A i)) (cols.map fun j => List.ofFn (χ j))
        ((allVecs Q).map List.ofFn) =
      (rows ×ˢ allVecs Q).map fun p => cols.map (refinedMatrix A χ p) := by
  unfold refinedRowsL refinedMatrix
  rw [show rows ×ˢ allVecs Q = rows.flatMap fun a => (allVecs Q).map (Prod.mk a) from rfl,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext i
  rw [List.map_map, List.map_map]
  congr 1
  funext k
  simp only [Function.comp, List.zip_map', List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, List.ofFn_inj]

@[blueprint "uni:rl-coloring-l-eq"
  (statement := /-- \textbf{The table is the colouring.} For an integer matrix, a list of rows
    and a duplicate-free list of columns, the table of $Q$ rounds lists, for each column $j$,
    the bits of the computed colour $\chi(j)\in\{0,1\}^Q$. -/)]
theorem coloringL_eq [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (rows : List R)
    (cols : List C) (hcn : cols.Nodup) (Q : ℕ) :
    coloringL cols.length (rows.map fun i => cols.map (A i)) Q =
      cols.map fun j => List.ofFn (coloring A rows cols Q j) := by
  have key : ∀ Q, (colorRoundL cols.length (rows.map fun i => cols.map (A i)))^[Q]
      (List.replicate cols.length [], [[]]) =
      (cols.map fun j => List.ofFn (coloring A rows cols Q j), allVecsL Q) := by
    intro Q
    induction Q with
    | zero =>
      simp only [Function.iterate_zero, id, allVecsL]
      congr 1
      rw [← List.map_const']
      rfl
    | succ Q ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [colorRoundL, allVecsL]
      refine Prod.ext ?_ rfl
      simp only [colorStepL]
      rw [allVecsL_eq, refinedRowsL_eq, twoColoringL_eq _ _ cols hcn, List.zip_map',
        List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp, coloring, ofFn_finCons]
  rw [coloringL, key]

end ColorTyped

end TC0SubExp.Uniform.Side
