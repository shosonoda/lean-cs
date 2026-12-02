import TC0SubExp.Uniform.Side.FoldTools
import TC0SubExp.Uniform.Side.RoundingList

/-!
# The certificate of the rounding walk

The rounding walk on first-order data (`RoundingList.lean`) is polynomial-time, on every input,
in the classes of `LinAlgCert.lean` (`PolyTimeCertFOModel`, `PolyTimeIntDiv`,
`PolyTimeBoundedFold`; no new class).

* Generic tools: the one-pass search `firstByL` on an input that contains the list
  (`PolyTime.firstByL_pair`), `List.erase` (`PolyTime.listErase`, through `idxL`, `eraseL_eq`),
  the absolute value of an integer, the Boolean negation and `!=`.
* `walkStepL_polyTime`: one step (a filter, one integer elimination `kerVecL`, the scatter of
  the kernel vector, the search for the first wall, a map; or the search for the light row and
  `List.erase`).
* The size invariant on every input `(m, M)`: the state after any number of steps is the typed
  walk read on the columns of the matrix `(i, j) ↦ M_i[j]` (rows `Fin |M|`, columns `Fin m`,
  `iterate_walkStepL_toWL`), whose denominator is at most `2 W^m`, `W = m! (2^L+1)^m`
  (`iterate_walkStepT_inv`), with `L` the length of the word of the input. Hence a bound
  `c (|x|+1)^a` of the word of every state (`walkL_prefix_codeLen_le`).
* `roundPointL_polyTime`, `twoColoringL_polyTime`: the certificates.
-/

namespace TC0SubExp

open Uniform.Side FoldTools

/-! ## Generic tools -/

section Tools

variable {β : Type}

@[blueprint "uni:rc-idx-l"
  (statement := /-- The index of the first occurrence of $a$ in a list, as the number of
    positions $i$ such that $a$ does not occur among the first $i+1$ elements. -/)]
def idxL [BEq β] (a : β) (l : List β) : ℕ :=
  ((List.range l.length).filter fun i => !(l.take (i + 1)).contains a).length

@[blueprint "uni:rc-idx-l-eq"
  (statement := /-- This number is the index of the first occurrence (the length of the list
    if $a$ does not occur). -/)]
theorem idxL_eq [BEq β] [LawfulBEq β] (a : β) : ∀ l : List β, idxL a l = l.idxOf a
  | [] => rfl
  | y :: l => by
    have ih := idxL_eq a l
    unfold idxL at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.idxOf_cons]
    by_cases hy : y = a
    · subst hy
      have : ((List.range l.length).filter ((fun i => !(((y :: l).take (i + 1)).contains y)) ∘
          Nat.succ)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i _
        simp only [Function.comp, List.take_succ_cons, List.contains_cons, beq_self_eq_true,
          Bool.true_or, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
      rw [this]
      simp
    · have hf : ((fun i => !(((y :: l).take (i + 1)).contains a)) ∘ Nat.succ) =
          fun i => !((l.take (i + 1)).contains a) := by
        funext i
        simp only [Function.comp, List.take_succ_cons, List.contains_cons]
        have : (a == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hy)
        rw [this, Bool.false_or]
      have h0 : (!(((y :: l).take (0 + 1)).contains a)) = true := by
        simp [Ne.symm hy]
      have hya : (y == a) = false := beq_eq_false_iff_ne.mpr hy
      rw [hf, ite_eq_left h0, List.length_cons, List.length_map, ih, hya]
      rfl

@[blueprint "uni:rc-erase-take-drop"
  (statement := /-- Erasing the first occurrence of $a$ keeps the elements before the index of
    $a$ and after it. -/)]
theorem erase_eq_take_drop [BEq β] [LawfulBEq β] (a : β) :
    ∀ l : List β, l.erase a = l.take (l.idxOf a) ++ l.drop (l.idxOf a + 1)
  | [] => rfl
  | y :: l => by
    rw [List.erase_cons, List.idxOf_cons]
    by_cases hy : y = a
    · subst hy
      simp
    · have : (y == a) = false := by simpa using hy
      simp only [this, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append, erase_eq_take_drop a l]

end Tools

section Calc

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α β : Type} [HasCode α] [HasCode β]

namespace PolyTime

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-bnot"
  (statement := /-- The negation of a polynomial-time Boolean is polynomial-time. -/)]
theorem bnot' {b : α → Bool} (hb : PolyTime b) : PolyTime fun x => !b x :=
  (cond hb (const false) (const true)).congr fun x => by cases b x <;> rfl

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-bne"
  (statement := /-- The test $a\neq b$ of polynomial-time values is polynomial-time. -/)]
theorem bne' [DecidableEq β] {f g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun x => f x != g x :=
  (bnot' (decideEq hf hg)).congr fun x => by
    by_cases h : f x = g x <;> simp [h]

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-int-abs"
  (statement := /-- The absolute value of a polynomial-time integer is polynomial-time. -/)]
theorem intAbs {z : α → ℤ} (hz : PolyTime z) : PolyTime fun x => |z x| :=
  (show PolyTime fun x => if z x < 0 then -z x else z x by fun_prop).congr fun x => by
    by_cases h : z x < 0
    · rw [ite_eq_left h, abs_of_neg h]
    · rw [ite_eq_right h, abs_of_nonneg (not_lt.mp h)]

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-list-erase"
  (statement := /-- Erasing the first occurrence of an element from a list is
    polynomial-time. -/)]
theorem listErase [BEq β] [LawfulBEq β] {l : α → List β} {a : α → β}
    (hl : PolyTime l) (ha : PolyTime a) : PolyTime fun x => (l x).erase (a x) := by
  classical
  have hc : PolyTime fun q : α × ℕ => !((l q.1).take (q.2 + 1)).contains (a q.1) := by
    refine (show PolyTime fun q : α × ℕ =>
        !((l q.1).take (q.2 + 1)).any fun y => decide (a q.1 = y) by fun_prop).congr fun q => ?_
    rw [List.contains_eq_any_beq]
    congr 2
    funext y
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  have h : PolyTime fun x =>
      (l x).take (idxL (a x) (l x)) ++ (l x).drop (idxL (a x) (l x) + 1) := by
    unfold idxL
    have := filter (p := fun x i => !((l x).take (i + 1)).contains (a x))
      (l := fun x => List.range (l x).length) hc (by fun_prop)
    fun_prop
  refine h.congr fun x => ?_
  rw [idxL_eq, erase_eq_take_drop]

end PolyTime

end Calc

/-! ## The one-pass search on an input that contains the list -/

section Search

variable {β : Type}

@[blueprint "uni:rc-first-case-l"
  (statement := /-- The search step for an element with $\mathrm{mv}$, on the list state. -/)]
def firstCaseL (lt : β → β → Bool) (j : β) : List β → List β
  | [] => [j]
  | k :: _ => if lt k j then [k] else [j]

@[blueprint "uni:rc-first-step-l-eq"
  (statement := /-- The search step is a case distinction on $\mathrm{mv}$ and on the list
    state. -/)]
theorem firstStepL_eq (mv : β → Bool) (lt : β → β → Bool) (acc : List β) (j : β) :
    firstStepL mv lt acc j = if mv j = true then firstCaseL lt j acc else acc := by
  unfold firstStepL firstCaseL
  cases acc <;> rfl

@[blueprint "uni:rc-foldl-first-step-l-sub"
  (statement := /-- Along the search over elements of a list $L$, the state has at most one
    element, and it lies in $L$. -/)]
theorem foldl_firstStepL_sub (mv : β → Bool) (lt : β → β → Bool) (L : List β) :
    ∀ (l acc : List β), (∀ e ∈ l, e ∈ L) → (∀ e ∈ acc, e ∈ L) → acc.length ≤ 1 →
      (∀ e ∈ l.foldl (firstStepL mv lt) acc, e ∈ L) ∧
        (l.foldl (firstStepL mv lt) acc).length ≤ 1
  | [], _, _, h1, h2 => ⟨h1, h2⟩
  | j :: l, acc, hl, h1, h2 => by
    rw [List.foldl_cons]
    have hj : j ∈ L := hl j List.mem_cons_self
    refine foldl_firstStepL_sub mv lt L l _ (fun e he => hl e (List.mem_cons_of_mem _ he)) ?_ ?_
    · intro e he
      unfold firstStepL at he
      split_ifs at he
      · cases acc with
        | nil => simp only [List.mem_singleton] at he; exact he ▸ hj
        | cons k r =>
          simp only at he
          split_ifs at he <;> simp only [List.mem_singleton] at he
          · exact he ▸ h1 k List.mem_cons_self
          · exact he ▸ hj
      · exact h1 e he
    · unfold firstStepL
      split_ifs
      · cases acc with
        | nil => simp
        | cons k r => simp only; split_ifs <;> simp
      · exact h2

end Search

section SearchCert

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α β γ : Type} [HasCode α] [HasCode β]
  [HasCode γ]

namespace PolyTime

omit [PolyTimeBoundedFold] in
@[blueprint "uni:rc-poly-time-ite-bool"
  (statement := /-- A case distinction on a polynomial-time Boolean is polynomial-time. -/)]
theorem iteBool {b : α → Bool} {f g : α → β} (hb : PolyTime b) (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun x => if b x = true then f x else g x :=
  (cond hb hf hg).congr fun x => by cases b x <;> rfl

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-zip"
  (statement := /-- The list of pairs of two polynomial-time lists is polynomial-time. -/)]
theorem zip' [Inhabited β] [Inhabited γ] {l₁ : α → List β} {l₂ : α → List γ}
    (h₁ : PolyTime l₁) (h₂ : PolyTime l₂) : PolyTime fun x => (l₁ x).zip (l₂ x) :=
  (zipWithFO (f := fun _ (a : β) (b : γ) => (a, b)) (by fun_prop) h₁ h₂).congr fun _ => rfl

@[blueprint "uni:rc-poly-time-first-by-l-pair"
  (statement := /-- \textbf{The one-pass search is polynomial-time} on an input that contains
    the list: if $(x,j)\mapsto\mathrm{mv}_x(j)$ and $(x,j,k)\mapsto\mathrm{lt}_x(j,k)$ are
    polynomial-time, so is $(x,l)\mapsto\mathrm{firstByL}(\mathrm{mv}_x,\mathrm{lt}_x,l)$. -/)]
theorem firstByL_pair {mv : α → β → Bool} {lt : α → β → β → Bool}
    (hmv : PolyTime fun p : α × β => mv p.1 p.2)
    (hlt : PolyTime fun p : α × β × β => lt p.1 p.2.1 p.2.2) :
    PolyTime fun p : α × List β => firstByL (mv p.1) (lt p.1) p.2 := by
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  unfold firstByL
  refine foldlPoly (l := fun p : α × List β => p.2.reverse) (s := fun _ => [])
    (g := fun p acc j => firstStepL (mv p.1) (lt p.1) acc j) (by fun_prop) (by fun_prop) ?_
    ⟨2 * (1 + cL), 1, fun p j => ?_⟩
  · have hc : PolyTime fun q : (α × List β) × List β × β =>
        firstCaseL (lt q.1.1) q.2.2 q.2.1 :=
      listCases (F := fun (q : (α × List β) × List β × β) acc => firstCaseL (lt q.1.1) q.2.2 acc)
        (d := fun q => [q.2.2])
        (f := fun (q : (α × List β) × List β × β) (k : β) (_ : List β) =>
          if lt q.1.1 k q.2.2 = true then [k] else [q.2.2])
        (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop) (by fun_prop)
        (iteBool (comp (g := fun r : ((α × List β) × List β × β) × β × List β =>
          (r.1.1.1, r.2.1, r.1.2.2)) hlt (by fun_prop)) (by fun_prop) (by fun_prop))
    exact (iteBool (comp (g := fun q : (α × List β) × List β × β => (q.1.1, q.2.2)) hmv
      (by fun_prop)) hc (by fun_prop)).congr fun q => (firstStepL_eq _ _ _ _).symm
  · obtain ⟨hsub, hlen⟩ := foldl_firstStepL_sub (mv p.1) (lt p.1) p.2 ((p.2.reverse).take j) []
      (fun e he => List.mem_reverse.mp (List.mem_of_mem_take he)) (by simp) (by simp)
    have h2 : codeLen p.2 ≤ codeLen p := codeLen_snd_le _ _
    refine (hL _ 1 (codeLen p) hlen fun e he => (codeLen_le_of_mem (hsub e he)).trans h2).trans ?_
    simp only [pow_one]
    nlinarith

end PolyTime

end SearchCert

/-! ## The step of the walk -/

section Step

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-is-frac"
  (statement := /-- The test $0<x<D$ is polynomial-time. -/)]
theorem isFrac' {D x : α → ℤ} (hD : PolyTime D) (hx : PolyTime x) :
    PolyTime fun a => isFrac (D a) (x a) := by
  unfold isFrac; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-sub-row"
  (statement := /-- The restriction of a row vector to the fractional columns is
    polynomial-time. -/)]
theorem subRow' {D : α → ℤ} {Xs r : α → List ℤ} (hD : PolyTime D) (hXs : PolyTime Xs)
    (hr : PolyTime r) : PolyTime fun a => subRow (D a) (Xs a) (r a) := by
  unfold subRow
  have : PolyTime fun a => ((r a).zip (Xs a)).filter fun p => isFrac (D a) p.2 :=
    filter (p := fun a (p : ℤ × ℤ) => isFrac (D a) p.2) (by fun_prop) (by fun_prop)
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-num-frac"
  (statement := /-- The number of fractional columns is polynomial-time. -/)]
theorem numFrac' {D : α → ℤ} {Xs : α → List ℤ} (hD : PolyTime D) (hXs : PolyTime Xs) :
    PolyTime fun a => numFrac (D a) (Xs a) := by
  unfold numFrac
  have : PolyTime fun a => (Xs a).filter (isFrac (D a)) :=
    filter (p := fun a x => isFrac (D a) x) (by fun_prop) hXs
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-scatter"
  (statement := /-- Writing a vector over the fractional columns back over all columns is
    polynomial-time. -/)]
theorem scatter' {D : α → ℤ} {Xs w : α → List ℤ} (hD : PolyTime D) (hXs : PolyTime Xs)
    (hw : PolyTime w) : PolyTime fun a => scatter (D a) (Xs a) (w a) := by
  unfold scatter
  refine map (f := fun a b => if isFrac (D a) ((Xs a).getD b 0) = true then
    (w a).getD (rankFrac (D a) (Xs a) b) 0 else 0) ?_ (by fun_prop)
  refine iteBool (by fun_prop) ?_ (by fun_prop)
  unfold rankFrac
  have : PolyTime fun q : α × ℕ => ((Xs q.1).take q.2).filter (isFrac (D q.1)) :=
    filter (p := fun (q : α × ℕ) x => isFrac (D q.1) x) (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop, blueprint "uni:rc-poly-time-ker-vec-l"
  (statement := /-- The integer kernel vector of polynomial-time data is polynomial-time. -/)]
theorem kerVecL' {m n : α → ℕ} {rows : α → List (List ℤ)} (hm : PolyTime m)
    (hn : PolyTime n) (hr : PolyTime rows) : PolyTime fun a => kerVecL (m a) (n a) (rows a) :=
  comp kerVecL_polyTime (prodMk hm (prodMk hn hr))

@[fun_prop, blueprint "uni:rc-poly-time-walk-dir"
  (statement := /-- The direction of a move is polynomial-time. -/)]
theorem walkDir' {D : α → ℤ} {Xs : α → List ℤ} {S : α → List (List ℤ)} (hD : PolyTime D)
    (hXs : PolyTime Xs) (hS : PolyTime S) : PolyTime fun a => walkDir (D a) (Xs a) (S a) := by
  unfold walkDir
  have : PolyTime fun a => (S a).map (subRow (D a) (Xs a)) :=
    map (f := fun a r => subRow (D a) (Xs a) r) (by fun_prop) hS
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-wall-num"
  (statement := /-- The numerator of a wall time is polynomial-time. -/)]
theorem wallNum' {D X v : α → ℤ} (hD : PolyTime D) (hX : PolyTime X) (hv : PolyTime v) :
    PolyTime fun a => wallNum (D a) (X a) (v a) := by
  unfold wallNum; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-hits-l"
  (statement := /-- The comparison of two wall times is polynomial-time. -/)]
theorem hitsL' {D : α → ℤ} {p q : α → ℤ × ℤ} (hD : PolyTime D) (hp : PolyTime p)
    (hq : PolyTime q) : PolyTime fun a => hitsL (D a) (p a) (q a) := by
  unfold hitsL; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-move-cands"
  (statement := /-- The (numerator, velocity) pairs of the fractional columns are
    polynomial-time. -/)]
theorem moveCands' {D : α → ℤ} {Xs v : α → List ℤ} (hD : PolyTime D) (hXs : PolyTime Xs)
    (hv : PolyTime v) : PolyTime fun a => moveCands (D a) (Xs a) (v a) := by
  unfold moveCands
  exact filter (p := fun a (p : ℤ × ℤ) => isFrac (D a) p.1) (by fun_prop) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:rc-poly-time-move-case"
  (statement := /-- The move on the list of the first coordinate to hit a wall is
    polynomial-time. -/)]
theorem moveCase' {s : α → WalkSt} {v : α → List ℤ} {l : α → List (ℤ × ℤ)} (hs : PolyTime s)
    (hv : PolyTime v) (hl : PolyTime l) : PolyTime fun a => moveCase (s a) (v a) (l a) := by
  refine listCases (F := fun a l => moveCase (s a) (v a) l) (d := s)
    (f := fun a p _ => ((s a).1 * |p.2|, ((s a).2.1.zip (v a)).map fun q =>
      q.1 * |p.2| + wallNum (s a).1 p.1 p.2 * q.2, (s a).2.2))
    (fun _ => rfl) (fun _ _ _ => rfl) hl hs ?_
  refine prodMk (by fun_prop) (prodMk ?_ (by fun_prop))
  exact map (f := fun (r : α × (ℤ × ℤ) × List (ℤ × ℤ)) (q : ℤ × ℤ) =>
    q.1 * |r.2.1.2| + wallNum (s r.1).1 r.2.1.1 r.2.1.2 * q.2) (by fun_prop) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:rc-poly-time-drop-case"
  (statement := /-- Dropping the row found by the search is polynomial-time. -/)]
theorem dropCase' {s : α → WalkSt} {l : α → List (List ℤ)} (hs : PolyTime s)
    (hl : PolyTime l) : PolyTime fun a => dropCase (s a) (l a) :=
  listCases (F := fun a l => dropCase (s a) l) (d := s)
    (f := fun a r _ => ((s a).1, (s a).2.1, (s a).2.2.erase r))
    (fun _ => rfl) (fun _ _ _ => rfl) hl hs (by fun_prop)

end PolyTime

@[blueprint "uni:rc-walk-step-l-poly-time"
  (statement := /-- \textbf{One step of the walk is polynomial-time} (on every state; in a
    model for first-order certificates with integer division and bounded folds). -/)]
theorem walkStepL_polyTime : PolyTime fun s : WalkSt => walkStepL s := by
  have hmv : PolyTime fun p : WalkSt × (ℤ × ℤ) => p.2.2 != 0 :=
    PolyTime.bne' (by fun_prop) (by fun_prop)
  have hlt : PolyTime fun p : WalkSt × (ℤ × ℤ) × (ℤ × ℤ) => hitsL p.1.1 p.2.1 p.2.2 := by
    fun_prop
  have hdir : PolyTime fun s : WalkSt => walkDir s.1 s.2.1 s.2.2 := by fun_prop
  have hcand : PolyTime fun s : WalkSt => moveCands s.1 s.2.1 (walkDir s.1 s.2.1 s.2.2) :=
    PolyTime.moveCands' (by fun_prop) (by fun_prop) hdir
  have hf1 := PolyTime.firstByL_pair (mv := fun (_ : WalkSt) (p : ℤ × ℤ) => p.2 != 0)
    (lt := fun s => hitsL s.1) hmv hlt
  have hfirst : PolyTime fun s : WalkSt => firstByL (fun p => p.2 != 0) (hitsL s.1)
      (moveCands s.1 s.2.1 (walkDir s.1 s.2.1 s.2.2)) :=
    PolyTime.comp (f := fun p : WalkSt × List (ℤ × ℤ) =>
      firstByL (fun q : ℤ × ℤ => q.2 != 0) (hitsL p.1.1) p.2)
      (g := fun s : WalkSt => (s, moveCands s.1 s.2.1 (walkDir s.1 s.2.1 s.2.2))) hf1
      (PolyTime.prodMk PolyTime.id' hcand)
  have hw : PolyTime fun p : WalkSt × List ℤ × List ℤ =>
      decide (rowW p.1.1 p.1.2.1 p.2.1 < rowW p.1.1 p.1.2.1 p.2.2) := by
    unfold rowW; fun_prop
  have hl1 := PolyTime.firstByL_pair (mv := fun (_ : WalkSt) (_ : List ℤ) => true)
    (lt := fun s r t => decide (rowW s.1 s.2.1 r < rowW s.1 s.2.1 t)) (by fun_prop) hw
  have hlight : PolyTime fun s : WalkSt => firstByL (fun _ => true)
      (fun r t => decide (rowW s.1 s.2.1 r < rowW s.1 s.2.1 t)) s.2.2 :=
    PolyTime.comp (f := fun p : WalkSt × List (List ℤ) => firstByL (fun _ => true)
      (fun r t => decide (rowW p.1.1 p.1.2.1 r < rowW p.1.1 p.1.2.1 t)) p.2)
      (g := fun s : WalkSt => (s, s.2.2)) hl1 (PolyTime.prodMk PolyTime.id' (by fun_prop))
  have hmove : PolyTime fun s : WalkSt => moveCase s (walkDir s.1 s.2.1 s.2.2)
      (firstByL (fun p => p.2 != 0) (hitsL s.1) (moveCands s.1 s.2.1 (walkDir s.1 s.2.1 s.2.2))) :=
    PolyTime.moveCase' PolyTime.id' hdir hfirst
  have hdrop : PolyTime fun s : WalkSt => dropCase s (firstByL (fun _ => true)
      (fun r t => decide (rowW s.1 s.2.1 r < rowW s.1 s.2.1 t)) s.2.2) :=
    PolyTime.dropCase' PolyTime.id' hlight
  have hn : PolyTime fun s : WalkSt => numFrac s.1 s.2.1 := by fun_prop
  unfold walkStepL
  exact PolyTime.ite (PolyTime.decideEq hn (PolyTime.const 0)) PolyTime.id'
    (PolyTime.ite (PolyTime.decide_lt (by fun_prop) hn) hmove hdrop)

end Step

/-! ## The size invariant -/

section Inst

@[blueprint "uni:rc-in-mat"
  (statement := /-- The integer matrix of a list of rows with $m$ columns: rows the positions of
    the list, columns $\mathrm{Fin}\,m$, entry $M_i[j]$ ($0$ if there is none). -/)]
def inMat (m : ℕ) (M : List (List ℤ)) : Fin M.length → Fin m → ℤ := fun i j => M[i].getD j 0

@[blueprint "uni:rc-get-d-mem"
  (statement := /-- An entry of a list read with the default $0$ is an element of the list or
    $0$. -/)]
theorem getD_mem_or_zero (r : List ℤ) (j : ℕ) : r.getD j 0 ∈ r ∨ r.getD j 0 = 0 := by
  by_cases h : j < r.length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.mp h))

@[blueprint "uni:rc-to-wl-start"
  (statement := /-- The start of the walk on first-order data is the typed start
    ($D=2$, $X\equiv1$, all rows) of the matrix of the list, read on the columns. -/)]
theorem toWL_start (m : ℕ) (M : List (List ℤ)) :
    toWL (inMat m M) (List.finRange m) (2, fun _ => 1, List.finRange M.length) =
      (2, List.replicate m 1, normRowsW m M) := by
  have hrow : ∀ i : Fin M.length, (List.finRange m).map (inMat m M i) =
      (List.range m).map fun b => M[i].getD b 0 := fun i =>
    List.ext_getElem (by simp) fun b h1 h2 => by simp [inMat]
  simp only [toWL, Nat.cast_ofNat, List.map_const', List.length_finRange, hrow, normRowsW]
  congr 2
  calc _ = ((List.finRange M.length).map fun i => M[i]).map
        (fun r => (List.range m).map fun b => r.getD b 0) := by rw [List.map_map]; rfl
    _ = _ := congrArg (List.map _) (List.map_getElem_finRange M)

end Inst

section Typed

variable {R C : Type*}

@[blueprint "uni:rc-walk-step-t-rows-length"
  (statement := /-- A step of the walk does not lengthen the list of retained rows. -/)]
theorem walkStepT_rows_length [DecidableEq R] [DecidableEq C] (A : R → C → ℤ)
    (cols : List C) (t : ℕ × (C → ℤ) × List R) :
    (walkStepT A cols t).2.2.length ≤ t.2.2.length := by
  unfold walkStepT
  split_ifs
  · exact le_rfl
  · split <;> exact le_rfl
  · split
    · exact List.length_erase_le
    · exact le_rfl

@[blueprint "uni:rc-iterate-walk-step-t-rows-length"
  (statement := /-- Along the walk the list of retained rows does not lengthen. -/)]
theorem iterate_walkStepT_rows_length [DecidableEq R] [DecidableEq C] (A : R → C → ℤ)
    (cols : List C) : ∀ (k : ℕ) (t : ℕ × (C → ℤ) × List R),
      ((walkStepT A cols)^[k] t).2.2.length ≤ t.2.2.length
  | 0, _ => le_rfl
  | k + 1, t => by
    rw [Function.iterate_succ_apply]
    exact (iterate_walkStepT_rows_length A cols k _).trans (walkStepT_rows_length A cols t)

end Typed

@[blueprint "uni:rc-size-walk-bound"
  (statement := /-- For $m\le L$ and $Q=L+1$: the bit length of $2\,W^m$,
    $W=m!\,(2^L+1)^m$, is at most $6Q^3$. -/)]
theorem size_two_mul_walkBound_pow_le (m L : ℕ) (hm : m ≤ L) :
    (2 * walkBound m (2 ^ L) ^ m).size ≤ 6 * (L + 1) ^ 3 := by
  have h1 := Nat.size_mul_le 2 (walkBound m (2 ^ L) ^ m)
  have h2 := Nat.size_pow_le (walkBound m (2 ^ L)) m
  have h3 := Nat.size_mul_le m.factorial ((2 ^ L + 1) ^ m)
  have h4 := Nat.size_factorial_le m
  have h5 := Nat.size_pow_le (2 ^ L + 1) m
  have h6 := size_two_pow_succ_le L
  have h7 : m.size ≤ L := (size_le_self' m).trans hm
  have h2s : (2 : ℕ).size = 2 := by decide
  unfold walkBound at h1 h2 ⊢
  have hW : (m.factorial * (2 ^ L + 1) ^ m).size ≤ 3 * (L + 1) ^ 2 := by
    have : m * m.size ≤ L * L := Nat.mul_le_mul hm h7
    have : m * (2 ^ L + 1).size ≤ L * (L + 2) := Nat.mul_le_mul hm h6
    nlinarith
  have : m * (m.factorial * (2 ^ L + 1) ^ m).size ≤ L * (3 * (L + 1) ^ 2) :=
    Nat.mul_le_mul hm hW
  nlinarith

section Bound

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]

@[blueprint "uni:rc-walk-l-prefix-code-len"
  (statement := /-- \textbf{The size invariant in words.} In a model for first-order
    certificates with integer division and bounded folds there are constants $c,a$ such that
    for every input $x=(m,M)$ and every $j$, the state of the walk on first-order data from
    the start of the rounded point after $j$ steps has a word of length at most
    $c(|x|+1)^a$. -/)]
theorem walkL_prefix_codeLen_le : ∃ c a : ℕ, ∀ (x : ℕ × List (List ℤ)) (j : ℕ),
    codeLen (((List.range (x.1 + x.2.length)).take j).foldl (fun c _ => walkStepL c)
      (2, List.replicate x.1 1, normRowsW x.1 x.2)) ≤ c * (codeLen x + 1) ^ a := by
  obtain ⟨cI, hcI⟩ := codeLen_int_le_of_size
  obtain ⟨cIL, hcIL⟩ := codeLen_intList_le
  obtain ⟨cT, hcT⟩ := codeLen_intTable_le
  obtain ⟨cP, hcP⟩ := codeLen_prod_le
  refine ⟨7 * cI + 7 * cIL + cT + 2 * cP, 4, fun x j => ?_⟩
  obtain ⟨m, M⟩ := x
  simp only
  set L := codeLen (m, M) with hL
  set Q := L + 1 with hQ
  /- Step 1: the dimensions and the entries of the input are bounded by its word. -/
  have hmL : m ≤ L := (le_codeLen_nat m).trans (codeLen_fst_le m M)
  have hML : codeLen M ≤ L := codeLen_snd_le m M
  have hnL : M.length ≤ L := (length_le_codeLen M).trans hML
  have hent : ∀ i : Fin M.length, ∀ b : ℕ, (M[i].getD b 0).natAbs.size ≤ L := fun i b => by
    rcases getD_mem_or_zero M[i] b with h | h
    · exact (size_le_codeLen_of_mem₂ (List.getElem_mem _) h).trans hML
    · rw [h]; simp
  have ha : ∀ i j, |inMat m M i j| ≤ ((2 ^ L : ℕ) : ℤ) := fun i j =>
    abs_le_two_pow_of_size_le (hent i j)
  /- Step 2: the state is the typed walk of the matrix of the input, read on the columns. -/
  rw [List.take_range]
  change codeLen (walkL _ _) ≤ _
  rw [walkL_eq_iterate, ← toWL_start, iterate_walkStepL_toWL _ _ (List.nodup_finRange m)]
  obtain ⟨-, hX, hDle⟩ := iterate_walkStepT_inv (inMat m M) (List.finRange m)
    (List.nodup_finRange m) List.mem_finRange ha (min j (m + M.length))
    (2, fun _ => 1, List.finRange M.length) (by norm_num) fun _ => by norm_num
  have hS := iterate_walkStepT_rows_length (inMat m M) (List.finRange m)
    (min j (m + M.length)) (2, fun _ => 1, List.finRange M.length)
  rw [List.length_finRange] at hDle
  simp only [List.length_finRange] at hS
  generalize (walkStepT (inMat m M) (List.finRange m))^[min j (m + M.length)]
    (2, fun _ => 1, List.finRange M.length) = t at hX hDle hS ⊢
  /- Step 3: the bit lengths of the denominator and of the numerators. -/
  have hsD : t.1.size ≤ 6 * Q ^ 3 :=
    (Nat.size_le_size hDle).trans (size_two_mul_walkBound_pow_le m L hmL)
  have hsX : ∀ e ∈ (List.finRange m).map t.2.1, e.natAbs.size ≤ 6 * Q ^ 3 := fun e he => by
    obtain ⟨j', -, rfl⟩ := List.mem_map.mp he
    have h1 : (t.2.1 j').natAbs ≤ t.1 := by
      have := hX j'
      omega
    exact (Nat.size_le_size h1).trans hsD
  /- Step 4: the words of the three parts and of the state. -/
  have hQ1 : 1 ≤ Q := by omega
  have hDc : codeLen ((t.1 : ℕ) : ℤ) ≤ cI * (6 * Q ^ 3 + 1) :=
    hcI _ _ (by rw [Int.natAbs_natCast]; exact hsD)
  have hXc : codeLen ((List.finRange m).map t.2.1) ≤ cIL * ((m + 1) * (6 * Q ^ 3 + 1)) :=
    hcIL _ m _ (by simp) hsX
  have hSc : codeLen (t.2.2.map fun i => (List.finRange m).map (inMat m M i)) ≤
      cT * ((M.length + 1) * ((m + 1) * (L + 1))) := by
    refine hcT _ M.length m L (by simpa using hS) fun r hr => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp he
    exact hent i b
  have e1 := hcP ((t.1 : ℕ) : ℤ) ((List.finRange m).map t.2.1,
    t.2.2.map fun i => (List.finRange m).map (inMat m M i))
  have e2 := hcP ((List.finRange m).map t.2.1)
    (t.2.2.map fun i => (List.finRange m).map (inMat m M i))
  change codeLen (((t.1 : ℕ) : ℤ), (List.finRange m).map t.2.1,
    t.2.2.map fun i => (List.finRange m).map (inMat m M i)) ≤ _
  /- Step 5: the polynomial. -/
  have q3 : Q ^ 3 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by norm_num)
  have q0 : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ hQ1
  have q4 : 1 ≤ Q ^ 4 := Nat.one_le_pow _ _ hQ1
  have hm1 : m + 1 ≤ Q := by omega
  have hn1 : M.length + 1 ≤ Q := by omega
  have b1 : cI * (6 * Q ^ 3 + 1) ≤ 7 * cI * Q ^ 4 := by nlinarith
  have b2 : cIL * ((m + 1) * (6 * Q ^ 3 + 1)) ≤ 7 * cIL * Q ^ 4 := by
    have : (m + 1) * (6 * Q ^ 3 + 1) ≤ Q * (7 * Q ^ 3) :=
      Nat.mul_le_mul hm1 (by omega)
    have e : Q * (7 * Q ^ 3) = 7 * Q ^ 4 := by ring
    nlinarith
  have b3 : cT * ((M.length + 1) * ((m + 1) * (L + 1))) ≤ cT * Q ^ 4 := by
    have : (M.length + 1) * ((m + 1) * (L + 1)) ≤ Q * (Q * Q) :=
      Nat.mul_le_mul hn1 (Nat.mul_le_mul hm1 le_rfl)
    have e : Q * (Q * Q) = Q ^ 3 := by ring
    exact Nat.mul_le_mul_left _ (this.trans (e ▸ q3))
  have b4 : 2 * cP ≤ 2 * cP * Q ^ 4 := Nat.le_mul_of_pos_right _ q4
  nlinarith

end Bound

/-! ## The certificates -/

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]

@[blueprint "uni:rc-round-point-l-poly-time"
  (statement := /-- \textbf{The rounded point is polynomial-time.} In a model for first-order
    certificates with integer division and bounded folds, $(m,M)\mapsto$ the rounded point
    $(D,X)$ on first-order data is polynomial-time ($m$ in unary, entries in binary), on
    every input. On the row vectors of a matrix over a duplicate-free list of columns it is
    the rounded point `roundPoint` (`uni:rl-round-point-l-eq`). -/)]
theorem roundPointL_polyTime :
    PolyTime fun x : ℕ × List (List ℤ) => roundPointL x.1 x.2 := by
  have hs : PolyTime fun x : ℕ × List (List ℤ) =>
      ((2 : ℤ), List.replicate x.1 (1 : ℤ), normRowsW x.1 x.2) := by
    unfold normRowsW
    have : PolyTime fun x : ℕ × List (List ℤ) =>
        x.2.map fun r => (List.range x.1).map fun b => r.getD b 0 :=
      PolyTime.map (f := fun (x : ℕ × List (List ℤ)) (r : List ℤ) =>
        (List.range x.1).map fun b => r.getD b 0) (by fun_prop) (by fun_prop)
    exact PolyTime.prodMk (by fun_prop) (PolyTime.prodMk
      (PolyTime.replicate' (by fun_prop) (by fun_prop)) this)
  have hw : PolyTime fun x : ℕ × List (List ℤ) =>
      walkL (x.1 + x.2.length) (2, List.replicate x.1 1, normRowsW x.1 x.2) := by
    unfold walkL
    exact PolyTime.foldlPoly (l := fun x : ℕ × List (List ℤ) => List.range (x.1 + x.2.length))
      (s := fun x => (2, List.replicate x.1 1, normRowsW x.1 x.2))
      (g := fun _ c _ => walkStepL c) (by fun_prop) hs
      (PolyTime.comp walkStepL_polyTime (by fun_prop)) walkL_prefix_codeLen_le
  unfold roundPointL
  fun_prop

@[blueprint "uni:rc-two-coloring-l-poly-time"
  (statement := /-- \textbf{The two-colouring is polynomial-time} on first-order data, on
    every input. -/)]
theorem twoColoringL_polyTime :
    PolyTime fun x : ℕ × List (List ℤ) => twoColoringL x.1 x.2 := by
  unfold twoColoringL
  exact PolyTime.map (f := fun (x : ℕ × List (List ℤ)) (z : ℤ) =>
    decide (z = (roundPointL x.1 x.2).1))
    (PolyTime.decideEq (by fun_prop)
      (PolyTime.fst (PolyTime.comp roundPointL_polyTime (by fun_prop))))
    (PolyTime.snd roundPointL_polyTime)

end Cert

/-! ## The colouring tables -/

@[blueprint "uni:rc-pad-q"
  (statement := /-- The number of rounds allowed by a pad $P$: $Q$ if $2^Q\le P$, and $0$
    otherwise. -/)]
def padQ (Q P : ℕ) : ℕ := if 2 ^ Q ≤ P then Q else 0

@[blueprint "uni:rc-pad-q-eq"
  (statement := /-- If $2^Q\le P$ the pad allows all $Q$ rounds. -/)]
theorem padQ_eq {Q P : ℕ} (h : 2 ^ Q ≤ P) : padQ Q P = Q := ite_eq_left h

@[blueprint "uni:rc-pad-q-le"
  (statement := /-- The allowed number of rounds is at most $Q$ and $2^{\mathrm{padQ}}\le
    P+1$. -/)]
theorem padQ_le (Q P : ℕ) : padQ Q P ≤ Q ∧ 2 ^ padQ Q P ≤ P + 1 := by
  unfold padQ
  split_ifs with h
  · exact ⟨le_rfl, by omega⟩
  · exact ⟨Nat.zero_le _, by simp⟩

@[blueprint "uni:rc-length-all-vecs-l"
  (statement := /-- There are $2^Q$ bit lists of length $Q$, each of length $Q$. -/)]
theorem allVecsL_length : ∀ Q : ℕ, (allVecsL Q).length = 2 ^ Q ∧ ∀ k ∈ allVecsL Q, k.length = Q
  | 0 => ⟨rfl, by simp [allVecsL]⟩
  | Q + 1 => by
    obtain ⟨h1, h2⟩ := allVecsL_length Q
    refine ⟨?_, fun k hk => ?_⟩
    · rw [allVecsL, List.length_flatMap, pow_succ, ← h1]
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, List.map_const',
        List.sum_replicate, smul_eq_mul]
    · rw [allVecsL, List.mem_flatMap] at hk
      obtain ⟨k', hk', hk⟩ := hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp [h2 k' hk']

@[blueprint "uni:rc-iterate-color-round-l"
  (statement := /-- After $i$ rounds the list of bit lists is that of length $i$, and the table
    has at most $m$ colours of at most $i$ bits. -/)]
theorem iterate_colorRoundL (m : ℕ) (M : List (List ℤ)) : ∀ i : ℕ,
    ((colorRoundL m M)^[i] (List.replicate m [], [[]])).2 = allVecsL i ∧
      ((colorRoundL m M)^[i] (List.replicate m [], [[]])).1.length ≤ m ∧
      ∀ c ∈ ((colorRoundL m M)^[i] (List.replicate m [], [[]])).1, c.length ≤ i
  | 0 => ⟨rfl, by simp, fun c hc => by simp [List.eq_of_mem_replicate hc]⟩
  | i + 1 => by
    obtain ⟨h1, h2, h3⟩ := iterate_colorRoundL m M i
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [colorRoundL, h1]; rfl, ?_, fun c hc => ?_⟩
    · simp only [colorRoundL, colorStepL, List.length_map, List.length_zip]
      exact (min_le_right _ _).trans h2
    · simp only [colorRoundL, colorStepL, List.mem_map] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      have := h3 p.2 (List.of_mem_zip hp).2
      simp only [List.length_cons]
      omega

section ColorCert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:rc-poly-time-pad-q"
  (statement := /-- The allowed number of rounds is polynomial-time (numbers in unary). -/)]
theorem PolyTime.padQ' {Q P : α → ℕ} (hQ : PolyTime Q) (hP : PolyTime P) :
    PolyTime fun x => padQ (Q x) (P x) := by
  have hd : PolyTime fun x => decide (CertFO.minPow2 (P x + 1) (Q x) < P x + 1) := by fun_prop
  refine (PolyTime.ite (c := fun x => 2 ^ Q x ≤ P x) (hd.congr fun x => ?_) hQ
    (PolyTime.const 0)).congr fun x => rfl
  rw [CertFO.minPow2, decide_eq_decide]
  omega

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:rc-poly-time-refined-rows-l"
  (statement := /-- The rows of the refined matrix are polynomial-time. -/)]
theorem PolyTime.refinedRowsL' {M : α → List (List ℤ)} {χ vecs : α → List (List Bool)}
    (hM : PolyTime M) (hχ : PolyTime χ) (hv : PolyTime vecs) :
    PolyTime fun x => refinedRowsL (M x) (χ x) (vecs x) := by
  unfold refinedRowsL
  refine PolyTime.flatMap (f := fun x r => (vecs x).map fun k =>
    (r.zip (χ x)).map fun p => if p.2 = k then p.1 else 0) ?_ hM
  refine PolyTime.map (f := fun (q : α × List ℤ) k =>
    (q.2.zip (χ q.1)).map fun p => if p.2 = k then p.1 else 0) (l := fun q => vecs q.1) ?_
    (by fun_prop)
  exact PolyTime.map (f := fun (q : (α × List ℤ) × List Bool) (p : ℤ × List Bool) =>
    if p.2 = q.2 then p.1 else 0) (l := fun q => q.1.2.zip (χ q.1.1)) (by fun_prop)
    (by fun_prop)

@[blueprint "uni:rc-color-step-l-poly-time"
  (statement := /-- One round of the colouring is polynomial-time in the data, the list of bit
    lists and the table. -/)]
theorem colorStepL_polyTime : PolyTime fun p : (ℕ × List (List ℤ)) ×
    (List (List Bool) × List (List Bool)) => colorStepL p.1.1 p.1.2 p.2.2 p.2.1 := by
  have hr : PolyTime fun p : (ℕ × List (List ℤ)) × (List (List Bool) × List (List Bool)) =>
      refinedRowsL p.1.2 p.2.1 p.2.2 := PolyTime.refinedRowsL' (by fun_prop) (by fun_prop)
        (by fun_prop)
  have ht : PolyTime fun p : (ℕ × List (List ℤ)) × (List (List Bool) × List (List Bool)) =>
      twoColoringL p.1.1 (refinedRowsL p.1.2 p.2.1 p.2.2) :=
    PolyTime.comp (f := fun y : ℕ × List (List ℤ) => twoColoringL y.1 y.2)
      (g := fun p : (ℕ × List (List ℤ)) × (List (List Bool) × List (List Bool)) =>
        (p.1.1, refinedRowsL p.1.2 p.2.1 p.2.2))
      twoColoringL_polyTime (PolyTime.prodMk (by fun_prop) hr)
  have hz : PolyTime fun p : (ℕ × List (List ℤ)) × (List (List Bool) × List (List Bool)) =>
      (twoColoringL p.1.1 (refinedRowsL p.1.2 p.2.1 p.2.2)).zip p.2.1 :=
    PolyTime.zip' ht (by fun_prop)
  exact PolyTime.map (f := fun _ (p : Bool × List Bool) => p.1 :: p.2) (by fun_prop) hz

@[blueprint "uni:rc-color-round-l-poly-time"
  (statement := /-- One round on the pair (table, list of bit lists) is polynomial-time. -/)]
theorem colorRoundL_polyTime : PolyTime fun p : (ℕ × List (List ℤ)) ×
    (List (List Bool) × List (List Bool)) => colorRoundL p.1.1 p.1.2 p.2 := by
  have hv : PolyTime fun p : (ℕ × List (List ℤ)) × (List (List Bool) × List (List Bool)) =>
      p.2.2.flatMap fun k => [false :: k, true :: k] :=
    PolyTime.flatMap (f := fun _ k => [false :: k, true :: k]) (by fun_prop) (by fun_prop)
  exact (PolyTime.prodMk colorStepL_polyTime hv).congr fun _ => rfl

omit [PolyTimeIntDiv] in
@[blueprint "uni:rc-iterate-color-round-l-code-len"
  (statement := /-- The word of the state after $i\le\mathrm{padQ}(Q,P)$ rounds is at most
    $c(|x|+1)^2$ for the input $x=((m,M,Q),P)$. -/)]
theorem iterate_colorRoundL_codeLen : ∃ c a : ℕ, ∀ (y : (ℕ × List (List ℤ) × ℕ) × ℕ) (i : ℕ),
    i ≤ padQ y.1.2.2 y.2 →
      codeLen ((colorRoundL y.1.1 y.1.2.1)^[i] (List.replicate y.1.1 [], [[]])) ≤
        c * (codeLen y + 1) ^ a := by
  obtain ⟨cB, hcB⟩ := codeLen_boolList_le
  obtain ⟨cL, hcL⟩ := codeLen_list_le_of_length
  obtain ⟨cP, hcP⟩ := codeLen_prod_le
  refine ⟨3 * (cB + cL) + cP, 2, fun y i hi => ?_⟩
  obtain ⟨⟨m, M, Q⟩, P⟩ := y
  simp only at hi ⊢
  set L := codeLen ((m, M, Q), P)
  have hmL : m ≤ L := (le_codeLen_nat m).trans ((codeLen_fst_le m (M, Q)).trans
    (codeLen_fst_le _ P))
  have hQL : Q ≤ L := (le_codeLen_nat Q).trans ((codeLen_snd_le M Q).trans
    ((codeLen_snd_le m (M, Q)).trans (codeLen_fst_le _ P)))
  have hPL : P ≤ L := (le_codeLen_nat P).trans (codeLen_snd_le _ P)
  obtain ⟨hq1, hq2⟩ := padQ_le Q P
  have hiQ : i ≤ L := hi.trans (hq1.trans hQL)
  have h2i : 2 ^ i ≤ L + 1 :=
    (Nat.pow_le_pow_right (by norm_num) hi).trans (hq2.trans (by omega))
  obtain ⟨e1, e2, e3⟩ := iterate_colorRoundL m M i
  generalize (colorRoundL m M)^[i] (List.replicate m [], [[]]) = st at e1 e2 e3 ⊢
  obtain ⟨T, V⟩ := st
  simp only at e1 e2 e3
  subst e1
  obtain ⟨a1, a2⟩ := allVecsL_length i
  have hT := hcL T m (cB * (L + 1)) e2 fun c hc =>
    (hcB c).trans (Nat.mul_le_mul_left _ (by have := e3 c hc; omega))
  have hV := hcL (allVecsL i) (L + 1) (cB * (L + 1)) (by rw [a1]; exact h2i) fun c hc =>
    (hcB c).trans (Nat.mul_le_mul_left _ (by have := a2 c hc; omega))
  have hpair := hcP T (allVecsL i)
  have hm1 : m + 1 ≤ L + 1 := by omega
  set Q' := L + 1
  have hQ1 : 1 ≤ Q' := by omega
  have b1 : (m + 1) * (cB * Q' + cL) ≤ (cB + cL) * Q' ^ 2 := by
    have h1 : cB * Q' + cL ≤ (cB + cL) * Q' := by nlinarith
    calc (m + 1) * (cB * Q' + cL) ≤ Q' * ((cB + cL) * Q') := Nat.mul_le_mul hm1 h1
      _ = (cB + cL) * Q' ^ 2 := by ring
  have b2 : (Q' + 1) * (cB * Q' + cL) ≤ 2 * (cB + cL) * Q' ^ 2 := by
    have h1 : cB * Q' + cL ≤ (cB + cL) * Q' := by nlinarith
    calc (Q' + 1) * (cB * Q' + cL) ≤ (2 * Q') * ((cB + cL) * Q') :=
          Nat.mul_le_mul (by omega) h1
      _ = 2 * (cB + cL) * Q' ^ 2 := by ring
  have b3 : cP ≤ cP * Q' ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have : codeLen (T, allVecsL i) ≤ (cB + cL) * Q' ^ 2 + 2 * (cB + cL) * Q' ^ 2 + cP * Q' ^ 2 :=
    by omega
  calc codeLen (T, allVecsL i) ≤ (cB + cL) * Q' ^ 2 + 2 * (cB + cL) * Q' ^ 2 + cP * Q' ^ 2 :=
        this
    _ = (3 * (cB + cL) + cP) * Q' ^ 2 := by ring

@[blueprint "uni:rc-coloring-pad-l-poly-time"
  (statement := /-- \textbf{The colouring table is polynomial-time with a pad.} In a model for
    first-order certificates with integer division and bounded folds, the map from
    $((m,M,Q),P)$ ($m,Q,P$ in unary) to the table of $\mathrm{padQ}(Q,P)$ rounds is
    polynomial-time, on every input; if $2^Q\le P$ it is the table of $Q$ rounds
    (`uni:rc-pad-q-eq`), and on row vectors it is the computed colouring
    (`uni:rl-coloring-l-eq`). -/)]
theorem coloringPadL_polyTime : PolyTime fun y : (ℕ × List (List ℤ) × ℕ) × ℕ =>
    coloringL y.1.1 y.1.2.1 (padQ y.1.2.2 y.2) := by
  have hs : PolyTime fun y : (ℕ × List (List ℤ) × ℕ) × ℕ =>
      (List.replicate y.1.1 ([] : List Bool), [([] : List Bool)]) := by
    refine PolyTime.prodMk ((PolyTime.map (f := fun _ (_ : ℕ) => ([] : List Bool))
      (by fun_prop) (PolyTime.range (n := fun y : (ℕ × List (List ℤ) × ℕ) × ℕ => y.1.1)
      (by fun_prop))).congr fun y => ?_) (by fun_prop)
    simp [List.map_const']
  have hf : PolyTime fun p : ((ℕ × List (List ℤ) × ℕ) × ℕ) ×
      (List (List Bool) × List (List Bool)) => colorRoundL p.1.1.1 p.1.1.2.1 p.2 :=
    PolyTime.comp (f := fun p : (ℕ × List (List ℤ)) × (List (List Bool) × List (List Bool)) =>
      colorRoundL p.1.1 p.1.2 p.2)
      (g := fun p : ((ℕ × List (List ℤ) × ℕ) × ℕ) × (List (List Bool) × List (List Bool)) =>
        ((p.1.1.1, p.1.1.2.1), p.2)) colorRoundL_polyTime (by fun_prop)
  have h := PolyTime.iteratePoly (f := fun (y : (ℕ × List (List ℤ) × ℕ) × ℕ) st =>
      colorRoundL y.1.1 y.1.2.1 st) (s := fun y => (List.replicate y.1.1 [], [[]]))
    (n := fun y => padQ y.1.2.2 y.2) hf hs (by fun_prop) iterate_colorRoundL_codeLen
  exact (PolyTime.fst h).congr fun y => rfl

end ColorCert

end TC0SubExp
