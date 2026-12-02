import TC0SubExp.Uniform.Reduce.WidthGenCertA
import TC0SubExp.Uniform.Reduce.SizeGenCert
import TC0SubExp.Uniform.Top.ParamsCert
import TC0SubExp.Uniform.Pilot.BridgeIntDiv

/-!
# The certificate of the width construction (stage P2, part TW, continued)

`PolyTime (widthGen boGen)` from `PolyTime boGen`, on every input and every pad, in a model with
first-order certificates and bounded folds (`[PolyTimeCertFOModel] [PolyTimeBoundedFold]`, the
classes of `Side/FoldTools.lean`; machine instances `Bridge.certFOModel`, `Bridge.boundedFold`).
The generator is replaced by its capped form (`widthGen_eq_widthGenP`, `WidthGenCertA.lean`),
whose parts are compositions of the closure properties; the three loops are certified with the
tools of `FoldTools.lean`:

* the enumeration of the sublists (`subsP`): `PolyTime.foldlPoly`, the state at most `U` lists
  of sublists of the clause;
* the tie-breaking rule (`pickHeartLP`): `PolyTime.foldlPoly`, the state a member of the list;
* the run of a word from the root (`runLP`): `PolyTime.foldlPoly`, the state at most one node of
  at most `cap` canonical clauses (each with at most `2 n` literals below `n`);
* the walk (`walkLP`): `PolyTime.iterList'`, the state a word not longer than the number of
  steps.

Then `topGen_polyTime_bridge` and `uniformMainTheorem_of_boGen`.
-/

namespace TC0SubExp

namespace Uniform

namespace RawTree

open Sparsification Formula

section Cert

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α : Type} [HasCode α]

/-! ### Clauses and nodes -/

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-univ-lits-poly-time"
  (statement := /-- The list of the literals below $n$ is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem univLits_polyTime {n : α → ℕ} (hn : PolyTime n) :
    PolyTime fun x => univLits (n x) := by
  unfold univLits
  fun_prop

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-canon-poly-time"
  (statement := /-- The canonical form of a clause is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem canon_polyTime {n : α → ℕ} {c : α → List (ℕ × Bool)} (hn : PolyTime n)
    (hc : PolyTime c) : PolyTime fun x => canon (n x) (c x) := by
  unfold canon
  fun_prop

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-fam-l-poly-time"
  (statement := /-- The twin of $\mathcal G^{(j)}_h$ is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem famL_polyTime {N : α → RawCNF} {j : α → ℕ} {h : α → List (ℕ × Bool)}
    (hN : PolyTime N) (hj : PolyTime j) (hh : PolyTime h) :
    PolyTime fun x => famL (N x) (j x) (h x) := by
  unfold famL
  fun_prop

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-added-l-poly-time"
  (statement := /-- The twin of the added sets is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem addedL_polyTime {N : α → RawCNF} {j : α → ℕ} {h : α → List (ℕ × Bool)}
    {b : α → Bool} (hN : PolyTime N) (hj : PolyTime j) (hh : PolyTime h) (hb : PolyTime b) :
    PolyTime fun x => addedL (N x) (j x) (h x) (b x) := by
  have : PolyTime fun x => bif b x then (famL (N x) (j x) (h x)).map
      (fun c => c.filter fun l => decide (l ∉ h x)) else [h x] := by
    fun_prop
  exact this.congr fun x => by cases b x <;> rfl

end Cert

/-! ### Word bounds -/

section Bounds

variable [PolyTimeModel] [PolyTimeBoundedFold]

/-- A list of lists: at most `A` lists of at most `B` elements each of word at most `L`. -/
@[blueprint "uni:twc-code-len-list-list-le"
  (statement := /-- A list of at most $A$ lists of at most $B$ elements of words at most $L$ has a
    word of length at most $(A+1)((B+1)(L+c)+c)$. -/)]
theorem codeLen_listList_le : ∃ c : ℕ, ∀ {β : Type} [HasCode β] (S : List (List β))
    (A B L : ℕ), S.length ≤ A → (∀ s ∈ S, s.length ≤ B ∧ ∀ e ∈ s, codeLen e ≤ L) →
      codeLen S ≤ (A + 1) * ((B + 1) * (L + c) + c) := by
  obtain ⟨c, hc⟩ := codeLen_list_le_of_length
  exact ⟨c, fun S A B L hA hS => hc S A _ hA fun s hs => hc s B L (hS s hs).1 (hS s hs).2⟩

omit [PolyTimeModel] [PolyTimeBoundedFold] in
/-- The polynomial `(A + 1) ((B + 1) (L + c) + c)` with `A, B, L ≤ Q`. -/
@[blueprint "uni:twc-cube-le"
  (statement := /-- $(A+1)((B+1)(L+c)+c)\le(4(c+1)+2c)Q^3$ for $A,B,L\le Q$, $Q\ge1$. -/)]
theorem cube_le {A B L Q c : ℕ} (hQ : 1 ≤ Q) (hA : A ≤ Q) (hB : B ≤ Q) (hL : L ≤ Q) :
    (A + 1) * ((B + 1) * (L + c) + c) ≤ (4 * (c + 1) + 2 * c) * Q ^ 3 := by
  have h1 : A + 1 ≤ 2 * Q := by omega
  have h2 : B + 1 ≤ 2 * Q := by omega
  have h3 : L + c ≤ (c + 1) * Q := by nlinarith
  have h4 : c ≤ c * Q := Nat.le_mul_of_pos_right _ hQ
  calc (A + 1) * ((B + 1) * (L + c) + c)
      ≤ (2 * Q) * ((2 * Q) * ((c + 1) * Q) + c * Q) :=
        Nat.mul_le_mul h1 (Nat.add_le_add (Nat.mul_le_mul h2 h3) h4)
    _ ≤ (2 * Q) * ((2 * Q) * ((c + 1) * Q) + c * Q * Q) := by
        gcongr
    _ = (4 * (c + 1) + 2 * c) * Q ^ 3 := by ring

end Bounds

/-! ### The capped enumeration of sublists -/

section Subs

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold]

omit [PolyTimeCertFOModel] [PolyTimeBoundedFold] in
@[blueprint "uni:twc-subs-p-prefix-spec"
  (statement := /-- Every state of the capped enumeration of the sublists of $l$ has at most
    $\max(U,1)$ members, each a list of literals of $l$ not longer than $l$. -/)]
theorem subsP_prefix_spec (U : ℕ) : ∀ l : List (ℕ × Bool),
    (l.foldl (fun S a => (S ++ S.map (· ++ [a])).take U) [[]]).length ≤ max U 1 ∧
      ∀ s ∈ l.foldl (fun S a => (S ++ S.map (· ++ [a])).take U) [[]],
        s.length ≤ l.length ∧ s ⊆ l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨(List.length_take_le _ _).trans (le_max_left _ _), fun s hs => ?_⟩
    rcases List.mem_append.1 (List.mem_of_mem_take hs) with hs | hs
    · obtain ⟨h1, h2⟩ := ih.2 s hs
      exact ⟨by simp; omega, List.Subset.trans h2 (List.subset_append_left _ _)⟩
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
      obtain ⟨h1, h2⟩ := ih.2 s' hs'
      refine ⟨by simp; omega, ?_⟩
      exact List.append_subset.2 ⟨List.Subset.trans h2 (List.subset_append_left _ _),
        List.subset_append_right _ _⟩

/-- The capped enumeration of the sublists, on the pair `(U, c)`. -/
@[blueprint "uni:twc-subs-p-poly-time-pair"
  (statement := /-- The capped enumeration of the sublists is polynomial-time in $(U,c)$. -/)]
theorem subsP_polyTime_pair :
    PolyTime fun y : ℕ × List (ℕ × Bool) => subsP y.1 y.2 := by
  obtain ⟨cL, hL⟩ := codeLen_listList_le
  unfold subsP
  exact PolyTime.foldlPoly (l := fun y : ℕ × List (ℕ × Bool) => y.2)
    (s := fun _ => [[]]) (g := fun y S a => (S ++ S.map (· ++ [a])).take y.1)
    (by fun_prop) (by fun_prop) (by fun_prop) ⟨_, 3, fun y j => by
      have hQ : 1 ≤ codeLen y + 1 := by omega
      obtain ⟨h1, h2⟩ := subsP_prefix_spec y.1 (y.2.take j)
      have hU : y.1 ≤ codeLen y := (le_codeLen_nat _).trans (codeLen_fst_le _ _)
      have hc : codeLen y.2 ≤ codeLen y := codeLen_snd_le _ _
      have hl := length_le_codeLen y.2
      exact (hL _ (max y.1 1) y.2.length (codeLen y.2) h1 fun s hs =>
        ⟨(h2 s hs).1.trans (List.length_take_le' _ _), fun e he =>
          codeLen_le_of_mem (List.mem_of_mem_take ((h2 s hs).2 he))⟩).trans
        (cube_le hQ (by omega) (by omega) (by omega))⟩

@[fun_prop, blueprint "uni:twc-subs-p-poly-time"
  (statement := /-- The capped enumeration of the sublists is polynomial-time in its
    (polynomial-time) arguments. -/)]
theorem subsP_polyTime {α : Type} [HasCode α] {U : α → ℕ}
    {c : α → List (ℕ × Bool)} (hU : PolyTime U) (hc : PolyTime c) :
    PolyTime fun x => subsP (U x) (c x) :=
  PolyTime.comp (f := fun y : ℕ × List (ℕ × Bool) => subsP y.1 y.2) subsP_polyTime_pair
    (PolyTime.prodMk hU hc)

end Subs

/-! ### Minimal clauses, children, the flower test, the hearts -/

section Flower

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α : Type} [HasCode α]

omit [PolyTimeCertFOModel] [PolyTimeBoundedFold] in
@[blueprint "uni:twc-dedup-eq-tails"
  (statement := /-- Removing repetitions keeps the elements that do not occur later (a flat map over
    the suffixes). -/)]
theorem dedup_eq_tails {β : Type} [DecidableEq β] : ∀ l : List β,
    l.dedup = l.tails.flatMap fun t =>
      (t.take 1).filter fun a => !((t.drop 1).any fun b => decide (b = a))
  | [] => rfl
  | a :: l => by
    rw [List.tails_cons, List.flatMap_cons, ← dedup_eq_tails l]
    have e : ((l.any fun b => decide (b = a)) = true) ↔ a ∈ l := by
      simp [List.any_eq_true]
    by_cases h : a ∈ l
    · have h' := e.2 h
      simp [List.dedup_cons_of_mem h, h']
    · have h' : (l.any fun b => decide (b = a)) = false := by
        rw [← Bool.not_eq_true]; exact fun hh => h (e.1 hh)
      simp [List.dedup_cons_of_notMem h, h']

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-minimal-l-poly-time"
  (statement := /-- The twin of $\min$ is polynomial-time in its (polynomial-time) arguments. -/)]
theorem minimalL_polyTime {F : α → RawCNF} (hF : PolyTime F) :
    PolyTime fun x => minimalL (F x) := by
  have : PolyTime fun x => ((F x).filter fun c => (F x).all fun d =>
      !(d.all fun l => decide (l ∈ c)) || decide (d = c)).tails.flatMap fun t =>
        (t.take 1).filter fun a => !((t.drop 1).any fun b => decide (b = a)) := by
    fun_prop
  exact this.congr fun x => (dedup_eq_tails _).symm

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-branch-l-poly-time"
  (statement := /-- The twin of a child is polynomial-time in its (polynomial-time) arguments. -/)]
theorem branchL_polyTime {N : α → RawCNF} {j : α → ℕ} {h : α → List (ℕ × Bool)}
    {b : α → Bool} (hN : PolyTime N) (hj : PolyTime j) (hh : PolyTime h) (hb : PolyTime b) :
    PolyTime fun x => branchL (N x) (j x) (h x) (b x) := by
  unfold branchL
  fun_prop

omit [PolyTimeCertFOModel] [PolyTimeBoundedFold] in
@[blueprint "uni:twc-inter-ok-eq"
  (statement := /-- The intersection test written with the first clause. -/)]
theorem interOk_eq (h : List (ℕ × Bool)) (F : RawCNF) :
    interOk h F = (!F.isEmpty && (F.headD []).all fun l =>
      !(F.all fun c' => decide (l ∈ c')) || decide (l ∈ h)) := by
  cases F <;> rfl

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-inter-ok-poly-time"
  (statement := /-- The intersection test is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem interOk_polyTime {h : α → List (ℕ × Bool)} {F : α → RawCNF}
    (hh : PolyTime h) (hF : PolyTime F) : PolyTime fun x => interOk (h x) (F x) := by
  have : PolyTime fun x => (!(F x).isEmpty && ((F x).headD []).all fun l =>
      !((F x).all fun c' => decide (l ∈ c')) || decide (l ∈ h x)) := by
    fun_prop
  exact this.congr fun x => (interOk_eq _ _).symm

/-- The capped threshold test is polynomial-time (all numbers in unary, below `m + 1`). -/
@[fun_prop, blueprint "uni:twc-theta-le-poly-time"
  (statement := /-- The capped threshold test is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem thetaLe_polyTime {a i m : α → ℕ} (ha : PolyTime a) (hi : PolyTime i)
    (hm : PolyTime m) : PolyTime fun x => thetaLe (a x) (i x) (m x) := by
  have hcap : PolyTime fun x => FoldTools.capIter (m x + 1) (fun c => 4 * a x * (c * c))
      (i x - 1) 1 :=
    PolyTime.capIter' (f := fun x c => 4 * a x * (c * c)) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have : PolyTime fun x => if i x = 0 then decide (2 ≤ m x) else
      decide (min (m x + 1) (a x * FoldTools.capIter (m x + 1) (fun c => 4 * a x * (c * c))
        (i x - 1) 1) ≤ m x) := by
    fun_prop
  exact this.congr fun x => rfl

@[fun_prop, blueprint "uni:twc-is-flower-l-poly-time"
  (statement := /-- The flower test on lists is polynomial-time in its (polynomial-time) arguments.
    (through the capped threshold test). -/)]
theorem isFlowerL_polyTime {a : α → ℕ} {N : α → RawCNF} {j i : α → ℕ}
    {h : α → List (ℕ × Bool)} (ha : PolyTime a) (hN : PolyTime N) (hj : PolyTime j)
    (hi : PolyTime i) (hh : PolyTime h) :
    PolyTime fun x => isFlowerL (a x) (N x) (j x) (i x) (h x) := by
  have : PolyTime fun x => isFlowerLP (a x) (N x) (j x) (i x) (h x) := by
    unfold isFlowerLP
    fun_prop
  exact this.congr fun x => isFlowerLP_eq _ _ _ _ _

@[fun_prop, blueprint "uni:twc-cand-lp-poly-time"
  (statement := /-- The capped candidates is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem candLP_polyTime {n : α → ℕ} {N : α → RawCNF} {j i U : α → ℕ}
    (hn : PolyTime n) (hN : PolyTime N) (hj : PolyTime j) (hi : PolyTime i)
    (hU : PolyTime U) : PolyTime fun x => candLP (n x) (N x) (j x) (i x) (U x) := by
  unfold candLP
  fun_prop

@[fun_prop, blueprint "uni:twc-hearts-lp-poly-time"
  (statement := /-- The capped hearts is polynomial-time in its (polynomial-time) arguments. -/)]
theorem heartsLP_polyTime {n a : α → ℕ} {N : α → RawCNF} {j i U : α → ℕ}
    (hn : PolyTime n) (ha : PolyTime a) (hN : PolyTime N) (hj : PolyTime j) (hi : PolyTime i)
    (hU : PolyTime U) : PolyTime fun x => heartsLP (n x) (a x) (N x) (j x) (i x) (U x) := by
  unfold heartsLP
  fun_prop

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-raw-lt-poly-time"
  (statement := /-- The order of raw literals is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem rawLt_polyTime {a b : α → ℕ × Bool} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => rawLt (a x) (b x) := by
  unfold rawLt
  fun_prop

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-colex-lt-l-poly-time"
  (statement := /-- The colexicographic comparison is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem colexLtL_polyTime {h b : α → List (ℕ × Bool)} (hh : PolyTime h)
    (hb : PolyTime b) : PolyTime fun x => colexLtL (h x) (b x) := by
  unfold colexLtL
  fun_prop

/-- The scan for the colexicographic minimum, on the pair (list, start). -/
@[blueprint "uni:twc-colex-scan-poly-time-pair"
  (statement := /-- The scan for the colexicographic minimum is polynomial-time in (list, start).
    -/)]
theorem colexScan_polyTime_pair :
    PolyTime fun y : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
      y.1.foldl (fun m g => if colexLtL g m then g else m) y.2 := by
  exact PolyTime.foldlPoly (l := fun y : List (List (ℕ × Bool)) × List (ℕ × Bool) => y.1)
    (s := fun y => y.2) (g := fun _ m g => if colexLtL g m then g else m)
    (by fun_prop) (by fun_prop) (by fun_prop) ⟨1, 1, fun y j => by
      obtain ⟨y1, y2⟩ := y
      have key : ∀ (t : List (List (ℕ × Bool))) (m : List (ℕ × Bool)),
          t.foldl (fun m g => if colexLtL g m then g else m) m ∈ m :: t := by
        intro t
        induction t with
        | nil => intro m; exact List.mem_cons_self
        | cons g t ih =>
          intro m
          rw [List.foldl_cons]
          by_cases hc : colexLtL g m = true
          · simp only [hc, ↓reduceIte]
            exact List.mem_cons_of_mem _ (ih g)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            rcases List.mem_cons.1 (ih m) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.1 (key (y1.take j) y2) with h | h
      · rw [h]; have := codeLen_snd_le y1 y2; simp only [pow_one, one_mul]; omega
      · have := (codeLen_le_of_mem (List.mem_of_mem_take h)).trans (codeLen_fst_le y1 y2)
        simp only [pow_one, one_mul]; omega⟩

@[fun_prop, blueprint "uni:twc-pick-heart-lp-poly-time"
  (statement := /-- The tie-breaking rule as a list is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem pickHeartLP_polyTime {s : α → List (List (ℕ × Bool))} (hs : PolyTime s) :
    PolyTime fun x => pickHeartLP (s x) := by
  unfold pickHeartLP
  have h1 : PolyTime fun p : α × List (ℕ × Bool) =>
      ((s p.1).drop 1).foldl (fun m g => if colexLtL g m then g else m) p.2 :=
    PolyTime.comp (f := fun y : List (List (ℕ × Bool)) × List (ℕ × Bool) =>
      y.1.foldl (fun m g => if colexLtL g m then g else m) y.2) colexScan_polyTime_pair
      (PolyTime.prodMk (by fun_prop) (by fun_prop))
  exact PolyTime.map h1 (by fun_prop)

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-first-sat-poly-time"
  (statement := /-- The least $j<m$ with $p(j)$, as a list, is polynomial-time in its
    (polynomial-time) arguments. -/)]
theorem firstSat_polyTime {p : α → ℕ → Bool} {m : α → ℕ}
    (hp : PolyTime fun q : α × ℕ => p q.1 q.2) (hm : PolyTime m) :
    PolyTime fun x => firstSat (p x) (m x) := by
  unfold firstSat
  fun_prop

@[fun_prop, blueprint "uni:twc-first-flower-lp-poly-time"
  (statement := /-- The capped first flower is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem firstFlowerLP_polyTime {n k a U : α → ℕ} {N : α → RawCNF}
    (hn : PolyTime n) (hk : PolyTime k) (ha : PolyTime a) (hU : PolyTime U) (hN : PolyTime N) :
    PolyTime fun x => firstFlowerLP (n x) (k x) (a x) (U x) (N x) := by
  unfold firstFlowerLP
  fun_prop

end Flower

/-! ### The run from the root: a fold whose state is one capped node -/

section Run

@[blueprint "uni:twc-code-len-list-poly-le"
  (statement := /-- A list of at most $n\le c_nQ^{a_n}$ elements of words at most $c_LQ^{a_L}$ has a
    word of length at most $(c_n+1)(c_L+c)Q^{a_n+a_L}$. -/)]
theorem codeLen_list_polyLe [PolyTimeModel] [PolyTimeBoundedFold] :
    ∃ c : ℕ, ∀ {β : Type} [HasCode β] (l : List β) {Q n cn an cL aL : ℕ}, 1 ≤ Q →
      l.length ≤ n → n ≤ cn * Q ^ an → (∀ e ∈ l, codeLen e ≤ cL * Q ^ aL) →
        codeLen l ≤ ((cn + 1) * (cL + c)) * Q ^ (an + aL) := by
  obtain ⟨c, hc⟩ := codeLen_list_le_of_length
  refine ⟨c, fun l Q n cn an cL aL hQ hn hnQ he => (hc l n _ hn he).trans ?_⟩
  have h1 : n + 1 ≤ (cn + 1) * Q ^ max an 0 :=
    FoldTools.polyLe_add hQ hnQ (FoldTools.polyLe_one 1 Q)
  have h2 : cL * Q ^ aL + c ≤ (cL + c) * Q ^ max aL 0 :=
    FoldTools.polyLe_add hQ le_rfl (FoldTools.polyLe_one c Q)
  simp only [Nat.max_zero] at h1 h2
  exact FoldTools.polyLe_mul h1 h2

/-- A canonical literal list below `n`: its literals have words at most linear in `n`. -/
@[blueprint "uni:twc-code-len-lit-le"
  (statement := /-- A raw literal with a variable below $n$ has a word of length at most $c(n+1)$.
    -/)]
theorem codeLen_lit_le [PolyTimeModel] [PolyTimeBoundedFold] :
    ∃ c : ℕ, ∀ (l : ℕ × Bool) (n : ℕ), l.1 < n → codeLen l ≤ c * (n + 1) := by
  obtain ⟨cP, hP⟩ := codeLen_prod_le
  obtain ⟨cN, hN⟩ := codeLen_nat_le_of_le
  obtain ⟨cB, hB⟩ := codeLen_bool_le
  refine ⟨cN + cB + cP, fun l n hl => ?_⟩
  have := hP l.1 l.2
  have h1 := hN l.1 n hl.le
  have h2 := hB l.2
  have e : codeLen l = codeLen (l.1, l.2) := rfl
  nlinarith

@[blueprint "uni:twc-colex-scan-mem"
  (statement := /-- The scan for the colexicographic minimum returns the start or a member of the
    list. -/)]
theorem colexScan_mem (t : List (List (ℕ × Bool))) (m : List (ℕ × Bool)) :
    t.foldl (fun m g => if colexLtL g m then g else m) m ∈ m :: t := by
  induction t generalizing m with
  | nil => exact List.mem_cons_self
  | cons g t ih =>
    rw [List.foldl_cons]
    by_cases hc : colexLtL g m = true
    · simp only [hc, ↓reduceIte]
      exact List.mem_cons_of_mem _ (ih g)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.1 (ih m) with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

@[blueprint "uni:twc-mem-of-mem-pick-heart-lp"
  (statement := /-- The result of the tie-breaking rule is a member of the list. -/)]
theorem mem_of_mem_pickHeartLP {s : List (List (ℕ × Bool))} {h : List (ℕ × Bool)}
    (hh : h ∈ pickHeartLP s) : h ∈ s := by
  cases s with
  | nil => simp [pickHeartLP] at hh
  | cons g t =>
    simp only [pickHeartLP, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.map_cons, List.map_nil, List.mem_singleton] at hh
    exact hh ▸ colexScan_mem t g

@[blueprint "uni:twc-length-pick-heart-lp-le"
  (statement := /-- The tie-breaking rule as a list has at most one entry. -/)]
theorem length_pickHeartLP_le (s : List (List (ℕ × Bool))) : (pickHeartLP s).length ≤ 1 := by
  simp only [pickHeartLP, List.length_map]
  exact List.length_take_le _ _

@[blueprint "uni:twc-length-first-sat-le"
  (statement := /-- The search as a list has at most one entry. -/)]
theorem length_firstSat_le (p : ℕ → Bool) (m : ℕ) : (firstSat p m).length ≤ 1 :=
  List.length_take_le _ _

@[blueprint "uni:twc-length-flat-map-le-one"
  (statement := /-- A flat map over a list of at most one entry of lists of at most one entry has at
    most one entry. -/)]
theorem length_flatMap_le_one {β γ : Type*} {l : List β} {f : β → List γ}
    (hl : l.length ≤ 1) (hf : ∀ b ∈ l, (f b).length ≤ 1) : (l.flatMap f).length ≤ 1 := by
  match l, hl with
  | [], _ => simp
  | [b], _ => simpa using hf b (by simp)

@[blueprint "uni:twc-first-flower-lp-spec"
  (statement := /-- The capped first flower has at most one entry, and its heart is canonical. -/)]
theorem firstFlowerLP_spec {n k α U : ℕ} {N : RawCNF} :
    (firstFlowerLP n k α U N).length ≤ 1 ∧
      ∀ t ∈ firstFlowerLP n k α U N, IsCanon n t.2.2 := by
  unfold firstFlowerLP
  refine ⟨length_flatMap_le_one (length_firstSat_le _ _) fun j _ =>
    length_flatMap_le_one (length_firstSat_le _ _) fun i _ => ?_, fun t ht => ?_⟩
  · rw [List.length_map]; exact length_pickHeartLP_le _
  · simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨j, -, i, -, h, hh, rfl⟩ := ht
    exact isCanon_of_mem_heartsLP (mem_of_mem_pickHeartLP hh)

@[blueprint "uni:twc-is-canon-of-mem-branch-l"
  (statement := /-- The clauses of a child of a node of canonical clauses on a canonical heart are
    canonical. -/)]
theorem isCanon_of_mem_branchL {n : ℕ} {N : RawCNF} {j : ℕ} {h : List (ℕ × Bool)} {b : Bool}
    (hN : ∀ c ∈ N, IsCanon n c) (hh : IsCanon n h) {c : List (ℕ × Bool)}
    (hc : c ∈ branchL N j h b) : IsCanon n c := by
  rcases List.mem_append.1 (branchL_subset N j h b hc) with hc | hc
  · exact hN c hc
  · cases b with
    | false =>
      simp only [addedL, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc
      exact hc ▸ hh
    | true =>
      simp only [addedL, ↓reduceIte, List.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact (hN c' (mem_famL.1 hc').1).filter _

/-- The invariant of the state of the run: at most one node, of at most `cap` canonical
clauses. -/
@[blueprint "uni:twc-run-from-prefix-spec"
  (statement := /-- Every state of the capped run from a node of at most $\mathit{cap}$ canonical
    clauses is at most one such node. -/)]
theorem runFrom_prefix_spec {n k α U cap : ℕ} :
    ∀ (w : List Bool) (acc : RawCNF),
      acc.length ≤ cap → (∀ c ∈ acc, IsCanon n c) →
      (w.foldl (fun acc b => acc.flatMap fun N => childLP n k α U cap N b) [acc]).length ≤ 1 ∧
      ∀ N ∈ w.foldl (fun acc b => acc.flatMap fun N => childLP n k α U cap N b) [acc],
        N.length ≤ cap ∧ ∀ c ∈ N, IsCanon n c := by
  intro w
  induction w with
  | nil =>
    intro acc h1 h2
    exact ⟨by simp, fun N hN => by
      rw [List.foldl_nil, List.mem_singleton] at hN
      exact hN ▸ ⟨h1, h2⟩⟩
  | cons b w ih =>
    intro acc h1 h2
    rw [List.foldl_cons, List.flatMap_singleton,
      foldl_flatMap_eq (fun b N => childLP n k α U cap N b)]
    have hch : ∀ N' ∈ childLP n k α U cap acc b, N'.length ≤ cap ∧ ∀ c ∈ N', IsCanon n c := by
      intro N' hN'
      simp only [childLP, List.mem_map] at hN'
      obtain ⟨t, ht, rfl⟩ := hN'
      exact ⟨List.length_take_le _ _, fun c hc => isCanon_of_mem_branchL h2
        (firstFlowerLP_spec.2 t ht) (List.mem_of_mem_take hc)⟩
    have hlen : (childLP n k α U cap acc b).length ≤ 1 := by
      rw [childLP, List.length_map]; exact firstFlowerLP_spec.1
    refine ⟨length_flatMap_le_one hlen fun N' hN' => (ih N' (hch N' hN').1 (hch N' hN').2).1,
      fun N hN => ?_⟩
    obtain ⟨N', hN', hN⟩ := List.mem_flatMap.1 hN
    exact (ih N' (hch N' hN').1 (hch N' hN').2).2 N hN

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:twc-child-lp-poly-time"
  (statement := /-- The capped child is polynomial-time in its (polynomial-time) arguments. -/)]
theorem childLP_polyTime {n k a U cap : α → ℕ} {N : α → RawCNF} {b : α → Bool}
    (hn : PolyTime n) (hk : PolyTime k) (ha : PolyTime a) (hU : PolyTime U)
    (hcap : PolyTime cap) (hN : PolyTime N) (hb : PolyTime b) :
    PolyTime fun x => childLP (n x) (k x) (a x) (U x) (cap x) (N x) (b x) := by
  unfold childLP
  fun_prop

/-- The input of the run: `(n, k, α, U, cap, G, w)`. -/
@[blueprint "uni:twc-run-in"
  (statement := /-- The input $(n,k,\alpha,U,\mathit{cap},G,w)$ of the capped run. -/)]
abbrev RunIn : Type := ℕ × ℕ × ℕ × ℕ × ℕ × RawCNF × List Bool

/-- **The run from the root, with the caps**, as one function of `(n, k, α, U, cap, G, w)`. -/
@[blueprint "uni:twc-run-lp-poly-time-tuple"
  (statement := /-- The capped run from the root is polynomial-time in
    $(n,k,\alpha,U,\mathit{cap},G,w)$. -/)]
theorem runLP_polyTime_tuple :
    PolyTime fun y : RunIn => runLP y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
      (rootL y.1 y.2.2.2.2.2.1) y.2.2.2.2.2.2 := by
  obtain ⟨cl, hcl⟩ := codeLen_list_polyLe
  obtain ⟨cL, hL⟩ := codeLen_lit_le
  have hroot : PolyTime fun y : RunIn => (rootL y.1 y.2.2.2.2.2.1).take y.2.2.2.2.1 := by
    unfold rootL
    fun_prop
  have hF := PolyTime.foldlPoly (l := fun y : RunIn => y.2.2.2.2.2.2)
    (s := fun y => [(rootL y.1 y.2.2.2.2.2.1).take y.2.2.2.2.1])
    (g := fun y acc b => acc.flatMap fun N =>
      childLP y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 N b)
    (by fun_prop) (by fun_prop) (by fun_prop) ⟨_, _, fun y j => by
      have hQ : 1 ≤ codeLen y + 1 := by omega
      have hn : y.1 ≤ codeLen y := (le_codeLen_nat _).trans (codeLen_fst_le _ _)
      have hcap : y.2.2.2.2.1 ≤ codeLen y := (le_codeLen_nat _).trans
        ((codeLen_fst_le _ _).trans ((codeLen_snd_le _ _).trans ((codeLen_snd_le _ _).trans
          ((codeLen_snd_le _ _).trans (codeLen_snd_le _ _)))))
      have hinv := runFrom_prefix_spec (n := y.1) (k := y.2.1) (α := y.2.2.1)
        (U := y.2.2.2.1) (cap := y.2.2.2.2.1) (y.2.2.2.2.2.2.take j)
        ((rootL y.1 y.2.2.2.2.2.1).take y.2.2.2.2.1) (List.length_take_le _ _)
        (fun c hc => (nodeInv_rootL y.2.2.2.2.2.1).2.1 c (List.mem_of_mem_take hc))
      have hn1 : y.1 + 1 ≤ (codeLen y + 1) ^ 1 := by simp; omega
      have hn2 : 2 * y.1 ≤ 2 * (codeLen y + 1) ^ 1 := by simp; omega
      have hc1 : y.2.2.2.2.1 ≤ 1 * (codeLen y + 1) ^ 1 := by simp; omega
      exact hcl _ hQ hinv.1 (FoldTools.polyLe_one 1 _) fun N hN =>
        hcl _ hQ (hinv.2 N hN).1 hc1 fun c hc =>
          hcl _ hQ ((hinv.2 N hN).2 c hc).length_le hn2 fun l hl =>
            (hL l y.1 (((hinv.2 N hN).2 c hc).lt hl)).trans (Nat.mul_le_mul_left _ hn1)⟩
  exact hF.congr fun y => rfl

@[fun_prop, blueprint "uni:twc-run-lp-root-poly-time"
  (statement := /-- The capped run from the root is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem runLP_root_polyTime {n k a U cap : α → ℕ} {G : α → RawCNF}
    {w : α → List Bool} (hn : PolyTime n) (hk : PolyTime k) (ha : PolyTime a)
    (hU : PolyTime U) (hcap : PolyTime cap) (hG : PolyTime G) (hw : PolyTime w) :
    PolyTime fun x => runLP (n x) (k x) (a x) (U x) (cap x) (rootL (n x) (G x)) (w x) :=
  PolyTime.comp (f := fun y : RunIn => runLP y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
      (rootL y.1 y.2.2.2.2.2.1) y.2.2.2.2.2.2)
    (g := fun x => (n x, k x, a x, U x, cap x, G x, w x)) runLP_polyTime_tuple (by fun_prop)

end Run

/-! ### The walk: an iteration whose state is a word not longer than the number of steps -/

section Walk

@[blueprint "uni:twc-length-trav-next-p-le"
  (statement := /-- One step of the walk adds at most one letter to the word. -/)]
theorem length_travNextP_le (n k α U cap : ℕ) (N₀ : RawCNF) (st : List Bool × Bool) :
    (travNextP n k α U cap N₀ st).1.length ≤ st.1.length + 1 := by
  unfold travNextP
  split_ifs <;> simp [Nat.le_succ_of_le]

@[blueprint "uni:twc-length-iterate-trav-next-p-le"
  (statement := /-- After $i$ steps of the walk the word has at most $i$ letters. -/)]
theorem length_iterate_travNextP_le (n k α U cap : ℕ) (N₀ : RawCNF) :
    ∀ i, ((travNextP n k α U cap N₀)^[i] ([], false)).1.length ≤ i
  | 0 => by simp
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact (length_travNextP_le _ _ _ _ _ _ _).trans
      (Nat.add_le_add_right (length_iterate_travNextP_le n k α U cap N₀ i) 1)

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:twc-trav-next-p-root-poly-time"
  (statement := /-- One step of the capped walk is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem travNextP_root_polyTime {n k a U cap : α → ℕ} {G : α → RawCNF}
    {st : α → List Bool × Bool} (hn : PolyTime n) (hk : PolyTime k) (ha : PolyTime a)
    (hU : PolyTime U) (hcap : PolyTime cap) (hG : PolyTime G) (hst : PolyTime st) :
    PolyTime fun x => travNextP (n x) (k x) (a x) (U x) (cap x) (rootL (n x) (G x)) (st x) := by
  unfold travNextP
  fun_prop

@[fun_prop, blueprint "uni:twc-trav-ev-p-root-poly-time"
  (statement := /-- The event of the capped walk is polynomial-time in its (polynomial-time)
    arguments. -/)]
theorem travEvP_root_polyTime {n k a U cap : α → ℕ} {G : α → RawCNF}
    {st : α → List Bool × Bool} (hn : PolyTime n) (hk : PolyTime k) (ha : PolyTime a)
    (hU : PolyTime U) (hcap : PolyTime cap) (hG : PolyTime G) (hst : PolyTime st) :
    PolyTime fun x => travEvP (n x) (k x) (a x) (U x) (cap x) (rootL (n x) (G x)) (st x) := by
  unfold travEvP
  fun_prop

/-- **The walk with the caps**, the number of steps a component of the input. -/
@[blueprint "uni:twc-walk-lp-root-poly-time"
  (statement := /-- The capped walk during $L$ steps is polynomial-time if $L$ is at most the length
    of the word of the input. -/)]
theorem walkLP_root_polyTime {n k a U cap L : α → ℕ} {G : α → RawCNF} (hn : PolyTime n)
    (hk : PolyTime k) (ha : PolyTime a) (hU : PolyTime U) (hcap : PolyTime cap)
    (hG : PolyTime G) (hL : PolyTime L) (hLx : ∀ x, L x ≤ codeLen x) :
    PolyTime fun x => walkLP (n x) (k x) (a x) (U x) (cap x) (rootL (n x) (G x)) (L x) := by
  obtain ⟨cP, hP⟩ := codeLen_prod_le
  obtain ⟨cB, hB⟩ := codeLen_boolList_le
  obtain ⟨cb, hb⟩ := codeLen_bool_le
  have hit := PolyTime.iterList'
    (f := fun x => travNextP (n x) (k x) (a x) (U x) (cap x) (rootL (n x) (G x)))
    (s := fun _ => (([] : List Bool), false)) (n := L) (by fun_prop) (by fun_prop) hL
    ⟨cB + cb + cP, 1, fun x i hi => by
      have h1 := length_iterate_travNextP_le (n x) (k x) (a x) (U x) (cap x)
        (rootL (n x) (G x)) i
      set st := (travNextP (n x) (k x) (a x) (U x) (cap x) (rootL (n x) (G x)))^[i] ([], false)
      have e : codeLen st = codeLen (st.1, st.2) := rfl
      have h2 := hP st.1 st.2
      have h3 := hB st.1
      have h4 := hb st.2
      have h5 : st.1.length + 1 ≤ codeLen x + 1 := by have := hLx x; omega
      have h6 : cB * (st.1.length + 1) ≤ cB * (codeLen x + 1) := Nat.mul_le_mul_left _ h5
      simp only [pow_one]
      nlinarith⟩
    ⟨1, 1, fun x => by simp only [pow_one, one_mul]; have := hLx x; omega⟩
  have : PolyTime fun x => (FoldTools.iterList
      (travNextP (n x) (k x) (a x) (U x) (cap x) (rootL (n x) (G x))) ([], false) (L x)).flatMap
        (travEvP (n x) (k x) (a x) (U x) (cap x) (rootL (n x) (G x))) := by
    fun_prop
  exact this.congr fun x => rfl

end Walk

end RawTree

/-! ### The width construction -/

open RawTree Sparsification

section WidthCert

variable [PolyTimeCertFOModel] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:twc-pre-lp-poly-time"
  (statement := /-- The capped first chunk is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem preLP_polyTime {n k a U : α → ℕ} {N : α → RawCNF} (hn : PolyTime n)
    (hk : PolyTime k) (ha : PolyTime a) (hU : PolyTime U) (hN : PolyTime N) :
    PolyTime fun x => preLP (n x) (k x) (a x) (U x) (N x) := by
  unfold preLP petalPairsL
  fun_prop

@[fun_prop, blueprint "uni:twc-mid-lp-poly-time"
  (statement := /-- The capped second chunk is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem midLP_polyTime {n k a U : α → ℕ} {N : α → RawCNF} (hn : PolyTime n)
    (hk : PolyTime k) (ha : PolyTime a) (hU : PolyTime U) (hN : PolyTime N) :
    PolyTime fun x => midLP (n x) (k x) (a x) (U x) (N x) := by
  unfold midLP petalPairsL
  fun_prop

@[fun_prop, blueprint "uni:twc-post-lp-poly-time"
  (statement := /-- The capped third chunk is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem postLP_polyTime {n k a U : α → ℕ} {N : α → RawCNF} (hn : PolyTime n)
    (hk : PolyTime k) (ha : PolyTime a) (hU : PolyTime U) (hN : PolyTime N) :
    PolyTime fun x => postLP (n x) (k x) (a x) (U x) (N x) := by
  unfold postLP
  fun_prop

omit [PolyTimeBoundedFold] in
/-- The leaf generator, from a certificate of the generator of the bounded-occurrence case. -/
@[blueprint "uni:twc-leaf-gen-poly-time"
  (statement := /-- If $\mathrm{boGen}$ is polynomial-time, so is the leaf generator. -/)]
theorem leafGen_polyTime {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) {u : α → List Unit} {N : α → RawCNF} (hu : PolyTime u)
    (hN : PolyTime N) : PolyTime fun x => leafGen boGen (u x) (N x) := by
  unfold leafGen PTK.derivesFormulasL
  fun_prop

omit [PolyTimeCertFOModel] [PolyTimeBoundedFold] in
@[blueprint "uni:twc-root-wit-eq"
  (statement := /-- The search for a clause contained in $c$ is the first entry of a filter. -/)]
theorem rootWit_eq (G : RawCNF) (c : List (ℕ × Bool)) :
    rootWit G c = (G.filter fun c₀ => c₀.all fun l => decide (l ∈ c)).headD c := by
  unfold rootWit
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [List.find?_cons, List.filter_cons]
    by_cases h : (g.all fun l => decide (l ∈ c)) = true
    · simp only [h, ↓reduceIte, Option.getD_some, List.headD_cons]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-root-wit-poly-time"
  (statement := /-- The search for a clause contained in $c$ is polynomial-time in its
    (polynomial-time) arguments. -/)]
theorem rootWit_polyTime {G : α → RawCNF} {c : α → List (ℕ × Bool)}
    (hG : PolyTime G) (hc : PolyTime c) : PolyTime fun x => rootWit (G x) (c x) := by
  have : PolyTime fun x => ((G x).filter fun c₀ => c₀.all fun l => decide (l ∈ c x)).headD
      (c x) := by
    fun_prop
  exact this.congr fun x => (rootWit_eq _ _).symm

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-refutation-of-clauses-l-poly-time"
  (statement := /-- The generator of the root step on lists is polynomial-time in its
    (polynomial-time) arguments. -/)]
theorem refutationOfClausesL_polyTime {Cs : α → RawCNF}
    {W : α → List (ℕ × Bool) → List (ℕ × Bool)} {π : α → PTK.Derivation ℕ}
    (hCs : PolyTime Cs) (hW : PolyTime fun p : α × List (ℕ × Bool) => W p.1 p.2)
    (hπ : PolyTime π) : PolyTime fun x => PTK.refutationOfClausesL (Cs x) (W x) (π x) := by
  unfold PTK.refutationOfClausesL PTK.clauseStepL
  fun_prop

omit [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:twc-width-k-poly-time"
  (statement := /-- The width bound $k_0$ is polynomial-time in its (polynomial-time) arguments.
    -/)]
theorem widthK_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime fun x => widthK (G x) := by
  have : PolyTime fun x => max (CertFO.listMax ((G x).map List.length)) 2 := by fun_prop
  exact this.congr fun x => rfl

@[fun_prop, blueprint "uni:twc-width-alpha-poly-time"
  (statement := /-- The threshold $\alpha^{\mathbb N}(p_k,\ell^{\mathbb N}_n)$ is polynomial-time in
    its (polynomial-time) arguments. -/)]
theorem widthAlpha_polyTime {n k : α → ℕ} (hn : PolyTime n) (hk : PolyTime k) :
    PolyTime fun x => widthAlpha (n x) (k x) := by
  have : PolyTime fun x => alphaN (2 ^ (k x - 2)) (ellN (n x)) :=
    alphaN_two_pow_polyTime (by fun_prop) (PolyTime.comp ellN_polyTime hn)
  exact this.congr fun x => rfl

/-- The input `(n, G, u)` of the tree part. -/
@[blueprint "uni:twc-tree-in"
  (statement := /-- The input $(n,G,u)$ of the tree part. -/)]
abbrev TreeIn : Type := ℕ × RawCNF × List Unit

/-- **The tree part with the caps** is polynomial-time on `(n, G, u)` if the generator is. -/
@[blueprint "uni:twc-width-tree-fp-poly-time"
  (statement := /-- If $\mathrm{boGen}$ is polynomial-time, so is the capped tree part on $(n,G,u)$.
    -/)]
theorem widthTreeFP_polyTime {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) :
    PolyTime fun x : TreeIn => widthTreeFP boGen x.1 x.2.1 x.2.2 := by
  have hW := walkLP_root_polyTime (α := TreeIn) (n := fun x => x.1)
    (k := fun x => widthK x.2.1) (a := fun x => widthAlpha x.1 (widthK x.2.1))
    (U := fun x => x.2.2.length) (cap := fun x => x.2.1.length * x.2.2.length)
    (L := fun x => x.2.2.length) (G := fun x => x.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) fun x => (length_le_codeLen _).trans
      ((codeLen_snd_le _ _).trans (codeLen_snd_le _ _))
  have hleaf : PolyTime fun q : TreeIn × (ℕ × RawCNF) => leafGen boGen q.1.2.2 q.2.2 :=
    leafGen_polyTime hb (by fun_prop) (by fun_prop)
  have hch : PolyTime fun q : TreeIn × (ℕ × RawCNF) =>
      chunk (leafGen boGen q.1.2.2) (preLP q.1.1 (widthK q.1.2.1)
        (widthAlpha q.1.1 (widthK q.1.2.1)) q.1.2.2.length)
        (midLP q.1.1 (widthK q.1.2.1) (widthAlpha q.1.1 (widthK q.1.2.1)) q.1.2.2.length)
        (postLP q.1.1 (widthK q.1.2.1) (widthAlpha q.1.1 (widthK q.1.2.1)) q.1.2.2.length)
        q.2 := by
    unfold chunk
    fun_prop
  exact (PolyTime.flatMap hch hW).congr fun x => rfl

omit [PolyTimeCertFOModel] [PolyTimeBoundedFold] in
@[blueprint "uni:twc-gate-eq"
  (statement := /-- $2^k\le L$ iff $\min(L+1,2^k)\le L$. -/)]
theorem gate_eq (k L : ℕ) : decide (2 ^ k ≤ L) = decide (min (L + 1) (2 ^ k) ≤ L) := by
  apply decide_eq_decide.2
  constructor
  · intro h; exact (min_le_right _ _).trans h
  · intro h
    rcases le_total (L + 1) (2 ^ k) with h' | h'
    · rw [min_eq_left h'] at h; omega
    · rwa [min_eq_right h'] at h

/-- **The certificate of the capped width construction.** -/
@[blueprint "uni:twc-width-gen-p-poly-time"
  (statement := /-- If $\mathrm{boGen}$ is polynomial-time, so is the capped width construction.
    -/)]
theorem widthGenP_polyTime {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) : PolyTime (widthGenP boGen) := by
  have hT := widthTreeFP_polyTime hb
  have hc := clampNat_polyTime (n := fun p : (ℕ × RawCNF) × List Unit => p.1.1) (by fun_prop)
  have hgate : PolyTime fun p : (ℕ × RawCNF) × List Unit =>
      decide (2 ^ widthK p.1.2 ≤ p.2.length) := by
    have : PolyTime fun p : (ℕ × RawCNF) × List Unit =>
        decide (min (p.2.length + 1) (2 ^ widthK p.1.2) ≤ p.2.length) := by
      have := PolyTime.minPow (N := fun p : (ℕ × RawCNF) × List Unit => p.2.length + 1)
        (a := fun _ => 2) (e := fun p => widthK p.1.2) (by fun_prop) (by fun_prop)
        (by fun_prop)
      fun_prop
    exact this.congr fun p => (gate_eq _ _).symm
  have hg : PolyTime fun p : (ℕ × RawCNF) × List Unit => ((p.1.1, p.1.2, p.2) : TreeIn) := by
    fun_prop
  have hT' := PolyTime.comp (f := fun x : TreeIn => widthTreeFP boGen x.1 x.2.1 x.2.2)
    (g := fun p : (ℕ × RawCNF) × List Unit => ((p.1.1, p.1.2, p.2) : TreeIn)) hT hg
  simp only at hT'
  have hR : PolyTime fun p : (ℕ × RawCNF) × List Unit =>
      PTK.refutationOfClausesL (rootL p.1.1 p.1.2) (rootWit p.1.2)
        (widthTreeFP boGen p.1.1 p.1.2 p.2) := by
    have hroot : PolyTime fun p : (ℕ × RawCNF) × List Unit => rootL p.1.1 p.1.2 := by
      unfold rootL
      fun_prop
    exact refutationOfClausesL_polyTime hroot (by fun_prop) hT'
  have hC : PolyTime fun p : (ℕ × RawCNF) × List Unit =>
      PTK.rename.gen (PTK.clampNat p.1.1)
        (PTK.refutationOfClausesL (rootL p.1.1 p.1.2) (rootWit p.1.2)
          (widthTreeFP boGen p.1.1 p.1.2 p.2)) :=
    PTK.rename.gen_polyTime hc hR
  have hI := PolyTime.ite hgate hC (PolyTime.const ([] : PTK.Derivation ℕ))
  simp only [PTK.rename.gen_eq_ren] at hI
  unfold widthGenP
  exact hI

/-- **The certificate of the width construction** (deliverable 3): polynomial-time on every
parsed input and every pad, from a certificate of the generator of the bounded-occurrence case;
no hypothesis on the data. -/
@[blueprint "uni:twc-width-gen-poly-time"
  (statement := /-- In a model with first-order certificates and bounded folds: if
    $\mathrm{boGen}$ is polynomial-time, so is the width construction for $\mathrm{boGen}$, as
    a function of the parsed input and the pad. -/)]
theorem widthGen_polyTime {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) : PolyTime (widthGen boGen) :=
  (widthGenP_polyTime hb).congr fun p => (widthGen_eq_widthGenP boGen p).symm

end WidthCert

/-! ### On the machine -/

/-- The width construction is polynomial-time in the bridge model if the generator is. -/
@[blueprint "uni:twc-width-gen-poly-time-bridge"
  (statement := /-- In the bridge model: if $\mathrm{boGen}$ is polynomial-time, so is the
    width construction for $\mathrm{boGen}$. -/)]
theorem widthGen_polyTime_bridge {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) : PolyTime (widthGen boGen) := by
  let := Bridge.certFOModel
  have := Bridge.boundedFold
  exact widthGen_polyTime hb

/-- **The top-level generator is polynomial-time in the bridge model** if the generator of the
bounded-occurrence case is (deliverable 4). -/
@[blueprint "uni:twc-top-gen-poly-time-bridge"
  (statement := /-- In the bridge model: if $\mathrm{boGen}$ is polynomial-time, so is the
    top-level generator (the first accepted of the trivial candidate, the size construction and
    the width construction). -/)]
theorem topGen_polyTime_bridge {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hb : PolyTime boGen) : PolyTime (topGen boGen) := by
  let := Bridge.certFOModel
  have := Bridge.boundedFold
  have := Bridge.depthPrims
  have hs := sizeGen_polyTime hb
  have hw := widthGen_polyTime hb
  have ht : PolyTime fun p : (ℕ × RawCNF) × List Unit => trivialGen p := trivialGen_polyTime
  have hn : PolyTime fun p : (ℕ × RawCNF) × List Unit => p.1.1 := by fun_prop
  have hG : PolyTime fun p : (ℕ × RawCNF) × List Unit => p.1.2 := by fun_prop
  have h1 := Verifier.accept_polyTime (PolyTime.const 4546) hn hG ht
  have h2 := Verifier.accept_polyTime (PolyTime.const 4546) hn hG hs
  have h3 := Verifier.accept_polyTime (PolyTime.const 4546) hn hG hw
  have h := PolyTime.cond h1 ht (PolyTime.cond h2 hs (PolyTime.cond h3 hw
    (PolyTime.const ([] : PTK.Derivation ℕ))))
  refine h.congr fun p => ?_
  simp only [topGen, firstAccepted, List.foldr_cons, List.foldr_nil, Bool.cond_eq_ite]

/-- **The uniformity theorem relative to a generator for the bounded-occurrence case.** A
polynomial-time generator (bridge model) that meets `BOGenSpec 4544` gives the frozen
uniformity theorem; no class is assumed. A statement relative to its two hypotheses: both are
proved for the generator `boGenT` in `Top/Final.lean` (`Final.boGenT_polyTime`,
`Final.boGenT_spec`), which gives `uniformMainTheorem` without hypothesis. -/
@[blueprint "uni:twc-uniform-of-bo-gen"
  (statement := /-- If $\mathrm{boGen}$ is polynomial-time (bridge model) and satisfies
    $\mathrm{BOGenSpec}(4544,\mathrm{boGen})$, the uniformity theorem holds. (Both hypotheses
    are proved for the generator of the final module.) -/)]
theorem uniformMainTheorem_of_boGen {boGen : (ℕ × RawCNF) × List Unit → PTK.Derivation ℕ}
    (hG : PolyTime boGen) (hspec : BOGenSpec 4544 boGen) : UniformMainTheorem :=
  uniformMainTheorem_of_topGen (topGen_polyTime_bridge hG) hspec

end Uniform

end TC0SubExp
