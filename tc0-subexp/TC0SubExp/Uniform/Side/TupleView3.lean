import TC0SubExp.Uniform.Side.TupleView2

/-!
# The tables of the tuple representations as first-order views

The tuple level of `TupleView.lean`: the views of the terms of `Network.tupleRep`, through the
computable representation `tupleRepC` of `TupleTab.lean` (`tupleRepC_eq`), whose tables are the
defining sums over the summed assignments of the products over the leaves of the block factors
of the leaves.

* **The squaring tree on numbers.** The descent blocks are lists of endpoint bits (numbered by
  `bitNum`, `BsIs`). `tvOrigF`: the original bits of the summed variables, in the order of
  `treeVarList` (`tvOrigF_eq`). `readAllF`: for every leaf (in the order of `leafList`) and every
  endpoint bit, the code of the summed variable that the leaf reads (`0` for the retained value,
  `i + 1` for the summed variable number `i`), and the number of summed variables
  (`readAllF_eq`). Both are folds over the blocks capped by the pad.
* **The tables.** `copyF`: the assignment seen by a leaf; `tupleValF`: the block-local sum at a
  full assignment, over the capped product of the values of the summed variables
  (`tupleValF_eq`: it is `tupleBlock`); `tupleViewF`: the view of a term;
  `termIsAt_tupleRep`: it is the view of the term `ρ` of `N.tupleRep A adaptedPerm s Bs lam`.
-/

namespace TC0SubExp.Uniform.Side

open Kernel PermList Finset

/-! ## The squaring tree on numbers -/

section TreeNum

@[blueprint "uni:ct2-block-part"
  (statement := /-- The bits of a descent block (a list of numbers) below $m$, in increasing
    order. -/)]
def blockPart (m : ℕ) (l : List ℕ) : List ℕ := (List.range m).filter fun x => decide (x ∈ l)

@[blueprint "uni:ct2-tv-orig-step"
  (statement := /-- One step of the original bits of the summed variables: the bits of the block,
    then twice the list of the subtree, the first $P$ of them. -/)]
def tvOrigStep (P m : ℕ) (l : List ℕ) (tv : List ℕ) : List ℕ :=
  (blockPart m l ++ (tv ++ tv)).take P

@[blueprint "uni:ct2-tv-orig-f"
  (statement := /-- \textbf{The original bits of the summed variables} of the squaring tree over
    the blocks, on numbers, capped by $P$. -/)]
def tvOrigF (P m : ℕ) (BsF : List (List ℕ)) : List ℕ := BsF.foldr (tvOrigStep P m) []

@[blueprint "uni:ct2-join-row"
  (statement := /-- The read codes of a leaf of one subtree under a root block $l$: a summed
    variable of the subtree is shifted by the bits of $l$ and the offset of the subtree; an
    unread bit of $l$ reads the root variable of $l$ (its index among the bits of $l$, plus one);
    other bits are retained ($0$). Values capped by $P$. -/)]
def joinRow (P m : ℕ) (l : List ℕ) (off : ℕ) (row : List ℕ) : List ℕ :=
  (List.range m).map fun x =>
    if row.getD x 0 = 0 then (if x ∈ l then (blockPart m l).idxOf x + 1 else 0)
    else min P ((blockPart m l).length + off + row.getD x 0)

@[blueprint "uni:ct2-read-step"
  (statement := /-- One step of the read codes: the rows of the left leaves (offset $0$), then of
    the right leaves (offset the number of summed variables of the subtree), the first $P$ rows,
    and the new number of summed variables (capped by $P$). -/)]
def readStep (P m : ℕ) (l : List ℕ) (st : List (List ℕ) × ℕ) : List (List ℕ) × ℕ :=
  ((st.1.map (joinRow P m l 0) ++ st.1.map (joinRow P m l st.2)).take P,
    min P ((blockPart m l).length + 2 * st.2))

@[blueprint "uni:ct2-read-all-f"
  (statement := /-- \textbf{The read codes of the leaves} on numbers: for every leaf in the order
    of the leaves and every bit $x<m$, the code of the variable it reads ($0$: retained,
    $i+1$: the summed variable number $i$), and the number of summed variables. -/)]
def readAllF (P m : ℕ) (BsF : List (List ℕ)) : List (List ℕ) × ℕ :=
  BsF.foldr (readStep P m) ([List.replicate m 0], 0)

@[blueprint "uni:ct2-tv-orig-inv"
  (statement := /-- The invariant of the fold of the original bits: at most $P$ numbers, all below
    $m$. -/)]
theorem tvOrig_inv (P m : ℕ) : ∀ (ls : List (List ℕ)) (acc : List ℕ), acc.length ≤ P →
    (∀ e ∈ acc, e < m) →
    (ls.foldl (fun acc l => tvOrigStep P m l acc) acc).length ≤ P ∧
      ∀ e ∈ ls.foldl (fun acc l => tvOrigStep P m l acc) acc, e < m
  | [], _, h1, h2 => ⟨h1, h2⟩
  | l :: ls, acc, _, h2 => by
    refine tvOrig_inv P m ls _ (List.length_take_le _ _) fun e he => ?_
    rcases List.mem_append.1 (List.mem_of_mem_take he) with he | he
    · exact List.mem_range.1 (List.mem_filter.1 he).1
    · rcases List.mem_append.1 he with he | he <;> exact h2 e he

@[blueprint "uni:ct2-join-row-bound"
  (statement := /-- A joined row has $m$ entries, each at most $P+m+1$. -/)]
theorem joinRow_bound (P m : ℕ) (l : List ℕ) (off : ℕ) (row : List ℕ) :
    (joinRow P m l off row).length = m ∧ ∀ e ∈ joinRow P m l off row, e ≤ P + m + 1 := by
  refine ⟨by simp [joinRow], fun e he => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
  have h1 : (blockPart m l).length ≤ m := (List.length_filter_le _ _).trans (by simp)
  have h2 := List.idxOf_le_length (l := blockPart m l) (a := x)
  split_ifs <;> omega

@[blueprint "uni:ct2-read-all-inv"
  (statement := /-- The invariant of the fold of the read codes: at most $P+1$ rows of $m$ entries
    at most $P+m+1$, and a count at most $P$. -/)]
theorem readAll_inv (P m : ℕ) : ∀ (ls : List (List ℕ)) (st : List (List ℕ) × ℕ),
    st.1.length ≤ P + 1 → (∀ r ∈ st.1, r.length = m ∧ ∀ e ∈ r, e ≤ P + m + 1) → st.2 ≤ P →
    (ls.foldl (fun st l => readStep P m l st) st).1.length ≤ P + 1 ∧
      (∀ r ∈ (ls.foldl (fun st l => readStep P m l st) st).1,
        r.length = m ∧ ∀ e ∈ r, e ≤ P + m + 1) ∧
      (ls.foldl (fun st l => readStep P m l st) st).2 ≤ P
  | [], _, h1, h2, h3 => ⟨h1, h2, h3⟩
  | l :: ls, st, _, _, _ => by
    refine readAll_inv P m ls _ ((List.length_take_le _ _).trans (by omega)) (fun r hr => ?_)
      (min_le_left _ _)
    rcases List.mem_append.1 (List.mem_of_mem_take hr) with hr | hr <;>
    · obtain ⟨r', -, rfl⟩ := List.mem_map.1 hr
      exact joinRow_bound P m l _ r'

variable {X : Type*} [DecidableEq X]

@[blueprint "uni:ct2-read-code"
  (statement := /-- The read code of a leaf $p$ at a variable $x$: $0$ if the leaf reads the
    retained value, and one more than the index of the summed variable it reads in the list
    $\mathrm{treeVarList}$ otherwise. -/)]
def readCode (xs : List X) (Bs : List (Finset X)) (p : Lift.Leaf Bs.length) (x : X) : ℕ :=
  ((Lift.treeRead Bs p x).map fun v => (treeVarList xs Bs).idxOf v + 1).getD 0

@[blueprint "uni:ct2-idx-of-map-inj"
  (statement := /-- The index of $f(a)$ in the image of a list under an injective map is the index
    of $a$. -/)]
theorem idxOf_map_inj {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    by_cases h : b = a
    · subst h
      simp [List.idxOf_cons_self]
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun e => h (hf e)), List.idxOf_cons_ne _ h,
        idxOf_map_inj hf a l]

@[blueprint "uni:ct2-map-leaf-list-succ"
  (statement := /-- A map over the leaves of depth $k+1$: the left leaves, then the right
    leaves. -/)]
theorem map_leafList_succ {β : Type*} (k : ℕ) (f : Lift.Leaf (k + 1) → β) :
    (leafList (k + 1)).map f =
      (leafList k).map (fun p => f (Sum.inl p)) ++ (leafList k).map (fun p => f (Sum.inr p)) := by
  change List.map (fun p : Lift.Leaf k ⊕ Lift.Leaf k => f p)
    ((leafList k).map Sum.inl ++ (leafList k).map Sum.inr) = _
  simp only [List.map_append, List.map_map]
  rfl

@[blueprint "uni:ct2-length-leaf-list"
  (statement := /-- The squaring tree of depth $k$ has $2^k$ leaves in its list. -/)]
theorem length_leafList : ∀ k : ℕ, (leafList k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    rw [← List.length_map (f := fun _ => ()), map_leafList_succ, List.length_append,
      List.length_map, length_leafList k, pow_succ]
    ring

@[blueprint "uni:ct2-map-tree-var-list-cons"
  (statement := /-- A map over the summed variables of $D_1::\mathit{Bs}$: the variables of
    $D_1$, then those of the left subtree, then those of the right subtree. -/)]
theorem map_treeVarList_cons {β : Type*} (xs : List X) (S : Finset X) (Bs : List (Finset X))
    (f : Lift.TreeVar (S :: Bs) → β) :
    (treeVarList xs (S :: Bs)).map f =
      (subtypeList (· ∈ S) xs).map (fun x => f (Sum.inl x)) ++
        ((treeVarList xs Bs).map (fun v => f (Sum.inr (Sum.inl v))) ++
          (treeVarList xs Bs).map (fun v => f (Sum.inr (Sum.inr v)))) := by
  change List.map (fun v : {v // v ∈ S} ⊕ (Lift.TreeVar Bs ⊕ Lift.TreeVar Bs) => f v)
    ((subtypeList (· ∈ S) xs).map Sum.inl ++ ((treeVarList xs Bs).map (Sum.inr ∘ Sum.inl) ++
      (treeVarList xs Bs).map (Sum.inr ∘ Sum.inr))) = _
  simp only [List.map_append, List.map_map]
  rfl

@[blueprint "uni:ct2-length-tree-var-list-cons"
  (statement := /-- The summed variables of $D_1::\mathit{Bs}$: those of $D_1$ and twice those
    of $\mathit{Bs}$. -/)]
theorem length_treeVarList_cons (xs : List X) (S : Finset X) (Bs : List (Finset X)) :
    (treeVarList xs (S :: Bs)).length =
      (subtypeList (· ∈ S) xs).length + 2 * (treeVarList xs Bs).length := by
  rw [← List.length_map (f := fun _ => ()), map_treeVarList_cons]
  simp only [List.length_append, List.length_map]
  ring

@[blueprint "uni:ct2-tv-inl"
  (statement := /-- A root variable of $D_1$ as a summed variable of $D_1::\mathit{Bs}$. -/)]
def tvInl {S : Finset X} {Bs : List (Finset X)} (x : {v // v ∈ S}) : Lift.TreeVar (S :: Bs) :=
  Sum.inl x

@[blueprint "uni:ct2-tv-left"
  (statement := /-- A variable of the left subtree as a summed variable of
    $D_1::\mathit{Bs}$. -/)]
def tvLeft {S : Finset X} {Bs : List (Finset X)} (v : Lift.TreeVar Bs) : Lift.TreeVar (S :: Bs) :=
  Sum.inr (Sum.inl v)

@[blueprint "uni:ct2-tv-right"
  (statement := /-- A variable of the right subtree as a summed variable of
    $D_1::\mathit{Bs}$. -/)]
def tvRight {S : Finset X} {Bs : List (Finset X)} (v : Lift.TreeVar Bs) :
    Lift.TreeVar (S :: Bs) :=
  Sum.inr (Sum.inr v)

@[blueprint "uni:ct2-tree-var-list-cons"
  (statement := /-- The summed variables of $D_1::\mathit{Bs}$ as a list of summed variables of
    $D_1::\mathit{Bs}$: those of $D_1$, then those of the two subtrees. -/)]
theorem treeVarList_cons (xs : List X) (S : Finset X) (Bs : List (Finset X)) :
    treeVarList xs (S :: Bs) =
      (subtypeList (· ∈ S) xs).map (tvInl (Bs := Bs)) ++
        ((treeVarList xs Bs).map (tvLeft (S := S)) ++ (treeVarList xs Bs).map (tvRight (S := S))) :=
  rfl

@[blueprint "uni:ct2-idx-of-tvl-inl"
  (statement := /-- The index of a root variable $x\in D_1$ among the summed variables of
    $D_1::\mathit{Bs}$ is its index among the variables of $D_1$. -/)]
theorem idxOf_treeVarList_inl (xs : List X) (S : Finset X) (Bs : List (Finset X))
    {x : {v // v ∈ S}} (hx : x ∈ subtypeList (· ∈ S) xs) :
    (treeVarList xs (S :: Bs)).idxOf (tvInl x) =
      (subtypeList (· ∈ S) xs).idxOf x := by
  have hm : tvInl x ∈ (subtypeList (· ∈ S) xs).map (tvInl (Bs := Bs)) :=
    List.mem_map_of_mem hx
  rw [treeVarList_cons, List.idxOf_append]
  simp only [hm, ↓reduceIte]
  exact idxOf_map_inj (f := tvInl (Bs := Bs)) (fun a b h => Sum.inl_injective h) x _

@[blueprint "uni:ct2-idx-of-tvl-inr-inl"
  (statement := /-- The index of a variable $v$ of the left subtree among the summed variables of
    $D_1::\mathit{Bs}$: the number of variables of $D_1$ plus its index in the subtree. -/)]
theorem idxOf_treeVarList_inr_inl (xs : List X) (S : Finset X) (Bs : List (Finset X))
    {v : Lift.TreeVar Bs} (hv : v ∈ treeVarList xs Bs) :
    (treeVarList xs (S :: Bs)).idxOf (tvLeft (S := S) v) =
      (subtypeList (· ∈ S) xs).length + (treeVarList xs Bs).idxOf v := by
  have hn : tvLeft (S := S) v ∉ (subtypeList (· ∈ S) xs).map (tvInl (Bs := Bs)) := by
    intro h
    obtain ⟨_, _, h⟩ := List.mem_map.1 h
    exact Sum.inl_ne_inr h
  have hm : tvLeft (S := S) v ∈ (treeVarList xs Bs).map (tvLeft (S := S)) :=
    List.mem_map_of_mem hv
  rw [treeVarList_cons, List.idxOf_append_of_notMem hn, List.length_map, List.idxOf_append]
  simp only [hm, ↓reduceIte]
  rw [idxOf_map_inj (f := tvLeft (S := S)) (fun a b h => Sum.inl_injective (Sum.inr_injective h))
    v _]

@[blueprint "uni:ct2-idx-of-tvl-inr-inr"
  (statement := /-- The index of a variable $v$ of the right subtree among the summed variables of
    $D_1::\mathit{Bs}$: the number of variables of $D_1$ and of the left subtree plus its index in
    the subtree. -/)]
theorem idxOf_treeVarList_inr_inr (xs : List X) (S : Finset X) (Bs : List (Finset X))
    (v : Lift.TreeVar Bs) :
    (treeVarList xs (S :: Bs)).idxOf (tvRight (S := S) v) =
      (subtypeList (· ∈ S) xs).length + (treeVarList xs Bs).length +
        (treeVarList xs Bs).idxOf v := by
  have hn : tvRight (S := S) v ∉ (subtypeList (· ∈ S) xs).map (tvInl (Bs := Bs)) := by
    intro h
    obtain ⟨_, _, h⟩ := List.mem_map.1 h
    exact Sum.inl_ne_inr h
  have hn' : tvRight (S := S) v ∉ (treeVarList xs Bs).map (tvLeft (S := S)) := by
    intro h
    obtain ⟨_, _, h⟩ := List.mem_map.1 h
    exact Sum.inl_ne_inr (Sum.inr_injective h)
  rw [treeVarList_cons, List.idxOf_append_of_notMem hn, List.length_map,
    List.idxOf_append_of_notMem hn', List.length_map,
    idxOf_map_inj (f := tvRight (S := S)) (fun a b h => Sum.inr_injective (Sum.inr_injective h))
      v _, add_assoc]

@[blueprint "uni:ct2-read-code-le"
  (statement := /-- A read code is at most the number of summed variables (for a list $\mathbf x$
    of all the variables). -/)]
theorem readCode_le {xs : List X} (hxs : ∀ x, x ∈ xs) (Bs : List (Finset X))
    (p : Lift.Leaf Bs.length) (x : X) : readCode xs Bs p x ≤ (treeVarList xs Bs).length := by
  rw [readCode]
  cases Lift.treeRead Bs p x with
  | none => simp
  | some v =>
    simpa using List.idxOf_lt_length_iff.2 (mem_treeVarList hxs Bs v)

@[blueprint "uni:ct2-read-code-some"
  (statement := /-- The read code of a summed variable read by the leaf. -/)]
theorem readCode_some {xs : List X} {Bs : List (Finset X)} {p : Lift.Leaf Bs.length} {x : X}
    {v : Lift.TreeVar Bs} (h : Lift.treeRead Bs p x = some v) :
    readCode xs Bs p x = (treeVarList xs Bs).idxOf v + 1 := by
  simp [readCode, h]

@[blueprint "uni:ct2-read-code-none"
  (statement := /-- The read code of a retained variable is $0$. -/)]
theorem readCode_none {xs : List X} {Bs : List (Finset X)} {p : Lift.Leaf Bs.length} {x : X}
    (h : Lift.treeRead Bs p x = none) : readCode xs Bs p x = 0 := by
  simp [readCode, h]

@[blueprint "uni:ct2-read-code-cons"
  (statement := /-- \textbf{The read codes of the leaves of $D_1::\mathit{Bs}$}: for a left
    (right) leaf, shifted by the variables of $D_1$ (and of the left subtree) if the leaf reads a
    summed variable of its subtree; the root variable of $D_1$ otherwise if $x\in D_1$; retained
    otherwise. -/)]
theorem readCode_cons {xs : List X} (hxs : ∀ x, x ∈ xs) (S : Finset X)
    (Bs : List (Finset X)) (b : Bool) (p : Lift.Leaf Bs.length) (x : X) :
    readCode xs (S :: Bs) (if b then Sum.inr p else Sum.inl p) x =
      if readCode xs Bs p x = 0 then
        (if h : x ∈ S then (subtypeList (· ∈ S) xs).idxOf ⟨x, h⟩ + 1 else 0)
      else (subtypeList (· ∈ S) xs).length + (if b then (treeVarList xs Bs).length else 0) +
        readCode xs Bs p x := by
  have e : Lift.treeRead (S :: Bs) (if b then Sum.inr p else Sum.inl p) x = Lift.joinRead S
      (Lift.treeRead Bs) (Lift.treeRead Bs) (if b then Sum.inr p else Sum.inl p) x := rfl
  cases h : Lift.treeRead Bs p x with
  | none =>
    rw [readCode_none h]
    simp only [↓reduceIte]
    by_cases hS : x ∈ S
    · have h' : Lift.treeRead (S :: Bs) (if b then Sum.inr p else Sum.inl p) x =
          some (tvInl ⟨x, hS⟩) := by
        rw [e]
        cases b <;> simp [Lift.joinRead, h, hS] <;> rfl
      rw [readCode_some h', idxOf_treeVarList_inl xs S Bs ((mem_subtypeList _ xs _).2 (hxs x))]
      simp [hS]
    · have h' : Lift.treeRead (S :: Bs) (if b then Sum.inr p else Sum.inl p) x = none := by
        rw [e]
        cases b <;> simp [Lift.joinRead, h, hS] <;> rfl
      rw [readCode_none h']
      simp [hS]
  | some v =>
    rw [readCode_some h]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    cases b
    · have h' : Lift.treeRead (S :: Bs) (Sum.inl p) x =
          some (tvLeft v) := by
        change Lift.joinRead S (Lift.treeRead Bs) (Lift.treeRead Bs) (Sum.inl p) x = _
        simp [Lift.joinRead, h]
        rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [readCode_some h', idxOf_treeVarList_inr_inl xs S Bs (mem_treeVarList hxs Bs v)]
      ring
    · have h' : Lift.treeRead (S :: Bs) (Sum.inr p) x =
          some (tvRight v) := by
        change Lift.joinRead S (Lift.treeRead Bs) (Lift.treeRead Bs) (Sum.inr p) x = _
        simp [Lift.joinRead, h]
        rfl
      simp only [↓reduceIte]
      rw [readCode_some h', idxOf_treeVarList_inr_inr xs S Bs v]
      ring

end TreeNum

/-! ## The squaring tree of the endpoint bits -/

section TreeBits

open CertFO Certified Lift

variable {nE : ℕ}

@[blueprint "uni:ct2-bs-is"
  (statement := /-- The lists of numbers $\mathbf D_1,\dots,\mathbf D_k$ represent the descent
    blocks $D_1,\dots,D_k$ of endpoint bits: $x\in D_j$ iff the number of $x$ lies in
    $\mathbf D_j$. -/)]
def BsIs (Bs : List (Finset (Fin nE ⊕ Fin nE))) (BsF : List (List ℕ)) : Prop :=
  List.Forall₂ (fun S l => ∀ x, x ∈ S ↔ bitNum nE x ∈ l) Bs BsF

@[blueprint "uni:ct2-map-bit-num-enum"
  (statement := /-- The numbers of the endpoint bits in the order of their enumeration are
    $0,\dots,2n_E-1$. -/)]
theorem map_bitNum_enum :
    (enum (Fin nE ⊕ Fin nE)).map (bitNum nE) = List.range (2 * nE) := by
  rw [enum_sum, enum_fin, List.map_append, List.map_map, List.map_map, two_mul, List.range_add]
  congr 1
  · exact map_val_finRange nE
  · rw [← map_finRange_val nE (fun e => nE + e)]
    rfl

@[blueprint "uni:ct2-bit-num-inj"
  (statement := /-- The numbering of the endpoint bits is injective. -/)]
theorem bitNum_injective : Function.Injective (bitNum nE) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y <;> simp only [bitNum, Sum.elim_inl,
    Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

@[blueprint "uni:ct2-length-enum-bits"
  (statement := /-- There are $2n_E$ endpoint bits. -/)]
theorem length_enum_bits : (enum (Fin nE ⊕ Fin nE)).length = 2 * nE := by
  rw [← List.length_map (f := bitNum nE), map_bitNum_enum, List.length_range]

@[blueprint "uni:ct2-bit-num-get-elem"
  (statement := /-- The endpoint bit at the place $i$ of the enumeration has the number $i$. -/)]
theorem bitNum_getElem_enum {i : ℕ} (hi : i < (enum (Fin nE ⊕ Fin nE)).length) :
    bitNum nE (enum (Fin nE ⊕ Fin nE))[i] = i := by
  have := congrArg (·[i]?) (map_bitNum_enum (nE := nE))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi] at this
  rw [List.getElem?_range (by rw [length_enum_bits] at hi; exact hi)] at this
  simpa using this

@[blueprint "uni:ct2-map-subtype-block-part"
  (statement := /-- The numbers of the bits of a block, in the order of the enumeration, are the
    bits of its list in increasing order. -/)]
theorem map_subtypeList_blockPart {S : Finset (Fin nE ⊕ Fin nE)} {l : List ℕ}
    (hS : ∀ x, x ∈ S ↔ bitNum nE x ∈ l) :
    (subtypeList (· ∈ S) (enum (Fin nE ⊕ Fin nE))).map (fun v => bitNum nE v.1) =
      blockPart (2 * nE) l := by
  rw [show (fun v : {x // x ∈ S} => bitNum nE v.1) = bitNum nE ∘ Subtype.val from rfl,
    ← List.map_map, map_val_subtypeList, blockPart, ← map_bitNum_enum, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp [hS x]

@[blueprint "uni:ct2-tv-orig-f-eq"
  (statement := /-- \textbf{The original bits of the summed variables, computed}: for blocks
    represented by lists and at most $P$ summed variables, $\mathrm{tvOrigF}$ lists the numbers
    of the original bits of $\mathrm{treeVarList}$. -/)]
theorem tvOrigF_eq {P : ℕ} : ∀ {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)},
    BsIs Bs BsF → (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).length ≤ P →
    tvOrigF P (2 * nE) BsF =
      (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).map fun v => bitNum nE (treeOrig Bs v)
  | _, _, .nil, _ => rfl
  | S :: Bs, l :: BsF, .cons hS hB, hP => by
    have hl := length_treeVarList_cons (enum (Fin nE ⊕ Fin nE)) S Bs
    rw [tvOrigF, List.foldr_cons, ← tvOrigF, tvOrigF_eq hB (by omega), tvOrigStep]
    rw [List.take_of_length_le]
    · rw [map_treeVarList_cons, ← map_subtypeList_blockPart hS]
      rfl
    · rw [← map_subtypeList_blockPart hS]
      simp only [List.length_append, List.length_map]
      omega

@[blueprint "uni:ct2-join-row-eq"
  (statement := /-- \textbf{One step of the read codes, computed}: for a block represented by a
    list and at most $P$ summed variables, the joined row of a leaf of the subtree is the row of
    read codes of the corresponding left ($b=0$, offset $0$) or right ($b=1$, offset the number
    of variables of the subtree) leaf of $D_1::\mathit{Bs}$. -/)]
theorem joinRow_eq {P : ℕ} {S : Finset (Fin nE ⊕ Fin nE)} {l : List ℕ}
    (hS : ∀ x, x ∈ S ↔ bitNum nE x ∈ l) (Bs : List (Finset (Fin nE ⊕ Fin nE))) (b : Bool)
    (p : Leaf Bs.length) (hP : (treeVarList (enum (Fin nE ⊕ Fin nE)) (S :: Bs)).length ≤ P) :
    joinRow P (2 * nE) l (if b then (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).length else 0)
        ((enum (Fin nE ⊕ Fin nE)).map (readCode (enum (Fin nE ⊕ Fin nE)) Bs p)) =
      (enum (Fin nE ⊕ Fin nE)).map
        (readCode (enum (Fin nE ⊕ Fin nE)) (S :: Bs) (if b then Sum.inr p else Sum.inl p)) := by
  set xs := enum (Fin nE ⊕ Fin nE) with hxs_def
  have hxs : ∀ x, x ∈ xs := mem_enum
  have hbp : (subtypeList (· ∈ S) xs).map (fun v => bitNum nE v.1) = blockPart (2 * nE) l :=
    map_subtypeList_blockPart hS
  have hlen : (subtypeList (· ∈ S) xs).length = (blockPart (2 * nE) l).length := by
    rw [← hbp, List.length_map]
  have hl := length_treeVarList_cons xs S Bs
  apply List.ext_getElem (by rw [joinRow, List.length_map, List.length_map, List.length_range,
    hxs_def, length_enum_bits])
  intro i h1 h2
  have hi : i < xs.length := by simpa using h2
  have hy : bitNum nE xs[i] = i := bitNum_getElem_enum hi
  simp only [joinRow, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    readCode_cons hxs S Bs b p xs[i]]
  by_cases hc : readCode xs Bs p xs[i] = 0
  · simp only [hc, ↓reduceIte]
    by_cases hm : xs[i] ∈ S
    · have hil : i ∈ l := hy ▸ (hS _).1 hm
      simp only [hil, hm, ↓reduceIte, ↓reduceDIte]
      have := @idxOf_map_inj {x // x ∈ S} ℕ (@Subtype.instBEq _ _ instBEqOfDecidableEq) _ _ _
        (fun v : {x // x ∈ S} => bitNum nE v.1)
        (fun a c h => Subtype.ext (bitNum_injective h)) ⟨xs[i], hm⟩ (subtypeList (· ∈ S) xs)
      rw [hbp, hy] at this
      exact congrArg (· + 1) this
    · have hil : i ∉ l := fun h => hm ((hS _).2 (by rw [hy]; exact h))
      simp [hil, hm]
  · simp only [hc, ↓reduceIte]
    rw [hlen]
    refine min_eq_right ?_
    have hle := readCode_le hxs Bs p xs[i]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

@[blueprint "uni:ct2-read-all-f-eq"
  (statement := /-- \textbf{The read codes of the leaves, computed}: for blocks represented by
    lists, $2^k\le P$ and at most $P$ summed variables, $\mathrm{readAllF}$ is the list over the
    leaves (in the order of $\mathrm{leafList}$) of the rows of read codes of the endpoint bits
    (in the order of their enumeration), and the number of summed variables. -/)]
theorem readAllF_eq {P : ℕ} : ∀ {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)},
    BsIs Bs BsF → 2 ^ Bs.length ≤ P →
    (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).length ≤ P →
    readAllF P (2 * nE) BsF =
      ((leafList Bs.length).map fun p =>
          (enum (Fin nE ⊕ Fin nE)).map (readCode (enum (Fin nE ⊕ Fin nE)) Bs p),
        (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).length)
  | _, _, .nil, _, _ => by
    have h : ∀ y, readCode (enum (Fin nE ⊕ Fin nE)) [] () y = 0 := fun y => readCode_none rfl
    change ([List.replicate (2 * nE) 0], 0) =
      ([(enum (Fin nE ⊕ Fin nE)).map (readCode (enum (Fin nE ⊕ Fin nE)) [] ())], 0)
    rw [show (enum (Fin nE ⊕ Fin nE)).map (readCode (enum (Fin nE ⊕ Fin nE)) [] ()) =
      (enum (Fin nE ⊕ Fin nE)).map (fun _ => 0) from List.map_congr_left fun y _ => h y,
      List.map_const', length_enum_bits]
  | S :: Bs, l :: BsF, .cons hS hB, hk, hP => by
    have hl := length_treeVarList_cons (enum (Fin nE ⊕ Fin nE)) S Bs
    have hk' : 2 ^ Bs.length ≤ P :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by simp)) hk
    rw [readAllF, List.foldr_cons, ← readAllF, readAllF_eq hB hk' (by omega), readStep]
    have hbp := map_subtypeList_blockPart hS
    have hlen : (subtypeList (· ∈ S) (enum (Fin nE ⊕ Fin nE))).length =
        (blockPart (2 * nE) l).length := by
      rw [← hbp, List.length_map]
    refine Prod.ext ?_ ?_
    · simp only [List.map_map, Function.comp_def]
      have e0 := fun p => joinRow_eq hS Bs false p hP
      have e1 := fun p => joinRow_eq hS Bs true p hP
      simp only [Bool.false_eq_true, ↓reduceIte] at e0 e1
      simp only [e0, e1]
      change List.take P (_ ++ _) = List.map _ (leafList (Bs.length + 1))
      rw [map_leafList_succ, List.take_of_length_le]
      simp only [List.length_append, List.length_map, length_leafList]
      rw [List.length_cons, pow_succ] at hk
      omega
    · change min P _ = _
      rw [hl, ← hlen]
      exact min_eq_right (by omega)

end TreeBits

/-! ## The tables of the tuple representations -/

section TupleTables

open CertFO Certified Lift TC0SubExp.Atlas

variable {nU nV nE d L : ℕ}

@[blueprint "uni:ct2-copy-f"
  (statement := /-- \textbf{The assignment seen by a leaf} on numbers: at the bit $x<m$ the
    retained value $\xi_F(x)$ if the read code is $0$, and the value $y_{i}$ of the summed
    variable number $i$ if the code is $i+1$. -/)]
def copyF (m : ℕ) (row : List ℕ) (ξf yl : List Bool) : List Bool :=
  (List.range m).map fun x =>
    if row.getD x 0 = 0 then ξf.getD x false else yl.getD (row.getD x 0 - 1) false

@[blueprint "uni:ct2-tuple-val-f"
  (statement := /-- \textbf{The block-local sum of a tuple at a full assignment} on numbers: the
    sum over the capped product of the values of the summed variables ($[0,1]$ for the copies of
    the bits of the block $g$ of the layout view, $[0]$ otherwise) of the product over the
    leaves of the block factors $\mathrm{leafBlockF}$ at the assignments seen by the leaves. -/)]
def tupleValF (pad : ℕ) (w : NetView) (lu lv : List (List ℕ)) (s g : ℕ) (ℓ : LView)
    (BsF : List (List ℕ)) (tss : List (List (OView × (ℕ × List ℕ) × RecF))) (ξf : List Bool) :
    ℤ :=
  ((capProd pad ((tvOrigF pad (2 * w.1.length) BsF).map fun x =>
      boolList (decide (ℓ.2.getD x 0 = g)))).map fun yl =>
    (List.zipWith (fun row ts => leafBlockF pad w lu lv s g ts (copyF (2 * w.1.length) row ξf yl))
      (readAllF pad (2 * w.1.length) BsF).1 tss).prod).sum

@[blueprint "uni:ct2-bit-num-lt"
  (statement := /-- The numbers of the endpoint bits are below $2n_E$. -/)]
theorem bitNum_lt (x : Fin nE ⊕ Fin nE) : bitNum nE x < 2 * nE := by
  rcases x with x | x <;> simp only [bitNum, Sum.elim_inl, Sum.elim_inr] <;> omega

@[blueprint "uni:ct2-get-elem-enum-bit-num"
  (statement := /-- The endpoint bit at the place of its number in the enumeration is itself. -/)]
theorem getD_map_enum_bitNum {β : Type*} (f : Fin nE ⊕ Fin nE → β) (dflt : β)
    (x : Fin nE ⊕ Fin nE) : ((enum (Fin nE ⊕ Fin nE)).map f).getD (bitNum nE x) dflt = f x := by
  have hlt : bitNum nE x < (enum (Fin nE ⊕ Fin nE)).length := by
    rw [length_enum_bits]
    exact bitNum_lt x
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map]
  congr 1
  exact bitNum_injective (bitNum_getElem_enum hlt)

@[blueprint "uni:ct2-copy-f-asg-is"
  (statement := /-- The assignment seen by a leaf on numbers represents the assignment
    $\mathrm{copyAssign}$ of the squaring tree, at a list representing $\xi$ and the values of
    the summed variables in the order of $\mathrm{treeVarList}$. -/)]
theorem copyF_asgIs (Bs : List (Finset (Fin nE ⊕ Fin nE))) (p : Leaf Bs.length)
    {ξf : List Bool} {ξ : Fin nE ⊕ Fin nE → Bool} (hξ : AsgIs (bitNum nE) ξf ξ)
    (y : TreeVar Bs → Bool) :
    AsgIs (bitNum nE)
      (copyF (2 * nE) ((enum (Fin nE ⊕ Fin nE)).map (readCode (enum (Fin nE ⊕ Fin nE)) Bs p)) ξf
        ((treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).map y))
      (copyAssign (treeRead Bs p) ξ y) := by
  intro x
  rw [copyF, TView.getD_map_range _ _ _ _ (bitNum_lt x), getD_map_enum_bitNum]
  cases h : treeRead Bs p x with
  | none =>
    rw [readCode_none h]
    simp only [↓reduceIte, copyAssign, h, Option.elim_none]
    exact hξ x
  | some v =>
    rw [readCode_some h]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, copyAssign, h,
      Option.elim_some]
    have hv := mem_treeVarList (mem_enum (α := Fin nE ⊕ Fin nE)) Bs v
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_iff.2 hv),
      List.getElem_map, List.getElem_idxOf]

@[blueprint "uni:ct2-prod-zip-with-forall2"
  (statement := /-- A product over a list zipped with related data is the product of the
    related values. -/)]
theorem prod_zipWith_forall₂ {α β γ : Type*} {R : α → β → Prop} {r : α → γ}
    {h : γ → β → ℤ} {f : α → ℤ} :
    ∀ {l : List α} {ts : List β}, List.Forall₂ R l ts → (∀ a b, R a b → h (r a) b = f a) →
      (List.zipWith h (l.map r) ts).prod = (l.map f).prod
  | _, _, .nil, _ => rfl
  | _, _, .cons hab hl, hf => by
    rw [List.map_cons, List.zipWith_cons_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hf _ _ hab, prod_zipWith_forall₂ hl hf]

variable (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
  (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) (s : Fin d)

@[blueprint "uni:ct2-tuple-val-f-eq"
  (statement := /-- \textbf{The block-local sums of a tuple, computed.} For a network over
    $\{0,\dots,n-1\}$-types with its view, the words of an atlas, an enumeration $o$ of the orbits,
    descent blocks represented by lists, a tuple $\boldsymbol\lambda$ and records
    $\boldsymbol\rho$ with the data $t_p$ of the orbits for every leaf $p$, and a pad with
    $\mathit{pad}\ge(2^{d_\omega})!$, $\mathit{pad}\ge2^k$, $\mathit{pad}\ge$ the number of summed
    variables and $\mathit{pad}\ge2^{n_g}$: at every list that represents $\xi$,
    $\mathrm{tupleValF}=S_g(\boldsymbol\lambda,\boldsymbol\rho;\xi)$ for the adapted
    permutations. -/)]
theorem tupleValF_eq {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) {os : List A.Orbit} (hos : IsEnum os)
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)} (hB : BsIs Bs BsF)
    (lam : Tuple A.Index Bs.length) (ρ : Leaf Bs.length → A.Record)
    {tss : List (List (OView × (ℕ × List ℕ) × RecF))}
    (hts : List.Forall₂ (fun p ts => List.Forall₂ (TsIs N A s (lam p) (ρ p)) os ts)
      (leafList Bs.length) tss) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad) (hk : 2 ^ Bs.length ≤ pad)
    (hn : (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).length ≤ pad) (g : Fin L)
    (hg : 2 ^ A.summedBits s Bs g ≤ pad) {ξf : List Bool} {ξ : Fin nE ⊕ Fin nE → Bool}
    (hξ : AsgIs (bitNum nE) ξf ξ) :
    tupleValF pad w lu lv s g (physLView L s w lu lv) BsF tss ξf =
      N.tupleBlock A adaptedPerm s Bs lam ρ g ξ := by
  have hxs : IsEnum (enum (Fin nE ⊕ Fin nE)) := ⟨nodup_enum _, mem_enum⟩
  have hL := layoutIs_physLView N hw A hlu hlv s
  have hnE : w.1.length = nE := by rw [← hw.1]; simp
  rw [← Network.tupleBlockL_eq N A adaptedPerm s hxs Bs lam ρ g ξ, Network.tupleBlockL,
    tupleValF, hnE, tvOrigF_eq hB hn, readAllF_eq hB hk hn]
  have hY := map_piList_eq_prodL (fun _ b => b)
    (fun v : TreeVar Bs => boolList (decide (A.physLayout s (treeOrig Bs v) = g)))
    (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs) (mem_treeVarList hxs.2 Bs)
    (isEnum_treeVarList hxs Bs).1
  simp only [List.map_id'] at hY
  have hb : ((treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).map fun v => bitNum nE (treeOrig Bs v)).map
      (fun x => boolList (decide ((physLView L s w lu lv).2.getD x 0 = g))) =
      (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).map fun v =>
        boolList (decide (A.physLayout s (treeOrig Bs v) = g)) := by
    rw [List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp, hL.2.2, Fin.val_inj]
  rw [hb, capProd_eq (by
    rw [← hY, List.length_map]
    exact (Atlas.length_summedAssignList A s hxs Bs g).le.trans hg), ← hY, List.map_map]
  unfold Atlas.summedAssignList
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  simp only [Function.comp]
  refine prod_zipWith_forall₂ hts fun p ts hp => ?_
  rw [leafBlockF_eq N A s hw hlu hlv (lam p) (ρ p) hos hp hpad g (copyF_asgIs Bs p hξ y),
    Network.blockLeafC_eq]

@[blueprint "uni:ct2-tss-f"
  (statement := /-- The data of the orbits for every leaf: the views of the orbits zipped with the
    data of the index and of the record of the leaf. -/)]
def tssF (ovs : List OView) (lamFs : List (List (ℕ × List ℕ))) (rFs : List (List RecF)) :
    List (List (OView × (ℕ × List ℕ) × RecF)) :=
  List.zipWith (fun lamF rF => ovs.zip (lamF.zip rF)) lamFs rFs

@[blueprint "uni:ct2-tuple-view-f"
  (statement := /-- \textbf{The view of a term of a tuple representation}: the product over the
    leaves of the coefficients $\mathrm{coefF}$ and, for every physical block $g<L$, the values
    of $\mathrm{tupleValF}$ on the assignments of the block. -/)]
def tupleViewF (pad L s : ℕ) (w : NetView) (lu lv : List (List ℕ)) (BsF : List (List ℕ))
    (ovs : List OView) (lamFs : List (List (ℕ × List ℕ))) (rFs : List (List RecF)) :
    ℤ × List (List ℤ) :=
  (((tssF ovs lamFs rFs).map (coefF pad)).prod, (List.range L).map fun g =>
    blockValsF pad (physLView L s w lu lv) g
      (tupleValF pad w lu lv s g (physLView L s w lu lv) BsF (tssF ovs lamFs rFs)))

@[blueprint "uni:ct2-tss-f-map"
  (statement := /-- On the data of a tuple and of a family of records, read along the leaves, the
    data of the orbits of the leaves are those of the leaves. -/)]
theorem tssF_map {α : Type*} (ovs : List OView) (l : List α) (a : α → List (ℕ × List ℕ))
    (b : α → List RecF) :
    tssF ovs (l.map a) (l.map b) = l.map fun p => ovs.zip ((a p).zip (b p)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, tssF, List.zipWith_cons_cons, ← tssF, ih, List.map_cons]

@[blueprint "uni:ct2-term-is-at-tuple-rep"
  (statement := /-- \textbf{The terms of the tuple representations as first-order views.} Let $N$
    be a network over $\{0,\dots,n-1\}$-types with its view, $A$ an atlas with the words of its
    vertices as lists, $s$ a direction, $o$ an enumeration of the orbits with their views for $s$,
    $D_1,\dots,D_k$ descent blocks represented by lists, $\boldsymbol\lambda$ a tuple and
    $\boldsymbol\rho\in\mathrm{Rec}(s,\boldsymbol\lambda)$. If $\mathit{pad}\ge(2^{d_\omega})!$
    for every orbit, $\mathit{pad}\ge2^k$, $\mathit{pad}\ge$ the number of summed variables,
    $\mathit{pad}\ge2^{|X_g|}$ and $\mathit{pad}\ge2^{n_g}$ for every physical block $g$, then the
    term $\boldsymbol\rho$ of the representation of the tuple contraction (for the adapted
    permutations) has the view $\mathrm{tupleViewF}$ through the layout view
    $\mathrm{physLView}$, with the data of $\lambda_p$ and of $\rho_p$ read along the
    leaves. -/)]
theorem termIsAt_tupleRep {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) {os : List A.Orbit} (hos : IsEnum os)
    {ovs : List OView} (hov : List.Forall₂ (OViewIs N A s) os ovs)
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)} (hB : BsIs Bs BsF)
    (lam : Tuple A.Index Bs.length) (ρ : A.tupleRecords s lam) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad) (hk : 2 ^ Bs.length ≤ pad)
    (hn : Fintype.card (TreeVar Bs) ≤ pad)
    (hpad' : ∀ g : Fin L, 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (hg : ∀ g : Fin L, 2 ^ A.summedBits s Bs g ≤ pad) :
    TermIsAt (A.physLayout s) (physLView L s w lu lv) (N.tupleRep A adaptedPerm s Bs lam) ρ
      (tupleViewF pad L s w lu lv BsF ovs
        ((leafList Bs.length).map fun p => os.map fun ω => encIdx (lam p ω))
        ((leafList Bs.length).map fun p => os.map fun ω => encRec (ρ.1 p ω))) := by
  have hxs : IsEnum (enum (Fin nE ⊕ Fin nE)) := ⟨nodup_enum _, mem_enum⟩
  have hn' : (treeVarList (enum (Fin nE ⊕ Fin nE)) Bs).length ≤ pad := by
    rw [← List.toFinset_card_of_nodup (isEnum_treeVarList hxs Bs).1]
    exact (Finset.card_le_univ _).trans hn
  have hL := layoutIs_physLView N hw A hlu hlv s
  have hts : List.Forall₂ (fun p ts => List.Forall₂ (TsIs N A s (lam p) (ρ.1 p)) os ts)
      (leafList Bs.length) (tssF ovs
        ((leafList Bs.length).map fun p => os.map fun ω => encIdx (lam p ω))
        ((leafList Bs.length).map fun p => os.map fun ω => encRec (ρ.1 p ω))) := by
    rw [tssF_map, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun p _ => forall₂_zip_tsIs N A s (lam p) (ρ.1 p) hov
  rw [← Network.tupleRepC_eq N A adaptedPerm s hxs Bs lam]
  refine ⟨?_, fun g => ?_⟩
  · change ((leafList Bs.length).map fun p =>
      A.globalSign * A.recordSign adaptedPerm s (ρ.1 p)).prod = _
    rw [tupleViewF, tssF_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
    exact (coefF_eq N A s (lam p) (ρ.1 p) hos (forall₂_zip_tsIs N A s (lam p) (ρ.1 p) hov)
      hpad).symm
  · have hq : (Layout.blockVars (A.physLayout s) g).length =
        ((physLView L s w lu lv).blockVarsN g).length := by
      rw [← hL.map_blockVars g, List.length_map]
    have hp : 2 ^ ((physLView L s w lu lv).blockVarsN g).length ≤ pad := by
      rw [← hq, Layout.length_blockVars]
      exact hpad' g
    rw [tupleViewF, TView.getD_map_range _ _ _ _ g.2]
    exact blockValsF_spec hL g hp _
      (fun ξ =>
        Network.tupleBlockL N A adaptedPerm s (enum (Fin nE ⊕ Fin nE)) hxs.2 Bs lam ρ.1 g ξ)
      fun ξf ξ hξ => (tupleValF_eq N A s hw hlu hlv hos hB lam ρ.1 hts hpad hk hn' g (hg g)
        hξ).trans (Network.tupleBlockL_eq N A adaptedPerm s hxs Bs lam ρ.1 g ξ).symm

end TupleTables

/-! ## The records of a tuple and the expression of a tuple representation -/

section TupleRecords

open CertFO Certified Lift TC0SubExp.Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "uni:ct2-tuple-recs-t"
  (statement := /-- The families of records of a tuple $\boldsymbol\lambda$ as a list: the
    functions on the leaves with values in the lists $\mathrm{recsT}$ of the entries. -/)]
noncomputable def tupleRecsT (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d)
    {k : ℕ} (lam : Tuple A.Index k) : List (Leaf k → A.Record) :=
  piList (leafList k) (isEnum_leafList k).2 fun p => recsT A os hos.2 s (lam p)

@[blueprint "uni:ct2-is-enum-of-tuple-recs-t"
  (statement := /-- The list $\mathrm{tupleRecsT}$ enumerates
    $\mathrm{Rec}(s,\boldsymbol\lambda)$. -/)]
theorem isEnumOf_tupleRecsT (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d)
    {k : ℕ} (lam : Tuple A.Index k) :
    IsEnumOf (A.tupleRecords s lam) (tupleRecsT A hos s lam) :=
  isEnumOf_piList (isEnum_leafList k) fun p => isEnumOf_recsT A hos s (lam p)

@[blueprint "uni:ct2-tuple-recs-f"
  (statement := /-- \textbf{The families of records of a tuple on numbers}: the capped product (at
    most $S$ entries) over the leaves of the records on numbers of the entries. -/)]
def tupleRecsF (pad S : ℕ) (ovs : List OView) (lamFs : List (List (ℕ × List ℕ))) :
    List (List (List RecF)) :=
  capProd S (lamFs.map (recsF pad S ovs))

@[blueprint "uni:ct2-recs-f-or"
  (statement := /-- The records on numbers of an index are its encoded records, or these are more
    than $S$. -/)]
theorem recsF_or (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d)
    (lam : A.Index) {ovs : List OView}
    (hov : List.Forall₂ (fun ω (ov : OView) =>
      ov.1 = A.orbitDim ω ∧ ov.2.1 = dirCode (ω.signature.dirIndex s)) os ovs)
    {pad : ℕ} (hpad : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) (S : ℕ) :
    recsF pad S ovs (os.map fun ω => encIdx (lam ω)) =
        (recsT A os hos.2 s lam).map (fun ρ => os.map fun ω => encRec (ρ ω)) ∨
      S < ((recsT A os hos.2 s lam).map (fun ρ => os.map fun ω => encRec (ρ ω))).length := by
  by_cases hS : (A.records s lam).card ≤ S
  · exact Or.inl (recsF_eq A hos s lam hov hpad hS)
  · right
    rw [List.length_map, (isEnumOf_recsT A hos s lam).length_eq]
    omega

@[blueprint "uni:ct2-tuple-recs-f-eq"
  (statement := /-- \textbf{The families of records of a tuple, computed.} For an enumeration of
    the orbits with views of the right dimensions and codes, $\mathit{pad}\ge2^{2^{d_\omega}}$ and
    $S\ge|\mathrm{Rec}(s,\boldsymbol\lambda)|$: the families on numbers at the data of the
    entries are the encodings of $\mathrm{tupleRecsT}$, read along the leaves and the
    orbits. -/)]
theorem tupleRecsF_eq (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d)
    {k : ℕ} (lam : Tuple A.Index k) {ovs : List OView}
    (hov : List.Forall₂ (fun ω (ov : OView) =>
      ov.1 = A.orbitDim ω ∧ ov.2.1 = dirCode (ω.signature.dirIndex s)) os ovs)
    {pad S : ℕ} (hpad : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hS : (A.tupleRecords s lam).card ≤ S) :
    tupleRecsF pad S ovs ((leafList k).map fun p => os.map fun ω => encIdx (lam p ω)) =
      (tupleRecsT A hos s lam).map fun ρ =>
        (leafList k).map fun p => os.map fun ω => encRec (ρ p ω) := by
  have hm := map_piList_eq_prodL (fun p (ρ : A.Record) => os.map fun ω => encRec (ρ ω))
    (fun p => recsT A os hos.2 s (lam p)) (leafList k) (isEnum_leafList k).2
    (isEnum_leafList k).1
  rw [tupleRecsT, hm, tupleRecsF, List.map_map]
  refine capProd_congr ?_ ?_
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun p _ => recsF_or A hos s (lam p) hov hpad S
  · rw [← hm, List.length_map]
    exact (isEnumOf_tupleRecsT A hos s lam).length_eq.le.trans hS

@[instance_reducible, blueprint "uni:ct2-tuple-records-enum-l"
  (statement := /-- \textbf{The enumeration of the families of records} of a tuple: the list
    $\mathrm{tupleRecsT}$ read in the subtype. -/)]
noncomputable def tupleRecordsEnumL (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (s : Fin d) {k : ℕ} (lam : Tuple A.Index k) : FinEnum ↥(A.tupleRecords s lam) :=
  FinEnum.ofNodupList (subtypeList (· ∈ A.tupleRecords s lam) (tupleRecsT A hos s lam))
    (isEnumOf_tupleRecsT A hos s lam).isEnum_subtypeList.2
    (isEnumOf_tupleRecsT A hos s lam).isEnum_subtypeList.1

@[blueprint "uni:ct2-enum-tuple-records-enum-l"
  (statement := /-- The encoded families in the order of $\mathrm{tupleRecordsEnumL}$ are the
    encodings of $\mathrm{tupleRecsT}$. -/)]
theorem enum_tupleRecordsEnumL (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (s : Fin d) {k : ℕ} (lam : Tuple A.Index k) :
    (@Certified.enum _ (tupleRecordsEnumL A hos s lam)).map
        (fun ρ => (leafList k).map fun p => os.map fun ω => encRec (ρ.1 p ω)) =
      (tupleRecsT A hos s lam).map fun ρ =>
        (leafList k).map fun p => os.map fun ω => encRec (ρ p ω) := by
  rw [Certified.enum, tupleRecordsEnumL, Enum.toList_ofNodupList,
    show (fun ρ : ↥(A.tupleRecords s lam) =>
        (leafList k).map fun p => os.map fun ω => encRec (ρ.1 p ω)) =
      (fun ρ : Leaf k → A.Record => (leafList k).map fun p => os.map fun ω => encRec (ρ p ω)) ∘
        Subtype.val from rfl,
    ← List.map_map, map_val_subtypeList, List.filter_eq_self.2 fun ρ hρ => by
      simpa using ((isEnumOf_tupleRecsT A hos s lam).2 ρ).1 hρ]

end TupleRecords

section TupleClosed

open CertFO Certified Lift TC0SubExp.Atlas

variable {nU nV nE d L : ℕ}

@[blueprint "uni:ct2-tuple-expr-f"
  (statement := /-- \textbf{The image of the expression of a tuple representation on first-order
    data}: the expression of the view whose terms are the views $\mathrm{tupleViewF}$ of the
    families of records on numbers, all computed from the pad, the cap $S$, the number $L$ of
    letters, the direction, the view of the network, the datum of the atlas, the descent blocks
    as lists and the data of the entries of the tuple. -/)]
def tupleExprF (pad S L s : ℕ) (w : NetView) (ad : AtlasData) (BsF : List (List ℕ))
    (lamFs : List (List (ℕ × List ℕ))) :=
  toF (physLView L s w (wordsN L ad.1) (wordsN L ad.2.1))
    ((tupleRecsF pad S (ovsF pad L s ad w) lamFs).map
      (tupleViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) BsF (ovsF pad L s ad w) lamFs))

@[blueprint "uni:ct2-img-to-expr-tuple-rep-f"
  (statement := /-- \textbf{The expression of a tuple representation in closed form.} For a
    network over $\{0,\dots,n-1\}$-types with its view, the datum of an atlas, a direction $s$,
    descent blocks represented by lists, a tuple $\boldsymbol\lambda$, a pad with
    $\mathit{pad}\ge(2^{d_\omega})!$ and $\mathit{pad}\ge2^{2^{d_\omega}}$ for every orbit,
    $\mathit{pad}\ge2^k$, $\mathit{pad}\ge$ the number of summed variables,
    $\mathit{pad}\ge2^{|X_g|}$ and $\mathit{pad}\ge2^{n_g}$ for every physical block, and a cap
    $S\ge|\mathrm{Rec}(s,\boldsymbol\lambda)|$: with the enumeration
    $\mathrm{tupleRecordsEnumL}$, the first-order form of the expression of the representation
    of the tuple contraction, erased along the numbering of the endpoint bits, is
    $\mathrm{tupleExprF}$ at the data of the entries of the tuple. -/)]
theorem img_toExpr_tupleRepF (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
    (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) {w : NetView} (hw : NetIs N w)
    {ad : AtlasData} (ha : AtlasIs N A ad) (s : Fin d)
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)} (hB : BsIs Bs BsF)
    (lam : Tuple A.Index Bs.length) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) (hk : 2 ^ Bs.length ≤ pad)
    (hn : Fintype.card (TreeVar Bs) ≤ pad)
    (hpad' : ∀ g : Fin L, 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (hg : ∀ g : Fin L, 2 ^ A.summedBits s Bs g ≤ pad) (hS : (A.tupleRecords s lam).card ≤ S) :
    letI := tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) s lam
    (ofExpr (N.tupleRep A adaptedPerm s Bs lam).toExpr).map (bitNum nE) =
      tupleExprF pad S L s w ad BsF
        ((leafList Bs.length).map fun p => (orbA N A).map fun ω => encIdx (lam p ω)) := by
  have hos := isEnum_orbA ha.2.2.2.2
  let := tupleRecordsEnumL A hos s lam
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have hov := forall₂_ovsF hw ha s hpo
  have hL := layoutIs_physLView N hw A ha.wordsU ha.wordsV s
  rw [img_toExpr_termIsAt hL fun ρ => termIsAt_tupleRep N A s hw ha.wordsU ha.wordsV hos hov hB
    lam ρ hpad hk hn hpad' hg, tupleExprF,
    tupleRecsF_eq A hos s lam (hov.imp fun _ _ h => ⟨h.1, h.2.1⟩) hpad2 hS,
    ← enum_tupleRecordsEnumL, List.map_map]
  rfl

end TupleClosed

/-! ## The pad of the tuple tables at the level of the network -/

section TuplePad

open TC0SubExp.Atlas Lift

@[blueprint "uni:ct2-sq-le-two-pow"
  (statement := /-- $t^2\le2\cdot2^t$ for every $t$. -/)]
theorem sq_le_two_mul_two_pow : ∀ t : ℕ, t ^ 2 ≤ 2 * 2 ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := sq_le_two_mul_two_pow t
    have ht : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    have e1 : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    have e2 : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    rw [e1, e2]
    omega

@[blueprint "uni:ct2-pad-tuple-of-block"
  (statement := /-- \textbf{The pad of the tuple tables at the level of the network.} Under the
    hypotheses of `uni:ct-pad-terminal-of-block` ($\mathit{pad}\ge(2^b)^{2(c+1)}$), for $k\le r$
    descent blocks: $\mathit{pad}\ge2^k$, $\mathit{pad}\ge$ the number of summed variables of the
    squaring tree, and $\mathit{pad}\ge2^{n_g}$ for every physical block $g$. (From $2r\le b$,
    $2\cdot2^\ell\le b$, $n_g\le2(c+1)b$ by `uni:ct-tuple-block-work-le`, and
    $t^2\le2\cdot2^t$.) -/)]
theorem pad_tuple_of_block {M ℓ d r b c : ℕ} (h : NetAdmissible M ℓ d r)
    (hb : 2 * M ≤ r * b) {U V E : Type*} [Fintype E] [DecidableEq E] {G : Bigraph U V E}
    (A : TC0SubExp.Atlas.Atlas G d (2 ^ ℓ)) (hE : Fintype.card E = M) (hA : A.Bounded c)
    (s : Fin d) (Bs : List (Finset (E ⊕ E))) (hk : Bs.length ≤ r) {pad : ℕ}
    (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad) :
    2 ^ Bs.length ≤ pad ∧ Fintype.card (TreeVar Bs) ≤ pad ∧
      ∀ g : Fin (2 ^ ℓ), 2 ^ A.summedBits s Bs g ≤ pad := by
  have hd : 1 ≤ d := le_trans (Nat.one_le_two_pow) h.pow_depth_le
  have hK : 2 ^ ℓ ≤ (2 ^ ℓ) ^ d := Nat.le_self_pow (by omega) _
  have hr := h.depth_le
  have hr0 := h.depth_pos
  have hM := h.words_sq_le
  set K := (2 ^ ℓ) ^ d
  have hKb : 2 * K ≤ b := by nlinarith
  have hrb : r ≤ b := by omega
  have hng : ∀ g : Fin (2 ^ ℓ), A.summedBits s Bs g ≤ 2 * (c + 1) * b := fun g => by
    have := tupleBlockWork_le h hb A hE hA s Bs hk g
    rw [Nat.pow_le_pow_iff_right (by norm_num)] at this
    omega
  refine ⟨le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)) hpad, ?_,
    fun g => le_trans (Nat.pow_le_pow_right (by norm_num) (hng g)) hpad⟩
  have hcard : Fintype.card (TreeVar Bs) = ∑ g : Fin (2 ^ ℓ), A.summedBits s Bs g := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun v => A.physLayout s (treeOrig Bs v)) (t := Finset.univ) (fun _ _ => by simp)]
    rfl
  set t := 2 * (c + 1) * b
  have hsum : ∑ g : Fin (2 ^ ℓ), A.summedBits s Bs g ≤ 2 ^ ℓ * t := by
    calc ∑ g : Fin (2 ^ ℓ), A.summedBits s Bs g ≤ ∑ _g : Fin (2 ^ ℓ), t :=
          Finset.sum_le_sum fun g _ => hng g
      _ = 2 ^ ℓ * t := by simp
  have hbt : 2 * b ≤ t := by
    simp only [t]
    nlinarith
  have ht : 2 * 2 ^ ℓ ≤ t := by omega
  have h2 := sq_le_two_mul_two_pow t
  have h3 := Nat.mul_le_mul_right t ht
  rw [hcard]
  refine le_trans hsum (le_trans ?_ hpad)
  have e : t ^ 2 = t * t := by ring
  rw [e] at h2
  have e' : 2 * 2 ^ ℓ * t = 2 * (2 ^ ℓ * t) := by ring
  omega

end TuplePad

end TC0SubExp.Uniform.Side
