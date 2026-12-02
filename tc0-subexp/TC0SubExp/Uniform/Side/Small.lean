import Architect
import TC0SubExp.Kernel.GlobalDefs
import TC0SubExp.Tuple.Cost
import TC0SubExp.Main.NetworkParams
import Mathlib.Data.FinEnum

/-!
# Small objects as computable functions

* `adaptedPerm`: the permutations adapted to balanced sets of crossing rows
  (`Kernel.IsAdaptedFamily`, the hypothesis `hπ` of `terminal_cert`, `lift_cert`, ...).
* `dirOf`: a direction of minimal read budget (`hdir` of `network_lift_cert`).
* `blkOf`: the descent blocks by residue of the index in an enumeration.
-/

namespace TC0SubExp.Uniform.Side

open TC0SubExp Kernel Atlas Lift

/-! ## Adapted permutations -/

@[blueprint "uni:side-pos-list"
  (statement := /-- The explicit list of all positions $p\subseteq\{0,\dots,D-1\}$ (the
    enumeration of the finite enumerable type of subsets); it is duplicate-free and
    complete. -/)]
def posList (D : ℕ) : List (Pos D) := FinEnum.toList (Pos D)

@[blueprint "uni:side-pos-list-nodup"
  (statement := /-- The list of positions has no duplicate. -/)]
theorem nodup_posList (D : ℕ) : (posList D).Nodup := FinEnum.nodup_toList

@[blueprint "uni:side-pos-list-mem"
  (statement := /-- Every position occurs in the list of positions. -/)]
theorem mem_posList {D : ℕ} (p : Pos D) : p ∈ posList D := FinEnum.mem_toList _

@[blueprint "uni:side-sort-by-key"
  (statement := /-- The positions sorted by a Boolean key, stably: first the positions of key
    $0$ (in the order of the list of positions), then those of key $1$. -/)]
def sortByKey {D : ℕ} (key : Pos D → Bool) : List (Pos D) :=
  (posList D).filter (fun p => !key p) ++ (posList D).filter key

@[blueprint "uni:side-sortByKey-perm"
  (statement := /-- The sorted list is a permutation of the list of positions. -/)]
theorem sortByKey_perm {D : ℕ} (key : Pos D → Bool) :
    (sortByKey key).Perm (posList D) := by
  have := List.filter_append_perm (fun p => !key p) (posList D)
  simpa [sortByKey] using this

@[blueprint "uni:side-sortByKey-nodup"
  (statement := /-- The sorted list has no duplicate. -/)]
theorem sortByKey_nodup {D : ℕ} (key : Pos D → Bool) : (sortByKey key).Nodup :=
  (sortByKey_perm key).nodup_iff.mpr (nodup_posList D)

@[blueprint "uni:side-mem-sortByKey"
  (statement := /-- Every position occurs in the sorted list. -/)]
theorem mem_sortByKey {D : ℕ} (key : Pos D → Bool) (p : Pos D) : p ∈ sortByKey key :=
  (sortByKey_perm key).mem_iff.mpr (mem_posList p)

@[blueprint "uni:side-length-sortByKey"
  (statement := /-- The sorted list has as many entries as the list of positions. -/)]
theorem length_sortByKey {D : ℕ} (key : Pos D → Bool) :
    (sortByKey key).length = (posList D).length :=
  (sortByKey_perm key).length_eq

@[blueprint "uni:side-zero-count"
  (statement := /-- The number of positions of key $0$. -/)]
def zeroCount {D : ℕ} (key : Pos D → Bool) : ℕ :=
  ((posList D).filter (fun p => !key p)).length

@[blueprint "uni:side-key-append-get"
  (statement := /--
    In a concatenation of a list of key $0$ and a list of key $1$, the key of the entry at
    index $i$ is $1$ iff $i$ is at least the length of the first list. -/)]
theorem key_append_get {α : Type*} (key : α → Bool) (l₁ l₂ : List α)
    (h₁ : ∀ x ∈ l₁, key x = false) (h₂ : ∀ x ∈ l₂, key x = true) (i : ℕ)
    (hi : i < (l₁ ++ l₂).length) :
    key ((l₁ ++ l₂)[i]) = decide (l₁.length ≤ i) := by
  by_cases h : i < l₁.length
  · rw [List.getElem_append_left h]
    simpa [not_le.mpr h] using h₁ _ (List.getElem_mem h)
  · rw [List.getElem_append_right (not_lt.mp h)]
    have h' : i - l₁.length < l₂.length := by
      rw [List.length_append] at hi
      omega
    simpa [not_lt.mp h] using h₂ _ (List.getElem_mem h')

@[blueprint "uni:side-key-sortByKey-get"
  (statement := /--
    The key of the $i$-th entry of the sorted list is $1$ iff $i$ is at least the number
    of positions of key $0$. -/)]
theorem key_sortByKey_get {D : ℕ} (key : Pos D → Bool) (i : ℕ)
    (hi : i < (sortByKey key).length) :
    key ((sortByKey key)[i]) = decide (zeroCount key ≤ i) :=
  key_append_get key _ _ (fun x hx => by simpa using (List.mem_filter.mp hx).2)
    (fun x hx => (List.mem_filter.mp hx).2) i hi

@[blueprint "uni:side-zeroCount-eq-card"
  (statement := /--
    The number of positions of key $0$ is the cardinality of the set of such positions. -/)]
theorem zeroCount_eq_card {D : ℕ} (key : Pos D → Bool) :
    zeroCount key = (Finset.univ.filter fun p => key p = false).card := by
  classical
  rw [zeroCount, ← List.toFinset_card_of_nodup ((nodup_posList D).filter _)]
  congr 1
  ext p
  simp [mem_posList]

@[blueprint "uni:side-zeroCount-destSide"
  (statement := /--
    For a balanced set $C$ of crossing rows the number of rows of destination $0$ equals
    the number of rows of block $0$. -/)]
theorem zeroCount_destSide {D : ℕ} (s : Fin D) {C : Finset (Pos D)} (hC : C ∈ balancedSets s) :
    zeroCount (destSide s C) = zeroCount (side s) := by
  classical
  rw [zeroCount_eq_card, zeroCount_eq_card]
  have hb : (C.filter fun p => side s p = false).card =
      (C.filter fun p => side s p = true).card := by
    simpa [balancedSets] using hC
  have e1 : ∀ key : Pos D → Bool, (Finset.univ.filter fun p => key p = false).card =
      ((Finset.univ.filter fun p => key p = false).filter (· ∈ C)).card +
      ((Finset.univ.filter fun p => key p = false).filter (· ∉ C)).card := fun key =>
    (Finset.card_filter_add_card_filter_not _).symm
  rw [e1 (destSide s C), e1 (side s)]
  have a1 : (Finset.univ.filter fun p => destSide s C p = false).filter (· ∈ C) =
      C.filter fun p => side s p = true := by
    ext p
    by_cases hp : p ∈ C <;> cases h : side s p <;> simp [destSide, hp, h]
  have a2 : (Finset.univ.filter fun p => destSide s C p = false).filter (· ∉ C) =
      (Finset.univ.filter fun p => side s p = false).filter (· ∉ C) := by
    ext p
    by_cases hp : p ∈ C <;> simp [destSide, hp]
  have a3 : (Finset.univ.filter fun p => side s p = false).filter (· ∈ C) =
      C.filter fun p => side s p = false := by
    ext p
    by_cases hp : p ∈ C <;> simp [hp]
  rw [a1, a2, a3, hb]

@[blueprint "uni:side-adapted-perm"
  (statement := /-- The permutation of the positions sending the $k$-th position in the order
    of the blocks of $s$ (first the positions with $p_s=0$, then those with $p_s=1$) to the
    $k$-th position in the order of the destinations of the rows for the set $C$ of crossing
    rows. It is total: both lists contain every position once, so no case distinction on
    $C$ is needed. -/)]
def adaptedPerm (D : ℕ) (s : Fin D) (C : Finset (Pos D)) : Equiv.Perm (Pos D) :=
  (List.Nodup.getEquivOfForallMemList (sortByKey (side s)) (sortByKey_nodup _)
      (mem_sortByKey _)).symm.trans
    ((finCongr (by rw [length_sortByKey, length_sortByKey])).trans
      (List.Nodup.getEquivOfForallMemList (sortByKey (destSide s C)) (sortByKey_nodup _)
        (mem_sortByKey _)))

@[blueprint "uni:side-adapted-perm-spec"
  (statement := /-- \textbf{The adapted permutations are an adapted family.} For every $D$, every
    direction $i$ and every balanced set $C$ of crossing rows, the permutation
    $\pi_{D,i}(C)$ is adapted to $C$: the row $\pi(p)$ has destination $p_i$ for every
    position $p$. This is the hypothesis \texttt{hπ : IsAdaptedFamily π} of
    \texttt{terminal\_cert}, \texttt{lift\_cert}, \texttt{root\_cert} and
    \texttt{network\_lift\_cert}. -/)]
theorem isAdaptedFamily_adaptedPerm : IsAdaptedFamily adaptedPerm := by
  intro D s C hC p
  have hz := zeroCount_destSide s hC
  have hlen : (sortByKey (side s)).length = (sortByKey (destSide s C)).length := by
    rw [length_sortByKey, length_sortByKey]
  have hi : (sortByKey (side s)).idxOf p < (sortByKey (side s)).length :=
    List.idxOf_lt_length_iff.mpr (mem_sortByKey _ _)
  have e : (sortByKey (side s))[(sortByKey (side s)).idxOf p] = p := List.getElem_idxOf hi
  have h1 := key_sortByKey_get (side s) _ hi
  rw [e] at h1
  have h2 := key_sortByKey_get (destSide s C) _ (hlen ▸ hi)
  rw [hz] at h2
  have hπ : adaptedPerm D s C p =
      (sortByKey (destSide s C))[(sortByKey (side s)).idxOf p]'(hlen ▸ hi) := rfl
  rw [hπ, h2, h1]

/-! ## Directions -/

@[blueprint "uni:side-foldl-argmin-le"
  (statement := /--
    The left fold keeping the first strict minimum returns an element of value at most
    that of the start and of every element of the list. -/)]
theorem foldl_argmin_le {β : Type*} (f : β → ℕ) (l : List β) :
    ∀ b : β, f (l.foldl (fun best s => if f s < f best then s else best) b) ≤ f b ∧
      ∀ x ∈ l, f (l.foldl (fun best s => if f s < f best then s else best) b) ≤ f x := by
  induction l with
  | nil => intro b; simp
  | cons a l ih =>
    intro b
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (if f a < f b then a else b)
    by_cases h : f a < f b
    · simp only [h, ite_true] at h1 h2 ⊢
      exact ⟨h1.trans h.le, h1, h2⟩
    · simp only [h, ite_false] at h1 h2 ⊢
      exact ⟨h1, le_trans h1 (not_lt.mp h), h2⟩

@[blueprint "uni:side-dir-of"
  (statement := /-- The first direction $s\in\{0,\dots,d'\}$ minimising the read budget
    $R_s(\boldsymbol\lambda)$ of a tuple (a left fold over the directions, starting at $0$;
    $d=d'+1$ excludes the empty range by the form of the statement). -/)]
def dirOf {U V E : Type*} {G : Bigraph U V E} {d' L : ℕ} (A : Atlas.Atlas G (d' + 1) L)
    {J : Type*} [Fintype J] (lam : J → A.Index) : Fin (d' + 1) :=
  (List.finRange (d' + 1)).foldl
    (fun best s => if readBudget A.readVec lam s < readBudget A.readVec lam best then s else best)
    0

@[blueprint "uni:side-dir-of-min"
  (statement := /-- The direction \texttt{dirOf} minimises the read budget:
    $R_{s^*}(\boldsymbol\lambda)\le R_s(\boldsymbol\lambda)$ for every direction $s$. -/)]
theorem readBudget_dirOf_le {U V E : Type*} {G : Bigraph U V E} {d' L : ℕ}
    (A : Atlas.Atlas G (d' + 1) L) {J : Type*} [Fintype J] (lam : J → A.Index)
    (s : Fin (d' + 1)) : readBudget A.readVec lam (dirOf A lam) ≤ readBudget A.readVec lam s :=
  (foldl_argmin_le (readBudget A.readVec lam) (List.finRange (d' + 1)) 0).2 s
    (List.mem_finRange s)

@[blueprint "uni:side-dir-of-spec"
  (statement := /-- \textbf{The computed direction is good.} For a tuple $\boldsymbol\lambda$ of
    $T=2^k$ indices of the sharp index set,
    $R_{s^*}(\boldsymbol\lambda)\le J_k$ for $s^*=\texttt{dirOf}$. This is the hypothesis
    \texttt{hdir} of \texttt{network\_lift\_cert} and \texttt{lift\_levels\_charge}, the
    conclusion of \texttt{exists\_dir\_readBudget\_le\_goodBudget}. -/)]
theorem dirOf_spec {U V E : Type*}
    {G : Bigraph U V E} {d' L : ℕ} (A : Atlas.Atlas G (d' + 1) L) {k : ℕ}
    (lam : Tuple A.Index k) (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) :
    readBudget A.readVec lam (dirOf A lam) ≤ A.goodBudget k := by
  obtain ⟨s, hs⟩ := Network.exists_dir_readBudget_le_goodBudget A (Nat.succ_pos d') lam hlam
  exact (readBudget_dirOf_le A lam s).trans hs

/-! ## Descent blocks -/

@[blueprint "uni:side-blk-of"
  (statement := /-- The block of a variable $x$ of the enumeration $x_0,x_1,\dots$: the
    residue of its index modulo $r$ ($r\ge1$). -/)]
def blkOf {X : Type*} [DecidableEq X] (xs : List X) {r : ℕ} (hr : 0 < r) (x : X) : Fin r :=
  ⟨xs.idxOf x % r, Nat.mod_lt _ hr⟩

@[blueprint "uni:side-length-eq-card"
  (statement := /--
    A duplicate-free complete enumeration has as many entries as the type has elements. -/)]
theorem length_eq_card_of_nodup_complete {X : Type*} [Fintype X] (xs : List X)
    (hnd : xs.Nodup) (hc : ∀ x, x ∈ xs) : xs.length = Fintype.card X := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp [hc]

@[blueprint "uni:side-blk-of-spec"
  (statement := /-- \textbf{Equal-size descent blocks, computed.} For a duplicate-free
    complete enumeration of $X$ and $r\ge1$, the ordered partition $\texttt{blkOf}$ has all
    blocks of at most $\lfloor(|X|+r-1)/r\rfloor$ elements. This is the conclusion of
    \texttt{exists\_balanced\_blocks} (the hypothesis on the blocks of
    \texttt{network\_lift\_cert}). -/)]
theorem blkOf_spec {X : Type*} [Fintype X] [DecidableEq X] (xs : List X) (hnd : xs.Nodup)
    (hc : ∀ x, x ∈ xs) {r : ℕ} (hr : 0 < r) :
    ∀ S ∈ descentBlocks (blkOf xs hr), S.card ≤ (Fintype.card X + r - 1) / r := by
  have hB : Fintype.card X ≤ (Fintype.card X + r - 1) / r * r := by
    have h1 := Nat.lt_mul_div_succ (Fintype.card X + r - 1) hr
    rw [Nat.mul_succ] at h1
    rw [mul_comm]
    omega
  have hlt : ∀ x, xs.idxOf x < Fintype.card X := fun x =>
    length_eq_card_of_nodup_complete xs hnd hc ▸ List.idxOf_lt_length_iff.mpr (hc x)
  intro S hS
  unfold descentBlocks at hS
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hS
  refine le_trans (Finset.card_le_card_of_injOn (fun x => xs.idxOf x / r) ?_ ?_)
    (le_of_eq (Finset.card_range _))
  · intro x _
    rw [Finset.coe_range, Set.mem_Iio, Nat.div_lt_iff_lt_mul hr]
    exact lt_of_lt_of_le (hlt x) hB
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hx' : xs.idxOf x % r = j := congrArg Fin.val hx.2
    have hy' : xs.idxOf y % r = j := congrArg Fin.val hy.2
    have hxy' : xs.idxOf x / r = xs.idxOf y / r := hxy
    have h3 : xs.idxOf x = xs.idxOf y := by
      rw [← Nat.div_add_mod (xs.idxOf x) r, ← Nat.div_add_mod (xs.idxOf y) r, hx', hy', hxy']
    exact List.idxOf_inj (hc x) |>.mp h3

end TC0SubExp.Uniform.Side
