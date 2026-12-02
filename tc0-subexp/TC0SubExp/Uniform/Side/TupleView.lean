import TC0SubExp.Uniform.Side.TupleTab
import TC0SubExp.Uniform.Side.PolyDetCert2
import TC0SubExp.Uniform.Side.Small
import TC0SubExp.Uniform.Cert.ViewOps
import TC0SubExp.Uniform.Cert.ViewNet

/-!
# The tables of the terminal representations as first-order views

This module joins the computable representations of `TupleTab.lean` (`terminalRepC_eq`), the
certified tables of tagged determinants and block factors of `PolyDetCert2.lean`
(`detTableL`, `blockFactorTable`) and the views of the certificate layer (`View.lean`,
`ViewOps.lean`, `ViewNet.lean`).

* **Positions and permutations as numbers.** The enumeration of the positions
  `posList D = FinEnum.toList (Pos D)` is `posListN D` (the position of number `a` is the set of
  the binary digits of `a`: `posList_eq_posListN`). The sign of a permutation of the positions
  is the parity of the inversions of its index list (`sign_eq_signL`), and the adapted
  permutation `adaptedPerm D s C` is the stable sort on numbers `adaptedPermL`
  (`adaptedPermL_eq`: it is `permIdx D (adaptedPerm D s C)`).
* **Layout views along an erasure.** A layout `blk : X → Fin L` on any variable type `X` with an
  enumeration has the layout view `ℓ` along the erasure `θ : X → ℕ` (`LayoutIs`) if `θ` numbers
  the enumeration of `X` by `0, …, n - 1` and `ℓ` lists the blocks in this order. Then
  `TermIsAt` is the predicate `TermIs` of `ViewOps.lean` read through `θ`
  (`termIsAt_iff_termIs`: they coincide for `X = Fin n`, `θ = Fin.val`), with the images of the
  expressions of the representation erased along `θ` (`img_termExpr_termIsAt`,
  `img_toExpr_termIsAt`).
* **The network and the atlas as data.** The endpoint bits `Fin nE ⊕ Fin nE` are numbered
  `x_e ↦ e`, `y_e ↦ nE + e` (`bitNum`); the layout view of the physical blocks of a direction
  is `physLView` (`layoutIs_physLView`). An orbit is given by its view `OView` (dimension,
  local index of the direction, the two letters, the wires of its cells), a record by `RecF`.
* **The terminal tables.** `leafBlockF` computes the block factor `f_{λ,ρ,g}` at a full
  assignment, by lookups in the certified tables; `termViewF` is the view of a term of the
  terminal representation; `termIsAt_terminalRep`: it is the view of the term `ρ` of
  `N.terminalRep A adaptedPerm s lam`.
-/

namespace TC0SubExp.Uniform.Side

open Kernel PermList Finset

/-! ## The positions in the order of their numbers -/

section Positions

/-- The binary splitting of a map over a range of even length. -/
@[blueprint "uni:ct-map-range-two-mul"
  (statement := /-- 
    A map over $0,\dots,2n-1$ is the concatenation over $a<n$ of the values at $2a$ and $2a+1$. -/)]
theorem map_range_two_mul {β : Type*} (g : ℕ → β) :
    ∀ n : ℕ, (List.range (2 * n)).map g =
      (List.range n).flatMap fun a => [g (2 * a), g (2 * a + 1)]
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.map_append, List.map_append, map_range_two_mul g n, List.range_succ,
      List.flatMap_append]
    simp

/-- The subset of a list selected by the binary digits of a number. -/
@[blueprint "uni:ct-sub-of"
  (statement := /-- The subset of the elements of a list $l$ selected by the binary digits of
    $a$: the element at index $i$ belongs to it iff the digit $i$ of $a$ is $1$. -/)]
def subOf {α : Type*} [DecidableEq α] (l : List α) (a : ℕ) : Finset α :=
  l.toFinset.filter fun x => a.testBit (l.idxOf x)

@[blueprint "uni:ct-finset-enum-eq"
  (statement := /-- Mathlib's list of the subsets of a duplicate-free list $l$ of length $k$
    is the list of the subsets selected by the numbers $0,\dots,2^k-1$, in this order. -/)]
theorem finsetEnum_eq {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.Nodup →
      FinEnum.Finset.enum l = (List.range (2 ^ l.length)).map (subOf l)
  | [], _ => by simp [FinEnum.Finset.enum, subOf]
  | x :: xs, hl => by
    have hx : x ∉ xs := (List.nodup_cons.1 hl).1
    rw [FinEnum.Finset.enum, finsetEnum_eq xs (List.nodup_cons.1 hl).2, List.length_cons, pow_succ,
      mul_comm, map_range_two_mul]
    simp only [List.bind_eq_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun a _ => ?_
    have h0 : ∀ y ∈ xs, (x :: xs).idxOf y = xs.idxOf y + 1 := fun y hy =>
      List.idxOf_cons_ne _ fun h => hx (h ▸ hy)
    have e1 : subOf (x :: xs) (2 * a) = subOf xs a := by
      ext y
      simp only [subOf, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ⟨rfl | hy, hb⟩
        · simp [List.idxOf_cons_self, Nat.testBit_zero] at hb
        · rw [h0 y hy, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num)] at hb
          exact ⟨hy, hb⟩
      · rintro ⟨hy, hb⟩
        refine ⟨Or.inr hy, ?_⟩
        rw [h0 y hy, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num)]
        exact hb
    have e2 : subOf (x :: xs) (2 * a + 1) = insert x (subOf xs a) := by
      ext y
      simp only [subOf, Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hy, hb⟩
        · exact Or.inl rfl
        · rw [h0 y hy, Nat.testBit_succ, show (2 * a + 1) / 2 = a by omega] at hb
          exact Or.inr ⟨hy, hb⟩
      · rintro (rfl | ⟨hy, hb⟩)
        · refine ⟨Or.inl rfl, ?_⟩
          simp [List.idxOf_cons_self, Nat.testBit_zero]
        · refine ⟨Or.inr hy, ?_⟩
          rw [h0 y hy, Nat.testBit_succ, show (2 * a + 1) / 2 = a by omega]
          exact hb
    rw [e1, e2]

@[blueprint "uni:ct-to-list-of-list-inst-p"
  (statement := /-- 
    The enumeration built from a list is the list without repetitions, for every decision procedure
    of equality. -/)]
theorem toList_ofList_inst' {α : Type*} (inst : DecidableEq α) (xs : List α)
    (h : ∀ x : α, x ∈ xs) : @FinEnum.toList α (@FinEnum.ofList α inst xs h) =
      @List.dedup α inst xs := by
  let := inst
  exact CertFO.toList_ofList xs h

@[blueprint "uni:ct-dedup-inst-p"
  (statement := /-- 
    Removing the repetitions of a list without repetitions changes nothing, for every decision
    procedure of equality. -/)]
theorem dedup_inst' {α : Type*} (inst : DecidableEq α) {l : List α} (h : l.Nodup) :
    @List.dedup α inst l = l := by
  let := inst
  exact h.dedup

@[blueprint "uni:ct-pos-list-eq"
  (statement := /-- The enumeration of the positions $p\subseteq\{0,\dots,D-1\}$ (Mathlib's
    order of the subsets) is the list of the positions of the numbers $0,\dots,2^D-1$:
    $\mathrm{posList}(D)=\mathrm{posListN}(D)$. -/)]
theorem posList_eq_posListN (D : ℕ) : posList D = posListN D := by
  have hfin : FinEnum.toList (Fin D) = List.finRange D := CertFO.enum_fin D
  have hnd : (FinEnum.Finset.enum (FinEnum.toList (Fin D))).Nodup := by
    rw [hfin, finsetEnum_eq _ (List.nodup_finRange D)]
    refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range
    have ha' := List.mem_range.1 ha
    have hb' := List.mem_range.1 hb
    rw [List.length_finRange] at ha' hb'
    refine posOf_inj ha' hb' ?_
    ext t
    have := congrArg (t ∈ ·) h
    simpa [subOf, posOf] using this
  obtain ⟨inst, h1⟩ : ∃ inst : DecidableEq (Pos D), posList D =
      @List.dedup _ inst (FinEnum.Finset.enum (FinEnum.toList (Fin D))) :=
    ⟨_, toList_ofList_inst' _ _ _⟩
  rw [h1, dedup_inst' inst hnd, hfin, finsetEnum_eq _ (List.nodup_finRange D), List.length_finRange,
    posListN]
  refine List.map_congr_left fun a _ => ?_
  ext t
  simp [subOf, posOf]

end Positions

/-! ## Signs of permutations from index lists -/

section Signs

@[blueprint "uni:ct-sign-l"
  (statement := /-- The sign of an index list $l=(l_0,\dots,l_{n-1})$: the product over the
    pairs $b<a<n$ of $-1$ if $l_a\le l_b$ and $1$ otherwise (the parity of the inversions). -/)]
def signL (l : List ℕ) : ℤ :=
  ((List.range l.length).flatMap fun a =>
    (List.range a).map fun b => if l.getD a 0 ≤ l.getD b 0 then (-1 : ℤ) else 1).prod

@[blueprint "uni:ct-sign-eq-sign-aux"
  (statement := /-- On $\{0,\dots,n-1\}$ the sign of a permutation is the product over the
    pairs $b<a$ of the signs of the pairs (Mathlib's `signAux`). -/)]
theorem sign_eq_signAux {n : ℕ} (f : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign f = Equiv.Perm.signAux f := by
  induction f using Equiv.Perm.swap_induction_on with
  | one => rw [Equiv.Perm.sign_one, Equiv.Perm.signAux_one]
  | swap_mul f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, ih, Equiv.Perm.sign_swap hxy,
      Equiv.Perm.signAux_swap hxy]

@[blueprint "uni:ct-sign-aux-eq-sign-l"
  (statement := /-- The sign of a permutation $f$ of $\{0,\dots,n-1\}$ is the sign of its index
    list $(f(0),\dots,f(n-1))$. -/)]
theorem signAux_eq_signL {n : ℕ} (f : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.signAux f : ℤˣ) : ℤ) = signL ((List.finRange n).map fun a => (f a : ℕ)) := by
  set l := (List.finRange n).map fun a => (f a : ℕ) with hl
  have hg : ∀ a : Fin n, l.getD a 0 = f a := fun a => by
    simp [hl, List.getD_eq_getElem?_getD]
  have hlen : l.length = n := by simp [hl]
  rw [Equiv.Perm.signAux, Units.coe_prod]
  have h1 : ∀ x ∈ Equiv.Perm.finPairsLT n,
      (((if f x.1 ≤ f x.2 then -1 else 1 : ℤˣ)) : ℤ) =
        if l.getD x.1 0 ≤ l.getD x.2 0 then -1 else 1 := by
    intro x _
    rw [hg, hg]
    by_cases h : f x.1 ≤ f x.2
    · simp [h, Fin.le_iff_val_le_val.1 h]
    · have h' : ¬ (f x.1 : ℕ) ≤ f x.2 := fun h' => h (Fin.le_iff_val_le_val.2 h')
      simp [h, h']
  have h2 : ∀ a : Fin n, ∏ b ∈ (range a).attachFin (fun _ hm => (mem_range.1 hm).trans a.2),
      (if l.getD a 0 ≤ l.getD (b : ℕ) 0 then (-1 : ℤ) else 1) =
      ∏ b ∈ range a, (if l.getD a 0 ≤ l.getD b 0 then (-1 : ℤ) else 1) := fun a => by
    conv_rhs => rw [← Finset.map_valEmbedding_attachFin
      (fun _ hm => (mem_range.1 hm).trans a.2)]
    rw [Finset.prod_map]
    rfl
  rw [Finset.prod_congr rfl h1, Equiv.Perm.finPairsLT, Finset.prod_sigma,
    Finset.prod_congr rfl fun a _ => h2 a,
    Fin.prod_univ_eq_prod_range (fun a => ∏ b ∈ range a,
      (if l.getD a 0 ≤ l.getD b 0 then (-1 : ℤ) else 1)),
    signL, List.flatMap_def, List.prod_flatten, List.map_map, hlen]
  rfl

end Signs


/-! ## Permutations of the positions as index lists -/

section PermIdx

@[blueprint "uni:ct-pos-equiv"
  (statement := /-- The numbering of the positions: $a\mapsto p_a$ is a bijection
    $\{0,\dots,2^D-1\}\to\{0,1\}^D$. -/)]
noncomputable def posEquiv (D : ℕ) : Fin (2 ^ D) ≃ Pos D :=
  Equiv.ofBijective (fun k => posOf D k) ⟨fun a b h => Fin.ext (posOf_inj a.2 b.2 h),
    fun p => ⟨⟨posIdx D p, (posIdx_spec D p).1⟩, (posIdx_spec D p).2⟩⟩

@[blueprint "uni:ct-pos-idx-pos-of"
  (statement := /-- The number of the position $p_a$ is $a$, for $a<2^D$. -/)]
theorem posIdx_posOf {D a : ℕ} (ha : a < 2 ^ D) : posIdx D (posOf D a) = a :=
  posOf_inj (posIdx_spec D _).1 ha (posIdx_spec D _).2

@[blueprint "uni:ct-pos-equiv-symm-val"
  (statement := /-- The inverse of the numbering of the positions is the number of a position. -/)]
theorem posEquiv_symm_val (D : ℕ) (p : Pos D) : ((posEquiv D).symm p : ℕ) = posIdx D p := by
  have h : (posEquiv D).symm p = ⟨posIdx D p, (posIdx_spec D p).1⟩ := by
    rw [Equiv.symm_apply_eq]
    exact (posIdx_spec D p).2.symm
  rw [h]

@[blueprint "uni:ct-sign-eq-sign-l-perm-idx"
  (statement := /-- \textbf{Signs from index lists.} The sign of a permutation $\pi$ of the
    positions is the sign of its index list: $\operatorname{sgn}\pi=\mathrm{signL}(\pi_L)$,
    $\pi_L=\mathrm{permIdx}(D,\pi)$. -/)]
theorem sign_eq_signL {D : ℕ} (π : Equiv.Perm (Pos D)) :
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) = signL (permIdx D π) := by
  rw [← Equiv.Perm.sign_symm_trans_trans π (posEquiv D).symm, sign_eq_signAux,
    signAux_eq_signL, permIdx, ← CertFO.map_finRange_val]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Equiv.symm_symm, Equiv.coe_trans, Function.comp_apply, posEquiv_symm_val]
  rfl

@[blueprint "uni:ct-anti-l"
  (statement := /-- The index list $(N-1,N-2,\dots,0)$ of the reversal of $N$ numbers. -/)]
def antiL (N : ℕ) : List ℕ := (List.range N).map fun a => N - 1 - a

@[blueprint "uni:ct-perm-idx-swap-univ"
  (statement := /-- The index list of the antipodal map $p\mapsto\bar p$ of the positions is
    the reversal: $p_a\mapsto p_{2^D-1-a}$. -/)]
theorem permIdx_swapPerm_univ (D : ℕ) :
    permIdx D (swapPerm (Finset.univ : Pos D)) = antiL (2 ^ D) := by
  rw [permIdx, antiL]
  refine List.map_congr_left fun a ha => ?_
  have ha' := List.mem_range.1 ha
  have e : swapPerm (Finset.univ : Pos D) (posOf D a) = posOf D (2 ^ D - 1 - a) := by
    ext t
    have h := Nat.testBit_two_pow_sub_succ ha' t
    rw [show 2 ^ D - (a + 1) = 2 ^ D - 1 - a by omega] at h
    simp only [swapPerm, Function.Involutive.coe_toPerm, posOf, Finset.mem_symmDiff,
      Finset.mem_filter, Finset.mem_univ, true_and, not_true_eq_false, and_false,
      false_or, h]
    cases a.testBit t <;> simp [t.2]
  rw [e, posIdx_posOf (by omega)]

@[blueprint "uni:ct-orbit-sign-eq"
  (statement := /-- The sign of an orbit is the sign of the reversal of $2^{d_\omega}$
    numbers. -/)]
theorem orbitSign_eq {U V E : Type*} {G : TC0SubExp.Atlas.Bigraph U V E} {d L : ℕ}
    (A : TC0SubExp.Atlas.Atlas G d L) (ω : A.Orbit) :
    A.orbitSign ω = signL (antiL (2 ^ A.orbitDim ω)) := by
  rw [TC0SubExp.Atlas.Atlas.orbitSign, sign_eq_signL, permIdx_swapPerm_univ]

end PermIdx

/-! ## The adapted permutation as a stable sort on numbers -/

section Adapted

@[blueprint "uni:ct-sort-key-l"
  (statement := /-- The numbers $0,\dots,N-1$ sorted stably by a Boolean key: first those of
    key $0$, then those of key $1$, each in increasing order. -/)]
def sortKeyL (N : ℕ) (key : ℕ → Bool) : List ℕ :=
  (List.range N).filter (fun a => !key a) ++ (List.range N).filter key

@[blueprint "uni:ct-dest-key"
  (statement := /-- The destination of the row of number $a$ in direction $s$ for crossing rows
    given by a list of truth values: the other side if $a$ is crossing, its own side
    otherwise. -/)]
def destKey (s : ℕ) (Cs : List Bool) (a : ℕ) : Bool :=
  if Cs.getD a false then !a.testBit s else a.testBit s

@[blueprint "uni:ct-adapted-perm-l"
  (statement := /-- \textbf{The adapted permutation on numbers.} The index list of $N$ numbers
    sending the $k$-th number in the stable sort by the digit $s$ to the $k$-th number in the
    stable sort by the destinations (crossing rows given by the list $C_s$). -/)]
def adaptedPermL (N s : ℕ) (Cs : List Bool) : List ℕ :=
  (List.range N).map fun a =>
    (sortKeyL N (destKey s Cs)).getD ((sortKeyL N fun b => b.testBit s).idxOf a) 0

@[blueprint "uni:ct-sort-by-key-eq-sort-key-l"
  (statement := /-- 
    The stable sort of the positions by a key is the image of the stable sort of their numbers by
    the key read on numbers. -/)]
theorem sortByKey_eq_sortKeyL {D : ℕ} (key : Pos D → Bool) (k : ℕ → Bool)
    (hk : ∀ a < 2 ^ D, key (posOf D a) = k a) :
    sortByKey key = (sortKeyL (2 ^ D) k).map (posOf D) := by
  rw [sortByKey, posList_eq_posListN, posListN, sortKeyL, List.map_append, List.filter_map,
    List.filter_map]
  congr 2 <;> refine List.filter_congr fun a ha => ?_ <;> simp [hk a (List.mem_range.1 ha)]

@[blueprint "uni:ct-mem-sort-key-l"
  (statement := /-- The stable sort of $0,\dots,N-1$ contains exactly these numbers. -/)]
theorem mem_sortKeyL {N a : ℕ} {k : ℕ → Bool} : a ∈ sortKeyL N k ↔ a < N := by
  simp only [sortKeyL, List.mem_append, List.mem_filter, List.mem_range]
  cases k a <;> simp

@[blueprint "uni:ct-length-sort-key-l"
  (statement := /-- The stable sort of $0,\dots,N-1$ has $N$ entries. -/)]
theorem length_sortKeyL (N : ℕ) (k : ℕ → Bool) : (sortKeyL N k).length = N := by
  have := (List.filter_append_perm (fun a => !k a) (List.range N)).length_eq
  simpa [sortKeyL] using this

@[blueprint "uni:ct-idx-of-map-pos-of"
  (statement := /-- 
    The index of $p_a$ in the image of a list of numbers below $2^D$ is the index of $a$ in the
    list. -/)]
theorem idxOf_map_posOf {D : ℕ} :
    ∀ {l : List ℕ}, (∀ b ∈ l, b < 2 ^ D) → ∀ {a : ℕ}, a < 2 ^ D →
      (l.map (posOf D)).idxOf (posOf D a) = l.idxOf a
  | [], _, _, _ => rfl
  | b :: l, hl, a, ha => by
    by_cases h : b = a
    · subst h
      simp [List.idxOf_cons_self]
    · have h' : posOf D b ≠ posOf D a := fun e => h (posOf_inj (hl b (by simp)) ha e)
      rw [List.map_cons, List.idxOf_cons_ne _ h', List.idxOf_cons_ne _ h,
        idxOf_map_posOf (fun b hb => hl b (by simp [hb])) ha]

@[blueprint "uni:ct-adapted-perm-l-eq"
  (statement := /-- \textbf{The adapted permutation is computed on numbers.} For every $D$, every
    direction $s$ and every set $C$ of crossing rows:
    $\mathrm{adaptedPermL}(2^D,s,(\,[p_a\in C]\,)_a)=\mathrm{permIdx}(D,
    \mathrm{adaptedPerm}(D,s,C))$. -/)]
theorem adaptedPermL_eq (D : ℕ) (s : Fin D) (C : Finset (Pos D)) :
    adaptedPermL (2 ^ D) s (posLabels D fun p => decide (p ∈ C)) =
      permIdx D (adaptedPerm D s C) := by
  set Cs := posLabels D fun p => decide (p ∈ C) with hCs
  have hS := sortByKey_eq_sortKeyL (side s) (fun b => b.testBit s) (fun a _ => side_posOf s a)
  have hT := sortByKey_eq_sortKeyL (destSide s C) (destKey s Cs) fun a ha => by
    simp only [destSide, destKey, hCs]
    rw [getD_posLabels D _ ha, side_posOf]
    simp
  set S := sortKeyL (2 ^ D) fun b => b.testBit s
  set T := sortKeyL (2 ^ D) (destKey s Cs)
  have hSl : S.length = 2 ^ D := length_sortKeyL _ _
  have hTl : T.length = 2 ^ D := length_sortKeyL _ _
  have hlen : (sortByKey (side s)).length = 2 ^ D := by rw [hS, List.length_map, hSl]
  rw [adaptedPermL, permIdx]
  refine List.map_congr_left fun a ha => ?_
  have ha' := List.mem_range.1 ha
  have hi : S.idxOf a < 2 ^ D := hSl ▸ List.idxOf_lt_length_iff.2 (mem_sortKeyL.2 ha')
  have hsi : (sortByKey (side s)).idxOf (posOf D a) = S.idxOf a := by
    rw [hS, idxOf_map_posOf (fun b hb => mem_sortKeyL.1 hb) ha']
  have hb : (sortByKey (side s)).idxOf (posOf D a) < (sortByKey (destSide s C)).length := by
    rw [hsi, length_sortByKey, ← length_sortByKey (side s), hlen]
    exact hi
  have e : adaptedPerm D s C (posOf D a) =
      (sortByKey (destSide s C)).getD ((sortByKey (side s)).idxOf (posOf D a)) ∅ := by
    rw [List.getD_eq_getElem _ _ hb]
    rfl
  have hTi' : S.idxOf a < T.length := by rw [hTl]; exact hi
  have hTi : T[S.idxOf a] < 2 ^ D := mem_sortKeyL.1 (List.getElem_mem _)
  rw [e, hsi, hT, List.getD_eq_getElem _ _ (by simpa using hTi'),
    List.getD_eq_getElem _ _ (by simpa using hTi'), List.getElem_map, posIdx_posOf hTi]

end Adapted


/-! ## Layout views along an erasure of the variables -/

section LayoutView

open CertFO Certified

variable {X : Type*} [FinEnum X] [DecidableEq X] {L : ℕ}

@[blueprint "uni:ct-layout-is"
  (statement := /-- A layout view $(L',\mathbf b)$ is the view of a layout
    $\mathrm{blk}:X\to[L]$ \emph{along the erasure} $\theta:X\to\mathbb N$ if $L'=L$, $\theta$
    numbers the enumeration of $X$ by $0,\dots,n-1$ in its order, and $b_{\theta(x)}$ is the
    block of $x$ for every variable $x$. -/)]
def LayoutIs (blk : X → Fin L) (θ : X → ℕ) (ℓ : LView) : Prop :=
  ℓ.1 = L ∧ (enum X).map θ = List.range ℓ.2.length ∧ ∀ x, ℓ.2.getD (θ x) 0 = blk x

variable {blk : X → Fin L} {θ : X → ℕ} {ℓ : LView}

omit [DecidableEq X] in
@[blueprint "uni:ct-layout-is-inj"
  (statement := /-- The erasure of a layout view is injective. -/)]
theorem LayoutIs.inj (h : LayoutIs blk θ ℓ) {x y : X} (hxy : θ x = θ y) : x = y :=
  List.inj_on_of_nodup_map (h.2.1 ▸ List.nodup_range) (mem_enum x) (mem_enum y) hxy

omit [DecidableEq X] in
@[blueprint "uni:ct-layout-is-lt"
  (statement := /-- The erasure of a layout view takes values below the number of
    variables. -/)]
theorem LayoutIs.lt (h : LayoutIs blk θ ℓ) (x : X) : θ x < ℓ.2.length := by
  have hx : θ x ∈ (enum X).map θ := List.mem_map_of_mem (mem_enum x)
  rw [h.2.1] at hx
  exact List.mem_range.1 hx

omit [DecidableEq X] in
@[blueprint "uni:ct-layout-is-block-vars"
  (statement := /-- The erased variables of the block $j$ are the variables of the block $j$ of
    the view, in the same (increasing) order. -/)]
theorem LayoutIs.map_blockVars (h : LayoutIs blk θ ℓ) (j : Fin L) :
    (Layout.blockVars blk j).map θ = ℓ.blockVarsN j := by
  rw [Layout.blockVars, LView.blockVarsN, ← h.2.1, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp_apply, h.2.2 x, Fin.val_inj]

@[blueprint "uni:ct-layout-is-blk"
  (statement := /-- A well-formed layout view is the view of its own layout along the values of
    $\{0,\dots,n-1\}$. -/)]
theorem layoutIs_blk (ℓ : LView) (h : ℓ.OK) : LayoutIs (ℓ.blk h) Fin.val ℓ := by
  refine ⟨rfl, by rw [enum_fin, map_val_finRange], fun x => ?_⟩
  simp [LView.blk, List.getD_eq_getElem?_getD]

@[blueprint "uni:ct-term-is-at"
  (statement := /-- The term $i$ of a representation $F$ in a layout $\mathrm{blk}:X\to[L]$
    \emph{has the view} $(u,(\mathbf f_j)_j)$ \emph{read through the layout view}
    $(L,\mathbf b)$ if $u_i=u$ and, for every block $j<L$, the list $\mathbf f_j$ has
    $2^{|X_j|}$ entries and $f_{ij}(x|_{X_j})$ is the entry of $\mathbf f_j$ at the values
    $x(X_j)$ of the variables of the block. For $X=\{0,\dots,n-1\}$ and the layout of the view it
    is the predicate `uni:viewops-term-is`. -/)]
def TermIsAt (blk : X → Fin L) (ℓ : LView) {ι : Type*} (F : BlockProduct blk ι) (i : ι)
    (a : ℤ × List (List ℤ)) : Prop :=
  F.coeff i = a.1 ∧ ∀ j : Fin L, (a.2.getD j []).length = 2 ^ (ℓ.blockVarsN j).length ∧
    ∀ σ : X → Bool, F.tab i j (Layout.restr blk j σ) =
      tabFun (ℓ.blockVarsN j).length (a.2.getD j []) ((Layout.blockVars blk j).map σ)

@[blueprint "uni:ct-term-is-iff"
  (statement := /-- For the variables $\{0,\dots,n-1\}$ in the layout of a well-formed view,
    the two predicates coincide. -/)]
theorem termIs_iff_termIsAt (ℓ : LView) (h : ℓ.OK) {ι : Type*} (F : BlockProduct (ℓ.blk h) ι)
    (i : ι) (a : ℤ × List (List ℤ)) : TermIs ℓ h F i a ↔ TermIsAt (ℓ.blk h) ℓ F i a := Iff.rfl

@[blueprint "uni:ct-img-tab-expr-term-is-at"
  (statement := /-- If the term $i$ has the view $(u,(\mathbf f_j)_j)$ through a layout view
    along $\theta$, the first-order form of $\mathrm{Tab}_{f_{ij}}(X_j)$ erased along $\theta$
    is the table term on the variables of the block $j$ of the view with the list
    $\mathbf f_j$. -/)]
theorem img_tabExpr_termIsAt (hL : LayoutIs blk θ ℓ) {ι : Type*} {F : BlockProduct blk ι}
    {i : ι} {a : ℤ × List (List ℤ)} (hF : TermIsAt blk ℓ F i a) (j : Fin L) :
    (ofExpr (F.tabExpr i j)).map θ = .tab (ℓ.blockVarsN j) (a.2.getD j []) := by
  have hlen : (Layout.blockVars blk j).length = (ℓ.blockVarsN j).length := by
    rw [← hL.map_blockVars j, List.length_map]
  rw [BlockProduct.tabExpr, img_tabOf_map θ
    (show (Layout.blockVars blk j).Nodup from (nodup_enum X).filter _)
    (by rw [hlen]; exact (hF.2 j).1) fun σ => by rw [hlen]; exact (hF.2 j).2 σ,
    hL.map_blockVars]

@[blueprint "uni:ct-img-term-expr-term-is-at"
  (statement := /-- If the term $i$ has the view $a$ through a layout view along $\theta$, the
    first-order form of its expression erased along $\theta$ is the expression of the term
    $a$. -/)]
theorem img_termExpr_termIsAt (hL : LayoutIs blk θ ℓ) {ι : Type*} {F : BlockProduct blk ι}
    {i : ι} {a : ℤ × List (List ℤ)} (hF : TermIsAt blk ℓ F i a) :
    (ofExpr (F.termExpr i)).map θ = termOf ℓ a := by
  have hL1 := hL.1
  simp only [BlockProduct.termExpr, termOf, ofExpr, ofExprList_eq_map, FExpr.map,
    FExpr.mapList_eq_map, List.map_map, hF.1]
  congr 2
  rw [hL1, ← map_finRange_val L (fun j => FExpr.tab (ℓ.blockVarsN j) (a.2.getD j []))]
  exact List.map_congr_left fun j _ => img_tabExpr_termIsAt hL hF j

@[blueprint "uni:ct-img-to-expr-term-is-at"
  (statement := /-- If every term $i$ of $F$ has the view $v(i)$ through a layout view along
    $\theta$, the first-order form of $[\![F]\!]$ erased along $\theta$ is the expression of the
    view $(v(i))_i$ in the enumeration of the terms. -/)]
theorem img_toExpr_termIsAt (hL : LayoutIs blk θ ℓ) {ι : Type*} [Fintype ι] [FinEnum ι]
    {F : BlockProduct blk ι} {v : ι → ℤ × List (List ℤ)} (hF : ∀ i, TermIsAt blk ℓ F i (v i)) :
    (ofExpr F.toExpr).map θ = toF ℓ ((enum ι).map v) := by
  simp only [BlockProduct.toExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map, toF]
  congr 1
  exact List.map_congr_left fun i _ => img_termExpr_termIsAt hL (hF i)

/-! ### Tables of functions of a full assignment -/

@[blueprint "uni:ct-fill-asg"
  (statement := /-- The full assignment of the variables $0,\dots,n-1$ that is $b_k$ at the
    $k$-th variable of the list $\mathbf v$ and $0$ elsewhere. -/)]
def fillAsg (n : ℕ) (bv : List ℕ) (b : List Bool) : List Bool :=
  (List.range n).map fun v => (bv.zip b).any fun p => decide (p.1 = v) && p.2

@[blueprint "uni:ct-block-vals-f"
  (statement := /-- The list of the values of a function $f$ of full assignments on the
    assignments of the block $j$ of a layout view (the other variables $0$), in the order of the
    enumeration of the assignments: $\min(\mathit{pad},2^{|X_j|})$ entries. -/)]
def blockValsF (pad : ℕ) (ℓ : LView) (j : ℕ) (f : List Bool → ℤ) : List ℤ :=
  (List.range (min pad (2 ^ (ℓ.blockVarsN j).length))).map fun m =>
    f (fillAsg ℓ.2.length (ℓ.blockVarsN j) (Cert.asgIdx (ℓ.blockVarsN j).length m))

@[blueprint "uni:ct-asg-is"
  (statement := /-- A list $\xi_F$ of truth values \emph{represents} an assignment $\xi$ of $X$
    along $\theta$ if $\xi_F$ has the value $\xi(x)$ at the place $\theta(x)$. -/)]
def AsgIs (θ : X → ℕ) (ξf : List Bool) (ξ : X → Bool) : Prop := ∀ x, ξf.getD (θ x) false = ξ x

@[blueprint "uni:ct-tab-fun-tabulate-p"
  (statement := /-- 
    The table function of the tabulation of $f$ at an assignment of $q$ variables is the value of
    $f$. -/)]
theorem tabFun_tabulate' {q : ℕ} (f : List Bool → ℤ) {b : List Bool} (hb : b.length = q) :
    tabFun q ((Cert.assignments q).map f) b = f b := by
  have hlen : (Cert.assignments q).length = 2 ^ q := Cert.EncSize.length_assignments q
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Cert.mem_assignments.2 hb)
  rw [tabFun_getElem hk, List.take_of_length_le (by simp [hlen]), List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

omit [DecidableEq X] in
@[blueprint "uni:ct-term-is-at-tab"
  (statement := /-- \textbf{Tables of functions of full assignments.} Let $(L,\mathbf b)$ be the
    view of a layout along $\theta$, $j<L$, $2^{|X_j|}\le\mathit{pad}$, and let $f$ compute a
    function $G$ of the assignments of $X$ on every list that represents the assignment. Then
    $\mathrm{blockValsF}$ has $2^{|X_j|}$ entries and its table function at $x(X_j)$ is $G$ at
    the assignment that is $x$ on the block $j$ and $0$ elsewhere. -/)]
theorem blockValsF_spec (hL : LayoutIs blk θ ℓ) {pad : ℕ} (j : Fin L)
    (hp : 2 ^ (ℓ.blockVarsN j).length ≤ pad) (f : List Bool → ℤ) (G : (X → Bool) → ℤ)
    (hfG : ∀ ξf ξ, AsgIs θ ξf ξ → f ξf = G ξ) :
    (blockValsF pad ℓ j f).length = 2 ^ (ℓ.blockVarsN j).length ∧
    ∀ σ : X → Bool, G (Layout.extend blk j (Layout.restr blk j σ)) =
      tabFun (ℓ.blockVarsN j).length (blockValsF pad ℓ j f) ((Layout.blockVars blk j).map σ) := by
  have hv : blockValsF pad ℓ j f = (Cert.assignments (ℓ.blockVarsN j).length).map
      fun b => f (fillAsg ℓ.2.length (ℓ.blockVarsN j) b) := by
    rw [blockValsF, min_eq_right hp, Cert.assignments_eq_map, List.map_map]
    rfl
  refine ⟨by rw [hv, List.length_map, Cert.EncSize.length_assignments], fun σ => ?_⟩
  have hlen : ((Layout.blockVars blk j).map σ).length = (ℓ.blockVarsN j).length := by
    rw [← hL.map_blockVars j, List.length_map, List.length_map]
  rw [hv, tabFun_tabulate' _ hlen]
  refine (hfG _ _ fun x => ?_).symm
  rw [fillAsg, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (hL.lt x), Option.map_some, Option.getD_some, ← hL.map_blockVars j,
    List.zip_map', List.any_map]
  simp only [Layout.extend, Layout.restr]
  by_cases hx : blk x = j
  · simp only [hx, ↓reduceDIte]
    cases hσ : σ x
    · rw [List.any_eq_false]
      intro y hy
      by_cases hyx : θ y = θ x
      · rw [hL.inj hyx]
        simp [hσ]
      · simp [hyx]
    · rw [List.any_eq_true]
      exact ⟨x, (Layout.mem_blockVars blk j x).2 hx, by simp [hσ]⟩
  · simp only [hx, ↓reduceDIte]
    rw [List.any_eq_false]
    intro y hy
    have hyx : θ y ≠ θ x := fun e => hx (hL.inj e ▸ (Layout.mem_blockVars blk j y).1 hy)
    simp [hyx]

end LayoutView


/-! ## The network and the atlas as data -/

section NetData

open CertFO Certified

variable {nU nV nE d L : ℕ}

@[blueprint "uni:ct-bit-num"
  (statement := /-- The numbering of the endpoint bits of the wires $\{0,\dots,n_E-1\}$:
    $x_e\mapsto e$, $y_e\mapsto n_E+e$. It numbers the enumeration of the endpoint bits by
    $0,\dots,2n_E-1$. -/)]
def bitNum (nE : ℕ) : Fin nE ⊕ Fin nE → ℕ := Sum.elim Fin.val fun e => nE + e

@[blueprint "uni:ct-phys-l-view"
  (statement := /-- The layout view of the physical blocks of the direction $s$, from the view
    of the network (sources and targets of the wires) and the words of the vertices as lists
    of letters: $L$ blocks, the bit $x_e$ in the block of the letter $s$ of the word of the
    source of $e$, the bit $y_e$ in the block of the letter $s$ of the word of its target. -/)]
def physLView (L s : ℕ) (w : NetView) (lu lv : List (List ℕ)) : LView :=
  (L, (List.range w.1.length).map (fun e => (lu.getD (w.1.getD e 0) []).getD s 0) ++
    (List.range w.1.length).map (fun e => (lv.getD (w.2.1.getD e 0) []).getD s 0))

@[blueprint "uni:ct-get-d-map-fin-range"
  (statement := /-- The entry $k<n$ of a map over $\{0,\dots,n-1\}$ is the value at $k$. -/)]
theorem getD_map_finRange {β : Type*} {n k : ℕ} (f : Fin n → β) (dflt : β) (hk : k < n) :
    ((List.finRange n).map f).getD k dflt = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

@[blueprint "uni:ct-words-is"
  (statement := /-- The lists of letters of the words of the vertices of $U$ (or $V$) are those
    of a labelling. -/)]
def WordsIs {n : ℕ} (lab : Fin n → Fin d → Fin L) (lw : List (List ℕ)) : Prop :=
  lw = (List.finRange n).map fun u => List.ofFn fun t => (lab u t : ℕ)

@[blueprint "uni:ct-words-is-get-d"
  (statement := /-- The letter $t$ of the word of $u$ is read from the lists of letters. -/)]
theorem WordsIs.getD {n : ℕ} {lab : Fin n → Fin d → Fin L} {lw : List (List ℕ)}
    (h : WordsIs lab lw) (u : Fin n) (t : Fin d) : (lw.getD u []).getD t 0 = lab u t := by
  rw [h, getD_map_finRange _ _ u.2]
  simp [List.getD_eq_getElem?_getD]

@[blueprint "uni:ct-layout-is-phys"
  (statement := /-- \textbf{The layout view of the physical blocks.} For a network over
    $\{0,\dots,n_U-1\}$, $\{0,\dots,n_V-1\}$, $\{0,\dots,n_E-1\}$ with its view and the words of
    an atlas as lists: $\mathrm{physLView}$ is the view of the layout of the physical blocks of
    the direction $s$ along the numbering of the endpoint bits. -/)]
theorem layoutIs_physLView (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)) {w : NetView}
    (hw : NetIs N w) (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) (s : Fin d) :
    LayoutIs (A.physLayout s) (bitNum nE) (physLView L s w lu lv) := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  refine ⟨rfl, ?_, fun x => ?_⟩
  · simp only [physLView, List.length_append, List.length_map, List.length_range, hn]
    rw [enum_sum, enum_fin, List.map_append, List.map_map, List.map_map, List.range_add]
    congr 1
    · exact map_val_finRange nE
    · rw [← map_finRange_val nE (fun e => nE + e)]
      rfl
  · rcases x with e | e
    · simp only [physLView, bitNum, Sum.elim_inl]
      rw [List.getD_append _ _ _ _ (by simp [hn]), List.getD_eq_getElem _ _ (by simp [hn]),
        List.getElem_map, List.getElem_range, ← hw.1, getD_map_finRange _ _ e.2]
      exact hlu.getD (N.src e) s
    · simp only [physLView, bitNum, Sum.elim_inr]
      rw [List.getD_append_right _ _ _ _ (by simp [hn]), List.getD_eq_getElem _ _ (by simp [hn]),
        List.getElem_map, List.getElem_range]
      simp only [List.length_map, List.length_range, hn, Nat.add_sub_cancel_left]
      rw [← hw.2.1, getD_map_finRange _ _ e.2]
      exact hlv.getD (N.tgt e) s

@[blueprint "uni:ct-list-prod-range-eq-fin"
  (statement := /-- 
    A product of a list over $0,\dots,n-1$ is the product over $\mathrm{Fin}\,n$. -/)]
theorem list_prod_range_eq_fin (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i :=
  (Fin.prod_univ_eq_prod_range f n).symm

@[blueprint "uni:ct-asg-is-inl"
  (statement := /-- A list that represents $\xi$ has the value $x_e$ at the place $e$. -/)]
theorem asgIs_inl {ξf : List Bool} {ξ : Fin nE ⊕ Fin nE → Bool} (h : AsgIs (bitNum nE) ξf ξ)
    (e : Fin nE) : ξf.getD e false = TC0SubExp.endU ξ e := h (.inl e)

@[blueprint "uni:ct-asg-is-inr"
  (statement := /-- A list that represents $\xi$ has the value $y_e$ at the place $n_E+e$. -/)]
theorem asgIs_inr {ξf : List Bool} {ξ : Fin nE ⊕ Fin nE → Bool} (h : AsgIs (bitNum nE) ξf ξ)
    (e : Fin nE) : ξf.getD (nE + e) false = TC0SubExp.endV ξ e := h (.inr e)

/-! ### The local predicates of a block -/

@[blueprint "uni:ct-phi-u-f"
  (statement := /-- The product of the local predicates of the vertices $u$ whose word has the
    letter $g$ in the direction $s$, at a full assignment $\xi_F$, from the view of the
    network. -/)]
def phiUF (w : NetView) (lu : List (List ℕ)) (s g : ℕ) (ξf : List Bool) : ℤ :=
  ((List.range lu.length).map fun u => if (lu.getD u []).getD s 0 = g then
    tabAt (wiresAt w.1 u).length (w.2.2.1.getD u [])
      ((wiresAt w.1 u).map fun e => ξf.getD e false) else 1).prod

@[blueprint "uni:ct-phi-v-f"
  (statement := /-- The same for the vertices $v$ (the bits $y_e$ at the places $n_E+e$). -/)]
def phiVF (w : NetView) (lv : List (List ℕ)) (s g : ℕ) (ξf : List Bool) : ℤ :=
  ((List.range lv.length).map fun v => if (lv.getD v []).getD s 0 = g then
    tabAt (wiresAt w.2.1 v).length (w.2.2.2.getD v [])
      ((wiresAt w.2.1 v).map fun e => ξf.getD (w.1.length + e) false) else 1).prod

@[blueprint "uni:ct-vars-u-map-eq"
  (statement := /-- 
    The values of the bits at a vertex $u$ under $\xi$ are read from a list that represents $\xi$ at
    the wires of $u$. -/)]
theorem varsU_map_eq (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)) {w : NetView}
    (hw : NetIs N w) {ξf : List Bool} {ξ : Fin nE ⊕ Fin nE → Bool}
    (hξ : AsgIs (bitNum nE) ξf ξ) (u : Fin nU) :
    (N.varsU u).map ξ = (wiresAt w.1 u).map fun e => ξf.getD e false := by
  have hξ' : ξ = fun x => ξf.getD (Sum.elim id (fun e => nE + e) (sumVal x)) false := by
    funext x
    rw [← hξ x]
    rcases x with e | e <;> rfl
  rw [hξ', show (fun x => ξf.getD (Sum.elim id (fun e => nE + e) (sumVal x)) false) =
    (fun y => ξf.getD (Sum.elim id (fun e => nE + e) y) false) ∘ sumVal from rfl,
    ← List.map_map, map_varsU N hw.1 u, List.map_map]
  rfl

@[blueprint "uni:ct-vars-v-map-eq"
  (statement := /-- 
    The values of the bits at a vertex $v$ under $\xi$ are read from a list that represents $\xi$ at
    the places $n_E+e$ of the wires of $v$. -/)]
theorem varsV_map_eq (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)) {w : NetView}
    (hw : NetIs N w) {ξf : List Bool} {ξ : Fin nE ⊕ Fin nE → Bool}
    (hξ : AsgIs (bitNum nE) ξf ξ) (v : Fin nV) :
    (N.varsV v).map ξ = (wiresAt w.2.1 v).map fun e => ξf.getD (w.1.length + e) false := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  have hξ' : ξ = fun x => ξf.getD (Sum.elim id (fun e => nE + e) (sumVal x)) false := by
    funext x
    rw [← hξ x]
    rcases x with e | e <;> rfl
  rw [hξ', show (fun x => ξf.getD (Sum.elim id (fun e => nE + e) (sumVal x)) false) =
    (fun y => ξf.getD (Sum.elim id (fun e => nE + e) y) false) ∘ sumVal from rfl,
    ← List.map_map, map_varsV N hw.2.1 v, List.map_map, hn]
  rfl

@[blueprint "uni:ct-block-phi-eq"
  (statement := /-- The local predicates of a physical block are computed from the view of the
    network: $\Phi_{s,g}=\mathrm{phiUF}\cdot\mathrm{phiVF}$ at every full assignment that
    represents the assignment. -/)]
theorem blockPhi_eq (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)) {w : NetView}
    (hw : NetIs N w) (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) (s : Fin d) (g : Fin L)
    {ξf : List Bool} {ξ : Fin nE ⊕ Fin nE → Bool} (hξ : AsgIs (bitNum nE) ξf ξ) :
    N.blockPhi A s g (TC0SubExp.endU ξ) (TC0SubExp.endV ξ) =
      phiUF w lu s g ξf * phiVF w lv s g ξf := by
  rw [TC0SubExp.Network.blockPhi, Finset.prod_filter, Finset.prod_filter]
  congr 1
  · have hl : lu.length = nU := by rw [hlu]; simp
    rw [phiUF, hl]
    rw [list_prod_range_eq_fin]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [hlu.getD u s]
    by_cases hg : A.labU u s = g
    · have hv := (hw.2.2.1 u).1
      simp only [hg, ite_true]
      rw [(hw.2.2.1 u).2 ξ, varsU_map_eq N hw hξ u,
        tabAt_eq hv (by simp)]
    · have h1 : ¬ ((A.labU u s : ℕ)) = g := fun h => hg (Fin.ext h)
      simp only [hg, h1, ite_false]
  · have hl : lv.length = nV := by rw [hlv]; simp
    rw [phiVF, hl]
    rw [list_prod_range_eq_fin]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hlv.getD v s]
    by_cases hg : A.labV v s = g
    · have hv := (hw.2.2.2 v).1
      simp only [hg, ite_true]
      rw [(hw.2.2.2 v).2 ξ, varsV_map_eq N hw hξ v,
        tabAt_eq hv (by simp)]
    · have h1 : ¬ ((A.labV v s : ℕ)) = g := fun h => hg (Fin.ext h)
      simp only [hg, h1, ite_false]

end NetData


/-! ## Orbits, records and the terminal tables -/

section Terminal

open CertFO Certified TC0SubExp.Atlas

variable {nU nV nE d L : ℕ}

@[blueprint "uni:ct-o-view"
  (statement := /-- The \emph{view of an orbit} for a direction $s$:
    $(D,o,a,b,\mathbf r,\mathbf c)$ with the dimension $D$, the code $o$ of the local index of
    $s$ ($0$ if $s$ is not active, $i+1$ for the local index $i$), the two letters $a\le b$ of
    the signature in the direction $s$, and for every position $p_k$ ($k<2^D$) the lists of the
    wires placed in the orbit whose source (target) word is at the position $p_k$. -/)]
abbrev OView : Type := ℕ × ℕ × ℕ × ℕ × List (List ℕ) × List (List ℕ)

@[blueprint "uni:ct-dir-code"
  (statement := /-- The code of an optional local index: $0$ for none, $i+1$ for $i$. -/)]
def dirCode {D : ℕ} : Option (Fin D) → ℕ
  | none => 0
  | some i => i.val + 1

@[blueprint "uni:ct-o-view-is"
  (statement := /-- The datum $(D,o,a,b,\mathbf r,\mathbf c)$ is the view of the orbit $\omega$ of
    an atlas of a network over $\{0,\dots,n_E-1\}$ for the direction $s$: $D=d_\omega$, $o$ codes
    the local index of $s$, $a,b$ are the letters $\min\sigma_s$, $\max\sigma_s$, and the number
    $m$ lies in the list $\mathbf r_k$ ($\mathbf c_k$) iff $m$ is a wire placed in $\omega$ whose
    source (target) word is at the position $p_k$. -/)]
def OViewIs (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
    (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) (s : Fin d) (ω : A.Orbit) (ov : OView) : Prop :=
  ov.1 = A.orbitDim ω ∧ ov.2.1 = dirCode (ω.signature.dirIndex s) ∧
    ov.2.2.1 = ((ω.signature s).inf : ℕ) ∧ ov.2.2.2.1 = ((ω.signature s).sup : ℕ) ∧
    (∀ a < 2 ^ A.orbitDim ω, ∀ m, m ∈ ov.2.2.2.2.1.getD a [] ↔ ∃ e : Fin nE, (e : ℕ) = m ∧
      (A.place e).orbit = ω ∧ ω.signature.cubePos (A.labU (N.src e)) = posOf _ a) ∧
    (∀ a < 2 ^ A.orbitDim ω, ∀ m, m ∈ ov.2.2.2.2.2.getD a [] ↔ ∃ e : Fin nE, (e : ℕ) = m ∧
      (A.place e).orbit = ω ∧ ω.signature.cubePos (A.labV (N.tgt e)) = posOf _ a)

@[blueprint "uni:ct-row-lab-f"
  (statement := /-- The row labels of an orbit at a full assignment $\xi_F$: for $k<N$, whether
    some wire of the list $\mathbf r_k$ has $x_e=1$. -/)]
def rowLabF (N : ℕ) (rW : List (List ℕ)) (ξf : List Bool) : List Bool :=
  (List.range N).map fun a => (rW.getD a []).any fun e => ξf.getD e false

@[blueprint "uni:ct-col-lab-f"
  (statement := /-- The column labels of an orbit at a full assignment $\xi_F$: for $k<N$,
    whether some wire of the list $\mathbf c_k$ has $y_e=1$ (the place $n_E+e$). -/)]
def colLabF (nE N : ℕ) (cW : List (List ℕ)) (ξf : List Bool) : List Bool :=
  (List.range N).map fun a => (cW.getD a []).any fun e => ξf.getD (nE + e) false

variable (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
  (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) (s : Fin d)

@[blueprint "uni:ct-row-lab-f-eq"
  (statement := /-- On the view of an orbit and a list that represents the assignment $\xi$, the
    row labels are the labels $x^\omega$ of the orbit at the positions $p_0,\dots,p_{2^D-1}$. -/)]
theorem rowLabF_eq {ω : A.Orbit} {ov : OView} (hov : OViewIs N A s ω ov) {ξf : List Bool}
    {ξ : Fin nE ⊕ Fin nE → Bool} (hξ : AsgIs (bitNum nE) ξf ξ) :
    rowLabF (2 ^ A.orbitDim ω) ov.2.2.2.2.1 ξf =
      posLabels (A.orbitDim ω) (A.rowLabel ω (TC0SubExp.endU ξ)) := by
  rw [rowLabF, posLabels]
  refine List.map_congr_left fun a ha => ?_
  have ha' := List.mem_range.1 ha
  rw [Atlas.rowLabel, Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, hmv⟩
    obtain ⟨e, rfl, h1, h2⟩ := (hov.2.2.2.2.1 a ha' m).1 hm
    exact ⟨e, h1, h2, by rw [← asgIs_inl hξ e]; exact hmv⟩
  · rintro ⟨e, h1, h2, h3⟩
    exact ⟨e, (hov.2.2.2.2.1 a ha' e).2 ⟨e, rfl, h1, h2⟩, by rw [asgIs_inl hξ e]; exact h3⟩

@[blueprint "uni:ct-col-lab-f-eq"
  (statement := /-- The same for the column labels $y^\omega$. -/)]
theorem colLabF_eq {ω : A.Orbit} {ov : OView} (hov : OViewIs N A s ω ov) {ξf : List Bool}
    {ξ : Fin nE ⊕ Fin nE → Bool} (hξ : AsgIs (bitNum nE) ξf ξ) :
    colLabF nE (2 ^ A.orbitDim ω) ov.2.2.2.2.2 ξf =
      posLabels (A.orbitDim ω) (A.colLabel ω (TC0SubExp.endV ξ)) := by
  rw [colLabF, posLabels]
  refine List.map_congr_left fun a ha => ?_
  have ha' := List.mem_range.1 ha
  rw [Atlas.colLabel, Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, hmv⟩
    obtain ⟨e, rfl, h1, h2⟩ := (hov.2.2.2.2.2 a ha' m).1 hm
    exact ⟨e, h1, h2, by rw [← asgIs_inr hξ e]; exact hmv⟩
  · rintro ⟨e, h1, h2, h3⟩
    exact ⟨e, (hov.2.2.2.2.2 a ha' e).2 ⟨e, rfl, h1, h2⟩, by rw [asgIs_inr hξ e]; exact h3⟩

/-! ### Records and indices as data -/

@[blueprint "uni:ct-rec-f"
  (statement := /-- The first-order datum of a record $(C,c,(k^0,\alpha^0))$ of an orbit: the
    lists $([p_k\in C])_k$, $(c(p_k))_k$ and the allocation $(k^0,(\alpha^0_t)_t)$. -/)]
abbrev RecF : Type := List Bool × List Bool × (ℕ × List ℕ)

@[blueprint "uni:ct-enc-idx"
  (statement := /-- An exponent $(k,\alpha)$ as the pair of $k$ and the list of the
    $\alpha_t$. -/)]
def encIdx {D : ℕ} (β : ℕ × (Fin D → ℕ)) : ℕ × List ℕ := (β.1, List.ofFn β.2)

@[blueprint "uni:ct-enc-rec"
  (statement := /-- A record of an orbit as first-order datum. -/)]
def encRec {D : ℕ} (r : OrbitRec D) : RecF :=
  (posLabels D fun p => decide (p ∈ r.1), posLabels D r.2.1, encIdx r.2.2)

@[blueprint "uni:ct-labs-f"
  (statement := /-- The row and column labels of an orbit view at a full assignment, on
    $\min(\mathit{pad},2^D)$ positions. -/)]
def labsF (nE pad : ℕ) (ov : OView) (ξf : List Bool) : List Bool × List Bool :=
  (rowLabF (min pad (2 ^ ov.1)) ov.2.2.2.2.1 ξf, colLabF nE (min pad (2 ^ ov.1)) ov.2.2.2.2.2 ξf)

@[blueprint "uni:ct-kap-f"
  (statement := /-- The exponent at which a block factor is read: the allocation $a$ for the
    side $0$, the rest $\mathrm{allocRest}_i(\beta,a)$ for the side $1$. -/)]
def kapF (ov : OView) (gb : Bool) (β : ℕ × List ℕ) (r : RecF) : ℕ × List ℕ :=
  if gb then allocRestL ov.1 (ov.2.1 - 1) β r.2.2 else r.2.2

@[blueprint "uni:ct-side-f"
  (statement := /-- The scalar of an orbit in the block of its smaller ($g=0$) or larger ($g=1$)
    letter at a full assignment, by lookups: the tagged table at $\beta$ (direction not active,
    $g=0$), $1$ (not active, $g=1$), or the block factor table at the allocated exponent, with
    the adapted permutation computed on numbers (direction active). -/)]
def sideF (nE pad : ℕ) (ov : OView) (gb : Bool) (ξf : List Bool) (β : ℕ × List ℕ) (r : RecF) :
    ℤ :=
  if ov.2.1 = 0 then
    (if gb then 1 else
      coeffL (lookupV (detTableL (ov.1, (labsF nE pad ov ξf).1, (labsF nE pad ov ξf).2, β.1) pad)
        β.2) β.1)
  else
    coeffL (lookupV (blockFactorTable (ov.1, ov.2.1 - 1, gb, (labsF nE pad ov ξf).1,
      (labsF nE pad ov ξf).2, r.1, r.2.1, adaptedPermL (min pad (2 ^ ov.1)) (ov.2.1 - 1) r.1,
      (kapF ov gb β r).1) pad) (kapF ov gb β r).2) (kapF ov gb β r).1

@[blueprint "uni:ct-side-f-eq"
  (statement := /-- \textbf{The scalars of an orbit by lookups.} On the view of an orbit, a list
    that represents $\xi$ and $\mathit{pad}\ge(2^{d_\omega})!$:
    $\mathrm{sideF}$ at the data of $\beta$ and of the record $r$ is
    $\mathrm{sideCoeff}$ for the adapted permutations. -/)]
theorem sideF_eq {ω : A.Orbit} {ov : OView} (hov : OViewIs N A s ω ov) {ξf : List Bool}
    {ξ : Fin nE ⊕ Fin nE → Bool} (hξ : AsgIs (bitNum nE) ξf ξ) {pad : ℕ}
    (hpad : (2 ^ A.orbitDim ω).factorial ≤ pad) (gb : Bool)
    (β : ℕ × (Fin (A.orbitDim ω) → ℕ)) (r : OrbitRec (A.orbitDim ω)) :
    sideF nE pad ov gb ξf (encIdx β) (encRec r) =
      sideCoeff (A.orbitDim ω) (ω.signature.dirIndex s) gb (A.rowLabel ω (TC0SubExp.endU ξ))
        (A.colLabel ω (TC0SubExp.endV ξ)) β r (adaptedPerm (A.orbitDim ω)) := by
  have hr := rowLabF_eq N A s hov hξ
  have hc := colLabF_eq N A s hov hξ
  obtain ⟨D, o, inf, sup, rW, cW⟩ := ov
  obtain ⟨hD, ho, -⟩ := hov
  subst hD
  have hmin : min pad (2 ^ A.orbitDim ω) = 2 ^ A.orbitDim ω :=
    min_eq_right ((Nat.self_le_factorial _).trans hpad)
  have hlab : labsF nE pad (A.orbitDim ω, o, inf, sup, rW, cW) ξf =
      (posLabels _ (A.rowLabel ω (TC0SubExp.endU ξ)),
        posLabels _ (A.colLabel ω (TC0SubExp.endV ξ))) := by
    rw [labsF]
    simp only [hmin]
    rw [hr, hc]
  rw [sideF, hlab]
  simp only [hmin]
  rcases hdir : ω.signature.dirIndex s with _ | i
  · rw [hdir] at ho
    simp only [dirCode] at ho
    subst ho
    cases gb
    · simp only [ite_true, Bool.false_eq_true, ite_false, encIdx]
      exact sideCoeff_none_false_eq _ _ _ β r _ β.1 hpad le_rfl
    · rfl
  · rw [hdir] at ho
    simp only [dirCode] at ho
    subst ho
    have hπ : ∀ a < 2 ^ A.orbitDim ω, (adaptedPermL (2 ^ A.orbitDim ω) i (encRec r).1).getD a 0 <
        2 ^ A.orbitDim ω ∧ adaptedPerm (A.orbitDim ω) i r.1 (posOf _ a) =
        posOf _ ((adaptedPermL (2 ^ A.orbitDim ω) i (encRec r).1).getD a 0) := by
      intro a ha
      rw [encRec, adaptedPermL_eq]
      exact permIdx_spec _ _ ha
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
    cases gb
    · exact sideCoeff_some_eq _ i false _ _ β r _ _ hπ _ hpad le_rfl
    · have hk : kapF (A.orbitDim ω, ↑i + 1, inf, sup, rW, cW) true (encIdx β) (encRec r) =
          encIdx (allocRest i β r.2.2) := by
        simp only [kapF, ite_true, Nat.add_sub_cancel, encRec, encIdx]
        exact allocRestL_eq i β r.2.2
      rw [hk]
      exact sideCoeff_some_eq _ i true _ _ β r _ _ hπ _ hpad le_rfl

@[blueprint "uni:ct-term-b-f"
  (statement := /-- The factor of one orbit in the physical block $g$ at a full assignment, from
    the view of the orbit, the datum of its exponent and of its record. -/)]
def termBF (nE pad g : ℕ) (ξf : List Bool) (t : OView × (ℕ × List ℕ) × RecF) : ℤ :=
  (if t.1.2.2.1 = g then sideF nE pad t.1 false ξf t.2.1 t.2.2 else 1) *
    (if t.1.2.2.2.1 = g then sideF nE pad t.1 true ξf t.2.1 t.2.2 else 1)

@[blueprint "uni:ct-ts-is"
  (statement := /-- The datum $t=(\mathit{ov},\beta,r)$ of an orbit $\omega$ for an index
    $\lambda$ and a record $\rho$: the view of $\omega$, the datum of $\lambda_\omega$ and the
    datum of $\rho_\omega$. -/)]
def TsIs (lam : A.Index) (ρ : A.Record) (ω : A.Orbit) (t : OView × (ℕ × List ℕ) × RecF) :
    Prop :=
  OViewIs N A s ω t.1 ∧ t.2.1 = encIdx (lam ω) ∧ t.2.2 = encRec (ρ ω)

@[blueprint "uni:ct-term-b-f-eq"
  (statement := /-- The factor of an orbit in a physical block is computed from its datum: it is
    the block term of the orbit. -/)]
theorem termBF_eq {lam : A.Index} {ρ : A.Record} {ω : A.Orbit} {t : OView × (ℕ × List ℕ) × RecF}
    (ht : TsIs N A s lam ρ ω t) {ξf : List Bool} {ξ : Fin nE ⊕ Fin nE → Bool}
    (hξ : AsgIs (bitNum nE) ξf ξ) {pad : ℕ} (hpad : (2 ^ A.orbitDim ω).factorial ≤ pad)
    (g : Fin L) :
    termBF nE pad g ξf t =
      Atlas.blockTermC A adaptedPerm s g lam ρ (TC0SubExp.endU ξ) (TC0SubExp.endV ξ) ω := by
  obtain ⟨ov, β', r'⟩ := t
  obtain ⟨hov, rfl, rfl⟩ := ht
  rw [termBF, Atlas.blockTermC, sideCoeffC_eq, sideCoeffC_eq]
  simp only
  rw [sideF_eq N A s hov hξ hpad, sideF_eq N A s hov hξ hpad, hov.2.2.1, hov.2.2.2.1]
  simp only [Fin.val_inj]

@[blueprint "uni:ct-forall2-map-prod"
  (statement := /-- Products of related lists of integers with related factors are equal. -/)]
theorem forall₂_map_prod {α β : Type*} {R : α → β → Prop} {f : α → ℤ} {g : β → ℤ} :
    ∀ {os : List α} {ts : List β}, List.Forall₂ R os ts → (∀ a b, R a b → g b = f a) →
      (ts.map g).prod = (os.map f).prod
  | _, _, .nil, _ => rfl
  | _, _, .cons h hs, hg => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hg _ _ h,
      forall₂_map_prod hs hg]

@[blueprint "uni:ct-leaf-block-f"
  (statement := /-- \textbf{The block factor of a leaf at a full assignment:} the local
    predicates of the block times the product of the factors of the orbits, all from first-order
    data. -/)]
def leafBlockF (pad : ℕ) (w : NetView) (lu lv : List (List ℕ)) (s g : ℕ)
    (ts : List (OView × (ℕ × List ℕ) × RecF)) (ξf : List Bool) : ℤ :=
  phiUF w lu s g ξf * phiVF w lv s g ξf * (ts.map (termBF w.1.length pad g ξf)).prod

@[blueprint "uni:ct-leaf-block-f-eq"
  (statement := /-- \textbf{The block factors of the leaves by lookups.} For a network over
    $\{0,\dots\}$ with its view, the words of an atlas, an enumeration $o$ of the orbits with the
    data $t$ of the orbits for $\lambda$ and $\rho$, and $\mathit{pad}\ge(2^{d_\omega})!$ for
    every orbit: at every list that represents $\xi$, $\mathrm{leafBlockF}=
    f_{\lambda,\rho,g}(\xi)$ for the adapted permutations. -/)]
theorem leafBlockF_eq {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) (lam : A.Index) (ρ : A.Record)
    {os : List A.Orbit} (hos : IsEnum os) {ts : List (OView × (ℕ × List ℕ) × RecF)}
    (hts : List.Forall₂ (TsIs N A s lam ρ) os ts) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad) (g : Fin L) {ξf : List Bool}
    {ξ : Fin nE ⊕ Fin nE → Bool} (hξ : AsgIs (bitNum nE) ξf ξ) :
    leafBlockF pad w lu lv s g ts ξf = N.blockLeaf A adaptedPerm s lam ρ g ξ := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [← Network.blockLeafC_eq, Network.blockLeafC, leafBlockF, blockPhi_eq N hw A hlu hlv s g hξ,
    Atlas.blockWeightC, hos.prod_eq, hn]
  congr 1
  exact forall₂_map_prod hts fun ω t ht => termBF_eq N A s ht hξ (hpad ω) g

@[blueprint "uni:ct-coef-f"
  (statement := /-- The coefficient of a term of the terminal representation from the data of
    the orbits: the product over the orbits of the sign of the reversal of $2^D$ numbers and,
    for an active direction, the sign of the adapted permutation computed on numbers. -/)]
def coefF (pad : ℕ) (ts : List (OView × (ℕ × List ℕ) × RecF)) : ℤ :=
  (ts.map fun t => signL (antiL (min pad (2 ^ t.1.1))) *
    (if t.1.2.1 = 0 then 1 else
      signL (adaptedPermL (min pad (2 ^ t.1.1)) (t.1.2.1 - 1) t.2.2.1))).prod

@[blueprint "uni:ct-coef-f-eq"
  (statement := /-- The coefficient is computed: $\mathrm{coefF}=\varepsilon\operatorname{sgn}
    (\rho)$ for the adapted permutations. -/)]
theorem coefF_eq (lam : A.Index) (ρ : A.Record) {os : List A.Orbit} (hos : IsEnum os)
    {ts : List (OView × (ℕ × List ℕ) × RecF)} (hts : List.Forall₂ (TsIs N A s lam ρ) os ts)
    {pad : ℕ} (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad) :
    coefF pad ts = A.globalSign * A.recordSign adaptedPerm s ρ := by
  rw [Atlas.globalSign, Atlas.recordSign, ← Finset.prod_mul_distrib, hos.prod_eq, coefF]
  refine forall₂_map_prod hts fun ω t ht => ?_
  obtain ⟨⟨D, o, inf, sup, rW, cW⟩, β', r'⟩ := t
  obtain ⟨⟨hD, ho, -⟩, -, rfl⟩ := ht
  subst hD
  have hmin : min pad (2 ^ A.orbitDim ω) = 2 ^ A.orbitDim ω :=
    min_eq_right ((Nat.self_le_factorial _).trans (hpad ω))
  simp only [hmin]
  rw [orbitSign_eq]
  congr 1
  rcases hdir : ω.signature.dirIndex s with _ | i
  · rw [hdir] at ho
    simp only [dirCode] at ho
    subst ho
    rfl
  · rw [hdir] at ho
    simp only [dirCode] at ho
    subst ho
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, encRec, orbitRecSign]
    rw [adaptedPermL_eq, sign_eq_signL]

@[blueprint "uni:ct-term-view-f"
  (statement := /-- \textbf{The view of a term of the terminal representation:} the coefficient
    $\mathrm{coefF}$ and, for every physical block $g<L$, the values of $\mathrm{leafBlockF}$
    on the assignments of the block (the data $t$ of the orbits zipped from the views of the
    orbits, the data of $\lambda$ and the data of the record). -/)]
def termViewF (pad L s : ℕ) (w : NetView) (lu lv : List (List ℕ)) (ovs : List OView)
    (lamF : List (ℕ × List ℕ)) (rF : List RecF) : ℤ × List (List ℤ) :=
  (coefF pad (ovs.zip (lamF.zip rF)), (List.range L).map fun g =>
    blockValsF pad (physLView L s w lu lv) g (leafBlockF pad w lu lv s g (ovs.zip (lamF.zip rF))))

@[blueprint "uni:ct-forall2-zip-ts-is"
  (statement := /-- 
    The data of the orbits zipped from their views, the data of the index and the data of the record
    are the data of the orbits. -/)]
theorem forall₂_zip_tsIs (lam : A.Index) (ρ : A.Record) :
    ∀ {os : List A.Orbit} {ovs : List OView}, List.Forall₂ (OViewIs N A s) os ovs →
      List.Forall₂ (TsIs N A s lam ρ) os
        (ovs.zip ((os.map fun ω => encIdx (lam ω)).zip (os.map fun ω => encRec (ρ ω))))
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons ⟨h, rfl, rfl⟩ (forall₂_zip_tsIs lam ρ hs)

@[blueprint "uni:ct-term-is-at-terminal-rep"
  (statement := /-- \textbf{The terms of the terminal representation as first-order views.} Let
    $N$ be a network over $\{0,\dots,n_U-1\}$, $\{0,\dots,n_V-1\}$, $\{0,\dots,n_E-1\}$ with its
    view $w$, $A$ an atlas with the words of its vertices as lists, $s$ a direction, $\lambda$
    an index, $o$ an enumeration of the orbits with their views for $s$, and $\rho$ a record of
    $\lambda$. If $\mathit{pad}\ge(2^{d_\omega})!$ for every orbit and $\mathit{pad}\ge 2^{|X_g|}$
    for every physical block $g$, then the term $\rho$ of $G_{s,\lambda}$ (the terminal
    representation for the adapted permutations) has the view $\mathrm{termViewF}$ through the
    layout view $\mathrm{physLView}$, which is the view of the physical blocks along the
    numbering of the endpoint bits. -/)]
theorem termIsAt_terminalRep {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) (lam : A.Index)
    {os : List A.Orbit} (hos : IsEnum os) {ovs : List OView}
    (hov : List.Forall₂ (OViewIs N A s) os ovs) (ρ : A.records s lam) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad' : ∀ g : Fin L, 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad) :
    TermIsAt (A.physLayout s) (physLView L s w lu lv) (N.terminalRep A adaptedPerm s lam) ρ
      (termViewF pad L s w lu lv ovs (os.map fun ω => encIdx (lam ω))
        (os.map fun ω => encRec (ρ.1 ω))) := by
  have hL := layoutIs_physLView N hw A hlu hlv s
  have hts := forall₂_zip_tsIs N A s lam ρ.1 hov
  refine ⟨(coefF_eq N A s lam ρ.1 hos hts hpad).symm, fun g => ?_⟩
  have hq : (Layout.blockVars (A.physLayout s) g).length =
      ((physLView L s w lu lv).blockVarsN g).length := by
    rw [← hL.map_blockVars g, List.length_map]
  have hp : 2 ^ ((physLView L s w lu lv).blockVarsN g).length ≤ pad := by
    rw [← hq, Layout.length_blockVars]
    exact hpad' g
  have hget : ((termViewF pad L s w lu lv ovs (os.map fun ω => encIdx (lam ω))
      (os.map fun ω => encRec (ρ.1 ω))).2.getD g []) = blockValsF pad (physLView L s w lu lv) g
        (leafBlockF pad w lu lv s g (ovs.zip ((os.map fun ω => encIdx (lam ω)).zip
          (os.map fun ω => encRec (ρ.1 ω))))) := by
    rw [termViewF, TView.getD_map_range _ _ _ _ g.2]
  rw [hget]
  exact blockValsF_spec hL g hp _ (fun ξ => N.blockLeaf A adaptedPerm s lam ρ.1 g ξ)
    fun ξf ξ hξ => leafBlockF_eq N A s hw hlu hlv lam ρ.1 hos hts hpad g hξ

@[blueprint "uni:ct-img-to-expr-terminal-rep"
  (statement := /-- \textbf{The expression of the terminal representation as a first-order
    view.} Under the hypotheses of `uni:ct-term-is-at-terminal-rep`, for every enumeration of
    the records of $\lambda$: the first-order form of $[\![G_{s,\lambda}]\!]$, erased along the
    numbering of the endpoint bits, is the expression of the view whose terms are the views
    $\mathrm{termViewF}$ of the data of the records, in the order of the enumeration. The
    list of the data of the records is the one datum that this statement takes in the order of
    the enumeration. -/)]
theorem img_toExpr_terminalRep {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) (lam : A.Index)
    {os : List A.Orbit} (hos : IsEnum os) {ovs : List OView}
    (hov : List.Forall₂ (OViewIs N A s) os ovs) [FinEnum (A.records s lam)] {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad' : ∀ g : Fin L, 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad) :
    (ofExpr (N.terminalRep A adaptedPerm s lam).toExpr).map (bitNum nE) =
      toF (physLView L s w lu lv)
        (((enum (A.records s lam)).map fun ρ => os.map fun ω => encRec (ρ.1 ω)).map
          (termViewF pad L s w lu lv ovs (os.map fun ω => encIdx (lam ω)))) := by
  rw [List.map_map]
  exact img_toExpr_termIsAt (layoutIs_physLView N hw A hlu hlv s)
    fun ρ => termIsAt_terminalRep N A s hw hlu hlv lam hos hov ρ hpad hpad'

end Terminal


/-! ## The pad at the level of the network -/

section Pad

open TC0SubExp.Atlas

@[blueprint "uni:ct-pad-terminal-of-block"
  (statement := /-- \textbf{The pad of the terminal tables at the level of the network.} For
    admissible parameters $(M,\ell,d,r)$, every $b$ with $2M\le rb$, an atlas with words in
    $[2^\ell]^d$ of a graph with $M$ wires that is bounded with the constant $c$, and every pad
    $\mathit{pad}\ge(2^b)^{2(c+1)}$: $\mathit{pad}\ge(2^{d_\omega})!$ for every orbit and
    $\mathit{pad}\ge2^{|X_g|}$ for every physical block of every direction. (The first from
    `uni:side-orbit-bound-le-block`, the second from the bound $L\,b_g\le2M^+$ of the bits of a
    block and `uni:side-tuple-work-exp-le` with $k=0$.) -/)]
theorem pad_terminal_of_block {M ℓ d r b c : ℕ} (h : NetAdmissible M ℓ d r)
    (hb : 2 * M ≤ r * b) {U V E : Type*} [Fintype E] {G : Bigraph U V E}
    (A : TC0SubExp.Atlas.Atlas G d (2 ^ ℓ)) (hE : Fintype.card E = M) (hA : A.Bounded c)
    (s : Fin d) {pad : ℕ} (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad) :
    (∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad) ∧
      ∀ g : Fin (2 ^ ℓ), 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad := by
  classical
  have h2b : 2 ^ b ≤ pad :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)) hpad
  refine ⟨fun ω => ?_, fun g => ?_⟩
  · have hD : A.orbitDim ω ≤ d := by
      have := Finset.card_le_univ ω.signature.active
      simpa using this
    refine le_trans ?_ (le_trans (orbitBound_le_two_pow_block h hb hD) h2b)
    exact Nat.le_mul_of_pos_right _ (pow_pos (one_le_entryNorm _) _)
  · rw [Fintype.card_subtype, A.card_physLayout_block s g]
    refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hpad
    have h1 := A.block_bits_tuple_le hA s [] g
    have h2 := tupleWork_exp_le (c := c) h hb (Nat.zero_le r)
    rw [Atlas.wiresPad, hE] at h1
    have hL : 0 < 2 ^ ℓ := by positivity
    have h3 : (A.blockBitsU s g).card + (A.blockBitsV s g).card ≤
        2 ^ ([] : List (Finset (E ⊕ E))).length * (2 * (M + c * ((2 ^ ℓ) ^ d) ^ 2)) / 2 ^ ℓ := by
      rw [Nat.le_div_iff_mul_le hL, mul_comm]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) h1
    exact h3.trans h2

@[blueprint "uni:ct-tuple-block-work-le"
  (statement := /-- \textbf{The power of $2^b$ that the tuple tables need.} Under the hypotheses
    of `uni:ct-pad-terminal-of-block`, for $k\le r$ descent blocks and every physical block $g$:
    the number $2^{b_g+n_g}$ of pairs (table entry, summed assignment) of one term is at most
    $(2^b)^{2(c+1)}$. So the pad $(2^b)^{2(c+1)}$ serves the tuple tables too. -/)]
theorem tupleBlockWork_le {M ℓ d r b c : ℕ} (h : NetAdmissible M ℓ d r)
    (hb : 2 * M ≤ r * b) {U V E : Type*} [Fintype E] [DecidableEq E] {G : Bigraph U V E}
    (A : TC0SubExp.Atlas.Atlas G d (2 ^ ℓ)) (hE : Fintype.card E = M) (hA : A.Bounded c)
    (s : Fin d) (Bs : List (Finset (E ⊕ E))) (hk : Bs.length ≤ r) (g : Fin (2 ^ ℓ)) :
    2 ^ ((A.blockBitsU s g).card + (A.blockBitsV s g).card + A.summedBits s Bs g) ≤
      2 ^ (2 * (c + 1) * b) := by
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 := A.block_bits_tuple_le hA s Bs g
  have h2 := tupleWork_exp_le (c := c) h hb hk
  rw [Atlas.wiresPad, hE] at h1
  have hL : 0 < 2 ^ ℓ := by positivity
  refine le_trans ?_ h2
  rw [Nat.le_div_iff_mul_le hL, mul_comm]
  exact h1

end Pad

end TC0SubExp.Uniform.Side
