import Architect
import TC0SubExp.ToMathlib.FinEnum
import TC0SubExp.Tuple.Defs

/-!
# Computable enumerations of the semantic index types

After the enumeration refactor of `Certified/`, the statements about the orbits, the global
index sets, the tuples and the records of an atlas quantify over `[FinEnum ..]` instances.
This file builds those instances computably, once, from combinators on `FinEnum ↥s` for
finsets `s`:

* `ofFinsetList`: an enumeration from a duplicate-free exhaustive list of a finset;
* `filterEnum`, `prodEnum`, `piEnum`, `iteEnum`, `univEnum`, `rangeEnum`, `singletonEnum`;
* the six kinds: `orbitEnum` (`A.Orbit`), `globalIndexEnum` (`↥(A.globalIndex w)`),
  `tupleEnum` (`Tuple ↥(A.globalIndex w) k`), `recordsEnum` (`↥(A.records s lam)`),
  `tupleRecordsEnum` (`↥(A.tupleRecords s lam)`) and `piFinsetEnum` (`↥(Fintype.piFinset t)`).

Nothing here is a global instance (the instances that the library's statements quantify over
must not be replaced silently); every enumeration is a `def`. The lists are stated through
`toList_*` lemmas.
-/

namespace TC0SubExp.Uniform.Side.Enum

open Finset TC0SubExp.Kernel TC0SubExp.Atlas TC0SubExp.Lift

section Core

variable {α : Type*}

@[blueprint "uni:enum-toList-of-nodup-list"
  (statement := /-- The list of the enumeration \texttt{FinEnum.ofNodupList xs} is \texttt{xs}. -/)]
theorem toList_ofNodupList [DecidableEq α] (xs : List α) (h : ∀ x : α, x ∈ xs)
    (h' : xs.Nodup) : @FinEnum.toList _ (FinEnum.ofNodupList xs h h') = xs := by
  change (List.finRange xs.length).map xs.get = xs
  simp [List.map_get_finRange]

@[blueprint "uni:enum-toList-of-equiv"
  (statement := /-- The list of an enumeration transported along an equivalence $h$ is the image
    of the list by $h^{-1}$. -/)]
theorem toList_ofEquiv {β : Type*} [FinEnum α] (h : β ≃ α) :
    @FinEnum.toList β (FinEnum.ofEquiv α h) = (FinEnum.toList α).map h.symm := by
  change (List.finRange (FinEnum.card α)).map (h.trans FinEnum.equiv).symm = _
  simp [FinEnum.toList, List.map_map]

variable [DecidableEq α]

/-- The enumeration of the subtype of a finset from a duplicate-free list of its elements. -/
@[instance_reducible, blueprint "uni:enum-of-finset-list"
  (statement := /-- A finset $s$ whose elements are listed without repetition by a list $l$
    (that is, $x\in l\iff x\in s$) has the enumeration of $\uparrow s$ with this list. -/)]
def ofFinsetList (s : Finset α) (l : List α) (hn : l.Nodup) (hm : ∀ x, x ∈ l ↔ x ∈ s) :
    FinEnum ↥s :=
  FinEnum.ofNodupList (l.attach.map fun x => (⟨x.1, (hm _).1 x.2⟩ : ↥s))
    (fun x => List.mem_map.2 ⟨⟨x.1, (hm _).2 x.2⟩, List.mem_attach _ _, rfl⟩)
    (List.Nodup.map (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
      (List.nodup_attach.2 hn))

@[blueprint "uni:enum-to-list-of-finset-list"
  (statement := /-- The list of \texttt{ofFinsetList} is $l$ (as a list of elements of
    $\uparrow s$: the list of values is $l$). -/)]
theorem toList_ofFinsetList (s : Finset α) (l : List α) (hn : l.Nodup)
    (hm : ∀ x, x ∈ l ↔ x ∈ s) :
    (@FinEnum.toList _ (ofFinsetList s l hn hm)).map Subtype.val = l := by
  rw [ofFinsetList, toList_ofNodupList, List.map_map]
  simp [Function.comp_def]

/-- The elements of the list of an enumeration of `↥s`, as elements of `α`. -/
@[blueprint "uni:enum-list-of"
  (statement := /-- The list of values of an enumeration of $\uparrow s$: the elements of the
    list of the enumeration, forgotten into the ambient type. -/)]
def listOf {s : Finset α} (e : FinEnum ↥s) : List α := (@FinEnum.toList _ e).map Subtype.val

omit [DecidableEq α] in
@[blueprint "uni:enum-list-of-nodup"
  (statement := /-- The list of values of an enumeration of $\uparrow s$ has no repetition. -/)]
theorem nodup_listOf {s : Finset α} (e : FinEnum ↥s) : (listOf e).Nodup :=
  (@FinEnum.nodup_toList _ e).map Subtype.val_injective

omit [DecidableEq α] in
@[blueprint "uni:enum-mem-list-of"
  (statement := /-- An element belongs to the list of values of an enumeration of $\uparrow s$
    if and only if it belongs to $s$. -/)]
theorem mem_listOf {s : Finset α} (e : FinEnum ↥s) (x : α) : x ∈ listOf e ↔ x ∈ s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
    exact y.2
  · exact List.mem_map.2 ⟨⟨x, h⟩, @FinEnum.mem_toList _ e _, rfl⟩

@[simp]
theorem listOf_ofFinsetList (s : Finset α) (l : List α) (hn : l.Nodup)
    (hm : ∀ x, x ∈ l ↔ x ∈ s) : listOf (ofFinsetList s l hn hm) = l :=
  toList_ofFinsetList s l hn hm

/-- The enumeration of a filtered finset: the filtered list. -/
@[instance_reducible, blueprint "uni:enum-filter"
  (statement := /-- The finset $s.\mathrm{filter}\,p$ is enumerated by the filtered list of the
    enumeration of $s$. -/)]
def filterEnum (s : Finset α) (e : FinEnum ↥s) (p : α → Prop) [DecidablePred p] :
    FinEnum ↥(s.filter p) :=
  ofFinsetList _ ((listOf e).filter fun x => decide (p x)) ((nodup_listOf e).filter _)
    (fun x => by simp [List.mem_filter, mem_listOf, and_comm])

@[blueprint "uni:enum-filter-list"
  (statement := /-- The list of the enumeration of a filtered finset is the filtered list. -/)]
theorem listOf_filterEnum (s : Finset α) (e : FinEnum ↥s) (p : α → Prop) [DecidablePred p] :
    listOf (filterEnum s e p) = (listOf e).filter fun x => decide (p x) := by
  simp [filterEnum]

/-- The enumeration of a product of two finsets: the product of the two lists. -/
@[instance_reducible, blueprint "uni:enum-prod"
  (statement := /-- The product $s\times t$ of two finsets is enumerated by the product of the
    two lists (first component varying slowest). -/)]
def prodEnum {β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β) (es : FinEnum ↥s)
    (et : FinEnum ↥t) : FinEnum ↥(s ×ˢ t) :=
  ofFinsetList _ (listOf es ×ˢ listOf et) ((nodup_listOf es).product (nodup_listOf et))
    (fun x => by
      exact List.mem_product.trans (by simp [mem_listOf, Finset.mem_product]))

@[blueprint "uni:enum-prod-list"
  (statement := /-- The list of the enumeration of a product of finsets is the product of the
    lists. -/)]
theorem listOf_prodEnum {β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (es : FinEnum ↥s) (et : FinEnum ↥t) :
    listOf (prodEnum s t es et) = listOf es ×ˢ listOf et := by
  simp [prodEnum]

/-- The enumeration of `if c then s else t`. -/
@[instance_reducible, blueprint "uni:enum-ite"
  (statement := /-- The finset $\mathrm{if}\ c\ \mathrm{then}\ s\ \mathrm{else}\ t$ is enumerated
    by the list of the branch that is taken. -/)]
def iteEnum (c : Prop) [Decidable c] (s t : Finset α) (es : FinEnum ↥s) (et : FinEnum ↥t) :
    FinEnum ↥(if c then s else t) :=
  ofFinsetList _ (if c then listOf es else listOf et)
    (by split_ifs <;> [exact nodup_listOf es; exact nodup_listOf et])
    (fun x => by split_ifs <;> [exact mem_listOf es x; exact mem_listOf et x])

@[blueprint "uni:enum-ite-list"
  (statement := /-- The list of the enumeration of a conditional finset is the list of the branch
    that is taken. -/)]
theorem listOf_iteEnum (c : Prop) [Decidable c] (s t : Finset α) (es : FinEnum ↥s)
    (et : FinEnum ↥t) : listOf (iteEnum c s t es et) = if c then listOf es else listOf et := by
  simp [iteEnum]

/-- The enumeration of the finset of all elements of an enumerated type. -/
@[instance_reducible, blueprint "uni:enum-univ"
  (statement := /-- The finset of all elements of an enumerated type is enumerated by the
    enumeration of the type. -/)]
def univEnum [Fintype α] (e : FinEnum α) : FinEnum ↥(Finset.univ : Finset α) :=
  ofFinsetList _ (@FinEnum.toList _ e) (@FinEnum.nodup_toList _ e)
    (fun x => by simp [@FinEnum.mem_toList _ e x])

@[blueprint "uni:enum-univ-list"
  (statement := /-- The list of the enumeration of the finset of all elements is the list of the
    enumeration of the type. -/)]
theorem listOf_univEnum [Fintype α] (e : FinEnum α) :
    listOf (univEnum e) = @FinEnum.toList _ e := by
  simp [univEnum]

/-- The enumeration of `Finset.range n`. -/
@[instance_reducible, blueprint "uni:enum-range"
  (statement := /-- The finset $\{0,\dots,n-1\}$ is enumerated in increasing order. -/)]
def rangeEnum (n : ℕ) : FinEnum ↥(Finset.range n) :=
  ofFinsetList _ (List.range n) (List.nodup_range) (fun x => by simp)

@[blueprint "uni:enum-range-list"
  (statement := /-- The list of the enumeration of $\{0,\dots,n-1\}$ is
    \texttt{List.range n}. -/)]
theorem listOf_rangeEnum (n : ℕ) : listOf (rangeEnum n) = List.range n := by
  simp [rangeEnum]

/-- The enumeration of a singleton. -/
@[instance_reducible, blueprint "uni:enum-singleton"
  (statement := /-- A singleton $\{a\}$ is enumerated by the list $[a]$. -/)]
def singletonEnum (a : α) : FinEnum ↥({a} : Finset α) :=
  ofFinsetList _ [a] (List.nodup_singleton a) (fun x => by simp)

@[blueprint "uni:enum-singleton-list"
  (statement := /-- The list of the enumeration of a singleton is $[a]$. -/)]
theorem listOf_singletonEnum (a : α) : listOf (singletonEnum a) = [a] := by
  simp [singletonEnum]

end Core

/-! ## Dependent functions and the finset of functions `Fintype.piFinset` -/

section Pi

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [DecidableEq ι]

/-- The functions of `Fintype.piFinset t` are the dependent functions into the `↥(t i)`. -/
@[blueprint "uni:enum-pi-finset-equiv"
  (statement := /-- The finset $\prod_i t_i$ of functions is in bijection with the type of
    dependent functions $\prod_i\uparrow t_i$. -/)]
def piFinsetEquiv (t : ∀ i, Finset (β i)) : ↥(Fintype.piFinset t) ≃ ∀ i, ↥(t i) where
  toFun f i := ⟨f.1 i, Fintype.mem_piFinset.1 f.2 i⟩
  invFun g := ⟨fun i => (g i).1, Fintype.mem_piFinset.2 fun i => (g i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The enumeration of `Fintype.piFinset t` from the enumerations of the index type and of
the `↥(t i)`: the enumeration of the dependent functions (the product of the lists), transported
along `piFinsetEquiv`. -/
@[instance_reducible, blueprint "uni:enum-pi-finset"
  (statement := /-- The finset $\prod_i t_i$ of functions is enumerated by the product of the
    enumerations of the $t_i$ (Mathlib's enumeration of dependent functions, transported along
    the bijection with $\prod_i\uparrow t_i$). -/)]
def piFinsetEnum (t : ∀ i, Finset (β i)) [FinEnum ι] (e : ∀ i, FinEnum ↥(t i)) :
    FinEnum ↥(Fintype.piFinset t) :=
  @FinEnum.ofEquiv _ _ (@List.Pi.finEnum _ _ _ e) (piFinsetEquiv t)

@[blueprint "uni:enum-pi-finset-list"
  (statement := /-- The list of the enumeration of $\prod_i t_i$ is the image, along the
    bijection, of the list of the enumeration of the dependent functions
    $\prod_i\uparrow t_i$. -/)]
theorem toList_piFinsetEnum (t : ∀ i, Finset (β i)) [FinEnum ι] (e : ∀ i, FinEnum ↥(t i)) :
    @FinEnum.toList _ (piFinsetEnum t e) =
      (@FinEnum.toList _ (@List.Pi.finEnum _ _ _ e)).map (piFinsetEquiv t).symm :=
  @toList_ofEquiv _ _ (@List.Pi.finEnum _ _ _ e) _

end Pi

/-! ## The sets of exponents and of row-splitting records of one orbit -/

section Orbit

/-- The enumeration of `tagIndex D W` (the index set of one orbit): the filtered product of
`range (W + 1)` and the functions `Fin D → range (2 ^ D + 1)`. -/
@[instance_reducible, blueprint "uni:enum-tag-index"
  (statement := /-- The index set $\Lambda(D,W)$ of one orbit is enumerated by the filtered
    product of $\{0,\dots,W\}$ and the functions $\{0,\dots,2^D\}^{D}$. -/)]
def tagIndexEnum (D W : ℕ) : FinEnum ↥(tagIndex D W) :=
  filterEnum _
    (prodEnum _ _ (rangeEnum (W + 1)) (piFinsetEnum (fun _ : Fin D => Finset.range (2 ^ D + 1))
        fun _ => rangeEnum _))
    _

/-- The enumeration of `allocSet i β`. -/
@[instance_reducible, blueprint "uni:enum-alloc-set"
  (statement := /-- The set $\mathrm{Alloc}_i(\beta)$ of allocations is enumerated by the
    product of the two ranges. -/)]
def allocSetEnum {D : ℕ} (i : Fin D) (β : ℕ × (Fin D → ℕ)) : FinEnum ↥(allocSet i β) :=
  prodEnum _ _ (rangeEnum (β.1 + 1))
    (piFinsetEnum (fun j => if j = i then ({0} : Finset ℕ) else Finset.range (β.2 j + 1))
      fun j => iteEnum (j = i) _ _ (singletonEnum 0) (rangeEnum _))

@[blueprint "uni:enum-tag-index-list"
  (statement := /-- The list of the enumeration of $\Lambda(D,W)$ is the filtered product list:
    the pairs $(k,\alpha)$ with $\sum_s\alpha_s\le k$, $k$ increasing slowest. -/)]
theorem listOf_tagIndexEnum (D W : ℕ) :
    listOf (tagIndexEnum D W) =
      ((List.range (W + 1) ×ˢ
        listOf (piFinsetEnum (fun _ : Fin D => Finset.range (2 ^ D + 1))
          fun _ => rangeEnum _)).filter fun β => decide (∑ s, β.2 s ≤ β.1)) := by
  refine (listOf_filterEnum _ _ _).trans ?_
  rw [listOf_prodEnum, listOf_rangeEnum]

/-- The enumeration of the row-splitting records of an active direction. -/
@[instance_reducible, blueprint "uni:enum-orbit-recs-some"
  (statement := /-- The row-splitting records of an active direction $i$ are enumerated by the
    filtered product of the balanced sets, the pins and the allocations. -/)]
def orbitRecsSomeEnum {D : ℕ} (i : Fin D) (β : ℕ × (Fin D → ℕ)) :
    FinEnum ↥(orbitRecs (some i) β) :=
  have e1 : FinEnum (Finset (Pos D)) := inferInstance
  have e2 : FinEnum (Pos D → Bool) := inferInstance
  have e3 := prodEnum _ _ (univEnum e2) (allocSetEnum i β)
  have e4 : FinEnum ↥(balancedSets i) := filterEnum _ (univEnum e1) _
  have e5 := filterEnum _ e4 fun C => C.card = β.2 i
  by
    unfold orbitRecs
    exact filterEnum _ (prodEnum _ _ e5 e3) _

/-- The enumeration of the row-splitting records `orbitRecs o β` of one orbit. -/
@[instance_reducible, blueprint "uni:enum-orbit-recs"
  (statement := /-- The row-splitting records of one orbit are enumerated by the filtered
    product of the balanced sets, the pins and the allocations (one trivial record if the
    direction is not active). -/)]
def orbitRecsEnum {D : ℕ} (o : Option (Fin D)) (β : ℕ × (Fin D → ℕ)) :
    FinEnum ↥(orbitRecs o β) :=
  match o with
  | none => singletonEnum _
  | some i => orbitRecsSomeEnum i β

end Orbit

/-! ## Orbits, tuples, global indices and records of an atlas -/

section Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

/-- The enumeration of `Sym2 (Fin L)`: the list `List.sym2` of the list of the letters. -/
@[instance_reducible, blueprint "uni:enum-sym2"
  (statement := /-- The unordered pairs of letters $\{a,b\}$, $a,b<L$, are enumerated by
    \texttt{List.sym2} of the list of the letters. -/)]
def sym2Enum (L : ℕ) : FinEnum (Sym2 (Fin L)) :=
  FinEnum.ofNodupList (List.finRange L).sym2
    (fun _ => List.mem_sym2_iff.2 fun y _ => List.mem_finRange y)
    (List.nodup_finRange L).sym2

@[blueprint "uni:enum-sym2-list"
  (statement := /-- The list of the enumeration of the unordered pairs of letters is
    \texttt{List.sym2} of the list of the letters. -/)]
theorem toList_sym2Enum (L : ℕ) :
    @FinEnum.toList _ (sym2Enum L) = (List.finRange L).sym2 :=
  toList_ofNodupList _ _ _

/-- The enumeration of the signatures `Fin d → Sym2 (Fin L)`. -/
@[instance_reducible, blueprint "uni:enum-sig"
  (statement := /-- The signatures $\sigma:[d]\to\{\{a,b\}\}$ are enumerated as dependent
    functions into the unordered pairs of letters. -/)]
def sigEnum (d L : ℕ) : FinEnum (Sig d L) :=
  have _ : FinEnum (Sym2 (Fin L)) := sym2Enum L
  inferInstanceAs (FinEnum (Fin d → Sym2 (Fin L)))

/-- The enumeration of the dependent pairs of a signature and a copy index. -/
@[instance_reducible, blueprint "uni:enum-orbit-sigma"
  (statement := /-- The pairs $(\sigma,i)$ of a signature and an index $i<c_\sigma$ are enumerated
    as a dependent sum of enumerated types. -/)]
def orbitSigmaEnum (A : Atlas G d L) : FinEnum (Σ σ : Sig d L, Fin (A.copies σ)) :=
  @FinEnum.instSigma _ _ (sigEnum d L) fun _ => FinEnum.fin

/-- The enumeration of the orbits of an atlas, through `A.orbitEquiv` with the sigma type of a
signature and a copy index. -/
@[instance_reducible, blueprint "uni:enum-orbit"
  (statement := /-- The orbits $(\sigma,i)$, $i<c_\sigma$, of an atlas are enumerated through the
    bijection with the dependent pairs of a signature and a copy index. -/)]
def orbitEnum (A : Atlas G d L) : FinEnum A.Orbit :=
  @FinEnum.ofEquiv _ _ (orbitSigmaEnum A) A.orbitEquiv

@[blueprint "uni:enum-orbit-list"
  (statement := /-- The list of the enumeration of the orbits is the image, along the bijection
    \texttt{orbitEquiv}, of the list of the dependent pairs of a signature and a copy index. -/)]
theorem toList_orbitEnum (A : Atlas G d L) :
    @FinEnum.toList _ (orbitEnum A) =
      (@FinEnum.toList _ (orbitSigmaEnum A)).map A.orbitEquiv.symm :=
  @toList_ofEquiv _ _ (orbitSigmaEnum A) _

/-- The enumeration of the leaves of the squaring tree. -/
@[instance_reducible, blueprint "uni:enum-leaf"
  (statement := /-- The $2^k$ leaves of the squaring tree of depth $k$ are enumerated by
    recursion on $k$ (left subtree first). -/)]
def leafEnum : (k : ℕ) → FinEnum (Leaf k)
  | 0 => inferInstanceAs (FinEnum Unit)
  | k + 1 => have := leafEnum k; inferInstanceAs (FinEnum (Leaf k ⊕ Leaf k))

/-- The enumeration of the tuples of length `2 ^ k` over an enumerated type. -/
@[instance_reducible, blueprint "uni:enum-tuple"
  (statement := /-- The tuples $\Lambda^{T}$, $T=2^k$, over an enumerated type $\Lambda$ are
    enumerated as functions on the leaves of the squaring tree. -/)]
def tupleEnum (Λ : Type*) [FinEnum Λ] (k : ℕ) : FinEnum (Tuple Λ k) :=
  @List.Pi.finEnum (Leaf k) (leafEnum k) (fun _ => Λ) _

/-- The enumeration of the global index set `↥(A.globalIndex w)`. -/
@[instance_reducible, blueprint "uni:enum-global-index"
  (statement := /-- The global index set $\Lambda=\prod_\omega\Lambda_\omega$ of an atlas is
    enumerated as the product of the enumerations of the $\Lambda_\omega$, given an
    enumeration of the orbits. -/)]
def globalIndexEnum (A : Atlas G d L) (w : A.Orbit → ℕ) [FinEnum A.Orbit] :
    FinEnum ↥(A.globalIndex w) :=
  piFinsetEnum _ fun ω => tagIndexEnum (A.orbitDim ω) (w ω)

@[blueprint "uni:enum-global-index-list"
  (statement := /-- The list of the enumeration of the global index set is the image, along the
    bijection, of the list of the dependent functions into the enumerations of the
    $\Lambda_\omega$. -/)]
theorem toList_globalIndexEnum (A : Atlas G d L) (w : A.Orbit → ℕ) [FinEnum A.Orbit] :
    @FinEnum.toList _ (globalIndexEnum A w) =
      (@FinEnum.toList _ (@List.Pi.finEnum _ _ _ fun ω => tagIndexEnum (A.orbitDim ω) (w ω))).map
        (piFinsetEquiv _).symm :=
  toList_piFinsetEnum _ _

/-- The enumeration of the records `↥(A.records s lam)` of an index. -/
@[instance_reducible, blueprint "uni:enum-records"
  (statement := /-- The records $\prod_\omega\mathrm{Rec}_\omega$ of an index in a direction $s$
    are enumerated as the product of the enumerations of the records of the orbits. -/)]
def recordsEnum (A : Atlas G d L) (s : Fin d) (lam : A.Index) [FinEnum A.Orbit] :
    FinEnum ↥(A.records s lam) :=
  piFinsetEnum _ fun ω => orbitRecsEnum (ω.signature.dirIndex s) (lam ω)

@[blueprint "uni:enum-records-list"
  (statement := /-- The list of the enumeration of the records of an index is the image, along
    the bijection, of the list of the dependent functions into the enumerations of the records
    of the orbits. -/)]
theorem toList_recordsEnum (A : Atlas G d L) (s : Fin d) (lam : A.Index) [FinEnum A.Orbit] :
    @FinEnum.toList _ (recordsEnum A s lam) =
      (@FinEnum.toList _ (@List.Pi.finEnum _ _ _
        fun ω => orbitRecsEnum (ω.signature.dirIndex s) (lam ω))).map
        (piFinsetEquiv _).symm :=
  toList_piFinsetEnum _ _

/-- The enumeration of the records `↥(A.tupleRecords s lam)` of a tuple. -/
@[instance_reducible, blueprint "uni:enum-tuple-records"
  (statement := /-- The records of a tuple $\prod_p\mathrm{Rec}(s,\lambda_p)$ are enumerated as
    the product of the enumerations of the records of the entries, given enumerations of the
    orbits and of the index set of the tuple. -/)]
def tupleRecordsEnum {J : Type*} [Fintype J] [DecidableEq J] [FinEnum J]
    (A : Atlas G d L) (s : Fin d) (lam : J → A.Index) [FinEnum A.Orbit] :
    FinEnum ↥(A.tupleRecords s lam) :=
  piFinsetEnum _ fun p => recordsEnum A s (lam p)

@[blueprint "uni:enum-tuple-records-list"
  (statement := /-- The list of the enumeration of the records of a tuple is the image, along
    the bijection, of the list of the dependent functions into the enumerations of the records
    of the entries. -/)]
theorem toList_tupleRecordsEnum {J : Type*} [Fintype J] [DecidableEq J] [FinEnum J]
    (A : Atlas G d L) (s : Fin d) (lam : J → A.Index) [FinEnum A.Orbit] :
    @FinEnum.toList _ (tupleRecordsEnum A s lam) =
      (@FinEnum.toList _ (@List.Pi.finEnum _ _ _ fun p => recordsEnum A s (lam p))).map
        (piFinsetEquiv _).symm :=
  toList_piFinsetEnum _ _

end Atlas

end TC0SubExp.Uniform.Side.Enum
