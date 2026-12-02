import TC0SubExp.Uniform.Side.PolyDet
import TC0SubExp.Tuple.Count

/-!
# The tables of the terminal and of the tuple representations, computed

Computable twins of the block-product representations `Network.terminalRep` and
`Network.tupleRep` (`TC0SubExp.Tuple.Defs`), with their equalities with the library's
definitions for all arguments, and the index sets over which they range as explicit lists.

* Lists: `IsEnumOf S l` (a list without repetition whose elements are those of the finite set
  `S`), `piList` (the dependent functions with values in given lists, from Mathlib's
  `List.pi`), `subtypeList` (a list of a finite set as a list of its subtype).
* Terminal level: `blockLeafC` (`= Network.blockLeaf`), `leafC` (`= Network.leaf`),
  `terminalRepC` (`= Network.terminalRep`, an equality of structures: coefficients and every
  table); the records as lists: `orbitRecsList` (`IsEnumOf (orbitRecs o β)`), `recordsList`
  (`IsEnumOf (A.records s lam)`), from an enumeration of the orbits.
* Tuple level: `leafList` (the leaves of the squaring tree), `treeVarList` (its summed
  variables), `summedAssignList` (`IsEnumOf (A.summedAssign s Bs g)`), `tupleBlockL`
  (`= Network.tupleBlock`: the defining sum over the list of the summed assignments of the
  product over the list of the leaves), `tupleRepC` (`= Network.tupleRep`), and the lists of
  `tupleRecords`, `tagIndex`, `globalIndex` and of the tuples of indices.

The enumerations of the orbits and of the variables are parameters (lists with their `IsEnum`
facts); no statement depends on their order.
-/

namespace TC0SubExp.Uniform.Side

open Kernel Finset

/-! ## Lists of finite sets and of dependent functions -/

section Lists

variable {α : Type*}

@[blueprint "uni:tb-is-enum-of"
  (statement := /-- A list $l$ enumerates a finite set $S$ if it has no repetition and its
    elements are exactly those of $S$. -/)]
def IsEnumOf (S : Finset α) (l : List α) : Prop := l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ S

@[blueprint "uni:tb-is-enum-of-to-finset"
  (statement := /-- The set of the elements of an enumeration of $S$ is $S$. -/)]
theorem IsEnumOf.toFinset_eq [DecidableEq α] {S : Finset α} {l : List α} (h : IsEnumOf S l) :
    l.toFinset = S := by
  ext x
  simp [h.2 x]

@[blueprint "uni:tb-is-enum-of-sum"
  (statement := /-- A sum over a finite set is the sum over an enumeration of it. -/)]
theorem IsEnumOf.sum_eq {M : Type*} [AddCommMonoid M] {S : Finset α} {l : List α}
    (h : IsEnumOf S l) (f : α → M) : ∑ x ∈ S, f x = (l.map f).sum := by
  classical
  rw [← h.toFinset_eq, List.sum_toFinset _ h.1]

@[blueprint "uni:tb-is-enum-of-prod"
  (statement := /-- A product over a finite set is the product over an enumeration of it. -/)]
theorem IsEnumOf.prod_eq {M : Type*} [CommMonoid M] {S : Finset α} {l : List α}
    (h : IsEnumOf S l) (f : α → M) : ∏ x ∈ S, f x = (l.map f).prod := by
  classical
  rw [← h.toFinset_eq, List.prod_toFinset _ h.1]

@[blueprint "uni:tb-is-enum-of-length"
  (statement := /-- An enumeration of a finite set $S$ has length $|S|$. -/)]
theorem IsEnumOf.length_eq {S : Finset α} {l : List α} (h : IsEnumOf S l) :
    l.length = S.card := by
  classical
  rw [← h.toFinset_eq, List.toFinset_card_of_nodup h.1]

@[blueprint "uni:tb-is-enum-of-univ"
  (statement := /-- An enumeration of a finite type is an enumeration of its universal
    set. -/)]
theorem IsEnum.isEnumOf_univ [Fintype α] {l : List α} (h : IsEnum l) : IsEnumOf univ l :=
  ⟨h.1, fun x => by simp [h.2 x]⟩

@[blueprint "uni:tb-subtype-list"
  (statement := /-- The elements of a list $l$ that satisfy a decidable predicate $P$, as a
    list of the subtype $\{x : P\,x\}$, in the order of $l$. -/)]
def subtypeList (P : α → Prop) [DecidablePred P] (l : List α) : List {x // P x} :=
  l.filterMap fun x => if h : P x then some ⟨x, h⟩ else none

@[blueprint "uni:tb-mem-subtype-list"
  (statement := /-- An element of the subtype lies in $\mathrm{subtypeList}(P,l)$ iff it lies
    in $l$. -/)]
theorem mem_subtypeList (P : α → Prop) [DecidablePred P] (l : List α) (x : {x // P x}) :
    x ∈ subtypeList P l ↔ x.1 ∈ l := by
  simp only [subtypeList, List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, h⟩
    split_ifs at h with hP
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact hy
  · intro hx
    exact ⟨x.1, hx, by simp [x.2]⟩

@[blueprint "uni:tb-nodup-subtype-list"
  (statement := /-- The list $\mathrm{subtypeList}(P,l)$ has no repetition if $l$ has
    none. -/)]
theorem nodup_subtypeList (P : α → Prop) [DecidablePred P] {l : List α} (hl : l.Nodup) :
    (subtypeList P l).Nodup := by
  refine List.Nodup.filterMap ?_ hl
  intro a a' b hb hb'
  split_ifs at hb hb' <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at hb hb'
  rw [← hb'] at hb
  exact congrArg Subtype.val hb

@[blueprint "uni:tb-subtype-list-enum"
  (statement := /-- An enumeration $l$ of a finite set $S$ gives an enumeration of the
    subtype $\{x : x\in S\}$ (the index type of the terms of a representation). -/)]
theorem IsEnumOf.isEnum_subtypeList [DecidableEq α] {S : Finset α} {l : List α} (h : IsEnumOf S l) :
    IsEnum (subtypeList (· ∈ S) l) :=
  ⟨nodup_subtypeList _ h.1, fun x => (mem_subtypeList _ l x).2 ((h.2 x.1).2 x.2)⟩

@[blueprint "uni:tb-subtype-list-enum-univ"
  (statement := /-- An enumeration $l$ of a finite type gives an enumeration of every
    subtype $\{x : P\,x\}$ by $\mathrm{subtypeList}(P,l)$. -/)]
theorem IsEnum.isEnum_subtypeList {l : List α} (h : IsEnum l) (P : α → Prop)
    [DecidablePred P] : IsEnum (subtypeList P l) :=
  ⟨nodup_subtypeList _ h.1, fun x => (mem_subtypeList _ l x).2 (h.2 x.1)⟩

end Lists

section Pi

variable {ι : Type*} [DecidableEq ι] {β : ι → Type*}

@[blueprint "uni:tb-pi-list"
  (statement := /-- The list of the dependent functions $f$ with $f(i)$ in a given list
    $l_i$ for every $i$: Mathlib's list $\mathrm{pi}(o,l)$ of the functions on the elements of
    a list $o$ that contains every index, read as total functions. -/)]
def piList (o : List ι) (ho : ∀ i, i ∈ o) (ls : ∀ i, List (β i)) : List ((i : ι) → β i) :=
  (List.pi o ls).map fun f i => f i (ho i)

@[blueprint "uni:tb-mem-pi-list"
  (statement := /-- $f\in\mathrm{piList}(o,l)$ iff $f(i)\in l_i$ for every $i$. -/)]
theorem mem_piList (o : List ι) (ho : ∀ i, i ∈ o) (ls : ∀ i, List (β i)) (f : (i : ι) → β i) :
    f ∈ piList o ho ls ↔ ∀ i, f i ∈ ls i := by
  simp only [piList, List.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩ i
    exact (List.mem_pi ls g).1 hg i (ho i)
  · intro hf
    exact ⟨fun i _ => f i, (List.mem_pi ls _).2 fun i _ => hf i, rfl⟩

@[blueprint "uni:tb-nodup-pi-list"
  (statement := /-- If $o$ and every $l_i$ have no repetition, then $\mathrm{piList}(o,l)$
    has none. -/)]
theorem nodup_piList {o : List ι} (ho : ∀ i, i ∈ o) (hon : o.Nodup)
    {ls : ∀ i, List (β i)} (hls : ∀ i, (ls i).Nodup) : (piList o ho ls).Nodup := by
  unfold piList
  refine List.Nodup.map (fun f g hfg => ?_) ?_
  · funext i hi
    exact congrFun hfg i
  · have h := Multiset.Nodup.pi (s := (o : Multiset ι)) (t := fun i => (ls i : Multiset (β i)))
      (Multiset.coe_nodup.2 hon) fun i _ => Multiset.coe_nodup.2 (hls i)
    rw [Multiset.pi_coe] at h
    exact Multiset.coe_nodup.1 h

@[blueprint "uni:tb-pi-list-enum"
  (statement := /-- For an enumeration $o$ of the indices and enumerations $l_i$ of finite
    sets $S_i$, $\mathrm{piList}(o,l)$ enumerates $\prod_iS_i$ (Mathlib's
    $\mathrm{piFinset}$). -/)]
theorem isEnumOf_piList [Fintype ι] {o : List ι}
    (ho : IsEnum o) {S : ∀ i, Finset (β i)} {ls : ∀ i, List (β i)}
    (hls : ∀ i, IsEnumOf (S i) (ls i)) :
    IsEnumOf (Fintype.piFinset S) (piList o ho.2 ls) :=
  ⟨nodup_piList ho.2 ho.1 fun i => (hls i).1, fun f => by
    rw [mem_piList, Fintype.mem_piFinset]
    exact forall_congr' fun i => (hls i).2 (f i)⟩

end Pi

@[blueprint "uni:tb-bool-list"
  (statement := /-- The values of a variable that may be free ($[0,1]$) or fixed to $0$
    ($[0]$). -/)]
def boolList (b : Bool) : List Bool := if b then [false, true] else [false]

@[blueprint "uni:tb-bool-list-enum"
  (statement := /-- The list $\mathrm{boolList}(b)$ enumerates $\{0,1\}$ if $b$ and $\{0\}$
    otherwise. -/)]
theorem isEnumOf_boolList (P : Prop) [Decidable P] :
    IsEnumOf (if P then (univ : Finset Bool) else {false}) (boolList (decide P)) := by
  by_cases h : P <;> simp [IsEnumOf, boolList, h]

/-! ## The records of one orbit as lists -/

section OrbitRecs

variable {D : ℕ}

@[blueprint "uni:tb-balanced-list"
  (statement := /-- The balanced sets $C$ of rows in direction $i$ with $|C|=n$, as a list:
    the list of all sets of positions (Mathlib's enumeration of
    $\mathrm{Finset}(\mathrm{Pos}\,D)$) filtered by the two conditions. -/)]
def balancedList (i : Fin D) (n : ℕ) : List (Finset (Pos D)) :=
  (FinEnum.toList (Finset (Pos D))).filter fun C =>
    decide ((C.filter fun p => side i p = false).card =
      (C.filter fun p => side i p = true).card ∧ C.card = n)

@[blueprint "uni:tb-balanced-list-enum"
  (statement := /-- The list $\mathrm{balancedList}(i,n)$ enumerates the balanced sets of
    direction $i$ with $n$ elements. -/)]
theorem isEnumOf_balancedList (i : Fin D) (n : ℕ) :
    IsEnumOf ((balancedSets i).filter fun C => C.card = n) (balancedList i n) := by
  refine ⟨FinEnum.nodup_toList.filter _, fun C => ?_⟩
  simp [balancedList, balancedSets, FinEnum.mem_toList]

@[blueprint "uni:tb-pin-list"
  (statement := /-- The pins of a set $C$ of crossing rows as a list: the functions on the
    positions with an arbitrary value on $C$ and $0$ elsewhere. -/)]
def pinList (C : Finset (Pos D)) : List (Pos D → Bool) :=
  piList (posEnum D) (isEnum_posEnum D).2 fun p => boolList (decide (p ∈ C))

@[blueprint "uni:tb-pin-list-enum"
  (statement := /-- The list $\mathrm{pinList}(C)$ enumerates the pins of $C$. -/)]
theorem isEnumOf_pinList (C : Finset (Pos D)) : IsEnumOf (pinSet C) (pinList C) :=
  isEnumOf_piList (isEnum_posEnum D) fun p => isEnumOf_boolList (p ∈ C)

@[blueprint "uni:tb-alloc-list"
  (statement := /-- The allocations of an exponent $\beta=(k,\alpha)$ in direction $i$ as a
    list: the pairs $(k^0,\alpha^0)$ with $k^0\le k$, $\alpha^0_i=0$ and
    $\alpha^0_j\le\alpha_j$ for $j\ne i$. -/)]
def allocList (i : Fin D) (β : ℕ × (Fin D → ℕ)) : List (ℕ × (Fin D → ℕ)) :=
  List.range (β.1 + 1) ×ˢ piList (List.finRange D) List.mem_finRange
    fun j => if j = i then [0] else List.range (β.2 j + 1)

@[blueprint "uni:tb-alloc-list-enum"
  (statement := /-- The list $\mathrm{allocList}(i,\beta)$ enumerates
    $\mathrm{Alloc}_i(\beta)$. -/)]
theorem isEnumOf_allocList (i : Fin D) (β : ℕ × (Fin D → ℕ)) :
    IsEnumOf (allocSet i β) (allocList i β) := by
  have hpi := isEnumOf_piList (β := fun _ : Fin D => ℕ) ⟨List.nodup_finRange D,
    List.mem_finRange⟩ (S := fun j => if j = i then ({0} : Finset ℕ) else range (β.2 j + 1))
    (ls := fun j => if j = i then [0] else List.range (β.2 j + 1)) fun j => by
      split_ifs
      · simp [IsEnumOf]
      · exact ⟨List.nodup_range, fun x => by simp⟩
  refine ⟨List.nodup_range.product hpi.1, fun a => ?_⟩
  rw [allocList, allocSet, Finset.mem_product, ← Prod.mk.eta (p := a), List.mem_product,
    hpi.2, List.mem_range, Finset.mem_range]

@[blueprint "uni:tb-orbit-recs-list"
  (statement := /-- The row-splitting records of one orbit as a list: the trivial record if
    the direction is not active; otherwise the triples $(C,c,a)$ for $C$ in
    $\mathrm{balancedList}(i,\alpha_i)$, $c$ in $\mathrm{pinList}(C)$ and $a$ in
    $\mathrm{allocList}(i,\beta)$ (the pins are generated, not filtered). -/)]
def orbitRecsList : Option (Fin D) → ℕ × (Fin D → ℕ) → List (OrbitRec D)
  | none, _ => [(∅, fun _ => false, (0, fun _ => 0))]
  | some i, β => (balancedList i (β.2 i)).flatMap fun C =>
      (pinList C ×ˢ allocList i β).map fun r => (C, r)

@[blueprint "uni:tb-orbit-recs-list-enum"
  (statement := /-- The list $\mathrm{orbitRecsList}(o,\beta)$ enumerates the records of one
    orbit. -/)]
theorem isEnumOf_orbitRecsList (o : Option (Fin D)) (β : ℕ × (Fin D → ℕ)) :
    IsEnumOf (orbitRecs o β) (orbitRecsList o β) := by
  rcases o with _ | i
  · exact ⟨List.nodup_singleton _, fun r => by simp [orbitRecs, orbitRecsList]⟩
  · have hb := isEnumOf_balancedList i (β.2 i)
    refine ⟨List.nodup_flatMap.2 ⟨fun C _ => ?_, hb.1.imp fun {C C'} hne r h1 h2 => ?_⟩,
      fun r => ?_⟩
    · exact ((isEnumOf_pinList C).1.product (isEnumOf_allocList i β).1).map
        fun r r' h => (Prod.mk.inj h).2
    · simp only [List.mem_map] at h1 h2
      obtain ⟨r1, -, rfl⟩ := h1
      obtain ⟨r2, -, h⟩ := h2
      exact hne (Prod.mk.inj h).1.symm
    · obtain ⟨C, c, a⟩ := r
      have hp := (isEnumOf_pinList C).2 c
      have ha := (isEnumOf_allocList i β).2 a
      have hC := hb.2 C
      rw [Finset.mem_filter] at hC
      have hR : (C, c, a) ∈ orbitRecs (some i) β ↔
          (C ∈ balancedSets i ∧ C.card = β.2 i) ∧ a ∈ allocSet i β ∧ c ∈ pinSet C := by
        simp only [orbitRecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          and_assoc]
      rw [hR, orbitRecsList, List.mem_flatMap]
      constructor
      · rintro ⟨C', hC', h⟩
        obtain ⟨r, hr, he⟩ := List.mem_map.1 h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rw [List.mem_product] at hr
        exact ⟨hC.1 hC', ha.1 hr.2, hp.1 hr.1⟩
      · rintro ⟨hC', ha', hc'⟩
        exact ⟨C, hC.2 hC', List.mem_map.2 ⟨(c, a), List.mem_product.2 ⟨hp.2 hc', ha.2 ha'⟩,
          rfl⟩⟩

end OrbitRecs

/-! ## Records of an atlas as lists -/

@[blueprint "uni:tb-dec-eq-orbit-rec"
  (statement := /-- Equality of row-splitting records is decidable (stated once, so that the
    instance search finds it for the families of records of an atlas). -/)]
instance instDecidableEqOrbitRec (D : ℕ) : DecidableEq (OrbitRec D) := inferInstance

namespace Atlas

open TC0SubExp.Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "uni:tb-records-list"
  (statement := /-- The records of an index $\lambda$ in direction $s$ as a list, for a list
    $o$ of the orbits: the families of a record of every orbit, from the lists of the records
    of the orbits. -/)]
def recordsList (A : Atlas G d L) (os : List A.Orbit) (hos : ∀ ω, ω ∈ os) (s : Fin d)
    (lam : A.Index) : List A.Record :=
  piList os hos fun ω => orbitRecsList (ω.signature.dirIndex s) (lam ω)

@[blueprint "uni:tb-records-list-enum"
  (statement := /-- For an enumeration $o$ of the orbits, $\mathrm{recordsList}$ enumerates
    $\mathrm{Rec}(s,\lambda)$. -/)]
theorem isEnumOf_recordsList (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (s : Fin d) (lam : A.Index) :
    IsEnumOf (A.records s lam) (recordsList A os hos.2 s lam) :=
  isEnumOf_piList hos fun _ => isEnumOf_orbitRecsList _ _

@[blueprint "uni:tb-record-terms-enum"
  (statement := /-- The terms of the terminal representation (the subtype of the records of
    $\lambda$) are enumerated by the list of the records read in the subtype. -/)]
theorem isEnum_recordTerms (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (s : Fin d) (lam : A.Index) :
    IsEnum (subtypeList (· ∈ A.records s lam) (recordsList A os hos.2 s lam)) :=
  (isEnumOf_recordsList A hos s lam).isEnum_subtypeList

end Atlas

/-! ## The terminal level: leaves and their block factors -/

namespace Network

open TC0SubExp.Atlas TC0SubExp.Network Lift

variable {U V E : Type*} {d L : ℕ} [Fintype U] [Fintype V] [Fintype E]

@[blueprint "uni:tb-leaf-c"
  (statement := /-- The leaf function $B_\lambda=\varepsilon\,\Phi\,A_\lambda$, computed: the
    coefficient function $A_\lambda=\prod_\omega A_{\beta_\omega}$ with the tagged coefficients
    computed by the Leibniz expansion. -/)]
def leafC (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L) (lam : A.Index)
    (ξ : E ⊕ E → Bool) : ℤ :=
  A.globalSign * (N.Phi (endU ξ) (endV ξ) *
    ∏ ω, tagCoeffC (A.orbitDim ω) (A.rowLabel ω (endU ξ)) (A.colLabel ω (endV ξ)) (lam ω))

@[blueprint "uni:tb-leaf-c-eq"
  (statement := /-- The leaf functions are computed exactly: $\mathrm{leafC}=B_\lambda$ for
    all arguments. -/)]
theorem leafC_eq (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L) (lam : A.Index)
    (ξ : E ⊕ E → Bool) : leafC N A lam ξ = N.leaf A lam ξ := by
  simp only [leafC, Network.leaf, Atlas.globalCoeff, tagCoeffC_eq]

@[blueprint "uni:tb-block-leaf-c"
  (statement := /-- The block factor $f_{\lambda,\rho,g}=\Phi_{s,g}\,\mathrm{wt}_{s,g}
    (\lambda,\rho)$ of a leaf, computed: the local predicates of the block times the computed
    block weight. -/)]
def blockLeafC (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) (g : Fin L) (ξ : E ⊕ E → Bool) : ℤ :=
  N.blockPhi A s g (endU ξ) (endV ξ) * Atlas.blockWeightC A π s g lam ρ (endU ξ) (endV ξ)

@[blueprint "uni:tb-block-leaf-c-eq"
  (statement := /-- The block factors of the leaves are computed exactly:
    $\mathrm{blockLeafC}=f_{\lambda,\rho,g}$ for all arguments. -/)]
theorem blockLeafC_eq (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) (g : Fin L) (ξ : E ⊕ E → Bool) :
    blockLeafC N A π s lam ρ g ξ = N.blockLeaf A π s lam ρ g ξ := by
  simp only [blockLeafC, Network.blockLeaf, Atlas.blockWeightC_eq]

@[blueprint "uni:tb-terminal-rep-c"
  (statement := /-- The terminal representation, computed: one term for every record
    $\rho\in\mathrm{Rec}(s,\lambda)$ with coefficient $\varepsilon\operatorname{sgn}(\rho)$
    and the tables of the computed block factors on the assignments of the blocks. -/)]
def terminalRepC (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index) :
    BlockProduct (A.physLayout s) (A.records s lam) :=
  BlockProduct.ofFun (A.physLayout s) (fun ρ => A.globalSign * A.recordSign π s ρ.1)
    (fun ρ g => blockLeafC N A π s lam ρ.1 g)

@[blueprint "uni:tb-terminal-rep-c-eq"
  (statement := /-- \textbf{The terminal representation is computed exactly}: for all
    arguments, $\mathrm{terminalRepC}=G_{s,\lambda}$ as representations (the same
    coefficients and the same table of every term in every block). -/)]
theorem terminalRepC_eq (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index) :
    terminalRepC N A π s lam = N.terminalRep A π s lam := by
  have h : (fun (ρ : A.records s lam) g => blockLeafC N A π s lam ρ.1 g) =
      fun ρ g => N.blockLeaf A π s lam ρ.1 g := by
    funext ρ g ξ
    exact blockLeafC_eq N A π s lam ρ.1 g ξ
  rw [terminalRepC, Network.terminalRep, h]

end Network

end TC0SubExp.Uniform.Side

namespace TC0SubExp.Uniform.Side

open Kernel Finset Lift

/-! ## The assignments of a block of a layout -/

section BlockAssign

variable {X : Type*} [DecidableEq X] {L : ℕ}

@[blueprint "uni:tb-block-assign-list"
  (statement := /-- The local assignments $a\in\{0,1\}^{X_j}$ of the block $j$ of a layout
    $\mathrm{blk}:X\to[L]$ as a list, for a list $\mathbf x$ of the variables: the functions on
    the variables of the block (in the order of $\mathbf x$) with values in $[0,1]$. -/)]
def blockAssignList (xs : List X) (hxs : ∀ x, x ∈ xs) (blk : X → Fin L) (j : Fin L) :
    List ({v : X // blk v = j} → Bool) :=
  piList (subtypeList (fun v => blk v = j) xs)
    (fun v => (mem_subtypeList _ xs v).2 (hxs v.1)) fun _ => [false, true]

@[blueprint "uni:tb-block-assign-list-enum"
  (statement := /-- For an enumeration $\mathbf x$ of the variables, the list
    $\mathrm{blockAssignList}$ enumerates $\{0,1\}^{X_j}$. -/)]
theorem isEnum_blockAssignList {xs : List X} (hxs : IsEnum xs) (blk : X → Fin L)
    (j : Fin L) : IsEnum (blockAssignList xs hxs.2 blk j) :=
  ⟨nodup_piList _ (nodup_subtypeList _ hxs.1) fun _ => by simp,
    fun a => (mem_piList _ _ _ a).2 fun v => by cases a v <;> simp⟩

end BlockAssign

/-! ## The leaves and the summed variables of the squaring tree as lists -/

@[blueprint "uni:tb-leaf-list"
  (statement := /-- The $2^k$ leaves of the squaring tree of depth $k$ as a list: the leaves
    of the left subtree, then those of the right subtree. -/)]
def leafList : (k : ℕ) → List (Leaf k)
  | 0 => [()]
  | k + 1 => (leafList k).map Sum.inl ++ (leafList k).map Sum.inr

@[blueprint "uni:tb-leaf-list-enum"
  (statement := /-- The list $\mathrm{leafList}(k)$ enumerates the leaves. -/)]
theorem isEnum_leafList : (k : ℕ) → IsEnum (leafList k)
  | 0 => ⟨List.nodup_singleton _, fun p => by cases p; exact List.mem_singleton.2 rfl⟩
  | k + 1 => by
    have h := isEnum_leafList k
    refine ⟨?_, fun p => ?_⟩
    · refine List.Nodup.append (h.1.map Sum.inl_injective) (h.1.map Sum.inr_injective) ?_
      intro a ha hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, hy⟩ := List.mem_map.1 hb
      exact Sum.inr_ne_inl hy
    · rcases p with p | p
      · exact List.mem_append_left _ (List.mem_map_of_mem (h.2 p))
      · exact List.mem_append_right _ (List.mem_map_of_mem (h.2 p))

section TreeVars

variable {X : Type*} [DecidableEq X]

@[blueprint "uni:tb-tree-var-list"
  (statement := /-- The summed variables of the squaring tree over $D_1,\dots,D_k$ as a list,
    for a list $\mathbf x$ of the variables: the variables of $D_1$ (in the order of
    $\mathbf x$), then those of the left subtree, then those of the right subtree. -/)]
def treeVarList (xs : List X) : (Bs : List (Finset X)) → List (TreeVar Bs)
  | [] => []
  | S :: Bs =>
    ((subtypeList (· ∈ S) xs).map Sum.inl : List ({v // v ∈ S} ⊕ (TreeVar Bs ⊕ TreeVar Bs))) ++
      ((treeVarList xs Bs).map (Sum.inr ∘ Sum.inl) ++ (treeVarList xs Bs).map (Sum.inr ∘ Sum.inr))

@[blueprint "uni:tb-tree-var-list-mem"
  (statement := /-- If $\mathbf x$ contains every variable, $\mathrm{treeVarList}$ contains
    every summed variable. -/)]
theorem mem_treeVarList {xs : List X} (hxs : ∀ x, x ∈ xs) :
    (Bs : List (Finset X)) → ∀ v : TreeVar Bs, v ∈ treeVarList xs Bs
  | [], v => (v : PEmpty).elim
  | S :: Bs, v => by
    rcases v with v | v | v
    · exact List.mem_append_left _
        (List.mem_map_of_mem ((mem_subtypeList (· ∈ S) xs v).2 (hxs v.1)))
    · exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem (f := Sum.inr ∘ Sum.inl) (mem_treeVarList hxs Bs v)))
    · exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map_of_mem (f := Sum.inr ∘ Sum.inr) (mem_treeVarList hxs Bs v)))

@[blueprint "uni:tb-tree-var-list-enum"
  (statement := /-- For an enumeration $\mathbf x$ of the variables, $\mathrm{treeVarList}$
    enumerates the summed variables of the squaring tree. -/)]
theorem isEnum_treeVarList {xs : List X} (hxs : IsEnum xs) :
    (Bs : List (Finset X)) → IsEnum (treeVarList xs Bs)
  | [] => ⟨List.nodup_nil, fun v => (v : PEmpty).elim⟩
  | S :: Bs => by
    have h := isEnum_treeVarList hxs Bs
    refine ⟨?_, mem_treeVarList hxs.2 (S :: Bs)⟩
    refine List.Nodup.append ((nodup_subtypeList _ hxs.1).map Sum.inl_injective)
      (List.Nodup.append (h.1.map fun a b hab => ?_) (h.1.map fun a b hab => ?_) ?_) ?_
    · exact Sum.inl_injective (Sum.inr_injective hab)
    · exact Sum.inr_injective (Sum.inr_injective hab)
    · intro a ha hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, hy⟩ := List.mem_map.1 hb
      exact Sum.inr_ne_inl (Sum.inr_injective hy)
    · intro a ha hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨y, -, hy⟩ := List.mem_map.1 hb
        exact Sum.inr_ne_inl hy
      · obtain ⟨y, -, hy⟩ := List.mem_map.1 hb
        exact Sum.inr_ne_inl hy

end TreeVars

/-! ## The tuple level -/

namespace Atlas

open TC0SubExp.Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [DecidableEq E]

@[blueprint "uni:tb-summed-assign-list"
  (statement := /-- The summed assignments $Y_g$ of the physical block $(s,g)$ as a list: the
    functions on the list of the summed variables with values in $[0,1]$ on the copies of the
    bits of the block and $[0]$ elsewhere. -/)]
def summedAssignList (A : Atlas G d L) (s : Fin d) (xs : List (E ⊕ E)) (hxs : ∀ x, x ∈ xs)
    (Bs : List (Finset (E ⊕ E))) (g : Fin L) : List (TreeVar Bs → Bool) :=
  piList (treeVarList xs Bs) (mem_treeVarList hxs Bs) fun v =>
    boolList (decide (A.physLayout s (treeOrig Bs v) = g))

@[blueprint "uni:tb-summed-assign-list-enum"
  (statement := /-- For an enumeration of the endpoint bits, $\mathrm{summedAssignList}$
    enumerates $Y_g$. -/)]
theorem isEnumOf_summedAssignList (A : Atlas G d L) (s : Fin d)
    {xs : List (E ⊕ E)} (hxs : IsEnum xs) (Bs : List (Finset (E ⊕ E))) (g : Fin L) :
    IsEnumOf (A.summedAssign s Bs g) (summedAssignList A s xs hxs.2 Bs g) :=
  isEnumOf_piList (isEnum_treeVarList hxs Bs) fun _ => isEnumOf_boolList _

@[blueprint "uni:tb-summed-assign-list-length"
  (statement := /-- The list of the summed assignments of the block $g$ has $2^{n_g}$
    elements, $n_g$ the number of summed bits of the block. -/)]
theorem length_summedAssignList (A : Atlas G d L) (s : Fin d) {xs : List (E ⊕ E)}
    (hxs : IsEnum xs) (Bs : List (Finset (E ⊕ E))) (g : Fin L) :
    (summedAssignList A s xs hxs.2 Bs g).length = 2 ^ A.summedBits s Bs g := by
  rw [(isEnumOf_summedAssignList A s hxs Bs g).length_eq, TC0SubExp.Atlas.Atlas.card_summedAssign]

@[blueprint "uni:tb-tuple-tab-work-le"
  (statement := /-- \textbf{The work of the tables of a tuple term.} For a bounded atlas
    (constant $c$) and $k$ descent blocks, the number of (table entry, summed assignment) pairs
    over all blocks of one term, $\sum_g2^{b_g}\,|Y_g|$, is at most
    $L\,2^{\lfloor 2^k\cdot2M^+/L\rfloor}$; each pair costs $2^k$ computed block factors. -/)]
theorem tupleTabWork_le [Fintype E] (A : Atlas G d L) {c : ℕ} (h : A.Bounded c) (s : Fin d)
    {xs : List (E ⊕ E)} (hxs : IsEnum xs) (Bs : List (Finset (E ⊕ E))) :
    ∑ g : Fin L, 2 ^ ((A.blockBitsU s g).card + (A.blockBitsV s g).card) *
        (summedAssignList A s xs hxs.2 Bs g).length
      ≤ L * 2 ^ (2 ^ Bs.length * (2 * A.wiresPad c) / L) := by
  refine le_trans (le_of_eq ?_) (A.sum_two_pow_block_bits_le h s Bs)
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [length_summedAssignList A s hxs, ← pow_add]

omit [DecidableEq E] in
@[blueprint "uni:tb-tuple-records-list"
  (statement := /-- The families of records of a tuple $\boldsymbol\lambda$ of length $2^k$
    as a list: the functions on the list of the leaves with values in the lists of the records
    of the entries. -/)]
def tupleRecordsList (A : Atlas G d L) (os : List A.Orbit) (hos : ∀ ω, ω ∈ os) (s : Fin d)
    {k : ℕ} (lam : Tuple A.Index k) : List (Leaf k → A.Record) :=
  piList (leafList k) (isEnum_leafList k).2 fun p => recordsList A os hos s (lam p)

omit [DecidableEq E] in
@[blueprint "uni:tb-tuple-records-list-enum"
  (statement := /-- For an enumeration of the orbits, $\mathrm{tupleRecordsList}$ enumerates
    $\mathrm{Rec}(s,\boldsymbol\lambda)$. -/)]
theorem isEnumOf_tupleRecordsList (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (s : Fin d) {k : ℕ} (lam : Tuple A.Index k) :
    IsEnumOf (A.tupleRecords s lam) (tupleRecordsList A os hos.2 s lam) :=
  isEnumOf_piList (isEnum_leafList k) fun _ => isEnumOf_recordsList A hos s _

omit [DecidableEq E] in
@[blueprint "uni:tb-tuple-terms-enum"
  (statement := /-- The terms of a tuple representation (the subtype of the families of
    records) are enumerated by the list of the families read in the subtype. -/)]
theorem isEnum_tupleTerms (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (s : Fin d) {k : ℕ} (lam : Tuple A.Index k) :
    IsEnum (subtypeList (· ∈ A.tupleRecords s lam) (tupleRecordsList A os hos.2 s lam)) :=
  (isEnumOf_tupleRecordsList A hos s lam).isEnum_subtypeList

end Atlas

/-! ## The index sets as lists -/

@[blueprint "uni:tb-tag-index-list"
  (statement := /-- The index set $\Lambda(D,W)$ of one orbit as a list: the pairs
    $(k,\alpha)$ with $k\le W$ and $\alpha\in\{0,\dots,2^D\}^D$ (from lists of ranges),
    filtered by $|\alpha|_1\le k$. -/)]
def tagIndexList (D W : ℕ) : List (ℕ × (Fin D → ℕ)) :=
  (List.range (W + 1) ×ˢ piList (List.finRange D) List.mem_finRange
    fun _ => List.range (2 ^ D + 1)).filter fun β => decide (∑ s, β.2 s ≤ β.1)

@[blueprint "uni:tb-tag-index-list-enum"
  (statement := /-- The list $\mathrm{tagIndexList}(D,W)$ enumerates $\Lambda(D,W)$. -/)]
theorem isEnumOf_tagIndexList (D W : ℕ) : IsEnumOf (tagIndex D W) (tagIndexList D W) := by
  have hpi := isEnumOf_piList (β := fun _ : Fin D => ℕ) ⟨List.nodup_finRange D,
    List.mem_finRange⟩ (S := fun _ => range (2 ^ D + 1))
    (ls := fun _ => List.range (2 ^ D + 1)) fun _ => ⟨List.nodup_range, fun x => by simp⟩
  refine ⟨(List.nodup_range.product hpi.1).filter _, fun β => ?_⟩
  rw [tagIndexList, tagIndex, List.mem_filter, Finset.mem_filter, Finset.mem_product,
    ← Prod.mk.eta (p := β), List.mem_product, hpi.2, List.mem_range, Finset.mem_range,
    decide_eq_true_iff]

namespace Atlas

open TC0SubExp.Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "uni:tb-global-index-list"
  (statement := /-- The global index set $\Lambda=\prod_\omega\Lambda_\omega$ as a list, for
    a list $o$ of the orbits and cutoffs $w$. -/)]
def globalIndexList (A : Atlas G d L) (os : List A.Orbit) (hos : ∀ ω, ω ∈ os)
    (w : A.Orbit → ℕ) : List A.Index :=
  piList os hos fun ω => tagIndexList (A.orbitDim ω) (w ω)

@[blueprint "uni:tb-global-index-list-enum"
  (statement := /-- For an enumeration of the orbits, $\mathrm{globalIndexList}$ enumerates
    the global index set. -/)]
theorem isEnumOf_globalIndexList (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (w : A.Orbit → ℕ) : IsEnumOf (A.globalIndex w) (globalIndexList A os hos.2 w) :=
  isEnumOf_piList hos fun _ => isEnumOf_tagIndexList _ _

@[blueprint "uni:tb-tuple-list"
  (statement := /-- The tuples $\boldsymbol\lambda\in\Lambda^{2^k}$ of indices of the global
    index set as a list: the functions on the list of the leaves with values in the list of
    the global index set (read in the subtype). -/)]
def tupleList (A : Atlas G d L) (os : List A.Orbit) (hos : ∀ ω, ω ∈ os) (w : A.Orbit → ℕ)
    (k : ℕ) : List (Tuple (A.globalIndex w) k) :=
  piList (leafList k) (isEnum_leafList k).2 fun _ =>
    subtypeList (· ∈ A.globalIndex w) (globalIndexList A os hos w)

@[blueprint "uni:tb-tuple-list-enum"
  (statement := /-- For an enumeration of the orbits, $\mathrm{tupleList}$ enumerates the
    tuples of length $2^k$ of the global index set. -/)]
theorem isEnum_tupleList (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (w : A.Orbit → ℕ) (k : ℕ) : IsEnum (tupleList A os hos.2 w k) := by
  have h := (isEnumOf_globalIndexList A hos w).isEnum_subtypeList
  exact ⟨nodup_piList _ (isEnum_leafList k).1 fun _ => h.1,
    fun lam => (mem_piList _ _ _ lam).2 fun p => h.2 (lam p)⟩

end Atlas

namespace Network

open TC0SubExp.Atlas TC0SubExp.Network

variable {U V E : Type*} {d L : ℕ} [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]

@[blueprint "uni:tb-tuple-block-l"
  (statement := /-- The block-local sum $S_g(\boldsymbol\lambda,\boldsymbol\rho;\xi)$,
    computed: the sum over the list of the summed assignments $y\in Y_g$ of the product over
    the list of the leaves $p$ of the computed block factors
    $f_{\lambda_p,\rho_p,g}(\xi^{(p)}(\xi,y))$. -/)]
def tupleBlockL (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (xs : List (E ⊕ E)) (hxs : ∀ x, x ∈ xs) (Bs : List (Finset (E ⊕ E)))
    (lam : Tuple A.Index Bs.length) (ρ : Leaf Bs.length → A.Record) (g : Fin L)
    (ξ : E ⊕ E → Bool) : ℤ :=
  ((Atlas.summedAssignList A s xs hxs Bs g).map fun y =>
    ((leafList Bs.length).map fun p =>
      blockLeafC N A π s (lam p) (ρ p) g (copyAssign (treeRead Bs p) ξ y)).prod).sum

@[blueprint "uni:tb-tuple-block-l-eq"
  (statement := /-- \textbf{The block-local sums of a tuple are computed exactly}: for an
    enumeration of the endpoint bits and all other arguments,
    $\mathrm{tupleBlockL}=S_g(\boldsymbol\lambda,\boldsymbol\rho;\xi)$. -/)]
theorem tupleBlockL_eq (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    {xs : List (E ⊕ E)} (hxs : IsEnum xs) (Bs : List (Finset (E ⊕ E)))
    (lam : Tuple A.Index Bs.length) (ρ : Leaf Bs.length → A.Record) (g : Fin L)
    (ξ : E ⊕ E → Bool) :
    tupleBlockL N A π s xs hxs.2 Bs lam ρ g ξ = N.tupleBlock A π s Bs lam ρ g ξ := by
  rw [tupleBlockL, Network.tupleBlock,
    (Atlas.isEnumOf_summedAssignList A s hxs Bs g).sum_eq]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  rw [(isEnum_leafList Bs.length).prod_eq]
  exact congrArg List.prod (List.map_congr_left fun p _ => blockLeafC_eq _ _ _ _ _ _ _ _)

@[blueprint "uni:tb-tuple-rep-c"
  (statement := /-- The representation of a tuple contraction, computed: one term for every
    family of records, coefficient the product over the list of the leaves of
    $\varepsilon\operatorname{sgn}(\rho_p)$, and the tables of the computed block-local
    sums. -/)]
def tupleRepC (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (xs : List (E ⊕ E)) (hxs : ∀ x, x ∈ xs) (Bs : List (Finset (E ⊕ E)))
    (lam : Tuple A.Index Bs.length) :
    BlockProduct (A.physLayout s) (A.tupleRecords s lam) :=
  BlockProduct.ofFun (A.physLayout s)
    (fun ρ => ((leafList Bs.length).map fun p => A.globalSign * A.recordSign π s (ρ.1 p)).prod)
    (fun ρ g => tupleBlockL N A π s xs hxs Bs lam ρ.1 g)

@[blueprint "uni:tb-tuple-rep-c-eq"
  (statement := /-- \textbf{The tuple representations are computed exactly}: for an
    enumeration of the endpoint bits and all other arguments, $\mathrm{tupleRepC}$ is the
    representation of the tuple contraction in direction $s$ (the same coefficients and the
    same table of every term in every block). -/)]
theorem tupleRepC_eq (N : TC0SubExp.Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    {xs : List (E ⊕ E)} (hxs : IsEnum xs) (Bs : List (Finset (E ⊕ E)))
    (lam : Tuple A.Index Bs.length) :
    tupleRepC N A π s xs hxs.2 Bs lam = N.tupleRep A π s Bs lam := by
  have hc : (fun ρ : A.tupleRecords s lam =>
      ((leafList Bs.length).map fun p => A.globalSign * A.recordSign π s (ρ.1 p)).prod) =
      fun ρ => ∏ p, (A.globalSign * A.recordSign π s (ρ.1 p)) := by
    funext ρ
    rw [(isEnum_leafList Bs.length).prod_eq]
  have ht : (fun (ρ : A.tupleRecords s lam) g => tupleBlockL N A π s xs hxs.2 Bs lam ρ.1 g) =
      fun ρ g => N.tupleBlock A π s Bs lam ρ.1 g := by
    funext ρ g ξ
    exact tupleBlockL_eq N A π s hxs Bs lam ρ.1 g ξ
  rw [tupleRepC, Network.tupleRep, hc, ht]

end Network

end TC0SubExp.Uniform.Side
