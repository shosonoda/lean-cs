import TC0SubExp.Uniform.Side.TupleView3
import TC0SubExp.Uniform.Side.Small
import TC0SubExp.Uniform.Cert.ViewEnum

/-!
# The global indices, the tuples, the directions and the flat levels as first-order data

The level structure of the certificate of the square lifting reads, for every level, the list
of all tuples of global indices (in the order of the enumeration instance of the realized
statements), the direction of every tuple, the descent blocks and the flat expressions. This
file gives each of them as a function of first-order data, with its equation to the typed
object (gap G-tup / G-dir).

* **The lists of the instances.** `toList_leafEnum`, `toList_piFinEnum`: the lists of
  `Enum.leafEnum`, `List.Pi.finEnum` are `leafList` and `piList` (the deduplication of
  `FinEnum.ofList` does nothing on a list without repetition). `orbEnumL`: the enumeration of
  the orbits by `orbA` (the order of every first-order view of the orbits).
* **Indices and tuples on numbers.** `tagIndexF`, `globalIndexF`, `tuplesF`: capped products of
  lists of encoded exponents (`encIdx`); `map_enum_tupleEnum`: the encoded list of the instance
  `Enum.tupleEnum (globalIndexEnum A w) k` is `tuplesF pad k (globalIndexF pad dw)` under
  pad hypotheses (`(2^{d_\omega}+1)^{d_\omega}\le pad`, `|\Lambda|\le pad`,
  `|\Lambda|^{2^k}\le pad`, `2^k\le pad`).
* **The cutoffs.** `budF`: the sharp degree budget on numbers (`budF_eq`, under
  `2^D\le pad`); `orbActsF`: the active directions of every orbit from the atlas datum.
* **Directions.** `readVecF`, `readBudgetF`, `dirOfF`: the read vector, the read budget and
  `Small.dirOf` on numbers (`readVecF_eq`, `readBudgetF_eq`, `dirOfF_eq`).
* **Descent blocks.** `blocksF` (`bsIs_blocksF`, `map_enum_block`): the blocks of
  `Small.blkOf` on the enumeration of the endpoint bits, by residue of the number of the bit.
* **Flat expressions.** `flatExprF`, `flatLevelsF`: the images of `Network.flatExpr` and
  `Network.flatLevels` (erased by `bitNum`) as functions of the tuple expressions `tupleExprF`
  (`img_flatExprF`, `img_flatLevelsF`).
-/

namespace TC0SubExp.Uniform.Side

open Kernel Lift Certified CertFO

/-! ## The lists of the enumeration instances -/

section Instances

@[blueprint "uni:gtup-to-list-pi-fin-enum"
  (statement := /-- The list of Mathlib's enumeration of the dependent functions is
    $\mathrm{piList}$ of the lists of the enumerations (no repetition is removed). -/)]
theorem toList_piFinEnum {ι : Type*} [FinEnum ι] [inst : DecidableEq ι] {β : ι → Type*}
    (e : ∀ i, FinEnum (β i)) :
    @FinEnum.toList _ (@List.Pi.finEnum _ _ _ e) =
      piList (FinEnum.toList ι) FinEnum.mem_toList fun i => @FinEnum.toList _ (e i) := by
  have hi : inst = FinEnum.decEq := Subsingleton.elim _ _
  subst hi
  have hn : (piList (FinEnum.toList ι) FinEnum.mem_toList
      fun i => @FinEnum.toList _ (e i)).Nodup :=
    nodup_piList _ FinEnum.nodup_toList fun i => @FinEnum.nodup_toList _ (e i)
  rw [List.Pi.finEnum, FinEnum.ofList, Enum.toList_ofNodupList]
  exact List.Nodup.dedup hn

@[blueprint "uni:gtup-to-list-leaf-enum"
  (statement := /-- The list of the enumeration of the leaves is $\mathrm{leafList}(k)$. -/)]
theorem toList_leafEnum : ∀ k : ℕ, @FinEnum.toList _ (Enum.leafEnum k) = leafList k
  | 0 => rfl
  | k + 1 => by
    have ih := toList_leafEnum k
    have h := @enum_sum (Leaf k) (Leaf k) (Enum.leafEnum k) (Enum.leafEnum k)
    rw [enum, enum] at h
    exact h.trans (by rw [ih]; rfl)

variable {nU nV nE d L : ℕ}

@[instance_reducible, blueprint "uni:gtup-orb-enum-l"
  (statement := /-- The enumeration of the orbits by the list $\mathrm{orbA}$ (the order of
    the first-order views of the orbits), for an atlas without a copy of a signature of no
    wire. -/)]
def orbEnumL (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
    (A : TC0SubExp.Atlas.Atlas N.toBigraph d L)
    (hc : ∀ σ, (∀ e, sigA N A e ≠ σ) → A.copies σ = 0) : FinEnum A.Orbit :=
  FinEnum.ofNodupList (orbA N A) (isEnum_orbA hc).2 (isEnum_orbA hc).1

@[blueprint "uni:gtup-to-list-orb-enum-l"
  (statement := /-- The list of this enumeration is $\mathrm{orbA}$. -/)]
theorem toList_orbEnumL (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
    (A : TC0SubExp.Atlas.Atlas N.toBigraph d L)
    (hc : ∀ σ, (∀ e, sigA N A e ≠ σ) → A.copies σ = 0) :
    @FinEnum.toList _ (orbEnumL N A hc) = orbA N A :=
  Enum.toList_ofNodupList _ _ _

end Instances

/-! ## Products of lists -/

section ProdLists

@[blueprint "uni:gtup-map-product"
  (statement := /-- The image of a product of lists along a product map is the product of the
    images. -/)]
theorem map_product_prodMap {α β γ δ : Type*} (l₁ : List α) (l₂ : List β) (f : α → γ)
    (g : β → δ) : (l₁ ×ˢ l₂).map (Prod.map f g) = l₁.map f ×ˢ l₂.map g := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    simp only [List.product_cons, List.map_append, List.map_map, List.map_cons, ih]
    rfl

@[blueprint "uni:gtup-length-prod-l-replicate"
  (statement := /-- The product of $n$ copies of a list $l$ has $|l|^n$ entries. -/)]
theorem length_prodL_replicate {α : Type*} (n : ℕ) (l : List α) :
    (prodL (List.replicate n l)).length = l.length ^ n := by
  rw [length_prodL, List.map_replicate, List.prod_replicate]

end ProdLists

/-! ## The index sets and the tuples on numbers -/

section IndexLists

open TC0SubExp.Atlas

@[blueprint "uni:gtup-tag-index-f"
  (statement := /-- \textbf{The index set of one orbit on numbers}: the pairs $(k,\alpha)$,
    $k\le W$, $\alpha\in\{0,\dots,\min(\mathit{pad},2^D)\}^D$ (the first $\mathit{pad}$ of them,
    in the order of the product), with $\sum_s\alpha_s\le k$. -/)]
def tagIndexF (pad D W : ℕ) : List (ℕ × List ℕ) :=
  (List.range (W + 1) ×ˢ capProd pad (List.replicate D (List.range (min pad (2 ^ D) + 1)))).filter
    fun β => decide (β.2.sum ≤ β.1)

@[blueprint "uni:gtup-map-pi-fin"
  (statement := /-- The functions $\{0,\dots,D-1\}\to l$ of Mathlib's enumeration, read as the
    lists of their values, are the product of $D$ copies of $l$. -/)]
theorem map_piFinEnum_fin {β : Type*} (D : ℕ) (e : FinEnum β) :
    (@FinEnum.toList _ (@List.Pi.finEnum (Fin D) _ (fun _ => β) fun _ => e)).map
        (fun f => List.ofFn f) =
      prodL (List.replicate D (@FinEnum.toList _ e)) := by
  rw [toList_piFinEnum]
  have h := map_piList_eq_prodL (fun (_ : Fin D) (x : β) => x) (fun _ => @FinEnum.toList _ e)
    (FinEnum.toList (Fin D)) FinEnum.mem_toList FinEnum.nodup_toList
  simp only [List.map_id'] at h
  have hf : FinEnum.toList (Fin D) = List.finRange D := enum_fin D
  have hlen : (FinEnum.toList (Fin D)).length = D := by rw [hf, List.length_finRange]
  rw [show prodL (List.replicate D (@FinEnum.toList _ e)) =
      prodL ((FinEnum.toList (Fin D)).map fun _ => @FinEnum.toList _ e) by
    rw [List.map_const', hlen], ← h]
  refine List.map_congr_left fun f _ => ?_
  rw [List.ofFn_eq_map, hf]

@[blueprint "uni:gtup-map-prod-l-replicate"
  (statement := /-- Mapping every choice of a product of $n$ copies of $l$ entrywise is the
    product of $n$ copies of the image of $l$. -/)]
theorem map_prodL_replicate {α β : Type*} (f : α → β) (l : List α) :
    ∀ n : ℕ, (prodL (List.replicate n l)).map (List.map f) = prodL (List.replicate n (l.map f))
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, prodL, List.map_flatMap, List.replicate_succ, prodL,
      List.flatMap_map, ← map_prodL_replicate f l n]
    refine List.flatMap_congr fun b _ => ?_
    simp [List.map_map, Function.comp_def]

@[blueprint "uni:gtup-map-tag-index-enum"
  (statement := /-- \textbf{The index set of one orbit, computed.} If
    $(2^D+1)^D\le\mathit{pad}$, the encoded list of the enumeration of $\Lambda(D,W)$ is
    $\mathrm{tagIndexF}(\mathit{pad},D,W)$. -/)]
theorem map_enum_tagIndexEnum {pad D W : ℕ} (hpad : (2 ^ D + 1) ^ D ≤ pad) :
    (@FinEnum.toList _ (Enum.tagIndexEnum D W)).map (fun β => encIdx β.1) =
      tagIndexF pad D W := by
  have h2 : 2 ^ D ≤ pad := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simpa using hpad
    · exact le_trans (le_trans (Nat.le_succ _) (Nat.le_self_pow h.ne' _)) hpad
  have hmin : min pad (2 ^ D) = 2 ^ D := min_eq_right h2
  have hl := Enum.listOf_tagIndexEnum D W
  rw [Enum.listOf] at hl
  rw [show (fun β : ↥(tagIndex D W) => encIdx β.1) = encIdx ∘ Subtype.val from rfl,
    ← List.map_map, hl, tagIndexF, hmin]
  -- the inner product
  have hP : (Enum.listOf (Enum.piFinsetEnum (fun _ : Fin D => Finset.range (2 ^ D + 1))
      fun _ => Enum.rangeEnum _)).map (fun f => List.ofFn f) =
      prodL (List.replicate D (List.range (2 ^ D + 1))) := by
    rw [Enum.listOf, Enum.toList_piFinsetEnum, List.map_map, List.map_map]
    have h := map_piFinEnum_fin (β := ↥(Finset.range (2 ^ D + 1))) D (Enum.rangeEnum _)
    have hr : (@FinEnum.toList _ (Enum.rangeEnum (2 ^ D + 1))).map Subtype.val =
        List.range (2 ^ D + 1) := Enum.listOf_rangeEnum _
    have hm : (prodL (List.replicate D (@FinEnum.toList _ (Enum.rangeEnum (2 ^ D + 1))))).map
        (List.map Subtype.val) = prodL (List.replicate D (List.range (2 ^ D + 1))) := by
      rw [map_prodL_replicate, hr]
    rw [← hm, ← h, List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp [Enum.piFinsetEquiv, List.map_ofFn, Function.comp_def]
  have hlen : (prodL (List.replicate D (List.range (2 ^ D + 1)))).length ≤ pad := by
    rw [length_prodL_replicate, List.length_range]
    exact hpad
  have hX : (List.range (W + 1) ×ˢ Enum.listOf (Enum.piFinsetEnum
      (fun _ : Fin D => Finset.range (2 ^ D + 1)) fun _ => Enum.rangeEnum _)).map encIdx =
      List.range (W + 1) ×ˢ (Enum.listOf (Enum.piFinsetEnum
        (fun _ : Fin D => Finset.range (2 ^ D + 1)) fun _ => Enum.rangeEnum _)).map
          (fun f => List.ofFn f) := by
    rw [show (encIdx : ℕ × (Fin D → ℕ) → ℕ × List ℕ) = Prod.map id (fun f => List.ofFn f)
      from rfl, map_product_prodMap, List.map_id]
  rw [capProd_eq hlen, ← hP, ← hX, List.filter_map]
  refine congrArg _ (List.filter_congr fun β _ => ?_)
  simp [encIdx, List.sum_ofFn]

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "uni:gtup-global-index-f"
  (statement := /-- \textbf{The global index set on numbers}: for the list of the pairs
    (dimension, cutoff) of the orbits, the capped product of the index sets of the orbits on
    numbers; an index is the list over the orbits of the encoded exponents. -/)]
def globalIndexF (pad : ℕ) (dw : List (ℕ × ℕ)) : List (List (ℕ × List ℕ)) :=
  capProd pad (dw.map fun q => tagIndexF pad q.1 q.2)

@[blueprint "uni:gtup-enc-gi"
  (statement := /-- An index read along a list $o$ of the orbits: the list of the encoded
    exponents $\beta_\omega$, $\omega\in o$. -/)]
def encGI (A : Atlas.Atlas G d L) (os : List A.Orbit) (lam : A.Index) : List (ℕ × List ℕ) :=
  os.map fun ω => encIdx (lam ω)

@[blueprint "uni:gtup-map-enum-global-index"
  (statement := /-- \textbf{The global index set, computed in the order of its enumeration.}
    For an enumeration of the orbits with list $o$, cutoffs $w$, the list
    $\mathit{dw}=((d_\omega,w_\omega))_{\omega\in o}$ and a pad with
    $(2^{d_\omega}+1)^{d_\omega}\le\mathit{pad}$ for every orbit and $|\Lambda|\le\mathit{pad}$:
    the encoded list of the enumeration $\mathrm{globalIndexEnum}$ is
    $\mathrm{globalIndexF}(\mathit{pad},\mathit{dw})$. -/)]
theorem map_enum_globalIndexEnum (A : Atlas.Atlas G d L) (w : A.Orbit → ℕ) [eo : FinEnum A.Orbit]
    {os : List A.Orbit} (heo : FinEnum.toList A.Orbit = os) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex w).card ≤ pad) :
    (@FinEnum.toList _ (Enum.globalIndexEnum A w)).map (fun lam => encGI A os lam.1) =
      globalIndexF pad (os.map fun ω => (A.orbitDim ω, w ω)) := by
  subst heo
  have key : ∀ l : List ((ω : A.Orbit) → ↥(tagIndex (A.orbitDim ω) (w ω))),
      (l.map (Enum.piFinsetEquiv fun ω => tagIndex (A.orbitDim ω) (w ω)).symm).map
        (fun lam : ↥(A.globalIndex w) => encGI A (FinEnum.toList A.Orbit) lam.1) =
      l.map fun f => (FinEnum.toList A.Orbit).map fun ω => encIdx (f ω).1 := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg₂ List.cons rfl ih
  have h := map_piList_eq_prodL (fun ω (β : ↥(tagIndex (A.orbitDim ω) (w ω))) => encIdx β.1)
    (fun ω => @FinEnum.toList _ (Enum.tagIndexEnum (A.orbitDim ω) (w ω)))
    (FinEnum.toList A.Orbit) FinEnum.mem_toList FinEnum.nodup_toList
  have hl : (FinEnum.toList A.Orbit).map (fun ω => (@FinEnum.toList _
      (Enum.tagIndexEnum (A.orbitDim ω) (w ω))).map fun β => encIdx β.1) =
      (FinEnum.toList A.Orbit).map fun ω => tagIndexF pad (A.orbitDim ω) (w ω) :=
    List.map_congr_left fun ω _ => map_enum_tagIndexEnum (hpad ω)
  have hmain : (@FinEnum.toList _ (Enum.globalIndexEnum A w)).map
      (fun lam => encGI A (FinEnum.toList A.Orbit) lam.1) =
      prodL ((FinEnum.toList A.Orbit).map fun ω => tagIndexF pad (A.orbitDim ω) (w ω)) := by
    rw [Enum.toList_globalIndexEnum]
    refine (key _).trans ?_
    rw [toList_piFinEnum, h, hl]
  rw [hmain, globalIndexF, List.map_map]
  refine (capProd_eq ?_).symm
  rw [← hmain, List.length_map, length_eq_card_of_nodup_complete _
    (@FinEnum.nodup_toList _ (Enum.globalIndexEnum A w))
    (@FinEnum.mem_toList _ (Enum.globalIndexEnum A w)), Fintype.card_coe]
  exact hcard

@[blueprint "uni:gtup-tuples-f"
  (statement := /-- \textbf{The tuples on numbers}: the capped product of
    $\min(\mathit{pad},2^k)$ copies of the list of the indices on numbers. -/)]
def tuplesF (pad k : ℕ) (gi : List (List (ℕ × List ℕ))) : List (List (List (ℕ × List ℕ))) :=
  capProd pad (List.replicate (min pad (2 ^ k)) gi)

@[blueprint "uni:gtup-enc-t"
  (statement := /-- A tuple read along the leaves (in the order of $\mathrm{leafList}$) and the
    orbits: the list over the leaves of the encoded indices. -/)]
def encT (A : Atlas.Atlas G d L) (os : List A.Orbit) {w : A.Orbit → ℕ} {k : ℕ}
    (lam : Tuple ↥(A.globalIndex w) k) : List (List (ℕ × List ℕ)) :=
  (leafList k).map fun p => encGI A os (lam p).1

@[blueprint "uni:gtup-map-enum-tuple"
  (statement := /-- \textbf{The tuples, computed in the order of their enumeration.} For an
    enumeration of the orbits with list $o$, cutoffs $w$, a depth $k$ and a pad with
    $(2^{d_\omega}+1)^{d_\omega}\le\mathit{pad}$, $|\Lambda|\le\mathit{pad}$,
    $|\Lambda|^{2^k}\le\mathit{pad}$ and $2^k\le\mathit{pad}$: the encoded list of the
    enumeration $\mathrm{tupleEnum}(\mathrm{globalIndexEnum}\,A\,w,k)$ (the instance of the
    realized statements) is $\mathrm{tuplesF}(\mathit{pad},k,\mathrm{globalIndexF}(\mathit{pad},
    \mathit{dw}))$. A sum over the tuples in a typed statement is the sum over this list. -/)]
theorem map_enum_tupleEnum (A : Atlas.Atlas G d L) (w : A.Orbit → ℕ) [eo : FinEnum A.Orbit]
    {os : List A.Orbit} (heo : FinEnum.toList A.Orbit = os) (k : ℕ) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex w).card ≤ pad) (hT : (A.globalIndex w).card ^ 2 ^ k ≤ pad)
    (hk : 2 ^ k ≤ pad) :
    (@FinEnum.toList _ (@Enum.tupleEnum _ (Enum.globalIndexEnum A w) k)).map (encT A os) =
      tuplesF pad k (globalIndexF pad (os.map fun ω => (A.orbitDim ω, w ω))) := by
  rw [Enum.tupleEnum, @toList_piFinEnum _ (Enum.leafEnum k)]
  have h := map_piList_eq_prodL (fun (_ : Leaf k) (lam : ↥(A.globalIndex w)) => encGI A os lam.1)
    (fun _ => @FinEnum.toList _ (Enum.globalIndexEnum A w))
    (@FinEnum.toList _ (Enum.leafEnum k)) (@FinEnum.mem_toList _ (Enum.leafEnum k))
    (@FinEnum.nodup_toList _ (Enum.leafEnum k))
  have he : encT A os (w := w) (k := k) = fun f => (@FinEnum.toList _ (Enum.leafEnum k)).map
      fun p => encGI A os (f p).1 := by
    funext f
    rw [encT, toList_leafEnum]
  rw [he, h, map_enum_globalIndexEnum A w heo hpad hcard, toList_leafEnum, List.map_const',
    length_leafList, tuplesF, min_eq_right hk]
  refine (capProd_eq ?_).symm
  rw [length_prodL_replicate, ← map_enum_globalIndexEnum A w heo hpad hcard, List.length_map,
    length_eq_card_of_nodup_complete _ (@FinEnum.nodup_toList _ (Enum.globalIndexEnum A w))
      (@FinEnum.mem_toList _ (Enum.globalIndexEnum A w)), Fintype.card_coe]
  exact hT

@[blueprint "uni:gtup-sum-tuples"
  (statement := /-- \textbf{A sum over the tuples is a sum over the list on numbers.} Under the
    hypotheses of `uni:gtup-map-enum-tuple`, for every function $f$ of the encoded tuples:
    $\sum_{\boldsymbol\lambda}f(\mathrm{enc}(\boldsymbol\lambda))=\sum_{t\in
    \mathrm{tuplesF}}f(t)$. -/)]
theorem sum_tuples_eq {M : Type*} [AddCommMonoid M] (A : Atlas.Atlas G d L) (w : A.Orbit → ℕ)
    [FinEnum A.Orbit] {os : List A.Orbit} (heo : FinEnum.toList A.Orbit = os) (k : ℕ)
    {pad : ℕ} (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex w).card ≤ pad) (hT : (A.globalIndex w).card ^ 2 ^ k ≤ pad)
    (hk : 2 ^ k ≤ pad) (f : List (List (ℕ × List ℕ)) → M) :
    ∑ lam : Tuple ↥(A.globalIndex w) k, f (encT A os lam) =
      ((tuplesF pad k (globalIndexF pad (os.map fun ω => (A.orbitDim ω, w ω)))).map f).sum := by
  have he : IsEnum (@FinEnum.toList _ (@Enum.tupleEnum _ (Enum.globalIndexEnum A w) k)) :=
    ⟨@FinEnum.nodup_toList _ (@Enum.tupleEnum _ (Enum.globalIndexEnum A w) k),
      @FinEnum.mem_toList _ (@Enum.tupleEnum _ (Enum.globalIndexEnum A w) k)⟩
  rw [he.sum_eq, ← map_enum_tupleEnum A w heo k hpad hcard hT hk, List.map_map]
  rfl

end IndexLists

/-! ## The sharp cutoffs on numbers -/

section Cutoffs

open TC0SubExp.Atlas

@[blueprint "uni:gtup-popc-n"
  (statement := /-- The number of digits $1$ among the digits $0,\dots,D-1$ of $a$. -/)]
def popcN (D a : ℕ) : ℕ := ((List.range D).filter fun s => a.testBit s).length

@[blueprint "uni:gtup-card-pos-of"
  (statement := /-- The position $p_a$ has $\mathrm{popcN}(D,a)$ elements. -/)]
theorem card_posOf (D a : ℕ) : (posOf D a).card = popcN D a := by
  classical
  have h1 : posOf D a = ((List.finRange D).filter fun s : Fin D => a.testBit s).toFinset := by
    ext s
    simp [posOf]
  rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange D).filter _), popcN,
    ← map_val_finRange, List.filter_map, List.length_map]
  rfl

@[blueprint "uni:gtup-win-count-f"
  (statement := /-- The number of $a<\min(\mathit{pad},2^D)$ whose number of digits $1$ lies
    outside the window $I_j=\{a_j,\dots,a_j+j\}$, $a_j=\lfloor(D-j)/2\rfloor$. -/)]
def winCountF (pad D j : ℕ) : ℕ :=
  ((List.range (min pad (2 ^ D))).filter fun a =>
    !decide ((D - j) / 2 ≤ popcN D a) || decide ((D - j) / 2 + j < popcN D a)).length

@[blueprint "uni:gtup-win-count-f-eq"
  (statement := /-- For $2^D\le\mathit{pad}$ it is the number of sets $c\subseteq[D]$ with
    $|c|\notin I_j$. -/)]
theorem winCountF_eq {pad D : ℕ} (h : 2 ^ D ≤ pad) (j : ℕ) :
    winCountF pad D j =
      ((Finset.univ : Finset (Pos D)).filter fun c => c.card ∉ window D j).card := by
  classical
  have hE := isEnum_posListN D
  have hu : (Finset.univ : Finset (Pos D)) = (posListN D).toFinset := by
    ext p
    simp [hE.2 p]
  have hf : (posListN D).toFinset.filter (fun c => c.card ∉ window D j) =
      ((posListN D).filter fun c => decide (c.card ∉ window D j)).toFinset := by
    ext c
    simp
  rw [hu, hf, List.toFinset_card_of_nodup (hE.1.filter _), posListN,
    List.filter_map, List.length_map, winCountF, min_eq_right h]
  refine congrArg List.length (List.filter_congr fun a _ => ?_)
  simp [window, winStart, card_posOf]

@[blueprint "uni:gtup-bud-f"
  (statement := /-- \textbf{The sharp degree budget on numbers}:
    $\sum_{j<D}\min\{\min(\mathit{pad},2^D),\ 2\,\mathrm{winCountF}(\mathit{pad},D,j)\}$. -/)]
def budF (pad D : ℕ) : ℕ :=
  ((List.range D).map fun j => min (min pad (2 ^ D)) (2 * winCountF pad D j)).sum

@[blueprint "uni:gtup-sum-icc-one"
  (statement := /-- $\sum_{j=1}^{D}f(j)=\sum_{j<D}f(j+1)$. -/)]
theorem sum_Icc_one_eq (f : ℕ → ℕ) : ∀ D : ℕ,
    ∑ j ∈ Finset.Icc 1 D, f j = ((List.range D).map fun j => f (j + 1)).sum
  | 0 => rfl
  | D + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_eq f D, List.range_succ,
      List.map_append, List.sum_append]
    simp

@[blueprint "uni:gtup-bud-f-eq"
  (statement := /-- \textbf{The sharp degree budget, computed}: for $2^D\le\mathit{pad}$,
    $\mathrm{budF}(\mathit{pad},D)=\mathrm{bud}(D)$. -/)]
theorem budF_eq {pad D : ℕ} (h : 2 ^ D ≤ pad) : budF pad D = degBudget D := by
  rw [budF, degBudget, sum_Icc_one_eq, min_eq_right h]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  rw [winCountF_eq h, Nat.add_sub_cancel]

variable {nU nV nE d L : ℕ}

@[blueprint "uni:gtup-orb-acts-f"
  (statement := /-- \textbf{The active directions of the orbits on numbers}, in the order of
    the orbits on numbers: for every orbit $(e,i)$ the active directions of the signature of the
    wire $e$. -/)]
def orbActsF (L : ℕ) (ad : AtlasData) (w : NetView) : List (List ℕ) :=
  (orbF (wordsN L ad.1) (wordsN L ad.2.1) w ad.2.2.2).map fun t =>
    actF (sigF (wordsN L ad.1) (wordsN L ad.2.1) w t.1)

@[blueprint "uni:gtup-orb-acts-f-eq"
  (statement := /-- On the data of a network and of an atlas, the active directions on numbers
    are those of the orbits of the enumeration $\mathrm{orbA}$. -/)]
theorem orbActsF_eq (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
    (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) {w : NetView} (hw : NetIs N w)
    {ad : AtlasData} (ha : AtlasIs N A ad) :
    orbActsF L ad w = (orbA N A).map fun ω => (actList ω.signature).map Fin.val := by
  rw [orbActsF, orbF, repF_eq hw ha.wordsU ha.wordsV, List.flatMap_map, List.map_flatMap, orbA,
    List.map_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  have hc : ad.2.2.2.getD e 0 = A.copies (sigA N A e) := by
    rw [ha.2.2.2.1, getD_map_finRange _ _ e.2]
  rw [hc, List.map_map, List.map_map]
  simp only [Function.comp_def, sigF_eq hw ha.wordsU ha.wordsV, actF_sigEnc, List.map_const',
    List.length_range, List.length_finRange]

@[blueprint "uni:gtup-dw-f"
  (statement := /-- The pairs (dimension, sharp cutoff) of the orbits on numbers. -/)]
def dwF (pad : ℕ) (acts : List (List ℕ)) : List (ℕ × ℕ) :=
  acts.map fun a => (a.length, budF pad a.length)

@[blueprint "uni:gtup-dw-f-eq"
  (statement := /-- \textbf{The pairs (dimension, sharp cutoff) computed}: for the active
    directions of a list $o$ of orbits and $2^{d_\omega}\le\mathit{pad}$, they are
    $((d_\omega,\mathrm{bud}(d_\omega)))_{\omega\in o}$. -/)]
theorem dwF_eq {U V E : Type*} {G : Bigraph U V E} (A : TC0SubExp.Atlas.Atlas G d L)
    (os : List A.Orbit) {pad : ℕ} (hpad : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad) :
    dwF pad (os.map fun ω => (actList ω.signature).map Fin.val) =
      os.map fun ω => (A.orbitDim ω, A.sharpCut ω) := by
  rw [dwF, List.map_map]
  refine List.map_congr_left fun ω _ => ?_
  simp only [Function.comp_apply, List.length_map, length_actList]
  rw [budF_eq (hpad ω)]
  rfl

end Cutoffs

/-! ## Read vectors, read budgets and directions on numbers -/

section Directions

open TC0SubExp.Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "uni:gtup-read-vec-f"
  (statement := /-- \textbf{The read vector on numbers}: for the active directions of the orbits
    and the encoded exponents of an index, the sum over the orbits and the local indices $i$ with
    $\mathrm{dir}_\omega(i)=s$ of $(\alpha_\omega)_i$. -/)]
def readVecF (acts : List (List ℕ)) (lamF : List (ℕ × List ℕ)) (s : ℕ) : ℕ :=
  ((acts.zip lamF).map fun q => ((q.1.zip q.2.2).map fun r => if r.1 = s then r.2 else 0).sum).sum

@[blueprint "uni:gtup-act-list-of-fn"
  (statement := /-- The active directions of a signature, as numbers, are
    $(\mathrm{dir}_\sigma(0),\dots,\mathrm{dir}_\sigma(|D_\sigma|-1))$. -/)]
theorem map_val_actList (σ : Sig d L) :
    (actList σ).map Fin.val = List.ofFn fun i => (σ.dir i : ℕ) := by
  refine List.ext_getElem (by simp [length_actList]) fun j h1 h2 => ?_
  rw [List.getElem_map, List.getElem_ofFn]
  have hj : j < σ.active.card := by simpa using h2
  rw [dir_eq_getElem σ ⟨j, hj⟩]

@[blueprint "uni:gtup-read-vec-f-eq"
  (statement := /-- \textbf{The read vector, computed}: for an enumeration $o$ of the orbits,
    $\mathrm{readVecF}$ at the active directions and the encoded index along $o$ is
    $r_s(\lambda)$. -/)]
theorem readVecF_eq (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (lam : A.Index)
    (s : Fin d) :
    readVecF (os.map fun ω => (actList ω.signature).map Fin.val) (encGI A os lam) s =
      A.readVec lam s := by
  rw [readVecF, encGI, List.zip_map', List.map_map, Atlas.readVec, hos.sum_eq]
  refine congrArg List.sum (List.map_congr_left fun ω _ => ?_)
  simp only [Function.comp_apply, map_val_actList, encIdx]
  have hz : ((List.ofFn fun i => (ω.signature.dir i : ℕ)).zip (List.ofFn (lam ω).2)) =
      List.ofFn fun i => ((ω.signature.dir i : ℕ), (lam ω).2 i) := by
    apply List.ext_getElem <;> simp
  rw [hz, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fin.val_inj]

@[blueprint "uni:gtup-enc-tup"
  (statement := /-- A tuple of indices read along the leaves and a list $o$ of the orbits. -/)]
def encTup (A : Atlas G d L) (os : List A.Orbit) {k : ℕ} (lam : Tuple A.Index k) :
    List (List (ℕ × List ℕ)) :=
  (leafList k).map fun p => encGI A os (lam p)

@[blueprint "uni:gtup-read-budget-f"
  (statement := /-- \textbf{The read budget on numbers}: the sum over the entries of a tuple of
    their read vectors. -/)]
def readBudgetF (acts : List (List ℕ)) (t : List (List (ℕ × List ℕ))) (s : ℕ) : ℕ :=
  (t.map fun lamF => readVecF acts lamF s).sum

@[blueprint "uni:gtup-read-budget-f-eq"
  (statement := /-- \textbf{The read budget, computed}: $\mathrm{readBudgetF}$ at the encoded
    tuple is $R_s(\boldsymbol\lambda)$. -/)]
theorem readBudgetF_eq (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) {k : ℕ}
    (lam : Tuple A.Index k) (s : Fin d) :
    readBudgetF (os.map fun ω => (actList ω.signature).map Fin.val) (encTup A os lam) s =
      readBudget A.readVec lam s := by
  rw [readBudgetF, encTup, List.map_map, readBudget, (isEnum_leafList k).sum_eq]
  exact congrArg List.sum (List.map_congr_left fun p _ => readVecF_eq A hos (lam p) s)

@[blueprint "uni:gtup-dir-of-f"
  (statement := /-- \textbf{The direction of a tuple on numbers}: the left fold over the
    directions $s<d$ keeping the first strict minimum of the read budget (as
    $\mathrm{dirOf}$). -/)]
def dirOfF (d : ℕ) (acts : List (List ℕ)) (t : List (List (ℕ × List ℕ))) : ℕ :=
  (List.range d).foldl
    (fun best s => if readBudgetF acts t s < readBudgetF acts t best then s else best) 0

@[blueprint "uni:gtup-dir-of-f-eq"
  (statement := /-- \textbf{The direction, computed}: for an enumeration $o$ of the orbits and a
    tuple $\boldsymbol\lambda$, $\mathrm{dirOfF}$ at the active directions and the encoded
    tuple is the number of $\mathrm{dirOf}(\boldsymbol\lambda)$. -/)]
theorem dirOfF_eq {d' : ℕ} (A : Atlas G (d' + 1) L) {os : List A.Orbit} (hos : IsEnum os) {k : ℕ}
    (lam : Tuple A.Index k) :
    ((dirOf A lam : Fin (d' + 1)) : ℕ) =
      dirOfF (d' + 1) (os.map fun ω => (actList ω.signature).map Fin.val) (encTup A os lam) := by
  set acts := os.map fun ω => (actList ω.signature).map Fin.val
  have hR : ∀ s : Fin (d' + 1), readBudgetF acts (encTup A os lam) s =
      readBudget A.readVec lam s := readBudgetF_eq A hos lam
  rw [dirOfF, ← map_val_finRange, List.foldl_map, dirOf]
  refine (List.foldl_hom Fin.val fun x y => ?_).symm
  simp only [hR]
  split_ifs <;> rfl

end Directions

/-! ## The descent blocks on numbers -/

section Blocks

variable {nE : ℕ}

@[blueprint "uni:gtup-blocks-f"
  (statement := /-- \textbf{The descent blocks on numbers}: for $j<r$ the numbers $x<2n_E$ with
    $x\bmod r=j$, increasing. -/)]
def blocksF (nE r : ℕ) : List (List ℕ) :=
  (List.range r).map fun j => (List.range (2 * nE)).filter fun x => x % r = j

@[blueprint "uni:gtup-idx-of-enum-bits"
  (statement := /-- The index of an endpoint bit in the enumeration of the endpoint bits is its
    number. -/)]
theorem idxOf_enum_bits (x : Fin nE ⊕ Fin nE) :
    @List.idxOf _ instBEqOfDecidableEq x (enum (Fin nE ⊕ Fin nE)) = bitNum nE x := by
  have h := @idxOf_map_inj _ _ instBEqOfDecidableEq _ _ _ (bitNum nE) bitNum_injective x
    (enum (Fin nE ⊕ Fin nE))
  rw [← h, map_bitNum_enum]
  have h2 := List.Nodup.idxOf_getElem (List.nodup_range (n := 2 * nE)) (bitNum nE x)
    (by simpa using bitNum_lt x)
  simpa using h2

@[blueprint "uni:gtup-bs-is-blocks-f"
  (statement := /-- \textbf{The blocks of $\mathrm{blkOf}$ on numbers}: the descent blocks of the
    ordered partition $\mathrm{blkOf}$ of the enumeration of the endpoint bits are represented by
    $\mathrm{blocksF}(n_E,r)$. -/)]
theorem bsIs_blocksF {r : ℕ} (hr : 0 < r) :
    BsIs (descentBlocks (blkOf (enum (Fin nE ⊕ Fin nE)) hr)) (blocksF nE r) := by
  rw [BsIs, descentBlocks, blocksF, List.ofFn_eq_map, ← map_val_finRange r, List.map_map]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro j _ x
  simp only [Function.comp_apply, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
    List.mem_range, decide_eq_true_eq, blkOf, Fin.ext_iff, idxOf_enum_bits]
  exact ⟨fun h => ⟨bitNum_lt x, h⟩, fun h => h.2⟩

@[blueprint "uni:gtup-map-enum-blocks"
  (statement := /-- \textbf{The variable lists of the descent blocks.} The numbers of the
    elements of the descent blocks of $\mathrm{blkOf}$, each listed in the order of its
    enumeration (the lists of the descent in list form, erased by the numbering of the endpoint
    bits), are $\mathrm{blocksF}(n_E,r)$. -/)]
theorem map_enum_descentBlocks {r : ℕ} (hr : 0 < r) :
    (descentBlocks (blkOf (enum (Fin nE ⊕ Fin nE)) hr)).map
        (fun S => ((enum ↥S).map Subtype.val).map (bitNum nE)) = blocksF nE r := by
  rw [descentBlocks, blocksF, List.ofFn_eq_map, ← map_val_finRange r, List.map_map, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [map_val_enum_finset, ← map_bitNum_enum, List.filter_map]
  refine congrArg _ (List.filter_congr fun x _ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, blkOf,
    Fin.ext_iff]
  rw [idxOf_enum_bits]

@[blueprint "uni:gtup-blocks-f-nodup"
  (statement := /-- The blocks on numbers have no repetition and their numbers are below
    $2n_E$. -/)]
theorem blocksF_nodup_lt (r : ℕ) :
    ∀ l ∈ blocksF nE r, l.Nodup ∧ ∀ x ∈ l, x < 2 * nE := by
  intro l hl
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
  exact ⟨List.nodup_range.filter _, fun x hx => List.mem_range.1 (List.mem_filter.1 hx).1⟩

@[blueprint "uni:gtup-ns-f"
  (statement := /-- The numbers $\min(\mathit{pad},2^{|l|})$ of the blocks. -/)]
def nsF (pad : ℕ) (Ls : List (List ℕ)) : List ℕ := Ls.map fun l => min pad (2 ^ l.length)

@[blueprint "uni:gtup-ns-f-eq"
  (statement := /-- If $2^{|l|}\le\mathit{pad}$ for every block, the numbers are $2^{|l|}$. -/)]
theorem nsF_eq {pad : ℕ} {Ls : List (List ℕ)} (h : ∀ l ∈ Ls, 2 ^ l.length ≤ pad) :
    nsF pad Ls = Ls.map fun l => 2 ^ l.length :=
  List.map_congr_left fun l hl => min_eq_right (h l hl)

end Blocks

/-! ## The flat expressions of the levels on numbers -/

section Flat

open TC0SubExp.Atlas

variable {nU nV nE d L : ℕ}

@[blueprint "uni:gtup-flat-expr-f"
  (statement := /-- \textbf{The flat expression on numbers}: the sum over a list of tuples on
    numbers of the expressions $\mathrm{tupleExprF}$ of their representations, each in its
    direction $\mathit{dirF}(t)$. -/)]
def flatExprF (pad S L : ℕ) (w : NetView) (ad : AtlasData)
    (dirF : List (List (ℕ × List ℕ)) → ℕ) (BsF : List (List ℕ))
    (ts : List (List (List (ℕ × List ℕ)))) : FExpr ℕ :=
  .sum (ts.map fun t => tupleExprF pad S L (dirF t) w ad BsF t)

variable (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
  (A : TC0SubExp.Atlas.Atlas N.toBigraph d L)

@[blueprint "uni:gtup-img-flat-expr-f"
  (statement := /-- \textbf{The flat expression of a level in closed form.} For a network over
    $\{0,\dots,n-1\}$-types with its view, the datum of an atlas, cutoffs $w$, descent blocks
    represented by lists, directions $s(\boldsymbol\lambda)$ computed on numbers by
    $\mathit{dirF}$, a cap $S\ge|\mathrm{Rec}(s(\boldsymbol\lambda),\boldsymbol\lambda)|$ and
    the pad hypotheses of `uni:ct2-img-to-expr-tuple-rep-f` and of `uni:gtup-map-enum-tuple`:
    with the enumerations $\mathrm{orbA}$ of the orbits,
    $\mathrm{tupleEnum}(\mathrm{globalIndexEnum})$ of the tuples and
    $\mathrm{tupleRecordsEnumL}$ of the records, the first-order form of the flat expression,
    erased by the numbering of the endpoint bits, is $\mathrm{flatExprF}$ over
    $\mathrm{tuplesF}(\mathit{pad},k,\mathrm{globalIndexF}(\mathit{pad},\mathit{dw}))$. -/)]
theorem img_flatExprF {w : NetView} (hw : NetIs N w) {ad : AtlasData} (ha : AtlasIs N A ad)
    (wc : A.Orbit → ℕ) {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)}
    (hB : BsIs Bs BsF) (dir : Tuple ↥(A.globalIndex wc) Bs.length → Fin d)
    (dirF : List (List (ℕ × List ℕ)) → ℕ)
    (hdir : ∀ lam, dirF (encT A (orbA N A) lam) = dir lam) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (htag : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex wc).card ≤ pad) (hT : (A.globalIndex wc).card ^ 2 ^ Bs.length ≤ pad)
    (hk : 2 ^ Bs.length ≤ pad) (hn : Fintype.card (TreeVar Bs) ≤ pad)
    (hpad' : ∀ (s : Fin d) (g : Fin L), 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (hg : ∀ (s : Fin d) (g : Fin L), 2 ^ A.summedBits s Bs g ≤ pad)
    (hS : ∀ lam, (A.tupleRecords (dir lam) fun p => (lam p).1).card ≤ S) :
    letI : FinEnum A.Orbit := orbEnumL N A ha.2.2.2.2
    letI : FinEnum ↥(A.globalIndex wc) := Enum.globalIndexEnum A wc
    letI : FinEnum (Tuple ↥(A.globalIndex wc) Bs.length) := Enum.tupleEnum _ Bs.length
    letI : ∀ lam : Tuple ↥(A.globalIndex wc) Bs.length,
        FinEnum ↥(A.tupleRecords (dir lam) fun p => (lam p).1) := fun lam =>
      tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) (dir lam) _
    (ofExpr (N.flatExpr A adaptedPerm wc Bs dir)).map (bitNum nE) =
      flatExprF pad S L w ad dirF BsF
        (tuplesF pad Bs.length (globalIndexF pad ((orbA N A).map fun ω => (A.orbitDim ω, wc ω))))
    := by
  have hos := isEnum_orbA ha.2.2.2.2
  let eo : FinEnum A.Orbit := orbEnumL N A ha.2.2.2.2
  let _ : FinEnum ↥(A.globalIndex wc) := Enum.globalIndexEnum A wc
  let _ : FinEnum (Tuple ↥(A.globalIndex wc) Bs.length) := Enum.tupleEnum _ Bs.length
  let _ : ∀ lam : Tuple ↥(A.globalIndex wc) Bs.length,
      FinEnum ↥(A.tupleRecords (dir lam) fun p => (lam p).1) := fun lam =>
    tupleRecordsEnumL A hos (dir lam) _
  have hT' := map_enum_tupleEnum A wc (toList_orbEnumL N A ha.2.2.2.2) Bs.length htag hcard hT hk
  simp only [Network.flatExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map]
  rw [flatExprF, ← hT', List.map_map]
  refine congrArg FExpr.sum (List.map_congr_left fun lam _ => ?_)
  simp only [Function.comp_apply, hdir]
  exact img_toExpr_tupleRepF N A hw ha (dir lam) hB (fun p => (lam p).1) hpad hpad2 hk hn
    (hpad' (dir lam)) (hg (dir lam)) (hS lam)

@[blueprint "uni:gtup-flat-levels-f"
  (statement := /-- \textbf{The flat expressions of all levels on numbers}: for the blocks
    $\mathbf B_1,\dots,\mathbf B_r$ on numbers, the list over $i=0,\dots,r$ of the flat
    expressions of the blocks $\mathbf B_{i+1},\dots,\mathbf B_r$ over the tuples of depth
    $r-i$. -/)]
def flatLevelsF (pad S L : ℕ) (w : NetView) (ad : AtlasData)
    (dirF : List (List (ℕ × List ℕ)) → ℕ) (gi : List (List (ℕ × List ℕ)))
    (BsF : List (List ℕ)) : List (FExpr ℕ) :=
  (List.range (BsF.length + 1)).map fun i =>
    flatExprF pad S L w ad dirF (BsF.drop i) (tuplesF pad (BsF.length - i) gi)

omit N A in
@[blueprint "uni:gtup-flat-levels-f-cons"
  (statement := /-- The levels on numbers of $\mathbf B::\mathbf{Bs}$: the flat expression of
    all the blocks, then the levels of $\mathbf{Bs}$. -/)]
theorem flatLevelsF_cons (pad S L : ℕ) (w : NetView) (ad : AtlasData)
    (dirF : List (List (ℕ × List ℕ)) → ℕ) (gi : List (List (ℕ × List ℕ))) (l : List ℕ)
    (BsF : List (List ℕ)) :
    flatLevelsF pad S L w ad dirF gi (l :: BsF) =
      flatExprF pad S L w ad dirF (l :: BsF) (tuplesF pad (BsF.length + 1) gi) ::
        flatLevelsF pad S L w ad dirF gi BsF := by
  rw [flatLevelsF, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
    flatLevelsF]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  simp

@[blueprint "uni:gtup-img-flat-levels-f"
  (statement := /-- \textbf{The flat expressions of all levels in closed form.} Under the
    hypotheses of `uni:gtup-img-flat-expr-f` for every suffix of the blocks (directions
    $s_k(\boldsymbol\lambda)$ for every depth $k$, computed on numbers by one function
    $\mathit{dirF}$), the first-order forms of the flat expressions of the levels, erased by the
    numbering of the endpoint bits, are $\mathrm{flatLevelsF}$. -/)]
theorem img_flatLevelsF {w : NetView} (hw : NetIs N w) {ad : AtlasData} (ha : AtlasIs N A ad)
    (wc : A.Orbit → ℕ) (dir : (k : ℕ) → Tuple ↥(A.globalIndex wc) k → Fin d)
    (dirF : List (List (ℕ × List ℕ)) → ℕ)
    (hdir : ∀ k lam, dirF (encT A (orbA N A) lam) = dir k lam) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (htag : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex wc).card ≤ pad)
    (hpad' : ∀ (s : Fin d) (g : Fin L), 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (hS : ∀ k lam, (A.tupleRecords (dir k lam) fun p => (lam p).1).card ≤ S)
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)} (hB : BsIs Bs BsF)
    (hT : (A.globalIndex wc).card ^ 2 ^ Bs.length ≤ pad) (hk : 2 ^ Bs.length ≤ pad)
    (hn : ∀ i, Fintype.card (TreeVar (Bs.drop i)) ≤ pad)
    (hg : ∀ i (s : Fin d) (g : Fin L), 2 ^ A.summedBits s (Bs.drop i) g ≤ pad) :
    letI : FinEnum A.Orbit := orbEnumL N A ha.2.2.2.2
    letI : FinEnum ↥(A.globalIndex wc) := Enum.globalIndexEnum A wc
    letI : ∀ k, FinEnum (Tuple ↥(A.globalIndex wc) k) := fun k => Enum.tupleEnum _ k
    letI : ∀ k (lam : Tuple ↥(A.globalIndex wc) k),
        FinEnum ↥(A.tupleRecords (dir k lam) fun p => (lam p).1) := fun k lam =>
      tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) (dir k lam) _
    (N.flatLevels A adaptedPerm wc dir Bs).map (fun e => (ofExpr e).map (bitNum nE)) =
      flatLevelsF pad S L w ad dirF
        (globalIndexF pad ((orbA N A).map fun ω => (A.orbitDim ω, wc ω))) BsF := by
  induction Bs generalizing BsF with
  | nil =>
    cases hB
    have h := img_flatExprF N A hw ha wc (Bs := []) (BsF := []) List.Forall₂.nil (dir 0) dirF
      (hdir 0) hpad hpad2 htag hcard hT hk (hn 0) hpad' (hg 0) (hS 0)
    simp only [Network.flatLevels, List.map_cons, List.map_nil]
    rw [h]
    rfl
  | cons B Bs ih =>
    cases hB with
    | cons hB1 hB2 =>
    rename_i l BsF'
    have hlen : BsF'.length = Bs.length := hB2.length_eq.symm
    have hcard1 : 1 ≤ (A.globalIndex wc).card ∨ (A.globalIndex wc).card = 0 := by omega
    have hT' : (A.globalIndex wc).card ^ 2 ^ Bs.length ≤ pad := by
      refine le_trans ?_ hT
      rcases hcard1 with h1 | h0
      · exact Nat.pow_le_pow_right h1 (Nat.pow_le_pow_right (by norm_num) (by simp))
      · rw [h0, Nat.zero_pow (by positivity), Nat.zero_pow (by positivity)]
    have hk' : 2 ^ Bs.length ≤ pad :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by simp)) hk
    have h := img_flatExprF N A hw ha wc (Bs := B :: Bs) (BsF := l :: BsF')
      (List.Forall₂.cons hB1 hB2) (dir (Bs.length + 1)) dirF (hdir _) hpad hpad2 htag hcard
      hT hk (hn 0) hpad' (hg 0) (hS _)
    simp only [Network.flatLevels, List.map_cons]
    rw [flatLevelsF_cons, h, ih hB2 hT' hk' (fun i => hn (i + 1)) (fun i => hg (i + 1)), hlen]
    rfl

omit N A in
@[blueprint "uni:gtup-img-flat-levels-f-sharp"
  (statement := /-- \textbf{The flat levels of the construction in closed form.} For the sharp
    cutoffs and the directions $\mathrm{dirOf}$ (the instances of `uni:gtup-img-flat-levels-f`):
    the first-order forms of the flat expressions of the levels, erased by the numbering of the
    endpoint bits, are $\mathrm{flatLevelsF}$ at the direction $\mathrm{dirOfF}$ and the global
    indices $\mathrm{globalIndexF}(\mathit{pad},\mathrm{dwF})$, all computed from the active
    directions $\mathrm{orbActsF}(L,\mathit{ad},w)$ of the atlas datum. No input but the view of
    the network, the atlas datum, the blocks on numbers, the pad and the cap $S$. -/)]
theorem img_flatLevelsF_sharp {d' : ℕ} (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
    (A : TC0SubExp.Atlas.Atlas N.toBigraph (d' + 1) L) {w : NetView} (hw : NetIs N w)
    {ad : AtlasData} (ha : AtlasIs N A ad) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (htag : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex A.sharpCut).card ≤ pad)
    (hpad' : ∀ (s : Fin (d' + 1)) (g : Fin L),
      2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (hS : ∀ k (lam : Tuple ↥(A.globalIndex A.sharpCut) k),
      (A.tupleRecords (dirOf A fun p => (lam p).1) fun p => (lam p).1).card ≤ S)
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)} (hB : BsIs Bs BsF)
    (hT : (A.globalIndex A.sharpCut).card ^ 2 ^ Bs.length ≤ pad) (hk : 2 ^ Bs.length ≤ pad)
    (hn : ∀ i, Fintype.card (TreeVar (Bs.drop i)) ≤ pad)
    (hg : ∀ i (s : Fin (d' + 1)) (g : Fin L), 2 ^ A.summedBits s (Bs.drop i) g ≤ pad) :
    letI : FinEnum A.Orbit := orbEnumL N A ha.2.2.2.2
    letI : FinEnum ↥(A.globalIndex A.sharpCut) := Enum.globalIndexEnum A A.sharpCut
    letI : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k) := fun k => Enum.tupleEnum _ k
    letI : ∀ k (lam : Tuple ↥(A.globalIndex A.sharpCut) k),
        FinEnum ↥(A.tupleRecords (dirOf A fun p => (lam p).1) fun p => (lam p).1) :=
      fun _ _ => tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) _ _
    (N.flatLevels A adaptedPerm A.sharpCut (fun _ lam => dirOf A fun p => (lam p).1) Bs).map
        (fun e => (ofExpr e).map (bitNum nE)) =
      flatLevelsF pad S L w ad (dirOfF (d' + 1) (orbActsF L ad w))
        (globalIndexF pad (dwF pad (orbActsF L ad w))) BsF := by
  have hos := isEnum_orbA ha.2.2.2.2
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  rw [orbActsF_eq N A hw ha, dwF_eq A _ hpo]
  exact img_flatLevelsF N A hw ha A.sharpCut (fun _ lam => dirOf A fun p => (lam p).1) _
    (fun _ lam => (dirOfF_eq A hos fun p => (lam p).1).symm) hpad hpad2 htag hcard hpad' hS hB
    hT hk hn hg

end Flat

/-! ## The pad -/

section Pad

open TC0SubExp.Atlas

@[blueprint "uni:gtup-pad-index-of-block"
  (statement := /-- \textbf{The pad of the index lists at the level of the network.} Under the
    hypotheses of `uni:ct-pad-terminal-of-block` ($\mathit{pad}\ge(2^b)^{2(c+1)}$, admissible
    parameters, $2M\le rb$, a bounded atlas): $(2^{d_\omega}+1)^{d_\omega}\le\mathit{pad}$ for
    every orbit and $|\Lambda|^{2^k}\le\mathit{pad}$ for the sharp index set and every depth
    $k\le r$ (from $|\Lambda|^{2^k}\le2^{E_{\mathrm{orb}}}$, $r\,E_{\mathrm{orb}}\le M^+\le
    (c+1)M$ and $2M\le rb$). -/)]
theorem pad_index_of_block {M ℓ d r b c : ℕ} (h : NetAdmissible M ℓ d r)
    (hb : 2 * M ≤ r * b) {U V E : Type*} [Fintype E] {G : Bigraph U V E}
    (A : TC0SubExp.Atlas.Atlas G d (2 ^ ℓ)) (hE : Fintype.card E = M) (hA : A.Bounded c)
    {pad : ℕ} (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad) :
    (∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad) ∧
      ∀ k ≤ r, (A.globalIndex A.sharpCut).card ^ 2 ^ k ≤ pad := by
  have hw := orbitWork_le_block h hb
  have hb2 : b ≤ 2 * (c + 1) * b := by nlinarith
  refine ⟨fun ω => ?_, fun k hk => ?_⟩
  · have hD : A.orbitDim ω ≤ d := by
      have := Finset.card_le_univ ω.signature.active
      simpa using this
    set D := A.orbitDim ω
    have h1 : (2 ^ D + 1) ^ D ≤ 2 ^ (D * (D + 1)) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left (by
        have : 1 ≤ 2 ^ D := Nat.one_le_two_pow
        rw [pow_succ]; omega) _
    have h2 : D * (D + 1) ≤ (8 * d + 1) * 2 ^ d := by
      have h3 : D + 1 ≤ 2 ^ d := lt_of_le_of_lt hD Nat.lt_two_pow_self
      have h4 : D ≤ 8 * d + 1 := by omega
      exact Nat.mul_le_mul h4 h3
    exact le_trans h1 (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpad)
  · have hk2 : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hk
    have hΛ := A.card_globalIndex_sharp_le
    have hO := h.orbit_exponent_le c A.numOrbits (hE ▸ hA.numOrbits_le)
    have hP := h.pad_le c
    have hr := h.depth_pos
    set E0 := A.numOrbits * (d ^ 2 + 3 * d)
    have hE1 : E0 * 2 ^ k ≤ 2 * (c + 1) * b := by
      have h5 : r * (2 * (E0 * 2 ^ k)) ≤ r * (2 * (c + 1) * b) := by
        calc r * (2 * (E0 * 2 ^ k)) ≤ 2 * (r * (2 ^ r * A.numOrbits * (d ^ 2 + 3 * d))) := by
              have : E0 * 2 ^ k ≤ 2 ^ r * A.numOrbits * (d ^ 2 + 3 * d) := by
                calc E0 * 2 ^ k ≤ E0 * 2 ^ r := Nat.mul_le_mul_left _ hk2
                  _ = 2 ^ r * A.numOrbits * (d ^ 2 + 3 * d) := by ring
              nlinarith
          _ ≤ 2 * ((c + 1) * M) := by omega
          _ = (c + 1) * (2 * M) := by ring
          _ ≤ (c + 1) * (r * b) := Nat.mul_le_mul_left _ hb
          _ ≤ r * (2 * (c + 1) * b) := by nlinarith
      have := Nat.le_of_mul_le_mul_left h5 hr
      omega
    calc (A.globalIndex A.sharpCut).card ^ 2 ^ k ≤ (2 ^ E0) ^ 2 ^ k :=
          Nat.pow_le_pow_left hΛ _
      _ = 2 ^ (E0 * 2 ^ k) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 * (c + 1) * b) := Nat.pow_le_pow_right (by norm_num) hE1
      _ ≤ pad := hpad

@[blueprint "uni:gtup-pad-blocks-of-block"
  (statement := /-- \textbf{The pad of the descent blocks.} For $2M\le rb$ with $M=n_E$ and
    $\mathit{pad}\ge2^b$: every block on numbers $l$ of $\mathrm{blocksF}(n_E,r)$ has
    $2^{|l|}\le\mathit{pad}$ (at most $\lceil2M/r\rceil\le b$ elements, by the balance of
    $\mathrm{blkOf}$). -/)]
theorem pad_blocks_of_block {nE r b pad : ℕ} (hr : 0 < r) (hb : 2 * nE ≤ r * b)
    (hpad : 2 ^ b ≤ pad) : ∀ l ∈ blocksF nE r, 2 ^ l.length ≤ pad := by
  intro l hl
  rw [← map_enum_descentBlocks hr] at hl
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hl
  have hc := blkOf_spec (enum (Fin nE ⊕ Fin nE)) (nodup_enum _)
    (fun x => FinEnum.mem_toList x) hr S hS
  have hlen : (((enum ↥S).map Subtype.val).map (bitNum nE)).length = S.card := by
    rw [List.length_map, List.length_map, length_eq_card_of_nodup_complete _ (nodup_enum _)
      (fun x => FinEnum.mem_toList x), Fintype.card_coe]
  have hX : Fintype.card (Fin nE ⊕ Fin nE) = 2 * nE := by simp; ring
  rw [hX] at hc
  have hdiv : (2 * nE + r - 1) / r ≤ b := by
    rw [Nat.div_le_iff_le_mul_add_pred hr]
    omega
  rw [hlen]
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (hc.trans hdiv)) hpad

end Pad

end TC0SubExp.Uniform.Side
