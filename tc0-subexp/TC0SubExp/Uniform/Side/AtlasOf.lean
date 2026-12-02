import Architect
import TC0SubExp.Uniform.Side.Labelling
import TC0SubExp.Atlas.Interface

/-!
# The atlas as a function

Computable twins of the existence statements of `Atlas/Fibers.lean` and `Atlas/Interface.lean`
on top of the computed labelling (`Uniform/Side/Labelling.lean`). The edges and the vertices
are enumerated by duplicate-free lists that contain every element.

* `rankSlot`, `rankSlot_spec`: the rank of an element among the elements with the same label,
  in the order of the list; the conclusion of `Atlas.exists_slots` (it replaces the
  enumeration `Fintype.equivFin` of the library proof).
* `loadL`, `copiesOf`, `copiesOf_eq_sigMax`: the number of copies of a signature, computed
  from the list of the edges (the maximum of the loads of the pairs of words of the edges with
  this signature); it is the library's `sigMax sig (pairLoad …)`.
* `minimalAtlas`, `minimalAtlas_spec`: the conclusion of `Atlas.exists_minimal_atlas`.
* `wordEquiv`: the explicit bijection `[2 ^ ℓ]^d ≃ {0,1}^(ℓ d)` (it replaces
  `Fintype.equivOfCardEq` in `Atlas.exists_labelling_typedLoad_le`).
* `atlasOf`, `atlasOf_spec`, `atlasOf_bounded`: the conclusions of
  `Atlas.exists_minimal_bounded_atlas` and `Atlas.exists_atlas` (`thm:atlasinput`):
  `A.Bounded (4 Δ)`, the hypothesis with which `network_sem` consumes the atlas.
* `atlasOfEnum`, `atlasOfEnum_bounded`: the same for types with `[FinEnum …]` instances.
-/

namespace TC0SubExp.Uniform.Side

open Finset TC0SubExp.Atlas

/-! ## Maxima of lists -/

@[blueprint "uni:side-foldr-max-le"
  (statement := /-- The maximum (with $0$ for the empty list) of a list of natural numbers is
    at most $B$ if and only if every entry is. -/)]
theorem foldr_max_le_iff (l : List ℕ) (B : ℕ) : l.foldr max 0 ≤ B ↔ ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

@[blueprint "uni:side-le-foldr-max"
  (statement := /-- Every entry of a list of natural numbers is at most its maximum. -/)]
theorem le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 :=
  (foldr_max_le_iff l _).mp le_rfl x hx

/-! ## Slots -/

section Slots

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

@[blueprint "uni:side-rank-slot"
  (statement := /-- The rank of $e$ among the elements with the label of $e$, in the order of
    a list $L$: the number of entries $x$ of $L$ with $\mathrm{lab}(x)=\mathrm{lab}(e)$ whose
    first index in $L$ is below that of $e$. -/)]
def rankSlot (xs : List X) (lab : X → Y) (e : X) : ℕ :=
  (xs.filter fun x => lab x = lab e ∧ xs.idxOf x < xs.idxOf e).length

@[blueprint "uni:side-rank-slot-spec"
  (statement := /-- \textbf{Slots, computed} (the conclusion of \texttt{exists\_slots}). For a
    duplicate-free list that contains every element of a finite set $X$ and every map
    $\mathrm{lab}:X\to Y$, the rank is injective on every fiber of $\mathrm{lab}$ and
    $\mathrm{rank}(e)<\#\mathrm{lab}^{-1}(\mathrm{lab}(e))$. -/)]
theorem rankSlot_spec [Fintype X] (xs : List X) (hn : xs.Nodup) (hc : ∀ x, x ∈ xs)
    (lab : X → Y) :
    (∀ e, rankSlot xs lab e < #{x | lab x = lab e}) ∧
      ∀ e e', lab e = lab e' → rankSlot xs lab e = rankSlot xs lab e' → e = e' := by
  /- Step 1: the rank is the library's count `#{x | lab x = lab e ∧ idx x < idx e}` for the
  index `idx = idxOf` in the list, which is injective since the list is complete. -/
  let idx : X → ℕ := fun e => xs.idxOf e
  have hidx : Function.Injective idx := fun e e' h => (List.idxOf_inj (hc e)).mp h
  have hr : ∀ e, rankSlot xs lab e = #{x | lab x = lab e ∧ idx x < idx e} := fun e =>
    length_filter_eq_card xs hn hc (fun x => lab x = lab e ∧ idx x < idx e)
  /- Step 2: the library's proof. -/
  refine ⟨fun e => ?_, fun e e' hl hs => ?_⟩
  · rw [hr]
    exact card_filter_lt_card idx (fun x => lab x = lab e) e rfl
  have hs' : #{x | lab x = lab e ∧ idx x < idx e} = #{x | lab x = lab e' ∧ idx x < idx e'} := by
    rw [← hr, ← hr]
    exact hs
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hidx h)) with h | h
  · have hlt := card_filter_lt_of_lt idx (fun x => lab x = lab e) e e' rfl h
    rw [hl] at hlt hs'
    exact absurd hs' hlt.ne
  · have hlt := card_filter_lt_of_lt idx (fun x => lab x = lab e') e' e rfl h
    rw [← hl] at hlt hs'
    exact absurd hs'.symm hlt.ne

end Slots

/-! ## The minimal atlas -/

section Minimal

variable {U V E : Type*} {d L : ℕ}

@[blueprint "uni:side-load-l"
  (statement := /-- The load of an ordered pair of words, computed from the list of the
    edges. -/)]
def loadL (G : Bigraph U V E) (es : List E) (ℓU : U → Word d L) (ℓV : V → Word d L)
    (a b : Word d L) : ℕ :=
  (es.filter fun e => ℓU (G.src e) = a ∧ ℓV (G.tgt e) = b).length

@[blueprint "uni:side-copies-of"
  (statement := /-- The number of copies of a signature $\sigma$, computed from the list of
    the edges: the maximum of the loads $m_{ab}$ of the pairs of words $(a,b)$ of the edges
    with $\sigma(a,b)=\sigma$ (and $0$ if there is none). -/)]
def copiesOf (G : Bigraph U V E) (es : List E) (ℓU : U → Word d L) (ℓV : V → Word d L)
    (σ : Sig d L) : ℕ :=
  ((es.filter fun e => sig (ℓU (G.src e)) (ℓV (G.tgt e)) = σ).map
    fun e => loadL G es ℓU ℓV (ℓU (G.src e)) (ℓV (G.tgt e))).foldr max 0

@[blueprint "uni:side-load-l-eq"
  (statement := /-- For a duplicate-free complete list of the edges, the computed load is the
    load. -/)]
theorem loadL_eq [Fintype E] (G : Bigraph U V E) (es : List E) (hn : es.Nodup)
    (hc : ∀ e, e ∈ es) (ℓU : U → Word d L) (ℓV : V → Word d L) (a b : Word d L) :
    loadL G es ℓU ℓV a b = pairLoad G ℓU ℓV a b :=
  length_filter_eq_card es hn hc (fun e => ℓU (G.src e) = a ∧ ℓV (G.tgt e) = b)

@[blueprint "uni:side-copies-of-eq"
  (statement := /-- For a duplicate-free complete list of the edges, the computed number of
    copies of $\sigma$ is the signature maximum of the loads,
    $\max\{m_{ab}:\ \sigma(a,b)=\sigma\}$: pairs of words without an edge have load $0$. -/)]
theorem copiesOf_eq_sigMax [Fintype E] (G : Bigraph U V E) (es : List E) (hn : es.Nodup)
    (hc : ∀ e, e ∈ es) (ℓU : U → Word d L) (ℓV : V → Word d L) (σ : Sig d L) :
    copiesOf G es ℓU ℓV σ = sigMax sig (pairLoad G ℓU ℓV) σ := by
  apply le_antisymm
  · /- Step 1: every listed load is a load of a pair of signature `σ`. -/
    rw [copiesOf, foldr_max_le_iff]
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hσ : sig (ℓU (G.src e)) (ℓV (G.tgt e)) = σ := by
      simpa using (List.mem_filter.mp he).2
    rw [loadL_eq G es hn hc, ← hσ]
    exact le_sigMax sig _ _ _
  · /- Step 2: a pair of signature `σ` with a positive load has an edge, whose load is
    listed. -/
    unfold sigMax
    refine Finset.sup_le fun p hp => ?_
    have hpσ : sig p.1 p.2 = σ := (Finset.mem_filter.mp hp).2
    rcases Nat.eq_zero_or_pos (pairLoad G ℓU ℓV p.1 p.2) with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    have he' : ℓU (G.src e) = p.1 ∧ ℓV (G.tgt e) = p.2 := by
      simpa using (Finset.mem_filter.mp he).2
    apply le_foldr_max
    refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hc e, ?_⟩, ?_⟩
    · rw [he'.1, he'.2]
      simpa using hpσ
    · rw [he'.1, he'.2, loadL_eq G es hn hc]

@[blueprint "uni:side-rank-slot-lt-copies"
  (statement := /-- The rank of an edge among the edges with the same pair of words is less
    than the computed number of copies of its signature. -/)]
theorem rankSlot_lt_copiesOf [DecidableEq E] (G : Bigraph U V E) (es : List E) (hn : es.Nodup)
    (hc : ∀ e, e ∈ es) (ℓU : U → Word d L) (ℓV : V → Word d L) (e : E) :
    rankSlot es (fun x => (ℓU (G.src x), ℓV (G.tgt x))) e
      < copiesOf G es ℓU ℓV (sig (ℓU (G.src e)) (ℓV (G.tgt e))) := by
  let : Fintype E := ⟨⟨es, hn⟩, hc⟩
  refine lt_of_lt_of_le ((rankSlot_spec es hn hc _).1 e) ?_
  have h : #{x : E | (ℓU (G.src x), ℓV (G.tgt x)) = (ℓU (G.src e), ℓV (G.tgt e))}
      = pairLoad G ℓU ℓV (ℓU (G.src e)) (ℓV (G.tgt e)) := by
    unfold pairLoad
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    simp
  rw [h, copiesOf_eq_sigMax G es hn hc]
  exact le_sigMax sig _ _ _

@[blueprint "uni:side-minimal-atlas"
  (statement := /-- The computed minimal atlas of a labelling: the copies of a signature are
    the computed signature maximum of the loads, and the slot of an edge is its rank among the
    edges with the same pair of words, in the order of the list of the edges. -/)]
def minimalAtlas [DecidableEq E] (G : Bigraph U V E) (es : List E) (hn : es.Nodup)
    (hc : ∀ e, e ∈ es) (ℓU : U → Word d L) (ℓV : V → Word d L) : Atlas G d L where
  labU := ℓU
  labV := ℓV
  copies := copiesOf G es ℓU ℓV
  slot := rankSlot es fun x => (ℓU (G.src x), ℓV (G.tgt x))
  slot_lt e := rankSlot_lt_copiesOf G es hn hc ℓU ℓV e
  slot_inj e e' h1 h2 h3 :=
    letI : Fintype E := ⟨⟨es, hn⟩, hc⟩
    (rankSlot_spec es hn hc _).2 e e' (Prod.ext h1 h2) h3

@[blueprint "uni:side-minimal-atlas-spec"
  (statement := /-- \textbf{Minimal atlas, computed} (the conclusion of
    \texttt{exists\_minimal\_atlas}). The computed atlas has the given labelling and is
    minimal: $c_\sigma=\max\{m_{ab}:\ \sigma(a,b)=\sigma\}$ for every signature. -/)]
theorem minimalAtlas_spec [DecidableEq E] [Fintype E] (G : Bigraph U V E) (es : List E)
    (hn : es.Nodup) (hc : ∀ e, e ∈ es) (ℓU : U → Word d L) (ℓV : V → Word d L) :
    (minimalAtlas G es hn hc ℓU ℓV).labU = ℓU ∧ (minimalAtlas G es hn hc ℓU ℓV).labV = ℓV ∧
      (minimalAtlas G es hn hc ℓU ℓV).IsMinimal :=
  ⟨rfl, rfl, fun σ => copiesOf_eq_sigMax G es hn hc ℓU ℓV σ⟩

end Minimal

/-! ## The atlas -/

@[blueprint "uni:side-word-equiv"
  (statement := /-- The explicit bijection $[2^\ell]^d\cong\{0,1\}^{\ell d}$: a word is read
    as a number in base $2^\ell$ ($\{0,\dots,2^{\ell d}-1\}$) and written in binary. -/)]
def wordEquiv (d ℓ : ℕ) : Word d (2 ^ ℓ) ≃ (Fin (ℓ * d) → Bool) :=
  finFunctionFinEquiv.trans ((finCongr (pow_mul 2 ℓ d).symm).trans (binEquiv (ℓ * d)))

section AtlasOf

variable {U V E : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq E]

@[blueprint "uni:side-atlas-lab-u"
  (statement := /-- The words of the vertices of $U$: the computed unstratified labelling
    with $\ell d$ binary coordinates, carried to $[2^\ell]^d$ by the explicit bijection. -/)]
def atlasLabU (G : Bigraph U V E) (es : List E) (us : List U) (d ℓ : ℕ) :
    U → Word d (2 ^ ℓ) :=
  fun u => (wordEquiv d ℓ).symm (labelU G (fun _ : E => ()) es us [()] (ℓ * d) u)

@[blueprint "uni:side-atlas-lab-v"
  (statement := /-- The words of the vertices of $V$: the computed unstratified labelling
    with $\ell d$ binary coordinates, carried to $[2^\ell]^d$ by the explicit bijection. -/)]
def atlasLabV (G : Bigraph U V E) (es : List E) (us : List U) (vs : List V) (d ℓ : ℕ) :
    V → Word d (2 ^ ℓ) :=
  fun v => (wordEquiv d ℓ).symm (labelV G (fun _ : E => ()) es us vs [()] (ℓ * d) v)

@[blueprint "uni:side-atlas-of"
  (statement := /-- \textbf{The computed atlas.} For duplicate-free complete lists of the
    edges and the vertices: the computed labelling by words of $[2^\ell]^d$ and its computed
    minimal atlas. -/)]
def atlasOf (G : Bigraph U V E) (es : List E) (hn : es.Nodup) (hc : ∀ e, e ∈ es)
    (us : List U) (vs : List V) (d ℓ : ℕ) : Atlas G d (2 ^ ℓ) :=
  minimalAtlas G es hn hc (atlasLabU G es us d ℓ) (atlasLabV G es us vs d ℓ)

variable [Finite U] [Finite V] [Fintype E]

@[blueprint "uni:side-atlas-of-spec"
  (statement := /-- \textbf{Bounded minimal atlas, computed} (the conclusion of
    \texttt{exists\_minimal\_bounded\_atlas}). For every bipartite multigraph of maximum
    degree at most $\Delta$ with $M$ edges, every $d$ and every $L=2^\ell$ ($K=L^d$), and
    duplicate-free complete lists of the edges and the vertices, the computed atlas is
    minimal, every ordered pair of words has load $m_{ab}\le\lfloor M/K^2\rfloor+4\Delta$,
    and it is bounded with the constant $c=4\Delta$. -/)]
theorem atlasOf_spec (G : Bigraph U V E) (Δ d ℓ : ℕ) (hΔ : G.MaxDegLE Δ) (es : List E)
    (hn : es.Nodup) (hc : ∀ e, e ∈ es) (us : List U) (hun : us.Nodup) (huc : ∀ u, u ∈ us)
    (vs : List V) (hvn : vs.Nodup) (hvc : ∀ v, v ∈ vs) :
    (atlasOf G es hn hc us vs d ℓ).IsMinimal ∧ (atlasOf G es hn hc us vs d ℓ).Bounded (4 * Δ) ∧
      ∀ a b, (atlasOf G es hn hc us vs d ℓ).load a b
        ≤ Fintype.card E / ((2 ^ ℓ) ^ d) ^ 2 + 4 * Δ := by
  /- Step 1: the computed labelling for the `2 ^ (ℓ d)` words of `[2 ^ ℓ]^d`. -/
  obtain ⟨hload, -⟩ := labelling_load_le_spec G Δ (ℓ * d) hΔ (wordEquiv d ℓ) es hn hc us hun
    huc vs hvn hvc
  rw [pow_mul 2 ℓ d] at hload
  /- Step 2: the computed minimal completion of this labelling. -/
  have hmin : (atlasOf G es hn hc us vs d ℓ).IsMinimal :=
    (minimalAtlas_spec G es hn hc (atlasLabU G es us d ℓ) (atlasLabV G es us vs d ℓ)).2.2
  /- Step 3: the numbers of copies are signature maxima of the loads; the block balance. -/
  have hcopies : ∀ σ, (atlasOf G es hn hc us vs d ℓ).copies σ
      ≤ Fintype.card E / ((2 ^ ℓ) ^ d) ^ 2 + 4 * Δ := fun σ => by
    rw [hmin σ]
    exact sigMax_le sig _ _ hload σ
  exact ⟨hmin, Atlas.Bounded.of_copies_le _ _ hcopies, hload⟩

@[blueprint "uni:side-atlas-of-bounded"
  (statement := /-- \textbf{Atlas input, computed} (the conclusion of \texttt{exists\_atlas},
    Theorem \texttt{thm:atlasinput}). The computed atlas is bounded with the constant
    $c=4\Delta$: at most $\lfloor M/K^2\rfloor+4\Delta$ copies of every signature,
    $N\le M+4\Delta K^2$ cells and at most $(M+4\Delta K^2)/L$ row and column positions in
    every physical block. -/)]
theorem atlasOf_bounded (G : Bigraph U V E) (Δ d ℓ : ℕ) (hΔ : G.MaxDegLE Δ) (es : List E)
    (hn : es.Nodup) (hc : ∀ e, e ∈ es) (us : List U) (hun : us.Nodup) (huc : ∀ u, u ∈ us)
    (vs : List V) (hvn : vs.Nodup) (hvc : ∀ v, v ∈ vs) :
    (atlasOf G es hn hc us vs d ℓ).Bounded (4 * Δ) :=
  (atlasOf_spec G Δ d ℓ hΔ es hn hc us hun huc vs hvn hvc).2.1

end AtlasOf

/-! ## Enumerable types -/

section Enum

variable {U V E : Type*} [FinEnum U] [FinEnum V] [FinEnum E]

@[blueprint "uni:side-atlas-of-enum"
  (statement := /-- The computed atlas for finite enumerable sets of vertices and edges,
    with their enumerations as the lists. -/)]
def atlasOfEnum (G : Bigraph U V E) (d ℓ : ℕ) : Atlas G d (2 ^ ℓ) :=
  atlasOf G (FinEnum.toList E) FinEnum.nodup_toList FinEnum.mem_toList (FinEnum.toList U)
    (FinEnum.toList V) d ℓ

@[blueprint "uni:side-atlas-of-enum-bounded"
  (statement := /-- \textbf{Atlas input, computed, enumerable types} (the conclusion of
    \texttt{exists\_atlas}). For finite enumerable vertex and edge sets and a bipartite
    multigraph of maximum degree at most $\Delta$, the computed atlas is bounded with the
    constant $c=4\Delta$. -/)]
theorem atlasOfEnum_bounded (G : Bigraph U V E) (Δ d ℓ : ℕ) (hΔ : G.MaxDegLE Δ) :
    (atlasOfEnum G d ℓ).Bounded (4 * Δ) :=
  atlasOf_bounded G Δ d ℓ hΔ _ _ _ _ FinEnum.nodup_toList FinEnum.mem_toList _
    FinEnum.nodup_toList FinEnum.mem_toList

end Enum

end TC0SubExp.Uniform.Side
