import TC0SubExp.Uniform.Side.TupleEnumF
import TC0SubExp.Uniform.Cert.Lift

/-!
# The first-order data of the parent identities of the lifting step

The certificate `LiftU.P.parent.gen_polyTime` (`Uniform/Cert/LiftCert.lean`) takes, for one
parent tuple $\boldsymbol\lambda$ of a level $D_1::\mathbf{Bs}$ of the descent, the layout views
of the physical layouts of three directions (the direction $s(\boldsymbol\lambda)$ of the parent
and the directions $s'(\boldsymbol\lambda_L)$, $s'(\boldsymbol\lambda_R)$ of its halves) along
the numbering `bitNum` of the endpoint bits, the lists of the views of the terms of five tuple
representations in their enumerations, the view of the moved set $D_1$ and $2^{|D_1|}$. This
module computes all of them from the view `w` of the network, the datum `ad` of the atlas, the
pad, the cap `S` and the block lists, for the tuple at a position `j` of the list of the parent
tuples on numbers `ldTuples` (the order of `Enum.tupleEnum (Enum.globalIndexEnum A sharpCut)`),
and proves the equations:

* the parent tuple at a position (`ldLam`, clamped to the last tuple: every position names a
  tuple, so that the data form a total family) and its encoding (`encT_ldLam`);
* the halves of an encoded tuple (`encT_left`, `encT_right`: `take`/`drop` of $2^k$ entries);
* the directions (`ldDir_eq`, through `dirOfF_eq` and `orbActsF_eq`);
* the lists of the term views (`ldTV_eq`, through `tupleRecsF_eq`);
* the moved set (`finsetView_moveSet_bitNum`) and its size.
-/

namespace TC0SubExp.Uniform.Side

open Kernel
open TC0SubExp.Atlas Atlas CertFO Certified Lift Certified.LiftU

/-! ## First-order functions -/

section Defs

@[blueprint "uni:ldata-tuples"
  (statement := /-- The tuples of length $2^k$ on numbers for the sharp cutoffs, from the view
    of the network and the datum of the atlas. -/)]
def ldTuples (pad L k : ℕ) (ad : AtlasData) (w : NetView) : List (List (List (ℕ × List ℕ))) :=
  tuplesF pad k (globalIndexF pad (dwF pad (orbActsF L ad w)))

@[blueprint "uni:ldata-tup"
  (statement := /-- The tuple on numbers at the position $j$ (clamped to the last one). -/)]
def ldTup (pad L k : ℕ) (ad : AtlasData) (w : NetView) (j : ℕ) : List (List (ℕ × List ℕ)) :=
  (ldTuples pad L k ad w).getD (min j ((ldTuples pad L k ad w).length - 1)) []

@[blueprint "uni:ldata-dir"
  (statement := /-- The direction of an encoded tuple: $\mathrm{dirOfF}$ at the active
    directions of the orbits. -/)]
def ldDir (d L : ℕ) (ad : AtlasData) (w : NetView) (t : List (List (ℕ × List ℕ))) : ℕ :=
  dirOfF d (orbActsF L ad w) t

@[blueprint "uni:ldata-tv"
  (statement := /-- The list of the views of the terms of a tuple representation in the
    direction $s$ for the blocks $\mathit{BsF}$ and the encoded tuple: the views
    $\mathrm{tupleViewF}$ of the families of records on numbers. -/)]
def ldTV (pad S L s : ℕ) (w : NetView) (ad : AtlasData) (BsF : List (List ℕ))
    (lamFs : List (List (ℕ × List ℕ))) : TView :=
  (tupleRecsF pad S (ovsF pad L s ad w) lamFs).map
    (tupleViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) BsF (ovsF pad L s ad w) lamFs)

@[blueprint "uni:ldata-half-l"
  (statement := /-- The left half of an encoded tuple: its first $\min(\mathit{pad},2^k)$
    entries. -/)]
def ldHalfL (pad k : ℕ) (t : List (List (ℕ × List ℕ))) : List (List (ℕ × List ℕ)) :=
  t.take (min pad (2 ^ k))

@[blueprint "uni:ldata-half-r"
  (statement := /-- The right half of an encoded tuple: the rest. -/)]
def ldHalfR (pad k : ℕ) (t : List (List (ℕ × List ℕ))) : List (List (ℕ × List ℕ)) :=
  t.drop (min pad (2 ^ k))

@[blueprint "uni:ldata-pl"
  (statement := /-- The layout view of the physical blocks of a direction from the datum of the
    atlas. -/)]
def ldPL (L s : ℕ) (w : NetView) (ad : AtlasData) : LView :=
  physLView L s w (wordsN L ad.1) (wordsN L ad.2.1)

@[blueprint "uni:ldata-p-f"
  (statement := /-- The images of the expressions of the representations of the tuples of length
    $2^{|\mathit{BsF}|}$ in their own directions, for the blocks $\mathit{BsF}$: the closed form
    $\mathrm{tupleExprF}$ at every tuple on numbers. -/)]
def ldPF (pad S L d : ℕ) (ad : AtlasData) (w : NetView) (BsF : List (List ℕ)) : List (FExpr ℕ) :=
  (ldTuples pad L BsF.length ad w).map fun t => tupleExprF pad S L (ldDir d L ad w t) w ad BsF t

@[blueprint "uni:ldata-gp-f"
  (statement := /-- For every parent tuple on numbers of the level $l::\mathit{BsF}$, the images
    of the representations of its two halves in their own directions. -/)]
def ldGPF (pad S L d : ℕ) (ad : AtlasData) (w : NetView) (BsF : List (List ℕ)) :
    List (FExpr ℕ × FExpr ℕ) :=
  (ldTuples pad L (BsF.length + 1) ad w).map fun t =>
    (tupleExprF pad S L (ldDir d L ad w (ldHalfL pad BsF.length t)) w ad BsF
        (ldHalfL pad BsF.length t),
      tupleExprF pad S L (ldDir d L ad w (ldHalfR pad BsF.length t)) w ad BsF
        (ldHalfR pad BsF.length t))

end Defs

/-! ## Tuples and their halves -/

section Tuples

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "uni:ldata-zero-index"
  (statement := /-- The zero index $(0,0)_\omega$ lies in every global index set. -/)]
theorem zero_mem_globalIndex (A : TC0SubExp.Atlas.Atlas G d L) (w : A.Orbit → ℕ) :
    (fun _ => ((0 : ℕ), fun _ => (0 : ℕ)) : A.Index) ∈ A.globalIndex w := by
  simp [Atlas.globalIndex, Kernel.tagIndex]

@[blueprint "uni:ldata-zero-tuple"
  (statement := /-- The constant tuple of the zero index. -/)]
def zeroTuple (A : TC0SubExp.Atlas.Atlas G d L) (w : A.Orbit → ℕ) (k : ℕ) :
    Tuple ↥(A.globalIndex w) k :=
  fun _ => ⟨fun _ => (0, fun _ => 0), zero_mem_globalIndex A w⟩

@[blueprint "uni:ldata-lam"
  (statement := /-- The tuple at the position $j$ of an enumeration of the tuples (clamped to
    the last one). -/)]
noncomputable def ldLam (A : TC0SubExp.Atlas.Atlas G d L) (w : A.Orbit → ℕ) (k : ℕ)
    [FinEnum (Tuple ↥(A.globalIndex w) k)] (j : ℕ) : Tuple ↥(A.globalIndex w) k :=
  (enum (Tuple ↥(A.globalIndex w) k)).getD
    (min j ((enum (Tuple ↥(A.globalIndex w) k)).length - 1)) (zeroTuple A w k)

@[blueprint "uni:ldata-enum-eq-map-range"
  (statement := /-- A map over an enumeration of the tuples is the map over the positions of the
    tuples $\mathrm{ldLam}$. -/)]
theorem map_enum_eq_map_range_ldLam {β : Type*} (A : TC0SubExp.Atlas.Atlas G d L)
    (w : A.Orbit → ℕ) (k : ℕ) [FinEnum (Tuple ↥(A.globalIndex w) k)]
    (f : Tuple ↥(A.globalIndex w) k → β) :
    (enum (Tuple ↥(A.globalIndex w) k)).map f =
      (List.range (enum (Tuple ↥(A.globalIndex w) k)).length).map fun j => f (ldLam A w k j) := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range, ldLam]
  have hj : j < (enum (Tuple ↥(A.globalIndex w) k)).length := by simpa using h₁
  rw [min_eq_left (by omega), List.getD_eq_getElem _ _ hj]

@[blueprint "uni:ldata-enc-t-succ"
  (statement := /-- The encoding of a tuple of length $2^{k+1}$ is the encoding of its left half
    followed by the encoding of its right half. -/)]
theorem encT_succ (A : TC0SubExp.Atlas.Atlas G d L) (os : List A.Orbit) {w : A.Orbit → ℕ}
    {k : ℕ} (lam : Tuple ↥(A.globalIndex w) (k + 1)) :
    encT A os lam = encT A os (Tuple.left lam) ++ encT A os (Tuple.right lam) := by
  change List.map (fun p : Leaf k ⊕ Leaf k => encGI A os (lam p).1)
    (List.map Sum.inl (leafList k) ++ List.map Sum.inr (leafList k)) = _
  rw [List.map_append, List.map_map, List.map_map]
  rfl

@[blueprint "uni:ldata-enc-t-left"
  (statement := /-- The encoding of the left half of a tuple is the first $2^k$ entries of the
    encoding of the tuple. -/)]
theorem encT_left (A : TC0SubExp.Atlas.Atlas G d L) (os : List A.Orbit) {w : A.Orbit → ℕ}
    {k : ℕ} (lam : Tuple ↥(A.globalIndex w) (k + 1)) {pad : ℕ} (hk : 2 ^ k ≤ pad) :
    (encT A os lam).take (min pad (2 ^ k)) = encT A os (Tuple.left lam) := by
  rw [min_eq_right hk, encT_succ, List.take_left' (by simp [encT, length_leafList])]

@[blueprint "uni:ldata-enc-t-right"
  (statement := /-- The encoding of the right half of a tuple is the rest of the encoding of the
    tuple. -/)]
theorem encT_right (A : TC0SubExp.Atlas.Atlas G d L) (os : List A.Orbit) {w : A.Orbit → ℕ}
    {k : ℕ} (lam : Tuple ↥(A.globalIndex w) (k + 1)) {pad : ℕ} (hk : 2 ^ k ≤ pad) :
    (encT A os lam).drop (min pad (2 ^ k)) = encT A os (Tuple.right lam) := by
  rw [min_eq_right hk, encT_succ, List.drop_left' (by simp [encT, length_leafList])]

end Tuples

/-! ## The network: tuples, directions, views -/

section Network

variable {nU nV nE d' L : ℕ} {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)}
  {A : TC0SubExp.Atlas.Atlas N.toBigraph (d' + 1) L} {w : NetView} {ad : AtlasData}

@[blueprint "uni:ldata-enc-t-lam"
  (statement := /-- \textbf{The parent tuple at a position, encoded.} Under the pad hypotheses
    of `uni:gtup-map-enum-tuple`: the encoding of $\mathrm{ldLam}(j)$ in the enumeration
    $\mathrm{tupleEnum}(\mathrm{globalIndexEnum}\,A\,\mathrm{sharpCut},k)$ is the tuple on
    numbers at the position $j$, and the numbers of tuples agree. -/)]
theorem encT_ldLam (hw : NetIs N w) (ha : AtlasIs N A ad) (k : ℕ) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (htag : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex A.sharpCut).card ≤ pad)
    (hT : (A.globalIndex A.sharpCut).card ^ 2 ^ k ≤ pad) (hk : 2 ^ k ≤ pad) :
    letI : FinEnum A.Orbit := orbEnumL N A ha.2.2.2.2
    letI : FinEnum ↥(A.globalIndex A.sharpCut) := Enum.globalIndexEnum A A.sharpCut
    letI : FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k) := Enum.tupleEnum _ k
    (enum (Tuple ↥(A.globalIndex A.sharpCut) k)).length = (ldTuples pad L k ad w).length ∧
      ∀ j, encT A (orbA N A) (ldLam A A.sharpCut k j) = ldTup pad L k ad w j := by
  let _ : FinEnum A.Orbit := orbEnumL N A ha.2.2.2.2
  let _ : FinEnum ↥(A.globalIndex A.sharpCut) := Enum.globalIndexEnum A A.sharpCut
  let _ : FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k) := Enum.tupleEnum _ k
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have hmap := map_enum_tupleEnum A A.sharpCut (toList_orbEnumL N A ha.2.2.2.2) k htag hcard hT
    hk
  rw [← dwF_eq A (orbA N A) hpo, ← orbActsF_eq N A hw ha] at hmap
  have hlen : (enum (Tuple ↥(A.globalIndex A.sharpCut) k)).length =
      (ldTuples pad L k ad w).length := by
    rw [ldTuples, ← hmap, List.length_map]
    rfl
  refine ⟨hlen, fun j => ?_⟩
  have hne : 0 < (enum (Tuple ↥(A.globalIndex A.sharpCut) k)).length :=
    List.length_pos_of_mem (mem_enum (zeroTuple A A.sharpCut k))
  have hj : min j ((enum (Tuple ↥(A.globalIndex A.sharpCut) k)).length - 1) <
      (enum (Tuple ↥(A.globalIndex A.sharpCut) k)).length := by omega
  rw [ldLam, ldTup, ← hlen, List.getD_eq_getElem _ _ hj,
    List.getD_eq_getElem _ _ (by rw [← hlen]; exact hj)]
  have he : (ldTuples pad L k ad w) = (enum (Tuple ↥(A.globalIndex A.sharpCut) k)).map
      (encT A (orbA N A)) := by rw [ldTuples, ← hmap]; rfl
  simp only [he, List.getElem_map]

@[blueprint "uni:ldata-map-enum-tuples"
  (statement := /-- \textbf{A map over the tuples is a map over the tuples on numbers.} Under the
    pad hypotheses of `uni:gtup-map-enum-tuple`, a function of the tuples that is a function $g$
    of their encodings, mapped over the enumeration, is $g$ mapped over $\mathrm{ldTuples}$. -/)]
theorem map_enum_ldTuples {β : Type*} (hw : NetIs N w) (ha : AtlasIs N A ad) (k : ℕ) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (htag : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex A.sharpCut).card ≤ pad)
    (hT : (A.globalIndex A.sharpCut).card ^ 2 ^ k ≤ pad) (hk : 2 ^ k ≤ pad)
    (f : Tuple ↥(A.globalIndex A.sharpCut) k → β) (g : List (List (ℕ × List ℕ)) → β)
    (hfg : ∀ lam, f lam = g (encT A (orbA N A) lam)) :
    (@Certified.enum _ (@Enum.tupleEnum _ (@Enum.globalIndexEnum _ _ _ _ _ _ A A.sharpCut
      (orbEnumL N A ha.2.2.2.2)) k)).map f = (ldTuples pad L k ad w).map g := by
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have hmap := @map_enum_tupleEnum _ _ _ _ _ _ A A.sharpCut (orbEnumL N A ha.2.2.2.2) _
    (toList_orbEnumL N A ha.2.2.2.2) k pad htag hcard hT hk
  rw [← dwF_eq A (orbA N A) hpo, ← orbActsF_eq N A hw ha] at hmap
  rw [ldTuples, ← hmap, List.map_map]
  exact List.map_congr_left fun lam _ => hfg lam

@[blueprint "uni:ldata-dir-eq"
  (statement := /-- \textbf{The direction of a tuple, computed} from its encoding. -/)]
theorem ldDir_eq (hw : NetIs N w) (ha : AtlasIs N A ad) {k : ℕ}
    (lam : Tuple ↥(A.globalIndex A.sharpCut) k) :
    ((dirOf A fun p => (lam p).1 : Fin (d' + 1)) : ℕ) =
      ldDir (d' + 1) L ad w (encT A (orbA N A) lam) := by
  rw [ldDir, orbActsF_eq N A hw ha]
  exact dirOfF_eq A (isEnum_orbA ha.2.2.2.2) fun p => (lam p).1

@[blueprint "uni:ldata-tv-eq"
  (statement := /-- \textbf{The views of the terms of a tuple representation, computed.} For a
    direction $s$, blocks $\mathbf{Bs}$ represented by $\mathit{BsF}$ and a tuple
    $\boldsymbol\lambda$, with the pad hypotheses of `uni:ct2-img-to-expr-tuple-rep-f` and at
    most $S$ families of records: the views of the terms in the order of
    $\mathrm{tupleRecordsEnumL}$ are $\mathrm{ldTV}$ at the encoded tuple. -/)]
theorem ldTV_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin (d' + 1))
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)}
    (lam : Tuple A.Index Bs.length) {pad S : ℕ}
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad) (hS : (A.tupleRecords s lam).card ≤ S) :
    (@Certified.enum _ (tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) s lam)).map
        (fun ρ => tupleViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) BsF (ovsF pad L s ad w)
          ((leafList Bs.length).map fun p => (orbA N A).map fun ω => encIdx (lam p ω))
          ((leafList Bs.length).map fun p => (orbA N A).map fun ω => encRec (ρ.1 p ω))) =
      ldTV pad S L s w ad BsF
        ((leafList Bs.length).map fun p => (orbA N A).map fun ω => encIdx (lam p ω)) := by
  have hos := isEnum_orbA ha.2.2.2.2
  have hov := forall₂_ovsF hw ha s hpo
  rw [ldTV, tupleRecsF_eq A hos s lam (hov.imp fun _ _ h => ⟨h.1, h.2.1⟩) hpad2 hS,
    ← enum_tupleRecordsEnumL, List.map_map]
  rfl

@[blueprint "uni:ldata-phys-l-view-length"
  (statement := /-- The layout view of the physical blocks has $2n_E$ variables. -/)]
theorem length_physLView (L s : ℕ) (w : NetView) (lu lv : List (List ℕ)) :
    (physLView L s w lu lv).2.length = 2 * w.1.length := by
  simp [physLView]
  ring

@[blueprint "uni:ldata-finset-view-move-set"
  (statement := /-- \textbf{The moved set.} For a layout view along the numbering of the bits and
    a set $S$ of bits represented by the list $l$ of their numbers: the view of the moved set is
    the increasing list of the numbers below $n$ in $l$. -/)]
theorem finsetView_moveSet_bitNum {L' : ℕ} {blk : Fin nE ⊕ Fin nE → Fin L'} {ℓ : LView}
    (hL : LayoutIs blk (bitNum nE) ℓ) (S : Finset (Fin nE ⊕ Fin nE)) {l : List ℕ}
    (hS : ∀ x, x ∈ S ↔ bitNum nE x ∈ l) :
    finsetView ℓ.2.length (moveSet hL S) = blockPart ℓ.2.length l := by
  rw [finsetView, blockPart, ← map_val_finRange, List.filter_map]
  congr 1
  refine List.filter_congr fun y _ => ?_
  have h1 := mem_moveSet hL S (layoutFinInv hL y)
  rw [layoutFin_layoutFinInv] at h1
  have h2 : bitNum nE (layoutFinInv hL y) = y := by
    rw [← val_layoutFin hL, layoutFin_layoutFinInv]
  simp only [Function.comp_apply, h1, hS, h2]

@[blueprint "uni:ldata-length-finset-view"
  (statement := /-- The view of a moved set has as many entries as the set. -/)]
theorem length_finsetView_moveSet {L' : ℕ} {blk : Fin nE ⊕ Fin nE → Fin L'} {ℓ : LView}
    (hL : LayoutIs blk (bitNum nE) ℓ) (S : Finset (Fin nE ⊕ Fin nE)) :
    (finsetView ℓ.2.length (moveSet hL S)).length = S.card := by
  rw [← map_enum_finset_val, List.length_map, ← card_moveSet hL S,
    length_eq_card_of_nodup_complete _ (nodup_enum _) (fun x => mem_enum x), Fintype.card_coe]

end Network

end TC0SubExp.Uniform.Side
