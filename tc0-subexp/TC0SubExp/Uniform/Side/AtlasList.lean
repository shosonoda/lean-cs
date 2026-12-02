import Architect
import TC0SubExp.Uniform.Side.AtlasOf
import TC0SubExp.Uniform.Side.RoundingList

/-!
# The labellings and the atlas on first-order data

A bipartite multigraph is given on first-order data by the numbers `nU`, `nV` of vertices and
the list of its edges as pairs of indices `(source, target)` (`edgesL`: the indices in
duplicate-free complete lists of the vertices). On this data:

* `labUL`, `labVL`: the two labellings as **tables** (the bits of the label of each vertex,
  `coloringL` of `RoundingList.lean`); the `V` round reads the table of the `U` round instead
  of recomputing it. `labUL_eq`, `labVL_eq`: pointwise equal to `labelU`, `labelV`.
* `slotsL`: the slot of every edge (its rank among the earlier edges with the same pair of
  labels); `slotsL_eq`.
* `wordL`: the digits of a word in base `2^ℓ` (integers) from its bits; `wordL_eq`: the
  digits of the word `(wordEquiv d ℓ).symm` of the bits.
* `loadsL`, `copiesL`: the load of the pair of labels of every edge and the number of copies
  of its signature; `copiesL_eq`.
* `atlasL_eq`: the atlas of a network given by lists, as first-order data (the bits and the
  digits of the labels of the vertices, the slots and the copies of the edges), with the
  equations that identify it with `atlasOf`.
-/

namespace TC0SubExp.Uniform.Side

open Finset TC0SubExp.Atlas

/-! ## Counting rows on first-order data -/

@[blueprint "uni:al-row-l"
  (statement := /-- The row of counts of a list of edges: for $c<n$, the number of edges $p$
    with $\mathrm{pred}(c,p)$. -/)]
def rowL (n : ℕ) (pred : ℕ → ℕ × ℕ → Bool) (EL : List (ℕ × ℕ)) : List ℤ :=
  (List.range n).map fun c => ((EL.filter (pred c)).length : ℤ)

@[blueprint "uni:al-idx-of-eq-iff"
  (statement := /-- In a duplicate-free list that contains $x$, the index of $x$ is $c$ iff
    $x$ is the entry at position $c$. -/)]
theorem idxOf_eq_iff {X : Type*} [DecidableEq X] (xs : List X) (hn : xs.Nodup) {x : X}
    (hx : x ∈ xs) {c : ℕ} (hc : c < xs.length) : xs.idxOf x = c ↔ x = xs[c] := by
  constructor
  · rintro rfl
    exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)).symm
  · rintro rfl
    exact List.Nodup.idxOf_getElem hn c hc

section Rows

variable {E X : Type*} [DecidableEq X]

@[blueprint "uni:al-row-l-map"
  (statement := /-- The row of counts of the indexed edges is the row of counts over a
    duplicate-free complete list of vertices: if the key of the image of an edge is the index
    of $f(e)$ and the extra test is a property $P$, the count at $c$ is the number of edges
    with $f(e)$ the $c$-th vertex and $P$. -/)]
theorem rowL_map (xs : List X) (hn : xs.Nodup) (es : List E) (f : E → X)
    (hf : ∀ e, f e ∈ xs) (g : E → ℕ × ℕ) (key : ℕ × ℕ → ℕ) (extra : ℕ × ℕ → Bool)
    (R : E → X → Prop) [∀ e x, Decidable (R e x)]
    (hkey : ∀ e, key (g e) = xs.idxOf (f e))
    (hR : ∀ e x, R e x ↔ f e = x ∧ extra (g e) = true) :
    rowL xs.length (fun c p => decide (key p = c) && extra p) (es.map g) =
      xs.map fun x => ((es.filter fun e => decide (R e x)).length : ℤ) := by
  apply List.ext_getElem (by simp [rowL])
  intro c h1 h2
  have hc : c < xs.length := by simpa [rowL] using h1
  simp only [rowL, List.getElem_map, List.getElem_range, List.filter_map, List.length_map]
  congr 2
  refine List.filter_congr fun e _ => ?_
  change (decide (key (g e) = c) && extra (g e)) = decide (R e xs[c])
  rw [hkey, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, hR,
    idxOf_eq_iff xs hn (hf e) hc]

end Rows

/-! ## The labellings as tables -/

@[blueprint "uni:al-lab-u-l"
  (statement := /-- The $U$ labelling as a table: the colouring table with $Q$ rounds of the
    count matrix of the sources (total row and the one class). -/)]
def labUL (nU : ℕ) (EL : List (ℕ × ℕ)) (Q : ℕ) : List (List Bool) :=
  coloringL nU [rowL nU (fun c p => decide (p.1 = c) && true) EL,
    rowL nU (fun c p => decide (p.1 = c) && true) EL] Q

@[blueprint "uni:al-lab-v-rows"
  (statement := /-- The rows of the $V$ count matrix: the total row of the targets, then for
    each bit list $k$ of length $Q$ the targets of the edges whose source has the label
    $k$ in the table $T_U$. -/)]
def labVRows (nV : ℕ) (EL : List (ℕ × ℕ)) (TU : List (List Bool)) (vecs : List (List Bool)) :
    List (List ℤ) :=
  rowL nV (fun c p => decide (p.2 = c) && true) EL ::
    vecs.map fun k => rowL nV (fun c p => decide (p.2 = c) && decide (TU.getD p.1 [] = k)) EL

@[blueprint "uni:al-lab-v-l"
  (statement := /-- The $V$ labelling as a table: the colouring table with $Q$ rounds of the
    $V$ count matrix, which reads the table of the $U$ labelling. -/)]
def labVL (nU nV : ℕ) (EL : List (ℕ × ℕ)) (Q : ℕ) : List (List Bool) :=
  coloringL nV (labVRows nV EL (labUL nU EL Q) (allVecsL Q)) Q

section Labels

variable {U V E : Type*} [DecidableEq U] [DecidableEq V]

@[blueprint "uni:al-edges-l"
  (statement := /-- The edges of a bipartite multigraph on first-order data: the pairs of the
    indices of the source and the target, in the order of a list of the edges. -/)]
def edgesL (G : Bigraph U V E) (es : List E) (us : List U) (vs : List V) : List (ℕ × ℕ) :=
  es.map fun e => (us.idxOf (G.src e), vs.idxOf (G.tgt e))

@[blueprint "uni:al-lab-u-l-eq"
  (statement := /-- \textbf{The $U$ table is the $U$ labelling}: for duplicate-free complete
    lists of the vertices, the table lists the bits of the computed labels
    $\mathrm{labelU}(u)$ (one stratum). -/)]
theorem labUL_eq (G : Bigraph U V E) (es : List E) (us : List U) (vs : List V)
    (hun : us.Nodup) (huc : ∀ u, u ∈ us) (Q : ℕ) :
    labUL us.length (edgesL G es us vs) Q =
      us.map fun u => List.ofFn (labelU G (fun _ : E => ()) es us [()] Q u) := by
  have hrow : ∀ o : Option Unit, rowL us.length (fun c p => decide (p.1 = c) && true)
      (edgesL G es us vs) = us.map (countMatrixZ es G.src (fun _ : E => ()) o) := by
    intro o
    cases o with
    | none =>
      exact rowL_map us hun es G.src (fun e => huc _) _ Prod.fst (fun _ => true)
        (fun e u => G.src e = u) (fun _ => rfl) (fun e u => by simp)
    | some r =>
      exact rowL_map us hun es G.src (fun e => huc _) _ Prod.fst (fun _ => true)
        (fun e u => G.src e = u ∧ () = r) (fun _ => rfl) (fun e u => by simp)
  unfold labUL labelU countColoring
  rw [← coloringL_eq _ (optRows [()]) us hun Q]
  congr 1
  rw [show optRows [()] = [none, some ()] from rfl, List.map_cons, List.map_cons, List.map_nil,
    ← hrow none, ← hrow (some ())]

@[blueprint "uni:al-lab-v-l-eq"
  (statement := /-- \textbf{The $V$ table is the $V$ labelling}: for duplicate-free complete
    lists of the vertices, the table lists the bits of the computed labels
    $\mathrm{labelV}(v)$ (one stratum). -/)]
theorem labVL_eq (G : Bigraph U V E) (es : List E) (us : List U) (vs : List V)
    (hun : us.Nodup) (huc : ∀ u, u ∈ us) (hvn : vs.Nodup) (hvc : ∀ v, v ∈ vs) (Q : ℕ) :
    labVL us.length vs.length (edgesL G es us vs) Q =
      vs.map fun v => List.ofFn (labelV G (fun _ : E => ()) es us vs [()] Q v) := by
  have hTU := labUL_eq G es us vs hun huc Q
  set lab := labelU G (fun _ : E => ()) es us [()] Q
  have hget : ∀ e, (labUL us.length (edgesL G es us vs) Q).getD (us.idxOf (G.src e)) [] =
      List.ofFn (lab (G.src e)) := fun e => by
    have hlt := List.idxOf_lt_length_of_mem (huc (G.src e))
    rw [hTU, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
      List.getElem_idxOf]
  have hrows : labVRows vs.length (edgesL G es us vs) (labUL us.length (edgesL G es us vs) Q)
      (allVecsL Q) = (optRows ([()] ×ˢ allVecs Q)).map fun o =>
        vs.map (countMatrixZ es G.tgt (fun e => ((), lab (G.src e))) o) := by
    unfold labVRows optRows
    rw [List.map_cons, allVecsL_eq, List.map_map, List.map_map]
    congr 1
    · exact rowL_map vs hvn es G.tgt (fun e => hvc _) _ Prod.snd (fun _ => true)
        (fun e v => G.tgt e = v) (fun _ => rfl) (fun e v => by simp)
    · rw [show [()] ×ˢ allVecs Q = (allVecs Q).map fun k => ((), k) by
        simp [SProd.sprod, List.product], List.map_map]
      refine List.map_congr_left fun k _ => ?_
      exact rowL_map vs hvn es G.tgt (fun e => hvc _) _ Prod.snd
        (fun p => decide ((labUL us.length (edgesL G es us vs) Q).getD p.1 [] = List.ofFn k))
        (fun e v => G.tgt e = v ∧ ((), lab (G.src e)) = ((), k)) (fun _ => rfl)
        (fun e v => by
          rw [decide_eq_true_iff]
          dsimp only
          rw [hget]
          simp [List.ofFn_inj])
  unfold labVL labelV countColoring
  rw [hrows, ← coloringL_eq _ (optRows ([()] ×ˢ allVecs Q)) vs hvn Q]

end Labels

/-! ## The slots -/

@[blueprint "uni:al-key-l"
  (statement := /-- The pair of labels (bit lists) of an edge, read in the two tables. -/)]
def keyL (TU TV : List (List Bool)) (p : ℕ × ℕ) : List Bool × List Bool :=
  (TU.getD p.1 [], TV.getD p.2 [])

@[blueprint "uni:al-slots-l"
  (statement := /-- The slot of every edge: the number of earlier edges of the list with the
    same pair of labels. -/)]
def slotsL (TU TV : List (List Bool)) (EL : List (ℕ × ℕ)) : List ℕ :=
  (List.range EL.length).map fun t =>
    ((EL.take t).filter fun p => decide (keyL TU TV p = keyL TU TV (EL.getD t (0, 0)))).length

@[blueprint "uni:al-filter-idx-lt"
  (statement := /-- In a duplicate-free list, the elements with a property $P$ and index below
    $t$ are those of the first $t$ elements with $P$. -/)]
theorem length_filter_idxOf_lt {X : Type*} [DecidableEq X] (xs : List X) (hn : xs.Nodup)
    (P : X → Prop) [DecidablePred P] (t : ℕ) :
    (xs.filter fun x => P x ∧ xs.idxOf x < t).length = ((xs.take t).filter P).length := by
  have hsplit : xs.filter (fun x => decide (P x ∧ xs.idxOf x < t)) =
      (xs.take t).filter (fun x => decide (P x ∧ xs.idxOf x < t)) ++
        (xs.drop t).filter (fun x => decide (P x ∧ xs.idxOf x < t)) := by
    rw [← List.filter_append, List.take_append_drop]
  have h1 : (xs.take t).filter (fun x => decide (P x ∧ xs.idxOf x < t)) =
      (xs.take t).filter P := List.filter_congr fun x hx => by
    have : xs.idxOf x < t := by
      have hx' := hx
      rw [List.mem_iff_getElem] at hx'
      obtain ⟨i, hi, rfl⟩ := hx'
      rw [List.getElem_take, List.Nodup.idxOf_getElem hn]
      exact lt_of_lt_of_le hi (List.length_take_le _ _)
    simp [this]
  have h2 : (xs.drop t).filter (fun x => decide (P x ∧ xs.idxOf x < t)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [List.getElem_drop, List.Nodup.idxOf_getElem hn]
    simp
  rw [hsplit, List.length_append, h1, h2, List.length_nil, add_zero]

section Slots

variable {U V E : Type*} [DecidableEq U] [DecidableEq V]

@[blueprint "uni:al-key-l-eq"
  (statement := /-- On the tables of two labellings, the pair of labels of the image of an
    edge is the pair of the bit lists of the labels of its endpoints. -/)]
theorem keyL_edge {Q : ℕ} (G : Bigraph U V E) (us : List U) (vs : List V)
    (huc : ∀ u, u ∈ us) (hvc : ∀ v, v ∈ vs) (ℓU : U → (Fin Q → Bool)) (ℓV : V → (Fin Q → Bool))
    (e : E) :
    keyL (us.map fun u => List.ofFn (ℓU u)) (vs.map fun v => List.ofFn (ℓV v))
        (us.idxOf (G.src e), vs.idxOf (G.tgt e)) =
      (List.ofFn (ℓU (G.src e)), List.ofFn (ℓV (G.tgt e))) := by
  have h1 := List.idxOf_lt_length_of_mem (huc (G.src e))
  have h2 := List.idxOf_lt_length_of_mem (hvc (G.tgt e))
  simp only [keyL]
  rw [List.getD_eq_getElem _ _ (by simpa using h1),
    List.getD_eq_getElem _ _ (by simpa using h2), List.getElem_map, List.getElem_map,
    List.getElem_idxOf, List.getElem_idxOf]

@[blueprint "uni:al-slots-l-eq"
  (statement := /-- \textbf{The slots on first-order data.} For duplicate-free complete lists
    of the vertices and a duplicate-free list of the edges, and labellings $\ell_U$, $\ell_V$
    by bit vectors carried to words by a bijection $w$, the slot of the $t$-th edge is its rank
    among the edges with the same pair of words. -/)]
theorem slotsL_eq [DecidableEq E] {Q : ℕ} {W : Type*} [DecidableEq W] (G : Bigraph U V E)
    (es : List E) (hen : es.Nodup) (us : List U) (vs : List V) (huc : ∀ u, u ∈ us)
    (hvc : ∀ v, v ∈ vs)
    (ℓU : U → (Fin Q → Bool)) (ℓV : V → (Fin Q → Bool)) (w : W ≃ (Fin Q → Bool)) (t : ℕ)
    (ht : t < es.length) :
    (slotsL (us.map fun u => List.ofFn (ℓU u)) (vs.map fun v => List.ofFn (ℓV v))
        (edgesL G es us vs)).getD t 0 =
      rankSlot es (fun x => (w.symm (ℓU (G.src x)), w.symm (ℓV (G.tgt x)))) es[t] := by
  have hkey := keyL_edge G us vs huc hvc ℓU ℓV
  unfold slotsL rankSlot
  rw [List.getD_eq_getElem _ _ (by simpa [edgesL] using ht), List.getElem_map,
    List.getElem_range, List.Nodup.idxOf_getElem hen _ ht,
    length_filter_idxOf_lt es hen _ t, edgesL, ← List.map_take, List.filter_map,
    List.length_map, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp, hkey, Prod.mk.injEq, List.ofFn_inj, w.symm.injective.eq_iff]

end Slots

/-! ## Words from bits -/

@[blueprint "uni:al-bits-val"
  (statement := /-- The number $\sum_i b_i2^i$ of a list of bits (least significant first), as
    an integer. -/)]
def bitsVal (l : List Bool) : ℤ :=
  ((List.range l.length).map fun i => if l.getD i false then (2 : ℤ) ^ i else 0).sum

@[blueprint "uni:al-word-l"
  (statement := /-- The $d$ digits in base $2^\ell$ of the number of a list of bits. -/)]
def wordL (d ℓ : ℕ) (l : List Bool) : List ℤ :=
  (List.range d).map fun s => bitsVal l / 2 ^ (ℓ * s) % 2 ^ ℓ

@[blueprint "uni:al-bits-val-eq"
  (statement := /-- The number of the bits of a vector is the number of the vector under the
    binary bijection. -/)]
theorem bitsVal_eq (Q : ℕ) (b : Fin Q → Bool) :
    bitsVal (List.ofFn b) = (((binEquiv Q).symm b : ℕ) : ℤ) := by
  unfold bitsVal binEquiv
  simp only [List.length_ofFn, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, finFunctionFinEquiv_apply, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < Q := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp,
    Equiv.refl_apply]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  cases b ⟨i, hi⟩ <;> simp <;> rfl

@[blueprint "uni:al-word-l-eq"
  (statement := /-- \textbf{Words from bits.} The digits of the bits of the image of a word
    $a\in[2^\ell]^d$ under the explicit bijection are the letters of $a$. -/)]
theorem wordL_eq (d ℓ : ℕ) (a : Word d (2 ^ ℓ)) :
    wordL d ℓ (List.ofFn (wordEquiv d ℓ a)) = List.ofFn fun s => ((a s : ℕ) : ℤ) := by
  have hb := bitsVal_eq (ℓ * d) (wordEquiv d ℓ a)
  have hN : (((binEquiv (ℓ * d)).symm (wordEquiv d ℓ a) : ℕ)) = (finFunctionFinEquiv a : ℕ) := by
    simp [wordEquiv]
  apply List.ext_getElem (by simp [wordL])
  intro s h1 h2
  have hs : s < d := by simpa [wordL] using h1
  simp only [wordL, List.getElem_map, List.getElem_range, List.getElem_ofFn, hb, hN]
  have ha := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv a) ⟨s, hs⟩
  rw [Equiv.symm_apply_apply] at ha
  rw [ha, pow_mul]
  push_cast
  rfl

/-! ## Signatures, loads and copies -/

@[blueprint "uni:al-sig-l"
  (statement := /-- The signature of an edge on first-order data: for every coordinate $s<d$,
    the smaller and the larger of the two digits of the words of its endpoints. -/)]
def sigL (d ℓ : ℕ) (TU TV : List (List Bool)) (p : ℕ × ℕ) : List (ℤ × ℤ) :=
  ((wordL d ℓ (TU.getD p.1 [])).zip (wordL d ℓ (TV.getD p.2 []))).map fun q =>
    (min q.1 q.2, max q.1 q.2)

@[blueprint "uni:al-copies-l"
  (statement := /-- The number of copies of the signature of every edge: the largest load
    of the pair of labels of an edge with the same signature, the load of a pair being the
    number of edges with this pair of labels. -/)]
def copiesL (d ℓ : ℕ) (TU TV : List (List Bool)) (EL : List (ℕ × ℕ)) : List ℕ :=
  EL.map fun p => ((EL.filter fun p' => decide (sigL d ℓ TU TV p' = sigL d ℓ TU TV p)).map
    fun p' => (EL.filter fun p'' => decide (keyL TU TV p'' = keyL TU TV p')).length).foldr max 0

@[blueprint "uni:al-sym2-eq-iff"
  (statement := /-- Two unordered pairs of letters are equal iff they have the same smaller
    and the same larger letter. -/)]
theorem sym2_eq_iff_minmax {L : ℕ} (x y x' y' : Fin L) :
    s(x, y) = s(x', y') ↔
      (min ((x : ℕ) : ℤ) (y : ℕ), max ((x : ℕ) : ℤ) (y : ℕ)) =
        (min ((x' : ℕ) : ℤ) (y' : ℕ), max ((x' : ℕ) : ℤ) (y' : ℕ)) := by
  rw [Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

section Copies

variable {U V E : Type*} [DecidableEq U] [DecidableEq V]

@[blueprint "uni:al-sig-l-edge"
  (statement := /-- On the tables of the bits of two labellings by words, the signature of the
    image of an edge lists the smaller and the larger digit of the two words, coordinate by
    coordinate. -/)]
theorem sigL_edge {d ℓ : ℕ} (G : Bigraph U V E) (us : List U) (vs : List V)
    (huc : ∀ u, u ∈ us) (hvc : ∀ v, v ∈ vs) (ωU : U → Word d (2 ^ ℓ))
    (ωV : V → Word d (2 ^ ℓ)) (e : E) :
    sigL d ℓ (us.map fun u => List.ofFn (wordEquiv d ℓ (ωU u)))
        (vs.map fun v => List.ofFn (wordEquiv d ℓ (ωV v)))
        (us.idxOf (G.src e), vs.idxOf (G.tgt e)) =
      List.ofFn fun s => (min ((ωU (G.src e) s : ℕ) : ℤ) (ωV (G.tgt e) s : ℕ),
        max ((ωU (G.src e) s : ℕ) : ℤ) (ωV (G.tgt e) s : ℕ)) := by
  have hk := keyL_edge G us vs huc hvc (fun u => wordEquiv d ℓ (ωU u))
    (fun v => wordEquiv d ℓ (ωV v)) e
  simp only [keyL, Prod.mk.injEq] at hk
  unfold sigL
  rw [hk.1, hk.2, wordL_eq, wordL_eq]
  apply List.ext_getElem (by simp)
  intro s h1 h2
  simp

@[blueprint "uni:al-sig-l-eq-iff"
  (statement := /-- Two edges have the same signature on first-order data iff the signatures
    of the pairs of words of their endpoints are equal. -/)]
theorem sigL_edge_eq_iff {d ℓ : ℕ} (G : Bigraph U V E) (us : List U) (vs : List V)
    (huc : ∀ u, u ∈ us) (hvc : ∀ v, v ∈ vs) (ωU : U → Word d (2 ^ ℓ))
    (ωV : V → Word d (2 ^ ℓ)) (e e' : E) :
    sigL d ℓ (us.map fun u => List.ofFn (wordEquiv d ℓ (ωU u)))
        (vs.map fun v => List.ofFn (wordEquiv d ℓ (ωV v)))
        (us.idxOf (G.src e), vs.idxOf (G.tgt e)) =
      sigL d ℓ (us.map fun u => List.ofFn (wordEquiv d ℓ (ωU u)))
        (vs.map fun v => List.ofFn (wordEquiv d ℓ (ωV v)))
        (us.idxOf (G.src e'), vs.idxOf (G.tgt e')) ↔
      sig (ωU (G.src e)) (ωV (G.tgt e)) = sig (ωU (G.src e')) (ωV (G.tgt e')) := by
  rw [sigL_edge G us vs huc hvc, sigL_edge G us vs huc hvc, List.ofFn_inj, funext_iff,
    funext_iff]
  exact forall_congr' fun s => (sym2_eq_iff_minmax _ _ _ _).symm

@[blueprint "uni:al-copies-l-eq"
  (statement := /-- \textbf{The copies on first-order data.} For duplicate-free complete lists
    of the vertices and labellings by words, the entry $t$ of the list of copies is the
    number of copies (`copiesOf`) of the signature of the $t$-th edge. -/)]
theorem copiesL_eq {d ℓ : ℕ} (G : Bigraph U V E) (es : List E) (us : List U) (vs : List V)
    (huc : ∀ u, u ∈ us) (hvc : ∀ v, v ∈ vs) (ωU : U → Word d (2 ^ ℓ))
    (ωV : V → Word d (2 ^ ℓ)) :
    copiesL d ℓ (us.map fun u => List.ofFn (wordEquiv d ℓ (ωU u)))
        (vs.map fun v => List.ofFn (wordEquiv d ℓ (ωV v))) (edgesL G es us vs) =
      es.map fun e => copiesOf G es ωU ωV (sig (ωU (G.src e)) (ωV (G.tgt e))) := by
  have hk := keyL_edge G us vs huc hvc (fun u => wordEquiv d ℓ (ωU u))
    (fun v => wordEquiv d ℓ (ωV v))
  set TU := us.map fun u => List.ofFn (wordEquiv d ℓ (ωU u))
  set TV := vs.map fun v => List.ofFn (wordEquiv d ℓ (ωV v))
  set g : E → ℕ × ℕ := fun e => (us.idxOf (G.src e), vs.idxOf (G.tgt e)) with hg
  have hl : ∀ e', ((es.map g).filter fun p => decide (keyL TU TV p = keyL TU TV (g e'))).length
      = loadL G es ωU ωV (ωU (G.src e')) (ωV (G.tgt e')) := fun e' => by
    unfold loadL
    rw [List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp only [Function.comp, hg, hk, Prod.mk.injEq, List.ofFn_inj,
      (wordEquiv d ℓ).injective.eq_iff]
  unfold copiesL copiesOf edgesL
  rw [← hg, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp]
  rw [List.filter_map, List.map_map]
  congr 1
  rw [List.filter_congr (q := fun e' => decide (sig (ωU (G.src e')) (ωV (G.tgt e')) =
      sig (ωU (G.src e)) (ωV (G.tgt e)))) fun e' _ => by
    simp only [Function.comp, decide_eq_decide]
    exact sigL_edge_eq_iff G us vs huc hvc ωU ωV e' e]
  exact List.map_congr_left fun e' _ => hl e'

end Copies

/-! ## The atlas on first-order data -/

@[blueprint "uni:al-atlas-q-l"
  (statement := /-- The atlas data on first-order data with $Q$ rounds of colouring: from the
    numbers of vertices, the list of the edges (pairs of indices) and $d,\ell$: the digits in
    base $2^\ell$ of the labels of the vertices of $U$ and of $V$ (from the tables of the two
    labellings), the slot of every edge and the number of copies of the signature of every
    edge. -/)]
def atlasQL (nU nV : ℕ) (EL : List (ℕ × ℕ)) (d ℓ Q : ℕ) :
    List (List ℤ) × List (List ℤ) × List ℕ × List ℕ :=
  ((labUL nU EL Q).map (wordL d ℓ), (labVL nU nV EL Q).map (wordL d ℓ),
    slotsL (labUL nU EL Q) (labVL nU nV EL Q) EL,
    copiesL d ℓ (labUL nU EL Q) (labVL nU nV EL Q) EL)

@[blueprint "uni:al-atlas-l"
  (statement := /-- \textbf{The atlas of a network on first-order data}: the atlas data with
    $\ell d$ rounds of colouring (labels with $\ell d$ bits, read as words of $[2^\ell]^d$). -/)]
def atlasL (nU nV : ℕ) (EL : List (ℕ × ℕ)) (d ℓ : ℕ) :
    List (List ℤ) × List (List ℤ) × List ℕ × List ℕ :=
  atlasQL nU nV EL d ℓ (ℓ * d)

section AtlasEq

variable {U V E : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq E]

@[blueprint "uni:al-atlas-l-eq"
  (statement := /-- \textbf{The atlas on first-order data is the computed atlas.} For a
    bipartite multigraph with duplicate-free complete lists of the edges and of the vertices,
    the atlas on first-order data of its indexed edges lists: the letters of the words
    $\mathrm{lab}_U(u)$ of the computed atlas `atlasOf` in the order of the list of $U$, the
    letters of the words $\mathrm{lab}_V(v)$, the slots of the edges, and the numbers of copies
    $c_{\sigma(e)}$ of the signatures of the edges, in the order of the list of the edges. -/)]
theorem atlasL_eq (G : Bigraph U V E) (es : List E) (hen : es.Nodup) (hec : ∀ e, e ∈ es)
    (us : List U) (vs : List V) (hun : us.Nodup) (huc : ∀ u, u ∈ us) (hvn : vs.Nodup)
    (hvc : ∀ v, v ∈ vs) (d ℓ : ℕ) :
    atlasL us.length vs.length (edgesL G es us vs) d ℓ =
      (us.map fun u => List.ofFn fun s => (((atlasOf G es hen hec us vs d ℓ).labU u s : ℕ) : ℤ),
        vs.map fun v => List.ofFn fun s => (((atlasOf G es hen hec us vs d ℓ).labV v s : ℕ) : ℤ),
        es.map (atlasOf G es hen hec us vs d ℓ).slot,
        es.map fun e => (atlasOf G es hen hec us vs d ℓ).copies
          (sig ((atlasOf G es hen hec us vs d ℓ).labU (G.src e))
            ((atlasOf G es hen hec us vs d ℓ).labV (G.tgt e)))) := by
  set A := atlasOf G es hen hec us vs d ℓ with hA
  have hTU : labUL us.length (edgesL G es us vs) (ℓ * d) =
      us.map fun u => List.ofFn (wordEquiv d ℓ (A.labU u)) := by
    rw [labUL_eq G es us vs hun huc]
    refine List.map_congr_left fun u _ => ?_
    simp [hA, atlasOf, minimalAtlas, atlasLabU]
  have hTV : labVL us.length vs.length (edgesL G es us vs) (ℓ * d) =
      vs.map fun v => List.ofFn (wordEquiv d ℓ (A.labV v)) := by
    rw [labVL_eq G es us vs hun huc hvn hvc]
    refine List.map_congr_left fun v _ => ?_
    simp [hA, atlasOf, minimalAtlas, atlasLabV]
  unfold atlasL atlasQL
  rw [hTU, hTV]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [List.map_map]
    exact List.map_congr_left fun u _ => wordL_eq d ℓ (A.labU u)
  · simp only [List.map_map]
    exact List.map_congr_left fun v _ => wordL_eq d ℓ (A.labV v)
  · apply List.ext_getElem (by simp [slotsL, edgesL])
    intro t h1 h2
    have ht : t < es.length := by simpa using h2
    have := slotsL_eq G es hen us vs huc hvc (fun u => wordEquiv d ℓ (A.labU u))
      (fun v => wordEquiv d ℓ (A.labV v)) (wordEquiv d ℓ) t ht
    rw [List.getD_eq_getElem _ _ h1] at this
    simp only at this
    rw [this, List.getElem_map]
    simp only [Equiv.symm_apply_apply]
    rfl
  · exact copiesL_eq G es us vs huc hvc A.labU A.labV

@[blueprint "uni:al-atlas-of-copies-zero"
  (statement := /-- The computed atlas has no copy of a signature that is the signature of no
    edge. -/)]
theorem atlasOf_copies_eq_zero (G : Bigraph U V E) (es : List E) (hen : es.Nodup)
    (hec : ∀ e, e ∈ es) (us : List U) (vs : List V) (d ℓ : ℕ) (σ : Sig d (2 ^ ℓ))
    (hσ : ∀ e, sig ((atlasOf G es hen hec us vs d ℓ).labU (G.src e))
      ((atlasOf G es hen hec us vs d ℓ).labV (G.tgt e)) ≠ σ) :
    (atlasOf G es hen hec us vs d ℓ).copies σ = 0 := by
  change copiesOf G es _ _ σ = 0
  unfold copiesOf
  rw [List.filter_eq_nil_iff.mpr fun e _ => by
    have := hσ e
    simp only [atlasOf, minimalAtlas] at this
    simpa using this]
  rfl

end AtlasEq

end TC0SubExp.Uniform.Side
