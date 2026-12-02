import TC0SubExp.Uniform.Side.TupleView
import TC0SubExp.Uniform.Side.AtlasList
import TC0SubExp.Uniform.Side.Enum

/-!
# The orbits and the records of an atlas as first-order data

This module produces, from first-order data of a network and of its atlas, the two data that
`TupleView.lean` takes with their specifications: the views of the orbits (`OViewIs`) and the
list of the encoded records in the order of an enumeration instance.

* **Products of lists.** `prodL` (the list of the choices of one element in every list, the first
  list outermost, as Mathlib's `List.pi`), its capped form `capProd S` (a left fold that keeps at
  most `S` partial choices; `capProd_eq_take`, `capProd_eq` under `|prodL| ≤ S`), and
  `map_piList_eq_prodL` (the encodings of `piList` are `prodL` of the encoded lists).
* **The atlas as data.** `AtlasIs N A ad`: the quadruple `ad` (the digits of the words of the
  vertices, the slots, the copies of the signatures of the wires) is the first-order datum of the
  atlas `A`, and the atlas has no copy of a signature of no wire; `atlasIs_atlasOf`: the datum
  `atlasL` of `AtlasList.lean` is the datum of the computed atlas `atlasOf`.
* **The orbits.** The signatures of the wires on numbers (`sigF`), the representative wires
  (`repF`: the first wire of every signature), the orbits as pairs (wire, copy) (`orbF`) and their
  views (`oviewF`: dimension, code of the direction, letters, the wires of every cell, the
  direction index and the position in the cube on numbers). Typed: `orbA` (an enumeration of the
  orbits, `isEnum_orbA`), and `forall₂_ovsF`: the computed views are the views of the orbits.
* **The records.** Sets of positions and pins as numbers below `2 ^ 2 ^ D` (`setOfNum`,
  `pinOfNum`); the records of one orbit in the order of the numbers (`orbRecsL`, an enumeration
  of `orbitRecs`) and on numbers (`orbRecsF`, capped by the pad and by `S`); the records of an
  index (`recsT`, `recsF`, `recsF_eq` under `|Rec(s, λ)| ≤ S`), the enumeration instance
  `recordsEnumL`, and the closed form `img_toExpr_terminalRepF` of the image of the expression of
  the terminal representation (`terminalExprF`). Pad: `pad_records_of_block`.
-/

namespace TC0SubExp.Uniform.Side

open Kernel PermList Finset

/-! ## Products of lists -/

section Prod

variable {α : Type*}

@[blueprint "uni:ct2-prod-l"
  (statement := /-- The list of the choices of one element in every list of
    $(l_1,\dots,l_n)$: $\mathrm{prodL}(l_1::\mathit{ls})=\bigl[b::r\ :\ b\in l_1,\
    r\in\mathrm{prodL}(\mathit{ls})\bigr]$, $\mathrm{prodL}([])=[[]]$. -/)]
def prodL : List (List α) → List (List α)
  | [] => [[]]
  | l :: ls => l.flatMap fun b => (prodL ls).map (b :: ·)

@[blueprint "uni:ct2-cap-step"
  (statement := /-- One step of the capped product: the choices of an element of $l$ followed
    by a partial choice, the first $S$ of them. -/)]
def capStep (S : ℕ) (acc : List (List α)) (l : List α) : List (List α) :=
  (l.flatMap fun b => acc.map (b :: ·)).take S

@[blueprint "uni:ct2-cap-prod"
  (statement := /-- \textbf{The capped product}: the left fold of the capped steps over the
    reversed list of lists, from the first $S$ entries of $[[]]$. It never holds more than $S$
    partial choices. -/)]
def capProd (S : ℕ) (ls : List (List α)) : List (List α) :=
  ls.reverse.foldl (capStep S) ([[]].take S)

@[blueprint "uni:ct2-cap-prod-cons"
  (statement := /-- The capped product of $l::\mathit{ls}$ is the capped step of $l$ on the
    capped product of $\mathit{ls}$. -/)]
theorem capProd_cons (S : ℕ) (l : List α) (ls : List (List α)) :
    capProd S (l :: ls) = capStep S (capProd S ls) l := by
  simp [capProd, List.foldl_append]

@[blueprint "uni:ct2-take-flat-map-take"
  (statement := /-- Taking the first $S$ entries of a flat map over blocks $P.\mathrm{map}(f_b)$
    does not change if every $P$ is first cut to its first $S$ entries. -/)]
theorem take_flatMap_take {β γ : Type*} (S : ℕ) (l : List β) (P : List γ)
    (f : β → γ → α) :
    (l.flatMap fun b => (P.take S).map (f b)).take S =
      (l.flatMap fun b => P.map (f b)).take S := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [List.flatMap_cons]
    by_cases h : P.length ≤ S
    · rw [List.take_of_length_le h]
    · rw [List.take_left' (by simp; omega), List.take_append_of_le_length (by simp; omega),
        List.map_take]

@[blueprint "uni:ct2-cap-prod-eq-take"
  (statement := /-- The capped product is the first $S$ entries of the product. -/)]
theorem capProd_eq_take (S : ℕ) : ∀ ls : List (List α), capProd S ls = (prodL ls).take S
  | [] => rfl
  | l :: ls => by
    rw [capProd_cons, capProd_eq_take S ls, capStep, prodL, take_flatMap_take]

@[blueprint "uni:ct2-length-prod-l"
  (statement := /-- The product has $\prod_i|l_i|$ entries. -/)]
theorem length_prodL : ∀ ls : List (List α), (prodL ls).length = (ls.map List.length).prod
  | [] => rfl
  | l :: ls => by
    rw [prodL, List.length_flatMap, List.map_cons, List.prod_cons]
    simp only [List.length_map, length_prodL ls, List.map_const', List.sum_replicate,
      smul_eq_mul]

@[blueprint "uni:ct2-cap-prod-eq"
  (statement := /-- If the product has at most $S$ entries, the capped product is the
    product. -/)]
theorem capProd_eq {S : ℕ} {ls : List (List α)} (h : (prodL ls).length ≤ S) :
    capProd S ls = prodL ls := by
  rw [capProd_eq_take, List.take_of_length_le h]

@[blueprint "uni:ct2-prod-l-nil-mem"
  (statement := /-- The product is empty if one of the lists is empty. -/)]
theorem prodL_eq_nil_of_mem : ∀ {ls : List (List α)}, [] ∈ ls → prodL ls = []
  | [], h => by simp at h
  | l :: ls, h => by
    rcases List.mem_cons.1 h with h | h
    · subst h
      rfl
    · rw [prodL, prodL_eq_nil_of_mem h]
      simp

@[blueprint "uni:ct2-cap-prod-congr"
  (statement := /-- \textbf{Capped factors.} If every list $l'_i$ is $l_i$ or $l_i$ has more
    than $S$ entries, and the product of the $l_i$ has at most $S$ entries, then the capped
    product of the $l'_i$ is the product of the $l_i$. -/)]
theorem capProd_congr {S : ℕ} {ls' ls : List (List α)}
    (h : List.Forall₂ (fun l' l => l' = l ∨ S < l.length) ls' ls) (hS : (prodL ls).length ≤ S) :
    capProd S ls' = prodL ls := by
  by_cases h0 : [] ∈ ls
  · rw [prodL_eq_nil_of_mem h0]
    have : [] ∈ ls' := by
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem h0
      have hl := h.length_eq
      have hr := (List.forall₂_iff_get.1 h).2 i (by omega) hi
      simp only [List.get_eq_getElem, he, List.length_nil, Nat.not_lt_zero, or_false] at hr
      exact hr ▸ List.getElem_mem _
    rw [capProd_eq_take, prodL_eq_nil_of_mem this, List.take_nil]
  · have hpos : ∀ x ∈ ls.map List.length, 1 ≤ x := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      rcases l with _ | ⟨b, l⟩
      · exact absurd hl h0
      · simp
    have hle : ∀ l ∈ ls, l.length ≤ S := fun l hl =>
      (List.single_le_prod hpos _ (List.mem_map_of_mem hl)).trans
        ((length_prodL ls).symm.le.trans hS)
    have heq : ∀ {ls' ls : List (List α)},
        List.Forall₂ (fun l' l => l' = l ∨ S < l.length) ls' ls →
          (∀ l ∈ ls, l.length ≤ S) → ls' = ls := by
      intro ls' ls h
      induction h with
      | nil => exact fun _ => rfl
      | cons hab _ ih =>
        intro hl
        rw [ih fun l hm => hl l (List.mem_cons_of_mem _ hm)]
        rcases hab with hab | hab
        · rw [hab]
        · exact absurd (hl _ List.mem_cons_self) (by omega)
    rw [heq h hle, capProd_eq hS]

@[blueprint "uni:ct2-cap-fold-inv"
  (statement := /-- \textbf{The invariant of the capped product}: along the fold, the state has at
    most $S+1$ entries, each a list of length at most the number of steps (plus the initial
    bound) whose elements are elements of the lists folded in. -/)]
theorem capFold_inv (S : ℕ) (P : α → Prop) :
    ∀ (xs : List (List α)) (acc : List (List α)) (k : ℕ), (∀ l ∈ xs, ∀ b ∈ l, P b) →
      acc.length ≤ S + 1 → (∀ r ∈ acc, r.length ≤ k ∧ ∀ b ∈ r, P b) →
      (xs.foldl (capStep S) acc).length ≤ S + 1 ∧
        ∀ r ∈ xs.foldl (capStep S) acc, r.length ≤ k + xs.length ∧ ∀ b ∈ r, P b
  | [], acc, k, _, h1, h2 => ⟨h1, fun r hr => by simpa using h2 r hr⟩
  | l :: xs, acc, k, hP, _, h2 => by
    rw [List.foldl_cons]
    have h := capFold_inv S P xs (capStep S acc l) (k + 1)
      (fun l' hl' => hP l' (List.mem_cons_of_mem _ hl'))
      ((List.length_take_le _ _).trans (by omega)) fun r hr => by
        obtain ⟨b, hb, hr⟩ := List.mem_flatMap.1 (List.mem_of_mem_take hr)
        obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
        refine ⟨by simpa using (h2 r' hr').1, fun b' hb' => ?_⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hP l List.mem_cons_self _ hb
        · exact (h2 r' hr').2 b' hb'
    refine ⟨h.1, fun r hr => ⟨?_, (h.2 r hr).2⟩⟩
    have := (h.2 r hr).1
    simp only [List.length_cons]
    omega

@[blueprint "uni:ct2-map-pi-eq-prod-l"
  (statement := /-- The encodings of Mathlib's list $\mathrm{pi}(o,l)$ of the dependent
    functions, read along a duplicate-free list $o$, are the product of the encoded lists
    $l_i$, $i\in o$, in the order of $o$. -/)]
theorem map_pi_eq_prodL {ι : Type*} [DecidableEq ι] {β : ι → Type*} {γ : Type*}
    (enc : ∀ i, β i → γ) (ls : ∀ i, List (β i)) :
    ∀ (o : List ι), o.Nodup →
      (List.pi o ls).map (fun f => o.pmap (fun i hi => enc i (f i hi)) (fun _ h => h)) =
        prodL (o.map fun i => (ls i).map (enc i))
  | [], _ => rfl
  | i :: o, hn => by
    rw [List.pi_cons, List.map_flatMap, List.map_cons, prodL, List.flatMap_map]
    refine List.flatMap_congr fun b _ => ?_
    rw [← map_pi_eq_prodL enc ls o (List.nodup_cons.1 hn).2, List.map_map, List.map_map]
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp, List.pmap_cons]
    congr 1
    · simp [List.Pi.cons_def]
    · refine List.pmap_congr_left _ fun j hj _ _ => ?_
      have hji : j ≠ i := fun h => (List.nodup_cons.1 hn).1 (h ▸ hj)
      simp [List.Pi.cons_def, hji]

@[blueprint "uni:ct2-map-pi-list-eq-prod-l"
  (statement := /-- The encodings of $\mathrm{piList}(o,l)$ read along a duplicate-free
    exhaustive list $o$ are the product of the encoded lists, in the order of $o$. -/)]
theorem map_piList_eq_prodL {ι : Type*} [DecidableEq ι] {β : ι → Type*} {γ : Type*}
    (enc : ∀ i, β i → γ) (ls : ∀ i, List (β i)) (o : List ι) (ho : ∀ i, i ∈ o) (hn : o.Nodup) :
    (piList o ho ls).map (fun f => o.map fun i => enc i (f i)) =
      prodL (o.map fun i => (ls i).map (enc i)) := by
  rw [piList, List.map_map, ← map_pi_eq_prodL enc ls o hn]
  refine List.map_congr_left fun g _ => ?_
  exact (List.pmap_eq_map (p := fun i => i ∈ o) (f := fun i => enc i (g i (ho i))) _).symm

@[blueprint "uni:ct2-forall2-flat-map"
  (statement := /-- Flat maps over the same list of blockwise related lists are related. -/)]
theorem forall₂_flatMap {β γ δ : Type*} {R : γ → δ → Prop} {f : β → List γ} {g : β → List δ} :
    ∀ {l : List β}, (∀ b ∈ l, List.Forall₂ R (f b) (g b)) →
      List.Forall₂ R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | b :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h b List.mem_cons_self)
      (forall₂_flatMap fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))

end Prod

/-! ## Signatures on numbers -/

section Sigs

open TC0SubExp.Atlas Atlas

variable {d L : ℕ}

@[blueprint "uni:ct2-sig-enc"
  (statement := /-- The first-order datum of a signature: for every direction $s<d$ the pair
    $(\min\sigma_s,\max\sigma_s)$ of its letters. -/)]
def sigEnc (σ : Sig d L) : List (ℕ × ℕ) :=
  List.ofFn fun s => ((((σ s).inf : Fin L) : ℕ), (((σ s).sup : Fin L) : ℕ))

@[blueprint "uni:ct2-sym2-eq-of-inf-sup"
  (statement := /-- Two unordered pairs of letters with the same smaller and the same larger
    letter are equal. -/)]
theorem sym2_eq_of_inf_sup {z z' : Sym2 (Fin L)} (h1 : ((z.inf : Fin L) : ℕ) = z'.inf)
    (h2 : ((z.sup : Fin L) : ℕ) = z'.sup) : z = z' := by
  induction z using Sym2.ind with
  | _ a b =>
  induction z' using Sym2.ind with
  | _ a' b' =>
  simp only [Sym2.inf_mk, Sym2.sup_mk] at h1 h2
  rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  simp only [Fin.val_min, Fin.val_max] at h1 h2
  omega

@[blueprint "uni:ct2-sig-enc-inj"
  (statement := /-- The datum of a signature determines it. -/)]
theorem sigEnc_inj {σ τ : Sig d L} (h : sigEnc σ = sigEnc τ) : σ = τ := by
  funext s
  have h' := congrFun (List.ofFn_inj.1 h) s
  simp only [Prod.mk.injEq] at h'
  exact sym2_eq_of_inf_sup h'.1 h'.2

@[blueprint "uni:ct2-length-sig-enc"
  (statement := /-- The datum of a signature has $d$ entries. -/)]
theorem length_sigEnc (σ : Sig d L) : (sigEnc σ).length = d := by simp [sigEnc]

@[blueprint "uni:ct2-get-d-sig-enc"
  (statement := /-- The entry $k<d$ of the datum of a signature is the pair of letters of
    $\sigma_k$. -/)]
theorem getD_sigEnc (σ : Sig d L) {k : ℕ} (hk : k < d) :
    (sigEnc σ).getD k (0, 0) =
      ((((σ ⟨k, hk⟩).inf : Fin L) : ℕ), (((σ ⟨k, hk⟩).sup : Fin L) : ℕ)) := by
  simp [sigEnc, List.getD_eq_getElem?_getD, hk]

@[blueprint "uni:ct2-is-diag-iff"
  (statement := /-- An unordered pair of letters is a diagonal pair iff its two letters
    coincide. -/)]
theorem isDiag_iff_inf_eq_sup (z : Sym2 (Fin L)) :
    z.IsDiag ↔ ((z.inf : Fin L) : ℕ) = z.sup := by
  induction z using Sym2.ind with
  | _ a b =>
  rw [Sym2.mk_isDiag_iff, Sym2.inf_mk, Sym2.sup_mk, Fin.val_eq_val, inf_eq_sup]

@[blueprint "uni:ct2-act-f"
  (statement := /-- The active directions of the datum of a signature, in increasing order: the
    $k$ whose two letters differ. -/)]
def actF (sg : List (ℕ × ℕ)) : List ℕ :=
  (List.range sg.length).filter fun k => (sg.getD k (0, 0)).1 != (sg.getD k (0, 0)).2

@[blueprint "uni:ct2-act-list"
  (statement := /-- The active directions of a signature as a list of $\mathrm{Fin}\,d$, in
    increasing order. -/)]
def actList (σ : Sig d L) : List (Fin d) := (List.finRange d).filter fun k => k ∈ σ.active

@[blueprint "uni:ct2-act-f-sig-enc"
  (statement := /-- On the datum of a signature, the active directions are those of the
    signature. -/)]
theorem actF_sigEnc (σ : Sig d L) : actF (sigEnc σ) = (actList σ).map Fin.val := by
  rw [actF, actList, length_sigEnc, ← CertFO.map_val_finRange, List.filter_map]
  refine congrArg _ (List.filter_congr fun k _ => ?_)
  simp only [Function.comp, getD_sigEnc σ k.2, Sig.active, Finset.mem_filter, Finset.mem_univ,
    true_and, isDiag_iff_inf_eq_sup]
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]

@[blueprint "uni:ct2-mem-act-list"
  (statement := /-- The list of the active directions contains exactly the active
    directions. -/)]
theorem mem_actList (σ : Sig d L) (k : Fin d) : k ∈ actList σ ↔ k ∈ σ.active := by
  simp [actList]

@[blueprint "uni:ct2-length-act-list"
  (statement := /-- The list of the active directions has $|D_\sigma|$ entries. -/)]
theorem length_actList (σ : Sig d L) : (actList σ).length = σ.active.card := by
  have h : (actList σ).toFinset = σ.active := by
    ext k
    simp [actList]
  have hn : (actList σ).Nodup := (List.nodup_finRange d).filter _
  rw [← List.toFinset_card_of_nodup hn, h]

@[blueprint "uni:ct2-length-act-f"
  (statement := /-- On the datum of a signature there are $|D_\sigma|$ active directions. -/)]
theorem length_actF (σ : Sig d L) : (actF (sigEnc σ)).length = σ.active.card := by
  rw [actF_sigEnc, List.length_map, length_actList]

@[blueprint "uni:ct2-nodup-act-f"
  (statement := /-- The active directions of a datum have no repetition. -/)]
theorem nodup_actF (sg : List (ℕ × ℕ)) : (actF sg).Nodup := List.nodup_range.filter _

@[blueprint "uni:ct2-dir-eq-get-elem"
  (statement := /-- The $j$-th active direction $\mathrm{dir}_\sigma(j)$ is the entry $j$ of the
    increasing list of the active directions. -/)]
theorem dir_eq_getElem (σ : Sig d L) (j : Fin σ.active.card) :
    σ.dir j = (actList σ)[(j : ℕ)]'(by rw [length_actList]; exact j.2) := by
  have hf : (fun j : Fin σ.active.card => (actList σ)[(j : ℕ)]'(by rw [length_actList]; exact j.2))
      = ⇑(σ.active.orderEmbOfFin rfl) := by
    refine Finset.orderEmbOfFin_unique rfl (fun j => ?_) fun i j hij => ?_
    · exact (mem_actList σ _).1 (List.getElem_mem _)
    · have hp : (actList σ).Pairwise (· < ·) := (List.pairwise_lt_finRange d).filter _
      exact List.pairwise_iff_getElem.1 hp _ _ _ _ hij
  exact (congrFun hf j).symm

@[blueprint "uni:ct2-dir-val"
  (statement := /-- \textbf{The active directions on numbers}: $\mathrm{dir}_\sigma(j)$ is the
    entry $j$ of the active directions of the datum of $\sigma$. -/)]
theorem dir_val (σ : Sig d L) (j : Fin σ.active.card) :
    (σ.dir j : ℕ) = (actF (sigEnc σ)).getD j 0 := by
  rw [actF_sigEnc, List.getD_eq_getElem _ _ (by simp [length_actList]), List.getElem_map,
    dir_eq_getElem]

@[blueprint "uni:ct2-dir-code-dir-index"
  (statement := /-- \textbf{The local index of a direction on numbers}: the code of
    $\mathrm{dirIndex}_\sigma(s)$ is $0$ if the two letters of $\sigma_s$ coincide, and one more
    than the index of $s$ in the active directions of the datum otherwise. -/)]
theorem dirCode_dirIndex (σ : Sig d L) (s : Fin d) :
    dirCode (σ.dirIndex s) = if ((sigEnc σ).getD s (0, 0)).1 = ((sigEnc σ).getD s (0, 0)).2
      then 0 else (actF (sigEnc σ)).idxOf (s : ℕ) + 1 := by
  rw [getD_sigEnc σ s.2]
  simp only [Fin.eta]
  unfold Sig.dirIndex
  by_cases h : s ∈ σ.active
  · have hd : ¬ (((σ s).inf : Fin L) : ℕ) = (σ s).sup := by
      rw [← isDiag_iff_inf_eq_sup]
      simpa [Sig.active] using h
    simp only [h, ↓reduceDIte, hd, ↓reduceIte, dirCode]
    congr 1
    set j := (σ.active.orderIsoOfFin rfl).symm ⟨s, h⟩
    have hj : σ.dir j = s := by
      rw [Sig.dir, ← Finset.coe_orderIsoOfFin_apply]
      simp [j]
    have hv := dir_val σ j
    rw [hj, List.getD_eq_getElem _ _ (by rw [length_actF]; exact j.2)] at hv
    rw [hv, List.Nodup.idxOf_getElem (nodup_actF _)]
  · have hd : (((σ s).inf : Fin L) : ℕ) = (σ s).sup := by
      rw [← isDiag_iff_inf_eq_sup]
      simpa [Sig.active] using h
    simp only [h, ↓reduceDIte, hd, ↓reduceIte, dirCode]

@[blueprint "uni:ct2-cube-test"
  (statement := /-- The test on numbers that a word (as a list of letters) lies at the position
    $p_a$ of the cube of a signature: for every $j$ below the number of active directions, the
    digit $j$ of $a$ is $1$ iff the word has the larger letter in the $j$-th active
    direction. -/)]
def cubeTest (act : List ℕ) (sg : List (ℕ × ℕ)) (wd : List ℕ) (a : ℕ) : Bool :=
  (List.range act.length).all fun j =>
    decide (a.testBit j = decide (wd.getD (act.getD j 0) 0 = (sg.getD (act.getD j 0) (0, 0)).2))

@[blueprint "uni:ct2-cube-pos-iff"
  (statement := /-- \textbf{The position in the cube on numbers}: a word lies at the position
    $p_a$ of the cube of $\sigma$ iff the test on numbers holds. -/)]
theorem cubePos_eq_posOf_iff (σ : Sig d L) (wd : Word d L) (a : ℕ) :
    σ.cubePos wd = posOf σ.active.card a ↔
      cubeTest (actF (sigEnc σ)) (sigEnc σ) (List.ofFn fun t => (wd t : ℕ)) a = true := by
  rw [cubeTest, List.all_eq_true, Finset.ext_iff, length_actF]
  constructor
  · intro h j hj
    have hj' := List.mem_range.1 hj
    have h1 := h ⟨j, hj'⟩
    have hv := dir_val σ ⟨j, hj'⟩
    simp only [Sig.cubePos, posOf, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rw [← hv, getD_sigEnc σ (σ.dir ⟨j, hj'⟩).2, List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_ofFn, Fin.eta, decide_eq_true_iff, Fin.val_inj]
    cases hb : a.testBit j
    · simp only [hb, Bool.false_eq_true, iff_false] at h1
      simp [h1]
    · simp only [hb, iff_true] at h1
      simp [h1]
  · intro h j
    have h1 := h j (List.mem_range.2 j.2)
    have hv := dir_val σ j
    simp only [Sig.cubePos, posOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hv, getD_sigEnc σ (σ.dir j).2, List.getD_eq_getElem _ _ (by simp)] at h1
    simp only [List.getElem_ofFn, Fin.eta, decide_eq_true_iff, Fin.val_inj] at h1
    rw [h1]
    simp

@[blueprint "uni:ct2-dir-code-f"
  (statement := /-- The code of the local index of the direction $s$ on the datum of a
    signature: $0$ if the two letters of the entry $s$ coincide, one more than the index of $s$
    in the active directions otherwise. -/)]
def dirCodeF (sg : List (ℕ × ℕ)) (s : ℕ) : ℕ :=
  if (sg.getD s (0, 0)).1 = (sg.getD s (0, 0)).2 then 0 else (actF sg).idxOf s + 1

@[blueprint "uni:ct2-dir-code-f-eq"
  (statement := /-- The code on numbers is the code of $\mathrm{dirIndex}_\sigma(s)$. -/)]
theorem dirCodeF_eq (σ : Sig d L) (s : Fin d) :
    dirCodeF (sigEnc σ) s = dirCode (σ.dirIndex s) := (dirCode_dirIndex σ s).symm

end Sigs

/-! ## The atlas and its orbits as first-order data -/

section OrbitData

open TC0SubExp.Atlas Atlas CertFO

variable {nU nV nE d L : ℕ}

@[blueprint "uni:ct2-atlas-data"
  (statement := /-- The first-order datum of an atlas: the digits of the words of the vertices of
    $U$ and of $V$, the slots of the wires and the numbers of copies of the signatures of the
    wires (the output of `uni:al-atlas-l`). -/)]
abbrev AtlasData : Type := List (List ℤ) × List (List ℤ) × List ℕ × List ℕ

variable (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
  (A : TC0SubExp.Atlas.Atlas N.toBigraph d L)

@[blueprint "uni:ct2-sig-a"
  (statement := /-- The signature $\sigma(\ell_U(\mathrm{src}\,e),\ell_V(\mathrm{tgt}\,e))$ of a
    wire $e$. -/)]
def sigA (e : Fin nE) : Sig d L := sig (A.labU (N.src e)) (A.labV (N.tgt e))

@[blueprint "uni:ct2-atlas-is"
  (statement := /-- The quadruple $\mathit{ad}$ is \emph{the datum of the atlas} $A$ of a network
    over $\{0,\dots,n_U-1\}$, $\{0,\dots,n_V-1\}$, $\{0,\dots,n_E-1\}$: its lists are the digits
    of the words $\ell_U(u)$, $\ell_V(v)$, the slots and the copies $c_{\sigma(e)}$ of the
    signatures of the wires, and $A$ has no copy of a signature that is the signature of no
    wire. -/)]
def AtlasIs (ad : AtlasData) : Prop :=
  ad.1 = (List.finRange nU).map (fun u => List.ofFn fun t => ((A.labU u t : ℕ) : ℤ)) ∧
  ad.2.1 = (List.finRange nV).map (fun v => List.ofFn fun t => ((A.labV v t : ℕ) : ℤ)) ∧
  ad.2.2.1 = (List.finRange nE).map A.slot ∧
  ad.2.2.2 = (List.finRange nE).map (fun e => A.copies (sigA N A e)) ∧
  ∀ σ, (∀ e, sigA N A e ≠ σ) → A.copies σ = 0

@[blueprint "uni:ct2-edges-l-net-is"
  (statement := /-- The indexed wires of a network over $\{0,\dots,n-1\}$-types (the input of
    `uni:al-atlas-l`) are the pairs of the sources and the targets of its view. -/)]
theorem edgesL_netIs {w : NetView} (hw : NetIs N w) :
    edgesL N.toBigraph (List.finRange nE) (List.finRange nU) (List.finRange nV) =
      w.1.zip w.2.1 := by
  rw [edgesL, ← hw.1, ← hw.2.1]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.idxOf_finRange]

@[blueprint "uni:ct2-atlas-is-atlas-of"
  (statement := /-- \textbf{The datum of the computed atlas.} The first-order atlas
    $\mathrm{atlasL}$ of the indexed wires of a network over $\{0,\dots,n-1\}$-types is the
    datum of the computed atlas `atlasOf` (with the lists $0,\dots,n-1$ of the wires and of the
    vertices). -/)]
theorem atlasIs_atlasOf (ℓ : ℕ) :
    AtlasIs N (atlasOf N.toBigraph (List.finRange nE) (List.nodup_finRange nE)
        List.mem_finRange (List.finRange nU) (List.finRange nV) d ℓ)
      (atlasL nU nV (edgesL N.toBigraph (List.finRange nE) (List.finRange nU)
        (List.finRange nV)) d ℓ) := by
  have h := atlasL_eq N.toBigraph (List.finRange nE) (List.nodup_finRange nE) List.mem_finRange
    (List.finRange nU) (List.finRange nV) (List.nodup_finRange nU) List.mem_finRange
    (List.nodup_finRange nV) List.mem_finRange d ℓ
  rw [List.length_finRange, List.length_finRange] at h
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, fun σ hσ => atlasOf_copies_eq_zero _ _ _ _ _ _ d ℓ σ hσ⟩

@[blueprint "uni:ct2-nat-of-int"
  (statement := /-- An integer read as a number below $L$: the number of $k<L$ with $k<z$
    (it is $z$ for $0\le z\le L$). -/)]
def natOfInt (L : ℕ) (z : ℤ) : ℕ := ((List.range L).filter fun k : ℕ => decide ((k : ℤ) < z)).length

@[blueprint "uni:ct2-nat-of-int-cast"
  (statement := /-- For $n\le L$ the integer $n$ is read as $n$. -/)]
theorem natOfInt_cast : ∀ {L n : ℕ}, n ≤ L → natOfInt L n = n
  | 0, n, h => by simp [natOfInt, Nat.le_zero.1 h]
  | L + 1, n, h => by
    rcases Nat.lt_or_ge n (L + 1) with h' | h'
    · have := natOfInt_cast (L := L) (n := n) (by omega)
      rw [natOfInt] at this ⊢
      rw [List.range_succ, List.filter_append, List.length_append, this]
      simp
      omega
    · have hn : n = L + 1 := by omega
      subst hn
      rw [natOfInt, List.filter_eq_self.2 fun k hk => by simpa using List.mem_range.1 hk]
      simp

@[blueprint "uni:ct2-words-n"
  (statement := /-- The digits of the words as lists of numbers below $L$. -/)]
def wordsN (L : ℕ) (l : List (List ℤ)) : List (List ℕ) := l.map (List.map (natOfInt L))

variable {N A}

@[blueprint "uni:ct2-atlas-is-words-u"
  (statement := /-- The digits of the datum of an atlas are the words of the $U$-vertices. -/)]
theorem AtlasIs.wordsU {ad : AtlasData} (h : AtlasIs N A ad) :
    WordsIs A.labU (wordsN L ad.1) := by
  rw [WordsIs, wordsN, h.1, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  simp only [List.map_ofFn, Function.comp_def]
  exact congrArg List.ofFn (funext fun t => natOfInt_cast (Fin.is_lt _).le)

@[blueprint "uni:ct2-atlas-is-words-v"
  (statement := /-- The digits of the datum of an atlas are the words of the $V$-vertices. -/)]
theorem AtlasIs.wordsV {ad : AtlasData} (h : AtlasIs N A ad) :
    WordsIs A.labV (wordsN L ad.2.1) := by
  rw [WordsIs, wordsN, h.2.1, List.map_map]
  refine List.map_congr_left fun v _ => ?_
  simp only [List.map_ofFn, Function.comp_def]
  exact congrArg List.ofFn (funext fun t => natOfInt_cast (Fin.is_lt _).le)

@[blueprint "uni:ct2-word-at"
  (statement := /-- The word (list of letters) of the end of the wire $e$, read from the lists
    of the words and of the ends. -/)]
def wordAt (lw : List (List ℕ)) (ends : List ℕ) (e : ℕ) : List ℕ := lw.getD (ends.getD e 0) []

@[blueprint "uni:ct2-word-at-u"
  (statement := /-- The word of the source of a wire from the data. -/)]
theorem wordAt_src {w : NetView} (hw : NetIs N w) {lu : List (List ℕ)} (hlu : WordsIs A.labU lu)
    (e : Fin nE) : wordAt lu w.1 e = List.ofFn fun t => (A.labU (N.src e) t : ℕ) := by
  rw [wordAt, ← hw.1, getD_map_finRange _ _ e.2, hlu, getD_map_finRange _ _ (N.src e).2]

@[blueprint "uni:ct2-word-at-v"
  (statement := /-- The word of the target of a wire from the data. -/)]
theorem wordAt_tgt {w : NetView} (hw : NetIs N w) {lv : List (List ℕ)} (hlv : WordsIs A.labV lv)
    (e : Fin nE) : wordAt lv w.2.1 e = List.ofFn fun t => (A.labV (N.tgt e) t : ℕ) := by
  rw [wordAt, ← hw.2.1, getD_map_finRange _ _ e.2, hlv, getD_map_finRange _ _ (N.tgt e).2]

@[blueprint "uni:ct2-sig-f"
  (statement := /-- The signature of the wire $e$ on numbers: the pairs of the smaller and the
    larger letter of the words of its two ends. -/)]
def sigF (lu lv : List (List ℕ)) (w : NetView) (e : ℕ) : List (ℕ × ℕ) :=
  ((wordAt lu w.1 e).zip (wordAt lv w.2.1 e)).map fun q => (min q.1 q.2, max q.1 q.2)

@[blueprint "uni:ct2-sig-f-eq"
  (statement := /-- On the data of a network and of an atlas, the signature of a wire on numbers
    is the datum of its signature. -/)]
theorem sigF_eq {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) (e : Fin nE) :
    sigF lu lv w e = sigEnc (sigA N A e) := by
  rw [sigF, wordAt_src hw hlu, wordAt_tgt hw hlv]
  apply List.ext_getElem (by simp [sigEnc])
  intro k h1 h2
  simp [sigEnc, sigA, sig]

@[blueprint "uni:ct2-rep-f"
  (statement := /-- The representative wires on numbers: the wires $e$ whose signature is the
    signature of no earlier wire. -/)]
def repF (lu lv : List (List ℕ)) (w : NetView) : List ℕ :=
  (List.range w.1.length).filter fun e =>
    (List.range e).all fun e' => !decide (sigF lu lv w e' = sigF lu lv w e)

variable (N A) in
@[blueprint "uni:ct2-rep-a"
  (statement := /-- The representative wires: the wires whose signature is the signature of no
    earlier wire. -/)]
def repA : List (Fin nE) :=
  (List.finRange nE).filter fun e => decide (∀ e' : Fin nE, e' < e → sigA N A e' ≠ sigA N A e)

@[blueprint "uni:ct2-rep-f-eq"
  (statement := /-- On the data, the representative wires on numbers are those of the
    atlas. -/)]
theorem repF_eq {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) :
    repF lu lv w = (repA N A).map Fin.val := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [repF, hn, ← map_val_finRange, List.filter_map, repA]
  refine congrArg _ (List.filter_congr fun e _ => ?_)
  rw [Function.comp, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h e' he' hs
    have := h e' (List.mem_range.2 he')
    rw [sigF_eq hw hlu hlv e', sigF_eq hw hlu hlv e, hs] at this
    simp at this
  · intro h x hx
    have hx' := List.mem_range.1 hx
    have hxn : x < nE := hx'.trans e.2
    have := h ⟨x, hxn⟩ hx'
    rw [show x = ((⟨x, hxn⟩ : Fin nE) : ℕ) from rfl, sigF_eq hw hlu hlv, sigF_eq hw hlu hlv,
      Bool.not_eq_true', decide_eq_false_iff_not]
    exact fun h' => this (sigEnc_inj h')

@[blueprint "uni:ct2-orb-f"
  (statement := /-- The orbits on numbers: the pairs $(e,i)$ of a representative wire $e$ and a
    copy index $i$ below the number of copies of its signature. -/)]
def orbF (lu lv : List (List ℕ)) (w : NetView) (cps : List ℕ) : List (ℕ × ℕ) :=
  (repF lu lv w).flatMap fun e => (List.range (cps.getD e 0)).map fun i => (e, i)

variable (N A) in
@[blueprint "uni:ct2-orb-a"
  (statement := /-- The orbits of an atlas as a list: for every representative wire $e$ and
    every copy index $i<c_{\sigma(e)}$ the orbit $(\sigma(e),i)$. -/)]
def orbA : List A.Orbit :=
  (repA N A).flatMap fun e =>
    (List.finRange (A.copies (sigA N A e))).map fun i : Fin _ => ⟨sigA N A e, (i : ℕ), i.2⟩

@[blueprint "uni:ct2-is-enum-orb-a"
  (statement := /-- \textbf{The orbits are enumerated} by $\mathrm{orbA}$ if the atlas has no copy
    of a signature that is the signature of no wire. -/)]
theorem isEnum_orbA (hc : ∀ σ, (∀ e, sigA N A e ≠ σ) → A.copies σ = 0) :
    IsEnum (orbA N A) := by
  refine ⟨List.nodup_flatMap.2 ⟨fun e _ => ?_, ?_⟩, fun ω => ?_⟩
  · exact (List.nodup_finRange _).map fun i j h => Fin.ext (congrArg Atlas.Orbit.copy h)
  · have hp : (repA N A).Pairwise (· < ·) := (List.pairwise_lt_finRange nE).filter _
    refine hp.imp_of_mem fun {e₁ e₂} _ h₂ h12 => ?_
    intro x hx₁ hx₂
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx₁
    obtain ⟨j, -, hj⟩ := List.mem_map.1 hx₂
    have hs := congrArg Atlas.Orbit.signature hj
    simp only at hs
    have h₂' := (List.mem_filter.1 h₂).2
    rw [decide_eq_true_iff] at h₂'
    exact h₂' e₁ h12 hs.symm
  · have hpos : 0 < A.copies ω.signature := lt_of_le_of_lt (Nat.zero_le _) ω.copy_lt
    have hex : ∃ n, ∃ h : n < nE, sigA N A ⟨n, h⟩ = ω.signature := by
      by_contra hne
      push Not at hne
      exact absurd (hc _ fun e => hne e.1 e.2) hpos.ne'
    classical
    set n := Nat.find hex
    obtain ⟨hn, hns⟩ := Nat.find_spec hex
    have hrep : (⟨n, hn⟩ : Fin nE) ∈ repA N A := by
      refine List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true_iff.2 fun e' he' hs => ?_⟩
      exact Nat.find_min hex (show (e' : ℕ) < n from he') ⟨e'.2, hs.trans hns⟩
    refine List.mem_flatMap.2 ⟨⟨n, hn⟩, hrep, List.mem_map.2 ⟨⟨ω.copy, hns ▸ ω.copy_lt⟩,
      List.mem_finRange _, Atlas.Orbit.ext hns rfl⟩⟩

@[blueprint "uni:ct2-cell-wires"
  (statement := /-- The wires of a cell on numbers: for the orbit $(e,i)$ and the position $p_a$,
    the wires $e'$ with the signature of $e$, the slot $i$, and the word of the source (of the
    target, for the columns) at the position $p_a$ of the cube. -/)]
def cellWires (lu lv : List (List ℕ)) (w : NetView) (sl : List ℕ) (col : Bool) (t : ℕ × ℕ)
    (a : ℕ) : List ℕ :=
  (List.range w.1.length).filter fun e =>
    decide (sigF lu lv w e = sigF lu lv w t.1) && decide (sl.getD e 0 = t.2) &&
      cubeTest (actF (sigF lu lv w t.1)) (sigF lu lv w t.1)
        (if col then wordAt lv w.2.1 e else wordAt lu w.1 e) a

@[blueprint "uni:ct2-oview-f"
  (statement := /-- \textbf{The view of an orbit on numbers} for the direction $s$: the number of
    active directions of the signature of the wire $e$, the code of $s$, the two letters of $s$,
    and the wires of the cells at the positions $p_0,\dots$ ($\min(\mathit{pad},2^D)$ of
    them) for the rows and for the columns. -/)]
def oviewF (pad s : ℕ) (lu lv : List (List ℕ)) (w : NetView) (sl : List ℕ) (t : ℕ × ℕ) : OView :=
  ((actF (sigF lu lv w t.1)).length, dirCodeF (sigF lu lv w t.1) s,
    ((sigF lu lv w t.1).getD s (0, 0)).1, ((sigF lu lv w t.1).getD s (0, 0)).2,
    (List.range (min pad (2 ^ (actF (sigF lu lv w t.1)).length))).map
      (cellWires lu lv w sl false t),
    (List.range (min pad (2 ^ (actF (sigF lu lv w t.1)).length))).map
      (cellWires lu lv w sl true t))

@[blueprint "uni:ct2-ovs-f"
  (statement := /-- The views of the orbits on numbers, from the data of the network and of the
    atlas, in the order of the orbits on numbers. -/)]
def ovsF (pad L s : ℕ) (ad : AtlasData) (w : NetView) : List OView :=
  (orbF (wordsN L ad.1) (wordsN L ad.2.1) w ad.2.2.2).map
    (oviewF pad s (wordsN L ad.1) (wordsN L ad.2.1) w ad.2.2.1)

@[blueprint "uni:ct2-mem-cell-wires"
  (statement := /-- On the data, the wires of a cell on numbers are the wires $e'$ with the
    signature and the slot of the orbit whose source (target) word is at the position $p_a$. -/)]
theorem mem_cellWires {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) {sl : List ℕ}
    (hsl : sl = (List.finRange nE).map A.slot) (col : Bool) (e : Fin nE) (i a m : ℕ) :
    m ∈ cellWires lu lv w sl col (e, i) a ↔ ∃ e' : Fin nE, (e' : ℕ) = m ∧
      sigA N A e' = sigA N A e ∧ A.slot e' = i ∧
      (sigA N A e).cubePos (if col then A.labV (N.tgt e') else A.labU (N.src e')) =
        posOf (sigA N A e).active.card a := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [cellWires, List.mem_filter, List.mem_range, hn]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨⟨m, hm⟩, rfl, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [show m = ((⟨m, hm⟩ : Fin nE) : ℕ) from rfl, sigF_eq hw hlu hlv,
      sigF_eq hw hlu hlv] at h1
    rw [sigF_eq hw hlu hlv] at h3
    rw [hsl, getD_map_finRange _ _ hm] at h2
    refine ⟨sigEnc_inj h1, h2, ?_⟩
    rw [cubePos_eq_posOf_iff]
    cases col
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
      rw [← wordAt_src hw hlu ⟨m, hm⟩]
      exact h3
    · simp only [↓reduceIte] at h3 ⊢
      rw [← wordAt_tgt hw hlv ⟨m, hm⟩]
      exact h3
  · rintro ⟨e', rfl, h1, h2, h3⟩
    refine ⟨e'.2, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    rw [sigF_eq hw hlu hlv, sigF_eq hw hlu hlv, h1, hsl, getD_map_finRange _ _ e'.2, h2]
    rw [cubePos_eq_posOf_iff] at h3
    cases col
    · simpa [wordAt_src hw hlu] using h3
    · simpa [wordAt_tgt hw hlv] using h3

@[blueprint "uni:ct2-oview-is-oview-f"
  (statement := /-- \textbf{The view of an orbit, computed.} On the data of the network and of
    the atlas (words and slots) and a pad $\mathit{pad}\ge2^{d_\omega}$: the view on numbers of
    the pair $(e,i)$ is the view of the orbit $(\sigma(e),i)$ for the direction $s$. -/)]
theorem oviewIs_oviewF {w : NetView} (hw : NetIs N w) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) {sl : List ℕ}
    (hsl : sl = (List.finRange nE).map A.slot) (s : Fin d) {pad : ℕ} (e : Fin nE) (i : ℕ)
    (hi : i < A.copies (sigA N A e)) (hpad : 2 ^ (sigA N A e).active.card ≤ pad) :
    OViewIs N A s ⟨sigA N A e, i, hi⟩ (oviewF pad s lu lv w sl (e, i)) := by
  have hσ := sigF_eq hw hlu hlv e
  have hlen := length_actF (sigA N A e)
  have hmin : min pad (2 ^ (actF (sigF lu lv w e)).length) = 2 ^ (sigA N A e).active.card := by
    rw [hσ, hlen]
    exact min_eq_right hpad
  have hrows : ∀ (col : Bool), ∀ a < 2 ^ (sigA N A e).active.card, ∀ m : ℕ,
      m ∈ ((List.range (min pad (2 ^ (actF (sigF lu lv w e)).length))).map
        (cellWires lu lv w sl col (e, i))).getD a [] ↔
      ∃ e' : Fin nE, (e' : ℕ) = m ∧ (A.place e').orbit = ⟨sigA N A e, i, hi⟩ ∧
        (sigA N A e).cubePos (if col then A.labV (N.tgt e') else A.labU (N.src e')) =
          posOf (sigA N A e).active.card a := by
    intro col a ha m
    rw [hmin, TView.getD_map_range _ _ _ _ ha, mem_cellWires hw hlu hlv hsl]
    refine exists_congr fun e' => and_congr_right fun _ => ?_
    rw [← and_assoc]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact Atlas.Orbit.ext h1 h2
    · intro h
      exact ⟨congrArg Atlas.Orbit.signature h, congrArg Atlas.Orbit.copy h⟩
  refine ⟨?_, ?_, ?_, ?_, fun a ha m => hrows false a ha m, fun a ha m => hrows true a ha m⟩
  · change (actF (sigF lu lv w e)).length = _
    rw [hσ, hlen]
  · change dirCodeF (sigF lu lv w e) s = _
    rw [hσ, dirCodeF_eq]
  · change ((sigF lu lv w e).getD s (0, 0)).1 = _
    rw [hσ, getD_sigEnc _ s.2]
  · change ((sigF lu lv w e).getD s (0, 0)).2 = _
    rw [hσ, getD_sigEnc _ s.2]

@[blueprint "uni:ct2-forall2-ovs-f"
  (statement := /-- \textbf{The views of the orbits computed from the atlas as first-order
    data.} For a network over $\{0,\dots,n-1\}$-types with its view $w$, the datum
    $\mathit{ad}$ of an atlas $A$, a direction $s$ and a pad with $\mathit{pad}\ge2^{d_\omega}$
    for every orbit: the views on numbers $\mathrm{ovsF}(\mathit{pad},s,\mathit{ad},w)$ are the
    views of the orbits of the enumeration $\mathrm{orbA}$, entry by entry. -/)]
theorem forall₂_ovsF {w : NetView} (hw : NetIs N w) {ad : AtlasData} (ha : AtlasIs N A ad)
    (s : Fin d) {pad : ℕ} (hpad : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad) :
    List.Forall₂ (OViewIs N A s) (orbA N A) (ovsF pad L s ad w) := by
  rw [ovsF, orbF, repF_eq hw ha.wordsU ha.wordsV, List.flatMap_map, List.map_flatMap, orbA]
  refine forall₂_flatMap fun e _ => ?_
  have hc : ad.2.2.2.getD e 0 = A.copies (sigA N A e) := by
    rw [ha.2.2.2.1, getD_map_finRange _ _ e.2]
  rw [hc, ← map_finRange_val, List.map_map, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff, List.forall₂_same]
  intro i _
  exact oviewIs_oviewF hw ha.wordsU ha.wordsV ha.2.2.1 s e i i.2 (hpad ⟨sigA N A e, i, i.2⟩)

end OrbitData

/-! ## Sets of positions and pins as numbers -/

section PosNum

variable {D : ℕ}

@[blueprint "uni:ct2-set-of-num"
  (statement := /-- The set of positions of a number $m$: the positions $p_a$ with digit $a$ of
    $m$ equal to $1$. -/)]
noncomputable def setOfNum (D m : ℕ) : Finset (Pos D) :=
  Finset.univ.filter fun p => m.testBit (posIdx D p)

@[blueprint "uni:ct2-pin-of-num"
  (statement := /-- The pins of a number $c$: the position $p_a$ has the digit $a$ of $c$. -/)]
noncomputable def pinOfNum (D c : ℕ) : Pos D → Bool := fun p => c.testBit (posIdx D p)

@[blueprint "uni:ct2-test-bit-pos-idx"
  (statement := /-- The digit at the number of $p_a$ is the digit $a$, for $a<2^D$. -/)]
theorem testBit_posIdx_posOf (m : ℕ) {a : ℕ} (ha : a < 2 ^ D) :
    m.testBit (posIdx D (posOf D a)) = m.testBit a := by
  rw [posIdx_posOf ha]

@[blueprint "uni:ct2-eq-of-test-bit-pos"
  (statement := /-- Two numbers below $2^{2^D}$ with the same digits at the numbers of all the
    positions are equal. -/)]
theorem eq_of_testBit_posIdx {m m' : ℕ} (hm : m < 2 ^ 2 ^ D) (hm' : m' < 2 ^ 2 ^ D)
    (h : ∀ p : Pos D, m.testBit (posIdx D p) = m'.testBit (posIdx D p)) : m = m' := by
  refine Nat.eq_of_testBit_eq fun a => ?_
  by_cases ha : a < 2 ^ D
  · rw [← testBit_posIdx_posOf m ha, ← testBit_posIdx_posOf m' ha]
    exact h _
  · have hD : 2 ^ 2 ^ D ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

@[blueprint "uni:ct2-set-of-num-inj"
  (statement := /-- The map $m\mapsto$ (set of positions of $m$) is injective below
    $2^{2^D}$. -/)]
theorem setOfNum_inj {m m' : ℕ} (hm : m < 2 ^ 2 ^ D) (hm' : m' < 2 ^ 2 ^ D)
    (h : setOfNum D m = setOfNum D m') : m = m' :=
  eq_of_testBit_posIdx hm hm' fun p => by
    have := congrArg (p ∈ ·) h
    simpa [setOfNum] using this

@[blueprint "uni:ct2-pin-of-num-inj"
  (statement := /-- The map $c\mapsto$ (pins of $c$) is injective below $2^{2^D}$. -/)]
theorem pinOfNum_inj {c c' : ℕ} (hc : c < 2 ^ 2 ^ D) (hc' : c' < 2 ^ 2 ^ D)
    (h : pinOfNum D c = pinOfNum D c') : c = c' :=
  eq_of_testBit_posIdx hc hc' fun p => congrFun h p

@[blueprint "uni:ct2-set-of-num-surj"
  (statement := /-- Every set of positions is the set of positions of a number below
    $2^{2^D}$. -/)]
theorem exists_setOfNum (C : Finset (Pos D)) : ∃ m < 2 ^ 2 ^ D, setOfNum D m = C := by
  have hb : Function.Bijective fun m : Fin (2 ^ 2 ^ D) => setOfNum D m := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_finset,
      card_pos_two_pow]
    exact ⟨fun m m' h => Fin.ext (setOfNum_inj m.2 m'.2 h), rfl⟩
  obtain ⟨m, hm⟩ := hb.2 C
  exact ⟨m, m.2, hm⟩

@[blueprint "uni:ct2-pin-of-num-surj"
  (statement := /-- Every pin function is the pins of a number below $2^{2^D}$. -/)]
theorem exists_pinOfNum (c : Pos D → Bool) : ∃ n < 2 ^ 2 ^ D, pinOfNum D n = c := by
  have hb : Function.Bijective fun n : Fin (2 ^ 2 ^ D) => pinOfNum D n := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_fun,
      card_pos_two_pow, Fintype.card_bool]
    exact ⟨fun n n' h => Fin.ext (pinOfNum_inj n.2 n'.2 h), rfl⟩
  obtain ⟨n, hn⟩ := hb.2 c
  exact ⟨n, n.2, hn⟩

@[blueprint "uni:ct2-card-filter-set-of-num"
  (statement := /-- The number of positions of $m$ with a property $P$ is the number of $a<2^D$
    with digit $a$ of $m$ equal to $1$ and $P(p_a)$. -/)]
theorem card_filter_setOfNum (m : ℕ) (P : Pos D → Bool) :
    ((setOfNum D m).filter fun p => P p = true).card =
      ((List.range (2 ^ D)).filter fun a => m.testBit a && P (posOf D a)).length := by
  have hnd := (isEnum_posListN D).1
  have hu : (Finset.univ : Finset (Pos D)) = (posListN D).toFinset := by
    ext p
    simp [(isEnum_posListN D).2 p]
  have h1 : (setOfNum D m).filter (fun p => P p = true) =
      ((posListN D).filter fun p => m.testBit (posIdx D p) && P p).toFinset := by
    rw [setOfNum, Finset.filter_filter, hu, List.toFinset_filter]
    simp
  rw [h1, List.toFinset_card_of_nodup (hnd.filter _), posListN, List.filter_map,
    List.length_map]
  congr 1
  refine List.filter_congr fun a ha => ?_
  simp [testBit_posIdx_posOf m (List.mem_range.1 ha)]

@[blueprint "uni:ct2-pos-labels-set-of-num"
  (statement := /-- The labels of the positions of $m$ are the digits $0,\dots,2^D-1$ of
    $m$. -/)]
theorem posLabels_setOfNum (m : ℕ) :
    posLabels D (fun p => decide (p ∈ setOfNum D m)) = (List.range (2 ^ D)).map m.testBit := by
  rw [posLabels]
  refine List.map_congr_left fun a ha => ?_
  simp [setOfNum, testBit_posIdx_posOf m (List.mem_range.1 ha)]

@[blueprint "uni:ct2-pos-labels-pin-of-num"
  (statement := /-- The labels of the pins of $c$ are the digits $0,\dots,2^D-1$ of $c$. -/)]
theorem posLabels_pinOfNum (c : ℕ) :
    posLabels D (pinOfNum D c) = (List.range (2 ^ D)).map c.testBit := by
  rw [posLabels]
  refine List.map_congr_left fun a ha => ?_
  simp [pinOfNum, testBit_posIdx_posOf c (List.mem_range.1 ha)]

@[blueprint "uni:ct2-bal-n"
  (statement := /-- The test on numbers that the positions of $m$ among $p_0,\dots,p_{N-1}$ are
    balanced in direction $i$ (as many with digit $i$ equal to $0$ as to $1$) and that there are
    $k$ of them. -/)]
def balN (N i k m : ℕ) : Bool :=
  decide (((List.range N).filter fun a => m.testBit a && !a.testBit i).length =
      ((List.range N).filter fun a => m.testBit a && a.testBit i).length) &&
    decide (((List.range N).filter fun a => m.testBit a).length = k)

@[blueprint "uni:ct2-sub-n"
  (statement := /-- The test on numbers that the digits of $c$ below $N$ are among those of
    $m$. -/)]
def subN (N m c : ℕ) : Bool := (List.range N).all fun a => !c.testBit a || m.testBit a

@[blueprint "uni:ct2-bal-n-iff"
  (statement := /-- The set of positions of $m$ is balanced in direction $i$ with $k$ elements
    iff the test on numbers holds for $N=2^D$. -/)]
theorem balN_iff (i : Fin D) (k m : ℕ) :
    balN (2 ^ D) i k m = true ↔ setOfNum D m ∈ balancedSets i ∧ (setOfNum D m).card = k := by
  have h0 := card_filter_setOfNum m (fun p => !side i p)
  have h1 := card_filter_setOfNum m (fun p => side i p)
  have h2 := card_filter_setOfNum (D := D) m (fun _ => true)
  simp only [side_posOf, Bool.not_eq_true', Bool.and_true, Finset.filter_true_of_mem,
    implies_true] at h0 h1 h2
  rw [balN, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, balancedSets,
    Finset.mem_filter, ← h0, ← h1, ← h2]
  simp

@[blueprint "uni:ct2-pin-of-num-mem-iff"
  (statement := /-- The pins of $c$ are pins of the positions of $m$ iff the digits of $c$ below
    $2^D$ are among those of $m$. -/)]
theorem pinOfNum_mem_pinSet_iff (m c : ℕ) :
    pinOfNum D c ∈ pinSet (setOfNum D m) ↔ subN (2 ^ D) m c = true := by
  rw [pinSet, Fintype.mem_piFinset, subN, List.all_eq_true]
  constructor
  · intro h a ha
    have ha' := List.mem_range.1 ha
    have := h (posOf D a)
    simp only [setOfNum, pinOfNum, Finset.mem_filter, Finset.mem_univ, true_and,
      testBit_posIdx_posOf _ ha'] at this
    cases hm : m.testBit a <;> cases hc : c.testBit a <;> simp_all
  · intro h p
    have := h (posIdx D p) (List.mem_range.2 (posIdx_spec D p).1)
    simp only [setOfNum, pinOfNum, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hm : m.testBit (posIdx D p) <;> cases hc : c.testBit (posIdx D p) <;> simp_all

end PosNum

/-! ## The records of one orbit -/

section OrbitRecs

variable {D : ℕ}

@[blueprint "uni:ct2-orb-recs-t"
  (statement := /-- The records of one orbit in an active direction $i$ for the exponent
    $\beta$, in the order of the numbers: for the numbers $m<2^{2^D}$ whose positions are
    balanced with $\alpha_i$ elements, the numbers $c<2^{2^D}$ whose digits are among those of
    $m$, and the allocations, the record (positions of $m$, pins of $c$, allocation). -/)]
noncomputable def orbRecsT (i : Fin D) (β : ℕ × (Fin D → ℕ)) : List (OrbitRec D) :=
  ((List.range (2 ^ 2 ^ D)).filter (balN (2 ^ D) i (β.2 i))).flatMap fun m =>
    ((List.range (2 ^ 2 ^ D)).filter (subN (2 ^ D) m)).flatMap fun c =>
      (allocList i β).map fun a => (setOfNum D m, pinOfNum D c, a)

@[blueprint "uni:ct2-orb-recs-l"
  (statement := /-- The records of one orbit as a list in the order of the numbers: the trivial
    record if the direction is not active. -/)]
noncomputable def orbRecsL : Option (Fin D) → ℕ × (Fin D → ℕ) → List (OrbitRec D)
  | none, _ => [(∅, fun _ => false, (0, fun _ => 0))]
  | some i, β => orbRecsT i β

@[blueprint "uni:ct2-is-enum-of-orb-recs-l"
  (statement := /-- The list $\mathrm{orbRecsL}(o,\beta)$ enumerates the records of one
    orbit. -/)]
theorem isEnumOf_orbRecsL (o : Option (Fin D)) (β : ℕ × (Fin D → ℕ)) :
    IsEnumOf (orbitRecs o β) (orbRecsL o β) := by
  rcases o with _ | i
  · exact ⟨List.nodup_singleton _, fun r => by simp [orbitRecs, orbRecsL]⟩
  · have ha := isEnumOf_allocList i β
    refine ⟨List.nodup_flatMap.2 ⟨fun m hm => List.nodup_flatMap.2 ⟨fun c _ => ?_, ?_⟩, ?_⟩,
      fun r => ?_⟩
    · exact ha.1.map fun a a' h => (Prod.mk.inj (Prod.mk.inj h).2).2
    · refine (List.nodup_range.filter _).imp_of_mem fun {c c'} hc hc' hne x hx hx' => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a', -, h⟩ := List.mem_map.1 hx'
      exact hne (pinOfNum_inj (List.mem_range.1 (List.mem_filter.1 hc).1)
        (List.mem_range.1 (List.mem_filter.1 hc').1) (Prod.mk.inj (Prod.mk.inj h).2).1.symm)
    · refine (List.nodup_range.filter _).imp_of_mem fun {m m'} hm hm' hne x hx hx' => ?_
      obtain ⟨c, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨c', -, hx'⟩ := List.mem_flatMap.1 hx'
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a', -, h⟩ := List.mem_map.1 hx'
      exact hne (setOfNum_inj (List.mem_range.1 (List.mem_filter.1 hm).1)
        (List.mem_range.1 (List.mem_filter.1 hm').1) (Prod.mk.inj h).1.symm)
    · obtain ⟨C, c, a⟩ := r
      have hR : (C, c, a) ∈ orbitRecs (some i) β ↔
          (C ∈ balancedSets i ∧ C.card = β.2 i) ∧ a ∈ allocSet i β ∧ c ∈ pinSet C := by
        simp only [orbitRecs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          and_assoc]
      rw [hR, orbRecsL, orbRecsT]
      constructor
      · intro h
        obtain ⟨m, hm, h⟩ := List.mem_flatMap.1 h
        obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 h
        obtain ⟨a', ha', h⟩ := List.mem_map.1 h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨(balN_iff i _ m).1 (List.mem_filter.1 hm).2, (ha.2 a').1 ha',
          (pinOfNum_mem_pinSet_iff m n).2 (List.mem_filter.1 hn).2⟩
      · rintro ⟨hC, ha', hc⟩
        obtain ⟨m, hm, rfl⟩ := exists_setOfNum C
        obtain ⟨n, hn, rfl⟩ := exists_pinOfNum c
        refine List.mem_flatMap.2 ⟨m, List.mem_filter.2 ⟨List.mem_range.2 hm,
          (balN_iff i _ m).2 hC⟩, List.mem_flatMap.2 ⟨n, List.mem_filter.2
            ⟨List.mem_range.2 hn, (pinOfNum_mem_pinSet_iff m n).1 hc⟩,
            List.mem_map.2 ⟨a, (ha.2 a).2 ha', rfl⟩⟩⟩

@[blueprint "uni:ct2-allocs-f"
  (statement := /-- The allocations of an exponent $(k,\alpha)$ (as numbers) in direction $i$ of
    $D$, capped: the pairs $(k^0,\alpha^0)$ with $k^0\le k$ and $\alpha^0$ in the capped product
    of the ranges $[0]$ ($j=i$), $[0,\alpha_j]$ ($j\ne i$), the first $S$ of them. -/)]
def allocsF (S i D : ℕ) (β : ℕ × List ℕ) : List (ℕ × List ℕ) :=
  ((List.range (β.1 + 1)).flatMap fun k =>
    (capProd S ((List.range D).map fun j =>
      if j = i then [0] else List.range (β.2.getD j 0 + 1))).map fun α => (k, α)).take S

@[blueprint "uni:ct2-allocs-f-eq"
  (statement := /-- The capped allocations are the first $S$ encoded allocations of
    $\mathrm{allocList}(i,\beta)$. -/)]
theorem allocsF_eq (S : ℕ) (i : Fin D) (β : ℕ × (Fin D → ℕ)) :
    allocsF S i D (encIdx β) = ((allocList i β).map encIdx).take S := by
  have hp : (piList (List.finRange D) List.mem_finRange
      (fun j => if j = i then [0] else List.range (β.2 j + 1))).map (fun f => List.ofFn f) =
      prodL ((List.range D).map fun j =>
        if j = (i : ℕ) then [0] else List.range ((List.ofFn β.2).getD j 0 + 1)) := by
    have h := map_piList_eq_prodL (β := fun _ : Fin D => ℕ) (fun _ x => x)
      (fun j => if j = i then [0] else List.range (β.2 j + 1)) (List.finRange D)
      List.mem_finRange (List.nodup_finRange D)
    simp only [List.map_id'] at h
    rw [← CertFO.map_finRange_val]
    convert h using 2
    · funext f
      exact List.ofFn_eq_map
    · refine List.map_congr_left fun j _ => ?_
      simp [Fin.val_inj, List.getD_eq_getElem?_getD]
  rw [allocsF, allocList, encIdx, capProd_eq_take, take_flatMap_take, ← hp]
  simp only [SProd.sprod, List.product.eq_1, List.map_flatMap, List.map_map]
  rfl

@[blueprint "uni:ct2-orb-recs-f"
  (statement := /-- \textbf{The records of one orbit on numbers}, from the view of the orbit and
    the datum of its exponent, with the pad and the cap $S$: the trivial record if the direction
    is not active; otherwise, for the numbers $m<\min(\mathit{pad},2^{2^D})$ balanced with
    $\alpha_i$ positions, the numbers $c$ below the same bound with digits among those of $m$,
    and the capped allocations, the datum (digits of $m$, digits of $c$, allocation). -/)]
def orbRecsF (pad S : ℕ) (ov : OView) (β : ℕ × List ℕ) : List RecF :=
  if ov.2.1 = 0 then
    [(List.replicate (min pad (2 ^ ov.1)) false, List.replicate (min pad (2 ^ ov.1)) false,
      (0, List.replicate ov.1 0))]
  else
    ((List.range (min pad (2 ^ min pad (2 ^ ov.1)))).filter
        (balN (min pad (2 ^ ov.1)) (ov.2.1 - 1) (β.2.getD (ov.2.1 - 1) 0))).flatMap fun m =>
      ((List.range (min pad (2 ^ min pad (2 ^ ov.1)))).filter
          (subN (min pad (2 ^ ov.1)) m)).flatMap fun c =>
        (allocsF S (ov.2.1 - 1) ov.1 β).map fun a =>
          ((List.range (min pad (2 ^ ov.1))).map m.testBit,
            (List.range (min pad (2 ^ ov.1))).map c.testBit, a)

@[blueprint "uni:ct2-flat-map-take-or"
  (statement := /-- Cutting the innermost lists of a double flat map to $S$ entries either changes
    nothing or the full list has more than $S$ entries, when every inner list of the first
    level is non-empty. -/)]
theorem flatMap_take_or {α β γ δ : Type*} (S : ℕ) (ms : List β) (cs : β → List γ) (X : List δ)
    (g : β → γ → δ → α) (hcs : ∀ m ∈ ms, cs m ≠ []) :
    (ms.flatMap fun m => (cs m).flatMap fun c => (X.take S).map (g m c)) =
        (ms.flatMap fun m => (cs m).flatMap fun c => X.map (g m c)) ∨
      S < (ms.flatMap fun m => (cs m).flatMap fun c => X.map (g m c)).length := by
  by_cases hX : X.length ≤ S
  · left
    rw [List.take_of_length_le hX]
  · rcases ms with _ | ⟨m, ms⟩
    · left
      rfl
    · right
      obtain ⟨c, cs', hc⟩ := List.exists_cons_of_ne_nil (hcs m List.mem_cons_self)
      rw [List.flatMap_cons, hc, List.flatMap_cons, List.length_append, List.length_append,
        List.length_map]
      omega

@[blueprint "uni:ct2-orb-recs-f-spec"
  (statement := /-- \textbf{The records of one orbit, computed.} For a view with dimension $D$ and
    the code of $o$, and $\mathit{pad}\ge2^{2^D}$: the records on numbers at the datum of
    $\beta$ are the encoded records of $\mathrm{orbRecsL}(o,\beta)$, or these are more than
    $S$ (the allocations were cut). -/)]
theorem orbRecsF_spec {pad : ℕ} (S : ℕ) (o : Option (Fin D)) (β : ℕ × (Fin D → ℕ))
    {ov : OView} (hD : ov.1 = D) (ho : ov.2.1 = dirCode o) (hpad : 2 ^ 2 ^ D ≤ pad) :
    orbRecsF pad S ov (encIdx β) = (orbRecsL o β).map encRec ∨
      S < ((orbRecsL o β).map encRec).length := by
  obtain ⟨D', o', inf, sup, rW, cW⟩ := ov
  simp only at hD ho
  subst hD
  have h1 : min pad (2 ^ D') = 2 ^ D' :=
    min_eq_right (le_trans (Nat.lt_pow_self (by norm_num)).le hpad)
  have h2 : min pad (2 ^ 2 ^ D') = 2 ^ 2 ^ D' := min_eq_right hpad
  rcases o with _ | i
  · left
    simp only [dirCode] at ho
    subst ho
    simp [orbRecsF, orbRecsL, encRec, encIdx, posLabels, h1, List.map_const', List.ofFn_const]
  · simp only [dirCode] at ho
    subst ho
    have hcs : ∀ m ∈ (List.range (2 ^ 2 ^ D')).filter (balN (2 ^ D') i (β.2 i)),
        (List.range (2 ^ 2 ^ D')).filter (subN (2 ^ D') m) ≠ [] := by
      intro m _ h
      have : (0 : ℕ) ∈ (List.range (2 ^ 2 ^ D')).filter (subN (2 ^ D') m) :=
        List.mem_filter.2 ⟨List.mem_range.2 (by positivity), by simp [subN]⟩
      rw [h] at this
      simp at this
    have hg : (orbRecsL (some i) β).map encRec =
        ((List.range (2 ^ 2 ^ D')).filter (balN (2 ^ D') i (β.2 i))).flatMap fun m =>
          ((List.range (2 ^ 2 ^ D')).filter (subN (2 ^ D') m)).flatMap fun c =>
            ((allocList i β).map encIdx).map fun a =>
              ((List.range (2 ^ D')).map m.testBit, (List.range (2 ^ D')).map c.testBit, a) := by
      rw [orbRecsL, orbRecsT, List.map_flatMap]
      refine List.flatMap_congr fun m _ => ?_
      rw [List.map_flatMap]
      refine List.flatMap_congr fun c _ => ?_
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun a _ => ?_
      simp [encRec, posLabels_setOfNum, posLabels_pinOfNum]
    have hf : orbRecsF pad S (D', (i : ℕ) + 1, inf, sup, rW, cW) (encIdx β) =
        ((List.range (2 ^ 2 ^ D')).filter (balN (2 ^ D') i (β.2 i))).flatMap fun m =>
          ((List.range (2 ^ 2 ^ D')).filter (subN (2 ^ D') m)).flatMap fun c =>
            (((allocList i β).map encIdx).take S).map fun a =>
              ((List.range (2 ^ D')).map m.testBit, (List.range (2 ^ D')).map c.testBit, a) := by
      rw [← allocsF_eq]
      simp only [orbRecsF, h1, h2, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      congr 3
      simp [encIdx, List.getD_eq_getElem?_getD]
    rw [hf, hg]
    exact flatMap_take_or S _ _ _ _ hcs

end OrbitRecs

/-! ## The records of an index as first-order data -/

section Records

open TC0SubExp.Atlas Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "uni:ct2-recs-t"
  (statement := /-- The records of an index $\lambda$ in direction $s$ as a list, for a list $o$
    of the orbits: the families of a record of every orbit from the lists
    $\mathrm{orbRecsL}$ (the order of the numbers). -/)]
noncomputable def recsT (A : Atlas G d L) (os : List A.Orbit) (hos : ∀ ω, ω ∈ os) (s : Fin d)
    (lam : A.Index) : List A.Record :=
  piList os hos fun ω => orbRecsL (ω.signature.dirIndex s) (lam ω)

@[blueprint "uni:ct2-is-enum-of-recs-t"
  (statement := /-- For an enumeration of the orbits, $\mathrm{recsT}$ enumerates
    $\mathrm{Rec}(s,\lambda)$. -/)]
theorem isEnumOf_recsT (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d)
    (lam : A.Index) : IsEnumOf (A.records s lam) (recsT A os hos.2 s lam) :=
  isEnumOf_piList hos fun _ => isEnumOf_orbRecsL _ _

@[blueprint "uni:ct2-recs-f"
  (statement := /-- \textbf{The records of an index on numbers}: the capped product (at most $S$
    entries) of the records on numbers of the orbits, from the views of the orbits and the data
    of the exponents, in the order of the orbits. -/)]
def recsF (pad S : ℕ) (ovs : List OView) (lamF : List (ℕ × List ℕ)) : List (List RecF) :=
  capProd S (List.zipWith (orbRecsF pad S) ovs lamF)

@[blueprint "uni:ct2-recs-f-eq"
  (statement := /-- \textbf{The records of an index, computed.} For an enumeration $o$ of the
    orbits with views of the right dimensions and codes of the direction $s$, a pad with
    $\mathit{pad}\ge2^{2^{d_\omega}}$ for every orbit and a cap $S\ge|\mathrm{Rec}(s,\lambda)|$:
    the records on numbers at the data of $\lambda$ are the encodings of the list
    $\mathrm{recsT}$, read along $o$. -/)]
theorem recsF_eq (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d)
    (lam : A.Index) {ovs : List OView}
    (hov : List.Forall₂ (fun ω (ov : OView) =>
      ov.1 = A.orbitDim ω ∧ ov.2.1 = dirCode (ω.signature.dirIndex s)) os ovs)
    {pad S : ℕ} (hpad : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hS : (A.records s lam).card ≤ S) :
    recsF pad S ovs (os.map fun ω => encIdx (lam ω)) =
      (recsT A os hos.2 s lam).map fun ρ => os.map fun ω => encRec (ρ ω) := by
  have hm := map_piList_eq_prodL (fun ω (r : OrbitRec (A.orbitDim ω)) => encRec r)
    (fun ω => orbRecsL (ω.signature.dirIndex s) (lam ω)) os hos.2 hos.1
  have hrel : ∀ {os : List A.Orbit} {ovs : List OView}, List.Forall₂ (fun ω (ov : OView) =>
      ov.1 = A.orbitDim ω ∧ ov.2.1 = dirCode (ω.signature.dirIndex s)) os ovs →
      List.Forall₂ (fun l' l => l' = l ∨ S < l.length)
        (List.zipWith (orbRecsF pad S) ovs (os.map fun ω => encIdx (lam ω)))
        (os.map fun ω => (orbRecsL (ω.signature.dirIndex s) (lam ω)).map encRec) := by
    intro os ovs h
    induction h with
    | nil => exact .nil
    | @cons ω ov os ovs h _ ih =>
      rw [List.map_cons, List.zipWith_cons_cons, List.map_cons]
      exact .cons (orbRecsF_spec S _ (lam ω) h.1 h.2 (hpad ω)) ih
  rw [recsT, hm, recsF]
  refine capProd_congr (hrel hov) ?_
  rw [← hm, List.length_map]
  exact (isEnumOf_recsT A hos s lam).length_eq.le.trans hS

@[blueprint "uni:ct2-map-val-subtype-list"
  (statement := /-- The values of $\mathrm{subtypeList}(P,l)$ are the elements of $l$ with
    $P$. -/)]
theorem map_val_subtypeList {α : Type*} (P : α → Prop) [DecidablePred P] (l : List α) :
    (subtypeList P l).map Subtype.val = l.filter fun x => decide (P x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a
    · have e : subtypeList P (a :: l) = ⟨a, h⟩ :: subtypeList P l := by simp [subtypeList, h]
      rw [e, List.map_cons, ih, List.filter_cons_of_pos (by simpa using h)]
    · have e : subtypeList P (a :: l) = subtypeList P l := by simp [subtypeList, h]
      rw [e, ih, List.filter_cons_of_neg (by simpa using h)]

@[instance_reducible, blueprint "uni:ct2-records-enum-l"
  (statement := /-- \textbf{The enumeration of the records} of $\lambda$ in direction $s$ for an
    enumeration $o$ of the orbits: the list $\mathrm{recsT}$ read in the subtype. -/)]
noncomputable def recordsEnumL (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os)
    (s : Fin d) (lam : A.Index) : FinEnum ↥(A.records s lam) :=
  FinEnum.ofNodupList (subtypeList (· ∈ A.records s lam) (recsT A os hos.2 s lam))
    (isEnumOf_recsT A hos s lam).isEnum_subtypeList.2
    (isEnumOf_recsT A hos s lam).isEnum_subtypeList.1

@[blueprint "uni:ct2-enum-records-enum-l"
  (statement := /-- The encoded records in the order of the enumeration $\mathrm{recordsEnumL}$
    are the encodings of $\mathrm{recsT}$. -/)]
theorem enum_recordsEnumL (A : Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d)
    (lam : A.Index) :
    (@Certified.enum _ (recordsEnumL A hos s lam)).map (fun ρ => os.map fun ω => encRec (ρ.1 ω)) =
      (recsT A os hos.2 s lam).map fun ρ => os.map fun ω => encRec (ρ ω) := by
  rw [Certified.enum, recordsEnumL, Enum.toList_ofNodupList,
    show (fun ρ : ↥(A.records s lam) => os.map fun ω => encRec (ρ.1 ω)) =
      (fun ρ : A.Record => os.map fun ω => encRec (ρ ω)) ∘ Subtype.val from rfl,
    ← List.map_map, map_val_subtypeList, List.filter_eq_self.2 fun ρ hρ => by
      simpa using ((isEnumOf_recsT A hos s lam).2 ρ).1 hρ]

end Records

/-! ## The expression of the terminal representation in closed form -/

section TerminalClosed

open TC0SubExp.Atlas Atlas CertFO Certified

variable {nU nV nE d L : ℕ}

@[blueprint "uni:ct2-terminal-expr-f"
  (statement := /-- \textbf{The image of the expression of a terminal representation on
    first-order data}: the expression of the view whose terms are the views
    $\mathrm{termViewF}$ of the records on numbers $\mathrm{recsF}$, all computed from the pad,
    the cap $S$, the number $L$ of letters, the direction $s$, the view $w$ of the network, the
    datum $\mathit{ad}$ of the atlas and the data of the index. -/)]
def terminalExprF (pad S L s : ℕ) (w : NetView) (ad : AtlasData) (lamF : List (ℕ × List ℕ)) :=
  toF (physLView L s w (wordsN L ad.1) (wordsN L ad.2.1))
    ((recsF pad S (ovsF pad L s ad w) lamF).map
      (termViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) (ovsF pad L s ad w) lamF))

@[blueprint "uni:ct2-img-to-expr-terminal-rep-f"
  (statement := /-- \textbf{The expression of the terminal representation in closed form.} For a
    network over $\{0,\dots,n-1\}$-types with its view $w$, the datum $\mathit{ad}$ of an atlas,
    a direction $s$, an index $\lambda$, a pad with $\mathit{pad}\ge(2^{d_\omega})!$ and
    $\mathit{pad}\ge2^{2^{d_\omega}}$ for every orbit and $\mathit{pad}\ge2^{|X_g|}$ for every
    physical block, and a cap $S\ge|\mathrm{Rec}(s,\lambda)|$: with the enumeration
    $\mathrm{recordsEnumL}$ of the records and the orbits $\mathrm{orbA}$, the first-order form of
    $[\![G_{s,\lambda}]\!]$ erased along the numbering of the endpoint bits is
    $\mathrm{terminalExprF}$ at the data $(\mathrm{encIdx}\,\lambda_\omega)_\omega$ of the
    index. -/)]
theorem img_toExpr_terminalRepF (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
    (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) {w : NetView} (hw : NetIs N w)
    {ad : AtlasData} (ha : AtlasIs N A ad) (s : Fin d) (lam : A.Index) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad' : ∀ g : Fin L, 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) (hS : (A.records s lam).card ≤ S) :
    letI := recordsEnumL A (isEnum_orbA ha.2.2.2.2) s lam
    (ofExpr (N.terminalRep A adaptedPerm s lam).toExpr).map (bitNum nE) =
      terminalExprF pad S L s w ad ((orbA N A).map fun ω => encIdx (lam ω)) := by
  have hos := isEnum_orbA ha.2.2.2.2
  let := recordsEnumL A hos s lam
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have hov := forall₂_ovsF hw ha s hpo
  rw [img_toExpr_terminalRep N A s hw ha.wordsU ha.wordsV lam hos hov hpad hpad',
    enum_recordsEnumL, ← recsF_eq A hos s lam (hov.imp fun _ _ h => ⟨h.1, h.2.1⟩) hpad2 hS]
  rfl

end TerminalClosed

/-! ## The pad of the records at the level of the network -/

section Pad

open TC0SubExp.Atlas

@[blueprint "uni:ct2-two-pow-le-factorial"
  (statement := /-- $2^n\le2\,n!$ for every $n$. -/)]
theorem two_pow_le_two_mul_factorial : ∀ n : ℕ, 2 ^ n ≤ 2 * n.factorial
  | 0 => by simp
  | n + 1 => by
    have ih := two_pow_le_two_mul_factorial n
    rw [pow_succ, Nat.factorial_succ]
    rcases n with _ | n
    · simp
    · nlinarith [Nat.factorial_pos (n + 1)]

@[blueprint "uni:ct2-pad-records-of-block"
  (statement := /-- \textbf{The pad of the records at the level of the network.} Under the
    hypotheses of `uni:ct-pad-terminal-of-block` ($\mathit{pad}\ge(2^b)^{2(c+1)}$):
    $\mathit{pad}\ge2^{2^{d_\omega}}$ for every orbit (from $2^{q}\le2\,q!$,
    $q!\le\mathrm{ob}(d_\omega)\le2^b$ and $b\ge1$). -/)]
theorem pad_records_of_block {M ℓ d r b c : ℕ} (h : NetAdmissible M ℓ d r)
    (hb : 2 * M ≤ r * b) {U V E : Type*} {G : Bigraph U V E}
    (A : TC0SubExp.Atlas.Atlas G d (2 ^ ℓ)) {pad : ℕ} (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad) :
    ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad := by
  intro ω
  have hD : A.orbitDim ω ≤ d := by
    have := Finset.card_le_univ ω.signature.active
    simpa using this
  have hM : 1 ≤ M := le_trans (Nat.one_le_pow _ _ (by positivity)) h.words_sq_le
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0
      omega
    · exact hb0
  have h1 := orbitBound_le_two_pow_block h hb hD
  have h2 : (2 ^ A.orbitDim ω).factorial ≤ Kernel.orbitBound (A.orbitDim ω) :=
    Nat.le_mul_of_pos_right _ (pow_pos (one_le_entryNorm _) _)
  have h3 := two_pow_le_two_mul_factorial (2 ^ A.orbitDim ω)
  have h4 : 2 ^ (b + 1) ≤ 2 ^ (2 * (c + 1) * b) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  rw [pow_succ] at h4
  omega

end Pad

end TC0SubExp.Uniform.Side
