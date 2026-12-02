import TC0SubExp.Uniform.Cert.ViewNet

/-!
# The variable vertices of the network of a CNF (stage U5, part VT2)

`Uniform/Cert/ViewNet.lean` gives the image of the clause vertex of the incidence network of a
CNF (`img_predVExpr_cnf`). This module gives the image of the variable vertex `i`, renamed to
the variables of the CNF (`endVar F`): the table term of the predicate "all the bits at `i` are
equal" on `d` copies of the variable `i`, `d` the number of occurrences of `i`.

* `occCount R i`: the number of occurrences of the variable `i` in the raw CNF `R` (the
  clauses with the variables as numbers).
* `allSame a`: all the entries of a list of truth values are equal; `allSameValsN N d`: its
  values on the first `N` assignments of `d` variables in the order of `Cert.assignments`
  (for `N = 2 ^ d` the table; the number of entries is an argument, as for `clauseValsN`).
* `img_predUExpr_cnf`: the erased first-order form of the renamed table term of the vertex `i`
  is `.tab (replicate d i) (allSameValsN (2 ^ d) d)` with `d = occCount R i`.
* `img_varAtom_cnf`: the same for the renamed constraint atom of `network_var_atom`.
* Certificates: `occCount_polyTime`, `allSameValsN_polyTime`, `varAtomF_polyTime`.
-/

namespace TC0SubExp

namespace CertFO

open Cert Certified

universe u

/-- The number of occurrences of the variable `i` in a raw CNF. -/
@[blueprint "uni:viewnet2-occ-count"
  (statement := /-- The number of literal occurrences of the variable $i$ in a CNF given by
    its clauses with the variables as numbers. -/)]
def occCount (R : List (List (ℕ × Bool))) (i : ℕ) : ℕ :=
  (R.flatMap fun C => C.filter fun l => decide (l.1 = i)).length

/-- All the entries of a list of truth values are equal. -/
@[blueprint "uni:viewnet2-all-same"
  (statement := /-- A list of truth values is \emph{constant} if all its entries are $1$ or all
    are $0$ (in particular the empty list). -/)]
def allSame (a : List Bool) : Bool := a.all id || a.all not

/-- The values of `allSame` on the first `N` assignments of `d` variables. -/
@[blueprint "uni:viewnet2-all-same-vals"
  (statement := /-- The list of the values of the predicate ``constant'' on the first $N$
    assignments $a^{(0)},a^{(1)},\dots$ of $d$ variables. For $N=2^d$ it is the table of a
    variable vertex of degree $d$. -/)]
def allSameValsN (N d : ℕ) : List ℤ :=
  (List.range N).map fun k => if allSame (Cert.asgIdx d k) then 1 else 0

@[blueprint "uni:viewnet2-all-same-iff"
  (statement := /-- A list of truth values is constant iff any two of its entries are
    equal. -/)]
theorem allSame_iff (a : List Bool) : allSame a = true ↔ ∀ x ∈ a, ∀ y ∈ a, x = y := by
  cases a with
  | nil => simp [allSame]
  | cons b t =>
    constructor
    · intro h x hx y hy
      simp only [allSame, Bool.or_eq_true, List.all_eq_true] at h
      rcases h with h | h
      · have := h x hx; have := h y hy; simp_all
      · have := h x hx; have := h y hy; simp_all
    · intro h
      have hb : ∀ x ∈ b :: t, x = b := fun x hx => h x hx b List.mem_cons_self
      cases b
      · simp only [allSame, Bool.or_eq_true, List.all_eq_true]
        exact Or.inr fun x hx => by simp [hb x hx]
      · simp only [allSame, Bool.or_eq_true, List.all_eq_true]
        exact Or.inl fun x hx => by simp [hb x hx]

section CNF

variable {m : ℕ}

/-- The occurrences of a variable, in the order of the enumeration of the occurrences. -/
@[blueprint "uni:viewnet2-occs-of"
  (statement := /-- The literal occurrences of the variable $i$ of a CNF $F$, in the order of
    the enumeration of the occurrences. -/)]
noncomputable def occsOf (F : CNF m) (i : Fin m) : List F.Occ :=
  (enum F.Occ).filter fun e => decide ((F.occLit e).1 = i)

@[blueprint "uni:viewnet2-vars-u-cnf"
  (statement := /-- The bits at the variable vertex $i$ are the bits $x_e$ of the occurrences of
    $i$, in the order of the enumeration. -/)]
theorem varsU_toNetwork (F : CNF m) (i : Fin m) :
    F.toNetwork.varsU i = (occsOf F i).map Sum.inl := rfl

@[blueprint "uni:viewnet2-map-get-finrange"
  (statement := /-- A list is the list of its entries at the positions $0,\dots,|l|-1$. -/)]
theorem map_get_finRange {β : Type u} (l : List β) : (List.finRange l.length).map l.get = l := by
  rw [← List.ofFn_eq_map, List.ofFn_get]

@[blueprint "uni:viewnet2-map-occs-of"
  (statement := /-- The literals of the occurrences of $i$, as pairs of numbers and signs, are the
    literals of the raw CNF with variable $i$, clause by clause. -/)]
theorem map_occsOf (F : CNF m) {R : List (List (ℕ × Bool))}
    (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) (i : Fin m) :
    (occsOf F i).map (fun e => (((F.occLit e).1 : ℕ), (F.occLit e).2)) =
      R.flatMap fun C => C.filter fun l => decide (l.1 = (i : ℕ)) := by
  subst hR
  rw [occsOf, enum_sigma, enum_fin, List.filter_flatMap, List.map_flatMap, List.flatMap_map]
  conv_rhs => rw [← map_get_finRange F, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  simp only [enum_fin]
  rw [List.filter_map, List.map_map]
  conv_rhs => rw [← map_get_finRange (F.get j), List.map_map, List.filter_map]
  congr 1

@[blueprint "uni:viewnet2-length-occs-of"
  (statement := /-- The number of occurrences of the variable $i$ of $F$ is the count in the
    raw CNF. -/)]
theorem length_occsOf (F : CNF m) {R : List (List (ℕ × Bool))}
    (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) (i : Fin m) :
    (occsOf F i).length = occCount R i := by
  rw [occCount, ← map_occsOf F hR i, List.length_map]

/-- **The image of a variable vertex** of the network of a CNF. -/
@[blueprint "uni:viewnet2-img-pred-u-cnf"
  (statement := /-- For a CNF $F$ with raw clauses $R$ and a variable $i$ with $d$
    occurrences: the erased first-order form of the renamed table term of the vertex $i$ is the
    table term on $d$ copies of $i$ with the values of the predicate ``constant''. -/)]
theorem img_predUExpr_cnf (F : CNF m) {R : List (List (ℕ × Bool))}
    (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) (i : Fin m) :
    (ofExpr ((F.toNetwork.predUExpr i).rename (endVar F))).map Fin.val =
      .tab (List.replicate (occCount R i) i.1)
        (allSameValsN (2 ^ occCount R i) (occCount R i)) := by
  have hd := length_occsOf F hR i
  have hmemL : ∀ e, e ∈ occsOf F i ↔ (F.occLit e).1 = i := fun e => by
    simp only [occsOf, List.mem_filter, mem_enum, true_and, decide_eq_true_eq]
  simp only [Network.predUExpr, tabOf, Expr.rename, ofExpr, FExpr.map, List.map_map,
    varsU_toNetwork, List.length_map, hd]
  congr 1
  · rw [List.eq_replicate_iff]
    refine ⟨by simp [hd], fun x hx => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    simp [endVar, (hmemL e).1 he]
  · rw [tabulate, Cert.assignments_eq_map, List.map_map, allSameValsN]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    refine if_congr ?_ rfl rfl
    have hnd : ((occsOf F i).map (Sum.inl : F.Occ → F.Occ ⊕ F.Occ)).Nodup :=
      ((nodup_enum _).filter _).map Sum.inl_injective
    have ha : (Cert.asgIdx (occCount R i) k).length =
        ((occsOf F i).map (Sum.inl : F.Occ → F.Occ ⊕ F.Occ)).length := by
      simp [Cert.asgIdx, hd]
    have hm := map_assignOf hnd ha
    rw [List.map_map] at hm
    rw [CNF.evalU_toNetwork_iff, allSame_iff]
    conv_rhs => rw [← hm]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Function.comp_apply, hmemL]
    exact ⟨fun h e he e' he' => h e e' he he', fun h e e' he he' => h e he e' he'⟩

/-- The first-order atom of a variable vertex, with the number `N` of entries of its table as
an argument. -/
@[blueprint "uni:viewnet2-var-atom-f"
  (statement := /-- The first-order constraint atom of the variable vertex $i$ of the raw CNF
    $R$, with a number $N$ of entries: the table term of the predicate ``constant'' on its
    first $N$ assignments, on $d$ copies of $i$, equals $1$. -/)]
def varAtomF (N : ℕ) (R : List (List (ℕ × Bool))) (i : ℕ) : FAtom ℕ :=
  .eq (.tab (List.replicate (occCount R i) i) (allSameValsN N (occCount R i))) (.const 1)

@[blueprint "uni:viewnet2-img-var-atom"
  (statement := /-- The erased first-order form of the renamed constraint atom of the variable
    vertex $i$ (the atom of the network-variable lemma) is the first-order atom of $i$ with
    $N=2^d$ entries. -/)]
theorem img_varAtom_cnf (F : CNF m) {R : List (List (ℕ × Bool))}
    (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) (i : Fin m) {N : ℕ}
    (hN : N = 2 ^ occCount R i) :
    (ofAtom ((Atom.eq (F.toNetwork.predUExpr i) (.const 1)).rename (endVar F))).map Fin.val =
      varAtomF N R i := by
  have h := img_predUExpr_cnf F hR i
  subst hN
  simp only [Atom.rename, ofAtom, FAtom.map, varAtomF] at h ⊢
  rw [h]
  rfl

end CNF

/-! ### Certificates -/

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:viewnet2-occ-count-polytime"
  (statement := /-- The number of occurrences of a variable is polynomial-time. -/)]
theorem occCount_polyTime {R : α → List (List (ℕ × Bool))} {i : α → ℕ} (hR : PolyTime R)
    (hi : PolyTime i) : PolyTime fun x => occCount (R x) (i x) := by
  unfold occCount
  have hf : PolyTime fun q : α × List (ℕ × Bool) =>
      q.2.filter fun l => decide (l.1 = i q.1) :=
    PolyTime.filter
      (p := fun (q : α × List (ℕ × Bool)) (l : ℕ × Bool) => decide (l.1 = i q.1))
      (by fun_prop) (by fun_prop)
  have h := PolyTime.flatMap
    (f := fun x (C : List (ℕ × Bool)) => C.filter fun l => decide (l.1 = i x)) hf hR
  fun_prop

@[fun_prop, blueprint "uni:viewnet2-all-same-vals-polytime"
  (statement := /-- The values of the predicate ``constant'' on the first $N$ assignments are
    polynomial-time ($N$ in unary). -/)]
theorem allSameValsN_polyTime {N d : α → ℕ} (hN : PolyTime N) (hd : PolyTime d) :
    PolyTime fun x => allSameValsN (N x) (d x) := by
  unfold allSameValsN allSame
  fun_prop

@[fun_prop, blueprint "uni:viewnet2-var-atom-f-polytime"
  (statement := /-- The first-order atom of a variable vertex is polynomial-time. -/)]
theorem varAtomF_polyTime {N : α → ℕ} {R : α → List (List (ℕ × Bool))} {i : α → ℕ}
    (hN : PolyTime N) (hR : PolyTime R) (hi : PolyTime i) :
    PolyTime fun x => varAtomF (N x) (R x) (i x) := by
  unfold varAtomF
  fun_prop

end Certs

end CertFO

end TC0SubExp
