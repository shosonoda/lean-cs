import TC0SubExp.Uniform.Cert.ViewBasis
import TC0SubExp.Certified.Network

/-!
# Views of networks (stage U5, part VT)

The expressions of a network (`Certified/Defs.lean`: `predUExpr`, `predVExpr`, `wireTab`,
`phiExpr`, `wireExpr`, `targetExpr`, `constraintAtoms`) are table terms of the local predicates
on the endpoint bits. Two views:

* **A general network over `Fin` types** (`Network (Fin nU) (Fin nV) (Fin nE)`): the datum
  `w : NetView` is the list of the sources and of the targets of the wires and the tables of the
  local predicates as lists of `2 ^ deg` values (predicate tables as data, in the order of
  `Cert.assignments` on the wires at the vertex in increasing order); `NetIs N w` says that it
  is the view of `N`. The endpoint bits `Fin nE ⊕ Fin nE` are erased to `ℕ ⊕ ℕ` (`sumVal`).
  Images: `img_predUExpr`, `img_predVExpr`, `img_wireTab`, `img_phiExpr`, `img_wireExpr`,
  `img_targetExpr`, `img_constraintAtoms`.
* **The incidence network of a CNF**, from the raw CNF `R` (the clauses with the variables as
  numbers), after the renaming `endVar F` of the endpoint bits to the variables of the CNF:
  the clause vertex `j` is the table on the variables of the clause with the values of the
  signed OR (`img_predVExpr_cnf`, `clauseValsN`).

A table of a vertex of degree `d` has `2 ^ d` entries: `clauseValsN N C` takes the number
`N = 2 ^ |C|` of entries as an argument (natural numbers are unary in the models), so that a
certificate obtains it from a bound of its input.
-/

namespace TC0SubExp

namespace CertFO

open Cert Certified

universe u v

/-! ### Table terms under an erasure -/

@[blueprint "uni:viewnet-img-tab-of-map"
  (statement := /-- For a list $\mathbf x$ of distinct variables, a function $\varphi$ of the
    assignments with $\varphi(\sigma)=g(\sigma(\mathbf x))$ for the table function $g$ of a
    list of $2^{|\mathbf x|}$ values, and a renaming $f$, the renamed first-order form of
    $\mathrm{Tab}_\varphi(\mathbf x)$ is the table term on $f(\mathbf x)$ with that list. -/)]
theorem img_tabOf_map {Y : Type u} {Z : Type v} [DecidableEq Y] (f : Y → Z) {xs : List Y}
    (hxs : xs.Nodup) {φ : (Y → Bool) → ℤ} {vals : List ℤ} (hv : vals.length = 2 ^ xs.length)
    (hφ : ∀ σ, φ σ = tabFun xs.length vals (xs.map σ)) :
    (ofExpr (tabOf xs φ)).map f = .tab (xs.map f) vals := by
  simp only [tabOf, ofExpr, FExpr.map]
  congr 1
  rw [← tabulate_tabFun hv]
  refine List.map_congr_left fun a ha => ?_
  rw [hφ, map_assignOf hxs (Cert.mem_assignments.1 ha)]

/-! ### General networks over `Fin` types -/

section General

variable {nU nV nE : ℕ}

/-- The erasure of the endpoint bits. -/
@[blueprint "uni:viewnet-sum-val"
  (statement := /-- The erasure of the endpoint bits $x_e$, $y_e$ of the wires
    $e\in\{0,\dots,n-1\}$ to the numbered bits $x_e$, $y_e$, $e\in\mathbb N$. -/)]
def sumVal {n : ℕ} : Fin n ⊕ Fin n → ℕ ⊕ ℕ := Sum.map Fin.val Fin.val

/-- The wires whose end (source or target) is `u`, from the list of the ends. -/
@[blueprint "uni:viewnet-wires-at"
  (statement := /-- The list of the wires $e$ (in increasing order) whose end, read from a
    list of the ends of the wires, is $u$. -/)]
def wiresAt (ends : List ℕ) (u : ℕ) : List ℕ :=
  (List.range ends.length).filter fun e => ends.getD e 0 = u

theorem map_filter_finRange_eq {n : ℕ} (g : Fin n → ℕ) {ends : List ℕ}
    (h : (List.finRange n).map g = ends) (u : ℕ) :
    ((List.finRange n).filter fun e => g e = u).map Fin.val = wiresAt ends u := by
  subst h
  rw [wiresAt, List.length_map, List.length_finRange, ← map_val_finRange, List.filter_map]
  congr 1
  refine List.filter_congr fun e _ => ?_
  simp

/-- The view of a network: the sources and the targets of the wires, and the tables of the
local predicates of the vertices `u` and `v`. -/
@[blueprint "uni:viewnet-net-view"
  (statement := /-- The \emph{view of a network} over $\{0,\dots,n_U-1\}$,
    $\{0,\dots,n_V-1\}$, $\{0,\dots,n_E-1\}$: the lists of the sources and of the targets of
    the wires, and for every vertex the list of the values of its local predicate ($1$ or
    $0$) on the assignments of the bits at the vertex, the wires in increasing order. -/)]
abbrev NetView : Type := List ℕ × List ℕ × List (List ℤ) × List (List ℤ)

/-- The datum `w` is the view of the network `N`. -/
@[blueprint "uni:viewnet-net-is"
  (statement := /-- A quadruple is the view of a network $N$ if its first two lists are the
    sources and the targets of the wires and, for every vertex, the list of the vertex has
    $2^d$ entries ($d$ its degree) whose table function at the values of the bits at the vertex
    is the indicator of the local predicate. -/)]
def NetIs (N : Network (Fin nU) (Fin nV) (Fin nE)) (w : NetView) : Prop :=
  (List.finRange nE).map (fun e => (N.src e : ℕ)) = w.1 ∧
    (List.finRange nE).map (fun e => (N.tgt e : ℕ)) = w.2.1 ∧
    (∀ u : Fin nU, (w.2.2.1.getD u []).length = 2 ^ (wiresAt w.1 u).length ∧
      ∀ ξ : Fin nE ⊕ Fin nE → Bool, (if N.evalU u (endU ξ) then 1 else 0) =
        tabFun (wiresAt w.1 u).length (w.2.2.1.getD u []) ((N.varsU u).map ξ)) ∧
    ∀ v : Fin nV, (w.2.2.2.getD v []).length = 2 ^ (wiresAt w.2.1 v).length ∧
      ∀ ξ : Fin nE ⊕ Fin nE → Bool, (if N.evalV v (endV ξ) then 1 else 0) =
        tabFun (wiresAt w.2.1 v).length (w.2.2.2.getD v []) ((N.varsV v).map ξ)

@[blueprint "uni:viewnet-map-vars-u"
  (statement := /-- The erased bits at a vertex $u$ are the bits $x_e$ of the wires at $u$
    read from the list of the sources. -/)]
theorem map_varsU (N : Network (Fin nU) (Fin nV) (Fin nE)) {src : List ℕ}
    (hsrc : (List.finRange nE).map (fun e => (N.src e : ℕ)) = src) (u : Fin nU) :
    (N.varsU u).map sumVal = (wiresAt src u).map Sum.inl := by
  have hf : (List.finRange nE).filter (fun e => N.src e = u) =
      (List.finRange nE).filter (fun e => (N.src e : ℕ) = u) :=
    List.filter_congr fun e _ => by simp [Fin.ext_iff]
  rw [Network.varsU, enum_fin, hf, ← map_filter_finRange_eq _ hsrc u, List.map_map,
    List.map_map]
  rfl

@[blueprint "uni:viewnet-map-vars-v"
  (statement := /-- The erased bits at a vertex $v$ are the bits $y_e$ of the wires at $v$
    read from the list of the targets. -/)]
theorem map_varsV (N : Network (Fin nU) (Fin nV) (Fin nE)) {tgt : List ℕ}
    (htgt : (List.finRange nE).map (fun e => (N.tgt e : ℕ)) = tgt) (v : Fin nV) :
    (N.varsV v).map sumVal = (wiresAt tgt v).map Sum.inr := by
  have hf : (List.finRange nE).filter (fun e => N.tgt e = v) =
      (List.finRange nE).filter (fun e => (N.tgt e : ℕ) = v) :=
    List.filter_congr fun e _ => by simp [Fin.ext_iff]
  rw [Network.varsV, enum_fin, hf, ← map_filter_finRange_eq _ htgt v, List.map_map,
    List.map_map]
  rfl

/-- The first-order table term of a vertex `u`. -/
@[blueprint "uni:viewnet-pred-u-f"
  (statement := /-- The first-order table term of the vertex $u$ of the view of a network. -/)]
def predUF (w : NetView) (u : ℕ) : FExpr (ℕ ⊕ ℕ) :=
  .tab ((wiresAt w.1 u).map Sum.inl) (w.2.2.1.getD u [])

/-- The first-order table term of a vertex `v`. -/
@[blueprint "uni:viewnet-pred-v-f"
  (statement := /-- The first-order table term of the vertex $v$ of the view of a network. -/)]
def predVF (w : NetView) (v : ℕ) : FExpr (ℕ ⊕ ℕ) :=
  .tab ((wiresAt w.2.1 v).map Sum.inr) (w.2.2.2.getD v [])

/-- The first-order table term of a wire. -/
@[blueprint "uni:viewnet-wire-f"
  (statement := /-- The first-order table term of the wire $e$: values $(1,0,0,1)$ on
    $(x_e,y_e)$. -/)]
def wireTabF (e : ℕ) : FExpr (ℕ ⊕ ℕ) := .tab [.inl e, .inr e] [1, 0, 0, 1]

/-- The first-order expression of `Φ`. -/
@[blueprint "uni:viewnet-phi-f"
  (statement := /-- The first-order expression of $\Phi$ of the view of a network: the product
    of the table terms of the vertices $u$, then of the vertices $v$. -/)]
def phiF (nU nV : ℕ) (w : NetView) : FExpr (ℕ ⊕ ℕ) :=
  .prod ((List.range nU).map (predUF w) ++ (List.range nV).map (predVF w))

/-- The first-order expression of `W`. -/
@[blueprint "uni:viewnet-wire-expr-f"
  (statement := /-- The first-order expression of the wire-equality function $W$ on $n_E$
    wires. -/)]
def wireF (nE : ℕ) : FExpr (ℕ ⊕ ℕ) := .prod ((List.range nE).map wireTabF)

/-- The first-order constraint atoms. -/
@[blueprint "uni:viewnet-constraint-f"
  (statement := /-- The first-order constraint atoms of the view of a network. -/)]
def constraintF (nU nV nE : ℕ) (w : NetView) : List (FAtom (ℕ ⊕ ℕ)) :=
  (List.range nU).map (fun u => .eq (predUF w u) (.const 1)) ++
    ((List.range nV).map (fun v => .eq (predVF w v) (.const 1)) ++
      (List.range nE).map fun e => .eq (wireTabF e) (.const 1))

variable {N : Network (Fin nU) (Fin nV) (Fin nE)} {w : NetView}

@[simp, blueprint "uni:viewnet-img-pred-u"
  (statement := /-- The erased form of the table term of a vertex $u$ is the table term of the
    view. -/)]
theorem img_predUExpr (hw : NetIs N w) (u : Fin nU) :
    (ofExpr (N.predUExpr u)).map sumVal = predUF w u := by
  have hm := map_varsU N hw.1 u
  have hl : (N.varsU u).length = (wiresAt w.1 u).length := by
    rw [← List.length_map (f := sumVal), hm, List.length_map]
  have hnd : (N.varsU u).Nodup :=
    ((nodup_enum _).filter _).map fun a b h => Sum.inl_injective h
  rw [Network.predUExpr, img_tabOf_map sumVal hnd (by rw [hl]; exact (hw.2.2.1 u).1)
    fun ξ => by rw [hl]; exact (hw.2.2.1 u).2 ξ, hm, predUF]

@[simp, blueprint "uni:viewnet-img-pred-v"
  (statement := /-- The erased form of the table term of a vertex $v$ is the table term of the
    view. -/)]
theorem img_predVExpr (hw : NetIs N w) (v : Fin nV) :
    (ofExpr (N.predVExpr v)).map sumVal = predVF w v := by
  have hm := map_varsV N hw.2.1 v
  have hl : (N.varsV v).length = (wiresAt w.2.1 v).length := by
    rw [← List.length_map (f := sumVal), hm, List.length_map]
  have hnd : (N.varsV v).Nodup :=
    ((nodup_enum _).filter _).map fun a b h => Sum.inr_injective h
  rw [Network.predVExpr, img_tabOf_map sumVal hnd (by rw [hl]; exact (hw.2.2.2 v).1)
    fun ξ => by rw [hl]; exact (hw.2.2.2 v).2 ξ, hm, predVF]

@[simp, blueprint "uni:viewnet-img-wire-tab"
  (statement := /-- The erased form of the table term of a wire. -/)]
theorem img_wireTab (e : Fin nE) : (ofExpr (Network.wireTab e)).map sumVal = wireTabF e := by
  rw [ofExpr_wireTab]
  rfl

@[simp, blueprint "uni:viewnet-img-phi"
  (statement := /-- The erased form of the expression of $\Phi$ of a network is the expression
    of its view. -/)]
theorem img_phiExpr (hw : NetIs N w) : (ofExpr N.phiExpr).map sumVal = phiF nU nV w := by
  simp only [Network.phiExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_append, List.map_map, enum_fin, phiF]
  congr 2
  · rw [← map_finRange_val]
    exact List.map_congr_left fun u _ => img_predUExpr hw u
  · rw [← map_finRange_val]
    exact List.map_congr_left fun v _ => img_predVExpr hw v

@[simp, blueprint "uni:viewnet-img-wire-expr"
  (statement := /-- The erased form of the expression of $W$. -/)]
theorem img_wireExpr : (ofExpr (Network.wireExpr (Fin nE))).map sumVal = wireF nE := by
  simp only [Network.wireExpr, ofExpr, ofExprList_eq_map, FExpr.map, FExpr.mapList_eq_map,
    List.map_map, enum_fin, wireF]
  congr 1
  rw [← map_finRange_val]
  exact List.map_congr_left fun e _ => img_wireTab e

@[simp, blueprint "uni:viewnet-img-target"
  (statement := /-- The erased form of the expression of the target function $P=\Phi\cdot W$
    of a network is the expression of its view. -/)]
theorem img_targetExpr (hw : NetIs N w) :
    (ofExpr N.targetExpr).map sumVal = .mul (phiF nU nV w) (wireF nE) := by
  rw [Network.targetExpr, ofExpr, FExpr.map, img_phiExpr hw, img_wireExpr]

@[simp, blueprint "uni:viewnet-img-constraints"
  (statement := /-- The erased forms of the constraint atoms of a network are the constraint
    atoms of its view. -/)]
theorem img_constraintAtoms (hw : NetIs N w) :
    N.constraintAtoms.map (fun P => (ofAtom P).map sumVal) = constraintF nU nV nE w := by
  simp only [Network.constraintAtoms, List.map_append, List.map_map, enum_fin, constraintF]
  congr 1
  · rw [← map_finRange_val]
    refine List.map_congr_left fun u _ => ?_
    simp [ofAtom, FAtom.map, ofExpr, FExpr.map, img_predUExpr hw u]
  congr 1
  · rw [← map_finRange_val]
    refine List.map_congr_left fun v _ => ?_
    simp [ofAtom, FAtom.map, ofExpr, FExpr.map, img_predVExpr hw v]
  · rw [← map_finRange_val]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, ofAtom, FAtom.map, ofExpr, FExpr.map]
    rw [img_wireTab]

end General

/-! ### The incidence network of a CNF -/

section CNF

variable {m : ℕ}

/-- The values of the signed OR of a clause on the assignments of its variables. -/
@[blueprint "uni:viewnet-clause-vals"
  (statement := /-- The list of the values of the clause indicator of a clause
    $C=((v_1,b_1),\dots,(v_k,b_k))$ on the first $N$ assignments $a^{(0)},a^{(1)},\dots$ of $k$
    variables: $1$ if $a_p=b_p$ for some position $p$, $0$ otherwise. For $N=2^k$ it is the
    table of the clause vertex. -/)]
def clauseValsN (N : ℕ) (C : List (ℕ × Bool)) : List ℤ :=
  (List.range N).map fun k =>
    if true ∈ List.zipWith (fun a l => decide (a = l.2)) (Cert.asgIdx C.length k) C then 1
    else 0

theorem filter_flatMap_sigma {κ : Type u} [DecidableEq κ] {ι : κ → Type v}
    (A : (k : κ) → List (ι k)) (j : κ) :
    ∀ l : List κ, l.Nodup → j ∈ l →
      ((l.flatMap fun k => (A k).map (Sigma.mk k)).filter fun e => decide (e.1 = j)) =
        (A j).map (Sigma.mk j)
  | [], _, hj => absurd hj List.not_mem_nil
  | k :: l, hnd, hj => by
    rw [List.flatMap_cons, List.filter_append]
    by_cases hk : k = j
    · subst hk
      have h1 : ((A k).map (Sigma.mk k)).filter (fun e => decide (e.1 = k)) =
          (A k).map (Sigma.mk k) := List.filter_eq_self.2 (by simp)
      have h2 : ((l.flatMap fun k' => (A k').map (Sigma.mk k')).filter
          fun e => decide (e.1 = k)) = [] := by
        refine List.filter_eq_nil_iff.2 fun e he => ?_
        obtain ⟨k', hk', he'⟩ := List.mem_flatMap.1 he
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 he'
        simp only [decide_eq_true_eq]
        rintro rfl
        exact (List.nodup_cons.1 hnd).1 hk'
      rw [h1, h2, List.append_nil]
    · have h1 : ((A k).map (Sigma.mk k)).filter (fun e => decide (e.1 = j)) = [] :=
        List.filter_eq_nil_iff.2 (by simp [hk])
      rw [h1, List.nil_append, filter_flatMap_sigma A j l (List.nodup_cons.1 hnd).2
        ((List.mem_cons.1 hj).resolve_left (Ne.symm hk))]

@[blueprint "uni:viewnet-vars-v-cnf"
  (statement := /-- In the incidence network of a CNF, the bits at the clause vertex $j$ are
    the bits $y_{(j,p)}$ of the positions $p$ of the clause, in order. -/)]
theorem varsV_toNetwork (F : CNF m) (j : Fin F.length) :
    F.toNetwork.varsV j = (List.finRange (F.get j).length).map fun p => Sum.inr ⟨j, p⟩ := by
  rw [Network.varsV, enum_sigma, enum_fin]
  simp only [enum_fin]
  rw [show (fun e : F.Occ => decide (F.toNetwork.tgt e = j)) = fun e => decide (e.1 = j) from
    rfl, filter_flatMap_sigma (fun k => List.finRange (F.get k).length) j _
      (List.nodup_finRange _) (List.mem_finRange j), List.map_map]
  rfl

@[blueprint "uni:viewnet-img-pred-v-cnf"
  (statement := /-- For a CNF $F$ with raw clauses $R$ (the variables as numbers), the erased
    form of the renamed table term of the clause vertex $j$ is the table term on the variables
    of the clause $R_j$ with the values of the signed OR. -/)]
theorem img_predVExpr_cnf (F : CNF m) {R : List (List (ℕ × Bool))}
    (hR : F.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) (j : Fin F.length) :
    (ofExpr ((F.toNetwork.predVExpr j).rename (endVar F))).map Fin.val =
      .tab ((R.getD j []).map Prod.fst)
        (clauseValsN (2 ^ (R.getD j []).length) (R.getD j [])) := by
  have hC : R.getD j [] = (F.get j).map fun l => ((l.1 : ℕ), l.2) := by
    rw [← hR]
    simp [List.getD_eq_getElem?_getD]
  have hvs := varsV_toNetwork F j
  simp only [Network.predVExpr, tabOf, Expr.rename, ofExpr, FExpr.map, List.map_map,
    List.length_map]
  rw [hC, List.length_map, hvs, List.length_map, List.length_finRange]
  congr 1
  · rw [List.map_map, List.map_map, ← map_finRange_getElem (F.get j)]
    rfl
  · rw [tabulate, Cert.assignments_eq_map, List.map_map, clauseValsN, List.length_map]
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.1 hk
    simp only [Function.comp_apply]
    refine if_congr ?_ rfl rfl
    rw [CNF.evalV_toNetwork_iff]
    have hnd : ((List.finRange (F.get j).length).map
        fun p => (Sum.inr ⟨j, p⟩ : F.Occ ⊕ F.Occ)).Nodup :=
      (List.nodup_finRange _).map fun a b h => by simpa using h
    have hval : ∀ p : Fin (F.get j).length,
        assignOf ((List.finRange (F.get j).length).map fun p => (Sum.inr ⟨j, p⟩ : F.Occ ⊕ F.Occ))
          (Cert.asgIdx (F.get j).length k) (Sum.inr ⟨j, p⟩) =
          (Cert.asgIdx (F.get j).length k)[p.1]'(by simp [Cert.asgIdx]) := by
      intro p
      have hm := map_assignOf hnd (a := Cert.asgIdx (F.get j).length k) (by simp [Cert.asgIdx])
      have h2 := List.getElem_of_eq hm (i := p.1) (by simp)
      simpa using h2
    constructor
    · rintro ⟨p, hp⟩
      rw [List.mem_iff_getElem]
      refine ⟨p.1, by simp [Cert.asgIdx], ?_⟩
      change endV _ (⟨j, p⟩ : F.Occ) = _ at hp
      rw [endV, hval] at hp
      simp only [List.get_eq_getElem] at hp
      simpa using hp
    · intro hb
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hb
      have hi' : i < (F.get j).length := by
        simp [Cert.asgIdx] at hi
        simpa using hi
      refine ⟨⟨i, hi'⟩, ?_⟩
      change endV _ (⟨j, ⟨i, hi'⟩⟩ : F.Occ) = _
      rw [endV, hval]
      simpa using he

end CNF

/-! ### Certificates -/

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:viewnet-wires-at-poly-time"
  (statement := /-- The list of the wires at a vertex is polynomial-time. -/)]
theorem wiresAt_polyTime {ends : α → List ℕ} {u : α → ℕ} (he : PolyTime ends)
    (hu : PolyTime u) : PolyTime fun x => wiresAt (ends x) (u x) := by
  unfold wiresAt
  exact PolyTime.filter (p := fun x e => decide ((ends x).getD e 0 = u x)) (by fun_prop)
    (by fun_prop)

@[fun_prop, blueprint "uni:viewnet-pred-u-f-poly-time"
  (statement := /-- The table term of a vertex $u$ of a view is polynomial-time. -/)]
theorem predUF_polyTime {w : α → NetView} {u : α → ℕ} (hw : PolyTime w) (hu : PolyTime u) :
    PolyTime fun x => predUF (w x) (u x) := by
  unfold predUF
  fun_prop

@[fun_prop, blueprint "uni:viewnet-pred-v-f-poly-time"
  (statement := /-- The table term of a vertex $v$ of a view is polynomial-time. -/)]
theorem predVF_polyTime {w : α → NetView} {v : α → ℕ} (hw : PolyTime w) (hv : PolyTime v) :
    PolyTime fun x => predVF (w x) (v x) := by
  unfold predVF
  fun_prop

@[fun_prop, blueprint "uni:viewnet-wire-tab-f-poly-time"
  (statement := /-- The table term of a wire is polynomial-time. -/)]
theorem wireTabF_polyTime {e : α → ℕ} (he : PolyTime e) : PolyTime fun x => wireTabF (e x) := by
  unfold wireTabF
  fun_prop

@[fun_prop, blueprint "uni:viewnet-phi-f-poly-time"
  (statement := /-- The expression of $\Phi$ of a view is polynomial-time. -/)]
theorem phiF_polyTime {nU nV : α → ℕ} {w : α → NetView} (hU : PolyTime nU) (hV : PolyTime nV)
    (hw : PolyTime w) : PolyTime fun x => phiF (nU x) (nV x) (w x) := by
  unfold phiF
  fun_prop

@[fun_prop, blueprint "uni:viewnet-wire-f-poly-time"
  (statement := /-- The expression of $W$ is polynomial-time in the number of wires. -/)]
theorem wireF_polyTime {nE : α → ℕ} (hE : PolyTime nE) : PolyTime fun x => wireF (nE x) := by
  unfold wireF
  fun_prop

@[fun_prop, blueprint "uni:viewnet-constraint-f-poly-time"
  (statement := /-- The constraint atoms of a view are polynomial-time. -/)]
theorem constraintF_polyTime {nU nV nE : α → ℕ} {w : α → NetView} (hU : PolyTime nU)
    (hV : PolyTime nV) (hE : PolyTime nE) (hw : PolyTime w) :
    PolyTime fun x => constraintF (nU x) (nV x) (nE x) (w x) := by
  unfold constraintF
  fun_prop

@[fun_prop, blueprint "uni:viewnet-clause-vals-poly-time"
  (statement := /-- The values of a clause indicator on the first $N$ assignments are
    polynomial-time in $N$ and the clause. -/)]
theorem clauseValsN_polyTime {N : α → ℕ} {C : α → List (ℕ × Bool)} (hN : PolyTime N)
    (hC : PolyTime C) : PolyTime fun x => clauseValsN (N x) (C x) := by
  unfold clauseValsN
  fun_prop

end Certs

end CertFO

end TC0SubExp
