import TC0SubExp.Uniform.Cert.NetworkCert

/-!
# The network of a CNF over `Fin` types (stage U5, part G-occ)

The incidence network `H.toNetwork` of a CNF has the literal occurrences `H.Occ` (a dependent
type over the clauses) as wires; every view and every certificate of a network
(`Uniform/Cert/ViewNet.lean`, `L.networkRefute.gen_polyTime`) is for a network over `Fin` types.
This module numbers the occurrences and transports the network.

* **Transport along an equivalence of the wires** (`Network.mapWires`, any `E ≃ E'`): the
  expressions of the transported network are the renamed expressions, provided the equivalence
  is order-preserving for the two enumerations (`(enum E).map e = enum E'`):
  `mapWires_targetExpr`, `mapWires_constraintAtoms`; the semantics (`mapWires_target`, maximum
  degree, number of wires) is transported without that hypothesis.
* **The enumeration of the occurrences** is the lexicographic one (`enum_occ`, proved from the
  instances), and `occEquiv H : H.Occ ≃ Fin H.numLits` is the position in it, so it is
  order-preserving (`map_occEquiv_enum`). `netFin H := H.toNetwork.mapWires (occEquiv H)`.
* **Back to the occurrences**: the renaming `occRen H` of the endpoint bits of `netFin H` to
  those of `H.toNetwork` maps the constraint judgement of `netFin H` to that of `H.toNetwork`
  (`rename_constraintJ_netFin`), hence `LRealizes.netFin_rename`, and the composite generator
  `L.cnfOfNetFin.gen` with its realized statement `LRealizes.cnf_of_net_fin`.
* **The view of `netFin H` from the raw CNF** (`cnfNetView N m R`, `netIs_cnfNetView`), with a
  unary bound `N` on the numbers of entries of the tables (the hypotheses of
  `L.cnfOfNetwork.gen_polyTime`).
* **Erasures**: `sumVal` (numbered bits), `occVal` (occurrences as pairs), and the single
  numbering `Sum.elim val (nE + ·)` of the physical layouts; conversions `occNumVal`
  (number to pair, through the list `occPairs R` of the pairs in order), `occNum` (pair to
  number), `bitOfSum`, `sumOfBit`.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO

universe u v w

/-! ### Renaming twice -/

section RenameComp

variable {V : Type u} {W : Type v} {Z : Type w}

@[blueprint "uni:occ-expr-rename-comp"
  (statement := /-- Renaming an expression along $f$ and then along $g$ is renaming it along
    $g\circ f$. -/)]
theorem occ_expr_rename_comp (f : V → W) (g : W → Z) (e : Expr V) :
    (e.rename f).rename g = e.rename (g ∘ f) := by
  induction e with
  | const c => rfl
  | tab xs t => simp only [Expr.rename, List.map_map]
  | neg a ih => simp only [Expr.rename, ih]
  | add a b iha ihb => simp only [Expr.rename, iha, ihb]
  | mul a b iha ihb => simp only [Expr.rename, iha, ihb]
  | sum es ih =>
    simp only [Expr.rename, Expr.renameList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)
  | prod es ih =>
    simp only [Expr.rename, Expr.renameList_eq_map, List.map_map]
    exact congrArg _ (List.map_congr_left fun e he => ih e he)

@[blueprint "uni:occ-expr-rename-id"
  (statement := /-- Renaming an expression along the identity does not change it. -/)]
theorem occ_expr_rename_id (e : Expr V) : e.rename id = e := by
  induction e with
  | const c => rfl
  | tab xs t => simp only [Expr.rename, List.map_id]
  | neg a ih => simp only [Expr.rename, ih]
  | add a b iha ihb => simp only [Expr.rename, iha, ihb]
  | mul a b iha ihb => simp only [Expr.rename, iha, ihb]
  | sum es ih =>
    simp only [Expr.rename, Expr.renameList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id' es))
  | prod es ih =>
    simp only [Expr.rename, Expr.renameList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id' es))

@[blueprint "uni:occ-atom-rename-comp"
  (statement := /-- Renaming an atom along $f$ and then along $g$ is renaming it along
    $g\circ f$. -/)]
theorem occ_atom_rename_comp (f : V → W) (g : W → Z) (P : Atom V) :
    (P.rename f).rename g = P.rename (g ∘ f) := by
  cases P <;> simp [Atom.rename, occ_expr_rename_comp]

@[blueprint "uni:occ-atom-rename-id"
  (statement := /-- Renaming an atom along the identity does not change it. -/)]
theorem occ_atom_rename_id (P : Atom V) : P.rename id = P := by
  cases P <;> simp [Atom.rename, occ_expr_rename_id]

end RenameComp

/-! ### Table terms along an injective renaming -/

section AssignOf

variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]

@[blueprint "uni:occ-idx-of-map"
  (statement := /-- For an injective $\theta$, the position of $\theta v$ in $\theta(\mathbf x)$
    is the position of $v$ in $\mathbf x$. -/)]
theorem occ_idxOf_map {θ : X → Y} (hθ : Function.Injective θ) (v : X) :
    ∀ xs : List X, (xs.map θ).idxOf (θ v) = xs.idxOf v
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, occ_idxOf_map hθ v xs]
    by_cases h : x = v
    · subst h; simp
    · have h' : θ x ≠ θ v := fun e => h (hθ e)
      simp [h, h']

@[blueprint "uni:occ-assign-of-map"
  (statement := /-- For an injective renaming $\theta$, the assignment $\theta(\mathbf
    x)\mapsto a$ at $\theta v$ is the assignment $\mathbf x\mapsto a$ at $v$. -/)]
theorem occ_assignOf_map {θ : X → Y} (hθ : Function.Injective θ) (xs : List X) (a : List Bool)
    (v : X) : assignOf (xs.map θ) a (θ v) = assignOf xs a v := by
  simp only [assignOf, occ_idxOf_map hθ]

end AssignOf


/-! ### Transport of a network along an equivalence of the wires -/

section MapWires

variable {U V E E' : Type*}

/-- The network with the wires renamed along an equivalence. -/
@[blueprint "uni:occ-map-wires"
  (statement := /-- For a network $N$ with wires $E$ and an equivalence $e\colon E\simeq E'$,
    the network $N^e$ with wires $E'$: the wire $e(o)$ has the ends of $o$, and the local
    predicates read the bits of the wires $e(o)$ as those of the wires $o$. -/)]
def _root_.TC0SubExp.Network.mapWires (N : Network U V E) (e : E ≃ E') : Network U V E' where
  src i := N.src (e.symm i)
  tgt i := N.tgt (e.symm i)
  predU u x := N.predU u fun o => x ⟨e o.1, by simp [o.2]⟩
  predV v y := N.predV v fun o => y ⟨e o.1, by simp [o.2]⟩

/-- The renaming of the endpoint bits along an equivalence of the wires. -/
@[blueprint "uni:occ-wire-ren"
  (statement := /-- The renaming $x_o\mapsto x_{e(o)}$, $y_o\mapsto y_{e(o)}$ of the endpoint
    bits along an equivalence $e$ of the wires. -/)]
def wireRen (e : E ≃ E') : E ⊕ E → E' ⊕ E' := Sum.map e e

@[blueprint "uni:occ-wire-ren-injective"
  (statement := /-- The renaming of the endpoint bits along an equivalence of the wires is
    injective. -/)]
theorem wireRen_injective (e : E ≃ E') : Function.Injective (wireRen e) :=
  Sum.map_injective.2 ⟨e.injective, e.injective⟩

@[blueprint "uni:occ-wire-ren-symm-comp"
  (statement := /-- Renaming along $e$ and then along $e^{-1}$ is the identity. -/)]
theorem wireRen_symm_comp (e : E ≃ E') : wireRen e.symm ∘ wireRen e = id := by
  funext b; rcases b with o | o <;> simp [wireRen]

@[blueprint "uni:occ-wire-ren-comp-symm"
  (statement := /-- Renaming along $e^{-1}$ and then along $e$ is the identity. -/)]
theorem wireRen_comp_symm (e : E ≃ E') : wireRen e ∘ wireRen e.symm = id := by
  funext b; rcases b with o | o <;> simp [wireRen]

@[simp, blueprint "uni:occ-map-wires-src"
  (statement := /-- The source of the wire $i$ of $N^e$ is the source of $e^{-1}(i)$ in $N$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_src (N : Network U V E) (e : E ≃ E') (i : E') :
    (N.mapWires e).src i = N.src (e.symm i) := rfl

@[simp, blueprint "uni:occ-map-wires-tgt"
  (statement := /-- The target of the wire $i$ of $N^e$ is the target of $e^{-1}(i)$ in $N$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_tgt (N : Network U V E) (e : E ≃ E') (i : E') :
    (N.mapWires e).tgt i = N.tgt (e.symm i) := rfl

@[blueprint "uni:occ-map-wires-eval-u"
  (statement := /-- The predicate of $u$ in $N^e$ at $x$ is the predicate of $u$ in $N$ at
    $x\circ e$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_evalU (N : Network U V E) (e : E ≃ E') (u : U)
    (x : E' → Bool) :
    (N.mapWires e).evalU u x = N.evalU u (x ∘ e) := rfl

@[blueprint "uni:occ-map-wires-eval-v"
  (statement := /-- The predicate of $v$ in $N^e$ at $y$ is the predicate of $v$ in $N$ at
    $y\circ e$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_evalV (N : Network U V E) (e : E ≃ E') (v : V)
    (y : E' → Bool) :
    (N.mapWires e).evalV v y = N.evalV v (y ∘ e) := rfl

@[blueprint "uni:occ-end-u-ren"
  (statement := /-- The $U$-endpoint bits of $\xi$ along $e$ are the $U$-endpoint bits of $\xi$
    renamed along $e$. -/)]
theorem endU_comp_wireRen (e : E ≃ E') (ξ : E' ⊕ E' → Bool) :
    endU ξ ∘ e = endU (ξ ∘ wireRen e) := rfl

@[blueprint "uni:occ-end-v-ren"
  (statement := /-- The $V$-endpoint bits of $\xi$ along $e$ are the $V$-endpoint bits of $\xi$
    renamed along $e$. -/)]
theorem endV_comp_wireRen (e : E ≃ E') (ξ : E' ⊕ E' → Bool) :
    endV ξ ∘ e = endV (ξ ∘ wireRen e) := rfl

section Deg

variable [Fintype E] [Fintype E']

@[blueprint "uni:occ-card-filter-equiv"
  (statement := /-- Counting the elements of $E'$ whose preimage under $e$ has a property is
    counting the elements of $E$ with it. -/)]
theorem card_filter_equiv (e : E ≃ E') (p : E → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : E' => p (e.symm i)).card =
      (Finset.univ.filter fun o : E => p o).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.coe_toEmbedding]
  exact ⟨fun h => ⟨e.symm i, h, by simp⟩, fun ⟨o, ho, hi⟩ => by subst hi; simpa using ho⟩

@[blueprint "uni:occ-map-wires-max-deg"
  (statement := /-- $N^e$ has the degrees of $N$; in particular it has maximum degree at most
    $\Delta$ iff $N$ has. -/)]
theorem _root_.TC0SubExp.Network.mapWires_maxDegLE [DecidableEq U] [DecidableEq V]
    (N : Network U V E) (e : E ≃ E') (Δ : ℕ) :
    (N.mapWires e).MaxDegLE Δ ↔ N.MaxDegLE Δ := by
  have hU : ∀ u, (N.mapWires e).toBigraph.degU u = N.toBigraph.degU u := fun u =>
    card_filter_equiv e fun o => N.src o = u
  have hV : ∀ v, (N.mapWires e).toBigraph.degV v = N.toBigraph.degV v := fun v =>
    card_filter_equiv e fun o => N.tgt o = v
  simp only [Network.MaxDegLE, Atlas.Bigraph.MaxDegLE, hU, hV]

@[blueprint "uni:occ-map-wires-target"
  (statement := /-- The target function of $N^e$ at $\xi$ is the target function of $N$ at
    $\xi\circ e$ (renaming of the endpoint bits). -/)]
theorem _root_.TC0SubExp.Network.mapWires_target [Fintype U] [Fintype V] (N : Network U V E)
    (e : E ≃ E') (ξ : E' ⊕ E' → Bool) :
    (N.mapWires e).target ξ = N.target (ξ ∘ wireRen e) := by
  simp only [Network.target, Network.P]
  congr 1
  exact (Fintype.prod_equiv e _ _ fun o => rfl).symm

end Deg

section Exprs

@[blueprint "uni:occ-map-wires-vars-u"
  (statement := /-- If $e$ maps the enumeration of $E$ to that of $E'$, the bits at a vertex $u$
    of $N^e$ are the renamed bits at $u$ of $N$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_varsU [FinEnum E] [FinEnum E'] [DecidableEq U]
    (N : Network U V E) (e : E ≃ E') (he : (enum E).map e = enum E') (u : U) :
    (N.mapWires e).varsU u = (N.varsU u).map (wireRen e) := by
  simp only [Network.varsU, ← he, List.filter_map, List.map_map]
  congr 1
  exact List.filter_congr fun o _ => by simp

@[blueprint "uni:occ-map-wires-vars-v"
  (statement := /-- If $e$ maps the enumeration of $E$ to that of $E'$, the bits at a vertex $v$
    of $N^e$ are the renamed bits at $v$ of $N$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_varsV [FinEnum E] [FinEnum E'] [DecidableEq V]
    (N : Network U V E) (e : E ≃ E') (he : (enum E).map e = enum E') (v : V) :
    (N.mapWires e).varsV v = (N.varsV v).map (wireRen e) := by
  simp only [Network.varsV, ← he, List.filter_map, List.map_map]
  congr 1
  exact List.filter_congr fun o _ => by simp

@[blueprint "uni:occ-map-wires-pred-u"
  (statement := /-- If $e$ maps the enumeration of $E$ to the enumeration of $E'$, the table
    term of a vertex $u$ of $N^e$ is the renamed table term of $u$ in $N$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_predUExpr [FinEnum E] [DecidableEq E] [FinEnum E']
    [DecidableEq E'] [DecidableEq U] (N : Network U V E) (e : E ≃ E')
    (he : (enum E).map e = enum E') (u : U) :
    (N.mapWires e).predUExpr u = (N.predUExpr u).rename (wireRen e) := by
  simp only [Network.predUExpr, tabOf, Expr.rename, N.mapWires_varsU e he u]
  congr 1
  funext a
  rw [Network.mapWires_evalU, endU_comp_wireRen]
  congr 3
  funext b
  exact occ_assignOf_map (wireRen_injective e) _ a (Sum.inl b)

@[blueprint "uni:occ-map-wires-pred-v"
  (statement := /-- If $e$ maps the enumeration of $E$ to the enumeration of $E'$, the table
    term of a vertex $v$ of $N^e$ is the renamed table term of $v$ in $N$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_predVExpr [FinEnum E] [DecidableEq E] [FinEnum E']
    [DecidableEq E'] [DecidableEq V] (N : Network U V E) (e : E ≃ E')
    (he : (enum E).map e = enum E') (v : V) :
    (N.mapWires e).predVExpr v = (N.predVExpr v).rename (wireRen e) := by
  simp only [Network.predVExpr, tabOf, Expr.rename, N.mapWires_varsV e he v]
  congr 1
  funext a
  rw [Network.mapWires_evalV, endV_comp_wireRen]
  congr 3
  funext b
  exact occ_assignOf_map (wireRen_injective e) _ a (Sum.inr b)

@[blueprint "uni:occ-wire-tab-ren"
  (statement := /-- The table term of the wire $e(o)$ is the renamed table term of the wire
    $o$. -/)]
theorem wireTab_wireRen [DecidableEq E] [DecidableEq E'] (e : E ≃ E') (o : E) :
    Network.wireTab (e o) = (Network.wireTab o).rename (wireRen e) := by
  simp only [Network.wireTab, tabOf, Expr.rename, List.map_cons, List.map_nil]
  congr 1
  funext a
  have h1 := occ_assignOf_map (wireRen_injective e) [Sum.inl o, Sum.inr o] a (Sum.inl o)
  have h2 := occ_assignOf_map (wireRen_injective e) [Sum.inl o, Sum.inr o] a (Sum.inr o)
  simp only [List.map_cons, List.map_nil] at h1 h2
  simp only [wireRen, Sum.map_inl, Sum.map_inr] at h1 h2
  rw [h1, h2]

@[blueprint "uni:occ-wire-expr-ren"
  (statement := /-- If $e$ maps the enumeration of $E$ to the enumeration of $E'$, the
    expression of $W$ on $E'$ is the renamed expression of $W$ on $E$. -/)]
theorem wireExpr_wireRen [Fintype E] [FinEnum E] [DecidableEq E] [Fintype E'] [FinEnum E']
    [DecidableEq E'] (e : E ≃ E') (he : (enum E).map e = enum E') :
    Network.wireExpr E' = (Network.wireExpr E).rename (wireRen e) := by
  simp only [Network.wireExpr, Expr.rename, Expr.renameList_eq_map, ← he, List.map_map]
  congr 1
  exact List.map_congr_left fun o _ => wireTab_wireRen e o

variable [Fintype E] [FinEnum E] [DecidableEq E] [Fintype E'] [FinEnum E'] [DecidableEq E']
  [FinEnum U] [FinEnum V] [DecidableEq U] [DecidableEq V]

@[blueprint "uni:occ-map-wires-target-expr"
  (statement := /-- If $e$ maps the enumeration of $E$ to the enumeration of $E'$, the
    expression of the target function of $N^e$ is the renamed expression of the target
    function of $N$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_targetExpr (N : Network U V E) (e : E ≃ E')
    (he : (enum E).map e = enum E') :
    (N.mapWires e).targetExpr = N.targetExpr.rename (wireRen e) := by
  simp only [Network.targetExpr, Network.phiExpr, Expr.rename, Expr.renameList_eq_map,
    List.map_append, List.map_map, wireExpr_wireRen e he]
  congr 3
  · exact List.map_congr_left fun u _ => N.mapWires_predUExpr e he u
  · exact List.map_congr_left fun v _ => N.mapWires_predVExpr e he v

omit [Fintype E] [Fintype E'] in
@[blueprint "uni:occ-map-wires-constraints"
  (statement := /-- If $e$ maps the enumeration of $E$ to the enumeration of $E'$, the
    constraint atoms of $N^e$ are the renamed constraint atoms of $N$. -/)]
theorem _root_.TC0SubExp.Network.mapWires_constraintAtoms (N : Network U V E) (e : E ≃ E')
    (he : (enum E).map e = enum E') :
    (N.mapWires e).constraintAtoms = N.constraintAtoms.map (Atom.rename (wireRen e)) := by
  simp only [Network.constraintAtoms, List.map_append, List.map_map, ← he]
  congr 1
  · exact List.map_congr_left fun u _ => by
      simp [Atom.rename, Expr.rename, N.mapWires_predUExpr e he u]
  congr 1
  · exact List.map_congr_left fun v _ => by
      simp [Atom.rename, Expr.rename, N.mapWires_predVExpr e he v]
  · exact List.map_congr_left fun o _ => by
      simp [Atom.rename, Expr.rename, wireTab_wireRen e o]

omit [Fintype E] [Fintype E'] in
@[blueprint "uni:occ-map-wires-constraints-back"
  (statement := /-- The constraint judgement of $N^e$, renamed back along $e^{-1}$, is the
    constraint judgement of $N$. -/)]
theorem _root_.TC0SubExp.Network.rename_constraintJ_mapWires (N : Network U V E)
    (e : E ≃ E') (he : (enum E).map e = enum E') :
    ((N.mapWires e).constraintAtoms ⟹ᶜ []).rename (wireRen e.symm) =
      (N.constraintAtoms ⟹ᶜ []) := by
  rw [Judgement.rename_mk, N.mapWires_constraintAtoms e he, List.map_map, List.map_nil]
  congr 1
  refine (List.map_congr_left fun P _ => ?_).trans (List.map_id' _)
  simp only [Function.comp_apply, occ_atom_rename_comp, wireRen_symm_comp, occ_atom_rename_id]

@[blueprint "uni:occ-map-wires-size"
  (statement := /-- If $e$ maps the enumeration of $E$ to the enumeration of $E'$, the
    expressions of the target functions of $N^e$ and $N$ have the same size. -/)]
theorem _root_.TC0SubExp.Network.mapWires_size_targetExpr (N : Network U V E) (e : E ≃ E')
    (he : (enum E).map e = enum E') :
    (N.mapWires e).targetExpr.size = N.targetExpr.size := by
  rw [N.mapWires_targetExpr e he, Expr.size_rename]

end Exprs

end MapWires

/-! ### The numbering of the occurrences -/

section Occ

variable {m : ℕ}

@[blueprint "uni:occ-enum-occ"
  (statement := /-- The enumeration of the literal occurrences of a CNF (the instance of the
    dependent sum) is the lexicographic one: the clauses in order, and in each clause the
    positions in order. -/)]
theorem enum_occ (H : CNF m) :
    enum H.Occ = (List.finRange H.length).flatMap fun j =>
      (List.finRange (H.get j).length).map (Sigma.mk j) := by
  rw [enum_sigma]
  simp only [enum_fin]

@[blueprint "uni:occ-length-enum-occ"
  (statement := /-- The enumeration of the occurrences has $|F|_{\mathrm{lit}}$ entries, the
    number of literal occurrences. -/)]
theorem length_enum_occ (H : CNF m) : (enum H.Occ).length = H.numLits := by
  rw [length_enum, H.card_occ]

/-- The numbering of the occurrences: the position in the enumeration. -/
@[blueprint "uni:occ-equiv"
  (statement := /-- The numbering $o\mapsto\#o$ of the literal occurrences of a CNF $H$ by
    $\{0,\dots,|H|_{\mathrm{lit}}-1\}$: the position of $o$ in the enumeration of the
    occurrences (the lexicographic order of the pairs (clause, position)). -/)]
def occEquiv (H : CNF m) : H.Occ ≃ Fin H.numLits where
  toFun o := ⟨(enum H.Occ).idxOf o,
    length_enum_occ H ▸ List.idxOf_lt_length_iff.2 (mem_enum o)⟩
  invFun i := (enum H.Occ)[i.1]'(by rw [length_enum_occ]; exact i.2)
  left_inv o := List.getElem_idxOf _
  right_inv i := Fin.ext ((nodup_enum _).idxOf_getElem _ _)

@[blueprint "uni:occ-equiv-val"
  (statement := /-- The number $\#o$ of an occurrence is its position in the enumeration of the
    occurrences. -/)]
theorem occEquiv_val (H : CNF m) (o : H.Occ) :
    ((occEquiv H o : Fin H.numLits) : ℕ) = (enum H.Occ).idxOf o := rfl

@[blueprint "uni:occ-equiv-symm-apply"
  (statement := /-- The occurrence numbered $i$ is the entry $i$ of the enumeration of the
    occurrences. -/)]
theorem occEquiv_symm_apply (H : CNF m) (i : Fin H.numLits) :
    (occEquiv H).symm i = (enum H.Occ)[i.1]'(by rw [length_enum_occ]; exact i.2) := rfl

@[blueprint "uni:occ-map-equiv-enum"
  (statement := /-- The numbering of the occurrences is order-preserving: it maps the
    enumeration of the occurrences to $(0,1,\dots,|H|_{\mathrm{lit}}-1)$. -/)]
theorem map_occEquiv_enum (H : CNF m) :
    (enum H.Occ).map (occEquiv H) = enum (Fin H.numLits) := by
  rw [enum_fin]
  apply List.ext_getElem (by rw [List.length_map, List.length_finRange, length_enum_occ])
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_finRange]
  exact Fin.ext ((nodup_enum _).idxOf_getElem _ _)

/-- The incidence network of a CNF with the occurrences numbered. -/
@[blueprint "uni:occ-net-fin"
  (statement := /-- The incidence network $N_H$ of a CNF $H$ on $m$ variables with the
    occurrences numbered: a network over $\{0,\dots,m-1\}$, $\{0,\dots,|H|-1\}$,
    $\{0,\dots,|H|_{\mathrm{lit}}-1\}$, the wire $\#o$ being the occurrence $o$. -/)]
def netFin (H : CNF m) : Network (Fin m) (Fin H.length) (Fin H.numLits) :=
  H.toNetwork.mapWires (occEquiv H)

/-- The renaming of the endpoint bits of `netFin H` to those of the network of `H`. -/
@[blueprint "uni:occ-ren"
  (statement := /-- The renaming of the endpoint bits $x_{\#o}$, $y_{\#o}$ of the numbered
    network to the endpoint bits $x_o$, $y_o$ of the incidence network. -/)]
def occRen (H : CNF m) : Fin H.numLits ⊕ Fin H.numLits → H.Occ ⊕ H.Occ :=
  wireRen (occEquiv H).symm

@[blueprint "uni:occ-net-fin-target-expr"
  (statement := /-- The expression of the target function of the numbered network is the
    renamed expression of the target function of the incidence network. -/)]
theorem netFin_targetExpr (H : CNF m) :
    (netFin H).targetExpr = H.toNetwork.targetExpr.rename (wireRen (occEquiv H)) :=
  H.toNetwork.mapWires_targetExpr _ (map_occEquiv_enum H)

@[blueprint "uni:occ-net-fin-size"
  (statement := /-- The numbered network and the incidence network have expressions of the
    target function of the same size. -/)]
theorem size_targetExpr_netFin (H : CNF m) :
    (netFin H).targetExpr.size = H.toNetwork.targetExpr.size :=
  H.toNetwork.mapWires_size_targetExpr _ (map_occEquiv_enum H)

@[blueprint "uni:occ-net-fin-constraints"
  (statement := /-- The constraint atoms of the numbered network are the renamed constraint
    atoms of the incidence network. -/)]
theorem netFin_constraintAtoms (H : CNF m) :
    (netFin H).constraintAtoms =
      H.toNetwork.constraintAtoms.map (Atom.rename (wireRen (occEquiv H))) :=
  H.toNetwork.mapWires_constraintAtoms _ (map_occEquiv_enum H)

@[blueprint "uni:occ-rename-constraint-j"
  (statement := /-- The constraint judgement $\mathrm{constraints}\Rightarrow$ of the numbered
    network, renamed along $\#o\mapsto o$, is the constraint judgement of the incidence
    network. -/)]
theorem rename_constraintJ_netFin (H : CNF m) :
    ((netFin H).constraintAtoms ⟹ᶜ []).rename (occRen H) =
      (H.toNetwork.constraintAtoms ⟹ᶜ []) :=
  H.toNetwork.rename_constraintJ_mapWires _ (map_occEquiv_enum H)

@[blueprint "uni:occ-net-fin-target"
  (statement := /-- The target function of the numbered network is the target function of the
    incidence network after the renaming of the endpoint bits; in particular it vanishes
    identically iff that of the incidence network does. -/)]
theorem netFin_target (H : CNF m) (ξ : Fin H.numLits ⊕ Fin H.numLits → Bool) :
    (netFin H).target ξ = H.toNetwork.target (ξ ∘ wireRen (occEquiv H)) :=
  H.toNetwork.mapWires_target _ ξ

@[blueprint "uni:occ-net-fin-target-zero"
  (statement := /-- If the target function of the incidence network vanishes identically, so does
    that of the numbered network. -/)]
theorem netFin_target_eq_zero (H : CNF m) (h : ∀ ξ, H.toNetwork.target ξ = 0)
    (ξ : Fin H.numLits ⊕ Fin H.numLits → Bool) : (netFin H).target ξ = 0 := by
  rw [netFin_target, h]

@[blueprint "uni:occ-net-fin-max-deg"
  (statement := /-- The numbered network has maximum degree at most $\Delta$ iff the incidence
    network has. -/)]
theorem netFin_maxDegLE (H : CNF m) (Δ : ℕ) :
    (netFin H).MaxDegLE Δ ↔ H.toNetwork.MaxDegLE Δ :=
  H.toNetwork.mapWires_maxDegLE _ Δ

end Occ

/-! ### First-order numbering and the conversions between the erasures -/

section Erasures

variable {m : ℕ} {H : CNF m} {R : List (List (ℕ × Bool))}

/-- The occurrences of a raw CNF as pairs (clause, position), in order. -/
@[blueprint "uni:occ-pairs"
  (statement := /-- The list of the occurrences $(j,p)$ of a raw CNF $R$ ($j<|R|$,
    $p<|R_j|$) in the lexicographic order. -/)]
def occPairs (R : List (List (ℕ × Bool))) : List (ℕ × ℕ) :=
  (List.range R.length).flatMap fun j => (List.range (R.getD j []).length).map fun p => (j, p)

/-- The occurrence with a given number, as a pair. -/
@[blueprint "uni:occ-of-num"
  (statement := /-- The occurrence numbered $k$ of a raw CNF, as a pair (clause, position):
    the entry $k$ of the list of the occurrences ($k$ below the number of occurrences). -/)]
def occOfNum (R : List (List (ℕ × Bool))) (k : ℕ) : ℕ × ℕ := (occPairs R).getD k (0, 0)

/-- The conversion of the numbered endpoint bits to the occurrence codes. -/
@[blueprint "uni:occ-num-val"
  (statement := /-- The conversion $x_k\mapsto x_{(j,p)}$, $y_k\mapsto y_{(j,p)}$ of the
    numbered endpoint bits to the codes of the occurrences, $(j,p)$ the occurrence numbered
    $k$. -/)]
def occNumVal (R : List (List (ℕ × Bool))) : ℕ ⊕ ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
  Sum.map (occOfNum R) (occOfNum R)

/-- The number of an occurrence given as a pair. -/
@[blueprint "uni:occ-num"
  (statement := /-- The number of the occurrence $(j,p)$ of a raw CNF: its position in the
    list of the occurrences. -/)]
def occNum (R : List (List (ℕ × Bool))) (q : ℕ × ℕ) : ℕ := (occPairs R).idxOf q

/-- The single numbering of the endpoint bits (`x_e ↦ e`, `y_e ↦ nE + e`). -/
@[blueprint "uni:occ-bit-of-sum"
  (statement := /-- The numbering $x_e\mapsto e$, $y_e\mapsto n_E+e$ of the numbered endpoint
    bits (the erasure of the layouts of the physical blocks). -/)]
def bitOfSum (nE : ℕ) : ℕ ⊕ ℕ → ℕ := Sum.elim id (nE + ·)

/-- The inverse of `bitOfSum` on the bits of the wires `e < nE`. -/
@[blueprint "uni:occ-sum-of-bit"
  (statement := /-- The endpoint bit with the number $k$: $x_k$ if $k<n_E$, $y_{k-n_E}$
    otherwise. -/)]
def sumOfBit (nE k : ℕ) : ℕ ⊕ ℕ := if k < nE then .inl k else .inr (k - nE)

/-- The pair of an occurrence. -/
@[blueprint "uni:occ-pair"
  (statement := /-- The occurrence $(j,p)$ as a pair of numbers. -/)]
def occPair (o : H.Occ) : ℕ × ℕ := ((o.1 : ℕ), (o.2 : ℕ))

@[blueprint "uni:occ-pair-injective"
  (statement := /-- An occurrence is determined by its pair of numbers. -/)]
theorem occPair_injective : Function.Injective (occPair (H := H)) := by
  rintro ⟨j, p⟩ ⟨j', p'⟩ h
  simp only [occPair, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain rfl : j = j' := Fin.ext h1
  obtain rfl : p = p' := Fin.ext h2
  rfl

@[blueprint "uni:occ-map-pair-enum"
  (statement := /-- For a CNF $H$ with raw clauses $R$, the enumeration of the occurrences of
    $H$, as pairs of numbers, is the list of the occurrences of $R$. -/)]
theorem map_occPair_enum (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) :
    (enum H.Occ).map occPair = occPairs R := by
  rw [enum_occ, List.map_flatMap, occPairs, ← length_of_raw hR, ← map_val_finRange,
    List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.map_map, getD_eq_of_raw hR, List.length_map, ← map_val_finRange, List.map_map]
  rfl

@[blueprint "uni:occ-length-pairs"
  (statement := /-- The list of the occurrences of the raw CNF has $|H|_{\mathrm{lit}}$ entries.
    -/)]
theorem length_occPairs (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) :
    (occPairs R).length = H.numLits := by
  rw [← map_occPair_enum hR, List.length_map, length_enum_occ]

@[blueprint "uni:occ-nodup-pairs"
  (statement := /-- The list of the occurrences of the raw CNF has no repetition. -/)]
theorem nodup_occPairs (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) :
    (occPairs R).Nodup := by
  rw [← map_occPair_enum hR]
  exact (nodup_enum _).map occPair_injective

@[blueprint "uni:occ-of-num-eq"
  (statement := /-- The occurrence numbered $i$, as a pair, is the entry $i$ of the list of
    the occurrences of the raw CNF. -/)]
theorem occOfNum_eq (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (i : Fin H.numLits) : occOfNum R i = occPair ((occEquiv H).symm i) := by
  have hi : (i : ℕ) < ((enum H.Occ).map occPair).length := by
    rw [List.length_map, length_enum_occ]; exact i.2
  rw [occOfNum, ← map_occPair_enum hR, List.getD_eq_getElem _ _ hi, List.getElem_map,
    occEquiv_symm_apply]

@[blueprint "uni:occ-num-eq"
  (statement := /-- The number of the pair of an occurrence $o$ is $\#o$. -/)]
theorem occNum_eq (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) (o : H.Occ) :
    occNum R (occPair o) = (occEquiv H o : ℕ) := by
  rw [occNum, occEquiv_val, ← map_occPair_enum hR, occ_idxOf_map occPair_injective]

@[blueprint "uni:occ-val-occ-ren"
  (statement := /-- \textbf{From the numbered bits to the occurrence codes.} The occurrence
    code of the renamed bit $\#o\mapsto o$ is the conversion of the numbered bit:
    $\mathrm{occVal}\circ\mathrm{occRen}=\mathrm{occNumVal}_R\circ\mathrm{sumVal}$. -/)]
theorem occVal_occRen (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (b : Fin H.numLits ⊕ Fin H.numLits) : occVal H (occRen H b) = occNumVal R (sumVal b) := by
  rcases b with i | i <;>
    simp only [occRen, wireRen, occVal, occNumVal, sumVal, Sum.map_inl, Sum.map_inr,
      occOfNum_eq hR] <;> rfl

@[blueprint "uni:occ-val-comp-ren"
  (statement := /-- $\mathrm{occVal}\circ\mathrm{occRen}=\mathrm{occNumVal}_R\circ\mathrm{sumVal}$
    as functions. -/)]
theorem occVal_comp_occRen (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R) :
    occVal H ∘ occRen H = occNumVal R ∘ sumVal :=
  funext (occVal_occRen hR)

@[blueprint "uni:occ-sum-val-ren"
  (statement := /-- \textbf{From the occurrence codes to the numbered bits.} The numbered bit
    of $o\mapsto\#o$ is the number of the occurrence code. -/)]
theorem sumVal_wireRen (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    (b : H.Occ ⊕ H.Occ) :
    sumVal (wireRen (occEquiv H) b) = Sum.map (occNum R) (occNum R) (occVal H b) := by
  rcases b with o | o <;>
    simp only [wireRen, occVal, sumVal, Sum.map_inl, Sum.map_inr] <;>
    rw [← occPair, occNum_eq hR]

@[blueprint "uni:occ-bit-of-sum-val"
  (statement := /-- The single numbering of the endpoint bits is $\mathrm{bitOfSum}\circ
    \mathrm{sumVal}$ ($x_e\mapsto e$, $y_e\mapsto n_E+e$). -/)]
theorem bitOfSum_sumVal {nE : ℕ} (b : Fin nE ⊕ Fin nE) :
    bitOfSum nE (sumVal b) =
      Sum.elim (fun e : Fin nE => (e : ℕ)) (fun e : Fin nE => nE + (e : ℕ)) b := by
  rcases b with e | e <;> rfl

@[blueprint "uni:occ-sum-of-bit-sum-val"
  (statement := /-- $\mathrm{sumOfBit}$ inverts the single numbering on the endpoint bits of the
    wires $e<n_E$. -/)]
theorem sumOfBit_bitOfSum {nE : ℕ} (b : Fin nE ⊕ Fin nE) :
    sumOfBit nE (bitOfSum nE (sumVal b)) = sumVal b := by
  rcases b with e | e
  · simp [bitOfSum, sumOfBit, sumVal, e.2]
  · simp [bitOfSum, sumOfBit, sumVal]

end Erasures

/-! ### The view of the numbered network from the raw CNF -/

section View

variable {nU nV nE : ℕ}

@[blueprint "uni:occ-length-wires-at-src"
  (statement := /-- The number of wires at a vertex $u$ read from the list of the sources is the
    number of bits at $u$. -/)]
theorem occ_length_wiresAt_src (N : Network (Fin nU) (Fin nV) (Fin nE)) {w : NetView}
    (h1 : (List.finRange nE).map (fun e => (N.src e : ℕ)) = w.1) (u : Fin nU) :
    (wiresAt w.1 u).length = (N.varsU u).length := by
  have h := congrArg List.length (map_varsU N h1 u)
  simpa using h.symm

@[blueprint "uni:occ-length-wires-at-tgt"
  (statement := /-- The number of wires at a vertex $v$ read from the list of the targets is the
    number of bits at $v$. -/)]
theorem occ_length_wiresAt_tgt (N : Network (Fin nU) (Fin nV) (Fin nE)) {w : NetView}
    (h2 : (List.finRange nE).map (fun e => (N.tgt e : ℕ)) = w.2.1) (v : Fin nV) :
    (wiresAt w.2.1 v).length = (N.varsV v).length := by
  have h := congrArg List.length (map_varsV N h2 v)
  simpa using h.symm

@[blueprint "uni:occ-net-is-of-of-expr"
  (statement := /-- A quadruple is the view of a network over $\mathrm{Fin}$ types as soon as
    its first two lists are the sources and the targets of the wires and the list of every
    vertex is the list of values of the first-order form of the table term of its local
    predicate. -/)]
theorem netIs_of_ofExpr (N : Network (Fin nU) (Fin nV) (Fin nE)) {w : NetView}
    (h1 : (List.finRange nE).map (fun e => (N.src e : ℕ)) = w.1)
    (h2 : (List.finRange nE).map (fun e => (N.tgt e : ℕ)) = w.2.1)
    (hU : ∀ u, ofExpr (N.predUExpr u) = .tab (N.varsU u) (w.2.2.1.getD u []))
    (hV : ∀ v, ofExpr (N.predVExpr v) = .tab (N.varsV v) (w.2.2.2.getD v [])) :
    NetIs N w := by
  refine ⟨h1, h2, fun u => ?_, fun v => ?_⟩
  · have hu := hU u
    simp only [Network.predUExpr, tabOf, ofExpr, FExpr.tab.injEq, true_and] at hu
    rw [occ_length_wiresAt_src N h1 u, ← hu]
    refine ⟨by simp [tabulate, Cert.EncSize.length_assignments], fun ξ => ?_⟩
    rw [tabFun_tabulate (List.length_map _), ← N.eval_predUExpr u ξ]
    rfl
  · have hv := hV v
    simp only [Network.predVExpr, tabOf, ofExpr, FExpr.tab.injEq, true_and] at hv
    rw [occ_length_wiresAt_tgt N h2 v, ← hv]
    refine ⟨by simp [tabulate, Cert.EncSize.length_assignments], fun ξ => ?_⟩
    rw [tabFun_tabulate (List.length_map _), ← N.eval_predVExpr v ξ]
    rfl

/-- The sources of the wires of the numbered network of a raw CNF. -/
@[blueprint "uni:occ-cnf-src"
  (statement := /-- The list of the variables of the occurrences of a raw CNF, in order: the
    sources of the wires of its numbered network. -/)]
def cnfSrcN (R : List (List (ℕ × Bool))) : List ℕ := (occPairs R).map fun q => occVarN R q.1 q.2

/-- The targets of the wires of the numbered network of a raw CNF. -/
@[blueprint "uni:occ-cnf-tgt"
  (statement := /-- The list of the clauses of the occurrences of a raw CNF, in order: the
    targets of the wires of its numbered network. -/)]
def cnfTgtN (R : List (List (ℕ × Bool))) : List ℕ := (occPairs R).map Prod.fst

/-- The view of the numbered network of a raw CNF. -/
@[blueprint "uni:occ-cnf-net-view"
  (statement := /-- The view of the numbered incidence network of a raw CNF $R$ on $m$
    variables, with a unary bound $N$: the sources and the targets of the wires, the table
    ``constant'' on $2^{d_i}$ entries for every variable $i<m$ ($d_i$ its number of
    occurrences) and the table of the signed OR on $2^{|C|}$ entries for every clause $C$. -/)]
def cnfNetView (N m : ℕ) (R : List (List (ℕ × Bool))) : NetView :=
  (cnfSrcN R, cnfTgtN R,
    (List.range m).map (fun i => allSameValsN (pow2N N (occCount R i)) (occCount R i)),
    (List.range R.length).map fun j =>
      clauseValsN (pow2N N (R.getD j []).length) (R.getD j []))

variable {m : ℕ} {H : CNF m} {R : List (List (ℕ × Bool))}

@[blueprint "uni:occ-of-expr-rename-tab"
  (statement := /-- The list of values of the first-order form of a renamed table term does not
    depend on the renaming. -/)]
theorem occ_ofExpr_rename_tab {X Y Z W : Type*} (xs : List X) (f : List Bool → ℤ)
    (θ : X → Y) (θ' : X → Z) (g : Z → W) {ys : List W} {vals : List ℤ}
    (h : (ofExpr ((Expr.tab xs f).rename θ')).map g = .tab ys vals) :
    ofExpr ((Expr.tab xs f).rename θ) = .tab (xs.map θ) vals := by
  simp only [Expr.rename, ofExpr, FExpr.map, FExpr.tab.injEq, List.length_map] at h ⊢
  exact ⟨trivial, h.2⟩

@[blueprint "uni:occ-map-fin-range"
  (statement := /-- $(0,\dots,|H|_{\mathrm{lit}}-1)$ is the image of the enumeration of the
    occurrences under the numbering. -/)]
theorem map_finRange_occEquiv (H : CNF m) :
    List.finRange H.numLits = (enum H.Occ).map (occEquiv H) := by
  rw [map_occEquiv_enum, enum_fin]

@[blueprint "uni:occ-net-is-cnf-net-view"
  (statement := /-- \textbf{The view of the numbered network of a CNF.} For a CNF $H$ with raw
    clauses $R$ and a unary bound $N$ with $2^{|C|}\le N$ for every clause $C$ and $2^{d_i}\le
    N$ for every variable $i<m$: the view computed from $(N,m,R)$ is the view of the numbered
    incidence network of $H$. -/)]
theorem netIs_cnfNetView (hR : H.map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R)
    {N : ℕ} (hNC : ∀ C ∈ R, 2 ^ C.length ≤ N) (hNV : ∀ i < m, 2 ^ occCount R i ≤ N) :
    NetIs (netFin H) (cnfNetView N m R) := by
  refine netIs_of_ofExpr _ ?_ ?_ (fun u => ?_) (fun v => ?_)
  · rw [map_finRange_occEquiv, List.map_map]
    change _ = cnfSrcN R
    rw [cnfSrcN, ← map_occPair_enum hR, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    have h := val_endVar hR (Sum.inl o)
    simp only [endVar, endVarN, occVal, Sum.elim_inl, Sum.map_inl] at h
    simp only [Function.comp_apply, netFin, Network.mapWires_src, Equiv.symm_apply_apply]
    exact h
  · rw [map_finRange_occEquiv, List.map_map]
    change _ = cnfTgtN R
    rw [cnfTgtN, ← map_occPair_enum hR, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    simp only [Function.comp_apply, netFin, Network.mapWires_tgt, Equiv.symm_apply_apply]
    rfl
  · have hval : (cnfNetView N m R).2.2.1.getD u [] =
        allSameValsN (2 ^ occCount R u) (occCount R u) := by
      simp only [cnfNetView]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
        pow2N_eq (hNV u u.2)]
    rw [hval, netFin, H.toNetwork.mapWires_varsU _ (map_occEquiv_enum H),
      H.toNetwork.mapWires_predUExpr _ (map_occEquiv_enum H)]
    have h := img_predUExpr_cnf H hR u
    simp only [Network.predUExpr, tabOf] at h ⊢
    exact occ_ofExpr_rename_tab _ _ _ _ _ h
  · have hv : (v : ℕ) < R.length := (length_of_raw hR) ▸ v.2
    have hval : (cnfNetView N m R).2.2.2.getD v [] =
        clauseValsN (2 ^ (R.getD v []).length) (R.getD v []) := by
      simp only [cnfNetView]
      rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range,
        pow2N_eq (hNC _ (getD_mem_of_raw hR v))]
    rw [hval, netFin, H.toNetwork.mapWires_varsV _ (map_occEquiv_enum H),
      H.toNetwork.mapWires_predVExpr _ (map_occEquiv_enum H)]
    have h := img_predVExpr_cnf H hR v
    simp only [Network.predVExpr, tabOf] at h ⊢
    exact occ_ofExpr_rename_tab _ _ _ _ _ h

end View

/-! ### The network level on the numbered network, back to the occurrences -/

section Realized

variable {m : ℕ}

@[blueprint "uni:occ-lrealizes-net-fin-rename"
  (statement := /-- If $\rho$ realizes a refutation $\mathsf{Cert}[c,s]\vdash
    \mathrm{constraints}(N_H^{\#})\Rightarrow$ of the constraints of the numbered network,
    then its renaming along $\#o\mapsto o$ realizes the refutation of the constraints of the
    incidence network, for every set of hypotheses. -/)]
theorem LRealizes.netFin_rename (H : CNF m) {c s : ℕ}
    {ρ : List (FStep (Fin H.numLits ⊕ Fin H.numLits))}
    (h : LRealizes ρ (∅ : Set (Judgement (Fin H.numLits ⊕ Fin H.numLits))) c s
      ((netFin H).constraintAtoms ⟹ᶜ []))
    (H' : Set (Judgement (H.Occ ⊕ H.Occ))) :
    LRealizes (Cert.L.renameClosed.gen (occRen H) ρ) H' c s
      (H.toNetwork.constraintAtoms ⟹ᶜ []) := by
  have h' := Cert.LRealizes.rename_closed (occRen H) h H'
  rwa [rename_constraintJ_netFin] at h'

namespace L

/-- The composite generator of the network level on the numbered network. -/
@[blueprint "uni:occ-cnf-of-net-fin-gen"
  (statement := /-- The generator from $\Rightarrow[\![P]\!]=\underline0$ on the numbered
    network of a CNF $H$ to the refutation of $H$: the refutation of the constraints of the
    numbered network, renamed along $\#o\mapsto o$, then the passage from the network to the
    CNF. -/)]
noncomputable def cnfOfNetFin.gen (H : CNF m)
    (π : List (FStep (Fin H.numLits ⊕ Fin H.numLits))) : List (FStep (Fin m)) :=
  L.cnfOfNetwork.gen H (Cert.L.renameClosed.gen (occRen H) (L.networkRefute.gen (netFin H) π))

end L

@[blueprint "uni:occ-lrealizes-cnf-of-net-fin"
  (statement := /-- \textbf{The network level on the numbered network, with the list named.}
    There are absolute constants $K_2,K_3$ such that for every CNF $H$: if $\pi$ realizes
    $\mathsf{Cert}[c_\ast,s]\vdash\ \Rightarrow[\![P]\!]=\underline0$ for the numbered network
    of $H$, then the composite generator realizes
    $\mathsf{Cert}[c_\ast,\ K_3(s+K_2(|[\![P_H]\!]|+2)^{K_2}+|H|+2)^{K_3}]
    \vdash_{\{\Rightarrow\ell_1,\dots,\ell_k\ :\ (\ell_1,\dots,\ell_k)\in H\}}\ \Rightarrow$,
    $[\![P_H]\!]$ the expression of the target function of the incidence network. -/)]
theorem LRealizes.cnf_of_net_fin : ∃ K₂ K₃ : ℕ, ∀ (m : ℕ) (H : CNF m) (s : ℕ)
    (π : List (FStep (Fin H.numLits ⊕ Fin H.numLits))),
    LRealizes π (∅ : Set (Judgement (Fin H.numLits ⊕ Fin H.numLits))) certDepth s
      ([] ⟹ᶜ [.eq (netFin H).targetExpr (.const 0)]) →
    LRealizes (L.cnfOfNetFin.gen H π) (cnfHyps H) certDepth
      (K₃ * (s + K₂ * (H.toNetwork.targetExpr.size + 2) ^ K₂ + H.encLength + 2) ^ K₃)
      ([] ⟹ᶜ []) := by
  obtain ⟨K₂, h₂⟩ := LRealizes.network_refute_cert.{0, 0, 0}
  obtain ⟨K₃, h₃⟩ := LRealizes.cnf_of_network_cert
  refine ⟨K₂, K₃, fun m H s π h => ?_⟩
  /-- Step 1: the refutation of the constraints of the numbered network. -/
  have hr := h₂ (Fin m) (Fin H.length) (Fin H.numLits) (netFin H) s π h
  rw [size_targetExpr_netFin] at hr
  /-- Step 2: renamed to the occurrences, then back to the variables of the CNF. -/
  exact h₃ m H _ _ (LRealizes.netFin_rename H hr ∅)

@[blueprint "uni:occ-depth-of-lrealizes"
  (statement := /-- A list that realizes a statement at operation depth $c$ has operation depth
    at most $c$. -/)]
theorem occ_depth_le_of_lrealizes {V : Type*} [DecidableEq V] {π : List (FStep V)}
    {Hs : Set (Judgement V)} {c s : ℕ} {J : Judgement V} (h : LRealizes π Hs c s J) :
    FCert.depth π ≤ c :=
  h.2.2.2.1

end Realized

end Certified

end TC0SubExp
