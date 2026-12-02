import TC0SubExp.Uniform.Cert.CommonFlatCert
import TC0SubExp.Uniform.Side.BasisCert

/-!
# Certificates of the flattened prefix identities: the levels, the lines, the statement

The three generators of `Uniform/Cert/CommonFlat.lean` that `CommonFlatCert.lean` does not
certify: `flat_levels`, `flat_line`, `stated_of_flat`. Their lists enumerate all the terms of
the representation (the lists of the levels), or the columns of a prefix basis, and the
transport of `CommonFlatCert.lean` (the terms at the positions of the enumeration, `termAt`)
needs a default term, which does not exist when there are no terms.

**No default term.** The transport here goes through the positions of the list itself:
a generator on a list `l` of typed indices is, by the reindexing lemmas read in both
directions, the generator on `List.range l.length` with the families extended by a
first-order default value (`posF`, `posF2`). The default is never read: the equations are
unconditional, for every list, the empty one included (no terms, a prefix basis of rank `0`).

* Part 1: renaming along the identity; the extensions `posF`, `posF2`; the positional forms of
  the generators of the abstract step and of the composition of linear combinations.
* Part 2: the first-order forms of the leaves (`flat_rec`, `flat_hyp`, `flat_base`, `flat_tt`)
  at a term given by its position, and the step at a position (`P.stepAt`).
* Part 3: the certificates of `flat_levels`, `flat_line`, `stated_of_flat`.
-/

namespace TC0SubExp

namespace CFB

open Cert CertFO Certified

/-! ### Renaming along the identity -/

section RenameId

variable {V : Type*}

@[blueprint "uni:cfb-fexpr-map-id"
  (statement := /-- Renaming a first-order expression along the identity is the identity. -/)]
theorem fexpr_map_id (e : FExpr V) : e.map id = e := by
  induction e with
  | const c => rfl
  | tab xs vals => simp [FExpr.map]
  | neg a ih => simp only [FExpr.map, ih]
  | add a b iha ihb => simp only [FExpr.map, iha, ihb]
  | mul a b iha ihb => simp only [FExpr.map, iha, ihb]
  | sum es ih =>
    simp only [FExpr.map, FExpr.mapList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))
  | prod es ih =>
    simp only [FExpr.map, FExpr.mapList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))

@[blueprint "uni:cfb-fexpr-map-id-fun"
  (statement := /-- Renaming first-order expressions along the identity is the identity map. -/)]
theorem fexpr_map_id_fun : (FExpr.map id : FExpr V → FExpr V) = id := funext fexpr_map_id

@[blueprint "uni:cfb-fatom-map-id-fun"
  (statement := /-- Renaming first-order atoms along the identity is the identity map. -/)]
theorem fatom_map_id_fun : (FAtom.map id : FAtom V → FAtom V) = id := by
  funext P
  cases P <;> simp [FAtom.map, fexpr_map_id]

@[blueprint "uni:cfb-fstep-map-id"
  (statement := /-- Renaming a flat step along the identity is the identity. -/)]
theorem fstep_map_id_fun : (FStep.map id : FStep V → FStep V) = id := by
  funext s
  have hJ : ∀ J : FJudgement V, J.map id = J := fun J => by
    simp [FJudgement.map, fatom_map_id_fun]
  cases s with
  | hyp J => simp [FStep.map, hJ]
  | ax a => cases a <;> simp [FStep.map, FAxiom.map, fexpr_map_id_fun, fatom_map_id_fun]
  | struct J₀ J => simp [FStep.map, hJ]
  | cut P J => simp [FStep.map, hJ, fatom_map_id_fun]

@[blueprint "uni:cfb-expr-rename-id"
  (statement := /-- Renaming an expression along the identity is the identity. -/)]
theorem expr_rename_id (e : Expr V) : e.rename id = e := by
  induction e with
  | const c => rfl
  | tab xs f => simp [Expr.rename]
  | neg a ih => simp only [Expr.rename, ih]
  | add a b iha ihb => rw [Expr.rename, iha, ihb]
  | mul a b iha ihb => rw [Expr.rename, iha, ihb]
  | sum es ih =>
    simp only [Expr.rename, Expr.renameList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))
  | prod es ih =>
    simp only [Expr.rename, Expr.renameList_eq_map]
    exact congrArg _ ((List.map_congr_left fun e he => ih e he).trans (List.map_id _))

@[blueprint "uni:cfb-atom-rename-id-fun"
  (statement := /-- Renaming atoms along the identity is the identity map. -/)]
theorem atom_rename_id_fun : (Atom.rename id : Atom V → Atom V) = id := by
  funext P
  cases P <;> simp [Atom.rename, expr_rename_id]

end RenameId

/-! ### Families at the positions of a list -/

section Pos

/-- The family `g` read at the positions of the list `l`, extended by `d` beyond its end. -/
@[blueprint "uni:cfb-pos-f"
  (statement := /-- The family $g$ at the positions of a list $l$: the value $g(l_k)$ at a position
    $k<|l|$, a given value $d$ beyond the end of the list. -/)]
def posF {ι β : Type*} (l : List ι) (g : ι → β) (d : β) (k : ℕ) : β :=
  if h : k < l.length then g l[k] else d

/-- A family of two indices at the positions of a list, extended by `d`. -/
@[blueprint "uni:cfb-pos-f2"
  (statement := /-- A family $g$ of two indices at the positions of a list $l$: the value
    $g(l_k,l_{k'})$ at positions $k,k'<|l|$, a given value $d$ otherwise. -/)]
def posF2 {ι β : Type*} (l : List ι) (g : ι → ι → β) (d : β) (k k' : ℕ) : β :=
  if h : k < l.length then (if h' : k' < l.length then g l[k] l[k'] else d) else d

/-- A family of two indices of two lists at their positions, extended by `d`. -/
@[blueprint "uni:cfb-pos-f2'"
  (statement := /-- A family $g$ of two indices at the positions of two lists $l,l'$: the value
    $g(l_k,l'_{k'})$ at positions $k<|l|$, $k'<|l'|$, a given value $d$ otherwise. -/)]
def posF2' {ι κ β : Type*} (l : List ι) (l' : List κ) (g : ι → κ → β) (d : β) (k k' : ℕ) : β :=
  if h : k < l.length then (if h' : k' < l'.length then g l[k] l'[k'] else d) else d

@[blueprint "uni:cfb-pos-f-val"
  (statement := /-- At a position $k<|l|$, the family at the positions is $g(l_k)$. -/)]
theorem posF_val {ι β : Type*} (l : List ι) (g : ι → β) (d : β) (k : Fin l.length) :
    posF l g d k = g l[k] := by
  simp [posF]

@[blueprint "uni:cfb-pos-f2-val"
  (statement := /-- At positions $k,k'<|l|$, the family of two indices at the positions is
    $g(l_k,l_{k'})$. -/)]
theorem posF2_val {ι β : Type*} (l : List ι) (g : ι → ι → β) (d : β) (k k' : Fin l.length) :
    posF2 l g d k k' = g l[k] l[k'] := by
  simp [posF2]

@[blueprint "uni:cfb-pos-f2p-val"
  (statement := /-- At positions $k<|l|$, $k'<|l'|$, the family at the positions of two lists is
    $g(l_k,l'_{k'})$. -/)]
theorem posF2'_val {ι κ β : Type*} (l : List ι) (l' : List κ) (g : ι → κ → β) (d : β)
    (k : Fin l.length) (k' : Fin l'.length) : posF2' l l' g d k k' = g l[k] l'[k'] := by
  simp [posF2']

@[blueprint "uni:cfb-map-fin-range-get-id"
  (statement := /-- A list is the list of its entries at the positions $0,\dots,|l|-1$. -/)]
theorem map_finRange_getElem_id {ι : Type*} (l : List ι) :
    (List.finRange l.length).map (fun k => l[k]) = l := by
  simp

end Pos

/-! ### Positional forms of the generators -/

section Positional

variable {V W : Type} [DecidableEq V] [DecidableEq W]

@[blueprint "uni:cfb-basis-step-pos"
  (statement := /-- The erased generator of the abstract step on a list $l$ of indices, at the entry
    $l_n$, is the generator on the positions $0,\dots,|l|-1$ at the position $n$, with the families
    read at the positions (\texttt{posF}). -/)]
theorem basisStep_pos {f : V → W} (hf : Function.Injective f) {ι : Type} (l : List ι)
    (Δ Δ' : ℤ) (P P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (πA πI : ι → List (FStep V))
    (πT : ι → ι → List (FStep V)) {n : ℕ} (hn : n < l.length) :
    (Lin.L.basisStep.gen l Δ Δ' P P' Vx Vx' T πA πI πT l[n]).map (FStep.map f) =
      Lin.L.basisStep.gen (List.range l.length) Δ Δ' (posF2 l P 0) (posF2 l P' 0)
        (posF l (fun i => (Vx i).rename f) (.const 0))
        (posF l (fun i => (Vx' i).rename f) (.const 0))
        (posF l (fun i => (T i).rename f) (.const 0))
        (posF l (fun i => (πA i).map (FStep.map f)) [])
        (posF l (fun i => (πI i).map (FStep.map f)) [])
        (posF2 l (fun i i' => (πT i i').map (FStep.map f)) []) n := by
  have h1 := Lin.L.basisStep.gen_transport hf (fun k : Fin l.length => l[k])
    (List.finRange l.length) Δ Δ' P P' Vx Vx' T πA πI πT ⟨n, hn⟩
  rw [map_finRange_getElem_id] at h1
  have h2 := Lin.L.basisStep.gen_transport (f := (id : W → W)) Function.injective_id Fin.val
    (List.finRange l.length) Δ Δ' (posF2 l P 0) (posF2 l P' 0)
    (posF l (fun i => (Vx i).rename f) (.const 0))
    (posF l (fun i => (Vx' i).rename f) (.const 0))
    (posF l (fun i => (T i).rename f) (.const 0))
    (posF l (fun i => (πA i).map (FStep.map f)) [])
    (posF l (fun i => (πI i).map (FStep.map f)) [])
    (posF2 l (fun i i' => (πT i i').map (FStep.map f)) []) ⟨n, hn⟩
  simp only [map_val_finRange, fstep_map_id_fun, List.map_id_fun, id_eq, expr_rename_id,
    posF_val, posF2_val] at h2
  exact h1.trans h2.symm

@[blueprint "uni:cfb-lincomb-comp-gen-transport"
  (statement := /-- Transport of the generator of the composition of constant linear combinations:
    renaming of the variables along an injection and reindexing of the two index lists along maps.
    -/)]
theorem lincombComp_gen_transport {f : V → W} (hf : Function.Injective f) {α β κ μ : Type}
    (e₁ : κ → α) (e₂ : μ → β) (Γ : List (Atom V)) (ks : List κ) (ms : List μ) (u : α → ℤ)
    (M : α → β → ℤ) (x : β → Expr V) (q : β → ℤ) :
    (Lin.L.lincombComp.gen Γ (ks.map e₁) (ms.map e₂) u M x q).map (FStep.map f) =
      Lin.L.lincombComp.gen (Γ.map (Atom.rename f)) ks ms (fun k => u (e₁ k))
        (fun k m => M (e₁ k) (e₂ m)) (fun m => (x (e₂ m)).rename f) (fun m => q (e₂ m)) := by
  erase_simp [Lin.L.lincombComp.gen, Lin.L.lincombComp.pack, lcert_unfold,
    Lin.L.sumMulSumAssoc.gen_transport hf, ofExpr_rename, ofAtom_rename, Expr.rename,
    Expr.renameList_eq_map]

@[blueprint "uni:cfb-lincomb-comp-pos"
  (statement := /-- The erased generator of the composition of constant linear combinations over two
    lists of indices is the generator over their positions, with the families read at the positions.
    -/)]
theorem lincombComp_pos {f : V → W} (hf : Function.Injective f) {α β : Type}
    (Γ : List (Atom V)) (l₁ : List α) (l₂ : List β) (u : α → ℤ) (M : α → β → ℤ)
    (x : β → Expr V) (q : β → ℤ) :
    (Lin.L.lincombComp.gen Γ l₁ l₂ u M x q).map (FStep.map f) =
      Lin.L.lincombComp.gen (Γ.map (Atom.rename f)) (List.range l₁.length)
        (List.range l₂.length) (posF l₁ u 0) (posF2' l₁ l₂ M 0)
        (posF l₂ (fun b => (x b).rename f) (.const 0)) (posF l₂ q 0) := by
  have h1 := lincombComp_gen_transport hf (fun k : Fin l₁.length => l₁[k])
    (fun k : Fin l₂.length => l₂[k]) Γ (List.finRange l₁.length) (List.finRange l₂.length)
    u M x q
  rw [map_finRange_getElem_id, map_finRange_getElem_id] at h1
  have h2 := lincombComp_gen_transport (f := (id : W → W)) Function.injective_id Fin.val
    Fin.val (Γ.map (Atom.rename f)) (List.finRange l₁.length) (List.finRange l₂.length)
    (posF l₁ u 0) (posF2' l₁ l₂ M 0) (posF l₂ (fun b => (x b).rename f) (.const 0))
    (posF l₂ q 0)
  simp only [map_val_finRange, fstep_map_id_fun, atom_rename_id_fun, List.map_id_fun, id_eq,
    expr_rename_id, posF_val, posF2'_val] at h2
  exact h1.trans h2.symm

end Positional

/-! ### Maps over a list as maps over its positions -/

section ListPos

@[blueprint "uni:cfb-flat-map-pos"
  (statement := /-- A concatenation over a list $l$ is the concatenation over its positions
    $0,\dots,|l|-1$ of a family $G$ that agrees with the given family at every position. -/)]
theorem flatMap_pos {ι γ : Type*} (l : List ι) (g : ι → List γ) (G : ℕ → List γ)
    (h : ∀ n (hn : n < l.length), g l[n] = G n) :
    l.flatMap g = (List.range l.length).flatMap G := by
  conv_lhs => rw [← map_finRange_getElem_id l]
  rw [← map_val_finRange, List.flatMap_map, List.flatMap_map]
  congr 1
  funext k
  exact h k k.2

@[blueprint "uni:cfb-flat-map-eq-pos-f"
  (statement := /-- A concatenation over a list is the concatenation over its positions of the
    family at the positions. -/)]
theorem flatMap_eq_posF {ι γ : Type*} (l : List ι) (g : ι → List γ) :
    l.flatMap g = (List.range l.length).flatMap (posF l g []) :=
  flatMap_pos l g _ fun n hn => by simp [posF, hn]

@[blueprint "uni:cfb-pos-f-eq-ite"
  (statement := /-- A family at the positions of a list, as a case distinction on the position, for
    a family $G$ of the positions that agrees with it on the list. -/)]
theorem posF_eq_ite {ι β : Type*} {l : List ι} {g : ι → β} {d : β} {G : ℕ → β}
    (hG : ∀ k (hk : k < l.length), g l[k] = G k) (k : ℕ) :
    posF l g d k = if k < l.length then G k else d := by
  unfold posF
  split_ifs with hk
  · exact hG k hk
  · rfl

@[blueprint "uni:cfb-pos-f2-eq-ite"
  (statement := /-- A family of two indices at the positions of a list, as a case distinction on the
    positions. -/)]
theorem posF2_eq_ite {ι β : Type*} {l : List ι} {g : ι → ι → β} {d : β} {G : ℕ → ℕ → β}
    (hG : ∀ k k' (hk : k < l.length) (hk' : k' < l.length), g l[k] l[k'] = G k k')
    (k k' : ℕ) :
    posF2 l g d k k' = if k < l.length then (if k' < l.length then G k k' else d) else d := by
  unfold posF2
  split_ifs with hk hk'
  · exact hG k k' hk hk'
  · rfl
  · rfl

@[blueprint "uni:cfb-pos-f2p-eq-ite"
  (statement := /-- A family of two indices at the positions of two lists, as a case distinction on
    the positions. -/)]
theorem posF2'_eq_ite {ι κ β : Type*} {l : List ι} {l' : List κ} {g : ι → κ → β} {d : β}
    {G : ℕ → ℕ → β}
    (hG : ∀ k k' (hk : k < l.length) (hk' : k' < l'.length), g l[k] l'[k'] = G k k')
    (k k' : ℕ) :
    posF2' l l' g d k k' =
      if k < l.length then (if k' < l'.length then G k k' else d) else d := by
  unfold posF2'
  split_ifs with hk hk'
  · exact hG k k' hk hk'
  · rfl
  · rfl

@[blueprint "uni:cfb-map-pos-f"
  (statement := /-- A function applied to a family at the positions is the family of the images at
    the positions. -/)]
theorem map_posF {ι β γ : Type*} (f : β → γ) (l : List ι) (g : ι → β) (d : β) (k : ℕ) :
    f (posF l g d k) = posF l (fun i => f (g i)) (f d) k := by
  unfold posF
  split_ifs <;> rfl

end ListPos

/-! ### The leaves in first-order form -/

open BlockProduct

/-- The erased list of `flat_rec` for a term with the view `a`. -/
@[blueprint "uni:cfb-rec-f"
  (statement := /-- The first-order list of \texttt{flat\_rec} for a term with the view $a$: the
    axiom of a product with one more factor on the table terms of the blocks $<j$ and of the block
    $j$. -/)]
def recF (ℓ : LView) (j : ℕ) (a : ℤ × List (List ℤ)) : List (FStep ℕ) :=
  [.ax (.prodSnoc (((List.range ℓ.1).filter fun k => decide (k < j)).map
    fun k => .tab (ℓ.blockVarsN k) (a.2.getD k [])) (.tab (ℓ.blockVarsN j) (a.2.getD j [])))]

/-- The erased list of `flat_hyp`. -/
@[blueprint "uni:cfb-hyp-f"
  (statement := /-- The first-order list of \texttt{flat\_hyp}: one hypothesis step on the
    first-order flattened identity. -/)]
def hypF (ℓ : LView) (j : ℕ) (den : ℤ) (row : List ℤ) (vs : List (ℤ × List (List ℤ)))
    (a : ℤ × List (List ℤ)) : List (FStep ℕ) :=
  [.hyp (flatJF ℓ j den row vs a)]

/-- The erased list of `flat_base`. -/
@[blueprint "uni:cfb-base-f"
  (statement := /-- The first-order list of \texttt{flat\_base}: a truth-table axiom without
    variables for the first-order flattened identity of level $0$, and a weakening. -/)]
def baseF (ℓ : LView) (den : ℤ) (row : List ℤ) (vs : List (ℤ × List (List ℤ)))
    (a : ℤ × List (List ℤ)) : List (FStep ℕ) :=
  [.ax (.tt [] [] [.eq (.mul (.const den) (vecOf ℓ 0 a)) (coordOf ℓ 0 row vs)]),
    .struct (flatJF ℓ 0 den row vs a) (flatJF ℓ 0 den row vs a)]

/-- The erased list of `flat_tt`, for the terms at the positions `n`, `n'`. -/
@[blueprint "uni:cfb-tt-f"
  (statement := /-- The first-order list of \texttt{flat\_tt} for the terms at the positions $n,n'$:
    one truth-table axiom on the variables of the block $j$, from the views of the terms and of the
    prefix bases of lengths $j$ and $j+1$. -/)]
def ttF (ℓ : LView) (j : ℕ) (pj pj1 : PBView) (vs : List (ℤ × List (List ℤ))) (n n' : ℕ) :
    List (FStep ℕ) :=
  [.ax (.tt (ℓ.blockVarsN j) [] [.eq
    (((FExpr.const pj1.2.1).mul (.tab (ℓ.blockVarsN j) ((vs.getD n (0, [])).2.getD j []))).mul
      (.const ((pj.2.2.2.getD n []).getD n' 0)))
    (.sum (List.zipWith (fun c q => ((FExpr.const c).mul
        (.tab (ℓ.blockVarsN j) (q.1.2.getD j []))).mul (.const q.2))
      (pj1.2.2.2.getD n []) (vs.zip (pj.2.2.2.map fun r => r.getD n' 0))))])]

section LeafEqs

variable {ℓ : LView} {h : ℓ.OK} {ι : Type} [Fintype ι] [FinEnum ι] [DecidableEq ι]
  {F : BlockProduct (ℓ.blk h) ι}

omit [Fintype ι] [FinEnum ι] [DecidableEq ι] in
@[blueprint "uni:cfb-flat-rec-erase"
  (statement := /-- The erased list of \texttt{flat\_rec} at a term with the view $a$ is its
    first-order list. -/)]
theorem flatRec_erase {j : ℕ} (hj : j < ℓ.1) {i : ι} {a : ℤ × List (List ℤ)}
    (hF : TermIs ℓ h F i a) :
    (P.flatRec.gen F hj i).map (FStep.map Fin.val) = recF ℓ j a := by
  erase_simp [P.flatRec.gen, P.flatRec.pack, img_tabExpr_termIs hF]
  simp only [map_filter_finRange_lt_eq, dite_eq_ite, recF]
  congr 3
  refine List.map_congr_left fun k hk => ?_
  simp [List.mem_range.1 (List.mem_filter.1 hk).1]

variable {B : (j : ℕ) → F.PrefixBasis j} {v : ι → ℤ × List (List ℤ)}
  {vs : List (ℤ × List (List ℤ))}

@[blueprint "uni:cfb-flat-hyp-erase"
  (statement := /-- The erased list of \texttt{flat\_hyp} at the term at the position $n$ is its
    first-order list. -/)]
theorem flatHyp_erase (hv : ∀ i, TermIs ℓ h F i (v i)) (hvs : (enum ι).map v = vs) {j : ℕ}
    {p : PBView} (hp : PBIs ℓ h F (B j) p) {i : ι} {n : ℕ} (hi : (enum ι)[n]? = some i) :
    (P.flatHyp.gen F B j i).map (FStep.map Fin.val) =
      hypF ℓ j p.2.1 (p.2.2.2.getD n []) vs (vs.getD n (0, [])) := by
  erase_simp [P.flatHyp.gen, P.flatHyp.pack, Lin.L.hypEq.gen, Lin.L.hypEq.pack,
    fun i j => img_vecExpr_termIs (hv i) j]
  simp only [map_mul_vecOf, hp.proj_row hi, hvs, hp.2.1, view_eq_getD (0, []) hvs hi]
  rfl

@[blueprint "uni:cfb-flat-base-erase"
  (statement := /-- The erased list of \texttt{flat\_base} at the term at the position $n$ is its
    first-order list. -/)]
theorem flatBase_erase (hv : ∀ i, TermIs ℓ h F i (v i)) (hvs : (enum ι).map v = vs)
    {p : PBView} (hp : PBIs ℓ h F (B 0) p) {i : ι} {n : ℕ} (hi : (enum ι)[n]? = some i) :
    (P.flatBase.gen F B i).map (FStep.map Fin.val) =
      baseF ℓ p.2.1 (p.2.2.2.getD n []) vs (vs.getD n (0, [])) := by
  erase_simp [P.flatBase.gen, P.flatBase.pack, flatJ, Lists.L.weaken.gen, Lists.L.weaken.pack,
    L.closedEq.gen, L.closedEq.pack, fun i j => img_vecExpr_termIs (hv i) j]
  simp only [map_mul_vecOf, hp.proj_row hi, hvs, hp.2.1, view_eq_getD (0, []) hvs hi]
  rfl

@[blueprint "uni:cfb-flat-tt-erase"
  (statement := /-- The erased list of \texttt{flat\_tt} at the terms at the positions $n,n'$ is its
    first-order list. -/)]
theorem flatTt_erase (hv : ∀ i, TermIs ℓ h F i (v i)) (hvs : (enum ι).map v = vs) {j : ℕ}
    (hj : j < ℓ.1) {p p' : PBView} (hp : PBIs ℓ h F (B j) p) (hp' : PBIs ℓ h F (B (j + 1)) p')
    {i i' : ι} {n n' : ℕ} (hi : (enum ι)[n]? = some i) (hi' : (enum ι)[n']? = some i') :
    (P.flatTt.gen F B j hj i i').map (FStep.map Fin.val) = ttF ℓ j p p' vs n n' := by
  erase_simp [P.flatTt.gen, P.flatTt.pack, L.ttEq.gen, L.ttEq.pack,
    fun i k => img_tabExpr_termIs (hv i) k, LView.map_blockVars]
  simp only [map_mul_tab, hp'.proj_row hi, hp.proj_col hi', hp.proj_entry hi hi', hvs, hp'.2.1,
    view_eq_getD (0, []) hvs hi]
  rfl

@[blueprint "uni:cfb-pbis-mat"
  (statement := /-- The entry $(B_j)_{i,k}=v_j(p_{j,k})_i$ of the matrix of a prefix basis is the
    vector entry computed from the view of the term $i$ and the prefix $k$ of the view of the basis.
    -/)]
theorem pbIs_mat {j : ℕ} {p : PBView} (hp : PBIs ℓ h F (B j) p) {i : ι}
    {a : ℤ × List (List ℤ)} (hF : TermIs ℓ h F i a) {k : ℕ} (hk : k < (B j).rank) :
    (B j).mat i ⟨k, hk⟩ = Uniform.Side.vecN ℓ j (p.1.getD k []) a := by
  rw [← hp.pre_row ⟨k, hk⟩, ← Uniform.Side.toL, Uniform.Side.vecN_eq hF]
  rfl

@[blueprint "uni:cfb-pbis-inv-entry"
  (statement := /-- The entry $(M_j)_{k,i}$ for the term $i$ at the position $b$ is read from the
    view of the basis. -/)]
theorem pbIs_inv_entry {j : ℕ} {p : PBView} (hp : PBIs ℓ h F (B j) p) {k b : ℕ}
    (hk : k < (B j).rank) (hb : b < (enum ι).length) :
    (B j).inv ⟨k, hk⟩ (enum ι)[b] = (p.2.2.1.getD k []).getD b 0 := by
  rw [← hp.inv_row ⟨k, hk⟩, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hb]
  rfl

end LeafEqs

/-! ### The step at a position -/

section Step

variable {m L : ℕ} {blk : Fin m → Fin L} {ι : Type} [Fintype ι] [FinEnum ι] [DecidableEq ι]

/-- The renamed table of the block `k` of a term (a constant for `k ≥ L`, never read). -/
@[blueprint "uni:cfb-tab-k"
  (statement := /-- The renamed table term of the block $k$ of a term, and a constant for $k\ge L$.
    -/)]
noncomputable def tabK (F : BlockProduct blk ι) (k : ℕ) (i : ι) : Expr ℕ :=
  if hk : k < L then (F.tabExpr i ⟨k, hk⟩).rename Fin.val else .const 0

/-- The erased list of `flat_rec` at the block `k` (empty for `k ≥ L`, never read). -/
@[blueprint "uni:cfb-rec-k"
  (statement := /-- The erased list of \texttt{flat\_rec} at the block $k$, and the empty list for
    $k\ge L$. -/)]
noncomputable def recK (F : BlockProduct blk ι) (k : ℕ) (i : ι) : List (FStep ℕ) :=
  if hk : k < L then (P.flatRec.gen F hk i).map (FStep.map Fin.val) else []

/-- The erased list of `flat_tt` at the block `k` (empty for `k ≥ L`, never read). -/
@[blueprint "uni:cfb-tt-k"
  (statement := /-- The erased list of \texttt{flat\_tt} at the block $k$, and the empty list for
    $k\ge L$. -/)]
noncomputable def ttK (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (k : ℕ)
    (i i' : ι) : List (FStep ℕ) :=
  if hk : k < L then (P.flatTt.gen F B k hk i i').map (FStep.map Fin.val) else []

/-- The erased list of the step of level `k` at the term at the position `n`: the generator of
the abstract step on the positions of the terms. -/
@[blueprint "uni:cfb-step-at"
  (statement := /-- The erased step of level $k$ at the position $n$: the generator of the abstract
    step on the positions $0,\dots,|I|-1$ of the terms, at the position $n$, with the data of the
    terms read at their positions. -/)]
noncomputable def P.stepAt (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j)
    (k n : ℕ) : List (FStep ℕ) :=
  Lin.L.basisStep.gen (List.range (enum ι).length) (B k).den (B (k + 1)).den
    (posF2 (enum ι) (B k).proj 0) (posF2 (enum ι) (B (k + 1)).proj 0)
    (posF (enum ι) (fun i => (F.vecExpr k i).rename Fin.val) (.const 0))
    (posF (enum ι) (fun i => (F.vecExpr (k + 1) i).rename Fin.val) (.const 0))
    (posF (enum ι) (tabK F k) (.const 0)) (posF (enum ι) (recK F k) [])
    (posF (enum ι) (fun i => (P.flatHyp.gen F B k i).map (FStep.map Fin.val)) [])
    (posF2 (enum ι) (ttK F B k) []) n

@[blueprint "uni:cfb-step-at-eq"
  (statement := /-- For $k<L$ and a position $n<|I|$, the erased generator of \texttt{flat\_step} at
    the term at the position $n$ is the step at the position $n$. -/)]
theorem P.stepAt_eq (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) {k : ℕ}
    (hk : k < L) {n : ℕ} (hn : n < (enum ι).length) :
    (P.flatStep.gen F B k hk (enum ι)[n]).map (FStep.map Fin.val) = P.stepAt F B k n := by
  rw [P.flatStep.gen_eq, basisStep_pos Fin.val_injective _ _ _ _ _ _ _ _ _ _ _ hn]
  have e1 : tabK F k = fun i => (F.tabExpr i ⟨k, hk⟩).rename Fin.val :=
    funext fun i => by simp [tabK, hk]
  have e2 : recK F k = fun i => (P.flatRec.gen F hk i).map (FStep.map Fin.val) :=
    funext fun i => by simp [recK, hk]
  have e3 : ttK F B k = fun i i' => (P.flatTt.gen F B k hk i i').map (FStep.map Fin.val) :=
    funext fun i => funext fun i' => by simp [ttK, hk]
  rw [P.stepAt, e1, e2, e3]

/-- The erased lists of a level: level `0` from `flat_base`, level `k + 1` from the steps. -/
@[blueprint "uni:cfb-level-at"
  (statement := /-- The erased lists of the level $k$ of the flattened identities, concatenated over
    the positions of the terms: \texttt{flat\_base} at level $0$, the step of level $k$ at level
    $k+1\le L$, nothing beyond. -/)]
noncomputable def P.levelAt (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) :
    ℕ → List (FStep ℕ)
  | 0 => (List.range (enum ι).length).flatMap
      (posF (enum ι) (fun i => (P.flatBase.gen F B i).map (FStep.map Fin.val)) [])
  | k + 1 => if k < L then (List.range (enum ι).length).flatMap (P.stepAt F B k) else []

@[blueprint "uni:cfb-flat-levels-erase"
  (statement := /-- The erased generator of \texttt{flat\_levels} is the concatenation of the erased
    levels $0,\dots,j$, followed by the erased main list. -/)]
theorem P.flatLevels_erase (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) (j : ℕ)
    (G : Judgement (Fin m)) (π : List (FStep (Fin m))) :
    (P.flatLevels.gen F B j G π).map (FStep.map Fin.val) =
      (List.range (j + 1)).flatMap (P.levelAt F B) ++ π.map (FStep.map Fin.val) := by
  rw [show P.flatLevels.gen F B j G π = Lin.L.chainLevels.gen G (P.flatZs F B) j π from rfl,
    Lin.L.chainLevels.gen_eq, List.map_append, List.map_flatMap]
  congr 1
  congr 1
  funext k
  cases k with
  | zero =>
    simp only [P.flatZs, P.levelAt, List.map_map, List.flatMap_map, Function.comp_def, id]
    rw [List.map_flatMap, flatMap_eq_posF]
  | succ k =>
    simp only [P.flatZs, P.levelAt, List.map_map, List.flatMap_map, Function.comp_def, id]
    by_cases hk : k < L
    · simp only [hk, dite_true, ite_true]
      rw [List.map_flatMap]
      exact flatMap_pos _ _ _ fun n hn => P.stepAt_eq F B hk hn
    · simp [hk]

end Step

/-! ### Certificates of the first-order leaves and of the step -/

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:cfb-rec-f-poly-time"
  (statement := /-- The first-order list of \texttt{flat\_rec} is polynomial-time. -/)]
theorem recF_polyTime {ℓ : α → LView} {j : α → ℕ} {a : α → ℤ × List (List ℤ)}
    (hℓ : PolyTime ℓ) (hj : PolyTime j) (ha : PolyTime a) :
    PolyTime fun x => recF (ℓ x) (j x) (a x) := by
  unfold recF
  have hf : PolyTime fun x => (List.range (ℓ x).1).filter fun k => decide (k < j x) :=
    PolyTime.filter (p := fun x k => decide (k < j x)) (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop, blueprint "uni:cfb-hyp-f-poly-time"
  (statement := /-- The first-order list of \texttt{flat\_hyp} is polynomial-time. -/)]
theorem hypF_polyTime {ℓ : α → LView} {j : α → ℕ} {den : α → ℤ} {row : α → List ℤ}
    {vs : α → List (ℤ × List (List ℤ))} {a : α → ℤ × List (List ℤ)} (hℓ : PolyTime ℓ)
    (hj : PolyTime j) (hden : PolyTime den) (hrow : PolyTime row) (hvs : PolyTime vs)
    (ha : PolyTime a) :
    PolyTime fun x => hypF (ℓ x) (j x) (den x) (row x) (vs x) (a x) := by
  unfold hypF
  fun_prop

@[fun_prop, blueprint "uni:cfb-base-f-poly-time"
  (statement := /-- The first-order list of \texttt{flat\_base} is polynomial-time. -/)]
theorem baseF_polyTime {ℓ : α → LView} {den : α → ℤ} {row : α → List ℤ}
    {vs : α → List (ℤ × List (List ℤ))} {a : α → ℤ × List (List ℤ)} (hℓ : PolyTime ℓ)
    (hden : PolyTime den) (hrow : PolyTime row) (hvs : PolyTime vs) (ha : PolyTime a) :
    PolyTime fun x => baseF (ℓ x) (den x) (row x) (vs x) (a x) := by
  unfold baseF
  fun_prop

@[fun_prop, blueprint "uni:cfb-tt-f-poly-time"
  (statement := /-- The first-order list of \texttt{flat\_tt} is polynomial-time. -/)]
theorem ttF_polyTime {ℓ : α → LView} {j : α → ℕ} {pj pj1 : α → PBView}
    {vs : α → List (ℤ × List (List ℤ))} {n n' : α → ℕ} (hℓ : PolyTime ℓ) (hj : PolyTime j)
    (hpj : PolyTime pj) (hpj1 : PolyTime pj1) (hvs : PolyTime vs) (hn : PolyTime n)
    (hn' : PolyTime n') :
    PolyTime fun x => ttF (ℓ x) (j x) (pj x) (pj1 x) (vs x) (n x) (n' x) := by
  unfold ttF
  have hℓ₃ := polyTime_fst (β := ℤ × (ℤ × List (List ℤ)) × ℤ) hℓ
  have hj₃ := polyTime_fst (β := ℤ × (ℤ × List (List ℤ)) × ℤ) hj
  have hf : PolyTime fun q : α × ℤ × ((ℤ × List (List ℤ)) × ℤ) =>
      ((FExpr.const q.2.1).mul (FExpr.tab ((ℓ q.1).blockVarsN (j q.1))
        (q.2.2.1.2.getD (j q.1) []))).mul (FExpr.const q.2.2.2) := by fun_prop
  have hz₀ : PolyTime fun x => (vs x).zip ((pj x).2.2.2.map fun r => r.getD (n' x) 0) :=
    PolyTime.zipWithFO (f := fun _ a b => (a, b)) (by fun_prop) (by fun_prop) (by fun_prop)
  have hz : PolyTime fun x => List.zipWith (fun c q =>
      ((FExpr.const c).mul (FExpr.tab ((ℓ x).blockVarsN (j x)) (q.1.2.getD (j x) []))).mul
        (FExpr.const q.2)) ((pj1 x).2.2.2.getD (n x) [])
      ((vs x).zip ((pj x).2.2.2.map fun r => r.getD (n' x) 0)) :=
    PolyTime.zipWithFO hf (by fun_prop) hz₀
  fun_prop

@[blueprint "uni:cfb-step-at-poly-time"
  (statement := /-- \textbf{The erased step at a position is polynomial-time} in the layout view,
    the views of the terms, the views of the prefix bases, the level and the position: it is the
    generator of the abstract step on the positions of the terms, with first-order families (no
    default term: the families are extended by first-order values beyond the last position). -/)]
theorem P.stepAt_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {k n : α → ℕ} (hℓp : PolyTime ℓ) (hvsp : PolyTime vs)
    (hpp : PolyTime fun q : α × ℕ => p q.1 q.2) (hkp : PolyTime k) (hnp : PolyTime n) :
    PolyTime fun x => P.stepAt (F x) (B x) (k x) (n x) := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  have hpos : ∀ x a (ha : a < (enum (ι x)).length), (enum (ι x))[a]? = some (enum (ι x))[a] :=
    fun x a ha => List.getElem?_eq_getElem ha
  have hview : ∀ x a (ha : a < (enum (ι x)).length), v x (enum (ι x))[a] = (vs x).getD a (0, []) :=
    fun x a ha => view_eq_getD (0, []) (hvs x) (hpos x a ha)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hk₁ := polyTime_fst (β := ℕ) hkp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hℓ₂ := polyTime_fst (β := ℕ × ℕ) hℓp
  have hk₂ := polyTime_fst (β := ℕ × ℕ) hkp
  have hvs₂ := polyTime_fst (β := ℕ × ℕ) hvsp
  have hp₁ : PolyTime fun x => p x (k x) := PolyTime.comp (g := fun x => (x, k x)) hpp (by fun_prop)
  have hp₂ : PolyTime fun x => p x (k x + 1) :=
    PolyTime.comp (g := fun x => (x, k x + 1)) hpp (by fun_prop)
  have hp₁₁ := polyTime_fst (β := ℕ) hp₁
  have hp₁₂ := polyTime_fst (β := ℕ × ℕ) hp₁
  have hp₂₂ := polyTime_fst (β := ℕ × ℕ) hp₂
  have hl : PolyTime fun x => List.range (enum (ι x)).length :=
    (show PolyTime fun x => List.range (vs x).length by fun_prop).congr fun x => by rw [hlen]
  have hΔ : PolyTime fun x => (B x (k x)).den :=
    (show PolyTime fun x => (p x (k x)).2.1 by fun_prop).congr fun x => ((hp x _).2.1).symm
  have hΔ' : PolyTime fun x => (B x (k x + 1)).den :=
    (show PolyTime fun x => (p x (k x + 1)).2.1 by fun_prop).congr fun x =>
      ((hp x _).2.1).symm
  have hP : PolyTime fun q : α × ℕ × ℕ =>
      posF2 (enum (ι q.1)) (B q.1 (k q.1)).proj 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (vs q.1).length then
        (if q.2.2 < (vs q.1).length then
          ((p q.1 (k q.1)).2.2.2.getD q.2.1 []).getD q.2.2 0 else 0) else 0 by
      fun_prop).congr fun q => ?_
    rw [posF2_eq_ite (fun a b ha hb => (hp _ _).proj_entry (hpos _ a ha) (hpos _ b hb)), hlen]
  have hP' : PolyTime fun q : α × ℕ × ℕ =>
      posF2 (enum (ι q.1)) (B q.1 (k q.1 + 1)).proj 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (vs q.1).length then
        (if q.2.2 < (vs q.1).length then
          ((p q.1 (k q.1 + 1)).2.2.2.getD q.2.1 []).getD q.2.2 0 else 0) else 0 by
      fun_prop).congr fun q => ?_
    rw [posF2_eq_ite (fun a b ha hb => (hp _ _).proj_entry (hpos _ a ha) (hpos _ b hb)), hlen]
  have hV : ∀ (j : α → ℕ), PolyTime j → PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (fun i => ((F q.1).vecExpr (j q.1) i).rename Fin.val)
        (.const 0) q.2) := fun j hj => by
    have := polyTime_fst (β := ℕ) hj
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        vecOf (ℓ q.1) (j q.1) ((vs q.1).getD q.2 (0, [])) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite (G := fun a => vecOf (ℓ q.1) (j q.1) ((vs q.1).getD a (0, [])))
      (fun a ha => by rw [ofExpr_rename, img_vecExpr_termIs (hv _ _), hview _ a ha]), hlen]
    rfl
  have hT : PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (tabK (F q.1) (k q.1)) (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        (if k q.1 < (ℓ q.1).1 then FExpr.tab ((ℓ q.1).blockVarsN (k q.1))
          (((vs q.1).getD q.2 (0, [])).2.getD (k q.1) []) else FExpr.const 0)
        else FExpr.const 0 by fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite (G := fun a => if k q.1 < (ℓ q.1).1 then
        FExpr.tab ((ℓ q.1).blockVarsN (k q.1)) (((vs q.1).getD a (0, [])).2.getD (k q.1) [])
        else FExpr.const 0) (fun a ha => by
      unfold tabK
      by_cases hk : k q.1 < (ℓ q.1).1
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        rw [ofExpr_rename, img_tabExpr_termIs (hv _ _), hview _ a ha]
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        rfl), hlen]
    rfl
  have hπA : PolyTime fun q : α × ℕ => posF (enum (ι q.1)) (recK (F q.1) (k q.1)) [] q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        (if k q.1 < (ℓ q.1).1 then recF (ℓ q.1) (k q.1) ((vs q.1).getD q.2 (0, [])) else [])
        else [] by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (G := fun a => if k q.1 < (ℓ q.1).1 then
        recF (ℓ q.1) (k q.1) ((vs q.1).getD a (0, [])) else []) (fun a ha => by
      unfold recK
      by_cases hk : k q.1 < (ℓ q.1).1
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        rw [flatRec_erase hk (hv _ _), hview _ a ha]
      · simp only [hk, ↓reduceDIte, ↓reduceIte]), hlen]
  have hπI : PolyTime fun q : α × ℕ => posF (enum (ι q.1))
      (fun i => (P.flatHyp.gen (F q.1) (B q.1) (k q.1) i).map (FStep.map Fin.val)) [] q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        hypF (ℓ q.1) (k q.1) (p q.1 (k q.1)).2.1 ((p q.1 (k q.1)).2.2.2.getD q.2 []) (vs q.1)
          ((vs q.1).getD q.2 (0, [])) else [] by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (fun a ha => flatHyp_erase (hv _) (hvs _) (hp _ _) (hpos _ a ha)), hlen]
  have hπT : PolyTime fun q : α × ℕ × ℕ =>
      posF2 (enum (ι q.1)) (ttK (F q.1) (B q.1) (k q.1)) [] q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (vs q.1).length then
        (if q.2.2 < (vs q.1).length then
          (if k q.1 < (ℓ q.1).1 then ttF (ℓ q.1) (k q.1) (p q.1 (k q.1)) (p q.1 (k q.1 + 1))
            (vs q.1) q.2.1 q.2.2 else []) else []) else [] by fun_prop).congr fun q => ?_
    rw [posF2_eq_ite (G := fun a b => if k q.1 < (ℓ q.1).1 then ttF (ℓ q.1) (k q.1)
        (p q.1 (k q.1)) (p q.1 (k q.1 + 1)) (vs q.1) a b else []) (fun a b ha hb => by
      unfold ttK
      by_cases hk : k q.1 < (ℓ q.1).1
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        exact flatTt_erase (hv _) (hvs _) hk (hp _ _) (hp _ _) (hpos _ a ha) (hpos _ b hb)
      · simp only [hk, ↓reduceDIte, ↓reduceIte]), hlen]
  unfold P.stepAt
  exact Lin.L.basisStep.gen_polyTime hl hΔ hΔ' hP hP'
    (hV k hkp) (hV (fun x => k x + 1) (by fun_prop)) hT hπA hπI hπT hnp

@[blueprint "uni:cfb-level-at-poly-time"
  (statement := /-- The erased lists of the levels are polynomial-time in the layout view, the views
    of the terms and of the prefix bases, and the level. -/)]
theorem P.levelAt_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2) :
    PolyTime fun q : α × ℕ => P.levelAt (F q.1) (B q.1) q.2 := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hp₀ : PolyTime fun x => p x 0 := PolyTime.comp (g := fun x => (x, 0)) hpp (by fun_prop)
  have hp₀₁ := polyTime_fst (β := ℕ) hp₀
  have hb : PolyTime fun x : α × ℕ => (List.range (enum (ι x.1)).length).flatMap
      (posF (enum (ι x.1)) (fun i => (P.flatBase.gen (F x.1) (B x.1) i).map
        (FStep.map Fin.val)) []) := by
    refine (show PolyTime fun x : α × ℕ => (List.range (vs x.1).length).flatMap fun a =>
        if a < (vs x.1).length then baseF (ℓ x.1) (p x.1 0).2.1 ((p x.1 0).2.2.2.getD a [])
          (vs x.1) ((vs x.1).getD a (0, [])) else [] by fun_prop).congr fun x => ?_
    rw [hlen]
    congr 1
    funext a
    rw [posF_eq_ite (fun a ha => flatBase_erase (hv _) (hvs _) (hp _ _)
      (List.getElem?_eq_getElem ha)), hlen]
  have hst := P.stepAt_polyTime (α := ((α × ℕ) × ℕ) × ℕ) (ℓ := fun r => ℓ r.1.1.1)
    (fun r => hℓ r.1.1.1) (ι := fun r => ι r.1.1.1) (F := fun r => F r.1.1.1)
    (B := fun r => B r.1.1.1) (v := fun r => v r.1.1.1) (fun r => hv r.1.1.1)
    (vs := fun r => vs r.1.1.1) (fun r => hvs r.1.1.1) (p := fun r => p r.1.1.1)
    (fun r => hp r.1.1.1) (k := fun r => r.1.2) (n := fun r => r.2) (by fun_prop) (by fun_prop)
    (PolyTime.comp (g := fun r : (((α × ℕ) × ℕ) × ℕ) × ℕ => (r.1.1.1.1, r.2)) hpp
      (by fun_prop)) (by fun_prop) (by fun_prop)
  have hg : PolyTime fun r : (α × ℕ) × ℕ => if r.2 < (ℓ r.1.1).1 then
      (List.range (enum (ι r.1.1)).length).flatMap (P.stepAt (F r.1.1) (B r.1.1) r.2)
      else [] := by
    have hl : PolyTime fun r : (α × ℕ) × ℕ => List.range (enum (ι r.1.1)).length :=
      (show PolyTime fun r : (α × ℕ) × ℕ => List.range (vs r.1.1).length by fun_prop).congr
        fun r => by rw [hlen]
    have hfm : PolyTime fun r : (α × ℕ) × ℕ =>
        (List.range (enum (ι r.1.1)).length).flatMap (P.stepAt (F r.1.1) (B r.1.1) r.2) :=
      PolyTime.flatMap hst hl
    have hℓ₂ := polyTime_fst (β := ℕ) hℓ₁
    fun_prop
  exact PolyTime.natCases (F := fun (q : α × ℕ) k => P.levelAt (F q.1) (B q.1) k)
    (n := fun q => q.2) (fun _ => rfl) (fun _ _ => rfl) hb hg (by fun_prop)

@[blueprint "uni:cfb-flat-levels-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{flat\_levels} is polynomial-time} in the
    layout view, the views of the terms and of the prefix bases, the level and the erased main list:
    the erased levels $0,\dots,j$ (concatenated over the positions of the terms), then the main
    list. No term is needed: the statement holds for a representation without terms. -/)]
theorem P.flatLevels.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} {G : (x : α) → Judgement (Fin (ℓ x).2.length)}
    {π : (x : α) → List (FStep (Fin (ℓ x).2.length))} (hℓp : PolyTime ℓ) (hvsp : PolyTime vs)
    (hpp : PolyTime fun q : α × ℕ => p q.1 q.2) (hjp : PolyTime j)
    (hπ : PolyTime fun x => (π x).map (FStep.map Fin.val)) :
    PolyTime fun x => (P.flatLevels.gen (F x) (B x) (j x) (G x) (π x)).map (FStep.map Fin.val) := by
  simp only [P.flatLevels_erase]
  have := P.levelAt_polyTime hℓ hv hvs hp hℓp hvsp hpp
  fun_prop

@[blueprint "uni:cfb-flat-line-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{flat\_line} is polynomial-time} in the
    layout view, the views of the terms and of the prefix bases, the level and the position of the
    term: the erased levels, then one hypothesis step. -/)]
theorem P.flatLine.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} {i : (x : α) → ι x} {iN : α → ℕ} (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (hip : PolyTime iN) :
    PolyTime fun x => (P.flatLine.gen (F x) (B x) (j x) (i x)).map (FStep.map Fin.val) :=
  P.flatLevels.gen_polyTime (G := fun x => flatJ (F x) (B x) (j x) (i x)) hℓ hv hvs hp hℓp hvsp
    hpp hjp (P.flatHyp.gen_polyTime hℓ hv hvs hp hi hℓp hvsp hpp hjp hip)

end Certs

section CertsB

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

@[blueprint "uni:cfb-stated-of-flat-gen-poly-time"
  (statement := /-- \textbf{The erased generator of \texttt{stated\_of\_flat} is polynomial-time} in
    the layout view, the views of the terms and of the prefix bases, the level and the position of
    the term: the line from the hypotheses and the composition of two constant linear combinations
    over the positions of the prefixes and of the terms (the entries of $B_j$ are computed from the
    prefixes of the view). No default index: the statement holds for a prefix basis of rank $0$.
    -/)]
theorem P.statedOfFlat.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)] [∀ x, DecidableEq (ι x)]
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {B : (x : α) → (j : ℕ) → (F x).PrefixBasis j}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {p : α → ℕ → PBView} (hp : ∀ x j, PBIs (ℓ x) (hℓ x) (F x) (B x j) (p x j))
    {j : α → ℕ} {i : (x : α) → ι x} {iN : α → ℕ} (hi : ∀ x, (enum (ι x))[iN x]? = some (i x))
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hpp : PolyTime fun q : α × ℕ => p q.1 q.2)
    (hjp : PolyTime j) (hip : PolyTime iN) :
    PolyTime fun x => (P.statedOfFlat.gen (F x) (B x) (j x) (i x)).map (FStep.map Fin.val) := by
  have hlen : ∀ x, (enum (ι x)).length = (vs x).length := fun x => by
    rw [← hvs x, List.length_map]
  have hpos : ∀ x a (ha : a < (enum (ι x)).length), (enum (ι x))[a]? = some (enum (ι x))[a] :=
    fun x a ha => List.getElem?_eq_getElem ha
  have hview : ∀ x a (ha : a < (enum (ι x)).length), v x (enum (ι x))[a] = (vs x).getD a (0, []) :=
    fun x a ha => view_eq_getD (0, []) (hvs x) (hpos x a ha)
  have hπ := P.flatHyp.gen_polyTime hℓ hv hvs hp hi hℓp hvsp hpp hjp hip
  have hp₁ : PolyTime fun x => p x (j x) := PolyTime.comp (g := fun x => (x, j x)) hpp (by fun_prop)
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hj₁ := polyTime_fst (β := ℕ) hjp
  have hvs₁ := polyTime_fst (β := ℕ) hvsp
  have hiN₁ := polyTime_fst (β := ℕ) hip
  have hp₁₁ := polyTime_fst (β := ℕ) hp₁
  have hvs₂ := polyTime_fst (β := ℕ × ℕ) hvsp
  have hp₁₂ := polyTime_fst (β := ℕ × ℕ) hp₁
  have hl₁ : PolyTime fun x => List.range (List.finRange (B x (j x)).rank).length :=
    (show PolyTime fun x => List.range (p x (j x)).1.length by fun_prop).congr fun x => by
      rw [List.length_finRange, (hp _ _).rank_eq]
  have hl₂ : PolyTime fun x => List.range (enum (ι x)).length :=
    (show PolyTime fun x => List.range (vs x).length by fun_prop).congr fun x => by rw [hlen]
  have hu : PolyTime fun q : α × ℕ =>
      posF (List.finRange (B q.1 (j q.1)).rank) (fun h => (B q.1 (j q.1)).mat (i q.1) h) 0 q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (p q.1 (j q.1)).1.length then
        Uniform.Side.vecN (ℓ q.1) (j q.1) ((p q.1 (j q.1)).1.getD q.2 [])
          ((vs q.1).getD (iN q.1) (0, [])) else 0 by fun_prop).congr fun q => ?_
    rw [posF_eq_ite (fun a ha => by
      simp only [List.getElem_finRange, Fin.cast_mk]
      rw [pbIs_mat (hp _ _) (hv _ _), view_eq_getD (0, []) (hvs _) (hi _)]),
      List.length_finRange, (hp _ _).rank_eq]
  have hM : PolyTime fun q : α × ℕ × ℕ =>
      posF2' (List.finRange (B q.1 (j q.1)).rank) (enum (ι q.1))
        (fun h i' => (B q.1 (j q.1)).inv h i') 0 q.2.1 q.2.2 := by
    refine (show PolyTime fun q : α × ℕ × ℕ => if q.2.1 < (p q.1 (j q.1)).1.length then
        (if q.2.2 < (vs q.1).length then ((p q.1 (j q.1)).2.2.1.getD q.2.1 []).getD q.2.2 0
          else 0) else 0 by fun_prop).congr fun q => ?_
    rw [posF2'_eq_ite (fun a b ha hb => by
      simp only [List.getElem_finRange, Fin.cast_mk]
      exact pbIs_inv_entry (hp _ _) _ hb), List.length_finRange, (hp _ _).rank_eq, hlen]
  have hy : PolyTime fun q : α × ℕ =>
      ofExpr (posF (enum (ι q.1)) (fun b => ((F q.1).vecExpr (j q.1) b).rename Fin.val)
        (.const 0) q.2) := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        vecOf (ℓ q.1) (j q.1) ((vs q.1).getD q.2 (0, [])) else FExpr.const 0 by
      fun_prop).congr fun q => ?_
    rw [map_posF ofExpr, posF_eq_ite (G := fun a => vecOf (ℓ q.1) (j q.1) ((vs q.1).getD a (0, [])))
      (fun a ha => by rw [ofExpr_rename, img_vecExpr_termIs (hv _ _), hview _ a ha]), hlen]
    rfl
  have hq : PolyTime fun q : α × ℕ =>
      posF (enum (ι q.1)) (fun i' => (B q.1 (j q.1)).proj (i q.1) i') 0 q.2 := by
    refine (show PolyTime fun q : α × ℕ => if q.2 < (vs q.1).length then
        ((p q.1 (j q.1)).2.2.2.getD (iN q.1) []).getD q.2 0 else 0 by fun_prop).congr
      fun q => ?_
    rw [posF_eq_ite (fun a ha => (hp _ _).proj_entry (hi _) (hpos _ a ha)), hlen]
  have hcomp := Lin.L.lincombComp.gen_polyTime (Γ := fun _ => [])
    (u := fun x => posF (List.finRange (B x (j x)).rank) (fun h => (B x (j x)).mat (i x) h) 0)
    (M := fun x => posF2' (List.finRange (B x (j x)).rank) (enum (ι x))
      (fun h i' => (B x (j x)).inv h i') 0)
    (y := fun x => posF (enum (ι x)) (fun b => ((F x).vecExpr (j x) b).rename Fin.val)
      (.const 0))
    (q := fun x => posF (enum (ι x)) (fun i' => (B x (j x)).proj (i x) i') 0)
    (by fun_prop) hl₁ hl₂ hu hM hy hq
  erase_simp [P.statedOfFlat.gen, P.statedOfFlat.pack, lincombComp_pos Fin.val_injective,
    fun x i j => img_vecExpr_termIs (hv x i) j]
  simp only [map_mul_vecOf, fun x => (hp x (j x)).proj_row (hi x), hvs,
    fun x => (hp x (j x)).2.1, fun x => view_eq_getD (0, []) (hvs x) (hi x),
    fun x => (hp x (j x)).inv_row, map_finRange_eq_range,
    fun x (k : ℕ) (hk : k < (B x (j x)).rank) => pbIs_mat (hp x (j x)) (hv x (i x)) hk,
    dite_eq_ite]
  simp only [fun x => (hp x (j x)).rank_eq]
  simp only [fun x (k : ℕ) (hk : k < (B x (j x)).rank) => pbIs_mat (hp x (j x)) (hv x (i x)) hk,
    fun x => view_eq_getD (0, []) (hvs x) (hi x)] at hcomp
  fun_prop

end CertsB

end CFB

end TC0SubExp
