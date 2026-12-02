import TC0SubExp.Uniform.Side.OrbData
import TC0SubExp.Uniform.Cert.TerminalCert

/-!
# The first-order data of the terminal expansion

The certificate `L.term.genR_polyTime` (`Uniform/Cert/TerminalCert.lean`) takes, besides the data
of the orbit-labelled decomposition (computed in `OrbData.lean`), ten more first-order data with
equations: the renamed predicate tables (`PF`), the predicate tables of every physical block
(`BF`), the variables of the blocks (`XbF`), the tables of the orbit coefficients (`AF`), the
signs (`SgF`) and block terms (`HF`) of the records of every orbit, the records as lists of
positions (`KF`), the block tables of the terminal representation (`TbF`), the terms of the
representations of the tuples of length one (`TrF`) and their expressions (`TtF`). This module
computes all of them from the view `w` of a network over `Fin` types, the datum `ad` of its
atlas, the number `L` of letters, a pad, a cap `S` on the numbers of records, and index data
(the encoded indices, their directions, the encoded tuples and their directions), along the
numbering `bitNum` of the endpoint bits, for the adapted permutations, and proves each equation.

The typed lists of the generator are fixed to the lists of `TupleView2.lean`/`TupleView3.lean`:
the orbits `orbA`, the records of one orbit `orbRecsL`, the records of an index in the order of
`recordsEnumL` and the families of records of a tuple in the order of `tupleRecordsEnumL`.

Pad: `(2^{d_ω})! ≤ pad`, `2^{2^{d_ω}} ≤ pad` and `2^{|X_g|} ≤ pad` (all from
`2^{2(c+1)b} ≤ pad`). Caps: `S` bounds the records of every orbit, every index and every tuple
(the term bound of the consumer).
-/

namespace TC0SubExp.Uniform.Side

open Kernel Finset
open TC0SubExp.Atlas Atlas CertFO Certified Lift

/-! ## Lists -/

section Lists

@[blueprint "uni:gtd-map-eq-zip"
  (statement := /-- A map over a list is a map over the zip of two lists of data of its entries,
    if the function is a function of the two data. -/)]
theorem td_map_eq_zip {β γ δ ε : Type*} {a : β → γ} {b : β → δ} {F : β → ε} {G : γ × δ → ε}
    (h : ∀ x, F x = G (a x, b x)) :
    ∀ {l : List β} {la : List γ} {lb : List δ}, l.map a = la → l.map b = lb →
      l.map F = (la.zip lb).map G
  | [], _, _, ha, hb => by subst ha; subst hb; rfl
  | x :: l, _, _, ha, hb => by
    subst ha; subst hb
    rw [List.map_cons, List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons, h x,
      td_map_eq_zip h rfl rfl]

@[blueprint "uni:gtd-forall2-zip"
  (statement := /-- Two relations of one list to two lists give a relation to their zip. -/)]
theorem td_forall₂_zip {β γ δ : Type*} {R : β → γ → Prop} {R' : β → δ → Prop} :
    ∀ {l : List β} {a : List γ} {b : List δ}, List.Forall₂ R l a → List.Forall₂ R' l b →
      List.Forall₂ (fun x p => R x p.1 ∧ R' x p.2) l (a.zip b)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h hs, .cons h' hs' => .cons ⟨h, h'⟩ (td_forall₂_zip hs hs')

@[blueprint "uni:gtd-map-idx-of-self"
  (statement := /-- The positions of the entries of a list without repetitions are
    $0,1,\dots$. -/)]
theorem td_map_idxOf_self {β : Type*} [DecidableEq β] {l : List β} (hl : l.Nodup) :
    l.map (fun r => l.idxOf r) = List.range l.length := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hl.idxOf_getElem i (by simpa using h₁)

end Lists

/-! ## Table terms on full assignments -/

section Fill

variable {nE : ℕ}

@[blueprint "uni:gtd-img-tab-of-fill"
  (statement := /-- \textbf{Table terms by full assignments.} For a list $\mathbf x$ of distinct
    endpoint bits with $2^{|\mathbf x|}\le\mathit{cap}$ and a function $f$ of full assignments
    (lists of $2n_E$ values) that computes $\varphi(\sigma)$ at every list representing $\sigma$:
    the first-order form of $\mathrm{Tab}_\varphi(\mathbf x)$ erased along the numbering of the
    bits is the table term on the numbered bits with the table of $f$ (the other bits $0$). No
    locality of $\varphi$ is needed. -/)]
theorem img_tabOf_fill {xs : List (Fin nE ⊕ Fin nE)} (hxs : xs.Nodup) {cap : ℕ}
    (hcap : 2 ^ xs.length ≤ cap) (f : List Bool → ℤ) (φ : (Fin nE ⊕ Fin nE → Bool) → ℤ)
    (hf : ∀ ξf σ, AsgIs (bitNum nE) ξf σ → f ξf = φ σ) :
    (ofExpr (tabOf xs φ)).map (bitNum nE) =
      .tab (xs.map (bitNum nE)) (odTabOf (2 * nE) cap (xs.map (bitNum nE)) f) := by
  simp only [tabOf, ofExpr, FExpr.map]
  congr 1
  rw [tabulate, odTabOf, List.length_map, min_eq_right hcap, Cert.assignments_eq_map,
    List.map_map]
  refine List.map_congr_left fun m _ => ?_
  have ha : (Cert.asgIdx xs.length m).length = xs.length := by simp [Cert.asgIdx]
  refine (hf _ _ fun y => ?_).symm
  by_cases hy : y ∈ xs
  · have h := getD_fillAsg (bitNum nE) (hxs.map bitNum_injective)
      (assignOf xs (Cert.asgIdx xs.length m)) hy (bitNum_lt y)
    rwa [map_assignOf hxs ha] at h
  · have h1 : (assignOf xs (Cert.asgIdx xs.length m)) y = false := by
      unfold assignOf
      grind
    rw [h1, fillAsg, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (bitNum_lt y), Option.map_some, Option.getD_some]
    refine List.any_eq_false.2 fun p hp => ?_
    obtain ⟨x, hx, hpx⟩ := List.mem_map.1 (List.of_mem_zip hp).1
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro h
    exact absurd (bitNum_injective (hpx.trans h) ▸ hx) hy

end Fill

/-! ## The predicate tables -/

section Pred

variable {nU nV nE d L : ℕ}

@[blueprint "uni:gtd-pred-u"
  (statement := /-- The table term of the vertex $u$ on the numbered bits $x_e\mapsto e$. -/)]
def tdPredU (w : NetView) (u : ℕ) : FExpr ℕ := .tab (wiresAt w.1 u) (w.2.2.1.getD u [])

@[blueprint "uni:gtd-pred-v"
  (statement := /-- The table term of the vertex $v$ on the numbered bits
    $y_e\mapsto n_E+e$. -/)]
def tdPredV (w : NetView) (v : ℕ) : FExpr ℕ :=
  .tab ((wiresAt w.2.1 v).map (w.1.length + ·)) (w.2.2.2.getD v [])

@[blueprint "uni:gtd-p-f"
  (statement := /-- The numbered predicate tables in the order of $\Phi$: the vertices $u$, then
    the vertices $v$ (their numbers read from the datum of the atlas). -/)]
def tdPF (ad : AtlasData) (w : NetView) : List (FExpr ℕ) :=
  (List.range ad.1.length).map (tdPredU w) ++ (List.range ad.2.1.length).map (tdPredV w)

@[blueprint "uni:gtd-blk-f"
  (statement := /-- The numbered predicate tables of the physical blocks of the direction $s$:
    for every letter $g<L$, the vertices $u$, then $v$, whose word has the letter $g$ at
    $s$. -/)]
def tdBlkF (L s : ℕ) (ad : AtlasData) (w : NetView) : List (List (FExpr ℕ)) :=
  (List.range L).map fun g =>
    ((List.range ad.1.length).filter fun u => ((wordsN L ad.1).getD u []).getD s 0 = g).map
        (tdPredU w) ++
      ((List.range ad.2.1.length).filter fun v => ((wordsN L ad.2.1).getD v []).getD s 0 = g).map
        (tdPredV w)

@[blueprint "uni:gtd-b-f"
  (statement := /-- The producer $\mathit{BF}$: the block tables of the direction of every
    index. -/)]
def tdBF (L : ℕ) (ad : AtlasData) (w : NetView) (dsF : List ℕ) : List (List (List (FExpr ℕ))) :=
  dsF.map fun s => tdBlkF L s ad w

@[blueprint "uni:gtd-phys-l"
  (statement := /-- The layout view of the physical blocks of the direction $s$ from the datum
    of the atlas. -/)]
def tdPL (L s : ℕ) (w : NetView) (ad : AtlasData) : LView :=
  physLView L s w (wordsN L ad.1) (wordsN L ad.2.1)

@[blueprint "uni:gtd-xb-f"
  (statement := /-- The producer $\mathit{XbF}$: the numbered variables of the physical blocks of
    the direction of every index. -/)]
def tdXbF (L : ℕ) (ad : AtlasData) (w : NetView) (dsF : List ℕ) : List (List (List ℕ)) :=
  dsF.map fun s => (List.range L).map (tdPL L s w ad).blockVarsN

variable {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)} {w : NetView}

@[blueprint "uni:gtd-bit-num-sum-val"
  (statement := /-- The numbering of the bits factors through the erasure to $\mathbb N\sqcup
    \mathbb N$. -/)]
theorem bitNum_eq_comp_sumVal :
    bitNum nE = Sum.elim id (nE + ·) ∘ (sumVal : Fin nE ⊕ Fin nE → ℕ ⊕ ℕ) := by
  funext x
  rcases x with e | e <;> rfl

@[blueprint "uni:gtd-img-pred-u"
  (statement := /-- The numbered table term of a vertex $u$. -/)]
theorem img_predU_bitNum (hw : NetIs N w) (u : Fin nU) :
    (ofExpr (N.predUExpr u)).map (bitNum nE) = tdPredU w u := by
  have hm : (N.varsU u).map (bitNum nE) = wiresAt w.1 u := by
    rw [bitNum_eq_comp_sumVal, ← List.map_map, map_varsU N hw.1 u, List.map_map]
    exact List.map_id _
  have hl : (N.varsU u).length = (wiresAt w.1 u).length := by
    rw [← List.length_map (f := bitNum nE), hm]
  have hnd : (N.varsU u).Nodup :=
    ((nodup_enum _).filter _).map fun a b h => Sum.inl_injective h
  rw [Network.predUExpr, img_tabOf_map (bitNum nE) hnd (by rw [hl]; exact (hw.2.2.1 u).1)
    fun ξ => by rw [hl]; exact (hw.2.2.1 u).2 ξ, hm, tdPredU]

@[blueprint "uni:gtd-img-pred-v"
  (statement := /-- The numbered table term of a vertex $v$. -/)]
theorem img_predV_bitNum (hw : NetIs N w) (v : Fin nV) :
    (ofExpr (N.predVExpr v)).map (bitNum nE) = tdPredV w v := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  have hm : (N.varsV v).map (bitNum nE) = (wiresAt w.2.1 v).map (w.1.length + ·) := by
    rw [bitNum_eq_comp_sumVal, ← List.map_map, map_varsV N hw.2.1 v, List.map_map, hn]
    rfl
  have hl : (N.varsV v).length = (wiresAt w.2.1 v).length := by
    rw [← List.length_map (f := bitNum nE), hm, List.length_map]
  have hnd : (N.varsV v).Nodup :=
    ((nodup_enum _).filter _).map fun a b h => Sum.inr_injective h
  rw [Network.predVExpr, img_tabOf_map (bitNum nE) hnd (by rw [hl]; exact (hw.2.2.2 v).1)
    fun ξ => by rw [hl]; exact (hw.2.2.2 v).2 ξ, hm, tdPredV]

variable {A : TC0SubExp.Atlas.Atlas N.toBigraph d L} {ad : AtlasData}

@[blueprint "uni:gtd-p-f-eq"
  (statement := /-- \textbf{The equation of $\mathit{PF}$.} -/)]
theorem tdPF_eq (hw : NetIs N w) (ha : AtlasIs N A ad) :
    ((phiPs N).map (Cert.Expr.rename (bitNum nE))).map ofExpr = tdPF ad w := by
  have hU : ad.1.length = nU := by rw [ha.1]; simp
  have hV : ad.2.1.length = nV := by rw [ha.2.1]; simp
  rw [phiPs, tdPF, hU, hV, List.map_append, List.map_append, enum_fin, enum_fin,
    ← map_finRange_val nU, ← map_finRange_val nV, List.map_map, List.map_map, List.map_map,
    List.map_map]
  congr 1
  · exact List.map_congr_left fun u _ => by
      simp only [Function.comp_apply, ofExpr_rename]
      exact img_predU_bitNum hw u
  · exact List.map_congr_left fun v _ => by
      simp only [Function.comp_apply, ofExpr_rename]
      exact img_predV_bitNum hw v

@[blueprint "uni:gtd-filter-fin-range"
  (statement := /-- A filter of $\{0,\dots,n-1\}$ as elements of $\mathrm{Fin}\,n$, mapped by a
    function of the values, is the filter of the numbers. -/)]
theorem td_map_filter_finRange {β : Type*} (n : ℕ) (p : Fin n → Bool) (q : ℕ → Bool)
    (hpq : ∀ i : Fin n, p i = q i) (F : Fin n → β) (f : ℕ → β) (hF : ∀ i : Fin n, F i = f i) :
    ((List.finRange n).filter p).map F = ((List.range n).filter q).map f := by
  have h : (List.range n).filter q = ((List.finRange n).filter p).map Fin.val := by
    rw [← map_val_finRange n, List.filter_map]
    congr 1
    exact List.filter_congr fun i _ => by simp [hpq]
  rw [h, List.map_map]
  exact List.map_congr_left fun i _ => hF i

@[blueprint "uni:gtd-blk-f-eq"
  (statement := /-- \textbf{The block tables of a direction.} -/)]
theorem tdBlkF_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) :
    ((phiBs N A s).map (List.map (Cert.Expr.rename (bitNum nE)))).map (List.map ofExpr) =
      tdBlkF L s ad w := by
  have hU : ad.1.length = nU := by rw [ha.1]; simp
  have hV : ad.2.1.length = nV := by rw [ha.2.1]; simp
  rw [phiBs, tdBlkF, ← map_finRange_val L, List.map_map, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, List.map_append, List.map_map, enum_fin, hU, hV]
  congr 1
  · refine td_map_filter_finRange nU _ _ (fun u => by rw [ha.wordsU.getD u s]; simp [Fin.val_inj])
      _ _ fun u => ?_
    simp only [Function.comp_apply, ofExpr_rename]
    exact img_predU_bitNum hw u
  · refine td_map_filter_finRange nV _ _ (fun v => by rw [ha.wordsV.getD v s]; simp [Fin.val_inj])
      _ _ fun v => ?_
    simp only [Function.comp_apply, ofExpr_rename]
    exact img_predV_bitNum hw v

@[blueprint "uni:gtd-xb-eq"
  (statement := /-- \textbf{The block variables of a direction}, numbered. -/)]
theorem tdXb_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) :
    ((List.finRange L).map fun g => Layout.blockVars (A.physLayout s) g).map
        (List.map (bitNum nE)) = (List.range L).map (tdPL L s w ad).blockVarsN := by
  have hL := layoutIs_physLView N hw A ha.wordsU ha.wordsV s
  rw [← map_finRange_val L, List.map_map]
  exact List.map_congr_left fun g _ => hL.map_blockVars g

end Pred

/-! ## The orbit coefficients, the signs and block terms of the records -/

section Orbits

variable {nU nV nE d L : ℕ}

@[blueprint "uni:gtd-as"
  (statement := /-- The numbered tables of the orbit coefficients $A_{\omega,\lambda_\omega}$
    of one index, from its encoded exponents. -/)]
def tdAs (pad L : ℕ) (ad : AtlasData) (w : NetView) (lamF : List (ℕ × List ℕ)) :
    List (FExpr ℕ) :=
  ((odOrbs L ad w).zip lamF).map fun p =>
    FExpr.tab (odVars w.1.length (odWires L ad w p.1)) (odTab pad L ad w p.1 p.2)

@[blueprint "uni:gtd-a-f"
  (statement := /-- The producer $\mathit{AF}$: the tables of the orbit coefficients of every
    index. -/)]
def tdAF (pad L : ℕ) (ad : AtlasData) (w : NetView) (lamsF : List (List (ℕ × List ℕ))) :
    List (List (FExpr ℕ)) :=
  lamsF.map (tdAs pad L ad w)

@[blueprint "uni:gtd-rec-sgn"
  (statement := /-- The sign of a record of one orbit on numbers: $1$ if the direction is not
    active, the sign of the adapted permutation computed on numbers otherwise. -/)]
def tdRecSgn (pad : ℕ) (ov : OView) (r : RecF) : ℤ :=
  if ov.2.1 = 0 then 1 else signL (adaptedPermL (min pad (2 ^ ov.1)) (ov.2.1 - 1) r.1)

@[blueprint "uni:gtd-sgs"
  (statement := /-- The signs of the records of every orbit for one index and one
    direction. -/)]
def tdSgs (pad S L s : ℕ) (ad : AtlasData) (w : NetView) (lamF : List (ℕ × List ℕ)) :
    List (List ℤ) :=
  ((ovsF pad L s ad w).zip lamF).map fun p => (orbRecsF pad S p.1 p.2).map (tdRecSgn pad p.1)

@[blueprint "uni:gtd-sg-f"
  (statement := /-- The producer $\mathit{SgF}$. -/)]
def tdSgF (pad S L : ℕ) (ad : AtlasData) (w : NetView) (lamsF : List (List (ℕ × List ℕ)))
    (dsF : List ℕ) : List (List (List ℤ)) :=
  (lamsF.zip dsF).map fun q => tdSgs pad S L q.2 ad w q.1

@[blueprint "uni:gtd-h-vars"
  (statement := /-- The numbered variables of the orbit $t$ in the physical block $g$ of the
    direction $s$. -/)]
def tdHVars (L s : ℕ) (ad : AtlasData) (w : NetView) (t : ℕ × ℕ) (g : ℕ) : List ℕ :=
  (odVars w.1.length (odWires L ad w t)).filter fun v => (tdPL L s w ad).2.getD v 0 = g

@[blueprint "uni:gtd-h-tab"
  (statement := /-- The numbered table term $h_{\omega,r,g}$ of the factor of the orbit $t$ (view
    $\mathit{ov}$, exponent $\beta$, record $r$) in the physical block $g$: the factor
    $\mathrm{termBF}$ on the assignments of the variables of the orbit in the block. -/)]
def tdHTab (pad L s : ℕ) (ad : AtlasData) (w : NetView) (t : ℕ × ℕ) (ov : OView)
    (β : ℕ × List ℕ) (r : RecF) (g : ℕ) : FExpr ℕ :=
  .tab (tdHVars L s ad w t g) (odTabOf (2 * w.1.length) (pad * pad) (tdHVars L s ad w t g)
    fun ξf => termBF w.1.length pad g ξf (ov, β, r))

@[blueprint "uni:gtd-hs"
  (statement := /-- The block terms of the records of every orbit for one index and one
    direction. -/)]
def tdHs (pad S L s : ℕ) (ad : AtlasData) (w : NetView) (lamF : List (ℕ × List ℕ)) :
    List (List (List (FExpr ℕ))) :=
  (((odOrbs L ad w).zip (ovsF pad L s ad w)).zip lamF).map fun p =>
    (orbRecsF pad S p.1.2 p.2).map fun r =>
      (List.range L).map (tdHTab pad L s ad w p.1.1 p.1.2 p.2 r)

@[blueprint "uni:gtd-h-f"
  (statement := /-- The producer $\mathit{HF}$. -/)]
def tdHF (pad S L : ℕ) (ad : AtlasData) (w : NetView) (lamsF : List (List (ℕ × List ℕ)))
    (dsF : List ℕ) : List (List (List (List (FExpr ℕ)))) :=
  (lamsF.zip dsF).map fun q => tdHs pad S L q.2 ad w q.1

@[blueprint "uni:gtd-orb-recs-f-eq"
  (statement := /-- If the records of one orbit are at most $S$, its records on numbers are its
    encoded records. -/)]
theorem td_orbRecsF_eq {D pad S : ℕ} (o : Option (Fin D)) (β : ℕ × (Fin D → ℕ)) {ov : OView}
    (hD : ov.1 = D) (ho : ov.2.1 = dirCode o) (hpad : 2 ^ 2 ^ D ≤ pad)
    (hS : (orbitRecs o β).card ≤ S) :
    orbRecsF pad S ov (encIdx β) = (orbRecsL o β).map encRec := by
  rcases orbRecsF_spec S o β hD ho hpad with h | h
  · exact h
  · rw [List.length_map, (isEnumOf_orbRecsL o β).length_eq] at h
    omega

@[blueprint "uni:gtd-rec-sgn-eq"
  (statement := /-- The sign of a record of one orbit, computed. -/)]
theorem tdRecSgn_eq {D : ℕ} (o : Option (Fin D)) {ov : OView} (hD : ov.1 = D)
    (ho : ov.2.1 = dirCode o) {pad : ℕ} (hp : 2 ^ D ≤ pad) (r : OrbitRec D) :
    orbitRecSign o (adaptedPerm D) r = tdRecSgn pad ov (encRec r) := by
  obtain ⟨D', o', rest⟩ := ov
  simp only at hD ho
  subst hD
  rw [tdRecSgn]
  simp only [min_eq_right hp]
  rcases o with _ | i
  · simp only [dirCode] at ho
    subst ho
    rfl
  · simp only [dirCode] at ho
    subst ho
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, encRec, orbitRecSign]
    rw [adaptedPermL_eq, sign_eq_signL]

variable {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)}
  {A : TC0SubExp.Atlas.Atlas N.toBigraph d L} {w : NetView} {ad : AtlasData}

@[blueprint "uni:gtd-as-eq"
  (statement := /-- \textbf{The equation of $\mathit{AF}$ for one index.} -/)]
theorem tdAs_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (lam : A.Index) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) :
    (((orbA N A).map fun ω => A.orbitCoeffExpr ω (lam ω)).map
        (Cert.Expr.rename (bitNum nE))).map ofExpr =
      tdAs pad L ad w ((orbA N A).map fun ω => encIdx (lam ω)) := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [tdAs, List.map_map, List.map_map]
  refine od_map_eq_zip_of_forall₂ (forall₂_odOrbs hw ha) fun ω t ht => ?_
  obtain ⟨h1, h2⟩ := odTab_spec hw ha ht (hpad ω) (hpad2 ω) (lam ω)
  simp only [Function.comp_apply, ofExpr_rename]
  rw [Atlas.orbitCoeffExpr, img_tabOf_map _ (nodup_orbitVars A ω) h1 h2, hn,
    odWires_eq hw ha ht, odVars_eq]

@[blueprint "uni:gtd-sgs-eq"
  (statement := /-- \textbf{The equation of $\mathit{SgF}$ for one index.} If the records of
    every orbit are at most $S$: the signs of the records of every orbit for the adapted
    permutations are computed. -/)]
theorem tdSgs_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) (lam : A.Index)
    {pad S : ℕ} (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hS : ∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).card ≤ S) :
    ceSgs A adaptedPerm s (orbA N A) (fun ω => orbRecsL (ω.signature.dirIndex s) (lam ω)) =
      tdSgs pad S L s ad w ((orbA N A).map fun ω => encIdx (lam ω)) := by
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  rw [ceSgs, tdSgs]
  refine od_map_eq_zip_of_forall₂ (forall₂_ovsF hw ha s hpo) fun ω ov hov => ?_
  rw [td_orbRecsF_eq _ _ hov.1 hov.2.1 (hpad2 ω) (hS ω), List.map_map]
  exact List.map_congr_left fun r _ => tdRecSgn_eq _ hov.1 hov.2.1 (hpo ω) r

@[blueprint "uni:gtd-h-tab-eq"
  (statement := /-- \textbf{The block term of a record of an orbit, computed.} On the data, for
    the view of the orbit in the direction $s$ and $\mathit{pad}\ge(2^{d_\omega})!$,
    $\mathit{pad}\ge2^{2^{d_\omega}}$: the numbered first-order form of $h_{\omega,r,g}$ (for the
    adapted permutations) is $\mathrm{tdHTab}$. -/)]
theorem tdHTab_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) (lam : A.Index)
    {ω : A.Orbit} {t : ℕ × ℕ} (ht : OrbIs N A ω t) {ov : OView} (hov : OViewIs N A s ω ov)
    {pad : ℕ} (hpad : (2 ^ A.orbitDim ω).factorial ≤ pad) (hpad2 : 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (r : OrbitRec (A.orbitDim ω)) (g : Fin L) :
    ofExpr ((A.blockTermExpr adaptedPerm s lam ω r g).rename (bitNum nE)) =
      tdHTab pad L s ad w t ov (encIdx (lam ω)) (encRec r) g := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  have hL := layoutIs_physLView N hw A ha.wordsU ha.wordsV s
  have hX : (A.blockTermVars s ω g).map (bitNum nE) = tdHVars L s ad w t g := by
    rw [tdHVars, hn, odWires_eq hw ha ht, odVars_eq, Atlas.blockTermVars, List.filter_map]
    congr 1
    refine List.filter_congr fun v _ => ?_
    simp only [Function.comp_apply, tdPL, hL.2.2 v, Fin.val_inj]
  have hnd : (A.blockTermVars s ω g).Nodup := (nodup_orbitVars A ω).filter _
  have hcap : 2 ^ (A.blockTermVars s ω g).length ≤ pad * pad :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (List.length_filter_le _ _))
      ((two_pow_length_orbitVars_le_sq ω).trans (Nat.mul_le_mul hpad2 hpad2))
  rw [ofExpr_rename, Atlas.blockTermExpr,
    img_tabOf_fill hnd hcap (fun ξf => termBF nE pad g ξf (ov, encIdx (lam ω), encRec r)) _
      fun ξf σ hξ => ?_, hX, tdHTab, hn]
  rw [termBF, Atlas.orbBlockTerm]
  simp only
  rw [sideF_eq N A s hov hξ hpad, sideF_eq N A s hov hξ hpad, hov.2.2.1, hov.2.2.2.1]
  simp only [Fin.val_inj]

@[blueprint "uni:gtd-hs-eq"
  (statement := /-- \textbf{The equation of $\mathit{HF}$ for one index.} -/)]
theorem tdHs_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) (lam : A.Index)
    {pad S : ℕ} (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hS : ∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).card ≤ S) :
    ((ceHs A adaptedPerm s lam (orbA N A)
        (fun ω => orbRecsL (ω.signature.dirIndex s) (lam ω))).map
          (List.map (List.map (Cert.Expr.rename (bitNum nE))))).map
        (List.map (List.map ofExpr)) =
      tdHs pad S L s ad w ((orbA N A).map fun ω => encIdx (lam ω)) := by
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  rw [ceHs, tdHs, List.map_map, List.map_map]
  refine od_map_eq_zip_of_forall₂ (td_forall₂_zip (forall₂_odOrbs hw ha)
    (forall₂_ovsF hw ha s hpo)) fun ω p hp => ?_
  simp only [Function.comp_apply, List.map_map]
  rw [td_orbRecsF_eq _ _ hp.2.1 hp.2.2.1 (hpad2 ω) (hS ω), List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rw [← map_finRange_val L]
  exact List.map_congr_left fun g _ => tdHTab_eq hw ha s lam hp.1 hp.2 (hpad ω) (hpad2 ω) r g

end Orbits

/-! ## The records of an index and of a tuple of length one -/

section Records

variable {nU nV nE d L : ℕ}

@[blueprint "uni:gtd-ks"
  (statement := /-- The records of one index as lists of positions: the capped product (at most
    $S$ entries) of the ranges of the numbers of records of the orbits. -/)]
def tdKs (pad S L s : ℕ) (ad : AtlasData) (w : NetView) (lamF : List (ℕ × List ℕ)) :
    List (List ℕ) :=
  capProd S (((ovsF pad L s ad w).zip lamF).map fun p =>
    List.range (orbRecsF pad S p.1 p.2).length)

@[blueprint "uni:gtd-k-f"
  (statement := /-- The producer $\mathit{KF}$. -/)]
def tdKF (pad S L : ℕ) (ad : AtlasData) (w : NetView) (lamsF : List (List (ℕ × List ℕ)))
    (dsF : List ℕ) : List (List (List ℕ)) :=
  (lamsF.zip dsF).map fun q => tdKs pad S L q.2 ad w q.1

@[blueprint "uni:gtd-tbs"
  (statement := /-- The numbered block tables of the terms of the terminal representation of one
    index in one direction: for every record on numbers and every letter $g$, the table term on
    the variables of the block with the list of $\mathrm{termViewF}$. -/)]
def tdTbs (pad S L s : ℕ) (ad : AtlasData) (w : NetView) (lamF : List (ℕ × List ℕ)) :
    List (List (FExpr ℕ)) :=
  (recsF pad S (ovsF pad L s ad w) lamF).map fun rF => (List.range L).map fun g =>
    FExpr.tab ((tdPL L s w ad).blockVarsN g)
      ((termViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) (ovsF pad L s ad w) lamF
        rF).2.getD g [])

@[blueprint "uni:gtd-tb-f"
  (statement := /-- The producer $\mathit{TbF}$. -/)]
def tdTbF (pad S L : ℕ) (ad : AtlasData) (w : NetView) (lamsF : List (List (ℕ × List ℕ)))
    (dsF : List ℕ) : List (List (List (FExpr ℕ))) :=
  (lamsF.zip dsF).map fun q => tdTbs pad S L q.2 ad w q.1

@[blueprint "uni:gtd-trs"
  (statement := /-- The numbered terms of the representation of the tuple of length one of an
    index in one direction: the terms of the views $\mathrm{tupleViewF}$ of its families of
    records on numbers (no descent block). -/)]
def tdTrs (pad S L s : ℕ) (ad : AtlasData) (w : NetView) (lamF : List (ℕ × List ℕ)) :
    List (FExpr ℕ) :=
  (tupleRecsF pad S (ovsF pad L s ad w) [lamF]).map fun rFs =>
    termOf (tdPL L s w ad)
      (tupleViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) [] (ovsF pad L s ad w) [lamF] rFs)

@[blueprint "uni:gtd-tr-f"
  (statement := /-- The producer $\mathit{TrF}$. -/)]
def tdTrF (pad S L : ℕ) (ad : AtlasData) (w : NetView) (lamsF : List (List (ℕ × List ℕ)))
    (dsF : List ℕ) : List (List (FExpr ℕ)) :=
  (lamsF.zip dsF).map fun q => tdTrs pad S L q.2 ad w q.1

@[blueprint "uni:gtd-tt-f"
  (statement := /-- The producer $\mathit{TtF}$: for every encoded tuple of length one and its
    direction, the closed form $\mathrm{tupleExprF}$ of the expression of its representation (no
    descent block). -/)]
def tdTtF (pad S L : ℕ) (ad : AtlasData) (w : NetView)
    (tusF : List (List (List (ℕ × List ℕ)))) (tdsF : List ℕ) : List (FExpr ℕ) :=
  (tusF.zip tdsF).map fun q => tupleExprF pad S L q.2 w ad [] q.1

@[blueprint "uni:gtd-enum-records-enum-l-map"
  (statement := /-- A function of the records in the order of $\mathrm{recordsEnumL}$ is the same
    function over $\mathrm{recsT}$. -/)]
theorem td_enum_recordsEnumL_map {U V E : Type*} {G : Bigraph U V E} {γ : Type*}
    (A : TC0SubExp.Atlas.Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d)
    (lam : A.Index) (F : A.Record → γ) :
    (@Certified.enum _ (recordsEnumL A hos s lam)).map (fun ρ => F ρ.1) =
      (recsT A os hos.2 s lam).map F := by
  rw [Certified.enum, recordsEnumL, Enum.toList_ofNodupList,
    show (fun ρ : ↥(A.records s lam) => F ρ.1) = F ∘ Subtype.val from rfl,
    ← List.map_map, map_val_subtypeList, List.filter_eq_self.2 fun ρ hρ => by
      simpa using ((isEnumOf_recsT A hos s lam).2 ρ).1 hρ]

@[blueprint "uni:gtd-enum-tuple-records-enum-l-map"
  (statement := /-- A function of the families of records of a tuple in the order of
    $\mathrm{tupleRecordsEnumL}$ is the same function over $\mathrm{tupleRecsT}$. -/)]
theorem td_enum_tupleRecordsEnumL_map {U V E : Type*} {G : Bigraph U V E} {γ : Type*}
    (A : TC0SubExp.Atlas.Atlas G d L) {os : List A.Orbit} (hos : IsEnum os) (s : Fin d) {k : ℕ}
    (lam : Tuple A.Index k) (F : (Leaf k → A.Record) → γ) :
    (@Certified.enum _ (tupleRecordsEnumL A hos s lam)).map (fun ρ => F ρ.1) =
      (tupleRecsT A hos s lam).map F := by
  rw [Certified.enum, tupleRecordsEnumL, Enum.toList_ofNodupList,
    show (fun ρ : ↥(A.tupleRecords s lam) => F ρ.1) = F ∘ Subtype.val from rfl,
    ← List.map_map, map_val_subtypeList, List.filter_eq_self.2 fun ρ hρ => by
      simpa using ((isEnumOf_tupleRecsT A hos s lam).2 ρ).1 hρ]

@[blueprint "uni:gtd-card-records-single"
  (statement := /-- The families of records of the tuple of length one $(\lambda)$ are as many
    as the records of $\lambda$. -/)]
theorem td_card_tupleRecords_single {U V E : Type*} {G : Bigraph U V E}
    (A : TC0SubExp.Atlas.Atlas G d L) (s : Fin d) (lam : A.Index) :
    (A.tupleRecords s (Tuple.single lam)).card = (A.records s lam).card := by
  rw [Atlas.card_tupleRecords]
  change ∏ _p : Unit, (A.records s lam).card = _
  simp

variable {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)}
  {A : TC0SubExp.Atlas.Atlas N.toBigraph d L} {w : NetView} {ad : AtlasData}

@[blueprint "uni:gtd-ks-eq"
  (statement := /-- \textbf{The equation of $\mathit{KF}$ for one index.} If the records of
    every orbit and the records of the index are at most $S$: the positions of the records of
    the index (in the order of $\mathrm{recordsEnumL}$) in the lists of the records of the
    orbits are computed. -/)]
theorem tdKs_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) (lam : A.Index)
    {pad S : ℕ} (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hS : ∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).card ≤ S)
    (hR : (A.records s lam).card ≤ S) :
    ceKs A s lam (orbA N A) (fun ω => orbRecsL (ω.signature.dirIndex s) (lam ω))
        (@Certified.enum _ (recordsEnumL A (isEnum_orbA ha.2.2.2.2) s lam)) =
      tdKs pad S L s ad w ((orbA N A).map fun ω => encIdx (lam ω)) := by
  have hos := isEnum_orbA ha.2.2.2.2
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have h1 : (recsT A (orbA N A) hos.2 s lam).map (fun ρ => (orbA N A).map fun ω =>
      (orbRecsL (ω.signature.dirIndex s) (lam ω)).idxOf (ρ ω)) =
      prodL ((orbA N A).map fun ω =>
        List.range (orbRecsL (ω.signature.dirIndex s) (lam ω)).length) := by
    rw [recsT, map_piList_eq_prodL (fun ω r => (orbRecsL (ω.signature.dirIndex s) (lam ω)).idxOf r)
      _ _ hos.2 hos.1]
    congr 1
    exact List.map_congr_left fun ω _ => td_map_idxOf_self (isEnumOf_orbRecsL _ _).1
  have h2 : ((ovsF pad L s ad w).zip ((orbA N A).map fun ω => encIdx (lam ω))).map
      (fun p => List.range (orbRecsF pad S p.1 p.2).length) = (orbA N A).map fun ω =>
        List.range (orbRecsL (ω.signature.dirIndex s) (lam ω)).length := by
    refine (od_map_eq_zip_of_forall₂ (forall₂_ovsF hw ha s hpo) fun ω ov hov => ?_).symm
    rw [td_orbRecsF_eq _ _ hov.1 hov.2.1 (hpad2 ω) (hS ω), List.length_map]
  refine (td_enum_recordsEnumL_map A hos s lam (fun ρ => (orbA N A).map fun ω =>
    (orbRecsL (ω.signature.dirIndex s) (lam ω)).idxOf (ρ ω))).trans ?_
  rw [h1, tdKs, h2, capProd_eq]
  rw [← h1, List.length_map, (isEnumOf_recsT A hos s lam).length_eq]
  exact hR

@[blueprint "uni:gtd-tbs-eq"
  (statement := /-- \textbf{The equation of $\mathit{TbF}$ for one index.} If the records of the
    index are at most $S$ and the pad covers the tables: the numbered block tables of the terms of
    the terminal representation (in the order of $\mathrm{recordsEnumL}$) are computed. -/)]
theorem tdTbs_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) (lam : A.Index)
    {pad S : ℕ} (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hpad' : ∀ g : Fin L, 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (hR : (A.records s lam).card ≤ S) :
    (leafTbs (bitNum nE) N A adaptedPerm s lam
        (@Certified.enum _ (recordsEnumL A (isEnum_orbA ha.2.2.2.2) s lam))).map
        (List.map ofExpr) =
      tdTbs pad S L s ad w ((orbA N A).map fun ω => encIdx (lam ω)) := by
  have hos := isEnum_orbA ha.2.2.2.2
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have hov := forall₂_ovsF hw ha s hpo
  have hL := layoutIs_physLView N hw A ha.wordsU ha.wordsV s
  rw [leafTbs, List.map_map]
  refine (List.map_congr_left fun ρ _ => ?_).trans
    ((td_enum_recordsEnumL_map A hos s lam (fun ρ => (List.range L).map fun g =>
      FExpr.tab ((tdPL L s w ad).blockVarsN g)
        ((termViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) (ovsF pad L s ad w)
          ((orbA N A).map fun ω => encIdx (lam ω)) ((orbA N A).map fun ω =>
            encRec (ρ ω))).2.getD g []))).trans ?_)
  · simp only [Function.comp_apply, List.map_map]
    rw [← map_finRange_val L]
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply, ofExpr_rename]
    exact img_tabExpr_termIsAt hL
      (termIsAt_terminalRep N A s hw ha.wordsU ha.wordsV lam hos hov ρ hpad hpad') g
  · rw [tdTbs, recsF_eq A hos s lam (hov.imp fun _ _ h => ⟨h.1, h.2.1⟩) hpad2 hR, List.map_map]
    rfl

@[blueprint "uni:gtd-trs-eq"
  (statement := /-- \textbf{The equation of $\mathit{TrF}$ for one index.} If the records of the
    index are at most $S$ and the pad covers the tables: the numbered terms of the representation
    of the tuple $(\lambda)$ of length one (in the order of $\mathrm{tupleRecordsEnumL}$) are
    computed. -/)]
theorem tdTrs_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) (lam : A.Index)
    {pad S : ℕ} (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hpad' : ∀ g : Fin L, 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (h1 : 1 ≤ pad) (hR : (A.tupleRecords s (Tuple.single lam)).card ≤ S) :
    (((@Certified.enum _ (tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) s
        (Tuple.single lam))).map
        (N.tupleRep A adaptedPerm s ([] : List (Finset (Fin nE ⊕ Fin nE)))
          (Tuple.single lam)).termExpr).map (Cert.Expr.rename (bitNum nE))).map ofExpr =
      tdTrs pad S L s ad w ((orbA N A).map fun ω => encIdx (lam ω)) := by
  have hos := isEnum_orbA ha.2.2.2.2
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  have hov := forall₂_ovsF hw ha s hpo
  have hL := layoutIs_physLView N hw A ha.wordsU ha.wordsV s
  rw [List.map_map, List.map_map]
  refine (List.map_congr_left fun ρ _ => ?_).trans
    ((td_enum_tupleRecordsEnumL_map A hos s (Tuple.single lam) (fun ρ =>
      termOf (tdPL L s w ad) (tupleViewF pad L s w (wordsN L ad.1) (wordsN L ad.2.1) []
        (ovsF pad L s ad w) [(orbA N A).map fun ω => encIdx (lam ω)]
        [(orbA N A).map fun ω => encRec (ρ () ω)]))).trans ?_)
  · simp only [Function.comp_apply, ofExpr_rename]
    exact img_termExpr_termIsAt hL (termIsAt_tupleRep N A s hw ha.wordsU ha.wordsV hos hov
      (Bs := []) (BsF := []) List.Forall₂.nil (Tuple.single lam) ρ hpad h1 (Nat.zero_le _) hpad'
      fun _ => h1)
  · have h := tupleRecsF_eq A hos s (Tuple.single lam) (hov.imp fun _ _ h => ⟨h.1, h.2.1⟩) hpad2 hR
    rw [tdTrs]
    change _ = List.map _ (tupleRecsF pad S (ovsF pad L s ad w)
      ((leafList 0).map fun p => (orbA N A).map fun ω => encIdx (Tuple.single lam p ω)))
    rw [h, List.map_map]
    rfl

@[blueprint "uni:gtd-tt-eq"
  (statement := /-- \textbf{The equation of $\mathit{TtF}$ for one tuple.} If the families of
    records of the tuple of length one are at most $S$ and the pad covers the tables: the
    numbered expression of its representation over the families in the order of
    $\mathrm{tupleRecordsEnumL}$ is $\mathrm{tupleExprF}$ at its data. -/)]
theorem tdTt_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (s : Fin d) (lam : Tuple A.Index 0)
    {pad S : ℕ} (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (hpad' : ∀ g : Fin L, 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    (h1 : 1 ≤ pad) (hR : (A.tupleRecords s lam).card ≤ S) :
    ofExpr ((toExprL (N.tupleRep A adaptedPerm s ([] : List (Finset (Fin nE ⊕ Fin nE))) lam)
        (@Certified.enum _ (tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) s lam))).rename
          (bitNum nE)) =
      tupleExprF pad S L s w ad []
        ((leafList 0).map fun p => (orbA N A).map fun ω => encIdx (lam p ω)) := by
  rw [ofExpr_rename]
  exact img_toExpr_tupleRepF N A hw ha s (Bs := []) List.Forall₂.nil lam hpad hpad2 h1
    (Nat.zero_le _) hpad' (fun _ => h1) hR

end Records

end TC0SubExp.Uniform.Side
