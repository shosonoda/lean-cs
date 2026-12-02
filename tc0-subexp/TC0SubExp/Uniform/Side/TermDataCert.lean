import TC0SubExp.Uniform.Side.TermData
import TC0SubExp.Uniform.Side.OrbDataCert

/-!
# Certificates of the terminal data, and the terminal certificate on first-order inputs

The first-order functions of `TermData.lean` are polynomial-time in the classes
`[PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]`, on every input, every pad and
every cap (every exponential quantity is capped by the pad, its square or the cap `S`).

**The end form** (`L.term.genR_polyTime_data`): the generator of the terminal expansion of the
atlas of a network over `Fin` types, renamed along `bitNum`, for the adapted permutations, at the
orbits `orbA`, the records `orbRecsL`, `recordsEnumL`, `tupleRecordsEnumL`, an enumerating list
of the global index set and a list of tuples of length one, is a polynomial-time function of the
first-order inputs (number of letters, view of the network, datum of the atlas, cutoffs, encoded
indices and their directions, encoded tuples and their directions, pad, cap) under the
specifications `NetIs`, `AtlasIs`, the equations that say what the index data encode, the pad
hypotheses and the caps. Every equation hypothesis of `L.term.genR_polyTime` is discharged by
`OrbData.lean` and `TermData.lean`. `L.term.genR_polyTime_block`: the pad hypotheses replaced by
`2^{2(c+1)b} ≤ pad` with the admissibility conditions of the pad lemmas.
-/

namespace TC0SubExp

open Uniform.Side CertFO Certified Lift Kernel

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtd-poly-time-pred-u"
  (statement := /-- The numbered table term of a vertex $u$ is polynomial-time. -/)]
theorem tdPredU' {w : α → NetView} {u : α → ℕ} (hw : PolyTime w) (hu : PolyTime u) :
    PolyTime fun x => tdPredU (w x) (u x) := by
  unfold tdPredU
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtd-poly-time-pred-v"
  (statement := /-- The numbered table term of a vertex $v$ is polynomial-time. -/)]
theorem tdPredV' {w : α → NetView} {v : α → ℕ} (hw : PolyTime w) (hv : PolyTime v) :
    PolyTime fun x => tdPredV (w x) (v x) := by
  unfold tdPredV
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtd-poly-time-p-f"
  (statement := /-- The producer $\mathit{PF}$ is polynomial-time. -/)]
theorem tdPF' {ad : α → AtlasData} {w : α → NetView} (ha : PolyTime ad) (hw : PolyTime w) :
    PolyTime fun x => tdPF (ad x) (w x) := by
  unfold tdPF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtd-poly-time-blk-f"
  (statement := /-- The block tables of a direction are polynomial-time. -/)]
theorem tdBlkF' {L s : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hL : PolyTime L)
    (hs : PolyTime s) (ha : PolyTime ad) (hw : PolyTime w) :
    PolyTime fun x => tdBlkF (L x) (s x) (ad x) (w x) := by
  unfold tdBlkF
  have h1 := filter (p := fun (y : α × ℕ) u =>
      decide (((wordsN (L y.1) (ad y.1).1).getD u []).getD (s y.1) 0 = y.2))
    (l := fun y => List.range (ad y.1).1.length) (by fun_prop) (by fun_prop)
  have h2 := filter (p := fun (y : α × ℕ) v =>
      decide (((wordsN (L y.1) (ad y.1).2.1).getD v []).getD (s y.1) 0 = y.2))
    (l := fun y => List.range (ad y.1).2.1.length) (by fun_prop) (by fun_prop)
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtd-poly-time-b-f"
  (statement := /-- The producer $\mathit{BF}$ is polynomial-time. -/)]
theorem tdBF' {L : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {dsF : α → List ℕ}
    (hL : PolyTime L) (ha : PolyTime ad) (hw : PolyTime w) (hd : PolyTime dsF) :
    PolyTime fun x => tdBF (L x) (ad x) (w x) (dsF x) := by
  unfold tdBF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtd-poly-time-phys-l"
  (statement := /-- The layout view of the physical blocks is polynomial-time. -/)]
theorem tdPL' {L s : α → ℕ} {w : α → NetView} {ad : α → AtlasData} (hL : PolyTime L)
    (hs : PolyTime s) (hw : PolyTime w) (ha : PolyTime ad) :
    PolyTime fun x => tdPL (L x) (s x) (w x) (ad x) := by
  unfold tdPL
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtd-poly-time-xb-f"
  (statement := /-- The producer $\mathit{XbF}$ is polynomial-time. -/)]
theorem tdXbF' {L : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {dsF : α → List ℕ}
    (hL : PolyTime L) (ha : PolyTime ad) (hw : PolyTime w) (hd : PolyTime dsF) :
    PolyTime fun x => tdXbF (L x) (ad x) (w x) (dsF x) := by
  unfold tdXbF
  fun_prop

@[fun_prop, blueprint "uni:gtd-poly-time-a-f"
  (statement := /-- The producer $\mathit{AF}$ is polynomial-time. -/)]
theorem tdAF' {pad L : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {lamsF : α → List (List (ℕ × List ℕ))} (hp : PolyTime pad) (hL : PolyTime L)
    (ha : PolyTime ad) (hw : PolyTime w) (hl : PolyTime lamsF) :
    PolyTime fun x => tdAF (pad x) (L x) (ad x) (w x) (lamsF x) := by
  unfold tdAF tdAs
  fun_prop

@[fun_prop, blueprint "uni:gtd-poly-time-rec-sgn"
  (statement := /-- The sign of a record on numbers is polynomial-time. -/)]
theorem tdRecSgn' {pad : α → ℕ} {ov : α → OView} {r : α → RecF} (hp : PolyTime pad)
    (hov : PolyTime ov) (hr : PolyTime r) :
    PolyTime fun x => tdRecSgn (pad x) (ov x) (r x) := by
  unfold tdRecSgn
  fun_prop

@[fun_prop, blueprint "uni:gtd-poly-time-sg-f"
  (statement := /-- The producer $\mathit{SgF}$ is polynomial-time. -/)]
theorem tdSgF' {pad S L : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {lamsF : α → List (List (ℕ × List ℕ))} {dsF : α → List ℕ} (hp : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (ha : PolyTime ad) (hw : PolyTime w)
    (hl : PolyTime lamsF) (hd : PolyTime dsF) :
    PolyTime fun x => tdSgF (pad x) (S x) (L x) (ad x) (w x) (lamsF x) (dsF x) := by
  unfold tdSgF tdSgs
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:gtd-poly-time-h-vars"
  (statement := /-- The numbered variables of an orbit in a block are polynomial-time. -/)]
theorem tdHVars' {L s : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {t : α → ℕ × ℕ}
    {g : α → ℕ} (hL : PolyTime L) (hs : PolyTime s) (ha : PolyTime ad) (hw : PolyTime w)
    (ht : PolyTime t) (hg : PolyTime g) :
    PolyTime fun x => tdHVars (L x) (s x) (ad x) (w x) (t x) (g x) := by
  unfold tdHVars
  exact filter (p := fun x v => decide ((tdPL (L x) (s x) (w x) (ad x)).2.getD v 0 = g x))
    (l := fun x => odVars (w x).1.length (odWires (L x) (ad x) (w x) (t x))) (by fun_prop)
    (by fun_prop)

@[fun_prop, blueprint "uni:gtd-poly-time-h-tab"
  (statement := /-- The numbered table term of a block term is polynomial-time (at most
    $\mathit{pad}^2$ entries). -/)]
theorem tdHTab' {pad L s : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {t : α → ℕ × ℕ}
    {ov : α → OView} {β : α → ℕ × List ℕ} {r : α → RecF} {g : α → ℕ} (hp : PolyTime pad)
    (hL : PolyTime L) (hs : PolyTime s) (ha : PolyTime ad) (hw : PolyTime w) (ht : PolyTime t)
    (hov : PolyTime ov) (hβ : PolyTime β) (hr : PolyTime r) (hg : PolyTime g) :
    PolyTime fun x => tdHTab (pad x) (L x) (s x) (ad x) (w x) (t x) (ov x) (β x) (r x) (g x) := by
  unfold tdHTab
  fun_prop

@[fun_prop, blueprint "uni:gtd-poly-time-h-f"
  (statement := /-- The producer $\mathit{HF}$ is polynomial-time. -/)]
theorem tdHF' {pad S L : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {lamsF : α → List (List (ℕ × List ℕ))} {dsF : α → List ℕ} (hp : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (ha : PolyTime ad) (hw : PolyTime w)
    (hl : PolyTime lamsF) (hd : PolyTime dsF) :
    PolyTime fun x => tdHF (pad x) (S x) (L x) (ad x) (w x) (lamsF x) (dsF x) := by
  unfold tdHF tdHs
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:gtd-poly-time-k-f"
  (statement := /-- The producer $\mathit{KF}$ is polynomial-time (at most $S$ records per
    index). -/)]
theorem tdKF' {pad S L : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {lamsF : α → List (List (ℕ × List ℕ))} {dsF : α → List ℕ} (hp : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (ha : PolyTime ad) (hw : PolyTime w)
    (hl : PolyTime lamsF) (hd : PolyTime dsF) :
    PolyTime fun x => tdKF (pad x) (S x) (L x) (ad x) (w x) (lamsF x) (dsF x) := by
  unfold tdKF tdKs
  fun_prop

@[fun_prop, blueprint "uni:gtd-poly-time-tb-f"
  (statement := /-- The producer $\mathit{TbF}$ is polynomial-time. -/)]
theorem tdTbF' {pad S L : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {lamsF : α → List (List (ℕ × List ℕ))} {dsF : α → List ℕ} (hp : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (ha : PolyTime ad) (hw : PolyTime w)
    (hl : PolyTime lamsF) (hd : PolyTime dsF) :
    PolyTime fun x => tdTbF (pad x) (S x) (L x) (ad x) (w x) (lamsF x) (dsF x) := by
  unfold tdTbF tdTbs
  fun_prop

@[fun_prop, blueprint "uni:gtd-poly-time-tr-f"
  (statement := /-- The producer $\mathit{TrF}$ is polynomial-time. -/)]
theorem tdTrF' {pad S L : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {lamsF : α → List (List (ℕ × List ℕ))} {dsF : α → List ℕ} (hp : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (ha : PolyTime ad) (hw : PolyTime w)
    (hl : PolyTime lamsF) (hd : PolyTime dsF) :
    PolyTime fun x => tdTrF (pad x) (S x) (L x) (ad x) (w x) (lamsF x) (dsF x) := by
  unfold tdTrF tdTrs
  fun_prop

@[fun_prop, blueprint "uni:gtd-poly-time-tuple-expr-f"
  (statement := /-- The closed form of the expression of a tuple representation, as a function of
    polynomial-time arguments, is polynomial-time. -/)]
theorem td_tupleExprF' {pad S L s : α → ℕ} {w : α → NetView} {ad : α → AtlasData}
    {BsF : α → List (List ℕ)} {lamFs : α → List (List (ℕ × List ℕ))} (hp : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (hs : PolyTime s) (hw : PolyTime w) (ha : PolyTime ad)
    (hB : PolyTime BsF) (hl : PolyTime lamFs) :
    PolyTime fun x => tupleExprF (pad x) (S x) (L x) (s x) (w x) (ad x) (BsF x) (lamFs x) :=
  PolyTime.comp tupleExprF_polyTime
    (g := fun x => (pad x, S x, L x, s x, w x, ad x, BsF x, lamFs x)) (by fun_prop)

@[fun_prop, blueprint "uni:gtd-poly-time-tt-f"
  (statement := /-- The producer $\mathit{TtF}$ is polynomial-time. -/)]
theorem tdTtF' {pad S L : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {tusF : α → List (List (List (ℕ × List ℕ)))} {tdsF : α → List ℕ} (hp : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (ha : PolyTime ad) (hw : PolyTime w)
    (ht : PolyTime tusF) (hd : PolyTime tdsF) :
    PolyTime fun x => tdTtF (pad x) (S x) (L x) (ad x) (w x) (tusF x) (tdsF x) := by
  unfold tdTtF
  fun_prop

end PolyTime

namespace Certified

/-- **The terminal certificate on first-order inputs.** -/
@[blueprint "uni:gtd-term-gen-r-poly-time-data"
  (statement := /-- \textbf{The terminal certificate on first-order inputs.} In a model with
    bounded folds and integer division: for families of networks over
    $\{0,\dots,n-1\}$-types, atlases of them, cutoffs $w_x$, enumerating lists $\mathbf l_x$ of
    the global index sets, directions $s_x$ of the tuples of length one and lists of such tuples,
    let the number of letters, the view of the network, the datum of the atlas, the cutoffs, the
    encoded indices with their directions, the encoded tuples with their directions, the pad and
    a cap $S$ be polynomial-time, with the specifications $\mathrm{NetIs}$, $\mathrm{AtlasIs}$,
    the index data in the order of $\mathrm{orbA}$, $\mathit{pad}\ge(2^{d_\omega})!$,
    $\mathit{pad}\ge2^{2^{d_\omega}}$, $\mathit{pad}\ge2^{|X_g|}$, $\mathit{pad}\ge1$, and at most
    $S$ records of every orbit and every index and families of records of every tuple. Then the
    generator of the terminal expansion renamed along $\mathrm{bitNum}$, for the adapted
    permutations, at the orbits $\mathrm{orbA}$, the records $\mathrm{orbRecsL}$ and the
    enumerations $\mathrm{recordsEnumL}$, $\mathrm{tupleRecordsEnumL}$, is polynomial-time.
    (Instance of `uni:mt2-term-gen-r-poly-time` with the producers of `OrbData.lean` and
    `TermData.lean`.) -/)]
theorem L.term.genR_polyTime_data {nU nV nE d nL : α → ℕ}
    (N : ∀ x, TC0SubExp.Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, TC0SubExp.Atlas.Atlas (N x).toBigraph (d x) (nL x))
    (cut : ∀ x, (A x).Orbit → ℕ) (lams : ∀ x, List ↥((A x).globalIndex (cut x)))
    (hlams : ∀ x, IsEnum (lams x))
    (dir : ∀ x, Tuple ↥((A x).globalIndex (cut x))
      ([] : List (Finset (Fin (nE x) ⊕ Fin (nE x)))).length → Fin (d x))
    (tus : ∀ x, List (Tuple ↥((A x).globalIndex (cut x))
      ([] : List (Finset (Fin (nE x) ⊕ Fin (nE x)))).length))
    {wv : α → NetView} {ad : α → AtlasData} {cutF : α → List ℕ}
    {lamsF : α → List (List (ℕ × List ℕ))} {dsF : α → List ℕ}
    {tusF : α → List (List (List (ℕ × List ℕ)))} {tdsF : α → List ℕ} {pad S : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (hcut : ∀ x, (orbA (N x) (A x)).map (cut x) = cutF x)
    (hlam : ∀ x, (lams x).map (fun lam => (orbA (N x) (A x)).map fun ω => encIdx (lam.1 ω)) =
      lamsF x)
    (hds : ∀ x, (lams x).map (fun lam => ((dir x (Tuple.single lam) : Fin (d x)) : ℕ)) = dsF x)
    (htus : ∀ x, (tus x).map (fun lam => (leafList 0).map fun p =>
      (orbA (N x) (A x)).map fun ω => encIdx ((lam p).1 ω)) = tusF x)
    (htds : ∀ x, (tus x).map (fun lam => ((dir x lam : Fin (d x)) : ℕ)) = tdsF x)
    (hpad : ∀ x (ω : (A x).Orbit), (2 ^ (A x).orbitDim ω).factorial ≤ pad x)
    (hpad2 : ∀ x (ω : (A x).Orbit), 2 ^ 2 ^ (A x).orbitDim ω ≤ pad x)
    (hpad' : ∀ x (s : Fin (d x)) (g : Fin (nL x)),
      2 ^ Fintype.card {y // (A x).physLayout s y = g} ≤ pad x)
    (hp1 : ∀ x, 1 ≤ pad x)
    (hSo : ∀ x (lam : ↥((A x).globalIndex (cut x))) (ω : (A x).Orbit),
      (orbitRecs (ω.signature.dirIndex (dir x (Tuple.single lam))) (lam.1 ω)).card ≤ S x)
    (hSt : ∀ x lam, ((A x).tupleRecords (dir x lam) fun p => (lam p).1).card ≤ S x)
    (hLP : PolyTime nL) (hwP : PolyTime wv) (haP : PolyTime ad) (hcP : PolyTime cutF)
    (hlP : PolyTime lamsF) (hdP : PolyTime dsF) (htP : PolyTime tusF) (htdP : PolyTime tdsF)
    (hpP : PolyTime pad) (hSP : PolyTime S) :
    PolyTime fun x => L.term.genR (bitNum (nE x)) (N x) (A x) adaptedPerm (cut x)
      (orbA (N x) (A x)) (lams x) (dir x)
      (fun lam ω => orbRecsL (ω.signature.dirIndex (dir x (Tuple.single lam))) (lam.1 ω))
      (fun lam => @Certified.enum _ (recordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2)
        (dir x (Tuple.single lam)) lam.1))
      (fun lam => @Certified.enum _ (tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2)
        (dir x lam) fun p => (lam p).1))
      (tus x) := by
  have hp1' : ∀ x (ω : (A x).Orbit), 2 ^ (A x).orbitDim ω ≤ pad x :=
    fun x ω => (Nat.self_le_factorial _).trans (hpad x ω)
  have hR : ∀ x (lam : ↥((A x).globalIndex (cut x))),
      ((A x).records (dir x (Tuple.single lam)) lam.1).card ≤ S x := fun x lam => by
    rw [← td_card_tupleRecords_single]
    exact hSt x (Tuple.single lam)
  refine L.term.genR_polyTime N A (fun _ => adaptedPerm) cut (fun x => orbA (N x) (A x))
    (fun x => isEnum_orbA (ha x).2.2.2.2) lams hlams dir
    (fun x lam ω => orbRecsL (ω.signature.dirIndex (dir x (Tuple.single lam))) (lam.1 ω))
    (fun x lam ω => isEnumOf_orbRecsL _ _)
    (fun x lam => @Certified.enum _ (recordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2)
      (dir x (Tuple.single lam)) lam.1))
    (fun x lam => @isEnum_enum _ (recordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2)
      (dir x (Tuple.single lam)) lam.1))
    (fun x lam => @Certified.enum _ (tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2)
      (dir x lam) fun p => (lam p).1)) tus
    (fun x => bitNum (nE x))
    (fun x => odEF_eq (hw x)) (fun x => odGF_eq (hw x) (ha x)) (fun x => odXF_eq (hw x) (ha x))
    (fun x => odSF_eq (hw x) (ha x) (hp1' x)) (fun x => odGSign_eq (hw x) (ha x) (hp1' x))
    (fun x => odTF_spec (hw x) (ha x) (cut x) (hcut x) (hpad x) (hpad2 x))
    (PF := fun x => tdPF (ad x) (wv x)) (hPF := ?hPF)
    (BF := fun x => tdBF (nL x) (ad x) (wv x) (dsF x)) (hBF := ?hBF)
    (XbF := fun x => tdXbF (nL x) (ad x) (wv x) (dsF x)) (hXbF := ?hXbF)
    (AF := fun x => tdAF (pad x) (nL x) (ad x) (wv x) (lamsF x)) (hAF := ?hAF)
    (SgF := fun x => tdSgF (pad x) (S x) (nL x) (ad x) (wv x) (lamsF x) (dsF x)) (hSgF := ?hSgF)
    (HF := fun x => tdHF (pad x) (S x) (nL x) (ad x) (wv x) (lamsF x) (dsF x)) (hHF := ?hHF)
    (KF := fun x => tdKF (pad x) (S x) (nL x) (ad x) (wv x) (lamsF x) (dsF x)) (hKF := ?hKF)
    (TbF := fun x => tdTbF (pad x) (S x) (nL x) (ad x) (wv x) (lamsF x) (dsF x)) (hTbF := ?hTbF)
    (TrF := fun x => tdTrF (pad x) (S x) (nL x) (ad x) (wv x) (lamsF x) (dsF x)) (hTrF := ?hTrF)
    (TtF := fun x => tdTtF (pad x) (S x) (nL x) (ad x) (wv x) (tusF x) (tdsF x)) (hTtF := ?hTtF)
    (heP := by fun_prop) (hGP := by fun_prop) (hXP := by fun_prop) (hSP := by fun_prop)
    (hgP := by fun_prop) (hTP := by fun_prop) (hPP := by fun_prop) (hBP := by fun_prop)
    (hXbP := by fun_prop) (hAP := by fun_prop) (hSgP := by fun_prop) (hHP := by fun_prop)
    (hℓ := hLP) (hKP := by fun_prop) (hTbP := by fun_prop) (hTrP := by fun_prop)
    (hTtP := by fun_prop)
  case hPF => exact fun x => tdPF_eq (hw x) (ha x)
  case hBF =>
    intro x
    rw [List.map_map, tdBF, ← hds x, List.map_map]
    exact List.map_congr_left fun lam _ => tdBlkF_eq (hw x) (ha x) _
  case hXbF =>
    intro x
    rw [tdXbF, ← hds x, List.map_map]
    exact List.map_congr_left fun lam _ => tdXb_eq (hw x) (ha x) _
  case hAF =>
    intro x
    rw [List.map_map, tdAF, ← hlam x, List.map_map]
    exact List.map_congr_left fun lam _ => tdAs_eq (hw x) (ha x) lam.1 (hpad x) (hpad2 x)
  case hSgF =>
    intro x
    simp only [tdSgF]
    exact td_map_eq_zip
      (a := fun lam => (orbA (N x) (A x)).map fun ω => encIdx (lam.1 ω))
      (b := fun lam => ((dir x (Tuple.single lam) : Fin (d x)) : ℕ))
      (G := fun q => tdSgs (pad x) (S x) (nL x) q.2 (ad x) (wv x) q.1)
      (fun lam => tdSgs_eq (hw x) (ha x) (dir x (Tuple.single lam)) lam.1 (hpad x) (hpad2 x)
      (hSo x lam)) (hlam x) (hds x)
  case hHF =>
    intro x
    simp only [tdHF]
    rw [List.map_map]
    exact td_map_eq_zip
      (a := fun lam => (orbA (N x) (A x)).map fun ω => encIdx (lam.1 ω))
      (b := fun lam => ((dir x (Tuple.single lam) : Fin (d x)) : ℕ))
      (G := fun q => tdHs (pad x) (S x) (nL x) q.2 (ad x) (wv x) q.1)
      (fun lam => tdHs_eq (hw x) (ha x) (dir x (Tuple.single lam)) lam.1 (hpad x) (hpad2 x)
      (hSo x lam)) (hlam x) (hds x)
  case hKF =>
    intro x
    simp only [tdKF]
    exact td_map_eq_zip
      (a := fun lam => (orbA (N x) (A x)).map fun ω => encIdx (lam.1 ω))
      (b := fun lam => ((dir x (Tuple.single lam) : Fin (d x)) : ℕ))
      (G := fun q => tdKs (pad x) (S x) (nL x) q.2 (ad x) (wv x) q.1)
      (fun lam => tdKs_eq (hw x) (ha x) (dir x (Tuple.single lam)) lam.1 (hpad x) (hpad2 x)
      (hSo x lam) (hR x lam)) (hlam x) (hds x)
  case hTbF =>
    intro x
    simp only [tdTbF]
    rw [List.map_map]
    have h := fun lam : ↥((A x).globalIndex (cut x)) => tdTbs_eq (S := S x) (hw x) (ha x)
      (dir x (Tuple.single lam)) lam.1 (hpad x) (hpad2 x)
      (hpad' x (dir x (Tuple.single lam))) (hR x lam)
    refine td_map_eq_zip (fun lam => ?_) (hlam x) (hds x)
    exact h lam
  case hTrF =>
    intro x
    simp only [tdTrF]
    rw [List.map_map]
    exact td_map_eq_zip
      (a := fun lam => (orbA (N x) (A x)).map fun ω => encIdx (lam.1 ω))
      (b := fun lam => ((dir x (Tuple.single lam) : Fin (d x)) : ℕ))
      (G := fun q => tdTrs (pad x) (S x) (nL x) q.2 (ad x) (wv x) q.1)
      (fun lam => tdTrs_eq (hw x) (ha x) (dir x (Tuple.single lam)) lam.1 (hpad x) (hpad2 x)
      (hpad' x (dir x (Tuple.single lam))) (hp1 x)
      (hSt x (Tuple.single lam))) (hlam x) (hds x)
  case hTtF =>
    intro x
    simp only [tdTtF]
    rw [List.map_map, List.map_map]
    exact td_map_eq_zip
      (a := fun lam => (leafList 0).map fun p => (orbA (N x) (A x)).map fun ω =>
        encIdx ((lam p).1 ω))
      (b := fun lam => ((dir x lam : Fin (d x)) : ℕ))
      (G := fun q => tupleExprF (pad x) (S x) (nL x) q.2 (wv x) (ad x) [] q.1)
      (fun lam => tdTt_eq (hw x) (ha x) (dir x lam) (fun p => (lam p).1) (hpad x) (hpad2 x)
      (hpad' x (dir x lam)) (hp1 x) (hSt x lam)) (htus x) (htds x)

/-- **The terminal certificate on first-order inputs, with the pad of the network level.** -/
@[blueprint "uni:gtd-term-gen-r-poly-time-block"
  (statement := /-- \textbf{The terminal certificate with the pad of the network level.} The
    same as `uni:gtd-term-gen-r-poly-time-data` for atlases with words in $[2^{\ell_x}]^{d_x}$
    of networks with $M_x$ wires that are bounded with the constant $c_x$, where the pad
    hypotheses are replaced by: $(M_x,\ell_x,d_x,r_x)$ admissible, $2M_x\le r_xb_x$ and
    $\mathit{pad}(x)\ge(2^{b_x})^{2(c_x+1)}$ (`uni:god-pad-of-block`,
    `uni:ct-pad-terminal-of-block`). -/)]
theorem L.term.genR_polyTime_block {nU nV nE d ℓ M r b c : α → ℕ}
    (N : ∀ x, TC0SubExp.Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, TC0SubExp.Atlas.Atlas (N x).toBigraph (d x) (2 ^ ℓ x))
    (cut : ∀ x, (A x).Orbit → ℕ) (lams : ∀ x, List ↥((A x).globalIndex (cut x)))
    (hlams : ∀ x, IsEnum (lams x))
    (dir : ∀ x, Tuple ↥((A x).globalIndex (cut x))
      ([] : List (Finset (Fin (nE x) ⊕ Fin (nE x)))).length → Fin (d x))
    (tus : ∀ x, List (Tuple ↥((A x).globalIndex (cut x))
      ([] : List (Finset (Fin (nE x) ⊕ Fin (nE x)))).length))
    {wv : α → NetView} {ad : α → AtlasData} {cutF : α → List ℕ}
    {lamsF : α → List (List (ℕ × List ℕ))} {dsF : α → List ℕ}
    {tusF : α → List (List (List (ℕ × List ℕ)))} {tdsF : α → List ℕ} {pad S : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (hcut : ∀ x, (orbA (N x) (A x)).map (cut x) = cutF x)
    (hlam : ∀ x, (lams x).map (fun lam => (orbA (N x) (A x)).map fun ω => encIdx (lam.1 ω)) =
      lamsF x)
    (hds : ∀ x, (lams x).map (fun lam => ((dir x (Tuple.single lam) : Fin (d x)) : ℕ)) = dsF x)
    (htus : ∀ x, (tus x).map (fun lam => (leafList 0).map fun p =>
      (orbA (N x) (A x)).map fun ω => encIdx ((lam p).1 ω)) = tusF x)
    (htds : ∀ x, (tus x).map (fun lam => ((dir x lam : Fin (d x)) : ℕ)) = tdsF x)
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d x) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hSo : ∀ x (lam : ↥((A x).globalIndex (cut x))) (ω : (A x).Orbit),
      (orbitRecs (ω.signature.dirIndex (dir x (Tuple.single lam))) (lam.1 ω)).card ≤ S x)
    (hSt : ∀ x lam, ((A x).tupleRecords (dir x lam) fun p => (lam p).1).card ≤ S x)
    (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv) (haP : PolyTime ad)
    (hcP : PolyTime cutF) (hlP : PolyTime lamsF) (hdP : PolyTime dsF) (htP : PolyTime tusF)
    (htdP : PolyTime tdsF) (hpP : PolyTime pad) (hSP : PolyTime S) :
    PolyTime fun x => L.term.genR (bitNum (nE x)) (N x) (A x) adaptedPerm (cut x)
      (orbA (N x) (A x)) (lams x) (dir x)
      (fun lam ω => orbRecsL (ω.signature.dirIndex (dir x (Tuple.single lam))) (lam.1 ω))
      (fun lam => @Certified.enum _ (recordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2)
        (dir x (Tuple.single lam)) lam.1))
      (fun lam => @Certified.enum _ (tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2)
        (dir x lam) fun p => (lam p).1))
      (tus x) :=
  L.term.genR_polyTime_data (nL := fun x => 2 ^ ℓ x) N A cut lams hlams dir tus hw ha hcut hlam
    hds htus htds (fun x => (orbPad_of_block (hadm x) (hb x) (A x) (hpad x)).1)
    (fun x => (orbPad_of_block (hadm x) (hb x) (A x) (hpad x)).2)
    (fun x s => (pad_terminal_of_block (hadm x) (hb x) (A x)
      (by rw [Fintype.card_fin]; exact hM x) (hA x) s (hpad x)).2)
    (fun x => le_trans Nat.one_le_two_pow (hpad x)) hSo hSt hLP hwP haP hcP hlP hdP htP htdP
    hpP hSP

end Certified

end Cert

end TC0SubExp
