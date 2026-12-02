import TC0SubExp.Uniform.Side.OrbData
import TC0SubExp.Uniform.Side.TupleCert2

/-!
# Certificates of the orbit data, and the orbit certificate on first-order inputs

The first-order functions of `OrbData.lean` are polynomial-time in the classes
`[PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]`, on every input and every pad
(every exponential quantity is capped by the pad or its square: `min pad (2 ^ D)`,
`min (pad * pad) (2 ^ |X|)`, `capProd (pad * pad)`).

**The end form** (`L.orb.genR_polyTime_data`): the generator of the orbit-labelled decomposition
of the atlas of a network over `Fin` types, renamed along `bitNum`, at the orbits `orbA` and an
enumerating list of the global index set, is a polynomial-time function of the first-order
inputs (number of letters, view of the network, datum of the atlas, cutoffs and encoded global
indices, pad) under the specifications `NetIs`, `AtlasIs`, the equations that say what the index
data encode, and the pad hypotheses `(2^{d_ω})! ≤ pad`, `2^{2^{d_ω}} ≤ pad` (both given by
`orbPad_of_block` from `2^{2(c+1)b} ≤ pad`). Every equation hypothesis of
`L.orb.genR_polyTime` is discharged by `OrbData.lean`.
-/

namespace TC0SubExp

open Uniform.Side CertFO Certified

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-orbs"
  (statement := /-- The orbits on numbers are polynomial-time. -/)]
theorem odOrbs' {nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hL : PolyTime nL)
    (ha : PolyTime ad) (hw : PolyTime w) : PolyTime fun x => odOrbs (nL x) (ad x) (w x) := by
  unfold odOrbs
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-wires"
  (statement := /-- The wires of an orbit on numbers are polynomial-time. -/)]
theorem odWires' {nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {t : α → ℕ × ℕ}
    (hL : PolyTime nL) (ha : PolyTime ad) (hw : PolyTime w) (ht : PolyTime t) :
    PolyTime fun x => odWires (nL x) (ad x) (w x) (t x) := by
  unfold odWires
  exact filter (p := fun x e =>
      decide (sigF (wordsN (nL x) (ad x).1) (wordsN (nL x) (ad x).2.1) (w x) e =
        sigF (wordsN (nL x) (ad x).1) (wordsN (nL x) (ad x).2.1) (w x) (t x).1) &&
      decide ((ad x).2.2.1.getD e 0 = (t x).2))
    (l := fun x => List.range (w x).1.length) (by fun_prop) (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-dim"
  (statement := /-- The dimension of an orbit on numbers is polynomial-time. -/)]
theorem odDim' {nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {t : α → ℕ × ℕ}
    (hL : PolyTime nL) (ha : PolyTime ad) (hw : PolyTime w) (ht : PolyTime t) :
    PolyTime fun x => odDim (nL x) (ad x) (w x) (t x) := by
  unfold odDim
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-cells"
  (statement := /-- The wires of the cells of an orbit on numbers are polynomial-time (at most
    $\mathit{pad}$ cells). -/)]
theorem odCells' {pad nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {col : α → Bool}
    {t : α → ℕ × ℕ} (hp : PolyTime pad) (hL : PolyTime nL) (ha : PolyTime ad)
    (hw : PolyTime w) (hc : PolyTime col) (ht : PolyTime t) :
    PolyTime fun x => odCells (pad x) (nL x) (ad x) (w x) (col x) (t x) := by
  unfold odCells
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-vars"
  (statement := /-- The numbered variables of an orbit are polynomial-time. -/)]
theorem odVars' {nE : α → ℕ} {ws : α → List ℕ} (hn : PolyTime nE) (hws : PolyTime ws) :
    PolyTime fun x => odVars (nE x) (ws x) := by
  unfold odVars
  fun_prop

@[fun_prop, blueprint "uni:god-poly-time-val"
  (statement := /-- The tagged coefficient by lookups is polynomial-time. -/)]
theorem odVal' {nE pad D : α → ℕ} {rW cW : α → List (List ℕ)} {β : α → ℕ × List ℕ}
    {ξf : α → List Bool} (hn : PolyTime nE) (hp : PolyTime pad) (hD : PolyTime D)
    (hr : PolyTime rW) (hc : PolyTime cW) (hβ : PolyTime β) (hξ : PolyTime ξf) :
    PolyTime fun x => odVal (nE x) (pad x) (D x) (rW x) (cW x) (β x) (ξf x) := by
  unfold odVal
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-tab-of"
  (statement := /-- The table of a polynomial-time function of full assignments is
    polynomial-time (at most $\mathit{cap}$ entries). -/)]
theorem odTabOf' {n cap : α → ℕ} {X : α → List ℕ} {f : α → List Bool → ℤ} (hn : PolyTime n)
    (hc : PolyTime cap) (hX : PolyTime X) (hf : PolyTime fun q : α × List Bool => f q.1 q.2) :
    PolyTime fun x => odTabOf (n x) (cap x) (X x) (f x) := by
  unfold odTabOf
  fun_prop

@[fun_prop, blueprint "uni:god-poly-time-tab"
  (statement := /-- The table of a tagged coefficient of an orbit on numbers is
    polynomial-time. -/)]
theorem odTab' {pad nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {t : α → ℕ × ℕ}
    {β : α → ℕ × List ℕ} (hp : PolyTime pad) (hL : PolyTime nL) (ha : PolyTime ad)
    (hw : PolyTime w) (ht : PolyTime t) (hβ : PolyTime β) :
    PolyTime fun x => odTab (pad x) (nL x) (ad x) (w x) (t x) (β x) := by
  unfold odTab
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:god-poly-time-idx"
  (statement := /-- The index list of an orbit on numbers is polynomial-time (a product capped
    at $\mathit{pad}^2$ entries). -/)]
theorem odIdx' {pad D W : α → ℕ} (hp : PolyTime pad) (hD : PolyTime D) (hW : PolyTime W) :
    PolyTime fun x => odIdx (pad x) (D x) (W x) := by
  unfold odIdx
  exact filter (p := fun _ (β : ℕ × List ℕ) => decide (β.2.sum ≤ β.1)) (by fun_prop)
    (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-e-f"
  (statement := /-- The producer $\mathit{eF}$ is polynomial-time. -/)]
theorem odEF' {w : α → NetView} (hw : PolyTime w) : PolyTime fun x => odEF (w x) := by
  unfold odEF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-g-f"
  (statement := /-- The producer $\mathit{GF}$ is polynomial-time. -/)]
theorem odGF' {nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hL : PolyTime nL)
    (ha : PolyTime ad) (hw : PolyTime w) : PolyTime fun x => odGF (nL x) (ad x) (w x) := by
  unfold odGF
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:god-poly-time-x-f"
  (statement := /-- The producer $\mathit{XF}$ is polynomial-time. -/)]
theorem odXF' {nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hL : PolyTime nL)
    (ha : PolyTime ad) (hw : PolyTime w) : PolyTime fun x => odXF (nL x) (ad x) (w x) := by
  unfold odXF
  fun_prop

@[fun_prop, blueprint "uni:god-poly-time-s-f"
  (statement := /-- The producer $\mathit{SF}$ is polynomial-time. -/)]
theorem odSF' {pad nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hp : PolyTime pad)
    (hL : PolyTime nL) (ha : PolyTime ad) (hw : PolyTime w) :
    PolyTime fun x => odSF (pad x) (nL x) (ad x) (w x) := by
  unfold odSF
  fun_prop

@[fun_prop, blueprint "uni:god-poly-time-g-sign"
  (statement := /-- The producer $\mathit{gF}$ is polynomial-time. -/)]
theorem odGSign' {pad nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hp : PolyTime pad)
    (hL : PolyTime nL) (ha : PolyTime ad) (hw : PolyTime w) :
    PolyTime fun x => odGSign (pad x) (nL x) (ad x) (w x) := by
  unfold odGSign
  exact intProd (by fun_prop)

@[fun_prop, blueprint "uni:god-poly-time-t-f"
  (statement := /-- The producer $\mathit{TF}$ is polynomial-time. -/)]
theorem odTF' {pad nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView} {cutF : α → List ℕ}
    (hp : PolyTime pad) (hL : PolyTime nL) (ha : PolyTime ad) (hw : PolyTime w)
    (hc : PolyTime cutF) : PolyTime fun x => odTF (pad x) (nL x) (ad x) (w x) (cutF x) := by
  unfold odTF
  fun_prop

@[fun_prop, blueprint "uni:god-poly-time-ts-f"
  (statement := /-- The producer $\mathit{tsF}$ is polynomial-time. -/)]
theorem odTsF' {pad nL : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {lamsF : α → List (List (ℕ × List ℕ))} (hp : PolyTime pad) (hL : PolyTime nL)
    (ha : PolyTime ad) (hw : PolyTime w) (hl : PolyTime lamsF) :
    PolyTime fun x => odTsF (pad x) (nL x) (ad x) (w x) (lamsF x) := by
  unfold odTsF
  fun_prop

end PolyTime

namespace Certified

/-- **The orbit certificate on first-order inputs.** -/
@[blueprint "uni:god-orb-gen-r-poly-time-data"
  (statement := /-- \textbf{The orbit certificate on first-order inputs.} In a model with bounded
    folds and integer division: for families of networks over $\{0,\dots,n-1\}$-types and of
    atlases of them with cutoffs $w_x$ and enumerating lists $\mathbf l_x$ of the global index
    sets, let the number of letters, the view of the network, the datum of the atlas, the list of
    the cutoffs, the list of the encoded global indices and the pad be polynomial-time, with the
    specifications $\mathrm{NetIs}$, $\mathrm{AtlasIs}$, the cutoffs and indices in the order of
    $\mathrm{orbA}$, and $\mathit{pad}\ge(2^{d_\omega})!$, $\mathit{pad}\ge2^{2^{d_\omega}}$ for
    every orbit. Then the generator of the orbit-labelled decomposition renamed along
    $\mathrm{bitNum}$, at the orbits $\mathrm{orbA}$ and the list $\mathbf l_x$, is
    polynomial-time. (Instance of `uni:mt-orb-gen-r-poly-time` with the producers of
    `OrbData.lean`.) -/)]
theorem L.orb.genR_polyTime_data {nU nV nE d nL : α → ℕ}
    (N : ∀ x, TC0SubExp.Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, TC0SubExp.Atlas.Atlas (N x).toBigraph (d x) (nL x))
    (cut : ∀ x, (A x).Orbit → ℕ) (lams : ∀ x, List (A x).Index)
    (hlams : ∀ x, IsEnumOf ((A x).globalIndex (cut x)) (lams x))
    {wv : α → NetView} {ad : α → AtlasData} {cutF : α → List ℕ}
    {lamsF : α → List (List (ℕ × List ℕ))} {pad : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (hcut : ∀ x, (orbA (N x) (A x)).map (cut x) = cutF x)
    (hlam : ∀ x, (lams x).map (fun lam => (orbA (N x) (A x)).map fun ω => encIdx (lam ω)) =
      lamsF x)
    (hpad : ∀ x (ω : (A x).Orbit), (2 ^ (A x).orbitDim ω).factorial ≤ pad x)
    (hpad2 : ∀ x (ω : (A x).Orbit), 2 ^ 2 ^ (A x).orbitDim ω ≤ pad x)
    (hLP : PolyTime nL) (hwP : PolyTime wv) (haP : PolyTime ad) (hcP : PolyTime cutF)
    (hlP : PolyTime lamsF) (hpP : PolyTime pad) :
    PolyTime fun x => L.orb.genR (bitNum (nE x)) (A x) (cut x) (orbA (N x) (A x)) (lams x) := by
  have hp1 : ∀ x (ω : (A x).Orbit), 2 ^ (A x).orbitDim ω ≤ pad x :=
    fun x ω => (Nat.self_le_factorial _).trans (hpad x ω)
  exact L.orb.genR_polyTime A cut (fun x => orbA (N x) (A x))
    (fun x => isEnum_orbA (ha x).2.2.2.2) lams hlams (fun x => bitNum (nE x))
    (fun x => odEF_eq (hw x)) (fun x => odGF_eq (hw x) (ha x)) (fun x => odXF_eq (hw x) (ha x))
    (fun x => odSF_eq (hw x) (ha x) (hp1 x)) (fun x => (odGSign_eq (hw x) (ha x) (hp1 x)))
    (fun x => odTF_spec (hw x) (ha x) (cut x) (hcut x) (hpad x) (hpad2 x))
    (fun x => odTsF_eq (hw x) (ha x) (lams x) (hlam x) (hpad x) (hpad2 x))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- **The orbit certificate on first-order inputs, with the pad of the network level.** -/
@[blueprint "uni:god-orb-gen-r-poly-time-block"
  (statement := /-- \textbf{The orbit certificate with the pad of the network level.} The same
    as `uni:god-orb-gen-r-poly-time-data` for atlases with words in $[2^{\ell_x}]^{d_x}$, where
    the two pad hypotheses are replaced by: $(M_x,\ell_x,d_x,r_x)$ admissible, $2M_x\le r_xb_x$
    and $\mathit{pad}(x)\ge(2^{b_x})^{2(c_x+1)}$ (`uni:god-pad-of-block`). -/)]
theorem L.orb.genR_polyTime_block {nU nV nE d ℓ M r b c : α → ℕ}
    (N : ∀ x, TC0SubExp.Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, TC0SubExp.Atlas.Atlas (N x).toBigraph (d x) (2 ^ ℓ x))
    (cut : ∀ x, (A x).Orbit → ℕ) (lams : ∀ x, List (A x).Index)
    (hlams : ∀ x, IsEnumOf ((A x).globalIndex (cut x)) (lams x))
    {wv : α → NetView} {ad : α → AtlasData} {cutF : α → List ℕ}
    {lamsF : α → List (List (ℕ × List ℕ))} {pad : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (hcut : ∀ x, (orbA (N x) (A x)).map (cut x) = cutF x)
    (hlam : ∀ x, (lams x).map (fun lam => (orbA (N x) (A x)).map fun ω => encIdx (lam ω)) =
      lamsF x)
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d x) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv) (haP : PolyTime ad)
    (hcP : PolyTime cutF) (hlP : PolyTime lamsF) (hpP : PolyTime pad) :
    PolyTime fun x => L.orb.genR (bitNum (nE x)) (A x) (cut x) (orbA (N x) (A x)) (lams x) :=
  L.orb.genR_polyTime_data (nL := fun x => 2 ^ ℓ x) N A cut lams hlams hw ha hcut hlam
    (fun x => (orbPad_of_block (hadm x) (hb x) (A x) (hpad x)).1)
    (fun x => (orbPad_of_block (hadm x) (hb x) (A x) (hpad x)).2) hLP hwP haP hcP hlP hpP

end Certified

end Cert

end TC0SubExp
