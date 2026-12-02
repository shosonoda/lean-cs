import TC0SubExp.Uniform.Side.TupleView3
import TC0SubExp.Uniform.Cert.TerminalOrbCert

/-!
# The first-order data of the orbit-labelled decomposition

The certificate `L.orb.genR_polyTime` (`Uniform/Cert/TerminalOrbCert.lean`) takes the data of an
atlas as first-order functions with equations: the renamed endpoint pairs of the wires (`eF`) and
of the wires of every orbit (`GF`), the renamed variables of the orbits (`XF`), the signs (`SF`,
`gF`), the tables of the tagged coefficients of the orbits (`TF`) and the images of the terms of
the right side (`tsF`). This module computes all of them from the view `w` of a network over
`Fin` types, the datum `ad` of an atlas (`atlasL`), the number `L` of letters, a pad, and the
index data (the cutoffs of the orbits and the encoded global indices), along the numbering
`bitNum` of the endpoint bits, and proves each equation from the specifications `NetIs`,
`AtlasIs` and the pad.

* The orbits on numbers are `orbF` (`TupleView2.lean`); `forall₂_orbF` relates them entry by
  entry to the orbits `orbA` of the atlas (`OrbIs`: the representative wire and the copy).
* The wires of an orbit on numbers `odWires` (`odWires_eq`), its dimension `odDim`, the wires of
  its cells `odCells` (`mem_odCells`): no direction is needed (unlike `ovsF`).
* The value of a tagged coefficient at a full assignment `odVal` (lookups in `detTableL`), and
  its table on the variables of the orbit `odTab` (`odTab_spec`), with
  $\min(\mathit{pad}^2,2^{|X_\omega|})$ entries.
* The index list of an orbit `odIdx` (a capped product, `odIdx_eq`).
* The producers `odEF`, `odGF`, `odXF`, `odSF`, `odGSign`, `odTF`, `odTsF` and their equations.

Pad: `(2^{d_ω})! ≤ pad` (the tagged tables, `detTableL_eq`) and `2^{2^{d_ω}} ≤ pad` (the tables
on `X_ω` and the index lists, with the cap `pad * pad`). Both follow from
`2^{2(c+1)b} ≤ pad` at the network level (`pad_terminal_of_block`, `pad_records_of_block`).
-/

namespace TC0SubExp.Uniform.Side

open Kernel Finset
open TC0SubExp.Atlas Atlas CertFO Certified

/-! ## Lists -/

section Lists

@[blueprint "uni:god-map-eq-of-forall2"
  (statement := /-- If two lists are related entry by entry and the relation identifies the
    values of two functions, their images are equal. -/)]
theorem od_map_eq_of_forall₂ {β γ δ : Type*} {R : β → γ → Prop} {f : β → δ} {g : γ → δ} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ → (∀ a b, R a b → f a = g b) →
      l₁.map f = l₂.map g
  | _, _, .nil, _ => rfl
  | _, _, .cons h hs, hfg => by
    rw [List.map_cons, List.map_cons, hfg _ _ h, od_map_eq_of_forall₂ hs hfg]

@[blueprint "uni:god-map-eq-zip-of-forall2"
  (statement := /-- The same with a datum $g(a)$ attached to the first list and read in the zip
    of the second list with the list of the data. -/)]
theorem od_map_eq_zip_of_forall₂ {β γ δ ε : Type*} {R : β → γ → Prop} {f : β → δ}
    {g : β → ε} {h : γ × ε → δ} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ → (∀ a b, R a b → f a = h (b, g a)) →
      l₁.map f = (l₂.zip (l₁.map g)).map h
  | _, _, .nil, _ => rfl
  | _, _, .cons hr hs, hfg => by
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons, hfg _ _ hr,
      od_map_eq_zip_of_forall₂ hs hfg]

@[blueprint "uni:god-get-d-fill-asg"
  (statement := /-- The full assignment $\mathrm{fillAsg}(n,\theta(\mathbf x),\sigma(\mathbf x))$
    has the value $\sigma(x)$ at the place $\theta(x)<n$ of a variable $x$ of $\mathbf x$, if
    $\theta$ is injective on $\mathbf x$. -/)]
theorem getD_fillAsg {Y : Type*} (θ : Y → ℕ) {xs : List Y} (hxs : (xs.map θ).Nodup)
    (σ : Y → Bool) {n : ℕ} {x : Y} (hx : x ∈ xs) (hn : θ x < n) :
    (fillAsg n (xs.map θ) (xs.map σ)).getD (θ x) false = σ x := by
  rw [fillAsg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn,
    Option.map_some, Option.getD_some, List.zip_map', List.any_map, Bool.eq_iff_iff,
    List.any_eq_true]
  constructor
  · rintro ⟨y, hy, h⟩
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at h
    have := List.inj_on_of_nodup_map hxs hy hx h.1
    rw [← this]
    exact h.2
  · intro h
    exact ⟨x, hx, by simp [h]⟩

@[blueprint "uni:god-tab-f"
  (statement := /-- The table of a function $f$ of full assignments of $n$ variables on the
    assignments of a list $\mathbf v$ of variables (the others $0$), in the order of the
    enumeration of the assignments: $\min(\mathit{cap},2^{|\mathbf v|})$ entries. -/)]
def odTabOf (n cap : ℕ) (X : List ℕ) (f : List Bool → ℤ) : List ℤ :=
  (List.range (min cap (2 ^ X.length))).map fun m => f (fillAsg n X (Cert.asgIdx X.length m))

@[blueprint "uni:god-tab-of-spec"
  (statement := /-- \textbf{Tables of functions of full assignments.} Let $\theta$ be injective on
    a list $\mathbf x$ of variables with values below $n$, $2^{|\mathbf x|}\le\mathit{cap}$, and
    let $f$ compute $G$ on every full assignment that agrees with $\sigma$ on $\mathbf x$. Then
    the table of $f$ on $\theta(\mathbf x)$ has $2^{|\mathbf x|}$ entries and its table function
    at $\sigma(\mathbf x)$ is $G(\sigma)$. -/)]
theorem odTabOf_spec {Y : Type*} (θ : Y → ℕ) {xs : List Y} (hxs : (xs.map θ).Nodup) {n : ℕ}
    (hn : ∀ x ∈ xs, θ x < n) {cap : ℕ} (hcap : 2 ^ xs.length ≤ cap) (f : List Bool → ℤ)
    (G : (Y → Bool) → ℤ)
    (hfG : ∀ ξf σ, (∀ x ∈ xs, ξf.getD (θ x) false = σ x) → f ξf = G σ) :
    (odTabOf n cap (xs.map θ) f).length = 2 ^ xs.length ∧
      ∀ σ, G σ = tabFun xs.length (odTabOf n cap (xs.map θ) f) (xs.map σ) := by
  have hv : odTabOf n cap (xs.map θ) f = (Cert.assignments xs.length).map
      fun b => f (fillAsg n (xs.map θ) b) := by
    rw [odTabOf, List.length_map, min_eq_right hcap, Cert.assignments_eq_map, List.map_map]
    rfl
  refine ⟨by rw [hv, List.length_map, Cert.EncSize.length_assignments], fun σ => ?_⟩
  rw [hv, tabFun_tabulate' _ (List.length_map _)]
  exact (hfG _ _ fun x hx => getD_fillAsg θ hxs σ hx (hn x hx)).symm

end Lists

/-! ## The orbits and their wires on numbers -/

section Orbits

variable {nU nV nE d L : ℕ}

@[blueprint "uni:god-orb-is"
  (statement := /-- The pair $t=(e,i)$ of numbers \emph{is} the orbit $\omega$: $e$ is a wire
    whose signature is the signature of $\omega$, and $i$ is the copy index of $\omega$. -/)]
def OrbIs (N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE))
    (A : TC0SubExp.Atlas.Atlas N.toBigraph d L) (ω : A.Orbit) (t : ℕ × ℕ) : Prop :=
  ∃ e : Fin nE, (e : ℕ) = t.1 ∧ sigA N A e = ω.signature ∧ ω.copy = t.2

@[blueprint "uni:god-orbs"
  (statement := /-- The orbits on numbers from the view of the network and the datum of the
    atlas. -/)]
def odOrbs (L : ℕ) (ad : AtlasData) (w : NetView) : List (ℕ × ℕ) :=
  orbF (wordsN L ad.1) (wordsN L ad.2.1) w ad.2.2.2

@[blueprint "uni:god-forall2-orbs"
  (statement := /-- \textbf{The orbits on numbers are the orbits of the atlas}, entry by entry
    in the order of $\mathrm{orbA}$, for a network over $\{0,\dots,n-1\}$-types with its view and
    the datum of an atlas. -/)]
theorem forall₂_odOrbs {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)}
    {A : TC0SubExp.Atlas.Atlas N.toBigraph d L} {w : NetView} (hw : NetIs N w)
    {ad : AtlasData} (ha : AtlasIs N A ad) :
    List.Forall₂ (OrbIs N A) (orbA N A) (odOrbs L ad w) := by
  rw [odOrbs, orbF, repF_eq hw ha.wordsU ha.wordsV, List.flatMap_map, orbA]
  refine forall₂_flatMap fun e _ => ?_
  have hc : ad.2.2.2.getD e 0 = A.copies (sigA N A e) := by
    rw [ha.2.2.2.1, getD_map_finRange _ _ e.2]
  rw [hc, ← map_finRange_val, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  intro i _
  exact ⟨e, rfl, rfl, rfl⟩

@[blueprint "uni:god-wires"
  (statement := /-- The wires of the orbit $t=(e,i)$ on numbers: the wires $e'$ with the
    signature of $e$ and the slot $i$, in increasing order. -/)]
def odWires (L : ℕ) (ad : AtlasData) (w : NetView) (t : ℕ × ℕ) : List ℕ :=
  (List.range w.1.length).filter fun e =>
    decide (sigF (wordsN L ad.1) (wordsN L ad.2.1) w e =
      sigF (wordsN L ad.1) (wordsN L ad.2.1) w t.1) && decide (ad.2.2.1.getD e 0 = t.2)

@[blueprint "uni:god-dim"
  (statement := /-- The dimension of the orbit $t=(e,i)$ on numbers: the number of active
    directions of the signature of $e$. -/)]
def odDim (L : ℕ) (ad : AtlasData) (w : NetView) (t : ℕ × ℕ) : ℕ :=
  (actF (sigF (wordsN L ad.1) (wordsN L ad.2.1) w t.1)).length

@[blueprint "uni:god-cells"
  (statement := /-- The wires of the cells of the orbit $t$ at the positions
    $p_0,p_1,\dots$ ($\min(\mathit{pad},2^D)$ of them), by their source words (rows) or by their
    target words (columns). -/)]
def odCells (pad L : ℕ) (ad : AtlasData) (w : NetView) (col : Bool) (t : ℕ × ℕ) :
    List (List ℕ) :=
  (List.range (min pad (2 ^ odDim L ad w t))).map
    (cellWires (wordsN L ad.1) (wordsN L ad.2.1) w ad.2.2.1 col t)

@[blueprint "uni:god-vars"
  (statement := /-- The numbered variables of an orbit with the wires $\mathbf e$: the bits
    $x_e\mapsto e$, then the bits $y_e\mapsto n_E+e$. -/)]
def odVars (nE : ℕ) (ws : List ℕ) : List ℕ := ws ++ ws.map (nE + ·)

variable {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)}
  {A : TC0SubExp.Atlas.Atlas N.toBigraph d L} {w : NetView} {ad : AtlasData}

@[blueprint "uni:god-wires-eq"
  (statement := /-- On the data, the wires of an orbit on numbers are the wires of the orbit. -/)]
theorem odWires_eq (hw : NetIs N w) (ha : AtlasIs N A ad) {ω : A.Orbit} {t : ℕ × ℕ}
    (ht : OrbIs N A ω t) : odWires L ad w t = (A.orbitWires ω).map Fin.val := by
  obtain ⟨e₀, he₀, hs, hc⟩ := ht
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [odWires, hn, ← map_val_finRange, List.filter_map, Atlas.orbitWires, enum_fin]
  refine congrArg _ (List.filter_congr fun e _ => ?_)
  rw [Function.comp_apply, ← he₀, sigF_eq hw ha.wordsU ha.wordsV,
    sigF_eq hw ha.wordsU ha.wordsV, ha.2.2.1, getD_map_finRange _ _ e.2, Bool.eq_iff_iff,
    Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, hs, ← hc]
  constructor
  · rintro ⟨h1, h2⟩
    exact Atlas.Orbit.ext (sigEnc_inj h1) h2
  · intro h
    exact ⟨congrArg sigEnc (congrArg Atlas.Orbit.signature h),
      congrArg Atlas.Orbit.copy h⟩

@[blueprint "uni:god-dim-eq"
  (statement := /-- On the data, the dimension of an orbit on numbers is $d_\omega$. -/)]
theorem odDim_eq (hw : NetIs N w) (ha : AtlasIs N A ad) {ω : A.Orbit} {t : ℕ × ℕ}
    (ht : OrbIs N A ω t) : odDim L ad w t = A.orbitDim ω := by
  obtain ⟨e₀, he₀, hs, -⟩ := ht
  rw [odDim, ← he₀, sigF_eq hw ha.wordsU ha.wordsV, length_actF, hs]

@[blueprint "uni:god-mem-cells"
  (statement := /-- On the data and with $\mathit{pad}\ge2^{d_\omega}$: for $a<2^{d_\omega}$, the
    number $m$ lies in the list $a$ of the cells (rows or columns) of the orbit on numbers iff
    $m$ is a wire placed in $\omega$ whose source (target) word is at the position $p_a$. -/)]
theorem mem_odCells (hw : NetIs N w) (ha : AtlasIs N A ad) {ω : A.Orbit} {t : ℕ × ℕ}
    (ht : OrbIs N A ω t) {pad : ℕ} (hpad : 2 ^ A.orbitDim ω ≤ pad) (col : Bool) {a : ℕ}
    (hpa : a < 2 ^ A.orbitDim ω) (m : ℕ) :
    m ∈ (odCells pad L ad w col t).getD a [] ↔ ∃ e : Fin nE, (e : ℕ) = m ∧
      (A.place e).orbit = ω ∧
      ω.signature.cubePos (if col then A.labV (N.tgt e) else A.labU (N.src e)) =
        posOf (A.orbitDim ω) a := by
  have hD := odDim_eq hw ha ht
  obtain ⟨e₀, he₀, hs, hc⟩ := ht
  have ht' : t = ((e₀ : ℕ), ω.copy) := by rw [he₀, hc]
  rw [odCells, hD, min_eq_right hpad, TView.getD_map_range _ _ _ _ hpa, ht',
    mem_cellWires hw ha.wordsU ha.wordsV ha.2.2.1]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  rw [← and_assoc, hs]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact Atlas.Orbit.ext h1 h2
  · intro h
    exact ⟨congrArg Atlas.Orbit.signature h, congrArg Atlas.Orbit.copy h⟩

@[blueprint "uni:god-vars-eq"
  (statement := /-- The numbered variables of the wires of an orbit are its variables
    $X_\omega$ numbered by $\mathrm{bitNum}$. -/)]
theorem odVars_eq (ω : A.Orbit) :
    odVars nE ((A.orbitWires ω).map Fin.val) = (A.orbitVars ω).map (bitNum nE) := by
  simp only [odVars, Atlas.orbitVars, Atlas.orbitWires, List.map_append, List.map_map]
  rfl

@[blueprint "uni:god-length-orbit-wires"
  (statement := /-- An orbit has at most $2^{d_\omega}$ wires (one per cell). -/)]
theorem length_orbitWires_le (ω : A.Orbit) : (A.orbitWires ω).length ≤ 2 ^ A.orbitDim ω := by
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun e => (A.place e).orbit = ω)
    (t := (Finset.univ : Finset (Pos (A.orbitDim ω))))
    (fun e => ω.signature.cubePos (A.labU (N.toBigraph.src e))) (fun _ _ => Finset.mem_univ _)
    (fun e he e' he' h => A.cube_eq_of_place ω (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
      (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2 h)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h
  rw [Atlas.orbitWires, length_filter_enum]
  exact h

end Orbits

/-! ## The tagged coefficients and their tables -/

section Tables

variable {nU nV nE d L : ℕ}

@[blueprint "uni:god-val"
  (statement := /-- The tagged coefficient of an orbit of dimension $D$ with the cells
    $\mathbf r$, $\mathbf c$ at the exponent $\beta=(k,\alpha)$ and a full assignment $\xi_F$:
    the coefficient of degree $k$ at the key $\alpha$ of the tagged table of the labels. -/)]
def odVal (nE pad D : ℕ) (rW cW : List (List ℕ)) (β : ℕ × List ℕ) (ξf : List Bool) : ℤ :=
  coeffL (lookupV (detTableL (D, rowLabF (min pad (2 ^ D)) rW ξf,
    colLabF nE (min pad (2 ^ D)) cW ξf, β.1) pad) β.2) β.1

@[blueprint "uni:god-tab"
  (statement := /-- The table of the tagged coefficient of the orbit $t$ at the exponent $\beta$
    on the assignments of its numbered variables ($\min(\mathit{pad}^2,2^{|X|})$ entries). -/)]
def odTab (pad L : ℕ) (ad : AtlasData) (w : NetView) (t : ℕ × ℕ) (β : ℕ × List ℕ) : List ℤ :=
  odTabOf (2 * w.1.length) (pad * pad) (odVars w.1.length (odWires L ad w t))
    (odVal w.1.length pad (odDim L ad w t) (odCells pad L ad w false t)
      (odCells pad L ad w true t) β)

variable {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)}
  {A : TC0SubExp.Atlas.Atlas N.toBigraph d L} {w : NetView} {ad : AtlasData}

@[blueprint "uni:god-val-eq"
  (statement := /-- \textbf{The tagged coefficient by lookups.} On the data, with
    $\mathit{pad}\ge(2^{d_\omega})!$ and a full assignment $\xi_F$ that has the value
    $\sigma(x_e)$ at $e$ and $\sigma(y_e)$ at $n_E+e$ for every wire $e$ of $\omega$: the value
    on numbers is $A_{\omega,\beta}(\sigma)$. -/)]
theorem odVal_eq (hw : NetIs N w) (ha : AtlasIs N A ad) {ω : A.Orbit} {t : ℕ × ℕ}
    (ht : OrbIs N A ω t) {pad : ℕ} (hpad : (2 ^ A.orbitDim ω).factorial ≤ pad)
    (β : ℕ × (Fin (A.orbitDim ω) → ℕ)) {ξf : List Bool} {σ : Fin nE ⊕ Fin nE → Bool}
    (hξ : ∀ e ∈ A.orbitWires ω, ξf.getD e false = σ (.inl e) ∧
      ξf.getD (nE + e) false = σ (.inr e)) :
    odVal nE pad (odDim L ad w t) (odCells pad L ad w false t) (odCells pad L ad w true t)
        (encIdx β) ξf =
      tagCoeff (A.orbitDim ω) (A.rowLabel ω (TC0SubExp.endU σ))
        (A.colLabel ω (TC0SubExp.endV σ)) β := by
  have hp : 2 ^ A.orbitDim ω ≤ pad := (Nat.self_le_factorial _).trans hpad
  have hD := odDim_eq hw ha ht
  have hr : rowLabF (min pad (2 ^ odDim L ad w t)) (odCells pad L ad w false t) ξf =
      posLabels (A.orbitDim ω) (A.rowLabel ω (TC0SubExp.endU σ)) := by
    rw [rowLabF, posLabels, hD, min_eq_right hp]
    refine List.map_congr_left fun a hmem => ?_
    have ha' := List.mem_range.1 hmem
    rw [Atlas.rowLabel, Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm, hmv⟩
      obtain ⟨e, rfl, h1, h2⟩ := (mem_odCells hw ha ht hp false ha' m).1 hm
      refine ⟨e, h1, h2, ?_⟩
      change σ _ = true
      rw [← (hξ e ((A.mem_orbitWires ω e).2 h1)).1]
      exact hmv
    · rintro ⟨e, h1, h2, h3⟩
      refine ⟨e, (mem_odCells hw ha ht hp false ha' e).2 ⟨e, rfl, h1, h2⟩, ?_⟩
      rw [(hξ e ((A.mem_orbitWires ω e).2 h1)).1]
      exact h3
  have hc : colLabF nE (min pad (2 ^ odDim L ad w t)) (odCells pad L ad w true t) ξf =
      posLabels (A.orbitDim ω) (A.colLabel ω (TC0SubExp.endV σ)) := by
    rw [colLabF, posLabels, hD, min_eq_right hp]
    refine List.map_congr_left fun a hmem => ?_
    have ha' := List.mem_range.1 hmem
    rw [Atlas.colLabel, Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm, hmv⟩
      obtain ⟨e, rfl, h1, h2⟩ := (mem_odCells hw ha ht hp true ha' m).1 hm
      refine ⟨e, h1, h2, ?_⟩
      change σ _ = true
      rw [← (hξ e ((A.mem_orbitWires ω e).2 h1)).2]
      exact hmv
    · rintro ⟨e, h1, h2, h3⟩
      refine ⟨e, (mem_odCells hw ha ht hp true ha' e).2 ⟨e, rfl, h1, h2⟩, ?_⟩
      rw [(hξ e ((A.mem_orbitWires ω e).2 h1)).2]
      exact h3
  rw [odVal, hr, hc, hD, encIdx]
  exact detTableL_eq _ _ _ _ hpad le_rfl β.2

@[blueprint "uni:god-two-pow-vars-le"
  (statement := /-- $2^{|X_\omega|}\le(2^{2^{d_\omega}})^2$. -/)]
theorem two_pow_length_orbitVars_le_sq (ω : A.Orbit) :
    2 ^ (A.orbitVars ω).length ≤ 2 ^ 2 ^ A.orbitDim ω * 2 ^ 2 ^ A.orbitDim ω := by
  have h := length_orbitWires_le (A := A) ω
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  simp only [Atlas.orbitVars, List.length_append, List.length_map]
  rw [Atlas.orbitWires] at h
  omega

@[blueprint "uni:god-tab-spec"
  (statement := /-- \textbf{The tables of the tagged coefficients of an orbit, computed.} On the
    data, with $\mathit{pad}\ge(2^{d_\omega})!$ and $\mathit{pad}\ge2^{2^{d_\omega}}$: the table
    on numbers at the exponent $\beta$ has $2^{|X_\omega|}$ entries and its table function at
    $\sigma(X_\omega)$ is $A_{\omega,\beta}(\sigma)$. -/)]
theorem odTab_spec (hw : NetIs N w) (ha : AtlasIs N A ad) {ω : A.Orbit} {t : ℕ × ℕ}
    (ht : OrbIs N A ω t) {pad : ℕ} (hpad : (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : 2 ^ 2 ^ A.orbitDim ω ≤ pad) (β : ℕ × (Fin (A.orbitDim ω) → ℕ)) :
    (odTab pad L ad w t (encIdx β)).length = 2 ^ (A.orbitVars ω).length ∧
      ∀ σ : Fin nE ⊕ Fin nE → Bool, tagCoeff (A.orbitDim ω) (A.rowLabel ω (TC0SubExp.endU σ))
        (A.colLabel ω (TC0SubExp.endV σ)) β =
        tabFun (A.orbitVars ω).length (odTab pad L ad w t (encIdx β))
          ((A.orbitVars ω).map σ) := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  have hX : odVars w.1.length (odWires L ad w t) = (A.orbitVars ω).map (bitNum nE) := by
    rw [hn, odWires_eq hw ha ht, odVars_eq]
  have hnd : ((A.orbitVars ω).map (bitNum nE)).Nodup :=
    (nodup_orbitVars A ω).map bitNum_injective
  have hcap : 2 ^ (A.orbitVars ω).length ≤ pad * pad :=
    (two_pow_length_orbitVars_le_sq ω).trans (Nat.mul_le_mul hpad2 hpad2)
  have key := odTabOf_spec (bitNum nE) hnd (n := 2 * nE) (fun x _ => bitNum_lt x) hcap
    (odVal nE pad (odDim L ad w t) (odCells pad L ad w false t) (odCells pad L ad w true t)
      (encIdx β))
    (fun σ => tagCoeff (A.orbitDim ω) (A.rowLabel ω (TC0SubExp.endU σ))
      (A.colLabel ω (TC0SubExp.endV σ)) β)
    (fun ξf σ hξ => odVal_eq hw ha ht hpad β fun e he => by
      have hv := (A.mem_orbitWires ω e).1 he
      refine ⟨hξ (.inl e) ?_, hξ (.inr e) ?_⟩ <;>
        simp [Atlas.orbitVars, hv])
  rw [odTab, hX, hn]
  exact key

end Tables

/-! ## The index lists of the orbits -/

section Index

@[blueprint "uni:god-idx"
  (statement := /-- The index list $\Lambda(D,W)$ on numbers: the pairs $(k,\mathbf a)$ with
    $k\le W$ and $\mathbf a$ in the product of $D$ copies of $\{0,\dots,\min(\mathit{pad},2^D)\}$
    (capped at $\mathit{pad}^2$ entries), with $\sum\mathbf a\le k$. -/)]
def odIdx (pad D W : ℕ) : List (ℕ × List ℕ) :=
  ((List.range (W + 1)).flatMap fun k =>
    (capProd (pad * pad) ((List.range D).map fun _ => List.range (min pad (2 ^ D) + 1))).map
      fun a => (k, a)).filter fun β => decide (β.2.sum ≤ β.1)

@[blueprint "uni:god-mul-succ-le"
  (statement := /-- $D(D+1)\le2^{D+1}$. -/)]
theorem od_mul_succ_le_two_pow : ∀ D : ℕ, D * (D + 1) ≤ 2 ^ (D + 1)
  | 0 => by simp
  | D + 1 => by
    have ih := od_mul_succ_le_two_pow D
    have h2 : D < 2 ^ D := Nat.lt_two_pow_self
    have h3 : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
    rw [pow_succ]
    nlinarith

@[blueprint "uni:god-card-idx-le"
  (statement := /-- $(2^D+1)^D\le(2^{2^D})^2$. -/)]
theorem od_succ_pow_le_sq (D : ℕ) : (2 ^ D + 1) ^ D ≤ 2 ^ 2 ^ D * 2 ^ 2 ^ D := by
  calc (2 ^ D + 1) ^ D ≤ (2 ^ (D + 1)) ^ D := by
        refine Nat.pow_le_pow_left ?_ D
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := D)
        omega
    _ = 2 ^ (D * (D + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ D + 2 ^ D) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have := od_mul_succ_le_two_pow D
        rw [pow_succ] at this
        omega
    _ = 2 ^ 2 ^ D * 2 ^ 2 ^ D := pow_add _ _ _

@[blueprint "uni:god-idx-eq"
  (statement := /-- \textbf{The index list on numbers.} If $2^{2^D}\le\mathit{pad}$, the index
    list on numbers is the list $\mathrm{tagIndexList}(D,W)$ of $\Lambda(D,W)$, encoded. -/)]
theorem odIdx_eq {pad D W : ℕ} (hpad : 2 ^ 2 ^ D ≤ pad) :
    odIdx pad D W = (tagIndexList D W).map encIdx := by
  have h1 : 2 ^ D ≤ pad := (Nat.lt_two_pow_self).le.trans hpad
  have hpi : (piList (List.finRange D) List.mem_finRange fun _ => List.range (2 ^ D + 1)).map
      (fun f => List.ofFn f) = prodL ((List.range D).map fun _ => List.range (2 ^ D + 1)) := by
    have e := map_piList_eq_prodL (β := fun _ : Fin D => ℕ) (fun _ b => b)
      (fun _ => List.range (2 ^ D + 1)) (List.finRange D) List.mem_finRange
      (List.nodup_finRange D)
    simp only [List.map_id', List.map_const', List.length_finRange] at e
    rw [List.map_const', List.length_range, ← e]
    exact List.map_congr_left fun f _ => List.ofFn_eq_map
  have hcap : capProd (pad * pad) ((List.range D).map fun _ => List.range (min pad (2 ^ D) + 1))
      = prodL ((List.range D).map fun _ => List.range (2 ^ D + 1)) := by
    rw [min_eq_right h1]
    refine capProd_eq ?_
    simp only [length_prodL, List.map_const', List.length_range, List.map_replicate,
      List.prod_replicate]
    exact (od_succ_pow_le_sq D).trans (Nat.mul_le_mul hpad hpad)
  have hq : (fun β : ℕ × (Fin D → ℕ) => decide (∑ s, β.2 s ≤ β.1)) =
      (fun β : ℕ × List ℕ => decide (β.2.sum ≤ β.1)) ∘ encIdx := by
    funext β
    simp [encIdx, List.sum_ofFn]
  rw [odIdx, hcap, ← hpi, tagIndexList, hq, ← List.filter_map]
  congr 1
  change _ = List.map encIdx (List.flatMap _ _)
  simp only [List.map_flatMap, List.map_map]
  rfl

end Index

/-! ## The producers of the data of the orbit certificate and their equations -/

section Producers

@[blueprint "uni:god-e-f"
  (statement := /-- The numbered endpoint pairs of the wires: $(e,n_E+e)$, $e<n_E$. -/)]
def odEF (w : NetView) : List (ℕ × ℕ) := (List.range w.1.length).map fun e => (e, w.1.length + e)

@[blueprint "uni:god-g-f"
  (statement := /-- The numbered endpoint pairs of the wires of every orbit on numbers. -/)]
def odGF (L : ℕ) (ad : AtlasData) (w : NetView) : List (List (ℕ × ℕ)) :=
  (odOrbs L ad w).map fun t => (odWires L ad w t).map fun e => (e, w.1.length + e)

@[blueprint "uni:god-x-f"
  (statement := /-- The numbered variables of every orbit on numbers. -/)]
def odXF (L : ℕ) (ad : AtlasData) (w : NetView) : List (List ℕ) :=
  (odOrbs L ad w).map fun t => odVars w.1.length (odWires L ad w t)

@[blueprint "uni:god-s-f"
  (statement := /-- The signs of the orbits on numbers: the sign of the reversal of
    $\min(\mathit{pad},2^D)$ numbers. -/)]
def odSF (pad L : ℕ) (ad : AtlasData) (w : NetView) : List ℤ :=
  (odOrbs L ad w).map fun t => signL (antiL (min pad (2 ^ odDim L ad w t)))

@[blueprint "uni:god-g-sign"
  (statement := /-- The global sign on numbers: the product of the signs of the orbits. -/)]
def odGSign (pad L : ℕ) (ad : AtlasData) (w : NetView) : ℤ := (odSF pad L ad w).prod

@[blueprint "uni:god-t-f"
  (statement := /-- The tables of the tagged coefficients of every orbit on numbers, for every
    exponent of its index list (the cutoff of the orbit read from the list of the cutoffs). -/)]
def odTF (pad L : ℕ) (ad : AtlasData) (w : NetView) (cutF : List ℕ) : List (List (List ℤ)) :=
  ((odOrbs L ad w).zip cutF).map fun p =>
    (odIdx pad (odDim L ad w p.1) p.2).map (odTab pad L ad w p.1)

@[blueprint "uni:god-ts-f"
  (statement := /-- The terms of the right side on numbers: for every encoded global index
    $(\beta_\omega)_\omega$, the product over the orbits of the table terms on the numbered
    variables of the orbit with the table at $\beta_\omega$. -/)]
def odTsF (pad L : ℕ) (ad : AtlasData) (w : NetView) (lamsF : List (List (ℕ × List ℕ))) :
    List (FExpr ℕ) :=
  lamsF.map fun lamF => FExpr.prod (((odOrbs L ad w).zip lamF).map fun p =>
    FExpr.tab (odVars w.1.length (odWires L ad w p.1)) (odTab pad L ad w p.1 p.2))

@[blueprint "uni:god-forall2-get-d"
  (statement := /-- Entries of related lists at the same position are related. -/)]
theorem od_forall₂_getD {β γ : Type*} {R : β → γ → Prop} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ → ∀ j (hj : j < l₁.length) (dflt : γ),
      R l₁[j] (l₂.getD j dflt)
  | _, _, .nil, j, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ hs, j + 1, hj, dflt => od_forall₂_getD hs j (by simpa using hj) dflt

@[blueprint "uni:god-forall2-zip"
  (statement := /-- A list related to a second list, zipped with data attached to the first list
    and mapped, is related to the first list through the attached data. -/)]
theorem od_forall₂_zip_map {β γ δ ε : Type*} {R : β → γ → Prop} {g : β → ε} {h : γ × ε → δ} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ (fun a c => ∃ b, R a b ∧ c = h (b, g a)) l₁ ((l₂.zip (l₁.map g)).map h)
  | _, _, .nil => .nil
  | _, _, .cons hr hs => by
    rw [List.map_cons, List.zip_cons_cons, List.map_cons]
    exact .cons ⟨_, hr, rfl⟩ (od_forall₂_zip_map hs)

variable {nU nV nE d L : ℕ} {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)}
  {A : TC0SubExp.Atlas.Atlas N.toBigraph d L} {w : NetView} {ad : AtlasData}

@[blueprint "uni:god-e-f-eq"
  (statement := /-- The equation of $\mathit{eF}$: the numbered endpoint pairs of the
    enumeration of the wires. -/)]
theorem odEF_eq (hw : NetIs N w) :
    (enum (Fin nE)).map (fun e => (bitNum nE (.inl e), bitNum nE (.inr e))) = odEF w := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [odEF, hn, enum_fin, ← map_finRange_val]
  rfl

@[blueprint "uni:god-g-f-eq"
  (statement := /-- The equation of $\mathit{GF}$. -/)]
theorem odGF_eq (hw : NetIs N w) (ha : AtlasIs N A ad) :
    (orbA N A).map (fun ω => (A.orbitWires ω).map
      fun e => (bitNum nE (.inl e), bitNum nE (.inr e))) = odGF L ad w := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [odGF, hn]
  refine od_map_eq_of_forall₂ (forall₂_odOrbs hw ha) fun ω t ht => ?_
  rw [odWires_eq hw ha ht, List.map_map]
  rfl

@[blueprint "uni:god-x-f-eq"
  (statement := /-- The equation of $\mathit{XF}$. -/)]
theorem odXF_eq (hw : NetIs N w) (ha : AtlasIs N A ad) :
    (orbA N A).map (fun ω => (A.orbitVars ω).map (bitNum nE)) = odXF L ad w := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [odXF, hn]
  refine od_map_eq_of_forall₂ (forall₂_odOrbs hw ha) fun ω t ht => ?_
  rw [odWires_eq hw ha ht, odVars_eq]

@[blueprint "uni:god-s-f-eq"
  (statement := /-- The equation of $\mathit{SF}$, for $\mathit{pad}\ge2^{d_\omega}$. -/)]
theorem odSF_eq (hw : NetIs N w) (ha : AtlasIs N A ad) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad) :
    (orbA N A).map A.orbitSign = odSF pad L ad w := by
  refine od_map_eq_of_forall₂ (forall₂_odOrbs hw ha) fun ω t ht => ?_
  rw [odDim_eq hw ha ht, min_eq_right (hpad ω), orbitSign_eq]

@[blueprint "uni:god-g-sign-eq"
  (statement := /-- The equation of $\mathit{gF}$: the global sign is the product of the signs of
    the enumerated orbits. -/)]
theorem odGSign_eq (hw : NetIs N w) (ha : AtlasIs N A ad) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad) : A.globalSign = odGSign pad L ad w := by
  have hos := isEnum_orbA ha.2.2.2.2
  rw [odGSign, ← odSF_eq hw ha hpad, Atlas.globalSign, ← List.prod_toFinset _ hos.1]
  congr 1
  exact (Finset.eq_univ_of_forall fun ω => List.mem_toFinset.2 (hos.2 ω)).symm

@[blueprint "uni:god-t-f-spec"
  (statement := /-- \textbf{The equation of $\mathit{TF}$.} On the data, with the list of the
    cutoffs $(w_\omega)_\omega$ in the order of $\mathrm{orbA}$ and
    $\mathit{pad}\ge(2^{d_\omega})!$, $\mathit{pad}\ge2^{2^{d_\omega}}$: for the orbit number $j$
    the tables have the length of $\mathrm{tagIndexList}(d_\omega,w_\omega)$, the table number
    $i$ has $2^{|X_\omega|}$ entries and its table function is the tagged coefficient at the
    exponent number $i$. -/)]
theorem odTF_spec (hw : NetIs N w) (ha : AtlasIs N A ad) (cut : A.Orbit → ℕ) {cutF : List ℕ}
    (hcut : (orbA N A).map cut = cutF) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) :
    ∀ j (hj : j < (orbA N A).length), ((odTF pad L ad w cutF).getD j []).length =
        (tagIndexList (A.orbitDim (orbA N A)[j]) (cut (orbA N A)[j])).length ∧
      ∀ i (hi : i < (tagIndexList (A.orbitDim (orbA N A)[j]) (cut (orbA N A)[j])).length),
        (((odTF pad L ad w cutF).getD j []).getD i []).length =
          2 ^ (A.orbitVars (orbA N A)[j]).length ∧
        ∀ σ : Fin nE ⊕ Fin nE → Bool, tagCoeff (A.orbitDim (orbA N A)[j])
          (A.rowLabel (orbA N A)[j] (TC0SubExp.endU σ))
          (A.colLabel (orbA N A)[j] (TC0SubExp.endV σ))
          (tagIndexList (A.orbitDim (orbA N A)[j]) (cut (orbA N A)[j]))[i]
          = tabFun (A.orbitVars (orbA N A)[j]).length
            (((odTF pad L ad w cutF).getD j []).getD i [])
            ((A.orbitVars (orbA N A)[j]).map σ) := by
  intro j hj
  have hF := od_forall₂_getD (od_forall₂_zip_map (g := cut)
    (h := fun p => (odIdx pad (odDim L ad w p.1) p.2).map (odTab pad L ad w p.1))
    (forall₂_odOrbs hw ha)) j hj []
  rw [hcut] at hF
  obtain ⟨t, ht, hT⟩ := hF
  set ω := (orbA N A)[j]
  have hT' : (odTF pad L ad w cutF).getD j [] =
      (tagIndexList (A.orbitDim ω) (cut ω)).map fun β => odTab pad L ad w t (encIdx β) := by
    rw [odTF, hT, odDim_eq hw ha ht, odIdx_eq (hpad2 ω), List.map_map]
    rfl
  rw [hT', List.length_map]
  refine ⟨rfl, fun i hi => ?_⟩
  rw [getD_map_of_lt _ hi]
  exact odTab_spec hw ha ht (hpad ω) (hpad2 ω) _

@[blueprint "uni:god-ts-f-eq"
  (statement := /-- \textbf{The equation of $\mathit{tsF}$.} On the data, with the encoded global
    indices $((\beta_\omega)_{\omega\in\mathrm{orbA}})_{\lambda\in\mathbf l}$ and
    $\mathit{pad}\ge(2^{d_\omega})!$, $\mathit{pad}\ge2^{2^{d_\omega}}$: the images of the terms
    of the right side renamed along $\mathrm{bitNum}$ are the terms on numbers. -/)]
theorem odTsF_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (lams : List A.Index)
    {lamsF : List (List (ℕ × List ℕ))}
    (hlam : lams.map (fun lam => (orbA N A).map fun ω => encIdx (lam ω)) = lamsF) {pad : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) :
    ((A.orbTs (orbA N A) lams).map (Cert.Expr.rename (bitNum nE))).map ofExpr =
      odTsF pad L ad w lamsF := by
  have hn : w.1.length = nE := by rw [← hw.1]; simp
  rw [odTsF, ← hlam, Atlas.orbTs, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun lam _ => ?_
  simp only [Function.comp_apply, ofExpr_rename, ofExpr, ofExprList_eq_map, FExpr.map,
    FExpr.mapList_eq_map, List.map_map]
  congr 1
  refine od_map_eq_zip_of_forall₂ (forall₂_odOrbs hw ha) fun ω t ht => ?_
  obtain ⟨h1, h2⟩ := odTab_spec hw ha ht (hpad ω) (hpad2 ω) (lam ω)
  simp only [Function.comp_apply]
  rw [Atlas.orbitCoeffExpr, img_tabOf_map _ (nodup_orbitVars A ω) h1 h2, hn,
    odWires_eq hw ha ht, odVars_eq]

end Producers

/-! ## The pad at the level of the network -/

section Pad

@[blueprint "uni:god-pad-of-block"
  (statement := /-- \textbf{The pad of the orbit data at the level of the network.} For
    admissible parameters $(M,\ell,d,r)$, every $b$ with $2M\le rb$, an atlas with words in
    $[2^\ell]^d$ and every pad $\mathit{pad}\ge(2^b)^{2(c+1)}$: $\mathit{pad}\ge(2^{d_\omega})!$
    and $\mathit{pad}\ge2^{2^{d_\omega}}$ for every orbit (the first from
    `uni:side-orbit-bound-le-block` and $\mathit{pad}\ge2^b$, the second is
    `uni:ct2-pad-records-of-block`). -/)]
theorem orbPad_of_block {M ℓ d r b c : ℕ} (h : NetAdmissible M ℓ d r) (hb : 2 * M ≤ r * b)
    {U V E : Type*} {G : Bigraph U V E} (A : TC0SubExp.Atlas.Atlas G d (2 ^ ℓ)) {pad : ℕ}
    (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad) :
    (∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad) ∧
      ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad := by
  refine ⟨fun ω => ?_, pad_records_of_block h hb A hpad⟩
  have h2b : 2 ^ b ≤ pad :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)) hpad
  have hD : A.orbitDim ω ≤ d := by
    have := Finset.card_le_univ ω.signature.active
    simpa using this
  refine le_trans ?_ (le_trans (orbitBound_le_two_pow_block h hb hD) h2b)
  exact Nat.le_mul_of_pos_right _ (pow_pos (one_le_entryNorm _) _)

end Pad

end TC0SubExp.Uniform.Side
