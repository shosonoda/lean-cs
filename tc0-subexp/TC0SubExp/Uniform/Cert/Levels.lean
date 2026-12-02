import TC0SubExp.Uniform.Cert.Lift
import TC0SubExp.Uniform.Cert.Terminal
import TC0SubExp.Uniform.Cert.Descent
import TC0SubExp.Uniform.Cert.Derived
import TC0SubExp.Uniform.Side.TupleEnumF
import TC0SubExp.Certified.Levels

/-!
# `prop:abstractlift` for a network, with its list named (stage U5, part I-lev)

The producing statement `Certified.network_lift_cert` (`Certified/Levels.lean`) as a typed
generator, its realized statement (`Cert.LRealizes`) and the library's statement recovered.

* The objects that the library chooses are fixed: the adapted permutations `adaptedPerm`, the
  sharp cut-offs `A.sharpCut`, the directions `dirOf` (good by `dirOf_spec`, in place of the
  library's `choose`). The atlas has `d' + 1` letters per word: `d ≥ 1` by the form.
* The enumerations are instance arguments of the general generator
  `Certified.L.networkLiftAt.gen` (orbits as an explicit list `os`); the layout views of the
  physical layouts are a family `hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)`, as in
  `LiftU.P.lift.gen`.
* The list of the levels `L.networkLift.levels` is an explicit function of the descent blocks
  (one lifting step per suffix `S₁ :: Bs'`); its judgements are the adjacent-level judgements
  of the library (`map_fst_levels`).
* The generator is the chain rule in list form (`L.chainList.gen`) over the root, the terminal
  identity (`L.term.genR` at `θ = id`) and the levels, then the descent (`Cert.L.descent.gen`).
* The chain with the terminal list and the descent list as arguments is
  `L.networkLiftCore.gen`, realized by `LRealizes.network_lift_core` for any lists that realize
  their judgements with the library's costs; the general generator is the chain at the typed
  lists (`term.genR id`, the typed descent).
* At the network over numbered types (`n_E ≥ 1`, hypothesis `hE`) the fixed instances are those
  of every existing certificate: orbits `orbEnumL N A hc` (list `orbA N A`), global indices
  `Enum.globalIndexEnum A A.sharpCut`, tuples `Enum.tupleEnum _ k`, records `recordsEnumL`,
  `tupleRecordsEnumL`; the layout views are `bitView` along `bitNum nE` (equal to
  `physLView` of the first-order data, `bitView_eq_physLView`). The terminal identity and the
  descent are computed on the data renamed by `bitNum` (where their certificates are), clamped
  at the depth `certDepth` (`clampD`, the identity on a realized list) and renamed back by the
  left inverse `unbit`: `Certified.L.networkLift.gen`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift Uniform.Side

universe u u₁ u₂ u₃

/-! ## Layout views are unique -/

section LayoutUnique

variable {X : Type u} [FinEnum X] {L : ℕ} {blk : X → Fin L} {θ : X → ℕ}

@[blueprint "uni:ilev-layout-is-unique"
  (statement := /-- \textbf{A layout view is determined by the layout and the erasure}: two
    views of the same layout along the same erasure are equal. -/)]
theorem layoutIs_unique {ℓ ℓ' : LView} (h : LayoutIs blk θ ℓ) (h' : LayoutIs blk θ ℓ') :
    ℓ = ℓ' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hlen : ℓ.2.length = ℓ'.2.length := by
    have := congrArg List.length (h2.symm.trans h2')
    simpa using this
  refine Prod.ext (h1.trans h1'.symm) (List.ext_getElem hlen fun i hi hi' => ?_)
  have hm : i ∈ (enum X).map θ := by rw [h2]; exact List.mem_range.2 hi
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
  have e1 := h3 x
  have e2 := h3' x
  rw [List.getD_eq_getElem _ _ hi] at e1
  rw [List.getD_eq_getElem _ _ hi'] at e2
  rw [e1, e2]

end LayoutUnique

/-! ## The layout views of the physical layouts along the numbering of the endpoint bits -/

section BitView

variable {nU nV nE d L : ℕ}

/-- The layout view of a physical layout along `bitNum`, from the typed data. -/
@[blueprint "uni:ilev-bit-view"
  (statement := /-- The layout view of the physical layout of the direction $s$ of an atlas of a
    network over numbered types: the blocks of the endpoint bits in the order of their
    enumeration. -/)]
def bitView (N : Network (Fin nU) (Fin nV) (Fin nE)) (A : Atlas.Atlas N.toBigraph d L)
    (s : Fin d) : LView :=
  (L, (enum (Fin nE ⊕ Fin nE)).map fun x => (A.physLayout s x : ℕ))

@[blueprint "uni:ilev-layout-is-bit-view"
  (statement := /-- $\mathrm{bitView}$ is a view of the physical layout of $s$ along the
    numbering of the endpoint bits. -/)]
theorem layoutIs_bitView (N : Network (Fin nU) (Fin nV) (Fin nE))
    (A : Atlas.Atlas N.toBigraph d L) (s : Fin d) :
    LayoutIs (A.physLayout s) (bitNum nE) (bitView N A s) := by
  have hl : (enum (Fin nE ⊕ Fin nE)).length = 2 * nE := by
    rw [length_enum]; simp [two_mul]
  refine ⟨rfl, ?_, fun x => ?_⟩
  · rw [map_bitNum_enum]
    simp [bitView, two_mul]
  · have hx : bitNum nE x < (enum (Fin nE ⊕ Fin nE)).length := hl ▸ bitNum_lt x
    have hget : (enum (Fin nE ⊕ Fin nE))[bitNum nE x] = x := by
      apply bitNum_injective
      have h := congrArg (fun l => l[bitNum nE x]?) (map_bitNum_enum (nE := nE))
      simp only [List.getElem?_map, List.getElem?_range (bitNum_lt x),
        List.getElem?_eq_getElem hx, Option.map_some] at h
      exact Option.some_injective _ h
    simp only [bitView]
    rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, hget]

@[blueprint "uni:ilev-bit-view-eq-phys"
  (statement := /-- At the view of the network and the words of the atlas as lists,
    $\mathrm{bitView}$ is $\mathrm{physLView}$. -/)]
theorem bitView_eq_physLView (N : Network (Fin nU) (Fin nV) (Fin nE)) {w : NetView}
    (hw : NetIs N w) (A : Atlas.Atlas N.toBigraph d L) {lu lv : List (List ℕ)}
    (hlu : WordsIs A.labU lu) (hlv : WordsIs A.labV lv) (s : Fin d) :
    bitView N A s = physLView L s w lu lv :=
  layoutIs_unique (layoutIs_bitView N A s) (layoutIs_physLView N hw A hlu hlv s)

end BitView

/-! ## The generator -/

section General

variable {U : Type u₁} {V : Type u₂} {E : Type u₃} [Fintype U] [FinEnum U] [Fintype V]
  [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E]

namespace L.networkLift

/-- The directions: `dirOf` at every length. -/
@[blueprint "uni:ilev-dir"
  (statement := /-- The direction of a tuple $\boldsymbol\lambda$ of the sharp index set:
    $\texttt{dirOf}(\boldsymbol\lambda)$, the first direction of least read budget. -/)]
def dir {N : Network U V E} {d' L : ℕ} (A : Atlas.Atlas N.toBigraph (d' + 1) L) (k : ℕ)
    (lam : Tuple ↥(A.globalIndex A.sharpCut) k) : Fin (d' + 1) :=
  dirOf A fun p => (lam p).1

variable (N : Network U V E) {d' L : ℕ} (A : Atlas.Atlas N.toBigraph (d' + 1) L)
  [iT : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k)]
  [iTR : ∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k), FinEnum ↥(A.tupleRecords s lam)]
  (θ : E ⊕ E → ℕ) (ℓ : Fin (d' + 1) → LView) (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s))

/-- One level: the adjacent-level judgement of the suffix `S₁ :: Bs'` and the generator of the
lifting step. -/
@[blueprint "uni:ilev-level"
  (statement := /-- The level of a suffix $S_1::Bs'$ of the descent blocks: the judgement
    $\Rightarrow\mathrm{Flat}_{S_1::Bs'}=\mathrm{SqSum}_{S_1}(\mathrm{Flat}_{Bs'})$ and the
    generator of \texttt{lem:lift} at the directions of the two lengths. -/)]
noncomputable def level (S₁ : Finset (E ⊕ E)) (Bs' : List (Finset (E ⊕ E))) :
    Judgement (E ⊕ E) × List (FStep (E ⊕ E)) :=
  ([] ⟹ᶜ [.eq (N.flatExpr A adaptedPerm A.sharpCut (S₁ :: Bs') (dir A (Bs'.length + 1)))
      (sqSumExpr S₁ (N.flatExpr A adaptedPerm A.sharpCut Bs' (dir A Bs'.length)))],
    LiftU.P.lift.gen N A adaptedPerm A.sharpCut S₁ Bs' (dir A (Bs'.length + 1))
      (dir A Bs'.length) θ ℓ hL)

/-- The levels: one per suffix `S₁ :: Bs'` of the descent blocks. -/
@[blueprint "uni:ilev-levels"
  (statement := /-- The list of the levels of the descent blocks $B_1,\dots,B_r$: the level of
    every suffix $B_i::(B_{i+1},\dots,B_r)$, $i=1,\dots,r$. -/)]
noncomputable def levels :
    List (Finset (E ⊕ E)) → List (Judgement (E ⊕ E) × List (FStep (E ⊕ E)))
  | [] => []
  | S₁ :: Bs' => level N A θ ℓ hL S₁ Bs' :: levels Bs'

@[blueprint "uni:ilev-length-levels"
  (statement := /-- There are $r$ levels for $r$ descent blocks. -/)]
theorem length_levels (Bs : List (Finset (E ⊕ E))) :
    (levels N A θ ℓ hL Bs).length = Bs.length := by
  induction Bs with
  | nil => rfl
  | cons S Bs ih => simp [levels, ih]

@[blueprint "uni:ilev-map-fst-levels"
  (statement := /-- \textbf{The judgements of the levels are the adjacent-level judgements}
    of the list of the flat expressions of the levels. -/)]
theorem map_fst_levels (Bs : List (Finset (E ⊕ E))) :
    (levels N A θ ℓ hL Bs).map Prod.fst =
      descentHyps Bs (N.flatLevels A adaptedPerm A.sharpCut (dir A) Bs) := by
  induction Bs with
  | nil => simp [levels, descentHyps]
  | cons S Bs ih =>
    obtain ⟨tl, h⟩ := flatLevels_eq_cons N A adaptedPerm A.sharpCut (dir A) Bs
    have hcons : N.flatLevels A adaptedPerm A.sharpCut (dir A) (S :: Bs)
        = N.flatExpr A adaptedPerm A.sharpCut (S :: Bs) (dir A (Bs.length + 1))
          :: N.flatLevels A adaptedPerm A.sharpCut (dir A) Bs := rfl
    rw [hcons, h, descentHyps, ← h, ← ih]
    rfl

@[blueprint "uni:ilev-mem-levels"
  (statement := /-- Every level of $B_1,\dots,B_r$ is the level of a suffix $S_1::Bs'$ with
    $S_1\in\{B_1,\dots,B_r\}$ and $|Bs'|+1\le r$. -/)]
theorem mem_levels {z : Judgement (E ⊕ E) × List (FStep (E ⊕ E))}
    {Bs : List (Finset (E ⊕ E))} (hz : z ∈ levels N A θ ℓ hL Bs) :
    ∃ (S₁ : Finset (E ⊕ E)) (Bs' : List (Finset (E ⊕ E))), S₁ ∈ Bs ∧
      Bs'.length + 1 ≤ Bs.length ∧ z = level N A θ ℓ hL S₁ Bs' := by
  induction Bs with
  | nil => simp [levels] at hz
  | cons S Bs ih =>
    simp only [levels, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨S, Bs, by simp, by simp, rfl⟩
    · obtain ⟨S₁, Bs', h1, h2, h3⟩ := ih hz
      exact ⟨S₁, Bs', by simp [h1], by simp only [List.length_cons]; omega, h3⟩

end L.networkLift

open L.networkLift in
/-- **The generator of `network_lift_cert`** (general types, any enumerations, any layout
views). -/
@[blueprint "uni:ilev-network-lift-at-gen"
  (statement := /-- The generator of Proposition \texttt{prop:abstractlift} for a network, at
    the adapted permutations, the sharp cut-offs and the directions $\texttt{dirOf}$, for
    enumerations of the orbits (a list), of the global indices, of the tuples and of the
    records, and layout views of the physical layouts: the chain rule over the root, the
    terminal identity and the levels of the descent blocks of $\mathrm{blk}$, then the
    descent. -/)]
noncomputable def L.networkLiftAt.gen [DecidableEq U] [DecidableEq V] (N : Network U V E)
    {d' L : ℕ} (A : Atlas.Atlas N.toBigraph (d' + 1) L) (os : List A.Orbit)
    [iG : FinEnum ↥(A.globalIndex A.sharpCut)]
    [iT : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k)]
    [iR : ∀ (s : Fin (d' + 1)) (lam : A.Index), FinEnum ↥(A.records s lam)]
    [iTR : ∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k), FinEnum ↥(A.tupleRecords s lam)]
    {r : ℕ} (blk : E ⊕ E → Fin r) (θ : E ⊕ E → ℕ) (ℓ : Fin (d' + 1) → LView)
    (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)) : List (FStep (E ⊕ E)) :=
  Cert.L.chainList.gen ([] ⟹ᶜ [.eq N.targetExpr (.const 0)])
    (([] ⟹ᶜ [.eq ((N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)).headD
          (.const 0)) (.const 0)],
        Certified.L.rootCert.gen N A adaptedPerm A.sharpCut (descentBlocks blk)
          (dir A (descentBlocks blk).length)) ::
      ([] ⟹ᶜ [.eq N.targetExpr
          ((N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)).getLastD
            (.const 0))],
        Certified.L.term.genR id N A adaptedPerm A.sharpCut os (enum _) (dir A 0)
          (fun lam ω => orbRecsL (ω.signature.dirIndex (dir A 0 (Tuple.single lam))) (lam.1 ω))
          (fun _ => enum _) (fun _ => enum _) (enum _)) ::
      levels N A θ ℓ hL (descentBlocks blk))
    (Cert.L.descent.gen ((descentBlocks blk).map fun S => (enum S).map Subtype.val)
      (N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)) N.targetExpr)

open L.networkLift in
/-- The generator of `network_lift_cert` with the terminal part `πt` and the descent part `πd`
as arguments: the chain rule over the root, `πt` and the levels, then `πd`. -/
@[blueprint "uni:ilev-network-lift-core-gen"
  (statement := /-- The chain of Proposition \texttt{prop:abstractlift} for a network with a
    given list $\pi_t$ for the terminal identity and a given list $\pi_d$ for the descent:
    the chain rule over the root, $\pi_t$ and the levels of the descent blocks, then
    $\pi_d$. -/)]
noncomputable def L.networkLiftCore.gen [DecidableEq U] [DecidableEq V] (N : Network U V E)
    {d' L : ℕ}
    (A : Atlas.Atlas N.toBigraph (d' + 1) L)
    [iT : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k)]
    [iTR : ∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k), FinEnum ↥(A.tupleRecords s lam)]
    {r : ℕ} (blk : E ⊕ E → Fin r) (θ : E ⊕ E → ℕ) (ℓ : Fin (d' + 1) → LView)
    (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)) (πt πd : List (FStep (E ⊕ E))) :
    List (FStep (E ⊕ E)) :=
  Cert.L.chainList.gen ([] ⟹ᶜ [.eq N.targetExpr (.const 0)])
    (([] ⟹ᶜ [.eq ((N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)).headD
          (.const 0)) (.const 0)],
        Certified.L.rootCert.gen N A adaptedPerm A.sharpCut (descentBlocks blk)
          (dir A (descentBlocks blk).length)) ::
      ([] ⟹ᶜ [.eq N.targetExpr
          ((N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)).getLastD
            (.const 0))], πt) ::
      levels N A θ ℓ hL (descentBlocks blk)) πd

open L.networkLift in
@[blueprint "uni:ilev-network-lift-core-gen-eq"
  (statement := /-- \textbf{Closed form of the chain}: the list of the root, $\pi_t$, the lists
    of the levels and $\pi_d$, concatenated. -/)]
theorem L.networkLiftCore.gen_eq [DecidableEq U] [DecidableEq V] (N : Network U V E)
    {d' L : ℕ}
    (A : Atlas.Atlas N.toBigraph (d' + 1) L)
    [∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k)]
    [∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k), FinEnum ↥(A.tupleRecords s lam)]
    {r : ℕ} (blk : E ⊕ E → Fin r) (θ : E ⊕ E → ℕ) (ℓ : Fin (d' + 1) → LView)
    (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)) (πt πd : List (FStep (E ⊕ E))) :
    Certified.L.networkLiftCore.gen N A blk θ ℓ hL πt πd =
      Certified.L.rootCert.gen N A adaptedPerm A.sharpCut (descentBlocks blk)
          (dir A (descentBlocks blk).length) ++
        (πt ++ ((levels N A θ ℓ hL (descentBlocks blk)).flatMap Prod.snd ++ πd)) := by
  rw [Certified.L.networkLiftCore.gen, Cert.L.chainList.gen_eq]
  simp only [List.flatMap_cons, List.append_assoc]

open L.networkLift in
@[blueprint "uni:ilev-network-lift-at-gen-eq"
  (statement := /-- \textbf{Closed form of the generator}: the list of the root, the list of the
    terminal identity, the lists of the levels and the list of the descent, concatenated. -/)]
theorem L.networkLiftAt.gen_eq [DecidableEq U] [DecidableEq V] (N : Network U V E)
    {d' L : ℕ} (A : Atlas.Atlas N.toBigraph (d' + 1) L) (os : List A.Orbit)
    [FinEnum ↥(A.globalIndex A.sharpCut)] [∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k)]
    [∀ (s : Fin (d' + 1)) (lam : A.Index), FinEnum ↥(A.records s lam)]
    [∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k), FinEnum ↥(A.tupleRecords s lam)]
    {r : ℕ} (blk : E ⊕ E → Fin r) (θ : E ⊕ E → ℕ) (ℓ : Fin (d' + 1) → LView)
    (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)) :
    Certified.L.networkLiftAt.gen N A os blk θ ℓ hL =
      Certified.L.rootCert.gen N A adaptedPerm A.sharpCut (descentBlocks blk)
          (dir A (descentBlocks blk).length) ++
        (Certified.L.term.genR id N A adaptedPerm A.sharpCut os (enum _) (dir A 0)
          (fun lam ω => orbRecsL (ω.signature.dirIndex (dir A 0 (Tuple.single lam))) (lam.1 ω))
          (fun _ => enum _) (fun _ => enum _) (enum _) ++
        ((levels N A θ ℓ hL (descentBlocks blk)).flatMap Prod.snd ++
        Cert.L.descent.gen ((descentBlocks blk).map fun S => (enum S).map Subtype.val)
          (N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)) N.targetExpr)) := by
  rw [Certified.L.networkLiftAt.gen, Cert.L.chainList.gen_eq]
  simp only [List.flatMap_cons, List.append_assoc]

end General

/-! ## The realized statement -/

open L.networkLift in
/-- The chain of `network_lift_cert` for any lists of the terminal identity and of the
descent that realize their judgements with the costs of the library. -/
@[blueprint "uni:ilev-lrealizes-network-lift-core"
  (statement := /-- \textbf{The chain of \texttt{prop:abstractlift}, with the list named.}
    There is a constant $K_5$ such that for every $K_t$, under the hypotheses of the library
    (any types, enumerations of the tuples and their records, layout views), every list
    $\pi_t$ that realizes the terminal identity with cost
    $K_t\,(2^{2^{d'+2}}(|\Lambda|+1)(S_{\max}+2)(N_{\mathrm{cells}}+1)(|[\![P]\!]|+2))^{K_t}$
    whenever all representations of the last level have size at most $S_{\max}$, and every
    list $\pi_d$ that realizes the descent from the level judgements with cost
    $12\,(2^b(\sum_i|h_i|+|[\![P]\!]|+2))^{12}$ under the depth bounds: the chain realizes
    $\mathsf{Cert}[c_\ast,\ K\,X^K]\vdash\ \Rightarrow[\![P]\!]=\underline0$,
    $K=8(K_t+K_5+12+12)+1$, $X=2^b\,2^{2^{d'+2}}\,(S+1)\,(|[\![P]\!]|+2)$. -/)]
theorem LRealizes.network_lift_core : ∃ K₅ : ℕ, ∀ (Kt : ℕ) (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] (N : Network U V E) (d' L c r b : ℕ)
    (A : Atlas.Atlas N.toBigraph (d' + 1) L)
    [∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k)]
    [∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k), FinEnum ↥(A.tupleRecords s lam)]
    (blk : E ⊕ E → Fin r) (θ : E ⊕ E → ℕ) (ℓ : Fin (d' + 1) → LView)
    (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)) (πt πd : List (FStep (E ⊕ E))),
    A.Bounded c → (∀ S ∈ descentBlocks blk, S.card ≤ b) → (∀ ξ, N.target ξ = 0) →
    (∀ Smax : ℕ, (∀ lam : Tuple ↥(A.globalIndex A.sharpCut) 0,
        (N.tupleRep A adaptedPerm (dir A 0 lam) [] fun p => (lam p).1).size ≤ Smax) →
      LRealizes πt (∅ : Set (Judgement (E ⊕ E))) certDepth
        (Kt * (2 ^ 2 ^ (d' + 1 + 1) * (Fintype.card (Tuple ↥(A.globalIndex A.sharpCut) 0) + 1)
          * (Smax + 2) * (A.numCells + 1) * (N.targetExpr.size + 2)) ^ Kt)
        ([] ⟹ᶜ [.eq N.targetExpr (N.flatExpr A adaptedPerm A.sharpCut [] (dir A 0))])) →
    ((∀ h ∈ N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk),
        h.opDepth + 3 ≤ certDepth) → N.targetExpr.opDepth ≤ certDepth →
      LRealizes πd ({J | J ∈ descentHyps (descentBlocks blk)
          (N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk))} ∪
        {[] ⟹ᶜ [.eq ((N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)).headD
            (.const 0)) (.const 0)],
          [] ⟹ᶜ [.eq N.targetExpr
            ((N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)).getLastD
              (.const 0))]}) certDepth
        (12 * (2 ^ b * (Expr.sizeList (N.flatLevels A adaptedPerm A.sharpCut (dir A)
          (descentBlocks blk)) + N.targetExpr.size + 2)) ^ 12)
        ([] ⟹ᶜ [.eq N.targetExpr (.const 0)])) →
    LRealizes (Certified.L.networkLiftCore.gen N A blk θ ℓ hL πt πd)
      (∅ : Set (Judgement (E ⊕ E))) certDepth
      ((8 * (Kt + K₅ + 12 + 12) + 1) * (2 ^ b * 2 ^ 2 ^ (d' + 1 + 1) * (A.liftCharge c r + 1)
        * (N.targetExpr.size + 2)) ^ (8 * (Kt + K₅ + 12 + 12) + 1))
      ([] ⟹ᶜ [.eq N.targetExpr (.const 0)]) := by
  obtain ⟨K₅, hK₅⟩ := LiftU.LRealizes.lift_cert.{u₁, u₂, u₃}
  refine ⟨K₅, fun Kt U V E _ _ _ _ _ _ _ _ _ N d' L c r b A _ _ blk θ ℓ hL πt πd hA hblk h0
    hT0 hD0 => ?_⟩
  have hπ := isAdaptedFamily_adaptedPerm
  have hw : ∀ ω, degBudget (A.orbitDim ω) ≤ A.sharpCut ω := fun _ => le_rfl
  /-- Step 1: the directions `dirOf` are good. -/
  have hdir : ∀ (k : ℕ) (lam : Tuple (A.globalIndex A.sharpCut) k),
      readBudget A.readVec (fun p => (lam p).1) (dir A k lam) ≤ A.goodBudget k :=
    fun k lam => dirOf_spec A (fun p => (lam p).1) (fun p => (lam p).2)
  /-- Step 2: all sizes are bounded by the charge $S$, as in the library. -/
  have hSB : ∀ k, k ≤ r → A.tupleSizeBound c k (A.goodBudget k) ≤ A.liftCharge c r :=
    fun k hk => by
      have h1 := level_le_liftCharge A c r k hk
      have h2 := card_tuple_pos A k
      have h3 : A.tupleSizeBound c k (A.goodBudget k)
          ≤ Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
            * (3 * A.tupleSizeBound c k (A.goodBudget k)) := by nlinarith
      exact h3.trans h1
  have hcard : ∀ k, k ≤ r → Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
      ≤ A.liftCharge c r := fun k hk => by
    have h1 := level_le_liftCharge A c r k hk
    have h2 := one_le_tupleSizeBound A c k (A.goodBudget k)
    have h3 : Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
        ≤ Fintype.card (Tuple (A.globalIndex A.sharpCut) k)
          * (3 * A.tupleSizeBound c k (A.goodBudget k)) := Nat.le_mul_of_pos_right _ (by omega)
    exact h3.trans h1
  have hown : ∀ (Bs' : List (Finset (E ⊕ E)))
      (lam : Tuple (A.globalIndex A.sharpCut) Bs'.length), Bs'.length ≤ r →
      (N.tupleRep A adaptedPerm (dir A Bs'.length lam) Bs' (fun p => (lam p).1)).size
        ≤ A.liftCharge c r := fun Bs' lam hk =>
    (N.size_tupleRep_le_bound A hA adaptedPerm _ Bs' _ (fun p => (lam p).2) _
      (hdir _ lam)).trans (hSB _ hk)
  have hleft : ∀ (S₁ : Finset (E ⊕ E)) (Bs' : List (Finset (E ⊕ E)))
      (lam : Tuple (A.globalIndex A.sharpCut) (S₁ :: Bs').length), Bs'.length + 1 ≤ r →
      (N.tupleRep A adaptedPerm (dir A (Bs'.length + 1) lam) Bs'
        (fun p => (Tuple.left lam p).1)).size ≤ A.liftCharge c r := fun S₁ Bs' lam hk => by
    have hadd := readBudget_left_add_right A.readVec (fun p => (lam p).1)
      (dir A (Bs'.length + 1) lam)
    have hle : readBudget A.readVec (fun p => (Tuple.left lam p).1)
        (dir A (Bs'.length + 1) lam) ≤ A.goodBudget (Bs'.length + 1) :=
      le_trans (le_trans (Nat.le_add_right _ _) (le_of_eq hadd.symm)) (hdir _ lam)
    exact ((N.size_tupleRep_le_bound A hA adaptedPerm _ Bs' _ (fun p => (lam (Sum.inl p)).2) _
      hle).trans (A.tupleSizeBound_mono_depth c Bs'.length _)).trans (hSB _ hk)
  have hright : ∀ (S₁ : Finset (E ⊕ E)) (Bs' : List (Finset (E ⊕ E)))
      (lam : Tuple (A.globalIndex A.sharpCut) (S₁ :: Bs').length), Bs'.length + 1 ≤ r →
      (N.tupleRep A adaptedPerm (dir A (Bs'.length + 1) lam) Bs'
        (fun p => (Tuple.right lam p).1)).size ≤ A.liftCharge c r := fun S₁ Bs' lam hk => by
    have hadd := readBudget_left_add_right A.readVec (fun p => (lam p).1)
      (dir A (Bs'.length + 1) lam)
    have hle : readBudget A.readVec (fun p => (Tuple.right lam p).1)
        (dir A (Bs'.length + 1) lam) ≤ A.goodBudget (Bs'.length + 1) :=
      le_trans (le_trans (Nat.le_add_left _ _) (le_of_eq hadd.symm)) (hdir _ lam)
    exact ((N.size_tupleRep_le_bound A hA adaptedPerm _ Bs' _ (fun p => (lam (Sum.inr p)).2) _
      hle).trans (A.tupleSizeBound_mono_depth c Bs'.length _)).trans (hSB _ hk)
  have hcells : A.numCells ≤ A.liftCharge c r :=
    (numCells_le_tupleSizeBound A c 0 (A.goodBudget 0)).trans (hSB 0 (Nat.zero_le r))
  have hr1 : r + 1 ≤ A.liftCharge c r := succ_le_liftCharge A c r
  /-- Step 3: abbreviations; every factor is at most $X$. -/
  have hBlen : (descentBlocks blk).length = r := length_descentBlocks blk
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = descentBlocks blk := ⟨_, rfl⟩
  rw [← hBs] at hblk hBlen hD0
  have hcov : ∀ v, ∃ S ∈ Bs, v ∈ S := hBs ▸ descentBlocks_cover blk
  obtain ⟨S, hS⟩ : ∃ S, S = A.liftCharge c r := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = N.targetExpr.size := ⟨_, rfl⟩
  rw [← hS] at hSB hcard hown hleft hright hcells hr1 ⊢
  rw [← hD]
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ b * 2 ^ 2 ^ (d' + 1 + 1) * (S + 1) * (D + 2) := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = Kt + K₅ + 12 + 12 := ⟨_, rfl⟩
  rw [← hKm]
  have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hq1 : 1 ≤ 2 ^ 2 ^ (d' + 1 + 1) := Nat.one_le_two_pow
  have hXb : 2 ^ b ≤ X := by
    rw [hX]
    calc 2 ^ b = 2 ^ b * 1 * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hq1) (by omega)) (by omega)
  have hXq : 2 ^ 2 ^ (d' + 1 + 1) ≤ X := by
    rw [hX]
    calc 2 ^ 2 ^ (d' + 1 + 1) = 1 * 2 ^ 2 ^ (d' + 1 + 1) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 le_rfl) (by omega)) (by omega)
  have hXS2 : S + 2 ≤ X := by
    rw [hX]
    have h1 : S + 2 ≤ (S + 1) * (D + 2) := by nlinarith
    calc S + 2 ≤ 1 * 1 * (S + 1) * (D + 2) := by simpa using h1
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hq1) le_rfl) le_rfl
  have hXD : D + 2 ≤ X := by
    rw [hX]
    calc D + 2 = 1 * 1 * 1 * (D + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hq1) (by omega)) le_rfl
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  obtain ⟨T, hT⟩ : ∃ T, T = Km * X ^ (8 * Km) := ⟨_, rfl⟩
  have hcost : ∀ Ki Y : ℕ, Ki ≤ Km → Y ≤ X ^ 8 → Ki * Y ^ Ki ≤ T := fun Ki Y hK hY =>
    hT ▸ cost_le_pow hK hY hX1
  obtain ⟨hs, hhs⟩ : ∃ hs, hs = N.flatLevels A adaptedPerm A.sharpCut (dir A) Bs := ⟨_, rfl⟩
  rw [← hhs] at hD0
  /-- Step 4: the root, the terminal identity and the levels. -/
  have hroot : LRealizes (Certified.L.rootCert.gen N A adaptedPerm A.sharpCut Bs (dir A Bs.length))
      (∅ : Set (Judgement (E ⊕ E))) certDepth T
      ([] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)]) := by
    rw [hhs, headD_flatLevels]
    refine (LRealizes.root_cert U V E N (d' + 1) L A adaptedPerm A.sharpCut Bs
      (dir A Bs.length) S hπ hw hcov h0 (fun lam => hown Bs lam (by omega))).mono_cost
      (hcost _ _ (by omega) ?_)
    exact mul2_le_pow hX1 (by have := hcard Bs.length (by omega); omega) hXS2
  have hterm : LRealizes πt (∅ : Set (Judgement (E ⊕ E))) certDepth T
      ([] ⟹ᶜ [.eq N.targetExpr (hs.getLastD (.const 0))]) := by
    rw [hhs, getLastD_flatLevels]
    refine (hT0 S (fun lam => hown [] lam (Nat.zero_le r))).mono_cost (hcost _ _ (by omega) ?_)
    rw [← hD]
    exact mul5_le_pow hX1 hXq (by have := hcard 0 (Nat.zero_le r); omega) hXS2 (by omega) hXD
  have hlev : ∀ z ∈ levels N A θ ℓ hL Bs,
      LRealizes z.2 (∅ : Set (Judgement (E ⊕ E))) certDepth T z.1 := by
    intro z hz
    obtain ⟨S₁, Bs', hS₁, hlen', rfl⟩ := mem_levels N A θ ℓ hL hz
    dsimp only [level]
    refine (hK₅ U V E N (d' + 1) L A adaptedPerm A.sharpCut S₁ Bs' (dir A (Bs'.length + 1))
      (dir A Bs'.length) S θ ℓ hL hπ
      (fun lam => hown (S₁ :: Bs') lam (by simp only [List.length_cons]; omega))
      (fun lam => hleft S₁ Bs' lam (by omega)) (fun lam => hright S₁ Bs' lam (by omega))
      (fun mu => hown Bs' mu (by omega))).mono_cost (hcost _ _ (by omega) ?_)
    refine mul3_le_pow hX1 ((Nat.pow_le_pow_right (by norm_num) (hblk S₁ hS₁)).trans hXb)
      ?_ hXS2
    have := hcard (Bs'.length + 1) (by omega)
    simp only [List.length_cons]
    omega
  /-- Step 5: the descent. -/
  have hdepth : ∀ h ∈ hs, h.opDepth + 3 ≤ certDepth := by
    intro h hh
    rw [hhs] at hh
    obtain ⟨Bs', -, rfl⟩ := mem_flatLevels N A adaptedPerm A.sharpCut (dir A) hh
    have := N.opDepth_flatExpr_le A adaptedPerm A.sharpCut Bs' (dir A Bs'.length)
    simp only [certDepth]
    omega
  have hPdepth : N.targetExpr.opDepth ≤ certDepth := by
    have := N.opDepth_targetExpr_le
    simp only [certDepth]
    omega
  have hlen : hs.length = Bs.length + 1 := by rw [hhs, length_flatLevels]
  have hdes := hD0 hdepth hPdepth
  have hsizes : ∀ h ∈ hs, h.size ≤ S * (4 * S + 1) + 1 := by
    intro h hh
    rw [hhs] at hh
    obtain ⟨Bs', hlen', rfl⟩ := mem_flatLevels N A adaptedPerm A.sharpCut (dir A) hh
    have h1 := size_flatExpr_le N A adaptedPerm A.sharpCut Bs' (dir A Bs'.length) S
      (fun lam => hown Bs' lam (by omega))
    have h2 := hcard Bs'.length (by omega)
    have h3 : Fintype.card (Tuple (A.globalIndex A.sharpCut) Bs'.length) * (4 * S + 1)
        ≤ S * (4 * S + 1) := Nat.mul_le_mul_right _ h2
    omega
  have hsl : Expr.sizeList hs ≤ (r + 1) * (S * (4 * S + 1) + 1) := by
    have h := sizeList_map_le hs id _ hsizes
    rw [List.map_id, hlen, hBlen] at h
    exact h
  have hdescost : 12 * (2 ^ b * (Expr.sizeList hs + N.targetExpr.size + 2)) ^ 12 ≤ T := by
    refine hcost _ _ (by omega) ?_
    rw [← hD]
    have h1 : S * (4 * S + 1) + 1 ≤ 4 * (X * X) := by nlinarith
    have h2 : (r + 1) * (S * (4 * S + 1) + 1) ≤ X * (4 * (X * X)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : Expr.sizeList hs + D + 2 ≤ X ^ 6 := by
      have h4 : (8 : ℕ) ≤ X ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ X ^ 3 := Nat.pow_le_pow_left hX2 3
      have h5 : Expr.sizeList hs + D + 2 ≤ 5 * X ^ 3 := by
        have h6 : X ≤ X ^ 3 := by
          calc X = X ^ 1 := (pow_one X).symm
            _ ≤ X ^ 3 := Nat.pow_le_pow_right hX1 (by norm_num)
        have h7 : X * (4 * (X * X)) = 4 * X ^ 3 := by ring
        omega
      calc Expr.sizeList hs + D + 2 ≤ 5 * X ^ 3 := h5
        _ ≤ X ^ 3 * X ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = X ^ 6 := by ring
    calc 2 ^ b * (Expr.sizeList hs + D + 2) ≤ X * X ^ 6 := Nat.mul_le_mul hXb h3
      _ = X ^ 7 := by ring
      _ ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
  /-- Step 6: the chain rule over the root, the terminal identity and the levels. -/
  obtain ⟨Jr, hJr⟩ : ∃ Jr : Judgement (E ⊕ E),
      Jr = ([] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)]) := ⟨_, rfl⟩
  obtain ⟨Jt, hJt⟩ : ∃ Jt : Judgement (E ⊕ E),
      Jt = ([] ⟹ᶜ [.eq N.targetExpr (hs.getLastD (.const 0))]) := ⟨_, rfl⟩
  rw [← hJr, ← hJt] at hdes
  rw [← hJr] at hroot
  rw [← hJt] at hterm
  have hfst : (levels N A θ ℓ hL Bs).map Prod.fst = descentHyps Bs hs := by
    rw [hhs]; exact map_fst_levels N A θ ℓ hL Bs
  obtain ⟨zs, hzs⟩ : ∃ zs, zs =
      (Jr, Certified.L.rootCert.gen N A adaptedPerm A.sharpCut Bs (dir A Bs.length)) ::
      (Jt, πt) :: levels N A θ ℓ hL Bs := ⟨_, rfl⟩
  have hall : ∀ z ∈ zs,
      LRealizes z.2 (∅ : Set (Judgement (E ⊕ E))) certDepth ((fun _ => T) z.1) z.1 := by
    intro z hz
    rw [hzs] at hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hroot
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact hterm
      · exact hlev z hz
  have hzfst : zs.map Prod.fst = Jr :: Jt :: descentHyps Bs hs := by
    rw [hzs, List.map_cons, List.map_cons, hfst]
  have hsub : ({J | J ∈ descentHyps Bs hs} ∪ {Jr, Jt} : Set (Judgement (E ⊕ E)))
      ⊆ ∅ ∪ {J' | J' ∈ zs.map Prod.fst} := by
    intro J hJ
    rw [hzfst]
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, false_or, List.mem_cons] at hJ ⊢
    tauto
  have hfin := LRealizes.chain_list (H := (∅ : Set (Judgement (E ⊕ E)))) (c := certDepth)
    (J := [] ⟹ᶜ [.eq N.targetExpr (.const 0)]) zs (fun _ => T) hall (hdes.mono_hyps hsub)
  have hsum : ((zs.map Prod.fst).map fun _ => T).sum ≤ (r + 2) * T := by
    have hl : (zs.map Prod.fst).length = r + 2 := by
      rw [hzfst, ← hfst]
      simp only [List.length_cons, List.length_map, length_levels, hBlen]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hl]
  have hfin' := hfin.mono_cost (s' := (8 * Km + 1) * X ^ (8 * Km + 1)) (by
    calc ((zs.map Prod.fst).map fun _ => T).sum
          + 12 * (2 ^ b * (Expr.sizeList hs + N.targetExpr.size + 2)) ^ 12
        ≤ (r + 2) * T + T := Nat.add_le_add hsum hdescost
      _ = (r + 3) * T := by ring
      _ ≤ X * T := Nat.mul_le_mul_right _ (by omega)
      _ = Km * X ^ (8 * Km + 1) := by rw [hT]; ring
      _ ≤ (8 * Km + 1) * X ^ (8 * Km + 1) := Nat.mul_le_mul_right _ (by omega))
  subst hzs hJr hJt hhs hBs
  unfold Certified.L.networkLiftCore.gen
  exact hfin'

open L.networkLift in
/-- **`prop:abstractlift` for the network, with the list named** (general form). -/
@[blueprint "uni:ilev-lrealizes-network-lift-cert-at"
  (statement := /-- \textbf{\texttt{prop:abstractlift} for a network, with the list named}
    (any types, enumerations and layout views). There is an absolute constant $K$ such that
    for every Boolean incidence network with $P\equiv0$, every atlas with words in
    $[L]^{d'+1}$ bounded with a constant $c$, every enumeration of the orbits, of the global
    indices, of the tuples and of the records, every family of layout views of the physical
    layouts along one numbering $\theta$, and every ordered partition of the endpoint bits
    into $r$ descent blocks of at most $b$ bits, the generator realizes
    $\mathsf{Cert}[c_\ast,\ K\,(2^b\,2^{2^{d'+2}}\,(S+1)\,(|[\![P]\!]|+2))^K]\vdash\
    \Rightarrow[\![P]\!]=\underline0$; $K=8(K_7+K_5+12+12)+1$ for the constants of the realized
    terminal and lifting statements. -/)]
theorem LRealizes.network_lift_cert_at : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃)
    [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq U]
    [DecidableEq V] [DecidableEq E] (N : Network U V E) (d' L c r b : ℕ)
    (A : Atlas.Atlas N.toBigraph (d' + 1) L) (os : List A.Orbit)
    [FinEnum ↥(A.globalIndex A.sharpCut)] [∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k)]
    [∀ (s : Fin (d' + 1)) (lam : A.Index), FinEnum ↥(A.records s lam)]
    [∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k), FinEnum ↥(A.tupleRecords s lam)]
    (blk : E ⊕ E → Fin r) (θ : E ⊕ E → ℕ) (ℓ : Fin (d' + 1) → LView)
    (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s)),
    IsEnum os → A.Bounded c → (∀ S ∈ descentBlocks blk, S.card ≤ b) →
    (∀ ξ, N.target ξ = 0) →
    LRealizes (Certified.L.networkLiftAt.gen N A os blk θ ℓ hL) (∅ : Set (Judgement (E ⊕ E)))
      certDepth
      (K * (2 ^ b * 2 ^ 2 ^ (d' + 1 + 1) * (A.liftCharge c r + 1) * (N.targetExpr.size + 2))
        ^ K)
      ([] ⟹ᶜ [.eq N.targetExpr (.const 0)]) := by
  obtain ⟨K₇, hK₇⟩ := LRealizes.terminal_cert.{u₁, u₂, u₃}
  obtain ⟨K₅, hcore⟩ := LRealizes.network_lift_core.{u₁, u₂, u₃}
  refine ⟨8 * (K₇ + K₅ + 12 + 12) + 1, fun U V E _ _ _ _ _ _ _ _ _ N d' L c r b A os _ _ _ _
    blk θ ℓ hL hos hA hblk h0 => ?_⟩
  have hgen : Certified.L.networkLiftAt.gen N A os blk θ ℓ hL =
      Certified.L.networkLiftCore.gen N A blk θ ℓ hL
        (Certified.L.term.genR id N A adaptedPerm A.sharpCut os (enum _) (dir A 0)
          (fun lam ω => orbRecsL (ω.signature.dirIndex (dir A 0 (Tuple.single lam))) (lam.1 ω))
          (fun _ => enum _) (fun _ => enum _) (enum _))
        (Cert.L.descent.gen ((descentBlocks blk).map fun S => (enum S).map Subtype.val)
          (N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)) N.targetExpr) :=
    rfl
  rw [hgen]
  refine hcore K₇ U V E N d' L c r b A blk θ ℓ hL _ _ hA hblk h0 (fun Smax hS => ?_)
    (fun hdep hP => ?_)
  · have h := hK₇ U V E N (d' + 1) L A os hos adaptedPerm A.sharpCut (enum _)
      (isEnum_enum _) (dir A 0) _ (fun lam ω => isEnumOf_orbRecsL _ _)
      (fun _ => enum _) (fun _ => isEnum_enum _) (fun _ => enum _) (fun _ => isEnum_enum _)
      (enum _) (isEnum_enum _) Smax isAdaptedFamily_adaptedPerm (fun _ => le_rfl) hS
    rw [flatExprL_enum] at h
    exact h
  · exact LRealizes.descent_cert _ _ _ b certDepth (by rw [length_flatLevels]) hblk hdep hP

/-! ## Tools of the renaming to numbers and back -/

section RenameBack

variable {V : Type u} {W : Type u₁}

@[blueprint "uni:ilev-atom-rename-left-inv"
  (statement := /-- Renaming an atom along $f$ and then along a left inverse of $f$ is the
    identity. -/)]
theorem atom_rename_rename_of_leftInverse {f : V → W} {g : W → V} (hgf : ∀ x, g (f x) = x)
    (P : Atom V) : (P.rename f).rename g = P := by
  cases P with
  | lit v b => simp [Atom.rename, hgf]
  | eq a b => simp only [Atom.rename, rename_rename_of_leftInverse hgf]
  | nonneg a => simp only [Atom.rename, rename_rename_of_leftInverse hgf]

@[blueprint "uni:ilev-judgement-rename-left-inv"
  (statement := /-- Renaming a judgement along $f$ and then along a left inverse of $f$ is the
    identity. -/)]
theorem judgement_rename_rename_of_leftInverse {f : V → W} {g : W → V}
    (hgf : ∀ x, g (f x) = x) (J : Judgement V) : (J.rename f).rename g = J := by
  have h : (Atom.rename g ∘ Atom.rename f : Atom V → Atom V) = id :=
    funext (atom_rename_rename_of_leftInverse hgf)
  cases J
  simp only [Judgement.rename, List.map_map, h, List.map_id]

@[blueprint "uni:ilev-sizelist-map-rename"
  (statement := /-- Renaming does not change the total size of a list of expressions. -/)]
theorem sizeList_map_rename (θ : V → W) :
    ∀ l : List (Expr V), Expr.sizeList (l.map (Expr.rename θ)) = Expr.sizeList l
  | [] => rfl
  | e :: l => by
    simp only [List.map_cons, Expr.sizeList, Expr.size_rename, sizeList_map_rename θ l]

@[blueprint "uni:ilev-headd-map-rename"
  (statement := /-- The first entry (default $\underline0$) of a renamed list is the renamed
    first entry. -/)]
theorem headD_map_rename (θ : V → W) (l : List (Expr V)) :
    (l.map (Expr.rename θ)).headD (.const 0) = (l.headD (.const 0)).rename θ := by
  cases l <;> rfl

@[blueprint "uni:ilev-getlastd-map-rename"
  (statement := /-- The last entry of a renamed list is the renamed last entry. -/)]
theorem getLastD_map_rename (θ : V → W) :
    ∀ (l : List (Expr V)) (d : Expr V),
      (l.map (Expr.rename θ)).getLastD (d.rename θ) = (l.getLastD d).rename θ
  | [], _ => rfl
  | a :: l, _ => by
    simp only [List.map_cons, List.getLastD_cons]
    exact getLastD_map_rename θ l a

@[blueprint "uni:ilev-rename-descent-hyps-l"
  (statement := /-- For an injective renaming: the renamed adjacent-level judgements of lists
    are those of the renamed lists and the renamed level expressions. -/)]
theorem map_rename_descentHypsL [DecidableEq V] [DecidableEq W] {θ : V → W}
    (hθ : Function.Injective θ) :
    ∀ (Ls : List (List V)) (hs : List (Expr V)),
      (descentHypsL Ls hs).map (Judgement.rename θ) =
        descentHypsL (Ls.map (List.map θ)) (hs.map (Expr.rename θ))
  | [], _ => by simp [descentHypsL]
  | _ :: _, [] => rfl
  | _ :: _, [_] => rfl
  | xs :: Ls, h :: h' :: hs => by
    have ih := map_rename_descentHypsL hθ Ls (h' :: hs)
    simp only [List.map_cons] at ih
    simp only [descentHypsL, List.map_cons, Judgement.rename_mk, List.map_nil, Atom.rename_eq,
      rename_sqSumL hθ, ih]

/-- The clamp of a list at the depth `certDepth`. -/
@[blueprint "uni:ilev-clamp-d"
  (statement := /-- The clamp of a list of steps at the operation depth $c_\ast$: the list if
    its depth is at most $c_\ast$, the empty list otherwise. -/)]
def clampD (t : List (FStep V)) : List (FStep V) :=
  if FCert.depth t ≤ certDepth then t else []

@[blueprint "uni:ilev-clamp-d-of-lrealizes"
  (statement := /-- On a list that realizes a judgement at depth $c_\ast$ the clamp is the
    identity. -/)]
theorem clampD_of_lrealizes [DecidableEq V] {π : List (FStep V)} {H : Set (Judgement V)}
    {s : ℕ} {J : Judgement V} (h : LRealizes π H certDepth s J) : clampD π = π :=
  by simp [clampD, h.2.2.2.1]

end RenameBack

section Unbit

variable {nE : ℕ}

/-- A left inverse of `bitNum nE`. -/
@[blueprint "uni:ilev-unbit"
  (statement := /-- A left inverse of the numbering of the endpoint bits ($n_E\ge1$):
    $n\mapsto x_n$ for $n<n_E$, $n\mapsto y_{(n-n_E)\bmod n_E}$ otherwise. -/)]
def unbit (hE : 0 < nE) (n : ℕ) : Fin nE ⊕ Fin nE :=
  if h : n < nE then .inl ⟨n, h⟩ else .inr ⟨(n - nE) % nE, Nat.mod_lt _ hE⟩

@[blueprint "uni:ilev-unbit-bitnum"
  (statement := /-- $\mathrm{unbit}(\mathrm{bitNum}(x))=x$. -/)]
theorem unbit_bitNum (hE : 0 < nE) (x : Fin nE ⊕ Fin nE) : unbit hE (bitNum nE x) = x := by
  rcases x with ⟨e, he⟩ | ⟨e, he⟩
  · simp [unbit, bitNum, he]
  · have h1 : ¬ (nE + e < nE) := by omega
    simp [unbit, bitNum, h1, Nat.mod_eq_of_lt he]

end Unbit

/-! ## The terminal identity renamed to numbers -/

/-- **`lem:terminal`, certified, renamed along any numbering** (the cost of
`LRealizes.terminal_cert`). -/
@[blueprint "uni:ilev-terminal-cert-rename"
  (statement := /-- \textbf{Certified terminal expansion, renamed.} There is an absolute
    constant $K$ such that, under the hypotheses of the realized \texttt{lem:terminal}, for
    every numbering $\theta$ of the endpoint bits the generator renamed along $\theta$ realizes
    the renamed judgement $\Rightarrow[\![P]\!]^\theta=\mathrm{Flat}^\theta$ with cost
    $K\,\bigl(2^{2^{d+1}}(|\Lambda|+1)(S_{\max}+2)(N_{\mathrm{cells}}+1)(|[\![P]\!]|+2)
    \bigr)^K$. -/)]
theorem LRealizes.terminal_cert_rename : ∃ K : ℕ, ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃)
    [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq U]
    [DecidableEq V] [DecidableEq E] (N : Network U V E) (d ℓ : ℕ)
    (A : Atlas.Atlas N.toBigraph d ℓ) (os : List A.Orbit), IsEnum os →
    ∀ (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (lams : List ↥(A.globalIndex w)), IsEnum lams →
    ∀ (dir : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length → Fin d)
    (rlF : ∀ (_ : ↥(A.globalIndex w)) (ω : A.Orbit), List (OrbitRec (A.orbitDim ω))),
    (∀ lam ω, IsEnumOf
      (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)) (rlF lam ω)) →
    ∀ (rhosF : ∀ lam : ↥(A.globalIndex w), List ↥(A.records (dir (Tuple.single lam)) lam.1)),
    (∀ lam, IsEnum (rhosF lam)) →
    ∀ (trlF : ∀ lam : Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length,
      List ↥(A.tupleRecords (dir lam) fun p => (lam p).1)),
    (∀ lam, IsEnum (trlF lam)) →
    ∀ (tus : List (Tuple (A.globalIndex w) ([] : List (Finset (E ⊕ E))).length)),
    IsEnum tus → ∀ (Smax : ℕ) (θ : E ⊕ E → ℕ),
    IsAdaptedFamily π → (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) →
    (∀ lam, (N.tupleRep A π (dir lam) [] (fun p => (lam p).1)).size ≤ Smax) →
    LRealizes (Certified.L.term.genR θ N A π w os lams dir rlF rhosF trlF tus)
      (∅ : Set (Judgement ℕ)) certDepth
      (K * (2 ^ 2 ^ (d + 1) * (Fintype.card (Tuple (A.globalIndex w) 0) + 1) * (Smax + 2)
        * (A.numCells + 1) * (N.targetExpr.size + 2)) ^ K)
      (([] ⟹ᶜ [.eq N.targetExpr (flatExprL N A π w dir trlF tus)]).rename θ) := by
  have hp : Order.PolyBdd fun B => termCost (80 * B ^ 5) :=
    polyBdd_comp termCost_polyBdd ((Order.PolyBdd.const 80).mul (Order.PolyBdd.id.pow 5))
  obtain ⟨K, hK⟩ := hp
  refine ⟨K, fun U V E _ _ _ _ _ _ _ _ _ N d ℓ A os hos π w lams hlams dir rlF hrl rhosF hrhos
    trlF htrl tus htus Smax θ hπ hw hS => ?_⟩
  have hcard : Fintype.card (Tuple (A.globalIndex w) 0) = Fintype.card ↥(A.globalIndex w) := by
    rw [Tuple.card]
    simp
  have hT : 1 ≤ 2 ^ 2 ^ (d + 1) := Nat.one_le_two_pow
  obtain ⟨h1, h2, h3, h4, h5⟩ := le_mul5 hT
    (Nat.le_add_left 1 (Fintype.card (Tuple (A.globalIndex w) 0)))
    (show 1 ≤ Smax + 2 by omega) (Nat.le_add_left 1 A.numCells)
    (show 1 ≤ N.targetExpr.size + 2 by omega)
  have hX : 1 ≤ 2 ^ 2 ^ (d + 1) * (Fintype.card (Tuple (A.globalIndex w) 0) + 1) * (Smax + 2)
      * (A.numCells + 1) * (N.targetExpr.size + 2) := le_trans hT h1
  exact (LRealizes.terminal_core_rename N A hos π w hlams dir hrl hrhos htrl htus θ
    (H := (∅ : Set (Judgement ℕ))) (c := certDepth) hπ hw hS (by unfold certDepth; omega) h1
    (by rw [← hcard]; exact h2) h3 h4 h5).mono_cost (hK _ hX)

/-! ## At the network over numbered types: the fixed instances -/

section Fin

variable {nU nV nE : ℕ}

open L.networkLift in
/-- **The generator of `network_lift_cert` at the network**, with the fixed instances; the
terminal identity and the descent are computed at numbers and renamed back. -/
@[blueprint "uni:ilev-network-lift-gen"
  (statement := /-- \textbf{The generator of \texttt{prop:abstractlift} for a network over
    numbered types} ($n_E\ge1$): the chain at the enumerations of every existing certificate
    (orbits $\mathrm{orbA}$, global indices and tuples by products, records
    $\mathrm{recordsEnumL}$, $\mathrm{tupleRecordsEnumL}$) and the layout views
    $\mathrm{bitView}$ along the numbering of the endpoint bits; the lists of the terminal
    identity and of the descent are computed on the data renamed by $\mathrm{bitNum}$, clamped
    at the depth $c_\ast$ and renamed back by $\mathrm{unbit}$. The orbit enumeration needs an
    atlas without a copy of a signature of no wire ($h_c$). -/)]
noncomputable def L.networkLift.gen (N : Network (Fin nU) (Fin nV) (Fin nE)) {d' L : ℕ}
    (A : Atlas.Atlas N.toBigraph (d' + 1) L)
    (hc : ∀ σ, (∀ e, sigA N A e ≠ σ) → A.copies σ = 0) (hE : 0 < nE) {r : ℕ}
    (blk : Fin nE ⊕ Fin nE → Fin r) : List (FStep (Fin nE ⊕ Fin nE)) :=
  letI : FinEnum A.Orbit := orbEnumL N A hc
  letI : FinEnum ↥(A.globalIndex A.sharpCut) := Enum.globalIndexEnum A A.sharpCut
  letI : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k) := fun k => Enum.tupleEnum _ k
  letI : ∀ (s : Fin (d' + 1)) (lam : A.Index), FinEnum ↥(A.records s lam) :=
    fun s lam => recordsEnumL A (isEnum_orbA hc) s lam
  letI : ∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k),
      FinEnum ↥(A.tupleRecords s lam) := fun s _ lam => tupleRecordsEnumL A (isEnum_orbA hc) s lam
  Certified.L.networkLiftCore.gen N A blk (bitNum nE) (bitView N A) (layoutIs_bitView N A)
    (Cert.L.rename.gen (unbit hE) (clampD (Certified.L.term.genR (bitNum nE) N A adaptedPerm
      A.sharpCut (orbA N A) (enum _) (dir A 0)
      (fun lam ω => orbRecsL (ω.signature.dirIndex (dir A 0 (Tuple.single lam))) (lam.1 ω))
      (fun _ => enum _) (fun _ => enum _) (enum _))))
    (Cert.L.rename.gen (unbit hE) (clampD (Cert.L.descent.gen
      ((descentBlocks blk).map fun S => ((enum S).map Subtype.val).map (bitNum nE))
      ((N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)).map
        (Expr.rename (bitNum nE))) (N.targetExpr.rename (bitNum nE)))))

open L.networkLift in
@[blueprint "uni:ilev-network-lift-gen-eq"
  (statement := /-- \textbf{Closed form of the generator over numbered types}: the root, the
    terminal identity at numbers (clamped, renamed back), the levels and the descent at
    numbers (clamped, renamed back), concatenated, at the fixed instances. -/)]
theorem L.networkLift.gen_eq (N : Network (Fin nU) (Fin nV) (Fin nE)) {d' L : ℕ}
    (A : Atlas.Atlas N.toBigraph (d' + 1) L)
    (hc : ∀ σ, (∀ e, sigA N A e ≠ σ) → A.copies σ = 0) (hE : 0 < nE) {r : ℕ}
    (blk : Fin nE ⊕ Fin nE → Fin r) :
    Certified.L.networkLift.gen N A hc hE blk =
      letI : FinEnum A.Orbit := orbEnumL N A hc
      letI : FinEnum ↥(A.globalIndex A.sharpCut) := Enum.globalIndexEnum A A.sharpCut
      letI : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k) := fun k => Enum.tupleEnum _ k
      letI : ∀ (s : Fin (d' + 1)) (lam : A.Index), FinEnum ↥(A.records s lam) :=
        fun s lam => recordsEnumL A (isEnum_orbA hc) s lam
      letI : ∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k),
          FinEnum ↥(A.tupleRecords s lam) :=
        fun s _ lam => tupleRecordsEnumL A (isEnum_orbA hc) s lam
      Certified.L.rootCert.gen N A adaptedPerm A.sharpCut (descentBlocks blk)
          (dir A (descentBlocks blk).length) ++
        (Cert.L.rename.gen (unbit hE) (clampD (Certified.L.term.genR (bitNum nE) N A
          adaptedPerm A.sharpCut (orbA N A) (enum _) (dir A 0)
          (fun lam ω => orbRecsL (ω.signature.dirIndex (dir A 0 (Tuple.single lam))) (lam.1 ω))
          (fun _ => enum _) (fun _ => enum _) (enum _))) ++
        ((levels N A (bitNum nE) (bitView N A) (layoutIs_bitView N A)
          (descentBlocks blk)).flatMap Prod.snd ++
        Cert.L.rename.gen (unbit hE) (clampD (Cert.L.descent.gen
          ((descentBlocks blk).map fun S => ((enum S).map Subtype.val).map (bitNum nE))
          ((N.flatLevels A adaptedPerm A.sharpCut (dir A) (descentBlocks blk)).map
            (Expr.rename (bitNum nE))) (N.targetExpr.rename (bitNum nE)))))) :=
  by
  let : FinEnum A.Orbit := orbEnumL N A hc
  let : FinEnum ↥(A.globalIndex A.sharpCut) := Enum.globalIndexEnum A A.sharpCut
  let : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k) := fun k => Enum.tupleEnum _ k
  let : ∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k),
      FinEnum ↥(A.tupleRecords s lam) := fun s _ lam => tupleRecordsEnumL A (isEnum_orbA hc) s lam
  exact Certified.L.networkLiftCore.gen_eq N A blk (bitNum nE) (bitView N A)
    (layoutIs_bitView N A) _ _

/-- **`prop:abstractlift` for the network, with the list named**, at the fixed instances. -/
@[blueprint "uni:ilev-lrealizes-network-lift-cert"
  (statement := /-- \textbf{\texttt{prop:abstractlift} for a network over numbered types, with
    the list named.} There is an absolute constant $K$ such that for every network over
    $\{0,\dots,n_U-1\}$, $\{0,\dots,n_V-1\}$, $\{0,\dots,n_E-1\}$, $n_E\ge1$, with
    $P\equiv0$, every atlas with words in $[L]^{d'+1}$ bounded with a constant $c$ and
    without a copy of a signature of no wire, and every ordered partition of the endpoint
    bits into $r$ descent blocks of at most $b$ bits, the generator at the fixed instances
    realizes $\mathsf{Cert}[c_\ast,\ K\,(2^b\,2^{2^{d'+2}}\,(S+1)\,(|[\![P]\!]|+2))^K]\vdash\
    \Rightarrow[\![P]\!]=\underline0$; $K=8(K_7'+K_5+12+12)+1$ with $K_7'$ the constant of
    the renamed terminal statement. -/)]
theorem LRealizes.network_lift_cert : ∃ K : ℕ, ∀ (nU nV nE : ℕ)
    (N : Network (Fin nU) (Fin nV) (Fin nE)) (d' L c r b : ℕ)
    (A : Atlas.Atlas N.toBigraph (d' + 1) L)
    (hc : ∀ σ, (∀ e, sigA N A e ≠ σ) → A.copies σ = 0) (hE : 0 < nE)
    (blk : Fin nE ⊕ Fin nE → Fin r),
    A.Bounded c → (∀ S ∈ descentBlocks blk, S.card ≤ b) → (∀ ξ, N.target ξ = 0) →
    LRealizes (Certified.L.networkLift.gen N A hc hE blk)
      (∅ : Set (Judgement (Fin nE ⊕ Fin nE))) certDepth
      (K * (2 ^ b * 2 ^ 2 ^ (d' + 1 + 1) * (A.liftCharge c r + 1) * (N.targetExpr.size + 2))
        ^ K)
      ([] ⟹ᶜ [.eq N.targetExpr (.const 0)]) := by
  obtain ⟨K₇, hK₇⟩ := LRealizes.terminal_cert_rename.{0, 0, 0}
  obtain ⟨K₅, hcore⟩ := LRealizes.network_lift_core.{0, 0, 0}
  refine ⟨8 * (K₇ + K₅ + 12 + 12) + 1, fun nU nV nE N d' L c r b A hc hE blk hA hblk h0 => ?_⟩
  let : FinEnum A.Orbit := orbEnumL N A hc
  let : FinEnum ↥(A.globalIndex A.sharpCut) := Enum.globalIndexEnum A A.sharpCut
  let : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k) := fun k => Enum.tupleEnum _ k
  let : ∀ (s : Fin (d' + 1)) (lam : A.Index), FinEnum ↥(A.records s lam) :=
    fun s lam => recordsEnumL A (isEnum_orbA hc) s lam
  let : ∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k),
      FinEnum ↥(A.tupleRecords s lam) := fun s _ lam => tupleRecordsEnumL A (isEnum_orbA hc) s lam
  have hbn : ∀ x, unbit hE (bitNum nE x) = x := unbit_bitNum hE
  have hgen : Certified.L.networkLift.gen N A hc hE blk =
      Certified.L.networkLiftCore.gen N A blk (bitNum nE) (bitView N A) (layoutIs_bitView N A)
        (Cert.L.rename.gen (unbit hE) (clampD (Certified.L.term.genR (bitNum nE) N A adaptedPerm
          A.sharpCut (orbA N A) (enum _) (Certified.L.networkLift.dir A 0)
          (fun lam ω => orbRecsL (ω.signature.dirIndex
            (Certified.L.networkLift.dir A 0 (Tuple.single lam))) (lam.1 ω))
          (fun _ => enum _) (fun _ => enum _) (enum _))))
        (Cert.L.rename.gen (unbit hE) (clampD (Cert.L.descent.gen
          ((descentBlocks blk).map fun S => ((enum S).map Subtype.val).map (bitNum nE))
          ((N.flatLevels A adaptedPerm A.sharpCut (Certified.L.networkLift.dir A)
            (descentBlocks blk)).map (Expr.rename (bitNum nE)))
          (N.targetExpr.rename (bitNum nE))))) := rfl
  rw [hgen]
  refine hcore K₇ (Fin nU) (Fin nV) (Fin nE) N d' L c r b A blk (bitNum nE) (bitView N A)
    (layoutIs_bitView N A) _ _ hA hblk h0 (fun Smax hS => ?_) (fun hdep hP => ?_)
  · /- The terminal identity: at numbers, clamped, renamed back. -/
    have h1 := hK₇ (Fin nU) (Fin nV) (Fin nE) N (d' + 1) L A (orbA N A) (isEnum_orbA hc)
      adaptedPerm A.sharpCut (enum _) (isEnum_enum _) (Certified.L.networkLift.dir A 0) _
      (fun lam ω => isEnumOf_orbRecsL _ _) (fun _ => enum _) (fun _ => isEnum_enum _)
      (fun _ => enum _) (fun _ => isEnum_enum _) (enum _) (isEnum_enum _) Smax (bitNum nE)
      isAdaptedFamily_adaptedPerm (fun _ => le_rfl) hS
    have h2 := h1.rename_of_hyps (unbit hE) (H' := (∅ : Set (Judgement (Fin nE ⊕ Fin nE))))
      fun _ h => absurd h (Set.notMem_empty _)
    rw [judgement_rename_rename_of_leftInverse hbn, flatExprL_enum] at h2
    rw [clampD_of_lrealizes h1]
    exact h2
  · /- The descent: at numbers, clamped, renamed back. -/
    have hinj : Function.Injective (bitNum nE) := bitNum_injective
    obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = descentBlocks blk := ⟨_, rfl⟩
    obtain ⟨hs, hhs⟩ : ∃ hs,
        hs = N.flatLevels A adaptedPerm A.sharpCut (Certified.L.networkLift.dir A) Bs :=
      ⟨_, rfl⟩
    rw [← hBs] at hblk hdep ⊢
    rw [← hhs] at hdep ⊢
    have hlen : hs.length = Bs.length + 1 := by rw [hhs, length_flatLevels]
    have h1 := LRealizes.descent_cert_list
      (Bs.map fun S => ((enum S).map Subtype.val).map (bitNum nE))
      (hs.map (Expr.rename (bitNum nE))) (N.targetExpr.rename (bitNum nE)) b certDepth
      (by simp only [List.length_map]; exact hlen)
      (fun xs hxs => by
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hxs
        rw [List.length_map, length_enum_map_val]
        exact hblk S hS)
      (fun h hh => by
        obtain ⟨h', hh', rfl⟩ := List.mem_map.1 hh
        rw [Expr.opDepth_rename]
        exact hdep h' hh')
      (by rw [Expr.opDepth_rename]; exact hP)
    have e : descentHypsL (Bs.map fun S => ((enum S).map Subtype.val).map (bitNum nE))
        (hs.map (Expr.rename (bitNum nE))) =
          (descentHyps Bs hs).map (Judgement.rename (bitNum nE)) := by
      rw [descentHyps_eq_descentHypsL, map_rename_descentHypsL hinj, List.map_map]
      rfl
    have h2 := h1.rename_of_hyps (unbit hE)
      (H' := {J | J ∈ descentHyps Bs hs} ∪
        {[] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)],
          [] ⟹ᶜ [.eq N.targetExpr (hs.getLastD (.const 0))]}) (by
      intro J' hJ'
      rcases hJ' with hJ' | hJ'
      · have hJ'' : J' ∈ descentHypsL
            (Bs.map fun S => ((enum S).map Subtype.val).map (bitNum nE))
            (hs.map (Expr.rename (bitNum nE))) := hJ'
        rw [e] at hJ''
        obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hJ''
        left
        rw [judgement_rename_rename_of_leftInverse hbn]
        exact hJ
      · rcases hJ' with rfl | rfl
        · right; left
          rw [headD_map_rename]
          exact judgement_rename_rename_of_leftInverse hbn
            ([] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)])
        · right; right
          have hl := getLastD_map_rename (bitNum nE) hs (.const 0)
          change (hs.map (Expr.rename (bitNum nE))).getLastD (.const 0) = _ at hl
          rw [hl]
          exact judgement_rename_rename_of_leftInverse hbn
            ([] ⟹ᶜ [.eq N.targetExpr (hs.getLastD (.const 0))]))
    have ej : ([] ⟹ᶜ [.eq (N.targetExpr.rename (bitNum nE)) (.const 0)]).rename (unbit hE)
        = ([] ⟹ᶜ [.eq N.targetExpr (.const 0)] : Judgement (Fin nE ⊕ Fin nE)) :=
      judgement_rename_rename_of_leftInverse hbn ([] ⟹ᶜ [.eq N.targetExpr (.const 0)])
    rw [ej, sizeList_map_rename, Expr.size_rename] at h2
    rw [clampD_of_lrealizes h1]
    exact h2

end Fin

/-! ## The library's statement recovered -/

open scoped ClassicalEnum in
/-- **`prop:abstractlift` for the network, recovered** from the general form, at the classical
enumerations, the canonical layout views and `d = d' + 1`. -/
example : type_of% @network_lift_cert.{u₁, u₂, u₃} := by
  obtain ⟨K, h⟩ := LRealizes.network_lift_cert_at.{u₁, u₂, u₃}
  refine ⟨K, fun U V E _ _ _ _ _ _ _ _ _ N d L c r b A blk hA hd hblk h0 => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  exact (h U V E N d' L c r b A (enum A.Orbit) blk LiftU.canonTheta
    (fun s => LiftU.canonView (A.physLayout s)) (fun s => LiftU.layoutIs_canon _)
    (isEnum_enum _) hA hblk h0).derives

end Certified

end TC0SubExp
