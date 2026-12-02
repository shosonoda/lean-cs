import TC0SubExp.Uniform.Cert.Levels
import TC0SubExp.Uniform.Side.LiftDataCert
import TC0SubExp.Uniform.Side.TermDataCert
import TC0SubExp.Uniform.Cert.DescentCert
import TC0SubExp.Uniform.Cert.DescentRootCert
import TC0SubExp.Uniform.Cert.RenameCert
import TC0SubExp.Uniform.Side.TupleEnumFCert
import TC0SubExp.Uniform.Cert.OccNetCert

/-!
# The certificate of the network theorem of the lifting (stage U5, part I-lev, stage 2)

The end certificate of `Certified.L.networkLift.gen` (`Uniform/Cert/Levels.lean`).
-/

namespace TC0SubExp

open Uniform.Side CertFO Certified Lift Kernel Cert

/-! ## The flat levels with the caps of the levels only -/

section FlatLe

open TC0SubExp.Atlas

@[blueprint "uni:ilevc-img-flat-levels-f-le"
  (statement := /-- \textbf{The flat expressions of the levels in closed form, with the caps of
    the levels only.} As `uni:gtup-img-flat-levels-f`, with the cap on the families of records
    required only for the tuples of length $2^k$, $k\le|\mathbf{Bs}|$. -/)]
theorem img_flatLevelsF_le {nU nV nE d L : ℕ} (N : Network (Fin nU) (Fin nV) (Fin nE))
    (A : Atlas.Atlas N.toBigraph d L) {w : NetView} (hw : NetIs N w) {ad : AtlasData}
    (ha : AtlasIs N A ad) (wc : A.Orbit → ℕ) (dir : (k : ℕ) → Tuple ↥(A.globalIndex wc) k → Fin d)
    (dirF : List (List (ℕ × List ℕ)) → ℕ)
    (hdir : ∀ k lam, dirF (encT A (orbA N A) lam) = dir k lam) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (htag : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex wc).card ≤ pad)
    (hpad' : ∀ (s : Fin d) (g : Fin L), 2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)} (hB : BsIs Bs BsF)
    (hS : ∀ k lam, k ≤ Bs.length →
      (A.tupleRecords (dir k lam) fun p => (lam p).1).card ≤ S)
    (hT : (A.globalIndex wc).card ^ 2 ^ Bs.length ≤ pad) (hk : 2 ^ Bs.length ≤ pad)
    (hn : ∀ i, Fintype.card (TreeVar (Bs.drop i)) ≤ pad)
    (hg : ∀ i (s : Fin d) (g : Fin L), 2 ^ A.summedBits s (Bs.drop i) g ≤ pad) :
    letI : FinEnum A.Orbit := orbEnumL N A ha.2.2.2.2
    letI : FinEnum ↥(A.globalIndex wc) := Enum.globalIndexEnum A wc
    letI : ∀ k, FinEnum (Tuple ↥(A.globalIndex wc) k) := fun k => Enum.tupleEnum _ k
    letI : ∀ k (lam : Tuple ↥(A.globalIndex wc) k),
        FinEnum ↥(A.tupleRecords (dir k lam) fun p => (lam p).1) := fun k lam =>
      tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) (dir k lam) _
    (N.flatLevels A adaptedPerm wc dir Bs).map (fun e => (ofExpr e).map (bitNum nE)) =
      flatLevelsF pad S L w ad dirF
        (globalIndexF pad ((orbA N A).map fun ω => (A.orbitDim ω, wc ω))) BsF := by
  induction Bs generalizing BsF with
  | nil =>
    cases hB
    have h := img_flatExprF N A hw ha wc (Bs := []) (BsF := []) List.Forall₂.nil (dir 0) dirF
      (hdir 0) hpad hpad2 htag hcard hT hk (hn 0) hpad' (hg 0)
      (fun lam => hS 0 lam (Nat.zero_le _))
    simp only [Network.flatLevels, List.map_cons, List.map_nil]
    rw [h]
    rfl
  | cons B Bs ih =>
    cases hB with
    | cons hB1 hB2 =>
    rename_i l BsF'
    have hlen : BsF'.length = Bs.length := hB2.length_eq.symm
    have hcard1 : 1 ≤ (A.globalIndex wc).card ∨ (A.globalIndex wc).card = 0 := by omega
    have hT' : (A.globalIndex wc).card ^ 2 ^ Bs.length ≤ pad := by
      refine le_trans ?_ hT
      rcases hcard1 with h1 | h0
      · exact Nat.pow_le_pow_right h1 (Nat.pow_le_pow_right (by norm_num) (by simp))
      · rw [h0, Nat.zero_pow (by positivity), Nat.zero_pow (by positivity)]
    have hk' : 2 ^ Bs.length ≤ pad :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by simp)) hk
    have h := img_flatExprF N A hw ha wc (Bs := B :: Bs) (BsF := l :: BsF')
      (List.Forall₂.cons hB1 hB2) (dir (Bs.length + 1)) dirF (hdir _) hpad hpad2 htag hcard
      hT hk (hn 0) hpad' (hg 0) (fun lam => hS _ lam le_rfl)
    simp only [Network.flatLevels, List.map_cons]
    rw [flatLevelsF_cons, h,
      ih hB2 (fun k lam hk => hS k lam (by simp only [List.length_cons]; omega))
      hT' hk' (fun i => hn (i + 1)) (fun i => hg (i + 1)), hlen]
    rfl

@[blueprint "uni:ilevc-img-flat-levels-f-sharp-le"
  (statement := /-- \textbf{The flat levels of the construction in closed form, with the caps of
    the levels only} (`uni:gtup-img-flat-levels-f-sharp` with the cap required for the lengths
    $k\le|\mathbf{Bs}|$ only). -/)]
theorem img_flatLevelsF_sharp_le {nU nV nE d' L : ℕ} (N : Network (Fin nU) (Fin nV) (Fin nE))
    (A : Atlas.Atlas N.toBigraph (d' + 1) L) {w : NetView} (hw : NetIs N w)
    {ad : AtlasData} (ha : AtlasIs N A ad) {pad S : ℕ}
    (hpad : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad)
    (hpad2 : ∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad)
    (htag : ∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad)
    (hcard : (A.globalIndex A.sharpCut).card ≤ pad)
    (hpad' : ∀ (s : Fin (d' + 1)) (g : Fin L),
      2 ^ Fintype.card {x // A.physLayout s x = g} ≤ pad)
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)} (hB : BsIs Bs BsF)
    (hS : ∀ k (lam : Tuple ↥(A.globalIndex A.sharpCut) k), k ≤ Bs.length →
      (A.tupleRecords (dirOf A fun p => (lam p).1) fun p => (lam p).1).card ≤ S)
    (hT : (A.globalIndex A.sharpCut).card ^ 2 ^ Bs.length ≤ pad) (hk : 2 ^ Bs.length ≤ pad)
    (hn : ∀ i, Fintype.card (TreeVar (Bs.drop i)) ≤ pad)
    (hg : ∀ i (s : Fin (d' + 1)) (g : Fin L), 2 ^ A.summedBits s (Bs.drop i) g ≤ pad) :
    letI : FinEnum A.Orbit := orbEnumL N A ha.2.2.2.2
    letI : FinEnum ↥(A.globalIndex A.sharpCut) := Enum.globalIndexEnum A A.sharpCut
    letI : ∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k) := fun k => Enum.tupleEnum _ k
    letI : ∀ k (lam : Tuple ↥(A.globalIndex A.sharpCut) k),
        FinEnum ↥(A.tupleRecords (dirOf A fun p => (lam p).1) fun p => (lam p).1) :=
      fun _ _ => tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) _ _
    (N.flatLevels A adaptedPerm A.sharpCut (fun _ lam => dirOf A fun p => (lam p).1) Bs).map
        (fun e => (ofExpr e).map (bitNum nE)) =
      flatLevelsF pad S L w ad (dirOfF (d' + 1) (orbActsF L ad w))
        (globalIndexF pad (dwF pad (orbActsF L ad w))) BsF := by
  have hos := isEnum_orbA ha.2.2.2.2
  have hpo : ∀ ω : A.Orbit, 2 ^ A.orbitDim ω ≤ pad :=
    fun ω => (Nat.self_le_factorial _).trans (hpad ω)
  rw [orbActsF_eq N A hw ha, dwF_eq A _ hpo]
  exact img_flatLevelsF_le N A hw ha A.sharpCut (fun _ lam => dirOf A fun p => (lam p).1) _
    (fun _ lam => (dirOfF_eq A hos fun p => (lam p).1).symm) hpad hpad2 htag hcard hpad' hB hS
    hT hk hn hg

end FlatLe

/-! ## The levels by position -/

section LevelsPos

@[blueprint "uni:ilevc-flat-map-levels"
  (statement := /-- \textbf{The levels by position}: a map over the levels of $B_1,\dots,B_r$ is
    a map over the positions $i<r$ of the level of the suffix
    $\mathrm{head}(B_{i+1},\dots)::\mathrm{tail}$. -/)]
theorem flatMap_levels {U V E : Type*} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V]
    [Fintype E] [FinEnum E] [DecidableEq E] (N : Network U V E) {d' L : ℕ}
    (A : Atlas.Atlas N.toBigraph (d' + 1) L)
    [∀ k, FinEnum (Tuple ↥(A.globalIndex A.sharpCut) k)]
    [∀ (s : Fin (d' + 1)) (k : ℕ) (lam : Tuple A.Index k), FinEnum ↥(A.tupleRecords s lam)]
    (θ : E ⊕ E → ℕ) (ℓ : Fin (d' + 1) → LView) (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s))
    {β : Type*} (g : Judgement (E ⊕ E) × List (FStep (E ⊕ E)) → List β) :
    ∀ Bs : List (Finset (E ⊕ E)),
      (Certified.L.networkLift.levels N A θ ℓ hL Bs).flatMap g =
        (List.range Bs.length).flatMap fun i =>
          g (Certified.L.networkLift.level N A θ ℓ hL ((Bs.drop i).headD ∅) (Bs.drop i).tail)
  | [] => rfl
  | S :: Bs => by
    rw [Certified.L.networkLift.levels, List.flatMap_cons, flatMap_levels N A θ ℓ hL g Bs,
      List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rfl

@[blueprint "uni:ilevc-bs-is-head-tail"
  (statement := /-- If the blocks are represented by lists, then so is the list of the first
    block (the empty block if there is none) and the remaining blocks. -/)]
theorem bsIs_headD_tail {nE : ℕ} {Ds : List (Finset (Fin nE ⊕ Fin nE))} {Fs : List (List ℕ)}
    (h : BsIs Ds Fs) : BsIs (Ds.headD ∅ :: Ds.tail) (Fs.headD [] :: Fs.tail) := by
  cases h with
  | nil => exact List.Forall₂.cons (fun y => by simp) List.Forall₂.nil
  | cons h1 h2 => exact List.Forall₂.cons h1 h2

@[blueprint "uni:ilevc-lift-gen-view-congr"
  (statement := /-- The generator of the lifting step takes equal values at equal layout views
    (the proofs of the views are irrelevant). -/)]
theorem lift_gen_view_congr {U V E : Type*} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V]
    [Fintype E] [FinEnum E] [DecidableEq E] (N : Network U V E) {d L : ℕ}
    (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E)))
    {i₁ : FinEnum (Tuple (A.globalIndex w) (S :: Bs).length)}
    {i₂ : FinEnum (Tuple (A.globalIndex w) Bs.length)}
    (dir : Tuple (A.globalIndex w) (S :: Bs).length → Fin d)
    {i₃ : ∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)}
    {i₄ : ∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (Tuple.left lam p).1)}
    {i₅ : ∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (Tuple.right lam p).1)}
    (dir' : Tuple (A.globalIndex w) Bs.length → Fin d)
    {i₆ : ∀ mu, FinEnum (A.tupleRecords (dir' mu) fun p => (mu p).1)}
    (θ : E ⊕ E → ℕ) {ℓ ℓ' : Fin d → LView} (hL : ∀ s, LayoutIs (A.physLayout s) θ (ℓ s))
    (hL' : ∀ s, LayoutIs (A.physLayout s) θ (ℓ' s)) (h : ℓ = ℓ') :
    LiftU.P.lift.gen N A π w S Bs dir dir' θ ℓ hL = LiftU.P.lift.gen N A π w S Bs dir dir' θ ℓ' hL'
    := by
  subst h
  rfl

end LevelsPos

/-! ## The clamp and the renaming back -/

@[blueprint "uni:ilevc-depth-clamp-d"
  (statement := /-- The clamp has depth at most $c_\ast$. -/)]
theorem depth_clampD (t : List (FStep ℕ)) : FCert.depth (clampD t) ≤ certDepth := by
  unfold clampD
  split_ifs with h
  · exact h
  · simp [FCert.depth, listMax]

@[blueprint "uni:ilevc-unbit-num"
  (statement := /-- The number of $\mathrm{unbit}(n)$: $n$ for $n<n_E$, otherwise
    $n_E+((n-n_E)\bmod n_E)$. -/)]
theorem bitNum_unbit {nE : ℕ} (hE : 0 < nE) (n : ℕ) :
    bitNum nE (unbit hE n) = if n < nE then n else nE + (n - nE) % nE := by
  unfold unbit
  split_ifs <;> rfl

@[blueprint "uni:ilevc-rename-back-erase"
  (statement := /-- A list at numbers renamed back by $\mathrm{unbit}$ and erased by
    $\mathrm{bitNum}$ is the list renamed by $\mathrm{bitNum}\circ\mathrm{unbit}$. -/)]
theorem rename_unbit_erase {nE : ℕ} (hE : 0 < nE) (t : List (FStep ℕ)) :
    (Cert.L.rename.gen (unbit hE) t).map (FStep.map (bitNum nE)) =
      Cert.L.rename.gen (fun n => bitNum nE (unbit hE n)) t := by
  rw [Cert.L.rename.gen_eq, Cert.L.rename.gen_eq, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  rw [Function.comp_apply, Certified.FStep.map_map]
  rfl

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ilevc-clamp-d-poly-time"
  (statement := /-- The clamp of a polynomial-time list of steps at the depth $c_\ast$ is
    polynomial-time. -/)]
theorem clampD_polyTime {t : α → List (FStep ℕ)} (ht : PolyTime t) :
    PolyTime fun x => clampD (t x) := by
  have hc : PolyTime fun x => decide (FCert.depth (t x) ≤ certDepth) :=
    (show PolyTime fun x => decide (FCert.depthCap (certDepth + 1) (t x) ≤ certDepth) by
      have := FCert.depthCap_polyTime (certDepth + 1) ht
      fun_prop).congr fun x => by
        simp only [FCert.depthCap]
        exact decide_eq_decide.2 (by omega)
  unfold clampD
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ilevc-rename-back-poly-time"
  (statement := /-- \textbf{A list at numbers, clamped and renamed back, erased.} If $t$ is
    polynomial-time, the erasure of $\mathrm{unbit}(\mathrm{clamp}(t))$ is polynomial-time. -/)]
theorem rename_unbit_clampD_polyTime {nE : α → ℕ} (hE : ∀ x, 0 < nE x)
    (hnE : PolyTime nE) {t : α → List (FStep ℕ)} (ht : PolyTime t) :
    PolyTime fun x => (Cert.L.rename.gen (unbit (hE x)) (clampD (t x))).map
      (FStep.map (bitNum (nE x))) := by
  have hθ : PolyTime fun p : α × ℕ => bitNum (nE p.1) (unbit (hE p.1) p.2) :=
    (show PolyTime fun p : α × ℕ => if p.2 < nE p.1 then p.2 else nE p.1 + (p.2 - nE p.1) % nE p.1
      by fun_prop).congr fun p => (bitNum_unbit (hE p.1) p.2).symm
  exact (Cert.L.rename.gen_polyTime certDepth hθ (clampD_polyTime ht)
    fun x => depth_clampD (t x)).congr fun x => (rename_unbit_erase (hE x) _).symm

/-! ## The terminal identity at numbers -/

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ilevc-enc-t-single"
  (statement := /-- The encoding of the tuple of length one of an index is the one-entry list of
    the encoded index. -/)]
theorem encT_single {U V E : Type*} {G : TC0SubExp.Atlas.Bigraph U V E} {d L : ℕ}
    (A : Atlas.Atlas G d L)
    (os : List A.Orbit) {w : A.Orbit → ℕ} (lam : ↥(A.globalIndex w)) :
    encT A os (Tuple.single lam) = [encGI A os lam.1] := rfl

@[blueprint "uni:ilevc-term-poly-time"
  (statement := /-- \textbf{The terminal identity at numbers, certified on first-order inputs.}
    For networks over numbered types with atlases (words in $[2^\ell]^{d'+1}$), under
    $\mathrm{NetIs}$, $\mathrm{AtlasIs}$, the block form of the pad and at most $S$ records of
    every orbit and $S$ families of records of every tuple of length one, at the directions
    $\mathrm{dirOf}$: the generator of the terminal identity renamed along $\mathrm{bitNum}$, at
    the fixed instances, is polynomial-time. Every index datum is produced inside. -/)]
theorem levels_term_polyTime {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    {wv : α → NetView} {ad : α → AtlasData} {pad S : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hSo : ∀ x (lam : ↥((A x).globalIndex (A x).sharpCut)) (ω : (A x).Orbit),
      (orbitRecs (ω.signature.dirIndex (Certified.L.networkLift.dir (A x) 0 (Tuple.single lam)))
        (lam.1 ω)).card ≤ S x)
    (hSt : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) 0),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1).card ≤ S x)
    (hdP : PolyTime d') (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv)
    (haP : PolyTime ad) (hpP : PolyTime pad) (hSP : PolyTime S) :
    PolyTime fun x =>
      letI : FinEnum (A x).Orbit := orbEnumL (N x) (A x) (ha x).2.2.2.2
      letI : FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
        Enum.globalIndexEnum (A x) (A x).sharpCut
      letI : ∀ k, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) k) :=
        fun k => Enum.tupleEnum _ k
      letI : ∀ (s : Fin (d' x + 1)) (lam : (A x).Index), FinEnum ↥((A x).records s lam) :=
        fun s lam => recordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s lam
      letI : ∀ (s : Fin (d' x + 1)) (k : ℕ) (lam : Tuple (A x).Index k),
          FinEnum ↥((A x).tupleRecords s lam) :=
        fun s _ lam => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s lam
      Certified.L.term.genR (bitNum (nE x)) (N x) (A x) adaptedPerm (A x).sharpCut
        (orbA (N x) (A x)) (enum _) (Certified.L.networkLift.dir (A x) 0)
        (fun lam ω => orbRecsL (ω.signature.dirIndex
          (Certified.L.networkLift.dir (A x) 0 (Tuple.single lam))) (lam.1 ω))
        (fun _ => enum _) (fun _ => enum _) (enum _) := by
  have hP := fun x => ld_pads (A := A x) (hadm x) (hb x) (hM x) (hA x) (hpad x) []
    (Nat.zero_le _)
  have hpo : ∀ x (ω : (A x).Orbit), 2 ^ (A x).orbitDim ω ≤ pad x :=
    fun x ω => (Nat.self_le_factorial _).trans ((hP x).1 ω)
  have hdw : ∀ x, dwF (pad x) (orbActsF (2 ^ ℓ x) (ad x) (wv x)) =
      (orbA (N x) (A x)).map fun ω => ((A x).orbitDim ω, (A x).sharpCut ω) := fun x => by
    rw [orbActsF_eq (N x) (A x) (hw x) (ha x), dwF_eq (A x) _ (hpo x)]
  have hgi : ∀ x, (@Certified.enum _ (@Enum.globalIndexEnum _ _ _ _ _ _ (A x) (A x).sharpCut
      (orbEnumL (N x) (A x) (ha x).2.2.2.2))).map (fun lam => encGI (A x) (orbA (N x) (A x))
        lam.1) = globalIndexF (pad x) (dwF (pad x) (orbActsF (2 ^ ℓ x) (ad x) (wv x))) :=
    fun x => by
      rw [hdw x]
      exact @map_enum_globalIndexEnum _ _ _ _ _ _ (A x) (A x).sharpCut
        (orbEnumL (N x) (A x) (ha x).2.2.2.2) _ (toList_orbEnumL _ _ _) (pad x)
        (hP x).2.2.1 (hP x).2.2.2.1
  refine Certified.L.term.genR_polyTime_block N A (fun x => (A x).sharpCut)
    (fun x => @Certified.enum _ (@Enum.globalIndexEnum _ _ _ _ _ _ (A x) (A x).sharpCut
      (orbEnumL (N x) (A x) (ha x).2.2.2.2)))
    (fun x => @isEnum_enum _ (@Enum.globalIndexEnum _ _ _ _ _ _ (A x) (A x).sharpCut
      (orbEnumL (N x) (A x) (ha x).2.2.2.2))) (fun x => Certified.L.networkLift.dir (A x) 0)
    (fun x => @Certified.enum _ (@Enum.tupleEnum _ (@Enum.globalIndexEnum _ _ _ _ _ _ (A x)
      (A x).sharpCut (orbEnumL (N x) (A x) (ha x).2.2.2.2)) 0))
    hw ha (cutF := fun x => (dwF (pad x) (orbActsF (2 ^ ℓ x) (ad x) (wv x))).map Prod.snd)
    (lamsF := fun x => globalIndexF (pad x) (dwF (pad x) (orbActsF (2 ^ ℓ x) (ad x) (wv x))))
    (dsF := fun x => (globalIndexF (pad x) (dwF (pad x) (orbActsF (2 ^ ℓ x) (ad x) (wv x)))).map
      fun g => ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x) [g])
    (tusF := fun x => ldTuples (pad x) (2 ^ ℓ x) 0 (ad x) (wv x))
    (tdsF := fun x => (ldTuples (pad x) (2 ^ ℓ x) 0 (ad x) (wv x)).map
      (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x)))
    ?_ ?_ ?_ ?_ ?_ hadm hb hM hA hpad hSo hSt hLP hwP haP (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) hpP hSP
  · intro x
    rw [hdw x, List.map_map]
    rfl
  · intro x
    exact hgi x
  · intro x
    rw [← hgi x, List.map_map]
    refine List.map_congr_left fun lam _ => ?_
    exact (ldDir_eq (hw x) (ha x) (Tuple.single lam)).trans rfl
  · intro x
    exact map_enum_ldTuples (hw x) (ha x) 0 (hP x).1 (hP x).2.2.1 (hP x).2.2.2.1
      (hP x).2.2.2.2.1 (hP x).2.2.2.2.2.1 _ id (fun lam => rfl) |>.trans (List.map_id _)
  · intro x
    exact map_enum_ldTuples (hw x) (ha x) 0 (hP x).1 (hP x).2.2.1 (hP x).2.2.2.1
      (hP x).2.2.2.2.1 (hP x).2.2.2.2.2.1 _ _ (fun lam => ldDir_eq (hw x) (ha x) lam)

/-! ## The descent at numbers -/

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ilevc-target-img-poly-time"
  (statement := /-- The image of the expression $[\![P]\!]$ of a network over numbered types,
    renamed along the numbering of the endpoint bits, is polynomial-time in the view of the
    network. -/)]
theorem levels_target_polyTime {nU nV nE : α → ℕ}
    (N : ∀ x, Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x))) {wv : α → NetView}
    (hw : ∀ x, NetIs (N x) (wv x)) (hUP : PolyTime nU) (hVP : PolyTime nV) (hEP : PolyTime nE)
    (hwP : PolyTime wv) :
    PolyTime fun x => ofExpr ((N x).targetExpr.rename (bitNum (nE x))) := by
  have he : ∀ x, ofExpr ((N x).targetExpr.rename (bitNum (nE x))) =
      FExpr.mapN (bitOfSum (nE x)) certDepth (.mul (phiF (nU x) (nV x) (wv x)) (wireF (nE x))) :=
    fun x => by
      have hb : bitNum (nE x) = bitOfSum (nE x) ∘ sumVal := funext fun y => by
        rw [Function.comp_apply, bitOfSum_sumVal]; rfl
      rw [hb, ← rename_rename_vat, ofExpr_rename, ofExpr_rename, img_targetExpr (hw x),
        FExpr.mapN_eq]
      have h1 := (N x).opDepth_targetExpr_le
      rw [← img_targetExpr (hw x), ← ofExpr_rename, opDepth_ofExpr, Expr.opDepth_rename]
      simp only [certDepth]
      omega
  have hθ : PolyTime fun p : α × (ℕ ⊕ ℕ) => bitOfSum (nE p.1) p.2 := by fun_prop
  exact (FExpr.mapN_polyTime' certDepth hθ (by fun_prop)).congr fun x => (he x).symm

@[blueprint "uni:ilevc-descent-poly-time"
  (statement := /-- \textbf{The descent at numbers, certified on first-order inputs.} For
    networks over numbered types with atlases (words in $[2^\ell]^{d'+1}$) and the descent
    blocks $\mathrm{blkOf}$ of the enumeration of the endpoint bits, under $\mathrm{NetIs}$,
    $\mathrm{AtlasIs}$, the block form of the pad and at most $S$ families of records of every
    tuple of length $2^k$, $k\le r$, in its direction $\mathrm{dirOf}$: the generator of the
    descent on the block lists and the flat levels renamed by $\mathrm{bitNum}$, at the fixed
    instances, is polynomial-time. -/)]
theorem levels_descent_polyTime {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    {wv : α → NetView} {ad : α → AtlasData} {pad S : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x)) (hr : ∀ x, 0 < r x)
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hS : ∀ x k (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) k), k ≤ r x →
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1).card ≤ S x)
    (hUP : PolyTime nU) (hVP : PolyTime nV) (hEP : PolyTime nE) (hrP : PolyTime r)
    (hdP : PolyTime d') (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv)
    (haP : PolyTime ad) (hpP : PolyTime pad) (hSP : PolyTime S) :
    PolyTime fun x =>
      letI : FinEnum (A x).Orbit := orbEnumL (N x) (A x) (ha x).2.2.2.2
      letI : FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
        Enum.globalIndexEnum (A x) (A x).sharpCut
      letI : ∀ k, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) k) :=
        fun k => Enum.tupleEnum _ k
      letI : ∀ (s : Fin (d' x + 1)) (k : ℕ) (lam : Tuple (A x).Index k),
          FinEnum ↥((A x).tupleRecords s lam) :=
        fun s _ lam => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s lam
      Cert.L.descent.gen
        ((descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).map fun S =>
          ((enum S).map Subtype.val).map (bitNum (nE x)))
        (((N x).flatLevels (A x) adaptedPerm (A x).sharpCut (Certified.L.networkLift.dir (A x))
          (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x)))).map
            (Expr.rename (bitNum (nE x))))
        ((N x).targetExpr.rename (bitNum (nE x))) := by
  have hcardE : ∀ x, Fintype.card (Fin (nE x)) = M x := fun x => by
    rw [Fintype.card_fin]; exact hM x
  have h2b : ∀ x, 2 ^ b x ≤ pad x := fun x =>
    le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)) (hpad x)
  have hbE : ∀ x, 2 * nE x ≤ r x * b x := fun x => by rw [hM x]; exact hb x
  have hlenB : ∀ x, (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).length =
      r x := fun x => by simp [descentBlocks]
  have himg : ∀ x,
      (letI : FinEnum (A x).Orbit := orbEnumL (N x) (A x) (ha x).2.2.2.2
      letI : FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
        Enum.globalIndexEnum (A x) (A x).sharpCut
      letI : ∀ k, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) k) :=
        fun k => Enum.tupleEnum _ k
      letI : ∀ k (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) k),
          FinEnum ↥((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1) :=
        fun _ _ => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) _ _
      (((N x).flatLevels (A x) adaptedPerm (A x).sharpCut
          (fun _ lam => dirOf (A x) fun p => (lam p).1)
          (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x)))).map
            (Expr.rename (bitNum (nE x)))).map ofExpr) =
        flatLevelsF (pad x) (S x) (2 ^ ℓ x) (wv x) (ad x)
          (dirOfF (d' x + 1) (orbActsF (2 ^ ℓ x) (ad x) (wv x)))
          (globalIndexF (pad x) (dwF (pad x) (orbActsF (2 ^ ℓ x) (ad x) (wv x))))
          (blocksF (nE x) (r x)) := by
    intro x
    have hP := ld_pads (A := A x) (hadm x) (hb x) (hM x) (hA x) (hpad x)
      (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))) (hlenB x).le
    have hPi := fun i => ld_pads (A := A x) (hadm x) (hb x) (hM x) (hA x) (hpad x)
      ((descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).drop i)
      (by rw [List.length_drop, hlenB x]; omega)
    have h := img_flatLevelsF_sharp_le (N x) (A x) (hw x) (ha x) hP.1 hP.2.1 hP.2.2.1
      hP.2.2.2.1 hP.2.2.2.2.2.2.2.1 (bsIs_blocksF (hr x))
      (fun k lam hk => hS x k lam (by rw [← hlenB x]; exact hk)) hP.2.2.2.2.1
      hP.2.2.2.2.2.1 (fun i => (hPi i).2.2.2.2.2.2.1) (fun i => (hPi i).2.2.2.2.2.2.2.2)
    rw [List.map_map]
    simp only [Function.comp_def, ofExpr_rename]
    exact h
  have hF := PolyTime.comp flatLevelsSharpF_polyTime
    (g := fun x => (pad x, S x, 2 ^ ℓ x, d' x + 1, wv x, ad x, blocksF (nE x) (r x)))
    (by fun_prop)
  refine (Cert.L.descent.gen_polyTime 4 (Ls := fun x => blocksF (nE x) (r x))
    (n := fun x => 2 * nE x) (Ns := fun x => nsF (pad x) (blocksF (nE x) (r x))) (by fun_prop)
    (fun _ l hl => (blocksF_nodup_lt _ l hl).1) (by fun_prop)
    (fun _ l hl => (blocksF_nodup_lt _ l hl).2)
    ((blocksF_nsF_polyTime.2).comp (g := fun x => (pad x, blocksF (nE x) (r x))) (by fun_prop))
    (fun x => nsF_eq (pad_blocks_of_block (hr x) (hbE x) (h2b x)))
    (hF.congr fun x => (himg x).symm) ?_ ?_
    (levels_target_polyTime N hw hUP hVP hEP hwP)).congr fun x => ?_
  · intro x h hh
    let _ : FinEnum (A x).Orbit := orbEnumL (N x) (A x) (ha x).2.2.2.2
    let _ : FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
      Enum.globalIndexEnum (A x) (A x).sharpCut
    let _ : ∀ k, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) k) :=
      fun k => Enum.tupleEnum _ k
    let _ : ∀ k (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) k),
        FinEnum ↥((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1) :=
      fun _ _ => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) _ _
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hh
    obtain ⟨Bs', -, rfl⟩ := Certified.mem_flatLevels _ _ _ _ _ he
    rw [Expr.opDepth_rename]
    exact Network.opDepth_flatExpr_le _ _ _ _ _ _
  · intro x
    rw [List.length_map, Certified.length_flatLevels, hlenB x, blocksF, List.length_map,
      List.length_range]
  · exact congrArg (fun Ls => Cert.L.descent.gen Ls _ _) (map_enum_descentBlocks (hr x)).symm

/-! ## The root -/

@[blueprint "uni:ilevc-root-poly-time"
  (statement := /-- \textbf{The root of the descent, certified on first-order inputs.} For
    networks over numbered types with atlases (words in $[2^\ell]^{d'+1}$) and the descent
    blocks $\mathrm{blkOf}$, under $\mathrm{NetIs}$, $\mathrm{AtlasIs}$, the block form of the
    pad and at most $S$ families of records of every tuple of length $2^r$ in its direction
    $\mathrm{dirOf}$: the generator of the root, at the fixed instances, erased along
    $\mathrm{bitNum}$, is polynomial-time; the tuples and their directions are produced
    inside. -/)]
theorem levels_root_polyTime {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    {wv : α → NetView} {ad : α → AtlasData} {pad S : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x)) (hr : ∀ x, 0 < r x)
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hS : ∀ x k (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) k), k ≤ r x →
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1).card ≤ S x)
    (hEP : PolyTime nE) (hrP : PolyTime r) (hdP : PolyTime d')
    (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv) (haP : PolyTime ad)
    (hpP : PolyTime pad) (hSP : PolyTime S) :
    PolyTime fun x =>
      (letI : FinEnum (A x).Orbit := orbEnumL (N x) (A x) (ha x).2.2.2.2
      letI : FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
        Enum.globalIndexEnum (A x) (A x).sharpCut
      letI : ∀ k, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) k) :=
        fun k => Enum.tupleEnum _ k
      letI : ∀ (s : Fin (d' x + 1)) (k : ℕ) (lam : Tuple (A x).Index k),
          FinEnum ↥((A x).tupleRecords s lam) :=
        fun s _ lam => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s lam
      Certified.L.rootCert.gen (N x) (A x) adaptedPerm (A x).sharpCut
        (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x)))
        (Certified.L.networkLift.dir (A x)
          (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).length)).map
        (FStep.map (bitNum (nE x))) := by
  have hlenB : ∀ x, (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).length =
      r x := fun x => by simp [descentBlocks]
  have hP := fun x => ld_pads (A := A x) (hadm x) (hb x) (hM x) (hA x) (hpad x)
    (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))) (hlenB x).le
  let _ : ∀ x, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut)
      (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).length) :=
    fun x => @Enum.tupleEnum _ (@Enum.globalIndexEnum _ _ _ _ _ _ (A x) (A x).sharpCut
      (orbEnumL (N x) (A x) (ha x).2.2.2.2)) _
  refine Certified.L.rootCert.gen_polyTime (N := N) (A := A) (w := fun x => (A x).sharpCut)
    (Bs := fun x => descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x)))
    (dir := fun x => Certified.L.networkLift.dir (A x) _) hw ha
    (fun x => bsIs_blocksF (hr x)) (fun x => (hP x).1) (fun x => (hP x).2.1)
    (fun x => (hP x).2.2.2.2.2.1) (fun x => (hP x).2.2.2.2.2.2.1)
    (fun x => (hP x).2.2.2.2.2.2.2.1) (fun x => (hP x).2.2.2.2.2.2.2.2)
    (fun x lam => hS x _ lam (hlenB x).le)
    (ts := fun x => (ldTuples (pad x) (2 ^ ℓ x) (r x) (ad x) (wv x)).map
      fun t => (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x) t, t))
    (fun x => ?_) hpP hSP hLP hwP haP (by fun_prop) (by fun_prop)
  have h := map_enum_ldTuples (hw x) (ha x)
    (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).length (hP x).1
    (hP x).2.2.1 (hP x).2.2.2.1 (hP x).2.2.2.2.1 (hP x).2.2.2.2.2.1
    (fun lam => (((Certified.L.networkLift.dir (A x) _ lam : Fin (d' x + 1)) : ℕ),
      rcLamF (N x) (A x) lam))
    (fun t => (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x) t, t))
    (fun lam => Prod.ext (ldDir_eq (hw x) (ha x) lam) rfl)
  exact h.trans (by rw [hlenB x])

/-! ## The levels -/

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ilevc-flat-map-range"
  (statement := /-- The concatenation over the positions $i<n$ of a polynomial-time function of
    the pair (input, position) is polynomial-time. -/)]
theorem flatMap_range_polyTime {β : Type} [HasCode β] {G : α × ℕ → List β} (hG : PolyTime G)
    {n : α → ℕ} (hn : PolyTime n) :
    PolyTime fun x => (List.range (n x)).flatMap fun i => G (x, i) :=
  PolyTime.flatMap (f := fun x i => G (x, i)) hG (by fun_prop)

omit [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ilevc-pad-head-block"
  (statement := /-- The first block of a suffix of the descent blocks (the empty block if there
    is none) has $2^{|S|}\le\mathit{pad}$ under $2^b\le\mathit{pad}$ and $2n_E\le rb$. -/)]
theorem pad_headD_drop_descentBlocks {nE r b pad : ℕ} (hr : 0 < r) (hb : 2 * nE ≤ r * b)
    (h2b : 2 ^ b ≤ pad) (i : ℕ) :
    2 ^ (((descentBlocks (blkOf (enum (Fin nE ⊕ Fin nE)) hr)).drop i).headD ∅).card ≤ pad := by
  rcases h : (descentBlocks (blkOf (enum (Fin nE ⊕ Fin nE)) hr)).drop i with _ | ⟨S, t⟩
  · simpa using le_trans Nat.one_le_two_pow h2b
  · have hmem : S ∈ descentBlocks (blkOf (enum (Fin nE ⊕ Fin nE)) hr) :=
      List.mem_of_mem_drop (by rw [h]; exact List.mem_cons_self)
    have hl := pad_blocks_of_block (nE := nE) hr hb h2b
      (((enum ↥S).map Subtype.val).map (bitNum nE))
      (by rw [← map_enum_descentBlocks hr]; exact List.mem_map_of_mem hmem)
    rw [List.length_map, List.length_map, length_eq_card_of_nodup_complete _ (nodup_enum _)
      (fun y => mem_enum y), Fintype.card_coe] at hl
    simpa using hl

@[blueprint "uni:ilevc-lift-poly-time"
  (statement := /-- \textbf{The levels, certified on first-order inputs.} For networks over
    numbered types with atlases (words in $[2^\ell]^{d'+1}$) and the descent blocks
    $\mathrm{blkOf}$, under $\mathrm{NetIs}$, $\mathrm{AtlasIs}$, the block form of the pad, at
    most $S$ families of records of every tuple of length $2^k$, $k\le r$, in its direction and
    of the two halves of every tuple of length $2^{k+1}$, $k+1\le r$, in the direction of the
    tuple: the lists of the lifting steps of all levels, at the fixed instances and the layout
    views $\mathrm{bitView}$, concatenated and erased along $\mathrm{bitNum}$, are
    polynomial-time (a concatenation over the positions $i<r$). -/)]
theorem levels_lift_polyTime {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    {wv : α → NetView} {ad : α → AtlasData} {pad S : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x)) (hr : ∀ x, 0 < r x)
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hS : ∀ x k (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) k), k ≤ r x →
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1).card ≤ S x)
    (hH : ∀ x k (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (k + 1)), k + 1 ≤ r x →
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ S x ∧
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ S x)
    (hEP : PolyTime nE) (hrP : PolyTime r) (hdP : PolyTime d')
    (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv) (haP : PolyTime ad)
    (hpP : PolyTime pad) (hSP : PolyTime S) :
    PolyTime fun x =>
      (letI : FinEnum (A x).Orbit := orbEnumL (N x) (A x) (ha x).2.2.2.2
      letI : FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
        Enum.globalIndexEnum (A x) (A x).sharpCut
      letI : ∀ k, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) k) :=
        fun k => Enum.tupleEnum _ k
      letI : ∀ (s : Fin (d' x + 1)) (k : ℕ) (lam : Tuple (A x).Index k),
          FinEnum ↥((A x).tupleRecords s lam) :=
        fun s _ lam => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s lam
      (Certified.L.networkLift.levels (N x) (A x) (bitNum (nE x)) (bitView (N x) (A x))
        (layoutIs_bitView (N x) (A x))
        (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x)))).flatMap
          Prod.snd).map (FStep.map (bitNum (nE x))) := by
  have hlenB : ∀ x, (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).length =
      r x := fun x => by simp [descentBlocks]
  have hlen : ∀ p : α × ℕ,
      ((descentBlocks (blkOf (enum (Fin (nE p.1) ⊕ Fin (nE p.1))) (hr p.1))).drop p.2).tail.length
        + 1 ≤ r p.1 := fun p => by
    have := hr p.1
    simp only [List.length_tail, List.length_drop, hlenB]
    omega
  have h2b : ∀ x, 2 ^ b x ≤ pad x := fun x =>
    le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)) (hpad x)
  have hE' : PolyTime fun p : α × ℕ => nE p.1 := hEP.comp (by fun_prop)
  have hr' : PolyTime fun p : α × ℕ => r p.1 := hrP.comp (by fun_prop)
  have hG := LiftU.P.lift.gen_polyTime_block (α := α × ℕ) (fun p => N p.1) (fun p => A p.1)
    (wv := fun p => wv p.1) (ad := fun p => ad p.1) (pad := fun p => pad p.1)
    (Sc := fun p => S p.1) (fun p => hw p.1) (fun p => ha p.1)
    (fun p => ((descentBlocks (blkOf (enum (Fin (nE p.1) ⊕ Fin (nE p.1))) (hr p.1))).drop
      p.2).headD ∅)
    (fun p => ((descentBlocks (blkOf (enum (Fin (nE p.1) ⊕ Fin (nE p.1))) (hr p.1))).drop
      p.2).tail)
    (lF := fun p => ((blocksF (nE p.1) (r p.1)).drop p.2).headD [])
    (BsF := fun p => ((blocksF (nE p.1) (r p.1)).drop p.2).tail)
    (fun p => bsIs_headD_tail (List.forall₂_drop p.2 (bsIs_blocksF (hr p.1))))
    (fun p => hadm p.1) (fun p => hb p.1) (fun p => hM p.1) (fun p => hA p.1)
    (fun p => hpad p.1) hlen
    (fun p => pad_headD_drop_descentBlocks (nE := nE p.1) (hr p.1)
      (by rw [hM p.1]; exact hb p.1) (h2b p.1) p.2)
    (fun p lam => hS p.1 _ lam (hlen p))
    (fun p lam => (hH p.1 _ lam (hlen p)).1) (fun p lam => (hH p.1 _ lam (hlen p)).2)
    (fun p lam => hS p.1 _ (Tuple.left lam) (by have := hlen p; omega))
    (fun p lam => hS p.1 _ (Tuple.right lam) (by have := hlen p; omega))
    (hdP.comp (by fun_prop)) (hLP.comp (g := Prod.fst) (by fun_prop))
    (hwP.comp (by fun_prop)) (haP.comp (by fun_prop)) (hpP.comp (by fun_prop))
    (hSP.comp (by fun_prop)) (by fun_prop) (by fun_prop)
    (fun p mu => hS p.1 _ mu (by have := hlen p; omega))
  have hG' : PolyTime fun p : α × ℕ =>
      (letI : FinEnum (A p.1).Orbit := orbEnumL (N p.1) (A p.1) (ha p.1).2.2.2.2
      letI : FinEnum ↥((A p.1).globalIndex (A p.1).sharpCut) :=
        Enum.globalIndexEnum (A p.1) (A p.1).sharpCut
      letI : ∀ k, FinEnum (Tuple ↥((A p.1).globalIndex (A p.1).sharpCut) k) :=
        fun k => Enum.tupleEnum _ k
      letI : ∀ (s : Fin (d' p.1 + 1)) (k : ℕ) (lam : Tuple (A p.1).Index k),
          FinEnum ↥((A p.1).tupleRecords s lam) :=
        fun s _ lam => tupleRecordsEnumL (A p.1) (isEnum_orbA (ha p.1).2.2.2.2) s lam
      (Certified.L.networkLift.level (N p.1) (A p.1) (bitNum (nE p.1)) (bitView (N p.1) (A p.1))
        (layoutIs_bitView (N p.1) (A p.1))
        (((descentBlocks (blkOf (enum (Fin (nE p.1) ⊕ Fin (nE p.1))) (hr p.1))).drop
          p.2).headD ∅)
        ((descentBlocks (blkOf (enum (Fin (nE p.1) ⊕ Fin (nE p.1))) (hr p.1))).drop
          p.2).tail).2).map (FStep.map (bitNum (nE p.1))) := by
    refine hG.congr fun p => ?_
    have hℓ : bitView (N p.1) (A p.1) = fun s : Fin (d' p.1 + 1) => physLView (2 ^ ℓ p.1) s
        (wv p.1) (wordsN (2 ^ ℓ p.1) (ad p.1).1) (wordsN (2 ^ ℓ p.1) (ad p.1).2.1) :=
      funext fun s => bitView_eq_physLView (N p.1) (hw p.1) (A p.1) (ha p.1).wordsU
        (ha p.1).wordsV s
    unfold Certified.L.networkLift.level Certified.L.networkLift.dir
    dsimp only
    rw [lift_gen_view_congr _ _ _ _ _ _ _ _ _ _ (layoutIs_bitView (N p.1) (A p.1)) hℓ.symm]
    rfl
  refine (flatMap_range_polyTime hG' hrP).congr fun x => ?_
  rw [List.map_flatMap, flatMap_levels, hlenB x]

/-! ## The end certificate -/

@[blueprint "uni:ilevc-network-lift-gen-poly-time-block"
  (statement := /-- \textbf{Certificate of the network theorem of the lifting.} For networks
    over $\{0,\dots,n_U-1\}$, $\{0,\dots,n_V-1\}$, $\{0,\dots,n_E-1\}$, $n_E\ge1$, with
    their views, atlases with words in $[2^\ell]^{d'+1}$ with their data, $r\ge1$ descent
    blocks $\mathrm{blkOf}$ of the enumeration of the endpoint bits, the block form of the pad
    ($\mathrm{NetAdmissible}(M,\ell,d'+1,r)$, $2M\le rb$, $n_E=M$, $A$ bounded with $c$,
    $2^{2(c+1)b}\le\mathit{pad}$) and a cap $S$ on the records at the directions the generator
    uses (every orbit of every index in the direction of its tuple of length one; every tuple of
    length $2^k$, $k\le r$, in its direction; the two halves of every tuple of length
    $2^{k+1}$, $k+1\le r$, in the direction of the tuple): the generator of
    \texttt{prop:abstractlift} at the network, erased along $\mathrm{bitNum}$, is
    polynomial-time in $(n_U,n_V,n_E,d',2^\ell,r,w,\mathit{ad},\mathit{pad},S)$. -/)]
theorem Certified.L.networkLift.gen_polyTime_block {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    (hc : ∀ x, ∀ σ, (∀ e, sigA (N x) (A x) e ≠ σ) → (A x).copies σ = 0)
    (hE : ∀ x, 0 < nE x) (hr : ∀ x, 0 < r x)
    {wv : α → NetView} {ad : α → AtlasData} {pad S : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hSo : ∀ x (lam : ↥((A x).globalIndex (A x).sharpCut)) (ω : (A x).Orbit),
      (orbitRecs (ω.signature.dirIndex (dirOf (A x) fun p => (Tuple.single lam p).1))
        (lam.1 ω)).card ≤ S x)
    (hS : ∀ x k (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) k), k ≤ r x →
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1).card ≤ S x)
    (hH : ∀ x k (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (k + 1)), k + 1 ≤ r x →
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ S x ∧
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ S x)
    (hUP : PolyTime nU) (hVP : PolyTime nV) (hEP : PolyTime nE) (hrP : PolyTime r)
    (hdP : PolyTime d') (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv)
    (haP : PolyTime ad) (hpP : PolyTime pad) (hSP : PolyTime S) :
    PolyTime fun x => (Certified.L.networkLift.gen (N x) (A x) (hc x) (hE x)
      (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).map (FStep.map (bitNum (nE x))) := by
  have hR := levels_root_polyTime N A hw ha hr hadm hb hM hA hpad hS hEP hrP hdP hLP hwP haP
    hpP hSP
  have hT := rename_unbit_clampD_polyTime hE hEP (levels_term_polyTime N A hw ha hadm hb hM hA
    hpad hSo (fun x lam => hS x 0 lam (Nat.zero_le _)) hdP hLP hwP haP hpP hSP)
  have hL := levels_lift_polyTime N A hw ha hr hadm hb hM hA hpad hS hH hEP hrP hdP hLP hwP
    haP hpP hSP
  have hD := rename_unbit_clampD_polyTime hE hEP (levels_descent_polyTime N A hw ha hr hadm hb
    hM hA hpad hS hUP hVP hEP hrP hdP hLP hwP haP hpP hSP)
  refine (hR.append (hT.append (hL.append hD))).congr fun x => ?_
  rw [Certified.L.networkLift.gen_eq]
  simp only [List.map_append]

end Cert

end TC0SubExp
