import TC0SubExp.Uniform.Side.LiftData
import TC0SubExp.Uniform.Side.TupleEnumFCert
import TC0SubExp.Uniform.Cert.LiftCertB
import TC0SubExp.Uniform.Side.OrbData

/-!
# The parent identities of one level of the lifting step, certified on first-order inputs

**The end form** (`LiftU.P.parents.gen_polyTime_block`): for the network of a family of
networks over `Fin` types with atlases (words in `[2^ℓ]^{d'+1}`), the adapted permutations, the
sharp cutoffs, the instances `orbEnumL`, `Enum.globalIndexEnum`, `Enum.tupleEnum`,
`tupleRecordsEnumL`, the directions `dirOf` at both lengths, the layout views `physLView` along
`bitNum` and a level `D₁ :: Bs` of blocks represented by lists, the list over the parent tuples
(in the order of the enumeration) of the erased parent generators, exactly as
`LiftU.P.lift.gen` calls `LiftU.P.parent.gen`, is polynomial-time in the code `x`, under
`NetIs`, `AtlasIs`, the block form of the pads, the caps on the records at the directions
used, and `PolyTime` of the first-order inputs. Every hypothesis of
`LiftU.P.parent.gen_polyTime` is discharged per tuple by the producers of `LiftData.lean` and
`TupleView3.lean`.

The images of the representations (`ldPF_eq` for the parents and the children, `ldGPF_eq` for
the halves of the parents) and, with them, **the lifting step at the network**
`LiftU.P.lift.gen_polyTime_block`: every hypothesis of `LiftU.P.lift.gen_polyTime`
(`LiftCertB.lean`) discharged, the parents through `hps := rfl`.

`LiftU.P.parentsDescent.gen_polyTime_block`: the level `i` of the descent blocks
`descentBlocks (blkOf (enum _) hr)` (given by a hypothesis `drop i = D₁ :: Bs`), with the
block lists `(blocksF nE r).drop i`: the form of a level for the later `flatMap` over
`range r`.
-/

namespace TC0SubExp

open Uniform.Side CertFO Certified Lift Kernel Certified.LiftU

section Images

variable {nU nV nE d' ℓ M r b c : ℕ} {N : TC0SubExp.Network (Fin nU) (Fin nV) (Fin nE)}
  {A : TC0SubExp.Atlas.Atlas N.toBigraph (d' + 1) (2 ^ ℓ)} {w : NetView} {ad : AtlasData}
  {pad Sc : ℕ}

@[blueprint "uni:ldata-pads"
  (statement := /-- The pad hypotheses of the closed forms of the tuple representations and of
    the enumeration of the tuples of length $2^k$, $k\le r$, from the block form of the pad. -/)]
theorem ld_pads (hadm : NetAdmissible M ℓ (d' + 1) r) (hb : 2 * M ≤ r * b) (hM : nE = M)
    (hA : A.Bounded c) (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad)
    (Bs : List (Finset (Fin nE ⊕ Fin nE))) (hlen : Bs.length ≤ r) :
    (∀ ω : A.Orbit, (2 ^ A.orbitDim ω).factorial ≤ pad) ∧
      (∀ ω : A.Orbit, 2 ^ 2 ^ A.orbitDim ω ≤ pad) ∧
      (∀ ω : A.Orbit, (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω ≤ pad) ∧
      (A.globalIndex A.sharpCut).card ≤ pad ∧
      (A.globalIndex A.sharpCut).card ^ 2 ^ Bs.length ≤ pad ∧ 2 ^ Bs.length ≤ pad ∧
      Fintype.card (TreeVar Bs) ≤ pad ∧
      (∀ (s : Fin (d' + 1)) (g : Fin (2 ^ ℓ)),
        2 ^ Fintype.card {y // A.physLayout s y = g} ≤ pad) ∧
      ∀ (s : Fin (d' + 1)) (g : Fin (2 ^ ℓ)), 2 ^ A.summedBits s Bs g ≤ pad := by
  have hE : Fintype.card (Fin nE) = M := by rw [Fintype.card_fin]; exact hM
  have hO := orbPad_of_block hadm hb A hpad
  have hI := pad_index_of_block hadm hb A hE hA hpad
  have hT := pad_tuple_of_block hadm hb A hE hA 0 Bs hlen hpad
  refine ⟨hO.1, hO.2, hI.1, by simpa using hI.2 0 (Nat.zero_le _), hI.2 _ hlen, hT.1, hT.2.1,
    fun s => (pad_terminal_of_block hadm hb A hE hA s hpad).2,
    fun s => (pad_tuple_of_block hadm hb A hE hA s Bs hlen hpad).2.2⟩

@[blueprint "uni:ldata-p-f-eq"
  (statement := /-- \textbf{The images of the tuple representations of a level, computed.} For
    blocks $\mathbf{Bs}$ represented by $\mathit{BsF}$ with $|\mathbf{Bs}|\le r$, the block form
    of the pad and at most $S$ families of records of every tuple in its own direction: the
    images of the expressions of the representations of the tuples in their directions
    $\mathrm{dirOf}$, in the order of the enumeration, are $\mathrm{ldPF}$. (The producers of
    `pF`, $\mathbf{Bs}=D_1::B$, and `gF`, $\mathbf{Bs}=B$, of `uni:liftb-lift-gen-poly-time`.) -/)]
theorem ldPF_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (hadm : NetAdmissible M ℓ (d' + 1) r)
    (hb : 2 * M ≤ r * b) (hM : nE = M) (hA : A.Bounded c)
    (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad) {Bs : List (Finset (Fin nE ⊕ Fin nE))}
    {BsF : List (List ℕ)} (hB : BsIs Bs BsF) (hlen : Bs.length ≤ r)
    (hcap : ∀ lam : Tuple ↥(A.globalIndex A.sharpCut) Bs.length,
      (A.tupleRecords (dirOf A fun p => (lam p).1) fun p => (lam p).1).card ≤ Sc) :
    letI : ∀ (s : Fin (d' + 1)) (k : ℕ) (mu : Tuple ↥(A.globalIndex A.sharpCut) k),
        FinEnum ↥(A.tupleRecords s fun p => (mu p).1) :=
      fun s _ mu => tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) s fun p => (mu p).1
    (@Certified.enum _ (@Enum.tupleEnum _ (@Enum.globalIndexEnum _ _ _ _ _ _ A A.sharpCut
      (orbEnumL N A ha.2.2.2.2)) Bs.length)).map
      (fun (lam : Tuple ↥(A.globalIndex A.sharpCut) Bs.length) =>
        (ofExpr (N.tupleRep A adaptedPerm (dirOf A fun p => (lam p).1) Bs
          (fun p => (lam p).1)).toExpr).map (bitNum nE)) =
      ldPF pad Sc (2 ^ ℓ) (d' + 1) ad w BsF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ld_pads hadm hb hM hA hpad Bs hlen
  rw [ldPF, ← hB.length_eq]
  refine map_enum_ldTuples hw ha _ h1 h3 h4 h5 h6 _ _ fun lam => ?_
  rw [← ldDir_eq hw ha lam]
  exact img_toExpr_tupleRepF N A hw ha _ hB (fun p => (lam p).1) h1 h2 h6 h7 (h8 _) (h9 _)
    (hcap lam)

@[blueprint "uni:ldata-gp-f-eq"
  (statement := /-- \textbf{The images of the halves of the parents, computed.} For a level
    $D_1::\mathbf{Bs}$ represented by $l::\mathit{BsF}$ with $|\mathbf{Bs}|+1\le r$, the block
    form of the pad and at most $S$ families of records of every tuple of length
    $2^{|\mathbf{Bs}|}$ in its own direction: for every parent tuple (order of the enumeration),
    the images of the representations of its halves in their own directions are
    $\mathrm{ldGPF}$. (The producer of `gpF` of `uni:liftb-lift-gen-poly-time`.) -/)]
theorem ldGPF_eq (hw : NetIs N w) (ha : AtlasIs N A ad) (hadm : NetAdmissible M ℓ (d' + 1) r)
    (hb : 2 * M ≤ r * b) (hM : nE = M) (hA : A.Bounded c)
    (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad) (S₁ : Finset (Fin nE ⊕ Fin nE))
    {Bs : List (Finset (Fin nE ⊕ Fin nE))} {BsF : List (List ℕ)} (hB : BsIs Bs BsF)
    (hlen : Bs.length + 1 ≤ r)
    (hcap : ∀ mu : Tuple ↥(A.globalIndex A.sharpCut) Bs.length,
      (A.tupleRecords (dirOf A fun p => (mu p).1) fun p => (mu p).1).card ≤ Sc) :
    letI : ∀ (s : Fin (d' + 1)) (k : ℕ) (mu : Tuple ↥(A.globalIndex A.sharpCut) k),
        FinEnum ↥(A.tupleRecords s fun p => (mu p).1) :=
      fun s _ mu => tupleRecordsEnumL A (isEnum_orbA ha.2.2.2.2) s fun p => (mu p).1
    (@Certified.enum _ (@Enum.tupleEnum _ (@Enum.globalIndexEnum _ _ _ _ _ _ A A.sharpCut
      (orbEnumL N A ha.2.2.2.2)) (S₁ :: Bs).length)).map
      (fun (lam : Tuple ↥(A.globalIndex A.sharpCut) (S₁ :: Bs).length) =>
        ((ofExpr (N.tupleRep A adaptedPerm (dirOf A fun p => (Tuple.left lam p).1) Bs
            (fun p => (Tuple.left lam p).1)).toExpr).map (bitNum nE),
          (ofExpr (N.tupleRep A adaptedPerm (dirOf A fun p => (Tuple.right lam p).1) Bs
            (fun p => (Tuple.right lam p).1)).toExpr).map (bitNum nE))) =
      ldGPF pad Sc (2 ^ ℓ) (d' + 1) ad w BsF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ld_pads hadm hb hM hA hpad Bs (by omega)
  obtain ⟨-, -, -, -, g5, g6, -, -, -⟩ := ld_pads hadm hb hM hA hpad (S₁ :: Bs) hlen
  rw [ldGPF, ← hB.length_eq]
  refine map_enum_ldTuples hw ha _ h1 h3 h4 g5 g6 _ _ fun lam => ?_
  rw [ldHalfL, ldHalfR, encT_left _ _ lam h6, encT_right _ _ lam h6,
    ← ldDir_eq hw ha (Tuple.left lam),
    ← ldDir_eq hw ha (Tuple.right lam)]
  exact Prod.ext
    (img_toExpr_tupleRepF N A hw ha _ hB (fun p => (Tuple.left lam p).1) h1 h2 h6 h7 (h8 _)
      (h9 _) (hcap _))
    (img_toExpr_tupleRepF N A hw ha _ hB (fun p => (Tuple.right lam p).1) h1 h2 h6 h7 (h8 _)
      (h9 _) (hcap _))

end Images

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ldata-poly-time-tuples"
  (statement := /-- The tuples on numbers are polynomial-time. -/)]
theorem ldTuples' {pad L k : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hp : PolyTime pad)
    (hL : PolyTime L) (hk : PolyTime k) (ha : PolyTime ad) (hw : PolyTime w) :
    PolyTime fun x => ldTuples (pad x) (L x) (k x) (ad x) (w x) := by
  unfold ldTuples
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ldata-poly-time-tup"
  (statement := /-- The tuple on numbers at a position is polynomial-time. -/)]
theorem ldTup' {pad L k j : α → ℕ} {ad : α → AtlasData} {w : α → NetView} (hp : PolyTime pad)
    (hL : PolyTime L) (hk : PolyTime k) (ha : PolyTime ad) (hw : PolyTime w)
    (hj : PolyTime j) : PolyTime fun x => ldTup (pad x) (L x) (k x) (ad x) (w x) (j x) := by
  unfold ldTup
  fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:ldata-poly-time-dir"
  (statement := /-- The direction of an encoded tuple is polynomial-time. -/)]
theorem ldDir' {d L : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {t : α → List (List (ℕ × List ℕ))} (hd : PolyTime d) (hL : PolyTime L) (ha : PolyTime ad)
    (hw : PolyTime w) (ht : PolyTime t) :
    PolyTime fun x => ldDir (d x) (L x) (ad x) (w x) (t x) := by
  unfold ldDir
  fun_prop

@[fun_prop, blueprint "uni:ldata-poly-time-tv"
  (statement := /-- The views of the terms of a tuple representation are polynomial-time. -/)]
theorem ldTV' {pad S L s : α → ℕ} {w : α → NetView} {ad : α → AtlasData}
    {BsF : α → List (List ℕ)} {lamFs : α → List (List (ℕ × List ℕ))} (hp : PolyTime pad)
    (hS : PolyTime S) (hL : PolyTime L) (hs : PolyTime s) (hw : PolyTime w) (ha : PolyTime ad)
    (hB : PolyTime BsF) (hl : PolyTime lamFs) :
    PolyTime fun x => ldTV (pad x) (S x) (L x) (s x) (w x) (ad x) (BsF x) (lamFs x) := by
  unfold ldTV
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ldata-poly-time-half-l"
  (statement := /-- The left half of an encoded tuple is polynomial-time. -/)]
theorem ldHalfL' {pad k : α → ℕ} {t : α → List (List (ℕ × List ℕ))} (hp : PolyTime pad)
    (hk : PolyTime k) (ht : PolyTime t) : PolyTime fun x => ldHalfL (pad x) (k x) (t x) := by
  unfold ldHalfL
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ldata-poly-time-half-r"
  (statement := /-- The right half of an encoded tuple is polynomial-time. -/)]
theorem ldHalfR' {pad k : α → ℕ} {t : α → List (List (ℕ × List ℕ))} (hp : PolyTime pad)
    (hk : PolyTime k) (ht : PolyTime t) : PolyTime fun x => ldHalfR (pad x) (k x) (t x) := by
  unfold ldHalfR
  fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ldata-poly-time-pl"
  (statement := /-- The layout view of the physical blocks is polynomial-time. -/)]
theorem ldPL' {L s : α → ℕ} {w : α → NetView} {ad : α → AtlasData} (hL : PolyTime L)
    (hs : PolyTime s) (hw : PolyTime w) (ha : PolyTime ad) :
    PolyTime fun x => ldPL (L x) (s x) (w x) (ad x) := by
  unfold ldPL
  fun_prop

@[fun_prop, blueprint "uni:ldata-poly-time-p-f"
  (statement := /-- The producer of the images of the tuple representations is
    polynomial-time. -/)]
theorem ldPF' {pad S L d : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {BsF : α → List (List ℕ)} (hp : PolyTime pad) (hS : PolyTime S) (hL : PolyTime L)
    (hd : PolyTime d) (ha : PolyTime ad) (hw : PolyTime w) (hB : PolyTime BsF) :
    PolyTime fun x => ldPF (pad x) (S x) (L x) (d x) (ad x) (w x) (BsF x) := by
  unfold ldPF
  fun_prop

@[fun_prop, blueprint "uni:ldata-poly-time-gp-f"
  (statement := /-- The producer of the images of the halves of the parents is
    polynomial-time. -/)]
theorem ldGPF' {pad S L d : α → ℕ} {ad : α → AtlasData} {w : α → NetView}
    {BsF : α → List (List ℕ)} (hp : PolyTime pad) (hS : PolyTime S) (hL : PolyTime L)
    (hd : PolyTime d) (ha : PolyTime ad) (hw : PolyTime w) (hB : PolyTime BsF) :
    PolyTime fun x => ldGPF (pad x) (S x) (L x) (d x) (ad x) (w x) (BsF x) := by
  unfold ldGPF
  fun_prop

end PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[blueprint "uni:ldata-map-range"
  (statement := /-- A map over the positions $0,\dots,n-1$ of a polynomial-time function of the
    pair (input, position) is polynomial-time. -/)]
theorem ld_map_range {β : Type} [HasCode β] {G : α × ℕ → β} (hG : PolyTime G) {n : α → ℕ}
    (hn : PolyTime n) : PolyTime fun x => (List.range (n x)).map fun j => G (x, j) :=
  PolyTime.map (f := fun x j => G (x, j)) hG (by fun_prop)

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:ldata-poly-time-blocks-f"
  (statement := /-- The descent blocks on numbers, as a function of polynomial-time arguments, are
    polynomial-time. -/)]
theorem ld_blocksF' {n r : α → ℕ} (hn : PolyTime n) (hr : PolyTime r) :
    PolyTime fun x => blocksF (n x) (r x) :=
  PolyTime.comp blocksF_nsF_polyTime.1 (g := fun x => (n x, r x)) (by fun_prop)

/-- **One parent identity on first-order inputs.** -/
@[blueprint "uni:ldata-parent-one-gen-poly-time"
  (statement := /-- \textbf{One parent identity on first-order inputs.} For families of
    networks over $\{0,\dots,n-1\}$-types with atlases (words in $[2^\ell]^{d'+1}$), a level
    $D_1::\mathbf{Bs}$ of blocks represented by lists, and a parent tuple $\boldsymbol\lambda$
    whose encoding is a polynomial-time function: under $\mathrm{NetIs}$, $\mathrm{AtlasIs}$,
    the block form of the pads, $|\mathbf{Bs}|+1\le r$, $2^{|D_1|}\le\mathit{pad}$ and at most
    $S$ families of records of the parent and its halves at the directions used, the erased
    generator of the parent identity, as \texttt{lift.gen} calls it (layout views
    $\mathrm{physLView}$, directions $\mathrm{dirOf}$, adapted permutations, enumerations
    $\mathrm{tupleRecordsEnumL}$), is polynomial-time. (Instance of
    `uni:liftc-parent-gen-poly-time`.) -/)]
theorem LiftU.P.parentOne.gen_polyTime {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, TC0SubExp.Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, TC0SubExp.Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    {wv : α → NetView} {ad : α → AtlasData} {pad Sc : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (S₁ : ∀ x, Finset (Fin (nE x) ⊕ Fin (nE x))) (Bs : ∀ x, List (Finset (Fin (nE x) ⊕ Fin (nE x))))
    {lF : α → List ℕ} {BsF : α → List (List ℕ)} (hB : ∀ x, BsIs (S₁ x :: Bs x) (lF x :: BsF x))
    (lam : ∀ x, Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length)
    {tF : α → List (List (ℕ × List ℕ))} (htF : ∀ x, encT (A x) (orbA (N x) (A x)) (lam x) = tF x)
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x) (hlen : ∀ x, (Bs x).length + 1 ≤ r x)
    (hSc : ∀ x, 2 ^ (S₁ x).card ≤ pad x)
    (hSP : ∀ x, ((A x).tupleRecords (dirOf (A x) fun p => (lam x p).1)
      fun p => (lam x p).1).card ≤ Sc x)
    (hSL : ∀ x, ((A x).tupleRecords (dirOf (A x) fun p => (lam x p).1)
      fun p => (Tuple.left (lam x) p).1).card ≤ Sc x)
    (hSR : ∀ x, ((A x).tupleRecords (dirOf (A x) fun p => (lam x p).1)
      fun p => (Tuple.right (lam x) p).1).card ≤ Sc x)
    (hSL' : ∀ x, ((A x).tupleRecords (dirOf (A x) fun p => (Tuple.left (lam x) p).1)
      fun p => (Tuple.left (lam x) p).1).card ≤ Sc x)
    (hSR' : ∀ x, ((A x).tupleRecords (dirOf (A x) fun p => (Tuple.right (lam x) p).1)
      fun p => (Tuple.right (lam x) p).1).card ≤ Sc x)
    (hdP : PolyTime d') (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv)
    (haP : PolyTime ad) (hpP : PolyTime pad) (hScP : PolyTime Sc) (hlP : PolyTime lF)
    (hBP : PolyTime BsF) (htP : PolyTime tF) :
    PolyTime fun x =>
      letI : ∀ (s : Fin (d' x + 1)) (k : ℕ) (mu : Tuple ↥((A x).globalIndex (A x).sharpCut) k),
          FinEnum ↥((A x).tupleRecords s fun p => (mu p).1) :=
        fun s _ mu => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s fun p => (mu p).1
      (P.parent.gen
        (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
          (dirOf (A x) fun p => (lam x p).1))
        (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
          (dirOf (A x) fun p => (Tuple.left (lam x) p).1))
        (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
          (dirOf (A x) fun p => (Tuple.right (lam x) p).1))
        ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam x p).1) (S₁ x :: Bs x)
          (fun p => (lam x p).1))
        ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam x p).1) (Bs x)
          (fun p => (Tuple.left (lam x) p).1))
        ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam x p).1) (Bs x)
          (fun p => (Tuple.right (lam x) p).1))
        ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (Tuple.left (lam x) p).1) (Bs x)
          (fun p => (Tuple.left (lam x) p).1))
        ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (Tuple.right (lam x) p).1) (Bs x)
          (fun p => (Tuple.right (lam x) p).1))
        (S₁ x)).map (FStep.map (bitNum (nE x))) := by
  let _ : ∀ x (s : Fin (d' x + 1)) (k : ℕ) (mu : Tuple ↥((A x).globalIndex (A x).sharpCut) k),
      FinEnum ↥((A x).tupleRecords s fun p => (mu p).1) :=
    fun x s _ mu => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s fun p => (mu p).1
  have hos : ∀ x, IsEnum (orbA (N x) (A x)) := fun x => isEnum_orbA (ha x).2.2.2.2
  have hE : ∀ x, Fintype.card (Fin (nE x)) = M x := fun x => by rw [Fintype.card_fin]; exact hM x
  have hO := fun x => orbPad_of_block (hadm x) (hb x) (A x) (hpad x)
  have hpo : ∀ x (ω : (A x).Orbit), 2 ^ (A x).orbitDim ω ≤ pad x :=
    fun x ω => (Nat.self_le_factorial _).trans ((hO x).1 ω)
  have hT' := fun x s => (pad_terminal_of_block (hadm x) (hb x) (A x) (hE x) (hA x) s
    (hpad x)).2
  have hTP := fun x s => pad_tuple_of_block (hadm x) (hb x) (A x) (hE x) (hA x) s
    (S₁ x :: Bs x) (hlen x) (hpad x)
  have hTC := fun x s => pad_tuple_of_block (hadm x) (hb x) (A x) (hE x) (hA x) s
    (Bs x) (by have := hlen x; omega) (hpad x)
  have hBc : ∀ x, BsIs (Bs x) (BsF x) := fun x => (List.forall₂_cons.1 (hB x)).2
  have hkp : ∀ x, 2 ^ (Bs x).length ≤ pad x := fun x => (hTC x 0).1
  have hlB : ∀ x, (Bs x).length = (BsF x).length := fun x => (hBc x).length_eq
  have eL : ∀ x, encT (A x) (orbA (N x) (A x)) (Tuple.left (lam x)) =
      ldHalfL (pad x) (BsF x).length (tF x) := fun x => by
    rw [ldHalfL, ← htF, ← hlB, encT_left _ _ _ (hkp x)]
  have eR : ∀ x, encT (A x) (orbA (N x) (A x)) (Tuple.right (lam x)) =
      ldHalfR (pad x) (BsF x).length (tF x) := fun x => by
    rw [ldHalfR, ← htF, ← hlB, encT_right _ _ _ (hkp x)]
  have dP : ∀ x, ((dirOf (A x) fun p => (lam x p).1 : Fin (d' x + 1)) : ℕ) =
      ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x) (tF x) := fun x => by
    rw [← htF]; exact ldDir_eq (hw x) (ha x) (lam x)
  have dL : ∀ x, ((dirOf (A x) fun p => (Tuple.left (lam x) p).1 : Fin (d' x + 1)) : ℕ) =
      ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x)
        (ldHalfL (pad x) (BsF x).length (tF x)) := fun x => by
    rw [← eL]; exact ldDir_eq (hw x) (ha x) (Tuple.left (lam x))
  have dR : ∀ x, ((dirOf (A x) fun p => (Tuple.right (lam x) p).1 : Fin (d' x + 1)) : ℕ) =
      ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x)
        (ldHalfR (pad x) (BsF x).length (tF x)) := fun x => by
    rw [← eR]; exact ldDir_eq (hw x) (ha x) (Tuple.right (lam x))
  have hS1 : ∀ x, ∀ y, y ∈ S₁ x ↔ bitNum (nE x) y ∈ lF x :=
    fun x => (List.forall₂_cons.1 (hB x)).1
  exact P.parent.gen_polyTime (X := fun x => Fin (nE x) ⊕ Fin (nE x))
    (θ := fun x => bitNum (nE x))
    (fun x => layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
      (dirOf (A x) fun p => (lam x p).1))
    (fun x => layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
      (dirOf (A x) fun p => (Tuple.left (lam x) p).1))
    (fun x => layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
      (dirOf (A x) fun p => (Tuple.right (lam x) p).1))
    (fun x ρ => termIsAt_tupleRep (N x) (A x)
      (dirOf (A x) fun p => (lam x p).1) (hw x) (ha x).wordsU (ha x).wordsV (hos x)
      (forall₂_ovsF (hw x) (ha x) (dirOf (A x) fun p => (lam x p).1) (hpo x)) (hB x)
      (fun p => (lam x p).1) ρ (hO x).1
      (hTP x (dirOf (A x) fun p => (lam x p).1)).1
      (hTP x (dirOf (A x) fun p => (lam x p).1)).2.1
      (hT' x (dirOf (A x) fun p => (lam x p).1))
      (hTP x (dirOf (A x) fun p => (lam x p).1)).2.2)
    (fun x => ldTV_eq (hw x) (ha x) (dirOf (A x) fun p => (lam x p).1)
      (fun p => (lam x p).1) (hO x).2 (hpo x) (hSP x))
    (fun x ρ => termIsAt_tupleRep (N x) (A x)
      (dirOf (A x) fun p => (lam x p).1) (hw x) (ha x).wordsU (ha x).wordsV (hos x)
      (forall₂_ovsF (hw x) (ha x) (dirOf (A x) fun p => (lam x p).1) (hpo x)) (hBc x)
      (fun p => (Tuple.left (lam x) p).1) ρ (hO x).1
      (hTC x (dirOf (A x) fun p => (lam x p).1)).1
      (hTC x (dirOf (A x) fun p => (lam x p).1)).2.1
      (hT' x (dirOf (A x) fun p => (lam x p).1))
      (hTC x (dirOf (A x) fun p => (lam x p).1)).2.2)
    (fun x => ldTV_eq (hw x) (ha x) (dirOf (A x) fun p => (lam x p).1)
      (fun p => (Tuple.left (lam x) p).1) (hO x).2 (hpo x) (hSL x))
    (fun x ρ => termIsAt_tupleRep (N x) (A x)
      (dirOf (A x) fun p => (lam x p).1) (hw x) (ha x).wordsU (ha x).wordsV (hos x)
      (forall₂_ovsF (hw x) (ha x) (dirOf (A x) fun p => (lam x p).1) (hpo x)) (hBc x)
      (fun p => (Tuple.right (lam x) p).1) ρ (hO x).1
      (hTC x (dirOf (A x) fun p => (lam x p).1)).1
      (hTC x (dirOf (A x) fun p => (lam x p).1)).2.1
      (hT' x (dirOf (A x) fun p => (lam x p).1))
      (hTC x (dirOf (A x) fun p => (lam x p).1)).2.2)
    (fun x => ldTV_eq (hw x) (ha x) (dirOf (A x) fun p => (lam x p).1)
      (fun p => (Tuple.right (lam x) p).1) (hO x).2 (hpo x) (hSR x))
    (fun x ρ => termIsAt_tupleRep (N x) (A x)
      (dirOf (A x) fun p => (Tuple.left (lam x) p).1) (hw x) (ha x).wordsU (ha x).wordsV (hos x)
      (forall₂_ovsF (hw x) (ha x) (dirOf (A x) fun p => (Tuple.left (lam x) p).1) (hpo x)) (hBc x)
      (fun p => (Tuple.left (lam x) p).1) ρ (hO x).1
      (hTC x (dirOf (A x) fun p => (Tuple.left (lam x) p).1)).1
      (hTC x (dirOf (A x) fun p => (Tuple.left (lam x) p).1)).2.1
      (hT' x (dirOf (A x) fun p => (Tuple.left (lam x) p).1))
      (hTC x (dirOf (A x) fun p => (Tuple.left (lam x) p).1)).2.2)
    (fun x => ldTV_eq (hw x) (ha x) (dirOf (A x) fun p => (Tuple.left (lam x) p).1)
      (fun p => (Tuple.left (lam x) p).1) (hO x).2 (hpo x) (hSL' x))
    (fun x ρ => termIsAt_tupleRep (N x) (A x)
      (dirOf (A x) fun p => (Tuple.right (lam x) p).1) (hw x) (ha x).wordsU (ha x).wordsV (hos x)
      (forall₂_ovsF (hw x) (ha x) (dirOf (A x) fun p => (Tuple.right (lam x) p).1) (hpo x)) (hBc x)
      (fun p => (Tuple.right (lam x) p).1) ρ (hO x).1
      (hTC x (dirOf (A x) fun p => (Tuple.right (lam x) p).1)).1
      (hTC x (dirOf (A x) fun p => (Tuple.right (lam x) p).1)).2.1
      (hT' x (dirOf (A x) fun p => (Tuple.right (lam x) p).1))
      (hTC x (dirOf (A x) fun p => (Tuple.right (lam x) p).1)).2.2)
    (fun x => ldTV_eq (hw x) (ha x) (dirOf (A x) fun p => (Tuple.right (lam x) p).1)
      (fun p => (Tuple.right (lam x) p).1) (hO x).2 (hpo x) (hSR' x))
    (fun x => by rw [finsetView_moveSet_bitNum _ _ (hS1 x), length_physLView])
    (N := fun x => min (pad x) (2 ^ (blockPart (2 * (wv x).1.length) (lF x)).length))
    (fun x => by
      refine min_eq_right ?_
      have h := length_finsetView_moveSet (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU
        (ha x).wordsV (dirOf (A x) fun p => (lam x p).1)) (S₁ x)
      rw [finsetView_moveSet_bitNum _ _ (hS1 x), length_physLView] at h
      rw [h]; exact hSc x)
    ((show PolyTime fun x => ldPL (2 ^ ℓ x)
        (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x) (tF x)) (wv x) (ad x)
        by fun_prop).congr fun x => by rw [dP x]; rfl)
    ((show PolyTime fun x => ldPL (2 ^ ℓ x)
        (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x)
        (ldHalfL (pad x) (BsF x).length (tF x))) (wv x) (ad x)
        by fun_prop).congr fun x => by rw [dL x]; rfl)
    ((show PolyTime fun x => ldPL (2 ^ ℓ x)
        (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x)
        (ldHalfR (pad x) (BsF x).length (tF x))) (wv x) (ad x)
        by fun_prop).congr fun x => by rw [dR x]; rfl)
    ((show PolyTime fun x => ldTV (pad x) (Sc x) (2 ^ ℓ x)
        (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x) (tF x)) (wv x) (ad x) (lF x :: BsF x)
        (tF x) by fun_prop).congr fun x => by rw [dP x, ← htF x]; rfl)
    ((show PolyTime fun x => ldTV (pad x) (Sc x) (2 ^ ℓ x)
        (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x) (tF x)) (wv x) (ad x) (BsF x)
        (ldHalfL (pad x) (BsF x).length (tF x))
        by fun_prop).congr fun x => by rw [dP x, ← eL x]; rfl)
    ((show PolyTime fun x => ldTV (pad x) (Sc x) (2 ^ ℓ x)
        (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x) (tF x)) (wv x) (ad x) (BsF x)
        (ldHalfR (pad x) (BsF x).length (tF x))
        by fun_prop).congr fun x => by rw [dP x, ← eR x]; rfl)
    ((show PolyTime fun x => ldTV (pad x) (Sc x) (2 ^ ℓ x)
        (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x)
        (ldHalfL (pad x) (BsF x).length (tF x))) (wv x) (ad x) (BsF x)
        (ldHalfL (pad x) (BsF x).length (tF x))
        by fun_prop).congr fun x => by rw [dL x, ← eL x]; rfl)
    ((show PolyTime fun x => ldTV (pad x) (Sc x) (2 ^ ℓ x)
        (ldDir (d' x + 1) (2 ^ ℓ x) (ad x) (wv x)
        (ldHalfR (pad x) (BsF x).length (tF x))) (wv x) (ad x) (BsF x)
        (ldHalfR (pad x) (BsF x).length (tF x))
        by fun_prop).congr fun x => by rw [dR x, ← eR x]; rfl)
    (by fun_prop) (by fun_prop)

/-- **The parent identities of one level on first-order inputs.** -/
@[blueprint "uni:ldata-parents-gen-poly-time-block"
  (statement := /-- \textbf{The parent identities of one level, certified.} Under the
    hypotheses of `uni:ldata-parent-one-gen-poly-time` for every parent tuple of the level
    (caps at the directions used): the list over the parent tuples, in the order of
    $\mathrm{tupleEnum}(\mathrm{globalIndexEnum}(A,\mathrm{sharpCut}))$ with the orbits
    $\mathrm{orbA}$, of the erased generators of the parent identities exactly as
    \texttt{lift.gen} calls them is polynomial-time. -/)]
theorem LiftU.P.parents.gen_polyTime_block {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, TC0SubExp.Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, TC0SubExp.Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    {wv : α → NetView} {ad : α → AtlasData} {pad Sc : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (S₁ : ∀ x, Finset (Fin (nE x) ⊕ Fin (nE x)))
    (Bs : ∀ x, List (Finset (Fin (nE x) ⊕ Fin (nE x))))
    {lF : α → List ℕ} {BsF : α → List (List ℕ)} (hB : ∀ x, BsIs (S₁ x :: Bs x) (lF x :: BsF x))
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x) (hlen : ∀ x, (Bs x).length + 1 ≤ r x)
    (hSc : ∀ x, 2 ^ (S₁ x).card ≤ pad x)
    (hSP : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1).card ≤ Sc x)
    (hSL : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ Sc x)
    (hSR : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ Sc x)
    (hSL' : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (Tuple.left lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ Sc x)
    (hSR' : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (Tuple.right lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ Sc x)
    (hdP : PolyTime d') (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv)
    (haP : PolyTime ad) (hpP : PolyTime pad) (hScP : PolyTime Sc) (hlP : PolyTime lF)
    (hBP : PolyTime BsF) :
    PolyTime fun x =>
      letI : ∀ (s : Fin (d' x + 1)) (k : ℕ) (mu : Tuple ↥((A x).globalIndex (A x).sharpCut) k),
          FinEnum ↥((A x).tupleRecords s fun p => (mu p).1) :=
        fun s _ mu => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s fun p => (mu p).1
      (@Certified.enum _ (@Enum.tupleEnum _ (@Enum.globalIndexEnum _ _ _ _ _ _ (A x)
        (A x).sharpCut (orbEnumL (N x) (A x) (ha x).2.2.2.2)) (S₁ x :: Bs x).length)).map
        fun (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length) =>
        (P.parent.gen
          (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
            (dirOf (A x) fun p => (lam p).1))
          (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
            (dirOf (A x) fun p => (Tuple.left lam p).1))
          (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
            (dirOf (A x) fun p => (Tuple.right lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam p).1) (S₁ x :: Bs x)
            (fun p => (lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam p).1) (Bs x)
            (fun p => (Tuple.left lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam p).1) (Bs x)
            (fun p => (Tuple.right lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (Tuple.left lam p).1) (Bs x)
            (fun p => (Tuple.left lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (Tuple.right lam p).1)
            (Bs x) (fun p => (Tuple.right lam p).1))
          (S₁ x)).map (FStep.map (bitNum (nE x))) := by
  have hE : ∀ x, Fintype.card (Fin (nE x)) = M x := fun x => by rw [Fintype.card_fin]; exact hM x
  have hO := fun x => orbPad_of_block (hadm x) (hb x) (A x) (hpad x)
  have hI := fun x => pad_index_of_block (hadm x) (hb x) (A x) (hE x) (hA x) (hpad x)
  have hTP := fun x => pad_tuple_of_block (hadm x) (hb x) (A x) (hE x) (hA x) 0
    (S₁ x :: Bs x) (hlen x) (hpad x)
  have hlB : ∀ x, (S₁ x :: Bs x).length = (BsF x).length + 1 := fun x => by
    rw [(hB x).length_eq, List.length_cons]
  have hcard : ∀ x, ((A x).globalIndex (A x).sharpCut).card ≤ pad x := fun x => by
    simpa using (hI x).2 0 (Nat.zero_le _)
  have hL := fun x => encT_ldLam (L := 2 ^ ℓ x) (hw x) (ha x) (S₁ x :: Bs x).length
    (fun ω => (hO x).1 ω) (hI x).1 (hcard x) ((hI x).2 _ (hlen x)) (hTP x).1
  -- the parent at every position
  have hP := LiftU.P.parentOne.gen_polyTime (α := α × ℕ) (fun q => N q.1) (fun q => A q.1)
    (fun q => hw q.1) (fun q => ha q.1) (fun q => S₁ q.1) (fun q => Bs q.1) (fun q => hB q.1)
    (fun q => letI : FinEnum (A q.1).Orbit := orbEnumL (N q.1) (A q.1) (ha q.1).2.2.2.2
      letI : FinEnum ↥((A q.1).globalIndex (A q.1).sharpCut) :=
        Enum.globalIndexEnum (A q.1) (A q.1).sharpCut
      letI : ∀ k, FinEnum (Tuple ↥((A q.1).globalIndex (A q.1).sharpCut) k) :=
        fun k => Enum.tupleEnum _ k
      ldLam (A q.1) (A q.1).sharpCut _ q.2)
    (tF := fun q => ldTup (pad q.1) (2 ^ ℓ q.1) ((BsF q.1).length + 1) (ad q.1) (wv q.1) q.2)
    (fun q => by rw [← hlB]; exact (hL q.1).2 q.2)
    (fun q => hadm q.1) (fun q => hb q.1) (fun q => hM q.1) (fun q => hA q.1) (fun q => hpad q.1)
    (fun q => hlen q.1) (fun q => hSc q.1) (fun q => hSP q.1 _) (fun q => hSL q.1 _)
    (fun q => hSR q.1 _) (fun q => hSL' q.1 _) (fun q => hSR' q.1 _)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)
  refine (ld_map_range hP (n := fun x => (ldTuples (pad x) (2 ^ ℓ x) ((BsF x).length + 1)
    (ad x) (wv x)).length) (by fun_prop)).congr fun x => ?_
  rw [← hlB, ← (hL x).1]
  let _ : FinEnum (A x).Orbit := orbEnumL (N x) (A x) (ha x).2.2.2.2
  let _ : FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
    Enum.globalIndexEnum (A x) (A x).sharpCut
  let _ : FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length) :=
    Enum.tupleEnum _ _
  dsimp only
  rw [map_enum_eq_map_range_ldLam (A x) (A x).sharpCut]

/-- **The parent identities of a level of the descent on first-order inputs.** -/
@[blueprint "uni:ldata-parents-descent-gen-poly-time-block"
  (statement := /-- \textbf{The parent identities of a level of the descent.} The same as
    `uni:ldata-parents-gen-poly-time-block` for the level $i$ of the descent blocks of
    $\mathrm{blkOf}$ (the blocks on numbers $\mathrm{blocksF}(n_E,r)$ dropped by $i$, computed
    inside): the hypotheses on the blocks are discharged by `uni:gtup-bs-is-blocks-f` and
    `uni:gtup-pad-blocks-of-block`. -/)]
theorem LiftU.P.parentsDescent.gen_polyTime_block {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, TC0SubExp.Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, TC0SubExp.Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    {wv : α → NetView} {ad : α → AtlasData} {pad Sc : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (hr : ∀ x, 0 < r x) {i : α → ℕ}
    (S₁ : ∀ x, Finset (Fin (nE x) ⊕ Fin (nE x)))
    (Bs : ∀ x, List (Finset (Fin (nE x) ⊕ Fin (nE x))))
    (hlev : ∀ x, (descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x))).drop (i x) =
      S₁ x :: Bs x)
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x)
    (hSP : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1).card ≤ Sc x)
    (hSL : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ Sc x)
    (hSR : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ Sc x)
    (hSL' : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (Tuple.left lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ Sc x)
    (hSR' : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (Tuple.right lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ Sc x)
    (hdP : PolyTime d') (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv)
    (haP : PolyTime ad) (hpP : PolyTime pad) (hScP : PolyTime Sc) (hrP : PolyTime r)
    (hiP : PolyTime i) :
    PolyTime fun x =>
      letI : ∀ (s : Fin (d' x + 1)) (k : ℕ) (mu : Tuple ↥((A x).globalIndex (A x).sharpCut) k),
          FinEnum ↥((A x).tupleRecords s fun p => (mu p).1) :=
        fun s _ mu => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s fun p => (mu p).1
      (@Certified.enum _ (@Enum.tupleEnum _ (@Enum.globalIndexEnum _ _ _ _ _ _ (A x)
        (A x).sharpCut (orbEnumL (N x) (A x) (ha x).2.2.2.2)) (S₁ x :: Bs x).length)).map
        fun (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length) =>
        (P.parent.gen
          (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
            (dirOf (A x) fun p => (lam p).1))
          (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
            (dirOf (A x) fun p => (Tuple.left lam p).1))
          (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV
            (dirOf (A x) fun p => (Tuple.right lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam p).1) (S₁ x :: Bs x)
            (fun p => (lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam p).1) (Bs x)
            (fun p => (Tuple.left lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (lam p).1) (Bs x)
            (fun p => (Tuple.right lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (Tuple.left lam p).1) (Bs x)
            (fun p => (Tuple.left lam p).1))
          ((N x).tupleRep (A x) adaptedPerm (dirOf (A x) fun p => (Tuple.right lam p).1)
            (Bs x) (fun p => (Tuple.right lam p).1))
          (S₁ x)).map (FStep.map (bitNum (nE x))) := by
  have hn : ∀ x, (wv x).1.length = nE x := fun x => by rw [← (hw x).1]; simp
  have hBs : ∀ x, BsIs (S₁ x :: Bs x) ((blocksF (nE x) (r x)).drop (i x)) := fun x => by
    rw [← hlev x]; exact List.forall₂_drop (i x) (bsIs_blocksF (nE := nE x) (hr x))
  have hc : ∀ x, ∃ l t, (blocksF (nE x) (r x)).drop (i x) = l :: t := fun x => by
    rcases h : (blocksF (nE x) (r x)).drop (i x) with _ | ⟨l, t⟩
    · have := hBs x; rw [h] at this; cases this
    · exact ⟨l, t, rfl⟩
  have hB : ∀ x, BsIs (S₁ x :: Bs x)
      (((blocksF (wv x).1.length (r x)).drop (i x)).headD [] ::
        ((blocksF (wv x).1.length (r x)).drop (i x)).tail) := fun x => by
    obtain ⟨l, t, h⟩ := hc x
    have := hBs x
    rw [hn x, h]; rw [h] at this; exact this
  have hlen : ∀ x, (Bs x).length + 1 ≤ r x := fun x => by
    have h := congrArg List.length (hlev x)
    rw [List.length_drop, descentBlocks, List.length_ofFn] at h
    simp only [List.length_cons] at h
    omega
  have hSc : ∀ x, 2 ^ (S₁ x).card ≤ pad x := fun x => by
    have hmem : S₁ x ∈ descentBlocks (blkOf (enum (Fin (nE x) ⊕ Fin (nE x))) (hr x)) :=
      List.mem_of_mem_drop (by rw [hlev x]; exact List.mem_cons_self)
    have h2b : 2 ^ b x ≤ pad x :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)) (hpad x)
    have hl := pad_blocks_of_block (nE := nE x) (hr x) (by rw [hM x]; exact hb x) h2b
      (((enum ↥(S₁ x)).map Subtype.val).map (bitNum (nE x)))
      (by rw [← map_enum_descentBlocks (hr x)]; exact List.mem_map_of_mem hmem)
    rwa [List.length_map, List.length_map, length_eq_card_of_nodup_complete _ (nodup_enum _)
      (fun y => mem_enum y), Fintype.card_coe] at hl
  exact LiftU.P.parents.gen_polyTime_block N A hw ha S₁ Bs hB hadm hb hM hA hpad hlen hSc
    hSP hSL hSR hSL' hSR' hdP hLP hwP haP hpP hScP (by fun_prop) (by fun_prop)

/-- **The lifting step at the network on first-order inputs.** -/
@[blueprint "uni:ldata-lift-gen-poly-time-block"
  (statement := /-- \textbf{The lifting step at the network, certified on first-order inputs.}
    For a level $D_1::\mathbf{Bs}$ represented by lists, under the hypotheses of
    `uni:ldata-parents-gen-poly-time-block` and at most $S$ families of records of every child
    tuple in its own direction: the generator of \texttt{lem:lift} at the network (adapted
    permutations, sharp cutoffs, directions $\mathrm{dirOf}$, layout views $\mathrm{physLView}$
    along $\mathrm{bitNum}$, the instances of `uni:ldata-parents-gen-poly-time-block`), erased
    along $\mathrm{bitNum}$, is polynomial-time. Every hypothesis of
    `uni:liftb-lift-gen-poly-time` is discharged (`hps` by `rfl`). -/)]
theorem LiftU.P.lift.gen_polyTime_block {nU nV nE d' ℓ M r b c : α → ℕ}
    (N : ∀ x, TC0SubExp.Network (Fin (nU x)) (Fin (nV x)) (Fin (nE x)))
    (A : ∀ x, TC0SubExp.Atlas.Atlas (N x).toBigraph (d' x + 1) (2 ^ ℓ x))
    {wv : α → NetView} {ad : α → AtlasData} {pad Sc : α → ℕ}
    (hw : ∀ x, NetIs (N x) (wv x)) (ha : ∀ x, AtlasIs (N x) (A x) (ad x))
    (S₁ : ∀ x, Finset (Fin (nE x) ⊕ Fin (nE x)))
    (Bs : ∀ x, List (Finset (Fin (nE x) ⊕ Fin (nE x))))
    {lF : α → List ℕ} {BsF : α → List (List ℕ)} (hB : ∀ x, BsIs (S₁ x :: Bs x) (lF x :: BsF x))
    (hadm : ∀ x, NetAdmissible (M x) (ℓ x) (d' x + 1) (r x)) (hb : ∀ x, 2 * M x ≤ r x * b x)
    (hM : ∀ x, nE x = M x) (hA : ∀ x, (A x).Bounded (c x))
    (hpad : ∀ x, 2 ^ (2 * (c x + 1) * b x) ≤ pad x) (hlen : ∀ x, (Bs x).length + 1 ≤ r x)
    (hSc : ∀ x, 2 ^ (S₁ x).card ≤ pad x)
    (hSP : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1) fun p => (lam p).1).card ≤ Sc x)
    (hSL : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ Sc x)
    (hSR : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ Sc x)
    (hSL' : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (Tuple.left lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ Sc x)
    (hSR' : ∀ x (lam : Tuple ↥((A x).globalIndex (A x).sharpCut) (S₁ x :: Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (Tuple.right lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ Sc x)
    (hdP : PolyTime d') (hLP : PolyTime fun x => 2 ^ ℓ x) (hwP : PolyTime wv)
    (haP : PolyTime ad) (hpP : PolyTime pad) (hScP : PolyTime Sc) (hlP : PolyTime lF)
    (hBP : PolyTime BsF)
    (hcapC : ∀ x (mu : Tuple ↥((A x).globalIndex (A x).sharpCut) (Bs x).length),
      ((A x).tupleRecords (dirOf (A x) fun p => (mu p).1) fun p => (mu p).1).card ≤ Sc x) :
    PolyTime fun x =>
      letI : FinEnum (A x).Orbit := orbEnumL (N x) (A x) (ha x).2.2.2.2
      letI : FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
        Enum.globalIndexEnum (A x) (A x).sharpCut
      letI : ∀ k, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) k) :=
        fun k => Enum.tupleEnum _ k
      letI : ∀ (s : Fin (d' x + 1)) (k : ℕ) (mu : Tuple ↥((A x).globalIndex (A x).sharpCut) k),
          FinEnum ↥((A x).tupleRecords s fun p => (mu p).1) :=
        fun s _ mu => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s fun p => (mu p).1
      (P.lift.gen (N x) (A x) adaptedPerm (A x).sharpCut (S₁ x) (Bs x)
        (fun lam => dirOf (A x) fun p => (lam p).1) (fun mu => dirOf (A x) fun p => (mu p).1)
        (bitNum (nE x)) (fun s => physLView (2 ^ ℓ x) s (wv x) (wordsN (2 ^ ℓ x) (ad x).1)
          (wordsN (2 ^ ℓ x) (ad x).2.1))
        (fun s => layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV s)).map
        (FStep.map (bitNum (nE x))) := by
  have hS1 : ∀ x, ∀ y, y ∈ S₁ x ↔ bitNum (nE x) y ∈ lF x :=
    fun x => (List.forall₂_cons.1 (hB x)).1
  have hBc : ∀ x, BsIs (Bs x) (BsF x) := fun x => (List.forall₂_cons.1 (hB x)).2
  have hs : ∀ x (s : Fin (d' x + 1)), finsetView (physLView (2 ^ ℓ x) s (wv x)
      (wordsN (2 ^ ℓ x) (ad x).1) (wordsN (2 ^ ℓ x) (ad x).2.1)).2.length
      (moveSet (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV s) (S₁ x)) =
      blockPart (2 * (wv x).1.length) (lF x) := fun x s => by
    rw [finsetView_moveSet_bitNum _ _ (hS1 x), length_physLView]
  let _ : ∀ x, FinEnum (A x).Orbit := fun x => orbEnumL (N x) (A x) (ha x).2.2.2.2
  let _ : ∀ x, FinEnum ↥((A x).globalIndex (A x).sharpCut) :=
    fun x => Enum.globalIndexEnum (A x) (A x).sharpCut
  let _ : ∀ x k, FinEnum (Tuple ↥((A x).globalIndex (A x).sharpCut) k) :=
    fun x k => Enum.tupleEnum _ k
  let _ : ∀ x (s : Fin (d' x + 1)) (k : ℕ) (mu : Tuple ↥((A x).globalIndex (A x).sharpCut) k),
      FinEnum ↥((A x).tupleRecords s fun p => (mu p).1) :=
    fun x s _ mu => tupleRecordsEnumL (A x) (isEnum_orbA (ha x).2.2.2.2) s fun p => (mu p).1
  refine P.lift.gen_polyTime (fun x => bitNum_injective)
    (fun x s => layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU (ha x).wordsV s)
    (fun x => ldPF_eq (hw x) (ha x) (hadm x) (hb x) (hM x) (hA x) (hpad x) (hB x) (hlen x)
      (hSP x))
    (fun x => ldPF_eq (hw x) (ha x) (hadm x) (hb x) (hM x) (hA x) (hpad x) (hBc x)
      (by have := hlen x; omega) (hcapC x))
    (fun x => ldGPF_eq (hw x) (ha x) (hadm x) (hb x) (hM x) (hA x) (hpad x) (S₁ x) (hBc x)
      (hlen x) (hcapC x))
    (fun x => rfl)
    (Nn := fun x => min (pad x) (2 ^ (blockPart (2 * (wv x).1.length) (lF x)).length))
    (fun x => by
      rw [two_pow_length_enum_eq _ _ (hs x 0)]
      refine (min_eq_right ?_).symm
      have h := length_finsetView_moveSet (layoutIs_physLView (N x) (hw x) (A x) (ha x).wordsU
        (ha x).wordsV 0) (S₁ x)
      rw [hs x 0] at h
      rw [h]; exact hSc x)
    (r := fun x m => fixPV (2 * (wv x).1.length) (blockPart (2 * (wv x).1.length) (lF x)) m)
    (fun x m y => by
      rw [fix_funAt_get _ _ (hs x 0) m y, length_physLView])
    (by fun_prop) (by fun_prop) (by fun_prop)
    (LiftU.P.parents.gen_polyTime_block N A hw ha S₁ Bs hB hadm hb hM hA hpad hlen hSc
      hSP hSL hSR hSL' hSR' hdP hLP hwP haP hpP hScP hlP hBP)
    (by fun_prop) (by fun_prop)

end Cert

end TC0SubExp
