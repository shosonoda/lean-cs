import TC0SubExp.Uniform.Reduce.Threshold
import TC0SubExp.Uniform.Cert.MainGen
import TC0SubExp.Uniform.Side.Budget

/-!
# The threshold implies every cap on a record count (stage P2, part I-gate, step 0)

The end certificates of the pipeline take caps on the numbers of records (and, at the root, on
the size of a tuple representation) as hypotheses, with the cap `S` a datum:

* terminal (`L.term.genR_polyTime_block`, `Uniform/Side/TermDataCert.lean`): `hSo` (the records
  of one orbit, in every direction) and `hSt` (the records of a tuple of length `2 ^ 0`);
* root (`Certified.L.rootCert.gen_polyTime_of_block`, `Uniform/Cert/DescentRootCert.lean`):
  `hS` (the size of the tuple representation of the root);
* lifting step (`LiftU.P.lift.gen_polyTime_block`, `LiftU.P.parents.gen_polyTime_block`,
  `Uniform/Side/LiftDataCert.lean`): `hSP` (parent at its own direction), `hSL`, `hSR` (halves
  at the parent's direction), `hSL'`, `hSR'` (halves at their own directions), `hcapC` (every
  child at its own direction), and the pad `hSc` of the first block.

This file proves each of them, in the literal form of the hypothesis, at `S := P` for the
numbered network `netFin H` of a CNF `H` of width at most `w` with at most five occurrences per
variable, its computed atlas `netAtlas (netFin H)`, the directions `dirOf` and the large branch
`netThreshold ≤ |H|_lits`, as soon as `2 ^ (c · spe(m)) (|H| + 2) ^ c ≤ P` with
`c ≥ thrConst w`. No new constant is needed.

* `card_orbitRecs_le_pad_of_block`: the records of one orbit are at most `2 ^ (2 (c + 1) b)`
  (block form, every direction): `C(2^D, a) 2^a ≤ 2^(2·2^D)`,
  `(bud(D)+1)(2^D+1)^D ≤ 2^(d²+3d)`
  and `2·2^d + d² + 3d ≤ (8d+1) 2^d ≤ b`.
* `netCharge_le_of_threshold`: the charge of the computed atlas is at most `P`; the record caps
  follow from `card_tupleRecords_le_liftCharge` at the good budget (`dirOf_spec`, and
  `readBudget_left_add_right` for the halves at the parent's direction).
-/

namespace TC0SubExp

namespace Uniform

namespace Threshold

open Kernel Lift Uniform.Side Certified

/-! ## The records of one orbit, block form -/

section Block

variable {U V E : Type*} {G : Atlas.Bigraph U V E}

/-- `C(n, a) 2 ^ a ≤ 2 ^ (2 n)`. -/
@[blueprint "uni:gcap-choose-mul-two-pow"
  (statement := /-- For all $n,a$: $\binom na2^a\le2^{2n}$ (the coefficient vanishes for
    $a>n$). -/)]
theorem choose_mul_two_pow_le (n a : ℕ) : n.choose a * 2 ^ a ≤ 2 ^ (2 * n) := by
  rcases le_or_gt a n with h | h
  · calc n.choose a * 2 ^ a ≤ 2 ^ n * 2 ^ n :=
          Nat.mul_le_mul (Nat.choose_le_two_pow n a) (Nat.pow_le_pow_right (by norm_num) h)
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    exact Nat.zero_le _

/-- The exponent of the records of one orbit is below the block size. -/
@[blueprint "uni:gcap-orbit-exp-le-block"
  (statement := /-- For admissible parameters $(M;\ell,d,r)$ and $2M\le rb$:
    $2\cdot2^d+d^2+3d\le b$ (from $(8d+1)2^d\le b$ and $1\le d<2^d$). -/)]
theorem orbitExp_le_block {M ℓ d r b : ℕ} (h : NetAdmissible M ℓ d r) (hb : 2 * M ≤ r * b) :
    2 * 2 ^ d + (d ^ 2 + 3 * d) ≤ b := by
  have hw := orbitWork_le_block h hb
  have hd : 1 ≤ d := h.dim_pos
  have hd2 : d < 2 ^ d := Nat.lt_two_pow_self
  nlinarith

/-- **The records of one orbit** are at most the pad of the blocks, in every direction. -/
@[blueprint "uni:gcap-card-orbit-recs-le-pad-of-block"
  (statement := /-- \textbf{The records of one orbit under the pad of the blocks.} For
    admissible parameters $(M;\ell,d,r)$, $2M\le rb$, an atlas with words in $[2^\ell]^d$, an
    index $\lambda$ of the sharp index set, an orbit $\omega$ and \emph{every} direction $s$:
    if $2^{2(c+1)b}\le\mathit{pad}$, the orbit $\omega$ has at most $\mathit{pad}$ records of
    $\lambda$ in the direction $s$. Indeed (`card\_orbitRecs\_dirIndex\_le`) their number is
    at most $\binom{2^D}a2^a(\mathrm{bud}(D)+1)(2^D+1)^D\le2^{2\cdot2^d}\cdot2^{d^2+3d}$ for
    $D=d_\omega\le d$, and $2\cdot2^d+d^2+3d\le(8d+1)2^d\le b$. -/)]
theorem card_orbitRecs_le_pad_of_block {M ℓ d r b c : ℕ} (h : NetAdmissible M ℓ d r)
    (hb : 2 * M ≤ r * b) (A : Atlas.Atlas G d (2 ^ ℓ)) {pad : ℕ}
    (hpad : 2 ^ (2 * (c + 1) * b) ≤ pad) (lam : A.Index)
    (hlam : lam ∈ A.globalIndex A.sharpCut) (ω : A.Orbit) (s : Fin d) :
    (orbitRecs (ω.signature.dirIndex s) (lam ω)).card ≤ pad := by
  have h1 := A.card_orbitRecs_dirIndex_le A.sharpCut s lam hlam ω
  have hD : A.orbitDim ω ≤ d := by
    have := Finset.card_le_univ ω.signature.active
    simpa using this
  /- Step 1: the binomial factor and the factor of the budget. -/
  have h3 : (A.sharpCut ω + 1) * (2 ^ A.orbitDim ω + 1) ^ A.orbitDim ω
      ≤ 2 ^ (d ^ 2 + 3 * d) := Atlas.Atlas.degBudget_succ_mul_le hD
  have h4 : 2 ^ (2 * 2 ^ A.orbitDim ω) ≤ 2 ^ (2 * 2 ^ d) :=
    Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hD))
  /- Step 2: the exponent is below the block size. -/
  have hexp := orbitExp_le_block h hb
  have hb2 : b ≤ 2 * (c + 1) * b := by nlinarith
  refine h1.trans (le_trans (Nat.mul_le_mul ((choose_mul_two_pow_le _ _).trans h4) h3) ?_)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by norm_num) (hexp.trans hb2)).trans hpad

/-- The records of the left half at the parent's direction are at most the charge. -/
@[blueprint "uni:gcap-left-le-charge"
  (statement := /-- For $k+1\le r$ and a tuple $\boldsymbol\lambda$ of $2^{k+1}$ indices of
    the sharp index set: $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\lambda),
    \boldsymbol\lambda_L)|\le S$, as $R_s(\boldsymbol\lambda_L)\le R_s(\boldsymbol\lambda)
    \le J_{k+1}$ (`readBudget\_left\_add\_right`, `dirOf\_spec`). -/)]
theorem card_left_le_liftCharge [Fintype E] {d' L : ℕ} (A : Atlas.Atlas G (d' + 1) L)
    (c r : ℕ) {k : ℕ} (hk : k + 1 ≤ r) (lam : Tuple A.Index (k + 1))
    (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) :
    (A.tupleRecords (dirOf A lam) (Tuple.left lam)).card ≤ A.liftCharge c r := by
  have hadd := readBudget_left_add_right A.readVec lam (dirOf A lam)
  have hJ := dirOf_spec A lam hlam
  have hle : readBudget A.readVec (Tuple.left lam) (dirOf A lam) ≤ A.goodBudget (k + 1) :=
    le_trans (le_trans (Nat.le_add_right _ _) (le_of_eq hadd.symm)) hJ
  exact card_tupleRecords_le_liftCharge A c r (Nat.le_succ k) hk _ _
    (fun p => hlam (Sum.inl p)) hle

/-- The records of the right half at the parent's direction are at most the charge. -/
@[blueprint "uni:gcap-right-le-charge"
  (statement := /-- As `uni:gcap-left-le-charge` for $\boldsymbol\lambda_R$. -/)]
theorem card_right_le_liftCharge [Fintype E] {d' L : ℕ} (A : Atlas.Atlas G (d' + 1) L)
    (c r : ℕ) {k : ℕ} (hk : k + 1 ≤ r) (lam : Tuple A.Index (k + 1))
    (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) :
    (A.tupleRecords (dirOf A lam) (Tuple.right lam)).card ≤ A.liftCharge c r := by
  have hadd := readBudget_left_add_right A.readVec lam (dirOf A lam)
  have hJ := dirOf_spec A lam hlam
  have hle : readBudget A.readVec (Tuple.right lam) (dirOf A lam) ≤ A.goodBudget (k + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) (le_of_eq hadd.symm)) hJ
  exact card_tupleRecords_le_liftCharge A c r (Nat.le_succ k) hk _ _
    (fun p => hlam (Sum.inr p)) hle

/-- The size of a tuple representation at its own direction is at most the charge. -/
@[blueprint "uni:gcap-root-size-le-charge"
  (statement := /-- For a network $N$, an atlas bounded with the constant $c$, blocks
    $\mathbf{Bs}$ with $|\mathbf{Bs}|\le r$ and a tuple $\boldsymbol\lambda$ of
    $2^{|\mathbf{Bs}|}$ indices of the sharp index set: the size of the tuple representation
    of $\boldsymbol\lambda$ in the direction $\mathrm{dirOf}(\boldsymbol\lambda)$ is at most
    $\mathrm{SB}(c,|\mathbf{Bs}|,J_{|\mathbf{Bs}|})\le S$ (`aux:tuple-size-le-bound`). -/)]
theorem size_tupleRep_dirOf_le_liftCharge [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]
    {d' L : ℕ} (N : Network U V E) (A : Atlas.Atlas N.toBigraph (d' + 1) L) {c : ℕ}
    (hA : A.Bounded c) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (r : ℕ) (Bs : List (Finset (E ⊕ E))) (hr : Bs.length ≤ r) (lam : Tuple A.Index Bs.length)
    (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) :
    (N.tupleRep A π (dirOf A lam) Bs lam).size ≤ A.liftCharge c r := by
  have hne : (A.globalIndex A.sharpCut).Nonempty := by
    have : Nonempty (Leaf Bs.length) := Fintype.card_pos_iff.1 (by rw [Leaf.card]; positivity)
    obtain ⟨p⟩ := this
    exact ⟨lam p, hlam p⟩
  exact (N.size_tupleRep_le_bound A hA π _ Bs lam hlam _ (dirOf_spec A lam hlam)).trans
    (tupleSizeBound_le_liftCharge A c r hr hne)

end Block

/-! ## The charge of the computed atlas -/

section Charge

variable {w c m P : ℕ}

/-- The parameters in the form `d' + 1` of the computed atlas are admissible. -/
@[blueprint "uni:gcap-net-admissible-pred-succ"
  (statement := /-- For $M\ge M_0$ the parameters $(M;\ell(M),(d(M)-1)+1,r(M))$ are
    admissible (as $d(M)\ge1$). -/)]
theorem netAdmissible_pred_succ {M : ℕ} (hM : netThreshold ≤ M) :
    NetAdmissible M (netEll M) (netDim M - 1 + 1) (netDepth M) := by
  have h := netAdmissible_of_threshold_le hM
  rwa [Nat.sub_add_cancel h.dim_pos]

/-- The charge of an atlas of any admissible dimension is below the pad. -/
@[blueprint "uni:gcap-charge-le-pad-adm"
  (statement := /-- `uni:gt-charge-le-pad` for an atlas of any dimension $d$ with
    $(M;\ell(M),d,r(M))$ admissible. -/)]
theorem liftCharge_le_of_threshold_adm (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    {U V E : Type*} [Fintype E] {G : Atlas.Bigraph U V E} {d : ℕ}
    (A : Atlas.Atlas G d (2 ^ netEll H.numLits))
    (hE : Fintype.card E = H.numLits) (hA : A.Bounded (4 * (w * 5)))
    (hadm : NetAdmissible H.numLits (netEll H.numLits) d (netDepth H.numLits)) :
    A.liftCharge (4 * (w * 5)) (netDepth H.numLits) ≤ P := by
  have hadm' : NetAdmissible (Fintype.card E) (netEll H.numLits) d (netDepth H.numLits) := by
    rw [hE]
    exact hadm
  have hS := A.liftCharge_pow_mul_le hA hadm' 1
  rw [hE, pow_one] at hS
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * ((2 * H.numLits + netDepth H.numLits - 1)
      / netDepth H.numLits)) := one_le_pow₀ (by norm_num)
  have hS' : ((A.liftCharge (4 * (w * 5)) (netDepth H.numLits) : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (((408 * 1 * (4 * (w * 5) + 1) : ℕ) : ℝ) * sparseExponent H.numLits) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h1).trans hS
  have hx : ((408 * 1 * (4 * (w * 5) + 1) : ℕ) : ℝ) * sparseExponent H.numLits
      ≤ ((2040 * w * (20 * w + 1) : ℕ) : ℝ) * sparseExponent m := by
    have hs := sparseExponent_numLits_le H hw ho
    have he := sparseExponent_nonneg H.numLits
    push_cast at hs ⊢
    calc 408 * (4 * ((w : ℝ) * 5) + 1) * sparseExponent H.numLits
        ≤ 408 * (4 * ((w : ℝ) * 5) + 1) * (5 * (w : ℝ) * sparseExponent m) := by
          gcongr
      _ = 2040 * (w : ℝ) * (20 * (w : ℝ) + 1) * sparseExponent m := by ring
  have h2 := rpow_mul_pow_le_of_threshold (k := 0) hx ((le_thrConst w).1.trans hc)
    (Nat.zero_le _) hP
  rw [pow_zero, mul_one] at h2
  exact_mod_cast hS'.trans h2

/-- **The charge of the computed atlas of the numbered network is below the pad.** -/
@[blueprint "uni:gcap-net-charge-le-pad"
  (statement := /-- \textbf{The charge of the computed atlas.} Let $H$ be a CNF on $m$
    variables of width at most $w$ with at most five occurrences per variable and $M\ge M_0$
    literal occurrences, $N$ its numbered network and $A$ the computed atlas of $N$. If
    $c\ge c_0(w)$ and $2^{c\,\mathrm{spe}(m)}(|H|+2)^c\le P$, then the charge $S$ of $A$ with
    the constant $4\cdot5w$ and $r(M)$ levels is at most $P$. -/)]
theorem netCharge_le_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) :
    (netAtlas (netFin H)).liftCharge (4 * (w * 5)) (netDepth H.numLits) ≤ P :=
  liftCharge_le_of_threshold_adm hc H hw ho hP (netAtlas (netFin H)) (Fintype.card_fin _)
    (netAtlas_bounded (netFin H) ((netFin_maxDegLE H _).2 (H.toNetwork_maxDegLE w 5 hw ho)))
    (netAdmissible_pred_succ hM)

end Charge

/-! ## The caps under the threshold -/

section Caps

variable {w c m P : ℕ}

/-- **Records of one orbit** (`hSo` of `L.term.genR_polyTime_block`). -/
@[blueprint "uni:gcap-orbit"
  (statement := /-- \textbf{The records of one orbit under the threshold.} Let $H$, $N$, $A$
    be as in `uni:gcap-net-charge-le-pad` ($M\ge M_0$, $c\ge c_0(w)$, the threshold). For every
    choice of directions $\mathit{dir}$ of the tuples of length $2^0$, every index $\lambda$
    of the sharp index set and every orbit $\omega$: the orbit has at most $P$ records of
    $\lambda$ in the direction $\mathit{dir}(\lambda)$. This is the hypothesis `hSo` of
    `uni:gterm-data-gen-r-poly-time-block` with $S:=P$. -/)]
theorem cap_orbit_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits)
    (dir : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut) 0 →
      Fin (netDim H.numLits - 1 + 1)) :
    ∀ (lam : ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut))
      (ω : (netAtlas (netFin H)).Orbit),
      (orbitRecs (ω.signature.dirIndex (dir (Tuple.single lam))) (lam.1 ω)).card ≤ P :=
  fun lam ω => card_orbitRecs_le_pad_of_block (c := 4 * (w * 5))
    (netAdmissible_pred_succ hM) (netBlock_spec H.numLits).1 (netAtlas (netFin H))
    (pad_block_of_threshold hc H hw ho hP) lam.1 lam.2 ω _

/-- **Records of a tuple at its own direction** (any length `k ≤ r`). -/
@[blueprint "uni:gcap-own"
  (statement := /-- \textbf{The records of a tuple at its own direction under the
    threshold.} With $H$, $N$, $A$ as in `uni:gcap-net-charge-le-pad`: for every $k\le r(M)$
    and every tuple $\boldsymbol\lambda$ of $2^k$ indices of the sharp index set,
    $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\lambda),\boldsymbol\lambda)|\le P$. -/)]
theorem cap_own_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) {k : ℕ} (hk : k ≤ netDepth H.numLits)
    (lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut) k) :
    ((netAtlas (netFin H)).tupleRecords (dirOf (netAtlas (netFin H)) fun p => (lam p).1)
      fun p => (lam p).1).card ≤ P :=
  (card_tupleRecords_le_liftCharge _ (4 * (w * 5)) _ le_rfl hk _ _ (fun p => (lam p).2)
    (dirOf_spec _ _ fun p => (lam p).2)).trans (netCharge_le_of_threshold hc H hw ho hP hM)

/-- **Records of the left half at the parent's direction.** -/
@[blueprint "uni:gcap-left"
  (statement := /-- \textbf{The left half at the parent's direction.} With $H$, $N$, $A$ as in
    `uni:gcap-net-charge-le-pad`: for $k+1\le r(M)$ and a tuple $\boldsymbol\lambda$ of
    $2^{k+1}$ indices of the sharp index set,
    $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\lambda),\boldsymbol\lambda_L)|\le P$ (as
    $R_s(\boldsymbol\lambda_L)\le R_s(\boldsymbol\lambda)\le J_{k+1}$). -/)]
theorem cap_left_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) {k : ℕ} (hk : k + 1 ≤ netDepth H.numLits)
    (lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut) (k + 1)) :
    ((netAtlas (netFin H)).tupleRecords (dirOf (netAtlas (netFin H)) fun p => (lam p).1)
      fun p => (Tuple.left lam p).1).card ≤ P :=
  (card_left_le_liftCharge (netAtlas (netFin H)) (4 * (w * 5)) _ hk (fun p => (lam p).1)
    fun p => (lam p).2).trans (netCharge_le_of_threshold hc H hw ho hP hM)

/-- **Records of the right half at the parent's direction.** -/
@[blueprint "uni:gcap-right"
  (statement := /-- \textbf{The right half at the parent's direction.} As
    `uni:gcap-left` for $\boldsymbol\lambda_R$. -/)]
theorem cap_right_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) {k : ℕ} (hk : k + 1 ≤ netDepth H.numLits)
    (lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut) (k + 1)) :
    ((netAtlas (netFin H)).tupleRecords (dirOf (netAtlas (netFin H)) fun p => (lam p).1)
      fun p => (Tuple.right lam p).1).card ≤ P :=
  (card_right_le_liftCharge (netAtlas (netFin H)) (4 * (w * 5)) _ hk (fun p => (lam p).1)
    fun p => (lam p).2).trans (netCharge_le_of_threshold hc H hw ho hP hM)

end Caps

/-! ## The caps in the literal form of their consumers -/

section Literal

variable {w c m P : ℕ}

/-- `hSt` of `L.term.genR_polyTime_block` with `dir := dirOf`, `S := P`. -/
@[blueprint "uni:gcap-term-tuple"
  (statement := /-- \textbf{The terminal tuples.}
    Under the hypotheses of `uni:gcap-own`: for
    every tuple $\boldsymbol\lambda$ of length $2^0$,
    $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\lambda),\boldsymbol\lambda)|\le P$: the
    hypothesis `hSt` of `uni:gterm-data-gen-r-poly-time-block` with $S:=P$. -/)]
theorem cap_term_tuple_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) :
    ∀ lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut)
      ([] : List (Finset (Fin H.numLits ⊕ Fin H.numLits))).length,
      ((netAtlas (netFin H)).tupleRecords (dirOf (netAtlas (netFin H)) fun p => (lam p).1)
        fun p => (lam p).1).card ≤ P :=
  fun lam => cap_own_of_threshold hc H hw ho hP hM (Nat.zero_le _) lam

/-- `hS` of `Certified.L.rootCert.gen_polyTime_of_block` with `dir := dirOf`, `Smax := P`. -/
@[blueprint "uni:gcap-root"
  (statement := /-- \textbf{The root.}
    Under the hypotheses of `uni:gcap-own` and for blocks
    $\mathbf{Bs}$ with $|\mathbf{Bs}|\le r(M)$: for every tuple $\boldsymbol\lambda$ of
    $2^{|\mathbf{Bs}|}$ indices of the sharp index set, the tuple representation in the
    direction $\mathrm{dirOf}(\boldsymbol\lambda)$ with the adapted permutations has size at
    most $P$: the hypothesis `hS` of `uni:groot-root-gen-poly-time-of-block` with
    $S_{\max}:=P$. -/)]
theorem cap_root_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) (Bs : List (Finset (Fin H.numLits ⊕ Fin H.numLits)))
    (hr : Bs.length ≤ netDepth H.numLits) :
    ∀ lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut)
      Bs.length,
      (Network.tupleRep (netFin H) (netAtlas (netFin H)) adaptedPerm
        (dirOf (netAtlas (netFin H)) fun p => (lam p).1) Bs fun p => (lam p).1).size ≤ P :=
  fun lam => (size_tupleRep_dirOf_le_liftCharge (netFin H) (netAtlas (netFin H))
    (netAtlas_bounded (netFin H) ((netFin_maxDegLE H _).2 (H.toNetwork_maxDegLE w 5 hw ho)))
    adaptedPerm _ Bs hr (fun p => (lam p).1) fun p => (lam p).2).trans
    (netCharge_le_of_threshold hc H hw ho hP hM)

/-- `hSc` of the lifting step: the pad of the first block of the level. -/
@[blueprint "uni:gcap-first-block"
  (statement := /-- \textbf{The first block.} Under the threshold with $c\ge c_0(w)$: for a
    set $S_1$ of endpoint bits with $|S_1|\le b(M)$ (a descent block, `uni:icnf-net-blk`),
    $2^{|S_1|}\le P$: the hypothesis `hSc` of `uni:ldata-parents-gen-poly-time-block`. -/)]
theorem cap_first_block_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (S₁ : Finset (Fin H.numLits ⊕ Fin H.numLits)) (hS : S₁.card ≤ netBlock H.numLits) :
    2 ^ S₁.card ≤ P :=
  (Nat.pow_le_pow_right (by norm_num) hS).trans (two_pow_block_le_of_threshold hc H hw ho hP)

/-- `hSP` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gcap-lift-parent"
  (statement := /-- \textbf{Lifting step: the parent at its own direction.}
    Under the hypotheses of `uni:gcap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSP` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=P$. -/)]
theorem cap_lift_parent_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) (S₁ : Finset (Fin H.numLits ⊕ Fin H.numLits))
    (Bs : List (Finset (Fin H.numLits ⊕ Fin H.numLits)))
    (hlen : Bs.length + 1 ≤ netDepth H.numLits) :
    ∀ lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut)
      (S₁ :: Bs).length,
      ((netAtlas (netFin H)).tupleRecords (dirOf (netAtlas (netFin H)) fun p => (lam p).1)
        fun p => (lam p).1).card ≤ P :=
  fun lam => cap_own_of_threshold hc H hw ho hP hM hlen lam

/-- `hSL` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gcap-lift-left"
  (statement := /-- \textbf{Lifting step: the left half at the parent's direction.}
    Under the hypotheses of `uni:gcap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSL` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=P$. -/)]
theorem cap_lift_left_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) (S₁ : Finset (Fin H.numLits ⊕ Fin H.numLits))
    (Bs : List (Finset (Fin H.numLits ⊕ Fin H.numLits)))
    (hlen : Bs.length + 1 ≤ netDepth H.numLits) :
    ∀ lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut)
      (S₁ :: Bs).length,
      ((netAtlas (netFin H)).tupleRecords (dirOf (netAtlas (netFin H)) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ P :=
  fun lam => cap_left_of_threshold hc H hw ho hP hM hlen lam

/-- `hSR` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gcap-lift-right"
  (statement := /-- \textbf{Lifting step: the right half at the parent's direction.}
    Under the hypotheses of `uni:gcap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSR` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=P$. -/)]
theorem cap_lift_right_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) (S₁ : Finset (Fin H.numLits ⊕ Fin H.numLits))
    (Bs : List (Finset (Fin H.numLits ⊕ Fin H.numLits)))
    (hlen : Bs.length + 1 ≤ netDepth H.numLits) :
    ∀ lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut)
      (S₁ :: Bs).length,
      ((netAtlas (netFin H)).tupleRecords (dirOf (netAtlas (netFin H)) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ P :=
  fun lam => cap_right_of_threshold hc H hw ho hP hM hlen lam

/-- `hSL'` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gcap-lift-left-own"
  (statement := /-- \textbf{Lifting step: the left half at its own direction.}
    Under the hypotheses of `uni:gcap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSL'` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=P$. -/)]
theorem cap_lift_left_own_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) (S₁ : Finset (Fin H.numLits ⊕ Fin H.numLits))
    (Bs : List (Finset (Fin H.numLits ⊕ Fin H.numLits)))
    (hlen : Bs.length + 1 ≤ netDepth H.numLits) :
    ∀ lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut)
      (S₁ :: Bs).length,
      ((netAtlas (netFin H)).tupleRecords
        (dirOf (netAtlas (netFin H)) fun p => (Tuple.left lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ P :=
  fun lam => cap_own_of_threshold hc H hw ho hP hM (Nat.le_of_succ_le hlen) (Tuple.left lam)

/-- `hSR'` of `LiftU.P.parents.gen_polyTime_block` / `LiftU.P.lift.gen_polyTime_block`. -/
@[blueprint "uni:gcap-lift-right-own"
  (statement := /-- \textbf{Lifting step: the right half at its own direction.}
    Under the hypotheses of `uni:gcap-own`
    and for a level $S_1::\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: the hypothesis
    `hSR'` of `uni:ldata-parents-gen-poly-time-block` with $S_c:=P$. -/)]
theorem cap_lift_right_own_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) (S₁ : Finset (Fin H.numLits ⊕ Fin H.numLits))
    (Bs : List (Finset (Fin H.numLits ⊕ Fin H.numLits)))
    (hlen : Bs.length + 1 ≤ netDepth H.numLits) :
    ∀ lam : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut)
      (S₁ :: Bs).length,
      ((netAtlas (netFin H)).tupleRecords
        (dirOf (netAtlas (netFin H)) fun p => (Tuple.right lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ P :=
  fun lam => cap_own_of_threshold hc H hw ho hP hM (Nat.le_of_succ_le hlen) (Tuple.right lam)

/-- `hcapC` of `LiftU.P.lift.gen_polyTime_block`: every child at its own direction. -/
@[blueprint "uni:gcap-lift-child"
  (statement := /-- \textbf{Lifting step: the children.} Under the hypotheses of
    `uni:gcap-own` and for blocks $\mathbf{Bs}$ with $|\mathbf{Bs}|+1\le r(M)$: for every
    tuple $\boldsymbol\mu$ of $2^{|\mathbf{Bs}|}$ indices of the sharp index set,
    $|\mathrm{Rec}(\mathrm{dirOf}(\boldsymbol\mu),\boldsymbol\mu)|\le P$: the hypothesis
    `hcapC` of `uni:ldata-lift-gen-poly-time-block` with $S_c:=P$. -/)]
theorem cap_lift_child_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : netThreshold ≤ H.numLits) (Bs : List (Finset (Fin H.numLits ⊕ Fin H.numLits)))
    (hlen : Bs.length + 1 ≤ netDepth H.numLits) :
    ∀ mu : Tuple ↥((netAtlas (netFin H)).globalIndex (netAtlas (netFin H)).sharpCut)
      Bs.length,
      ((netAtlas (netFin H)).tupleRecords (dirOf (netAtlas (netFin H)) fun p => (mu p).1)
        fun p => (mu p).1).card ≤ P :=
  fun mu => cap_own_of_threshold hc H hw ho hP hM (Nat.le_of_succ_le hlen) mu

end Literal

end Threshold

end Uniform

end TC0SubExp
