import TC0SubExp.Certified.Main
import TC0SubExp.Main.TransferBounds
import TC0SubExp.Main.CopyReduction
import TC0SubExp.Uniform.Cert.ViewNet2
import TC0SubExp.Uniform.Pilot.CopyUniform

/-!
# The threshold arithmetic of the gate (stage P2, part GT)

The generator of the bounded-occurrence case (`BOGenSpec`, `Uniform/Reduce/Spec.lean`) receives
a pad `P` with `2 ^ (c · spe(m)) (|H| + 2) ^ c ≤ P`, where `spe(m) = m / log₂ log₂ (m + 4)` is the
library's `sparseExponent`. The pipeline caps several exponential quantities by the pad; this
file proves that each of them is at most `P` as soon as `c ≥ thrConst w` (`w` the width bound),
in the form in which its consumer takes it.

Setting: `H : CNF m` of width at most `w` with at most five occurrences per variable. Its
incidence network has `M = |H|_lits` wires (`CNF.card_occ`) and degree at most `Δ = w · 5`
(`CNF.toNetwork_maxDegLE`); the computed atlas is bounded with `4 Δ` (`atlasOfEnum_bounded`).

* `sparseExponent_numLits_le`: `spe(M) ≤ 5 w · spe(m)`.
* `netBlock_le_sparseExponent`: `b = netBlock M ≤ 102 spe(M)` for **every** `M`.
* `pad_block_of_threshold`: `2 ^ (2 (4Δ + 1) b) ≤ P` (consumer: `pad_terminal_of_block`,
  `pad_records_of_block`, `pad_tuple_of_block`); `two_pow_block_le_of_threshold`: `2 ^ b ≤ P`.
* `two_pow_atlas_le_of_threshold`: `2 ^ (ℓ d) ≤ P` (consumer: `atlasQL_padQ`).
* `two_pow_clause_le_of_threshold`, `two_pow_occCount_le_of_threshold`: the hypotheses `hNC`,
  `hNV` of `L.cnfOfNetwork.gen_polyTime` with `N := P`.
* `liftCharge_le_of_threshold`: the charge `S` of the square lifting is at most `P` (large
  networks); `card_records_le_liftCharge`, `card_tupleRecords_le_liftCharge`,
  `card_tuples_le_liftCharge`: the numbers of records (in a direction whose read budget is at
  most the good budget, e.g. `dirOf`) and of tuples are at most `S`.
* `ttCost_le_of_threshold`: the cost `2 ^ (2M) (|P| + 4)` of the truth-table certificate of a
  small network (`M < netThreshold`) is at most `P`.
* `cost_le_of_threshold`: `2 s ≤ P` for the cost bound `s` of `cnf_cert`.
-/

namespace TC0SubExp

namespace Uniform

namespace Threshold

open Kernel Lift

/-! ## The constant and the absorption lemma -/

/-- The constant of the threshold for the width bound `w`. -/
@[blueprint "uni:gt-thr-const"
  (statement := /-- The constant of the pad threshold for CNFs of width at most $w$:
    $c_0(w):=2040\,w\,(20w+1)+5w+6$. -/)]
def thrConst (w : ℕ) : ℕ := 2040 * w * (20 * w + 1) + 5 * w + 6

@[blueprint "uni:gt-thr-const-ge"
  (statement := /-- $2040\,w\,(20w+1)\le c_0(w)$ and $5w+6\le c_0(w)$. -/)]
theorem le_thrConst (w : ℕ) :
    2040 * w * (20 * w + 1) ≤ thrConst w ∧ 5 * w + 6 ≤ thrConst w := by
  unfold thrConst
  refine ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), ?_⟩
  rw [add_assoc]
  exact Nat.le_add_left _ _

/-- The threshold absorbs every smaller exponential and polynomial factor. -/
@[blueprint "uni:gt-absorb"
  (statement := /-- If $2^{c\,\mathrm{spe}(m)}(L+2)^c\le P$, $x\le a\,\mathrm{spe}(m)$, $a\le c$
    and $k\le c$, then $2^x(L+2)^k\le P$. -/)]
theorem rpow_mul_pow_le_of_threshold {c a k m L P : ℕ} {x : ℝ}
    (hx : x ≤ (a : ℝ) * sparseExponent m) (ha : a ≤ c) (hk : k ≤ c)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((L : ℝ) + 2) ^ c ≤ (P : ℝ)) :
    (2 : ℝ) ^ x * ((L : ℝ) + 2) ^ k ≤ (P : ℝ) := by
  have he := sparseExponent_nonneg m
  have h1 : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (hx.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) he
  have h2 : ((L : ℝ) + 2) ^ k ≤ ((L : ℝ) + 2) ^ c :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]) hk
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hP

/-- The natural-number form of the absorption lemma. -/
@[blueprint "uni:gt-absorb-nat"
  (statement := /-- If $2^{c\,\mathrm{spe}(m)}(L+2)^c\le P$, $q\le2^n(L+2)^k$ in natural
    numbers, $n\le a\,\mathrm{spe}(m)$, $a\le c$ and $k\le c$, then $q\le P$. -/)]
theorem le_of_threshold {c a k m L P n q : ℕ} (hq : q ≤ 2 ^ n * (L + 2) ^ k)
    (hn : (n : ℝ) ≤ (a : ℝ) * sparseExponent m) (ha : a ≤ c) (hk : k ≤ c)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((L : ℝ) + 2) ^ c ≤ (P : ℝ)) : q ≤ P := by
  have h := rpow_mul_pow_le_of_threshold hn ha hk hP
  rw [Real.rpow_natCast] at h
  have hq' : (q : ℝ) ≤ (2 : ℝ) ^ n * ((L : ℝ) + 2) ^ k := by exact_mod_cast hq
  exact_mod_cast hq'.trans h

/-! ## The exponent of the network against the exponent of the CNF -/

/-- `spe(M) ≤ 5 w spe(m)` for the number `M` of literal occurrences. -/
@[blueprint "uni:gt-spe-numlits"
  (statement := /-- For a CNF on $m$ variables of width at most $w$ with at most five
    occurrences per variable and $M$ literal occurrences:
    $\mathrm{spe}(M)\le5w\,\mathrm{spe}(m)$. -/)]
theorem sparseExponent_numLits_le {m w : ℕ} (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5) : sparseExponent H.numLits ≤ ((5 * w : ℕ) : ℝ) * sparseExponent m := by
  refine sparseExponent_le_mul ?_
  have h := H.numLits_le_mul w 5 hw ho
  calc H.numLits ≤ w * (5 * m) := h
    _ = 5 * w * m := by ring

/-- The size of the descent blocks is at most `2 M`. -/
@[blueprint "uni:gt-net-block-le-two-mul"
  (statement := /-- For every $M$: $b(M)=\lceil2M/r(M)\rceil\le2M$ (as $r(M)\ge1$). -/)]
theorem netBlock_le_two_mul (M : ℕ) : netBlock M ≤ 2 * M := by
  have h1 := (netBlock_spec M).2
  have hr := netDepth_pos M
  by_contra hc
  have h2 : netDepth M * (2 * M + 1) ≤ netDepth M * netBlock M :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 * M + netDepth M ≤ netDepth M * (2 * M + 1) := by nlinarith
  omega

/-- The size of the descent blocks is at most `102 spe(M)` for every `M`. -/
@[blueprint "uni:gt-net-block-le"
  (statement := /-- For every $M$: $b(M)=\lceil2M/r(M)\rceil\le102\,\mathrm{spe}(M)$. For
    $M\ge M_0$ from $rb\le3M$ and $M/r\le34\,\mathrm{spe}(M)$ (the bound inside the proof of
    \texttt{thm:network}); for $M<M_0$ from $b\le2M$ and $M\le15\,\mathrm{spe}(M)$. -/)]
theorem netBlock_le_sparseExponent (M : ℕ) :
    (netBlock M : ℝ) ≤ 102 * sparseExponent M := by
  have he := sparseExponent_nonneg M
  by_cases hM : netThreshold ≤ M
  · /- Step 1 (large `M`): `r b ≤ 3 M` and `M / r ≤ 34 spe(M)`. -/
    have hadm := netAdmissible_of_threshold_le hM
    have h1 : ((netDepth M * netBlock M : ℕ) : ℝ) ≤ ((3 * M : ℕ) : ℝ) := by
      exact_mod_cast netDepth_mul_netBlock_le hM
    have hr : (0 : ℝ) < (netDepth M : ℝ) := by exact_mod_cast netDepth_pos M
    have h2 := hadm.div_depth_le
    have h3 : (netBlock M : ℝ) ≤ 3 * ((M : ℝ) / (netDepth M : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hr]
      push_cast at h1
      linarith
    linarith
  · /- Step 2 (small `M`): `b ≤ 2 M ≤ 30 spe(M)`. -/
    have hb := netBlock_le_two_mul M
    have hs := natCast_le_sparseExponent_of_lt_threshold (not_le.1 hM)
    have hb' : (netBlock M : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hb
    linarith

/-! ## The pads of the network -/

section Pads

variable {w c m P : ℕ}

/-- The pad of the descent blocks: `(2 ^ b) ^ (2 (4 Δ + 1)) ≤ P`. -/
@[blueprint "uni:gt-pad-block"
  (statement := /-- \textbf{The pad of the blocks.} Let $H$ be a CNF on $m$ variables of width
    at most $w$ with at most five occurrences per variable, $M$ its number of literal
    occurrences, $\Delta=5w$ the degree bound of its network and $b=b(M)$. If
    $c\ge c_0(w)$ and $2^{c\,\mathrm{spe}(m)}(|H|+2)^c\le P$, then
    $2^{2(4\Delta+1)b}\le P$: the hypothesis of `uni:ct-pad-terminal-of-block`,
    `uni:ct2-pad-records-of-block` and `uni:ct2-pad-tuple-of-block` for the atlas constant
    $4\Delta$. (Exponent $2(20w+1)\cdot102\cdot5w\,\mathrm{spe}(m)$.) -/)]
theorem pad_block_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ)) :
    2 ^ (2 * (4 * (w * 5) + 1) * netBlock H.numLits) ≤ P := by
  refine le_of_threshold (a := 1020 * w * (20 * w + 1)) (k := 0)
    (n := 2 * (4 * (w * 5) + 1) * netBlock H.numLits) (by simp) ?_
    (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
      ((le_thrConst w).1.trans hc)) (Nat.zero_le _) hP
  have hb := netBlock_le_sparseExponent H.numLits
  have hs := sparseExponent_numLits_le H hw ho
  have he := sparseExponent_nonneg H.numLits
  push_cast at hs ⊢
  calc (2 * (4 * ((w : ℝ) * 5) + 1) * (netBlock H.numLits : ℝ))
      ≤ 2 * (4 * ((w : ℝ) * 5) + 1) * (102 * sparseExponent H.numLits) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 2 * (4 * ((w : ℝ) * 5) + 1) * (102 * (5 * (w : ℝ) * sparseExponent m)) := by
        gcongr
    _ = 1020 * (w : ℝ) * (20 * (w : ℝ) + 1) * sparseExponent m := by ring

/-- The pad of one descent block: `2 ^ b ≤ P`. -/
@[blueprint "uni:gt-pad-one-block"
  (statement := /-- Under the hypotheses of `uni:gt-pad-block`: $2^b\le P$ (the tables of the
    determinants and the unary bound $2^{|B|}$ of a descent block $B$, $|B|\le b$). -/)]
theorem two_pow_block_le_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ)) :
    2 ^ netBlock H.numLits ≤ P :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by positivity)))
    (pad_block_of_threshold hc H hw ho hP)

/-- `2 ^ (ℓ d) ≤ M + 1` for the parameters of the paper. -/
@[blueprint "uni:gt-two-pow-ell-dim"
  (statement := /-- For every $M$: $2^{\ell(M)d(M)}\le M+1$ (because
    $3\ell d\le\lfloor\log_2M\rfloor$). -/)]
theorem two_pow_ell_mul_dim_le (M : ℕ) : 2 ^ (netEll M * netDim M) ≤ M + 1 := by
  have h1 : 3 * netEll M * netDim M ≤ Nat.log 2 M := Nat.mul_div_le _ _
  have h2 : netEll M * netDim M ≤ Nat.log 2 M := by nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.log_zero_right, nonpos_iff_eq_zero] at h2
    simp [h2]
  · exact (Nat.pow_le_pow_right (by norm_num) h2).trans
      ((Nat.pow_log_le_self 2 hM.ne').trans (Nat.le_succ M))

/-- The pad of the atlas: `2 ^ (ℓ d) ≤ P`. -/
@[blueprint "uni:gt-pad-atlas"
  (statement := /-- Under the threshold with $c\ge c_0(w)$: $2^{\ell(M)d(M)}\le P$, the
    hypothesis of `atlasQL\_padQ` (since $2^{\ell d}\le M+1\le|H|+2$). -/)]
theorem two_pow_atlas_le_of_threshold (hc : thrConst w ≤ c) (H : CNF m)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ)) :
    2 ^ (netEll H.numLits * netDim H.numLits) ≤ P := by
  refine le_of_threshold (a := 0) (n := 0) (k := 1) ?_ (by simp) (Nat.zero_le _)
    (le_trans (by omega) ((le_thrConst w).2.trans hc)) hP
  have h1 := two_pow_ell_mul_dim_le H.numLits
  have h2 : H.numLits ≤ H.encLength := by
    unfold CNF.encLength
    omega
  simp only [pow_zero, pow_one, one_mul]
  omega

/-- The pad of the clause tables: `2 ^ |C| ≤ P`. -/
@[blueprint "uni:gt-pad-clause"
  (statement := /-- Under the threshold with $c\ge c_0(w)$: $2^{|C|}\le P$ for every clause
    $C$ of the erasure of $H$ (hypothesis `hNC` of the certificate of the CNF step). -/)]
theorem two_pow_clause_le_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ)) :
    ∀ C ∈ H.erase, 2 ^ C.length ≤ P := by
  intro C hC
  obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
  have hl : C'.length ≤ w := (CNF.width_le_iff H w).1 hw C' hC'
  refine le_of_threshold (a := 0) (n := 0) (k := w) ?_ (by simp) (Nat.zero_le _)
    (le_trans (by omega) ((le_thrConst w).2.trans hc)) hP
  rw [List.length_map, pow_zero, one_mul]
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hl)

/-- The number of occurrences of a variable in the erasure is at most `5 w`. -/
@[blueprint "uni:gt-occ-count-le"
  (statement := /-- For a CNF of width at most $w$ with at most five occurrences per
    variable, every variable $i<m$ has at most $5w$ literal occurrences in the erasure (the
    degree of the variable vertex of the network). -/)]
theorem occCount_erase_le (H : CNF m) (hw : H.width ≤ w) (ho : H.maxOcc ≤ 5) (i : ℕ)
    (hi : i < m) : CertFO.occCount H.erase i ≤ w * 5 := by
  classical
  let j : Fin m := ⟨i, hi⟩
  have h1 := CertFO.length_occsOf H (R := H.erase) rfl j
  rw [CertFO.occsOf, Certified.length_filter_enum] at h1
  have h2 : H.toNetwork.toBigraph.degU j
      = (Finset.univ.filter fun e : H.Occ => (H.occLit e).1 = j).card := rfl
  have h3 := H.degU_toNetwork_le w hw j
  have h4 : H.occ j ≤ 5 := (CNF.maxOcc_le_iff H 5).1 ho j
  have h5 : CertFO.occCount H.erase i = H.toNetwork.toBigraph.degU j := by
    rw [h2, ← h1]
  rw [h5]
  exact h3.trans (Nat.mul_le_mul_left _ h4)

/-- The pad of the variable tables: `2 ^ occ(i) ≤ P`. -/
@[blueprint "uni:gt-pad-occ"
  (statement := /-- Under the threshold with $c\ge c_0(w)$: $2^{\mathrm{occ}(i)}\le P$ for
    every variable $i<m$, $\mathrm{occ}(i)\le5w$ the number of literal occurrences of $i$
    (hypothesis `hNV` of the certificate of the CNF step). -/)]
theorem two_pow_occCount_le_of_threshold (hc : thrConst w ≤ c) (H : CNF m)
    (hw : H.width ≤ w) (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ)) :
    ∀ i < m, 2 ^ CertFO.occCount H.erase i ≤ P := by
  intro i hi
  have hl := occCount_erase_le H hw ho i hi
  refine le_of_threshold (a := 0) (n := 0) (k := w * 5) ?_ (by simp) (Nat.zero_le _)
    (le_trans (by omega) ((le_thrConst w).2.trans hc)) hP
  rw [pow_zero, one_mul]
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hl)

end Pads

/-! ## The charge, the records and the tuples -/

section Charge

variable {U V E : Type*} {G : Atlas.Bigraph U V E} {d L : ℕ} [Fintype E]

/-- The first two factors of the size bound are at most the size bound. -/
@[blueprint "uni:gt-terms-le-size-bound"
  (statement := /-- $2^{T\#\mathrm{orb}(d^2+3d)}\sum_{j\le J}\binom{TN}j2^j\le
    \mathrm{SB}(c,k,J)$ for $T=2^k$ (the other two factors of $\mathrm{SB}$ are at least
    $1$). -/)]
theorem terms_le_tupleSizeBound (A : Atlas.Atlas G d L) (c k J : ℕ) :
    2 ^ (2 ^ k * A.numOrbits * (d ^ 2 + 3 * d))
        * (∑ j ∈ Finset.range (J + 1), (2 ^ k * A.numCells).choose j * 2 ^ j)
      ≤ A.tupleSizeBound c k J := by
  unfold Atlas.Atlas.tupleSizeBound
  exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))

/-- The size bound is monotone in the depth. -/
@[blueprint "uni:gt-size-bound-mono"
  (statement := /-- $\mathrm{SB}(c,k,J)\le\mathrm{SB}(c,k',J)$ for $k\le k'$. -/)]
theorem tupleSizeBound_mono_depth_le (A : Atlas.Atlas G d L) (c J : ℕ) {k k' : ℕ}
    (h : k ≤ k') : A.tupleSizeBound c k J ≤ A.tupleSizeBound c k' J := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (A.tupleSizeBound_mono_depth c n J)

/-- One term of the charge: the tuples of a level, times the size bound of the level. -/
@[blueprint "uni:gt-term-le-charge"
  (statement := /-- For $k\le r$: $|\Lambda|^{2^k}\cdot\mathrm{SB}(c,k,J_k)\le S$, the
    charge of the square lifting (the term of level $r-k$). -/)]
theorem tuples_mul_sizeBound_le_liftCharge (A : Atlas.Atlas G d L) (c r : ℕ) {k : ℕ}
    (hk : k ≤ r) :
    (A.globalIndex A.sharpCut).card ^ 2 ^ k * A.tupleSizeBound c k (A.goodBudget k)
      ≤ A.liftCharge c r := by
  unfold Atlas.Atlas.liftCharge
  have hmem : r - k ∈ Finset.range (r + 1) := Finset.mem_range.2 (by omega)
  have h := Finset.single_le_sum
    (f := fun i => (A.globalIndex A.sharpCut).card ^ 2 ^ (r - i)
      * (3 * A.tupleSizeBound c (r - i) (A.goodBudget (r - i))))
    (fun _ _ => Nat.zero_le _) hmem
  have hrk : r - (r - k) = k := by omega
  simp only [hrk] at h
  refine le_trans ?_ h
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by norm_num))

/-- The size bound of a level is at most the charge when the index set is not empty. -/
@[blueprint "uni:gt-size-bound-le-charge"
  (statement := /-- If $\Lambda\neq\emptyset$ and $k\le r$: $\mathrm{SB}(c,k,J_k)\le S$. -/)]
theorem tupleSizeBound_le_liftCharge (A : Atlas.Atlas G d L) (c r : ℕ) {k : ℕ} (hk : k ≤ r)
    (hne : (A.globalIndex A.sharpCut).Nonempty) :
    A.tupleSizeBound c k (A.goodBudget k) ≤ A.liftCharge c r := by
  have h := tuples_mul_sizeBound_le_liftCharge A c r hk
  have h1 : 1 ≤ (A.globalIndex A.sharpCut).card ^ 2 ^ k :=
    Nat.one_le_pow _ _ (Finset.card_pos.2 hne)
  exact (Nat.le_mul_of_pos_left _ h1).trans h

/-- The number of tuples of a level is at most the charge. -/
@[blueprint "uni:gt-card-tuples-le-charge"
  (statement := /-- For $k\le r$: the number $|\Lambda|^{2^k}$ of the tuples of length
    $2^k$ of indices of the sharp index set is at most the charge $S$. -/)]
theorem card_tuples_le_liftCharge (A : Atlas.Atlas G d L) (c r : ℕ) {k : ℕ} (hk : k ≤ r) :
    Fintype.card (Tuple (A.globalIndex A.sharpCut) k) ≤ A.liftCharge c r := by
  rw [Tuple.card, Fintype.card_coe]
  have h := tuples_mul_sizeBound_le_liftCharge A c r hk
  have h1 : 1 ≤ A.tupleSizeBound c k (A.goodBudget k) := by
    refine le_trans ?_ (terms_le_tupleSizeBound A c k _)
    refine Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) ?_)
    refine Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (by simp) (Finset.single_le_sum
      (f := fun j => (2 ^ k * A.numCells).choose j * 2 ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.succ_pos _))))
  exact (Nat.le_mul_of_pos_right _ h1).trans h

/-- **The records of a tuple** in a direction of read budget at most `J_{k'}`. -/
@[blueprint "uni:gt-card-tuple-records-le-charge"
  (statement := /-- \textbf{The number of records of a tuple is at most the charge.} For
    $k\le k'\le r$, a tuple $\boldsymbol\lambda$ of $2^k$ indices of the sharp index set and a
    direction $s$ with $R_s(\boldsymbol\lambda)\le J_{k'}$ (the good direction of the tuple,
    $k'=k$, or of its parent, $k'=k+1$): $|\mathrm{Rec}(s,\boldsymbol\lambda)|\le S$. (Only
    for such directions: in an arbitrary direction the number of records can be of the order
    of $3^N$.) -/)]
theorem card_tupleRecords_le_liftCharge (A : Atlas.Atlas G d L) (c r : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (hk' : k' ≤ r) (s : Fin d) (lam : Tuple A.Index k)
    (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut)
    (hJ : readBudget A.readVec lam s ≤ A.goodBudget k') :
    (A.tupleRecords s lam).card ≤ A.liftCharge c r := by
  have h1 := A.card_tupleRecords_sharp_le s lam hlam _ hJ
  rw [Leaf.card] at h1
  have h2 := terms_le_tupleSizeBound A c k (A.goodBudget k')
  have h3 := tupleSizeBound_mono_depth_le A c (A.goodBudget k') hk
  have hne : (A.globalIndex A.sharpCut).Nonempty := by
    have : Nonempty (Leaf k) := Fintype.card_pos_iff.1 (by rw [Leaf.card]; positivity)
    obtain ⟨p⟩ := this
    exact ⟨lam p, hlam p⟩
  exact h1.trans (h2.trans (h3.trans (tupleSizeBound_le_liftCharge A c r hk' hne)))

/-- **The records of one index** in a direction of read at most `J_{k'}`. -/
@[blueprint "uni:gt-card-records-le-charge"
  (statement := /-- For $k'\le r$, an index $\lambda$ of the sharp index set and a direction
    $s$ with $r_s(\lambda)\le J_{k'}$: $|\mathrm{Rec}(s,\lambda)|\le S$. -/)]
theorem card_records_le_liftCharge (A : Atlas.Atlas G d L) (c r : ℕ) {k' : ℕ} (hk' : k' ≤ r)
    (s : Fin d) (lam : A.Index) (hlam : lam ∈ A.globalIndex A.sharpCut)
    (hJ : A.readVec lam s ≤ A.goodBudget k') :
    (A.records s lam).card ≤ A.liftCharge c r := by
  have h1 := A.card_records_le A.sharpCut s lam hlam _ hJ
  have h2 := Nat.mul_le_mul_left
    (∑ j ∈ Finset.range (A.goodBudget k' + 1), A.numCells.choose j * 2 ^ j)
    A.prod_alloc_sharp_le
  have h3 := terms_le_tupleSizeBound A c 0 (A.goodBudget k')
  simp only [pow_zero, one_mul] at h3
  have h4 := tupleSizeBound_mono_depth_le A c (A.goodBudget k') (Nat.zero_le k')
  have h5 := tupleSizeBound_le_liftCharge A c r hk' ⟨lam, hlam⟩
  rw [mul_comm] at h3
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

end Charge

section ChargePad

variable {w c m P : ℕ}

/-- **The charge is below the pad** (large networks). -/
@[blueprint "uni:gt-charge-le-pad"
  (statement := /-- \textbf{The charge under the threshold.} Let $H$ be as in
    `uni:gt-pad-block` with $M\ge M_0$ literal occurrences, and $A$ any atlas with words in
    $[2^{\ell(M)}]^{d(M)}$ of a bipartite graph with $M$ wires, bounded with the constant
    $4\Delta=20w$. If $c\ge c_0(w)$ and $2^{c\,\mathrm{spe}(m)}(|H|+2)^c\le P$, then the charge
    $S$ of the square lifting with $r(M)$ levels is at most $P$. (From
    `aux:netparams-charge-pow`: $S\le2^{408(20w+1)\mathrm{spe}(M)}$.) -/)]
theorem liftCharge_le_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    {U V E : Type*} [Fintype E] {G : Atlas.Bigraph U V E}
    (A : Atlas.Atlas G (netDim H.numLits) (2 ^ netEll H.numLits))
    (hE : Fintype.card E = H.numLits) (hA : A.Bounded (4 * (w * 5)))
    (hM : netThreshold ≤ H.numLits) :
    A.liftCharge (4 * (w * 5)) (netDepth H.numLits) ≤ P := by
  have hadm : NetAdmissible (Fintype.card E) (netEll H.numLits) (netDim H.numLits)
      (netDepth H.numLits) := by
    rw [hE]
    exact netAdmissible_of_threshold_le hM
  have hS := A.liftCharge_pow_mul_le hA hadm 1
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

end ChargePad

/-! ## The small networks: the truth-table certificate -/

section Small

variable {w c m P : ℕ}

/-- **The cost of the truth table** of a small network is below the pad. -/
@[blueprint "uni:gt-tt-cost-le-pad"
  (statement := /-- \textbf{The truth-table certificate of a small network.} Let $H$ be as in
    `uni:gt-pad-block` with $M<M_0$ literal occurrences, and $N$ a network of maximum degree at
    most $5w$ with $M$ wires and $|U|+|V|+|E|\le|H|$ (the incidence network of $H$, or its
    copy over $\mathrm{Fin}$ types). If $c\ge c_0(w)$ and
    $2^{c\,\mathrm{spe}(m)}(|H|+2)^c\le P$, then the cost
    $2^{2M}(|[\![P]\!]|+|0|+2)=2^{2M}(|[\![P]\!]|+4)$ of the truth-table certificate of
    $[\![P]\!]=0$ on the $2M$ endpoint bits is at most $P$. (From $2M\le30\,\mathrm{spe}(M)$ and
    $|[\![P]\!]|+2\le12\cdot2^{5w}(|H|+2)$.) -/)]
theorem ttCost_le_of_threshold (hc : thrConst w ≤ c) (H : CNF m) (hw : H.width ≤ w)
    (ho : H.maxOcc ≤ 5)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ))
    (hM : H.numLits < netThreshold)
    {U V E : Type*} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] (N : Network U V E)
    (hΔ : N.MaxDegLE (w * 5)) (hE : Fintype.card E = H.numLits)
    (hcard : Fintype.card U + Fintype.card V + Fintype.card E ≤ H.encLength) :
    2 ^ (2 * Fintype.card E) * (N.targetExpr.size + 2 + 2) ≤ P := by
  rw [hE]
  /- Step 1: the size of the target expression, in natural numbers. -/
  have hsz := Certified.size_targetExpr_le N hΔ
  have hL2 : 2 ≤ H.encLength + 2 := by omega
  have h24 : 24 * 2 ^ (w * 5) ≤ (H.encLength + 2) ^ (w * 5 + 5) := by
    calc 24 * 2 ^ (w * 5) ≤ 2 ^ 5 * 2 ^ (w * 5) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (w * 5 + 5) := by rw [← pow_add, add_comm]
      _ ≤ (H.encLength + 2) ^ (w * 5 + 5) := Nat.pow_le_pow_left hL2 _
  have hq : N.targetExpr.size + 2 + 2 ≤ (H.encLength + 2) ^ (w * 5 + 6) := by
    have h1 : N.targetExpr.size + 2 + 2 ≤ 2 * (12 * 2 ^ (w * 5) * (H.encLength + 2)) := by
      have : 12 * 2 ^ (w * 5) * (Fintype.card U + Fintype.card V + Fintype.card E + 2)
          ≤ 12 * 2 ^ (w * 5) * (H.encLength + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc N.targetExpr.size + 2 + 2 ≤ 2 * (12 * 2 ^ (w * 5) * (H.encLength + 2)) := h1
      _ = 24 * 2 ^ (w * 5) * (H.encLength + 2) := by ring
      _ ≤ (H.encLength + 2) ^ (w * 5 + 5) * (H.encLength + 2) :=
          Nat.mul_le_mul_right _ h24
      _ = (H.encLength + 2) ^ (w * 5 + 6) := by rw [← pow_succ]
  /- Step 2: `2 M ≤ 30 spe(M) ≤ 150 w spe(m)`. -/
  have h30 := natCast_le_sparseExponent_of_lt_threshold hM
  clear hM
  have h150 : 150 * w ≤ 2040 * w * (20 * w + 1) :=
    calc 150 * w ≤ 2040 * w := by omega
      _ ≤ 2040 * w * (20 * w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine le_of_threshold (a := 150 * w) (k := w * 5 + 6) (Nat.mul_le_mul_left _ hq) ?_
    (le_trans h150 ((le_thrConst w).1.trans hc)) (le_trans (by omega) ((le_thrConst w).2.trans hc))
    hP
  have hs := sparseExponent_numLits_le H hw ho
  push_cast at hs ⊢
  nlinarith [sparseExponent_nonneg H.numLits]

end Small

/-! ## The cost of the certificate -/

/-- **The cost of the certificate is below the pad**, explicit constant. -/
@[blueprint "uni:gt-cost-le-pad"
  (statement := /-- \textbf{The cost of the certified refutation under the threshold.} Let
    $H$ be a CNF on $m$ variables of width at most $w$ with at most five occurrences per
    variable and $s\le2^{K_e\,\mathrm{spe}(M)}(|H|+2)^{K_q}$ ($M$ the number of literal
    occurrences: the bound of \texttt{aux:certified-cnf}). If $c\ge5wK_e+K_q+1$ and
    $2^{c\,\mathrm{spe}(m)}(|H|+2)^c\le P$, then $2s\le P$. -/)]
theorem two_mul_cost_le_of_threshold {w Ke Kq c m P s : ℕ} (hc : 5 * w * Ke + Kq + 1 ≤ c)
    (H : CNF m) (hw : H.width ≤ w) (ho : H.maxOcc ≤ 5)
    (hs : (s : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * sparseExponent H.numLits)
      * ((H.encLength : ℝ) + 2) ^ Kq)
    (hP : (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ (P : ℝ)) :
    2 * s ≤ P := by
  have hx : (Ke : ℝ) * sparseExponent H.numLits ≤ ((5 * w * Ke : ℕ) : ℝ) * sparseExponent m := by
    have h := sparseExponent_numLits_le H hw ho
    have he := sparseExponent_nonneg H.numLits
    calc (Ke : ℝ) * sparseExponent H.numLits
        ≤ (Ke : ℝ) * (((5 * w : ℕ) : ℝ) * sparseExponent m) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((5 * w * Ke : ℕ) : ℝ) * sparseExponent m := by push_cast; ring
  have h1 := rpow_mul_pow_le_of_threshold (k := Kq + 1) hx (by omega) (by omega) hP
  have hL : (2 : ℝ) ≤ (H.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg H.encLength : (0 : ℝ) ≤ H.encLength)]
  have h2 : (2 : ℝ) * s ≤ (2 : ℝ) ^ ((Ke : ℝ) * sparseExponent H.numLits)
      * ((H.encLength : ℝ) + 2) ^ (Kq + 1) := by
    rw [pow_succ]
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * sparseExponent H.numLits)
        * ((H.encLength : ℝ) + 2) ^ Kq := by positivity
    nlinarith
  exact_mod_cast h2.trans h1

/-- **The cost of the certificate is below the pad**, in the form of the specification chain. -/
@[blueprint "uni:gt-cost-le-of-threshold"
  (statement := /-- For all $w,K_e,K_q$ there is $c_0$ such that for every $c\ge c_0$, every
    CNF $H$ on $m$ variables of width at most $w$ with at most five occurrences per variable,
    and all $s,e$: if $s\le2^{K_e\,\mathrm{spe}(M)}(|H|+2)^{K_q}$ and
    $2^{c\,\mathrm{spe}(m)}(|H|+2)^c\le2^e$, then $2s\le2^e$ ($c_0=5wK_e+K_q+1$). -/)]
theorem cost_le_of_threshold (w Ke Kq : ℕ) : ∃ c₀ : ℕ, ∀ c, c₀ ≤ c → ∀ (m : ℕ) (H : CNF m),
    H.width ≤ w → H.maxOcc ≤ 5 → ∀ (s e : ℕ),
    (s : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * sparseExponent H.numLits) * ((H.encLength : ℝ) + 2) ^ Kq →
    (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((H.encLength : ℝ) + 2) ^ c ≤ ((2 ^ e : ℕ) : ℝ) →
      2 * s ≤ 2 ^ e :=
  ⟨5 * w * Ke + Kq + 1, fun _ hc _ H hw ho _ _ hs hP =>
    two_mul_cost_le_of_threshold hc H hw ho hs hP⟩

end Threshold

end Uniform

end TC0SubExp
