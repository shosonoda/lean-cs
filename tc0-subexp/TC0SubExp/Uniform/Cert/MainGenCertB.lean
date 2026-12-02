import TC0SubExp.Uniform.Cert.MainGenCert
import TC0SubExp.Uniform.Cert.LevelsCert
import TC0SubExp.Uniform.Side.AtlasCert

/-!
# The certificate of the generator of `aux:certified-cnf`, step 2b (stage U5, part I-cnf)

The hypothesis `hlarge` of `cnfCertGen_polyTime_of_input` discharged by the certificate of the
network generator (`Certified.L.networkLift.gen_polyTime_block`) at the numbered network of the
substitute input, the computed atlas and the parameters of `network_sem`.

* The parameters `netEll`, `netDim`, `netDepth`, `netBlock` are polynomial-time in a unary
  number (counts of the `k < n` with `2^k` below `n`; products and quotients as counts).
* The end statement `cnfCertGen_polyTime_gated` has as hypotheses only what a gate supplies:
  the pads of the outer part at the input, and at the substitute input the pads of the view
  and of the atlas, a degree bound, the block pad and the three caps on record counts.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift Uniform.Side

/-! ## Counting identities for the parameters -/

section Counts

@[blueprint "uni:icnf-length-filter-lt"
  (statement := /-- The number of $k<n$ with $k<L$ is $\min(n,L)$. -/)]
theorem length_filter_range_lt (n L : ℕ) :
    ((List.range n).filter fun k => decide (k < L)).length = min n L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < L
    · simp [h]; omega
    · simp [h]; omega

@[blueprint "uni:icnf-log-count"
  (statement := /-- $\lfloor\log_2n\rfloor$ is the number of $k<n$ with $2^{k+1}\le n$
    (the power capped at $n+1$). -/)]
theorem log_eq_count (n : ℕ) :
    Nat.log 2 n = ((List.range n).filter fun k => decide (minPow2 (n + 1) (k + 1) ≤ n)).length := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hf : ((List.range n).filter fun k => decide (minPow2 (n + 1) (k + 1) ≤ n)) =
        (List.range n).filter fun k => decide (k < Nat.log 2 n) := by
      refine List.filter_congr fun k _ => ?_
      have h1 : minPow2 (n + 1) (k + 1) ≤ n ↔ 2 ^ (k + 1) ≤ n := by
        unfold minPow2; omega
      have h2 := Nat.le_log_iff_pow_le (b := 2) (x := k + 1) (y := n) (by norm_num) (by omega)
      simp only [decide_eq_decide]
      rw [h1, ← h2]
      omega
    rw [hf, length_filter_range_lt, min_eq_right (Nat.log_le_self 2 n)]

@[blueprint "uni:icnf-clog-le"
  (statement := /-- $\lceil\log_2n\rceil\le n$. -/)]
theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with h | h
  · omega
  · have h1 := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := n)
      (y := Nat.clog 2 n - 1)).1 (by omega)
    have h2 : Nat.clog 2 n - 1 < 2 ^ (Nat.clog 2 n - 1) := Nat.lt_two_pow_self
    omega

@[blueprint "uni:icnf-clog-count"
  (statement := /-- $\lceil\log_2n\rceil$ is the number of $k<n$ with $2^k<n$ (the power
    capped at $n$). -/)]
theorem clog_eq_count (n : ℕ) :
    Nat.clog 2 n = ((List.range n).filter fun k => decide (minPow2 n k < n)).length := by
  have hf : ((List.range n).filter fun k => decide (minPow2 n k < n)) =
      (List.range n).filter fun k => decide (k < Nat.clog 2 n) := by
    refine List.filter_congr fun k _ => ?_
    have h1 : minPow2 n k < n ↔ 2 ^ k < n := by
      unfold minPow2; omega
    have h2 := Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := n) (y := k)
    simp only [decide_eq_decide]
    rw [h1, h2]
  rw [hf, length_filter_range_lt, min_eq_right (clog_le_self n)]

@[blueprint "uni:icnf-two-pow-clog"
  (statement := /-- $2^{\lceil\log_2n\rceil}\le2n$ for $n\ge1$. -/)]
theorem two_pow_clog_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with h | h
  · rw [h]; omega
  · have h1 := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := n)
      (y := Nat.clog 2 n - 1)).1 (by omega)
    have h2 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

@[blueprint "uni:icnf-two-pow-ell"
  (statement := /-- $2^{\ell_M}\le2M+8$. -/)]
theorem two_pow_netEll_le (M : ℕ) : 2 ^ netEll M ≤ 2 * M + 8 := by
  have h1 : 1 ≤ Nat.clog 2 (M + 4) := by
    have := Nat.le_pow_clog (b := 2) (by norm_num) (M + 4)
    rcases Nat.eq_zero_or_pos (Nat.clog 2 (M + 4)) with h | h
    · rw [h] at this; omega
    · omega
  have h2 := two_pow_clog_le h1
  have h3 := clog_le_self (M + 4)
  unfold netEll
  omega

@[blueprint "uni:icnf-mul-count"
  (statement := /-- A product of numbers as the length of a list. -/)]
theorem mul_eq_length' (m n : ℕ) :
    m * n = ((List.range m).flatMap fun _ => List.range n).length := by
  simp [List.length_flatMap, List.sum_replicate]

@[blueprint "uni:icnf-div-count"
  (statement := /-- A quotient of numbers as a count: $\lfloor m/n\rfloor$ is the number of
    $q<m$ with $n>0$ and $(q+1)n\le m$. -/)]
theorem div_eq_length (m n : ℕ) :
    m / n = ((List.range m).filter fun q => decide (0 < n) && decide ((q + 1) * n ≤ m)).length := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hf : ((List.range m).filter fun q => decide (0 < n) && decide ((q + 1) * n ≤ m)) =
        (List.range m).filter fun q => decide (q < m / n) := by
      refine List.filter_congr fun q _ => ?_
      simp only [hn, decide_true, Bool.true_and, decide_eq_decide]
      rw [← Nat.le_div_iff_mul_le hn]
      omega
    rw [hf, length_filter_range_lt, min_eq_right (Nat.div_le_self m n)]

end Counts

/-! ## The parameters are polynomial-time -/

section ParamsCert

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:icnf-mul-poly-time"
  (statement := /-- The product of two numbers is polynomial-time. -/)]
theorem natMul_polyTime' {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => m x * n x :=
  (show PolyTime fun x => ((List.range (m x)).flatMap fun _ => List.range (n x)).length by
    fun_prop).congr fun x => (mul_eq_length' _ _).symm

@[fun_prop, blueprint "uni:icnf-div-poly-time"
  (statement := /-- The quotient of two numbers is polynomial-time. -/)]
theorem natDiv_polyTime' {m n : α → ℕ} (hm : PolyTime m) (hn : PolyTime n) :
    PolyTime fun x => m x / n x :=
  (show PolyTime fun x => ((List.range (m x)).filter fun q =>
      decide (0 < n x) && decide ((q + 1) * n x ≤ m x)).length by fun_prop).congr fun x =>
    (div_eq_length _ _).symm

@[fun_prop, blueprint "uni:icnf-log-poly-time"
  (statement := /-- $\lfloor\log_2n\rfloor$ is polynomial-time. -/)]
theorem log2_polyTime {n : α → ℕ} (hn : PolyTime n) : PolyTime fun x => Nat.log 2 (n x) :=
  (show PolyTime fun x => ((List.range (n x)).filter fun k =>
      decide (minPow2 (n x + 1) (k + 1) ≤ n x)).length by fun_prop).congr fun x =>
    (log_eq_count _).symm

@[fun_prop, blueprint "uni:icnf-clog-poly-time"
  (statement := /-- $\lceil\log_2n\rceil$ is polynomial-time. -/)]
theorem clog2_polyTime {n : α → ℕ} (hn : PolyTime n) : PolyTime fun x => Nat.clog 2 (n x) :=
  (show PolyTime fun x => ((List.range (n x)).filter fun k =>
      decide (minPow2 (n x) k < n x)).length by fun_prop).congr fun x =>
    (clog_eq_count _).symm

@[fun_prop, blueprint "uni:icnf-net-ell-poly-time"
  (statement := /-- $\ell_M$ is polynomial-time. -/)]
theorem netEll_polyTime {M : α → ℕ} (hM : PolyTime M) : PolyTime fun x => netEll (M x) := by
  unfold netEll; fun_prop

@[fun_prop, blueprint "uni:icnf-two-pow-net-ell-poly-time"
  (statement := /-- $2^{\ell_M}$ is polynomial-time ($2^{\ell_M}\le2M+8$). -/)]
theorem two_pow_netEll_polyTime {M : α → ℕ} (hM : PolyTime M) :
    PolyTime fun x => 2 ^ netEll (M x) :=
  (show PolyTime fun x => minPow2 (2 * M x + 8) (netEll (M x)) by fun_prop).congr fun x => by
    unfold minPow2; exact min_eq_right (two_pow_netEll_le _)

@[fun_prop, blueprint "uni:icnf-net-dim-poly-time"
  (statement := /-- $d_M$ is polynomial-time. -/)]
theorem netDim_polyTime {M : α → ℕ} (hM : PolyTime M) : PolyTime fun x => netDim (M x) := by
  unfold netDim; fun_prop

@[fun_prop, blueprint "uni:icnf-net-depth-poly-time"
  (statement := /-- $r_M$ is polynomial-time. -/)]
theorem netDepth_polyTime {M : α → ℕ} (hM : PolyTime M) :
    PolyTime fun x => netDepth (M x) := by
  unfold netDepth; fun_prop

end ParamsCert

/-! ## The large branch and the end statement -/

section Gated

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold]

/-- **The certificate of the large branch** at a substitute input. -/
@[blueprint "uni:icnf-large-poly-time-input"
  (statement := /-- \textbf{The large branch, certified.} For a substitute input $x_L(x)$
    above the threshold, with a unary pad $P_L(x)$ for its view ($2^{|C|}\le P_L$,
    $2^{d_i}\le P_L$) and its atlas ($2^{\ell d}\le P_L$), a degree bound $\Delta(x)$ of its
    numbered network, the block pad $2^{2(4\Delta+1)b}\le P_L$ and a cap $S(x)$ on the records
    at the directions used: the erased lifting generator at the numbered network of
    $x_L(x)$, the computed atlas and blocks is polynomial-time. -/)]
theorem largeBranch_polyTime_input
    {xL : (ℕ × RawCNF) × List Unit → (ℕ × RawCNF) × List Unit}
    (hL : ∀ x, netThreshold ≤ (normCNF (xL x).1.1 (xL x).1.2).numLits)
    {padL S Δ : (ℕ × RawCNF) × List Unit → ℕ}
    (hNCL : ∀ x, ∀ C ∈ normRaw (xL x).1.1 (xL x).1.2, 2 ^ C.length ≤ padL x)
    (hNVL : ∀ x, ∀ i < (xL x).1.1, 2 ^ occCount (normRaw (xL x).1.1 (xL x).1.2) i ≤ padL x)
    (hatl : ∀ x, 2 ^ (netEll (normCNF (xL x).1.1 (xL x).1.2).numLits *
      netDim (normCNF (xL x).1.1 (xL x).1.2).numLits) ≤ padL x)
    (hΔ : ∀ x, (netFin (normCNF (xL x).1.1 (xL x).1.2)).MaxDegLE (Δ x))
    (hpad : ∀ x, 2 ^ (2 * (4 * Δ x + 1) * netBlock (normCNF (xL x).1.1 (xL x).1.2).numLits)
      ≤ padL x)
    (hSo : ∀ x (lam : ↥((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).globalIndex
        (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).sharpCut))
      (ω : (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).Orbit),
      (orbitRecs (ω.signature.dirIndex (dirOf (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2)))
        fun p => (Tuple.single lam p).1)) (lam.1 ω)).card ≤ S x)
    (hS : ∀ x k (lam : Tuple ↥((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).globalIndex
        (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).sharpCut) k),
      k ≤ netDepth (normCNF (xL x).1.1 (xL x).1.2).numLits →
      ((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).tupleRecords
        (dirOf (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))) fun p => (lam p).1)
        fun p => (lam p).1).card ≤ S x)
    (hH : ∀ x k (lam : Tuple ↥((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).globalIndex
        (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).sharpCut) (k + 1)),
      k + 1 ≤ netDepth (normCNF (xL x).1.1 (xL x).1.2).numLits →
      ((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).tupleRecords
        (dirOf (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ S x ∧
      ((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).tupleRecords
        (dirOf (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ S x)
    (hxLp : PolyTime xL) (hpP : PolyTime padL) (hSP : PolyTime S) :
    PolyTime fun x => (Certified.L.networkLift.gen
      (netFin (normCNF (xL x).1.1 (xL x).1.2)) (netAtlas _) (netAtlas_copies _)
      (pos_of_threshold_le (hL x)) (netBlk _)).map
        (FStep.map (bitNum (normCNF (xL x).1.1 (xL x).1.2).numLits)) := by
  /- Step 1: the numbers of the substitute input. -/
  have hR : PolyTime fun x => normRaw (xL x).1.1 (xL x).1.2 := by fun_prop
  have hEP : PolyTime fun x => (normCNF (xL x).1.1 (xL x).1.2).numLits :=
    (show PolyTime fun x => (occPairs (normRaw (xL x).1.1 (xL x).1.2)).length by fun_prop).congr
      fun x => numLits_normCNF _ _
  have hVP : PolyTime fun x => (normCNF (xL x).1.1 (xL x).1.2).length :=
    (show PolyTime fun x => (normRaw (xL x).1.1 (xL x).1.2).length by fun_prop).congr
      fun x => (length_of_raw (normCNF_raw _ _)).symm
  have hd : ∀ x, netDim (normCNF (xL x).1.1 (xL x).1.2).numLits - 1 + 1 =
      netDim (normCNF (xL x).1.1 (xL x).1.2).numLits := fun x =>
    Nat.sub_add_cancel (netAdmissible_of_threshold_le (hL x)).dim_pos
  /- Step 2: the view, the atlas datum and their certificates. -/
  have hw : ∀ x, NetIs (netFin (normCNF (xL x).1.1 (xL x).1.2))
      (cnfNetView (padL x) (xL x).1.1 (normRaw (xL x).1.1 (xL x).1.2)) := fun x =>
    netIs_cnfNetView (normCNF_raw _ _) (hNCL x) (hNVL x)
  have hwP : PolyTime fun x => cnfNetView (padL x) (xL x).1.1 (normRaw (xL x).1.1 (xL x).1.2) :=
    cnfNetView_polyTime hpP (by fun_prop) hR
  have ha : ∀ x, AtlasIs (netFin (normCNF (xL x).1.1 (xL x).1.2))
      (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2)))
      (atlasQL (xL x).1.1 (normCNF (xL x).1.1 (xL x).1.2).length
        ((cnfNetView (padL x) (xL x).1.1 (normRaw (xL x).1.1 (xL x).1.2)).1.zip
          (cnfNetView (padL x) (xL x).1.1 (normRaw (xL x).1.1 (xL x).1.2)).2.1)
        (netDim (normCNF (xL x).1.1 (xL x).1.2).numLits - 1 + 1)
        (netEll (normCNF (xL x).1.1 (xL x).1.2).numLits)
        (padQ (netEll (normCNF (xL x).1.1 (xL x).1.2).numLits *
          (netDim (normCNF (xL x).1.1 (xL x).1.2).numLits - 1 + 1)) (padL x))) := fun x => by
    rw [atlasQL_padQ _ _ _ _ _ _ (by rw [hd x]; exact hatl x), ← edgesL_netIs _ (hw x)]
    exact atlasIs_atlasOf _ _
  have haP : PolyTime fun x =>
      atlasQL (xL x).1.1 (normCNF (xL x).1.1 (xL x).1.2).length
        ((cnfNetView (padL x) (xL x).1.1 (normRaw (xL x).1.1 (xL x).1.2)).1.zip
          (cnfNetView (padL x) (xL x).1.1 (normRaw (xL x).1.1 (xL x).1.2)).2.1)
        (netDim (normCNF (xL x).1.1 (xL x).1.2).numLits - 1 + 1)
        (netEll (normCNF (xL x).1.1 (xL x).1.2).numLits)
        (padQ (netEll (normCNF (xL x).1.1 (xL x).1.2).numLits *
          (netDim (normCNF (xL x).1.1 (xL x).1.2).numLits - 1 + 1)) (padL x)) := by
    have hin : PolyTime fun x =>
        (((((xL x).1.1, (normCNF (xL x).1.1 (xL x).1.2).length,
          (cnfNetView (padL x) (xL x).1.1 (normRaw (xL x).1.1 (xL x).1.2)).1.zip
            (cnfNetView (padL x) (xL x).1.1 (normRaw (xL x).1.1 (xL x).1.2)).2.1),
          netDim (normCNF (xL x).1.1 (xL x).1.2).numLits - 1 + 1,
          netEll (normCNF (xL x).1.1 (xL x).1.2).numLits), padL x) : AtlasIn) := by
      fun_prop
    exact (PolyTime.comp atlasPadL_polyTime hin).congr fun x => rfl
  /- Step 3: the certificate of the network generator. -/
  exact Certified.L.networkLift.gen_polyTime_block
    (nU := fun x => (xL x).1.1) (nV := fun x => (normCNF (xL x).1.1 (xL x).1.2).length)
    (nE := fun x => (normCNF (xL x).1.1 (xL x).1.2).numLits)
    (d' := fun x => netDim (normCNF (xL x).1.1 (xL x).1.2).numLits - 1)
    (ℓ := fun x => netEll (normCNF (xL x).1.1 (xL x).1.2).numLits)
    (M := fun x => (normCNF (xL x).1.1 (xL x).1.2).numLits)
    (r := fun x => netDepth (normCNF (xL x).1.1 (xL x).1.2).numLits)
    (b := fun x => netBlock (normCNF (xL x).1.1 (xL x).1.2).numLits) (c := fun x => 4 * Δ x)
    (fun x => netFin (normCNF (xL x).1.1 (xL x).1.2)) (fun x => netAtlas _)
    (fun x => netAtlas_copies _) (fun x => pos_of_threshold_le (hL x))
    (fun x => netDepth_pos _) hw ha
    (fun x => by rw [hd x]; exact netAdmissible_of_threshold_le (hL x))
    (fun x => (netBlock_spec _).1) (fun x => rfl) (fun x => netAtlas_bounded _ (hΔ x)) hpad
    hSo hS hH (by fun_prop) hVP hEP (netDepth_polyTime hEP)
    ((netDim_polyTime hEP).sub (by fun_prop)) (two_pow_netEll_polyTime hEP) hwP haP hpP hSP

/-- **The certificate of the generator of `aux:certified-cnf`** (end statement of part I-cnf). -/
@[blueprint "uni:icnf-cnf-cert-gen-poly-time-gated"
  (statement := /-- \textbf{The certificate of the generator of \texttt{aux:certified-cnf}.}
    On the inputs $x=((m,R),\mathit{pad})$: let $N(x)$ be a unary bound with $2^{|C|}\le N$ and
    $2^{d_i}\le N$ for the clauses and variables of $\mathrm{normRaw}_m(R)$, and $x_L(x)$ a
    substitute input above the threshold, equal to $x$ whenever
    $|\mathrm{normCNF}_m(R)|_{\mathrm{lit}}\ge M_0$, with the hypotheses of
    `uni:icnf-large-poly-time-input` at $x_L(x)$. If $N$, $x_L$, $P_L$ and $S$ are
    polynomial-time, then so is $x\mapsto$ the erasure of
    $\mathrm{cnfCertGen}(\mathrm{normCNF}_m(R))$. -/)]
theorem cnfCertGen_polyTime_gated {N : (ℕ × RawCNF) × List Unit → ℕ}
    (hNC : ∀ x, ∀ C ∈ normRaw x.1.1 x.1.2, 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < x.1.1, 2 ^ occCount (normRaw x.1.1 x.1.2) i ≤ N x)
    {xL : (ℕ × RawCNF) × List Unit → (ℕ × RawCNF) × List Unit}
    (hL : ∀ x, netThreshold ≤ (normCNF (xL x).1.1 (xL x).1.2).numLits)
    (hxL : ∀ x, netThreshold ≤ (occPairs (normRaw x.1.1 x.1.2)).length → xL x = x)
    {padL S Δ : (ℕ × RawCNF) × List Unit → ℕ}
    (hNCL : ∀ x, ∀ C ∈ normRaw (xL x).1.1 (xL x).1.2, 2 ^ C.length ≤ padL x)
    (hNVL : ∀ x, ∀ i < (xL x).1.1, 2 ^ occCount (normRaw (xL x).1.1 (xL x).1.2) i ≤ padL x)
    (hatl : ∀ x, 2 ^ (netEll (normCNF (xL x).1.1 (xL x).1.2).numLits *
      netDim (normCNF (xL x).1.1 (xL x).1.2).numLits) ≤ padL x)
    (hΔ : ∀ x, (netFin (normCNF (xL x).1.1 (xL x).1.2)).MaxDegLE (Δ x))
    (hpad : ∀ x, 2 ^ (2 * (4 * Δ x + 1) * netBlock (normCNF (xL x).1.1 (xL x).1.2).numLits)
      ≤ padL x)
    (hSo : ∀ x (lam : ↥((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).globalIndex
        (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).sharpCut))
      (ω : (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).Orbit),
      (orbitRecs (ω.signature.dirIndex (dirOf (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2)))
        fun p => (Tuple.single lam p).1)) (lam.1 ω)).card ≤ S x)
    (hS : ∀ x k (lam : Tuple ↥((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).globalIndex
        (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).sharpCut) k),
      k ≤ netDepth (normCNF (xL x).1.1 (xL x).1.2).numLits →
      ((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).tupleRecords
        (dirOf (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))) fun p => (lam p).1)
        fun p => (lam p).1).card ≤ S x)
    (hH : ∀ x k (lam : Tuple ↥((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).globalIndex
        (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).sharpCut) (k + 1)),
      k + 1 ≤ netDepth (normCNF (xL x).1.1 (xL x).1.2).numLits →
      ((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).tupleRecords
        (dirOf (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))) fun p => (lam p).1)
        fun p => (Tuple.left lam p).1).card ≤ S x ∧
      ((netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))).tupleRecords
        (dirOf (netAtlas (netFin (normCNF (xL x).1.1 (xL x).1.2))) fun p => (lam p).1)
        fun p => (Tuple.right lam p).1).card ≤ S x)
    (hN : PolyTime N) (hxLp : PolyTime xL) (hpP : PolyTime padL) (hSP : PolyTime S) :
    PolyTime fun x : (ℕ × RawCNF) × List Unit =>
      (cnfCertGen (normCNF x.1.1 x.1.2)).map (FStep.map Fin.val) :=
  cnfCertGen_polyTime_of_input hNC hNV hL hxL hN hxLp
    (largeBranch_polyTime_input hL hNCL hNVL hatl hΔ hpad hSo hS hH hxLp hpP hSP)

end Gated

end Certified

end TC0SubExp
