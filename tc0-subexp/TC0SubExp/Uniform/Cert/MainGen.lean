import TC0SubExp.Uniform.Cert.Levels
import TC0SubExp.Uniform.Cert.OccNet
import TC0SubExp.Certified.Main

/-!
# `thm:network` and `aux:certified-cnf` as typed generators (stage U5, part I-cnf)

The producing statements `Certified.network_target_cert` and `Certified.cnf_cert`
(`Certified/Main.lean`) with their lists named.

* `Certified.networkTargetGen N` for a network over numbered types: the truth table on the
  endpoint bits when `n_E < netThreshold`, else the generator of `prop:abstractlift`
  (`Certified.L.networkLift.gen`) at the computed atlas `netAtlas N` (the atlas `atlasOf` of
  the lists `0, …, n-1`, with `netDim n_E - 1 + 1` letters per word: this is `netDim n_E` in
  the large branch, where `netDim n_E ≥ 1`) and the computed descent blocks
  `blkOf (enum _) (netDepth_pos n_E)`.
* `Certified.cnfCertGen H`: the generator of `thm:network` on the numbered network `netFin H`,
  the refutation of its constraints, renamed to the occurrences of `H`, then the passage to the
  CNF. The two intermediate lists are clamped at the depth `certDepth` (`clampD`, the identity
  on a realized list) because their certificates are renamings that take a depth bound.
* `normCNF`: a raw CNF read on `m` variables (`normCNF_erase`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift Uniform.Side

/-! ## Normalization of a raw CNF -/

@[blueprint "uni:icnf-norm-cnf"
  (statement := /-- A raw CNF read as a CNF on $m$ variables: the literals of a variable
    $\ge m$ are dropped. -/)]
def normCNF (m : ℕ) (R : RawCNF) : CNF m :=
  R.map fun C => C.filterMap fun l => if h : l.1 < m then some (⟨l.1, h⟩, l.2) else none

@[blueprint "uni:icnf-norm-cnf-erase"
  (statement := /-- On the erasure of a CNF on $m$ variables the normalization is the
    identity. -/)]
theorem normCNF_erase {m : ℕ} (H : CNF m) : normCNF m H.erase = H := by
  simp only [normCNF, CNF.erase, List.map_map]
  conv_rhs => rw [← List.map_id H]
  refine List.map_congr_left fun C _ => ?_
  simp only [Function.comp_apply, List.filterMap_map]
  conv_rhs => rw [show C = C.filterMap some from (List.filterMap_some).symm]
  refine List.filterMap_congr fun l _ => ?_
  simp [l.1.isLt]

/-! ## The generator of `thm:network` -/

section Target

variable {nU nV nE : ℕ}

@[blueprint "uni:icnf-net-atlas"
  (statement := /-- The computed atlas of a network over numbered types: the atlas
    \texttt{atlasOf} of the lists $0,\dots,n-1$ of the wires and of the vertices, with words of
    $d_M'+1$ letters, $d_M'=d_M-1$ ($d_M$ the dimension of \texttt{thm:network-sem}; in the large
    case $d_M\ge1$ and $d_M'+1=d_M$), and $L=2^{\ell_M}$. -/)]
def netAtlas (N : Network (Fin nU) (Fin nV) (Fin nE)) :
    Atlas.Atlas N.toBigraph (netDim nE - 1 + 1) (2 ^ netEll nE) :=
  atlasOf N.toBigraph (List.finRange nE) (List.nodup_finRange nE) List.mem_finRange
    (List.finRange nU) (List.finRange nV) (netDim nE - 1 + 1) (netEll nE)

@[blueprint "uni:icnf-net-atlas-copies"
  (statement := /-- The computed atlas has no copy of a signature that is the signature of no
    wire (from the datum of the computed atlas, `uni:ct2-atlas-is-atlas-of`). -/)]
theorem netAtlas_copies (N : Network (Fin nU) (Fin nV) (Fin nE)) :
    ∀ σ, (∀ e, sigA N (netAtlas N) e ≠ σ) → (netAtlas N).copies σ = 0 :=
  (atlasIs_atlasOf N (netEll nE)).2.2.2.2

@[blueprint "uni:icnf-net-atlas-bounded"
  (statement := /-- For a network of maximum degree at most $\Delta$ the computed atlas is
    bounded with the constant $4\Delta$. -/)]
theorem netAtlas_bounded (N : Network (Fin nU) (Fin nV) (Fin nE)) {Δ : ℕ}
    (hΔ : N.MaxDegLE Δ) : (netAtlas N).Bounded (4 * Δ) :=
  atlasOf_bounded N.toBigraph Δ _ _ hΔ _ _ _ _ (List.nodup_finRange nU) List.mem_finRange _
    (List.nodup_finRange nV) List.mem_finRange

@[blueprint "uni:icnf-net-blk"
  (statement := /-- The computed descent blocks of the $2n_E$ endpoint bits: the residues
    modulo $r_M$ of their positions in the enumeration (\texttt{blkOf}). -/)]
def netBlk (nE : ℕ) : Fin nE ⊕ Fin nE → Fin (netDepth nE) :=
  blkOf (enum (Fin nE ⊕ Fin nE)) (netDepth_pos nE)

@[blueprint "uni:icnf-net-blk-spec"
  (statement := /-- The computed descent blocks have at most $b_M=\lceil2n_E/r_M\rceil$
    bits. -/)]
theorem netBlk_spec (nE : ℕ) : ∀ S ∈ descentBlocks (netBlk nE), S.card ≤ netBlock nE := by
  intro S hS
  have h := blkOf_spec (enum (Fin nE ⊕ Fin nE)) (nodup_enum _) mem_enum (netDepth_pos nE) S hS
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at h
  exact h

@[blueprint "uni:icnf-threshold-pos"
  (statement := /-- A network with at least $M_0$ wires has a wire. -/)]
theorem pos_of_threshold_le (h : netThreshold ≤ nE) : 0 < nE :=
  lt_of_lt_of_le (Nat.two_pow_pos _) h

/-- **The generator of `thm:network`.** -/
@[blueprint "uni:icnf-network-target-gen"
  (statement := /-- \textbf{The generator of \texttt{thm:network}} for a network over numbered
    types: for $n_E<M_0=2^{2^{14}}$ the truth table on the $2n_E$ endpoint bits for
    $\Rightarrow[\![P]\!]=\underline0$; otherwise the generator of
    \texttt{prop:abstractlift} (`uni:ilev-network-lift-gen`) at the computed atlas
    (`uni:icnf-net-atlas`) and the computed descent blocks (`uni:icnf-net-blk`). -/)]
noncomputable def networkTargetGen (N : Network (Fin nU) (Fin nV) (Fin nE)) :
    List (FStep (Fin nE ⊕ Fin nE)) :=
  if h : nE < netThreshold then
    Cert.L.ttEq.gen (enum (Fin nE ⊕ Fin nE)) N.targetExpr (.const 0)
  else
    Certified.L.networkLift.gen N (netAtlas N) (netAtlas_copies N)
      (pos_of_threshold_le (not_lt.1 h)) (netBlk nE)

/-- **`thm:network`, with the list named.** -/
@[blueprint "uni:icnf-lrealizes-network-target-cert"
  (statement := /-- \textbf{\texttt{thm:network} with the list named.} There is an absolute
    constant $K_q$, and for every degree bound $\Delta$ a constant $K_e$, such that for every
    network over numbered types of maximum degree at most $\Delta$ with $P\equiv0$ the
    generator `uni:icnf-network-target-gen` realizes
    $\mathsf{Cert}[c_\ast,s]\vdash\ \Rightarrow[\![P]\!]=\underline0$ with
    $s\le2^{K_e\,n_E/\log_2\log_2(n_E+4)}(|[\![P]\!]|+2)^{K_q}$. -/)]
theorem LRealizes.network_target_cert : ∃ Kq : ℕ, ∀ Δ : ℕ, ∃ Ke : ℕ, ∀ (nU nV nE : ℕ)
    (N : Network (Fin nU) (Fin nV) (Fin nE)), N.MaxDegLE Δ → (∀ ξ, N.target ξ = 0) →
    ∃ s : ℕ, LRealizes (networkTargetGen N) (∅ : Set (Judgement (Fin nE ⊕ Fin nE))) certDepth s
        ([] ⟹ᶜ [.eq N.targetExpr (.const 0)]) ∧
      (s : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * sparseExponent nE) * ((N.targetExpr.size : ℝ) + 2) ^ Kq := by
  obtain ⟨K₁, hK₁⟩ := LRealizes.network_lift_cert
  refine ⟨max 2 (3 * K₁), fun Δ => ⟨max 30 ((204 + netConst Δ 1) * K₁),
    fun nU nV nE N hΔ h0 => ?_⟩⟩
  have he0 : 0 ≤ sparseExponent nE := sparseExponent_nonneg _
  have hD2 : (2 : ℝ) ≤ (N.targetExpr.size : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (N.targetExpr.size : ℝ) := Nat.cast_nonneg _
    linarith
  have hD1 : (1 : ℝ) ≤ (N.targetExpr.size : ℝ) + 2 := by linarith
  by_cases hsmall : nE < netThreshold
  · /-- Step 1 (small networks): one truth table on all the $2n_E$ endpoint bits; for
    $n_E<2^{2^{14}}$, $2n_E\le30\,n_E/\log_2\log_2(n_E+4)$. -/
    have hgen : networkTargetGen N =
        Cert.L.ttEq.gen (enum (Fin nE ⊕ Fin nE)) N.targetExpr (.const 0) := by
      simp only [networkTargetGen, hsmall, ↓reduceDIte]
    rw [hgen]
    refine ⟨_, LRealizes.tt_eq (enum (Fin nE ⊕ Fin nE)) N.targetExpr (.const 0)
      (fun v _ => mem_enum v) (fun v _ => mem_enum v)
      (fun σ => by rw [N.eval_targetExpr, h0 σ]; rfl)
      (by
        have h := N.opDepth_targetExpr_le
        simp only [Expr.opDepth, certDepth]
        omega), ?_⟩
    have hlen : (enum (Fin nE ⊕ Fin nE)).length = nE + nE := by
      rw [length_enum, Fintype.card_sum, Fintype.card_fin]
    have hc0 : (Expr.const 0 : Expr (Fin nE ⊕ Fin nE)).size = 2 := by simp [Expr.size]
    rw [hlen, hc0]
    have hM := natCast_le_sparseExponent_of_lt_threshold hsmall
    have h1 : ((2 : ℝ) ^ (nE + nE))
        ≤ (2 : ℝ) ^ (((30 : ℕ) : ℝ) * sparseExponent nE) := by
      refine two_pow_le_rpow ?_
      push_cast
      linarith
    have h2 : ((N.targetExpr.size : ℝ) + 2 + 2) ≤ ((N.targetExpr.size : ℝ) + 2) ^ 2 :=
      add_four_le_sq (Nat.cast_nonneg _)
    calc ((2 ^ (nE + nE) * (N.targetExpr.size + 2 + 2) : ℕ) : ℝ)
        = (2 : ℝ) ^ (nE + nE) * ((N.targetExpr.size : ℝ) + 2 + 2) := by
          push_cast
          ring
      _ ≤ (2 : ℝ) ^ (((30 : ℕ) : ℝ) * sparseExponent nE)
            * ((N.targetExpr.size : ℝ) + 2) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).le
      _ ≤ _ := bound_mono he0 hD1 (le_max_left _ _) (le_max_left _ _)
  · /-- Step 2 (large networks): the computed atlas, bounded with $4\Delta$
    (`uni:icnf-net-atlas-bounded`), the computed descent blocks of at most $b$ bits
    (`uni:icnf-net-blk-spec`) and the certificate of \texttt{prop:abstractlift}. -/
    have hM : netThreshold ≤ nE := not_lt.1 hsmall
    have hgen : networkTargetGen N =
        Certified.L.networkLift.gen N (netAtlas N) (netAtlas_copies N)
          (pos_of_threshold_le hM) (netBlk nE) := by
      simp only [networkTargetGen, hsmall, ↓reduceDIte]
    rw [hgen]
    have hadm := netAdmissible_of_threshold_le hM
    have hA := netAtlas_bounded N hΔ
    refine ⟨_, hK₁ nU nV nE N (netDim nE - 1) _ (4 * Δ) _ _ (netAtlas N) (netAtlas_copies N)
      (pos_of_threshold_le hM) (netBlk nE) hA (netBlk_spec nE) h0, ?_⟩
    have hD : netDim nE - 1 + 1 = netDim nE := Nat.sub_add_cancel hadm.dim_pos
    have hadm' : NetAdmissible (Fintype.card (Fin nE)) (netEll nE) (netDim nE - 1 + 1)
        (netDepth nE) := by
      rw [hD, Fintype.card_fin]
      exact hadm
    rw [show 2 ^ 2 ^ (netDim nE - 1 + 1 + 1) = 2 ^ 2 ^ (netDim nE + 1) by rw [hD]]
    /-- Step 3: $2^{d+1}\le b$, because $r\,2^d\le4^d\le M$ and $2M\le r\,b$. -/
    have hdb : 2 ^ (netDim nE + 1) ≤ netBlock nE := by
      have h4 := hadm.four_pow_dim_le
      have hrd := hadm.depth_le_dim
      have hr := netDepth_pos nE
      have hb := (netBlock_spec nE).1
      have hd2 : netDim nE ≤ 2 ^ netDim nE := (Nat.lt_two_pow_self).le
      have h44 : (4 : ℕ) ^ netDim nE = 2 ^ netDim nE * 2 ^ netDim nE := by
        rw [← mul_pow]
        norm_num
      have h5 : netDepth nE * 2 ^ (netDim nE + 1) ≤ netDepth nE * netBlock nE := by
        calc netDepth nE * 2 ^ (netDim nE + 1)
            = 2 * (netDepth nE * 2 ^ netDim nE) := by
              rw [pow_succ]
              ring
          _ ≤ 2 * (2 ^ netDim nE * 2 ^ netDim nE) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (hrd.trans hd2))
          _ ≤ 2 * nE := Nat.mul_le_mul_left 2 (h44 ▸ h4)
          _ ≤ _ := hb
      exact Nat.le_of_mul_le_mul_left h5 hr
    /-- Step 4: in natural numbers, the cost is at most
    $K_1\,(2^{2b}(S+1)(|[\![P]\!]|+2))^{K_1}$. -/
    have hnat : 2 ^ netBlock nE * 2 ^ 2 ^ (netDim nE + 1)
          * ((netAtlas N).liftCharge (4 * Δ) (netDepth nE) + 1) * (N.targetExpr.size + 2)
        ≤ 2 ^ (2 * netBlock nE)
          * ((netAtlas N).liftCharge (4 * Δ) (netDepth nE) + 1) * (N.targetExpr.size + 2) := by
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
      calc 2 ^ netBlock nE * 2 ^ 2 ^ (netDim nE + 1)
          ≤ 2 ^ netBlock nE * 2 ^ netBlock nE :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num : 0 < 2) hdb)
        _ = 2 ^ (2 * netBlock nE) := by rw [two_mul, pow_add]
    /-- Step 5: $b\le102\,M/\log_2\log_2(M+4)$ and, by the charge bound for admissible
    parameters at the computed atlas (`aux:netparams-charge`),
    $S\le2^{408(4\Delta+1)M/\log_2\log_2(M+4)}$. -/
    have hb : ((netBlock nE : ℕ) : ℝ) ≤ 102 * sparseExponent nE := by
      have h1 : ((netDepth nE * netBlock nE : ℕ) : ℝ) ≤ ((3 * nE : ℕ) : ℝ) := by
        exact_mod_cast netDepth_mul_netBlock_le hM
      have hr : (0 : ℝ) < (netDepth nE : ℝ) := by exact_mod_cast netDepth_pos nE
      have h2 := hadm.div_depth_le
      have h3 : ((netBlock nE : ℕ) : ℝ) ≤ 3 * ((nE : ℝ) / (netDepth nE : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hr]
        push_cast at h1
        linarith
      linarith
    have hSle : (((netAtlas N).liftCharge (4 * Δ) (netDepth nE) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent nE) := by
      have h1 := (netAtlas N).liftCharge_pow_mul_le hA hadm' 1
      rw [Fintype.card_fin] at h1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 * ((2 * nE + netDepth nE - 1) / netDepth nE)) :=
        one_le_pow₀ (by norm_num)
      have h3 : (0 : ℝ) ≤ (((netAtlas N).liftCharge (4 * Δ) (netDepth nE) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      rw [pow_one] at h1
      exact (le_mul_of_one_le_right h3 h2).trans h1
    have hY : (2 : ℝ) ^ (2 * netBlock nE)
          * ((((netAtlas N).liftCharge (4 * Δ) (netDepth nE) : ℕ) : ℝ) + 1)
        ≤ 2 * (2 : ℝ) ^ (((204 + netConst Δ 1 : ℕ) : ℝ) * sparseExponent nE) := by
      have h1 : (2 : ℝ) ^ (2 * netBlock nE) ≤ (2 : ℝ) ^ ((204 : ℝ) * sparseExponent nE) := by
        refine two_pow_le_rpow ?_
        push_cast
        linarith
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent nE) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) he0)
      have h3 : ((((netAtlas N).liftCharge (4 * Δ) (netDepth nE) : ℕ) : ℝ) + 1)
          ≤ 2 * (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent nE) := by
        linarith
      have h4 : (2 : ℝ) ^ (((204 + netConst Δ 1 : ℕ) : ℝ) * sparseExponent nE)
          = (2 : ℝ) ^ ((204 : ℝ) * sparseExponent nE)
            * (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent nE) := by
        rw [← Real.rpow_add (by norm_num), ← add_mul, Nat.cast_add, Nat.cast_ofNat]
      rw [h4]
      calc (2 : ℝ) ^ (2 * netBlock nE)
            * ((((netAtlas N).liftCharge (4 * Δ) (netDepth nE) : ℕ) : ℝ) + 1)
          ≤ (2 : ℝ) ^ ((204 : ℝ) * sparseExponent nE)
            * (2 * (2 : ℝ) ^ ((netConst Δ 1 : ℝ) * sparseExponent nE)) :=
            mul_le_mul h1 h3 (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = _ := by ring
    /-- Step 6: the top-level arithmetic. -/
    have hY0 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * netBlock nE)
        * ((((netAtlas N).liftCharge (4 * Δ) (netDepth nE) : ℕ) : ℝ) + 1) := by positivity
    have hfinal := lift_arith (K₁ := K₁) hY0 hY hD2
    have hcast : ((K₁ * (2 ^ netBlock nE * 2 ^ 2 ^ (netDim nE + 1)
          * ((netAtlas N).liftCharge (4 * Δ) (netDepth nE) + 1)
          * (N.targetExpr.size + 2)) ^ K₁ : ℕ) : ℝ)
        ≤ (K₁ : ℝ) * ((2 : ℝ) ^ (2 * netBlock nE)
          * ((((netAtlas N).liftCharge (4 * Δ) (netDepth nE) : ℕ) : ℝ) + 1)
          * ((N.targetExpr.size : ℝ) + 2)) ^ K₁ := by
      have h := Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left hnat K₁)
      have h' := (Nat.cast_le (α := ℝ)).2 h
      push_cast at h' ⊢
      exact h'
    exact hcast.trans (hfinal.trans
      (bound_mono he0 hD1 (le_max_right _ _) (le_max_right _ _)))

end Target

/-! ## The generator of `aux:certified-cnf` -/

section Cnf

variable {m : ℕ}

/-- **The generator of `aux:certified-cnf`.** -/
@[blueprint "uni:icnf-cnf-cert-gen"
  (statement := /-- \textbf{The generator of \texttt{aux:certified-cnf}} for a CNF $H$ on
    $m$ variables: the generator of \texttt{thm:network} on the numbered network of $H$
    (`uni:occ-net-fin`), clamped at the depth $c_\ast$; the refutation of the constraints of
    the numbered network, clamped at the depth $c_\ast$; renamed to the occurrences of $H$;
    then the passage from the network to the CNF. -/)]
noncomputable def cnfCertGen (H : CNF m) : List (FStep (Fin m)) :=
  L.cnfOfNetwork.gen H (Cert.L.renameClosed.gen (occRen H)
    (clampD (L.networkRefute.gen (netFin H) (clampD (networkTargetGen (netFin H))))))

/-- **`aux:certified-cnf`, with the list named.** -/
@[blueprint "uni:icnf-lrealizes-cnf-cert"
  (statement := /-- \textbf{Certified refutations of bounded-occurrence CNFs, with the list
    named.} For every width bound $k$ there are $K_e,K_q$ such that for every unsatisfiable CNF
    $H$ of width at most $k$ in which every variable occurs in at most five clauses, with $M$
    literal occurrences, the generator `uni:icnf-cnf-cert-gen` realizes
    $\mathsf{Cert}[c_\ast,s]\vdash_{\{\Rightarrow\ell_1,\dots,\ell_j\ :\
      (\ell_1,\dots,\ell_j)\in H\}}\ \Rightarrow$ with
    $s\le2^{K_e\,M/\log_2\log_2(M+4)}\,(|H|+2)^{K_q}$. -/)]
theorem lrealizes_cnf_cert (k : ℕ) : ∃ Ke Kq : ℕ, ∀ (m : ℕ) (H : CNF m), H.width ≤ k →
    H.maxOcc ≤ 5 → ¬ H.Satisfiable →
    ∃ s : ℕ, LRealizes (cnfCertGen H) (cnfHyps H) certDepth s ([] ⟹ᶜ []) ∧
      (s : ℝ) ≤ (2 : ℝ) ^ ((Ke : ℝ) * sparseExponent H.numLits)
        * ((H.encLength : ℝ) + 2) ^ Kq := by
  obtain ⟨K₀, hK₀'⟩ := LRealizes.network_target_cert
  obtain ⟨Ke₀, hK₀⟩ := hK₀' (k * 5)
  obtain ⟨K₂, hK₂⟩ := LRealizes.network_refute_cert.{0, 0, 0}
  obtain ⟨K₃, hK₃⟩ := LRealizes.cnf_of_network_cert
  refine ⟨Ke₀ * K₃, (((12 * 2 ^ (k * 5)) ^ K₀ + K₂ * (12 * 2 ^ (k * 5)) ^ K₂ + 1)
    + (K₀ + K₂ + 1)) * K₃ + K₃, fun m H hw hocc hunsat => ?_⟩
  /-- Step 1: the numbered network has maximum degree $\le5k$ and $P\equiv0$;
  \texttt{thm:network}, with the clamp removed. -/
  have hΔ : (netFin H).MaxDegLE (k * 5) :=
    (netFin_maxDegLE H _).2 (H.toNetwork_maxDegLE k 5 hw hocc)
  obtain ⟨s₁, hd₁, hs₁⟩ := hK₀ m H.length H.numLits (netFin H) hΔ
    (netFin_target_eq_zero H (target_toNetwork_eq_zero H hunsat))
  rw [← clampD_of_lrealizes hd₁] at hd₁
  /-- Step 2: the constraints of the numbered network are refuted (clamp removed), renamed to
  the occurrences, and the endpoint bits are replaced by the variables. -/
  have hd₂ := hK₂ (Fin m) (Fin H.length) (Fin H.numLits) (netFin H) s₁ _ hd₁
  rw [← clampD_of_lrealizes hd₂] at hd₂
  have hd₃ := hK₃ m H _ _ (LRealizes.netFin_rename H hd₂ ∅)
  refine ⟨_, hd₃, ?_⟩
  /-- Step 3: the bound (as in the library). -/
  rw [size_targetExpr_netFin]
  rw [size_targetExpr_netFin] at hs₁
  have he0 : 0 ≤ sparseExponent H.numLits := sparseExponent_nonneg _
  have hQ : (2 : ℝ) ≤ (H.encLength : ℝ) + 2 := by
    have : (0 : ℝ) ≤ (H.encLength : ℝ) := Nat.cast_nonneg _
    linarith
  have hD0 : (0 : ℝ) ≤ (H.toNetwork.targetExpr.size : ℝ) + 2 := by positivity
  have hDQ : (H.toNetwork.targetExpr.size : ℝ) + 2
      ≤ ((12 * 2 ^ (k * 5) : ℕ) : ℝ) * ((H.encLength : ℝ) + 2) := by
    have h := size_targetExpr_le H.toNetwork (H.toNetwork_maxDegLE k 5 hw hocc)
    rw [card_toNetwork] at h
    exact_mod_cast h
  have h1 := cnf_arith (K₂ := K₂) he0 hQ hD0 hDQ hs₁
  have hs0 : (0 : ℝ) ≤ (s₁ : ℝ) + (K₂ : ℝ) * ((H.toNetwork.targetExpr.size : ℝ) + 2) ^ K₂
      + ((H.encLength : ℝ) + 2) := by positivity
  have h2 := compile_arith (K₁ := K₃) hQ hs0 h1
  refine le_trans (le_of_eq ?_) h2
  push_cast
  ring

end Cnf

end Certified

end TC0SubExp
