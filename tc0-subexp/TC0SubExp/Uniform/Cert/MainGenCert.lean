import TC0SubExp.Uniform.Cert.MainGen
import TC0SubExp.Uniform.Cert.OccNetCert
import TC0SubExp.Uniform.Cert.DerivedCert
import TC0SubExp.Uniform.Cert.RenameCert

/-!
# The certificate of the generator of `aux:certified-cnf`, step 2a (stage U5, part I-cnf)

The erasure of `cnfCertGen (normCNF (m x) (R x))` is polynomial-time, given the certificate of
the lifting generator of the large branch as an explicit hypothesis (`hlarge`, discharged by
`LevelsCert.lean` in step 2b).

* The clamp `clampD` is polynomial-time, commutes with the erasures and has depth at most
  `certDepth` on every list.
* The raw clauses of `normCNF m R` are `normRaw m R` (the literals of a variable `< m`).
* The target list: the truth table below the threshold (erased by `sumVal`, no cap needed), the
  lifting generator above it, converted from the `bitNum` erasure to the `sumVal` erasure by
  `sumOfBit`. The large branch is read at an input `(mL x, RL x)` that agrees with `(m x, R x)`
  whenever the branch is taken and is above the threshold for every `x` (design choice D2:
  `mL x = if small then m₀ else m x`, `cnfCertGen_polyTime_of_fixed`).
* The outer part: the refutation of the constraints of the numbered network (view
  `cnfNetView`), clamped, renamed to the occurrences and passed to the CNF.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO Kernel Atlas Lift Uniform.Side

/-! ## The clamp -/

section Clamp

variable {V W : Type*}

@[blueprint "uni:icnf-clamp-d-map"
  (statement := /-- The erasure of the clamp is the clamp of the erasure. -/)]
theorem clampD_map (f : V → W) (t : List (FStep V)) :
    (clampD t).map (FStep.map f) = clampD (t.map (FStep.map f)) := by
  unfold clampD
  rw [FCert.depth_map]
  split_ifs <;> rfl

@[blueprint "uni:icnf-depth-clamp-d"
  (statement := /-- The clamp of every list has operation depth at most $c_\ast$. -/)]
theorem depth_clampD_le (t : List (FStep V)) : FCert.depth (clampD t) ≤ certDepth := by
  unfold clampD
  split_ifs with h
  · exact h
  · simp [FCert.depth, listMax]

@[blueprint "uni:icnf-clamp-d-depth-cap"
  (statement := /-- The clamp tests the depth capped at $c_\ast+1$. -/)]
theorem clampD_eq_cap (t : List (FStep V)) :
    clampD t = if FCert.depthCap (certDepth + 1) t < certDepth + 1 then t else [] := by
  unfold clampD FCert.depthCap
  congr 1
  apply propext
  omega

end Clamp

section ClampCert

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

@[fun_prop, blueprint "uni:icnf-clamp-d-poly-time"
  (statement := /-- The clamp at the depth $c_\ast$ is polynomial-time. -/)]
theorem clampD_polyTime {t : α → List (FStep W)} (ht : PolyTime t) :
    PolyTime fun x => clampD (t x) := by
  have h : PolyTime fun x =>
      if FCert.depthCap (certDepth + 1) (t x) < certDepth + 1 then t x else [] := by
    refine PolyTime.ite ?_ ht (by fun_prop)
    exact PolyTime.decide_lt (FCert.depthCap_polyTime _ ht) (by fun_prop)
  exact h.congr fun x => (clampD_eq_cap (t x)).symm

end ClampCert

/-! ## The raw clauses of the normalized CNF -/

@[blueprint "uni:icnf-norm-raw"
  (statement := /-- The raw clauses read on $m$ variables: the literals of a variable $<m$. -/)]
def normRaw (m : ℕ) (R : RawCNF) : RawCNF :=
  R.map fun C => C.filter fun l => decide (l.1 < m)

@[blueprint "uni:icnf-norm-cnf-raw"
  (statement := /-- The raw clauses of the CNF $\mathrm{normCNF}_m(R)$ are
    $\mathrm{normRaw}_m(R)$. -/)]
theorem normCNF_raw (m : ℕ) (R : RawCNF) :
    (normCNF m R).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = normRaw m R := by
  have hC : ∀ C : List (ℕ × Bool),
      (C.filterMap fun l => if h : l.1 < m then some ((⟨l.1, h⟩ : Fin m), l.2) else none).map
        (fun l => ((l.1 : ℕ), l.2)) = C.filter fun l => decide (l.1 < m) := by
    intro C
    induction C with
    | nil => rfl
    | cons l C ih =>
      by_cases h : l.1 < m
      · simp [h, ih]
      · simp [h, ih]
  simp only [normCNF, normRaw, List.map_map]
  exact List.map_congr_left fun C _ => hC C

@[blueprint "uni:icnf-num-lits-norm"
  (statement := /-- The number of literal occurrences of $\mathrm{normCNF}_m(R)$ is the number
    of occurrences of $\mathrm{normRaw}_m(R)$. -/)]
theorem numLits_normCNF (m : ℕ) (R : RawCNF) :
    (occPairs (normRaw m R)).length = (normCNF m R).numLits :=
  length_occPairs (normCNF_raw m R)

section RawCert

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:icnf-norm-raw-poly-time"
  (statement := /-- The normalization of the raw clauses is polynomial-time. -/)]
theorem normRaw_polyTime {m : α → ℕ} {R : α → RawCNF} (hm : PolyTime m) (hR : PolyTime R) :
    PolyTime fun x => normRaw (m x) (R x) := by
  unfold normRaw
  fun_prop

end RawCert

/-! ## The erasures of the target list -/

section TargetErase

variable {nU nV nE : ℕ}

@[blueprint "uni:icnf-tt-eq-map"
  (statement := /-- The erasure of the truth-table step is the truth-table step on the erased
    data. -/)]
theorem ttEq_gen_map {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W) (X : List V)
    (a b : Expr V) :
    (Cert.L.ttEq.gen X a b).map (FStep.map f) =
      Cert.L.ttEq.gen (X.map f) (a.rename f) (b.rename f) := by
  simp [Cert.L.ttEq.gen, Cert.L.ttEq.pack, FStep.map, FAxiom.map, ofAtom, FAtom.map]

@[blueprint "uni:icnf-sum-of-bit-bit-num"
  (statement := /-- The single numbering of the endpoint bits is inverted by
    $\mathrm{sumOfBit}$ to the numbered bits. -/)]
theorem sumOfBit_bitNum (b : Fin nE ⊕ Fin nE) : sumOfBit nE (bitNum nE b) = sumVal b := by
  have h : bitNum nE b = bitOfSum nE (sumVal b) := by rcases b with e | e <;> rfl
  rw [h, sumOfBit_bitOfSum]

@[blueprint "uni:icnf-bit-to-sum"
  (statement := /-- The numbered erasure of a list is the conversion by $\mathrm{sumOfBit}$ of
    its erasure by the single numbering of the endpoint bits. -/)]
theorem map_sumVal_eq_rename (t : List (FStep (Fin nE ⊕ Fin nE))) :
    t.map (FStep.map sumVal) = L.rename.gen (sumOfBit nE) (t.map (FStep.map (bitNum nE))) := by
  rw [L.rename.gen_eq, List.map_map]
  refine List.map_congr_left fun st _ => ?_
  simp only [Function.comp_apply, FStep.map_map]
  congr 1
  funext b
  exact (sumOfBit_bitNum b).symm

@[blueprint "uni:icnf-target-small"
  (statement := /-- Below the threshold the generator of \texttt{thm:network} is the truth
    table. -/)]
theorem networkTargetGen_small (N : Network (Fin nU) (Fin nV) (Fin nE)) (h : nE < netThreshold) :
    networkTargetGen N = Cert.L.ttEq.gen (enum (Fin nE ⊕ Fin nE)) N.targetExpr (.const 0) := by
  simp only [networkTargetGen, h, ↓reduceDIte]

@[blueprint "uni:icnf-target-large"
  (statement := /-- Above the threshold the generator of \texttt{thm:network} is the lifting
    generator at the computed atlas and blocks. -/)]
theorem networkTargetGen_large (N : Network (Fin nU) (Fin nV) (Fin nE))
    (h : netThreshold ≤ nE) :
    networkTargetGen N = Certified.L.networkLift.gen N (netAtlas N) (netAtlas_copies N)
      (pos_of_threshold_le h) (netBlk nE) := by
  simp only [networkTargetGen, not_lt.2 h, ↓reduceDIte]

@[blueprint "uni:icnf-map-sum-val-enum"
  (statement := /-- The numbered endpoint bits $x_0,\dots,x_{n-1},y_0,\dots,y_{n-1}$. -/)]
theorem map_sumVal_enum (n : ℕ) :
    (enum (Fin n ⊕ Fin n)).map sumVal =
      (List.range n).map Sum.inl ++ (List.range n).map Sum.inr := by
  rw [enum_sum, enum_fin, List.map_append, List.map_map, List.map_map, ← map_val_finRange,
    List.map_map, List.map_map]
  rfl

end TargetErase

/-- The erased lifting generator at the normalized CNF `(m, R)` above the threshold. -/
@[blueprint "uni:icnf-large-erased"
  (statement := /-- The erasure (by the single numbering of the endpoint bits) of the lifting
    generator of the large branch at the numbered network of $\mathrm{normCNF}_m(R)$, for
    $|\mathrm{normCNF}_m(R)|_{\mathrm{lit}}\ge M_0$. -/)]
noncomputable def largeErased (m : ℕ) (R : RawCNF)
    (h : netThreshold ≤ (normCNF m R).numLits) : List (FStep ℕ) :=
  (Certified.L.networkLift.gen (netFin (normCNF m R)) (netAtlas _) (netAtlas_copies _)
    (pos_of_threshold_le h) (netBlk _)).map (FStep.map (bitNum (normCNF m R).numLits))

@[blueprint "uni:icnf-large-erased-congr"
  (statement := /-- The erased lifting generator depends only on $(m,R)$. -/)]
theorem largeErased_congr {m m' : ℕ} {R R' : RawCNF} (hm : m = m') (hR : R = R')
    (h : netThreshold ≤ (normCNF m R).numLits) (h' : netThreshold ≤ (normCNF m' R').numLits) :
    largeErased m R h = largeErased m' R' h' := by
  subst hm hR
  rfl

/-! ## The certificate, step 2a -/

section Cert

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

/-- The numbered erasure of the clamped target list, as a function of the input. -/
@[blueprint "uni:icnf-target-n"
  (statement := /-- The numbered erasure of the clamped target list, assembled from the two
    branches: the clamped erased truth table below the threshold, the conversion of the clamped
    erased lifting generator at the substitute input $(m_L,R_L)$ above it. -/)]
noncomputable def targetN (m : ℕ) (R : RawCNF) (mL : ℕ) (RL : RawCNF)
    (hL : netThreshold ≤ (normCNF mL RL).numLits) : List (FStep (ℕ ⊕ ℕ)) :=
  if (occPairs (normRaw m R)).length < netThreshold then
    clampD ((Cert.L.ttEq.gen (enum (Fin (normCNF m R).numLits ⊕ Fin (normCNF m R).numLits))
      (netFin (normCNF m R)).targetExpr (.const 0)).map (FStep.map sumVal))
  else
    L.rename.gen (sumOfBit (occPairs (normRaw mL RL)).length) (clampD (largeErased mL RL hL))

omit [PolyTimeCertFOModel] [HasCode α] in
@[blueprint "uni:icnf-target-n-eq"
  (statement := /-- The assembled list is the numbered erasure of the clamped target list,
    whenever the substitute input agrees with the input above the threshold. -/)]
theorem map_clampD_target (m : ℕ) (R : RawCNF) (mL : ℕ) (RL : RawCNF)
    (hL : netThreshold ≤ (normCNF mL RL).numLits)
    (hmL : netThreshold ≤ (occPairs (normRaw m R)).length → mL = m)
    (hRL : netThreshold ≤ (occPairs (normRaw m R)).length → RL = R) :
    (clampD (networkTargetGen (netFin (normCNF m R)))).map (FStep.map sumVal) =
      targetN m R mL RL hL := by
  rw [clampD_map, targetN, numLits_normCNF]
  split_ifs with hs
  · rw [networkTargetGen_small _ hs]
  · have hM : netThreshold ≤ (normCNF m R).numLits := not_lt.1 hs
    have hM' : netThreshold ≤ (occPairs (normRaw m R)).length := by
      rw [numLits_normCNF]; exact hM
    obtain rfl := hmL hM'
    obtain rfl := hRL hM'
    rw [networkTargetGen_large _ hM, map_sumVal_eq_rename, L.rename.gen_eq, L.rename.gen_eq,
      ← clampD_map, numLits_normCNF]
    rfl

@[blueprint "uni:icnf-target-n-poly-time"
  (statement := /-- The assembled numbered target list is polynomial-time, given the unary
    bound of the view, the polynomial-time substitute input and the certificate of the
    erased lifting generator at it. -/)]
theorem targetN_polyTime {m : α → ℕ} {R : α → RawCNF} {mL : α → ℕ} {RL : α → RawCNF}
    (hL : ∀ x, netThreshold ≤ (normCNF (mL x) (RL x)).numLits) {N : α → ℕ}
    (hNC : ∀ x, ∀ C ∈ normRaw (m x) (R x), 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < m x, 2 ^ occCount (normRaw (m x) (R x)) i ≤ N x)
    (hm : PolyTime m) (hR : PolyTime R) (hmL : PolyTime mL) (hRL : PolyTime RL)
    (hN : PolyTime N) (hlarge : PolyTime fun x => largeErased (mL x) (RL x) (hL x)) :
    PolyTime fun x => targetN (m x) (R x) (mL x) (RL x) (hL x) := by
  have hR' : PolyTime fun x => normRaw (m x) (R x) := normRaw_polyTime hm hR
  /- The small branch: the truth-table certificate at the erased data. -/
  have hX : PolyTime fun x => (enum (Fin (normCNF (m x) (R x)).numLits ⊕
      Fin (normCNF (m x) (R x)).numLits)).map sumVal :=
    (show PolyTime fun x => (List.range (occPairs (normRaw (m x) (R x))).length).map Sum.inl ++
        (List.range (occPairs (normRaw (m x) (R x))).length).map Sum.inr by fun_prop).congr
      fun x => by rw [map_sumVal_enum, numLits_normCNF]
  have ha : PolyTime fun x =>
      ofExpr ((netFin (normCNF (m x) (R x))).targetExpr.rename sumVal) :=
    (show PolyTime fun x => FExpr.mul (phiF (m x) (normRaw (m x) (R x)).length
        (cnfNetView (N x) (m x) (normRaw (m x) (R x))))
        (wireF (occPairs (normRaw (m x) (R x))).length) by
      fun_prop).congr fun x => by
      rw [ofExpr_rename, img_targetExpr
        (netIs_cnfNetView (normCNF_raw (m x) (R x)) (hNC x) (hNV x)), numLits_normCNF,
        ← length_of_raw (normCNF_raw (m x) (R x))]
  have hb : PolyTime fun x =>
      ofExpr ((Expr.const 0 : Expr (Fin (normCNF (m x) (R x)).numLits ⊕
        Fin (normCNF (m x) (R x)).numLits)).rename sumVal) :=
    (show PolyTime fun _ : α => (FExpr.const 0 : FExpr (ℕ ⊕ ℕ)) by fun_prop).congr fun x => rfl
  have hsmall := clampD_polyTime ((L.ttEq.gen_polyTime hX ha hb).congr fun x =>
    (ttEq_gen_map sumVal _ _ _).symm)
  /- The large branch: the conversion of the clamped erased lifting generator. -/
  have hbig : PolyTime fun x => L.rename.gen (sumOfBit (occPairs (normRaw (mL x) (RL x))).length)
      (clampD (largeErased (mL x) (RL x) (hL x))) :=
    L.rename.gen_polyTime certDepth
      (θ := fun x => sumOfBit (occPairs (normRaw (mL x) (RL x))).length)
      (sumOfBit_polyTime (by fun_prop) (by fun_prop)) (clampD_polyTime hlarge)
      fun x => depth_clampD_le _
  have hc : PolyTime fun x => decide ((occPairs (normRaw (m x) (R x))).length < netThreshold) :=
    PolyTime.decide_lt (by fun_prop) (by fun_prop)
  exact (PolyTime.ite hc hsmall hbig).congr fun x => by rw [targetN]

@[blueprint "uni:icnf-cnf-of-net-fin-clamp-poly-time"
  (statement := /-- \textbf{The outer part, clamped.} The composite of
    `uni:occ-cnf-of-net-fin-poly-time` with the refutation of the constraints clamped at the
    depth $c_\ast$: polynomial-time under the hypotheses of that certificate except the depth
    bound. -/)]
theorem cnfOfNetFin_clamp_polyTime {m : α → ℕ} {F : (x : α) → CNF (m x)} {R : α → RawCNF}
    (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x) {N : α → ℕ}
    (hNC : ∀ x, ∀ C ∈ R x, 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < m x, 2 ^ occCount (R x) i ≤ N x)
    {π : (x : α) → List (FStep (Fin (F x).numLits ⊕ Fin (F x).numLits))}
    {πN : α → List (FStep (ℕ ⊕ ℕ))} (hπ : ∀ x, (π x).map (FStep.map sumVal) = πN x)
    (hm : PolyTime m) (hRp : PolyTime R) (hNp : PolyTime N) (hπp : PolyTime πN) :
    PolyTime fun x => (L.cnfOfNetwork.gen (F x) (Cert.L.renameClosed.gen (occRen (F x))
      (clampD (L.networkRefute.gen (netFin (F x)) (π x))))).map (FStep.map Fin.val) := by
  have hρ := L.networkRefute.netFin_polyTime hR hNC hNV hπ hm hRp hNp hπp
  have hρc : PolyTime fun x =>
      (clampD (L.networkRefute.gen (netFin (F x)) (π x))).map (FStep.map sumVal) :=
    (clampD_polyTime hρ).congr fun x => (clampD_map sumVal _).symm
  have hρN := L.rename.gen_polyTime certDepth (θ := fun x => occNumVal (R x))
    (occNumVal_polyTime hRp) hρc fun x => by
    rw [FCert.depth_map]; exact depth_clampD_le _
  exact L.cnfOfNetwork.gen_polyTime certDepth hR hNC hNV
    (π := fun x => Cert.L.renameClosed.gen (occRen (F x))
      (clampD (L.networkRefute.gen (netFin (F x)) (π x))))
    (fun x => occ_erase_renamed hR x _)
    (fun x => by
      rw [L.rename.gen_eq, FCert.depth_map, FCert.depth_map]; exact depth_clampD_le _)
    hm hRp hNp hρN

/-- **The certificate of the generator of `aux:certified-cnf`, step 2a.** -/
@[blueprint "uni:icnf-cnf-cert-gen-poly-time-of"
  (statement := /-- \textbf{The certificate of the generator of \texttt{aux:certified-cnf}
    from the certificate of the large branch.} Let $m(x)$, $R(x)$ be a number of variables and
    a raw CNF, $N(x)$ a unary bound with $2^{|C|}\le N(x)$ for every normalized clause and
    $2^{d_i}\le N(x)$ for every variable $i<m(x)$, and $(m_L(x),R_L(x))$ a substitute input
    with $|\mathrm{normCNF}_{m_L}(R_L)|_{\mathrm{lit}}\ge M_0$ that equals $(m(x),R(x))$
    whenever $|\mathrm{normCNF}_m(R)|_{\mathrm{lit}}\ge M_0$. If $m,R,N,m_L,R_L$ and the
    erased lifting generator at $(m_L,R_L)$ are polynomial-time, then so is
    $x\mapsto$ the erasure of $\mathrm{cnfCertGen}(\mathrm{normCNF}_{m(x)}(R(x)))$. -/)]
theorem cnfCertGen_polyTime_of {m : α → ℕ} {R : α → RawCNF} {N : α → ℕ}
    (hNC : ∀ x, ∀ C ∈ normRaw (m x) (R x), 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < m x, 2 ^ occCount (normRaw (m x) (R x)) i ≤ N x)
    {mL : α → ℕ} {RL : α → RawCNF}
    (hL : ∀ x, netThreshold ≤ (normCNF (mL x) (RL x)).numLits)
    (hmL : ∀ x, netThreshold ≤ (occPairs (normRaw (m x) (R x))).length → mL x = m x)
    (hRL : ∀ x, netThreshold ≤ (occPairs (normRaw (m x) (R x))).length → RL x = R x)
    (hm : PolyTime m) (hR : PolyTime R) (hN : PolyTime N) (hmLp : PolyTime mL)
    (hRLp : PolyTime RL)
    (hlarge : PolyTime fun x => (Certified.L.networkLift.gen (netFin (normCNF (mL x) (RL x)))
      (netAtlas _) (netAtlas_copies _) (pos_of_threshold_le (hL x)) (netBlk _)).map
        (FStep.map (bitNum (normCNF (mL x) (RL x)).numLits))) :
    PolyTime fun x => (cnfCertGen (normCNF (m x) (R x))).map (FStep.map Fin.val) := by
  have hR' : PolyTime fun x => normRaw (m x) (R x) := normRaw_polyTime hm hR
  /- Step 1: the numbered erasure of the clamped target list. -/
  have hT := targetN_polyTime hL hNC hNV hm hR hmLp hRLp hN hlarge
  /- Step 2: the outer part at the clamped target list. -/
  have h := cnfOfNetFin_clamp_polyTime (F := fun x => normCNF (m x) (R x))
    (fun x => normCNF_raw (m x) (R x)) hNC hNV
    (π := fun x => clampD (networkTargetGen (netFin (normCNF (m x) (R x)))))
    (fun x => map_clampD_target (m x) (R x) (mL x) (RL x) (hL x) (hmL x) (hRL x)) hm hR' hN hT
  unfold cnfCertGen
  exact h

/-- **Step 2a at the inputs of the pipeline**, the large branch at a substitute input. -/
@[blueprint "uni:icnf-cnf-cert-gen-poly-time-input"
  (statement := /-- The certificate of step 2a on the inputs $((m,R),\mathit{pad})$ of the
    pipeline: the large branch is read at a substitute input $x_L(x)$ above the threshold that
    is $x$ itself whenever $|\mathrm{normCNF}_m(R)|_{\mathrm{lit}}\ge M_0$. -/)]
theorem cnfCertGen_polyTime_of_input {N : (ℕ × RawCNF) × List Unit → ℕ}
    (hNC : ∀ x, ∀ C ∈ normRaw x.1.1 x.1.2, 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < x.1.1, 2 ^ occCount (normRaw x.1.1 x.1.2) i ≤ N x)
    {xL : (ℕ × RawCNF) × List Unit → (ℕ × RawCNF) × List Unit}
    (hL : ∀ x, netThreshold ≤ (normCNF (xL x).1.1 (xL x).1.2).numLits)
    (hxL : ∀ x, netThreshold ≤ (occPairs (normRaw x.1.1 x.1.2)).length → xL x = x)
    (hN : PolyTime N) (hxLp : PolyTime xL)
    (hlarge : PolyTime fun x => (Certified.L.networkLift.gen
      (netFin (normCNF (xL x).1.1 (xL x).1.2)) (netAtlas _) (netAtlas_copies _)
      (pos_of_threshold_le (hL x)) (netBlk _)).map
        (FStep.map (bitNum (normCNF (xL x).1.1 (xL x).1.2).numLits))) :
    PolyTime fun x : (ℕ × RawCNF) × List Unit =>
      (cnfCertGen (normCNF x.1.1 x.1.2)).map (FStep.map Fin.val) :=
  cnfCertGen_polyTime_of (m := fun x => x.1.1) (R := fun x => x.1.2) hNC hNV
    (mL := fun x => (xL x).1.1) (RL := fun x => (xL x).1.2) hL
    (fun x h => by rw [hxL x h]) (fun x h => by rw [hxL x h])
    (by fun_prop) (by fun_prop) hN (by fun_prop) (by fun_prop) hlarge

omit [PolyTimeCertFOModel] [HasCode α] in
@[blueprint "uni:icnf-le-num-lits-subst"
  (statement := /-- The substitute input (the input above the threshold, a fixed raw CNF with
    at least $M_0$ literal occurrences below it) is above the threshold. -/)]
theorem le_numLits_subst {m₀ : ℕ} {R₀ : RawCNF} (h₀ : netThreshold ≤ (normCNF m₀ R₀).numLits)
    (m : ℕ) (R : RawCNF) :
    netThreshold ≤ (normCNF (if (occPairs (normRaw m R)).length < netThreshold then m₀ else m)
      (if (occPairs (normRaw m R)).length < netThreshold then R₀ else R)).numLits := by
  by_cases h : (occPairs (normRaw m R)).length < netThreshold
  · rw [ite_eq_left h, ite_eq_left h]
    exact h₀
  · rw [ite_eq_right h, ite_eq_right h, ← numLits_normCNF]
    exact not_lt.1 h

/-- **Step 2a with the fixed substitute input (design choice D2).** -/
@[blueprint "uni:icnf-cnf-cert-gen-poly-time-fixed"
  (statement := /-- The certificate of step 2a with the substitute input
    $(m_L,R_L)=(m,R)$ above the threshold and a fixed raw CNF $(m_0,R_0)$ with at least $M_0$
    literal occurrences below it. -/)]
theorem cnfCertGen_polyTime_of_fixed {m : α → ℕ} {R : α → RawCNF} {N : α → ℕ}
    (hNC : ∀ x, ∀ C ∈ normRaw (m x) (R x), 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < m x, 2 ^ occCount (normRaw (m x) (R x)) i ≤ N x)
    (m₀ : ℕ) (R₀ : RawCNF) (h₀ : netThreshold ≤ (normCNF m₀ R₀).numLits)
    (hm : PolyTime m) (hR : PolyTime R) (hN : PolyTime N)
    (hlarge : PolyTime fun x =>
      largeErased
        (if (occPairs (normRaw (m x) (R x))).length < netThreshold then m₀ else m x)
        (if (occPairs (normRaw (m x) (R x))).length < netThreshold then R₀ else R x)
        (le_numLits_subst h₀ (m x) (R x))) :
    PolyTime fun x => (cnfCertGen (normCNF (m x) (R x))).map (FStep.map Fin.val) := by
  have hR' : PolyTime fun x => normRaw (m x) (R x) := normRaw_polyTime hm hR
  have hc : PolyTime fun x => decide ((occPairs (normRaw (m x) (R x))).length < netThreshold) :=
    PolyTime.decide_lt (by fun_prop) (by fun_prop)
  exact cnfCertGen_polyTime_of hNC hNV (mL := fun x =>
      if (occPairs (normRaw (m x) (R x))).length < netThreshold then m₀ else m x)
    (RL := fun x => if (occPairs (normRaw (m x) (R x))).length < netThreshold then R₀ else R x)
    (fun x => le_numLits_subst h₀ (m x) (R x))
    (fun x h => ite_eq_right (not_lt.2 h)) (fun x h => ite_eq_right (not_lt.2 h))
    hm hR hN (PolyTime.ite hc (by fun_prop) hm) (PolyTime.ite hc (by fun_prop) hR) hlarge

end Cert

end Certified

end TC0SubExp
