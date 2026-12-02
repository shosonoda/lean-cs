import TC0SubExp.Uniform.Cert.OccNet

/-!
# Certificates of the numbered network of a CNF (stage U5, part G-occ)

The first-order data of `Uniform/Cert/OccNet.lean` are polynomial-time functions of the raw CNF
`R` (the clauses with the variables as numbers) and of a unary bound `N` on the numbers of
entries of the tables: the list of the occurrences `occPairs`, the conversions between the
erasures (`occOfNum`, `occNumVal`, `occNum`, `bitOfSum`, `sumOfBit`) and the view
`cnfNetView N m R` of the numbered network.

* `L.networkRefute.netFin_polyTime`: `L.networkRefute.gen_polyTime` on `netFin (F x)` with the
  view `cnfNetView`, its `NetIs` discharged by `netIs_cnfNetView`.
* `L.cnfOfNetFin.gen_polyTime`: **the composite certificate** of the network level on the raw
  CNF: the passage to the CNF (`L.cnfOfNetwork.gen_polyTime`) applied to the renamed output of
  the refutation of the constraints of the numbered network, polynomial-time in the number of
  variables, the raw CNF, the unary bound and the erased given list of the stage above.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:occ-pairs-poly-time"
  (statement := /-- The list of the occurrences of a raw CNF is polynomial-time. -/)]
theorem occPairs_polyTime {R : α → List (List (ℕ × Bool))} (hR : PolyTime R) :
    PolyTime fun x => occPairs (R x) := by
  unfold occPairs
  fun_prop

@[fun_prop, blueprint "uni:occ-of-num-poly-time"
  (statement := /-- The occurrence with a given number is polynomial-time in the raw CNF and the
    number. -/)]
theorem occOfNum_polyTime {R : α → List (List (ℕ × Bool))} {k : α → ℕ}
    (hR : PolyTime R) (hk : PolyTime k) : PolyTime fun x => occOfNum (R x) (k x) := by
  unfold occOfNum
  fun_prop

@[blueprint "uni:occ-num-val-poly-time"
  (statement := /-- The conversion of the numbered endpoint bits to the occurrence codes is
    polynomial-time in the raw CNF and the bit. -/)]
theorem occNumVal_polyTime {R : α → List (List (ℕ × Bool))} (hR : PolyTime R) :
    PolyTime fun q : α × (ℕ ⊕ ℕ) => occNumVal (R q.1) q.2 :=
  PolyTime.sumSplit (F := fun x b => occNumVal (R x) b)
    (by simp only [occNumVal, Sum.map_inl]; fun_prop)
    (by simp only [occNumVal, Sum.map_inr]; fun_prop)

@[fun_prop, blueprint "uni:occ-num-poly-time"
  (statement := /-- The number of an occurrence is polynomial-time in the raw CNF and the pair. -/)]
theorem occNum_polyTime {R : α → List (List (ℕ × Bool))} {q : α → ℕ × ℕ}
    (hR : PolyTime R) (hq : PolyTime q) : PolyTime fun x => occNum (R x) (q x) := by
  unfold occNum
  exact idxOf_polyTime hq (by fun_prop)

@[fun_prop, blueprint "uni:occ-bit-of-sum-poly-time"
  (statement := /-- The single numbering of the endpoint bits is polynomial-time. -/)]
theorem bitOfSum_polyTime {nE : α → ℕ} {b : α → ℕ ⊕ ℕ} (hn : PolyTime nE)
    (hb : PolyTime b) : PolyTime fun x => bitOfSum (nE x) (b x) := by
  have h : PolyTime fun q : α × (ℕ ⊕ ℕ) => bitOfSum (nE q.1) q.2 :=
    PolyTime.sumSplit (F := fun x b => bitOfSum (nE x) b)
      (by simp only [bitOfSum, Sum.elim_inl, id]; fun_prop)
      (by simp only [bitOfSum, Sum.elim_inr]; fun_prop)
  exact h.comp (by fun_prop : PolyTime fun x => (x, b x))

@[fun_prop, blueprint "uni:occ-sum-of-bit-poly-time"
  (statement := /-- The endpoint bit with a given number is polynomial-time. -/)]
theorem sumOfBit_polyTime {nE k : α → ℕ} (hn : PolyTime nE) (hk : PolyTime k) :
    PolyTime fun x => sumOfBit (nE x) (k x) := by
  unfold sumOfBit
  fun_prop

@[fun_prop, blueprint "uni:occ-cnf-src-poly-time"
  (statement := /-- The sources of the wires of the numbered network are polynomial-time in the
    raw CNF. -/)]
theorem cnfSrcN_polyTime {R : α → List (List (ℕ × Bool))} (hR : PolyTime R) :
    PolyTime fun x => cnfSrcN (R x) := by
  unfold cnfSrcN
  fun_prop

@[fun_prop, blueprint "uni:occ-cnf-tgt-poly-time"
  (statement := /-- The targets of the wires of the numbered network are polynomial-time in the
    raw CNF. -/)]
theorem cnfTgtN_polyTime {R : α → List (List (ℕ × Bool))} (hR : PolyTime R) :
    PolyTime fun x => cnfTgtN (R x) := by
  unfold cnfTgtN
  fun_prop

@[fun_prop, blueprint "uni:occ-cnf-net-view-poly-time"
  (statement := /-- The view of the numbered network of a raw CNF is polynomial-time in the
    unary bound, the number of variables and the raw CNF. -/)]
theorem cnfNetView_polyTime {N m : α → ℕ} {R : α → List (List (ℕ × Bool))} (hN : PolyTime N)
    (hm : PolyTime m) (hR : PolyTime R) : PolyTime fun x => cnfNetView (N x) (m x) (R x) := by
  unfold cnfNetView
  fun_prop

end Certs

section Composite

variable [PolyTimeCertFOModel] {α : Type} [HasCode α] {m : α → ℕ} {F : (x : α) → CNF (m x)}
  {R : α → List (List (ℕ × Bool))}

@[blueprint "uni:occ-network-refute-net-fin-poly-time"
  (statement := /-- \textbf{The refutation of the constraints of the numbered network of a CNF,
    certified.} For CNFs $F(x)$ on $m(x)$ variables with raw clauses $R(x)$, a unary bound
    $N(x)$ with $2^{|C|}\le N(x)$ for every clause and $2^{d_i}\le N(x)$ for every variable,
    and lists $\pi(x)$ over the numbered endpoint bits with erasures $\pi_N(x)$: if
    $m,R,N,\pi_N$ are polynomial-time, so is the erasure of the generator of the refutation of
    the constraints of the numbered network of $F(x)$ from $\pi(x)$. -/)]
theorem L.networkRefute.netFin_polyTime
    (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x) {N : α → ℕ}
    (hNC : ∀ x, ∀ C ∈ R x, 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < m x, 2 ^ occCount (R x) i ≤ N x)
    {π : (x : α) → List (FStep (Fin (F x).numLits ⊕ Fin (F x).numLits))}
    {πN : α → List (FStep (ℕ ⊕ ℕ))} (hπ : ∀ x, (π x).map (FStep.map sumVal) = πN x)
    (hm : PolyTime m) (hRp : PolyTime R) (hNp : PolyTime N) (hπp : PolyTime πN) :
    PolyTime fun x => (L.networkRefute.gen (netFin (F x)) (π x)).map (FStep.map sumVal) :=
  L.networkRefute.gen_polyTime (nU := m) (nV := fun x => (F x).length)
    (nE := fun x => (F x).numLits) (fun x => netFin (F x))
    (w := fun x => cnfNetView (N x) (m x) (R x))
    (fun x => netIs_cnfNetView (hR x) (hNC x) (hNV x)) hπ hm
    ((show PolyTime fun x => (R x).length by fun_prop).congr fun x =>
      (length_of_raw (hR x)).symm)
    ((show PolyTime fun x => (occPairs (R x)).length by fun_prop).congr fun x =>
      length_occPairs (hR x))
    (by fun_prop) hπp

omit [PolyTimeCertFOModel] [HasCode α] in
@[blueprint "uni:occ-erase-renamed"
  (statement := /-- The occurrence-code erasure of the renamed list $\rho^{\#o\mapsto o}$ is
    the conversion $\mathrm{occNumVal}_R$ of the numbered erasure of $\rho$. -/)]
theorem occ_erase_renamed (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x)
    (x : α) (ρ : List (FStep (Fin (F x).numLits ⊕ Fin (F x).numLits))) :
    (Cert.L.renameClosed.gen (occRen (F x)) ρ).map (FStep.map (occVal (F x))) =
      L.rename.gen (occNumVal (R x)) (ρ.map (FStep.map sumVal)) := by
  rw [Cert.L.renameClosed.gen, L.rename.gen_eq, L.rename.gen_eq, List.map_map, List.map_map]
  refine List.map_congr_left fun st _ => ?_
  simp only [Function.comp_apply, FStep.map_map, occVal_comp_occRen (hR x)]

@[blueprint "uni:occ-cnf-of-net-fin-gen-poly-time"
  (statement := /-- \textbf{The composite certificate of the network level on the raw CNF.}
    For every constant $k$: let $F(x)$ be CNFs on $m(x)$ variables with raw clauses $R(x)$,
    $N(x)$ a unary bound with $2^{|C|}\le N(x)$ for every clause $C$ and $2^{d_i}\le N(x)$ for
    every variable $i$, and $\pi(x)$ lists over the numbered endpoint bits (the output of the
    stage above, of $\Rightarrow[\![P]\!]=\underline0$) with erasures $\pi_N(x)$, such that the
    refutation of the constraints of the numbered network from $\pi(x)$ has operation depth at
    most $k$. If $m,R,N,\pi_N$ are polynomial-time, then the erasure of the composite generator
    (refutation of the constraints, renaming to the occurrences, passage to the CNF) is
    polynomial-time. -/)]
theorem L.cnfOfNetFin.gen_polyTime (k : ℕ)
    (hR : ∀ x, (F x).map (fun C => C.map fun l => ((l.1 : ℕ), l.2)) = R x) {N : α → ℕ}
    (hNC : ∀ x, ∀ C ∈ R x, 2 ^ C.length ≤ N x)
    (hNV : ∀ x, ∀ i < m x, 2 ^ occCount (R x) i ≤ N x)
    {π : (x : α) → List (FStep (Fin (F x).numLits ⊕ Fin (F x).numLits))}
    {πN : α → List (FStep (ℕ ⊕ ℕ))} (hπ : ∀ x, (π x).map (FStep.map sumVal) = πN x)
    (hk : ∀ x, FCert.depth (L.networkRefute.gen (netFin (F x)) (π x)) ≤ k)
    (hm : PolyTime m) (hRp : PolyTime R) (hNp : PolyTime N) (hπp : PolyTime πN) :
    PolyTime fun x => (L.cnfOfNetFin.gen (F x) (π x)).map (FStep.map Fin.val) := by
  have hρ := L.networkRefute.netFin_polyTime hR hNC hNV hπ hm hRp hNp hπp
  have hρN : PolyTime fun x => L.rename.gen (occNumVal (R x))
      ((L.networkRefute.gen (netFin (F x)) (π x)).map (FStep.map sumVal)) :=
    L.rename.gen_polyTime k (occNumVal_polyTime hRp) hρ fun x => by
      rw [FCert.depth_map]; exact hk x
  exact L.cnfOfNetwork.gen_polyTime k hR hNC hNV
    (π := fun x => Cert.L.renameClosed.gen (occRen (F x))
      (L.networkRefute.gen (netFin (F x)) (π x)))
    (fun x => occ_erase_renamed hR x _)
    (fun x => by rw [L.rename.gen_eq, FCert.depth_map, FCert.depth_map]; exact hk x)
    hm hRp hNp hρN

end Composite

end Certified

end TC0SubExp
