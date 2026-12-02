import TC0SubExp.Uniform.Cert.TerminalLeafB2

/-!
# The terminal expansion, the sum over the indices, with its list named (stage U5, part MT2)

`Certified.terminal_core` (`Certified/TerminalSum.lean`) with the list of flat first-order steps
named.

* **One leaf, list form** (`L.leafT`): the leaf of an index is decided on the data: if no orbit
  has an empty list of records, the terminal representation of `TerminalLeafB2.lean` followed by
  the reindexing to the terms of the tuple of length one (`sumPerm₀`); otherwise the leaf is
  `∑()`. For the second case the library uses `leaf_zero`, whose zero table is a constant
  table (`tab_const₀`); the list form takes the first orbit without records (`idxOf 0` in the
  list of the numbers of records) and proves its table zero by one truth table (`tt_eq₀`): the
  zero factor needs no table function as data. The rest of the derivation of `leaf_zero` is
  unchanged.
* **The sum** (`L.terminalList`): the orbit-labelled decomposition multiplied by `Φ`, scalar
  distributivity twice, one leaf per index (positions `i < M`), and the permutation from the
  indices to the tuples of length one.
* **The statement on explicit lists.** `flatExpr` and the representations mention the
  enumerations of the tuples, of the global index set and of the records: the twin is stated for
  explicit enumerations, and the library's `terminal_core` is recovered at the instances.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

universe u v w u₁ u₂ u₃

/-! ### A leaf without records, list form (one truth table for the zero factor) -/

/-- The cost of a leaf without records at the budget `W` (zero factor by a truth table). -/
@[blueprint "uni:mt2-leaf-z-cost"
  (statement := /-- The cost of the derivation of a leaf without records at the budget $W$,
    with the zero factor proved by a truth table. -/)]
def leafZCost (W : ℕ) : ℕ :=
  13 * (13 * (13 * (4 * W + 4 + 13 * (13 * (4 * W + 4 + (10 ^ 9 * (W + 4) ^ 2 +
    10 ^ 7 * (W * (W + 2)))) + 4010 * (W + 1))) + 4010 * (W + 1)) + (2 * W + 4))

@[blueprint "uni:mt2-leaf-z-cost-poly"
  (statement := /-- The cost of a leaf without records is polynomially bounded. -/)]
theorem leafZCost_polyBdd : Order.PolyBdd leafZCost := by
  unfold leafZCost
  polyBdd_tac

section LeafZ

variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
@[blueprint "uni:mt2-split-getd"
  (statement := /-- For $j<|l|$: $l=l_{<j},l_j,l_{>j}$. -/)]
theorem split_getD {β : Type*} (l : List β) {j : ℕ} (hj : j < l.length) (dd : β) :
    l.take j ++ l.getD j dd :: l.drop (j + 1) = l := by
  conv_rhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  rw [List.getD_eq_getElem _ _ hj]

namespace L

/-- A leaf without records in list form, the zero factor by a truth table. -/
@[blueprint "uni:mt2-leaf-z-pack"
  (statement := /-- The pack of a leaf without records, list form: if the factor $A_{j_0}$ of
    $\prod\mathbf A$ is zero everywhere (on its variables $X$, $2^{|X|}\le W$), the factors have
    depth $0$, $\mathrm{od}(\Phi)\le1$, $|g|\le1$, $c\ge5$ and $|\Phi|+|\prod\mathbf A|+16\le W$,
    a list realizing $\Rightarrow\Phi\cdot(\underline g\cdot\prod\mathbf A)=\sum()$. -/)]
def leafZ.pack (Φ : Expr V) (g : ℤ) (As : List (Expr V)) (X : List V) (j₀ : ℕ) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, 5 ≤ c → j₀ < As.length →
      (∀ σ : V → Bool, (As.getD j₀ (const 0)).eval σ = 0) → (As.getD j₀ (const 0)).vars ⊆ X →
      2 ^ X.length ≤ W → Φ.opDepth ≤ 1 → (∀ e ∈ As, e.opDepth = 0) → g.natAbs ≤ 1 →
      Φ.size + (prod As).size + 16 ≤ W →
      LRealizes ρ H c (leafZCost W)
        ([] ⟹ᶜ [.eq (mul Φ (mul (const g) (prod As))) (sum [])])} :=
  ⟨_, fun {H c W} hc hj hz hv hX dΦ hd hg hW => by
    have hsp := split_getD As hj (const 0)
    have hω : (As.getD j₀ (const 0)).size ≤ sizeList As :=
      size_le_sizeList (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
    have hε : (const g : Expr V).size ≤ 3 := Atlas.Atlas.size_const_le hg
    have h0s : (const 0 : Expr V).size = 2 := by simp [Expr.size]
    have dL : opDepthList As ≤ 0 := opDepthList_le_iff.2 fun e he => (hd e he).le
    simp only [Expr.size] at hW
    have z1 := LRealizes.tt_eq₀ (H := H) (c := c) X (As.getD j₀ (const 0)) (const 0) (W := W) hX
      (by rw [h0s]; omega) hv (by simp [Expr.vars]) (fun σ => by rw [hz σ]; rfl)
      (by
        have := hd (As.getD j₀ (const 0))
          (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
        simp only [Expr.opDepth]
        omega)
    have z2 := Cert.LRealizes.prod_eq_zero₀ (H := H) (c := c) (As.take j₀) (As.drop (j₀ + 1)) z1
      (W := W) (by rw [hsp]; omega) (by rw [hsp]) (by omega)
    rw [hsp] at z2
    have z3 := LRealizes.mul_left₀ (const g) (W := W) (by omega) z2
      (by simp only [Expr.opDepth]; omega)
    have z4 := LRealizes.mul_zero₀ (H := H) (c := c) (const g : Expr V) (W := W) (by omega)
      (by simp only [Expr.opDepth]; omega)
    have z5 := LRealizes.mul_left₀ Φ (W := W) (by omega) (z3.eq_trans₀ z4)
      (by simp only [Expr.opDepth]; omega)
    have z6 := LRealizes.mul_zero₀ (H := H) (c := c) Φ (W := W) (by omega) (by omega)
    have z7 := LRealizes.closed_eq₀ (H := H) (c := c) (const 0 : Expr V) (sum [])
      (W := W) (by simp only [Expr.size, sizeList] at h0s ⊢; omega) rfl rfl
      (fun σ => by simp [Expr.eval, Expr.evalList])
      (by simp only [Expr.opDepth, opDepthList]; omega)
    exact ((z5.eq_trans₀ z6).eq_trans₀ z7).mono_cost (le_of_eq (by unfold leafZCost; ring))⟩

/-- The generator of a leaf without records, list form (zero factor by a truth table). -/
@[blueprint "uni:mt2-leaf-z-gen"
  (statement := /-- The generator of a leaf without records, list form. -/)]
def leafZ.gen (Φ : Expr V) (g : ℤ) (As : List (Expr V)) (X : List V) (j₀ : ℕ) :
    List (FStep V) :=
  (leafZ.pack Φ g As X j₀).1

end L

end LeafZ

/-! ### One leaf, list form -/

@[blueprint "uni:mt2-choices-nil-of-mem"
  (statement := /-- If one of the lists is empty there is no choice sequence. -/)]
theorem choices_eq_nil_of_nil_mem {β : Type*} :
    ∀ {Ls : List (List β)}, [] ∈ Ls → choices Ls = []
  | [], h => absurd h List.not_mem_nil
  | A :: Ls, h => by
    rw [choices_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [choices_eq_nil_of_nil_mem h]
      rfl

/-- The cost of one leaf at the bound `K`. -/
@[blueprint "uni:mt2-leaf-t-cost"
  (statement := /-- The cost of one leaf at the bound $K$: the larger of the two cases is at most
    the sum of the cost of a leaf with records followed by the reindexing, and of the cost of a
    leaf without records. -/)]
def leafTCost (K : ℕ) : ℕ :=
  13 * (leafCost K + 600 * (K + 1) ^ 2 * (K + 4)) + leafZCost K

@[blueprint "uni:mt2-leaf-t-cost-poly"
  (statement := /-- The cost of one leaf is polynomially bounded. -/)]
theorem leafTCost_polyBdd : Order.PolyBdd leafTCost := by
  unfold leafTCost leafCost leafZCost coeffCost blockCost recSplitCost phiCost
  polyBdd_tac

section LeafT

variable {V : Type u} [DecidableEq V]

/-- The terms of the terminal representation of a leaf, list form. -/
@[blueprint "uni:mt2-leaf-terms-l"
  (statement := /-- The terms $\underline{g\prod_j\varepsilon_{j,r_{i,j}}}\cdot\prod_gT_{i,g}$
    of the terminal representation of a leaf, list form. -/)]
def leafTermsL (g : ℤ) (n Lb : ℕ) (sgs : List (List ℤ)) (ks : List (List ℕ))
    (Tbs : List (List (Expr V))) : List (Expr V) :=
  (List.range ks.length).map fun i =>
    mul (const (g * signL n sgs (ks.getD i []))) (tabsL Lb (Tbs.getD i []))

namespace L

/-- One leaf, list form: the terminal representation and the reindexing if no orbit has an
empty list of records, the zero leaf otherwise. -/
@[blueprint "uni:mt2-leaf-t-pack"
  (statement := /-- The pack of one leaf, list form. If no orbit has an empty list of records:
    the terminal representation followed by a permutation of its terms onto the list $\mathbf t$
    (the terms of the tuple of length one); otherwise the zero leaf at the first orbit without
    records. Under the hypotheses of the two cases (the nonemptiness excepted), a list realizing
    $\mathsf{Cert}[c,\mathrm{cost}(K)]\vdash\ \Rightarrow\prod\mathbf p\cdot(\underline g\cdot
    \prod\mathbf A)=\sum\mathbf t$. -/)]
def leafT.pack (ps : List (Expr V)) (bs : List (List (Expr V))) (Xb : List (List V)) (gsg : ℤ)
    (As : List (Expr V)) (Xs : List (List V)) (sgs : List (List ℤ))
    (Hs : List (List (List (Expr V)))) (Lb : ℕ) (ks : List (List ℕ))
    (Tbs : List (List (Expr V))) (trs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c B : ℕ}, 8 ≤ c → 1 ≤ B →
      gsg.natAbs ≤ 1 → As.length = Hs.length →
      (∀ j < Hs.length, ∀ k < (Hs.getD j []).length, (hAt Hs j k).length = Lb ∧
        (sgAt sgs j k).natAbs ≤ 1 ∧
        ∀ e ∈ hAt Hs j k, e.opDepth = 0 ∧ e.size ≤ B ∧ e.vars ⊆ Xs.getD j []) →
      (∀ j < Hs.length, (As.getD j (const 0)).opDepth = 0 ∧ (As.getD j (const 0)).size ≤ B ∧
        (As.getD j (const 0)).vars ⊆ Xs.getD j [] ∧ 2 ^ (Xs.getD j []).length ≤ B) →
      (∀ j < Hs.length, ∀ σ : V → Bool,
        (As.getD j (const 0)).eval σ = (sum ((facL sgs Hs).getD j [])).eval σ) →
      (∀ i < ks.length, ∀ j < Hs.length, (ks.getD i []).getD j 0 < (Hs.getD j []).length) →
      ((choices (facL sgs Hs)).map prod).Perm
        ((List.range ks.length).map fun i => recTermL Hs.length sgs Hs (ks.getD i [])) →
      Hs.length ≤ B → ((∀ j < Hs.length, Hs.getD j [] ≠ []) → Lb ≤ B ∧ ks.length ≤ B) →
      bs.length = Lb →
      ps.Perm ((List.range bs.length).flatMap fun g => bs.getD g []) →
      (∀ e ∈ ps, e.opDepth = 0) → sizeList ps + 1 ≤ B →
      (∀ j < Hs.length, ∀ k < (Hs.getD j []).length, ∀ g < Lb,
        ((hAt Hs j k).getD g (const 0)).vars ⊆ Xb.getD g []) →
      ((∀ j < Hs.length, Hs.getD j [] ≠ []) →
        ∀ g < Lb, 2 ^ (Xb.getD g []).length ≤ B ∧ (prod (bs.getD g [])).vars ⊆ Xb.getD g []) →
      (∀ i < ks.length, ∀ g < Lb, ((Tbs.getD i []).getD g (const 0)).opDepth = 0 ∧
        ((Tbs.getD i []).getD g (const 0)).size ≤ B ∧
        ((Tbs.getD i []).getD g (const 0)).vars ⊆ Xb.getD g []) →
      (∀ i < ks.length, ∀ g < Lb, ∀ σ : V → Bool, (mul (prod (bs.getD g []))
        (prod ((hwIL Hs.length Lb Hs (ks.getD i [])).getD g []))).eval σ =
          ((Tbs.getD i []).getD g (const 0)).eval σ) →
      (leafTermsL gsg Hs.length Lb sgs ks Tbs).Perm trs →
      sizeList (leafTermsL gsg Hs.length Lb sgs ks Tbs) ≤ B →
      (∀ j < Hs.length, Hs.getD j [] = [] → ∀ σ : V → Bool, (As.getD j (const 0)).eval σ = 0) →
      (prod ps).size + (prod As).size + 16 ≤ B →
      LRealizes ρ H c (leafTCost B)
        ([] ⟹ᶜ [.eq (mul (prod ps) (mul (const gsg) (prod As))) (sum trs)])} :=
  ⟨if (Hs.map List.length).idxOf 0 = Hs.length then
      L.eqTrans₀.gen (mul (prod ps) (mul (const gsg) (prod As)))
        (sum (leafTermsL gsg Hs.length Lb sgs ks Tbs)) (sum trs)
        (L.leafList.gen ps bs Xb gsg As Xs sgs Hs Lb ks Tbs)
        (L.sumPerm₀.gen (leafTermsL gsg Hs.length Lb sgs ks Tbs) trs)
    else L.leafZ.gen (prod ps) gsg As (Xs.getD ((Hs.map List.length).idxOf 0) [])
      ((Hs.map List.length).idxOf 0),
    fun {H c B} hc hB hg hAn hH hA hval hks hperm hn hLm hbL hpp hdps hps hXh hXb hTb hval2
      hre hsz hz hsz2 => by
    have dps0 : opDepthList ps ≤ 0 := opDepthList_le_iff.2 fun e he => (hdps e he).le
    split_ifs with h0
    · /- no orbit without records -/
      have hne : ∀ j < Hs.length, Hs.getD j [] ≠ [] := fun j hj he => by
        have hmem : 0 ∈ Hs.map List.length := List.mem_map.2 ⟨Hs.getD j [],
          by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _, by rw [he]; rfl⟩
        have := List.idxOf_lt_length_iff.2 hmem
        rw [h0, List.length_map] at this
        exact lt_irrefl _ this
      have e1 : LRealizes (L.leafList.gen ps bs Xb gsg As Xs sgs Hs Lb ks Tbs) H c (leafCost B)
          ([] ⟹ᶜ [.eq (mul (prod ps) (mul (const gsg) (prod As)))
            (sum (leafTermsL gsg Hs.length Lb sgs ks Tbs))]) :=
        (L.leafList.pack ps bs Xb gsg As Xs sgs Hs Lb ks Tbs).2 hc hB hg hAn hne hH hA hval hks
          hperm hn (hLm hne).1 (hLm hne).2 hbL hpp hdps hps hXh (hXb hne) hTb hval2
      have dT : opDepthList (leafTermsL gsg Hs.length Lb sgs ks Tbs) ≤ 2 :=
        opDepthList_map_le _ _ fun i hi => by
          have : opDepthList ((List.range Lb).map fun g => (Tbs.getD i []).getD g (const 0))
              ≤ 0 := opDepthList_map_le _ _ fun g hg =>
            (hTb i (List.mem_range.1 hi) g (List.mem_range.1 hg)).1.le
          simp only [tabsL, Expr.opDepth]
          omega
      have e2 := LRealizes.sum_perm₀ (H := H) (c := c) hre (W := B) hsz (by omega)
      refine (e1.eq_trans₀ e2).mono_cost ?_
      unfold leafTCost
      omega
    · /- the zero leaf -/
      have hmem : 0 ∈ Hs.map List.length := by
        by_contra hn0
        exact h0 (by rw [List.idxOf_eq_length hn0, List.length_map])
      have hj := List.idxOf_lt_length_iff.2 hmem
      rw [List.length_map] at hj
      have hz0 : Hs.getD ((Hs.map List.length).idxOf 0) [] = [] := by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)
        rw [List.getElem_map] at h1
        rw [List.getD_eq_getElem _ _ hj]
        exact List.eq_nil_of_length_eq_zero h1
      have hch : choices (facL sgs Hs) = [] := choices_eq_nil_of_nil_mem
        (List.mem_map.2 ⟨(Hs.map List.length).idxOf 0, List.mem_range.2 hj, by
          rw [hz0]; rfl⟩)
      have hks0 : ks.length = 0 := by
        have := hperm.length_eq
        rw [hch] at this
        simpa using this.symm
      have htrs : trs = [] := by
        have := hre.length_eq
        rw [leafTermsL, hks0] at this
        exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
      rw [htrs]
      obtain ⟨a1, -, a3, a4⟩ := hA _ hj
      exact (L.leafZ.pack (prod ps) gsg As (Xs.getD ((Hs.map List.length).idxOf 0) [])
        ((Hs.map List.length).idxOf 0)).2 (H := H) (c := c) (W := B) (by omega) (by omega)
          (hz _ hj hz0) a3 a4 (by simp only [Expr.opDepth]; omega)
          (fun e he => by
            have hmA := map_range_getD As (const 0) id hAn
            simp only [id, List.map_id] at hmA
            rw [← hmA] at he
            obtain ⟨j, hj', rfl⟩ := List.mem_map.1 he
            exact (hA j (List.mem_range.1 hj')).1) hg hsz2
        |>.mono_cost (by unfold leafTCost; omega)⟩

/-- The generator of one leaf, list form. -/
@[blueprint "uni:mt2-leaf-t-gen"
  (statement := /-- The generator of one leaf, list form. -/)]
def leafT.gen (ps : List (Expr V)) (bs : List (List (Expr V))) (Xb : List (List V)) (gsg : ℤ)
    (As : List (Expr V)) (Xs : List (List V)) (sgs : List (List ℤ))
    (Hs : List (List (List (Expr V)))) (Lb : ℕ) (ks : List (List ℕ))
    (Tbs : List (List (Expr V))) (trs : List (Expr V)) : List (FStep V) :=
  (leafT.pack ps bs Xb gsg As Xs sgs Hs Lb ks Tbs trs).1

end L

end LeafT

/-! ### The sum over the indices, list form -/

/-- The cost of the terminal expansion at the budget `K`. -/
@[blueprint "uni:mt2-term-cost"
  (statement := /-- The cost of the terminal expansion at the budget $K$: the orbit-labelled
    decomposition multiplied by $\Phi$, scalar distributivity twice, one leaf per index and a
    permutation, composed. -/)]
def termCost (K : ℕ) : ℕ :=
  13 * (13 * (13 * (13 * (13 * (4 * K + 4 + orbCost K) +
    13 * (4 * K + 4 + 5002 * (K + 1) * (K + 2) ^ 2)) + 5002 * (K + 1) * (K + 2) ^ 2) +
    8 * (K + 1) ^ 2 * (leafTCost K + 1)) + 600 * (K + 1) ^ 2 * (K + 4))

@[blueprint "uni:mt2-term-cost-poly"
  (statement := /-- The cost of the terminal expansion is polynomially bounded. -/)]
theorem termCost_polyBdd : Order.PolyBdd termCost := by
  have key : ∀ p q : ℕ → ℕ, Order.PolyBdd p → Order.PolyBdd q → Order.PolyBdd fun K =>
      13 * (13 * (13 * (13 * (13 * (4 * K + 4 + p K) +
        13 * (4 * K + 4 + 5002 * (K + 1) * (K + 2) ^ 2)) + 5002 * (K + 1) * (K + 2) ^ 2) +
        8 * (K + 1) ^ 2 * (q K + 1)) + 600 * (K + 1) ^ 2 * (K + 4)) := by
    intro p q hp hq
    polyBdd_tac
  exact key orbCost leafTCost orbCost_polyBdd leafTCost_polyBdd

section TermList

variable {V : Type u} [DecidableEq V]

namespace L

/-- `Certified.terminal_core` in list form. -/
@[blueprint "uni:mt2-term-list-pack"
  (statement := /-- The pack of the terminal expansion, list form: under the hypotheses of the
    orbit-labelled decomposition (list form) with the terms $\prod\mathbf A_i$ of the indices
    $i<M$, the realized judgements of the leaves, the permutation of the sums of the leaves onto
    the summands of the flat expression and size bounds at the budget $K$, $c\ge8$: a list
    realizing $\mathsf{Cert}[c,\mathrm{cost}(K)]\vdash\ \Rightarrow\prod\mathbf p\cdot
    \prod\mathbf w=\sum\mathbf f$. -/)]
def termList.pack (ws : List (Expr V)) (gs : List (List (Expr V))) (Xs : List (List V))
    (sgo : List ℤ) (gsg : ℤ) (Ls : List (List (Expr V))) (ps : List (Expr V))
    (bsL : List (List (List (Expr V)))) (XbL : List (List (List V))) (AsL : List (List (Expr V)))
    (sgsL : List (List (List ℤ))) (HsL : List (List (List (List (Expr V))))) (Lb : ℕ)
    (ksL : List (List (List ℕ))) (TbsL : List (List (List (Expr V))))
    (trsL : List (List (Expr V))) (tts : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c K : ℕ}, 8 ≤ c →
      ws.Perm ((List.range gs.length).flatMap fun j => gs.getD j []) →
      (∀ e ∈ ws, e.opDepth = 0) → (∀ B ∈ Ls, ∀ e ∈ B, e.opDepth = 0) →
      Ls.length = gs.length → (∀ B ∈ Ls, B ≠ []) →
      (∀ j < gs.length, 2 ^ (Xs.getD j []).length ≤ K) →
      (∀ j < gs.length, ∀ e ∈ gs.getD j [], e.vars ⊆ Xs.getD j []) →
      (∀ j < gs.length, ∀ e ∈ Ls.getD j [], e.vars ⊆ Xs.getD j []) →
      (∀ j < gs.length, ∀ σ : V → Bool, (prod (gs.getD j [])).eval σ =
        (mul (const (sgo.getD j 1)) (sum (Ls.getD j []))).eval σ) →
      (∀ j < gs.length, (sgo.getD j 1).natAbs ≤ 1) → gsg.natAbs ≤ 1 →
      ((List.range gs.length).map fun j => sgo.getD j 1).prod = gsg →
      ((choices Ls).map prod).Perm ((List.range AsL.length).map fun i => prod (AsL.getD i [])) →
      8 * ((prod ws).size + (mul (const gsg) (sum ((List.range AsL.length).map fun i =>
        prod (AsL.getD i [])))).size) ≤ K →
      (∀ e ∈ ps, e.opDepth = 0) → (prod ps).size ≤ K →
      (∀ i < AsL.length, ∀ e ∈ AsL.getD i [], e.opDepth = 0) →
      sizeList ((List.range AsL.length).map fun i => mul (const gsg) (prod (AsL.getD i []))) ≤ K →
      AsL.length ≤ K →
      (∀ i < AsL.length, LRealizes (L.leafT.gen ps (bsL.getD i []) (XbL.getD i []) gsg
        (AsL.getD i []) Xs (sgsL.getD i []) (HsL.getD i []) Lb (ksL.getD i []) (TbsL.getD i [])
        (trsL.getD i [])) H c (leafTCost K) ([] ⟹ᶜ [.eq (mul (prod ps) (mul (const gsg)
          (prod (AsL.getD i [])))) (sum (trsL.getD i []))])) →
      (∀ i < AsL.length, opDepthList (trsL.getD i []) ≤ 2) →
      ((List.range AsL.length).map fun i => sum (trsL.getD i [])).Perm tts →
      sizeList ((List.range AsL.length).map fun i => sum (trsL.getD i [])) ≤ K →
      LRealizes ρ H c (termCost K) ([] ⟹ᶜ [.eq (mul (prod ps) (prod ws)) (sum tts)])} :=
  ⟨_, fun {H c K} hc hperm hdw hdL hLn hne hX hva hvb hval hsg hg hprod hts hW hdps hΦ hdA hsT
      hM hleaf hdT hperm2 hsz2 => by
    have dps0 : opDepthList ps ≤ 0 := opDepthList_le_iff.2 fun e he => (hdps e he).le
    have dws0 : opDepthList ws ≤ 0 := opDepthList_le_iff.2 fun e he => (hdw e he).le
    have dA : ∀ i < AsL.length, (prod (AsL.getD i [])).opDepth ≤ 1 := fun i hi => by
      have : opDepthList (AsL.getD i []) ≤ 0 :=
        opDepthList_le_iff.2 fun e he => (hdA i hi e he).le
      simp only [Expr.opDepth]
      omega
    have dts : opDepthList ((List.range AsL.length).map fun i => prod (AsL.getD i [])) ≤ 1 :=
      opDepthList_map_le _ _ fun i hi => dA i (List.mem_range.1 hi)
    have hg3 : (const gsg : Expr V).size ≤ 3 := Atlas.Atlas.size_const_le hg
    simp only [Expr.size] at hW
    have o1 := (L.orbList.pack ws gs Xs sgo gsg Ls ((List.range AsL.length).map fun i =>
      prod (AsL.getD i []))).2 (H := H) (c := c) (W := K) (by omega) hperm hdw hdL hLn hne hX hva
      hvb hval hsg hg hprod hts (by simp only [Expr.size]; omega)
    have t1 := LRealizes.mul_left₀ (prod ps) (W := K) hΦ o1
      (by simp only [Expr.opDepth]; omega)
    have t2 := LRealizes.mul_sum₀ (H := H) (c := c) (const gsg)
      ((List.range AsL.length).map fun i => prod (AsL.getD i [])) (W := K) (by omega)
      (by omega) (by simp only [Expr.opDepth]; omega)
    rw [List.map_map] at t2
    have dts2 : opDepthList ((List.range AsL.length).map fun i =>
        mul (const gsg) (prod (AsL.getD i []))) ≤ 2 :=
      opDepthList_map_le _ _ fun i hi => by
        have := dA i (List.mem_range.1 hi)
        simp only [Expr.opDepth] at this ⊢
        omega
    have t3 := LRealizes.mul_left₀ (prod ps) (W := K) hΦ t2
      (by simp only [Expr.opDepth, Function.comp_def] at dts2 ⊢; omega)
    have t4 := LRealizes.mul_sum₀ (H := H) (c := c) (prod ps)
      ((List.range AsL.length).map fun i => mul (const gsg) (prod (AsL.getD i []))) (W := K) hΦ
      hsT (by simp only [Expr.opDepth]; omega)
    rw [List.map_map] at t4
    have t5 := LRealizes.congr_sum₀ (H := H) (c := c) (List.range AsL.length)
      (fun i => mul (prod ps) (mul (const gsg) (prod (AsL.getD i []))))
      (fun i => sum (trsL.getD i []))
      (fun i => L.leafT.gen ps (bsL.getD i []) (XbL.getD i []) gsg (AsL.getD i []) Xs
        (sgsL.getD i []) (HsL.getD i []) Lb (ksL.getD i []) (TbsL.getD i []) (trsL.getD i []))
      (W := K) (by rw [List.length_range]; exact hM)
      (fun i hi => hleaf i (List.mem_range.1 hi))
      (by
        have h1 : opDepthList ((List.range AsL.length).map fun i =>
            mul (prod ps) (mul (const gsg) (prod (AsL.getD i [])))) ≤ 3 :=
          opDepthList_map_le _ _ fun i hi => by
            have := dA i (List.mem_range.1 hi)
            simp only [Expr.opDepth] at this ⊢
            omega
        have h2 : opDepthList ((List.range AsL.length).map fun i => sum (trsL.getD i [])) ≤ 3 :=
          opDepthList_map_le _ _ fun i hi => by
            have := hdT i (List.mem_range.1 hi)
            simp only [Expr.opDepth]
            omega
        omega)
    have t6 := LRealizes.sum_perm₀ (H := H) (c := c) hperm2 (W := K) hsz2
      (by
        have h2 : opDepthList ((List.range AsL.length).map fun i => sum (trsL.getD i [])) ≤ 3 :=
          opDepthList_map_le _ _ fun i hi => by
            have := hdT i (List.mem_range.1 hi)
            simp only [Expr.opDepth]
            omega
        omega)
    exact ((((t1.eq_trans₀ t3).eq_trans₀ t4).eq_trans₀ t5).eq_trans₀ t6).mono_cost
      (le_of_eq (by unfold termCost; ring))⟩

/-- The generator of the terminal expansion, list form. -/
@[blueprint "uni:mt2-term-list-gen"
  (statement := /-- The generator of the terminal expansion, list form: a function of the data
    of the orbit-labelled decomposition, of the leaves and of the summands only. -/)]
def termList.gen (ws : List (Expr V)) (gs : List (List (Expr V))) (Xs : List (List V))
    (sgo : List ℤ) (gsg : ℤ) (Ls : List (List (Expr V))) (ps : List (Expr V))
    (bsL : List (List (List (Expr V)))) (XbL : List (List (List V))) (AsL : List (List (Expr V)))
    (sgsL : List (List (List ℤ))) (HsL : List (List (List (List (Expr V))))) (Lb : ℕ)
    (ksL : List (List (List ℕ))) (TbsL : List (List (List (Expr V))))
    (trsL : List (List (Expr V))) (tts : List (Expr V)) : List (FStep V) :=
  (termList.pack ws gs Xs sgo gsg Ls ps bsL XbL AsL sgsL HsL Lb ksL TbsL trsL tts).1

end L

end TermList

end Certified

end TC0SubExp
