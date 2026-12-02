import TC0SubExp.Uniform.Cert.TerminalLeafB

/-!
# The terminal representation of a leaf with records, with its list named (stage U5, part MT2)

`Certified.leaf_expand` with the list of flat first-order steps named: the list form (the
expansion of the coefficient of `TerminalLeafB.lean`, scalar distributivity twice, and for every
record the two constants moved to the front and the block products replaced by the tables of the
blocks), the twin renamed along `θ` on explicit enumerations of the orbits, of the records of
every orbit and of the records of the index, and the library's statement recovered.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

universe u v w u₁ u₂ u₃

/-- The cost of a leaf with records at the bound `B` (budget `40 B⁴`). -/
@[blueprint "uni:mt2-leaf-cost"
  (statement := /-- The cost of the terminal representation of a leaf with records at the bound
    $B$: the costs of its steps composed at the budget $W=40B^4$ (the expansion of the
    coefficient, scalar distributivity twice, one derivation per record). -/)]
def leafCost (B : ℕ) : ℕ :=
  13 * (13 * (13 * (4 * (40 * B ^ 4) + 4 + 13 * (13 * (4 * (40 * B ^ 4) + 4 + coeffCost B) +
    5002 * (40 * B ^ 4 + 1) * (40 * B ^ 4 + 2) ^ 2)) +
    5002 * (40 * B ^ 4 + 1) * (40 * B ^ 4 + 2) ^ 2) +
    8 * (40 * B ^ 4 + 1) ^ 2 * (10 ^ 10 * (40 * B ^ 4 + 1) + 200 * blockCost B + 1))

@[blueprint "uni:mt2-leaf-cost-poly"
  (statement := /-- The cost of a leaf with records is polynomially bounded. -/)]
theorem leafCost_polyBdd : Order.PolyBdd leafCost := by
  unfold leafCost coeffCost blockCost recSplitCost phiCost
  polyBdd_tac

section LeafList

variable {V : Type u} [DecidableEq V]

/-- The lists of the block terms of a record, block by block. -/
@[blueprint "uni:mt2-hw-il"
  (statement := /-- For a record $r$ of the index: the lists $(h_{j,r_j,g})_{j<n}$ of the
    blocks $g<L$. -/)]
def hwIL (n Lb : ℕ) (Hs : List (List (List (Expr V)))) (r : List ℕ) : List (List (Expr V)) :=
  (List.range Lb).map fun g => (List.range n).map fun j => (hAt Hs j (r.getD j 0)).getD g (const 0)

/-- The product of the tables of the blocks of a term. -/
@[blueprint "uni:mt2-tabs-l"
  (statement := /-- The product $\prod_{g<L}T_g$ of the tables of the blocks of a term. -/)]
def tabsL (Lb : ℕ) (T : List (Expr V)) : Expr V :=
  prod ((List.range Lb).map fun g => T.getD g (const 0))

omit [DecidableEq V] in
@[blueprint "uni:mt2-hw-il-prod"
  (statement := /-- The products of the lists of the blocks of a record are the factors of
    $\prod_g\prod_jh_{j,r_j,g}$. -/)]
theorem map_range_prod_hwIL (n Lb : ℕ) (Hs : List (List (List (Expr V)))) (r : List ℕ) :
    (List.range Lb).map (fun g => prod ((hwIL n Lb Hs r).getD g [])) =
      (List.range Lb).map fun g =>
        prod ((List.range n).map fun j => (hAt Hs j (r.getD j 0)).getD g (const 0)) := by
  rw [map_range_getD _ [] prod (by simp [hwIL]), hwIL, List.map_map]
  rfl

namespace L

/-- `Certified.leaf_expand` in list form. -/
@[blueprint "uni:mt2-leaf-list-pack"
  (statement := /-- The pack of the terminal representation of a leaf with records, list
    form: under the hypotheses of the expansion of the coefficient and of the truth tables of
    the blocks (for every record), $|g|\le1$ and $c\ge8$, a list realizing
    $\mathsf{Cert}[c,\mathrm{cost}(B)]\vdash\ \Rightarrow\prod\mathbf p\cdot(\underline g\cdot
    \prod_jA_j)=\sum_i\underline{g\prod_j\varepsilon_{j,r_{i,j}}}\cdot\prod_gT_{i,g}$. -/)]
def leafList.pack (ps : List (Expr V)) (bs : List (List (Expr V))) (Xb : List (List V)) (gsg : ℤ)
    (As : List (Expr V)) (Xs : List (List V)) (sgs : List (List ℤ))
    (Hs : List (List (List (Expr V)))) (Lb : ℕ) (ks : List (List ℕ))
    (Tbs : List (List (Expr V))) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c B : ℕ}, 8 ≤ c → 1 ≤ B →
      gsg.natAbs ≤ 1 → As.length = Hs.length → (∀ j < Hs.length, Hs.getD j [] ≠ []) →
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
      Hs.length ≤ B → Lb ≤ B → ks.length ≤ B → bs.length = Lb →
      ps.Perm ((List.range bs.length).flatMap fun g => bs.getD g []) →
      (∀ e ∈ ps, e.opDepth = 0) → sizeList ps + 1 ≤ B →
      (∀ j < Hs.length, ∀ k < (Hs.getD j []).length, ∀ g < Lb,
        ((hAt Hs j k).getD g (const 0)).vars ⊆ Xb.getD g []) →
      (∀ g < Lb, 2 ^ (Xb.getD g []).length ≤ B ∧ (prod (bs.getD g [])).vars ⊆ Xb.getD g []) →
      (∀ i < ks.length, ∀ g < Lb, ((Tbs.getD i []).getD g (const 0)).opDepth = 0 ∧
        ((Tbs.getD i []).getD g (const 0)).size ≤ B ∧
        ((Tbs.getD i []).getD g (const 0)).vars ⊆ Xb.getD g []) →
      (∀ i < ks.length, ∀ g < Lb, ∀ σ : V → Bool, (mul (prod (bs.getD g []))
        (prod ((hwIL Hs.length Lb Hs (ks.getD i [])).getD g []))).eval σ =
          ((Tbs.getD i []).getD g (const 0)).eval σ) →
      LRealizes ρ H c (leafCost B) ([] ⟹ᶜ [.eq (mul (prod ps) (mul (const gsg) (prod As)))
        (sum ((List.range ks.length).map fun i =>
          mul (const (gsg * signL Hs.length sgs (ks.getD i []))) (tabsL Lb (Tbs.getD i []))))])} :=
  ⟨_, fun {H c B} hc hB hg hAn hne hH hA hval hks hperm hn hL hm hbL hpp hdps hps hXh hXb hTb
      hval2 => by
    have p0 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
    have p1 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num) B
    have p2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have p3 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have C1 : LRealizes (L.coeffList.gen As Xs sgs Hs Lb ks) H c (coeffCost B)
        ([] ⟹ᶜ [.eq (prod As) (sum ((List.range ks.length).map fun i =>
          mul (const (signL Hs.length sgs (ks.getD i [])))
            (hwL Hs.length Lb Hs (ks.getD i []))))]) :=
      (L.coeffList.pack As Xs sgs Hs Lb ks).2 (by omega) hB hAn hne hH hA hval hks hperm hn hL hm
    /- sizes -/
    have hentry : ∀ i < ks.length, ∀ j < Hs.length, ∀ g < Lb,
        ((hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0)) ∈
          hAt Hs j ((ks.getD i []).getD j 0) := fun i hi j hj g hg => by
      have h1 := (hH j hj _ (hks i hi j hj)).1
      rw [List.getD_eq_getElem (hAt Hs j ((ks.getD i []).getD j 0)) (const 0)
        (by rw [h1]; exact hg)]
      exact List.getElem_mem _
    have sE : ∀ i < ks.length, ∀ j < Hs.length, ∀ g < Lb,
        ((hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0)).size ≤ B ∧
        ((hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0)).opDepth = 0 :=
      fun i hi j hj g hg => by
        have h := (hH j hj _ (hks i hi j hj)).2.2 _ (hentry i hi j hj g hg)
        exact ⟨h.2.1, h.1⟩
    have sG : ∀ i < ks.length, ∀ g < Lb, (prod ((List.range Hs.length).map fun j =>
        (hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0))).size ≤ B * B + 1 :=
      fun i hi g hg => by
        have h1 := Certified.sizeList_map_le (List.range Hs.length) (fun j =>
          (hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0)) B
          fun j hj => (sE i hi j (List.mem_range.1 hj) g hg).1
        rw [List.length_range] at h1
        have h2 := Nat.mul_le_mul_right B hn
        simp only [Expr.size]
        omega
    have p3' : B * B ≤ B ^ 3 := by nlinarith
    have sHW : ∀ i < ks.length, (hwL Hs.length Lb Hs (ks.getD i [])).size ≤ 2 * B ^ 3 + 1 :=
      fun i hi => by
        have h1 := Certified.sizeList_map_le (List.range Lb) (fun g =>
          prod ((List.range Hs.length).map fun j =>
            (hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0))) (B * B + 1)
          fun g hg => sG i hi g (List.mem_range.1 hg)
        rw [List.length_range] at h1
        have h2 := Nat.mul_le_mul_right (B * B + 1) hL
        have h3 : B * (B * B + 1) ≤ 2 * B ^ 3 := by nlinarith
        simp only [hwL, Expr.size]
        omega
    have hsgn : ∀ i < ks.length, (signL Hs.length sgs (ks.getD i [])).natAbs ≤ 1 := fun i hi =>
      natAbs_prod_le_one _ fun z hz => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
        exact (hH j (List.mem_range.1 hj) _ (hks i hi j (List.mem_range.1 hj))).2.1
    have hg3 : (const gsg : Expr V).size ≤ 3 := Atlas.Atlas.size_const_le hg
    have sR1 : sizeList ((List.range ks.length).map fun i =>
        mul (const (signL Hs.length sgs (ks.getD i []))) (hwL Hs.length Lb Hs (ks.getD i [])))
        ≤ 7 * B ^ 4 := by
      have h1 := Certified.sizeList_map_le (List.range ks.length) (fun i =>
        mul (const (signL Hs.length sgs (ks.getD i []))) (hwL Hs.length Lb Hs (ks.getD i [])))
        (7 * B ^ 3) fun i hi => by
          have h2 := sHW i (List.mem_range.1 hi)
          have h3 := Atlas.Atlas.size_const_le (X := V) (hsgn i (List.mem_range.1 hi))
          have h4 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ hB
          simp only [Expr.size] at h3 ⊢
          omega
      rw [List.length_range] at h1
      have h2 := Nat.mul_le_mul_right (7 * B ^ 3) hm
      have h3 : B * (7 * B ^ 3) = 7 * B ^ 4 := by ring
      omega
    have sR2 : sizeList ((List.range ks.length).map fun i => mul (const gsg)
        (mul (const (signL Hs.length sgs (ks.getD i []))) (hwL Hs.length Lb Hs (ks.getD i []))))
        ≤ 11 * B ^ 4 := by
      have h1 := Certified.sizeList_map_le (List.range ks.length) (fun i => mul (const gsg)
        (mul (const (signL Hs.length sgs (ks.getD i []))) (hwL Hs.length Lb Hs (ks.getD i []))))
        (11 * B ^ 3) fun i hi => by
          have h2 := sHW i (List.mem_range.1 hi)
          have h3 := Atlas.Atlas.size_const_le (X := V) (hsgn i (List.mem_range.1 hi))
          have h4 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ hB
          simp only [Expr.size] at h3 hg3 ⊢
          omega
      rw [List.length_range] at h1
      have h2 := Nat.mul_le_mul_right (11 * B ^ 3) hm
      have h3 : B * (11 * B ^ 3) = 11 * B ^ 4 := by ring
      omega
    have sAs : (prod As).size ≤ 2 * B ^ 4 := by
      have h1 := Certified.sizeList_map_le (List.range Hs.length) (fun j => As.getD j (const 0)) B
        fun j hj => (hA j (List.mem_range.1 hj)).2.1
      have hmA := map_range_getD As (const 0) id hAn
      simp only [id, List.map_id] at hmA
      rw [hmA, List.length_range] at h1
      have h2 := Nat.mul_le_mul_right B hn
      simp only [Expr.size]
      nlinarith
    /- operation depths -/
    have dps0 : opDepthList ps ≤ 0 := opDepthList_le_iff.2 fun e he => (hdps e he).le
    have dAs : opDepthList As ≤ 0 := by
      have hmA := map_range_getD As (const 0) id hAn
      simp only [id, List.map_id] at hmA
      rw [← hmA]
      exact opDepthList_map_le _ _ fun j hj => (hA j (List.mem_range.1 hj)).1.le
    have dHW : ∀ i < ks.length, (hwL Hs.length Lb Hs (ks.getD i [])).opDepth ≤ 2 := fun i hi => by
      have : opDepthList ((List.range Lb).map fun g =>
          prod ((List.range Hs.length).map fun j =>
            (hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0))) ≤ 1 :=
        opDepthList_map_le _ _ fun g hg => by
          have : opDepthList ((List.range Hs.length).map fun j =>
              (hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0)) ≤ 0 :=
            opDepthList_map_le _ _ fun j hj =>
              (sE i hi j (List.mem_range.1 hj) g (List.mem_range.1 hg)).2.le
          simp only [Expr.opDepth]
          omega
      simp only [hwL, Expr.opDepth]
      omega
    have dR1 : opDepthList ((List.range ks.length).map fun i =>
        mul (const (signL Hs.length sgs (ks.getD i []))) (hwL Hs.length Lb Hs (ks.getD i [])))
        ≤ 3 := opDepthList_map_le _ _ fun i hi => by
          have := dHW i (List.mem_range.1 hi)
          simp only [Expr.opDepth]
          omega
    have dR2 : opDepthList ((List.range ks.length).map fun i => mul (const gsg)
        (mul (const (signL Hs.length sgs (ks.getD i []))) (hwL Hs.length Lb Hs (ks.getD i []))))
        ≤ 4 := opDepthList_map_le _ _ fun i hi => by
          have := dHW i (List.mem_range.1 hi)
          simp only [Expr.opDepth]
          omega
    have dR3 : opDepthList ((List.range ks.length).map fun i => mul (prod ps) (mul (const gsg)
        (mul (const (signL Hs.length sgs (ks.getD i []))) (hwL Hs.length Lb Hs (ks.getD i [])))))
        ≤ 5 := opDepthList_map_le _ _ fun i hi => by
          have := dHW i (List.mem_range.1 hi)
          simp only [Expr.opDepth]
          omega
    have dT : ∀ i < ks.length, (tabsL Lb (Tbs.getD i [])).opDepth ≤ 1 := fun i hi => by
      have : opDepthList ((List.range Lb).map fun g => (Tbs.getD i []).getD g (const 0)) ≤ 0 :=
        opDepthList_map_le _ _ fun g hg => (hTb i hi g (List.mem_range.1 hg)).1.le
      simp only [tabsL, Expr.opDepth]
      omega
    have dRHS : opDepthList ((List.range ks.length).map fun i =>
        mul (const (gsg * signL Hs.length sgs (ks.getD i []))) (tabsL Lb (Tbs.getD i []))) ≤ 2 :=
      opDepthList_map_le _ _ fun i hi => by
        have := dT i (List.mem_range.1 hi)
        simp only [Expr.opDepth]
        omega
    /- scalar distributivity -/
    have m1 := LRealizes.mul_left₀ (const gsg) (W := 40 * B ^ 4) (by omega) C1
      (by simp only [Expr.opDepth]; omega)
    have m2 := LRealizes.mul_sum₀ (H := H) (c := c) (const gsg) ((List.range ks.length).map
      fun i => mul (const (signL Hs.length sgs (ks.getD i [])))
        (hwL Hs.length Lb Hs (ks.getD i []))) (W := 40 * B ^ 4) (by omega) (by omega)
      (by simp only [Expr.opDepth]; omega)
    rw [List.map_map] at m2
    have m3 := LRealizes.mul_left₀ (prod ps) (W := 40 * B ^ 4) (by simp only [Expr.size]; omega)
      (m1.eq_trans₀ m2) (by simp only [Expr.opDepth, Function.comp_def] at dR2 ⊢; omega)
    have m4 := LRealizes.mul_sum₀ (H := H) (c := c) (prod ps) ((List.range ks.length).map
      fun i => mul (const gsg) (mul (const (signL Hs.length sgs (ks.getD i [])))
        (hwL Hs.length Lb Hs (ks.getD i [])))) (W := 40 * B ^ 4)
      (by simp only [Expr.size]; omega) (by omega) (by simp only [Expr.opDepth]; omega)
    rw [List.map_map] at m4
    /- every record -/
    have m5 := LRealizes.congr_sum₀ (H := H) (c := c) (List.range ks.length)
      (fun i => mul (prod ps) (mul (const gsg) (mul (const (signL Hs.length sgs (ks.getD i [])))
        (hwL Hs.length Lb Hs (ks.getD i [])))))
      (fun i => mul (const (gsg * signL Hs.length sgs (ks.getD i [])))
        (tabsL Lb (Tbs.getD i [])))
      (fun i => L.scalarShuffle₀.gen (prod ps) (hwL Hs.length Lb Hs (ks.getD i []))
        (tabsL Lb (Tbs.getD i [])) gsg (signL Hs.length sgs (ks.getD i []))
        (L.blockList.gen ps bs (hwIL Hs.length Lb Hs (ks.getD i [])) Xb (Tbs.getD i [])))
      (W := 40 * B ^ 4) (by rw [List.length_range]; omega)
      (fun i hi => by
        have hi := List.mem_range.1 hi
        have b : LRealizes (L.blockList.gen ps bs (hwIL Hs.length Lb Hs (ks.getD i [])) Xb
            (Tbs.getD i [])) H c (blockCost B) ([] ⟹ᶜ [.eq (mul (prod ps)
              (prod ((List.range bs.length).map fun g =>
                prod ((hwIL Hs.length Lb Hs (ks.getD i [])).getD g []))))
              (prod ((List.range bs.length).map fun g => (Tbs.getD i []).getD g (const 0)))]) :=
          (L.blockList.pack ps bs (hwIL Hs.length Lb Hs (ks.getD i [])) Xb (Tbs.getD i [])).2
            (by omega) hB hpp hdps hps (by omega)
            (fun g hg => by
              rw [hbL] at hg
              rw [hwIL, getD_map_of_lt _ (by simpa using hg), List.getElem_range]
              refine ⟨by rw [List.length_map, List.length_range]; exact hn, fun e he => ?_⟩
              obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
              have hj := List.mem_range.1 hj
              exact ⟨(sE i hi j hj g hg).2, (sE i hi j hj g hg).1,
                hXh j hj _ (hks i hi j hj) g hg⟩)
            (fun g hg => by
              rw [hbL] at hg
              obtain ⟨t1, t2, t3⟩ := hTb i hi g hg
              exact ⟨t1, t2, t3, (hXb g hg).1, (hXb g hg).2⟩)
            (fun g hg σ => by
              rw [hbL] at hg
              exact hval2 i hi g hg σ)
        rw [hbL, map_range_prod_hwIL] at b
        exact LRealizes.scalar_shuffle₀ (prod ps) (hwL Hs.length Lb Hs (ks.getD i []))
          (tabsL Lb (Tbs.getD i [])) gsg (signL Hs.length sgs (ks.getD i [])) b
          (W := 40 * B ^ 4)
          (by
            have h1 := sHW i hi
            have h2 := Atlas.Atlas.size_const_le (X := V) (hsgn i hi)
            have h3 : (const (gsg * signL Hs.length sgs (ks.getD i [])) : Expr V).size ≤ 3 :=
              Atlas.Atlas.size_const_le (by
                rw [Int.natAbs_mul]
                exact (Nat.mul_le_mul hg (hsgn i hi)).trans (by norm_num))
            simp only [Expr.size] at hg3 h2 h3 ⊢
            omega)
          (by
            have := dHW i hi
            simp only [Expr.opDepth]
            omega)
          (by have := dT i hi; omega))
      (by omega)
    refine ((m3.eq_trans₀ m4).eq_trans₀ m5).mono_cost (le_of_eq ?_)
    unfold leafCost
    ring⟩

/-- The generator of a leaf with records, list form. -/
@[blueprint "uni:mt2-leaf-list-gen"
  (statement := /-- The generator of the terminal representation of a leaf with records, list
    form. -/)]
def leafList.gen (ps : List (Expr V)) (bs : List (List (Expr V))) (Xb : List (List V)) (gsg : ℤ)
    (As : List (Expr V)) (Xs : List (List V)) (sgs : List (List ℤ))
    (Hs : List (List (List (Expr V)))) (Lb : ℕ) (ks : List (List ℕ))
    (Tbs : List (List (Expr V))) : List (FStep V) :=
  (leafList.pack ps bs Xb gsg As Xs sgs Hs Lb ks Tbs).1

end L

end LeafList

@[blueprint "uni:mt2-map-range-getd-two"
  (statement := /-- Two lists of images of one list read at the same positions:
    $(G(f(l)_i,h(l)_i))_{i<|f(l)|}=(G(f(a),h(a)))_{a\in l}$. -/)]
theorem map_range_getD₂ {α β γ δ : Type*} (l : List α) (f : α → β) (h : α → γ) (d₁ : β)
    (d₂ : γ) (G : β → γ → δ) :
    (List.range (l.map f).length).map (fun i => G ((l.map f).getD i d₁) ((l.map h).getD i d₂)) =
      l.map fun a => G (f a) (h a) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_map_of_lt _ hi, getD_map_of_lt _ hi]

/-! ### The semantic twin of `leaf_expand` -/

section LeafSemantic

open Atlas Kernel Lift

variable {U V E : Type*} {d ℓ : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
  [FinEnum E] [DecidableEq E] [DecidableEq U] [DecidableEq V]

/-- The tables of the blocks of the terms of the terminal representation, renamed. -/
@[blueprint "uni:mt2-leaf-tbs"
  (statement := /-- For a list $\mathbf r$ of the records: the renamed tables
    $\mathrm{Tab}_{f_{\lambda,\rho,g}}$, $g\in[L]$, of every record $\rho\in\mathbf r$. -/)]
noncomputable def leafTbs {V' : Type w} (θ : E ⊕ E → V') (N : Network U V E)
    (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (rhos : List ↥(A.records s lam)) : List (List (Expr V')) :=
  rhos.map fun ρ => ((List.finRange ℓ).map ((N.terminalRep A π s lam).tabExpr ρ)).map
    (Expr.rename θ)

namespace L

/-- The generator of `leaf_expand`, renamed along `θ`. -/
@[blueprint "uni:mt2-leaf-gen-r"
  (statement := /-- The generator of the terminal representation of a leaf with records for
    enumerations $o$, $\mathbf r_\omega$, $\mathbf r$, renamed along $\theta$: the list form at
    the renamed predicate tables (flat and by block), the renamed variables of the blocks, the
    global sign, the data of the expansion of the coefficient and the renamed tables of the
    blocks of every record. -/)]
noncomputable def leaf.genR {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V') (N : Network U V E)
    (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω)))
    (rhos : List ↥(A.records s lam)) : List (FStep V') :=
  leafList.gen ((phiPs N).map (Expr.rename θ)) ((phiBs N A s).map (List.map (Expr.rename θ)))
    (((List.finRange ℓ).map fun g => Layout.blockVars (A.physLayout s) g).map (List.map θ))
    A.globalSign ((os.map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ))
    ((os.map A.orbitVars).map (List.map θ)) (ceSgs A π s os rl)
    ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))) ℓ
    (ceKs A s lam os rl rhos) (leafTbs θ N A π s lam rhos)

end L

omit [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [DecidableEq U] [DecidableEq V] in
@[blueprint "uni:mt2-hw-il-ce"
  (statement := /-- The lists of the blocks of a record from the renamed data and its positions
    are the renamed $(h_{\omega,\rho_\omega,g})_{\omega\in o}$. -/)]
theorem getD_hwIL_ce {V' : Type w} (θ : E ⊕ E → V') {G : Bigraph U V E}
    (A : Atlas.Atlas G d ℓ) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (lam : A.Index) (os : List A.Orbit)
    (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) (ρ : A.Record)
    (hmem : ∀ ω, ρ ω ∈ rl ω) {g : ℕ} (hg : g < ℓ) :
    (hwIL os.length ℓ ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ))))
      (os.map fun ω => (rl ω).idxOf (ρ ω))).getD g [] =
      (os.map fun ω => A.blockTermExpr π s lam ω (ρ ω) ⟨g, hg⟩).map (Expr.rename θ) := by
  rw [hwIL, getD_map_of_lt _ (by simpa using hg), List.getElem_range]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < os.length := by simpa using h1
  have hk : (rl os[j]).idxOf (ρ os[j]) < (rl os[j]).length :=
    List.idxOf_lt_length_iff.2 (hmem _)
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_map_of_lt _ hj, hAt_ceHs θ A π s lam rl hj hk, List.getElem_idxOf hk, List.map_map,
    getD_finRange_map _ hg]
  rfl

/-- **The terminal representation of a leaf with records, renamed, with the list named.** -/
@[blueprint "uni:mt2-leaf-expand-rename"
  (statement := /-- \textbf{The terminal representation of a leaf with records, renamed, with
    the list named}, for enumerations $o$ of the orbits, $\mathbf r_\omega$ of the records of
    every orbit and $\mathbf r$ of the records of the index and every map $\theta$ of the
    endpoint bits, under the hypotheses of the library's statement, with the cost
    $\mathrm{cost}(B)$. -/)]
theorem LRealizes.leaf_expand_rename (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    {rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))}
    (hrl : ∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (lam ω)) (rl ω))
    {rhos : List ↥(A.records s lam)} (hrhos : Uniform.Side.IsEnum rhos) {V' : Type w}
    [DecidableEq V'] (θ : E ⊕ E → V') {H : Set (Judgement V')} {c B : ℕ}
    (hπ : IsAdaptedFamily π)
    (hne : ∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).Nonempty)
    (hc : 8 ≤ c) (hT : 2 ^ 2 ^ (d + 1) ≤ B) (hn : Fintype.card A.Orbit ≤ B) (hL : ℓ ≤ B)
    (hR : Fintype.card ↥(A.records s lam) ≤ B) (hΦ : N.phiExpr.size ≤ B)
    (hA : ∀ ω, (A.orbitCoeffExpr ω (lam ω)).size ≤ B)
    (hh : ∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B)
    (htab : ∀ ρ g, ((N.terminalRep A π s lam).tabExpr ρ g).size ≤ B) :
    LRealizes (L.leaf.genR θ N A π s lam os rl rhos) H c (leafCost B)
      ([] ⟹ᶜ [.eq ((Expr.mul N.phiExpr (.mul (.const A.globalSign) (coeffExprL A os lam))).rename
        θ) ((toExprL (N.terminalRep A π s lam) rhos).rename θ)]) := by
  have hB : 1 ≤ B := le_trans Nat.one_le_two_pow hT
  have hlen := length_ceHs θ A π s lam os rl
  have hAs : ∀ j (hj : j < os.length),
      ((os.map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ)).getD j (const 0) =
        (A.orbitCoeffExpr os[j] (lam os[j])).rename θ := fun j hj => by
    rw [List.map_map, getD_map_of_lt _ hj]
    rfl
  have hXs : ∀ j (hj : j < os.length), ((os.map A.orbitVars).map (List.map θ)).getD j [] =
      (A.orbitVars os[j]).map θ := fun j hj => by
    rw [List.map_map, getD_map_of_lt _ hj]
    rfl
  have hrlen : ∀ j (hj : j < os.length),
      (((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))).getD j []).length =
        (rl os[j]).length := fun j hj => by
    rw [getD_ceHs θ A π s lam rl hj, List.length_map]
  have hbl : ((phiBs N A s).map (List.map (Expr.rename θ))).length = ℓ := by simp [phiBs]
  have hXb : ∀ g (hg : g < ℓ), (((List.finRange ℓ).map fun g =>
      Layout.blockVars (A.physLayout s) g).map (List.map θ)).getD g [] =
      (Layout.blockVars (A.physLayout s) ⟨g, hg⟩).map θ :=
    fun g hg => by rw [List.map_map, getD_finRange_map _ hg]; rfl
  have hks : ∀ i (hi : i < rhos.length), (ceKs A s lam os rl rhos).getD i [] =
      os.map fun ω => (rl ω).idxOf (rhos[i].1 ω) := fun i hi => by
    rw [ceKs, getD_map_of_lt _ hi]
  have hTbs : ∀ i (hi : i < rhos.length) g (hg : g < ℓ),
      ((leafTbs θ N A π s lam rhos).getD i []).getD g (const 0) =
        ((N.terminalRep A π s lam).tabExpr rhos[i] ⟨g, hg⟩).rename θ := fun i hi g hg => by
    rw [leafTbs, getD_map_of_lt _ hi, List.map_map, getD_finRange_map _ hg]
    rfl
  have hmk : (ceKs A s lam os rl rhos).length = rhos.length := by simp [ceKs]
  obtain ⟨ρ₀, hρ₀⟩ : (A.records s lam).Nonempty := Fintype.piFinset_nonempty.2 hne
  have key := (L.leafList.pack ((phiPs N).map (Expr.rename θ))
    ((phiBs N A s).map (List.map (Expr.rename θ)))
    (((List.finRange ℓ).map fun g => Layout.blockVars (A.physLayout s) g).map (List.map θ))
    A.globalSign ((os.map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ))
    ((os.map A.orbitVars).map (List.map θ)) (ceSgs A π s os rl)
    ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))) ℓ
    (ceKs A s lam os rl rhos) (leafTbs θ N A π s lam rhos)).2 (H := H) (c := c) (B := B) hc hB
    (A.natAbs_globalSign).le ?An ?ne ?H ?tA ?val ?ks ?perm ?n ?L ?m ?bL ?pp ?dps ?ps ?Xh ?Xb ?Tb
    ?val2
  case An => simp [ceHs]
  case ne =>
    intro j hj h
    rw [hlen] at hj
    rw [getD_ceHs θ A π s lam rl hj, List.map_eq_nil_iff] at h
    obtain ⟨r, hr⟩ := hne os[j]
    have h2 := ((hrl os[j]).2 r).2 hr
    rw [h] at h2
    exact List.not_mem_nil h2
  case H =>
    intro j hj k hk
    rw [hlen] at hj
    rw [hrlen j hj] at hk
    rw [hAt_ceHs θ A π s lam rl hj hk, sgAt_ceSgs A π s rl hj hk, hXs j hj]
    refine ⟨by simp, natAbs_orbitRecSign_le _ _ _, fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 he'
    refine ⟨by rw [Expr.opDepth_rename]; rfl, by rw [Expr.size_rename]; exact hh _ _ _, ?_⟩
    rw [Expr.vars_rename]
    exact List.map_subset θ (A.vars_blockTermExpr π s lam _ _ g).1
  case tA =>
    intro j hj
    rw [hlen] at hj
    rw [hAs j hj, hXs j hj]
    refine ⟨by rw [Expr.opDepth_rename]; rfl, by rw [Expr.size_rename]; exact hA _, ?_, ?_⟩
    · rw [Expr.vars_rename]
      refine List.map_subset θ ?_
      simp [Atlas.Atlas.orbitCoeffExpr, tabOf, Expr.vars]
    · rw [List.length_map]
      exact (A.two_pow_length_orbitVars_le _).trans hT
  case val =>
    intro j hj σ
    rw [hlen] at hj
    rw [hAs j hj, facL_ce, getD_map_of_lt _ hj]
    have e : sum (((rl os[j]).map (A.recTermExpr π s lam os[j])).map (Expr.rename θ)) =
        (sum ((rl os[j]).map (A.recTermExpr π s lam os[j]))).rename θ := by
      simp only [Expr.rename, Expr.renameList_eq_map]
    rw [e, Expr.eval_rename, Expr.eval_rename, A.eval_orbitCoeffExpr,
      eval_recSumL A π hπ s lam _ (hrl _)]
  case ks =>
    intro i hi j hj
    rw [hlen] at hj
    rw [hmk] at hi
    rw [hrlen j hj, hks i hi, getD_map_of_lt _ hj]
    exact List.idxOf_lt_length_iff.2 (mem_rl_of_records A s lam hrl _ _)
  case perm =>
    rw [hlen]
    exact perm_choices_ce θ A π s lam hos hrl hrhos
  case n =>
    rw [hlen, isEnum_length_eq hos]
    exact hn
  case L => exact hL
  case m =>
    rw [hmk, isEnum_length_eq hrhos]
    exact hR
  case bL => exact hbl
  case pp =>
    have h := flatMap_eq_flatMap_range_getD ((phiBs N A s).map (List.map (Expr.rename θ))) []
      id
    simp only [id] at h
    rw [← h, List.flatMap_map]
    refine ((N.perm_phiBlocks A s).map (Expr.rename θ)).symm.trans (List.Perm.of_eq ?_)
    simp only [phiBs, List.flatMap_map, List.map_flatMap]
    rfl
  case dps =>
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    rw [Expr.opDepth_rename]
    rcases List.mem_append.1 he' with he' | he'
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 he'
      rfl
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 he'
      rfl
  case ps =>
    rw [sizeList_rename_map]
    simpa only [Network.phiExpr, Expr.size, phiPs] using hΦ
  case Xh =>
    intro j hj k hk g hg
    rw [hlen] at hj
    rw [hrlen j hj] at hk
    rw [hAt_ceHs θ A π s lam rl hj hk, List.map_map, getD_finRange_map _ hg, hXb g hg]
    simp only [Function.comp_apply, Expr.vars_rename]
    exact List.map_subset θ (A.vars_blockTermExpr π s lam _ _ _).2
  case Xb =>
    intro g hg
    rw [hXb g hg, prod_getD_phiBs θ N A s hg, List.length_map, Expr.vars_rename]
    exact ⟨(two_pow_length_le_size_tabOf _ _).trans (htab ⟨ρ₀, hρ₀⟩ _),
      List.map_subset θ (N.vars_phiBlockExpr_subset A s _)⟩
  case Tb =>
    intro i hi g hg
    rw [hmk] at hi
    rw [hTbs i hi g hg, hXb g hg]
    refine ⟨by rw [Expr.opDepth_rename]; rfl, by rw [Expr.size_rename]; exact htab _ _, ?_⟩
    rw [Expr.vars_rename]
    exact List.map_subset θ fun v hv => hv
  case val2 =>
    intro i hi g hg σ
    rw [hmk] at hi
    rw [hlen, prod_getD_phiBs θ N A s hg, hks i hi,
      getD_hwIL_ce θ A π s lam os rl rhos[i].1 (mem_rl_of_records A s lam hrl _) hg, hTbs i hi g hg,
      ← rename_prod]
    change Expr.eval σ ((Expr.mul (N.phiBlockExpr A s ⟨g, hg⟩) (.prod (os.map fun ω =>
      A.blockTermExpr π s lam ω (rhos[i].1 ω) ⟨g, hg⟩))).rename θ) = _
    rw [Expr.eval_rename, Expr.eval_rename, eval_block_lhsL N A hos π hπ s lam,
      N.eval_terminal_tab A π hπ]
  have eL : (Expr.mul N.phiExpr (.mul (.const A.globalSign) (coeffExprL A os lam))).rename θ =
      mul (prod ((phiPs N).map (Expr.rename θ))) (mul (const A.globalSign)
        (prod ((os.map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ)))) := by
    simp only [Expr.rename, Network.phiExpr, coeffExprL, Expr.renameList_eq_map, phiPs]
  have eR : (toExprL (N.terminalRep A π s lam) rhos).rename θ =
      sum ((List.range (ceKs A s lam os rl rhos).length).map fun i =>
        mul (const (A.globalSign * signL ((ceHs A π s lam os rl).map
          (List.map (List.map (Expr.rename θ)))).length (ceSgs A π s os rl)
            ((ceKs A s lam os rl rhos).getD i [])))
          (tabsL ℓ ((leafTbs θ N A π s lam rhos).getD i []))) := by
    rw [hlen, ceKs, leafTbs, map_range_getD₂ rhos (fun ρ => os.map fun ω => (rl ω).idxOf (ρ.1 ω))
      (fun ρ => ((List.finRange ℓ).map ((N.terminalRep A π s lam).tabExpr ρ)).map (Expr.rename θ))
      [] [] (fun r T => mul (const (A.globalSign * signL os.length (ceSgs A π s os rl) r))
        (tabsL ℓ T)), toExprL, rename_sum, List.map_map]
    refine congrArg sum (List.map_congr_left fun ρ _ => ?_)
    have hm := mem_rl_of_records A s lam hrl ρ
    rw [signL_ce A π s hos rl ρ.1 hm, tabsL]
    have h := map_range_getD (((List.finRange ℓ).map ((N.terminalRep A π s lam).tabExpr ρ)).map
      (Expr.rename θ)) (const 0) id (n := ℓ) (by simp)
    simp only [id, List.map_id] at h
    rw [h]
    simp only [Function.comp_apply, BlockProduct.termExpr, Expr.rename, Expr.renameList_eq_map]
    rfl
  rw [eL, eR]
  exact key

/-- **The terminal representation of a leaf with records, with the list named.** -/
@[blueprint "uni:mt2-leaf-expand"
  (statement := /-- \textbf{The terminal representation of a leaf with records, with the list
    named} (\texttt{leaf\_expand} on enumerations $o$, $\mathbf r_\omega$, $\mathbf r$): there is
    a polynomially bounded $p$ such that the generator at $\theta=\mathrm{id}$ realizes the
    library's judgement, with the representation's expression over $\mathbf r$, with cost
    $p(B)$. -/)]
theorem LRealizes.leaf_expand : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] (N : Network U V E) (d ℓ : ℕ)
    (A : Atlas.Atlas N.toBigraph d ℓ) (os : List A.Orbit), Uniform.Side.IsEnum os →
    ∀ (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))),
    (∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (lam ω)) (rl ω)) →
    ∀ (rhos : List ↥(A.records s lam)), Uniform.Side.IsEnum rhos →
    ∀ (c B : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → (∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).Nonempty) →
    8 ≤ c → 2 ^ 2 ^ (d + 1) ≤ B → Fintype.card A.Orbit ≤ B → ℓ ≤ B →
    Fintype.card ↥(A.records s lam) ≤ B → N.phiExpr.size ≤ B →
    (∀ ω, (A.orbitCoeffExpr ω (lam ω)).size ≤ B) →
    (∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B) →
    (∀ ρ g, ((N.terminalRep A π s lam).tabExpr ρ g).size ≤ B) →
    LRealizes (L.leaf.genR id N A π s lam os rl rhos) H c (p B)
      ([] ⟹ᶜ [.eq (.mul N.phiExpr (.mul (.const A.globalSign) (coeffExprL A os lam)))
        (toExprL (N.terminalRep A π s lam) rhos)]) :=
  ⟨leafCost, leafCost_polyBdd, fun U V E _ _ _ _ _ _ _ _ _ N d ℓ A os hos π s lam rl hrl rhos
    hrhos c B H hπ hne hc hT hn hL hR hΦ hA hh htab => by
    have h := LRealizes.leaf_expand_rename N A hos π s lam hrl hrhos id (H := H) hπ hne hc hT hn
      hL hR hΦ hA hh htab
    rwa [rename_id', rename_id'] at h⟩

example : type_of% @leaf_expand.{u₁, u₂, u₃} := by
  obtain ⟨p, hp, h⟩ := LRealizes.leaf_expand.{u₁, u₂, u₃}
  refine ⟨p, hp, fun U V E _ _ _ _ _ _ _ _ _ N d L A _ π s lam _ c B H hπ hne hc hT hn hL hR hΦ hA
    hh htab => ?_⟩
  exact (h U V E N d L A (enum A.Orbit) (isEnum_enum _) π s lam
    (fun ω => (orbitRecs (ω.signature.dirIndex s) (lam ω)).toList) (fun ω => isEnumOf_toList _)
    (enum _) (isEnum_enum _) c B H hπ hne hc hT hn hL hR hΦ hA hh htab).derives

end LeafSemantic

end Certified

end TC0SubExp
