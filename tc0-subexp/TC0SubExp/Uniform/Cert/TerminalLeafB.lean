import TC0SubExp.Uniform.Cert.TerminalLeaf

/-!
# The expansion of a leaf over its records with its lists named (stage U5, part MT2)

The three producing statements of `Certified/TerminalLeaf.lean` left by part MT
(`coeff_expand`, `block_tables`, `leaf_expand`) with the list of flat first-order steps named.

* **The list form.** Every derivation is written once for lists of expressions, with every family
  indexed by positions read with `getD`: for the orbits `j < n` the tables `As[j]`, the variables
  `Xs[j]`, for every record `k` of the orbit `j` its sign `sgs[j][k]` and its block terms
  `Hs[j][k]` (one per physical block `g < Lb`); the records of the index as lists of positions
  `ks[i]` (one position per orbit).
* **No order chosen by a proof.** The library sums over `(orbitRecs …).toList` and over the
  enumeration of `Fintype.piFinset`; here the records of every orbit are an explicit list
  `rl ω` (`IsEnumOf`), general distributivity is `LRealizes.prod_sum_list` followed by a
  permutation to the records in the order of an explicit enumeration `rhos` of the records.
* **The statements on explicit lists.** The statements mention `enum A.Orbit` (inside
  `coeffExpr`, `hwExpr`) and `enum ↥(A.records s lam)` (inside the right side, `toExpr`): the
  twins are stated for an enumeration `os` of the orbits and an enumeration `rhos` of the
  records, and the library's statements are recovered at the instances.
* **Renaming.** The semantic generators are the list forms at the data renamed along any
  `θ : E ⊕ E → V'`; the library's form is `θ = id`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

universe u v w u₁ u₂ u₃

/-! ### Lookups and the terms of the records, list form -/

section Lookups

variable {V : Type u}

/-- The sign of the record `k` of the orbit `j`. -/
@[blueprint "uni:mt2-sg-at"
  (statement := /-- The sign $\varepsilon_{j,k}$ of the record $k$ of the orbit $j$ (default
    $1$). -/)]
def sgAt (sgs : List (List ℤ)) (j k : ℕ) : ℤ := (sgs.getD j []).getD k 1

/-- The block terms of the record `k` of the orbit `j`. -/
@[blueprint "uni:mt2-h-at"
  (statement := /-- The list $(h_{j,k,g})_g$ of the block terms of the record $k$ of the orbit
    $j$ (default empty). -/)]
def hAt (Hs : List (List (List (Expr V)))) (j k : ℕ) : List (Expr V) := (Hs.getD j []).getD k []

/-- The term of one record of one orbit. -/
@[blueprint "uni:mt2-rec-t"
  (statement := /-- The term $\underline{\varepsilon}\cdot\prod\mathbf h$ of a record of an
    orbit. -/)]
def recT (s : ℤ) (h : List (Expr V)) : Expr V := mul (const s) (prod h)

/-- The factor lists of the orbits: the terms of their records. -/
@[blueprint "uni:mt2-fac-l"
  (statement := /-- The factor lists of the orbits: for every orbit $j$ the list of the terms
    $\underline{\varepsilon_{j,k}}\cdot\prod_g h_{j,k,g}$ of its records $k$. -/)]
def facL (sgs : List (List ℤ)) (Hs : List (List (List (Expr V)))) : List (List (Expr V)) :=
  (List.range Hs.length).map fun j =>
    (List.range (Hs.getD j []).length).map fun k => recT (sgAt sgs j k) (hAt Hs j k)

/-- The term of a record of the index (one position per orbit). -/
@[blueprint "uni:mt2-rec-term-l"
  (statement := /-- The term $\prod_{j<n}\underline{\varepsilon_{j,r_j}}\cdot\prod_g
    h_{j,r_j,g}$ of a record $r$ of the index, given by one position $r_j$ per orbit. -/)]
def recTermL (n : ℕ) (sgs : List (List ℤ)) (Hs : List (List (List (Expr V)))) (r : List ℕ) :
    Expr V :=
  prod ((List.range n).map fun j => recT (sgAt sgs j (r.getD j 0)) (hAt Hs j (r.getD j 0)))

/-- The sign of a record of the index. -/
@[blueprint "uni:mt2-sign-l"
  (statement := /-- The sign $\prod_{j<n}\varepsilon_{j,r_j}$ of a record $r$ of the index. -/)]
def signL (n : ℕ) (sgs : List (List ℤ)) (r : List ℕ) : ℤ :=
  ((List.range n).map fun j => sgAt sgs j (r.getD j 0)).prod

/-- The product over the blocks of the products over the orbits of the block terms. -/
@[blueprint "uni:mt2-hw-l"
  (statement := /-- The expression $\prod_{g<L}\prod_{j<n}h_{j,r_j,g}$ of a record $r$ of the
    index. -/)]
def hwL (n Lb : ℕ) (Hs : List (List (List (Expr V)))) (r : List ℕ) : Expr V :=
  prod ((List.range Lb).map fun g =>
    prod ((List.range n).map fun j => (hAt Hs j (r.getD j 0)).getD g (const 0)))

end Lookups

/-! ### One record: the signs and the interchange of the products -/

/-- The cost of the derivation of one record at the budget `W`. -/
@[blueprint "uni:mt2-rec-split-cost"
  (statement := /-- The cost of the derivation of one record at the budget $W$ (products of
    products, a closed evaluation, an interchange of two products, a congruence and a
    transitivity). -/)]
def recSplitCost (W : ℕ) : ℕ :=
  13 * (9000 * (W + 1) ^ 2 * (W + 4) + 13 * (2 * W + 4 + 2500 * (W + 1) ^ 4 * (2 * W + 4)))

@[blueprint "uni:mt2-nat-abs-prod-le-one"
  (statement := /-- A product of integers of absolute value at most $1$ has absolute value at
    most $1$. -/)]
theorem natAbs_prod_le_one : ∀ l : List ℤ, (∀ z ∈ l, z.natAbs ≤ 1) → l.prod.natAbs ≤ 1
  | [], _ => by simp
  | z :: l, h => by
    rw [List.prod_cons, Int.natAbs_mul]
    have h1 := h z List.mem_cons_self
    have h2 := natAbs_prod_le_one l fun y hy => h y (List.mem_cons_of_mem _ hy)
    calc z.natAbs * l.prod.natAbs ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

section RecSplit

variable {V : Type u} [DecidableEq V]

namespace L

/-- One record of the index: the signs separated and evaluated, the two products
interchanged. -/
@[blueprint "uni:mt2-rec-split-pack"
  (statement := /-- The pack of one record $r$ of the index, list form: if every list
    $(h_{j,r_j,g})_g$ has $L$ entries of operation depth $0$, the signs have absolute value at
    most $1$, $c\ge4$ and $3n+\sum_j|\prod_g h_{j,r_j,g}|+4\le W$, $n,L\le W$, a list
    realizing $\Rightarrow\prod_j\underline{\varepsilon_{j,r_j}}\cdot\prod_gh_{j,r_j,g}=
    \underline{\prod_j\varepsilon_{j,r_j}}\cdot\prod_g\prod_jh_{j,r_j,g}$. -/)]
def recSplit.pack (n Lb : ℕ) (sgs : List (List ℤ)) (Hs : List (List (List (Expr V))))
    (r : List ℕ) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, 4 ≤ c →
      (∀ j < n, (hAt Hs j (r.getD j 0)).length = Lb) →
      (∀ j < n, ∀ e ∈ hAt Hs j (r.getD j 0), e.opDepth = 0) →
      (∀ j < n, (sgAt sgs j (r.getD j 0)).natAbs ≤ 1) → n ≤ W → Lb ≤ W →
      sizeList ((List.range n).map fun j => prod (hAt Hs j (r.getD j 0))) + 3 * n + 4 ≤ W →
      LRealizes ρ H c (recSplitCost W) ([] ⟹ᶜ [.eq (recTermL n sgs Hs r)
        (mul (const (signL n sgs r)) (hwL n Lb Hs r))])} :=
  ⟨_, fun {H c W} hc hlen hd hsg hn hL hW => by
    have hmap : ((List.range n).map fun j =>
        prod ((List.range Lb).map fun g => (hAt Hs j (r.getD j 0)).getD g (const 0))) =
        (List.range n).map fun j => prod (hAt Hs j (r.getD j 0)) :=
      List.map_congr_left fun j hj => by
        have h := map_range_getD _ (const 0) id (hlen j (List.mem_range.1 hj))
        simp only [id, List.map_id] at h
        rw [h]
    have hsc : sizeList ((List.range n).map fun j => (const (sgAt sgs j (r.getD j 0)) : Expr V))
        ≤ 3 * n := by
      have := Certified.sizeList_map_le (List.range n)
        (fun j => (const (sgAt sgs j (r.getD j 0)) : Expr V)) 3 fun j hj =>
          Atlas.Atlas.size_const_le (hsg j (List.mem_range.1 hj))
      rwa [List.length_range, Nat.mul_comm] at this
    have hsgn : (signL n sgs r).natAbs ≤ 1 := natAbs_prod_le_one _ fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      exact hsg j (List.mem_range.1 hj)
    have hs3 : (const (signL n sgs r) : Expr V).size ≤ 3 := Atlas.Atlas.size_const_le hsgn
    have dC : opDepthList ((List.range n).map fun j =>
        (const (sgAt sgs j (r.getD j 0)) : Expr V)) ≤ 0 :=
      opDepthList_map_le _ _ fun j _ => le_of_eq rfl
    have dH : ∀ j < n, (prod (hAt Hs j (r.getD j 0))).opDepth ≤ 1 := fun j hj => by
      have : opDepthList (hAt Hs j (r.getD j 0)) ≤ 0 :=
        opDepthList_le_iff.2 fun e he => (hd j hj e he).le
      simp only [Expr.opDepth]
      omega
    have dP : opDepthList ((List.range n).map fun j => prod (hAt Hs j (r.getD j 0))) ≤ 1 :=
      opDepthList_map_le _ _ fun j hj => dH j (List.mem_range.1 hj)
    have dG : ∀ g, opDepthList ((List.range n).map fun j =>
        (hAt Hs j (r.getD j 0)).getD g (const 0)) ≤ 0 := fun g =>
      opDepthList_map_le _ _ fun j hj => by
        by_cases hg : g < (hAt Hs j (r.getD j 0)).length
        · rw [List.getD_eq_getElem _ _ hg]
          exact (hd j (List.mem_range.1 hj) _ (List.getElem_mem _)).le
        · rw [List.getD_eq_default _ _ (by omega)]
          rfl
    have dHW : (hwL n Lb Hs r).opDepth ≤ 2 := by
      have : opDepthList ((List.range Lb).map fun g =>
          prod ((List.range n).map fun j => (hAt Hs j (r.getD j 0)).getD g (const 0))) ≤ 1 :=
        opDepthList_map_le _ _ fun g _ => by
          have := dG g
          simp only [Expr.opDepth]
          omega
      simp only [hwL, Expr.opDepth]
      omega
    have b31 := LRealizes.prod_mul_prod₀ (H := H) (c := c) (List.range n)
      (fun j => (const (sgAt sgs j (r.getD j 0)) : Expr V))
      (fun j => prod (hAt Hs j (r.getD j 0))) (W := W) (by omega) (by omega)
    have b32 := LRealizes.closed_eq₀ (H := H) (c := c)
      (prod ((List.range n).map fun j => (const (sgAt sgs j (r.getD j 0)) : Expr V)))
      (const (signL n sgs r)) (W := W)
      (by simp only [Expr.size] at hs3 ⊢; omega)
      (by
        simp only [Expr.vars]
        exact Lists.varsList_eq_nil_iff.2 fun e he => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
          rfl)
      rfl
      (fun σ => by
        simp only [Expr.eval, Expr.evalList_eq_map, List.map_map, signL]
        rfl)
      (by simp only [Expr.opDepth]; omega)
    have b33 := LRealizes.prod_comm₀ (H := H) (c := c) (List.range n) (List.range Lb)
      (fun j g => (hAt Hs j (r.getD j 0)).getD g (const 0)) (d := 0) (W := W)
      (by rw [List.length_range]; exact hn) (by rw [List.length_range]; exact hL)
      (by rw [hmap]; omega)
      (fun j _ g _ => by
        have := dG g
        exact (opDepthList_le_iff.1 this) _ (List.mem_map.2 ⟨j, by assumption, rfl⟩))
      (by omega)
    rw [hmap] at b33
    have b3 := LRealizes.congr_mul₀ b32 b33 (by
      have h1 := dHW
      simp only [hwL, Expr.opDepth] at h1 ⊢
      omega)
    exact b31.eq_trans₀ b3⟩

/-- The generator of one record of the index, list form. -/
@[blueprint "uni:mt2-rec-split-gen"
  (statement := /-- The generator of one record of the index, list form. -/)]
def recSplit.gen (n Lb : ℕ) (sgs : List (List ℤ)) (Hs : List (List (List (Expr V))))
    (r : List ℕ) : List (FStep V) :=
  (recSplit.pack n Lb sgs Hs r).1

end L

end RecSplit

/-! ### The expansion of a coefficient over the records, list form -/

/-- The cost of the expansion of a coefficient at the bound `B` (budget `40 B⁴`). -/
@[blueprint "uni:mt2-coeff-cost"
  (statement := /-- The cost of the expansion of a coefficient over the records at the bound
    $B$: the costs of its steps composed at the budget $W=40B^4$ (one truth table per orbit,
    general distributivity and a permutation, one derivation per record). -/)]
def coeffCost (B : ℕ) : ℕ :=
  13 * (13 * (8 * (40 * B ^ 4 + 1) ^ 2 * (40 * B ^ 4 * (40 * B ^ 4 + 2) + 1) +
    13 * ((B + 1) * (2 * 10 ^ 8 * (40 * B ^ 4 + 2) ^ 4) +
      600 * (40 * B ^ 4 + 1) ^ 2 * (40 * B ^ 4 + 4))) +
    8 * (40 * B ^ 4 + 1) ^ 2 * (recSplitCost (40 * B ^ 4) + 1))

@[blueprint "uni:mt2-coeff-cost-poly"
  (statement := /-- The cost of the expansion of a coefficient is polynomially bounded. -/)]
theorem coeffCost_polyBdd : Order.PolyBdd coeffCost := by
  unfold coeffCost recSplitCost
  polyBdd_tac

section CoeffList

variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
@[blueprint "uni:mt2-length-fac-l"
  (statement := /-- The factor lists: one per orbit; the list of the orbit $j$ has one entry per
    record of $j$, the term of that record. -/)]
theorem facL_getD (sgs : List (List ℤ)) (Hs : List (List (List (Expr V)))) {j : ℕ}
    (hj : j < Hs.length) : (facL sgs Hs).getD j [] =
      (List.range (Hs.getD j []).length).map fun k => recT (sgAt sgs j k) (hAt Hs j k) := by
  rw [facL, getD_map_of_lt _ (by simpa using hj), List.getElem_range]

namespace L

/-- `Certified.coeff_expand` in list form. -/
@[blueprint "uni:mt2-coeff-list-pack"
  (statement := /-- The pack of the expansion of a coefficient over the records, list form: for
    tables $A_j$ with the truth-table identity $A_j=\sum_k\underline{\varepsilon_{j,k}}\cdot
    \prod_gh_{j,k,g}$ on variables $X_j$ ($2^{|X_j|}\le B$), nonempty lists of records with
    $L$ block terms each (depth $0$, size $\le B$), signs $\pm1$ or $0$, records $r_i$ of the
    index given by positions with the expansion a permutation of their terms, $n,L,m\le B$ and
    $c\ge7$: a list realizing $\mathsf{Cert}[c,\mathrm{cost}(B)]\vdash\ \Rightarrow
    \prod_jA_j=\sum_i\underline{\prod_j\varepsilon_{j,r_{i,j}}}\cdot\prod_g\prod_j
    h_{j,r_{i,j},g}$. -/)]
def coeffList.pack (As : List (Expr V)) (Xs : List (List V)) (sgs : List (List ℤ))
    (Hs : List (List (List (Expr V)))) (Lb : ℕ) (ks : List (List ℕ)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c B : ℕ}, 7 ≤ c → 1 ≤ B →
      As.length = Hs.length → (∀ j < Hs.length, Hs.getD j [] ≠ []) →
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
      Hs.length ≤ B → Lb ≤ B → ks.length ≤ B →
      LRealizes ρ H c (coeffCost B) ([] ⟹ᶜ [.eq (prod As)
        (sum ((List.range ks.length).map fun i => mul (const (signL Hs.length sgs (ks.getD i [])))
          (hwL Hs.length Lb Hs (ks.getD i []))))])} :=
  ⟨_, fun {H c B} hc hB hAn hne hH hA hval hks hperm hn hL hm => by
    have p0 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
    have p1 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num) B
    have p2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have p3 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have hLs : (facL sgs Hs).length = Hs.length := by simp [facL]
    /- sizes -/
    have sT : ∀ j < Hs.length, ∀ k < (Hs.getD j []).length,
        (recT (sgAt sgs j k) (hAt Hs j k)).size ≤ B * B + 5 := fun j hj k hk => by
      obtain ⟨h1, h2, h3⟩ := hH j hj k hk
      have h4 := Certified.sizeList_map_le (hAt Hs j k) id B fun e he => (h3 e he).2.1
      rw [List.map_id, h1] at h4
      have h5 := Nat.mul_le_mul_right B hL
      have h6 := Atlas.Atlas.size_const_le (X := V) h2
      simp only [recT, Expr.size] at h6 ⊢
      omega
    have sR : ∀ i < ks.length, (recTermL Hs.length sgs Hs (ks.getD i [])).size
        ≤ B * (B * B + 5) + 1 := fun i hi => by
      have h1 := Certified.sizeList_map_le (List.range Hs.length)
        (fun j => recT (sgAt sgs j ((ks.getD i []).getD j 0)) (hAt Hs j ((ks.getD i []).getD j 0)))
        (B * B + 5) fun j hj => sT j (List.mem_range.1 hj) _ (hks i hi j (List.mem_range.1 hj))
      rw [List.length_range] at h1
      have h2 := Nat.mul_le_mul_right (B * B + 5) hn
      simp only [recTermL, Expr.size]
      omega
    have sTs : sizeList ((List.range ks.length).map fun i => recTermL Hs.length sgs Hs
        (ks.getD i [])) ≤ 7 * B ^ 4 := by
      have h1 := Certified.sizeList_map_le (List.range ks.length)
        (fun i => recTermL Hs.length sgs Hs (ks.getD i [])) (B * (B * B + 5) + 1)
        fun i hi => sR i (List.mem_range.1 hi)
      rw [List.length_range] at h1
      have h2 := Nat.mul_le_mul_right (B * (B * B + 5) + 1) hm
      have h3 : B * (B * (B * B + 5) + 1) ≤ 7 * B ^ 4 := by nlinarith
      omega
    have sCh := Lists.sizeList_perm hperm
    have hneL : ∀ C ∈ facL sgs Hs, C ≠ [] := fun C hC => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hC
      have := hne j (List.mem_range.1 hj)
      intro h
      have h2 := congrArg List.length h
      simp only [List.length_map, List.length_range, List.length_nil] at h2
      exact this (List.eq_nil_of_length_eq_zero h2)
    have hsums := sizeList_sums_le_choices hneL
    have sS : ∀ j < Hs.length, (sum ((facL sgs Hs).getD j [])).size ≤ 14 * B ^ 4 := fun j hj => by
      have h1 := size_le_sizeList (List.mem_map_of_mem (f := sum)
        (getD_mem_of_lt (l := facL sgs Hs) (by rw [hLs]; exact hj) []))
      omega
    /- operation depths -/
    have dT : ∀ j < Hs.length, ∀ k < (Hs.getD j []).length,
        (recT (sgAt sgs j k) (hAt Hs j k)).opDepth ≤ 2 := fun j hj k hk => by
      have : opDepthList (hAt Hs j k) ≤ 0 :=
        opDepthList_le_iff.2 fun e he => ((hH j hj k hk).2.2 e he).1.le
      simp only [recT, Expr.opDepth]
      omega
    have dL : ∀ C ∈ facL sgs Hs, ∀ e ∈ C, e.opDepth ≤ 2 := fun C hC e he => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hC
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      exact dT j (List.mem_range.1 hj) k (List.mem_range.1 hk)
    have dS : ∀ j < Hs.length, (sum ((facL sgs Hs).getD j [])).opDepth ≤ 3 := fun j hj => by
      have : opDepthList ((facL sgs Hs).getD j []) ≤ 2 := opDepthList_le_iff.2 fun e he =>
        dL _ (getD_mem_of_lt (l := facL sgs Hs) (by rw [hLs]; exact hj) []) e he
      simp only [Expr.opDepth]
      omega
    have dP : opDepthList ((choices (facL sgs Hs)).map prod) ≤ 3 :=
      opDepthList_map_le _ _ fun r hr => by
        have := opDepth_mem_choices dL r hr
        simp only [Expr.opDepth]
        omega
    have dR : ∀ i < ks.length, (recTermL Hs.length sgs Hs (ks.getD i [])).opDepth ≤ 3 :=
      fun i hi => by
        have : opDepthList ((List.range Hs.length).map fun j => recT (sgAt sgs j
            ((ks.getD i []).getD j 0)) (hAt Hs j ((ks.getD i []).getD j 0))) ≤ 2 :=
          opDepthList_map_le _ _ fun j hj =>
            dT j (List.mem_range.1 hj) _ (hks i hi j (List.mem_range.1 hj))
        simp only [recTermL, Expr.opDepth]
        omega
    have dHW : ∀ i < ks.length, (mul (const (signL Hs.length sgs (ks.getD i [])))
        (hwL Hs.length Lb Hs (ks.getD i []))).opDepth ≤ 3 := fun i hi => by
      have : ∀ g, opDepthList ((List.range Hs.length).map fun j =>
          (hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0)) ≤ 0 := fun g =>
        opDepthList_map_le _ _ fun j hj => by
          have hj := List.mem_range.1 hj
          by_cases hg : g < (hAt Hs j ((ks.getD i []).getD j 0)).length
          · rw [List.getD_eq_getElem _ _ hg]
            exact ((hH j hj _ (hks i hi j hj)).2.2 _ (List.getElem_mem _)).1.le
          · rw [List.getD_eq_default _ _ (by omega)]
            rfl
      have : opDepthList ((List.range Lb).map fun g => prod ((List.range Hs.length).map fun j =>
          (hAt Hs j ((ks.getD i []).getD j 0)).getD g (const 0))) ≤ 1 :=
        opDepthList_map_le _ _ fun g _ => by
          have := this g
          simp only [Expr.opDepth]
          omega
      simp only [hwL, Expr.opDepth]
      omega
    /- (1) the truth table of every orbit -/
    have B1 := LRealizes.congr_prod₀ (H := H) (c := c) (List.range Hs.length)
      (fun j => As.getD j (const 0)) (fun j => sum ((facL sgs Hs).getD j []))
      (fun j => L.ttEq₀.gen (Xs.getD j []) (As.getD j (const 0)) (sum ((facL sgs Hs).getD j [])))
      (W := 40 * B ^ 4) (by rw [List.length_range]; omega)
      (fun j hj => by
        have hj := List.mem_range.1 hj
        obtain ⟨a1, a2, a3, a4⟩ := hA j hj
        exact LRealizes.tt_eq₀ _ _ _ (W := 40 * B ^ 4) (by omega)
          (by have := sS j hj; omega) a3
          (by
            rw [facL_getD sgs Hs hj]
            simp only [Expr.vars]
            refine varsList_map_subset _ _ _ fun k hk => ?_
            have hk := List.mem_range.1 hk
            simp only [recT, Expr.vars, List.nil_append]
            simpa using varsList_map_subset (hAt Hs j k) id _
              fun e he => ((hH j hj k hk).2.2 e he).2.2)
          (hval j hj)
          (by have := dS j hj; omega))
      (by
        have h1 : opDepthList ((List.range Hs.length).map fun j =>
            sum ((facL sgs Hs).getD j [])) ≤ 3 :=
          opDepthList_map_le _ _ fun j hj => dS j (List.mem_range.1 hj)
        have h2 : opDepthList ((List.range Hs.length).map fun j => As.getD j (const 0)) ≤ 0 :=
          opDepthList_map_le _ _ fun j hj => (hA j (List.mem_range.1 hj)).1.le
        omega)
    have hmA := map_range_getD As (const 0) id hAn
    simp only [id, List.map_id] at hmA
    rw [hmA] at B1
    /- (2) general distributivity, and the order of the records -/
    have B2a := LRealizes.prod_sum_list (H := H) (c := c) (d := 2) (by omega) (facL sgs Hs) hneL
      dL (40 * B ^ 4) (by omega)
    have hmS := map_range_getD (facL sgs Hs) [] sum hLs
    rw [← hmS] at B2a
    have B2b := LRealizes.sum_perm₀ (H := H) (c := c) hperm (W := 40 * B ^ 4) (by omega)
      (by omega)
    /- (3) every record -/
    have B3 := LRealizes.congr_sum₀ (H := H) (c := c) (List.range ks.length)
      (fun i => recTermL Hs.length sgs Hs (ks.getD i []))
      (fun i => mul (const (signL Hs.length sgs (ks.getD i [])))
        (hwL Hs.length Lb Hs (ks.getD i [])))
      (fun i => L.recSplit.gen Hs.length Lb sgs Hs (ks.getD i [])) (W := 40 * B ^ 4)
      (by rw [List.length_range]; omega)
      (fun i hi => by
        have hi := List.mem_range.1 hi
        refine (L.recSplit.pack Hs.length Lb sgs Hs (ks.getD i [])).2 (W := 40 * B ^ 4) (by omega)
          (fun j hj => (hH j hj _ (hks i hi j hj)).1)
          (fun j hj e he => ((hH j hj _ (hks i hi j hj)).2.2 e he).1)
          (fun j hj => (hH j hj _ (hks i hi j hj)).2.1) (by omega) (by omega) ?_
        have h1 := Certified.sizeList_map_le (List.range Hs.length)
          (fun j => prod (hAt Hs j ((ks.getD i []).getD j 0))) (B * B + 1) fun j hj => by
            have hj := List.mem_range.1 hj
            obtain ⟨h2, -, h3⟩ := hH j hj _ (hks i hi j hj)
            have h4 := Certified.sizeList_map_le (hAt Hs j ((ks.getD i []).getD j 0)) id B
              fun e he => (h3 e he).2.1
            rw [List.map_id, h2] at h4
            have h5 := Nat.mul_le_mul_right B hL
            simp only [Expr.size]
            omega
        rw [List.length_range] at h1
        have h2 := Nat.mul_le_mul_right (B * B + 1) hn
        have h3 : B * (B * B + 1) ≤ 2 * B ^ 4 := by nlinarith
        omega)
      (by
        have h1 : opDepthList ((List.range ks.length).map fun i =>
            recTermL Hs.length sgs Hs (ks.getD i [])) ≤ 3 :=
          opDepthList_map_le _ _ fun i hi => dR i (List.mem_range.1 hi)
        have h2 : opDepthList ((List.range ks.length).map fun i =>
            mul (const (signL Hs.length sgs (ks.getD i []))) (hwL Hs.length Lb Hs (ks.getD i [])))
            ≤ 3 := opDepthList_map_le _ _ fun i hi => dHW i (List.mem_range.1 hi)
        omega)
    refine ((B1.eq_trans₀ (B2a.eq_trans₀ B2b)).eq_trans₀ B3).mono_cost ?_
    have hn' : (facL sgs Hs).length + 1 ≤ B + 1 := by omega
    unfold coeffCost
    gcongr⟩

/-- The generator of the expansion of a coefficient, list form. -/
@[blueprint "uni:mt2-coeff-list-gen"
  (statement := /-- The generator of the expansion of a coefficient over the records, list
    form: a function of $(A_j)_j$, $(X_j)_j$, $(\varepsilon_{j,k})$, $(h_{j,k,g})$, $L$ and the
    records $(r_i)_i$ only. -/)]
def coeffList.gen (As : List (Expr V)) (Xs : List (List V)) (sgs : List (List ℤ))
    (Hs : List (List (List (Expr V)))) (Lb : ℕ) (ks : List (List ℕ)) : List (FStep V) :=
  (coeffList.pack As Xs sgs Hs Lb ks).1

end L

end CoeffList

/-! ### The truth tables of the physical blocks, list form -/

/-- The cost of the truth tables of the physical blocks at the bound `B` (budget `40 B⁴`). -/
@[blueprint "uni:mt2-block-cost"
  (statement := /-- The cost of the truth tables of the physical blocks at the bound $B$: the
    costs of its steps composed at the budget $W=40B^4$. -/)]
def blockCost (B : ℕ) : ℕ :=
  13 * (13 * (13 * (phiCost (40 * B ^ 4) + (4 * (40 * B ^ 4) + 4)) +
    9 * (9000 * (40 * B ^ 4 + 1) ^ 2 * (40 * B ^ 4 + 4))) +
    8 * (40 * B ^ 4 + 1) ^ 2 * (40 * B ^ 4 * (40 * B ^ 4 + 2) + 1))

@[blueprint "uni:mt2-block-cost-poly"
  (statement := /-- The cost of the truth tables of the physical blocks is polynomially
    bounded. -/)]
theorem blockCost_polyBdd : Order.PolyBdd blockCost := by
  unfold blockCost phiCost
  polyBdd_tac

section BlockList

variable {V : Type u} [DecidableEq V]

namespace L

/-- `Certified.block_tables` in list form. -/
@[blueprint "uni:mt2-block-list-pack"
  (statement := /-- The pack of the truth tables of the physical blocks, list form: for a flat
    product $\mathbf p$ of predicate tables permuted onto the lists $\mathbf b_g$ of the blocks
    $g<L$, lists $\mathbf h_g$ of block terms, tables $T_g$ on variables $X_g$ with the
    truth-table identity $\prod\mathbf b_g\cdot\prod\mathbf h_g=T_g$, all entries of depth $0$
    and size $\le B$, $|\mathbf p|+1,L,|\mathbf h_g|,2^{|X_g|}\le B$ and $c\ge5$: a list
    realizing $\mathsf{Cert}[c,\mathrm{cost}(B)]\vdash\ \Rightarrow\prod\mathbf p\cdot
    \prod_g\prod\mathbf h_g=\prod_gT_g$. -/)]
def blockList.pack (ps : List (Expr V)) (bs hw : List (List (Expr V))) (Xb : List (List V))
    (Tb : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c B : ℕ}, 5 ≤ c → 1 ≤ B →
      ps.Perm ((List.range bs.length).flatMap fun g => bs.getD g []) →
      (∀ e ∈ ps, e.opDepth = 0) → sizeList ps + 1 ≤ B → bs.length ≤ B →
      (∀ g < bs.length, (hw.getD g []).length ≤ B ∧
        ∀ e ∈ hw.getD g [], e.opDepth = 0 ∧ e.size ≤ B ∧ e.vars ⊆ Xb.getD g []) →
      (∀ g < bs.length, (Tb.getD g (const 0)).opDepth = 0 ∧ (Tb.getD g (const 0)).size ≤ B ∧
        (Tb.getD g (const 0)).vars ⊆ Xb.getD g [] ∧ 2 ^ (Xb.getD g []).length ≤ B ∧
        (prod (bs.getD g [])).vars ⊆ Xb.getD g []) →
      (∀ g < bs.length, ∀ σ : V → Bool, (mul (prod (bs.getD g [])) (prod (hw.getD g []))).eval σ
        = (Tb.getD g (const 0)).eval σ) →
      LRealizes ρ H c (blockCost B) ([] ⟹ᶜ [.eq
        (mul (prod ps) (prod ((List.range bs.length).map fun g => prod (hw.getD g []))))
        (prod ((List.range bs.length).map fun g => Tb.getD g (const 0)))])} :=
  ⟨_, fun {H c B} hc hB hperm hdps hps hLb hhw hTb hval => by
    have p0 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ hB
    have p1 : B ≤ B ^ 4 := Nat.le_self_pow (by norm_num) B
    have p2 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    have p3 : B ^ 3 ≤ B ^ 4 := Nat.pow_le_pow_right hB (by norm_num)
    /- sizes -/
    have hs := Lists.sizeList_perm hperm
    have sB : ∀ g < bs.length, sizeList (bs.getD g []) ≤ B := fun g hg => by
      have := sizeList_le_sizeList_flatMap (List.range bs.length) (fun g => bs.getD g [])
        (List.mem_range.2 hg)
      omega
    have sH : ∀ g < bs.length, (prod (hw.getD g [])).size ≤ B * B + 1 := fun g hg => by
      obtain ⟨h1, h2⟩ := hhw g hg
      have h3 := Certified.sizeList_map_le (hw.getD g []) id B fun e he => (h2 e he).2.1
      rw [List.map_id] at h3
      have h4 := Nat.mul_le_mul_right B h1
      simp only [Expr.size]
      omega
    have sHW : sizeList ((List.range bs.length).map fun g => prod (hw.getD g [])) ≤ 2 * B ^ 4 := by
      have h1 := Certified.sizeList_map_le (List.range bs.length)
        (fun g => prod (hw.getD g [])) (B * B + 1) fun g hg => sH g (List.mem_range.1 hg)
      rw [List.length_range] at h1
      have h2 := Nat.mul_le_mul_right (B * B + 1) hLb
      have h3 : B * (B * B + 1) ≤ 2 * B ^ 4 := by nlinarith
      omega
    have sBl : sizeList ((List.range bs.length).map fun g => prod (bs.getD g [])) ≤ 2 * B := by
      rw [Cert.sizeList_map_prod_eq, List.length_range]
      omega
    /- operation depths -/
    have dB : ∀ g < bs.length, (prod (bs.getD g [])).opDepth ≤ 1 := fun g hg => by
      have : opDepthList (bs.getD g []) ≤ 0 := opDepthList_le_iff.2 fun e he =>
        (hdps e (hperm.symm.subset (List.mem_flatMap.2 ⟨g, List.mem_range.2 hg, he⟩))).le
      simp only [Expr.opDepth]
      omega
    have dH : ∀ g < bs.length, (prod (hw.getD g [])).opDepth ≤ 1 := fun g hg => by
      have : opDepthList (hw.getD g []) ≤ 0 :=
        opDepthList_le_iff.2 fun e he => ((hhw g hg).2 e he).1.le
      simp only [Expr.opDepth]
      omega
    have dps0 : opDepthList ps ≤ 0 := opDepthList_le_iff.2 fun e he => (hdps e he).le
    have dps : (prod ps).opDepth ≤ 1 := by
      simp only [Expr.opDepth]
      omega
    have dBl : opDepthList ((List.range bs.length).map fun g => prod (bs.getD g [])) ≤ 1 :=
      opDepthList_map_le _ _ fun g hg => dB g (List.mem_range.1 hg)
    have dHl : opDepthList ((List.range bs.length).map fun g => prod (hw.getD g [])) ≤ 1 :=
      opDepthList_map_le _ _ fun g hg => dH g (List.mem_range.1 hg)
    /- the predicates regrouped by block -/
    have q1 := (L.phiList.pack ps bs).2 (H := H) (c := c) (W := 40 * B ^ 4) (by omega) hperm hdps
      (by omega)
    have q1' := LRealizes.mul_right₀ (prod ((List.range bs.length).map fun g =>
      prod (hw.getD g []))) (W := 40 * B ^ 4) (by simp only [Expr.size]; omega) q1
      (by simp only [Expr.opDepth]; omega)
    have q2 := LRealizes.prod_mul_prod₀ (H := H) (c := c) (List.range bs.length)
      (fun g => prod (bs.getD g [])) (fun g => prod (hw.getD g [])) (W := 40 * B ^ 4)
      (by omega) (by omega)
    /- the truth table of every block -/
    have q3 := LRealizes.congr_prod₀ (H := H) (c := c) (List.range bs.length)
      (fun g => mul (prod (bs.getD g [])) (prod (hw.getD g []))) (fun g => Tb.getD g (const 0))
      (fun g => L.ttEq₀.gen (Xb.getD g []) (mul (prod (bs.getD g [])) (prod (hw.getD g [])))
        (Tb.getD g (const 0))) (W := 40 * B ^ 4) (by rw [List.length_range]; omega)
      (fun g hg => by
        have hg := List.mem_range.1 hg
        obtain ⟨t1, t2, t3, t4, t5⟩ := hTb g hg
        exact LRealizes.tt_eq₀ _ _ _ (W := 40 * B ^ 4) (by omega)
          (by
            have h1 := sB g hg
            have h2 := sH g hg
            have h3 : B * B ≤ B ^ 4 := by nlinarith
            simp only [Expr.size] at h2 ⊢
            omega)
          (by
            simp only [Expr.vars]
            refine List.append_subset.2 ⟨?_, ?_⟩
            · simpa only [Expr.vars] using t5
            · simpa using varsList_map_subset (hw.getD g []) id _
                fun e he => ((hhw g hg).2 e he).2.2)
          t3 (hval g hg)
          (by
            have h1 := dB g hg
            have h2 := dH g hg
            simp only [Expr.opDepth] at h1 h2 ⊢
            omega))
      (by
        have h1 : opDepthList ((List.range bs.length).map fun g =>
            mul (prod (bs.getD g [])) (prod (hw.getD g []))) ≤ 2 :=
          opDepthList_map_le _ _ fun g hg => by
            have h1 := dB g (List.mem_range.1 hg)
            have h2 := dH g (List.mem_range.1 hg)
            simp only [Expr.opDepth] at h1 h2 ⊢
            omega
        have h2 : opDepthList ((List.range bs.length).map fun g => Tb.getD g (const 0)) ≤ 0 :=
          opDepthList_map_le _ _ fun g hg => (hTb g (List.mem_range.1 hg)).1.le
        omega)
    exact ((q1'.eq_trans₀ q2.eq_symm₀).eq_trans₀ q3).mono_cost
      (le_of_eq (by unfold blockCost; ring))⟩

/-- The generator of the truth tables of the physical blocks, list form. -/
@[blueprint "uni:mt2-block-list-gen"
  (statement := /-- The generator of the truth tables of the physical blocks, list form. -/)]
def blockList.gen (ps : List (Expr V)) (bs hw : List (List (Expr V))) (Xb : List (List V))
    (Tb : List (Expr V)) : List (FStep V) :=
  (blockList.pack ps bs hw Xb Tb).1

end L

end BlockList

/-! ### The data of an atlas, and the semantic twin of `coeff_expand` -/

section CoeffSemantic

open Atlas Kernel

@[blueprint "uni:mt2-is-enum-length"
  (statement := /-- An enumeration of a finite type has as many entries as the type. -/)]
theorem isEnum_length_eq {α : Type*} [Fintype α] {l : List α} (hl : Uniform.Side.IsEnum l) :
    l.length = Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup hl.1, hl.toFinset_eq, Finset.card_univ]

@[blueprint "uni:mt2-nat-abs-orbit-rec-sign"
  (statement := /-- The sign of a record of one orbit is $\pm1$. -/)]
theorem natAbs_orbitRecSign_le {D : ℕ} (o : Option (Fin D))
    (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (r : OrbitRec D) :
    (orbitRecSign o π r).natAbs ≤ 1 := by
  unfold orbitRecSign
  cases o with
  | none => simp
  | some i => simp

variable {U V E : Type*} {G : Bigraph U V E} {d ℓ : ℕ} [Fintype E] [FinEnum E] [DecidableEq E]

/-- The products over the blocks of the products over a list of the orbits of the block
terms of a record. -/
@[blueprint "uni:mt2-hw-expr-l"
  (statement := /-- The expression $\prod_{g\in[L]}\prod_{\omega\in o}h_{\omega,\rho_\omega,g}$
    of a record $\rho$, for a list $o$ of the orbits. -/)]
noncomputable def hwExprL (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (ρ : A.Record) : Expr (E ⊕ E) :=
  .prod ((List.finRange ℓ).map fun g => .prod (os.map fun ω => A.blockTermExpr π s lam ω (ρ ω) g))

@[blueprint "uni:mt2-hw-expr-l-enum"
  (statement := /-- At the enumeration of the orbits it is the library's expression. -/)]
theorem hwExprL_enum (A : Atlas.Atlas G d ℓ) [FinEnum A.Orbit]
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) : hwExprL A π s lam (enum A.Orbit) ρ = A.hwExpr π s lam ρ := rfl

/-- The right side of the expansion of a coefficient over an explicit list of records. -/
@[blueprint "uni:mt2-coeff-rhs-l"
  (statement := /-- The right side
    $\sum_{\rho\in\mathbf r}\underline{\operatorname{sgn}(\rho)}\cdot\prod_g\prod_{\omega\in o}
    h_{\omega,\rho_\omega,g}$ for lists $o$ of the orbits and $\mathbf r$ of the records. -/)]
noncomputable def coeffRhsL (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (rhos : List ↥(A.records s lam)) : Expr (E ⊕ E) :=
  .sum (rhos.map fun ρ => .mul (.const (A.recordSign π s ρ.1)) (hwExprL A π s lam os ρ.1))

/-- The signs of the records of every orbit of a list. -/
@[blueprint "uni:mt2-ce-sgs"
  (statement := /-- For a list $o$ of orbits and lists $\mathbf r_\omega$ of records of every
    orbit: the signs of these records. -/)]
def ceSgs (A : Atlas.Atlas G d ℓ) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (os : List A.Orbit) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) :
    List (List ℤ) :=
  os.map fun ω => (rl ω).map (orbitRecSign (ω.signature.dirIndex s) (π (A.orbitDim ω)))

/-- The block terms of the records of every orbit of a list. -/
@[blueprint "uni:mt2-ce-hs"
  (statement := /-- For a list $o$ of orbits and lists $\mathbf r_\omega$ of records of every
    orbit: the lists $(h_{\omega,r,g})_{g\in[L]}$, $r\in\mathbf r_\omega$. -/)]
noncomputable def ceHs (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) :
    List (List (List (Expr (E ⊕ E)))) :=
  os.map fun ω => (rl ω).map fun r => (List.finRange ℓ).map (A.blockTermExpr π s lam ω r)

/-- The records of the index as lists of positions. -/
@[blueprint "uni:mt2-ce-ks"
  (statement := /-- The records $\rho\in\mathbf r$ of the index as lists of positions: the
    position of $\rho_\omega$ in $\mathbf r_\omega$, $\omega\in o$. -/)]
def ceKs (A : Atlas.Atlas G d ℓ) (s : Fin d) (lam : A.Index) (os : List A.Orbit)
    (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) (rhos : List ↥(A.records s lam)) :
    List (List ℕ) :=
  rhos.map fun ρ => os.map fun ω => (rl ω).idxOf (ρ.1 ω)

namespace L

/-- The generator of `coeff_expand`, renamed along `θ`. -/
@[blueprint "uni:mt2-coeff-gen-r"
  (statement := /-- The generator of the expansion of a coefficient for an atlas, lists $o$ of
    the orbits, $\mathbf r_\omega$ of the records of every orbit and $\mathbf r$ of the records
    of the index, renamed along $\theta$: the list form at the renamed tables and variables of
    the orbits, the signs and renamed block terms of their records, $L$, and the positions of
    the records. -/)]
noncomputable def coeff.genR {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V')
    (A : Atlas.Atlas G d ℓ) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (lam : A.Index) (os : List A.Orbit)
    (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) (rhos : List ↥(A.records s lam)) :
    List (FStep V') :=
  coeffList.gen ((os.map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ))
    ((os.map A.orbitVars).map (List.map θ)) (ceSgs A π s os rl)
    ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))) ℓ (ceKs A s lam os rl rhos)

end L

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "uni:mt2-sg-at-ce"
  (statement := /-- The sign of the record $k$ of the orbit $o_j$ is
    $\operatorname{sgn}(\mathbf r_{o_j}[k])$. -/)]
theorem sgAt_ceSgs (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) {os : List A.Orbit}
    (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) {j k : ℕ} (hj : j < os.length)
    (hk : k < (rl os[j]).length) :
    sgAt (ceSgs A π s os rl) j k =
      orbitRecSign (os[j].signature.dirIndex s) (π (A.orbitDim os[j])) (rl os[j])[k] := by
  rw [sgAt, ceSgs, getD_map_of_lt _ hj, getD_map_of_lt _ hk]

@[blueprint "uni:mt2-getd-ce-hs"
  (statement := /-- The renamed records of the orbit $o_j$: their lists of renamed block
    terms. -/)]
theorem getD_ceHs {V' : Type w} (θ : E ⊕ E → V') (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    {os : List A.Orbit} (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) {j : ℕ}
    (hj : j < os.length) :
    ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))).getD j [] =
      (rl os[j]).map fun r =>
        ((List.finRange ℓ).map (A.blockTermExpr π s lam os[j] r)).map (Expr.rename θ) := by
  rw [ceHs, List.map_map, getD_map_of_lt _ hj]
  simp only [Function.comp_def, List.map_map]

@[blueprint "uni:mt2-h-at-ce"
  (statement := /-- The renamed block terms of the record $k$ of the orbit $o_j$. -/)]
theorem hAt_ceHs {V' : Type w} (θ : E ⊕ E → V') (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    {os : List A.Orbit} (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) {j k : ℕ}
    (hj : j < os.length) (hk : k < (rl os[j]).length) :
    hAt ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))) j k =
      ((List.finRange ℓ).map (A.blockTermExpr π s lam os[j] (rl os[j])[k])).map
        (Expr.rename θ) := by
  rw [hAt, getD_ceHs θ A π s lam rl hj, getD_map_of_lt _ hk]

@[blueprint "uni:mt2-length-ce-hs"
  (statement := /-- The lists of the renamed records: one per orbit of $o$, with
    $|\mathbf r_{o_j}|$ entries. -/)]
theorem length_ceHs {V' : Type w} (θ : E ⊕ E → V') (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) :
    ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))).length = os.length := by
  simp [ceHs]

@[blueprint "uni:mt2-rec-t-ce"
  (statement := /-- The term of the record $k$ of the orbit $o_j$, from the renamed data, is the
    renamed term $\underline{\operatorname{sgn}(r)}\cdot\prod_gh_{o_j,r,g}$,
    $r=\mathbf r_{o_j}[k]$. -/)]
theorem recT_ce {V' : Type w} (θ : E ⊕ E → V') (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    {os : List A.Orbit} (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) {j k : ℕ}
    (hj : j < os.length) (hk : k < (rl os[j]).length) :
    recT (sgAt (ceSgs A π s os rl) j k)
        (hAt ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))) j k) =
      (A.recTermExpr π s lam os[j] (rl os[j])[k]).rename θ := by
  rw [sgAt_ceSgs A π s rl hj hk, hAt_ceHs θ A π s lam rl hj hk]
  simp only [recT, Atlas.Atlas.recTermExpr, Expr.rename, Expr.renameList_eq_map]

@[blueprint "uni:mt2-fac-l-ce"
  (statement := /-- The factor lists from the renamed data are the renamed lists of the terms of
    the records of the orbits. -/)]
theorem facL_ce {V' : Type w} (θ : E ⊕ E → V') (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) :
    facL (ceSgs A π s os rl) ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ))))
      = os.map fun ω => ((rl ω).map (A.recTermExpr π s lam ω)).map (Expr.rename θ) := by
  refine List.ext_getElem (by simp [facL, ceHs]) fun j h1 h2 => ?_
  have hj : j < os.length := by simpa using h2
  simp only [facL, List.getElem_map, List.getElem_range]
  rw [getD_ceHs θ A π s lam rl hj]
  refine List.ext_getElem (by simp) fun k h3 h4 => ?_
  have hk : k < (rl os[j]).length := by simpa using h3
  simp only [List.getElem_map, List.getElem_range]
  exact recT_ce θ A π s lam rl hj hk


@[blueprint "uni:mt2-eval-rec-sum-l"
  (statement := /-- For an enumerating list $\mathbf r_\omega$ of the records of $\omega$: the
    value of $\sum_{r\in\mathbf r_\omega}\underline{\operatorname{sgn}(r)}\cdot\prod_g
    h_{\omega,r,g}$ is $A_{\omega,\lambda_\omega}(\xi)$. -/)]
theorem eval_recSumL (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ω : A.Orbit) {rl : List (OrbitRec (A.orbitDim ω))}
    (hrl : Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (lam ω)) rl)
    (σ : E ⊕ E → Bool) :
    (Expr.sum (rl.map (A.recTermExpr π s lam ω))).eval σ
      = tagCoeff (A.orbitDim ω) (A.rowLabel ω (endU σ)) (A.colLabel ω (endV σ)) (lam ω) := by
  rw [← A.eval_recSum π hπ s lam ω σ]
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [Finset.sum_map_toList, hrl.sum_eq]

@[blueprint "uni:mt2-rec-term-l-ce"
  (statement := /-- The term of a record $\rho$ (all of whose entries are listed) from the
    renamed data and its positions is the renamed product
    $\prod_{\omega\in o}\underline{\operatorname{sgn}(\rho_\omega)}\cdot\prod_g
    h_{\omega,\rho_\omega,g}$. -/)]
theorem recTermL_ce {V' : Type w} (θ : E ⊕ E → V') (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) (ρ : A.Record)
    (hmem : ∀ ω, ρ ω ∈ rl ω) :
    recTermL os.length (ceSgs A π s os rl)
        ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ))))
        (os.map fun ω => (rl ω).idxOf (ρ ω)) =
      prod (os.map fun ω => (A.recTermExpr π s lam ω (ρ ω)).rename θ) := by
  unfold recTermL
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < os.length := by simpa using h1
  have hk : (rl os[j]).idxOf (ρ os[j]) < (rl os[j]).length :=
    List.idxOf_lt_length_iff.2 (hmem _)
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_map_of_lt _ hj, recT_ce θ A π s lam rl hj hk, List.getElem_idxOf hk]

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "uni:mt2-sign-l-ce"
  (statement := /-- The sign of a record from the signs of the orbits and its positions is
    $\operatorname{sgn}(\rho)$. -/)]
theorem signL_ce (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) {os : List A.Orbit}
    (hos : Uniform.Side.IsEnum os) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω)))
    (ρ : A.Record) (hmem : ∀ ω, ρ ω ∈ rl ω) :
    signL os.length (ceSgs A π s os rl) (os.map fun ω => (rl ω).idxOf (ρ ω)) =
      A.recordSign π s ρ := by
  rw [Atlas.Atlas.recordSign, hos.prod_eq, signL]
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < os.length := by simpa using h1
  have hk : (rl os[j]).idxOf (ρ os[j]) < (rl os[j]).length :=
    List.idxOf_lt_length_iff.2 (hmem _)
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_map_of_lt _ hj, sgAt_ceSgs A π s rl hj hk, List.getElem_idxOf hk]

@[blueprint "uni:mt2-hw-l-ce"
  (statement := /-- The product of the block terms of a record from the renamed data and its
    positions is the renamed $\prod_g\prod_{\omega\in o}h_{\omega,\rho_\omega,g}$. -/)]
theorem hwL_ce {V' : Type w} (θ : E ⊕ E → V') (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))) (ρ : A.Record)
    (hmem : ∀ ω, ρ ω ∈ rl ω) :
    hwL os.length ℓ ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ))))
        (os.map fun ω => (rl ω).idxOf (ρ ω)) = (hwExprL A π s lam os ρ).rename θ := by
  rw [hwExprL, rename_prod, List.map_map, hwL]
  congr 1
  refine List.ext_getElem (by simp) fun g h1 h2 => ?_
  have hg : g < ℓ := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, rename_prod,
    List.getElem_finRange]
  congr 1
  refine List.ext_getElem (by simp) fun j h3 h4 => ?_
  have hj : j < os.length := by simpa using h3
  have hk : (rl os[j]).idxOf (ρ os[j]) < (rl os[j]).length :=
    List.idxOf_lt_length_iff.2 (hmem _)
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_map_of_lt _ hj, hAt_ceHs θ A π s lam rl hj hk, List.getElem_idxOf hk,
    getD_map_of_lt _ (by simpa using hg), List.getElem_map, List.getElem_finRange]

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "uni:mt2-mem-records-rl"
  (statement := /-- Every entry of a record of $\lambda$ is listed in the enumeration of the
    records of its orbit. -/)]
theorem mem_rl_of_records (A : Atlas.Atlas G d ℓ) (s : Fin d) (lam : A.Index)
    {rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))}
    (hrl : ∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (lam ω)) (rl ω))
    (ρ : ↥(A.records s lam)) (ω : A.Orbit) : ρ.1 ω ∈ rl ω :=
  ((hrl ω).2 _).2 (Fintype.mem_piFinset.1 ρ.2 ω)

@[blueprint "uni:mt2-perm-choices-ce"
  (statement := /-- For enumerations $o$ of the orbits, $\mathbf r_\omega$ of the records of
    every orbit and $\mathbf r$ of the records of the index: the products of the choice
    sequences of the factor lists from the renamed data are a permutation of the terms of the
    records given by their positions. -/)]
theorem perm_choices_ce {V' : Type w} (θ : E ⊕ E → V') (A : Atlas.Atlas G d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    {rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))}
    (hrl : ∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (lam ω)) (rl ω))
    {rhos : List ↥(A.records s lam)} (hrhos : Uniform.Side.IsEnum rhos) :
    ((choices (facL (ceSgs A π s os rl)
        ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))))).map prod).Perm
      ((List.range (ceKs A s lam os rl rhos).length).map fun i => recTermL os.length
        (ceSgs A π s os rl) ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ))))
        ((ceKs A s lam os rl rhos).getD i [])) := by
  rw [map_range_getD _ [] _ rfl, ceKs, List.map_map]
  have e1 : ((rhos.map Subtype.val).map fun ρ =>
      prod (os.map fun ω => (A.recTermExpr π s lam ω (ρ ω)).rename θ)) =
      rhos.map ((fun r => recTermL os.length (ceSgs A π s os rl)
        ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))) r) ∘
          fun ρ => os.map fun ω => (rl ω).idxOf (ρ.1 ω)) := by
    rw [List.map_map]
    exact List.map_congr_left fun ρ _ =>
      (recTermL_ce θ A π s lam os rl ρ.1 (mem_rl_of_records A s lam hrl ρ)).symm
  rw [← e1, facL_ce]
  have e2 := map_piList_eq_choices rl (fun _ => default)
    (fun ω r => (A.recTermExpr π s lam ω r).rename θ) hos.1
  simp only [List.map_map, Function.comp_def] at e2 ⊢
  rw [← e2, List.map_map]
  refine (List.Perm.map (prod ∘ fun f => os.map fun j => (A.recTermExpr π s lam j (f j)).rename θ)
    (l₂ := rhos.map Subtype.val) ?_).trans (List.Perm.of_eq (by rw [List.map_map]))
  refine (List.perm_ext_iff_of_nodup (nodup_piList _ _ hos.1 fun ω _ => (hrl ω).1)
    (hrhos.1.map Subtype.val_injective)).2 fun f => ?_
  rw [mem_piList _ _ hos.1]
  constructor
  · rintro ⟨h, -⟩
    refine List.mem_map.2 ⟨⟨f, Fintype.mem_piFinset.2 fun ω => ((hrl ω).2 _).1 (h ω (hos.2 ω))⟩,
      hrhos.2 _, rfl⟩
  · intro h
    obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 h
    exact ⟨fun ω _ => mem_rl_of_records A s lam hrl ρ ω, fun ω hω => absurd (hos.2 ω) hω⟩

/-- **The expansion of a coefficient over the records, renamed, with the list named.** -/
@[blueprint "uni:mt2-coeff-expand-rename"
  (statement := /-- \textbf{The expansion of a coefficient over the records, renamed, with the
    list named}, for enumerations $o$ of the orbits, $\mathbf r_\omega$ of the records of every
    orbit and $\mathbf r$ of the records of the index, every map $\theta$ of the endpoint bits,
    under the hypotheses of the library's statement, with the cost
    $\mathrm{cost}(B)$. -/)]
theorem LRealizes.coeff_expand_rename (A : Atlas.Atlas G d ℓ) {os : List A.Orbit}
    (hos : Uniform.Side.IsEnum os) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (lam : A.Index) {rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))}
    (hrl : ∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (lam ω)) (rl ω))
    {rhos : List ↥(A.records s lam)} (hrhos : Uniform.Side.IsEnum rhos) {V' : Type w}
    [DecidableEq V'] (θ : E ⊕ E → V') {H : Set (Judgement V')} {c B : ℕ}
    (hπ : IsAdaptedFamily π)
    (hne : ∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).Nonempty)
    (hc : 7 ≤ c) (hT : 2 ^ 2 ^ (d + 1) ≤ B) (hn : Fintype.card A.Orbit ≤ B) (hL : ℓ ≤ B)
    (hR : Fintype.card ↥(A.records s lam) ≤ B) (hA : ∀ ω, (A.orbitCoeffExpr ω (lam ω)).size ≤ B)
    (hh : ∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B) :
    LRealizes (L.coeff.genR θ A π s lam os rl rhos) H c (coeffCost B)
      ([] ⟹ᶜ [.eq ((coeffExprL A os lam).rename θ) ((coeffRhsL A π s lam os rhos).rename θ)]) := by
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
  have key := (L.coeffList.pack ((os.map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ))
    ((os.map A.orbitVars).map (List.map θ)) (ceSgs A π s os rl)
    ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))) ℓ
    (ceKs A s lam os rl rhos)).2 (H := H) (c := c) (B := B) hc hB ?An ?ne ?H ?A ?val ?ks ?perm
    ?n ?L ?m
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
  case A =>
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
    have hi' : i < rhos.length := by simpa [ceKs] using hi
    rw [hrlen j hj, ceKs, getD_map_of_lt _ hi', getD_map_of_lt _ hj]
    exact List.idxOf_lt_length_iff.2 (mem_rl_of_records A s lam hrl _ _)
  case perm =>
    rw [hlen]
    exact perm_choices_ce θ A π s lam hos hrl hrhos
  case n =>
    rw [hlen, isEnum_length_eq hos]
    exact hn
  case L => exact hL
  case m =>
    rw [ceKs, List.length_map, isEnum_length_eq hrhos]
    exact hR
  have eL : prod ((os.map fun ω => A.orbitCoeffExpr ω (lam ω)).map (Expr.rename θ)) =
      (coeffExprL A os lam).rename θ := by
    rw [coeffExprL, rename_prod]
  have eR : sum ((List.range (ceKs A s lam os rl rhos).length).map fun i =>
      mul (const (signL ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))).length
        (ceSgs A π s os rl)
        ((ceKs A s lam os rl rhos).getD i [])))
        (hwL ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ)))).length ℓ
          ((ceHs A π s lam os rl).map (List.map (List.map (Expr.rename θ))))
          ((ceKs A s lam os rl rhos).getD i []))) = (coeffRhsL A π s lam os rhos).rename θ := by
    rw [hlen, map_range_getD (ceKs A s lam os rl rhos) [] (fun r => mul (const (signL os.length
      (ceSgs A π s os rl) r)) (hwL os.length ℓ ((ceHs A π s lam os rl).map
        (List.map (List.map (Expr.rename θ)))) r)) rfl, ceKs, List.map_map, coeffRhsL,
      rename_sum, List.map_map]
    refine congrArg sum (List.map_congr_left fun ρ _ => ?_)
    simp only [Function.comp_apply, Expr.rename]
    rw [signL_ce A π s hos rl ρ.1 (mem_rl_of_records A s lam hrl ρ),
      hwL_ce θ A π s lam os rl ρ.1 (mem_rl_of_records A s lam hrl ρ)]
  rw [← eL, ← eR]
  exact key

/-- **The expansion of a coefficient over the records, with the list named.** -/
@[blueprint "uni:mt2-coeff-expand"
  (statement := /-- \textbf{The expansion of a coefficient over the records, with the list
    named} (\texttt{coeff\_expand} on enumerations $o$, $\mathbf r_\omega$, $\mathbf r$): there
    is a polynomially bounded $p$ such that the generator at $\theta=\mathrm{id}$ realizes the
    library's judgement with cost $p(B)$. -/)]
theorem LRealizes.coeff_expand : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype E] [FinEnum E] [DecidableEq E] (G : Bigraph U V E) (d ℓ : ℕ)
    (A : Atlas.Atlas G d ℓ) (os : List A.Orbit), Uniform.Side.IsEnum os →
    ∀ (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (rl : ∀ ω : A.Orbit, List (OrbitRec (A.orbitDim ω))),
    (∀ ω, Uniform.Side.IsEnumOf (orbitRecs (ω.signature.dirIndex s) (lam ω)) (rl ω)) →
    ∀ (rhos : List ↥(A.records s lam)), Uniform.Side.IsEnum rhos →
    ∀ (c B : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → (∀ ω : A.Orbit, (orbitRecs (ω.signature.dirIndex s) (lam ω)).Nonempty) →
    7 ≤ c → 2 ^ 2 ^ (d + 1) ≤ B → Fintype.card A.Orbit ≤ B → ℓ ≤ B →
    Fintype.card ↥(A.records s lam) ≤ B → (∀ ω, (A.orbitCoeffExpr ω (lam ω)).size ≤ B) →
    (∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B) →
    LRealizes (L.coeff.genR id A π s lam os rl rhos) H c (p B)
      ([] ⟹ᶜ [.eq (coeffExprL A os lam) (coeffRhsL A π s lam os rhos)]) :=
  ⟨coeffCost, coeffCost_polyBdd, fun U V E _ _ _ G d ℓ A os hos π s lam rl hrl rhos hrhos c B H
    hπ hne hc hT hn hL hR hA hh => by
    have h := LRealizes.coeff_expand_rename A hos π s lam hrl hrhos id (H := H) hπ hne hc hT hn hL
      hR hA hh
    rwa [rename_id', rename_id'] at h⟩

@[blueprint "uni:mt2-is-enum-of-to-list"
  (statement := /-- The list of a finite set is an enumeration of it. -/)]
theorem isEnumOf_toList {α : Type*} (S : Finset α) : Uniform.Side.IsEnumOf S S.toList :=
  ⟨S.nodup_toList, fun _ => Finset.mem_toList⟩

example : type_of% @coeff_expand.{u₁, u₂, u₃} := by
  obtain ⟨p, hp, h⟩ := LRealizes.coeff_expand.{u₁, u₂, u₃}
  refine ⟨p, hp, fun U V E _ _ _ G d L A _ π s lam _ c B H hπ hne hc hT hn hL hR hA hh => ?_⟩
  exact (h U V E G d L A (enum A.Orbit) (isEnum_enum _) π s lam
    (fun ω => (orbitRecs (ω.signature.dirIndex s) (lam ω)).toList) (fun ω => isEnumOf_toList _)
    (enum _) (isEnum_enum _) c B H hπ hne hc hT hn hL hR hA hh).derives

end CoeffSemantic

/-! ### The semantic twin of `block_tables` -/

section BlockSemantic

open Atlas Kernel Lift

@[blueprint "uni:mt2-getd-fin-range-map"
  (statement := /-- For $g<L$: the entry $g$ of $(f(i))_{i\in[L]}$ is $f(g)$. -/)]
theorem getD_finRange_map {β : Type*} {ℓ : ℕ} (f : Fin ℓ → β) {g : ℕ} (hg : g < ℓ) (dd : β) :
    ((List.finRange ℓ).map f).getD g dd = f ⟨g, hg⟩ := by
  rw [getD_map_of_lt _ (by simpa using hg), List.getElem_finRange]
  rfl

@[blueprint "uni:mt2-map-range-fin-range"
  (statement := /-- $(f(i))_{i\in[L]}$ read at the positions $g<L$ is
    $(f(i))_{i\in[L]}$. -/)]
theorem map_range_finRange {β γ : Type*} {ℓ : ℕ} (f : Fin ℓ → β) (dd : β) (h : β → γ) {n : ℕ}
    (hn : n = ℓ) : (List.range n).map (fun g => h (((List.finRange ℓ).map f).getD g dd)) =
      (List.finRange ℓ).map (h ∘ f) := by
  rw [map_range_getD _ dd h (by simp [hn]), List.map_map]

variable {U V E : Type*} {d ℓ : ℕ} [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E]
  [FinEnum E] [DecidableEq E] [DecidableEq U] [DecidableEq V]

@[blueprint "uni:mt2-eval-block-lhs-l"
  (statement := /-- For a list $o$ of the orbits (an enumeration): the value of
    $[\![\Phi_{s,g}]\!]\cdot\prod_{\omega\in o}h_{\omega,\rho_\omega,g}$ is
    $f_{\lambda,\rho,g}(\xi)$. -/)]
theorem eval_block_lhsL (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (lam : A.Index) (ρ : ↥(A.records s lam)) (g : Fin ℓ) (σ : E ⊕ E → Bool) :
    (Expr.mul (N.phiBlockExpr A s g) (.prod (os.map fun ω =>
        A.blockTermExpr π s lam ω (ρ.1 ω) g))).eval σ = N.blockLeaf A π s lam ρ.1 g σ := by
  classical
  let _ : FinEnum A.Orbit := FinEnum.ofList os hos.2
  rw [← N.eval_block_lhs A π hπ s lam ρ g σ]
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [← hos.prod_eq, prod_map_enum]


omit [Fintype U] [Fintype V] [Fintype E] in
@[blueprint "uni:mt2-prod-phi-bs"
  (statement := /-- For $g<L$ the product of the renamed predicate tables of the block $g$ is
    the renamed $[\![\Phi_{s,g}]\!]$. -/)]
theorem prod_getD_phiBs {V' : Type w} (θ : E ⊕ E → V') (N : Network U V E)
    (A : Atlas.Atlas N.toBigraph d ℓ) (s : Fin d) {g : ℕ} (hg : g < ℓ) :
    prod (((phiBs N A s).map (List.map (Expr.rename θ))).getD g []) =
      (N.phiBlockExpr A s ⟨g, hg⟩).rename θ := by
  rw [phiBs, List.map_map, getD_finRange_map _ hg]
  simp only [Function.comp_apply, Network.phiBlockExpr, rename_prod]

namespace L

/-- The generator of `block_tables` for a record, renamed along `θ`. -/
@[blueprint "uni:mt2-block-gen-r"
  (statement := /-- The generator of the truth tables of the physical blocks for a record
    $\rho$ and a list $o$ of the orbits, renamed along $\theta$: the list form at the renamed
    predicate tables, the renamed predicate tables of the blocks, the renamed lists
    $(h_{\omega,\rho_\omega,g})_{\omega\in o}$, the renamed variables of the blocks and the
    renamed tables $\mathrm{Tab}_{f_{\lambda,\rho,g}}$. -/)]
noncomputable def block.genR {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V')
    (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (os : List A.Orbit) (ρ : ↥(A.records s lam)) : List (FStep V') :=
  blockList.gen ((phiPs N).map (Expr.rename θ)) ((phiBs N A s).map (List.map (Expr.rename θ)))
    (((List.finRange ℓ).map fun g => os.map fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) g).map
      (List.map (Expr.rename θ)))
    (((List.finRange ℓ).map fun g => Layout.blockVars (A.physLayout s) g).map (List.map θ))
    (((List.finRange ℓ).map fun g => (N.terminalRep A π s lam).tabExpr ρ g).map (Expr.rename θ))

end L

/-- **The truth tables of the physical blocks, renamed, with the list named.** -/
@[blueprint "uni:mt2-block-tables-rename"
  (statement := /-- \textbf{The truth tables of the physical blocks, renamed, with the list
    named}, for an enumeration $o$ of the orbits and every map $\theta$ of the endpoint bits,
    under the hypotheses of the library's statement, with the cost $\mathrm{cost}(B)$. -/)]
theorem LRealizes.block_tables_rename (N : Network U V E) (A : Atlas.Atlas N.toBigraph d ℓ)
    {os : List A.Orbit} (hos : Uniform.Side.IsEnum os)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : ↥(A.records s lam)) {V' : Type w} [DecidableEq V'] (θ : E ⊕ E → V')
    {H : Set (Judgement V')} {c B : ℕ} (hπ : IsAdaptedFamily π) (hc : 5 ≤ c) (hB : 1 ≤ B)
    (hn : Fintype.card A.Orbit ≤ B) (hL : ℓ ≤ B) (hΦ : N.phiExpr.size ≤ B)
    (hh : ∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B)
    (htab : ∀ g, ((N.terminalRep A π s lam).tabExpr ρ g).size ≤ B) :
    LRealizes (L.block.genR θ N A π s lam os ρ) H c (blockCost B)
      ([] ⟹ᶜ [.eq ((Expr.mul N.phiExpr (hwExprL A π s lam os ρ.1)).rename θ)
        ((Expr.prod ((List.finRange ℓ).map fun g =>
          (N.terminalRep A π s lam).tabExpr ρ g)).rename θ)]) := by
  have hbl : ((phiBs N A s).map (List.map (Expr.rename θ))).length = ℓ := by simp [phiBs]
  have hHw : ∀ g (hg : g < ℓ), (((List.finRange ℓ).map fun g => os.map fun ω =>
      A.blockTermExpr π s lam ω (ρ.1 ω) g).map (List.map (Expr.rename θ))).getD g [] =
      (os.map fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) ⟨g, hg⟩).map (Expr.rename θ) :=
    fun g hg => by rw [List.map_map, getD_finRange_map _ hg]; rfl
  have hXb : ∀ g (hg : g < ℓ), (((List.finRange ℓ).map fun g =>
      Layout.blockVars (A.physLayout s) g).map (List.map θ)).getD g [] =
      (Layout.blockVars (A.physLayout s) ⟨g, hg⟩).map θ :=
    fun g hg => by rw [List.map_map, getD_finRange_map _ hg]; rfl
  have hTb : ∀ g (hg : g < ℓ), (((List.finRange ℓ).map fun g =>
      (N.terminalRep A π s lam).tabExpr ρ g).map (Expr.rename θ)).getD g (const 0) =
      ((N.terminalRep A π s lam).tabExpr ρ ⟨g, hg⟩).rename θ :=
    fun g hg => by rw [List.map_map, getD_finRange_map _ hg]; rfl
  have key := (L.blockList.pack ((phiPs N).map (Expr.rename θ))
    ((phiBs N A s).map (List.map (Expr.rename θ)))
    (((List.finRange ℓ).map fun g => os.map fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) g).map
      (List.map (Expr.rename θ)))
    (((List.finRange ℓ).map fun g => Layout.blockVars (A.physLayout s) g).map (List.map θ))
    (((List.finRange ℓ).map fun g => (N.terminalRep A π s lam).tabExpr ρ g).map
      (Expr.rename θ))).2 (H := H) (c := c) (B := B) hc hB ?perm ?d ?ps ?Lb ?hw ?Tb ?val
  case perm =>
    have h := flatMap_eq_flatMap_range_getD ((phiBs N A s).map (List.map (Expr.rename θ))) []
      id
    simp only [id] at h
    rw [← h, List.flatMap_map]
    refine ((N.perm_phiBlocks A s).map (Expr.rename θ)).symm.trans (List.Perm.of_eq ?_)
    simp only [phiBs, List.flatMap_map, List.map_flatMap]
    rfl
  case d =>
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
  case Lb => rw [hbl]; exact hL
  case hw =>
    intro g hg
    rw [hbl] at hg
    rw [hHw g hg, hXb g hg]
    refine ⟨by rw [List.length_map, List.length_map, isEnum_length_eq hos]; exact hn,
      fun e he => ?_⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he'
    refine ⟨by rw [Expr.opDepth_rename]; rfl, by rw [Expr.size_rename]; exact hh _ _ _, ?_⟩
    rw [Expr.vars_rename]
    exact List.map_subset θ (A.vars_blockTermExpr π s lam ω _ _).2
  case Tb =>
    intro g hg
    rw [hbl] at hg
    rw [hTb g hg, hXb g hg, prod_getD_phiBs θ N A s hg]
    refine ⟨by rw [Expr.opDepth_rename]; rfl, by rw [Expr.size_rename]; exact htab _, ?_, ?_, ?_⟩
    · rw [Expr.vars_rename]
      exact List.map_subset θ fun v hv => hv
    · rw [List.length_map]
      exact (two_pow_length_le_size_tabOf _ _).trans (htab _)
    · rw [Expr.vars_rename]
      exact List.map_subset θ (N.vars_phiBlockExpr_subset A s _)
  case val =>
    intro g hg σ
    rw [hbl] at hg
    rw [prod_getD_phiBs θ N A s hg, hHw g hg, hTb g hg, ← rename_prod]
    change Expr.eval σ ((Expr.mul (N.phiBlockExpr A s ⟨g, hg⟩) (.prod (os.map fun ω =>
      A.blockTermExpr π s lam ω (ρ.1 ω) ⟨g, hg⟩))).rename θ) = _
    rw [Expr.eval_rename, Expr.eval_rename, eval_block_lhsL N A hos π hπ s lam ρ,
      N.eval_terminal_tab A π hπ]
  have eL : (Expr.mul N.phiExpr (hwExprL A π s lam os ρ.1)).rename θ =
      mul (prod ((phiPs N).map (Expr.rename θ))) (prod ((List.range ((phiBs N A s).map
        (List.map (Expr.rename θ))).length).map fun g => prod ((((List.finRange ℓ).map fun g =>
          os.map fun ω => A.blockTermExpr π s lam ω (ρ.1 ω) g).map
            (List.map (Expr.rename θ))).getD g []))) := by
    rw [map_range_getD _ [] prod (by simp [phiBs])]
    simp only [Expr.rename, Network.phiExpr, hwExprL, Expr.renameList_eq_map, List.map_map,
      Function.comp_def, phiPs]
  have eR : (Expr.prod ((List.finRange ℓ).map fun g =>
      (N.terminalRep A π s lam).tabExpr ρ g)).rename θ =
      prod ((List.range ((phiBs N A s).map (List.map (Expr.rename θ))).length).map fun g =>
        (((List.finRange ℓ).map fun g => (N.terminalRep A π s lam).tabExpr ρ g).map
          (Expr.rename θ)).getD g (const 0)) := by
    have h := map_range_getD (((List.finRange ℓ).map fun g =>
      (N.terminalRep A π s lam).tabExpr ρ g).map (Expr.rename θ)) (const 0) id
      (n := ((phiBs N A s).map (List.map (Expr.rename θ))).length) (by simp [phiBs])
    simp only [id, List.map_id] at h
    rw [h, rename_prod]
  rw [eL, eR]
  exact key

/-- **The truth tables of the physical blocks, with the list named.** -/
@[blueprint "uni:mt2-block-tables"
  (statement := /-- \textbf{The truth tables of the physical blocks, with the list named}
    (\texttt{block\_tables} on an enumeration $o$ of the orbits): there is a polynomially
    bounded $p$ such that the generator at $\theta=\mathrm{id}$ realizes the library's judgement
    with cost $p(B)$. -/)]
theorem LRealizes.block_tables : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂)
    (E : Type u₃) [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E]
    [DecidableEq U] [DecidableEq V] [DecidableEq E] (N : Network U V E) (d ℓ : ℕ)
    (A : Atlas.Atlas N.toBigraph d ℓ) (os : List A.Orbit), Uniform.Side.IsEnum os →
    ∀ (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : ↥(A.records s lam)) (c B : ℕ) (H : Set (Judgement (E ⊕ E))),
    IsAdaptedFamily π → 5 ≤ c → 1 ≤ B → Fintype.card A.Orbit ≤ B → ℓ ≤ B →
    N.phiExpr.size ≤ B → (∀ ω r g, (A.blockTermExpr π s lam ω r g).size ≤ B) →
    (∀ g, ((N.terminalRep A π s lam).tabExpr ρ g).size ≤ B) →
    LRealizes (L.block.genR id N A π s lam os ρ) H c (p B)
      ([] ⟹ᶜ [.eq (.mul N.phiExpr (hwExprL A π s lam os ρ.1))
        (.prod ((List.finRange ℓ).map fun g => (N.terminalRep A π s lam).tabExpr ρ g))]) :=
  ⟨blockCost, blockCost_polyBdd, fun U V E _ _ _ _ _ _ _ _ _ N d ℓ A os hos π s lam ρ c B H hπ hc
    hB hn hL hΦ hh htab => by
    have h := LRealizes.block_tables_rename N A hos π s lam ρ id (H := H) hπ hc hB hn hL hΦ hh
      htab
    rwa [rename_id', rename_id'] at h⟩

example : type_of% @block_tables.{u₁, u₂, u₃} := by
  obtain ⟨p, hp, h⟩ := LRealizes.block_tables.{u₁, u₂, u₃}
  refine ⟨p, hp, fun U V E _ _ _ _ _ _ _ _ _ N d L A _ π s lam ρ c B H hπ hc hB hn hL hΦ hh
    htab => ?_⟩
  exact (h U V E N d L A (enum A.Orbit) (isEnum_enum _) π s lam ρ c B H hπ hc hB hn hL hΦ hh
    htab).derives

end BlockSemantic

end Certified

end TC0SubExp
