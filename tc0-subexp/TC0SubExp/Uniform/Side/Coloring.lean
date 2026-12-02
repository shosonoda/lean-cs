import Architect
import TC0SubExp.Uniform.Side.Rounding

/-!
# The colourings of the weighted rounding lemma as functions

Computable twins of `Atlas.exists_two_coloring` (`atlas:lem-6-1`) and `Atlas.exists_coloring`
(`atlas:lem-6-1-pow`) for a nonnegative **integer** matrix `A : R → C → ℤ` (the case of the
library's consumer `Atlas.exists_count_coloring`, whose `countMatrix` has natural entries), with
the rows and the columns enumerated by duplicate-free lists that contain every element.

* `twoColoring`: colour `j` by `X_j = D` at the rounded point `(D, X) = roundPoint`;
  `twoColoring_spec` is the conclusion of `exists_two_coloring`.
* `allVecs Q`: a duplicate-free list of all `Fin Q → Bool`.
* `coloring Q`: `Q` rounds; round `Q + 1` splits all the classes of round `Q` at once by the
  two-colouring of the matrix with rows `R × (Fin Q → Bool)` and entries `[χ j = k] A i j`;
  `coloring_spec` is the conclusion of `exists_coloring`.
* `exists_two_coloring_of_int`, `exists_coloring_of_int`: the library statements for a rational
  matrix with integer entries, recovered from the computed colourings.

The entry bound `a` of `roundPoint_spec` is not needed for the colourings: the proofs use the
sum of the absolute values of the entries (`entrySum`).
-/

namespace TC0SubExp.Uniform.Side

open Finset TC0SubExp.Atlas

section Two

variable {R C : Type*}

@[blueprint "uni:side-entry-sum"
  (statement := /-- The sum $\sum_{i\in L_R}\sum_{j\in L_C}|A_{ij}|$ over lists of rows and
    columns: a bound for every entry if the lists contain every row and column. -/)]
def entrySum (A : R → C → ℤ) (rows : List R) (cols : List C) : ℕ :=
  (rows.map fun i => (cols.map fun j => (A i j).natAbs).sum).sum

@[blueprint "uni:side-entry-sum-le"
  (statement := /-- If the lists contain every row and column, $|A_{ij}|$ is at most the sum of
    the absolute values of the entries. -/)]
theorem abs_le_entrySum (A : R → C → ℤ) (rows : List R) (cols : List C)
    (hrc : ∀ i, i ∈ rows) (hcc : ∀ j, j ∈ cols) (i : R) (j : C) :
    |A i j| ≤ entrySum A rows cols := by
  rw [Int.abs_eq_natAbs, Int.ofNat_le]
  exact (List.le_sum_of_mem (List.mem_map_of_mem (hcc j))).trans
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun i =>
      (cols.map fun j => (A i j).natAbs).sum) (hrc i)))

@[blueprint "uni:side-two-coloring"
  (statement := /-- The computed two-colouring: $\psi(j)=[X_j=D]$ at the rounded point
    $(D,X)$. -/)]
def twoColoring [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (rows : List R)
    (cols : List C) : C → Bool :=
  fun j => decide ((roundPoint A rows cols).2 j = (roundPoint A rows cols).1)

@[blueprint "uni:side-two-coloring-spec"
  (statement := /-- \textbf{Weighted rounding, two colours, computed} (the conclusion of
    \texttt{exists\_two\_coloring}). Let $A\in\mathbb Z_{\ge0}^{R\times C}$ have every column
    sum at most $d\ge0$, and let duplicate-free lists contain every row and every column. For
    the computed colouring $\psi$, every row $i$ and each colour $c$,
    $\big|\sum_{j:\,\psi(j)=c}A_{ij}-\tfrac12\sum_jA_{ij}\big|\le d$. -/)]
theorem twoColoring_spec [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ) (hd0 : 0 ≤ d)
    (hd : ∀ j, ∑ i, (A i j : ℚ) ≤ d) (rows : List R) (hrn : rows.Nodup) (hrc : ∀ i, i ∈ rows)
    (cols : List C) (hcn : cols.Nodup) (hcc : ∀ j, j ∈ cols) :
    ∀ i c, |∑ j with twoColoring A rows cols j = c, (A i j : ℚ) - (∑ j, (A i j : ℚ)) / 2|
      ≤ d := by
  /- Step 1: the rounded point `y = X / D` is a `0/1` point with small row errors. -/
  obtain ⟨hD, -, -, hy01, hy⟩ := roundPoint_spec A hA d hd0 hd rows hrn hrc cols hcn hcc
    (abs_le_entrySum A rows cols hrc hcc)
  set D := (roundPoint A rows cols).1
  set X := (roundPoint A rows cols).2
  /- Step 2: the colour is `y j = 1`, as in the library proof. -/
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hψ : twoColoring A rows cols = fun j => decide ((X j : ℚ) / D = 1) := by
    funext j
    simp only [twoColoring, decide_eq_decide]
    rw [div_eq_one_iff_eq hDq]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  intro i c
  rw [hψ]
  cases c
  · rw [sum_filter_false_sub_half (fun j => (A i j : ℚ)) _ hy01, abs_neg]
    exact hy i
  · rw [sum_filter_true_sub_half (fun j => (A i j : ℚ)) _ hy01]
    exact hy i

end Two

/-! ## Enumeration of the colours -/

@[blueprint "uni:side-all-vecs"
  (statement := /-- The list of all $k\in\{0,1\}^Q$: $(\,)$ for $Q=0$; for $Q+1$, the vectors
    $(b,k)$ with $k$ in the list for $Q$ and $b\in\{0,1\}$. -/)]
def allVecs : (Q : ℕ) → List (Fin Q → Bool)
  | 0 => [Fin.elim0]
  | Q + 1 => (allVecs Q).flatMap fun k => [Fin.cons false k, Fin.cons true k]

@[blueprint "uni:side-mem-all-vecs"
  (statement := /-- Every $k\in\{0,1\}^Q$ is in the list. -/)]
theorem mem_allVecs : ∀ (Q : ℕ) (k : Fin Q → Bool), k ∈ allVecs Q
  | 0, k => by
    simp only [allVecs, List.mem_singleton]
    funext i
    exact i.elim0
  | Q + 1, k => by
    rw [allVecs, List.mem_flatMap]
    refine ⟨Fin.tail k, mem_allVecs Q _, ?_⟩
    rw [← Fin.cons_self_tail k]
    cases k 0 <;> simp

@[blueprint "uni:side-nodup-all-vecs"
  (statement := /-- The list has no duplicates. -/)]
theorem nodup_allVecs : ∀ Q : ℕ, (allVecs Q).Nodup
  | 0 => List.nodup_singleton _
  | Q + 1 => by
    rw [allVecs, List.nodup_flatMap]
    refine ⟨fun k _ => ?_, (nodup_allVecs Q).imp fun {k k'} hne => ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro h
      have := congrFun h 0
      simp at this
    · have hinj : ∀ b b' : Bool, (Fin.cons b k : Fin (Q + 1) → Bool) ≠ Fin.cons b' k' :=
        fun b b' h => hne (Fin.cons_injective2 h).2
      intro v hv hv'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with h | h <;> exact hinj _ _ h

/-! ## `2 ^ Q` colours -/

section Pow

variable {R C : Type*}

@[blueprint "uni:side-refined-matrix"
  (statement := /-- The matrix of a refinement round: rows $(i,k)\in R\times\{0,1\}^Q$ and
    entries $[\chi(j)=k]\,A_{ij}$. -/)]
def refinedMatrix {Q : ℕ} (A : R → C → ℤ) (χ : C → (Fin Q → Bool)) :
    R × (Fin Q → Bool) → C → ℤ :=
  fun p j => if χ j = p.2 then A p.1 j else 0

@[blueprint "uni:side-coloring"
  (statement := /-- The computed colouring with $2^Q$ colours: no colour bit for $Q=0$; for
    $Q+1$, the colour $(\psi(j),\chi(j))$, where $\chi$ is the colouring for $Q$ and $\psi$ the
    computed two-colouring of the refined matrix of $\chi$ (rows listed as
    $L_R\times\{0,1\}^Q$). -/)]
def coloring [DecidableEq R] [DecidableEq C] (A : R → C → ℤ) (rows : List R)
    (cols : List C) : (Q : ℕ) → C → (Fin Q → Bool)
  | 0 => fun _ _ => false
  | Q + 1 =>
    let χ := coloring A rows cols Q
    let ψ := twoColoring (refinedMatrix A χ) (rows ×ˢ allVecs Q) cols
    fun j => Fin.cons (ψ j) (χ j)

@[blueprint "uni:side-coloring-spec"
  (statement := /-- \textbf{Weighted rounding, $2^Q$ colours, computed} (the conclusion of
    \texttt{exists\_coloring}). Let $A\in\mathbb Z_{\ge0}^{R\times C}$ have every column sum
    at most $d\ge0$, and let duplicate-free lists contain every row and every column. For the
    computed colouring $\chi:C\to\{0,1\}^Q$, every row $i$ and every colour $k$,
    $\big|\sum_{j:\,\chi(j)=k}A_{ij}-2^{-Q}\sum_jA_{ij}\big|\le d\,(2-2/2^Q)$. -/)]
theorem coloring_spec [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (A : R → C → ℤ) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ) (hd0 : 0 ≤ d)
    (hd : ∀ j, ∑ i, (A i j : ℚ) ≤ d) (rows : List R) (hrn : rows.Nodup) (hrc : ∀ i, i ∈ rows)
    (cols : List C) (hcn : cols.Nodup) (hcc : ∀ j, j ∈ cols) :
    ∀ (Q : ℕ) (i : R) (k : Fin Q → Bool),
      |∑ j with coloring A rows cols Q j = k, (A i j : ℚ) - (∑ j, (A i j : ℚ)) / 2 ^ Q|
        ≤ d * (2 - 2 / 2 ^ Q) := by
  intro Q
  induction Q with
  | zero =>
    /- One colour: the error is `0`. -/
    intro i k
    rw [sum_filter_fin_zero]
    simp
  | succ Q ih =>
    intro i k
    /- Step 1: the refined matrix is nonnegative, has the column sums of `A`, and its rows are
    enumerated by `rows ×ˢ allVecs Q`. -/
    set χ := coloring A rows cols Q with hχdef
    have hB : ∀ p j, 0 ≤ refinedMatrix A χ p j := fun p j => by
      unfold refinedMatrix
      split_ifs
      · exact hA _ _
      · exact le_rfl
    have hBd : ∀ j, ∑ p, (refinedMatrix A χ p j : ℚ) ≤ d := fun j => by
      have e : ∀ p : R × (Fin Q → Bool), (refinedMatrix A χ p j : ℚ)
          = if χ j = p.2 then (A p.1 j : ℚ) else 0 := fun p => by
        unfold refinedMatrix
        split_ifs <;> simp
      simp only [e]
      rw [sum_prod_indicator (fun i j => (A i j : ℚ)) χ j]
      exact hd j
    have hψ := twoColoring_spec (refinedMatrix A χ) hB d hd0 hBd (rows ×ˢ allVecs Q)
      (hrn.product (nodup_allVecs Q)) (fun p => List.mem_product.mpr ⟨hrc p.1, mem_allVecs Q _⟩)
      cols hcn hcc
    /- Step 2: the errors add up as `d + e_Q / 2` (the library's halving step). -/
    have h1 := hψ (i, Fin.tail k) (k 0)
    have h2 := ih i (Fin.tail k)
    have e : ∑ j, (refinedMatrix A χ (i, Fin.tail k) j : ℚ)
        = ∑ j with χ j = Fin.tail k, (A i j : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold refinedMatrix
      split_ifs <;> simp
    have e' : ∑ j with twoColoring (refinedMatrix A χ) (rows ×ˢ allVecs Q) cols j = k 0,
        (refinedMatrix A χ (i, Fin.tail k) j : ℚ)
        = ∑ j with twoColoring (refinedMatrix A χ) (rows ×ˢ allVecs Q) cols j = k 0,
          (if χ j = Fin.tail k then (A i j : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold refinedMatrix
      split_ifs <;> simp
    rw [e, e'] at h1
    change |∑ j with (Fin.cons (twoColoring (refinedMatrix A χ) (rows ×ˢ allVecs Q) cols j)
      (χ j) : Fin (Q + 1) → Bool) = k, (A i j : ℚ) - (∑ j, (A i j : ℚ)) / 2 ^ (Q + 1)|
        ≤ d * (2 - 2 / 2 ^ (Q + 1))
    rw [sum_filter_cons]
    exact abs_sub_le_halving_step _ _ _ d Q h1 h2

end Pow

/-! ## The library statements recovered -/

@[blueprint "uni:side-exists-two-coloring-int"
  (statement := /-- For a rational matrix with integer entries, \texttt{exists\_two\_coloring}
    follows from the computed two-colouring. -/)]
theorem exists_two_coloring_of_int {R C : Type*} [Fintype R] [Fintype C] (A : R → C → ℚ)
    (A' : R → C → ℤ) (hAA : ∀ i j, A i j = A' i j) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ)
    (hd0 : 0 ≤ d) (hd : ∀ j, ∑ i, A i j ≤ d) :
    ∃ ψ : C → Bool, ∀ i c, |∑ j with ψ j = c, A i j - (∑ j, A i j) / 2| ≤ d := by
  classical
  have h := twoColoring_spec A' (fun i j => by exact_mod_cast (hAA i j) ▸ hA i j) d hd0
    (fun j => by simpa only [hAA] using hd j) _ (Finset.nodup_toList univ)
    (fun _ => Finset.mem_toList.mpr (mem_univ _)) _ (Finset.nodup_toList univ)
    (fun _ => Finset.mem_toList.mpr (mem_univ _))
  exact ⟨_, fun i c => by simpa only [hAA] using h i c⟩

@[blueprint "uni:side-exists-coloring-int"
  (statement := /-- For a rational matrix with integer entries, \texttt{exists\_coloring}
    follows from the computed colouring. -/)]
theorem exists_coloring_of_int {R C : Type*} [Fintype R] [Fintype C] (A : R → C → ℚ)
    (A' : R → C → ℤ) (hAA : ∀ i j, A i j = A' i j) (hA : ∀ i j, 0 ≤ A i j) (d : ℚ)
    (hd0 : 0 ≤ d) (hd : ∀ j, ∑ i, A i j ≤ d) (Q : ℕ) :
    ∃ χ : C → (Fin Q → Bool),
      ∀ i k, |∑ j with χ j = k, A i j - (∑ j, A i j) / 2 ^ Q| ≤ d * (2 - 2 / 2 ^ Q) := by
  classical
  have h := coloring_spec A' (fun i j => by exact_mod_cast (hAA i j) ▸ hA i j) d hd0
    (fun j => by simpa only [hAA] using hd j) _ (Finset.nodup_toList univ)
    (fun _ => Finset.mem_toList.mpr (mem_univ _)) _ (Finset.nodup_toList univ)
    (fun _ => Finset.mem_toList.mpr (mem_univ _)) Q
  exact ⟨_, fun i k => by simpa only [hAA] using h i k⟩

end TC0SubExp.Uniform.Side
