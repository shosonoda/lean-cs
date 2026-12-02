/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
Source: https://github.com/cslib-community/cslib-frontier, commit
572f0a2729a421f7e1b470a11300b9432cb9cac9,
file CslibFrontier/Algorithms/LinearAlgebra/BareissElimination.lean (the integer part only:
the elimination over `ℤ`, its invariant and its entry bound; lines 1-93, 219-486, 692-695 and
982-994 and 1005-1032 of the source).
Modified for Lean v4.35.0 (module system removed) and for the style rules of this project.
-/
import TC0SubExp.ToCslib.RowTable
import TC0SubExp.ToCslib.Bareiss
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination

/-!
# Executable Bareiss–Jordan elimination over `ℤ`

The integer part of the source module: `bareissStep`, `bareissElimCols`, `bareissElim` on
row-major integer tables, the loop invariant `BareissInv` that equates the executable `Int.ediv`
updates with `Matrix.bareissMatrix`, and the Hadamard/factorial bound `stageEntryBound` on every
intermediate entry. The rational layer of the source (`clearDenoms`, `rationalElim`, `ratSolve`)
is not ported.
-/

namespace Cslib.LinearAlgebra

open Finset Submodule Matrix
open scoped Matrix BigOperators

/-- Explicit row-major integer matrix. -/
abbrev IntTable := Cslib.RowTable ℤ

/-- Intermediate state of column-by-column Bareiss–Jordan integer elimination. -/
structure BareissState where
  /-- Current minor-scaled integer table. -/
  table : IntTable
  /-- Current nonzero pivot determinant (`1` initially). -/
  pivotDet : ℤ
  /-- Ordered distinct pivot row indices selected so far. -/
  pivotRows : List ℕ
  /-- Strictly increasing pivot column indices selected so far. -/
  pivotCols : List ℕ
  deriving Repr

/-! ### Executable Bareiss–Jordan elimination over `ℤ` -/

/-- Find the first unpivoted row index `< st.table.numRows` with a nonzero entry in column `c`. -/
def findPivotRow (st : BareissState) (c : ℕ) : Option ℕ :=
  (List.range st.table.numRows).find? fun r =>
    !st.pivotRows.contains r && decide (st.table.entry r c ≠ 0)

/-- Perform one column step of Bareiss–Jordan elimination on column `c`. -/
def bareissStep (st : BareissState) (c : ℕ) : BareissState :=
  match findPivotRow st c with
  | none => st
  | some p =>
    let pivVal := st.table.entry p c
    let prevDet := st.pivotDet
    let m := st.table.numRows
    let n := st.table.numCols
    let nextTable : IntTable :=
      Cslib.RowTable.tabulate m n fun i j =>
        if i = p then st.table.entry p j
        else
          (pivVal * st.table.entry i j - st.table.entry i c * st.table.entry p j) / prevDet
    { table := nextTable
      pivotDet := pivVal
      pivotRows := st.pivotRows ++ [p]
      pivotCols := st.pivotCols ++ [c] }

/-- Initial state of Bareiss–Jordan elimination on an integer table. -/
def bareissInit (T : IntTable) : BareissState :=
  ⟨T, 1, [], []⟩

/-- Run Bareiss–Jordan elimination across columns `0, …, colLimit - 1`. -/
def bareissElimCols (T : IntTable) (colLimit : ℕ) : BareissState :=
  (List.range colLimit).foldl bareissStep (bareissInit T)

/-- Run full Bareiss–Jordan elimination across all columns of `T`. -/
def bareissElim (T : IntTable) : BareissState :=
  bareissElimCols T T.numCols

/-- Map a bounded list of row or column indices to `Fin k → Fin m`. -/
def finSel {m k : ℕ} (idxs : List ℕ) (hk : k = idxs.length) (hidxs : ∀ i ∈ idxs, i < m) :
    Fin k → Fin m :=
  fun a => ⟨idxs[a.val]'(hk ▸ a.isLt), hidxs _ (List.getElem_mem _)⟩

private theorem finSel_snoc {m k : ℕ} (idxs : List ℕ) (hk : k = idxs.length) (x : ℕ)
    (hx : x < m) (hidxs : ∀ i ∈ idxs, i < m) (hx' : ∀ i ∈ idxs ++ [x], i < m)
    {hk' : k + 1 = (idxs ++ [x]).length} :
    finSel (idxs ++ [x]) hk' hx' = Fin.snoc (finSel idxs hk hidxs) (⟨x, hx⟩ : Fin m) := by
  subst hk
  ext a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · simp only [Fin.snoc_last, finSel, Fin.val_last,
      List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
  · simp only [Fin.snoc_castSucc, finSel, Fin.val_castSucc, List.getElem_append_left i.isLt]

private theorem pairwise_lt_strictMono {n k : ℕ} {cols : List ℕ} (hk : k = cols.length)
    (hpw : cols.Pairwise (· < ·)) (hcols : ∀ c ∈ cols, c < n) :
    StrictMono (finSel cols hk hcols) := fun a b hab =>
  (List.pairwise_iff_getElem.mp hpw) a.val b.val (hk ▸ a.isLt) (hk ▸ b.isLt) hab

/-- A value is missed by `finSel idxs` exactly when it does not occur in the list `idxs`. -/
private theorem forall_finSel_ne_iff {m k : ℕ} {idxs : List ℕ} {hk : k = idxs.length}
    {hidxs : ∀ i ∈ idxs, i < m} {i : Fin m} :
    (∀ a, finSel idxs hk hidxs a ≠ i) ↔ i.val ∉ idxs := by
  subst hk
  simp [finSel, Fin.ext_iff, List.mem_iff_getElem, Fin.forall_iff]

/-- Loop invariant linking `BareissState` to `Matrix.bareissMatrix`. -/
structure BareissInv (T : IntTable) (stepCols : ℕ) (st : BareissState) : Prop where
  wellFormed : st.table.WellFormed
  dims : st.table.numRows = T.numRows ∧ st.table.numCols = T.numCols
  len_eq : st.pivotRows.length = st.pivotCols.length
  row_lt : ∀ r ∈ st.pivotRows, r < T.numRows
  col_lt : ∀ c ∈ st.pivotCols, c < stepCols
  col_dim : ∀ c ∈ st.pivotCols, c < T.numCols
  row_nodup : st.pivotRows.Nodup
  col_strict : st.pivotCols.Pairwise (· < ·)
  pivotDet_ne_zero : st.pivotDet ≠ 0
  pivotDet_eq :
    st.pivotDet = Matrix.pivotDet T.toMatrix
      (finSel st.pivotRows rfl row_lt) (finSel st.pivotCols len_eq col_dim)
  table_eq :
    ∀ (i : Fin T.numRows) (j : Fin T.numCols),
      st.table.entry i.val j.val =
        Matrix.bareissMatrix T.toMatrix
          (finSel st.pivotRows rfl row_lt) (finSel st.pivotCols len_eq col_dim) i j
  term_cols :
    ∀ (i : Fin T.numRows), (∀ a, finSel st.pivotRows rfl row_lt a ≠ i) →
      ∀ (j : Fin T.numCols), j.val < stepCols →
        Matrix.bareissMatrix T.toMatrix
          (finSel st.pivotRows rfl row_lt) (finSel st.pivotCols len_eq col_dim) i j = 0
  echelon_zero :
    ∀ (a : Fin st.pivotRows.length) (j : Fin T.numCols),
      j.val < st.pivotCols[a.val]'(len_eq ▸ a.isLt) →
        Matrix.bareissMatrix T.toMatrix
          (finSel st.pivotRows rfl row_lt) (finSel st.pivotCols len_eq col_dim)
          (finSel st.pivotRows rfl row_lt a) j = 0

private theorem findPivotRow_none {st : BareissState} {c : ℕ}
    (hnone : findPivotRow st c = none) :
    ∀ r < st.table.numRows, r ∉ st.pivotRows → st.table.entry r c = 0 := fun r hr hnr => by
  simpa [hnr] using List.find?_eq_none.mp hnone r (List.mem_range.mpr hr)

private theorem findPivotRow_some {st : BareissState} {c p : ℕ}
    (hsome : findPivotRow st c = some p) :
    p < st.table.numRows ∧ p ∉ st.pivotRows ∧ st.table.entry p c ≠ 0 :=
  ⟨List.mem_range.mp (List.mem_of_find?_eq_some hsome), by simpa using List.find?_some hsome⟩

theorem bareissInv_init {T : IntTable} (hT : T.WellFormed) :
    BareissInv T 0 (bareissInit T) :=
  { wellFormed := hT
    dims := ⟨rfl, rfl⟩
    len_eq := rfl
    row_lt := fun _ h => nomatch h
    col_lt := fun _ h => nomatch h
    col_dim := fun _ h => nomatch h
    row_nodup := List.nodup_nil
    col_strict := List.Pairwise.nil
    pivotDet_ne_zero := one_ne_zero
    pivotDet_eq := (Matrix.pivotDet_zero T.toMatrix _ _).symm
    table_eq := fun i j => (congrFun₂ (Matrix.bareissMatrix_zero T.toMatrix _ _) i j).symm
    term_cols := fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)
    echelon_zero := fun a _ _ => a.elim0 }

/-- Assemble `BareissInv` from pivot selections `S`, `C` indexed by any `k = st.pivotRows.length`.
After a pivot is appended, `k = _ + 1` and the selections are `Fin.snoc`s (`finSel_snoc`). -/
private theorem BareissInv.of_sel {T : IntTable} {stepCols k : ℕ} {st : BareissState}
    (hk : k = st.pivotRows.length) (wellFormed : st.table.WellFormed)
    (dims : st.table.numRows = T.numRows ∧ st.table.numCols = T.numCols)
    (len_eq : st.pivotRows.length = st.pivotCols.length)
    (row_lt : ∀ r ∈ st.pivotRows, r < T.numRows) (col_lt : ∀ c ∈ st.pivotCols, c < stepCols)
    (col_dim : ∀ c ∈ st.pivotCols, c < T.numCols) (row_nodup : st.pivotRows.Nodup)
    (col_strict : st.pivotCols.Pairwise (· < ·)) (pivotDet_ne_zero : st.pivotDet ≠ 0)
    {S : Fin k → Fin T.numRows} {C : Fin k → Fin T.numCols}
    (hS : finSel st.pivotRows hk row_lt = S)
    (hC : finSel st.pivotCols (hk.trans len_eq) col_dim = C)
    (pivotDet_eq : st.pivotDet = Matrix.pivotDet T.toMatrix S C)
    (table_eq : ∀ (i : Fin T.numRows) (j : Fin T.numCols),
      st.table.entry i.val j.val = Matrix.bareissMatrix T.toMatrix S C i j)
    (term_cols : ∀ i : Fin T.numRows, (∀ a, S a ≠ i) → ∀ j : Fin T.numCols, j.val < stepCols →
      Matrix.bareissMatrix T.toMatrix S C i j = 0)
    (echelon_zero : ∀ (a : Fin k) (j : Fin T.numCols), j < C a →
      Matrix.bareissMatrix T.toMatrix S C (S a) j = 0) :
    BareissInv T stepCols st := by
  subst hk hS hC
  exact ⟨wellFormed, dims, len_eq, row_lt, col_lt, col_dim, row_nodup, col_strict,
    pivotDet_ne_zero, pivotDet_eq, table_eq, term_cols, echelon_zero⟩

/-- Integer version of `Matrix.bareissMatrix_snoc_zero_of_forall`: a column that vanishes on a set
`Q` of rows containing the new pivot row keeps vanishing on `Q` after the pivot step. -/
private theorem bareissMatrix_snoc_zero_of_forall_int {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    {S : Fin k → Fin m} {C : Fin k → Fin n} (hΔ : Matrix.pivotDet A S C ≠ 0)
    {p : Fin m} (hp : ∀ a : Fin k, S a ≠ p) (q : Fin n)
    (hΔ' : Matrix.bareissMatrix A S C p q ≠ 0) (j : Fin n) (Q : Fin m → Prop) (hQp : Q p)
    (hQzero : ∀ i : Fin m, Q i → Matrix.bareissMatrix A S C i j = 0) (i : Fin m) (hQi : Q i) :
    Matrix.bareissMatrix A (Fin.snoc S p) (Fin.snoc C q) i j = 0 := by
  obtain ⟨h₁, h₂⟩ := Matrix.pivotDet_mul_bareissMatrix_snoc_int A hΔ hp q hΔ' i j
  by_cases hip : i = p
  · rw [h₁ hip, hQzero p hQp]
  · simpa [hQzero i hQi, hQzero p hQp, hΔ] using h₂ hip

/-- Column step of the invariant when column `c` has no pivot: the state is unchanged and column
`c` vanishes on every unpivoted row. -/
private theorem bareissInv_step_none {T : IntTable} {c : ℕ} (hc : c < T.numCols)
    {st : BareissState} (hinv : BareissInv T c st) (hfind : findPivotRow st c = none) :
    BareissInv T (c + 1) st :=
  { hinv with
    col_lt := fun x hx => (hinv.col_lt x hx).trans (Nat.lt_succ_self c)
    term_cols := fun i hi j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · exact hinv.term_cols i hi j hjlt
      · obtain rfl : j = ⟨c, hc⟩ := Fin.ext hjeq
        rw [← hinv.table_eq i ⟨c, hc⟩]
        exact findPivotRow_none hfind i.val (hinv.dims.1.symm ▸ i.isLt)
          (forall_finSel_ne_iff.1 hi) }

/-- Column step of the invariant when row `p` is the pivot found in column `c`: the new table is
the Bareiss–Jordan matrix of the pivot selections extended by `(p, c)`. -/
private theorem bareissInv_step_some {T : IntTable} {c p : ℕ} (hc : c < T.numCols)
    {st : BareissState} (hinv : BareissInv T c st) (hfind : findPivotRow st c = some p) :
    BareissInv T (c + 1) (bareissStep st c) := by
  obtain ⟨hp_lt, hp_notMem, hp_nz⟩ := findPivotRow_some hfind
  have hp_m : p < T.numRows := hinv.dims.1 ▸ hp_lt
  let S := finSel st.pivotRows rfl hinv.row_lt
  let C := finSel st.pivotCols hinv.len_eq hinv.col_dim
  have hp_fin : ∀ a, S a ≠ ⟨p, hp_m⟩ := forall_finSel_ne_iff.2 hp_notMem
  have hΔ : Matrix.pivotDet T.toMatrix S C ≠ 0 := hinv.pivotDet_eq ▸ hinv.pivotDet_ne_zero
  have hΔ' : Matrix.bareissMatrix T.toMatrix S C ⟨p, hp_m⟩ ⟨c, hc⟩ ≠ 0 :=
    hinv.table_eq ⟨p, hp_m⟩ ⟨c, hc⟩ ▸ hp_nz
  -- Columns left of the new pivot column vanish in the extended elimination matrix at every
  -- row that is not a pivot row, or is the pivot row of a later column.
  have hzero : ∀ j : Fin T.numCols, j.val < c → ∀ r : Fin T.numRows,
      ((∀ a, S a ≠ r) ∨ ∃ a, S a = r ∧ j < C a) →
      Matrix.bareissMatrix T.toMatrix (Fin.snoc S ⟨p, hp_m⟩) (Fin.snoc C ⟨c, hc⟩) r j = 0 :=
    fun j hjlt => bareissMatrix_snoc_zero_of_forall_int T.toMatrix hΔ hp_fin ⟨c, hc⟩ hΔ' j _
      (Or.inl hp_fin) fun r hr => hr.elim (hinv.term_cols r · j hjlt)
        fun ⟨a, ha, hja⟩ => ha ▸ hinv.echelon_zero a j hja
  simp only [bareissStep, hfind]
  refine BareissInv.of_sel (k := st.pivotRows.length + 1) (hk := by simp)
    (wellFormed := Cslib.RowTable.wellFormed_tabulate _ _ _) (dims := hinv.dims)
    (len_eq := by simp [hinv.len_eq])
    (row_lt := List.forall_mem_append.2 ⟨hinv.row_lt, by simpa using hp_m⟩)
    (col_lt := List.forall_mem_append.2
      ⟨fun x hx => (hinv.col_lt x hx).trans c.lt_succ_self, by simp⟩)
    (col_dim := List.forall_mem_append.2 ⟨hinv.col_dim, by simpa using hc⟩)
    (row_nodup := hinv.row_nodup.append (List.nodup_singleton p) (by simpa using hp_notMem))
    (col_strict := List.pairwise_append.2
      ⟨hinv.col_strict, List.pairwise_singleton _ _, by simpa using hinv.col_lt⟩)
    (pivotDet_ne_zero := hp_nz) (hS := finSel_snoc st.pivotRows rfl p hp_m hinv.row_lt _)
    (hC := finSel_snoc st.pivotCols hinv.len_eq c hc hinv.col_dim _)
    (pivotDet_eq := (hinv.table_eq ⟨p, hp_m⟩ ⟨c, hc⟩).trans
      (Matrix.bareissMatrix_nonPivot T.toMatrix C hp_fin ⟨c, hc⟩))
    (table_eq := fun i j => ?_) (term_cols := fun i hi j hj => ?_)
    (echelon_zero := fun a j => ?_)
  · -- the new table: row `p` is kept, the other rows are the exact Bareiss quotients
    rw [Cslib.RowTable.entry_tabulate_of_lt _ (hinv.dims.1.symm ▸ i.isLt)
      (hinv.dims.2.symm ▸ j.isLt)]
    by_cases hip : i.val = p
    · obtain rfl : i = ⟨p, hp_m⟩ := Fin.ext hip
      rw [ite_eq_left rfl, hinv.table_eq ⟨p, hp_m⟩ j]
      exact ((Matrix.pivotDet_mul_bareissMatrix_snoc_int T.toMatrix hΔ hp_fin ⟨c, hc⟩ hΔ'
        ⟨p, hp_m⟩ j).1 rfl).symm
    · rw [ite_eq_right hip, hinv.table_eq ⟨p, hp_m⟩ ⟨c, hc⟩, hinv.table_eq i j,
        hinv.table_eq i ⟨c, hc⟩, hinv.table_eq ⟨p, hp_m⟩ j, hinv.pivotDet_eq]
      exact Matrix.bareissStep_ediv_eq_int T.toMatrix hΔ hp_fin ⟨c, hc⟩ hΔ'
        (fun h => hip (congrArg Fin.val h)) j
  · -- unpivoted rows vanish in the columns `< c` and in the new pivot column `c`
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
    · exact hzero j hjlt i (Or.inl fun a => by simpa using hi a.castSucc)
    · obtain rfl : j = ⟨c, hc⟩ := Fin.ext hjeq
      simpa using Matrix.bareissMatrix_nonPivot_col T.toMatrix (Fin.snoc C ⟨c, hc⟩) hi
        (Fin.last _)
  · -- every pivot row, new or old, vanishes left of its pivot column
    refine Fin.lastCases (fun hj => ?_) (fun a hj => ?_) a
    · rw [Fin.snoc_last] at hj ⊢
      exact hzero j hj _ (Or.inl hp_fin)
    · rw [Fin.snoc_castSucc] at hj ⊢
      exact hzero j (Nat.lt_trans hj (hinv.col_lt _ (List.getElem_mem _))) _
        (Or.inr ⟨a, rfl, hj⟩)

theorem bareissInv_step {T : IntTable} {c : ℕ} (hc : c < T.numCols) {st : BareissState}
    (hinv : BareissInv T c st) : BareissInv T (c + 1) (bareissStep st c) := by
  cases hfind : findPivotRow st c with
  | none =>
    rw [show bareissStep st c = st by simp only [bareissStep, hfind]]
    exact bareissInv_step_none hc hinv hfind
  | some p => exact bareissInv_step_some hc hinv hfind

private theorem bareissElimCols_inv_aux {T : IntTable} (hT : T.WellFormed) :
    ∀ k ≤ T.numCols, BareissInv T k ((List.range k).foldl bareissStep (bareissInit T))
  | 0, _ => bareissInv_init hT
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact bareissInv_step hk (bareissElimCols_inv_aux hT k (Nat.le_of_succ_le hk))

/-- Correctness invariant for `bareissElimCols` across columns `< colLimit ≤ T.numCols`. -/
theorem bareissElimCols_inv {T : IntTable} (hT : T.WellFormed) {colLimit : ℕ}
    (hlim : colLimit ≤ T.numCols) :
    BareissInv T colLimit (bareissElimCols T colLimit) :=
  bareissElimCols_inv_aux hT colLimit hlim

/-- Correctness invariant for full `bareissElim`. -/
theorem bareissElim_inv {T : IntTable} (hT : T.WellFormed) :
    BareissInv T T.numCols (bareissElim T) :=
  bareissElimCols_inv hT (le_refl _)

/-! ### Executable rational RREF, rank, row basis, kernel basis, and linear solver -/

private theorem nodup_length_le_of_lt {l : List ℕ} {m : ℕ} (hnodup : l.Nodup)
    (hlt : ∀ x ∈ l, x < m) : l.length ≤ m :=
  (hnodup.subperm fun x hx => List.mem_range.mpr (hlt x hx)).length_le.trans_eq List.length_range

/-! ### Bit-length and magnitude bounds -/

/-- Uniform Hadamard/factorial upper bound `(min m n + 1)! * (B + 1) ^ (min m n + 1)`. -/
def stageEntryBound (m n B : ℕ) : ℕ :=
  (min m n + 1).factorial * (B + 1) ^ (min m n + 1)

theorem one_le_stageEntryBound (m n B : ℕ) : 1 ≤ stageEntryBound m n B :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.succ_pos B))

theorem stageEntryBound_mono_left {m n₁ n₂ B : ℕ} (h : n₁ ≤ n₂) :
    stageEntryBound m n₁ B ≤ stageEntryBound m n₂ B := by
  unfold stageEntryBound
  gcongr

theorem bareissInv_pivotRows_length_le {T : IntTable} {c : ℕ} {st : BareissState}
    (hinv : BareissInv T c st) : st.pivotRows.length ≤ min T.numRows T.numCols :=
  Nat.le_min.mpr
    ⟨nodup_length_le_of_lt hinv.row_nodup hinv.row_lt,
      hinv.len_eq ▸ nodup_length_le_of_lt
        (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hinv.col_strict) hinv.col_dim⟩

/-- Every entry and pivot determinant in any state satisfying `BareissInv T c st` is bounded in
magnitude by `stageEntryBound T.numRows T.numCols B`. -/
theorem bareissInv_entry_bound {T : IntTable} {c : ℕ} {st : BareissState}
    (hinv : BareissInv T c st) {B : ℕ} (hB : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols,
      |T.toMatrix i j| ≤ B) :
    (∀ i : Fin T.numRows, ∀ j : Fin T.numCols,
      |st.table.entry i.val j.val| ≤ (stageEntryBound T.numRows T.numCols B : ℤ)) ∧
      |st.pivotDet| ≤ (stageEntryBound T.numRows T.numCols B : ℤ) := by
  have hk_le := bareissInv_pivotRows_length_le hinv
  have hS_inj : Function.Injective (finSel st.pivotRows rfl hinv.row_lt) := fun _ _ ha =>
    List.nodup_iff_injective_getElem.mp hinv.row_nodup (congrArg Fin.val ha)
  have hmono : ((st.pivotRows.length + 1).factorial * (B + 1) ^ (st.pivotRows.length + 1) : ℕ) ≤
      stageEntryBound T.numRows T.numCols B := by
    unfold stageEntryBound
    gcongr
  refine ⟨fun i j => ?_, ?_⟩
  · rw [hinv.table_eq i j]
    exact (Matrix.abs_bareissMatrix_le T.toMatrix hB hS_inj _ i j).trans (Int.ofNat_le.mpr hmono)
  · rw [hinv.pivotDet_eq]
    refine (Matrix.abs_pivotDet_le T.toMatrix hB _ _).trans (Int.ofNat_le.mpr (le_trans ?_ hmono))
    gcongr <;> omega

end Cslib.LinearAlgebra
