import Architect
import TC0SubExp.ToCslib.BinarySize
import TC0SubExp.Uniform.Side.Kernel

/-!
# The integer elimination on first-order data

A list-level twin of the fraction-free Bareiss–Jordan elimination of the port
(`ToCslib/BareissElim.lean`), for the certificate in `LinAlgCert.lean`. The data are those of
the abstract model: numbers, integers, lists and pairs.

* `ElimSt`: a state as a tuple (rows of the table, pivot determinant, pivot rows, pivot
  columns); `toSt` reads a `BareissState` as such a tuple.
* `stepL`, `elimL m n rows`: one column step and the left fold over the columns `0, …, n - 1`,
  started from the table `normRows m n rows` (the `m × n` table read from `rows`, with `0` for a
  missing entry).
* `elimL_eq`: `elimL m n rows` is the state of `bareissElim` on the table `normT m n rows`;
  `elimL_eq_of_wellFormed`: on a well-formed table `T` it is `toSt (bareissElim T)`.
* `elimL_prefix_bound`: the state after any number of columns has an `m × n` table and a pivot
  determinant bounded by `stageEntryBound m n B`, pivot rows below `m` and pivot columns below
  `n`, at most `min m n` of each, when the entries of `rows` are bounded by `B`. This is the
  size invariant of the fold; it holds for **every** input, since the table is normalized first.
* `kerVecL`, `kerVecL_eq`: the integer kernel vector `kerVecZ` as a list.
* `size_stageEntryBound_le`: the bit-length bound of the source (dropped in the port of
  `BareissElim.lean` for want of `BinarySize.lean`).
-/

namespace TC0SubExp.Uniform.Side

open Cslib Cslib.LinearAlgebra

/-! ## The bit length of the entry bound -/

@[blueprint "uni:side-size-stage-entry-bound"
  (statement := /-- The bit length of $E=(\min(m,n)+1)!\,(B+1)^{\min(m,n)+1}$ is at most
    $(\min(m,n)+1)\,(|\min(m,n)+1|+|B+1|)+2$, where $|\cdot|$ is the number of binary
    digits. -/)]
theorem size_stageEntryBound_le (m n B : ℕ) :
    (stageEntryBound m n B).size ≤
      (min m n + 1) * ((min m n + 1).size + (B + 1).size) + 2 := by
  unfold stageEntryBound
  have h1 := Nat.size_mul_le ((min m n + 1).factorial) ((B + 1) ^ (min m n + 1))
  have h2 := Nat.size_factorial_le (min m n + 1)
  have h3 := Nat.size_pow_le (B + 1) (min m n + 1)
  rw [Nat.mul_add]
  omega

/-! ## States as tuples -/

/-- A state of the elimination as first-order data: the rows of the table, the pivot
determinant, the pivot rows and the pivot columns. -/
abbrev ElimSt := List (List ℤ) × ℤ × List ℕ × List ℕ

@[blueprint "uni:side-to-st"
  (statement := /-- A state of the elimination read as a tuple (rows of the table, pivot
    determinant, pivot rows, pivot columns). -/)]
def toSt (st : BareissState) : ElimSt :=
  (st.table.rows, st.pivotDet, st.pivotRows, st.pivotCols)

@[blueprint "uni:side-entry-l"
  (statement := /-- The entry $(i,j)$ of a list of rows, $0$ if there is none. -/)]
def entryL (rows : List (List ℤ)) (i j : ℕ) : ℤ :=
  (rows.getD i []).getD j 0

@[blueprint "uni:side-tab-l"
  (statement := /-- The $m\times n$ list of rows with entries $g(i,j)$. -/)]
def tabL (m n : ℕ) (g : ℕ → ℕ → ℤ) : List (List ℤ) :=
  (List.range m).map fun i => (List.range n).map fun j => g i j

@[blueprint "uni:side-norm-rows"
  (statement := /-- The $m\times n$ table read from a list of rows ($0$ for a missing
    entry). -/)]
def normRows (m n : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  tabL m n (entryL rows)

@[blueprint "uni:side-norm-t"
  (statement := /-- The $m\times n$ table read from a list of rows, as a table. -/)]
def normT (m n : ℕ) (rows : List (List ℤ)) : IntTable :=
  RowTable.tabulate m n (entryL rows)

@[blueprint "uni:side-piv-cands"
  (statement := /-- The candidate pivot rows of column $c$: the rows $r<m$ that are not pivot
    rows yet and have a nonzero entry in column $c$. -/)]
def pivCands (m : ℕ) (s : ElimSt) (c : ℕ) : List ℕ :=
  (List.range m).filter fun r => !decide (r ∈ s.2.2.1) && !decide (entryL s.1 r c = 0)

@[blueprint "uni:side-pivot-tab"
  (statement := /-- The table after a pivot step at row $p$ and column $c$: row $p$ is kept,
    every other entry becomes $(T_{pc}T_{ij}-T_{ic}T_{pj})/\Delta$. -/)]
def pivotTab (m n : ℕ) (s : ElimSt) (p c : ℕ) : List (List ℤ) :=
  tabL m n fun i j => if i = p then entryL s.1 p j
    else (entryL s.1 p c * entryL s.1 i j - entryL s.1 i c * entryL s.1 p j) / s.2.1

@[blueprint "uni:side-step-l"
  (statement := /-- One column step of the elimination on tuples: if column $c$ has a
    candidate pivot row, take the first one $p$ and pivot; otherwise keep the state. -/)]
def stepL (m n : ℕ) (s : ElimSt) (c : ℕ) : ElimSt :=
  match pivCands m s c with
  | [] => s
  | p :: _ => (pivotTab m n s p c, entryL s.1 p c, s.2.2.1 ++ [p], s.2.2.2 ++ [c])

@[blueprint "uni:side-elim-l"
  (statement := /-- The elimination on tuples: the left fold of the column step over the
    columns $0,\dots,n-1$, from the normalized $m\times n$ table, pivot determinant $1$ and
    no pivots. -/)]
def elimL (m n : ℕ) (rows : List (List ℤ)) : ElimSt :=
  (List.range n).foldl (stepL m n) (normRows m n rows, 1, [], [])

/-! ## Equality with the port -/

@[blueprint "uni:side-entry-l-eq"
  (statement := /-- The entry of a list of rows is the entry of the table with these rows. -/)]
theorem entryL_eq (T : IntTable) (i j : ℕ) : entryL T.rows i j = T.entry i j := rfl

@[blueprint "uni:side-tabulate-rows"
  (statement := /-- The rows of a tabulated table are the tabulated list of rows. -/)]
theorem tabulate_rows (m n : ℕ) (g : ℕ → ℕ → ℤ) :
    (RowTable.tabulate m n g).rows = tabL m n g := rfl

@[blueprint "uni:side-find-pivot-row-eq"
  (statement := /-- The pivot row found by the port is the first candidate pivot row. -/)]
theorem findPivotRow_eq (st : BareissState) (c : ℕ) :
    findPivotRow st c = (pivCands st.table.numRows (toSt st) c).head? := by
  simp only [findPivotRow, pivCands, toSt, entryL_eq, List.head?_filter]
  congr 1

@[blueprint "uni:side-bareiss-step-dims"
  (statement := /-- A column step keeps the dimensions of the table. -/)]
theorem bareissStep_dims (st : BareissState) (c : ℕ) :
    (bareissStep st c).table.numRows = st.table.numRows ∧
      (bareissStep st c).table.numCols = st.table.numCols := by
  unfold bareissStep
  split <;> simp

@[blueprint "uni:side-step-l-to-st"
  (statement := /-- On a state with an $m\times n$ table, the column step on tuples is the column
    step of the port. -/)]
theorem stepL_toSt {m n : ℕ} (st : BareissState) (hm : st.table.numRows = m)
    (hn : st.table.numCols = n) (c : ℕ) : stepL m n (toSt st) c = toSt (bareissStep st c) := by
  have hf := findPivotRow_eq st c
  rw [hm] at hf
  unfold stepL bareissStep
  rcases h : pivCands m (toSt st) c with _ | ⟨p, r⟩
  · rw [h] at hf
    simp [hf]
  · rw [h] at hf
    simp only [List.head?_cons] at hf
    simp only [hf, toSt, pivotTab, hm, hn, tabulate_rows, entryL_eq]

@[blueprint "uni:side-foldl-step-l-to-st"
  (statement := /-- On a state with an $m\times n$ table, folding the column step on tuples over a
    list of columns is folding the column step of the port. -/)]
theorem foldl_stepL_toSt {m n : ℕ} (l : List ℕ) (st : BareissState)
    (hm : st.table.numRows = m) (hn : st.table.numCols = n) :
    l.foldl (stepL m n) (toSt st) = toSt (l.foldl bareissStep st) := by
  induction l generalizing st with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, List.foldl_cons, stepL_toSt st hm hn c]
    exact ih _ ((bareissStep_dims st c).1.trans hm) ((bareissStep_dims st c).2.trans hn)

@[blueprint "uni:side-norm-t-wf"
  (statement := /-- The normalized table is well-formed. -/)]
theorem normT_wellFormed (m n : ℕ) (rows : List (List ℤ)) : (normT m n rows).WellFormed :=
  RowTable.wellFormed_tabulate _ _ _

@[blueprint "uni:side-elim-l-prefix"
  (statement := /-- The state on tuples after the first $j$ columns is the state of the port after
    $\min(j,n)$ columns on the normalized table. -/)]
theorem elimL_prefix (m n : ℕ) (rows : List (List ℤ)) (j : ℕ) :
    ((List.range n).take j).foldl (stepL m n) (normRows m n rows, 1, [], []) =
      toSt (bareissElimCols (normT m n rows) (min j n)) := by
  rw [List.take_range, Nat.min_comm]
  exact foldl_stepL_toSt (st := bareissInit (normT m n rows)) _ rfl rfl

@[blueprint "uni:side-elim-l-eq"
  (statement := /-- The elimination on tuples is the elimination of the port on the
    normalized table. -/)]
theorem elimL_eq (m n : ℕ) (rows : List (List ℤ)) :
    elimL m n rows = toSt (bareissElim (normT m n rows)) := by
  have h := elimL_prefix m n rows n
  rw [List.take_of_length_le (by simp), Nat.min_self] at h
  exact h

@[blueprint "uni:side-norm-t-of-wf"
  (statement := /-- Normalizing a well-formed table gives the table itself. -/)]
theorem normT_of_wellFormed {T : IntTable} (hT : T.WellFormed) :
    normT T.numRows T.numCols T.rows = T :=
  RowTable.tabulate_entry hT

@[blueprint "uni:side-elim-l-eq-wf"
  (statement := /-- On a well-formed $m\times n$ table the elimination on tuples is the
    elimination of the port. -/)]
theorem elimL_eq_of_wellFormed {T : IntTable} (hT : T.WellFormed) :
    elimL T.numRows T.numCols T.rows = toSt (bareissElim T) := by
  rw [elimL_eq, normT_of_wellFormed hT]

/-! ## The size invariant of the fold -/

@[blueprint "uni:side-abs-entry-l-le"
  (statement := /-- If every entry of a list of rows is at most $B$ in absolute value, so is every
    entry read from it. -/)]
theorem abs_entryL_le {rows : List (List ℤ)} {B : ℕ} (hB : ∀ r ∈ rows, ∀ e ∈ r, |e| ≤ B)
    (i j : ℕ) : |entryL rows i j| ≤ B :=
  RowTable.entry_rel_of_mem (T := ⟨0, 0, rows⟩) (P := fun e : ℤ => |e| ≤ B)
    (by simp) hB i j

@[blueprint "uni:side-elim-l-prefix-bound"
  (statement := /-- \textbf{Size invariant of the elimination.} Let the entries of the list of
    rows be at most $B$ in absolute value and $E=(\min(m,n)+1)!\,(B+1)^{\min(m,n)+1}$. After
    any number of column steps, the table has $m$ rows of length $n$ with entries at most $E$,
    the pivot determinant is at most $E$, and there are at most $m$ pivot rows, each below $m$,
    and at most $n$ pivot columns, each below $n$. -/)]
theorem elimL_prefix_bound (m n : ℕ) (rows : List (List ℤ)) {B : ℕ}
    (hB : ∀ r ∈ rows, ∀ e ∈ r, |e| ≤ B) (j : ℕ) :
    let s := ((List.range n).take j).foldl (stepL m n) (normRows m n rows, 1, [], [])
    s.1.length = m ∧
      (∀ r ∈ s.1, r.length = n ∧ ∀ e ∈ r, |e| ≤ (stageEntryBound m n B : ℤ)) ∧
      |s.2.1| ≤ (stageEntryBound m n B : ℤ) ∧
      (∀ p ∈ s.2.2.1, p < m) ∧ s.2.2.1.length ≤ m ∧
      (∀ c ∈ s.2.2.2, c < n) ∧ s.2.2.2.length ≤ n := by
  intro s
  have hs : s = toSt (bareissElimCols (normT m n rows) (min j n)) := elimL_prefix m n rows j
  set T := normT m n rows with hT
  have inv : BareissInv T (min j n) (bareissElimCols T (min j n)) :=
    bareissElimCols_inv (normT_wellFormed m n rows) (min_le_right _ _)
  have hBT : ∀ i : Fin T.numRows, ∀ j : Fin T.numCols, |T.toMatrix i j| ≤ B := fun i j' => by
    change |(RowTable.tabulate m n (entryL rows)).entry i j'| ≤ B
    rw [RowTable.entry_tabulate_of_lt (m := m) (n := n) _ i.isLt j'.isLt]
    exact abs_entryL_le hB _ _
  obtain ⟨hent, hdet⟩ := bareissInv_entry_bound inv hBT
  have hk := bareissInv_pivotRows_length_le inv
  have hwf := inv.wellFormed
  obtain ⟨hdm, hdn⟩ := inv.dims
  rw [hs]
  simp only [toSt]
  set st := bareissElimCols T (min j n)
  have hm : T.numRows = m := rfl
  have hn : T.numCols = n := rfl
  refine ⟨hwf.1.trans (hdm.trans hm), fun r hr => ⟨(hwf.2 r hr).trans (hdn.trans hn),
    fun e he => ?_⟩, hdet,
    fun p hp => inv.row_lt p hp, by omega, fun c hc => inv.col_dim c hc,
    by rw [← inv.len_eq]; omega⟩
  obtain ⟨i, j', hi, hj', rfl⟩ := RowTable.exists_entry_eq_of_mem hr he
  have hi' : i < T.numRows := by rw [← hdm, ← hwf.1]; exact hi
  have hj'' : j' < T.numCols := by rw [← hdn, ← hwf.2 r hr]; exact hj'
  exact hent ⟨i, hi'⟩ ⟨j', hj''⟩

/-! ## The kernel vector as a list -/

@[blueprint "uni:side-free-col-l"
  (statement := /-- The columns $j<n$ that are not in a list of pivot columns, in increasing
    order. -/)]
def freeColL (n : ℕ) (cols : List ℕ) : List ℕ :=
  (List.range n).filter fun j => !decide (j ∈ cols)

@[blueprint "uni:side-piv-row-of"
  (statement := /-- The pivot row paired with a pivot column $c$ in the lists of pivot rows
    and columns ($0$ if $c$ is not a pivot column). -/)]
def pivRowOf (prows pcols : List ℕ) (c : ℕ) : ℕ :=
  (((prows.zip pcols).filter fun q => decide (q.2 = c)).headD (0, 0)).1

@[blueprint "uni:side-ker-vec-of-st-l"
  (statement := /-- The kernel vector of a state on tuples at a non-pivot column $j$, as a list
    of length $n$: $\Delta$ at $j$, $-T_{S_a,j}$ at the pivot column $C_a$, $0$ elsewhere. -/)]
def kerVecOfStL (n : ℕ) (s : ElimSt) (j : ℕ) : List ℤ :=
  (List.range n).map fun c =>
    if c = j then s.2.1
    else if c ∈ s.2.2.2 then -entryL s.1 (pivRowOf s.2.2.1 s.2.2.2 c) j else 0

@[blueprint "uni:side-ker-vec-l"
  (statement := /-- The integer kernel vector of an $m\times n$ list of rows: the vector of the
    final state of the elimination on tuples at the first non-pivot column (the zero list if
    there is none). -/)]
def kerVecL (m n : ℕ) (rows : List (List ℤ)) : List ℤ :=
  match freeColL n (elimL m n rows).2.2.2 with
  | [] => List.replicate n 0
  | j :: _ => kerVecOfStL n (elimL m n rows) j

@[blueprint "uni:side-piv-row-of-eq"
  (statement := /-- For lists of pivot rows and columns of the same length, the pivot row of a
    column is the row at the index of the column. -/)]
theorem pivRowOf_eq : ∀ (prows pcols : List ℕ), prows.length = pcols.length → ∀ c : ℕ,
    pivRowOf prows pcols c = prows.getD (pcols.idxOf c) 0
  | [], [], _, _ => rfl
  | p :: ps, q :: qs, h, c => by
    have ih := pivRowOf_eq ps qs (by simpa using h) c
    unfold pivRowOf at ih ⊢
    by_cases hq : q = c
    · subst hq
      simp
    · rw [List.zip_cons_cons, List.filter_cons_of_neg (by simpa using hq),
        List.idxOf_cons_ne _ hq, Nat.succ_eq_add_one, List.getD_cons_succ, ← ih]

@[blueprint "uni:side-free-col-l-head"
  (statement := /-- The first free column on lists is the free column of `freeCol`. -/)]
theorem freeColL_head? (n : ℕ) (cols : List ℕ) :
    (freeColL n cols).head? = (freeCol n cols).map Fin.val := by
  unfold freeColL freeCol
  have hr : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) (by simp)
  rw [List.head?_filter, hr, List.find?_map]
  congr 2

@[blueprint "uni:side-ker-vec-l-eq"
  (statement := /-- The kernel vector on lists is $\mathrm{kerVecZ}$: for
    $A\in\mathbb Z^{r\times c}$, the kernel vector of the list of rows of $A$ is the list of
    the entries of $\mathrm{kerVecZ}(A)$. -/)]
theorem kerVecL_eq {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) :
    kerVecL r c (RowTable.ofMatrix A).rows = List.ofFn (kerVecZ A) := by
  have hwf := RowTable.wellFormed_ofMatrix A
  have he : elimL r c (RowTable.ofMatrix A).rows = toSt (bareissElim (RowTable.ofMatrix A)) :=
    elimL_eq_of_wellFormed hwf
  have inv := bareissElim_inv hwf
  set st := bareissElim (RowTable.ofMatrix A)
  have hh := freeColL_head? c st.pivotCols
  unfold kerVecL kerVecZ
  rw [he]
  rcases hf : freeCol c st.pivotCols with _ | j
  · rw [hf, Option.map_none, List.head?_eq_none_iff] at hh
    simp only [toSt]
    rw [hh]
    simp [List.ofFn_const]
  · rw [hf, Option.map_some, List.head?_eq_some_iff] at hh
    obtain ⟨t, ht⟩ := hh
    simp only [toSt]
    rw [ht]
    apply List.ext_getElem (by simp [kerVecOfStL])
    intro i h1 h2
    simp only [kerVecOfStL, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      kerVecOfState]
    rw [pivRowOf_eq _ _ inv.len_eq]
    simp [Fin.ext_iff, entryL_eq]
    rfl

end TC0SubExp.Uniform.Side
