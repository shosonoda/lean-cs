import Architect
import TC0SubExp.Uniform.Side.LinAlg
import TC0SubExp.Uniform.Side.ElimList

/-!
# Determinants, adjugates and basis selection on first-order data

List twins of `detZ`, `adjZ` and `basisSel` (`Uniform/Side/LinAlg.lean`), for the certificates of
`Uniform/Side/BasisCert.lean`: each is one run of the elimination on lists `elimL`
(`Uniform/Side/ElimList.lean`) followed by list passes, with no further loop.

* `signHead`, `listSign_eq_tails`: the sign of a sequence as a product over its tails.
* `detL n rows`, `detL_eq`: the determinant of the `n × n` table read from `rows` (`0` for a
  missing entry); no hypothesis.
* `updRowL`, `adjL`, `adjL_eq`, `adjTabL`: the adjugate entry by entry.
* `selL c m vs`, `selL_eq`, `basisSel_rank_eq`, `basisSel_sel_eq`, `basisSel_row_eq`: the pivot
  rows and the pivot columns of the elimination of the `c × m` table of a family of vectors;
  the basis selection `basisSel` reads them.
-/

namespace TC0SubExp.Uniform.Side

open Matrix Cslib Cslib.LinearAlgebra

/-! ## Signs as products over tails -/

@[blueprint "uni:lal-sign-head"
  (statement := /-- The factor of the first element of a sequence $a_0,a_1,\dots$ in its sign:
    $\prod_{j>0}\epsilon_{0j}$ ($1$ for the empty sequence). -/)]
def signHead : List ℕ → ℤ
  | [] => 1
  | a :: l => (l.map fun b => if a < b then (1 : ℤ) else -1).prod

@[blueprint "uni:lal-list-sign-tails"
  (statement := /-- The sign of a sequence is the product of the factors of the first elements
    of its tails. -/)]
theorem listSign_eq_tails (l : List ℕ) : listSign l = (l.tails.map signHead).prod := by
  induction l with
  | nil => simp [listSign, signHead]
  | cons a l ih => simp [listSign, signHead, ih]

/-! ## Determinants -/

@[blueprint "uni:lal-det-l"
  (statement := /-- The determinant on lists: run the elimination on lists on the $n\times n$
    table read from a list of rows; if there are $n$ pivots, return the product of the signs of
    the pivot rows and of the pivot columns and of the pivot determinant, otherwise $0$. -/)]
def detL (n : ℕ) (rows : List (List ℤ)) : ℤ :=
  if (elimL n n rows).2.2.1.length = n then
    listSign (elimL n n rows).2.2.1 * listSign (elimL n n rows).2.2.2 * (elimL n n rows).2.1
  else 0

@[blueprint "uni:lal-mat-l"
  (statement := /-- The $n\times n$ matrix read from a list of rows ($0$ for a missing
    entry). -/)]
def matL (n : ℕ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => entryL rows i j

@[blueprint "uni:lal-norm-t-eq"
  (statement := /-- The normalized $n\times n$ table of a list of rows is the table of the matrix
    read from it. -/)]
theorem normT_eq_ofMatrix (n : ℕ) (rows : List (List ℤ)) :
    normT n n rows = RowTable.ofMatrix (matL n rows) := by
  refine RowTable.eq_of_wellFormed_of_entry_eq (normT_wellFormed n n rows)
    (RowTable.wellFormed_ofMatrix _) rfl rfl fun i hi j hj => ?_
  exact (RowTable.entry_tabulate_of_lt _ hi hj).trans
    (RowTable.entry_ofMatrix_of_lt (matL n rows) hi hj).symm

@[blueprint "uni:lal-det-l-eq"
  (statement := /-- \textbf{The determinant on lists.} $\mathrm{detL}(n,\mathit{rows})=\det A$
    for the $n\times n$ matrix $A$ read from the list of rows (no hypothesis on the list). -/)]
theorem detL_eq (n : ℕ) (rows : List (List ℤ)) : detL n rows = (matL n rows).det := by
  rw [← detZ_eq, detL, elimL_eq, normT_eq_ofMatrix]
  rfl

@[blueprint "uni:lal-det-l-of-matrix"
  (statement := /-- For an integer square matrix $A$, the determinant on lists of the list of its
    rows is $\det A$. -/)]
theorem detL_ofMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    detL n (RowTable.ofMatrix A).rows = A.det := by
  rw [detL_eq]
  congr 1
  ext i j
  exact RowTable.entry_ofMatrix_of_lt A i.isLt j.isLt

/-! ## Adjugates -/

@[blueprint "uni:lal-upd-row-l"
  (statement := /-- The $n\times n$ list of rows read from a list of rows, with the row $j$
    replaced by the unit vector $e_i$. -/)]
def updRowL (n : ℕ) (rows : List (List ℤ)) (i j : ℕ) : List (List ℤ) :=
  tabL n n fun r c => if r = j then (if c = i then 1 else 0) else entryL rows r c

@[blueprint "uni:lal-adj-l"
  (statement := /-- The adjugate entry on lists: $\mathrm{adjL}(n,\mathit{rows},i,j)$ is the
    determinant on lists of the rows with the row $j$ replaced by $e_i$. -/)]
def adjL (n : ℕ) (rows : List (List ℤ)) (i j : ℕ) : ℤ := detL n (updRowL n rows i j)

@[blueprint "uni:lal-adj-l-eq"
  (statement := /-- $\mathrm{adjL}(n,\mathit{rows},i,j)=\operatorname{adj}(A)_{ij}$ for the
    $n\times n$ matrix $A$ read from the list of rows. -/)]
theorem adjL_eq (n : ℕ) (rows : List (List ℤ)) (i j : Fin n) :
    adjL n rows i j = (matL n rows).adjugate i j := by
  rw [← adjZ_eq, adjZ, adjL, detL_eq, detZ_eq]
  congr 1
  ext r c
  have e := RowTable.entry_tabulate_of_lt (fun r c : ℕ => if r = (j : ℕ) then
    (if c = (i : ℕ) then (1 : ℤ) else 0) else entryL rows r c) r.isLt c.isLt
  simp only [matL, of_apply, updRowL, updateRow_apply, Pi.single_apply]
  rw [← tabulate_rows, entryL_eq, e]
  have hr : (r : ℕ) = j ↔ r = j := Fin.val_inj
  have hc : (c : ℕ) = i ↔ c = i := Fin.val_inj
  by_cases r = j <;> by_cases c = i <;> simp_all [eq_comm]

@[blueprint "uni:lal-adj-tab-l"
  (statement := /-- The adjugate on lists: the $n\times n$ list of rows of the entries
    $\mathrm{adjL}(n,\mathit{rows},i,j)$. -/)]
def adjTabL (n : ℕ) (rows : List (List ℤ)) : List (List ℤ) := tabL n n (adjL n rows)

@[blueprint "uni:lal-adj-tab-l-eq"
  (statement := /-- The entry $(i,j)$ of the adjugate on lists is $\operatorname{adj}(A)_{ij}$. -/)]
theorem entryL_adjTabL (n : ℕ) (rows : List (List ℤ)) (i j : Fin n) :
    entryL (adjTabL n rows) i j = (matL n rows).adjugate i j := by
  rw [← adjL_eq]
  simp [adjTabL, tabL, entryL, List.getD_eq_getElem?_getD]

/-! ## Basis selection -/

@[blueprint "uni:lal-sel-l"
  (statement := /-- The basis selection on lists: the pivot rows and the pivot columns of the
    elimination on lists of the $c\times m$ table of a list of $c$ vectors. -/)]
def selL (c m : ℕ) (vs : List (List ℤ)) : List ℕ × List ℕ :=
  ((elimL c m vs).2.2.1, (elimL c m vs).2.2.2)

section BasisSel

variable {ι : Type*} {c : ℕ}

@[blueprint "uni:lal-sel-matrix-rows"
  (statement := /-- The list of rows of the table of the matrix $(v_a(i_b))_{a,b}$ is the list of
    the vectors $(v_a(i_0),\dots,v_a(i_{m-1}))$. -/)]
theorem selMatrix_rows (rows : List ι) (v : Fin c → ι → ℤ) :
    (RowTable.ofMatrix (selMatrix rows v)).rows =
      (List.finRange c).map fun a => rows.map (v a) := by
  simp only [RowTable.ofMatrix, selMatrix, of_apply, List.ofFn_eq_map]
  refine List.map_congr_left fun a _ => ?_
  exact List.ext_getElem (by simp) fun b h1 h2 => by simp

@[blueprint "uni:lal-sel-l-eq"
  (statement := /-- The basis selection on lists of the vectors
    $(v_a(i_0),\dots,v_a(i_{m-1}))_{a<c}$ gives the pivot rows and the pivot columns of the
    elimination of the basis selection. -/)]
theorem selL_eq (rows : List ι) (v : Fin c → ι → ℤ) :
    selL c rows.length ((List.finRange c).map fun a => rows.map (v a)) =
      ((selState rows v).pivotRows, (selState rows v).pivotCols) := by
  rw [selL, ← selMatrix_rows]
  have h := elimL_eq_of_wellFormed (RowTable.wellFormed_ofMatrix (selMatrix rows v))
  simp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] at h
  rw [h]
  rfl

@[blueprint "uni:lal-basis-sel-rank"
  (statement := /-- The rank of the basis selection is the number of pivot rows of the basis
    selection on lists. -/)]
theorem basisSel_rank_eq (rows : List ι) (hrows : ∀ i, i ∈ rows) (v : Fin c → ι → ℤ) :
    (basisSel rows hrows v).rank =
      (selL c rows.length ((List.finRange c).map fun a => rows.map (v a))).1.length := by
  rw [selL_eq]
  rfl

@[blueprint "uni:lal-basis-sel-sel"
  (statement := /-- The selected vectors of the basis selection are the pivot rows of the basis
    selection on lists. -/)]
theorem basisSel_sel_eq (rows : List ι) (hrows : ∀ i, i ∈ rows) (v : Fin c → ι → ℤ) :
    (List.ofFn fun h => ((basisSel rows hrows v).sel h : ℕ)) =
      (selL c rows.length ((List.finRange c).map fun a => rows.map (v a))).1 := by
  rw [selL_eq]
  exact List.ofFn_getElem

@[blueprint "uni:lal-basis-sel-row"
  (statement := /-- The selected rows of the basis selection are the entries of the list
    $i_0,\dots,i_{m-1}$ at the pivot columns of the basis selection on lists. -/)]
theorem basisSel_row_eq (rows : List ι) (hrows : ∀ i, i ∈ rows) (v : Fin c → ι → ℤ) :
    (selL c rows.length ((List.finRange c).map fun a => rows.map (v a))).2.map (rows[·]?) =
      List.ofFn fun k => some ((basisSel rows hrows v).row k) := by
  rw [selL_eq]
  have inv := selState_inv rows v
  apply List.ext_getElem
  · simp [basisSel, inv.len_eq]
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, basisSel, finSel]
    exact List.getElem?_eq_getElem _

end BasisSel

end TC0SubExp.Uniform.Side
