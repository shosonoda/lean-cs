import Architect
import TC0SubExp.ToCslib.BareissElim
import TC0SubExp.Atlas.Rounding

/-!
# Integer kernel vectors by fraction-free elimination

The computable replacement of `Atlas.exists_kernel_vector` (`Atlas/Rounding.lean`) for integer
matrices. `kerVecZ A` runs the Bareiss–Jordan elimination of the port
(`ToCslib/BareissElim.lean`) on `A`, takes the first non-pivot column `j` and returns the
integer vector with `pivotDet` at `j`, minus the final table entry `(S a, j)` at each pivot
column `C a`, and `0` elsewhere: `pivotDet` times the canonical kernel vector
`Matrix.kernelBasisVec` of the rational reduced form.

* `kerVecZ_spec`: if `A` has fewer rows than columns, `kerVecZ A` is nonzero, lies in the kernel
  and its entries are at most `(r+1)! (B+1)^(r+1)` when the entries of `A` are at most `B`
  (the Hadamard-type bound `stageEntryBound` of the port).
* `kerVecOn`, `kerVecOn_spec`: the same on a list of rows and a list of columns of a matrix
  over arbitrary index types (the form of `exists_kernel_vector`: the vector is supported on
  the given columns and orthogonal to the given rows).
* `exists_kernel_vector_of_int`: the conclusion of `exists_kernel_vector` for a rational matrix
  with integer entries, with the vector `kerVecOn`.

`kerVecZ` is total: when every column is a pivot column (excluded by `r < c`) it returns `0`;
every statement about it carries `r < c`.
-/

namespace TC0SubExp.Uniform.Side

open Finset Matrix Cslib Cslib.LinearAlgebra

/-! ## The vector of one elimination state -/

@[blueprint "uni:side-free-col"
  (statement := /-- The first column $j<c$ that is not in a list of pivot columns, if any. -/)]
def freeCol (c : ℕ) (cols : List ℕ) : Option (Fin c) :=
  (List.finRange c).find? fun j => !cols.contains j.val

@[blueprint "uni:side-ker-vec-of-state"
  (statement := /-- The integer kernel vector of an elimination state at a non-pivot column
    $j$: $\Delta$ at $j$, $-T_{S_a,j}$ at the pivot column $C_a$, and $0$ elsewhere, where
    $\Delta$ is the pivot determinant and $T$ the final table. -/)]
def kerVecOfState {c : ℕ} (st : BareissState) (j : Fin c) : Fin c → ℤ := fun c' =>
  if c' = j then st.pivotDet
  else if c'.val ∈ st.pivotCols then
    -st.table.entry (st.pivotRows.getD (st.pivotCols.idxOf c'.val) 0) j.val
  else 0

@[blueprint "uni:side-ker-vec-z"
  (statement := /-- The integer kernel vector of an integer matrix $A\in\mathbb Z^{r\times c}$:
    run the fraction-free Bareiss--Jordan elimination on $A$ and take the vector of the final
    state at the first non-pivot column ($0$ if there is none). -/)]
def kerVecZ {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) : Fin c → ℤ :=
  match freeCol c (bareissElim (RowTable.ofMatrix A)).pivotCols with
  | none => fun _ => 0
  | some j => kerVecOfState (bareissElim (RowTable.ofMatrix A)) j

/-! ## Specification -/

@[blueprint "uni:side-free-col-some"
  (statement := /-- If a list of fewer than $c$ numbers is given, a free column
    exists, and it is not in the list. -/)]
theorem freeCol_spec {c : ℕ} {cols : List ℕ} (hlen : cols.length < c) :
    ∃ j, freeCol c cols = some j ∧ j.val ∉ cols := by
  cases h : freeCol c cols with
  | some j =>
    refine ⟨j, rfl, ?_⟩
    have := List.find?_some h
    simpa using this
  | none =>
    exfalso
    have hall : ∀ x ∈ List.range c, x ∈ cols := by
      intro x hx
      have hx' := List.mem_range.mp hx
      have := List.find?_eq_none.mp h ⟨x, hx'⟩ (List.mem_finRange _)
      simpa using this
    have := ((List.nodup_range).subperm hall).length_le
    rw [List.length_range] at this
    omega

@[blueprint "uni:side-ker-vec-z-spec"
  (statement := /-- \textbf{Integer kernel vector.} Let $A\in\mathbb Z^{r\times c}$ with $r<c$
    and $|A_{ij}|\le B$. Then $v=\mathrm{kerVecZ}(A)$ is nonzero, $Av=0$, and
    $|v_j|\le(r+1)!\,(B+1)^{r+1}$ for every $j$. -/)]
theorem kerVecZ_spec {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (h : r < c) {B : ℕ}
    (hB : ∀ i j, |A i j| ≤ B) :
    (∃ j, kerVecZ A j ≠ 0) ∧ A.mulVec (kerVecZ A) = 0 ∧
      ∀ j, |kerVecZ A j| ≤ ((r + 1).factorial : ℤ) * ((B : ℤ) + 1) ^ (r + 1) := by
  classical
  /- Step 1: the terminal state of the elimination and its invariant. -/
  set T : IntTable := RowTable.ofMatrix A with hTdef
  set st := bareissElim T with hst
  have inv : BareissInv T T.numCols st := bareissElim_inv (RowTable.wellFormed_ofMatrix A)
  have hTA : T.toMatrix = A := RowTable.toMatrix_ofMatrix A
  have hk := bareissInv_pivotRows_length_le inv
  have hcnd : st.pivotCols.Nodup := List.Pairwise.imp (fun h => Nat.ne_of_lt h) inv.col_strict
  /- Step 2: a free column exists, since there are at most `r < c` pivot columns. -/
  obtain ⟨j, hfree, hjnot⟩ := freeCol_spec (c := c)
    (by rw [← inv.len_eq]; exact lt_of_le_of_lt (hk.trans (min_le_left _ _)) h)
  have hv : kerVecZ A = kerVecOfState st j := by
    simp only [kerVecZ]
    rw [← hTdef, ← hst, hfree]
  rw [hv]
  set S : Fin st.pivotRows.length → Fin r := finSel st.pivotRows rfl inv.row_lt
  set C : Fin st.pivotRows.length → Fin c := finSel st.pivotCols inv.len_eq inv.col_dim
  have hΔ : pivotDet A S C ≠ 0 := by
    have := inv.pivotDet_ne_zero
    rw [inv.pivotDet_eq, hTA] at this
    exact this
  have htab : ∀ (i : Fin r) (j' : Fin c), st.table.entry i.val j'.val = bareissMatrix A S C i j' :=
    fun i j' => by rw [inv.table_eq i j', hTA]; rfl
  have hterm : ∀ i : Fin r, (∀ a, S a ≠ i) → ∀ j' : Fin c, bareissMatrix A S C i j' = 0 :=
    fun i hi j' => by
      have := inv.term_cols i hi j' j'.isLt
      rwa [hTA] at this
  have hCj : ∀ a, C a ≠ j := fun a hCa => hjnot (by
    rw [← hCa]
    exact List.getElem_mem _)
  /- Step 3: the vector, coordinate by coordinate. -/
  have hpiv : ∀ a, kerVecOfState st j (C a) = -bareissMatrix A S C (S a) j := by
    intro a
    have hmem : (C a).val ∈ st.pivotCols := List.getElem_mem _
    have hidx : st.pivotCols.idxOf (C a).val = a.val :=
      List.Nodup.idxOf_getElem hcnd a.val (inv.len_eq ▸ a.isLt)
    have hrow : st.pivotRows.getD (st.pivotCols.idxOf (C a).val) 0 = (S a).val := by
      rw [hidx, List.getD_eq_getElem _ _ a.isLt]
      rfl
    simp only [kerVecOfState, hCj a, hmem, hrow, ↓reduceIte]
    rw [htab]
  have hpd : st.pivotDet = pivotDet A S C := by
    rw [inv.pivotDet_eq, hTA]
    rfl
  have hfree' : kerVecOfState st j j = pivotDet A S C := by
    simp only [kerVecOfState, ↓reduceIte]
    exact hpd
  have hother : ∀ c', c' ≠ j → (∀ a, C a ≠ c') → kerVecOfState st j c' = 0 := by
    intro c' hc' hC
    have hnot : c'.val ∉ st.pivotCols := by
      intro hm
      obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp hm
      exact hC ⟨a, inv.len_eq ▸ ha⟩ (Fin.ext hae)
    simp only [kerVecOfState, hc', hnot, ↓reduceIte]
  /- Step 4: over `ℚ` the vector is `pivotDet` times `kernelBasisVec`. -/
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hΔq : pivotDet (A.map f) S C ≠ 0 := by
    rw [← map_pivotDet]
    exact Int.cast_ne_zero.mpr hΔ
  have hbq : ∀ i j', bareissMatrix (A.map f) S C i j' = f (bareissMatrix A S C i j') := by
    intro i j'
    rw [← map_bareissMatrix]
    rfl
  have htermq : ∀ i : Fin r, (∀ a, S a ≠ i) → ∀ j' : Fin c,
      bareissMatrix (A.map f) S C i j' = 0 := fun i hi j' => by
    rw [hbq, hterm i hi j', map_zero]
  have hcast : ∀ c', (f (kerVecOfState st j c')) =
      f (pivotDet A S C) * kernelBasisVec (A.map f) S C j c' := by
    intro c'
    by_cases hc : ∃ a, C a = c'
    · obtain ⟨a, rfl⟩ := hc
      rw [hpiv, kernelBasisVec_pivot hΔq, rrefOfBareiss, Matrix.smul_apply, smul_eq_mul, hbq,
        map_neg, map_pivotDet]
      field_simp
    · have hC : ∀ a, C a ≠ c' := not_exists.mp hc
      rw [kernelBasisVec_nonPivot S C j c' hC]
      by_cases hcj : c' = j
      · subst hcj
        simp only [hfree', ↓reduceIte, mul_one]
      · simp only [hother c' hcj hC, hcj, ↓reduceIte, mul_zero, map_zero]
  refine ⟨⟨j, by rw [hfree']; exact hΔ⟩, ?_, ?_⟩
  · /- Step 5: the kernel equation, cast to `ℚ`. -/
    have hker := mulVec_kernelBasisVec hΔq htermq hCj
    funext i
    apply Int.cast_injective (α := ℚ)
    have e := RingHom.map_mulVec f A (kerVecOfState st j) i
    change f _ = _
    rw [e]
    have : (f ∘ kerVecOfState st j) = f (pivotDet A S C) • kernelBasisVec (A.map f) S C j := by
      funext c'
      simp [hcast c']
    rw [this, Matrix.mulVec_smul, hker]
    simp
  · /- Step 6: the entry bound (`bareissInv_entry_bound` and `min r c ≤ r`). -/
    have hB' : ∀ i : Fin T.numRows, ∀ j' : Fin T.numCols, |T.toMatrix i j'| ≤ B := by
      intro i j'
      rw [hTA]
      exact hB i j'
    obtain ⟨hent, hdet⟩ := bareissInv_entry_bound inv hB'
    have hstage : (stageEntryBound T.numRows T.numCols B : ℤ) ≤
        ((r + 1).factorial : ℤ) * ((B : ℤ) + 1) ^ (r + 1) := by
      have : stageEntryBound r c B ≤ (r + 1).factorial * (B + 1) ^ (r + 1) := by
        unfold stageEntryBound
        gcongr
        · exact min_le_left _ _
        · exact min_le_left _ _
      exact_mod_cast this
    intro c'
    refine le_trans ?_ hstage
    by_cases hc : ∃ a, C a = c'
    · obtain ⟨a, rfl⟩ := hc
      rw [hpiv, abs_neg, ← htab]
      exact hent (S a) j
    · by_cases hcj : c' = j
      · subst hcj
        rw [hfree', ← hpd]
        exact hdet
      · rw [hother c' hcj (not_exists.mp hc), abs_zero]
        exact_mod_cast Nat.zero_le _

/-! ## Rows and columns given as lists -/

section OnLists

variable {R C : Type*}

@[blueprint "uni:side-ker-vec-on"
  (statement := /-- For a matrix $A\in\mathbb Z^{R\times C}$, a list of rows $i_0,\dots,i_{s-1}$
    and a list of columns $j_0,\dots,j_{f-1}$: the vector $v\in\mathbb Z^C$ with
    $v_{j_b}=w_b$ and $v_j=0$ off the list, where $w=\mathrm{kerVecZ}$ of the submatrix
    $(A_{i_a j_b})_{a,b}$. -/)]
def kerVecOn [DecidableEq C] (A : R → C → ℤ) (rows : List R) (cols : List C) : C → ℤ :=
  fun j => if h : j ∈ cols then
    kerVecZ (Matrix.of fun (a : Fin rows.length) (b : Fin cols.length) => A rows[a] cols[b])
      ⟨cols.idxOf j, List.idxOf_lt_length_of_mem h⟩
  else 0

@[blueprint "uni:side-sum-cols"
  (statement := /-- A sum over $C$ of a function vanishing off a duplicate-free list of columns
    is the sum over the positions of the list. -/)]
theorem sum_eq_sum_cols [Fintype C] (cols : List C) (hnd : cols.Nodup)
    (g : C → ℤ) (hg : ∀ j, j ∉ cols → g j = 0) :
    ∑ j, g j = ∑ b : Fin cols.length, g cols[b] := by
  classical
  rw [show (∑ b : Fin cols.length, g cols[b]) = ∑ b : Fin cols.length, g cols[b.val] from rfl,
    Fin.sum_univ_fun_getElem cols g, ← List.sum_toFinset g hnd]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  exact hg j (by simpa using hj)

@[blueprint "uni:side-ker-vec-on-spec"
  (statement := /-- \textbf{Integer kernel vector on lists.} Let $A\in\mathbb Z^{R\times C}$,
    let $i_0,\dots,i_{s-1}$ be rows and $j_0,\dots,j_{f-1}$ distinct columns with $s<f$, and
    $|A_{i_a j_b}|\le B$. Then $v=\mathrm{kerVecOn}$ is nonzero, vanishes off the columns of
    the list, satisfies $\sum_jA_{i_aj}v_j=0$ for every $a$, and
    $|v_j|\le(s+1)!\,(B+1)^{s+1}$. -/)]
theorem kerVecOn_spec [Fintype C] [DecidableEq C] (A : R → C → ℤ) (rows : List R)
    (cols : List C) (hnd : cols.Nodup) (h : rows.length < cols.length) {B : ℕ}
    (hB : ∀ i ∈ rows, ∀ j ∈ cols, |A i j| ≤ B) :
    (∃ j, kerVecOn A rows cols j ≠ 0) ∧ (∀ j, j ∉ cols → kerVecOn A rows cols j = 0) ∧
      (∀ i ∈ rows, ∑ j, A i j * kerVecOn A rows cols j = 0) ∧
      ∀ j, |kerVecOn A rows cols j| ≤
        ((rows.length + 1).factorial : ℤ) * ((B : ℤ) + 1) ^ (rows.length + 1) := by
  set M : Matrix (Fin rows.length) (Fin cols.length) ℤ :=
    Matrix.of fun a b => A rows[a] cols[b] with hM
  obtain ⟨⟨b₀, hb₀⟩, hker, hbd⟩ :=
    kerVecZ_spec M h (B := B) fun a b => hB _ (List.getElem_mem _) _ (List.getElem_mem _)
  /- Step 1: the value at the column `cols[b]` is the entry `b` of the vector of `M`. -/
  have hval : ∀ b : Fin cols.length, kerVecOn A rows cols cols[b] = kerVecZ M b := by
    intro b
    have hidx : cols.idxOf cols[b] = b.val := List.Nodup.idxOf_getElem hnd b.val b.isLt
    have hmem : cols[b] ∈ cols := List.getElem_mem _
    simp only [kerVecOn, hmem, dite_true]
    exact congrArg (kerVecZ M) (Fin.ext hidx)
  have hoff : ∀ j, j ∉ cols → kerVecOn A rows cols j = 0 := fun j hj => by
    simp only [kerVecOn, hj, ↓reduceDIte]
  refine ⟨⟨cols[b₀], by rw [hval]; exact hb₀⟩, hoff, ?_, ?_⟩
  · /- Step 2: a row of the list is a row of `M`. -/
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
    rw [sum_eq_sum_cols cols hnd _ fun j hj => by rw [hoff j hj, mul_zero]]
    have := congrFun hker ⟨a, ha⟩
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun b _ => by rw [hval]; rfl
  · /- Step 3: the bound. -/
    intro j
    by_cases hj : j ∈ cols
    · obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hj
      rw [show cols[b] = cols[(⟨b, hb⟩ : Fin cols.length)] from rfl, hval]
      exact hbd _
    · rw [hoff j hj, abs_zero]
      positivity

@[blueprint "uni:side-kernel-vector-int"
  (statement := /-- \textbf{The kernel vector lemma, computed.} Let $A\in\mathbb Q^{R\times C}$
    have integer entries $A_{ij}=A'_{ij}$, let $S\subseteq R$, $F\subseteq C$ with $|S|<|F|$,
    enumerated by duplicate-free lists. Then $v=\mathrm{kerVecOn}(A',S,F)$, read in
    $\mathbb Q$, satisfies the conclusion of the kernel vector lemma: $v\neq0$, $v$ is
    supported on $F$ and $\sum_jA_{ij}v_j=0$ for $i\in S$. -/)]
theorem kernel_vector_of_int [Fintype C] [DecidableEq C] (A : R → C → ℚ)
    (A' : R → C → ℤ) (hA : ∀ i j, A i j = A' i j) (S : Finset R) (F : Finset C)
    (rows : List R) (cols : List C) (hrn : rows.Nodup) (hcn : cols.Nodup)
    (hS : ∀ i, i ∈ rows ↔ i ∈ S) (hF : ∀ j, j ∈ cols ↔ j ∈ F) (h : S.card < F.card) :
    (∃ j, (kerVecOn A' rows cols j : ℚ) ≠ 0) ∧
      (∀ j, j ∉ F → (kerVecOn A' rows cols j : ℚ) = 0) ∧
      ∀ i ∈ S, ∑ j, A i j * (kerVecOn A' rows cols j : ℚ) = 0 := by
  classical
  have hSr : S.card = rows.length := by
    rw [← List.toFinset_card_of_nodup hrn]
    congr 1
    ext i
    simp [hS]
  have hFc : F.card = cols.length := by
    rw [← List.toFinset_card_of_nodup hcn]
    congr 1
    ext j
    simp [hF]
  obtain ⟨⟨j, hj⟩, hoff, hrow, -⟩ := kerVecOn_spec A' rows cols hcn (by omega)
    (B := (rows.map fun i => (cols.map fun j => (A' i j).natAbs).sum).sum) fun i hi j hj => by
      rw [Int.abs_eq_natAbs, Int.ofNat_le]
      exact (List.le_sum_of_mem (List.mem_map_of_mem hj)).trans
        (List.le_sum_of_mem (List.mem_map_of_mem (f := fun i =>
          (cols.map fun j => (A' i j).natAbs).sum) hi))
  refine ⟨⟨j, by exact_mod_cast hj⟩, fun j hjF => ?_, fun i hi => ?_⟩
  · rw [hoff j fun hj => hjF ((hF j).mp hj), Int.cast_zero]
  · have := hrow i ((hS i).mpr hi)
    simp only [hA]
    exact_mod_cast this

end OnLists

@[blueprint "uni:side-exists-kernel-vector-int"
  (statement := /-- For a rational matrix with integer entries, the kernel vector lemma
    (\texttt{exists\_kernel\_vector}) follows from the computed vector. -/)]
theorem exists_kernel_vector_of_int {R C : Type*} [Fintype C] (A : R → C → ℚ) (A' : R → C → ℤ)
    (hA : ∀ i j, A i j = A' i j) (S : Finset R) (F : Finset C) (h : S.card < F.card) :
    ∃ v : C → ℚ, (∃ j, v j ≠ 0) ∧ (∀ j, j ∉ F → v j = 0) ∧ ∀ i ∈ S, ∑ j, A i j * v j = 0 := by
  classical
  exact ⟨_, kernel_vector_of_int A A' hA S F S.toList F.toList S.nodup_toList F.nodup_toList
    (fun _ => Finset.mem_toList) (fun _ => Finset.mem_toList) h⟩

end TC0SubExp.Uniform.Side
