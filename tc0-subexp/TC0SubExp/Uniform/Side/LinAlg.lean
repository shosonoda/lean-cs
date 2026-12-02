import Architect
import TC0SubExp.ToCslib.BareissElim
import Mathlib.Data.FinEnum

/-!
# Determinants, adjugates and basis selection by fraction-free elimination

Computable replacements, built on the Bareiss–Jordan elimination of the port
(`ToCslib/BareissElim.lean`), of the determinant, the adjugate and the existence lemma
`FractionFree.exists_basis` for a finite family of integer vectors.

* `listSign`: the sign of a sequence of natural numbers by counting inversions;
  `listSign_ofFn_perm`: for a permutation `σ` of `Fin n` it is `sign σ`.
* `detZ`, `detZ_eq`: the determinant of an integer matrix. The elimination finds pivot rows
  `S` and pivot columns `C`; if there are `n` of them, `det A = sign S · sign C · pivotDet`,
  otherwise `A` has rank `< n` and `det A = 0`.
* `adjZ`, `adjZ_eq`: the adjugate entry by entry (`Matrix.adjugate_apply`).
* `BasisSel`, `basisSel`: for a family `v : Fin c → ι → ℤ` and a list of all elements of `ι`,
  a subfamily `v ∘ sel` and rows `row` with `det (v (sel h) (row k))_{k,h} ≠ 0` whose
  rational span contains every `v a`: the pivot rows and pivot columns of the elimination of
  the matrix `(v a (rows b))_{a,b}`.
-/

namespace TC0SubExp.Uniform.Side

open Finset Matrix Cslib Cslib.LinearAlgebra

/-! ## Signs of sequences -/

@[blueprint "uni:side-list-sign"
  (statement := /-- The sign of a sequence $a_0,\dots,a_{k-1}$ of natural numbers:
    $\prod_{i<j}\epsilon_{ij}$ with $\epsilon_{ij}=1$ if $a_i<a_j$ and $-1$ otherwise. -/)]
def listSign : List ℕ → ℤ
  | [] => 1
  | a :: l => (l.map fun b => if a < b then (1 : ℤ) else -1).prod * listSign l

@[blueprint "uni:side-list-sign-of-fn"
  (statement := /-- For $f:\{0,\dots,n-1\}\to\mathbb N$ the sign of the sequence
    $f(0),\dots,f(n-1)$ is $\prod_i\prod_{j>i}\epsilon_{ij}$. -/)]
theorem listSign_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ),
    listSign (List.ofFn f) = ∏ i, ∏ j ∈ Finset.Ioi i, (if f i < f j then (1 : ℤ) else -1)
  | 0, f => by simp [listSign]
  | n + 1, f => by
    rw [List.ofFn_succ, listSign, listSign_ofFn, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    congr 1
    · rw [List.map_ofFn, List.prod_ofFn]
      rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_Ioi_succ]

@[blueprint "uni:side-list-sign-perm"
  (statement := /-- For a permutation $\sigma$ of $\{0,\dots,n-1\}$ the sign of the sequence
    $\sigma(0),\dots,\sigma(n-1)$ is $\operatorname{sign}\sigma$. -/)]
theorem listSign_ofFn_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    listSign (List.ofFn fun i => (σ i).val) = (Equiv.Perm.sign σ : ℤ) := by
  rw [listSign_ofFn, Equiv.Perm.sign_eq_prod_prod_Ioi]
  push_cast
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases h : σ i < σ j
  · simp [h, Fin.lt_def.mp h]
  · simp [h, Fin.lt_def.not.mp h]

@[blueprint "uni:side-det-submatrix-inj"
  (statement := /-- For injective $S,C:\{0,\dots,n-1\}\to\{0,\dots,n-1\}$:
    $\det(A_{S(a),C(b)})_{a,b}=\operatorname{sign}(S)\operatorname{sign}(C)\det A$, the signs
    taken of the sequences of values. -/)]
theorem det_submatrix_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (S C : Fin n → Fin n)
    (hS : Function.Injective S) (hC : Function.Injective C) :
    (A.submatrix S C).det
      = listSign (List.ofFn fun a => (S a).val) * listSign (List.ofFn fun a => (C a).val)
        * A.det := by
  set σ := Equiv.ofBijective S (Finite.injective_iff_bijective.mp hS)
  set τ := Equiv.ofBijective C (Finite.injective_iff_bijective.mp hC)
  have h1 : A.submatrix S C = (A.submatrix σ id).submatrix id τ := rfl
  rw [h1, det_permute', det_permute,
    show (fun a => (S a).val) = fun a => (σ a).val from rfl,
    show (fun a => (C a).val) = fun a => (τ a).val from rfl,
    listSign_ofFn_perm, listSign_ofFn_perm]
  simp only [Int.cast_id]
  ring

@[blueprint "uni:side-det-of-full"
  (statement := /-- For injective $S,C:\{0,\dots,k-1\}\to\{0,\dots,n-1\}$ with $k=n$:
    $\operatorname{sign}(S)\operatorname{sign}(C)\det(A_{S(a),C(b)})_{a,b}=\det A$. -/)]
theorem det_of_full {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (S C : Fin k → Fin n)
    (hS : Function.Injective S) (hC : Function.Injective C) (hk : k = n) :
    listSign (List.ofFn fun a => (S a).val) * listSign (List.ofFn fun a => (C a).val)
      * (A.submatrix S C).det = A.det := by
  subst hk
  have hs : ∀ f : Fin k → Fin k, Function.Injective f →
      listSign (List.ofFn fun a => (f a).val) * listSign (List.ofFn fun a => (f a).val) = 1 := by
    intro f hf
    rw [show (fun a => (f a).val)
        = fun a => (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf) a).val from rfl,
      listSign_ofFn_perm, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [det_submatrix_eq A S C hS hC]
  linear_combination (listSign (List.ofFn fun a => (C a).val) ^ 2 * A.det) * hs S hS
    + A.det * hs C hC

/-! ## Determinants and adjugates -/

@[blueprint "uni:side-det-z"
  (statement := /-- \textbf{Determinant by fraction-free elimination.} Run the Bareiss--Jordan
    elimination on $A\in\mathbb Z^{n\times n}$; if it finds $n$ pivots, with pivot rows
    $S$ and pivot columns $C$, return $\operatorname{sign}(S)\operatorname{sign}(C)$ times the
    pivot determinant, otherwise $0$. -/)]
def detZ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  let st := bareissElim (RowTable.ofMatrix A)
  if st.pivotRows.length = n then
    listSign st.pivotRows * listSign st.pivotCols * st.pivotDet
  else 0

@[blueprint "uni:side-of-fn-fin-sel"
  (statement := /-- The sequence of values of the selection given by a list of indices is
    that list. -/)]
theorem ofFn_finSel {m k : ℕ} (l : List ℕ) (hk : k = l.length) (hl : ∀ i ∈ l, i < m) :
    (List.ofFn fun a => (finSel (m := m) l hk hl a).val) = l := by
  subst hk
  exact List.ofFn_getElem

@[blueprint "uni:side-det-z-eq"
  (statement := /-- $\mathrm{detZ}(A)=\det A$ for every integer square matrix $A$. -/)]
theorem detZ_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : detZ n A = A.det := by
  /- Step 1: the terminal state of the elimination and its invariant. -/
  set T : IntTable := RowTable.ofMatrix A with hTdef
  set st := bareissElim T with hst
  have inv : BareissInv T T.numCols st := bareissElim_inv (RowTable.wellFormed_ofMatrix A)
  have hTA : T.toMatrix = A := RowTable.toMatrix_ofMatrix A
  have hΔ := inv.pivotDet_ne_zero
  rw [inv.pivotDet_eq] at hΔ
  have hinj := injective_of_pivotDet_ne_zero hΔ
  have hdet : detZ n A = if st.pivotRows.length = n then
      listSign st.pivotRows * listSign st.pivotCols * st.pivotDet else 0 := rfl
  rw [hdet]
  split_ifs with hlen
  · /- Step 2: `n` pivots: the pivot minor is the whole matrix up to the two permutations. -/
    have := det_of_full A _ _ hinj.1 hinj.2 hlen
    rw [ofFn_finSel, ofFn_finSel] at this
    rw [inv.pivotDet_eq]
    rw [hTA]
    exact this
  · /- Step 3: fewer than `n` pivots: over `ℚ` the rank is the number of pivots, so `A` is
    singular. -/
    let f : ℤ →+* ℚ := Int.castRingHom ℚ
    have hΔq : pivotDet (A.map f) (finSel st.pivotRows rfl inv.row_lt)
        (finSel st.pivotCols inv.len_eq inv.col_dim) ≠ 0 := by
      rw [← map_pivotDet, ← hTA]
      exact Int.cast_ne_zero.mpr hΔ
    have hterm : ∀ i : Fin n, (∀ a, finSel st.pivotRows rfl inv.row_lt a ≠ i) →
        ∀ j : Fin n, bareissMatrix (A.map f) (finSel st.pivotRows rfl inv.row_lt)
          (finSel st.pivotCols inv.len_eq inv.col_dim) i j = 0 := by
      intro i hi j
      rw [← map_bareissMatrix]
      have := inv.term_cols i hi j j.isLt
      rw [hTA] at this
      exact (congrArg f this).trans (map_zero f)
    have hrank := rank_eq_of_bareiss_terminal hΔq hterm
    by_contra hne
    have hu : IsUnit (A.map f).det := by
      have hd : (A.map f).det = f A.det := by rw [RingHom.map_det]; rfl
      rw [hd]
      exact isUnit_iff_ne_zero.mpr (by simpa [f] using Ne.symm hne)
    have := Matrix.rank_of_isUnit (A.map f) ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
    rw [hrank, Fintype.card_fin] at this
    exact hlen this

@[blueprint "uni:side-adj-z"
  (statement := /-- The adjugate entry by entry:
    $\mathrm{adjZ}(A)_{ij}:=\mathrm{detZ}(A\text{ with row }j\text{ replaced by }e_i)$. -/)]
def adjZ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℤ :=
  detZ n (A.updateRow j (Pi.single i 1))

@[blueprint "uni:side-adj-z-eq"
  (statement := /-- $\mathrm{adjZ}(A)_{ij}=\operatorname{adj}(A)_{ij}$. -/)]
theorem adjZ_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    adjZ n A i j = A.adjugate i j := by
  rw [adjZ, detZ_eq, Matrix.adjugate_apply]

/-! ## Basis selection -/

section BasisSel

variable {ι : Type*} {c : ℕ}

@[blueprint "uni:side-basis-sel-struct"
  (statement := /-- A \emph{basis selection} for a finite family $v_0,\dots,v_{c-1}\in\mathbb
    Z^I$: indices $a_0,\dots,a_{r-1}$ and rows $i_0,\dots,i_{r-1}$ with
    $\det(v_{a_h}(i_k))_{k,h}\ne0$ such that every $v_a$ lies in the $\mathbb Q$-span of the
    $v_{a_h}$ (the conclusion of \texttt{FractionFree.exists\_basis} for the range of the
    family). -/)]
structure BasisSel (v : Fin c → ι → ℤ) where
  /-- The number of selected vectors. -/
  rank : ℕ
  /-- The selected vectors. -/
  sel : Fin rank → Fin c
  /-- The selected rows. -/
  row : Fin rank → ι
  /-- The selected square matrix is nonsingular. -/
  det_ne_zero : (Matrix.of fun k h : Fin rank => v (sel h) (row k)).det ≠ 0
  /-- Every vector of the family is a rational combination of the selected ones. -/
  mem_span : ∀ a, (fun i => (v a i : ℚ)) ∈
    Submodule.span ℚ (Set.range fun (h : Fin rank) (i : ι) => (v (sel h) i : ℚ))

@[blueprint "uni:side-sel-matrix"
  (statement := /-- For a list $i_0,\dots,i_{m-1}$ of elements of $I$ and a family
    $v_0,\dots,v_{c-1}\in\mathbb Z^I$: the matrix $(v_a(i_b))_{a<c,\,b<m}$. -/)]
def selMatrix (rows : List ι) (v : Fin c → ι → ℤ) : Matrix (Fin c) (Fin rows.length) ℤ :=
  Matrix.of fun a b => v a rows[b]

@[blueprint "uni:side-sel-state"
  (statement := /-- The terminal state of the Bareiss--Jordan elimination of the matrix
    $(v_a(i_b))_{a,b}$. -/)]
def selState (rows : List ι) (v : Fin c → ι → ℤ) : BareissState :=
  bareissElim (RowTable.ofMatrix (selMatrix rows v))

@[blueprint "uni:side-sel-state-inv"
  (statement := /-- The invariant of the elimination holds in the terminal state. -/)]
theorem selState_inv (rows : List ι) (v : Fin c → ι → ℤ) :
    BareissInv (RowTable.ofMatrix (selMatrix rows v)) rows.length (selState rows v) :=
  bareissElim_inv (RowTable.wellFormed_ofMatrix _)

@[blueprint "uni:side-sel-det-ne-zero"
  (statement := /-- The pivot rows $a_h$ and the pivot columns $b_k$ of the elimination give
    $\det(v_{a_h}(i_{b_k}))_{k,h}\ne0$. -/)]
theorem selState_det_ne_zero (rows : List ι) (v : Fin c → ι → ℤ) :
    (Matrix.of fun k h : Fin (selState rows v).pivotRows.length =>
      v (finSel (selState rows v).pivotRows rfl (selState_inv rows v).row_lt h)
        rows[finSel (m := rows.length) (selState rows v).pivotCols (selState_inv rows v).len_eq
          (selState_inv rows v).col_dim k]).det ≠ 0 := by
  have h := (selState_inv rows v).pivotDet_ne_zero
  rw [(selState_inv rows v).pivotDet_eq, RowTable.toMatrix_ofMatrix] at h
  rw [← Matrix.det_transpose]
  exact h

@[blueprint "uni:side-sel-mem-span"
  (statement := /-- If every element of $I$ occurs in the list $i_0,\dots,i_{m-1}$, every
    $v_a$ lies in the $\mathbb Q$-span of the vectors $v_{a_h}$ of the pivot rows. -/)]
theorem selState_mem_span (rows : List ι) (hrows : ∀ i, i ∈ rows) (v : Fin c → ι → ℤ)
    (a : Fin c) : (fun i => (v a i : ℚ)) ∈ Submodule.span ℚ (Set.range
      fun (h : Fin (selState rows v).pivotRows.length) (i : ι) =>
        (v (finSel (selState rows v).pivotRows rfl (selState_inv rows v).row_lt h) i : ℚ)) := by
  /- Step 1: over `ℚ` the pivot rows span the row space (terminal state). -/
  set A := selMatrix rows v with hA
  set st := selState rows v
  have inv := selState_inv rows v
  set S := finSel (m := c) st.pivotRows rfl inv.row_lt
  set C := finSel (m := rows.length) st.pivotCols inv.len_eq inv.col_dim
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hTA : (RowTable.ofMatrix A).toMatrix = A := RowTable.toMatrix_ofMatrix A
  have hΔq : pivotDet (A.map f) S C ≠ 0 := by
    have h := inv.pivotDet_ne_zero
    rw [inv.pivotDet_eq, hTA] at h
    rw [← map_pivotDet]
    exact Int.cast_ne_zero.mpr h
  have hterm : ∀ i : Fin c, (∀ a, S a ≠ i) → ∀ j : Fin rows.length,
      bareissMatrix (A.map f) S C i j = 0 := by
    intro i hi j
    rw [← map_bareissMatrix]
    have := inv.term_cols i hi j j.isLt
    rw [hTA] at this
    exact (congrArg f this).trans (map_zero f)
  have hspan := span_rowBasis_eq_of_bareiss_terminal hΔq hterm
  have hmem : (A.map f) a ∈ Submodule.span ℚ (Set.range fun h => (A.map f) (S h)) := by
    rw [hspan]
    exact Submodule.subset_span ⟨a, rfl⟩
  /- Step 2: the same coefficients work for the full vectors, since every element of `I`
  is in the list. -/
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨g, ?_⟩
  funext i
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp (hrows i)
  have := congrFun hg ⟨b, hb⟩
  simpa [hA, selMatrix, f, Finset.sum_apply] using this

@[blueprint "uni:side-basis-sel"
  (statement := /-- \textbf{Basis selection by elimination.} For a family
    $v_0,\dots,v_{c-1}\in\mathbb Z^I$ and a list $i_0,\dots,i_{m-1}$ containing every element
    of $I$: the selected vectors are the pivot rows and the selected rows are the entries
    $i_{b}$ at the pivot columns $b$ of the Bareiss--Jordan elimination of
    $(v_a(i_b))_{a,b}$. -/)]
def basisSel (rows : List ι) (hrows : ∀ i, i ∈ rows) (v : Fin c → ι → ℤ) : BasisSel v where
  rank := (selState rows v).pivotRows.length
  sel := finSel (selState rows v).pivotRows rfl (selState_inv rows v).row_lt
  row := fun k => rows[finSel (m := rows.length) (selState rows v).pivotCols
    (selState_inv rows v).len_eq (selState_inv rows v).col_dim k]
  det_ne_zero := selState_det_ne_zero rows v
  mem_span := selState_mem_span rows hrows v

@[blueprint "uni:side-basis-sel-enum"
  (statement := /-- The basis selection for a finite type $I$ with an enumeration, using the
    list of all its elements that the enumeration gives. -/)]
def basisSelEnum [FinEnum ι] (v : Fin c → ι → ℤ) : BasisSel v :=
  basisSel (FinEnum.toList ι) FinEnum.mem_toList v

end BasisSel

end TC0SubExp.Uniform.Side
