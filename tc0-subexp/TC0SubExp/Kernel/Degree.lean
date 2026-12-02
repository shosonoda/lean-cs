import TC0SubExp.Kernel.Swap
import TC0SubExp.ToMathlib.DetDegree

/-!
# Kernel K3: the degree bound of the masked layer pencil

The central lemma of Theorem `thm:integerinput` (claim SC3 of the digest). For row labels
`x` and column labels `y` on the positions of one orbit with `D` active directions, the masked
layer pencil is `pencil D x y`, with entries `[x_p = y_{p'}] ∑_{j ≤ D} t^j (L_j)_{p,p'}` in
`ℤ[t]`.

* `det_pencil_eval_one` (a): at `t = 1` the determinant is the signed wire-equality indicator,
  `sign(antipode) * ∏_p [x_p = y_{antipode p}]`.
* `natDegree_det_pencil_le` (b): `deg_t det ≤ degBudget D`, for all labels (arbitrary masks),
  where `degBudget D = ∑_{j=1}^{D} min {2^D, 2 #{c : |c| ∉ I_{j-1}}}`.
* `degBudget_le_sum_choose`, `degBudget_le_sqrt`, `natDegree_det_pencil_le_ceil` (c):
  `degBudget D ≤ 2 ∑_k binom(D, k) leastWindow(k) ≤ 2 · 2^D · √D`, hence the paper's bound
  `⌈2 q (√d' + 1)⌉`.

Proof of (b). The layers `L_ℓ`, `ℓ ≥ j ≥ 1`, kill the characters of weight in `I_{j-1}`
(`layer_mulVec_chi_eq_zero`), so by Fourier inversion their rows lie in the span `envelope D j`
of the other characters (`row_layer_mem_envelope`), of dimension at most
`#{c : |c| ∉ I_{j-1}}`. Row `p` of a masked matrix is the row `p` of the matrix multiplied
coordinatewise by the indicator of `{p' : y_{p'} = x_p}`, so the masked rows lie in
`maskedEnvelope D j y`, the sum of the two coordinate projections of the envelope, of at most
twice the dimension. The general lemma `ToMathlib.natDegree_det_sum_X_pow_smul_le_int`
(row-multilinear expansion of the determinant) concludes.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp.Kernel

open Finset Matrix Polynomial

/-! ## Sanity checks of the conventions -/

-- The sharp budget for `D = 0, …, 5`; for `D = 1, …, 5` these are the maximal degrees found
-- numerically.
example : degBudget 0 = 0 := by decide
example : degBudget 1 = 2 := by decide
example : degBudget 2 = 6 := by decide
example : degBudget 3 = 14 := by decide
example : degBudget 4 = 34 := by decide
example : degBudget 5 = 76 := by decide
example : (List.range 6).map (fun D => 2 * ∑ k ∈ Finset.range (D + 1), D.choose k * leastWindow D k)
    = [0, 2, 6, 16, 38, 88] := by decide
example : antipode ({0, 2} : Pos 3) = {1} := by decide
example : maskMat (fun _ : Pos 1 => true) (fun p => decide (p = ∅)) (tau Finset.univ)
    = Matrix.of fun p p' => if p = Finset.univ ∧ p' = ∅ then 1 else 0 := by decide

/-! ## Unfolding lemmas -/

@[blueprint "aux:mask-apply"
  (statement := /-- The entries of a masked matrix:
    $(B^{x,y})_{p,p'}=B_{p,p'}$ if $x_p=y_{p'}$, and $0$ otherwise. -/)]
lemma maskMat_apply {D : ℕ} {R : Type*} [Zero R] (x y : Pos D → Bool)
    (B : Matrix (Pos D) (Pos D) R) (p p' : Pos D) :
    maskMat x y B p p' = if x p = y p' then B p p' else 0 := rfl

@[blueprint "aux:pencil-apply"
  (statement := /-- The entries of the masked layer pencil:
    $\tilde M(t)_{p,p'}=\sum_{j=0}^{D}(L_j)_{p,p'}t^j$ if $x_p=y_{p'}$, and $0$
    otherwise. -/)]
lemma pencil_apply (D : ℕ) (x y : Pos D → Bool) (p p' : Pos D) :
    pencil D x y p p'
      = if x p = y p' then ∑ j ∈ Finset.range (D + 1), C (layer D j p p') * X ^ j else 0 := rfl

@[blueprint "aux:antipode-swap"
  (statement := /-- The swap permutation of the full set $[D]$ is the antipodal map
    $p\mapsto\bar p$. -/)]
lemma swapPerm_univ_apply {D : ℕ} (p : Pos D) : swapPerm Finset.univ p = antipode p := rfl

@[blueprint "aux:card-pos"
  (statement := /-- There are $q=2^D$ positions. -/)]
lemma card_pos (D : ℕ) : Fintype.card (Pos D) = 2 ^ D := by
  rw [Fintype.card_finset, Fintype.card_fin]

/-! ## (a) The value at `t = 1` -/

-- HINT: `rw [← sum_layer_top, Matrix.sum_apply, Polynomial.eval_finsetSum]`, then
-- `Finset.sum_congr rfl fun j _ => by simp` (`Polynomial.eval_mul`, `eval_C`, `eval_pow`,
-- `eval_X`, `one_pow`, `mul_one`).
@[blueprint "aux:pencil-entry-eval-one"
  (statement := /-- $\sum_{j=0}^{D}(L_j)_{p,p'}t^j$ takes the value
    $(\tau_{[D]})_{p,p'}$ at $t=1$, because $\sum_{j\le D}L_j=\tau_{[D]}$. -/)]
lemma eval_one_sum_layer (D : ℕ) (p p' : Pos D) :
    (∑ j ∈ Finset.range (D + 1), C (layer D j p p') * X ^ j : ℤ[X]).eval 1
      = tau (Finset.univ : Pos D) p p' := by
  rw [← sum_layer_top, Matrix.sum_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

@[blueprint "lem:pencil-eval-one"
  (statement := /-- At $t=1$ the masked layer pencil is the masked antipodal swap:
    $\tilde M(1)=(\tau_{[D]})^{x,y}$. -/)]
theorem pencil_map_eval_one (D : ℕ) (x y : Pos D → Bool) :
    (pencil D x y).map (Polynomial.eval 1) = maskMat x y (tau (Finset.univ : Pos D)) := by
  /-- Entrywise, by telescoping of the layers. -/
  ext p p'
  rw [Matrix.map_apply, pencil_apply, maskMat_apply]
  split_ifs
  · exact eval_one_sum_layer D p p'
  · exact Polynomial.eval_zero

-- HINT: `ext p p'`, `rw [Matrix.diagonal_mul, maskMat_apply, tau_apply]`, then
-- `rcases eq_or_ne (symmDiff p S) p' with rfl | h` and `simp` in the first case, `simp [h]` in
-- the second (both sides are `[x p = y p']` if `p' = symmDiff p S`, and `0` otherwise).
@[blueprint "aux:mask-swap"
  (statement := /-- A masked swap is a diagonal matrix times the swap:
    $(\tau_S)^{x,y}=\mathrm{diag}\bigl([x_p=y_{p\oplus\mathbf 1_S}]\bigr)_p\,\tau_S$. -/)]
lemma maskMat_tau {D : ℕ} (x y : Pos D → Bool) (S : Pos D) :
    maskMat x y (tau S)
      = Matrix.diagonal (fun p => if x p = y (symmDiff p S) then (1 : ℤ) else 0) * tau S := by
  ext p p'
  rw [Matrix.diagonal_mul, maskMat_apply, tau_apply]
  rcases eq_or_ne (symmDiff p S) p' with h | h
  · subst h
    simp
  · simp [h]

@[blueprint "aux:det-swap"
  (statement := /-- $\det\tau_S$ is the sign of the permutation
    $p\mapsto p\oplus\mathbf 1_S$. -/)]
lemma det_tau {D : ℕ} (S : Pos D) :
    (tau S).det = ((Equiv.Perm.sign (swapPerm S) : ℤˣ) : ℤ) :=
  Matrix.det_permutation (swapPerm S)

@[blueprint "thm:integerinput-value"
  (statement := /-- At $t=1$ the determinant of the masked layer pencil is the signed
    wire-equality indicator of the orbit:
    $$\det\tilde M(1)=\operatorname{sgn}(p\mapsto\bar p)\prod_{p}[x_p=y_{\bar p}],$$
    where $\bar p=p\oplus\mathbf 1_{[D]}$ is the antipodal position. -/)]
theorem det_pencil_eval_one (D : ℕ) (x y : Pos D → Bool) :
    (pencil D x y).det.eval 1
      = ((Equiv.Perm.sign (swapPerm (Finset.univ : Pos D)) : ℤˣ) : ℤ)
        * ∏ p : Pos D, (if x p = y (antipode p) then 1 else 0) := by
  /-- Evaluation commutes with the determinant, and $\tilde M(1)$ is the masked antipodal
  swap, i.e. a diagonal $0/1$ matrix times the permutation matrix $\tau_{[D]}$. -/
  rw [ToMathlib.eval_det_eq_det_map_eval, pencil_map_eval_one, maskMat_tau, Matrix.det_mul,
    Matrix.det_diagonal, det_tau, mul_comm]
  rfl

@[blueprint "thm:integerinput-value-ite"
  (statement := /-- The same value as an indicator: $\det\tilde M(1)$ is
    $\operatorname{sgn}(p\mapsto\bar p)$ if $x_p=y_{\bar p}$ for every position $p$ (all wires
    of the orbit are consistent), and $0$ otherwise. -/)]
theorem det_pencil_eval_one_eq_ite (D : ℕ) (x y : Pos D → Bool) :
    (pencil D x y).det.eval 1
      = if ∀ p : Pos D, x p = y (antipode p) then
          ((Equiv.Perm.sign (swapPerm (Finset.univ : Pos D)) : ℤˣ) : ℤ)
        else 0 := by
  rw [det_pencil_eval_one, Finset.prod_ite_zero]
  simp

/-! ## (b) The common row-space envelope of the high layers -/

@[blueprint "def:kernel-char-rat"
  (statement := /-- The character $\chi_c$ as a rational vector. -/)]
def chiQ {D : ℕ} (c : Pos D) : Pos D → ℚ := fun p => (chi c p : ℚ)

@[blueprint "def:kernel-envelope"
  (statement := /-- The row-space envelope of the layers $L_\ell$, $\ell\ge j$: the
    $\mathbb Q$-span $V_j$ of the characters $\chi_c$ with $|c|\notin I_{j-1}$. -/)]
def envelope (D j : ℕ) : Submodule ℚ (Pos D → ℚ) :=
  Submodule.span ℚ (Set.range fun c : {c : Pos D // c.card ∉ window D (j - 1)} => chiQ c.1)

-- HINT: `ext p'`; `have h := congrArg (Int.cast : ℤ → ℚ) (two_pow_mul_apply M p p')`,
-- `push_cast at h`; `simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, chiQ]`,
-- `rw [h]`, and `Finset.sum_congr rfl fun c _ => mul_comm _ _`.
@[blueprint "aux:row-fourier"
  (statement := /-- Fourier inversion for the rows of an integer matrix $M$ indexed by
    positions: over $\mathbb Q$,
    $2^D M_{p,\cdot}=\sum_{c\subseteq[D]}(M\chi_c)(p)\,\chi_c$. -/)]
lemma two_pow_smul_row_eq_sum {D : ℕ} (M : Matrix (Pos D) (Pos D) ℤ) (p : Pos D) :
    (2 : ℚ) ^ D • (fun p' => (M p p' : ℚ))
      = ∑ c : Pos D, (((M *ᵥ chi c) p : ℤ) : ℚ) • chiQ c := by
  ext p'
  have h := congrArg (Int.cast : ℤ → ℚ) (two_pow_mul_apply M p p')
  push_cast at h
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, chiQ] at h ⊢
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

@[blueprint "lem:row-envelope"
  (statement := /-- If an integer matrix $M$ indexed by positions kills the characters of
    weight in $I_{j-1}$ ($M\chi_c=0$ whenever $|c|\in I_{j-1}$), then every row of $M$ lies in
    the envelope $V_j$. -/)]
theorem row_mem_envelope_of_mulVec_chi_eq_zero {D j : ℕ} {M : Matrix (Pos D) (Pos D) ℤ}
    (hM : ∀ c : Pos D, c.card ∈ window D (j - 1) → M *ᵥ chi c = 0) (p : Pos D) :
    (fun p' => (M p p' : ℚ)) ∈ envelope D j := by
  /-- By Fourier inversion $2^D M_{p,\cdot}=\sum_c(M\chi_c)(p)\chi_c$, and only the
  characters with $|c|\notin I_{j-1}$ contribute. -/
  rw [← Submodule.smul_mem_iff (envelope D j) (pow_ne_zero D (two_ne_zero : (2 : ℚ) ≠ 0)),
    two_pow_smul_row_eq_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases hc : c.card ∈ window D (j - 1)
  · rw [hM c hc]
    simp
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)

@[blueprint "lem:layer-envelope"
  (statement := /-- For $\ell\ge j\ge1$ every row of the layer $L_\ell$ lies in the envelope
    $V_j$ (the layers with index at least $j$ have a common row-space envelope). -/)]
theorem row_layer_mem_envelope {D j ℓ : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ) (p : Pos D) :
    (fun p' => (layer D ℓ p p' : ℚ)) ∈ envelope D j :=
  row_mem_envelope_of_mulVec_chi_eq_zero
    (fun c hc => layer_mulVec_chi_eq_zero hj hjℓ c hc) p

-- HINT: `rw [← Fintype.card_subtype]` turns the right-hand side into the cardinality of the
-- subtype `{c // c.card ∉ window D (j - 1)}`; then `exact finrank_range_le_card _`
-- (`Set.finrank ℚ s` is by definition `Module.finrank ℚ (Submodule.span ℚ s)`, and `envelope`
-- is the span of a range indexed by that subtype).
@[blueprint "lem:envelope-dim"
  (statement := /-- $\dim_{\mathbb Q}V_j\le\#\{c\subseteq[D] : |c|\notin I_{j-1}\}
    =q\Pr[K_0\notin I_{j-1}]$. -/)]
lemma finrank_envelope_le (D j : ℕ) :
    Module.finrank ℚ (envelope D j)
      ≤ ((Finset.univ : Finset (Pos D)).filter fun c => c.card ∉ window D (j - 1)).card := by
  rw [← Fintype.card_subtype]
  exact finrank_range_le_card _

/-! ## (b) Masking at most doubles the envelope -/

@[blueprint "def:kernel-mask-proj"
  (statement := /-- For column labels $y$ and a bit $b$, the coordinate projection $Q_b$ of
    $\mathbb Q^{\{0,1\}^D}$ onto the coordinates $p'$ with $y_{p'}=b$:
    $(Q_bv)(p') := [y_{p'}=b]\,v(p')$. -/)]
def maskProj {D : ℕ} (y : Pos D → Bool) (b : Bool) : (Pos D → ℚ) →ₗ[ℚ] (Pos D → ℚ) where
  toFun v := fun p' => if b = y p' then v p' else 0
  map_add' v w := by
    ext p'
    by_cases h : b = y p' <;> simp [h]
  map_smul' a v := by
    ext p'
    by_cases h : b = y p' <;> simp [h]

@[blueprint "aux:mask-proj-apply"
  (statement := /-- $(Q_bv)(p')=v(p')$ if $y_{p'}=b$, and $0$ otherwise. -/)]
lemma maskProj_apply {D : ℕ} (y : Pos D → Bool) (b : Bool) (v : Pos D → ℚ) (p' : Pos D) :
    maskProj y b v p' = if b = y p' then v p' else 0 := rfl

@[blueprint "def:kernel-masked-envelope"
  (statement := /-- The masked envelope $W_j := Q_0V_j+Q_1V_j$, for column labels $y$. -/)]
def maskedEnvelope (D j : ℕ) (y : Pos D → Bool) : Submodule ℚ (Pos D → ℚ) :=
  (envelope D j).map (maskProj y false) ⊔ (envelope D j).map (maskProj y true)

-- HINT: `ext p'`, `simp only [maskMat_apply, maskProj_apply]`, then `split_ifs <;> simp`
-- (both sides are `(B p p' : ℚ)` if `x p = y p'`, and `0` otherwise).
@[blueprint "aux:mask-row"
  (statement := /-- Row $p$ of the masked matrix $B^{x,y}$ is the projection $Q_{x_p}$ of
    the row $p$ of $B$. -/)]
lemma cast_maskMat_row {D : ℕ} (x y : Pos D → Bool) (B : Matrix (Pos D) (Pos D) ℤ)
    (p : Pos D) :
    (fun p' => ((maskMat x y B p p' : ℤ) : ℚ)) = maskProj y (x p) (fun p' => (B p p' : ℚ)) := by
  ext p'
  simp only [maskMat_apply, maskProj_apply]
  split_ifs <;> simp

-- HINT: `unfold maskedEnvelope`; combine
-- `Submodule.finrank_add_le_finrank_add_finrank (s t) : finrank (s ⊔ t) ≤ finrank s + finrank t`
-- with `Submodule.finrank_map_le (f) (p) : finrank (p.map f) ≤ finrank p` for
-- `f = maskProj y false` and `f = maskProj y true` (three `have`s), and conclude by `omega`.
@[blueprint "lem:masked-envelope-dim"
  (statement := /-- Masking at most doubles the dimension of the envelope:
    $\dim W_j\le2\dim V_j$. -/)]
lemma finrank_maskedEnvelope_le (D j : ℕ) (y : Pos D → Bool) :
    Module.finrank ℚ (maskedEnvelope D j y) ≤ 2 * Module.finrank ℚ (envelope D j) := by
  unfold maskedEnvelope
  have h1 : Module.finrank ℚ ((envelope D j).map (maskProj y false))
      ≤ Module.finrank ℚ (envelope D j) := Submodule.finrank_map_le _ _
  have h2 : Module.finrank ℚ ((envelope D j).map (maskProj y true))
      ≤ Module.finrank ℚ (envelope D j) := Submodule.finrank_map_le _ _
  have h3 := Submodule.finrank_add_le_finrank_add_finrank
    ((envelope D j).map (maskProj y false)) ((envelope D j).map (maskProj y true))
  omega

@[blueprint "lem:masked-layer-envelope"
  (statement := /-- For $\ell\ge j\ge1$ and all labels $x,y$, every row of the masked layer
    $L_\ell^{x,y}$ lies in the masked envelope $W_j$. -/)]
theorem row_maskMat_layer_mem_maskedEnvelope {D j ℓ : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (x y : Pos D → Bool) (p : Pos D) :
    (fun p' => ((maskMat x y (layer D ℓ) p p' : ℤ) : ℚ)) ∈ maskedEnvelope D j y := by
  /-- The masked row is $Q_{x_p}$ applied to a row of $L_\ell$, which lies in $V_j$. -/
  rw [cast_maskMat_row]
  have h := row_layer_mem_envelope hj hjℓ p
  cases x p with
  | false => exact Submodule.mem_sup_left (Submodule.mem_map_of_mem h)
  | true => exact Submodule.mem_sup_right (Submodule.mem_map_of_mem h)

/-! ## (b) The degree bound -/

-- HINT: `refine Matrix.ext fun p p' => ?_` (a plain `ext p p'` also introduces a polynomial
-- coefficient), `simp only [pencil_apply, Matrix.sum_apply, Matrix.smul_apply,
-- Matrix.map_apply, maskMat_apply, smul_eq_mul]`, then `split_ifs <;> simp [mul_comm]` (first
-- case alternatively `exact Finset.sum_congr rfl fun j _ => mul_comm _ _`).
@[blueprint "aux:pencil-eq-sum"
  (statement := /-- The masked layer pencil is the pencil of the masked layers:
    $\tilde M(t)=\sum_{j=0}^{D}t^j\,L_j^{x,y}$. -/)]
lemma pencil_eq_sum (D : ℕ) (x y : Pos D → Bool) :
    pencil D x y
      = ∑ j ∈ Finset.range (D + 1), (X : ℤ[X]) ^ j • (maskMat x y (layer D j)).map C := by
  refine Matrix.ext fun p p' => ?_
  simp only [pencil_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    maskMat_apply, smul_eq_mul]
  split_ifs with h
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · simp

@[blueprint "thm:integerinput-degree"
  (statement := /-- Degree bound (sharp form). For all row labels $x$ and column labels $y$
    (arbitrary masks), the determinant of the masked layer pencil satisfies
    $$\deg_t\det\tilde M(t)\le\sum_{j=1}^{D}\min\bigl\{2^D,\ 2\,\#\{c\subseteq[D] :
    |c|\notin I_{j-1}\}\bigr\}.$$ -/)]
theorem natDegree_det_pencil_le (D : ℕ) (x y : Pos D → Bool) :
    (pencil D x y).det.natDegree ≤ degBudget D := by
  /-- Step 1. The pencil is $\sum_jt^jL_j^{x,y}$, and for $1\le j\le\ell\le D$ the rows of
  $L_\ell^{x,y}$ lie in the masked envelope $W_j$. By the general degree bound for pencils
  with nested row spaces (row-multilinear expansion of the determinant),
  $\deg_t\det\tilde M(t)\le\sum_{j=1}^{D}\min\{2^D,\dim W_j\}$. -/
  rw [pencil_eq_sum]
  refine (ToMathlib.natDegree_det_sum_X_pow_smul_le_int D (fun j => maskMat x y (layer D j))
    (fun j => maskedEnvelope D j y)
    (fun j ℓ hj hjℓ _ p => row_maskMat_layer_mem_maskedEnvelope hj hjℓ x y p)).trans ?_
  /-- Step 2. $\dim W_j\le2\dim V_j\le2\,\#\{c : |c|\notin I_{j-1}\}$. -/
  unfold degBudget
  refine Finset.sum_le_sum fun j _ => ?_
  rw [card_pos]
  exact min_le_min le_rfl ((finrank_maskedEnvelope_le D j y).trans
    (Nat.mul_le_mul_left 2 (finrank_envelope_le D j)))

/-! ## (c) Closed forms of the budget: counting the least window -/

-- HINT: `ext j`, `simp only [Finset.mem_filter, Finset.mem_Icc]`; `have hL := leastWindow_le hk`.
-- For `1 ≤ j ≤ D`, `mem_window_iff_leastWindow_le (j := j - 1) (by omega)` says
-- `k ∈ window D (j - 1) ↔ leastWindow D k ≤ j - 1`. `constructor`, `rintro` the hypotheses,
-- rewrite the window condition with that lemma (`rw … at`, resp. `rw` in the goal), `omega`.
@[blueprint "aux:filter-window"
  (statement := /-- For a weight $k\le D$, the indices $j\in\{1,\dots,D\}$ with
    $k\notin I_{j-1}$ are exactly $1,\dots,T(k)$, where $T(k)$ is the least window index of
    $k$ (by nestedness of the windows). -/)]
lemma filter_notMem_window_eq {D k : ℕ} (hk : k ≤ D) :
    (Finset.Icc 1 D).filter (fun j => k ∉ window D (j - 1)) = Finset.Icc 1 (leastWindow D k) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hL := leastWindow_le hk
  constructor
  · rintro ⟨⟨hj1, hjD⟩, hnot⟩
    refine ⟨hj1, ?_⟩
    by_contra hcon
    push Not at hcon
    have hmem : k ∈ window D (j - 1) := by
      rw [mem_window_iff_leastWindow_le (j := j - 1) (by omega)]
      omega
    exact hnot hmem
  · rintro ⟨hj1, hjT⟩
    refine ⟨⟨hj1, by omega⟩, ?_⟩
    intro hmem
    rw [mem_window_iff_leastWindow_le (j := j - 1) (by omega)] at hmem
    omega

@[blueprint "lem:count-least-window"
  (statement := /-- For a weight $k\le D$,
    $\#\{j\in\{1,\dots,D\} : k\notin I_{j-1}\}=T(k)$, the least window index of $k$. -/)]
theorem card_filter_notMem_window {D k : ℕ} (hk : k ≤ D) :
    ((Finset.Icc 1 D).filter fun j => k ∉ window D (j - 1)).card = leastWindow D k := by
  rw [filter_notMem_window_eq hk, Nat.card_Icc, Nat.add_sub_cancel]

-- HINT: `simp only [Finset.card_filter]` turns both cardinalities into sums of
-- `if … then 1 else 0`; then `exact Finset.sum_comm`.
@[blueprint "aux:window-double-count"
  (statement := /-- Double counting of the pairs $(j,c)$ with $1\le j\le D$ and
    $|c|\notin I_{j-1}$:
    $\sum_{j=1}^{D}\#\{c : |c|\notin I_{j-1}\}=\sum_{c}\#\{j : |c|\notin I_{j-1}\}$. -/)]
lemma sum_card_filter_window_comm (D : ℕ) :
    ∑ j ∈ Finset.Icc 1 D,
        ((Finset.univ : Finset (Pos D)).filter fun c => c.card ∉ window D (j - 1)).card
      = ∑ c : Pos D, ((Finset.Icc 1 D).filter fun j => c.card ∉ window D (j - 1)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

-- HINT: `have h := Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin D)))`
-- reads `∑ m ∈ univ.powerset, f m.card = ∑ m ∈ range (univ.card + 1), univ.card.choose m • f m`;
-- `rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h` and
-- `simpa [smul_eq_mul] using h`.
@[blueprint "aux:sum-by-weight"
  (statement := /-- Grouping the subsets of $[D]$ by their cardinality:
    $\sum_{c\subseteq[D]}f(|c|)=\sum_{k=0}^{D}\binom Dkf(k)$. -/)]
lemma sum_univ_apply_card (D : ℕ) (f : ℕ → ℕ) :
    ∑ c : Pos D, f c.card = ∑ k ∈ Finset.range (D + 1), D.choose k * f k := by
  have h := Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Fin D)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  simpa [smul_eq_mul] using h

@[blueprint "thm:integerinput-closed-binomial"
  (statement := /-- The budget is at most twice the expected least window index, times $q$:
    $$\sum_{j=1}^{D}\min\bigl\{2^D,2\,\#\{c : |c|\notin I_{j-1}\}\bigr\}
      \le2\sum_{k=0}^{D}\binom DkT(k),$$
    where $T(k)$ is the least window index of the weight $k$ ($2k-D$ if $2k\ge D$, and
    $D-2k-1$ otherwise). -/)]
theorem degBudget_le_sum_choose (D : ℕ) :
    degBudget D ≤ 2 * ∑ k ∈ Finset.range (D + 1), D.choose k * leastWindow D k := by
  /-- Drop the minimum, exchange the sums over $j$ and $c$, count for each character the
  windows that do not contain its weight, and group the characters by weight. -/
  calc degBudget D
      ≤ ∑ j ∈ Finset.Icc 1 D,
          2 * ((Finset.univ : Finset (Pos D)).filter fun c => c.card ∉ window D (j - 1)).card :=
        Finset.sum_le_sum fun j _ => min_le_right _ _
    _ = 2 * ∑ c : Pos D, ((Finset.Icc 1 D).filter fun j => c.card ∉ window D (j - 1)).card := by
        rw [← Finset.mul_sum, sum_card_filter_window_comm]
    _ = 2 * ∑ c : Pos D, leastWindow D c.card := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => card_filter_notMem_window ?_
        simpa using Finset.card_le_univ c
    _ = 2 * ∑ k ∈ Finset.range (D + 1), D.choose k * leastWindow D k := by
        rw [sum_univ_apply_card]

/-! ## (c) Closed forms of the budget: the binomial variance -/

-- HINT: `rw [le_abs]`, `unfold leastWindow`, `split_ifs <;> omega` (in the case `D ≤ 2 * k` the
-- left disjunct holds, otherwise the right one; if `omega` does not pick the disjunct, use
-- `left`/`right` first).
@[blueprint "aux:least-window-abs"
  (statement := /-- The least window index of the weight $k$ is at most $|2k-D|$. -/)]
lemma leastWindow_le_abs (D k : ℕ) : (leastWindow D k : ℤ) ≤ |2 * (k : ℤ) - (D : ℤ)| := by
  rw [le_abs]
  unfold leastWindow
  split_ifs with h
  · left
    omega
  · right
    omega

@[blueprint "aux:least-window-sq"
  (statement := /-- $T(k)^2\le(2k-D)^2$. -/)]
lemma leastWindow_sq_le (D k : ℕ) :
    (leastWindow D k : ℤ) ^ 2 ≤ (2 * (k : ℤ) - (D : ℤ)) ^ 2 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (leastWindow D k)) (leastWindow_le_abs D k) 2
  rwa [sq_abs] at h

-- HINT: `rw [Finset.sum_range_succ' _ (D + 1)]`, `simp only [Nat.choose_succ_succ', Nat.cast_add,
-- add_mul, mul_add, Finset.sum_add_distrib]`; `have h : ∑ k ∈ range (D + 1), (D.choose (k + 1) : ℤ)
-- * f (k + 1) + f 0 = ∑ k ∈ range (D + 1), (D.choose k : ℤ) * f k := by rw [Finset.sum_range_succ,
-- Nat.choose_succ_self, Finset.sum_range_succ' _ D]; simp`; conclude with `simp`, `linarith`.
@[blueprint "aux:pascal-sum"
  (statement := /-- Pascal's rule for binomial sums:
    $\sum_{k=0}^{D+1}\binom{D+1}kf(k)=\sum_{k=0}^{D}\binom Dk\bigl(f(k)+f(k+1)\bigr)$. -/)]
lemma sum_choose_succ_mul (D : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (D + 2), ((D + 1).choose k : ℤ) * f k
      = ∑ k ∈ Finset.range (D + 1), (D.choose k : ℤ) * (f k + f (k + 1)) := by
  rw [Finset.sum_range_succ' _ (D + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, mul_add, Finset.sum_add_distrib]
  have h : ∑ k ∈ Finset.range (D + 1), (D.choose (k + 1) : ℤ) * f (k + 1) + f 0
      = ∑ k ∈ Finset.range (D + 1), (D.choose k : ℤ) * f k := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Finset.sum_range_succ' _ D]
    simp
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  linarith [h]

-- HINT: `exact_mod_cast Nat.sum_range_choose D`.
@[blueprint "aux:sum-choose"
  (statement := /-- $\sum_{k=0}^{D}\binom Dk=2^D$ (in $\mathbb Z$). -/)]
lemma sum_choose_int (D : ℕ) : ∑ k ∈ Finset.range (D + 1), (D.choose k : ℤ) = 2 ^ D := by
  exact_mod_cast Nat.sum_range_choose D

-- HINT: induction on `D` (base `simp`). Step: `rw [sum_choose_succ_mul]`; `have e : ∀ k : ℕ,
-- (D.choose k : ℤ) * ((2 * (k : ℤ) - (D + 1 : ℕ)) ^ 2 + (2 * ((k + 1 : ℕ) : ℤ) - (D + 1 : ℕ)) ^ 2)
-- = 2 * ((D.choose k : ℤ) * (2 * k - D) ^ 2) + 2 * D.choose k := by intro k; push_cast; ring`;
-- `rw [sum_congr rfl fun k _ => e k, sum_add_distrib, ← mul_sum, ← mul_sum, ih, sum_choose_int]`;
-- finish with `push_cast; ring`.
@[blueprint "aux:binomial-variance"
  (statement := /-- The variance of the binomial distribution:
    $\sum_{k=0}^{D}\binom Dk(2k-D)^2=D\,2^D$. -/)]
lemma sum_choose_mul_sq (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), (D.choose k : ℤ) * (2 * (k : ℤ) - (D : ℤ)) ^ 2
      = (D : ℤ) * 2 ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_choose_succ_mul]
    have e : ∀ k : ℕ,
        (D.choose k : ℤ) *
          ((2 * (k : ℤ) - (D + 1 : ℕ)) ^ 2 + (2 * ((k + 1 : ℕ) : ℤ) - (D + 1 : ℕ)) ^ 2)
          = 2 * ((D.choose k : ℤ) * (2 * k - D) ^ 2) + 2 * D.choose k := by
      intro k; push_cast; ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ih, sum_choose_int]
    push_cast; ring

-- HINT: `refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => by positivity)
-- (fun k _ => by positivity) (fun k _ => ?_)` (it proves `(∑ r i) ^ 2 ≤ (∑ f i) * ∑ g i` from
-- `0 ≤ f i`, `0 ≤ g i`, `r i ^ 2 ≤ f i * g i`); then `rw [mul_pow, sq (D.choose k : ℤ), mul_assoc]`
-- and `mul_le_mul_of_nonneg_left` twice with `leastWindow_sq_le D k` and `Nat.cast_nonneg _`.
@[blueprint "aux:cauchy-schwarz-window"
  (statement := /-- Cauchy--Schwarz for the weights $\binom Dk$:
    $$\Bigl(\sum_{k=0}^{D}\binom DkT(k)\Bigr)^2
      \le\Bigl(\sum_{k=0}^{D}\binom Dk\Bigr)\Bigl(\sum_{k=0}^{D}\binom Dk(2k-D)^2\Bigr).$$ -/)]
lemma sq_sum_choose_mul_leastWindow_le (D : ℕ) :
    (∑ k ∈ Finset.range (D + 1), (D.choose k : ℤ) * (leastWindow D k : ℤ)) ^ 2
      ≤ (∑ k ∈ Finset.range (D + 1), (D.choose k : ℤ))
        * ∑ k ∈ Finset.range (D + 1), (D.choose k : ℤ) * (2 * (k : ℤ) - (D : ℤ)) ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => by positivity)
    (fun k _ => by positivity) (fun k _ => ?_)
  rw [mul_pow, sq (D.choose k : ℤ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_left (leastWindow_sq_le D k) (Nat.cast_nonneg _)

@[blueprint "lem:least-window-second-moment"
  (statement := /-- $\bigl(\sum_{k=0}^{D}\binom DkT(k)\bigr)^2\le D\,(2^D)^2$, i.e.
    $\mathbb E\,T(K_0)\le\sqrt D$ for $K_0\sim\mathrm{Bin}(D,1/2)$. -/)]
theorem sq_sum_choose_mul_leastWindow_le_mul (D : ℕ) :
    (∑ k ∈ Finset.range (D + 1), D.choose k * leastWindow D k) ^ 2 ≤ D * (2 ^ D) ^ 2 := by
  /-- Cauchy--Schwarz, $\sum_k\binom Dk=2^D$ and the binomial variance
  $\sum_k\binom Dk(2k-D)^2=D2^D$. -/
  have h := sq_sum_choose_mul_leastWindow_le D
  rw [sum_choose_int, sum_choose_mul_sq] at h
  have h' : ((∑ k ∈ Finset.range (D + 1), D.choose k * leastWindow D k : ℕ) : ℤ) ^ 2
      ≤ ((D * (2 ^ D) ^ 2 : ℕ) : ℤ) := by
    push_cast
    calc (∑ k ∈ Finset.range (D + 1), (D.choose k : ℤ) * (leastWindow D k : ℤ)) ^ 2
        ≤ 2 ^ D * ((D : ℤ) * 2 ^ D) := h
      _ = (D : ℤ) * (2 ^ D) ^ 2 := by ring
  exact_mod_cast h'

@[blueprint "lem:least-window-mean"
  (statement := /-- $\sum_{k=0}^{D}\binom DkT(k)\le2^D\sqrt D$. -/)]
theorem sum_choose_mul_leastWindow_le_sqrt (D : ℕ) :
    ((∑ k ∈ Finset.range (D + 1), D.choose k * leastWindow D k : ℕ) : ℝ)
      ≤ 2 ^ D * Real.sqrt D := by
  have h : ((∑ k ∈ Finset.range (D + 1), D.choose k * leastWindow D k : ℕ) : ℝ) ^ 2
      ≤ ((2 : ℝ) ^ D * Real.sqrt D) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), mul_comm]
    exact_mod_cast sq_sum_choose_mul_leastWindow_le_mul D
  exact (abs_le_of_sq_le_sq' h (by positivity)).2

@[blueprint "thm:integerinput-closed"
  (statement := /-- Closed form of the degree budget:
    $$\sum_{j=1}^{D}\min\bigl\{2^D,2\,\#\{c : |c|\notin I_{j-1}\}\bigr\}\le2\cdot2^D\sqrt D .$$
    (The paper's bound is $2q(\sqrt{d'}+1)$; the summand $+1$ is not needed.) -/)]
theorem degBudget_le_sqrt (D : ℕ) : (degBudget D : ℝ) ≤ 2 * 2 ^ D * Real.sqrt D := by
  /-- $\mathrm{bud}(D)\le2\sum_k\binom DkT(k)\le2\cdot2^D\sqrt D$. -/
  have h1 : (degBudget D : ℝ)
      ≤ 2 * ((∑ k ∈ Finset.range (D + 1), D.choose k * leastWindow D k : ℕ) : ℝ) := by
    exact_mod_cast degBudget_le_sum_choose D
  have h2 := sum_choose_mul_leastWindow_le_sqrt D
  linarith

@[blueprint "thm:integerinput-degree-paper"
  (statement := /-- Degree bound in the form of Theorem \texttt{thm:integerinput}: for all
    labels $x,y$, with $q=2^{d'}$ and $D=d'$,
    $$\deg_t\det\tilde M(t)\le w_\omega:=\bigl\lceil2q(\sqrt{d'}+1)\bigr\rceil .$$ -/)]
theorem natDegree_det_pencil_le_ceil (D : ℕ) (x y : Pos D → Bool) :
    (pencil D x y).det.natDegree ≤ ⌈2 * (2 : ℝ) ^ D * (Real.sqrt D + 1)⌉₊ := by
  refine (natDegree_det_pencil_le D x y).trans (Nat.cast_le (α := ℝ).mp ?_)
  have h1 := degBudget_le_sqrt D
  have h2 : 2 * (2 : ℝ) ^ D * Real.sqrt D ≤ 2 * (2 : ℝ) ^ D * (Real.sqrt D + 1) := by
    have : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ D := by positivity
    nlinarith
  exact (h1.trans h2).trans (Nat.le_ceil _)

end TC0SubExp.Kernel
