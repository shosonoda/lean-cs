import TC0SubExp.Kernel.Windows

/-!
# Kernel K2: swap operators and characters

The swap operators on `ℤ^{{0,1}^D}` (claim SC2 of the digest), all over `ℤ`:

* `tau_mulVec_chi`: `τ_S χ_c = (-1)^{|S ∩ c|} χ_c`;
* `swapN_mulVec_chi`: `N_s χ_c = -2 χ_c` if `s ∈ c`, and `0` otherwise;
* `swapESymm_mulVec_chi`: `e_r(N) χ_c = (-2)^r binom(|c|, r) χ_c`;
* `opA_mulVec_chi`: `A_j χ_c = p_j(|c|) χ_c`;
* `eq_of_mulVec_chi_eq`: an integer matrix is determined by its action on the characters;
* `opA_top`: `A_D = τ_{[D]}` (the antipodal map), and `sum_layer_top`: `∑_j L_j = τ_{[D]}`;
* `layer_mulVec_chi_eq_zero`: `L_ℓ χ_c = 0` for `ℓ ≥ j ≥ 1` and `|c| ∈ I_{j-1}`;
* `opA_eq_sum_tau`, `layer_eq_sum_tau`: `A_j` and `L_j` are explicit integer combinations of
  the swaps `τ_S`, `|S| ≤ j`; `opA_transpose`, `layer_transpose`: they are symmetric.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp.Kernel

open Finset Matrix

/-! ## Sanity checks of the conventions -/

example : (List.range 3).map (fun j => (List.range 3).map (layerCoeff 2 j))
    = [[-1, 0, 0], [0, 1, 0], [1, -1, 1]] := by decide
example : (List.range 4).map (fun j => (List.range 4).map (layerCoeff 3 j))
    = [[-1, 0, 0, 0], [1, -1, 0, 0], [1, 0, 1, 0], [-1, 1, -1, 1]] := by decide
example : (List.range 4).map (fun j => (List.range 4).map (swapCoeff 3 j))
    = [[-1, 0, 0, 0], [0, -1, 0, 0], [1, -1, 1, 0], [0, 0, 0, 1]] := by decide
-- `D = 2`: `L_0 = -I`, `L_1 = τ_1 + τ_2`, `L_2 = τ_{12} - τ_1 - τ_2 + I`, `A_2 = τ_{12}`.
example : layer 2 0 = -1 := by decide
example : layer 2 1 = tau {0} + tau {1} := by decide
example : layer 2 2 = tau {0, 1} - tau {0} - tau {1} + 1 := by decide
example : opA 2 2 = tau Finset.univ := by decide
example : swapN (0 : Fin 2) *ᵥ chi {0} = (-2 : ℤ) • chi {0} := by decide
example : swapN (0 : Fin 2) *ᵥ chi {1} = 0 := by decide
example : swapESymm 2 1 *ᵥ chi (Finset.univ : Pos 2) = (-4 : ℤ) • chi Finset.univ := by decide

/-! ## Swaps -/

@[blueprint "aux:swap-perm-apply"
  (statement := /-- The swap permutation of $S$ sends $p$ to $p\oplus\mathbf 1_S$. -/)]
lemma swapPerm_apply {D : ℕ} (S p : Pos D) : swapPerm S p = symmDiff p S := rfl

-- HINT: `simp only [tau, swapPerm_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
-- Option.mem_def, Option.some.injEq]` (the matrix `σ.permMatrix ℤ` is `σ.toPEquiv.toMatrix`,
-- whose `(i, j)` entry is `if j ∈ σ.toPEquiv i then 1 else 0`).
@[blueprint "aux:tau-apply"
  (statement := /-- The entries of a swap: $(\tau_S)_{p,p'}=1$ if $p\oplus\mathbf 1_S=p'$,
    and $0$ otherwise. -/)]
lemma tau_apply {D : ℕ} (S p p' : Pos D) :
    tau S p p' = if symmDiff p S = p' then 1 else 0 := by
  simp only [tau, swapPerm_apply, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply,
    PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq]

@[blueprint "aux:tau-mulVec"
  (statement := /-- A swap acts on vectors by $(\tau_S v)(p)=v(p\oplus\mathbf 1_S)$. -/)]
lemma tau_mulVec {D : ℕ} (S : Pos D) (v : Pos D → ℤ) (p : Pos D) :
    (tau S *ᵥ v) p = v (symmDiff p S) := by
  rw [tau, Matrix.permMatrix_mulVec]
  rfl

@[blueprint "aux:tau-transpose"
  (statement := /-- Swaps are symmetric matrices: $\tau_S^{\mathsf T}=\tau_S$. -/)]
lemma tau_transpose {D : ℕ} (S : Pos D) : (tau S)ᵀ = tau S := by
  /-- The transpose of a permutation matrix is the matrix of the inverse permutation, and
  $p\mapsto p\oplus\mathbf 1_S$ is an involution. -/
  rw [tau, Matrix.transpose_permMatrix]
  rfl

-- HINT: `rw [Matrix.sum_apply]`, `simp only [Matrix.smul_apply, tau_apply, smul_eq_mul]`, then
-- `Finset.sum_eq_single (symmDiff p p')`: for `S ≠ symmDiff p p'` the condition
-- `symmDiff p S = p'` fails (if it held, `symmDiff p p' = symmDiff p (symmDiff p S) = S` by
-- `symmDiff_symmDiff_cancel_left`), and `symmDiff p (symmDiff p p') = p'` by the same lemma.
@[blueprint "aux:sum-tau-apply"
  (statement := /-- The entries of an integer combination of swaps:
    $\big(\sum_{S\subseteq[D]}g(S)\,\tau_S\big)_{p,p'}=g(p\oplus p')$. -/)]
lemma sum_smul_tau_apply {D : ℕ} (g : Pos D → ℤ) (p p' : Pos D) :
    (∑ S : Pos D, g S • tau S) p p' = g (symmDiff p p') := by
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, tau_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (symmDiff p p')]
  · simp [symmDiff_symmDiff_cancel_left]
  · intro S _ hS
    have h : symmDiff p S ≠ p' :=
      fun hh => hS (by rw [← hh, symmDiff_symmDiff_cancel_left])
    simp [h]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## Characters are eigenvectors of the swaps -/

-- HINT: `rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
-- Finset.filter_mem_eq_inter]`.
@[blueprint "aux:prod-ite-neg-one"
  (statement := /-- For finite sets $T,c$:
    $\prod_{s\in T}\big(-1\text{ if }s\in c,\ 1\text{ otherwise}\big)=(-1)^{|T\cap c|}$. -/)]
lemma prod_ite_mem_neg_one {α : Type*} [DecidableEq α] (T c : Finset α) :
    ∏ s ∈ T, (if s ∈ c then (-1 : ℤ) else 1) = (-1) ^ (T ∩ c).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter]

@[blueprint "aux:chi-eq-prod"
  (statement := /-- $\chi_c(p)
    =\prod_{s\in c}\big(-1\text{ if }s\in p,\ 1\text{ otherwise}\big)$. -/)]
lemma chi_eq_prod {D : ℕ} (c p : Pos D) :
    chi c p = ∏ s ∈ c, (if s ∈ p then (-1 : ℤ) else 1) := by
  rw [prod_ite_mem_neg_one]
  rfl

@[blueprint "aux:chi-comm"
  (statement := /-- $\chi_c(p)=\chi_p(c)$. -/)]
lemma chi_comm {D : ℕ} (c p : Pos D) : chi c p = chi p c := by
  rw [chi, chi, Finset.inter_comm]

-- HINT: rewrite everything as a product over `c`:
-- `rw [chi_eq_prod, chi_eq_prod, Finset.inter_comm, ← prod_ite_mem_neg_one c S,
-- ← Finset.prod_mul_distrib]`, then `Finset.prod_congr rfl` and, for each `s`,
-- `by_cases h1 : s ∈ p <;> by_cases h2 : s ∈ S <;> simp [Finset.mem_symmDiff, h1, h2]`.
@[blueprint "aux:chi-symmDiff"
  (statement := /-- $\chi_c(p\oplus\mathbf 1_S)=(-1)^{|S\cap c|}\chi_c(p)$. -/)]
lemma chi_symmDiff {D : ℕ} (c p S : Pos D) :
    chi c (symmDiff p S) = (-1) ^ (S ∩ c).card * chi c p := by
  rw [chi_eq_prod, chi_eq_prod, Finset.inter_comm, ← prod_ite_mem_neg_one c S,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases h1 : s ∈ p <;> by_cases h2 : s ∈ S <;>
    simp [Finset.mem_symmDiff, h1, h2]

@[blueprint "lem:swap-char"
  (statement := /-- Characters are eigenvectors of the swaps:
    $\tau_S\chi_c=(-1)^{|S\cap c|}\chi_c$. -/)]
theorem tau_mulVec_chi {D : ℕ} (S c : Pos D) :
    tau S *ᵥ chi c = (-1 : ℤ) ^ (S ∩ c).card • chi c := by
  /-- Evaluate at a position $p$: $(\tau_S\chi_c)(p)=\chi_c(p\oplus\mathbf 1_S)$. -/
  ext p
  rw [tau_mulVec, chi_symmDiff, Pi.smul_apply, smul_eq_mul]

-- HINT: `by_cases h : s ∈ c`; use `Finset.singleton_inter_of_mem h` resp.
-- `Finset.singleton_inter_of_notMem h`, then `simp [h]`.
@[blueprint "aux:card-singleton-inter"
  (statement := /-- $|\{s\}\cap c|$ is $1$ if $s\in c$ and $0$ otherwise. -/)]
lemma card_singleton_inter {D : ℕ} (s : Fin D) (c : Pos D) :
    (({s} : Pos D) ∩ c).card = if s ∈ c then 1 else 0 := by
  by_cases h : s ∈ c
  · rw [Finset.singleton_inter_of_mem h]
    simp [h]
  · rw [Finset.singleton_inter_of_notMem h]
    simp [h]

@[blueprint "lem:N-char"
  (statement := /-- $N_s\chi_c=-2\chi_c$ if $s\in c$, and $N_s\chi_c=0$ otherwise. -/)]
theorem swapN_mulVec_chi {D : ℕ} (s : Fin D) (c : Pos D) :
    swapN s *ᵥ chi c = (if s ∈ c then (-2 : ℤ) else 0) • chi c := by
  /-- $N_s\chi_c=\tau_{\{s\}}\chi_c-\chi_c=\big((-1)^{|\{s\}\cap c|}-1\big)\chi_c$. -/
  rw [swapN, Matrix.sub_mulVec, tau_mulVec_chi, Matrix.one_mulVec, card_singleton_inter]
  split_ifs with h
  · ext p
    simp only [pow_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · ext p
    simp

/-! ## Products of the `N_s` and elementary symmetric polynomials -/

-- HINT: induction on `l`. Nil: `simp`. Cons `a l`: `simp only [List.map_cons, List.prod_cons]`,
-- `rw [← Matrix.mulVec_mulVec]`, the induction hypothesis (with `List.mem_cons_of_mem`),
-- `Matrix.mulVec_smul`, `h a List.mem_cons_self`, `smul_smul`, `mul_comm`.
@[blueprint "aux:list-prod-eigen"
  (statement := /-- If $v$ is an eigenvector of each of the integer matrices
    $M_{i_1},\dots,M_{i_n}$, $M_iv=\mu_iv$, then
    $M_{i_1}\cdots M_{i_n}v=\mu_{i_1}\cdots\mu_{i_n}v$. -/)]
lemma list_prod_mulVec_eigen {ι n : Type*} [Fintype n] [DecidableEq n] (l : List ι)
    (M : ι → Matrix n n ℤ) (μ : ι → ℤ) (v : n → ℤ) (h : ∀ i ∈ l, M i *ᵥ v = μ i • v) :
    (l.map M).prod *ᵥ v = (l.map μ).prod • v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← Matrix.mulVec_mulVec]
    rw [ih (fun i hi => h i (List.mem_cons_of_mem a hi))]
    rw [Matrix.mulVec_smul]
    rw [h a List.mem_cons_self]
    rw [smul_smul]
    congr 1
    ring

-- HINT: `rw [Finset.prod_ite_zero, Finset.prod_const]` turns the left-hand side into
-- `if ∀ i ∈ S, i ∈ c then (-2) ^ S.card else 0`; conclude with
-- `simp only [Finset.subset_iff]` (`S ⊆ c` unfolds to `∀ x, x ∈ S → x ∈ c`; `rfl` also works).
@[blueprint "aux:prod-ite-neg-two"
  (statement := /-- For finite sets $S,c$:
    $\prod_{s\in S}\big(-2\text{ if }s\in c,\ 0\text{ otherwise}\big)$ equals $(-2)^{|S|}$ if
    $S\subseteq c$, and $0$ otherwise. -/)]
lemma prod_ite_mem_neg_two {α : Type*} [DecidableEq α] (S c : Finset α) :
    ∏ s ∈ S, (if s ∈ c then (-2 : ℤ) else 0) = if S ⊆ c then (-2) ^ S.card else 0 := by
  rw [Finset.prod_ite_zero, Finset.prod_const]
  simp only [Finset.subset_iff]

@[blueprint "lem:N-prod-char"
  (statement := /-- $\big(\prod_{s\in S}N_s\big)\chi_c=(-2)^{|S|}\chi_c$ if $S\subseteq c$,
    and $0$ otherwise. -/)]
theorem swapNProd_mulVec_chi {D : ℕ} (S c : Pos D) :
    swapNProd S *ᵥ chi c = (if S ⊆ c then (-2 : ℤ) ^ S.card else 0) • chi c := by
  /-- Each factor ($N_s$ for $s\in S$, the identity otherwise) has $\chi_c$ as an
  eigenvector. -/
  have h : ∀ s ∈ List.finRange D, (if s ∈ S then swapN s else 1) *ᵥ chi c
      = (if s ∈ S then (if s ∈ c then (-2 : ℤ) else 0) else 1) • chi c := by
    intro s _
    by_cases hs : s ∈ S
    · rw [ite_eq_left hs, ite_eq_left hs, swapN_mulVec_chi]
    · rw [ite_eq_right hs, ite_eq_right hs, Matrix.one_mulVec, one_smul]
  /-- So the eigenvalue of the product is the product of the eigenvalues, which is
  $\prod_{s\in S}(-2\,[s\in c])$. -/
  rw [swapNProd, list_prod_mulVec_eigen _ _ _ _ h, ← Fin.prod_univ_def, Fintype.prod_ite_mem,
    prod_ite_mem_neg_two]

-- HINT: `ext S`, `simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
-- true_and]`, then `tauto`.
@[blueprint "aux:filter-powersetCard-subset"
  (statement := /-- The $r$-element subsets of $[D]$ contained in $c$ are the $r$-element
    subsets of $c$. -/)]
lemma filter_subset_powersetCard_univ {D : ℕ} (r : ℕ) (c : Pos D) :
    (Finset.powersetCard r (Finset.univ : Finset (Fin D))).filter (fun S => S ⊆ c)
      = Finset.powersetCard r c := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hcard, hsub⟩
    exact ⟨hsub, hcard⟩
  · rintro ⟨hsub, hcard⟩
    exact ⟨hcard, hsub⟩

-- HINT: `rw [← Finset.sum_filter, filter_subset_powersetCard_univ]`, then
-- `Finset.sum_congr rfl` with `(Finset.mem_powersetCard.mp hS).2 : S.card = r` makes the
-- summand the constant `(-2) ^ r`; finish with `Finset.sum_const`, `Finset.card_powersetCard`,
-- `nsmul_eq_mul`, `mul_comm`.
@[blueprint "aux:count-subsets"
  (statement := /-- $\sum_{S\subseteq[D],\,|S|=r}[S\subseteq c]\,(-2)^{|S|}
    =(-2)^r\binom{|c|}{r}$. -/)]
lemma sum_powersetCard_ite_subset {D : ℕ} (r : ℕ) (c : Pos D) :
    ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin D)),
        (if S ⊆ c then (-2 : ℤ) ^ S.card else 0)
      = (-2) ^ r * (c.card.choose r : ℤ) := by
  rw [← Finset.sum_filter, filter_subset_powersetCard_univ]
  rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])]
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

@[blueprint "lem:esymm-char"
  (statement := /-- The elementary symmetric polynomial $e_r(N_1,\dots,N_D)$ has eigenvalue
    $(-2)^r\binom{k}{r}$ on a character of weight $k$:
    $e_r(N)\chi_c=(-2)^r\binom{|c|}{r}\chi_c$. -/)]
theorem swapESymm_mulVec_chi {D : ℕ} (r : ℕ) (c : Pos D) :
    swapESymm D r *ᵥ chi c = ((-2 : ℤ) ^ r * (c.card.choose r : ℤ)) • chi c := by
  /-- Sum the eigenvalues of the products $\prod_{s\in S}N_s$ over the $r$-subsets $S$; only
  the $\binom{|c|}{r}$ subsets of $c$ contribute, each $(-2)^r$. -/
  rw [swapESymm, Matrix.sum_mulVec]
  simp only [swapNProd_mulVec_chi]
  rw [← Finset.sum_smul, sum_powersetCard_ite_subset]

@[blueprint "lem:A-eigen"
  (statement := /-- The window operator $A_j$ has eigenvalue $p_j(k)$ on the characters of
    weight $k$: $A_j\chi_c=p_j(|c|)\chi_c$. -/)]
theorem opA_mulVec_chi (D j : ℕ) (c : Pos D) :
    opA D j *ᵥ chi c = winPoly D j (c.card : ℤ) • chi c := by
  /-- $A_j\chi_c=\sum_{r\le j}c_{j,r}\,e_r(N)\chi_c=\sum_{r\le j}c_{j,r}(-2)^r\binom{|c|}{r}\chi_c$,
  and the coefficient is $p_j(|c|)$ by the Vandermonde expansion of $p_j$. -/
  rw [opA, Matrix.sum_mulVec, winPoly_natCast_eq_sum_winCoeff, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_mulVec, swapESymm_mulVec_chi, smul_smul]

/-! ## The characters separate integer matrices -/

@[blueprint "aux:chi-mul"
  (statement := /-- $\chi_c(p)\chi_c(p')=\chi_c(p\oplus p')$. -/)]
lemma chi_mul_chi {D : ℕ} (c p p' : Pos D) : chi c p * chi c p' = chi c (symmDiff p p') := by
  rw [chi_symmDiff, mul_comm, Finset.inter_comm]
  rfl

-- HINT: `chi c ∅ = 1` (`simp [chi]`), so the sum is the number of subsets of `Fin D`:
-- `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_finset`, `Fintype.card_fin`
-- (`simp [chi]` may already close the goal).
@[blueprint "aux:chi-sum-empty"
  (statement := /-- $\sum_{c\subseteq[D]}\chi_c(\emptyset)=2^D$. -/)]
lemma sum_chi_empty (D : ℕ) : ∑ c : Pos D, chi c ∅ = 2 ^ D := by
  simp [chi, Fintype.card_finset]

@[blueprint "aux:chi-flip"
  (statement := /-- If $s\in p$ then $\chi_{c\oplus\mathbf 1_{\{s\}}}(p)=-\chi_c(p)$. -/)]
lemma chi_symmDiff_singleton_left {D : ℕ} {s : Fin D} {p : Pos D} (hs : s ∈ p) (c : Pos D) :
    chi (symmDiff c {s}) p = -chi c p := by
  rw [chi_comm, chi_symmDiff, card_singleton_inter, ite_eq_left hs, chi_comm]
  ring

-- HINT: pick `s ∈ p` (`Finset.nonempty_iff_ne_empty.mpr hp`); reindex by the involution:
-- `have h := Equiv.sum_comp (swapPerm {s}) (fun c => chi c p)`, then
-- `simp only [swapPerm_apply, chi_symmDiff_singleton_left hs, Finset.sum_neg_distrib] at h`
-- gives `-∑ c, chi c p = ∑ c, chi c p`; conclude by `omega` (or `linarith`).
@[blueprint "aux:chi-sum-zero"
  (statement := /-- For $p\ne\emptyset$, $\sum_{c\subseteq[D]}\chi_c(p)=0$. -/)]
lemma sum_chi_eq_zero {D : ℕ} {p : Pos D} (hp : p ≠ ∅) : ∑ c : Pos D, chi c p = 0 := by
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hp
  have h := Equiv.sum_comp (swapPerm ({s} : Pos D)) (fun c => chi c p)
  simp only [swapPerm_apply, chi_symmDiff_singleton_left hs, Finset.sum_neg_distrib] at h
  omega

@[blueprint "aux:chi-orthogonality"
  (statement := /-- Orthogonality of the characters:
    $\sum_{c\subseteq[D]}\chi_c(p)\chi_c(p')=2^D\,[p=p']$. -/)]
theorem sum_chi_mul_chi {D : ℕ} (p p' : Pos D) :
    ∑ c : Pos D, chi c p * chi c p' = if p = p' then 2 ^ D else 0 := by
  /-- $\chi_c(p)\chi_c(p')=\chi_c(p\oplus p')$, and $p\oplus p'=\emptyset$ iff $p=p'$. -/
  simp only [chi_mul_chi]
  split_ifs with h
  · subst h
    rw [symmDiff_self, Finset.bot_eq_empty]
    exact sum_chi_empty D
  · exact sum_chi_eq_zero (fun h' => h (Finset.symmDiff_eq_empty.mp h'))

-- HINT: `simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]`, `rw [Finset.sum_comm]`; for
-- each column `q`, `∑ c, chi c p' * (M p q * chi c q) = M p q * (if p' = q then 2 ^ D else 0)`
-- by `← sum_chi_mul_chi`, `Finset.mul_sum`, `ring`; finish with `simp only [mul_ite, mul_zero,
-- Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_comm]`.
@[blueprint "aux:matrix-char-expansion"
  (statement := /-- Fourier inversion for an integer matrix $M$ indexed by positions:
    $2^D M_{p,p'}=\sum_{c\subseteq[D]}\chi_c(p')\,(M\chi_c)(p)$. -/)]
lemma two_pow_mul_apply {D : ℕ} (M : Matrix (Pos D) (Pos D) ℤ) (p p' : Pos D) :
    (2 : ℤ) ^ D * M p p' = ∑ c : Pos D, chi c p' * (M *ᵥ chi c) p := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ q : Pos D, ∑ c : Pos D, chi c p' * (M p q * chi c q)
      = M p q * (if p' = q then 2 ^ D else 0) := by
    intro q
    rw [← sum_chi_mul_chi p' q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

@[blueprint "lem:char-separation"
  (statement := /-- Two integer matrices indexed by positions which agree on all characters
    are equal: if $M\chi_c=M'\chi_c$ for every $c\subseteq[D]$, then $M=M'$. -/)]
theorem eq_of_mulVec_chi_eq {D : ℕ} {M M' : Matrix (Pos D) (Pos D) ℤ}
    (h : ∀ c : Pos D, M *ᵥ chi c = M' *ᵥ chi c) : M = M' := by
  /-- By Fourier inversion $2^DM_{p,p'}=2^DM'_{p,p'}$, and $\mathbb Z$ has no torsion. -/
  ext p p'
  have h2 : (2 : ℤ) ^ D * M p p' = (2 : ℤ) ^ D * M' p p' := by
    rw [two_pow_mul_apply, two_pow_mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [h c]
  exact mul_left_cancel₀ (pow_ne_zero D two_ne_zero) h2

/-! ## The top operator and the layers -/

@[blueprint "lem:A-top"
  (statement := /-- $A_D=\tau_{[D]}$, the antipodal map. -/)]
theorem opA_top (D : ℕ) : opA D D = tau (Finset.univ : Pos D) := by
  /-- Both sides act on every character $\chi_c$ by $(-1)^{|c|}$: the left one because
  $|c|\in I_D=\{0,\dots,D\}$, the right one because $|[D]\cap c|=|c|$; and the characters
  separate integer matrices. -/
  refine eq_of_mulVec_chi_eq fun c => ?_
  have hc : c.card ≤ D := by simpa using Finset.card_le_univ c
  rw [opA_mulVec_chi, winPoly_top hc, tau_mulVec_chi, Finset.univ_inter]

@[blueprint "aux:layer-telescope"
  (statement := /-- The layers telescope: $\sum_{j=0}^{n}L_j=A_n$. -/)]
theorem sum_layer (D n : ℕ) : ∑ j ∈ Finset.range (n + 1), layer D j = opA D n := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, layer]
    abel

@[blueprint "lem:layer-sum"
  (statement := /-- $\sum_{j=0}^{D}L_j=\tau_{[D]}$. -/)]
theorem sum_layer_top (D : ℕ) :
    ∑ j ∈ Finset.range (D + 1), layer D j = tau (Finset.univ : Pos D) := by
  rw [sum_layer, opA_top]

@[blueprint "aux:layer-zero-char"
  (statement := /-- $L_0\chi_c=p_0(|c|)\chi_c$. -/)]
theorem layer_zero_mulVec_chi (D : ℕ) (c : Pos D) :
    layer D 0 *ᵥ chi c = winPoly D 0 (c.card : ℤ) • chi c := by
  rw [layer, opA_mulVec_chi]

@[blueprint "aux:layer-succ-char"
  (statement := /-- $L_{j+1}\chi_c=\big(p_{j+1}(|c|)-p_j(|c|)\big)\chi_c$. -/)]
theorem layer_succ_mulVec_chi (D j : ℕ) (c : Pos D) :
    layer D (j + 1) *ᵥ chi c
      = (winPoly D (j + 1) (c.card : ℤ) - winPoly D j (c.card : ℤ)) • chi c := by
  rw [layer, Matrix.sub_mulVec, opA_mulVec_chi, opA_mulVec_chi, sub_smul]

@[blueprint "lem:layer-vanish"
  (statement := /-- For $\ell\ge j\ge1$, the layer $L_\ell$ vanishes on the characters whose
    weight lies in the window $I_{j-1}$: $L_\ell\chi_c=0$ whenever $|c|\in I_{j-1}$. -/)]
theorem layer_mulVec_chi_eq_zero {D j ℓ : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ) (c : Pos D)
    (hc : c.card ∈ window D (j - 1)) : layer D ℓ *ᵥ chi c = 0 := by
  /-- Write $\ell=\ell'+1$. Since $I_{j-1}\subseteq I_{\ell'}\subseteq I_{\ell'+1}$, both
  $p_{\ell'+1}$ and $p_{\ell'}$ take the value $(-1)^{|c|}$ at $|c|$. -/
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  have h1 : c.card ∈ window D ℓ' := window_subset_of_le (by omega) hc
  have h2 : c.card ∈ window D (ℓ' + 1) := window_subset_succ D ℓ' h1
  /-- So the eigenvalue $p_{\ell'+1}(|c|)-p_{\ell'}(|c|)$ of $L_\ell$ on $\chi_c$ is $0$. -/
  rw [layer_succ_mulVec_chi, winPoly_eq_of_mem h1, winPoly_eq_of_mem h2, sub_self, zero_smul]

@[blueprint "aux:layer-vanish-lt"
  (statement := /-- The same with shifted indices: for $\ell>j\ge0$, $L_\ell\chi_c=0$
    whenever $|c|\in I_j$. -/)]
theorem layer_mulVec_chi_eq_zero_of_lt {D j ℓ : ℕ} (hjℓ : j < ℓ) (c : Pos D)
    (hc : c.card ∈ window D j) : layer D ℓ *ᵥ chi c = 0 :=
  layer_mulVec_chi_eq_zero (j := j + 1) (by omega) (by omega) c (by simpa using hc)

/-! ## Expansion in swaps -/

-- HINT: `rw [← prod_ite_mem_neg_two]`; the factor `if s ∈ c then -2 else 0` equals
-- `(if s ∈ c then -1 else 1) + -1` (`split_ifs <;> norm_num`), so expand the product with
-- `Finset.prod_add (fun s => if s ∈ c then (-1 : ℤ) else 1) (fun _ => (-1 : ℤ)) S`; termwise use
-- `prod_ite_mem_neg_one`, `Finset.prod_const`, `Finset.card_sdiff_of_subset`, `mul_comm`.
@[blueprint "aux:signed-powerset-sum"
  (statement := /-- For $S,c\subseteq[D]$:
    $\sum_{T\subseteq S}(-1)^{|S|-|T|}(-1)^{|T\cap c|}=\prod_{s\in S}\big((-1)^{[s\in c]}-1\big)$,
    which is $(-2)^{|S|}$ if $S\subseteq c$ and $0$ otherwise. -/)]
lemma sum_powerset_signed {D : ℕ} (S c : Pos D) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * (-1) ^ (T ∩ c).card
      = if S ⊆ c then (-2) ^ S.card else 0 := by
  rw [← prod_ite_mem_neg_two]
  have hprod : (∏ s ∈ S, (if s ∈ c then (-2 : ℤ) else 0))
      = ∏ s ∈ S, ((if s ∈ c then (-1 : ℤ) else 1) + (-1 : ℤ)) :=
    Finset.prod_congr rfl (fun s _ => by split_ifs <;> norm_num)
  rw [hprod, Finset.prod_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [prod_ite_mem_neg_one, Finset.prod_const]
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
  ring

@[blueprint "lem:N-prod-swaps"
  (statement := /-- $\prod_{s\in S}N_s=\prod_{s\in S}(\tau_{\{s\}}-I)
    =\sum_{T\subseteq S}(-1)^{|S|-|T|}\tau_T$. -/)]
theorem swapNProd_eq_sum_tau {D : ℕ} (S : Pos D) :
    swapNProd S = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • tau T := by
  /-- Both sides have the same eigenvalue on every character $\chi_c$, namely
  $\sum_{T\subseteq S}(-1)^{|S|-|T|}(-1)^{|T\cap c|}=(-2)^{|S|}[S\subseteq c]$; the characters
  separate integer matrices. -/
  refine eq_of_mulVec_chi_eq fun c => ?_
  rw [swapNProd_mulVec_chi, Matrix.sum_mulVec, ← sum_powerset_signed S c, Finset.sum_smul]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Matrix.smul_mulVec, tau_mulVec_chi, smul_smul]

-- HINT: `refine Finset.sum_comm' fun S T => ?_`, then `simp only [Finset.mem_powersetCard,
-- Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, Finset.subset_univ, true_and]`; what
-- remains is `S.card = r ∧ T ⊆ S ↔ (S.card = r ∧ T ⊆ S) ∧ T.card ≤ r`, where `T.card ≤ r`
-- follows from `Finset.card_le_card : s ⊆ t → s.card ≤ t.card`.
@[blueprint "aux:powerset-double-count"
  (statement := /-- Double counting of the pairs $T\subseteq S\subseteq[D]$ with $|S|=r$:
    $\sum_{|S|=r}\sum_{T\subseteq S}F(T)=\sum_{|T|\le r}\ \sum_{|S|=r,\ S\supseteq T}F(T)$. -/)]
lemma sum_powersetCard_sum_powerset {M : Type*} [AddCommMonoid M] (D r : ℕ) (F : Pos D → M) :
    ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin D)), ∑ T ∈ S.powerset, F T
      = ∑ T ∈ (Finset.univ : Finset (Pos D)).filter (fun T => T.card ≤ r),
          ∑ _S ∈ (Finset.powersetCard r (Finset.univ : Finset (Fin D))).filter
            (fun S => T ⊆ S), F T := by
  refine Finset.sum_comm' fun S T => ?_
  simp only [Finset.mem_powersetCard, Finset.mem_powerset, Finset.mem_filter,
    Finset.mem_univ, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hcard, hTS⟩
    exact ⟨⟨hcard, hTS⟩, hcard ▸ Finset.card_le_card hTS⟩
  · rintro ⟨⟨hcard, hTS⟩, _⟩
    exact ⟨hcard, hTS⟩

-- HINT: `rw [Finset.card_filter_powersetCard_subset T Finset.univ r (Finset.subset_univ T) h,
-- Finset.card_univ, Fintype.card_fin]`.
@[blueprint "aux:card-supersets"
  (statement := /-- A set $T\subseteq[D]$ with $|T|\le r$ has exactly
    $\binom{D-|T|}{r-|T|}$ supersets of size $r$ in $[D]$. -/)]
lemma card_supersets {D r : ℕ} (T : Pos D) (h : T.card ≤ r) :
    ((Finset.powersetCard r (Finset.univ : Finset (Fin D))).filter (fun S => T ⊆ S)).card
      = (D - T.card).choose (r - T.card) := by
  rw [Finset.card_filter_powersetCard_subset T Finset.univ r (Finset.subset_univ T) h,
    Finset.card_univ, Fintype.card_fin]

@[blueprint "lem:esymm-swaps"
  (statement := /-- $e_r(N_1,\dots,N_D)
    =\sum_{|T|\le r}(-1)^{r-|T|}\binom{D-|T|}{r-|T|}\,\tau_T$. -/)]
theorem swapESymm_eq_sum_tau (D r : ℕ) :
    swapESymm D r = ∑ T ∈ (Finset.univ : Finset (Pos D)).filter (fun T => T.card ≤ r),
      ((-1 : ℤ) ^ (r - T.card) * ((D - T.card).choose (r - T.card) : ℤ)) • tau T := by
  /-- Expand each product $\prod_{s\in S}N_s$, $|S|=r$, in swaps. -/
  have h1 : swapESymm D r = ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin D)),
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (r - T.card) • tau T := by
    rw [swapESymm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [swapNProd_eq_sum_tau, (Finset.mem_powersetCard.mp hS).2]
  /-- Exchange the sums: a set $T$ with $|T|\le r$ is contained in
  $\binom{D-|T|}{r-|T|}$ sets $S$ of size $r$. -/
  rw [h1, sum_powersetCard_sum_powerset]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.sum_const, card_supersets T (Finset.mem_filter.mp hT).2,
    ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, mul_comm]

-- HINT: `refine Finset.sum_comm' fun r T => ?_` (the pairs `(r, T)` with `T.card ≤ r ≤ j` are
-- described in two ways), then `simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_filter,
-- Finset.mem_univ, true_and]; omega`.
@[blueprint "aux:sum-range-filter-comm"
  (statement := /-- Exchange of summation over the pairs $(r,T)$ with $|T|\le r\le j$:
    $\sum_{r=0}^{j}\sum_{|T|\le r}G(r,T)=\sum_{|T|\le j}\sum_{r=|T|}^{j}G(r,T)$. -/)]
lemma sum_range_sum_filter_card_le {M : Type*} [AddCommMonoid M] (D j : ℕ)
    (G : ℕ → Pos D → M) :
    ∑ r ∈ Finset.range (j + 1),
        ∑ T ∈ (Finset.univ : Finset (Pos D)).filter (fun T => T.card ≤ r), G r T
      = ∑ T ∈ (Finset.univ : Finset (Pos D)).filter (fun T => T.card ≤ j),
          ∑ r ∈ Finset.Icc T.card j, G r T := by
  refine Finset.sum_comm' fun r T => ?_
  simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

@[blueprint "lem:A-swaps"
  (statement := /-- The window operator is an explicit integer combination of the swaps of
    length at most $j$:
    $$A_j=\sum_{|S|\le j}g^A_j(|S|)\,\tau_S,\qquad
    g^A_j(m)=\sum_{r=m}^{j}c_{j,r}(-1)^{r-m}\binom{D-m}{r-m}.$$ -/)]
theorem opA_eq_sum_tau (D j : ℕ) :
    opA D j = ∑ S ∈ (Finset.univ : Finset (Pos D)).filter (fun S => S.card ≤ j),
      swapCoeff D j S.card • tau S := by
  /-- Insert the swap expansion of $e_r(N)$ into $A_j=\sum_{r\le j}c_{j,r}e_r(N)$ and exchange
  the sums over $r$ and $T$. -/
  rw [opA]
  simp only [swapESymm_eq_sum_tau, Finset.smul_sum, smul_smul]
  rw [sum_range_sum_filter_card_le]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [swapCoeff, Finset.sum_smul]

@[blueprint "aux:swap-coeff-zero"
  (statement := /-- $g^A_j(m)=0$ for $m>j$. -/)]
lemma swapCoeff_eq_zero_of_lt {D j m : ℕ} (h : j < m) : swapCoeff D j m = 0 := by
  rw [swapCoeff, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

-- HINT: `Finset.sum_subset`: the first filter is contained in the second
-- (`simp only [Finset.mem_filter, Finset.mem_univ, true_and]`, `omega`), and for `S` in the
-- second but not in the first, `j < S.card`, so `swapCoeff_eq_zero_of_lt` and `zero_smul`.
@[blueprint "aux:sum-filter-succ"
  (statement := /-- Since $g^A_j(m)=0$ for $m>j$,
    $\sum_{|S|\le j}g^A_j(|S|)\tau_S=\sum_{|S|\le j+1}g^A_j(|S|)\tau_S$. -/)]
lemma sum_filter_card_le_succ (D j : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Pos D)).filter (fun S => S.card ≤ j),
        swapCoeff D j S.card • tau S
      = ∑ S ∈ (Finset.univ : Finset (Pos D)).filter (fun S => S.card ≤ j + 1),
          swapCoeff D j S.card • tau S := by
  refine Finset.sum_subset ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    omega
  · intro S _ hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [swapCoeff_eq_zero_of_lt (by omega), zero_smul]

@[blueprint "lem:layer-swaps"
  (statement := /-- Each layer is an explicit integer combination of the swaps of length at
    most $j$: $L_j=\sum_{|S|\le j}g_j(|S|)\,\tau_S$. -/)]
theorem layer_eq_sum_tau (D j : ℕ) :
    layer D j = ∑ S ∈ (Finset.univ : Finset (Pos D)).filter (fun S => S.card ≤ j),
      layerCoeff D j S.card • tau S := by
  cases j with
  | zero =>
    rw [layer, opA_eq_sum_tau]
    rfl
  | succ j =>
    /-- Subtract the swap expansions of $A_{j+1}$ and $A_j$. -/
    rw [layer, opA_eq_sum_tau, opA_eq_sum_tau D j, sum_filter_card_le_succ D j,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [layerCoeff, sub_smul]

/-! ## Symmetry -/

@[blueprint "aux:A-transpose"
  (statement := /-- The window operators are symmetric matrices: $A_j^{\mathsf T}=A_j$. -/)]
theorem opA_transpose (D j : ℕ) : (opA D j)ᵀ = opA D j := by
  /-- $A_j$ is a combination of the symmetric matrices $\tau_S$. -/
  rw [opA_eq_sum_tau, Matrix.transpose_sum]
  simp only [Matrix.transpose_smul, tau_transpose]

@[blueprint "aux:layer-transpose"
  (statement := /-- The layers are symmetric matrices: $L_j^{\mathsf T}=L_j$. -/)]
theorem layer_transpose (D j : ℕ) : (layer D j)ᵀ = layer D j := by
  cases j with
  | zero => exact opA_transpose D 0
  | succ j => rw [layer, Matrix.transpose_sub, opA_transpose, opA_transpose]

end TC0SubExp.Kernel
