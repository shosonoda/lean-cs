import TC0SubExp.Tuple.Count

/-!
# The size of the determinantal weights

A bound for the absolute values of the block weights `Atlas.blockWeight`, hence for the table
entries and the width of the representations of `TC0SubExp.Tuple.Rep`:

* `Kernel.NormLE`: a coefficient norm on `ℤ[z_1, …, z_D][t]` (the sum of the absolute values
  of the coefficients), as an inductive relation; it is compatible with sums, products and
  determinants (`NormLE.det`: Leibniz expansion, `n! E^n`), and it bounds every coefficient
  (`NormLE.natAbs_tagCoeffOf_le`);
* `Kernel.natAbs_tagCoeff_le`, `Kernel.natAbs_sideCoeff_le`: every coefficient of the tagged
  determinant of an orbit and of its block factors is bounded by
  `orbitBound D = (2^D)! E_D^{2^D}`, uniformly in the labels, the crossing rows, the pins and
  the row permutation (no adaptedness is needed);
* `Atlas.abs_blockWeight_le`: `|wt_{s,g}(λ, ρ; X)| ≤ wb = ∏_ω orbitBound d_ω`, for all
  directions, letters, indices, records and assignments;
* `Kernel.entryNorm_le`, `Kernel.orbitBound_le`, `Atlas.weightBound_le`: the closed forms
  `E_D ≤ 2^{7D+1}`, `orbitBound D ≤ 2^{(8D+1) 2^D}`, `wb ≤ 2^{(8d+1) N}`: a block weight has at
  most `(8d + 1) N` magnitude bits (`N` the number of cells).

This is the statement of the proof of `lem:orb` ("each orbit coefficient has
`O(q_ω (d+1)²)` bits") and of `lem:tuple` ("`O(TN(d+1)²)` bits for such a product"), with the
sharper exponent `O(q_ω d)`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Kernel

variable {D : ℕ}

/-! ## The coefficient norm -/

namespace NormLE

@[blueprint "aux:tuple-norm-coeff"
  (statement := /-- If $\|f\|_1\le B$, every coefficient of $f$ satisfies
    $|[t^kz^\alpha]f|\le B$. -/)]
theorem natAbs_tagCoeffOf_le {f : Polynomial (MvPolynomial (Fin D) ℤ)} {B : ℕ}
    (h : NormLE f B) (β : ℕ × (Fin D → ℕ)) : (tagCoeffOf f β).natAbs ≤ B := by
  induction h with
  | zero => simp [tagCoeffOf]
  | monomial k α c =>
    unfold tagCoeffOf
    rw [Polynomial.coeff_monomial]
    split_ifs with h1
    · rw [MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    · simp
  | @add f g a b _ _ ih1 ih2 =>
    have hadd : tagCoeffOf (f + g) β = tagCoeffOf f β + tagCoeffOf g β := by
      unfold tagCoeffOf
      rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_add]
      rfl
    rw [hadd]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih1 ih2)
  | mono _ hle ih => exact le_trans ih hle

@[blueprint "aux:tuple-norm-monomial-mul"
  (statement := /-- $\|c\,t^kz^\alpha\cdot g\|_1\le|c|\,b$ if $\|g\|_1\le b$. -/)]
theorem monomial_mul (k : ℕ) (α : Fin D →₀ ℕ) (c : ℤ)
    {g : Polynomial (MvPolynomial (Fin D) ℤ)} {b : ℕ} (h : NormLE g b) :
    NormLE (Polynomial.monomial k (MvPolynomial.monomial α c) * g) (c.natAbs * b) := by
  induction h with
  | zero =>
    rw [mul_zero, Nat.mul_zero]
    exact NormLE.zero
  | monomial k' α' c' =>
    rw [Polynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, ← Int.natAbs_mul]
    exact NormLE.monomial _ _ _
  | add _ _ ih1 ih2 =>
    rw [mul_add, Nat.mul_add]
    exact NormLE.add ih1 ih2
  | mono _ hle ih => exact NormLE.mono ih (Nat.mul_le_mul_left _ hle)

@[blueprint "aux:tuple-norm-mul"
  (statement := /-- \textbf{The coefficient norm is submultiplicative}:
    $\|f\|_1\le a$ and $\|g\|_1\le b$ imply $\|fg\|_1\le ab$. -/)]
theorem mul {f g : Polynomial (MvPolynomial (Fin D) ℤ)} {a b : ℕ} (hf : NormLE f a)
    (hg : NormLE g b) : NormLE (f * g) (a * b) := by
  induction hf with
  | zero =>
    rw [zero_mul, Nat.zero_mul]
    exact NormLE.zero
  | monomial k α c => exact monomial_mul k α c hg
  | add _ _ ih1 ih2 =>
    rw [add_mul, Nat.add_mul]
    exact NormLE.add ih1 ih2
  | mono _ hle ih => exact NormLE.mono ih (Nat.mul_le_mul_right _ hle)

@[blueprint "aux:tuple-norm-one"
  (statement := /-- $\|1\|_1\le1$. -/)]
theorem one : NormLE (1 : Polynomial (MvPolynomial (Fin D) ℤ)) 1 := by
  have h := NormLE.monomial (D := D) 0 0 1
  have h1 : Polynomial.monomial 0 (MvPolynomial.monomial (0 : Fin D →₀ ℕ) (1 : ℤ))
      = (1 : Polynomial (MvPolynomial (Fin D) ℤ)) := by
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, Polynomial.monomial_zero_one]
  rwa [h1] at h

@[blueprint "aux:tuple-norm-neg"
  (statement := /-- $\|{-f}\|_1\le a$ if $\|f\|_1\le a$. -/)]
theorem neg {f : Polynomial (MvPolynomial (Fin D) ℤ)} {a : ℕ} (h : NormLE f a) :
    NormLE (-f) a := by
  induction h with
  | zero =>
    rw [neg_zero]
    exact NormLE.zero
  | monomial k α c =>
    have h := NormLE.monomial k α (-c)
    rwa [Int.natAbs_neg, map_neg, map_neg] at h
  | add _ _ ih1 ih2 =>
    rw [neg_add]
    exact NormLE.add ih1 ih2
  | mono _ hle ih => exact NormLE.mono ih hle

@[blueprint "aux:tuple-norm-sum"
  (statement := /-- $\|\sum_{i\in S}f_i\|_1\le\sum_{i\in S}b_i$ if $\|f_i\|_1\le b_i$. -/)]
theorem sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial (Fin D) ℤ))
    (b : ι → ℕ) (h : ∀ i ∈ s, NormLE (f i) (b i)) :
    NormLE (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact NormLE.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact NormLE.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[blueprint "aux:tuple-norm-prod"
  (statement := /-- $\|\prod_{i\in S}f_i\|_1\le\prod_{i\in S}b_i$ if $\|f_i\|_1\le b_i$. -/)]
theorem prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial (Fin D) ℤ))
    (b : ι → ℕ) (h : ∀ i ∈ s, NormLE (f i) (b i)) :
    NormLE (∏ i ∈ s, f i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact NormLE.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact NormLE.mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[blueprint "aux:tuple-norm-units-smul"
  (statement := /-- $\|{\pm f}\|_1\le a$ if $\|f\|_1\le a$ (multiplication by a sign). -/)]
theorem units_smul (u : ℤˣ) {f : Polynomial (MvPolynomial (Fin D) ℤ)} {a : ℕ}
    (h : NormLE f a) : NormLE (u • f) a := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact h.neg

@[blueprint "aux:tuple-norm-det"
  (statement := /-- \textbf{Leibniz bound.} If all entries of an $n\times n$ matrix $M$ over
    $\mathbb Z[z_1,\dots,z_D][t]$ satisfy $\|M_{ij}\|_1\le E$, then
    $\|\det M\|_1\le n!\,E^n$. -/)]
theorem det {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n (Polynomial (MvPolynomial (Fin D) ℤ))) (E : ℕ)
    (h : ∀ i j, NormLE (M i j) E) :
    NormLE M.det ((Fintype.card n).factorial * E ^ Fintype.card n) := by
  rw [Matrix.det_apply]
  have h1 : NormLE (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      (∑ _σ : Equiv.Perm n, ∏ _i : n, E) :=
    NormLE.sum _ _ _ fun σ _ => (NormLE.prod _ _ _ fun i _ => h (σ i) i).units_smul _
  refine NormLE.mono h1 (le_of_eq ?_)
  rw [Finset.sum_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_perm, smul_eq_mul]

end NormLE

/-! ## The entries of the tagged pencil -/

@[blueprint "aux:tuple-entry-norm-pos"
  (statement := /-- $E_D\ge1$. -/)]
theorem one_le_entryNorm (D : ℕ) : 1 ≤ entryNorm D := le_max_left _ _

@[blueprint "aux:tuple-norm-entry"
  (statement := /-- For a set $S$ of directions and $m\le D$, the polynomial
    $z^S\,e_m(t)$ has coefficient norm $\sum_{j\le D}|g_j(m)|\le E_D$. -/)]
theorem normLE_tagMon_mul_entryPoly (S : Pos D) {m : ℕ} (hm : m ≤ D) :
    NormLE (Polynomial.C (tagMon S) * (entryPoly D m).map MvPolynomial.C) (entryNorm D) := by
  have h1 : NormLE (Polynomial.C (tagMon S) * (entryPoly D m).map MvPolynomial.C)
      (∑ j ∈ Finset.range (D + 1), (layerCoeff D j m).natAbs) := by
    rw [entryPoly, Polynomial.map_sum, Finset.mul_sum]
    refine NormLE.sum _ _ _ fun j _ => ?_
    have h := NormLE.monomial (D := D) j (∑ s ∈ S, Finsupp.single s 1) (layerCoeff D j m)
    have heq : Polynomial.C (tagMon S)
          * ((Polynomial.C (layerCoeff D j m) * Polynomial.X ^ j).map MvPolynomial.C)
        = Polynomial.monomial j
            (MvPolynomial.monomial (∑ s ∈ S, Finsupp.single s 1) (layerCoeff D j m)) := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        ← mul_assoc, ← Polynomial.C_mul, tagMon_eq_monomial, MvPolynomial.C_apply,
        MvPolynomial.monomial_mul_monomial, add_zero, one_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [heq]
    exact h
  refine NormLE.mono h1 (le_max_of_le_right ?_)
  exact Finset.le_sup
    (f := fun m => ∑ j ∈ Finset.range (D + 1), (layerCoeff D j m).natAbs)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

@[blueprint "aux:tuple-card-symmdiff"
  (statement := /-- $|p\oplus p'|\le D$ for positions $p,p'\in\{0,1\}^D$. -/)]
theorem card_symmDiff_le (p p' : Pos D) : (symmDiff p p').card ≤ D :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin D)

@[blueprint "aux:tuple-norm-stripped"
  (statement := /-- Every stripped entry $E^{(s)}_{p,p'}$ of the tagged pencil has
    coefficient norm at most $E_D$. -/)]
theorem normLE_strippedEntry (s : Fin D) (p p' : Pos D) :
    NormLE (strippedEntry D s p p') (entryNorm D) :=
  normLE_tagMon_mul_entryPoly _ (card_symmDiff_le p p')

@[blueprint "aux:tuple-norm-zero"
  (statement := /-- $\|0\|_1\le B$ for every $B$. -/)]
theorem normLE_zero (B : ℕ) : NormLE (0 : Polynomial (MvPolynomial (Fin D) ℤ)) B :=
  NormLE.mono NormLE.zero (Nat.zero_le B)

@[blueprint "aux:tuple-norm-mixed"
  (statement := /-- Every entry of a mixed matrix $\mathrm{Mix}_C$ (for any labels and any
    set $C$ of rows) is $0$ or a stripped entry; its coefficient norm is at most $E_D$. -/)]
theorem normLE_mixedMat_apply (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D))
    (p p' : Pos D) : NormLE (mixedMat D s x y C p p') (entryNorm D) := by
  rw [mixedMat_apply, crossMat_apply, stayMat_apply]
  split_ifs
  all_goals first
    | exact normLE_zero _
    | exact normLE_strippedEntry s p p'

@[blueprint "aux:tuple-norm-pencil"
  (statement := /-- Every entry of the tagged pencil has coefficient norm at most $E_D$. -/)]
theorem normLE_taggedPencil_apply (x y : Pos D → Bool) (p p' : Pos D) :
    NormLE (taggedPencil D x y p p') (entryNorm D) := by
  rw [taggedPencil_apply_eq]
  split_ifs
  · exact normLE_tagMon_mul_entryPoly _ (card_symmDiff_le p p')
  · exact normLE_zero _

/-! ## The coefficients of the determinants of an orbit -/

@[blueprint "aux:tuple-orbit-bound-mono"
  (statement := /-- For $n\le2^D$: $n!\,E_D^{\,n}\le(2^D)!\,E_D^{\,2^D}=\mathrm{ob}(D)$. -/)]
theorem factorial_mul_pow_le_orbitBound {n : ℕ} (hn : n ≤ 2 ^ D) :
    n.factorial * entryNorm D ^ n ≤ orbitBound D :=
  Nat.mul_le_mul (Nat.factorial_le hn) (Nat.pow_le_pow_right (one_le_entryNorm D) hn)

@[blueprint "aux:tuple-orbit-bound-pos"
  (statement := /-- $\mathrm{ob}(D)\ge1$. -/)]
theorem one_le_orbitBound (D : ℕ) : 1 ≤ orbitBound D :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (one_le_entryNorm D) _)

@[blueprint "aux:tuple-tag-coeff-le"
  (statement := /-- \textbf{Coefficients of the tagged determinant.} For all labels $x,y$
    and exponents $\beta$: $|A_\beta(x,y)|=|[t^kz^\alpha]\det M(t,z)|\le q!\,E_D^{\,q}$,
    $q=2^D$. (Tested: T3.1.) -/)]
theorem natAbs_tagCoeff_le (x y : Pos D → Bool) (β : ℕ × (Fin D → ℕ)) :
    (tagCoeff D x y β).natAbs ≤ orbitBound D := by
  have h := NormLE.det (taggedPencil D x y) (entryNorm D)
    (fun p p' => normLE_taggedPencil_apply x y p p')
  have h2 := h.natAbs_tagCoeffOf_le β
  have hc : Fintype.card (Pos D) = 2 ^ D := by
    rw [Fintype.card_finset, Fintype.card_fin]
  rw [hc] at h2
  exact h2

@[blueprint "aux:tuple-block-factor-le"
  (statement := /-- \textbf{Coefficients of the block factors.} For every direction $s$,
    side $g$, labels $x,y$, set $C$ of rows, pins $c$ and permutation $\pi$ (adapted or
    not), every coefficient of the block factor $F_g^{C,c}$ is bounded by $q!\,E_D^{\,q}$:
    it is a pin test ($0$ or $1$) times a determinant of size $q/2$ of stripped entries.
    (Tested: T3.1.) -/)]
theorem natAbs_tagCoeffOf_blockFactor_le (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (β : ℕ × (Fin D → ℕ)) :
    (tagCoeffOf (blockFactor D s g x y C c π) β).natAbs ≤ orbitBound D := by
  /-- Step 1: the determinant of the block matrix. -/
  have hdet := NormLE.det (blockMat D s g x y C c π) (entryNorm D)
    (fun p p' => by
      rw [blockMat_apply]
      exact normLE_mixedMat_apply s _ y C _ _)
  /-- Step 2: the product of the pin tests has norm at most $1$. -/
  have hpin : NormLE (∏ p ∈ C.filter (fun p => side s p = g),
      (if x p = c p then (1 : Polynomial (MvPolynomial (Fin D) ℤ)) else 0)) 1 := by
    have h := NormLE.prod (C.filter (fun p => side s p = g))
      (fun p => (if x p = c p then (1 : Polynomial (MvPolynomial (Fin D) ℤ)) else 0))
      (fun _ => 1) (fun p _ => by
        split_ifs
        · exact NormLE.one
        · exact normLE_zero _)
    rwa [Finset.prod_const_one] at h
  have h := (NormLE.mul hpin hdet).natAbs_tagCoeffOf_le β
  rw [one_mul] at h
  refine le_trans h (factorial_mul_pow_le_orbitBound ?_)
  /-- Step 3: the block has at most $2^D$ positions. -/
  calc Fintype.card {p : Pos D // side s p = g} ≤ Fintype.card (Pos D) :=
        Fintype.card_subtype_le _
    _ = 2 ^ D := by rw [Fintype.card_finset, Fintype.card_fin]

@[blueprint "aux:tuple-side-coeff-le"
  (statement := /-- \textbf{The two scalars of an orbit are bounded}: for every direction
    (active or not), side, labels, exponent, record and family of permutations, the scalar
    of an orbit with $D$ active directions is bounded by $\mathrm{ob}(D)=q!\,E_D^{\,q}$.
    (Tested: T3.1.) -/)]
theorem natAbs_sideCoeff_le (o : Option (Fin D)) (g : Bool) (x y : Pos D → Bool)
    (β : ℕ × (Fin D → ℕ)) (r : OrbitRec D)
    (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) :
    (sideCoeff D o g x y β r π).natAbs ≤ orbitBound D := by
  cases o with
  | none =>
    cases g with
    | false => exact natAbs_tagCoeff_le x y β
    | true => exact one_le_orbitBound D
  | some i => exact natAbs_tagCoeffOf_blockFactor_le i g x y r.1 r.2.1 (π i r.1) _

/-! ## Closed forms -/

@[blueprint "aux:tuple-ring-choose-neg"
  (statement := /-- For natural numbers $a,n$: $\bigl|\binom{-a}{n}\bigr|
    =\binom{a+n-1}{n}\le 2^{a+n}$ (generalized binomial coefficient). -/)]
theorem natAbs_ringChoose_neg_le (a n : ℕ) :
    (Ring.choose (-(a : ℤ)) n).natAbs ≤ 2 ^ (a + n) := by
  rw [Ring.choose_neg]
  have hunit : ∀ (u : ℤˣ) (x : ℤ), (u • x).natAbs = x.natAbs := by
    intro u x
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [hunit]
  rcases n with _ | n
  · rw [Ring.choose_zero_right, Int.natAbs_one]
    exact Nat.one_le_two_pow
  · have h : ((a : ℤ) + ((n + 1 : ℕ) : ℤ) - 1) = ((a + n : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h, Ring.choose_natCast, Int.natAbs_natCast]
    exact le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))

@[blueprint "aux:tuple-win-coeff-le"
  (statement := /-- The window coefficients are bounded:
    $|c_{j,r}|\le(j+1)\,2^{a_j+2j}$, $a_j=\lfloor(D-j)/2\rfloor$ (triangle inequality on
    $c_{j,r}=\pm\sum_{\ell=r}^{j}(-2)^{\ell-r}\binom{-a_j}{\ell-r}$). -/)]
theorem natAbs_winCoeff_le (D j r : ℕ) :
    (winCoeff D j r).natAbs ≤ (j + 1) * 2 ^ (winStart D j + 2 * j) := by
  unfold winCoeff
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  have hterm : ∀ ℓ ∈ Finset.Icc r j,
      ((-2 : ℤ) ^ (ℓ - r) * Ring.choose (-(winStart D j : ℤ)) (ℓ - r)).natAbs
        ≤ 2 ^ (winStart D j + 2 * j) := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2]
    calc 2 ^ (ℓ - r) * (Ring.choose (-(winStart D j : ℤ)) (ℓ - r)).natAbs
        ≤ 2 ^ (ℓ - r) * 2 ^ (winStart D j + (ℓ - r)) :=
          Nat.mul_le_mul_left _ (natAbs_ringChoose_neg_le _ _)
      _ = 2 ^ ((ℓ - r) + (winStart D j + (ℓ - r))) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (winStart D j + 2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm) ?_
  rw [smul_eq_mul, Nat.card_Icc]
  exact Nat.mul_le_mul_right _ (by omega)

@[blueprint "aux:tuple-win-start-le"
  (statement := /-- $a_j=\lfloor(D-j)/2\rfloor\le D$. -/)]
theorem winStart_le (D j : ℕ) : winStart D j ≤ D := by
  unfold winStart
  omega

@[blueprint "aux:tuple-swap-coeff-le"
  (statement := /-- For $j\le D$: $|g^A_j(m)|\le(D+1)^2\,2^{4D}$ (triangle inequality on
    $g^A_j(m)=\sum_{r=m}^{j}c_{j,r}(-1)^{r-m}\binom{D-m}{r-m}$). -/)]
theorem natAbs_swapCoeff_le (D j m : ℕ) (hj : j ≤ D) :
    (swapCoeff D j m).natAbs ≤ (D + 1) ^ 2 * 2 ^ (4 * D) := by
  unfold swapCoeff
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  have hterm : ∀ r ∈ Finset.Icc m j,
      (winCoeff D j r * ((-1 : ℤ) ^ (r - m) * ((D - m).choose (r - m) : ℤ))).natAbs
        ≤ (D + 1) * 2 ^ (4 * D) := by
    intro r _
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      one_pow, one_mul, Int.natAbs_natCast]
    have h1 : (winCoeff D j r).natAbs ≤ (D + 1) * 2 ^ (3 * D) := by
      refine le_trans (natAbs_winCoeff_le D j r) (Nat.mul_le_mul (by omega) ?_)
      exact Nat.pow_le_pow_right (by norm_num) (by have := winStart_le D j; omega)
    have h2 : (D - m).choose (r - m) ≤ 2 ^ D :=
      le_trans (Nat.choose_le_two_pow _ _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc (winCoeff D j r).natAbs * (D - m).choose (r - m)
        ≤ ((D + 1) * 2 ^ (3 * D)) * 2 ^ D := Nat.mul_le_mul h1 h2
      _ = (D + 1) * 2 ^ (4 * D) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          ring
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ hterm) ?_
  rw [smul_eq_mul, Nat.card_Icc, sq, mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

@[blueprint "aux:tuple-layer-coeff-le"
  (statement := /-- For $j\le D$: $|g_j(m)|\le2\,(D+1)^2\,2^{4D}$. -/)]
theorem natAbs_layerCoeff_le (D j m : ℕ) (hj : j ≤ D) :
    (layerCoeff D j m).natAbs ≤ 2 * ((D + 1) ^ 2 * 2 ^ (4 * D)) := by
  rcases j with _ | j
  · have h : layerCoeff D 0 m = swapCoeff D 0 m := rfl
    rw [h]
    exact le_trans (natAbs_swapCoeff_le D 0 m hj) (Nat.le_mul_of_pos_left _ (by norm_num))
  · have h : layerCoeff D (j + 1) m = swapCoeff D (j + 1) m - swapCoeff D j m := rfl
    rw [h, two_mul]
    exact le_trans (Int.natAbs_sub_le _ _)
      (Nat.add_le_add (natAbs_swapCoeff_le D (j + 1) m hj)
        (natAbs_swapCoeff_le D j m (by omega)))

@[blueprint "aux:tuple-entry-norm-le"
  (statement := /-- \textbf{The entry norm is singly exponential in $D$}:
    $E_D\le2^{7D+1}$. (A crude bound by the triangle inequality; by computation
    $E_D=2^{\lceil D/2\rceil}$ for $D\le14$. The paper: ``the sum of the absolute values of
    its tagged coefficients is at most $2^{O((d+1)^2)}$''.) (Tested: T3.2.) -/)]
theorem entryNorm_le (D : ℕ) : entryNorm D ≤ 2 ^ (7 * D + 1) := by
  unfold entryNorm
  refine max_le Nat.one_le_two_pow (Finset.sup_le fun m _ => ?_)
  have h1 : ∑ j ∈ Finset.range (D + 1), (layerCoeff D j m).natAbs
      ≤ (D + 1) * (2 * ((D + 1) ^ 2 * 2 ^ (4 * D))) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      natAbs_layerCoeff_le D j m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) ?_
    rw [Finset.card_range, smul_eq_mul]
  refine le_trans h1 ?_
  have hD : D + 1 ≤ 2 ^ D := Nat.lt_two_pow_self
  calc (D + 1) * (2 * ((D + 1) ^ 2 * 2 ^ (4 * D)))
      ≤ 2 ^ D * (2 * ((2 ^ D) ^ 2 * 2 ^ (4 * D))) :=
        Nat.mul_le_mul hD (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD 2)))
    _ = 2 ^ (7 * D + 1) := by
        rw [← pow_mul, pow_succ]
        ring_nf

@[blueprint "aux:tuple-orbit-bound-le"
  (statement := /-- \textbf{The coefficient bound of an orbit, closed form}:
    $\mathrm{ob}(D)=q!\,E_D^{\,q}\le2^{(8D+1)q}$, $q=2^D$: every coefficient of the tagged
    determinant of an orbit and of its block factors has at most $(8D+1)\,q$ magnitude bits.
    (The paper: $O(q_\omega(d+1)^2)$ bits.) (Tested: T3.2.) -/)]
theorem orbitBound_le (D : ℕ) : orbitBound D ≤ 2 ^ ((8 * D + 1) * 2 ^ D) := by
  unfold orbitBound
  calc (2 ^ D).factorial * entryNorm D ^ 2 ^ D
      ≤ (2 ^ D) ^ (2 ^ D) * (2 ^ (7 * D + 1)) ^ 2 ^ D :=
        Nat.mul_le_mul (Nat.factorial_le_pow _) (Nat.pow_le_pow_left (entryNorm_le D) _)
    _ = 2 ^ ((8 * D + 1) * 2 ^ D) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring

end Kernel

/-! ## The block weights -/

namespace Atlas

namespace Atlas

open Kernel

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E]

@[blueprint "aux:tuple-block-term-le"
  (statement := /-- The factor of an orbit $\omega$ in a physical block is bounded by
    $\mathrm{ob}(d_\omega)$: if the direction is active in $\omega$ the two letters differ and
    at most one of the two scalars occurs; if it is not active the second scalar is $1$. -/)]
theorem natAbs_blockTerm_le (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) (ω : A.Orbit) :
    (A.blockTerm π s g lam ρ x y ω).natAbs ≤ orbitBound (A.orbitDim ω) := by
  unfold blockTerm
  rw [Int.natAbs_mul]
  have hb := fun b => natAbs_sideCoeff_le (ω.signature.dirIndex s) b (A.rowLabel ω x)
    (A.colLabel ω y) (lam ω) (ρ ω) (π (A.orbitDim ω))
  have h1 := one_le_orbitBound (A.orbitDim ω)
  cases hdi : ω.signature.dirIndex s with
  | none =>
    /-- Step 1 ($s$ not active): the scalar of the larger side is $1$. -/
    have htrue : sideCoeff (A.orbitDim ω) none true (A.rowLabel ω x) (A.colLabel ω y)
        (lam ω) (ρ ω) (π (A.orbitDim ω)) = 1 := rfl
    have hfalse := hb false
    rw [hdi] at hfalse
    rw [htrue, ite_self, Int.natAbs_one, mul_one]
    by_cases hg : (ω.signature s).inf = g
    · rw [ite_eq_left hg]
      exact hfalse
    · rw [ite_eq_right hg, Int.natAbs_one]
      exact h1
  | some i =>
    /-- Step 2 ($s$ active): the two letters differ, so at most one scalar occurs. -/
    have hdir : ω.signature.dir i = s := (Sig.dirIndex_eq_some_iff _ _ _).mp hdi
    have hne : (ω.signature s).inf ≠ (ω.signature s).sup := by
      rw [← hdir]
      exact Sig.cube_inf_ne_sup ω.signature i
    have hf := hb false
    have ht := hb true
    rw [hdi] at hf ht
    by_cases hg : (ω.signature s).inf = g
    · have hg' : ¬ (ω.signature s).sup = g := fun h => hne (hg.trans h.symm)
      rw [ite_eq_left hg, ite_eq_right hg', Int.natAbs_one, mul_one]
      exact hf
    · rw [ite_eq_right hg, Int.natAbs_one, one_mul]
      by_cases hg' : (ω.signature s).sup = g
      · rw [ite_eq_left hg']
        exact ht
      · rw [ite_eq_right hg', Int.natAbs_one]
        exact h1

@[blueprint "aux:tuple-block-weight-le"
  (statement := /-- \textbf{The block weights are bounded.} For every family of
    permutations, direction $s$, letter $g$, index $\lambda$, record $\rho$ and assignment
    $X$:
    $$|\mathrm{wt}_{s,g}(\lambda,\rho;X)|\le\mathrm{wb}
      =\prod_\omega q_\omega!\,E_{d_\omega}^{\,q_\omega}.$$ (Tested: T2.4.) -/)]
theorem abs_blockWeight_le (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) :
    |A.blockWeight π s g lam ρ x y| ≤ (A.weightBound : ℤ) := by
  have h : (A.blockWeight π s g lam ρ x y).natAbs ≤ A.weightBound := by
    have hprod : (∏ ω, A.blockTerm π s g lam ρ x y ω).natAbs
        = ∏ ω, (A.blockTerm π s g lam ρ x y ω).natAbs := map_prod Int.natAbsHom _ Finset.univ
    unfold blockWeight weightBound
    rw [hprod]
    exact Finset.prod_le_prod fun ω _ => A.natAbs_blockTerm_le π s g lam ρ x y ω
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

omit [Fintype E] in
@[blueprint "aux:tuple-weight-bound-le"
  (statement := /-- \textbf{The weight bound, closed form}:
    $\mathrm{wb}=\prod_\omega\mathrm{ob}(d_\omega)\le2^{(8d+1)N}$, $N$ the number of cells
    (because $\sum_\omega q_\omega=N$ and $d_\omega\le d$). (Tested: T3.2.) -/)]
theorem weightBound_le (A : Atlas G d L) : A.weightBound ≤ 2 ^ ((8 * d + 1) * A.numCells) := by
  unfold weightBound
  calc ∏ ω : A.Orbit, orbitBound (A.orbitDim ω)
      ≤ ∏ ω : A.Orbit, 2 ^ ((8 * d + 1) * 2 ^ A.orbitDim ω) :=
        Finset.prod_le_prod fun ω _ => le_trans (orbitBound_le _)
          (Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_right _ (by have := orbitDim_le A ω; omega)))
    _ = 2 ^ ((8 * d + 1) * A.numCells) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_two_pow_orbitDim]

@[blueprint "aux:tuple-block-weight-bits"
  (statement := /-- \textbf{Bit size of the block weights.} For every family of
    permutations, direction, letter, index, record and assignment,
    $|\mathrm{wt}_{s,g}(\lambda,\rho;X)|\le2^{(8d+1)N}$: a determinantal weight of a physical
    block has at most $(8d+1)N$ magnitude bits. (The paper: ``$O(TN(d+1)^2)$ bits for such a
    product'' of $T$ copies.) (Tested: T2.4, T3.2.) -/)]
theorem abs_blockWeight_le_two_pow (A : Atlas G d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (g : Fin L)
    (lam : A.Index) (ρ : A.Record) (x y : E → Bool) :
    |A.blockWeight π s g lam ρ x y| ≤ 2 ^ ((8 * d + 1) * A.numCells) := by
  refine le_trans (A.abs_blockWeight_le π s g lam ρ x y) ?_
  exact_mod_cast A.weightBound_le

end Atlas

end Atlas

end TC0SubExp
