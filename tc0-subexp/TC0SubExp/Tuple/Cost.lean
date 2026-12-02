import TC0SubExp.Tuple.Weight
import TC0SubExp.Lift.TupleReads

/-!
# The cost of a tuple representation (`eq:tuplecost`) and the good direction

* `Network.size_tupleRep_le_bound`: in every direction `s` and for every `J ≥ R_s`, the
  explicit size of the representation of a tuple contraction is at most
  `A.tupleSizeBound c k J` (natural numbers; no hypothesis on the weights any more: their bit
  size `(8d + 1) N` is proved in `TC0SubExp.Tuple.Weight`);
* `Atlas.tupleSizeBound_le_real`, `Kernel.sum_choose_mul_two_pow_le_pow`: the closed forms in
  real numbers, with `η = (1 + 1/L)/2`, `M⁺ = M + c K²`, `T = 2^k`:
  `SB ≤ 2^{T M⁺ η^d (d² + 3d)} · (2eTN/J)^J · (1 + L 2^{2M⁺/L}) · ((T-1) 2M⁺/L + T(8d+1)N + 2)`;
* `Network.tuple_cost` (`lem:tuple-cost`): the explicit form of `eq:tuplecost`;
* `Network.tuple_direction` (`lem:tuple-direction`): every tuple has a direction `s` with
  `R_s ≤ J := ⌊2TN/√d⌋` for the tuple and its two halves; in that direction the tuple and both
  its halves have representations of size at most `SB(c, k, J)`, and
  `SB(c, k, J) ≤ 2^{T M⁺ η^d (d² + 3d)} · (e√d)^{2TN/√d} · …` (`Atlas.goodSizeBound_le_real`);
* `Network.lift_level_sem`: every level `H_i` of the square lifting of the network is a flat
  sum of at most `2^{T_i #orb (d² + 3d)}` representations of size at most `SB(c, r - i, J_i)`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Kernel

@[blueprint "aux:tuple-binom-entropy-general"
  (statement := /-- \textbf{Crossing rows and pins, closed form.} For $0\le J\le2n$:
    $$\sum_{j\le J}\binom nj2^j\le\Bigl(\frac{2e\,n}{J}\Bigr)^{J}$$
    (the right-hand side is $1$ for $J=0$). With $n=TN$ this is the term
    $J\log(eTN/\max(1,J))$ of \texttt{eq:tuplecost}, up to the constant $2$ inside the
    logarithm. (Tested: T3.3.) -/)]
theorem sum_choose_mul_two_pow_le_pow (n J : ℕ) (hJ : J ≤ 2 * n) :
    ((∑ j ∈ Finset.range (J + 1), n.choose j * 2 ^ j : ℕ) : ℝ)
      ≤ (2 * Real.exp 1 * n / J) ^ J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ0
  · simp
  · have hJr : (0 : ℝ) < J := by exact_mod_cast hJ0
    have hn : (0 : ℝ) < n := by
      have h : 0 < n := by omega
      exact_mod_cast h
    have hs : (1 : ℝ) ≤ 2 * n / J := by
      rw [le_div_iff₀ hJr, one_mul]
      exact_mod_cast hJ
    have h := sum_choose_mul_two_pow_le_exp n J (2 * (n : ℝ) / J) hs
    have h2 : 2 * (n : ℝ) / (2 * n / J) = J := by field_simp
    have h3 : Real.exp (J : ℝ) = Real.exp 1 ^ J := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h2, h3, ← mul_pow] at h
    refine le_trans h (le_of_eq ?_)
    congr 1
    ring

end Kernel

namespace Atlas

namespace Atlas

open Kernel Lift

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E]

@[blueprint "aux:tuple-size-bound-mono-depth"
  (statement := /-- The size bound is monotone in the depth:
    $\mathrm{SB}(c,k,J)\le\mathrm{SB}(c,k+1,J)$. (Tested: T3.4.) -/)]
theorem tupleSizeBound_mono_depth (A : Atlas G d L) (c k J : ℕ) :
    A.tupleSizeBound c k J ≤ A.tupleSizeBound c (k + 1) J := by
  have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
  unfold tupleSizeBound
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) le_rfl) ?_
  · exact Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  · exact Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_right _ (Nat.choose_le_choose j (Nat.mul_le_mul_right _ h2))
  · exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h2 1))
        (Nat.mul_le_mul_right _ h2)) 2

@[blueprint "aux:tuple-size-bound-mono-budget"
  (statement := /-- The size bound is monotone in the crossing budget:
    $\mathrm{SB}(c,k,J)\le\mathrm{SB}(c,k,J')$ for $J\le J'$. (Tested: T3.4.) -/)]
theorem tupleSizeBound_mono_budget (A : Atlas G d L) (c k : ℕ) {J J' : ℕ} (h : J ≤ J') :
    A.tupleSizeBound c k J ≤ A.tupleSizeBound c k J' := by
  unfold tupleSizeBound
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

@[blueprint "aux:tuple-size-bound-real"
  (statement := /-- \textbf{The size bound in closed form.} In an atlas bounded with the
    constant $c$, with $L\ge1$, $\eta=(1+1/L)/2$, $M^+=M+cK^2$ and $T=2^k$:
    $$\mathrm{SB}(c,k,J)\le 2^{\,T M^+\eta^d(d^2+3d)}\cdot
      \sum_{j\le J}\binom{TN}j2^j\cdot\bigl(1+L\,2^{2M^+/L}\bigr)\cdot
      \Bigl((T-1)\frac{2M^+}{L}+T(8d+1)N+2\Bigr)$$
    (the number of orbits is at most $M^+\eta^d$, and the floor is removed). -/)]
theorem tupleSizeBound_le_real (A : Atlas G d L) {c : ℕ} (hA : A.Bounded c) (hL : 0 < L)
    (k J : ℕ) :
    (A.tupleSizeBound c k J : ℝ)
      ≤ (2 : ℝ) ^ ((2 : ℝ) ^ k * A.wiresPad c * ((1 + 1 / (L : ℝ)) / 2) ^ d
            * ((d : ℝ) ^ 2 + 3 * d))
        * ((∑ j ∈ Finset.range (J + 1), (2 ^ k * A.numCells).choose j * 2 ^ j : ℕ) : ℝ)
        * (1 + L * (2 : ℝ) ^ (2 * (A.wiresPad c : ℝ) / L))
        * (((2 : ℝ) ^ k - 1) * (2 * (A.wiresPad c : ℝ) / L)
            + (2 : ℝ) ^ k * ((8 * d + 1) * A.numCells) + 2) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpad : (A.wiresPad c : ℝ) = (Fintype.card E : ℝ) + c * ((L : ℝ) ^ d) ^ 2 := by
    unfold wiresPad
    push_cast
    ring
  /-- Step 1: the number of orbits is at most $M^+\eta^d$. -/
  have horb : (A.numOrbits : ℝ) ≤ A.wiresPad c * ((1 + 1 / (L : ℝ)) / 2) ^ d := by
    rw [hpad]
    exact hA.numOrbits_le_real hL
  have hβ : ((2 * A.wiresPad c / L : ℕ) : ℝ) ≤ 2 * (A.wiresPad c : ℝ) / L := by
    have h := Nat.cast_div_le (α := ℝ) (m := 2 * A.wiresPad c) (n := L)
    push_cast at h
    exact h
  have hT1 : (((2 ^ k - 1 : ℕ) : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  /-- Step 2: the four factors. -/
  have hF1 : ((2 ^ (2 ^ k * A.numOrbits * (d ^ 2 + 3 * d)) : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((2 : ℝ) ^ k * A.wiresPad c * ((1 + 1 / (L : ℝ)) / 2) ^ d
            * ((d : ℝ) ^ 2 + 3 * d)) := by
    have hexp : ((2 ^ k * A.numOrbits * (d ^ 2 + 3 * d) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ k * A.wiresPad c * ((1 + 1 / (L : ℝ)) / 2) ^ d
            * ((d : ℝ) ^ 2 + 3 * d) := by
      push_cast
      have h0 : (0 : ℝ) ≤ (d : ℝ) ^ 2 + 3 * d := by positivity
      have h1 : (2 : ℝ) ^ k * (A.numOrbits : ℝ)
          ≤ (2 : ℝ) ^ k * (A.wiresPad c * ((1 + 1 / (L : ℝ)) / 2) ^ d) :=
        mul_le_mul_of_nonneg_left horb (by positivity)
      calc (2 : ℝ) ^ k * (A.numOrbits : ℝ) * ((d : ℝ) ^ 2 + 3 * d)
          ≤ (2 : ℝ) ^ k * (A.wiresPad c * ((1 + 1 / (L : ℝ)) / 2) ^ d)
              * ((d : ℝ) ^ 2 + 3 * d) := mul_le_mul_of_nonneg_right h1 h0
        _ = _ := by ring
    calc ((2 ^ (2 ^ k * A.numOrbits * (d ^ 2 + 3 * d)) : ℕ) : ℝ)
        = (2 : ℝ) ^ ((2 ^ k * A.numOrbits * (d ^ 2 + 3 * d) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          push_cast
          rfl
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hF3 : ((1 + L * 2 ^ (2 * A.wiresPad c / L) : ℕ) : ℝ)
      ≤ 1 + L * (2 : ℝ) ^ (2 * (A.wiresPad c : ℝ) / L) := by
    have h : ((2 ^ (2 * A.wiresPad c / L) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (2 * (A.wiresPad c : ℝ) / L) := by
      calc ((2 ^ (2 * A.wiresPad c / L) : ℕ) : ℝ)
          = (2 : ℝ) ^ ((2 * A.wiresPad c / L : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            push_cast
            rfl
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ
    push_cast
    have h' := mul_le_mul_of_nonneg_left h hLr.le
    push_cast at h'
    linarith
  have hF4 : (((2 ^ k - 1) * (2 * A.wiresPad c / L)
        + 2 ^ k * ((8 * d + 1) * A.numCells) + 2 : ℕ) : ℝ)
      ≤ ((2 : ℝ) ^ k - 1) * (2 * (A.wiresPad c : ℝ) / L)
          + (2 : ℝ) ^ k * ((8 * d + 1) * A.numCells) + 2 := by
    have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
      have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num)
      linarith
    have h := mul_le_mul_of_nonneg_left hβ hT0
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hT1]
    push_cast
    linarith
  /-- Step 3: multiply. -/
  unfold tupleSizeBound
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hS0 : (0 : ℝ)
      ≤ ((∑ j ∈ Finset.range (J + 1), (2 ^ k * A.numCells).choose j * 2 ^ j : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hF1 hS0) hF3
    (Nat.cast_nonneg _) (mul_nonneg (by positivity) hS0)) hF4 (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) hS0) (by positivity))

omit [Fintype E] in
@[blueprint "aux:tuple-good-budget-le"
  (statement := /-- $J_k=\lfloor2TN/\sqrt d\rfloor\le2TN$ for $d\ge1$, $T=2^k$. -/)]
theorem goodBudget_le (A : Atlas G d L) (hd : 0 < d) (k : ℕ) :
    A.goodBudget k ≤ 2 * (2 ^ k * A.numCells) := by
  unfold goodBudget
  have hs : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hd
  have h : 2 * ((2 ^ k * A.numCells : ℕ) : ℝ) / Real.sqrt d
      ≤ ((2 * (2 ^ k * A.numCells) : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    nlinarith [show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ k * A.numCells) by positivity]
  exact Nat.floor_le_of_le h

@[blueprint "aux:tuple-good-size-bound-real"
  (statement := /-- \textbf{The size bound in a good direction, closed form.} In an atlas
    bounded with the constant $c$, with $d,L\ge1$, $\eta=(1+1/L)/2$, $M^+=M+cK^2$, $T=2^k$
    and $J_k=\lfloor2TN/\sqrt d\rfloor$:
    $$\mathrm{SB}(c,k,J_k)\le 2^{\,T M^+\eta^d(d^2+3d)}\cdot
      (e\sqrt d)^{2TN/\sqrt d}\cdot\bigl(1+L\,2^{2M^+/L}\bigr)\cdot
      \Bigl((T-1)\frac{2M^+}{L}+T(8d+1)N+2\Bigr).$$ (Tested: T3.3.) -/)]
theorem goodSizeBound_le_real (A : Atlas G d L) {c : ℕ} (hA : A.Bounded c) (hd : 0 < d)
    (hL : 0 < L) (k : ℕ) :
    (A.tupleSizeBound c k (A.goodBudget k) : ℝ)
      ≤ (2 : ℝ) ^ ((2 : ℝ) ^ k * A.wiresPad c * ((1 + 1 / (L : ℝ)) / 2) ^ d
            * ((d : ℝ) ^ 2 + 3 * d))
        * (Real.exp 1 * Real.sqrt d) ^ (2 * ((2 : ℝ) ^ k * A.numCells) / Real.sqrt d)
        * (1 + L * (2 : ℝ) ^ (2 * (A.wiresPad c : ℝ) / L))
        * (((2 : ℝ) ^ k - 1) * (2 * (A.wiresPad c : ℝ) / L)
            + (2 : ℝ) ^ k * ((8 * d + 1) * A.numCells) + 2) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum := sum_choose_mul_two_pow_le (2 ^ k * A.numCells) d hd
  have hcast : ((2 ^ k * A.numCells : ℕ) : ℝ) = (2 : ℝ) ^ k * A.numCells := by push_cast; ring
  rw [hcast] at hsum
  have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
    have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num)
    linarith
  refine le_trans (A.tupleSizeBound_le_real hA hL k (A.goodBudget k)) ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (by positivity)
  unfold goodBudget
  rw [hcast]
  exact hsum

end Atlas

end Atlas

namespace Network

open Kernel Atlas Lift

variable {U V E : Type*} {d L : ℕ} [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]

@[blueprint "aux:tuple-size-le-bound"
  (statement := /-- \textbf{Size of a tuple representation.} In an atlas bounded with the
    constant $c$, for a tuple $\boldsymbol\lambda$ of $T=2^k$ indices of the sharp index
    set, \emph{every} direction $s$ and every $J\ge R_s(\boldsymbol\lambda)$, the explicit
    size of the representation of the tuple contraction in the direction $s$ is at most
    $\mathrm{SB}(c,k,J)$. (Tested: T2.6.) -/)]
theorem size_tupleRep_le_bound (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) {c : ℕ}
    (hA : A.Bounded c) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length)
    (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) (Jb : ℕ)
    (hJ : readBudget A.readVec lam s ≤ Jb) :
    (N.tupleRep A π s Bs lam).size ≤ A.tupleSizeBound c Bs.length Jb :=
  N.size_tupleRep_le A hA π s Bs lam hlam Jb hJ ((8 * d + 1) * A.numCells)
    (fun p ρ _ g x y => A.abs_blockWeight_le_two_pow π s g (lam p) ρ x y)

@[blueprint "aux:tuple-width-le-bound"
  (statement := /-- \textbf{Width of a tuple representation, closed form.} In an atlas
    bounded with the constant $c$, in every direction and for every tuple of $T=2^k$ indices,
    the width of the representation of the tuple contraction is at most
    $(T-1)\lfloor2M^+/L\rfloor+T(8d+1)N+1$: all the integers of the representation have
    polynomially many bits (``all widths are polynomial in the charged size''). -/)]
theorem width_tupleRep_le_bound (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) {c : ℕ}
    (hA : A.Bounded c) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length) :
    (N.tupleRep A π s Bs lam).width
      ≤ (2 ^ Bs.length - 1) * (2 * A.wiresPad c / L)
        + 2 ^ Bs.length * ((8 * d + 1) * A.numCells) + 1 :=
  N.width_tupleRep_le A π s Bs lam ((8 * d + 1) * A.numCells) _
    (fun p ρ _ g x y => A.abs_blockWeight_le_two_pow π s g (lam p) ρ x y)
    (fun g => A.summedBits_le_pad hA s Bs g)

@[blueprint "aux:tuple-terminal-size"
  (statement := /-- \textbf{Size of the terminal representation.} In an atlas bounded with
    the constant $c$, for an index $\lambda$ of the sharp index set, every direction $s$ and
    every $J\ge r_s(\lambda)$, the terminal representation $G_{r,\lambda}$ in the direction
    $s$ has size at most $\mathrm{SB}(c,0,J)$ (the case $T=1$ of the size bound). -/)]
theorem size_terminalRep_le_bound (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    {c : ℕ} (hA : A.Bounded c) (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (s : Fin d) (lam : A.Index) (hlam : lam ∈ A.globalIndex A.sharpCut) (Jb : ℕ)
    (hJ : A.readVec lam s ≤ Jb) :
    (N.terminalRep A π s lam).size ≤ A.tupleSizeBound c 0 Jb := by
  have hcard : Fintype.card (A.records s lam)
      ≤ 2 ^ (2 ^ 0 * A.numOrbits * (d ^ 2 + 3 * d))
        * ∑ j ∈ Finset.range (Jb + 1), (2 ^ 0 * A.numCells).choose j * 2 ^ j := by
    simp only [pow_zero, one_mul]
    rw [Fintype.card_coe, mul_comm]
    exact le_trans (A.card_records_le A.sharpCut s lam hlam Jb hJ)
      (Nat.mul_le_mul_left _ A.prod_alloc_sharp_le)
  have hwidth : (N.terminalRep A π s lam).width ≤ (8 * d + 1) * A.numCells + 1 := by
    rw [BlockProduct.width_le_iff]
    refine ⟨fun ρ => ?_, fun ρ g a => ?_⟩
    · have h := N.coeffBound_terminalRep A π s lam ρ
      have h1 : (((N.terminalRep A π s lam).coeff ρ).natAbs : ℤ) ≤ 1 := by
        rw [Int.natCast_natAbs]
        exact h
      have h2 : ((N.terminalRep A π s lam).coeff ρ).natAbs ≤ 1 := by exact_mod_cast h1
      exact lt_of_le_of_lt h2 (Nat.one_lt_two_pow (by omega))
    · have h : |(N.terminalRep A π s lam).tab ρ g a| ≤ 2 ^ ((8 * d + 1) * A.numCells) :=
        le_trans (N.abs_blockLeaf_le A π s lam ρ.1 g _)
          (A.abs_blockWeight_le_two_pow π s g lam ρ.1 _ _)
      have h1 : (((N.terminalRep A π s lam).tab ρ g a).natAbs : ℤ)
          ≤ 2 ^ ((8 * d + 1) * A.numCells) := by
        rw [Int.natCast_natAbs]
        exact h
      have h2 : ((N.terminalRep A π s lam).tab ρ g a).natAbs
          ≤ 2 ^ ((8 * d + 1) * A.numCells) := by exact_mod_cast h1
      exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  unfold BlockProduct.size Atlas.Atlas.tupleSizeBound
  refine Nat.mul_le_mul
    (Nat.mul_le_mul hcard (Nat.add_le_add_left (A.cells_physLayout_le hA s) 1)) ?_
  simp only [pow_zero, Nat.sub_self, zero_mul, zero_add, one_mul]
  omega

@[blueprint "lem:tuple-cost"
  (statement := /-- \textbf{The cost of a tuple representation} (the explicit form of
    \texttt{eq:tuplecost}). Let the atlas (words in $[L]^d$, $L\ge1$, $N$ cells) be bounded
    with the constant $c$, $M^+=M+cK^2$, $\eta=(1+1/L)/2$, and let $\boldsymbol\lambda$ be a
    tuple of $T=2^k$ indices of the sharp index set. For \emph{every} direction $s$ and
    every $J$ with $R_s(\boldsymbol\lambda)\le J\le2TN$, the representation
    $R_s(\boldsymbol\lambda)$ of the tuple contraction satisfies
    $$\mathrm{size}\le\mathrm{SB}(c,k,J)\le 2^{\,T M^+\eta^d(d^2+3d)}\cdot
      \Bigl(\frac{2e\,TN}{J}\Bigr)^{J}\cdot\bigl(1+L\,2^{2M^+/L}\bigr)\cdot
      \Bigl((T-1)\frac{2M^+}{L}+T(8d+1)N+2\Bigr),$$
    that is $\log_2\mathrm{size}\le TM^+\eta^d(d^2+3d)+J\log_2(2eTN/J)+2M^+/L
    +\log_2(L+1)+\log_2\mathrm{poly}(T,M^+,N,d)$: the first three terms of the exponent of
    \texttt{eq:tuplecost}. The size is the number of bits of all coefficients and table
    entries; the fourth term $2^d(d+1)^2$ of \texttt{eq:tuplecost} and the factor $T$ of its
    third term only concern the construction time (the Leibniz expansions of the orbit
    determinants and the sums over the summed bits), not the size. (Tested: T2.6, T3.3.) -/)]
theorem tuple_cost (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) {c : ℕ}
    (hA : A.Bounded c) (hL : 0 < L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length)
    (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) (Jb : ℕ)
    (hJ : readBudget A.readVec lam s ≤ Jb) (hJ2 : Jb ≤ 2 * (2 ^ Bs.length * A.numCells)) :
    (N.tupleRep A π s Bs lam).size ≤ A.tupleSizeBound c Bs.length Jb ∧
    (A.tupleSizeBound c Bs.length Jb : ℝ)
      ≤ (2 : ℝ) ^ ((2 : ℝ) ^ Bs.length * A.wiresPad c * ((1 + 1 / (L : ℝ)) / 2) ^ d
            * ((d : ℝ) ^ 2 + 3 * d))
        * (2 * Real.exp 1 * ((2 : ℝ) ^ Bs.length * A.numCells) / Jb) ^ Jb
        * (1 + L * (2 : ℝ) ^ (2 * (A.wiresPad c : ℝ) / L))
        * (((2 : ℝ) ^ Bs.length - 1) * (2 * (A.wiresPad c : ℝ) / L)
            + (2 : ℝ) ^ Bs.length * ((8 * d + 1) * A.numCells) + 2) := by
  refine ⟨?_, ?_⟩
  · /-- Step 1: the number of terms (allocations, crossing rows and pins over the $TN$ cells
    of the copies), the number of table entries of a term (the retained bits of a block),
    and the width (the summed bits of a block and the bit size of the weights). -/
    exact N.size_tupleRep_le_bound A hA π s Bs lam hlam Jb hJ
  · /-- Step 2: the closed forms: $\#\text{orbits}\le M^+\eta^d$ and
    $\sum_{j\le J}\binom{TN}j2^j\le(2eTN/J)^J$. -/
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have hsum := sum_choose_mul_two_pow_le_pow (2 ^ Bs.length * A.numCells) Jb hJ2
    have hcast : ((2 ^ Bs.length * A.numCells : ℕ) : ℝ) = (2 : ℝ) ^ Bs.length * A.numCells := by
      push_cast
      ring
    rw [hcast] at hsum
    have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ Bs.length - 1 := by
      have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := Bs.length) (by norm_num)
      linarith
    refine le_trans (A.tupleSizeBound_le_real hA hL Bs.length Jb) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)) (by positivity)

/-! ## The good direction -/

omit [Fintype U] [Fintype V] [Fintype E] [DecidableEq E] in
@[blueprint "aux:tuple-exists-good-dir"
  (statement := /-- \textbf{A good direction for a tuple} (\texttt{lem:tuple} (i), with the
    floor). For $d\ge1$ and a tuple $\boldsymbol\lambda$ of $T=2^k$ indices of the sharp index
    set there is a direction $s$ with
    $R_s(\boldsymbol\lambda)\le J_k=\lfloor2TN/\sqrt d\rfloor$. -/)]
theorem exists_dir_readBudget_le_goodBudget {G : Bigraph U V E} (A : Atlas.Atlas G d L)
    (hd : 0 < d) {k : ℕ} (lam : Tuple A.Index k)
    (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) :
    ∃ s : Fin d, readBudget A.readVec lam s ≤ A.goodBudget k := by
  obtain ⟨s, hs, -⟩ := Atlas.Atlas.exists_dir_tuple_readBudget_le_sqrt.{0} A hd lam hlam
  refine ⟨s, Nat.le_floor ?_⟩
  rw [Leaf.card] at hs
  refine le_trans hs (le_of_eq ?_)
  push_cast
  ring

@[blueprint "lem:tuple-direction"
  (statement := /-- \textbf{A good direction for a tuple and its halves}
    (\texttt{lem:tuple} (i)--(iii) as used in \texttt{lem:lift}). Let the atlas (words in
    $[L]^d$, $d\ge1$) be bounded with the constant $c$, $\pi$ a family of adapted
    permutations, $D_1,D_2,\dots,D_{k+1}$ descent blocks, $T=2^{k+1}$, and
    $\boldsymbol\lambda$ a tuple of $T$ indices of the sharp index set with halves
    $\boldsymbol\lambda_L,\boldsymbol\lambda_R$. There is a direction $s$ such that, with
    $J:=\lfloor2TN/\sqrt d\rfloor$:
    \begin{enumerate}
    \item $R_s(\boldsymbol\lambda)\le J$, $R_s(\boldsymbol\lambda_L)\le J$ and
      $R_s(\boldsymbol\lambda_R)\le J$ (heredity, with the length $T$ of the parent);
    \item the representations in the direction $s$ of the parent (over
      $D_1,\dots,D_{k+1}$) and of both children (over $D_2,\dots,D_{k+1}$) represent the
      three tuple contractions;
    \item all three have size at most $\mathrm{SB}(c,k+1,J)$;
    \item the parent identity \texttt{eq:parent}:
      $G_{\boldsymbol\lambda}(\xi)=\sum_{a\in\{0,1\}^{D_1}}
      G_{\boldsymbol\lambda_L}(\xi,a)\,G_{\boldsymbol\lambda_R}(\xi,a)$.
    \end{enumerate}
    So the three representations live in one layout (the physical blocks of $s$), which is
    what the common-layout certificate of \texttt{eq:parent} needs. (Tested: T2.1, T2.2 and
    T5.1 of the lifting part.) -/)]
theorem tuple_direction (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) {c : ℕ}
    (hA : A.Bounded c) (hd : 0 < d)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E)))
    (lam : Tuple A.Index (S :: Bs).length) (hlam : ∀ p, lam p ∈ A.globalIndex A.sharpCut) :
    ∃ s : Fin d,
      (readBudget A.readVec lam s ≤ A.goodBudget (Bs.length + 1) ∧
        readBudget A.readVec (Tuple.left lam) s ≤ A.goodBudget (Bs.length + 1) ∧
        readBudget A.readVec (Tuple.right lam) s ≤ A.goodBudget (Bs.length + 1)) ∧
      ((∀ ξ, (N.tupleRep A π s (S :: Bs) lam).eval ξ
          = N.tupleContraction A (S :: Bs) lam ξ) ∧
        (∀ ξ, (N.tupleRep A π s Bs (Tuple.left lam)).eval ξ
          = N.tupleContraction A Bs (Tuple.left lam) ξ) ∧
        (∀ ξ, (N.tupleRep A π s Bs (Tuple.right lam)).eval ξ
          = N.tupleContraction A Bs (Tuple.right lam) ξ)) ∧
      ((N.tupleRep A π s (S :: Bs) lam).size
          ≤ A.tupleSizeBound c (Bs.length + 1) (A.goodBudget (Bs.length + 1)) ∧
        (N.tupleRep A π s Bs (Tuple.left lam)).size
          ≤ A.tupleSizeBound c (Bs.length + 1) (A.goodBudget (Bs.length + 1)) ∧
        (N.tupleRep A π s Bs (Tuple.right lam)).size
          ≤ A.tupleSizeBound c (Bs.length + 1) (A.goodBudget (Bs.length + 1))) ∧
      ∀ ξ, N.tupleContraction A (S :: Bs) lam ξ
        = ∑ a : S → Bool, N.tupleContraction A Bs (Tuple.left lam) (extendBy S ξ a)
            * N.tupleContraction A Bs (Tuple.right lam) (extendBy S ξ a) := by
  /-- Step 1: a direction with $R_s(\boldsymbol\lambda)\le2TN/\sqrt d$ (the average over the
  directions of the total read $\le T\cdot2N\sqrt d$); the halves have smaller read
  budgets. -/
  obtain ⟨s, hs⟩ := exists_dir_readBudget_le_goodBudget A hd (k := Bs.length + 1) lam hlam
  have hsL : readBudget A.readVec (Tuple.left lam) s ≤ A.goodBudget (Bs.length + 1) :=
    le_trans (readBudget_left_le A.readVec lam s) hs
  have hsR : readBudget A.readVec (Tuple.right lam) s ≤ A.goodBudget (Bs.length + 1) :=
    le_trans (readBudget_right_le A.readVec lam s) hs
  have hlamL : ∀ p, Tuple.left lam p ∈ A.globalIndex A.sharpCut := fun p => hlam (Sum.inl p)
  have hlamR : ∀ p, Tuple.right lam p ∈ A.globalIndex A.sharpCut := fun p => hlam (Sum.inr p)
  refine ⟨s, ⟨hs, hsL, hsR⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun ξ => rfl⟩
  · /-- Step 2: the representations in the direction $s$ (they exist in every direction). -/
    exact fun ξ => N.eval_tupleRep A π hπ s (S :: Bs) lam ξ
  · exact fun ξ => N.eval_tupleRep A π hπ s Bs (Tuple.left lam) ξ
  · exact fun ξ => N.eval_tupleRep A π hπ s Bs (Tuple.right lam) ξ
  · /-- Step 3: the sizes; the bound of the children (length $T/2$, budget $J$) is at most
    the bound of the parent. -/
    exact N.size_tupleRep_le_bound A hA π s (S :: Bs) lam hlam _ hs
  · exact le_trans (N.size_tupleRep_le_bound A hA π s Bs (Tuple.left lam) hlamL _ hsL)
      (A.tupleSizeBound_mono_depth c Bs.length _)
  · exact le_trans (N.size_tupleRep_le_bound A hA π s Bs (Tuple.right lam) hlamR _ hsR)
      (A.tupleSizeBound_mono_depth c Bs.length _)

@[blueprint "aux:tuple-lift-level"
  (statement := /-- \textbf{A level of the square lifting of a network, with sizes}
    (Lemma \texttt{lem:lift}, semantic content, for the network). Let the atlas (words in
    $[L]^d$, $d\ge1$) be bounded with the constant $c$, $\Lambda$ the sharp index set, $\pi$
    a family of adapted permutations, $B_1,\dots,B_r$ descent blocks, $0\le i\le r$,
    $T_i=2^{r-i}$ and $J_i=\lfloor2T_iN/\sqrt d\rfloor$. There is a choice
    $\boldsymbol\lambda\mapsto s(\boldsymbol\lambda)$ of a direction for every tuple
    $\boldsymbol\lambda\in\Lambda^{T_i}$ such that
    \begin{enumerate}
    \item $H_i(\xi)=\sum_{\boldsymbol\lambda\in\Lambda^{T_i}}
      \mathrm{eval}\,R_{s(\boldsymbol\lambda)}(\boldsymbol\lambda)(\xi)$ for every $\xi$;
    \item every representation $R_{s(\boldsymbol\lambda)}(\boldsymbol\lambda)$ has size at
      most $\mathrm{SB}(c,r-i,J_i)$;
    \item there are $|\Lambda|^{T_i}\le2^{\,T_i\,\#\mathrm{orb}\,(d^2+3d)}$ tuples.
    \end{enumerate}
    So $H_i$ is a flat sum of at most $2^{T_i\#\mathrm{orb}(d^2+3d)}$ block-product formulas
    of size at most $\mathrm{SB}(c,r-i,J_i)$ each. -/)]
theorem lift_level_sem (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) {c : ℕ}
    (hA : A.Bounded c) (hd : 0 < d)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (Bs : List (Finset (E ⊕ E))) (i : ℕ) :
    ∃ dir : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length → Fin d,
      (∀ ξ, liftLevel N.target Bs i ξ
        = ∑ lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length,
            (N.tupleRep A π (dir lam) (Bs.drop i) (fun p => (lam p).1)).eval ξ) ∧
      (∀ lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length,
        (N.tupleRep A π (dir lam) (Bs.drop i) (fun p => (lam p).1)).size
          ≤ A.tupleSizeBound c (Bs.drop i).length (A.goodBudget (Bs.drop i).length)) ∧
      Fintype.card (Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length)
        ≤ 2 ^ (2 ^ (Bs.length - i) * (A.numOrbits * (d ^ 2 + 3 * d))) := by
  /-- Step 1: a good direction for every tuple. -/
  have hex : ∀ lam : Tuple (A.globalIndex A.sharpCut) (Bs.drop i).length,
      ∃ s : Fin d, readBudget A.readVec (fun p => (lam p).1) s
        ≤ A.goodBudget (Bs.drop i).length :=
    fun lam => exists_dir_readBudget_le_goodBudget A hd (fun p => (lam p).1)
      (fun p => (lam p).2)
  refine ⟨fun lam => Classical.choose (hex lam), fun ξ => ?_, fun lam => ?_, ?_⟩
  · /-- Step 2: the flat sum, for any choice of the directions. -/
    exact N.lift_tuple_sem A π hπ A.sharpCut (fun ω => le_refl _) Bs i _ ξ
  · /-- Step 3: the size of every representation in its good direction. -/
    exact N.size_tupleRep_le_bound A hA π _ (Bs.drop i) (fun p => (lam p).1)
      (fun p => (lam p).2) _ (Classical.choose_spec (hex lam))
  · /-- Step 4: the number of tuples is $|\Lambda|^{T_i}$. -/
    rw [Tuple.card, List.length_drop, Fintype.card_coe]
    calc (A.globalIndex A.sharpCut).card ^ 2 ^ (Bs.length - i)
        ≤ (2 ^ (A.numOrbits * (d ^ 2 + 3 * d))) ^ 2 ^ (Bs.length - i) :=
          Nat.pow_le_pow_left A.card_globalIndex_sharp_le _
      _ = 2 ^ (2 ^ (Bs.length - i) * (A.numOrbits * (d ^ 2 + 3 * d))) := by
          rw [← pow_mul, mul_comm]

end Network

end TC0SubExp
