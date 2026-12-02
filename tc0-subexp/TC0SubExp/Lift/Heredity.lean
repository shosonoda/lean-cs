import TC0SubExp.Lift.Expansion

/-!
# Heredity of the read budget (`lem:tuple` (i)–(ii), abstract form)

For read vectors `r : Λ → ι → ℕ` (a nonnegative read `r lam s` of every index `lam` in every
direction `s`) and a tuple `lam : J → Λ`, the read budget in the direction `s` is
`R_s = ∑ j, r (lam j) s` (`readBudget`).

* `readBudget_comp_le`: the budget of a subtuple (a reindexing along an injective map) is at
  most the budget of the tuple;
* `readBudget_left_add_right`: the budgets of the two halves of a tuple add up;
* `exists_dir_readBudget_le_cast`, `exists_dir_readBudget_le`: if `∑ s, r (lam j) s ≤ W` for
  every entry of the tuple, some direction has `d * R_s ≤ T * W`;
* `tuple_heredity` (`lem:tuple-heredity`), `tuple_heredity_cast`: that direction is good for
  every subtuple, with the bound of the parent;
* `tuple_heredity_halves`: the form used by `lem:lift`, for the tuples of the squaring tree.

The hypothesis is asked only for the entries of the tuple, so that the statements apply to
`Atlas.Atlas.readVec` with `W = ∑ ω, w ω` (`Atlas.sum_readVec_le`, natural numbers) and with
`W = 2 N √d` (`Atlas.sum_readVec_le_sqrt`, real numbers).
-/

namespace TC0SubExp

namespace Lift

open Finset

universe v

variable {Λ ι J : Type*}

/-! ## Monotonicity -/

@[blueprint "aux:lift-read-budget-comp-le"
  (statement := /-- \textbf{Heredity.} The read budget of a subtuple is at most the read
    budget of the tuple: for an injective map $e:J'\to J$ and every direction $s$,
    $R_s(\boldsymbol\lambda\circ e)\le R_s(\boldsymbol\lambda)$ (the reads are nonnegative).
    (Tested: T5.1.) -/)]
theorem readBudget_comp_le {J' : Type*} [Fintype J] [Fintype J'] (r : Λ → ι → ℕ)
    (lam : J → Λ) {e : J' → J} (he : Function.Injective e) (s : ι) :
    readBudget r (lam ∘ e) s ≤ readBudget r lam s := by
  unfold readBudget
  calc ∑ j', r ((lam ∘ e) j') s = ∑ j ∈ Finset.univ.map ⟨e, he⟩, r (lam j) s := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ j, r (lam j) s := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

@[blueprint "aux:lift-read-budget-halves"
  (statement := /-- The read budgets of the halves of a tuple of the squaring tree add up:
    $R_s(\boldsymbol\lambda)=R_s(\boldsymbol\lambda_L)+R_s(\boldsymbol\lambda_R)$.
    (Tested: T5.1.) -/)]
theorem readBudget_left_add_right {k : ℕ} (r : Λ → ι → ℕ) (lam : Tuple Λ (k + 1)) (s : ι) :
    readBudget r lam s
      = readBudget r (Tuple.left lam) s + readBudget r (Tuple.right lam) s := by
  have h : readBudget r lam s = ∑ p : Leaf k ⊕ Leaf k, r (lam p) s := rfl
  rw [h, Fintype.sum_sum_type]
  rfl

@[blueprint "aux:lift-read-budget-left-le"
  (statement := /-- $R_s(\boldsymbol\lambda_L)\le R_s(\boldsymbol\lambda)$. -/)]
theorem readBudget_left_le {k : ℕ} (r : Λ → ι → ℕ) (lam : Tuple Λ (k + 1)) (s : ι) :
    readBudget r (Tuple.left lam) s ≤ readBudget r lam s := by
  rw [readBudget_left_add_right]
  exact Nat.le_add_right _ _

@[blueprint "aux:lift-read-budget-right-le"
  (statement := /-- $R_s(\boldsymbol\lambda_R)\le R_s(\boldsymbol\lambda)$. -/)]
theorem readBudget_right_le {k : ℕ} (r : Λ → ι → ℕ) (lam : Tuple Λ (k + 1)) (s : ι) :
    readBudget r (Tuple.right lam) s ≤ readBudget r lam s := by
  rw [readBudget_left_add_right]
  exact Nat.le_add_left _ _

@[blueprint "aux:lift-sum-read-budget"
  (statement := /-- The total read of a tuple is the sum of the total reads of its entries:
    $\sum_sR_s(\boldsymbol\lambda)=\sum_{j}\sum_sr_s(\lambda_j)$. -/)]
theorem sum_readBudget [Fintype ι] [Fintype J] (r : Λ → ι → ℕ) (lam : J → Λ) :
    ∑ s, readBudget r lam s = ∑ j, ∑ s, r (lam j) s := by
  unfold readBudget
  exact Finset.sum_comm

/-! ## A good direction -/

@[blueprint "aux:lift-exists-dir-cast"
  (statement := /-- \textbf{A good direction, with a bound in an ordered semiring.} Let
    $d\ge1$ be the number of directions, $T=|J|$, and $W$ an element of an ordered semiring
    (for instance $W=2N\sqrt d\in\mathbb R$) with $\sum_sr_s(\lambda_j)\le W$ for every entry
    of the tuple. Then some direction $s$ has $d\,R_s(\boldsymbol\lambda)\le T\,W$.
    (Tested: T5.2.) -/)]
theorem exists_dir_readBudget_le_cast {𝕜 : Type*} [Semiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Fintype ι] [Nonempty ι] [Fintype J] (r : Λ → ι → ℕ)
    (lam : J → Λ) {W : 𝕜} (hW : ∀ j, ((∑ s, r (lam j) s : ℕ) : 𝕜) ≤ W) :
    ∃ s : ι, (Fintype.card ι : 𝕜) * (readBudget r lam s : 𝕜) ≤ Fintype.card J * W := by
  /-- Step 1: the total read of the tuple is at most $T\,W$. -/
  have htot : ((∑ s, readBudget r lam s : ℕ) : 𝕜) ≤ Fintype.card J * W := by
    rw [sum_readBudget, Nat.cast_sum]
    calc ∑ j, ((∑ s, r (lam j) s : ℕ) : 𝕜) ≤ ∑ _j : J, W := Finset.sum_le_sum fun j _ => hW j
      _ = Fintype.card J * W := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  /-- Step 2: averaging over the $d$ directions. -/
  have hsum : ∑ s : ι, (Fintype.card ι : 𝕜) * (readBudget r lam s : 𝕜)
      ≤ ∑ _s : ι, (Fintype.card J : 𝕜) * W := by
    rw [← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)
  obtain ⟨s, -, hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨s, hs⟩

@[blueprint "aux:lift-exists-dir"
  (statement := /-- \textbf{A good direction.} If $\sum_sr_s(\lambda_j)\le W$ for every entry
    of a tuple of length $T$ and there are $d\ge1$ directions, some direction $s$ has
    $d\,R_s(\boldsymbol\lambda)\le T\,W$. (Tested: T5.2.) -/)]
theorem exists_dir_readBudget_le [Fintype ι] [Nonempty ι] [Fintype J] (r : Λ → ι → ℕ)
    (lam : J → Λ) {W : ℕ} (hW : ∀ j, ∑ s, r (lam j) s ≤ W) :
    ∃ s : ι, Fintype.card ι * readBudget r lam s ≤ Fintype.card J * W := by
  simpa using exists_dir_readBudget_le_cast (𝕜 := ℕ) r lam (W := W) (by simpa using hW)

@[blueprint "lem:tuple-heredity"
  (statement := /-- \textbf{Hereditary good direction} (\texttt{lem:tuple} (i)--(ii), abstract
    form). Let $r_s(\lambda)\in\mathbb N$ be read vectors in $d\ge1$ directions and
    $\boldsymbol\lambda=(\lambda_j)_{j\in J}$ a tuple of length $T=|J|$ with
    $\sum_sr_s(\lambda_j)\le W$ for every $j$. Then there is a direction $s$ with
    $$d\,R_s(\boldsymbol\lambda)\le T\,W,$$
    and for every subtuple $\boldsymbol\mu=\boldsymbol\lambda\circ e$ ($e$ injective):
    $R_s(\boldsymbol\mu)\le R_s(\boldsymbol\lambda)$ and $d\,R_s(\boldsymbol\mu)\le T\,W$,
    with the length $T$ of the parent (the bound $T'W/d$ with the length $T'$ of the subtuple
    fails in general). With $W=2N\sqrt d$ this is $R_s\le 2TN/\sqrt d$.
    (Tested: T5.1--T5.3.) -/)]
theorem tuple_heredity [Fintype ι] [Nonempty ι] [Fintype J] (r : Λ → ι → ℕ)
    (lam : J → Λ) {W : ℕ} (hW : ∀ j, ∑ s, r (lam j) s ≤ W) :
    ∃ s : ι, Fintype.card ι * readBudget r lam s ≤ Fintype.card J * W ∧
      ∀ (J' : Type v) [Fintype J'] (e : J' → J), Function.Injective e →
        readBudget r (lam ∘ e) s ≤ readBudget r lam s ∧
        Fintype.card ι * readBudget r (lam ∘ e) s ≤ Fintype.card J * W := by
  /-- Step 1: a direction that is good for the tuple, by averaging. -/
  obtain ⟨s, hs⟩ := exists_dir_readBudget_le r lam hW
  refine ⟨s, hs, fun J' _ e he => ?_⟩
  /-- Step 2: the reads are nonnegative, so the budget of a subtuple is at most the budget
  of the tuple. -/
  have hle := readBudget_comp_le r lam he s
  exact ⟨hle, le_trans (Nat.mul_le_mul_left _ hle) hs⟩

@[blueprint "aux:lift-tuple-heredity-cast"
  (statement := /-- The hereditary good direction with a bound $W$ in an ordered semiring
    (for $W=2N\sqrt d\in\mathbb R$): some direction $s$ has
    $d\,R_s(\boldsymbol\lambda)\le T\,W$, and $d\,R_s(\boldsymbol\mu)\le T\,W$ for every
    subtuple $\boldsymbol\mu$. -/)]
theorem tuple_heredity_cast {𝕜 : Type*} [Semiring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype ι] [Nonempty ι] [Fintype J] (r : Λ → ι → ℕ) (lam : J → Λ) {W : 𝕜}
    (hW : ∀ j, ((∑ s, r (lam j) s : ℕ) : 𝕜) ≤ W) :
    ∃ s : ι, (Fintype.card ι : 𝕜) * (readBudget r lam s : 𝕜) ≤ Fintype.card J * W ∧
      ∀ (J' : Type v) [Fintype J'] (e : J' → J), Function.Injective e →
        readBudget r (lam ∘ e) s ≤ readBudget r lam s ∧
        (Fintype.card ι : 𝕜) * (readBudget r (lam ∘ e) s : 𝕜) ≤ Fintype.card J * W := by
  obtain ⟨s, hs⟩ := exists_dir_readBudget_le_cast r lam hW
  refine ⟨s, hs, fun J' _ e he => ?_⟩
  have hle := readBudget_comp_le r lam he s
  refine ⟨hle, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hs⟩
  exact_mod_cast hle

@[blueprint "aux:lift-tuple-heredity-halves"
  (statement := /-- The form used by the lifting: a tuple
    $\boldsymbol\lambda\in\Lambda^{2T}$ of the squaring tree ($2T=2^{k+1}$) with
    $\sum_sr_s(\lambda_p)\le W$ for every leaf $p$ has a direction $s$ with
    $d\,R_s(\boldsymbol\lambda)\le 2T\,W$, $d\,R_s(\boldsymbol\lambda_L)\le 2T\,W$ and
    $d\,R_s(\boldsymbol\lambda_R)\le 2T\,W$: the good direction of the parent is used for both
    children, with the crossing budget of the parent. -/)]
theorem tuple_heredity_halves [Fintype ι] [Nonempty ι] {k : ℕ} (r : Λ → ι → ℕ)
    (lam : Tuple Λ (k + 1)) {W : ℕ} (hW : ∀ p, ∑ s, r (lam p) s ≤ W) :
    ∃ s : ι, Fintype.card ι * readBudget r lam s ≤ 2 ^ (k + 1) * W ∧
      Fintype.card ι * readBudget r (Tuple.left lam) s ≤ 2 ^ (k + 1) * W ∧
      Fintype.card ι * readBudget r (Tuple.right lam) s ≤ 2 ^ (k + 1) * W := by
  obtain ⟨s, hs⟩ := exists_dir_readBudget_le r lam hW
  rw [Leaf.card] at hs
  exact ⟨s, hs, le_trans (Nat.mul_le_mul_left _ (readBudget_left_le r lam s)) hs,
    le_trans (Nat.mul_le_mul_left _ (readBudget_right_le r lam s)) hs⟩

end Lift

end TC0SubExp
