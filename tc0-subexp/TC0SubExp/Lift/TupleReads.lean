import TC0SubExp.Lift.Heredity
import TC0SubExp.Kernel.Global.Reads

/-!
# A hereditary good direction for tuples of indices of an atlas (`lem:tuple` (i)–(ii))

The abstract heredity statement of `TC0SubExp.Lift.Heredity` applied to the read vector
`Atlas.Atlas.readVec` of the global index set of an atlas (`TC0SubExp.Kernel.GlobalDefs`):
every tuple of `T` indices of `Λ` has a direction `s` with `R_s ≤ 2 T N / √d`, and the same
bound holds for each of its subtuples in that direction. This is parts (i) and (ii) of Lemma
`lem:tuple` of the paper with the absolute constant `C = 2` (`N` the number of cells, `d` the
number of directions); nothing else in `TC0SubExp/Lift/` depends on atlases.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Atlas

namespace Atlas

open Kernel Lift

universe v

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "lem:tuple-reads"
  (statement := /-- \textbf{Hereditary good direction for tuples of indices}
    (\texttt{lem:tuple} (i)--(ii)). Let $d\ge1$ and let
    $\boldsymbol\lambda=(\lambda_j)_{j\in J}\in\Lambda^{T}$ be a tuple of indices of the atlas
    (sharp cutoffs), $T=|J|$. There is a direction $s$ with
    $$R_s(\boldsymbol\lambda)=\sum_{j}r_s(\lambda_j)\le\frac{2\,T\,N}{\sqrt d},$$
    and $R_s(\boldsymbol\mu)\le R_s(\boldsymbol\lambda)\le 2TN/\sqrt d$ for every subtuple
    $\boldsymbol\mu$ of $\boldsymbol\lambda$. (The paper: $R_s\le C\,TN/\sqrt d$ for an
    absolute constant $C$; here $C=2$.) -/)]
theorem exists_dir_tuple_readBudget_le_sqrt (A : Atlas G d L) (hd : 0 < d) {J : Type*}
    [Fintype J] (lam : J → A.Index) (hlam : ∀ j, lam j ∈ A.globalIndex A.sharpCut) :
    ∃ s : Fin d,
      (readBudget A.readVec lam s : ℝ) ≤ Fintype.card J * (2 * A.numCells / Real.sqrt d) ∧
      ∀ (J' : Type v) [Fintype J'] (e : J' → J), Function.Injective e →
        readBudget A.readVec (lam ∘ e) s ≤ readBudget A.readVec lam s ∧
        (readBudget A.readVec (lam ∘ e) s : ℝ)
          ≤ Fintype.card J * (2 * A.numCells / Real.sqrt d) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdR.le
  /-- Step 1: every entry has total read at most $2N\sqrt d$; the abstract statement gives a
  direction with $d\,R_s\le T\cdot2N\sqrt d$, also for the subtuples. -/
  have hW : ∀ j, ((∑ s, A.readVec (lam j) s : ℕ) : ℝ) ≤ 2 * A.numCells * Real.sqrt d :=
    fun j => A.sum_readVec_le_sqrt (lam j) (hlam j)
  obtain ⟨s, hs, hsub⟩ := tuple_heredity_cast (𝕜 := ℝ) A.readVec lam hW
  rw [Fintype.card_fin] at hs
  /-- Step 2: divide by $d=\sqrt d\cdot\sqrt d$. -/
  have key : ∀ R : ℝ, (d : ℝ) * R ≤ Fintype.card J * (2 * A.numCells * Real.sqrt d) →
      R ≤ Fintype.card J * (2 * A.numCells / Real.sqrt d) := by
    intro R h
    have h1 : R * Real.sqrt d * Real.sqrt d
        ≤ Fintype.card J * (2 * A.numCells) * Real.sqrt d := by
      calc R * Real.sqrt d * Real.sqrt d = (d : ℝ) * R := by rw [mul_assoc, hsq, mul_comm]
        _ ≤ Fintype.card J * (2 * A.numCells * Real.sqrt d) := h
        _ = Fintype.card J * (2 * A.numCells) * Real.sqrt d := by ring
    have h2 : R * Real.sqrt d ≤ Fintype.card J * (2 * A.numCells) :=
      le_of_mul_le_mul_right h1 hs0
    rw [show (Fintype.card J : ℝ) * (2 * A.numCells / Real.sqrt d)
        = Fintype.card J * (2 * A.numCells) / Real.sqrt d by ring, le_div_iff₀ hs0]
    exact h2
  refine ⟨s, key _ hs, fun J' _ e he => ?_⟩
  obtain ⟨h1, h2⟩ := hsub J' e he
  rw [Fintype.card_fin] at h2
  exact ⟨h1, key _ h2⟩

end Atlas

end Atlas

end TC0SubExp
