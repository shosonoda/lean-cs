import TC0SubExp.Lift.Expansion

/-!
# The descent on the promise `P ≡ 0` (`prop:abstractlift`, semantic skeleton)

The certificates of `prop:abstractlift` prove, level by level, that the flat sums
`F_i = ∑_λ G_{i,λ}` vanish, starting from the root `F_0` and using only

* the adjacent-level identities `F_i(ξ) = ∑_a F_{i+1}(ξ, a)²` (`flatSum_drop`),
* the nonnegative-square template: a sum of squares of integers that vanishes has vanishing
  terms (`eq_zero_of_sum_sq_eq_zero`),
* the fact that every assignment is of the form `(ξ, a)` (`extendBy_restrict`),
* the terminal identity `F_r = P` (`flatSum_nil` and the hypothesis `P = ∑_λ B_λ`).

Here each step is stated in the form in which a certificate uses it, for an arbitrary family
of functions `Hf i` that satisfies the identities (`descent_step`, `descent_step_forall`,
`descent_family`, `descent_terminal`); such a family is the family of the lifted functions
(`family_eq_liftLevel`). `abstractLift_sem` (`prop:abstractlift-sem`) is the statement for the
flat sums.
-/

namespace TC0SubExp

namespace Lift

open Finset

universe u

variable {X : Type u} [DecidableEq X]

/-! ## The nonnegative-square template and one step of the descent -/

omit [DecidableEq X] in
@[blueprint "aux:lift-square-template"
  (statement := /-- \textbf{Nonnegative-square template} (semantic form). If an integer $h$
    satisfies $h=\sum_{a\in s}g(a)^2$ with integers $g(a)$ and $h=0$, then $g(a)=0$ for every
    $a\in s$. (Tested: T4.1.) -/)]
theorem eq_zero_of_sum_sq_eq_zero {ι : Type*} {s : Finset ι} {g : ι → ℤ} {h : ℤ}
    (hsq : h = ∑ a ∈ s, g a ^ 2) (h0 : h = 0) : ∀ a ∈ s, g a = 0 := by
  intro a ha
  rw [h0] at hsq
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (g a)).mp hsq.symm a ha
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h1

@[blueprint "aux:lift-descent-step"
  (statement := /-- \textbf{One descent step at a prefix.} If
    $F(\xi)=\sum_{a\in\{0,1\}^S}G(\xi,a)^2$ and $F(\xi)=0$, then $G(\xi,a)=0$ for every
    $a\in\{0,1\}^S$. (Tested: T4.1.) -/)]
theorem descent_step {S : Finset X} {F G : (X → Bool) → ℤ} {x : X → Bool}
    (hsq : F x = ∑ a : S → Bool, G (extendBy S x a) ^ 2) (h0 : F x = 0) (a : S → Bool) :
    G (extendBy S x a) = 0 :=
  eq_zero_of_sum_sq_eq_zero hsq h0 a (Finset.mem_univ a)

@[blueprint "aux:lift-descent-step-forall"
  (statement := /-- \textbf{One descent step.} If $F(\xi)=\sum_{a\in\{0,1\}^S}G(\xi,a)^2$ for
    every $\xi$ and $F\equiv0$, then $G\equiv0$: the zeros at all constant restrictions of
    the block $S$ give the zero at every assignment $y=(y,y|_S)$. (Tested: T4.1.) -/)]
theorem descent_step_forall {S : Finset X} {F G : (X → Bool) → ℤ}
    (hsq : ∀ x, F x = ∑ a : S → Bool, G (extendBy S x a) ^ 2) (h0 : ∀ x, F x = 0)
    (y : X → Bool) : G y = 0 := by
  have h := descent_step (hsq y) (h0 y) (fun v => y v)
  rwa [extendBy_restrict] at h

@[blueprint "aux:lift-descent-lifted"
  (statement := /-- For the lifted functions: $H_{[S,D_2,\dots]}(\xi)=0$ iff
    $H_{[D_2,\dots]}(\xi,a)=0$ for every $a\in\{0,1\}^S$. -/)]
theorem sqLift_cons_eq_zero_iff (P : (X → Bool) → ℤ) (S : Finset X) (Bs : List (Finset X))
    (x : X → Bool) :
    sqLift P (S :: Bs) x = 0 ↔ ∀ a : S → Bool, sqLift P Bs (extendBy S x a) = 0 :=
  sqSum_eq_zero_iff S _ x

/-! ## The descent for a family satisfying the adjacent-level identities -/

@[blueprint "aux:lift-descent-family"
  (statement := /-- \textbf{The descent.} Let $B_1,\dots,B_r$ be finite sets of variables and
    $F_0,\dots,F_r$ integer-valued functions with
    $F_i(\xi)=\sum_{a\in\{0,1\}^{B_{i+1}}}F_{i+1}(\xi,a)^2$ for all $i<r$ and all $\xi$. If
    $F_0\equiv0$ then $F_i\equiv0$ for every $i\le r$. (Tested: T4.2.) -/)]
theorem descent_family (Bs : List (Finset X)) (Hf : ℕ → (X → Bool) → ℤ)
    (hsq : ∀ (i : ℕ) (h : i < Bs.length) (x : X → Bool),
      Hf i x = ∑ a : (Bs[i] : Finset X) → Bool, Hf (i + 1) (extendBy Bs[i] x a) ^ 2)
    (h0 : ∀ x, Hf 0 x = 0) : ∀ i ≤ Bs.length, ∀ x, Hf i x = 0 := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    exact descent_step_forall (hsq i hi) (ih (Nat.le_of_succ_le hi))

@[blueprint "aux:lift-descent-terminal"
  (statement := /-- \textbf{The descent, conclusion.} If moreover $F_r=P$ (the terminal
    identity), then $F_0\equiv0$ implies $P\equiv0$. (Tested: T4.2.) -/)]
theorem descent_terminal (Bs : List (Finset X)) (Hf : ℕ → (X → Bool) → ℤ)
    {P : (X → Bool) → ℤ}
    (hsq : ∀ (i : ℕ) (h : i < Bs.length) (x : X → Bool),
      Hf i x = ∑ a : (Bs[i] : Finset X) → Bool, Hf (i + 1) (extendBy Bs[i] x a) ^ 2)
    (hterm : ∀ x, Hf Bs.length x = P x) (h0 : ∀ x, Hf 0 x = 0) (y : X → Bool) : P y = 0 := by
  rw [← hterm y]
  exact descent_family Bs Hf hsq h0 Bs.length le_rfl y

@[blueprint "aux:lift-family-unique"
  (statement := /-- \textbf{The identities determine the lifted functions.} If
    $F_i(\xi)=\sum_{a\in\{0,1\}^{B_{i+1}}}F_{i+1}(\xi,a)^2$ for all $i<r$ and $F_r=P$, then
    $F_i=H_i$ for every $i\le r$. In particular the flat sums of the proof side are the
    square-lifted functions. (Tested: T4.2.) -/)]
theorem family_eq_liftLevel (Bs : List (Finset X)) (Hf : ℕ → (X → Bool) → ℤ)
    {P : (X → Bool) → ℤ}
    (hsq : ∀ (i : ℕ) (h : i < Bs.length) (x : X → Bool),
      Hf i x = ∑ a : (Bs[i] : Finset X) → Bool, Hf (i + 1) (extendBy Bs[i] x a) ^ 2)
    (hterm : ∀ x, Hf Bs.length x = P x) :
    ∀ i ≤ Bs.length, ∀ x, Hf i x = liftLevel P Bs i x := by
  have key : ∀ k i, i + k = Bs.length → ∀ x, Hf i x = liftLevel P Bs i x := by
    intro k
    induction k with
    | zero =>
      intro i hi x
      have hi' : i = Bs.length := by omega
      subst hi'
      rw [liftLevel_length, hterm]
    | succ k ih =>
      intro i hi x
      have hlt : i < Bs.length := by omega
      rw [hsq i hlt x, liftLevel_of_lt P Bs hlt x]
      exact Finset.sum_congr rfl fun a _ => by rw [ih (i + 1) (by omega)]
  intro i hi x
  exact key (Bs.length - i) i (by omega) x

/-! ## The statement for the flat sums -/

section FlatSums

variable {Λ : Type*} [Fintype Λ]

@[blueprint "prop:abstractlift-sem"
  (statement := /-- \textbf{Hereditary square-lifting principle, semantic skeleton.} Let
    $P=\sum_{\lambda\in\Lambda}B_\lambda$ with integer-valued $B_\lambda$ on $\{0,1\}^X$ (no
    hypothesis on the values of $P$), let $B_1,\dots,B_r$ be finite sets of variables and
    $F_i:=\sum_{\boldsymbol\lambda\in\Lambda^{T_i}}G_{i,\boldsymbol\lambda}$ the flat sums,
    $T_i=2^{r-i}$. Then:
    \begin{enumerate}
    \item (the promise makes every flat sum vanish, in particular the root) if $P\equiv0$ then
      $F_i\equiv0$ for every $i$;
    \item (one descent step) if $i<r$ and $F_i(\xi)=0$, then $F_{i+1}(\xi,a)=0$ for every
      $a\in\{0,1\}^{B_{i+1}}$;
    \item (the descent) if $F_0\equiv0$ then $P\equiv0$.
    \end{enumerate}
    The proof of 3 uses only the adjacent-level identities, the nonnegative-square template
    and the terminal identity $F_r=P$, as the certificate does. The blocks need not be
    disjoint or cover the variables; if they cover the variables, $F_0$ is a constant and one
    evaluation decides (\texttt{flatSum\_eq\_zero\_iff\_of\_cover}). (Tested: T4.1, T4.2.) -/)]
theorem abstractLift_sem {P : (X → Bool) → ℤ} {B : Λ → (X → Bool) → ℤ}
    (hP : ∀ x, P x = ∑ l, B l x) (Bs : List (Finset X)) :
    ((∀ y, P y = 0) → ∀ i x, flatSum B (Bs.drop i) x = 0) ∧
    (∀ (i : ℕ) (h : i < Bs.length) (x : X → Bool), flatSum B (Bs.drop i) x = 0 →
      ∀ a : (Bs[i] : Finset X) → Bool, flatSum B (Bs.drop (i + 1)) (extendBy Bs[i] x a) = 0) ∧
    ((∀ x, flatSum B Bs x = 0) → ∀ y, P y = 0) := by
  refine ⟨fun h i x => ?_, fun i h x h0 a => ?_, fun h0 y => ?_⟩
  · /-- Step 1: the flat sum is the lifted function of $P$, which vanishes with $P$. -/
    have h1 : flatSum B (Bs.drop i) x = sqLift P (Bs.drop i) x :=
      (sqLift_eq_sum_tupleFn hP (Bs.drop i) x).symm
    rw [h1]
    exact (forall_sqLift_eq_zero_iff P (Bs.drop i)).mpr h x
  · /-- Step 2: the adjacent-level identity and the nonnegative-square template. -/
    exact descent_step (flatSum_drop B Bs h x) h0 a
  · /-- Step 3: descend through the levels with the flat sums $F_i$; at level $r$ the flat
    sum is $\sum_\lambda B_\lambda=P$. -/
    refine descent_terminal Bs (fun i => flatSum B (Bs.drop i))
      (fun i h x => flatSum_drop B Bs h x) (fun x => ?_) (fun x => by simpa using h0 x) y
    rw [List.drop_length, flatSum_nil, hP]

@[blueprint "aux:lift-flat-sum-eq-zero-iff"
  (statement := /-- For $P=\sum_\lambda B_\lambda$ and all blocks: the root flat sum vanishes
    identically iff $P$ does, $F_0\equiv0\iff P\equiv0$. -/)]
theorem forall_flatSum_eq_zero_iff {P : (X → Bool) → ℤ} {B : Λ → (X → Bool) → ℤ}
    (hP : ∀ x, P x = ∑ l, B l x) (Bs : List (Finset X)) :
    (∀ x, flatSum B Bs x = 0) ↔ ∀ y, P y = 0 :=
  ⟨(abstractLift_sem hP Bs).2.2, fun h x => by simpa using (abstractLift_sem hP Bs).1 h 0 x⟩

@[blueprint "aux:lift-flat-sum-eq-zero-of-cover"
  (statement := /-- If the blocks cover all variables, the root flat sum is a constant and
    $F_0=0\iff P\equiv0$: the explicit evaluation of the root expression decides the
    promise. (Tested: T1.5.) -/)]
theorem flatSum_eq_zero_iff_of_cover {P : (X → Bool) → ℤ} {B : Λ → (X → Bool) → ℤ}
    (hP : ∀ x, P x = ∑ l, B l x) {Bs : List (Finset X)} (hcov : ∀ v, ∃ S ∈ Bs, v ∈ S)
    (x : X → Bool) : flatSum B Bs x = 0 ↔ ∀ y, P y = 0 := by
  have h1 : flatSum B Bs x = sqLift P Bs x := (sqLift_eq_sum_tupleFn hP Bs x).symm
  rw [h1]
  exact sqLift_eq_zero_iff_of_cover P hcov x

end FlatSums

end Lift

end TC0SubExp
