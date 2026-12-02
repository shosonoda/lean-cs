import TC0SubExp.BlockProduct.Common

/-!
# The two-layout test (`thm:two`, semantic part)

Let `F` be a block-product representation of `f` in a layout with `L` blocks, with prefix
bases `B j` of every length (any family: nestedness is not needed), and let
`g : (X → Bool) → ℤ` be **any** function (in the paper `g` has a representation in another
layout; this is needed for the certificates only). The *transition test* of level `j`
(`BlockProduct.TransitionTest`, the paper's `eq:transition`) is

`Δ_{j+1} g(p_{j,k}, x_{≥j}) = ∑ h, (M_{j+1} D_j(x) B_j)_{hk} g(p_{j+1,h}, x_{>j})`

for all basis prefixes `p_{j,k}` and all assignments `x`.

* `transitionTest_eval`: `f` itself passes every transition test (completeness);
* `TransitionTest.step`: one step of the induction, for an arbitrary `g` that passes the
  test of level `j`, as an identity over `ℤ` without cancellation;
* `prod_den_mul_eq_of_tests`: the product-scaled identity
  `(∏_{i≤j} Δ_i) g(x) = (∏_{i<j} Δ_i) ∑ h, c_{j,h}(x) g(p_{j,h}, x_{≥j})`, proved by an
  induction that never divides or cancels;
* `den_mul_eq_of_tests`: the paper's identity `Δ_j g(x) = ∑ h, c_{j,h}(x) g(p_{j,h}, x_{≥j})`
  (one cancellation of `∏_{i<j} Δ_i ≠ 0`);
* `two_layout` (`thm:two-sem`): if `F` has at least one term, `f = g` iff `g` passes the
  transition tests of the levels `j < L` and agrees with `f` at the basis prefixes of
  length `L`. For a representation without terms every `g` passes the tests, so the
  hypothesis is necessary (`transitionTest_of_isEmpty`);
* `transitionTest_iff_transDiff`, `two_layout_rep`: when `g` is given by a representation `G`
  in another layout, every transition test is a family of zero tests of explicit
  representations in the layout of `G` (`BlockProduct.transDiff`), to which the common-layout
  test applies.
-/

namespace TC0SubExp

open Finset Matrix

namespace BlockProduct

open Layout

variable {X : Type*} {L : ℕ} {blk : X → Fin L} {ι κ : Type*} [Fintype ι] [DecidableEq ι]

section Test

variable {F : BlockProduct blk ι} {j : ℕ}

@[blueprint "aux:bp-transition-test-iff"
  (statement := /-- The transition test with its coefficients written as coordinates: $g$
    passes the test of level $j$ iff for all $k$ and $x$
    $$\Delta_{j+1}\,g(p_{j,k},x_{\ge j})
      =\sum_hc_{j+1,h}(p_{j,k},x_{\ge j})\,g(p_{j+1,h},x_{>j}).$$ -/)]
theorem transitionTest_iff (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1))
    (g : (X → Bool) → ℤ) :
    F.TransitionTest B B' g ↔ ∀ (k : Fin B.rank) (x : X → Bool),
      B'.den * g (mix blk j (B.pre k) x)
        = ∑ h, B'.coord (mix blk j (B.pre k) x) h * g (mix blk (j + 1) (B'.pre h) x) := by
  unfold TransitionTest
  simp only [B.trans_apply B']

@[blueprint "aux:bp-transition-test-eval"
  (statement := /-- \textbf{Completeness of the transition tests.} The represented function
    $f$ passes the transition test of every level, for every pair of prefix bases. -/)]
theorem transitionTest_eval (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) :
    F.TransitionTest B B' F.eval := by
  rw [transitionTest_iff]
  intro k x
  rw [B'.den_mul_eval (mix blk j (B.pre k) x)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mix_succ_mix]

@[blueprint "aux:bp-transition-test-empty"
  (statement := /-- If the prefix basis of length $j$ is empty (in particular if the
    representation has no terms), every function passes the transition test of level $j$:
    the test is vacuous. -/)]
theorem transitionTest_of_rank_eq_zero (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1))
    (hB : B.rank = 0) (g : (X → Bool) → ℤ) : F.TransitionTest B B' g := by
  intro k
  exact (Fin.cast hB k).elim0

@[blueprint "aux:bp-transition-step"
  (statement := /-- \textbf{One step of the induction, without cancellation.} If $g$ (any
    function) passes the transition test of level $j$, then for every assignment $x$
    $$\Delta_{j+1}\sum_kc_{j,k}(x)\,g(p_{j,k},x_{\ge j})
      =\Delta_j\sum_hc_{j+1,h}(x)\,g(p_{j+1,h},x_{>j}).$$
    (Substitute the test and use $M_{j+1}D_j(x)B_jc_j(x)=\Delta_jc_{j+1}(x)$.) -/)]
theorem TransitionTest.step {B : F.PrefixBasis j} {B' : F.PrefixBasis (j + 1)}
    {g : (X → Bool) → ℤ} (hg : F.TransitionTest B B' g) (x : X → Bool) :
    B'.den * ∑ k, B.coord x k * g (mix blk j (B.pre k) x)
      = B.den * ∑ h, B'.coord x h * g (mix blk (j + 1) (B'.pre h) x) := by
  have hc : ∀ h, ∑ k, (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k * B.coord x k
      = B.den * B'.coord x h := by
    intro h
    have := congrFun (B.trans_mulVec_coord B' x) h
    simpa [Matrix.mulVec, dotProduct] using this
  calc B'.den * ∑ k, B.coord x k * g (mix blk j (B.pre k) x)
      = ∑ k, B.coord x k * (B'.den * g (mix blk j (B.pre k) x)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, B.coord x k * ∑ h, (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k
          * g (mix blk (j + 1) (B'.pre h) x) := by
        exact Finset.sum_congr rfl fun k _ => by rw [hg k x]
    _ = ∑ h, (∑ k, (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k * B.coord x k)
          * g (mix blk (j + 1) (B'.pre h) x) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => by ring
    _ = B.den * ∑ h, B'.coord x h * g (mix blk (j + 1) (B'.pre h) x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by rw [hc h]; ring

@[blueprint "aux:bp-sum-coord-zero"
  (statement := /-- For a prefix basis of length $0$ of a representation with at least one
    term: $\sum_hc_{0,h}(x)=\Delta_0$ (all reachable vectors of length $0$ are
    $\mathbf 1$). -/)]
theorem PrefixBasis.sum_coord_zero [Nonempty ι] (B : F.PrefixBasis 0) (x : X → Bool) :
    ∑ h, B.coord x h = B.den := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := B.den_mul_vec x i
  simp only [vec_zero, mul_one, one_mul] at h
  exact h.symm

end Test

section Induction

variable [Nonempty ι] (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j)
  (g : (X → Bool) → ℤ)

@[blueprint "aux:bp-prod-den-mul-eq"
  (statement := /-- \textbf{The induction of \texttt{thm:two} without division.} Let the
    representation have at least one term, let $(B_j)_j$ be any family of prefix bases and
    let $g$ pass the transition tests of the levels $i<j$. Then for every assignment $x$
    $$\Bigl(\prod_{i\le j}\Delta_i\Bigr)\,g(x)
      =\Bigl(\prod_{i<j}\Delta_i\Bigr)\sum_hc_{j,h}(x)\,g(p_{j,h},x_{\ge j}).$$
    The induction on $j$ multiplies the hypothesis by $\Delta_{j+1}$ and uses the step
    identity; no cancellation occurs. -/)]
theorem prod_den_mul_eq_of_tests (j : ℕ)
    (hg : ∀ i < j, F.TransitionTest (B i) (B (i + 1)) g) (x : X → Bool) :
    (∏ i ∈ range (j + 1), (B i).den) * g x
      = (∏ i ∈ range j, (B i).den)
        * ∑ h, (B j).coord x h * g (mix blk j ((B j).pre h) x) := by
  induction j with
  | zero =>
    /-- Step 1 (base): all reachable vectors of length $0$ are $\mathbf 1$, so
    $\sum_hc_{0,h}=\Delta_0$. -/
    simp only [zero_add, prod_range_one, prod_range_zero, one_mul, mix_zero]
    rw [← Finset.sum_mul, (B 0).sum_coord_zero x]
  | succ j ih =>
    /-- Step 2: multiply the induction hypothesis by $\Delta_{j+1}$ and apply the step
    identity of the transition test of level $j$. -/
    have ih' := ih fun i hi => hg i (Nat.lt_succ_of_lt hi)
    have hstep := (hg j (Nat.lt_succ_self j)).step x
    calc (∏ i ∈ range (j + 1 + 1), (B i).den) * g x
        = (B (j + 1)).den * ((∏ i ∈ range (j + 1), (B i).den) * g x) := by
          rw [prod_range_succ]
          ring
      _ = (B (j + 1)).den * ((∏ i ∈ range j, (B i).den)
            * ∑ h, (B j).coord x h * g (mix blk j ((B j).pre h) x)) := by rw [ih']
      _ = (∏ i ∈ range j, (B i).den)
            * ((B (j + 1)).den * ∑ h, (B j).coord x h * g (mix blk j ((B j).pre h) x)) := by
          ring
      _ = (∏ i ∈ range j, (B i).den) * ((B j).den
            * ∑ h, (B (j + 1)).coord x h * g (mix blk (j + 1) ((B (j + 1)).pre h) x)) := by
          rw [hstep]
      _ = (∏ i ∈ range (j + 1), (B i).den)
            * ∑ h, (B (j + 1)).coord x h * g (mix blk (j + 1) ((B (j + 1)).pre h) x) := by
          rw [prod_range_succ]
          ring

@[blueprint "aux:bp-den-mul-eq"
  (statement := /-- \textbf{The identity of the proof of \texttt{thm:two}.} Let the
    representation have at least one term, let $(B_j)_j$ be any family of prefix bases and
    let $g$ pass the transition tests of the levels $i<j$. Then for every assignment $x$
    $$\Delta_j\,g(x)=\sum_hc_{j,h}(x)\,g(p_{j,h},x_{\ge j}),\qquad c_j=M_jv_j .$$
    (The paper's induction cancels $\Delta_{j-1}$ at every step; here the product
    $\prod_{i<j}\Delta_i\ne0$ is cancelled once.) -/)]
theorem den_mul_eq_of_tests (j : ℕ)
    (hg : ∀ i < j, F.TransitionTest (B i) (B (i + 1)) g) (x : X → Bool) :
    (B j).den * g x = ∑ h, (B j).coord x h * g (mix blk j ((B j).pre h) x) := by
  have h := prod_den_mul_eq_of_tests F B g j hg x
  rw [prod_range_succ, mul_assoc] at h
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => (B i).den_ne_zero) h

@[blueprint "thm:two-sem"
  (statement := /-- \textbf{Two-layout identity test, semantic part} (Theorem
    \texttt{thm:two}). Let $f$ have an explicit integer block-product representation with at
    least one term in the layout $X_0,\dots,X_{L-1}$, let $(B_j,\Delta_j,M_j)_{j\le L}$ be
    prefix bases of $f$ (any choice), and let $g:\{0,1\}^X\to\mathbb Z$ be \emph{any}
    function. Then $f=g$ if and only if
    \begin{enumerate}
    \item for every $j<L$, every basis prefix $p_{j,k}$ and every assignment $x$
      (block $j$: the paper's $a$; blocks $>j$: the suffix $z$)
      $$\Delta_{j+1}\,g(p_{j,k},x_{\ge j})
        =\sum_h\bigl(M_{j+1}D_j(x)B_j\bigr)_{hk}\,g(p_{j+1,h},x_{>j}),$$
    \item $f(p_{L,h})=g(p_{L,h})$ for every basis prefix of length $L$.
    \end{enumerate}
    No assumption on $g$ is needed; if $g$ is represented in another layout, both sides of
    every test are represented in that layout and no common refinement is used. For a
    representation without terms ($f=0$) the tests are vacuous and the equivalence fails
    unless $g=0$. -/)]
theorem two_layout :
    (∀ x, F.eval x = g x) ↔
      (∀ j < L, F.TransitionTest (B j) (B (j + 1)) g) ∧
      ∀ h, F.eval ((B L).pre h) = g ((B L).pre h) := by
  constructor
  · /-- Step 1 (completeness): $f$ passes every transition test, by the expansion of $f$
    along the basis of length $j+1$. -/
    intro hfg
    have hfun : g = F.eval := funext fun x => (hfg x).symm
    subst hfun
    exact ⟨fun j _ => transitionTest_eval (B j) (B (j + 1)), fun h => rfl⟩
  · /-- Step 2 (soundness): the induction gives
    $\Delta_L\,g(x)=\sum_hc_{L,h}(x)\,g(p_{L,h})$; replace $g(p_{L,h})$ by $f(p_{L,h})$, use
    the same expansion for $f$ and cancel $\Delta_L\ne0$. -/
    rintro ⟨htest, hfin⟩ x
    have hgL := den_mul_eq_of_tests F B g L htest x
    have hfL := (B L).den_mul_eval x
    have heq : (B L).den * F.eval x = (B L).den * g x := by
      rw [hgL, hfL]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [mix_of_le blk le_rfl, hfin h]
    exact mul_left_cancel₀ (B L).den_ne_zero heq

end Induction

@[blueprint "aux:bp-two-layout-empty"
  (statement := /-- \textbf{The hypothesis ``at least one term'' is necessary.} For a
    representation without terms, $f=0$, all prefix bases are empty and every function $g$
    passes all transition tests and the final test. (Paper: the empty list is handled by a
    direct constant proof.) -/)]
theorem tests_of_isEmpty [IsEmpty ι] (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j)
    (g : (X → Bool) → ℤ) :
    (∀ x, F.eval x = 0) ∧ (∀ j, F.TransitionTest (B j) (B (j + 1)) g) ∧
      ∀ h, F.eval ((B L).pre h) = g ((B L).pre h) := by
  have hrank : ∀ j, (B j).rank = 0 := by
    intro j
    by_contra hne
    exact isEmptyElim ((B j).row ⟨0, Nat.pos_of_ne_zero hne⟩)
  refine ⟨fun x => by simp [eval], fun j => transitionTest_of_rank_eq_zero _ _ (hrank j) g,
    fun h => (Fin.cast (hrank L) h).elim0⟩

/-! ## The tests as zero tests in the layout of `g` -/

section Rep

variable {L' : ℕ} {blk' : X → Fin L'} [Fintype κ]

@[blueprint "aux:bp-eval-trans-diff"
  (statement := /-- The difference representation of a transition test evaluates to the
    difference of the two sides of the test:
    $$\Delta_{j+1}\,g(p_{j,k},y_j,z_{>j})-\sum_h\bigl(M_{j+1}D_j(y)B_j\bigr)_{hk}\,
      g(p_{j+1,h},z_{>j}).$$ -/)]
theorem eval_transDiff (F : BlockProduct blk ι) {j : ℕ} (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (G : BlockProduct blk' κ) (k : Fin B.rank) (y z : X → Bool) :
    (F.transDiff B B' G k y).eval z
      = B'.den * G.eval (mix blk (j + 1) (mix blk j (B.pre k) y) z)
        - ∑ h, (B'.inv * (Matrix.diagonal (F.diag j y) * B.mat)) h k
            * G.eval (mix blk (j + 1) (B'.pre h) z) := by
  unfold transDiff
  rw [eval_sub, eval_smul, eval_sigma, eval_restrict_prefixAssign]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [eval_smul, eval_restrict_prefixAssign]

@[blueprint "aux:bp-transition-test-iff-trans-diff"
  (statement := /-- A function $g$ represented by $G$ (in any layout) passes the transition
    test of level $j$ iff all the difference representations, for $k<r_j$ and all $y$, are
    identically zero. These are zero tests in the layout of $G$. -/)]
theorem transitionTest_iff_transDiff (F : BlockProduct blk ι) {j : ℕ} (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (G : BlockProduct blk' κ) :
    F.TransitionTest B B' G.eval ↔
      ∀ (k : Fin B.rank) (y z : X → Bool), (F.transDiff B B' G k y).eval z = 0 := by
  simp only [eval_transDiff, sub_eq_zero]
  constructor
  · intro hT k y z
    have h := hT k (mix blk (j + 1) y z)
    rw [mix_mix_succ, F.diag_congr (x := mix blk (j + 1) y z) (y := y)
      (fun v hv => mix_apply_lt blk y z (by omega))] at h
    rw [h]
    refine Finset.sum_congr rfl fun h' _ => ?_
    have hm : mix blk (j + 1) (B'.pre h') (mix blk (j + 1) y z)
        = mix blk (j + 1) (B'.pre h') z := by
      funext v
      by_cases hv : (blk v : ℕ) < j + 1 <;> simp [mix, hv]
    rw [hm]
  · intro hD k x
    have h := hD k x x
    have hm : mix blk (j + 1) (mix blk j (B.pre k) x) x = mix blk j (B.pre k) x := by
      funext v
      by_cases hv' : (blk v : ℕ) < j
      · have hv : (blk v : ℕ) < j + 1 := by omega
        simp [mix, hv, hv']
      · by_cases hv : (blk v : ℕ) < j + 1 <;> simp [mix, hv, hv']
    rw [hm] at h
    exact h

@[blueprint "aux:bp-two-layout-rep"
  (statement := /-- \textbf{Two-layout test for two representations.} Let $f$ be represented
    by $F$ (at least one term) in the layout $X_0,\dots,X_{L-1}$ with prefix bases $(B_j)_j$,
    and $g$ by $G$ in any layout of the same variables. Then $f=g$ iff
    \begin{enumerate}
    \item for all $j<L$, $k<r_j$ and all $y$, the difference representation of the
      transition test (in the layout of $G$) is identically zero, and
    \item $f(p_{L,h})=g(p_{L,h})$ for all $h<r_L$.
    \end{enumerate}
    Each zero test in 1 is decided by Theorem \texttt{thm:common} in the layout of $G$. -/)]
theorem two_layout_rep [Nonempty ι] (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j)
    (G : BlockProduct blk' κ) :
    (∀ x, F.eval x = G.eval x) ↔
      (∀ j < L, ∀ (k : Fin (B j).rank) (y z : X → Bool),
        (F.transDiff (B j) (B (j + 1)) G k y).eval z = 0) ∧
      ∀ h, F.eval ((B L).pre h) = G.eval ((B L).pre h) := by
  rw [two_layout F B G.eval]
  refine and_congr_left fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  exact transitionTest_iff_transDiff F (B j) (B (j + 1)) G

omit [Fintype κ] in
@[blueprint "aux:bp-trans-diff-tab-bound"
  (statement := /-- The table entries of the difference representation of a transition test
    are entries of the tables of $G$: a bound for the table entries of $G$ is a bound for
    them. -/)]
theorem transDiff_tabBound (F : BlockProduct blk ι) {j : ℕ} (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (G : BlockProduct blk' κ) (k : Fin B.rank) (y : X → Bool)
    {T : ℤ} (hG : G.TabBound T) : (F.transDiff B B' G k y).TabBound T := by
  rintro (i | ⟨h, i⟩) j' a
  · exact hG i j' _
  · exact hG i j' _

omit [Fintype κ] in
@[blueprint "aux:bp-trans-diff-coeff-bound"
  (statement := /-- \textbf{Size of the constants of the transition tests.} If the table
    entries of $F$ are bounded by $T$ and the coefficients of $G$ by $U$, the coefficients of
    the difference representation of a transition test of level $j$ are bounded by
    $r!\,\bigl(T^{\min(j+1,L)}\bigr)^r\,U$, $r=r_{j+1}\le s$: polynomial bit length. -/)]
theorem transDiff_coeffBound (F : BlockProduct blk ι) {j : ℕ} (B : F.PrefixBasis j)
    (B' : F.PrefixBasis (j + 1)) (G : BlockProduct blk' κ) (k : Fin B.rank) (y : X → Bool)
    {T U : ℤ} (hF : F.TabBound T) (hG : G.CoeffBound U) :
    (F.transDiff B B' G k y).CoeffBound
      (B'.rank.factorial * (T ^ min (j + 1) L) ^ B'.rank * U) := by
  have hden := B'.abs_den_le hF
  rintro (i | ⟨h, i⟩)
  · change |B'.den * G.coeff i| ≤ _
    rw [abs_mul]
    exact mul_le_mul hden (hG i) (abs_nonneg _) (le_trans (abs_nonneg _) hden)
  · change |-1 * ((B'.inv * (Matrix.diagonal (F.diag j y) * B.mat)) h k * G.coeff i)| ≤ _
    rw [neg_one_mul, abs_neg, abs_mul, B.trans_apply B']
    exact mul_le_mul (B'.abs_coord_le hF _ h) (hG i) (abs_nonneg _)
      (le_trans (abs_nonneg _) hden)

end Rep

end BlockProduct

end TC0SubExp
