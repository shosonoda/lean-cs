import TC0SubExp.Main.TransferBounds
import TC0SubExp.Main.CopyReduction
import TC0SubExp.Main.TreeRefutation
import TC0SubExp.Arith.Sanity
import TC0SubExp.Defs.Statement

/-!
# The main theorem from its bounded-occurrence case (`lem:uniformtransfer`)

Theorem module on the definitions of `TC0SubExp.Main.TransferDefs`: Lemma `lem:uniformtransfer`
(`main.tex` l.1480–1500) and the common constructor in the proof of the main theorem
(`main.tex` l.362–392), in existence form.

**Hypothesis.** `SparseCase`: for every `k ≥ 2` there are `D₀`, `c` such that every
unsatisfiable CNF of width `≤ k` and occurrence number `≤ 5` on `m` declared variables has a PTK
refutation of depth `≤ D₀` and size `≤ 2^(c m / log₂ log₂ (m+4)) (|H|+2)^c`.

## Statements

Let `k ≥ 2`, and let `D₀`, `c` be the constants of the hypothesis for `k`. For every
unsatisfiable CNF `F` of width `≤ k` on `n` declared variables, with encoding length `|F|`:

* `exists_refutation_dense` (**`lem:uniformtransfer-dense`**, the bound `eq:densemain`): a
  refutation of depth `≤ max D₀ 2` and size
  `≤ 2^(C_exp g_k(n)) (|F|+2)^(C_poly)`, `C_exp = 6(k-1) p_k + c · 3k² 8^(p_k)`,
  `C_poly = (2k+1)(4c+4) + 6k + 14`.
* `exists_refutation_sparse` (**`lem:uniformtransfer-sparse`**): a refutation of depth `≤ D₀`
  whose size is `≤ 2^(c k Δ · n / log₂ log₂ (n+4)) (|F|+2)^(4c+4)` for **every** bound `Δ` on
  the number of occurrences of a variable (one refutation, chosen before `Δ`).
* `exists_refutation_common` (the common constructor): one refutation of depth `≤ max D₀ 2`
  with both bounds, in the shape of `MainTheoremFor`: `C = denseConst k c`,
  `C'(Δ) = sparseConst k c Δ = max (c k Δ) (4c+4)`.
* `mainTheoremFor_of_sparseCase`, `mainTheorem_of_sparseCase` (**`lem:uniformtransfer`**):
  `SparseCase → MainTheorem`.
* `sparseCase_of_mainTheoremFor`, `mainTheoremFor_iff_sparseCase`: conversely the main statement
  gives `SparseCase` (its third clause at `Δ = 5`), so `SparseCase` is not stronger than what
  is to be proved.
* `sparseCase_of_incidence`: `SparseCase` follows from the same statement with the exponent in
  the number of literal occurrences (the paper's "`m` incidences"), with `5kc` for `c`.

## Proof

* *Dense bound.* If `F` contains the empty clause, the one-line refutation. Otherwise take the
  sparsification tree of the set system of `F` at the balanced threshold
  `α = denseAlpha (pk k) (ell n)`. Every leaf is unsatisfiable, of width `≤ k`, with at most
  `k · leafBound k α (2n)` literal occurrences (and at most `2^k |F|_cl` clauses); the copy
  reduction (`exists_refutation_of_sparse`) refutes it in size
  `2^(c m / log₂ log₂ (m+4)) (|leaf|+2)^(4c+4) ≤ 2^(c · 3k² 8^(p_k) g_k(n)) (2^(2k)(|F|+2))^(4c+4)`
  (`sparseExponent_leaf_le`, `leaf_encLength_le`). The tree induction
  (`exists_refutation_of_leaves_cnf`) multiplies by the number of leaves
  `≤ 2^(6(k-1) p_k g_k(n))` (`card_leafWords_denseAlpha_le`) and by polynomials in
  `2^k |F|_cl` (`tree_overhead_le`, `node_poly_le`); `assembly_le` collects the factors.
* *Sparse bound.* The copy reduction applied to `F` itself gives a refutation of size
  `2^(c M / log₂ log₂ (M+4)) (|F|+2)^(4c+4)` with `M` the number of literal occurrences of `F`;
  `M ≤ k Δ n` and `sparseExponent_le_mul`.
* *Common constructor.* The smaller of the two refutations.

## Remarks

* `n` is the number of **declared** variables throughout: no renumbering of the occurring
  variables is needed, because the copy reduction of a leaf has as many variables as the leaf
  has literal occurrences, whatever `n` is. The passage "declared versus occurring variables"
  of the manuscript (l.381) disappears.
* No case distinction on `n`: all inequalities hold from `n = 0` on (`g_k(0) = 0`, and an
  unsatisfiable CNF on no variables contains the empty clause).
* The sparse refutation does not depend on `Δ`, so no monotonicity in `Δ` is needed to get the
  third clause of the main statement for all `Δ` at once.
-/

namespace TC0SubExp

open Sparsification

variable {n : ℕ}

/-! ## The general case -/

@[blueprint "aux:transfer-dense-tree"
  (statement := /-- \emph{(The general case, for a CNF without the empty clause.)} Let
    $k\ge2$, $w\ge\max(k,2)$, $\Delta_0\ge5$ and $c,D_0\in\mathbb N$, and assume
    $\mathrm{Sparse}(w,\Delta_0,D_0,S_c)$ with $S_c(m,L)=2^{c\,m/\log_2\log_2(m+4)}(L+2)^c$.
    Then every unsatisfiable CNF $F$ of width at most $k$ on $n$ declared variables that does
    not contain the empty clause has a PTK refutation of depth at most $\max(D_0,2)$ and size
    at most
    \[ 2^{C^{\rm exp}_{k,c}\,g_k(n)}\,(|F|+2)^{C^{\rm poly}_{k,c}},\qquad
       C^{\rm exp}_{k,c}=6(k-1)p_k+c\cdot3k^28^{p_k},\quad
       C^{\rm poly}_{k,c}=(2k+1)(4c+4)+6k+14. \] -/)]
theorem exists_refutation_dense_of_tree {k w Δ₀ D c : ℕ} (hk : 2 ≤ k)
    (hS : BoundedOccRefutable w Δ₀ D
      fun m N => (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((N : ℝ) + 2) ^ c)
    (hw : max k 2 ≤ w) (hΔ : 5 ≤ Δ₀) (F : CNF n) (hF : F.width ≤ k) (h0 : [] ∉ F)
    (hunsat : ¬ F.Satisfiable) :
    ∃ π : PTK.Refutation F, π.depth ≤ max D 2 ∧
      (π.size : ℝ) ≤ (2 : ℝ) ^ ((denseExpConst k c : ℝ) * g k n) *
        ((F.encLength : ℝ) + 2) ^ densePolyConst k c := by
  /-- Step 0 (the tree). The sparsification tree is taken over the $2n$ literals in
  lexicographic order (any linear order would do), at the balanced threshold
  $\alpha=\alpha(p_k,\ell_n)\ge2$. -/
  obtain ⟨e⟩ : Nonempty (Lex (Lit n) ≃ Lit n) := ⟨ofLex⟩
  have hα2 : 2 ≤ denseAlpha (pk k) (ell n) := two_le_denseAlpha _ _
  generalize hα : denseAlpha (pk k) (ell n) = α at hα2
  have hx2 : (2 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  have hQ1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * (((3 * k ^ 2 * 8 ^ pk k : ℕ) : ℝ) * g k n)) :=
    Real.one_le_rpow (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (g_nonneg k n)))
  /-- Step 1 (the leaves). Let
  $B:=2^{c\cdot3k^28^{p_k}g_k(n)}\bigl(2^{2k}(|F|+2)\bigr)^{4c+4}$. Every leaf $G$ of the
  sparsification tree of $F$ is unsatisfiable, of width at most $k$, with
  $m\le k\cdot2n(2+(k-1)4^{p-1}\alpha^p)$ literal occurrences and encoding length
  $|G|+2\le2^{2k}(|F|+2)$. The copy reduction refutes it in depth $D_0$ and size
  $2^{c\,m/\log_2\log_2(m+4)}(|G|+2)^{4c+4}\le B$. -/
  have hB0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * (((3 * k ^ 2 * 8 ^ pk k : ℕ) : ℝ) * g k n)) *
      ((2 : ℝ) ^ (2 * k) * ((F.encLength : ℝ) + 2)) ^ (4 * c + 4) := by positivity
  generalize hB : (2 : ℝ) ^ ((c : ℝ) * (((3 * k ^ 2 * 8 ^ pk k : ℕ) : ℝ) * g k n)) *
      ((2 : ℝ) ^ (2 * k) * ((F.encLength : ℝ) + 2)) ^ (4 * c + 4) = B at hB0
  have hleaf : ∀ G ∈ leaves k α (famOfCNF e F),
      ∃ π : PTK.Refutation (nodeCNF e G), π.depth ≤ D ∧ π.size ≤ ⌊B⌋₊ := by
    intro G hG
    have hunsatG := not_satisfiable_nodeCNF_of_mem_leaves e (by omega) hunsat hG
    obtain ⟨hwG, -, hnumG⟩ := nodeCNF_bounds_of_mem_leaves e hk hα2 hF h0 hG
    obtain ⟨wd, hrun, -⟩ := hG
    obtain ⟨-, hlenG, hnumG'⟩ := nodeCNF_bounds_of_run e (by omega) hF hrun
    obtain ⟨π, hd, hs⟩ := exists_refutation_of_sparse hS hw hΔ (nodeCNF e G) hwG hunsatG
    refine ⟨π, hd, Nat.le_floor (hs.trans ?_)⟩
    rw [← hα] at hnumG
    have h1 := sparseExponent_leaf_le hk n hnumG
    have h2 : ((nodeCNF e G).encLength : ℝ) + 2 ≤
        (2 : ℝ) ^ (2 * k) * ((F.encLength : ℝ) + 2) := by
      exact_mod_cast leaf_encLength_le F (nodeCNF e G) hlenG hnumG'
    rw [← hB]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg c)))
      (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
  /-- Step 2 (the tree). The tree induction gives a refutation $\pi$ of $F$ of depth at most
  $\max(D_0,2)$ and size at most
  $N\bigl(\lfloor B\rfloor P_{\rm leaf}+P_{\rm node}+P_{\rm root}\bigr)$, where $N$ is the
  number of leaves and the polynomials are taken at $M=2^k|F|_{\rm cl}$. -/
  obtain ⟨-, π, hd, hs⟩ :=
    exists_refutation_of_leaves_cnf e (by omega) hF le_rfl ⌊B⌋₊ hleaf
  refine ⟨π, hd, ?_⟩
  /-- Step 3 (the count). $N\le2^{6(k-1)p_k\,g_k(n)}$ at the balanced threshold. -/
  have hN := (card_leafWords_denseAlpha_le hk (card_eq_two_mul e) (famOfCNF e F)).2
  rw [hα] at hN
  /-- Step 4 (the polynomials). With $Y=(2k+1)(2M+1)+2\le2^{2k+2}(|F|+2)$ the bracket is at
  most $(\lfloor B\rfloor+2)\cdot8Y^3$. -/
  have hov := tree_overhead_le k (nodeBound k F.length) ⌊B⌋₊
  have hlen : F.length ≤ F.encLength := by
    rw [CNF.encLength_eq]
    omega
  have hY := node_poly_le k hlen
  generalize (2 * k + 1) * (2 * nodeBound k F.length + 1) + 2 = Y at hov hY
  have hY' : (Y : ℝ) ≤ (2 : ℝ) ^ (2 * k + 2) * ((F.encLength : ℝ) + 2) := by
    exact_mod_cast hY
  have hs' : (π.size : ℝ) ≤ ((leafWords k α (famOfCNF e F)).ncard : ℝ) *
      (((⌊B⌋₊ : ℝ) + 2) * (8 * (Y : ℝ) ^ 3)) := by
    exact_mod_cast hs.trans (Nat.mul_le_mul_left _ hov)
  /-- Step 5 (the product). $N(\lfloor B\rfloor+2)8Y^3\le
  2^{6(k-1)p_kg_k(n)}\cdot2^{c\cdot3k^28^{p_k}g_k(n)}\cdot(|F|+2)^{(2k+1)(4c+4)+6k+14}$. -/
  have hfin := assembly_le (k := k) (c := c) hx2 (Nat.cast_nonneg _) hN hQ1
    (Nat.cast_nonneg ⌊B⌋₊) ((Nat.floor_le hB0).trans (le_of_eq hB.symm)) (Nat.cast_nonneg Y) hY'
  refine hs'.trans (hfin.trans (le_of_eq ?_))
  rw [← Real.rpow_add (by norm_num)]
  unfold denseExpConst densePolyConst
  congr 2
  push_cast
  ring

@[blueprint "lem:uniformtransfer-dense"
  (statement := /-- \emph{(Occurrence reduction, general case; the bound `eq:densemain`.)} Let
    $k\ge2$, $w\ge\max(k,2)$, $\Delta_0\ge5$ and $c,D_0\in\mathbb N$, and assume that every
    unsatisfiable CNF $H$ of width at most $w$ and occurrence number at most $\Delta_0$ on $m$
    declared variables has a PTK refutation of depth at most $D_0$ and size at most
    $2^{c\,m/\log_2\log_2(m+4)}(|H|+2)^{c}$. Then every unsatisfiable CNF $F$ of width at most
    $k$ on $n$ declared variables has a PTK refutation of depth at most $\max(D_0,2)$ and size
    at most
    \[ 2^{C^{\rm exp}_{k,c}\,g_k(n)}\,(|F|+2)^{C^{\rm poly}_{k,c}},\qquad
       C^{\rm exp}_{k,c}=6(k-1)p_k+c\cdot3k^28^{p_k},\quad
       C^{\rm poly}_{k,c}=(2k+1)(4c+4)+6k+14. \]
    Here $n$ is the number of declared variables (no renumbering), and $n=0$ is included. -/)]
theorem exists_refutation_dense {k w Δ₀ D c : ℕ} (hk : 2 ≤ k)
    (hS : BoundedOccRefutable w Δ₀ D
      fun m N => (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((N : ℝ) + 2) ^ c)
    (hw : max k 2 ≤ w) (hΔ : 5 ≤ Δ₀) (F : CNF n) (hF : F.width ≤ k)
    (hunsat : ¬ F.Satisfiable) :
    ∃ π : PTK.Refutation F, π.depth ≤ max D 2 ∧
      (π.size : ℝ) ≤ (2 : ℝ) ^ ((denseExpConst k c : ℝ) * g k n) *
        ((F.encLength : ℝ) + 2) ^ densePolyConst k c := by
  by_cases h0 : [] ∈ F
  · /-- Step 1: if $F$ contains the empty clause, the one-line refutation $\Rightarrow$ has
    depth $0$ and size $1$, and the bound is at least $1$. -/
    obtain ⟨π, hd, hs⟩ := Sanity.exists_refutation_of_nil_mem h0
    refine ⟨π, by omega, ?_⟩
    rw [hs, Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (g_nonneg k n)))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]))
  · /-- Step 2: otherwise the sparsification tree of $F$ over the literals in lexicographic
    order, at the balanced threshold. -/
    exact exists_refutation_dense_of_tree hk hS hw hΔ F hF h0 hunsat

/-! ## The bounded-occurrence case -/

@[blueprint "lem:uniformtransfer-sparse"
  (statement := /-- \emph{(Occurrence reduction, bounded-occurrence case.)} Let
    $w\ge\max(k,2)$, $\Delta_0\ge5$ and $c,D_0\in\mathbb N$, and assume that every unsatisfiable
    CNF $H$ of width at most $w$ and occurrence number at most $\Delta_0$ on $m$ declared
    variables has a PTK refutation of depth at most $D_0$ and size at most
    $2^{c\,m/\log_2\log_2(m+4)}(|H|+2)^{c}$. Then every unsatisfiable CNF $F$ of width at most
    $k$ on $n$ declared variables has a PTK refutation $\pi$ of depth at most $D_0$ such that
    for every $\Delta$ with every variable in at most $\Delta$ clauses of $F$:
    \[ |\pi|\le2^{c\,k\,\Delta\cdot n/\log_2\log_2(n+4)}\,(|F|+2)^{4c+4}. \]
    The refutation is chosen before $\Delta$ (it is the copy reduction applied to $F$
    itself); its size is at most $2^{c\,M/\log_2\log_2(M+4)}(|F|+2)^{4c+4}$ with $M\le k\Delta n$
    the number of literal occurrences of $F$. -/)]
theorem exists_refutation_sparse {k w Δ₀ D c : ℕ}
    (hS : BoundedOccRefutable w Δ₀ D
      fun m N => (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((N : ℝ) + 2) ^ c)
    (hw : max k 2 ≤ w) (hΔ : 5 ≤ Δ₀) (F : CNF n) (hF : F.width ≤ k)
    (hunsat : ¬ F.Satisfiable) :
    ∃ π : PTK.Refutation F, π.depth ≤ D ∧ ∀ Δ : ℕ, F.maxOcc ≤ Δ →
      (π.size : ℝ) ≤ (2 : ℝ) ^ (((c * k * Δ : ℕ) : ℝ) * sparseExponent n) *
        ((F.encLength : ℝ) + 2) ^ (4 * c + 4) := by
  /-- Step 1: the copy reduction of $F$ itself: a refutation of depth at most $D_0$ and size
  at most $2^{c\,M/\log_2\log_2(M+4)}(|F|+2)^{4c+4}$, $M$ the number of literal occurrences. -/
  obtain ⟨π, hd, hs⟩ := exists_refutation_of_sparse hS hw hΔ F hF hunsat
  refine ⟨π, hd, fun Δ hΔ' => hs.trans ?_⟩
  /-- Step 2: $M\le k\Delta n$, hence
  $M/\log_2\log_2(M+4)\le k\Delta\cdot n/\log_2\log_2(n+4)$. -/
  have h1 : sparseExponent F.numLits ≤ ((k * Δ : ℕ) : ℝ) * sparseExponent n :=
    sparseExponent_le_mul (by
      rw [mul_assoc]
      exact CNF.numLits_le_mul F k Δ hF hΔ')
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (by positivity)
  calc (c : ℝ) * sparseExponent F.numLits
      ≤ (c : ℝ) * (((k * Δ : ℕ) : ℝ) * sparseExponent n) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg c)
    _ = ((c * k * Δ : ℕ) : ℝ) * sparseExponent n := by
        push_cast
        ring

/-! ## The common constructor -/

@[blueprint "lem:uniformtransfer-common"
  (statement := /-- \emph{(The common constructor.)} Let $k\ge2$, $w\ge\max(k,2)$,
    $\Delta_0\ge5$ and $c,D_0\in\mathbb N$, and assume that every unsatisfiable CNF $H$ of width
    at most $w$ and occurrence number at most $\Delta_0$ on $m$ declared variables has a PTK
    refutation of depth at most $D_0$ and size at most $2^{c\,m/\log_2\log_2(m+4)}(|H|+2)^{c}$.
    Then every unsatisfiable CNF $F$ of width at most $k$ on $n$ declared variables has
    \emph{one} PTK refutation $\pi$ with
    \begin{enumerate}
    \item $\mathrm{depth}(\pi)\le\max(D_0,2)$;
    \item $|\pi|\le2^{C\,g_k(n)}(|F|+2)^{C}$, $C=C_{k,c}=\max\bigl(6(k-1)p_k+c\cdot3k^28^{p_k},\
      (2k+1)(4c+4)+6k+14\bigr)$;
    \item for every $\Delta$ such that every variable occurs in at most $\Delta$ clauses of $F$:
      $|\pi|\le2^{C'(\Delta)\,n/\log_2\log_2(n+4)}(|F|+2)^{C'(\Delta)}$,
      $C'(\Delta)=\max(c\,k\,\Delta,\ 4c+4)$.
    \end{enumerate}
    ($\pi$ is the smaller of the refutation of the general case and the refutation of the
    bounded-occurrence case; this replaces the alternation of two computations in the
    paper.) -/)]
theorem exists_refutation_common {k w Δ₀ D c : ℕ} (hk : 2 ≤ k)
    (hS : BoundedOccRefutable w Δ₀ D
      fun m N => (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((N : ℝ) + 2) ^ c)
    (hw : max k 2 ≤ w) (hΔ : 5 ≤ Δ₀) (F : CNF n) (hF : F.width ≤ k)
    (hunsat : ¬ F.Satisfiable) :
    ∃ π : PTK.Refutation F, π.depth ≤ max D 2 ∧
      (π.size : ℝ) ≤ (2 : ℝ) ^ ((denseConst k c : ℝ) * g k n) *
        ((F.encLength : ℝ) + 2) ^ denseConst k c ∧
      ∀ Δ : ℕ, F.maxOcc ≤ Δ →
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((sparseConst k c Δ : ℝ) * sparseExponent n) *
          ((F.encLength : ℝ) + 2) ^ sparseConst k c Δ := by
  have hx1 : (1 : ℝ) ≤ (F.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg F.encLength : (0 : ℝ) ≤ F.encLength)]
  /-- Step 1: the refutation $\pi_1$ of the general case and the refutation $\pi_2$ of the
  bounded-occurrence case. -/
  obtain ⟨π₁, hd₁, hs₁⟩ := exists_refutation_dense hk hS hw hΔ F hF hunsat
  obtain ⟨π₂, hd₂, hs₂⟩ := exists_refutation_sparse hS hw hΔ F hF hunsat
  /-- Step 2: both bounds in the shape of the main statement (one constant for the exponent
  and for the degree). -/
  have hdense : ∀ s : ℕ, s ≤ π₁.size →
      (s : ℝ) ≤ (2 : ℝ) ^ ((denseConst k c : ℝ) * g k n) *
        ((F.encLength : ℝ) + 2) ^ denseConst k c := fun s hs =>
    ((Nat.cast_le (α := ℝ)).2 hs).trans (hs₁.trans
      (mainBound_le (le_max_left _ _) (le_max_right _ _) (g_nonneg k n) hx1))
  have hsparse : ∀ s : ℕ, s ≤ π₂.size → ∀ Δ : ℕ, F.maxOcc ≤ Δ →
      (s : ℝ) ≤ (2 : ℝ) ^ ((sparseConst k c Δ : ℝ) * sparseExponent n) *
        ((F.encLength : ℝ) + 2) ^ sparseConst k c Δ := fun s hs Δ hΔ' =>
    ((Nat.cast_le (α := ℝ)).2 hs).trans ((hs₂ Δ hΔ').trans
      (mainBound_le (le_max_left _ _) (le_max_right _ _) (sparseExponent_nonneg n) hx1))
  /-- Step 3: take the smaller of $\pi_1$ and $\pi_2$. -/
  rcases le_total π₁.size π₂.size with h | h
  · exact ⟨π₁, hd₁, hdense _ le_rfl, hsparse _ h⟩
  · exact ⟨π₂, hd₂.trans (le_max_left _ _), hdense _ h, hsparse _ le_rfl⟩

/-! ## The main reduction -/

@[blueprint "lem:uniformtransfer-for"
  (statement := /-- $\mathrm{SparseCase}$ implies the main statement relative to every
    arithmetic package $\mathcal A$, with the constants $D=\max(D_0,2)$, $C=C_{k,c}$ and
    $C'(\Delta)=\max(c\,k\,\Delta,4c+4)$, where $D_0$ and $c$ are the constants of
    $\mathrm{SparseCase}$ for the width bound $k$. (The package is not used.) -/)]
theorem mainTheoremFor_of_sparseCase (h : SparseCase) (A : ArithPackage) : MainTheoremFor A := by
  intro k hk
  obtain ⟨D, c, hS⟩ := h k hk
  exact ⟨max D 2, denseConst k c, sparseConst k c, fun _ F hF hunsat =>
    exists_refutation_common hk hS (max_le le_rfl hk) le_rfl F hF hunsat⟩

@[blueprint "lem:uniformtransfer"
  (statement := /-- \emph{Occurrence reduction and quantitative fixed-depth transfer (existence
    form).} Assume $\mathrm{SparseCase}$: for every width bound $k\ge2$ there are $D_0,c$ such
    that every unsatisfiable CNF $H$ of width at most $k$ and occurrence number at most five
    on $m$ declared variables has a PTK refutation of depth at most $D_0$ and size at most
    $2^{c\,m/\log_2\log_2(m+4)}(|H|+2)^{c}$. Then the main theorem holds: for every $k\ge2$
    every unsatisfiable CNF $F$ of width at most $k$ on $n$ declared variables has one PTK
    refutation of depth at most $\max(D_0,2)$, of size at most $2^{C\,g_k(n)}(|F|+2)^{C}$, and
    of size at most $2^{C'(\Delta)\,n/\log_2\log_2(n+4)}(|F|+2)^{C'(\Delta)}$ whenever every
    variable occurs in at most $\Delta$ clauses, with
    $C=\max\bigl(6(k-1)p_k+c\cdot3k^28^{p_k},(2k+1)(4c+4)+6k+14\bigr)$ and
    $C'(\Delta)=\max(c\,k\,\Delta,4c+4)$. -/)]
theorem mainTheorem_of_sparseCase (h : SparseCase) : MainTheorem :=
  fun A => mainTheoremFor_of_sparseCase h A

/-! ## The hypothesis is not stronger than the conclusion -/

@[blueprint "aux:transfer-sparsecase-of-main"
  (statement := /-- Conversely, the main statement relative to an arithmetic package implies
    $\mathrm{SparseCase}$: its third clause at $\Delta=5$, with $D_0=D$ and $c=C'(5)$. So
    $\mathrm{SparseCase}$ is exactly the bounded-occurrence part of the main statement at the
    occurrence bound five. -/)]
theorem sparseCase_of_mainTheoremFor {A : ArithPackage} (h : MainTheoremFor A) : SparseCase := by
  intro k hk
  obtain ⟨D, _, Cs, hmain⟩ := h k hk
  refine ⟨D, Cs 5, fun m H hw hocc hunsat => ?_⟩
  obtain ⟨π, hd, -, hs⟩ := hmain m H hw hunsat
  exact ⟨π, hd, hs 5 hocc⟩

@[blueprint "aux:transfer-main-iff-sparsecase"
  (statement := /-- For every arithmetic package $\mathcal A$: the main statement relative to
    $\mathcal A$ holds if and only if $\mathrm{SparseCase}$ holds. -/)]
theorem mainTheoremFor_iff_sparseCase (A : ArithPackage) : MainTheoremFor A ↔ SparseCase :=
  ⟨sparseCase_of_mainTheoremFor, fun h => mainTheoremFor_of_sparseCase h A⟩

@[blueprint "aux:transfer-sparsecase-of-incidence"
  (statement := /-- \emph{($\mathrm{SparseCase}$ from a bound in the number of incidences.)}
    Assume that for every $k\ge2$ there are $D,c$ such that every unsatisfiable CNF $H$ of
    width at most $k$ and occurrence number at most five, with $M$ literal occurrences, has a
    PTK refutation of depth at most $D$ and size at most
    $2^{c\,M/\log_2\log_2(M+4)}(|H|+2)^{c}$ (the form of the paper: \emph{size on $m$
    incidences}). Then $\mathrm{SparseCase}$ holds, with the constant $5kc$: on $m$ declared
    variables $M\le5km$. -/)]
theorem sparseCase_of_incidence
    (h : ∀ k : ℕ, 2 ≤ k → ∃ D c : ℕ, ∀ (m : ℕ) (H : CNF m), H.width ≤ k → H.maxOcc ≤ 5 →
      ¬ H.Satisfiable → ∃ π : PTK.Refutation H, π.depth ≤ D ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((c : ℝ) * sparseExponent H.numLits) *
          ((H.encLength : ℝ) + 2) ^ c) :
    SparseCase := by
  intro k hk
  obtain ⟨D, c, hc⟩ := h k hk
  refine ⟨D, 5 * k * c, fun m H hw hocc hunsat => ?_⟩
  obtain ⟨π, hd, hs⟩ := hc m H hw hocc hunsat
  refine ⟨π, hd, hs.trans ?_⟩
  have h1 : sparseExponent H.numLits ≤ ((k * 5 : ℕ) : ℝ) * sparseExponent m :=
    sparseExponent_le_mul (by
      rw [mul_assoc]
      exact CNF.numLits_le_mul H k 5 hw hocc)
  have hx1 : (1 : ℝ) ≤ (H.encLength : ℝ) + 2 := by
    linarith [(Nat.cast_nonneg H.encLength : (0 : ℝ) ≤ H.encLength)]
  have hcc : c ≤ 5 * k * c := Nat.le_mul_of_pos_left c (by omega)
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (pow_le_pow_right₀ hx1 hcc) (by positivity) (by positivity)
  calc (c : ℝ) * sparseExponent H.numLits
      ≤ (c : ℝ) * (((k * 5 : ℕ) : ℝ) * sparseExponent m) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg c)
    _ = ((5 * k * c : ℕ) : ℝ) * sparseExponent m := by
        push_cast
        ring

end TC0SubExp
