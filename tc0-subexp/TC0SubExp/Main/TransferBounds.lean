import TC0SubExp.Main.TransferDefs
import TC0SubExp.Main.TreeRefutationDefs
import TC0SubExp.Main.GLittleO
import TC0SubExp.Sparsification.Exponent

/-!
# The bookkeeping of the occurrence reduction

The inequalities used in `TC0SubExp.Main.Transfer` (Lemma `lem:uniformtransfer`). Nothing here
is about proofs: real analysis of the exponent `x / log₂ log₂ (x+4)` and elementary estimates
of the polynomials of the tree induction.

## The exponent of the bounded-occurrence case

* `sparseExponent_mul_le`: `(a n) / log₂ log₂ (a n + 4) ≤ a · n / log₂ log₂ (n + 4)` for all
  natural numbers `a`, `n` (including `a = 0` and `n = 0`). With the monotonicity
  `sparseExponent_mono` (proved in `TC0SubExp.Main.GLittleO`, on all of `ℕ`) this is the
  passage from `M ≤ k Δ n` incidences to `n` variables in the bounded-occurrence case.
* `sparseExponent_leaf_le` (the second term of `eq:densebalance`): if `m` is at most `k` times
  the bound `leafBound k α (2n)` on the number of clauses of a leaf at the balanced threshold
  `α = denseAlpha (pk k) (ell n)`, then `m / log₂ log₂ (m+4) ≤ 3 k² 8^(p_k) g_k(n)`, for all
  `k ≥ 2` and all `n ≥ 0`. A leaf may have far fewer than `n` literal occurrences, and then
  `log₂ log₂ (m+4)` is much smaller than `ℓ_n`; the comparison of the double logarithms is
  therefore made at the upper bound `M = k · leafBound ≥ n` after the monotonicity in `m`
  (`sparseExponent_le_of_le`).

## The polynomials of the tree induction

With `M = 2^k |F|_cl` (the bound on the number of clauses of a node), `L = |F|` the encoding
length and `Y = (2k+1)(2M+1)+2`:

* `tree_overhead_le`: `S P_leaf + P_node + P_root ≤ (S+2) · 8Y³`;
* `node_poly_le`: `Y ≤ 2^(2k+2) (L+2)`;
* `leaf_encLength_le`: a node has encoding length `+ 2` at most `2^(2k) (L+2)`;
* `assembly_le`: the final product is at most `P Q (L+2)^((2k+1)(4c+4)+6k+14)`;
* `mainBound_le`: `2^(C₁ e) x^(C₂) ≤ 2^(C e) x^C` for `C₁, C₂ ≤ C`;
* `sparseConst_mono`: `Δ ↦ max (c k Δ) (4c+4)` is nondecreasing.

All statements were tested numerically before the proofs: the two inequalities on the
exponent over `k = 2,…,6` and `n` from `0` to `2^(2^16)` (all `n < 3000`, and `n` around the
powers of two and around the jumps `2^(2^j) - 16` of `ℓ_n`), the others on random values.
-/

namespace TC0SubExp

open Sparsification

/-! ## The exponent of the bounded-occurrence case -/

@[simp, blueprint "aux:transfer-sparse-exponent-zero"
  (statement := /-- $0/\log_2\log_2(0+4)=0$. -/)]
theorem sparseExponent_zero : sparseExponent 0 = 0 := by
  simp [sparseExponent]

@[blueprint "aux:transfer-sparse-exponent-mul"
  (statement := /-- For all natural numbers $a,n$:
    \[ \frac{an}{\log_2\log_2(an+4)}\le a\cdot\frac{n}{\log_2\log_2(n+4)}. \]
    (For $a\ge1$ the denominator on the left is the larger one; for $a=0$ both sides are $0$.)
    -/)]
theorem sparseExponent_mul_le (a n : ℕ) :
    sparseExponent (a * n) ≤ (a : ℝ) * sparseExponent n := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hn : (n : ℝ) ≤ (a : ℝ) * (n : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left n ha
    have hΛ := loglog_add_four_le (Nat.cast_nonneg n) hn
    have hΛn := one_le_logb_logb_add_four n
    unfold sparseExponent
    rw [← mul_div_assoc]
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) hΛ

@[blueprint "aux:transfer-sparse-exponent-incidences"
  (statement := /-- For natural numbers $m,a,n$ with $m\le an$:
    $m/\log_2\log_2(m+4)\le a\cdot n/\log_2\log_2(n+4)$. (Monotonicity, then the previous
    inequality.) With $m$ the number of literal occurrences of a CNF of width at most $k$ and
    occurrence number at most $\Delta$ on $n$ variables, $a=k\Delta$. -/)]
theorem sparseExponent_le_mul {m a n : ℕ} (h : m ≤ a * n) :
    sparseExponent m ≤ (a : ℝ) * sparseExponent n :=
  (sparseExponent_mono h).trans (sparseExponent_mul_le a n)

/-! ## The exponent of a leaf of the sparsification tree -/

@[blueprint "aux:transfer-self-le-leaf-bound"
  (statement := /-- For $k\ge1$ and all $\alpha,n$: $n\le k\cdot2n\bigl(2+(k-1)4^{p-1}
    \alpha^{p}\bigr)$, $p=2^{k-2}$: the bound on the number of literal occurrences of a leaf is
    at least the number of variables. -/)]
theorem self_le_leafBound_mul {k : ℕ} (hk : 1 ≤ k) (α n : ℕ) :
    n ≤ leafBound k α (2 * n) * k := by
  unfold leafBound
  calc n ≤ 2 * n * 2 := by omega
    _ ≤ 2 * n * (2 + (k - 1) * (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2))) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ ≤ 2 * n * (2 + (k - 1) * (4 ^ (2 ^ (k - 2) - 1) * α ^ 2 ^ (k - 2))) * k :=
        Nat.le_mul_of_pos_right _ (by omega)

@[blueprint "aux:transfer-leaf-exponent"
  (statement := /-- \emph{(The exponent of a leaf; second term of `eq:densebalance`.)} Let
    $k\ge2$, $n\ge0$, $p=p_k$, $\alpha=\alpha(p,\ell_n)$ the balanced flower threshold and
    $B=2n\bigl(2+(k-1)4^{p-1}\alpha^{p}\bigr)$ the bound on the number of clauses of a leaf.
    For every natural number $m\le kB$:
    \[ \frac{m}{\log_2\log_2(m+4)}\le3k^2\,8^{p_k}\,g_k(n). \]
    The comparison of $\log_2\log_2(m+4)$ with $\ell_n$ is made at $m=kB\ge n$ (monotonicity in
    $m$ first): a leaf may have far fewer than $n$ literal occurrences. The inequality holds for
    all $n$, including $n=0$ (both sides are $0$). -/)]
theorem sparseExponent_leaf_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {m : ℕ}
    (hm : m ≤ leafBound k (denseAlpha (pk k) (ell n)) (2 * n) * k) :
    sparseExponent m ≤ ((3 * k ^ 2 * 8 ^ pk k : ℕ) : ℝ) * g k n := by
  have hn := self_le_leafBound_mul (by omega : 1 ≤ k) (denseAlpha (pk k) (ell n)) n
  /-- Step 1: monotone majorant, $m/\log_2\log_2(m+4)\le3kB/\ell_n$ because $m\le kB$ and
  $n\le kB$. -/
  have h1 := sparseExponent_le_of_le hm hn
  /-- Step 2: the balance, $B/\ell_n\le k\,8^{p_k}g_k(n)$. -/
  have h2 := leafBound_denseAlpha_div_le hk n
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  calc sparseExponent m
      ≤ 3 * ((leafBound k (denseAlpha (pk k) (ell n)) (2 * n) * k : ℕ) : ℝ) / (ell n : ℝ) := h1
    _ = 3 * (k : ℝ) *
          ((leafBound k (denseAlpha (pk k) (ell n)) (2 * n) : ℝ) / (ell n : ℝ)) := by
        push_cast
        ring
    _ ≤ 3 * (k : ℝ) * (((k * 8 ^ pk k : ℕ) : ℝ) * g k n) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((3 * k ^ 2 * 8 ^ pk k : ℕ) : ℝ) * g k n := by
        push_cast
        ring

/-! ## The polynomials of the tree induction -/

@[blueprint "aux:transfer-two-mul-le-two-pow"
  (statement := /-- $2k+1\le2^{k+1}$ for every natural number $k$. -/)]
lemma two_mul_add_one_le_two_pow (k : ℕ) : 2 * k + 1 ≤ 2 ^ (k + 1) := by
  have h : k < 2 ^ k := Nat.lt_two_pow_self
  rw [pow_succ]
  omega

@[blueprint "aux:transfer-tree-overhead"
  (statement := /-- For natural numbers $k,M,S$, with $Y:=(2k+1)(2M+1)+2$:
    \[ S\,P_{\rm leaf}(k,M)+P_{\rm node}(k,M)+P_{\rm root}(k,M,k)\le(S+2)\cdot8Y^3. \]
    (Each of $P_{\rm leaf}=6((2k+1)M+1)^2$, $P_{\rm node}=8Y^3$ and
    $P_{\rm root}=M(2k+1+6((2k+1)M+1))\le7Y^2$ is at most $8Y^3$.) -/)]
lemma tree_overhead_le (k M S : ℕ) :
    S * leafFactor k M + nodeCost k M + rootCost k M k ≤
      (S + 2) * (8 * ((2 * k + 1) * (2 * M + 1) + 2) ^ 3) := by
  unfold leafFactor nodeCost rootCost
  have hexp : (2 * k + 1) * (2 * M + 1) + 2 = 2 * ((2 * k + 1) * M) + 2 * k + 3 := by ring
  have hMP : M ≤ (2 * k + 1) * M := Nat.le_mul_of_pos_left M (by omega)
  generalize (2 * k + 1) * (2 * M + 1) + 2 = Y at hexp ⊢
  generalize (2 * k + 1) * M = P at hexp hMP ⊢
  have hP : P + 1 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have h23 : Y ^ 2 ≤ Y ^ 3 := Nat.pow_le_pow_right hY1 (by norm_num)
  have hlf : 6 * (P + 1) ^ 2 ≤ 8 * Y ^ 3 := by
    have h := Nat.pow_le_pow_left hP 2
    omega
  have hrc : M * (2 * k + 1 + 6 * (P + 1)) ≤ 8 * Y ^ 3 := by
    calc M * (2 * k + 1 + 6 * (P + 1)) ≤ Y * (7 * Y) := Nat.mul_le_mul (by omega) (by omega)
      _ = 7 * Y ^ 2 := by ring
      _ ≤ 8 * Y ^ 3 := by omega
  calc S * (6 * (P + 1) ^ 2) + 8 * Y ^ 3 + M * (2 * k + 1 + 6 * (P + 1))
      ≤ S * (8 * Y ^ 3) + 8 * Y ^ 3 + 8 * Y ^ 3 :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left S hlf) _) hrc
    _ = (S + 2) * (8 * Y ^ 3) := by ring

@[blueprint "aux:transfer-node-poly"
  (statement := /-- For natural numbers $k$ and $m\le L$, with $M=2^km$:
    $(2k+1)(2M+1)+2\le2^{2k+2}(L+2)$. -/)]
lemma node_poly_le (k : ℕ) {len L : ℕ} (h : len ≤ L) :
    (2 * k + 1) * (2 * nodeBound k len + 1) + 2 ≤ 2 ^ (2 * k + 2) * (L + 2) := by
  have hA := two_mul_add_one_le_two_pow k
  have hA2 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : 2 ^ (2 * k + 2) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hnb : 2 * nodeBound k len = 2 ^ (k + 1) * len := by
    unfold nodeBound
    rw [pow_succ]
    ring
  rw [hpow, hnb]
  generalize 2 ^ (k + 1) = A at hA hA2
  have h1 : A * len + 1 ≤ A * (L + 1) := by
    have := Nat.mul_le_mul_left A h
    have hA1 : A * (L + 1) = A * L + A := by ring
    omega
  have h2 : 2 ≤ A * A := by nlinarith
  calc (2 * k + 1) * (A * len + 1) + 2 ≤ A * (A * (L + 1)) + A * A :=
        Nat.add_le_add (Nat.mul_le_mul hA h1) h2
    _ = A * A * (L + 2) := by ring

@[blueprint "aux:transfer-leaf-enclength"
  (statement := /-- Let $F,G$ be CNFs on the same $n$ declared variables, $F$ with $m$
    clauses, and let $G$ have at most $2^km$ clauses and at most $2^km\,k$ literal occurrences
    (as every node of the sparsification tree of $F$). Then $|G|+2\le2^{2k}(|F|+2)$ for the
    encoding lengths. -/)]
lemma leaf_encLength_le {k n : ℕ} (F G : CNF n) (h1 : G.length ≤ nodeBound k F.length)
    (h2 : G.numLits ≤ nodeBound k F.length * k) :
    G.encLength + 2 ≤ 2 ^ (2 * k) * (F.encLength + 2) := by
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  unfold nodeBound at h1 h2
  rw [hpow]
  change n + G.length + G.numLits + 2 ≤ 2 ^ k * 2 ^ k * (n + F.length + F.numLits + 2)
  generalize 2 ^ k = B at hk h1 h2 ⊢
  generalize F.length = len at h1 h2 ⊢
  generalize F.numLits = lits
  have h3 : B * len * (k + 1) ≤ B * len * B := Nat.mul_le_mul_left _ hk
  have h4 : B * len * (k + 1) = B * len + B * len * k := by ring
  have hQ : 1 ≤ B * B := Nat.mul_pos (by omega) (by omega)
  have h5 : B * len * B = B * B * len := by ring
  generalize B * B = Q at hQ h5 ⊢
  have e1 : n ≤ Q * n := Nat.le_mul_of_pos_left n hQ
  have e3 : Q * (n + len + lits + 2) = Q * n + Q * len + Q * lits + Q * 2 := by ring
  omega

/-! ## The final product -/

@[blueprint "aux:transfer-two-pow-mul"
  (statement := /-- For real $x\ge2$ and a natural number $j$: $2^jx\le x^{j+1}$. -/)]
lemma two_pow_mul_le_pow {x : ℝ} (hx : 2 ≤ x) (j : ℕ) : (2 : ℝ) ^ j * x ≤ x ^ (j + 1) := by
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx j) (by linarith)

@[blueprint "aux:transfer-assembly"
  (statement := /-- \emph{(The final product.)} Let $k,c$ be natural numbers and
    $N,S,Y,x,P,Q$ reals with $x\ge2$, $0\le N\le P$, $Q\ge1$,
    $0\le S\le Q\,(2^{2k}x)^{4c+4}$ and $0\le Y\le2^{2k+2}x$. Then
    \[ N\,(S+2)\,8Y^3\le P\,Q\,x^{(2k+1)(4c+4)+6k+14}. \]
    (Because $2^jx\le x^{j+1}$, $S+2\le3Q\,x^{(2k+1)(4c+4)}$, $Y^3\le x^{6k+9}$ and
    $24\le x^5$.) It is used with $N$ the number of leaves, $S$ the size of a leaf refutation,
    $Y=(2k+1)(2M+1)+2$ and $x=|F|+2$. -/)]
lemma assembly_le {k c : ℕ} {N S Y x P Q : ℝ} (hx : 2 ≤ x) (hN0 : 0 ≤ N) (hN : N ≤ P)
    (hQ : 1 ≤ Q) (hS0 : 0 ≤ S) (hS : S ≤ Q * ((2 : ℝ) ^ (2 * k) * x) ^ (4 * c + 4))
    (hY0 : 0 ≤ Y) (hY : Y ≤ (2 : ℝ) ^ (2 * k + 2) * x) :
    N * ((S + 2) * (8 * Y ^ 3)) ≤ P * Q * x ^ ((2 * k + 1) * (4 * c + 4) + 6 * k + 14) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hP0 : 0 ≤ P := hN0.trans hN
  have hQ0 : 0 ≤ Q := by linarith
  /-- Step 1: $(2^{2k}x)^{4c+4}\le R:=x^{(2k+1)(4c+4)}$, so $S+2\le3QR$. -/
  have hR : ((2 : ℝ) ^ (2 * k) * x) ^ (4 * c + 4) ≤ x ^ ((2 * k + 1) * (4 * c + 4)) := by
    rw [pow_mul x]
    exact pow_le_pow_left₀ (by positivity) (two_pow_mul_le_pow hx _) _
  have hR1 : 1 ≤ x ^ ((2 * k + 1) * (4 * c + 4)) := one_le_pow₀ hx1
  have hexp : x ^ ((2 * k + 1) * (4 * c + 4) + 6 * k + 14) =
      x ^ ((2 * k + 1) * (4 * c + 4)) * (x ^ 5 * x ^ (6 * k + 9)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  rw [hexp]
  generalize x ^ ((2 * k + 1) * (4 * c + 4)) = R at hR hR1 ⊢
  have hQR : 1 ≤ Q * R := one_le_mul_of_one_le_of_one_le hQ hR1
  have hS' : S + 2 ≤ 3 * (Q * R) := by
    have h : S ≤ Q * R := hS.trans (mul_le_mul_of_nonneg_left hR hQ0)
    linarith
  /-- Step 2: $Y^3\le x^{6k+9}$ and $24\le x^5$. -/
  have hY3 : Y ^ 3 ≤ x ^ (6 * k + 9) := by
    have h1 : Y ≤ x ^ (2 * k + 2 + 1) := hY.trans (two_pow_mul_le_pow hx _)
    calc Y ^ 3 ≤ (x ^ (2 * k + 2 + 1)) ^ 3 := pow_le_pow_left₀ hY0 h1 3
      _ = x ^ (6 * k + 9) := by
          rw [← pow_mul]
          congr 1
          ring
  have h24 : (24 : ℝ) ≤ x ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 5
    norm_num at h
    linarith
  have hX0 : (0 : ℝ) ≤ x ^ (6 * k + 9) := pow_nonneg hx0 _
  /-- Step 3: multiply. -/
  calc N * ((S + 2) * (8 * Y ^ 3))
      ≤ P * ((3 * (Q * R)) * (8 * x ^ (6 * k + 9))) :=
        mul_le_mul hN
          (mul_le_mul hS' (by linarith) (by positivity) (by linarith))
          (mul_nonneg (by linarith) (mul_nonneg (by norm_num) (pow_nonneg hY0 3))) hP0
    _ = P * Q * R * (24 * x ^ (6 * k + 9)) := by ring
    _ ≤ P * Q * R * (x ^ 5 * x ^ (6 * k + 9)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h24 hX0)
          (mul_nonneg (mul_nonneg hP0 hQ0) (by linarith))
    _ = P * Q * (R * (x ^ 5 * x ^ (6 * k + 9))) := by ring

@[blueprint "aux:transfer-main-bound-le"
  (statement := /-- For natural numbers $C_1,C_2\le C$ and reals $e\ge0$, $x\ge1$:
    $2^{C_1e}x^{C_2}\le2^{Ce}x^{C}$. So a bound with two constants (one for the exponent, one
    for the degree of the polynomial factor) gives the bound of the main statement with their
    maximum. -/)]
lemma mainBound_le {C₁ C₂ C : ℕ} (h1 : C₁ ≤ C) (h2 : C₂ ≤ C) {e x : ℝ} (he : 0 ≤ e)
    (hx : 1 ≤ x) :
    (2 : ℝ) ^ ((C₁ : ℝ) * e) * x ^ C₂ ≤ (2 : ℝ) ^ ((C : ℝ) * e) * x ^ C := by
  have h3 : (2 : ℝ) ^ ((C₁ : ℝ) * e) ≤ (2 : ℝ) ^ ((C : ℝ) * e) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) he)
  have h4 : x ^ C₂ ≤ x ^ C := pow_le_pow_right₀ hx h2
  exact mul_le_mul h3 h4 (by positivity) (by positivity)

@[blueprint "aux:transfer-sparse-const-mono"
  (statement := /-- $\Delta\mapsto C'_{k,c}(\Delta)=\max(c\,k\,\Delta,4c+4)$ is nondecreasing:
    the constant of the bounded-occurrence clause for a bound $\Delta$ also serves every
    smaller bound. -/)]
theorem sparseConst_mono (k c : ℕ) : Monotone (sparseConst k c) :=
  fun _ _ h => max_le_max (Nat.mul_le_mul_left _ h) le_rfl

end TC0SubExp
