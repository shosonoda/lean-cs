import TC0SubExp.Uniform.Side.PolyDetCert

/-!
# Tagged and block determinants on first-order data (continuation of `PolyDetCert.lean`)

* **The entry table.** A computable twin `entryTabC D` of the table `entryTab D` of the
  coefficient lists of the entry polynomials `e_m(t)` (the integers `g_j(m)` of `layerCoeff`):
  binomial coefficients by descending factorials and one exact division, generalized binomial
  coefficients of negative integers by `Ring.choose_neg`, powers as products of lists.
  `entryTabC_eq : entryTabC D = entryTab D`, `entryTabC_polyTime`; the table of a tagged
  determinant from `(D, labels, K)` alone: `detTableL`, `detTableL_eq`, `detTableL_polyTime`.
-/

namespace TC0SubExp.Uniform.Side

open Kernel PermList

/-! ## The entry table -/

/-- The binomial coefficient by descending factorials and one exact division. -/
@[blueprint "uni:pdc2-choose-c"
  (statement := /-- $\binom nk=\bigl(\prod_{i<k}(n-i)\bigr)/\prod_{i<k}(i+1)$, computed in
    $\mathbb Z$. -/)]
def chooseC (n k : ℕ) : ℤ :=
  ((List.range k).map fun i => ((n - i : ℕ) : ℤ)).prod /
    ((List.range k).map fun i => ((i + 1 : ℕ) : ℤ)).prod

@[blueprint "uni:pdc2-choose-c-eq"
  (statement := /-- The computed binomial coefficient is $\binom nk$. -/)]
theorem chooseC_eq (n k : ℕ) : chooseC n k = (n.choose k : ℤ) := by
  have h1 : ∀ k, ((List.range k).map fun i => ((n - i : ℕ) : ℤ)).prod =
      (n.descFactorial k : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Nat.descFactorial_succ]
      simp [mul_comm]
  have h2 : ∀ k, ((List.range k).map fun i => ((i + 1 : ℕ) : ℤ)).prod =
      (k.factorial : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Nat.factorial_succ]
      simp [mul_comm]
  rw [chooseC, h1, h2, ← Int.natCast_div, ← Nat.choose_eq_descFactorial_div_factorial]

/-- A power as the product of a list. -/
@[blueprint "uni:pdc2-pow-z"
  (statement := /-- $z^n$ as the product of $n$ copies of $z$. -/)]
def powZ (z : ℤ) (n : ℕ) : ℤ := (List.replicate n z).prod

@[blueprint "uni:pdc2-pow-z-eq"
  (statement := /-- The product of $n$ copies of $z$ is $z^n$. -/)]
theorem powZ_eq (z : ℤ) (n : ℕ) : powZ z n = z ^ n := by
  rw [powZ, List.prod_replicate]

/-- Half of a number, by counting. -/
@[blueprint "uni:pdc2-half-c"
  (statement := /-- $\lfloor n/2\rfloor$ as the number of $i<n$ with $2i+2\le n$. -/)]
def halfC (n : ℕ) : ℕ := ((List.range n).filter fun i => decide (i + i + 2 ≤ n)).length

@[blueprint "uni:pdc2-half-c-eq"
  (statement := /-- The count is $\lfloor n/2\rfloor$. -/)]
theorem halfC_eq (n : ℕ) : halfC n = n / 2 := by
  rw [halfC, List.filter_congr (q := fun i => decide (i < n / 2)) fun i _ => by
    simp only [decide_eq_decide]; omega, CertFO.length_filter_range_lt]
  omega

/-- The generalized binomial coefficient of a negative integer. -/
@[blueprint "uni:pdc2-choose-neg-c"
  (statement := /-- $\binom{-a}{n}=(-1)^n\binom{a+n-1}{n}$, computed. -/)]
def chooseNegC (a n : ℕ) : ℤ := powZ (-1) n * chooseC (a + n - 1) n

@[blueprint "uni:pdc2-choose-neg-c-eq"
  (statement := /-- The computed value is Mathlib's generalized binomial coefficient
    $\binom{-a}{n}$ on $\mathbb Z$. -/)]
theorem chooseNegC_eq (a n : ℕ) : chooseNegC a n = Ring.choose (-(a : ℤ)) n := by
  rw [chooseNegC, powZ_eq, chooseC_eq, Ring.choose_neg]
  rcases Nat.eq_zero_or_pos (a + n) with h | h
  · have ha : a = 0 := by omega
    have hn : n = 0 := by omega
    subst ha hn
    simp
  · have : ((a : ℤ) + n - 1) = ((a + n - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub h]; ring
    rw [this, Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]

@[blueprint "uni:pdc2-sum-icc-eq-list"
  (statement := /-- $\sum_{\ell=r}^{j}f(\ell)=\sum_{t<j+1-r}f(r+t)$ as a list sum. -/)]
theorem sum_Icc_eq_list {M : Type*} [AddCommMonoid M] (r j : ℕ) (f : ℕ → M) :
    ∑ ℓ ∈ Finset.Icc r j, f ℓ = ((List.range (j + 1 - r)).map fun t => f (r + t)).sum := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, sum_range_eq_list]

/-- The window coefficient `c_{j,r}`, computed. -/
@[blueprint "uni:pdc2-win-coeff-c"
  (statement := /-- The window coefficient $c_{j,r}$, computed with $a_j=\lfloor(D-j)/2\rfloor$ by
    counting, powers as products and $\binom{-a_j}{t}$ by `uni:pdc2-choose-neg-c`. -/)]
def winCoeffC (D j r : ℕ) : ℤ :=
  powZ (-1) (halfC (D - j)) *
    ((List.range (j + 1 - r)).map fun t => powZ (-2) t * chooseNegC (halfC (D - j)) t).sum

@[blueprint "uni:pdc2-win-coeff-c-eq"
  (statement := /-- The computed window coefficient is $c_{j,r}$. -/)]
theorem winCoeffC_eq (D j r : ℕ) : winCoeffC D j r = winCoeff D j r := by
  rw [winCoeffC, winCoeff, sum_Icc_eq_list, winStart, ← halfC_eq, powZ_eq]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [powZ_eq, chooseNegC_eq, Nat.add_sub_cancel_left]

/-- The swap coefficient `g^A_j(m)`, computed. -/
@[blueprint "uni:pdc2-swap-coeff-c"
  (statement := /-- The coefficient $g^A_j(m)$ of a swap, computed. -/)]
def swapCoeffC (D j m : ℕ) : ℤ :=
  ((List.range (j + 1 - m)).map fun t =>
    winCoeffC D j (m + t) * (powZ (-1) t * chooseC (D - m) t)).sum

@[blueprint "uni:pdc2-swap-coeff-c-eq"
  (statement := /-- The computed swap coefficient is $g^A_j(m)$. -/)]
theorem swapCoeffC_eq (D j m : ℕ) : swapCoeffC D j m = swapCoeff D j m := by
  rw [swapCoeffC, swapCoeff, sum_Icc_eq_list]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [winCoeffC_eq, powZ_eq, chooseC_eq, Nat.add_sub_cancel_left]

/-- The layer coefficient `g_j(m)`, computed. -/
@[blueprint "uni:pdc2-layer-coeff-c"
  (statement := /-- The layer coefficient $g_j(m)=g^A_j(m)-g^A_{j-1}(m)$ ($g^A_0(m)$ for
    $j=0$), computed. -/)]
def layerCoeffC (D j m : ℕ) : ℤ :=
  swapCoeffC D j m - if j = 0 then 0 else swapCoeffC D (j - 1) m

@[blueprint "uni:pdc2-layer-coeff-c-eq"
  (statement := /-- The computed layer coefficient is $g_j(m)$, for all $j,m$. -/)]
theorem layerCoeffC_eq (D j m : ℕ) : layerCoeffC D j m = layerCoeff D j m := by
  rcases j with _ | j
  · simp [layerCoeffC, layerCoeff, swapCoeffC_eq]
  · simp [layerCoeffC, layerCoeff, swapCoeffC_eq]

/-- The entry table, computed. -/
@[blueprint "uni:pdc2-entry-tab-c"
  (statement := /-- The table of the coefficient lists of $e_0(t),\dots,e_D(t)$, computed. -/)]
def entryTabC (D : ℕ) : List (List ℤ) :=
  (List.range (D + 1)).map fun m => (List.range (D + 1)).map fun j => layerCoeffC D j m

@[blueprint "uni:pdc2-entry-tab-c-eq"
  (statement := /-- \textbf{The entry table is computed exactly}: $\mathrm{entryTabC}(D)=
    \mathrm{entryTab}(D)$ for every $D$. -/)]
theorem entryTabC_eq (D : ℕ) : entryTabC D = entryTab D := by
  simp only [entryTabC, entryTab, layerCoeffC_eq]
  rfl

/-- The table of a tagged determinant from `(D, xs, ys, K)` alone (the entry table computed). -/
@[blueprint "uni:pdc2-det-table-l"
  (statement := /-- The table of the tagged coefficients of the input
    $(D,\mathit{xs},\mathit{ys},K)$: the table of $(D,\mathit{xs},\mathit{ys},K,
    \mathrm{entryTabC}(D))$. -/)]
def detTableL (x : ℕ × List Bool × List Bool × ℕ) (pad : ℕ) : List (List ℕ × List ℤ) :=
  detTable (x.1, x.2.1, x.2.2.1, x.2.2.2, entryTabC x.1) pad

@[blueprint "uni:pdc2-det-table-l-eq"
  (statement := /-- \textbf{The table of a tagged determinant from the labels.} For all $D$,
    labels $x,y$, $k\le K$, $\alpha$ and $\mathit{pad}\ge(2^D)!$: the coefficient of degree $k$
    at the key $\alpha$ of the table of $(D,(x_{p_a})_a,(y_{p_a})_a,K)$ is
    $A_{(k,\alpha)}(x,y)$. -/)]
theorem detTableL_eq (D : ℕ) (x y : Pos D → Bool) (K : ℕ) {pad : ℕ}
    (hpad : (2 ^ D).factorial ≤ pad) {k : ℕ} (hk : k ≤ K) (α : Fin D → ℕ) :
    coeffL (lookupV (detTableL (D, posLabels D x, posLabels D y, K) pad) (List.ofFn α)) k =
      tagCoeff D x y (k, α) := by
  rw [detTableL]
  simp only [entryTabC_eq]
  exact detTable_eq D x y K hpad hk α

@[blueprint "uni:pdc2-det-table-l-eq-block"
  (statement := /-- The same with the pad $2^b$ of the network level ($(M,\ell,d,r)$ admissible,
    $2M\le rb$, $D\le d$). -/)]
theorem detTableL_eq_of_block {M ℓ d r b D : ℕ} (h : NetAdmissible M ℓ d r)
    (hb : 2 * M ≤ r * b) (hD : D ≤ d) (x y : Pos D → Bool) (K : ℕ) {pad : ℕ}
    (hpad : 2 ^ b ≤ pad) {k : ℕ} (hk : k ≤ K) (α : Fin D → ℕ) :
    coeffL (lookupV (detTableL (D, posLabels D x, posLabels D y, K) pad) (List.ofFn α)) k =
      tagCoeff D x y (k, α) := by
  rw [detTableL]
  simp only [entryTabC_eq]
  exact detTable_eq_of_block h hb hD x y K hpad hk α

/-! ## The pass on a first-order monomial matrix

A matrix whose entry `(a, b)` is `[ok] z^T e_m(t)` is given by the cells `(ok, T, m)`, `T` as a
list of exponents of the directions (`0/1` on a well-formed input). -/

/-- The input of the generic pass: `(D, K, E, M)`, `M` the cells of the matrix by rows. -/
@[blueprint "uni:pdc2-mon-in"
  (statement := /-- The first-order input of the generic pass: $(D,K,E,M)$ with the number of
    directions, the largest degree, the entry table, and the cells $M_{a,b}=(\mathrm{ok},
    T,m)$ of a matrix with entries $[\mathrm{ok}]\,z^Te_m(t)$, by rows. -/)]
abbrev MonIn : Type := ℕ × ℕ × List (List ℤ) × List (List (Bool × List ℕ × ℕ))

/-- The cell `(a, b)` of a matrix (the zero cell if there is none). -/
@[blueprint "uni:pdc2-cell-m"
  (statement := /-- The cell $(a,b)$ of $M$ (the zero cell $(0,(),0)$ if there is none). -/)]
def cellM (M : List (List (Bool × List ℕ × ℕ))) (a b : ℕ) : Bool × List ℕ × ℕ :=
  (M.getD a []).getD b (false, [], 0)

/-- The support test along the permutation of a code. -/
@[blueprint "uni:pdc2-ok-m"
  (statement := /-- The support test along the permutation $\sigma$ of a code: every cell
    $(\sigma(b),b)$ is in the support. -/)]
def okM (M : List (List (Bool × List ℕ × ℕ))) (c : List ℕ) : Bool :=
  (List.range M.length).all fun j => (cellM M (decN 0 c j) j).1

/-- The key (the exponent of `z`) along the permutation of a code. -/
@[blueprint "uni:pdc2-key-m"
  (statement := /-- The exponent of $z$ of the term of the permutation $\sigma$ of a code: for
    every direction $s<D$ the sum over $b$ of $\min(1,T_{\sigma(b),b}[s])$. -/)]
def keyM (D : ℕ) (M : List (List (Bool × List ℕ × ℕ))) (c : List ℕ) : List ℕ :=
  (List.range D).map fun s =>
    ((List.range M.length).map fun j => min 1 ((cellM M (decN 0 c j) j).2.1.getD s 0)).sum

/-- The coefficient list of the term of the permutation of a code. -/
@[blueprint "uni:pdc2-vec-m"
  (statement := /-- The coefficient list of the term of the permutation $\sigma$ of a code:
    $\operatorname{sgn}(c)\prod_be_{m_{\sigma(b),b}}(t)$ truncated at degree $K$. -/)]
def vecM (K : ℕ) (E : List (List ℤ)) (M : List (List (Bool × List ℕ × ℕ))) (c : List ℕ) :
    List ℤ :=
  (prodTrunc K ((List.range M.length).map fun j => E.getD (cellM M (decN 0 c j) j).2.2 [])).map
    (sgnCode c * ·)

/-- The step of the generic pass. -/
@[blueprint "uni:pdc2-mon-step"
  (statement := /-- The step of the generic pass: if the support test holds along the code, add
    its coefficient list at its key. -/)]
def monStep (x : MonIn) (acc : List (List ℕ × List ℤ)) (c : List ℕ) :
    List (List ℕ × List ℤ) :=
  if okM x.2.2.2 c then addAt x.2.1 acc (keyM x.1 x.2.2.2 c) (vecM x.2.1 x.2.2.1 x.2.2.2 c)
  else acc

/-- The step of the generic pass with the stop flag. -/
@[blueprint "uni:pdc2-mon-step-s"
  (statement := /-- The step of the generic pass with the stop flag (as
    `uni:pdc-tab-step-s`). -/)]
def monStepS (x : MonIn) (st : List (List ℕ × List ℤ) × Bool) (c : List ℕ) :
    List (List ℕ × List ℤ) × Bool :=
  if st.2 then st else (monStep x st.1 c, decide (codeInc c = List.replicate c.length 0))

/-- The table of the coefficients of the determinant of a monomial matrix. -/
@[blueprint "uni:pdc2-mon-table"
  (statement := /-- \textbf{The table of a monomial matrix}: the pass with the stop flag over the
    first $\mathit{pad}$ codes of length $n=|M|$, from the empty table. -/)]
def monTable (x : MonIn) (pad : ℕ) : List (List ℕ × List ℤ) :=
  ((codeList x.2.2.2.length pad).foldl (monStepS x) ([], false)).1

@[blueprint "uni:pdc2-coeff-l-lookup-foldl-mon"
  (statement := /-- The regrouping for the generic pass. -/)]
theorem coeffL_lookupV_foldl_mon (x : MonIn) {i : ℕ} (hi : i ≤ x.2.1) :
    ∀ (cs : List (List ℕ)) (acc : List (List ℕ × List ℤ)) (key : List ℕ),
      coeffL (lookupV (cs.foldl (monStep x) acc) key) i = coeffL (lookupV acc key) i +
        (cs.map fun c => if okM x.2.2.2 c = true ∧ keyM x.1 x.2.2.2 c = key then
          coeffL (vecM x.2.1 x.2.2.1 x.2.2.2 c) i else 0).sum
  | [], acc, key => by simp
  | c :: r, acc, key => by
    rw [List.foldl_cons, coeffL_lookupV_foldl_mon x hi r, List.map_cons, List.sum_cons, monStep]
    by_cases hok : okM x.2.2.2 c = true
    · rw [ite_eq_left hok, coeffL_lookupV_addAt hi]
      by_cases hk : keyM x.1 x.2.2.2 c = key
      · rw [ite_eq_left hk, ite_eq_left ⟨hok, hk⟩]; ring
      · rw [ite_eq_right hk, ite_eq_right fun h => hk h.2]; ring
    · rw [ite_eq_right hok, ite_eq_right fun h => hok h.1]; ring

@[blueprint "uni:pdc2-mon-table-eq-foldl"
  (statement := /-- If $\mathit{pad}\ge n!$, the table is the pass without the flag over the
    $n!$ codes of length $n=|M|$. -/)]
theorem monTable_eq_foldl (x : MonIn) {pad : ℕ} (hpad : x.2.2.2.length.factorial ≤ pad) :
    monTable x pad =
      (codeList x.2.2.2.length x.2.2.2.length.factorial).foldl (monStep x) [] := by
  have htrue : ∀ (l : List (List ℕ)) (A : List (List ℕ × List ℤ)),
      l.foldl (monStepS x) (A, true) = (A, true) := by
    intro l; induction l with
    | nil => intro A; rfl
    | cons c r ih => intro A; rw [List.foldl_cons, monStepS]; exact ih A
  have hpre : ∀ n, ∀ j ≤ n.factorial, (codeList n j).foldl (monStepS x) ([], false) =
      ((codeList n j).foldl (monStep x) [], decide (j = n.factorial)) := by
    intro n j
    induction j with
    | zero =>
      intro _
      simp only [codeList, FoldTools.iterList, List.range_zero, List.map_nil, List.foldl_nil]
      have := Nat.factorial_pos n
      simp only [Prod.mk.injEq, true_and]
      exact (decide_eq_false (by omega)).symm
    | succ j ih =>
      intro hj
      rw [codeList_succ, List.foldl_append, List.foldl_append, ih (by omega),
        decide_eq_false (by omega : ¬ j = n.factorial)]
      simp only [List.foldl_cons, List.foldl_nil, monStepS, Bool.false_eq_true, ite_false]
      congr 1
      rw [(iterate_codeInc n j).1, ← Function.iterate_succ_apply' codeInc j]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      exact iterate_codeInc_eq_zero_iff (by omega) hj
  rw [monTable, ← Nat.add_sub_cancel' hpad, codeList_add, List.foldl_append,
    hpre _ _ le_rfl, decide_eq_true rfl, htrue]

/-- The exponent vector of a set of directions. -/
@[blueprint "uni:pdc2-exp-vec"
  (statement := /-- The exponent vector $(\mathbf 1_{s\in S})_{s<D}$ of a set $S$ of
    directions. -/)]
def expVec {D : ℕ} (S : Finset (Fin D)) : List ℕ :=
  List.ofFn fun s : Fin D => if s ∈ S then 1 else 0

/-- The cells of the matrix `[ok i j] z^{T i j} e_{m i j}(t)` on the indices `P 0, …, P (n-1)`. -/
@[blueprint "uni:pdc2-mon-tab"
  (statement := /-- The cells of the matrix $[\mathrm{ok}_{ij}]z^{T_{ij}}e_{m_{ij}}(t)$ on the
    indices $P(0),\dots,P(n-1)$: $M_{a,b}=(\mathrm{ok}_{P(a)P(b)},\mathbf 1_{T_{P(a)P(b)}},
    m_{P(a)P(b)})$. -/)]
def monTab {ι : Type*} (n D : ℕ) (P : ℕ → ι) (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D))
    (m : ι → ι → ℕ) : List (List (Bool × List ℕ × ℕ)) :=
  (List.range n).map fun a => (List.range n).map fun b =>
    (ok (P a) (P b), expVec (T (P a) (P b)), m (P a) (P b))

@[blueprint "uni:pdc2-cell-mon-tab"
  (statement := /-- The cell $(a,b)$, $a,b<n$, of the cells of a monomial matrix. -/)]
theorem cellM_monTab {ι : Type*} {n D : ℕ} (P : ℕ → ι) (ok : ι → ι → Bool)
    (T : ι → ι → Finset (Fin D)) (m : ι → ι → ℕ) {a b : ℕ} (ha : a < n) (hb : b < n) :
    cellM (monTab n D P ok T m) a b = (ok (P a) (P b), expVec (T (P a) (P b)), m (P a) (P b)) := by
  simp [cellM, monTab, ha, hb]

@[blueprint "uni:pdc2-is-enum-length"
  (statement := /-- An enumeration of a finite type has its cardinality as length. -/)]
theorem IsEnum.length_eq {ι : Type*} [Fintype ι] {l : List ι} (hl : IsEnum l) :
    l.length = Fintype.card ι := by
  classical
  rw [← List.toFinset_card_of_nodup hl.1, hl.toFinset_eq, Finset.card_univ]

@[blueprint "uni:pdc2-leibniz-term-dec-mon"
  (statement := /-- \textbf{The contribution of a code, generic.} For a matrix with entries
    $[\mathrm{ok}_{ij}]z^{T_{ij}}e_{m_{ij}}(t)$, $m_{ij}\le D$, on a type enumerated by
    $P(0),\dots,P(n-1)$, and a code $c$ of length $n$: the term of the decoded permutation in
    the Leibniz expansion of the coefficient of $t^kz^\alpha$, $k\le K$, is the $k$-th
    coefficient of the coefficient list of $c$ if the support test holds and the key of $c$ is
    $\alpha$, and $0$ otherwise. -/)]
theorem leibnizTerm_decPerm_mon {ι : Type*} [Fintype ι] [DecidableEq ι] {n D K k : ℕ}
    {P : ℕ → ι} (hP : ∀ a < n, ∀ b < n, P a = P b → a = b)
    (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D))
    (m : ι → ι → ℕ) (hm : ∀ i j, m i j ≤ D) (hk : k ≤ K) (α : Fin D → ℕ) {c : List ℕ}
    (hc : CodeOK c) (hcl : c.length = n) :
    leibnizTerm D ((List.range n).map P) ok T m k α (decPerm P 0 c) =
    if okM (monTab n D P ok T m) c = true ∧ keyM D (monTab n D P ok T m) c = List.ofFn α then
      coeffL (vecM K (entryTab D) (monTab n D P ok T m) c) k else 0 := by
  set σ := decPerm P 0 c
  set M := monTab n D P ok T m
  have hML : M.length = n := by simp [M, monTab]
  have hσ : ∀ a < n, σ (P a) = P (decN 0 c a) := decPerm_apply hP c 0 hc (by omega)
  have hlt : ∀ a < n, decN 0 c a < n := fun a ha => decN_lt c 0 _ a hc (by omega) ha
  have hcell : ∀ a < n, cellM M (decN 0 c a) a =
      (ok (σ (P a)) (P a), expVec (T (σ (P a)) (P a)), m (σ (P a)) (P a)) := fun a ha => by
    rw [hσ a ha]; exact cellM_monTab P ok T m (hlt a ha) ha
  rw [leibnizTerm]
  have h1 : ((List.range n).map P).all (fun i => ok (σ i) i) = okM M c := by
    rw [List.all_map, okM, hML]
    refine CertFO.all_congr_mem fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [Function.comp, hcell a ha]
  have hkey : keyM D M c = List.ofFn (tagExp ((List.range n).map P) T σ) := by
    rw [keyM, ← ofFn_eq_map_range, hML]
    congr 1
    funext s
    rw [tagExp, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    rw [List.mem_range] at ha
    simp only [Function.comp, hcell a ha, expVec]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    split_ifs <;> rfl
  have h2 : tagExp ((List.range n).map P) T σ = α ↔ keyM D M c = List.ofFn α := by
    rw [hkey, List.ofFn_inj]
  have h3 : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * coeffL (prodTrunc k (((List.range n).map P).map
      fun i => entryList D (m (σ i) i))) k = coeffL (vecM K (entryTab D) M c) k := by
    rw [vecM, coeffL_map_mul, coeffL_prodTrunc_mono hk _ k le_rfl,
      sign_decPerm hP c 0 hc (by omega), List.map_map, hML]
    congr 3
    refine List.map_congr_left fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [Function.comp, hcell a ha, getD_entryTab D (hm _ _)]
  by_cases hc1 : okM M c = true ∧ keyM D M c = List.ofFn α
  · rw [ite_eq_left hc1, ite_eq_left ⟨h1.trans hc1.1, h2.2 hc1.2⟩, h3]
  · rw [ite_eq_right hc1, ite_eq_right fun h => hc1 ⟨h1.symm.trans h.1, h2.1 h.2⟩]

@[blueprint "uni:pdc2-mon-table-eq"
  (statement := /-- \textbf{The generic pass computes the Leibniz coefficients.} For a matrix with
    entries $[\mathrm{ok}_{ij}]z^{T_{ij}}e_{m_{ij}}(t)$, $m_{ij}\le D$, on a type enumerated by
    $P(0),\dots,P(n-1)$ ($P$ injective on $[0,n)$), every enumeration $l$, $k\le K$, $\alpha$ and
    $\mathit{pad}\ge n!$: the coefficient of degree $k$ at the key $\alpha$ of the table of
    $(D,K,\mathrm{entryTab}(D),M)$ is $\mathrm{leibnizCoeff}(D,l,\mathrm{ok},T,m,k,\alpha)$. -/)]
theorem monTable_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {n D K : ℕ} {P : ℕ → ι}
    (hP : ∀ a < n, ∀ b < n, P a = P b → a = b) (hPl : IsEnum ((List.range n).map P))
    (ok : ι → ι → Bool) (T : ι → ι → Finset (Fin D)) (m : ι → ι → ℕ) (hm : ∀ i j, m i j ≤ D)
    {pad : ℕ} (hpad : n.factorial ≤ pad) {k : ℕ} (hk : k ≤ K) (α : Fin D → ℕ) {l : List ι}
    (hl : IsEnum l) :
    coeffL (lookupV (monTable (D, K, entryTab D, monTab n D P ok T m) pad) (List.ofFn α)) k =
      leibnizCoeff D l ok T m k α := by
  have hn : Fintype.card ι = n := by rw [← hPl.length_eq]; simp
  have hML : (monTab n D P ok T m).length = n := by simp [monTab]
  rw [monTable_eq_foldl _ (by simp only; rw [hML]; exact hpad)]
  rw [coeffL_lookupV_foldl_mon _ hk]
  simp only [lookupV, List.filter_nil, List.headD_nil, coeffL, List.getD_nil, zero_add, hML]
  rw [leibnizCoeff, ← hl.sum_perm_eq]
  have hP' : ∀ a < Fintype.card ι, ∀ b < Fintype.card ι, P a = P b → a = b := by
    rw [hn]; exact hP
  rw [sum_perm_eq_codes hP', hn]
  refine (congrArg List.sum (List.map_congr_left fun c hc => ?_)).symm
  obtain ⟨hc1, hc2⟩ := codeOK_of_mem_codeList hc
  rw [leibnizTerm_congr hl hPl]
  exact leibnizTerm_decPerm_mon hP ok T m hm hk α hc1 hc2

/-! ### Bounds of the generic pass -/

@[blueprint "uni:pdc2-key-m-spec"
  (statement := /-- The key of a code has $D$ entries, each at most $n=|M|$. -/)]
theorem keyM_spec (D : ℕ) (M : List (List (Bool × List ℕ × ℕ))) (c : List ℕ) :
    (keyM D M c).length = D ∧ ∀ a ∈ keyM D M c, a ≤ M.length := by
  refine ⟨by simp [keyM], fun a ha => ?_⟩
  obtain ⟨s, _, rfl⟩ := List.mem_map.1 ha
  have := List.sum_le_length_nsmul ((List.range M.length).map fun j =>
    min 1 ((cellM M (decN 0 c j) j).2.1.getD s 0)) 1 fun z hz => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz
      exact min_le_left _ _
  simpa using this

@[blueprint "uni:pdc2-nat-abs-vec-m-le"
  (statement := /-- If every entry of $E$ is at most $A$ in absolute value, every coefficient of
    the coefficient list of a code is at most $((K+1)A)^{|M|}$. -/)]
theorem natAbs_coeffL_vecM_le {K A : ℕ} {E : List (List ℤ)}
    (hE : ∀ r ∈ E, ∀ z ∈ r, z.natAbs ≤ A) (M : List (List (Bool × List ℕ × ℕ))) (c : List ℕ)
    (i : ℕ) : (coeffL (vecM K E M c) i).natAbs ≤ ((K + 1) * A) ^ M.length := by
  rw [vecM, coeffL_map_mul, Int.natAbs_mul, natAbs_sgnCode, one_mul]
  have := natAbs_coeffL_prodTrunc_le (K := K) (A := A)
    ((List.range M.length).map fun j => E.getD (cellM M (decN 0 c j) j).2.2 [])
    (fun a ha i => ?_) i
  · simpa using this
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    refine natAbs_coeffL_le (fun z hz => ?_) i
    by_cases hj : (cellM M (decN 0 c j) j).2.2 < E.length
    · rw [List.getD_eq_getElem _ _ hj] at hz
      exact hE _ (List.getElem_mem hj) z hz
    · rw [List.getD_eq_default _ _ (by omega)] at hz; simp at hz

@[blueprint "uni:pdc2-tab-inv-foldl-mon"
  (statement := /-- The size invariant of the generic pass: after $t$ codes the table satisfies
    the invariant after $|t|$ codes, with keys at most $|M|$ and $B=((K+1)A)^{|M|}$. -/)]
theorem tabInv_foldl_mon (x : MonIn) {A : ℕ} (hE : ∀ r ∈ x.2.2.1, ∀ z ∈ r, z.natAbs ≤ A) :
    ∀ (t : List (List ℕ)) (st : List (List ℕ × List ℤ) × Bool) (j : ℕ),
      TabInv x.1 x.2.2.2.length x.2.1 j (((x.2.1 + 1) * A) ^ x.2.2.2.length) st.1 →
      TabInv x.1 x.2.2.2.length x.2.1 (j + t.length) (((x.2.1 + 1) * A) ^ x.2.2.2.length)
        (t.foldl (monStepS x) st).1
  | [], _, _, h => h
  | c :: r, st, j, h => by
    rw [List.foldl_cons, List.length_cons, show j + (r.length + 1) = j + 1 + r.length by omega]
    refine tabInv_foldl_mon x hE r _ (j + 1) ?_
    unfold monStepS
    split_ifs
    · exact h.succ
    · simp only [monStep]
      split_ifs
      · exact h.addAt (keyM_spec _ _ c) (natAbs_coeffL_vecM_le hE _ c)
      · exact h.succ

/-! ## The blocks of the row splitting on first-order data -/

/-- The numbers of the positions of the block `g` of direction `s`, increasing. -/
@[blueprint "uni:pdc2-block-idx"
  (statement := /-- The numbers $a<N$ whose binary digit of index $s$ is $g$, increasing (on a
    well-formed input $N=2^D$: the positions of the block $R_g$ of direction $s$). -/)]
def blockIdx (N s : ℕ) (g : Bool) : List ℕ :=
  (List.range N).filter fun a => decide (a.testBit s = g)

/-- The cell of the mixed matrix at the row of number `r` and the column of number `b`. -/
@[blueprint "uni:pdc2-cell-b"
  (statement := /-- The cell of the mixed matrix of direction $s$ with crossing rows $C$, pins $c$,
    at the row of number $r$ and the column of number $b$: the support test of
    `uni:side-mixed-ok` (with the pinned row labels), the exponent vector of
    $(p_r\triangle p_b)\setminus\{s\}$, and $|p_r\triangle p_b|$. -/)]
def cellB (D s : ℕ) (xs ys Cs cs : List Bool) (r b : ℕ) : Bool × List ℕ × ℕ :=
  ((if Cs.getD r false then !decide (r.testBit s = b.testBit s)
      else decide (r.testBit s = b.testBit s)) &&
    decide ((if Cs.getD r false then cs.getD r false else xs.getD r false) = ys.getD b false),
   (List.range D).map (fun t => if bitDiff r b t = true ∧ t ≠ s then 1 else 0),
   popc D r b)

/-- The cells of the block matrix `N_g`. -/
@[blueprint "uni:pdc2-block-cells"
  (statement := /-- The cells of the block matrix $N_g$: rows and columns indexed by the block,
    the row of the position $a$ read at the position $\pi(a)$ (given by the index list
    $\pi_L$). -/)]
def blockCells (D s : ℕ) (g : Bool) (xs ys Cs cs : List Bool) (πL : List ℕ) :
    List (List (Bool × List ℕ × ℕ)) :=
  (blockIdx xs.length s g).map fun a =>
    (blockIdx xs.length s g).map fun b => cellB D s xs ys Cs cs (πL.getD a 0) b

/-- The input of a block: `(D, s, g, xs, ys, Cs, cs, πL, K)`. -/
@[blueprint "uni:pdc2-blk-in"
  (statement := /-- The first-order input of a block: $(D,s,g,\mathit{xs},\mathit{ys},
    \mathit{Cs},\mathit{cs},\pi_L,K)$, labels, crossing rows and pins as Boolean lists indexed by
    positions, the permutation as an index list. -/)]
abbrev BlkIn : Type :=
  ℕ × ℕ × Bool × List Bool × List Bool × List Bool × List Bool × List ℕ × ℕ

/-- The table of the coefficients of `det N_g`. -/
@[blueprint "uni:pdc2-block-table"
  (statement := /-- The table of the coefficients of $\det N_g$: the generic pass on the cells of
    the block matrix with the computed entry table. -/)]
def blockTable (x : BlkIn) (pad : ℕ) : List (List ℕ × List ℤ) :=
  monTable (x.1, x.2.2.2.2.2.2.2.2, entryTabC x.1,
    blockCells x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2.1) pad

/-- The pin tests on first-order data. -/
@[blueprint "uni:pdc2-pin-ok-l"
  (statement := /-- The pin tests of the block $g$ of direction $s$ on first-order data. -/)]
def pinOkL (s : ℕ) (g : Bool) (xs Cs cs : List Bool) : Bool :=
  (List.range xs.length).all fun a =>
    !(Cs.getD a false && decide (a.testBit s = g)) || decide (xs.getD a false = cs.getD a false)

/-- The table of the coefficients of the block factor `F_g`. -/
@[blueprint "uni:pdc2-block-factor-table"
  (statement := /-- The table of the coefficients of the block factor $F_g^{C,c}$: the table of
    $\det N_g$ if the pin tests pass, the empty table (all coefficients $0$) otherwise. -/)]
def blockFactorTable (x : BlkIn) (pad : ℕ) : List (List ℕ × List ℤ) :=
  if pinOkL x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 then blockTable x pad else []

/-- The number of a position (its index in the list of positions). -/
@[blueprint "uni:pdc2-pos-idx"
  (statement := /-- The number $a<2^D$ of a position $p$ ($p=p_a$). -/)]
noncomputable def posIdx (D : ℕ) (p : Pos D) : ℕ := (posListN D).idxOf p

@[blueprint "uni:pdc2-pos-idx-spec"
  (statement := /-- $\mathrm{posIdx}(p)<2^D$ and $p_{\mathrm{posIdx}(p)}=p$. -/)]
theorem posIdx_spec (D : ℕ) (p : Pos D) : posIdx D p < 2 ^ D ∧ posOf D (posIdx D p) = p := by
  have hm := (isEnum_posListN D).2 p
  have hl := List.idxOf_lt_length_iff.2 hm
  have hl' : posIdx D p < 2 ^ D := by
    have : (posListN D).length = 2 ^ D := by simp [posListN]
    rw [posIdx]; omega
  refine ⟨hl', ?_⟩
  have := List.getElem_idxOf hl
  simp only [posListN, List.getElem_map, List.getElem_range] at this
  exact this

/-- The index list of a permutation of the positions. -/
@[blueprint "uni:pdc2-perm-idx"
  (statement := /-- The index list $\pi_L=(\mathrm{posIdx}(\pi(p_a)))_{a<2^D}$ of a permutation
    $\pi$ of the positions. -/)]
noncomputable def permIdx (D : ℕ) (π : Equiv.Perm (Pos D)) : List ℕ :=
  (List.range (2 ^ D)).map fun a => posIdx D (π (posOf D a))

@[blueprint "uni:pdc2-perm-idx-spec"
  (statement := /-- The index list of $\pi$ describes $\pi$: $\pi(p_a)=p_{\pi_L(a)}$ and
    $\pi_L(a)<2^D$ for $a<2^D$. -/)]
theorem permIdx_spec (D : ℕ) (π : Equiv.Perm (Pos D)) {a : ℕ} (ha : a < 2 ^ D) :
    (permIdx D π).getD a 0 < 2 ^ D ∧ π (posOf D a) = posOf D ((permIdx D π).getD a 0) := by
  rw [permIdx, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map,
    List.getElem_range]
  exact ⟨(posIdx_spec D _).1, (posIdx_spec D _).2.symm⟩

@[blueprint "uni:pdc2-side-pos-of"
  (statement := /-- The side of $p_a$ in direction $s$ is the binary digit of index $s$ of
    $a$. -/)]
theorem side_posOf {D : ℕ} (s : Fin D) (a : ℕ) : side s (posOf D a) = a.testBit s := by
  simp [side, posOf]

@[blueprint "uni:pdc2-mem-block-idx"
  (statement := /-- $a$ is in the list of the block iff $a<N$ and its digit $s$ is $g$. -/)]
theorem mem_blockIdx {N s a : ℕ} {g : Bool} : a ∈ blockIdx N s g ↔ a < N ∧ a.testBit s = g := by
  simp [blockIdx]

@[blueprint "uni:pdc2-cell-b-eq"
  (statement := /-- On well-formed labels, crossing rows and pins, the cell at the numbers
    $r,b<2^D$ is the cell of the mixed matrix at $(p_r,p_b)$. -/)]
theorem cellB_eq {D : ℕ} (s : Fin D) (x y : Pos D → Bool) (C : Finset (Pos D))
    (c : Pos D → Bool) {r b : ℕ} (hr : r < 2 ^ D) (hb : b < 2 ^ D) :
    cellB D s (posLabels D x) (posLabels D y) (posLabels D fun p => decide (p ∈ C))
      (posLabels D c) r b =
    (mixedOk s (pinLabel x C c) y C (posOf D r) (posOf D b),
      expVec ((symmDiff (posOf D r) (posOf D b)).erase s),
      (symmDiff (posOf D r) (posOf D b)).card) := by
  rw [cellB, card_symmDiff_posOf, getD_posLabels D _ hr, getD_posLabels D _ hr,
    getD_posLabels D _ hr, getD_posLabels D _ hb]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [mixedOk, pinLabel, ← side_posOf s]
    by_cases hC : posOf D r ∈ C <;> simp only [hC, ite_true, ite_false] <;>
    cases side s (posOf D r) <;> cases side s (posOf D b) <;> cases c (posOf D r) <;>
    cases x (posOf D r) <;> cases y (posOf D b) <;> rfl
  · simp only
    rw [expVec, ← ofFn_eq_map_range]
    congr 1
    funext t
    simp only [Finset.mem_erase, mem_symmDiff_posOf, ne_eq, Fin.val_inj]
    by_cases h1 : t = s <;> by_cases h2 : bitDiff r b t = true <;> simp [h1, h2]

/-- An element of the block (used only when an index is out of range). -/
@[blueprint "uni:pdc2-block-default"
  (statement := /-- A position of the block $g$ of direction $s$: $\{s\}$ or $\emptyset$. -/)]
def blockDefault {D : ℕ} (s : Fin D) (g : Bool) : {p : Pos D // side s p = g} :=
  ⟨if g then {s} else ∅, by cases g <;> simp [side]⟩

/-- The `j`-th position of the block, as an element of the block. -/
@[blueprint "uni:pdc2-block-pos"
  (statement := /-- The $j$-th position of the block $g$ of direction $s$ in increasing order of
    the numbers, as an element of the block. -/)]
def blockPos (D : ℕ) (s : Fin D) (g : Bool) (j : ℕ) : {p : Pos D // side s p = g} :=
  if h : side s (posOf D ((blockIdx (2 ^ D) s g).getD j 0)) = g then ⟨_, h⟩
  else blockDefault s g

@[blueprint "uni:pdc2-block-pos-val"
  (statement := /-- For $j$ below the size of the block, the $j$-th position is $p_a$ for the
    $j$-th number $a$ of the block. -/)]
theorem blockPos_val {D : ℕ} (s : Fin D) (g : Bool) {j : ℕ}
    (hj : j < (blockIdx (2 ^ D) s g).length) :
    (blockPos D s g j).1 = posOf D (blockIdx (2 ^ D) s g)[j] := by
  have hm := List.getElem_mem hj
  have h : side s (posOf D ((blockIdx (2 ^ D) s g).getD j 0)) = g := by
    rw [List.getD_eq_getElem _ _ hj, side_posOf]; exact (mem_blockIdx.1 hm).2
  rw [blockPos, dite_eq_left h]
  change posOf D _ = _
  rw [List.getD_eq_getElem _ _ hj]

@[blueprint "uni:pdc2-block-pos-inj"
  (statement := /-- The positions of the block are injective on the indices of the block. -/)]
theorem blockPos_inj {D : ℕ} (s : Fin D) (g : Bool) :
    ∀ a < (blockIdx (2 ^ D) s g).length, ∀ b < (blockIdx (2 ^ D) s g).length,
      blockPos D s g a = blockPos D s g b → a = b := by
  intro a ha b hb h
  have h' := congrArg Subtype.val h
  rw [blockPos_val s g ha, blockPos_val s g hb] at h'
  have e := posOf_inj (mem_blockIdx.1 (List.getElem_mem ha)).1
    (mem_blockIdx.1 (List.getElem_mem hb)).1 h'
  exact (List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).1 e

@[blueprint "uni:pdc2-block-pos-enum"
  (statement := /-- The positions of the block enumerate the block. -/)]
theorem isEnum_blockPos {D : ℕ} (s : Fin D) (g : Bool) :
    IsEnum ((List.range (blockIdx (2 ^ D) s g).length).map (blockPos D s g)) := by
  refine ⟨List.Nodup.map_on (fun a ha b hb h => blockPos_inj s g a (List.mem_range.1 ha) b
    (List.mem_range.1 hb) h) List.nodup_range, fun p => ?_⟩
  obtain ⟨h1, h2⟩ := posIdx_spec D p.1
  have hm : posIdx D p.1 ∈ blockIdx (2 ^ D) s g := by
    rw [mem_blockIdx, ← side_posOf, h2]; exact ⟨h1, p.2⟩
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hm
  refine List.mem_map.2 ⟨j, List.mem_range.2 hj, Subtype.ext ?_⟩
  rw [blockPos_val s g hj, hjv, h2]

@[blueprint "uni:pdc2-length-block-idx"
  (statement := /-- The block has at most $2^D$ positions. -/)]
theorem length_blockIdx_le (N s : ℕ) (g : Bool) : (blockIdx N s g).length ≤ N :=
  (List.length_filter_le _ _).trans (by simp)

@[blueprint "uni:pdc2-block-table-eq"
  (statement := /-- \textbf{The table of a block determinant.} For all $D$, $s$, $g$, labels
    $x,y$, crossing rows $C$, pins $c$, every permutation $\pi$ given by an index list $\pi_L$
    ($\pi(p_a)=p_{\pi_L(a)}$, $\pi_L(a)<2^D$ for $a<2^D$), $k\le K$, $\alpha$ and
    $\mathit{pad}\ge(2^D)!$: the coefficient of degree $k$ at the key $\alpha$ of the block table
    is $\mathrm{blockDetCoeffC}=[t^kz^\alpha]\det N_g$. -/)]
theorem blockTable_eq (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool) (C : Finset (Pos D))
    (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (πL : List ℕ)
    (hπ : ∀ a < 2 ^ D, πL.getD a 0 < 2 ^ D ∧ π (posOf D a) = posOf D (πL.getD a 0))
    (K : ℕ) {pad : ℕ} (hpad : (2 ^ D).factorial ≤ pad) {k : ℕ} (hk : k ≤ K)
    (α : Fin D → ℕ) :
    coeffL (lookupV (blockTable (D, s, g, posLabels D x, posLabels D y,
      posLabels D (fun p => decide (p ∈ C)), posLabels D c, πL, K) pad) (List.ofFn α)) k =
      blockDetCoeffC D s g x y C c π k α := by
  have hxl : (posLabels D x).length = 2 ^ D := by simp [posLabels]
  have hcells : blockCells D s g (posLabels D x) (posLabels D y)
      (posLabels D fun p => decide (p ∈ C)) (posLabels D c) πL =
      monTab (blockIdx (2 ^ D) s g).length D (blockPos D s g)
        (fun p p' => mixedOk s (pinLabel x C c) y C (π p.1) p'.1)
        (fun p p' => (symmDiff (π p.1) p'.1).erase s)
        (fun p p' => (symmDiff (π p.1) p'.1).card) := by
    rw [blockCells, hxl]
    refine List.ext_getElem (by simp [monTab]) fun j h1 h2 => ?_
    have hj : j < (blockIdx (2 ^ D) s g).length := by simpa using h1
    refine List.ext_getElem (by simp [monTab]) fun j' h1' h2' => ?_
    have hj' : j' < (blockIdx (2 ^ D) s g).length := by simpa using h1'
    have ha := (mem_blockIdx.1 (List.getElem_mem hj)).1
    have hb := (mem_blockIdx.1 (List.getElem_mem hj')).1
    simp only [List.getElem_map, monTab, List.getElem_range, blockPos_val s g hj,
      blockPos_val s g hj']
    rw [(hπ _ ha).2, cellB_eq s x y C c (hπ _ ha).1 hb]
  rw [blockTable]
  simp only [entryTabC_eq, hcells]
  rw [blockDetCoeffC]
  exact monTable_eq (blockPos_inj s g) (isEnum_blockPos s g) _ _ _
    (fun _ _ => (Finset.card_le_univ _).trans (by simp))
    ((Nat.factorial_le (length_blockIdx_le _ _ _)).trans hpad) hk α (isEnum_sideEnum s g)

@[blueprint "uni:pdc2-pin-ok-l-eq"
  (statement := /-- On well-formed labels, crossing rows and pins, the pin tests on first-order
    data are the pin tests. -/)]
theorem pinOkL_eq {D : ℕ} (s : Fin D) (g : Bool) (x : Pos D → Bool) (C : Finset (Pos D))
    (c : Pos D → Bool) :
    pinOkL s g (posLabels D x) (posLabels D fun p => decide (p ∈ C)) (posLabels D c) =
      pinOk s g x C c := by
  have hxl : (posLabels D x).length = 2 ^ D := by simp [posLabels]
  rw [pinOkL, pinOk, hxl, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h p _
    obtain ⟨h1, h2⟩ := posIdx_spec D p
    have := h _ (List.mem_range.2 h1)
    rwa [getD_posLabels D _ h1, getD_posLabels D _ h1, getD_posLabels D _ h1, h2,
      ← side_posOf s, h2] at this
  · intro h a ha
    rw [List.mem_range] at ha
    have := h (posOf D a) ((isEnum_posEnum D).2 _)
    rwa [getD_posLabels D _ ha, getD_posLabels D _ ha, getD_posLabels D _ ha, ← side_posOf s]

@[blueprint "uni:pdc2-block-factor-table-eq"
  (statement := /-- \textbf{The table of a block factor.} Under the hypotheses of
    `uni:pdc2-block-table-eq`, for every $\beta=(k,\alpha)$ with $k\le K$: the coefficient of
    degree $k$ at the key $\alpha$ of the block factor table is
    $\mathrm{blockFactorCoeffC}=[t^kz^\alpha]F_g^{C,c}$. -/)]
theorem blockFactorTable_eq (D : ℕ) (s : Fin D) (g : Bool) (x y : Pos D → Bool)
    (C : Finset (Pos D)) (c : Pos D → Bool) (π : Equiv.Perm (Pos D)) (πL : List ℕ)
    (hπ : ∀ a < 2 ^ D, πL.getD a 0 < 2 ^ D ∧ π (posOf D a) = posOf D (πL.getD a 0))
    (K : ℕ) {pad : ℕ} (hpad : (2 ^ D).factorial ≤ pad) (β : ℕ × (Fin D → ℕ)) (hk : β.1 ≤ K) :
    coeffL (lookupV (blockFactorTable (D, s, g, posLabels D x, posLabels D y,
      posLabels D (fun p => decide (p ∈ C)), posLabels D c, πL, K) pad) (List.ofFn β.2)) β.1 =
      blockFactorCoeffC D s g x y C c π β := by
  rw [blockFactorTable, blockFactorCoeffC]
  simp only [pinOkL_eq]
  split_ifs
  · exact blockTable_eq D s g x y C c π πL hπ K hpad hk β.2
  · simp [lookupV, coeffL]

/-- The allocated exponent `allocRest i β a` on first-order data. -/
@[blueprint "uni:pdc2-alloc-rest-l"
  (statement := /-- The exponent $\beta-a$ with the component $i$ set to $0$, on lists
    (truncated subtraction, as in the library's definition). -/)]
def allocRestL (D i : ℕ) (β a : ℕ × List ℕ) : ℕ × List ℕ :=
  (β.1 - a.1, (List.range D).map fun j => if j = i then 0 else β.2.getD j 0 - a.2.getD j 0)

@[blueprint "uni:pdc2-alloc-rest-l-eq"
  (statement := /-- The allocated exponent on lists is that of the library. -/)]
theorem allocRestL_eq {D : ℕ} (i : Fin D) (β a : ℕ × (Fin D → ℕ)) :
    allocRestL D i (β.1, List.ofFn β.2) (a.1, List.ofFn a.2) =
      ((allocRest i β a).1, List.ofFn (allocRest i β a).2) := by
  rw [allocRestL, allocRest, ← ofFn_eq_map_range]
  congr 2
  funext j
  simp [Fin.val_inj]

@[blueprint "uni:pdc2-side-coeff-c-some"
  (statement := /-- \textbf{The scalars of an active orbit from the block factor table.} For an
    active direction with local index $i$, a record $r=(C,c,a)$, a family $\pi$ whose
    permutation $\pi_i(C)$ is given by $\pi_L$, and the exponent
    $\kappa=\mathrm{allocRest}_i(\beta,a)$ ($g=1$) or $\kappa=a$ ($g=0$) with $\kappa_k\le K$:
    $\mathrm{sideCoeff}=$ the entry at $\kappa$ of the block factor table. -/)]
theorem sideCoeff_some_eq (D : ℕ) (i : Fin D) (g : Bool) (x y : Pos D → Bool)
    (β : ℕ × (Fin D → ℕ)) (r : OrbitRec D) (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D))
    (πL : List ℕ)
    (hπ : ∀ a < 2 ^ D, πL.getD a 0 < 2 ^ D ∧ π i r.1 (posOf D a) = posOf D (πL.getD a 0))
    (K : ℕ) {pad : ℕ} (hpad : (2 ^ D).factorial ≤ pad)
    (hk : (if g then allocRest i β r.2.2 else r.2.2).1 ≤ K) :
    coeffL (lookupV (blockFactorTable (D, i, g, posLabels D x, posLabels D y,
      posLabels D (fun p => decide (p ∈ r.1)), posLabels D r.2.1, πL, K) pad)
      (List.ofFn (if g then allocRest i β r.2.2 else r.2.2).2))
      (if g then allocRest i β r.2.2 else r.2.2).1 = sideCoeff D (some i) g x y β r π := by
  rw [← sideCoeffC_eq, blockFactorTable_eq D i g x y r.1 r.2.1 (π i r.1) πL hπ K hpad _ hk]
  rfl

@[blueprint "uni:pdc2-side-coeff-none-false"
  (statement := /-- The scalar of an orbit whose direction is not active, in the block of the
    smaller letter, is the entry of the tagged table. -/)]
theorem sideCoeff_none_false_eq (D : ℕ) (x y : Pos D → Bool) (β : ℕ × (Fin D → ℕ))
    (r : OrbitRec D) (π : Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (K : ℕ) {pad : ℕ}
    (hpad : (2 ^ D).factorial ≤ pad) (hk : β.1 ≤ K) :
    coeffL (lookupV (detTableL (D, posLabels D x, posLabels D y, K) pad) (List.ofFn β.2)) β.1 =
      sideCoeff D none false x y β r π := by
  rw [detTableL_eq D x y K hpad hk β.2]
  rfl

end TC0SubExp.Uniform.Side

namespace TC0SubExp

open Uniform.Side Uniform.Side.PermList

section Cert

variable [PolyTimeCertFOModel] [PolyTimeIntDiv] [PolyTimeBoundedFold] {α : Type} [HasCode α]

namespace PolyTime

@[fun_prop, blueprint "uni:pdc2-poly-time-choose-c"
  (statement := /-- The binomial coefficient (arguments in unary, value in binary) is
    polynomial-time. -/)]
theorem chooseC' {n k : α → ℕ} (hn : PolyTime n) (hk : PolyTime k) :
    PolyTime fun x => chooseC (n x) (k x) := by
  unfold chooseC; fun_prop

@[fun_prop, blueprint "uni:pdc2-poly-time-pow-z"
  (statement := /-- A power $z^n$ ($n$ in unary) is polynomial-time. -/)]
theorem powZ' {z : α → ℤ} {n : α → ℕ} (hz : PolyTime z) (hn : PolyTime n) :
    PolyTime fun x => powZ (z x) (n x) := by
  unfold powZ
  exact intProd ((map (f := fun x _ => z x) (by fun_prop) (range hn)).congr fun x => by
    simp [List.map_const'])

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc2-poly-time-half-c"
  (statement := /-- Half of a number (in unary) is polynomial-time. -/)]
theorem halfC' {n : α → ℕ} (hn : PolyTime n) : PolyTime fun x => halfC (n x) := by
  unfold halfC; fun_prop

@[fun_prop, blueprint "uni:pdc2-poly-time-layer-coeff-c"
  (statement := /-- The layer coefficients are polynomial-time. -/)]
theorem layerCoeffC' {D j m : α → ℕ} (hD : PolyTime D) (hj : PolyTime j) (hm : PolyTime m) :
    PolyTime fun x => layerCoeffC (D x) (j x) (m x) := by
  unfold layerCoeffC swapCoeffC winCoeffC chooseNegC; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc2-poly-time-cell-m"
  (statement := /-- Reading a cell of a matrix is polynomial-time. -/)]
theorem cellM' {M : α → List (List (Bool × List ℕ × ℕ))} {a b : α → ℕ} (hM : PolyTime M)
    (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun x => cellM (M x) (a x) (b x) := by
  unfold cellM; fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:pdc2-poly-time-ok-m"
  (statement := /-- The support test along a code is polynomial-time. -/)]
theorem okM' {M : α → List (List (Bool × List ℕ × ℕ))} {c : α → List ℕ} (hM : PolyTime M)
    (hc : PolyTime c) : PolyTime fun x => okM (M x) (c x) := by
  unfold okM; fun_prop

omit [PolyTimeIntDiv] in
@[fun_prop, blueprint "uni:pdc2-poly-time-key-m"
  (statement := /-- The key of a code is polynomial-time. -/)]
theorem keyM' {D : α → ℕ} {M : α → List (List (Bool × List ℕ × ℕ))} {c : α → List ℕ}
    (hD : PolyTime D) (hM : PolyTime M) (hc : PolyTime c) :
    PolyTime fun x => keyM (D x) (M x) (c x) := by
  unfold keyM; fun_prop

@[fun_prop, blueprint "uni:pdc2-poly-time-vec-m"
  (statement := /-- The coefficient list of a code is polynomial-time. -/)]
theorem vecM' {K : α → ℕ} {E : α → List (List ℤ)} {M : α → List (List (Bool × List ℕ × ℕ))}
    {c : α → List ℕ} (hK : PolyTime K) (hE : PolyTime E) (hM : PolyTime M) (hc : PolyTime c) :
    PolyTime fun x => vecM (K x) (E x) (M x) (c x) := by
  unfold vecM; fun_prop

end PolyTime

@[blueprint "uni:pdc2-mon-step-s-poly-time"
  (statement := /-- The step of the generic pass is polynomial-time. -/)]
theorem monStepS_polyTime :
    PolyTime fun p : MonIn × (List (List ℕ × List ℤ) × Bool) × List ℕ =>
      monStepS p.1 p.2.1 p.2.2 := by
  unfold monStepS monStep; fun_prop

@[blueprint "uni:pdc2-mon-table-code-len"
  (statement := /-- The size invariant of the generic pass in words: the state after $j$ codes has
    a word of length at most $c(|y|+1)^a$. -/)]
theorem monTable_prefix_codeLen_le : ∃ c a : ℕ, ∀ (y : MonIn × ℕ) (j : ℕ),
    codeLen (((codeList y.1.2.2.2.length y.2).take j).foldl (monStepS y.1) ([], false)) ≤
      c * (codeLen y + 1) ^ a := by
  obtain ⟨cB, hB⟩ := codeLen_bool_le
  obtain ⟨cN, hN⟩ := codeLen_natList_le
  obtain ⟨cI, hI⟩ := codeLen_intList_le
  obtain ⟨cL, hL⟩ := codeLen_list_le_of_length
  obtain ⟨cP, hP⟩ := polyLe_pair
  refine ⟨cB + (cN + 6 * cI + cP + cL) + cP, 4, fun y j => ?_⟩
  obtain ⟨⟨D, K, E, M⟩, pad⟩ := y
  set L := codeLen ((D, K, E, M), pad)
  set Q := L + 1
  have hQ : 1 ≤ Q := by omega
  have hx : codeLen (D, K, E, M) ≤ L := codeLen_fst_le _ _
  have hD : D ≤ L := (le_codeLen_nat _).trans ((codeLen_fst_le _ _).trans hx)
  have h1 : codeLen (K, E, M) ≤ L := (codeLen_snd_le _ _).trans hx
  have hK : K ≤ L := (le_codeLen_nat _).trans ((codeLen_fst_le _ _).trans h1)
  have h2 : codeLen (E, M) ≤ L := (codeLen_snd_le _ _).trans h1
  have hE : ∀ r ∈ E, ∀ z ∈ r, z.natAbs ≤ 2 ^ L := fun r hr z hz =>
    natAbs_le_two_pow_codeLen hr hz ((codeLen_fst_le _ _).trans h2)
  have hn : M.length ≤ L := (length_le_codeLen _).trans ((codeLen_snd_le _ _).trans h2)
  have hpad : pad ≤ L := (le_codeLen_nat _).trans (codeLen_snd_le _ _)
  set t := (codeList M.length pad).take j
  have ht : t.length ≤ L := (List.length_take_le' _ _).trans (by rw [length_codeList]; exact hpad)
  have hinv := tabInv_foldl_mon (D, K, E, M) (A := 2 ^ L) hE t ([], false) 0 ⟨by simp, by simp⟩
  rw [zero_add] at hinv
  set st := t.foldl (monStepS (D, K, E, M)) ([], false)
  obtain ⟨hlen, hent⟩ := hinv
  have hEnt : ∀ e ∈ st.1, codeLen e ≤ (cN + 6 * cI + cP) * Q ^ 3 := fun e he => by
    obtain ⟨e1, e2, e3, e4⟩ := hent e he
    have hk : codeLen e.1 ≤ cN * Q ^ 2 := by
      refine (hN e.1 D M.length (by simp [e1]) e2).trans (Nat.mul_le_mul_left _ ?_)
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hz : ∀ z ∈ e.2, z.natAbs.size ≤ L + 2 * L * L + 1 := fun z hz =>
      size_le_of_natAbs_le_pow ((e4 z hz).trans (mul_pow_bound ht hK hn))
    have hv : codeLen e.2 ≤ (6 * cI) * Q ^ 3 := by
      refine (hI e.2 (K + 1) _ e3.le hz).trans ?_
      have h3 : (K + 1 + 1) * (L + 2 * L * L + 1 + 1) ≤ 6 * Q ^ 3 := by
        have h4 : (K + 1 + 1) * (L + 2 * L * L + 1 + 1) ≤ (L + 2) * (L + 2 * L * L + 2) :=
          Nat.mul_le_mul (by omega) le_rfl
        have h5 : (L + 2) * (L + 2 * L * L + 2) ≤ 6 * Q ^ 3 := by
          simp only [Q]; ring_nf; nlinarith [Nat.zero_le (L * L * L), Nat.zero_le (L * L)]
        exact h4.trans h5
      calc _ ≤ cI * (6 * Q ^ 3) := Nat.mul_le_mul_left _ h3
        _ = 6 * cI * Q ^ 3 := by ring
    have := hP e.1 e.2 hQ hk hv
    rwa [show max 2 3 = 3 from rfl] at this
  have hTab : codeLen st.1 ≤ (cN + 6 * cI + cP + cL) * Q ^ 4 := by
    refine (hL st.1 L _ (hlen.trans ht) hEnt).trans ?_
    have hq1 : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ hQ
    calc (L + 1) * ((cN + 6 * cI + cP) * Q ^ 3 + cL)
        ≤ Q * ((cN + 6 * cI + cP) * Q ^ 3 + cL * Q ^ 3) :=
          Nat.mul_le_mul le_rfl (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hq1) _)
      _ = (cN + 6 * cI + cP + cL) * Q ^ 4 := by ring
  have := hP st.1 st.2 hQ hTab ((hB _).trans (FoldTools.polyLe_one cB Q))
  rw [show max 4 0 = 4 from rfl] at this
  refine this.trans (le_of_eq ?_)
  ring

@[blueprint "uni:pdc2-mon-table-poly-time"
  (statement := /-- \textbf{The generic pass is polynomial-time in the pad}: $(x,\mathit{pad})
    \mapsto\mathrm{monTable}(x,\mathit{pad})$, on every input and every pad. -/)]
theorem monTable_polyTime : PolyTime fun y : MonIn × ℕ => monTable y.1 y.2 := by
  have h := PolyTime.foldlPoly (l := fun y : MonIn × ℕ => codeList y.1.2.2.2.length y.2)
    (s := fun _ => (([] : List (List ℕ × List ℤ)), false)) (g := fun y => monStepS y.1)
    (PolyTime.comp (g := fun y : MonIn × ℕ => (y.1.2.2.2.length, y.2)) codeList_polyTime
      (by fun_prop)) (by fun_prop)
    (PolyTime.comp
      (g := fun p : (MonIn × ℕ) × (List (List ℕ × List ℤ) × Bool) × List ℕ =>
        (p.1.1, p.2.1, p.2.2)) monStepS_polyTime (by fun_prop)) monTable_prefix_codeLen_le
  exact (PolyTime.fst h).congr fun y => rfl

@[blueprint "uni:pdc2-entry-tab-c-poly-time"
  (statement := /-- \textbf{The entry table is polynomial-time} in $D$ (in unary). -/)]
theorem entryTabC_polyTime : PolyTime fun D : ℕ => entryTabC D := by
  unfold entryTabC; fun_prop

@[blueprint "uni:pdc2-det-table-l-poly-time"
  (statement := /-- \textbf{The table of a tagged determinant is polynomial-time} in
    $((D,\mathit{xs},\mathit{ys},K),\mathit{pad})$, on every input and every pad. -/)]
theorem detTableL_polyTime :
    PolyTime fun y : (ℕ × List Bool × List Bool × ℕ) × ℕ => detTableL y.1 y.2 := by
  unfold detTableL
  exact PolyTime.comp (f := fun y : DetIn × ℕ => detTable y.1 y.2) detTable_polyTime
    (PolyTime.prodMk (by
      refine PolyTime.prodMk (by fun_prop) (PolyTime.prodMk (by fun_prop)
        (PolyTime.prodMk (by fun_prop) (PolyTime.prodMk (by fun_prop) ?_)))
      exact PolyTime.comp entryTabC_polyTime (by fun_prop)) (by fun_prop))

namespace PolyTime

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc2-poly-time-block-idx"
  (statement := /-- The list of the numbers of a block is polynomial-time ($N$ in unary). -/)]
theorem blockIdx' {N s : α → ℕ} {g : α → Bool} (hN : PolyTime N) (hs : PolyTime s)
    (hg : PolyTime g) : PolyTime fun x => blockIdx (N x) (s x) (g x) := by
  unfold blockIdx; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc2-poly-time-cell-b"
  (statement := /-- A cell of the mixed matrix is polynomial-time. -/)]
theorem cellB' {D s r b : α → ℕ} {xs ys Cs cs : α → List Bool} (hD : PolyTime D)
    (hs : PolyTime s) (hxs : PolyTime xs) (hys : PolyTime ys) (hCs : PolyTime Cs)
    (hcs : PolyTime cs) (hr : PolyTime r) (hb : PolyTime b) :
    PolyTime fun x => cellB (D x) (s x) (xs x) (ys x) (Cs x) (cs x) (r x) (b x) := by
  unfold cellB; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc2-poly-time-pin-ok-l"
  (statement := /-- The pin tests on first-order data are polynomial-time. -/)]
theorem pinOkL' {s : α → ℕ} {g : α → Bool} {xs Cs cs : α → List Bool} (hs : PolyTime s)
    (hg : PolyTime g) (hxs : PolyTime xs) (hCs : PolyTime Cs) (hcs : PolyTime cs) :
    PolyTime fun x => pinOkL (s x) (g x) (xs x) (Cs x) (cs x) := by
  unfold pinOkL; fun_prop

omit [PolyTimeIntDiv] [PolyTimeBoundedFold] in
@[fun_prop, blueprint "uni:pdc2-poly-time-alloc-rest-l"
  (statement := /-- The allocated exponent on lists is polynomial-time. -/)]
theorem allocRestL' {D i : α → ℕ} {β a : α → ℕ × List ℕ} (hD : PolyTime D) (hi : PolyTime i)
    (hβ : PolyTime β) (ha : PolyTime a) :
    PolyTime fun x => allocRestL (D x) (i x) (β x) (a x) := by
  unfold allocRestL; fun_prop

end PolyTime

@[blueprint "uni:pdc2-block-table-poly-time"
  (statement := /-- \textbf{The table of a block determinant is polynomial-time in the pad}, on
    every input and every pad. -/)]
theorem blockTable_polyTime : PolyTime fun y : BlkIn × ℕ => blockTable y.1 y.2 := by
  unfold blockTable
  refine PolyTime.comp (f := fun y : MonIn × ℕ => monTable y.1 y.2) monTable_polyTime
    (PolyTime.prodMk (PolyTime.prodMk (by fun_prop) (PolyTime.prodMk (by fun_prop)
      (PolyTime.prodMk (PolyTime.comp entryTabC_polyTime (by fun_prop)) ?_))) (by fun_prop))
  unfold blockCells; fun_prop

@[blueprint "uni:pdc2-block-factor-table-poly-time"
  (statement := /-- \textbf{The table of a block factor is polynomial-time in the pad}, on every
    input and every pad. -/)]
theorem blockFactorTable_polyTime : PolyTime fun y : BlkIn × ℕ => blockFactorTable y.1 y.2 := by
  unfold blockFactorTable
  exact PolyTime.ite (by fun_prop) blockTable_polyTime (by fun_prop)

end Cert

end TC0SubExp
