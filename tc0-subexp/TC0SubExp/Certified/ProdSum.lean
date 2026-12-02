import TC0SubExp.Cert.Lists
import TC0SubExp.Cert.Compile.Order
import TC0SubExp.Certified.Basic

/-!
# The certified layer: general distributivity (`prod_sum`), and rules in budget form

Theorem module. No rule or axiom is added to the calculus `TC0SubExp.Cert`.

## General distributivity

`Cert.Derives.prod_sum`: for a list `l` of factors without repetition, nonempty index lists
`Λ i` and expressions `a i β` of operation depth `≤ d`,
`∏_{i∈l} ∑_{β∈Λ i} a i β = ∑_{f∈piList l} ∏_{i∈l} a i (f i)`
has a certified derivation of operation depth `d + 5` and of cost `2·10⁸ (n+1) (N+2)⁴`, with
`n` the number of factors and `N` the total size of the terms of the **result**
(`Cert.piList` is the list of the choice functions). The induction over the factors is
unrolled: for every suffix of `l` the two sides are written from the original entries, and
every prefix result is at most as large as the final result because every index list is
nonempty (`Cert.sizeList_piTerms_mono`). `Cert.Derives.prod_sum_piFinset` is the form for a
finite type of factors: the right side is the sum over the enumeration of
`Fintype.piFinset t`, as in the index set of the orbit-labelled decomposition and in the
records of an index; cost `3·10⁹ (N+2)⁵` with `N` at least the total size of the terms of
the result. `Cert.sizeList_sums_le_piFinset`: the product of sums is at most twice as large
as its expansion (every entry occurs in a term), so all costs are polynomial in the result.

The operation depth: the identity has depth `d + 2` on both sides; the derivation has the
lines `S_i · ∑_f p_f` and `∑_f S_i · p_f` of depth `d + 3`, and the base cases
`a · 0 = 0` of scalar distributivity (additive cancellation, three operations above `a`) need
`d + 5`. (Variants of `mul_sum`, `sum_mul` for nonempty lists would give `d + 4`.)

## Rules in budget form

The derived rules of `TC0SubExp.Cert.Lists` without context, with the cost as a function of
one budget `W` (namespace `Cert.Derives`, suffix `₀`):

* `Derives.weight_le`: a derivation costs at least the weight of its conclusion; hence
  `Derives.size_le_cost`, and the combinators `eq_trans₀` (`13 (s₁ + s₂)`), `eq_symm₀`
  (`9 s`), `congr_mul₀` (`13 (s₁ + s₂)`), `congr_sum₀`, `congr_prod₀`
  (`8 (W+1)² (t+1)` for `≤ W` entries each derived at the cost `t`) need **no bound on the
  sizes** of the expressions;
* leaves, each with one bound `… ≤ W` on the total size of its lists: `tt_eq₀`,
  `closed_eq₀`, `prod_cons₀`, `prod_append₀`, `prod_flatMap₀`, `sum_flatMap₀`, `prod_perm₀`,
  `sum_perm₀`, `prod_mul_prod₀`, `prod_comm₀`, `mul_sum₀`, `sum_mul₀`, `mul_zero₀`,
  `zero_mul₀`, `mul_assoc₀`, `mul_comm₀`.

For inductions, where the cost of a premise must not be multiplied: `eq_trans_add`,
`congr_mul_add`, `congr_sum_sz` (with explicit size bounds). Generic helpers:
`Cert.perm_flatMap_filter` (regrouping of a list by classes), `Cert.polyBdd_comp`.
`Cert.polyBdd_tac` proves `Order.PolyBdd p` for a cost function `p` built from these.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

/-- Proves that a function built from polynomially bounded functions by sums, products and
powers is polynomially bounded. -/
macro "polyBdd_tac" : tactic =>
  `(tactic| repeat first
    | assumption
    | exact Order.PolyBdd.id
    | exact Order.PolyBdd.const _
    | apply Order.PolyBdd.pow
    | apply Order.PolyBdd.mul
    | apply Order.PolyBdd.add)

namespace Derives

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ}

/-! ### The cost dominates the weight -/

@[blueprint "aux:cert-prodsum-weight-le"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$ then $\mathrm{wt}(J)\le s$:
    every rule pays at least the weight of its conclusion. -/)]
theorem weight_le {s : ℕ} {J : Judgement V} (h : Derives H c s J) : J.weight ≤ s := by
  induction h with
  | hyp _ _ => exact le_rfl
  | ax a _ =>
    cases a with
    | tt X Γ Δ _ _ _ => exact Nat.le_mul_of_pos_left _ (by positivity)
    | _ => exact le_rfl
  | struct _ _ _ _ _ => exact Nat.le_add_left _ _
  | cut _ _ _ _ _ => exact Nat.le_add_left _ _
  | chain _ _ _ ih₂ => exact ih₂.trans (Nat.le_add_left _ _)
  | mono _ _ hs ih => exact ih.trans hs

@[blueprint "aux:cert-prodsum-size-le-cost"
  (statement := /-- If $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\ \Rightarrow a=b$ then
    $|a|+|b|+2\le s$. -/)]
theorem size_le_cost {s : ℕ} {a b : Expr V} (h : Derives H c s ([] ⟹ᶜ [.eq a b])) :
    a.size + b.size + 2 ≤ s := by
  have := weight_le h
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size] at this
  omega

/-! ### Combinators without size conditions -/

@[blueprint "aux:cert-prodsum-eq-trans"
  (statement := /-- From $\mathsf{Cert}[c,s_1]\vdash\ \Rightarrow a=b$ and
    $\mathsf{Cert}[c,s_2]\vdash\ \Rightarrow b=d$:
    $\mathsf{Cert}[c,\ 13(s_1+s_2)]\vdash\ \Rightarrow a=d$. -/)]
theorem eq_trans₀ {s₁ s₂ : ℕ} {a b d : Expr V} (h₁ : Derives H c s₁ ([] ⟹ᶜ [.eq a b]))
    (h₂ : Derives H c s₂ ([] ⟹ᶜ [.eq b d])) :
    Derives H c (13 * (s₁ + s₂)) ([] ⟹ᶜ [.eq a d]) := by
  have w₁ := size_le_cost h₁
  have w₂ := size_le_cost h₂
  refine (eq_trans h₁ h₂).mono_cost ?_
  simp only [Atom.sizeList_nil]
  omega

@[blueprint "aux:cert-prodsum-eq-symm"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\ \Rightarrow a=b$:
    $\mathsf{Cert}[c,\ 9s]\vdash\ \Rightarrow b=a$. -/)]
theorem eq_symm₀ {s : ℕ} {a b : Expr V} (h : Derives H c s ([] ⟹ᶜ [.eq a b])) :
    Derives H c (9 * s) ([] ⟹ᶜ [.eq b a]) := by
  have w := size_le_cost h
  refine (eq_symm h).mono_cost ?_
  simp only [Atom.sizeList_nil]
  omega

@[blueprint "aux:cert-prodsum-congr-mul"
  (statement := /-- From $\mathsf{Cert}[c,s_1]\vdash\ \Rightarrow a=a'$ and
    $\mathsf{Cert}[c,s_2]\vdash\ \Rightarrow b=b'$, the four expressions of operation depth
    $<c$: $\mathsf{Cert}[c,\ 13(s_1+s_2)]\vdash\ \Rightarrow a\cdot b=a'\cdot b'$. -/)]
theorem congr_mul₀ {s₁ s₂ : ℕ} {a a' b b' : Expr V}
    (h₁ : Derives H c s₁ ([] ⟹ᶜ [.eq a a'])) (h₂ : Derives H c s₂ ([] ⟹ᶜ [.eq b b']))
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    Derives H c (13 * (s₁ + s₂)) ([] ⟹ᶜ [.eq (mul a b) (mul a' b')]) := by
  have w₁ := size_le_cost h₁
  have w₂ := size_le_cost h₂
  refine (congr_mul h₁ h₂ hc).mono_cost ?_
  simp only [Atom.sizeList_nil]
  omega

@[blueprint "aux:cert-prodsum-eq-refl"
  (statement := /-- For $|a|\le W$ and $\mathrm{od}(a)\le c$:
    $\mathsf{Cert}[c,\ 4W+4]\vdash\ \Rightarrow a=a$. -/)]
theorem eq_refl₀ (a : Expr V) {W : ℕ} (ha : a.size ≤ W) (hc : a.opDepth ≤ c) :
    Derives H c (4 * W + 4) ([] ⟹ᶜ [.eq a a]) := by
  refine (eq_refl (H := H) (Γ := []) a (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil]
  omega

@[blueprint "aux:cert-prodsum-mul-left"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\ \Rightarrow b=b'$, for $|a|\le W$ and
    $a,b,b'$ of operation depth $<c$:
    $\mathsf{Cert}[c,\ 13(4W+4+s)]\vdash\ \Rightarrow a\cdot b=a\cdot b'$. -/)]
theorem mul_left₀ (a : Expr V) {s W : ℕ} {b b' : Expr V} (ha : a.size ≤ W)
    (h : Derives H c s ([] ⟹ᶜ [.eq b b']))
    (hc : max a.opDepth (max b.opDepth b'.opDepth) + 1 ≤ c) :
    Derives H c (13 * (4 * W + 4 + s)) ([] ⟹ᶜ [.eq (mul a b) (mul a b')]) :=
  congr_mul₀ (eq_refl₀ a ha (by omega)) h (by omega)

@[blueprint "aux:cert-prodsum-mul-right"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\ \Rightarrow a=a'$, for $|b|\le W$ and
    $a,a',b$ of operation depth $<c$:
    $\mathsf{Cert}[c,\ 13(s+4W+4)]\vdash\ \Rightarrow a\cdot b=a'\cdot b$. -/)]
theorem mul_right₀ (b : Expr V) {s W : ℕ} {a a' : Expr V} (hb : b.size ≤ W)
    (h : Derives H c s ([] ⟹ᶜ [.eq a a']))
    (hc : max (max a.opDepth a'.opDepth) b.opDepth + 1 ≤ c) :
    Derives H c (13 * (s + (4 * W + 4))) ([] ⟹ᶜ [.eq (mul a b) (mul a' b)]) :=
  congr_mul₀ h (eq_refl₀ b hb (by omega)) (by omega)

@[blueprint "aux:cert-prodsum-sizes-of-derives"
  (statement := /-- If $\mathsf{Cert}[c,t]\vdash\ \Rightarrow a_j=b_j$ for every $j$ of a
    list $l$, then $\sum_{j\in l}|a_j|+\sum_{j\in l}|b_j|\le|l|\,t$. -/)]
theorem sizeList_le_of_forall {ι : Type*} (l : List ι) (a b : ι → Expr V) {t : ℕ}
    (h : ∀ j ∈ l, Derives H c t ([] ⟹ᶜ [.eq (a j) (b j)])) :
    sizeList (l.map a) + sizeList (l.map b) ≤ l.length * t := by
  induction l with
  | nil => simp [sizeList]
  | cons j l ih =>
    have h1 := size_le_cost (h j (by simp))
    have h2 := ih fun i hi => h i (by simp [hi])
    simp only [List.map_cons, sizeList, List.length_cons, Nat.add_mul]
    omega

@[blueprint "aux:cert-prodsum-congr-arith"
  (statement := /-- For natural numbers $n\le W$ and $S\le nt$:
    $nt+(2n+2)(2S+n+4)\le8(W+1)^2(t+1)$. -/)]
theorem congr_arith {n W S t : ℕ} (hn : n ≤ W) (hS : S ≤ n * t) :
    n * t + (2 * n + 2) * (2 * S + n + 4) ≤ 8 * (W + 1) ^ 2 * (t + 1) := by
  have h1 : n * t ≤ W * t := Nat.mul_le_mul_right _ hn
  have h2 : (2 * n + 2) * (2 * S + n + 4) ≤ (2 * W + 2) * (2 * (W * t) + W + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : W * t + (2 * W + 2) * (2 * (W * t) + W + 4) ≤ 8 * (W + 1) ^ 2 * (t + 1) := by
    nlinarith [Nat.zero_le (W * W * t), Nat.zero_le (W * t), Nat.zero_le (W * W)]
  omega

@[blueprint "aux:cert-prodsum-congr-sum"
  (statement := /-- \emph{Congruence of sums, budget form.} Let $l$ be a list of at most $W$
    indices and $\mathsf{Cert}[c,t]\vdash\ \Rightarrow a_j=b_j$ for every $j\in l$, all
    $a_j,b_j$ of operation depth $<c$. Then
    $\mathsf{Cert}[c,\ 8(W+1)^2(t+1)]\vdash\ \Rightarrow\sum(a_j)_{j\in l}=
    \sum(b_j)_{j\in l}$. -/)]
theorem congr_sum₀ {ι : Type*} (l : List ι) (a b : ι → Expr V) {t W : ℕ} (hl : l.length ≤ W)
    (h : ∀ j ∈ l, Derives H c t ([] ⟹ᶜ [.eq (a j) (b j)]))
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    Derives H c (8 * (W + 1) ^ 2 * (t + 1))
      ([] ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))]) := by
  have hS := sizeList_le_of_forall l a b h
  refine (congr_sum_map (Γ := []) l a b (fun _ => t) h (Example.depthList_nil_le c)
    hc).mono_cost ?_
  have e : (l.map fun _ => t).sum = l.length * t := by simp
  rw [e]
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact congr_arith hl hS

@[blueprint "aux:cert-prodsum-congr-prod"
  (statement := /-- \emph{Congruence of products, budget form.} Under the hypotheses of the
    rule for sums,
    $\mathsf{Cert}[c,\ 8(W+1)^2(t+1)]\vdash\ \Rightarrow\prod(a_j)_{j\in l}=
    \prod(b_j)_{j\in l}$. -/)]
theorem congr_prod₀ {ι : Type*} (l : List ι) (a b : ι → Expr V) {t W : ℕ} (hl : l.length ≤ W)
    (h : ∀ j ∈ l, Derives H c t ([] ⟹ᶜ [.eq (a j) (b j)]))
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    Derives H c (8 * (W + 1) ^ 2 * (t + 1))
      ([] ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))]) := by
  have hS := sizeList_le_of_forall l a b h
  refine (congr_prod_map (Γ := []) l a b (fun _ => t) h (Example.depthList_nil_le c)
    hc).mono_cost ?_
  have e : (l.map fun _ => t).sum = l.length * t := by simp
  rw [e]
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact congr_arith hl hS

/-! ### Leaves in budget form -/

@[blueprint "aux:cert-prodsum-tt-eq"
  (statement := /-- \emph{Truth-table equality, budget form.} If the variables of $a$, $b$
    lie in a list $X$ with $2^{|X|}\le W$, the two expressions have the same value under
    every assignment, operation depth $\le c$ and $|a|+|b|\le W$, then
    $\mathsf{Cert}[c,\ W(W+2)]\vdash\ \Rightarrow a=b$. -/)]
theorem tt_eq₀ (X : List V) (a b : Expr V) {W : ℕ} (hX : 2 ^ X.length ≤ W)
    (hW : a.size + b.size ≤ W) (ha : a.vars ⊆ X) (hb : b.vars ⊆ X)
    (hval : ∀ σ : V → Bool, a.eval σ = b.eval σ) (hc : max a.opDepth b.opDepth ≤ c) :
    Derives H c (W * (W + 2)) ([] ⟹ᶜ [.eq a b]) :=
  (tt_eq X a b ha hb hval hc).mono_cost (Nat.mul_le_mul hX (by omega))

@[blueprint "aux:cert-prodsum-closed-eq"
  (statement := /-- \emph{Closed evaluation, budget form.} For closed expressions $a$, $b$
    with the same value, of operation depth $\le c$ and with $|a|+|b|\le W$:
    $\mathsf{Cert}[c,\ 2W+4]\vdash\ \Rightarrow a=b$. -/)]
theorem closed_eq₀ (a b : Expr V) {W : ℕ} (hW : a.size + b.size ≤ W) (ha : a.vars = [])
    (hb : b.vars = []) (hval : ∀ σ : V → Bool, a.eval σ = b.eval σ)
    (hc : max a.opDepth b.opDepth ≤ c) : Derives H c (2 * W + 4) ([] ⟹ᶜ [.eq a b]) := by
  refine (closed_eq (Γ := []) a b ha hb hval (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil]
  omega

@[blueprint "aux:cert-prodsum-prod-cons"
  (statement := /-- For $|a|+|\mathbf b|\le W$ and operation depths $\le c-3$:
    $\mathsf{Cert}[c,\ 1000(W+1)(W+4)]\vdash\ \Rightarrow\prod(a,\mathbf b)=
    a\cdot\prod(\mathbf b)$. -/)]
theorem prod_cons₀ (a : Expr V) (bs : List (Expr V)) {W : ℕ} (hW : a.size + sizeList bs ≤ W)
    (hc : max a.opDepth (opDepthList bs) + 3 ≤ c) :
    Derives H c (1000 * (W + 1) * (W + 4)) ([] ⟹ᶜ [.eq (prod (a :: bs)) (mul a (prod bs))]) := by
  have hl := length_le_sizeList bs
  refine (prod_cons (Γ := []) a bs (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

@[blueprint "aux:cert-prodsum-prod-append"
  (statement := /-- For $|\mathbf a|+|\mathbf b|\le W$ and operation depths $\le c-3$:
    $\mathsf{Cert}[c,\ 400(W+1)(W+4)]\vdash\ \Rightarrow\prod(\mathbf a,\mathbf b)=
    \prod(\mathbf a)\cdot\prod(\mathbf b)$. -/)]
theorem prod_append₀ (as bs : List (Expr V)) {W : ℕ} (hW : sizeList as + sizeList bs ≤ W)
    (hc : max (opDepthList as) (opDepthList bs) + 3 ≤ c) :
    Derives H c (400 * (W + 1) * (W + 4))
      ([] ⟹ᶜ [.eq (prod (as ++ bs)) (mul (prod as) (prod bs))]) := by
  have hl := length_le_sizeList bs
  refine (prod_append (Γ := []) as bs (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

@[blueprint "aux:cert-prodsum-prod-flatmap"
  (statement := /-- For a list $l$ of indices and lists $f_i$ of expressions of operation
    depth $\le c-3$, with $\sum_i|f_i|+|l|\le W$:
    $\mathsf{Cert}[c,\ 700(W+1)(W+4)]\vdash\ \Rightarrow
    \prod\bigl(\prod(f_i)\bigr)_{i\in l}=\prod(f_i)_{i\in l}$. -/)]
theorem prod_flatMap₀ {ι : Type*} (l : List ι) (f : ι → List (Expr V)) {W : ℕ}
    (hW : sizeList (l.flatMap f) + l.length ≤ W) (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    Derives H c (700 * (W + 1) * (W + 4))
      ([] ⟹ᶜ [.eq (prod (l.map fun i => prod (f i))) (prod (l.flatMap f))]) := by
  have hl := length_le_sizeList (l.flatMap f)
  refine (prod_flatMap (Γ := []) l f (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

@[blueprint "aux:cert-prodsum-sum-flatmap"
  (statement := /-- For a list $l$ of indices and lists $f_i$ of expressions of operation
    depth $\le c-3$, with $\sum_i|f_i|+|l|\le W$:
    $\mathsf{Cert}[c,\ 700(W+1)(W+4)]\vdash\ \Rightarrow
    \sum\bigl(\sum(f_i)\bigr)_{i\in l}=\sum(f_i)_{i\in l}$. -/)]
theorem sum_flatMap₀ {ι : Type*} (l : List ι) (f : ι → List (Expr V)) {W : ℕ}
    (hW : sizeList (l.flatMap f) + l.length ≤ W) (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    Derives H c (700 * (W + 1) * (W + 4))
      ([] ⟹ᶜ [.eq (sum (l.map fun i => sum (f i))) (sum (l.flatMap f))]) := by
  have hl := length_le_sizeList (l.flatMap f)
  refine (sum_flatMap (Γ := []) l f (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

@[blueprint "aux:cert-prodsum-prod-perm"
  (statement := /-- For a permutation $\mathbf b$ of a list $\mathbf a$ of expressions of
    operation depth $\le c-3$ with $|\mathbf a|\le W$:
    $\mathsf{Cert}[c,\ 600(W+1)^2(W+4)]\vdash\ \Rightarrow\prod(\mathbf a)=
    \prod(\mathbf b)$. -/)]
theorem prod_perm₀ {as bs : List (Expr V)} (hp : as.Perm bs) {W : ℕ} (hW : sizeList as ≤ W)
    (hc : opDepthList as + 3 ≤ c) :
    Derives H c (600 * (W + 1) ^ 2 * (W + 4)) ([] ⟹ᶜ [.eq (prod as) (prod bs)]) := by
  have hl := length_le_sizeList as
  refine (prod_perm (Γ := []) hp (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)

@[blueprint "aux:cert-prodsum-sum-perm"
  (statement := /-- For a permutation $\mathbf b$ of a list $\mathbf a$ of expressions of
    operation depth $\le c-3$ with $|\mathbf a|\le W$:
    $\mathsf{Cert}[c,\ 600(W+1)^2(W+4)]\vdash\ \Rightarrow\sum(\mathbf a)=
    \sum(\mathbf b)$. -/)]
theorem sum_perm₀ {as bs : List (Expr V)} (hp : as.Perm bs) {W : ℕ} (hW : sizeList as ≤ W)
    (hc : opDepthList as + 3 ≤ c) :
    Derives H c (600 * (W + 1) ^ 2 * (W + 4)) ([] ⟹ᶜ [.eq (sum as) (sum bs)]) := by
  have hl := length_le_sizeList as
  refine (sum_perm (Γ := []) hp (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)

@[blueprint "aux:cert-prodsum-prod-mul-prod"
  (statement := /-- For a list $l$ of indices and expressions $a_i,b_i$ of operation depth
    $\le c-3$ with $\sum_i|a_i|+\sum_i|b_i|\le W$:
    $\mathsf{Cert}[c,\ 9000(W+1)^2(W+4)]\vdash\ \Rightarrow\prod(a_i\cdot b_i)_{i\in l}=
    \prod(a_i)_{i\in l}\cdot\prod(b_i)_{i\in l}$. -/)]
theorem prod_mul_prod₀ {ι : Type*} (l : List ι) (a b : ι → Expr V) {W : ℕ}
    (hW : sizeList (l.map a) + sizeList (l.map b) ≤ W)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c) :
    Derives H c (9000 * (W + 1) ^ 2 * (W + 4))
      ([] ⟹ᶜ [.eq (prod (l.map fun i => mul (a i) (b i)))
        (mul (prod (l.map a)) (prod (l.map b)))]) := by
  have hl := length_le_sizeList (l.map a)
  rw [List.length_map] at hl
  refine (prod_mul_prod (Γ := []) l a b (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) (by omega)

@[blueprint "aux:cert-prodsum-prod-comm"
  (statement := /-- For lists $l_1$, $l_2$ of at most $W$ indices and expressions $a_{ij}$ of
    operation depth $\le d\le c-3$ such that the list of the inner products
    $\prod(a_{ij})_{j\in l_2}$, $i\in l_1$, has total size $\le W$:
    $\mathsf{Cert}[c,\ 2500(W+1)^4(2W+4)]\vdash\ \Rightarrow
    \prod\bigl(\prod(a_{ij})_{j\in l_2}\bigr)_{i\in l_1}=
    \prod\bigl(\prod(a_{ij})_{i\in l_1}\bigr)_{j\in l_2}$. -/)]
theorem prod_comm₀ {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) {d W : ℕ}
    (h₁ : l₁.length ≤ W) (h₂ : l₂.length ≤ W)
    (hW : sizeList (l₁.map fun i => prod (l₂.map fun j => a i j)) ≤ W)
    (hd : ∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) (hc : d + 3 ≤ c) :
    Derives H c (2500 * (W + 1) ^ 4 * (2 * W + 4))
      ([] ⟹ᶜ [.eq (prod (l₁.map fun i => prod (l₂.map fun j => a i j)))
        (prod (l₂.map fun j => prod (l₁.map fun i => a i j)))]) := by
  refine (prod_comm (Γ := []) l₁ l₂ a hd (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  have e : (W + 1) ^ 4 = ((W + 1) * (W + 1)) ^ 2 := by ring
  rw [e]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul (by omega) (by omega)) 2)) (by omega)

@[blueprint "aux:cert-prodsum-mul-sum"
  (statement := /-- For $|a|\le W$, $|\mathbf b|\le W$ and operation depths $\le c-4$:
    $\mathsf{Cert}[c,\ 5002(W+1)(W+2)^2]\vdash\ \Rightarrow a\cdot\sum(b_j)_j=
    \sum(a\cdot b_j)_j$. -/)]
theorem mul_sum₀ (a : Expr V) (bs : List (Expr V)) {W : ℕ} (ha : a.size ≤ W)
    (hW : sizeList bs ≤ W) (hc : max a.opDepth (opDepthList bs) + 4 ≤ c) :
    Derives H c (5002 * (W + 1) * (W + 2) ^ 2)
      ([] ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))]) := by
  have hl := length_le_sizeList bs
  refine (mul_sum (Γ := []) a bs (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  have h1 : bs.length * (a.size + 1) ≤ W * (W + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : sizeList bs + bs.length * (a.size + 1) + a.size + 4 ≤ (W + 2) ^ 2 := by
    nlinarith
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h2

@[blueprint "aux:cert-prodsum-sum-mul"
  (statement := /-- For $|b|\le W$, $|\mathbf a|\le W$ and operation depths $\le c-4$:
    $\mathsf{Cert}[c,\ 6002(W+1)(W+2)^2]\vdash\ \Rightarrow\Bigl(\sum(a_i)_i\Bigr)\cdot b=
    \sum(a_i\cdot b)_i$. -/)]
theorem sum_mul₀ (as : List (Expr V)) (b : Expr V) {W : ℕ} (hb : b.size ≤ W)
    (hW : sizeList as ≤ W) (hc : max b.opDepth (opDepthList as) + 4 ≤ c) :
    Derives H c (6002 * (W + 1) * (W + 2) ^ 2)
      ([] ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))]) := by
  have hl := length_le_sizeList as
  refine (sum_mul (Γ := []) as b (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  have h1 : as.length * (b.size + 1) ≤ W * (W + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : sizeList as + as.length * (b.size + 1) + b.size + 4 ≤ (W + 2) ^ 2 := by
    nlinarith
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h2

@[blueprint "aux:cert-prodsum-mul-zero"
  (statement := /-- For $|a|\le W$ and $\mathrm{od}(a)\le c-4$:
    $\mathsf{Cert}[c,\ 4010(W+1)]\vdash\ \Rightarrow a\cdot\underline0=\underline0$. -/)]
theorem mul_zero₀ (a : Expr V) {W : ℕ} (ha : a.size ≤ W) (hc : a.opDepth + 4 ≤ c) :
    Derives H c (4010 * (W + 1)) ([] ⟹ᶜ [.eq (mul a (const 0)) (const 0)]) := by
  refine (mul_zero (Γ := []) a (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul_left _ (by omega)

@[blueprint "aux:cert-prodsum-zero-mul"
  (statement := /-- For $|a|\le W$ and $\mathrm{od}(a)\le c-4$:
    $\mathsf{Cert}[c,\ 4200(W+1)]\vdash\ \Rightarrow\underline0\cdot a=\underline0$. -/)]
theorem zero_mul₀ (a : Expr V) {W : ℕ} (ha : a.size ≤ W) (hc : a.opDepth + 4 ≤ c) :
    Derives H c (4200 * (W + 1)) ([] ⟹ᶜ [.eq (mul (const 0) a) (const 0)]) := by
  refine (zero_mul (Γ := []) a (Example.depthList_nil_le c) hc).mono_cost ?_
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.mul_le_mul_left _ (by omega)

@[blueprint "aux:cert-prodsum-mul-assoc"
  (statement := /-- For $|a|+|b|+|d|\le W$ and $a\cdot b$, $b\cdot d$ of operation depth
    $<c$: $\mathsf{Cert}[c,\ 4W+12]\vdash\ \Rightarrow(a\cdot b)\cdot d=a\cdot(b\cdot d)$. -/)]
theorem mul_assoc₀ (a b d : Expr V) {W : ℕ} (hW : a.size + b.size + d.size ≤ W)
    (hc : max (max a.opDepth b.opDepth) d.opDepth + 2 ≤ c) :
    Derives H c (4 * W + 12) ([] ⟹ᶜ [.eq (mul (mul a b) d) (mul a (mul b d))]) := by
  refine (ax_ctx (H := H) (c := c) (Γ := []) (.mulAssoc a b d) rfl rfl
    (Example.depthList_nil_le c) (by
      simp only [Atom.depthList, Atom.depth, opDepth]
      omega)).mono_cost ?_
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size]
  omega

@[blueprint "aux:cert-prodsum-mul-comm"
  (statement := /-- For $|a|+|b|\le W$ and $a$, $b$ of operation depth $<c$:
    $\mathsf{Cert}[c,\ 4W+8]\vdash\ \Rightarrow a\cdot b=b\cdot a$. -/)]
theorem mul_comm₀ (a b : Expr V) {W : ℕ} (hW : a.size + b.size ≤ W)
    (hc : max a.opDepth b.opDepth + 1 ≤ c) :
    Derives H c (4 * W + 8) ([] ⟹ᶜ [.eq (mul a b) (mul b a)]) := by
  refine (ax_ctx (H := H) (c := c) (Γ := []) (.mulComm a b) rfl rfl
    (Example.depthList_nil_le c) (by
      simp only [Atom.depthList, Atom.depth, opDepth]
      omega)).mono_cost ?_
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size]
  omega

@[blueprint "aux:cert-prodsum-eq-trans-add"
  (statement := /-- \emph{Transitivity, additive form.} From
    $\mathsf{Cert}[c,s_1]\vdash\ \Rightarrow a=b$ and
    $\mathsf{Cert}[c,s_2]\vdash\ \Rightarrow b=d$ with $|a|+|b|+|d|\le W$:
    $\mathsf{Cert}[c,\ s_1+s_2+12W+24]\vdash\ \Rightarrow a=d$. (For inductions: the costs
    of the premises are not multiplied.) -/)]
theorem eq_trans_add {s₁ s₂ W : ℕ} {a b d : Expr V} (h₁ : Derives H c s₁ ([] ⟹ᶜ [.eq a b]))
    (h₂ : Derives H c s₂ ([] ⟹ᶜ [.eq b d])) (hW : a.size + b.size + d.size ≤ W) :
    Derives H c (s₁ + s₂ + 12 * W + 24) ([] ⟹ᶜ [.eq a d]) := by
  refine (eq_trans h₁ h₂).mono_cost ?_
  simp only [Atom.sizeList_nil]
  omega

@[blueprint "aux:cert-prodsum-congr-mul-add"
  (statement := /-- \emph{Congruence of a product, additive form.} From
    $\mathsf{Cert}[c,s_1]\vdash\ \Rightarrow a=a'$ and
    $\mathsf{Cert}[c,s_2]\vdash\ \Rightarrow b=b'$ with $|a|+|a'|+|b|+|b'|\le W$ and the four
    expressions of operation depth $<c$:
    $\mathsf{Cert}[c,\ s_1+s_2+12W+36]\vdash\ \Rightarrow a\cdot b=a'\cdot b'$. -/)]
theorem congr_mul_add {s₁ s₂ W : ℕ} {a a' b b' : Expr V}
    (h₁ : Derives H c s₁ ([] ⟹ᶜ [.eq a a'])) (h₂ : Derives H c s₂ ([] ⟹ᶜ [.eq b b']))
    (hW : a.size + a'.size + b.size + b'.size ≤ W)
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    Derives H c (s₁ + s₂ + 12 * W + 36) ([] ⟹ᶜ [.eq (mul a b) (mul a' b')]) := by
  refine (congr_mul h₁ h₂ hc).mono_cost ?_
  simp only [Atom.sizeList_nil]
  omega

@[blueprint "aux:cert-prodsum-congr-sum-sz"
  (statement := /-- \emph{Congruence of sums with size bounds.} Let $l$ be a list of at most
    $n$ indices and $\mathsf{Cert}[c,t]\vdash\ \Rightarrow a_j=b_j$ for every $j\in l$, with
    $\sum_j|a_j|+\sum_j|b_j|\le W$ and all $a_j,b_j$ of operation depth $<c$. Then
    $\mathsf{Cert}[c,\ nt+(2n+2)(2W+n+4)]\vdash\ \Rightarrow\sum(a_j)_{j\in l}=
    \sum(b_j)_{j\in l}$. -/)]
theorem congr_sum_sz {ι : Type*} (l : List ι) (a b : ι → Expr V) {t n W : ℕ}
    (hl : l.length ≤ n) (hW : sizeList (l.map a) + sizeList (l.map b) ≤ W)
    (h : ∀ j ∈ l, Derives H c t ([] ⟹ᶜ [.eq (a j) (b j)]))
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    Derives H c (n * t + (2 * n + 2) * (2 * W + n + 4))
      ([] ⟹ᶜ [.eq (sum (l.map a)) (sum (l.map b))]) := by
  refine (congr_sum_map (Γ := []) l a b (fun _ => t) h (Example.depthList_nil_le c)
    hc).mono_cost ?_
  have e : (l.map fun _ => t).sum = l.length * t := by simp
  rw [e]
  simp only [Atom.sizeList_nil, Nat.add_zero]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hl) (Nat.mul_le_mul (by omega) (by omega))

end Derives

/-! ### Operation depths and sizes of lists -/

section Lists

variable {V : Type u}

@[blueprint "aux:cert-prodsum-depth-map-le"
  (statement := /-- A list $(f_i)_{i\in l}$ of expressions of operation depth $\le d$ has
    largest operation depth $\le d$. -/)]
theorem opDepthList_map_le {ι : Type*} (l : List ι) (f : ι → Expr V) {d : ℕ}
    (h : ∀ i ∈ l, (f i).opDepth ≤ d) : opDepthList (l.map f) ≤ d :=
  opDepthList_le_iff.2 fun e he => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact h i hi

@[blueprint "aux:cert-prodsum-depth-flatmap-le"
  (statement := /-- If all entries of the lists $f_i$, $i\in l$, have operation depth
    $\le d$, so has their concatenation. -/)]
theorem opDepthList_flatMap_le {ι : Type*} (l : List ι) (f : ι → List (Expr V)) {d : ℕ}
    (h : ∀ i ∈ l, ∀ e ∈ f i, e.opDepth ≤ d) : opDepthList (l.flatMap f) ≤ d :=
  opDepthList_le_iff.2 fun e he => by
    obtain ⟨i, hi, hei⟩ := List.mem_flatMap.1 he
    exact h i hi e hei

@[blueprint "aux:cert-prodsum-size-map-prod-cons"
  (statement := /-- For a list $L$ of $m$ indices, expressions $a_b$ and a list $\mathbf r$
    of expressions: $\sum_{b\in L}|\prod(a_b,\mathbf r)|=\sum_{b\in L}|a_b|+
    m\,(|\mathbf r|+1)$. -/)]
theorem sizeList_map_prod_cons {α : Type*} (L : List α) (a : α → Expr V) (r : List (Expr V)) :
    sizeList (L.map fun b => prod (a b :: r)) =
      sizeList (L.map a) + L.length * (sizeList r + 1) := by
  induction L with
  | nil => simp [sizeList]
  | cons b L ih =>
    simp only [List.map_cons, sizeList, Expr.size, ih, List.length_cons]
    ring

@[blueprint "aux:cert-prodsum-size-flatmap-prod-cons"
  (statement := /-- For a list $P$ of $q$ indices with lists $\mathbf r_f$ and a list $L$ of
    $m$ indices with expressions $a_b$:
    $\sum_{f\in P}\sum_{b\in L}|\prod(a_b,\mathbf r_f)|=q\sum_{b\in L}|a_b|+
    m\sum_{f\in P}|\prod(\mathbf r_f)|$. -/)]
theorem sizeList_flatMap_prod_cons {α β : Type*} (P : List β) (L : List α) (a : α → Expr V)
    (r : β → List (Expr V)) :
    sizeList (P.flatMap fun f => L.map fun b => prod (a b :: r f)) =
      P.length * sizeList (L.map a) + L.length * sizeList (P.map fun f => prod (r f)) := by
  induction P with
  | nil => simp [sizeList]
  | cons f P ih =>
    simp only [List.flatMap_cons, sizeList_append, sizeList_map_prod_cons, ih, List.map_cons,
      sizeList, Expr.size, List.length_cons]
    ring

@[blueprint "aux:cert-prodsum-vars-map-subset"
  (statement := /-- If the variables of all expressions $f_i$, $i\in l$, lie in a list $X$,
    so do the variables of the list $(f_i)_{i\in l}$. -/)]
theorem varsList_map_subset {ι : Type*} (l : List ι) (f : ι → Expr V) (X : List V)
    (h : ∀ i ∈ l, (f i).vars ⊆ X) : varsList (l.map f) ⊆ X := by
  induction l with
  | nil => simp [varsList]
  | cons i l ih =>
    simp only [List.map_cons, varsList]
    exact List.append_subset.2 ⟨h i (by simp), ih fun j hj => h j (by simp [hj])⟩

@[blueprint "aux:cert-prodsum-vars-append-subset"
  (statement := /-- If the variables of two lists of expressions lie in a list $X$, so do
    the variables of their concatenation. -/)]
theorem varsList_append_subset (es es' : List (Expr V)) (X : List V) (h : varsList es ⊆ X)
    (h' : varsList es' ⊆ X) : varsList (es ++ es') ⊆ X := by
  induction es with
  | nil => simpa using h'
  | cons e es ih =>
    simp only [List.cons_append, varsList] at h ⊢
    obtain ⟨h1, h2⟩ := List.append_subset.1 h
    exact List.append_subset.2 ⟨h1, ih h2⟩

@[blueprint "aux:cert-prodsum-size-le-flatmap"
  (statement := /-- For $i\in l$ the total size of the list $f_i$ is at most the total size
    of the concatenation of the lists $f_j$, $j\in l$. -/)]
theorem sizeList_le_sizeList_flatMap {ι : Type*} (l : List ι) (f : ι → List (Expr V)) {i : ι}
    (hi : i ∈ l) : sizeList (f i) ≤ sizeList (l.flatMap f) := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    simp only [List.flatMap_cons, sizeList_append]
    rcases List.mem_cons.1 hi with rfl | h
    · omega
    · have := ih h
      omega

@[blueprint "aux:cert-prodsum-perm-flatmap-filter"
  (statement := /-- \emph{Regrouping by classes.} Let $l$ be a list without repetition,
    $c$ a map from its entries to classes and $ks$ a list of classes without repetition that
    contains all $c(a)$, $a\in l$. Then the concatenation over $k\in ks$ of the sublists
    $(a\in l: c(a)=k)$ is a permutation of $l$; so is, for every map $f$, the concatenation
    of the lists $(f(a))_{a\in l,\ c(a)=k}$ a permutation of $(f(a))_{a\in l}$. -/)]
theorem perm_flatMap_filter {α κ β : Type*} [DecidableEq κ] (ks : List κ) (l : List α)
    (c : α → κ) (f : α → β) (hks : ks.Nodup) (hl : l.Nodup) (hc : ∀ a ∈ l, c a ∈ ks) :
    (ks.flatMap fun k => (l.filter fun a => c a = k).map f).Perm (l.map f) := by
  have h : (ks.flatMap fun k => l.filter fun a => c a = k).Perm l := by
    refine (List.perm_ext_iff_of_nodup
      (List.nodup_flatMap.2 ⟨fun k _ => hl.filter _, ?_⟩) hl).2 fun a => ?_
    · refine List.Pairwise.imp_of_mem (fun {k k'} _ _ hne => ?_) hks
      intro a ha ha'
      have h1 := (List.mem_filter.1 ha).2
      have h2 := (List.mem_filter.1 ha').2
      simp only [decide_eq_true_eq] at h1 h2
      exact hne (h1.symm.trans h2)
    · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨k, -, ha, -⟩
        exact ha
      · intro ha
        exact ⟨c a, hc a ha, ha, rfl⟩
  rw [← List.map_flatMap]
  exact h.map f

end Lists

/-! ### Composition of polynomial bounds -/

@[blueprint "aux:cert-prodsum-polybdd-comp"
  (statement := /-- The composition of two polynomially bounded functions is polynomially
    bounded. -/)]
theorem polyBdd_comp {f g : ℕ → ℕ} (hf : Order.PolyBdd f) (hg : Order.PolyBdd g) :
    Order.PolyBdd fun R => f (g R) := by
  obtain ⟨K₁, h₁⟩ := hf
  obtain ⟨K₂, h₂⟩ := hg
  refine ⟨f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁, fun R hR => ?_⟩
  have hR1 : 1 ≤ R ^ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) := Nat.one_le_pow _ _ hR
  change f (g R) ≤ _
  rcases Nat.eq_zero_or_pos (g R) with h0 | hpos
  · rw [h0]
    calc f 0 ≤ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) * 1 := by omega
      _ ≤ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) * R ^ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) :=
        Nat.mul_le_mul_left _ hR1
  · calc f (g R) ≤ K₁ * g R ^ K₁ := h₁ _ hpos
      _ ≤ K₁ * (K₂ * R ^ K₂) ^ K₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h₂ R hR) _)
      _ = K₁ * K₂ ^ K₁ * R ^ (K₂ * K₁) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) * R ^ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hR (by omega))

/-! ### Choice functions -/

section Pi

variable {V : Type u} {ι : Type*} [DecidableEq ι] {κ : ι → Type*}

/-- The list of the choice functions of a list of factors: all functions `f` with
`f i ∈ Λ i` for the factors `i` of the list, equal to `dflt` elsewhere. -/
@[blueprint "aux:cert-prodsum-pilist"
  (statement := /-- For a list $l$ of indices, lists $\Lambda_i$ and a default family
    $\delta$: the list $\Pi_l\Lambda$ of the \emph{choice functions}, defined by
    $\Pi_{()}\Lambda=(\delta)$ and
    $\Pi_{(i,l)}\Lambda=\bigl(f[i\mapsto\beta]\bigr)_{f\in\Pi_l\Lambda,\ \beta\in\Lambda_i}$
    (for every choice function of the rest, every $\beta\in\Lambda_i$). If $l$ has no
    repetition these are the functions $f$ with $f_i\in\Lambda_i$ for $i\in l$ and
    $f_i=\delta_i$ for $i\notin l$. -/)]
def piList (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) : List ι → List (∀ i, κ i)
  | [] => [dflt]
  | i :: l => (piList Λ dflt l).flatMap fun f => (Λ i).map fun b => Function.update f i b

/-- The terms of the expanded product: one product per choice function. -/
@[blueprint "aux:cert-prodsum-piterms"
  (statement := /-- For expressions $a_{i,\beta}$: the list
    $\bigl(\prod(a_{i,f_i})_{i\in l}\bigr)_{f\in\Pi_l\Lambda}$ of the terms of the expansion
    of $\prod_{i\in l}\sum_{\beta\in\Lambda_i}a_{i,\beta}$. -/)]
def piTerms (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V) (l : List ι) :
    List (Expr V) :=
  (piList Λ dflt l).map fun f => prod (l.map fun i => a i (f i))

@[blueprint "aux:cert-prodsum-mem-pilist"
  (statement := /-- For a list $l$ without repetition: $f\in\Pi_l\Lambda$ if and only if
    $f_i\in\Lambda_i$ for all $i\in l$ and $f_i=\delta_i$ for all $i\notin l$. -/)]
theorem mem_piList (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) {l : List ι} (hl : l.Nodup)
    (f : ∀ i, κ i) :
    f ∈ piList Λ dflt l ↔ (∀ i ∈ l, f i ∈ Λ i) ∧ ∀ i, i ∉ l → f i = dflt i := by
  induction l generalizing f with
  | nil =>
    simp only [piList, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
    · rintro ⟨-, h⟩
      funext i
      exact h i List.not_mem_nil
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    simp only [piList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨g, hg, b, hb, rfl⟩
      obtain ⟨h1, h2⟩ := (ih hl' g).1 hg
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.1 hj with rfl | hj'
        · rw [Function.update_self]
          exact hb
        · have hji : j ≠ i := fun h => hi (h ▸ hj')
          rw [Function.update_of_ne hji]
          exact h1 j hj'
      · have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
        rw [Function.update_of_ne hji]
        exact h2 j fun h => hj (List.mem_cons_of_mem _ h)
    · rintro ⟨h1, h2⟩
      refine ⟨Function.update f i (dflt i), (ih hl' _).2 ⟨fun j hj => ?_, fun j hj => ?_⟩,
        f i, h1 i List.mem_cons_self, ?_⟩
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne hji]
        exact h1 j (List.mem_cons_of_mem _ hj)
      · by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact h2 j fun h => (List.mem_cons.1 h).elim hji hj
      · rw [Function.update_idem, Function.update_eq_self]

@[blueprint "aux:cert-prodsum-nodup-pilist"
  (statement := /-- If $l$ and all $\Lambda_i$, $i\in l$, have no repetition, then
    $\Pi_l\Lambda$ has no repetition. -/)]
theorem nodup_piList (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) {l : List ι} (hl : l.Nodup)
    (hΛ : ∀ i ∈ l, (Λ i).Nodup) : (piList Λ dflt l).Nodup := by
  induction l with
  | nil => simp [piList]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have ihn := ih hl' fun j hj => hΛ j (List.mem_cons_of_mem _ hj)
    simp only [piList]
    refine List.nodup_flatMap.2 ⟨fun g _ => ?_, ?_⟩
    · refine (hΛ i List.mem_cons_self).map_on fun b _ b' _ h => ?_
      have h' := congrFun h i
      rwa [Function.update_self, Function.update_self] at h'
    · refine List.Pairwise.imp_of_mem (fun {g g'} hg hg' hne => ?_) ihn
      intro x hx hx'
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b', -, hb'⟩ := List.mem_map.1 hx'
      refine hne ?_
      funext j
      by_cases hji : j = i
      · subst hji
        rw [((mem_piList Λ dflt hl' g).1 hg).2 j hi, ((mem_piList Λ dflt hl' g').1 hg').2 j hi]
      · have h' := congrFun hb' j
        rwa [Function.update_of_ne hji, Function.update_of_ne hji, eq_comm] at h'

@[blueprint "aux:cert-prodsum-length-pilist-cons"
  (statement := /-- $|\Pi_{(i,l)}\Lambda|=|\Pi_l\Lambda|\cdot|\Lambda_i|$. -/)]
theorem length_piList_cons (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (i : ι) (l : List ι) :
    (piList Λ dflt (i :: l)).length = (piList Λ dflt l).length * (Λ i).length := by
  simp [piList, List.length_flatMap, List.map_const', List.sum_replicate]

@[blueprint "aux:cert-prodsum-length-pilist-pos"
  (statement := /-- If $\Lambda_i\ne()$ for all $i\in l$ then $\Pi_l\Lambda$ is not
    empty. -/)]
theorem length_piList_pos (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) {l : List ι}
    (hne : ∀ i ∈ l, Λ i ≠ []) : 0 < (piList Λ dflt l).length := by
  induction l with
  | nil => simp [piList]
  | cons i l ih =>
    rw [length_piList_cons]
    exact Nat.mul_pos (ih fun j hj => hne j (List.mem_cons_of_mem _ hj))
      (List.length_pos_iff.2 (hne i List.mem_cons_self))

@[blueprint "aux:cert-prodsum-piterms-cons"
  (statement := /-- For $i\notin l$ the terms of the expansion over $(i,l)$ are the products
    $\prod(a_{i,\beta},(a_{j,f_j})_{j\in l})$, $f\in\Pi_l\Lambda$, $\beta\in\Lambda_i$. -/)]
theorem piTerms_cons (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V) {i : ι}
    {l : List ι} (hi : i ∉ l) :
    piTerms Λ dflt a (i :: l) = (piList Λ dflt l).flatMap fun f =>
      (Λ i).map fun b => prod (a i b :: l.map fun j => a j (f j)) := by
  simp only [piTerms, piList, List.map_flatMap, List.map_map]
  congr 1
  funext f
  congr 1
  funext b
  simp only [Function.comp, List.map_cons, Function.update_self]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [Function.update_of_ne hji]

@[blueprint "aux:cert-prodsum-size-piterms-cons"
  (statement := /-- For $i\notin l$, with $q=|\Pi_l\Lambda|$, $m=|\Lambda_i|$: the total size
    of the terms of the expansion over $(i,l)$ is
    $q\sum_{\beta\in\Lambda_i}|a_{i,\beta}|+m\cdot(\text{total size of the terms over }l)$. -/)]
theorem sizeList_piTerms_cons (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V)
    {i : ι} {l : List ι} (hi : i ∉ l) :
    sizeList (piTerms Λ dflt a (i :: l)) =
      (piList Λ dflt l).length * sizeList ((Λ i).map (a i)) +
        (Λ i).length * sizeList (piTerms Λ dflt a l) := by
  rw [piTerms_cons Λ dflt a hi, sizeList_flatMap_prod_cons]
  rfl

@[blueprint "aux:cert-prodsum-size-piterms-mono"
  (statement := /-- \emph{The prefix results are not larger than the result.} For
    $i\notin l$, if $\Lambda_i$ and all $\Lambda_j$, $j\in l$, are nonempty, the total size
    of the terms of the expansion over $l$ and the total size of the $a_{i,\beta}$,
    $\beta\in\Lambda_i$, are at most the total size of the terms of the expansion over
    $(i,l)$. -/)]
theorem sizeList_piTerms_mono (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V)
    {i : ι} {l : List ι} (hi : i ∉ l) (hne : ∀ j ∈ i :: l, Λ j ≠ []) :
    sizeList (piTerms Λ dflt a l) ≤ sizeList (piTerms Λ dflt a (i :: l)) ∧
      sizeList ((Λ i).map (a i)) ≤ sizeList (piTerms Λ dflt a (i :: l)) := by
  have hq := length_piList_pos Λ dflt fun j hj => hne j (List.mem_cons_of_mem _ hj)
  have hm : 0 < (Λ i).length := List.length_pos_iff.2 (hne i List.mem_cons_self)
  rw [sizeList_piTerms_cons Λ dflt a hi]
  have h1 := Nat.le_mul_of_pos_left (sizeList ((Λ i).map (a i))) hq
  have h2 := Nat.le_mul_of_pos_left (sizeList (piTerms Λ dflt a l)) hm
  omega

@[blueprint "aux:cert-prodsum-size-sums-le"
  (statement := /-- \emph{The product of sums is not larger than twice its expansion.} For
    a list $l$ without repetition and nonempty $\Lambda_i$, $i\in l$: the total size of the
    sums $\sum(a_{i,\beta})_{\beta\in\Lambda_i}$, $i\in l$, is at most twice the total size
    of the terms of the expansion (every $a_{i,\beta}$ occurs in a term). -/)]
theorem sizeList_sums_le (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V)
    {l : List ι} (hl : l.Nodup) (hne : ∀ i ∈ l, Λ i ≠ []) :
    sizeList (l.map fun i => sum ((Λ i).map (a i))) ≤ 2 * sizeList (piTerms Λ dflt a l) := by
  induction l with
  | nil => simp [sizeList]
  | cons i l ih =>
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have ih' := ih hl' fun j hj => hne j (List.mem_cons_of_mem _ hj)
    have hq := length_piList_pos Λ dflt fun j hj => hne j (List.mem_cons_of_mem _ hj)
    have hm : 0 < (Λ i).length := List.length_pos_iff.2 (hne i List.mem_cons_self)
    have hA := length_le_sizeList ((Λ i).map (a i))
    rw [List.length_map] at hA
    rw [sizeList_piTerms_cons Λ dflt a hi]
    have h1 := Nat.le_mul_of_pos_left (sizeList ((Λ i).map (a i))) hq
    have h2 := Nat.le_mul_of_pos_left (sizeList (piTerms Λ dflt a l)) hm
    simp only [List.map_cons, sizeList, Expr.size]
    omega

@[blueprint "aux:cert-prodsum-length-lt-size-piterms"
  (statement := /-- If $\Lambda_i\ne()$ for all $i\in l$, the number of factors is less than
    the total size of the terms of the expansion (there is a term, of size at least
    $|l|+1$). -/)]
theorem length_lt_sizeList_piTerms (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i)
    (a : ∀ i, κ i → Expr V) {l : List ι} (hne : ∀ i ∈ l, Λ i ≠ []) :
    l.length < sizeList (piTerms Λ dflt a l) := by
  obtain ⟨f, hf⟩ := List.exists_mem_of_length_pos (length_piList_pos Λ dflt hne)
  have h1 := size_le_sizeList
    (List.mem_map_of_mem (f := fun f => prod (l.map fun i => a i (f i))) hf)
  have h2 := length_le_sizeList (l.map fun i => a i (f i))
  rw [List.length_map] at h2
  simp only [Expr.size] at h1
  unfold piTerms
  omega

@[blueprint "aux:cert-prodsum-size-map-sum"
  (statement := /-- For a list $P$ of $q$ indices and lists $g_f$ of expressions:
    $\sum_{f\in P}|\sum(g_f)|=\sum_{f\in P}|g_f|+q$. -/)]
theorem sizeList_map_sum_eq {β : Type*} (P : List β) (g : β → List (Expr V)) :
    sizeList (P.map fun f => sum (g f)) = sizeList (P.flatMap g) + P.length := by
  induction P with
  | nil => simp [sizeList]
  | cons f P ih =>
    simp only [List.map_cons, sizeList, Expr.size, ih, List.flatMap_cons, sizeList_append,
      List.length_cons]
    omega

end Pi

namespace Derives

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ} {ι : Type*} [DecidableEq ι]
  {κ : ι → Type*}

/-! ### General distributivity -/

/-- General distributivity, by induction over the list of factors, with a budget `W` for the
size of the result. -/
@[blueprint "aux:cert-prodsum-aux"
  (statement := /-- \emph{General distributivity, inductive form.} Let $l$ be a list of $n$
    indices without repetition, $\Lambda_i\ne()$ lists and $a_{i,\beta}$
    ($i\in l$, $\beta\in\Lambda_i$) expressions of operation depth $\le d$, $c\ge d+5$, and
    $W$ at least the total size of the terms of the expansion. Then
    $$\mathsf{Cert}\bigl[c,\ (n+1)\cdot2\cdot10^8\,(W+2)^4\bigr]\vdash\ \Rightarrow
      \prod\Bigl(\sum(a_{i,\beta})_{\beta\in\Lambda_i}\Bigr)_{i\in l}=
      \sum\Bigl(\prod(a_{i,f_i})_{i\in l}\Bigr)_{f\in\Pi_l\Lambda}.$$
    Induction on $l$, unrolled. Step for $(i,l)$, with $S_i=\sum(a_{i,\beta})_\beta$ and
    $p_f=\prod(a_{j,f_j})_{j\in l}$: the recurrence at the front,
    $\prod(S_i,\dots)=S_i\cdot\prod(\dots)$; the induction hypothesis; scalar distributivity
    $S_i\cdot\sum(p_f)_f=\sum(S_i\cdot p_f)_f$; in every entry
    $S_i\cdot p_f=\sum(a_{i,\beta}\cdot p_f)_\beta=\sum(\prod(a_{i,\beta},\dots))_\beta$;
    flattening of the double sum. The prefix results are not larger than the result because
    the $\Lambda_i$ are nonempty. -/)]
theorem prod_sum_aux (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i) (a : ∀ i, κ i → Expr V) {d : ℕ}
    (hc : d + 5 ≤ c) (l : List ι) : l.Nodup → (∀ i ∈ l, Λ i ≠ []) →
      (∀ i ∈ l, ∀ β ∈ Λ i, (a i β).opDepth ≤ d) → ∀ W : ℕ, sizeList (piTerms Λ dflt a l) ≤ W →
      Derives H c ((l.length + 1) * (2 * 10 ^ 8 * (W + 2) ^ 4))
        ([] ⟹ᶜ [.eq (prod (l.map fun i => sum ((Λ i).map (a i))))
          (sum (piTerms Λ dflt a l))]) := by
  induction l with
  | nil =>
    intro _ _ _ W _
    have h := closed_eq₀ (H := H) (c := c) (prod ([] : List (Expr V))) (sum [prod []]) (W := 3)
      (by simp [Expr.size, sizeList]) rfl rfl (fun σ => by simp [eval, evalList])
      (by simp only [opDepth, opDepthList]; omega)
    refine h.mono_cost ?_
    have h1 : 1 ≤ (W + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    simp only [List.length_nil]
    linarith
  | cons i l ih =>
    intro hl hne hd W hW
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have hne' : ∀ j ∈ l, Λ j ≠ [] := fun j hj => hne j (List.mem_cons_of_mem _ hj)
    have hd' : ∀ j ∈ l, ∀ β ∈ Λ j, (a j β).opDepth ≤ d := fun j hj =>
      hd j (List.mem_cons_of_mem _ hj)
    have hdi : ∀ β ∈ Λ i, (a i β).opDepth ≤ d := hd i List.mem_cons_self
    /- sizes -/
    obtain ⟨hBB, hAB⟩ := sizeList_piTerms_mono Λ dflt a hi hne
    have hLs := sizeList_sums_le Λ dflt a hl hne
    have hB'eq := sizeList_piTerms_cons Λ dflt a hi
    have hflat := piTerms_cons Λ dflt a hi
    have hqB : (piList Λ dflt l).length ≤ sizeList (piTerms Λ dflt a l) := by
      have h := length_le_sizeList (piTerms Λ dflt a l)
      have e : (piTerms Λ dflt a l).length = (piList Λ dflt l).length := List.length_map _
      omega
    have hmA := length_le_sizeList ((Λ i).map (a i))
    rw [List.length_map] at hmA
    simp only [List.map_cons, sizeList, Expr.size] at hLs
    have hpf : ∀ f ∈ piList Λ dflt l,
        (prod (l.map fun j => a j (f j))).size ≤ sizeList (piTerms Λ dflt a l) := fun f hf =>
      size_le_sizeList (List.mem_map_of_mem (f := fun f => prod (l.map fun j => a j (f j))) hf)
    have hqA : (piList Λ dflt l).length * sizeList ((Λ i).map (a i)) ≤ W := by omega
    have hmB : (Λ i).length * sizeList (piTerms Λ dflt a l) ≤ W := by omega
    /- operation depths -/
    have dA : opDepthList ((Λ i).map (a i)) ≤ d := opDepthList_map_le _ _ hdi
    have drest : opDepthList (l.map fun j => sum ((Λ j).map (a j))) ≤ d + 1 :=
      opDepthList_map_le _ _ fun j hj => by
        have := opDepthList_map_le (Λ j) (a j) (hd' j hj)
        simp only [opDepth]
        omega
    have dr : ∀ f ∈ piList Λ dflt l, opDepthList (l.map fun j => a j (f j)) ≤ d := fun f hf =>
      opDepthList_map_le _ _ fun j hj =>
        hd' j hj _ (((mem_piList Λ dflt hl' f).1 hf).1 j hj)
    have dP : opDepthList (piTerms Λ dflt a l) ≤ d + 1 :=
      opDepthList_map_le _ _ fun f hf => by
        have := dr f hf
        simp only [opDepth]
        omega
    /- the recurrence at the front, and the induction hypothesis -/
    have g1 := prod_cons₀ (H := H) (c := c) (sum ((Λ i).map (a i)))
      (l.map fun j => sum ((Λ j).map (a j))) (W := 2 * W)
      (by simp only [Expr.size]; omega) (by simp only [opDepth]; omega)
    have ihW := ih hl' hne' hd' W (by omega)
    have g2 := congr_mul_add (eq_refl₀ (H := H) (c := c) (sum ((Λ i).map (a i))) (W := 2 * W)
      (by simp only [Expr.size]; omega) (by simp only [opDepth]; omega)) ihW (W := 8 * W + 8)
      (by simp only [Expr.size]; omega) (by simp only [opDepth]; omega)
    /- scalar distributivity over the terms of the rest -/
    have m1 : Derives H c (5002 * (2 * W + 1) * (2 * W + 2) ^ 2)
        ([] ⟹ᶜ [.eq (mul (sum ((Λ i).map (a i))) (sum (piTerms Λ dflt a l)))
        (sum ((piList Λ dflt l).map fun f =>
          mul (sum ((Λ i).map (a i))) (prod (l.map fun j => a j (f j)))))]) := by
      have h := mul_sum₀ (H := H) (c := c) (sum ((Λ i).map (a i))) (piTerms Λ dflt a l)
        (W := 2 * W) (by simp only [Expr.size]; omega) (by omega)
        (by simp only [opDepth]; omega)
      rw [piTerms, List.map_map] at h
      exact h
    /- every entry -/
    have m3 := congr_sum_sz (H := H) (c := c) (piList Λ dflt l)
      (fun f => mul (sum ((Λ i).map (a i))) (prod (l.map fun j => a j (f j))))
      (fun f => sum ((Λ i).map fun b => prod (a i b :: l.map fun j => a j (f j))))
      (n := W) (W := 6 * W) (by omega)
      (by
        have h1 : sizeList ((piList Λ dflt l).map fun f =>
            mul (sum ((Λ i).map (a i))) (prod (l.map fun j => a j (f j)))) =
              sizeList ((piList Λ dflt l).map fun _ => sum ((Λ i).map (a i))) +
                sizeList (piTerms Λ dflt a l) + (piList Λ dflt l).length :=
          Lists.sizeList_map_op .times (piList Λ dflt l)
            (fun _ => sum ((Λ i).map (a i))) (fun f => prod (l.map fun j => a j (f j)))
        have h2 := Lists.sizeList_map_const (piList Λ dflt l) (sum ((Λ i).map (a i)))
        have h3 := sizeList_map_sum_eq (piList Λ dflt l)
          (fun f => (Λ i).map fun b => prod (a i b :: l.map fun j => a j (f j)))
        rw [← hflat] at h3
        simp only [Expr.size, Nat.mul_add, Nat.mul_one] at h2
        omega)
      (fun f hf => by
        have hp := hpf f hf
        have hrf : sizeList (l.map fun j => a j (f j)) + 1 ≤ sizeList (piTerms Λ dflt a l) := by
          simpa only [Expr.size] using hp
        have n1 := sum_mul₀ (H := H) (c := c) ((Λ i).map (a i))
          (prod (l.map fun j => a j (f j))) (W := W) (by omega) (by omega)
          (by have := dr f hf; simp only [opDepth]; omega)
        rw [List.map_map] at n1
        have hmp : (Λ i).length * (prod (l.map fun j => a j (f j))).size ≤ W :=
          (Nat.mul_le_mul_left _ hp).trans hmB
        have n3 := congr_sum_sz (H := H) (c := c) (Λ i)
          (fun b => mul (a i b) (prod (l.map fun j => a j (f j))))
          (fun b => prod (a i b :: l.map fun j => a j (f j))) (n := W) (W := 5 * W) (by omega)
          (by
            have h1 := Lists.sizeList_map_op .times (Λ i) (a i)
              (fun _ => prod (l.map fun j => a j (f j)))
            have h2 := Lists.sizeList_map_const (Λ i) (prod (l.map fun j => a j (f j)))
            have h3 := sizeList_map_prod_cons (Λ i) (a i) (l.map fun j => a j (f j))
            simp only [Lists.Kind.op, Expr.size, Nat.mul_add, Nat.mul_one] at h1 h2 h3 hmp
            omega)
          (fun b hb => (prod_cons₀ (H := H) (c := c) (a i b) (l.map fun j => a j (f j))
            (W := 2 * W) (by
              have := size_le_sizeList (List.mem_map_of_mem (f := a i) hb)
              omega)
            (by have := dr f hf; have := hdi b hb; omega)).eq_symm₀)
          (by
            have h1 : opDepthList ((Λ i).map fun b =>
                mul (a i b) (prod (l.map fun j => a j (f j)))) ≤ d + 2 :=
              opDepthList_map_le _ _ fun b hb => by
                have := dr f hf
                have := hdi b hb
                simp only [opDepth]
                omega
            have h2 : opDepthList ((Λ i).map fun b =>
                prod (a i b :: l.map fun j => a j (f j))) ≤ d + 2 :=
              opDepthList_map_le _ _ fun b hb => by
                have := dr f hf
                have := hdi b hb
                simp only [opDepth, opDepthList]
                omega
            omega)
        exact n1.eq_trans₀ n3)
      (by
        have h1 : opDepthList ((piList Λ dflt l).map fun f =>
            mul (sum ((Λ i).map (a i))) (prod (l.map fun j => a j (f j)))) ≤ d + 2 :=
          opDepthList_map_le _ _ fun f hf => by
            have := dr f hf
            simp only [opDepth]
            omega
        have h2 : opDepthList ((piList Λ dflt l).map fun f =>
            sum ((Λ i).map fun b => prod (a i b :: l.map fun j => a j (f j)))) ≤ d + 2 :=
          opDepthList_map_le _ _ fun f hf => by
            have h3 : opDepthList ((Λ i).map fun b =>
                prod (a i b :: l.map fun j => a j (f j))) ≤ d + 1 :=
              opDepthList_map_le _ _ fun b hb => by
                have := dr f hf
                have := hdi b hb
                simp only [opDepth, opDepthList]
                omega
            simp only [opDepth]
            omega
        omega)
    /- flattening -/
    have m4 := sum_flatMap₀ (H := H) (c := c) (piList Λ dflt l)
      (fun f => (Λ i).map fun b => prod (a i b :: l.map fun j => a j (f j))) (W := 2 * W)
      (by rw [← hflat]; omega)
      (by
        have h3 : opDepthList ((piList Λ dflt l).flatMap fun f => (Λ i).map fun b =>
            prod (a i b :: l.map fun j => a j (f j))) ≤ d + 1 :=
          opDepthList_flatMap_le _ _ fun f hf e he => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
            have := dr f hf
            have := hdi b hb
            simp only [opDepth, opDepthList]
            omega
        omega)
    have g3 := (m1.eq_trans₀ m3).eq_trans₀ m4
    rw [← hflat] at g3
    have e12 := eq_trans_add g1 g2 (W := 8 * W + 8) (by simp only [Expr.size, sizeList]; omega)
    have e13 := eq_trans_add e12 g3 (W := 8 * W + 8)
      (by simp only [Expr.size, sizeList]; omega)
    refine e13.mono_cost ?_
    simp only [List.length_cons]
    linarith [Nat.zero_le (W ^ 2), Nat.zero_le (W ^ 3), Nat.zero_le (W ^ 4)]

/-- **General distributivity**: the product of sums over nonempty index lists is the sum over
the choice functions of the products. -/
@[blueprint "aux:cert-prodsum-prod-sum"
  (statement := /-- \textbf{General distributivity} (the derived rule \texttt{prod\_sum}). Let
    $l$ be a list of $n$ indices without repetition, $\Lambda_i\ne()$ lists and $a_{i,\beta}$
    ($i\in l$, $\beta\in\Lambda_i$) expressions of operation depth $\le d$, and $c\ge d+5$.
    Let $N$ be the total size of the terms of the right side below. Then
    $$\mathsf{Cert}\bigl[c,\ 2\cdot10^8\,(n+1)\,(N+2)^4\bigr]\vdash\ \Rightarrow
      \prod\Bigl(\sum(a_{i,\beta})_{\beta\in\Lambda_i}\Bigr)_{i\in l}=
      \sum\Bigl(\prod(a_{i,f_i})_{i\in l}\Bigr)_{f\in\Pi_l\Lambda}.$$
    The cost is polynomial in the size of the \emph{result}; the two sides have operation
    depth $d+2$, the derivation $d+5$. (Paper, proof of Lemma \texttt{lem:orb}:
    ``Multiplying these identities and expanding the product \dots''.) -/)]
theorem prod_sum (l : List ι) (hl : l.Nodup) (Λ : ∀ i, List (κ i)) (dflt : ∀ i, κ i)
    (a : ∀ i, κ i → Expr V) {d : ℕ} (hne : ∀ i ∈ l, Λ i ≠ [])
    (hd : ∀ i ∈ l, ∀ β ∈ Λ i, (a i β).opDepth ≤ d) (hc : d + 5 ≤ c) :
    Derives H c (2 * 10 ^ 8 * (l.length + 1) * (sizeList (piTerms Λ dflt a l) + 2) ^ 4)
      ([] ⟹ᶜ [.eq (prod (l.map fun i => sum ((Λ i).map (a i))))
        (sum (piTerms Λ dflt a l))]) :=
  (prod_sum_aux Λ dflt a hc l hl hne hd _ le_rfl).mono_cost (Nat.le_of_eq (by ring))

end Derives

/-! ### The form for a finite type of factors -/

section PiFinset

open _root_.TC0SubExp.Certified

variable {V : Type u} {ι : Type*} [Fintype ι] [FinEnum ι] [DecidableEq ι] {κ : ι → Type*}

@[blueprint "aux:cert-prodsum-pilist-perm-enum"
  (statement := /-- For a finite type $\iota$ of indices and finite sets $t_i$: the list of
    the choice functions of the enumeration of $\iota$ with the lists of the elements of the
    $t_i$ is a permutation of the enumeration of $\prod_it_i$
    (\texttt{Fintype.piFinset}). -/)]
theorem piList_perm_enum (t : ∀ i, Finset (κ i)) [FinEnum ↥(Fintype.piFinset t)] (dflt : ∀ i, κ i) :
    (piList (fun i => (t i).toList) dflt (enum ι)).Perm
      ((enum ↥(Fintype.piFinset t)).map Subtype.val) := by
  refine (List.perm_ext_iff_of_nodup
    (nodup_piList _ _ (nodup_enum ι) fun i _ => (t i).nodup_toList)
    ((nodup_enum _).map Subtype.val_injective)).2 fun f => ?_
  rw [mem_piList _ _ (nodup_enum ι)]
  constructor
  · rintro ⟨h, -⟩
    exact List.mem_map.2 ⟨⟨f, Fintype.mem_piFinset.2 fun i =>
      Finset.mem_toList.1 (h i (mem_enum i))⟩, mem_enum _, rfl⟩
  · intro hf
    obtain ⟨⟨g, hg⟩, -, rfl⟩ := List.mem_map.1 hf
    exact ⟨fun i _ => Finset.mem_toList.2 (Fintype.mem_piFinset.1 hg i),
      fun i hi => absurd (mem_enum i) hi⟩

@[blueprint "aux:cert-prodsum-piterms-perm-enum"
  (statement := /-- For a finite type $\iota$ of indices: the list of the terms of the
    expansion is a permutation of the list
    $\bigl(\prod(a_{i,f_i})_{i\in\iota}\bigr)_{f\in\prod_it_i}$ indexed by the enumeration of
    $\prod_it_i$. -/)]
theorem piTerms_perm_enum (t : ∀ i, Finset (κ i)) [FinEnum ↥(Fintype.piFinset t)] (dflt : ∀ i, κ i)
    (a : ∀ i, κ i → Expr V) :
    (piTerms (fun i => (t i).toList) dflt a (enum ι)).Perm
      ((enum ↥(Fintype.piFinset t)).map fun f => prod ((enum ι).map fun i => a i (f.1 i))) := by
  have h := (piList_perm_enum t dflt).map fun f => prod ((enum ι).map fun i => a i (f i))
  rwa [List.map_map] at h

@[blueprint "aux:cert-prodsum-size-sums-le-pifinset"
  (statement := /-- For a finite type $\iota$ of indices and nonempty finite sets $t_i$: the
    total size of the sums $\sum(a_{i,\beta})_{\beta\in t_i}$, $i\in\iota$, is at most twice
    the total size of the products $\prod(a_{i,f_i})_{i\in\iota}$, $f\in\prod_it_i$; and the
    number of indices is less than this total size. -/)]
theorem sizeList_sums_le_piFinset (t : ∀ i, Finset (κ i)) [FinEnum ↥(Fintype.piFinset t)]
    (a : ∀ i, κ i → Expr V)
    (hne : ∀ i, (t i).Nonempty) :
    sizeList ((enum ι).map fun i => sum ((t i).toList.map (a i))) ≤
        2 * sizeList ((enum ↥(Fintype.piFinset t)).map fun f =>
          prod ((enum ι).map fun i => a i (f.1 i))) ∧
      (enum ι).length < sizeList ((enum ↥(Fintype.piFinset t)).map fun f =>
          prod ((enum ι).map fun i => a i (f.1 i))) := by
  have hne' : ∀ i ∈ enum ι, (t i).toList ≠ [] := fun i _ h =>
    (hne i).ne_empty (Finset.toList_eq_nil.1 h)
  rw [← Lists.sizeList_perm (piTerms_perm_enum t (fun i => (hne i).choose) a)]
  exact ⟨sizeList_sums_le _ _ a (nodup_enum ι) hne', length_lt_sizeList_piTerms _ _ a hne'⟩

end PiFinset

namespace Derives

open _root_.TC0SubExp.Certified

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ} {ι : Type*} [Fintype ι] [FinEnum ι]
    [DecidableEq ι]
  {κ : ι → Type*}

/-- **General distributivity over a finite type of factors**: the product over the factors
of the sums over nonempty finite sets is the sum over `Fintype.piFinset` of the products. -/
@[blueprint "aux:cert-prodsum-prod-sum-pifinset"
  (statement := /-- \textbf{General distributivity, finite-type form.} Let $\iota$ be a
    finite type, $t_i$ nonempty finite sets and $a_{i,\beta}$ ($\beta\in t_i$) expressions of
    operation depth $\le d$, $c\ge d+5$, and $W$ at least the total size of the terms of the
    right side below. Then
    $$\mathsf{Cert}\bigl[c,\ 3\cdot10^9\,(W+2)^5\bigr]\vdash\ \Rightarrow
      \prod\Bigl(\sum(a_{i,\beta})_{\beta\in t_i}\Bigr)_{i\in\iota}=
      \sum\Bigl(\prod(a_{i,f_i})_{i\in\iota}\Bigr)_{f\in\prod_it_i},$$
    with $\iota$ and $\prod_it_i$ in their enumerations and $t_i$ as the list of its
    elements: the inductive form, and a reindexing of the sum. This is the shape of
    $\prod_\omega\sum_{\beta\in\Lambda_\omega}=\sum_{\lambda\in\Lambda}\prod_\omega$ in Lemma
    \texttt{lem:orb} and of the expansion over the records in Lemma
    \texttt{lem:terminal}. -/)]
theorem prod_sum_piFinset (t : ∀ i, Finset (κ i)) [FinEnum ↥(Fintype.piFinset t)]
    (a : ∀ i, κ i → Expr V)
    (hne : ∀ i, (t i).Nonempty) {d : ℕ} (hd : ∀ i, ∀ β ∈ t i, (a i β).opDepth ≤ d)
    (hc : d + 5 ≤ c) {W : ℕ}
    (hW : sizeList ((enum ↥(Fintype.piFinset t)).map fun f =>
      prod ((enum ι).map fun i => a i (f.1 i))) ≤ W) :
    Derives H c (3 * 10 ^ 9 * (W + 2) ^ 5)
      ([] ⟹ᶜ [.eq (prod ((enum ι).map fun i => sum ((t i).toList.map (a i))))
        (sum ((enum ↥(Fintype.piFinset t)).map fun f =>
          prod ((enum ι).map fun i => a i (f.1 i))))]) := by
  have hne' : ∀ i ∈ enum ι, (t i).toList ≠ [] := fun i _ h =>
    (hne i).ne_empty (Finset.toList_eq_nil.1 h)
  have hd' : ∀ i ∈ enum ι, ∀ β ∈ (t i).toList, (a i β).opDepth ≤ d := fun i _ β hβ =>
    hd i β (Finset.mem_toList.1 hβ)
  have hperm := piTerms_perm_enum t (fun i => (hne i).choose) a
  have hsz := Lists.sizeList_perm hperm
  have hlen := length_lt_sizeList_piTerms (fun i => (t i).toList) (fun i => (hne i).choose) a
    hne'
  have hdep : opDepthList (piTerms (fun i => (t i).toList) (fun i => (hne i).choose) a
      (enum ι)) ≤ d + 1 := by
    rw [Lists.opDepthList_perm hperm]
    refine opDepthList_map_le _ _ fun f _ => ?_
    have : opDepthList ((enum ι).map fun i => a i (f.1 i)) ≤ d :=
      opDepthList_map_le _ _ fun i _ => hd i _ (Fintype.mem_piFinset.1 f.2 i)
    simp only [opDepth]
    omega
  have core := prod_sum (H := H) (c := c) (enum ι) (nodup_enum ι) (fun i => (t i).toList)
    (fun i => (hne i).choose) a hne' hd' hc
  have perm := sum_perm₀ (H := H) (c := c) hperm (W := W) (by omega) (by omega)
  refine (core.eq_trans₀ perm).mono_cost ?_
  rw [hsz]
  obtain ⟨n, hn⟩ : ∃ n, n = (enum ι).length := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = sizeList ((enum ↥(Fintype.piFinset t)).map fun f =>
      prod ((enum ι).map fun i => a i (f.1 i))) := ⟨_, rfl⟩
  rw [← hn, ← hB]
  rw [hsz, ← hn, ← hB] at hlen
  rw [← hB] at hW
  have h1 : (n + 1) * (B + 2) ^ 4 ≤ (W + 2) ^ 5 :=
    calc (n + 1) * (B + 2) ^ 4 ≤ (W + 2) * (W + 2) ^ 4 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = (W + 2) ^ 5 := by ring
  have h2 : (W + 1) ^ 2 * (W + 4) ≤ (W + 2) ^ 5 :=
    calc (W + 1) ^ 2 * (W + 4) ≤ (W + 2) ^ 2 * ((W + 2) ^ 2 * (W + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by nlinarith)
      _ = (W + 2) ^ 5 := by ring
  have e1 : 2 * 10 ^ 8 * (n + 1) * (B + 2) ^ 4 = 2 * 10 ^ 8 * ((n + 1) * (B + 2) ^ 4) := by
    ring
  have e2 : 600 * (W + 1) ^ 2 * (W + 4) = 600 * ((W + 1) ^ 2 * (W + 4)) := by ring
  rw [e1, e2]
  omega

end Derives

end Cert

end TC0SubExp
