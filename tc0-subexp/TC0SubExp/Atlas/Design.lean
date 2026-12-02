import TC0SubExp.Atlas.Rounding
import TC0SubExp.Atlas.Fibers

/-!
# Atlas: the deterministic atlas design (companion Theorem 6.2)

For a bipartite multigraph of maximum degree at most `Δ` with `M` edges, a partition of the
edges into strata `ty : E → Ty` (`T = |Ty|` strata; `Ty = Unit` is the unstratified case) and
`K = 2 ^ Q` words, there is a labelling of the vertices by words such that

* `|m⁽ᵗ⁾_{ab} - |E_t| / K²| ≤ 4 Δ (1 - 1 / K²)` for every stratum load;
* `|r_a - M / K| ≤ 4 Δ (1 - 1 / K)` and `|c_b - M / K| ≤ 4 Δ (1 - 1 / K)` for the endpoint
  masses;
* `m⁽ᵗ⁾_{ab} ≤ ⌊|E_t| / K²⌋ + 4 Δ` (a statement in `ℕ`);
* for every signature map on the word set (every word permutation and every bundling of the
  binary coordinates), separate completion of the strata has `N ≤ M + 4 Δ T K²` cells.

These are the explicit constants of the proof: two applications of the weighted rounding lemma
(`exists_coloring`) with column sums at most `2 Δ` give errors at most `2 Δ (2 - 2 / K)` each;
`exists_count_coloring` is one application, for one side of the graph. The constants are
slightly better than those of the digest (`4 Δ (1 + 1 / K)` and `8 Δ (1 + 1 / K) T K²`): the
exact error `d (2 - 2 / K)` of the rounding lemma is used instead of `2 d`, and the padding is
bounded by `K²` times the maximal load instead of twice the maximal deviation.

Main statements: `constant_discrepancy_atlas` (`atlas:thm-6-2`, binary words),
`exists_labelling_typedLoad_le` and `exists_labelling_load_le` (an arbitrary word set with
`2 ^ Q` elements, in particular `[L]^d` with `L` a power of two). The companion's "polynomial
time" and the sentence on the original endpoint mass of a fiber (an immediate consequence of
the bounds on the endpoint masses) are not formalized.
-/

set_option linter.dupNamespace false

namespace TC0SubExp.Atlas

open Finset

/-! ## Counting edges along a map -/

section Count

variable {C Ev R : Type*} [Fintype Ev]

-- HINT: `Finset.sum_card_fiberwise_eq_card_filter (univ.filter p) S f` states
-- `∑ x ∈ S, #{e ∈ univ.filter p | f e = x} = #{e ∈ univ.filter p | f e ∈ S}`; rewrite both
-- sides with `Finset.filter_filter` and `and_comm` (`simp only [Finset.filter_filter,
-- and_comm]` on a copy obtained by `have := ...`, then `exact this`/`convert this using 3`).
@[blueprint "aux:atlas-sum-card-fiber"
  (statement := /-- For a map $f:\mathit{Ev}\to X$, a set $S\subseteq X$ and a property $p$:
    $\sum_{x\in S}\#\{e:\ f(e)=x,\ p(e)\}=\#\{e:\ f(e)\in S,\ p(e)\}$. -/)]
lemma sum_card_fiber {X : Type*} [DecidableEq X] (f : Ev → X) (S : Finset X) (p : Ev → Prop)
    [DecidablePred p] : ∑ x ∈ S, #{e | f e = x ∧ p e} = #{e | f e ∈ S ∧ p e} := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ.filter p) S f
  simp only [Finset.filter_filter] at h
  simpa only [and_comm] using h

-- HINT: `Finset.card_eq_sum_card_fiberwise (f := ty) (s := univ) (t := univ)
-- (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))` is `#univ = ∑ t, #{e ∈ univ | ty e = t}`;
-- use it right to left with `Finset.card_univ`.
@[blueprint "aux:atlas-sum-card-type"
  (statement := /-- The strata partition the edges: $\sum_t|E_t|=M$. -/)]
lemma sum_card_type {Ty : Type*} [Fintype Ty] [DecidableEq Ty] (ty : Ev → Ty) :
    ∑ t, #{e | ty e = t} = Fintype.card Ev := by
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := ty) (s := (Finset.univ : Finset Ev)) (t := (Finset.univ : Finset Ty))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm

variable [DecidableEq C] [DecidableEq R]

@[blueprint "aux:atlas-count-matrix-nonneg"
  (statement := /-- The entries of the count matrix are nonnegative. -/)]
theorem countMatrix_nonneg (f : Ev → C) (cls : Ev → R) (o : Option R) (c : C) :
    0 ≤ countMatrix f cls o c := by
  cases o <;> simp [countMatrix]

-- HINT: `rw [Fintype.sum_option]`, `simp only [countMatrix]`, `← Nat.cast_sum`; then
-- `∑ r, #{e | f e = c ∧ cls e = r} = #{e | f e = c}`, which is
-- `sum_card_fiber cls univ (fun e => f e = c)` after `and_comm` and `Finset.mem_univ`;
-- finish with `two_mul`.
@[blueprint "aux:atlas-count-matrix-col-sum"
  (statement := /-- The column of a vertex $c$ in the count matrix has sum
    $2\deg(c)$: the total row counts every edge at $c$ once, and so do the class rows
    together. -/)]
lemma countMatrix_col_sum [Fintype R] (f : Ev → C) (cls : Ev → R) (c : C) :
    ∑ o, countMatrix f cls o c = 2 * ((#{e | f e = c} : ℕ) : ℚ) := by
  rw [Fintype.sum_option]
  simp only [countMatrix]
  rw [← Nat.cast_sum]
  have h : ∑ r, #{e | f e = c ∧ cls e = r} = #{e | f e = c} := by
    have h1 := sum_card_fiber cls univ (fun e => f e = c)
    simp only [Finset.mem_univ, true_and] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun r _ =>
      congrArg Finset.card (Finset.filter_congr fun e _ => and_comm)
  rw [h]
  ring

-- HINT: `simp only [countMatrix]`, `rw [← Nat.cast_sum]`, `congr 1`; then
-- `sum_card_fiber f (univ.filter fun c => χ c = k) (fun e => cls e = r)` gives
-- `#{e | f e ∈ univ.filter _ ∧ cls e = r}`; identify the filters with `Finset.filter_congr`,
-- `Finset.mem_filter`, `Finset.mem_univ`, `true_and`, `and_comm`.
@[blueprint "aux:atlas-count-matrix-class"
  (statement := /-- The load of a colour $k$ in the row of a class $r$ of the count matrix is
    the number of edges of class $r$ whose endpoint has colour $k$. -/)]
lemma countMatrix_some_filter_sum [Fintype C] {X : Type*} [DecidableEq X] (f : Ev → C)
    (cls : Ev → R) (χ : C → X) (k : X) (r : R) :
    ∑ c with χ c = k, countMatrix f cls (some r) c
      = ((#{e | cls e = r ∧ χ (f e) = k} : ℕ) : ℚ) := by
  simp only [countMatrix]
  rw [← Nat.cast_sum]
  congr 1
  have h := sum_card_fiber f (univ.filter fun c => χ c = k) (fun e => cls e = r)
  simp only [Finset.mem_univ, Finset.mem_filter, true_and] at h
  rw [h]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1⟩

-- HINT: `simp only [countMatrix]`, `rw [← Nat.cast_sum]`, `congr 1`; then
-- `sum_card_fiber f univ (fun e => cls e = r)` and `simp` (`Finset.mem_univ`, `true_and`).
@[blueprint "aux:atlas-count-matrix-row"
  (statement := /-- The sum of the row of a class $r$ of the count matrix is the number of
    edges of class $r$. -/)]
lemma countMatrix_some_sum [Fintype C] (f : Ev → C) (cls : Ev → R) (r : R) :
    ∑ c, countMatrix f cls (some r) c = ((#{e | cls e = r} : ℕ) : ℚ) := by
  simp only [countMatrix]
  rw [← Nat.cast_sum]
  congr 1
  rw [sum_card_fiber f univ (fun e => cls e = r)]
  simp

-- HINT: `simp only [countMatrix]`, `rw [← Nat.cast_sum]`, `congr 1`; then
-- `Finset.sum_card_fiberwise_eq_card_filter univ (univ.filter fun c => χ c = k) f` and
-- `simp` (`Finset.mem_filter`, `Finset.mem_univ`, `true_and`).
@[blueprint "aux:atlas-count-matrix-total-class"
  (statement := /-- The load of a colour $k$ in the total row of the count matrix is the
    number of edges whose endpoint has colour $k$. -/)]
lemma countMatrix_none_filter_sum [Fintype C] {X : Type*} [DecidableEq X] (f : Ev → C)
    (cls : Ev → R) (χ : C → X) (k : X) :
    ∑ c with χ c = k, countMatrix f cls none c = ((#{e | χ (f e) = k} : ℕ) : ℚ) := by
  simp only [countMatrix]
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter univ (univ.filter fun c => χ c = k) f]
  simp

-- HINT: `simp only [countMatrix]`, `rw [← Nat.cast_sum]`, `congr 1`; then
-- `(Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
-- (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm` and `Finset.card_univ`.
@[blueprint "aux:atlas-count-matrix-total-row"
  (statement := /-- The sum of the total row of the count matrix is the number of edges. -/)]
lemma countMatrix_none_sum [Fintype C] (f : Ev → C) (cls : Ev → R) :
    ∑ c, countMatrix f cls none c = (Fintype.card Ev : ℚ) := by
  simp only [countMatrix]
  rw [← Nat.cast_sum]
  congr 1
  exact (Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm.trans (by simp)

@[blueprint "aux:atlas-count-coloring"
  (statement := /-- \textbf{One side of the design.} Let $f:\mathit{Ev}\to C$ map every edge
    to an endpoint, with at most $\Delta$ edges at every vertex of $C$, and let
    $\mathrm{cls}:\mathit{Ev}\to R$ classify the edges. For every $Q$ there is a colouring
    $\chi:C\to\{0,1\}^Q$ such that for every class $r$ and every colour $k$
    $$\Big|\#\{e:\ \mathrm{cls}(e)=r,\ \chi(f(e))=k\}-\frac{\#\{e:\ \mathrm{cls}(e)=r\}}{2^Q}
      \Big|\le2\Delta\Big(2-\frac2{2^Q}\Big),\qquad
      \Big|\#\{e:\ \chi(f(e))=k\}-\frac{|\mathit{Ev}|}{2^Q}\Big|\le
      2\Delta\Big(2-\frac2{2^Q}\Big).$$ -/)]
theorem exists_count_coloring [Finite C] [Finite R] (f : Ev → C) (cls : Ev → R) (Δ : ℕ)
    (hdeg : ∀ c, #{e | f e = c} ≤ Δ) (Q : ℕ) :
    ∃ χ : C → (Fin Q → Bool),
      (∀ r k, |((#{e | cls e = r ∧ χ (f e) = k} : ℕ) : ℚ)
          - ((#{e | cls e = r} : ℕ) : ℚ) / 2 ^ Q| ≤ 2 * Δ * (2 - 2 / 2 ^ Q)) ∧
      ∀ k, |((#{e | χ (f e) = k} : ℕ) : ℚ) - (Fintype.card Ev : ℚ) / 2 ^ Q|
          ≤ 2 * Δ * (2 - 2 / 2 ^ Q) := by
  have := Fintype.ofFinite C
  have := Fintype.ofFinite R
  /- Step 1: the count matrix (one row per class and a total row) has column sums
  `2 deg ≤ 2 Δ`. -/
  have hd : ∀ c, ∑ o, countMatrix f cls o c ≤ 2 * (Δ : ℚ) := fun c => by
    rw [countMatrix_col_sum]
    have h : ((#{e | f e = c} : ℕ) : ℚ) ≤ Δ := by exact_mod_cast hdeg c
    linarith
  /- Step 2: the weighted rounding lemma with `2 ^ Q` colours. -/
  obtain ⟨χ, hχ⟩ := exists_coloring (countMatrix f cls) (countMatrix_nonneg f cls) (2 * Δ)
    (by positivity) hd Q
  /- Step 3: read the rows of the classes and the total row. -/
  refine ⟨χ, fun r k => ?_, fun k => ?_⟩
  · have h := hχ (some r) k
    rwa [countMatrix_some_filter_sum, countMatrix_some_sum] at h
  · have h := hχ none k
    rwa [countMatrix_none_filter_sum, countMatrix_none_sum] at h

end Count

/-! ## Arithmetic of the two rounds -/

-- HINT: `m - e / K ^ 2 = (m - r / K) + (r - e / K) / K` (`field_simp`, `ring`); by
-- `abs_add_le`, `abs_div`, `abs_of_pos hK` and `div_le_div_of_nonneg_right` the left side is at
-- most `δ + δ / K` with `δ = 2 * D * (2 - 2 / K)`, and
-- `δ + δ / K = 4 * D * (1 - 1 / K ^ 2)` (`field_simp`, `ring`).
@[blueprint "aux:atlas-two-rounds"
  (statement := /-- If $K>0$, $|m-r/K|\le\delta$ and $|r-e/K|\le\delta$ with
    $\delta=2D(2-2/K)$, then $|m-e/K^2|\le\delta(1+1/K)=4D(1-1/K^2)$. -/)]
lemma abs_sub_le_two_rounds (m r e D K : ℚ) (hK : 0 < K)
    (h1 : |m - r / K| ≤ 2 * D * (2 - 2 / K)) (h2 : |r - e / K| ≤ 2 * D * (2 - 2 / K)) :
    |m - e / K ^ 2| ≤ 4 * D * (1 - 1 / K ^ 2) := by
  have hKne : K ≠ 0 := ne_of_gt hK
  have hK2 : (0:ℚ) < K ^ 2 := by positivity
  have hsplit : m - e / K ^ 2 = (m - r / K) + (r - e / K) / K := by
    field_simp
    ring
  rw [hsplit]
  have h3 : |(r - e / K) / K| ≤ 2 * D * (2 - 2 / K) / K := by
    rw [abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right h2 hK.le
  calc |(m - r / K) + (r - e / K) / K|
      ≤ |m - r / K| + |(r - e / K) / K| := abs_add_le _ _
    _ ≤ 2 * D * (2 - 2 / K) + 2 * D * (2 - 2 / K) / K := add_le_add h1 h3
    _ = 4 * D * (1 - 1 / K ^ 2) := by
        field_simp
        ring

-- HINT: from `(abs_le.mp h).2`: `(m : ℚ) ≤ M / K ^ 2 + 4 * Δ * (1 - 1 / K ^ 2)`. Multiply by
-- `(K : ℚ) ^ 2 > 0` (`div_add' `/`le_div_iff₀`, or `field_simp` at the hypothesis) to get
-- `(m : ℚ) * K ^ 2 ≤ M + 4 * Δ * K ^ 2 - 4 * Δ ≤ M + 4 * Δ * K ^ 2`, then `exact_mod_cast`.
@[blueprint "aux:atlas-load-nat-mul"
  (statement := /-- For natural numbers $m,M,\Delta$ and $K>0$: if
    $|m-M/K^2|\le4\Delta(1-1/K^2)$ then $mK^2\le M+4\Delta K^2$. -/)]
lemma nat_mul_le_of_abs_sub_le (m M Δ K : ℕ) (hK : 0 < K)
    (h : |(m : ℚ) - (M : ℚ) / (K : ℚ) ^ 2| ≤ 4 * Δ * (1 - 1 / (K : ℚ) ^ 2)) :
    m * K ^ 2 ≤ M + 4 * Δ * K ^ 2 := by
  have hKq : (0 : ℚ) < (K : ℚ) ^ 2 := by positivity
  have hle := (abs_le.mp h).2
  have h1 : (m : ℚ) * (K : ℚ) ^ 2 ≤ (M : ℚ) + 4 * Δ * (K : ℚ) ^ 2 := by
    have h2 : (m : ℚ) ≤ (M : ℚ) / (K : ℚ) ^ 2 + 4 * Δ * (1 - 1 / (K : ℚ) ^ 2) := by
      linarith
    have h3 : (m : ℚ) * (K : ℚ) ^ 2
        ≤ ((M : ℚ) / (K : ℚ) ^ 2 + 4 * Δ * (1 - 1 / (K : ℚ) ^ 2)) * (K : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right h2 hKq.le
    have h4 : ((M : ℚ) / (K : ℚ) ^ 2 + 4 * Δ * (1 - 1 / (K : ℚ) ^ 2)) * (K : ℚ) ^ 2
        = (M : ℚ) + 4 * Δ * (K : ℚ) ^ 2 - 4 * Δ := by
      field_simp
      ring
    rw [h4] at h3
    linarith
  have h5 : ((m * K ^ 2 : ℕ) : ℚ) ≤ ((M + 4 * Δ * K ^ 2 : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h5

-- HINT: `rw [← Nat.add_mul_div_right M c (by positivity : 0 < K ^ 2)]` and
-- `(Nat.le_div_iff_mul_le (by positivity : 0 < K ^ 2)).mpr h`.
@[blueprint "aux:atlas-load-nat-div"
  (statement := /-- For natural numbers with $K>0$: if $mK^2\le M+cK^2$ then
    $m\le\lfloor M/K^2\rfloor+c$. -/)]
lemma nat_le_div_add (m M c K : ℕ) (hK : 0 < K) (h : m * K ^ 2 ≤ M + c * K ^ 2) :
    m ≤ M / K ^ 2 + c := by
  rw [← Nat.add_mul_div_right M c (by positivity : 0 < K ^ 2)]
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < K ^ 2)).mpr h

@[blueprint "aux:atlas-card-binary-word"
  (statement := /-- There are $2^Q$ binary words of length $Q$. -/)]
theorem card_binary_word (Q : ℕ) : Fintype.card (Fin Q → Bool) = 2 ^ Q := by
  simp

@[blueprint "aux:atlas-typed-padding"
  (statement := /-- Let $W$ be a set of $K$ words and let the multiplicities of the strata
    satisfy $m^{(t)}_{ab}\le\lfloor n_t/K^2\rfloor+c$. Then for every signature map, separate
    completion of the $T$ strata has
    $\sum_t\sum_{a,b}\widehat m^{(t)}_{\mathrm{sg}(a,b)}\le\sum_tn_t+cTK^2$ cells. -/)]
theorem typed_padding_le {W S Ty : Type*} [Fintype W] [DecidableEq S] [Fintype Ty]
    (sg : W → W → S) (m : Ty → W → W → ℕ) (n : Ty → ℕ) (c : ℕ)
    (hm : ∀ t a b, m t a b ≤ n t / Fintype.card W ^ 2 + c) :
    ∑ t, ∑ a, ∑ b, sigMax sg (m t) (sg a b)
      ≤ ∑ t, n t + c * Fintype.card Ty * Fintype.card W ^ 2 := by
  calc ∑ t, ∑ a, ∑ b, sigMax sg (m t) (sg a b)
      ≤ ∑ t, (n t + c * Fintype.card W ^ 2) :=
        Finset.sum_le_sum fun t _ =>
          (sum_sigMax_le sg (m t) _ (hm t)).trans (sq_mul_div_add_le _ _ _)
    _ = ∑ t, n t + c * Fintype.card Ty * Fintype.card W ^ 2 := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

/-! ## The design theorem -/

section Design

variable {U V E : Type*} [Finite U] [Finite V] [Fintype E] [DecidableEq U] [DecidableEq V]

@[blueprint "aux:atlas-balanced-typed"
  (statement := /-- \textbf{Balanced labelling.} For every bipartite multigraph of maximum
    degree at most $\Delta$, every partition $E=\dot\bigcup_tE_t$ and every $Q$ ($K=2^Q$)
    there is a labelling of $U\sqcup V$ by binary words of length $Q$ such that for all
    $t,a,b$
    $$\big|m^{(t)}_{ab}-|E_t|/K^2\big|\le4\Delta(1-1/K^2),\qquad
      |r_a-M/K|\le4\Delta(1-1/K),\qquad|c_b-M/K|\le4\Delta(1-1/K).$$ -/)]
theorem exists_balanced_labelling_typed {Ty : Type*} [Finite Ty] [DecidableEq Ty]
    (G : Bigraph U V E) (ty : E → Ty) (Δ Q : ℕ) (hΔ : G.MaxDegLE Δ) :
    ∃ (ℓU : U → (Fin Q → Bool)) (ℓV : V → (Fin Q → Bool)),
      (∀ t a b, |((typedLoad G ty ℓU ℓV t a b : ℕ) : ℚ)
          - ((#{e | ty e = t} : ℕ) : ℚ) / ((2 : ℚ) ^ Q) ^ 2|
          ≤ 4 * Δ * (1 - 1 / ((2 : ℚ) ^ Q) ^ 2)) ∧
      (∀ a, |((rowMass G ℓU a : ℕ) : ℚ) - (Fintype.card E : ℚ) / 2 ^ Q|
          ≤ 4 * Δ * (1 - 1 / 2 ^ Q)) ∧
      ∀ b, |((colMass G ℓV b : ℕ) : ℚ) - (Fintype.card E : ℚ) / 2 ^ Q|
          ≤ 4 * Δ * (1 - 1 / 2 ^ Q) := by
  /- Step 1 (the `U` side): rows = strata, plus the total row. The number of edges of the
  stratum `t` at `U`-colour `a` is `|E_t| / K` up to `2 Δ (2 - 2 / K)`. -/
  obtain ⟨ℓU, hU1, hU2⟩ := exists_count_coloring G.src ty Δ hΔ.1 Q
  /- Step 2 (the `V` side): rows = pairs (stratum, `U`-colour), plus the total row. -/
  obtain ⟨ℓV, hV1, hV2⟩ :=
    exists_count_coloring G.tgt (fun e => (ty e, ℓU (G.src e))) Δ hΔ.2 Q
  refine ⟨ℓU, ℓV, fun t a b => ?_, fun a => ?_, fun b => ?_⟩
  · /- Step 3: the two errors add up to `2 Δ (2 - 2 / K) (1 + 1 / K) = 4 Δ (1 - 1 / K²)`. -/
    have h1 := hV1 (t, a) b
    have h2 := hU1 t a
    have e1 : #{e | (ty e, ℓU (G.src e)) = (t, a) ∧ ℓV (G.tgt e) = b}
        = typedLoad G ty ℓU ℓV t a b := by
      unfold typedLoad
      refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
      simp [and_assoc]
    have e2 : #{e | (ty e, ℓU (G.src e)) = (t, a)} = #{e | ty e = t ∧ ℓU (G.src e) = a} := by
      refine congrArg Finset.card (Finset.filter_congr fun e _ => ?_)
      simp
    rw [e1, e2] at h1
    exact abs_sub_le_two_rounds _ _ _ Δ (2 ^ Q) (by positivity) h1 h2
  · have h := hU2 a
    have e : (2 : ℚ) * Δ * (2 - 2 / 2 ^ Q) = 4 * Δ * (1 - 1 / 2 ^ Q) := by ring
    rw [e] at h
    exact h
  · have h := hV2 b
    have e : (2 : ℚ) * Δ * (2 - 2 / 2 ^ Q) = 4 * Δ * (1 - 1 / 2 ^ Q) := by ring
    rw [e] at h
    exact h

@[blueprint "atlas:thm-6-2"
  (statement := /-- \textbf{Constant-discrepancy atlas} (companion Theorem 6.2, with the
    constants of the proof). For every bipartite multigraph of maximum degree at most
    $\Delta$ with $M$ edges, every partition $E=\dot\bigcup_{t\in T}E_t$ and every $Q$
    ($K=2^Q$), there is a labelling of $U\sqcup V$ by the $K$ binary words of length $Q$ such
    that for all $t,a,b$
    $$\big|m^{(t)}_{ab}-|E_t|/K^2\big|\le4\Delta(1-1/K^2),\qquad
      |r_a-M/K|\le4\Delta(1-1/K),\qquad|c_b-M/K|\le4\Delta(1-1/K),$$
    $m^{(t)}_{ab}\le\lfloor|E_t|/K^2\rfloor+4\Delta$, and for every signature map on the word
    set (in particular for every word permutation and every coordinate bundling of the binary
    word space) separate completion of the strata has
    $$N=\sum_t\sum_{a,b}\max\{m^{(t)}_{a'b'}:\ \mathrm{sg}(a',b')=\mathrm{sg}(a,b)\}
      \le M+4\Delta|T|K^2$$
    cells. -/)]
theorem constant_discrepancy_atlas {Ty : Type*} [Fintype Ty] [DecidableEq Ty]
    (G : Bigraph U V E) (ty : E → Ty) (Δ Q : ℕ) (hΔ : G.MaxDegLE Δ) :
    ∃ (ℓU : U → (Fin Q → Bool)) (ℓV : V → (Fin Q → Bool)),
      (∀ t a b, |((typedLoad G ty ℓU ℓV t a b : ℕ) : ℚ)
          - ((#{e | ty e = t} : ℕ) : ℚ) / ((2 : ℚ) ^ Q) ^ 2|
          ≤ 4 * Δ * (1 - 1 / ((2 : ℚ) ^ Q) ^ 2)) ∧
      (∀ a, |((rowMass G ℓU a : ℕ) : ℚ) - (Fintype.card E : ℚ) / 2 ^ Q|
          ≤ 4 * Δ * (1 - 1 / 2 ^ Q)) ∧
      (∀ b, |((colMass G ℓV b : ℕ) : ℚ) - (Fintype.card E : ℚ) / 2 ^ Q|
          ≤ 4 * Δ * (1 - 1 / 2 ^ Q)) ∧
      (∀ t a b, typedLoad G ty ℓU ℓV t a b ≤ #{e | ty e = t} / (2 ^ Q) ^ 2 + 4 * Δ) ∧
      ∀ (S : Type) [DecidableEq S] (sg : (Fin Q → Bool) → (Fin Q → Bool) → S),
        ∑ t, ∑ a, ∑ b, sigMax sg (typedLoad G ty ℓU ℓV t) (sg a b)
          ≤ Fintype.card E + 4 * Δ * Fintype.card Ty * (2 ^ Q) ^ 2 := by
  obtain ⟨ℓU, ℓV, h, hr, hc⟩ := exists_balanced_labelling_typed G ty Δ Q hΔ
  /- The loads as natural numbers: `m ≤ ⌊|E_t| / K²⌋ + 4 Δ`. -/
  have hnat : ∀ t a b, typedLoad G ty ℓU ℓV t a b ≤ #{e | ty e = t} / (2 ^ Q) ^ 2 + 4 * Δ :=
    fun t a b => by
      have h' := h t a b
      have h'' : |((typedLoad G ty ℓU ℓV t a b : ℕ) : ℚ)
          - ((#{e | ty e = t} : ℕ) : ℚ) / (((2 ^ Q : ℕ) : ℚ)) ^ 2|
          ≤ 4 * Δ * (1 - 1 / (((2 ^ Q : ℕ) : ℚ)) ^ 2) := by
        push_cast
        exact h'
      exact nat_le_div_add _ _ _ _ (by positivity)
        (nat_mul_le_of_abs_sub_le _ _ Δ (2 ^ Q) (by positivity) h'')
  refine ⟨ℓU, ℓV, h, hr, hc, hnat, fun S _ sg => ?_⟩
  /- The padding: every padded multiplicity is a load, and `∑ t, |E_t| = M`. -/
  have hpad := typed_padding_le sg (typedLoad G ty ℓU ℓV) (fun t => #{e | ty e = t}) (4 * Δ)
    (by simpa [card_binary_word] using hnat)
  rwa [sum_card_type, card_binary_word] at hpad

omit [Finite U] [Finite V] [DecidableEq U] [DecidableEq V] in
@[blueprint "aux:atlas-typed-load-unit"
  (statement := /-- With one stratum the stratum load is the load. -/)]
theorem typedLoad_unit {W : Type*} [DecidableEq W] (G : Bigraph U V E) (ℓU : U → W)
    (ℓV : V → W) (a b : W) :
    typedLoad G (fun _ : E => ()) ℓU ℓV () a b = pairLoad G ℓU ℓV a b := by
  simp [typedLoad, pairLoad]

@[blueprint "atlas:thm-6-2-words"
  (statement := /-- \textbf{Constant-discrepancy atlas, arbitrary word set.} Let $W$ be a set
    of $K=2^Q$ words (for instance $[L]^d$ with $L$ a power of two, identified with the binary
    words by an arbitrary bijection). For every bipartite multigraph of maximum degree at most
    $\Delta$ and every partition $E=\dot\bigcup_tE_t$ there is a labelling of $U\sqcup V$ by
    $W$ with $m^{(t)}_{ab}\le\lfloor|E_t|/K^2\rfloor+4\Delta$ for all $t,a,b$. -/)]
theorem exists_labelling_typedLoad_le {Ty : Type*} [Finite Ty] [DecidableEq Ty]
    (G : Bigraph U V E) (ty : E → Ty) (Δ Q : ℕ) (hΔ : G.MaxDegLE Δ) (W : Type*) [Fintype W]
    [DecidableEq W] (hW : Fintype.card W = 2 ^ Q) :
    ∃ (ℓU : U → W) (ℓV : V → W),
      ∀ t a b, typedLoad G ty ℓU ℓV t a b ≤ #{e | ty e = t} / (2 ^ Q) ^ 2 + 4 * Δ := by
  have := Fintype.ofFinite Ty
  /- Transport the binary labelling along a bijection of `W` with the binary words. -/
  have hcard : Fintype.card W = Fintype.card (Fin Q → Bool) := by
    rw [hW, card_binary_word]
  obtain ⟨ℓU, ℓV, -, -, -, h, -⟩ := constant_discrepancy_atlas G ty Δ Q hΔ
  refine ⟨(Fintype.equivOfCardEq hcard).symm ∘ ℓU, (Fintype.equivOfCardEq hcard).symm ∘ ℓV,
    fun t a b => ?_⟩
  have e1 : typedLoad G ty ((Fintype.equivOfCardEq hcard).symm ∘ ℓU)
      ((Fintype.equivOfCardEq hcard).symm ∘ ℓV) t a b
      = typedLoad G ty ℓU ℓV t (Fintype.equivOfCardEq hcard a)
          (Fintype.equivOfCardEq hcard b) := by
    unfold typedLoad
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    simp [Equiv.symm_apply_eq]
  rw [e1]
  exact h t _ _

@[blueprint "atlas:thm-6-2-single"
  (statement := /-- \textbf{Constant-discrepancy atlas, unstratified.} Let $W$ be a set of
    $K=2^Q$ words. For every bipartite multigraph of maximum degree at most $\Delta$ with $M$
    edges there is a labelling of $U\sqcup V$ by $W$ such that every ordered pair of words has
    load $m_{ab}\le\lfloor M/K^2\rfloor+4\Delta$; consequently, for every signature map on
    $W$, the completion has $N\le M+4\Delta K^2$ cells. -/)]
theorem exists_labelling_load_le (G : Bigraph U V E) (Δ Q : ℕ) (hΔ : G.MaxDegLE Δ)
    (W : Type*) [Fintype W] [DecidableEq W] (hW : Fintype.card W = 2 ^ Q) :
    ∃ (ℓU : U → W) (ℓV : V → W),
      (∀ a b, pairLoad G ℓU ℓV a b ≤ Fintype.card E / (2 ^ Q) ^ 2 + 4 * Δ) ∧
      ∀ (S : Type) [DecidableEq S] (sg : W → W → S),
        ∑ a, ∑ b, sigMax sg (pairLoad G ℓU ℓV) (sg a b)
          ≤ Fintype.card E + 4 * Δ * (2 ^ Q) ^ 2 := by
  obtain ⟨ℓU, ℓV, h⟩ := exists_labelling_typedLoad_le G (fun _ : E => ()) Δ Q hΔ W hW
  have hload : ∀ a b, pairLoad G ℓU ℓV a b ≤ Fintype.card E / (2 ^ Q) ^ 2 + 4 * Δ :=
    fun a b => by
      have h' := h () a b
      simpa [typedLoad_unit, Finset.card_univ] using h'
  refine ⟨ℓU, ℓV, hload, fun S _ sg => ?_⟩
  have h1 := sum_sigMax_le sg (pairLoad G ℓU ℓV) _ (by simpa [hW] using hload)
  rw [hW] at h1
  exact h1.trans (sq_mul_div_add_le _ _ _)

end Design

end TC0SubExp.Atlas
