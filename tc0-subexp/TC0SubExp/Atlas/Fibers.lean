import TC0SubExp.Atlas.Defs

/-!
# Atlas: orbit completion (companion Theorem 5.1) and block balance (Corollary 6.3)

Everything here is about an arbitrary labelling or an arbitrary atlas (`Atlas G d L`); the
existence of a balanced labelling is in `TC0SubExp.Atlas.Design`.

* Signature maxima: `le_sigMax`, `sigMax_le`, `sum_sigMax_le` (for an arbitrary signature map
  on an arbitrary finite word set: every word permutation and every bundling).
* Counting cells: `Atlas.card_filter_cell`, `Atlas.numCells_eq`, `Atlas.cellsFrom_eq`,
  `Atlas.cellsInto_eq`.
* Orbits are complete cubes: `Atlas.orbit_complete`, `Atlas.card_orbit_cells`
  (`2 ^ |D_σ|` cells, one for each ordered pair of words of the signature).
* Theorem 5.1 (`atlas:thm-5-1`): `exact_completion` (every completion has at least
  `∑ σ, r_σ * max m` cells, and the minimal completion `exists_minimal_atlas` has exactly that
  many), `sum_orbitSize` (`∑ σ, r_σ = K ^ 2`), `sum_orbitSize_sq`
  (`∑ σ, r_σ ^ 2 = (L (2 L - 1)) ^ d`).
* Corollary 6.3 in the bundled form (`atlas:cor-6-3`): `Atlas.block_balance`; the form for
  fibers fixing a set `J` of coordinates, `Atlas.fiber_balance` (for `L = 2` this is the
  companion's statement about binary fibers). The hypothesis is a bound on the numbers of
  copies, `c_σ ≤ ⌊M / K ^ 2⌋ + c`; the companion's hypothesis `K ^ 2 = o(M)` is not needed.
* `Atlas.Bounded.of_copies_le`: the bound on the numbers of copies implies all the
  quantitative properties recorded in `Atlas.Bounded`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp.Atlas

open Finset

/-! ## Signature maxima -/

section SigMax

variable {W S : Type*} [Fintype W] [DecidableEq S]

-- HINT: unfold `sigMax`; `Finset.le_sup (f := fun p : W × W => m p.1 p.2)` applied to the
-- membership of `(a, b)` in the filter (`by simp`).
@[blueprint "aux:atlas-le-sig-max"
  (statement := /-- Every multiplicity is at most the signature maximum of its signature:
    $m_{ab}\le\widehat m_{\mathrm{sg}(a,b)}$. -/)]
lemma le_sigMax (sg : W → W → S) (m : W → W → ℕ) (a b : W) : m a b ≤ sigMax sg m (sg a b) := by
  unfold sigMax
  exact Finset.le_sup (f := fun p : W × W => m p.1 p.2) (b := (a, b)) (by simp)

-- HINT: unfold `sigMax`; `Finset.sup_le fun p _ => hm p.1 p.2`.
@[blueprint "aux:atlas-sig-max-le"
  (statement := /-- If $m_{ab}\le B$ for all $a,b$ then every signature maximum is at most
    $B$. -/)]
lemma sigMax_le (sg : W → W → S) (m : W → W → ℕ) (B : ℕ) (hm : ∀ a b, m a b ≤ B) (σ : S) :
    sigMax sg m σ ≤ B := by
  unfold sigMax
  exact Finset.sup_le fun p _ => hm p.1 p.2

@[blueprint "aux:atlas-sum-sig-max-le"
  (statement := /-- If $m_{ab}\le B$ for all pairs of words of a set $W$ of $K$ words, the
    total padded multiplicity is $\sum_{a,b}\widehat m_{\mathrm{sg}(a,b)}\le K^2B$, for every
    signature map $\mathrm{sg}$. -/)]
theorem sum_sigMax_le (sg : W → W → S) (m : W → W → ℕ) (B : ℕ) (hm : ∀ a b, m a b ≤ B) :
    ∑ a, ∑ b, sigMax sg m (sg a b) ≤ Fintype.card W ^ 2 * B := by
  calc ∑ a, ∑ b, sigMax sg m (sg a b) ≤ ∑ _a : W, ∑ _b : W, B :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => sigMax_le sg m B hm _
    _ = Fintype.card W ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        ring

end SigMax

@[blueprint "aux:atlas-sq-mul-div"
  (statement := /-- For natural numbers, $K^2(\lfloor M/K^2\rfloor+c)\le M+cK^2$. -/)]
theorem sq_mul_div_add_le (K M c : ℕ) : K ^ 2 * (M / K ^ 2 + c) ≤ M + c * K ^ 2 := by
  calc K ^ 2 * (M / K ^ 2 + c) = K ^ 2 * (M / K ^ 2) + c * K ^ 2 := by ring
    _ ≤ M + c * K ^ 2 := Nat.add_le_add_right (Nat.mul_div_le M (K ^ 2)) _

/-! ## Words with prescribed letters -/

section Words

variable {d L : ℕ}

@[blueprint "aux:atlas-card-word"
  (statement := /-- There are $K=L^d$ words. -/)]
theorem card_word : Fintype.card (Word d L) = L ^ d := by
  simp [Word]

-- HINT: `ext a`; `simp only [Finset.mem_filter, Finset.mem_univ, true_and,
-- Fintype.mem_piFinset]`; then for both directions and every `s`, `by_cases hs : s ∈ J` and
-- `simp [hs]` (`Finset.mem_singleton`).
@[blueprint "aux:atlas-fiber-pi"
  (statement := /-- The set of the words with prescribed letters $w_s$ at the coordinates
    $s\in J$ is the product of the sets $\{w_s\}$ ($s\in J$) and $[L]$ ($s\notin J$). -/)]
lemma filter_forall_mem_eq_piFinset (J : Finset (Fin d)) (w : Word d L) :
    ({a : Word d L | ∀ s ∈ J, a s = w s} : Finset (Word d L))
      = Fintype.piFinset fun s => if s ∈ J then ({w s} : Finset (Fin L)) else univ := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h s
    by_cases hs : s ∈ J
    · simp [hs, h s hs]
    · simp [hs]
  · intro h s hs
    have := h s
    simp [hs] at this
    simpa using this

-- HINT: `Finset.prod_ite`, `Finset.prod_const_one`, `Finset.prod_const`: the product is
-- `L ^ #{s | s ∉ J}`. By `Finset.filter_not`, `Finset.filter_mem_eq_inter`, `Finset.univ_inter`
-- and `Finset.card_univ_sdiff` the exponent is `d - J.card` (`Fintype.card_fin`); finish with
-- `← pow_add` and `J.card ≤ d` (`Finset.card_le_univ`). Or: induction on `J`.
@[blueprint "aux:atlas-fiber-prod"
  (statement := /-- For a set $J$ of coordinates of $[d]$:
    $L^{|J|}\cdot\prod_{s\in[d]}(1\text{ if }s\in J,\ L\text{ otherwise})=L^d$. -/)]
lemma pow_card_mul_prod_ite (J : Finset (Fin d)) (L : ℕ) :
    L ^ J.card * ∏ s : Fin d, (if s ∈ J then 1 else L) = L ^ d := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
  have h : (Finset.univ.filter fun s : Fin d => s ∉ J).card = d - J.card := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_univ_sdiff, Fintype.card_fin]
  rw [h, ← pow_add]
  congr 1
  exact Nat.add_sub_of_le (by simpa using Finset.card_le_univ J)

@[blueprint "aux:atlas-card-word-fiber"
  (statement := /-- The fiber of the words with prescribed letters at the coordinates of a set
    $J$ has $K/L^{|J|}$ elements:
    $L^{|J|}\cdot\#\{a\in[L]^d:\ a_s=w_s\ (s\in J)\}=L^d$. -/)]
theorem card_word_fiber (J : Finset (Fin d)) (w : Word d L) :
    L ^ J.card * #{a : Word d L | ∀ s ∈ J, a s = w s} = L ^ d := by
  rw [filter_forall_mem_eq_piFinset, Fintype.card_piFinset]
  have h : ∀ s : Fin d,
      #(if s ∈ J then ({w s} : Finset (Fin L)) else univ) = if s ∈ J then 1 else L := fun s => by
    split_ifs <;> simp
  simp only [h]
  exact pow_card_mul_prod_ite J L

end Words

/-! ## Signatures: the fibers of the signature map -/

section Signatures

variable {d L : ℕ}

-- HINT: `induction z using Sym2.inductionOn with | _ x y`. The filter is `{(x, y), (y, x)}`
-- (`ext ⟨u, v⟩`, `simp [Sym2.eq_iff]`); `Sym2.mk_isDiag_iff : s(x, y).IsDiag ↔ x = y`. If
-- `x = y` the set is a singleton (`Finset.card_singleton`), otherwise `Finset.card_pair` with
-- `(x, y) ≠ (y, x)`.
@[blueprint "aux:atlas-card-sym2-fiber"
  (statement := /-- An unordered pair $z$ of letters has one orientation if its two letters
    are equal and two otherwise: $\#\{(u,v):\ \{u,v\}=z\}\in\{1,2\}$. -/)]
lemma card_sym2_fiber {α : Type*} [Fintype α] [DecidableEq α] (z : Sym2 α) :
    #{q : α × α | s(q.1, q.2) = z} = if z.IsDiag then 1 else 2 := by
  induction z using Sym2.inductionOn with
  | _ x y =>
    have hset : ({q : α × α | s(q.1, q.2) = s(x, y)} : Finset (α × α)) = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · rw [Sym2.eq_swap]
    rw [hset]
    by_cases hxy : x = y
    · subst hxy
      simp only [Sym2.mk_isDiag_iff, ↓reduceIte]
      simp
    · simp only [Sym2.mk_isDiag_iff, hxy, ↓reduceIte]
      rw [Finset.card_pair]
      intro h
      exact hxy (Prod.mk.inj h).1

-- HINT: the right side is `#(Fintype.piFinset fun i => {q | s(q.1, q.2) = σ i})`
-- (`Fintype.card_piFinset`). Use `Finset.card_nbij'` with `fun p i => (p.1 i, p.2 i)` and
-- `fun f => (fun i => (f i).1, fun i => (f i).2)`; memberships: `Fintype.mem_piFinset`,
-- `Finset.mem_filter`, and `sig p.1 p.2 = σ ↔ ∀ i, s(p.1 i, p.2 i) = σ i` (`funext_iff`, `sig`).
@[blueprint "aux:atlas-sig-fiber-prod"
  (statement := /-- The ordered pairs of words of signature $\sigma$ are chosen coordinate by
    coordinate:
    $\#\{(a,b):\ \sigma(a,b)=\sigma\}=\prod_{i\in[d]}\#\{(u,v):\ \{u,v\}=\sigma_i\}$. -/)]
lemma card_sig_fiber_eq_prod (σ : Sig d L) :
    #{p : Word d L × Word d L | sig p.1 p.2 = σ}
      = ∏ i, #{q : Fin L × Fin L | s(q.1, q.2) = σ i} := by
  rw [← Fintype.card_piFinset
    (fun i : Fin d => {q : Fin L × Fin L | s(q.1, q.2) = σ i})]
  refine Finset.card_nbij'
    (fun p : Word d L × Word d L => fun i => (p.1 i, p.2 i))
    (fun f : Fin d → Fin L × Fin L => (fun i => (f i).1, fun i => (f i).2)) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' : sig p.1 p.2 = σ := (Finset.mem_filter.mp hp).2
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrFun hp' i⟩
  · intro f hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    funext i
    have hi := (Fintype.mem_piFinset.mp hf) i
    exact (Finset.mem_filter.mp hi).2
  · intro p hp
    rcases p with ⟨a, b⟩
    rfl
  · intro f hf
    funext i
    change ((f i).1, (f i).2) = f i
    apply Prod.ext <;> rfl

-- HINT: unfold `Sig.orbitSize`, `Sig.active`; `Finset.prod_ite` gives
-- `(∏ i with (σ i).IsDiag, 1) * ∏ i with ¬(σ i).IsDiag, 2`; `Finset.prod_const_one`,
-- `Finset.prod_const`, `one_mul`.
@[blueprint "aux:atlas-prod-ite-diag"
  (statement := /-- $\prod_{i\in[d]}(1\text{ if }\sigma_i\text{ is a singleton},\ 2
    \text{ otherwise})=2^{|D_\sigma|}=r_\sigma$. -/)]
lemma prod_ite_isDiag (σ : Sig d L) :
    ∏ i, (if (σ i).IsDiag then 1 else 2) = σ.orbitSize := by
  unfold Sig.orbitSize Sig.active
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]

@[blueprint "aux:atlas-card-sig-fiber"
  (statement := /-- There are exactly $r_\sigma=2^{|D_\sigma|}$ ordered pairs of words of
    signature $\sigma$: one for each orientation of the unordered pairs of the active
    directions. -/)]
theorem card_sig_fiber (σ : Sig d L) :
    #{p : Word d L × Word d L | sig p.1 p.2 = σ} = σ.orbitSize := by
  rw [card_sig_fiber_eq_prod]
  simp only [card_sym2_fiber]
  exact prod_ite_isDiag σ

-- HINT: `(Finset.card_eq_sum_card_fiberwise (f := fun p : Word d L × Word d L => sig p.1 p.2)
-- (s := univ) (t := univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm` rewrites
-- the left side as `#(univ : Finset (Word d L × Word d L))`; then `Finset.card_univ`,
-- `Fintype.card_prod`, `card_word` and `sq`.
@[blueprint "aux:atlas-sum-card-sig-fiber"
  (statement := /-- Every ordered pair of words has exactly one signature:
    $\sum_\sigma\#\{(a,b):\ \sigma(a,b)=\sigma\}=K^2$. -/)]
lemma sum_card_sig_fiber :
    ∑ σ : Sig d L, #{p : Word d L × Word d L | sig p.1 p.2 = σ} = (L ^ d) ^ 2 := by
  rw [(Finset.card_eq_sum_card_fiberwise (f := fun p : Word d L × Word d L => sig p.1 p.2)
    (s := univ) (t := univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).symm]
  rw [Finset.card_univ, Fintype.card_prod, card_word]
  ring

-- HINT: `← Fintype.sum_prod_type'` turns the left side into
-- `∑ p : Word d L × Word d L, c (sig p.1 p.2)`; then
-- `← Finset.sum_fiberwise (s := univ) (g := fun p => sig p.1 p.2)`; on the fiber of `σ` the
-- summand is the constant `c σ` (`Finset.sum_congr`, `Finset.mem_filter`, `Finset.sum_const`).
@[blueprint "aux:atlas-sum-comp-sig"
  (statement := /-- For every function $c$ of signatures,
    $\sum_{a,b}c_{\sigma(a,b)}=\sum_\sigma\#\{(a,b):\ \sigma(a,b)=\sigma\}\cdot c_\sigma$. -/)]
lemma sum_comp_sig (c : Sig d L → ℕ) :
    ∑ a : Word d L, ∑ b : Word d L, c (sig a b)
      = ∑ σ, #{p : Word d L × Word d L | sig p.1 p.2 = σ} * c σ := by
  classical
  rw [← Fintype.sum_prod_type' (fun (a b : Word d L) => c (sig a b))]
  rw [← Finset.sum_fiberwise
    (s := (univ : Finset (Word d L × Word d L)))
    (g := fun p : Word d L × Word d L => sig p.1 p.2)
    (f := fun p : Word d L × Word d L => c (sig p.1 p.2))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_congr rfl (fun p hp => by
    have h : sig p.1 p.2 = σ := (Finset.mem_filter.mp hp).2
    rw [h])]
  simp

@[blueprint "atlas:thm-5-1-sum"
  (statement := /-- \textbf{Exact completion, first identity} (companion Theorem 5.1).
    $\sum_\sigma r_\sigma=K^2$, where $K=L^d$. -/)]
theorem sum_orbitSize : ∑ σ : Sig d L, σ.orbitSize = (L ^ d) ^ 2 := by
  simp only [← card_sig_fiber]
  exact sum_card_sig_fiber

-- HINT: unfold `Sig.orbitSize`, `Sig.active`; `(2 ^ k) ^ 2 = 4 ^ k` (`← pow_mul`, `pow_mul'`,
-- `norm_num`); the right side is `4 ^ #{i | ¬(σ i).IsDiag}` by `Finset.prod_ite`,
-- `Finset.prod_const_one`, `Finset.prod_const`, `one_mul`.
@[blueprint "aux:atlas-orbit-size-sq"
  (statement := /-- $r_\sigma^2=\prod_{i\in[d]}(1\text{ if }\sigma_i\text{ is a singleton},\ 4
    \text{ otherwise})$. -/)]
lemma orbitSize_sq (σ : Sig d L) :
    σ.orbitSize ^ 2 = ∏ i, (if (σ i).IsDiag then 1 else 4) := by
  calc
    σ.orbitSize ^ 2 = 4 ^ σ.active.card := by
      unfold Sig.orbitSize
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    _ = ∏ i, (if (σ i).IsDiag then 1 else 4) := by
      simp [Sig.active, Finset.prod_ite]

-- HINT: `Fintype.card_subtype` turns the left side into `Fintype.card {z // z.IsDiag}`
-- (use it right to left), then `Sym2.card_subtype_diag` and `Fintype.card_fin`.
@[blueprint "aux:atlas-card-sym2-diag"
  (statement := /-- There are $L$ unordered pairs consisting of twice the same letter. -/)]
lemma card_sym2_diag (L : ℕ) : #{z : Sym2 (Fin L) | z.IsDiag} = L := by
  rw [← Fintype.card_subtype]
  simp [Sym2.card_subtype_diag]

-- HINT: `Fintype.card_subtype` (right to left) turns the left side into
-- `Fintype.card {z // ¬z.IsDiag}`, then `Sym2.card_subtype_not_diag` and `Fintype.card_fin`.
@[blueprint "aux:atlas-card-sym2-not-diag"
  (statement := /-- There are $\binom L2$ unordered pairs of two different letters. -/)]
lemma card_sym2_not_diag (L : ℕ) : #{z : Sym2 (Fin L) | ¬z.IsDiag} = L.choose 2 := by
  rw [← Fintype.card_subtype (p := fun z : Sym2 (Fin L) => ¬z.IsDiag)]
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

-- HINT: induction on `L`. Step: `Nat.choose_succ_succ`, `Nat.choose_one_right` give
-- `(n + 1).choose 2 = n + n.choose 2`; to avoid the truncated subtraction do `cases n` first
-- (then `2 * (m + 1) - 1 = 2 * m + 1` by `omega`), and finish with `nlinarith`/`ring_nf`.
-- Or: `Nat.choose_two_right : n.choose 2 = n * (n - 1) / 2` and `Nat.even_mul_pred_self`.
@[blueprint "aux:atlas-triangle-arith"
  (statement := /-- $L+4\binom L2=L(2L-1)$ for every natural number $L$. -/)]
lemma add_four_mul_choose_two (L : ℕ) : L + 4 * L.choose 2 = L * (2 * L - 1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h2]
    change n + 1 + 4 * (n + n.choose 2) = (n + 1) * (2 * n + 1)
    have key : n * (2 * n - 1) + 4 * n + 1 = (n + 1) * (2 * n + 1) := by
      cases n with
      | zero => simp
      | succ m =>
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this]
        ring
    have expand : n + 1 + 4 * (n + n.choose 2) = n * (2 * n - 1) + 4 * n + 1 := by
      rw [← ih]; ring
    rw [expand, key]

@[blueprint "aux:atlas-sum-sym2-weight"
  (statement := /-- With weight $1$ for the $L$ singleton pairs and weight $4$ for the
    $\binom L2$ doubleton pairs, the total weight of the unordered pairs of letters is
    $L(2L-1)$. -/)]
theorem sum_sym2_weight (L : ℕ) :
    ∑ z : Sym2 (Fin L), (if z.IsDiag then 1 else 4) = L * (2 * L - 1) := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_sym2_diag, card_sym2_not_diag,
    ← add_four_mul_choose_two]
  simp [mul_comm]

@[blueprint "atlas:thm-5-1-sq"
  (statement := /-- \textbf{Exact completion, second identity} (companion Theorem 5.1, for
    equal alphabets). $\sum_\sigma r_\sigma^2=\big(L(2L-1)\big)^d$: coordinatewise there are
    $L$ singleton signatures of weight one and $\binom L2$ doubleton signatures of weight
    four. -/)]
theorem sum_orbitSize_sq : ∑ σ : Sig d L, σ.orbitSize ^ 2 = (L * (2 * L - 1)) ^ d := by
  simp only [orbitSize_sq]
  rw [← sum_sym2_weight, Fintype.sum_pow]

-- HINT: `Sig d L` is `Fin d → Sym2 (Fin L)`: `Fintype.card_fun` (or `Fintype.card_pi` with
-- `Finset.prod_const`), `Sym2.card`, `Fintype.card_fin`.
@[blueprint "aux:atlas-card-sig"
  (statement := /-- There are $\big(L(L+1)/2\big)^d=\binom{L+1}{2}^d$ signatures. -/)]
lemma card_sig : Fintype.card (Sig d L) = ((L + 1).choose 2) ^ d := by
  simp only [Sig, Fintype.card_fun, Sym2.card, Fintype.card_fin]

end Signatures

/-! ## Counting the cells of an atlas -/

section Cells

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

-- HINT: the filter is the sigma finset
-- `(univ.filter p).sigma fun _ => univ` (`ext ⟨i, k⟩; simp`); then `Finset.card_sigma`,
-- `Finset.card_univ`, `Fintype.card_fin` and `Finset.sum_filter`.
@[blueprint "aux:atlas-card-sigma-filter"
  (statement := /-- In a disjoint union of sets of sizes $n_i$ ($i\in\iota$), the number of
    elements whose index satisfies $p$ is $\sum_{i:\,p(i)}n_i$. -/)]
lemma card_sigma_filter_fst {ι : Type*} [Fintype ι] (n : ι → ℕ) (p : ι → Prop)
    [DecidablePred p] :
    #{y : Σ i, Fin (n i) | p y.1} = ∑ i, if p i then n i else 0 := by
  rw [show ({y : Σ i, Fin (n i) | p y.1} : Finset (Σ i, Fin (n i)))
      = (univ.filter p).sigma fun _ => univ from ?_]
  · rw [Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_filter]
  · ext ⟨i, k⟩
    simp

-- HINT: `Finset.card_equiv A.cellEquiv` with the membership condition proved by
-- `fun x => by simp [Atlas.cellEquiv]` (both sides are filters of `univ`).
@[blueprint "aux:atlas-card-filter-cell-eq"
  (statement := /-- Counting the cells with a property of their pair of words can be done in
    the dependent sum of the definition of the cells. -/)]
lemma Atlas.card_filter_cell_eq (A : Atlas G d L) (P : Word d L → Word d L → Prop)
    [∀ a b, Decidable (P a b)] :
    #{x : A.Cell | P x.src x.tgt}
      = #{y : Σ p : Word d L × Word d L, Fin (A.copies (sig p.1 p.2)) | P y.1.1 y.1.2} := by
  refine Finset.card_equiv A.cellEquiv ?_
  intro x
  simp [Atlas.cellEquiv]

@[blueprint "aux:atlas-card-filter-cell"
  (statement := /-- The number of cells whose pair of words $(a,b)$ satisfies a property $P$
    is $\sum_{(a,b):\,P(a,b)}c_{\sigma(a,b)}$. -/)]
theorem Atlas.card_filter_cell (A : Atlas G d L) (P : Word d L → Word d L → Prop)
    [∀ a b, Decidable (P a b)] :
    #{x : A.Cell | P x.src x.tgt} = ∑ a, ∑ b, if P a b then A.copies (sig a b) else 0 := by
  rw [A.card_filter_cell_eq P,
    card_sigma_filter_fst (fun p : Word d L × Word d L => A.copies (sig p.1 p.2))
      (fun p => P p.1 p.2),
    Fintype.sum_prod_type]

@[blueprint "aux:atlas-num-cells-eq"
  (statement := /-- $N=\sum_{a,b}c_{\sigma(a,b)}$: every ordered pair of words has as many
    cells as its signature has copies. -/)]
theorem Atlas.numCells_eq (A : Atlas G d L) : A.numCells = ∑ a, ∑ b, A.copies (sig a b) := by
  have h := A.card_filter_cell (fun _ _ => True)
  simpa [Atlas.numCells, Finset.card_univ] using h

-- HINT: for every `a` the inner sum is `if a ∈ F then ∑ b, f a b else 0` (`split_ifs`, `simp`);
-- rewrite it by `Finset.sum_congr rfl`, then `← Finset.sum_filter` and
-- `Finset.filter_mem_eq_inter`, `Finset.univ_inter`.
@[blueprint "aux:atlas-sum-ite-mem-left"
  (statement := /-- $\sum_a\sum_b[a\in F]\,f(a,b)=\sum_{a\in F}\sum_bf(a,b)$. -/)]
lemma sum_sum_ite_mem_left {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (F : Finset α) (f : α → β → ℕ) :
    ∑ a, ∑ b, (if a ∈ F then f a b else 0) = ∑ a ∈ F, ∑ b, f a b := by
  have h : (∑ a, ∑ b, (if a ∈ F then f a b else 0)) = ∑ a, (if a ∈ F then ∑ b, f a b else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ F <;> simp [ha]
  rw [h, ← Finset.sum_filter]
  congr 1
  ext a
  simp

-- HINT: `rw [Finset.sum_comm]` on both sides brings this to the form of
-- `sum_sum_ite_mem_left` (apply it to `fun b a => f a b`).
@[blueprint "aux:atlas-sum-ite-mem-right"
  (statement := /-- $\sum_a\sum_b[b\in F]\,f(a,b)=\sum_{b\in F}\sum_af(a,b)$. -/)]
lemma sum_sum_ite_mem_right {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (F : Finset β) (f : α → β → ℕ) :
    ∑ a, ∑ b, (if b ∈ F then f a b else 0) = ∑ b ∈ F, ∑ a, f a b := by
  rw [Finset.sum_comm]
  exact sum_sum_ite_mem_left F (fun b a => f a b)

@[blueprint "aux:atlas-cells-from-eq"
  (statement := /-- The number of cells with source word in $F$ is
    $\sum_{a\in F}\sum_bc_{\sigma(a,b)}$. -/)]
theorem Atlas.cellsFrom_eq (A : Atlas G d L) (F : Finset (Word d L)) :
    A.cellsFrom F = ∑ a ∈ F, ∑ b, A.copies (sig a b) :=
  (A.card_filter_cell (fun a _ => a ∈ F)).trans
    (sum_sum_ite_mem_left F fun a b => A.copies (sig a b))

@[blueprint "aux:atlas-cells-into-eq"
  (statement := /-- The number of cells with target word in $F$ is
    $\sum_{b\in F}\sum_ac_{\sigma(a,b)}$. -/)]
theorem Atlas.cellsInto_eq (A : Atlas G d L) (F : Finset (Word d L)) :
    A.cellsInto F = ∑ b ∈ F, ∑ a, A.copies (sig a b) :=
  (A.card_filter_cell (fun _ b => b ∈ F)).trans
    (sum_sum_ite_mem_right F fun a b => A.copies (sig a b))

@[blueprint "aux:atlas-block-rows-eq"
  (statement := /-- The row positions of the block of the direction $s$ and the letter $g$ are
    the cells whose source word lies in the set of the words with $s$-th letter $g$. -/)]
theorem Atlas.blockRows_eq_cellsFrom (A : Atlas G d L) (s : Fin d) (g : Fin L) :
    A.blockRows s g = A.cellsFrom {a | a s = g} := by
  simp [Atlas.blockRows, Atlas.cellsFrom]

@[blueprint "aux:atlas-block-cols-eq"
  (statement := /-- The column positions of the block of the direction $s$ and the letter $g$
    are the cells whose target word lies in the set of the words with $s$-th letter $g$. -/)]
theorem Atlas.blockCols_eq_cellsInto (A : Atlas G d L) (s : Fin d) (g : Fin L) :
    A.blockCols s g = A.cellsInto {a | a s = g} := by
  simp [Atlas.blockCols, Atlas.cellsInto]

@[blueprint "aux:atlas-num-cells-eq-sum-sig"
  (statement := /-- $N=\sum_\sigma r_\sigma c_\sigma$: the copies of the orbit of $\sigma$ have
    $r_\sigma=2^{|D_\sigma|}$ cells each. -/)]
theorem Atlas.numCells_eq_sum_sig (A : Atlas G d L) :
    A.numCells = ∑ σ, σ.orbitSize * A.copies σ := by
  rw [A.numCells_eq, sum_comp_sig]
  simp only [card_sig_fiber]

-- HINT: `Fintype.card_congr A.orbitEquiv`, then `Fintype.card_sigma` and `Fintype.card_fin`
-- (`simp [Atlas.numOrbits, Fintype.card_congr A.orbitEquiv]`).
@[blueprint "aux:atlas-num-orbits-eq"
  (statement := /-- The number of orbits is $\sum_\sigma c_\sigma$. -/)]
lemma Atlas.numOrbits_eq (A : Atlas G d L) : A.numOrbits = ∑ σ, A.copies σ := by
  simp [Atlas.numOrbits, Fintype.card_congr A.orbitEquiv]

@[blueprint "aux:atlas-num-orbits-le"
  (statement := /-- If every signature has at most $B$ copies, there are at most
    $\binom{L+1}{2}^dB$ orbits. -/)]
theorem Atlas.numOrbits_le (A : Atlas G d L) (B : ℕ) (hB : ∀ σ, A.copies σ ≤ B) :
    A.numOrbits ≤ ((L + 1).choose 2) ^ d * B := by
  rw [A.numOrbits_eq, ← card_sig (d := d) (L := L)]
  calc ∑ σ, A.copies σ ≤ ∑ _σ : Sig d L, B := Finset.sum_le_sum fun σ _ => hB σ
    _ = Fintype.card (Sig d L) * B := by simp [Finset.card_univ]

end Cells

/-! ## Orbits are complete -/

section Orbits

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

-- HINT: the cell is `⟨a, b, ω.copy, h ▸ ω.copy_lt⟩` (or `by rw [h]; exact ω.copy_lt`). It lies
-- in `ω` by `Atlas.Orbit.ext h rfl` (unfold `Atlas.Cell.orbit`). Uniqueness: for a cell `x` with
-- `x.orbit = ω`, `x.src = a`, `x.tgt = b` use `Atlas.Cell.ext` with the two word equalities
-- and `congrArg Atlas.Orbit.copy` of the orbit equality (it reads `x.copy = ω.copy`).
@[blueprint "aux:atlas-orbit-complete"
  (statement := /-- \textbf{Orbits are complete.} For every orbit $\omega=(\sigma,i)$ of an
    atlas and every ordered pair of words $(a,b)$ of signature $\sigma$ there is exactly one
    cell of $\omega$ with source word $a$ and target word $b$. -/)]
lemma Atlas.orbit_complete (A : Atlas G d L) (ω : A.Orbit) (a b : Word d L)
    (h : sig a b = ω.signature) : ∃! x : A.Cell, x.orbit = ω ∧ x.src = a ∧ x.tgt = b := by
  refine ⟨⟨a, b, ω.copy, h ▸ ω.copy_lt⟩, ⟨?_, rfl, rfl⟩, ?_⟩
  · simp only [Atlas.Cell.orbit]
    exact Atlas.Orbit.ext h rfl
  · rintro x ⟨hx, rfl, rfl⟩
    exact Atlas.Cell.ext rfl rfl (congrArg Atlas.Orbit.copy hx)

-- HINT: `Finset.card_bij (fun x _ => (x.src, x.tgt))`. Maps into the right side:
-- `congrArg Atlas.Orbit.signature` of `x.orbit = ω` is `sig x.src x.tgt = ω.signature`.
-- Injective: two cells of `ω` with the same words have the same copy index (`congrArg
-- Atlas.Orbit.copy`), so `Atlas.Cell.ext` applies. Surjective: `A.orbit_complete ω p.1 p.2`.
@[blueprint "aux:atlas-card-orbit-cells-eq"
  (statement := /-- The cells of an orbit of signature $\sigma$ are in bijection with the
    ordered pairs of words of signature $\sigma$. -/)]
lemma Atlas.card_orbit_cells_eq (A : Atlas G d L) (ω : A.Orbit) :
    #{x : A.Cell | x.orbit = ω} = #{p : Word d L × Word d L | sig p.1 p.2 = ω.signature} := by
  refine Finset.card_bij (fun x _ => (x.src, x.tgt)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have h := congrArg Atlas.Orbit.signature hx
    simpa [Atlas.Cell.orbit] using h
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 : x.src = y.src := congrArg Prod.fst hxy
    have h2 : x.tgt = y.tgt := congrArg Prod.snd hxy
    have h3 : x.copy = y.copy := by
      have hx' := congrArg Atlas.Orbit.copy hx
      have hy' := congrArg Atlas.Orbit.copy hy
      simpa [Atlas.Cell.orbit] using hx'.trans hy'.symm
    exact Atlas.Cell.ext h1 h2 h3
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨x, hx, huniq⟩ := A.orbit_complete ω p.1 p.2 hp
    exact ⟨x, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hx.1,
      by simp [hx.2.1, hx.2.2]⟩

@[blueprint "aux:atlas-card-orbit-cells"
  (statement := /-- Every orbit $\omega$ of signature $\sigma$ has exactly
    $q_\omega=2^{|D_\sigma|}$ cells. -/)]
theorem Atlas.card_orbit_cells (A : Atlas G d L) (ω : A.Orbit) :
    #{x : A.Cell | x.orbit = ω} = ω.signature.orbitSize := by
  rw [A.card_orbit_cells_eq, card_sig_fiber]

end Orbits

/-! ## Exact completion (companion Theorem 5.1) -/

section Completion

variable {U V E : Type*} [Fintype E] {G : Bigraph U V E} {d L : ℕ}

-- HINT: unfold `Atlas.load`, `pairLoad`: the left side is
-- `#{e | A.labU (G.src e) = a ∧ A.labV (G.tgt e) = b}`. Rewrite the right side as
-- `#(Finset.range (A.copies (sig a b)))` (`Finset.card_range`) and apply
-- `Finset.card_le_card_of_injOn A.slot`: maps-to by `A.slot_lt`, injectivity by `A.slot_inj`.
@[blueprint "aux:atlas-load-le-copies"
  (statement := /-- In every atlas, $m_{ab}\le c_{\sigma(a,b)}$: the $m_{ab}$ edges from word
    $a$ to word $b$ lie in different copies of the orbit of $\sigma(a,b)$. -/)]
lemma Atlas.load_le_copies (A : Atlas G d L) (a b : Word d L) :
    A.load a b ≤ A.copies (sig a b) := by
  unfold Atlas.load pairLoad
  rw [← Finset.card_range (A.copies (sig a b))]
  apply Finset.card_le_card_of_injOn A.slot
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_coe, Finset.mem_range]
    rw [← he.1, ← he.2]
    exact A.slot_lt e
  · intro e he e' he' h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    exact A.slot_inj e e' (he.1.trans he'.1.symm) (he.2.trans he'.2.symm) h

@[blueprint "aux:atlas-sig-max-le-copies"
  (statement := /-- In every atlas the signature maximum of the loads is at most the number of
    copies: $\max\{m_{ab}:\ \sigma(a,b)=\sigma\}\le c_\sigma$. -/)]
theorem Atlas.sigMax_le_copies (A : Atlas G d L) (σ : Sig d L) :
    sigMax sig A.load σ ≤ A.copies σ :=
  Finset.sup_le fun p hp => by
    rw [← (Finset.mem_filter.mp hp).2]
    exact A.load_le_copies p.1 p.2

-- HINT: `Finset.card_lt_card`; the left filter is a strict subset of the right one
-- (`Finset.ssubset_iff_of_subset`): inclusion by `lt_trans _ h` on the second component
-- (`Finset.mem_filter`), and `e` is in the right filter (`he`, `h`) but not in the left one
-- (`lt_irrefl`).
@[blueprint "aux:atlas-rank-strict-mono"
  (statement := /-- Ranks are strictly increasing: if $P(e)$ and $\mathrm{idx}(e)<
    \mathrm{idx}(e')$ then fewer elements $x$ with $P(x)$ have index below
    $\mathrm{idx}(e)$ than below $\mathrm{idx}(e')$. -/)]
lemma card_filter_lt_of_lt {X : Type*} [Fintype X] (idx : X → ℕ) (P : X → Prop)
    [DecidablePred P] (e e' : X) (he : P e) (h : idx e < idx e') :
    #{x | P x ∧ idx x < idx e} < #{x | P x ∧ idx x < idx e'} := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 h⟩
  · refine ⟨e, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨he, h⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hx => absurd hx.2 (lt_irrefl _)

-- HINT: `Finset.card_lt_card`; the left filter is a strict subset of `{x | P x}`
-- (`Finset.ssubset_iff_of_subset`): inclusion is the first component, and `e` is in the right
-- side (`he`) but not in the left one (`lt_irrefl`).
@[blueprint "aux:atlas-rank-lt-card"
  (statement := /-- The rank of an element $e$ with $P(e)$ among the elements with $P$ is
    less than the number of these elements. -/)]
lemma card_filter_lt_card {X : Type*} [Fintype X] (idx : X → ℕ) (P : X → Prop)
    [DecidablePred P] (e : X) (he : P e) : #{x | P x ∧ idx x < idx e} < #{x | P x} := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨e, ?_, ?_⟩)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  · intro h
    exact absurd (Finset.mem_filter.mp h).2.2 (lt_irrefl _)

@[blueprint "aux:atlas-exists-slots"
  (statement := /-- For every map $\mathrm{lab}:X\to Y$ on a finite set there is a numbering
    $\mathrm{slot}:X\to\mathbb N$ which is injective on every fiber of $\mathrm{lab}$ and
    satisfies $\mathrm{slot}(e)<\#\mathrm{lab}^{-1}(\mathrm{lab}(e))$ (the rank of $e$ in its
    fiber, for an arbitrary enumeration of $X$). -/)]
theorem exists_slots {X Y : Type*} [Fintype X] [DecidableEq Y] (lab : X → Y) :
    ∃ slot : X → ℕ, (∀ e, slot e < #{x | lab x = lab e}) ∧
      ∀ e e', lab e = lab e' → slot e = slot e' → e = e' := by
  /- Enumerate `X` and take as `slot e` the number of elements of the fiber of `e` which come
  before `e`. -/
  let idx : X → ℕ := fun e => (Fintype.equivFin X e : ℕ)
  have hidx : Function.Injective idx := fun e e' h =>
    (Fintype.equivFin X).injective (Fin.ext h)
  refine ⟨fun e => #{x | lab x = lab e ∧ idx x < idx e},
    fun e => card_filter_lt_card idx (fun x => lab x = lab e) e rfl, fun e e' hl hs => ?_⟩
  have hs' : #{x | lab x = lab e ∧ idx x < idx e} = #{x | lab x = lab e' ∧ idx x < idx e'} := hs
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hidx h)) with h | h
  · have hlt := card_filter_lt_of_lt idx (fun x => lab x = lab e) e e' rfl h
    rw [hl] at hlt hs'
    exact absurd hs' hlt.ne
  · have hlt := card_filter_lt_of_lt idx (fun x => lab x = lab e') e' e rfl h
    rw [← hl] at hlt hs'
    exact absurd hs'.symm hlt.ne

@[blueprint "aux:atlas-exists-minimal"
  (statement := /-- Every labelling has a minimal atlas: the number of copies of every
    signature is the signature maximum of the loads, and the edges from word $a$ to word $b$
    are placed in the copies $0,\dots,m_{ab}-1$. -/)]
theorem exists_minimal_atlas (G : Bigraph U V E) (ℓU : U → Word d L) (ℓV : V → Word d L) :
    ∃ A : Atlas G d L, A.labU = ℓU ∧ A.labV = ℓV ∧ A.IsMinimal := by
  obtain ⟨slot, hlt, hinj⟩ := exists_slots (fun e : E => (ℓU (G.src e), ℓV (G.tgt e)))
  refine ⟨{ labU := ℓU, labV := ℓV, copies := sigMax sig (pairLoad G ℓU ℓV), slot := slot,
            slot_lt := fun e => ?_,
            slot_inj := fun e e' h1 h2 h3 => hinj e e' (Prod.ext h1 h2) h3 },
    rfl, rfl, fun σ => rfl⟩
  refine lt_of_lt_of_le (hlt e) ?_
  have h : #{x : E | (ℓU (G.src x), ℓV (G.tgt x)) = (ℓU (G.src e), ℓV (G.tgt e))}
      = pairLoad G ℓU ℓV (ℓU (G.src e)) (ℓV (G.tgt e)) := by
    unfold pairLoad
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    simp
  rw [h]
  exact le_sigMax sig _ _ _

@[blueprint "atlas:thm-5-1"
  (statement := /-- \textbf{Exact completion} (companion Theorem 5.1). For a fixed labelling
    with loads $m_{ab}$, every completion by disjoint regular swap orbits (every atlas with
    this labelling) has at least
    $$N_{\min}=\sum_\sigma r_\sigma\max_{(a,b):\,\sigma(a,b)=\sigma}m_{ab}$$
    cells, and some completion has exactly $N_{\min}$ cells. -/)]
theorem exact_completion (G : Bigraph U V E) (ℓU : U → Word d L) (ℓV : V → Word d L) :
    (∀ A : Atlas G d L, A.labU = ℓU → A.labV = ℓV →
      ∑ σ, σ.orbitSize * sigMax sig (pairLoad G ℓU ℓV) σ ≤ A.numCells) ∧
    ∃ A : Atlas G d L, A.labU = ℓU ∧ A.labV = ℓV ∧
      A.numCells = ∑ σ, σ.orbitSize * sigMax sig (pairLoad G ℓU ℓV) σ := by
  constructor
  · /- Necessity: every copy accommodates one edge per orientation. -/
    intro A hU hV
    subst hU hV
    rw [A.numCells_eq_sum_sig]
    exact Finset.sum_le_sum fun σ _ => Nat.mul_le_mul_left _ (A.sigMax_le_copies σ)
  · /- Sufficiency: the minimal atlas. -/
    obtain ⟨A, hU, hV, hmin⟩ := exists_minimal_atlas G ℓU ℓV
    subst hU hV
    refine ⟨A, rfl, rfl, ?_⟩
    rw [A.numCells_eq_sum_sig]
    exact Finset.sum_congr rfl fun σ _ => by rw [hmin σ]; rfl

end Completion

/-! ## Block balance (companion Corollary 6.3, bundled form) -/

section Balance

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "aux:atlas-cells-from-le"
  (statement := /-- If every signature has at most $B$ copies, a set $F$ of words has at most
    $|F|\,K\,B$ cells on the source side. -/)]
theorem Atlas.cellsFrom_le (A : Atlas G d L) (B : ℕ) (hB : ∀ σ, A.copies σ ≤ B)
    (F : Finset (Word d L)) : A.cellsFrom F ≤ F.card * L ^ d * B := by
  rw [A.cellsFrom_eq]
  calc ∑ a ∈ F, ∑ b, A.copies (sig a b) ≤ ∑ _a ∈ F, ∑ _b : Word d L, B :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hB _
    _ = F.card * L ^ d * B := by
        simp only [Finset.sum_const, Finset.card_univ, card_word, smul_eq_mul]
        ring

@[blueprint "aux:atlas-cells-into-le"
  (statement := /-- If every signature has at most $B$ copies, a set $F$ of words has at most
    $|F|\,K\,B$ cells on the target side. -/)]
theorem Atlas.cellsInto_le (A : Atlas G d L) (B : ℕ) (hB : ∀ σ, A.copies σ ≤ B)
    (F : Finset (Word d L)) : A.cellsInto F ≤ F.card * L ^ d * B := by
  rw [A.cellsInto_eq]
  calc ∑ b ∈ F, ∑ a, A.copies (sig a b) ≤ ∑ _b ∈ F, ∑ _a : Word d L, B :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => hB _
    _ = F.card * L ^ d * B := by
        simp only [Finset.sum_const, Finset.card_univ, card_word, smul_eq_mul]
        ring

@[blueprint "aux:atlas-num-cells-le"
  (statement := /-- If every signature has at most $B$ copies then $N\le K^2B$. -/)]
theorem Atlas.numCells_le (A : Atlas G d L) (B : ℕ) (hB : ∀ σ, A.copies σ ≤ B) :
    A.numCells ≤ (L ^ d) ^ 2 * B := by
  rw [A.numCells_eq]
  calc ∑ a, ∑ b, A.copies (sig a b) ≤ ∑ _a : Word d L, ∑ _b : Word d L, B :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hB _
    _ = (L ^ d) ^ 2 * B := by
        simp only [Finset.sum_const, Finset.card_univ, card_word, smul_eq_mul]
        ring

variable [Fintype E]

@[blueprint "atlas:cor-6-3-fiber"
  (statement := /-- \textbf{Padded fiber balance} (companion Corollary 6.3, for fibers fixing a
    set of coordinates). Let an atlas with words in $[L]^d$ have at most
    $\lfloor M/K^2\rfloor+c$ copies of every signature ($K=L^d$). For every set $J$ of
    coordinates and all prescribed letters $w_s$ ($s\in J$), the fiber
    $F=\{a:\ a_s=w_s\ (s\in J)\}$ has at most $(M+cK^2)/L^{|J|}$ cells on the source side and
    as many on the target side:
    $$L^{|J|}\cdot\#\{\text{cells with source word in }F\}\le M+cK^2,\qquad
      L^{|J|}\cdot\#\{\text{cells with target word in }F\}\le M+cK^2 .$$
    For $L=2$ these are the fibers of $|J|$ binary coordinates of the companion. The
    hypothesis $K^2=o(M)$ of the companion is not needed. -/)]
theorem Atlas.fiber_balance (A : Atlas G d L) (c : ℕ)
    (hc : ∀ σ, A.copies σ ≤ Fintype.card E / (L ^ d) ^ 2 + c) (J : Finset (Fin d))
    (w : Word d L) :
    L ^ J.card * A.cellsFrom {a | ∀ s ∈ J, a s = w s} ≤ Fintype.card E + c * (L ^ d) ^ 2 ∧
    L ^ J.card * A.cellsInto {a | ∀ s ∈ J, a s = w s} ≤ Fintype.card E + c * (L ^ d) ^ 2 := by
  /- A fiber has `K / L ^ |J|` words, each ordered pair of words has at most
  `⌊M / K ^ 2⌋ + c` cells, and `K ^ 2 (⌊M / K ^ 2⌋ + c) ≤ M + c K ^ 2`. -/
  have key : ∀ n : ℕ,
      n ≤ #{a : Word d L | ∀ s ∈ J, a s = w s} * L ^ d * (Fintype.card E / (L ^ d) ^ 2 + c) →
      L ^ J.card * n ≤ Fintype.card E + c * (L ^ d) ^ 2 := by
    intro n hn
    calc L ^ J.card * n
        ≤ L ^ J.card * (#{a : Word d L | ∀ s ∈ J, a s = w s} * L ^ d
            * (Fintype.card E / (L ^ d) ^ 2 + c)) := Nat.mul_le_mul_left _ hn
      _ = (L ^ J.card * #{a : Word d L | ∀ s ∈ J, a s = w s}) * L ^ d
            * (Fintype.card E / (L ^ d) ^ 2 + c) := by ring
      _ = (L ^ d) ^ 2 * (Fintype.card E / (L ^ d) ^ 2 + c) := by
          rw [card_word_fiber]
          ring
      _ ≤ Fintype.card E + c * (L ^ d) ^ 2 := sq_mul_div_add_le _ _ _
  exact ⟨key _ (A.cellsFrom_le _ hc _), key _ (A.cellsInto_le _ hc _)⟩

@[blueprint "atlas:cor-6-3"
  (statement := /-- \textbf{Padded block balance, bundled form} (companion Corollary 6.3 in
    the form used by the sequel). Let an atlas with words in $[L]^d$ have at most
    $\lfloor M/K^2\rfloor+c$ copies of every signature ($K=L^d$). Then every physical block
    (a direction $s$ and a letter $g$) has at most $(M+cK^2)/L$ row positions and at most
    $(M+cK^2)/L$ column positions:
    $$L\cdot\#\{\text{cells with source letter }g\text{ in direction }s\}\le M+cK^2,\qquad
      L\cdot\#\{\text{cells with target letter }g\text{ in direction }s\}\le M+cK^2 .$$ -/)]
theorem Atlas.block_balance (A : Atlas G d L) (c : ℕ)
    (hc : ∀ σ, A.copies σ ≤ Fintype.card E / (L ^ d) ^ 2 + c) (s : Fin d) (g : Fin L) :
    L * A.blockRows s g ≤ Fintype.card E + c * (L ^ d) ^ 2 ∧
    L * A.blockCols s g ≤ Fintype.card E + c * (L ^ d) ^ 2 := by
  have h := A.fiber_balance c hc {s} (fun _ => g)
  have e : (Finset.univ.filter fun a : Word d L => ∀ t ∈ ({s} : Finset (Fin d)), a t = g)
      = Finset.univ.filter fun a : Word d L => a s = g := by
    ext a
    simp
  rw [e, Finset.card_singleton, pow_one] at h
  rwa [A.blockRows_eq_cellsFrom, A.blockCols_eq_cellsInto]

@[blueprint "aux:atlas-bounded-of-copies-le"
  (statement := /-- An atlas with at most $\lfloor M/K^2\rfloor+c$ copies of every signature
    has all the quantitative properties used by Part I with the constant $c$: $N\le M+cK^2$
    and every block has at most $(M+cK^2)/L$ row positions and column positions. -/)]
theorem Atlas.Bounded.of_copies_le (A : Atlas G d L) (c : ℕ)
    (hc : ∀ σ, A.copies σ ≤ Fintype.card E / (L ^ d) ^ 2 + c) : A.Bounded c where
  copies_le := hc
  numCells_le := (A.numCells_le _ hc).trans (sq_mul_div_add_le _ _ _)
  blockRows_le := fun s g => (A.block_balance c hc s g).1
  blockCols_le := fun s g => (A.block_balance c hc s g).2

end Balance

end TC0SubExp.Atlas
