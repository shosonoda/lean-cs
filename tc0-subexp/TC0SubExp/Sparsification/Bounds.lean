import TC0SubExp.Sparsification.Tree

/-!
# Quantitative sparsification: path length, petal steps, number of leaves

The path accounting of Lemma `lem:quantipz`.

* `adds_invariant`: along every path, the number $a_m$ of added sets of size $m$ satisfies
  $a_m\le|\mathcal G^{(m)}|+2\theta_{m-1}A_{<m}$ at the current node $\mathcal G$, where
  $A_{<m}$ is the number of added sets of smaller size (after the first addition of size $m$
  every literal has $m$-degree at most $2\theta_{m-1}$, so each smaller added set deletes at
  most $2\theta_{m-1}$ clauses of size $m$).
* `sum_adds_le`: on a root-to-leaf path the number of added sets of size at most $i$ is at most
  $\beta_i u$.
* `path_bounds` (`lem:quantipz-path`): a root-to-leaf path has at most
  $D_0=u(4\alpha)^{p-1}$ steps, at most $P_0=\lfloor(k-1)u/\alpha\rfloor$ of them petal steps.
* `card_leafWords_le` (`lem:quantipz-leaves`): the tree has at most
  $\sum_{j\le P_0}\binom{D_0}{j}$ leaves.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp.Sparsification

open Finset

/-! ## Arithmetic of the parameters -/

-- HINT: `B * u ≤ α * B ^ 2 * u` and `u * (α * B) ≤ α * B ^ 2 * u` (both from `1 ≤ α`,
-- `1 ≤ B`), and `2 * (α * B) * (B * u) = 2 * (α * B ^ 2 * u)` by `ring`. For instance
-- `have h1 := Nat.mul_le_mul_right (B * u) (Nat.mul_le_mul hα hB)` and
-- `have h2 := Nat.mul_le_mul_left (u * (α * B)) hB`, then `nlinarith [h1, h2]`.
@[blueprint "aux:spars-beta-poly-ineq"
  (statement := /-- For $\alpha,B\ge1$:
    $Bu+u\alpha B+2\alpha B\cdot Bu\le 4\alpha B^2u$. -/)]
lemma beta_poly_ineq {α B u : ℕ} (hα : 1 ≤ α) (hB : 1 ≤ B) :
    B * u + (u * (α * B) + 2 * (α * B) * (B * u)) ≤ 4 * α * B ^ 2 * u := by
  have h1 : B * u ≤ α * B * u := by
    have h : (B * u) * 1 ≤ (B * u) * α := Nat.mul_le_mul_left _ hα
    calc B * u = B * u * 1 := by ring
      _ ≤ B * u * α := h
      _ = α * B * u := by ring
  have h2 : u * (α * B) ≤ α * B * B * u := by
    have h : (α * B * u) * 1 ≤ (α * B * u) * B := Nat.mul_le_mul_left _ hB
    calc u * (α * B) = α * B * u * 1 := by ring
      _ ≤ α * B * u * B := h
      _ = α * B * B * u := by ring
  have h3 : 2 * (α * B) * (B * u) = 2 * (α * B * B * u) := by ring
  have h4 : α * B * u ≤ α * B * B * u := by
    have h : (α * B * u) * 1 ≤ (α * B * u) * B := Nat.mul_le_mul_left _ hB
    calc α * B * u = α * B * u * 1 := by ring
      _ ≤ α * B * u * B := h
      _ = α * B * B * u := by ring
  calc B * u + (u * (α * B) + 2 * (α * B) * (B * u))
      ≤ α * B * u + (α * B * B * u + 2 * (α * B * B * u)) :=
        Nat.add_le_add h1 (Nat.add_le_add h2 h3.le)
    _ ≤ α * B * B * u + (α * B * B * u + 2 * (α * B * B * u)) :=
        Nat.add_le_add h4 le_rfl
    _ = 4 * α * B ^ 2 * u := by ring

@[blueprint "aux:spars-beta-step-arith"
  (statement := /-- The induction step of the path accounting: if $A\le\beta_iu$,
    $c\le u\theta_i$ and $a\le c+2\theta_iA$, then $A+a\le\beta_{i+1}u$ (for $\alpha\ge1$,
    $i\ge1$; recall $\theta_i=\alpha\beta_i$ and $\beta_{i+1}=4\alpha\beta_i^2$). -/)]
theorem beta_step_arith {α : ℕ} (hα : 1 ≤ α) {i : ℕ} (hi : 1 ≤ i) {A a c u : ℕ}
    (hA : A ≤ beta α i * u) (hc : c ≤ u * theta α i) (ha : a ≤ c + 2 * theta α i * A) :
    A + a ≤ beta α (i + 1) * u := by
  rw [beta_succ α hi]
  rw [theta_of_pos α hi] at hc ha
  calc A + a ≤ beta α i * u + (u * (α * beta α i) + 2 * (α * beta α i) * (beta α i * u)) :=
        Nat.add_le_add hA (ha.trans (Nat.add_le_add hc (Nat.mul_le_mul_left _ hA)))
    _ ≤ 4 * α * beta α i ^ 2 * u := beta_poly_ineq hα (beta_pos hα i)

-- HINT: `rw [theta_of_pos α hm] at h1`; `rw [Nat.le_div_iff_mul_le (by omega)]`;
-- `refine Nat.le_of_mul_le_mul_left (c := beta α m) ?_ (beta_pos hα m)`; then
-- `calc beta α m * (P * α) = α * beta α m * P := by ring` followed by `_ ≤ a := h1` and
-- `_ ≤ beta α m * u := h2`.
@[blueprint "aux:spars-pets-le-div"
  (statement := /-- If $\theta_mP\le a\le\beta_mu$ with $m\ge1$, $\alpha\ge1$, then
    $P\le\lfloor u/\alpha\rfloor$ (because $\theta_m=\alpha\beta_m$). -/)]
lemma pets_le_div {α : ℕ} (hα : 1 ≤ α) {m : ℕ} (hm : 1 ≤ m) {P a u : ℕ}
    (h1 : theta α m * P ≤ a) (h2 : a ≤ beta α m * u) : P ≤ u / α := by
  rw [theta_of_pos α hm] at h1
  rw [Nat.le_div_iff_mul_le (by omega)]
  refine Nat.le_of_mul_le_mul_left (c := beta α m) ?_ (beta_pos hα m)
  calc beta α m * (P * α) = α * beta α m * P := by ring
    _ ≤ a := h1
    _ ≤ beta α m * u := h2

/-! ## Counting along a path -/

section Path

variable {L : Type*} [Fintype L] [LinearOrder L]
variable {k α : ℕ} {G G' : Finset (Finset L)} {j i : ℕ} {H : Finset L}

@[blueprint "aux:spars-adds-cons"
  (statement := /-- Unfolding of the count of added sets along a path at its first step. -/)]
lemma adds_cons (m : ℕ) (h : firstFlower k α G = some (j, i, H)) (b : Bool) (w : List Bool) :
    adds k α m G (b :: w) =
      (if stepSize j i b = m then (added G j H b).card else 0) +
        adds k α m (branch G j H b) w := by
  simp [adds, h]

@[blueprint "aux:spars-pets-cons"
  (statement := /-- Unfolding of the count of petal steps along a path at its first step. -/)]
lemma pets_cons (m : ℕ) (h : firstFlower k α G = some (j, i, H)) (b : Bool) (w : List Bool) :
    pets k α m G (b :: w) =
      (if b = true ∧ i = m then 1 else 0) + pets k α m (branch G j H b) w := by
  simp [pets, h]

@[blueprint "aux:spars-adds-zero"
  (statement := /-- No set of size $0$ is ever added. -/)]
theorem adds_zero (k α : ℕ) (G : Finset (Finset L)) (w : List Bool) :
    adds k α 0 G w = 0 := by
  induction w generalizing G with
  | nil => rfl
  | cons b w ih =>
    cases hfl : firstFlower k α G with
    | none => simp [adds, hfl]
    | some fl =>
      obtain ⟨j, i, H⟩ := fl
      have hpos := stepSize_pos (firstFlower_spec hfl).2.1 b
      have hne : ¬ stepSize j i b = 0 := by omega
      simp [adds_cons 0 hfl, ih, hne]

@[blueprint "aux:spars-adds-invariant"
  (statement := /-- \emph{(Q4, the path invariant.)} Let $\alpha\ge2$ and fix a size $m$.
    Follow a path from an antichain $\mathcal G$ to $\mathcal G'$; let $a$ be the number of
    sets of size $m$ added so far and $A$ the number of added sets of size less than $m$.
    The following property is preserved along the path: either $a=0$, or every literal has
    $m$-degree at most $2\theta_{m-1}$ at the current node and
    $a\le|\mathcal G^{(m)}|+2\theta_{m-1}A$. -/)]
theorem adds_invariant (hα : 2 ≤ α) (m : ℕ) (w : List Bool) :
    ∀ (G : Finset (Finset L)) (a A : ℕ), Reduced G → run k α G w = some G' →
      (a = 0 ∨ ((∀ x, deg G m x ≤ 2 * theta α (m - 1)) ∧
        a ≤ (slice G m).card + 2 * theta α (m - 1) * A)) →
      (a + adds k α m G w = 0 ∨ ((∀ x, deg G' m x ≤ 2 * theta α (m - 1)) ∧
        a + adds k α m G w ≤
          (slice G' m).card + 2 * theta α (m - 1) * (A + ∑ s ∈ range m, adds k α s G w))) := by
  induction w with
  | nil =>
    intro G a A _ hrun hΦ
    rw [run_nil, Option.some.injEq] at hrun
    subst hrun
    simpa [adds] using hΦ
  | cons b w ih =>
    intro G a A hG hrun hΦ
    obtain ⟨j, i, H, hfl, hrun'⟩ := run_cons_eq_some hrun
    have hff := firstFlower_spec hfl
    have hf := hff.2.1
    have hsum : ∑ s ∈ range m, adds k α s G (b :: w) =
        (if stepSize j i b < m then (added G j H b).card else 0) +
          ∑ s ∈ range m, adds k α s (branch G j H b) w := by
      simp only [adds_cons _ hfl, sum_add_distrib, sum_ite_eq, mem_range]
    rw [adds_cons m hfl, hsum, ← add_assoc, ← add_assoc]
    /-- Step 1: it suffices to show that the property holds after the first step. -/
    apply ih (branch G j H b) _ _ (reduced_minimal _) hrun'
    rcases lt_trichotomy (stepSize j i b) m with hlt | heq | hgt
    · /-- Step 2: the step adds sets of size $s<m$. Each of them deletes at most
      $2\theta_{m-1}$ clauses of size $m$, and no $m$-degree increases. -/
      have hne : ¬ stepSize j i b = m := by omega
      simp only [hne, hlt, ↓reduceIte, add_zero]
      rcases hΦ with h0 | ⟨hd, ha⟩
      · exact Or.inl h0
      · refine Or.inr ⟨fun x => (deg_branch_le_of_ne hf b (Ne.symm hne) x).trans (hd x), ?_⟩
        have h1 := card_slice_branch_le_add_mul hG hf b m hd
        calc a ≤ (slice G m).card + 2 * theta α (m - 1) * A := ha
          _ ≤ (slice (branch G j H b) m).card +
                (added G j H b).card * (2 * theta α (m - 1)) + 2 * theta α (m - 1) * A :=
              Nat.add_le_add_right h1 _
          _ = (slice (branch G j H b) m).card +
                2 * theta α (m - 1) * (A + (added G j H b).card) := by ring
    · /-- Step 3: the step adds sets of size $m$. Afterwards every literal has $m$-degree at
      most $2\theta_{m-1}$, and all the new sets are clauses of the child. -/
      subst heq
      have hnlt : ¬ stepSize j i b < stepSize j i b := lt_irrefl _
      simp only [hnlt, ↓reduceIte, add_zero]
      have h2 := card_slice_branch_add (by omega) hG hf b
      refine Or.inr ⟨fun x => deg_branch_le hα hff b x, ?_⟩
      rcases hΦ with h0 | ⟨-, ha⟩
      · subst h0
        omega
      · omega
    · /-- Step 4: the step adds sets of size `s > m`: nothing changes in size `m`. -/
      have hne : ¬ stepSize j i b = m := by omega
      have hnlt : ¬ stepSize j i b < m := by omega
      simp only [hne, hnlt, ↓reduceIte, add_zero]
      rcases hΦ with h0 | ⟨hd, ha⟩
      · exact Or.inl h0
      · refine Or.inr ⟨fun x => (deg_branch_le_of_ne hf b (Ne.symm hne) x).trans (hd x), ?_⟩
        have h1 := card_slice_branch_of_le hG hf b hgt.le
        omega

@[blueprint "aux:spars-adds-le"
  (statement := /-- \emph{(Q4.)} Let $\alpha\ge2$. On a path from an antichain $\mathcal G$ to
    $\mathcal G'$, the number $a_m$ of added sets of size $m$ satisfies
    $a_m\le|\mathcal G'^{(m)}|+2\theta_{m-1}\sum_{s<m}a_s$: an added set of size $m$ survives
    to the end of the path or is deleted by a set of smaller size added later. -/)]
theorem adds_le (hα : 2 ≤ α) (m : ℕ) (hG : Reduced G) {w : List Bool}
    (h : run k α G w = some G') :
    adds k α m G w ≤
      (slice G' m).card + 2 * theta α (m - 1) * ∑ s ∈ range m, adds k α s G w := by
  have h1 := adds_invariant hα m w G 0 0 hG h (Or.inl rfl)
  simp only [zero_add] at h1
  rcases h1 with h0 | ⟨-, h2⟩
  · rw [h0]
    exact Nat.zero_le _
  · exact h2

@[blueprint "aux:spars-sum-adds-le"
  (statement := /-- \emph{(Q4.)} Let $\alpha\ge2$. On a path from an antichain to a leaf, the
    number of added sets of size at most $i$ is at most $\beta_iu$, for $1\le i\le k$. -/)]
theorem sum_adds_le (hα : 2 ≤ α) (hG : Reduced G) {w : List Bool}
    (hrun : run k α G w = some G') (hleaf : IsLeaf k α G') :
    ∀ i, 1 ≤ i → i ≤ k → ∑ s ∈ range (i + 1), adds k α s G w ≤ beta α i * Fintype.card L := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    /-- Step 1: size one. The added singletons are distinct clauses of the leaf. -/
    have h1 := adds_le hα 1 hG hrun
    have h2 : (slice G' 1).card ≤ Fintype.card L := card_slice_one_le G'
    have h3 : beta α 1 = 1 := rfl
    simp only [sum_range_succ, sum_range_zero, zero_add, adds_zero, mul_zero, add_zero] at h1 ⊢
    rw [h3, one_mul]
    exact h1.trans h2
  | succ i hi ih =>
    intro hik
    /-- Step 2: sets of size $i+1$ survive to the leaf (at most $u\theta_i$) or are deleted by
    one of the at most $\beta_iu$ smaller added sets (at most $2\theta_i$ each). -/
    have hA := ih (by omega)
    have ha := adds_le hα (i + 1) hG hrun
    have hc := card_slice_le_of_isLeaf hα hleaf (j := i + 1) (by omega) hik
    rw [sum_range_succ]
    exact beta_step_arith (by omega) hi hA hc ha

@[blueprint "aux:spars-length-le-sum-adds"
  (statement := /-- Every step adds at least one set, of size less than $k$: the length of a
    path is at most the number of added sets. -/)]
theorem length_le_sum_adds (hα : 1 ≤ α) {w : List Bool} (h : run k α G w = some G') :
    w.length ≤ ∑ s ∈ range k, adds k α s G w := by
  induction w generalizing G with
  | nil => simp
  | cons b w ih =>
    obtain ⟨j, i, H, hfl, hrun⟩ := run_cons_eq_some h
    obtain ⟨hjk, hf, -, -⟩ := firstFlower_spec hfl
    have hs : stepSize j i b < k := lt_of_lt_of_le (stepSize_lt hf b) hjk
    have hsum : ∑ s ∈ range k, adds k α s G (b :: w) =
        (added G j H b).card + ∑ s ∈ range k, adds k α s (branch G j H b) w := by
      simp only [adds_cons _ hfl, sum_add_distrib, sum_ite_eq, mem_range, hs, ↓reduceIte]
    rw [hsum, List.length_cons]
    have h1 := ih hrun
    have h2 := card_added_pos hα hf b
    omega

@[blueprint "aux:spars-theta-mul-pets-le"
  (statement := /-- A petal step with petals of size $m$ adds at least $\theta_m$ sets of size
    $m$: $\theta_m\cdot\#\{\text{petal steps of size }m\}\le a_m$. -/)]
theorem theta_mul_pets_le (k α m : ℕ) (G : Finset (Finset L)) (w : List Bool) :
    theta α m * pets k α m G w ≤ adds k α m G w := by
  induction w generalizing G with
  | nil => simp [pets, adds]
  | cons b w ih =>
    cases hfl : firstFlower k α G with
    | none => simp [pets, adds, hfl]
    | some fl =>
      obtain ⟨j, i, H⟩ := fl
      have hf := (firstFlower_spec hfl).2.1
      rw [pets_cons m hfl, adds_cons m hfl, Nat.mul_add]
      refine Nat.add_le_add ?_ (ih _)
      by_cases hb : b = true ∧ i = m
      · obtain ⟨rfl, rfl⟩ := hb
        simp only [stepSize_true, and_self, ↓reduceIte, mul_one]
        exact theta_le_card_added_true hf
      · simp only [hb, ↓reduceIte, mul_zero]
        exact Nat.zero_le _

@[blueprint "aux:spars-count-true-le-sum-pets"
  (statement := /-- Every petal step has petals of some size $m$ with $1\le m\le k-1$. -/)]
theorem count_true_le_sum_pets {w : List Bool} (h : run k α G w = some G') :
    w.count true ≤ ∑ m ∈ Icc 1 (k - 1), pets k α m G w := by
  induction w generalizing G with
  | nil => simp
  | cons b w ih =>
    obtain ⟨j, i, H, hfl, hrun⟩ := run_cons_eq_some h
    obtain ⟨hjk, hf, -, -⟩ := firstFlower_spec hfl
    have hi : i ∈ Icc 1 (k - 1) := by
      rw [mem_Icc]
      have h1 := hf.1
      have h2 := hf.2.1
      omega
    have h3 := ih hrun
    cases b with
    | false =>
      have hsum : ∑ m ∈ Icc 1 (k - 1), pets k α m G (false :: w) =
          ∑ m ∈ Icc 1 (k - 1), pets k α m (branch G j H false) w := by
        simp [pets_cons _ hfl]
      have hc : (false :: w).count true = w.count true := by simp
      rw [hsum, hc]
      exact h3
    | true =>
      have hsum : ∑ m ∈ Icc 1 (k - 1), pets k α m G (true :: w) =
          1 + ∑ m ∈ Icc 1 (k - 1), pets k α m (branch G j H true) w := by
        simp [pets_cons _ hfl, sum_add_distrib, hi]
      have hc : (true :: w).count true = w.count true + 1 := by simp
      rw [hsum, hc]
      omega

/-! ## Path length and petal steps -/

@[blueprint "lem:quantipz-path"
  (statement := /-- \emph{(Path length and petal steps; Q4.)} Let $k\ge2$, $\alpha\ge2$,
    $p=2^{k-2}$, and let $F$ be any formula over $u$ literals. Every root-to-leaf path of
    $\mathcal T(F,\alpha)$ has at most $D_0=\beta_{k-1}u=u(4\alpha)^{p-1}$ steps, of which at
    most $P_0=\lfloor(k-1)u/\alpha\rfloor$ are petal steps. -/)]
theorem path_bounds (hk : 2 ≤ k) (hα : 2 ≤ α) (F : Finset (Finset L)) {w : List Bool}
    (hw : w ∈ leafWords k α F) :
    w.length ≤ pathBound k α (Fintype.card L) ∧
      w.count true ≤ petalBound k α (Fintype.card L) := by
  obtain ⟨G, hrun, hleaf⟩ := hw
  have hG := reduced_minimal F
  have hA := sum_adds_le hα hG hrun hleaf
  constructor
  · /-- Step 1: every step adds a set of size at most $k-1$, and at most $\beta_{k-1}u$ such
    sets are added. -/
    have h1 := length_le_sum_adds (by omega) hrun
    have h2 := hA (k - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega), beta_eq] at h2
    have h3 : k - 1 - 1 = k - 2 := by omega
    rw [h3] at h2
    unfold pathBound
    calc w.length ≤ ∑ s ∈ range k, adds k α s (minimal F) w := h1
      _ ≤ (4 * α) ^ (2 ^ (k - 2) - 1) * Fintype.card L := h2
      _ = Fintype.card L * (4 * α) ^ (2 ^ (k - 2) - 1) := Nat.mul_comm _ _
  · /-- Step 2: a petal step of size $m$ adds at least $\theta_m=\alpha\beta_m$ sets of size
    $m$, and at most $\beta_mu$ sets of size $m$ are added: at most $u/\alpha$ petal steps of
    each size. -/
    have h1 := count_true_le_sum_pets hrun
    have h2 : ∀ m ∈ Icc 1 (k - 1), pets k α m (minimal F) w ≤ Fintype.card L / α := by
      intro m hm
      rw [mem_Icc] at hm
      have h3 := theta_mul_pets_le k α m (minimal F) w
      have h4 : adds k α m (minimal F) w ≤ ∑ s ∈ range (m + 1), adds k α s (minimal F) w :=
        single_le_sum (f := fun s => adds k α s (minimal F) w) (fun _ _ => Nat.zero_le _)
          (mem_range.2 (Nat.lt_succ_self m))
      exact pets_le_div (by omega) hm.1 (h3.trans h4) (hA m hm.1 (by omega))
    unfold petalBound
    calc w.count true ≤ ∑ m ∈ Icc 1 (k - 1), pets k α m (minimal F) w := h1
      _ ≤ (Icc 1 (k - 1)).card • (Fintype.card L / α) := sum_le_card_nsmul _ _ _ h2
      _ = (k - 1) * (Fintype.card L / α) := by
          rw [Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
      _ ≤ (k - 1) * Fintype.card L / α := Nat.mul_div_le_mul_div_assoc _ _ _

end Path

/-! ## Counting prefix-free sets of branch words -/

-- HINT: `cases b <;> simp [truePos]`.
@[blueprint "aux:spars-zero-mem-true-pos"
  (statement := /-- Position $0$ is a petal position of $b\,w$ iff $b$ is `true`. -/)]
lemma zero_mem_truePos_cons (b : Bool) (w : List Bool) : 0 ∈ truePos (b :: w) ↔ b = true := by
  cases b <;> simp [truePos]

-- HINT: `cases b <;> simp [truePos]`.
@[blueprint "aux:spars-succ-mem-true-pos"
  (statement := /-- Position $t+1$ is a petal position of $b\,w$ iff $t$ is one of $w$. -/)]
lemma succ_mem_truePos_cons (b : Bool) (w : List Bool) (t : ℕ) :
    t + 1 ∈ truePos (b :: w) ↔ t ∈ truePos w := by
  cases b <;> simp [truePos]

-- HINT: induction on `w`. `nil`: `simp [truePos]`. `cons b w ih`: `cases b`. For `false`:
-- `simp [truePos, ih]` (`Finset.card_map`). For `true`: `truePos (true :: w) =
-- insert 0 ((truePos w).map _)` (`simp [truePos]`), `Finset.card_insert_of_notMem` (no
-- successor is `0`: `simp`), `Finset.card_map`, `ih`, and `List.count_cons_self`.
@[blueprint "aux:spars-card-true-pos"
  (statement := /-- The number of petal positions of a word is its number of entries
    `true`. -/)]
lemma card_truePos (w : List Bool) : (truePos w).card = w.count true := by
  induction w with
  | nil => simp [truePos]
  | cons b w ih =>
    cases b with
    | false => simp [truePos, ih]
    | true =>
      have h : truePos (true :: w) =
          insert 0 ((truePos w).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        simp [truePos]
      rw [h, Finset.card_insert_of_notMem (by simp), Finset.card_map, ih]
      simp

-- HINT: induction on `w`. `nil`: `simp [truePos]`. `cons b w ih`: `intro t ht`; `cases t`:
-- `0 < (b :: w).length` by `simp`; for `t + 1` use `succ_mem_truePos_cons` to get
-- `t ∈ truePos w`, then `ih` (`Finset.mem_range`, `List.length_cons`, `omega`).
@[blueprint "aux:spars-true-pos-subset-range"
  (statement := /-- The petal positions of a word $w$ are less than the length of $w$. -/)]
lemma truePos_subset_range (w : List Bool) : truePos w ⊆ range w.length := by
  induction w with
  | nil => simp [truePos]
  | cons b w ih =>
    intro t ht
    cases t with
    | zero => simp
    | succ t =>
      rw [succ_mem_truePos_cons] at ht
      have := ih ht
      simp only [mem_range, List.length_cons] at this ⊢
      omega

-- HINT: induction on `w` generalizing `w'`. `nil`: `⟨w', rfl⟩`. `cons b w ih`: `cases w'`
-- (`nil`: `simp at hlen`). For `b' :: w'`: `b = b'` from `zero_mem_truePos_cons` on both sides
-- of `h` (`cases b <;> cases b' <;> simp_all`); `truePos w = truePos w'` by `ext t` and
-- `succ_mem_truePos_cons` with `h`; `ih` gives `w' = w ++ v`; `⟨v, by rw [hv, hb]; rfl⟩`.
@[blueprint "aux:spars-exists-append-of-true-pos-eq"
  (statement := /-- If two words have the same set of petal positions, the shorter one is a
    prefix of the longer one. -/)]
lemma exists_append_of_truePos_eq (w w' : List Bool) (h : truePos w = truePos w')
    (hlen : w.length ≤ w'.length) : ∃ v, w' = w ++ v := by
  induction w generalizing w' with
  | nil => exact ⟨w', rfl⟩
  | cons b w ih =>
    cases w' with
    | nil => simp at hlen
    | cons b' w' =>
      have hb : b = b' := by
        have h1 := zero_mem_truePos_cons b w
        have h2 := zero_mem_truePos_cons b' w'
        rw [h] at h1
        rw [h1] at h2
        cases b <;> cases b' <;> simp_all
      have htp : truePos w = truePos w' := by
        ext t
        have h1 := succ_mem_truePos_cons b w t
        have h2 := succ_mem_truePos_cons b' w' t
        rw [h] at h1
        rw [h1] at h2
        exact h2
      have hlen' : w.length ≤ w'.length := by simpa using hlen
      obtain ⟨v, hv⟩ := ih w' htp hlen'
      exact ⟨v, by rw [hv, hb]; rfl⟩

-- HINT: `rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := range (P + 1))]` (maps
-- to: `Finset.mem_filter`, `Finset.mem_range`, `Nat.lt_succ_of_le`); `Finset.sum_congr rfl`:
-- for `j ≤ P` the fiber `{S ∈ filter .. | S.card = j}` is `(range D).powersetCard j` (`ext S`,
-- `Finset.mem_powersetCard`, `Finset.mem_powerset`), of card `D.choose j` (`card_powersetCard`).
@[blueprint "aux:spars-card-powerset-filter"
  (statement := /-- The number of subsets of $\{0,\dots,D-1\}$ with at most $P$ elements is
    $\sum_{j=0}^{P}\binom{D}{j}$. -/)]
lemma card_powerset_filter_card_le (D P : ℕ) :
    ((range D).powerset.filter fun S => S.card ≤ P).card =
      ∑ j ∈ range (P + 1), D.choose j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := range (P + 1))]
  · refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_range] at hj
    have hfiber : ((range D).powerset.filter fun S => S.card ≤ P).filter
        (fun S => S.card = j) = (range D).powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hsub, _⟩, hcard⟩
        exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨hsub, by omega⟩, hcard⟩
    rw [hfiber, Finset.card_powersetCard, Finset.card_range]
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter] at hS
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hS.2)

@[blueprint "aux:spars-ncard-le-of-prefix-free"
  (statement := /-- A prefix-free set of binary words of length at most $D$ with at most $P$
    entries `true` each is finite and has at most $\sum_{j=0}^{P}\binom{D}{j}$ elements: a word
    of such a set is determined by the set of positions of its entries `true`. -/)]
theorem ncard_le_of_prefixFree {W : Set (List Bool)} {D P : ℕ} (hlen : ∀ w ∈ W, w.length ≤ D)
    (hcnt : ∀ w ∈ W, w.count true ≤ P) (hpf : ∀ w ∈ W, ∀ v, w ++ v ∈ W → v = []) :
    W.Finite ∧ W.ncard ≤ ∑ j ∈ range (P + 1), D.choose j := by
  /-- Step 1: the positions of the entries \texttt{true} form a subset of $\{0,\dots,D-1\}$
  with at most $P$ elements. -/
  have hmaps : ∀ w ∈ W, truePos w ∈
      (↑((range D).powerset.filter fun S => S.card ≤ P) : Set (Finset ℕ)) := by
    intro w hw
    rw [mem_coe, mem_filter, mem_powerset]
    exact ⟨(truePos_subset_range w).trans (range_subset_range.2 (hlen w hw)),
      (card_truePos w).le.trans (hcnt w hw)⟩
  /-- Step 2: this map is injective on a prefix-free set. -/
  have hinj : Set.InjOn truePos W := by
    intro w hw w' hw' heq
    rcases le_total w.length w'.length with hle | hle
    · obtain ⟨v, rfl⟩ := exists_append_of_truePos_eq w w' heq hle
      rw [hpf w hw v hw', List.append_nil]
    · obtain ⟨v, rfl⟩ := exists_append_of_truePos_eq w' w heq.symm hle
      rw [hpf w' hw' v hw, List.append_nil]
  /-- Step 3: count the subsets. -/
  have hfin : W.Finite := Set.Finite.of_injOn hmaps hinj (finite_toSet _)
  refine ⟨hfin, ?_⟩
  calc W.ncard
      ≤ (↑((range D).powerset.filter fun S => S.card ≤ P) : Set (Finset ℕ)).ncard :=
        Set.ncard_le_ncard_of_injOn truePos hmaps hinj (finite_toSet _)
    _ = ((range D).powerset.filter fun S => S.card ≤ P).card := Set.ncard_coe_finset _
    _ = ∑ j ∈ range (P + 1), D.choose j := card_powerset_filter_card_le D P

/-! ## The number of leaves -/

section Leaves

variable {L : Type*} [Fintype L] [LinearOrder L]
variable {k α : ℕ}

@[blueprint "aux:spars-prefix-free-leaf-words"
  (statement := /-- Different leaves are not ancestors of each other: the set of branch words
    of the leaves is prefix-free. -/)]
theorem prefixFree_leafWords (k α : ℕ) (F : Finset (Finset L)) :
    ∀ w ∈ leafWords k α F, ∀ v, w ++ v ∈ leafWords k α F → v = [] := by
  rintro w ⟨G₁, hrun₁, hleaf₁⟩ v ⟨G₂, hrun₂, -⟩
  rw [run_append, hrun₁] at hrun₂
  cases v with
  | nil => rfl
  | cons b v => simp [run_cons_of_isLeaf hleaf₁] at hrun₂

@[blueprint "lem:quantipz-leaves"
  (statement := /-- \emph{(Number of leaves; Q5.)} Let $k\ge2$, $\alpha\ge2$, and let $F$ be
    any formula over $u$ literals. The branching tree $\mathcal T(F,\alpha)$ is finite and has
    at most $\sum_{j=0}^{P_0}\binom{D_0}{j}$ leaves, where $D_0=u(4\alpha)^{p-1}$,
    $p=2^{k-2}$, and $P_0=\lfloor(k-1)u/\alpha\rfloor$: a leaf is determined by the positions
    of the petal steps on its path. -/)]
theorem card_leafWords_le (hk : 2 ≤ k) (hα : 2 ≤ α) (F : Finset (Finset L)) :
    (leafWords k α F).Finite ∧
      (leafWords k α F).ncard ≤
        ∑ j ∈ range (petalBound k α (Fintype.card L) + 1),
          (pathBound k α (Fintype.card L)).choose j :=
  ncard_le_of_prefixFree (fun _ hw => (path_bounds hk hα F hw).1)
    (fun _ hw => (path_bounds hk hα F hw).2) (prefixFree_leafWords k α F)

end Leaves

/-! ## Examples (checked by `decide`) -/

section Examples

/-- On the path `1` of the complete graph on four literals, one petal step adds three sets of
size one. -/
example : adds 2 2 1 (univ.powersetCard 2 : Finset (Finset (Fin 4))) [true] = 3 ∧
    pets 2 2 1 (univ.powersetCard 2 : Finset (Finset (Fin 4))) [true] = 1 := by decide

/-- On the path `00` two hearts of size one are added; the bounds are `D₀ = 4`, `P₀ = 2`, and
the three leaves are fewer than `1 + 4 + 6 = 11`. -/
example : adds 2 2 1 (univ.powersetCard 2 : Finset (Finset (Fin 4))) [false, false] = 2 ∧
    pathBound 2 2 4 = 4 ∧ petalBound 2 2 4 = 2 ∧
    ∑ j ∈ range (petalBound 2 2 4 + 1), (pathBound 2 2 4).choose j = 11 := by decide

/-- The positions of the petal steps of a branch word. -/
example : truePos [false, true, true, false] = {1, 2} := by decide

end Examples

end TC0SubExp.Sparsification
