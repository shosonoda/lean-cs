import TC0SubExp.Proof.Threshold

/-!
# The threshold toolkit of PTK, part 2 (generic fact G3: congruence, permutation)

Theorem module on the definitions of `TC0SubExp.Defs.PTK`, continuing `Proof/Threshold.lean`.
All sequents carry a list `Γ` of side formulas in the antecedent ("congruence under the literals
`X = a`"); `g = sizeList Γ`.

* `PTK.derivesAll_thr_congr_append` (core, dag-like): from derivations of `f x, Γ ⟹ g x` for the
  entries `x` of a list `l` and a family `thr i X, Γ ⟹ thr i Y` (`i < J`), the family
  `thr i (l.map f ++ X), Γ ⟹ thr i (l.map g ++ Y)` (`i < J`).
* `Derives.thr_congr_map`, `Derives.thr_congr` (monotone congruence of `thr`): from
  `A_k, Γ ⟹ B_k` derive `thr j As, Γ ⟹ thr j Bs`, size `∑ s_k + 120 (|As| + |Bs| + g + 1)^5`.
* `Derives.neg_congr`: from `A, Γ ⟹ B` derive `¬B, Γ ⟹ ¬A`.
* `Derives.subst_congr` (`lem:countcongruence`, formula congruence): if `θ v, Γ ⟹ θ' v` and
  `θ' v, Γ ⟹ θ v` are derivable (size `s`) for the variables of `C`, then
  `C.subst θ, Γ ⟹ C.subst θ'` and its converse are derivable with size
  `|C| s + 3840 |C|^6 (M (g + 1))^5`, where `M` bounds the sizes of the `θ v`, `θ' v`.
* Permutation: `Derives.thr_swap` (adjacent transposition, size `330 (n+1)^3`),
  `Derives.thr_prefix_congr`, `Derives.thr_perm` (`thr j As ⟹ thr j Bs` for a permutation `Bs`
  of `As`, size `2622 (n+1)^6`, by insertion: `derivesAll_thr_middle`, `derivesAll_thr_perm`).
* Append: `Derives.thr_append` (`thr i As, thr j Bs ⟹ thr (i + j) (As ++ Bs)`) and
  `Derives.thr_append_split` (`thr (i + j + 1) (As ++ Bs) ⟹ thr (i + 1) As, thr (j + 1) Bs`),
  both of size `246 (n+1)^5`.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp

universe u v

open Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s t L : ℕ} {A B : Formula V}
  {Γ Δ : List (Formula V)}

/-! ### The family of congruence sequents -/

/-- The sequent `thr i As, Γ ⟹ thr i Bs`. -/
@[blueprint "def:thr-cong-seq"
  (statement := /-- The \emph{congruence sequent} of index $i$ of two lists $\mathbf A$,
    $\mathbf B$ with side formulas $\Gamma$ is
    $T_i(\mathbf A),\Gamma\Rightarrow T_i(\mathbf B)$. -/)]
def congSeq (Γ As Bs : List (Formula V)) (i : ℕ) : Sequent V := thr i As :: Γ ⟹ [thr i Bs]

/-- The list of the sequents `thr i As, Γ ⟹ thr i Bs`, `i < J`. -/
@[blueprint "def:thr-cong-list"
  (statement := /-- The list of the congruence sequents of indices $i<J$ of $\mathbf A$,
    $\mathbf B$ with side formulas $\Gamma$. -/)]
def congList (Γ As Bs : List (Formula V)) (J : ℕ) : List (Sequent V) :=
  (List.range J).map (congSeq Γ As Bs)

-- HINT: `unfold congList`; `exact List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩`.
@[blueprint "aux:thr-cong-list-mem"
  (statement := /-- For $i<J$, the congruence sequent of index $i$ is in the list of those of
    indices $<J$. -/)]
lemma mem_congList {Γ As Bs : List (Formula V)} {J i : ℕ} (h : i < J) :
    congSeq Γ As Bs i ∈ congList Γ As Bs J := by
  unfold congList
  exact List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩

-- HINT: `unfold congList at h`; `obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h`;
-- `exact ⟨i, List.mem_range.1 hi, rfl⟩`.
@[blueprint "aux:thr-cong-list-exists"
  (statement := /-- Every sequent of the list of the congruence sequents of indices $<J$ is the
    congruence sequent of some index $i<J$. -/)]
lemma exists_of_mem_congList {Γ As Bs : List (Formula V)} {J : ℕ} {Q : Sequent V}
    (h : Q ∈ congList Γ As Bs J) : ∃ i, i < J ∧ Q = congSeq Γ As Bs i := by
  unfold congList at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact ⟨i, List.mem_range.1 hi, rfl⟩

-- HINT: `simp [congList]` (`List.length_map`, `List.length_range`).
@[blueprint "aux:thr-cong-list-length"
  (statement := /-- The list of the congruence sequents of indices $<J$ has $J$ entries. -/)]
lemma length_congList (Γ As Bs : List (Formula V)) (J : ℕ) :
    (congList Γ As Bs J).length = J := by
  simp [congList]

/-! ### Congruence of the threshold connective -/

-- HINT: with `N = nA + nB + g`:
-- `24 * (2 * (nA + nB) + g + 3) ≤ 24 * (2 * N + 3) ≤ 72 * (N + 1) ^ 3`
-- by `two_mul_add_three_le N`, and `(nB + 1) ^ 3 ≤ (N + 1) ^ 3` by
-- `Nat.pow_le_pow_left (by omega) 3`; then `omega`.
@[blueprint "aux:thr-congr-size"
  (statement := /-- For natural numbers $n_A,n_B,g$:
    $24\,(2(n_A+n_B)+g+3)+48\,(n_B+1)^3\le120\,(n_A+n_B+g+1)^3$. -/)]
lemma thrCongr_size_le (nA nB g : ℕ) :
    24 * (2 * (nA + nB) + g + 3) + 48 * (nB + 1) ^ 3 ≤ 120 * (nA + nB + g + 1) ^ 3 := by
  have hN : 2 * (nA + nB) + g + 3 ≤ 3 * (nA + nB + g + 1) := by omega
  have hN1 : 1 ≤ nA + nB + g + 1 := by omega
  have hNle : nA + nB + g + 1 ≤ (nA + nB + g + 1) ^ 3 := by
    have h2 : 1 ≤ (nA + nB + g + 1) ^ 2 := by
      have := pow_pos (show 0 < nA + nB + g + 1 by omega) 2
      omega
    calc nA + nB + g + 1 = (nA + nB + g + 1) * 1 := by ring
      _ ≤ (nA + nB + g + 1) * (nA + nB + g + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (Nat.zero_le _)
      _ = (nA + nB + g + 1) ^ 3 := by ring
  have h1 : 24 * (2 * (nA + nB) + g + 3) ≤ 72 * (nA + nB + g + 1) ^ 3 := by
    nlinarith [hN, hNle]
  have h2 : (nB + 1) ^ 3 ≤ (nA + nB + g + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  nlinarith [h1, h2]

@[blueprint "aux:thr-congr-step"
  (statement := /-- \emph{Congruence, one more argument.} Let $\mathcal H$ contain
    $A,\Gamma\Rightarrow B$ and the congruence sequents
    $T_k(\mathbf A),\Gamma\Rightarrow T_k(\mathbf B)$ for $k\le i$, and let $d$ bound the depths
    of $T(A,\mathbf A)$, $T(B,\mathbf B)$ and $\Gamma$. Then
    $\mathsf{PTK}[d,\ 120\,(|A,\mathbf A|+|B,\mathbf B|+|\Gamma|+1)^3]\vdash_{\mathcal H}
    T_i(A,\mathbf A),\Gamma\Rightarrow T_i(B,\mathbf B)$. -/)]
theorem thrCongr_step {H : Set (Sequent V)} (Γ : List (Formula V)) (A B : Formula V)
    (As Bs : List (Formula V)) (i : ℕ) {d : ℕ} (hAB : (A :: Γ ⟹ [B]) ∈ H)
    (hH : ∀ k, k ≤ i → congSeq Γ As Bs k ∈ H) (hdA : depthList (A :: As) + 1 ≤ d)
    (hdB : depthList (B :: Bs) + 1 ≤ d) (hΓ : depthList Γ ≤ d) :
    Derives H d (120 * (sizeList (A :: As) + sizeList (B :: Bs) + sizeList Γ + 1) ^ 3)
      (congSeq Γ (A :: As) (B :: Bs) i) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (sizeList (A :: As) + sizeList (B :: Bs)) + sizeList Γ + 3 :=
    ⟨_, rfl⟩
  have hsz := thrCongr_size_le (sizeList (A :: As)) (sizeList (B :: Bs)) (sizeList Γ)
  cases i with
  | zero =>
    /-- $i=0$: the initial sequent $\Rightarrow T_0(B,\mathbf B)$, weakened. -/
    have h0 : Derives H d L ([] ⟹ [thr 0 (B :: Bs)]) :=
      (Derives.thr_zero (B :: Bs)).mono_bounds hdB (by seq_arith)
    have h1 : Derives H d (L + L) (thr 0 (A :: As) :: Γ ⟹ [thr 0 (B :: Bs)]) :=
      h0.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds le_rfl (by seq_arith)
  | succ i =>
    /-- $i+1$: threshold left on $T_{i+1}(A,\mathbf A)$. First premise: the hypothesis for
    $i+1$ and $T_{i+1}(\mathbf B)\Rightarrow T_{i+1}(B,\mathbf B)$. Second premise: the
    hypotheses $A,\Gamma\Rightarrow B$ and for $i$, cut against
    $B,T_i(\mathbf B)\Rightarrow T_{i+1}(B,\mathbf B)$. -/
    have e1 : Derives H d L (thr (i + 1) As :: Γ ⟹ [thr (i + 1) Bs]) :=
      Derives.hyp_le (hH (i + 1) le_rfl) (by seq_arith) (by seq_arith)
    have e0 : Derives H d L (thr i As :: Γ ⟹ [thr i Bs]) :=
      Derives.hyp_le (hH i (Nat.le_succ i)) (by seq_arith) (by seq_arith)
    have eAB : Derives H d L (A :: Γ ⟹ [B]) :=
      Derives.hyp_le hAB (by seq_arith) (by seq_arith)
    have w : Derives H d (48 * (sizeList (B :: Bs) + 1) ^ 3)
        ([thr (i + 1) Bs] ⟹ [thr (i + 1) (B :: Bs)]) :=
      (Derives.thr_cons_weaken B Bs i).mono_bounds hdB le_rfl
    have c : Derives H d (5 * (2 * sizeList (B :: Bs) + 3))
        ([B, thr i Bs] ⟹ [thr (i + 1) (B :: Bs)]) :=
      (Derives.thr_cons_intro B Bs i).mono_bounds hdB le_rfl
    have p1 : Derives H d (L + 48 * (sizeList (B :: Bs) + 1) ^ 3 + 5 * L)
        (thr (i + 1) As :: Γ ⟹ [thr (i + 1) (B :: Bs)]) :=
      e1.cut_le (Γ₁ := thr (i + 1) As :: Γ) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [thr (i + 1) (B :: Bs)]) w (List.Subset.refl _) (List.nil_subset _)
        (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    have q1 : Derives H d (L + 5 * (2 * sizeList (B :: Bs) + 3) + 5 * L)
        (thr i Bs :: A :: Γ ⟹ [thr (i + 1) (B :: Bs)]) :=
      eAB.cut_le (Γ₁ := A :: Γ) (Δ₁ := []) (Γ₂ := [thr i Bs]) (Δ₂ := [thr (i + 1) (B :: Bs)]) c
        (List.subset_cons_self _ _) (by simp) (List.nil_subset _) (List.Subset.refl _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    have q2 : Derives H d (L + (L + 5 * (2 * sizeList (B :: Bs) + 3) + 5 * L) + 5 * L)
        (A :: thr i As :: Γ ⟹ [thr (i + 1) (B :: Bs)]) :=
      e0.cut_le (Γ₁ := thr i As :: Γ) (Δ₁ := []) (Γ₂ := A :: Γ)
        (Δ₂ := [thr (i + 1) (B :: Bs)]) q1 (List.subset_cons_self _ _)
        (List.cons_subset_cons A (List.subset_cons_self _ _)) (List.nil_subset _)
        (List.Subset.refl _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    have r : Derives H d (L + 48 * (sizeList (B :: Bs) + 1) ^ 3 + 5 * L +
          (L + (L + 5 * (2 * sizeList (B :: Bs) + 3) + 5 * L) + 5 * L) + L)
        (thr (i + 1) (A :: As) :: Γ ⟹ [thr (i + 1) (B :: Bs)]) :=
      Derives.rule₂_le (.thrL i A As Γ [thr (i + 1) (B :: Bs)]) rfl rfl p1 q2 (by seq_arith)
        (by seq_arith)
    exact r.mono_bounds le_rfl (by seq_arith)

-- HINT: `(m + 1) * X = m * X + X` (`Nat.add_mul`, `Nat.one_mul`) for
-- `X = J * (120 * (N + 1) ^ 3)`, and `m * (J * (120 * (N' + 1) ^ 3)) ≤ m * X` by
-- `Nat.mul_le_mul_left` three times with `Nat.pow_le_pow_left (by omega) 3`; then `omega`.
@[blueprint "aux:thr-congr-family-size"
  (statement := /-- For natural numbers with $N'\le N$:
    $s+Z+m\,J\,120(N'+1)^3+t+J\,120(N+1)^3\le s+(t+Z)+(m+1)\,J\,120(N+1)^3$. -/)]
lemma thrCongr_family_size (s tAB Z m J N' N : ℕ) (h : N' ≤ N) :
    s + Z + m * (J * (120 * (N' + 1) ^ 3)) + tAB + J * (120 * (N + 1) ^ 3) ≤
      s + (tAB + Z) + (m + 1) * (J * (120 * (N + 1) ^ 3)) := by
  have hpow : (N' + 1) ^ 3 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : m * (J * (120 * (N' + 1) ^ 3)) ≤ m * (J * (120 * (N + 1) ^ 3)) :=
    Nat.mul_le_mul_left m (Nat.mul_le_mul_left J (Nat.mul_le_mul_left 120 hpow))
  have h2 : (m + 1) * (J * (120 * (N + 1) ^ 3)) =
      m * (J * (120 * (N + 1) ^ 3)) + J * (120 * (N + 1) ^ 3) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

@[blueprint "lem:thr-congr-family"
  (statement := /-- \emph{Congruence of thresholds, all indices at once.} Let
    $l=(x_1,\dots,x_m)$ be a list, $f,g$ maps from its entries to formulas, with
    $\mathsf{PTK}[d,t_x]\vdash_{\mathcal H}f(x),\Gamma\Rightarrow g(x)$ for every $x\in l$, and
    let one derivation of depth $\le d$ and size $\le s$ contain the sequents
    $T_i(X),\Gamma\Rightarrow T_i(Y)$, $i<J$. If $d$ bounds the depths of all the formulas
    involved, then one derivation of depth $\le d$ and size at most
    $s+\sum_x t_x+m\cdot J\cdot120\,(|f(l),X|+|g(l),Y|+|\Gamma|+1)^3$ contains the sequents
    $T_i(f(l),X),\Gamma\Rightarrow T_i(g(l),Y)$, $i<J$. -/)]
theorem derivesAll_thr_congr_append {ι : Type*} (l : List ι) (f g : ι → Formula V) (t : ι → ℕ)
    (Γ X Y : List (Formula V)) (J : ℕ) {d s : ℕ}
    (h : ∀ x ∈ l, Derives hyps d (t x) (f x :: Γ ⟹ [g x]))
    (hXY : DerivesAll hyps d s (congList Γ X Y J))
    (hdA : depthList (l.map f ++ X) + 1 ≤ d) (hdB : depthList (l.map g ++ Y) + 1 ≤ d)
    (hΓ : depthList Γ ≤ d) :
    DerivesAll hyps d
      (s + (l.map t).sum + l.length * (J * (120 *
        (sizeList (l.map f ++ X) + sizeList (l.map g ++ Y) + sizeList Γ + 1) ^ 3)))
      (congList Γ (l.map f ++ X) (l.map g ++ Y) J) := by
  /-- Induction on $l$: the family for $(x,l)$ is derived from the family for $l$ and the
  sequent $f(x),\Gamma\Rightarrow g(x)$, each derived once and used as hypotheses. -/
  induction l with
  | nil => exact hXY.mono_bounds le_rfl (by simp)
  | cons x l ih =>
    have hdA' : depthList (f x :: (l.map f ++ X)) + 1 ≤ d := hdA
    have hdB' : depthList (g x :: (l.map g ++ Y)) + 1 ≤ d := hdB
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by seq_arith) (by seq_arith)
    have fam := ih'.cons (h x (List.mem_cons_self ..))
    refine (fam.step (Qs := congList Γ (f x :: (l.map f ++ X)) (g x :: (l.map g ++ Y)) J)
      (t := 120 * (sizeList (f x :: (l.map f ++ X)) + sizeList (g x :: (l.map g ++ Y)) +
        sizeList Γ + 1) ^ 3) ?_).mono_bounds le_rfl ?_
    · intro Q hQ
      obtain ⟨i, hi, rfl⟩ := exists_of_mem_congList hQ
      exact thrCongr_step Γ (f x) (g x) (l.map f ++ X) (l.map g ++ Y) i
        (Or.inr (List.mem_cons_self ..))
        (fun k hk => Or.inr (List.mem_cons_of_mem _ (mem_congList (lt_of_le_of_lt hk hi))))
        hdA' hdB' hΓ
    · rw [length_congList]
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      exact thrCongr_family_size s (t x) ((l.map t).sum) l.length J
        (sizeList (l.map f ++ X) + sizeList (l.map g ++ Y) + sizeList Γ)
        (sizeList (f x :: (l.map f ++ X)) + sizeList (g x :: (l.map g ++ Y)) + sizeList Γ)
        (by seq_arith)

-- HINT: `have h := Nat.one_le_pow 5 (N + 1) (Nat.succ_pos N)` and
-- `N + 1 ≤ (N + 1) ^ 5` (`Nat.le_self_pow (by norm_num) (N + 1)`); then `omega`.
@[blueprint "aux:thr-lin-le-pow-five"
  (statement := /-- For every natural number $N$: $2N+5\le120\,(N+1)^5$. -/)]
lemma two_mul_add_five_le (N : ℕ) : 2 * N + 5 ≤ 120 * (N + 1) ^ 5 := by
  have h1 : 1 ≤ (N + 1) ^ 5 := Nat.one_le_pow 5 (N + 1) (Nat.succ_pos N)
  have h2 : N + 1 ≤ (N + 1) ^ 5 := Nat.le_self_pow (by norm_num) (N + 1)
  nlinarith [h1, h2]

-- HINT: with `c = (N + 1) ^ 3`: `(j + 1) * (g + 6) ≤ (N + 1) * (N + 6) ≤ (N + 1) * (120 * c)`
-- and `m * ((j + 1) * (120 * c)) ≤ N * ((N + 1) * (120 * c))` (`Nat.mul_le_mul`); the sum is
-- `(N + 1) * (N + 1) * (120 * c) = 120 * (N + 1) ^ 5` (`ring`).
@[blueprint "aux:thr-congr-total-size"
  (statement := /-- For natural numbers with $j\le m\le N$ and $g\le N$:
    $(j+1)(g+6)+Z+m\,(j+1)\,120(N+1)^3\le Z+120\,(N+1)^5$. -/)]
lemma thrCongr_total_size {j m g N : ℕ} (Z : ℕ) (hj : j ≤ m) (hm : m ≤ N) (hg : g ≤ N) :
    0 + (j + 1) * (g + 6) + Z + m * ((j + 1) * (120 * (N + 1) ^ 3)) ≤
      Z + 120 * (N + 1) ^ 5 := by
  have h1 : (j + 1) * (g + 6) ≤ (N + 1) * (N + 6) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : m * ((j + 1) * (120 * (N + 1) ^ 3)) ≤ N * ((N + 1) * (120 * (N + 1) ^ 3)) := by
    apply Nat.mul_le_mul
    · omega
    · exact Nat.mul_le_mul (by omega) (le_refl _)
  have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
  have hle4 : N + 1 ≤ (N + 1) ^ 4 := by
    calc N + 1 = (N + 1) ^ 1 := by ring
      _ ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hle2 : (N + 1) ^ 2 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hquad : (N + 1) * (N + 6) ≤ 120 * (N + 1) ^ 4 := by
    have heq : (N + 1) * (N + 6) = (N + 1) ^ 2 + 5 * (N + 1) := by ring
    rw [heq]
    nlinarith [hle4, hle2]
  have hpow : (N + 1) * (120 * (N + 1) ^ 3) = 120 * (N + 1) ^ 4 := by ring
  have hkey : (N + 1) * (N + 6) + N * ((N + 1) * (120 * (N + 1) ^ 3)) ≤ 120 * (N + 1) ^ 5 := by
    rw [hpow]
    have h5 : 120 * (N + 1) ^ 5 = 120 * (N + 1) ^ 4 * (N + 1) := by ring
    rw [h5]
    nlinarith [hquad, Nat.zero_le (120 * (N + 1) ^ 4)]
  have hmain : (j + 1) * (g + 6) + m * ((j + 1) * (120 * (N + 1) ^ 3)) ≤ 120 * (N + 1) ^ 5 :=
    (Nat.add_le_add h1 h2).trans hkey
  calc 0 + (j + 1) * (g + 6) + Z + m * ((j + 1) * (120 * (N + 1) ^ 3))
      = Z + ((j + 1) * (g + 6) + m * ((j + 1) * (120 * (N + 1) ^ 3))) := by ring
    _ ≤ Z + 120 * (N + 1) ^ 5 := Nat.add_le_add_left hmain Z

@[blueprint "aux:thr-congr-nil"
  (statement := /-- $\mathsf{PTK}[d,\ |\Gamma|+6]\vdash_{\mathcal H}
    T_{0,i}(),\Gamma\Rightarrow T_{0,i}()$ if $d\ge1$ bounds the depth of $\Gamma$ (a weakened
    identity). -/)]
theorem thrCongr_nil (Γ : List (Formula V)) (i : ℕ) {d : ℕ} (hd : 1 ≤ d) (hΓ : depthList Γ ≤ d) :
    Derives hyps d (sizeList Γ + 6) (congSeq Γ [] [] i) := by
  have a0 : Derives hyps d 3 ([thr i ([] : List (Formula V))] ⟹ [thr i []]) :=
    Derives.rule₀_le (.ax (thr i [])) rfl rfl (by seq_arith) (by seq_arith)
  have a1 := a0.weaken_le (L := sizeList Γ + 3) (Γ' := thr i [] :: Γ) (Δ' := [thr i []])
    (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
  exact a1.mono_bounds le_rfl (by omega)

@[blueprint "lem:thr-congr"
  (statement := /-- \emph{Congruence of the threshold connective (monotone form).} Let
    $l=(x_1,\dots,x_m)$ be a list and $f,g$ maps from its entries to formulas such that
    $\mathsf{PTK}[d,t_x]\vdash_{\mathcal H}f(x),\Gamma\Rightarrow g(x)$ for every $x\in l$, where
    $d$ bounds the depths of $T(f(l))$, $T(g(l))$ and $\Gamma$. Then for every $j$
    \[\mathsf{PTK}\Bigl[d,\ \sum_{x\in l}t_x+120\,(|f(l)|+|g(l)|+|\Gamma|+1)^5\Bigr]
    \vdash_{\mathcal H}T_j(f(l)),\Gamma\Rightarrow T_j(g(l)).\] -/)]
theorem Derives.thr_congr_map {ι : Type*} (l : List ι) (f g : ι → Formula V) (t : ι → ℕ)
    (Γ : List (Formula V)) (j : ℕ) {d : ℕ}
    (h : ∀ x ∈ l, Derives hyps d (t x) (f x :: Γ ⟹ [g x]))
    (hdA : depthList (l.map f) + 1 ≤ d) (hdB : depthList (l.map g) + 1 ≤ d)
    (hΓ : depthList Γ ≤ d) :
    Derives hyps d
      ((l.map t).sum + 120 * (sizeList (l.map f) + sizeList (l.map g) + sizeList Γ + 1) ^ 5)
      (thr j (l.map f) :: Γ ⟹ [thr j (l.map g)]) := by
  rcases Nat.lt_or_ge (l.map f).length j with hj | hj
  · /-- $j>m$: the initial sequent $T_j(f(l))\Rightarrow$, weakened. -/
    have h0 : Derives hyps d (sizeList (l.map f) + 2) ([thr j (l.map f)] ⟹ []) :=
      (Derives.thr_of_length_lt hj).mono_bounds hdA le_rfl
    have h1 := h0.weaken_le
      (L := sizeList (l.map f) + sizeList (l.map g) + sizeList Γ + 3)
      (Γ' := thr j (l.map f) :: Γ) (Δ' := [thr j (l.map g)]) (by simp) (List.nil_subset _)
      (by seq_arith) (by seq_arith)
    have := two_mul_add_five_le (sizeList (l.map f) + sizeList (l.map g) + sizeList Γ)
    exact h1.mono_bounds le_rfl (by omega)
  · /-- $j\le m$: the family of all indices $<j+1$, starting from the identities for the empty
    lists. -/
    have base : DerivesAll hyps d (0 + (congList Γ [] [] (j + 1)).length * (sizeList Γ + 6))
        (congList Γ [] [] (j + 1)) :=
      (derivesAll_nil (hyps := hyps) (d := d)).step fun Q hQ => by
        obtain ⟨i, -, rfl⟩ := exists_of_mem_congList hQ
        exact thrCongr_nil Γ i (by omega) hΓ
    rw [length_congList] at base
    have core := derivesAll_thr_congr_append l f g t Γ [] [] (j + 1) h base (by seq_arith)
      (by seq_arith) hΓ
    rw [List.append_nil, List.append_nil] at core
    have hm : l.length ≤ sizeList (l.map f) := by
      have := length_le_sizeList (l.map f)
      rwa [List.length_map] at this
    rw [List.length_map] at hj
    exact (core.derives (mem_congList (Nat.lt_succ_self j))).mono_bounds le_rfl
      (thrCongr_total_size _ hj (by omega) (by omega))

-- HINT: `List.map_fst_zip (Nat.le_of_eq h)` and `List.map_snd_zip (Nat.le_of_eq h.symm)`
-- (both take the length inequality as their only explicit argument).
@[blueprint "aux:thr-zip-map"
  (statement := /-- For two lists of the same length, the first and second components of the
    zipped list are the two lists. -/)]
lemma map_fst_snd_zip {α β : Type*} {l₁ : List α} {l₂ : List β} (h : l₁.length = l₂.length) :
    (l₁.zip l₂).map Prod.fst = l₁ ∧ (l₁.zip l₂).map Prod.snd = l₂ := by
  exact ⟨List.map_fst_zip (Nat.le_of_eq h), List.map_snd_zip (Nat.le_of_eq h.symm)⟩

@[blueprint "lem:thr-congr-forall"
  (statement := /-- \emph{Congruence of the threshold connective, two lists.} Let
    $\mathbf A=(A_1,\dots,A_m)$ and $\mathbf B=(B_1,\dots,B_m)$ with
    $\mathsf{PTK}[d,t(A_k,B_k)]\vdash_{\mathcal H}A_k,\Gamma\Rightarrow B_k$ for all $k$, where
    $d$ bounds the depths of $T(\mathbf A)$, $T(\mathbf B)$ and $\Gamma$. Then for every $j$
    \[\mathsf{PTK}\Bigl[d,\ \sum_k t(A_k,B_k)+120\,(|\mathbf A|+|\mathbf B|+|\Gamma|+1)^5\Bigr]
    \vdash_{\mathcal H}T_{m,j}(\mathbf A),\Gamma\Rightarrow T_{m,j}(\mathbf B).\] -/)]
theorem Derives.thr_congr {t : Formula V → Formula V → ℕ} {As Bs : List (Formula V)}
    (Γ : List (Formula V)) (j : ℕ) {d : ℕ}
    (h : List.Forall₂ (fun A B => Derives hyps d (t A B) (A :: Γ ⟹ [B])) As Bs)
    (hdA : depthList As + 1 ≤ d) (hdB : depthList Bs + 1 ≤ d) (hΓ : depthList Γ ≤ d) :
    Derives hyps d
      (((As.zip Bs).map fun p => t p.1 p.2).sum +
        120 * (sizeList As + sizeList Bs + sizeList Γ + 1) ^ 5)
      (thr j As :: Γ ⟹ [thr j Bs]) := by
  obtain ⟨hlen, hz⟩ := List.forall₂_iff_zip.1 h
  obtain ⟨e1, e2⟩ := map_fst_snd_zip hlen
  have key := Derives.thr_congr_map (hyps := hyps) (As.zip Bs) Prod.fst Prod.snd
    (fun p => t p.1 p.2) Γ j (fun p hp => hz hp) (by rw [e1]; exact hdA)
    (by rw [e2]; exact hdB) hΓ
  rwa [e1, e2] at key

@[blueprint "aux:thr-neg-congr"
  (statement := /-- \emph{Contravariance of negation.} From
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}A,\Gamma\Rightarrow B$ infer
    $\mathsf{PTK}[\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1),\ s+3(|A|+|B|+|\Gamma|+3)]
    \vdash_{\mathcal H}\neg B,\Gamma\Rightarrow\neg A$ (negation left, exchange, negation
    right). -/)]
theorem Derives.neg_congr (h : Derives hyps d s (A :: Γ ⟹ [B])) :
    Derives hyps (max d (max A.depth B.depth + 1))
      (s + 3 * (A.size + B.size + sizeList Γ + 3)) (neg B :: Γ ⟹ [neg A]) := by
  have hd := h.depth_le
  have h1 := h.negL
  have h2 := h1.weaken (Γ' := A :: neg B :: Γ) (Δ' := [])
    (by
      intro C hC
      simp only [List.mem_cons] at hC ⊢
      rcases hC with hC | hC | hC
      · exact Or.inr (Or.inl hC)
      · exact Or.inl hC
      · exact Or.inr (Or.inr hC)) (List.Subset.refl _)
  exact h2.negR.mono_bounds (by seq_arith) (by seq_arith)

/-! ### Congruence in an arbitrary formula context -/

-- HINT: with `K = M * (g + 1) ≥ 1`: `x + y + g + 3 ≤ 2 * a * M + g + 3 ≤ (2 * a + 3) * K` and
-- `(a + 1) ^ 6 ≥ a ^ 6 + 6 * a + 1` (so the right-hand side exceeds the left by at least
-- `3840 * (6 * a + 1) * K ^ 5 ≥ 3 * (2 * a + 3) * K`, as `K ≤ K ^ 5`); `Nat.add_mul` for
-- `(a + 1) * s`, then `nlinarith` with these facts (`Nat.pow_le_pow_left`, `Nat.le_self_pow`).
@[blueprint "aux:thr-subst-congr-size-neg"
  (statement := /-- For natural numbers with $M\ge1$ and $x,y\le aM$, with $K=M(g+1)$:
    $a\,s+3840\,a^6K^5+3(x+y+g+3)\le(a+1)\,s+3840\,(a+1)^6K^5$. -/)]
lemma substCongr_size_neg (a s M g x y : ℕ) (h1 : 1 ≤ M) (hx : x ≤ a * M) (hy : y ≤ a * M) :
    a * s + 3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3 * (x + y + g + 3) ≤
      (a + 1) * s + 3840 * (a + 1) ^ 6 * (M * (g + 1)) ^ 5 := by
  have hK1 : 1 ≤ M * (g + 1) := by
    have : 1 ≤ g + 1 := Nat.succ_le_succ (Nat.zero_le g)
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.1 h1) (by omega))
  have hK5 : M * (g + 1) ≤ (M * (g + 1)) ^ 5 := by
    have := Nat.le_self_pow (by norm_num : 5 ≠ 0) (M * (g + 1))
    simpa using this
  have hxy : x + y + g + 3 ≤ (2 * a + 3) * (M * (g + 1)) := by
    have hg : g + 3 ≤ 3 * (g + 1) := by omega
    have hM : 1 ≤ M := h1
    nlinarith [hx, hy, hg, Nat.zero_le a, Nat.zero_le g, Nat.zero_le M,
      Nat.zero_le (a * M), Nat.zero_le (g * M), Nat.zero_le (a * g)]
  have hpow : a ^ 6 + 6 * a + 1 ≤ (a + 1) ^ 6 := by
    have h : (a + 1) ^ 6 =
        a ^ 6 + 6 * a ^ 5 + 15 * a ^ 4 + 20 * a ^ 3 + 15 * a ^ 2 + 6 * a + 1 := by
      ring
    have h5 : a ≤ a ^ 5 := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha; simp
      · have := Nat.le_self_pow (by norm_num : 5 ≠ 0) a
        simpa using this
    nlinarith [h, h5, Nat.zero_le a]
  have hbig : 3840 * (6 * a + 1) * (M * (g + 1)) ^ 5 ≥ 3 * (2 * a + 3) * (M * (g + 1)) := by
    have h1' : 3 * (2 * a + 3) * (M * (g + 1)) ≤ 3 * (2 * a + 3) * (M * (g + 1)) ^ 5 := by
      have := Nat.mul_le_mul_left (3 * (2 * a + 3)) hK5
      simpa [Nat.mul_assoc] using this
    have h2' : 3 * (2 * a + 3) ≤ 3840 * (6 * a + 1) := by nlinarith [Nat.zero_le a]
    have h3' : 3 * (2 * a + 3) * (M * (g + 1)) ^ 5 ≤ 3840 * (6 * a + 1) * (M * (g + 1)) ^ 5 := by
      exact Nat.mul_le_mul_right _ h2'
    linarith
  have hmain : 3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3 * (x + y + g + 3) ≤
      3840 * (a + 1) ^ 6 * (M * (g + 1)) ^ 5 := by
    have hA : 3 * (x + y + g + 3) ≤ 3 * (2 * a + 3) * (M * (g + 1)) := by
      have := Nat.mul_le_mul_left 3 hxy
      linarith
    have hB : 3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3 * (2 * a + 3) * (M * (g + 1)) ≤
        3840 * (a + 1) ^ 6 * (M * (g + 1)) ^ 5 := by
      have h6 : 3840 * (a ^ 6 + 6 * a + 1) * (M * (g + 1)) ^ 5 ≤
          3840 * (a + 1) ^ 6 * (M * (g + 1)) ^ 5 := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3840 hpow)
      have hexp : 3840 * (a ^ 6 + 6 * a + 1) * (M * (g + 1)) ^ 5 =
          3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3840 * (6 * a + 1) * (M * (g + 1)) ^ 5 := by
        ring
      have hfin : 3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3 * (2 * a + 3) * (M * (g + 1)) ≤
          3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3840 * (6 * a + 1) * (M * (g + 1)) ^ 5 := by
        linarith [hbig]
      linarith [h6, hexp, hfin]
    linarith [hA, hB]
  have hfinal : a * s + (3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3 * (x + y + g + 3)) ≤
      a * s + (3840 * (a + 1) ^ 6 * (M * (g + 1)) ^ 5 + s) := by
    linarith [hmain]
  calc a * s + 3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3 * (x + y + g + 3)
      = a * s + (3840 * a ^ 6 * (M * (g + 1)) ^ 5 + 3 * (x + y + g + 3)) := by ring
    _ ≤ a * s + (3840 * (a + 1) ^ 6 * (M * (g + 1)) ^ 5 + s) := hfinal
    _ = (a + 1) * s + 3840 * (a + 1) ^ 6 * (M * (g + 1)) ^ 5 := by ring

-- HINT: induction on `As`: `nil` by `simp`; in the `cons A As ih` case
-- `simp only [List.map_cons, List.sum_cons, sizeList_cons]`, and
-- `have h := pow_add_pow_le (Nat.zero_le A.size) (Nat.zero_le (sizeList As)) (by norm_num : 6 ≠ 0)`
-- gives `A.size ^ 6 + sizeList As ^ 6 ≤ (A.size + sizeList As) ^ 6`; multiply by `3840 * K ^ 5`
-- (`Nat.mul_le_mul_right`, `Nat.mul_le_mul_left`), expand `Nat.add_mul` and add `ih`.
@[blueprint "aux:thr-subst-congr-size-sum"
  (statement := /-- For a list $\mathbf A$ of formulas and $s,K\in\mathbb N$:
    $\sum_{A\in\mathbf A}(|A|\,s+3840\,|A|^6K^5)\le|\mathbf A|\,s+3840\,|\mathbf A|^6K^5$. -/)]
lemma sum_map_substCongrSize_le (As : List (Formula V)) (s K : ℕ) :
    (As.map fun A => A.size * s + 3840 * A.size ^ 6 * K ^ 5).sum ≤
      sizeList As * s + 3840 * sizeList As ^ 6 * K ^ 5 := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.sum_cons, sizeList_cons]
    have h := pow_add_pow_le (Nat.zero_le A.size) (Nat.zero_le (sizeList As))
      (by norm_num : 6 ≠ 0)
    have hmul : 3840 * (A.size ^ 6 + sizeList As ^ 6) * K ^ 5 ≤
        3840 * (A.size + sizeList As) ^ 6 * K ^ 5 := by
      have := Nat.mul_le_mul_right (K ^ 5) (Nat.mul_le_mul_left 3840 h)
      simpa [Nat.mul_assoc] using this
    have hsum : (A.size * s + 3840 * A.size ^ 6 * K ^ 5) +
        (sizeList As * s + 3840 * sizeList As ^ 6 * K ^ 5) =
        (A.size + sizeList As) * s + 3840 * (A.size ^ 6 + sizeList As ^ 6) * K ^ 5 := by
      ring
    calc A.size * s + 3840 * A.size ^ 6 * K ^ 5 +
          (List.map (fun A => A.size * s + 3840 * A.size ^ 6 * K ^ 5) As).sum
        ≤ A.size * s + 3840 * A.size ^ 6 * K ^ 5 +
          (sizeList As * s + 3840 * sizeList As ^ 6 * K ^ 5) :=
          Nat.add_le_add_left ih _
      _ = (A.size + sizeList As) * s + 3840 * (A.size ^ 6 + sizeList As ^ 6) * K ^ 5 := hsum
      _ ≤ (A.size + sizeList As) * s + 3840 * (A.size + sizeList As) ^ 6 * K ^ 5 :=
          Nat.add_le_add_left hmul _

-- HINT: with `K = M * (g + 1)`: `x + y + g + 1 ≤ 2 * n * M + g + 1 ≤ 2 * (n + 1) * K`, so
-- `120 * (x + y + g + 1) ^ 5 ≤ 3840 * (n + 1) ^ 5 * K ^ 5` (`Nat.pow_le_pow_left`, `mul_pow`,
-- `2 ^ 5 = 32`), and `n ^ 6 + (n + 1) ^ 5 ≤ (n + 1) ^ 6` since
-- `(n + 1) ^ 6 = n * (n + 1) ^ 5 + (n + 1) ^ 5` and `n ^ 6 = n * n ^ 5 ≤ n * (n + 1) ^ 5`.
@[blueprint "aux:thr-subst-congr-size-thr"
  (statement := /-- For natural numbers with $M\ge1$ and $x,y\le nM$, with $K=M(g+1)$:
    $n\,s+3840\,n^6K^5+120\,(x+y+g+1)^5\le(n+1)\,s+3840\,(n+1)^6K^5$. -/)]
lemma substCongr_size_thr (n s M g x y : ℕ) (h1 : 1 ≤ M) (hx : x ≤ n * M) (hy : y ≤ n * M) :
    n * s + 3840 * n ^ 6 * (M * (g + 1)) ^ 5 + 120 * (x + y + g + 1) ^ 5 ≤
      (n + 1) * s + 3840 * (n + 1) ^ 6 * (M * (g + 1)) ^ 5 := by
  have hxy : x + y + g + 1 ≤ 2 * (n + 1) * (M * (g + 1)) := by
    have hg : g + 1 ≤ (g + 1) * M := by nlinarith [h1, Nat.zero_le g]
    nlinarith [hx, hy, hg, Nat.zero_le n, Nat.zero_le M, Nat.zero_le g]
  have hpow : (x + y + g + 1) ^ 5 ≤ (2 * (n + 1) * (M * (g + 1))) ^ 5 :=
    Nat.pow_le_pow_left hxy 5
  have hmain : 120 * (x + y + g + 1) ^ 5 ≤ 3840 * (n + 1) ^ 5 * (M * (g + 1)) ^ 5 := by
    have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
    have h2 : (2 * (n + 1) * (M * (g + 1))) ^ 5 = 32 * (n + 1) ^ 5 * (M * (g + 1)) ^ 5 := by
      rw [mul_pow, mul_pow, h32]
    calc 120 * (x + y + g + 1) ^ 5
        ≤ 120 * (2 * (n + 1) * (M * (g + 1))) ^ 5 := Nat.mul_le_mul_left _ hpow
      _ = 120 * (32 * (n + 1) ^ 5 * (M * (g + 1)) ^ 5) := by rw [h2]
      _ = 3840 * (n + 1) ^ 5 * (M * (g + 1)) ^ 5 := by ring
  have h6 : n ^ 6 + (n + 1) ^ 5 ≤ (n + 1) ^ 6 := by
    have h3 : n ^ 6 ≤ n * (n + 1) ^ 5 := by
      rw [show n ^ 6 = n * n ^ 5 from by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) 5)
    have h4 : (n + 1) ^ 6 = n * (n + 1) ^ 5 + (n + 1) ^ 5 := by ring
    omega
  have hK5 : (0 : ℕ) ≤ (M * (g + 1)) ^ 5 := Nat.zero_le _
  nlinarith [hmain, h6, hK5, Nat.zero_le s, Nat.zero_le n]

@[blueprint "lem:countcongruence"
  (statement := /-- \emph{Formula congruence.} Let $C$ be a formula over $V$,
    $\theta,\theta'\colon V\to\mathrm{Formula}(W)$ substitutions with $|\theta(v)|,
    |\theta'(v)|\le M$ ($M\ge1$) and $\mathrm{dp}(\theta(v)),\mathrm{dp}(\theta'(v))\le e$, and
    $\Gamma$ a list of side formulas of depth $\le d$. If for every variable $v$ of $C$
    \[\mathsf{PTK}[d,s]\vdash_{\mathcal H}\theta(v),\Gamma\Rightarrow\theta'(v)
    \quad\text{and}\quad
    \mathsf{PTK}[d,s]\vdash_{\mathcal H}\theta'(v),\Gamma\Rightarrow\theta(v),\]
    then, with $d'=\max(d,\mathrm{dp}(C)+e)$ and
    $s'=|C|\,s+3840\,|C|^6\,(M(|\Gamma|+1))^5$,
    \[\mathsf{PTK}[d',s']\vdash_{\mathcal H}C\theta,\Gamma\Rightarrow C\theta'
    \quad\text{and}\quad
    \mathsf{PTK}[d',s']\vdash_{\mathcal H}C\theta',\Gamma\Rightarrow C\theta.\] -/)]
theorem Derives.subst_congr {W : Type v} {hyps : Set (Sequent W)} (θ θ' : V → Formula W)
    (Γ : List (Formula W)) {d s M e : ℕ} (C : Formula V)
    (hθ : ∀ v ∈ C.vars, Derives hyps d s (θ v :: Γ ⟹ [θ' v]) ∧
      Derives hyps d s (θ' v :: Γ ⟹ [θ v]))
    (hM : ∀ v, (θ v).size ≤ M) (hM' : ∀ v, (θ' v).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ v, (θ v).depth ≤ e) (he' : ∀ v, (θ' v).depth ≤ e) (hΓ : depthList Γ ≤ d) :
    Derives hyps (max d (C.depth + e))
        (C.size * s + 3840 * C.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5)
        (C.subst θ :: Γ ⟹ [C.subst θ']) ∧
      Derives hyps (max d (C.depth + e))
        (C.size * s + 3840 * C.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5)
        (C.subst θ' :: Γ ⟹ [C.subst θ]) := by
  /-- Induction on $C$, both directions at once: each direction for $C$ uses one direction for
  each immediate subformula, once. -/
  induction C with
  | var v =>
    obtain ⟨f1, f2⟩ := hθ v (by simp)
    have hs : s ≤ (var v).size * s + 3840 * (var v).size ^ 6 * (M * (sizeList Γ + 1)) ^ 5 := by
      rw [size_var, Nat.one_mul]
      exact Nat.le_add_right _ _
    rw [subst_var, subst_var]
    exact ⟨f1.mono_bounds (le_max_left _ _) hs, f2.mono_bounds (le_max_left _ _) hs⟩
  | neg A ih =>
    /-- Negation: contravariance, applied to the opposite direction for $A$. -/
    obtain ⟨f1, f2⟩ := ih fun v hv => hθ v (by simpa using hv)
    have hdθ := depth_subst_le he A
    have hdθ' := depth_subst_le he' A
    have hsθ := size_subst_le hM h1 A
    have hsθ' := size_subst_le hM' h1 A
    have hs1 := substCongr_size_neg A.size s M (sizeList Γ) (A.subst θ').size (A.subst θ).size
      h1 hsθ' hsθ
    have hs2 := substCongr_size_neg A.size s M (sizeList Γ) (A.subst θ).size (A.subst θ').size
      h1 hsθ hsθ'
    rw [subst_neg, subst_neg, size_neg, depth_neg]
    exact ⟨f2.neg_congr.mono_bounds (by omega) hs1, f1.neg_congr.mono_bounds (by omega) hs2⟩
  | thr j As ih =>
    /-- Threshold: congruence of the threshold connective, applied to the same direction for
    the arguments. -/
    obtain ⟨D, hD⟩ : ∃ D, D = max d ((thr j As).depth + e) := ⟨_, rfl⟩
    have hAs : ∀ A ∈ As,
        Derives hyps D (A.size * s + 3840 * A.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5)
          (A.subst θ :: Γ ⟹ [A.subst θ']) ∧
        Derives hyps D (A.size * s + 3840 * A.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5)
          (A.subst θ' :: Γ ⟹ [A.subst θ]) := by
      intro A hA
      have hdA := depth_le_depthList hA
      obtain ⟨f1, f2⟩ := ih A hA fun v hv => hθ v (vars_subset_of_mem j hA hv)
      exact ⟨f1.mono_bounds (by seq_arith) le_rfl, f2.mono_bounds (by seq_arith) le_rfl⟩
    have hdθ := depthList_subst_le he As
    have hdθ' := depthList_subst_le he' As
    have hsθ := sizeList_subst_le hM h1 As
    have hsθ' := sizeList_subst_le hM' h1 As
    have k1 := Derives.thr_congr_map (hyps := hyps) As (Formula.subst θ) (Formula.subst θ')
      (fun A => A.size * s + 3840 * A.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5) Γ j
      (fun A hA => (hAs A hA).1) (by seq_arith) (by seq_arith) (by seq_arith)
    have k2 := Derives.thr_congr_map (hyps := hyps) As (Formula.subst θ') (Formula.subst θ)
      (fun A => A.size * s + 3840 * A.size ^ 6 * (M * (sizeList Γ + 1)) ^ 5) Γ j
      (fun A hA => (hAs A hA).2) (by seq_arith) (by seq_arith) (by seq_arith)
    have hsum := sum_map_substCongrSize_le As s (M * (sizeList Γ + 1))
    have hs1 := substCongr_size_thr (sizeList As) s M (sizeList Γ)
      (sizeList (As.map (Formula.subst θ))) (sizeList (As.map (Formula.subst θ'))) h1 hsθ hsθ'
    have hs2 := substCongr_size_thr (sizeList As) s M (sizeList Γ)
      (sizeList (As.map (Formula.subst θ'))) (sizeList (As.map (Formula.subst θ))) h1 hsθ' hsθ
    rw [subst_thr, subst_thr, size_thr]
    exact ⟨k1.mono_bounds hD.le ((Nat.add_le_add_right hsum _).trans hs1),
      k2.mono_bounds hD.le ((Nat.add_le_add_right hsum _).trans hs2)⟩

/-! ### Adjacent transposition of two arguments -/

@[blueprint "aux:thr-replace-head"
  (statement := /-- \emph{Replacing the first argument by a true formula.} With
    $n=|A,B,\mathbf C|$:
    $\mathsf{PTK}[\mathrm{dp}(A,B,\mathbf C)+1,\ 81\,(n+1)^3]\vdash_{\mathcal H}
    A,T_i(B,\mathbf C)\Rightarrow T_i(A,\mathbf C)$. -/)]
theorem Derives.thr_replace_head (A B : Formula V) (Cs : List (Formula V)) (i : ℕ) :
    Derives hyps (depthList (A :: B :: Cs) + 1) (81 * (sizeList (A :: B :: Cs) + 1) ^ 3)
      ([A, thr i (B :: Cs)] ⟹ [thr i (A :: Cs)]) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: B :: Cs) + 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: B :: Cs) + 1 := ⟨_, rfl⟩
  have hcube := two_mul_add_three_le (sizeList (A :: B :: Cs))
  have hB3 : (sizeList (B :: Cs) + 1) ^ 3 ≤ (sizeList (A :: B :: Cs) + 1) ^ 3 :=
    Nat.pow_le_pow_left (by seq_arith) 3
  cases i with
  | zero =>
    have h0 : Derives hyps D L ([] ⟹ [thr 0 (A :: Cs)]) :=
      (Derives.thr_zero (A :: Cs)).mono_bounds (by seq_arith) (by seq_arith)
    have h1 : Derives hyps D (L + L) ([A, thr 0 (B :: Cs)] ⟹ [thr 0 (A :: Cs)]) :=
      h0.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds (by seq_arith) (by seq_arith)
  | succ k =>
    /-- $T_{k+1}(B,\mathbf C)\Rightarrow T_k(\mathbf C)$ and
    $A,T_k(\mathbf C)\Rightarrow T_{k+1}(A,\mathbf C)$, cut on $T_k(\mathbf C)$. -/
    have p : Derives hyps D (48 * (sizeList (B :: Cs) + 1) ^ 3)
        ([thr (k + 1) (B :: Cs)] ⟹ [thr k Cs]) :=
      (Derives.thr_cons_pred B Cs k).mono_bounds (by seq_arith) le_rfl
    have c : Derives hyps D (5 * (2 * sizeList (A :: Cs) + 3))
        ([A, thr k Cs] ⟹ [thr (k + 1) (A :: Cs)]) :=
      (Derives.thr_cons_intro A Cs k).mono_bounds (by seq_arith) le_rfl
    have c' : Derives hyps D (5 * (2 * sizeList (A :: Cs) + 3) + L)
        ([thr k Cs, A] ⟹ [thr (k + 1) (A :: Cs)]) :=
      c.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have r : Derives hyps D
        (48 * (sizeList (B :: Cs) + 1) ^ 3 + (5 * (2 * sizeList (A :: Cs) + 3) + L) + 5 * L)
        ([A, thr (k + 1) (B :: Cs)] ⟹ [thr (k + 1) (A :: Cs)]) :=
      p.cut_le (Γ₁ := [thr (k + 1) (B :: Cs)]) (Δ₁ := []) (Γ₂ := [A])
        (Δ₂ := [thr (k + 1) (A :: Cs)]) c' (by simp) (by simp) (List.nil_subset _)
        (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    exact r.mono_bounds (by seq_arith) (by seq_arith)

@[blueprint "lem:thr-swap"
  (statement := /-- \emph{Adjacent transposition.} With $n=|A,B,\mathbf C|$, for every $j$:
    $\mathsf{PTK}[\mathrm{dp}(A,B,\mathbf C)+1,\ 330\,(n+1)^3]\vdash_{\mathcal H}
    T_j(A,B,\mathbf C)\Rightarrow T_j(B,A,\mathbf C)$. -/)]
theorem Derives.thr_swap (A B : Formula V) (Cs : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList (A :: B :: Cs) + 1) (330 * (sizeList (A :: B :: Cs) + 1) ^ 3)
      ([thr j (A :: B :: Cs)] ⟹ [thr j (B :: A :: Cs)]) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: B :: Cs) + 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: B :: Cs) + 1 := ⟨_, rfl⟩
  have hcube := two_mul_add_three_le (sizeList (A :: B :: Cs))
  have hB3 : (sizeList (B :: Cs) + 1) ^ 3 ≤ (sizeList (A :: B :: Cs) + 1) ^ 3 :=
    Nat.pow_le_pow_left (by seq_arith) 3
  have hA3 : (sizeList (A :: Cs) + 1) ^ 3 ≤ (sizeList (A :: B :: Cs) + 1) ^ 3 :=
    Nat.pow_le_pow_left (by seq_arith) 3
  cases j with
  | zero =>
    have h0 : Derives hyps D L ([] ⟹ [thr 0 (B :: A :: Cs)]) :=
      (Derives.thr_zero (B :: A :: Cs)).mono_bounds (by seq_arith) (by seq_arith)
    have h1 : Derives hyps D (L + L) ([thr 0 (A :: B :: Cs)] ⟹ [thr 0 (B :: A :: Cs)]) :=
      h0.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds (by seq_arith) (by seq_arith)
  | succ i =>
    /-- Threshold left on $T_{i+1}(A,B,\mathbf C)$; each of the two premises
    $T_{i+1}(B,\mathbf C)\Rightarrow R$ and $A,T_i(B,\mathbf C)\Rightarrow R$, with
    $R=T_{i+1}(B,A,\mathbf C)$, by threshold right from the cons rules. -/
    have l1 : Derives hyps D (5 * (2 * sizeList (B :: Cs) + 3))
        ([thr (i + 1) (B :: Cs)] ⟹ [thr (i + 1) Cs, B]) :=
      (Derives.thr_cons_left B Cs i).mono_bounds (by seq_arith) le_rfl
    have w1 : Derives hyps D (48 * (sizeList (A :: Cs) + 1) ^ 3)
        ([thr (i + 1) Cs] ⟹ [thr (i + 1) (A :: Cs)]) :=
      (Derives.thr_cons_weaken A Cs i).mono_bounds (by seq_arith) le_rfl
    have p1a : Derives hyps D
        (5 * (2 * sizeList (B :: Cs) + 3) + 48 * (sizeList (A :: Cs) + 1) ^ 3 + 5 * L)
        ([thr (i + 1) (B :: Cs)] ⟹ [B, thr (i + 1) (A :: Cs)]) :=
      l1.cut_le (Γ₁ := [thr (i + 1) (B :: Cs)]) (Δ₁ := [B]) (Γ₂ := [])
        (Δ₂ := [thr (i + 1) (A :: Cs)]) w1 (List.Subset.refl _) (List.nil_subset _) (by simp)
        (by simp) (by seq_arith) (by seq_arith) (by seq_arith)
    have p2 : Derives hyps D (48 * (sizeList (B :: Cs) + 1) ^ 3)
        ([thr (i + 1) (B :: Cs)] ⟹ [thr i Cs]) :=
      (Derives.thr_cons_pred B Cs i).mono_bounds (by seq_arith) le_rfl
    have w2 : Derives hyps D (48 * (sizeList (A :: Cs) + 1) ^ 3)
        ([thr i Cs] ⟹ [thr i (A :: Cs)]) :=
      (Derives.thr_cons_weaken' A Cs i).mono_bounds (by seq_arith) le_rfl
    have p1b : Derives hyps D
        (48 * (sizeList (B :: Cs) + 1) ^ 3 + 48 * (sizeList (A :: Cs) + 1) ^ 3 + 5 * L)
        ([thr (i + 1) (B :: Cs)] ⟹ [thr i (A :: Cs)]) :=
      p2.cut_le (Γ₁ := [thr (i + 1) (B :: Cs)]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [thr i (A :: Cs)]) w2 (List.Subset.refl _) (List.nil_subset _)
        (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    have p1 : Derives hyps D
        (5 * (2 * sizeList (B :: Cs) + 3) + 48 * (sizeList (A :: Cs) + 1) ^ 3 + 5 * L +
          (48 * (sizeList (B :: Cs) + 1) ^ 3 + 48 * (sizeList (A :: Cs) + 1) ^ 3 + 5 * L) + L)
        ([thr (i + 1) (B :: Cs)] ⟹ [thr (i + 1) (B :: A :: Cs)]) :=
      Derives.rule₂_le (.thrR i B (A :: Cs) [thr (i + 1) (B :: Cs)] []) rfl rfl p1a p1b
        (by seq_arith) (by seq_arith)
    have l2 : Derives hyps D (5 * (2 * sizeList (B :: Cs) + 3))
        ([thr i (B :: Cs)] ⟹ [thr i Cs, B]) :=
      (Derives.thr_cons_left' B Cs i).mono_bounds (by seq_arith) le_rfl
    have c2 : Derives hyps D (5 * (2 * sizeList (A :: Cs) + 3))
        ([A, thr i Cs] ⟹ [thr (i + 1) (A :: Cs)]) :=
      (Derives.thr_cons_intro A Cs i).mono_bounds (by seq_arith) le_rfl
    have c2' : Derives hyps D (5 * (2 * sizeList (A :: Cs) + 3) + L)
        ([thr i Cs, A] ⟹ [thr (i + 1) (A :: Cs)]) :=
      c2.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have p2a : Derives hyps D
        (5 * (2 * sizeList (B :: Cs) + 3) + (5 * (2 * sizeList (A :: Cs) + 3) + L) + 5 * L)
        ([A, thr i (B :: Cs)] ⟹ [B, thr (i + 1) (A :: Cs)]) :=
      l2.cut_le (Γ₁ := [thr i (B :: Cs)]) (Δ₁ := [B]) (Γ₂ := [A])
        (Δ₂ := [thr (i + 1) (A :: Cs)]) c2' (by simp) (by simp) (by simp) (by simp)
        (by seq_arith) (by seq_arith) (by seq_arith)
    have p2b : Derives hyps D (81 * (sizeList (A :: B :: Cs) + 1) ^ 3)
        ([A, thr i (B :: Cs)] ⟹ [thr i (A :: Cs)]) :=
      (Derives.thr_replace_head A B Cs i).mono_bounds hD.ge le_rfl
    have p2' : Derives hyps D
        (5 * (2 * sizeList (B :: Cs) + 3) + (5 * (2 * sizeList (A :: Cs) + 3) + L) + 5 * L +
          81 * (sizeList (A :: B :: Cs) + 1) ^ 3 + L)
        ([A, thr i (B :: Cs)] ⟹ [thr (i + 1) (B :: A :: Cs)]) :=
      Derives.rule₂_le (.thrR i B (A :: Cs) [A, thr i (B :: Cs)] []) rfl rfl p2a p2b
        (by seq_arith) (by seq_arith)
    have r := Derives.rule₂_le (L := L)
      (S := [thr (i + 1) (A :: B :: Cs)] ⟹ [thr (i + 1) (B :: A :: Cs)])
      (.thrL i A (B :: Cs) [] [thr (i + 1) (B :: A :: Cs)]) rfl rfl p1 p2' (by seq_arith)
      (by seq_arith)
    exact r.mono_bounds (by seq_arith) (by seq_arith)

/-! ### Families of congruence sequents: reflexivity, transposition, transitivity, prefixes -/

@[blueprint "aux:thr-derives-all-append"
  (statement := /-- If $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}L_1$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}L_2$ for two lists of sequents, then
    $\mathsf{PTK}[d,s_1+s_2]\vdash_{\mathcal H}L_1,L_2$. -/)]
theorem DerivesAll.append {Ps Qs : List (Sequent V)} {s₁ s₂ : ℕ} (h₁ : DerivesAll hyps d s₁ Ps)
    (h₂ : DerivesAll hyps d s₂ Qs) : DerivesAll hyps d (s₁ + s₂) (Ps ++ Qs) := by
  obtain ⟨π₁, hπ₁, hm₁, hd₁, hs₁⟩ := h₁
  obtain ⟨π₂, hπ₂, hm₂, hd₂, hs₂⟩ := h₂
  refine ⟨π₁ ++ π₂, hπ₁.append hπ₂, ?_, ?_, ?_⟩
  · intro Q hQ
    rcases List.mem_append.1 hQ with hQ | hQ
    · exact List.mem_append_left _ (hm₁ Q hQ)
    · exact List.mem_append_right _ (hm₂ Q hQ)
  · rw [Derivation.depth_append]
    exact max_le hd₁ hd₂
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs₁ hs₂

@[blueprint "aux:thr-family-refl"
  (statement := /-- One derivation of depth $\mathrm{dp}(\mathbf A)+1$ and size
    $J\,(2|\mathbf A|+3)$ contains the identities $T_i(\mathbf A)\Rightarrow T_i(\mathbf A)$,
    $i<J$. -/)]
theorem derivesAll_thr_refl (As : List (Formula V)) (J : ℕ) :
    DerivesAll hyps (depthList As + 1) (J * (2 * sizeList As + 3)) (congList [] As As J) := by
  have key := (derivesAll_nil (hyps := hyps) (d := depthList As + 1)).step
    (Qs := congList [] As As J) (t := 2 * sizeList As + 3) fun Q hQ => by
      obtain ⟨i, -, rfl⟩ := exists_of_mem_congList hQ
      exact Derives.rule₀_le (S := [thr i As] ⟹ [thr i As]) (.ax (thr i As)) rfl rfl
        (by seq_arith) (by seq_arith)
  rw [length_congList, Nat.zero_add] at key
  exact key

@[blueprint "aux:thr-family-swap"
  (statement := /-- One derivation of depth $\mathrm{dp}(A,B,\mathbf C)+1$ and size
    $J\cdot330\,(|A,B,\mathbf C|+1)^3$ contains the transposition sequents
    $T_i(A,B,\mathbf C)\Rightarrow T_i(B,A,\mathbf C)$, $i<J$. -/)]
theorem derivesAll_thr_swap (A B : Formula V) (Cs : List (Formula V)) (J : ℕ) :
    DerivesAll hyps (depthList (A :: B :: Cs) + 1) (J * (330 * (sizeList (A :: B :: Cs) + 1) ^ 3))
      (congList [] (A :: B :: Cs) (B :: A :: Cs) J) := by
  have key := (derivesAll_nil (hyps := hyps) (d := depthList (A :: B :: Cs) + 1)).step
    (Qs := congList [] (A :: B :: Cs) (B :: A :: Cs) J)
    (t := 330 * (sizeList (A :: B :: Cs) + 1) ^ 3) fun Q hQ => by
      obtain ⟨i, -, rfl⟩ := exists_of_mem_congList hQ
      exact Derives.thr_swap A B Cs i
  rw [length_congList, Nat.zero_add] at key
  exact key

@[blueprint "aux:thr-family-trans"
  (statement := /-- \emph{Transitivity for families.} If one derivation (depth $\le d$, size
    $\le s_1$) contains $T_i(\mathbf A)\Rightarrow T_i(\mathbf B)$, $i<J$, and another one
    (size $\le s_2$) contains $T_i(\mathbf B)\Rightarrow T_i(\mathbf C)$, $i<J$, then one
    derivation of size at most $s_1+s_2+J\cdot7\,(|\mathbf A|+|\mathbf B|+|\mathbf C|+3)$
    contains $T_i(\mathbf A)\Rightarrow T_i(\mathbf C)$, $i<J$ ($J$ cuts). -/)]
theorem derivesAll_thr_trans {As Bs Cs : List (Formula V)} {J s₁ s₂ : ℕ}
    (h₁ : DerivesAll hyps d s₁ (congList [] As Bs J))
    (h₂ : DerivesAll hyps d s₂ (congList [] Bs Cs J)) (hdA : depthList As + 1 ≤ d)
    (hdB : depthList Bs + 1 ≤ d) (hdC : depthList Cs + 1 ≤ d) :
    DerivesAll hyps d (s₁ + s₂ + J * (7 * (sizeList As + sizeList Bs + sizeList Cs + 3)))
      (congList [] As Cs J) := by
  have key : DerivesAll hyps d (s₁ + s₂ + (congList [] As Cs J).length *
      (7 * (sizeList As + sizeList Bs + sizeList Cs + 3))) (congList [] As Cs J) := by
    refine (h₁.append h₂).step fun Q hQ => ?_
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_congList hQ
    obtain ⟨L, hL⟩ : ∃ L, L = sizeList As + sizeList Bs + sizeList Cs + 3 := ⟨_, rfl⟩
    have e1 : Derives (hyps ∪ {P | P ∈ congList [] As Bs J ++ congList [] Bs Cs J}) d L
        ([thr i As] ⟹ [thr i Bs]) :=
      Derives.hyp_le (Or.inr (List.mem_append_left _ (mem_congList hi))) (by seq_arith)
        (by seq_arith)
    have e2 : Derives (hyps ∪ {P | P ∈ congList [] As Bs J ++ congList [] Bs Cs J}) d L
        ([thr i Bs] ⟹ [thr i Cs]) :=
      Derives.hyp_le (Or.inr (List.mem_append_right _ (mem_congList hi))) (by seq_arith)
        (by seq_arith)
    have c := e1.cut_le (Γ₁ := [thr i As]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr i Cs])
      (Γ := [thr i As]) (Δ := [thr i Cs]) (L := L) e2 (List.Subset.refl _) (List.nil_subset _)
      (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    exact c.mono_bounds le_rfl (by omega)
  rwa [length_congList] at key

-- HINT: induction on `P`: `nil` by `simp`; in the `cons A P ih` case
-- `simp only [List.map_cons, List.sum_cons, sizeList_cons]`, `have := size_pos A`, `omega`.
@[blueprint "aux:thr-prefix-ax-size"
  (statement := /-- For a list $P$ of formulas: $\sum_{A\in P}(2|A|+1)\le3\,|P|$, where $|P|$ is
    the sum of the sizes. -/)]
lemma sum_map_ax_size_le (P : List (Formula V)) :
    (P.map fun A => 2 * A.size + 1).sum ≤ 3 * sizeList P := by
  induction P with
  | nil => simp
  | cons A P ih =>
    simp only [List.map_cons, List.sum_cons, sizeList_cons]
    have := size_pos A
    omega

@[blueprint "aux:thr-family-prefix"
  (statement := /-- \emph{Prefix congruence for families.} If one derivation (depth $\le d$,
    size $\le s$) contains $T_i(X)\Rightarrow T_i(Y)$, $i<J$, and $d$ bounds the depths of
    $T(P,X)$ and $T(P,Y)$, then one derivation of size at most
    $s+3|P|+\mathrm{len}(P)\cdot J\cdot120\,(|P,X|+|P,Y|+1)^3$ contains
    $T_i(P,X)\Rightarrow T_i(P,Y)$, $i<J$. -/)]
theorem derivesAll_thr_prefix (P X Y : List (Formula V)) (J : ℕ) {d s : ℕ}
    (hXY : DerivesAll hyps d s (congList [] X Y J)) (hdA : depthList (P ++ X) + 1 ≤ d)
    (hdB : depthList (P ++ Y) + 1 ≤ d) :
    DerivesAll hyps d
      (s + 3 * sizeList P +
        P.length * (J * (120 * (sizeList (P ++ X) + sizeList (P ++ Y) + 1) ^ 3)))
      (congList [] (P ++ X) (P ++ Y) J) := by
  have hax : ∀ A ∈ P, Derives hyps d (2 * A.size + 1) (id A :: [] ⟹ [id A]) := by
    intro A hA
    have := depth_le_depthList hA
    exact (Derives.ax A).mono_bounds (by seq_arith) le_rfl
  have core := derivesAll_thr_congr_append P id id (fun A => 2 * A.size + 1) [] X Y J hax hXY
    (by rw [List.map_id]; exact hdA) (by rw [List.map_id]; exact hdB) (by simp)
  rw [List.map_id] at core
  simp only [sizeList_nil, Nat.add_zero] at core
  have := sum_map_ax_size_le P
  exact core.mono_bounds le_rfl (by omega)

@[blueprint "aux:thr-prefix-congr"
  (statement := /-- \emph{Prefix congruence.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}T_i(X)\Rightarrow T_i(Y)$ for every $i\le j$, and $d$
    bounds the depths of $T(P,X)$ and $T(P,Y)$, then
    \[\mathsf{PTK}\bigl[d,\ (j+1)\,s+3|P|+\mathrm{len}(P)\,(j+1)\,120\,(|P,X|+|P,Y|+1)^3\bigr]
    \vdash_{\mathcal H}T_j(P,X)\Rightarrow T_j(P,Y).\] -/)]
theorem Derives.thr_prefix_congr (P X Y : List (Formula V)) (j : ℕ) {d s : ℕ}
    (h : ∀ i, i ≤ j → Derives hyps d s ([thr i X] ⟹ [thr i Y]))
    (hdA : depthList (P ++ X) + 1 ≤ d) (hdB : depthList (P ++ Y) + 1 ≤ d) :
    Derives hyps d
      ((j + 1) * s + 3 * sizeList P +
        P.length * ((j + 1) * (120 * (sizeList (P ++ X) + sizeList (P ++ Y) + 1) ^ 3)))
      ([thr j (P ++ X)] ⟹ [thr j (P ++ Y)]) := by
  have base := (derivesAll_nil (hyps := hyps) (d := d)).step (Qs := congList [] X Y (j + 1))
    (t := s) fun Q hQ => by
      obtain ⟨i, hi, rfl⟩ := exists_of_mem_congList hQ
      exact (h i (Nat.lt_succ_iff.1 hi)).mono_hyps Set.subset_union_left
  rw [length_congList, Nat.zero_add] at base
  exact (derivesAll_thr_prefix P X Y (j + 1) base hdA hdB).derives
    (mem_congList (Nat.lt_succ_self j))

/-! ### Permutation of the arguments -/

-- HINT: `J * (2 * n + 3) ≤ (J + 1) * (3 * (n + 1) ^ 3)` by `Nat.mul_le_mul (Nat.le_succ J)`
-- `(two_mul_add_three_le n)`, and `3 ≤ 1311`; `Nat.zero_add`, `Nat.one_mul`, then `nlinarith`
-- (or `calc` with `Nat.mul_le_mul_left`).
@[blueprint "aux:thr-middle-size-nil"
  (statement := /-- For natural numbers $J,n$: $J\,(2n+3)\le(J+1)\,1311\,(n+1)^3$. -/)]
lemma thrMiddle_size_nil (J n : ℕ) :
    J * (2 * n + 3) ≤ (0 + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)) := by
  have h1 : J * (2 * n + 3) ≤ J * (3 * (n + 1) ^ 3) :=
    Nat.mul_le_mul_left J (two_mul_add_three_le n)
  have h2 : J * (3 * (n + 1) ^ 3) ≤ (J + 1) * (3 * (n + 1) ^ 3) :=
    Nat.mul_le_mul_right _ (Nat.le_succ J)
  have h3 : (J + 1) * (3 * (n + 1) ^ 3) ≤ (J + 1) * (1311 * (n + 1) ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))
  calc J * (2 * n + 3) ≤ J * (3 * (n + 1) ^ 3) := h1
    _ ≤ (J + 1) * (3 * (n + 1) ^ 3) := h2
    _ ≤ (J + 1) * (1311 * (n + 1) ^ 3) := h3
    _ = (0 + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)) := by ring

-- HINT: with `c = (n + 1) ^ 3` and `U = (J + 1) * (1311 * c)`:
-- `(n + n + 1) ^ 3 ≤ (2 * (n + 1)) ^ 3 = 8 * c`, `3 * n ≤ 3 * c`, `7 * (n + n + n + 3) ≤ 21 * c`
-- (`n + 1 ≤ c` by `Nat.le_self_pow`), so the three terms without `m` are at most
-- `J * (1311 * c) + 3 * c ≤ U`; the term with `m` is at most `(m + 1) * U` by
-- `Nat.pow_le_pow_left`; and `(m + 1 + 1) * U = (m + 1) * U + U`.
@[blueprint "aux:thr-middle-size-step"
  (statement := /-- For natural numbers with $n'\le n$, with $c=(n+1)^3$:
    $J\,330c+(m+1)(J+1)\,1311(n'+1)^3+3n+J\,120(2n+1)^3+J\,7(3n+3)\le(m+2)(J+1)\,1311c$. -/)]
lemma thrMiddle_size_step (m J n n' : ℕ) (hn : n' ≤ n) :
    J * (330 * (n + 1) ^ 3) +
        ((m + 1) * ((J + 1) * (1311 * (n' + 1) ^ 3)) + 3 * n + J * (120 * (n + n + 1) ^ 3)) +
        J * (7 * (n + n + n + 3)) ≤
      (m + 1 + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)) := by
  have hc : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
  have hpow : (n + n + 1) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
    have h : n + n + 1 ≤ 2 * (n + 1) := by omega
    calc (n + n + 1) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h 3
      _ = 8 * (n + 1) ^ 3 := by ring
  have hpow' : (n' + 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : J * (330 * (n + 1) ^ 3) ≤ J * (1311 * (n + 1) ^ 3) := by
    exact Nat.mul_le_mul_left J (by nlinarith)
  have h2 : (m + 1) * ((J + 1) * (1311 * (n' + 1) ^ 3)) ≤
      (m + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)) := by
    exact Nat.mul_le_mul_left (m + 1) (Nat.mul_le_mul_left (J + 1) (Nat.mul_le_mul_left 1311 hpow'))
  have h3 : 3 * n ≤ 1311 * (n + 1) ^ 3 := by nlinarith
  have h4 : J * (120 * (n + n + 1) ^ 3) ≤ J * (1311 * (n + 1) ^ 3) := by
    apply Nat.mul_le_mul_left
    nlinarith [hpow]
  have h5 : J * (7 * (n + n + n + 3)) ≤ J * (1311 * (n + 1) ^ 3) := by
    apply Nat.mul_le_mul_left
    nlinarith
  have hU : (J + 1) * (1311 * (n + 1) ^ 3) = J * (1311 * (n + 1) ^ 3) + 1311 * (n + 1) ^ 3 := by
    ring
  nlinarith [h1, h2, h3, h4, h5, hU]

@[blueprint "aux:thr-family-middle"
  (statement := /-- \emph{Moving an argument into the list.} For a formula $A$ and lists $P,S$
    with $n=|A,P,S|$, if $d\ge\mathrm{dp}(A,P,S)+1$, then one derivation of depth $\le d$ and
    size at most $(\mathrm{len}(P)+1)(J+1)\,1311\,(n+1)^3$ contains the sequents
    $T_i(A,P,S)\Rightarrow T_i(P,A,S)$, $i<J$. -/)]
theorem derivesAll_thr_middle (A : Formula V) (P S : List (Formula V)) (J : ℕ) {d : ℕ}
    (hd : depthList (A :: (P ++ S)) + 1 ≤ d) :
    DerivesAll hyps d ((P.length + 1) * ((J + 1) * (1311 * (sizeList (A :: (P ++ S)) + 1) ^ 3)))
      (congList [] (A :: (P ++ S)) (P ++ A :: S) J) := by
  /-- Induction on $P$. For $(C,P)$: transpose $A$ and $C$, then apply the induction hypothesis
  under the prefix $C$, and compose the two families. -/
  induction P with
  | nil =>
    exact (derivesAll_thr_refl (A :: S) J).mono_bounds hd
      (thrMiddle_size_nil J (sizeList (A :: S)))
  | cons C P ih =>
    obtain ⟨n, hn⟩ : ∃ n, n = sizeList (A :: C :: (P ++ S)) := ⟨_, rfl⟩
    have hd0 : depthList (A :: C :: (P ++ S)) + 1 ≤ d := hd
    have e1 : sizeList (C :: A :: (P ++ S)) = n := by seq_arith
    have e2 : sizeList (C :: (P ++ A :: S)) = n := by seq_arith
    have ex : sizeList ([C] ++ A :: (P ++ S)) = n := by seq_arith
    have ey : sizeList ([C] ++ (P ++ A :: S)) = n := by seq_arith
    have hc : sizeList [C] ≤ n := by seq_arith
    have sw : DerivesAll hyps d (J * (330 * (n + 1) ^ 3))
        (congList [] (A :: C :: (P ++ S)) (C :: A :: (P ++ S)) J) := by
      rw [hn]
      exact (derivesAll_thr_swap A C (P ++ S) J).mono_bounds hd0 le_rfl
    have ih' := ih (by seq_arith)
    have pre0 := derivesAll_thr_prefix [C] (A :: (P ++ S)) (P ++ A :: S) J ih' (by seq_arith)
      (by seq_arith)
    have pre : DerivesAll hyps d
        ((P.length + 1) * ((J + 1) * (1311 * (sizeList (A :: (P ++ S)) + 1) ^ 3)) + 3 * n +
          J * (120 * (n + n + 1) ^ 3))
        (congList [] (C :: A :: (P ++ S)) (C :: (P ++ A :: S)) J) := by
      refine pre0.mono_bounds le_rfl ?_
      rw [ex, ey]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul]
      omega
    have tr := derivesAll_thr_trans sw pre hd0 (by seq_arith) (by seq_arith)
    rw [← hn, e1, e2] at tr
    have hgoal : sizeList (A :: ((C :: P) ++ S)) = n := hn.symm
    rw [hgoal, List.length_cons]
    exact tr.mono_bounds le_rfl
      (thrMiddle_size_step P.length J n (sizeList (A :: (P ++ S))) (by seq_arith))

-- HINT: `rw [sizeList_eq_sum, sizeList_eq_sum]`; `exact (h.map size).sum_eq`
-- (`List.Perm.map`, `List.Perm.sum_eq`); or induction on `h` with `simp` and `omega`.
@[blueprint "aux:thr-perm-size"
  (statement := /-- Two lists of formulas that are permutations of each other have the same
    total size. -/)]
lemma sizeList_eq_of_perm {As Bs : List (Formula V)} (h : As.Perm Bs) :
    sizeList As = sizeList Bs := by
  rw [sizeList_eq_sum, sizeList_eq_sum]
  exact (h.map size).sum_eq

-- HINT: `norm_num` then `omega` (the claim is `3 * J ≤ 1311 * (J + 1)` after evaluation).
@[blueprint "aux:thr-perm-size-nil"
  (statement := /-- For every natural number $J$: $3J\le1311\,(J+1)$ (written with the zeros of
    the empty list). -/)]
lemma thrPerm_size_nil (J : ℕ) :
    J * (2 * 0 + 3) ≤ (0 + 1) * ((0 + 1) * ((J + 1) * (1311 * (0 + 1) ^ 3))) := by
  norm_num
  omega

-- HINT: with `c = (n + 1) ^ 3` and `U = (J + 1) * (1311 * c)`: as in `thrMiddle_size_step`,
-- `3 * n + J * (120 * (n + n + 1) ^ 3) + J * (7 * (n + n + n + 3)) ≤ U`; the first term is at
-- most `(m + 1) * ((m + 1) * U)` (`Nat.pow_le_pow_left`) and the fourth at most `(m + 1) * U`;
-- finally `(m + 1) * (m + 1) + (m + 1) + 1 ≤ (m + 2) * (m + 2)`.
@[blueprint "aux:thr-perm-size-step"
  (statement := /-- For natural numbers with $p\le m$ and $n'\le n$, with $c=(n+1)^3$:
    $(m+1)^2(J+1)\,1311(n'+1)^3+3n+J\,120(2n+1)^3+(p+1)(J+1)\,1311c+J\,7(3n+3)
    \le(m+2)^2(J+1)\,1311c$. -/)]
lemma thrPerm_size_step (m p J n n' : ℕ) (hp : p ≤ m) (hn : n' ≤ n) :
    (m + 1) * ((m + 1) * ((J + 1) * (1311 * (n' + 1) ^ 3))) + 3 * n +
          J * (120 * (n + n + 1) ^ 3) + (p + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)) +
        J * (7 * (n + n + n + 3)) ≤
      (m + 1 + 1) * ((m + 1 + 1) * ((J + 1) * (1311 * (n + 1) ^ 3))) := by
  have hc : n + 1 ≤ (n + 1) ^ 3 := by
    have := Nat.le_self_pow (by norm_num : 3 ≠ 0) (n + 1)
    simpa using this
  have hc1 : 1 ≤ (n + 1) ^ 3 := by
    calc 1 ≤ n + 1 := by omega
      _ ≤ (n + 1) ^ 3 := hc
  have hpow : (n + n + 1) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
    have h : n + n + 1 ≤ 2 * (n + 1) := by omega
    calc (n + n + 1) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h 3
      _ = 8 * (n + 1) ^ 3 := by ring
  have hpow' : (n' + 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hU : 3 * n + J * (120 * (n + n + 1) ^ 3) + J * (7 * (n + n + n + 3)) ≤
      (J + 1) * (1311 * (n + 1) ^ 3) := by
    have h1 : 3 * n ≤ 3 * (n + 1) ^ 3 := by nlinarith [hc]
    have h2 : J * (120 * (n + n + 1) ^ 3) ≤ J * (120 * (8 * (n + 1) ^ 3)) :=
      Nat.mul_le_mul_left J (Nat.mul_le_mul_left 120 hpow)
    have h3 : J * (7 * (n + n + n + 3)) ≤ J * (7 * (6 * (n + 1) ^ 3)) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      nlinarith [hc]
    have h4 : J * (120 * (8 * (n + 1) ^ 3)) = J * (960 * (n + 1) ^ 3) := by ring
    have h5 : J * (7 * (6 * (n + 1) ^ 3)) = J * (42 * (n + 1) ^ 3) := by ring
    have h6 : (J + 1) * (1311 * (n + 1) ^ 3) =
        J * (1311 * (n + 1) ^ 3) + 1311 * (n + 1) ^ 3 := by ring
    nlinarith [h1, h2, h3, h4, h5, h6, hc1]
  have hfirst : (m + 1) * ((m + 1) * ((J + 1) * (1311 * (n' + 1) ^ 3))) ≤
      (m + 1) * ((m + 1) * ((J + 1) * (1311 * (n + 1) ^ 3))) := by
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_left 1311 hpow'
  have hfourth : (p + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)) ≤
      (m + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hfinal : (m + 1) * ((m + 1) * ((J + 1) * (1311 * (n + 1) ^ 3))) +
      (m + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)) + (J + 1) * (1311 * (n + 1) ^ 3) ≤
      (m + 1 + 1) * ((m + 1 + 1) * ((J + 1) * (1311 * (n + 1) ^ 3))) := by
    have hU' : (J + 1) * (1311 * (n + 1) ^ 3) = (J + 1) * (1311 * (n + 1) ^ 3) := rfl
    nlinarith [hU', Nat.zero_le ((J + 1) * (1311 * (n + 1) ^ 3)), Nat.zero_le m]
  linarith [hfirst, hfourth, hU, hfinal]

@[blueprint "aux:thr-family-perm"
  (statement := /-- \emph{Permutation, all indices at once.} Let $\mathbf B$ be a permutation of
    a list $\mathbf A$ of $m$ formulas of total size $n$, and $d\ge\mathrm{dp}(\mathbf A)+1$.
    Then one derivation of depth $\le d$ and size at most $(m+1)^2(J+1)\,1311\,(n+1)^3$ contains
    the sequents $T_i(\mathbf A)\Rightarrow T_i(\mathbf B)$, $i<J$. -/)]
theorem derivesAll_thr_perm {As Bs : List (Formula V)} (hp : As.Perm Bs) (J : ℕ) {d : ℕ}
    (hd : depthList As + 1 ≤ d) :
    DerivesAll hyps d
      ((As.length + 1) * ((As.length + 1) * ((J + 1) * (1311 * (sizeList As + 1) ^ 3))))
      (congList [] As Bs J) := by
  /-- Induction on $\mathbf A$ (insertion): for $(A,\mathbf A)$ write
  $\mathbf B=(P,A,S)$; then $\mathbf A$ is a permutation of $(P,S)$, and
  $T_i(A,\mathbf A)\Rightarrow T_i(A,P,S)\Rightarrow T_i(P,A,S)$ by the induction hypothesis
  under the prefix $A$ and by moving $A$ into the list. -/
  induction As generalizing Bs with
  | nil =>
    have hB : Bs = [] := hp.symm.eq_nil
    subst hB
    exact (derivesAll_thr_refl [] J).mono_bounds hd (thrPerm_size_nil J)
  | cons A As ih =>
    have hmem : A ∈ Bs := hp.subset (List.mem_cons_self ..)
    obtain ⟨P, S, rfl⟩ := List.append_of_mem hmem
    have hp' : As.Perm (P ++ S) := (hp.trans List.perm_middle).cons_inv
    have hsz := sizeList_eq_of_perm hp'
    have hdp : depthList (P ++ S) = depthList As :=
      le_antisymm (depthList_le_of_subset hp'.symm.subset) (depthList_le_of_subset hp'.subset)
    have hlen : P.length ≤ As.length := by
      have := hp'.length_eq
      simp only [List.length_append] at this
      omega
    obtain ⟨n, hn⟩ : ∃ n, n = sizeList (A :: As) := ⟨_, rfl⟩
    have e1 : sizeList (A :: (P ++ S)) = n := by seq_arith
    have e2 : sizeList (P ++ A :: S) = n := by seq_arith
    have ex : sizeList ([A] ++ As) = n := by seq_arith
    have ey : sizeList ([A] ++ (P ++ S)) = n := by seq_arith
    have hc : sizeList [A] ≤ n := by seq_arith
    have ih' := ih hp' (by seq_arith)
    have pre0 := derivesAll_thr_prefix [A] As (P ++ S) J ih' (by seq_arith) (by seq_arith)
    have pre : DerivesAll hyps d
        ((As.length + 1) * ((As.length + 1) * ((J + 1) * (1311 * (sizeList As + 1) ^ 3))) +
          3 * n + J * (120 * (n + n + 1) ^ 3))
        (congList [] (A :: As) (A :: (P ++ S)) J) := by
      refine pre0.mono_bounds le_rfl ?_
      rw [ex, ey]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul]
      omega
    have mid : DerivesAll hyps d ((P.length + 1) * ((J + 1) * (1311 * (n + 1) ^ 3)))
        (congList [] (A :: (P ++ S)) (P ++ A :: S) J) := by
      rw [← e1]
      exact derivesAll_thr_middle A P S J (by seq_arith)
    have tr := derivesAll_thr_trans pre mid hd (by seq_arith) (by seq_arith)
    rw [← hn, e1, e2] at tr
    rw [← hn, List.length_cons]
    exact tr.mono_bounds le_rfl
      (thrPerm_size_step As.length P.length J n (sizeList As) hlen (by seq_arith))

-- HINT: `have h : n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by norm_num) (n + 1)`; then `omega`.
@[blueprint "aux:thr-perm-size-small"
  (statement := /-- For every natural number $n$: $2\,(2n+3)\le2622\,(n+1)^6$. -/)]
lemma thrPerm_small_size (n : ℕ) : 2 * n + 3 + (2 * n + 3) ≤ 2622 * (n + 1) ^ 6 := by
  have h : n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by norm_num) (n + 1)
  nlinarith [h, Nat.zero_le n]

-- HINT: `(m + 1) * (m + 1) ≤ (n + 1) * (n + 1)` and `j + 1 + 1 ≤ 2 * (n + 1)`
-- (`Nat.mul_le_mul`, `omega`); the product of the bounds is
-- `(n + 1) * ((n + 1) * (2 * (n + 1) * (1311 * (n + 1) ^ 3))) = 2622 * (n + 1) ^ 6` (`ring`).
@[blueprint "aux:thr-perm-size-total"
  (statement := /-- For natural numbers $j\le m\le n$:
    $(m+1)^2(j+2)\,1311\,(n+1)^3\le2622\,(n+1)^6$. -/)]
lemma thrPerm_total_size {j m n : ℕ} (hj : j ≤ m) (hm : m ≤ n) :
    (m + 1) * ((m + 1) * ((j + 1 + 1) * (1311 * (n + 1) ^ 3))) ≤ 2622 * (n + 1) ^ 6 := by
  have h1 : (m + 1) * (m + 1) ≤ (n + 1) * (n + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ hm) (Nat.succ_le_succ hm)
  have h2 : j + 1 + 1 ≤ 2 * (n + 1) := by omega
  have h3 : 0 < (n + 1) ^ 3 := by positivity
  calc (m + 1) * ((m + 1) * ((j + 1 + 1) * (1311 * (n + 1) ^ 3)))
      = ((m + 1) * (m + 1)) * ((j + 1 + 1) * (1311 * (n + 1) ^ 3)) := by ring
    _ ≤ ((n + 1) * (n + 1)) * (2 * (n + 1) * (1311 * (n + 1) ^ 3)) := by
        apply Nat.mul_le_mul h1
        exact Nat.mul_le_mul h2 (le_refl _)
    _ = 2622 * (n + 1) ^ 6 := by ring

@[blueprint "lem:thr-perm"
  (statement := /-- \emph{Permutation of the arguments.} If $\mathbf B$ is a permutation of a
    list $\mathbf A$ of total size $n$, then for every $j$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 2622\,(n+1)^6]\vdash_{\mathcal H}
    T_j(\mathbf A)\Rightarrow T_j(\mathbf B)$. -/)]
theorem Derives.thr_perm {As Bs : List (Formula V)} (hp : As.Perm Bs) (j : ℕ) :
    Derives hyps (depthList As + 1) (2622 * (sizeList As + 1) ^ 6)
      ([thr j As] ⟹ [thr j Bs]) := by
  have hsz := sizeList_eq_of_perm hp
  have hdp : depthList Bs = depthList As :=
    le_antisymm (depthList_le_of_subset hp.symm.subset) (depthList_le_of_subset hp.subset)
  rcases Nat.lt_or_ge As.length j with hj | hj
  · /-- $j>m$: the initial sequent $T_j(\mathbf A)\Rightarrow$, weakened. -/
    have h0 : Derives hyps (depthList As + 1) (2 * sizeList As + 3) ([thr j As] ⟹ []) :=
      (Derives.thr_of_length_lt hj).mono_bounds le_rfl (by omega)
    have h1 := h0.weaken_le (L := 2 * sizeList As + 3) (Γ' := [thr j As]) (Δ' := [thr j Bs])
      (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds le_rfl (thrPerm_small_size (sizeList As))
  · /-- $j\le m$: a member of the family of all indices $<j+1$. -/
    have fam := derivesAll_thr_perm (hyps := hyps) hp (j + 1) (d := depthList As + 1) le_rfl
    exact (fam.derives (mem_congList (Nat.lt_succ_self j))).mono_bounds le_rfl
      (thrPerm_total_size hj (length_le_sizeList As))

/-! ### Append: the count of `As ++ Bs` is at least the sum of the counts -/

/-- The sequent `thr i As, thr j Bs ⟹ thr (i + j) (As ++ Bs)`. -/
@[blueprint "def:thr-append-seq"
  (statement := /-- The \emph{append sequent} of indices $i,j$ of two lists $\mathbf A$,
    $\mathbf B$ is $T_i(\mathbf A),T_j(\mathbf B)\Rightarrow T_{i+j}(\mathbf A,\mathbf B)$. -/)]
def appSeq (As Bs : List (Formula V)) (j i : ℕ) : Sequent V :=
  [thr i As, thr j Bs] ⟹ [thr (i + j) (As ++ Bs)]

-- HINT: `have h : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)`; then `omega`.
@[blueprint "aux:thr-append-size-nil"
  (statement := /-- For every natural number $n$: $2\,(2n+4)\le120\,(n+1)^3$. -/)]
lemma thrAppend_size_nil (n : ℕ) : 2 * n + 4 + (2 * n + 4) ≤ 120 * (n + 1) ^ 3 := by
  have h : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
  omega

@[blueprint "aux:thr-append-nil"
  (statement := /-- For the empty first list:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf B)+1,\ 120\,(|\mathbf B|+1)^3]\vdash_{\mathcal H}
    T_{0,i}(),T_j(\mathbf B)\Rightarrow T_{i+j}(\mathbf B)$ (a weakened identity for $i=0$, the
    initial sequent $T_{0,i}()\Rightarrow$ for $i\ge1$). -/)]
theorem thrAppend_nil (Bs : List (Formula V)) (j i : ℕ) :
    Derives hyps (depthList Bs + 1) (120 * (sizeList Bs + 1) ^ 3) (appSeq [] Bs j i) := by
  have hsz := thrAppend_size_nil (sizeList Bs)
  cases i with
  | zero =>
    have a0 : Derives hyps (depthList Bs + 1) (2 * sizeList Bs + 4) ([thr j Bs] ⟹ [thr j Bs]) :=
      Derives.rule₀_le (.ax (thr j Bs)) rfl rfl (by seq_arith) (by seq_arith)
    have a1 := a0.weaken_le (L := 2 * sizeList Bs + 4) (Γ' := [thr 0 [], thr j Bs])
      (Δ' := [thr j Bs]) (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    change Derives hyps _ _ ([thr 0 [], thr j Bs] ⟹ [thr (0 + j) Bs])
    rw [Nat.zero_add]
    exact a1.mono_bounds le_rfl hsz
  | succ k =>
    have b0 : Derives hyps (depthList Bs + 1) (2 * sizeList Bs + 4)
        ([thr (k + 1) ([] : List (Formula V))] ⟹ []) :=
      (Derives.thr_succ_nil k).mono_bounds (by omega) (by omega)
    have b1 := b0.weaken_le (L := 2 * sizeList Bs + 4) (Γ' := [thr (k + 1) [], thr j Bs])
      (Δ' := [thr (k + 1 + j) ([] ++ Bs)]) (by simp) (List.nil_subset _) (by seq_arith)
      (by seq_arith)
    exact b1.mono_bounds le_rfl hsz

@[blueprint "aux:thr-append-step"
  (statement := /-- \emph{Append, one more argument.} Let $\mathcal H$ contain the append
    sequents $T_k(\mathbf A),T_j(\mathbf B)\Rightarrow T_{k+j}(\mathbf A,\mathbf B)$ for
    $k\le i$. Then, with $n=|A,\mathbf A,\mathbf B|$,
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A,\mathbf B)+1,\ 120\,(n+1)^3]\vdash_{\mathcal H}
    T_i(A,\mathbf A),T_j(\mathbf B)\Rightarrow T_{i+j}(A,\mathbf A,\mathbf B)$. -/)]
theorem thrAppend_step {H : Set (Sequent V)} (A : Formula V) (As Bs : List (Formula V))
    (j i : ℕ) (hH : ∀ k, k ≤ i → appSeq As Bs j k ∈ H) :
    Derives H (depthList (A :: (As ++ Bs)) + 1) (120 * (sizeList (A :: (As ++ Bs)) + 1) ^ 3)
      (appSeq (A :: As) Bs j i) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: (As ++ Bs)) + 4 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: (As ++ Bs)) + 1 := ⟨_, rfl⟩
  have hcube := two_mul_add_three_le (sizeList (A :: (As ++ Bs)))
  cases i with
  | zero =>
    /-- $i=0$: remove $T_0(\mathbf A)$ from the hypothesis for $0$ by a cut with
    $\Rightarrow T_0(\mathbf A)$, then weaken the threshold by $A$. -/
    have e0 : Derives H D L ([thr 0 As, thr j Bs] ⟹ [thr (0 + j) (As ++ Bs)]) :=
      Derives.hyp_le (hH 0 le_rfl) (by seq_arith) (by seq_arith)
    have t0 : Derives H D L ([] ⟹ [thr 0 As]) :=
      (Derives.thr_zero As).mono_bounds (by seq_arith) (by seq_arith)
    have c0 : Derives H D (L + L + 5 * L) ([thr j Bs] ⟹ [thr (0 + j) (As ++ Bs)]) :=
      t0.cut_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [thr j Bs]) (Δ₂ := [thr (0 + j) (As ++ Bs)]) e0
        (List.nil_subset _) (List.Subset.refl _) (List.nil_subset _) (List.Subset.refl _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    have w : Derives H D (48 * (sizeList (A :: (As ++ Bs)) + 1) ^ 3)
        ([thr (0 + j) (As ++ Bs)] ⟹ [thr (0 + j) (A :: (As ++ Bs))]) :=
      (Derives.thr_cons_weaken' A (As ++ Bs) (0 + j)).mono_bounds hD.ge le_rfl
    have c1 : Derives H D (L + L + 5 * L + 48 * (sizeList (A :: (As ++ Bs)) + 1) ^ 3 + 5 * L)
        ([thr 0 (A :: As), thr j Bs] ⟹ [thr (0 + j) (A :: (As ++ Bs))]) :=
      c0.cut_le (Γ₁ := [thr j Bs]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [thr (0 + j) (A :: (As ++ Bs))]) w (by simp) (List.nil_subset _)
        (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    exact c1.mono_bounds (by seq_arith) (by seq_arith)
  | succ k =>
    /-- $k+1$: threshold left on $T_{k+1}(A,\mathbf A)$ with the side formula $T_j(\mathbf B)$;
    the first premise from the hypothesis for $k+1$ and weakening by $A$, the second from the
    hypothesis for $k$ and
    $A,T_{k+j}(\mathbf A,\mathbf B)\Rightarrow T_{k+j+1}(A,\mathbf A,\mathbf B)$. -/
    have hidx : k + j + 1 = k + 1 + j := by omega
    have e1 : Derives H D L ([thr (k + 1) As, thr j Bs] ⟹ [thr (k + 1 + j) (As ++ Bs)]) :=
      Derives.hyp_le (hH (k + 1) le_rfl) (by seq_arith) (by seq_arith)
    have e0 : Derives H D L ([thr k As, thr j Bs] ⟹ [thr (k + j) (As ++ Bs)]) :=
      Derives.hyp_le (hH k (Nat.le_succ k)) (by seq_arith) (by seq_arith)
    have w : Derives H D (48 * (sizeList (A :: (As ++ Bs)) + 1) ^ 3)
        ([thr (k + 1 + j) (As ++ Bs)] ⟹ [thr (k + 1 + j) (A :: (As ++ Bs))]) :=
      (Derives.thr_cons_weaken' A (As ++ Bs) (k + 1 + j)).mono_bounds hD.ge le_rfl
    have p1 : Derives H D (L + 48 * (sizeList (A :: (As ++ Bs)) + 1) ^ 3 + 5 * L)
        ([thr (k + 1) As, thr j Bs] ⟹ [thr (k + 1 + j) (A :: (As ++ Bs))]) :=
      e1.cut_le (Γ₁ := [thr (k + 1) As, thr j Bs]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := [thr (k + 1 + j) (A :: (As ++ Bs))]) w (List.Subset.refl _) (List.nil_subset _)
        (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    have ci : Derives H D (5 * (2 * sizeList (A :: (As ++ Bs)) + 3))
        ([A, thr (k + j) (As ++ Bs)] ⟹ [thr (k + j + 1) (A :: (As ++ Bs))]) :=
      (Derives.thr_cons_intro A (As ++ Bs) (k + j)).mono_bounds hD.ge le_rfl
    rw [hidx] at ci
    have ci' : Derives H D (5 * (2 * sizeList (A :: (As ++ Bs)) + 3) + L)
        ([thr (k + j) (As ++ Bs), A] ⟹ [thr (k + 1 + j) (A :: (As ++ Bs))]) :=
      ci.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have p2 : Derives H D (L + (5 * (2 * sizeList (A :: (As ++ Bs)) + 3) + L) + 5 * L)
        ([A, thr k As, thr j Bs] ⟹ [thr (k + 1 + j) (A :: (As ++ Bs))]) :=
      e0.cut_le (Γ₁ := [thr k As, thr j Bs]) (Δ₁ := []) (Γ₂ := [A])
        (Δ₂ := [thr (k + 1 + j) (A :: (As ++ Bs))]) ci' (List.subset_cons_self _ _) (by simp)
        (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith) (by seq_arith)
    have r := Derives.rule₂_le (L := L)
      (S := [thr (k + 1) (A :: As), thr j Bs] ⟹ [thr (k + 1 + j) (A :: (As ++ Bs))])
      (.thrL k A As [thr j Bs] [thr (k + 1 + j) (A :: (As ++ Bs))]) rfl rfl p1 p2
      (by seq_arith) (by seq_arith)
    exact r.mono_bounds (by seq_arith) (by seq_arith)

-- HINT: `(m + 1 + 1) * X = (m + 1) * X + X` (`Nat.add_mul`, `Nat.one_mul`) for
-- `X = I * (120 * (n + 1) ^ 3)`, and `(m + 1) * (I * (120 * (n' + 1) ^ 3)) ≤ (m + 1) * X` by
-- `Nat.mul_le_mul_left` three times with `Nat.pow_le_pow_left (by omega) 3`; then `omega`.
@[blueprint "aux:thr-append-size-step"
  (statement := /-- For natural numbers with $n'\le n$:
    $(m+1)\,I\,120(n'+1)^3+I\,120(n+1)^3\le(m+2)\,I\,120(n+1)^3$. -/)]
lemma thrAppend_size_step (m I n n' : ℕ) (h : n' ≤ n) :
    (m + 1) * (I * (120 * (n' + 1) ^ 3)) + I * (120 * (n + 1) ^ 3) ≤
      (m + 1 + 1) * (I * (120 * (n + 1) ^ 3)) := by
  have hpow : (n' + 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : (m + 1) * (I * (120 * (n' + 1) ^ 3)) ≤ (m + 1) * (I * (120 * (n + 1) ^ 3)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow))
  have h2 : (m + 1 + 1) * (I * (120 * (n + 1) ^ 3)) =
      (m + 1) * (I * (120 * (n + 1) ^ 3)) + I * (120 * (n + 1) ^ 3) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

@[blueprint "aux:thr-append-family"
  (statement := /-- \emph{Append, all indices at once.} For lists $\mathbf A$ (of $m$ formulas)
    and $\mathbf B$ with $n=|\mathbf A,\mathbf B|$ and every $j$, $I$, one derivation of depth
    $\mathrm{dp}(\mathbf A,\mathbf B)+1$ and size at most $(m+1)\cdot I\cdot120\,(n+1)^3$
    contains the sequents
    $T_i(\mathbf A),T_j(\mathbf B)\Rightarrow T_{i+j}(\mathbf A,\mathbf B)$, $i<I$. -/)]
theorem derivesAll_thr_append (As Bs : List (Formula V)) (j I : ℕ) :
    DerivesAll hyps (depthList (As ++ Bs) + 1)
      ((As.length + 1) * (I * (120 * (sizeList (As ++ Bs) + 1) ^ 3)))
      ((List.range I).map (appSeq As Bs j)) := by
  induction As with
  | nil =>
    have key := (derivesAll_nil (hyps := hyps) (d := depthList Bs + 1)).step
      (Qs := (List.range I).map (appSeq [] Bs j)) (t := 120 * (sizeList Bs + 1) ^ 3)
      fun Q hQ => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ
        exact thrAppend_nil Bs j i
    rw [List.length_map, List.length_range] at key
    exact key.mono_bounds le_rfl (by simp)
  | cons A As ih =>
    have key := (ih.mono_bounds (d' := depthList (A :: (As ++ Bs)) + 1) (by seq_arith)
      le_rfl).step (Qs := (List.range I).map (appSeq (A :: As) Bs j))
      (t := 120 * (sizeList (A :: (As ++ Bs)) + 1) ^ 3) fun Q hQ => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hQ
        have hi' := List.mem_range.1 hi
        exact thrAppend_step A As Bs j i fun k hk =>
          Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 (lt_of_le_of_lt hk hi'), rfl⟩)
    rw [List.length_map, List.length_range] at key
    exact key.mono_bounds le_rfl
      (thrAppend_size_step As.length I (sizeList (A :: (As ++ Bs))) (sizeList (As ++ Bs))
        (by seq_arith))

-- HINT: `have h : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by norm_num) (n + 1)`; then `omega`.
@[blueprint "aux:thr-append-size-small"
  (statement := /-- For every natural number $n$: $2\,(2n+4)\le246\,(n+1)^5$. -/)]
lemma thrAppend_small_size (n : ℕ) : 2 * n + 4 + (2 * n + 4) ≤ 246 * (n + 1) ^ 5 := by
  have h : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by norm_num) (n + 1)
  nlinarith [h, Nat.zero_le n]

-- HINT: `(m + 1) * (i + 1) ≤ (n + 1) * (n + 1)` (`Nat.mul_le_mul`, `omega`), then
-- `(n + 1) * (n + 1) * (120 * (n + 1) ^ 3) = 120 * (n + 1) ^ 5` (`ring`) and `120 ≤ 246`.
@[blueprint "aux:thr-append-size-total"
  (statement := /-- For natural numbers $i\le m\le n$:
    $(m+1)(i+1)\,120\,(n+1)^3\le246\,(n+1)^5$. -/)]
lemma thrAppend_total_size {i m n : ℕ} (hi : i ≤ m) (hm : m ≤ n) :
    (m + 1) * ((i + 1) * (120 * (n + 1) ^ 3)) ≤ 246 * (n + 1) ^ 5 := by
  have h1 : m + 1 ≤ n + 1 := by omega
  have h2 : i + 1 ≤ n + 1 := by omega
  have h3 : (m + 1) * (i + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul h1 h2
  have h4 : (m + 1) * ((i + 1) * (120 * (n + 1) ^ 3)) =
      ((m + 1) * (i + 1)) * (120 * (n + 1) ^ 3) := by ring
  rw [h4]
  have h5 : ((m + 1) * (i + 1)) * (120 * (n + 1) ^ 3) ≤
      ((n + 1) * (n + 1)) * (120 * (n + 1) ^ 3) :=
    Nat.mul_le_mul_right _ h3
  have h6 : ((n + 1) * (n + 1)) * (120 * (n + 1) ^ 3) = 120 * (n + 1) ^ 5 := by ring
  rw [h6] at h5
  have h7 : 120 * (n + 1) ^ 5 ≤ 246 * (n + 1) ^ 5 := by
    have : (120 : ℕ) ≤ 246 := by norm_num
    exact Nat.mul_le_mul_right _ this
  exact h5.trans h7

@[blueprint "lem:thr-append"
  (statement := /-- \emph{Append, lower bound.} For lists $\mathbf A$, $\mathbf B$ with
    $n=|\mathbf A,\mathbf B|$ and all $i,j$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A,\mathbf B)+1,\ 246\,(n+1)^5]\vdash_{\mathcal H}
    T_i(\mathbf A),T_j(\mathbf B)\Rightarrow T_{i+j}(\mathbf A,\mathbf B)$. -/)]
theorem Derives.thr_append (As Bs : List (Formula V)) (i j : ℕ) :
    Derives hyps (depthList (As ++ Bs) + 1) (246 * (sizeList (As ++ Bs) + 1) ^ 5)
      ([thr i As, thr j Bs] ⟹ [thr (i + j) (As ++ Bs)]) := by
  rcases Nat.lt_or_ge As.length i with hi | hi
  · /-- $i>m$: the initial sequent $T_i(\mathbf A)\Rightarrow$, weakened. -/
    have h0 : Derives hyps (depthList (As ++ Bs) + 1) (2 * sizeList (As ++ Bs) + 4)
        ([thr i As] ⟹ []) :=
      (Derives.thr_of_length_lt hi).mono_bounds (by seq_arith) (by seq_arith)
    have h1 := h0.weaken_le (L := 2 * sizeList (As ++ Bs) + 4) (Γ' := [thr i As, thr j Bs])
      (Δ' := [thr (i + j) (As ++ Bs)]) (by simp) (List.nil_subset _) (by seq_arith)
      (by seq_arith)
    exact h1.mono_bounds le_rfl (thrAppend_small_size (sizeList (As ++ Bs)))
  · /-- $i\le m$: a member of the family of all indices $<i+1$. -/
    have fam := derivesAll_thr_append (hyps := hyps) As Bs j (i + 1)
    have hm : As.length ≤ sizeList (As ++ Bs) := by
      have := length_le_sizeList As
      seq_arith
    exact (fam.derives (List.mem_map.2 ⟨i, List.mem_range.2 (Nat.lt_succ_self i),
      rfl⟩)).mono_bounds le_rfl (thrAppend_total_size hi hm)

/-! ### Append: the count of `As ++ Bs` is at most the sum of the counts -/

/-- The sequent `thr (i + j + 1) (As ++ Bs) ⟹ thr (i + 1) As, thr (j + 1) Bs`. -/
@[blueprint "def:thr-split-seq"
  (statement := /-- The \emph{split sequent} of indices $i,j$ of two lists $\mathbf A$,
    $\mathbf B$ is
    $T_{i+j+1}(\mathbf A,\mathbf B)\Rightarrow T_{i+1}(\mathbf A),T_{j+1}(\mathbf B)$. -/)]
def splitSeq (As Bs : List (Formula V)) (j i : ℕ) : Sequent V :=
  [thr (i + j + 1) (As ++ Bs)] ⟹ [thr (i + 1) As, thr (j + 1) Bs]

-- HINT: `have h : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) (n + 1)`; then `omega`.
@[blueprint "aux:thr-split-size-nil"
  (statement := /-- For every natural number $n$: $63\,(n+1)^4+(2n+4)\le126\,(n+1)^4$. -/)]
lemma thrSplit_size_nil (n : ℕ) : 63 * (n + 1) ^ 4 + (2 * n + 4) ≤ 126 * (n + 1) ^ 4 := by
  have h : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) (n + 1)
  have h1 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  nlinarith [h, h1]

@[blueprint "aux:thr-split-nil"
  (statement := /-- For the empty first list:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf B)+1,\ 126\,(|\mathbf B|+1)^4]\vdash_{\mathcal H}
    T_{i+j+1}(\mathbf B)\Rightarrow T_{0,i+1}(),T_{j+1}(\mathbf B)$ (monotonicity in the index,
    weakened). -/)]
theorem thrSplit_nil (Bs : List (Formula V)) (j i : ℕ) :
    Derives hyps (depthList Bs + 1) (126 * (sizeList Bs + 1) ^ 4) (splitSeq [] Bs j i) := by
  have m0 : Derives hyps (depthList Bs + 1) (63 * (sizeList Bs + 1) ^ 4)
      ([thr (i + j + 1) Bs] ⟹ [thr (j + 1) Bs]) := Derives.thr_mono Bs (by omega)
  have m1 := m0.weaken_le (L := 2 * sizeList Bs + 4) (Γ' := [thr (i + j + 1) Bs])
    (Δ' := [thr (i + 1) [], thr (j + 1) Bs]) (List.Subset.refl _) (by simp) (by seq_arith)
    (by seq_arith)
  exact m1.mono_bounds le_rfl (thrSplit_size_nil (sizeList Bs))

@[blueprint "aux:thr-split-step"
  (statement := /-- \emph{Split, one more argument.} Let $\mathcal H$ contain the split
    sequents $T_{k+j+1}(\mathbf A,\mathbf B)\Rightarrow T_{k+1}(\mathbf A),T_{j+1}(\mathbf B)$
    for $k\le i$. Then, with $n=|A,\mathbf A,\mathbf B|$,
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A,\mathbf B)+1,\ 120\,(n+1)^3]\vdash_{\mathcal H}
    T_{i+j+1}(A,\mathbf A,\mathbf B)\Rightarrow T_{i+1}(A,\mathbf A),T_{j+1}(\mathbf B)$. -/)]
theorem thrSplit_step {H : Set (Sequent V)} (A : Formula V) (As Bs : List (Formula V))
    (j i : ℕ) (hH : ∀ k, k ≤ i → splitSeq As Bs j k ∈ H) :
    Derives H (depthList (A :: (As ++ Bs)) + 1) (120 * (sizeList (A :: (As ++ Bs)) + 1) ^ 3)
      (splitSeq (A :: As) Bs j i) := by
  /-- Threshold left on $T_{i+j+1}(A,\mathbf A,\mathbf B)$. First premise: the hypothesis for
  $i$ and $T_{i+1}(\mathbf A)\Rightarrow T_{i+1}(A,\mathbf A)$. Second premise: for $i=0$,
  $A\Rightarrow T_1(A,\mathbf A)$; for $i=k+1$, the hypothesis for $k$ and
  $A,T_{k+1}(\mathbf A)\Rightarrow T_{k+2}(A,\mathbf A)$. -/
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: (As ++ Bs)) + 4 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: (As ++ Bs)) + 1 := ⟨_, rfl⟩
  have hcube := two_mul_add_three_le (sizeList (A :: (As ++ Bs)))
  have hA3 : (sizeList (A :: As) + 1) ^ 3 ≤ (sizeList (A :: (As ++ Bs)) + 1) ^ 3 :=
    Nat.pow_le_pow_left (by seq_arith) 3
  have e1 : Derives H D L
      ([thr (i + j + 1) (As ++ Bs)] ⟹ [thr (i + 1) As, thr (j + 1) Bs]) :=
    Derives.hyp_le (hH i le_rfl) (by seq_arith) (by seq_arith)
  have w : Derives H D (48 * (sizeList (A :: As) + 1) ^ 3)
      ([thr (i + 1) As] ⟹ [thr (i + 1) (A :: As)]) :=
    (Derives.thr_cons_weaken A As i).mono_bounds (by seq_arith) le_rfl
  have p1 : Derives H D (L + 48 * (sizeList (A :: As) + 1) ^ 3 + 5 * L)
      ([thr (i + j + 1) (As ++ Bs)] ⟹ [thr (i + 1) (A :: As), thr (j + 1) Bs]) :=
    e1.cut_le (Γ₁ := [thr (i + j + 1) (As ++ Bs)]) (Δ₁ := [thr (j + 1) Bs]) (Γ₂ := [])
      (Δ₂ := [thr (i + 1) (A :: As)]) w (List.Subset.refl _) (List.nil_subset _) (by simp)
      (by simp) (by seq_arith) (by seq_arith) (by seq_arith)
  have p2 : Derives H D (L + (5 * (2 * sizeList (A :: As) + 3) + L) + 5 * L)
      ([A, thr (i + j) (As ++ Bs)] ⟹ [thr (i + 1) (A :: As), thr (j + 1) Bs]) := by
    cases i with
    | zero =>
      have o : Derives H D (6 * sizeList (A :: As) + 6) ([A] ⟹ [thr 1 (A :: As)]) :=
        (Derives.or_intro (List.mem_cons_self ..)).mono_bounds (by seq_arith) le_rfl
      have o' := o.weaken_le (L := L) (Γ' := [A, thr (0 + j) (As ++ Bs)])
        (Δ' := [thr (0 + 1) (A :: As), thr (j + 1) Bs]) (by simp) (by simp) (by seq_arith)
        (by seq_arith)
      exact o'.mono_bounds le_rfl (by seq_arith)
    | succ k =>
      have hidx : k + j + 1 = k + 1 + j := by omega
      have e0 : Derives H D L
          ([thr (k + j + 1) (As ++ Bs)] ⟹ [thr (k + 1) As, thr (j + 1) Bs]) :=
        Derives.hyp_le (hH k (Nat.le_succ k)) (by seq_arith) (by seq_arith)
      have ci : Derives H D (5 * (2 * sizeList (A :: As) + 3))
          ([A, thr (k + 1) As] ⟹ [thr (k + 1 + 1) (A :: As)]) :=
        (Derives.thr_cons_intro A As (k + 1)).mono_bounds (by seq_arith) le_rfl
      have ci' : Derives H D (5 * (2 * sizeList (A :: As) + 3) + L)
          ([thr (k + 1) As, A] ⟹ [thr (k + 1 + 1) (A :: As)]) :=
        ci.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
      have q : Derives H D (L + (5 * (2 * sizeList (A :: As) + 3) + L) + 5 * L)
          ([A, thr (k + j + 1) (As ++ Bs)] ⟹ [thr (k + 1 + 1) (A :: As), thr (j + 1) Bs]) :=
        e0.cut_le (Γ₁ := [thr (k + j + 1) (As ++ Bs)]) (Δ₁ := [thr (j + 1) Bs]) (Γ₂ := [A])
          (Δ₂ := [thr (k + 1 + 1) (A :: As)]) ci' (by simp) (by simp) (by simp) (by simp)
          (by seq_arith) (by seq_arith) (by seq_arith)
      rw [hidx] at q
      exact q
  have r := Derives.rule₂_le (L := L)
    (S := [thr (i + j + 1) (A :: (As ++ Bs))] ⟹ [thr (i + 1) (A :: As), thr (j + 1) Bs])
    (.thrL (i + j) A (As ++ Bs) [] [thr (i + 1) (A :: As), thr (j + 1) Bs]) rfl rfl p1 p2
    (by seq_arith) (by seq_arith)
  exact r.mono_bounds (by seq_arith) (by seq_arith)

-- HINT: `(n' + 1) ^ 4 ≤ (n + 1) ^ 4` and `(n' + 1) ^ 3 ≤ (n + 1) ^ 3`
-- (`Nat.pow_le_pow_left (by omega) _`), so the first two terms increase when `n'` is replaced
-- by `n` (`Nat.mul_le_mul_left`); `(m + 1) * X = m * X + X` (`Nat.add_mul`, `Nat.one_mul`).
@[blueprint "aux:thr-split-size-step"
  (statement := /-- For natural numbers with $n'\le n$:
    $I\,126(n'+1)^4+m\,I\,120(n'+1)^3+I\,120(n+1)^3\le I\,126(n+1)^4+(m+1)\,I\,120(n+1)^3$. -/)]
lemma thrSplit_size_step (m I n n' : ℕ) (h : n' ≤ n) :
    I * (126 * (n' + 1) ^ 4) + m * (I * (120 * (n' + 1) ^ 3)) + I * (120 * (n + 1) ^ 3) ≤
      I * (126 * (n + 1) ^ 4) + (m + 1) * (I * (120 * (n + 1) ^ 3)) := by
  have h4 : (n' + 1) ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h3 : (n' + 1) ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : I * (126 * (n' + 1) ^ 4) ≤ I * (126 * (n + 1) ^ 4) :=
    Nat.mul_le_mul_left I (Nat.mul_le_mul_left 126 h4)
  have h2 : m * (I * (120 * (n' + 1) ^ 3)) ≤ m * (I * (120 * (n + 1) ^ 3)) :=
    Nat.mul_le_mul_left m (Nat.mul_le_mul_left I (Nat.mul_le_mul_left 120 h3))
  have h5 : (m + 1) * (I * (120 * (n + 1) ^ 3)) =
      m * (I * (120 * (n + 1) ^ 3)) + I * (120 * (n + 1) ^ 3) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

@[blueprint "aux:thr-split-family"
  (statement := /-- \emph{Split, all indices at once.} For lists $\mathbf A$ (of $m$ formulas)
    and $\mathbf B$ with $n=|\mathbf A,\mathbf B|$ and every $j$, $I$, one derivation of depth
    $\mathrm{dp}(\mathbf A,\mathbf B)+1$ and size at most
    $I\cdot126\,(n+1)^4+m\cdot I\cdot120\,(n+1)^3$ contains the sequents
    $T_{i+j+1}(\mathbf A,\mathbf B)\Rightarrow T_{i+1}(\mathbf A),T_{j+1}(\mathbf B)$,
    $i<I$. -/)]
theorem derivesAll_thr_split (As Bs : List (Formula V)) (j I : ℕ) :
    DerivesAll hyps (depthList (As ++ Bs) + 1)
      (I * (126 * (sizeList (As ++ Bs) + 1) ^ 4) +
        As.length * (I * (120 * (sizeList (As ++ Bs) + 1) ^ 3)))
      ((List.range I).map (splitSeq As Bs j)) := by
  induction As with
  | nil =>
    have key := (derivesAll_nil (hyps := hyps) (d := depthList Bs + 1)).step
      (Qs := (List.range I).map (splitSeq [] Bs j)) (t := 126 * (sizeList Bs + 1) ^ 4)
      fun Q hQ => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hQ
        exact thrSplit_nil Bs j i
    rw [List.length_map, List.length_range] at key
    exact key.mono_bounds le_rfl (by simp)
  | cons A As ih =>
    have key := (ih.mono_bounds (d' := depthList (A :: (As ++ Bs)) + 1) (by seq_arith)
      le_rfl).step (Qs := (List.range I).map (splitSeq (A :: As) Bs j))
      (t := 120 * (sizeList (A :: (As ++ Bs)) + 1) ^ 3) fun Q hQ => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hQ
        have hi' := List.mem_range.1 hi
        exact thrSplit_step A As Bs j i fun k hk =>
          Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 (lt_of_le_of_lt hk hi'), rfl⟩)
    rw [List.length_map, List.length_range] at key
    exact key.mono_bounds le_rfl
      (thrSplit_size_step As.length I (sizeList (A :: (As ++ Bs))) (sizeList (As ++ Bs))
        (by seq_arith))

-- HINT: `(i + 1) * (126 * (n + 1) ^ 4) ≤ (n + 1) * (126 * (n + 1) ^ 4)` and
-- `m * ((i + 1) * (120 * (n + 1) ^ 3)) ≤ (n + 1) * ((n + 1) * (120 * (n + 1) ^ 3))`
-- (`Nat.mul_le_mul`, `omega`); the sum of the two bounds is `246 * (n + 1) ^ 5` (`ring`).
@[blueprint "aux:thr-split-size-total"
  (statement := /-- For natural numbers with $i+1\le n$ and $m\le n$:
    $(i+1)\,126\,(n+1)^4+m\,(i+1)\,120\,(n+1)^3\le246\,(n+1)^5$. -/)]
lemma thrSplit_total_size {i m n : ℕ} (hi : i + 1 ≤ n) (hm : m ≤ n) :
    (i + 1) * (126 * (n + 1) ^ 4) + m * ((i + 1) * (120 * (n + 1) ^ 3)) ≤
      246 * (n + 1) ^ 5 := by
  have h1 : (i + 1) * (126 * (n + 1) ^ 4) ≤ (n + 1) * (126 * (n + 1) ^ 4) :=
    Nat.mul_le_mul_right _ (by omega : i + 1 ≤ n + 1)
  have h2 : m * ((i + 1) * (120 * (n + 1) ^ 3)) ≤ (n + 1) * ((n + 1) * (120 * (n + 1) ^ 3)) :=
    Nat.mul_le_mul (by omega : m ≤ n + 1) (Nat.mul_le_mul_right _ (by omega : i + 1 ≤ n + 1))
  have h3 : (n + 1) * (126 * (n + 1) ^ 4) + (n + 1) * ((n + 1) * (120 * (n + 1) ^ 3))
      = 246 * (n + 1) ^ 5 := by ring
  linarith

@[blueprint "lem:thr-append-split"
  (statement := /-- \emph{Append, upper bound.} For lists $\mathbf A$, $\mathbf B$ with
    $n=|\mathbf A,\mathbf B|$ and all $i,j$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A,\mathbf B)+1,\ 246\,(n+1)^5]\vdash_{\mathcal H}
    T_{i+j+1}(\mathbf A,\mathbf B)\Rightarrow T_{i+1}(\mathbf A),T_{j+1}(\mathbf B)$. -/)]
theorem Derives.thr_append_split (As Bs : List (Formula V)) (i j : ℕ) :
    Derives hyps (depthList (As ++ Bs) + 1) (246 * (sizeList (As ++ Bs) + 1) ^ 5)
      ([thr (i + j + 1) (As ++ Bs)] ⟹ [thr (i + 1) As, thr (j + 1) Bs]) := by
  rcases Nat.lt_or_ge (As ++ Bs).length (i + j + 1) with h | h
  · /-- $i+j+1$ larger than the number of arguments: the initial sequent
    $T_{i+j+1}(\mathbf A,\mathbf B)\Rightarrow$, weakened. -/
    have h0 : Derives hyps (depthList (As ++ Bs) + 1) (2 * sizeList (As ++ Bs) + 4)
        ([thr (i + j + 1) (As ++ Bs)] ⟹ []) :=
      (Derives.thr_of_length_lt h).mono_bounds le_rfl (by omega)
    have h1 := h0.weaken_le (L := 2 * sizeList (As ++ Bs) + 4)
      (Γ' := [thr (i + j + 1) (As ++ Bs)]) (Δ' := [thr (i + 1) As, thr (j + 1) Bs])
      (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds le_rfl (thrAppend_small_size (sizeList (As ++ Bs)))
  · /-- Otherwise $i+1\le n$: a member of the family of all indices $<i+1$. -/
    have fam := derivesAll_thr_split (hyps := hyps) As Bs j (i + 1)
    have hlen := length_le_sizeList (As ++ Bs)
    have hm : As.length ≤ sizeList (As ++ Bs) := by
      have := length_le_sizeList As
      seq_arith
    exact (fam.derives (List.mem_map.2 ⟨i, List.mem_range.2 (Nat.lt_succ_self i),
      rfl⟩)).mono_bounds le_rfl (thrSplit_total_size (by omega) hm)

end PTK

end TC0SubExp
