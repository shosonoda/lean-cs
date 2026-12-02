import TC0SubExp.Proof.CaseSplit
import TC0SubExp.Proof.Substitution

/-!
# The threshold toolkit of PTK, part 1 (generic fact G3: monotonicity, cons rules, evaluation)

Theorem module on the definitions of `TC0SubExp.Defs.PTK`: derived rules about the threshold
connective, with explicit size and depth bounds. With `n = sizeList As` (the total size of the
arguments):

* `PTK.DerivesAll hyps d s Ps`: one derivation of depth `≤ d` and size `≤ s` contains all the
  sequents of the list `Ps` (the dag-like inductions on the argument list keep a whole family
  `(S_i)_{i<J}` of sequents per suffix; a tree-like bookkeeping would be exponential).
* Budget forms of the combinators of `Proof/Compose.lean` (`Derives.rule₀_le`, `rule₁_le`,
  `rule₂_le`, `weaken_le`, `cut_le`): every new line is charged `L`, a bound on its size.
* Constants: `Derives.thr_zero`, `Derives.thr_of_length_lt`, `Derives.thr_succ_nil`.
* Monotonicity in the index: `Derives.thr_succ_le` (`thr (j+1) As ⟹ thr j As`, size
  `48 (n+1)^3`), `Derives.thr_mono` (`thr j As ⟹ thr i As` for `i ≤ j`, size `63 (n+1)^4`).
* Cons rules: `Derives.thr_cons_left` (`thr (j+1) (A :: As) ⟹ thr (j+1) As, A`),
  `Derives.thr_cons_pred`, `Derives.thr_cons_intro`, `Derives.thr_cons_weaken`,
  `Derives.thr_cons_neg`, and their variants for all indices.
* Conjunction and disjunction: `Derives.and_elim`, `Derives.or_intro`, binary rules.
* Evaluation: `Derives.eval_true`, `Derives.eval_false`: under the literals of an assignment of
  the variables of `C`, the formula `C` is provably equal to its truth value, with size
  `78 |C|^5 (q+1)` and depth `max (dp C) 1`.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp

universe u

open Formula

/-- `seq_arith` unfolds the size and the depth of explicit sequents and formulas (in the goal and
in the hypotheses) and closes the remaining linear goal by `omega`. -/
macro "seq_arith" : tactic =>
  `(tactic| ((try simp only [Sequent.size_mk, Sequent.depth_mk, sizeList_cons, sizeList_nil,
      sizeList_append, depthList_cons, depthList_nil, depthList_append, size_thr, size_neg,
      size_var, depth_thr, depth_neg, depth_var, List.length_cons, List.length_nil] at *) <;>
    omega))

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {S P : Sequent V} {d d' s s' s₁ s₂ t L : ℕ}
  {A B : Formula V} {Γ Δ Γ' Δ' Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)} {Ps Qs : List (Sequent V)}

/-! ### Simultaneous derivations of a list of sequents -/

/-- `DerivesAll hyps d s Ps`: some derivation from `hyps` of depth at most `d` and size at most
`s` contains every sequent of the list `Ps` as a line. -/
@[blueprint "def:ptk-derives-all"
  (statement := /-- $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ for a finite list $L$ of sequents:
    one PTK derivation from $\mathcal H$ of depth at most $d$ and size at most $s$ contains every
    sequent of $L$ as a line. -/)]
def DerivesAll (hyps : Set (Sequent V)) (d s : ℕ) (Ps : List (Sequent V)) : Prop :=
  ∃ π : Derivation V, IsDerivation hyps π ∧ (∀ P ∈ Ps, P ∈ π) ∧
    Derivation.depth π ≤ d ∧ Derivation.size π ≤ s

-- HINT: `rw [List.map_const', List.sum_replicate_nat]` (the list is `replicate l.length t`), or
-- induction on `l` with `simp [Nat.add_mul]` and `omega` in the `cons` case.
@[blueprint "aux:thr-sum-map-const"
  (statement := /-- For a list $L$ and $t\in\mathbb N$: $\sum_{x\in L}t=|L|\cdot t$. -/)]
lemma sum_map_const {α : Type*} (l : List α) (t : ℕ) : (l.map fun _ => t).sum = l.length * t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

@[blueprint "aux:thr-derives-all-nil"
  (statement := /-- The empty list of sequents is derived by the empty derivation. -/)]
theorem derivesAll_nil : DerivesAll hyps d 0 [] :=
  ⟨[], isDerivation_nil, by simp, by simp, by simp⟩

@[blueprint "aux:thr-derives-all-mono"
  (statement := /-- $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ is monotone in $d$ and in $s$. -/)]
theorem DerivesAll.mono_bounds (h : DerivesAll hyps d s Ps) (hd : d ≤ d') (hs : s ≤ s') :
    DerivesAll hyps d' s' Ps := by
  obtain ⟨π, hπ, hmem, hd₁, hs₁⟩ := h
  exact ⟨π, hπ, hmem, hd₁.trans hd, hs₁.trans hs⟩

@[blueprint "aux:thr-derives-all-derives"
  (statement := /-- If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ and $P\in L$, then
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}P$. -/)]
theorem DerivesAll.derives (h : DerivesAll hyps d s Ps) (hP : P ∈ Ps) : Derives hyps d s P := by
  obtain ⟨π, hπ, hmem, hd, hs⟩ := h
  exact derives_iff_exists_mem.2 ⟨π, hπ, hmem P hP, hd, hs⟩

@[blueprint "aux:thr-derives-all-cons"
  (statement := /-- If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ and
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}P$, then
    $\mathsf{PTK}[d,s+t]\vdash_{\mathcal H}(P,L)$. -/)]
theorem DerivesAll.cons (h : DerivesAll hyps d s Ps) (hP : Derives hyps d t P) :
    DerivesAll hyps d (s + t) (P :: Ps) := by
  obtain ⟨π, hπ, hmem, hd, hs⟩ := h
  obtain ⟨π', hπ', hl, hd', hs'⟩ := hP
  refine ⟨π ++ π', hπ.append hπ', ?_, ?_, ?_⟩
  · intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact List.mem_append_right _ (List.mem_of_getLast? hl)
    · exact List.mem_append_left _ (hmem Q hQ)
  · rw [Derivation.depth_append]
    exact max_le hd hd'
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs hs'

@[blueprint "lem:thr-derives-all-step"
  (statement := /-- \emph{One level of a dag-like induction.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ and every sequent $Q$ of a list $L'$ satisfies
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H\cup L}Q$, then
    $\mathsf{PTK}[d,\ s+|L'|\cdot t]\vdash_{\mathcal H}L'$: the derivation of $L$ is used once. -/)]
theorem DerivesAll.step (h : DerivesAll hyps d s Ps)
    (hQ : ∀ Q ∈ Qs, Derives (hyps ∪ {P | P ∈ Ps}) d t Q) :
    DerivesAll hyps d (s + Qs.length * t) Qs := by
  /-- Concatenate the derivation of $L$ with derivations of the sequents of $L'$ from
  $\mathcal H\cup L$. -/
  obtain ⟨π, hπ, hmem, hd, hs⟩ := h
  obtain ⟨π', hπ', hmem', hd', hs'⟩ :=
    exists_isDerivation_of_forall_derives Qs (s := fun _ => t) hQ
  refine ⟨π ++ π', hπ.append_of_forall_mem hπ' ?_,
    fun Q hQ' => List.mem_append_right _ (hmem' Q hQ'), ?_, ?_⟩
  · rintro H (hH | hH)
    · exact Or.inl hH
    · exact Or.inr (hmem H hH)
  · rw [Derivation.depth_append]
    exact max_le hd hd'
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs (hs'.trans (sum_map_const Qs t).le)

/-! ### Budget forms of the combinators -/

@[blueprint "aux:thr-hyp-le"
  (statement := /-- A hypothesis $S\in\mathcal H$ of depth $\le d$ and size $\le L$:
    $\mathsf{PTK}[d,L]\vdash_{\mathcal H}S$. -/)]
theorem Derives.hyp_le (h : S ∈ hyps) (hd : S.depth ≤ d) (hL : S.size ≤ L) : Derives hyps d L S :=
  (Derives.of_hyp h).mono_bounds hd hL

@[blueprint "aux:thr-rule-zero-le"
  (statement := /-- An initial sequent $S$ of depth $\le d$ and size $\le L$:
    $\mathsf{PTK}[d,L]\vdash_{\mathcal H}S$. -/)]
theorem Derives.rule₀_le (r : Rule V) (hr : r.premises = []) (hc : r.conclusion = S)
    (hd : S.depth ≤ d) (hL : S.size ≤ L) : Derives hyps d L S := by
  subst hc
  exact (Derives.of_rule₀ r hr).mono_bounds hd hL

@[blueprint "aux:thr-rule-one-le"
  (statement := /-- A rule instance with one premise $P$ and conclusion $S$ of depth $\le d$ and
    size $\le L$: from $\mathsf{PTK}[d,s]\vdash_{\mathcal H}P$ infer
    $\mathsf{PTK}[d,s+L]\vdash_{\mathcal H}S$. -/)]
theorem Derives.rule₁_le (r : Rule V) (hr : r.premises = [P]) (hc : r.conclusion = S)
    (h : Derives hyps d s P) (hd : S.depth ≤ d) (hL : S.size ≤ L) : Derives hyps d (s + L) S := by
  subst hc
  exact (Derives.of_rule₁ r hr h).mono_bounds (max_le le_rfl hd) (Nat.add_le_add_left hL _)

@[blueprint "aux:thr-rule-two-le"
  (statement := /-- A rule instance with two premises $P_1,P_2$ and conclusion $S$ of depth
    $\le d$ and size $\le L$: from $\mathsf{PTK}[d,s_i]\vdash_{\mathcal H}P_i$ infer
    $\mathsf{PTK}[d,s_1+s_2+L]\vdash_{\mathcal H}S$. -/)]
theorem Derives.rule₂_le (r : Rule V) {P₁ P₂ : Sequent V} (hr : r.premises = [P₁, P₂])
    (hc : r.conclusion = S) (h₁ : Derives hyps d s₁ P₁) (h₂ : Derives hyps d s₂ P₂)
    (hd : S.depth ≤ d) (hL : S.size ≤ L) : Derives hyps d (s₁ + s₂ + L) S := by
  subst hc
  exact (Derives.of_rule₂ r hr h₁ h₂).mono_bounds (max_le le_rfl hd) (Nat.add_le_add_left hL _)

@[blueprint "aux:thr-weaken-le"
  (statement := /-- Weakening to a sequent $\Gamma'\Rightarrow\Delta'$ of depth $\le d$ and size
    $\le L$: from $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$ with
    $\Gamma\subseteq\Gamma'$, $\Delta\subseteq\Delta'$ infer
    $\mathsf{PTK}[d,s+L]\vdash_{\mathcal H}\Gamma'\Rightarrow\Delta'$. -/)]
theorem Derives.weaken_le (h : Derives hyps d s (Γ ⟹ Δ)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (hd : Sequent.depth (Γ' ⟹ Δ') ≤ d) (hL : Sequent.size (Γ' ⟹ Δ') ≤ L) :
    Derives hyps d (s + L) (Γ' ⟹ Δ') :=
  (h.weaken_of_depth_le hΓ hΔ hd).mono_bounds le_rfl (Nat.add_le_add_left hL s)

@[blueprint "aux:thr-cut-le"
  (statement := /-- Cut with contexts and a budget: from
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow A,\Delta_1$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}A,\Gamma_2\Rightarrow\Delta_2$ infer
    $\mathsf{PTK}[d,s_1+s_2+5L]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$, if
    $\Gamma_1,\Gamma_2\subseteq\Gamma$, $\Delta_1,\Delta_2\subseteq\Delta$, the sequent
    $\Gamma\Rightarrow\Delta$ has depth $\le d$ and size $\le L$, and $|A|\le L$. -/)]
theorem Derives.cut_le (h₁ : Derives hyps d s₁ (Γ₁ ⟹ A :: Δ₁))
    (h₂ : Derives hyps d s₂ (A :: Γ₂ ⟹ Δ₂)) (hΓ₁ : Γ₁ ⊆ Γ) (hΓ₂ : Γ₂ ⊆ Γ) (hΔ₁ : Δ₁ ⊆ Δ)
    (hΔ₂ : Δ₂ ⊆ Δ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) (hL : Sequent.size (Γ ⟹ Δ) ≤ L)
    (hA : A.size ≤ L) : Derives hyps d (s₁ + s₂ + 5 * L) (Γ ⟹ Δ) :=
  (h₁.cut_of_subset h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂).mono_bounds (max_le le_rfl hd) (by omega)

/-! ### Constants -/

@[blueprint "aux:thr-zero"
  (statement := /-- $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ |\mathbf A|+2]\vdash_{\mathcal H}\
    \Rightarrow T_{m,0}(\mathbf A)$ (initial sequent). -/)]
theorem Derives.thr_zero (As : List (Formula V)) :
    Derives hyps (depthList As + 1) (sizeList As + 2) ([] ⟹ [thr 0 As]) :=
  Derives.rule₀_le (.top As) rfl rfl (by seq_arith) (by seq_arith)

@[blueprint "aux:thr-of-length-lt"
  (statement := /-- For $j>m$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ |\mathbf A|+2]\vdash_{\mathcal H}
    T_{m,j}(\mathbf A)\Rightarrow$ (initial sequent). -/)]
theorem Derives.thr_of_length_lt {As : List (Formula V)} {j : ℕ} (h : As.length < j) :
    Derives hyps (depthList As + 1) (sizeList As + 2) ([thr j As] ⟹ []) :=
  Derives.rule₀_le (.bot j As h) rfl rfl (by seq_arith) (by seq_arith)

@[blueprint "aux:thr-succ-nil"
  (statement := /-- For $j\ge1$: $\mathsf{PTK}[1,2]\vdash_{\mathcal H}T_{0,j}()\Rightarrow$. -/)]
theorem Derives.thr_succ_nil (j : ℕ) :
    Derives hyps 1 2 ([thr (j + 1) ([] : List (Formula V))] ⟹ []) :=
  (Derives.thr_of_length_lt (hyps := hyps) (As := []) (j := j + 1) (by simp)).mono_bounds
    (by seq_arith) (by seq_arith)

/-! ### Monotonicity in the index -/

/-- The sequent `thr (j+1) As ⟹ thr j As`. -/
@[blueprint "def:thr-mono-seq"
  (statement := /-- The \emph{monotonicity sequent} of index $j$ of a list $\mathbf A$ of $m$
    formulas is $T_{m,j+1}(\mathbf A)\Rightarrow T_{m,j}(\mathbf A)$. -/)]
def monoSeq (As : List (Formula V)) (j : ℕ) : Sequent V := [thr (j + 1) As] ⟹ [thr j As]

/-- The list of the sequents `thr (j+1) As ⟹ thr j As`, `j < J`. -/
@[blueprint "def:thr-mono-list"
  (statement := /-- The list of the monotonicity sequents of indices $j<J$ of a list
    $\mathbf A$. -/)]
def monoList (As : List (Formula V)) (J : ℕ) : List (Sequent V) :=
  (List.range J).map (monoSeq As)

-- HINT: `unfold monoList`; `exact List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩`.
@[blueprint "aux:thr-mono-list-mem"
  (statement := /-- For $i<J$, the monotonicity sequent of index $i$ is in the list of those of
    indices $<J$. -/)]
lemma mem_monoList {As : List (Formula V)} {J i : ℕ} (h : i < J) :
    monoSeq As i ∈ monoList As J := by
  unfold monoList
  exact List.mem_map.2 ⟨i, List.mem_range.2 h, rfl⟩

-- HINT: `unfold monoList at h`; `obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h`;
-- `exact ⟨i, List.mem_range.1 hi, rfl⟩`.
@[blueprint "aux:thr-mono-list-exists"
  (statement := /-- Every sequent of the list of the monotonicity sequents of indices $<J$ is
    the monotonicity sequent of some index $i<J$. -/)]
lemma exists_of_mem_monoList {As : List (Formula V)} {J : ℕ} {Q : Sequent V}
    (h : Q ∈ monoList As J) : ∃ i, i < J ∧ Q = monoSeq As i := by
  unfold monoList at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact ⟨i, List.mem_range.1 hi, rfl⟩

-- HINT: `simp [monoList]` (`List.length_map`, `List.length_range`).
@[blueprint "aux:thr-mono-list-length"
  (statement := /-- The list of the monotonicity sequents of indices $<J$ has $J$ entries. -/)]
lemma length_monoList (As : List (Formula V)) (J : ℕ) : (monoList As J).length = J := by
  simp [monoList]

@[blueprint "aux:thr-mono-nil"
  (statement := /-- $\mathsf{PTK}[1,6]\vdash_{\mathcal H}T_{0,i+1}()\Rightarrow T_{0,i}()$
    (the initial sequent $T_{0,i+1}()\Rightarrow$, then weakening). -/)]
theorem thrMono_nil (i : ℕ) : Derives hyps 1 6 (monoSeq ([] : List (Formula V)) i) := by
  have h0 : Derives hyps 1 3 ([thr (i + 1) ([] : List (Formula V))] ⟹ []) :=
    (Derives.thr_succ_nil i).mono_bounds le_rfl (by omega)
  exact h0.weaken_le (L := 3) (List.Subset.refl _) (List.nil_subset _) (by seq_arith)
    (by seq_arith)

@[blueprint "aux:thr-mono-step"
  (statement := /-- \emph{Monotonicity, one more argument.} Let $\mathcal H$ contain the
    monotonicity sequents of indices $\le j$ of $\mathbf A$. Then the monotonicity sequent of
    index $j$ of $(A,\mathbf A)$ has a derivation from $\mathcal H$ of depth
    $\mathrm{dp}(A,\mathbf A)+1$ and size at most $16\,(2|A,\mathbf A|+3)$. -/)]
theorem thrMono_step {H : Set (Sequent V)} (A : Formula V) (As : List (Formula V)) (j : ℕ)
    (hH : ∀ i, i ≤ j → monoSeq As i ∈ H) :
    Derives H (depthList (A :: As) + 1) (16 * (2 * sizeList (A :: As) + 3))
      (monoSeq (A :: As) j) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
  cases j with
  | zero =>
    /-- $j=0$: the initial sequent $\Rightarrow T_{m,0}(A,\mathbf A)$, then weakening. -/
    have h0 : Derives H D L ([] ⟹ [thr 0 (A :: As)]) :=
      Derives.rule₀_le (.top (A :: As)) rfl rfl (by seq_arith) (by seq_arith)
    have h1 : Derives H D (L + L) ([thr (0 + 1) (A :: As)] ⟹ [thr 0 (A :: As)]) :=
      h0.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds (by seq_arith) (by seq_arith)
  | succ j =>
    /-- $j+1$: with $U=T_{j+1}(\mathbf A)$ and $V=T_j(\mathbf A)$, the hypotheses are
    $T_{j+2}(\mathbf A)\Rightarrow U$ and $U\Rightarrow V$. Threshold right gives
    $T_{j+2}(\mathbf A)\Rightarrow T_{j+1}(A,\mathbf A)$ (from
    $T_{j+2}(\mathbf A)\Rightarrow A,U$ and $T_{j+2}(\mathbf A)\Rightarrow V$) and
    $A,U\Rightarrow T_{j+1}(A,\mathbf A)$ (from $A,U\Rightarrow A,U$ and $A,U\Rightarrow V$);
    threshold left concludes. -/
    have e0 : Derives H D L ([thr (j + 1 + 1) As] ⟹ [thr (j + 1) As]) :=
      Derives.hyp_le (hH (j + 1) le_rfl) (by seq_arith) (by seq_arith)
    have e1 : Derives H D L ([thr (j + 1) As] ⟹ [thr j As]) :=
      Derives.hyp_le (hH j (Nat.le_succ j)) (by seq_arith) (by seq_arith)
    have p1 : Derives H D (L + L) ([thr (j + 1 + 1) As] ⟹ [A, thr (j + 1) As]) :=
      e0.weaken_le (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
    have p2 : Derives H D (L + L + 5 * L) ([thr (j + 1 + 1) As] ⟹ [thr j As]) :=
      e0.cut_le (Γ₁ := [thr (j + 1 + 1) As]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr j As]) e1
        (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    have a : Derives H D (L + L + (L + L + 5 * L) + L)
        ([thr (j + 1 + 1) As] ⟹ [thr (j + 1) (A :: As)]) :=
      Derives.rule₂_le (.thrR j A As [thr (j + 1 + 1) As] []) rfl rfl p1 p2 (by seq_arith)
        (by seq_arith)
    have q0 : Derives H D L ([A] ⟹ [A]) :=
      Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    have q1 : Derives H D (L + L) ([A, thr (j + 1) As] ⟹ [A, thr (j + 1) As]) :=
      q0.weaken_le (by simp) (by simp) (by seq_arith) (by seq_arith)
    have q2 : Derives H D (L + L) ([A, thr (j + 1) As] ⟹ [thr j As]) :=
      e1.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have b : Derives H D (L + L + (L + L) + L)
        ([A, thr (j + 1) As] ⟹ [thr (j + 1) (A :: As)]) :=
      Derives.rule₂_le (.thrR j A As [A, thr (j + 1) As] []) rfl rfl q1 q2 (by seq_arith)
        (by seq_arith)
    have c : Derives H D (L + L + (L + L + 5 * L) + L + (L + L + (L + L) + L) + L)
        ([thr (j + 1 + 1) (A :: As)] ⟹ [thr (j + 1) (A :: As)]) :=
      Derives.rule₂_le (.thrL (j + 1) A As [] [thr (j + 1) (A :: As)]) rfl rfl a b
        (by seq_arith) (by seq_arith)
    exact c.mono_bounds (by seq_arith) (by seq_arith)

-- HINT: `have h1 : 2 * n' + 3 ≤ 2 * n + 3 := by omega`, then
-- `have h2 := Nat.mul_le_mul_left (m + 1) (Nat.mul_le_mul_left J (Nat.mul_le_mul_left 16 h1))`
-- and `nlinarith [h2]` (or rewrite the right-hand side with `Nat.add_mul` and `Nat.one_mul`).
@[blueprint "aux:thr-mono-size-step"
  (statement := /-- For natural numbers with $n'\le n$:
    $(m+1)\,J\,16(2n'+3)+J\,16(2n+3)\le(m+2)\,J\,16(2n+3)$. -/)]
lemma thrMono_size_step (m J n n' : ℕ) (h : n' ≤ n) :
    (m + 1) * (J * (16 * (2 * n' + 3))) + J * (16 * (2 * n + 3)) ≤
      (m + 1 + 1) * (J * (16 * (2 * n + 3))) := by
  have h1 : 2 * n' + 3 ≤ 2 * n + 3 := by omega
  have h2 : 16 * (2 * n' + 3) ≤ 16 * (2 * n + 3) := Nat.mul_le_mul_left 16 h1
  have h3 : J * (16 * (2 * n' + 3)) ≤ J * (16 * (2 * n + 3)) := Nat.mul_le_mul_left J h2
  have h4 : (m + 1) * (J * (16 * (2 * n' + 3))) ≤ (m + 1) * (J * (16 * (2 * n + 3))) :=
    Nat.mul_le_mul_left (m + 1) h3
  have h5 : (m + 1) * (J * (16 * (2 * n + 3))) + J * (16 * (2 * n + 3)) =
      (m + 1 + 1) * (J * (16 * (2 * n + 3))) := by ring
  omega

@[blueprint "lem:thr-mono-all"
  (statement := /-- \emph{Monotonicity, all indices at once.} For a list $\mathbf A$ of $m$
    formulas and every $J$, one derivation of depth $\mathrm{dp}(\mathbf A)+1$ and size at most
    $(m+1)\cdot J\cdot16\,(2|\mathbf A|+3)$ contains all the sequents
    $T_{m,j+1}(\mathbf A)\Rightarrow T_{m,j}(\mathbf A)$, $j<J$. -/)]
theorem derivesAll_thrMono (As : List (Formula V)) (J : ℕ) :
    DerivesAll hyps (depthList As + 1) ((As.length + 1) * (J * (16 * (2 * sizeList As + 3))))
      (monoList As J) := by
  /-- Induction on the list: the family for $(A,\mathbf A)$ is derived from the family for
  $\mathbf A$, which is used as a set of hypotheses and derived once. -/
  induction As with
  | nil =>
    refine ((derivesAll_nil (hyps := hyps) (d := depthList ([] : List (Formula V)) + 1)).step
      (Qs := monoList [] J) (t := 6) ?_).mono_bounds le_rfl ?_
    · intro Q hQ
      obtain ⟨i, -, rfl⟩ := exists_of_mem_monoList hQ
      exact (thrMono_nil i).mono_bounds (by seq_arith) le_rfl
    · rw [length_monoList]
      seq_arith
  | cons A As ih =>
    refine ((ih.mono_bounds ?_ le_rfl).step (Qs := monoList (A :: As) J)
      (t := 16 * (2 * sizeList (A :: As) + 3)) ?_).mono_bounds le_rfl ?_
    · seq_arith
    · intro Q hQ
      obtain ⟨i, hi, rfl⟩ := exists_of_mem_monoList hQ
      exact thrMono_step A As i fun k hk => Or.inr (mem_monoList (lt_of_le_of_lt hk hi))
    · rw [length_monoList]
      exact thrMono_size_step As.length J (sizeList (A :: As)) (sizeList As) (by seq_arith)

-- HINT: `have h1 : (m + 1) * (j + 1) ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)`,
-- `have h2 : 16 * (2 * n + 3) ≤ 48 * (n + 1) := by omega`; then
-- `calc _ = (m + 1) * (j + 1) * (16 * (2 * n + 3)) := by ring`
-- `  _ ≤ (n + 1) * (n + 1) * (48 * (n + 1)) := Nat.mul_le_mul h1 h2`  `  _ = _ := by ring`.
@[blueprint "aux:thr-mono-size-le"
  (statement := /-- For natural numbers with $j<m\le n$:
    $(m+1)(j+1)\,16(2n+3)\le48\,(n+1)^3$. -/)]
lemma thrMono_size_le {m j n : ℕ} (hj : j < m) (hm : m ≤ n) :
    (m + 1) * ((j + 1) * (16 * (2 * n + 3))) ≤ 48 * (n + 1) ^ 3 := by
  have h1 : (m + 1) * (j + 1) ≤ (n + 1) * (n + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : 16 * (2 * n + 3) ≤ 48 * (n + 1) := by omega
  calc (m + 1) * ((j + 1) * (16 * (2 * n + 3)))
      = (m + 1) * (j + 1) * (16 * (2 * n + 3)) := by ring
    _ ≤ (n + 1) * (n + 1) * (48 * (n + 1)) := Nat.mul_le_mul h1 h2
    _ = 48 * (n + 1) ^ 3 := by ring

-- HINT: `have h : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)`; then `omega`
-- (or `nlinarith [sq_nonneg n, pow_pos (Nat.succ_pos n) 3]` after `ring_nf`).
@[blueprint "aux:thr-lin-le-cube"
  (statement := /-- For every natural number $n$: $2n+3\le3\,(n+1)^3$. -/)]
lemma two_mul_add_three_le (n : ℕ) : 2 * n + 3 ≤ 3 * (n + 1) ^ 3 := by
  have h : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
  omega

@[blueprint "lem:thr-mono"
  (statement := /-- \emph{Monotonicity in the index, one step.} For a list $\mathbf A$ of $m$
    formulas of total size $n$ and every $j$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 48\,(n+1)^3]\vdash_{\mathcal H}
    T_{m,j+1}(\mathbf A)\Rightarrow T_{m,j}(\mathbf A)$. -/)]
theorem Derives.thr_succ_le (As : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList As + 1) (48 * (sizeList As + 1) ^ 3)
      ([thr (j + 1) As] ⟹ [thr j As]) := by
  rcases Nat.lt_or_ge j As.length with hj | hj
  · /-- $j<m$: a member of the family of all indices $<j+1$. -/
    have h := (derivesAll_thrMono (hyps := hyps) As (j + 1)).derives
      (mem_monoList (As := As) (Nat.lt_succ_self j))
    exact h.mono_bounds le_rfl (thrMono_size_le hj (length_le_sizeList As))
  · /-- $j\ge m$: the initial sequent $T_{m,j+1}(\mathbf A)\Rightarrow$, then weakening. -/
    have h0 : Derives hyps (depthList As + 1) (2 * sizeList As + 3) ([thr (j + 1) As] ⟹ []) :=
      (Derives.thr_of_length_lt (Nat.lt_succ_of_le hj)).mono_bounds le_rfl (by omega)
    have h1 := h0.weaken_le (L := 2 * sizeList As + 3) (Γ' := [thr (j + 1) As])
      (Δ' := [thr j As]) (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)
    have := two_mul_add_three_le (sizeList As)
    exact h1.mono_bounds le_rfl (by omega)

-- HINT: `have h := two_mul_add_three_le n`; the right-hand side is
-- `(k + 1) * (63 * (n + 1) ^ 3) + 63 * (n + 1) ^ 3` (`Nat.add_mul`, `Nat.one_mul`), and
-- `48 c + 5 (2 n + 3) ≤ 48 c + 15 c = 63 c` for `c = (n + 1) ^ 3`: `nlinarith [h]` or
-- `rw [Nat.add_mul (k + 1) 1, Nat.one_mul]; omega`.
@[blueprint "aux:thr-add-size-step"
  (statement := /-- For natural numbers $k,n$, with $c=(n+1)^3$:
    $48c+(k+1)\,63c+5(2n+3)\le(k+2)\,63c$. -/)]
lemma thrAdd_size_step (k n : ℕ) :
    48 * (n + 1) ^ 3 + (k + 1) * (63 * (n + 1) ^ 3) + 5 * (2 * n + 3) ≤
      (k + 1 + 1) * (63 * (n + 1) ^ 3) := by
  have h := two_mul_add_three_le n
  rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
  nlinarith [h]

@[blueprint "aux:thr-mono-add"
  (statement := /-- For a list $\mathbf A$ of total size $n$ and all $i,k$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ (k+1)\cdot63\,(n+1)^3]\vdash_{\mathcal H}
    T_{m,i+k}(\mathbf A)\Rightarrow T_{m,i}(\mathbf A)$. -/)]
theorem Derives.thr_add_le (As : List (Formula V)) (i k : ℕ) :
    Derives hyps (depthList As + 1) ((k + 1) * (63 * (sizeList As + 1) ^ 3))
      ([thr (i + k) As] ⟹ [thr i As]) := by
  /-- Induction on $k$: an identity for $k=0$; one step of monotonicity and a cut for $k+1$. -/
  induction k with
  | zero =>
    have h0 : Derives hyps (depthList As + 1) (2 * sizeList As + 3)
        ([thr (i + 0) As] ⟹ [thr i As]) :=
      Derives.rule₀_le (.ax (thr i As)) rfl rfl (by seq_arith) (by seq_arith)
    have := two_mul_add_three_le (sizeList As)
    exact h0.mono_bounds le_rfl (by omega)
  | succ k ih =>
    have h1 : Derives hyps (depthList As + 1) (48 * (sizeList As + 1) ^ 3)
        ([thr (i + k + 1) As] ⟹ [thr (i + k) As]) := Derives.thr_succ_le As (i + k)
    have h2 := h1.cut_le (Γ₁ := [thr (i + k + 1) As]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr i As])
      (Γ := [thr (i + k + 1) As]) (Δ := [thr i As]) (L := 2 * sizeList As + 3) ih
      (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _)
      (by seq_arith) (by seq_arith) (by seq_arith)
    exact h2.mono_bounds le_rfl (thrAdd_size_step k (sizeList As))

-- HINT: `(k + 1) * (63 * (n + 1) ^ 3) ≤ (n + 1) * (63 * (n + 1) ^ 3)` by
-- `Nat.mul_le_mul_right _ (by omega)`, and the right-hand side is `63 * (n + 1) ^ 4` by `ring`.
@[blueprint "aux:thr-mono-size-pow"
  (statement := /-- For natural numbers $k\le n$: $(k+1)\,63\,(n+1)^3\le63\,(n+1)^4$. -/)]
lemma thrMono_size_pow {k n : ℕ} (h : k ≤ n) :
    (k + 1) * (63 * (n + 1) ^ 3) ≤ 63 * (n + 1) ^ 4 := by
  have h1 : k + 1 ≤ n + 1 := by omega
  have h2 : (k + 1) * (63 * (n + 1) ^ 3) ≤ (n + 1) * (63 * (n + 1) ^ 3) :=
    Nat.mul_le_mul_right _ h1
  have h3 : (n + 1) * (63 * (n + 1) ^ 3) = 63 * (n + 1) ^ 4 := by ring
  omega

-- HINT: `have h : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) (n + 1)`; then `omega`.
@[blueprint "aux:thr-lin-le-pow-four"
  (statement := /-- For every natural number $n$: $2\,(2n+3)\le63\,(n+1)^4$. -/)]
lemma two_mul_lin_le_pow_four (n : ℕ) : 2 * n + 3 + (2 * n + 3) ≤ 63 * (n + 1) ^ 4 := by
  have h : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) (n + 1)
  have h2 : 2 * n + 3 ≤ 3 * (n + 1) := by omega
  nlinarith [h, h2, Nat.zero_le n]

@[blueprint "lem:thr-mono-le"
  (statement := /-- \emph{Monotonicity in the index.} For a list $\mathbf A$ of $m$ formulas of
    total size $n$ and $i\le j$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 63\,(n+1)^4]\vdash_{\mathcal H}
    T_{m,j}(\mathbf A)\Rightarrow T_{m,i}(\mathbf A)$. -/)]
theorem Derives.thr_mono (As : List (Formula V)) {i j : ℕ} (h : i ≤ j) :
    Derives hyps (depthList As + 1) (63 * (sizeList As + 1) ^ 4)
      ([thr j As] ⟹ [thr i As]) := by
  rcases Nat.lt_or_ge As.length j with hj | hj
  · /-- $j>m$: the initial sequent $T_{m,j}(\mathbf A)\Rightarrow$, then weakening. -/
    have h0 : Derives hyps (depthList As + 1) (2 * sizeList As + 3) ([thr j As] ⟹ []) :=
      (Derives.thr_of_length_lt hj).mono_bounds le_rfl (by omega)
    have h1 := h0.weaken_le (L := 2 * sizeList As + 3) (Γ' := [thr j As]) (Δ' := [thr i As])
      (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds le_rfl (two_mul_lin_le_pow_four (sizeList As))
  · /-- $j\le m\le n$: at most $n$ steps of monotonicity. -/
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : k ≤ sizeList As := by
      have := length_le_sizeList As
      omega
    exact (Derives.thr_add_le As i k).mono_bounds le_rfl (thrMono_size_pow hk)

/-! ### Cons rules: the threshold of `A :: As` and the thresholds of `As` -/

@[blueprint "lem:thr-cons"
  (statement := /-- \emph{Cons rule, left.} With $n=|A,\mathbf A|$:
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A)+1,\ 5(2n+3)]\vdash_{\mathcal H}
    T_{j+1}(A,\mathbf A)\Rightarrow T_{j+1}(\mathbf A),A$ (threshold left on two weakened
    identities). -/)]
theorem Derives.thr_cons_left (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList (A :: As) + 1) (5 * (2 * sizeList (A :: As) + 3))
      ([thr (j + 1) (A :: As)] ⟹ [thr (j + 1) As, A]) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
  have u0 : Derives hyps D L ([thr (j + 1) As] ⟹ [thr (j + 1) As]) :=
    Derives.rule₀_le (.ax (thr (j + 1) As)) rfl rfl (by seq_arith) (by seq_arith)
  have u1 : Derives hyps D (L + L) ([thr (j + 1) As] ⟹ [thr (j + 1) As, A]) :=
    u0.weaken_le (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
  have v0 : Derives hyps D L ([A] ⟹ [A]) :=
    Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
  have v1 : Derives hyps D (L + L) ([A, thr j As] ⟹ [thr (j + 1) As, A]) :=
    v0.weaken_le (by simp) (by simp) (by seq_arith) (by seq_arith)
  have c : Derives hyps D (L + L + (L + L) + L)
      ([thr (j + 1) (A :: As)] ⟹ [thr (j + 1) As, A]) :=
    Derives.rule₂_le (.thrL j A As [] [thr (j + 1) As, A]) rfl rfl u1 v1 (by seq_arith)
      (by seq_arith)
  exact c.mono_bounds (by seq_arith) (by seq_arith)

@[blueprint "aux:thr-cons-left-all"
  (statement := /-- For every index $j$ (also $j=0$), with $n=|A,\mathbf A|$:
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A)+1,\ 5(2n+3)]\vdash_{\mathcal H}
    T_j(A,\mathbf A)\Rightarrow T_j(\mathbf A),A$. -/)]
theorem Derives.thr_cons_left' (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList (A :: As) + 1) (5 * (2 * sizeList (A :: As) + 3))
      ([thr j (A :: As)] ⟹ [thr j As, A]) := by
  cases j with
  | zero =>
    have h0 : Derives hyps (depthList (A :: As) + 1) (2 * sizeList (A :: As) + 3)
        ([] ⟹ [thr 0 As]) :=
      (Derives.thr_zero As).mono_bounds (by seq_arith) (by seq_arith)
    have h1 := h0.weaken_le (L := 2 * sizeList (A :: As) + 3) (Γ' := [thr 0 (A :: As)])
      (Δ' := [thr 0 As, A]) (List.nil_subset _) (by simp) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds le_rfl (by omega)
  | succ j => exact Derives.thr_cons_left A As j

-- HINT: `(a + n' + 1) ^ 3 ≥ (n' + 2) ^ 3 = (n' + 1) ^ 3 + 3 (n' + 1) ^ 2 + 3 (n' + 1) + 1` and it
-- is `≥ a + n' + 1`. `have h1 : (n' + 1 + 1) ^ 3 ≤ (a + n' + 1) ^ 3 :=`
-- `Nat.pow_le_pow_left (by omega) 3`; `have h2 : a + n' + 1 ≤ (a + n' + 1) ^ 3 :=`
-- `Nat.le_self_pow (by norm_num) _`; then `nlinarith [h1, h2, sq_nonneg n']`.
@[blueprint "aux:thr-cons-size"
  (statement := /-- For natural numbers $a\ge1$ and $n'$:
    $48\,(n'+1)^3+3\,(2(a+n')+3)\le48\,(a+n'+1)^3$. -/)]
lemma thrCons_size_le (a n' : ℕ) (ha : 1 ≤ a) :
    48 * (n' + 1) ^ 3 + 3 * (2 * (a + n') + 3) ≤ 48 * (a + n' + 1) ^ 3 := by
  ring_nf at *
  nlinarith [ha]

@[blueprint "aux:thr-cons-pred"
  (statement := /-- \emph{Cons rule, predecessor.} With $n=|A,\mathbf A|$:
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A)+1,\ 48\,(n+1)^3]\vdash_{\mathcal H}
    T_{j+1}(A,\mathbf A)\Rightarrow T_j(\mathbf A)$ (threshold left on monotonicity
    $T_{j+1}(\mathbf A)\Rightarrow T_j(\mathbf A)$ and a weakened identity). -/)]
theorem Derives.thr_cons_pred (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList (A :: As) + 1) (48 * (sizeList (A :: As) + 1) ^ 3)
      ([thr (j + 1) (A :: As)] ⟹ [thr j As]) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
  have m0 : Derives hyps D (48 * (sizeList As + 1) ^ 3) ([thr (j + 1) As] ⟹ [thr j As]) :=
    (Derives.thr_succ_le As j).mono_bounds (by seq_arith) le_rfl
  have v0 : Derives hyps D L ([thr j As] ⟹ [thr j As]) :=
    Derives.rule₀_le (.ax (thr j As)) rfl rfl (by seq_arith) (by seq_arith)
  have v1 : Derives hyps D (L + L) ([A, thr j As] ⟹ [thr j As]) :=
    v0.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
  have c : Derives hyps D (48 * (sizeList As + 1) ^ 3 + (L + L) + L)
      ([thr (j + 1) (A :: As)] ⟹ [thr j As]) :=
    Derives.rule₂_le (.thrL j A As [] [thr j As]) rfl rfl m0 v1 (by seq_arith) (by seq_arith)
  have hsz := thrCons_size_le A.size (sizeList As) (size_pos A)
  exact c.mono_bounds (by seq_arith) (by seq_arith)

@[blueprint "aux:thr-cons-intro"
  (statement := /-- \emph{Cons rule, introduction.} With $n=|A,\mathbf A|$:
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A)+1,\ 5(2n+3)]\vdash_{\mathcal H}
    A,T_j(\mathbf A)\Rightarrow T_{j+1}(A,\mathbf A)$ (threshold right on two weakened
    identities). -/)]
theorem Derives.thr_cons_intro (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList (A :: As) + 1) (5 * (2 * sizeList (A :: As) + 3))
      ([A, thr j As] ⟹ [thr (j + 1) (A :: As)]) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
  have q0 : Derives hyps D L ([A] ⟹ [A]) :=
    Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
  have q1 : Derives hyps D (L + L) ([A, thr j As] ⟹ [A, thr (j + 1) As]) :=
    q0.weaken_le (by simp) (by simp) (by seq_arith) (by seq_arith)
  have r0 : Derives hyps D L ([thr j As] ⟹ [thr j As]) :=
    Derives.rule₀_le (.ax (thr j As)) rfl rfl (by seq_arith) (by seq_arith)
  have r1 : Derives hyps D (L + L) ([A, thr j As] ⟹ [thr j As]) :=
    r0.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
  have c : Derives hyps D (L + L + (L + L) + L) ([A, thr j As] ⟹ [thr (j + 1) (A :: As)]) :=
    Derives.rule₂_le (.thrR j A As [A, thr j As] []) rfl rfl q1 r1 (by seq_arith) (by seq_arith)
  exact c.mono_bounds (by seq_arith) (by seq_arith)

@[blueprint "aux:thr-cons-weaken"
  (statement := /-- \emph{Cons rule, weakening.} With $n=|A,\mathbf A|$:
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A)+1,\ 48\,(n+1)^3]\vdash_{\mathcal H}
    T_{j+1}(\mathbf A)\Rightarrow T_{j+1}(A,\mathbf A)$ (threshold right on a weakened identity
    and monotonicity). -/)]
theorem Derives.thr_cons_weaken (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList (A :: As) + 1) (48 * (sizeList (A :: As) + 1) ^ 3)
      ([thr (j + 1) As] ⟹ [thr (j + 1) (A :: As)]) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
  have u0 : Derives hyps D L ([thr (j + 1) As] ⟹ [thr (j + 1) As]) :=
    Derives.rule₀_le (.ax (thr (j + 1) As)) rfl rfl (by seq_arith) (by seq_arith)
  have u1 : Derives hyps D (L + L) ([thr (j + 1) As] ⟹ [A, thr (j + 1) As]) :=
    u0.weaken_le (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
  have m0 : Derives hyps D (48 * (sizeList As + 1) ^ 3) ([thr (j + 1) As] ⟹ [thr j As]) :=
    (Derives.thr_succ_le As j).mono_bounds (by seq_arith) le_rfl
  have c : Derives hyps D (L + L + 48 * (sizeList As + 1) ^ 3 + L)
      ([thr (j + 1) As] ⟹ [thr (j + 1) (A :: As)]) :=
    Derives.rule₂_le (.thrR j A As [thr (j + 1) As] []) rfl rfl u1 m0 (by seq_arith)
      (by seq_arith)
  have hsz := thrCons_size_le A.size (sizeList As) (size_pos A)
  exact c.mono_bounds (by seq_arith) (by seq_arith)

@[blueprint "aux:thr-cons-weaken-all"
  (statement := /-- For every index $j$ (also $j=0$), with $n=|A,\mathbf A|$:
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A)+1,\ 48\,(n+1)^3]\vdash_{\mathcal H}
    T_j(\mathbf A)\Rightarrow T_j(A,\mathbf A)$. -/)]
theorem Derives.thr_cons_weaken' (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList (A :: As) + 1) (48 * (sizeList (A :: As) + 1) ^ 3)
      ([thr j As] ⟹ [thr j (A :: As)]) := by
  cases j with
  | zero =>
    have h0 : Derives hyps (depthList (A :: As) + 1) (2 * sizeList (A :: As) + 3)
        ([] ⟹ [thr 0 (A :: As)]) :=
      (Derives.thr_zero (A :: As)).mono_bounds le_rfl (by omega)
    have h1 := h0.weaken_le (L := 2 * sizeList (A :: As) + 3) (Γ' := [thr 0 As])
      (Δ' := [thr 0 (A :: As)]) (List.nil_subset _) (List.Subset.refl _) (by seq_arith)
      (by seq_arith)
    have := two_mul_add_three_le (sizeList (A :: As))
    exact h1.mono_bounds le_rfl (by omega)
  | succ j => exact Derives.thr_cons_weaken A As j

@[blueprint "aux:thr-cons-neg"
  (statement := /-- \emph{Cons rule with a false first argument.} With $n=|A,\mathbf A|$:
    $\mathsf{PTK}[\mathrm{dp}(A,\mathbf A)+1,\ 7(2n+4)]\vdash_{\mathcal H}
    \neg A,T_{j+1}(A,\mathbf A)\Rightarrow T_{j+1}(\mathbf A)$ (threshold left with the side
    formula $\neg A$; the second premise comes from $\neg A,A\Rightarrow$). -/)]
theorem Derives.thr_cons_neg (A : Formula V) (As : List (Formula V)) (j : ℕ) :
    Derives hyps (depthList (A :: As) + 1) (7 * (2 * sizeList (A :: As) + 4))
      ([neg A, thr (j + 1) (A :: As)] ⟹ [thr (j + 1) As]) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 4 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
  have u0 : Derives hyps D L ([thr (j + 1) As] ⟹ [thr (j + 1) As]) :=
    Derives.rule₀_le (.ax (thr (j + 1) As)) rfl rfl (by seq_arith) (by seq_arith)
  have u1 : Derives hyps D (L + L) ([thr (j + 1) As, neg A] ⟹ [thr (j + 1) As]) :=
    u0.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
  have w0 : Derives hyps D (L + L) ([neg A, A] ⟹ []) :=
    (Derives.neg_ax_left A).mono_bounds (by seq_arith) (by seq_arith)
  have w1 : Derives hyps D (L + L + L) ([A, thr j As, neg A] ⟹ [thr (j + 1) As]) :=
    w0.weaken_le (by simp) (List.nil_subset _) (by seq_arith) (by seq_arith)
  have c : Derives hyps D (L + L + (L + L + L) + L)
      ([thr (j + 1) (A :: As), neg A] ⟹ [thr (j + 1) As]) :=
    Derives.rule₂_le (.thrL j A As [neg A] [thr (j + 1) As]) rfl rfl u1 w1 (by seq_arith)
      (by seq_arith)
  have c' : Derives hyps D (L + L + (L + L + L) + L + L)
      ([neg A, thr (j + 1) (A :: As)] ⟹ [thr (j + 1) As]) :=
    c.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
  exact c'.mono_bounds (by seq_arith) (by seq_arith)

/-! ### Conjunction and disjunction -/

@[blueprint "aux:thr-and-elim"
  (statement := /-- \emph{Conjunction elimination.} For a member $A$ of a list $\mathbf A$ of
    $m$ formulas of total size $n$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 6n+6]\vdash_{\mathcal H}
    T_{m,m}(\mathbf A)\Rightarrow A$. -/)]
theorem Derives.and_elim {As : List (Formula V)} (hA : A ∈ As) :
    Derives hyps (depthList As + 1) (6 * sizeList As + 6) ([thr As.length As] ⟹ [A]) := by
  have h1 := size_le_sizeList hA
  have h2 := depth_le_depthList hA
  have a0 : Derives hyps (depthList As + 1) (2 * sizeList As + 2) ([A] ⟹ [A]) :=
    Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
  have a1 : Derives hyps (depthList As + 1) (2 * sizeList As + 2 + (2 * sizeList As + 2))
      (As ++ [] ⟹ [A]) :=
    a0.weaken_le (by simp [hA]) (List.Subset.refl _) (by seq_arith) (by seq_arith)
  have c : Derives hyps (depthList As + 1)
      (2 * sizeList As + 2 + (2 * sizeList As + 2) + (2 * sizeList As + 2))
      ([thr As.length As] ⟹ [A]) :=
    Derives.rule₁_le (.andL As [] [A]) rfl rfl a1 (by seq_arith) (by seq_arith)
  exact c.mono_bounds le_rfl (by omega)

@[blueprint "aux:thr-or-intro"
  (statement := /-- \emph{Disjunction introduction.} For a member $A$ of a list $\mathbf A$ of
    total size $n$:
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 6n+6]\vdash_{\mathcal H}
    A\Rightarrow T_{m,1}(\mathbf A)$. -/)]
theorem Derives.or_intro {As : List (Formula V)} (hA : A ∈ As) :
    Derives hyps (depthList As + 1) (6 * sizeList As + 6) ([A] ⟹ [thr 1 As]) := by
  have h1 := size_le_sizeList hA
  have h2 := depth_le_depthList hA
  have a0 : Derives hyps (depthList As + 1) (2 * sizeList As + 2) ([A] ⟹ [A]) :=
    Derives.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
  have a1 : Derives hyps (depthList As + 1) (2 * sizeList As + 2 + (2 * sizeList As + 2))
      ([A] ⟹ As ++ []) :=
    a0.weaken_le (List.Subset.refl _) (by simp [hA]) (by seq_arith) (by seq_arith)
  have c : Derives hyps (depthList As + 1)
      (2 * sizeList As + 2 + (2 * sizeList As + 2) + (2 * sizeList As + 2))
      ([A] ⟹ [thr 1 As]) :=
    Derives.rule₁_le (.orR As [A] []) rfl rfl a1 (by seq_arith) (by seq_arith)
  exact c.mono_bounds le_rfl (by omega)

-- HINT: `rfl` (unfold `Rule.premises`; `List.map` on a two-element list).
@[blueprint "aux:thr-andr-pair"
  (statement := /-- The premises of conjunction right for the list $(A,B)$ are
    $\Gamma\Rightarrow A,\Delta$ and $\Gamma\Rightarrow B,\Delta$. -/)]
lemma andR_pair_premises (A B : Formula V) (Γ Δ : List (Formula V)) :
    (Rule.andR [A, B] Γ Δ).premises = [Γ ⟹ A :: Δ, Γ ⟹ B :: Δ] := by
  rfl

-- HINT: `rfl` (unfold `Rule.premises`; `List.map` on a two-element list).
@[blueprint "aux:thr-orl-pair"
  (statement := /-- The premises of disjunction left for the list $(A,B)$ are
    $A,\Gamma\Rightarrow\Delta$ and $B,\Gamma\Rightarrow\Delta$. -/)]
lemma orL_pair_premises (A B : Formula V) (Γ Δ : List (Formula V)) :
    (Rule.orL [A, B] Γ Δ).premises = [A :: Γ ⟹ Δ, B :: Γ ⟹ Δ] := by
  rfl

-- HINT: `simp only [Sequent.depth_mk, depthList_cons, depthList_nil, depth_thr] at *`, then
-- `omega` (which knows `max`); `h` gives `depthList Γ ≤ d` and `depthList Δ ≤ d`.
@[blueprint "aux:thr-pair-depth"
  (statement := /-- If $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$, then for every $j$ the
    sequents $T_{2,j}(A,B),\Gamma\Rightarrow\Delta$ and $\Gamma\Rightarrow T_{2,j}(A,B),\Delta$
    have depth at most $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$. -/)]
lemma depth_pair_le (j : ℕ) (A B : Formula V) {Γ Δ : List (Formula V)} {d : ℕ}
    (h : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Sequent.depth (thr j [A, B] :: Γ ⟹ Δ) ≤ max d (max A.depth B.depth + 1) ∧
      Sequent.depth (Γ ⟹ thr j [A, B] :: Δ) ≤ max d (max A.depth B.depth + 1) := by
  simp only [Sequent.depth_mk, depthList_cons, depthList_nil, depth_thr] at *
  omega

@[blueprint "aux:thr-and-right"
  (statement := /-- \emph{Binary conjunction right.} From
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow A,\Delta$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\Gamma\Rightarrow B,\Delta$ infer
    $\Gamma\Rightarrow A\wedge B,\Delta$ with depth $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$
    and size $s_1+s_2+|\Gamma\Rightarrow A\wedge B,\Delta|$. -/)]
theorem Derives.and_right₂ (h₁ : Derives hyps d s₁ (Γ ⟹ A :: Δ))
    (h₂ : Derives hyps d s₂ (Γ ⟹ B :: Δ)) :
    Derives hyps (max d (max A.depth B.depth + 1))
      (s₁ + s₂ + Sequent.size (Γ ⟹ Formula.and [A, B] :: Δ)) (Γ ⟹ Formula.and [A, B] :: Δ) := by
  have hd : Sequent.depth (Γ ⟹ Δ) ≤ d := by
    have := h₁.depth_le
    seq_arith
  exact (Derives.of_rule₂ (.andR [A, B] Γ Δ) (andR_pair_premises A B Γ Δ) h₁ h₂).mono_bounds
    (max_le (le_max_left _ _) (depth_pair_le 2 A B hd).2) le_rfl

@[blueprint "aux:thr-and-left"
  (statement := /-- \emph{Binary conjunction left.} From
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}A,B,\Gamma\Rightarrow\Delta$ infer
    $A\wedge B,\Gamma\Rightarrow\Delta$ with depth $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$
    and size $s+|A\wedge B,\Gamma\Rightarrow\Delta|$. -/)]
theorem Derives.and_left₂ (h : Derives hyps d s (A :: B :: Γ ⟹ Δ)) :
    Derives hyps (max d (max A.depth B.depth + 1))
      (s + Sequent.size (Formula.and [A, B] :: Γ ⟹ Δ)) (Formula.and [A, B] :: Γ ⟹ Δ) := by
  have hd : Sequent.depth (Γ ⟹ Δ) ≤ d := by
    have := h.depth_le
    seq_arith
  exact (Derives.of_rule₁ (.andL [A, B] Γ Δ) rfl h).mono_bounds
    (max_le (le_max_left _ _) (depth_pair_le 2 A B hd).1) le_rfl

@[blueprint "aux:thr-or-left"
  (statement := /-- \emph{Binary disjunction left.} From
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}B,\Gamma\Rightarrow\Delta$ infer
    $A\vee B,\Gamma\Rightarrow\Delta$ with depth $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$ and
    size $s_1+s_2+|A\vee B,\Gamma\Rightarrow\Delta|$. -/)]
theorem Derives.or_left₂ (h₁ : Derives hyps d s₁ (A :: Γ ⟹ Δ))
    (h₂ : Derives hyps d s₂ (B :: Γ ⟹ Δ)) :
    Derives hyps (max d (max A.depth B.depth + 1))
      (s₁ + s₂ + Sequent.size (Formula.or [A, B] :: Γ ⟹ Δ)) (Formula.or [A, B] :: Γ ⟹ Δ) := by
  have hd : Sequent.depth (Γ ⟹ Δ) ≤ d := by
    have := h₁.depth_le
    seq_arith
  exact (Derives.of_rule₂ (.orL [A, B] Γ Δ) (orL_pair_premises A B Γ Δ) h₁ h₂).mono_bounds
    (max_le (le_max_left _ _) (depth_pair_le 1 A B hd).1) le_rfl

@[blueprint "aux:thr-or-right"
  (statement := /-- \emph{Binary disjunction right.} From
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow A,B,\Delta$ infer
    $\Gamma\Rightarrow A\vee B,\Delta$ with depth $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$ and
    size $s+|\Gamma\Rightarrow A\vee B,\Delta|$. -/)]
theorem Derives.or_right₂ (h : Derives hyps d s (Γ ⟹ A :: B :: Δ)) :
    Derives hyps (max d (max A.depth B.depth + 1))
      (s + Sequent.size (Γ ⟹ Formula.or [A, B] :: Δ)) (Γ ⟹ Formula.or [A, B] :: Δ) := by
  have hd : Sequent.depth (Γ ⟹ Δ) ≤ d := by
    have := h.depth_le
    seq_arith
  exact (Derives.of_rule₁ (.orR [A, B] Γ Δ) rfl h).mono_bounds
    (max_le (le_max_left _ _) (depth_pair_le 1 A B hd).2) le_rfl

end PTK

/-! ### The variables of a formula -/

namespace Formula

variable {V : Type u}

mutual
/-- The list of the variable occurrences of a formula, from left to right (with repetitions). -/
@[blueprint "def:formula-vars"
  (statement := /-- The list $\mathrm{vars}(A)$ of the variable occurrences of a formula $A$,
    from left to right, with repetitions: $\mathrm{vars}(v)=(v)$,
    $\mathrm{vars}(\neg A)=\mathrm{vars}(A)$ and $\mathrm{vars}(T_{m,j}(A_1,\dots,A_m))$ is the
    concatenation of the $\mathrm{vars}(A_i)$. -/)]
def vars : Formula V → List V
  | var v => [v]
  | neg A => vars A
  | thr _ As => varsList As
/-- The concatenation of the lists of variable occurrences of the formulas of a list. -/
@[blueprint "def:formula-varslist"
  (statement := /-- The variable occurrences of a list of formulas: the concatenation of the
    lists $\mathrm{vars}(A_i)$ (companion of $\mathrm{vars}$). -/)]
def varsList : List (Formula V) → List V
  | [] => []
  | A :: As => vars A ++ varsList As
end

@[simp, blueprint "aux:formula-vars-var"
  (statement := /-- $\mathrm{vars}(v)=(v)$. -/)]
theorem vars_var (v : V) : vars (var v) = [v] := by
  rw [vars]

@[simp, blueprint "aux:formula-vars-neg"
  (statement := /-- $\mathrm{vars}(\neg A)=\mathrm{vars}(A)$. -/)]
theorem vars_neg (A : Formula V) : vars (neg A) = vars A := by
  rw [vars]

@[simp, blueprint "aux:formula-vars-thr"
  (statement := /-- $\mathrm{vars}(T_{m,j}(\mathbf A))$ is the list of the variable occurrences
    of the list $\mathbf A$. -/)]
theorem vars_thr (j : ℕ) (As : List (Formula V)) : vars (thr j As) = varsList As := by
  rw [vars]

@[simp, blueprint "aux:formula-varslist-nil"
  (statement := /-- The empty list of formulas has no variable occurrence. -/)]
theorem varsList_nil : varsList ([] : List (Formula V)) = [] := by
  rw [varsList]

@[simp, blueprint "aux:formula-varslist-cons"
  (statement := /-- The variable occurrences of $(A,\mathbf A)$ are those of $A$ followed by
    those of $\mathbf A$. -/)]
theorem varsList_cons (A : Formula V) (As : List (Formula V)) :
    varsList (A :: As) = vars A ++ varsList As := by
  rw [varsList]

-- HINT: `rw [vars_thr]`, then induction on `As`: `nil` is `simp at h`; in the `cons B Bs ih` case
-- `rw [varsList_cons]`, `rcases List.mem_cons.1 h with rfl | h'`, and conclude with
-- `List.subset_append_left _ _` resp.
-- `List.Subset.trans (ih h') (List.subset_append_right _ _)`.
@[blueprint "aux:formula-vars-subset"
  (statement := /-- If $A$ is an argument of $T_{m,j}(\mathbf A)$, then every variable of $A$ is
    a variable of $T_{m,j}(\mathbf A)$. -/)]
lemma vars_subset_of_mem {A : Formula V} {As : List (Formula V)} (j : ℕ) (h : A ∈ As) :
    A.vars ⊆ (thr j As).vars := by
  rw [vars_thr]
  induction As with
  | nil => simp at h
  | cons B Bs ih =>
    rw [varsList_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact List.subset_append_left _ _
    · exact List.Subset.trans (ih h') (List.subset_append_right _ _)

-- HINT: induction on `xs`: `nil` is `simp at h`; in the `cons y ys ih` case
-- `simp only [List.map_cons, lits_cons_cons, List.mem_cons] at h ⊢`, then
-- `rcases h with rfl | h'`: `exact Or.inl rfl` resp. `exact Or.inr (ih h')`.
@[blueprint "aux:thr-lits-mem"
  (statement := /-- For an assignment $\sigma$ and a list $x_1,\dots,x_q$ of variables, let
    $\lambda_\sigma$ be the list of the literals fixing $x_i$ to $\sigma(x_i)$. If $x$ occurs in
    the list, then the literal of $(x,\sigma(x))$ occurs in $\lambda_\sigma$. -/)]
lemma mem_lits_map (σ : V → Bool) {xs : List V} {x : V} (h : x ∈ xs) :
    ofLit (x, σ x) ∈ lits xs (xs.map σ) := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.map_cons, lits_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (ih h')

end Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s t L : ℕ} {A B : Formula V}
  {Γ Δ : List (Formula V)}

/-! ### Evaluation under literals -/

-- HINT: after `norm_num` the claim is linear in `q`: `norm_num` then `omega` (or `simp; omega`).
@[blueprint "aux:thr-eval-size-nil"
  (statement := /-- For every natural number $q$: $2(2q+3)\le48+10(2q+3)$ (written with the
    zeros of the empty list). -/)]
lemma evalThr_size_nil (q : ℕ) :
    2 * q + 3 + (2 * q + 3) ≤
      0 + (0 + 1) * (48 * (0 + 1) ^ 3 + 10 * (2 * 0 + 2 * q + 3)) := by
  norm_num
  omega

-- HINT: `subst hS'`; with `c' = (n' + 1) ^ 3 ≤ c = (a + n' + 1) ^ 3`
-- (`Nat.pow_le_pow_left (by omega) 3`) the bracket for `n'` is at most the bracket `X` for
-- `a + n'`; so `(m + 1) * X' ≤ (m + 1) * X` (`Nat.mul_le_mul_left`) and
-- `(m + 1 + 1) * X = (m + 1) * X + X` (`Nat.add_mul`, `Nat.one_mul`); finish with `omega`.
@[blueprint "aux:thr-eval-size-step"
  (statement := /-- With $\mathrm{ov}(n)=48(n+1)^3+10(2n+2q+3)$: if
    $S'=\Sigma+(m+1)\,\mathrm{ov}(n')$, then
    $S'+e+\mathrm{ov}(a+n')\le(e+\Sigma)+(m+2)\,\mathrm{ov}(a+n')$. -/)]
lemma evalThr_size_step (m a n' q S' eA sm : ℕ)
    (hS' : sm + (m + 1) * (48 * (n' + 1) ^ 3 + 10 * (2 * n' + 2 * q + 3)) = S') :
    S' + eA + 48 * (a + n' + 1) ^ 3 + 10 * (2 * (a + n') + 2 * q + 3) ≤
      eA + sm + (m + 1 + 1) * (48 * (a + n' + 1) ^ 3 + 10 * (2 * (a + n') + 2 * q + 3)) := by
  subst hS'
  have hc : (n' + 1) ^ 3 ≤ (a + n' + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hX : 48 * (n' + 1) ^ 3 + 10 * (2 * n' + 2 * q + 3) ≤
      48 * (a + n' + 1) ^ 3 + 10 * (2 * (a + n') + 2 * q + 3) := by
    have h1 : 48 * (n' + 1) ^ 3 ≤ 48 * (a + n' + 1) ^ 3 := Nat.mul_le_mul_left 48 hc
    have h2 : 2 * n' + 2 * q + 3 ≤ 2 * (a + n') + 2 * q + 3 := by omega
    have h3 : 10 * (2 * n' + 2 * q + 3) ≤ 10 * (2 * (a + n') + 2 * q + 3) :=
      Nat.mul_le_mul_left 10 h2
    omega
  have hmul : (m + 1) * (48 * (n' + 1) ^ 3 + 10 * (2 * n' + 2 * q + 3)) ≤
      (m + 1) * (48 * (a + n' + 1) ^ 3 + 10 * (2 * (a + n') + 2 * q + 3)) :=
    Nat.mul_le_mul_left (m + 1) hX
  have hexp : (m + 1 + 1) * (48 * (a + n' + 1) ^ 3 + 10 * (2 * (a + n') + 2 * q + 3)) =
      (m + 1) * (48 * (a + n' + 1) ^ 3 + 10 * (2 * (a + n') + 2 * q + 3)) +
      (48 * (a + n' + 1) ^ 3 + 10 * (2 * (a + n') + 2 * q + 3)) := by
    ring
  omega

@[blueprint "aux:thr-eval-thr"
  (statement := /-- \emph{Evaluation of a threshold from the evaluation of its arguments.} Let
    $\Lambda$ be a list of formulas of depth $\le d$ and size $\le2q$, $\sigma$ an assignment and
    $\mathbf A$ a list of $m$ formulas of total size $n$ with $\mathrm{dp}(\mathbf A)+1\le d$,
    such that for every $A\in\mathbf A$:
    $\mathsf{PTK}[d,e_A]\vdash_{\mathcal H}\Lambda\Rightarrow A$
    if $\sigma(A)=1$ and $\mathsf{PTK}[d,e_A]\vdash_{\mathcal H}A,\Lambda\Rightarrow$ if
    $\sigma(A)=0$. Then, with
    $s=\sum_{A\in\mathbf A}e_A+(m+1)\bigl(48(n+1)^3+10(2n+2q+3)\bigr)$, for every $j$:
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Lambda\Rightarrow T_{m,j}(\mathbf A)$ if
    $j\le\#\{A:\sigma(A)=1\}$, and
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}T_{m,j}(\mathbf A),\Lambda\Rightarrow$ otherwise. -/)]
theorem eval_thr_aux {Λ : List (Formula V)} {σ : V → Bool} {e : Formula V → ℕ} {d q : ℕ}
    (hΛd : depthList Λ ≤ d) (hΛs : sizeList Λ ≤ 2 * q) (As : List (Formula V))
    (hd : depthList As + 1 ≤ d)
    (hAs : ∀ A ∈ As, (A.eval σ = true → Derives hyps d (e A) (Λ ⟹ [A])) ∧
      (A.eval σ = false → Derives hyps d (e A) (A :: Λ ⟹ []))) (j : ℕ) :
    (j ≤ As.countP (eval σ) → Derives hyps d
        ((As.map e).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * q + 3))) (Λ ⟹ [thr j As])) ∧
      (As.countP (eval σ) < j → Derives hyps d
        ((As.map e).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * q + 3)))
        (thr j As :: Λ ⟹ [])) := by
  /-- Induction on the list, for all $j$. Each step uses the induction hypothesis once, at the
  index $j$ or $j-1$ determined by the truth value of the first argument, and one cons rule. -/
  induction As generalizing j with
  | nil =>
    constructor
    · intro hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0
      have h0 : Derives hyps d (2 * q + 3) ([] ⟹ [thr 0 ([] : List (Formula V))]) :=
        (Derives.thr_zero []).mono_bounds hd (by seq_arith)
      have h1 := h0.weaken_le (L := 2 * q + 3) (Γ' := Λ) (Δ' := [thr 0 []]) (List.nil_subset _)
        (List.Subset.refl _) (by seq_arith) (by seq_arith)
      exact h1.mono_bounds le_rfl (evalThr_size_nil q)
    · intro hj
      have h0 : Derives hyps d (2 * q + 3) ([thr j ([] : List (Formula V))] ⟹ []) :=
        (Derives.thr_of_length_lt (by simpa using hj)).mono_bounds hd (by seq_arith)
      have h1 := h0.weaken_le (L := 2 * q + 3) (Γ' := thr j [] :: Λ) (Δ' := [])
        (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
      exact h1.mono_bounds le_rfl (evalThr_size_nil q)
  | cons A As ih =>
    have hd' : depthList As + 1 ≤ d := by seq_arith
    have ihA := hAs A (List.mem_cons_self ..)
    have ih' := fun i => ih hd' (fun B hB => hAs B (List.mem_cons_of_mem _ hB)) i
    generalize hS' : (As.map e).sum + (As.length + 1) *
      (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * q + 3)) = S' at ih'
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 2 * q + 3 := ⟨_, rfl⟩
    have hcube := two_mul_add_three_le (sizeList (A :: As))
    have fin : ∀ X, X ≤ S' + e A + 48 * (sizeList (A :: As) + 1) ^ 3 +
          10 * (2 * sizeList (A :: As) + 2 * q + 3) →
        X ≤ ((A :: As).map e).sum + ((A :: As).length + 1) *
          (48 * (sizeList (A :: As) + 1) ^ 3 + 10 * (2 * sizeList (A :: As) + 2 * q + 3)) := by
      intro X hX
      refine hX.trans ?_
      simp only [List.map_cons, List.sum_cons, List.length_cons, sizeList_cons]
      exact evalThr_size_step As.length A.size (sizeList As) q S' (e A) ((As.map e).sum) hS'
    have r1 : Derives hyps d (5 * (2 * sizeList (A :: As) + 3))
        ([A, thr (j - 1) As] ⟹ [thr (j - 1 + 1) (A :: As)]) :=
      (Derives.thr_cons_intro A As (j - 1)).mono_bounds hd le_rfl
    have r2 : Derives hyps d (48 * (sizeList (A :: As) + 1) ^ 3)
        ([thr (j - 1 + 1) As] ⟹ [thr (j - 1 + 1) (A :: As)]) :=
      (Derives.thr_cons_weaken A As (j - 1)).mono_bounds hd le_rfl
    have r3 : Derives hyps d (48 * (sizeList (A :: As) + 1) ^ 3)
        ([thr (j - 1 + 1) (A :: As)] ⟹ [thr (j - 1) As]) :=
      (Derives.thr_cons_pred A As (j - 1)).mono_bounds hd le_rfl
    have r4 : Derives hyps d (5 * (2 * sizeList (A :: As) + 3))
        ([thr (j - 1 + 1) (A :: As)] ⟹ [thr (j - 1 + 1) As, A]) :=
      (Derives.thr_cons_left A As (j - 1)).mono_bounds hd le_rfl
    constructor
    · intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · /-- $j=0$: the initial sequent $\Rightarrow T_0(A,\mathbf A)$, weakened. -/
        have h0 : Derives hyps d L ([] ⟹ [thr 0 (A :: As)]) :=
          (Derives.thr_zero (A :: As)).mono_bounds hd (by seq_arith)
        have h1 : Derives hyps d (L + L) (Λ ⟹ [thr 0 (A :: As)]) :=
          h0.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
        exact h1.mono_bounds le_rfl (fin _ (by seq_arith))
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel] at r1 r2
        cases hA : eval σ A with
        | true =>
          /-- $A$ true: cut $\Lambda\Rightarrow A$ and $\Lambda\Rightarrow T_i(\mathbf A)$
          against $A,T_i(\mathbf A)\Rightarrow T_{i+1}(A,\mathbf A)$. -/
          have hc : i ≤ As.countP (eval σ) := by
            rw [List.countP_cons_of_pos (by simpa using hA)] at hj
            omega
          have d1 := (ih' i).1 hc
          have dA := ihA.1 hA
          have c1 : Derives hyps d (e A + 5 * (2 * sizeList (A :: As) + 3) + 5 * L)
              (thr i As :: Λ ⟹ [thr (i + 1) (A :: As)]) :=
            dA.cut_le (Γ₁ := Λ) (Δ₁ := []) (Γ₂ := [thr i As]) (Δ₂ := [thr (i + 1) (A :: As)]) r1
              (List.subset_cons_self _ _) (by simp) (List.nil_subset _) (List.Subset.refl _)
              (by seq_arith) (by seq_arith) (by seq_arith)
          have c2 : Derives hyps d (S' + (e A + 5 * (2 * sizeList (A :: As) + 3) + 5 * L) + 5 * L)
              (Λ ⟹ [thr (i + 1) (A :: As)]) :=
            d1.cut_le (Γ₁ := Λ) (Δ₁ := []) (Γ₂ := Λ) (Δ₂ := [thr (i + 1) (A :: As)]) c1
              (List.Subset.refl _) (List.Subset.refl _) (List.nil_subset _) (List.Subset.refl _)
              (by seq_arith) (by seq_arith) (by seq_arith)
          exact c2.mono_bounds le_rfl (fin _ (by seq_arith))
        | false =>
          /-- $A$ false: cut $\Lambda\Rightarrow T_{i+1}(\mathbf A)$ against
          $T_{i+1}(\mathbf A)\Rightarrow T_{i+1}(A,\mathbf A)$. -/
          have hc : i + 1 ≤ As.countP (eval σ) := by
            rw [List.countP_cons_of_neg (by simp [hA])] at hj
            exact hj
          have d1 := (ih' (i + 1)).1 hc
          have c1 : Derives hyps d (S' + 48 * (sizeList (A :: As) + 1) ^ 3 + 5 * L)
              (Λ ⟹ [thr (i + 1) (A :: As)]) :=
            d1.cut_le (Γ₁ := Λ) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr (i + 1) (A :: As)]) r2
              (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _)
              (by seq_arith) (by seq_arith) (by seq_arith)
          exact c1.mono_bounds le_rfl (fin _ (by seq_arith))
    · intro hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel] at r3 r4
      cases hA : eval σ A with
      | true =>
        /-- $A$ true: cut $T_{i+1}(A,\mathbf A)\Rightarrow T_i(\mathbf A)$ against
        $T_i(\mathbf A),\Lambda\Rightarrow$. -/
        have hc : As.countP (eval σ) < i := by
          rw [List.countP_cons_of_pos (by simpa using hA)] at hj
          omega
        have d1 := (ih' i).2 hc
        have c1 : Derives hyps d (48 * (sizeList (A :: As) + 1) ^ 3 + S' + 5 * L)
            (thr (i + 1) (A :: As) :: Λ ⟹ []) :=
          r3.cut_le (Γ₁ := [thr (i + 1) (A :: As)]) (Δ₁ := []) (Γ₂ := Λ) (Δ₂ := []) d1
            (by simp) (List.subset_cons_self _ _) (List.nil_subset _) (List.nil_subset _)
            (by seq_arith) (by seq_arith) (by seq_arith)
        exact c1.mono_bounds le_rfl (fin _ (by seq_arith))
      | false =>
        /-- $A$ false: cut $T_{i+1}(A,\mathbf A)\Rightarrow T_{i+1}(\mathbf A),A$ against
        $T_{i+1}(\mathbf A),\Lambda\Rightarrow$ and $A,\Lambda\Rightarrow$. -/
        have hc : As.countP (eval σ) < i + 1 := by
          rw [List.countP_cons_of_neg (by simp [hA])] at hj
          exact hj
        have d1 := (ih' (i + 1)).2 hc
        have dA := ihA.2 hA
        have c1 : Derives hyps d (5 * (2 * sizeList (A :: As) + 3) + S' + 5 * L)
            (thr (i + 1) (A :: As) :: Λ ⟹ [A]) :=
          r4.cut_le (Γ₁ := [thr (i + 1) (A :: As)]) (Δ₁ := [A]) (Γ₂ := Λ) (Δ₂ := []) d1
            (by simp) (List.subset_cons_self _ _) (List.Subset.refl _) (List.nil_subset _)
            (by seq_arith) (by seq_arith) (by seq_arith)
        have c2 : Derives hyps d
            (5 * (2 * sizeList (A :: As) + 3) + S' + 5 * L + e A + 5 * L)
            (thr (i + 1) (A :: As) :: Λ ⟹ []) :=
          c1.cut_le (Γ₁ := thr (i + 1) (A :: As) :: Λ) (Δ₁ := []) (Γ₂ := Λ) (Δ₂ := []) dA
            (List.Subset.refl _) (List.subset_cons_self _ _) (List.nil_subset _)
            (List.nil_subset _) (by seq_arith) (by seq_arith) (by seq_arith)
        exact c2.mono_bounds le_rfl (fin _ (by seq_arith))

-- HINT: `(a + 1) ^ 5 ≥ a ^ 5 + a + 1` (expand: `nlinarith [pow_nonneg (Nat.zero_le a) 4, ...]`
-- or `have : a ^ 5 + (a + 1) ≤ (a + 1) ^ 5 := by ring_nf; nlinarith [Nat.zero_le (a ^ 4),`
-- `Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2)]`); multiply by `78 * (q + 1)` and use
-- `g + (a + 1) + 1 ≤ 78 * ((a + 1) * (q + 1))`.
@[blueprint "aux:thr-eval-size-neg"
  (statement := /-- For natural numbers $a,q$ and $g\le2q$:
    $78\,a^5(q+1)+(g+(a+1)+1)\le78\,(a+1)^5(q+1)$. -/)]
lemma evalNeg_size_le (a q g : ℕ) (hg : g ≤ 2 * q) :
    78 * a ^ 5 * (q + 1) + (g + (a + 1) + 1) ≤ 78 * (a + 1) ^ 5 * (q + 1) := by
  have h1 : a ^ 5 + (a + 1) ≤ (a + 1) ^ 5 := by
    ring_nf
    nlinarith [Nat.zero_le (a ^ 4), Nat.zero_le (a ^ 3), Nat.zero_le (a ^ 2), Nat.zero_le a]
  have h2 : g + (a + 1) + 1 ≤ 78 * ((a + 1) * (q + 1)) := by
    nlinarith [Nat.zero_le a, Nat.zero_le q]
  nlinarith [h1, h2, Nat.zero_le (78 * a ^ 5 * (q + 1)), Nat.zero_le (78 * (q + 1)),
    Nat.mul_le_mul_left 78 (Nat.le_refl (q + 1))]

-- HINT: induction on `As`: `nil` by `simp`; in the `cons A As ih` case
-- `simp only [List.map_cons, List.sum_cons, sizeList_cons]`, and
-- `have h := pow_add_pow_le (Nat.zero_le A.size) (Nat.zero_le (sizeList As)) (by norm_num : 5 ≠ 0)`
-- gives `A.size ^ 5 + sizeList As ^ 5 ≤ (A.size + sizeList As) ^ 5`; multiply by `78 * (q + 1)`
-- (`Nat.mul_le_mul_right`, `Nat.mul_le_mul_left`, `Nat.mul_add`, `Nat.add_mul`) and add `ih`.
@[blueprint "aux:thr-eval-size-sum"
  (statement := /-- For a list $\mathbf A$ of formulas and $q\in\mathbb N$:
    $\sum_{A\in\mathbf A}78\,|A|^5(q+1)\le78\,|\mathbf A|^5(q+1)$, where $|\mathbf A|$ is the
    sum of the sizes. -/)]
lemma sum_map_evalSize_le (As : List (Formula V)) (q : ℕ) :
    (As.map fun A => 78 * A.size ^ 5 * (q + 1)).sum ≤ 78 * sizeList As ^ 5 * (q + 1) := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, List.sum_cons, sizeList_cons]
    have h := pow_add_pow_le (Nat.zero_le A.size) (Nat.zero_le (sizeList As))
      (by norm_num : 5 ≠ 0)
    have h2 : 78 * (A.size ^ 5 + sizeList As ^ 5) * (q + 1) ≤
        78 * (A.size + sizeList As) ^ 5 * (q + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    have h3 : 78 * A.size ^ 5 * (q + 1) + 78 * sizeList As ^ 5 * (q + 1) =
        78 * (A.size ^ 5 + sizeList As ^ 5) * (q + 1) := by ring
    omega

-- HINT: `2 n + 2 q + 3 ≤ 3 (n + 1) (q + 1)` and `(n + 1) ^ 3 ≤ (n + 1) ^ 3 * (q + 1)`, so the
-- bracket is at most `78 * (n + 1) ^ 3 * (q + 1)`; multiply by `m + 1 ≤ n + 1`
-- (`Nat.mul_le_mul`) and use `(n + 1) * (n + 1) ^ 3 = (n + 1) ^ 4` (`pow_succ`, `ring`).
@[blueprint "aux:thr-eval-size-overhead"
  (statement := /-- For natural numbers $m\le n$ and $q$:
    $(m+1)\bigl(48(n+1)^3+10(2n+2q+3)\bigr)\le78\,(n+1)^4(q+1)$. -/)]
lemma evalThr_overhead_le {m n : ℕ} (q : ℕ) (hm : m ≤ n) :
    (m + 1) * (48 * (n + 1) ^ 3 + 10 * (2 * n + 2 * q + 3)) ≤ 78 * (n + 1) ^ 4 * (q + 1) := by
  have h1 : 2 * n + 2 * q + 3 ≤ 3 * (n + 1) * (q + 1) := by nlinarith
  have h2 : (n + 1) ^ 3 ≤ (n + 1) ^ 3 * (q + 1) := by
    have : (1 : ℕ) ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q)
    nlinarith [Nat.zero_le ((n + 1) ^ 3)]
  have hcube : (n + 1) ≤ (n + 1) ^ 3 := by
    have : (1 : ℕ) ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    nlinarith [sq_nonneg ((n : ℤ) + 1)]
  have h3 : 48 * (n + 1) ^ 3 + 10 * (2 * n + 2 * q + 3) ≤ 78 * (n + 1) ^ 3 * (q + 1) := by
    nlinarith [h1, h2, hcube, Nat.zero_le ((n + 1) ^ 3), Nat.zero_le (q + 1)]
  have h4 : m + 1 ≤ n + 1 := by omega
  calc (m + 1) * (48 * (n + 1) ^ 3 + 10 * (2 * n + 2 * q + 3))
      ≤ (n + 1) * (78 * (n + 1) ^ 3 * (q + 1)) := Nat.mul_le_mul h4 h3
    _ = 78 * (n + 1) ^ 4 * (q + 1) := by ring

-- HINT: `n ^ 5 + (n + 1) ^ 4 ≤ (n + 1) ^ 5` since `(n + 1) ^ 5 = n * (n + 1) ^ 4 + (n + 1) ^ 4`
-- (`pow_succ`, `ring`) and `n ^ 5 = n * n ^ 4 ≤ n * (n + 1) ^ 4`
-- (`Nat.mul_le_mul_left`, `Nat.pow_le_pow_left`); then multiply by `78` and `q + 1`.
@[blueprint "aux:thr-eval-size-pow"
  (statement := /-- For natural numbers $n,q$:
    $78\,n^5(q+1)+78\,(n+1)^4(q+1)\le78\,(n+1)^5(q+1)$. -/)]
lemma evalThr_pow_le (n q : ℕ) :
    78 * n ^ 5 * (q + 1) + 78 * (n + 1) ^ 4 * (q + 1) ≤ 78 * (n + 1) ^ 5 * (q + 1) := by
  have h1 : n ^ 5 ≤ n * (n + 1) ^ 4 := by
    have h : n ^ 5 = n * n ^ 4 := by ring
    rw [h]
    exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by omega : n ≤ n + 1) 4)
  have h2 : (n + 1) ^ 5 = n * (n + 1) ^ 4 + (n + 1) ^ 4 := by ring
  have h3 : n ^ 5 + (n + 1) ^ 4 ≤ (n + 1) ^ 5 := by
    rw [h2]; omega
  have h4 : 78 * (n ^ 5 + (n + 1) ^ 4) * (q + 1) ≤ 78 * (n + 1) ^ 5 * (q + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 78 h3)
  nlinarith [h4]

@[blueprint "lem:thr-eval"
  (statement := /-- \emph{Evaluation.} Let $C$ be a formula, $x_1,\dots,x_q$ a list of
    variables containing all variables of $C$, $\sigma$ an assignment and $\lambda_\sigma$ the
    list of the literals fixing $x_i$ to $\sigma(x_i)$. Then, with $d=\max(\mathrm{dp}(C),1)$ and
    $s=78\,|C|^5(q+1)$:
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\lambda_\sigma\Rightarrow C$ if $\sigma(C)=1$, and
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}C,\lambda_\sigma\Rightarrow$ if $\sigma(C)=0$. -/)]
theorem Derives.eval_aux (σ : V → Bool) (xs : List V) (C : Formula V) (hC : C.vars ⊆ xs) :
    (C.eval σ = true → Derives hyps (max C.depth 1) (78 * C.size ^ 5 * (xs.length + 1))
        (lits xs (xs.map σ) ⟹ [C])) ∧
      (C.eval σ = false → Derives hyps (max C.depth 1) (78 * C.size ^ 5 * (xs.length + 1))
        (C :: lits xs (xs.map σ) ⟹ [])) := by
  /-- Induction on the formula. -/
  have hΛs := sizeList_lits_le xs (xs.map σ)
  have hΛd := depthList_lits_le xs (xs.map σ)
  induction C with
  | var v =>
    /-- A variable: its literal is in $\lambda_\sigma$; weaken $v\Rightarrow v$ resp.
    $\neg v,v\Rightarrow$. -/
    have hv : v ∈ xs := hC (by simp)
    have hm := mem_lits_map σ hv
    constructor
    · intro h
      have hσ : σ v = true := by simpa using h
      rw [hσ] at hm
      have hm' : var v ∈ lits xs (xs.map σ) := hm
      have a0 : Derives hyps 1 3 ([var v] ⟹ [var v]) :=
        Derives.rule₀_le (.ax (var v)) rfl rfl (by seq_arith) (by seq_arith)
      have a1 := a0.weaken_le (L := 2 * xs.length + 2) (Γ' := lits xs (xs.map σ))
        (Δ' := [var v]) (by simpa using hm') (List.Subset.refl _) (by seq_arith) (by seq_arith)
      refine a1.mono_bounds (by simp) ?_
      simp only [size_var, one_pow]
      omega
    · intro h
      have hσ : σ v = false := by simpa using h
      rw [hσ] at hm
      have hm' : neg (var v) ∈ lits xs (xs.map σ) := hm
      have w0 : Derives hyps 1 7 ([neg (var v), var v] ⟹ []) :=
        (Derives.neg_ax_left (var v)).mono_bounds (by simp) (by simp)
      have w1 := w0.weaken_le (L := 2 * xs.length + 2) (Γ' := var v :: lits xs (xs.map σ))
        (Δ' := []) (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hm', by simp⟩)
        (List.Subset.refl _) (by seq_arith) (by seq_arith)
      refine w1.mono_bounds (by simp) ?_
      simp only [size_var, one_pow]
      omega
  | neg A ih =>
    /-- A negation: negation right resp. left on the derivation for $A$. -/
    obtain ⟨iht, ihf⟩ := ih (by simpa using hC)
    have hsz := evalNeg_size_le A.size xs.length (sizeList (lits xs (xs.map σ))) hΛs
    constructor
    · intro h
      have hA : A.eval σ = false := by simpa using h
      exact (ihf hA).negR.mono_bounds (by seq_arith) (by seq_arith)
    · intro h
      have hA : A.eval σ = true := by simpa using h
      exact (iht hA).negL.mono_bounds (by seq_arith) (by seq_arith)
  | thr j As ih =>
    /-- A threshold: evaluate the arguments (induction hypothesis), then the threshold. -/
    have hAs : ∀ A ∈ As,
        (A.eval σ = true → Derives hyps (depthList As + 1) (78 * A.size ^ 5 * (xs.length + 1))
          (lits xs (xs.map σ) ⟹ [A])) ∧
        (A.eval σ = false → Derives hyps (depthList As + 1) (78 * A.size ^ 5 * (xs.length + 1))
          (A :: lits xs (xs.map σ) ⟹ [])) := by
      intro A hA
      have hdA := depth_le_depthList hA
      obtain ⟨iht, ihf⟩ := ih A hA (List.Subset.trans (vars_subset_of_mem j hA) hC)
      exact ⟨fun h => (iht h).mono_bounds (by omega) le_rfl,
        fun h => (ihf h).mono_bounds (by omega) le_rfl⟩
    have key := eval_thr_aux (hyps := hyps) (e := fun A => 78 * A.size ^ 5 * (xs.length + 1))
      (q := xs.length) (d := depthList As + 1) (by omega) hΛs As le_rfl hAs j
    have hsize : (As.map fun A => 78 * A.size ^ 5 * (xs.length + 1)).sum + (As.length + 1) *
          (48 * (sizeList As + 1) ^ 3 + 10 * (2 * sizeList As + 2 * xs.length + 3)) ≤
        78 * (thr j As).size ^ 5 * (xs.length + 1) := by
      rw [size_thr]
      exact (Nat.add_le_add (sum_map_evalSize_le As xs.length)
        (evalThr_overhead_le xs.length (length_le_sizeList As))).trans
        (evalThr_pow_le (sizeList As) xs.length)
    have hdepth : depthList As + 1 ≤ max (thr j As).depth 1 := by seq_arith
    constructor
    · intro h
      exact (key.1 (by simpa using h)).mono_bounds hdepth hsize
    · intro h
      exact (key.2 (by simpa using h)).mono_bounds hdepth hsize

@[blueprint "lem:thr-eval-true"
  (statement := /-- \emph{Evaluation, true case.} If the variables of $C$ are among
    $x_1,\dots,x_q$ and $\sigma(C)=1$, then
    $\mathsf{PTK}[\max(\mathrm{dp}(C),1),\ 78\,|C|^5(q+1)]\vdash_{\mathcal H}
    \lambda_\sigma\Rightarrow C$. -/)]
theorem Derives.eval_true (σ : V → Bool) (xs : List V) {C : Formula V} (hC : C.vars ⊆ xs)
    (h : C.eval σ = true) :
    Derives hyps (max C.depth 1) (78 * C.size ^ 5 * (xs.length + 1))
      (lits xs (xs.map σ) ⟹ [C]) :=
  (Derives.eval_aux σ xs C hC).1 h

@[blueprint "lem:thr-eval-false"
  (statement := /-- \emph{Evaluation, false case.} If the variables of $C$ are among
    $x_1,\dots,x_q$ and $\sigma(C)=0$, then
    $\mathsf{PTK}[\max(\mathrm{dp}(C),1),\ 78\,|C|^5(q+1)]\vdash_{\mathcal H}
    C,\lambda_\sigma\Rightarrow$. -/)]
theorem Derives.eval_false (σ : V → Bool) (xs : List V) {C : Formula V} (hC : C.vars ⊆ xs)
    (h : C.eval σ = false) :
    Derives hyps (max C.depth 1) (78 * C.size ^ 5 * (xs.length + 1))
      (C :: lits xs (xs.map σ) ⟹ []) :=
  (Derives.eval_aux σ xs C hC).2 h

end PTK

end TC0SubExp
