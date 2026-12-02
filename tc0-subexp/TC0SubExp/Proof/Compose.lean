import TC0SubExp.Proof.Soundness

/-!
# Composition of PTK derivations (generic fact G2)

Theorem module on the definitions of `TC0SubExp.Defs.PTK`: derivations compose with **additive**
sizes and maximal depth.

* Chaining: a derived sequent may be used as a hypothesis (`PTK.Derives.chain`), also for a
  finite list of derived sequents (`PTK.Derives.chain_list`); monotonicity in the hypotheses
  (`PTK.Derives.mono_hyps`).
* One rule applied to derived premises, with one size per premise (`PTK.Derives.of_rule₀`,
  `of_rule₁`, `of_rule₂`).
* Weakening (the structural rule): `PTK.Derives.weaken`.
* Cut: `PTK.Derives.cut` (same contexts), `PTK.Derives.cut_of_subset` and
  `PTK.Derives.cut_append` (different contexts; the premises are weakened first).
* Derived inferences with explicit bounds: the negation rules `PTK.Derives.negL`, `negR` and
  their inverses `negL_inv`, `negR_inv` (by cut against `⟹ ¬A, A` and `¬A, A ⟹`), the identities
  `A ⟹ A`, `¬A, A ⟹`, `⟹ ¬A, A`, `¬¬A ⟹ A`, `A ⟹ ¬¬A`, modus ponens (`PTK.Derives.mp`,
  `mp_append`) and transitivity (`PTK.Derives.trans`).

All bounds are explicit natural numbers. With `a = |A|` and `N = |Γ ⟹ Δ|` the overheads are:
weakening `+ |Γ' ⟹ Δ'|`; cut `+ N`; cut with contexts `+ 3 N + 2 a`; negation rules
`+ |conclusion|`; inverse negation rules `+ 3 |conclusion| + 6 a + 5`.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Size and depth of sequents with one more formula, and of concatenations -/

namespace Sequent

variable {V : Type u}

-- HINT: `simp only [Sequent.size_mk, sizeList_cons]`, then `omega`.
@[blueprint "aux:ptk-sequent-size-cons-ante"
  (statement := /-- $|A,\Gamma\Rightarrow\Delta|=|A|+|\Gamma\Rightarrow\Delta|$. -/)]
theorem size_cons_ante (A : Formula V) (Γ Δ : List (Formula V)) :
    (A :: Γ ⟹ Δ).size = A.size + (Γ ⟹ Δ).size := by
  simp only [Sequent.size_mk, sizeList_cons]
  omega

-- HINT: `simp only [Sequent.size_mk, sizeList_cons]`, then `omega`.
@[blueprint "aux:ptk-sequent-size-cons-succ"
  (statement := /-- $|\Gamma\Rightarrow A,\Delta|=|A|+|\Gamma\Rightarrow\Delta|$. -/)]
theorem size_cons_succ (A : Formula V) (Γ Δ : List (Formula V)) :
    (Γ ⟹ A :: Δ).size = A.size + (Γ ⟹ Δ).size := by
  simp only [Sequent.size_mk, sizeList_cons]
  omega

-- HINT: `simp only [Sequent.depth_mk, depthList_cons]`, then `omega` (which knows `max`).
@[blueprint "aux:ptk-sequent-depth-cons-ante"
  (statement := /-- $\mathrm{dp}(A,\Gamma\Rightarrow\Delta)=
    \max(\mathrm{dp}(A),\mathrm{dp}(\Gamma\Rightarrow\Delta))$. -/)]
theorem depth_cons_ante (A : Formula V) (Γ Δ : List (Formula V)) :
    (A :: Γ ⟹ Δ).depth = max A.depth (Γ ⟹ Δ).depth := by
  simp only [Sequent.depth_mk, depthList_cons]
  omega

-- HINT: `simp only [Sequent.depth_mk, depthList_cons]`, then `omega` (which knows `max`).
@[blueprint "aux:ptk-sequent-depth-cons-succ"
  (statement := /-- $\mathrm{dp}(\Gamma\Rightarrow A,\Delta)=
    \max(\mathrm{dp}(A),\mathrm{dp}(\Gamma\Rightarrow\Delta))$. -/)]
theorem depth_cons_succ (A : Formula V) (Γ Δ : List (Formula V)) :
    (Γ ⟹ A :: Δ).depth = max A.depth (Γ ⟹ Δ).depth := by
  simp only [Sequent.depth_mk, depthList_cons]
  omega

-- HINT: `simp only [Sequent.depth_mk]`, then
-- `exact max_le_max (depthList_le_of_subset hΓ) (depthList_le_of_subset hΔ)`.
@[blueprint "aux:ptk-sequent-depth-mono"
  (statement := /-- If every formula of $\Gamma$ occurs in $\Gamma'$ and every formula of
    $\Delta$ occurs in $\Delta'$, then
    $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le\mathrm{dp}(\Gamma'\Rightarrow\Delta')$. -/)]
theorem depth_le_of_subset {Γ Γ' Δ Δ' : List (Formula V)} (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    (Γ ⟹ Δ).depth ≤ (Γ' ⟹ Δ').depth := by
  simp only [Sequent.depth_mk]
  exact max_le_max (depthList_le_of_subset hΓ) (depthList_le_of_subset hΔ)

-- HINT: `simp only [Sequent.size_mk, sizeList_append]`, then `omega`.
@[blueprint "aux:ptk-sequent-size-append"
  (statement := /-- $|\Gamma_1,\Gamma_2\Rightarrow\Delta_1,\Delta_2|+1=
    |\Gamma_1\Rightarrow\Delta_1|+|\Gamma_2\Rightarrow\Delta_2|$ (the arrow is counted once on
    the left and twice on the right). -/)]
theorem size_append (Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)) :
    (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂).size + 1 = (Γ₁ ⟹ Δ₁).size + (Γ₂ ⟹ Δ₂).size := by
  simp only [Sequent.size_mk, sizeList_append]
  omega

-- HINT: `simp only [Sequent.depth_mk, depthList_append]`, then `omega` (which knows `max`).
@[blueprint "aux:ptk-sequent-depth-append"
  (statement := /-- $\mathrm{dp}(\Gamma_1,\Gamma_2\Rightarrow\Delta_1,\Delta_2)=
    \max(\mathrm{dp}(\Gamma_1\Rightarrow\Delta_1),\mathrm{dp}(\Gamma_2\Rightarrow\Delta_2))$. -/)]
theorem depth_append (Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)) :
    (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂).depth = max (Γ₁ ⟹ Δ₁).depth (Γ₂ ⟹ Δ₂).depth := by
  simp only [Sequent.depth_mk, depthList_append]
  omega

end Sequent

namespace PTK

variable {V : Type u} {hyps hyps' : Set (Sequent V)} {π π₁ π₂ : Derivation V}
  {S S₁ S₂ : Sequent V} {d d' s s' s₁ s₂ : ℕ} {A B C : Formula V}
  {Γ Δ Γ' Δ' Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)}

/-! ### Concatenating derivations whose hypotheses are derived lines -/

-- HINT: `obtain ⟨pre, post, rfl⟩ := List.append_of_mem hS`, then
-- `exact (isDerivation_iff_forall_split.1 h pre S post rfl).imp_right`
-- `  fun hs => hs.mono (List.subset_append_left _ _)` (`Step.mono` enlarges the list of lines).
@[blueprint "aux:ptk-line-justified"
  (statement := /-- Every line $S$ of a PTK derivation $\pi$ from $\mathcal H$ is in
    $\mathcal H$ or follows by one inference from (lines of) $\pi$. -/)]
theorem IsDerivation.mem_or_step (h : IsDerivation hyps π) (hS : S ∈ π) :
    S ∈ hyps ∨ Step π S := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hS
  exact (isDerivation_iff_forall_split.1 h pre S post rfl).imp_right
    fun hs => hs.mono (List.subset_append_left _ _)

@[blueprint "aux:ptk-append-derived-hyps"
  (statement := /-- Let $\pi_1$ be a PTK derivation from $\mathcal H$ and $\pi_2$ a PTK
    derivation from $\mathcal H'$. If every sequent of $\mathcal H'$ is in $\mathcal H$ or is a
    line of $\pi_1$, then the concatenation $\pi_1\pi_2$ is a PTK derivation from
    $\mathcal H$. -/)]
theorem IsDerivation.append_of_forall_mem (h₁ : IsDerivation hyps π₁)
    (h₂ : IsDerivation hyps' π₂) (hsub : ∀ H ∈ hyps', H ∈ hyps ∨ H ∈ π₁) :
    IsDerivation hyps (π₁ ++ π₂) := by
  /-- Induction on the number of lines of $\pi_2$. A line of $\pi_2$ that is a hypothesis in
  $\mathcal H'$ is in $\mathcal H$, or it is a line of $\pi_1$ and is justified again by the
  inference that justified it in $\pi_1$ (or as a hypothesis of $\mathcal H$). -/
  induction π₂ using List.reverseRecOn with
  | nil => simpa using h₁
  | append_singleton π₂ T ih =>
    obtain ⟨hπ₂, hT⟩ := isDerivation_concat_iff.1 h₂
    rw [← List.append_assoc]
    refine (ih hπ₂).concat ?_
    rcases hT with hT | hT
    · rcases hsub T hT with hT | hT
      · exact Or.inl hT
      · exact (h₁.mem_or_step hT).imp_right fun hs => hs.mono (List.subset_append_left _ _)
    · exact Or.inr (hT.mono (List.subset_append_right _ _))

-- HINT: `simp [List.getLast?_append, h]` (`List.getLast?_append` says
-- `(l ++ l').getLast? = l'.getLast?.or l.getLast?`).
@[blueprint "aux:ptk-last-append"
  (statement := /-- If the last line of $\pi_2$ is $S$, then the last line of the concatenation
    $\pi_1\pi_2$ is $S$. -/)]
theorem Derivation.getLast?_append_of_getLast? (π₁ : Derivation V) (h : π₂.getLast? = some S) :
    (π₁ ++ π₂).getLast? = some S := by
  simp [List.getLast?_append, h]

-- HINT: `obtain ⟨π, -, hlast, hd, -⟩ := h`, then
-- `exact (Derivation.depth_le_of_mem (List.mem_of_getLast? hlast)).trans hd`.
@[blueprint "aux:ptk-derives-depth-le"
  (statement := /-- If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$, then $\mathrm{dp}(S)\le d$. -/)]
theorem Derives.depth_le (h : Derives hyps d s S) : S.depth ≤ d := by
  obtain ⟨π, -, hlast, hd, -⟩ := h
  exact (Derivation.depth_le_of_mem (List.mem_of_getLast? hlast)).trans hd

-- HINT: `obtain ⟨π, -, hlast, -, hs⟩ := h`, then
-- `exact (Derivation.size_le_of_mem (List.mem_of_getLast? hlast)).trans hs`.
@[blueprint "aux:ptk-derives-size-le"
  (statement := /-- If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$, then $|S|\le s$. -/)]
theorem Derives.size_le (h : Derives hyps d s S) : S.size ≤ s := by
  obtain ⟨π, -, hlast, -, hs⟩ := h
  exact (Derivation.size_le_of_mem (List.mem_of_getLast? hlast)).trans hs

@[blueprint "aux:ptk-derives-mono-bounds"
  (statement := /-- The judgement $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ is monotone in $d$ and
    in $s$. -/)]
theorem Derives.mono_bounds (h : Derives hyps d s S) (hd : d ≤ d') (hs : s ≤ s') :
    Derives hyps d' s' S :=
  h.mono hd hs Set.Subset.rfl

@[blueprint "lem:ptk-mono-hyps"
  (statement := /-- \emph{Monotonicity in the hypotheses.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ and $\mathcal H\subseteq\mathcal H'$, then
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H'}S$. -/)]
theorem Derives.mono_hyps (h : Derives hyps d s S) (hsub : hyps ⊆ hyps') :
    Derives hyps' d s S :=
  h.mono le_rfl le_rfl hsub

/-! ### Chaining -/

@[blueprint "lem:ptk-chain"
  (statement := /-- \emph{Lemma chaining.} If $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}S_1$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H\cup\{S_1\}}S_2$, then
    $\mathsf{PTK}[d,s_1+s_2]\vdash_{\mathcal H}S_2$: a derived sequent may be used as a
    hypothesis, and the sizes add up. -/)]
theorem Derives.chain (h₁ : Derives hyps d s₁ S₁) (h₂ : Derives (insert S₁ hyps) d s₂ S₂) :
    Derives hyps d (s₁ + s₂) S₂ := by
  /-- Concatenate the two derivations: the lines of the second one that are the hypothesis $S_1$
  are lines of the first one. -/
  obtain ⟨π₁, hπ₁, hl₁, hd₁, hs₁⟩ := h₁
  obtain ⟨π₂, hπ₂, hl₂, hd₂, hs₂⟩ := h₂
  refine ⟨π₁ ++ π₂, hπ₁.append_of_forall_mem hπ₂ ?_,
    Derivation.getLast?_append_of_getLast? π₁ hl₂, ?_, ?_⟩
  · rintro H (rfl | hH)
    · exact Or.inr (List.mem_of_getLast? hl₁)
    · exact Or.inl hH
  · rw [Derivation.depth_append]
    exact max_le hd₁ hd₂
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs₁ hs₂

@[blueprint "lem:ptk-chain-list"
  (statement := /-- \emph{Lemma chaining, finite list.} Let $L$ be a finite list of sequents with
    $\mathsf{PTK}[d,t_P]\vdash_{\mathcal H}P$ for every $P\in L$. If
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H\cup L}S$, then
    $\mathsf{PTK}[d,\ \sum_{P\in L}t_P+s_2]\vdash_{\mathcal H}S$ (sum over the list, with
    multiplicity). -/)]
theorem Derives.chain_list (Ps : List (Sequent V)) {t : Sequent V → ℕ}
    (hPs : ∀ P ∈ Ps, Derives hyps d (t P) P) (h : Derives (hyps ∪ {P | P ∈ Ps}) d s₂ S) :
    Derives hyps d ((Ps.map t).sum + s₂) S := by
  /-- Concatenate derivations of the sequents of $L$, then append the derivation of $S$. -/
  obtain ⟨π₁, hπ₁, hmem, hd₁, hs₁⟩ := exists_isDerivation_of_forall_derives Ps hPs
  obtain ⟨π₂, hπ₂, hl₂, hd₂, hs₂⟩ := h
  refine ⟨π₁ ++ π₂, hπ₁.append_of_forall_mem hπ₂ ?_,
    Derivation.getLast?_append_of_getLast? π₁ hl₂, ?_, ?_⟩
  · rintro H (hH | hH)
    · exact Or.inl hH
    · exact Or.inr (hmem H hH)
  · rw [Derivation.depth_append]
    exact max_le hd₁ hd₂
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs₁ hs₂

/-! ### One rule applied to derived premises -/

@[blueprint "aux:ptk-rule-zero"
  (statement := /-- An instance $r$ of a rule without premises (an initial sequent) with
    conclusion $S$ gives $\mathsf{PTK}[\mathrm{dp}(S),|S|]\vdash_{\mathcal H}S$ (a one-line
    derivation). -/)]
theorem Derives.of_rule₀ (r : Rule V) (hr : r.premises = []) :
    Derives hyps r.conclusion.depth r.conclusion.size r.conclusion :=
  ⟨[r.conclusion], isDerivation_nil.concat_rule r (by simp [hr]), rfl, by simp, by simp⟩

@[blueprint "aux:ptk-rule-one"
  (statement := /-- Let $r$ be an instance of a rule with exactly one premise $P$ and conclusion
    $S$. If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}P$, then
    $\mathsf{PTK}[\max(d,\mathrm{dp}(S)),\ s+|S|]\vdash_{\mathcal H}S$. -/)]
theorem Derives.of_rule₁ (r : Rule V) {P : Sequent V} (hr : r.premises = [P])
    (h : Derives hyps d s P) :
    Derives hyps (max d r.conclusion.depth) (s + r.conclusion.size) r.conclusion := by
  obtain ⟨π, hπ, hl, hd, hs⟩ := h
  refine ⟨π ++ [r.conclusion], hπ.concat_rule r ?_, by simp, ?_, ?_⟩
  · intro Q hQ
    rw [hr, List.mem_singleton] at hQ
    rw [hQ]
    exact List.mem_of_getLast? hl
  · rw [Derivation.depth_concat]
    exact max_le_max hd le_rfl
  · rw [Derivation.size_concat]
    exact Nat.add_le_add_right hs _

@[blueprint "aux:ptk-rule-two"
  (statement := /-- Let $r$ be an instance of a rule with exactly two premises $P_1,P_2$ and
    conclusion $S$. If $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}P_1$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}P_2$, then
    $\mathsf{PTK}[\max(d,\mathrm{dp}(S)),\ s_1+s_2+|S|]\vdash_{\mathcal H}S$. -/)]
theorem Derives.of_rule₂ (r : Rule V) {P₁ P₂ : Sequent V} (hr : r.premises = [P₁, P₂])
    (h₁ : Derives hyps d s₁ P₁) (h₂ : Derives hyps d s₂ P₂) :
    Derives hyps (max d r.conclusion.depth) (s₁ + s₂ + r.conclusion.size) r.conclusion := by
  /-- Concatenate the two derivations and append the conclusion as a new line. -/
  obtain ⟨π₁, hπ₁, hl₁, hd₁, hs₁⟩ := h₁
  obtain ⟨π₂, hπ₂, hl₂, hd₂, hs₂⟩ := h₂
  refine ⟨π₁ ++ π₂ ++ [r.conclusion], (hπ₁.append hπ₂).concat_rule r ?_, by simp, ?_, ?_⟩
  · intro Q hQ
    rw [hr, List.mem_cons, List.mem_singleton] at hQ
    rcases hQ with hQ | hQ
    · rw [hQ]
      exact List.mem_append_left _ (List.mem_of_getLast? hl₁)
    · rw [hQ]
      exact List.mem_append_right _ (List.mem_of_getLast? hl₂)
  · rw [Derivation.depth_concat, Derivation.depth_append]
    exact max_le_max (max_le hd₁ hd₂) le_rfl
  · rw [Derivation.size_concat, Derivation.size_append]
    exact Nat.add_le_add_right (Nat.add_le_add hs₁ hs₂) _

/-! ### Weakening -/

@[blueprint "lem:ptk-weaken"
  (statement := /-- \emph{Weakening (structural rule).} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$, every formula of $\Gamma$
    occurs in $\Gamma'$ and every formula of $\Delta$ occurs in $\Delta'$, then
    $\mathsf{PTK}[\max(d,\mathrm{dp}(\Gamma'\Rightarrow\Delta')),\
    s+|\Gamma'\Rightarrow\Delta'|]\vdash_{\mathcal H}\Gamma'\Rightarrow\Delta'$. This covers
    weakening, exchange and contraction on both sides. -/)]
theorem Derives.weaken (h : Derives hyps d s (Γ ⟹ Δ)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    Derives hyps (max d (Sequent.depth (Γ' ⟹ Δ'))) (s + Sequent.size (Γ' ⟹ Δ')) (Γ' ⟹ Δ') :=
  Derives.of_rule₁ (.struct Γ Δ Γ' Δ' hΓ hΔ) rfl h

@[blueprint "lem:ptk-weaken-depth"
  (statement := /-- Weakening without new depth: if in addition
    $\mathrm{dp}(\Gamma'\Rightarrow\Delta')\le d$, then
    $\mathsf{PTK}[d,\ s+|\Gamma'\Rightarrow\Delta'|]\vdash_{\mathcal H}
    \Gamma'\Rightarrow\Delta'$. -/)]
theorem Derives.weaken_of_depth_le (h : Derives hyps d s (Γ ⟹ Δ)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (hd : Sequent.depth (Γ' ⟹ Δ') ≤ d) :
    Derives hyps d (s + Sequent.size (Γ' ⟹ Δ')) (Γ' ⟹ Δ') :=
  (h.weaken hΓ hΔ).mono_bounds (max_le le_rfl hd) le_rfl

/-! ### Cut -/

@[blueprint "lem:ptk-cut"
  (statement := /-- \emph{Cut.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow A,\Delta$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$, then
    $\mathsf{PTK}[d,\ s_1+s_2+|\Gamma\Rightarrow\Delta|]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. The depth does not grow, since the formulas of the conclusion
    occur in the premises. -/)]
theorem Derives.cut (h₁ : Derives hyps d s₁ (Γ ⟹ A :: Δ)) (h₂ : Derives hyps d s₂ (A :: Γ ⟹ Δ)) :
    Derives hyps d (s₁ + s₂ + Sequent.size (Γ ⟹ Δ)) (Γ ⟹ Δ) := by
  have hd : (Γ ⟹ Δ).depth ≤ d :=
    (Sequent.depth_le_of_subset (List.Subset.refl Γ) (List.subset_cons_self A Δ)).trans
      h₁.depth_le
  exact (Derives.of_rule₂ (.cut A Γ Δ) rfl h₁ h₂).mono_bounds (max_le le_rfl hd) le_rfl

@[blueprint "lem:ptk-cut-subset"
  (statement := /-- \emph{Cut with contexts.} Let
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow A,\Delta_1$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}A,\Gamma_2\Rightarrow\Delta_2$, and let
    $\Gamma,\Delta$ be lists such that every formula of $\Gamma_1$ and of $\Gamma_2$ occurs in
    $\Gamma$ and every formula of $\Delta_1$ and of $\Delta_2$ occurs in $\Delta$. Then
    $\mathsf{PTK}[\max(d,\mathrm{dp}(\Gamma\Rightarrow\Delta)),\
    s_1+s_2+3\,|\Gamma\Rightarrow\Delta|+2\,|A|]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.cut_of_subset (h₁ : Derives hyps d s₁ (Γ₁ ⟹ A :: Δ₁))
    (h₂ : Derives hyps d s₂ (A :: Γ₂ ⟹ Δ₂)) (hΓ₁ : Γ₁ ⊆ Γ) (hΓ₂ : Γ₂ ⊆ Γ) (hΔ₁ : Δ₁ ⊆ Δ)
    (hΔ₂ : Δ₂ ⊆ Δ) :
    Derives hyps (max d (Sequent.depth (Γ ⟹ Δ)))
      (s₁ + s₂ + 3 * Sequent.size (Γ ⟹ Δ) + 2 * A.size) (Γ ⟹ Δ) := by
  /-- Weaken the two premises to $\Gamma\Rightarrow A,\Delta$ and $A,\Gamma\Rightarrow\Delta$
  (two lines of size $|A|+|\Gamma\Rightarrow\Delta|$), then cut (one line of size
  $|\Gamma\Rightarrow\Delta|$). -/
  have hA := h₁.depth_le
  rw [Sequent.depth_cons_succ A Γ₁ Δ₁] at hA
  have w₁ := h₁.weaken hΓ₁ (List.cons_subset_cons A hΔ₁)
  have w₂ := h₂.weaken (List.cons_subset_cons A hΓ₂) hΔ₂
  have hd₁ : max d (Γ ⟹ A :: Δ).depth ≤ max d (Γ ⟹ Δ).depth := by
    rw [Sequent.depth_cons_succ A Γ Δ]
    omega
  have hd₂ : max d (A :: Γ ⟹ Δ).depth ≤ max d (Γ ⟹ Δ).depth := by
    rw [Sequent.depth_cons_ante A Γ Δ]
    omega
  refine ((w₁.mono_bounds hd₁ le_rfl).cut (w₂.mono_bounds hd₂ le_rfl)).mono_bounds le_rfl ?_
  rw [Sequent.size_cons_succ A Γ Δ, Sequent.size_cons_ante A Γ Δ]
  omega

@[blueprint "lem:ptk-cut-append"
  (statement := /-- \emph{Cut with concatenated contexts.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow A,\Delta_1$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}A,\Gamma_2\Rightarrow\Delta_2$, then, with
    $S=(\Gamma_1,\Gamma_2\Rightarrow\Delta_1,\Delta_2)$,
    $\mathsf{PTK}[d,\ s_1+s_2+3\,|S|+2\,|A|]\vdash_{\mathcal H}S$. -/)]
theorem Derives.cut_append (h₁ : Derives hyps d s₁ (Γ₁ ⟹ A :: Δ₁))
    (h₂ : Derives hyps d s₂ (A :: Γ₂ ⟹ Δ₂)) :
    Derives hyps d (s₁ + s₂ + 3 * Sequent.size (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂) + 2 * A.size)
      (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂) := by
  have hd₁ := h₁.depth_le
  have hd₂ := h₂.depth_le
  rw [Sequent.depth_cons_succ A Γ₁ Δ₁] at hd₁
  rw [Sequent.depth_cons_ante A Γ₂ Δ₂] at hd₂
  refine (h₁.cut_of_subset h₂ (List.subset_append_left Γ₁ Γ₂) (List.subset_append_right Γ₁ Γ₂)
    (List.subset_append_left Δ₁ Δ₂) (List.subset_append_right Δ₁ Δ₂)).mono_bounds ?_ le_rfl
  rw [Sequent.depth_append Γ₁ Γ₂ Δ₁ Δ₂]
  omega

@[blueprint "lem:ptk-cut-append-le"
  (statement := /-- \emph{Cut with concatenated contexts, clean bound.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow A,\Delta_1$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}A,\Gamma_2\Rightarrow\Delta_2$, then
    $\mathsf{PTK}[d,\ 4(s_1+s_2)]\vdash_{\mathcal H}
    \Gamma_1,\Gamma_2\Rightarrow\Delta_1,\Delta_2$. -/)]
theorem Derives.cut_append_le (h₁ : Derives hyps d s₁ (Γ₁ ⟹ A :: Δ₁))
    (h₂ : Derives hyps d s₂ (A :: Γ₂ ⟹ Δ₂)) :
    Derives hyps d (4 * (s₁ + s₂)) (Γ₁ ++ Γ₂ ⟹ Δ₁ ++ Δ₂) := by
  /-- The two premises are lines of the given derivations, so
  $|\Gamma_1,\Gamma_2\Rightarrow\Delta_1,\Delta_2|+2|A|+1\le s_1+s_2$. -/
  have hs₁ := h₁.size_le
  have hs₂ := h₂.size_le
  rw [Sequent.size_cons_succ A Γ₁ Δ₁] at hs₁
  rw [Sequent.size_cons_ante A Γ₂ Δ₂] at hs₂
  have := Sequent.size_append Γ₁ Γ₂ Δ₁ Δ₂
  exact (h₁.cut_append h₂).mono_bounds le_rfl (by omega)

/-! ### Negation rules and identities -/

@[blueprint "lem:ptk-negl"
  (statement := /-- \emph{Negation left.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow A,\Delta$, then
    $\mathsf{PTK}[\max(d,\mathrm{dp}(A)+1),\ s+|\neg A,\Gamma\Rightarrow\Delta|]
    \vdash_{\mathcal H}\neg A,\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.negL (h : Derives hyps d s (Γ ⟹ A :: Δ)) :
    Derives hyps (max d (A.depth + 1)) (s + Sequent.size (neg A :: Γ ⟹ Δ)) (neg A :: Γ ⟹ Δ) := by
  have hd := h.depth_le
  rw [Sequent.depth_cons_succ A Γ Δ] at hd
  have hc : (neg A :: Γ ⟹ Δ).depth = max (A.depth + 1) (Γ ⟹ Δ).depth := by
    rw [Sequent.depth_cons_ante (neg A) Γ Δ, depth_neg]
  refine (Derives.of_rule₁ (.negL A Γ Δ) rfl h).mono_bounds ?_ le_rfl
  change max d (neg A :: Γ ⟹ Δ).depth ≤ max d (A.depth + 1)
  omega

@[blueprint "lem:ptk-negr"
  (statement := /-- \emph{Negation right.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$, then
    $\mathsf{PTK}[\max(d,\mathrm{dp}(A)+1),\ s+|\Gamma\Rightarrow\neg A,\Delta|]
    \vdash_{\mathcal H}\Gamma\Rightarrow\neg A,\Delta$. -/)]
theorem Derives.negR (h : Derives hyps d s (A :: Γ ⟹ Δ)) :
    Derives hyps (max d (A.depth + 1)) (s + Sequent.size (Γ ⟹ neg A :: Δ)) (Γ ⟹ neg A :: Δ) := by
  have hd := h.depth_le
  rw [Sequent.depth_cons_ante A Γ Δ] at hd
  have hc : (Γ ⟹ neg A :: Δ).depth = max (A.depth + 1) (Γ ⟹ Δ).depth := by
    rw [Sequent.depth_cons_succ (neg A) Γ Δ, depth_neg]
  refine (Derives.of_rule₁ (.negR A Γ Δ) rfl h).mono_bounds ?_ le_rfl
  change max d (Γ ⟹ neg A :: Δ).depth ≤ max d (A.depth + 1)
  omega

@[blueprint "lem:ptk-ax"
  (statement := /-- \emph{Identity.} $\mathsf{PTK}[\mathrm{dp}(A),\ 2|A|+1]\vdash_{\mathcal H}
    A\Rightarrow A$ (one initial sequent). -/)]
theorem Derives.ax (A : Formula V) : Derives hyps A.depth (2 * A.size + 1) ([A] ⟹ [A]) := by
  refine (Derives.of_rule₀ (hyps := hyps) (.ax A) rfl).mono_bounds ?_ ?_
  · change ([A] ⟹ [A]).depth ≤ A.depth
    simp only [Sequent.depth_mk, depthList_cons, depthList_nil]
    omega
  · change ([A] ⟹ [A]).size ≤ 2 * A.size + 1
    simp only [Sequent.size_mk, sizeList_cons, sizeList_nil]
    omega

@[blueprint "lem:ptk-neg-ax-left"
  (statement := /-- \emph{Contradiction.} $\mathsf{PTK}[\mathrm{dp}(A)+1,\ 4|A|+3]
    \vdash_{\mathcal H}\neg A,A\Rightarrow$ (identity, then negation left). -/)]
theorem Derives.neg_ax_left (A : Formula V) :
    Derives hyps (A.depth + 1) (4 * A.size + 3) ([neg A, A] ⟹ []) := by
  refine (Derives.ax (hyps := hyps) A).negL.mono_bounds ?_ ?_
  · omega
  · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, size_neg]
    omega

@[blueprint "lem:ptk-neg-ax-right"
  (statement := /-- \emph{Excluded middle.} $\mathsf{PTK}[\mathrm{dp}(A)+1,\ 4|A|+3]
    \vdash_{\mathcal H}\ \Rightarrow\neg A,A$ (identity, then negation right). -/)]
theorem Derives.neg_ax_right (A : Formula V) :
    Derives hyps (A.depth + 1) (4 * A.size + 3) ([] ⟹ [neg A, A]) := by
  refine (Derives.ax (hyps := hyps) A).negR.mono_bounds ?_ ?_
  · omega
  · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, size_neg]
    omega

@[blueprint "lem:ptk-neg-neg-left"
  (statement := /-- \emph{Double negation elimination.}
    $\mathsf{PTK}[\mathrm{dp}(A)+2,\ 6|A|+6]\vdash_{\mathcal H}\neg\neg A\Rightarrow A$
    (excluded middle, then negation left). -/)]
theorem Derives.neg_neg_left (A : Formula V) :
    Derives hyps (A.depth + 2) (6 * A.size + 6) ([neg (neg A)] ⟹ [A]) := by
  refine (Derives.neg_ax_right (hyps := hyps) A).negL.mono_bounds ?_ ?_
  · rw [depth_neg]
    omega
  · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, size_neg]
    omega

@[blueprint "lem:ptk-neg-neg-right"
  (statement := /-- \emph{Double negation introduction.}
    $\mathsf{PTK}[\mathrm{dp}(A)+2,\ 6|A|+6]\vdash_{\mathcal H}A\Rightarrow\neg\neg A$
    (contradiction, then negation right). -/)]
theorem Derives.neg_neg_right (A : Formula V) :
    Derives hyps (A.depth + 2) (6 * A.size + 6) ([A] ⟹ [neg (neg A)]) := by
  refine (Derives.neg_ax_left (hyps := hyps) A).negR.mono_bounds ?_ ?_
  · rw [depth_neg]
    omega
  · simp only [Sequent.size_mk, sizeList_cons, sizeList_nil, size_neg]
    omega

@[blueprint "lem:ptk-negl-inv"
  (statement := /-- \emph{Inversion of negation left.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\neg A,\Gamma\Rightarrow\Delta$, then
    $\mathsf{PTK}[d,\ s+3\,|\Gamma\Rightarrow A,\Delta|+6\,|A|+5]\vdash_{\mathcal H}
    \Gamma\Rightarrow A,\Delta$. -/)]
theorem Derives.negL_inv (h : Derives hyps d s (neg A :: Γ ⟹ Δ)) :
    Derives hyps d (s + 3 * Sequent.size (Γ ⟹ A :: Δ) + 6 * A.size + 5) (Γ ⟹ A :: Δ) := by
  /-- Cut on $\neg A$ between $\Rightarrow\neg A,A$ and the given sequent, with the contexts
  weakened to $\Gamma$ and $A,\Delta$. -/
  have hd := h.depth_le
  rw [Sequent.depth_cons_ante (neg A) Γ Δ, depth_neg] at hd
  have hem : Derives hyps d (4 * A.size + 3) ([] ⟹ neg A :: [A]) :=
    (Derives.neg_ax_right A).mono_bounds (by omega) le_rfl
  refine (hem.cut_of_subset h (List.nil_subset Γ) (List.Subset.refl Γ)
    (List.cons_subset_cons A (List.nil_subset Δ)) (List.subset_cons_self A Δ)).mono_bounds ?_ ?_
  · rw [Sequent.depth_cons_succ A Γ Δ]
    omega
  · rw [size_neg]
    omega

@[blueprint "lem:ptk-negr-inv"
  (statement := /-- \emph{Inversion of negation right.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\neg A,\Delta$, then
    $\mathsf{PTK}[d,\ s+3\,|A,\Gamma\Rightarrow\Delta|+6\,|A|+5]\vdash_{\mathcal H}
    A,\Gamma\Rightarrow\Delta$. -/)]
theorem Derives.negR_inv (h : Derives hyps d s (Γ ⟹ neg A :: Δ)) :
    Derives hyps d (s + 3 * Sequent.size (A :: Γ ⟹ Δ) + 6 * A.size + 5) (A :: Γ ⟹ Δ) := by
  /-- Cut on $\neg A$ between the given sequent and $\neg A,A\Rightarrow$, with the contexts
  weakened to $A,\Gamma$ and $\Delta$. -/
  have hd := h.depth_le
  rw [Sequent.depth_cons_succ (neg A) Γ Δ, depth_neg] at hd
  have hcontra : Derives hyps d (4 * A.size + 3) (neg A :: [A] ⟹ []) :=
    (Derives.neg_ax_left A).mono_bounds (by omega) le_rfl
  refine (h.cut_of_subset hcontra (List.subset_cons_self A Γ)
    (List.cons_subset_cons A (List.nil_subset Γ)) (List.Subset.refl Δ)
    (List.nil_subset Δ)).mono_bounds ?_ ?_
  · rw [Sequent.depth_cons_ante A Γ Δ]
    omega
  · rw [size_neg]
    omega

/-! ### Modus ponens and transitivity -/

@[blueprint "lem:ptk-mp"
  (statement := /-- \emph{Modus ponens.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow A$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}A,\Gamma\Rightarrow B$, then
    $\mathsf{PTK}[d,\ s_1+s_2+2\,|\Gamma\Rightarrow B|+|A|]\vdash_{\mathcal H}
    \Gamma\Rightarrow B$. -/)]
theorem Derives.mp (h₁ : Derives hyps d s₁ (Γ ⟹ [A])) (h₂ : Derives hyps d s₂ (A :: Γ ⟹ [B])) :
    Derives hyps d (s₁ + s₂ + 2 * Sequent.size (Γ ⟹ [B]) + A.size) (Γ ⟹ [B]) := by
  /-- Weaken the first premise to $\Gamma\Rightarrow A,B$, then cut on $A$. -/
  have hd₂ := h₂.depth_le
  rw [Sequent.depth_cons_ante A Γ [B]] at hd₂
  have w : Derives hyps d (s₁ + Sequent.size (Γ ⟹ A :: [B])) (Γ ⟹ A :: [B]) := by
    refine h₁.weaken_of_depth_le (List.Subset.refl Γ) (by simp) ?_
    rw [Sequent.depth_cons_succ A Γ [B]]
    omega
  refine (w.cut h₂).mono_bounds le_rfl ?_
  rw [Sequent.size_cons_succ A Γ [B]]
  omega

@[blueprint "lem:ptk-mp-append"
  (statement := /-- \emph{Modus ponens with two contexts.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma_1\Rightarrow A$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}A,\Gamma_2\Rightarrow B$, then
    $\mathsf{PTK}[d,\ s_1+s_2+3\,|\Gamma_1,\Gamma_2\Rightarrow B|+2\,|A|]\vdash_{\mathcal H}
    \Gamma_1,\Gamma_2\Rightarrow B$. -/)]
theorem Derives.mp_append (h₁ : Derives hyps d s₁ (Γ₁ ⟹ [A]))
    (h₂ : Derives hyps d s₂ (A :: Γ₂ ⟹ [B])) :
    Derives hyps d (s₁ + s₂ + 3 * Sequent.size (Γ₁ ++ Γ₂ ⟹ [B]) + 2 * A.size)
      (Γ₁ ++ Γ₂ ⟹ [B]) :=
  h₁.cut_append (Δ₁ := []) h₂

@[blueprint "lem:ptk-trans"
  (statement := /-- \emph{Transitivity.} If $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}A\Rightarrow B$
    and $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}B\Rightarrow C$, then
    $\mathsf{PTK}[d,\ s_1+s_2+3\,|A\Rightarrow C|+2\,|B|]\vdash_{\mathcal H}A\Rightarrow C$. -/)]
theorem Derives.trans (h₁ : Derives hyps d s₁ ([A] ⟹ [B])) (h₂ : Derives hyps d s₂ ([B] ⟹ [C])) :
    Derives hyps d (s₁ + s₂ + 3 * Sequent.size ([A] ⟹ [C]) + 2 * B.size) ([A] ⟹ [C]) :=
  h₁.cut_append (Γ₁ := [A]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [C]) h₂

end PTK

end TC0SubExp
