import TC0SubExp.Proof.Compose

/-!
# Derivations as data: `PTK.Realizes` (pilot U0 of the uniformity theorem, part P1)

The judgement
`PTK.Derives hyps d s S` of the library is an existence statement. This file names the witness:

* `PTK.Realizes π hyps d s S`: the list of lines `π` is a derivation from `hyps` with last line
  `S`, depth at most `d` and size at most `s`. `Derives hyps d s S ↔ ∃ π, Realizes π hyps d s S`
  holds by `Iff.rfl` (`PTK.derives_iff_exists_realizes`).
* `PTK.RealizesAll π hyps d s Ps`: the derivation `π` contains every sequent of the list `Ps` as
  a line (the body of `PTK.DerivesAll` of `Proof/Threshold.lean`).

Both are propositions, so proofs about them keep their eliminations of `∃` and `∨` and their
constants. A derivation-producing theorem of the library becomes a **pack**, a term of type
`{ρ // ∀ bounds, hypotheses → Realizes ρ …}` written `⟨_, fun … => by <the library's proof>⟩`;
Lean finds the generator `ρ` by unification.

## The primitives

The only proofs that handle a list of lines are in this file. Each primitive comes with its
**generator**, an explicit list program:

| primitive | generator |
| --- | --- |
| `Realizes.of_hyp` | `genHyp S = [S]` |
| `Realizes.of_rule₀` | `genRule₀ r = [r.conclusion]` |
| `Realizes.of_rule₁` | `genRule₁ r π = π ++ [r.conclusion]` |
| `Realizes.of_rule₂` | `genRule₂ r π₁ π₂ = π₁ ++ π₂ ++ [r.conclusion]` |
| `Realizes.chain`, `Realizes.chain_all`, `RealizesAll.chain`, `RealizesAll.append` | `π₁ ++ π₂` |
| `realizesAll_flatMap` | `l.flatMap σ` |
| `RealizesAll.realizes_restate` | `genRestate P π = π ++ [P]` |
| `RealizesAll.realizes_upTo` | `Derivation.upTo P π` (the lines up to the first `P`) |

A family of derivations (`∀ P ∈ Ps, Derives … P` in the library) is realized by a function
`σ : ι → Derivation V` on an index type together with a list `l : List ι` and the map
`f : ι → Sequent V` to the sequents (`Ps = l.map f`): a realizer is never selected by a proof of
membership.

To take one sequent out of a simultaneous derivation there are two generators: `genRestate`
repeats the sequent as a new last line (a structural rule with equal premise and conclusion;
no search, the size grows by the size of that line), `Derivation.upTo` cuts the derivation after
the first occurrence of the sequent (same bounds; an equality test on sequents).
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u}

/-! ### The realizability predicates -/

/-- The derivation `π` witnesses `PTK.Derives hyps d s S`: it is a derivation from `hyps` with
last line `S`, of depth at most `d` and size at most `s`. -/
@[blueprint "uni:realizes"
  (statement := /-- A list of lines $\pi$ \emph{realizes}
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ if $\pi$ is a PTK derivation from $\mathcal H$ whose
    last line is $S$, of depth at most $d$ and of size at most $s$. -/)]
def Realizes (π : Derivation V) (hyps : Set (Sequent V)) (d s : ℕ) (S : Sequent V) : Prop :=
  IsDerivation hyps π ∧ π.getLast? = some S ∧ Derivation.depth π ≤ d ∧ Derivation.size π ≤ s

/-- The derivation `π` witnesses `PTK.DerivesAll hyps d s Ps`: it is a derivation from `hyps` of
depth at most `d` and size at most `s` that contains every sequent of `Ps` as a line. -/
@[blueprint "uni:realizes-all"
  (statement := /-- A list of lines $\pi$ \emph{realizes}
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ for a finite list $L$ of sequents if $\pi$ is a PTK
    derivation from $\mathcal H$ of depth at most $d$ and size at most $s$ that contains every
    sequent of $L$ as a line. -/)]
def RealizesAll (π : Derivation V) (hyps : Set (Sequent V)) (d s : ℕ) (Ps : List (Sequent V)) :
    Prop :=
  IsDerivation hyps π ∧ (∀ P ∈ Ps, P ∈ π) ∧ Derivation.depth π ≤ d ∧ Derivation.size π ≤ s

@[blueprint "uni:derives-iff-realizes"
  (statement := /-- $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$ holds iff some list of lines
    realizes it (by definition). -/)]
theorem derives_iff_exists_realizes {hyps : Set (Sequent V)} {d s : ℕ} {S : Sequent V} :
    Derives hyps d s S ↔ ∃ π, Realizes π hyps d s S := Iff.rfl

variable {hyps hyps' : Set (Sequent V)} {π π₁ π₂ : Derivation V} {S S₁ S₂ P : Sequent V}
  {d d' s s' s₁ s₂ : ℕ} {Ps Qs : List (Sequent V)}

/-- A realized judgement holds. -/
theorem Realizes.derives (h : Realizes π hyps d s S) : Derives hyps d s S := ⟨π, h⟩

/-- A judgement that holds has a realizer (the definition, with the realizer typed by
`Realizes`). -/
theorem Derives.exists_realizes (h : Derives hyps d s S) : ∃ π, Realizes π hyps d s S := h

/-- The realizer is a derivation. -/
theorem Realizes.isDerivation (h : Realizes π hyps d s S) : IsDerivation hyps π := h.1

/-- The realized sequent is a line of the realizer. -/
theorem Realizes.mem (h : Realizes π hyps d s S) : S ∈ π := List.mem_of_getLast? h.2.1

/-- Monotonicity in the depth bound, the size bound and the hypotheses (same realizer). -/
theorem Realizes.mono (h : Realizes π hyps d s S) (hd : d ≤ d') (hs : s ≤ s')
    (hsub : hyps ⊆ hyps') : Realizes π hyps' d' s' S :=
  ⟨h.1.mono hsub, h.2.1, h.2.2.1.trans hd, h.2.2.2.trans hs⟩

/-- Monotonicity in the bounds (`PTK.Derives.mono_bounds`; same realizer). -/
theorem Realizes.mono_bounds (h : Realizes π hyps d s S) (hd : d ≤ d') (hs : s ≤ s') :
    Realizes π hyps d' s' S :=
  h.mono hd hs Set.Subset.rfl

/-- Monotonicity in the hypotheses (`PTK.Derives.mono_hyps`; same realizer). -/
theorem Realizes.mono_hyps (h : Realizes π hyps d s S) (hsub : hyps ⊆ hyps') :
    Realizes π hyps' d s S :=
  h.mono le_rfl le_rfl hsub

/-- The depth of a realized sequent is at most the depth bound (`PTK.Derives.depth_le`). -/
theorem Realizes.depth_le (h : Realizes π hyps d s S) : S.depth ≤ d :=
  h.derives.depth_le

/-- The size of a realized sequent is at most the size bound (`PTK.Derives.size_le`). -/
theorem Realizes.size_le (h : Realizes π hyps d s S) : S.size ≤ s :=
  h.derives.size_le

/-! ### Generators of single lines and of rule applications -/

/-- Generator of a hypothesis: one line. -/
@[blueprint "uni:gen-hyp"
  (statement := /-- The generator of a hypothesis $S$ is the one-line list $(S)$. -/)]
def genHyp (S : Sequent V) : Derivation V := [S]

/-- A hypothesis is realized by one line (`PTK.Derives.of_hyp`). -/
theorem Realizes.of_hyp (h : S ∈ hyps) : Realizes (genHyp S) hyps S.depth S.size S :=
  ⟨isDerivation_nil.concat_hyp h, rfl, by simp [genHyp], by simp [genHyp]⟩

/-- Generator of a rule without premises: one line. -/
@[blueprint "uni:gen-rule-zero"
  (statement := /-- The generator of an instance $r$ of a rule without premises is the one-line
    list consisting of the conclusion of $r$. -/)]
def genRule₀ (r : Rule V) : Derivation V := [r.conclusion]

/-- A rule without premises is realized by one line (`PTK.Derives.of_rule₀`). -/
theorem Realizes.of_rule₀ (r : Rule V) (hr : r.premises = []) :
    Realizes (genRule₀ r) hyps r.conclusion.depth r.conclusion.size r.conclusion :=
  ⟨isDerivation_nil.concat_rule r (by simp [hr]), rfl, by simp [genRule₀], by simp [genRule₀]⟩

/-- Generator of a rule with one premise: the derivation of the premise, then one line. -/
@[blueprint "uni:gen-rule-one"
  (statement := /-- The generator of an instance $r$ of a rule with one premise, applied to a
    list of lines $\pi$, is $\pi$ followed by the conclusion of $r$. -/)]
def genRule₁ (r : Rule V) (π : Derivation V) : Derivation V := π ++ [r.conclusion]

/-- A rule with one premise applied to a realized premise (`PTK.Derives.of_rule₁`). -/
theorem Realizes.of_rule₁ (r : Rule V) {P : Sequent V} (hr : r.premises = [P])
    (h : Realizes π hyps d s P) :
    Realizes (genRule₁ r π) hyps (max d r.conclusion.depth) (s + r.conclusion.size)
      r.conclusion := by
  obtain ⟨hπ, hl, hd, hs⟩ := h
  refine ⟨hπ.concat_rule r ?_, by simp [genRule₁], ?_, ?_⟩
  · intro Q hQ
    rw [hr, List.mem_singleton] at hQ
    rw [hQ]
    exact List.mem_of_getLast? hl
  · rw [genRule₁, Derivation.depth_concat]
    exact max_le_max hd le_rfl
  · rw [genRule₁, Derivation.size_concat]
    exact Nat.add_le_add_right hs _

/-- Generator of a rule with two premises: the two derivations, then one line. -/
@[blueprint "uni:gen-rule-two"
  (statement := /-- The generator of an instance $r$ of a rule with two premises, applied to
    lists of lines $\pi_1,\pi_2$, is $\pi_1$, then $\pi_2$, then the conclusion of $r$. -/)]
def genRule₂ (r : Rule V) (π₁ π₂ : Derivation V) : Derivation V := π₁ ++ π₂ ++ [r.conclusion]

/-- A rule with two premises applied to realized premises (`PTK.Derives.of_rule₂`). -/
theorem Realizes.of_rule₂ (r : Rule V) {P₁ P₂ : Sequent V} (hr : r.premises = [P₁, P₂])
    (h₁ : Realizes π₁ hyps d s₁ P₁) (h₂ : Realizes π₂ hyps d s₂ P₂) :
    Realizes (genRule₂ r π₁ π₂) hyps (max d r.conclusion.depth) (s₁ + s₂ + r.conclusion.size)
      r.conclusion := by
  obtain ⟨hπ₁, hl₁, hd₁, hs₁⟩ := h₁
  obtain ⟨hπ₂, hl₂, hd₂, hs₂⟩ := h₂
  refine ⟨(hπ₁.append hπ₂).concat_rule r ?_, by simp [genRule₂], ?_, ?_⟩
  · intro Q hQ
    rw [hr, List.mem_cons, List.mem_singleton] at hQ
    rcases hQ with hQ | hQ
    · rw [hQ]
      exact List.mem_append_left _ (List.mem_of_getLast? hl₁)
    · rw [hQ]
      exact List.mem_append_right _ (List.mem_of_getLast? hl₂)
  · rw [genRule₂, Derivation.depth_concat, Derivation.depth_append]
    exact max_le_max (max_le hd₁ hd₂) le_rfl
  · rw [genRule₂, Derivation.size_concat, Derivation.size_append]
    exact Nat.add_le_add_right (Nat.add_le_add hs₁ hs₂) _

/-! ### Chaining -/

/-- Lemma chaining (`PTK.Derives.chain`): the generator is the concatenation. -/
@[blueprint "uni:realizes-chain"
  (statement := /-- If $\pi_1$ realizes $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}S_1$ and $\pi_2$
    realizes $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H\cup\{S_1\}}S_2$, then the concatenation
    $\pi_1\pi_2$ realizes $\mathsf{PTK}[d,s_1+s_2]\vdash_{\mathcal H}S_2$. -/)]
theorem Realizes.chain (h₁ : Realizes π₁ hyps d s₁ S₁)
    (h₂ : Realizes π₂ (insert S₁ hyps) d s₂ S₂) : Realizes (π₁ ++ π₂) hyps d (s₁ + s₂) S₂ := by
  obtain ⟨hπ₁, hl₁, hd₁, hs₁⟩ := h₁
  obtain ⟨hπ₂, hl₂, hd₂, hs₂⟩ := h₂
  refine ⟨hπ₁.append_of_forall_mem hπ₂ ?_,
    Derivation.getLast?_append_of_getLast? π₁ hl₂, ?_, ?_⟩
  · rintro H (rfl | hH)
    · exact Or.inr (List.mem_of_getLast? hl₁)
    · exact Or.inl hH
  · rw [Derivation.depth_append]
    exact max_le hd₁ hd₂
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs₁ hs₂

/-! ### Simultaneous derivations -/

/-- The empty derivation realizes the empty list of sequents. -/
theorem realizesAll_nil : RealizesAll ([] : Derivation V) hyps d 0 [] :=
  ⟨isDerivation_nil, by simp, by simp, by simp⟩

/-- Monotonicity in the depth bound, the size bound and the hypotheses (same realizer). -/
theorem RealizesAll.mono (h : RealizesAll π hyps d s Ps) (hd : d ≤ d') (hs : s ≤ s')
    (hsub : hyps ⊆ hyps') : RealizesAll π hyps' d' s' Ps :=
  ⟨h.1.mono hsub, h.2.1, h.2.2.1.trans hd, h.2.2.2.trans hs⟩

/-- Monotonicity in the bounds (same realizer). -/
theorem RealizesAll.mono_bounds (h : RealizesAll π hyps d s Ps) (hd : d ≤ d') (hs : s ≤ s') :
    RealizesAll π hyps d' s' Ps :=
  h.mono hd hs Set.Subset.rfl

/-- A sublist of the realized sequents is realized by the same derivation. -/
theorem RealizesAll.of_subset (h : RealizesAll π hyps d s Ps) (hsub : Qs ⊆ Ps) :
    RealizesAll π hyps d s Qs :=
  ⟨h.1, fun Q hQ => h.2.1 Q (hsub hQ), h.2.2.1, h.2.2.2⟩

/-- A realizer of one sequent realizes the one-element list. -/
theorem Realizes.realizesAll (h : Realizes π hyps d s S) : RealizesAll π hyps d s [S] :=
  ⟨h.1, fun P hP => by rw [List.mem_singleton.1 hP]; exact h.mem, h.2.2.1, h.2.2.2⟩

/-- Two simultaneous derivations are concatenated. -/
theorem RealizesAll.append (h₁ : RealizesAll π₁ hyps d s₁ Ps)
    (h₂ : RealizesAll π₂ hyps d s₂ Qs) : RealizesAll (π₁ ++ π₂) hyps d (s₁ + s₂) (Ps ++ Qs) := by
  obtain ⟨hπ₁, hm₁, hd₁, hs₁⟩ := h₁
  obtain ⟨hπ₂, hm₂, hd₂, hs₂⟩ := h₂
  refine ⟨hπ₁.append hπ₂, ?_, ?_, ?_⟩
  · intro Q hQ
    rcases List.mem_append.1 hQ with hQ | hQ
    · exact List.mem_append_left _ (hm₁ Q hQ)
    · exact List.mem_append_right _ (hm₂ Q hQ)
  · rw [Derivation.depth_append]
    exact max_le hd₁ hd₂
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs₁ hs₂

/-- Chaining of simultaneous derivations: the sequents realized by `π₁` may be used as
hypotheses by `π₂`. The generator is the concatenation. -/
@[blueprint "uni:realizes-all-chain"
  (statement := /-- If $\pi_1$ realizes $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}L$ and $\pi_2$
    realizes $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H\cup L}L'$, then the concatenation
    $\pi_1\pi_2$ realizes $\mathsf{PTK}[d,s_1+s_2]\vdash_{\mathcal H}L'$. -/)]
theorem RealizesAll.chain (h₁ : RealizesAll π₁ hyps d s₁ Ps)
    (h₂ : RealizesAll π₂ (hyps ∪ {P | P ∈ Ps}) d s₂ Qs) :
    RealizesAll (π₁ ++ π₂) hyps d (s₁ + s₂) Qs := by
  obtain ⟨hπ₁, hm₁, hd₁, hs₁⟩ := h₁
  obtain ⟨hπ₂, hm₂, hd₂, hs₂⟩ := h₂
  refine ⟨hπ₁.append_of_forall_mem hπ₂ ?_, fun Q hQ => List.mem_append_right _ (hm₂ Q hQ),
    ?_, ?_⟩
  · rintro H (hH | hH)
    · exact Or.inl hH
    · exact Or.inr (hm₁ H hH)
  · rw [Derivation.depth_append]
    exact max_le hd₁ hd₂
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs₁ hs₂

/-- Chaining of one derivation after a simultaneous derivation (the realizer form of
`PTK.Derives.chain_list`). The generator is the concatenation. -/
theorem Realizes.chain_all (h₁ : RealizesAll π₁ hyps d s₁ Ps)
    (h₂ : Realizes π₂ (hyps ∪ {P | P ∈ Ps}) d s₂ S) : Realizes (π₁ ++ π₂) hyps d (s₁ + s₂) S := by
  obtain ⟨hπ, -, hd, hs⟩ := h₁.chain h₂.realizesAll
  exact ⟨hπ, Derivation.getLast?_append_of_getLast? π₁ h₂.2.1, hd, hs⟩

/-- A family of derivations, given by a function `σ` on a list of indices, is concatenated to
one simultaneous derivation (the realizer form of `PTK.exists_isDerivation_of_forall_derives`).
The generator is `l.flatMap σ`. -/
@[blueprint "uni:realizes-all-flatmap"
  (statement := /-- Let $l$ be a finite list of indices, $f$ a map from indices to sequents and
    $\sigma$ a map from indices to lists of lines such that $\sigma(i)$ realizes
    $\mathsf{PTK}[d,t_i]\vdash_{\mathcal H}f(i)$ for every $i\in l$. Then the concatenation of
    the $\sigma(i)$, $i\in l$, realizes
    $\mathsf{PTK}[d,\sum_{i\in l}t_i]\vdash_{\mathcal H}(f(i))_{i\in l}$. -/)]
theorem realizesAll_flatMap {ι : Type*} (l : List ι) {f : ι → Sequent V} {σ : ι → Derivation V}
    {t : ι → ℕ} (h : ∀ i ∈ l, Realizes (σ i) hyps d (t i) (f i)) :
    RealizesAll (l.flatMap σ) hyps d (l.map t).sum (l.map f) := by
  induction l with
  | nil => exact ⟨isDerivation_nil, by simp, by simp, by simp⟩
  | cons i l ih =>
    have h₁ := (h i (by simp)).realizesAll
    have h₂ := ih fun j hj => h j (by simp [hj])
    simpa using h₁.append h₂

/-- The same with one size bound `t` for all members: size at most `l.length * t`. -/
theorem realizesAll_flatMap_const {ι : Type*} (l : List ι) {f : ι → Sequent V}
    {σ : ι → Derivation V} {t : ℕ} (h : ∀ i ∈ l, Realizes (σ i) hyps d t (f i)) :
    RealizesAll (l.flatMap σ) hyps d (l.length * t) (l.map f) := by
  have := realizesAll_flatMap l (t := fun _ => t) h
  rwa [List.map_const', List.sum_replicate, smul_eq_mul] at this

/-! ### Taking one sequent out of a simultaneous derivation -/

/-- Generator that repeats a line `P` as the last line. -/
@[blueprint "uni:gen-restate"
  (statement := /-- The generator that repeats a sequent $P$ at the end of a list of lines
    $\pi$: the list $\pi$ followed by $P$. If $P$ is a line of $\pi$, the new line follows by
    the structural rule with equal premise and conclusion. -/)]
def genRestate (P : Sequent V) (π : Derivation V) : Derivation V := π ++ [P]

/-- A line of a simultaneous derivation, repeated as the last line: no search, the size bound
grows by the size of the line. -/
theorem RealizesAll.realizes_restate (h : RealizesAll π hyps d s Ps) (hP : P ∈ Ps) :
    Realizes (genRestate P π) hyps d (s + P.size) P := by
  obtain ⟨hπ, hm, hd, hs⟩ := h
  have hr := hπ.concat_rule (.struct P.ante P.succ P.ante P.succ (List.Subset.refl _)
    (List.Subset.refl _)) (by simpa [Rule.premises] using hm P hP)
  refine ⟨hr, by simp [genRestate], ?_, ?_⟩
  · rw [genRestate, Derivation.depth_concat]
    exact max_le hd ((Derivation.depth_le_of_mem (hm P hP)).trans hd)
  · rw [genRestate, Derivation.size_concat]
    exact Nat.add_le_add_right hs _

/-- The lines of `π` up to and including the first occurrence of `P` (all of `π` if `P` does
not occur). -/
@[blueprint "uni:derivation-upto"
  (statement := /-- For a sequent $P$ and a list of lines $\pi$, the list $\pi{\restriction}P$
    consists of the lines of $\pi$ up to and including the first occurrence of $P$ (all of
    $\pi$ if $P$ does not occur). -/)]
def Derivation.upTo [DecidableEq (Sequent V)] (P : Sequent V) : Derivation V → Derivation V
  | [] => []
  | S :: π => if S = P then [S] else S :: Derivation.upTo P π

theorem Derivation.upTo_spec [DecidableEq (Sequent V)] {P : Sequent V} {π : Derivation V}
    (h : P ∈ π) :
    (∃ post, π = Derivation.upTo P π ++ post) ∧ (Derivation.upTo P π).getLast? = some P := by
  induction π with
  | nil => simp at h
  | cons S π ih =>
    by_cases hS : S = P
    · exact ⟨⟨π, by simp [Derivation.upTo, hS]⟩, by simp [Derivation.upTo, hS]⟩
    · have hP : P ∈ π := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hS
        · exact h
      obtain ⟨⟨post, hpost⟩, hl⟩ := ih hP
      refine ⟨⟨post, ?_⟩, ?_⟩
      · simp only [Derivation.upTo, hS, ite_false, List.cons_append]
        rw [← hpost]
      · simp only [Derivation.upTo, hS, ite_false]
        rw [List.getLast?_cons, hl]
        rfl

/-- A line of a simultaneous derivation, by truncation after its first occurrence: the same
bounds (the realizer form of `PTK.DerivesAll.derives`). -/
@[blueprint "uni:realizes-upto"
  (statement := /-- If $\pi$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ and $P\in L$, then
    $\pi{\restriction}P$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}P$. -/)]
theorem RealizesAll.realizes_upTo [DecidableEq (Sequent V)] (h : RealizesAll π hyps d s Ps)
    (hP : P ∈ Ps) : Realizes (Derivation.upTo P π) hyps d s P := by
  obtain ⟨hπ, hm, hd, hs⟩ := h
  obtain ⟨⟨post, hpost⟩, hl⟩ := Derivation.upTo_spec (hm P hP)
  rw [hpost] at hπ hd hs
  refine ⟨hπ.of_append_left, hl, ?_, ?_⟩
  · rw [Derivation.depth_append] at hd
    exact (le_max_left _ _).trans hd
  · rw [Derivation.size_append] at hs
    exact (Nat.le_add_right _ _).trans hs

end PTK

end TC0SubExp
