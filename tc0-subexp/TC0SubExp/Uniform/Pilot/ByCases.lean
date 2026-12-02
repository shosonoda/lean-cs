import TC0SubExp.Uniform.Pilot.LawCalc2
import TC0SubExp.Uniform.Pilot.LawToolsCert
import TC0SubExp.Uniform.Tactic.BitSeqCert

/-!
# The deduction theorem and the case distinctions as generators (stage U3, part B)

The deduction theorem `PTK.Derives.addCtx` (`Proof/Branch.lean`) and the seven case
distinctions of `ArithImpl/LawCalc.lean` with their derivations named, and
`DerivesEach.of_subset`.

* **The deduction theorem without the rules.** The proof of the library asks of every line
  whether it is a hypothesis or the conclusion of a rule; a generator sees a bare list of lines.
  `addCtxGen` replaces a line `T` by the derivation `ρ` of the discharged hypothesis `D` with the
  context if `T = D`; by `T` and `T` with the context (structural rule) if `T` is a kept
  hypothesis or initial; by `T` with the context (the rule of `T` with the context) otherwise.
  The tests are an equality test on sequents, membership in the **list** `hs` of the kept
  hypotheses, and `Sequent.isInitial` (sound, and complete for the five rules without
  premises: `ax`, `top`, `bot`, and `andR`, `orL` for the empty list).
* **The list of the kept hypotheses is found by instance search** (`ListHyps hyps hs`, with
  `hs` an `outParam`), from `{P | P ∈ hs}`, `insert`, `∪`, `∅`, also through a local definition
  `let K₀ := …`. The call sites of the package port by renaming (`DerivesEach.by_cases_hyp_le`
  to `RealizesEach.by_cases_hyp_le`, …).
* **Case distinctions**: `Realizes.by_cases_hyp`, `RealizesEach.by_cases_hyp`,
  `RealizesEach.by_cases_hyp_le`, `Realizes.by_cases_list`, `RealizesEach.by_cases_list`,
  `RealizesEach.by_cases_range`, `RealizesEach.by_cases_range₂`, with the general forms
  `Realizes.by_cases_idx`, `RealizesEach.by_cases_idx` for a family of cases indexed by a list.
  The sequent of a case distinction is the last line of the derivation of a case (`lastLine`);
  a list of sequents is handled position by position (`List.drop`, `List.headD`).
* **`RealizesEach.of_subset`**: the realizer of each sequent is selected by an equality test
  (`lookupGen`, by `Derivation.upTo`), not by a proof of membership.
* **Certificates** in the model of the context (`PolyTimeLawModel`), relative to the class
  `PolyTimeSeqPrims` of the three primitives on sequents that the interface lacks (the two
  sides of a sequent and `Sequent.isInitial`); the equality and membership tests are derived
  from the field `upTo`. `cutSuccList.gen` (`LawCalc2.lean`) is certified through its closed
  form.

The generators need `[DecidableEq (Sequent V)]`. A pack for every type of variables either takes
this instance as an argument, or opens the scope `PTK.ClassicalSeq` (a noncomputable instance
by choice) in a `noncomputable section`; both were tested (notes, Section 3).
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace Sequent

variable {V : Type u}

/-! ### Initial sequents -/

/-- The sequent is `A ⟹ A` (the conclusion of the rule `ax`). -/
def isAx [DecidableEq (Sequent V)] : Sequent V → Bool
  | ⟨[A], [B]⟩ => decide ((⟨[A], [B]⟩ : Sequent V) = ⟨[A], [A]⟩)
  | _ => false

/-- The sequent is `⟹ thr 0 As` (the conclusion of the rule `top`). -/
def isTop : Sequent V → Bool
  | ⟨[], [.thr 0 _]⟩ => true
  | _ => false

/-- The sequent is `thr j As ⟹` with `As` shorter than `j` (the conclusion of the rule
`bot`). -/
def isBot : Sequent V → Bool
  | ⟨[.thr j As], []⟩ => decide (As.length < j)
  | _ => false

/-- The succedent starts with `thr 0 []` (the conclusion of the rule `andR` for the empty
conjunction, which has no premises). -/
def isAndRNil : Sequent V → Bool
  | ⟨_, .thr 0 [] :: _⟩ => true
  | _ => false

/-- The antecedent starts with `thr 1 []` (the conclusion of the rule `orL` for the empty
disjunction, which has no premises). -/
def isOrLNil : Sequent V → Bool
  | ⟨.thr 1 [] :: _, _⟩ => true
  | _ => false

/-- The sequent is the conclusion of a rule of PTK without premises: the three initial
sequents and the rules `andR`, `orL` for the empty list. -/
@[blueprint "uni:sequent-is-initial"
  (statement := /-- A sequent is \emph{initial} if it is the conclusion of a rule of PTK
    without premises: $A\Rightarrow A$, $\Rightarrow T_{0}(\mathbf A)$,
    $T_{j}(\mathbf A)\Rightarrow$ with $|\mathbf A|<j$, or a sequent
    $\Gamma\Rightarrow T_{0}(),\Delta$ or $T_{1}(),\Gamma\Rightarrow\Delta$ (the rules for
    the empty conjunction on the right and the empty disjunction on the left). The test is a
    Boolean function of the sequent given an equality test on sequents. -/)]
def isInitial [DecidableEq (Sequent V)] (S : Sequent V) : Bool :=
  S.isAx || S.isTop || S.isBot || S.isAndRNil || S.isOrLNil

end Sequent

namespace PTK

variable {V : Type u}

/-! ### Initial sequents -/

/-- The test `Sequent.isInitial` is sound: an initial sequent is the conclusion of a rule
without premises. -/
theorem exists_rule_of_isInitial [DecidableEq (Sequent V)] {T : Sequent V}
    (h : T.isInitial = true) : ∃ r : Rule V, r.premises = [] ∧ r.conclusion = T := by
  simp only [Sequent.isInitial, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold Sequent.isAx at h
    split at h
    · rename_i A B
      have e : (⟨[A], [B]⟩ : Sequent V) = ⟨[A], [A]⟩ := by simpa using h
      exact ⟨.ax A, rfl, e.symm⟩
    · exact absurd h Bool.false_ne_true
  · unfold Sequent.isTop at h
    split at h
    · rename_i As
      exact ⟨.top As, rfl, rfl⟩
    · exact absurd h Bool.false_ne_true
  · unfold Sequent.isBot at h
    split at h
    · rename_i j As
      exact ⟨.bot j As (by simpa using h), rfl, rfl⟩
    · exact absurd h Bool.false_ne_true
  · unfold Sequent.isAndRNil at h
    split at h
    · rename_i Γ Δ
      exact ⟨.andR [] Γ Δ, rfl, rfl⟩
    · exact absurd h Bool.false_ne_true
  · unfold Sequent.isOrLNil at h
    split at h
    · rename_i Γ Δ
      exact ⟨.orL [] Γ Δ, rfl, rfl⟩
    · exact absurd h Bool.false_ne_true

/-- The test `Sequent.isInitial` is complete: the conclusion of a rule without premises is
initial. -/
theorem Rule.isInitial_conclusion [DecidableEq (Sequent V)] (r : Rule V) (hr : r.premises = []) :
    r.conclusion.isInitial = true := by
  cases r with
  | ax A => simp [Rule.conclusion, Sequent.isInitial, Sequent.isAx]
  | top As => simp [Rule.conclusion, Sequent.isInitial, Sequent.isTop]
  | bot j As h => simp [Rule.conclusion, Sequent.isInitial, Sequent.isBot, h]
  | andR As Γ Δ =>
    simp only [Rule.premises, List.map_eq_nil_iff] at hr
    subst hr
    simp [Rule.conclusion, Sequent.isInitial, Sequent.isAndRNil]
  | orL As Γ Δ =>
    simp only [Rule.premises, List.map_eq_nil_iff] at hr
    subst hr
    simp [Rule.conclusion, Sequent.isInitial, Sequent.isOrLNil]
  | _ => simp [Rule.premises] at hr

/-! ### Decidable equality of sequents in the packs -/

namespace ClassicalSeq

/-- Decidable equality of sequents by choice, for packs whose generators must be functions of
the data for every type of variables `V` without an instance argument (option (i)): opt-in by
`open scoped PTK.ClassicalSeq`, with low priority, so that an instance derived from a decidable
equality of `V` is used when there is one. All instances of `Decidable p` are equal
(`Subsingleton`), so the choice does not change the value of a generator; it makes the generator
noncomputable. -/
noncomputable scoped instance (priority := low) decEqSequent : DecidableEq (Sequent V) :=
  Classical.decEq _

end ClassicalSeq

/-! ### Hypothesis sets given by lists -/

/-- The set of hypotheses `hyps` is the set of the members of the list `hs`. The list is an
output: it is found by instance search from the form of the set. -/
@[blueprint "uni:list-hyps"
  (statement := /-- A set $\mathcal H$ of sequents is \emph{given by} a list $h$ if its members
    are the members of $h$. The list is found from the form of the set: $\{P\mid P\in h\}$ is
    given by $h$; if $\mathcal H$ is given by $h$ and $\mathcal H'$ by $h'$, then
    $\mathcal H\cup\{H\}$ is given by $(H)h$ and $\mathcal H\cup\mathcal H'$ by $hh'$; the
    empty set by the empty list. -/)]
class ListHyps (hyps : Set (Sequent V)) (hs : outParam (List (Sequent V))) : Prop where
  /-- The set and the list have the same members. -/
  mem_iff : ∀ P, P ∈ hyps ↔ P ∈ hs

/-- The set of the members of a list is given by the list. -/
instance ListHyps.setOf (hs : List (Sequent V)) : ListHyps {P | P ∈ hs} hs :=
  ⟨fun _ => Iff.rfl⟩

/-- One more hypothesis: one more member in front. -/
instance ListHyps.insert (H : Sequent V) (hyps : Set (Sequent V)) (hs : List (Sequent V))
    [h : ListHyps hyps hs] : ListHyps (insert H hyps) (H :: hs) :=
  ⟨fun P => by rw [Set.mem_insert_iff, h.mem_iff, List.mem_cons]⟩

/-- A union: the concatenation. -/
instance ListHyps.union (hyps hyps' : Set (Sequent V)) (hs hs' : List (Sequent V))
    [h : ListHyps hyps hs] [h' : ListHyps hyps' hs'] : ListHyps (hyps ∪ hyps') (hs ++ hs') :=
  ⟨fun P => by rw [Set.mem_union, h.mem_iff, h'.mem_iff, List.mem_append]⟩

/-- No hypothesis: the empty list. -/
instance ListHyps.empty : ListHyps (∅ : Set (Sequent V)) [] :=
  ⟨fun P => by simp⟩

/-! ### The deduction theorem -/

section AddCtx

variable [DecidableEq (Sequent V)]

/-- One line `T` of a derivation, with the context `(Γ₀, Δ₀)` added: the derivation `ρ` of
`D` with the context if `T` is the discharged hypothesis `D`; the line `T` and the structural
rule if `T` is a kept hypothesis (a member of `hs`) or an initial sequent; the rule of `T` with
the context otherwise. -/
def addCtxLine (Γ₀ Δ₀ : List (Formula V)) (D : Sequent V) (ρ : Derivation V)
    (hs : List (Sequent V)) (T : Sequent V) : Derivation V :=
  if T = D then ρ
  else if T ∈ hs ∨ T.isInitial = true then [T, T.addCtx Γ₀ Δ₀]
  else [T.addCtx Γ₀ Δ₀]

/-- The generator of the deduction theorem: every line replaced by `addCtxLine`. -/
@[blueprint "uni:addctx-gen"
  (statement := /-- The \emph{generator of the deduction theorem} for the context
    $(\Gamma_0,\Delta_0)$, a discharged hypothesis $D$ with a list of lines $\rho$, and a list
    $h$ of kept hypotheses, applied to a list of lines $\pi$: every line $T$ of $\pi$ is
    replaced by $\rho$ if $T=D$; by $T,T[\Gamma_0,\Delta_0]$ if $T\in h$ or $T$ is initial;
    and by $T[\Gamma_0,\Delta_0]$ otherwise. -/)]
def addCtxGen (Γ₀ Δ₀ : List (Formula V)) (D : Sequent V) (ρ : Derivation V)
    (hs : List (Sequent V)) (π : Derivation V) : Derivation V :=
  π.flatMap (addCtxLine Γ₀ Δ₀ D ρ hs)

variable {hyps hyps' : Set (Sequent V)} {Γ₀ Δ₀ : List (Formula V)} {D : Sequent V}
  {ρ : Derivation V} {hs : List (Sequent V)} {d t : ℕ}

/-- One line of the generator of the deduction theorem (`PTK.exists_addCtx_extension`, with
the case distinction made by the tests of `addCtxLine`). -/
theorem addCtxLine_spec (hH : ∀ T ∈ hyps', T = D ∨ T ∈ hs) (hhs : ∀ T ∈ hs, T ∈ hyps)
    (hρ : Realizes ρ hyps d t (D.addCtx Γ₀ Δ₀)) (hΓ₀ : depthList Γ₀ ≤ d)
    (hΔ₀ : depthList Δ₀ ≤ d) {π π' : Derivation V} {T : Sequent V}
    (hT : T ∈ hyps' ∨ Step π T) (hTd : T.depth ≤ d) (hπ' : IsDerivation hyps π')
    (hmem : ∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ π') :
    IsDerivation hyps (π' ++ addCtxLine Γ₀ Δ₀ D ρ hs T) ∧
      T.addCtx Γ₀ Δ₀ ∈ addCtxLine Γ₀ Δ₀ D ρ hs T ∧
      Derivation.depth (addCtxLine Γ₀ Δ₀ D ρ hs T) ≤ d ∧
      Derivation.size (addCtxLine Γ₀ Δ₀ D ρ hs T) ≤
        T.size * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)) := by
  have hTd' := Sequent.depth_addCtx_le hTd hΓ₀ hΔ₀
  have hsz := Sequent.size_addCtx Γ₀ Δ₀ T
  obtain ⟨k1, k2, k3⟩ := addCtx_size_le t (sizeList Γ₀ + sizeList Δ₀) T.size_pos
  unfold addCtxLine
  split_ifs with h1 h2
  · /- The discharged hypothesis: the given derivation. -/
    subst h1
    obtain ⟨hρ₁, hl, hdρ, hsρ⟩ := hρ
    exact ⟨hπ'.append hρ₁, List.mem_of_getLast? hl, hdρ, hsρ.trans k2⟩
  · /- A kept hypothesis or an initial sequent: the line, then the structural rule. -/
    refine ⟨?_, by simp, Derivation.depth_pair_le hTd hTd', ?_⟩
    · have hT₀ : IsDerivation hyps (π' ++ [T]) := by
        rcases h2 with h2 | h2
        · exact hπ'.concat_hyp (hhs T h2)
        · obtain ⟨r, hr, rfl⟩ := exists_rule_of_isInitial h2
          exact hπ'.concat_rule r (by simp [hr])
      simpa using hT₀.concat_addCtx Γ₀ Δ₀ (T := T) (by simp)
    · rw [Derivation.size_pair, hsz]
      exact k1
  · /- Otherwise the line follows by a rule with premises: the rule with the context. -/
    have hstep : Step π T := by
      rcases hT with hT | hT
      · rcases hH T hT with h | h
        · exact absurd h h1
        · exact absurd (Or.inl h) h2
      · exact hT
    obtain ⟨r, rfl, hr⟩ := hstep
    have hne : r.premises ≠ [] := fun h => h2 (Or.inr (Rule.isInitial_conclusion r h))
    refine ⟨addCtx_extend_rule Γ₀ Δ₀ hπ' hmem r hr hne, by simp,
      Derivation.depth_singleton_le hTd', ?_⟩
    rw [Derivation.size_singleton, hsz]
    exact k3

/-- The generator of the deduction theorem produces a derivation that contains every line with
the context (`PTK.exists_isDerivation_addCtx`). -/
theorem addCtxGen_spec (hH : ∀ T ∈ hyps', T = D ∨ T ∈ hs) (hhs : ∀ T ∈ hs, T ∈ hyps)
    (hρ : Realizes ρ hyps d t (D.addCtx Γ₀ Δ₀)) (hΓ₀ : depthList Γ₀ ≤ d)
    (hΔ₀ : depthList Δ₀ ≤ d) (π : Derivation V) (hπ : IsDerivation hyps' π)
    (hd : Derivation.depth π ≤ d) :
    IsDerivation hyps (addCtxGen Γ₀ Δ₀ D ρ hs π) ∧
      (∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ addCtxGen Γ₀ Δ₀ D ρ hs π) ∧
      Derivation.depth (addCtxGen Γ₀ Δ₀ D ρ hs π) ≤ d ∧
      Derivation.size (addCtxGen Γ₀ Δ₀ D ρ hs π) ≤
        Derivation.size π * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)) := by
  induction π using List.reverseRecOn with
  | nil => exact ⟨isDerivation_nil, by simp, by simp [addCtxGen], by simp [addCtxGen]⟩
  | append_singleton π T ih =>
    obtain ⟨hπ₀, hT⟩ := isDerivation_concat_iff.1 hπ
    rw [Derivation.depth_concat] at hd
    obtain ⟨h1, h2, h3, h4⟩ := ih hπ₀ ((le_max_left _ _).trans hd)
    obtain ⟨k1, k2, k3, k4⟩ :=
      addCtxLine_spec hH hhs hρ hΓ₀ hΔ₀ hT ((le_max_right _ _).trans hd) h1 h2
    have e : addCtxGen Γ₀ Δ₀ D ρ hs (π ++ [T]) =
        addCtxGen Γ₀ Δ₀ D ρ hs π ++ addCtxLine Γ₀ Δ₀ D ρ hs T := by
      simp [addCtxGen]
    rw [e]
    refine ⟨k1, ?_, ?_, ?_⟩
    · intro P hP
      rcases List.mem_append.1 hP with hP | hP
      · exact List.mem_append_left _ (h2 P hP)
      · rw [List.mem_singleton.1 hP]
        exact List.mem_append_right _ k2
    · rw [Derivation.depth_append]
      exact max_le h3 k3
    · rw [Derivation.size_append, Derivation.size_concat, Nat.add_mul]
      exact Nat.add_le_add h4 k4

/-- The last line of the generator of the deduction theorem is the last line of the given
derivation with the context. -/
theorem addCtxGen_getLast? (hρ : (ρ.getLast?) = some (D.addCtx Γ₀ Δ₀)) {π : Derivation V}
    {S : Sequent V} (h : π.getLast? = some S) :
    (addCtxGen Γ₀ Δ₀ D ρ hs π).getLast? = some (S.addCtx Γ₀ Δ₀) := by
  obtain ⟨π₀, rfl⟩ : ∃ π₀, π = π₀ ++ [S] := by
    rcases List.eq_nil_or_concat' π with rfl | ⟨π₀, S', rfl⟩
    · simp at h
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at h
      exact ⟨π₀, by rw [h]⟩
  have e : addCtxGen Γ₀ Δ₀ D ρ hs (π₀ ++ [S]) =
      addCtxGen Γ₀ Δ₀ D ρ hs π₀ ++ addCtxLine Γ₀ Δ₀ D ρ hs S := by
    simp [addCtxGen]
  rw [e]
  apply Derivation.getLast?_append_of_getLast?
  unfold addCtxLine
  split_ifs with h1
  · subst h1
    exact hρ
  · rfl
  · rfl

/-- **The deduction theorem as a generator** (`PTK.Derives.addCtx` for one discharged
hypothesis `D` and the kept hypotheses given by a list `hs`): every line of `π` gets the
context; the line `D` is replaced by the derivation `ρ` of `D` with the context. -/
@[blueprint "uni:realizes-addctx"
  (statement := /-- Let $\mathcal H$ be the set of the members of a list $h$, let
    $\Gamma_0,\Delta_0$ be lists of formulas of depth $\le d$, let $\rho$ realize
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}D[\Gamma_0,\Delta_0]$ and let $\pi$ realize
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H\cup\{D\}}S$. Then the list obtained from $\pi$ by
    replacing every line $T$ by $\rho$ if $T=D$, by $T,T[\Gamma_0,\Delta_0]$ if $T\in h$ or
    $T$ is initial, and by $T[\Gamma_0,\Delta_0]$ otherwise, realizes
    $\mathsf{PTK}[d,s\,(t+2+|\Gamma_0|+|\Delta_0|)]\vdash_{\mathcal H}S[\Gamma_0,\Delta_0]$.
    The generator needs an equality test on sequents and no information on the rules. -/)]
theorem Realizes.addCtx [h₀ : ListHyps hyps hs] (Γ₀ Δ₀ : List (Formula V)) {S : Sequent V}
    {π : Derivation V} {s : ℕ} (hρ : Realizes ρ hyps d t (D.addCtx Γ₀ Δ₀))
    (hΓ₀ : depthList Γ₀ ≤ d) (hΔ₀ : depthList Δ₀ ≤ d) (h : Realizes π (insert D hyps) d s S) :
    Realizes (addCtxGen Γ₀ Δ₀ D ρ hs π) hyps d (s * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)))
      (S.addCtx Γ₀ Δ₀) := by
  obtain ⟨hπ, hl, hdπ, hsπ⟩ := h
  obtain ⟨h1, -, h3, h4⟩ := addCtxGen_spec (hyps' := insert D hyps)
    (fun T hT => by
      rcases hT with hT | hT
      · exact Or.inl hT
      · exact Or.inr ((h₀.mem_iff T).1 hT))
    (fun T hT => (h₀.mem_iff T).2 hT) hρ hΓ₀ hΔ₀ π hπ hdπ
  exact ⟨h1, addCtxGen_getLast? hρ.2.1 hl, h3, h4.trans (Nat.mul_le_mul_right _ hsπ)⟩

end AddCtx

/-! ### Positions of aligned lists -/

/-- The realizer at a position of an aligned list. -/
theorem RealizesEach.realizes_get {hyps : Set (Sequent V)} {πs : List (Derivation V)}
    {Ps : List (Sequent V)} {d s : ℕ}
    (h : RealizesEach πs hyps d s Ps) {k : ℕ} (hk : k < Ps.length) :
    Realizes ((πs.drop k).headD []) hyps d s Ps[k] := by
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 h
  rw [List.drop_eq_getElem_cons (hl ▸ hk), List.headD_cons]
  exact hg k (hl ▸ hk) hk

/-- An aligned list given by its positions. -/
theorem realizesEach_range {hyps : Set (Sequent V)} {Ps : List (Sequent V)} {d s : ℕ}
    {f : ℕ → Derivation V}
    (h : ∀ k (hk : k < Ps.length), Realizes (f k) hyps d s Ps[k]) :
    RealizesEach ((List.range Ps.length).map f) hyps d s Ps :=
  List.forall₂_iff_get.2 ⟨by simp, fun k h₁ h₂ => by simpa using h k h₂⟩

/-! ### Selecting realizers by an equality test (`DerivesEach.of_subset`) -/

section Lookup

variable [DecidableEq (Sequent V)] {hyps : Set (Sequent V)} {πs : List (Derivation V)}
  {Ps Qs : List (Sequent V)} {d s : ℕ}

/-- The realizer of `Q` in a list `πs` aligned with `Ps`: the member at the position of the
first occurrence of `Q` in `Ps`, found by `Derivation.upTo` (an equality test on sequents). -/
@[blueprint "uni:lookup-gen"
  (statement := /-- For a list of sequents $L$, a list of lists of lines $(\pi_1,\dots,\pi_k)$
    and a sequent $Q$, the \emph{realizer of $Q$} is $\pi_j$ for the least position $j$ with
    $L_j=Q$, found by an equality test on sequents (the empty list if there is none). -/)]
def lookupGen (Ps : List (Sequent V)) (πs : List (Derivation V)) (Q : Sequent V) :
    Derivation V :=
  (πs.drop ((Derivation.upTo Q Ps).length - 1)).headD []

/-- The realizer of a member of the list of sequents realizes it. -/
theorem RealizesEach.realizes_lookup (h : RealizesEach πs hyps d s Ps) {Q : Sequent V}
    (hQ : Q ∈ Ps) : Realizes (lookupGen Ps πs Q) hyps d s Q := by
  obtain ⟨⟨post, hpost⟩, hl⟩ := Derivation.upTo_spec (π := Ps) hQ
  obtain ⟨U, hU⟩ : ∃ U, Derivation.upTo Q Ps = U ++ [Q] := by
    rcases List.eq_nil_or_concat' (Derivation.upTo Q Ps) with e | ⟨U, Q', e⟩
    · rw [e] at hl
      simp at hl
    · rw [e] at hl ⊢
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at hl
      exact ⟨U, by rw [hl]⟩
  rw [hU] at hpost
  have hk : U.length < Ps.length := by
    rw [hpost]
    simp
  have e : Ps[U.length] = Q := by
    simp only [hpost, List.append_assoc, List.singleton_append]
    simp
  have := h.realizes_get hk
  rw [e] at this
  simpa [lookupGen, hU] using this

/-- `PTK.DerivesEach.of_subset`: the realizer of each sequent of `Qs` is selected from `πs` by
an equality test (`lookupGen`). -/
theorem RealizesEach.of_subset (h : RealizesEach πs hyps d s Ps) (hQ : Qs ⊆ Ps) :
    RealizesEach (Qs.map (lookupGen Ps πs)) hyps d s Qs := by
  have := realizesEach_map Qs (f := id) (σ := lookupGen Ps πs) fun Q hQ' =>
    h.realizes_lookup (hQ hQ')
  rwa [List.map_id] at this

end Lookup

/-! ### Case distinction on a formula -/

/-- The last line of a list of lines (the empty sequent for the empty list). -/
def lastLine (π : Derivation V) : Sequent V := π.getLastD ([] ⟹ [])

/-- The last line of a list of lines with a last line `S` is `S`. -/
theorem lastLine_eq {π : Derivation V} {S : Sequent V} (h : π.getLast? = some S) :
    lastLine π = S := by
  simp [lastLine, List.getLastD_eq_getLast?, h]

section ByCasesHyp

variable [DecidableEq (Sequent V)] {hyps : Set (Sequent V)} {hs : List (Sequent V)}
  {π₁ π₂ : Derivation V} {πs₁ πs₂ : List (Derivation V)} {Ps : List (Sequent V)}
  {d s₁ s₂ : ℕ}

/-- The generator of the case distinction on a formula `A` (`PTK.Derives.by_cases_hyp`): the
derivations `π₁` (case `⟹ A`) and `π₂` (case `A ⟹`) with `A` added to every antecedent,
respectively to every succedent (the deduction theorem), weakened, and one cut on `A`. The
sequent is the last line of `π₁`. -/
def byCasesHyp.gen (A : Formula V) (hs : List (Sequent V)) (π₁ π₂ : Derivation V) :
    Derivation V :=
  cut.gen A (lastLine π₁).ante (lastLine π₁).succ
    (weakenLe.gen ((lastLine π₁).ante ++ []) ((lastLine π₁).succ ++ [A]) (lastLine π₁).ante
      (A :: (lastLine π₁).succ)
      (addCtxGen [] [A] ([A] ⟹ []) (rule₀Le.gen ([A] ⟹ [A])) hs π₂))
    (weakenLe.gen ((lastLine π₁).ante ++ [A]) ((lastLine π₁).succ ++ []) (A :: (lastLine π₁).ante)
      (lastLine π₁).succ
      (addCtxGen [A] [] ([] ⟹ [A]) (rule₀Le.gen ([A] ⟹ [A])) hs π₁))

/-- `PTK.Derives.by_cases_hyp`: case distinction on a formula, with the kept hypotheses given
by a list (found by instance search). -/
theorem Realizes.by_cases_hyp [ListHyps hyps hs] (A : Formula V) {S : Sequent V}
    (h₁ : Realizes π₁ (insert ([] ⟹ [A]) hyps) d s₁ S)
    (h₂ : Realizes π₂ (insert ([A] ⟹ []) hyps) d s₂ S) (hA : A.depth ≤ d) :
    Realizes (byCasesHyp.gen A hs π₁ π₂) hyps d
      ((s₁ + s₂) * (3 * A.size + 3) + 5 * (s₁ + A.size)) S := by
  have hS := h₁.size_le
  have hSd := h₁.depth_le
  have hAd : depthList [A] ≤ d := by simpa using hA
  have ax : Realizes (rule₀Le.gen ([A] ⟹ [A])) hyps d (2 * A.size + 1) ([A] ⟹ [A]) :=
    Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
  rw [byCasesHyp.gen, lastLine_eq h₁.2.1]
  obtain ⟨Γ, Δ⟩ := S
  /- Case `A` true: the hypothesis `⟹ A` becomes the initial sequent `A ⟹ A`. -/
  have c₁ := Realizes.addCtx (D := [] ⟹ [A]) [A] [] ax hAd (by simp) h₁
  /- Case `A` false: the hypothesis `A ⟹` becomes `A ⟹ A`. -/
  have c₂ := Realizes.addCtx (D := [A] ⟹ []) [] [A] ax (by simp) hAd h₂
  have w₁ := c₂.weaken_le (Γ' := Γ) (Δ' := A :: Δ) (L := s₁ + A.size) (by simp) (by simp)
    (by seq_arith) (by seq_arith)
  have w₂ := c₁.weaken_le (Γ' := A :: Γ) (Δ' := Δ) (L := s₁ + A.size) (by simp) (by simp)
    (by seq_arith) (by seq_arith)
  refine (w₁.cut w₂).mono_bounds le_rfl ?_
  simp only [sizeList_cons, sizeList_nil, Sequent.size_mk] at hS ⊢
  have e₁ : (s₁ + s₂) * (3 * A.size + 3) = s₁ * (3 * A.size + 3) + s₂ * (3 * A.size + 3) :=
    Nat.add_mul _ _ _
  have e₂ : 2 * A.size + 1 + 2 + (0 + (A.size + 0)) = 3 * A.size + 3 := by omega
  have e₃ : 2 * A.size + 1 + 2 + (A.size + 0 + 0) = 3 * A.size + 3 := by omega
  rw [e₁, e₂, e₃]
  omega

/-- The generator of `DerivesEach.by_cases_hyp`: `byCasesHyp.gen` position by position (the
number of positions is the length of `πs₁`). -/
def byCasesHypEach.gen (A : Formula V) (hs : List (Sequent V)) (πs₁ πs₂ : List (Derivation V)) :
    List (Derivation V) :=
  (List.range πs₁.length).map fun k =>
    byCasesHyp.gen A hs ((πs₁.drop k).headD []) ((πs₂.drop k).headD [])

/-- `PTK.DerivesEach.by_cases_hyp`. -/
theorem RealizesEach.by_cases_hyp [ListHyps hyps hs] (A : Formula V)
    (h₁ : RealizesEach πs₁ (insert ([] ⟹ [A]) hyps) d s₁ Ps)
    (h₂ : RealizesEach πs₂ (insert ([A] ⟹ []) hyps) d s₂ Ps) (hA : A.depth ≤ d) :
    RealizesEach (byCasesHypEach.gen A hs πs₁ πs₂) hyps d
      ((s₁ + s₂) * (3 * A.size + 3) + 5 * (s₁ + A.size)) Ps := by
  rw [byCasesHypEach.gen, h₁.length_eq]
  exact realizesEach_range fun k hk =>
    Realizes.by_cases_hyp A (h₁.realizes_get hk) (h₂.realizes_get hk) hA

/-- `PTK.DerivesEach.by_cases_hyp_le`: a size that does not mention the formula. -/
theorem RealizesEach.by_cases_hyp_le [ListHyps hyps hs] (A : Formula V) {M : ℕ}
    (h₁ : RealizesEach πs₁ (insert ([] ⟹ [A]) hyps) d s₁ Ps)
    (h₂ : RealizesEach πs₂ (insert ([A] ⟹ []) hyps) d s₂ Ps) (hA : A.size ≤ M ∧ A.depth ≤ d) :
    RealizesEach (byCasesHypEach.gen A hs πs₁ πs₂) hyps d
      ((s₁ + s₂) * (3 * M + 3) + 5 * (s₁ + M)) Ps :=
  (RealizesEach.by_cases_hyp A h₁ h₂ hA.2).mono_bounds le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega))

end ByCasesHyp

/-! ### Flat case distinctions over a list of cases -/

section ByCasesList

variable [DecidableEq (Sequent V)] {hyps : Set (Sequent V)} {hs : List (Sequent V)}
  {π₀ : Derivation V} {Ps : List (Sequent V)} {d s₀ t : ℕ}

/-- The derivation of one case `g i` with the case formula moved into the antecedent (the
deduction theorem with the context `[g i]`), weakened to `g i :: Γ ⟹ Δ` for the sequent
`Γ ⟹ Δ` given by its last line `S`. -/
def byCasesCase.gen (S : Sequent V) (A : Formula V) (hs : List (Sequent V)) (π : Derivation V) :
    Derivation V :=
  weakenLe.gen (S.ante ++ [A]) (S.succ ++ []) (A :: S.ante) S.succ
    (addCtxGen [A] [] ([] ⟹ [A]) (rule₀Le.gen ([A] ⟹ [A])) hs π)

/-- The generator of a flat case distinction over the cases `g i`, `i ∈ l`
(`PTK.Derives.by_cases_list` for a family indexed by a list): every case with its formula moved
into the antecedent, the cover weakened, and one cut per case. The sequent is the last line of
the derivation of the first case. -/
def byCasesIdx.gen {ι : Type*} (l : List ι) (g : ι → Formula V) (hs : List (Sequent V))
    (σ : ι → Derivation V) (π₀ : Derivation V) : Derivation V :=
  cutSuccList.gen g (fun i => byCasesCase.gen (lastLine ((l.map σ).headD [])) (g i) hs (σ i))
    (lastLine ((l.map σ).headD [])).ante (lastLine ((l.map σ).headD [])).succ l
    (weakenLe.gen [] (l.map g) (lastLine ((l.map σ).headD [])).ante
      (l.map g ++ (lastLine ((l.map σ).headD [])).succ) π₀)

/-- `PTK.Derives.by_cases_list` for a family of cases indexed by a list. -/
theorem Realizes.by_cases_idx [ListHyps hyps hs] {ι : Type*} (l : List ι) (g : ι → Formula V)
    {σ : ι → Derivation V} {S : Sequent V} {m M : ℕ}
    (hcover : Realizes π₀ hyps d s₀ ([] ⟹ l.map g))
    (hcase : ∀ i ∈ l, Realizes (σ i) (insert ([] ⟹ [g i]) hyps) d t S)
    (hne : l ≠ []) (hm : l.length ≤ m) (hM : ∀ i ∈ l, (g i).size ≤ M) :
    Realizes (byCasesIdx.gen l g hs σ π₀) hyps d
      (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) S := by
  obtain ⟨i₀, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hS := (hcase i₀ List.mem_cons_self).size_le
  have hSd := (hcase i₀ List.mem_cons_self).depth_le
  have hcd := hcover.depth_le
  rw [byCasesIdx.gen, List.map_cons, List.headD_cons,
    lastLine_eq (hcase i₀ List.mem_cons_self).2.1]
  obtain ⟨Γ, Δ⟩ := S
  have hsz : sizeList ((i₀ :: l').map g) ≤ m * M :=
    (sizeList_map_le _ g hM).trans (Nat.mul_le_mul_right M hm)
  simp only [Sequent.size_mk, Sequent.depth_mk, depthList_nil] at hS hSd hcd
  /- Case `g i`: the hypothesis `⟹ g i` becomes the initial sequent `g i ⟹ g i` when `g i`
  is added to all antecedents. -/
  have c : ∀ i ∈ i₀ :: l', Realizes (byCasesCase.gen (Γ ⟹ Δ) (g i) hs (σ i)) hyps d
      (t * (3 * M + 3) + (t + m * M)) (g i :: Γ ⟹ Δ) := by
    intro i hi
    have hAs := hM i hi
    have hmem : g i ∈ (i₀ :: l').map g := List.mem_map_of_mem hi
    have hAs' := size_le_sizeList hmem
    have hAd := depth_le_depthList hmem
    have ax : Realizes (rule₀Le.gen ([g i] ⟹ [g i])) hyps d (2 * (g i).size + 1)
        ([g i] ⟹ [g i]) :=
      Realizes.rule₀_le (.ax (g i)) rfl rfl (by seq_arith) (by seq_arith)
    have c₁ := Realizes.addCtx (D := [] ⟹ [g i]) [g i] [] ax (by seq_arith) (by simp)
      (hcase i hi)
    have c₂ := c₁.weaken_le (Γ' := g i :: Γ) (Δ' := Δ) (L := t + m * M) (by simp) (by simp)
      (by seq_arith) (by seq_arith)
    refine c₂.mono_bounds le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_left t ?_) _)
    seq_arith
  /- The cover, weakened to `Γ ⟹ A₁, …, A_k, Δ`, and one cut per case. -/
  have w := hcover.weaken_le (Γ' := Γ) (Δ' := (i₀ :: l').map g ++ Δ) (L := t + m * M)
    (List.nil_subset _) (List.subset_append_left _ _) (by seq_arith) (by seq_arith)
  refine (Realizes.cut_succ_list (i₀ :: l') c w hm (L := t + m * M)
    (by seq_arith)).mono_bounds le_rfl ?_
  have e₁ : t * (3 * M + 3) + (t + m * M) + 5 * (t + m * M) =
      t * (3 * M + 9) + 6 * (m * M) := by ring
  have e₂ : t ≤ t * (3 * M + 9) := Nat.le_mul_of_pos_right _ (by omega)
  rw [e₁, add_one_mul]
  omega

/-- `PTK.Derives.by_cases_list`: a flat case distinction over a list of formulas. -/
theorem Realizes.by_cases_list [ListHyps hyps hs] (As : List (Formula V))
    {σ : Formula V → Derivation V} {S : Sequent V} {m M : ℕ}
    (hcover : Realizes π₀ hyps d s₀ ([] ⟹ As))
    (hcase : ∀ A ∈ As, Realizes (σ A) (insert ([] ⟹ [A]) hyps) d t S)
    (hne : As ≠ []) (hm : As.length ≤ m) (hM : ∀ A ∈ As, A.size ≤ M) :
    Realizes (byCasesIdx.gen As id hs σ π₀) hyps d
      (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) S :=
  Realizes.by_cases_idx As id (by rwa [List.map_id]) hcase hne hm hM

/-- The generator of a flat case distinction for a list of sequents: `byCasesIdx.gen` at
every position, the realizers of the cases taken at that position. The number of positions is
the length of the list of realizers of the first case. -/
def byCasesIdxEach.gen {ι : Type*} (l : List ι) (g : ι → Formula V) (hs : List (Sequent V))
    (σ : ι → List (Derivation V)) (π₀ : Derivation V) : List (Derivation V) :=
  (List.range ((l.map σ).headD []).length).map fun k =>
    byCasesIdx.gen l g hs (fun i => ((σ i).drop k).headD []) π₀

/-- `PTK.DerivesEach.by_cases_list` for a family of cases indexed by a list. -/
theorem RealizesEach.by_cases_idx [ListHyps hyps hs] {ι : Type*} (l : List ι)
    (g : ι → Formula V) {σ : ι → List (Derivation V)} {m M : ℕ}
    (hcover : Realizes π₀ hyps d s₀ ([] ⟹ l.map g))
    (hcase : ∀ i ∈ l, RealizesEach (σ i) (insert ([] ⟹ [g i]) hyps) d t Ps)
    (hne : l ≠ []) (hm : l.length ≤ m) (hM : ∀ i ∈ l, (g i).size ≤ M) :
    RealizesEach (byCasesIdxEach.gen l g hs σ π₀) hyps d
      (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps := by
  obtain ⟨i₀, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hlen : ((((i₀ :: l').map σ).headD []).length) = Ps.length := by
    rw [List.map_cons, List.headD_cons]
    exact (hcase i₀ List.mem_cons_self).length_eq
  rw [byCasesIdxEach.gen, hlen]
  exact realizesEach_range fun k hk => Realizes.by_cases_idx _ g hcover
    (fun i hi => (hcase i hi).realizes_get hk) hne hm hM

/-- `PTK.DerivesEach.by_cases_list`. -/
theorem RealizesEach.by_cases_list [ListHyps hyps hs] (As : List (Formula V))
    {σ : Formula V → List (Derivation V)} {m M : ℕ}
    (hcover : Realizes π₀ hyps d s₀ ([] ⟹ As))
    (hcase : ∀ A ∈ As, RealizesEach (σ A) (insert ([] ⟹ [A]) hyps) d t Ps)
    (hne : As ≠ []) (hm : As.length ≤ m) (hM : ∀ A ∈ As, A.size ≤ M) :
    RealizesEach (byCasesIdxEach.gen As id hs σ π₀) hyps d
      (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps :=
  RealizesEach.by_cases_idx As id (by rwa [List.map_id]) hcase hne hm hM

/-- `PTK.DerivesEach.by_cases_range`: the cases `E 0`, …, `E (k - 1)`. -/
theorem RealizesEach.by_cases_range [ListHyps hyps hs] (E : ℕ → Formula V)
    {σ : ℕ → List (Derivation V)} {k m M : ℕ}
    (hcover : Realizes π₀ hyps d s₀ ([] ⟹ (List.range k).map E))
    (hcase : ∀ j < k, RealizesEach (σ j) (insert ([] ⟹ [E j]) hyps) d t Ps)
    (hk : 0 < k) (hm : k ≤ m) (hM : ∀ j < k, (E j).size ≤ M) :
    RealizesEach (byCasesIdxEach.gen (List.range k) E hs σ π₀) hyps d
      (s₀ + (m + 1) * (t * (3 * M + 9) + 6 * (m * M))) Ps :=
  RealizesEach.by_cases_idx (List.range k) E hcover
    (fun j hj => hcase j (List.mem_range.1 hj)) (by simpa using hk.ne') (by simpa using hm)
    (fun j hj => hM j (List.mem_range.1 hj))

/-- The generator of `PTK.DerivesEach.by_cases_range₂`: the case distinction over the second
family inside every case of the first. -/
def byCasesRange₂.gen (E E' : ℕ → Formula V) (k₁ k₂ : ℕ) (hs : List (Sequent V))
    (σ : ℕ → ℕ → List (Derivation V)) (π₁ π₂ : Derivation V) : List (Derivation V) :=
  byCasesIdxEach.gen (List.range k₁) E hs
    (fun i => byCasesIdxEach.gen (List.range k₂) E' (([] ⟹ [E i]) :: hs) (σ i) π₂) π₁

/-- `PTK.DerivesEach.by_cases_range₂`: the cases `(E i, E' j)` for `i < k₁`, `j < k₂`. -/
theorem RealizesEach.by_cases_range₂ [ListHyps hyps hs] (E E' : ℕ → Formula V)
    {σ : ℕ → ℕ → List (Derivation V)} {π₁ π₂ : Derivation V} {s₁ s₂ k₁ k₂ m₁ m₂ M : ℕ}
    (hcover₁ : Realizes π₁ hyps d s₁ ([] ⟹ (List.range k₁).map E))
    (hcover₂ : Realizes π₂ hyps d s₂ ([] ⟹ (List.range k₂).map E'))
    (hcase : ∀ i < k₁, ∀ j < k₂,
      RealizesEach (σ i j) (insert ([] ⟹ [E' j]) (insert ([] ⟹ [E i]) hyps)) d t Ps)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hm₁ : k₁ ≤ m₁) (hm₂ : k₂ ≤ m₂)
    (hE : ∀ i < k₁, (E i).size ≤ M) (hE' : ∀ j < k₂, (E' j).size ≤ M) :
    RealizesEach (byCasesRange₂.gen E E' k₁ k₂ hs σ π₁ π₂) hyps d (s₁ + (m₁ + 1) *
      ((s₂ + (m₂ + 1) * (t * (3 * M + 9) + 6 * (m₂ * M))) * (3 * M + 9) + 6 * (m₁ * M))) Ps :=
  RealizesEach.by_cases_range E hcover₁
    (fun i hi => RealizesEach.by_cases_range E' (hcover₂.mono_hyps (Set.subset_insert _ _))
      (fun j hj => hcase i hi j hj) hk₂ hm₂ hE')
    hk₁ hm₁ hE

end ByCasesList




/-! ### Certificates -/

/-- `Derivation.upTo` decides membership: the truncation of `l ++ [T]` after the first `T` is
shorter than `l ++ [T]` iff `T` occurs in `l`. -/
theorem Derivation.length_upTo_append_lt_iff [DecidableEq (Sequent V)] (T : Sequent V) :
    ∀ l : List (Sequent V), (Derivation.upTo T (l ++ [T])).length < l.length + 1 ↔ T ∈ l
  | [] => by simp [Derivation.upTo]
  | S :: l => by
    by_cases h : S = T
    · simp [Derivation.upTo, h]
    · have ih := Derivation.length_upTo_append_lt_iff T l
      simp only [List.cons_append, Derivation.upTo, h, ite_false, List.length_cons,
        List.mem_cons]
      constructor
      · intro h'
        exact Or.inr (ih.1 (by omega))
      · rintro (h' | h')
        · exact absurd h'.symm h
        · have := ih.2 h'
          omega

/-- The primitives on sequents that the interface classes of the pilot lack and that the
generators of this file use: the two sides of a sequent and the test `Sequent.isInitial` (a case
distinction on the first formulas of the two sides). The equality and membership tests are not
primitives: they are derived from `PolyTimeListModel.upTo`. -/
@[blueprint "uni:poly-time-seq-prims"
  (statement := /-- The \emph{primitives on sequents} of a model of polynomial-time computation
    over variables $U$ with an equality test on sequents: the maps $\Gamma\Rightarrow\Delta
    \mapsto\Gamma$ and $\Gamma\Rightarrow\Delta\mapsto\Delta$ and the test whether a sequent
    is initial are polynomial-time. -/)]
class PolyTimeSeqPrims [PolyTimeModel] (U : Type) [HasCode U] [DecidableEq (Sequent U)] :
    Prop where
  /-- The antecedent of a sequent. -/
  ante : PolyTime fun S : Sequent U => S.ante
  /-- The succedent of a sequent. -/
  succ : PolyTime fun S : Sequent U => S.succ
  /-- The test for initial sequents. -/
  isInitial : PolyTime fun S : Sequent U => S.isInitial

section Cert

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq (Sequent U)]
  [PolyTimeSeqPrims U]

namespace SeqCert

variable {S T D : α → Sequent U} {l : α → List (Sequent U)} {Γ₀ Δ₀ : α → List (Formula U)}

/-- The antecedent of a sequent (a primitive). -/
@[fun_prop] theorem ante_polyTime (hS : PolyTime S) : PolyTime fun x => (S x).ante :=
  PolyTime.comp PolyTimeSeqPrims.ante hS

/-- The succedent of a sequent (a primitive). -/
@[fun_prop] theorem succ_polyTime (hS : PolyTime S) : PolyTime fun x => (S x).succ :=
  PolyTime.comp PolyTimeSeqPrims.succ hS

/-- The test for initial sequents (a primitive). -/
@[fun_prop] theorem isInitial_polyTime (hS : PolyTime S) :
    PolyTime fun x => (S x).isInitial :=
  PolyTime.comp PolyTimeSeqPrims.isInitial hS

/-- A sequent with a context. -/
@[fun_prop] theorem addCtx_polyTime (hS : PolyTime S) (hΓ₀ : PolyTime Γ₀) (hΔ₀ : PolyTime Δ₀) :
    PolyTime fun x => (S x).addCtx (Γ₀ x) (Δ₀ x) := by
  simp only [Sequent.addCtx]
  fun_prop

omit [PolyTimeSeqPrims U] in
/-- Membership in a list of sequents, from the field `upTo` of the model. -/
@[fun_prop] theorem decide_mem_polyTime (hT : PolyTime T) (hl : PolyTime l) :
    PolyTime fun x => decide (T x ∈ l x) := by
  have h : PolyTime fun x =>
      decide ((Derivation.upTo (T x) (l x ++ [T x])).length < (l x).length + 1) := by
    fun_prop
  exact h.congr fun x => by simp only [Derivation.length_upTo_append_lt_iff]

omit [PolyTimeSeqPrims U] in
/-- Equality of sequents, as membership in a list of one sequent. -/
@[fun_prop] theorem decide_eq_polyTime (hT : PolyTime T) (hD : PolyTime D) :
    PolyTime fun x => decide (T x = D x) :=
  (decide_mem_polyTime (l := fun x => [D x]) hT (by fun_prop)).congr fun x => by simp

omit [DecidableEq (Sequent U)] [PolyTimeSeqPrims U] in
/-- A disjunction of two decided propositions. -/
@[fun_prop] theorem decide_or_polyTime {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyTime fun x => decide (p x)) (hq : PolyTime fun x => decide (q x)) :
    PolyTime fun x => decide (p x ∨ q x) := by
  have h : PolyTime fun x => bif decide (p x) then true else decide (q x) := by fun_prop
  exact h.congr fun x => by by_cases hp : p x <;> simp [hp]

/-- The test for initial sequents, as a decided proposition. -/
@[fun_prop] theorem decide_isInitial_polyTime (hS : PolyTime S) :
    PolyTime fun x => decide ((S x).isInitial = true) :=
  (isInitial_polyTime hS).congr fun x => by simp

end SeqCert

open SeqCert

variable {Γ₀ Δ₀ : α → List (Formula U)} {D T : α → Sequent U} {ρ π π₁ π₂ : α → Derivation U}
  {hs Ps Qs : α → List (Sequent U)} {A : α → Formula U} {πs πs₁ πs₂ : α → List (Derivation U)}

/-- Certificate of one line of the generator of the deduction theorem. -/
@[fun_prop] theorem addCtxLine.gen_polyTime (hΓ₀ : PolyTime Γ₀) (hΔ₀ : PolyTime Δ₀)
    (hD : PolyTime D) (hρ : PolyTime ρ) (hhs : PolyTime hs) (hT : PolyTime T) :
    PolyTime fun x => addCtxLine (Γ₀ x) (Δ₀ x) (D x) (ρ x) (hs x) (T x) := by
  simp only [addCtxLine]
  fun_prop

/-- Certificate of the generator of the deduction theorem. -/
@[fun_prop, blueprint "uni:addctx-gen-poly-time"
  (statement := /-- In a model with lists and the primitives on sequents: the generator of the
    deduction theorem is polynomial-time in $\Gamma_0,\Delta_0,D,\rho,h,\pi$. -/)]
theorem addCtxGen.gen_polyTime (hΓ₀ : PolyTime Γ₀) (hΔ₀ : PolyTime Δ₀)
    (hD : PolyTime D) (hρ : PolyTime ρ) (hhs : PolyTime hs) (hπ : PolyTime π) :
    PolyTime fun x => addCtxGen (Γ₀ x) (Δ₀ x) (D x) (ρ x) (hs x) (π x) := by
  simp only [addCtxGen]
  fun_prop

omit [DecidableEq (Sequent U)] [PolyTimeSeqPrims U] in
/-- The last line of a list of lines (the first element of the reversed list). -/
@[fun_prop] theorem lastLine_polyTime (hπ : PolyTime π) : PolyTime fun x => lastLine (π x) := by
  have h : PolyTime fun x => (π x).reverse.headD ([] ⟹ []) := by fun_prop
  exact h.congr fun x => by
    simp [lastLine, List.getLastD_eq_getLast?, List.head?_reverse]

/-- Certificate of the generator of the case distinction on a formula. -/
@[fun_prop] theorem byCasesHyp.gen_polyTime (hA : PolyTime A) (hhs : PolyTime hs)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x => byCasesHyp.gen (A x) (hs x) (π₁ x) (π₂ x) := by
  gen_cert [byCasesHyp.gen]

/-- Certificate of the generator of the case distinction on a formula, for a list. -/
@[fun_prop] theorem byCasesHypEach.gen_polyTime (hA : PolyTime A) (hhs : PolyTime hs)
    (hπs₁ : PolyTime πs₁) (hπs₂ : PolyTime πs₂) :
    PolyTime fun x => byCasesHypEach.gen (A x) (hs x) (πs₁ x) (πs₂ x) := by
  gen_cert [byCasesHypEach.gen]

omit [PolyTimeSeqPrims U] in
/-- Certificate of the selection of a realizer by an equality test. -/
@[fun_prop] theorem lookupGen_polyTime (hPs : PolyTime Ps) (hπs : PolyTime πs)
    (hT : PolyTime T) : PolyTime fun x => lookupGen (Ps x) (πs x) (T x) := by
  gen_cert [lookupGen]

omit [PolyTimeSeqPrims U] in
/-- Certificate of the generator of `RealizesEach.of_subset`. -/
@[fun_prop] theorem ofSubset_polyTime (hPs : PolyTime Ps) (hπs : PolyTime πs)
    (hQs : PolyTime Qs) : PolyTime fun x => (Qs x).map (lookupGen (Ps x) (πs x)) := by
  fun_prop

/-! #### The flat case distinctions: the recursion of `cutSuccList.gen` in closed form -/

/-- One step of `cutSuccList.gen` on a suffix `i :: r` of the list of cases (nothing on the
empty suffix): the cut with `g i`, without the derivation that is passed on. -/
def cutSuccStep {ι V : Type} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) : List ι → Derivation V
  | [] => []
  | i :: r => cutLe.gen (g i) Γ Γ (r.map g ++ Δ) Δ Γ (r.map g ++ Δ) [] (σ i)

omit [PolyTimeLawModel] in
/-- `cutSuccList.gen` appends one step per suffix of the list of cases to the given
derivation. -/
theorem cutSuccList.gen_eq {ι V : Type} (g : ι → Formula V) (σ : ι → Derivation V)
    (Γ Δ : List (Formula V)) (l : List ι) (π : Derivation V) :
    cutSuccList.gen g σ Γ Δ l π = π ++ l.tails.flatMap (cutSuccStep g σ Γ Δ) := by
  induction l generalizing π with
  | nil =>
    change π = _
    simp [cutSuccStep]
  | cons i l ih =>
    have e : cutLe.gen (g i) Γ Γ (l.map g ++ Δ) Δ Γ (l.map g ++ Δ) π (σ i) =
        π ++ cutSuccStep g σ Γ Δ (i :: l) := by
      simp [cutSuccStep, cutLe.gen, cutLe.pack, cutOfSubset.gen, cutOfSubset.pack, weaken.gen,
        weaken.pack, cut.gen, cut.pack, genRule₂]
    change cutSuccList.gen g σ Γ Δ l
      (cutLe.gen (g i) Γ Γ (l.map g ++ Δ) Δ Γ (l.map g ++ Δ) π (σ i)) = _
    rw [ih, e, List.tails_cons, List.flatMap_cons, List.append_assoc]

variable {ι : Type} [HasCode ι] {g : α → ι → Formula U} {σ : α → ι → Derivation U}
  {Γ Δ : α → List (Formula U)} {l : α → List ι}

omit [DecidableEq (Sequent U)] [PolyTimeSeqPrims U] in
/-- Certificate of one step of `cutSuccList.gen` (a case distinction on the suffix). -/
@[fun_prop] theorem cutSuccStep_polyTime (hg : PolyTime fun p : α × ι => g p.1 p.2)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hl : PolyTime l) :
    PolyTime fun x => cutSuccStep (g x) (σ x) (Γ x) (Δ x) (l x) := by
  refine PolyTime.listCases (F := fun x t => cutSuccStep (g x) (σ x) (Γ x) (Δ x) t)
    (d := fun _ => []) (f := fun x i r =>
      cutLe.gen (g x i) (Γ x) (Γ x) (r.map (g x) ++ Δ x) (Δ x) (Γ x) (r.map (g x) ++ Δ x) []
        (σ x i)) (fun _ => rfl) (fun _ _ _ => rfl) hl (by fun_prop) ?_
  have hg' : PolyTime fun q : (α × ι × List ι) × ι => g q.1.1 q.2 :=
    hg.comp (PolyTime.prodMk (PolyTime.fst (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id'))
  fun_prop

omit [DecidableEq (Sequent U)] [PolyTimeSeqPrims U] in
/-- Certificate of `cutSuccList.gen` (`LawCalc2.lean`), from its closed form. -/
@[fun_prop] theorem cutSuccList.gen_polyTime (hg : PolyTime fun p : α × ι => g p.1 p.2)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hl : PolyTime l) (hπ : PolyTime π) :
    PolyTime fun x => cutSuccList.gen (g x) (σ x) (Γ x) (Δ x) (l x) (π x) := by
  have hg' : PolyTime fun q : (α × List ι) × ι => g q.1.1 q.2 :=
    hg.comp (PolyTime.prodMk (PolyTime.fst (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id'))
  have hσ' : PolyTime fun q : (α × List ι) × ι => σ q.1.1 q.2 :=
    hσ.comp (PolyTime.prodMk (PolyTime.fst (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id'))
  have h : PolyTime fun x => π x ++ (l x).tails.flatMap
      (cutSuccStep (g x) (σ x) (Γ x) (Δ x)) := by
    fun_prop
  exact h.congr fun x => (cutSuccList.gen_eq _ _ _ _ _ _).symm

/-- Certificate of the derivation of one case with the case formula in the antecedent. -/
@[fun_prop] theorem byCasesCase.gen_polyTime {S : α → Sequent U} (hS : PolyTime S)
    (hA : PolyTime A) (hhs : PolyTime hs) (hπ : PolyTime π) :
    PolyTime fun x => byCasesCase.gen (S x) (A x) (hs x) (π x) := by
  gen_cert [byCasesCase.gen]

/-- Certificate of the generator of a flat case distinction (one sequent). -/
@[fun_prop] theorem byCasesIdx.gen_polyTime (hl : PolyTime l)
    (hg : PolyTime fun p : α × ι => g p.1 p.2) (hhs : PolyTime hs)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hπ₀ : PolyTime π) :
    PolyTime fun x => byCasesIdx.gen (l x) (g x) (hs x) (σ x) (π x) := by
  bitseq_cert [byCasesIdx.gen]

/-- Certificate of the generator of a flat case distinction (a list of sequents). -/
@[fun_prop] theorem byCasesIdxEach.gen_polyTime {σ : α → ι → List (Derivation U)}
    (hl : PolyTime l) (hg : PolyTime fun p : α × ι => g p.1 p.2) (hhs : PolyTime hs)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hπ₀ : PolyTime π) :
    PolyTime fun x => byCasesIdxEach.gen (l x) (g x) (hs x) (σ x) (π x) := by
  bitseq_cert [byCasesIdxEach.gen]

/-- Certificate of the generator of `RealizesEach.by_cases_range₂`. -/
@[fun_prop] theorem byCasesRange₂.gen_polyTime {E E' : α → ℕ → Formula U} {k₁ k₂ : α → ℕ}
    {σ : α → ℕ → ℕ → List (Derivation U)} (hE : PolyTime fun p : α × ℕ => E p.1 p.2)
    (hE' : PolyTime fun p : α × ℕ => E' p.1 p.2) (hk₁ : PolyTime k₁) (hk₂ : PolyTime k₂)
    (hhs : PolyTime hs) (hσ : PolyTime fun p : (α × ℕ) × ℕ => σ p.1.1 p.1.2 p.2)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime fun x =>
      byCasesRange₂.gen (E x) (E' x) (k₁ x) (k₂ x) (hs x) (σ x) (π₁ x) (π₂ x) := by
  have hE'' : PolyTime fun q : (α × ℕ) × ℕ => E' q.1.1 q.2 :=
    hE'.comp (PolyTime.prodMk (PolyTime.fst (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id'))
  have hinner : PolyTime fun p : α × ℕ => byCasesIdxEach.gen (List.range (k₂ p.1)) (E' p.1)
      (([] ⟹ [E p.1 p.2]) :: hs p.1) (σ p.1 p.2) (π₂ p.1) :=
    byCasesIdxEach.gen_polyTime (by fun_prop) hE'' (by fun_prop) hσ (by fun_prop)
  exact byCasesIdxEach.gen_polyTime (by fun_prop) hE hhs hinner hπ₁

end Cert

end PTK

end TC0SubExp
