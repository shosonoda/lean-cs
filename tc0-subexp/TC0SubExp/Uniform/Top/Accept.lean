import TC0SubExp.Uniform.Pilot.Checker
import TC0SubExp.Uniform.Pilot.ByCases
import TC0SubExp.Uniform.Pilot.CopyUniform
import TC0SubExp.Proof.Substitution

/-!
# The verifier of the top level (stage U4, part V)

The machine of the uniformity theorem tries longer and longer pads and stops at the first
candidate list of lines that a **verifier** accepts. This
file defines the verifier on erased data and proves that it accepts exactly the erasures of the
refutations of depth at most the bound:

* `Verifier.accept D n G π : Bool`, for a number of variables `n`, a CNF `G : RawCNF` with
  numbers as variables and a list of lines `π` over `ℕ`: `π` is a derivation from the clause
  sequents of `G` (`Verifier.check`), its last line is the empty sequent, every formula has depth
  at most `D`, and every variable is below `n`;
* `Verifier.accept_iff`: for a CNF `F : CNF n`, `accept D n F.erase π = true` iff `π` is the
  erasure of the lines of a `PTK.Refutation F` of depth at most `D`. Both directions are used:
  soundness by the top-level theorem, completeness to show that a candidate is accepted.

## The checker

`Verifier.check` is a new checker, written so that each of its parts is a composition of the
closure properties of the model classes (certificate: `Top/AcceptCert.lean`). It is sound **and
complete** for `PTK.IsDerivation` (`Verifier.check_iff`). A line `S` after the lines `prev` is
accepted (`Verifier.lineOk`) if it is a hypothesis, or initial (`Sequent.isInitial`), or follows
by the structural rule from a line (`PTK.structOk` of `Pilot/Checker.lean`), or by a cut whose
left premise is a line (`Verifier.cutOk`), or by one of the **candidates** `Verifier.cands S`:
the instances of the logical rules whose principal formula is the first formula of a side of
`S`, each written as the pair of its conclusion and its premises (no `PTK.Rule` value is built,
so the candidates have a code). The checker of `Pilot/Checker.lean` is also complete (it has the
same candidates), but its candidates are values of `PTK.Rule`, which has no code in the model.

The lines are scanned through the suffixes of the reversed list: the suffix `S :: prev` holds a
line and the lines before it, the most recent first (`Verifier.checkRev`).
-/

namespace TC0SubExp

universe u

open Formula PTK

namespace Verifier

variable {V : Type u}

/-! ### The candidates of the logical rules -/

/-- A candidate rule instance: its conclusion and its premises. -/
@[blueprint "uni:verifier-cand"
  (statement := /-- A \emph{candidate} is a pair of a sequent (the conclusion of a rule
    instance) and a list of sequents (its premises). -/)]
abbrev Cand (V : Type u) : Type u := Sequent V × List (Sequent V)

/-- The candidate of the threshold rule on the left at `thr (k+1) As :: Γ ⟹ Δ`. -/
@[blueprint "uni:verifier-thrl-cands-succ"
  (statement := /-- The candidate of the left threshold rule at $T_{k+1}(q,\mathbf
    p),\Gamma\Rightarrow\Delta$: the conclusion with the premises $T_{k+1}(\mathbf
    p),\Gamma\Rightarrow\Delta$ and $q,T_k(\mathbf p),\Gamma\Rightarrow\Delta$ (none if the
    argument list is empty). -/)]
def thrLCands' (k : ℕ) (Γ Δ : List (Formula V)) : List (Formula V) → List (Cand V)
  | [] => []
  | q :: p => [(thr (k + 1) (q :: p) :: Γ ⟹ Δ,
      [thr (k + 1) p :: Γ ⟹ Δ, q :: thr k p :: Γ ⟹ Δ])]

/-- The candidate of the threshold rule on the left at `thr j As :: Γ ⟹ Δ`. -/
@[blueprint "uni:verifier-thrl-cands"
  (statement := /-- The candidate of the left threshold rule at $T_j(\mathbf
    A),\Gamma\Rightarrow\Delta$ (none if $j=0$ or $\mathbf A$ is empty). -/)]
def thrLCands (As Γ Δ : List (Formula V)) : ℕ → List (Cand V)
  | 0 => []
  | k + 1 => thrLCands' k Γ Δ As

/-- The candidates of the left rules at `A :: Γ ⟹ Δ` (principal formula `A`). -/
@[blueprint "uni:verifier-left-cands-at"
  (statement := /-- The candidates of the left rules (negation, conjunction, disjunction,
    threshold) with principal formula $A$ at $A,\Gamma\Rightarrow\Delta$. -/)]
def leftCandsAt (Γ Δ : List (Formula V)) : Formula V → List (Cand V)
  | var _ => []
  | neg B => [(neg B :: Γ ⟹ Δ, [Γ ⟹ B :: Δ])]
  | thr j As => [(thr As.length As :: Γ ⟹ Δ, [As ++ Γ ⟹ Δ]),
      (thr 1 As :: Γ ⟹ Δ, As.map fun B => B :: Γ ⟹ Δ)] ++ thrLCands As Γ Δ j

/-- The candidates of the left rules at `Γ ⟹ Δ`. -/
@[blueprint "uni:verifier-left-cands"
  (statement := /-- The candidates of the left rules at $\Gamma\Rightarrow\Delta$, with the
    first formula of $\Gamma$ as principal formula (none if $\Gamma$ is empty). -/)]
def leftCands (Δ : List (Formula V)) : List (Formula V) → List (Cand V)
  | [] => []
  | A :: Γ => leftCandsAt Γ Δ A

/-- The candidate of the threshold rule on the right at `Γ ⟹ thr (k+1) As :: Δ`. -/
@[blueprint "uni:verifier-thrr-cands-succ"
  (statement := /-- The candidate of the right threshold rule at $\Gamma\Rightarrow
    T_{k+1}(q,\mathbf p),\Delta$: the conclusion with the premises $\Gamma\Rightarrow
    q,T_{k+1}(\mathbf p),\Delta$ and $\Gamma\Rightarrow T_k(\mathbf p),\Delta$ (none if the
    argument list is empty). -/)]
def thrRCands' (k : ℕ) (Γ Δ : List (Formula V)) : List (Formula V) → List (Cand V)
  | [] => []
  | q :: p => [(Γ ⟹ thr (k + 1) (q :: p) :: Δ,
      [Γ ⟹ q :: thr (k + 1) p :: Δ, Γ ⟹ thr k p :: Δ])]

/-- The candidate of the threshold rule on the right at `Γ ⟹ thr j As :: Δ`. -/
@[blueprint "uni:verifier-thrr-cands"
  (statement := /-- The candidate of the right threshold rule at $\Gamma\Rightarrow T_j(\mathbf
    A),\Delta$ (none if $j=0$ or $\mathbf A$ is empty). -/)]
def thrRCands (As Γ Δ : List (Formula V)) : ℕ → List (Cand V)
  | 0 => []
  | k + 1 => thrRCands' k Γ Δ As

/-- The candidates of the right rules at `Γ ⟹ A :: Δ` (principal formula `A`). -/
@[blueprint "uni:verifier-right-cands-at"
  (statement := /-- The candidates of the right rules (negation, conjunction, disjunction,
    threshold) with principal formula $A$ at $\Gamma\Rightarrow A,\Delta$. -/)]
def rightCandsAt (Γ Δ : List (Formula V)) : Formula V → List (Cand V)
  | var _ => []
  | neg B => [(Γ ⟹ neg B :: Δ, [B :: Γ ⟹ Δ])]
  | thr j As => [(Γ ⟹ thr As.length As :: Δ, As.map fun B => Γ ⟹ B :: Δ),
      (Γ ⟹ thr 1 As :: Δ, [Γ ⟹ As ++ Δ])] ++ thrRCands As Γ Δ j

/-- The candidates of the right rules at `Γ ⟹ Δ`. -/
@[blueprint "uni:verifier-right-cands"
  (statement := /-- The candidates of the right rules at $\Gamma\Rightarrow\Delta$, with the
    first formula of $\Delta$ as principal formula (none if $\Delta$ is empty). -/)]
def rightCands (Γ : List (Formula V)) : List (Formula V) → List (Cand V)
  | [] => []
  | A :: Δ => rightCandsAt Γ Δ A

/-- The candidates of the logical rules at a sequent: the instances of the negation,
conjunction, disjunction and threshold rules whose principal formula is the first formula of
the antecedent or of the succedent, as pairs (conclusion, premises). -/
@[blueprint "uni:verifier-cands"
  (statement := /-- The \emph{candidates} at a sequent $S=(\Gamma\Rightarrow\Delta)$: for the
    first formula of $\Gamma$ and for the first formula of $\Delta$, the instances of the
    negation, conjunction, disjunction and threshold rules with that formula as principal
    formula and the rest of $S$ as context, each as the pair of its conclusion and its list of
    premises. -/)]
def cands (S : Sequent V) : List (Cand V) := leftCands S.succ S.ante ++ rightCands S.ante S.succ

/-! ### The test of one line -/

variable [DecidableEq V]

/-- The candidate concludes `S` and all its premises are in `prev`. -/
@[blueprint "uni:verifier-cand-ok"
  (statement := /-- A candidate $(T,\mathbf P)$ \emph{fits} a sequent $S$ after a list $L$ of
    sequents if $T=S$ and every sequent of $\mathbf P$ is in $L$. -/)]
def candOk (prev : List (Sequent V)) (S : Sequent V) (c : Cand V) : Bool :=
  decide (c.1 = S) && c.2.all fun P => decide (P ∈ prev)

/-- The line `P` is the left premise `S.ante ⟹ A, S.succ` of a cut on its first succedent
formula `A`, and the right premise `A, S.ante ⟹ S.succ` is in `prev` (`l` is `P.succ`). -/
@[blueprint "uni:verifier-cut-with"
  (statement := /-- For lists $L$, a sequent $S=(\Gamma\Rightarrow\Delta)$ and a sequent $P$
    whose succedent starts with $A$: $P=(\Gamma\Rightarrow A,\Delta)$ and
    $A,\Gamma\Rightarrow\Delta\in L$ (false if the succedent of $P$ is empty). -/)]
def cutWith (prev : List (Sequent V)) (S P : Sequent V) : List (Formula V) → Bool
  | [] => false
  | A :: _ => decide (P = (S.ante ⟹ A :: S.succ)) && decide ((A :: S.ante ⟹ S.succ) ∈ prev)

/-- `S` follows by a cut from two sequents of `prev`. -/
@[blueprint "uni:verifier-cut-ok"
  (statement := /-- $S$ follows by a cut from two sequents of $L$ whose left premise is found
    as a sequent of $L$. -/)]
def cutOk (prev : List (Sequent V)) (S : Sequent V) : Bool :=
  prev.any fun P => cutWith prev S P P.succ

/-- The test of one line `S` after the lines `prev` (the most recent first): a hypothesis, an
initial sequent, the structural rule, a cut, or a candidate. -/
@[blueprint "uni:verifier-line-ok"
  (statement := /-- The Boolean $\mathrm{lineOk}(H,L,S)$ for lists $H,L$ of sequents and a
    sequent $S$: $S\in H$, or $S$ is initial, or some sequent of $L$ gives $S$ by the
    structural rule, or some sequent $\Gamma\Rightarrow A,\Delta$ of $L$ gives
    $S=(\Gamma\Rightarrow\Delta)$ by a cut with $A,\Gamma\Rightarrow\Delta\in L$, or some
    candidate at $S$ concludes $S$ and has all its premises in $L$. -/)]
def lineOk (hyps prev : List (Sequent V)) (S : Sequent V) : Bool :=
  decide (S ∈ hyps) || S.isInitial || PTK.structOk prev S || cutOk prev S ||
    (cands S).any (candOk prev S)

/-- The lines of a reversed list are checked: the head after the rest. -/
@[blueprint "uni:verifier-check-rev"
  (statement := /-- For a list $(S_{t-1},\dots,S_0)$ (the lines in reverse order):
    $\mathrm{lineOk}(H,(S_{i-1},\dots,S_0),S_i)$ for every $i<t$. -/)]
def checkRev (hyps : List (Sequent V)) : List (Sequent V) → Bool
  | [] => true
  | S :: prev => lineOk hyps prev S && checkRev hyps prev

/-- **The checker**: every line of `π` is accepted after the lines before it. -/
@[blueprint "uni:verifier-check"
  (statement := /-- The Boolean $\mathrm{check}(H,\pi)$ for a list $H$ of sequents and a list
    of lines $\pi=(S_0,\dots,S_{t-1})$: $\mathrm{lineOk}(H,(S_{i-1},\dots,S_0),S_i)$ for every
    $i<t$. -/)]
def check (hyps : List (Sequent V)) (π : Derivation V) : Bool := checkRev hyps π.reverse

/-! ### Soundness and completeness of the test of one line -/

omit [DecidableEq V] in
/-- A candidate of the left threshold rule is a rule instance. -/
@[blueprint "uni:verifier-thrl-cands-sound"
  (statement := /-- Every candidate of the left threshold rule is the pair of the conclusion
    and the premises of an instance of that rule. -/)]
theorem exists_rule_of_mem_thrLCands {As Γ Δ : List (Formula V)} {j : ℕ} {c : Cand V}
    (h : c ∈ thrLCands As Γ Δ j) : ∃ r : Rule V, r.conclusion = c.1 ∧ r.premises = c.2 := by
  rcases j with _ | k
  · simp [thrLCands] at h
  · rcases As with _ | ⟨q, p⟩
    · simp [thrLCands, thrLCands'] at h
    · simp only [thrLCands, thrLCands', List.mem_singleton] at h
      subst h
      exact ⟨.thrL k q p Γ Δ, rfl, rfl⟩

omit [DecidableEq V] in
/-- A candidate of the right threshold rule is a rule instance. -/
@[blueprint "uni:verifier-thrr-cands-sound"
  (statement := /-- Every candidate of the right threshold rule is the pair of the conclusion
    and the premises of an instance of that rule. -/)]
theorem exists_rule_of_mem_thrRCands {As Γ Δ : List (Formula V)} {j : ℕ} {c : Cand V}
    (h : c ∈ thrRCands As Γ Δ j) : ∃ r : Rule V, r.conclusion = c.1 ∧ r.premises = c.2 := by
  rcases j with _ | k
  · simp [thrRCands] at h
  · rcases As with _ | ⟨q, p⟩
    · simp [thrRCands, thrRCands'] at h
    · simp only [thrRCands, thrRCands', List.mem_singleton] at h
      subst h
      exact ⟨.thrR k q p Γ Δ, rfl, rfl⟩

omit [DecidableEq V] in
/-- Every candidate is the pair of the conclusion and the premises of a rule instance. -/
@[blueprint "uni:verifier-cands-sound"
  (statement := /-- Every candidate at a sequent is the pair of the conclusion and the premises
    of an instance of a rule of PTK. -/)]
theorem exists_rule_of_mem_cands {S : Sequent V} {c : Cand V} (h : c ∈ cands S) :
    ∃ r : Rule V, r.conclusion = c.1 ∧ r.premises = c.2 := by
  obtain ⟨Γ, Δ⟩ := S
  rcases List.mem_append.1 h with h | h
  · rcases Γ with _ | ⟨A, Γ⟩
    · simp [leftCands] at h
    · rcases A with v | B | ⟨j, As⟩
      · simp [leftCands, leftCandsAt] at h
      · simp only [leftCands, leftCandsAt, List.mem_singleton] at h
        subst h
        exact ⟨.negL B Γ Δ, rfl, rfl⟩
      · simp only [leftCands, leftCandsAt, List.cons_append, List.nil_append,
          List.mem_cons] at h
        rcases h with rfl | rfl | h
        · exact ⟨.andL As Γ Δ, rfl, rfl⟩
        · exact ⟨.orL As Γ Δ, rfl, rfl⟩
        · exact exists_rule_of_mem_thrLCands h
  · rcases Δ with _ | ⟨A, Δ⟩
    · simp [rightCands] at h
    · rcases A with v | B | ⟨j, As⟩
      · simp [rightCands, rightCandsAt] at h
      · simp only [rightCands, rightCandsAt, List.mem_singleton] at h
        subst h
        exact ⟨.negR B Γ Δ, rfl, rfl⟩
      · simp only [rightCands, rightCandsAt, List.cons_append, List.nil_append,
          List.mem_cons] at h
        rcases h with rfl | rfl | h
        · exact ⟨.andR As Γ Δ, rfl, rfl⟩
        · exact ⟨.orR As Γ Δ, rfl, rfl⟩
        · exact exists_rule_of_mem_thrRCands h

/-- **Soundness of the test of one line.** -/
@[blueprint "uni:verifier-line-ok-sound"
  (statement := /-- If $\mathrm{lineOk}(H,L,S)$, then $S\in H$ or $S$ follows by one inference
    from $L$. -/)]
theorem mem_or_step_of_lineOk {hyps prev : List (Sequent V)} {S : Sequent V}
    (h : lineOk hyps prev S = true) : S ∈ hyps ∨ Step prev S := by
  simp only [lineOk, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact Or.inl h
  · obtain ⟨r, hr, rfl⟩ := exists_rule_of_isInitial h
    exact Or.inr ⟨r, rfl, by simp [hr]⟩
  · exact Or.inr (step_of_structOk h)
  · simp only [cutOk, List.any_eq_true] at h
    obtain ⟨P, hP, hc⟩ := h
    rcases hP' : P.succ with _ | ⟨A, Δ'⟩
    · rw [hP'] at hc
      exact absurd hc Bool.false_ne_true
    · rw [hP'] at hc
      simp only [cutWith, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, h2⟩ := hc
      refine Or.inr ⟨.cut A S.ante S.succ, rfl, fun Q hQ => ?_⟩
      simp only [Rule.premises, List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · exact hP
      · exact h2
  · simp only [List.any_eq_true, candOk, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨c, hc, rfl, hprem⟩ := h
    obtain ⟨r, hr1, hr2⟩ := exists_rule_of_mem_cands hc
    exact Or.inr ⟨r, hr1, fun P hP => hprem P (hr2 ▸ hP)⟩

/-- **Completeness of the test of one line**: every rule instance whose premises are in `prev`
is found. -/
@[blueprint "uni:verifier-line-ok-complete"
  (statement := /-- If $S$ follows by one inference from $L$, then $\mathrm{lineOk}(H,L,S)$. -/)]
theorem lineOk_of_step {hyps prev : List (Sequent V)} {S : Sequent V} (h : Step prev S) :
    lineOk hyps prev S = true := by
  obtain ⟨r, rfl, hr⟩ := h
  have hcand : (r.conclusion, r.premises) ∈ cands r.conclusion →
      lineOk hyps prev r.conclusion = true := fun hm => by
    simp only [lineOk, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨_, hm, by simpa [candOk] using hr⟩
  have hinit : r.premises = [] → lineOk hyps prev r.conclusion = true := fun h0 => by
    simp [lineOk, Rule.isInitial_conclusion r h0]
  cases r with
  | ax A => exact hinit rfl
  | top As => exact hinit rfl
  | bot j As h => exact hinit rfl
  | struct Γ Δ Γ' Δ' hΓ hΔ =>
    have hs : PTK.structOk prev (Γ' ⟹ Δ') = true := by
      simp only [PTK.structOk, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq]
      exact ⟨Γ ⟹ Δ, hr _ (by simp [Rule.premises]), fun A hA => hΓ hA, fun A hA => hΔ hA⟩
    simp [lineOk, Rule.conclusion, hs]
  | cut A Γ Δ =>
    have hc : cutOk prev (Γ ⟹ Δ) = true := by
      simp only [cutOk, List.any_eq_true]
      refine ⟨Γ ⟹ A :: Δ, hr _ (by simp [Rule.premises]), ?_⟩
      simp [cutWith, hr _ (by simp [Rule.premises] : (A :: Γ ⟹ Δ) ∈ (Rule.cut A Γ Δ).premises)]
    simp [lineOk, Rule.conclusion, hc]
  | negL A Γ Δ => exact hcand (by simp [cands, leftCands, leftCandsAt, Rule.conclusion,
      Rule.premises])
  | negR A Γ Δ => exact hcand (by simp [cands, rightCands, rightCandsAt, Rule.conclusion,
      Rule.premises])
  | andL As Γ Δ => exact hcand (by simp [cands, leftCands, leftCandsAt, Rule.conclusion,
      Rule.premises])
  | andR As Γ Δ => exact hcand (by simp [cands, rightCands, rightCandsAt, Rule.conclusion,
      Rule.premises])
  | orL As Γ Δ => exact hcand (by simp [cands, leftCands, leftCandsAt, Rule.conclusion,
      Rule.premises])
  | orR As Γ Δ => exact hcand (by simp [cands, rightCands, rightCandsAt, Rule.conclusion,
      Rule.premises])
  | thrL j q p Γ Δ => exact hcand (by simp [cands, leftCands, leftCandsAt, thrLCands,
      thrLCands', Rule.conclusion, Rule.premises])
  | thrR j q p Γ Δ => exact hcand (by simp [cands, rightCands, rightCandsAt, thrRCands,
      thrRCands', Rule.conclusion, Rule.premises])

/-- The test of one line is exact. -/
@[blueprint "uni:verifier-line-ok-iff"
  (statement := /-- $\mathrm{lineOk}(H,L,S)$ iff $S\in H$ or $S$ follows by one inference from
    $L$. -/)]
theorem lineOk_iff {hyps prev : List (Sequent V)} {S : Sequent V} :
    lineOk hyps prev S = true ↔ S ∈ hyps ∨ Step prev S := by
  refine ⟨mem_or_step_of_lineOk, ?_⟩
  rintro (h | h)
  · simp [lineOk, h]
  · exact lineOk_of_step h

/-! ### Soundness and completeness of the checker -/

omit [DecidableEq V] in
/-- One inference from a list is one inference from its reversal. -/
@[blueprint "uni:step-reverse-iff"
  (statement := /-- $S$ follows by one inference from a list iff it follows by one inference
    from the reversed list. -/)]
theorem step_reverse_iff {prev : List (Sequent V)} {S : Sequent V} :
    Step prev.reverse S ↔ Step prev S :=
  ⟨fun h => h.mono fun _ hP => List.mem_reverse.1 hP,
    fun h => h.mono fun _ hP => List.mem_reverse.2 hP⟩

/-- The checker on the reversed list. -/
@[blueprint "uni:verifier-check-rev-iff"
  (statement := /-- $\mathrm{checkRev}(H,l)$ iff the reversal of $l$ is a PTK derivation from
    the sequents of $H$. -/)]
theorem checkRev_iff {hyps : List (Sequent V)} :
    ∀ l : List (Sequent V), checkRev hyps l = true ↔ IsDerivation {H | H ∈ hyps} l.reverse
  | [] => by simp [checkRev, isDerivation_nil]
  | S :: prev => by
    rw [checkRev, Bool.and_eq_true, List.reverse_cons, isDerivation_concat_iff, checkRev_iff prev,
      lineOk_iff, step_reverse_iff, and_comm]
    rfl

/-- **The checker is sound and complete**: it accepts exactly the derivations from the list of
hypotheses. -/
@[blueprint "uni:verifier-check-iff"
  (statement := /-- $\mathrm{check}(H,\pi)$ is true iff $\pi$ is a PTK derivation from the set
    of the sequents of $H$. -/)]
theorem check_iff {hyps : List (Sequent V)} {π : Derivation V} :
    check hyps π = true ↔ IsDerivation {H | H ∈ hyps} π := by
  rw [check, checkRev_iff, List.reverse_reverse]

/-! ### The verifier -/

/-- The last line of a reversed list is the empty sequent (`false` for the empty list). -/
@[blueprint "uni:verifier-last-empty-rev"
  (statement := /-- The first sequent of a list is the empty sequent (false for the empty
    list). -/)]
def lastEmptyRev : List (Sequent V) → Bool
  | [] => false
  | S :: _ => decide (S = Sequent.empty)

/-- The last line of `π` is the empty sequent. -/
@[blueprint "uni:verifier-last-empty"
  (statement := /-- The last line of a list of sequents is the empty sequent (false for the
    empty list). -/)]
def lastEmpty (π : Derivation V) : Bool := lastEmptyRev π.reverse

/-- The test of the last line is exact. -/
@[blueprint "uni:verifier-last-empty-iff"
  (statement := /-- The test of the last line is true iff the list has a last line and it is
    the empty sequent. -/)]
theorem lastEmpty_iff {π : Derivation V} :
    lastEmpty π = true ↔ π.getLast? = some Sequent.empty := by
  rw [lastEmpty, List.getLast?_eq_head?_reverse]
  rcases π.reverse with _ | ⟨S, r⟩ <;> simp [lastEmptyRev]

omit [DecidableEq V] in
/-- Every formula of every line has depth at most `D`. -/
@[blueprint "uni:verifier-depth-ok"
  (statement := /-- Every formula of every line of $\pi$ has depth at most $D$. -/)]
def depthOk (D : ℕ) (π : Derivation V) : Bool :=
  π.all fun S => S.ante.all (fun A => decide (A.depth ≤ D)) &&
    S.succ.all fun A => decide (A.depth ≤ D)

omit [DecidableEq V] in
/-- The test of the depth is exact. -/
@[blueprint "uni:verifier-depth-ok-iff"
  (statement := /-- The test of the depth with bound $D$ is true iff the depth of $\pi$ is at
    most $D$. -/)]
theorem depthOk_iff {D : ℕ} {π : Derivation V} : depthOk D π = true ↔ Derivation.depth π ≤ D := by
  simp [depthOk, Derivation.depth_le_iff, Sequent.depth_le_iff]

end Verifier

/-- The clause sequents of a CNF with numbers as variables. -/
@[blueprint "uni:raw-cnf-clause-sequents"
  (statement := /-- For a CNF $G$ with numbers as variables, the list of the sequents
    $\Rightarrow\ell_1,\dots,\ell_k$ of its clauses (as for a CNF over $\{0,\dots,n-1\}$). -/)]
def RawCNF.clauseSequents (G : RawCNF) : List (Sequent ℕ) := G.map fun C => [] ⟹ ofClause C

namespace Verifier

/-- A variable below `n` is kept, a variable `≥ n` is replaced by `⊤`. Used only through
`rangeOk`, which asks that this changes nothing: no statement depends on the value `⊤`. -/
@[blueprint "uni:verifier-clamp-var"
  (statement := /-- For numbers $n,v$: the formula $x_v$ if $v<n$, and $\top$ otherwise. -/)]
def clampVar (n v : ℕ) : Formula ℕ := if v < n then var v else top

/-- Every variable of the lines is below `n`: clamping changes no line. -/
@[blueprint "uni:verifier-range-ok"
  (statement := /-- Every line of $\pi$ is unchanged by the substitution
    $v\mapsto\mathrm{clamp}_n(v)$, i.e. every variable of $\pi$ is below $n$. -/)]
def rangeOk (n : ℕ) (π : Derivation ℕ) : Bool :=
  π.all fun S => decide (S.subst (clampVar n) = S)

/-- **The verifier.** `π` is a derivation from the clause sequents of `G`, its last line is the
empty sequent, every formula has depth at most `D`, every variable is below `n`. -/
@[blueprint "uni:verifier-accept"
  (statement := /-- The \emph{verifier} $\mathrm{accept}(D,n,G,\pi)$, for numbers $D,n$, a CNF
    $G$ with numbers as variables and a list $\pi$ of sequents over $\mathbb N$: it is true iff
    $\mathrm{check}(H_G,\pi)$ for the list $H_G$ of the clause sequents of $G$, the last line
    of $\pi$ is the empty sequent, every formula of $\pi$ has depth at most $D$, and every
    variable of $\pi$ is below $n$. -/)]
def accept (D n : ℕ) (G : RawCNF) (π : Derivation ℕ) : Bool :=
  check G.clauseSequents π && lastEmpty π && depthOk D π && rangeOk n π

/-! ### The verifier accepts exactly the erased refutations -/

/-- The variable `v` of `Fin n` if `v < n`, and `⊤` otherwise. -/
@[blueprint "uni:verifier-lift-var"
  (statement := /-- For numbers $n,v$: the variable $v$ of $\{0,\dots,n-1\}$ if $v<n$, and
    $\top$ otherwise. -/)]
def liftVar (n v : ℕ) : Formula (Fin n) := if h : v < n then var ⟨v, h⟩ else top

/-- Erasing the lifted variable gives the clamped variable. -/
@[blueprint "uni:verifier-ren-lift-var"
  (statement := /-- Erasing the variables of $\mathrm{lift}_n(v)$ gives $\mathrm{clamp}_n(v)$. -/)]
theorem ren_liftVar (n v : ℕ) : (liftVar n v).ren Fin.val = clampVar n v := by
  unfold liftVar clampVar
  split_ifs <;> simp [Formula.ren]

/-- The lift of an erased variable is the variable. -/
@[blueprint "uni:verifier-lift-var-val"
  (statement := /-- For $v<n$, $\mathrm{lift}_n(v)=x_v$. -/)]
theorem liftVar_val {n : ℕ} (v : Fin n) : liftVar n v.val = var v := by
  simp [liftVar]

/-- Lifting undoes the erasure of a formula. -/
@[blueprint "uni:verifier-subst-lift-var-ren"
  (statement := /-- For a formula $A$ over $\{0,\dots,n-1\}$, substituting $\mathrm{lift}_n$
    into the erasure of $A$ gives $A$. -/)]
theorem subst_liftVar_ren {n : ℕ} (A : Formula (Fin n)) :
    (A.ren Fin.val).subst (liftVar n) = A := by
  rw [Formula.subst_ren]
  simp only [liftVar_val]
  exact Formula.ren_id A

/-- The clause sequents of the erased CNF are the erased clause sequents. -/
@[blueprint "uni:raw-cnf-clause-sequents-erase"
  (statement := /-- The clause sequents of the erasure of a CNF $F$ are the erasures of the
    clause sequents of $F$. -/)]
theorem clauseSequents_erase {n : ℕ} (F : CNF n) :
    F.erase.clauseSequents = F.clauseSequents.map (Sequent.ren Fin.val) := by
  simp [RawCNF.clauseSequents, CNF.erase, CNF.clauseSequents, Clause.toSequent,
    Function.comp_def]

/-- Clamping changes no erased sequent. -/
@[blueprint "uni:verifier-subst-clamp-var-ren"
  (statement := /-- For a sequent $S$ over $\{0,\dots,n-1\}$, the substitution
    $\mathrm{clamp}_n$ does not change the erasure of $S$. -/)]
theorem subst_clampVar_ren {n : ℕ} (S : Sequent (Fin n)) :
    (S.ren Fin.val).subst (clampVar n) = S.ren Fin.val := by
  rw [Sequent.ren_eq_subst, Sequent.subst_subst]
  congr 1
  funext v
  simp [clampVar, v.isLt]

/-- **Soundness of the verifier**: an accepted list is the erasure of the lines of a refutation
of depth at most `D`. -/
@[blueprint "uni:verifier-accept-sound"
  (statement := /-- If $\mathrm{accept}(D,n,G,\pi)$ for the clauses $G$ of a CNF $F$ over
    $\{0,\dots,n-1\}$ with numbers as variables, then $\pi$ is the erasure of the lines of a
    PTK refutation of $F$ of depth at most $D$. -/)]
theorem accept_sound {D n : ℕ} {F : CNF n} {π : Derivation ℕ}
    (h : accept D n F.erase π = true) :
    ∃ ρ : Refutation F, ρ.depth ≤ D ∧ Derivation.erase ρ.lines = π := by
  simp only [accept, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hl⟩, hd⟩, hr⟩ := h
  have hπ := check_iff.1 hc
  have hl' := lastEmpty_iff.1 hl
  have hr' : ∀ S ∈ π, S.subst (clampVar n) = S := by
    simpa [rangeOk] using hr
  have herase : Derivation.erase (π.map (Sequent.subst (liftVar n))) = π := by
    rw [Derivation.erase, Derivation.ren, List.map_map]
    refine (List.map_congr_left fun S hS => ?_).trans (List.map_id π)
    change (S.subst (liftVar n)).ren Fin.val = S
    rw [Sequent.ren_eq_subst, Sequent.subst_subst]
    conv_rhs => rw [← hr' S hS]
    congr 1
    funext v
    rw [← ren_liftVar, Formula.ren]
  have hder : IsDerivation F.hyps (π.map (Sequent.subst (liftVar n))) := by
    refine (IsDerivation.subst (liftVar n) hπ).mono ?_
    rintro _ ⟨H, hH, rfl⟩
    simp only [Set.mem_ofPred_eq, clauseSequents_erase, List.mem_map] at hH
    obtain ⟨T, hT, rfl⟩ := hH
    obtain ⟨Γ, Δ⟩ := T
    simpa [CNF.hyps, Sequent.ren_mk, List.map_map, Function.comp_def, subst_liftVar_ren] using hT
  refine ⟨⟨π.map (Sequent.subst (liftVar n)), hder, ?_⟩, ?_, herase⟩
  · rw [List.getLast?_map, hl']
    rfl
  · rw [Refutation.depth, ← Derivation.depth_ren Fin.val]
    change Derivation.depth (Derivation.erase _) ≤ D
    rw [herase]
    exact depthOk_iff.1 hd

/-- **Completeness of the verifier**: the erasure of the lines of every refutation of depth at
most `D` is accepted. -/
@[blueprint "uni:verifier-accept-complete"
  (statement := /-- The erasure of the lines of every PTK refutation of a CNF $F$ over
    $\{0,\dots,n-1\}$ of depth at most $D$ is accepted: $\mathrm{accept}(D,n,G,\pi)$ with $G$
    the clauses of $F$ with numbers as variables. -/)]
theorem accept_erase {D n : ℕ} {F : CNF n} (ρ : Refutation F) (hD : ρ.depth ≤ D) :
    accept D n F.erase (Derivation.erase ρ.lines) = true := by
  simp only [accept, Bool.and_eq_true]
  refine ⟨⟨⟨check_iff.2 ?_, lastEmpty_iff.2 ?_⟩, depthOk_iff.2 ?_⟩, ?_⟩
  · refine (IsDerivation.subst (fun v => var v.val) ρ.isDerivation).mono ?_
    rintro _ ⟨H, hH, rfl⟩
    simp only [Set.mem_ofPred_eq, clauseSequents_erase, List.mem_map]
    exact ⟨H, hH, rfl⟩
  · rw [Derivation.erase, Derivation.ren, List.getLast?_map, ρ.last_empty]
    rfl
  · rw [Derivation.erase, Derivation.depth_ren]
    exact hD
  · simp only [rangeOk, List.all_eq_true, decide_eq_true_eq, Derivation.erase,
      Derivation.ren, List.mem_map]
    rintro _ ⟨S, -, rfl⟩
    exact subst_clampVar_ren S

/-- **The verifier accepts exactly the erased refutations of depth at most `D`.** -/
@[blueprint "uni:verifier-accept-iff"
  (statement := /-- For a CNF $F$ over $\{0,\dots,n-1\}$, $G$ its clauses with numbers as
    variables, and a list $\pi$ of sequents over $\mathbb N$: $\mathrm{accept}(D,n,G,\pi)$ is
    true iff $\pi$ is the erasure (variables written as numbers) of the lines of a PTK
    refutation of $F$ of depth at most $D$. -/)]
theorem accept_iff {D n : ℕ} {F : CNF n} {π : Derivation ℕ} :
    accept D n F.erase π = true ↔
      ∃ ρ : Refutation F, ρ.depth ≤ D ∧ Derivation.erase ρ.lines = π :=
  ⟨accept_sound, fun ⟨ρ, hD, hρ⟩ => hρ ▸ accept_erase ρ hD⟩

end Verifier

end TC0SubExp
