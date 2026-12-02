import TC0SubExp.Proof.Threshold
import TC0SubExp.Uniform.Pilot.Compose

/-!
# The monotonicity part of `Proof/Threshold.lean` as packs (pilot U0, part P1)

The statements `PTK.DerivesAll.cons`, `PTK.DerivesAll.step`, `PTK.Derives.thr_succ_le` and
`PTK.Derives.thr_mono` of `TC0SubExp/Proof/Threshold.lean` with their derivations named, and
everything they depend on in that file (the budget forms of the combinators, the constants, the
dag-like induction `derivesAll_thrMono`, the induction `thr_add_le`). The conventions are those
of `Compose.lean` (`X.pack`, `X.gen`, `PTK.Realizes.X`, an `example` that recovers the statement
of the library). This file tests the designs that `Compose.lean` does not need:

* **Simultaneous derivations.** `DerivesAll hyps d s Ps` is `∃ π, RealizesAll π hyps d s Ps`
  by definition. A family of derivations `∀ Q ∈ Qs, Derives … Q` is realized by a function
  `σ` on a list of indices `l` with `Qs = l.map f` (`RealizesAll.step`); the generator is
  `π ++ l.flatMap σ`, and Lean finds `σ` by unification when the proof of the family starts
  with `intro i hi`. The library's proofs choose the index from a proof of membership
  (`obtain ⟨i, hi, rfl⟩ := exists_of_mem_monoList hQ`); these lines are replaced.
* **One sequent out of a simultaneous derivation** (`DerivesAll.derives`): the generator is
  `Derivation.upTo` (truncation after the first occurrence, same bounds), which needs decidable
  equality of the variables.
* **Case distinctions on the data.** `cases j` becomes a definition by cases with one
  synthesized generator per case (`thrMonoStep.pack`); `rcases Nat.lt_or_ge …` becomes
  `if h : … then ⟨_, …⟩ else ⟨_, …⟩` (`thrSuccLe.pack`, `thrMono.pack`); a witness obtained
  from an existence statement (`obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h`) becomes a term
  (`j - i`).
* **Recursive generators.** `derivesAllThrMono.pack` (structural recursion on a list) and
  `thrAddLe.pack` (recursion on a number); the induction hypothesis is the property of the
  recursive call.
* **Rules whose instance contains a proof** (`Rule.bot j As h`): the budget forms
  `Realizes.rule₀_le`, `rule₁_le`, `rule₂_le` take the rule instance as a hypothesis and have
  the generators `[S]`, `π ++ [S]`, `π₁ ++ π₂ ++ [S]`, written by hand.
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {π π' π₁ π₂ : Derivation V} {S P : Sequent V}
  {d d' s s' s₁ s₂ t L : ℕ} {A B : Formula V} {Γ Δ Γ' Δ' Γ₁ Γ₂ Δ₁ Δ₂ : List (Formula V)}
  {Ps Qs : List (Sequent V)}

/-! ### Simultaneous derivations: the primitives (written by hand) -/

@[blueprint "uni:derives-all-iff-realizes-all"
  (statement := /-- $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ for a list $L$ of sequents holds iff
    some list of lines realizes it (by definition). -/)]
theorem derivesAll_iff_exists_realizesAll :
    DerivesAll hyps d s Ps ↔ ∃ π, RealizesAll π hyps d s Ps := Iff.rfl

/-- A simultaneous derivation that exists has a realizer. -/
theorem DerivesAll.exists_realizesAll (h : DerivesAll hyps d s Ps) :
    ∃ π, RealizesAll π hyps d s Ps := h

/-- A realized simultaneous derivation exists. -/
theorem RealizesAll.derivesAll (h : RealizesAll π hyps d s Ps) : DerivesAll hyps d s Ps :=
  ⟨π, h⟩

/-- `PTK.derivesAll_nil` from the primitive `realizesAll_nil`. -/
example : DerivesAll hyps d 0 [] := (realizesAll_nil (hyps := hyps) (d := d)).derivesAll

example : type_of% @DerivesAll.mono_bounds.{u} := fun h hd hs =>
  let ⟨_, h⟩ := h.exists_realizesAll
  (h.mono_bounds hd hs).derivesAll

/-- One more sequent in a simultaneous derivation (`PTK.DerivesAll.cons`): the generator is the
concatenation. The proof is the library's, with the two `obtain`s on the realizers. -/
@[blueprint "uni:realizes-all-cons"
  (statement := /-- If $\pi$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$ and $\pi'$
    realizes $\mathsf{PTK}[d,t]\vdash_{\mathcal H}P$, then the concatenation $\pi\pi'$ realizes
    $\mathsf{PTK}[d,s+t]\vdash_{\mathcal H}(P,L)$. -/)]
theorem RealizesAll.cons (h : RealizesAll π hyps d s Ps) (hP : Realizes π' hyps d t P) :
    RealizesAll (π ++ π') hyps d (s + t) (P :: Ps) := by
  obtain ⟨hπ, hmem, hd, hs⟩ := h
  obtain ⟨hπ', hl, hd', hs'⟩ := hP
  refine ⟨hπ.append hπ', ?_, ?_, ?_⟩
  · intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact List.mem_append_right _ (List.mem_of_getLast? hl)
    · exact List.mem_append_left _ (hmem Q hQ)
  · rw [Derivation.depth_append]
    exact max_le hd hd'
  · rw [Derivation.size_append]
    exact Nat.add_le_add hs hs'

example : type_of% @DerivesAll.cons.{u} := fun h hP =>
  let ⟨_, h⟩ := h.exists_realizesAll
  let ⟨_, hP⟩ := hP.exists_realizes
  (h.cons hP).derivesAll

/-- One level of a dag-like induction (`PTK.DerivesAll.step`), for a family indexed by a list
`l`: the generator is the derivation of the lower level followed by the derivations
`σ i`, `i ∈ l`. -/
@[blueprint "uni:realizes-all-step"
  (statement := /-- Let $\pi$ realize $\mathsf{PTK}[d,s]\vdash_{\mathcal H}L$, let $l$ be a list
    of indices, $f$ a map from indices to sequents and $\sigma$ a map from indices to lists of
    lines such that $\sigma(i)$ realizes $\mathsf{PTK}[d,t]\vdash_{\mathcal H\cup L}f(i)$ for
    every $i\in l$. Then $\pi$ followed by the $\sigma(i)$, $i\in l$, realizes
    $\mathsf{PTK}[d,\ s+|l|\cdot t]\vdash_{\mathcal H}(f(i))_{i\in l}$. -/)]
theorem RealizesAll.step {ι : Type*} {l : List ι} {f : ι → Sequent V} {σ : ι → Derivation V}
    (h : RealizesAll π hyps d s Ps)
    (hQ : ∀ i ∈ l, Realizes (σ i) (hyps ∪ {P | P ∈ Ps}) d t (f i)) :
    RealizesAll (π ++ l.flatMap σ) hyps d (s + l.length * t) (l.map f) :=
  h.chain (realizesAll_flatMap_const l hQ)

/-- `PTK.DerivesAll.step` from `RealizesAll.step`: the realizers of the family are chosen (in a
proposition), the index list is the list of sequents itself. -/
example : type_of% @DerivesAll.step.{u} := fun {_ hyps d s t Ps Qs} h hQ => by
  obtain ⟨π, hπ⟩ := h.exists_realizesAll
  have hex : ∀ Q, ∃ ρ, Q ∈ Qs → Realizes ρ (hyps ∪ {P | P ∈ Ps}) d t (id Q) := fun Q => by
    by_cases hQ' : Q ∈ Qs
    · exact (hQ Q hQ').imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hQ'⟩
  choose σ hσ using hex
  simpa using (hπ.step hσ).derivesAll

/-- `PTK.DerivesAll.derives` from the primitive `RealizesAll.realizes_upTo`. -/
example : type_of% @DerivesAll.derives.{u} := fun h hP => by
  classical
  obtain ⟨π, hπ⟩ := h.exists_realizesAll
  exact (hπ.realizes_upTo hP).derives

/-! ### Budget forms of the combinators -/

/-- A hypothesis with a budget (`PTK.Derives.hyp_le`). -/
def hypLe.pack (S : Sequent V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d L : ℕ}, S ∈ hyps → S.depth ≤ d →
      S.size ≤ L → Realizes ρ hyps d L S} :=
  ⟨_, fun h hd hL => (Realizes.of_hyp h).mono_bounds hd hL⟩

/-- The generator of `hypLe.pack`. -/
def hypLe.gen (S : Sequent V) : Derivation V := (hypLe.pack S).1

theorem Realizes.hyp_le (h : S ∈ hyps) (hd : S.depth ≤ d) (hL : S.size ≤ L) :
    Realizes (hypLe.gen S) hyps d L S :=
  (hypLe.pack S).2 h hd hL

example : type_of% @Derives.hyp_le.{u} := fun h hd hL => (Realizes.hyp_le h hd hL).derives

/-- An initial sequent with a budget (`PTK.Derives.rule₀_le`). The rule instance is a
hypothesis; the generator `[S]` is written by hand. -/
def rule₀Le.pack (S : Sequent V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d L : ℕ} (r : Rule V), r.premises = [] →
      r.conclusion = S → S.depth ≤ d → S.size ≤ L → Realizes ρ hyps d L S} :=
  ⟨[S], fun r hr hc hd hL => by
    subst hc
    exact (Realizes.of_rule₀ r hr).mono_bounds hd hL⟩

/-- The generator of `rule₀Le.pack`: one line. -/
def rule₀Le.gen (S : Sequent V) : Derivation V := (rule₀Le.pack S).1

theorem Realizes.rule₀_le (r : Rule V) (hr : r.premises = []) (hc : r.conclusion = S)
    (hd : S.depth ≤ d) (hL : S.size ≤ L) : Realizes (rule₀Le.gen S) hyps d L S :=
  (rule₀Le.pack S).2 r hr hc hd hL

example : type_of% @Derives.rule₀_le.{u} := fun r hr hc hd hL =>
  (Realizes.rule₀_le r hr hc hd hL).derives

/-- A rule with one premise and a budget (`PTK.Derives.rule₁_le`). The rule instance is a
hypothesis; the generator `π ++ [S]` is written by hand. -/
def rule₁Le.pack (S : Sequent V) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s L : ℕ} {P : Sequent V} (r : Rule V),
      r.premises = [P] → r.conclusion = S → Realizes π hyps d s P → S.depth ≤ d → S.size ≤ L →
      Realizes ρ hyps d (s + L) S} :=
  ⟨π ++ [S], fun r hr hc h hd hL => by
    subst hc
    exact (Realizes.of_rule₁ r hr h).mono_bounds (max_le le_rfl hd) (Nat.add_le_add_left hL _)⟩

/-- The generator of `rule₁Le.pack`: the derivation of the premise, then one line. -/
def rule₁Le.gen (S : Sequent V) (π : Derivation V) : Derivation V := (rule₁Le.pack S π).1

theorem Realizes.rule₁_le (r : Rule V) (hr : r.premises = [P]) (hc : r.conclusion = S)
    (h : Realizes π hyps d s P) (hd : S.depth ≤ d) (hL : S.size ≤ L) :
    Realizes (rule₁Le.gen S π) hyps d (s + L) S :=
  (rule₁Le.pack S π).2 r hr hc h hd hL

example : type_of% @Derives.rule₁_le.{u} := fun r hr hc h hd hL =>
  let ⟨_, h⟩ := h.exists_realizes
  (Realizes.rule₁_le r hr hc h hd hL).derives

/-- A rule with two premises and a budget (`PTK.Derives.rule₂_le`). The rule instance is a
hypothesis; the generator `π₁ ++ π₂ ++ [S]` is written by hand. -/
def rule₂Le.pack (S : Sequent V) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ L : ℕ} {P₁ P₂ : Sequent V}
      (r : Rule V), r.premises = [P₁, P₂] → r.conclusion = S → Realizes π₁ hyps d s₁ P₁ →
      Realizes π₂ hyps d s₂ P₂ → S.depth ≤ d → S.size ≤ L →
      Realizes ρ hyps d (s₁ + s₂ + L) S} :=
  ⟨π₁ ++ π₂ ++ [S], fun r hr hc h₁ h₂ hd hL => by
    subst hc
    exact (Realizes.of_rule₂ r hr h₁ h₂).mono_bounds (max_le le_rfl hd)
      (Nat.add_le_add_left hL _)⟩

/-- The generator of `rule₂Le.pack`: the derivations of the premises, then one line. -/
def rule₂Le.gen (S : Sequent V) (π₁ π₂ : Derivation V) : Derivation V :=
  (rule₂Le.pack S π₁ π₂).1

theorem Realizes.rule₂_le (r : Rule V) {P₁ P₂ : Sequent V} (hr : r.premises = [P₁, P₂])
    (hc : r.conclusion = S) (h₁ : Realizes π₁ hyps d s₁ P₁) (h₂ : Realizes π₂ hyps d s₂ P₂)
    (hd : S.depth ≤ d) (hL : S.size ≤ L) :
    Realizes (rule₂Le.gen S π₁ π₂) hyps d (s₁ + s₂ + L) S :=
  (rule₂Le.pack S π₁ π₂).2 r hr hc h₁ h₂ hd hL

example : type_of% @Derives.rule₂_le.{u} := fun r _ _ hr hc h₁ h₂ hd hL =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (Realizes.rule₂_le r hr hc h₁ h₂ hd hL).derives

/-- Weakening with a budget (`PTK.Derives.weaken_le`). -/
def weakenLe.pack (Γ Δ Γ' Δ' : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s L : ℕ}, Realizes π hyps d s (Γ ⟹ Δ) →
      Γ ⊆ Γ' → Δ ⊆ Δ' → Sequent.depth (Γ' ⟹ Δ') ≤ d → Sequent.size (Γ' ⟹ Δ') ≤ L →
      Realizes ρ hyps d (s + L) (Γ' ⟹ Δ')} :=
  ⟨_, fun {_ _ s _} h hΓ hΔ hd hL =>
    (h.weaken_of_depth_le hΓ hΔ hd).mono_bounds le_rfl (Nat.add_le_add_left hL s)⟩

/-- The generator of `weakenLe.pack`. -/
def weakenLe.gen (Γ Δ Γ' Δ' : List (Formula V)) (π : Derivation V) : Derivation V :=
  (weakenLe.pack Γ Δ Γ' Δ' π).1

theorem Realizes.weaken_le (h : Realizes π hyps d s (Γ ⟹ Δ)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
    (hd : Sequent.depth (Γ' ⟹ Δ') ≤ d) (hL : Sequent.size (Γ' ⟹ Δ') ≤ L) :
    Realizes (weakenLe.gen Γ Δ Γ' Δ' π) hyps d (s + L) (Γ' ⟹ Δ') :=
  (weakenLe.pack Γ Δ Γ' Δ' π).2 h hΓ hΔ hd hL

example : type_of% @Derives.weaken_le.{u} := fun h hΓ hΔ hd hL =>
  let ⟨_, h⟩ := h.exists_realizes
  (h.weaken_le hΓ hΔ hd hL).derives

/-- Cut with contexts and a budget (`PTK.Derives.cut_le`). -/
def cutLe.pack (A : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ L : ℕ},
      Realizes π₁ hyps d s₁ (Γ₁ ⟹ A :: Δ₁) → Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ Δ₂) →
      Γ₁ ⊆ Γ → Γ₂ ⊆ Γ → Δ₁ ⊆ Δ → Δ₂ ⊆ Δ → Sequent.depth (Γ ⟹ Δ) ≤ d →
      Sequent.size (Γ ⟹ Δ) ≤ L → A.size ≤ L → Realizes ρ hyps d (s₁ + s₂ + 5 * L) (Γ ⟹ Δ)} :=
  ⟨_, fun h₁ h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hd hL hA =>
    (h₁.cut_of_subset h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂).mono_bounds (max_le le_rfl hd) (by omega)⟩

/-- The generator of `cutLe.pack`. -/
def cutLe.gen (A : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) :
    Derivation V :=
  (cutLe.pack A Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ π₁ π₂).1

theorem Realizes.cut_le (h₁ : Realizes π₁ hyps d s₁ (Γ₁ ⟹ A :: Δ₁))
    (h₂ : Realizes π₂ hyps d s₂ (A :: Γ₂ ⟹ Δ₂)) (hΓ₁ : Γ₁ ⊆ Γ) (hΓ₂ : Γ₂ ⊆ Γ) (hΔ₁ : Δ₁ ⊆ Δ)
    (hΔ₂ : Δ₂ ⊆ Δ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) (hL : Sequent.size (Γ ⟹ Δ) ≤ L)
    (hA : A.size ≤ L) :
    Realizes (cutLe.gen A Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ π₁ π₂) hyps d (s₁ + s₂ + 5 * L) (Γ ⟹ Δ) :=
  (cutLe.pack A Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ π₁ π₂).2 h₁ h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hd hL hA

example : type_of% @Derives.cut_le.{u} := fun h₁ h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hd hL hA =>
  let ⟨_, h₁⟩ := h₁.exists_realizes
  let ⟨_, h₂⟩ := h₂.exists_realizes
  (h₁.cut_le h₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hd hL hA).derives

/-! ### Constants -/

/-- `⟹ thr 0 As` (`PTK.Derives.thr_zero`). -/
def thrZero.pack (As : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList As + 1) (sizeList As + 2) ([] ⟹ [thr 0 As])} :=
  ⟨_, Realizes.rule₀_le (.top As) rfl rfl (by seq_arith) (by seq_arith)⟩

/-- The generator of `thrZero.pack`. -/
def thrZero.gen (As : List (Formula V)) : Derivation V := (thrZero.pack As).1

theorem Realizes.thr_zero (As : List (Formula V)) :
    Realizes (thrZero.gen As) hyps (depthList As + 1) (sizeList As + 2) ([] ⟹ [thr 0 As]) :=
  (thrZero.pack As).2

example : type_of% @Derives.thr_zero.{u} := fun As => (Realizes.thr_zero As).derives

/-- `thr j As ⟹` for `j` above the fan-in (`PTK.Derives.thr_of_length_lt`). -/
def thrOfLengthLt.pack (As : List (Formula V)) (j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, As.length < j →
      Realizes ρ hyps (depthList As + 1) (sizeList As + 2) ([thr j As] ⟹ [])} :=
  ⟨_, fun h => Realizes.rule₀_le (.bot j As h) rfl rfl (by seq_arith) (by seq_arith)⟩

/-- The generator of `thrOfLengthLt.pack`. -/
def thrOfLengthLt.gen (As : List (Formula V)) (j : ℕ) : Derivation V :=
  (thrOfLengthLt.pack As j).1

theorem Realizes.thr_of_length_lt {As : List (Formula V)} {j : ℕ} (h : As.length < j) :
    Realizes (thrOfLengthLt.gen As j) hyps (depthList As + 1) (sizeList As + 2)
      ([thr j As] ⟹ []) :=
  (thrOfLengthLt.pack As j).2 h

example : type_of% @Derives.thr_of_length_lt.{u} := fun h =>
  (Realizes.thr_of_length_lt h).derives

/-- `thr (j + 1) [] ⟹` (`PTK.Derives.thr_succ_nil`). -/
def thrSuccNil.pack (j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps 1 2 ([thr (j + 1) ([] : List (Formula V))] ⟹ [])} :=
  ⟨_, fun {hyps} =>
    (Realizes.thr_of_length_lt (hyps := hyps) (As := []) (j := j + 1) (by simp)).mono_bounds
      (by seq_arith) (by seq_arith)⟩

/-- The generator of `thrSuccNil.pack`. -/
def thrSuccNil.gen (j : ℕ) : Derivation V := (thrSuccNil.pack j).1

theorem Realizes.thr_succ_nil (j : ℕ) :
    Realizes (thrSuccNil.gen j) hyps 1 2 ([thr (j + 1) ([] : List (Formula V))] ⟹ []) :=
  (thrSuccNil.pack j).2

example : type_of% @Derives.thr_succ_nil.{u} := fun j => (Realizes.thr_succ_nil j).derives

/-! ### Monotonicity in the index -/

/-- The monotonicity sequent of the empty list (`PTK.thrMono_nil`). -/
def thrMonoNil.pack (i : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps 1 6 (monoSeq ([] : List (Formula V)) i)} :=
  ⟨_, fun {hyps} => by
    have h0 : Realizes _ hyps 1 3 ([thr (i + 1) ([] : List (Formula V))] ⟹ []) :=
      (Realizes.thr_succ_nil i).mono_bounds le_rfl (by omega)
    exact h0.weaken_le (L := 3) (List.Subset.refl _) (List.nil_subset _) (by seq_arith)
      (by seq_arith)⟩

/-- The generator of `thrMonoNil.pack`. -/
def thrMonoNil.gen (i : ℕ) : Derivation V := (thrMonoNil.pack i).1

theorem Realizes.thrMono_nil (i : ℕ) :
    Realizes (thrMonoNil.gen i) hyps 1 6 (monoSeq ([] : List (Formula V)) i) :=
  (thrMonoNil.pack i).2

example : type_of% @thrMono_nil.{u} := fun i => (Realizes.thrMono_nil i).derives

/-- Monotonicity, one more argument (`PTK.thrMono_step`). The case distinction `cases j` of the
library is the definition by cases; each case has its own generator. -/
def thrMonoStep.pack (A : Formula V) (As : List (Formula V)) : (j : ℕ) →
    {ρ : Derivation V // ∀ {H : Set (Sequent V)}, (∀ i, i ≤ j → monoSeq As i ∈ H) →
      Realizes ρ H (depthList (A :: As) + 1) (16 * (2 * sizeList (A :: As) + 3))
        (monoSeq (A :: As) j)}
  | 0 => ⟨_, fun {H} _ => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
    have h0 : Realizes _ H D L ([] ⟹ [thr 0 (A :: As)]) :=
      Realizes.rule₀_le (.top (A :: As)) rfl rfl (by seq_arith) (by seq_arith)
    have h1 : Realizes _ H D (L + L) ([thr (0 + 1) (A :: As)] ⟹ [thr 0 (A :: As)]) :=
      h0.weaken_le (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact h1.mono_bounds (by seq_arith) (by seq_arith)⟩
  | j + 1 => ⟨_, fun {H} hH => by
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * sizeList (A :: As) + 3 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = depthList (A :: As) + 1 := ⟨_, rfl⟩
    have e0 : Realizes _ H D L ([thr (j + 1 + 1) As] ⟹ [thr (j + 1) As]) :=
      Realizes.hyp_le (hH (j + 1) le_rfl) (by seq_arith) (by seq_arith)
    have e1 : Realizes _ H D L ([thr (j + 1) As] ⟹ [thr j As]) :=
      Realizes.hyp_le (hH j (Nat.le_succ j)) (by seq_arith) (by seq_arith)
    have p1 : Realizes _ H D (L + L) ([thr (j + 1 + 1) As] ⟹ [A, thr (j + 1) As]) :=
      e0.weaken_le (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
    have p2 : Realizes _ H D (L + L + 5 * L) ([thr (j + 1 + 1) As] ⟹ [thr j As]) :=
      e0.cut_le (Γ₁ := [thr (j + 1 + 1) As]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr j As]) e1
        (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _)
        (by seq_arith) (by seq_arith) (by seq_arith)
    have a : Realizes _ H D (L + L + (L + L + 5 * L) + L)
        ([thr (j + 1 + 1) As] ⟹ [thr (j + 1) (A :: As)]) :=
      Realizes.rule₂_le (.thrR j A As [thr (j + 1 + 1) As] []) rfl rfl p1 p2 (by seq_arith)
        (by seq_arith)
    have q0 : Realizes _ H D L ([A] ⟹ [A]) :=
      Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    have q1 : Realizes _ H D (L + L) ([A, thr (j + 1) As] ⟹ [A, thr (j + 1) As]) :=
      q0.weaken_le (by simp) (by simp) (by seq_arith) (by seq_arith)
    have q2 : Realizes _ H D (L + L) ([A, thr (j + 1) As] ⟹ [thr j As]) :=
      e1.weaken_le (by simp) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have b : Realizes _ H D (L + L + (L + L) + L)
        ([A, thr (j + 1) As] ⟹ [thr (j + 1) (A :: As)]) :=
      Realizes.rule₂_le (.thrR j A As [A, thr (j + 1) As] []) rfl rfl q1 q2 (by seq_arith)
        (by seq_arith)
    have c : Realizes _ H D (L + L + (L + L + 5 * L) + L + (L + L + (L + L) + L) + L)
        ([thr (j + 1 + 1) (A :: As)] ⟹ [thr (j + 1) (A :: As)]) :=
      Realizes.rule₂_le (.thrL (j + 1) A As [] [thr (j + 1) (A :: As)]) rfl rfl a b
        (by seq_arith) (by seq_arith)
    exact c.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `thrMonoStep.pack`. -/
def thrMonoStep.gen (A : Formula V) (As : List (Formula V)) (j : ℕ) : Derivation V :=
  (thrMonoStep.pack A As j).1

theorem Realizes.thrMono_step {H : Set (Sequent V)} (A : Formula V) (As : List (Formula V))
    (j : ℕ) (hH : ∀ i, i ≤ j → monoSeq As i ∈ H) :
    Realizes (thrMonoStep.gen A As j) H (depthList (A :: As) + 1)
      (16 * (2 * sizeList (A :: As) + 3)) (monoSeq (A :: As) j) :=
  (thrMonoStep.pack A As j).2 hH

example : type_of% @thrMono_step.{u} := fun A As j hH =>
  (Realizes.thrMono_step A As j hH).derives

/-- Monotonicity, all indices at once (`PTK.derivesAll_thrMono`): a structural recursion on the
list. The family of each level is indexed by `List.range J`; its generators are found by
unification. -/
def derivesAllThrMono.pack : (As : List (Formula V)) → (J : ℕ) →
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      RealizesAll ρ hyps (depthList As + 1)
        ((As.length + 1) * (J * (16 * (2 * sizeList As + 3)))) (monoList As J)}
  | [], J => ⟨_, fun {hyps} => by
    apply ((realizesAll_nil (hyps := hyps) (d := depthList ([] : List (Formula V)) + 1)).step
      (l := List.range J) (f := monoSeq []) (t := 6) ?_).mono_bounds le_rfl ?_
    rotate_left
    · intro i _
      exact (Realizes.thrMono_nil i).mono_bounds (by seq_arith) le_rfl
    · rw [List.length_range]
      seq_arith⟩
  | A :: As, J => ⟨_, fun {hyps} => by
    apply (((derivesAllThrMono.pack As J).2.mono_bounds ?_ le_rfl).step (l := List.range J)
      (f := monoSeq (A :: As)) (t := 16 * (2 * sizeList (A :: As) + 3)) ?_).mono_bounds le_rfl ?_
    rotate_left
    · seq_arith
    · intro i hi
      exact Realizes.thrMono_step A As i fun k hk =>
        Or.inr (mem_monoList (lt_of_le_of_lt hk (List.mem_range.1 hi)))
    · rw [List.length_range]
      exact thrMono_size_step As.length J (sizeList (A :: As)) (sizeList As) (by seq_arith)⟩

/-- The generator of `derivesAllThrMono.pack`. -/
def derivesAllThrMono.gen (As : List (Formula V)) (J : ℕ) : Derivation V :=
  (derivesAllThrMono.pack As J).1

theorem realizesAll_thrMono (As : List (Formula V)) (J : ℕ) :
    RealizesAll (derivesAllThrMono.gen As J) hyps (depthList As + 1)
      ((As.length + 1) * (J * (16 * (2 * sizeList As + 3)))) (monoList As J) :=
  (derivesAllThrMono.pack As J).2

example : type_of% @derivesAll_thrMono.{u} := fun As J =>
  (realizesAll_thrMono As J).derivesAll

/-- The unfolding equations of the recursive generator hold by `rfl`. -/
theorem derivesAllThrMono.gen_nil (J : ℕ) :
    derivesAllThrMono.gen ([] : List (Formula V)) J =
      [] ++ (List.range J).flatMap fun i => thrMonoNil.gen i := rfl

theorem derivesAllThrMono.gen_cons (A : Formula V) (As : List (Formula V)) (J : ℕ) :
    derivesAllThrMono.gen (A :: As) J =
      derivesAllThrMono.gen As J ++ (List.range J).flatMap fun i => thrMonoStep.gen A As i :=
  rfl

/-- Monotonicity in the index, one step (`PTK.Derives.thr_succ_le`). The case distinction of
the library is an `if` on the data; the sequent is taken out of the simultaneous derivation by
truncation, which needs decidable equality. -/
def thrSuccLe.pack [DecidableEq V] (As : List (Formula V)) (j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList As + 1) (48 * (sizeList As + 1) ^ 3)
        ([thr (j + 1) As] ⟹ [thr j As])} :=
  if hj : j < As.length then
    ⟨_, fun {hyps} => by
      have h := (realizesAll_thrMono (hyps := hyps) As (j + 1)).realizes_upTo
        (mem_monoList (As := As) (Nat.lt_succ_self j))
      exact h.mono_bounds le_rfl (thrMono_size_le hj (length_le_sizeList As))⟩
  else
    ⟨_, fun {hyps} => by
      have hj := Nat.le_of_not_lt hj
      have h0 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 3)
          ([thr (j + 1) As] ⟹ []) :=
        (Realizes.thr_of_length_lt (Nat.lt_succ_of_le hj)).mono_bounds le_rfl (by omega)
      have h1 := h0.weaken_le (L := 2 * sizeList As + 3) (Γ' := [thr (j + 1) As])
        (Δ' := [thr j As]) (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)
      have := two_mul_add_three_le (sizeList As)
      exact h1.mono_bounds le_rfl (by omega)⟩

/-- The generator of `thrSuccLe.pack`. -/
def thrSuccLe.gen [DecidableEq V] (As : List (Formula V)) (j : ℕ) : Derivation V :=
  (thrSuccLe.pack As j).1

theorem Realizes.thr_succ_le [DecidableEq V] (As : List (Formula V)) (j : ℕ) :
    Realizes (thrSuccLe.gen As j) hyps (depthList As + 1) (48 * (sizeList As + 1) ^ 3)
      ([thr (j + 1) As] ⟹ [thr j As]) :=
  (thrSuccLe.pack As j).2

example : type_of% @Derives.thr_succ_le.{u} := fun As j => by
  classical exact (Realizes.thr_succ_le As j).derives

/-- `thr (i + k) As ⟹ thr i As` (`PTK.Derives.thr_add_le`): a recursion on `k`. -/
def thrAddLe.pack [DecidableEq V] (As : List (Formula V)) (i : ℕ) : (k : ℕ) →
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList As + 1) ((k + 1) * (63 * (sizeList As + 1) ^ 3))
        ([thr (i + k) As] ⟹ [thr i As])}
  | 0 => ⟨_, fun {hyps} => by
    have h0 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 3)
        ([thr (i + 0) As] ⟹ [thr i As]) :=
      Realizes.rule₀_le (.ax (thr i As)) rfl rfl (by seq_arith) (by seq_arith)
    have := two_mul_add_three_le (sizeList As)
    exact h0.mono_bounds le_rfl (by omega)⟩
  | k + 1 => ⟨_, fun {hyps} => by
    have ih := (thrAddLe.pack As i k).2 (hyps := hyps)
    have h1 : Realizes _ hyps (depthList As + 1) (48 * (sizeList As + 1) ^ 3)
        ([thr (i + k + 1) As] ⟹ [thr (i + k) As]) := Realizes.thr_succ_le As (i + k)
    have h2 := h1.cut_le (Γ₁ := [thr (i + k + 1) As]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [thr i As])
      (Γ := [thr (i + k + 1) As]) (Δ := [thr i As]) (L := 2 * sizeList As + 3) ih
      (List.Subset.refl _) (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _)
      (by seq_arith) (by seq_arith) (by seq_arith)
    exact h2.mono_bounds le_rfl (thrAdd_size_step k (sizeList As))⟩

/-- The generator of `thrAddLe.pack`. -/
def thrAddLe.gen [DecidableEq V] (As : List (Formula V)) (i k : ℕ) : Derivation V :=
  (thrAddLe.pack As i k).1

theorem Realizes.thr_add_le [DecidableEq V] (As : List (Formula V)) (i k : ℕ) :
    Realizes (thrAddLe.gen As i k) hyps (depthList As + 1)
      ((k + 1) * (63 * (sizeList As + 1) ^ 3)) ([thr (i + k) As] ⟹ [thr i As]) :=
  (thrAddLe.pack As i k).2

example : type_of% @Derives.thr_add_le.{u} := fun As i k => by
  classical exact (Realizes.thr_add_le As i k).derives

/-- Monotonicity in the index (`PTK.Derives.thr_mono`). The case distinction is an `if` on the
data, and the number of steps is the term `j - i`. -/
def thrMono.pack [DecidableEq V] (As : List (Formula V)) (i j : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, i ≤ j →
      Realizes ρ hyps (depthList As + 1) (63 * (sizeList As + 1) ^ 4)
        ([thr j As] ⟹ [thr i As])} :=
  if hj : As.length < j then
    ⟨_, fun {hyps} _ => by
      have h0 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 3) ([thr j As] ⟹ []) :=
        (Realizes.thr_of_length_lt hj).mono_bounds le_rfl (by omega)
      have h1 := h0.weaken_le (L := 2 * sizeList As + 3) (Γ' := [thr j As]) (Δ' := [thr i As])
        (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)
      exact h1.mono_bounds le_rfl (two_mul_lin_le_pow_four (sizeList As))⟩
  else
    ⟨_, fun {hyps} h => by
      have hj := Nat.le_of_not_lt hj
      have hjk : i + (j - i) = j := by omega
      have hk : j - i ≤ sizeList As := by
        have := length_le_sizeList As
        omega
      have h3 := (Realizes.thr_add_le (hyps := hyps) As i (j - i)).mono_bounds le_rfl
        (thrMono_size_pow hk)
      rwa [hjk] at h3⟩

/-- The generator of `thrMono.pack`. -/
def thrMono.gen [DecidableEq V] (As : List (Formula V)) (i j : ℕ) : Derivation V :=
  (thrMono.pack As i j).1

theorem Realizes.thr_mono [DecidableEq V] (As : List (Formula V)) {i j : ℕ} (h : i ≤ j) :
    Realizes (thrMono.gen As i j) hyps (depthList As + 1) (63 * (sizeList As + 1) ^ 4)
      ([thr j As] ⟹ [thr i As]) :=
  (thrMono.pack As i j).2 h

example : type_of% @Derives.thr_mono.{u} := fun As _ _ h => by
  classical exact (Realizes.thr_mono As h).derives

/-! ### What the packs give -/

/-- The recursive generator of `thr_add_le` unfolds by `rfl`: the generator of one step of
monotonicity and the generator of the recursive call, combined by the generator of the cut. -/
example [DecidableEq V] (As : List (Formula V)) (i k : ℕ) :
    thrAddLe.gen As i (k + 1) =
      cutLe.gen (thr (i + k) As) [thr (i + k + 1) As] [] [] [thr i As] [thr (i + k + 1) As]
        [thr i As] (thrSuccLe.gen As (i + k)) (thrAddLe.gen As i k) := rfl

/-- The lines written by the generator of the cut with contexts and a budget. -/
theorem cutLe.gen_eq (B : Formula V) (Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    cutLe.gen B Γ₁ Γ₂ Δ₁ Δ₂ Γ Δ π₁ π₂ =
      (π₁ ++ [Γ ⟹ B :: Δ]) ++ π₂ ++ [B :: Γ ⟹ Δ, Γ ⟹ Δ] := by
  simp [cutLe.gen, cutLe.pack, cutOfSubset.gen, cutOfSubset.pack, cut.gen, cut.pack,
    weaken.gen, weaken.pack, genRule₂, Rule.conclusion]

/-- The generators run in the kernel: the derivation of `T₂(x₀, x₁) ⟹ T₀(x₀, x₁)` by two steps
of monotonicity. -/
example :
    (thrMono.gen [Formula.var (0 : Fin 2), Formula.var 1] 0 2).getLast? =
      some ([thr 2 [Formula.var 0, Formula.var 1]] ⟹ [thr 0 [Formula.var 0, Formula.var 1]]) := by
  decide

end PTK

end TC0SubExp
