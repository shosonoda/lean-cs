import TC0SubExp.Uniform.Pilot.Threshold
import TC0SubExp.ArithImpl.LawCalc

/-!
# Lists of derivations: `PTK.RealizesEach` (pilot U0 of the uniformity theorem, part P2)

The arithmetic package of the library is assembled from the judgement
`PTK.DerivesEach hyps d s Ps` (`∀ P ∈ Ps, Derives hyps d s P`, one derivation per sequent of a
list) and from `Law.Derivable` (the same for the conclusions of a law from its hypotheses).
This file names the witnesses:

* `PTK.RealizesEach πs hyps d s Ps`: the list of derivations `πs` is **aligned** with the list
  of sequents `Ps` (`List.Forall₂`): the `k`-th derivation realizes the `k`-th sequent. A
  realizer is never selected by a proof of membership, and never by a search for a sequent.
* `Law.Realized L πs d s`: the same for the conclusions of a law from its hypotheses.

Every tool lemma of `ArithImpl/LawCalc.lean` about `DerivesEach` that the pilot needs is stated
again with its generator, an explicit list program:

| lemma of the library | generator |
| --- | --- |
| `DerivesEach.nil`, `single`, `cons`, `append` | `[]`, `[π]`, `π :: πs`, `πs₁ ++ πs₂` |
| `mono`, `mono_bounds`, `mono_depth`, `mono_hyps` | the same list |
| `head`, `tail`, `left`, `right` | `πs.headD []`, `πs.tail`, `πs.take n`, `πs.drop n` |
| `of_hyps` | `Ps.map hypLe.gen` (one line each) |
| `derivesAll` | `πs.flatten` |
| `iffSeqs`, `iff_mp`, `iff_mpr`, `iffSeqs_refl`, `iffSeqs_of_hyps` | lists of two |
| `eqSeqs` (a family over the bit positions) | `(List.range n).flatMap σ` |
| `eqSeqs_bit` | `(πs.drop (2 * i)).take 2` |
| `eqSeqs_of_hyps` | one line per sequent |
| `of_invariant` (the unrolled induction) | `invariantGen`: one common prefix, then each `πQ` |

A family `∀ i < n, DerivesEach … (F i)` is realized by a function `σ : ℕ → List (Derivation V)`
(convention D6 of part P1). The lemma `DerivesEach.of_subset` has no generator in this form
(it would search for each sequent); its uses in the library through `left`, `right`, `head`,
`tail`, `eqSeqs_bit` are positional and are covered.
-/

namespace TC0SubExp

universe u

open Formula ArithImpl

namespace PTK

variable {V : Type u} {hyps hyps' : Set (Sequent V)} {π π₁ π₂ : Derivation V}
  {πs πs₁ πs₂ : List (Derivation V)} {S P : Sequent V} {Ps Qs : List (Sequent V)}
  {d d' s s' s₁ s₂ t : ℕ} {F G : Formula V}

/-! ### The predicate -/

/-- The list of derivations `πs` witnesses `PTK.DerivesEach hyps d s Ps`: it is aligned with
`Ps`, and its `k`-th member realizes the `k`-th sequent of `Ps` within the bounds. -/
@[blueprint "uni:realizes-each"
  (statement := /-- A list of lists of lines $(\pi_1,\dots,\pi_k)$ \emph{realizes}
    $\mathsf{PTK}[d,s]\vdash^{\mathrm{each}}_{\mathcal H}(P_1,\dots,P_k)$ if it has the same
    length as the list of sequents and $\pi_j$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}P_j$ for every $j$. -/)]
def RealizesEach (πs : List (Derivation V)) (hyps : Set (Sequent V)) (d s : ℕ)
    (Ps : List (Sequent V)) : Prop :=
  List.Forall₂ (fun π P => Realizes π hyps d s P) πs Ps

/-- A realized list of judgements holds. -/
theorem RealizesEach.derivesEach (h : RealizesEach πs hyps d s Ps) : DerivesEach hyps d s Ps := by
  induction h with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons hP _ ih =>
    intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact hP.derives
    · exact ih Q hQ

/-- A list of judgements that holds has an aligned list of realizers. -/
theorem DerivesEach.exists_realizesEach (h : DerivesEach hyps d s Ps) :
    ∃ πs, RealizesEach πs hyps d s Ps := by
  induction Ps with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons P Ps ih =>
    obtain ⟨π, hπ⟩ := (h P List.mem_cons_self).exists_realizes
    obtain ⟨πs, hπs⟩ := ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
    exact ⟨π :: πs, List.Forall₂.cons hπ hπs⟩

@[blueprint "uni:derives-each-iff-realizes-each"
  (statement := /-- $\mathsf{PTK}[d,s]\vdash^{\mathrm{each}}_{\mathcal H}L$ holds iff some
    aligned list of lists of lines realizes it. -/)]
theorem derivesEach_iff_exists_realizesEach :
    DerivesEach hyps d s Ps ↔ ∃ πs, RealizesEach πs hyps d s Ps :=
  ⟨DerivesEach.exists_realizesEach, fun ⟨_, h⟩ => h.derivesEach⟩

/-- The realizers are as many as the sequents. -/
theorem RealizesEach.length_eq (h : RealizesEach πs hyps d s Ps) : πs.length = Ps.length :=
  List.Forall₂.length_eq h

/-! ### Structural lemmas (`DerivesEach.nil`, `single`, `cons`, `append`, `mono`, …) -/

/-- `DerivesEach.nil`. -/
theorem RealizesEach.nil : RealizesEach ([] : List (Derivation V)) hyps d 0 [] :=
  List.Forall₂.nil

/-- `DerivesEach.mono`: the same list. -/
theorem RealizesEach.mono (h : RealizesEach πs hyps d s Ps) (hd : d ≤ d') (hs : s ≤ s')
    (hsub : hyps ⊆ hyps') : RealizesEach πs hyps' d' s' Ps :=
  List.Forall₂.imp (fun _ _ hP => hP.mono hd hs hsub) h

/-- `DerivesEach.mono_bounds`: the same list. -/
theorem RealizesEach.mono_bounds (h : RealizesEach πs hyps d s Ps) (hd : d ≤ d')
    (hs : s ≤ s') : RealizesEach πs hyps d' s' Ps :=
  h.mono hd hs Set.Subset.rfl

/-- `DerivesEach.mono_depth`: the same list. -/
theorem RealizesEach.mono_depth (h : RealizesEach πs hyps d s Ps) (hd : d ≤ d' := by omega) :
    RealizesEach πs hyps d' s Ps :=
  h.mono hd le_rfl Set.Subset.rfl

/-- `DerivesEach.mono_hyps`: the same list. -/
theorem RealizesEach.mono_hyps (h : RealizesEach πs hyps d s Ps) (hsub : hyps ⊆ hyps') :
    RealizesEach πs hyps' d s Ps :=
  h.mono le_rfl le_rfl hsub

/-- `DerivesEach.single`: the one-element list. -/
theorem RealizesEach.single (h : Realizes π hyps d s P) : RealizesEach [π] hyps d s [P] :=
  List.Forall₂.cons h List.Forall₂.nil

/-- `DerivesEach.cons`. -/
theorem RealizesEach.cons (hP : Realizes π hyps d s₁ P) (h : RealizesEach πs hyps d s₂ Ps) :
    RealizesEach (π :: πs) hyps d (s₁ + s₂) (P :: Ps) :=
  List.Forall₂.cons (hP.mono_bounds le_rfl (Nat.le_add_right _ _))
    (h.mono_bounds le_rfl (Nat.le_add_left _ _))

/-- `DerivesEach.append`: concatenation of the two lists. -/
theorem RealizesEach.append (h₁ : RealizesEach πs₁ hyps d s₁ Ps)
    (h₂ : RealizesEach πs₂ hyps d s₂ Qs) :
    RealizesEach (πs₁ ++ πs₂) hyps d (s₁ + s₂) (Ps ++ Qs) :=
  List.rel_append (h₁.mono_bounds le_rfl (Nat.le_add_right _ _))
    (h₂.mono_bounds le_rfl (Nat.le_add_left _ _))

/-- `DerivesEach.head`: the first realizer. -/
theorem RealizesEach.head (h : RealizesEach πs hyps d s (P :: Ps)) :
    Realizes (πs.headD []) hyps d s P := by
  cases h with
  | cons hP _ => exact hP

/-- `DerivesEach.tail`. -/
theorem RealizesEach.tail (h : RealizesEach πs hyps d s (P :: Ps)) :
    RealizesEach πs.tail hyps d s Ps := by
  cases h with
  | cons _ h => exact h

/-- A prefix of the list of sequents is realized by the prefix of the realizers. -/
theorem RealizesEach.take (n : ℕ) (h : RealizesEach πs hyps d s Ps) :
    RealizesEach (πs.take n) hyps d s (Ps.take n) :=
  List.forall₂_take n h

/-- A suffix of the list of sequents is realized by the suffix of the realizers. -/
theorem RealizesEach.drop (n : ℕ) (h : RealizesEach πs hyps d s Ps) :
    RealizesEach (πs.drop n) hyps d s (Ps.drop n) :=
  List.forall₂_drop n h

/-- `DerivesEach.left`: the first `Ps.length` realizers. -/
theorem RealizesEach.left (h : RealizesEach πs hyps d s (Ps ++ Qs)) :
    RealizesEach (πs.take Ps.length) hyps d s Ps := by
  simpa using h.take Ps.length

/-- `DerivesEach.right`: the realizers after the first `Ps.length`. -/
theorem RealizesEach.right (h : RealizesEach πs hyps d s (Ps ++ Qs)) :
    RealizesEach (πs.drop Ps.length) hyps d s Qs := by
  simpa using h.drop Ps.length

/-- A family of derivations over a list of indices, as an aligned list. -/
theorem realizesEach_map {ι : Type*} (l : List ι) {f : ι → Sequent V} {σ : ι → Derivation V}
    (h : ∀ i ∈ l, Realizes (σ i) hyps d s (f i)) : RealizesEach (l.map σ) hyps d s (l.map f) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons i l ih =>
    exact List.Forall₂.cons (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- A family of aligned lists over a list of indices is concatenated. -/
@[blueprint "uni:realizes-each-flatmap"
  (statement := /-- Let $l$ be a finite list of indices and, for $i\in l$, let the list
    $\sigma(i)$ realize $\mathsf{PTK}[d,s]\vdash^{\mathrm{each}}_{\mathcal H}F(i)$. Then the
    concatenation of the $\sigma(i)$ realizes the concatenation of the $F(i)$. -/)]
theorem realizesEach_flatMap {ι : Type*} (l : List ι) {F : ι → List (Sequent V)}
    {σ : ι → List (Derivation V)} (h : ∀ i ∈ l, RealizesEach (σ i) hyps d s (F i)) :
    RealizesEach (l.flatMap σ) hyps d s (l.flatMap F) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons i l ih =>
    exact List.rel_append (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- `DerivesEach.of_hyps`: one line per sequent. -/
theorem RealizesEach.of_hyps (hmem : ∀ P ∈ Ps, P ∈ hyps) (hd : ∀ P ∈ Ps, P.depth ≤ d)
    (hs : ∀ P ∈ Ps, P.size ≤ s) : RealizesEach (Ps.map hypLe.gen) hyps d s Ps := by
  have := realizesEach_map Ps (f := id) (σ := hypLe.gen) fun P hP =>
    Realizes.hyp_le (hmem P hP) (hd P hP) (hs P hP)
  rwa [List.map_id] at this

/-- `DerivesEach.derivesAll`: the concatenation of the realizers is one derivation that
contains all the sequents. -/
@[blueprint "uni:realizes-each-flatten"
  (statement := /-- If $(\pi_1,\dots,\pi_k)$ realizes
    $\mathsf{PTK}[d,s]\vdash^{\mathrm{each}}_{\mathcal H}(P_1,\dots,P_k)$, then the
    concatenation $\pi_1\cdots\pi_k$ realizes
    $\mathsf{PTK}[d,ks]\vdash_{\mathcal H}(P_1,\dots,P_k)$ (one derivation containing all the
    sequents). -/)]
theorem RealizesEach.realizesAll (h : RealizesEach πs hyps d s Ps) :
    RealizesAll πs.flatten hyps d (Ps.length * s) Ps := by
  induction h with
  | nil => simpa using realizesAll_nil (hyps := hyps) (d := d)
  | @cons π P πs Ps hP _ ih =>
    have := hP.realizesAll.append ih
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    simpa using this

/-- A simultaneous derivation followed by a derivation from its lines realizes both lists. -/
theorem RealizesAll.chain_append (h₁ : RealizesAll π₁ hyps d s₁ Ps)
    (h₂ : RealizesAll π₂ (hyps ∪ {P | P ∈ Ps}) d s₂ Qs) :
    RealizesAll (π₁ ++ π₂) hyps d (s₁ + s₂) (Ps ++ Qs) := by
  obtain ⟨hπ, hm, hd, hs⟩ := h₁.chain h₂
  refine ⟨hπ, fun Q hQ => ?_, hd, hs⟩
  rcases List.mem_append.1 hQ with hQ | hQ
  · exact List.mem_append_left _ (h₁.2.1 Q hQ)
  · exact hm Q hQ

/-- Each member of an aligned list is chained after a simultaneous derivation: the common
prefix `π₁` is put in front of every member. -/
@[blueprint "uni:realizes-each-chain-all"
  (statement := /-- If $\pi$ realizes $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}L$ and
    $(\pi_1,\dots,\pi_k)$ realizes
    $\mathsf{PTK}[d,s_2]\vdash^{\mathrm{each}}_{\mathcal H\cup L}L'$, then
    $(\pi\pi_1,\dots,\pi\pi_k)$ realizes
    $\mathsf{PTK}[d,s_1+s_2]\vdash^{\mathrm{each}}_{\mathcal H}L'$. -/)]
theorem RealizesEach.chain_all (h₁ : RealizesAll π₁ hyps d s₁ Ps)
    (h₂ : RealizesEach πs (hyps ∪ {P | P ∈ Ps}) d s₂ Qs) :
    RealizesEach (πs.map (π₁ ++ ·)) hyps d (s₁ + s₂) Qs := by
  rw [RealizesEach, List.forall₂_map_left_iff]
  exact List.Forall₂.imp (fun _ _ hP => Realizes.chain_all h₁ hP) h₂

/-! ### Equivalences `F ⟺ G` and equalities of bit sequences -/

/-- `DerivesEach.iffSeqs`. -/
theorem RealizesEach.iffSeqs (h₁ : Realizes π₁ hyps d s₁ ([F] ⟹ [G]))
    (h₂ : Realizes π₂ hyps d s₂ ([G] ⟹ [F])) :
    RealizesEach [π₁, π₂] hyps d (s₁ + s₂) (Formula.iffSeqs F G) :=
  RealizesEach.cons h₁ (RealizesEach.single h₂)

/-- `DerivesEach.iff_mp`: the first realizer. -/
theorem RealizesEach.iff_mp (h : RealizesEach πs hyps d s (Formula.iffSeqs F G)) :
    Realizes (πs.headD []) hyps d s ([F] ⟹ [G]) :=
  RealizesEach.head h

/-- `DerivesEach.iff_mpr`: the second realizer. -/
theorem RealizesEach.iff_mpr (h : RealizesEach πs hyps d s (Formula.iffSeqs F G)) :
    Realizes (πs.tail.headD []) hyps d s ([G] ⟹ [F]) :=
  RealizesEach.head (RealizesEach.tail h)

/-- `DerivesEach.iffSeqs_refl`: two copies of the initial sequent. -/
theorem RealizesEach.iffSeqs_refl (F : Formula V) :
    RealizesEach [ax.gen F, ax.gen F] hyps F.depth (2 * F.size + 1) (Formula.iffSeqs F F) :=
  List.Forall₂.cons (Realizes.ax F) (List.Forall₂.cons (Realizes.ax F) List.Forall₂.nil)

/-- `DerivesEach.iffSeqs_refl_le`. -/
theorem RealizesEach.iffSeqs_refl_le {M e : ℕ} (hF : F.size ≤ M ∧ F.depth ≤ e) :
    RealizesEach [ax.gen F, ax.gen F] hyps e (2 * M + 1) (Formula.iffSeqs F F) :=
  (iffSeqs_refl F).mono_bounds hF.2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hF.1) 1)

/-- `DerivesEach.iffSeqs_of_hyps`: two lines. -/
theorem RealizesEach.iffSeqs_of_hyps {M e : ℕ} (hmem : ∀ P ∈ Formula.iffSeqs F G, P ∈ hyps)
    (hF : F.size ≤ M ∧ F.depth ≤ e) (hG : G.size ≤ M ∧ G.depth ≤ e) :
    RealizesEach ((Formula.iffSeqs F G).map hypLe.gen) hyps e (2 * M + 1)
      (Formula.iffSeqs F G) := by
  refine of_hyps hmem (fun P hP => ?_) (fun P hP => ?_) <;>
  · have hP' : P = ([F] ⟹ [G]) ∨ P = ([G] ⟹ [F]) := by simpa [Formula.iffSeqs] using hP
    rcases hP' with rfl | rfl <;> simp [Sequent.depth, Sequent.size] <;> omega

/-- `DerivesEach.eqSeqs`: a family over the bit positions, concatenated. -/
theorem RealizesEach.eqSeqs {X Y : BitSeq V} {n : ℕ} {σ : ℕ → List (Derivation V)}
    (h : ∀ i < n, RealizesEach (σ i) hyps d s (Formula.iffSeqs (X i) (Y i))) :
    RealizesEach ((List.range n).flatMap σ) hyps d s (BitSeq.eqSeqs X Y n) :=
  realizesEach_flatMap _ fun i hi => h i (List.mem_range.1 hi)

theorem flatMap_range_succ {α : Type*} (g : ℕ → List α) (n : ℕ) :
    (List.range (n + 1)).flatMap g = (List.range n).flatMap g ++ g n := by
  rw [List.range_succ, List.flatMap_append]
  simp

theorem length_flatMap_range_two {α : Type*} (g : ℕ → List α) (hg : ∀ i, (g i).length = 2)
    (n : ℕ) : ((List.range n).flatMap g).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [flatMap_range_succ, List.length_append, ih, hg]
    omega

/-- The block `i` of a concatenation of blocks of length two. -/
theorem drop_take_flatMap_range {α : Type*} (g : ℕ → List α) (hg : ∀ i, (g i).length = 2)
    {n i : ℕ} (hi : i < n) : (((List.range n).flatMap g).drop (2 * i)).take 2 = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlen := length_flatMap_range_two g hg n
    rw [flatMap_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact ih h
    · rw [List.drop_left' hlen]
      exact List.take_of_length_le (by rw [hg])

/-- `DerivesEach.eqSeqs_bit`: the two realizers at the positions `2 i` and `2 i + 1`. -/
theorem RealizesEach.eqSeqs_bit {X Y : BitSeq V} {n : ℕ}
    (h : RealizesEach πs hyps d s (BitSeq.eqSeqs X Y n)) {i : ℕ} (hi : i < n) :
    RealizesEach ((πs.drop (2 * i)).take 2) hyps d s (Formula.iffSeqs (X i) (Y i)) := by
  have := (h.drop (2 * i)).take 2
  rwa [BitSeq.eqSeqs, drop_take_flatMap_range _ (fun _ => rfl) hi] at this

/-- `DerivesEach.eqSeqs_of_hyps`: one line per sequent, by positions. -/
theorem RealizesEach.eqSeqs_of_hyps {X Y : BitSeq V} {n M e : ℕ}
    (hmem : ∀ P ∈ BitSeq.eqSeqs X Y n, P ∈ hyps) (hX : BitSeq.Bounded X n M e)
    (hY : BitSeq.Bounded Y n M e) :
    RealizesEach ((List.range n).flatMap fun i => (Formula.iffSeqs (X i) (Y i)).map hypLe.gen)
      hyps e (2 * M + 1) (BitSeq.eqSeqs X Y n) :=
  eqSeqs fun i hi => iffSeqs_of_hyps
    (fun P hP => hmem P (BitSeq.mem_eqSeqs.2 ⟨i, hi, by simpa [Formula.iffSeqs] using hP⟩))
    (hX i hi) (hY i hi)

/-! ### Unrolled inductions with an invariant -/

/-- The generator of the unrolled induction `DerivesEach.of_invariant`: the derivations of the
invariants `Inv 0`, …, `Inv n` in this order (one dag-like derivation), followed, for each
sequent of the conclusion, by its derivation from the invariants. -/
@[blueprint "uni:invariant-gen"
  (statement := /-- The generator of an unrolled induction. Given the list $\pi^0$ of
    derivations of the base invariant, for each step $i<n$ the list $\sigma(i)$ of derivations
    of the invariant $i+1$, and the list $(\rho_1,\dots,\rho_k)$ of derivations of the
    conclusions: let $\beta$ be the concatenation of all members of $\pi^0$, then of
    $\sigma(0)$, \dots, $\sigma(n-1)$. The generator is the list
    $(\beta\rho_1,\dots,\beta\rho_k)$. -/)]
def invariantGen (π₀ : List (Derivation V)) (σ : ℕ → List (Derivation V)) (n : ℕ)
    (πQ : List (Derivation V)) : List (Derivation V) :=
  πQ.map ((π₀.flatten ++ (List.range n).flatMap fun i => (σ i).flatten) ++ ·)

/-- The realizer form of `PTK.DerivesAll.iterate`: the derivations of the invariants, one after
the other, are one derivation that contains all the invariants. -/
theorem realizesAll_iterate {t₀ ℓ : ℕ} (Inv : ℕ → List (Sequent V)) (n : ℕ)
    {π₀ : List (Derivation V)} {σ : ℕ → List (Derivation V)}
    (hlen : ∀ i ≤ n, (Inv i).length ≤ ℓ) (h0 : RealizesEach π₀ hyps d t₀ (Inv 0))
    (hstep : ∀ i < n, RealizesEach (σ i) (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) d t (Inv (i + 1))) :
    RealizesAll (π₀.flatten ++ (List.range n).flatMap fun i => (σ i).flatten) hyps d
      (ℓ * t₀ + n * (ℓ * t)) ((List.range (n + 1)).flatMap Inv) := by
  induction n with
  | zero =>
    have := h0.realizesAll.mono_bounds le_rfl (Nat.mul_le_mul_right t₀ (hlen 0 le_rfl))
    simpa using this
  | succ n ih =>
    have h1 := ih (fun i hi => hlen i (Nat.le_succ_of_le hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hsub : hyps ∪ {P | ∃ j ≤ n, P ∈ Inv j} ⊆
        hyps ∪ {P | P ∈ (List.range (n + 1)).flatMap Inv} := by
      rintro P (hP | ⟨j, hj, hP⟩)
      · exact Or.inl hP
      · exact Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), hP⟩)
    have h2 := (hstep n (Nat.lt_succ_self n)).realizesAll.mono le_rfl
      (Nat.mul_le_mul_right t (hlen (n + 1) le_rfl)) hsub
    have h3 := h1.chain_append h2
    rw [flatMap_range_succ (fun i => (σ i).flatten), flatMap_range_succ Inv (n + 1),
      ← List.append_assoc, Nat.succ_mul, ← Nat.add_assoc]
    exact h3

/-- `DerivesEach.of_invariant`: the unrolled induction. The generator is `invariantGen`; no
line of an invariant is searched for. -/
@[blueprint "uni:realizes-each-of-invariant"
  (statement := /-- \emph{Unrolled induction, with realizers.} Let
    $\mathrm{Inv}_0,\dots,\mathrm{Inv}_n$ be lists of at most $\ell$ sequents. If $\pi^0$
    realizes $\mathsf{PTK}[d,t_0]\vdash^{\mathrm{each}}_{\mathcal H}\mathrm{Inv}_0$, if
    $\sigma(i)$ realizes $\mathsf{PTK}[d,t]\vdash^{\mathrm{each}}_{\mathcal H\cup
    \mathrm{Inv}_0\cup\dots\cup\mathrm{Inv}_i}\mathrm{Inv}_{i+1}$ for every $i<n$, and if
    $\rho$ realizes $\mathsf{PTK}[d,t']\vdash^{\mathrm{each}}_{\mathcal H\cup
    \mathrm{Inv}_0\cup\dots\cup\mathrm{Inv}_n}L$, then the generator of the unrolled induction
    realizes $\mathsf{PTK}[d,\ \ell t_0+n\ell t+t']\vdash^{\mathrm{each}}_{\mathcal H}L$. -/)]
theorem RealizesEach.of_invariant {t₀ t' ℓ : ℕ} (Inv : ℕ → List (Sequent V)) (n : ℕ)
    {π₀ : List (Derivation V)} {σ : ℕ → List (Derivation V)} {πQ : List (Derivation V)}
    (hlen : ∀ i ≤ n, (Inv i).length ≤ ℓ) (h0 : RealizesEach π₀ hyps d t₀ (Inv 0))
    (hstep : ∀ i < n, RealizesEach (σ i) (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) d t (Inv (i + 1)))
    (hQ : RealizesEach πQ (hyps ∪ {P | ∃ j ≤ n, P ∈ Inv j}) d t' Qs) :
    RealizesEach (invariantGen π₀ σ n πQ) hyps d (ℓ * t₀ + n * (ℓ * t) + t') Qs := by
  refine RealizesEach.chain_all (realizesAll_iterate Inv n hlen h0 hstep) (hQ.mono_hyps ?_)
  rintro P (hP | ⟨j, hj, hP⟩)
  · exact Or.inl hP
  · exact Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_le hj), hP⟩)

/-! ### The statements of the library are recovered -/

/-- A family of judgements that hold has a family of realizers (chosen in a proposition). -/
theorem exists_family_realizesEach {ι : Type*} {p : ι → Prop} {H : ι → Set (Sequent V)}
    {F : ι → List (Sequent V)} (h : ∀ i, p i → DerivesEach (H i) d s (F i)) :
    ∃ σ : ι → List (Derivation V), ∀ i, p i → RealizesEach (σ i) (H i) d s (F i) := by
  classical
  have : ∀ i, ∃ πs, p i → RealizesEach πs (H i) d s (F i) := fun i => by
    by_cases hi : p i
    · exact (h i hi).exists_realizesEach.imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hi⟩
  exact ⟨fun i => (this i).choose, fun i => (this i).choose_spec⟩

example : type_of% @DerivesEach.single.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizes
  (RealizesEach.single h).derivesEach

example : type_of% @DerivesEach.cons.{u} := fun hP h =>
  let ⟨_, hP⟩ := hP.exists_realizes
  let ⟨_, h⟩ := h.exists_realizesEach
  (RealizesEach.cons hP h).derivesEach

example : type_of% @DerivesEach.append.{u} := fun h₁ h₂ =>
  let ⟨_, h₁⟩ := h₁.exists_realizesEach
  let ⟨_, h₂⟩ := h₂.exists_realizesEach
  (h₁.append h₂).derivesEach

example : type_of% @DerivesEach.mono_bounds.{u} := fun h hd hs =>
  let ⟨_, h⟩ := h.exists_realizesEach
  (h.mono_bounds hd hs).derivesEach

example : type_of% @DerivesEach.head.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizesEach
  h.head.derives

example : type_of% @DerivesEach.left.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizesEach
  h.left.derivesEach

example : type_of% @DerivesEach.of_hyps.{u} := fun hmem hd hs =>
  (RealizesEach.of_hyps hmem hd hs).derivesEach

example : type_of% @DerivesEach.derivesAll.{u} := fun h =>
  let ⟨_, h⟩ := h.exists_realizesEach
  h.realizesAll.derivesAll

example : type_of% @DerivesEach.eqSeqs.{u} := fun h =>
  let ⟨_, hσ⟩ := exists_family_realizesEach (H := fun _ => _) h
  (RealizesEach.eqSeqs hσ).derivesEach

example : type_of% @DerivesEach.eqSeqs_bit.{u} := fun h _ hi =>
  let ⟨_, h⟩ := h.exists_realizesEach
  (h.eqSeqs_bit hi).derivesEach

example : type_of% @DerivesEach.of_invariant.{u} := fun Inv n hlen h0 hstep hQ =>
  let ⟨_, h0⟩ := h0.exists_realizesEach
  let ⟨_, hQ⟩ := hQ.exists_realizesEach
  let ⟨_, hσ⟩ := exists_family_realizesEach
    (H := fun i => _ ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (F := fun i => Inv (i + 1)) hstep
  (RealizesEach.of_invariant Inv n hlen h0 hσ hQ).derivesEach

end PTK

end TC0SubExp
