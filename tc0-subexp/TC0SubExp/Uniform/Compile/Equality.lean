import TC0SubExp.Cert.Compile.Equality
import TC0SubExp.Uniform.Pilot.ProofRest
import TC0SubExp.Uniform.Arith.LawCalcInd

/-!
# The equality group of the compile layer as packs (stage U4, part Q1)

The twin of `TC0SubExp/Cert/Compile/Equality.lean`: every statement of that file that produces
a PTK derivation, in the order of the file, as a pack (`X.pack`), its generator (`X.gen`), the
realized statement (`Realizes.x`) and the library statement recovered (an `example` of the type
`type_of% @lib`). The conventions are those of `Pilot/ProofRest.lean`; every pack takes
`[DecidableEq V]`. The certificates are in `EqualityCert.lean`.

Forms:
* a conclusion that is a conjunction of two judgements is a pack whose generator is a **pair**
  of derivations (`.1`, `.2`);
* a premise family over a list of formulas (`Derives.and_right`, `or_left_list`) is a realizer
  family `σ : Formula V → Derivation V`; over the positions of the magnitude bits
  (`eqFormula_intro`, `or_mags_imp`, `neg_sign_imp`) a family `σ : ℕ → Derivation V` on the
  position; over the sequents of `x ≐ y` (`eqFormula_of_eqSeqs`) a family
  `σ : Sequent V → Derivation V`;
* the conjunctions of the library's proofs over `eqArgs x y` and `x.mags` (a case analysis on a
  member) are rules applied over the list of positions (`Realizes.of_rule` on `List.range`);
* the conclusion family of `eqSeqs_of_eqFormula` is one generator of the sequent, which decides
  by a membership test on formulas which direction of the equivalence it eliminates.
-/

namespace TC0SubExp

universe u

open Formula Cert

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ : ℕ} {F G H : Formula V}
  {Γ Δ : List (Formula V)} {B B' : ℕ}

/-! ### Equivalence of two formulas under a context: reflexivity and transitivity -/

/-- Pack of `PTK.Derives.imp_refl`. -/
@[blueprint "uni:eq-imp-refl-pack"
  (statement := /-- \emph{Reflexivity at the level of bits, as a generator.} The initial
    sequent $F\Rightarrow F$ weakened to $S=(F,\Gamma\Rightarrow F,\Delta)$ realizes
    $\mathsf{PTK}[\mathrm{dp}(S),\ 2|F|+1+|S|]\vdash_{\mathcal H}S$. -/)]
def impRefl.pack [DecidableEq V] (F : Formula V) (Γ Δ : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (Sequent.depth (F :: Γ ⟹ F :: Δ))
        (2 * F.size + 1 + Sequent.size (F :: Γ ⟹ F :: Δ)) (F :: Γ ⟹ F :: Δ)} :=
  ⟨_, fun {hyps} => by
    refine ((Realizes.ax (hyps := hyps) F).mono_bounds ?_ le_rfl).weaken_of_depth_le
      (List.cons_subset_cons F (List.nil_subset Γ))
      (List.cons_subset_cons F (List.nil_subset Δ)) le_rfl
    rw [Sequent.depth_cons_ante]
    exact le_max_left _ _⟩

/-- The generator of `impRefl.pack`. -/
def impRefl.gen [DecidableEq V] (F : Formula V) (Γ Δ : List (Formula V)) : Derivation V :=
  (impRefl.pack F Γ Δ).1

theorem Realizes.imp_refl [DecidableEq V] (F : Formula V) (Γ Δ : List (Formula V)) :
    Realizes (impRefl.gen F Γ Δ) hyps (Sequent.depth (F :: Γ ⟹ F :: Δ))
      (2 * F.size + 1 + Sequent.size (F :: Γ ⟹ F :: Δ)) (F :: Γ ⟹ F :: Δ) :=
  (impRefl.pack F Γ Δ).2

example : type_of% @Derives.imp_refl.{u} := fun F Γ Δ => by
  classical
  exact (Realizes.imp_refl F Γ Δ).derives

/-- Pack of `PTK.Derives.imp_trans`. -/
@[blueprint "uni:eq-imp-trans-pack"
  (statement := /-- \emph{Transitivity at the level of bits, as a generator.} From realizers
    $\pi_1,\pi_2$ of $F,\Gamma\Rightarrow G,\Delta$ and $G,\Gamma\Rightarrow H,\Delta$, a cut
    on $G$ realizes $\mathsf{PTK}[d,\ s_1+s_2+3|S|+2|G|]\vdash_{\mathcal H}S$,
    $S=(F,\Gamma\Rightarrow H,\Delta)$. -/)]
def impTrans.pack [DecidableEq V] (F G H : Formula V) (Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (F :: Γ ⟹ G :: Δ) → Realizes π₂ hyps d s₂ (G :: Γ ⟹ H :: Δ) →
      Realizes ρ hyps d (s₁ + s₂ + 3 * Sequent.size (F :: Γ ⟹ H :: Δ) + 2 * G.size)
        (F :: Γ ⟹ H :: Δ)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    have hd1 := h₁.depth_le
    have hd2 := h₂.depth_le
    refine (h₁.cut_of_subset h₂ (Γ := F :: Γ) (Δ := H :: Δ) (List.Subset.refl _)
      (List.subset_cons_self F Γ) (List.subset_cons_self H Δ) (List.Subset.refl _)).mono_bounds
      (max_le le_rfl ?_) le_rfl
    simp only [Sequent.depth_mk, depthList_cons] at *
    omega⟩

/-- The generator of `impTrans.pack`. -/
def impTrans.gen [DecidableEq V] (F G H : Formula V) (Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) : Derivation V :=
  (impTrans.pack F G H Γ Δ π₁ π₂).1

theorem Realizes.imp_trans [DecidableEq V] {π₁ π₂ : Derivation V}
    (h₁ : Realizes π₁ hyps d s₁ (F :: Γ ⟹ G :: Δ)) (h₂ : Realizes π₂ hyps d s₂ (G :: Γ ⟹ H :: Δ)) :
    Realizes (impTrans.gen F G H Γ Δ π₁ π₂) hyps d
      (s₁ + s₂ + 3 * Sequent.size (F :: Γ ⟹ H :: Δ) + 2 * G.size) (F :: Γ ⟹ H :: Δ) :=
  (impTrans.pack F G H Γ Δ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.imp_trans.{u} := fun h₁ h₂ => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (h₁.imp_trans h₂).derives

/-- Pack of `PTK.Derives.weaken_pair`. -/
@[blueprint "uni:eq-weaken-pair-pack"
  (statement := /-- \emph{Weakening of a pair, as a generator.} A realizer of
    $A,F\Rightarrow G$ followed by the weakened sequent realizes
    $\mathsf{PTK}[d,\ s+|S|]\vdash_{\mathcal H}S$, $S=(F,\Gamma\Rightarrow G,\Delta)$, if
    $A\in\Gamma$ and $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$. -/)]
def weakenPair.pack [DecidableEq V] (A F G : Formula V) (Γ Δ : List (Formula V))
    (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s ([A, F] ⟹ [G]) → A ∈ Γ → Sequent.depth (Γ ⟹ Δ) ≤ d →
      Realizes ρ hyps d (s + Sequent.size (F :: Γ ⟹ G :: Δ)) (F :: Γ ⟹ G :: Δ)} :=
  ⟨_, fun {hyps d s} h hA hd => by
    have hd1 := h.depth_le
    refine h.weaken_of_depth_le
      (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hA,
        List.cons_subset_cons F (List.nil_subset Γ)⟩)
      (List.cons_subset_cons G (List.nil_subset Δ)) ?_
    simp only [Sequent.depth_mk, depthList_cons, depthList_nil] at hd1 hd ⊢
    omega⟩

/-- The generator of `weakenPair.pack`. -/
def weakenPair.gen [DecidableEq V] (A F G : Formula V) (Γ Δ : List (Formula V))
    (π : Derivation V) : Derivation V :=
  (weakenPair.pack A F G Γ Δ π).1

theorem Realizes.weaken_pair [DecidableEq V] {A : Formula V} {π : Derivation V}
    (h : Realizes π hyps d s ([A, F] ⟹ [G])) (hA : A ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Realizes (weakenPair.gen A F G Γ Δ π) hyps d (s + Sequent.size (F :: Γ ⟹ G :: Δ))
      (F :: Γ ⟹ G :: Δ) :=
  (weakenPair.pack A F G Γ Δ π).2 h hA hd

example : type_of% @Derives.weaken_pair.{u} := fun h hA hd => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizes
  exact (h.weaken_pair hA hd).derives

/-! ### Conjunction right and disjunction left for a list -/

/-- Pack of `PTK.Derives.and_right`: the premises are realized by a family `σ` on the formulas
of the list. -/
@[blueprint "uni:eq-and-right-pack"
  (statement := /-- \emph{Conjunction right for a list, as a generator.} If $\sigma(A)$ realizes
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\Gamma\Rightarrow A,\Delta$ for every $A$ of a list
    $\mathbf A$ of $m$ formulas, the concatenation of the $\sigma(A)$ followed by the
    conclusion realizes $\mathsf{PTK}[\max(d,\mathrm{dp}(S)),\ m\,t+|S|]\vdash_{\mathcal H}S$,
    $S=(\Gamma\Rightarrow\bigwedge\mathbf A,\Delta)$. -/)]
def andRight.pack [DecidableEq V] (As Γ Δ : List (Formula V)) (σ : Formula V → Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d t : ℕ},
      (∀ A ∈ As, Realizes (σ A) hyps d t (Γ ⟹ A :: Δ)) →
      Realizes ρ hyps (max d (Sequent.depth (Γ ⟹ Formula.and As :: Δ)))
        (As.length * t + Sequent.size (Γ ⟹ Formula.and As :: Δ)) (Γ ⟹ Formula.and As :: Δ)} :=
  ⟨_, fun {hyps d t} h => by
    have key := Realizes.of_rule (hyps := hyps) (.andR As Γ Δ) As (f := fun A => Γ ⟹ A :: Δ)
      (t := fun _ => t) rfl h
    rw [sum_map_const] at key
    exact key⟩

/-- The generator of `andRight.pack`. -/
def andRight.gen [DecidableEq V] (As Γ Δ : List (Formula V)) (σ : Formula V → Derivation V) :
    Derivation V :=
  (andRight.pack As Γ Δ σ).1

theorem Realizes.and_right [DecidableEq V] (As Γ Δ : List (Formula V))
    {σ : Formula V → Derivation V} {t : ℕ}
    (h : ∀ A ∈ As, Realizes (σ A) hyps d t (Γ ⟹ A :: Δ)) :
    Realizes (andRight.gen As Γ Δ σ) hyps (max d (Sequent.depth (Γ ⟹ Formula.and As :: Δ)))
      (As.length * t + Sequent.size (Γ ⟹ Formula.and As :: Δ)) (Γ ⟹ Formula.and As :: Δ) :=
  (andRight.pack As Γ Δ σ).2 h

example : type_of% @Derives.and_right.{u} := fun As Γ Δ _ h => by
  classical
  obtain ⟨σ, hσ⟩ := exists_realizers h
  exact (Realizes.and_right As Γ Δ hσ).derives

/-- Pack of `PTK.Derives.or_left_list`: the premises are realized by a family `σ` on the
formulas of the list. -/
@[blueprint "uni:eq-or-left-list-pack"
  (statement := /-- \emph{Disjunction left for a list, as a generator.} If $\sigma(A)$ realizes
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$ for every $A$ of a list
    $\mathbf A$ of $m$ formulas, the concatenation of the $\sigma(A)$ followed by the
    conclusion realizes $\mathsf{PTK}[\max(d,\mathrm{dp}(S)),\ m\,t+|S|]\vdash_{\mathcal H}S$,
    $S=(\bigvee\mathbf A,\Gamma\Rightarrow\Delta)$. -/)]
def orLeftList.pack [DecidableEq V] (As Γ Δ : List (Formula V))
    (σ : Formula V → Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d t : ℕ},
      (∀ A ∈ As, Realizes (σ A) hyps d t (A :: Γ ⟹ Δ)) →
      Realizes ρ hyps (max d (Sequent.depth (Formula.or As :: Γ ⟹ Δ)))
        (As.length * t + Sequent.size (Formula.or As :: Γ ⟹ Δ)) (Formula.or As :: Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d t} h => by
    have key := Realizes.of_rule (hyps := hyps) (.orL As Γ Δ) As (f := fun A => A :: Γ ⟹ Δ)
      (t := fun _ => t) rfl h
    rw [sum_map_const] at key
    exact key⟩

/-- The generator of `orLeftList.pack`. -/
def orLeftList.gen [DecidableEq V] (As Γ Δ : List (Formula V)) (σ : Formula V → Derivation V) :
    Derivation V :=
  (orLeftList.pack As Γ Δ σ).1

theorem Realizes.or_left_list [DecidableEq V] (As Γ Δ : List (Formula V))
    {σ : Formula V → Derivation V} {t : ℕ}
    (h : ∀ A ∈ As, Realizes (σ A) hyps d t (A :: Γ ⟹ Δ)) :
    Realizes (orLeftList.gen As Γ Δ σ) hyps (max d (Sequent.depth (Formula.or As :: Γ ⟹ Δ)))
      (As.length * t + Sequent.size (Formula.or As :: Γ ⟹ Δ)) (Formula.or As :: Γ ⟹ Δ) :=
  (orLeftList.pack As Γ Δ σ).2 h

example : type_of% @Derives.or_left_list.{u} := fun As Γ Δ _ h => by
  classical
  obtain ⟨σ, hσ⟩ := exists_realizers h
  exact (Realizes.or_left_list As Γ Δ hσ).derives

/-! ### The equivalence formula: elimination and introduction -/

/-- Pack of `PTK.Derives.or_neg_elim`. -/
@[blueprint "uni:eq-or-neg-elim-pack"
  (statement := /-- \emph{Modus ponens for $\neg F\vee G$, as a generator.} Disjunction left of
    the weakened contradiction $\neg F,F\Rightarrow G$ and the weakened initial sequent
    $G,F\Rightarrow G$ realizes
    $\mathsf{PTK}[\max(\mathrm{dp}F,\mathrm{dp}G)+2,\ 9(|F|+|G|)+10]\vdash_{\mathcal H}
    \neg F\vee G,\ F\Rightarrow G$. -/)]
def orNegElim.pack [DecidableEq V] (F G : Formula V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (max F.depth G.depth + 2) (9 * (F.size + G.size) + 10)
        ([Formula.or [neg F, G], F] ⟹ [G])} :=
  ⟨_, fun {hyps} => by
    have n0 : Realizes _ hyps (max F.depth G.depth + 2) (4 * F.size + 3) ([neg F, F] ⟹ []) :=
      (Realizes.neg_ax_left F).mono_bounds (by omega) le_rfl
    have n1 : Realizes _ hyps (max F.depth G.depth + 2)
        (4 * F.size + 3 + (2 * F.size + G.size + 2)) (neg F :: [F] ⟹ [G]) :=
      n0.weaken_le (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)
    have g0 : Realizes _ hyps (max F.depth G.depth + 2) (2 * G.size + 1) ([G] ⟹ [G]) :=
      (Realizes.ax G).mono_bounds (by omega) le_rfl
    have g1 : Realizes _ hyps (max F.depth G.depth + 2)
        (2 * G.size + 1 + (F.size + 2 * G.size + 1)) (G :: [F] ⟹ [G]) :=
      g0.weaken_le (List.cons_subset_cons G (List.nil_subset _)) (List.Subset.refl _)
        (by seq_arith) (by seq_arith)
    exact (n1.or_left₂ g1).mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `orNegElim.pack`. -/
def orNegElim.gen [DecidableEq V] (F G : Formula V) : Derivation V := (orNegElim.pack F G).1

theorem Realizes.or_neg_elim [DecidableEq V] (F G : Formula V) :
    Realizes (orNegElim.gen F G) hyps (max F.depth G.depth + 2) (9 * (F.size + G.size) + 10)
      ([Formula.or [neg F, G], F] ⟹ [G]) :=
  (orNegElim.pack F G).2

example : type_of% @Derives.or_neg_elim.{u} := fun F G => by
  classical
  exact (Realizes.or_neg_elim F G).derives

/-- Pack of `PTK.Derives.iffFormula_elim`: a pair of generators, one per direction. -/
@[blueprint "uni:eq-iff-elim-pack"
  (statement := /-- \emph{Elimination of the equivalence formula, as a pair of generators.}
    Modus ponens for a conjunct and conjunction left realize, with
    $D=\mathrm{dp}(F\leftrightarrow G)$,
    $\mathsf{PTK}[D,\ 15(|F|+|G|)+21]\vdash_{\mathcal H}(F\leftrightarrow G),F\Rightarrow G$
    and $\mathsf{PTK}[D,\ 15(|F|+|G|)+21]\vdash_{\mathcal H}(F\leftrightarrow G),G\Rightarrow F$.
    -/)]
def iffFormulaElim.pack [DecidableEq V] (F G : Formula V) :
    {ρ : Derivation V × Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ.1 hyps (iffFormula F G).depth (15 * (F.size + G.size) + 21)
          ([iffFormula F G, F] ⟹ [G]) ∧
        Realizes ρ.2 hyps (iffFormula F G).depth (15 * (F.size + G.size) + 21)
          ([iffFormula F G, G] ⟹ [F])} :=
  ⟨(_, _), fun {hyps} => by
    rw [depth_iffFormula]
    constructor
    · have o := Realizes.or_neg_elim (hyps := hyps) F G
      have w : Realizes _ hyps (max F.depth G.depth + 3)
          (9 * (F.size + G.size) + 10 + (3 * (F.size + G.size) + 5))
          (Formula.or [neg F, G] :: Formula.or [neg G, F] :: [F] ⟹ [G]) :=
        (o.mono_bounds (by omega) le_rfl).weaken_le
          (List.cons_subset_cons _ (List.subset_cons_self _ _)) (List.Subset.refl _)
          (by seq_arith) (by seq_arith)
      exact w.and_left₂.mono_bounds (by seq_arith) (by seq_arith)
    · have o := Realizes.or_neg_elim (hyps := hyps) G F
      have w : Realizes _ hyps (max F.depth G.depth + 3)
          (9 * (G.size + F.size) + 10 + (3 * (F.size + G.size) + 5))
          (Formula.or [neg F, G] :: Formula.or [neg G, F] :: [G] ⟹ [F]) :=
        (o.mono_bounds (by omega) le_rfl).weaken_le (List.subset_cons_self _ _)
          (List.Subset.refl _) (by seq_arith) (by seq_arith)
      exact w.and_left₂.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generators of `iffFormulaElim.pack` (the pair). -/
def iffFormulaElim.gen [DecidableEq V] (F G : Formula V) : Derivation V × Derivation V :=
  (iffFormulaElim.pack F G).1

theorem Realizes.iffFormula_elim [DecidableEq V] (F G : Formula V) :
    Realizes (iffFormulaElim.gen F G).1 hyps (iffFormula F G).depth (15 * (F.size + G.size) + 21)
        ([iffFormula F G, F] ⟹ [G]) ∧
      Realizes (iffFormulaElim.gen F G).2 hyps (iffFormula F G).depth
        (15 * (F.size + G.size) + 21) ([iffFormula F G, G] ⟹ [F]) :=
  (iffFormulaElim.pack F G).2

example : type_of% @Derives.iffFormula_elim.{u} := fun F G => by
  classical
  exact ⟨(Realizes.iffFormula_elim F G).1.derives, (Realizes.iffFormula_elim F G).2.derives⟩

/-- Pack of `PTK.Derives.iffFormula_intro`. -/
@[blueprint "uni:eq-iff-intro-pack"
  (statement := /-- \emph{Introduction of the equivalence formula, as a generator.} From
    realizers $\pi_1,\pi_2$ of $F,\Gamma\Rightarrow G,\Delta$ and $G,\Gamma\Rightarrow F,\Delta$:
    negation right, disjunction right and conjunction right realize
    $\mathsf{PTK}[\max(d,\mathrm{dp}(F\leftrightarrow G)),\
    s_1+s_2+6(|F|+|G|+|\Gamma|+|\Delta|)+16]\vdash_{\mathcal H}
    \Gamma\Rightarrow(F\leftrightarrow G),\Delta$. -/)]
def iffFormulaIntro.pack [DecidableEq V] (F G : Formula V) (Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (F :: Γ ⟹ G :: Δ) → Realizes π₂ hyps d s₂ (G :: Γ ⟹ F :: Δ) →
      Realizes ρ hyps (max d (iffFormula F G).depth)
        (s₁ + s₂ + 6 * (F.size + G.size + sizeList Γ + sizeList Δ) + 16)
        (Γ ⟹ iffFormula F G :: Δ)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    rw [depth_iffFormula]
    have a := (h₁.negR.or_right₂).mono_bounds (d' := max d (max F.depth G.depth + 3))
      (by seq_arith) le_rfl
    have b := (h₂.negR.or_right₂).mono_bounds (d' := max d (max F.depth G.depth + 3))
      (by seq_arith) le_rfl
    exact (a.and_right₂ b).mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `iffFormulaIntro.pack`. -/
def iffFormulaIntro.gen [DecidableEq V] (F G : Formula V) (Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) : Derivation V :=
  (iffFormulaIntro.pack F G Γ Δ π₁ π₂).1

theorem Realizes.iffFormula_intro [DecidableEq V] {π₁ π₂ : Derivation V}
    (h₁ : Realizes π₁ hyps d s₁ (F :: Γ ⟹ G :: Δ)) (h₂ : Realizes π₂ hyps d s₂ (G :: Γ ⟹ F :: Δ)) :
    Realizes (iffFormulaIntro.gen F G Γ Δ π₁ π₂) hyps (max d (iffFormula F G).depth)
      (s₁ + s₂ + 6 * (F.size + G.size + sizeList Γ + sizeList Δ) + 16)
      (Γ ⟹ iffFormula F G :: Δ) :=
  (iffFormulaIntro.pack F G Γ Δ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.iffFormula_intro.{u} := fun h₁ h₂ => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (h₁.iffFormula_intro h₂).derives

/-- Pack of `PTK.Derives.and_iff_elim`: a pair of generators. -/
@[blueprint "uni:eq-and-iff-elim-pack"
  (statement := /-- \emph{Elimination of an equivalence that is an argument of a conjunction,
    as a pair of generators.} Conjunction elimination cut with the elimination of the
    equivalence realizes, for a list $\mathbf A$ of total size $n$ containing
    $F\leftrightarrow G$, $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 21n]\vdash_{\mathcal H}
    \bigwedge\mathbf A,F\Rightarrow G$ and the converse. -/)]
def andIffElim.pack [DecidableEq V] (F G : Formula V) (As : List (Formula V)) :
    {ρ : Derivation V × Derivation V // ∀ {hyps : Set (Sequent V)}, iffFormula F G ∈ As →
      Realizes ρ.1 hyps (depthList As + 1) (21 * sizeList As) ([Formula.and As, F] ⟹ [G]) ∧
        Realizes ρ.2 hyps (depthList As + 1) (21 * sizeList As) ([Formula.and As, G] ⟹ [F])} :=
  ⟨(_, _), fun {hyps} h => by
    have hs := size_le_sizeList h
    have hd := depth_le_depthList h
    have hsz := size_iffFormula F G
    have hdp := depth_iffFormula F G
    have e : Realizes _ hyps (depthList As + 1) (6 * sizeList As + 6)
        ([Formula.and As] ⟹ [iffFormula F G]) := Realizes.and_elim h
    have i := Realizes.iffFormula_elim (hyps := hyps) F G
    constructor
    · exact (e.cut_le (i.1.mono_bounds (by omega) le_rfl) (Γ := [Formula.and As, F]) (Δ := [G])
        (L := sizeList As + F.size + G.size + 2)
        (List.cons_subset_cons _ (List.nil_subset _)) (List.subset_cons_self _ _)
        (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
        (by omega)).mono_bounds le_rfl (by omega)
    · exact (e.cut_le (i.2.mono_bounds (by omega) le_rfl) (Γ := [Formula.and As, G]) (Δ := [F])
        (L := sizeList As + F.size + G.size + 2)
        (List.cons_subset_cons _ (List.nil_subset _)) (List.subset_cons_self _ _)
        (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
        (by omega)).mono_bounds le_rfl (by omega)⟩

/-- The generators of `andIffElim.pack` (the pair). -/
def andIffElim.gen [DecidableEq V] (F G : Formula V) (As : List (Formula V)) :
    Derivation V × Derivation V :=
  (andIffElim.pack F G As).1

theorem Realizes.and_iff_elim [DecidableEq V] {As : List (Formula V)} (h : iffFormula F G ∈ As) :
    Realizes (andIffElim.gen F G As).1 hyps (depthList As + 1) (21 * sizeList As)
        ([Formula.and As, F] ⟹ [G]) ∧
      Realizes (andIffElim.gen F G As).2 hyps (depthList As + 1) (21 * sizeList As)
        ([Formula.and As, G] ⟹ [F]) :=
  (andIffElim.pack F G As).2 h

example : type_of% @Derives.and_iff_elim.{u} := fun h => by
  classical
  exact ⟨(Realizes.and_iff_elim h).1.derives, (Realizes.and_iff_elim h).2.derives⟩

/-! ### The equality formula: elimination -/

/-- Pack of `PTK.Derives.eqFormula_elim_sign`: a pair of generators. -/
@[blueprint "uni:eq-elim-sign-pack"
  (statement := /-- \emph{Elimination of the equality formula, sign bits, as a pair of
    generators.} The elimination of the argument $x^\pm\leftrightarrow y^\pm$ of the conjunction
    realizes, with $N=|x|+|y|$ and $D=\mathrm{dp}(\mathrm{Eq}(x,y))$,
    $\mathsf{PTK}[D,\ 60(N+1)^2]\vdash_{\mathcal H}\mathrm{Eq}(x,y),x^\pm\Rightarrow y^\pm$ and
    the converse. -/)]
def eqFormulaElimSign.pack [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    {ρ : Derivation V × Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ.1 hyps (eqFormula x y).depth (60 * (x.size + y.size + 1) ^ 2)
          ([eqFormula x y, x.sign] ⟹ [y.sign]) ∧
        Realizes ρ.2 hyps (eqFormula x y).depth (60 * (x.size + y.size + 1) ^ 2)
          ([eqFormula x y, y.sign] ⟹ [x.sign])} :=
  ⟨(_, _), fun {hyps} => by
    have h := Realizes.and_iff_elim (hyps := hyps) (sign_mem_eqArgs x y)
    have hs := eqElim_size_le _ _ (sizeList_eqArgs_le x y)
    rw [depth_eqFormula_eq]
    exact ⟨h.1.mono_bounds le_rfl hs, h.2.mono_bounds le_rfl hs⟩⟩

/-- The generators of `eqFormulaElimSign.pack` (the pair). -/
def eqFormulaElimSign.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    Derivation V × Derivation V :=
  (eqFormulaElimSign.pack x y).1

theorem Realizes.eqFormula_elim_sign [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    Realizes (eqFormulaElimSign.gen x y).1 hyps (eqFormula x y).depth
        (60 * (x.size + y.size + 1) ^ 2) ([eqFormula x y, x.sign] ⟹ [y.sign]) ∧
      Realizes (eqFormulaElimSign.gen x y).2 hyps (eqFormula x y).depth
        (60 * (x.size + y.size + 1) ^ 2) ([eqFormula x y, y.sign] ⟹ [x.sign]) :=
  (eqFormulaElimSign.pack x y).2

example : type_of% @Derives.eqFormula_elim_sign.{u} := fun x y => by
  classical
  exact ⟨(Realizes.eqFormula_elim_sign x y).1.derives,
    (Realizes.eqFormula_elim_sign x y).2.derives⟩

/-- Pack of `PTK.Derives.eqFormula_elim_mag`: a pair of generators; the case distinction of the
library proof on `i < max B B'` is an `if` on the data. -/
@[blueprint "uni:eq-elim-mag-pack"
  (statement := /-- \emph{Elimination of the equality formula, magnitude bits, as a pair of
    generators.} For $i<\max(B,B')$ the elimination of the argument
    $x_{[i]}\leftrightarrow y_{[i]}$, for $i\ge\max(B,B')$ the weakened initial sequent
    $\bot\Rightarrow\bot$, realize $\mathsf{PTK}[D,\ 60(N+1)^2]\vdash_{\mathcal H}
    \mathrm{Eq}(x,y),x_{[i]}\Rightarrow y_{[i]}$ and the converse. -/)]
def eqFormulaElimMag.pack [DecidableEq V] (x : Interface V B) (y : Interface V B') (i : ℕ) :
    {ρ : Derivation V × Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ.1 hyps (eqFormula x y).depth (60 * (x.size + y.size + 1) ^ 2)
          ([eqFormula x y, magAt x i] ⟹ [magAt y i]) ∧
        Realizes ρ.2 hyps (eqFormula x y).depth (60 * (x.size + y.size + 1) ^ 2)
          ([eqFormula x y, magAt y i] ⟹ [magAt x i])} :=
  ⟨if i < max B B' then (_, _) else (_, _), fun {hyps} => by
    split_ifs with hi
    · have h := Realizes.and_iff_elim (hyps := hyps) (magAt_mem_eqArgs x y hi)
      have hs := eqElim_size_le _ _ (sizeList_eqArgs_le x y)
      rw [depth_eqFormula_eq]
      exact ⟨h.1.mono_bounds le_rfl hs, h.2.mono_bounds le_rfl hs⟩
    · have hx : magAt x i = Formula.bot := magAt_of_le x (by omega)
      have hy : magAt y i = Formula.bot := magAt_of_le y (by omega)
      rw [hx, hy]
      have h1 : 1 ≤ (eqFormula x y).depth := by
        rw [depth_eqFormula_eq]
        omega
      have a : Realizes _ hyps (eqFormula x y).depth 3
          ([(Formula.bot : Formula V)] ⟹ [Formula.bot]) :=
        (Realizes.ax Formula.bot).mono_bounds (by seq_arith) (by seq_arith)
      have w := a.weaken_le (Γ' := [eqFormula x y, Formula.bot]) (Δ' := [Formula.bot])
        (L := (eqFormula x y).size + 3) (List.subset_cons_self _ _) (List.Subset.refl _)
        (by seq_arith) (by seq_arith)
      have hs := eqElim_bot_size_le _ _ (size_eqFormula_le x y)
      exact ⟨w.mono_bounds le_rfl hs, w.mono_bounds le_rfl hs⟩⟩

/-- The generators of `eqFormulaElimMag.pack` (the pair). -/
def eqFormulaElimMag.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') (i : ℕ) :
    Derivation V × Derivation V :=
  (eqFormulaElimMag.pack x y i).1

theorem Realizes.eqFormula_elim_mag [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (i : ℕ) :
    Realizes (eqFormulaElimMag.gen x y i).1 hyps (eqFormula x y).depth
        (60 * (x.size + y.size + 1) ^ 2) ([eqFormula x y, magAt x i] ⟹ [magAt y i]) ∧
      Realizes (eqFormulaElimMag.gen x y i).2 hyps (eqFormula x y).depth
        (60 * (x.size + y.size + 1) ^ 2) ([eqFormula x y, magAt y i] ⟹ [magAt x i]) :=
  (eqFormulaElimMag.pack x y i).2

example : type_of% @Derives.eqFormula_elim_mag.{u} := fun x y i => by
  classical
  exact ⟨(Realizes.eqFormula_elim_mag x y i).1.derives,
    (Realizes.eqFormula_elim_mag x y i).2.derives⟩

/-- Pack of `PTK.Derives.eqFormula_elim_sign_ctx`: a pair of generators. -/
@[blueprint "uni:eq-elim-sign-ctx-pack"
  (statement := /-- \emph{Elimination with a context, sign bits, as a pair of generators.} The
    elimination of the sign bits weakened to the context realizes, if
    $\mathrm{Eq}(x,y)\in\Gamma$ and $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$,
    $\mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}
    x^\pm,\Gamma\Rightarrow y^\pm,\Delta$ and the converse. -/)]
def eqFormulaElimSignCtx.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) :
    {ρ : Derivation V × Derivation V // ∀ {hyps : Set (Sequent V)} {d : ℕ},
      eqFormula x y ∈ Γ → Sequent.depth (Γ ⟹ Δ) ≤ d →
      Realizes ρ.1 hyps d (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
          (x.sign :: Γ ⟹ y.sign :: Δ) ∧
        Realizes ρ.2 hyps d (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
          (y.sign :: Γ ⟹ x.sign :: Δ)} :=
  ⟨(_, _), fun {hyps d} hΓ hd => by
    have he : (eqFormula x y).depth ≤ d := depth_le_of_mem_ante hΓ hd
    have h := Realizes.eqFormula_elim_sign (hyps := hyps) x y
    have hx := size_sign_le x
    have hy := size_sign_le y
    have hsz := eqCtx_size_le (x.size + y.size) (x.sign.size + y.sign.size)
      (sizeList Γ + sizeList Δ) (by omega)
    exact ⟨((h.1.mono_bounds he le_rfl).weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith),
      ((h.2.mono_bounds he le_rfl).weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith)⟩⟩

/-- The generators of `eqFormulaElimSignCtx.pack` (the pair). -/
def eqFormulaElimSignCtx.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) : Derivation V × Derivation V :=
  (eqFormulaElimSignCtx.pack x y Γ Δ).1

theorem Realizes.eqFormula_elim_sign_ctx [DecidableEq V] (x : Interface V B)
    (y : Interface V B') (hΓ : eqFormula x y ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Realizes (eqFormulaElimSignCtx.gen x y Γ Δ).1 hyps d
        (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
        (x.sign :: Γ ⟹ y.sign :: Δ) ∧
      Realizes (eqFormulaElimSignCtx.gen x y Γ Δ).2 hyps d
        (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
        (y.sign :: Γ ⟹ x.sign :: Δ) :=
  (eqFormulaElimSignCtx.pack x y Γ Δ).2 hΓ hd

example : type_of% @Derives.eqFormula_elim_sign_ctx.{u} := fun x y hΓ hd => by
  classical
  exact ⟨(Realizes.eqFormula_elim_sign_ctx x y hΓ hd).1.derives,
    (Realizes.eqFormula_elim_sign_ctx x y hΓ hd).2.derives⟩

/-- Pack of `PTK.Derives.eqFormula_elim_mag_ctx`: a pair of generators. -/
@[blueprint "uni:eq-elim-mag-ctx-pack"
  (statement := /-- \emph{Elimination with a context, magnitude bits, as a pair of generators.}
    The elimination of the magnitude bits at $i$ weakened to the context realizes, if
    $\mathrm{Eq}(x,y)\in\Gamma$ and $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$,
    $\mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}
    x_{[i]},\Gamma\Rightarrow y_{[i]},\Delta$ and the converse. -/)]
def eqFormulaElimMagCtx.pack [DecidableEq V] (x : Interface V B) (y : Interface V B') (i : ℕ)
    (Γ Δ : List (Formula V)) :
    {ρ : Derivation V × Derivation V // ∀ {hyps : Set (Sequent V)} {d : ℕ},
      eqFormula x y ∈ Γ → Sequent.depth (Γ ⟹ Δ) ≤ d →
      Realizes ρ.1 hyps d (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
          (magAt x i :: Γ ⟹ magAt y i :: Δ) ∧
        Realizes ρ.2 hyps d (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
          (magAt y i :: Γ ⟹ magAt x i :: Δ)} :=
  ⟨(_, _), fun {hyps d} hΓ hd => by
    have he : (eqFormula x y).depth ≤ d := depth_le_of_mem_ante hΓ hd
    have h := Realizes.eqFormula_elim_mag (hyps := hyps) x y i
    have hx := size_magAt_le x i
    have hy := size_magAt_le y i
    have hsz := eqCtx_size_le (x.size + y.size) ((magAt x i).size + (magAt y i).size)
      (sizeList Γ + sizeList Δ) (by omega)
    exact ⟨((h.1.mono_bounds he le_rfl).weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith),
      ((h.2.mono_bounds he le_rfl).weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith)⟩⟩

/-- The generators of `eqFormulaElimMagCtx.pack` (the pair). -/
def eqFormulaElimMagCtx.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') (i : ℕ)
    (Γ Δ : List (Formula V)) : Derivation V × Derivation V :=
  (eqFormulaElimMagCtx.pack x y i Γ Δ).1

theorem Realizes.eqFormula_elim_mag_ctx [DecidableEq V] (x : Interface V B)
    (y : Interface V B') (i : ℕ) (hΓ : eqFormula x y ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Realizes (eqFormulaElimMagCtx.gen x y i Γ Δ).1 hyps d
        (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
        (magAt x i :: Γ ⟹ magAt y i :: Δ) ∧
      Realizes (eqFormulaElimMagCtx.gen x y i Γ Δ).2 hyps d
        (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
        (magAt y i :: Γ ⟹ magAt x i :: Δ) :=
  (eqFormulaElimMagCtx.pack x y i Γ Δ).2 hΓ hd

example : type_of% @Derives.eqFormula_elim_mag_ctx.{u} := fun x y i hΓ hd => by
  classical
  exact ⟨(Realizes.eqFormula_elim_mag_ctx x y i hΓ hd).1.derives,
    (Realizes.eqFormula_elim_mag_ctx x y i hΓ hd).2.derives⟩

/-! ### The equality formula: introduction -/

/-- The arguments of the equality formula over the list of positions (the form in which the
generators of this file read them). -/
@[blueprint "uni:eq-args-range"
  (statement := /-- The arguments of $\mathrm{Eq}(x,y)$ are
    $x^\pm\leftrightarrow y^\pm$ followed by $x_{[i]}\leftrightarrow y_{[i]}$ for
    $i=0,\dots,\max(B,B')-1$. -/)]
theorem _root_.TC0SubExp.Cert.eqArgs_eq_range (x : Interface V B) (y : Interface V B') :
    eqArgs x y = iffFormula x.sign y.sign ::
      (List.range (max B B')).map fun i => iffFormula (magAt x i) (magAt y i) := by
  unfold eqArgs
  congr 1
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp

/-- The generator of `PTK.Derives.eqFormula_intro`: the introductions of the equivalences of
the sign bits and of the magnitude bits at the positions `i < max B B'`, then conjunction
right. The premise derivations are `π₁`, `π₂` (sign bits) and the families `σ₁`, `σ₂` on the
positions (magnitude bits). -/
@[blueprint "uni:eq-intro-gen"
  (statement := /-- The generator of the introduction of the equality formula: the
    introduction of $x^\pm\leftrightarrow y^\pm$ from $\pi_1,\pi_2$, the introductions of
    $x_{[i]}\leftrightarrow y_{[i]}$ from $\sigma_1(i),\sigma_2(i)$ for $i<\max(B,B')$, and the
    conclusion $\Gamma\Rightarrow\mathrm{Eq}(x,y),\Delta$. -/)]
def eqFormulaIntro.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) (σ₁ σ₂ : ℕ → Derivation V) :
    Derivation V :=
  iffFormulaIntro.gen x.sign y.sign Γ Δ π₁ π₂ ++
    (List.range (max B B')).flatMap (fun i =>
      iffFormulaIntro.gen (magAt x i) (magAt y i) Γ Δ (σ₁ i) (σ₂ i)) ++
    [Γ ⟹ eqFormula x y :: Δ]

/-- `eqFormulaIntro.gen` is the rule `andR` applied over the positions `0, …, max B B'`. -/
@[blueprint "uni:eq-intro-gen-eq"
  (statement := /-- The generator of the introduction of the equality formula is the rule
    of conjunction right applied over the positions $0,\dots,\max(B,B')$ (position $0$ the
    sign bits, position $i+1$ the magnitude bits at $i$). -/)]
theorem eqFormulaIntro.gen_eq [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) (σ₁ σ₂ : ℕ → Derivation V) :
    eqFormulaIntro.gen x y Γ Δ π₁ π₂ σ₁ σ₂ =
      genRuleList (.andR (eqArgs x y) Γ Δ) (List.range (max B B' + 1)) fun k =>
        if k = 0 then iffFormulaIntro.gen x.sign y.sign Γ Δ π₁ π₂ else
          iffFormulaIntro.gen (magAt x (k - 1)) (magAt y (k - 1)) Γ Δ (σ₁ (k - 1))
            (σ₂ (k - 1)) := by
  simp only [eqFormulaIntro.gen, genRuleList, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map, ↓reduceIte, Nat.succ_ne_zero]
  rfl

/-- Pack of `PTK.Derives.eqFormula_intro`. -/
@[blueprint "uni:eq-intro-pack"
  (statement := /-- \emph{Introduction of the equality formula, as a generator.} If
    $\pi_1,\pi_2$ realize $\mathsf{PTK}[d,s]\vdash_{\mathcal H}x^\pm,\Gamma\Rightarrow
    y^\pm,\Delta$ and the converse, and $\sigma_1(i),\sigma_2(i)$ realize the same for
    $x_{[i]},y_{[i]}$, $i<\max(B,B')$, then the generator realizes
    $\mathsf{PTK}[\max(d,\mathrm{dp}(\mathrm{Eq}(x,y))),\ N(2s+8(N+|\Gamma|+|\Delta|)+23)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y),\Delta$. -/)]
def eqFormulaIntro.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (π₁ π₂ : Derivation V) (σ₁ σ₂ : ℕ → Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π₁ hyps d s (x.sign :: Γ ⟹ y.sign :: Δ) ∧
        Realizes π₂ hyps d s (y.sign :: Γ ⟹ x.sign :: Δ) →
      (∀ i, i < max B B' → Realizes (σ₁ i) hyps d s (magAt x i :: Γ ⟹ magAt y i :: Δ) ∧
        Realizes (σ₂ i) hyps d s (magAt y i :: Γ ⟹ magAt x i :: Δ)) →
      Realizes ρ hyps (max d (eqFormula x y).depth)
        ((x.size + y.size) * (2 * s + 8 * (x.size + y.size + sizeList Γ + sizeList Δ) + 23))
        (Γ ⟹ eqFormula x y :: Δ)} :=
  ⟨eqFormulaIntro.gen x y Γ Δ π₁ π₂ σ₁ σ₂, fun {hyps d s} hsign hmag => by
    have hxs := size_sign_le x
    have hys := size_sign_le y
    have hde := depth_eqFormula_eq x y
    /- Every argument of the conjunction is introduced by the introduction of the equivalence
    formula, with a uniform size; the arguments are indexed by `0, …, max B B'`. -/
    have key : ∀ k ∈ List.range (max B B' + 1),
        Realizes (if k = 0 then iffFormulaIntro.gen x.sign y.sign Γ Δ π₁ π₂ else
          iffFormulaIntro.gen (magAt x (k - 1)) (magAt y (k - 1)) Γ Δ (σ₁ (k - 1))
            (σ₂ (k - 1))) hyps (max d (eqFormula x y).depth)
          (2 * s + 6 * (x.size + y.size + sizeList Γ + sizeList Δ) + 16)
          ((fun k => Γ ⟹ (if k = 0 then iffFormula x.sign y.sign else
            iffFormula (magAt x (k - 1)) (magAt y (k - 1))) :: Δ) k) := by
      intro k hk
      rcases k with _ | i
      · have hAd := depth_le_depthList (sign_mem_eqArgs x y)
        simp only [↓reduceIte]
        exact (hsign.1.iffFormula_intro hsign.2).mono_bounds (by omega) (by omega)
      · have hi : i < max B B' := by
          have := List.mem_range.1 hk
          omega
        have hAd := depth_le_depthList (magAt_mem_eqArgs x y hi)
        have hxi := size_magAt_le x i
        have hyi := size_magAt_le y i
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact ((hmag i hi).1.iffFormula_intro (hmag i hi).2).mono_bounds (by omega) (by omega)
    have hr : (Rule.andR (eqArgs x y) Γ Δ).premises = (List.range (max B B' + 1)).map
        (fun k => Γ ⟹ (if k = 0 then iffFormula x.sign y.sign else
          iffFormula (magAt x (k - 1)) (magAt y (k - 1))) :: Δ) := by
      change (eqArgs x y).map (fun A => Γ ⟹ A :: Δ) = _
      rw [eqArgs_eq_range, List.range_succ_eq_map]
      simp
    /- Conjunction right over the positions. -/
    have c := Realizes.of_rule (.andR (eqArgs x y) Γ Δ) _ hr key
    rw [sum_map_const, List.length_range, ← eqFormulaIntro.gen_eq] at c
    change Realizes _ hyps (max _ (Sequent.depth (Γ ⟹ Formula.and (eqArgs x y) :: Δ)))
      (_ + Sequent.size (Γ ⟹ Formula.and (eqArgs x y) :: Δ))
      (Γ ⟹ Formula.and (eqArgs x y) :: Δ) at c
    have hΓΔ : Sequent.depth (Γ ⟹ Δ) ≤ d := by
      have := hsign.1.depth_le
      seq_arith
    have h1 := width_succ_le_size x
    have h2 := width_succ_le_size y
    have hfin := eqIntro_size_le (max B B' + 1) x.size y.size s (sizeList Γ) (sizeList Δ)
      (sizeList (eqArgs x y)) (by omega) (by omega) (sizeList_eqArgs_le x y)
    exact c.mono_bounds (by seq_arith) (by seq_arith)⟩

theorem Realizes.eqFormula_intro [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) {π₁ π₂ : Derivation V} {σ₁ σ₂ : ℕ → Derivation V}
    (hsign : Realizes π₁ hyps d s (x.sign :: Γ ⟹ y.sign :: Δ) ∧
      Realizes π₂ hyps d s (y.sign :: Γ ⟹ x.sign :: Δ))
    (hmag : ∀ i, i < max B B' → Realizes (σ₁ i) hyps d s (magAt x i :: Γ ⟹ magAt y i :: Δ) ∧
      Realizes (σ₂ i) hyps d s (magAt y i :: Γ ⟹ magAt x i :: Δ)) :
    Realizes (eqFormulaIntro.gen x y Γ Δ π₁ π₂ σ₁ σ₂) hyps (max d (eqFormula x y).depth)
      ((x.size + y.size) * (2 * s + 8 * (x.size + y.size + sizeList Γ + sizeList Δ) + 23))
      (Γ ⟹ eqFormula x y :: Δ) :=
  (eqFormulaIntro.pack x y Γ Δ π₁ π₂ σ₁ σ₂).2 hsign hmag

example : type_of% @Derives.eqFormula_intro.{u} :=
    fun {V hyps d s B B'} x y Γ Δ hsign hmag => by
  classical
  obtain ⟨π₁, h₁⟩ := hsign.1.exists_realizes
  obtain ⟨π₂, h₂⟩ := hsign.2.exists_realizes
  have hex : ∀ i, ∃ ρ : Derivation V × Derivation V, i < max B B' →
      Realizes ρ.1 hyps d s (magAt x i :: Γ ⟹ magAt y i :: Δ) ∧
        Realizes ρ.2 hyps d s (magAt y i :: Γ ⟹ magAt x i :: Δ) := fun i => by
    by_cases hi : i < max B B'
    · obtain ⟨ρ₁, g₁⟩ := (hmag i hi).1.exists_realizes
      obtain ⟨ρ₂, g₂⟩ := (hmag i hi).2.exists_realizes
      exact ⟨(ρ₁, ρ₂), fun _ => ⟨g₁, g₂⟩⟩
    · exact ⟨([], []), fun h => absurd h hi⟩
  choose ρ hρ using hex
  exact (Realizes.eqFormula_intro x y Γ Δ (σ₁ := fun i => (ρ i).1) (σ₂ := fun i => (ρ i).2)
    ⟨h₁, h₂⟩ hρ).derives

/-! ### The equality formula and the equality judgement `x ≐ y` -/

/-- Every sequent of `x ≐ y` is `[F] ⟹ [G]` for an argument `F ⟺ G` or `G ⟺ F` of the
equality formula, with `|F| + |G| ≤ |x| + |y|`. -/
@[blueprint "uni:eq-mem-eqseqs-args"
  (statement := /-- Every sequent of $x\doteq y$ is $F\Rightarrow G$ where
    $F\leftrightarrow G$ or $G\leftrightarrow F$ is an argument of $\mathrm{Eq}(x,y)$ and
    $|F|+|G|\le|x|+|y|$. -/)]
theorem _root_.TC0SubExp.Cert.exists_of_mem_eqSeqs {x : Interface V B} {y : Interface V B'}
    {T : Sequent V} (hT : T ∈ (x ≐ y)) :
    ∃ F G : Formula V, T = ([F] ⟹ [G]) ∧
      (iffFormula F G ∈ eqArgs x y ∨ iffFormula G F ∈ eqArgs x y) ∧
      F.size + G.size ≤ x.size + y.size := by
  rcases mem_eqSeqs_iff.1 hT with (rfl | rfl) | ⟨i, hi, rfl | rfl⟩
  · have := size_sign_le x
    have := size_sign_le y
    exact ⟨_, _, rfl, Or.inl (sign_mem_eqArgs x y), by omega⟩
  · have := size_sign_le x
    have := size_sign_le y
    exact ⟨_, _, rfl, Or.inr (sign_mem_eqArgs x y), by omega⟩
  · have := size_magAt_le x i
    have := size_magAt_le y i
    exact ⟨_, _, rfl, Or.inl (magAt_mem_eqArgs x y hi), by omega⟩
  · have := size_magAt_le x i
    have := size_magAt_le y i
    exact ⟨_, _, rfl, Or.inr (magAt_mem_eqArgs x y hi), by omega⟩

/-- The elimination of an argument of a conjunction in the direction that the list allows:
the first component of `andIffElim.gen F G As` if `F ⟺ G` is a member, else the second
component of `andIffElim.gen G F As`. -/
@[blueprint "uni:and-iff-elim-either-gen"
  (statement := /-- The elimination of an argument of a conjunction in the direction that the
    list allows: by a membership test, the elimination of $F\leftrightarrow G$ in the first
    direction or of $G\leftrightarrow F$ in the second. -/)]
def andIffElimEither.gen [DecidableEq V] (F G : Formula V) (As : List (Formula V)) :
    Derivation V :=
  if iffFormula F G ∈ As then (andIffElim.gen F G As).1 else (andIffElim.gen G F As).2

@[blueprint "uni:and-iff-elim-either"
  (statement := /-- If $F\leftrightarrow G$ or $G\leftrightarrow F$ is a member of a list
    $\mathbf A$ of total size $n$, the generator realizes
    $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 21n]\vdash_{\mathcal H}
    \bigwedge\mathbf A,F\Rightarrow G$. -/)]
theorem Realizes.and_iff_elim_either [DecidableEq V] {As : List (Formula V)}
    (h : iffFormula F G ∈ As ∨ iffFormula G F ∈ As) :
    Realizes (andIffElimEither.gen F G As) hyps (depthList As + 1) (21 * sizeList As)
      ([Formula.and As, F] ⟹ [G]) := by
  unfold andIffElimEither.gen
  split_ifs with hm
  · exact (Realizes.and_iff_elim hm).1
  · exact (Realizes.and_iff_elim (h.resolve_left hm)).2

/-- The generator of `PTK.Derives.eqSeqs_of_eqFormula`, as a function of the sequent `T` of
`x ≐ y`: `T = [F] ⟹ [G]` (read by `headD`), the elimination of the argument of the equality
formula in the direction of `T`, weakened to the context. -/
@[blueprint "uni:eqseqs-of-formula-gen"
  (statement := /-- The generator of the passage from the equality formula to the equality
    judgement: for a sequent $T=(F\Rightarrow G)$ of $x\doteq y$, the elimination of the
    argument $F\leftrightarrow G$ (or $G\leftrightarrow F$, by a membership test) of
    $\mathrm{Eq}(x,y)$, weakened to the context. -/)]
def eqSeqsOfEqFormula.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (T : Sequent V) : Derivation V :=
  weakenPair.gen (eqFormula x y) (T.ante.headD Formula.bot) (T.succ.headD Formula.bot) Γ Δ
    (andIffElimEither.gen (T.ante.headD Formula.bot) (T.succ.headD Formula.bot) (eqArgs x y))

/-- Pack of `PTK.Derives.eqSeqs_of_eqFormula`: the family of generators on the sequents. -/
@[blueprint "uni:eqseqs-of-formula-pack"
  (statement := /-- \emph{From the equality formula to the equality judgement, as a family of
    generators.} If $\mathrm{Eq}(x,y)\in\Gamma$ and $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$,
    the generator at every sequent $T$ of $x\doteq y$ realizes
    $\mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}T[\Gamma,\Delta]$. -/)]
def eqSeqsOfEqFormula.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) :
    {σ : Sequent V → Derivation V // ∀ {hyps : Set (Sequent V)} {d : ℕ},
      eqFormula x y ∈ Γ → Sequent.depth (Γ ⟹ Δ) ≤ d →
      ∀ T ∈ (x ≐ y), Realizes (σ T) hyps d
        (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ)) (T.addCtx Γ Δ)} :=
  ⟨eqSeqsOfEqFormula.gen x y Γ Δ, fun {hyps d} hΓ hd T hT => by
    obtain ⟨F, G, rfl, hm, hs⟩ := exists_of_mem_eqSeqs hT
    have he : (eqFormula x y).depth ≤ d := depth_le_of_mem_ante hΓ hd
    rw [depth_eqFormula_eq] at he
    have h : Realizes (andIffElimEither.gen F G (eqArgs x y)) hyps d
        (60 * (x.size + y.size + 1) ^ 2) ([eqFormula x y, F] ⟹ [G]) :=
      (Realizes.and_iff_elim_either hm).mono_bounds he
        (eqElim_size_le _ _ (sizeList_eqArgs_le x y))
    have hsz := eqCtx_size_le (x.size + y.size) (F.size + G.size) (sizeList Γ + sizeList Δ) hs
    exact (h.weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith)⟩

theorem Realizes.eqSeqs_of_eqFormula [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (hΓ : eqFormula x y ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    ∀ T ∈ (x ≐ y), Realizes (eqSeqsOfEqFormula.gen x y Γ Δ T) hyps d
      (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ)) (T.addCtx Γ Δ) :=
  (eqSeqsOfEqFormula.pack x y Γ Δ).2 hΓ hd

example : type_of% @Derives.eqSeqs_of_eqFormula.{u} := fun x y hΓ hd T hT => by
  classical
  exact (Realizes.eqSeqs_of_eqFormula x y hΓ hd T hT).derives

/-- Pack of `PTK.Derives.eqFormula_of_eqSeqs`: the premises are realized by a family `σ` on
the sequents of `x ≐ y`. -/
@[blueprint "uni:formula-of-eqseqs-pack"
  (statement := /-- \emph{From the equality judgement to the equality formula, as a
    generator.} If $\sigma(T)$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}T[\Gamma,\Delta]$
    for every sequent $T$ of $x\doteq y$, the introduction of the equality formula from the
    $\sigma(T)$ realizes $\mathsf{PTK}[\max(d,\mathrm{dp}(\mathrm{Eq}(x,y))),\
    N(2s+8(N+|\Gamma|+|\Delta|)+23)]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y),\Delta$.
    -/)]
def eqFormulaOfEqSeqs.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (σ : Sequent V → Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      (∀ T ∈ (x ≐ y), Realizes (σ T) hyps d s (T.addCtx Γ Δ)) →
      Realizes ρ hyps (max d (eqFormula x y).depth)
        ((x.size + y.size) * (2 * s + 8 * (x.size + y.size + sizeList Γ + sizeList Δ) + 23))
        (Γ ⟹ eqFormula x y :: Δ)} :=
  ⟨_, fun h =>
    Realizes.eqFormula_intro x y Γ Δ
      ⟨h _ (mem_eqSeqs_iff.2 (Or.inl (Or.inl rfl))),
        h _ (mem_eqSeqs_iff.2 (Or.inl (Or.inr rfl)))⟩
      fun i hi => ⟨h _ (mem_eqSeqs_iff.2 (Or.inr ⟨i, hi, Or.inl rfl⟩)),
        h _ (mem_eqSeqs_iff.2 (Or.inr ⟨i, hi, Or.inr rfl⟩))⟩⟩

/-- The generator of `eqFormulaOfEqSeqs.pack`. -/
def eqFormulaOfEqSeqs.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (σ : Sequent V → Derivation V) : Derivation V :=
  (eqFormulaOfEqSeqs.pack x y Γ Δ σ).1

theorem Realizes.eqFormula_of_eqSeqs [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) {σ : Sequent V → Derivation V}
    (h : ∀ T ∈ (x ≐ y), Realizes (σ T) hyps d s (T.addCtx Γ Δ)) :
    Realizes (eqFormulaOfEqSeqs.gen x y Γ Δ σ) hyps (max d (eqFormula x y).depth)
      ((x.size + y.size) * (2 * s + 8 * (x.size + y.size + sizeList Γ + sizeList Δ) + 23))
      (Γ ⟹ eqFormula x y :: Δ) :=
  (eqFormulaOfEqSeqs.pack x y Γ Δ σ).2 h

example : type_of% @Derives.eqFormula_of_eqSeqs.{u} := fun x y Γ Δ h => by
  classical
  obtain ⟨σ, hσ⟩ := exists_realizers h
  exact (Realizes.eqFormula_of_eqSeqs x y Γ Δ hσ).derives

/-! ### Reflexivity, symmetry, transitivity -/

/-- Pack of `PTK.Derives.eqFormula_refl`. -/
@[blueprint "uni:eq-refl-pack"
  (statement := /-- \emph{Reflexivity, as a generator.} The introduction of the equality
    formula from the initial sequents of the bits of $x$ realizes
    $\mathsf{PTK}[\max(\mathrm{dp}(x),1)+4,\ 50(|x|+1)^2]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}(x,x)$. -/)]
def eqFormulaRefl.pack [DecidableEq V] (x : Interface V B) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (max x.depth 1 + 4) (50 * (x.size + 1) ^ 2) ([] ⟹ [eqFormula x x])} :=
  ⟨_, fun {hyps} => by
    have hb : ∀ F : Formula V, F.depth ≤ max x.depth 1 → F.size ≤ x.size →
        Realizes (ax.gen F) hyps (max x.depth 1) (2 * x.size + 1) (F :: [] ⟹ F :: []) ∧
          Realizes (ax.gen F) hyps (max x.depth 1) (2 * x.size + 1) (F :: [] ⟹ F :: []) :=
      fun F hd hs =>
        ⟨(Realizes.ax F).mono_bounds hd (by omega), (Realizes.ax F).mono_bounds hd (by omega)⟩
    have hsd := depth_sign_le x
    have c := Realizes.eqFormula_intro x x [] []
      (hb x.sign (by omega) (size_sign_le x))
      (fun i _ => hb (magAt x i) (depth_magAt_le x i) (size_magAt_le x i))
    have hd := depth_eqFormula_le x x
    simp only [sizeList_nil, Nat.add_zero] at c
    exact c.mono_bounds (by omega) (eqRefl_size_le x.size)⟩

/-- The generator of `eqFormulaRefl.pack`. -/
def eqFormulaRefl.gen [DecidableEq V] (x : Interface V B) : Derivation V :=
  (eqFormulaRefl.pack x).1

theorem Realizes.eqFormula_refl [DecidableEq V] (x : Interface V B) :
    Realizes (eqFormulaRefl.gen x) hyps (max x.depth 1 + 4) (50 * (x.size + 1) ^ 2)
      ([] ⟹ [eqFormula x x]) :=
  (eqFormulaRefl.pack x).2

example : type_of% @Derives.eqFormula_refl.{u} := fun x => by
  classical
  exact (Realizes.eqFormula_refl x).derives

/-- Pack of `PTK.Derives.eqFormula_symm`. -/
@[blueprint "uni:eq-symm-pack"
  (statement := /-- \emph{Symmetry, as a generator.} The eliminations of $\mathrm{Eq}(x,y)$ at
    every bit and the introduction of $\mathrm{Eq}(y,x)$ with the directions exchanged realize
    $\mathsf{PTK}[\max(\mathrm{dp}(x),\mathrm{dp}(y),1)+4,\ 183(N+1)^3]\vdash_{\mathcal H}
    \mathrm{Eq}(x,y)\Rightarrow\mathrm{Eq}(y,x)$. -/)]
def eqFormulaSymm.pack [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (max (max x.depth y.depth) 1 + 4) (183 * (x.size + y.size + 1) ^ 3)
        ([eqFormula x y] ⟹ [eqFormula y x])} :=
  ⟨_, fun {hyps} => by
    have hd := depth_eqFormula_le x y
    have hd' := depth_eqFormula_le y x
    have hΓ : Sequent.depth ([eqFormula x y] ⟹ ([] : List (Formula V))) ≤
        max (max x.depth y.depth) 1 + 4 := by seq_arith
    have hs := Realizes.eqFormula_elim_sign_ctx (hyps := hyps) x y List.mem_cons_self hΓ
    have hm := fun i =>
      Realizes.eqFormula_elim_mag_ctx (hyps := hyps) x y i List.mem_cons_self hΓ
    have c := Realizes.eqFormula_intro y x [eqFormula x y] [] ⟨hs.2, hs.1⟩
      (fun i _ => ⟨(hm i).2, (hm i).1⟩)
    simp only [sizeList_cons, sizeList_nil, Nat.add_zero] at c
    exact c.mono_bounds (by omega) (eqSymm_size_le _ _ _ (size_eqFormula_le x y))⟩

/-- The generator of `eqFormulaSymm.pack`. -/
def eqFormulaSymm.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    Derivation V :=
  (eqFormulaSymm.pack x y).1

theorem Realizes.eqFormula_symm [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    Realizes (eqFormulaSymm.gen x y) hyps (max (max x.depth y.depth) 1 + 4)
      (183 * (x.size + y.size + 1) ^ 3) ([eqFormula x y] ⟹ [eqFormula y x]) :=
  (eqFormulaSymm.pack x y).2

example : type_of% @Derives.eqFormula_symm.{u} := fun x y => by
  classical
  exact (Realizes.eqFormula_symm x y).derives

/-- Pack of `PTK.Derives.eqFormula_trans`. -/
@[blueprint "uni:eq-trans-pack"
  (statement := /-- \emph{Transitivity, as a generator.} The eliminations of the two
    hypotheses at every bit, composed by cuts, and the introduction of $\mathrm{Eq}(x,z)$
    realize $\mathsf{PTK}[\max(\mathrm{dp}(x),\mathrm{dp}(y),\mathrm{dp}(z),1)+4,\
    400(N+1)^3]\vdash_{\mathcal H}\mathrm{Eq}(x,y),\mathrm{Eq}(y,z)\Rightarrow
    \mathrm{Eq}(x,z)$. -/)]
def eqFormulaTrans.pack [DecidableEq V] {B'' : ℕ} (x : Interface V B) (y : Interface V B')
    (z : Interface V B'') :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (max (max (max x.depth y.depth) z.depth) 1 + 4)
        (400 * (x.size + y.size + z.size + 1) ^ 3)
        ([eqFormula x y, eqFormula y z] ⟹ [eqFormula x z])} :=
  ⟨_, fun {hyps} => by
    obtain ⟨D, hD⟩ : ∃ D, D = max (max (max x.depth y.depth) z.depth) 1 + 4 := ⟨_, rfl⟩
    rw [← hD]
    have h1 := depth_eqFormula_le x y
    have h2 := depth_eqFormula_le y z
    have h3 := depth_eqFormula_le x z
    have hΓ : Sequent.depth ([eqFormula x y, eqFormula y z] ⟹ ([] : List (Formula V))) ≤ D := by
      seq_arith
    have hg := eqTrans_ctx_size_le x.size y.size z.size _ _ (size_eqFormula_le x y)
      (size_eqFormula_le y z)
    have sxy := Realizes.eqFormula_elim_sign_ctx (hyps := hyps) x y
      (Γ := [eqFormula x y, eqFormula y z]) (Δ := []) List.mem_cons_self hΓ
    have syz := Realizes.eqFormula_elim_sign_ctx (hyps := hyps) y z
      (Γ := [eqFormula x y, eqFormula y z]) (Δ := [])
      (List.mem_cons_of_mem _ List.mem_cons_self) hΓ
    have mxy := fun i => Realizes.eqFormula_elim_mag_ctx (hyps := hyps) x y i
      (Γ := [eqFormula x y, eqFormula y z]) (Δ := []) List.mem_cons_self hΓ
    have myz := fun i => Realizes.eqFormula_elim_mag_ctx (hyps := hyps) y z i
      (Γ := [eqFormula x y, eqFormula y z]) (Δ := [])
      (List.mem_cons_of_mem _ List.mem_cons_self) hΓ
    /- The composition at one bit: the generator of each direction is a cut. -/
    have key : ∀ (F G H : Formula V) (π₁ π₂ π₃ π₄ : Derivation V),
        F.size ≤ x.size → G.size ≤ y.size → H.size ≤ z.size →
        (Realizes π₁ hyps D (61 * (x.size + y.size + 1) ^ 2 +
              (sizeList [eqFormula x y, eqFormula y z] + sizeList ([] : List (Formula V))))
            (F :: [eqFormula x y, eqFormula y z] ⟹ [G]) ∧
          Realizes π₂ hyps D (61 * (x.size + y.size + 1) ^ 2 +
              (sizeList [eqFormula x y, eqFormula y z] + sizeList ([] : List (Formula V))))
            (G :: [eqFormula x y, eqFormula y z] ⟹ [F])) →
        (Realizes π₃ hyps D (61 * (y.size + z.size + 1) ^ 2 +
              (sizeList [eqFormula x y, eqFormula y z] + sizeList ([] : List (Formula V))))
            (G :: [eqFormula x y, eqFormula y z] ⟹ [H]) ∧
          Realizes π₄ hyps D (61 * (y.size + z.size + 1) ^ 2 +
              (sizeList [eqFormula x y, eqFormula y z] + sizeList ([] : List (Formula V))))
            (H :: [eqFormula x y, eqFormula y z] ⟹ [G])) →
        Realizes (impTrans.gen F G H [eqFormula x y, eqFormula y z] [] π₁ π₃) hyps D
            (160 * (x.size + y.size + z.size + 1) ^ 2)
            (F :: [eqFormula x y, eqFormula y z] ⟹ [H]) ∧
          Realizes (impTrans.gen H G F [eqFormula x y, eqFormula y z] [] π₄ π₂) hyps D
            (160 * (x.size + y.size + z.size + 1) ^ 2)
            (H :: [eqFormula x y, eqFormula y z] ⟹ [F]) := by
      intro F G H π₁ π₂ π₃ π₄ hF hG hH h₁ h₂
      have hst := eqTrans_step_size_le x.size y.size z.size _ F.size G.size H.size hF hG hH hg
      exact ⟨(h₁.1.imp_trans h₂.1).mono_bounds le_rfl (by seq_arith),
        (h₂.2.imp_trans h₁.2).mono_bounds le_rfl (by seq_arith)⟩
    have c := Realizes.eqFormula_intro x z [eqFormula x y, eqFormula y z] []
      (key _ _ _ _ _ _ _ (size_sign_le x) (size_sign_le y) (size_sign_le z) sxy syz)
      (fun i _ => key _ _ _ _ _ _ _ (size_magAt_le x i) (size_magAt_le y i) (size_magAt_le z i)
        (mxy i) (myz i))
    simp only [sizeList_cons, sizeList_nil, Nat.add_zero] at c
    exact c.mono_bounds (by omega) (eqTrans_size_le _ _ _ _ hg)⟩

/-- The generator of `eqFormulaTrans.pack`. -/
def eqFormulaTrans.gen [DecidableEq V] {B'' : ℕ} (x : Interface V B) (y : Interface V B')
    (z : Interface V B'') : Derivation V :=
  (eqFormulaTrans.pack x y z).1

theorem Realizes.eqFormula_trans [DecidableEq V] {B'' : ℕ} (x : Interface V B)
    (y : Interface V B') (z : Interface V B'') :
    Realizes (eqFormulaTrans.gen x y z) hyps (max (max (max x.depth y.depth) z.depth) 1 + 4)
      (400 * (x.size + y.size + z.size + 1) ^ 3)
      ([eqFormula x y, eqFormula y z] ⟹ [eqFormula x z]) :=
  (eqFormulaTrans.pack x y z).2

example : type_of% @Derives.eqFormula_trans.{u} := fun x y z => by
  classical
  exact (Realizes.eqFormula_trans x y z).derives

/-! ### Transport of nonnegativity -/

/-- Pack of `PTK.Derives.eqFormula_nonneg`. -/
@[blueprint "uni:eq-nonneg-pack"
  (statement := /-- \emph{Transport of nonnegativity, as a generator.} The contraposition of
    the elimination $y^\pm,\mathrm{Eq}(x,y)\Rightarrow x^\pm$, weakened, realizes
    $\mathsf{PTK}[\max(\mathrm{dp}(x),\mathrm{dp}(y),1)+4,\ 90(N+1)^2]\vdash_{\mathcal H}
    \mathrm{Eq}(x,y),\neg x^\pm\Rightarrow\neg y^\pm$. -/)]
def eqFormulaNonneg.pack [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (max (max x.depth y.depth) 1 + 4) (90 * (x.size + y.size + 1) ^ 2)
        ([eqFormula x y, neg x.sign] ⟹ [neg y.sign])} :=
  ⟨_, fun {hyps} => by
    have hd := depth_eqFormula_le x y
    have hΓ : Sequent.depth ([eqFormula x y] ⟹ ([] : List (Formula V))) ≤
        max (max x.depth y.depth) 1 + 4 := by seq_arith
    have hxd := depth_sign_le x
    have hyd := depth_sign_le y
    have hxs := size_sign_le x
    have hys := size_sign_le y
    have hs := Realizes.eqFormula_elim_sign_ctx (hyps := hyps) x y (Γ := [eqFormula x y])
      (Δ := []) List.mem_cons_self hΓ
    have n := ((negCongr.pack _ _ _ _).2 hs.2).mono_bounds
      (d' := max (max x.depth y.depth) 1 + 4) (by omega) le_rfl
    have w := n.weaken_le (Γ' := [eqFormula x y, neg x.sign]) (Δ' := [neg y.sign])
      (L := (eqFormula x y).size + (x.size + y.size) + 3)
      (List.cons_subset.2 ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.cons_subset_cons _ (List.nil_subset _)⟩)
      (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have hfin := eqNonneg_size_le (x.size + y.size) (eqFormula x y).size
      (y.sign.size + x.sign.size) (by omega) (size_eqFormula_le x y)
    exact w.mono_bounds le_rfl (by seq_arith)⟩

/-- The generator of `eqFormulaNonneg.pack`. -/
def eqFormulaNonneg.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    Derivation V :=
  (eqFormulaNonneg.pack x y).1

theorem Realizes.eqFormula_nonneg [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    Realizes (eqFormulaNonneg.gen x y) hyps (max (max x.depth y.depth) 1 + 4)
      (90 * (x.size + y.size + 1) ^ 2) ([eqFormula x y, neg x.sign] ⟹ [neg y.sign]) :=
  (eqFormulaNonneg.pack x y).2

example : type_of% @Derives.eqFormula_nonneg.{u} := fun x y => by
  classical
  exact (Realizes.eqFormula_nonneg x y).derives

/-! ### Congruence of negation -/

/-- Pack of `PTK.Derives.magAt_or_mags`; the case distinction of the library proof on `i < B'`
is an `if` on the data. -/
@[blueprint "uni:eq-magat-or-pack"
  (statement := /-- \emph{A magnitude bit implies the disjunction of the magnitude bits, as a
    generator.} Disjunction introduction for $i<B$, the weakened $\bot\Rightarrow$ for
    $i\ge B$, realize $\mathsf{PTK}[\max_j\mathrm{dp}(y_j)+1,\ 6|y|]\vdash_{\mathcal H}
    y_{[i]}\Rightarrow\bigvee_{j<B}y_j$. -/)]
def magAtOrMags.pack [DecidableEq V] (y : Interface V B') (i : ℕ) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList y.mags + 1) (6 * y.size) ([magAt y i] ⟹ [Formula.or y.mags])} :=
  ⟨if i < B' then _ else _, fun {hyps} => by
    have hy := size_eq_sign_add_mags y
    have hp := size_pos y.sign
    split_ifs with h
    · exact (Realizes.or_intro (magAt_mem_mags y h)).mono_bounds le_rfl (by omega)
    · rw [magAt_of_le y (by omega)]
      have b : Realizes _ hyps (depthList y.mags + 1) 2 ([(Formula.bot : Formula V)] ⟹ []) :=
        (Realizes.thr_succ_nil 0).mono_bounds (by omega) le_rfl
      exact (b.weaken_le (L := sizeList y.mags + 3) (List.Subset.refl _) (List.nil_subset _)
        (by seq_arith) (by seq_arith)).mono_bounds le_rfl (by omega)⟩

/-- The generator of `magAtOrMags.pack`. -/
def magAtOrMags.gen [DecidableEq V] (y : Interface V B') (i : ℕ) : Derivation V :=
  (magAtOrMags.pack y i).1

theorem Realizes.magAt_or_mags [DecidableEq V] (y : Interface V B') (i : ℕ) :
    Realizes (magAtOrMags.gen y i) hyps (depthList y.mags + 1) (6 * y.size)
      ([magAt y i] ⟹ [Formula.or y.mags]) :=
  (magAtOrMags.pack y i).2

example : type_of% @Derives.magAt_or_mags.{u} := fun y i => by
  classical
  exact (Realizes.magAt_or_mags y i).derives

/-- The magnitude bits of an interface over the list of positions. -/
@[blueprint "uni:mags-eq-map-magat"
  (statement := /-- The magnitude bits of a $B$-interface $x$ are $x_{[0]},\dots,x_{[B-1]}$.
    -/)]
theorem _root_.TC0SubExp.Cert.mags_eq_map_magAt (x : Interface V B) :
    x.mags = (List.range B).map (magAt x) := by
  refine List.ext_getElem (by simp [Interface.mags]) fun i h _ => ?_
  simp only [Interface.mags, List.length_ofFn] at h
  simp [Interface.mags, magAt, h]

/-- The generator of `PTK.Derives.or_mags_imp`: disjunction left over the positions `i < B`,
the premise at `i` the cut of `σ i` with the generator of `magAt_or_mags`. -/
@[blueprint "uni:eq-or-mags-gen"
  (statement := /-- The generator of the monotonicity of the disjunction of the magnitude bits:
    for every $i<B$ the cut of $\sigma(i)$ (a derivation of
    $x_{[i]},\Gamma\Rightarrow y_{[i]}$) with $y_{[i]}\Rightarrow\bigvee_jy_j$, then disjunction
    left. -/)]
def orMagsImp.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ : List (Formula V)) (σ : ℕ → Derivation V) : Derivation V :=
  genRuleList (.orL x.mags Γ [Formula.or y.mags]) (List.range B) fun i =>
    cutLe.gen (magAt y i) (magAt x i :: Γ) [] [] [Formula.or y.mags] (magAt x i :: Γ)
      [Formula.or y.mags] (σ i) (magAtOrMags.gen y i)

/-- Pack of `PTK.Derives.or_mags_imp`: the premises are realized by a family `σ` on the
positions. -/
@[blueprint "uni:eq-or-mags-pack"
  (statement := /-- \emph{Monotonicity of the disjunction of the magnitude bits, as a
    generator.} If $\sigma(i)$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}
    x_{[i]},\Gamma\Rightarrow y_{[i]}$ for every $i<B$ (and $d$ bounds the depths), the
    generator realizes $\mathsf{PTK}[d,\ B(s+6|y|+5(L+1))+L+3]\vdash_{\mathcal H}
    \bigvee_{i<B}x_i,\Gamma\Rightarrow\bigvee_{j<B'}y_j$, $L=|x|+|y|+|\Gamma|$. -/)]
def orMagsImp.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ : List (Formula V)) (σ : ℕ → Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      (∀ i, i < B → Realizes (σ i) hyps d s (magAt x i :: Γ ⟹ [magAt y i])) →
      depthList x.mags + 1 ≤ d → depthList y.mags + 1 ≤ d → depthList Γ ≤ d →
      Realizes ρ hyps d
        (B * (s + 6 * y.size + 5 * (x.size + y.size + sizeList Γ + 1)) +
          (x.size + y.size + sizeList Γ + 3))
        (Formula.or x.mags :: Γ ⟹ [Formula.or y.mags])} :=
  ⟨orMagsImp.gen x y Γ σ, fun {hyps d s} hm hx hy hΓ => by
    have hxs := size_eq_sign_add_mags x
    have hys := size_eq_sign_add_mags y
    have hpx := size_pos x.sign
    /- For every position `i < B`: cut `x_[i], Γ ⟹ y_[i]` with `y_[i] ⟹ ⋁ y`. -/
    have key : ∀ i ∈ List.range B, Realizes
        (cutLe.gen (magAt y i) (magAt x i :: Γ) [] [] [Formula.or y.mags] (magAt x i :: Γ)
          [Formula.or y.mags] (σ i) (magAtOrMags.gen y i)) hyps d
        (s + 6 * y.size + 5 * (x.size + y.size + sizeList Γ + 1))
        ((fun i => magAt x i :: Γ ⟹ [Formula.or y.mags]) i) := by
      intro i hi
      have hi := List.mem_range.1 hi
      have hAs := size_le_sizeList (magAt_mem_mags x hi)
      have hAd := depth_le_depthList (magAt_mem_mags x hi)
      have hyi := size_magAt_le y i
      exact (hm i hi).cut_le ((Realizes.magAt_or_mags y i).mono_bounds hy le_rfl)
        (Γ := magAt x i :: Γ) (Δ := [Formula.or y.mags]) (List.Subset.refl _)
        (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _) (by seq_arith)
        (by seq_arith) (by omega)
    have hr : (Rule.orL x.mags Γ [Formula.or y.mags]).premises =
        (List.range B).map fun i => magAt x i :: Γ ⟹ [Formula.or y.mags] := by
      change x.mags.map (fun A => A :: Γ ⟹ [Formula.or y.mags]) = _
      rw [mags_eq_map_magAt x, List.map_map]
      rfl
    /- Disjunction left over the positions. -/
    have c := Realizes.of_rule (.orL x.mags Γ [Formula.or y.mags]) _ hr key
    rw [sum_map_const, List.length_range] at c
    change Realizes _ hyps (max d (Sequent.depth (Formula.or x.mags :: Γ ⟹ [Formula.or y.mags])))
      (_ + Sequent.size (Formula.or x.mags :: Γ ⟹ [Formula.or y.mags]))
      (Formula.or x.mags :: Γ ⟹ [Formula.or y.mags]) at c
    exact c.mono_bounds (by seq_arith) (by seq_arith)⟩

theorem Realizes.or_mags_imp [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ : List (Formula V)) {σ : ℕ → Derivation V}
    (hm : ∀ i, i < B → Realizes (σ i) hyps d s (magAt x i :: Γ ⟹ [magAt y i]))
    (hx : depthList x.mags + 1 ≤ d) (hy : depthList y.mags + 1 ≤ d) (hΓ : depthList Γ ≤ d) :
    Realizes (orMagsImp.gen x y Γ σ) hyps d
      (B * (s + 6 * y.size + 5 * (x.size + y.size + sizeList Γ + 1)) +
        (x.size + y.size + sizeList Γ + 3))
      (Formula.or x.mags :: Γ ⟹ [Formula.or y.mags]) :=
  (orMagsImp.pack x y Γ σ).2 hm hx hy hΓ

example : type_of% @Derives.or_mags_imp.{u} := fun x y Γ hm hx hy hΓ => by
  classical
  obtain ⟨σ, hσ⟩ := exists_realizers (l := List.range _)
    (f := fun i => magAt x i :: Γ ⟹ [magAt y i]) fun i hi => hm i (List.mem_range.1 hi)
  exact (Realizes.or_mags_imp x y Γ (σ := σ) (fun i hi => hσ i (List.mem_range.2 hi))
    hx hy hΓ).derives

/-- Pack of `PTK.Derives.neg_sign_imp`: the premises are a realizer `π` of the converse of the
sign bits and a family `σ` on the positions. -/
@[blueprint "uni:eq-neg-sign-imp-pack"
  (statement := /-- \emph{Monotonicity of the sign bit of the negative, as a generator.} From
    a realizer $\pi$ of $y^\pm,\Gamma\Rightarrow x^\pm$ and realizers $\sigma(i)$ of
    $x_{[i]},\Gamma\Rightarrow y_{[i]}$ ($i<B$): contraposition, the monotonicity of the
    disjunction, weakening, conjunction right and left realize
    $\mathsf{PTK}[d,\ N(s+19(N+|\Gamma|)+42)]\vdash_{\mathcal H}
    \mathsf{Neg}(x)^\pm,\Gamma\Rightarrow\mathsf{Neg}(y)^\pm$. -/)]
def negSignImp.pack [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ : List (Formula V)) (π : Derivation V) (σ : ℕ → Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s (y.sign :: Γ ⟹ [x.sign]) →
      (∀ i, i < B → Realizes (σ i) hyps d s (magAt x i :: Γ ⟹ [magAt y i])) →
      x.neg.sign.depth ≤ d → y.neg.sign.depth ≤ d →
      Realizes ρ hyps d ((x.size + y.size) * (s + 19 * (x.size + y.size + sizeList Γ) + 42))
        (x.neg.sign :: Γ ⟹ [y.neg.sign])} :=
  ⟨_, fun {hyps d s} hs hm hx hy => by
    rw [depth_neg_sign] at hx hy
    rw [neg_sign x, neg_sign y]
    have hxs := size_eq_sign_add_mags x
    have hys := size_eq_sign_add_mags y
    have hΓ : depthList Γ ≤ d := by
      have := hs.depth_le
      seq_arith
    obtain ⟨L, hL⟩ : ∃ L, L = x.size + y.size + sizeList Γ := ⟨_, rfl⟩
    have a1 : Realizes _ hyps d (s + 3 * (L + 3)) (neg x.sign :: Γ ⟹ [neg y.sign]) :=
      ((negCongr.pack _ _ _ _).2 hs).mono_bounds (by omega) (by omega)
    have a2 := Realizes.or_mags_imp x y Γ hm (by omega) (by omega) hΓ
    have b1 : Realizes _ hyps d (s + 3 * (L + 3) + (L + 4))
        (neg x.sign :: Formula.or x.mags :: Γ ⟹ [neg y.sign]) :=
      a1.weaken_le (List.cons_subset_cons _ (List.subset_cons_self _ _)) (List.Subset.refl _)
        (by seq_arith) (by seq_arith)
    have b2 := a2.weaken_le (Γ' := neg x.sign :: Formula.or x.mags :: Γ)
      (Δ' := [Formula.or y.mags]) (L := L + 4) (List.subset_cons_self _ _) (List.Subset.refl _)
      (by seq_arith) (by seq_arith)
    have e := (b1.and_right₂ b2).and_left₂
    have h1 := width_succ_le_size x
    have h2 := width_succ_le_size y
    have hfin := negSign_size_le B s (x.size + y.size) y.size (sizeList Γ) (by omega) (by omega)
    exact e.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `negSignImp.pack`. -/
def negSignImp.gen [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ : List (Formula V)) (π : Derivation V) (σ : ℕ → Derivation V) : Derivation V :=
  (negSignImp.pack x y Γ π σ).1

theorem Realizes.neg_sign_imp [DecidableEq V] (x : Interface V B) (y : Interface V B')
    (Γ : List (Formula V)) {π : Derivation V} {σ : ℕ → Derivation V}
    (hs : Realizes π hyps d s (y.sign :: Γ ⟹ [x.sign]))
    (hm : ∀ i, i < B → Realizes (σ i) hyps d s (magAt x i :: Γ ⟹ [magAt y i]))
    (hx : x.neg.sign.depth ≤ d) (hy : y.neg.sign.depth ≤ d) :
    Realizes (negSignImp.gen x y Γ π σ) hyps d
      ((x.size + y.size) * (s + 19 * (x.size + y.size + sizeList Γ) + 42))
      (x.neg.sign :: Γ ⟹ [y.neg.sign]) :=
  (negSignImp.pack x y Γ π σ).2 hs hm hx hy

example : type_of% @Derives.neg_sign_imp.{u} := fun x y Γ hs hm hx hy => by
  classical
  obtain ⟨π, hπ⟩ := hs.exists_realizes
  obtain ⟨σ, hσ⟩ := exists_realizers (l := List.range _)
    (f := fun i => magAt x i :: Γ ⟹ [magAt y i]) fun i hi => hm i (List.mem_range.1 hi)
  exact (Realizes.neg_sign_imp x y Γ (σ := σ) hπ (fun i hi => hσ i (List.mem_range.2 hi))
    hx hy).derives

/-- Pack of `PTK.Derives.eqFormula_neg`. -/
@[blueprint "uni:eq-neg-pack"
  (statement := /-- \emph{Congruence of negation, as a generator.} The eliminations of
    $\mathrm{Eq}(x,y)$ at every bit, the monotonicity of the sign bit of the negative in both
    directions and the introduction of $\mathrm{Eq}(\mathsf{Neg}\,x,\mathsf{Neg}\,y)$ realize
    $\mathsf{PTK}[\max(\mathrm{dp}(\mathsf{Neg}\,x),\mathrm{dp}(\mathsf{Neg}\,y),1)+4,\
    2000(N+1)^4]\vdash_{\mathcal H}\mathrm{Eq}(x,y)\Rightarrow
    \mathrm{Eq}(\mathsf{Neg}\,x,\mathsf{Neg}\,y)$. -/)]
def eqFormulaNeg.pack [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (max (max x.neg.depth y.neg.depth) 1 + 4)
        (2000 * (x.size + y.size + 1) ^ 4) ([eqFormula x y] ⟹ [eqFormula x.neg y.neg])} :=
  ⟨_, fun {hyps} => by
    obtain ⟨D, hD⟩ : ∃ D, D = max (max x.neg.depth y.neg.depth) 1 + 4 := ⟨_, rfl⟩
    rw [← hD]
    have hxn := depth_neg_eq x
    have hyn := depth_neg_eq y
    have h1 := depth_eqFormula_le x y
    have h2 := depth_eqFormula_le x.neg y.neg
    have hΓ : Sequent.depth ([eqFormula x y] ⟹ ([] : List (Formula V))) ≤ D := by seq_arith
    have hxd := depth_sign_le x.neg
    have hyd := depth_sign_le y.neg
    have hs := Realizes.eqFormula_elim_sign_ctx (hyps := hyps) x y (Γ := [eqFormula x y])
      (Δ := []) List.mem_cons_self hΓ
    have hm := fun i => Realizes.eqFormula_elim_mag_ctx (hyps := hyps) x y i
      (Γ := [eqFormula x y]) (Δ := []) List.mem_cons_self hΓ
    have s1 := Realizes.neg_sign_imp x y [eqFormula x y] hs.2 (fun i _ => (hm i).1) (by omega)
      (by omega)
    have s2 := Realizes.neg_sign_imp y x [eqFormula x y] hs.1 (fun i _ => (hm i).2) (by omega)
      (by omega)
    obtain ⟨S, hS⟩ : ∃ S, S = (x.size + y.size) * (61 * (x.size + y.size + 1) ^ 2 +
        (sizeList [eqFormula x y] + sizeList ([] : List (Formula V))) +
        19 * (x.size + y.size + sizeList [eqFormula x y]) + 42) := ⟨_, rfl⟩
    have hn : 1 ≤ x.size + y.size := by
      have := width_succ_le_size x
      omega
    have hE : 61 * (x.size + y.size + 1) ^ 2 +
        (sizeList [eqFormula x y] + sizeList ([] : List (Formula V))) ≤ S := by
      rw [hS]
      exact eqNeg_le_mul_add_add _ _ _ _ hn
    have s2' : Realizes _ hyps D S (y.neg.sign :: [eqFormula x y] ⟹ [x.neg.sign]) :=
      s2.mono_bounds le_rfl (le_of_eq (by rw [hS, Nat.add_comm y.size x.size]))
    have c := Realizes.eqFormula_intro x.neg y.neg [eqFormula x y] [] (s := S)
      ⟨s1.mono_bounds le_rfl hS.ge, s2'⟩
      (fun i _ => ⟨(hm i).1.mono_bounds le_rfl hE, (hm i).2.mono_bounds le_rfl hE⟩)
    simp only [sizeList_cons, sizeList_nil, Nat.add_zero] at c hS
    have hg := size_eqFormula_le x y
    have hN : x.neg.size + y.neg.size ≤ 2 * (x.size + y.size) + 4 := by
      have := size_neg_le x
      have := size_neg_le y
      omega
    have hS' : S ≤ 182 * (x.size + y.size + 1) ^ 3 := by
      rw [hS]
      exact eqNeg_step_size_le _ _ hg
    exact c.mono_bounds (by omega)
      (eqNeg_outer_size_le _ _ _ hN (eqNeg_inner_size_le _ _ _ _ hN hg hS'))⟩

/-- The generator of `eqFormulaNeg.pack`. -/
def eqFormulaNeg.gen [DecidableEq V] (x : Interface V B) (y : Interface V B') : Derivation V :=
  (eqFormulaNeg.pack x y).1

theorem Realizes.eqFormula_neg [DecidableEq V] (x : Interface V B) (y : Interface V B') :
    Realizes (eqFormulaNeg.gen x y) hyps (max (max x.neg.depth y.neg.depth) 1 + 4)
      (2000 * (x.size + y.size + 1) ^ 4) ([eqFormula x y] ⟹ [eqFormula x.neg y.neg]) :=
  (eqFormulaNeg.pack x y).2

example : type_of% @Derives.eqFormula_neg.{u} := fun x y => by
  classical
  exact (Realizes.eqFormula_neg x y).derives

end PTK

/-! ## The equality axioms compile -/

namespace Cert

open _root_.TC0SubExp.Cert.Expr

/-- The realized form of `Cert.compile_equality`: the five derivations are the generators of
the PTK packs of this file at the encodings of the expressions, with one constant `K` (the
library's). -/
@[blueprint "uni:compile-equality-realized"
  (statement := /-- \emph{(E), structural part, compiles, with generators.} For every
    arithmetic package and every $c$ there is $K$ such that for all expressions $a,b,d$ the
    generators of reflexivity, symmetry, transitivity, the congruence of negation and the
    transport of nonnegativity, applied to the encodings $[\![a]\!],[\![b]\!],[\![d]\!]$,
    realize the compilation of the five axioms with constant $K$. -/)]
theorem compile_equality_realized (A : ArithPackage) (c : ℕ) : ∃ K : ℕ,
    ∀ (V : Type u) [DecidableEq V] (a b d : Expr V),
    ((Axiom.refl a).judgement.depth ≤ c →
      PTK.Realizes (PTK.eqFormulaRefl.gen (enc A.toArithTemplates a).2) ∅
        (compileDepth A.d₀ c) (K * (Axiom.refl a).cost ^ K)
        (encJ A.toArithTemplates (Axiom.refl a).judgement)) ∧
    ((Axiom.symm a b).judgement.depth ≤ c →
      PTK.Realizes (PTK.eqFormulaSymm.gen (enc A.toArithTemplates a).2
          (enc A.toArithTemplates b).2) ∅
        (compileDepth A.d₀ c) (K * (Axiom.symm a b).cost ^ K)
        (encJ A.toArithTemplates (Axiom.symm a b).judgement)) ∧
    ((Axiom.trans a b d).judgement.depth ≤ c →
      PTK.Realizes (PTK.eqFormulaTrans.gen (enc A.toArithTemplates a).2
          (enc A.toArithTemplates b).2 (enc A.toArithTemplates d).2) ∅
        (compileDepth A.d₀ c) (K * (Axiom.trans a b d).cost ^ K)
        (encJ A.toArithTemplates (Axiom.trans a b d).judgement)) ∧
    ((Axiom.congrNeg a b).judgement.depth ≤ c →
      PTK.Realizes (PTK.eqFormulaNeg.gen (enc A.toArithTemplates a).2
          (enc A.toArithTemplates b).2) ∅
        (compileDepth A.d₀ c) (K * (Axiom.congrNeg a b).cost ^ K)
        (encJ A.toArithTemplates (Axiom.congrNeg a b).judgement)) ∧
    ((Axiom.congrNonneg a b).judgement.depth ≤ c →
      PTK.Realizes (PTK.eqFormulaNonneg.gen (enc A.toArithTemplates a).2
          (enc A.toArithTemplates b).2) ∅
        (compileDepth A.d₀ c) (K * (Axiom.congrNonneg a b).cost ^ K)
        (encJ A.toArithTemplates (Axiom.congrNonneg a b).judgement)) := by
  obtain ⟨K₀, hK₀⟩ := size_enc_le A c
  have hsz : ∀ {V : Type u} (e : Expr V) {cost : ℕ}, e.opDepth ≤ c → e.size ≤ cost →
      (enc A.toArithTemplates e).2.size ≤ K₀ * cost ^ K₀ := fun e _ he hs =>
    (hK₀ _ e he).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
  refine ⟨2000 * (3 * K₀ + 1) ^ 4 + K₀ * 4, fun V _ a b d => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hc
    have ha := opDepth_of_refl hc
    have hcost := size_le_cost_refl a
    have hpos := Expr.size_pos a
    have hda := depth_enc_le_of_opDepth_le A ha
    have hsa := hsz a ha hcost
    refine (PTK.Realizes.eqFormula_refl (hyps := ∅) (enc A.toArithTemplates a).2).mono_bounds
      (add_four_le_compileDepth (max_le hda (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))
  · intro hc
    obtain ⟨ha, hb⟩ := opDepth_of_symm hc
    have hcost := size_le_cost_symm a b
    have hpos := Expr.size_pos a
    have hda := depth_enc_le_of_opDepth_le A ha
    have hdb := depth_enc_le_of_opDepth_le A hb
    have hsa := hsz a ha (cost := (Axiom.symm a b).cost) (by omega)
    have hsb := hsz b hb (cost := (Axiom.symm a b).cost) (by omega)
    refine (PTK.Realizes.eqFormula_symm (hyps := ∅) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2).mono_bounds
      (add_four_le_compileDepth (max_le (max_le hda hdb) (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))
  · intro hc
    obtain ⟨ha, hb, hd⟩ := opDepth_of_trans hc
    have hcost := size_le_cost_trans a b d
    have hpos := Expr.size_pos a
    have hda := depth_enc_le_of_opDepth_le A ha
    have hdb := depth_enc_le_of_opDepth_le A hb
    have hdd := depth_enc_le_of_opDepth_le A hd
    have hsa := hsz a ha (cost := (Axiom.trans a b d).cost) (by omega)
    have hsb := hsz b hb (cost := (Axiom.trans a b d).cost) (by omega)
    have hsd := hsz d hd (cost := (Axiom.trans a b d).cost) (by omega)
    refine (PTK.Realizes.eqFormula_trans (hyps := ∅) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (enc A.toArithTemplates d).2).mono_bounds
      (add_four_le_compileDepth (max_le (max_le (max_le hda hdb) hdd) (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))
  · intro hc
    obtain ⟨hna, hnb, ha, hb⟩ := opDepth_of_congrNeg hc
    have hcost := size_le_cost_congrNeg a b
    have hpos := Expr.size_pos a
    have hda : (enc A.toArithTemplates a).2.neg.depth ≤ 3 + c * (A.d₀ + 2) :=
      depth_enc_le_of_opDepth_le A hna
    have hdb : (enc A.toArithTemplates b).2.neg.depth ≤ 3 + c * (A.d₀ + 2) :=
      depth_enc_le_of_opDepth_le A hnb
    have hsa := hsz a ha (cost := (Axiom.congrNeg a b).cost) (by omega)
    have hsb := hsz b hb (cost := (Axiom.congrNeg a b).cost) (by omega)
    refine (PTK.Realizes.eqFormula_neg (hyps := ∅) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2).mono_bounds
      (add_four_le_compileDepth (max_le (max_le hda hdb) (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))
  · intro hc
    obtain ⟨ha, hb⟩ := opDepth_of_congrNonneg hc
    have hcost := size_le_cost_congrNonneg a b
    have hpos := Expr.size_pos a
    have hda := depth_enc_le_of_opDepth_le A ha
    have hdb := depth_enc_le_of_opDepth_le A hb
    have hsa := hsz a ha (cost := (Axiom.congrNonneg a b).cost) (by omega)
    have hsb := hsz b hb (cost := (Axiom.congrNonneg a b).cost) (by omega)
    refine (PTK.Realizes.eqFormula_nonneg (hyps := ∅) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2).mono_bounds
      (add_four_le_compileDepth (max_le (max_le hda hdb) (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))

example : type_of% @compile_equality.{u} := fun A c => by
  classical
  obtain ⟨K, hK⟩ := compile_equality_realized A c
  refine ⟨K, fun V a b d => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hK V a b d
  exact ⟨fun hc => (h₁ hc).derives, fun hc => (h₂ hc).derives, fun hc => (h₃ hc).derives,
    fun hc => (h₄ hc).derives, fun hc => (h₅ hc).derives⟩

end Cert

end TC0SubExp
