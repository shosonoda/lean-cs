import TC0SubExp.Proof.Branch
import TC0SubExp.Uniform.Pilot.TreeNode
import TC0SubExp.Uniform.Pilot.ByCases

/-!
# The rest of `Proof/` as packs (stage U4, part PR)

The eleven statements of `TC0SubExp/Proof/{Threshold,Branch,Soundness}.lean` that the compile layer
and the reductions call and that had no realizer form. The conventions are those of
`Compose.lean` and `Threshold.lean` (`X.pack`, `X.gen`, `Realizes.X`, an `example` that recovers
the statement of the library). Every pack takes `[DecidableEq V]`.

| library statement | here |
| --- | --- |
| `PTK.Derives.and_elim` | `andElim.pack` |
| `PTK.Derives.and_right₂`, `and_left₂` | `andRight₂.pack`, `andLeft₂.pack` |
| `PTK.Derives.or_left₂`, `or_right₂` | `orLeft₂.pack`, `orRight₂.pack` |
| `PTK.Derives.or_elim` | `orElim.pack` |
-/

namespace TC0SubExp

universe u

open Formula

namespace PTK

variable {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ : ℕ} {A B : Formula V}
  {Γ Δ : List (Formula V)}

/-! ### Conjunction and disjunction -/

/-- Pack of `PTK.Derives.and_elim`. -/
@[blueprint "uni:and-elim-pack"
  (statement := /-- \emph{Conjunction elimination, as a generator.} For a member $A$ of a list
    $\mathbf A$ of formulas the generator is the derivation of
    $T_{m,m}(\mathbf A)\Rightarrow A$ from the initial sequent $A\Rightarrow A$, weakened, and
    conjunction left; it realizes $\mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 6n+6]$. -/)]
def andElim.pack [DecidableEq V] (A : Formula V) (As : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, A ∈ As →
      Realizes ρ hyps (depthList As + 1) (6 * sizeList As + 6) ([thr As.length As] ⟹ [A])} :=
  ⟨_, fun {hyps} hA => by
    have h1 := size_le_sizeList hA
    have h2 := depth_le_depthList hA
    have a0 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 2) ([A] ⟹ [A]) :=
      Realizes.rule₀_le (.ax A) rfl rfl (by seq_arith) (by seq_arith)
    have a1 : Realizes _ hyps (depthList As + 1) (2 * sizeList As + 2 + (2 * sizeList As + 2))
        (As ++ [] ⟹ [A]) :=
      a0.weaken_le (by simp [hA]) (List.Subset.refl _) (by seq_arith) (by seq_arith)
    have c : Realizes _ hyps (depthList As + 1)
        (2 * sizeList As + 2 + (2 * sizeList As + 2) + (2 * sizeList As + 2))
        ([thr As.length As] ⟹ [A]) :=
      Realizes.rule₁_le (.andL As [] [A]) rfl rfl a1 (by seq_arith) (by seq_arith)
    exact c.mono_bounds le_rfl (by omega)⟩

/-- The generator of `andElim.pack`. -/
def andElim.gen [DecidableEq V] (A : Formula V) (As : List (Formula V)) : Derivation V :=
  (andElim.pack A As).1

theorem Realizes.and_elim [DecidableEq V] {A : Formula V} {As : List (Formula V)} (hA : A ∈ As) :
    Realizes (andElim.gen A As) hyps (depthList As + 1) (6 * sizeList As + 6)
      ([thr As.length As] ⟹ [A]) :=
  (andElim.pack A As).2 hA

example : type_of% @Derives.and_elim.{u} := fun hA => by
  classical
  exact (Realizes.and_elim hA).derives

/-- Pack of `PTK.Derives.and_right₂`. -/
@[blueprint "uni:and-right2-pack"
  (statement := /-- \emph{Binary conjunction right, as a generator.} From realizers $\pi_1$,
    $\pi_2$ of $\Gamma\Rightarrow A,\Delta$ and $\Gamma\Rightarrow B,\Delta$ the list
    $\pi_1\pi_2$ followed by the conclusion realizes $\Gamma\Rightarrow A\wedge B,\Delta$ with
    depth $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$ and size
    $s_1+s_2+|\Gamma\Rightarrow A\wedge B,\Delta|$. -/)]
def andRight₂.pack [DecidableEq V] (A B : Formula V) (Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (Γ ⟹ A :: Δ) → Realizes π₂ hyps d s₂ (Γ ⟹ B :: Δ) →
      Realizes ρ hyps (max d (max A.depth B.depth + 1))
        (s₁ + s₂ + Sequent.size (Γ ⟹ Formula.and [A, B] :: Δ)) (Γ ⟹ Formula.and [A, B] :: Δ)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    have hd : Sequent.depth (Γ ⟹ Δ) ≤ d := by
      have := h₁.depth_le
      seq_arith
    exact (Realizes.of_rule₂ (.andR [A, B] Γ Δ) (andR_pair_premises A B Γ Δ) h₁ h₂).mono_bounds
      (max_le (le_max_left _ _) (depth_pair_le 2 A B hd).2) le_rfl⟩

/-- The generator of `andRight₂.pack`. -/
def andRight₂.gen [DecidableEq V] (A B : Formula V) (Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) : Derivation V :=
  (andRight₂.pack A B Γ Δ π₁ π₂).1

theorem Realizes.and_right₂ [DecidableEq V] {π₁ π₂ : Derivation V}
    (h₁ : Realizes π₁ hyps d s₁ (Γ ⟹ A :: Δ)) (h₂ : Realizes π₂ hyps d s₂ (Γ ⟹ B :: Δ)) :
    Realizes (andRight₂.gen A B Γ Δ π₁ π₂) hyps (max d (max A.depth B.depth + 1))
      (s₁ + s₂ + Sequent.size (Γ ⟹ Formula.and [A, B] :: Δ)) (Γ ⟹ Formula.and [A, B] :: Δ) :=
  (andRight₂.pack A B Γ Δ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.and_right₂.{u} := fun h₁ h₂ => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (h₁.and_right₂ h₂).derives

/-- Pack of `PTK.Derives.and_left₂`. -/
@[blueprint "uni:and-left2-pack"
  (statement := /-- \emph{Binary conjunction left, as a generator.} A realizer $\pi$ of
    $A,B,\Gamma\Rightarrow\Delta$ followed by the conclusion realizes
    $A\wedge B,\Gamma\Rightarrow\Delta$ with depth $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$
    and size $s+|A\wedge B,\Gamma\Rightarrow\Delta|$. -/)]
def andLeft₂.pack [DecidableEq V] (A B : Formula V) (Γ Δ : List (Formula V))
    (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s (A :: B :: Γ ⟹ Δ) →
      Realizes ρ hyps (max d (max A.depth B.depth + 1))
        (s + Sequent.size (Formula.and [A, B] :: Γ ⟹ Δ)) (Formula.and [A, B] :: Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s} h => by
    have hd : Sequent.depth (Γ ⟹ Δ) ≤ d := by
      have := h.depth_le
      seq_arith
    exact (Realizes.of_rule₁ (.andL [A, B] Γ Δ) rfl h).mono_bounds
      (max_le (le_max_left _ _) (depth_pair_le 2 A B hd).1) le_rfl⟩

/-- The generator of `andLeft₂.pack`. -/
def andLeft₂.gen [DecidableEq V] (A B : Formula V) (Γ Δ : List (Formula V))
    (π : Derivation V) : Derivation V :=
  (andLeft₂.pack A B Γ Δ π).1

theorem Realizes.and_left₂ [DecidableEq V] {π : Derivation V}
    (h : Realizes π hyps d s (A :: B :: Γ ⟹ Δ)) :
    Realizes (andLeft₂.gen A B Γ Δ π) hyps (max d (max A.depth B.depth + 1))
      (s + Sequent.size (Formula.and [A, B] :: Γ ⟹ Δ)) (Formula.and [A, B] :: Γ ⟹ Δ) :=
  (andLeft₂.pack A B Γ Δ π).2 h

example : type_of% @Derives.and_left₂.{u} := fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizes
  exact h.and_left₂.derives

/-- Pack of `PTK.Derives.or_left₂`. -/
@[blueprint "uni:or-left2-pack"
  (statement := /-- \emph{Binary disjunction left, as a generator.} From realizers $\pi_1$,
    $\pi_2$ of $A,\Gamma\Rightarrow\Delta$ and $B,\Gamma\Rightarrow\Delta$ the list
    $\pi_1\pi_2$ followed by the conclusion realizes $A\vee B,\Gamma\Rightarrow\Delta$ with
    depth $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$ and size
    $s_1+s_2+|A\vee B,\Gamma\Rightarrow\Delta|$. -/)]
def orLeft₂.pack [DecidableEq V] (A B : Formula V) (Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s₁ s₂ : ℕ},
      Realizes π₁ hyps d s₁ (A :: Γ ⟹ Δ) → Realizes π₂ hyps d s₂ (B :: Γ ⟹ Δ) →
      Realizes ρ hyps (max d (max A.depth B.depth + 1))
        (s₁ + s₂ + Sequent.size (Formula.or [A, B] :: Γ ⟹ Δ)) (Formula.or [A, B] :: Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s₁ s₂} h₁ h₂ => by
    have hd : Sequent.depth (Γ ⟹ Δ) ≤ d := by
      have := h₁.depth_le
      seq_arith
    exact (Realizes.of_rule₂ (.orL [A, B] Γ Δ) (orL_pair_premises A B Γ Δ) h₁ h₂).mono_bounds
      (max_le (le_max_left _ _) (depth_pair_le 1 A B hd).1) le_rfl⟩

/-- The generator of `orLeft₂.pack`. -/
def orLeft₂.gen [DecidableEq V] (A B : Formula V) (Γ Δ : List (Formula V))
    (π₁ π₂ : Derivation V) : Derivation V :=
  (orLeft₂.pack A B Γ Δ π₁ π₂).1

theorem Realizes.or_left₂ [DecidableEq V] {π₁ π₂ : Derivation V}
    (h₁ : Realizes π₁ hyps d s₁ (A :: Γ ⟹ Δ)) (h₂ : Realizes π₂ hyps d s₂ (B :: Γ ⟹ Δ)) :
    Realizes (orLeft₂.gen A B Γ Δ π₁ π₂) hyps (max d (max A.depth B.depth + 1))
      (s₁ + s₂ + Sequent.size (Formula.or [A, B] :: Γ ⟹ Δ)) (Formula.or [A, B] :: Γ ⟹ Δ) :=
  (orLeft₂.pack A B Γ Δ π₁ π₂).2 h₁ h₂

example : type_of% @Derives.or_left₂.{u} := fun h₁ h₂ => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_realizes
  obtain ⟨_, h₂⟩ := h₂.exists_realizes
  exact (h₁.or_left₂ h₂).derives

/-- Pack of `PTK.Derives.or_right₂`. -/
@[blueprint "uni:or-right2-pack"
  (statement := /-- \emph{Binary disjunction right, as a generator.} A realizer $\pi$ of
    $\Gamma\Rightarrow A,B,\Delta$ followed by the conclusion realizes
    $\Gamma\Rightarrow A\vee B,\Delta$ with depth $\max(d,\max(\mathrm{dp}A,\mathrm{dp}B)+1)$
    and size $s+|\Gamma\Rightarrow A\vee B,\Delta|$. -/)]
def orRight₂.pack [DecidableEq V] (A B : Formula V) (Γ Δ : List (Formula V))
    (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      Realizes π hyps d s (Γ ⟹ A :: B :: Δ) →
      Realizes ρ hyps (max d (max A.depth B.depth + 1))
        (s + Sequent.size (Γ ⟹ Formula.or [A, B] :: Δ)) (Γ ⟹ Formula.or [A, B] :: Δ)} :=
  ⟨_, fun {hyps d s} h => by
    have hd : Sequent.depth (Γ ⟹ Δ) ≤ d := by
      have := h.depth_le
      seq_arith
    exact (Realizes.of_rule₁ (.orR [A, B] Γ Δ) rfl h).mono_bounds
      (max_le (le_max_left _ _) (depth_pair_le 1 A B hd).2) le_rfl⟩

/-- The generator of `orRight₂.pack`. -/
def orRight₂.gen [DecidableEq V] (A B : Formula V) (Γ Δ : List (Formula V))
    (π : Derivation V) : Derivation V :=
  (orRight₂.pack A B Γ Δ π).1

theorem Realizes.or_right₂ [DecidableEq V] {π : Derivation V}
    (h : Realizes π hyps d s (Γ ⟹ A :: B :: Δ)) :
    Realizes (orRight₂.gen A B Γ Δ π) hyps (max d (max A.depth B.depth + 1))
      (s + Sequent.size (Γ ⟹ Formula.or [A, B] :: Δ)) (Γ ⟹ Formula.or [A, B] :: Δ) :=
  (orRight₂.pack A B Γ Δ π).2 h

example : type_of% @Derives.or_right₂.{u} := fun h => by
  classical
  obtain ⟨_, h⟩ := h.exists_realizes
  exact h.or_right₂.derives

/-- Pack of `PTK.Derives.or_elim`. The premises of disjunction left are the sequents
`c ⟹ C`, `c ∈ C`, each derived by the generator `orElimStep.gen`. -/
@[blueprint "uni:or-elim-step-pack"
  (statement := /-- One premise of disjunction elimination: for $c\in C$, the sequent
    $c\Rightarrow C$ is derived from the initial sequent $c\Rightarrow c$ by weakening;
    the realizer has depth $\mathrm{dp}(C)+1$ and size $4\,|C|_{\mathrm{tot}}+2$. -/)]
def orElimStep.pack [DecidableEq V] (c : Formula V) (C : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)}, c ∈ C →
      Realizes ρ hyps (depthList C + 1) (4 * sizeList C + 2) (c :: [] ⟹ C)} :=
  ⟨_, fun {hyps} hc => by
    have hcs := size_le_sizeList hc
    have hcd := depth_le_depthList hc
    have a0 : Realizes _ hyps (depthList C + 1) (2 * sizeList C + 1) ([c] ⟹ [c]) :=
      Realizes.rule₀_le (.ax c) rfl rfl (by seq_arith) (by seq_arith)
    have a1 := a0.weaken_le (Γ' := [c]) (Δ' := C) (L := 2 * sizeList C + 1)
      (List.Subset.refl _) (List.cons_subset.2 ⟨hc, List.nil_subset _⟩) (by seq_arith)
      (by seq_arith)
    exact a1.mono_bounds le_rfl (by omega)⟩

/-- The generator of `orElimStep.pack`. -/
def orElimStep.gen [DecidableEq V] (c : Formula V) (C : List (Formula V)) : Derivation V :=
  (orElimStep.pack c C).1

theorem Realizes.or_elim_step [DecidableEq V] {c : Formula V} {C : List (Formula V)}
    (hc : c ∈ C) :
    Realizes (orElimStep.gen c C) hyps (depthList C + 1) (4 * sizeList C + 2) (c :: [] ⟹ C) :=
  (orElimStep.pack c C).2 hc

/-- Pack of `PTK.Derives.or_elim`. -/
@[blueprint "uni:or-elim-pack"
  (statement := /-- \emph{Disjunction elimination, as a generator.} For a list $C$ of $m$
    formulas of total size $n$ the generator is: for every $c\in C$ the derivation of
    $c\Rightarrow C$, then disjunction left; it realizes
    $\mathsf{PTK}[\mathrm{dp}(C)+1,\ m\,(4n+2)+2n+2]\vdash_{\mathcal H}\bigvee C\Rightarrow C$. -/)]
def orElim.pack [DecidableEq V] (C : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)},
      Realizes ρ hyps (depthList C + 1) (C.length * (4 * sizeList C + 2) + (2 * sizeList C + 2))
        ([Formula.or C] ⟹ C)} :=
  ⟨_, fun {hyps} => by
    have key := Realizes.of_rule (hyps := hyps) (.orL C [] C) C
      (f := fun c => c :: [] ⟹ C) (t := fun _ => 4 * sizeList C + 2) rfl
      fun c hc => Realizes.or_elim_step hc
    have h1 := sum_map_const C (4 * sizeList C + 2)
    have h2 : (Rule.orL C [] C).conclusion = ([Formula.or C] ⟹ C) := rfl
    rw [h1, h2] at key
    exact key.mono_bounds (by seq_arith) (by seq_arith)⟩

/-- The generator of `orElim.pack`. -/
def orElim.gen [DecidableEq V] (C : List (Formula V)) : Derivation V := (orElim.pack C).1

theorem Realizes.or_elim [DecidableEq V] (C : List (Formula V)) :
    Realizes (orElim.gen C) hyps (depthList C + 1)
      (C.length * (4 * sizeList C + 2) + (2 * sizeList C + 2)) ([Formula.or C] ⟹ C) :=
  (orElim.pack C).2

example : type_of% @Derives.or_elim.{u} := fun C => by
  classical
  exact (Realizes.or_elim C).derives

/-! ### Discharging disjunctions -/

/-- One premise of `PTK.Derives.discharge_or`: from a derivation of `⟹ C` and a disjunction
`⋁C` among the antecedent formulas `As`, a derivation of `Γ ⟹ ⋁C, Δ` (disjunction right, then
weakening). -/
@[blueprint "uni:discharge-or-step-pack"
  (statement := /-- One premise of the discharge of disjunctions: from a realizer $\rho$ of
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\ \Rightarrow C$, disjunction right and weakening
    realize $\mathsf{PTK}[d,\ t+2N]\vdash_{\mathcal H}\Gamma\Rightarrow\bigvee C,\Delta$,
    where $N$ is the size of $\mathbf A,\Gamma\Rightarrow\Delta$ and $\bigvee C$ is a member
    of $\mathbf A$. -/)]
def dischargeOrStep.pack [DecidableEq V] (As : List (Formula V)) (C : List (Formula V))
    (Γ Δ : List (Formula V)) (ρ : Derivation V) :
    {ρ' : Derivation V // ∀ {hyps : Set (Sequent V)} {d t : ℕ}, Formula.or C ∈ As →
      Sequent.depth (As ++ Γ ⟹ Δ) ≤ d → Realizes ρ hyps d t ([] ⟹ C) →
      Realizes ρ' hyps d (t + 2 * Sequent.size (As ++ Γ ⟹ Δ)) (Γ ⟹ Formula.or C :: Δ)} :=
  ⟨_, fun {hyps d t} hA hdep hC => by
    have hs := size_le_sizeList hA
    have hdA := depth_le_depthList hA
    have e0 : Realizes ρ hyps d t ([] ⟹ C ++ []) := by
      rw [List.append_nil]
      exact hC
    have e1 : Realizes _ hyps d (t + Sequent.size (As ++ Γ ⟹ Δ)) ([] ⟹ [Formula.or C]) :=
      Realizes.rule₁_le (.orR C [] []) rfl rfl e0 (by seq_arith) (by seq_arith)
    have e2 := e1.weaken_le (Γ' := Γ) (Δ' := Formula.or C :: Δ)
      (L := Sequent.size (As ++ Γ ⟹ Δ)) (List.nil_subset _)
      (List.cons_subset_cons _ (List.nil_subset _)) (by seq_arith) (by seq_arith)
    exact e2.mono_bounds le_rfl (by omega)⟩

/-- The generator of `dischargeOrStep.pack`. -/
def dischargeOrStep.gen [DecidableEq V] (As : List (Formula V)) (C : List (Formula V))
    (Γ Δ : List (Formula V)) (ρ : Derivation V) : Derivation V :=
  (dischargeOrStep.pack As C Γ Δ ρ).1

theorem Realizes.discharge_or_step [DecidableEq V] {As C Γ Δ : List (Formula V)}
    {ρ : Derivation V} {t : ℕ} (hA : Formula.or C ∈ As)
    (hdep : Sequent.depth (As ++ Γ ⟹ Δ) ≤ d) (hC : Realizes ρ hyps d t ([] ⟹ C)) :
    Realizes (dischargeOrStep.gen As C Γ Δ ρ) hyps d (t + 2 * Sequent.size (As ++ Γ ⟹ Δ))
      (Γ ⟹ Formula.or C :: Δ) :=
  (dischargeOrStep.pack As C Γ Δ ρ).2 hA hdep hC

/-- Pack of `PTK.Derives.discharge_or`, for a family of disjunctions given by an index list `l`,
the lists `Cf i` and the derivations `σ i` of `⟹ Cf i` (the library has `Cs` and the
derivations chosen in a proposition: `Cf = id`). The generator is `cutListUniform.gen` of the
disjunctions, with the lines of `dischargeOrStep.gen`. -/
@[blueprint "uni:discharge-or-pack"
  (statement := /-- \emph{Discharging disjunctions, as a generator.} Let $l$ be a list of
    indices, $C_i$ lists of formulas and $\sigma_i$ lists of lines with $\sigma_i$ realizing
    $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\ \Rightarrow C_i$ for every $i\in l$. If $\pi$
    realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\bigvee C_i,\Gamma\Rightarrow\Delta$, then
    the generator, applied to the $\sigma_i$ and $\pi$, realizes
    $\mathsf{PTK}[d,\ s+|l|\,(t+5N)]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$, with $N$ the
    size of $\bigvee C_i,\Gamma\Rightarrow\Delta$. -/)]
def dischargeOr.pack [DecidableEq V] {ι : Type*} (l : List ι) (Cf : ι → List (Formula V))
    (σ : ι → Derivation V) (Γ Δ : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s t : ℕ},
      (∀ i ∈ l, Realizes (σ i) hyps d t ([] ⟹ Cf i)) →
      Realizes π hyps d s (l.map (fun i => Formula.or (Cf i)) ++ Γ ⟹ Δ) →
      Realizes ρ hyps d
        (s + l.length * (t + 5 * Sequent.size (l.map (fun i => Formula.or (Cf i)) ++ Γ ⟹ Δ)))
        (Γ ⟹ Δ)} :=
  ⟨_, fun {hyps d s t} hCs h => by
    have hdep := h.depth_le
    /-- Step 1: disjunction right on $\Rightarrow C_i$, then weakening, for every $i\in l$. -/
    have key : ∀ i ∈ l, Realizes
        (dischargeOrStep.gen (l.map (fun i => Formula.or (Cf i))) (Cf i) Γ Δ (σ i)) hyps d
        (t + 2 * Sequent.size (l.map (fun i => Formula.or (Cf i)) ++ Γ ⟹ Δ))
        (Γ ⟹ (fun i => Formula.or (Cf i)) i :: Δ) := fun i hi =>
      Realizes.discharge_or_step (List.mem_map_of_mem (f := fun i => Formula.or (Cf i)) hi) hdep
        (hCs i hi)
    /-- Step 2: cut the formulas $\bigvee C_i$. -/
    refine (Realizes.cut_list_uniform l (g := fun i => Formula.or (Cf i)) key h).mono_bounds
      le_rfl ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _⟩

/-- The generator of `dischargeOr.pack`. -/
def dischargeOr.gen [DecidableEq V] {ι : Type*} (l : List ι) (Cf : ι → List (Formula V))
    (σ : ι → Derivation V) (Γ Δ : List (Formula V)) (π : Derivation V) : Derivation V :=
  (dischargeOr.pack l Cf σ Γ Δ π).1

theorem Realizes.discharge_or [DecidableEq V] {ι : Type*} (l : List ι) {Cf : ι → List (Formula V)}
    {σ : ι → Derivation V} {Γ Δ : List (Formula V)} {π : Derivation V} {t : ℕ}
    (hCs : ∀ i ∈ l, Realizes (σ i) hyps d t ([] ⟹ Cf i))
    (h : Realizes π hyps d s (l.map (fun i => Formula.or (Cf i)) ++ Γ ⟹ Δ)) :
    Realizes (dischargeOr.gen l Cf σ Γ Δ π) hyps d
      (s + l.length * (t + 5 * Sequent.size (l.map (fun i => Formula.or (Cf i)) ++ Γ ⟹ Δ)))
      (Γ ⟹ Δ) :=
  (dischargeOr.pack l Cf σ Γ Δ π).2 hCs h

/-- `PTK.Derives.discharge_or` from `Realizes.discharge_or`: the realizers of the family are
chosen (in a proposition), the index list is the list `Cs` itself. -/
example : type_of% @Derives.discharge_or.{u} := fun {V hyps d s Γ Δ} {Cs} {t} hCs h => by
  classical
  obtain ⟨π, hπ⟩ := h.exists_realizes
  have hex : ∀ C, ∃ ρ, C ∈ Cs → Realizes ρ hyps d t ([] ⟹ id C) := fun C => by
    by_cases hC : C ∈ Cs
    · exact (hCs C hC).exists_realizes.imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hC⟩
  choose σ hσ using hex
  have := Realizes.discharge_or (Γ := Γ) (Δ := Δ) Cs (Cf := id) (σ := σ) hσ
    (by simpa using hπ)
  simpa using this.derives

/-! ### The deduction theorem with several discharged hypotheses -/

section AddCtxN

variable [DecidableEq (Sequent V)]

/-- One line `T` of a derivation, with the context `(Γ₀, Δ₀)` added, for several discharged
hypotheses `Ds` with the derivations `ρs T` of `T` with the context. -/
def addCtxLineN (Γ₀ Δ₀ : List (Formula V)) (Ds : List (Sequent V))
    (ρs : Sequent V → Derivation V) (hs : List (Sequent V)) (T : Sequent V) : Derivation V :=
  if T ∈ Ds then ρs T
  else if T ∈ hs ∨ T.isInitial = true then [T, T.addCtx Γ₀ Δ₀]
  else [T.addCtx Γ₀ Δ₀]

/-- The generator of the deduction theorem with several discharged hypotheses: every line
replaced by `addCtxLineN`. -/
@[blueprint "uni:addctx-gen-n"
  (statement := /-- The \emph{generator of the deduction theorem with several discharged
    hypotheses} $D\in\mathbf D$, for the context $(\Gamma_0,\Delta_0)$, the lists of lines
    $\rho_D$ and a list $h$ of kept hypotheses, applied to a list of lines $\pi$: every line $T$
    of $\pi$ is replaced by $\rho_T$ if $T\in\mathbf D$; by $T,T[\Gamma_0,\Delta_0]$ if
    $T\in h$ or $T$ is initial; and by $T[\Gamma_0,\Delta_0]$ otherwise. -/)]
def addCtxGenN (Γ₀ Δ₀ : List (Formula V)) (Ds : List (Sequent V))
    (ρs : Sequent V → Derivation V) (hs : List (Sequent V)) (π : Derivation V) :
    Derivation V :=
  π.flatMap (addCtxLineN Γ₀ Δ₀ Ds ρs hs)

variable {hyps hyps' : Set (Sequent V)} {Γ₀ Δ₀ : List (Formula V)} {Ds hs : List (Sequent V)}
  {ρs : Sequent V → Derivation V} {t : ℕ}

/-- One line of the generator of the deduction theorem with several discharged hypotheses. -/
theorem addCtxLineN_spec (hH : ∀ T ∈ hyps', T ∈ Ds ∨ T ∈ hs) (hhs : ∀ T ∈ hs, T ∈ hyps)
    (hρ : ∀ T ∈ Ds, Realizes (ρs T) hyps d t (T.addCtx Γ₀ Δ₀)) (hΓ₀ : depthList Γ₀ ≤ d)
    (hΔ₀ : depthList Δ₀ ≤ d) {π π' : Derivation V} {T : Sequent V}
    (hT : T ∈ hyps' ∨ Step π T) (hTd : T.depth ≤ d) (hπ' : IsDerivation hyps π')
    (hmem : ∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ π') :
    IsDerivation hyps (π' ++ addCtxLineN Γ₀ Δ₀ Ds ρs hs T) ∧
      T.addCtx Γ₀ Δ₀ ∈ addCtxLineN Γ₀ Δ₀ Ds ρs hs T ∧
      Derivation.depth (addCtxLineN Γ₀ Δ₀ Ds ρs hs T) ≤ d ∧
      Derivation.size (addCtxLineN Γ₀ Δ₀ Ds ρs hs T) ≤
        T.size * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)) := by
  have hTd' := Sequent.depth_addCtx_le hTd hΓ₀ hΔ₀
  have hsz := Sequent.size_addCtx Γ₀ Δ₀ T
  obtain ⟨k1, k2, k3⟩ := addCtx_size_le t (sizeList Γ₀ + sizeList Δ₀) T.size_pos
  unfold addCtxLineN
  split_ifs with h1 h2
  · /- A discharged hypothesis: the given derivation. -/
    obtain ⟨hρ₁, hl, hdρ, hsρ⟩ := hρ T h1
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

/-- The generator with several discharged hypotheses produces a derivation that contains every
line with the context. -/
theorem addCtxGenN_spec (hH : ∀ T ∈ hyps', T ∈ Ds ∨ T ∈ hs) (hhs : ∀ T ∈ hs, T ∈ hyps)
    (hρ : ∀ T ∈ Ds, Realizes (ρs T) hyps d t (T.addCtx Γ₀ Δ₀)) (hΓ₀ : depthList Γ₀ ≤ d)
    (hΔ₀ : depthList Δ₀ ≤ d) (π : Derivation V) (hπ : IsDerivation hyps' π)
    (hd : Derivation.depth π ≤ d) :
    IsDerivation hyps (addCtxGenN Γ₀ Δ₀ Ds ρs hs π) ∧
      (∀ P ∈ π, P.addCtx Γ₀ Δ₀ ∈ addCtxGenN Γ₀ Δ₀ Ds ρs hs π) ∧
      Derivation.depth (addCtxGenN Γ₀ Δ₀ Ds ρs hs π) ≤ d ∧
      Derivation.size (addCtxGenN Γ₀ Δ₀ Ds ρs hs π) ≤
        Derivation.size π * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)) := by
  induction π using List.reverseRecOn with
  | nil => exact ⟨isDerivation_nil, by simp, by simp [addCtxGenN], by simp [addCtxGenN]⟩
  | append_singleton π T ih =>
    obtain ⟨hπ₀, hT⟩ := isDerivation_concat_iff.1 hπ
    rw [Derivation.depth_concat] at hd
    obtain ⟨h1, h2, h3, h4⟩ := ih hπ₀ ((le_max_left _ _).trans hd)
    obtain ⟨k1, k2, k3, k4⟩ :=
      addCtxLineN_spec hH hhs hρ hΓ₀ hΔ₀ hT ((le_max_right _ _).trans hd) h1 h2
    have e : addCtxGenN Γ₀ Δ₀ Ds ρs hs (π ++ [T]) =
        addCtxGenN Γ₀ Δ₀ Ds ρs hs π ++ addCtxLineN Γ₀ Δ₀ Ds ρs hs T := by
      simp [addCtxGenN]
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

/-- The last line of the generator with several discharged hypotheses. -/
theorem addCtxGenN_getLast? {π : Derivation V} {S : Sequent V} (h : π.getLast? = some S)
    (hρ : ∀ T ∈ Ds, (ρs T).getLast? = some (T.addCtx Γ₀ Δ₀)) :
    (addCtxGenN Γ₀ Δ₀ Ds ρs hs π).getLast? = some (S.addCtx Γ₀ Δ₀) := by
  obtain ⟨π₀, rfl⟩ : ∃ π₀, π = π₀ ++ [S] := by
    rcases List.eq_nil_or_concat' π with rfl | ⟨π₀, S', rfl⟩
    · simp at h
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at h
      exact ⟨π₀, by rw [h]⟩
  have e : addCtxGenN Γ₀ Δ₀ Ds ρs hs (π₀ ++ [S]) =
      addCtxGenN Γ₀ Δ₀ Ds ρs hs π₀ ++ addCtxLineN Γ₀ Δ₀ Ds ρs hs S := by
    simp [addCtxGenN]
  rw [e]
  apply Derivation.getLast?_append_of_getLast?
  unfold addCtxLineN
  split_ifs with h1
  · exact hρ S h1
  · rfl
  · rfl

/-- **The deduction theorem with several discharged hypotheses, as a generator**
(`PTK.Derives.addCtx` for the discharged hypotheses `Ds` and the kept hypotheses given by the
list `hs`). -/
@[blueprint "uni:realizes-addctx-n"
  (statement := /-- Let $\Gamma_0,\Delta_0$ be lists of formulas of depth $\le d$, $\mathbf D$ a
    list of sequents and $h$ a list of sequents that are members of $\mathcal H$, and let
    $\rho_D$ realize $\mathsf{PTK}[d,t]\vdash_{\mathcal H}D[\Gamma_0,\Delta_0]$ for every
    $D\in\mathbf D$. If $\pi$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H'}S$ where every
    member of $\mathcal H'$ is in $\mathbf D$ or in $h$, then the generator of the deduction
    theorem realizes
    $\mathsf{PTK}[d,s\,(t+2+|\Gamma_0|+|\Delta_0|)]\vdash_{\mathcal H}S[\Gamma_0,\Delta_0]$. -/)]
theorem Realizes.addCtxN (Γ₀ Δ₀ : List (Formula V)) {S : Sequent V} {π : Derivation V} {s : ℕ}
    (hH : ∀ T ∈ hyps', T ∈ Ds ∨ T ∈ hs) (hhs : ∀ T ∈ hs, T ∈ hyps)
    (hρ : ∀ T ∈ Ds, Realizes (ρs T) hyps d t (T.addCtx Γ₀ Δ₀)) (hΓ₀ : depthList Γ₀ ≤ d)
    (hΔ₀ : depthList Δ₀ ≤ d) (h : Realizes π hyps' d s S) :
    Realizes (addCtxGenN Γ₀ Δ₀ Ds ρs hs π) hyps d (s * (t + 2 + (sizeList Γ₀ + sizeList Δ₀)))
      (S.addCtx Γ₀ Δ₀) := by
  obtain ⟨hπ, hl, hdπ, hsπ⟩ := h
  obtain ⟨h1, -, h3, h4⟩ := addCtxGenN_spec hH hhs hρ hΓ₀ hΔ₀ π hπ hdπ
  exact ⟨h1, addCtxGenN_getLast? hl fun T hT => (hρ T hT).2.1, h3,
    h4.trans (Nat.mul_le_mul_right _ hsπ)⟩

end AddCtxN

/-! ### From hypothesis sequents to antecedent disjunctions -/

/-- The derivation of a discharged hypothesis with the context: `⋁Cs ⟹ C` for `C ∈ Cs`
(disjunction elimination, weakened). -/
@[blueprint "uni:or-hyp-step-pack"
  (statement := /-- For $C$ in a list $\mathbf C$ of lists of formulas of depth at most $d$ in
    the disjunctions: $\bigvee\mathbf C\Rightarrow C$ is realized, with depth $d$ and size
    $4\mu^2+2$ where $\mu$ is the total size of the $\bigvee C_i$, by disjunction elimination
    followed by weakening. -/)]
def orHypStep.pack [DecidableEq V] (Cs : List (List (Formula V))) (C : List (Formula V)) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d : ℕ}, C ∈ Cs →
      depthList (Cs.map Formula.or) ≤ d →
      Realizes ρ hyps d (4 * sizeList (Cs.map Formula.or) ^ 2 + 2) (Cs.map Formula.or ⟹ C)} :=
  ⟨_, fun {hyps d} hC hd => by
    have hmem : Formula.or C ∈ Cs.map Formula.or := List.mem_map_of_mem hC
    have hs := size_le_sizeList hmem
    have hdC := depth_le_depthList hmem
    have hl := length_le_sizeList C
    have b := (Realizes.or_elim (hyps := hyps) C).mono_bounds (d' := d) (by seq_arith) le_rfl
    have b' := b.weaken_le (Γ' := Cs.map Formula.or) (Δ' := C)
      (L := sizeList (Cs.map Formula.or) + sizeList C + 1)
      (List.cons_subset.2 ⟨hmem, List.nil_subset _⟩) (List.Subset.refl _) (by seq_arith)
      (by seq_arith)
    exact b'.mono_bounds le_rfl (orElim_size_le hl (by seq_arith))⟩

/-- The generator of `orHypStep.pack`. -/
def orHypStep.gen [DecidableEq V] (Cs : List (List (Formula V))) (C : List (Formula V)) :
    Derivation V :=
  (orHypStep.pack Cs C).1

theorem Realizes.or_hyp_step [DecidableEq V] {Cs : List (List (Formula V))}
    {C : List (Formula V)} (hC : C ∈ Cs) (hd : depthList (Cs.map Formula.or) ≤ d) :
    Realizes (orHypStep.gen Cs C) hyps d (4 * sizeList (Cs.map Formula.or) ^ 2 + 2)
      (Cs.map Formula.or ⟹ C) :=
  (orHypStep.pack Cs C).2 hC hd

/-- Pack of `PTK.Derives.or_of_hyps`. The kept hypotheses are a list `hs` (data): the proof of
the library chooses, with the law of the excluded middle, whether a line is a hypothesis; the
generator tests membership in `hs`. In the realized form `hs` is a list of members of `hyps`
that contains the lines of `π` that are members of `hyps`. -/
@[blueprint "uni:or-of-hyps-pack"
  (statement := /-- \emph{From hypothesis sequents to antecedent disjunctions, as a generator.}
    Let $C_1,\dots,C_m$ be lists of formulas, $\Gamma_0=(\bigvee C_1,\dots,\bigvee C_m)$ of
    depth $\le d$ and total size $\mu$, and $h$ a list of members of $\mathcal H$ that contains
    every line of $\pi$ that is a member of $\mathcal H$. If $\pi$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H\cup\{\Rightarrow C_1,\dots,\Rightarrow C_m\}}
    \Gamma\Rightarrow\Delta$, then the generator of the deduction theorem with several
    discharged hypotheses realizes
    $\mathsf{PTK}[d,\ s\cdot6\,(\mu+1)^2]\vdash_{\mathcal H}\Gamma,\Gamma_0\Rightarrow\Delta$. -/)]
def orOfHyps.pack [DecidableEq V] (Cs : List (List (Formula V))) (hs : List (Sequent V))
    (Γ Δ : List (Formula V)) (π : Derivation V) :
    {ρ : Derivation V // ∀ {hyps : Set (Sequent V)} {d s : ℕ},
      (∀ T ∈ hs, T ∈ hyps) → (∀ T ∈ π, T ∈ hyps → T ∈ hs) →
      depthList (Cs.map Formula.or) ≤ d →
      Realizes π (hyps ∪ {S | ∃ C ∈ Cs, S = ([] ⟹ C)}) d s (Γ ⟹ Δ) →
      Realizes ρ hyps d (s * (6 * (sizeList (Cs.map Formula.or) + 1) ^ 2))
        (Γ ++ Cs.map Formula.or ⟹ Δ)} :=
  ⟨_, fun {hyps d s} hhs hcov hd h => by
    obtain ⟨hπ, hl, hdπ, hsπ⟩ := h
    /-- Step 1: only the hypotheses of $\mathcal H$ that are lines of $\pi$ are used, and they
    are in the list $h$. -/
    have hπ' : IsDerivation ({P | P ∈ hs} ∪ {S | ∃ C ∈ Cs, S = ([] ⟹ C)}) π := by
      refine hπ.restrict.mono ?_
      rintro T ⟨hT | hT, hTπ⟩
      · exact Or.inl (hcov T hTπ hT)
      · exact Or.inr hT
    /-- Step 2: the discharged hypotheses $\Rightarrow C_i$ with the context are realized by
    the generator `orHypStep.gen`; the deduction theorem with the context
    $(\Gamma_0,\emptyset)$. -/
    have key := Realizes.addCtxN (hyps := hyps) (hyps' := {P | P ∈ hs} ∪
      {S | ∃ C ∈ Cs, S = ([] ⟹ C)}) (Ds := Cs.map fun C => ([] ⟹ C)) (hs := hs)
      (ρs := fun T => orHypStep.gen Cs T.succ) (t := 4 * sizeList (Cs.map Formula.or) ^ 2 + 2)
      (Cs.map Formula.or) []
      (fun T hT => by
        rcases hT with hT | ⟨C, hC, rfl⟩
        · exact Or.inr hT
        · exact Or.inl (List.mem_map.2 ⟨C, hC, rfl⟩))
      hhs
      (fun T hT => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hT
        have e : ([] ⟹ C).addCtx (Cs.map Formula.or) [] = (Cs.map Formula.or ⟹ C) := by
          simp [Sequent.addCtx]
        rw [e]
        exact Realizes.or_hyp_step hC hd)
      hd (by simp) ⟨hπ', hl, hdπ, hsπ⟩
    rw [Sequent.addCtx_mk, List.append_nil, sizeList_nil] at key
    exact key.mono_bounds le_rfl (Nat.mul_le_mul_left _ (deductionFactor_le _))⟩

/-- The generator of `orOfHyps.pack`. -/
def orOfHyps.gen [DecidableEq V] (Cs : List (List (Formula V))) (hs : List (Sequent V))
    (Γ Δ : List (Formula V)) (π : Derivation V) : Derivation V :=
  (orOfHyps.pack Cs hs Γ Δ π).1

theorem Realizes.or_of_hyps [DecidableEq V] (Cs : List (List (Formula V))) {hs : List (Sequent V)}
    {Γ Δ : List (Formula V)} {π : Derivation V}
    (hhs : ∀ T ∈ hs, T ∈ hyps) (hcov : ∀ T ∈ π, T ∈ hyps → T ∈ hs)
    (hd : depthList (Cs.map Formula.or) ≤ d)
    (h : Realizes π (hyps ∪ {S | ∃ C ∈ Cs, S = ([] ⟹ C)}) d s (Γ ⟹ Δ)) :
    Realizes (orOfHyps.gen Cs hs Γ Δ π) hyps d (s * (6 * (sizeList (Cs.map Formula.or) + 1) ^ 2))
      (Γ ++ Cs.map Formula.or ⟹ Δ) :=
  (orOfHyps.pack Cs hs Γ Δ π).2 hhs hcov hd h

/-- `PTK.Derives.or_of_hyps` from `Realizes.or_of_hyps`: the list of kept hypotheses is the list
of the lines of the realizer that are members of `hyps`. -/
example : type_of% @Derives.or_of_hyps.{u} := fun {V hyps d s Γ Δ} Cs hd h => by
  classical
  obtain ⟨π, hπ⟩ := h.exists_realizes
  exact (Realizes.or_of_hyps Cs (hs := π.filter fun T => decide (T ∈ hyps))
    (fun T hT => of_decide_eq_true (List.mem_filter.1 hT).2)
    (fun T hT hH => List.mem_filter.2 ⟨hT, decide_eq_true hH⟩) hd hπ).derives

/-! ### Refutations -/

section Refutations

variable {n : ℕ}

/-- A refutation, as the list of its lines, realizes the empty sequent within its bounds
(`PTK.exists_refutation_iff_derives`, direction `→`; the generator is the list of lines). -/
@[blueprint "uni:refutation-realizes"
  (statement := /-- The list of lines of a PTK refutation $\pi$ of $F$ of depth at most $d$ and
    size at most $s$ realizes $\mathsf{PTK}[d,s]\vdash_{\mathcal H_F}\ \Rightarrow$. -/)]
theorem Refutation.realizes {F : CNF n} (π : Refutation F) {d s : ℕ} (hd : π.depth ≤ d)
    (hs : π.size ≤ s) : Realizes π.lines F.hyps d s Sequent.empty :=
  ⟨π.isDerivation, π.last_empty, hd, hs⟩

/-- Pack of `PTK.exists_refutation_iff_derives`, direction `←`: a realizer of the empty sequent
from the clause sequents is the list of lines of a refutation. The generator is the identity. -/
@[blueprint "uni:refutation-of-realizes-pack"
  (statement := /-- A list of lines $\pi$ that realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_F}\ \Rightarrow$ is the list of lines of a PTK
    refutation of $F$ of depth at most $d$ and size at most $s$. -/)]
def refutationOfRealizes.pack (π : Derivation (Fin n)) :
    {ρ : Derivation (Fin n) // ∀ {F : CNF n} {d s : ℕ},
      Realizes π F.hyps d s Sequent.empty →
      ∃ R : Refutation F, R.lines = ρ ∧ R.depth ≤ d ∧ R.size ≤ s} :=
  ⟨π, fun h => ⟨⟨π, h.1, h.2.1⟩, rfl, h.2.2.1, h.2.2.2⟩⟩

/-- The generator of `refutationOfRealizes.pack`. -/
def refutationOfRealizes.gen (π : Derivation (Fin n)) : Derivation (Fin n) :=
  (refutationOfRealizes.pack π).1

theorem Realizes.exists_refutation {F : CNF n} {π : Derivation (Fin n)} {d s : ℕ}
    (h : Realizes π F.hyps d s Sequent.empty) :
    ∃ R : Refutation F, R.lines = refutationOfRealizes.gen π ∧ R.depth ≤ d ∧ R.size ≤ s :=
  (refutationOfRealizes.pack π).2 h

/-- `PTK.exists_refutation_iff_derives` from `Refutation.realizes` and
`Realizes.exists_refutation`. -/
example : type_of% @exists_refutation_iff_derives := fun {n F d s} => by
  constructor
  · rintro ⟨π, hd, hs⟩
    exact (π.realizes hd hs).derives
  · intro h
    obtain ⟨π, hπ⟩ := h.exists_realizes
    obtain ⟨R, -, hd, hs⟩ := hπ.exists_refutation
    exact ⟨R, hd, hs⟩

/-- One premise of `PTK.exists_refutation_of_clauses`: a clause `C` of the list `Cs` that
contains the clause `C₀` of `F` has the sequent `⟹ C` from the hypothesis `⟹ C₀` by weakening. -/
@[blueprint "uni:clause-step-pack"
  (statement := /-- Let $C_0$ be a clause of $F$ with $C_0\subseteq C$, and $C$ a member of a
    list $\mathbf C$ of clauses with $\mathrm{dp}(\bigvee\mathbf C\Rightarrow)\le d$. The
    hypothesis sequent $\Rightarrow C_0$ followed by weakening realizes
    $\mathsf{PTK}[d,\ 2w+1+N]\vdash_{\mathcal H_F}\ \Rightarrow C$, where $w$ is the width
    of $F$ and $N$ the size of $\bigvee\mathbf C\Rightarrow$. -/)]
def clauseStep.pack (Cs : List (Clause n)) (C₀ C : Clause n) :
    {ρ : Derivation (Fin n) // ∀ {F : CNF n} {d : ℕ}, C₀ ∈ F → C₀ ⊆ C → C ∈ Cs →
      Sequent.depth (Cs.map Formula.clause ⟹ []) ≤ d →
      Realizes ρ F.hyps d (2 * F.width + 1 + Sequent.size (Cs.map Formula.clause ⟹ []))
        ([] ⟹ ofClause C)} :=
  ⟨_, fun {F d} hC₀ hsub hC hdep => by
    have hmem : Formula.clause C ∈ Cs.map Formula.clause := List.mem_map_of_mem hC
    have hs := size_le_sizeList hmem
    have hdA := depth_le_depthList hmem
    rw [size_clause] at hs
    rw [depth_clause] at hdA
    have hw := (CNF.width_le_iff F F.width).1 le_rfl C₀ hC₀
    have hs₀ := sizeList_ofClause_le C₀
    have hd₀ := depthList_le_of_subset (ofClause_subset hsub)
    have a0 : Realizes _ F.hyps d (2 * F.width + 1) ([] ⟹ ofClause C₀) :=
      Realizes.hyp_le (CNF.mem_hyps_iff.2 ⟨C₀, hC₀, rfl⟩) (by seq_arith) (by seq_arith)
    exact a0.weaken_le (List.Subset.refl _) (ofClause_subset hsub) (by seq_arith)
      (by seq_arith)⟩

/-- The generator of `clauseStep.pack`. -/
def clauseStep.gen (Cs : List (Clause n)) (C₀ C : Clause n) : Derivation (Fin n) :=
  (clauseStep.pack Cs C₀ C).1

theorem Realizes.clause_step {Cs : List (Clause n)} {C₀ C : Clause n} {F : CNF n} {d : ℕ}
    (hC₀ : C₀ ∈ F) (hsub : C₀ ⊆ C) (hC : C ∈ Cs)
    (hdep : Sequent.depth (Cs.map Formula.clause ⟹ []) ≤ d) :
    Realizes (clauseStep.gen Cs C₀ C) F.hyps d
      (2 * F.width + 1 + Sequent.size (Cs.map Formula.clause ⟹ [])) ([] ⟹ ofClause C) :=
  (clauseStep.pack Cs C₀ C).2 hC₀ hsub hC hdep

/-- Pack of `PTK.exists_refutation_of_clauses`. The clause `C₀` of `F` contained in the clause
`C` is data: a function `W` of the clause (the library has an existence statement; its witness
is chosen with `choose`). -/
@[blueprint "uni:refutation-of-clauses-pack"
  (statement := /-- \emph{From a refutation of clause formulas to a refutation of the CNF, as a
    generator.} Let $\mathbf C$ be a list of clauses and $W$ a map such that $W(C)$ is a clause
    of $F$ contained in $C$ for every $C\in\mathbf C$. If $\pi$ realizes
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H_F}\bigvee\mathbf C\Rightarrow$, then the generator
    of the discharge of disjunctions, with the lines of the clause steps $W(C)\subseteq C$,
    realizes $\mathsf{PTK}[d,\ s+|\mathbf C|\,(2w+1+6N)]\vdash_{\mathcal H_F}\ \Rightarrow$,
    with $w$ the width of $F$ and $N$ the size of $\bigvee\mathbf C\Rightarrow$. -/)]
def refutationOfClauses.pack (Cs : List (Clause n)) (W : Clause n → Clause n)
    (π : Derivation (Fin n)) :
    {ρ : Derivation (Fin n) // ∀ {F : CNF n} {d s : ℕ},
      (∀ C ∈ Cs, W C ∈ F ∧ W C ⊆ C) →
      Realizes π F.hyps d s (Cs.map Formula.clause ⟹ []) →
      Realizes ρ F.hyps d
        (s + Cs.length * (2 * F.width + 1 + 6 * Sequent.size (Cs.map Formula.clause ⟹ [])))
        Sequent.empty} :=
  ⟨_, fun {F d s} hCs h => by
    have e : Cs.map (fun i => Formula.or (ofClause i)) ++ [] = Cs.map Formula.clause := by
      rw [List.append_nil]
      rfl
    have hdep := h.depth_le
    /-- Step 1: every $\Rightarrow C_i$ follows from a clause sequent of $F$ by the structural
    rule (`clauseStep.gen`). -/
    have hC' : ∀ C ∈ Cs, Realizes (clauseStep.gen Cs (W C) C) F.hyps d
        (2 * F.width + 1 + Sequent.size (Cs.map Formula.clause ⟹ [])) ([] ⟹ ofClause C) :=
      fun C hC => Realizes.clause_step (hCs C hC).1 (hCs C hC).2 hC hdep
    have h' : Realizes π F.hyps d s (Cs.map (fun i => Formula.or (ofClause i)) ++ [] ⟹ []) := by
      rw [e]
      exact h
    /-- Step 2: discharge the disjunctions. -/
    have key := Realizes.discharge_or (Cf := ofClause) (σ := fun C => clauseStep.gen Cs (W C) C)
      (Γ := []) (Δ := []) Cs hC' h'
    rw [e] at key
    exact key.mono_bounds le_rfl (le_of_eq (by ring))⟩

/-- The generator of `refutationOfClauses.pack`. -/
def refutationOfClauses.gen (Cs : List (Clause n)) (W : Clause n → Clause n)
    (π : Derivation (Fin n)) : Derivation (Fin n) :=
  (refutationOfClauses.pack Cs W π).1

theorem Realizes.refutation_of_clauses {F : CNF n} {Cs : List (Clause n)} {W : Clause n → Clause n}
    {π : Derivation (Fin n)} {d s : ℕ} (hCs : ∀ C ∈ Cs, W C ∈ F ∧ W C ⊆ C)
    (h : Realizes π F.hyps d s (Cs.map Formula.clause ⟹ [])) :
    Realizes (refutationOfClauses.gen Cs W π) F.hyps d
      (s + Cs.length * (2 * F.width + 1 + 6 * Sequent.size (Cs.map Formula.clause ⟹ [])))
      Sequent.empty :=
  (refutationOfClauses.pack Cs W π).2 hCs h

/-- `PTK.exists_refutation_of_clauses` from `Realizes.refutation_of_clauses`: the witnesses are
chosen. -/
example : type_of% @exists_refutation_of_clauses := fun {n F Cs d s} hCs h => by
  classical
  have hex : ∀ C, ∃ C₀, C ∈ Cs → C₀ ∈ F ∧ C₀ ⊆ C := fun C => by
    by_cases hC : C ∈ Cs
    · obtain ⟨C₀, h₀, h₁⟩ := hCs C hC
      exact ⟨C₀, fun _ => ⟨h₀, h₁⟩⟩
    · exact ⟨C, fun h => absurd h hC⟩
  choose W hW using hex
  obtain ⟨π, hπ⟩ := h.exists_realizes
  obtain ⟨R, -, hd, hs⟩ :=
    (Realizes.refutation_of_clauses (fun C hC => hW C hC) hπ).exists_refutation
  exact ⟨R, hd, hs⟩

/-- Pack of `PTK.Refutation.derives_formulas`: from a realizer of the empty sequent from the
clause sequents to the clause formulas as antecedent. -/
@[blueprint "uni:derives-formulas-pack"
  (statement := /-- \emph{From a refutation of a CNF to a refutation of its clause formulas, as
    a generator.} Let $\pi$ realize $\mathsf{PTK}[d,s]\vdash_{\mathcal H_F}\ \Rightarrow$,
    $d\ge2$, and let $\mu$ be the total size of the clause formulas $\bigvee C$, $C\in F$.
    Then the generator of the deduction theorem with the discharged hypotheses $\Rightarrow C$,
    $C\in F$, realizes
    $\mathsf{PTK}[d,\ s\cdot6\,(\mu+1)^2]\vdash_{\mathcal H}\bigvee C_1,\dots,
    \bigvee C_m\Rightarrow$ from any hypotheses $\mathcal H$. -/)]
def derivesFormulas.pack (F : CNF n) (π : Derivation (Fin n)) :
    {ρ : Derivation (Fin n) // ∀ {hyps : Set (Sequent (Fin n))} {d s : ℕ},
      Realizes π F.hyps d s Sequent.empty → 2 ≤ d →
      Realizes ρ hyps d (s * (6 * (sizeList F.formulas + 1) ^ 2)) (F.formulas ⟹ [])} :=
  ⟨_, fun {hyps d s} h h2 => by
    have e : (F.map ofClause).map Formula.or = F.formulas := by
      rw [List.map_map]
      rfl
    /-- Step 1: the hypotheses of $F$ are among the discharged hypotheses $\Rightarrow C_i$. -/
    have h1 : Realizes π ((∅ : Set (Sequent (Fin n))) ∪
        {S | ∃ C ∈ F.map ofClause, S = ([] ⟹ C)}) d s ([] ⟹ []) := by
      refine h.mono_hyps ?_
      intro S hS
      obtain ⟨C, hC, rfl⟩ := CNF.mem_hyps_iff.1 hS
      exact Or.inr ⟨ofClause C, List.mem_map_of_mem hC, rfl⟩
    /-- Step 2: the deduction theorem with the context $\bigvee C_1,\dots,\bigvee C_m$,
    from no kept hypotheses. -/
    have key := Realizes.or_of_hyps (hyps := ∅) (F.map ofClause) (hs := ([] : List (Sequent _)))
      (fun T hT => absurd hT (List.not_mem_nil))
      (fun T _ hH => absurd hH (Set.notMem_empty _))
      (by rw [e]; exact (depthList_formulas_le F).trans h2) h1
    rw [e] at key
    exact (key.mono_hyps (Set.empty_subset _))⟩

/-- The generator of `derivesFormulas.pack`. -/
def derivesFormulas.gen (F : CNF n) (π : Derivation (Fin n)) : Derivation (Fin n) :=
  (derivesFormulas.pack F π).1

theorem Realizes.derives_formulas {F : CNF n} {π : Derivation (Fin n)} {d s : ℕ}
    {hyps : Set (Sequent (Fin n))} (h : Realizes π F.hyps d s Sequent.empty) (h2 : 2 ≤ d) :
    Realizes (derivesFormulas.gen F π) hyps d (s * (6 * (sizeList F.formulas + 1) ^ 2))
      (F.formulas ⟹ []) :=
  (derivesFormulas.pack F π).2 h h2

/-- `PTK.Refutation.derives_formulas` from `Realizes.derives_formulas`. -/
example : type_of% @Refutation.derives_formulas := fun {_ _ _} π {_} hd h2 =>
  (Realizes.derives_formulas (π.realizes hd le_rfl) h2).derives

end Refutations

end PTK

end TC0SubExp
