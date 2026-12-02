import TC0SubExp.Uniform
import TC0SubExp.ArithImpl.ModLawsOrder
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.LawCalcInd

/-!
# The derivations of `ArithImpl/ModLawsOrder.lean` named

The twin of `TC0SubExp/ArithImpl/ModLawsOrder.lean`: for every statement that produces a derivation,
in the order of the library file, a pack (`X.pack`), its generator (`X.gen`), the statement with the
generator named, and the statement of the library recovered from it. Written by
`script/genpack2.py`; every pack is the proof of the library after renaming
(completed by hand where needed).
-/

namespace TC0SubExp

universe u v

open Formula PTK

namespace ArithImpl

/-- `_root_.TC0SubExp.PTK.DerivesEach.ultConst_ite_of_imp` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library, ported. -/
def _root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → List (Sequent V) → Bool → List (Derivation V) →
         List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {Ps : List (Sequent V)} {f : Bool}
        {π₁ : List (Derivation V)} [DecidableEq V] (_h : f = true → RealizesEach π₁ hyps d s Ps),
          RealizesEach (ρ V Ps f π₁) hyps d s (if f then Ps else [])} :=
  ⟨fun _ _ _ f π₁ => if f then π₁ else [], by
    intro V hyps d s Ps f π₁ _ h
    by_cases hf : f = true
    · simp only [hf, ↓reduceIte]
      exact h hf
    · simp only [hf]
      exact List.Forall₂.nil⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.gen (V : Type u) [DecidableEq V]
    (Ps : List (Sequent V)) (f : Bool) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.pack).1 V Ps f π₁

/-- `_root_.TC0SubExp.PTK.DerivesEach.ultConst_ite_of_imp` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-ite-of-imp-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.ultConst\_ite\_of\_imp` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.ultConst_ite_of_imp :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {Ps : List (Sequent V)} {f : Bool}
      {π₁ : List (Derivation V)} [DecidableEq V] (_h : f = true → RealizesEach π₁ hyps d s Ps),
        RealizesEach (_root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.gen V Ps f π₁) hyps d s
          (if f then Ps else []) :=
  (_root_.TC0SubExp.PTK.ultConst_ite_of_imp_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.ultConst_ite_of_imp`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_ite_of_imp_each' :
    type_of% @TC0SubExp.PTK.DerivesEach.ultConst_ite_of_imp.{u} := by
  classical
  intro V hyps d s Ps f h
  choose! π₁' h' using fun u1 => (h u1).exists_realizesEach
  exact ((_root_.TC0SubExp.PTK.RealizesEach.ultConst_ite_of_imp) h').derivesEach

/-- `_root_.TC0SubExp.PTK.DerivesEach.ultConst_of_ite_true` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library, ported. -/
def _root_.TC0SubExp.PTK.ultConst_of_ite_true_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → List (Sequent V) → List (Sequent V) → Bool →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {Ps Qs : List (Sequent V)} {f : Bool}
        {π₁ : List (Derivation V)} [DecidableEq V] (_hf : f = true)
        (_h : RealizesEach π₁ hyps d s (if f then Ps else Qs)),
          RealizesEach (ρ V Ps Qs f π₁) hyps d s Ps} :=
  ⟨fun _ _ _ _ _ π₁ => π₁, by
    intro V hyps d s Ps Qs f π₁ _ hf h
    simp only [hf, ↓reduceIte] at h
    exact h⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_of_ite_true_each.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_of_ite_true_each.gen (V : Type u) [DecidableEq V]
    (Ps Qs : List (Sequent V)) (f : Bool) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.ultConst_of_ite_true_each.pack).1 V Ps Qs f π₁

/-- `_root_.TC0SubExp.PTK.DerivesEach.ultConst_of_ite_true` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-of-ite-true-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.ultConst\_of\_ite\_true` of
    the library with its derivations named: the generator of this pack, a function of the data of
    the statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.ultConst_of_ite_true :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {Ps Qs : List (Sequent V)} {f : Bool}
      {π₁ : List (Derivation V)} [DecidableEq V] (_hf : f = true)
      (_h : RealizesEach π₁ hyps d s (if f then Ps else Qs)),
        RealizesEach (_root_.TC0SubExp.PTK.ultConst_of_ite_true_each.gen V Ps Qs f π₁)
          hyps d s Ps :=
  (_root_.TC0SubExp.PTK.ultConst_of_ite_true_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.ultConst_of_ite_true`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_of_ite_true_each' :
    type_of% @TC0SubExp.PTK.DerivesEach.ultConst_of_ite_true.{u} := by
  classical
  intro V hyps d s Ps Qs f hf h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((_root_.TC0SubExp.PTK.RealizesEach.ultConst_of_ite_true) hf h').derivesEach

/-- `_root_.TC0SubExp.PTK.DerivesEach.ultConst_of_ite_false` (`ArithImpl/ModLawsOrder.lean`) with
the derivations named: a pack without a constant. The proof is the proof of the library, ported. -/
def _root_.TC0SubExp.PTK.ultConst_of_ite_false_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → List (Sequent V) → List (Sequent V) → Bool →
         List (Derivation V) → List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {Ps Qs : List (Sequent V)} {f : Bool}
        {π₁ : List (Derivation V)} [DecidableEq V] (_hf : f = false)
        (_h : RealizesEach π₁ hyps d s (if f then Ps else Qs)),
          RealizesEach (ρ V Ps Qs f π₁) hyps d s Qs} :=
  ⟨fun _ _ _ _ _ π₁ => π₁, by
    intro V hyps d s Ps Qs f π₁ _ hf h
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    exact h⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_of_ite_false_each.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_of_ite_false_each.gen (V : Type u) [DecidableEq V]
    (Ps Qs : List (Sequent V)) (f : Bool) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.ultConst_of_ite_false_each.pack).1 V Ps Qs f π₁

/-- `_root_.TC0SubExp.PTK.DerivesEach.ultConst_of_ite_false` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-of-ite-false-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.ultConst\_of\_ite\_false` of
    the library with its derivations named: the generator of this pack, a function of the data of
    the statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.ultConst_of_ite_false :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {Ps Qs : List (Sequent V)} {f : Bool}
      {π₁ : List (Derivation V)} [DecidableEq V] (_hf : f = false)
      (_h : RealizesEach π₁ hyps d s (if f then Ps else Qs)),
        RealizesEach (_root_.TC0SubExp.PTK.ultConst_of_ite_false_each.gen V Ps Qs f π₁)
          hyps d s Qs :=
  (_root_.TC0SubExp.PTK.ultConst_of_ite_false_each.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.DerivesEach.ultConst_of_ite_false`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_of_ite_false_each' :
    type_of% @TC0SubExp.PTK.DerivesEach.ultConst_of_ite_false.{u} := by
  classical
  intro V hyps d s Ps Qs f hf h
  obtain ⟨_, h'⟩ := h.exists_realizesEach
  exact ((_root_.TC0SubExp.PTK.RealizesEach.ultConst_of_ite_false) hf h').derivesEach

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_negR` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.ultConst_negR.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A : Formula V} {N : ℕ} {π₁ : Derivation V}
        [DecidableEq V] (_h : Realizes π₁ hyps d t ([A] ⟹ [])) (_hA : A.size ≤ N)
        (_hd : A.depth + 1 ≤ d),
          Realizes (ρ V A π₁) hyps d (t + (N + 2)) ([] ⟹ [neg A])} :=
  ⟨_, by
    intro V hyps d t A N π₁ _ h hA hd
    exact (h.negR.mono_bounds (max_le le_rfl hd) (by seq_arith)
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_negR.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_negR.gen (V : Type u) [DecidableEq V] (A : Formula V)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_negR.pack).1 V A π₁

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_negR` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-negr-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_negR` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_negR :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A : Formula V} {N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d t ([A] ⟹ [])) (_hA : A.size ≤ N)
      (_hd : A.depth + 1 ≤ d),
        Realizes (_root_.TC0SubExp.PTK.ultConst_negR.gen V A π₁)
          hyps d (t + (N + 2)) ([] ⟹ [neg A]) :=
  (_root_.TC0SubExp.PTK.ultConst_negR.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_negR`, from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_negR' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_negR.{u} := by
  classical
  intro V hyps d t A N h hA hd
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.ultConst_negR) h' hA hd).derives

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_negL` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.ultConst_negL.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A : Formula V} {N : ℕ} {π₁ : Derivation V}
        [DecidableEq V] (_h : Realizes π₁ hyps d t ([] ⟹ [A])) (_hA : A.size ≤ N)
        (_hd : A.depth + 1 ≤ d),
          Realizes (ρ V A π₁) hyps d (t + (N + 2)) ([neg A] ⟹ [])} :=
  ⟨_, by
    intro V hyps d t A N π₁ _ h hA hd
    exact (h.negL.mono_bounds (max_le le_rfl hd) (by seq_arith)
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_negL.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_negL.gen (V : Type u) [DecidableEq V] (A : Formula V)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_negL.pack).1 V A π₁

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_negL` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-negl-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_negL` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_negL :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A : Formula V} {N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d t ([] ⟹ [A])) (_hA : A.size ≤ N)
      (_hd : A.depth + 1 ≤ d),
        Realizes (_root_.TC0SubExp.PTK.ultConst_negL.gen V A π₁)
          hyps d (t + (N + 2)) ([neg A] ⟹ []) :=
  (_root_.TC0SubExp.PTK.ultConst_negL.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_negL`, from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_negL' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_negL.{u} := by
  classical
  intro V hyps d t A N h hA hd
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.ultConst_negL) h' hA hd).derives

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_of_negR` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.ultConst_of_negR.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A : Formula V} {N : ℕ} {π₁ : Derivation V}
        [DecidableEq V] (_h : Realizes π₁ hyps d t ([] ⟹ [neg A])) (_hA : A.size ≤ N),
          Realizes (ρ V A π₁) hyps d (4 * (t + (4 * N + 4))) ([A] ⟹ [])} :=
  ⟨_, by
    intro V hyps d t A N π₁ _ h hA
    have hd := h.depth_le
    have h1 : Realizes _ hyps d (4 * N + 4) ([neg A, A] ⟹ []) :=
      (Realizes.ax A).negL.mono_bounds (by seq_arith) (by seq_arith)
    exact h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [A]) (Δ₂ := []) h1⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_of_negR.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_of_negR.gen (V : Type u) [DecidableEq V] (A : Formula V)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_of_negR.pack).1 V A π₁

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_of_negR` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-of-negr-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_of\_negR` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_of_negR :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A : Formula V} {N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d t ([] ⟹ [neg A])) (_hA : A.size ≤ N),
        Realizes (_root_.TC0SubExp.PTK.ultConst_of_negR.gen V A π₁) hyps d (4 * (t + (4 * N + 4)))
          ([A] ⟹ []) :=
  (_root_.TC0SubExp.PTK.ultConst_of_negR.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_of_negR`, from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_of_negR' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_of_negR.{u} := by
  classical
  intro V hyps d t A N h hA
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.ultConst_of_negR) h' hA).derives

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_of_negL` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.ultConst_of_negL.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A : Formula V} {N : ℕ} {π₁ : Derivation V}
        [DecidableEq V] (_h : Realizes π₁ hyps d t ([neg A] ⟹ [])) (_hA : A.size ≤ N),
          Realizes (ρ V A π₁) hyps d (4 * (4 * N + 4 + t)) ([] ⟹ [A])} :=
  ⟨_, by
    intro V hyps d t A N π₁ _ h hA
    have hd := h.depth_le
    have h1 : Realizes _ hyps d (4 * N + 4) ([] ⟹ [neg A, A]) :=
      (Realizes.ax A).negR.mono_bounds (by seq_arith) (by seq_arith)
    exact h1.cut_append_le (Γ₁ := []) (Δ₁ := [A]) (Γ₂ := []) (Δ₂ := []) h⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_of_negL.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_of_negL.gen (V : Type u) [DecidableEq V] (A : Formula V)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_of_negL.pack).1 V A π₁

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_of_negL` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-of-negl-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_of\_negL` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_of_negL :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A : Formula V} {N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d t ([neg A] ⟹ [])) (_hA : A.size ≤ N),
        Realizes (_root_.TC0SubExp.PTK.ultConst_of_negL.gen V A π₁) hyps d (4 * (4 * N + 4 + t))
          ([] ⟹ [A]) :=
  (_root_.TC0SubExp.PTK.ultConst_of_negL.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_of_negL`, from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_of_negL' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_of_negL.{u} := by
  classical
  intro V hyps d t A N h hA
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.ultConst_of_negL) h' hA).derives

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_mp` (`ArithImpl/ModLawsOrder.lean`) with the derivations
named: a pack without a constant. The proof is the proof of the library after renaming. -/
def _root_.TC0SubExp.PTK.ultConst_mp.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → Derivation V → Derivation V →
         Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {A B : Formula V} {π₁ π₂ : Derivation V}
        [DecidableEq V] (_h : Realizes π₁ hyps d s ([] ⟹ [A]))
        (_h' : Realizes π₂ hyps d t ([A] ⟹ [B])),
          Realizes (ρ V A B π₁ π₂) hyps d (4 * (s + t)) ([] ⟹ [B])} :=
  ⟨_, by
    intro V hyps d s t A B π₁ π₂ _ h h'
    exact (h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [B]) h'
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_mp.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_mp.gen (V : Type u) [DecidableEq V] (A B : Formula V)
    (π₁ π₂ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_mp.pack).1 V A B π₁ π₂

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_mp` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-mp-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_mp` of the library with
    its derivations named: the generator of this pack, a function of the data of the statement and
    not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_mp :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {A B : Formula V} {π₁ π₂ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d s ([] ⟹ [A]))
      (_h' : Realizes π₂ hyps d t ([A] ⟹ [B])),
        Realizes (_root_.TC0SubExp.PTK.ultConst_mp.gen V A B π₁ π₂)
          hyps d (4 * (s + t)) ([] ⟹ [B]) :=
  (_root_.TC0SubExp.PTK.ultConst_mp.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_mp`, from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_mp' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_mp.{u} := by
  classical
  intro V hyps d s t A B h h'
  obtain ⟨_, h₁⟩ := h.exists_realizes
  obtain ⟨_, h₂⟩ := h'.exists_realizes
  exact (Realizes.ultConst_mp h₁ h₂).derives

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_mt` (`ArithImpl/ModLawsOrder.lean`) with the derivations
named: a pack without a constant. The proof is the proof of the library after renaming. -/
def _root_.TC0SubExp.PTK.ultConst_mt.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → Derivation V → Derivation V →
         Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {A B : Formula V} {π₁ π₂ : Derivation V}
        [DecidableEq V] (_h : Realizes π₁ hyps d s ([A] ⟹ [B]))
        (_h' : Realizes π₂ hyps d t ([B] ⟹ [])),
          Realizes (ρ V A B π₁ π₂) hyps d (4 * (s + t)) ([A] ⟹ [])} :=
  ⟨_, by
    intro V hyps d s t A B π₁ π₂ _ h h'
    exact (h.cut_append_le (Γ₁ := [A]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) h'
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_mt.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_mt.gen (V : Type u) [DecidableEq V] (A B : Formula V)
    (π₁ π₂ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_mt.pack).1 V A B π₁ π₂

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_mt` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-mt-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_mt` of the library with
    its derivations named: the generator of this pack, a function of the data of the statement and
    not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_mt :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {A B : Formula V} {π₁ π₂ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d s ([A] ⟹ [B]))
      (_h' : Realizes π₂ hyps d t ([B] ⟹ [])),
        Realizes (_root_.TC0SubExp.PTK.ultConst_mt.gen V A B π₁ π₂)
          hyps d (4 * (s + t)) ([A] ⟹ []) :=
  (_root_.TC0SubExp.PTK.ultConst_mt.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_mt`, from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_mt' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_mt.{u} := by
  classical
  intro V hyps d s t A B h h'
  obtain ⟨_, h₁⟩ := h.exists_realizes
  obtain ⟨_, h₂⟩ := h'.exists_realizes
  exact (Realizes.ultConst_mt h₁ h₂).derives

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_contra` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.ultConst_contra.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Derivation V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {A : Formula V} {π₁ π₂ : Derivation V}
        [DecidableEq V] (_h : Realizes π₁ hyps d s ([] ⟹ [A]))
        (_h' : Realizes π₂ hyps d t ([A] ⟹ [])),
          Realizes (ρ V A π₁ π₂) hyps d (4 * (s + t)) ([] ⟹ [])} :=
  ⟨_, by
    intro V hyps d s t A π₁ π₂ _ h h'
    exact (h.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := []) h'
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_contra.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_contra.gen (V : Type u) [DecidableEq V] (A : Formula V)
    (π₁ π₂ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_contra.pack).1 V A π₁ π₂

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_contra` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-contra-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_contra` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_contra :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {A : Formula V} {π₁ π₂ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d s ([] ⟹ [A]))
      (_h' : Realizes π₂ hyps d t ([A] ⟹ [])),
        Realizes (_root_.TC0SubExp.PTK.ultConst_contra.gen V A π₁ π₂)
          hyps d (4 * (s + t)) ([] ⟹ []) :=
  (_root_.TC0SubExp.PTK.ultConst_contra.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_contra`, from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_contra' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_contra.{u} := by
  classical
  intro V hyps d s t A h h'
  obtain ⟨_, h₁⟩ := h.exists_realizes
  obtain ⟨_, h₂⟩ := h'.exists_realizes
  exact (Realizes.ultConst_contra h₁ h₂).derives

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_exfalso` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.ultConst_exfalso.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {F : Formula V} {N : ℕ} {π₁ : Derivation V}
        [DecidableEq V] (_h : Realizes π₁ hyps d s ([] ⟹ [])) (_hF : F.size ≤ N)
        (_hd : F.depth ≤ d),
          Realizes (ρ V F π₁) hyps d (s + (N + 1)) ([] ⟹ [F])} :=
  ⟨_, by
    intro V hyps d s F N π₁ _ h hF hd
    exact (h.weaken_le (List.nil_subset _) (List.nil_subset _) (by seq_arith) (by seq_arith)
)⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_exfalso.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_exfalso.gen (V : Type u) [DecidableEq V] (F : Formula V)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_exfalso.pack).1 V F π₁

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_exfalso` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-exfalso-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_exfalso` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_exfalso :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {F : Formula V} {N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d s ([] ⟹ [])) (_hF : F.size ≤ N) (_hd : F.depth ≤ d),
        Realizes (_root_.TC0SubExp.PTK.ultConst_exfalso.gen V F π₁)
          hyps d (s + (N + 1)) ([] ⟹ [F]) :=
  (_root_.TC0SubExp.PTK.ultConst_exfalso.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_exfalso`, from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_exfalso' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_exfalso.{u} := by
  classical
  intro V hyps d s F N h hF hd
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.ultConst_exfalso) h' hF hd).derives

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_contrapose` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.ultConst_contrapose.pack :
    {ρ : (V : Type u) → [DecidableEq V] → Formula V → Formula V → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A B : Formula V} {N : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_h : Realizes π₁ hyps d t ([A] ⟹ [B]))
        (_hA : A.size ≤ N)
        (_hB : B.size ≤ N) (_hdA : A.depth + 1 ≤ d) (_hdB : B.depth + 1 ≤ d),
          Realizes (ρ V A B π₁) hyps d (t + (2 * N + 3) + (2 * N + 3) + (2 * N + 3))
            ([neg B] ⟹ [neg A])} :=
  ⟨_, by
    intro V hyps d t A B N π₁ _ h hA hB hdA hdB
    have h1 : Realizes _ hyps d (t + (2 * N + 3)) ([] ⟹ [neg A, B]) :=
      h.negR.mono_bounds (max_le le_rfl hdA) (by seq_arith)
    have h2 : Realizes _ hyps d (t + (2 * N + 3) + (2 * N + 3)) ([] ⟹ [B, neg A]) :=
      h1.weaken_le (List.Subset.refl _) (by simp) (by seq_arith) (by seq_arith)
    exact h2.negL.mono_bounds (max_le le_rfl hdB) (by seq_arith)⟩

/-- The generator of `_root_.TC0SubExp.PTK.ultConst_contrapose.pack`. -/
def _root_.TC0SubExp.PTK.ultConst_contrapose.gen (V : Type u) [DecidableEq V] (A B : Formula V)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.ultConst_contrapose.pack).1 V A B π₁

/-- `_root_.TC0SubExp.PTK.Derives.ultConst_contrapose` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-ultconst-contrapose-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.ultConst\_contrapose` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.ultConst_contrapose :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {A B : Formula V} {N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_h : Realizes π₁ hyps d t ([A] ⟹ [B])) (_hA : A.size ≤ N) (_hB : B.size ≤ N)
      (_hdA : A.depth + 1 ≤ d) (_hdB : B.depth + 1 ≤ d),
        Realizes (_root_.TC0SubExp.PTK.ultConst_contrapose.gen V A B π₁) hyps d
          (t + (2 * N + 3) + (2 * N + 3) + (2 * N + 3)) ([neg B] ⟹ [neg A]) :=
  (_root_.TC0SubExp.PTK.ultConst_contrapose.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.ultConst_contrapose`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.ultConst_contrapose' :
    type_of% @TC0SubExp.PTK.Derives.ultConst_contrapose.{u} := by
  classical
  intro V hyps d t A B N h hA hB hdA hdB
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.ultConst_contrapose) h' hA hB hdA hdB).derives

/-- `ultConst_carryRecLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library, ported.
-/
def ultConst_carryRecLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X Y : BitSeq V) (i M e : ℕ),
        BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
          (carryRecLaw X Y i).Realized (ρ V X Y i) (e + 6) (c * ((i + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ X Y i M e hX hY =>
      Law.Realized.of_le ?core le_rfl (hc i M)⟩
    case core =>
      let H : Set (Sequent V) := {H | H ∈ (carryRecLaw X Y i).hyps}
      have hXi := hX i (Nat.lt_succ_self i)
      have hYi := hY i (Nat.lt_succ_self i)
      have hC := size_depth_carry_le hX hY (Nat.le_succ i)
      have hC' := size_depth_carry_le hX hY (le_refl (i + 1))
      have hT := fun j (hj : j < i) => size_depth_carryTerm_le hX hY (Nat.le_succ i) hj
      have hT' := fun j (hj : j < i) =>
        size_depth_carryTerm_le hX hY (le_refl (i + 1)) (Nat.lt_succ_of_lt hj)
      have hstr := fun j (hj : j < i) =>
        realizes_carryTerm (hyps := H) (D := e + 6) hX hY hj (by omega)
      have hTC : ∀ j < i, Realizes _ H (e + 6) _ ([carryTerm X Y i j] ⟹ [carry X Y i]) :=
        fun j hj => Realizes.or_intro_le (N := carrySize (i + 1) M)
          (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) (hC.2.trans (by omega)) hC.1
      have hTC' : ∀ j < i,
          Realizes _ H (e + 6) _ ([carryTerm X Y (i + 1) j] ⟹ [carry X Y (i + 1)]) :=
        fun j hj => Realizes.or_intro_le (N := carrySize (i + 1) M)
          (List.mem_map.2 ⟨j, List.mem_range.2 (Nat.lt_succ_of_lt hj), rfl⟩)
          (hC'.2.trans (by omega)) hC'.1
      have hfwd : ∀ j < i, Realizes _ H (e + 6) _
          ([carryTerm X Y (i + 1) j] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) := fun j hj =>
        (Law.realizes_step_of_abstract (hτ _) _ carryTermLaw_valid (k := 3) (by decide) _
          (carryTermLaw_subst (X i) (Y i) (carry X Y i) (carryTerm X Y i j)
            (carryTerm X Y (i + 1) j))
          (M := carrySize (i + 1) M + M) (e := e + 3)
          (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
            bdd_vecCons (bdd_mono hC) <| bdd_vecCons (bdd_mono (hT j hj)) <|
            bdd_vecCons (bdd_mono (hT' j hj)) bdd_vecEmpty)
          (by omega)
          (RealizesEach.cons (hstr j hj).1 <| RealizesEach.cons (hTC j hj) <|
            RealizesEach.single (hstr j hj).2.1)).head
      have hgen : Realizes _ H (e + 6) _
          ([Formula.and [X i, Y i]] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) :=
        (Law.realizes_step_of_abstract (hτ _) _ carryGenLaw_valid (k := 3) (by decide) _
          (carryGenLaw_subst (X i) (Y i) (carry X Y i))
          (M := carrySize (i + 1) M + M) (e := e + 3)
          (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
            bdd_vecCons (bdd_mono hC) bdd_vecEmpty)
          (by omega) RealizesEach.nil).head
      have fwd : Realizes _ H (e + 6) _
          ([carry X Y (i + 1)] ⟹ [maj3 (X i) (Y i) (carry X Y i)]) :=
        Realizes.of_eq (by rw [carry_succ])
          (Realizes.orL_append_single (List.range i) (g := carryTerm X Y (i + 1)) (m := i)
            (N := 2 * carrySize (i + 1) M + 2 * M + 4)
            (fun j hj => hfwd j (List.mem_range.1 hj)) hgen (by simp)
            (by rw [← carry_succ]; bit_arith) (by rw [← carry_succ]; bit_arith))
      have hand : Realizes _ H (e + 6) _ ([Formula.and [X i, Y i]] ⟹ [carry X Y (i + 1)]) :=
        Realizes.of_eq (by rw [carry_succ])
          (Realizes.or_intro_le (N := carrySize (i + 1) M) (by simp)
            (by rw [← carry_succ]; exact hC'.2.trans (by omega))
            (by rw [← carry_succ]; exact hC'.1))
      have hback : ∀ j < i, Realizes _ H (e + 6) _
          ([carryTerm X Y i j, Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]) := fun j hj =>
        (hstr j hj).2.2.cut_append_le (Γ₁ := [carryTerm X Y i j, Formula.or [X i, Y i]])
          (Δ₁ := []) (Γ₂ := []) (Δ₂ := [carry X Y (i + 1)]) (hTC' j hj)
      have hpc : Realizes _ H (e + 6) _
          ([Formula.or [X i, Y i], carry X Y i] ⟹ [carry X Y (i + 1)]) :=
        (Realizes.orL_uniform (List.range i) (g := carryTerm X Y i)
          (Γ := [Formula.or [X i, Y i]]) (Δ := [carry X Y (i + 1)]) (m := i)
          (N := 2 * carrySize (i + 1) M + 2 * M + 4)
          (fun j hj => hback j (List.mem_range.1 hj)) (by simp)
          (by
            change (carry X Y i :: [Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]).depth ≤ e + 6
            bit_arith)
          (by
            change (carry X Y i :: [Formula.or [X i, Y i]] ⟹ [carry X Y (i + 1)]).size ≤ _
            bit_arith)).weaken_le (Γ' := [Formula.or [X i, Y i], carry X Y i])
          (L := 2 * carrySize (i + 1) M + 2 * M + 4)
          (List.cons_subset.2 ⟨by simp [carry], by simp⟩) (List.Subset.refl _) (by bit_arith)
          (by bit_arith)
      have back : Realizes _ H (e + 6) _
          ([maj3 (X i) (Y i) (carry X Y i)] ⟹ [carry X Y (i + 1)]) :=
        (Law.realizes_step_of_abstract (hτ _) _ carryBackLaw_valid (k := 3) (by decide) _
          (carryBackLaw_subst (X i) (Y i) (carry X Y i) (carry X Y (i + 1)))
          (M := carrySize (i + 1) M + M) (e := e + 3)
          (bdd_vecCons (bdd_mono hXi) <| bdd_vecCons (bdd_mono hYi) <|
            bdd_vecCons (bdd_mono hC) <| bdd_vecCons (bdd_mono hC') bdd_vecEmpty)
          (by omega) (RealizesEach.cons hand (RealizesEach.single hpc))).head
      exact RealizesEach.iffSeqs fwd back
    case hf => poly_bdd⟩

/-- The generator of `ultConst_carryRecLaw.pack`. -/
def ultConst_carryRecLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X Y : BitSeq V) (i : ℕ) :
    List (Derivation V) :=
  (ultConst_carryRecLaw.pack τ).1 V X Y i

/-- `ultConst_carryRecLaw_derivable` with the generator named. -/
@[blueprint "uni:ultconst-carryreclaw-realized"
  (statement := /-- The statement `ultConst\_carryRecLaw\_derivable` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultConst_carryRecLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X Y : BitSeq V) (i M e : ℕ),
      BitSeq.Bounded X (i + 1) M e → BitSeq.Bounded Y (i + 1) M e →
        (carryRecLaw X Y i).Realized (ultConst_carryRecLaw.gen τ V X Y i) (e + 6)
          (c * ((i + 1) * (M + 1)) ^ c) :=
  (ultConst_carryRecLaw.pack τ).2 hτ

/-- The statement of the library, `ultConst_carryRecLaw_derivable`, from the pack. -/
theorem ultConst_carryRecLaw' :
    type_of% @TC0SubExp.ArithImpl.ultConst_carryRecLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultConst_carryRecLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V X Y i M e h1 h2
  exact (hc X Y i M e h1 h2).derivable

/-- `ultConst_carryRec_derivesEach` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def ultConst_carryRec.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X Y : BitSeq V)
        (n M e i : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → i < n →
          RealizesEach (ρ V X Y i) hyps (e + 6) (c * ((n + 1) * (M + 1)) ^ c)
            (Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i)))} :=
  ⟨_, fun hτ => by
    obtain ⟨c, hc⟩ := ultConst_carryRecLaw_realized hτ
    exact ⟨c, fun hyps X Y n M e i hX hY hi =>
      ((hc X Y i M e (hX.mono hi le_rfl le_rfl) (hY.mono hi le_rfl le_rfl)).apply_nil
        rfl).mono_bounds le_rfl (polyBound_mono hi.le le_rfl)⟩⟩

/-- The generator of `ultConst_carryRec.pack`. -/
def ultConst_carryRec.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X Y : BitSeq V) (i : ℕ) :
    List (Derivation V) :=
  (ultConst_carryRec.pack τ).1 V X Y i

/-- `ultConst_carryRec_derivesEach` with the generator named. -/
@[blueprint "uni:ultconst-carryrec-realized"
  (statement := /-- The statement `ultConst\_carryRec\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultConst_carryRec_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X Y : BitSeq V) (n M e i : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e → i < n →
        RealizesEach (ultConst_carryRec.gen τ V X Y i) hyps (e + 6) (c * ((n + 1) * (M + 1)) ^ c)
          (Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i))) :=
  (ultConst_carryRec.pack τ).2 hτ

/-- The statement of the library, `ultConst_carryRec_derivesEach`, from the pack. -/
theorem ultConst_carryRec' : type_of% @TC0SubExp.ArithImpl.ultConst_carryRec_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultConst_carryRec_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps X Y n M e i h1 h2 h3
  exact (hc hyps X Y n M e i h1 h2 h3).derivesEach

/-- `ultConst_borrowRec_derivesEach` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a
pack with a constant in front. The proof is the proof of the library after renaming. -/
def ultConst_borrowRec.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X Y : BitSeq V)
        (n M e i : ℕ),
        BitSeq.Bounded X n M e → BitSeq.Bounded Y n (M + 1) (e + 1) → i < n →
          RealizesEach (ρ V X Y i) hyps (e + 7) (c * ((n + 1) * (M + 2)) ^ c)
            (Formula.iffSeqs (borrow X Y (i + 1)) (maj3 (neg (X i)) (Y i) (borrow X Y i)))} :=
  ⟨_, fun hτ => by
    obtain ⟨c, hc⟩ := ultConst_carryRec_realizesEach hτ
    exact ⟨c, fun hyps X Y n M e i hX hY hi =>
      hc hyps (bnot X) Y n (M + 1) (e + 1) i (bounded_bnot hX) hY hi⟩⟩

/-- The generator of `ultConst_borrowRec.pack`. -/
def ultConst_borrowRec.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X Y : BitSeq V) (i : ℕ) :
    List (Derivation V) :=
  (ultConst_borrowRec.pack τ).1 V X Y i

/-- `ultConst_borrowRec_derivesEach` with the generator named. -/
@[blueprint "uni:ultconst-borrowrec-realized"
  (statement := /-- The statement `ultConst\_borrowRec\_derivesEach` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultConst_borrowRec_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X Y : BitSeq V) (n M e i : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded Y n (M + 1) (e + 1) → i < n →
        RealizesEach (ultConst_borrowRec.gen τ V X Y i) hyps (e + 7) (c * ((n + 1) * (M + 2)) ^ c)
          (Formula.iffSeqs (borrow X Y (i + 1)) (maj3 (neg (X i)) (Y i) (borrow X Y i))) :=
  (ultConst_borrowRec.pack τ).2 hτ

/-- The statement of the library, `ultConst_borrowRec_derivesEach`, from the pack. -/
theorem ultConst_borrowRec' : type_of% @TC0SubExp.ArithImpl.ultConst_borrowRec_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultConst_borrowRec_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps X Y n M e i h1 h2 h3
  exact (hc hyps X Y n M e i h1 h2 h3).derivesEach

/-- `ultConstMonoLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def ultConstMonoLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (a a' n M e : ℕ),
        a ≤ a' → a' < 2 ^ n → BitSeq.Bounded X n M e →
          (ultConstMonoLaw X a a' n).Realized (ρ V X a a' n) (e + 12) (c * ((n + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ => by
    obtain ⟨cR, hR⟩ := ultConst_borrowRec_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ X a a' n M e haa ha' hX =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $B_i=B_i(X,\underline a)$, $B'_i=B_i(X,\underline{a'})$, and $d_i$ the
      direction of the constants modulo $2^i$. The invariant at position $i$ is the one sequent
      $B_i\Rightarrow B'_i$ if $d_i$, and $B'_i\Rightarrow B_i$ otherwise. The derivation has
      depth $e+8$ (the step law, of depth $2$, at atoms of depth $e+4$). -/
      let H : Set (Sequent V) := {H | H ∈ (ultConstMonoLaw X a a' n).hyps}
      let Inv : ℕ → List (Sequent V) := fun i =>
        [ultConstDirSeq (ultConstMonoDir a a' i) (borrow X (BitSeq.ofNat a) i)
          (borrow X (BitSeq.ofNat a') i)]
      have hline : ∀ i k, i ≤ k → k ≤ n →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 12) _ (Inv i) := fun i k hik hk =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) hik
          (fun P hP => (ultConstMonoInv_bdd hX a a' _ (hik.trans hk) P hP).1)
          (fun P hP => (ultConstMonoInv_bdd hX a a' _ (hik.trans hk) P hP).2)).mono_depth
      /-- Base: $B_0$ is the empty disjunction and $d_0=1$; weakening. -/
      have h0 : RealizesEach _ H (e + 12) _ (Inv 0) :=
        RealizesEach.single ((borrow_zero_realizes X (BitSeq.ofNat a) (by omega)).weaken_le
          (Γ' := [borrow X (BitSeq.ofNat a) 0]) (Δ' := [borrow X (BitSeq.ofNat a') 0])
          (L := 2 * carrySize n (M + 1) + 1) (List.Subset.refl _) (List.nil_subset _)
          ((ultConstMonoInv_bdd hX a a' true (Nat.zero_le n) _ (List.mem_singleton_self _)).1.trans
            (by omega))
          (ultConstMonoInv_bdd hX a a' true (Nat.zero_le n) _ (List.mem_singleton_self _)).2)
      /-- Step ($i<n$): the step law at the bits $i$ of the constants, the direction $d_i$ and
      $x=X_i$, $b=B_i$, $b'=B'_i$, $c=B_{i+1}$, $c'=B'_{i+1}$; its hypotheses are the two borrow
      recurrences at $i$ and the line of $\mathrm{Inv}_i$; its conclusion is the line of
      $\mathrm{Inv}_{i+1}$ ($d_{i+1}$ is the next direction by definition). -/
      have hstep : ∀ i < n,
          RealizesEach _ (H ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 12) _ (Inv (i + 1)) := fun i hi =>
        (Law.realizes_step_of_abstract (hτ _) _
          (ultConstMonoStepLaw_valid (a.testBit i) (a'.testBit i) (ultConstMonoDir a a' i))
          (k := 4) (ultConstMonoStepLaw_depth _ _ _) _
          (ultConstMonoStepLaw_subst (a.testBit i) (a'.testBit i) (ultConstMonoDir a a' i) (X i)
            (borrow X (BitSeq.ofNat a) i) (borrow X (BitSeq.ofNat a') i)
            (borrow X (BitSeq.ofNat a) (i + 1)) (borrow X (BitSeq.ofNat a') (i + 1)))
          (ultConstMonoStep_atoms hX a a' hi) (by omega)
          (((hR _ X (BitSeq.ofNat a) n M e i hX (ultConst_bounded_ofNat a n M e)
              hi).mono_depth.append
            (hR _ X (BitSeq.ofNat a') n M e i hX (ultConst_bounded_ofNat a' n M e)
              hi).mono_depth).append (hline i i le_rfl hi.le))).mono_bounds le_rfl
          (Nat.mul_le_mul_right _ (ultConstMonoStepConst_ge _ _ _))
      /-- End: $d_n=1$ because $a\le a'<2^n$, so the line of $\mathrm{Inv}_n$ is the
      conclusion. -/
      have hend : RealizesEach _ (H ∪ {P | ∃ j ≤ n, P ∈ Inv j}) (e + 12) _
          [[borrow X (BitSeq.ofNat a) n] ⟹ [borrow X (BitSeq.ofNat a') n]] := (by
        have h := hline n n le_rfl le_rfl
        have e1 : Inv n = [[borrow X (BitSeq.ofNat a) n] ⟹ [borrow X (BitSeq.ofNat a') n]] := by
          change [ultConstDirSeq (ultConstMonoDir a a' n) _ _] = _
          rw [ultConstMonoDir_eq_true haa ha']
          rfl
        rw [e1] at h
        exact h)
      exact RealizesEach.of_invariant Inv n (ℓ := 1) (fun _ _ => le_rfl) h0 hstep hend
    case hf => poly_bdd⟩

/-- The generator of `ultConstMonoLaw.pack`. -/
def ultConstMonoLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (a a' n : ℕ) :
    List (Derivation V) :=
  (ultConstMonoLaw.pack τ).1 V X a a' n

/-- `ultConstMonoLaw_derivable` with the generator named. -/
@[blueprint "uni:ultconstmonolaw-realized"
  (statement := /-- The statement `ultConstMonoLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultConstMonoLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (a a' n M e : ℕ),
      a ≤ a' → a' < 2 ^ n → BitSeq.Bounded X n M e →
        (ultConstMonoLaw X a a' n).Realized (ultConstMonoLaw.gen τ V X a a' n) (e + 12)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (ultConstMonoLaw.pack τ).2 hτ

/-- The statement of the library, `ultConstMonoLaw_derivable`, from the pack. -/
theorem ultConstMonoLaw' : type_of% @TC0SubExp.ArithImpl.ultConstMonoLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultConstMonoLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V X a a' n M e h1 h2 h3
  exact (hc X a a' n M e h1 h2 h3).derivable

/-- `ultAddConstInv_derivesEach` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library, ported. -/
def ultAddConstInv.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V)
        (a k n M e i : ℕ),
        BitSeq.Bounded X n M e → i ≤ n →
          RealizesEach (ρ V X a k i) hyps (e + 16) (c * ((n + 1) * (M + 1)) ^ c)
            (ultAddConstInv (ultAddConstCarry a k i) (borrow X (BitSeq.ofNat a) i)
              (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i)
              (carry X (BitSeq.ofNat k) i))} :=
  ⟨_, fun hτ => by
    obtain ⟨cC, hC⟩ := ultConst_carryRec_realizesEach hτ
    obtain ⟨cB, hB⟩ := ultConst_borrowRec_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ hyps X a k n M e i hX hi =>
      RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $S=X+\underline k$, $\kappa_j=C_j(X,\underline k)$,
      $\beta_j=B_j(X,\underline a)$, $\beta'_j=B_j(S,\underline{a+k})$, $\sigma_j$ the carry
      of the constants. Unrolled induction over $j=0,\dots,i$ (not up to $n$: the generator
      is a function of $i$), with the three sequents of
      $\mathrm{Inv}_{\sigma_j}(\beta_j,\beta'_j,\kappa_j)$ as the invariant at $j$. -/
      let Inv : ℕ → List (Sequent V) := fun j =>
        ultAddConstInv (ultAddConstCarry a k j) (borrow X (BitSeq.ofNat a) j)
          (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j)
          (carry X (BitSeq.ofNat k) j)
      have hS := ultAddConst_bounded_sum hX k
      have hline : ∀ j l, j ≤ l → l ≤ n →
          RealizesEach _ (hyps ∪ {P | ∃ j' ≤ l, P ∈ Inv j'}) (e + 16) _ (Inv j) :=
        fun j l hjl hl =>
        (RealizesEach.inv_line (hyps := hyps) (Inv := Inv) (i := l) (j := j) hjl
          (fun P hP => (ultAddConstInv_bdd _ (ultAddConstInv_atoms hX a k (hjl.trans hl) 0)
            (ultAddConstInv_atoms hX a k (hjl.trans hl) 1)
            (ultAddConstInv_atoms hX a k (hjl.trans hl) 2) P hP).1)
          (fun P hP => (ultAddConstInv_bdd _ (ultAddConstInv_atoms hX a k (hjl.trans hl) 0)
            (ultAddConstInv_atoms hX a k (hjl.trans hl) 1)
            (ultAddConstInv_atoms hX a k (hjl.trans hl) 2) P hP).2)).mono_depth
      /-- Base: the three formulas at position $0$ are empty disjunctions, and
      $\sigma_0=0$. -/
      have h0 : RealizesEach _ hyps (e + 16) _ (Inv 0) :=
        Law.realizes_step_of_abstract (hτ _) _ ultAddConstBaseLaw_valid (k := 3) (by decide) _
          (ultAddConstBaseLaw_subst (borrow X (BitSeq.ofNat a) 0)
            (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) 0)
            (carry X (BitSeq.ofNat k) 0))
          (ultAddConstInv_atoms hX a k (Nat.zero_le n)) (by omega)
          (RealizesEach.cons (borrow_zero_realizes X (BitSeq.ofNat a) (by omega)) <|
            RealizesEach.cons (borrow_zero_realizes (uadd X (BitSeq.ofNat k))
              (BitSeq.ofNat (a + k)) (by omega)) <|
            RealizesEach.single (carry_zero_realizes X (BitSeq.ofNat k)).mono_depth)
      /-- Step ($j<n$): the clauses of the sum bit, then the step law at the bits $j$ of $a$,
      $k$ and the carry $\sigma_j$. -/
      have hstep : ∀ j < n,
          RealizesEach _ (hyps ∪ {P | ∃ j' ≤ j, P ∈ Inv j'}) (e + 16) _ (Inv (j + 1)) :=
        fun j hj => by
          have hβ' := hB (hyps ∪ {P | ∃ j' ≤ j, P ∈ Inv j'}) (uadd X (BitSeq.ofNat k))
            (BitSeq.ofNat (a + k)) n _ _ j hS (ultConst_bounded_ofNat (a + k) n _ _) hj
          rw [ultConst_ofNat_eq (a + k) j, ultAddConst_testBit_add a k j] at hβ'
          have hsum := (Law.realizes_step_of_abstract (hτ _)
            (hyps := hyps ∪ {P | ∃ j' ≤ j, P ∈ Inv j'})
            (D := e + 16) _ (ultAddConstSumLaw_valid (k.testBit j)) (k := 7)
            (ultAddConstSumLaw_depth _) _
            (ultAddConstSumLaw_subst (k.testBit j) (X j) (carry X (BitSeq.ofNat k) j))
            (ultAddConstSum_atoms hX k hj) (by omega) RealizesEach.nil).mono_bounds le_rfl
            (Nat.mul_le_mul_right _ (ultAddConstSumConst_ge _))
          exact (Law.realizes_step_of_abstract (hτ _) _
            (ultAddConstStepLaw_valid (a.testBit j) (k.testBit j) (ultAddConstCarry a k j))
            (k := 4) (ultAddConstStepLaw_depth _ _ _) _
            (ultAddConstStepLaw_subst (a.testBit j) (k.testBit j) (ultAddConstCarry a k j)
              (X j) (uadd X (BitSeq.ofNat k) j) (carry X (BitSeq.ofNat k) j)
              (carry X (BitSeq.ofNat k) (j + 1)) (borrow X (BitSeq.ofNat a) j)
              (borrow X (BitSeq.ofNat a) (j + 1))
              (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j)
              (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) (j + 1)))
            (ultAddConstStep_atoms hX a k hj) (by omega)
            (((((hC _ X (BitSeq.ofNat k) n (M + 1) (e + 1) j hX.mono_bdd
                (ultConst_bounded_ofNat k n M e) hj).mono_depth.append
              (hB _ X (BitSeq.ofNat a) n M e j hX (ultConst_bounded_ofNat a n M e)
                hj).mono_depth).append hβ'.mono_depth).append hsum).append
              (hline j j le_rfl hj.le))).mono_bounds le_rfl
            (Nat.mul_le_mul_right _ (ultAddConstStepConst_ge _ _ _))
      /-- Assembly: the unrolled induction over $j=0,\dots,i$ with three sequents per
      invariant; the conclusion is the list of the lines of $\mathrm{Inv}_i$; the size is
      bounded with $n$ in place of $i$. -/
      have fin := RealizesEach.of_invariant Inv i (ℓ := 3)
        (fun j _ => (length_ultAddConstInv _ _ _ _).le) h0
        (fun j hj => hstep j (lt_of_lt_of_le hj hi)) (hline i i le_rfl hi)
      have fin' := fin.mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) _)
      exact fin'
    case hf => poly_bdd⟩

/-- The generator of `ultAddConstInv.pack`. -/
def ultAddConstInv.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (a k i : ℕ) :
    List (Derivation V) :=
  (ultAddConstInv.pack τ).1 V X a k i

/-- `ultAddConstInv_derivesEach` with the generator named. -/
@[blueprint "uni:ultaddconstinv-realized"
  (statement := /-- The statement `ultAddConstInv\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultAddConstInv_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V)
      (a k n M e i : ℕ),
      BitSeq.Bounded X n M e → i ≤ n →
        RealizesEach (ultAddConstInv.gen τ V X a k i) hyps (e + 16) (c * ((n + 1) * (M + 1)) ^ c)
          (ultAddConstInv (ultAddConstCarry a k i) (borrow X (BitSeq.ofNat a) i)
            (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) i)
            (carry X (BitSeq.ofNat k) i)) :=
  (ultAddConstInv.pack τ).2 hτ

/-- The statement of the library, `ultAddConstInv_derivesEach`, from the pack. -/
theorem ultAddConstInv' : type_of% @TC0SubExp.ArithImpl.ultAddConstInv_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultAddConstInv_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps X a k n M e i h1 h2
  exact (hc hyps X a k n M e i h1 h2).derivesEach

/-- `ultAddConstLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def ultAddConstLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (a k n M e : ℕ),
        a + k < 2 ^ n → BitSeq.Bounded X n M e →
          (ultAddConstLaw X a k n).Realized (ρ V X a k n) (e + 18) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨cI, hI⟩ := ultAddConstInv_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ X a k n M e hak hX =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- The invariant at the horizon $n$, where the constants have no carry
      ($a+k<2^n$), and the hypothesis $C_n(X,\underline k)\Rightarrow$ of the law: the end law
      gives $B_n(X+\underline k,\underline{a+k})\Leftrightarrow B_n(X,\underline a)$. Depth
      $e+16$. -/
      let H : Set (Sequent V) := {H | H ∈ (ultAddConstLaw X a k n).hyps}
      have hinv := hI H X a k n M e n hX le_rfl
      rw [ultAddConstCarry_eq_false hak] at hinv
      have hκ : Realizes _ H (e + 18) _ ([carry X (BitSeq.ofNat k) n] ⟹ []) :=
        (realizes_zero_of_hyp (List.mem_singleton_self _)
          (size_depth_carry_le hX.mono_bdd (ultConst_bounded_ofNat k n M e) le_rfl)).mono_depth
      have fin := Law.realizes_step_of_abstract (hτ _) (D := e + 18) _ ultAddConstEndLaw_valid
        (k := 3)
        (by decide) _
        (ultAddConstEndLaw_subst (borrow X (BitSeq.ofNat a) n)
          (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) n)
          (carry X (BitSeq.ofNat k) n))
        (ultAddConstInv_atoms hX a k le_rfl) (by omega)
        (hinv.mono_depth.append (RealizesEach.single hκ))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `ultAddConstLaw.pack`. -/
def ultAddConstLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (a k n : ℕ) :
    List (Derivation V) :=
  (ultAddConstLaw.pack τ).1 V X a k n

/-- `ultAddConstLaw_derivable` with the generator named. -/
@[blueprint "uni:ultaddconstlaw-realized"
  (statement := /-- The statement `ultAddConstLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultAddConstLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (a k n M e : ℕ),
      a + k < 2 ^ n → BitSeq.Bounded X n M e →
        (ultAddConstLaw X a k n).Realized (ultAddConstLaw.gen τ V X a k n) (e + 18)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (ultAddConstLaw.pack τ).2 hτ

/-- The statement of the library, `ultAddConstLaw_derivable`, from the pack. -/
theorem ultAddConstLaw' : type_of% @TC0SubExp.ArithImpl.ultAddConstLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultAddConstLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V X a k n M e h1 h2
  exact (hc X a k n M e h1 h2).derivable

/-- `usubAddConst_derivesEach` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def usubAddConst.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V)
        (a k n M e : ℕ),
        BitSeq.Bounded X n M e →
          RealizesEach (ρ V X a k n) hyps (e + 19) (c * ((n + 1) * (M + 1)) ^ c)
            (BitSeq.eqSeqs (usub (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)))
              (usub X (BitSeq.ofNat a)) n)} :=
  ⟨_, fun hτ => by
    obtain ⟨cI, hI⟩ := ultAddConstInv_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ hyps X a k n M e hX =>
      RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      /-- At a position $j<n$: the clauses of the sum bit $(X+\underline k)_j$, the invariant
      at $j$, and the law of the bits of the two differences (depth $5$ at atoms of depth
      $e+12$). -/
      have fin := RealizesEach.eqSeqs
        (X := usub (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)))
        (Y := usub X (BitSeq.ofNat a)) (hyps := hyps) (d := e + 19) (n := n) fun j hj => by
          have hsum := (Law.realizes_step_of_abstract (hτ _) (hyps := hyps) (D := e + 19) _
            (ultAddConstSumLaw_valid (k.testBit j)) (k := 7) (ultAddConstSumLaw_depth _) _
            (ultAddConstSumLaw_subst (k.testBit j) (X j) (carry X (BitSeq.ofNat k) j))
            (ultAddConstSum_atoms hX k hj) (by omega) RealizesEach.nil).mono_bounds le_rfl
            (Nat.mul_le_mul_right _ (ultAddConstSumConst_ge _))
          have key := (Law.realizes_step_of_abstract (hτ _) (hyps := hyps) (D := e + 19) _
            (ultAddConstDiffLaw_valid (a.testBit j) (k.testBit j) (ultAddConstCarry a k j))
            (k := 7) (ultAddConstDiffLaw_depth _ _ _) _
            (ultAddConstDiffLaw_subst (a.testBit j) (k.testBit j) (ultAddConstCarry a k j)
              (X j) (uadd X (BitSeq.ofNat k) j) (carry X (BitSeq.ofNat k) j)
              (borrow X (BitSeq.ofNat a) j)
              (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j))
            (ultAddConstDiff_atoms hX a k hj) (by omega)
            (hsum.append (hI hyps X a k n M e j hX hj.le).mono_depth)).mono_bounds le_rfl
            (Nat.mul_le_mul_right _ (ultAddConstDiffConst_ge _ _ _))
          have e1 : (ultAddConstDiffLaw (a.testBit j) (k.testBit j) (ultAddConstCarry a k j)
              (X j) (uadd X (BitSeq.ofNat k) j) (carry X (BitSeq.ofNat k) j)
              (borrow X (BitSeq.ofNat a) j)
              (borrow (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j)).concl =
              Formula.iffSeqs (usub (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)) j)
                (usub X (BitSeq.ofNat a) j) := by
            change Formula.iffSeqs (xor3 _ (ultConstBit (xor (xor (a.testBit j) (k.testBit j))
              (ultAddConstCarry a k j))) _) _ = _
            rw [← ultAddConst_testBit_add a k j]
            rfl
          rw [e1] at key
          exact key
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `usubAddConst.pack`. -/
def usubAddConst.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (a k n : ℕ) :
    List (Derivation V) :=
  (usubAddConst.pack τ).1 V X a k n

/-- `usubAddConst_derivesEach` with the generator named. -/
@[blueprint "uni:usubaddconst-realized"
  (statement := /-- The statement `usubAddConst\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usubAddConst_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V) (a k n M e : ℕ),
      BitSeq.Bounded X n M e →
        RealizesEach (usubAddConst.gen τ V X a k n) hyps (e + 19) (c * ((n + 1) * (M + 1)) ^ c)
          (BitSeq.eqSeqs (usub (uadd X (BitSeq.ofNat k)) (BitSeq.ofNat (a + k)))
            (usub X (BitSeq.ofNat a)) n) :=
  (usubAddConst.pack τ).2 hτ

/-- The statement of the library, `usubAddConst_derivesEach`, from the pack. -/
theorem usubAddConst' : type_of% @TC0SubExp.ArithImpl.usubAddConst_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := usubAddConst_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps X a k n M e h1
  exact (hc hyps X a k n M e h1).derivesEach

/-- `ultConst_borrowZero_derives` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def ultConst_borrowZero.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → Derivation V //
      (∀ q, IsTautGen (τ q)) →
      ∃ c₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V)
        (c W n M e : ℕ),
        BitSeq.Bounded X n M e → W ≤ n → c % 2 ^ W = 0 →
          Realizes (ρ V X c W) hyps (e + 9) (c₀ * ((n + 1) * (M + 1)) ^ c₀)
            ([borrow X (BitSeq.ofNat c) W] ⟹ [])} :=
  ⟨_, fun hτ => by
    obtain ⟨cR, hR⟩ := ultConst_borrowRec_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c₀ hc => ⟨c₀, fun {V} _ hyps X c W n M e hX hW hc0 =>
      Realizes.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      /-- The induction of `ultZeroLaw\_derivable` over the positions $i\le W$, with the step
      law of that proof; the bits $i<W$ of the constant are the formula $\bot$. Depth $e+9$. -/
      let Inv : ℕ → List (Sequent V) := fun i => [[borrow X (BitSeq.ofNat c) i] ⟹ []]
      have hX₁ : BitSeq.Bounded X n (M + 1) (e + 1) := hX.mono_bdd
      have hc₁ := ultConst_bounded_ofNat (V := V) c n M e
      have hline : ∀ i l, i ≤ l → l ≤ W →
          RealizesEach _ (hyps ∪ {P | ∃ j ≤ l, P ∈ Inv j}) (e + 9) _ (Inv i) := fun i l hil hl =>
        (RealizesEach.inv_line (hyps := hyps) (Inv := Inv) (i := l) (j := i) hil
          (fun P hP => (ultZeroInv_bdd hX₁ hc₁ (hil.trans (hl.trans hW)) P hP).1)
          (fun P hP => (ultZeroInv_bdd hX₁ hc₁ (hil.trans (hl.trans hW)) P hP).2)).mono_depth
      have h0 : RealizesEach _ hyps (e + 9) _ (Inv 0) :=
        RealizesEach.single (borrow_zero_realizes X (BitSeq.ofNat c) (by omega))
      have hstep : ∀ i < W,
          RealizesEach _ (hyps ∪ {P | ∃ j ≤ i, P ∈ Inv j}) (e + 9) _ (Inv (i + 1)) := fun i hi =>
        Law.realizes_step_of_abstract (hτ _) _ ultZeroStepLaw_valid (k := 4) (by decide) _
          (ultZeroStepLaw_subst (X i) ((BitSeq.ofNat c : BitSeq V) i)
            (borrow X (BitSeq.ofNat c) i) (borrow X (BitSeq.ofNat c) (i + 1)))
          (ultZeroStep_atoms hX₁ hc₁ (hi.trans_le hW)) (by omega)
          ((hR _ X (BitSeq.ofNat c) n M e i hX hc₁ (hi.trans_le hW)).mono_depth.append
            (RealizesEach.cons
              (tallyVal_ofNat_false_realizes (ultConst_testBit_of_mod_eq_zero hc0 hi)).mono_depth
              (hline i i le_rfl hi.le)))
      have fin := ((RealizesEach.of_invariant Inv W (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
        (hline W W le_rfl le_rfl)).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW) _) _)).head
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `ultConst_borrowZero.pack`. -/
def ultConst_borrowZero.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (c W : ℕ) :
    Derivation V :=
  (ultConst_borrowZero.pack τ).1 V X c W

/-- `ultConst_borrowZero_derives` with the generator named. -/
@[blueprint "uni:ultconst-borrowzero-realized"
  (statement := /-- The statement `ultConst\_borrowZero\_derives` of the library with its
    derivations named: the generator of this pack, a function of the data of the statement and not
    of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultConst_borrowZero_realizes {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V)
      (c W n M e : ℕ),
      BitSeq.Bounded X n M e → W ≤ n → c % 2 ^ W = 0 →
        Realizes (ultConst_borrowZero.gen τ V X c W) hyps (e + 9) (c₀ * ((n + 1) * (M + 1)) ^ c₀)
          ([borrow X (BitSeq.ofNat c) W] ⟹ []) :=
  (ultConst_borrowZero.pack τ).2 hτ

/-- The statement of the library, `ultConst_borrowZero_derives`, from the pack. -/
theorem ultConst_borrowZero' : type_of% @TC0SubExp.ArithImpl.ultConst_borrowZero_derives.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultConst_borrowZero_realizes hτ
  refine ⟨c, ?_⟩
  intro V hyps X c W n M e h1 h2 h3
  exact (hc hyps X c W n M e h1 h2 h3).derives

/-- `usubConstZero_derivesEach` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def usubConstZero.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V)
        (c n M e : ℕ),
        BitSeq.Bounded X n M e → c % 2 ^ n = 0 →
          RealizesEach (ρ V X c n) hyps (e + 10) (c₀ * ((n + 1) * (M + 1)) ^ c₀)
            (BitSeq.eqSeqs (usub X (BitSeq.ofNat c)) X n)} :=
  ⟨_, fun hτ => by
    obtain ⟨cZ, hZ⟩ := ultConst_borrowZero_realizes hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c₀ hc => ⟨c₀, fun {V} _ hyps X c n M e hX hc0 =>
      RealizesEach.mono_bounds ?core le_rfl (hc n M)⟩
    case core =>
      /-- At a position $j<n$: the bit $j$ of the constant is $\bot$, the borrow into $j$ is
      refuted by the zero law for the prefix, and the law of subtracting zero (depth $4$ at
      atoms of depth $e+4$). -/
      have fin := RealizesEach.eqSeqs (X := usub X (BitSeq.ofNat c)) (Y := X) (hyps := hyps)
        (d := e + 10) (n := n) fun j hj =>
          Law.realizes_step_of_abstract (hτ _) _ usubZeroLaw_valid (k := 6) (by decide) _
            (usubZeroLaw_subst (X j) ((BitSeq.ofNat c : BitSeq V) j)
              (borrow X (BitSeq.ofNat c) j))
            (usubZero_atoms hX c hj) (by omega)
            (RealizesEach.cons
              (tallyVal_ofNat_false_realizes (ultConst_testBit_of_mod_eq_zero hc0 hj)).mono_depth
              (RealizesEach.single ((hZ hyps X c j n M e hX hj.le
                (ultConst_mod_eq_zero_of_le hc0 hj.le)).mono_depth)))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `usubConstZero.pack`. -/
def usubConstZero.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (c n : ℕ) :
    List (Derivation V) :=
  (usubConstZero.pack τ).1 V X c n

/-- `usubConstZero_derivesEach` with the generator named. -/
@[blueprint "uni:usubconstzero-realized"
  (statement := /-- The statement `usubConstZero\_derivesEach` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem usubConstZero_realizesEach {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (hyps : Set (Sequent V)) (X : BitSeq V) (c n M e : ℕ),
      BitSeq.Bounded X n M e → c % 2 ^ n = 0 →
        RealizesEach (usubConstZero.gen τ V X c n) hyps (e + 10) (c₀ * ((n + 1) * (M + 1)) ^ c₀)
          (BitSeq.eqSeqs (usub X (BitSeq.ofNat c)) X n) :=
  (usubConstZero.pack τ).2 hτ

/-- The statement of the library, `usubConstZero_derivesEach`, from the pack. -/
theorem usubConstZero' : type_of% @TC0SubExp.ArithImpl.usubConstZero_derivesEach.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := usubConstZero_realizesEach hτ
  refine ⟨c, ?_⟩
  intro V hyps X c n M e h1 h2
  exact (hc hyps X c n M e h1 h2).derivesEach

/-- `ultConstLowLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def ultConstLowLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (W k n M e : ℕ),
        2 ^ W ≤ k → k < 2 ^ n → BitSeq.Bounded X n M e →
          (ultConstLowLaw X W k n).Realized (ρ V X W k n) (e + 12) (c * ((n + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨cR, hR⟩ := ultConst_borrowRec_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ X W k n M e hWk hkn hX =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $B_i=B_i(X,\underline k)$ and $f_t$ the flag "the constant has a digit $1$
      at one of the positions $W,\dots,W+t-1$". Unrolled induction over $t\le n-W$ (the
      positions $W,\dots,n$); the invariant at $t$ is the sequent $\Rightarrow B_{W+t}$ if
      $f_t$, and nothing otherwise. The derivation has depth $e+8$. -/
      have hWn : W ≤ n := by
        by_contra h
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_le h)
        omega
      let H : Set (Sequent V) := {H | H ∈ (ultConstLowLaw X W k n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t =>
        if ultConstLowFlag k W t then [[] ⟹ [borrow X (BitSeq.ofNat k) (W + t)]] else []
      /-- The hypotheses $X_i\Rightarrow$ ($W\le i<n$) of the law, and the lines of the
      invariants. -/
      have hz : ∀ l, RealizesEach _ (H ∪ {P | ∃ j ≤ l, P ∈ Inv j}) (e + 12) _
          (BitSeq.zeroSeqs X W n) := fun l =>
        (RealizesEach.zeroSeqs_of_hyps (fun _ hP => Or.inl hP) (fun i _ hb => hX i hb)).mono_depth
      have hline : ∀ t l, t ≤ l → l ≤ n - W →
          RealizesEach _ (H ∪ {P | ∃ j ≤ l, P ∈ Inv j}) (e + 12) _ (Inv t) := fun t l htl hl =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := l) (j := t) htl
          (fun P hP => (ultConstLowInv_bdd hX k _ (by omega : W + t ≤ n) P hP).1)
          (fun P hP => (ultConstLowInv_bdd hX k _ (by omega : W + t ≤ n) P hP).2)).mono_depth
      /-- Base: $f_0=0$, nothing to derive. -/
      have h0 : RealizesEach _ H (e + 12) _ (Inv 0) := RealizesEach.nil
      /-- Step ($t<n-W$, position $i=W+t<n$): the step law at the bit $i$ of the constant and
      the flag $f_t$; its hypotheses are the borrow recurrence at $i$, the hypothesis
      $X_i\Rightarrow$ and the line of $\mathrm{Inv}_t$ ($f_{t+1}$ is the disjunction of the
      bit and of $f_t$ by definition). -/
      have hstep : ∀ t < n - W,
          RealizesEach _ (H ∪ {P | ∃ j ≤ t, P ∈ Inv j}) (e + 12) _ (Inv (t + 1)) := fun t ht =>
        (Law.realizes_step_of_abstract (hτ _) _
          (ultConstLowStepLaw_valid (k.testBit (W + t)) (ultConstLowFlag k W t)) (k := 4)
          (ultConstLowStepLaw_depth _ _) _
          (ultConstLowStepLaw_subst (k.testBit (W + t)) (ultConstLowFlag k W t) (X (W + t))
            (borrow X (BitSeq.ofNat k) (W + t)) (borrow X (BitSeq.ofNat k) (W + t + 1)))
          (ultConstLowStep_atoms hX k (by omega : W + t < n)) (by omega)
          (((hR _ X (BitSeq.ofNat k) n M e (W + t) hX (ultConst_bounded_ofNat k n M e)
              (by omega)).mono_depth.append
            (RealizesEach.single ((hz t).zeroSeqs_bit (Nat.le_add_right W t) (by omega)))).append
            (hline t t le_rfl ht.le))).mono_bounds le_rfl
          (Nat.mul_le_mul_right _ (ultConstLowStepConst_ge _ _))
      /-- End: $f_{n-W}=1$ because $2^W\le k<2^n$, so the line of $\mathrm{Inv}_{n-W}$ is the
      conclusion $\Rightarrow B_n$. -/
      have hend : RealizesEach _ (H ∪ {P | ∃ j ≤ n - W, P ∈ Inv j}) (e + 12) _
          [[] ⟹ [borrow X (BitSeq.ofNat k) n]] := (by
        have h := hline (n - W) (n - W) le_rfl le_rfl
        have e1 : Inv (n - W) = [[] ⟹ [borrow X (BitSeq.ofNat k) n]] := by
          change (if ultConstLowFlag k W (n - W) then
            [[] ⟹ [borrow X (BitSeq.ofNat k) (W + (n - W))]] else []) = _
          rw [ultConstLowFlag_eq_true hWk hkn, Nat.add_sub_of_le hWn]
          rfl
        rw [e1] at h
        exact h)
      have fin := (RealizesEach.of_invariant Inv (n - W) (ℓ := 1)
        (fun t _ => by
          change (if ultConstLowFlag k W t then _ else _ : List (Sequent V)).length ≤ 1
          split <;> simp) h0 hstep hend).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le n W)) _)
          _)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `ultConstLowLaw.pack`. -/
def ultConstLowLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (W k n : ℕ) :
    List (Derivation V) :=
  (ultConstLowLaw.pack τ).1 V X W k n

/-- `ultConstLowLaw_derivable` with the generator named. -/
@[blueprint "uni:ultconstlowlaw-realized"
  (statement := /-- The statement `ultConstLowLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultConstLowLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (W k n M e : ℕ),
      2 ^ W ≤ k → k < 2 ^ n → BitSeq.Bounded X n M e →
        (ultConstLowLaw X W k n).Realized (ultConstLowLaw.gen τ V X W k n) (e + 12)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (ultConstLowLaw.pack τ).2 hτ

/-- The statement of the library, `ultConstLowLaw_derivable`, from the pack. -/
theorem ultConstLowLaw' : type_of% @TC0SubExp.ArithImpl.ultConstLowLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultConstLowLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V X W k n M e h1 h2 h3
  exact (hc X W k n M e h1 h2 h3).derivable

/-- `ultConstHighLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library, ported. -/
def ultConstHighLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (W k n M e : ℕ),
        k ≤ 2 ^ W → BitSeq.Bounded X n M e →
          (ultConstHighLaw X W k n).Realized (ρ V X W k n) (e + 12) (c * ((n + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ => by
    obtain ⟨cR, hR⟩ := ultConst_borrowRec_realizesEach hτ
    obtain ⟨cZ, hZ⟩ := ultConst_borrowZero_realizes hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ X W k n M e hk hX =>
      Law.Realized.of_le ?core le_rfl (hc n M)⟩
    case core =>
      /-- Notation: $B_i=B_i(X,\underline k)$. Unrolled induction downwards, over
      $t\le n-1-W$: the invariant at $t$ is the sequent $\Rightarrow B_{n-t}$ (the positions
      $n,\dots,W+1$). The derivation has depth $e+9$. -/
      let H : Set (Sequent V) := {H | H ∈ (ultConstHighLaw X W k n).hyps}
      let Inv : ℕ → List (Sequent V) := fun t => [[] ⟹ [borrow X (BitSeq.ofNat k) (n - t)]]
      /-- One position $i$ with $W\le i<n$: the step law at the bit $i$ of the constant, from
      $\Rightarrow B_{i+1}$ (realized by a given $\pi$) and the borrow recurrence at $i$; if
      the bit is $1$ then $B_i\Rightarrow$ by the zero law for the prefix. -/
      have hS : ∀ (hyps' : Set (Sequent V)) (i : ℕ), W ≤ i → i < n →
          ∀ {s : ℕ} {π : Derivation V},
          Realizes π hyps' (e + 12) s ([] ⟹ [borrow X (BitSeq.ofNat k) (i + 1)]) →
          RealizesEach _ hyps' (e + 12) _
            (ultConstHighStepLaw (k.testBit i) (X i) (borrow X (BitSeq.ofNat k) i)
              (borrow X (BitSeq.ofNat k) (i + 1))).concl :=
        fun hyps' i hWi hin s π hl =>
          (Law.realizes_step_of_abstract (hτ _) _ (ultConstHighStepLaw_valid (k.testBit i))
            (k := 4) (ultConstHighStepLaw_depth _) _
            (ultConstHighStepLaw_subst (k.testBit i) (X i) (borrow X (BitSeq.ofNat k) i)
              (borrow X (BitSeq.ofNat k) (i + 1)))
            (ultConstLowStep_atoms hX k hin) (by omega)
            (((hR hyps' X (BitSeq.ofNat k) n M e i hX (ultConst_bounded_ofNat k n M e)
                hin).mono_depth.append (RealizesEach.single hl)).append
              (RealizesEach.ultConst_ite_of_imp fun hb => RealizesEach.single
                ((hZ hyps' X k i n M e hX hin.le
                  (ultConstHigh_mod_eq_zero hk hWi hb)).mono_depth)))).mono_bounds le_rfl
            (Nat.mul_le_mul_right _ (ultConstHighStepConst_ge _))
      have hline : ∀ t l, t ≤ l →
          RealizesEach _ (H ∪ {P | ∃ j ≤ l, P ∈ Inv j}) (e + 12) _
            [[] ⟹ [borrow X (BitSeq.ofNat k) (n - t)]] := fun t l htl =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := l) (j := t) htl
          (fun P hP => (ultConstLowInv_bdd hX k true (Nat.sub_le n t) P hP).1)
          (fun P hP => (ultConstLowInv_bdd hX k true (Nat.sub_le n t) P hP).2)).mono_depth
      /-- Base: $\Rightarrow B_n$ is the hypothesis of the law. -/
      have h0 : RealizesEach _ H (e + 12) _ (Inv 0) :=
        RealizesEach.single (Realizes.hyp_le (List.mem_singleton_self _)
          ((ultConstLowInv_bdd hX k true (le_refl n) _ (List.mem_singleton_self _)).1.trans
            (by omega))
          (ultConstLowInv_bdd hX k true (le_refl n) _ (List.mem_singleton_self _)).2)
      /-- Step ($t<n-1-W$): the position $i=n-(t+1)>W$, where the bit of the constant is $0$
      ($k\le2^W<2^i$). -/
      have hstep : ∀ t < n - 1 - W,
          RealizesEach _ (H ∪ {P | ∃ j ≤ t, P ∈ Inv j}) (e + 12) _ (Inv (t + 1)) :=
        fun t ht => by
          have hl := (hline t t le_rfl).head
          have e1 : n - t = n - (t + 1) + 1 := by omega
          rw [e1] at hl
          have hb : k.testBit (n - (t + 1)) = false :=
            Nat.testBit_eq_false_of_lt (lt_of_le_of_lt hk
              (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
          exact RealizesEach.ultConst_of_ite_false hb
            (hS _ (n - (t + 1)) (by omega) (by omega) hl).tail
      /-- Conclusions: for $W\le i<n$ the sequent $X_i\Rightarrow$, from the line
      $\Rightarrow B_{i+1}$ of $\mathrm{Inv}_{n-1-i}$. -/
      have hQ : RealizesEach _ (H ∪ {P | ∃ j ≤ n - 1 - W, P ∈ Inv j}) (e + 12) _
          (BitSeq.zeroSeqs X W n) :=
        RealizesEach.zeroSeqs fun i hWi hin => by
          have hl := (hline (n - 1 - i) (n - 1 - W) (by omega)).head
          have e1 : n - (n - 1 - i) = i + 1 := by omega
          rw [e1] at hl
          exact (hS _ i hWi hin hl).head
      have fin := (RealizesEach.of_invariant Inv (n - 1 - W) (ℓ := 1) (fun _ _ => le_rfl) h0
        hstep hQ).mono_bounds le_rfl
        (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (show n - 1 - W ≤ n by omega)) _) _)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `ultConstHighLaw.pack`. -/
def ultConstHighLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (X : BitSeq V) (W k n : ℕ) :
    List (Derivation V) :=
  (ultConstHighLaw.pack τ).1 V X W k n

/-- `ultConstHighLaw_derivable` with the generator named. -/
@[blueprint "uni:ultconsthighlaw-realized"
  (statement := /-- The statement `ultConstHighLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem ultConstHighLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (X : BitSeq V) (W k n M e : ℕ),
      k ≤ 2 ^ W → BitSeq.Bounded X n M e →
        (ultConstHighLaw X W k n).Realized (ultConstHighLaw.gen τ V X W k n) (e + 12)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  (ultConstHighLaw.pack τ).2 hτ

/-- The statement of the library, `ultConstHighLaw_derivable`, from the pack. -/
theorem ultConstHighLaw' : type_of% @TC0SubExp.ArithImpl.ultConstHighLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := ultConstHighLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V X W k n M e h1 h2
  exact (hc X W k n M e h1 h2).derivable

/-- `_root_.TC0SubExp.PTK.Derives.rank_left` (`ArithImpl/ModLawsOrder.lean`) with the derivations
named: a pack without a constant. The proof is the proof of the library after renaming. -/
def _root_.TC0SubExp.PTK.rank_left.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {Q n i N : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_h : Realizes π₁ hyps d t ([] ⟹ [rankIs Q n X i]))
        (_hN : (rankIs Q n X i).size ≤ N),
          Realizes (ρ V X Q n i π₁) hyps d (4 * (t + 6 * N)) ([] ⟹ [geC X (i * Q) n])} :=
  ⟨_, by
    intro V hyps d t X Q n i N π₁ _ h hN
    have hd : (rankIs Q n X i).depth ≤ d := by
      have hd := h.depth_le
      simp only [Sequent.depth_mk, depthList_cons, depthList_nil] at hd
      omega
    exact h.ultConst_mp (Realizes.and_elim_le
      (As := [geC X (i * Q) n, neg (geC X ((i + 1) * Q) n)]) (N := N) (by simp) hd hN)⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_left.pack`. -/
def _root_.TC0SubExp.PTK.rank_left.gen (V : Type u) [DecidableEq V] (X : BitSeq V) (Q n i : ℕ)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_left.pack).1 V X Q n i π₁

/-- `_root_.TC0SubExp.PTK.Derives.rank_left` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-left-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_left` of the library with
    its derivations named: the generator of this pack, a function of the data of the statement and
    not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_left :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {Q n i N : ℕ}
      {π₁ : Derivation V} [DecidableEq V] (_h : Realizes π₁ hyps d t ([] ⟹ [rankIs Q n X i]))
      (_hN : (rankIs Q n X i).size ≤ N),
        Realizes (_root_.TC0SubExp.PTK.rank_left.gen V X Q n i π₁) hyps d (4 * (t + 6 * N))
          ([] ⟹ [geC X (i * Q) n]) :=
  (_root_.TC0SubExp.PTK.rank_left.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_left`, from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_left' : type_of% @TC0SubExp.PTK.Derives.rank_left.{u} := by
  classical
  intro V hyps d t X Q n i N h hN
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_left) h' hN).derives

/-- `_root_.TC0SubExp.PTK.Derives.rank_right` (`ArithImpl/ModLawsOrder.lean`) with the derivations
named: a pack without a constant. The proof is the proof of the library after renaming. -/
def _root_.TC0SubExp.PTK.rank_right.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {Q n i N : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_h : Realizes π₁ hyps d t ([] ⟹ [rankIs Q n X i]))
        (_hN : (rankIs Q n X i).size ≤ N),
          Realizes (ρ V X Q n i π₁) hyps d (4 * (4 * (t + 6 * N) + (4 * N + 4)))
            ([geC X ((i + 1) * Q) n] ⟹ [])} :=
  ⟨_, by
    intro V hyps d t X Q n i N π₁ _ h hN
    have hd : (rankIs Q n X i).depth ≤ d := by
      have hd := h.depth_le
      simp only [Sequent.depth_mk, depthList_cons, depthList_nil] at hd
      omega
    have hs : (geC X ((i + 1) * Q) n).size ≤ N := by
      have := hN
      simp only [rankIs, size_thr, size_neg, sizeList_cons, sizeList_nil] at this
      omega
    exact (h.ultConst_mp (Realizes.and_elim_le
      (As := [geC X (i * Q) n, neg (geC X ((i + 1) * Q) n)]) (N := N) (by simp) hd
      hN)).ultConst_of_negR hs⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_right.pack`. -/
def _root_.TC0SubExp.PTK.rank_right.gen (V : Type u) [DecidableEq V] (X : BitSeq V) (Q n i : ℕ)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_right.pack).1 V X Q n i π₁

/-- `_root_.TC0SubExp.PTK.Derives.rank_right` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-right-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_right` of the library with
    its derivations named: the generator of this pack, a function of the data of the statement and
    not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_right :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {Q n i N : ℕ}
      {π₁ : Derivation V} [DecidableEq V] (_h : Realizes π₁ hyps d t ([] ⟹ [rankIs Q n X i]))
      (_hN : (rankIs Q n X i).size ≤ N),
        Realizes (_root_.TC0SubExp.PTK.rank_right.gen V X Q n i π₁) hyps d
          (4 * (4 * (t + 6 * N) + (4 * N + 4))) ([geC X ((i + 1) * Q) n] ⟹ []) :=
  (_root_.TC0SubExp.PTK.rank_right.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_right`, from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_right' : type_of% @TC0SubExp.PTK.Derives.rank_right.{u} := by
  classical
  intro V hyps d t X Q n i N h hN
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_right) h' hN).derives

/-- `_root_.TC0SubExp.PTK.Derives.rank_intro` (`ArithImpl/ModLawsOrder.lean`) with the derivations
named: a pack without a constant. The proof is the proof of the library, ported. -/
def _root_.TC0SubExp.PTK.rank_intro.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → Derivation V → Derivation V →
         Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {X : BitSeq V} {Q n i N : ℕ}
        {π₁ π₂ : Derivation V} [DecidableEq V] (_h₁ : Realizes π₁ hyps d s ([] ⟹ [geC X (i * Q) n]))
        (_h₂ : Realizes π₂ hyps d t ([geC X ((i + 1) * Q) n] ⟹ []))
        (_hN : (rankIs Q n X i).size ≤ N)
        (_hd : (rankIs Q n X i).depth ≤ d),
          Realizes (ρ V X Q n i π₁ π₂) hyps d (2 * (s + t + N + 2) + (N + 1))
            ([] ⟹ [rankIs Q n X i])} :=
  ⟨fun V _ X Q n i π₁ π₂ =>
    [true, false].flatMap (fun b =>
      if b then π₁ else PTK.ultConst_negR.gen V (geC X ((i + 1) * Q) n) π₂) ++
      [[] ⟹ [rankIs Q n X i]], by
    intro V hyps d s t X Q n i N π₁ π₂ _ h₁ h₂ hN hd
    have hs : (geC X ((i + 1) * Q) n).size ≤ N := by
      have := hN
      simp only [rankIs, size_thr, size_neg, sizeList_cons, sizeList_nil] at this
      omega
    have hd' : (geC X ((i + 1) * Q) n).depth + 1 ≤ d := by
      have := hd
      simp only [rankIs, depth_thr, depth_neg, depthList_cons, depthList_nil] at this
      omega
    /-- Conjunction right over the two conjuncts, indexed by a Boolean. -/
    exact Realizes.andR_uniform [true, false]
      (g := fun b => if b then geC X (i * Q) n else neg (geC X ((i + 1) * Q) n))
      (σ := fun b => if b then π₁ else PTK.ultConst_negR.gen V (geC X ((i + 1) * Q) n) π₂)
      (Γ := []) (Δ := []) (m := 2) (N := N + 1) (t := s + t + N + 2)
      (fun b _ => by
        cases b
        · exact (h₂.ultConst_negR hs hd').mono_bounds le_rfl (by omega)
        · exact h₁.mono_bounds le_rfl (by omega))
      (by simp)
      (by
        change ([] ⟹ [rankIs Q n X i]).depth ≤ d
        seq_arith)
      (by
        change ([] ⟹ [rankIs Q n X i]).size ≤ N + 1
        seq_arith)⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_intro.pack`. -/
def _root_.TC0SubExp.PTK.rank_intro.gen (V : Type u) [DecidableEq V] (X : BitSeq V) (Q n i : ℕ)
    (π₁ π₂ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_intro.pack).1 V X Q n i π₁ π₂

/-- `_root_.TC0SubExp.PTK.Derives.rank_intro` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-intro-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_intro` of the library with
    its derivations named: the generator of this pack, a function of the data of the statement and
    not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_intro :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {X : BitSeq V} {Q n i N : ℕ}
      {π₁ π₂ : Derivation V} [DecidableEq V] (_h₁ : Realizes π₁ hyps d s ([] ⟹ [geC X (i * Q) n]))
      (_h₂ : Realizes π₂ hyps d t ([geC X ((i + 1) * Q) n] ⟹ [])) (_hN : (rankIs Q n X i).size ≤ N)
      (_hd : (rankIs Q n X i).depth ≤ d),
        Realizes (_root_.TC0SubExp.PTK.rank_intro.gen V X Q n i π₁ π₂) hyps d
          (2 * (s + t + N + 2) + (N + 1)) ([] ⟹ [rankIs Q n X i]) :=
  (_root_.TC0SubExp.PTK.rank_intro.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_intro`, from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_intro' : type_of% @TC0SubExp.PTK.Derives.rank_intro.{u} := by
  classical
  intro V hyps d s t X Q n i N h₁ h₂ hN hd
  obtain ⟨_, h₁'⟩ := h₁.exists_realizes
  obtain ⟨_, h₂'⟩ := h₂.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_intro) h₁' h₂' hN hd).derives

/-- `_root_.TC0SubExp.PTK.Derives.rank_geC_of_not_ult` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.rank_geC_of_not_ult.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c n N : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_hc : c < 2 ^ n)
        (_h : Realizes π₁ hyps d t ([ult X (BitSeq.ofNat c) n] ⟹ []))
        (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N)
        (_hd : (ult X (BitSeq.ofNat c) n).depth + 1 ≤ d),
          Realizes (ρ V X c n π₁) hyps d (t + (N + 2)) ([] ⟹ [geC X c n])} :=
  ⟨_, by
    intro V hyps d t X c n N π₁ _ hc h hN hd
    rw [rank_geC_of_lt hc]
    exact h.ultConst_negR hN hd⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_geC_of_not_ult.pack`. -/
def _root_.TC0SubExp.PTK.rank_geC_of_not_ult.gen (V : Type u) [DecidableEq V] (X : BitSeq V)
    (c n : ℕ) (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_geC_of_not_ult.pack).1 V X c n π₁

/-- `_root_.TC0SubExp.PTK.Derives.rank_geC_of_not_ult` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-gec-of-not-ult-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_geC\_of\_not\_ult` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_geC_of_not_ult :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c n N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_hc : c < 2 ^ n)
      (_h : Realizes π₁ hyps d t ([ult X (BitSeq.ofNat c) n] ⟹ []))
      (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N) (_hd : (ult X (BitSeq.ofNat c) n).depth + 1 ≤ d),
        Realizes (_root_.TC0SubExp.PTK.rank_geC_of_not_ult.gen V X c n π₁) hyps d (t + (N + 2))
          ([] ⟹ [geC X c n]) :=
  (_root_.TC0SubExp.PTK.rank_geC_of_not_ult.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_geC_of_not_ult`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_geC_of_not_ult' :
    type_of% @TC0SubExp.PTK.Derives.rank_geC_of_not_ult.{u} := by
  classical
  intro V hyps d t X c n N hc h hN hd
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_geC_of_not_ult) hc h' hN hd).derives

/-- `_root_.TC0SubExp.PTK.Derives.rank_not_geC_of_ult` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.rank_not_geC_of_ult.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c n N : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_hc : c < 2 ^ n)
        (_h : Realizes π₁ hyps d t ([] ⟹ [ult X (BitSeq.ofNat c) n]))
        (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N)
        (_hd : (ult X (BitSeq.ofNat c) n).depth + 1 ≤ d),
          Realizes (ρ V X c n π₁) hyps d (t + (N + 2)) ([geC X c n] ⟹ [])} :=
  ⟨_, by
    intro V hyps d t X c n N π₁ _ hc h hN hd
    rw [rank_geC_of_lt hc]
    exact h.ultConst_negL hN hd⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_not_geC_of_ult.pack`. -/
def _root_.TC0SubExp.PTK.rank_not_geC_of_ult.gen (V : Type u) [DecidableEq V] (X : BitSeq V)
    (c n : ℕ) (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_not_geC_of_ult.pack).1 V X c n π₁

/-- `_root_.TC0SubExp.PTK.Derives.rank_not_geC_of_ult` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-not-gec-of-ult-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_not\_geC\_of\_ult` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_not_geC_of_ult :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c n N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_hc : c < 2 ^ n)
      (_h : Realizes π₁ hyps d t ([] ⟹ [ult X (BitSeq.ofNat c) n]))
      (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N) (_hd : (ult X (BitSeq.ofNat c) n).depth + 1 ≤ d),
        Realizes (_root_.TC0SubExp.PTK.rank_not_geC_of_ult.gen V X c n π₁) hyps d (t + (N + 2))
          ([geC X c n] ⟹ []) :=
  (_root_.TC0SubExp.PTK.rank_not_geC_of_ult.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_not_geC_of_ult`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_not_geC_of_ult' :
    type_of% @TC0SubExp.PTK.Derives.rank_not_geC_of_ult.{u} := by
  classical
  intro V hyps d t X c n N hc h hN hd
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_not_geC_of_ult) hc h' hN hd).derives

/-- `_root_.TC0SubExp.PTK.Derives.rank_not_ult_of_geC` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.rank_not_ult_of_geC.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c n N : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_hc : c < 2 ^ n)
        (_h : Realizes π₁ hyps d t ([] ⟹ [geC X c n])) (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N),
          Realizes (ρ V X c n π₁) hyps d (4 * (t + (4 * N + 4))) ([ult X (BitSeq.ofNat c) n] ⟹ [])
    } :=
  ⟨_, by
    intro V hyps d t X c n N π₁ _ hc h hN
    rw [rank_geC_of_lt hc] at h
    exact h.ultConst_of_negR hN⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_not_ult_of_geC.pack`. -/
def _root_.TC0SubExp.PTK.rank_not_ult_of_geC.gen (V : Type u) [DecidableEq V] (X : BitSeq V)
    (c n : ℕ) (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_not_ult_of_geC.pack).1 V X c n π₁

/-- `_root_.TC0SubExp.PTK.Derives.rank_not_ult_of_geC` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-not-ult-of-gec-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_not\_ult\_of\_geC` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_not_ult_of_geC :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c n N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_hc : c < 2 ^ n) (_h : Realizes π₁ hyps d t ([] ⟹ [geC X c n]))
      (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N),
        Realizes (_root_.TC0SubExp.PTK.rank_not_ult_of_geC.gen V X c n π₁) hyps d
          (4 * (t + (4 * N + 4))) ([ult X (BitSeq.ofNat c) n] ⟹ []) :=
  (_root_.TC0SubExp.PTK.rank_not_ult_of_geC.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_not_ult_of_geC`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_not_ult_of_geC' :
    type_of% @TC0SubExp.PTK.Derives.rank_not_ult_of_geC.{u} := by
  classical
  intro V hyps d t X c n N hc h hN
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_not_ult_of_geC) hc h' hN).derives

/-- `_root_.TC0SubExp.PTK.Derives.rank_ult_of_not_geC` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.rank_ult_of_not_geC.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c n N : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_hc : c < 2 ^ n)
        (_h : Realizes π₁ hyps d t ([geC X c n] ⟹ [])) (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N),
          Realizes (ρ V X c n π₁) hyps d (4 * (4 * N + 4 + t)) ([] ⟹ [ult X (BitSeq.ofNat c) n])} :=
  ⟨_, by
    intro V hyps d t X c n N π₁ _ hc h hN
    rw [rank_geC_of_lt hc] at h
    exact h.ultConst_of_negL hN⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_ult_of_not_geC.pack`. -/
def _root_.TC0SubExp.PTK.rank_ult_of_not_geC.gen (V : Type u) [DecidableEq V] (X : BitSeq V)
    (c n : ℕ) (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_ult_of_not_geC.pack).1 V X c n π₁

/-- `_root_.TC0SubExp.PTK.Derives.rank_ult_of_not_geC` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-ult-of-not-gec-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_ult\_of\_not\_geC` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_ult_of_not_geC :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c n N : ℕ} {π₁ : Derivation V}
      [DecidableEq V] (_hc : c < 2 ^ n) (_h : Realizes π₁ hyps d t ([geC X c n] ⟹ []))
      (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N),
        Realizes (_root_.TC0SubExp.PTK.rank_ult_of_not_geC.gen V X c n π₁) hyps d
          (4 * (4 * N + 4 + t)) ([] ⟹ [ult X (BitSeq.ofNat c) n]) :=
  (_root_.TC0SubExp.PTK.rank_ult_of_not_geC.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_ult_of_not_geC`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_ult_of_not_geC' :
    type_of% @TC0SubExp.PTK.Derives.rank_ult_of_not_geC.{u} := by
  classical
  intro V hyps d t X c n N hc h hN
  obtain ⟨_, h'⟩ := h.exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_ult_of_not_geC) hc h' hN).derives

/-- `_root_.TC0SubExp.PTK.Derives.rank_not_geC_of_le` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
-/
def _root_.TC0SubExp.PTK.rank_not_geC_of_le.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {X : BitSeq V} {c n : ℕ} [DecidableEq V]
        (_hc : 2 ^ n ≤ c),
          Realizes (ρ V X c n) hyps 1 2 ([geC X c n] ⟹ [])} :=
  ⟨_, by
    intro V hyps X c n _ hc
    rw [rank_geC_of_le hc]
    exact Realizes.bot_nil⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_not_geC_of_le.pack`. -/
def _root_.TC0SubExp.PTK.rank_not_geC_of_le.gen (V : Type u) [DecidableEq V] (X : BitSeq V)
    (c n : ℕ) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_not_geC_of_le.pack).1 V X c n

/-- `_root_.TC0SubExp.PTK.Derives.rank_not_geC_of_le` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-not-gec-of-le-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_not\_geC\_of\_le` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_not_geC_of_le :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {X : BitSeq V} {c n : ℕ} [DecidableEq V]
      (_hc : 2 ^ n ≤ c),
        Realizes (_root_.TC0SubExp.PTK.rank_not_geC_of_le.gen V X c n)
          hyps 1 2 ([geC X c n] ⟹ []) :=
  (_root_.TC0SubExp.PTK.rank_not_geC_of_le.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_not_geC_of_le`,
from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_not_geC_of_le' :
    type_of% @TC0SubExp.PTK.Derives.rank_not_geC_of_le.{u} := by
  classical
  intro V hyps X c n hc
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_not_geC_of_le) hc).derives

/-- A realizer chosen by a decidable proposition (a helper of the case distinctions on a
constant of this file): if `π₁` realizes `S` when `p` holds and `π₂` when it does not, the
`if` realizes `S`. -/
theorem realizes_ite_rank {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {S : Sequent V}
    {p : Prop} [Decidable p] {π₁ π₂ : Derivation V} (h₁ : p → Realizes π₁ hyps d s S)
    (h₂ : ¬p → Realizes π₂ hyps d s S) : Realizes (if p then π₁ else π₂) hyps d s S := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact h₁ hp
  · simp only [hp, ↓reduceIte]
    exact h₂ hp

/-- `_root_.TC0SubExp.PTK.Derives.rank_geC_anti` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library, ported. -/
def _root_.TC0SubExp.PTK.rank_geC_anti.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → ℕ → Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c c' n N : ℕ}
        {π₁ : Derivation V} [DecidableEq V] (_hcc' : c ≤ c')
        (_h : c' < 2 ^ n → Realizes π₁ hyps d t
          ([ult X (BitSeq.ofNat c) n] ⟹ [ult X (BitSeq.ofNat c') n]))
        (_hN : ∀ a, (ult X (BitSeq.ofNat a) n).size ≤ N ∧ (ult X (BitSeq.ofNat a) n).depth + 1 ≤ d)
        (_hd : 1 ≤ d),
          Realizes (ρ V X c c' n π₁) hyps d
            (t + (2 * N + 3) + (2 * N + 3) + (2 * N + 3) + (2 + (2 * N + 3)))
            ([geC X c' n] ⟹ [geC X c n])} :=
  ⟨_, by
    intro V hyps d t X c c' n N π₁ _ hcc' h hN hd
    exact realizes_ite_rank (p := c' < 2 ^ n)
      (fun hc => by
        rw [rank_geC_of_lt hc, rank_geC_of_lt (lt_of_le_of_lt hcc' hc)]
        exact ((h hc).ultConst_contrapose (hN c).1 (hN c').1 (hN c).2 (hN c').2).mono_bounds
          le_rfl (by omega))
      (fun hc => by
        rw [rank_geC_of_le (not_lt.1 hc)]
        have hg : (geC X c n).size ≤ N + 1 ∧ (geC X c n).depth ≤ d := by
          have h1 := hN c
          unfold geC
          split_ifs
          · rw [size_neg, depth_neg]
            omega
          · simp
            omega
        exact ((Realizes.bot_nil (hyps := hyps)).mono_depth hd).weaken_le
          (Γ' := [Formula.bot]) (Δ' := [geC X c n]) (L := 2 * N + 3) (List.Subset.refl _)
          (List.nil_subset _) (by seq_arith) (by seq_arith) |>.mono_bounds le_rfl (by omega))⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_geC_anti.pack`. -/
def _root_.TC0SubExp.PTK.rank_geC_anti.gen (V : Type u) [DecidableEq V] (X : BitSeq V) (c c' n : ℕ)
    (π₁ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_geC_anti.pack).1 V X c c' n π₁

/-- `_root_.TC0SubExp.PTK.Derives.rank_geC_anti` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-gec-anti-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_geC\_anti` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_geC_anti :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d t : ℕ} {X : BitSeq V} {c c' n N : ℕ}
      {π₁ : Derivation V} [DecidableEq V] (_hcc' : c ≤ c')
      (_h : c' < 2 ^ n → Realizes π₁ hyps d t
        ([ult X (BitSeq.ofNat c) n] ⟹ [ult X (BitSeq.ofNat c') n]))
      (_hN : ∀ a, (ult X (BitSeq.ofNat a) n).size ≤ N ∧ (ult X (BitSeq.ofNat a) n).depth + 1 ≤ d)
      (_hd : 1 ≤ d),
        Realizes (_root_.TC0SubExp.PTK.rank_geC_anti.gen V X c c' n π₁) hyps d
          (t + (2 * N + 3) + (2 * N + 3) + (2 * N + 3) + (2 + (2 * N + 3)))
          ([geC X c' n] ⟹ [geC X c n]) :=
  (_root_.TC0SubExp.PTK.rank_geC_anti.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_geC_anti`, from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_geC_anti' :
    type_of% @TC0SubExp.PTK.Derives.rank_geC_anti.{u} := by
  classical
  intro V hyps d t X c c' n N hcc' h hN hd
  choose! π₁' h' using fun u1 => (h u1).exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_geC_anti) hcc' h' hN hd).derives

/-- `_root_.TC0SubExp.PTK.Derives.rank_high_contra` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library, ported. -/
def _root_.TC0SubExp.PTK.rank_high_contra.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → ℕ → ℕ → Derivation V → Derivation V →
         Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {X : BitSeq V} {c n N : ℕ}
        {π₁ π₂ : Derivation V} [DecidableEq V] (_hG : Realizes π₁ hyps d s ([] ⟹ [geC X c n]))
        (_hlow : c < 2 ^ n → Realizes π₂ hyps d t ([] ⟹ [ult X (BitSeq.ofNat c) n]))
        (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N) (_hd : 1 ≤ d),
          Realizes (ρ V X c n π₁ π₂) hyps d (4 * (t + 4 * (s + (4 * N + 4))) + 4 * (s + 2))
            ([] ⟹ [])} :=
  ⟨_, by
    intro V hyps d s t X c n N π₁ π₂ _ hG hlow hN hd
    exact realizes_ite_rank (p := c < 2 ^ n)
      (fun hc => ((hlow hc).ultConst_contra (hG.rank_not_ult_of_geC hc hN)).mono_bounds le_rfl
        (by omega))
      (fun hc => (hG.ultConst_contra ((Realizes.rank_not_geC_of_le (not_lt.1 hc)).mono_depth
        hd)).mono_bounds le_rfl (by omega))⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_high_contra.pack`. -/
def _root_.TC0SubExp.PTK.rank_high_contra.gen (V : Type u) [DecidableEq V] (X : BitSeq V) (c n : ℕ)
    (π₁ π₂ : Derivation V) :
    Derivation V :=
  (_root_.TC0SubExp.PTK.rank_high_contra.pack).1 V X c n π₁ π₂

/-- `_root_.TC0SubExp.PTK.Derives.rank_high_contra` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-high-contra-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.Derives.rank\_high\_contra` of the library
    with its derivations named: the generator of this pack, a function of the data of the statement
    and not of its bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem _root_.TC0SubExp.PTK.Realizes.rank_high_contra :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s t : ℕ} {X : BitSeq V} {c n N : ℕ}
      {π₁ π₂ : Derivation V} [DecidableEq V] (_hG : Realizes π₁ hyps d s ([] ⟹ [geC X c n]))
      (_hlow : c < 2 ^ n → Realizes π₂ hyps d t ([] ⟹ [ult X (BitSeq.ofNat c) n]))
      (_hN : (ult X (BitSeq.ofNat c) n).size ≤ N) (_hd : 1 ≤ d),
        Realizes (_root_.TC0SubExp.PTK.rank_high_contra.gen V X c n π₁ π₂) hyps d
          (4 * (t + 4 * (s + (4 * N + 4))) + 4 * (s + 2)) ([] ⟹ []) :=
  (_root_.TC0SubExp.PTK.rank_high_contra.pack).2

/-- The statement of the library, `_root_.TC0SubExp.PTK.Derives.rank_high_contra`, from the pack. -/
theorem _root_.TC0SubExp.PTK.rank_high_contra' :
    type_of% @TC0SubExp.PTK.Derives.rank_high_contra.{u} := by
  classical
  intro V hyps d s t X c n N hG hlow hN hd
  obtain ⟨_, hG'⟩ := hG.exists_realizes
  choose! π₂' hlow' using fun u1 => (hlow u1).exists_realizes
  exact ((_root_.TC0SubExp.PTK.Realizes.rank_high_contra) hG' hlow' hN hd).derives

/-- `_root_.TC0SubExp.PTK.DerivesEach.rank_ult_congr` (`ArithImpl/ModLawsOrder.lean`) with the
derivations named: a pack without a constant. The proof is the proof of the library after renaming.
The size bound is the library's tripled (the flat congruence generator, part E), so the library
statement is not recovered from it.
-/
def _root_.TC0SubExp.PTK.rank_ult_congr_each.pack :
    {ρ : (V : Type u) → [DecidableEq V] → BitSeq V → BitSeq V → ℕ → ℕ → List (Derivation V) →
         List (Derivation V) //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {X X' : BitSeq V} {n m M e : ℕ}
        {π₁ : List (Derivation V)} [DecidableEq V] (c : ℕ)
        (_h : RealizesEach π₁ hyps d s (BitSeq.eqSeqs X X' n)) (_bX : BitSeq.Bounded X n M e)
        (_bX' : BitSeq.Bounded X' n M e) (_hM : 1 ≤ M) (_he : 1 ≤ e) (_hn : n ≤ m)
        (_hd : e + 4 ≤ d),
          RealizesEach (ρ V X X' n c π₁) hyps d
            (3 * (carrySize m 2 * (s + (2 * M + 1)) + 3840 * carrySize m 2 ^ 6 * (M + 1) ^ 5))
            (Formula.iffSeqs (ult X (BitSeq.ofNat c) n) (ult X' (BitSeq.ofNat c) n))} :=
  ⟨_, by
    intro V hyps d s X X' n m M e π₁ _ c h bX bX' hM he hn hd
    have bc : BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n M e := fun i _ =>
      bdd_mono (tallyVal_ofNat_bdd c i)
    have hc := rank_carrySize_mono hn 2
    exact (RealizesEach.ult_congr h ((RealizesEach.eqSeqs_refl bc).mono_depth (by omega)) bX bX'
      bc bc hd).mono_bounds le_rfl (Nat.mul_le_mul_left 3
      (Nat.add_le_add (Nat.mul_le_mul_right _ hc)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 6)))))⟩

/-- The generator of `_root_.TC0SubExp.PTK.rank_ult_congr_each.pack`. -/
def _root_.TC0SubExp.PTK.rank_ult_congr_each.gen (V : Type u) [DecidableEq V] (X X' : BitSeq V)
    (n c : ℕ) (π₁ : List (Derivation V)) :
    List (Derivation V) :=
  (_root_.TC0SubExp.PTK.rank_ult_congr_each.pack).1 V X X' n c π₁

/-- `_root_.TC0SubExp.PTK.DerivesEach.rank_ult_congr` with the generator named. -/
@[blueprint "uni:root-tc0subexp-ptk-rank-ult-congr-each-realized"
  (statement := /-- The statement `\_root\_.TC0SubExp.PTK.DerivesEach.rank\_ult\_congr` of the
    library with its derivations named: the generator of this pack, a function of the data of the
    statement and not of its bounds, realizes it, relative to the generators that are its
    parameters. -/)]
theorem _root_.TC0SubExp.PTK.RealizesEach.rank_ult_congr :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ} {X X' : BitSeq V} {n m M e : ℕ}
      {π₁ : List (Derivation V)} [DecidableEq V] (c : ℕ)
      (_h : RealizesEach π₁ hyps d s (BitSeq.eqSeqs X X' n)) (_bX : BitSeq.Bounded X n M e)
      (_bX' : BitSeq.Bounded X' n M e) (_hM : 1 ≤ M) (_he : 1 ≤ e) (_hn : n ≤ m) (_hd : e + 4 ≤ d),
        RealizesEach (_root_.TC0SubExp.PTK.rank_ult_congr_each.gen V X X' n c π₁) hyps d
          (3 * (carrySize m 2 * (s + (2 * M + 1)) + 3840 * carrySize m 2 ^ 6 * (M + 1) ^ 5))
          (Formula.iffSeqs (ult X (BitSeq.ofNat c) n) (ult X' (BitSeq.ofNat c) n)) :=
  (_root_.TC0SubExp.PTK.rank_ult_congr_each.pack).2

/-- `rankCover_cut` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack without a
constant. The proof is the proof of the library after renaming. -/
def rankCover_cut.pack :
    {ρ : (V : Type u) → [DecidableEq V] → (ℕ → Formula V) → (ℕ → Formula V) → ℕ → Derivation V →
         Derivation V → Derivation V //
      ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ π₂ : Derivation V} [DecidableEq V]
        (T C : ℕ → Formula V) (v : ℕ) {D s₁ s₂ L : ℕ}
        (_h₁ : Realizes π₁ hyps D s₁ ([] ⟹ T v :: (List.range v).map C))
        (_h₂ : Realizes π₂ hyps D s₂ ([T v] ⟹ [C v, T (v + 1)]))
        (_hd : ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C).depth ≤ D)
        (_hL : ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C).size ≤ L) (_hA : (T v).size ≤ L),
          Realizes (ρ V T C v π₁ π₂) hyps D (s₁ + s₂ + 5 * L)
            ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C)} :=
  ⟨_, by
    intro V hyps π₁ π₂ _ T C v D s₁ s₂ L h₁ h₂ hd hL hA
    exact (Realizes.cut_le (Γ₁ := []) (Δ₁ := (List.range v).map C) (Γ₂ := [])
      (Δ₂ := [C v, T (v + 1)]) h₁ h₂ (List.Subset.refl _) (List.Subset.refl _)
      (fun A hA => List.mem_cons_of_mem _ (by
        rw [List.range_succ, List.map_append]
        exact List.mem_append_left _ hA))
      (fun A hA => by
        rcases List.mem_cons.1 hA with rfl | hA
        · exact List.mem_cons_of_mem _
            (List.mem_map.2 ⟨v, List.mem_range.2 (Nat.lt_succ_self v), rfl⟩)
        · rw [List.mem_singleton.1 hA]
          exact List.mem_cons_self)
      hd hL hA)⟩

/-- The generator of `rankCover_cut.pack`. -/
def rankCover_cut.gen (V : Type u) [DecidableEq V] (T C : ℕ → Formula V) (v : ℕ)
    (π₁ π₂ : Derivation V) :
    Derivation V :=
  (rankCover_cut.pack).1 V T C v π₁ π₂

/-- `rankCover_cut` with the generator named. -/
@[blueprint "uni:rankcover-cut-realized"
  (statement := /-- The statement `rankCover\_cut` of the library with its derivations named: the
    generator of this pack, a function of the data of the statement and not of its bounds, realizes
    it, relative to the generators that are its parameters. -/)]
theorem rankCover_cut_realizes :
    ∀ {V : Type u} {hyps : Set (Sequent V)} {π₁ π₂ : Derivation V} [DecidableEq V]
      (T C : ℕ → Formula V) (v : ℕ) {D s₁ s₂ L : ℕ}
      (_h₁ : Realizes π₁ hyps D s₁ ([] ⟹ T v :: (List.range v).map C))
      (_h₂ : Realizes π₂ hyps D s₂ ([T v] ⟹ [C v, T (v + 1)]))
      (_hd : ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C).depth ≤ D)
      (_hL : ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C).size ≤ L) (_hA : (T v).size ≤ L),
        Realizes (rankCover_cut.gen V T C v π₁ π₂) hyps D (s₁ + s₂ + 5 * L)
          ([] ⟹ T (v + 1) :: (List.range (v + 1)).map C) :=
  (rankCover_cut.pack).2

/-- The statement of the library, `rankCover_cut`, from the pack. -/
theorem rankCover_cut' : type_of% @TC0SubExp.ArithImpl.rankCover_cut.{u} := by
  classical
  intro V hyps T C v D s₁ s₂ L h₁ h₂ hd hL hA
  obtain ⟨_, h₁'⟩ := h₁.exists_realizes
  obtain ⟨_, h₂'⟩ := h₂.exists_realizes
  exact ((rankCover_cut_realizes) T C v h₁' h₂' hd hL hA).derives

/-- `rankOneHotLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library, ported. -/
def rankOneHotLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
        1 ≤ Q → BitSeq.Bounded X n M e →
          (rankOneHotLaw Q n X).Realized (ρ V Q n X) (e + 12)
            (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨cM, hMono⟩ := ultConstMonoLaw_realized hτ
    obtain ⟨cZ, hZ⟩ := ultConst_borrowZero_realizes hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ Q n X M e hQ hX => ?main⟩
    case main =>
      /-- The horizon of the sizes is $m=n+\lfloor2^n/Q\rfloor$; the number of ranks is
      $\lfloor2^n/Q\rfloor+1\le m+1$. -/
      obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
      rw [← hm]
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
      have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
      /-- Notation: $G_v=(X\ge_nvQ)$, $R_v=(\mathrm{rk}_{Q,n}(X)=v)=G_v\wedge\neg G_{v+1}$.
      Depth $e+12$ (monotonicity in the constant, as stated). -/
      let H : Set (Sequent V) := {H | H ∈ (rankOneHotLaw Q n X).hyps}
      have bG := fun c => rank_geC_bdd hX hnm c
      have bU := fun c => rank_ult_bdd hX hnm c
      /-- The comparison is antitone in the constant: $G_{c'}\Rightarrow G_c$ for $c\le c'$
      (the contraposition of monotonicity in the constant). -/
      have hanti : ∀ c c', c ≤ c' → Realizes _ H (e + 12) _ ([geC X c' n] ⟹ [geC X c n]) :=
        fun c c' hcc' => Realizes.rank_geC_anti (N := carrySize m (M + 1)) hcc'
          (fun h => (((hMono X c c' n M e hcc' h hX).apply_nil rfl).mono_bounds le_rfl
            (polyBound_mono hnm le_rfl)).head)
          (fun a => ⟨(bU a).1, by have := (bU a).2; omega⟩) (by omega)
      /-- The cover, by an unrolled induction over $v\le\lfloor2^n/Q\rfloor+1$ with the
      invariant $\Rightarrow G_v,R_0,\dots,R_{v-1}$ (growing succedents, as for the exact
      counts). Base: $\Rightarrow G_0$, the zero law of the order. -/
      let Inv : ℕ → List (Sequent V) := fun v =>
        [[] ⟹ geC X (v * Q) n :: (List.range v).map (rankIs Q n X)]
      have hline : ∀ i k, i ≤ k → k ≤ m + 1 →
          RealizesEach _ (H ∪ {P | ∃ j ≤ k, P ∈ Inv j}) (e + 12) _
            [[] ⟹ geC X (i * Q) n :: (List.range i).map (rankIs Q n X)] := fun i k hik hk =>
        (RealizesEach.inv_line (hyps := H) (Inv := Inv) (i := k) (j := i) (d := e + 7)
          (s := carrySize m (M + 1) + 1 + (m + 1) * (2 * carrySize m (M + 1) + 4) + 1) hik
          (fun P hP => by
            rw [List.mem_singleton.1 hP]
            exact (rankCoverInv_bdd hX hnm Q (hik.trans hk)).1)
          (fun P hP => by
            rw [List.mem_singleton.1 hP]
            exact (rankCoverInv_bdd hX hnm Q (hik.trans hk)).2)).mono_depth
      have h0 : RealizesEach _ H (e + 12) _ (Inv 0) :=
        RealizesEach.single (Realizes.rank_geC_of_not_ult (N := carrySize m (M + 1))
          (by rw [Nat.zero_mul]; exact Nat.two_pow_pos n)
          ((hZ H X (0 * Q) n n M e hX le_rfl (by simp)).mono_bounds (by omega)
            (polyBound_mono hnm le_rfl)) (bU _).1
          (by have := (bU (0 * Q)).2; omega))
      /-- Step, propositional part: $G_v\Rightarrow R_v,G_{v+1}$ (the step law of the exact
      cover). -/
      have hS : ∀ v, ∀ hyps' : Set (Sequent V), RealizesEach _ hyps' (e + 12) _
          [[geC X (v * Q) n] ⟹ [rankIs Q n X v, geC X ((v + 1) * Q) n]] := fun v hyps' =>
        Law.realizes_step_of_abstract (hτ _) _ exactCoverStepLaw_valid (k := 4) (by decide) _
          (exactCoverStepLaw_subst (geC X (v * Q) n) (geC X ((v + 1) * Q) n))
          (bdd_vecCons (bG (v * Q)) <| bdd_vecCons (bG ((v + 1) * Q)) bdd_vecEmpty) (by omega)
          RealizesEach.nil
      /-- Step, structural part: a cut on $G_v$ with the line of the invariant. -/
      have hstep : ∀ v < 2 ^ n / Q + 1,
          RealizesEach _ (H ∪ {P | ∃ j ≤ v, P ∈ Inv j}) (e + 12) _ (Inv (v + 1)) := fun v hv =>
        RealizesEach.single (rankCover_cut_realizes (fun v => geC X (v * Q) n) (rankIs Q n X) v
          (L := carrySize m (M + 1) + 1 + (m + 1) * (2 * carrySize m (M + 1) + 4) + 1)
          (hline v v le_rfl (by omega)).head (hS v _).head
          ((rankCoverInv_bdd hX hnm Q (show v + 1 ≤ m + 1 by omega)).1.trans (by omega))
          (rankCoverInv_bdd hX hnm Q (show v + 1 ≤ m + 1 by omega)).2
          ((bG (v * Q)).1.trans (by omega)))
      /-- End: $G_K$ with $K=\lfloor2^n/Q\rfloor+1$ is the formula $\bot$ ($KQ>2^n$); it is cut
      out of the line of $\mathrm{Inv}_K$. -/
      have hlast : Realizes _ (H ∪ {P | ∃ j ≤ 2 ^ n / Q + 1, P ∈ Inv j}) (e + 12) _
          ([] ⟹ (List.range (2 ^ n / Q + 1)).map (rankIs Q n X)) :=
        Realizes.cut_le (Γ₁ := []) (Δ₁ := (List.range (2 ^ n / Q + 1)).map (rankIs Q n X))
          (Γ₂ := []) (Δ₂ := [])
          (L := carrySize m (M + 1) + 1 + (m + 1) * (2 * carrySize m (M + 1) + 4) + 1)
          (hline (2 ^ n / Q + 1) (2 ^ n / Q + 1) le_rfl (by omega)).head
          ((Realizes.rank_not_geC_of_le
            (rank_two_pow_le_mul hQ (lt_irrefl (2 ^ n / Q + 1)))).mono_depth (by omega))
          (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _) (List.nil_subset _)
          (by
            have h := (rankCoverInv_bdd hX hnm Q (show 2 ^ n / Q + 1 ≤ m + 1 by omega)).1
            seq_arith)
          (by
            have h := (rankCoverInv_bdd hX hnm Q (show 2 ^ n / Q + 1 ≤ m + 1 by omega)).2
            seq_arith)
          ((bG ((2 ^ n / Q + 1) * Q)).1.trans (by omega))
      have hcover : Realizes _ H (e + 12) _
          ([] ⟹ (List.range (2 ^ n / Q + 1)).map (rankIs Q n X)) :=
        ((RealizesEach.of_invariant Inv (2 ^ n / Q + 1) (ℓ := 1) (fun _ _ => le_rfl) h0 hstep
          (RealizesEach.single hlast)).mono_bounds le_rfl
          (Nat.add_le_add_right (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ (show 2 ^ n / Q + 1 ≤ m + 1 by omega)) _) _)).head
      /-- Exclusions ($j<i$): $R_i$ gives $G_i$, $R_j$ gives $\neg G_{j+1}$, and
      $G_i\Rightarrow G_{j+1}$ because $(j+1)Q\le iQ$. -/
      have hexcl : ∀ i < 2 ^ n / Q + 1, ∀ j < i,
          Realizes _ H (e + 12) _ ([rankIs Q n X j, rankIs Q n X i] ⟹ []) := fun i _ j hj =>
        (Law.realizes_step_of_abstract (hτ _) _ rankExclLaw_valid (k := 4) (by decide) _
          (rankExclLaw_subst (geC X (j * Q) n) (geC X ((j + 1) * Q) n) (geC X (i * Q) n)
            (geC X ((i + 1) * Q) n))
          (bdd_vecCons (bG (j * Q)) <| bdd_vecCons (bG ((j + 1) * Q)) <|
            bdd_vecCons (bG (i * Q)) <| bdd_vecCons (bG ((i + 1) * Q)) bdd_vecEmpty) (by omega)
          (RealizesEach.single (hanti ((j + 1) * Q) (i * Q)
            (Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hj))))).head
      have fin := RealizesEach.oneHotSeqs_intro hcover hexcl
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `rankOneHotLaw.pack`. -/
def rankOneHotLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (Q n : ℕ) (X : BitSeq V) :
    List (Derivation V) :=
  (rankOneHotLaw.pack τ).1 V Q n X

/-- `rankOneHotLaw_derivable` with the generator named. -/
@[blueprint "uni:rankonehotlaw-realized"
  (statement := /-- The statement `rankOneHotLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem rankOneHotLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
      1 ≤ Q → BitSeq.Bounded X n M e →
        (rankOneHotLaw Q n X).Realized (rankOneHotLaw.gen τ V Q n X) (e + 12)
          (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) :=
  (rankOneHotLaw.pack τ).2 hτ

/-- The statement of the library, `rankOneHotLaw_derivable`, from the pack. -/
theorem rankOneHotLaw' : type_of% @TC0SubExp.ArithImpl.rankOneHotLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := rankOneHotLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V Q n X M e h1 h2
  exact (hc Q n X M e h1 h2).derivable

/-- `umodCaseLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack with
a constant in front. The proof is the proof of the library, ported. -/
def umodCaseLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (i M e : ℕ),
        1 ≤ Q → BitSeq.Bounded X n M e →
          (umodCaseLaw Q n X i).Realized (ρ V Q n X i) (e + 14)
            (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ => by
    obtain ⟨cO, hOne⟩ := rankOneHotLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ Q n X i M e hQ hX => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
      have hO := hOne Q n X M e hQ hX
      rw [← hm] at hO ⊢
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
      have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
      /-- Notation: $R_{i'}=(\mathrm{rk}_{Q,n}(X)=i')$, $U_{i'}=X-\underline{i'Q}$; the bit $j<n$
      of $[X]^n_Q$ is $\bigvee_{i'}(R_{i'}\wedge(U_{i'})_j)$. The hypothesis of the law is
      $\Rightarrow R_i$. Depth $e+12$ (the exclusions of the ranks, as stated; the two small
      laws at atoms of depth $e+9$). -/
      let H : Set (Sequent V) := {H | H ∈ (umodCaseLaw Q n X i).hyps}
      have bR := fun i' => rank_rankIs_bdd hX hnm Q i'
      have bU := fun c => rank_usub_bounded hX hnm c
      have bC := fun j => size_depth_umodC_le (Q := Q)
        (hX.mono_bdd : BitSeq.Bounded X n (M + 1) (e + 1)) (Nat.succ_pos M) (Nat.succ_pos e) hnm
        hKm j
      have hr : Realizes _ H (e + 14) (2 * carrySize m (M + 1) + 5) ([] ⟹ [rankIs Q n X i]) :=
        Realizes.hyp_le (List.mem_singleton_self _) (by have := (bR i).2; seq_arith)
          (by have := (bR i).1; seq_arith)
      have hone : RealizesEach _ H (e + 14) _ (oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)) :=
        (hO.apply_nil rfl).mono_depth
      /-- A disjunct $R_{i'}\wedge(U_{i'})_j$ implies $(U_i)_j$: for $i'=i$ by conjunction
      elimination; for $i'\ne i$ the rank $i'$ is refuted by its exclusion with the rank
      $i$. -/
      have hdis : ∀ i' < 2 ^ n / Q + 1, i < 2 ^ n / Q + 1 → ∀ j < n, Realizes _ H (e + 14) _
          ([Formula.and [rankIs Q n X i', usub X (BitSeq.ofNat (i' * Q)) j]] ⟹
            [usub X (BitSeq.ofNat (i * Q)) j]) := fun i' hi' hi j hj =>
        Realizes.count_dichotomy (i' = i)
          (fun h => Realizes.and_elim_le (A := usub X (BitSeq.ofNat (i * Q)) j)
              (As := [rankIs Q n X i', usub X (BitSeq.ofNat (i' * Q)) j])
              (N := 2 * carrySize m (M + 1) + 4 + 12 * (M + 1 + 1) * m ^ 2 + 1) (by simp [h])
              (by rw [h]; have h1 := bR i; have h2 := bU (i * Q) j hj; bit_arith)
              (by rw [h]; have h1 := bR i; have h2 := bU (i * Q) j hj; bit_arith))
          (fun h => (Law.realizes_step_of_abstract (hτ _) _ umodCaseElimLaw_valid (k := 3)
            (by decide) _
            (umodCaseElimLaw_subst (rankIs Q n X i') (usub X (BitSeq.ofNat (i' * Q)) j)
              (usub X (BitSeq.ofNat (i * Q)) j))
            (M := 2 * carrySize m (M + 1) + 4 + 12 * (M + 1 + 1) * m ^ 2) (e := e + 9)
            (bdd_vecCons (bdd_mono (bR i')) <| bdd_vecCons (bdd_mono (bU (i' * Q) j hj)) <|
              bdd_vecCons (bdd_mono (bU (i * Q) j hj)) bdd_vecEmpty) (by omega)
            (RealizesEach.single (hone.oneHot_refute hr hi hi' h))).head)
      /-- $([X]^n_Q)_j\Rightarrow(U_i)_j$: disjunction left over the ranks. -/
      have hfwd : i < 2 ^ n / Q + 1 → ∀ j < n, Realizes _ H (e + 14) _
          ([umodC Q n X j] ⟹ [usub X (BitSeq.ofNat (i * Q)) j]) := fun hi j hj => (by
        rw [rank_umodC_of_lt Q hj X]
        exact Realizes.orL_uniform (List.range (2 ^ n / Q + 1))
          (g := fun i' => Formula.and [rankIs Q n X i', usub X (BitSeq.ofNat (i' * Q)) j])
          (Γ := []) (Δ := [usub X (BitSeq.ofNat (i * Q)) j])
          (m := m + 1) (N := indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2 + 1)
          (fun i' hi' => hdis i' (List.mem_range.1 hi') hi j hj)
          (by rw [List.length_range]; omega)
          (by
            rw [← rank_umodC_of_lt Q hj X]
            have h1 := bC j
            have h2 := bU (i * Q) j hj
            seq_arith)
          (by
            rw [← rank_umodC_of_lt Q hj X]
            have h1 := bC j
            have h2 := bU (i * Q) j hj
            seq_arith))
      /-- $(U_i)_j\Rightarrow([X]^n_Q)_j$: the disjunct of the rank $i$, by the hypothesis
      $\Rightarrow R_i$, and disjunction right. -/
      have hbackw : i < 2 ^ n / Q + 1 → ∀ j < n, Realizes _ H (e + 14) _
          ([usub X (BitSeq.ofNat (i * Q)) j] ⟹ [umodC Q n X j]) := fun hi j hj => (by
        rw [rank_umodC_of_lt Q hj X]
        exact (Law.realizes_step_of_abstract (hτ _) (hyps := H) (D := e + 14) _
          umodCaseIntroLaw_valid (k := 3)
          (by decide) _
          (umodCaseIntroLaw_subst (rankIs Q n X i) (usub X (BitSeq.ofNat (i * Q)) j))
          (M := 2 * carrySize m (M + 1) + 4 + 12 * (M + 1 + 1) * m ^ 2) (e := e + 9)
          (bdd_vecCons (bdd_mono (bR i)) <| bdd_vecCons (bdd_mono (bU (i * Q) j hj))
            bdd_vecEmpty) (by omega)
          (RealizesEach.single hr)).head.cut_append_le
          (Γ₁ := [usub X (BitSeq.ofNat (i * Q)) j]) (Δ₁ := []) (Γ₂ := [])
          (Δ₂ := [Formula.or ((List.range (2 ^ n / Q + 1)).map fun i =>
            Formula.and [rankIs Q n X i, usub X (BitSeq.ofNat (i * Q)) j])])
          (Realizes.or_intro_le (N := indUmodCSize m (M + 1))
            (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
            (by rw [← rank_umodC_of_lt Q hj X]; exact (bC j).2.trans (by omega))
            (by rw [← rank_umodC_of_lt Q hj X]; exact (bC j).1)))
      /-- A rank $i>\lfloor2^n/Q\rfloor$ is contradictory: $(X\ge_niQ)$ is the formula
      $\bot$. -/
      have hempty : ¬i < 2 ^ n / Q + 1 → Realizes _ H (e + 14) _ ([] ⟹ []) := fun hi =>
        (hr.rank_left (bR i).1).ultConst_contra
          ((Realizes.rank_not_geC_of_le (rank_two_pow_le_mul hQ hi)).mono_depth (by omega))
      have fin := RealizesEach.count_dichotomy (i < 2 ^ n / Q + 1)
        (fun hi => RealizesEach.eqSeqs (X := umodC Q n X) (Y := usub X (BitSeq.ofNat (i * Q)))
          (hyps := H) (d := e + 14) (n := n) fun j hj =>
            RealizesEach.iffSeqs (hfwd hi j hj) (hbackw hi j hj))
        (fun hi => RealizesEach.eqSeqs (X := umodC Q n X) (Y := usub X (BitSeq.ofNat (i * Q)))
          (hyps := H) (d := e + 14) (n := n) fun j hj =>
            RealizesEach.iffSeqs_of_empty (hempty hi)
              (M := indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2) (bdd_mono (bC j))
              (bdd_mono (bU (i * Q) j hj)))
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umodCaseLaw.pack`. -/
def umodCaseLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (i : ℕ) :
    List (Derivation V) :=
  (umodCaseLaw.pack τ).1 V Q n X i

/-- `umodCaseLaw_derivable` with the generator named. -/
@[blueprint "uni:umodcaselaw-realized"
  (statement := /-- The statement `umodCaseLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umodCaseLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (i M e : ℕ),
      1 ≤ Q → BitSeq.Bounded X n M e →
        (umodCaseLaw Q n X i).Realized (umodCaseLaw.gen τ V Q n X i) (e + 14)
          (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) :=
  (umodCaseLaw.pack τ).2 hτ

/-- The statement of the library, `umodCaseLaw_derivable`, from the pack. -/
theorem umodCaseLaw' : type_of% @TC0SubExp.ArithImpl.umodCaseLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := umodCaseLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V Q n X i M e h1 h2
  exact (hc Q n X i M e h1 h2).derivable

/-- `umodLtLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def umodLtLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
        1 ≤ Q → 1 ≤ n → Q ≤ 2 ^ (n - 1) → BitSeq.Bounded X n M e →
          (umodLtLaw Q n X).Realized (ρ V Q n X) (e + 28) (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cO, hOne⟩ := rankOneHotLaw_realized hτ
    obtain ⟨cC, hCase⟩ := umodCaseLaw_realized hτ
    obtain ⟨cS, hSub⟩ := usubAddLaw_realized hτ hκ
    obtain ⟨cA, hAdd⟩ := ultAddConstLaw_realized hτ
    obtain ⟨cL, hLow⟩ := ultConstLowLaw_realized hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ Q n X M e hQ hn hQn hX => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
      have hO := hOne Q n X M e hQ hX
      have hC : ∀ i, (umodCaseLaw Q n X i).Realized _ (e + 14)
          (cC * ((m + 1) * (M + 1)) ^ cC) := fun i => by
        rw [hm]
        exact hCase Q n X i M e hQ hX
      rw [← hm] at hO ⊢
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
      have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
      /-- Flat case distinction over the rank $b$ of $X$. Notation in a case:
      $D=X-\underline{bQ}$. Depth $e+27$ (the translation by a constant at the operand $D$ of
      depth $e+9$, as stated). -/
      let H : Set (Sequent V) := {H | H ∈ (umodLtLaw Q n X).hyps}
      have bR := fun i => rank_rankIs_bdd hX hnm Q i
      have bU := fun c => rank_ult_bdd hX hnm c
      have bD := fun c => rank_usub_bounded hX hnm c
      have hX₁ : BitSeq.Bounded X n (M + 1) (e + 1) := hX.mono_bdd
      have bC := fun j => size_depth_umodC_le (Q := Q) hX₁ (Nat.succ_pos M) (Nat.succ_pos e)
        hnm hKm j
      have bGoal := rank_ult_bdd (X := umodC Q n X) (fun j _ => bC j) hnm Q
      have hone : RealizesEach _ H (e + 28) _ (oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)) :=
        (hO.apply_nil rfl).mono_depth
      have hcase : ∀ b < 2 ^ n / Q + 1,
          RealizesEach _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 28) _
            [[] ⟹ [ult (umodC Q n X) (BitSeq.ofNat Q) n]] := fun b _ => by
        /-- The hypothesis of the case, $\Rightarrow(\mathrm{rk}=b)$, gives
        $\Rightarrow(X\ge_nbQ)$ and $(X\ge_n(b+1)Q)\Rightarrow$. -/
        have hr : Realizes _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 28)
            (2 * carrySize m (M + 1) + 5) ([] ⟹ [rankIs Q n X b]) :=
          Realizes.hyp_le (Set.mem_insert _ _) (by have := (bR b).2; seq_arith)
            (by have := (bR b).1; seq_arith)
        have hG := hr.rank_left (bR b).1
        have hG1 := hr.rank_right (bR b).1
        have hz : RealizesEach _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 28) _
            (BitSeq.zeroSeqs X (n - 1) n) :=
          (RealizesEach.zeroSeqs_of_hyps (fun _ hP => Set.mem_insert_of_mem _ hP)
            (fun i _ hb => hX i hb)).mono_depth
        exact RealizesEach.count_dichotomy (b * Q < 2 ^ (n - 1))
          (fun hlt => by
            /-- A rank with $bQ<2^{n-1}$: then $(b+1)Q<2^n$, and both comparisons of the rank
            are comparisons with constants. -/
            have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := Nat.two_pow_pred_add_two_pow_pred hn
            have e1 : (b + 1) * Q = Q + b * Q := by rw [Nat.succ_mul, Nat.add_comm]
            have hbn : b * Q < 2 ^ n := by omega
            have hsum : Q + b * Q < 2 ^ n := by omega
            have hb1 : (b + 1) * Q < 2 ^ n := by omega
            have hu := hG.rank_not_ult_of_geC hbn (bU _).1
            have hu1 := hG1.rank_ult_of_not_geC hb1 (bU _).1
            rw [e1] at hu1
            /-- 1. $[X]^n_Q\equiv_nD$ (the reduction in the rank $b$). -/
            have h1 := (hC b).apply (r := 1) (D := e + 28) (by omega) (le_refl _)
              (RealizesEach.single hr)
            /-- 2. $D+\underline{bQ}\equiv_nX$, and the carry out of this sum is the borrow of
            $X-\underline{bQ}$, which is false in the rank $b$. -/
            have h2 := ((hSub X (BitSeq.ofNat (b * Q)) n (M + 1) (e + 1) hX₁
              (ultConst_bounded_ofNat (b * Q) n M e)).apply_nil
              (hyps := insert ([] ⟹ [rankIs Q n X b]) H) rfl).mono_bounds
              (show e + 1 + 23 ≤ e + 28 by omega) (polyBound_mono hnm le_rfl)
            have hcar := h2.right.iff_mp.ultConst_mt hu
            /-- 3. Translation by the constant $bQ$:
            $(D+\underline{bQ}<_n\underline{Q+bQ})\Leftrightarrow(D<_n\underline Q)$. -/
            have h3 := ((hAdd (usub X (BitSeq.ofNat (b * Q))) Q (b * Q) n _ _ hsum
              (bD (b * Q))).apply (r := 1) (D := e + 28) (by omega) (le_refl _)
              (RealizesEach.single hcar)).mono_bounds le_rfl
              (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)
            /-- 4. $X<_n\underline{(b+1)Q}$ is true in the rank $b$; congruence of the
            comparison under 2, then 3, then congruence under 1. -/
            have h4 := RealizesEach.rank_ult_congr (m := m)
              (M := M + 1 + 12 * (12 * (M + 1 + 1) * m ^ 2 + 1 + 1) * m ^ 2)
              (e := e + 1 + 8 + 1 + 7) (Q + b * Q) h2.left
              ((rank_uadd_bounded (bD (b * Q)) hnm (b * Q)).mono_bdd) hX.mono_bdd (by omega)
              (by omega) hnm (by omega)
            have hs1 := hu1.ultConst_mp h4.iff_mpr
            have hs2 := hs1.ultConst_mp h3.iff_mp
            have h5 := RealizesEach.rank_ult_congr (m := m)
              (M := indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2 + 1) (e := e + 1 + 10) Q h1
              (fun j _ => bdd_mono (bC j)) ((bD (b * Q)).mono_bdd) (by omega) (by omega) hnm
              (by omega)
            exact RealizesEach.single (hs2.ultConst_mp h5.iff_mpr))
          (fun hge => by
            /-- A rank with $bQ\ge2^{n-1}$ is contradictory: $X<_n\underline{bQ}$ by the bit
            length of $X$. -/
            exact RealizesEach.single ((Realizes.rank_high_contra hG
              (fun h2 => (((hLow X (n - 1) (b * Q) n M e (not_lt.1 hge) h2 hX).apply (r := m)
                (by omega) (length_ultConstLowLaw_hyps X _ _ hnm) hz).mono_bounds le_rfl
                (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)).head)
              (bU _).1 (by omega)).ultConst_exfalso bGoal.1 (bGoal.2.trans (by omega))))
      have fin := RealizesEach.by_cases_oneHot (rankIs Q n X) hone hcase (Nat.succ_pos _)
        (show 2 ^ n / Q + 1 ≤ m + 1 by omega) (fun r _ => (bR r).1)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umodLtLaw.pack`. -/
def umodLtLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (Q n : ℕ)
    (X : BitSeq V) :
    List (Derivation V) :=
  (umodLtLaw.pack τ κ).1 V Q n X

/-- `umodLtLaw_derivable` with the generator named. -/
@[blueprint "uni:umodltlaw-realized"
  (statement := /-- The statement `umodLtLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem umodLtLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
      1 ≤ Q → 1 ≤ n → Q ≤ 2 ^ (n - 1) → BitSeq.Bounded X n M e →
        (umodLtLaw Q n X).Realized (umodLtLaw.gen τ κ V Q n X) (e + 28)
          (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) :=
  (umodLtLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umodLtLaw_derivable`, from the pack. -/
theorem umodLtLaw' : type_of% @TC0SubExp.ArithImpl.umodLtLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umodLtLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V Q n X M e h1 h2 h3 h4
  exact (hc Q n X M e h1 h2 h3 h4).derivable

/-- `umodIdLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library after renaming. -/
def umodIdLaw.pack (τ : TautFam) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
        1 ≤ Q → Q < 2 ^ n → BitSeq.Bounded X n M e →
          (umodIdLaw Q n X).Realized (ρ V Q n X) (e + 16) (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c)
    } :=
  ⟨_, fun hτ => by
    obtain ⟨cC, hCase⟩ := umodCaseLaw_realized hτ
    obtain ⟨cZ, hZ⟩ := ultConst_borrowZero_realizes hτ
    obtain ⟨cD, hD⟩ := usubConstZero_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ Q n X M e hQ hQn hX => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
      have hC := hCase Q n X 0 M e hQ hX
      rw [← hm] at hC ⊢
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
      /-- The rank of $X$ is $0$: $\Rightarrow(X\ge_n0)$ by the zero law of the order, and
      $(X\ge_nQ)\Rightarrow$ by the hypothesis $\Rightarrow(X<_n\underline Q)$. Then the
      reduction in the rank $0$ and $X-\underline0\equiv_nX$. Depth $e+14$. -/
      let H : Set (Sequent V) := {H | H ∈ (umodIdLaw Q n X).hyps}
      have bU := fun c => rank_ult_bdd hX hnm c
      have bR := rank_rankIs_bdd hX hnm Q 0
      have hlt : Realizes _ H (e + 16) (carrySize m (M + 1) + 1)
          ([] ⟹ [ult X (BitSeq.ofNat Q) n]) :=
        Realizes.hyp_le (List.mem_singleton_self _) (by have := (bU Q).2; seq_arith)
          (by have := (bU Q).1; seq_arith)
      have hG0 : Realizes _ H (e + 16) _ ([] ⟹ [geC X (0 * Q) n]) :=
        Realizes.rank_geC_of_not_ult (N := carrySize m (M + 1))
          (by rw [Nat.zero_mul]; exact Nat.two_pow_pos n)
          ((hZ H X (0 * Q) n n M e hX le_rfl (by simp)).mono_bounds (by omega)
            (polyBound_mono hnm le_rfl)) (bU _).1 (by have := (bU (0 * Q)).2; omega)
      have hG1 : Realizes _ H (e + 16) _ ([geC X ((0 + 1) * Q) n] ⟹ []) := (by
        have e1 : (0 + 1) * Q = Q := by rw [Nat.zero_add, Nat.one_mul]
        rw [e1]
        exact Realizes.rank_not_geC_of_ult (N := carrySize m (M + 1)) hQn hlt (bU Q).1
          (by have := (bU Q).2; omega))
      have hr : Realizes _ H (e + 16) _ ([] ⟹ [rankIs Q n X 0]) :=
        Realizes.rank_intro hG0 hG1 bR.1 (bR.2.trans (by omega))
      have h1 : RealizesEach _ H (e + 16) _
          (BitSeq.eqSeqs (umodC Q n X) (usub X (BitSeq.ofNat (0 * Q))) n) :=
        hC.apply (r := 1) (by omega) (le_refl _) (RealizesEach.single hr)
      have h2 : RealizesEach _ H (e + 16) _ (BitSeq.eqSeqs (usub X (BitSeq.ofNat (0 * Q))) X n) :=
        (hD H X (0 * Q) n M e hX (by simp)).mono_bounds (by omega) (polyBound_mono hnm le_rfl)
      have fin := h1.eqSeqs_trans h2
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umodIdLaw.pack`. -/
def umodIdLaw.gen (τ : TautFam) (V : Type u) [DecidableEq V] (Q n : ℕ) (X : BitSeq V) :
    List (Derivation V) :=
  (umodIdLaw.pack τ).1 V Q n X

/-- `umodIdLaw_derivable` with the generator named. -/
@[blueprint "uni:umodidlaw-realized"
  (statement := /-- The statement `umodIdLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem umodIdLaw_realized {τ : TautFam} (hτ : ∀ q, IsTautGen (τ q)) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (M e : ℕ),
      1 ≤ Q → Q < 2 ^ n → BitSeq.Bounded X n M e →
        (umodIdLaw Q n X).Realized (umodIdLaw.gen τ V Q n X) (e + 16)
          (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) :=
  (umodIdLaw.pack τ).2 hτ

/-- The statement of the library, `umodIdLaw_derivable`, from the pack. -/
theorem umodIdLaw' : type_of% @TC0SubExp.ArithImpl.umodIdLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨c, hc⟩ := umodIdLaw_realized hτ
  refine ⟨c, ?_⟩
  intro V Q n X M e h1 h2 h3
  exact (hc Q n X M e h1 h2 h3).derivable

/-- `umodAddMulLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack
with a constant in front. The proof is the proof of the library after renaming. -/
def umodAddMulLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → ℕ → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (i M e : ℕ),
        1 ≤ Q → 1 ≤ n → i * Q < 2 ^ (n - 1) → BitSeq.Bounded X n M e →
          (umodAddMulLaw Q n X i).Realized (ρ V Q n X i) (e + 24)
            (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cO, hOne⟩ := rankOneHotLaw_realized hτ
    obtain ⟨cC, hCase⟩ := umodCaseLaw_realized hτ
    obtain ⟨cA, hAdd⟩ := ultAddConstLaw_realized hτ
    obtain ⟨cL, hLow⟩ := ultConstLowLaw_realized hτ
    obtain ⟨cH, hHigh⟩ := uaddHighLaw_realized hτ hκ
    obtain ⟨cT, hTr⟩ := usubAddConst_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ Q n X i M e hQ hn hiQ hX => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
      have hO := hOne Q n X M e hQ hX
      have hC : ∀ (Z : BitSeq V) (j M' e' : ℕ), BitSeq.Bounded Z n M' e' →
          (umodCaseLaw Q n Z j).Realized _ (e' + 14) (cC * ((m + 1) * (M' + 1)) ^ cC) :=
        fun Z j M' e' hZ => by
          rw [hm]
          exact hCase Q n Z j M' e' hQ hZ
      rw [← hm] at hO ⊢
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
      have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
      /-- Notation: $X'=X+\underline{iQ}$. Flat case distinction over the rank $b$ of $X$; in
      a case the rank of $X'$ is $i+b$. Depth $e+22$ (the reduction in a rank at the operand
      $X'$ of depth $e+8$, as stated). -/
      let H : Set (Sequent V) := {H | H ∈ (umodAddMulLaw Q n X i).hyps}
      have bR := fun j => rank_rankIs_bdd hX hnm Q j
      have bU := fun c => rank_ult_bdd hX hnm c
      have hX₁ : BitSeq.Bounded X n (M + 1) (e + 1) := hX.mono_bdd
      have bX' := rank_uadd_bounded hX hnm (i * Q)
      have bR' := fun j => rank_rankIs_bdd bX' hnm Q j
      have bU' := fun c => rank_ult_bdd bX' hnm c
      have bC := fun j => size_depth_umodC_le (Q := Q) hX₁ (Nat.succ_pos M) (Nat.succ_pos e)
        hnm hKm j
      have bC' := fun j => size_depth_umodC_le (Q := Q)
        (bX'.mono_bdd : BitSeq.Bounded (uadd X (BitSeq.ofNat (i * Q))) n
          (12 * (M + 1 + 1) * m ^ 2 + 1) (e + 1 + 7)) (Nat.succ_pos _) (by omega) hnm hKm j
      have hone : RealizesEach _ H (e + 24) _ (oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)) :=
        (hO.apply_nil rfl).mono_depth
      have hcase : ∀ b < 2 ^ n / Q + 1,
          RealizesEach _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
            (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat (i * Q)))) (umodC Q n X) n) :=
        fun b _ => by
          have hr : Realizes _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24)
              (2 * carrySize m (M + 1) + 5) ([] ⟹ [rankIs Q n X b]) :=
            Realizes.hyp_le (Set.mem_insert _ _) (by have := (bR b).2; seq_arith)
              (by have := (bR b).1; seq_arith)
          have hG := hr.rank_left (bR b).1
          have hG1 := hr.rank_right (bR b).1
          have hz : RealizesEach _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
              (BitSeq.zeroSeqs X (n - 1) n) :=
            (RealizesEach.zeroSeqs_of_hyps (fun _ hP => Set.mem_insert_of_mem _ hP)
              (fun i _ hb => hX i hb)).mono_depth
          exact RealizesEach.count_dichotomy (b * Q < 2 ^ (n - 1))
            (fun hlt => by
              have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n :=
                Nat.two_pow_pred_add_two_pow_pred hn
              have hbn : b * Q < 2 ^ n := by omega
              have hsum : b * Q + i * Q < 2 ^ n := by omega
              have e1 : (i + b) * Q = b * Q + i * Q := by rw [Nat.add_mul, Nat.add_comm]
              have hu := hG.rank_not_ult_of_geC hbn (bU _).1
              /-- No carry out of $X+\underline{iQ}$: both operands have the bit $n-1$
              false. -/
              have hzC : RealizesEach _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                  (BitSeq.zeroSeqs (BitSeq.ofNat (i * Q) : BitSeq V) (n - 1) n) :=
                RealizesEach.zeroSeqs fun p hp1 _ =>
                  (tallyVal_ofNat_false_realizes (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hiQ
                    (Nat.pow_le_pow_right (by norm_num) hp1)))).mono_depth
              have hhigh := ((hHigh X (BitSeq.ofNat (i * Q)) (n - 1) n (M + 1) (e + 1) hX₁
                (ultConst_bounded_ofNat (i * Q) n M e)).apply (r := 2 * m) (D := e + 24)
                (by omega) (length_uaddHighLaw_hyps _ _ _ hnm) (hz.append hzC)).mono_bounds
                le_rfl (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)
              have hcar : Realizes _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                  ([carry X (BitSeq.ofNat (i * Q)) n] ⟹ []) :=
                hhigh.right.zeroSeqs_bit (show n - 1 + 1 ≤ n by omega) (Nat.lt_succ_self n)
              /-- The rank of $X'$ is $i+b$. Lower comparison: translation by $iQ$ of
              $X<_n\underline{bQ}$, which is false in the rank $b$. -/
              have h3 := ((hAdd X (b * Q) (i * Q) n M e hsum hX).apply (r := 1) (D := e + 24)
                (by omega) (le_refl _) (RealizesEach.single hcar)).mono_bounds le_rfl
                (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)
              have hu' := h3.iff_mp.ultConst_mt hu
              have hG' : Realizes _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                  ([] ⟹ [geC (uadd X (BitSeq.ofNat (i * Q))) ((i + b) * Q) n]) := (by
                rw [e1]
                exact Realizes.rank_geC_of_not_ult hsum hu' (bU' _).1
                  (by have := (bU' (b * Q + i * Q)).2; omega))
              /-- Upper comparison: translation by $iQ$ of $X<_n\underline{(b+1)Q}$, which is
              true in the rank $b$; if $(i+b+1)Q\ge2^n$ the comparison is the formula
              $\bot$. -/
              have hG1' : Realizes _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                  ([geC (uadd X (BitSeq.ofNat (i * Q))) ((i + b + 1) * Q) n] ⟹ []) :=
                Realizes.count_dichotomy ((i + b + 1) * Q < 2 ^ n)
                  (fun h4 => by
                    have e2 : (i + b + 1) * Q = (b + 1) * Q + i * Q := by ring
                    have hb1 : (b + 1) * Q < 2 ^ n := by omega
                    have hsum' : (b + 1) * Q + i * Q < 2 ^ n := by omega
                    have hu1 := hG1.rank_ult_of_not_geC hb1 (bU _).1
                    have h3' := ((hAdd X ((b + 1) * Q) (i * Q) n M e hsum' hX).apply (r := 1)
                      (D := e + 24) (by omega) (le_refl _)
                      (RealizesEach.single hcar)).mono_bounds le_rfl
                      (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)
                    have hu1' := hu1.ultConst_mp h3'.iff_mpr
                    rw [e2]
                    exact Realizes.rank_not_geC_of_ult hsum' hu1' (bU' _).1
                      (by have := (bU' ((b + 1) * Q + i * Q)).2; omega))
                  (fun h4 => (Realizes.rank_not_geC_of_le (not_lt.1 h4)).mono_depth (by omega))
              have hr' : Realizes _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                  ([] ⟹ [rankIs Q n (uadd X (BitSeq.ofNat (i * Q))) (i + b)]) :=
                Realizes.rank_intro hG' hG1' (bR' (i + b)).1 ((bR' (i + b)).2.trans (by omega))
              /-- The two reductions in their ranks, and the translation of the difference by
              the constant $iQ$: $X'-\underline{(i+b)Q}\equiv_nX-\underline{bQ}$. -/
              have h5 : RealizesEach _ (insert ([] ⟹ [rankIs Q n X b]) H) (e + 24) _
                  (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat (i * Q))))
                    (usub (uadd X (BitSeq.ofNat (i * Q))) (BitSeq.ofNat ((i + b) * Q))) n) :=
                (hC (uadd X (BitSeq.ofNat (i * Q))) (i + b) _ _ bX').apply (r := 1)
                  (by omega) (le_refl _) (RealizesEach.single hr')
              have h6 := (hC X b M e hX).apply (r := 1) (D := e + 24) (by omega) (le_refl _)
                (RealizesEach.single hr)
              have h7 := (hTr (insert ([] ⟹ [rankIs Q n X b]) H) X (b * Q) (i * Q) n M e
                hX).mono_bounds (show e + 19 ≤ e + 24 by omega) (polyBound_mono hnm le_rfl)
              rw [e1] at h5
              exact h5.eqSeqs_trans (h7.eqSeqs_trans h6.eqSeqs_symm))
            (fun hge => by
              /-- A rank with $bQ\ge2^{n-1}$ is contradictory. -/
              have hemp := Realizes.rank_high_contra hG
                (fun h2 => (((hLow X (n - 1) (b * Q) n M e (not_lt.1 hge) h2 hX).apply (r := m)
                  (by omega) (length_ultConstLowLaw_hyps X _ _ hnm) hz).mono_bounds le_rfl
                  (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)).head)
                (bU _).1 (by omega)
              exact RealizesEach.eqSeqs (X := umodC Q n (uadd X (BitSeq.ofNat (i * Q))))
                (Y := umodC Q n X) (n := n) fun j _ =>
                  RealizesEach.iffSeqs_of_empty hemp
                    (M := indUmodCSize m (12 * (M + 1 + 1) * m ^ 2 + 1) +
                      indUmodCSize m (M + 1))
                    (bdd_mono (bC' j)) (bdd_mono (bC j)))
      have fin := RealizesEach.by_cases_oneHot (rankIs Q n X) hone hcase (Nat.succ_pos _)
        (show 2 ^ n / Q + 1 ≤ m + 1 by omega) (fun r _ => (bR r).1)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umodAddMulLaw.pack`. -/
def umodAddMulLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (Q n : ℕ)
    (X : BitSeq V) (i : ℕ) :
    List (Derivation V) :=
  (umodAddMulLaw.pack τ κ).1 V Q n X i

/-- `umodAddMulLaw_derivable` with the generator named. -/
@[blueprint "uni:umodaddmullaw-realized"
  (statement := /-- The statement `umodAddMulLaw\_derivable` of the library with its derivations
    named: the generator of this pack, a function of the data of the statement and not of its
    bounds, realizes it, relative to the generators that are its parameters. -/)]
theorem umodAddMulLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X : BitSeq V) (i M e : ℕ),
      1 ≤ Q → 1 ≤ n → i * Q < 2 ^ (n - 1) → BitSeq.Bounded X n M e →
        (umodAddMulLaw Q n X i).Realized (umodAddMulLaw.gen τ κ V Q n X i) (e + 24)
          (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) :=
  (umodAddMulLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umodAddMulLaw_derivable`, from the pack. -/
theorem umodAddMulLaw' : type_of% @TC0SubExp.ArithImpl.umodAddMulLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umodAddMulLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V Q n X i M e h1 h2 h3 h4
  exact (hc Q n X i M e h1 h2 h3 h4).derivable

/-- `umodAddLaw_derivable` (`ArithImpl/ModLawsOrder.lean`) with the derivations named: a pack with a
constant in front. The proof is the proof of the library, ported. -/
def umodAddLaw.pack (τ : TautFam) (κ : CarryFam.{u}) :
    {ρ : (V : Type u) → [DecidableEq V] → ℕ → ℕ → BitSeq V → BitSeq V → List (Derivation V) //
      (∀ q, IsTautGen (τ q)) → IsCarryRecGen κ →
      ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X Y : BitSeq V) (M e : ℕ),
        1 ≤ Q → 2 ≤ n → BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
          (umodAddLaw Q n X Y).Realized (ρ V Q n X Y) (e + 44)
            (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c)} :=
  ⟨_, fun hτ hκ => by
    obtain ⟨cO, hOne⟩ := rankOneHotLaw_realized hτ
    obtain ⟨cC, hCase⟩ := umodCaseLaw_realized hτ
    obtain ⟨cS, hSub⟩ := usubAddLaw_realized hτ hκ
    obtain ⟨cL, hLow⟩ := ultConstLowLaw_realized hτ
    obtain ⟨cH, hHigh⟩ := uaddHighLaw_realized hτ hκ
    obtain ⟨cG, hCongr⟩ := uaddCongr_realizesEach hτ hκ
    obtain ⟨cI, hInter⟩ := uaddInterchangeLaw_realized hτ hκ
    obtain ⟨cN, hNat⟩ := ofNatAddLaw_realized
    obtain ⟨cM, hMul⟩ := umodAddMulLaw_realized hτ hκ
    obtain ⟨cR, hR⟩ := ultConst_borrowRec_realizesEach hτ
    refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} _ Q n X Y M e hQ hn hX hY => ?main⟩
    case main =>
      obtain ⟨m, hm⟩ : ∃ m, m = n + 2 ^ n / Q := ⟨_, rfl⟩
      have hOX := hOne Q n X M e hQ hX
      have hOY := hOne Q n Y M e hQ hY
      have hC : ∀ (Z : BitSeq V) (j : ℕ), BitSeq.Bounded Z n M e →
          (umodCaseLaw Q n Z j).Realized (umodCaseLaw.gen τ V Q n Z j) (e + 14)
            (cC * ((m + 1) * (M + 1)) ^ cC) :=
        fun Z j hZ => by
          rw [hm]
          exact hCase Q n Z j M e hQ hZ
      have hMu : ∀ (Z : BitSeq V) (j M' e' : ℕ), j * Q < 2 ^ (n - 1) → BitSeq.Bounded Z n M' e' →
          (umodAddMulLaw Q n Z j).Realized (umodAddMulLaw.gen τ κ V Q n Z j) (e' + 24)
            (cM * ((m + 1) * (M' + 1)) ^ cM) :=
        fun Z j M' e' hj hZ => by
          rw [hm]
          exact hMul Q n Z j M' e' hQ (by omega) hj hZ
      rw [← hm] at hOX hOY ⊢
      refine Law.Realized.of_le ?core le_rfl (hc m M)
      have hnm : n ≤ m := hm ▸ Nat.le_add_right _ _
      have hKm : 2 ^ n / Q ≤ m := hm ▸ Nat.le_add_left _ _
      have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n :=
        Nat.two_pow_pred_add_two_pow_pred (by omega)
      have h2n' : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
        have h := Nat.two_pow_pred_add_two_pow_pred (w := n - 1) (by omega)
        rwa [show n - 1 - 1 = n - 2 by omega] at h
      /-- Flat case distinction over the ranks $(b,b')$ of $X$ and $Y$. Notation in a case:
      $X_0=[X]^n_Q$, $Y_0=[Y]^n_Q$, $Z=X_0+Y_0$. Depth $e+43$ (the interchange law at operands
      of depth $e+11$; "multiples of the modulus" at the operand $Z$ of depth $e+18$, as
      stated: $e+42$). -/
      let H : Set (Sequent V) := {H | H ∈ (umodAddLaw Q n X Y).hyps}
      /-- Bounds of sums and of constants at the horizon $m$; congruence of the sum with sizes
      at the horizon $m$. -/
      have bAdd : ∀ {A B : BitSeq V} {M' e' : ℕ}, BitSeq.Bounded A n M' e' →
          BitSeq.Bounded B n M' e' →
          BitSeq.Bounded (uadd A B) n (12 * (M' + 1) * m ^ 2) (e' + 7) := fun hA hB =>
        (bounded_uadd hA hB).mono le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm 2))
          le_rfl
      have bConst : ∀ (c M' e' : ℕ), 1 ≤ M' → 1 ≤ e' →
          BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n M' e' := fun c M' e' h1 h2 i _ =>
        bdd_mono (tallyVal_ofNat_bdd c i)
      have hCg : ∀ (hyps' : Set (Sequent V)) (A A' B B' : BitSeq V) (M' e' : ℕ) {s₁ s₂ : ℕ}
          {π₁ π₂ : List (Derivation V)},
          BitSeq.Bounded A n M' e' → BitSeq.Bounded A' n M' e' → BitSeq.Bounded B n M' e' →
          BitSeq.Bounded B' n M' e' → e' + 15 ≤ e + 44 →
          RealizesEach π₁ hyps' (e + 44) s₁ (BitSeq.eqSeqs A A' n) →
          RealizesEach π₂ hyps' (e + 44) s₂ (BitSeq.eqSeqs B B' n) →
          RealizesEach (uaddCongr.gen τ κ V A A' B B' n π₁ π₂) hyps' (e + 44)
            (4 * m * (s₁ + s₂) + cG * ((m + 1) * (M' + 1)) ^ cG)
            (BitSeq.eqSeqs (uadd A B) (uadd A' B') n) :=
        fun hyps' A A' B B' M' e' s₁ s₂ π₁ π₂ hA hA' hB hB' hd h₁ h₂ =>
          (hCongr hyps' A A' B B' n M' e' (e + 44) s₁ s₂ hA hA' hB hB' hd h₁ h₂).mono_bounds
            le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hnm))
              (polyBound_mono hnm le_rfl))
      /-- One step downwards: without a borrow into the position $i+1$ of $Z-\underline c$, with
      $Z_i$ false and the bit $i$ of $c$ equal to $0$, there is no borrow into $i$ and the bit
      $i$ of the difference is false. -/
      have hdown : ∀ (hyps' : Set (Sequent V)) (Z : BitSeq V) (c i : ℕ), BitSeq.Bounded Z n M e →
          i < n → c.testBit i = false → ∀ {s₁ s₂ : ℕ} {π₁ π₂ : Derivation V},
          Realizes π₁ hyps' (e + 44) s₁ ([Z i] ⟹ []) →
          Realizes π₂ hyps' (e + 44) s₂ ([borrow Z (BitSeq.ofNat c) (i + 1)] ⟹ []) →
          RealizesEach _ hyps' (e + 44) _
            [[borrow Z (BitSeq.ofNat c) i] ⟹ [], [usub Z (BitSeq.ofNat c) i] ⟹ []] :=
        fun hyps' Z c i hZ hi hb s₁ s₂ π₁ π₂ hx hβ => by
          have hZ₁ : BitSeq.Bounded Z n (M + 1) (e + 1) := hZ.mono_bdd
          have hc₁ := ultConst_bounded_ofNat (V := V) c n M e
          exact Law.realizes_step_of_abstract (hτ _) _ usubDownLaw_valid (k := 6) (by decide) _
            (usubDownLaw_subst (Z i) ((BitSeq.ofNat c : BitSeq V) i)
              (borrow Z (BitSeq.ofNat c) i) (borrow Z (BitSeq.ofNat c) (i + 1)))
            (M := M + 1 + carrySize m (M + 1 + 1)) (e := e + 1 + 4)
            (fun v => ⟨(ultZeroStep_atoms hZ₁ hc₁ hi v).1.trans
              (Nat.add_le_add_left (rank_carrySize_mono hnm _) _),
              (ultZeroStep_atoms hZ₁ hc₁ hi v).2⟩)
            (by omega)
            (((hR hyps' Z (BitSeq.ofNat c) n M e i hZ hc₁ hi).mono_bounds (by omega)
              (polyBound_mono hnm le_rfl)).append
              (RealizesEach.cons (tallyVal_ofNat_false_realizes hb).mono_depth
                (RealizesEach.cons hx (RealizesEach.single hβ))))
      /-- A rank $b$ of $Z\in\{X,Y\}$ with $bQ\ge2^{n-2}$ is contradictory (bit length). -/
      have hrefute : ∀ (hyps' : Set (Sequent V)) (Z : BitSeq V) (b : ℕ),
          BitSeq.Bounded Z n M e → ∀ {s₁ s₂ : ℕ} {π₁ : Derivation V} {πs₂ : List (Derivation V)},
          Realizes π₁ hyps' (e + 44) s₁ ([] ⟹ [rankIs Q n Z b]) →
          RealizesEach πs₂ hyps' (e + 44) s₂ (BitSeq.zeroSeqs Z (n - 2) n) →
          ¬b * Q < 2 ^ (n - 2) → Realizes _ hyps' (e + 44) _ ([] ⟹ []) :=
        fun hyps' Z b hZ s₁ s₂ π₁ πs₂ hr hz hge =>
          Realizes.rank_high_contra (hr.rank_left (rank_rankIs_bdd hZ hnm Q b).1)
            (fun h2 => (((hLow Z (n - 2) (b * Q) n M e (not_lt.1 hge) h2 hZ).apply (r := m)
              (by omega) (length_ultConstLowLaw_hyps Z _ _ hnm) hz).mono_bounds le_rfl
              (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)).head)
            (rank_ult_bdd hZ hnm _).1 (by omega)
      /-- One operand $Z\in\{X,Y\}$ in a rank $b$ with $bQ<2^{n-2}$, with $Z_0=[Z]^n_Q$:
      $Z_0+\underline{bQ}\equiv_nZ$ (the reduction in the rank, $(Z-\underline{bQ})+
      \underline{bQ}\equiv_nZ$, congruence of the sum), and the bits $n-2,n-1$ of $Z_0$ are
      false (two steps downwards from the false borrow out of $Z-\underline{bQ}$). -/
      have hside : ∀ (hyps' : Set (Sequent V)) (Z : BitSeq V) (b : ℕ), BitSeq.Bounded Z n M e →
          ∀ {s₁ s₂ : ℕ} {π₁ : Derivation V} {πs₂ : List (Derivation V)},
          Realizes π₁ hyps' (e + 44) s₁ ([] ⟹ [rankIs Q n Z b]) →
          RealizesEach πs₂ hyps' (e + 44) s₂ (BitSeq.zeroSeqs Z (n - 2) n) →
          b * Q < 2 ^ (n - 2) →
          RealizesEach _ hyps' (e + 44) _
              (BitSeq.eqSeqs (uadd (umodC Q n Z) (BitSeq.ofNat (b * Q))) Z n) ∧
            RealizesEach _ hyps' (e + 44) _ (BitSeq.zeroSeqs (umodC Q n Z) (n - 2) n) :=
        fun hyps' Z b hZ s₁ s₂ π₁ πs₂ hr hz hb => by
          have hZ₁ : BitSeq.Bounded Z n (M + 1) (e + 1) := hZ.mono_bdd
          have hbn : b * Q < 2 ^ n := by omega
          have bZ₀ : BitSeq.Bounded (umodC Q n Z) n (indUmodCSize m (M + 1)) (e + 1 + 10) :=
            fun j _ => size_depth_umodC_le (Q := Q) hZ₁ (Nat.succ_pos M) (Nat.succ_pos e) hnm
              hKm j
          have bD := rank_usub_bounded hZ hnm (b * Q)
          have hG := hr.rank_left (rank_rankIs_bdd hZ hnm Q b).1
          have hu := hG.rank_not_ult_of_geC hbn (rank_ult_bdd hZ hnm _).1
          have h1 : RealizesEach _ hyps' (e + 44) _
              (BitSeq.eqSeqs (umodC Q n Z) (usub Z (BitSeq.ofNat (b * Q))) n) :=
            (hC Z b hZ).apply (r := 1) (by omega) (le_refl _) (RealizesEach.single hr)
          have h2 := ((hSub Z (BitSeq.ofNat (b * Q)) n (M + 1) (e + 1) hZ₁
            (ultConst_bounded_ofNat (b * Q) n M e)).apply_nil (hyps := hyps') rfl).mono_bounds
            (show e + 1 + 23 ≤ e + 44 by omega) (polyBound_mono hnm le_rfl)
          have bc := bConst (b * Q) (indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2 + 1)
            (e + 1 + 10) (by omega) (by omega)
          have h3 := (hCg hyps' (umodC Q n Z) (usub Z (BitSeq.ofNat (b * Q)))
            (BitSeq.ofNat (b * Q)) (BitSeq.ofNat (b * Q))
            (indUmodCSize m (M + 1) + 12 * (M + 1 + 1) * m ^ 2 + 1) (e + 1 + 10) bZ₀.mono_bdd
            bD.mono_bdd bc bc (by omega) h1
            (RealizesEach.eqSeqs_refl bc).mono_depth).eqSeqs_trans h2.left
          have hbit : ∀ p, n - 2 ≤ p → (b * Q).testBit p = false := fun p hp =>
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb
              (Nat.pow_le_pow_right (by norm_num) hp))
          have hβ1 : Realizes _ hyps' (e + 44) _
              ([borrow Z (BitSeq.ofNat (b * Q)) (n - 1 + 1)] ⟹ []) := (by
            rw [show n - 1 + 1 = n by omega]
            exact hu)
          have d1 := hdown hyps' Z (b * Q) (n - 1) hZ (by omega) (hbit _ (by omega))
            (hz.zeroSeqs_bit (by omega) (by omega)) hβ1
          have hβ2 : Realizes _ hyps' (e + 44) _
              ([borrow Z (BitSeq.ofNat (b * Q)) (n - 2 + 1)] ⟹ []) := (by
            rw [show n - 2 + 1 = n - 1 by omega]
            exact d1.head)
          have d2 := hdown hyps' Z (b * Q) (n - 2) hZ (by omega) (hbit _ le_rfl)
            (hz.zeroSeqs_bit le_rfl (by omega)) hβ2
          have hDz : RealizesEach _ hyps' (e + 44) _
              (BitSeq.zeroSeqs (usub Z (BitSeq.ofNat (b * Q))) (n - 2) n) :=
            RealizesEach.zeroSeqs fun p hp1 hp2 => Realizes.count_dichotomy (p = n - 1)
              (fun h => d1.tail.head.of_eq (by rw [h]))
              (fun h => d2.tail.head.of_eq (by rw [show p = n - 2 by omega]))
          exact ⟨h3, h1.zeroSeqs_of_eqSeqs_zeroSeqs hDz⟩
      have bRX := fun j => rank_rankIs_bdd hX hnm Q j
      have bRY := fun j => rank_rankIs_bdd hY hnm Q j
      have bX₀ : BitSeq.Bounded (umodC Q n X) n (indUmodCSize m (M + 1)) (e + 1 + 10) :=
        fun j _ => size_depth_umodC_le (Q := Q) (hX.mono_bdd : BitSeq.Bounded X n (M + 1) (e + 1))
          (Nat.succ_pos M) (Nat.succ_pos e) hnm hKm j
      have bY₀ : BitSeq.Bounded (umodC Q n Y) n (indUmodCSize m (M + 1)) (e + 1 + 10) :=
        fun j _ => size_depth_umodC_le (Q := Q) (hY.mono_bdd : BitSeq.Bounded Y n (M + 1) (e + 1))
          (Nat.succ_pos M) (Nat.succ_pos e) hnm hKm j
      have bZ := bAdd bX₀ bY₀
      have bXY := bAdd hX hY
      have bL := fun j => size_depth_umodC_le (Q := Q)
        (bXY.mono_bdd : BitSeq.Bounded (uadd X Y) n (12 * (M + 1) * m ^ 2 + 1) (e + 7 + 1))
        (Nat.succ_pos _) (Nat.succ_pos _) hnm hKm j
      have bRt := fun j => size_depth_umodC_le (Q := Q)
        (bZ.mono_bdd : BitSeq.Bounded (uadd (umodC Q n X) (umodC Q n Y)) n
          (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 1) (e + 1 + 10 + 7))
        (Nat.succ_pos _) (by omega) hnm hKm j
      have honeX : RealizesEach _ H (e + 44) _ (oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)) :=
        (hOX.apply_nil rfl).mono_depth
      have honeY : RealizesEach _ H (e + 44) _ (oneHotSeqs (rankIs Q n Y) (2 ^ n / Q + 1)) :=
        (hOY.apply_nil rfl).mono_depth
      have hcase : ∀ b < 2 ^ n / Q + 1, ∀ b' < 2 ^ n / Q + 1,
          RealizesEach _ (insert ([] ⟹ [rankIs Q n Y b']) (insert ([] ⟹ [rankIs Q n X b]) H))
            (e + 44) _
            (BitSeq.eqSeqs (umodC Q n (uadd X Y))
              (umodC Q n (uadd (umodC Q n X) (umodC Q n Y))) n) := fun b _ b' _ => by
        let H'' : Set (Sequent V) :=
          insert ([] ⟹ [rankIs Q n Y b']) (insert ([] ⟹ [rankIs Q n X b]) H)
        have hrX : Realizes _ H'' (e + 44) (2 * carrySize m (M + 1) + 5) ([] ⟹ [rankIs Q n X b]) :=
          Realizes.hyp_le (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
            (by have := (bRX b).2; seq_arith) (by have := (bRX b).1; seq_arith)
        have hrY : Realizes _ H'' (e + 44) (2 * carrySize m (M + 1) + 5)
            ([] ⟹ [rankIs Q n Y b']) :=
          Realizes.hyp_le (Set.mem_insert _ _) (by have := (bRY b').2; seq_arith)
            (by have := (bRY b').1; seq_arith)
        have hzX : RealizesEach _ H'' (e + 44) _ (BitSeq.zeroSeqs X (n - 2) n) :=
          (RealizesEach.zeroSeqs_of_hyps
            (fun _ hP => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (List.mem_append_left _ hP))) (fun i _ hb => hX i hb)).mono_depth
        have hzY : RealizesEach _ H'' (e + 44) _ (BitSeq.zeroSeqs Y (n - 2) n) :=
          (RealizesEach.zeroSeqs_of_hyps
            (fun _ hP => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (List.mem_append_right _ hP))) (fun i _ hb => hY i hb)).mono_depth
        exact RealizesEach.count_dichotomy (b * Q < 2 ^ (n - 2) ∧ b' * Q < 2 ^ (n - 2))
          (fun hbb => by
            obtain ⟨hb, hb'⟩ := hbb
            obtain ⟨hX3, hX0z⟩ := hside H'' X b hX hrX hzX hb
            obtain ⟨hY3, hY0z⟩ := hside H'' Y b' hY hrY hzY hb'
            have e3 : (b + b') * Q = b * Q + b' * Q := Nat.add_mul _ _ _
            have hjj : (b + b') * Q < 2 ^ (n - 1) := by omega
            /-- 2. $X+Y\equiv_n(X_0+\underline{bQ})+(Y_0+\underline{b'Q})\equiv_n
            Z+(\underline{bQ}+\underline{b'Q})\equiv_nZ+\underline{bQ+b'Q}$: congruence,
            interchange, addition of constants. -/
            have t1 := hCg H'' X (uadd (umodC Q n X) (BitSeq.ofNat (b * Q))) Y
              (uadd (umodC Q n Y) (BitSeq.ofNat (b' * Q)))
              (M + 12 * (indUmodCSize m (M + 1) + 1 + 1) * m ^ 2) (e + 1 + 10 + 1 + 7)
              hX.mono_bdd (rank_uadd_bounded bX₀ hnm (b * Q)).mono_bdd hY.mono_bdd
              (rank_uadd_bounded bY₀ hnm (b' * Q)).mono_bdd (by omega) hX3.eqSeqs_symm
              hY3.eqSeqs_symm
            have t2 := ((hInter (umodC Q n X) (BitSeq.ofNat (b * Q)) (umodC Q n Y)
              (BitSeq.ofNat (b' * Q)) n (indUmodCSize m (M + 1) + 1) (e + 1 + 10) bX₀.mono_bdd
              (bConst _ _ _ (by omega) (by omega)) bY₀.mono_bdd
              (bConst _ _ _ (by omega) (by omega))).apply_nil (hyps := H'') rfl).mono_bounds
              (show e + 1 + 10 + 32 ≤ e + 44 by omega) (polyBound_mono hnm le_rfl)
            have t3c := (((hNat V (b * Q) (b' * Q) n).apply_nil (hyps := H'')
              rfl).left).mono_bounds (show 10 ≤ e + 44 by omega)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hnm 1) _))
            have bcc := bAdd (bConst (b * Q) 1 1 le_rfl le_rfl) (bConst (b' * Q) 1 1 le_rfl le_rfl)
            have t3 := hCg H'' (uadd (umodC Q n X) (umodC Q n Y))
              (uadd (umodC Q n X) (umodC Q n Y))
              (uadd (BitSeq.ofNat (b * Q)) (BitSeq.ofNat (b' * Q)))
              (BitSeq.ofNat (b * Q + b' * Q))
              (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 12 * (1 + 1) * m ^ 2 + 1)
              (e + 1 + 10 + 7) bZ.mono_bdd bZ.mono_bdd bcc.mono_bdd
              (bConst _ _ _ (by omega) (by omega)) (by omega)
              (RealizesEach.eqSeqs_refl (bZ.mono_bdd : BitSeq.Bounded
                (uadd (umodC Q n X) (umodC Q n Y)) n
                (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 12 * (1 + 1) * m ^ 2 + 1)
                (e + 1 + 10 + 7))).mono_depth t3c
            have tsum := t1.eqSeqs_trans (t2.eqSeqs_trans t3)
            /-- 3. Congruence of the reduction in its operand. -/
            have h3 := RealizesEach.umodC_congr Q (n' := n) (m := m)
              (M := 12 * (M + 1) * m ^ 2 +
                12 * (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 1 + 1) * m ^ 2)
              (e := e + 1 + 10 + 7 + 1 + 7) tsum bXY.mono_bdd
              (rank_uadd_bounded bZ hnm (b * Q + b' * Q)).mono_bdd hnm hKm (by omega)
            /-- 4. The multiple $(b+b')Q$ does not change the remainder of $Z$: the bit $n-1$
            of $Z$ is false because the bits $n-2,n-1$ of $X_0,Y_0$ are. -/
            have hZz : RealizesEach _ H'' (e + 44) _
                (BitSeq.zeroSeqs (uadd (umodC Q n X) (umodC Q n Y)) (n - 1) n) :=
              ((((hHigh (umodC Q n X) (umodC Q n Y) (n - 2) n _ _ bX₀ bY₀).apply (r := 2 * m)
                (by omega) (length_uaddHighLaw_hyps _ _ _ hnm)
                (hX0z.append hY0z)).mono_bounds le_rfl
                (Nat.add_le_add_left (polyBound_mono hnm le_rfl) _)).left).zeroSeqs_mono
                (by omega) le_rfl
            have h4 : RealizesEach _ H'' (e + 44) _
                (BitSeq.eqSeqs
                  (umodC Q n (uadd (uadd (umodC Q n X) (umodC Q n Y))
                    (BitSeq.ofNat ((b + b') * Q))))
                  (umodC Q n (uadd (umodC Q n X) (umodC Q n Y))) n) :=
              (hMu (uadd (umodC Q n X) (umodC Q n Y)) (b + b') _ _ hjj bZ).apply (r := 1)
                (by omega) (length_umodAddMulLaw_hyps Q n _ _) hZz
            rw [e3] at h4
            exact h3.eqSeqs_trans h4)
          (fun hbb => by
            /-- A rank with $bQ\ge2^{n-2}$ or $b'Q\ge2^{n-2}$ is contradictory. -/
            have hemp := Realizes.count_dichotomy (b * Q < 2 ^ (n - 2))
              (fun hb => hrefute H'' Y b' hY hrY hzY fun hb' => hbb ⟨hb, hb'⟩)
              (fun hb => hrefute H'' X b hX hrX hzX hb)
            exact RealizesEach.eqSeqs (X := umodC Q n (uadd X Y))
              (Y := umodC Q n (uadd (umodC Q n X) (umodC Q n Y))) (n := n) fun j _ =>
                RealizesEach.iffSeqs_of_empty hemp
                  (M := indUmodCSize m (12 * (M + 1) * m ^ 2 + 1) +
                    indUmodCSize m (12 * (indUmodCSize m (M + 1) + 1) * m ^ 2 + 1))
                  (bdd_mono (bL j)) (bdd_mono (bRt j)))
      have fin := RealizesEach.by_cases_oneHot₂ (rankIs Q n X) (rankIs Q n Y) honeX honeY hcase
        (Nat.succ_pos _) (Nat.succ_pos _) (show 2 ^ n / Q + 1 ≤ m + 1 by omega)
        (show 2 ^ n / Q + 1 ≤ m + 1 by omega) (fun r _ => (bRX r).1) (fun r _ => (bRY r).1)
      exact fin
    case hf => poly_bdd⟩

/-- The generator of `umodAddLaw.pack`. -/
def umodAddLaw.gen (τ : TautFam) (κ : CarryFam.{u}) (V : Type u) [DecidableEq V] (Q n : ℕ)
    (X Y : BitSeq V) :
    List (Derivation V) :=
  (umodAddLaw.pack τ κ).1 V Q n X Y

/-- `umodAddLaw_derivable` with the generator named. -/
@[blueprint "uni:umodaddlaw-realized"
  (statement := /-- The statement `umodAddLaw\_derivable` of the library with its derivations named:
    the generator of this pack, a function of the data of the statement and not of its bounds,
    realizes it, relative to the generators that are its parameters. -/)]
theorem umodAddLaw_realized {τ : TautFam} {κ : CarryFam.{u}} (hτ : ∀ q, IsTautGen (τ q))
    (hκ : IsCarryRecGen κ) :
    ∃ c : ℕ, ∀ {V : Type u} [DecidableEq V] (Q n : ℕ) (X Y : BitSeq V) (M e : ℕ),
      1 ≤ Q → 2 ≤ n → BitSeq.Bounded X n M e → BitSeq.Bounded Y n M e →
        (umodAddLaw Q n X Y).Realized (umodAddLaw.gen τ κ V Q n X Y) (e + 44)
          (c * ((n + 2 ^ n / Q + 1) * (M + 1)) ^ c) :=
  (umodAddLaw.pack τ κ).2 hτ hκ

/-- The statement of the library, `umodAddLaw_derivable`, from the pack. -/
theorem umodAddLaw' : type_of% @TC0SubExp.ArithImpl.umodAddLaw_derivable.{u} := by
  classical
  obtain ⟨_, hτ⟩ := exists_tautFam
  obtain ⟨_, hκ⟩ := exists_isCarryRecGen.{u}
  obtain ⟨c, hc⟩ := umodAddLaw_realized hτ hκ
  refine ⟨c, ?_⟩
  intro V Q n X Y M e h1 h2 h3 h4
  exact (hc Q n X Y M e h1 h2 h3 h4).derivable

end ArithImpl

end TC0SubExp
