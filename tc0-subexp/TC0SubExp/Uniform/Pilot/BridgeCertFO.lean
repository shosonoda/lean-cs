import TC0SubExp.Uniform.Pilot.BridgeCertFOExpr

/-!
# The machine model is a model for first-order certificates (stage U4, part P1)

The instance `Bridge.certFOModel : PolyTimeCertFOModel` (`Pilot/CertFOModel.lean`) over the
machine model for formulas (`Bridge.formulaModel`).

* Integers: the port's binary encoding (sign and binary digits of the absolute value) and its
  arithmetic (`Groundwork.PolyT.negZ`, `addZ`, `mulZ`, `decide_ltZ`); the conversions to and
  from unary numbers through the length of a unary word and the binary digits.
* Expressions: token words of formulas over leaves (`Pilot/BridgeCertFOExpr.lean`).
* Atoms, raw axioms and steps are encoded as their shapes, judgements as the pair of their
  sides; so the destructors and their inverses are the identity on words
  (`Groundwork.PolyT.of_wd`), and equality is equality of shapes.
* `decEq`: every code of the model carries a polynomial-time equality test.
-/

-- The codes of the shapes of raw axioms (a sum of 24 summands) are large instance problems.
set_option synthInstance.maxSize 10000

namespace TC0SubExp

open Groundwork Formula CertFO
open Groundwork.PolyT (EqT)

namespace Bridge

variable {W : Type}

/-! ### Encodings: atoms, judgements, axioms and steps as their shapes -/

/-- An atom is encoded as its shape. -/
instance instEncFAtom [Enc W] : Enc (FAtom W) := ⟨fun P => Enc.toV P.dest⟩

/-- A judgement is encoded as the pair of its sides. -/
instance instEncFJudgement [Enc W] : Enc (FJudgement W) := ⟨fun J => Enc.toV (J.ante, J.succ)⟩

/-- A raw axiom is encoded as its shape. -/
instance instEncFAxiom [Enc W] : Enc (FAxiom W) := ⟨fun a => Enc.toV a.dest⟩

/-- A step is encoded as its shape. -/
instance instEncFStep [Enc W] : Enc (FStep W) := ⟨fun s => Enc.toV s.dest⟩

/-- An equality test through an injective map that keeps the words. -/
theorem eqT_of_wd {β γ : Type} [Enc β] [Enc γ] [DecidableEq β] [DecidableEq γ] [EqT γ]
    (f : β → γ) (hf : Function.Injective f) (hw : ∀ x, wd (f x) = wd x) : EqT β := by
  have h1 : PolyT (fun p : β × β => f p.1) :=
    PolyT.of_wd (PolyT.fst (f := fun p : β × β => p) PolyT.id') id (fun _ => rfl)
      (fun p => hw p.1)
  have h2 : PolyT (fun p : β × β => f p.2) :=
    PolyT.of_wd (PolyT.snd (f := fun p : β × β => p) PolyT.id') id (fun _ => rfl)
      (fun p => hw p.2)
  exact ⟨(PolyT.decide_eq h1 h2).congr fun p =>
    decide_eq_decide.2 ⟨fun h => hf h, fun h => by rw [h]⟩⟩

/-- The equality test of atoms: equality of shapes. -/
instance instEqTFAtom [Enc W] [DecidableEq W] [EqT W] : EqT (FAtom W) :=
  eqT_of_wd FAtom.dest (Function.LeftInverse.injective FAtom.ofShape_dest) fun _ => rfl

/-! The equality instances of the shapes of raw axioms, one per suffix of the sum (the search
through the 24 summands at once fails). -/

/-- Decidable equality of the shapes of raw axioms from the constructor number 23 on. -/
instance instDecEqFAxiomShape23 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 22 on. -/
instance instDecEqFAxiomShape22 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 21 on. -/
instance instDecEqFAxiomShape21 [DecidableEq W] : DecidableEq (FExpr W ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 20 on. -/
instance instDecEqFAxiomShape20 [DecidableEq W] : DecidableEq ((List (FExpr W) × FExpr W) ⊕ FExpr W
      ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 19 on. -/
instance instDecEqFAxiomShape19 [DecidableEq W] : DecidableEq ((List (FExpr W) × FExpr W) ⊕ (List
      (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr
      W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 18 on. -/
instance instDecEqFAxiomShape18 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 17 on. -/
instance instDecEqFAxiomShape17 [DecidableEq W] : DecidableEq (FExpr W ⊕ (FExpr W × FExpr W × FExpr
      W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 16 on. -/
instance instDecEqFAxiomShape16 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W × FExpr W) ⊕
      FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 15 on. -/
instance instDecEqFAxiomShape15 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 14 on. -/
instance instDecEqFAxiomShape14 [DecidableEq W] : DecidableEq (FExpr W ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 13 on. -/
instance instDecEqFAxiomShape13 [DecidableEq W] : DecidableEq (FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr
      W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 12 on. -/
instance instDecEqFAxiomShape12 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W × FExpr W) ⊕
      FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 11 on. -/
instance instDecEqFAxiomShape11 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W)
      ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 10 on. -/
instance instDecEqFAxiomShape10 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 9 on. -/
instance instDecEqFAxiomShape9 [DecidableEq W] : DecidableEq ((List (FExpr W) × List (FExpr W)) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W
      ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr
      W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 8 on. -/
instance instDecEqFAxiomShape8 [DecidableEq W] : DecidableEq ((List (FExpr W) × List (FExpr W)) ⊕
      (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W)
      ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 7 on. -/
instance instDecEqFAxiomShape7 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W × FExpr W × FExpr
      W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List
      (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 6 on. -/
instance instDecEqFAxiomShape6 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W × FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List
      (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W
      × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr
      W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 5 on. -/
instance instDecEqFAxiomShape5 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 4 on. -/
instance instDecEqFAxiomShape4 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W
      × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr
      W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 3 on. -/
instance instDecEqFAxiomShape3 [DecidableEq W] : DecidableEq ((FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List
      (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕
      FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 2 on. -/
instance instDecEqFAxiomShape2 [DecidableEq W] : DecidableEq (FExpr W ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr
      W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr
      W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- Decidable equality of the shapes of raw axioms from the constructor number 1 on. -/
instance instDecEqFAxiomShape1 [DecidableEq W] : DecidableEq ((List W × List (FAtom W) × List
      (FAtom W)) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕
      (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W)) :=
  fun a b => instDecidableEqSum a b

/-- The equality test of the shapes of raw axioms from the constructor number 23 on. -/
instance instEqTFAxiomShape23 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 22 on. -/
instance instEqTFAxiomShape22 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 21 on. -/
instance instEqTFAxiomShape21 [Enc W] [DecidableEq W] [EqT W] : EqT (FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 20 on. -/
instance instEqTFAxiomShape20 [Enc W] [DecidableEq W] [EqT W] : EqT ((List (FExpr W) × FExpr W) ⊕
      FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 19 on. -/
instance instEqTFAxiomShape19 [Enc W] [DecidableEq W] [EqT W] : EqT ((List (FExpr W) × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 18 on. -/
instance instEqTFAxiomShape18 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W × FExpr W)
      ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 17 on. -/
instance instEqTFAxiomShape17 [Enc W] [DecidableEq W] [EqT W] : EqT (FExpr W ⊕ (FExpr W × FExpr W ×
      FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 16 on. -/
instance instEqTFAxiomShape16 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W × FExpr W)
      ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 15 on. -/
instance instEqTFAxiomShape15 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 14 on. -/
instance instEqTFAxiomShape14 [Enc W] [DecidableEq W] [EqT W] : EqT (FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 13 on. -/
instance instEqTFAxiomShape13 [Enc W] [DecidableEq W] [EqT W] : EqT (FExpr W ⊕ FExpr W ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List
      (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 12 on. -/
instance instEqTFAxiomShape12 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W × FExpr W)
      ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr
      W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 11 on. -/
instance instEqTFAxiomShape11 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr
      W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 10 on. -/
instance instEqTFAxiomShape10 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr
      W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W)
      ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 9 on. -/
instance instEqTFAxiomShape9 [Enc W] [DecidableEq W] [EqT W] : EqT ((List (FExpr W) × List (FExpr
      W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕
      FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W
      × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 8 on. -/
instance instEqTFAxiomShape8 [Enc W] [DecidableEq W] [EqT W] : EqT ((List (FExpr W) × List (FExpr
      W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr
      W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr
      W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 7 on. -/
instance instEqTFAxiomShape7 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W × FExpr W ×
      FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List
      (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 6 on. -/
instance instEqTFAxiomShape6 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W × FExpr W ×
      FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕
      (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W)
      ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 5 on. -/
instance instEqTFAxiomShape5 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W ×
      FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 4 on. -/
instance instEqTFAxiomShape4 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W
      × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W
      × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr
      W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕
      (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 3 on. -/
instance instEqTFAxiomShape3 [Enc W] [DecidableEq W] [EqT W] : EqT ((FExpr W × FExpr W) ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr
      W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List
      (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕
      FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W
      × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 2 on. -/
instance instEqTFAxiomShape2 [Enc W] [DecidableEq W] [EqT W] : EqT (FExpr W ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr
      W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr
      W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕
      (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕
      FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W)) :=
  inferInstance

/-- The equality test of the shapes of raw axioms from the constructor number 1 on. -/
instance instEqTFAxiomShape1 [Enc W] [DecidableEq W] [EqT W] : EqT ((List W × List (FAtom W) × List
      (FAtom W)) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr
      W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W × FExpr W) ⊕
      (List (FExpr W) × List (FExpr W)) ⊕ (List (FExpr W) × List (FExpr W)) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ FExpr W ⊕ (FExpr W × FExpr W)
      ⊕ (FExpr W × FExpr W × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W × FExpr W) ⊕ (List (FExpr W) ×
      FExpr W) ⊕ (List (FExpr W) × FExpr W) ⊕ FExpr W ⊕ (FExpr W × FExpr W) ⊕ (FExpr W × FExpr W) ⊕
      (FExpr W × FExpr W)) :=
  inferInstance

section EqT

variable [Enc W] [DecidableEq W] [EqT W]

/-- The equality test of judgements: equality of the pairs of sides. -/
instance instEqTFJudgement : EqT (FJudgement W) :=
  eqT_of_wd (fun J : FJudgement W => (J.ante, J.succ))
    (fun J J' h => by cases J; cases J'; simp_all) fun _ => rfl

/-- The equality test of raw axioms: equality of shapes. -/
instance instEqTFAxiom : EqT (FAxiom W) :=
  eqT_of_wd FAxiom.dest (Function.LeftInverse.injective FAxiom.ofShape_dest) fun _ => rfl

/-- The equality test of steps: equality of shapes. -/
instance instEqTFStep : EqT (FStep W) :=
  eqT_of_wd FStep.dest (Function.LeftInverse.injective FStep.ofShape_dest) fun _ => rfl

end EqT

/-! ### Destructors and their inverses: the identity on words -/

section Shapes

variable [Enc W]

theorem polyT_atomDest : PolyT (FAtom.dest : FAtom W → FAtom.Shape W) :=
  PolyT.of_wd PolyT.id' FAtom.dest (fun _ => rfl) fun _ => rfl

theorem polyT_atomOfShape : PolyT (FAtom.ofShape : FAtom.Shape W → FAtom W) :=
  PolyT.of_wd PolyT.id' id (fun _ => rfl) fun s => by
    change wd (FAtom.ofShape s).dest = wd s
    rw [FAtom.dest_ofShape]

theorem polyT_judgementDest :
    PolyT (fun J : FJudgement W => (J.ante, J.succ)) :=
  PolyT.of_wd PolyT.id' (fun J : FJudgement W => (J.ante, J.succ)) (fun _ => rfl) fun _ => rfl

theorem polyT_judgementMk :
    PolyT (fun p : List (FAtom W) × List (FAtom W) => (⟨p.1, p.2⟩ : FJudgement W)) :=
  PolyT.of_wd PolyT.id' id (fun _ => rfl) fun _ => rfl

theorem polyT_axiomDest : PolyT (FAxiom.dest : FAxiom W → FAxiom.Shape W) :=
  PolyT.of_wd PolyT.id' FAxiom.dest (fun _ => rfl) fun _ => rfl

theorem polyT_axiomOfShape : PolyT (FAxiom.ofShape : FAxiom.Shape W → FAxiom W) :=
  PolyT.of_wd PolyT.id' id (fun _ => rfl) fun s => by
    change wd (FAxiom.ofShape s).dest = wd s
    rw [FAxiom.dest_ofShape]

theorem polyT_stepDest : PolyT (FStep.dest : FStep W → FStep.Shape W) :=
  PolyT.of_wd PolyT.id' FStep.dest (fun _ => rfl) fun _ => rfl

theorem polyT_stepOfShape : PolyT (FStep.ofShape : FStep.Shape W → FStep W) :=
  PolyT.of_wd PolyT.id' id (fun _ => rfl) fun s => by
    change wd (FStep.ofShape s).dest = wd s
    rw [FStep.dest_ofShape]

end Shapes

/-! ### Integers -/

/-- Field `intCast`: the length of the unary word, in binary. -/
theorem polyT_intCast : @PolyT ℕ ℤ unaryEnc _ (fun n => (n : ℤ)) := by
  have h : PolyT (fun l : List Unit => (l.length : ℤ)) := PolyT.natCast (PolyT.length PolyT.id')
  exact @PolyT.of_wd (List Unit) ℤ ℕ ℤ _ _ unaryEnc _ _ h _ (fun n => List.replicate n ())
    (fun _ => rfl) fun n => by simp

/-- Field `intSize`: the binary digits of the absolute value, each replaced by a unit. -/
theorem polyT_intSize : @PolyT ℤ ℕ _ unaryEnc (fun z => z.natAbs.size) := by
  refine (@unary_iff ℤ _ (fun z => z.natAbs.size)).2 ?_
  have h : PolyT (fun z : ℤ => z.natAbs.bits) :=
    PolyT.of_wd (PolyT.natAbs PolyT.id') id (fun _ => rfl) fun _ => rfl
  exact (PolyT.map (f := fun _ _ => ()) (PolyT.const ()) h).congr fun z => by
    rw [List.map_const', Nat.size_eq_bits_len]

/-- Field `intTestBit`: the position in binary, then the bit of the absolute value. -/
theorem polyT_intTestBit :
    @PolyT (ℤ × ℕ) Bool (@instEncProd ℤ ℕ _ unaryEnc) _ (fun p => p.1.natAbs.testBit p.2) := by
  let e : Enc (ℤ × ℕ) := @instEncProd ℤ ℕ _ unaryEnc
  have h2 : PolyT (fun p : ℤ × ℕ => List.replicate p.2 ()) :=
    unary_iff.1 (@PolyT.snd (ℤ × ℕ) ℤ ℕ e _ unaryEnc _ PolyT.id')
  have h1 : PolyT (fun p : ℤ × ℕ => p.1) := @PolyT.fst (ℤ × ℕ) ℤ ℕ e _ unaryEnc _ PolyT.id'
  exact (PolyT.testBit (PolyT.natAbs h1) (PolyT.length h2)).congr fun p => by simp

/-! ### The instance -/

/-- The codes of the first-order data in the machine model. -/
@[instance_reducible] noncomputable def certFOCodes : PolyTimeCertFOCodes where
  toPolyTimeFormulaModel := formulaModel
  codeInt := ECode.of ℤ
  codeFExpr := fun {W} w => letI := w.enc; letI := w.dec; letI := w.eqT; ECode.of (FExpr W)
  codeFAtom := fun {W} w => letI := w.enc; letI := w.dec; letI := w.eqT; ECode.of (FAtom W)
  codeFJudgement := fun {W} w =>
    letI := w.enc; letI := w.dec; letI := w.eqT; ECode.of (FJudgement W)
  codeFAxiom := fun {W} w => letI := w.enc; letI := w.dec; letI := w.eqT; ECode.of (FAxiom W)
  codeFStep := fun {W} w => letI := w.enc; letI := w.dec; letI := w.eqT; ECode.of (FStep W)

/-- **The machine model is a model for first-order certificates.** -/
@[instance_reducible, blueprint "uni:bridge-certfo-model"
  (statement := /-- The class of polynomial-time functions of the machine model is a model of
    polynomial-time computation for first-order certificates: integers are written in binary,
    first-order expressions as token words of formulas over constants and table terms, atoms,
    raw axioms and steps as their shapes and judgements as the pair of their sides; equality is
    tested on every code, the integer primitives are those of the port, and the destructors of
    the first-order types and their inverses are polynomial-time (the identity on words except
    for expressions, where the splitter of token words is used). -/)]
noncomputable def certFOModel : PolyTimeCertFOModel where
  toPolyTimeCertFOCodes := certFOCodes
  decEq := fun {_} _ a => by
    let := a.enc
    exact a.eqT.eq.congr fun p => decide_eq_decide.2 Iff.rfl
  intCast := polyT_intCast
  intNeg := PolyT.negZ PolyT.id'
  intAdd := PolyT.addZ (PolyT.fst PolyT.id') (PolyT.snd PolyT.id')
  intMul := PolyT.mulZ (PolyT.fst PolyT.id') (PolyT.snd PolyT.id')
  intLt := PolyT.decide_ltZ (PolyT.fst PolyT.id') (PolyT.snd PolyT.id')
  intSize := polyT_intSize
  intTestBit := polyT_intTestBit
  exprDest := fun {_ w} => by let := w.enc; exact polyT_exprDest
  exprOfShape := fun {_ w} => by let := w.enc; exact polyT_exprOfShape
  atomDest := fun {_ w} => by let := w.enc; exact polyT_atomDest
  atomOfShape := fun {_ w} => by let := w.enc; exact polyT_atomOfShape
  judgementDest := fun {_ w} => by let := w.enc; exact polyT_judgementDest
  judgementMk := fun {_ w} => by let := w.enc; exact polyT_judgementMk
  axiomDest := fun {_ w} => by let := w.enc; exact polyT_axiomDest
  axiomOfShape := fun {_ w} => by let := w.enc; exact polyT_axiomOfShape
  stepDest := fun {_ w} => by let := w.enc; exact polyT_stepDest
  stepOfShape := fun {_ w} => by let := w.enc; exact polyT_stepOfShape

end Bridge

end TC0SubExp
