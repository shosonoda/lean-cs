import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Pilot.BridgeFormulaEval
import TC0SubExp.Uniform.Pilot.BridgeFormulaDest

/-!
# The machine model is a model for formulas (stage U3, part M)

The instance of `PolyTimeFormulaModel` (`Pilot/FormulaModel.lean`) for the machine model of
`Pilot/BridgeInstance.lean`: the law model and the substitution of `Pilot/ModelsLaw.lean`, the
fields proved in `Pilot/BridgeFormulaEval.lean` (codes of sums and their case distinction, the
sides of a sequent, the bit test, the evaluation of a formula) and in
`Pilot/BridgeFormulaDest.lean` (the head of a formula, the list of its subformula
occurrences). With it every certificate that is relative to the primitives on formulas,
sequents and numbers (`PolyTimeSeqPrims`, `PolyTimeNatPrims`, `PolyTimeFormulaPrims`) holds on
a real machine.
-/

namespace TC0SubExp

open Groundwork

namespace Bridge

/-- The machine model as a model of polynomial-time computation for formulas. Not a global
instance: a certificate module states its goals in the model of its context
(`cert_model_check`), and the machine model is supplied where a machine is extracted. -/
@[instance_reducible, blueprint "uni:bridge-formula-model"
  (statement := /-- The class of polynomial-time functions of the machine model (fragments of
    a four-stack machine on token words) is a model of polynomial-time computation for
    formulas: it has encodings of sums with their case distinction, the head of a formula, the
    two sides of a sequent, the list of subformula occurrences, the evaluation of a formula
    under an input-dependent assignment and the binary digits of unary numbers. -/)]
noncomputable def formulaModel : PolyTimeFormulaModel where
  toPolyTimeLawModel := lawModel
  seqSubst := substModel.seqSubst
  codeSum := fun a b => codeSum a b
  inl := fun {_ _ _ a b c _} hf => by
    let := a.enc; let := b.enc; let := c.enc; exact polyT_inl hf
  inr := fun {_ _ _ a b c _} hf => by
    let := a.enc; let := b.enc; let := c.enc; exact polyT_inr hf
  sumCases := fun {_ _ _ _ a b c d _ _ _} hs hf hg => by
    let := a.enc; let := b.enc; let := c.enc; let := d.enc; exact polyT_sumCases hs hf hg
  formulaDest := fun {_ w} => by let := w.enc; exact polyT_formulaDest
  sequentDest := fun {_ w} => by let := w.enc; exact polyT_sequentDest
  subformulas := fun {_ w} => by let := w.enc; exact polyT_subformulas
  eval := fun {_ _ a w _ _} hσ hC => by
    let := a.enc; let := w.enc; exact polyT_eval hσ hC
  testBit := polyT_testBit

end Bridge

end TC0SubExp
