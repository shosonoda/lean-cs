import TC0SubExp.Uniform.Pilot.BridgeFormulaInstance
import TC0SubExp.Uniform.Pilot.BridgeModPrims
import TC0SubExp.Uniform.Pilot.BridgeCRTData

/-!
# Every bundle of assumptions of the uniformity development has an instance on the machine

A `class` or `structure` whose fields are assumptions (a model class with closure properties,
a `Prop` class of primitives) makes every theorem relative to it vacuous if it has no
instance, and neither `sorry` nor `#print axioms` shows that. This file instantiates each such
bundle at the machine model `Bridge.formulaModel`: it compiles only while all of them are
satisfiable. A new bundle is added here in the same change that introduces it.

The pilot of the certified calculus (stage U0, part P3) had one bundle without an instance
(a model class with codes of expressions whose tables are functions, and three `Prop` classes
relative to it); the statements relative to it were conditional. It was replaced by the
first-order calculus of `Uniform/CertFO/` with the classes `PolyTimeCertFOCodes` and
`PolyTimeCertFOModel`, which are instantiated in `Uniform/Compile/AssumptionsCheck.lean`, and
its files were removed on 2026-12-02.

The class `PTK.ListHyps` is not an assumption about the model (its instances are by
construction) and needs no entry.
-/

namespace TC0SubExp.Bridge

/-- The model classes: the machine model is a model for formulas, hence for lists, the law
tools and substitution. -/
noncomputable example : PolyTimeFormulaModel := formulaModel

noncomputable example : PolyTimeLawModel := formulaModel.toPolyTimeLawModel

noncomputable example : PolyTimeSubstModel := formulaModel.toPolyTimeSubstModel

/-- Primitives on numbers (bit test), derived from the formula model. -/
example : @PolyTimeNatPrims formulaModel.toPolyTimeModel :=
  @PolyTimeFormulaModel.natPrims formulaModel

/-- Primitives on formulas (variables, evaluation, substitution), derived. -/
example : @PolyTimeFormulaPrims formulaModel.toPolyTimeModel :=
  @PolyTimeFormulaModel.formulaPrims formulaModel

/-- The certificate of the flat evaluation generator, derived. -/
example : @PolyTimeEvalGen formulaModel.toPolyTimeModel :=
  @PolyTimeFormulaModel.evalGen formulaModel

/-- Primitives on sequents (sides, initial sequents), derived, for every coded type of
variables. -/
example (U : Type) [@HasCode formulaModel.toPolyTimeModel U] [DecidableEq (Sequent U)] :
    @PTK.PolyTimeSeqPrims formulaModel.toPolyTimeModel U _ _ :=
  @PolyTimeFormulaModel.seqPrims formulaModel U _ _

/-- The certificate of the flat evaluation generator at the all-false assignment, derived. -/
example (U : Type) [@HasCode formulaModel.toPolyTimeModel U] [DecidableEq U] :
    @PolyTimeEvalPrims formulaModel.toPolyTimeModel U _ _ :=
  @PolyTimeFormulaModel.evalPrims formulaModel U _ _

/-- The power of two modulo a successor. -/
example : @PolyTimeModPrims formulaModel.toPolyTimeModel := modPrims

/-- The depth of a formula. -/
example : @PolyTimeDepthPrims formulaModel.toPolyTimeModel := depthPrims

/-- The seven functions on a basis of moduli of the Chinese remainder representation. -/
example : @ArithImpl.PolyTimeCRTData formulaModel.toPolyTimeModel := crtData

end TC0SubExp.Bridge
