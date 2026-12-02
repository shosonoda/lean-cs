import TC0SubExp.Uniform.Pilot.BridgeCertFO
import TC0SubExp.Uniform.Compile.LawsNCert
import TC0SubExp.Uniform.Pilot.BridgeIntDiv

/-!
# The bundles of assumptions of the compile layer have an instance on the machine

Continuation of `Uniform/Pilot/AssumptionsCheck.lean` for the classes and structures
introduced after stage U3: this file
compiles only while each of them is satisfiable at the machine model.

* `PolyTimeCertFOCodes`, `PolyTimeCertFOModel` (`Pilot/CertFOModel.lean`: codes of integers,
  first-order expressions, atoms, judgements, raw axioms and steps, with their destructors,
  constructors and integer operations): `Bridge.certFOCodes`, `Bridge.certFOModel`.

* `PolyTimeBoundedFold` (`Side/LinAlgCert.lean`: left folds whose state has a polynomially
  bounded word, with the size laws of the codes of numbers, pairs and lists) and
  `PolyTimeIntDiv` (Euclidean division of binary integers, with the size laws of their code):
  `Bridge.boundedFold`, `Bridge.intDiv`.
* `ArithPackageGen` (`Compile/Laws.lean`: the package of `Defs/Arith.lean` together with the
  generators of its 22 laws erased to natural-number variables and the statements that they
  realize the laws): the instance `ArithImpl.arithPackageGen` (`Compile/LawsN.lean`), whose
  templates and depth are those of `ArithImpl.arithPackage`.
-/

namespace TC0SubExp.Bridge

/-- The codes of the first-order certificates on the machine. -/
noncomputable example : PolyTimeCertFOCodes := certFOCodes

/-- The closure properties of the codes of the first-order certificates on the machine. -/
noncomputable example : PolyTimeCertFOModel := certFOModel

/-- Folds with a bounded state, and the size laws of the codes. -/
example : @PolyTimeBoundedFold certFOModel.toPolyTimeModel := boundedFold

/-- Division of binary integers, and the size laws of their code. -/
example : @PolyTimeIntDiv certFOModel := intDiv

end TC0SubExp.Bridge

namespace TC0SubExp.ArithImpl

/-- The package with the generators of its erased laws: the instance over the real package. -/
noncomputable example : ArithPackageGen := arithPackageGen

/-- Its depth is the depth of the real package (so are its templates:
`arithPackageGen_templates`). -/
example : arithPackageGen.d₀ = arithPackage.d₀ := arithPackageGen_d₀

end TC0SubExp.ArithImpl
