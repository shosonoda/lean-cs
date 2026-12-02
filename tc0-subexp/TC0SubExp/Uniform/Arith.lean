import TC0SubExp.Uniform
import TC0SubExp.Uniform.Arith.AddLaws
import TC0SubExp.Uniform.Arith.AddLawsCert
import TC0SubExp.Uniform.Arith.AddLawsSigned
import TC0SubExp.Uniform.Arith.AddLawsSignedCert
import TC0SubExp.Uniform.Arith.AddLawsUnsigned
import TC0SubExp.Uniform.Arith.AddLawsUnsignedCert
import TC0SubExp.Uniform.Arith.CoverCert
import TC0SubExp.Uniform.Arith.LawCalcInd
import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Arith.MainCorollaries
import TC0SubExp.Uniform.Arith.MainCorollariesCert
import TC0SubExp.Uniform.Arith.ModLaws
import TC0SubExp.Uniform.Arith.ModLawsCert
import TC0SubExp.Uniform.Arith.ModLawsOrder
import TC0SubExp.Uniform.Arith.ModLawsOrderCert
import TC0SubExp.Uniform.Arith.MulLaws
import TC0SubExp.Uniform.Arith.MulLawsCert
import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Arith.MulLawsListCert
import TC0SubExp.Uniform.Arith.MulLawsRing
import TC0SubExp.Uniform.Arith.MulLawsRingCert
import TC0SubExp.Uniform.Arith.MulLawsSigned
import TC0SubExp.Uniform.Arith.MulLawsSignedCert
import TC0SubExp.Uniform.Arith.MulLawsUnsigned
import TC0SubExp.Uniform.Arith.MulLawsUnsignedCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsModCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Arith.OpsProdCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.ProdLawsMul
import TC0SubExp.Uniform.Arith.ProdLawsMulAux
import TC0SubExp.Uniform.Arith.ProdLawsMulAuxCert
import TC0SubExp.Uniform.Arith.ProdLawsMulCert
import TC0SubExp.Uniform.Arith.ProdLawsMulRes
import TC0SubExp.Uniform.Arith.ProdLawsMulResCert
import TC0SubExp.Uniform.Arith.ProdLawsRecon
import TC0SubExp.Uniform.Arith.ProdLawsReconCert
import TC0SubExp.Uniform.Arith.ProdLawsRes
import TC0SubExp.Uniform.Arith.ProdLawsResCert
import TC0SubExp.Uniform.Arith.ProdPackage
import TC0SubExp.Uniform.Arith.ProdPackageCert
import TC0SubExp.Uniform.Arith.SumLaws
import TC0SubExp.Uniform.Arith.SumLawsCert
import TC0SubExp.Uniform.Arith.SumLawsCount
import TC0SubExp.Uniform.Arith.SumLawsCountCert
import TC0SubExp.Uniform.Arith.SumLawsUnsigned
import TC0SubExp.Uniform.Arith.SumLawsUnsignedCert
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Pilot.BridgeFormulaEval
import TC0SubExp.Uniform.Pilot.BridgeFormulaDest
import TC0SubExp.Uniform.Pilot.BridgeFormulaInstance
import TC0SubExp.Uniform.Pilot.BridgeModPrims
import TC0SubExp.Uniform.Pilot.BridgeCRTData
import TC0SubExp.Uniform.Pilot.AssumptionsCheck

/-!
# The arithmetic package with named derivations and their certificates (stage U3)

Umbrella module of everything that sits above the pilot (`TC0SubExp.Uniform`):

* the *twins* `Uniform/Arith/<File>.lean` of the library files `ArithImpl/<File>.lean`: every
  statement of the arithmetic package that produces a derivation, with its derivation named
  as a generator function; the bundles of the four layers are `addLaws_realized`,
  `sumLaws_realized`, `mulLaws_realized` and `prodLaws_realized`;
* the certificates `Uniform/Arith/<File>Cert.lean` of these generators (polynomial time in a
  model class), the certificate lemmas of the operations of the library
  (`Uniform/Arith/Ops*Cert.lean`) and of the tally cover (`CoverCert.lean`);
* the model class for formulas (`Pilot/FormulaModel.lean`), the certificate tactic with its
  discharger (`Pilot/CertTools.lean`), the proofs that the machine model is an instance
  (`Pilot/BridgeFormula*.lean`, `BridgeModPrims.lean`, `BridgeCRTData.lean`), and the file that
  instantiates every bundle of assumptions at the machine model
  (`Pilot/AssumptionsCheck.lean`).

Not imported by the root module.
-/
