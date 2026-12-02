import TC0SubExp.Kernel.Global.Network
import TC0SubExp.Kernel.Global.Cube
import TC0SubExp.Kernel.Global.Orb
import TC0SubExp.Kernel.Global.Reads
import TC0SubExp.Kernel.Global.Split
import TC0SubExp.Kernel.Global.Records
import TC0SubExp.Kernel.Global.Counting
import TC0SubExp.Kernel.Global.Subexp

/-!
# Kernel K5 and K7: the global decomposition over an atlas and the counting identity

This file collects the modules `TC0SubExp.Kernel.Global.*` (`Network`, `Cube`, `Orb`, `Reads`,
`Split`, `Records`, `Counting`, `Subexp`). The definitions are in `TC0SubExp.Defs.Network` and
`TC0SubExp.Kernel.GlobalDefs`.

Every statement was tested on small instances with exact integer arithmetic by scripts that
mirror the Lean definitions literally; the docstring of each statement names its test
(`T1.1`, …). All statements are proved.

## Contents

1. `Network.numSolutions_eq_card`: `∑_X Φ(X) W(X)` is the number of solutions; the incidence
   network of a CNF.
2. The cube of an orbit: `Sig.cubePos`, `Sig.srcWord`, `Sig.tgtWord` are inverse bijections;
   the cells of an orbit are the positions of its cube; padded rows and columns are labelled
   `false`.
3. `Atlas.wireEq_eq_prod_orbitWire`: `W = ∏_ω W_ω`; `Atlas.wireEq_eq_sign_mul_prod_det`:
   `W = ε ∏_ω det M̃_ω(1)`.
4. `Atlas.orb_decomposition` (`lem:orb`): `W = ∑_{λ ∈ Λ} ε A_λ`.
5. K5: `Atlas.sum_readVec_le` (`lem:orb-reads`), `Atlas.exists_dir_readVec_le`
   (`lem:orb-direction`), `Atlas.card_globalIndex_sharp_le` (`lem:orb-entropy`), with closed
   forms.
6. Row splitting with allocations, per orbit: `Kernel.tagCoeff_eq_sum_orbitRecs`,
   `Kernel.sideCoeff_congr`.
7. K7: `Network.numSolutions_eq_sum_blockSum` (`atlas:thm-21-3`), the number of its terms
   (`Atlas.sum_card_records_le`), the size of the blocks (`Atlas.blockBits_le`), and the
   fixed-parameter forms `Network.counting_fixed_parameter`, `counting_subexponential`.
-/
