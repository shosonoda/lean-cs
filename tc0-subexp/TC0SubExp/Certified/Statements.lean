import TC0SubExp.Certified.TableRestrict
import TC0SubExp.Certified.Common
import TC0SubExp.Certified.TwoLayout
import TC0SubExp.Certified.Terminal
import TC0SubExp.Certified.Lift
import TC0SubExp.Certified.Descent
import TC0SubExp.Certified.Levels
import TC0SubExp.Certified.Network

/-!
# The certified layer: the statements of the certificates (Sections 3–6 of the paper)

Aggregator module: it imports the eight statement modules of the certified layer. The
certified statements of the paper ("has a fixed-depth threshold proof with polynomial
overhead") are stated there as statements about the certified calculus `TC0SubExp.Cert`: each
of them says that an explicit judgement has a derivation `Cert.Derives H c s J` of operation
depth `Certified.certDepth` (an absolute constant) and of a cost `s` bounded by a fixed
polynomial in the semantic sizes. Seven of the modules import definition modules only
(`TC0SubExp.Certified.Defs`) and state the 13 certificates; **all 13 are proved**, in the
theorem modules named in each of them. The
eighth, `TC0SubExp.Certified.Levels`, proves `network_lift_cert` (`prop:abstractlift` for a
network) from `terminal_cert`, `lift_cert`, `root_cert` and `descent_cert`. The conclusions of
all statements are proved to be semantically valid in `TC0SubExp.Certified.Valid` (the
acceptance test of the specification), and the theorem `ArithPackage → SparseCase` is proved
from them in `TC0SubExp.Certified.Main`.

| Paper | Statement (module) | Judgement |
| --- | --- | --- |
| `lem:tablerestrict` | `restrict_eq_cert` (`TableRestrict`) | `lits(ρ) ⟹ e = e^ρ` |
| `lem:tablerestrict` | `tablerestrict_cert` (`TableRestrict`) | `lits(ρ) ⟹ [[F]] = [[F^ρ]]` |
| `lem:tablerestrict` | `tablerestrict_syn_cert` (`TableRestrict`) | `⟹ [[F]]^ρ = [[F^ρ]]` |
| `lem:basis` | `basis_cert` (`Common`) | `⟹ Δ_j · V_{j,i} = ∑_h (B_j)_{ih} · C_{j,h}` |
| `thm:common` | `common_cert` (`Common`) | `⟹ [[F]] = 0` |
| `thm:two` | `two_layout_cert` (`TwoLayout`) | `⟹ [[F]] = [[G]]` (two layouts) |
| `lem:orb` | `orb_cert` (`Terminal`) | `⟹ [[W]] = ε · ∑_λ ∏_ω Tab_{A_{ω,λ_ω}}` |
| `lem:terminal` | `terminal_cert` (`Terminal`) | `⟹ [[P]] = ∑_λ [[G_{r,λ}]]` |
| `lem:lift` | `lift_cert` (`Lift`) | `⟹ Flat_i = SqSum_{B_{i+1}}(Flat_{i+1})` |
| `prop:abstractlift` | `root_cert` (`Descent`) | `⟹ Flat_0 = 0` |
| `prop:abstractlift` | `descent_cert` (`Descent`) | root, levels, terminal `⊢ ⟹ P = 0` |
| `prop:abstractlift` | `network_lift_cert` (`Levels`, proved) | `⟹ [[P]] = 0` |
| `thm:network` | `network_refute_cert` (`Network`) | `constraints ⟹` |
| proof of `thm:main` | `cnf_of_network_cert` (`Network`) | `⟹` from the clauses |

No statement needs a new rule or axiom of the calculus (there is no `-- NEEDS:` hypothesis):
what is missing are derived rules and two meta-theorems.
-/
