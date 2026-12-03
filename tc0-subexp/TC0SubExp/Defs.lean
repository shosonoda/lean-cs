import TC0SubExp.Defs.CNF
import TC0SubExp.Defs.Formula
import TC0SubExp.Defs.PTK
import TC0SubExp.Defs.Bounds
import TC0SubExp.Defs.Arith
import TC0SubExp.Defs.Statement
import TC0SubExp.Kernel.Defs
import TC0SubExp.Defs.Network
import TC0SubExp.Defs.Extensions

/-!
# Definitions

The definition modules of the library, and only those: everything needed to *state* the
results of the paper, together with `TC0SubExp.Uniform.Defs` (the uniform theorems). The
Comparator challenge (`comparator/Challenge.lean`) imports these two modules alone, so that the
certified statements do not depend on any theorem module.

* `Defs.CNF`: CNFs on `n` declared variables, width, satisfiability, occurrence bound, length.
* `Defs.Formula`: formulas with unbounded fan-in threshold connectives, depth, size.
* `Defs.PTK`: the sequent calculus PTK, derivations, `PTK[d, s] ⊢`, refutations of CNFs.
* `Defs.Bounds`: the functions `p_k`, `ℓ_n`, `g_k(n)` of the bounds of the paper.
* `Defs.Arith`: integers as tuples of bit formulas, and the arithmetic package `ArithPackage`
  relative to which the earlier form of the main theorem (`MainTheorem`) is stated.
* `Defs.Statement`: the earlier form of the main theorem `MainTheorem`, and `GLittleO`, as
  propositions.
* `Kernel.Defs`: parity windows and swap operators (the integer read-trading input).
* `Defs.Extensions`: occurring variables, entailment of a clause, Boolean constraint systems and
  their canonical CNF (for the extensions of the main theorem).
-/
