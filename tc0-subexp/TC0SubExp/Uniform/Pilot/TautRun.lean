import TC0SubExp.Uniform.Pilot.AddLawClosed

/-!
# The closed generators, executed (stage U1a, part B)

The generators of this stage are proved correct for all inputs (`PTK.isTautGen_tautGen`,
`ArithImpl.isCarryRecGen_carryRecClosed`, `ArithImpl.uaddCongrLawClosed_realized`,
`Pilot.closedRunGen_isDerivation`). This file runs them: it shows that they are programs that
the kernel and the compiler evaluate, and it records the sizes of their outputs. The checker
is `PTK.check` of the pilot (`Checker.lean`, sound, quadratic in the number of lines: every cut
scans all earlier lines).

## Kernel evaluation (`decide`): proofs

* the tautology generator on a sequent over two atoms (103 lines);
* the carry recurrence at position `0` (929 lines: two tautologies over 3 and 4 atoms, two
  steps from abstract laws, the conjunction and disjunction lemmas), about 15 s;
* the law at width `0` (`Pilot.closedRunOk_zero`, in `AddLawClosed.lean`).

At width `1` the law has 151,454 lines, three orders of magnitude above what the kernel
evaluated here in a quarter of a minute; it was not attempted.

## Compiled evaluation (`#guard`): measurements, not proofs

The tautology derivations of the two abstract laws of congruence of addition (8 and 6 atoms),
the carry recurrence at the positions `0`, `1`, `3`, each accepted by the checker; the sizes of
the output of the law at the widths `1` and `2`. This file takes about one and a half minutes.
The checker on the whole output at width `1` (`closedRunOk 1 = true`, 177 s) and the sizes at
width `3` were evaluated once, in scratch files; they are not repeated here.
-/

namespace TC0SubExp

open Formula PTK ArithImpl

namespace Pilot

/-! ### Kernel evaluation -/

/-- The tautology generator in the kernel: `x₀ ∧ x₁ ⟹ x₁ ∨ x₀` over two atoms; the checker
accepts its 103 lines. -/
example : check ([] : List (Sequent (Fin 2)))
    (tautGen [0, 1] [Formula.and [var 0, var 1]] [Formula.or [var 1, var 0]]) = true := by
  decide

set_option maxRecDepth 100000 in
/-- The closed generator of the carry recurrence in the kernel, at position `0`: the checker
accepts both derivations (235 and 694 lines) from no hypotheses. -/
example : (carryRecClosed ℕ (runX 0) (runX 2) 0).all (fun π => check [] π) = true := by
  decide

/-! ### Compiled evaluation: measurements -/

set_option linter.hashCommand false

/-- The abstract step law of congruence of addition, over eight atoms. -/
def runStepLaw : Law (Fin 8) :=
  uaddCongrStepLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)

/-- The abstract bit law of congruence of addition, over six atoms. -/
def runBitLaw : Law (Fin 6) := uaddCongrBitLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)

-- The derivations of the two abstract laws by the verified generator: lines, size, depth.
-- (The unverified search of the pilot: 484 and 493 lines of size about 11,000 for the step
-- law, 2,163 lines of size 45,871 for the bit law.)
#guard (runStepLaw.validGen (tautFam 8) (List.finRange 8)).map
  (fun π => (π.length, Derivation.size π, Derivation.depth π)) =
    [(16360, 230120, 3), (16360, 230120, 3)]
#guard (runBitLaw.validGen (tautFam 6) (List.finRange 6)).map
  (fun π => (π.length, Derivation.size π, Derivation.depth π)) =
    [(2820, 40270, 4), (2820, 40270, 4)]

-- The checker accepts them (the step law: 28 s, quadratic in the number of lines).
#guard (runBitLaw.validGen (tautFam 6) (List.finRange 6)).all (check runBitLaw.hyps)
#guard (runStepLaw.validGen (tautFam 8) (List.finRange 8)).all (check runStepLaw.hyps)

-- Negative controls: without the hypotheses of the law, and with one line removed.
#guard !check [] ((runBitLaw.validGen (tautFam 6) (List.finRange 6)).headD [])
#guard !check runBitLaw.hyps
  (((runBitLaw.validGen (tautFam 6) (List.finRange 6)).headD []).eraseIdx 40)

-- The carry recurrence at the positions 0, 1, 3: lines, size, accepted by the checker.
#guard (carryRecClosed ℕ (runX 0) (runX 2) 0).map
  (fun π => (π.length, Derivation.size π, check [] π)) = [(235, 1715, true), (694, 8482, true)]
#guard (carryRecClosed ℕ (runX 0) (runX 2) 1).map
  (fun π => (π.length, Derivation.size π, check [] π)) =
    [(1071, 21864, true), (708, 15681, true)]
#guard (carryRecClosed ℕ (runX 0) (runX 2) 3).map
  (fun π => (π.length, Derivation.size π, check [] π)) =
    [(2749, 134972, true), (742, 45460, true)]

-- The law: number of derivations, largest number of lines, largest size, total lines, total
-- size, largest depth (the law allows `e + 15 = 15`).
#guard closedRunStats 0 = (2, 3, 9, 6, 18, 1)
#guard closedRunStats 1 = (4, 39276, 700460, 151454, 2721282, 5)
#guard closedRunStats 2 = (6, 79124, 2043042, 469094, 12091942, 6)

end Pilot

end TC0SubExp
