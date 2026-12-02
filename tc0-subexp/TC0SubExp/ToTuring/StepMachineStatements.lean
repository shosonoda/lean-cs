/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Source: https://github.com/anthropics/formal-math, commit
16a5ce41304fcdaea4e0be7c132e1c361dc26da5, file eth/proof/statements/StepMachineStatements.lean.
Modified for Lean v4.35.0 (and for the module names and style rules of this project).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The algorithm as a step machine: definitions

The time of an algorithm for 3-SAT needs a model of computation. `NetworkStatements.lean` states
what
needs no machine. This file states what the step machines of proof/machines/StepMachines/ add: a
simple model of a computation cut into
steps, and what it means that such a machine decides 3-SAT within c·2^{δn} steps. It has definitions
only, and imports
`NetworkStatements` only (and through it `ThreeSatStatement` and Mathlib).

Read the warning at `DecidesInSteps` before quoting anything from this file.

Changes of the port (all other text is that of the source). The source imports the module
`NetworkStatements` of its own project, which imports `ThreeSatStatement` and Mathlib; here the
four Mathlib modules that these two files import are imported directly. The last section of the
source, «3-SAT on a step machine» with the definition `DecidesInSteps` (the statement of the
source's own main theorem about 3-SAT on a step machine), is left out: it needs the definitions of
`ThreeSatStatement`, and nothing in this project uses it. Its warning applies to every statement
about `Stepped`: `init`, `step`, `out` and the measure of size are arbitrary functions, so a bound
on the number of steps alone says nothing; the statements of this project carry certificates that
the three functions are computed in polynomial time (`IsPolyT`). -/

namespace Groundwork

/-! ## Step machines -/

/-- The size of a value: about the number of bits needed to write it down. -/
class HasSize (α : Type) where
  size : α → ℕ

export HasSize (size)

section sizes

variable {α β : Type}

instance : HasSize ℕ := ⟨fun n => n.size + 1⟩
instance : HasSize ℤ := ⟨fun z => z.natAbs.size + 1⟩
instance : HasSize Bool := ⟨fun _ => 1⟩
instance : HasSize Unit := ⟨fun _ => 1⟩
instance [HasSize α] [HasSize β] : HasSize (α × β) := ⟨fun p => size p.1 + size p.2⟩
instance [HasSize α] [HasSize β] : HasSize (α ⊕ β) :=
  ⟨fun x => match x with | .inl a => size a + 1 | .inr b => size b + 1⟩
instance [HasSize α] : HasSize (Option α) :=
  ⟨fun x => match x with | none => 1 | some a => size a + 1⟩
instance [HasSize α] : HasSize (List α) := ⟨fun l => (l.map fun x => size x + 1).sum + 1⟩

end sizes

/-- A computation cut into steps: a type `σ` of states with a measure of size (a part of the
machine), the state `init a` in which
the input `a` is handed over, the function `step` from a state to the next, and `out`, where
`out s = some b` means: halted with
result `b`. Nothing restricts `init`, `step`, `out` or the measure of size: they are arbitrary
functions. -/
structure Stepped (α β : Type) : Type 1 where
  σ : Type
  [sz : HasSize σ]
  init : α → σ
  step : σ → σ
  out : σ → Option β

attribute [instance] Stepped.sz

namespace Stepped

variable {α β : Type}

/-- From the state s: halts with b within t steps, all states of size ≤ S. -/
inductive Reaches (M : Stepped α β) (S : ℕ) (b : β) : M.σ → ℕ → Prop
  | halt {s : M.σ} {t : ℕ} : M.out s = some b → size s ≤ S → Reaches M S b s t
  | step {s : M.σ} {t : ℕ} : M.out s = none → size s ≤ S → Reaches M S b (M.step s) t →
      Reaches M S b s (t + 1)

/-- From init a: halts with b within t steps, all states of size ≤ S. -/
def Runs (M : Stepped α β) (a : α) (t S : ℕ) (b : β) : Prop := M.Reaches S b (M.init a) t

end Stepped

end Groundwork
