import TC0SubExp.Uniform.Pilot.AddLaw
import TC0SubExp.Uniform.Pilot.Checker

/-!
# The generator of congruence of addition, executed (pilot U0, part P2)

The generator `uaddCongrLaw.gen τ κ V X X' Y Y' n` of `AddLaw.lean` is a computable function of
its data and of the two generators `τ` (small tautologies) and `κ` (carry recurrence) that it
takes as parameters. This file runs it.

* `tautProve`: a proof search for valid sequents of PTK without cut (the invertible rules for
  negation and thresholds, a formula on both sides closes a branch). It is **not verified**:
  nothing is proved about it, and `IsTautGen` is not claimed for it (its derivations do not
  satisfy the size bound of the small-tautology lemma in general).
* `runTaut`, `runCarry`: the two parameters built from `tautProve`. The carry recurrence is
  proved over the variables `x_k = var (2 k)`, `y_k = var (2 k + 1)` and then substituted, so
  that the function is defined for every type of variables.
* `runGen n`: the generator of the law for the variables `X_i = var (4 i)`,
  `X'_i = var (4 i + 1)`, `Y_i = var (4 i + 2)`, `Y'_i = var (4 i + 3)`.
* `runOk n`: the Boolean "the generator returns `2 n + 2` derivations; each passes the checker
  `PTK.check` from the hypotheses of the law, ends with the corresponding conclusion of the
  law and has depth at most `15`".

## What is established, and how

* `runOk 0 = true` is proved in the kernel (`decide`), and with the soundness of the checker
  it gives a theorem about the generator at width `0` (`runGen_zero_isDerivation`).
* For the widths `1`, `2`, `3` the Boolean `runOk n` is evaluated by the compiler
  (`#guard`): this is a **measurement**, not a proof (no axiom is used and nothing is added to
  the environment; the kernel does not see the evaluation).

Since the checker is sound, an accepted output is a derivation whatever produced it: the
unverified search is checked at run time, as the lines of the generators of the packs are.
-/

namespace TC0SubExp

open Formula PTK ArithImpl

namespace Pilot

/-! ### An unverified proof search for valid sequents -/

section Search

variable {V : Type} [DecidableEq V]

/-- A branch that closes after the negations in front are moved to the other side: a formula
on both sides, a true threshold on the right or a false threshold on the left. -/
def quasiClosed (Γ Δ : List (Formula V)) : Bool :=
  let Γp := Γ.filter (fun A => match A with | .neg _ => false | _ => true) ++
    Δ.filterMap (fun A => match A with | .neg B => some B | _ => none)
  let Δp := Δ.filter (fun A => match A with | .neg _ => false | _ => true) ++
    Γ.filterMap (fun A => match A with | .neg B => some B | _ => none)
  Γp.any (fun A => decide (A ∈ Δp)) ||
    Δp.any (fun A => match A with | .thr 0 _ => true | _ => false) ||
    Γp.any (fun A => match A with | .thr (_ + 1) [] => true | _ => false)

/-- A step of the search: the premises to prove, and the lines to write after them. -/
abbrev Move (V : Type) : Type :=
  List (List (Formula V) × List (Formula V)) × List (Sequent V)

/-- The step that decomposes the antecedent formula `F`; `Γ'` are the other antecedent
formulas. -/
def moveL (F : Formula V) (Γ' Δ : List (Formula V)) : Option (Move V) :=
  match F with
  | .var _ => none
  | .neg A => some ([(Γ', A :: Δ)], [.neg A :: Γ' ⟹ Δ])
  | .thr 0 _ => some ([(Γ', Δ)], [])
  | .thr (j + 1) [] => some ([], [[.thr (j + 1) []] ⟹ []])
  | .thr (j + 1) (q :: p) =>
    some ([(.thr (j + 1) p :: Γ', Δ), (q :: .thr j p :: Γ', Δ)],
      [.thr (j + 1) (q :: p) :: Γ' ⟹ Δ])

/-- The step that decomposes the succedent formula `F`; `Δ'` are the other succedent
formulas. -/
def moveR (F : Formula V) (Γ Δ' : List (Formula V)) : Option (Move V) :=
  match F with
  | .var _ => none
  | .neg A => some ([(A :: Γ, Δ')], [Γ ⟹ .neg A :: Δ'])
  | .thr 0 As => some ([], [[] ⟹ [.thr 0 As]])
  | .thr (_ + 1) [] => some ([(Γ, Δ')], [])
  | .thr (j + 1) (q :: p) =>
    some ([(Γ, q :: .thr (j + 1) p :: Δ'), (Γ, .thr j p :: Δ')],
      [Γ ⟹ .thr (j + 1) (q :: p) :: Δ'])

/-- The number of premises of a step that do not close at once. -/
def moveScore (m : Move V) : ℕ :=
  (m.1.filter fun p => !quasiClosed p.1 p.2).length

/-- The first step with the least number of open premises. -/
def bestMove (ms : List (Move V)) : Option (Move V) :=
  ms.foldl (fun acc m =>
    match acc with
    | none => some m
    | some b => if moveScore m < moveScore b then some m else some b) none

/-- Proof search without cut, with fuel. For a valid sequent and enough fuel the result is a
derivation of `Γ ⟹ Δ` (not proved; the output is checked by `PTK.check`). -/
def tautProve : ℕ → List (Formula V) → List (Formula V) → Derivation V
  | 0, _, _ => []
  | fuel + 1, Γ, Δ =>
    match Γ.find? (fun A => decide (A ∈ Δ)) with
    | some A => [[A] ⟹ [A], Γ ⟹ Δ]
    | none =>
      match bestMove (Γ.filterMap (fun F => moveL F (Γ.filter (· ≠ F)) Δ) ++
          Δ.filterMap (fun F => moveR F Γ (Δ.filter (· ≠ F)))) with
      | none => []
      | some m => m.1.flatMap (fun p => tautProve fuel p.1 p.2) ++ m.2 ++ [Γ ⟹ Δ]

end Search

/-! ### The two parameters, and the run -/

/-- The family of tautology generators used in the run: the unverified search. -/
def runTaut : TautFam := fun _ _ Γ Δ => tautProve 1000 Γ Δ

/-- The generator of the carry recurrence used in the run: the unverified search on the
recurrence over variables, then the substitution of the bits. -/
def runCarry : CarryFam.{0} := fun V X Y i =>
  let Xa : BitSeq ℕ := fun k => var (2 * k)
  let Ya : BitSeq ℕ := fun k => var (2 * k + 1)
  let θ : ℕ → Formula V := fun m => if m % 2 = 0 then X (m / 2) else Y (m / 2)
  (Formula.iffSeqs (carry Xa Ya (i + 1)) (maj3 (Xa i) (Ya i) (carry Xa Ya i))).map fun S =>
    (tautProve 1000 S.ante S.succ).map (Sequent.subst θ)

/-- The bits of the four operands of the run are distinct variables. -/
def runX (r : ℕ) : BitSeq ℕ := fun i => var (4 * i + r)

/-- The law of the run at width `n`. -/
def runLaw (n : ℕ) : Law ℕ := uaddCongrLaw (runX 0) (runX 1) (runX 2) (runX 3) n

/-- The output of the generator of the law at width `n`. -/
def runGen (n : ℕ) : List (Derivation ℕ) :=
  uaddCongrLaw.gen runTaut runCarry ℕ (runX 0) (runX 1) (runX 2) (runX 3) n

/-- The output of the generator at width `n` is accepted: as many derivations as conclusions;
each passes the checker from the hypotheses of the law, ends with its conclusion and has depth
at most `15`. -/
def runOk (n : ℕ) : Bool :=
  let πs := runGen n
  let L := runLaw n
  decide (πs.length = L.concl.length) &&
    (πs.zip L.concl).all fun p =>
      check L.hyps p.1 && decide (p.1.getLast? = some p.2) && decide (Derivation.depth p.1 ≤ 15)

/-- The measurements of a run: the number of derivations, the largest number of lines and the
largest size of one derivation, the total number of lines, the total size. -/
def runStats (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let πs := runGen n
  (πs.length, (πs.map List.length).foldl max 0, (πs.map Derivation.size).foldl max 0,
    (πs.map List.length).sum, (πs.map Derivation.size).sum)

/-! ### Width `0`: a theorem (kernel evaluation) -/

/-- At width `0` the checker accepts every derivation that the generator returns (evaluated in
the kernel). -/
theorem runGen_zero_check : (runGen 0).all (fun π => check (runLaw 0).hyps π) = true := by
  decide

/-- At width `0` the output of the generator consists of derivations from the hypotheses of the
law: the soundness of the checker applied to a kernel evaluation. -/
theorem runGen_zero_isDerivation :
    ∀ π ∈ runGen 0, IsDerivation {H | H ∈ (runLaw 0).hyps} π :=
  fun π hπ => isDerivation_of_check (List.all_eq_true.1 runGen_zero_check π hπ)

theorem runOk_zero : runOk 0 = true := by decide

/-- The checker in the kernel on a generator of part P1 (two steps of monotonicity of a
threshold): with soundness, a theorem. -/
example : IsDerivation {H | H ∈ ([] : List (Sequent (Fin 2)))}
    (thrMono.gen [Formula.var (0 : Fin 2), Formula.var 1] 0 2) :=
  isDerivation_of_check (by decide)

/-! ### Widths `1`, `2`, `3`: measurements (evaluation by the compiler, not proofs)

`#guard b` evaluates the Boolean `b` with the interpreter of compiled code and fails if it is
`false`. No axiom is involved and nothing is added to the environment: these lines record
measurements. The whole file takes about one minute. -/

set_option linter.hashCommand false

#guard runOk 1
#guard runOk 2
#guard runOk 3

-- Number of derivations, largest number of lines, largest size, total lines, total size.
#guard runStats 1 = (4, 3564, 80029, 9920, 228356)
#guard runStats 2 = (6, 6157, 190649, 32606, 924250)
#guard runStats 3 = (8, 13514, 478234, 103776, 3222540)

-- The largest depth of a line (the law allows `e + 15 = 15`).
#guard ((runGen 2).map Derivation.depth).foldl max 0 = 6
#guard ((runGen 3).map Derivation.depth).foldl max 0 = 7

-- Negative controls: without the hypotheses of the law, and with one line removed, the
-- output is rejected.
#guard !check [] ((runGen 1).headD [])
#guard !check (runLaw 1).hyps (((runGen 1).headD []).eraseIdx 40)
#guard !check ([] : List (Sequent ℕ)) [[var 0] ⟹ [var 1]]

-- The derivations of the two abstract laws by the search (lines, size), and the constants
-- `stepConst = r + 2 ^ q * 2866 * (|L| + q + 1) ^ 6` of the small-consequence lemma.
#guard ((uaddCongrStepLaw (V := Fin 8) (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7)).validGen (runTaut 8) (List.finRange 8)).map (fun π => (π.length, Derivation.size π))
  = [(484, 10949), (493, 11079)]
#guard ((uaddCongrBitLaw (V := Fin 6) (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5)).validGen (runTaut 6) (List.finRange 6)).map (fun π => (π.length, Derivation.size π))
  = [(2163, 45871), (2163, 45871)]
#guard (uaddCongrStepLaw (V := Fin 8) (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7)).stepConst = 25163166160802314
#guard (uaddCongrBitLaw (V := Fin 6) (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5)).stepConst = 79537452293874822

end Pilot

end TC0SubExp
