import TC0SubExp.Uniform.Pilot.Taut
import TC0SubExp.Uniform.Pilot.CarryRec
import TC0SubExp.Uniform.Pilot.AddLawRun

/-!
# Congruence of addition with a closed generator (stage U1a, part B)

The two parameters of the pilot's law (`AddLaw.lean`) are instantiated by the generators of
this stage, both proved correct:

* `τ := PTK.tautFam` (`Taut.lean`, `PTK.isTautGen_tautFam`): the small-tautology lemma;
* `κ := carryRecClosed = carryRecGen PTK.tautFam` (`CarryRec.lean`,
  `isCarryRecGen_carryRecClosed`): the carry recurrence.

So `uaddCongrLawClosed V X X' Y Y' n` is a list program without parameters and without choice,
and `uaddCongrLawClosed_realized` is the theorem of the library
(`uaddCongrLaw_derivable`) about **this** program; `uaddCongrClosed` is the form in which the
law is used (`uaddCongr_derivesEach`). The two statements of the library follow without
`Classical.choice` of derivations (`uaddCongrLaw_derivable_closed`,
`uaddCongr_derivesEach_closed`).

## The run

`closedRunGen n` is the output for four operands of distinct variables (those of the pilot's
run, `Pilot.runX`), and `closedRunOk n` the Boolean "as many derivations as conclusions; each
passes the checker `PTK.check` from the hypotheses of the law, ends with its conclusion and has
depth at most `15`".

* For **every** width the members of the output are derivations from the hypotheses of the law
  (`closedRunGen_isDerivation`): this is a consequence of `uaddCongrLawClosed_realized`, no
  evaluation is involved.
* `closedRunOk 0 = true` is proved by evaluation in the kernel (`decide`). At width `1` the
  output has 151,454 lines; the kernel was not asked to evaluate it.
* The measurements for the widths `1`, `2`, `3` (evaluation by the compiler, not proofs) and
  the kernel evaluations of the two base generators on small inputs are in `TautRun.lean`.
-/

namespace TC0SubExp

universe u

open Formula PTK

namespace ArithImpl

/-! ### The closed generators -/

/-- The generator of the carry recurrence with the tautology generator of `Taut.lean`: no
parameter is left. -/
@[blueprint "uni:carry-rec-closed"
  (statement := /-- The closed generator of the carry recurrence,
    $\kappa:=\kappa_\tau$ for the family $\tau$ of the list programs $\mathrm{taut}$. -/)]
def carryRecClosed : CarryFam.{u} := carryRecGen tautFam

/-- The closed generator of the carry recurrence meets its specification. -/
theorem isCarryRecGen_carryRecClosed : IsCarryRecGen carryRecClosed.{u} :=
  isCarryRecGen_carryRecGen isTautGen_tautFam

/-- **The closed generator of congruence of addition**: for the data `X, X', Y, Y', n`, one
derivation for each of the `2 n + 2` conclusions of the law. -/
@[blueprint "uni:uadd-congr-law-closed"
  (statement := /-- The \emph{closed generator of congruence of addition}: the generator
    $\mathrm{gen}_{\tau,\kappa}(X,X',Y,Y',n)$ of the law with $\tau$ the list programs
    $\mathrm{taut}$ and $\kappa$ the closed generator of the carry recurrence. It is a list
    program in the data $X,X',Y,Y',n$ without parameters. -/)]
def uaddCongrLawClosed (V : Type u) (X X' Y Y' : BitSeq V) (n : ℕ) : List (Derivation V) :=
  uaddCongrLaw.gen tautFam carryRecClosed V X X' Y Y' n

/-- Congruence of addition, realized by the closed generator (`uaddCongrLaw_derivable`). -/
@[blueprint "uni:uadd-congr-law-closed-realized"
  (statement := /-- \emph{Congruence of addition, with a closed generator.} There is a constant
    $c$ such that for all $(n,M,e)$-bounded bit sequences $X,X',Y,Y'$ the output of the closed
    generator realizes the derivability of the law
    $X\equiv_nX',\ Y\equiv_nY'\vdash X+Y\equiv_nX'+Y',\ C_n(X,Y)\Leftrightarrow C_n(X',Y')$
    with depth $e+15$ and size $c((n+1)(M+1))^c$. -/)]
theorem uaddCongrLawClosed_realized :
    ∃ c : ℕ, ∀ {V : Type u} (X X' Y Y' : BitSeq V) (n M e : ℕ),
      BitSeq.Bounded X n M e → BitSeq.Bounded X' n M e → BitSeq.Bounded Y n M e →
        BitSeq.Bounded Y' n M e →
        (uaddCongrLaw X X' Y Y' n).Realized (uaddCongrLawClosed V X X' Y Y' n) (e + 15)
          (c * ((n + 1) * (M + 1)) ^ c) :=
  uaddCongrLaw_realized isTautGen_tautFam isCarryRecGen_carryRecClosed

/-- The closed generator of the law as it is used: the derivations of the two premises in front
of each derivation of the law. -/
def uaddCongrClosed (V : Type u) (X X' Y Y' : BitSeq V) (n : ℕ) (π₁ π₂ : List (Derivation V)) :
    List (Derivation V) :=
  uaddCongr.gen tautFam carryRecClosed V X X' Y Y' n π₁ π₂

/-- Congruence of addition as it is used, realized by the closed generator
(`uaddCongr_derivesEach`). -/
theorem uaddCongrClosed_realizesEach :
    ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (X X' Y Y' : BitSeq V)
      (n M e D s₁ s₂ : ℕ) (π₁ π₂ : List (Derivation V)), BitSeq.Bounded X n M e →
      BitSeq.Bounded X' n M e → BitSeq.Bounded Y n M e → BitSeq.Bounded Y' n M e → e + 15 ≤ D →
      RealizesEach π₁ hyps D s₁ (BitSeq.eqSeqs X X' n) →
      RealizesEach π₂ hyps D s₂ (BitSeq.eqSeqs Y Y' n) →
      RealizesEach (uaddCongrClosed V X X' Y Y' n π₁ π₂) hyps D
        (4 * n * (s₁ + s₂) + c * ((n + 1) * (M + 1)) ^ c)
        (BitSeq.eqSeqs (uadd X Y) (uadd X' Y') n) :=
  (uaddCongr.pack tautFam carryRecClosed).2 isTautGen_tautFam isCarryRecGen_carryRecClosed

/-- The statement of the library, `uaddCongrLaw_derivable`, from the closed generator: no
derivation is chosen. -/
theorem uaddCongrLaw_derivable_closed : type_of% @uaddCongrLaw_derivable.{u} :=
  let ⟨c, hc⟩ := uaddCongrLawClosed_realized.{u}
  ⟨c, fun X X' Y Y' n M e hX hX' hY hY' => (hc X X' Y Y' n M e hX hX' hY hY').derivable⟩

/-- The statement of the library, `uaddCongr_derivesEach`, from the closed generator. -/
theorem uaddCongr_derivesEach_closed : type_of% @uaddCongr_derivesEach.{u} :=
  let ⟨c, hc⟩ := uaddCongrClosed_realizesEach.{u}
  ⟨c, fun hyps X X' Y Y' n M e D s₁ s₂ hX hX' hY hY' hD h₁ h₂ =>
    let ⟨π₁, h₁⟩ := h₁.exists_realizesEach
    let ⟨π₂, h₂⟩ := h₂.exists_realizesEach
    (hc hyps X X' Y Y' n M e D s₁ s₂ π₁ π₂ hX hX' hY hY' hD h₁ h₂).derivesEach⟩

end ArithImpl

/-! ### The run -/

namespace Pilot

open ArithImpl

/-- Every member of an aligned list of realizers is a derivation. -/
theorem isDerivation_of_realizesEach {V : Type u} {hyps : Set (Sequent V)} {d s : ℕ}
    {πs : List (Derivation V)} {Ps : List (Sequent V)} (h : RealizesEach πs hyps d s Ps) :
    ∀ π ∈ πs, IsDerivation hyps π := by
  induction h with
  | nil => exact fun π hπ => absurd hπ List.not_mem_nil
  | cons hP _ ih =>
    intro π hπ
    rcases List.mem_cons.1 hπ with rfl | hπ
    · exact hP.isDerivation
    · exact ih π hπ

/-- The output of the closed generator of the law at width `n`, for the operands of the
pilot's run (`4 n` distinct variables). -/
def closedRunGen (n : ℕ) : List (Derivation ℕ) :=
  uaddCongrLawClosed ℕ (runX 0) (runX 1) (runX 2) (runX 3) n

/-- The operands of the run are `(n, 1, 0)`-bounded. -/
theorem bounded_runX (r n : ℕ) : BitSeq.Bounded (runX r) n 1 0 :=
  fun _ _ => ⟨by simp [runX], by simp [runX]⟩

/-- **For every width, the closed generator returns derivations** from the hypotheses of the
law (a consequence of `uaddCongrLawClosed_realized`; nothing is evaluated). -/
@[blueprint "uni:closed-run-is-derivation"
  (statement := /-- For every width $n$, each of the $2n+2$ lists of lines returned by the
    closed generator of congruence of addition on $4n$ distinct variables is a PTK derivation
    from the $4n$ hypotheses of the law. -/)]
theorem closedRunGen_isDerivation (n : ℕ) :
    ∀ π ∈ closedRunGen n, IsDerivation {H | H ∈ (runLaw n).hyps} π := by
  obtain ⟨c, hc⟩ := uaddCongrLawClosed_realized.{0}
  exact isDerivation_of_realizesEach (hc (runX 0) (runX 1) (runX 2) (runX 3) n 1 0
    (bounded_runX 0 n) (bounded_runX 1 n) (bounded_runX 2 n) (bounded_runX 3 n))

/-- The output of the closed generator at width `n` is accepted by the checker: as many
derivations as conclusions; each passes `PTK.check` from the hypotheses of the law, ends with
its conclusion and has depth at most `15`. -/
def closedRunOk (n : ℕ) : Bool :=
  let πs := closedRunGen n
  let L := runLaw n
  decide (πs.length = L.concl.length) &&
    (πs.zip L.concl).all fun p =>
      check L.hyps p.1 && decide (p.1.getLast? = some p.2) && decide (Derivation.depth p.1 ≤ 15)

/-- The measurements of a run: the number of derivations, the largest number of lines and the
largest size of one derivation, the total number of lines, the total size, the largest
depth. -/
def closedRunStats (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let πs := closedRunGen n
  (πs.length, (πs.map List.length).foldl max 0, (πs.map Derivation.size).foldl max 0,
    (πs.map List.length).sum, (πs.map Derivation.size).sum,
    (πs.map Derivation.depth).foldl max 0)

/-- At width `0` the checker accepts the output of the closed generator (evaluated in the
kernel). -/
theorem closedRunOk_zero : closedRunOk 0 = true := by decide

end Pilot

end TC0SubExp
