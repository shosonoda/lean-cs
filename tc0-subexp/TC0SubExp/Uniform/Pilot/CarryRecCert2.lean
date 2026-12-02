import TC0SubExp.Uniform.Pilot.CarryRecCert
import TC0SubExp.Uniform.Pilot.AddLawClosed
import TC0SubExp.Uniform.Pilot.Law2MoreCert
import TC0SubExp.Uniform.Tactic.BitSeqLemmas

/-!
# The certificate of the carry-recurrence generator, and the first closed laws (stage U1b, part K)

`carryRecGen τ` (`CarryRec.lean`) is a polynomial-time function of its data `(X x, Y x, i x)` in
every `PolyTimeLawModel`, for **every** family `τ`, with the standard tools only:

* `carryArgs_polyTime'`: the arguments of a carry term, in compositional form (3 lines);
* `carryRecGen_polyTime`: the generator, in compositional form, tagged `@[fun_prop]`. The proof
  unfolds the pack (`delta`, so that no equation lemma `carryRecGen.eq_1` is exported by this
  module) and calls `fun_prop` through `bitseq_cert`; no hypothesis about `τ` is needed, because
  `τ` only enters the generator through `stepOfAbstract.gen`, which is certified for every `τ`
  (`stepOfAbstract.gen_polyTime`: the derivations of an abstract law are constants).

Consequences, all by one `fun_prop` or one application of a certificate of part A:

* the hypothesis `hκ` of the certificates of the laws (`PolyTime fun p => κ W (X p.1) (Y p.1)
  p.2`) holds for `κ = carryRecGen τ` and for the closed generator `carryRecClosed`;
* `uaddCongrLawClosed_polyTime`, `uaddCongrClosed_polyTime`: the certificate of the closed law
  of `AddLawClosed.lean` (no hypothesis about the carry generator, none about the tautology
  generator);
* the closed forms of the certificates of the generators that `uaddInterchangeLaw.gen` calls
  (`uaddAssocLaw`, `uaddCommLaw`, `uaddCongr` at `κ = carryRecGen τ`) and
  `uaddInterchangeLaw.gen_polyTime_rec`, the certificate that stage U1a left out.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

variable [PolyTimeLawModel] {α W : Type} [HasCode α] [HasCode W]
  {X Y Z X' Y' : α → BitSeq W} {i j n : α → ℕ}

/-! ### The carry recurrence -/

/-- The arguments of a carry term, in compositional form. -/
@[fun_prop] theorem carryArgs_polyTime' (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime (fun x => carryArgs (X x) (Y x) (i x) (j x)) := by
  bitseq_cert [carryArgs, List.range'_eq_map_range]

/-- **The generator of the carry recurrence is polynomial-time**, for every family `τ`, in
compositional form: if the bits of two bit sequences that depend on the input are polynomial-time
($i$ in unary) and so is the position, then so is the pair of derivations of the carry
recurrence at that position. -/
@[fun_prop, blueprint "uni:carry-rec-gen-poly-time"
  (statement := /-- \emph{The generator of the carry recurrence is polynomial-time.} In every
    model of polynomial-time computation for the law tools, for every family $\tau$ of
    generators of the small-tautology lemma: if $(x,i)\mapsto X_x(i)$ and
    $(x,i)\mapsto Y_x(i)$ are polynomial-time ($i$ in unary) and so is $x\mapsto i(x)$, then
    $x\mapsto\kappa_\tau(X_x,Y_x,i(x))$ is polynomial-time. No hypothesis about $\tau$ is
    needed: it enters only through steps from abstract laws, whose derivations are
    constants. -/)]
theorem carryRecGen_polyTime (τ : TautFam) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) :
    PolyTime (fun x => carryRecGen.{0} τ W (X x) (Y x) (i x)) := by
  delta carryRecGen carryRecLaw.pack
  dsimp only
  bitseq_cert

/-- The carry generator in the form of the hypothesis `hκ` of the certificates of the laws. -/
theorem carryRecGen_polyTime_uncurried (τ : TautFam) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime fun p : α × ℕ => carryRecGen.{0} τ W (X p.1) (Y p.1) p.2 := by
  fun_prop

/-- The closed generator of the carry recurrence is polynomial-time. -/
@[fun_prop] theorem carryRecClosed_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) :
    PolyTime (fun x => carryRecClosed.{0} W (X x) (Y x) (i x)) := by
  delta carryRecClosed
  fun_prop

/-! ### The closed law -/

/-- **The closed generator of congruence of addition is polynomial-time**: a polynomial-time
function of the data, in every model for the law tools, with no hypothesis about the carry
generator or the tautology generator. -/
@[fun_prop, blueprint "uni:uadd-congr-law-closed-poly-time"
  (statement := /-- \emph{The closed generator of congruence of addition is polynomial-time.}
    In every model of polynomial-time computation for the law tools: if the bits of the bit
    sequences $X,X',Y,Y'$ that depend on the input are polynomial-time (index in unary) and so
    is the width $n$, then $x\mapsto\mathrm{gen}(X_x,X'_x,Y_x,Y'_x,n_x)$ is polynomial-time,
    for the closed generator of \texttt{AddLawClosed} (tautology generator $\mathrm{taut}$, carry
    generator $\kappa_{\mathrm{taut}}$). No hypothesis about a generator remains. -/)]
theorem uaddCongrLawClosed_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2) (hn : PolyTime n) :
    PolyTime (fun x => uaddCongrLawClosed.{0} W (X x) (X' x) (Y x) (Y' x) (n x)) := by
  delta uaddCongrLawClosed
  exact uaddCongrLaw.gen_polyTime _ _ hX hX' hY hY' hn (by fun_prop) (by fun_prop)

/-- The closed generator of the law as it is used (the derivations of the premises in front):
polynomial-time. -/
@[fun_prop] theorem uaddCongrClosed_polyTime {π₁ π₂ : α → List (Derivation W)}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2)
    (hn : PolyTime n) (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime (fun x =>
      uaddCongrClosed.{0} W (X x) (X' x) (Y x) (Y' x) (n x) (π₁ x) (π₂ x)) := by
  have h : PolyTime (fun x => uaddCongrLaw.gen tautFam carryRecClosed.{0} W (X x) (X' x) (Y x)
      (Y' x) (n x)) :=
    uaddCongrLaw.gen_polyTime _ _ hX hX' hY hY' hn (by fun_prop) (by fun_prop)
  delta uaddCongrClosed
  simp only [uaddCongr.gen_eq]
  fun_prop

/-! ### The laws that `uaddInterchangeLaw` calls, at the carry generator `carryRecGen τ`

The certificates of part A are relative to hypotheses about the carry generator at the operands
that occur. At `κ = carryRecGen τ` every such hypothesis is one `fun_prop` call, so each law has
a certificate with no hypothesis about a generator, tagged `@[fun_prop]`: the call sites of a law
that calls these laws are then closed by `fun_prop` as well. -/

/-- `uaddCommLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem uaddCommLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime (fun x => uaddCommLaw.gen τ (carryRecGen.{0} τ) W (X x) (Y x) (n x)) :=
  uaddCommLaw.gen_polyTime τ _ hX hY hn (by fun_prop) (by fun_prop)

/-- `uaddAssocLaw.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem uaddAssocLaw.gen_polyTime_rec (τ : TautFam)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2) (hn : PolyTime n) :
    PolyTime (fun x => uaddAssocLaw.gen τ (carryRecGen.{0} τ) W (X x) (Y x) (Z x) (n x)) :=
  uaddAssocLaw.gen_polyTime τ _ hX hY hZ hn (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- `uaddCongr.gen` at the carry generator `carryRecGen τ`. -/
@[fun_prop] theorem uaddCongr.gen_polyTime_rec (τ : TautFam)
    {π₁ π₂ : α → List (Derivation W)}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2)
    (hn : PolyTime n) (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime (fun x => uaddCongr.gen τ (carryRecGen.{0} τ) W (X x) (X' x) (Y x) (Y' x) (n x)
      (π₁ x) (π₂ x)) := by
  have h := uaddCongrLaw.gen_polyTime τ (carryRecGen.{0} τ) hX hX' hY hY' hn (by fun_prop)
    (by fun_prop)
  simp only [uaddCongr.gen_eq]
  fun_prop

/-- **The certificate of `uaddInterchangeLaw.gen`** (left out by stage U1a), at the carry
generator `carryRecGen τ`: polynomial-time in the data, for every `τ`, with no hypothesis about a
generator. The proof is the tactic with the pack unfolded. -/
@[fun_prop, blueprint "uni:uadd-interchange-law-gen-poly-time"
  (statement := /-- \emph{The generator of the interchange law of addition is polynomial-time.}
    In every model of polynomial-time computation for the law tools, for every family $\tau$ of
    generators of the small-tautology lemma: if the bits of four bit sequences that depend on
    the input are polynomial-time (index in unary) and so is the width, then the generator of
    $(A+B)+(C+D)\equiv_n(A+C)+(B+D)$ with the carry generator $\kappa_\tau$ is
    polynomial-time. The generator calls associativity, commutativity and congruence of
    addition; their certificates at $\kappa_\tau$ need no hypothesis. -/)]
theorem uaddInterchangeLaw.gen_polyTime_rec (τ : TautFam) {A B C D : α → BitSeq W}
    (hA : PolyTime fun p : α × ℕ => A p.1 p.2) (hB : PolyTime fun p : α × ℕ => B p.1 p.2)
    (hC : PolyTime fun p : α × ℕ => C p.1 p.2) (hD : PolyTime fun p : α × ℕ => D p.1 p.2)
    (hn : PolyTime n) :
    PolyTime (fun x => uaddInterchangeLaw.gen τ (carryRecGen.{0} τ) W (A x) (B x) (C x) (D x)
      (n x)) := by
  delta uaddInterchangeLaw.gen uaddInterchangeLaw.pack
  dsimp only
  bitseq_cert

end ArithImpl

end TC0SubExp
