import TC0SubExp.Defs.PTK

/-!
# Integer interfaces and the arithmetic package

Definition module: integers written as tuples of PTK formulas (sign and magnitude), and the
**one hypothesis** relative to which the main theorem is proved, the structure `ArithPackage`.
The file contains definitions only; the lemmas that test them are in `TC0SubExp.Arith.Sanity`.

## Interfaces

The paper's definition "Exact bounded integer interface" (`main.tex`, l.1355–1361) is
`Interface V B`: a sign formula `x.sign` and `B` magnitude formulas `x.mag 0, …, x.mag (B-1)`
(least significant first) over the propositional variables `V`.

* `Interface.val σ x = (-1)^σ(x.sign) · Σ_{i<B} 2^i σ(x.mag i)`, an integer (l.1360).
* `Interface.IsCan σ x`: the canonicality condition `(⋀_{i<B} ¬x.mag i) → ¬x.sign` holds under
  `σ` (l.1356–1359: no negative zero). `Interface.canFormula x` is this formula, and
  `Interface.canSeq x` is the equivalent sequent `x.sign ⟹ x.mag 0, …, x.mag (B-1)`.
* `Interface.pad x h` (`h : B ≤ B'`): the same tuple with `B' - B` false high magnitude bits.
* `Interface.const B c`: the constant `c`, with constant formulas as bits; it has value `c` when
  `|c| < 2^B`. `Interface.neg x`: the negative, with the sign normalized at zero.
* `x ≐ y` (`Interface.eqSeqs x y`), the **equality judgement**, is a list of sequents and not a
  formula. For `x` of width `B` and `y` of width `B'`, with `W = max B B'` and `x̃`, `ỹ` the
  paddings of `x`, `y` to the width `W`, it is the list of the `2 (W + 1)` sequents
  `x.sign ⟹ y.sign`, `y.sign ⟹ x.sign`, `x̃.mag 0 ⟹ ỹ.mag 0`, `ỹ.mag 0 ⟹ x̃.mag 0`, …,
  `x̃.mag (W-1) ⟹ ỹ.mag (W-1)`, `ỹ.mag (W-1) ⟹ x̃.mag (W-1)`, in this order.
  For canonical `x`, `y` all of them hold under `σ` iff `val σ x = val σ y`
  (`Interface.forall_eqSeqs_eval_iff_val_eq` in the sanity module).
* `Interface.nnSeq x` is the sequent `x.sign ⟹` ("`x ≥ 0`"), `Interface.nzSeq x` the sequent
  `⟹ x.mag 0, …, x.mag (B-1)` ("`x ≠ 0`").

## Laws

A `Law V` is a pair of finite lists of sequents, read as `H₁, …, H_r ⊢ S₁, …, S_t`:
"from the hypothesis sequents `H₁, …, H_r` one can derive each of the conclusion sequents".
`Law.Derivable L d s` says that each `S_j` has a PTK derivation from `H₁, …, H_r` of depth at
most `d` and size at most `s` (`PTK.Derives`). `Law.Valid L` is the semantic counterpart.
Hypotheses are sequents assumed as initial lines of a derivation; no formula for "equality of two
interfaces" or for "canonical" occurs inside a formula of a law, so the laws add no connectives
to the output bits.

## The arithmetic package: what exactly is assumed

`ArithTemplates` is the data: four families of interfaces over **formal input bits**. The type
`ArithVar m B` of variables has one variable for the sign and one for each of the `B` magnitude
bits of each of `m` inputs; `ArithVar.input t` is the `t`-th formal input, a `B`-interface.

* `add B`, a `(B+1)`-interface, and `mul B`, a `2B`-interface, over `ArithVar 2 B`;
* `sum m B`, a `(B + ⌈log₂ (m+1)⌉)`-interface, and `prod m B`, an `(mB+1)`-interface, over
  `ArithVar m B`.

(These widths suffice for all inputs: `|x + y| < 2^(B+1)`, `|x y| < 2^(2B)`,
`|Σ x_t| ≤ m (2^B - 1) < 2^(B + ⌈log₂ (m+1)⌉)`, `|Π x_t| < 2^(mB+1)`, the empty product being
`1`.) Composite expressions are obtained by substituting interfaces for the formal inputs:
`addOf`, `mulOf`, `sumOf`, `prodOf` (operands of one common width) and `addPad`, `mulPad`
(operands of two widths, padded to the larger one first).

An `ArithPackage` consists of such templates, two constants `d₀ c₀ : ℕ`, and proofs of the
following, **for all `m ≥ 0` and all widths `B ≥ 1`** (and all `B' ≥ B` in the padding laws):

* **I0 (syntax).** The tuples `add B`, `mul B` have depth `≤ d₀` and total size `≤ c₀ B^c₀`;
  the tuples `sum m B`, `prod m B` have depth `≤ d₀` and total size `≤ c₀ (m + B)^c₀`.
  (The size of a tuple is the sum of the sizes of its bits. Since the number of bits is
  polynomial in `m + B`, this is equivalent, up to the value of `c₀`, to the same bound for
  each bit.)
* **I1 (semantics).** Under **every** assignment `σ` of the formal input bits:
  `val (add B) = val x + val y`, `val (mul B) = val x · val y`, `val (sum m B) = Σ_t val x_t`,
  `val (prod m B) = Π_t val x_t`, and each of the four outputs is canonical.
* **I2–I4 (derivability).** Each law of the following list is `Derivable` with depth `d₀` and
  size `c₀ B^c₀` (laws on `add`, `mul`), `c₀ (m + B)^c₀` (laws on `sum m`, `prod m`; `m + 1`
  for the recurrences), with `B'` in place of `B` in the padding laws. Every law has the
  canonicality sequents `Can(x)` of **all** its formal inputs among its hypotheses.
  * **I2**, canonical outputs: `⊢ Can(Add(x,y))`, `⊢ Can(Mul(x,y))`, `⊢ Can(Sum(x⃗))`,
    `⊢ Can(Prod(x⃗))`; padding coherence: `⊢ Op_{B'}(pad x⃗) ≐ Op_B(x⃗)` for the four operations.
  * **I3**, commutative ring: `Add(x,y) ≐ Add(y,x)`; `Add(Add(x,y),z) ≐ Add(x,Add(y,z))`;
    `Add(x,0) ≐ x`; `Add(x,Neg x) ≐ 0`; `Mul(x,y) ≐ Mul(y,x)`;
    `Mul(Mul(x,y),z) ≐ Mul(x,Mul(y,z))`; `Mul(x,1) ≐ x`;
    `Mul(x,Add(y,z)) ≐ Add(Mul(x,y),Mul(x,z))`;
    order and integrality: `⊢ nn(Mul(x,x))`; `nn(x), nn(y) ⊢ nn(Add(x,y))`;
    `nn(x), nn(y), Add(x,y) ≐ 0 ⊢ x ≐ 0`; `x ≠ 0, Mul(x,y) ≐ 0 ⊢ y ≐ 0`.
  * **I4**, one-step recurrences:
    `Sum_{m+1}(x_0..x_m) ≐ Add(Sum_m(x_0..x_{m-1}), x_m)` and
    `Prod_{m+1}(x_0..x_m) ≐ Mul(Prod_m(x_0..x_{m-1}), x_m)`.

Nothing else is assumed. In particular the package does not contain: reflexivity, symmetry and
transitivity of `≐` and congruence of the operations for `≐` (generic PTK facts: cut, and
formula congruence); the base cases `Sum_0() ≐ 0` and `Prod_0() ≐ 1` (the templates `sum 0 B`
and `prod 0 B` are variable-free, so their bits are evaluated inside PTK, by I0, I1 and the
evaluation of closed formulas); `Mul(x,0) ≐ 0`, the laws of `Neg` and of subtraction,
cancellation `Mul(c,u) ≐ Mul(c,v), c ≠ 0 ⊢ u ≐ v`, `Mul(v,v) ≐ 0 ⊢ v ≐ 0`,
`Sum_m(Mul(v_i,v_i)) ≐ 0 ⊢ v_j ≐ 0` and all array identities (subdivision, permutation,
grouping, linearity, interchange, distribution): these are to be derived inside PTK from the
package; division and general order comparisons (never used); any uniformity or
constructibility of the derivations (the main theorem is an existence statement).

## Sources (as cited by the paper; not checked against the sources)

The paper obtains these facts in its Appendix A (Lemma `lem:canonical` for I2, Lemma
`lem:arraytemplates` items 1, 2 and 5 for I3 and I4, through the translation Lemma
`lem:fixedtranslation`) from the following literature:

* the propositional translation of `Σ^B_0` theorems of `VTC⁰` into polynomial-size
  bounded-depth PTK proofs: Cook–Nguyen, *Logical Foundations of Proof Complexity* (2010),
  Sections X.4.1 and X.4.3; Nguyen–Cook, *Theories for TC⁰ and other small complexity classes*,
  LMCS 2 (2006), Section 4.2 (all groups of fields; I0 and I1 are the facts that the translated
  bit formulas of the function symbols have bounded depth and polynomial size and compute the
  functions);
* binary addition, multiplication, order and iterated addition in `VTC⁰` and its universal
  conservative extension: Nguyen–Cook (2006), Definitions 3.7, 3.10, 3.12 and Lemma 3.13;
  Cook–Nguyen (2010) (the fields on `add`, `mul`, `sum`);
* the iterated product and its recurrence: Jeřábek, *Iterated multiplication in VTC⁰*,
  Arch. Math. Logic 61 (2022), Theorem 8.6 (the fields on `prod`, in particular
  `prodSuccLaw_derivable`).

The paper also points ("compare also") to the direct threshold-Frege proofs of arithmetic facts
in Bonet–Pitassi–Raz, *On interpolation and automatization for Frege systems*, SIAM J. Comput.
29 (2000).

The project does **not** prove that an `ArithPackage` exists; see the remark at the end of
`TC0SubExp.Arith.Sanity`.
-/

namespace TC0SubExp

universe u v

/-! ### Interfaces -/

/-- A `B`-interface over the variables `V`: an integer written in sign-magnitude form by a sign
formula and `B` magnitude bit formulas (least significant first). -/
@[ext, blueprint "def:arith-interface"
  (statement := /-- An \emph{interface with magnitude length $B$} (a \emph{$B$-interface}) over
    a set $V$ of propositional variables is a tuple $x=(x^\pm;x_0,\dots,x_{B-1})$ of PTK formulas
    over $V$: the \emph{sign bit} $x^\pm$ (true means negative) and the \emph{magnitude bits}
    $x_0,\dots,x_{B-1}$, least significant first. (Paper: Definition \emph{Exact bounded integer
    interface}; the paper requires $B\ge1$, here $B=0$ is allowed as a type and excluded in the
    hypotheses of the arithmetic package.) -/)]
structure Interface (V : Type u) (B : ℕ) : Type u where
  /-- The sign bit `x^±`: true means "negative". -/
  sign : Formula V
  /-- The magnitude bits `x_0, …, x_{B-1}`, least significant first. -/
  mag : Fin B → Formula V

/-- `F ⟺ G` as a pair of sequents: `F ⟹ G` and `G ⟹ F`. -/
@[blueprint "def:arith-iffseqs"
  (statement := /-- For two formulas $F,G$, the list of the two sequents $F\Rightarrow G$ and
    $G\Rightarrow F$ (in this order). Both are true under an assignment iff $F$ and $G$ have the
    same truth value. -/)]
def Formula.iffSeqs {V : Type u} (F G : Formula V) : List (Sequent V) :=
  [[F] ⟹ [G], [G] ⟹ [F]]

namespace Interface

variable {V : Type u} {W : Type v} {B B' : ℕ}

/-- The list `x_0, …, x_{B-1}` of the magnitude bits. -/
@[blueprint "def:arith-mags"
  (statement := /-- The list $(x_0,\dots,x_{B-1})$ of the magnitude bits of a $B$-interface
    $x$. -/)]
def mags (x : Interface V B) : List (Formula V) := List.ofFn x.mag

/-- The list `x^±, x_0, …, x_{B-1}` of all bits of an interface. -/
@[blueprint "def:arith-bits"
  (statement := /-- The list $(x^\pm,x_0,\dots,x_{B-1})$ of all $B+1$ bit formulas of a
    $B$-interface $x$. -/)]
def bits (x : Interface V B) : List (Formula V) := x.sign :: x.mags

/-- The magnitude `Σ_{i<B} 2^i σ(x_i)` of an interface under an assignment, a natural number. -/
@[blueprint "def:arith-magval"
  (statement := /-- The \emph{magnitude} of a $B$-interface $x$ under an assignment $\sigma$ is
    the natural number $\sum_{i<B}2^i\sigma(x_i)$. -/)]
def magVal (σ : V → Bool) (x : Interface V B) : ℕ :=
  ∑ i : Fin B, 2 ^ (i : ℕ) * ((x.mag i).eval σ).toNat

/-- The value `(-1)^σ(x^±) · Σ_{i<B} 2^i σ(x_i)` of an interface under an assignment. -/
@[blueprint "def:arith-val"
  (statement := /-- The \emph{value} of a $B$-interface $x$ under an assignment $\sigma$ is the
    integer
    \[ \mathrm{val}_\sigma(x):=(-1)^{\sigma(x^\pm)}\sum_{i<B}2^i\sigma(x_i). \]
    It is a metamathematical interpretation, not a formula. Both $(0;0,\dots,0)$ and
    $(1;0,\dots,0)$ have value $0$. -/)]
def val (σ : V → Bool) (x : Interface V B) : ℤ :=
  (-1) ^ (x.sign.eval σ).toNat * (x.magVal σ : ℤ)

/-- Canonicality under an assignment: if all magnitude bits are false then the sign bit is false
(no negative zero). This is the truth of the paper's formula `Can_B(s, m) := (⋀_{i<B} ¬m_i) → ¬s`
(`main.tex`, l.1356–1359). -/
@[blueprint "def:arith-canonical"
  (statement := /-- A $B$-interface $x$ is \emph{canonical under an assignment $\sigma$} if
    \[ \Bigl(\bigwedge_{i<B}\neg\sigma(x_i)\Bigr)\to\neg\sigma(x^\pm), \]
    i.e. if the paper's formula
    $\mathrm{Can}_B(x^\pm,\mathbf x):=(\bigwedge_{i<B}\neg x_i)\to\neg x^\pm$ is true under
    $\sigma$: negative zero is excluded. For $B=0$ this means that the sign bit is false. -/)]
def IsCan (σ : V → Bool) (x : Interface V B) : Prop :=
  (∀ i : Fin B, (x.mag i).eval σ = false) → x.sign.eval σ = false

/-- The paper's canonicality formula `(⋀_{i<B} ¬x_i) → ¬x^±`, with `P → Q` written `¬P ∨ Q`. It
is not used in the arithmetic package (which uses the sequent `canSeq`); it records the
paper's formula. -/
@[blueprint "def:arith-canformula"
  (statement := /-- The paper's canonicality formula
    $\mathrm{Can}_B(x^\pm,\mathbf x):=(\bigwedge_{i<B}\neg x_i)\to\neg x^\pm$ as a PTK formula,
    the implication $P\to Q$ being written $\neg P\vee Q$:
    $T_{2,1}\bigl(\neg T_{B,B}(\neg x_0,\dots,\neg x_{B-1}),\ \neg x^\pm\bigr)$. -/)]
def canFormula (x : Interface V B) : Formula V :=
  Formula.or [Formula.neg (Formula.and (x.mags.map Formula.neg)), Formula.neg x.sign]

/-- The canonicality sequent `x^± ⟹ x_0, …, x_{B-1}`: if the sign bit is true then some
magnitude bit is true. It is true under `σ` iff `x` is canonical under `σ`. -/
@[blueprint "def:arith-canseq"
  (statement := /-- The \emph{canonicality sequent} $\mathrm{Can}(x)$ of a $B$-interface $x$ is
    \[ x^\pm\Rightarrow x_0,\dots,x_{B-1}. \]
    It is true under $\sigma$ iff $x$ is canonical under $\sigma$ (it is the contrapositive of
    the paper's formula $\mathrm{Can}_B$, without connectives). -/)]
def canSeq (x : Interface V B) : Sequent V := [x.sign] ⟹ x.mags

/-- Padding to a larger width `B' ≥ B`: the same sign bit, the same low magnitude bits, and the
constant false as the magnitude bits `B, …, B'-1`. (The hypothesis is not used by the
definition; it excludes truncation.) -/
@[blueprint "def:arith-pad"
  (statement := /-- For $B\le B'$, the \emph{padding} $\mathrm{pad}_{B'}(x)$ of a $B$-interface
    $x$ is the $B'$-interface with the same sign bit, the magnitude bits $x_i$ for $i<B$ and the
    constant $\bot$ for $B\le i<B'$ (high zero bits). -/)]
def pad (x : Interface V B) (_h : B ≤ B') : Interface V B' where
  sign := x.sign
  mag i := if hi : (i : ℕ) < B then x.mag ⟨i, hi⟩ else Formula.bot

/-- The constant interface of an integer `c` at width `B`: the sign bit is the constant
`[c < 0]` and the `i`-th magnitude bit is the constant `[bit i of |c|]`. It has value `c` and is
canonical when `|c| < 2^B` (otherwise the magnitude is truncated). -/
@[blueprint "def:arith-const"
  (statement := /-- The \emph{constant interface} $\underline c$ of an integer $c$ at width $B$:
    the sign bit is $\top$ if $c<0$ and $\bot$ otherwise, and the $i$-th magnitude bit is $\top$
    or $\bot$ according to the $i$-th binary digit of $|c|$. If $|c|<2^B$ it is canonical and has
    value $c$ under every assignment. -/)]
def const (B : ℕ) (c : ℤ) : Interface V B where
  sign := if c < 0 then Formula.top else Formula.bot
  mag i := if c.natAbs.testBit i then Formula.top else Formula.bot

/-- Negation: the magnitude is unchanged and the sign bit is `¬x^± ∧ (x_0 ∨ … ∨ x_{B-1})`, so
that the result is canonical for every `x` (also for a negative zero). -/
@[blueprint "def:arith-neg"
  (statement := /-- The \emph{negative} $\mathsf{Neg}(x)$ of a $B$-interface $x$ has the same
    magnitude bits and the sign bit $\neg x^\pm\wedge\bigvee_{i<B}x_i$ (flip the sign and
    normalize at zero). It is canonical and has value $-\mathrm{val}_\sigma(x)$ under every
    assignment. -/)]
def neg (x : Interface V B) : Interface V B where
  sign := Formula.and [Formula.neg x.sign, Formula.or x.mags]
  mag := x.mag

/-- The equality judgement `x ≐ y`: the list of sequents that express that the sign bits are
equivalent and that, after padding both magnitudes to the width `max B B'`, the magnitude bits
are equivalent. See the module docstring for the exact list. -/
@[blueprint "def:arith-eq"
  (statement := /-- For a $B$-interface $x$ and a $B'$-interface $y$ over the same variables,
    let $W=\max(B,B')$, $\tilde x=\mathrm{pad}_W(x)$ and $\tilde y=\mathrm{pad}_W(y)$. The
    \emph{equality judgement} $x\doteq y$ is the list of the $2(W+1)$ sequents
    \[ x^\pm\Rightarrow y^\pm,\quad y^\pm\Rightarrow x^\pm,\quad
       \tilde x_i\Rightarrow\tilde y_i,\quad \tilde y_i\Rightarrow\tilde x_i\qquad(i<W), \]
    in this order (sign first, then $i=0,\dots,W-1$). It is a list of sequents, not a formula.
    All of them are true under $\sigma$ iff the padded tuples agree bit by bit under $\sigma$;
    for interfaces that are canonical under $\sigma$ this is equivalent to
    $\mathrm{val}_\sigma(x)=\mathrm{val}_\sigma(y)$. -/)]
def eqSeqs (x : Interface V B) (y : Interface V B') : List (Sequent V) :=
  Formula.iffSeqs x.sign y.sign ++
    (List.finRange (max B B')).flatMap fun i =>
      Formula.iffSeqs ((x.pad (le_max_left B B')).mag i) ((y.pad (le_max_right B B')).mag i)

/-- Nonnegativity as a formula: `nn x = ¬x^±`. -/
@[blueprint "def:arith-nn"
  (statement := /-- $\mathrm{nn}(x):=\neg x^\pm$, the formula expressing that the interface $x$
    is nonnegative (its sign bit is false). -/)]
def nn (x : Interface V B) : Formula V := Formula.neg x.sign

/-- Nonnegativity as a sequent: `x^± ⟹` (the sign bit is false). It is interderivable with
`⟹ nn x` by one negation rule and a cut. -/
@[blueprint "def:arith-nnseq"
  (statement := /-- The \emph{nonnegativity sequent} of an interface $x$ is $x^\pm\Rightarrow$:
    the sign bit is false. It is interderivable with $\Rightarrow\mathrm{nn}(x)$. -/)]
def nnSeq (x : Interface V B) : Sequent V := [x.sign] ⟹ []

/-- Nonvanishing as a sequent: `⟹ x_0, …, x_{B-1}` (some magnitude bit is true). -/
@[blueprint "def:arith-nzseq"
  (statement := /-- The \emph{nonvanishing sequent} of a $B$-interface $x$ is
    $\Rightarrow x_0,\dots,x_{B-1}$: some magnitude bit is true, i.e.
    $\mathrm{val}_\sigma(x)\ne0$. -/)]
def nzSeq (x : Interface V B) : Sequent V := [] ⟹ x.mags

/-- Substitution of formulas for the variables in every bit of an interface. -/
@[blueprint "def:arith-subst"
  (statement := /-- For $\theta\colon V\to\mathrm{Formula}(W)$ and a $B$-interface $x$ over $V$,
    the $B$-interface $x\theta$ over $W$ has the bits $x^\pm\theta,x_0\theta,\dots,
    x_{B-1}\theta$. -/)]
def subst (θ : V → Formula W) (x : Interface V B) : Interface W B where
  sign := x.sign.subst θ
  mag i := (x.mag i).subst θ

/-- The size of an interface: the total number of symbols of its `B + 1` bit formulas. -/
@[blueprint "def:arith-size"
  (statement := /-- The \emph{size} of a $B$-interface $x$ is
    $|x^\pm|+\sum_{i<B}|x_i|$, the total size of its bit formulas. -/)]
def size (x : Interface V B) : ℕ := Formula.sizeList x.bits

/-- The depth of an interface: the maximal depth of its bit formulas. -/
@[blueprint "def:arith-depth"
  (statement := /-- The \emph{depth} of an interface is the maximum of the depths of its bit
    formulas. -/)]
def depth (x : Interface V B) : ℕ := Formula.depthList x.bits

end Interface

@[inherit_doc] scoped infix:50 " ≐ " => Interface.eqSeqs

/-! ### Laws: hypothesis sequents and conclusion sequents -/

/-- A law `H₁, …, H_r ⊢ S₁, …, S_t`: a list of hypothesis sequents and a list of conclusion
sequents. -/
@[blueprint "def:arith-law"
  (statement := /-- A \emph{law} over $V$ is a pair of finite lists of sequents over $V$, the
    \emph{hypotheses} $H_1,\dots,H_r$ and the \emph{conclusions} $S_1,\dots,S_t$, written
    $H_1,\dots,H_r\vdash S_1,\dots,S_t$ and read: from the sequents $H_1,\dots,H_r$ one obtains
    \emph{each} of the sequents $S_1,\dots,S_t$. -/)]
structure Law (V : Type u) : Type u where
  /-- The hypothesis sequents. -/
  hyps : List (Sequent V)
  /-- The conclusion sequents. -/
  concl : List (Sequent V)

namespace Law

variable {V : Type u}

/-- A law is valid if every assignment that makes all hypothesis sequents true makes all
conclusion sequents true. -/
@[blueprint "def:arith-law-valid"
  (statement := /-- A law $H_1,\dots,H_r\vdash S_1,\dots,S_t$ is \emph{valid} if every
    assignment under which all $H_i$ are true makes all $S_j$ true. -/)]
def Valid (L : Law V) : Prop :=
  ∀ σ : V → Bool, (∀ H ∈ L.hyps, H.eval σ = true) → ∀ S ∈ L.concl, S.eval σ = true

/-- `L.Derivable d s`: each conclusion sequent of `L` has a PTK derivation from the hypothesis
sequents of `L`, of depth at most `d` and of size at most `s` (one derivation per conclusion
sequent, each within the bounds). -/
@[blueprint "def:arith-law-derivable"
  (statement := /-- A law $H_1,\dots,H_r\vdash S_1,\dots,S_t$ is \emph{derivable with depth $d$
    and size $s$} if for every $j$,
    $\mathsf{PTK}[d,s]\vdash_{\{H_1,\dots,H_r\}}S_j$: there is a PTK derivation from the
    hypotheses $H_1,\dots,H_r$ with last line $S_j$, of depth $\le d$ and size $\le s$. (One
    derivation for each conclusion; the bounds are per derivation.) By soundness a derivable law
    is valid. -/)]
def Derivable (L : Law V) (d s : ℕ) : Prop :=
  ∀ S ∈ L.concl, PTK.Derives {H | H ∈ L.hyps} d s S

end Law

/-! ### Formal inputs and templates -/

/-- The propositional variables of an arithmetic template with `m` inputs of width `B`: the sign
bit and the `B` magnitude bits of each input. -/
@[blueprint "def:arith-var"
  (statement := /-- $\mathrm{ArithVar}(m,B)$ is the set of the $m(B+1)$ \emph{formal input bits}
    of a template with $m$ inputs of width $B$: the sign bit of the $t$-th input and its $i$-th
    magnitude bit, for $t<m$ and $i<B$. -/)]
inductive ArithVar (m B : ℕ) : Type
  /-- The sign bit of the `t`-th input. -/
  | sign (t : Fin m)
  /-- The `i`-th magnitude bit of the `t`-th input. -/
  | bit (t : Fin m) (i : Fin B)
  deriving DecidableEq, Fintype

namespace ArithVar

variable {V : Type u} {m B : ℕ}

/-- The `t`-th formal input: the `B`-interface whose bits are the variables of the `t`-th
input. -/
@[blueprint "def:arith-input"
  (statement := /-- The \emph{$t$-th formal input} $x_t$ ($t<m$) is the $B$-interface over
    $\mathrm{ArithVar}(m,B)$ whose bits are the variables of the $t$-th input. Distinct formal
    inputs have disjoint variables. -/)]
def input (t : Fin m) : Interface (ArithVar m B) B where
  sign := Formula.var (ArithVar.sign t)
  mag i := Formula.var (ArithVar.bit t i)

/-- The substitution that replaces the `t`-th formal input by the interface `xs t`, bit by
bit. -/
@[blueprint "def:arith-assign"
  (statement := /-- For $B$-interfaces $X_0,\dots,X_{m-1}$ over $V$, the substitution
    $\mathrm{ArithVar}(m,B)\to\mathrm{Formula}(V)$ that sends the sign variable of the $t$-th
    input to $X_t^\pm$ and its $i$-th magnitude variable to $(X_t)_i$. -/)]
def assign (xs : Fin m → Interface V B) : ArithVar m B → Formula V
  | ArithVar.sign t => (xs t).sign
  | ArithVar.bit t i => (xs t).mag i

/-- The canonicality sequents of the `m` formal inputs. -/
@[blueprint "def:arith-canseqs"
  (statement := /-- The list $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})$ of the
    canonicality sequents of the $m$ formal inputs of width $B$. These are hypotheses of every
    law of the arithmetic package. -/)]
def canSeqs (m B : ℕ) : List (Sequent (ArithVar m B)) :=
  List.ofFn fun t : Fin m => (input t).canSeq

end ArithVar

/-- The data of an arithmetic package: formula tuples for binary addition, binary
multiplication, the sum of `m` numbers and the product of `m` numbers, over formal input bits.
The output widths are large enough for all inputs. -/
@[blueprint "def:arith-templates"
  (statement := /-- \emph{Arithmetic templates} are four families of interfaces over formal
    input bits:
    \begin{itemize}
    \item $\mathsf{Add}_B$, a $(B+1)$-interface, and $\mathsf{Mul}_B$, a $2B$-interface, over
      the bits of two formal $B$-interfaces;
    \item $\mathsf{Sum}_{m,B}$, a $(B+\lceil\log_2(m+1)\rceil)$-interface, and
      $\mathsf{Prod}_{m,B}$, an $(mB+1)$-interface, over the bits of $m$ formal $B$-interfaces,
    \end{itemize}
    for all $m,B\ge0$. No property is part of this definition. (The widths suffice:
    $|x+y|<2^{B+1}$, $|xy|<2^{2B}$, $|\sum_{t<m}x_t|\le m(2^B-1)<2^{B+\lceil\log_2(m+1)\rceil}$,
    $|\prod_{t<m}x_t|<2^{mB+1}$ for $|x|,|y|,|x_t|<2^B$.) -/)]
structure ArithTemplates : Type where
  /-- `add B`: the sum of two formal `B`-interfaces, a `(B+1)`-interface. -/
  add : (B : ℕ) → Interface (ArithVar 2 B) (B + 1)
  /-- `mul B`: the product of two formal `B`-interfaces, a `2B`-interface. -/
  mul : (B : ℕ) → Interface (ArithVar 2 B) (2 * B)
  /-- `sum m B`: the sum of `m` formal `B`-interfaces, a `(B + ⌈log₂ (m+1)⌉)`-interface. -/
  sum : (m B : ℕ) → Interface (ArithVar m B) (B + Nat.clog 2 (m + 1))
  /-- `prod m B`: the product of `m` formal `B`-interfaces, an `(mB+1)`-interface. -/
  prod : (m B : ℕ) → Interface (ArithVar m B) (m * B + 1)

namespace ArithTemplates

open ArithVar (input canSeqs)

variable {V : Type u} {B B' : ℕ} (T : ArithTemplates)

/-! #### Composite expressions -/

/-- `Add(x, y)` for two interfaces of the same width `B`: the template `add B` with the bits of
`x` and `y` substituted for the formal input bits. -/
@[blueprint "def:arith-addof"
  (statement := /-- For $B$-interfaces $x,y$ over $V$, $\mathsf{Add}(x,y)$ is the
    $(B+1)$-interface over $V$ obtained from the template $\mathsf{Add}_B$ by substituting the
    bits of $x$ and of $y$ for the bits of the first and of the second formal input. -/)]
def addOf (x y : Interface V B) : Interface V (B + 1) :=
  (T.add B).subst (ArithVar.assign ![x, y])

/-- `Mul(x, y)` for two interfaces of the same width `B`. -/
@[blueprint "def:arith-mulof"
  (statement := /-- For $B$-interfaces $x,y$ over $V$, $\mathsf{Mul}(x,y)$ is the
    $2B$-interface obtained from the template $\mathsf{Mul}_B$ by substituting the bits of $x$
    and of $y$ for the formal input bits. -/)]
def mulOf (x y : Interface V B) : Interface V (2 * B) :=
  (T.mul B).subst (ArithVar.assign ![x, y])

/-- `Sum_m(x_0, …, x_{m-1})` for `m` interfaces of the same width `B`. -/
@[blueprint "def:arith-sumof"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ over $V$,
    $\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ is the $(B+\lceil\log_2(m+1)\rceil)$-interface obtained
    from the template $\mathsf{Sum}_{m,B}$ by substituting the bits of $x_t$ for the bits of the
    $t$-th formal input. -/)]
def sumOf {m : ℕ} (xs : Fin m → Interface V B) : Interface V (B + Nat.clog 2 (m + 1)) :=
  (T.sum m B).subst (ArithVar.assign xs)

/-- `Prod_m(x_0, …, x_{m-1})` for `m` interfaces of the same width `B`. -/
@[blueprint "def:arith-prodof"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ over $V$,
    $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ is the $(mB+1)$-interface obtained from the template
    $\mathsf{Prod}_{m,B}$ by substituting the bits of $x_t$ for the bits of the $t$-th formal
    input. -/)]
def prodOf {m : ℕ} (xs : Fin m → Interface V B) : Interface V (m * B + 1) :=
  (T.prod m B).subst (ArithVar.assign xs)

/-- `Add(x, y)` for interfaces of two widths: both are padded to the larger width first. -/
@[blueprint "def:arith-addpad"
  (statement := /-- For a $B$-interface $x$ and a $B'$-interface $y$, with $W=\max(B,B')$:
    $\mathsf{Add}(x,y):=\mathsf{Add}(\mathrm{pad}_W(x),\mathrm{pad}_W(y))$, a
    $(W+1)$-interface. -/)]
def addPad (x : Interface V B) (y : Interface V B') : Interface V (max B B' + 1) :=
  T.addOf (x.pad (le_max_left B B')) (y.pad (le_max_right B B'))

/-- `Mul(x, y)` for interfaces of two widths: both are padded to the larger width first. -/
@[blueprint "def:arith-mulpad"
  (statement := /-- For a $B$-interface $x$ and a $B'$-interface $y$, with $W=\max(B,B')$:
    $\mathsf{Mul}(x,y):=\mathsf{Mul}(\mathrm{pad}_W(x),\mathrm{pad}_W(y))$, a
    $2W$-interface. -/)]
def mulPad (x : Interface V B) (y : Interface V B') : Interface V (2 * max B B') :=
  T.mulOf (x.pad (le_max_left B B')) (y.pad (le_max_right B B'))

/-! #### The laws of the package

In all laws `x`, `y`, `z` (`input 0`, `input 1`, `input 2`) and `x_t` (`input t`) are formal
inputs of width `B`, and the canonicality sequents of all formal inputs are hypotheses. -/

/-! ##### I2: canonical outputs and padding coherence -/

/-- I2: `Can(x), Can(y) ⊢ Can(Add(x, y))`. -/
@[blueprint "def:arith-law-add-can"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y)\vdash\mathrm{Can}(\mathsf{Add}(x,y))$
    on two formal $B$-interfaces $x,y$. -/)]
def addCanLaw (B : ℕ) : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B
  concl := [(T.addOf (input 0) (input 1)).canSeq]

/-- I2: `Can(x), Can(y) ⊢ Can(Mul(x, y))`. -/
@[blueprint "def:arith-law-mul-can"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y)\vdash\mathrm{Can}(\mathsf{Mul}(x,y))$
    on two formal $B$-interfaces $x,y$. -/)]
def mulCanLaw (B : ℕ) : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B
  concl := [(T.mulOf (input 0) (input 1)).canSeq]

/-- I2: `Can(x_0), …, Can(x_{m-1}) ⊢ Can(Sum_m(x_0, …, x_{m-1}))`. -/
@[blueprint "def:arith-law-sum-can"
  (statement := /-- The law $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})\vdash
    \mathrm{Can}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}))$ on $m$ formal $B$-interfaces. -/)]
def sumCanLaw (m B : ℕ) : Law (ArithVar m B) where
  hyps := canSeqs m B
  concl := [(T.sumOf fun t : Fin m => input t).canSeq]

/-- I2: `Can(x_0), …, Can(x_{m-1}) ⊢ Can(Prod_m(x_0, …, x_{m-1}))`. -/
@[blueprint "def:arith-law-prod-can"
  (statement := /-- The law $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})\vdash
    \mathrm{Can}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}))$ on $m$ formal $B$-interfaces. -/)]
def prodCanLaw (m B : ℕ) : Law (ArithVar m B) where
  hyps := canSeqs m B
  concl := [(T.prodOf fun t : Fin m => input t).canSeq]

/-- I2: `Can(x), Can(y) ⊢ Add_{B'}(pad x, pad y) ≐ Add_B(x, y)` for `B ≤ B'`. -/
@[blueprint "def:arith-law-add-padding"
  (statement := /-- For $B\le B'$, the law
    $\mathrm{Can}(x),\mathrm{Can}(y)\vdash\mathsf{Add}_{B'}(\mathrm{pad}_{B'}x,
    \mathrm{pad}_{B'}y)\doteq\mathsf{Add}_B(x,y)$ on two formal $B$-interfaces: the output of
    the wider template on padded inputs is the padded output. -/)]
def addPaddingLaw (B B' : ℕ) (h : B ≤ B') : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B
  concl := T.addOf ((input 0).pad h) ((input 1).pad h) ≐ T.addOf (input 0) (input 1)

/-- I2: `Can(x), Can(y) ⊢ Mul_{B'}(pad x, pad y) ≐ Mul_B(x, y)` for `B ≤ B'`. -/
@[blueprint "def:arith-law-mul-padding"
  (statement := /-- For $B\le B'$, the law
    $\mathrm{Can}(x),\mathrm{Can}(y)\vdash\mathsf{Mul}_{B'}(\mathrm{pad}_{B'}x,
    \mathrm{pad}_{B'}y)\doteq\mathsf{Mul}_B(x,y)$ on two formal $B$-interfaces. -/)]
def mulPaddingLaw (B B' : ℕ) (h : B ≤ B') : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B
  concl := T.mulOf ((input 0).pad h) ((input 1).pad h) ≐ T.mulOf (input 0) (input 1)

/-- I2: `Can(x⃗) ⊢ Sum_{m,B'}(pad x_0, …, pad x_{m-1}) ≐ Sum_{m,B}(x_0, …, x_{m-1})` for
`B ≤ B'`. -/
@[blueprint "def:arith-law-sum-padding"
  (statement := /-- For $B\le B'$, the law
    $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})\vdash\mathsf{Sum}_{m,B'}(\mathrm{pad}_{B'}x_0,
    \dots,\mathrm{pad}_{B'}x_{m-1})\doteq\mathsf{Sum}_{m,B}(x_0,\dots,x_{m-1})$ on $m$ formal
    $B$-interfaces. -/)]
def sumPaddingLaw (m B B' : ℕ) (h : B ≤ B') : Law (ArithVar m B) where
  hyps := canSeqs m B
  concl := (T.sumOf fun t : Fin m => (input t).pad h) ≐ T.sumOf fun t : Fin m => input t

/-- I2: `Can(x⃗) ⊢ Prod_{m,B'}(pad x_0, …, pad x_{m-1}) ≐ Prod_{m,B}(x_0, …, x_{m-1})` for
`B ≤ B'`. -/
@[blueprint "def:arith-law-prod-padding"
  (statement := /-- For $B\le B'$, the law
    $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})\vdash\mathsf{Prod}_{m,B'}(\mathrm{pad}_{B'}x_0,
    \dots,\mathrm{pad}_{B'}x_{m-1})\doteq\mathsf{Prod}_{m,B}(x_0,\dots,x_{m-1})$ on $m$ formal
    $B$-interfaces. -/)]
def prodPaddingLaw (m B B' : ℕ) (h : B ≤ B') : Law (ArithVar m B) where
  hyps := canSeqs m B
  concl := (T.prodOf fun t : Fin m => (input t).pad h) ≐ T.prodOf fun t : Fin m => input t

/-! ##### I3: commutative ring, order, integrality -/

/-- I3: `Can(x), Can(y) ⊢ Add(x, y) ≐ Add(y, x)`. -/
@[blueprint "def:arith-law-add-comm"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y)\vdash
    \mathsf{Add}(x,y)\doteq\mathsf{Add}(y,x)$ on two formal $B$-interfaces. -/)]
def addCommLaw (B : ℕ) : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B
  concl := T.addOf (input 0) (input 1) ≐ T.addOf (input 1) (input 0)

/-- I3: `Can(x), Can(y), Can(z) ⊢ Add(Add(x, y), z) ≐ Add(x, Add(y, z))` (the outer additions
pad `z`, respectively `x`, to the width `B + 1`). -/
@[blueprint "def:arith-law-add-assoc"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y),\mathrm{Can}(z)\vdash
    \mathsf{Add}(\mathsf{Add}(x,y),z)\doteq\mathsf{Add}(x,\mathsf{Add}(y,z))$ on three formal
    $B$-interfaces; the outer additions are at width $B+1$, after padding. -/)]
def addAssocLaw (B : ℕ) : Law (ArithVar 3 B) where
  hyps := canSeqs 3 B
  concl := T.addPad (T.addOf (input 0) (input 1)) (input 2) ≐
    T.addPad (input 0) (T.addOf (input 1) (input 2))

/-- I3: `Can(x) ⊢ Add(x, 0) ≐ x`. -/
@[blueprint "def:arith-law-add-zero"
  (statement := /-- The law $\mathrm{Can}(x)\vdash\mathsf{Add}(x,\underline0)\doteq x$ on one
    formal $B$-interface, with the constant $\underline0$ at width $B$. -/)]
def addZeroLaw (B : ℕ) : Law (ArithVar 1 B) where
  hyps := canSeqs 1 B
  concl := T.addOf (input 0) (Interface.const B 0) ≐ input 0

/-- I3: `Can(x) ⊢ Add(x, Neg x) ≐ 0`. -/
@[blueprint "def:arith-law-add-neg"
  (statement := /-- The law $\mathrm{Can}(x)\vdash\mathsf{Add}(x,\mathsf{Neg}(x))\doteq
    \underline0$ on one formal $B$-interface. -/)]
def addNegLaw (B : ℕ) : Law (ArithVar 1 B) where
  hyps := canSeqs 1 B
  concl := T.addOf (input 0) (input 0).neg ≐ Interface.const (B + 1) 0

/-- I3: `Can(x), Can(y) ⊢ Mul(x, y) ≐ Mul(y, x)`. -/
@[blueprint "def:arith-law-mul-comm"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y)\vdash
    \mathsf{Mul}(x,y)\doteq\mathsf{Mul}(y,x)$ on two formal $B$-interfaces. -/)]
def mulCommLaw (B : ℕ) : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B
  concl := T.mulOf (input 0) (input 1) ≐ T.mulOf (input 1) (input 0)

/-- I3: `Can(x), Can(y), Can(z) ⊢ Mul(Mul(x, y), z) ≐ Mul(x, Mul(y, z))` (the outer
multiplications pad `z`, respectively `x`, to the width `2B`). -/
@[blueprint "def:arith-law-mul-assoc"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y),\mathrm{Can}(z)\vdash
    \mathsf{Mul}(\mathsf{Mul}(x,y),z)\doteq\mathsf{Mul}(x,\mathsf{Mul}(y,z))$ on three formal
    $B$-interfaces; the outer multiplications are at width $\max(2B,B)$, after padding. -/)]
def mulAssocLaw (B : ℕ) : Law (ArithVar 3 B) where
  hyps := canSeqs 3 B
  concl := T.mulPad (T.mulOf (input 0) (input 1)) (input 2) ≐
    T.mulPad (input 0) (T.mulOf (input 1) (input 2))

/-- I3: `Can(x) ⊢ Mul(x, 1) ≐ x`. -/
@[blueprint "def:arith-law-mul-one"
  (statement := /-- The law $\mathrm{Can}(x)\vdash\mathsf{Mul}(x,\underline1)\doteq x$ on one
    formal $B$-interface, with the constant $\underline1$ at width $B$ ($B\ge1$). -/)]
def mulOneLaw (B : ℕ) : Law (ArithVar 1 B) where
  hyps := canSeqs 1 B
  concl := T.mulOf (input 0) (Interface.const B 1) ≐ input 0

/-- I3: `Can(x), Can(y), Can(z) ⊢ Mul(x, Add(y, z)) ≐ Add(Mul(x, y), Mul(x, z))`. -/
@[blueprint "def:arith-law-mul-add"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y),\mathrm{Can}(z)\vdash
    \mathsf{Mul}(x,\mathsf{Add}(y,z))\doteq\mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))$ on
    three formal $B$-interfaces; the multiplication on the left is at width $B+1$, after padding
    $x$. -/)]
def mulAddLaw (B : ℕ) : Law (ArithVar 3 B) where
  hyps := canSeqs 3 B
  concl := T.mulPad (input 0) (T.addOf (input 1) (input 2)) ≐
    T.addOf (T.mulOf (input 0) (input 1)) (T.mulOf (input 0) (input 2))

/-- I3 (O1): `Can(x) ⊢ nn(Mul(x, x))`: a square is nonnegative. -/
@[blueprint "def:arith-law-sq-nonneg"
  (statement := /-- The law $\mathrm{Can}(x)\vdash\bigl(\mathsf{Mul}(x,x)^\pm\Rightarrow\bigr)$
    on one formal $B$-interface: the sign bit of a square is false. -/)]
def sqNonnegLaw (B : ℕ) : Law (ArithVar 1 B) where
  hyps := canSeqs 1 B
  concl := [(T.mulOf (input 0) (input 0)).nnSeq]

/-- I3 (O2): `Can(x), Can(y), nn(x), nn(y) ⊢ nn(Add(x, y))`. -/
@[blueprint "def:arith-law-add-nonneg"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y),\ (x^\pm\Rightarrow),\
    (y^\pm\Rightarrow)\vdash\bigl(\mathsf{Add}(x,y)^\pm\Rightarrow\bigr)$ on two formal
    $B$-interfaces: a sum of nonnegative numbers is nonnegative. -/)]
def addNonnegLaw (B : ℕ) : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B ++ [(input 0).nnSeq, (input 1).nnSeq]
  concl := [(T.addOf (input 0) (input 1)).nnSeq]

/-- I3 (O3): `Can(x), Can(y), nn(x), nn(y), Add(x, y) ≐ 0 ⊢ x ≐ 0`: a nonnegative summand of a
zero sum of nonnegative numbers vanishes. -/
@[blueprint "def:arith-law-add-eq-zero"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y),\ (x^\pm\Rightarrow),\
    (y^\pm\Rightarrow),\ \mathsf{Add}(x,y)\doteq\underline0\vdash x\doteq\underline0$ on two
    formal $B$-interfaces (the sequents of $\mathsf{Add}(x,y)\doteq\underline0$ are
    hypotheses). -/)]
def addEqZeroLaw (B : ℕ) : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B ++ [(input 0).nnSeq, (input 1).nnSeq] ++
    (T.addOf (input 0) (input 1) ≐ Interface.const (B + 1) 0)
  concl := input 0 ≐ Interface.const B 0

/-- I3 (O4): `Can(x), Can(y), x ≠ 0, Mul(x, y) ≐ 0 ⊢ y ≐ 0`: no zero divisors. -/
@[blueprint "def:arith-law-mul-eq-zero"
  (statement := /-- The law $\mathrm{Can}(x),\mathrm{Can}(y),\ (\Rightarrow x_0,\dots,x_{B-1}),\
    \mathsf{Mul}(x,y)\doteq\underline0\vdash y\doteq\underline0$ on two formal $B$-interfaces:
    there are no zero divisors (the hypothesis $\Rightarrow x_0,\dots,x_{B-1}$ says $x\ne0$). -/)]
def mulEqZeroLaw (B : ℕ) : Law (ArithVar 2 B) where
  hyps := canSeqs 2 B ++ [(input 0).nzSeq] ++
    (T.mulOf (input 0) (input 1) ≐ Interface.const (2 * B) 0)
  concl := input 1 ≐ Interface.const B 0

/-! ##### I4: one-step recurrences -/

/-- I4: `Can(x_0), …, Can(x_m) ⊢ Sum_{m+1}(x_0, …, x_m) ≐ Add(Sum_m(x_0, …, x_{m-1}), x_m)`
(the addition pads `x_m` to the width of `Sum_m`). -/
@[blueprint "def:arith-law-sum-succ"
  (statement := /-- The law $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_m)\vdash
    \mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)$
    on $m+1$ formal $B$-interfaces; the addition is at width $B+\lceil\log_2(m+1)\rceil$, after
    padding $x_m$. -/)]
def sumSuccLaw (m B : ℕ) : Law (ArithVar (m + 1) B) where
  hyps := canSeqs (m + 1) B
  concl := (T.sumOf fun t : Fin (m + 1) => input t) ≐
    T.addPad (T.sumOf fun t : Fin m => input t.castSucc) (input (Fin.last m))

/-- I4: `Can(x_0), …, Can(x_m) ⊢ Prod_{m+1}(x_0, …, x_m) ≐ Mul(Prod_m(x_0, …, x_{m-1}), x_m)`
(the multiplication pads both factors to the width `max (mB+1) B`). -/
@[blueprint "def:arith-law-prod-succ"
  (statement := /-- The law $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_m)\vdash
    \mathsf{Prod}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Mul}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}),x_m)$
    on $m+1$ formal $B$-interfaces; the multiplication is at width $\max(mB+1,B)$, after
    padding. -/)]
def prodSuccLaw (m B : ℕ) : Law (ArithVar (m + 1) B) where
  hyps := canSeqs (m + 1) B
  concl := (T.prodOf fun t : Fin (m + 1) => input t) ≐
    T.mulPad (T.prodOf fun t : Fin m => input t.castSucc) (input (Fin.last m))

end ArithTemplates

/-! ### The arithmetic package -/

open ArithVar (input) in
/-- The arithmetic package `Arith(d₀, c₀)`: arithmetic templates together with the syntactic
bounds I0, the semantic correctness I1 and the PTK-derivability of the laws I2–I4, for all
widths `B ≥ 1`. This is the only hypothesis of the main theorem; see the module docstring. -/
@[blueprint "def:arith-package"
  (statement := /-- An \emph{arithmetic package} consists of arithmetic templates
    $\mathsf{Add}_B,\mathsf{Mul}_B,\mathsf{Sum}_{m,B},\mathsf{Prod}_{m,B}$, two constants
    $d_0,c_0\in\mathbb N$, and proofs of the following for all $m\ge0$, all $B\ge1$ and all
    $B'\ge B$. Write $s_B:=c_0B^{c_0}$ and $s_{m,B}:=c_0(m+B)^{c_0}$; $x,y,z,x_t$ are the formal
    inputs.
    \begin{itemize}
    \item[\textbf{I0}] (syntax) $\mathsf{Add}_B$ and $\mathsf{Mul}_B$ have depth $\le d_0$ and
      size $\le s_B$; $\mathsf{Sum}_{m,B}$ and $\mathsf{Prod}_{m,B}$ have depth $\le d_0$ and
      size $\le s_{m,B}$.
    \item[\textbf{I1}] (semantics) For every assignment $\sigma$ of the formal input bits:
      $\mathrm{val}_\sigma\mathsf{Add}_B=\mathrm{val}_\sigma x+\mathrm{val}_\sigma y$,
      $\mathrm{val}_\sigma\mathsf{Mul}_B=\mathrm{val}_\sigma x\cdot\mathrm{val}_\sigma y$,
      $\mathrm{val}_\sigma\mathsf{Sum}_{m,B}=\sum_{t<m}\mathrm{val}_\sigma x_t$,
      $\mathrm{val}_\sigma\mathsf{Prod}_{m,B}=\prod_{t<m}\mathrm{val}_\sigma x_t$, and the four
      outputs are canonical under $\sigma$.
    \item[\textbf{I2}] (canonical outputs, padding) The laws
      $\vdash\mathrm{Can}(\mathsf{Op}(\vec x))$ are derivable with depth $d_0$ and size $s_B$
      ($\mathsf{Add},\mathsf{Mul}$), $s_{m,B}$ ($\mathsf{Sum}_m,\mathsf{Prod}_m$); the laws
      $\vdash\mathsf{Op}_{B'}(\mathrm{pad}_{B'}\vec x)\doteq\mathsf{Op}_B(\vec x)$ with depth
      $d_0$ and size $s_{B'}$, respectively $s_{m,B'}$.
    \item[\textbf{I3}] (ring, order, integrality) The following laws are derivable with depth
      $d_0$ and size $s_B$: $\mathsf{Add}(x,y)\doteq\mathsf{Add}(y,x)$;
      $\mathsf{Add}(\mathsf{Add}(x,y),z)\doteq\mathsf{Add}(x,\mathsf{Add}(y,z))$;
      $\mathsf{Add}(x,\underline0)\doteq x$; $\mathsf{Add}(x,\mathsf{Neg}\,x)\doteq\underline0$;
      $\mathsf{Mul}(x,y)\doteq\mathsf{Mul}(y,x)$;
      $\mathsf{Mul}(\mathsf{Mul}(x,y),z)\doteq\mathsf{Mul}(x,\mathsf{Mul}(y,z))$;
      $\mathsf{Mul}(x,\underline1)\doteq x$;
      $\mathsf{Mul}(x,\mathsf{Add}(y,z))\doteq\mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))$;
      $\vdash\mathrm{nn}(\mathsf{Mul}(x,x))$;
      $\mathrm{nn}(x),\mathrm{nn}(y)\vdash\mathrm{nn}(\mathsf{Add}(x,y))$;
      $\mathrm{nn}(x),\mathrm{nn}(y),\mathsf{Add}(x,y)\doteq\underline0\vdash x\doteq\underline0$;
      $x\ne0,\ \mathsf{Mul}(x,y)\doteq\underline0\vdash y\doteq\underline0$.
    \item[\textbf{I4}] (recurrences) The laws
      $\mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)$
      and
      $\mathsf{Prod}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Mul}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}),x_m)$
      are derivable with depth $d_0$ and size $s_{m+1,B}$.
    \end{itemize}
    Every law has the canonicality sequents of all its formal inputs among its hypotheses.
    The existence of an arithmetic package is not proved in this project; the paper derives it
    from the bounded-arithmetic literature (propositional translation of $VTC^0$:
    Cook--Nguyen, Nguyen--Cook; iterated multiplication: Je\v{r}\'abek 2022, Theorem 8.6; as
    cited by the paper, not checked against the sources). -/)]
structure ArithPackage extends ArithTemplates where
  /-- The depth constant: bounds the depth of the templates and of all derivations. -/
  d₀ : ℕ
  /-- The size constant: all sizes are at most `c₀ (m + B)^c₀`. -/
  c₀ : ℕ
  -- I0: syntax
  /-- I0: `add B` has depth at most `d₀`. -/
  depth_add_le : ∀ B : ℕ, 1 ≤ B → (add B).depth ≤ d₀
  /-- I0: `add B` has size at most `c₀ B^c₀`. -/
  size_add_le : ∀ B : ℕ, 1 ≤ B → (add B).size ≤ c₀ * B ^ c₀
  /-- I0: `mul B` has depth at most `d₀`. -/
  depth_mul_le : ∀ B : ℕ, 1 ≤ B → (mul B).depth ≤ d₀
  /-- I0: `mul B` has size at most `c₀ B^c₀`. -/
  size_mul_le : ∀ B : ℕ, 1 ≤ B → (mul B).size ≤ c₀ * B ^ c₀
  /-- I0: `sum m B` has depth at most `d₀`. -/
  depth_sum_le : ∀ m B : ℕ, 1 ≤ B → (sum m B).depth ≤ d₀
  /-- I0: `sum m B` has size at most `c₀ (m + B)^c₀`. -/
  size_sum_le : ∀ m B : ℕ, 1 ≤ B → (sum m B).size ≤ c₀ * (m + B) ^ c₀
  /-- I0: `prod m B` has depth at most `d₀`. -/
  depth_prod_le : ∀ m B : ℕ, 1 ≤ B → (prod m B).depth ≤ d₀
  /-- I0: `prod m B` has size at most `c₀ (m + B)^c₀`. -/
  size_prod_le : ∀ m B : ℕ, 1 ≤ B → (prod m B).size ≤ c₀ * (m + B) ^ c₀
  -- I1: semantics
  /-- I1: the value of `add B` is the sum of the values of the two inputs. -/
  val_add : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool,
    (add B).val σ = (input 0).val σ + (input 1).val σ
  /-- I1: `add B` is canonical under every assignment. -/
  isCan_add : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool, (add B).IsCan σ
  /-- I1: the value of `mul B` is the product of the values of the two inputs. -/
  val_mul : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool,
    (mul B).val σ = (input 0).val σ * (input 1).val σ
  /-- I1: `mul B` is canonical under every assignment. -/
  isCan_mul : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool, (mul B).IsCan σ
  /-- I1: the value of `sum m B` is the sum of the values of the `m` inputs. -/
  val_sum : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool,
    (sum m B).val σ = ∑ t : Fin m, (input t).val σ
  /-- I1: `sum m B` is canonical under every assignment. -/
  isCan_sum : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool, (sum m B).IsCan σ
  /-- I1: the value of `prod m B` is the product of the values of the `m` inputs. -/
  val_prod : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool,
    (prod m B).val σ = ∏ t : Fin m, (input t).val σ
  /-- I1: `prod m B` is canonical under every assignment. -/
  isCan_prod : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool, (prod m B).IsCan σ
  -- I2: canonical outputs and padding coherence
  /-- I2: `Can(x), Can(y) ⊢ Can(Add(x, y))` is derivable. -/
  addCanLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.addCanLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I2: `Can(x), Can(y) ⊢ Can(Mul(x, y))` is derivable. -/
  mulCanLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.mulCanLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I2: `Can(x⃗) ⊢ Can(Sum_m(x⃗))` is derivable. -/
  sumCanLaw_derivable : ∀ m B : ℕ, 1 ≤ B →
    (toArithTemplates.sumCanLaw m B).Derivable d₀ (c₀ * (m + B) ^ c₀)
  /-- I2: `Can(x⃗) ⊢ Can(Prod_m(x⃗))` is derivable. -/
  prodCanLaw_derivable : ∀ m B : ℕ, 1 ≤ B →
    (toArithTemplates.prodCanLaw m B).Derivable d₀ (c₀ * (m + B) ^ c₀)
  /-- I2: `Add_{B'}(pad x, pad y) ≐ Add_B(x, y)` is derivable (size bound in `B'`). -/
  addPaddingLaw_derivable : ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (toArithTemplates.addPaddingLaw B B' h).Derivable d₀ (c₀ * B' ^ c₀)
  /-- I2: `Mul_{B'}(pad x, pad y) ≐ Mul_B(x, y)` is derivable (size bound in `B'`). -/
  mulPaddingLaw_derivable : ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (toArithTemplates.mulPaddingLaw B B' h).Derivable d₀ (c₀ * B' ^ c₀)
  /-- I2: `Sum_{m,B'}(pad x⃗) ≐ Sum_{m,B}(x⃗)` is derivable (size bound in `m + B'`). -/
  sumPaddingLaw_derivable : ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (toArithTemplates.sumPaddingLaw m B B' h).Derivable d₀ (c₀ * (m + B') ^ c₀)
  /-- I2: `Prod_{m,B'}(pad x⃗) ≐ Prod_{m,B}(x⃗)` is derivable (size bound in `m + B'`). -/
  prodPaddingLaw_derivable : ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    (toArithTemplates.prodPaddingLaw m B B' h).Derivable d₀ (c₀ * (m + B') ^ c₀)
  -- I3: commutative ring, order, integrality
  /-- I3: commutativity of addition is derivable. -/
  addCommLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.addCommLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: associativity of addition is derivable. -/
  addAssocLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.addAssocLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: `Add(x, 0) ≐ x` is derivable. -/
  addZeroLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.addZeroLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: `Add(x, Neg x) ≐ 0` is derivable. -/
  addNegLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.addNegLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: commutativity of multiplication is derivable. -/
  mulCommLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.mulCommLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: associativity of multiplication is derivable. -/
  mulAssocLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.mulAssocLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: `Mul(x, 1) ≐ x` is derivable. -/
  mulOneLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.mulOneLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: distributivity is derivable. -/
  mulAddLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.mulAddLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3 (O1): nonnegativity of squares is derivable. -/
  sqNonnegLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.sqNonnegLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3 (O2): nonnegativity of a sum of nonnegative numbers is derivable. -/
  addNonnegLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.addNonnegLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3 (O3): "a nonnegative summand of a zero sum vanishes" is derivable. -/
  addEqZeroLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.addEqZeroLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3 (O4): "no zero divisors" is derivable. -/
  mulEqZeroLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    (toArithTemplates.mulEqZeroLaw B).Derivable d₀ (c₀ * B ^ c₀)
  -- I4: one-step recurrences
  /-- I4: `Sum_{m+1}(x_0..x_m) ≐ Add(Sum_m(x_0..x_{m-1}), x_m)` is derivable. -/
  sumSuccLaw_derivable : ∀ m B : ℕ, 1 ≤ B →
    (toArithTemplates.sumSuccLaw m B).Derivable d₀ (c₀ * (m + 1 + B) ^ c₀)
  /-- I4: `Prod_{m+1}(x_0..x_m) ≐ Mul(Prod_m(x_0..x_{m-1}), x_m)` is derivable. -/
  prodSuccLaw_derivable : ∀ m B : ℕ, 1 ≤ B →
    (toArithTemplates.prodSuccLaw m B).Derivable d₀ (c₀ * (m + 1 + B) ^ c₀)

end TC0SubExp
