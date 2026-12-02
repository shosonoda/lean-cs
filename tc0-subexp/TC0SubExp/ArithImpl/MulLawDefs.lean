import TC0SubExp.ArithImpl.MulDefs
import TC0SubExp.ArithImpl.SumLawDefs

/-!
# The laws of the multiplication family (definitions)

Definition module: the **statements** of the PTK lemmas from which the eight derivability
fields of the multiplication package (`mulCanLaw`, `mulPaddingLaw`, `mulCommLaw`, `mulAssocLaw`,
`mulOneLaw`, `mulAddLaw`, `sqNonnegLaw`, `mulEqZeroLaw` of `TC0SubExp.Defs.Arith`) are
obtained, as computable `Law`-valued functions. The derivability statements are in
`TC0SubExp.ArithImpl.MulLaws*`; every law of this file is tested for validity on all
assignments for small parameters in `TC0SubExp.ArithImpl.MulTest`. The conventions are those of
`TC0SubExp.ArithImpl.AddLawDefs` (`X ≡ₙ Y` is `BitSeq.eqSeqs X Y n`, "the bits `a, …, b - 1` of
`X` are false" is `BitSeq.zeroSeqs X a b`); every law is a function of arbitrary operands. The

## Laws of the unsigned iterated sum over lists (generic; none uses the construction)

All of them follow from the unsigned recurrence `usumConsLaw` (and `usumNilLaw`) by unrolled
inductions over the list.

* `usumCongrLaw b Xs Ys n`: entrywise `≡ₙ` lists have `≡ₙ` sums.
* `usumZeroLaw b Xs n`: a sum of zeros is zero.
* `usumAddLaw b Xs Ys n` (linearity): `usum (Xs + Ys) ≡ₙ usum Xs + usum Ys`, entrywise sums.
* `usumSwapLaw b b' A r c n` (interchange of two summations):
  `Σ_{j<r} Σ_{k<c} A j k ≡ₙ Σ_{k<c} Σ_{j<r} A j k`.
* `scaleAddLaw a j Y Z n`: `a · 2^j · (Y + Z) ≡ₙ a · 2^j · Y + a · 2^j · Z`.
* `scaleCommLaw a c j k Y n`: `a · 2^j · (c · 2^k · Y) ≡ₙ c · 2^k · (a · 2^j · Y)`.
* `usumScaleLaw b a j Ls n` (homogeneity): `a · 2^j · usum Ls ≡ₙ usum (a · 2^j · L)_{L ∈ Ls}`.
* `usumEqZeroLaw b Xs W n`: the summands of a zero sum without overflow are zero.

## Laws of the unsigned product

* `umulCongrLaw`, `umulZeroLeftLaw`, `umulZeroRightLaw`: congruence, zero.
* `umulAddLaw b B X Y Z n` (left distributivity): `X · (Y + Z) ≡ₙ X · Y + X · Z`.
* `umulHighLaw b B X Y B' n` (**the exact width**): `Y < 2^B'` gives `X · Y < 2^(B + B')`.
* `umulOneLaw b B X n`: `X · 1 ≡ₙ X mod 2^B` (a number is the sum of its bits).
* `umulWidthLaw b b' B B' X Y n`: partial products of false bits of `X` can be dropped.
* `umulLeftCommLaw b b' B B' X Z Y n` (**the core**): `X · (Z · Y) ≡ₙ Z · (X · Y)`.
* `umulCommLaw b b' B B' X Y n`: `X · Y ≡ₙ Y · X` for `X < 2^B`, `Y < 2^B'`.
* `umulAssocLaw b₁ b₂ b₃ B₁ B₂ X Y Z n`: `(X · Y) · Z ≡ₙ X · (Y · Z)`.
* `umulEqZeroLaw b B X Y B' n`: no zero divisors.

## The signed layer

* `mulPartsLaw x y n`, `mulPartsNegLaw x y n`: the positive and the negative part of
  `mulI x y` are the unsigned products of `|x|` with the parts of `y` (exchanged if `x` is
  negative). This is the law that connects the sign-magnitude product with the normal forms
  of addition (distributivity).

`mulD₀` is the depth constant of the constructed multiplication package.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Laws of the unsigned iterated sum over lists -/

/-- Congruence of the unsigned iterated sum: entrywise `≡ₙ` lists have `≡ₙ` sums. -/
@[blueprint "def:arith-mul-law-usumcongr"
  (statement := /-- \emph{Congruence of the unsigned iterated sum.} For lists
    $X^{(1)},\dots,X^{(m)}$ and $Y^{(1)},\dots,Y^{(m)}$ of bit sequences:
    \[ X^{(t)}\equiv_nY^{(t)}\ (t\le m)\ \vdash\
       \mathrm{usum}_b(X^{(1)},\dots,X^{(m)})\equiv_n\mathrm{usum}_b(Y^{(1)},\dots,Y^{(m)}). \]
    It is valid for two lists of the same length $m\le2^b$, $b\ge1$. -/)]
def usumCongrLaw (b : ℕ) (Xs Ys : List (BitSeq V)) (n : ℕ) : Law V where
  hyps := (List.zip Xs Ys).flatMap fun p => BitSeq.eqSeqs p.1 p.2 n
  concl := BitSeq.eqSeqs (usumB b Xs) (usumB b Ys) n

/-- A sum of zeros is zero. -/
@[blueprint "def:arith-mul-law-usumzero"
  (statement := /-- \emph{A sum of zeros is zero:}
    $X^{(t)}\equiv_n\underline0\ (t\le m)\vdash
    \mathrm{usum}_b(X^{(1)},\dots,X^{(m)})\equiv_n\underline0$. It is valid for $b\ge1$ and
    $m\le2^b$. -/)]
def usumZeroLaw (b : ℕ) (Xs : List (BitSeq V)) (n : ℕ) : Law V where
  hyps := Xs.flatMap fun X => BitSeq.zeroSeqs X 0 n
  concl := BitSeq.zeroSeqs (usumB b Xs) 0 n

/-- Linearity of the unsigned iterated sum: the sum of the entrywise sums of two lists is the
sum of the two sums. -/
@[blueprint "def:arith-mul-law-usumadd"
  (statement := /-- \emph{Linearity of the unsigned iterated sum:}
    \[ \vdash\mathrm{usum}_b(X^{(1)}+Y^{(1)},\dots,X^{(m)}+Y^{(m)})\equiv_n
       \mathrm{usum}_b(X^{(1)},\dots,X^{(m)})+\mathrm{usum}_b(Y^{(1)},\dots,Y^{(m)}). \]
    It is valid for two lists of the same length $m\le2^b$, $b\ge1$. -/)]
def usumAddLaw (b : ℕ) (Xs Ys : List (BitSeq V)) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (usumB b (List.zipWith uadd Xs Ys)) (uadd (usumB b Xs) (usumB b Ys)) n

/-- Interchange of two summations: for a matrix `A j k` of bit sequences with `r` rows and `c`
columns, the sum (block length `b`) of the row sums (block length `b'`) is the sum (block
length `b'`) of the column sums (block length `b`). -/
@[blueprint "def:arith-mul-law-usumswap"
  (statement := /-- \emph{Interchange of two summations.} For bit sequences $A_{j,k}$
    ($j<r$, $k<c$):
    \[ \vdash\mathrm{usum}_b\bigl(\mathrm{usum}_{b'}(A_{j,k})_{k<c}\bigr)_{j<r}\equiv_n
       \mathrm{usum}_{b'}\bigl(\mathrm{usum}_b(A_{j,k})_{j<r}\bigr)_{k<c} \]
    (all lists in the order of decreasing indices). It is valid for $b,b'\ge1$, $r\le2^b$ and
    $c\le2^{b'}$. -/)]
def usumSwapLaw (b b' : ℕ) (A : ℕ → ℕ → BitSeq V) (r c n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs
    (usumB b (BitSeq.revList r fun j => usumB b' (BitSeq.revList c fun k => A j k)))
    (usumB b' (BitSeq.revList c fun k => usumB b (BitSeq.revList r fun j => A j k))) n

/-- Scaling distributes over addition: `a · 2^j · (Y + Z) ≡ₙ a · 2^j · Y + a · 2^j · Z`. -/
@[blueprint "def:arith-mul-law-scaleadd"
  (statement := /-- \emph{Scaling distributes over addition:}
    $\vdash a\cdot2^j\cdot(Y+Z)\equiv_na\cdot2^j\cdot Y+a\cdot2^j\cdot Z$, for a formula $a$,
    a shift $j$ and bit sequences $Y,Z$. -/)]
def scaleAddLaw (a : Formula V) (j : ℕ) (Y Z : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (scaleSeq a j (uadd Y Z)) (uadd (scaleSeq a j Y) (scaleSeq a j Z)) n

/-- Two scalings commute: `a · 2^j · (c · 2^k · Y) ≡ₙ c · 2^k · (a · 2^j · Y)`. -/
@[blueprint "def:arith-mul-law-scalecomm"
  (statement := /-- \emph{Two scalings commute:}
    $\vdash a\cdot2^j\cdot(c\cdot2^k\cdot Y)\equiv_nc\cdot2^k\cdot(a\cdot2^j\cdot Y)$ (at a
    position $i\ge j+k$ both bits are conjunctions of $a$, $c$ and $Y_{i-j-k}$, and below
    $j+k$ both are false). -/)]
def scaleCommLaw (a c : Formula V) (j k : ℕ) (Y : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (scaleSeq a j (scaleSeq c k Y)) (scaleSeq c k (scaleSeq a j Y)) n

/-- Homogeneity of the unsigned iterated sum: scaling a sum is the sum of the scaled
summands. -/
@[blueprint "def:arith-mul-law-usumscale"
  (statement := /-- \emph{Homogeneity of the unsigned iterated sum:}
    \[ \vdash a\cdot2^j\cdot\mathrm{usum}_b(L^{(1)},\dots,L^{(m)})\equiv_n
       \mathrm{usum}_b(a\cdot2^j\cdot L^{(1)},\dots,a\cdot2^j\cdot L^{(m)}). \]
    It is valid for $b\ge1$ and $m\le2^b$. -/)]
def usumScaleLaw (b : ℕ) (a : Formula V) (j : ℕ) (Ls : List (BitSeq V)) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (scaleSeq a j (usumB b Ls)) (usumB b (Ls.map (scaleSeq a j))) n

/-- The summands of a zero sum without overflow are zero: if the first `n` bits of the sum are
false and the bits `W, …, n - 1` of the summands are false, the first `n` bits of every summand
are false. -/
@[blueprint "def:arith-mul-law-usumeqzero"
  (statement := /-- \emph{The summands of a zero sum are zero.}
    \[ \mathrm{usum}_b(X^{(1)},\dots,X^{(m)})\equiv_n\underline0,\
       (X^{(t)}_i\Rightarrow)\ (t\le m,\ W\le i<n)\ \vdash\ X^{(t)}\equiv_n\underline0\
       (t\le m). \]
    It is valid for $b\ge1$, $m\le2^b$ and $W+\lceil\log_2(m+1)\rceil\le n$ (the sum of $m$
    numbers below $2^W$ does not wrap around modulo $2^n$). -/)]
def usumEqZeroLaw (b : ℕ) (Xs : List (BitSeq V)) (W n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs (usumB b Xs) 0 n ++ Xs.flatMap fun X => BitSeq.zeroSeqs X W n
  concl := Xs.flatMap fun X => BitSeq.zeroSeqs X 0 n

/-! ### Laws of the unsigned product -/

/-- Congruence of the unsigned product in both arguments. -/
@[blueprint "def:arith-mul-law-umulcongr"
  (statement := /-- \emph{Congruence of the unsigned product:}
    $X\equiv_BX',\ Y\equiv_nY'\vdash\mathrm{umul}_{b,B}(X,Y)\equiv_n\mathrm{umul}_{b,B}(X',Y')$
    (only the first $B$ bits of the first operand are read). -/)]
def umulCongrLaw (b B : ℕ) (X X' Y Y' : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.eqSeqs X X' B ++ BitSeq.eqSeqs Y Y' n
  concl := BitSeq.eqSeqs (umulB b B X Y) (umulB b B X' Y') n

/-- Zero times anything is zero. -/
@[blueprint "def:arith-mul-law-umulzeroleft"
  (statement := /-- \emph{Zero on the left:}
    $X\equiv_B\underline0\vdash\mathrm{umul}_{b,B}(X,Y)\equiv_n\underline0$. -/)]
def umulZeroLeftLaw (b B : ℕ) (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X 0 B
  concl := BitSeq.zeroSeqs (umulB b B X Y) 0 n

/-- Anything times zero is zero. -/
@[blueprint "def:arith-mul-law-umulzeroright"
  (statement := /-- \emph{Zero on the right:}
    $Y\equiv_n\underline0\vdash\mathrm{umul}_{b,B}(X,Y)\equiv_n\underline0$. -/)]
def umulZeroRightLaw (b B : ℕ) (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs Y 0 n
  concl := BitSeq.zeroSeqs (umulB b B X Y) 0 n

/-- Left distributivity of the unsigned product: `X · (Y + Z) ≡ₙ X · Y + X · Z`. -/
@[blueprint "def:arith-mul-law-umuladd"
  (statement := /-- \emph{Unsigned distributivity:}
    $\vdash\mathrm{umul}_{b,B}(X,Y+Z)\equiv_n\mathrm{umul}_{b,B}(X,Y)+\mathrm{umul}_{b,B}(X,Z)$
    (the sum is in the operand that does not select the partial products). -/)]
def umulAddLaw (b B : ℕ) (X Y Z : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (umulB b B X (uadd Y Z)) (uadd (umulB b B X Y) (umulB b B X Z)) n

/-- The exact width of the product: if the bits `B', …, n - 1` of `Y` are false, the bits
`B + B', …, n - 1` of `umulB b B X Y` are false. -/
@[blueprint "def:arith-mul-law-umulhigh"
  (statement := /-- \emph{The product of a number below $2^B$ and a number below $2^{B'}$ is
    below $2^{B+B'}$:} if $Y_i$ is false for $B'\le i<n$ (hypotheses), then
    $\mathrm{umul}_{b,B}(X,Y)_i$ is false for $B+B'\le i<n$. -/)]
def umulHighLaw (b B : ℕ) (X Y : BitSeq V) (B' n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs Y B' n
  concl := BitSeq.zeroSeqs (umulB b B X Y) (B + B') n

/-- One on the right: `X · 1` is the number of the first `B` bits of `X` (a number is the sum
of its bits). -/
@[blueprint "def:arith-mul-law-umulone"
  (statement := /-- \emph{One on the right:}
    $\vdash\mathrm{umul}_{b,B}(X,\underline1)\equiv_n(X_0,\dots,X_{B-1},\bot,\dots)$: the sum of
    the bits $X_j\cdot2^j$ of a number is the number. -/)]
def umulOneLaw (b B : ℕ) (X : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (umulB b B X (BitSeq.ofNat 1)) (BitSeq.take B X) n

/-- The number of partial products can be lowered to the width of the first operand: if the
bits `B, …, B' - 1` of `X` are false, the products with `B'` and with `B` partial products
agree. -/
@[blueprint "def:arith-mul-law-umulwidth"
  (statement := /-- \emph{Partial products of false bits can be dropped:}
    $(X_j\Rightarrow)\ (B\le j<B')\vdash
    \mathrm{umul}_{b',B'}(X,Y)\equiv_n\mathrm{umul}_{b,B}(X,Y)$, for $B\le B'$. -/)]
def umulWidthLaw (b b' B B' : ℕ) (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X B B'
  concl := BitSeq.eqSeqs (umulB b' B' X Y) (umulB b B X Y) n

/-- Left commutativity of the unsigned product: `X · (Z · Y) ≡ₙ Z · (X · Y)`. -/
@[blueprint "def:arith-mul-law-umulleftcomm"
  (statement := /-- \emph{Left commutativity of the unsigned product:}
    \[ \vdash\mathrm{umul}_{b,B}\bigl(X,\mathrm{umul}_{b',B'}(Z,Y)\bigr)\equiv_n
       \mathrm{umul}_{b',B'}\bigl(Z,\mathrm{umul}_{b,B}(X,Y)\bigr), \]
    without hypotheses (both sides are $\sum_{j<B}\sum_{k<B'}X_jZ_k2^{j+k}Y$). Commutativity
    and associativity are obtained from this law. -/)]
def umulLeftCommLaw (b b' B B' : ℕ) (X Z Y : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (umulB b B X (umulB b' B' Z Y)) (umulB b' B' Z (umulB b B X Y)) n

/-- Commutativity of the unsigned product, for `X < 2^B` and `Y < 2^B'` (as far as the horizon
reaches). -/
@[blueprint "def:arith-mul-law-umulcomm"
  (statement := /-- \emph{Unsigned commutativity:} if $X_i$ is false for $B\le i<n$ and $Y_i$
    is false for $B'\le i<n$ (hypotheses), then
    $\mathrm{umul}_{b,B}(X,Y)\equiv_n\mathrm{umul}_{b',B'}(Y,X)$. -/)]
def umulCommLaw (b b' B B' : ℕ) (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X B n ++ BitSeq.zeroSeqs Y B' n
  concl := BitSeq.eqSeqs (umulB b B X Y) (umulB b' B' Y X) n

/-- Associativity of the unsigned product, for `Y < 2^B₂`: the product `X · Y` of the first
`B₁` bits of `X` and of `Y` has `B₁ + B₂` bits, which select the partial products of
`(X · Y) · Z`. -/
@[blueprint "def:arith-mul-law-umulassoc"
  (statement := /-- \emph{Unsigned associativity:} if $Y_i$ is false for $B_2\le i<n$
    (hypotheses), then
    \[ \mathrm{umul}_{b_3,B_1+B_2}\bigl(\mathrm{umul}_{b_1,B_1}(X,Y),Z\bigr)\equiv_n
       \mathrm{umul}_{b_1,B_1}\bigl(X,\mathrm{umul}_{b_2,B_2}(Y,Z)\bigr). \] -/)]
def umulAssocLaw (b₁ b₂ b₃ B₁ B₂ : ℕ) (X Y Z : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs Y B₂ n
  concl := BitSeq.eqSeqs (umulB b₃ (B₁ + B₂) (umulB b₁ B₁ X Y) Z)
    (umulB b₁ B₁ X (umulB b₂ B₂ Y Z)) n

/-- No zero divisors: if some of the first `B` bits of `X` is true, the first `n` bits of
`X · Y` are false and the bits `B', …, n - 1` of `Y` are false, then the first `B'` bits of `Y`
are false. -/
@[blueprint "def:arith-mul-law-umuleqzero"
  (statement := /-- \emph{No zero divisors (unsigned).}
    \[ (\Rightarrow X_0,\dots,X_{B-1}),\ \mathrm{umul}_{b,B}(X,Y)\equiv_n\underline0,\
       (Y_i\Rightarrow)\ (B'\le i<n)\ \vdash\ Y\equiv_{B'}\underline0. \]
    It is valid for $B+B'\le n$ (the product does not wrap around modulo $2^n$). -/)]
def umulEqZeroLaw (b B : ℕ) (X Y : BitSeq V) (B' n : ℕ) : Law V where
  hyps := [[] ⟹ (List.range B).map X] ++ BitSeq.zeroSeqs (umulB b B X Y) 0 n ++
    BitSeq.zeroSeqs Y B' n
  concl := BitSeq.zeroSeqs Y 0 B'

/-! ### The signed layer -/

section Signed

variable {B : ℕ}

/-- The parts of a product with a nonnegative first factor: `(x y)⁺ ≡ₙ |x| · y⁺` and
`(x y)⁻ ≡ₙ |x| · y⁻`. -/
@[blueprint "def:arith-mul-law-mulparts"
  (statement := /-- \emph{The parts of a product, first factor nonnegative.} For
    $B$-interfaces $x,y$ and $u=\mathsf{Mul}(x,y)$:
    $(x^\pm\Rightarrow)\vdash u^+\equiv_n\mathrm{umul}_B(|x|,y^+)$ and
    $u^-\equiv_n\mathrm{umul}_B(|x|,y^-)$, for every horizon $n$. -/)]
def mulPartsLaw (x y : Interface V B) (n : ℕ) : Law V where
  hyps := [x.nnSeq]
  concl := BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) (posPart y)) n ++
    BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) (negPart y)) n

/-- The parts of a product whose first factor has a true sign bit: `(x y)⁺ ≡ₙ |x| · y⁻` and
`(x y)⁻ ≡ₙ |x| · y⁺`. -/
@[blueprint "def:arith-mul-law-mulpartsneg"
  (statement := /-- \emph{The parts of a product, first factor negative.} For $B$-interfaces
    $x,y$ and $u=\mathsf{Mul}(x,y)$:
    $(\Rightarrow x^\pm)\vdash u^+\equiv_n\mathrm{umul}_B(|x|,y^-)$ and
    $u^-\equiv_n\mathrm{umul}_B(|x|,y^+)$, for every horizon $n$. -/)]
def mulPartsNegLaw (x y : Interface V B) (n : ℕ) : Law V where
  hyps := [[] ⟹ [x.sign]]
  concl := BitSeq.eqSeqs (posPart (mulI x y)) (umul B (magSeq x) (negPart y)) n ++
    BitSeq.eqSeqs (negPart (mulI x y)) (umul B (magSeq x) (posPart y)) n

end Signed

/-! ### The depth constant of the multiplication package -/

/-- The depth constant of the constructed multiplication package: the template `mulTemplate B`
has depth `≤ 15`, and the derivations of the eight laws are planned with depth `≤ 85`, stated
with depth `≤ 90`. -/
@[blueprint "def:arith-mul-d0"
  (statement := /-- The depth constant of the constructed multiplication package is
    $d_0=120$: the template $\mathsf{Mul}_B$ has depth $15$, and the planned derivations of
    the eight laws use formulas of depth at most $85$ (associativity: unsigned associativity,
    which applies commutativity to a product, at the magnitude sequences). It is at least the
    depth constant $100$ of the iterated-addition package. -/)]
def mulD₀ : ℕ := 120

end ArithImpl

end TC0SubExp
