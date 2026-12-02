import TC0SubExp.ArithImpl.SumDefs

/-!
# The multiplication family (definitions)

Definition module: the formula families of unsigned and signed binary multiplication, as
**computable** functions (they are evaluated in `TC0SubExp.ArithImpl.MulTest`). The semantics
and the bounds are proved in `TC0SubExp.ArithImpl.MulSem`, the PTK derivations are specified in
`TC0SubExp.ArithImpl.MulLaws*`.

## Unsigned product: the iterated sum of the partial products

For a formula `a`, a shift `j` and a bit sequence `Y`, `scaleSeq a j Y` is the bit sequence
`a · 2^j · Y`: the formula `a ∧ Y_{i-j}` at the positions `i ≥ j` and `⊥` below `j`. For bit
sequences `X`, `Y` and a number `B` of bits of `X`:

* `ppList B X Y`: the list `[X_{B-1} · 2^{B-1} · Y, …, X_0 · 2^0 · Y]` of the `B` **partial
  products**, in reverse order (so that the list for `B + 1` is the new partial product followed
  by the list for `B`: the form of the unsigned recurrence `usumConsLaw`);
* `umulB b B X Y := usumB b (ppList B X Y)`: the unsigned iterated sum
  (`TC0SubExp.ArithImpl.SumDefs`) of the partial products, with block length `b`. For `b ≥ 1`
  and `B ≤ 2^b` its first `n` bits have the value `(val^B X · val^n Y) mod 2^n`: the bits of the
  **first** operand select the partial products (only its first `B` bits are read), the second
  operand has no width;
* `umul B X Y := umulB (sumBlock B) B X Y`: the block length of `B` numbers.

The formula at position `i` reads the first `B` bits of `X` and the positions `< i + b` of
`Y`. The depth is `e + 12` for operands of depth `e` (`1` for the partial products, `11` for the
iterated sum).

## Signed product: sign and magnitude

`mulI x y` for two interfaces of width `B`, an interface of width `2 B`:

* magnitude: the first `2 B` bits of `umul B |x| |y|` (`|x|`, `|y|` the magnitude sequences
  `magSeq`); they are exact, since `|x| · |y| < 2^(2B)`;
* sign: `(x^± ⊕ y^±) ∧ ⋁_{i < 2B} m_i`, the exclusive or of the two signs, normalized at zero
  by the disjunction of the magnitude bits `m_i` of the product. So `mulI x y` is canonical by
  construction, and I1 holds for all assignments (also for negative zeros).

`mulTemplate B := mulI x y` for the two formal inputs: the template `mul B` of the package.

Why sign and magnitude here, while addition uses normal forms of difference pairs: every law
of multiplication except distributivity is then **one** identity of unsigned products
(commutativity, associativity, one, no zero divisors) plus propositional reasoning on two or
three sign bits; distributivity is connected with the normal form of `Add` by one lemma (the
positive and the negative part of a product are the products with the parts of the second
factor, exchanged if the first factor is negative). And the iterated product (sign: parity of
the number of negative factors; magnitude: iterated product of the magnitudes) relates to
`mulI` bit by bit.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Building blocks -/

/-- Exclusive or of two formulas: `(a ∧ ¬b) ∨ (¬a ∧ b)`. -/
@[blueprint "def:arith-mul-bxor"
  (statement := /-- The exclusive or of two formulas,
    $a\oplus b:=(a\wedge\neg b)\vee(\neg a\wedge b)$. Its depth is $\max(\mathrm{dp})+3$ and
    its size $2(|a|+|b|)+5$. -/)]
def bxor (a b : Formula V) : Formula V :=
  Formula.or [Formula.and [a, neg b], Formula.and [neg a, b]]

/-- The first `n` values of a family of bit sequences as a list in reverse order:
`[F (n-1), …, F 0]`. -/
@[blueprint "def:arith-mul-revlist"
  (statement := /-- For a family $F_0,F_1,\dots$ of bit sequences, the list
    $(F_{n-1},\dots,F_0)$ of the first $n$ of them, in reverse order: the list for $n+1$ is
    $F_n$ followed by the list for $n$. -/)]
def BitSeq.revList (n : ℕ) (F : ℕ → BitSeq V) : List (BitSeq V) :=
  ((List.range n).map F).reverse

/-- `a · 2^j · Y`: the bit sequence with the formula `a ∧ Y_{i-j}` at the positions `i ≥ j` and
`⊥` below `j`. -/
@[blueprint "def:arith-mul-scaleseq"
  (statement := /-- For a formula $a$, a shift $j$ and a bit sequence $Y$, the bit sequence
    $a\cdot2^j\cdot Y$ has the formula $a\wedge Y_{i-j}$ at the positions $i\ge j$ and $\bot$
    at the positions $i<j$. Its first $n$ bits have the value
    $\sigma(a)\cdot2^j\cdot\mathrm{val}^{n-j}_\sigma(Y)$ (which is
    $\sigma(a)\,2^j\,\mathrm{val}^n_\sigma(Y)$ modulo $2^n$). -/)]
def scaleSeq (a : Formula V) (j : ℕ) (Y : BitSeq V) : BitSeq V :=
  fun i => if j ≤ i then Formula.and [a, Y (i - j)] else Formula.bot

/-! ### Unsigned product -/

/-- The partial products of `X · Y` for the first `B` bits of `X`, in reverse order:
`[X_{B-1} · 2^{B-1} · Y, …, X_0 · 2^0 · Y]`. -/
@[blueprint "def:arith-mul-pplist"
  (statement := /-- For bit sequences $X,Y$ and $B\ge0$, the list of the $B$ \emph{partial
    products} $X_j\cdot2^j\cdot Y$, $j<B$, in the order $j=B-1,\dots,0$. The list for $B+1$ is
    $X_B\cdot2^B\cdot Y$ followed by the list for $B$. -/)]
def ppList (B : ℕ) (X Y : BitSeq V) : List (BitSeq V) :=
  BitSeq.revList B fun j => scaleSeq (X j) j Y

/-- The unsigned product of the first `B` bits of `X` and of `Y`, with block length `b`: the
unsigned iterated sum of the `B` partial products. -/
@[blueprint "def:arith-mul-umulb"
  (statement := /-- \emph{Unsigned product with block length $b$.} For bit sequences $X,Y$ and
    $B\ge0$:
    \[ \mathrm{umul}_{b,B}(X,Y):=\mathrm{usum}_b\bigl(X_{B-1}2^{B-1}Y,\dots,X_02^0Y\bigr), \]
    the unsigned iterated sum of the $B$ partial products. For $b\ge1$ and $B\le2^b$ its first
    $n$ bits have the value $\mathrm{val}^B_\sigma(X)\cdot\mathrm{val}^n_\sigma(Y)\bmod2^n$:
    the first $B$ bits of $X$ select the partial products, and $Y$ has no width. For operands
    of depth $e$ its depth is $e+12$. -/)]
def umulB (b B : ℕ) (X Y : BitSeq V) : BitSeq V := usumB b (ppList B X Y)

/-- The unsigned product of the first `B` bits of `X` and of `Y`, with the block length of `B`
numbers. -/
@[blueprint "def:arith-mul-umul"
  (statement := /-- The \emph{unsigned product}
    $\mathrm{umul}_B(X,Y):=\mathrm{umul}_{b(B),B}(X,Y)$ with the block length
    $b(B)=\max(1,\lceil\log_2B\rceil)$ of $B$ numbers. Its first $n$ bits have the value
    $\mathrm{val}^B_\sigma(X)\cdot\mathrm{val}^n_\sigma(Y)\bmod2^n$. -/)]
def umul (B : ℕ) (X Y : BitSeq V) : BitSeq V := umulB (sumBlock B) B X Y

/-! ### Signed product -/

section Signed

variable {B : ℕ}

/-- Signed multiplication of two interfaces of width `B`, in sign-magnitude form at width
`2 B`: the magnitude is the unsigned product of the magnitudes, the sign is the exclusive or of
the signs, normalized at zero by the disjunction of the magnitude bits of the product. -/
@[blueprint "def:arith-mul-muli"
  (statement := /-- \emph{Signed multiplication} of two $B$-interfaces $x,y$ over any
    variables is the $2B$-interface $\mathsf{Mul}(x,y)$ with the magnitude bits
    \[ m_i:=\mathrm{umul}_B(|x|,|y|)_i\qquad(i<2B) \]
    ($|x|,|y|$ the magnitude sequences) and the sign bit
    \[ (x^\pm\oplus y^\pm)\wedge\bigvee_{i<2B}m_i. \]
    Under every assignment it is canonical and has the value
    $\mathrm{val}_\sigma(x)\cdot\mathrm{val}_\sigma(y)$ (also when $x$ or $y$ is a negative
    zero). -/)]
def mulI (x y : Interface V B) : Interface V (2 * B) where
  sign := Formula.and [bxor x.sign y.sign,
    Formula.or (List.ofFn fun i : Fin (2 * B) => umul B (magSeq x) (magSeq y) i)]
  mag i := umul B (magSeq x) (magSeq y) i

end Signed

/-- The multiplication template: signed multiplication of the two formal inputs of width
`B`. -/
@[blueprint "def:arith-mul-template"
  (statement := /-- The \emph{multiplication template} $\mathsf{Mul}_B:=\mathsf{Mul}(x,y)$ for
    the two formal $B$-interfaces $x,y$; a $2B$-interface over $\mathrm{ArithVar}(2,B)$ of
    depth at most $15$ and size $O(B^7)$. -/)]
def mulTemplate (B : ℕ) : Interface (ArithVar 2 B) (2 * B) :=
  mulI (ArithVar.input 0) (ArithVar.input 1)

end ArithImpl

end TC0SubExp
