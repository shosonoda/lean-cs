import TC0SubExp.ArithImpl.AddDefs

/-!
# Tallies: the number of true formulas of a list, in binary (definitions)

Definition module: the counting layer of iterated addition, as **computable** functions (they
are evaluated in `TC0SubExp.ArithImpl.SumTest`). The semantics and the bounds are proved in
`TC0SubExp.ArithImpl.TallySem`.

The threshold connective `thr j As` ("at least `j` of the formulas of `As` are true") is a
primitive of the formula language, so the number `c` of true formulas of a list `As` of length
`ℓ` is available in unary, `[c ≥ j] = thr j As`. The **tally** writes it in binary:

* `tallyBit As k`: bit `k` of `c`, the disjunction over the odd `q ≤ ℓ / 2^k` of
  "`q · 2^k ≤ c < (q + 1) · 2^k`", i.e. of `thr (q 2^k) As ∧ ¬ thr ((q + 1) 2^k) As`
  (`c` has bit `k` iff `⌊c / 2^k⌋` is odd). It is the empty disjunction `⊥` when `2^k > ℓ`.
* `tally As`: the bit sequence `k ↦ tallyBit As k`; its first `n` bits have the value
  `c mod 2^n`.

A number is counted **with weights** by repeating formulas: the true formulas of

* `wblock X a b`: the bits `X_a, …, X_{a+b-1}`, the bit `X_{a+j}` repeated `2^j` times, are
  as many as the value `Σ_{j<b} 2^j X_{a+j}` of the block `[a, a + b)` of `X` (a list of
  `2^b - 1` formulas);
* `wlist Xs a b`: the concatenation of the weighted blocks of the bit sequences of the list
  `Xs`; its number of true formulas is the sum of the values of the blocks `[a, a + b)`.

Small operations on bit sequences used with tallies: `BitSeq.ofNat c` (the constant `c`),
`BitSeq.shift a X` (`j ↦ X_{a+j}`), `BitSeq.take b X` (the first `b` bits, `⊥` above).
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Operations on bit sequences -/

/-- The constant bit sequence of a natural number `c`: bit `i` is `⊤` or `⊥` according to the
`i`-th binary digit of `c`. -/
@[blueprint "def:arith-sum-bitseq-ofnat"
  (statement := /-- The \emph{constant bit sequence} $\underline c$ of a natural number $c$:
    its $i$-th bit is the constant $\top$ or $\bot$ according to the $i$-th binary digit of
    $c$. Its first $n$ bits have the value $c\bmod2^n$. -/)]
def BitSeq.ofNat (c : ℕ) : BitSeq V := fun i => if c.testBit i then Formula.top else Formula.bot

/-- The bit sequence `X_a, X_{a+1}, …` (division by `2^a`). -/
@[blueprint "def:arith-sum-bitseq-shift"
  (statement := /-- The \emph{shift} of a bit sequence $X$ by $a$ positions is the sequence
    $(X_a,X_{a+1},\dots)$. -/)]
def BitSeq.shift (a : ℕ) (X : BitSeq V) : BitSeq V := fun j => X (a + j)

/-- The first `b` bits of `X`, and `⊥` above (the number modulo `2^b`). -/
@[blueprint "def:arith-sum-bitseq-take"
  (statement := /-- The \emph{truncation} of a bit sequence $X$ to its first $b$ bits:
    $X_i$ for $i<b$ and $\bot$ for $i\ge b$. -/)]
def BitSeq.take (b : ℕ) (X : BitSeq V) : BitSeq V :=
  fun i => if i < b then X i else Formula.bot

/-! ### The tally -/

/-- Bit `k` of the number of true formulas of the list `As`: the disjunction over the odd
`q = 2 j + 1 ≤ ℓ / 2^k` (`ℓ` the length of `As`) of
`thr (q · 2^k) As ∧ ¬ thr ((q + 1) · 2^k) As`. -/
@[blueprint "def:arith-sum-tallybit"
  (statement := /-- For a list $\mathbf A=(A_1,\dots,A_\ell)$ of formulas and $k\ge0$, the
    \emph{$k$-th tally bit} is
    \[ \mathrm{tb}_k(\mathbf A):=\bigvee_{q\ \mathrm{odd},\ q\le\lfloor\ell/2^k\rfloor}
       \Bigl(T_{\ell,q2^k}(\mathbf A)\wedge\neg T_{\ell,(q+1)2^k}(\mathbf A)\Bigr), \]
    with the disjuncts in the order $q=1,3,5,\dots$. It is true under $\sigma$ iff the number
    $c$ of the $A_i$ that are true under $\sigma$ has the binary digit $1$ at position $k$
    (iff $\lfloor c/2^k\rfloor$ is odd). For $2^k>\ell$ it is the empty disjunction $\bot$.
    Its depth is $\max_i\mathrm{dp}(A_i)+4$. -/)]
def tallyBit (As : List (Formula V)) (k : ℕ) : Formula V :=
  Formula.or ((List.range ((As.length / 2 ^ k + 1) / 2)).map fun j =>
    Formula.and [thr ((2 * j + 1) * 2 ^ k) As, neg (thr ((2 * j + 2) * 2 ^ k) As)])

/-- The number of true formulas of a list, as a bit sequence. -/
@[blueprint "def:arith-sum-tally"
  (statement := /-- The \emph{tally} of a list $\mathbf A$ of formulas is the bit sequence
    $\mathrm{tally}(\mathbf A):=(\mathrm{tb}_0(\mathbf A),\mathrm{tb}_1(\mathbf A),\dots)$: the
    number of true formulas of the list, in binary. Its first $n$ bits have the value
    $c\bmod2^n$, where $c$ is the number of formulas of $\mathbf A$ that are true. -/)]
def tally (As : List (Formula V)) : BitSeq V := fun k => tallyBit As k

/-! ### Weighted lists -/

/-- The weighted list of the block `[a, a + b)` of `X`: the bit `X (a + j)` repeated `2^j`
times, for `j = 0, …, b - 1`. -/
@[blueprint "def:arith-sum-wblock"
  (statement := /-- For a bit sequence $X$, a position $a$ and a block length $b$, the
    \emph{weighted block} $\mathrm{wb}(X;a,b)$ is the list of $2^b-1$ formulas
    \[ X_a,\ X_{a+1},X_{a+1},\ X_{a+2},X_{a+2},X_{a+2},X_{a+2},\ \dots \]
    in which the bit $X_{a+j}$ occurs $2^j$ times ($j<b$). The number of its true formulas is
    the value $\sum_{j<b}2^j\sigma(X_{a+j})$ of the block. -/)]
def wblock (X : BitSeq V) (a b : ℕ) : List (Formula V) :=
  (List.range b).flatMap fun j => List.replicate (2 ^ j) (X (a + j))

/-- The concatenation of the weighted blocks `[a, a + b)` of the bit sequences of a list. -/
@[blueprint "def:arith-sum-wlist"
  (statement := /-- For a list $X^{(1)},\dots,X^{(m)}$ of bit sequences, the \emph{weighted
    list} of the block $[a,a+b)$ is the concatenation
    $\mathrm{wb}(X^{(1)};a,b),\dots,\mathrm{wb}(X^{(m)};a,b)$, a list of $m(2^b-1)$ formulas.
    The number of its true formulas is the sum of the values of the blocks $[a,a+b)$ of the
    $m$ numbers. For the list $X,X^{(1)},\dots$ it is $\mathrm{wb}(X;a,b)$ followed by the
    weighted list of $X^{(1)},\dots$ -/)]
def wlist (Xs : List (BitSeq V)) (a b : ℕ) : List (Formula V) :=
  Xs.flatMap fun X => wblock X a b

end ArithImpl

end TC0SubExp
