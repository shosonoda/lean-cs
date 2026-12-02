import TC0SubExp.Defs.ArithParts

/-!
# The addition family (definitions)

Definition module: the formula families of unsigned and signed binary addition, as
**computable** functions (they are evaluated in `TC0SubExp.ArithImpl.AddTest`). The semantics
and the bounds are proved in `TC0SubExp.ArithImpl.AddSem`, the PTK derivations are specified in
`TC0SubExp.ArithImpl.AddLaws`.

## Unsigned numbers: bit sequences

An unsigned number is a *bit sequence* `X : BitSeq V = ℕ → Formula V` (least significant bit
first), without a width: every operation is defined at every position `i : ℕ`, and the formula
at position `i` depends on the positions `≤ i` of the arguments only. The statements about
unsigned numbers are statements about the first `n` positions, i.e. about arithmetic modulo
`2^n` (`BitSeq.val σ X n = Σ_{i<n} 2^i σ(X_i)`). This removes all width bookkeeping from the
unsigned layer; a width appears only where a sequence is cut to an interface.

* `xor3 a b c`, `maj3 a b c`, `mux c a b`: parity and majority of three formulas, selection.
* `carry X Y i` (carry-lookahead): the carry **into** position `i` of `X + Y`,
  `⋁_{j<i} (X_j ∧ Y_j ∧ ⋀_{j<k<i} (X_k ∨ Y_k))`; `carryTerm X Y i j` is the `j`-th disjunct.
* `uadd X Y`: the sum, `(X + Y)_i = X_i ⊕ Y_i ⊕ carry X Y i`.
* `bnot X`: bitwise negation. `borrow X Y i := carry (bnot X) Y i`: the borrow into position
  `i` of `X - Y`, `⋁_{j<i} (¬X_j ∧ Y_j ∧ ⋀_{j<k<i} (¬X_k ∨ Y_k))`.
* `usub X Y`: the difference modulo `2^n` (truncated subtraction when `Y ≤ X`),
  `(X - Y)_i = X_i ⊕ Y_i ⊕ borrow X Y i`.
* Comparison of the first `n` bits: `ult X Y n := borrow X Y n` (`X < Y`),
  `ule X Y n := ¬ ult Y X n`, `ueq X Y n := ⋀_{i<n} (X_i ↔ Y_i)`.
* `BitSeq.zero`: the constant sequence `⊥`.

## Signed numbers: positive and negative parts

For an interface `x` (sign and magnitude, `TC0SubExp.Defs.Arith`):

* `magSeq x`: the magnitude as a bit sequence (`⊥` above the width; it is `Cert.magAt`);
* `posPart x`, `negPart x`: the bit sequences `¬x^± ∧ x_i` and `x^± ∧ x_i`, so that
  `val x = val (posPart x) - val (negPart x)` under every assignment (also for a negative
  zero);
* `normI P N W`: the *normal form* of the difference `P - N` of two unsigned numbers at width
  `W`: sign `P < N`, magnitude `|P - N|` (bit `i` is `(N - P)_i` if `P < N` and `(P - N)_i`
  otherwise). It is canonical for all `P`, `N`, and has value `P - N` when `P, N < 2^W`;
* `addI x y := normI (posPart x + posPart y) (negPart x + negPart y) (B + 1)`: signed addition
  ("add the positive and the negative parts separately, compare, subtract, normalize": the
  paper's description of signed sums). No case distinction on the sign bits occurs in the
  formulas, and I1 holds for all assignments;
* `addTemplate B := addI x y` for the two formal inputs: the template `add B` of the package.

Negation is `Interface.neg` of `TC0SubExp.Defs.Arith`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Boolean building blocks -/

/-- Parity of three formulas: exactly one or all three are true,
`(T_{3,1} ∧ ¬T_{3,2}) ∨ T_{3,3}`. -/
@[blueprint "def:arith-add-xor3"
  (statement := /-- The parity of three formulas,
    \[ a\oplus b\oplus c:=\bigl(T_{3,1}(a,b,c)\wedge\neg T_{3,2}(a,b,c)\bigr)\vee
       T_{3,3}(a,b,c), \]
    true iff exactly one or all three of $a,b,c$ are true. Its depth is
    $\max(\mathrm{dp})+4$ and its size $3(|a|+|b|+|c|)+6$. -/)]
def xor3 (a b c : Formula V) : Formula V :=
  Formula.or [Formula.and [thr 1 [a, b, c], neg (thr 2 [a, b, c])], thr 3 [a, b, c]]

/-- Majority of three formulas: `T_{3,2}(a, b, c)`. -/
@[blueprint "def:arith-add-maj3"
  (statement := /-- The majority of three formulas, $\mathrm{maj}(a,b,c):=T_{3,2}(a,b,c)$. -/)]
def maj3 (a b c : Formula V) : Formula V := thr 2 [a, b, c]

/-- Selection: `mux c a b` is `a` if `c` is true and `b` otherwise, `(c ∧ a) ∨ (¬c ∧ b)`. -/
@[blueprint "def:arith-add-mux"
  (statement := /-- Selection, $\mathrm{mux}(c;a,b):=(c\wedge a)\vee(\neg c\wedge b)$: the value
    of $a$ if $c$ is true and of $b$ otherwise. -/)]
def mux (c a b : Formula V) : Formula V :=
  Formula.or [Formula.and [c, a], Formula.and [neg c, b]]

/-- Equivalence of two formulas as a formula: `(a ∧ b) ∨ (¬a ∧ ¬b)`. -/
@[blueprint "def:arith-add-biff"
  (statement := /-- The equivalence of two formulas as a formula,
    $(a\wedge b)\vee(\neg a\wedge\neg b)$. -/)]
def biff (a b : Formula V) : Formula V :=
  Formula.or [Formula.and [a, b], Formula.and [neg a, neg b]]

/-! ### Bit sequences -/

/-- A bit sequence: an unsigned number given by its binary digits `X 0, X 1, …` (least
significant first), as formulas. There is no width: statements speak of the first `n` bits. -/
@[blueprint "def:arith-add-bitseq"
  (statement := /-- A \emph{bit sequence} over $V$ is a sequence $X=(X_0,X_1,\dots)$ of PTK
    formulas over $V$, read as the binary digits of an unsigned number, least significant
    first. No width is attached: the first $n$ bits represent the number
    $\sum_{i<n}2^i\sigma(X_i)$, i.e. the number modulo $2^n$. -/)]
abbrev BitSeq (V : Type u) : Type u := ℕ → Formula V

/-- The constant sequence `⊥, ⊥, …` (the number `0`). -/
@[blueprint "def:arith-add-bitseq-zero"
  (statement := /-- The bit sequence $\underline0=(\bot,\bot,\dots)$. -/)]
def BitSeq.zero : BitSeq V := fun _ => Formula.bot

/-- The value of the first `n` bits of a bit sequence under an assignment:
`Σ_{i<n} 2^i σ(X_i)`. -/
@[blueprint "def:arith-add-bitseq-val"
  (statement := /-- The \emph{value of the first $n$ bits} of a bit sequence $X$ under an
    assignment $\sigma$: $\mathrm{val}^n_\sigma(X):=\sum_{i<n}2^i\sigma(X_i)<2^n$. -/)]
def BitSeq.val (σ : V → Bool) (X : BitSeq V) : ℕ → ℕ
  | 0 => 0
  | n + 1 => BitSeq.val σ X n + 2 ^ n * ((X n).eval σ).toNat

/-- Substitution of formulas for the variables in every bit of a bit sequence. -/
@[blueprint "def:arith-add-bitseq-subst"
  (statement := /-- For $\theta\colon V\to\mathrm{Formula}(W)$ and a bit sequence $X$ over $V$,
    the bit sequence $X\theta=(X_0\theta,X_1\theta,\dots)$ over $W$. All operations on bit
    sequences commute with substitution. -/)]
def BitSeq.subst {W : Type*} (θ : V → Formula W) (X : BitSeq V) : BitSeq W :=
  fun i => (X i).subst θ

/-- Bitwise negation of a bit sequence. -/
@[blueprint "def:arith-add-bnot"
  (statement := /-- The bitwise negation $\overline X=(\neg X_0,\neg X_1,\dots)$ of a bit
    sequence; its first $n$ bits have the value $2^n-1-\mathrm{val}^n_\sigma(X)$. -/)]
def bnot (X : BitSeq V) : BitSeq V := fun i => neg (X i)

/-! ### Carry-lookahead addition -/

/-- The `j`-th disjunct of the carry into position `i`: a carry is generated at position `j`
and propagated through the positions `j+1, …, i-1`. -/
@[blueprint "def:arith-add-carryterm"
  (statement := /-- For bit sequences $X,Y$ and $j<i$, the $j$-th \emph{carry term}
    \[ X_j\wedge Y_j\wedge\bigwedge_{j<k<i}(X_k\vee Y_k) \]
    (one conjunction with the $2+(i-j-1)$ arguments $X_j$, $Y_j$, $X_{j+1}\vee Y_{j+1}$, \dots,
    $X_{i-1}\vee Y_{i-1}$, in this order): a carry is generated at position $j$ and propagated
    up to position $i$. -/)]
def carryTerm (X Y : BitSeq V) (i j : ℕ) : Formula V :=
  Formula.and (X j :: Y j ::
    (List.range' (j + 1) (i - (j + 1))).map fun k => Formula.or [X k, Y k])

/-- The carry into position `i` of `X + Y` (carry-lookahead):
`⋁_{j<i} (X_j ∧ Y_j ∧ ⋀_{j<k<i} (X_k ∨ Y_k))`. -/
@[blueprint "def:arith-add-carry"
  (statement := /-- The \emph{carry into position $i$} of the sum of two bit sequences
    (carry-lookahead):
    \[ C_i(X,Y):=\bigvee_{j<i}\Bigl(X_j\wedge Y_j\wedge\bigwedge_{j<k<i}(X_k\vee Y_k)\Bigr), \]
    the disjunction of the carry terms $j=0,\dots,i-1$; $C_0=\bot$. It is true under $\sigma$
    iff $\mathrm{val}^i_\sigma(X)+\mathrm{val}^i_\sigma(Y)\ge2^i$. For variables $X_k,Y_k$ its
    depth is $3$ and its size is at most $(i+1)^2\cdot3$. -/)]
def carry (X Y : BitSeq V) (i : ℕ) : Formula V :=
  Formula.or ((List.range i).map (carryTerm X Y i))

/-- The sum of two bit sequences: `(X + Y)_i = X_i ⊕ Y_i ⊕ C_i(X, Y)`. -/
@[blueprint "def:arith-add-uadd"
  (statement := /-- The \emph{sum} of two bit sequences,
    $(X+Y)_i:=X_i\oplus Y_i\oplus C_i(X,Y)$. Its first $n$ bits have the value
    $(\mathrm{val}^n_\sigma(X)+\mathrm{val}^n_\sigma(Y))\bmod2^n$. -/)]
def uadd (X Y : BitSeq V) : BitSeq V := fun i => xor3 (X i) (Y i) (carry X Y i)

/-! ### Subtraction and comparison -/

/-- The borrow into position `i` of `X - Y`: the carry of `¬X + Y`,
`⋁_{j<i} (¬X_j ∧ Y_j ∧ ⋀_{j<k<i} (¬X_k ∨ Y_k))`. -/
@[blueprint "def:arith-add-borrow"
  (statement := /-- The \emph{borrow into position $i$} of the difference $X-Y$ of two bit
    sequences is the carry of $\overline X+Y$:
    \[ B_i(X,Y):=C_i(\overline X,Y)=\bigvee_{j<i}\Bigl(\neg X_j\wedge Y_j\wedge
       \bigwedge_{j<k<i}(\neg X_k\vee Y_k)\Bigr). \]
    It is true under $\sigma$ iff $\mathrm{val}^i_\sigma(X)<\mathrm{val}^i_\sigma(Y)$. -/)]
def borrow (X Y : BitSeq V) (i : ℕ) : Formula V := carry (bnot X) Y i

/-- The difference of two bit sequences modulo `2^n` (truncated subtraction when `Y ≤ X`):
`(X - Y)_i = X_i ⊕ Y_i ⊕ B_i(X, Y)`. -/
@[blueprint "def:arith-add-usub"
  (statement := /-- The \emph{difference} of two bit sequences,
    $(X-Y)_i:=X_i\oplus Y_i\oplus B_i(X,Y)$. Its first $n$ bits have the value
    $(\mathrm{val}^n_\sigma(X)-\mathrm{val}^n_\sigma(Y))\bmod2^n$; this is the truncated
    difference when $\mathrm{val}^n_\sigma(Y)\le\mathrm{val}^n_\sigma(X)$. -/)]
def usub (X Y : BitSeq V) : BitSeq V := fun i => xor3 (X i) (Y i) (borrow X Y i)

/-- `X < Y` on the first `n` bits: the borrow out of position `n - 1`. -/
@[blueprint "def:arith-add-ult"
  (statement := /-- The comparison $X<_nY$ of the first $n$ bits of two bit sequences is the
    formula $B_n(X,Y)$ (the last borrow of $X-Y$): true under $\sigma$ iff
    $\mathrm{val}^n_\sigma(X)<\mathrm{val}^n_\sigma(Y)$. -/)]
def ult (X Y : BitSeq V) (n : ℕ) : Formula V := borrow X Y n

/-- `X ≤ Y` on the first `n` bits: `¬ (Y < X)`. -/
@[blueprint "def:arith-add-ule"
  (statement := /-- The comparison $X\le_nY$ is the formula $\neg(Y<_nX)$. -/)]
def ule (X Y : BitSeq V) (n : ℕ) : Formula V := neg (ult Y X n)

/-- `X = Y` on the first `n` bits: the conjunction of the bitwise equivalences. -/
@[blueprint "def:arith-add-ueq"
  (statement := /-- The equality $X=_nY$ of the first $n$ bits is the formula
    $\bigwedge_{i<n}(X_i\leftrightarrow Y_i)$. -/)]
def ueq (X Y : BitSeq V) (n : ℕ) : Formula V :=
  Formula.and ((List.range n).map fun i => biff (X i) (Y i))

/-! ### Signed numbers -/

section Signed

variable {B : ℕ}

/-- The magnitude of an interface as a bit sequence: `x.mag i` below the width and `⊥` above.
(This is `Cert.magAt`.) -/
@[blueprint "def:arith-add-magseq"
  (statement := /-- The magnitude of a $B$-interface $x$ as a bit sequence: $x_i$ for $i<B$ and
    $\bot$ for $i\ge B$. It does not change under padding. -/)]
def magSeq (x : Interface V B) : BitSeq V :=
  fun i => if h : i < B then x.mag ⟨i, h⟩ else Formula.bot

/-- The positive part of an interface: the bit sequence `¬x^± ∧ x_i` (the magnitude if the sign
bit is false, `0` otherwise). -/
@[blueprint "def:arith-add-pospart"
  (statement := /-- The \emph{positive part} $x^+$ of an interface $x$ is the bit sequence
    $x^+_i:=\neg x^\pm\wedge x_i$ (with $x_i=\bot$ above the width): the magnitude of $x$ if the
    sign bit is false and $0$ otherwise. -/)]
def posPart (x : Interface V B) : BitSeq V :=
  fun i => Formula.and [neg x.sign, magSeq x i]

/-- The negative part of an interface: the bit sequence `x^± ∧ x_i` (the magnitude if the sign
bit is true, `0` otherwise). -/
@[blueprint "def:arith-add-negpart"
  (statement := /-- The \emph{negative part} $x^-$ of an interface $x$ is the bit sequence
    $x^-_i:=x^\pm\wedge x_i$: the magnitude of $x$ if the sign bit is true and $0$ otherwise.
    Under every assignment $\mathrm{val}_\sigma(x)=\mathrm{val}_\sigma(x^+)-
    \mathrm{val}_\sigma(x^-)$, also for a negative zero. -/)]
def negPart (x : Interface V B) : BitSeq V :=
  fun i => Formula.and [x.sign, magSeq x i]

/-- The normal form of the difference `P - N` of two unsigned numbers, at width `W`: the sign
bit is `P < N` and the magnitude is `|P - N|` (bit `i` is `(N - P)_i` if `P < N` and
`(P - N)_i` otherwise). -/
@[blueprint "def:arith-add-normi"
  (statement := /-- For bit sequences $P,N$ and a width $W$, the \emph{normal form}
    $\mathrm{norm}_W(P,N)$ of the difference $P-N$ is the $W$-interface with sign bit
    $L:=(P<_WN)$ and magnitude bits $\mathrm{mux}(L;(N-P)_i,(P-N)_i)$, $i<W$. It is canonical
    under every assignment, and if the first $W$ bits of $P$ and $N$ have the values $p,n$ then
    its value is $p-n$. -/)]
def normI (P N : BitSeq V) (W : ℕ) : Interface V W where
  sign := ult P N W
  mag i := mux (ult P N W) (usub N P i) (usub P N i)

/-- Signed addition of two interfaces of width `B`: the normal form at width `B + 1` of
`(x⁺ + y⁺) - (x⁻ + y⁻)`. -/
@[blueprint "def:arith-add-addi"
  (statement := /-- \emph{Signed addition} of two $B$-interfaces $x,y$ over any variables:
    \[ \mathsf{Add}(x,y):=\mathrm{norm}_{B+1}\bigl(x^++y^+,\ x^-+y^-\bigr), \]
    a $(B+1)$-interface: add the positive and the negative parts separately, compare,
    subtract. Under every assignment it is canonical and has the value
    $\mathrm{val}_\sigma(x)+\mathrm{val}_\sigma(y)$. -/)]
def addI (x y : Interface V B) : Interface V (B + 1) :=
  normI (uadd (posPart x) (posPart y)) (uadd (negPart x) (negPart y)) (B + 1)

end Signed

/-- The addition template: signed addition of the two formal inputs of width `B`. -/
@[blueprint "def:arith-add-template"
  (statement := /-- The \emph{addition template} $\mathsf{Add}_B:=\mathsf{Add}(x,y)$ for the two
    formal $B$-interfaces $x,y$; a $(B+1)$-interface over $\mathrm{ArithVar}(2,B)$ of depth
    $19$ and size $O(B^5)$. -/)]
def addTemplate (B : ℕ) : Interface (ArithVar 2 B) (B + 1) :=
  addI (ArithVar.input 0) (ArithVar.input 1)

end ArithImpl

end TC0SubExp
