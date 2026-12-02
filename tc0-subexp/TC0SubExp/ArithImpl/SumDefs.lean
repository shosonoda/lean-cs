import TC0SubExp.ArithImpl.TallyDefs

/-!
# The iterated-addition family (definitions)

Definition module: the formula families of unsigned and signed iterated addition, as
**computable** functions (they are evaluated in `TC0SubExp.ArithImpl.SumTest`). The semantics
and the bounds are proved in `TC0SubExp.ArithImpl.SumSem`, the PTK derivations are specified
in `TC0SubExp.ArithImpl.SumLaws`.

## Unsigned iterated sum: one counting layer and one addition

Fix a block length `b ≥ 1` and bit sequences `X⁽¹⁾, …, X⁽ᵐ⁾` (a list `Xs`) with `m ≤ 2^b`.
The positions are cut into the blocks `[q b, (q + 1) b)`, `q = 0, 1, …`

* The **block sum** `T_q` is the sum of the values of the blocks `q` of the `m` numbers:
  the number of true formulas of the weighted list `wlist Xs (q b) b`
  (`TC0SubExp.ArithImpl.TallyDefs`). Since `T_q ≤ m (2^b - 1) < 2^(2b)`, its tally has `2b`
  bits: it fits into the *window* `[q b, q b + 2 b)`, and `Σ X⁽ᵗ⁾ = Σ_q 2^(q b) T_q`.
* The windows of the even blocks are pairwise disjoint, and so are the windows of the odd
  blocks. `winCat b 0 Λ` is the bit sequence that holds the tally of `Λ q` in the window of
  every even block `q`, and `winCat b 1 Λ` the one for the odd blocks (`⊥` below `b`).
* `usumB b Xs := winCat b 0 Λ + winCat b 1 Λ` with `Λ q := wlist Xs (q b) b`: **one**
  carry-lookahead addition (`uadd`) of the two numbers.

The formula at position `i` depends on the positions `< i + b` of the operands. The depth is
`e + 11` for operands of depth `e` (`4` for the tally, `7` for the addition).
`sumBlock m := max 1 ⌈log₂ m⌉` is the block length used for `m` numbers (the least `b ≥ 1` with
`m ≤ 2^b`); `usum Xs := usumB (sumBlock m) Xs`.

## Signed iterated sum

As for addition (`TC0SubExp.ArithImpl.AddDefs`): the positive and the negative parts are
summed separately and the difference is put into normal form, at the exact width of the
package,

`sumI xs := normI (usumB b [x_{m-1}⁺, …, x_0⁺]) (usumB b [x_{m-1}⁻, …, x_0⁻])
  (B + ⌈log₂ (m + 1)⌉)`, `b = sumBlock m`,

and `sumTemplate m B := sumI` of the `m` formal inputs. The lists are in reverse order, so that
the list of `m + 1` inputs is the last input followed by the list of the first `m` inputs (the
form of the recurrence `Sum_{m+1}(x_0..x_m) ≐ Add(Sum_m(x_0..x_{m-1}), x_m)`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Unsigned iterated sum -/

/-- The concatenation of the tallies of the lists `Λ q` for the blocks `q` of one parity
(`par = 0`: even, `par = 1`: odd): the tally of `Λ q` occupies the window `[q b, q b + 2 b)`.
Below `par * b` the bits are `⊥`. -/
@[blueprint "def:arith-sum-wincat"
  (statement := /-- For a block length $b$, a parity $p\in\{0,1\}$ and lists of formulas
    $\Lambda_0,\Lambda_1,\dots$, the bit sequence $\mathrm{cat}_{b,p}(\Lambda)$ holds, for
    every block index $q\equiv p\pmod 2$, the first $2b$ bits of the tally of $\Lambda_q$ in
    the \emph{window} $[qb,qb+2b)$:
    \[ \mathrm{cat}_{b,p}(\Lambda)_{qb+j}:=\mathrm{tb}_j(\Lambda_q)\qquad(q\equiv p,\ j<2b), \]
    and $\bot$ at the positions below $pb$. (The windows of the blocks of one parity are
    pairwise disjoint and cover the positions from $pb$ on.) If every $\Lambda_q$ has fewer
    than $2^{2b}$ true formulas, the number is $\sum_{q\equiv p}2^{qb}c_q$, where $c_q$ is the
    number of true formulas of $\Lambda_q$. -/)]
def winCat (b par : ℕ) (Λ : ℕ → List (Formula V)) : BitSeq V := fun i =>
  if i < par * b then Formula.bot
  else tallyBit (Λ (2 * ((i - par * b) / (2 * b)) + par)) ((i - par * b) % (2 * b))

/-- The unsigned iterated sum of the bit sequences of the list `Xs`, with block length `b`:
the sum of the two numbers that hold the tallies of the block sums of the even and of the odd
blocks. -/
@[blueprint "def:arith-sum-usumb"
  (statement := /-- \emph{Unsigned iterated sum with block length $b$.} For a list
    $X^{(1)},\dots,X^{(m)}$ of bit sequences let $\Lambda_q$ be the weighted list of the block
    $[qb,(q+1)b)$ (its number of true formulas is the sum $T_q$ of the values of the blocks
    $q$ of the $m$ numbers). Then
    \[ \mathrm{usum}_b(X^{(1)},\dots,X^{(m)}):=\mathrm{cat}_{b,0}(\Lambda)+
       \mathrm{cat}_{b,1}(\Lambda), \]
    one carry-lookahead addition of two numbers. For $b\ge1$ and $m\le2^b$ (so that
    $T_q<2^{2b}$) its first $n$ bits have the value
    $\sum_t\mathrm{val}^n_\sigma(X^{(t)})\bmod2^n$. For operands of depth $e$ its depth is
    $e+11$. -/)]
def usumB (b : ℕ) (Xs : List (BitSeq V)) : BitSeq V :=
  uadd (winCat b 0 fun q => wlist Xs (q * b) b) (winCat b 1 fun q => wlist Xs (q * b) b)

/-- The block length used for `m` numbers: the least `b ≥ 1` with `m ≤ 2^b`. -/
@[blueprint "def:arith-sum-sumblock"
  (statement := /-- The \emph{block length for $m$ numbers} is
    $b(m):=\max(1,\lceil\log_2m\rceil)$, the least $b\ge1$ with $m\le2^b$. It satisfies
    $2^{b(m)}\le2m+2$. -/)]
def sumBlock (m : ℕ) : ℕ := max 1 (Nat.clog 2 m)

/-- The unsigned iterated sum of a list of bit sequences, with the block length of its
length. -/
@[blueprint "def:arith-sum-usum"
  (statement := /-- The \emph{unsigned iterated sum} of $m$ bit sequences:
    $\mathrm{usum}(X^{(1)},\dots,X^{(m)}):=\mathrm{usum}_{b(m)}(X^{(1)},\dots,X^{(m)})$. Its
    first $n$ bits have the value $\sum_t\mathrm{val}^n_\sigma(X^{(t)})\bmod2^n$. -/)]
def usum (Xs : List (BitSeq V)) : BitSeq V := usumB (sumBlock Xs.length) Xs

/-! ### Signed iterated sum -/

section Signed

variable {m B : ℕ}

/-- The positive parts of `m` interfaces, as a list in reverse order:
`[x_{m-1}⁺, …, x_0⁺]`. -/
@[blueprint "def:arith-sum-poslist"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$, the list
    $(x_{m-1}^+,\dots,x_0^+)$ of their positive parts, in reverse order. -/)]
def posList (xs : Fin m → Interface V B) : List (BitSeq V) :=
  (List.ofFn fun t => posPart (xs t)).reverse

/-- The negative parts of `m` interfaces, as a list in reverse order:
`[x_{m-1}⁻, …, x_0⁻]`. -/
@[blueprint "def:arith-sum-neglist"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$, the list
    $(x_{m-1}^-,\dots,x_0^-)$ of their negative parts, in reverse order. -/)]
def negList (xs : Fin m → Interface V B) : List (BitSeq V) :=
  (List.ofFn fun t => negPart (xs t)).reverse

/-- Signed iterated addition of `m` interfaces of width `B`: the normal form, at the width
`B + ⌈log₂ (m + 1)⌉`, of the difference of the unsigned iterated sums of the positive and of
the negative parts. -/
@[blueprint "def:arith-sum-sumi"
  (statement := /-- \emph{Signed iterated addition} of $B$-interfaces $x_0,\dots,x_{m-1}$ over
    any variables, with $b=b(m)$ and $W=B+\lceil\log_2(m+1)\rceil$:
    \[ \mathsf{Sum}_m(x_0,\dots,x_{m-1}):=\mathrm{norm}_W\bigl(
       \mathrm{usum}_b(x_{m-1}^+,\dots,x_0^+),\ \mathrm{usum}_b(x_{m-1}^-,\dots,x_0^-)\bigr), \]
    a $W$-interface: sum the positive and the negative parts separately, compare, subtract.
    Under every assignment it is canonical and has the value
    $\sum_{t<m}\mathrm{val}_\sigma(x_t)$. -/)]
def sumI (xs : Fin m → Interface V B) : Interface V (B + Nat.clog 2 (m + 1)) :=
  normI (usumB (sumBlock m) (posList xs)) (usumB (sumBlock m) (negList xs))
    (B + Nat.clog 2 (m + 1))

end Signed

/-- The iterated-addition template: signed iterated addition of the `m` formal inputs of
width `B`. -/
@[blueprint "def:arith-sum-template"
  (statement := /-- The \emph{iterated-addition template}
    $\mathsf{Sum}_{m,B}:=\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ for the $m$ formal $B$-interfaces;
    a $(B+\lceil\log_2(m+1)\rceil)$-interface over $\mathrm{ArithVar}(m,B)$ of depth at most
    $23$ and size $O((m+1)^4(m+B)^5)$. -/)]
def sumTemplate (m B : ℕ) : Interface (ArithVar m B) (B + Nat.clog 2 (m + 1)) :=
  sumI fun t => ArithVar.input t

end ArithImpl

end TC0SubExp
