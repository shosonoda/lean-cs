import TC0SubExp.ArithImpl.TallyDefs

/-!
# Reduction modulo constants (definitions)

Definition module: the formula families of milestone A7 of the plan for the arithmetic package,
as **computable** functions (they are evaluated in
`TC0SubExp.ArithImpl.ProdTest`). The semantics and the bounds are proved in
`TC0SubExp.ArithImpl.ModSem`.

## Residues modulo a small constant `q`: one counting layer

The residue of the number given by the first `W` bits of a bit sequence `X` modulo a small `q`
is computed by counting (the formulas of Beame–Cook–Hoover and Bonet–Pitassi–Raz, Section 3.3,
for small moduli): since `2^k ≡ 2^k mod q`,

`val^W X ≡ Σ_{k<W} (2^k mod q) · X_k  (mod q)`,

and the right-hand side is the number of true formulas of the weighted list

* `modList q X W`: the bit `X_k` repeated `2^k mod q` times, for `k = W-1, …, 0` (at most
  `W (q-1)` formulas). The list for `W + 1` bits is the list for `W` bits with the copies of
  `X_W` put in front, *definitionally*: this is the prefix recurrence on which every PTK
  derivation about residues rests.

The residue is not written in binary: it is given by its `q` **indicator formulas**

* `modIs q r As`: "the number of true formulas of `As` is `≡ r (mod q)`", the disjunction of
  the exact counts `exact v As` over the `v ≤ |As|` with `v mod q = r`;
* `resIs q X W r := modIs q r (modList q X W)`: "`val^W X mod q = r`".

A family `ρ : ℕ → Formula V` of which exactly one member `ρ r`, `r < k`, is true is called an
*indicator family* (of range `k`); tables are applied to indicator families by disjunctions
(`TC0SubExp.ArithImpl.ProdDefs`).

## Reduction modulo a large constant `Q`: comparisons with the multiples of `Q`

For a number `x < 2^n` given by the first `n` bits of `X`, the quotient `⌊x / Q⌋` is one of
`0, …, ⌊2^n / Q⌋`, and it is found by comparisons with the hardwired multiples of `Q`:

* `geC X c n`: "`val^n X ≥ c`" (the negation of the comparison `ult` with the constant `c`;
  the formula `⊥` when `c ≥ 2^n`);
* `rankIs Q n X i`: "`⌊val^n X / Q⌋ = i`", i.e. `i Q ≤ val^n X < (i+1) Q`: an indicator family
  of range `⌊2^n / Q⌋ + 1`;
* `umodC Q n X`: the bit sequence of `val^n X mod Q`: bit `j < n` is the disjunction over `i`
  of `rankIs Q n X i ∧ (X - i Q)_j` (`usub` with the constant `i Q`), and `⊥` for `j ≥ n`.

The reduction is used for the sum `R < t Q` of the Chinese-remainder reconstruction, with
`n` the number of bits of this sum; then there are `O(t)` multiples.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Residues modulo a small constant -/

/-- The weighted list of the first `W` bits of `X` for the modulus `q`: the bit `X k` repeated
`2^k mod q` times, the highest position first. Its number of true formulas is congruent to the
value of the first `W` bits modulo `q`. -/
@[blueprint "def:arith-mod-list"
  (statement := /-- For a modulus $q$, a bit sequence $X$ and $W\ge0$, the \emph{weighted list
    modulo $q$} $\mathrm{ml}_q(X;W)$ is the list in which the bit $X_k$ occurs
    $c_k:=2^k\bmod q$ times, for $k=W-1,\dots,0$ (the highest position first); for $q\ge1$
    it has at most $W(q-1)$ formulas (in Lean $2^k\bmod 0=2^k$: the bound fails for $q=0$).
    By definition
    $\mathrm{ml}_q(X;W+1)=X_W^{(c_W)},\mathrm{ml}_q(X;W)$ ($c_W$ copies of $X_W$ in front).
    The number of its true formulas is $\sum_{k<W}c_k\,\sigma(X_k)\equiv
    \mathrm{val}^W_\sigma(X)\pmod q$. -/)]
def modList (q : ℕ) (X : BitSeq V) : ℕ → List (Formula V)
  | 0 => []
  | W + 1 => List.replicate (2 ^ W % q) (X W) ++ modList q X W

/-- "The number of true formulas of `As` is congruent to `r` modulo `q`": the disjunction of
the exact counts `exact v As` over the `v ≤ |As|` with `v mod q = r`. -/
@[blueprint "def:arith-mod-is"
  (statement := /-- For a list $\mathbf A$ of $\ell$ formulas, a modulus $q$ and a residue
    $r$:
    \[ \mathrm{Mod}_{q,r}(\mathbf A):=\bigvee_{v\le\ell,\ v\bmod q=r}C_v(\mathbf A), \]
    with $C_v(\mathbf A)=T_{\ell,v}(\mathbf A)\wedge\neg T_{\ell,v+1}(\mathbf A)$ ("exactly $v$
    are true") and the disjuncts in increasing order of $v$. It is true under $\sigma$ iff the
    number of formulas of $\mathbf A$ that are true under $\sigma$ is $\equiv r\pmod q$. Its
    depth is $\max_i\mathrm{dp}(A_i)+4$. -/)]
def modIs (q r : ℕ) (As : List (Formula V)) : Formula V :=
  Formula.or (((List.range (As.length + 1)).filter fun v => v % q = r).map fun v =>
    Formula.exact v As)

/-- The residue indicator: "the value of the first `W` bits of `X` is `≡ r` modulo `q`". -/
@[blueprint "def:arith-mod-resis"
  (statement := /-- The \emph{residue indicator} of the first $W$ bits of a bit sequence $X$
    modulo $q$:
    \[ [X]^W_{q}=r\ :=\ \mathrm{Mod}_{q,r}\bigl(\mathrm{ml}_q(X;W)\bigr)\qquad(r<q). \]
    For $q\ge1$ and $r<q$ it is true under $\sigma$ iff $\mathrm{val}^W_\sigma(X)\bmod q=r$;
    so exactly one of the $q$ formulas is true. For bits of depth $e$ its depth is $e+4$. -/)]
def resIs (q : ℕ) (X : BitSeq V) (W r : ℕ) : Formula V := modIs q r (modList q X W)

/-! ### Reduction modulo a large constant -/

/-- "`val^n X ≥ c`" for a constant `c`: the negation of the comparison `X <ₙ c`; the formula
`⊥` when `c ≥ 2^n` (a number of `n` bits is below `2^n`). -/
@[blueprint "def:arith-mod-gec"
  (statement := /-- For a bit sequence $X$, a constant $c$ and $n\ge0$:
    $(X\ge_nc):=\neg(X<_n\underline c)$ if $c<2^n$, and $(X\ge_nc):=\bot$ if $c\ge2^n$. It is
    true under $\sigma$ iff $\mathrm{val}^n_\sigma(X)\ge c$. -/)]
def geC (X : BitSeq V) (c n : ℕ) : Formula V :=
  if c < 2 ^ n then neg (ult X (BitSeq.ofNat c) n) else Formula.bot

/-- The rank indicator: "`⌊val^n X / Q⌋ = i`", i.e. `i Q ≤ val^n X < (i + 1) Q`. -/
@[blueprint "def:arith-mod-rankis"
  (statement := /-- The \emph{rank indicator} of the first $n$ bits of $X$ for the modulus
    $Q$: $\mathrm{rk}_{Q,n}(X)=i\ :=\ (X\ge_niQ)\wedge\neg(X\ge_n(i+1)Q)$. For $Q\ge1$ it is
    true under $\sigma$ iff $\lfloor\mathrm{val}^n_\sigma(X)/Q\rfloor=i$; exactly one of the
    formulas with $i\le\lfloor2^n/Q\rfloor$ is true. -/)]
def rankIs (Q n : ℕ) (X : BitSeq V) (i : ℕ) : Formula V :=
  Formula.and [geC X (i * Q) n, neg (geC X ((i + 1) * Q) n)]

/-- The reduction of the first `n` bits of `X` modulo the constant `Q`: bit `j < n` is the
disjunction over the possible ranks `i ≤ 2^n / Q` of "the rank is `i`, and bit `j` of
`X - i Q` is true"; the bits from `n` on are `⊥`. -/
@[blueprint "def:arith-mod-umodc"
  (statement := /-- \emph{Reduction modulo a constant.} For a bit sequence $X$, a modulus $Q$
    and $n\ge0$, the bit sequence $[X]^n_Q$ has the bits
    \[ ([X]^n_Q)_j:=\bigvee_{i\le\lfloor2^n/Q\rfloor}
       \Bigl(\bigl(\mathrm{rk}_{Q,n}(X)=i\bigr)\wedge(X-\underline{iQ})_j\Bigr)\quad(j<n),
       \qquad([X]^n_Q)_j:=\bot\quad(j\ge n). \]
    For $Q\ge1$ its first $n$ bits have the value $\mathrm{val}^n_\sigma(X)\bmod Q$. For bits
    of depth $e$ its depth is $e+10$. -/)]
def umodC (Q n : ℕ) (X : BitSeq V) : BitSeq V := fun j =>
  if j < n then
    Formula.or ((List.range (2 ^ n / Q + 1)).map fun i =>
      Formula.and [rankIs Q n X i, usub X (BitSeq.ofNat (i * Q)) j])
  else Formula.bot

end ArithImpl

end TC0SubExp
