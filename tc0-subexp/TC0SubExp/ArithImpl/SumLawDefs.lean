import TC0SubExp.ArithImpl.SumDefs
import TC0SubExp.ArithImpl.AddLawDefs

/-!
# The laws of the iterated-addition family (definitions)

Definition module: the **statements** of the PTK lemmas from which the three derivability
fields of the iterated-addition package (`sumCanLaw`, `sumPaddingLaw`, `sumSuccLaw` of
`TC0SubExp.Defs.Arith`) are obtained, as computable `Law`-valued functions. The derivability
statements are in `TC0SubExp.ArithImpl.SumLaws`; every law of this file is tested for validity
on all assignments for small parameters in `TC0SubExp.ArithImpl.SumTest`. The conventions are
those of `TC0SubExp.ArithImpl.AddLawDefs` (`X ≡ₙ Y` is `BitSeq.eqSeqs X Y n`, "the bits
`a, …, b - 1` of `X` are false" is `BitSeq.zeroSeqs X a b`); every law is a function of
arbitrary operands.

## The counting layer

* `exactCoverLaw As`: some `v ≤ ℓ` is the exact number of true formulas of `As`.
* `tallyValLaw As v n`: if exactly `v` formulas of `As` are true, `tally As ≡ₙ v`.
* `wblockCountLaw X a b ξ As v`: if the block `[a, a + b)` of `X` has the value `ξ` and exactly
  `v` formulas of `As` are true, then exactly `v + ξ` formulas of `wblock X a b ++ As` are
  true.
* `tallyAddLaw As X a b`: **the tally of a list extended by a weighted block is the binary sum
  of the tally and of the block** (on `2 b` bits, without carry out). This is the one law that
  connects threshold counting with binary addition.
* `ofNatAddLaw V a c n`: addition of constants (closed formulas).

## Windows

* `uaddSplitLaw P R a w`: without a carry into position `a`, the bits `a, …, a + w - 1` of
  `P + R` are the sum of the shifted operands.
* `blockMask b p X`: the bits of `X` in the blocks of parity `p`; `maskSplitLaw X b n`:
  `X` is the sum of its two masks.
* `winCatConsLaw b p X Xs n`: one more number adds its mask to the concatenation of the
  window tallies.

## The unsigned iterated sum

* `usumNilLaw V b n`, **`usumConsLaw b X Xs n`** (the unsigned recurrence
  `usum_b (X :: Xs) ≡ₙ usum_b Xs + X`), `usumBlockLaw b b' Xs n` (independence of the block
  length), `uaddComplLaw X B n` (`X + (2^B - 1 - X) = 2^B - 1`), `uaddHighCancelLaw U G Z W n`
  (`U + G = Z` with `G, Z < 2^W` and no wrap-around gives `U < 2^W`), and
  **`usumHighLaw b Xs B n`** (the magnitude bound: the sum of `m` numbers below `2^B` is below
  `2^(B + ⌈log₂ (m+1)⌉)`).

## The signed layer

* `sumRepLaw xs n`: the interface `sumI xs` represents the difference pair of the unsigned
  sums of the parts modulo `2^n`, for every horizon `n`.

`sumD₀` is the depth constant of the constructed iterated-addition package.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Operations on bit sequences used in the laws -/

/-- The bits of `X` in the blocks `[q b, (q + 1) b)` with `q ≡ par (mod 2)`, and `⊥`
elsewhere. -/
@[blueprint "def:arith-sum-blockmask"
  (statement := /-- For a block length $b$ and a parity $p\in\{0,1\}$, the \emph{mask}
    $X|_{b,p}$ of a bit sequence $X$ has the bit $X_i$ at the positions $i$ with
    $\lfloor i/b\rfloor\equiv p\pmod 2$ and $\bot$ elsewhere: the blocks of parity $p$ of $X$.
    The two masks have disjoint supports and $X=X|_{b,0}+X|_{b,1}$. -/)]
def blockMask (b par : ℕ) (X : BitSeq V) : BitSeq V :=
  fun i => if (i / b) % 2 = par then X i else Formula.bot

/-- The complement of the first `B` bits of `X` (and `⊥` above): the number
`2^B - 1 - X` for `X < 2^B`. -/
@[blueprint "def:arith-sum-bitseq-compl"
  (statement := /-- The \emph{complement on $B$ bits} of a bit sequence $X$:
    $\neg X_i$ for $i<B$ and $\bot$ for $i\ge B$; the number $2^B-1-X$ when $X<2^B$. -/)]
def BitSeq.compl (B : ℕ) (X : BitSeq V) : BitSeq V :=
  fun i => if i < B then neg (X i) else Formula.bot

/-! ### The counting layer -/

/-- Some `v ≤ ℓ` is the exact number of true formulas of `As`:
`⟹ exact 0 As, …, exact ℓ As`. -/
@[blueprint "def:arith-sum-law-exactcover"
  (statement := /-- \emph{Some count is exact.} For a list $\mathbf A$ of $\ell$ formulas, with
    $C_v(\mathbf A)=T_{\ell,v}(\mathbf A)\wedge\neg T_{\ell,v+1}(\mathbf A)$ ("exactly $v$ are
    true"): the law $\vdash\bigl(\Rightarrow C_0(\mathbf A),\dots,C_\ell(\mathbf A)\bigr)$. -/)]
def exactCoverLaw (As : List (Formula V)) : Law V where
  hyps := []
  concl := [[] ⟹ (List.range (As.length + 1)).map fun v => Formula.exact v As]

/-- If exactly `v` formulas of `As` are true, the tally of `As` is the constant `v`
modulo `2^n`. -/
@[blueprint "def:arith-sum-law-tallyval"
  (statement := /-- \emph{The tally of a known count.}
    $(\Rightarrow T_{\ell,v}(\mathbf A)),\ (T_{\ell,v+1}(\mathbf A)\Rightarrow)\vdash
    \mathrm{tally}(\mathbf A)\equiv_n\underline v$. -/)]
def tallyValLaw (As : List (Formula V)) (v n : ℕ) : Law V where
  hyps := [[] ⟹ [thr v As], [thr (v + 1) As] ⟹ []]
  concl := BitSeq.eqSeqs (tally As) (BitSeq.ofNat v) n

/-- If the block `[a, a + b)` of `X` has the value `ξ` and exactly `v` formulas of `As` are
true, then exactly `v + ξ` formulas of `wblock X a b ++ As` are true. -/
@[blueprint "def:arith-sum-law-wblockcount"
  (statement := /-- \emph{Counting a weighted block of known value.} With
    $\mathbf A'=\mathrm{wb}(X;a,b),\mathbf A$ (of length $\ell'$) and $X'=(X_a,X_{a+1},\dots)$:
    \[ X'\equiv_b\underline\xi,\ (\Rightarrow T_{\ell,v}(\mathbf A)),\
       (T_{\ell,v+1}(\mathbf A)\Rightarrow)\ \vdash\
       (\Rightarrow T_{\ell',v+\xi}(\mathbf A')),\ (T_{\ell',v+\xi+1}(\mathbf A')\Rightarrow). \]
    It is valid for $\xi<2^b$. -/)]
def wblockCountLaw (X : BitSeq V) (a b ξ : ℕ) (As : List (Formula V)) (v : ℕ) : Law V where
  hyps := BitSeq.eqSeqs (BitSeq.shift a X) (BitSeq.ofNat ξ) b ++
    [[] ⟹ [thr v As], [thr (v + 1) As] ⟹ []]
  concl := [[] ⟹ [thr (v + ξ) (wblock X a b ++ As)], [thr (v + ξ + 1) (wblock X a b ++ As)] ⟹ []]

/-- The tally of a list extended by the weighted block `[a, a + b)` of `X` is the sum of the
tally of the list and of the block, on `2 b` bits, and this sum has no carry out. -/
@[blueprint "def:arith-sum-law-tallyadd"
  (statement := /-- \emph{Tallies add.} For a list $\mathbf A$ of formulas, a bit sequence
    $X$, a position $a$ and a block length $b$, with $x=(X_a,\dots,X_{a+b-1},\bot,\dots)$ the
    block as a number: the law (without hypotheses)
    \[ \vdash\ \mathrm{tally}(\mathbf A)+x\equiv_{2b}
       \mathrm{tally}\bigl(\mathrm{wb}(X;a,b),\mathbf A\bigr),\qquad
       \bigl(C_{2b}(\mathrm{tally}(\mathbf A),x)\Rightarrow\bigr). \]
    It is valid when $\ell+2^b\le2^{2b}$ for the length $\ell$ of $\mathbf A$ (the extended
    list has fewer than $2^{2b}$ formulas). This is the law that connects counting by
    threshold connectives with binary addition. -/)]
def tallyAddLaw (As : List (Formula V)) (X : BitSeq V) (a b : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (uadd (tally As) (BitSeq.take b (BitSeq.shift a X)))
      (tally (wblock X a b ++ As)) (2 * b) ++
    [[carry (tally As) (BitSeq.take b (BitSeq.shift a X)) (2 * b)] ⟹ []]

/-- Addition of constants: `a + c ≡ₙ (a + c)`, and the carry into position `n` is the
constant `[a mod 2^n + c mod 2^n ≥ 2^n]`. -/
@[blueprint "def:arith-sum-law-ofnatadd"
  (statement := /-- \emph{Addition of constants} (closed formulas):
    $\vdash\underline a+\underline c\equiv_n\underline{a+c}$, together with the sequent
    $(\Rightarrow C_n(\underline a,\underline c))$ if
    $a\bmod2^n+c\bmod2^n\ge2^n$ and $(C_n(\underline a,\underline c)\Rightarrow)$
    otherwise. -/)]
def ofNatAddLaw (V : Type u) (a c n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (uadd (BitSeq.ofNat a) (BitSeq.ofNat c)) (BitSeq.ofNat (a + c)) n ++
    [if 2 ^ n ≤ a % 2 ^ n + c % 2 ^ n then [] ⟹ [carry (BitSeq.ofNat a) (BitSeq.ofNat c) n]
      else [carry (BitSeq.ofNat a) (BitSeq.ofNat c) n] ⟹ []]

/-! ### Windows -/

/-- Without a carry into position `a`, the bits `a, …, a + w - 1` of `P + R` are the first
`w` bits of the sum of the shifted operands, and the carries into position `a + w` agree. -/
@[blueprint "def:arith-sum-law-uaddsplit"
  (statement := /-- \emph{Addition splits at a position without carry.} With
    $P'=(P_a,P_{a+1},\dots)$, $R'=(R_a,R_{a+1},\dots)$ and $S=P+R$:
    \[ (C_a(P,R)\Rightarrow)\ \vdash\ (S_a,S_{a+1},\dots)\equiv_wP'+R',\qquad
       C_{a+w}(P,R)\Leftrightarrow C_w(P',R'). \] -/)]
def uaddSplitLaw (P R : BitSeq V) (a w : ℕ) : Law V where
  hyps := [[carry P R a] ⟹ []]
  concl := BitSeq.eqSeqs (BitSeq.shift a (uadd P R))
      (uadd (BitSeq.shift a P) (BitSeq.shift a R)) w ++
    Formula.iffSeqs (carry P R (a + w)) (carry (BitSeq.shift a P) (BitSeq.shift a R) w)

/-- A bit sequence is the sum of its two block masks. -/
@[blueprint "def:arith-sum-law-masksplit"
  (statement := /-- \emph{A number is the sum of its even and of its odd blocks:}
    $\vdash X|_{b,0}+X|_{b,1}\equiv_nX$. -/)]
def maskSplitLaw (X : BitSeq V) (b n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (uadd (blockMask b 0 X) (blockMask b 1 X)) X n

/-- One more number adds its mask to the concatenation of the window tallies:
`cat_{b,p}(Λ (X :: Xs)) ≡ₙ cat_{b,p}(Λ Xs) + X|_{b,p}`. -/
@[blueprint "def:arith-sum-law-wincatcons"
  (statement := /-- \emph{One more number, window by window.} For a parity $p\in\{0,1\}$, with
    $\Lambda_q$ and $\Lambda'_q$ the weighted lists of the block $q$ of
    $X^{(1)},\dots,X^{(m)}$ and of $X,X^{(1)},\dots,X^{(m)}$:
    $\vdash\mathrm{cat}_{b,p}(\Lambda')\equiv_n\mathrm{cat}_{b,p}(\Lambda)+X|_{b,p}$. It is
    valid for $b\ge1$ and $m+1\le2^b$. -/)]
def winCatConsLaw (b par : ℕ) (X : BitSeq V) (Xs : List (BitSeq V)) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (winCat b par fun q => wlist (X :: Xs) (q * b) b)
    (uadd (winCat b par fun q => wlist Xs (q * b) b) (blockMask b par X)) n

/-! ### The unsigned iterated sum -/

/-- The empty unsigned sum is zero. -/
@[blueprint "def:arith-sum-law-usumnil"
  (statement := /-- \emph{The empty sum:} $\vdash\mathrm{usum}_b()\equiv_n\underline0$ (the
    first $n$ bits are false). -/)]
def usumNilLaw (V : Type u) (b n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.zeroSeqs (usumB b ([] : List (BitSeq V))) 0 n

/-- The unsigned recurrence: `usum_b (X :: Xs) ≡ₙ usum_b Xs + X`. -/
@[blueprint "def:arith-sum-law-usumcons"
  (statement := /-- \emph{The unsigned recurrence:}
    $\vdash\mathrm{usum}_b(X,X^{(1)},\dots,X^{(m)})\equiv_n
    \mathrm{usum}_b(X^{(1)},\dots,X^{(m)})+X$. It is valid for $b\ge1$ and $m+1\le2^b$. -/)]
def usumConsLaw (b : ℕ) (X : BitSeq V) (Xs : List (BitSeq V)) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (usumB b (X :: Xs)) (uadd (usumB b Xs) X) n

/-- Independence of the block length: `usum_b Xs ≡ₙ usum_{b'} Xs`. -/
@[blueprint "def:arith-sum-law-usumblock"
  (statement := /-- \emph{Independence of the block length:}
    $\vdash\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})\equiv_n
    \mathrm{usum}_{b'}(X^{(1)},\dots,X^{(m)})$. It is valid for $b,b'\ge1$ and
    $m\le2^b,2^{b'}$. -/)]
def usumBlockLaw (b b' : ℕ) (Xs : List (BitSeq V)) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (usumB b Xs) (usumB b' Xs) n

/-- A number below `2^B` plus its complement on `B` bits is `2^B - 1`. -/
@[blueprint "def:arith-sum-law-uaddcompl"
  (statement := /-- \emph{Complement:} if $X_i$ is false for $B\le i<n$ (hypotheses), then
    $X+\overline X^{(B)}\equiv_n\underline{2^B-1}$, where $\overline X^{(B)}$ is the
    complement of $X$ on $B$ bits. -/)]
def uaddComplLaw (X : BitSeq V) (B n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X B n
  concl := BitSeq.eqSeqs (uadd X (BitSeq.compl B X)) (BitSeq.ofNat (2 ^ B - 1)) n

/-- If `U + G ≡ₙ Z`, the bits `W, …, n - 1` of `G` and `Z` are false and the top bit `n - 1`
of `U` is false, then the bits `W, …, n - 1` of `U` are false. -/
@[blueprint "def:arith-sum-law-uaddhighcancel"
  (statement := /-- \emph{A summand of a small sum is small.}
    \[ U+G\equiv_nZ,\ (G_i\Rightarrow),\ (Z_i\Rightarrow)\ (W\le i<n),\ (U_{n-1}\Rightarrow)\
       \vdash\ (U_i\Rightarrow)\ (W\le i<n): \]
    if $U<2^{n-1}$ and $G<2^W$, the sum $U+G$ does not wrap around modulo $2^n$, so
    $U\le Z<2^W$. -/)]
def uaddHighCancelLaw (U G Z : BitSeq V) (W n : ℕ) : Law V where
  hyps := BitSeq.eqSeqs (uadd U G) Z n ++ BitSeq.zeroSeqs G W n ++ BitSeq.zeroSeqs Z W n ++
    [[U (n - 1)] ⟹ []]
  concl := BitSeq.zeroSeqs U W n

/-- The magnitude bound: if the bits `B, …, n - 1` of the `m` numbers are false, the bits
`B + ⌈log₂ (m + 1)⌉, …, n - 1` of their unsigned sum are false. -/
@[blueprint "def:arith-sum-law-usumhigh"
  (statement := /-- \emph{The sum of $m$ numbers below $2^B$ is below
    $2^{B+\lceil\log_2(m+1)\rceil}$:} if $X^{(t)}_i$ is false for all $t$ and $B\le i<n$
    (hypotheses), then $\mathrm{usum}_b(X^{(1)},\dots,X^{(m)})_i$ is false for
    $B+\lceil\log_2(m+1)\rceil\le i<n$. It is valid for $b\ge1$ and $m\le2^b$. -/)]
def usumHighLaw (b : ℕ) (Xs : List (BitSeq V)) (B n : ℕ) : Law V where
  hyps := Xs.flatMap fun X => BitSeq.zeroSeqs X B n
  concl := BitSeq.zeroSeqs (usumB b Xs) (B + Nat.clog 2 (Xs.length + 1)) n

/-! ### The signed layer -/

/-- The interface `sumI xs` represents the difference pair of the unsigned sums of the
positive and of the negative parts, modulo `2^n`. -/
@[blueprint "def:arith-sum-law-sumrep"
  (statement := /-- \emph{The iterated sum represents its difference pair.} For $B$-interfaces
    $x_0,\dots,x_{m-1}$, $u=\mathsf{Sum}_m(x_0,\dots,x_{m-1})$,
    $P=\mathrm{usum}_b(x_{m-1}^+,\dots,x_0^+)$ and $N=\mathrm{usum}_b(x_{m-1}^-,\dots,x_0^-)$
    ($b=b(m)$): the law (without hypotheses) $\vdash u^++N\equiv_nu^-+P$, for every horizon
    $n$. -/)]
def sumRepLaw {m B : ℕ} (xs : Fin m → Interface V B) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (uadd (posPart (sumI xs)) (usumB (sumBlock m) (negList xs)))
    (uadd (negPart (sumI xs)) (usumB (sumBlock m) (posList xs))) n

/-! ### The depth constant of the iterated-addition package -/

/-- The depth constant of the constructed iterated-addition package: the template
`sumTemplate m B` has depth `≤ 23`, and the derivations of the three laws are planned with
depth `≤ 80`. -/
@[blueprint "def:arith-sum-d0"
  (statement := /-- The depth constant of the constructed iterated-addition package is
    $d_0=100$: the template $\mathsf{Sum}_{m,B}$ has depth $23$, and the planned derivations
    of the three laws use formulas of depth at most $80$ (the recurrence: the addition
    $\mathsf{Add}(\mathsf{Sum}_m,x_m)$ has depth $42$, and the uniqueness of canonical codes
    is applied to it). It is at least the depth constant $80$ of the addition package. -/)]
def sumD₀ : ℕ := 100

end ArithImpl

end TC0SubExp
