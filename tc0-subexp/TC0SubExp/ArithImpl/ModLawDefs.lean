import TC0SubExp.ArithImpl.ModDefs
import TC0SubExp.ArithImpl.AddLawDefs

/-!
# The laws of the reduction modulo constants (definitions)

Definition module: the **statements** of the PTK lemmas about residues modulo a small constant
and about the reduction modulo a large constant (milestone A7), as computable `Law`-valued
functions. The derivability statements are in `TC0SubExp.ArithImpl.ModLaws` (residues) and
`TC0SubExp.ArithImpl.ModLawsOrder` (the large modulus); every law of this file is tested for
validity on all assignments for small parameters in `TC0SubExp.ArithImpl.ProdTest`. The
conventions are those of `TC0SubExp.ArithImpl.AddLawDefs`; every law is a function of arbitrary
operands.

## Indicator families

`oneHotSeqs ρ k`: the sequents that say that exactly one of `ρ 0, …, ρ (k-1)` is true (the
cover `⟹ ρ 0, …, ρ (k-1)` and the exclusions `ρ j, ρ i ⟹` for `j < i < k`).

## Residues modulo a small constant

* `modIsValLaw q r As v`: a list with exactly `v` true formulas has the residue `v mod q`;
  `modOneHotLaw q As`: the formulas `modIs q r As`, `r < q`, are an indicator family.
* **`resStepLaw q X W`**: the prefix recurrence of the residue indicators,
  `[X]^{W+1}_q = r ⟺ mux(X_W; [X]^W_q = r - 2^W, [X]^W_q = r)`. Every other law about
  residues is derived from it.
* `resHighLaw` (bits that are false do not change the residue), `resCongrLaw`, `resOfNatLaw`
  (constants).
* **`resAddLaw q X Y n`**: additivity, `[X + Y]_q = [X]_q + [Y]_q - 2^n [carry]`.
* `resShiftLaw q Y P j n`: the residue of `2^j Y`.

## Comparison with constants and the reduction modulo a large constant

* `ultConstMonoLaw`, `ultAddConstLaw` (translation by a constant), `ultConstLowLaw`,
  `ultConstHighLaw` (comparison with a constant and bit length): the order laws.
* `rankOneHotLaw Q n X`: the rank indicators are an indicator family; `umodCaseLaw`: the
  reduction in a known rank; `umodLtLaw` (the remainder is below `Q`), `umodIdLaw` (a number
  below `Q` is its remainder), `umodAddMulLaw` (multiples of `Q` do not change the remainder)
  and **`umodAddLaw`** (the remainder of a sum is the remainder of the sum of the remainders):
  the calculus of congruences modulo `Q`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Indicator families -/

/-- The sequents that say that exactly one of `ρ 0, …, ρ (k-1)` is true: the cover
`⟹ ρ 0, …, ρ (k-1)` and the exclusions `ρ j, ρ i ⟹` for `j < i < k`. -/
@[blueprint "def:arith-mod-onehotseqs"
  (statement := /-- For a family $\rho_0,\dots,\rho_{k-1}$ of formulas, the list
    $\mathrm{OneHot}_k(\rho)$ of the $1+\binom k2$ sequents
    \[ \Rightarrow\rho_0,\dots,\rho_{k-1};\qquad \rho_j,\rho_i\Rightarrow\quad(j<i<k). \]
    All of them are true under $\sigma$ iff exactly one $\rho_r$ ($r<k$) is true under
    $\sigma$, i.e. iff $\rho$ is an indicator family with range $k$. -/)]
def oneHotSeqs (ρ : ℕ → Formula V) (k : ℕ) : List (Sequent V) :=
  ([] ⟹ (List.range k).map ρ) ::
    (List.range k).flatMap fun i => (List.range i).map fun j => [ρ j, ρ i] ⟹ []

/-! ### Residues modulo a small constant -/

/-- A list with exactly `v` true formulas has the residue `v mod q`. -/
@[blueprint "def:arith-mod-law-modisval"
  (statement := /-- \emph{The residue of a known count.}
    $(\Rightarrow T_{\ell,v}(\mathbf A)),\ (T_{\ell,v+1}(\mathbf A)\Rightarrow)\vdash
    (\Rightarrow\mathrm{Mod}_{q,r}(\mathbf A))$ if $v\bmod q=r$, and
    $\vdash(\mathrm{Mod}_{q,r}(\mathbf A)\Rightarrow)$ otherwise. -/)]
def modIsValLaw (q r : ℕ) (As : List (Formula V)) (v : ℕ) : Law V where
  hyps := [[] ⟹ [thr v As], [thr (v + 1) As] ⟹ []]
  concl := [if v % q = r then [] ⟹ [modIs q r As] else [modIs q r As] ⟹ []]

/-- The formulas `modIs q r As`, `r < q`, are an indicator family. -/
@[blueprint "def:arith-mod-law-modonehot"
  (statement := /-- \emph{Exactly one residue.} For $q\ge1$ and a list $\mathbf A$:
    $\vdash\mathrm{OneHot}_q\bigl(r\mapsto\mathrm{Mod}_{q,r}(\mathbf A)\bigr)$. -/)]
def modOneHotLaw (q : ℕ) (As : List (Formula V)) : Law V where
  hyps := []
  concl := oneHotSeqs (fun r => modIs q r As) q

/-- The prefix recurrence of the residue indicators: the residue of the first `W + 1` bits is
`r` iff the residue of the first `W` bits is `r - 2^W` (if `X_W`) or `r` (if not `X_W`). -/
@[blueprint "def:arith-mod-law-resstep"
  (statement := /-- \emph{The prefix recurrence of the residues.} For $q\ge1$, with
    $c_W=2^W\bmod q$: the law (without hypotheses), for all $r<q$,
    \[ \vdash\ \bigl([X]^{W+1}_q=r\bigr)\Leftrightarrow
       \mathrm{mux}\bigl(X_W;\ [X]^W_q=(r-c_W)\bmod q,\ [X]^W_q=r\bigr). \] -/)]
def resStepLaw (q : ℕ) (X : BitSeq V) (W : ℕ) : Law V where
  hyps := []
  concl := (List.range q).flatMap fun r =>
    Formula.iffSeqs (resIs q X (W + 1) r)
      (mux (X W) (resIs q X W ((r + q - 2 ^ W % q) % q)) (resIs q X W r))

/-- Bits that are false do not change the residue. -/
@[blueprint "def:arith-mod-law-reshigh"
  (statement := /-- \emph{False high bits do not change the residue.} If $X_i$ is false for
    $W\le i<W'$ (hypotheses), then
    $\bigl([X]^{W'}_q=r\bigr)\Leftrightarrow\bigl([X]^W_q=r\bigr)$ for all $r<q$. -/)]
def resHighLaw (q : ℕ) (X : BitSeq V) (W W' : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X W W'
  concl := (List.range q).flatMap fun r => Formula.iffSeqs (resIs q X W' r) (resIs q X W r)

/-- Congruence of the residue indicators. -/
@[blueprint "def:arith-mod-law-rescongr"
  (statement := /-- \emph{Congruence:}
    $X\equiv_WX'\vdash\bigl([X]^W_q=r\bigr)\Leftrightarrow\bigl([X']^W_q=r\bigr)$ for all
    $r<q$. -/)]
def resCongrLaw (q : ℕ) (X X' : BitSeq V) (W : ℕ) : Law V where
  hyps := BitSeq.eqSeqs X X' W
  concl := (List.range q).flatMap fun r => Formula.iffSeqs (resIs q X W r) (resIs q X' W r)

/-- The residue of a constant (closed formulas). -/
@[blueprint "def:arith-mod-law-resofnat"
  (statement := /-- \emph{The residue of a constant} (closed formulas): for $q\ge1$,
    $\vdash\bigl(\Rightarrow[\underline c]^W_q=(c\bmod2^W)\bmod q\bigr)$. -/)]
def resOfNatLaw (V : Type u) (q c W : ℕ) : Law V where
  hyps := []
  concl := [[] ⟹ [resIs q (BitSeq.ofNat c : BitSeq V) W (c % 2 ^ W % q)]]

/-- Additivity of the residues: if `X` has the residue `a` and `Y` the residue `b`, the sum
`X + Y` (modulo `2^n`) has the residue `a + b` if there is no carry out, and `a + b - 2^n`
otherwise. -/
@[blueprint "def:arith-mod-law-resadd"
  (statement := /-- \emph{Additivity of the residues.} For $q\ge1$ and all $a,b<q$, with
    $C=C_n(X,Y)$ the carry out of the first $n$ bits: the law (without hypotheses)
    \[ \vdash\ \bigl([X]^n_q=a\bigr),\bigl([Y]^n_q=b\bigr)\Rightarrow C,\
       \bigl([X+Y]^n_q=(a+b)\bmod q\bigr); \]
    \[ \vdash\ \bigl([X]^n_q=a\bigr),\bigl([Y]^n_q=b\bigr),C\Rightarrow
       \bigl([X+Y]^n_q=(a+b-2^n)\bmod q\bigr). \] -/)]
def resAddLaw (q : ℕ) (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := (List.range q).flatMap fun a => (List.range q).flatMap fun b =>
    [[resIs q X n a, resIs q Y n b] ⟹ [carry X Y n, resIs q (uadd X Y) n ((a + b) % q)],
      [resIs q X n a, resIs q Y n b, carry X Y n] ⟹
        [resIs q (uadd X Y) n ((a + b + q - 2 ^ n % q) % q)]]

/-- The residue of `2^j Y`: if the first `j` bits of `P` are false and its bits from `j` on are
those of `Y`, the residue of `P` is `2^j` times the residue of `Y`. -/
@[blueprint "def:arith-mod-law-resshift"
  (statement := /-- \emph{The residue of a shifted number.} If $P_i$ is false for $i<j$ and
    $(P_j,P_{j+1},\dots)\equiv_nY$ (hypotheses; "$P=2^jY$"), then for all $s<q$:
    $\bigl([Y]^n_q=s\bigr)\Rightarrow\bigl([P]^{j+n}_q=2^js\bmod q\bigr)$. -/)]
def resShiftLaw (q : ℕ) (Y P : BitSeq V) (j n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs P 0 j ++ BitSeq.eqSeqs (BitSeq.shift j P) Y n
  concl := (List.range q).map fun s => [resIs q Y n s] ⟹ [resIs q P (j + n) (2 ^ j * s % q)]

/-! ### Comparison with constants -/

/-- Monotonicity in the constant: `X <ₙ c ⟹ X <ₙ c'` for `c ≤ c'`. -/
@[blueprint "def:arith-mod-law-ultconstmono"
  (statement := /-- \emph{Monotonicity in the constant.} For $c\le c'<2^n$:
    $\vdash\bigl((X<_n\underline c)\Rightarrow(X<_n\underline{c'})\bigr)$. -/)]
def ultConstMonoLaw (X : BitSeq V) (c c' n : ℕ) : Law V where
  hyps := []
  concl := [[ult X (BitSeq.ofNat c) n] ⟹ [ult X (BitSeq.ofNat c') n]]

/-- Translation by a constant: without a carry out of `X + c`, `X + c <ₙ a + c` iff
`X <ₙ a`. -/
@[blueprint "def:arith-mod-law-ultaddconst"
  (statement := /-- \emph{Translation by a constant.} For $a+c<2^n$:
    $(C_n(X,\underline c)\Rightarrow)\vdash
    \bigl(X+\underline c<_n\underline{a+c}\bigr)\Leftrightarrow\bigl(X<_n\underline a\bigr)$. -/)]
def ultAddConstLaw (X : BitSeq V) (a c n : ℕ) : Law V where
  hyps := [[carry X (BitSeq.ofNat c) n] ⟹ []]
  concl := Formula.iffSeqs (ult (uadd X (BitSeq.ofNat c)) (BitSeq.ofNat (a + c)) n)
    (ult X (BitSeq.ofNat a) n)

/-- A number below `2^W` is below every constant `c ≥ 2^W`. -/
@[blueprint "def:arith-mod-law-ultconstlow"
  (statement := /-- \emph{Bit length gives a bound.} For $2^W\le c<2^n$: if $X_i$ is false
    for $W\le i<n$ (hypotheses), then $\Rightarrow(X<_n\underline c)$. -/)]
def ultConstLowLaw (X : BitSeq V) (W c n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X W n
  concl := [[] ⟹ [ult X (BitSeq.ofNat c) n]]

/-- A number below a constant `c ≤ 2^W` has no bits from `W` on. -/
@[blueprint "def:arith-mod-law-ultconsthigh"
  (statement := /-- \emph{A bound gives the bit length.} For $c\le2^W$:
    $(\Rightarrow X<_n\underline c)\vdash(X_i\Rightarrow)$ for $W\le i<n$. -/)]
def ultConstHighLaw (X : BitSeq V) (W c n : ℕ) : Law V where
  hyps := [[] ⟹ [ult X (BitSeq.ofNat c) n]]
  concl := BitSeq.zeroSeqs X W n

/-! ### The reduction modulo a large constant -/

/-- The rank indicators are an indicator family. -/
@[blueprint "def:arith-mod-law-rankonehot"
  (statement := /-- \emph{Exactly one rank.} For $Q\ge1$:
    $\vdash\mathrm{OneHot}_{\lfloor2^n/Q\rfloor+1}\bigl(i\mapsto\mathrm{rk}_{Q,n}(X)=i\bigr)$. -/)]
def rankOneHotLaw (Q n : ℕ) (X : BitSeq V) : Law V where
  hyps := []
  concl := oneHotSeqs (rankIs Q n X) (2 ^ n / Q + 1)

/-- The reduction in a known rank: if the rank is `i`, then `[X]_Q ≡ₙ X - i Q`. -/
@[blueprint "def:arith-mod-law-umodcase"
  (statement := /-- \emph{The reduction in a known rank.} For $Q\ge1$:
    $(\Rightarrow\mathrm{rk}_{Q,n}(X)=i)\vdash[X]^n_Q\equiv_nX-\underline{iQ}$. -/)]
def umodCaseLaw (Q n : ℕ) (X : BitSeq V) (i : ℕ) : Law V where
  hyps := [[] ⟹ [rankIs Q n X i]]
  concl := BitSeq.eqSeqs (umodC Q n X) (usub X (BitSeq.ofNat (i * Q))) n

/-- The remainder is below `Q` (for a number with a spare bit). -/
@[blueprint "def:arith-mod-law-umodlt"
  (statement := /-- \emph{The remainder is below the modulus.} For $1\le Q\le2^{n-1}$: if
    $X_{n-1}$ is false (hypothesis), then $\Rightarrow\bigl([X]^n_Q<_n\underline Q\bigr)$. -/)]
def umodLtLaw (Q n : ℕ) (X : BitSeq V) : Law V where
  hyps := BitSeq.zeroSeqs X (n - 1) n
  concl := [[] ⟹ [ult (umodC Q n X) (BitSeq.ofNat Q) n]]

/-- A number below `Q` is its own remainder. -/
@[blueprint "def:arith-mod-law-umodid"
  (statement := /-- \emph{A number below the modulus is its remainder.} For $1\le Q<2^n$:
    $(\Rightarrow X<_n\underline Q)\vdash[X]^n_Q\equiv_nX$. -/)]
def umodIdLaw (Q n : ℕ) (X : BitSeq V) : Law V where
  hyps := [[] ⟹ [ult X (BitSeq.ofNat Q) n]]
  concl := BitSeq.eqSeqs (umodC Q n X) X n

/-- Multiples of `Q` do not change the remainder (for numbers with a spare bit). -/
@[blueprint "def:arith-mod-law-umodaddmul"
  (statement := /-- \emph{Multiples of the modulus do not change the remainder.} For $Q\ge1$
    and $iQ<2^{n-1}$: if $X_{n-1}$ is false (hypothesis), then
    $[X+\underline{iQ}]^n_Q\equiv_n[X]^n_Q$. -/)]
def umodAddMulLaw (Q n : ℕ) (X : BitSeq V) (i : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X (n - 1) n
  concl := BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat (i * Q)))) (umodC Q n X) n

/-- The remainder of a sum is the remainder of the sum of the remainders (for numbers with two
spare bits). -/
@[blueprint "def:arith-mod-law-umodadd"
  (statement := /-- \emph{Addition modulo the constant.} For $Q\ge1$ and $n\ge2$: if
    $X_i,Y_i$ are false for $n-2\le i<n$ (hypotheses), then
    $[X+Y]^n_Q\equiv_n\bigl[[X]^n_Q+[Y]^n_Q\bigr]^n_Q$. -/)]
def umodAddLaw (Q n : ℕ) (X Y : BitSeq V) : Law V where
  hyps := BitSeq.zeroSeqs X (n - 2) n ++ BitSeq.zeroSeqs Y (n - 2) n
  concl := BitSeq.eqSeqs (umodC Q n (uadd X Y))
    (umodC Q n (uadd (umodC Q n X) (umodC Q n Y))) n

end ArithImpl

end TC0SubExp
