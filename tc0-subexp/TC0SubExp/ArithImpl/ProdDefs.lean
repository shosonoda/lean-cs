import TC0SubExp.ArithImpl.ModDefs
import TC0SubExp.ArithImpl.SumDefs
import TC0SubExp.ArithImpl.CRTDefs

/-!
# The iterated-multiplication family (definitions)

Definition module: the formula families of milestone A9 of the plan for the arithmetic package,
as **computable** functions (they are evaluated in
`TC0SubExp.ArithImpl.ProdTest`). The semantics and the bounds are proved in
`TC0SubExp.ArithImpl.ProdSem`. The hardwired number-theoretic data (the basis of primes,
the logarithm tables, the multiples of the Chinese-remainder coefficients) are those of
`TC0SubExp.ArithImpl.CRTDefs`.

The construction is that of Beame–Cook–Hoover as used by Bonet–Pitassi–Raz (Section 3.4), with
a zero flag, with the multiples reduced modulo `Q`, and with the basis and the number of bits
read from each factor as parameters. A small number below `k` is never written in binary: it
is given by an **indicator family** `ρ : ℕ → Formula V` (exactly one of `ρ 0, …, ρ (k-1)` is
true), and tables are disjunctions.

## Tables on indicator families

* `selSeq k w ρ`: the bit sequence of the constant `w r` selected by the indicator family `ρ`
  of range `k` (bit `i` is the disjunction of the `ρ r` with `r < k` such that `w r` has the
  binary digit `i`);
* `geInd k f ρ a`: "`f r ≥ a`" for the `r` selected by `ρ` (the unary form of `f r`).

## The product modulo one prime `q`

For a list `ρs` of indicator families (the residues of the factors modulo `q`):

* `logBlock q ρ`: the `q - 2` formulas "`dlog q r ≥ a`", `a = 1, …, q - 2`: the discrete
  logarithm of the residue in unary; `logList q ρs`: the concatenation of these blocks, whose
  number of true formulas is the sum of the logarithms;
* `zeroFlag ρs`: some residue is `0`;
* `prodRes q ρs r`: the indicator family of the residue of the product: `zeroFlag ρs` for
  `r = 0`, and for `r ≠ 0` "no residue is `0` and the sum of the logarithms is
  `≡ dlog q r (mod q - 1)`" (`modIs` of `TC0SubExp.ArithImpl.ModDefs`).

## Reconstruction

For a basis `qs` with product `Q` and indicator families `ρ q` (`q ∈ qs`):

* `reconSum qs ρ`: the unsigned iterated sum (`usumB`) of the `t` selected constants
  `crtMul qs q r_q = u_q r_q mod Q`; it is below `t Q`;
* `reconBits qs`: the horizon `⌈log₂ Q⌉ + ⌈log₂ (t + 1)⌉ + 2` of the reduction: the number of
  bits of this sum and two more (the two spare bits are for the PTK derivations: every sum of
  two numbers that occurs in them stays below the horizon for reasons of bit length);
* `reconSeq qs ρ := umodC Q (reconBits qs) (reconSum qs ρ)`: its reduction modulo `Q`.

## The product

* `prodMagW qs W Zs`: the unsigned iterated product of the numbers given by the first `W` bits
  of the bit sequences of the list `Zs`, over the basis `qs`: the reconstruction of the
  residues `prodRes q` of the residue indicators `resIs q Z W` of the factors. Its value is the
  product modulo `Q`.
* `prodI xs`: the signed iterated product of `m` interfaces of width `B`, an interface of width
  `m B + 1` in sign-magnitude form: the magnitude is `prodMagW` over the standard basis
  `crtPrimes (m B + 1)` (so that `Q > 2^(m B + 1)`), the sign bit is "the number of true sign
  bits is odd, and the magnitude is not zero".
* `prodTemplate m B := prodI` of the `m` formal inputs: the template `prod m B` of the package.

The lists of the factors are in reverse order (`magList`, `signList`), so that the lists for
`m + 1` inputs are the last input followed by the lists for the first `m` inputs (the form of
the recurrence `Prod_{m+1}(x_0..x_m) ≐ Mul(Prod_m(x_0..x_{m-1}), x_m)`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Tables on indicator families -/

/-- `ρ` is an indicator family of `r₀` with range `k` under the assignment `σ`: for `r < k`,
the formula `ρ r` is true iff `r = r₀`. -/
@[blueprint "def:arith-prod-isind"
  (statement := /-- A family $\rho_0,\rho_1,\dots$ of formulas is an \emph{indicator family
    of $r_0$ with range $k$} under an assignment $\sigma$ if for every $r<k$: $\rho_r$ is true
    under $\sigma$ iff $r=r_0$. (A small number $r_0<k$ in unary ``one-hot'' form; the residue
    indicators $([X]^n_q=r)_{r<q}$ are the indicator family of
    $\mathrm{val}^n_\sigma(X)\bmod q$.) -/)]
def IsInd (σ : V → Bool) (ρ : ℕ → Formula V) (k r₀ : ℕ) : Prop :=
  ∀ r < k, (ρ r).eval σ = decide (r = r₀)

/-- The constant `w r` selected by an indicator family `ρ` of range `k`, as a bit sequence:
bit `i` is the disjunction of the `ρ r`, `r < k`, such that `w r` has the binary digit `i`. -/
@[blueprint "def:arith-prod-selseq"
  (statement := /-- For a table $w\colon\{0,\dots,k-1\}\to\mathbb N$ and a family
    $\rho_0,\dots,\rho_{k-1}$ of formulas, the \emph{selected constant} is the bit sequence
    \[ \mathrm{sel}_w(\rho)_i:=\bigvee_{r<k,\ \mathrm{bit}_i(w(r))=1}\rho_r. \]
    If exactly one $\rho_{r_0}$ is true under $\sigma$ (an \emph{indicator family} of $r_0$),
    its bits are the binary digits of $w(r_0)$. -/)]
def selSeq (k : ℕ) (w : ℕ → ℕ) (ρ : ℕ → Formula V) : BitSeq V := fun i =>
  Formula.or (((List.range k).filter fun r => (w r).testBit i).map ρ)

/-- "`f r ≥ a`" for the `r` selected by an indicator family `ρ` of range `k`: the disjunction
of the `ρ r`, `r < k`, with `a ≤ f r`. -/
@[blueprint "def:arith-prod-geind"
  (statement := /-- For a table $f\colon\{0,\dots,k-1\}\to\mathbb N$, a family
    $\rho_0,\dots,\rho_{k-1}$ of formulas and $a\in\mathbb N$:
    $\bigl(f(\rho)\ge a\bigr):=\bigvee_{r<k,\ f(r)\ge a}\rho_r$. For an indicator family of
    $r_0$ it is true iff $f(r_0)\ge a$; the formulas for $a=1,2,\dots$ write $f(r_0)$ in
    unary. -/)]
def geInd (k : ℕ) (f : ℕ → ℕ) (ρ : ℕ → Formula V) (a : ℕ) : Formula V :=
  Formula.or (((List.range k).filter fun r => a ≤ f r).map ρ)

/-! ### The product modulo one prime -/

/-- The discrete logarithm of the residue selected by `ρ`, in unary: the `q - 2` formulas
"`dlog q r ≥ a`", `a = 1, …, q - 2`. -/
@[blueprint "def:arith-prod-logblock"
  (statement := /-- For a prime $q$ and an indicator family $\rho$ of a residue $r_0<q$, the
    \emph{logarithm block} is the list of the $q-2$ formulas
    $(\log_q(\rho)\ge a)$, $a=1,\dots,q-2$. The number of its true formulas is
    $\log_q(r_0)\le q-2$ (it is $0$ for $r_0=0$, the placeholder of the logarithm table). -/)]
def logBlock (q : ℕ) (ρ : ℕ → Formula V) : List (Formula V) :=
  (List.range (q - 2)).map fun a => geInd q (CRT.dlog q) ρ (a + 1)

/-- The concatenation of the logarithm blocks of a list of indicator families: its number of
true formulas is the sum of the logarithms. -/
@[blueprint "def:arith-prod-loglist"
  (statement := /-- For indicator families $\rho^{(1)},\dots,\rho^{(m)}$ of residues modulo
    $q$, the \emph{logarithm list} is the concatenation of their logarithm blocks, a list of
    $m(q-2)$ formulas; the number of its true formulas is the logarithm sum
    $\sum_t\log_q(r_t)$. For the list $\rho,\rho^{(1)},\dots$ it is the block of $\rho$
    followed by the logarithm list of $\rho^{(1)},\dots$ -/)]
def logList (q : ℕ) (ρs : List (ℕ → Formula V)) : List (Formula V) :=
  ρs.flatMap (logBlock q)

/-- The zero flag: some of the residues is `0`. -/
@[blueprint "def:arith-prod-zeroflag"
  (statement := /-- The \emph{zero flag} of indicator families $\rho^{(1)},\dots,\rho^{(m)}$
    is $\bigvee_t\rho^{(t)}_0$: some residue is $0$. -/)]
def zeroFlag (ρs : List (ℕ → Formula V)) : Formula V :=
  Formula.or (ρs.map fun ρ => ρ 0)

/-- The indicator family of the residue of the product modulo `q`: for `r = 0` the zero flag;
for `r ≠ 0` "the zero flag is not set and the logarithm sum is `≡ dlog q r` modulo
`q - 1`". -/
@[blueprint "def:arith-prod-prodres"
  (statement := /-- For a prime $q$ and indicator families $\rho^{(1)},\dots,\rho^{(m)}$ of
    residues $r_1,\dots,r_m$ modulo $q$, with zero flag $Z$ and logarithm list $\Lambda$, the
    \emph{residue of the product} is the family
    \[ \pi_0:=Z,\qquad \pi_r:=\neg Z\wedge\mathrm{Mod}_{q-1,\log_q(r)}(\Lambda)\quad(0<r<q). \]
    It is the indicator family of $r_1\cdots r_m\bmod q$ (the exponential table is read
    backwards: $\exp_q(k)=r$ iff $k=\log_q(r)$). -/)]
def prodRes (q : ℕ) (ρs : List (ℕ → Formula V)) (r : ℕ) : Formula V :=
  if r = 0 then zeroFlag ρs
  else Formula.and [neg (zeroFlag ρs), modIs (q - 1) (CRT.dlog q r) (logList q ρs)]

/-! ### Reconstruction -/

/-- The sum of the Chinese-remainder reconstruction: the unsigned iterated sum of the selected
multiples `crtMul qs q r_q = u_q r_q mod Q`, `q ∈ qs`. -/
@[blueprint "def:arith-prod-reconsum"
  (statement := /-- For a basis $\mathbf q=(q_1,\dots,q_t)$ with product $Q$ and indicator
    families $\rho^{(q)}$ of residues $r_q<q$, the \emph{reconstruction sum} is the unsigned
    iterated sum of the $t$ selected constants,
    \[ R:=\mathrm{usum}_{b(t)}\bigl(\mathrm{sel}_{w_{q_1}}(\rho^{(q_1)}),\dots,
       \mathrm{sel}_{w_{q_t}}(\rho^{(q_t)})\bigr),\qquad w_q(k)=u_qk\bmod Q; \]
    its value is $\sum_jw_{q_j}(r_{q_j})\le t\,(Q-1)$. -/)]
def reconSum (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) : BitSeq V :=
  usumB (sumBlock qs.length) (qs.map fun q => selSeq q (CRT.crtMul qs q) (ρ q))

/-- The horizon of the reduction of the reconstruction sum: `⌈log₂ Q⌉ + ⌈log₂ (t + 1)⌉ + 2`
(the number of bits of the sum, and two spare bits). -/
@[blueprint "def:arith-prod-reconbits"
  (statement := /-- The \emph{horizon} of the reconstruction over a basis of $t$ primes with
    product $Q$ is $n_{\mathbf q}:=\lceil\log_2Q\rceil+\lceil\log_2(t+1)\rceil+2$. The
    reconstruction sum is below $2^{n_{\mathbf q}-2}$ (indeed
    $t\,(Q-1)<2^{\lceil\log_2Q\rceil+\lceil\log_2(t+1)\rceil}$); the two spare bits make
    every sum of two numbers in the PTK derivations smaller than $2^{n_{\mathbf q}}$ for
    reasons of bit length alone. -/)]
def reconBits (qs : List ℕ) : ℕ := Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1) + 2

/-- The Chinese-remainder reconstruction: the reconstruction sum reduced modulo `Q`. -/
@[blueprint "def:arith-prod-reconseq"
  (statement := /-- The \emph{reconstruction} of indicator families $\rho^{(q)}$ over a basis
    $\mathbf q$ with product $Q$ is the bit sequence $[R]^{n_{\mathbf q}}_Q$: the
    reconstruction sum reduced modulo $Q$. If the $q_j$ are distinct primes and $\rho^{(q)}$
    is an indicator family of $r_q<q$, its value is the unique number below $Q$ that is
    congruent to $r_{q_j}$ modulo $q_j$ for every $j$. -/)]
def reconSeq (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) : BitSeq V :=
  umodC qs.prod (reconBits qs) (reconSum qs ρ)

/-! ### The unsigned iterated product -/

/-- The unsigned iterated product over the basis `qs` of the numbers given by the first `W`
bits of the bit sequences of the list `Zs`. -/
@[blueprint "def:arith-prod-prodmagw"
  (statement := /-- \emph{Unsigned iterated product over a basis.} For a basis $\mathbf q$
    with product $Q$, a number $W$ of bits and bit sequences $Z^{(1)},\dots,Z^{(m)}$:
    \[ \mathrm{PROD}_{\mathbf q,W}(Z^{(1)},\dots,Z^{(m)}):=\text{the reconstruction of the
       families }\pi^{(q)}\ (q\in\mathbf q), \]
    where $\pi^{(q)}$ is the residue of the product modulo $q$ of the residue indicators
    $([Z^{(t)}]^W_q=r)_{r<q}$ of the factors. If the $q_j$ are distinct primes, its value is
    $\prod_t\mathrm{val}^W_\sigma(Z^{(t)})\bmod Q$. Its depth is at most $32$ for bits of
    depth $0$. -/)]
def prodMagW (qs : List ℕ) (W : ℕ) (Zs : List (BitSeq V)) : BitSeq V :=
  reconSeq qs fun q => prodRes q (Zs.map fun Z => resIs q Z W)

/-! ### The signed iterated product -/

section Signed

variable {m B : ℕ}

/-- The magnitudes of `m` interfaces as bit sequences, as a list in reverse order:
`[|x_{m-1}|, …, |x_0|]`. -/
@[blueprint "def:arith-prod-maglist"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$, the list
    $(|x_{m-1}|,\dots,|x_0|)$ of their magnitude sequences, in reverse order. -/)]
def magList (xs : Fin m → Interface V B) : List (BitSeq V) :=
  (List.ofFn fun t => magSeq (xs t)).reverse

/-- The sign bits of `m` interfaces, as a list in reverse order. -/
@[blueprint "def:arith-prod-signlist"
  (statement := /-- For interfaces $x_0,\dots,x_{m-1}$, the list
    $(x_{m-1}^\pm,\dots,x_0^\pm)$ of their sign bits, in reverse order. -/)]
def signList (xs : Fin m → Interface V B) : List (Formula V) :=
  (List.ofFn fun t => (xs t).sign).reverse

/-- Signed iterated multiplication of `m` interfaces of width `B`, in sign-magnitude form at
the width `m B + 1`: the magnitude is the unsigned iterated product of the magnitudes over the
standard basis for `m B + 1` bits; the sign bit is "the number of true sign bits is odd and
the magnitude is not zero". -/
@[blueprint "def:arith-prod-prodi"
  (statement := /-- \emph{Signed iterated multiplication} of $B$-interfaces
    $x_0,\dots,x_{m-1}$ over any variables, with $N=mB+1$ and $\mathbf q$ the standard basis
    for $N$ bits ($Q>2^N$): the $N$-interface $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ with
    magnitude bits
    \[ P_i:=\mathrm{PROD}_{\mathbf q,B}(|x_{m-1}|,\dots,|x_0|)_i\quad(i<N) \]
    and sign bit $\mathrm{tb}_0(x_{m-1}^\pm,\dots,x_0^\pm)\wedge\bigvee_{i<N}P_i$ (the parity
    of the sign bits, normalized at zero). Under every assignment it is canonical and has the
    value $\prod_{t<m}\mathrm{val}_\sigma(x_t)$. -/)]
def prodI (xs : Fin m → Interface V B) : Interface V (m * B + 1) where
  sign := Formula.and [tallyBit (signList xs) 0,
    Formula.or (List.ofFn fun i : Fin (m * B + 1) =>
      prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) i)]
  mag i := prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) i

end Signed

/-- The iterated-multiplication template: signed iterated multiplication of the `m` formal
inputs of width `B`. -/
@[blueprint "def:arith-prod-template"
  (statement := /-- The \emph{iterated-multiplication template}
    $\mathsf{Prod}_{m,B}:=\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ for the $m$ formal
    $B$-interfaces; an $(mB+1)$-interface over $\mathrm{ArithVar}(m,B)$ of depth at most $34$
    and of size polynomial in $m$ and $B$. -/)]
def prodTemplate (m B : ℕ) : Interface (ArithVar m B) (m * B + 1) :=
  prodI fun t => ArithVar.input t

end ArithImpl

end TC0SubExp
