import Mathlib
import Architect

/-!
# Chinese-remainder data for iterated multiplication: definitions

Milestone A8 of the plan for the arithmetic package: the hardwired number-theoretic data of the
Beame–Cook–Hoover / Bonet–Pitassi–Raz formulas for the iterated product, and the function these
formulas compute, as ordinary functions on `ℕ`. No formulas and no proof system occur here.
The theorems are in `TC0SubExp.ArithImpl.CRT`; this module contains definitions only.

Everything in this module is computable (`#guard` tests in `TC0SubExp.ArithImpl.CRTTest`).
The definitions are written for clarity, not for speed: the generator `primRoot q` is found
again at every call of `expTab` or `dlog` (about `q ^ 2 / 2` modular powers each).

## The basis (parameter `N`, the number of bits to be determined)

* `crtBound N`: the least `P` with `2 ^ N < P#` (the product of the primes `≤ P`), found by a
  search below `4 N + 291`.
* `crtPrimes N`: the primes `q_1 < … < q_t ≤ crtBound N`, in increasing order.
* `crtMod N`: their product `Q`.

## The tables of one prime `q`

* `IsPrimRoot q g`: `0 < g < q` and every `r ∈ {1, …, q-1}` is `g ^ k mod q` for some
  `k < q - 1`.
* `primRoot q`: the least such `g` (by search; `0` if there is none, i.e. if `q` is not prime).
* `expTab q k = g ^ k mod q`: the exponential table (used for `k < q - 1`).
* `dlog q r`: the least `k < q - 1` with `g ^ k mod q = r`; `0` if there is none (`r = 0`).
* `expTable q`, `dlogTable q`: the two tables as lists.

## The function computed by the formulas

For a list `zs` of factors and one prime `q`:

* `crtZero q zs`: the zero flag "some `z_i mod q` is `0`";
* `crtLogSum q zs`: the sum of the logarithms `dlog q (z_i mod q)`;
* `crtRes q zs`: `0` if the flag is set, `expTab q (crtLogSum q zs mod (q-1))` otherwise.

For a basis `qs` (a list of distinct primes, `IsBasis qs`) with product `Q`:

* `crtCoeff qs q`: the constant `u_q = (Q/q) · ((Q/q)^(q-2) mod q)`, with `u_q ≡ 1 (mod q)` and
  `u_q ≡ 0 (mod q')` for the other primes `q'` of the basis;
* `crtMul qs q k = u_q · k mod Q`: the hardwired multiples of `u_q` (used for `k < q`);
* `crtSumOf qs r = Σ_q crtMul qs q (r q)`: the iterated sum of the reconstruction (`< t Q`);
* `crtRecon qs r = crtSumOf qs r mod Q`: the reconstruction from a residue vector `r`;
* `crtProdWith qs zs = crtRecon qs (q ↦ crtRes q zs)`: the iterated product over the basis `qs`;
* `crtProd B zs`: the same over the standard basis `crtPrimes (m B + 1)`, `m` the number of
  factors;
* `crtProdInt B xs`: the signed version (sign-magnitude: parity of the number of negative
  factors, magnitude by `crtProd`).

Finally `bitTally q W z = Σ_{k<W} (2^k mod q) · bit_k(z)` is the tally by which the residue of a
`W`-bit number modulo a small `q` is computed (`z mod q = bitTally q W z mod q`).
-/

namespace TC0SubExp.ArithImpl.CRT

/-! ### The basis -/

/-- The bound `P(N)` of the basis: the least `P` with `2 ^ N < P#`, searched below
`4 N + 291` (a `P ≤ 4 N + 290` exists by `two_pow_lt_primorial`). -/
@[blueprint "def:arith-crt-bound"
  (statement := /-- For $N\ge0$, $P(N)$ is the least $P$ such that the product $P\#$ of the
    primes $\le P$ exceeds $2^N$. It is found by a search over $P\le4N+290$ (the default value
    of the search is $4N+290$; it is never used, by Lemma `lem:arith-crt-primorial`). -/)]
def crtBound (N : ℕ) : ℕ :=
  ((List.range (4 * N + 291)).find? fun P => decide (2 ^ N < primorial P)).getD (4 * N + 290)

/-- The basis: the primes `q_1 < … < q_t ≤ crtBound N`, in increasing order. -/
@[blueprint "def:arith-crt-primes"
  (statement := /-- The \emph{basis} for $N$ bits is the list $q_1<\dots<q_t$ of all primes
    $\le P(N)$, in increasing order. -/)]
def crtPrimes (N : ℕ) : List ℕ :=
  (List.range (crtBound N + 1)).filter fun p => decide p.Prime

/-- The modulus `Q = q_1 ⋯ q_t` of the basis. -/
@[blueprint "def:arith-crt-mod"
  (statement := /-- The \emph{modulus} of the basis for $N$ bits is $Q:=q_1\cdots q_t=P(N)\#$.
    It satisfies $2^N<Q$. -/)]
def crtMod (N : ℕ) : ℕ := (crtPrimes N).prod

/-! ### Generators, exponential and logarithm tables -/

/-- `g` is a primitive root modulo `q`, in the form the tables use: `0 < g < q` and every
nonzero residue `r` is `g ^ k mod q` for some exponent `k < q - 1`. -/
@[blueprint "def:arith-crt-isprimroot"
  (statement := /-- A natural number $g$ is a \emph{primitive root} modulo $q$ if $0<g<q$ and
    for every $r$ with $0<r<q$ there is $k<q-1$ with $g^k\bmod q=r$. (A decidable statement
    about numbers below $q$.) -/)]
def IsPrimRoot (q g : ℕ) : Prop :=
  0 < g ∧ g < q ∧ ∀ r < q, 0 < r → ∃ k < q - 1, g ^ k % q = r

instance instDecidableIsPrimRoot (q g : ℕ) : Decidable (IsPrimRoot q g) := by
  unfold IsPrimRoot; infer_instance

/-- The generator `g_q`: the least primitive root modulo `q`, found by search (`0` if there is
none). -/
@[blueprint "def:arith-crt-primroot"
  (statement := /-- The \emph{generator} $g_q$ is the least primitive root modulo $q$, found by
    a search over $g<q$; it is $0$ if there is none. For a prime $q$ it is a primitive root
    (Lemma `lem:arith-crt-primroot`). -/)]
def primRoot (q : ℕ) : ℕ :=
  ((List.range q).find? fun g => decide (IsPrimRoot q g)).getD 0

/-- The exponential table: `expTab q k = g_q ^ k mod q`. -/
@[blueprint "def:arith-crt-exptab"
  (statement := /-- The \emph{exponential table} of $q$: $\exp_q(k):=g_q^k\bmod q$. It is used
    for $k<q-1$. -/)]
def expTab (q k : ℕ) : ℕ := primRoot q ^ k % q

/-- The discrete logarithm table: the least `k < q - 1` with `g_q ^ k mod q = r`, and `0` if
there is none (as for `r = 0`). -/
@[blueprint "def:arith-crt-dlog"
  (statement := /-- The \emph{logarithm table} of $q$: $\log_q(r)$ is the least $k<q-1$ with
    $\exp_q(k)=r$, and $0$ if there is no such $k$ (in particular $\log_q(0)=0$ for a prime
    $q$; this value is never used, because of the zero flag). -/)]
def dlog (q r : ℕ) : ℕ :=
  let g := primRoot q
  ((List.range (q - 1)).find? fun k => decide (g ^ k % q = r)).getD 0

/-- The exponential table as a list: `[g^0 mod q, …, g^(q-2) mod q]`. -/
@[blueprint "def:arith-crt-exptable"
  (statement := /-- The exponential table of $q$ as a list:
    $(\exp_q(0),\dots,\exp_q(q-2))$. -/)]
def expTable (q : ℕ) : List ℕ :=
  let g := primRoot q
  (List.range (q - 1)).map fun k => g ^ k % q

/-- The logarithm table as a list: `[dlog q 0, …, dlog q (q-1)]` (the entry of `0` is a
placeholder). -/
@[blueprint "def:arith-crt-dlogtable"
  (statement := /-- The logarithm table of $q$ as a list: $(\log_q(0),\dots,\log_q(q-1))$; the
    entry of $0$ is a placeholder. -/)]
def dlogTable (q : ℕ) : List ℕ := (List.range q).map (dlog q)

/-! ### The product modulo one prime -/

/-- The zero flag of the factors `zs` modulo `q`: some factor is divisible by `q`. -/
@[blueprint "def:arith-crt-zero"
  (statement := /-- The \emph{zero flag} of a list $z_1,\dots,z_m$ of factors modulo $q$ is the
    truth value of ``$z_i\bmod q=0$ for some $i$''. -/)]
def crtZero (q : ℕ) (zs : List ℕ) : Bool := zs.any fun z => decide (z % q = 0)

/-- The sum of the logarithms of the residues of the factors modulo `q`. -/
@[blueprint "def:arith-crt-logsum"
  (statement := /-- The \emph{logarithm sum} of $z_1,\dots,z_m$ modulo $q$ is
    $L_q:=\sum_{i\le m}\log_q(z_i\bmod q)$. It is at most $m(q-2)$. -/)]
def crtLogSum (q : ℕ) (zs : List ℕ) : ℕ := (zs.map fun z => dlog q (z % q)).sum

/-- The residue of the product modulo `q`, as the formulas compute it: `0` if the zero flag is
set, and `expTab q (L mod (q - 1))` for the logarithm sum `L` otherwise. -/
@[blueprint "def:arith-crt-res"
  (statement := /-- The \emph{computed residue} of $z_1,\dots,z_m$ modulo $q$ is
    $$r_q:=\begin{cases}0&\text{if the zero flag modulo $q$ is set,}\\
      \exp_q\bigl(L_q\bmod(q-1)\bigr)&\text{otherwise.}\end{cases}$$
    For a prime $q$ it equals $(z_1\cdots z_m)\bmod q$ (Lemma `lem:arith-crt-res`). -/)]
def crtRes (q : ℕ) (zs : List ℕ) : ℕ :=
  if crtZero q zs then 0 else expTab q (crtLogSum q zs % (q - 1))

/-! ### Reconstruction -/

/-- A basis: a list of distinct primes. -/
@[blueprint "def:arith-crt-isbasis"
  (statement := /-- A \emph{basis} is a list $q_1,\dots,q_t$ of pairwise distinct primes (in
    any order). The standard basis for $N$ bits is one (Lemma `lem:arith-crt-basis`). -/)]
structure IsBasis (qs : List ℕ) : Prop where
  /-- Every member of the basis is a prime. -/
  prime : ∀ q ∈ qs, q.Prime
  /-- The members of the basis are pairwise distinct. -/
  nodup : qs.Nodup

/-- The Chinese-remainder coefficient `u_q = (Q/q) · ((Q/q)^(q-2) mod q)` of the prime `q` in
the basis `qs` with product `Q`. -/
@[blueprint "def:arith-crt-coeff"
  (statement := /-- For a basis $q_1,\dots,q_t$ with product $Q$ and a prime $q$ of the basis,
    the \emph{coefficient} is $u_q:=M_q\cdot(M_q^{\,q-2}\bmod q)$ with $M_q:=Q/q$. If the
    $q_j$ are distinct primes then $u_q\equiv1\pmod q$, $u_q\equiv0\pmod{q'}$ for the other
    primes $q'$ of the basis, and $u_q<Q$. -/)]
def crtCoeff (qs : List ℕ) (q : ℕ) : ℕ :=
  qs.prod / q * ((qs.prod / q) ^ (q - 2) % q)

/-- The hardwired multiples of the coefficient: `crtMul qs q k = u_q · k mod Q`. -/
@[blueprint "def:arith-crt-mul"
  (statement := /-- The table of the \emph{multiples} of the coefficient $u_q$:
    $w_q(k):=u_q\cdot k\bmod Q$. It is used for $k<q$. -/)]
def crtMul (qs : List ℕ) (q k : ℕ) : ℕ := crtCoeff qs q * k % qs.prod

/-- The iterated sum of the reconstruction: `Σ_q crtMul qs q (r q)` over the primes of the
basis, for a residue vector `r`. -/
@[blueprint "def:arith-crt-sumof"
  (statement := /-- For a residue vector $r=(r_q)_q$, the \emph{reconstruction sum} is
    $R:=\sum_{j\le t}w_{q_j}(r_{q_j})$. It is at most $t(Q-1)$. -/)]
def crtSumOf (qs : List ℕ) (r : ℕ → ℕ) : ℕ := (qs.map fun q => crtMul qs q (r q)).sum

/-- The reconstruction from a residue vector: `crtSumOf qs r mod Q`. -/
@[blueprint "def:arith-crt-recon"
  (statement := /-- The \emph{reconstruction} of a residue vector $r$ is $R\bmod Q$, where $R$
    is the reconstruction sum. If the $q_j$ are distinct primes, it is the unique number below
    $Q$ that is congruent to $r_{q_j}$ modulo $q_j$ for every $j$. -/)]
def crtRecon (qs : List ℕ) (r : ℕ → ℕ) : ℕ := crtSumOf qs r % qs.prod

/-- The iterated product over the basis `qs`, as the formulas compute it: the reconstruction
of the computed residues. -/
@[blueprint "def:arith-crt-prodwith"
  (statement := /-- The \emph{iterated product over a basis} $q_1,\dots,q_t$ of the factors
    $z_1,\dots,z_m$ is the reconstruction of the vector of the computed residues:
    $$\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]:=
      \Bigl(\sum_{j\le t}w_{q_j}(r_{q_j})\Bigr)\bmod Q.$$
    If the $q_j$ are distinct primes it equals $(z_1\cdots z_m)\bmod Q$
    (Theorem `lem:arith-crt-prodwith`). -/)]
def crtProdWith (qs zs : List ℕ) : ℕ := crtRecon qs fun q => crtRes q zs

/-- The iterated product of `m` factors of `B` bits: `crtProdWith` over the standard basis for
`m B + 1` bits. -/
@[blueprint "def:arith-crt-prod"
  (statement := /-- The \emph{iterated product} of $m$ factors $z_1,\dots,z_m$ of $B$ bits is
    $\mathrm{PROD}_B[z_1,\dots,z_m]:=\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]$ for the standard
    basis $\mathbf q$ for $N=mB+1$ bits. If $z_i<2^B$ for all $i$ it equals $z_1\cdots z_m$
    (Theorem `lem:arith-crt-prod`). -/)]
def crtProd (B : ℕ) (zs : List ℕ) : ℕ := crtProdWith (crtPrimes (zs.length * B + 1)) zs

/-- The signed iterated product in sign-magnitude form: the sign is the parity of the number
of negative factors, the magnitude is `crtProd` of the magnitudes. -/
@[blueprint "def:arith-crt-prodint"
  (statement := /-- The \emph{signed iterated product} of integers $x_1,\dots,x_m$ with
    $|x_i|<2^B$ is $(-1)^{s}\cdot\mathrm{PROD}_B[|x_1|,\dots,|x_m|]$, where $s$ is the number of
    negative factors (sign-magnitude: the magnitude is computed by Chinese remaindering, the
    sign by parity). -/)]
def crtProdInt (B : ℕ) (xs : List ℤ) : ℤ :=
  (if (xs.countP fun x => decide (x < 0)) % 2 = 1 then -1 else 1) *
    (crtProd B (xs.map Int.natAbs) : ℤ)

/-! ### Residues of binary numbers -/

/-- The tally of a `W`-bit number modulo `q`: `Σ_{k<W} (2^k mod q) · bit_k(z)`. -/
@[blueprint "def:arith-crt-bittally"
  (statement := /-- The \emph{tally} of a number $z$ of $W$ bits modulo $q$ is
    $\sum_{k<W}(2^k\bmod q)\,z_k$, where $z_k$ is the $k$-th binary digit of $z$. It is at most
    $W(q-1)$ and congruent to $z$ modulo $q$ when $z<2^W$. -/)]
def bitTally (q W z : ℕ) : ℕ :=
  ∑ k ∈ Finset.range W, 2 ^ k % q * (z.testBit k).toNat

end TC0SubExp.ArithImpl.CRT
