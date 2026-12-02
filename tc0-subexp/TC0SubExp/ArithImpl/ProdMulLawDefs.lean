import TC0SubExp.ArithImpl.ProdLawDefs
import TC0SubExp.ArithImpl.MulLawDefs

/-!
# The laws of the iterated product that mention multiplication (definitions)

Definition module: the **statements** of the PTK lemmas of milestone A9 that connect the
iterated product `prodMagW` (Chinese remaindering, `TC0SubExp.ArithImpl.ProdDefs`) with the
unsigned product `umulB` (the iterated sum of the partial products,
`TC0SubExp.ArithImpl.MulDefs`), as computable `Law`-valued functions. The derivability
statements are in `TC0SubExp.ArithImpl.ProdLawsMul`; the laws are tested on all assignments
where their formulas can be evaluated (`TC0SubExp.ArithImpl.ProdMulTest`) and proved valid
where they cannot (`TC0SubExp.ArithImpl.ProdMulValid`).

Conventions as in `TC0SubExp.ArithImpl.ProdLawDefs`. In `umulB b K X Y` the first operand `X`
is the one whose first `K` bits select the partial products `X_j · 2^j · Y`; in all laws below
it is the product of the old factors and `Y` is the new factor. `prodFacHyps Zs B N` are the
sequents "no factor of the list has a bit in `[B, N)`".

## Residues of a product

* `resMulLaw q b K X Y a a' n`: for `X < 2^a`, `Y < 2^a'`, the residue modulo `q` of
  `umulB b K X Y` is the product of the residues.

## The iterated product in one basis

With `F := prodMagW qs W Zs` (the product of the old factors), `n := reconBits qs`:

* `prodMagNilLaw V qs W`: the empty product is `1` (closed formulas);
* `prodMagResLaw qs W b K B Z Zs N q`: the residue modulo `q ∈ qs` of `umulB b K F Z` is the
  residue `prodRes q` of the product of the list `Z :: Zs`;
* **`prodMagStepLaw qs W b K B Z Zs N`** (one step of the recurrence): if `F` has no bits from
  `j B + 1` on and `Z < 2^B`, then `prodMagW qs W (Z :: Zs) ≡ₙ umulB b K F Z`, and
  `prodMagW qs W (Z :: Zs)` has no bits from `(j + 1) B + 1` on. No hypothesis on the old
  factors occurs: this is what makes the induction over the factors possible;
* `prodMagHighLaw qs W B Zs N` (the magnitude bound, the invariant of that induction) and
  `prodMagSuccLaw qs W b K B Z Zs N` (the recurrence for factors below `2^B`).

## Two bases, two reading widths

* `prodMagBasisLaw qs qs' W B Zs N`: independence of the basis;
* `prodMagWidthLaw qs W W' Zs`: independence of the number of bits read from the factors.

## Signs

* `parityConsLaw A As`: the parity of one more sign bit;
* `prodSignLaw p' p nz s o' o`: the propositional schema of the sign bit of
  `Prod_{m+1} ≐ Mul(Prod_m, x_m)`;
* `mulNzLeftLaw x y`: a nonzero product has a nonzero first factor.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Hypotheses on the factors -/

/-- The sequents "no bit sequence of the list `Zs` has a bit in `[B, N)`". -/
@[blueprint "def:arith-prod-fachyps"
  (statement := /-- For a list $Z^{(1)},\dots,Z^{(m)}$ of bit sequences and $B\le N$, the list
    $\mathrm{Fac}_{B,N}(\mathbf Z)$ of the sequents $Z^{(t)}_i\Rightarrow$ for $t\le m$ and
    $B\le i<N$: every factor is below $2^B$, as far as the horizon $N$ reaches. -/)]
def prodFacHyps (Zs : List (BitSeq V)) (B N : ℕ) : List (Sequent V) :=
  Zs.flatMap fun Y => BitSeq.zeroSeqs Y B N

/-! ### Residues of a product -/

/-- The residue modulo `q` of an unsigned product: if `X` has no bits in `[a, K)` and `Y` no
bits in `[a', n)`, the residue of `umulB b K X Y` (first `n` bits) is the product of the
residues of `X` (first `K` bits) and of `Y` (first `n` bits). -/
@[blueprint "def:arith-prod-law-resmul"
  (statement := /-- \emph{The residue of a product.} For $q\ge1$, $1\le b$, $K\le2^b$ and
    $a+a'<n$:
    \[ (X_i\Rightarrow)\ (a\le i<K),\ (Y_i\Rightarrow)\ (a'\le i<n)\ \vdash\
       \bigl([X]^K_q=a_0\bigr),\bigl([Y]^n_q=s\bigr)\Rightarrow
       \bigl([\mathrm{umul}_{b,K}(X,Y)]^n_q=a_0s\bmod q\bigr)\qquad(a_0,s<q). \]
    (The product is below $2^{a+a'}\le2^{n-1}$, so no reduction modulo $2^n$ occurs.) -/)]
def resMulLaw (q b K : ℕ) (X Y : BitSeq V) (a a' n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X a K ++ BitSeq.zeroSeqs Y a' n
  concl := (List.range q).flatMap fun a₀ => (List.range q).map fun s =>
    [resIs q X K a₀, resIs q Y n s] ⟹ [resIs q (umulB b K X Y) n (a₀ * s % q)]

/-! ### The iterated product in one basis -/

/-- The empty product is `1` (closed formulas). -/
@[blueprint "def:arith-prod-law-prodmagnil"
  (statement := /-- \emph{The empty product} (closed formulas): for a nonempty basis
    $\mathbf q$ with horizon $n$: $\vdash\mathrm{PROD}_{\mathbf q,W}()\equiv_n\underline1$. -/)]
def prodMagNilLaw (V : Type u) (qs : List ℕ) (W : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (prodMagW qs W ([] : List (BitSeq V))) (BitSeq.ofNat 1) (reconBits qs)

/-- The residue modulo a prime `q` of the basis of the product `umulB b K F Z` of the old
product `F = prodMagW qs W Zs` and of the new factor `Z` is the residue `prodRes q` of the
product of the list `Z :: Zs`. -/
@[blueprint "def:arith-prod-law-prodmagres"
  (statement := /-- \emph{The residues of one more factor.} For a basis $\mathbf q$ with
    product $Q\ge2^{(j+1)B+1}$, horizon $n$ and $n_0=\lceil\log_2Q\rceil$, a prime $q$ of the
    basis, bit sequences $Z,Z^{(1)},\dots,Z^{(j)}$, $F=\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$,
    $U=\mathrm{umul}_{b,K}(F,Z)$ with $jB+1\le K\le2^b$, $B\le W$ and $N\ge\max(W,n)$:
    \[ (F_i\Rightarrow)\ (jB+1\le i<n),\ (Z_i\Rightarrow)\ (B\le i<N)\ \vdash\
       \bigl([U]^{n_0}_q=r\bigr)\Leftrightarrow\pi_r\qquad(r<q), \]
    where $\pi$ is the residue of the product modulo $q$ of the residue indicators (first $W$
    bits) of $Z,Z^{(1)},\dots,Z^{(j)}$. -/)]
def prodMagResLaw (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V) (Zs : List (BitSeq V))
    (N q : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs) ++
    BitSeq.zeroSeqs Z B N
  concl := (List.range q).flatMap fun r =>
    Formula.iffSeqs (resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) r)
      (prodRes q ((Z :: Zs).map fun Y => resIs q Y W) r)

/-- One step of the recurrence in one basis: if the old product `F = prodMagW qs W Zs` has no
bits from `j B + 1` on and the new factor `Z` is below `2^B`, the product of `Z :: Zs` is
`umulB b K F Z` and has no bits from `(j + 1) B + 1` on. -/
@[blueprint "def:arith-prod-law-prodmagstep"
  (statement := /-- \emph{One step of the recurrence in one basis.} With the notation and the
    side conditions of the law of the residues of one more factor, and
    $F'=\mathrm{PROD}_{\mathbf q,W}(Z,\mathbf Z)$:
    \[ (F_i\Rightarrow)\ (jB+1\le i<n),\ (Z_i\Rightarrow)\ (B\le i<N)\ \vdash\
       F'\equiv_n\mathrm{umul}_{b,K}(F,Z),\qquad(F'_i\Rightarrow)\ ((j+1)B+1\le i<n). \]
    No hypothesis on the old factors $Z^{(t)}$ occurs. -/)]
def prodMagStepLaw (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V) (Zs : List (BitSeq V))
    (N : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs) ++
    BitSeq.zeroSeqs Z B N
  concl := BitSeq.eqSeqs (prodMagW qs W (Z :: Zs)) (umulB b K (prodMagW qs W Zs) Z)
      (reconBits qs) ++
    BitSeq.zeroSeqs (prodMagW qs W (Z :: Zs)) ((Zs.length + 1) * B + 1) (reconBits qs)

/-- The magnitude bound: the product of `j` factors below `2^B` has no bits from `j B + 1`
on. -/
@[blueprint "def:arith-prod-law-prodmaghigh"
  (statement := /-- \emph{The magnitude bound.} For a basis $\mathbf q$ with product
    $Q\ge2^{jB+1}$ and horizon $n$, $B\le W$, $N\ge\max(W,n)$ and bit sequences
    $Z^{(1)},\dots,Z^{(j)}$:
    $\mathrm{Fac}_{B,N}(\mathbf Z)\vdash(\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)_i\Rightarrow)$
    for $jB+1\le i<n$. (The width $jB+1$ of the package.) -/)]
def prodMagHighLaw (qs : List ℕ) (W B : ℕ) (Zs : List (BitSeq V)) (N : ℕ) : Law V where
  hyps := prodFacHyps Zs B N
  concl := BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs)

/-- The recurrence in one basis, for factors below `2^B`. -/
@[blueprint "def:arith-prod-law-prodmagsucc"
  (statement := /-- \emph{The recurrence in one basis.} For a basis $\mathbf q$ with product
    $Q\ge2^{(j+1)B+1}$ and horizon $n$, $jB+1\le K\le2^b$, $B\le W$, $N\ge\max(W,n)$:
    \[ \mathrm{Fac}_{B,N}(Z,\mathbf Z)\ \vdash\ \mathrm{PROD}_{\mathbf q,W}(Z,\mathbf Z)
       \equiv_n\mathrm{umul}_{b,K}\bigl(\mathrm{PROD}_{\mathbf q,W}(\mathbf Z),Z\bigr). \] -/)]
def prodMagSuccLaw (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V) (Zs : List (BitSeq V))
    (N : ℕ) : Law V where
  hyps := prodFacHyps (Z :: Zs) B N
  concl := BitSeq.eqSeqs (prodMagW qs W (Z :: Zs)) (umulB b K (prodMagW qs W Zs) Z)
    (reconBits qs)

/-! ### Two bases, two reading widths -/

/-- Independence of the basis: for factors below `2^B` and two bases with products at least
`2^(j B + 1)`, the iterated products agree. -/
@[blueprint "def:arith-prod-law-prodmagbasis"
  (statement := /-- \emph{Independence of the basis.} For bases $\mathbf q,\mathbf q'$ with
    products $Q,Q'\ge2^{jB+1}$ and horizons $n,n'$, $B\le W$ and $N\ge\max(W,n,n')$:
    $\mathrm{Fac}_{B,N}(\mathbf Z)\vdash\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)
    \equiv_{\max(n,n')}\mathrm{PROD}_{\mathbf q',W}(\mathbf Z)$. -/)]
def prodMagBasisLaw (qs qs' : List ℕ) (W B : ℕ) (Zs : List (BitSeq V)) (N : ℕ) : Law V where
  hyps := prodFacHyps Zs B N
  concl := BitSeq.eqSeqs (prodMagW qs W Zs) (prodMagW qs' W Zs)
    (max (reconBits qs) (reconBits qs'))

/-- Independence of the reading width: if no factor has a bit in `[W, W')`, reading `W'` bits
of every factor gives the same product as reading `W` bits. -/
@[blueprint "def:arith-prod-law-prodmagwidth"
  (statement := /-- \emph{Independence of the reading width.} For $W\le W'$ and every list
    $\mathbf q$: $\mathrm{Fac}_{W,W'}(\mathbf Z)\vdash\mathrm{PROD}_{\mathbf q,W'}(\mathbf Z)
    \equiv_n\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$. -/)]
def prodMagWidthLaw (qs : List ℕ) (W W' : ℕ) (Zs : List (BitSeq V)) : Law V where
  hyps := prodFacHyps Zs W W'
  concl := BitSeq.eqSeqs (prodMagW qs W' Zs) (prodMagW qs W Zs) (reconBits qs)

/-! ### Signs -/

/-- The parity of one more formula: the tally bit `0` of `A :: As` is the exclusive or of `A`
and of the tally bit `0` of `As`. -/
@[blueprint "def:arith-prod-law-paritycons"
  (statement := /-- \emph{The parity of one more sign bit:}
    $\vdash\mathrm{tb}_0(A,\mathbf A)\Leftrightarrow A\oplus\mathrm{tb}_0(\mathbf A)$. -/)]
def parityConsLaw (A : Formula V) (As : List (Formula V)) : Law V where
  hyps := []
  concl := Formula.iffSeqs (tallyBit (A :: As) 0) (bxor A (tallyBit As 0))

/-- The propositional schema of the sign bit of the recurrence: `p'`, `p` are the parities of
the sign bits of `m + 1` and of `m` factors, `s` the last sign bit, `nz`, `o'`, `o` the
disjunctions of the magnitude bits of `Prod_m`, of `Prod_{m+1}` and of `Mul(Prod_m, x_m)`. -/
@[blueprint "def:arith-prod-law-prodsign"
  (statement := /-- The law over six formulas
    \[ p'\Leftrightarrow s\oplus p,\quad o'\Leftrightarrow o,\quad(o\Rightarrow nz)\ \vdash\
       p'\wedge o'\Leftrightarrow\bigl((p\wedge nz)\oplus s\bigr)\wedge o: \]
    the sign bit of $\mathsf{Prod}_{m+1}$ (parity $p'$, nonzero $o'$) is the sign bit of
    $\mathsf{Mul}(\mathsf{Prod}_m,x_m)$, whose first factor has the sign bit $p\wedge nz$. -/)]
def prodSignLaw (p' p nz s o' o : Formula V) : Law V where
  hyps := Formula.iffSeqs p' (bxor s p) ++ Formula.iffSeqs o' o ++ [[o] ⟹ [nz]]
  concl := Formula.iffSeqs (Formula.and [p', o'])
    (Formula.and [bxor (Formula.and [p, nz]) s, o])

/-- A nonzero product has a nonzero first factor. -/
@[blueprint "def:arith-prod-law-mulnzleft"
  (statement := /-- \emph{A nonzero product has a nonzero first factor:} for $B$-interfaces
    $x,y$: $\vdash\bigl(\bigvee_i\mathsf{Mul}(x,y)_i\Rightarrow\bigvee_ix_i\bigr)$. -/)]
def mulNzLeftLaw {B : ℕ} (x y : Interface V B) : Law V where
  hyps := []
  concl := [[Formula.or (mulI x y).mags] ⟹ [Formula.or x.mags]]

end ArithImpl

end TC0SubExp
