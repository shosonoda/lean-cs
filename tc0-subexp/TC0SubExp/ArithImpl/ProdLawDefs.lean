import TC0SubExp.ArithImpl.ProdDefs
import TC0SubExp.ArithImpl.ModLawDefs

/-!
# The laws of the iterated-multiplication family (definitions)

Definition module: the **statements** of the PTK lemmas of milestone A9 that do not mention
multiplication, as computable `Law`-valued functions: the laws about the product of residues
and about the Chinese-remainder reconstruction. The derivability statements are in
`TC0SubExp.ArithImpl.ProdLawsRes` and `TC0SubExp.ArithImpl.ProdLawsRecon`; every law of this
file is tested for validity on all assignments for small parameters in
`TC0SubExp.ArithImpl.ProdTest`. The conventions are those of
`TC0SubExp.ArithImpl.ModLawDefs` (`oneHotSeqs ρ k`: exactly one of `ρ 0, …, ρ (k-1)` is true).
The laws that involve the multiplication of the package (which are stated when the
multiplication package exists) are not part of this file.

## Tables on indicator families used in the laws

* `mulInd q π ρ`: the product modulo `q` of two indicator families (the disjunction of the
  `π a ∧ ρ b` with `a b mod q = r`);
* `shiftInd q d ρ`: the indicator family of `(r₀ + d) mod q`.

## The product of residues

* `prodResNilLaw V q`: the residue of the empty product is `1` (closed formulas);
* `prodResOneHotLaw q ρs`: the residue of the product is an indicator family (for arbitrary
  families `ρs`);
* **`prodResConsLaw q ρ ρs`**: the recurrence at the level of residues, including zero
  residues: the residue of the product of `ρ, ρs` is the product modulo `q` of the residue of
  the product of `ρs` and of `ρ`.

## Reconstruction

* `reconResLaw qs ρ q`: the residue modulo `q ∈ qs` of the reconstruction is `ρ q`
  (Bonet–Pitassi–Raz, Claim 7.39);
* `reconShiftLaw qs ρ d`: the reconstruction is additive modulo `Q` in a constant residue
  vector `d`;
* **`reconUniqueLaw qs U`**: a number below `Q` is the reconstruction of its residues (the
  hard direction of the Chinese remainder theorem; Bonet–Pitassi–Raz, Lemmas 7.40 and 7.42).

`reconParam qs` is the size parameter of the statements about a basis `qs`; `prodD₀` is the
depth constant planned for the iterated-multiplication extension.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Tables on indicator families -/

/-- The product modulo `q` of two indicator families: the disjunction of the `π a ∧ ρ b` with
`a, b < q` and `a b mod q = r`. -/
@[blueprint "def:arith-prod-mulind"
  (statement := /-- For families $\pi,\rho$ of formulas and $r<q$:
    $(\pi\cdot_q\rho)_r:=\bigvee_{a,b<q,\ ab\bmod q=r}(\pi_a\wedge\rho_b)$. For indicator
    families of $a_0,b_0<q$ it is the indicator family of $a_0b_0\bmod q$. -/)]
def mulInd (q : ℕ) (π ρ : ℕ → Formula V) (r : ℕ) : Formula V :=
  Formula.or ((List.range q).flatMap fun a =>
    ((List.range q).filter fun b => a * b % q = r).map fun b => Formula.and [π a, ρ b])

/-- The indicator family of `(r₀ + d) mod q`, for an indicator family `ρ` of `r₀ < q`. -/
@[blueprint "def:arith-prod-shiftind"
  (statement := /-- For a family $\rho$ of formulas and a constant $d$:
    $(\rho\oplus_qd)_r:=\rho_{(r-d)\bmod q}$. For an indicator family of $r_0<q$ it is the
    indicator family of $(r_0+d)\bmod q$. -/)]
def shiftInd (q d : ℕ) (ρ : ℕ → Formula V) : ℕ → Formula V :=
  fun r => ρ ((r + q - d % q) % q)

/-! ### The product of residues -/

/-- The residue of the empty product is `1` (closed formulas). -/
@[blueprint "def:arith-prod-law-prodresnil"
  (statement := /-- \emph{The empty product} (closed formulas): for a prime $q$ and the empty
    list of families, $\vdash(\Rightarrow\pi_1)$ and $\vdash(\pi_r\Rightarrow)$ for
    $r<q$, $r\ne1$. -/)]
def prodResNilLaw (V : Type u) (q : ℕ) : Law V where
  hyps := []
  concl := (List.range q).map fun r =>
    if r = 1 then [] ⟹ [prodRes q ([] : List (ℕ → Formula V)) r]
    else [prodRes q ([] : List (ℕ → Formula V)) r] ⟹ []

/-- The residue of the product is an indicator family, for arbitrary families. -/
@[blueprint "def:arith-prod-law-prodresonehot"
  (statement := /-- \emph{Exactly one residue of the product.} For a prime $q$ and arbitrary
    families $\rho^{(1)},\dots,\rho^{(m)}$ (no hypotheses):
    $\vdash\mathrm{OneHot}_q(\pi)$ for the residue $\pi$ of the product. -/)]
def prodResOneHotLaw (q : ℕ) (ρs : List (ℕ → Formula V)) : Law V where
  hyps := []
  concl := oneHotSeqs (prodRes q ρs) q

/-- The recurrence at the level of residues: the residue of the product of `ρ, ρs` is the
product modulo `q` of the residue of the product of `ρs` and of `ρ`. -/
@[blueprint "def:arith-prod-law-prodrescons"
  (statement := /-- \emph{The recurrence at the level of residues.} For a prime $q$, a family
    $\rho$ and families $\rho^{(1)},\dots,\rho^{(m)}$, with $\pi'$ the residue of the product
    of $\rho,\rho^{(1)},\dots,\rho^{(m)}$ and $\pi$ that of $\rho^{(1)},\dots,\rho^{(m)}$:
    \[ \mathrm{OneHot}_q(\rho)\ \vdash\ \pi'_r\Leftrightarrow(\pi\cdot_q\rho)_r\qquad(r<q). \]
    It includes the zero residues: $\pi'_0$ is the zero flag of the longer list. -/)]
def prodResConsLaw (q : ℕ) (ρ : ℕ → Formula V) (ρs : List (ℕ → Formula V)) : Law V where
  hyps := oneHotSeqs ρ q
  concl := (List.range q).flatMap fun r =>
    Formula.iffSeqs (prodRes q (ρ :: ρs) r) (mulInd q (prodRes q ρs) ρ r)

/-! ### Reconstruction -/

/-- The residue modulo a prime `q` of the basis of the reconstruction of `ρ` is `ρ q`. -/
@[blueprint "def:arith-prod-law-reconres"
  (statement := /-- \emph{The residues of the reconstruction.} For a basis $\mathbf q$ with
    horizon $n=n_{\mathbf q}$, families $\rho^{(q')}$ and a prime $q$ of the basis, with
    $F$ the reconstruction of $\rho$:
    \[ \mathrm{OneHot}_{q'}(\rho^{(q')})\ (q'\in\mathbf q)\ \vdash\
       \bigl([F]^n_q=r\bigr)\Leftrightarrow\rho^{(q)}_r\qquad(r<q). \] -/)]
def reconResLaw (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (q : ℕ) : Law V where
  hyps := qs.flatMap fun q' => oneHotSeqs (ρ q') q'
  concl := (List.range q).flatMap fun r =>
    Formula.iffSeqs (resIs q (reconSeq qs ρ) (reconBits qs) r) (ρ q r)

/-- The reconstruction is additive modulo `Q` in a constant residue vector `d`. -/
@[blueprint "def:arith-prod-law-reconshift"
  (statement := /-- \emph{The reconstruction is additive modulo $Q$.} For a basis $\mathbf q$
    with product $Q$ and horizon $n$, families $\rho^{(q)}$ and constants $d_q$, with $F$ the
    reconstruction of $\rho$, $F'$ that of the shifted families $\rho^{(q)}\oplus_qd_q$, and
    $D$ the reconstruction of the constant residue vector $d$ (a number below $Q$):
    \[ \mathrm{OneHot}_q(\rho^{(q)})\ (q\in\mathbf q)\ \vdash\
       F'\equiv_n\bigl[F+\underline D\bigr]^n_Q. \] -/)]
def reconShiftLaw (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ) : Law V where
  hyps := qs.flatMap fun q => oneHotSeqs (ρ q) q
  concl := BitSeq.eqSeqs (reconSeq qs fun q => shiftInd q (d q) (ρ q))
    (umodC qs.prod (reconBits qs)
      (uadd (reconSeq qs ρ) (BitSeq.ofNat (CRT.crtRecon qs d)))) (reconBits qs)

/-- A number below `Q` is the reconstruction of its residues. -/
@[blueprint "def:arith-prod-law-reconunique"
  (statement := /-- \emph{A number below $Q$ is the reconstruction of its residues.} For a
    basis $\mathbf q$ with product $Q$, horizon $n$ and $n_0=\lceil\log_2Q\rceil$:
    \[ (U_i\Rightarrow)\ (n_0\le i<n),\ (\Rightarrow U<_n\underline Q)\ \vdash\
       \text{the reconstruction of }\bigl([U]^{n_0}_q=r\bigr)_{q,r}\ \equiv_n\ U. \]
    Hence two numbers below $Q$ with equivalent residue indicators modulo every prime of the
    basis are equal bit by bit (the injectivity of the residue representation). -/)]
def reconUniqueLaw (qs : List ℕ) (U : BitSeq V) : Law V where
  hyps := BitSeq.zeroSeqs U (Nat.clog 2 qs.prod) (reconBits qs) ++
    [[] ⟹ [ult U (BitSeq.ofNat qs.prod) (reconBits qs)]]
  concl := BitSeq.eqSeqs (reconSeq qs fun q => resIs q U (Nat.clog 2 qs.prod)) U (reconBits qs)

/-! ### The size parameter of a basis -/

/-- The size parameter of the laws about the reconstruction over a basis `qs`: the horizon,
the sum of the primes (which bounds every prime and their number) and the number of the
multiples of `Q` that are compared. For the standard bases it is polynomial in `m B`. -/
@[blueprint "def:arith-prod-reconparam"
  (statement := /-- The \emph{size parameter} of a basis $\mathbf q=(q_1,\dots,q_t)$ with
    product $Q$ and horizon $n=n_{\mathbf q}$ is
    $N_{\mathbf q}:=n+\sum_jq_j+\lfloor2^n/Q\rfloor$. The sizes of the derivations of the laws
    about the reconstruction are polynomial in $N_{\mathbf q}$ and in the size of the
    operands; for the standard basis for $N$ bits, $N_{\mathbf q}$ is polynomial in $N$
    ($q_j,t\le4N+290$, $n\le N+2\lceil\log_2(4N+291)\rceil+3$,
    $\lfloor2^n/Q\rfloor\le16(t+1)$). -/)]
def reconParam (qs : List ℕ) : ℕ :=
  reconBits qs + qs.sum + 2 ^ reconBits qs / qs.prod

/-! ### The depth constant planned for the extension -/

/-- The depth constant planned for the iterated-multiplication extension: the template
`prodTemplate m B` has depth `≤ 34`; the derivations are planned with depth at most `220`. -/
@[blueprint "def:arith-prod-d0"
  (statement := /-- The depth constant planned for the iterated-multiplication extension is
    $d_0=250$: the template $\mathsf{Prod}_{m,B}$ has depth at most $34$, and the planned
    derivations of the three laws use formulas of depth at most $220$ (the reconstruction of
    the residues of a product $\mathsf{Mul}(\mathsf{Prod}_m,x_m)$, and the calculus of
    congruences modulo $Q$ applied to it). -/)]
def prodD₀ : ℕ := 250

end ArithImpl

end TC0SubExp
