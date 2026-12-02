import TC0SubExp.ArithImpl.ProdLawDefs
import TC0SubExp.ArithImpl.AddTest

/-!
# Exhaustive tests of the reduction modulo constants and of the iterated-multiplication family

Test module (no theorem): the definitions of `TC0SubExp.ArithImpl.ModDefs` and
`TC0SubExp.ArithImpl.ProdDefs` and the laws of `TC0SubExp.ArithImpl.ModLawDefs` and
`TC0SubExp.ArithImpl.ProdLawDefs` are evaluated with `#guard` (the file fails to compile if a
test fails). The helpers `assignOf`, `codeAssign`, `checkOn`, `isCanB` are those of
`TC0SubExp.ArithImpl.AddTest`.

The formulas of the iterated product are large (the template has `3.4 · 10^6` symbols at
`(m, B) = (0, 1)` and `1.2 · 10^7` at `(1, 1)`; one bit of the unsigned product of one factor
of two bits over the basis `2, 3, 5` has more than `5 · 10^7`), so the complete template is
evaluated for `m ≤ 1`, `B = 1` only, and the stages are tested separately at formal operands.
Every formula is built once and evaluated under all assignments (`bitsOf`, `valBits`).

* **I1** for `prodTemplate m B` at `(m, B) = (0, 1), (0, 2), (1, 1)`, all assignments
  (including the negative zero).
* The residue indicators `resIs q X W` against `val mod q`, for `q ≤ 7`, `W ≤ 6`; the rank
  indicators and the reduction `umodC Q n` against `val / Q` and `val mod Q`, for `Q ≤ 9`,
  `n ≤ 5`.
* The product of residues `prodRes q` at formal indicator families (all tuples of residues),
  for `q = 2, 3, 5` (up to three factors), `q = 7` (two and three), `q = 11` (two).
* The reconstruction `reconSeq` at formal indicator families (all residue vectors), for the
  bases `[2]`, `[3]`, `[5]`, `[2, 3]`; the unsigned product `prodMagW` over the basis `[2]`
  (up to three factors of one bit).
* **Validity of the specification**: every law of `ModLawDefs` and of `ProdLawDefs` at formal
  operands, on all assignments (for `reconResLaw`: on all one-hot assignments, enumerated
  directly), for the parameters listed at each test. The laws about the reconstruction are
  evaluated for the one-prime bases `[2]`, `[3]` only; the formulas of `reconShiftLaw` are too
  large even there, and its arithmetic content (`CRT.crtRecon_add`, a theorem) is tested on
  natural numbers instead.
* **Negative controls**: side conditions of the laws that cannot be dropped.

The file takes about 100 s to compile.
-/

set_option linter.hashCommand false

namespace TC0SubExp

namespace ArithImpl

open Formula ArithVar

/-! ### Helpers

Formulas are built once and then evaluated under all assignments: a bit sequence is a function,
and each application builds its formula again (with the number-theoretic tables), so the bits
that are evaluated are first collected in a list. -/

/-- The assignment of the indicator variables `(t, r)` under which the family number `t` is the
indicator family of `f t`. -/
@[blueprint "def:arith-prod-test-indassign"
  (statement := /-- Test helper: the assignment of the variables $(t,r)$ under which the
    formal family $((t,0),(t,1),\dots)$ is the indicator family of $f(t)$. -/)]
def indAssign (f : ℕ → ℕ) : ℕ × ℕ → Bool := fun v => decide (v.2 = f v.1)

/-- A law is true under an assignment that satisfies its hypotheses (and the hypotheses are
satisfied: the test is not vacuous). -/
@[blueprint "def:arith-prod-test-holdsat"
  (statement := /-- Test helper: the Boolean that says that all hypotheses and all conclusions
    of a law are true under a given assignment. -/)]
def holdsAt (L : Law (ℕ × ℕ)) (σ : ℕ × ℕ → Bool) : Bool :=
  L.hyps.all (Sequent.eval σ) && L.concl.all (Sequent.eval σ)

/-- The formal list of the `ℓ` variables `(0, 0), …, (0, ℓ - 1)`. -/
@[blueprint "def:arith-prod-test-vlist"
  (statement := /-- Test helper: the list of the $\ell$ variables $(0,0),\dots,(0,\ell-1)$. -/)]
def vlist (ℓ : ℕ) : List (Formula (ℕ × ℕ)) := (List.range ℓ).map (fseq 0)

/-- The value of a list of bit formulas (least significant first) under an assignment. -/
@[blueprint "def:arith-prod-test-valbits"
  (statement := /-- Test helper: the number $\sum_i2^i\sigma(A_i)$ of a list
    $(A_0,A_1,\dots)$ of formulas. -/)]
def valBits {V : Type} (σ : V → Bool) : List (Formula V) → ℕ
  | [] => 0
  | A :: l => (A.eval σ).toNat + 2 * valBits σ l

/-- The first `n` bits of a bit sequence, as a list (built once). -/
@[blueprint "def:arith-prod-test-bitsof"
  (statement := /-- Test helper: the list $(X_0,\dots,X_{n-1})$ of the first $n$ bits of a bit
    sequence. -/)]
def bitsOf {V : Type} (X : BitSeq V) (n : ℕ) : List (Formula V) := (List.range n).map X

/-! ### I1 for the iterated-multiplication template -/

/-- I1 for `prodTemplate m B` on all assignments (the bits of the template are built once). -/
@[blueprint "def:arith-prod-test-checkprod"
  (statement := /-- Test: for all $2^{m(B+1)}$ assignments of the formal input bits,
    $\mathrm{val}_\sigma(\mathsf{Prod}_{m,B})=\prod_{t<m}\mathrm{val}_\sigma(x_t)$ and
    $\mathsf{Prod}_{m,B}$ is canonical (the magnitude and the sign bit are evaluated
    separately). -/)]
def checkProd (m B : ℕ) : Bool :=
  let mags := (List.finRange (m * B + 1)).map (prodTemplate m B).mag
  let sgn := (prodTemplate m B).sign
  (List.range (2 ^ (m * (B + 1)))).all fun k =>
    let σ := assignOf m B k
    let mv := valBits σ mags
    let sv := sgn.eval σ
    decide ((if sv then -(mv : ℤ) else (mv : ℤ)) =
      ((List.finRange m).map fun t => (input t : Interface (ArithVar m B) B).val σ).prod) &&
      (mv != 0 || !sv)

#guard checkProd 0 1
#guard checkProd 0 2
#guard checkProd 1 1

#guard (prodTemplate 0 1).depth ≤ 34

/-! ### Residues, ranks and the reduction modulo a constant -/

/-- The residue indicators of `W` formal bits, on all assignments. -/
@[blueprint "def:arith-prod-test-checkres"
  (statement := /-- Test: for all assignments of $W$ variables and all $r\le q$, the residue
    indicator $[X]^W_q=r$ is true iff $\mathrm{val}^W_\sigma(X)\bmod q=r$. -/)]
def checkRes (q W : ℕ) : Bool :=
  let Fs := (List.range (q + 1)).map fun r => (r, resIs q (fseq 0) W r)
  (List.range (2 ^ W)).all fun k =>
    let σ := codeAssign W k
    Fs.all fun p => p.2.eval σ == decide (BitSeq.val σ (fseq 0) W % q = p.1)

#guard (List.range 7).all fun q => (List.range 7).all fun W => checkRes (q + 1) W

/-- The rank indicators and the reduction modulo `Q` of `n` formal bits, on all assignments. -/
@[blueprint "def:arith-prod-test-checkumodc"
  (statement := /-- Test: for all assignments of $n$ variables, the rank indicators are true
    exactly at $\lfloor\mathrm{val}^n_\sigma(X)/Q\rfloor$ and the first $n+2$ bits of
    $[X]^n_Q$ have the value $\mathrm{val}^n_\sigma(X)\bmod Q$. -/)]
def checkUmodC (Q n : ℕ) : Bool :=
  let bits := bitsOf (umodC Q n (fseq 0)) (n + 2)
  let ranks := (List.range (2 ^ n / Q + 2)).map fun i => (i, rankIs Q n (fseq 0) i)
  (List.range (2 ^ n)).all fun k =>
    let σ := codeAssign n k
    valBits σ bits == BitSeq.val σ (fseq 0) n % Q &&
      ranks.all fun p => p.2.eval σ == decide (BitSeq.val σ (fseq 0) n / Q = p.1)

#guard (List.range 9).all fun Q => (List.range 6).all fun n => checkUmodC (Q + 1) n

/-! ### The product of residues and the reconstruction, at formal indicator families -/

/-- The residue of the product of `m` formal indicator families modulo `q`, on all tuples of
residues. -/
@[blueprint "def:arith-prod-test-checkprodres"
  (statement := /-- Test: for all tuples $(r_0,\dots,r_{m-1})$ of residues modulo $q$ (the
    formal families being their indicator families) and all $r<q$: $\pi_r$ is true iff
    $r_0\cdots r_{m-1}\bmod q=r$. -/)]
def checkProdRes (q m : ℕ) : Bool :=
  let Fs := (List.range q).map fun r => (r, prodRes q ((List.range m).map fseq) r)
  (List.range (q ^ m)).all fun c =>
    let f := fun t => c / q ^ t % q
    Fs.all fun p =>
      p.2.eval (indAssign f) == decide (((List.range m).map f).prod % q = p.1)

#guard (List.range 4).all fun m => checkProdRes 2 m && checkProdRes 3 m && checkProdRes 5 m
#guard checkProdRes 7 2 && checkProdRes 7 3 && checkProdRes 11 2

/-- The reconstruction over the basis `qs` at formal indicator families, on all residue
vectors. -/
@[blueprint "def:arith-prod-test-checkrecon"
  (statement := /-- Test: for all $x<Q$, under the assignment that makes the formal family
    number $q$ the indicator family of $x\bmod q$, the first $n_{\mathbf q}$ bits of the
    reconstruction have the value $x$. -/)]
def checkRecon (qs : List ℕ) : Bool :=
  let bits := bitsOf (reconSeq qs fseq) (reconBits qs)
  (List.range qs.prod).all fun x => valBits (indAssign fun q => x % q) bits == x

#guard checkRecon [2] && checkRecon [3] && checkRecon [5] && checkRecon [2, 3]

/-- The unsigned product over the basis `qs` of `m` formal bit sequences of `W` bits, on all
assignments: the product modulo `Q`. -/
@[blueprint "def:arith-prod-test-checkprodmagw"
  (statement := /-- Test: for all assignments of the first $W$ bits of $m$ formal bit
    sequences, the first $n_{\mathbf q}$ bits of $\mathrm{PROD}_{\mathbf q,W}$ have the value
    $\prod_t\mathrm{val}^W_\sigma(Z^{(t)})\bmod Q$. -/)]
def checkProdMagW (qs : List ℕ) (W m : ℕ) : Bool :=
  let bits := bitsOf (prodMagW qs W ((List.range m).map fseq)) (reconBits qs)
  (List.range (2 ^ (m * W))).all fun k =>
    let σ := codeAssign W k
    valBits σ bits == (((List.range m).map fseq).map fun Z => BitSeq.val σ Z W).prod % qs.prod

#guard (List.range 4).all fun m => checkProdMagW [2] 1 m

/-! ### Validity of the laws of `ModLawDefs`: residues -/

-- the residue of a known count; exactly one residue
#guard (List.range 4).all fun q => (List.range 6).all fun ℓ => (List.range (q + 1)).all fun r =>
  (List.range (ℓ + 1)).all fun v => checkOn (modIsValLaw (q + 1) r (vlist ℓ) v) 1 ℓ
#guard (List.range 5).all fun ℓ => (List.range (ℓ + 2)).all fun r =>
  (List.range (ℓ + 1)).all fun v => checkOn (modIsValLaw 0 r (vlist ℓ) v) 1 ℓ
#guard (List.range 4).all fun q => (List.range 6).all fun ℓ =>
  checkOn (modOneHotLaw (q + 1) (vlist ℓ)) 1 ℓ

-- the prefix recurrence; false high bits; congruence; constants
#guard (List.range 6).all fun q => (List.range 5).all fun W =>
  checkOn (resStepLaw (q + 1) (fseq 0) W) 1 (W + 1)
#guard (List.range 5).all fun q => (List.range 6).all fun W' =>
  (List.range (W' + 1)).all fun W => checkOn (resHighLaw (q + 1) (fseq 0) W W') 1 W'
#guard (List.range 5).all fun q => (List.range 5).all fun W =>
  checkOn (resCongrLaw (q + 1) (fseq 0) (fseq 1) W) 2 W
#guard (List.range 6).all fun q => (List.range 20).all fun c => (List.range 6).all fun W =>
  checkOn (resOfNatLaw (ℕ × ℕ) (q + 1) c W) 0 0

-- additivity; the residue of a shifted number
#guard (List.range 4).all fun q => (List.range 4).all fun n =>
  checkOn (resAddLaw (q + 1) (fseq 0) (fseq 1) n) 2 n
#guard checkOn (resAddLaw 5 (fseq 0) (fseq 1) 2) 2 2 &&
  checkOn (resAddLaw 7 (fseq 0) (fseq 1) 2) 2 2
#guard (List.range 5).all fun q => (List.range 3).all fun j => (List.range 3).all fun n =>
  checkOn (resShiftLaw (q + 1) (fseq 0) (fseq 1) j n) 2 (j + n)

/-! ### Validity of the laws of `ModLawDefs`: comparison with constants, reduction -/

#guard (List.range 5).all fun n => (List.range (2 ^ n)).all fun c' =>
  (List.range (c' + 1)).all fun c => checkOn (ultConstMonoLaw (fseq 0) c c' n) 1 n
#guard (List.range 5).all fun n => (List.range (2 ^ n)).all fun a =>
  (List.range (2 ^ n - a)).all fun c => checkOn (ultAddConstLaw (fseq 0) a c n) 1 n
#guard (List.range 5).all fun n => (List.range (n + 1)).all fun W =>
  (List.range (2 ^ n)).all fun c =>
    (c < 2 ^ W || checkOn (ultConstLowLaw (fseq 0) W c n) 1 n) &&
      (2 ^ W < c || checkOn (ultConstHighLaw (fseq 0) W c n) 1 n)

#guard (List.range 7).all fun Q => (List.range 5).all fun n =>
  checkOn (rankOneHotLaw (Q + 1) n (fseq 0)) 1 n
#guard (List.range 6).all fun Q => (List.range 5).all fun n =>
  (List.range (2 ^ n / (Q + 1) + 1)).all fun i => checkOn (umodCaseLaw (Q + 1) n (fseq 0) i) 1 n
#guard (List.range 4).all fun n => (List.range (2 ^ n)).all fun Q =>
  checkOn (umodLtLaw (Q + 1) (n + 1) (fseq 0)) 1 (n + 1)
#guard (List.range 5).all fun n => (List.range (2 ^ n - 1)).all fun Q =>
  checkOn (umodIdLaw (Q + 1) n (fseq 0)) 1 n
#guard (List.range 4).all fun n => (List.range 6).all fun Q => (List.range 5).all fun i =>
  2 ^ n ≤ i * (Q + 1) || checkOn (umodAddMulLaw (Q + 1) (n + 1) (fseq 0) i) 1 (n + 1)
#guard (List.range 4).all fun Q => checkOn (umodAddLaw (Q + 1) 2 (fseq 0) (fseq 1)) 2 2 &&
  checkOn (umodAddLaw (Q + 1) 3 (fseq 0) (fseq 1)) 2 3

/-! ### Validity of the laws of `ProdLawDefs` -/

-- the product of residues (arbitrary assignments of the old families)
#guard [2, 3, 5, 7].all fun q => checkOn (prodResNilLaw (ℕ × ℕ) q) 0 0
#guard checkOn (prodResOneHotLaw 2 [fseq 0, fseq 1, fseq 2]) 3 2 &&
  checkOn (prodResOneHotLaw 3 [fseq 0, fseq 1, fseq 2]) 3 3 &&
  checkOn (prodResOneHotLaw 5 [fseq 0, fseq 1]) 2 5 && checkOn (prodResOneHotLaw 7 [fseq 0]) 1 7
#guard checkOn (prodResConsLaw 2 (fseq 0) [fseq 1, fseq 2]) 3 2 &&
  checkOn (prodResConsLaw 3 (fseq 0) [fseq 1, fseq 2]) 3 3 &&
  checkOn (prodResConsLaw 5 (fseq 0) [fseq 1]) 2 5 && checkOn (prodResConsLaw 7 (fseq 0) []) 1 7

-- the reconstruction over the one-prime bases `[2]` and `[3]` (the formulas for two primes
-- are too large): residues of the reconstruction, on all one-hot assignments; a number below
-- `Q` is the reconstruction of its residues, on all assignments
#guard (List.range 2).all fun x => holdsAt (reconResLaw [2] fseq 2) (indAssign fun q => x % q)
#guard (List.range 3).all fun x => holdsAt (reconResLaw [3] fseq 3) (indAssign fun q => x % q)
#guard checkOn (reconUniqueLaw [2] (fseq 0)) 1 (reconBits [2]) &&
  checkOn (reconUniqueLaw [3] (fseq 0)) 1 (reconBits [3]) &&
  holdsAt (reconUniqueLaw [3] (fseq 0)) (codeAssign (reconBits [3]) 2)

-- `reconShiftLaw`: its formulas are too large to be evaluated even for one prime; its content
-- (the reconstruction is additive modulo `Q`, `CRT.crtRecon_add`) on all pairs of numbers
#guard [[2, 3], [2, 3, 5]].all fun qs => (List.range qs.prod).all fun x =>
  (List.range qs.prod).all fun y =>
    CRT.crtRecon qs (fun q => (x % q + y % q) % q) ==
      (CRT.crtRecon qs (fun q => x % q) + CRT.crtRecon qs (fun q => y % q)) % qs.prod

/-! ### Negative controls -/

-- translation by a constant needs "no carry out"
#guard !checkOn ⟨[], (ultAddConstLaw (fseq 0) 1 2 2).concl⟩ 1 2
-- multiples of `Q` change the remainder modulo `2^n` when the sum overflows
#guard !checkOn ⟨[], (umodAddMulLaw 3 3 (fseq 0) 1).concl⟩ 1 3
-- a number that is not below `Q` is not the reconstruction of its residues
#guard !checkOn ⟨[], (reconUniqueLaw [3] (fseq 0)).concl⟩ 1 (reconBits [3])
-- the recurrence of the residues needs a prime modulus (zero divisors) and a one-hot family
#guard !checkOn (prodResConsLaw 4 (fseq 0) [fseq 1]) 2 4
#guard !checkOn ⟨[], (prodResConsLaw 3 (fseq 0) [fseq 1]).concl⟩ 2 3

end ArithImpl

end TC0SubExp
