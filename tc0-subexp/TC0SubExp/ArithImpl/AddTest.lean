import TC0SubExp.ArithImpl.AddLawDefs

/-!
# Exhaustive tests of the addition family

Test module (no theorem): the definitions of `TC0SubExp.ArithImpl.AddDefs` and the laws of
`TC0SubExp.ArithImpl.AddLawDefs` are evaluated on **all** assignments for small parameters,
with `#guard` (the file fails to compile if a test fails).

* **I1**: for the widths `B = 0, …, 4` and all `2^(2(B+1))` assignments of the formal input
  bits (both signs, including the non-canonical negative zeros), the value of `addTemplate B`
  is the sum of the values of the two inputs and `addTemplate B` is canonical.
* The unsigned operations against the arithmetic of natural numbers (`checkUnsigned`).
* Depth and size of `addTemplate B` for `B ≤ 4`.
* **Validity of the specification**: every law of `AddLawDefs` at formal operands
  (`fseq t`: the bit sequence of the variables `(t, 0), (t, 1), …`; `fint t B`: the interface
  with sign `(t, 0)` and magnitude bits `(t, 1), …, (t, B)`) is true under all assignments,
  for the parameters listed at each test. Since every law at arbitrary operands is a
  substitution instance of the law at formal operands, this tests the statements themselves.
* **Negative controls**: the hypotheses that distinguish exact arithmetic from arithmetic
  modulo `2^n` cannot be dropped (the checker rejects the laws without them).
-/

set_option linter.hashCommand false

namespace TC0SubExp

namespace ArithImpl

open Formula ArithVar

/-! ### Assignments by codes -/

/-- The assignment of the formal input bits with code `k`. -/
@[blueprint "def:arith-add-test-assignof"
  (statement := /-- Test helper: the assignment of the $m(B+1)$ formal input bits whose values
    are the binary digits of the code $k$. -/)]
def assignOf (m B : ℕ) (k : ℕ) : ArithVar m B → Bool
  | ArithVar.sign t => k.testBit (t.val * (B + 1))
  | ArithVar.bit t i => k.testBit (t.val * (B + 1) + 1 + i.val)

/-- The assignment of the variables `(t, i)`, `i < s`, with code `k`. -/
@[blueprint "def:arith-add-test-codeassign"
  (statement := /-- Test helper: the assignment of the variables $(t,i)$, $i<s$, whose values
    are the binary digits of the code $k$ (stride $s$). -/)]
def codeAssign (s k : ℕ) : ℕ × ℕ → Bool := fun v => k.testBit (v.1 * s + v.2)

/-- A law over the variables `(t, i)`, `t < k`, `i < s`, is true under all assignments. -/
@[blueprint "def:arith-add-test-checkon"
  (statement := /-- Test helper: the Boolean that says that a law over the variables $(t,i)$,
    $t<k$, $i<s$, is valid (all $2^{ks}$ assignments are enumerated). -/)]
def checkOn (L : Law (ℕ × ℕ)) (k s : ℕ) : Bool :=
  (List.range (2 ^ (k * s))).all fun c =>
    !(L.hyps.all (Sequent.eval (codeAssign s c))) || L.concl.all (Sequent.eval (codeAssign s c))

/-- Canonicality as a Boolean. -/
@[blueprint "def:arith-add-test-iscanb"
  (statement := /-- Test helper: canonicality of an interface under an assignment, as a
    Boolean. -/)]
def isCanB {V : Type} {B : ℕ} (σ : V → Bool) (x : Interface V B) : Bool :=
  !((List.finRange B).all fun i => !(x.mag i).eval σ) || !x.sign.eval σ

/-! ### I1 for the addition template, all assignments -/

/-- I1 for `addTemplate B` on all assignments. -/
@[blueprint "def:arith-add-test-checkadd"
  (statement := /-- Test: for all $2^{2(B+1)}$ assignments of the formal input bits,
    $\mathrm{val}_\sigma(\mathsf{Add}_B)=\mathrm{val}_\sigma(x)+\mathrm{val}_\sigma(y)$ and
    $\mathsf{Add}_B$ is canonical. -/)]
def checkAdd (B : ℕ) : Bool :=
  (List.range (2 ^ (2 * (B + 1)))).all fun k =>
    decide ((addTemplate B).val (assignOf 2 B k) =
      (input 0).val (assignOf 2 B k) + (input 1).val (assignOf 2 B k)) &&
      isCanB (assignOf 2 B k) (addTemplate B)

#guard checkAdd 0
#guard checkAdd 1
#guard checkAdd 2
#guard checkAdd 3
#guard checkAdd 4

/-! ### The unsigned operations against natural number arithmetic -/

/-- The unsigned operations on two formal sequences, on all assignments of `2n` bits. -/
@[blueprint "def:arith-add-test-checkunsigned"
  (statement := /-- Test: for all assignments of the first $n$ bits of two formal bit
    sequences $X,Y$ with values $a,b$: the first $n$ bits of $X+Y$ and $X-Y$ have the values
    $(a+b)\bmod2^n$ and $(a-b)\bmod2^n$, the carry $C_n$ is $[a+b\ge2^n]$, and the formulas
    $X<_nY$, $X\le_nY$, $X=_nY$ have the truth values of $a<b$, $a\le b$, $a=b$. -/)]
def checkUnsigned (n : ℕ) : Bool :=
  (List.range (2 ^ (2 * n))).all fun k =>
    let σ := codeAssign n k
    let a := BitSeq.val σ (fseq 0) n
    let b := BitSeq.val σ (fseq 1) n
    BitSeq.val σ (uadd (fseq 0) (fseq 1)) n == (a + b) % 2 ^ n &&
    (carry (fseq 0) (fseq 1) n).eval σ == decide (2 ^ n ≤ a + b) &&
    BitSeq.val σ (usub (fseq 0) (fseq 1)) n == (a + 2 ^ n - b) % 2 ^ n &&
    (ult (fseq 0) (fseq 1) n).eval σ == decide (a < b) &&
    (ule (fseq 0) (fseq 1) n).eval σ == decide (a ≤ b) &&
    (ueq (fseq 0) (fseq 1) n).eval σ == decide (a = b)

#guard (List.range 6).all checkUnsigned

/-! ### Depth and size of the addition template -/

#guard (List.range 5).map (fun B => ((addTemplate B).depth, (addTemplate B).size)) =
  [(12, 571), (15, 2839), (18, 10669), (19, 32581), (19, 84055)]

/-! ### Validity of the laws of the unsigned layer

Each line enumerates all assignments of the formal operands for the listed parameters. -/

-- the carry recurrence at the positions `i ≤ 5` (two sequences of `i + 1` bits)
#guard (List.range 6).all fun i => checkOn (carryRecLaw (fseq 0) (fseq 1) i) 2 (i + 1)
-- the borrow recurrence is the carry recurrence of `bnot X`, `Y`
#guard (List.range 6).all fun i => checkOn (carryRecLaw (bnot (fseq 0)) (fseq 1) i) 2 (i + 1)
-- commutativity, `n ≤ 5`
#guard (List.range 6).all fun n => checkOn (uaddCommLaw (fseq 0) (fseq 1) n) 2 n
-- associativity, `n ≤ 4`
#guard (List.range 5).all fun n => checkOn (uaddAssocLaw (fseq 0) (fseq 1) (fseq 2) n) 3 n
-- congruence, `n ≤ 3`
#guard (List.range 4).all fun n =>
  checkOn (uaddCongrLaw (fseq 0) (fseq 1) (fseq 2) (fseq 3) n) 4 n
-- zero, `n ≤ 5`
#guard (List.range 6).all fun n => checkOn (uaddZeroLaw (fseq 0) (fseq 1) n) 2 n
-- cancellation, `n ≤ 4`
#guard (List.range 5).all fun n => checkOn (uaddCancelLaw (fseq 0) (fseq 1) (fseq 2) n) 3 n
-- interchange, `n ≤ 3`
#guard (List.range 4).all fun n =>
  checkOn (uaddInterchangeLaw (fseq 0) (fseq 1) (fseq 2) (fseq 3) n) 4 n
-- subtraction and addition, `n ≤ 5`
#guard (List.range 6).all fun n => checkOn (usubAddLaw (fseq 0) (fseq 1) n) 2 n
-- asymmetry, nonzero difference, nothing below zero, `n ≤ 5`
#guard (List.range 6).all fun n => checkOn (ultAsymmLaw (fseq 0) (fseq 1) n) 2 n
#guard (List.range 6).all fun n => checkOn (ultNonzeroLaw (fseq 0) (fseq 1) n) 2 n
#guard (List.range 6).all fun n => checkOn (ultZeroLaw (fseq 0) (fseq 1) n) 2 n
-- a zero sum, `n ≤ 4` (two sequences of `n + 1` bits)
#guard (List.range 5).all fun n => checkOn (uaddEqZeroLaw (fseq 0) (fseq 1) n) 2 (n + 1)
-- high bits of a sum, `W ≤ n ≤ 5`
#guard (List.range 6).all fun n => (List.range (n + 1)).all fun W =>
  checkOn (uaddHighLaw (fseq 0) (fseq 1) W n) 2 (n + 1)

/-! ### Validity of the laws of the signed layer -/

-- the parts of an interface, `B ≤ 3`, `n ≤ B + 2`
#guard (List.range 4).all fun B => (List.range (B + 3)).all fun n =>
  checkOn (partsHighLaw (fint 0 B) n) 1 (B + 1) && checkOn (partsNonnegLaw (fint 0 B) n) 1 (B + 1)
    && checkOn (partsNegLaw (fint 0 B) n) 1 (B + 1)
-- the normal form represents the difference, `W ≤ 3`, `n ≤ W + 2`
#guard (List.range 4).all fun W => (List.range (W + 3)).all fun n =>
  checkOn (normRepLaw (fseq 0) (fseq 1) W n) 2 (max W n)
-- the normal form is canonical, `W ≤ 5`
#guard (List.range 6).all fun W => checkOn (normCanLaw (fseq 0) (fseq 1) W) 2 W
-- transitivity of the equivalence of pairs, `n ≤ 2` (six sequences)
#guard (List.range 3).all fun n =>
  checkOn (pairTransLaw (fseq 0) (fseq 1) (fseq 2) (fseq 3) (fseq 4) (fseq 5) n) 6 n
-- addition of equivalent pairs, `n ≤ 2` (eight sequences)
#guard (List.range 3).all fun n =>
  checkOn (pairAddLaw (fseq 0) (fseq 1) (fseq 2) (fseq 3) (fseq 4) (fseq 5) (fseq 6) (fseq 7) n)
    8 n
-- uniqueness of canonical codes, widths `B, B' ≤ 3`
#guard (List.range 4).all fun B => (List.range 4).all fun B' =>
  checkOn (signedUniqueLaw (fint 0 B) (fint 1 B')) 2 (max B B' + 1)
-- equal differences have equal canonical codes, widths `B, B' ≤ 1` (two interfaces and four
-- sequences of `max B B' + 1` bits)
#guard (List.range 2).all fun B => (List.range 2).all fun B' =>
  checkOn (repUniqueLaw (fint 0 B) (fint 1 B') (fseq 2) (fseq 3) (fseq 4) (fseq 5)) 6
    (max B B' + 1)

/-! ### Negative controls

The checker rejects invalid laws, and the following hypotheses are necessary. -/

-- a false sequent is rejected
#guard !checkOn ⟨[], [[fseq 0 0] ⟹ []]⟩ 1 1
-- a zero sum modulo `2^(n+1)` does not force `X = 0` without `X, Y < 2^n`
#guard !checkOn ⟨BitSeq.zeroSeqs (uadd (fseq 0) (fseq 1)) 0 3, BitSeq.zeroSeqs (fseq 0) 0 2⟩ 2 3
-- the normal form at width `W` does not represent `(P, N)` modulo `2^(W+1)` without
-- `P, N < 2^W`
#guard !checkOn ⟨[], (normRepLaw (fseq 0) (fseq 1) 2 3).concl⟩ 2 3
-- uniqueness of codes fails without canonicality, and modulo `2^(max B B')`
#guard !checkOn ⟨BitSeq.eqSeqs (uadd (posPart (fint 0 2)) (negPart (fint 1 2)))
  (uadd (negPart (fint 0 2)) (posPart (fint 1 2))) 3, fint 0 2 ≐ fint 1 2⟩ 2 3
#guard !checkOn ⟨[(fint 0 2).canSeq, (fint 1 2).canSeq] ++
  BitSeq.eqSeqs (uadd (posPart (fint 0 2)) (negPart (fint 1 2)))
    (uadd (negPart (fint 0 2)) (posPart (fint 1 2))) 2, fint 0 2 ≐ fint 1 2⟩ 2 3
-- cancellation is not valid for the carry-free "sum" `X ⊕ Y ⊕ C` with a wrong carry
#guard !checkOn ⟨[], BitSeq.eqSeqs (uadd (fseq 0) (fseq 1)) (usub (fseq 0) (fseq 1)) 2⟩ 2 2

end ArithImpl

end TC0SubExp
