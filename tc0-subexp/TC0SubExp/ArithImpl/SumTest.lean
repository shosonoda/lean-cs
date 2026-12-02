import TC0SubExp.ArithImpl.SumLawDefs
import TC0SubExp.ArithImpl.AddTest

/-!
# Exhaustive tests of the iterated-addition family

Test module (no theorem): the definitions of `TC0SubExp.ArithImpl.TallyDefs`,
`TC0SubExp.ArithImpl.SumDefs` and the laws of `TC0SubExp.ArithImpl.SumLawDefs` are evaluated
on **all** assignments for small parameters, with `#guard` (the file fails to compile if a
test fails). The helpers `assignOf`, `codeAssign`, `checkOn`, `isCanB` are those of
`TC0SubExp.ArithImpl.AddTest`.

* **I1**: for `(m, B)` in `(0,1), (0,2), (1,1), (1,2), (1,3), (2,1), (2,2), (3,1)` and all
  `2^(m(B+1))` assignments of the formal input bits (both signs, including the non-canonical
  negative zeros), the value of `sumTemplate m B` is the sum of the values of the inputs and
  `sumTemplate m B` is canonical.
* The tally against `List.countP`, the unsigned iterated sum against the arithmetic of natural
  numbers: for distinct formal sequences (`checkUsumB`) and for `m` copies of one formal
  sequence (`checkUsumRep`: all `m ≤ 2^b` at little cost).
* Depth and size of `sumTemplate m B` for small `m`, `B`, against the proved bounds.
* **Validity of the specification**: every law of `SumLawDefs` at formal operands is true
  under all assignments, for the parameters listed at each test; the three laws of the
  package at the smallest parameters.
* **Negative controls**: the side conditions of the laws (capacity `m ≤ 2^b`, `ξ < 2^b`, the
  hypotheses of the laws) cannot be dropped, and the exact width `B + ⌈log₂ (m+1)⌉` of the
  magnitude bound cannot be lowered.
-/

set_option linter.hashCommand false

namespace TC0SubExp

namespace ArithImpl

open Formula ArithVar

/-! ### Formal operands -/

/-- The formal list of length `ℓ`: the first `ℓ` bits of the formal sequence `0`. -/
@[blueprint "def:arith-sum-test-flist"
  (statement := /-- Test helper: the list of the variables $(0,0),\dots,(0,\ell-1)$. -/)]
def flist (ℓ : ℕ) : List (Formula (ℕ × ℕ)) := (List.range ℓ).map (fseq 0)

/-- The formal bit sequences number `1, …, m`. -/
@[blueprint "def:arith-sum-test-fseqs"
  (statement := /-- Test helper: the list of the formal bit sequences number $1,\dots,m$. -/)]
def fseqs (m : ℕ) : List (BitSeq (ℕ × ℕ)) := (List.range m).map fun t => fseq (t + 1)

/-- A law over the formal input bits of `m` inputs of width `B` is true under all
assignments. -/
@[blueprint "def:arith-sum-test-checkarith"
  (statement := /-- Test helper: the Boolean that says that a law over the formal input bits
    of $m$ inputs of width $B$ is valid (all $2^{m(B+1)}$ assignments are enumerated). -/)]
def checkArith {m B : ℕ} (L : Law (ArithVar m B)) : Bool :=
  (List.range (2 ^ (m * (B + 1)))).all fun k =>
    !(L.hyps.all (Sequent.eval (assignOf m B k))) || L.concl.all (Sequent.eval (assignOf m B k))

/-! ### I1 for the iterated-addition template, all assignments -/

/-- I1 for `sumTemplate m B` on all assignments. -/
@[blueprint "def:arith-sum-test-checksum"
  (statement := /-- Test: for all $2^{m(B+1)}$ assignments of the formal input bits,
    $\mathrm{val}_\sigma(\mathsf{Sum}_{m,B})=\sum_{t<m}\mathrm{val}_\sigma(x_t)$ and
    $\mathsf{Sum}_{m,B}$ is canonical. -/)]
def checkSum (m B : ℕ) : Bool :=
  (List.range (2 ^ (m * (B + 1)))).all fun k =>
    decide ((sumTemplate m B).val (assignOf m B k) =
      ((List.finRange m).map fun t =>
        (input t : Interface (ArithVar m B) B).val (assignOf m B k)).sum) &&
      isCanB (assignOf m B k) (sumTemplate m B)

#guard checkSum 0 1
#guard checkSum 0 2
#guard checkSum 1 1
#guard checkSum 1 2
#guard checkSum 1 3
#guard checkSum 2 1
#guard checkSum 2 2
#guard checkSum 3 1

/-! ### The tally and the unsigned iterated sum against natural number arithmetic -/

/-- The tally of a formal list of length `ℓ`, on all assignments. -/
@[blueprint "def:arith-sum-test-checktally"
  (statement := /-- Test: for all assignments of $\ell$ variables, the first $n$ bits of the
    tally of the list of the variables have the value $c\bmod2^n$, $c$ the number of true
    variables. -/)]
def checkTally (ℓ n : ℕ) : Bool :=
  (List.range (2 ^ ℓ)).all fun k =>
    let σ := codeAssign ℓ k
    BitSeq.val σ (tally (flist ℓ)) n == (flist ℓ).countP (Formula.eval σ) % 2 ^ n

#guard (List.range 9).all fun ℓ => (List.range 6).all fun n => checkTally ℓ n

/-- The unsigned iterated sum of `m` distinct formal sequences, on all assignments of their
first `n + b` bits. -/
@[blueprint "def:arith-sum-test-checkusumb"
  (statement := /-- Test: for all assignments of the first $n+b$ bits of $m$ formal bit
    sequences, the first $n$ bits of $\mathrm{usum}_b$ have the value
    $\sum_t\mathrm{val}^n_\sigma(X^{(t)})\bmod2^n$. -/)]
def checkUsumB (b m n : ℕ) : Bool :=
  (List.range (2 ^ (m * (n + b)))).all fun k =>
    let σ := codeAssign (n + b) k
    BitSeq.val σ (usumB b ((List.range m).map fseq)) n ==
      (((List.range m).map fseq).map fun X => BitSeq.val σ X n).sum % 2 ^ n

#guard checkUsumB 1 0 3 && checkUsumB 1 1 3 && checkUsumB 1 2 3
#guard checkUsumB 2 1 4 && checkUsumB 2 2 3 && checkUsumB 2 3 2
#guard checkUsumB 3 2 2

/-- The unsigned iterated sum of `m` copies of one formal sequence, on all assignments of its
first `n + b` bits. -/
@[blueprint "def:arith-sum-test-checkusumrep"
  (statement := /-- Test: for all assignments of the first $n+b$ bits of one formal bit
    sequence $X$, the first $n$ bits of $\mathrm{usum}_b(X,\dots,X)$ ($m$ copies) have the
    value $m\cdot\mathrm{val}^n_\sigma(X)\bmod2^n$. -/)]
def checkUsumRep (b m n : ℕ) : Bool :=
  (List.range (2 ^ (n + b))).all fun k =>
    let σ := codeAssign (n + b) k
    BitSeq.val σ (usumB b (List.replicate m (fseq 0))) n ==
      (m * BitSeq.val σ (fseq 0) n) % 2 ^ n

-- all `m ≤ 2^b + 1` (the windows still hold `2^b + 1` numbers): `b = 1` (`n ≤ 5`), `b = 2`
-- (`n ≤ 4`), and `b = 3` with `m = 7, 8, 9` (`n = 3`)
#guard (List.range 4).all fun m => (List.range 6).all fun n => checkUsumRep 1 m n
#guard (List.range 6).all fun m => (List.range 5).all fun n => checkUsumRep 2 m n
#guard [7, 8, 9].all fun m => checkUsumRep 3 m 3
-- the block length of the template: `usum` of `m ≤ 6` numbers, `n ≤ 3`
#guard (List.range 7).all fun m => (List.range 4).all fun n => checkUsumRep (sumBlock m) m n
#guard (List.range 10).map sumBlock = [1, 1, 1, 2, 2, 3, 3, 3, 3, 4]

/-! ### Depth and size of the iterated-addition template -/

#guard [(0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1)].map
    (fun p : ℕ × ℕ => ((sumTemplate p.1 p.2).depth, (sumTemplate p.1 p.2).size)) =
  [(11, 301), (19, 4603), (22, 38239), (23, 130411), (22, 307867), (23, 1029223), (23, 1772011)]
-- the proved bounds
#guard [(0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1)].all fun p : ℕ × ℕ =>
  (sumTemplate p.1 p.2).depth ≤ 23 &&
    (sumTemplate p.1 p.2).size ≤ 15150 * (p.1 + 1) ^ 4 * (p.1 + p.2 + 1) ^ 5

/-! ### Validity of the laws of the counting layer -/

-- some count is exact, `ℓ ≤ 6`
#guard (List.range 7).all fun ℓ => checkOn (exactCoverLaw (flist ℓ)) 1 ℓ
-- the tally of a known count, `ℓ ≤ 5`, `v ≤ ℓ + 2`, `n ≤ 4`
#guard (List.range 6).all fun ℓ => (List.range (ℓ + 3)).all fun v => (List.range 5).all fun n =>
  checkOn (tallyValLaw (flist ℓ) v n) 1 ℓ
-- counting a weighted block of known value, `b ≤ 2`, `a ≤ 1`, `ξ < 2^b`, `ℓ ≤ 3`, `v ≤ ℓ`
#guard (List.range 3).all fun b => (List.range 2).all fun a => (List.range (2 ^ b)).all fun ξ =>
  (List.range 4).all fun ℓ => (List.range (ℓ + 1)).all fun v =>
    checkOn (wblockCountLaw (fseq 1) a b ξ (flist ℓ) v) 2 (max ℓ (a + b))
-- tallies add: `b = 1` (`ℓ + 2 ≤ 4`) and `b = 2` (`ℓ ≤ 5`), offsets `a ≤ 1`
#guard (List.range 3).all fun ℓ => (List.range 2).all fun a =>
  checkOn (tallyAddLaw (flist ℓ) (fseq 1) a 1) 2 (max ℓ (a + 1))
#guard (List.range 6).all fun ℓ => (List.range 2).all fun a =>
  checkOn (tallyAddLaw (flist ℓ) (fseq 1) a 2) 2 (max ℓ (a + 2))
-- addition of constants, `a, c ≤ 8`, `n ≤ 4` (closed formulas)
#guard (List.range 9).all fun a => (List.range 9).all fun c => (List.range 5).all fun n =>
  checkOn (ofNatAddLaw (ℕ × ℕ) a c n) 0 0

/-! ### Validity of the laws on windows -/

-- addition splits at a position without carry, `a, w ≤ 3`
#guard (List.range 4).all fun a => (List.range 4).all fun w =>
  checkOn (uaddSplitLaw (fseq 0) (fseq 1) a w) 2 (a + w)
-- a number is the sum of its masks, `b ≤ 3`, `n ≤ 7`
#guard (List.range 4).all fun b => (List.range 8).all fun n =>
  checkOn (maskSplitLaw (fseq 0) b n) 1 n
-- one more number, window by window: `b = 1` (`m + 1 ≤ 2`, `n ≤ 4`), `b = 2` (`m + 1 ≤ 2`,
-- `n ≤ 3`; `m + 1 = 3`, `n = 2`), both parities
#guard (List.range 2).all fun par => (List.range 2).all fun m => (List.range 5).all fun n =>
  checkOn (winCatConsLaw 1 par (fseq 0) (fseqs m) n) (m + 1) (n + 1)
#guard (List.range 2).all fun par => (List.range 2).all fun m => (List.range 4).all fun n =>
  checkOn (winCatConsLaw 2 par (fseq 0) (fseqs m) n) (m + 1) (n + 2)
#guard (List.range 2).all fun par => checkOn (winCatConsLaw 2 par (fseq 0) (fseqs 2) 2) 3 4
-- with three copies of one sequence (the capacity `m + 1 = 2^b` at `b = 2`), `n = 2, 3`
#guard (List.range 2).all fun par => [2, 3].all fun n =>
  checkOn (winCatConsLaw 2 par (fseq 0) (List.replicate 3 (fseq 1)) n) 2 (n + 2)

/-! ### Validity of the laws of the unsigned iterated sum -/

-- the empty sum, `b ≤ 3`, `n ≤ 5` (closed formulas)
#guard (List.range 4).all fun b => (List.range 6).all fun n =>
  checkOn (usumNilLaw (ℕ × ℕ) b n) 0 0
-- the unsigned recurrence: `b = 1` (`m + 1 ≤ 2`, `n ≤ 4`), `b = 2` (`m + 1 ≤ 2`, `n ≤ 3`)
#guard (List.range 2).all fun m => (List.range 5).all fun n =>
  checkOn (usumConsLaw 1 (fseq 0) (fseqs m) n) (m + 1) (n + 1)
#guard (List.range 2).all fun m => (List.range 4).all fun n =>
  checkOn (usumConsLaw 2 (fseq 0) (fseqs m) n) (m + 1) (n + 2)
-- with copies of one sequence, at the capacity `m + 1 = 2^b`: `b = 2` (`n = 2`), `b = 3`
-- (`n = 1`)
#guard checkOn (usumConsLaw 2 (fseq 0) (List.replicate 3 (fseq 1)) 2) 2 4
#guard checkOn (usumConsLaw 3 (fseq 0) (List.replicate 7 (fseq 1)) 1) 2 4
-- independence of the block length: `(b, b') = (1, 2)` (`m ≤ 2`, `n ≤ 2`) and, with `m = 2, 4`
-- copies of one sequence, `(2, 3)`, `(3, 2)`, `(3, 4)` (`n = 2`)
#guard (List.range 3).all fun m => (List.range 3).all fun n =>
  checkOn (usumBlockLaw 1 2 (fseqs m) n) (m + 1) (n + 2)
#guard [2, 4].all fun m =>
  checkOn (usumBlockLaw 2 3 (List.replicate m (fseq 0)) 2) 1 5 &&
    checkOn (usumBlockLaw 3 2 (List.replicate m (fseq 0)) 2) 1 5 &&
    checkOn (usumBlockLaw 3 4 (List.replicate m (fseq 0)) 2) 1 6
-- complement, `B ≤ 4`, `n ≤ 5`
#guard (List.range 5).all fun B => (List.range 6).all fun n =>
  checkOn (uaddComplLaw (fseq 0) B n) 1 n
-- a summand of a small sum is small, `n ≤ 4`, `W ≤ n + 1`
#guard (List.range 5).all fun n => (List.range (n + 2)).all fun W =>
  checkOn (uaddHighCancelLaw (fseq 0) (fseq 1) (fseq 2) W n) 3 n
-- the magnitude bound: two distinct numbers (`b = 1`, `B ≤ 1`, `n ≤ B + 3`), and `m` copies
-- of one number (`b = 2`; the triples are `(m, B, n)`)
#guard (List.range 2).all fun B => (List.range (B + 4)).all fun n =>
  checkOn (usumHighLaw 1 [fseq 0, fseq 1] B n) 2 (n + 1)
#guard [(1, 1, 4), (2, 1, 4), (3, 1, 5), (3, 2, 6), (4, 1, 5), (4, 2, 6)].all
  fun p : ℕ × ℕ × ℕ =>
    checkOn (usumHighLaw 2 (List.replicate p.1 (fseq 0)) p.2.1 p.2.2) 1 (p.2.2 + 2)

/-! ### Validity of the laws of the signed layer -/

-- the iterated sum represents its difference pair: `(m, B) = (0, 1), (1, 1), (1, 2)` with
-- the horizons `n ≤ W + 2`, and `(m, B) = (2, 1)` (`W = 3`) with `n = 4`
#guard [(0, 1), (1, 1), (1, 2)].all fun p : ℕ × ℕ =>
  (List.range (p.2 + Nat.clog 2 (p.1 + 1) + 3)).all fun n =>
    checkOn (sumRepLaw (fun t : Fin p.1 => fint t.val p.2) n) p.1 (p.2 + 1)
#guard checkOn (sumRepLaw (fun t : Fin 2 => fint t.val 1) 4) 2 2
-- the three laws of the package at the smallest parameters
#guard [(0, 1), (1, 1), (1, 2), (2, 1)].all fun p : ℕ × ℕ =>
  checkArith ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw p.1 p.2)
#guard checkArith
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw 1 1 2 (by decide)) &&
  checkArith
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw 2 1 2 (by decide)) &&
  checkArith
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw 0 1 3 (by decide))
#guard checkArith ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw 0 1)

/-! ### Negative controls

The checker rejects the laws without their side conditions or hypotheses. -/

-- the capacity of a window: four copies of a number at block length `1` (`4 > 2^1 + 1`)
#guard !checkUsumRep 1 4 3
#guard !checkOn (usumConsLaw 1 (fseq 0) (List.replicate 3 (fseq 0)) 3) 1 4
-- tallies add: without `ℓ + 2^b ≤ 2^(2b)` the sum has a carry out
#guard !checkOn (tallyAddLaw (flist 3) (fseq 1) 0 1) 2 3
-- counting a weighted block: `ξ < 2^b` is necessary
#guard !checkOn (wblockCountLaw (fseq 1) 0 1 2 (flist 1) 0) 2 1
-- addition does not split at a position with a carry
#guard !checkOn ⟨[], (uaddSplitLaw (fseq 0) (fseq 1) 1 1).concl⟩ 2 2
-- a summand of a small sum: the hypothesis on the top bit excludes the wrap-around
#guard !checkOn ⟨BitSeq.eqSeqs (uadd (fseq 0) (fseq 1)) (fseq 2) 3 ++
  BitSeq.zeroSeqs (fseq 1) 1 3 ++ BitSeq.zeroSeqs (fseq 2) 1 3, BitSeq.zeroSeqs (fseq 0) 1 3⟩ 3 3
-- the magnitude bound needs its hypotheses, and the exact width cannot be lowered: the sum of
-- three numbers below `2^2` has four bits (`B + ⌈log₂ 4⌉ = 4`)
#guard !checkOn ⟨[], (usumHighLaw 2 (List.replicate 3 (fseq 0)) 2 5).concl⟩ 1 7
#guard !checkOn ⟨(usumHighLaw 2 (List.replicate 3 (fseq 0)) 2 5).hyps,
  BitSeq.zeroSeqs (usumB 2 (List.replicate 3 (fseq 0))) 3 5⟩ 1 7

end ArithImpl

end TC0SubExp
