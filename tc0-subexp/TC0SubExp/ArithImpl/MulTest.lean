import TC0SubExp.ArithImpl.MulLawDefs
import TC0SubExp.ArithImpl.SumTest

/-!
# Exhaustive tests of the multiplication family

Test module (no theorem): the definitions of `TC0SubExp.ArithImpl.MulDefs` and the laws of
`TC0SubExp.ArithImpl.MulLawDefs` are evaluated on **all** assignments for small parameters,
with `#guard` (the file fails to compile if a test fails). The helpers `assignOf`,
`codeAssign`, `checkOn`, `isCanB` are those of `TC0SubExp.ArithImpl.AddTest`, and `checkArith`,
`fseqs` those of `TC0SubExp.ArithImpl.SumTest`.

* **I1**: for `B = 0, 1, 2, 3` and all `2^(2(B+1))` assignments of the formal input bits (both
  signs, including the non-canonical negative zeros), the value of `mulTemplate B` is the
  product of the values of the inputs and `mulTemplate B` is canonical; for `B = 4` the same on
  every 31st assignment (34 of 1024; all of them were checked once, in 121 s).
* The unsigned product `umulB` against the arithmetic of natural numbers, for formal operands
  (`checkUmulB`: the first operand has `B` bits, the second one is read up to `n + b`).
* Depth and size of `mulTemplate B` for `B ≤ 5`, against the proved bounds.
* **Validity of the specification**: every law of `MulLawDefs` at formal operands is true
  under all assignments, for the parameters listed at each test. Laws with nested sums or
  products are tested at *formal numbers* `fnum t w` (the first `w` bits of the formal sequence
  `t`, `⊥` above): all `w`-bit numbers are enumerated and the formulas stay small.
* The laws of the package at the smallest parameters (all of them are proved valid for all
  `B ≥ 1` in `TC0SubExp.ArithImpl.MulLaws`, from I1). Distributivity is not evaluated: at
  `B = 1` its two sides have about `10^7` nodes.
* **Negative controls**: the side conditions of the laws (equal lengths, the capacity
  `m ≤ 2^b`, the horizons of the two laws on zero products and zero sums, the hypotheses on the
  high bits, the hypothesis of the laws on the parts) cannot be dropped, and the exact width
  `B + B'` of the product cannot be lowered.

Compile time: about 140 s (of which about 20 s for the imports).
-/

set_option linter.hashCommand false

namespace TC0SubExp

namespace ArithImpl

open Formula ArithVar

/-! ### Formal numbers -/

/-- The formal number `t` of width `w`: the first `w` bits of the formal sequence `t`, and `⊥`
above. -/
@[blueprint "def:arith-mul-test-fnum"
  (statement := /-- Test helper: the bit sequence $((t,0),\dots,(t,w-1),\bot,\bot,\dots)$, a
    formal number below $2^w$. -/)]
def fnum (t w : ℕ) : BitSeq (ℕ × ℕ) := BitSeq.take w (fseq t)

/-! ### I1 for the multiplication template -/

/-- I1 for `mulTemplate B` on the assignments with the codes `0, step, 2 step, …`. -/
@[blueprint "def:arith-mul-test-checkmul"
  (statement := /-- Test: for the assignments of the formal input bits with the codes
    $0,s,2s,\dots<2^{2(B+1)}$ (all assignments for $s=1$),
    $\mathrm{val}_\sigma(\mathsf{Mul}_B)=\mathrm{val}_\sigma(x)\cdot\mathrm{val}_\sigma(y)$ and
    $\mathsf{Mul}_B$ is canonical. -/)]
def checkMul (B step : ℕ) : Bool :=
  (List.range ((2 ^ (2 * (B + 1)) + step - 1) / step)).all fun j =>
    let k := j * step
    decide ((mulTemplate B).val (assignOf 2 B k) =
      (input 0 : Interface (ArithVar 2 B) B).val (assignOf 2 B k) *
        (input 1 : Interface (ArithVar 2 B) B).val (assignOf 2 B k)) &&
      isCanB (assignOf 2 B k) (mulTemplate B)

#guard checkMul 0 1
#guard checkMul 1 1
#guard checkMul 2 1
#guard checkMul 3 1
-- `B = 4`: every 31st assignment
#guard checkMul 4 31

/-! ### The unsigned product against natural number arithmetic -/

/-- The unsigned product of two formal sequences on all assignments of the first `s` bits. -/
@[blueprint "def:arith-mul-test-checkumulb"
  (statement := /-- Test: for all assignments of the first $s$ bits of two formal bit
    sequences $X,Y$, the first $n$ bits of $\mathrm{umul}_{b,B}(X,Y)$ have the value
    $\mathrm{val}^B_\sigma(X)\cdot\mathrm{val}^n_\sigma(Y)\bmod2^n$ ($s\ge B$, $s\ge n+b$). -/)]
def checkUmulB (b B n s : ℕ) : Bool :=
  (List.range (2 ^ (2 * s))).all fun k =>
    let σ := codeAssign s k
    BitSeq.val σ (umulB b B (fseq 0) (fseq 1)) n ==
      (BitSeq.val σ (fseq 0) B * BitSeq.val σ (fseq 1) n) % 2 ^ n

-- `B ≤ 2` with `b = 1` (`n ≤ 4`), `B = 3, 4` with `b = 2` (`n ≤ 3`), no partial product
#guard (List.range 3).all fun B => (List.range 5).all fun n => checkUmulB 1 B n (n + 1)
#guard [3, 4].all fun B => (List.range 4).all fun n => checkUmulB 2 B n (max B (n + 2))
-- the block length of the template, and the exact products of two `B`-bit numbers: all of
-- them for `B ≤ 3`, and for `B = 4` the assignments with the codes `0, 5, …, 255` (the last
-- one is `15 · 15`)
#guard (List.range 4).all fun B =>
  (List.range (2 ^ (2 * B))).all fun k =>
    let σ := codeAssign B k
    BitSeq.val σ (umul B (fnum 0 B) (fnum 1 B)) (2 * B) ==
      BitSeq.val σ (fseq 0) B * BitSeq.val σ (fseq 1) B
#guard (List.range 52).all fun j =>
  let σ := codeAssign 4 (5 * j)
  BitSeq.val σ (umul 4 (fnum 0 4) (fnum 1 4)) 8 ==
    BitSeq.val σ (fseq 0) 4 * BitSeq.val σ (fseq 1) 4

/-! ### Depth and size of the multiplication template -/

#guard (List.range 6).map (fun B => ((mulTemplate B).depth, (mulTemplate B).size)) =
  [(4, 11), (13, 269), (15, 2399), (15, 54941), (15, 216443), (15, 2307281)]
-- the proved bounds
#guard (List.range 6).all fun B =>
  (mulTemplate B).depth ≤ 15 && (mulTemplate B).size ≤ 6539 * (B + 1) ^ 7

/-! ### Validity of the laws of the unsigned iterated sum over lists -/

-- congruence: two lists of two distinct sequences (`n ≤ 2`), of one sequence (`n ≤ 4`)
#guard (List.range 3).all fun n =>
  checkOn (usumCongrLaw 1 [fseq 0, fseq 1] [fseq 2, fseq 3] n) 4 (n + 1)
#guard (List.range 5).all fun n => checkOn (usumCongrLaw 1 [fseq 0] [fseq 1] n) 2 (n + 1)
-- a sum of zeros, `m ≤ 2`, `n ≤ 3`
#guard (List.range 3).all fun m => (List.range 4).all fun n =>
  checkOn (usumZeroLaw 1 (fseqs m) n) (m + 1) (n + 1)
-- linearity: lists of length `2` (`n ≤ 2`) and `1` (`n ≤ 3`)
#guard (List.range 3).all fun n =>
  checkOn (usumAddLaw 1 [fseq 0, fseq 1] [fseq 2, fseq 3] n) 4 (n + 1)
#guard (List.range 4).all fun n => checkOn (usumAddLaw 1 [fseq 0] [fseq 1] n) 2 (n + 1)
-- interchange: `2 × 1`, `1 × 2` (`n ≤ 2`) and `2 × 2` (`n ≤ 1`) distinct sequences; shifts of
-- one sequence, `2 × 2` (`n ≤ 2`), and `3 × 2`, `2 × 3` with the block lengths `2` and `1`
#guard (List.range 3).all fun n =>
  checkOn (usumSwapLaw 1 1 (fun j k => fseq (j + k)) 2 1 n) 2 (n + 2) &&
    checkOn (usumSwapLaw 1 1 (fun j k => fseq (j + k)) 1 2 n) 2 (n + 2)
#guard (List.range 2).all fun n =>
  checkOn (usumSwapLaw 1 1 (fun j k => fseq (2 * j + k)) 2 2 n) 4 (n + 2)
#guard (List.range 3).all fun n =>
  checkOn (usumSwapLaw 1 1 (fun j k => BitSeq.shift (j + 2 * k) (fseq 0)) 2 2 n) 1 (n + 5)
#guard checkOn (usumSwapLaw 2 1 (fun j k => BitSeq.shift (j + 3 * k) (fseq 0)) 3 2 1) 1 9 &&
  checkOn (usumSwapLaw 1 2 (fun j k => BitSeq.shift (j + 2 * k) (fseq 0)) 2 3 1) 1 9
-- scaling distributes over addition, `j ≤ 2`, `n ≤ 4`
#guard (List.range 3).all fun j => (List.range 5).all fun n =>
  checkOn (scaleAddLaw (fseq 2 0) j (fseq 0) (fseq 1) n) 3 n
-- two scalings commute, `j, k ≤ 2`, `n ≤ 5`
#guard (List.range 3).all fun j => (List.range 3).all fun k => (List.range 6).all fun n =>
  checkOn (scaleCommLaw (fseq 1 0) (fseq 2 0) j k (fseq 0) n) 3 n
-- homogeneity: a list of two sequences, `j ≤ 2`, `n ≤ 3`
#guard (List.range 3).all fun j => (List.range 4).all fun n =>
  checkOn (usumScaleLaw 1 (fseq 2 0) j [fseq 0, fseq 1] n) 3 (n + 1)
-- the summands of a zero sum: two numbers (the pairs are `(W, n)`), three numbers
#guard [(1, 3), (1, 4), (2, 4), (0, 2), (0, 3)].all fun p : ℕ × ℕ =>
  checkOn (usumEqZeroLaw 1 [fseq 0, fseq 1] p.1 p.2) 2 (p.2 + 1)
#guard checkOn (usumEqZeroLaw 2 [fseq 0, fseq 1, fseq 2] 1 3) 3 5

/-! ### Validity of the laws of the unsigned product -/

-- congruence: `B = 2`, four distinct sequences, `n ≤ 3`
#guard (List.range 4).all fun n =>
  checkOn (umulCongrLaw 1 2 (fseq 0) (fseq 1) (fseq 2) (fseq 3) n) 4 (n + 1)
-- zero on the left and on the right: `B = 2`, `n ≤ 4`
#guard (List.range 5).all fun n =>
  checkOn (umulZeroLeftLaw 1 2 (fseq 0) (fseq 1) n) 2 (n + 2) &&
    checkOn (umulZeroRightLaw 1 2 (fseq 0) (fseq 1) n) 2 (n + 2)
-- distributivity: `B = 2`, three 2-bit numbers, `n ≤ 4`; three sequences, `n ≤ 2`
#guard (List.range 5).all fun n =>
  checkOn (umulAddLaw 1 2 (fnum 0 2) (fnum 1 2) (fnum 2 2) n) 3 2
#guard (List.range 3).all fun n =>
  checkOn (umulAddLaw 1 2 (fseq 0) (fseq 1) (fseq 2) n) 3 (n + 2)
-- the exact width: `B = 2`, `B' ≤ 2`, `n ≤ 5`
#guard (List.range 3).all fun B' => (List.range 6).all fun n =>
  checkOn (umulHighLaw 1 2 (fseq 0) (fseq 1) B' n) 2 (n + 2)
-- one on the right: `B ≤ 3`, `n ≤ 4`
#guard (List.range 4).all fun B => (List.range 5).all fun n =>
  checkOn (umulOneLaw 2 B (fseq 0) n) 1 (max B n + 2)
-- partial products of false bits: from `B' = 3` to `B ≤ 2`, block lengths `2` and `1`, `n ≤ 2`
#guard (List.range 3).all fun B => (List.range 3).all fun n =>
  checkOn (umulWidthLaw 1 2 B 3 (fseq 0) (fseq 1) n) 2 (n + 3)
-- left commutativity: sequences, `B = B' = 1` and `B = 2`, `B' = 1` (`n ≤ 2`); 2-bit numbers,
-- `B = B' = 2` (`n ≤ 4`) and `B = 3`, `B' = 2` with the block lengths `2`, `1` (`n ≤ 2`)
#guard (List.range 3).all fun n =>
  checkOn (umulLeftCommLaw 1 1 1 1 (fseq 0) (fseq 1) (fseq 2) n) 3 (n + 2) &&
    checkOn (umulLeftCommLaw 1 1 2 1 (fseq 0) (fseq 1) (fseq 2) n) 3 (n + 2)
#guard (List.range 5).all fun n =>
  checkOn (umulLeftCommLaw 1 1 2 2 (fnum 0 2) (fnum 1 2) (fnum 2 2) n) 3 2
#guard (List.range 3).all fun n =>
  checkOn (umulLeftCommLaw 2 1 3 2 (fnum 0 2) (fnum 1 2) (fnum 2 2) n) 3 2
-- commutativity: sequences with the hypotheses on the high bits, `(B, B') = (2, 2), (1, 2),
-- (2, 1)` (`n ≤ 4`); 3-bit numbers, `B = B' = 3` (`n ≤ 6`) and `B = 3`, `B' = 2` (`n ≤ 5`)
#guard (List.range 5).all fun n =>
  checkOn (umulCommLaw 1 1 2 2 (fseq 0) (fseq 1) n) 2 (n + 2) &&
    checkOn (umulCommLaw 1 1 1 2 (fseq 0) (fseq 1) n) 2 (n + 2) &&
    checkOn (umulCommLaw 1 1 2 1 (fseq 0) (fseq 1) n) 2 (n + 2)
#guard (List.range 7).all fun n => checkOn (umulCommLaw 2 2 3 3 (fnum 0 3) (fnum 1 3) n) 2 3
#guard (List.range 6).all fun n => checkOn (umulCommLaw 2 1 3 2 (fnum 0 3) (fnum 1 2) n) 2 3
-- associativity: 2-bit numbers, `(B₁, B₂) = (2, 2)` (`n ≤ 3`) and `(1, 2)` (`n ≤ 2`);
-- sequences with the hypothesis on `Y`, `B₁ = B₂ = 1` (`n ≤ 2`)
#guard (List.range 4).all fun n =>
  checkOn (umulAssocLaw 1 1 2 2 2 (fnum 0 2) (fnum 1 2) (fnum 2 2) n) 3 2
#guard (List.range 3).all fun n =>
  checkOn (umulAssocLaw 1 1 2 1 2 (fnum 0 2) (fnum 1 2) (fnum 2 2) n) 3 2
#guard (List.range 3).all fun n =>
  checkOn (umulAssocLaw 1 1 1 1 1 (fseq 0) (fseq 1) (fseq 2) n) 3 (n + 2)
-- no zero divisors: the triples are `(B, B', n)` with `B + B' ≤ n`
#guard [(1, 1, 2), (2, 1, 3), (1, 2, 3), (2, 2, 4), (2, 2, 5), (2, 0, 2)].all
  fun p : ℕ × ℕ × ℕ => checkOn (umulEqZeroLaw 1 p.1 (fseq 0) (fseq 1) p.2.1 p.2.2) 2 (p.2.2 + 1)

/-! ### Validity of the laws of the signed layer -/

-- the parts of a product: `B ≤ 2`, horizons `n ≤ 2 B + 2`
#guard (List.range 3).all fun B => (List.range (2 * B + 3)).all fun n =>
  checkOn (mulPartsLaw (fint 0 B) (fint 1 B) n) 2 (B + 1) &&
    checkOn (mulPartsNegLaw (fint 0 B) (fint 1 B) n) 2 (B + 1)
-- the laws of the package at the smallest parameters (not distributivity)
#guard [1, 2, 3].all fun B =>
  checkArith ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCanLaw B) &&
    checkArith ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw B)
#guard [1, 2].all fun B =>
  checkArith ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulCommLaw B) &&
    checkArith ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).sqNonnegLaw B) &&
    checkArith ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulEqZeroLaw B)
#guard checkArith
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw 1 2
      (by decide)) &&
  checkArith
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw 1 3
      (by decide)) &&
  checkArith
    ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulPaddingLaw 2 3
      (by decide))
#guard checkArith
  ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulAssocLaw 1)

/-! ### Negative controls

The checker rejects the laws without their side conditions or hypotheses. -/

-- the capacity of the product: four partial products at block length `1` (the windows of
-- `usumB` hold `2^b + 1 = 3` numbers; `15 · 15` has four partial products with a common
-- position)
#guard !(List.range (2 ^ 8)).all fun k =>
  let σ := codeAssign 4 k
  BitSeq.val σ (umulB 1 4 (fnum 0 4) (fnum 1 4)) 8 ==
    BitSeq.val σ (fseq 0) 4 * BitSeq.val σ (fseq 1) 4
-- congruence and linearity need lists of the same length
#guard !checkOn (usumCongrLaw 1 [fseq 0, fseq 1] [fseq 2] 2) 3 3
#guard !checkOn (usumAddLaw 1 [fseq 0, fseq 1] [fseq 2] 2) 3 3
-- a sum of zeros needs its hypotheses
#guard !checkOn ⟨[], (usumZeroLaw 1 [fseq 0] 2).concl⟩ 1 3
-- the summands of a zero sum: with `n = W` the sum wraps around (`1 + 1 ≡ 0` modulo `2`)
#guard !checkOn (usumEqZeroLaw 1 [fseq 0, fseq 1] 1 1) 2 2
-- the exact width: the hypothesis on `Y` is needed, and the width `B + B'` cannot be lowered
-- (`3 · 3 = 9` has four bits)
#guard !checkOn ⟨[], (umulHighLaw 1 2 (fseq 0) (fseq 1) 2 5).concl⟩ 2 7
#guard !checkOn ⟨(umulHighLaw 1 2 (fseq 0) (fseq 1) 2 5).hyps,
  BitSeq.zeroSeqs (umulB 1 2 (fseq 0) (fseq 1)) 3 5⟩ 2 7
-- partial products can be dropped only for false bits
#guard !checkOn ⟨[], (umulWidthLaw 1 2 2 3 (fseq 0) (fseq 1) 3).concl⟩ 2 6
-- commutativity and associativity need the hypotheses on the high bits
#guard !checkOn ⟨[], (umulCommLaw 1 1 1 2 (fseq 0) (fseq 1) 3).concl⟩ 2 5
#guard !checkOn ⟨[], (umulAssocLaw 1 1 1 1 1 (fseq 0) (fseq 1) (fseq 2) 2).concl⟩ 3 4
-- no zero divisors: `x ≠ 0` is needed, and the horizon must hold the product (`2 · 2 ≡ 0`
-- modulo `2^2`)
#guard !checkOn ⟨(umulEqZeroLaw 1 2 (fseq 0) (fseq 1) 2 4).hyps.tail,
  (umulEqZeroLaw 1 2 (fseq 0) (fseq 1) 2 4).concl⟩ 2 5
#guard !checkOn (umulEqZeroLaw 1 2 (fseq 0) (fseq 1) 2 2) 2 3
-- the parts of a product: the hypothesis on the sign of the first factor is needed, and the
-- two laws cannot be exchanged
#guard !checkOn ⟨[], (mulPartsLaw (fint 0 1) (fint 1 1) 2).concl⟩ 2 2
#guard !checkOn ⟨(mulPartsNegLaw (fint 0 1) (fint 1 1) 2).hyps,
  (mulPartsLaw (fint 0 1) (fint 1 1) 2).concl⟩ 2 2
-- the laws of the package: `Mul(x, 1) ≐ x` needs `Can(x)` (a negative zero), and O4 needs
-- `x ≠ 0`
#guard !checkArith ⟨[],
  ((ArithTemplates.ofAddSumMul addTemplate sumTemplate mulTemplate).mulOneLaw 1).concl⟩
#guard !checkArith ⟨canSeqs 2 1 ++
    (mulI (input 0 : Interface (ArithVar 2 1) 1) (input 1) ≐ Interface.const (2 * 1) 0),
  (input 1 : Interface (ArithVar 2 1) 1) ≐ Interface.const 1 0⟩

end ArithImpl

end TC0SubExp
