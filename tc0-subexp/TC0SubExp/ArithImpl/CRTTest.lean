import TC0SubExp.ArithImpl.CRTDefs

/-!
# Chinese-remainder data: numerical tests

`#guard` tests of the computable definitions of `TC0SubExp.ArithImpl.CRTDefs` on small
parameters (evaluation by the compiler; no `decide`, no `native_decide`, nothing is proved
here). They check the statements of `TC0SubExp.ArithImpl.CRT` independently of their proofs:

* the standard basis for small `N` (values, primality, order, `2 ^ N < Q ≤ 2 ^ N · P`);
* generators, exponential and logarithm tables of the primes below `60`;
* the Chinese-remainder coefficients;
* **`crtProd B zs = zs.prod` for all lists of `m ≤ 3` factors below `2 ^ B`, `B ≤ 3`**, and
  some larger instances;
* the intermediate quantities and their bounds; grouping (also with zero residues and with
  products beyond the modulus); the signed product; residues by tallies.
-/

set_option linter.hashCommand false

namespace TC0SubExp.ArithImpl.CRT.Test

/-- All lists of length `m` with entries below `k`. -/
@[blueprint "aux:arithimpl-crt-test-alllists"
  (statement := /-- (Test helper.) The list of all lists of length $m$ with entries in
    $\{0,\dots,k-1\}$. -/)]
def allLists (m k : ℕ) : List (List ℕ) :=
  match m with
  | 0 => [[]]
  | m + 1 => (allLists m k).flatMap fun l => (List.range k).map (· :: l)

/-! ### The basis -/

#guard (List.range 12).map crtBound = [2, 3, 3, 5, 5, 7, 7, 7, 11, 11, 11, 11]
#guard crtPrimes 0 = [2]
#guard crtPrimes 5 = [2, 3, 5, 7]
#guard crtPrimes 10 = [2, 3, 5, 7, 11]
#guard (List.range 12).map crtMod = [2, 6, 6, 30, 30, 210, 210, 210, 2310, 2310, 2310, 2310]
#guard crtBound 100 = 79 ∧ (crtPrimes 100).length = 22
-- for `N ≤ 60`: primes, increasing, `2 ^ N < Q ≤ 2 ^ N · P`, `P ≤ 4 N + 290`, `t ≤ P`
#guard (List.range 61).all fun N =>
  (crtPrimes N).all (fun q => decide q.Prime) &&
  decide ((crtPrimes N).Pairwise (· < ·)) &&
  decide (2 ^ N < crtMod N) && decide (crtMod N ≤ 2 ^ N * crtBound N) &&
  decide (crtBound N ≤ 4 * N + 290) && decide ((crtPrimes N).length ≤ crtBound N)

/-! ### Generators and tables -/

#guard [2, 3, 5, 7, 11, 13, 17, 19, 23].map primRoot = [1, 2, 2, 3, 2, 2, 3, 2, 5]
#guard expTable 7 = [1, 3, 2, 6, 4, 5]
#guard dlogTable 7 = [0, 0, 2, 1, 4, 5, 3]
#guard expTable 2 = [1] ∧ dlogTable 2 = [0, 0]
#guard expTable 3 = [1, 2] ∧ dlogTable 3 = [0, 0, 1]
-- for the primes `q < 60`: the generator is a primitive root, `exp (log r) = r` for `0 < r < q`,
-- `log (exp k) = k` for `k < q - 1`, `log r ≤ q - 2`, `0 < exp k < q`
#guard ((List.range 60).filter fun q => decide q.Prime).all fun q =>
  decide (IsPrimRoot q (primRoot q)) &&
  ((List.range' 1 (q - 1)).all fun r => expTab q (dlog q r) == r) &&
  ((List.range (q - 1)).all fun k => dlog q (expTab q k) == k) &&
  ((List.range q).all fun r => decide (dlog q r < q - 1)) &&
  ((List.range (q - 1)).all fun k => decide (0 < expTab q k ∧ expTab q k < q))

/-! ### Coefficients -/

#guard (crtPrimes 7).map (crtCoeff (crtPrimes 7)) = [105, 70, 126, 120]
-- for `N ≤ 40`: `u_q mod q = 1`, `u_q mod q' = 0` for `q' ≠ q`, `u_q < Q`
#guard (List.range 41).all fun N =>
  let qs := crtPrimes N
  qs.all fun q =>
    decide (crtCoeff qs q < qs.prod) &&
    qs.all fun q' => crtCoeff qs q % q' == if q' = q then 1 else 0

/-! ### The iterated product -/

-- all lists of `m ≤ 3` factors of `B ≤ 3` bits
#guard (List.range 4).all fun m => (List.range' 1 3).all fun B =>
  (allLists m (2 ^ B)).all fun zs => crtProd B zs == zs.prod
-- all lists of four factors of two bits, all lists of two factors of four bits
#guard (allLists 4 4).all fun zs => crtProd 2 zs == zs.prod
#guard (allLists 2 16).all fun zs => crtProd 4 zs == zs.prod
#guard crtProd 3 [] = 1
#guard crtProd 3 [5, 7, 6] = 210
#guard crtProd 3 [5, 7, 0] = 0
#guard crtProd 2 [3, 3, 3, 3, 3] = 243
#guard crtProd 10 [1023, 1023, 1000, 999, 512, 7, 1, 1023, 1023, 1023]
  = 1023 * 1023 * 1000 * 999 * 512 * 7 * 1 * 1023 * 1023 * 1023
#guard crtProd 8 (List.replicate 6 255) = 255 ^ 6

/-! ### Intermediate quantities (the factors `5, 7, 3` of three bits: `N = 10`) -/

#guard crtPrimes 10 = [2, 3, 5, 7, 11]
#guard (crtPrimes 10).map expTable
  = [[1], [1, 2], [1, 2, 4, 3], [1, 3, 2, 6, 4, 5], [1, 2, 4, 8, 5, 10, 9, 7, 3, 6]]
#guard (crtPrimes 10).map dlogTable
  = [[0, 0], [0, 0, 1], [0, 0, 1, 3, 2], [0, 0, 2, 1, 4, 5, 3],
      [0, 0, 1, 8, 2, 4, 9, 7, 3, 6, 5]]
-- residues, zero flags, logarithms, logarithm sums, reduced sums, computed residues
#guard (crtPrimes 10).map (fun q => [5, 7, 3].map (· % q))
  = [[1, 1, 1], [2, 1, 0], [0, 2, 3], [5, 0, 3], [5, 7, 3]]
#guard (crtPrimes 10).map (fun q => crtZero q [5, 7, 3]) = [false, true, true, true, false]
#guard (crtPrimes 10).map (fun q => crtLogSum q [5, 7, 3]) = [0, 1, 4, 6, 19]
#guard (crtPrimes 10).map (fun q => crtLogSum q [5, 7, 3] % (q - 1)) = [0, 1, 0, 0, 9]
#guard (crtPrimes 10).map (fun q => crtRes q [5, 7, 3]) = [1, 0, 0, 0, 6]
-- coefficients, multiples, reconstruction sum `R = 105 + Q`, reduction modulo `Q = 2310`
#guard (crtPrimes 10).map (crtCoeff (crtPrimes 10)) = [1155, 1540, 1386, 330, 210]
#guard (crtPrimes 10).map (fun q => crtMul (crtPrimes 10) q (crtRes q [5, 7, 3]))
  = [1155, 0, 0, 0, 1260]
#guard crtSumOf (crtPrimes 10) (fun q => crtRes q [5, 7, 3]) = 2415
#guard crtProd 3 [5, 7, 3] = 105
-- bounds: `L_q ≤ m (q - 2)`, `r_q < q`, `w_q(k) < Q`, `R ≤ t (Q - 1)`, `R / Q ≤ t - 1`
#guard (allLists 3 8).all fun zs =>
  let qs := crtPrimes 10
  let R := crtSumOf qs fun q => crtRes q zs
  (qs.all fun q => decide (crtLogSum q zs ≤ zs.length * (q - 2)) &&
    decide (crtRes q zs < q) && crtRes q zs == zs.prod % q &&
    decide (crtMul qs q (crtRes q zs) < qs.prod)) &&
  decide (R ≤ qs.length * (qs.prod - 1)) && decide (R / qs.prod ≤ qs.length - 1) &&
  qs.all fun q => R % q == crtRes q zs

/-! ### Grouping, an arbitrary basis, products beyond the modulus -/

-- over the basis `[7, 2, 5]` (`Q = 70`): the value is the product modulo `Q`
#guard (allLists 3 12).all fun zs => crtProdWith [7, 2, 5] zs == zs.prod % 70
-- grouping `PROD[zs, PROD[ws]] = PROD[zs, ws]` over the basis `[2, 3, 5, 7]`
#guard (allLists 2 9).all fun zs => (allLists 2 9).all fun ws =>
  crtProdWith [2, 3, 5, 7] (zs ++ [crtProdWith [2, 3, 5, 7] ws])
    == crtProdWith [2, 3, 5, 7] (zs ++ ws)
-- reconstruction of a number from its residues
#guard (List.range 500).all fun w => crtRecon [2, 3, 5, 7] (fun q => w % q) == w % 210

/-! ### Signed products -/

#guard crtProdInt 3 [-5, 7, -6, -1] = -210
#guard crtProdInt 3 [-5, 7, 0, -1] = 0
#guard crtProdInt 3 [] = 1
#guard ((allLists 3 7).map fun zs => zs.map fun z => (z : ℤ) - 3).all fun xs =>
  crtProdInt 2 xs == xs.prod

/-! ### Residues by tallies -/

-- for `1 ≤ q ≤ 12` and all numbers of eight bits (the bound needs `q ≥ 1`)
#guard (List.range' 1 12).all fun q => (List.range 256).all fun z =>
  bitTally q 8 z % q == z % q && decide (bitTally q 8 z ≤ 8 * (q - 1))

end TC0SubExp.ArithImpl.CRT.Test
