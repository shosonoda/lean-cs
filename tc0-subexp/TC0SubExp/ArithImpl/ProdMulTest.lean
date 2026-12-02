import TC0SubExp.ArithImpl.ProdMulLawDefs
import TC0SubExp.ArithImpl.AddTest

/-!
# Tests of the laws of the iterated product that mention multiplication

Test module (no theorem): the laws of `TC0SubExp.ArithImpl.ProdMulLawDefs` whose formulas can
be evaluated are checked with `#guard` on **all** assignments at formal operands (helpers
`checkOn`, `codeAssign` of `TC0SubExp.ArithImpl.AddTest`; `fseq t` is the bit sequence of the
variables `(t, 0), (t, 1), …`, `fint t B` the formal interface number `t`):

* `resMulLaw` (the residue of a product) for `q = 2, 3, 5` and up to three partial products;
* `parityConsLaw` for lists of up to six formulas; `prodSignLaw` at six variables;
  `mulNzLeftLaw` for the widths `1, 2`;
* `prodMagNilLaw` for the bases `[2]`, `[3]`, `[2, 3]`; `prodMagWidthLaw` for the bases
  `[2]`, `[3]`;
* negative controls for the hypotheses.

The laws that contain a product `umulB b K F Z` of an iterated product `F`
(`prodMagResLaw`, `prodMagStepLaw`, `prodMagSuccLaw`) and the laws `prodMagHighLaw`,
`prodMagBasisLaw` for bases that satisfy their side conditions cannot be evaluated (already
for the basis `[2]` and one old factor a bit of `umulB b K F Z` has more than `10^8`
symbols): they are **proved valid** in `TC0SubExp.ArithImpl.ProdMulValid`
(`prodMagStepLaw_valid`, `prodMagResLaw_valid`, `prodMagHighLaw_valid`,
`prodMagSuccLaw_valid`, `prodMagBasisLaw_valid`, and also `prodMagWidthLaw_valid`,
`prodMagNilLaw_valid` for every basis).
-/

set_option linter.hashCommand false

namespace TC0SubExp

namespace ArithImpl

open Formula

/-! ### The residue of a product -/

-- `X, Y < 2`, one and two partial products, horizon `3`
#guard [2, 3, 5].all fun q => checkOn (resMulLaw q 1 1 (fseq 0) (fseq 1) 1 1 3) 2 3 &&
  checkOn (resMulLaw q 1 2 (fseq 0) (fseq 1) 1 1 3) 2 3
-- `X < 4`, `Y < 2` and `X < 2`, `Y < 4` (three partial products), horizon `4`
#guard checkOn (resMulLaw 2 1 2 (fseq 0) (fseq 1) 2 1 4) 2 4 &&
  checkOn (resMulLaw 2 2 3 (fseq 0) (fseq 1) 1 2 4) 2 4
-- without the bounds the product is reduced modulo `2^n`: the law is rejected
#guard !checkOn ⟨[], (resMulLaw 3 1 2 (fseq 0) (fseq 1) 2 2 3).concl⟩ 2 3

/-! ### Signs -/

#guard (List.range 7).all fun ℓ =>
  checkOn (parityConsLaw (fseq 1 0) ((List.range ℓ).map (fseq 0))) 2 (max ℓ 1)
#guard checkOn (prodSignLaw (fseq 0 0) (fseq 1 0) (fseq 2 0) (fseq 3 0) (fseq 4 0) (fseq 5 0))
  6 1
-- the hypothesis "a nonzero product has a nonzero first factor" cannot be dropped
#guard !checkOn ⟨Formula.iffSeqs (fseq 0 0) (bxor (fseq 3 0) (fseq 1 0)) ++
    Formula.iffSeqs (fseq 4 0) (fseq 5 0),
  (prodSignLaw (fseq 0 0) (fseq 1 0) (fseq 2 0) (fseq 3 0) (fseq 4 0) (fseq 5 0)).concl⟩ 6 1
#guard checkOn (mulNzLeftLaw (fint 0 1) (fint 1 1)) 2 2 &&
  checkOn (mulNzLeftLaw (fint 0 2) (fint 1 2)) 2 3

/-! ### The empty product; the reading width -/

#guard [[2], [3], [2, 3]].all fun qs => checkOn (prodMagNilLaw (ℕ × ℕ) qs 1) 0 0
-- the empty basis has `Q = 1`: the empty product would be `0`
#guard !checkOn (prodMagNilLaw (ℕ × ℕ) [] 1) 0 0

#guard checkOn (prodMagWidthLaw [2] 1 2 [fseq 0]) 1 2 &&
  checkOn (prodMagWidthLaw [2] 1 2 [fseq 0, fseq 1]) 2 2 &&
  checkOn (prodMagWidthLaw [3] 1 2 [fseq 0]) 1 2
-- a factor with a bit in `[W, W')` has another residue
#guard !checkOn ⟨[], (prodMagWidthLaw [3] 1 2 [fseq 0]).concl⟩ 1 2

end ArithImpl

end TC0SubExp
