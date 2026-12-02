import TC0SubExp.Uniform.Cert.ProdSum
import TC0SubExp.Uniform.Cert.ListsBCert

/-!
# Certificates of the generators of general distributivity and of the budget rules (U5, M)

The generators of `Uniform/Cert/ProdSum.lean` are polynomial-time functions of the first-order
images of their data in every `PolyTimeCertFOModel`, with the conventions of
`Uniform/Cert/ListsACert.lean` (`lcertL`, the simp set `lcert_unfold`; families indexed by
numbers). A budget rule that is a rule of `Cert/Lists.lean` without context has the certificate
of that rule.

**General distributivity.** The generator `L.prodSumAux.gen Ls` writes the expansion of every
suffix of the list `Ls` of the lists of entries: its output is exponentially larger than `Ls`
in general (the library's cost is polynomial in the size of the *result*). Its certificate is
therefore relative to the expansions: the choice sequences of the suffixes of `Ls`
(`choices ((Ls x).drop k)`, as a function of `x` and `k`) are a hypothesis, in first-order
image form (`PolyTime fun p : α × ℕ => (choices ((Ls p.1).drop p.2)).map (List.map ofExpr)`),
as an exponential quantity is a hypothesis elsewhere (`PolyTime fun x => 2 ^ b x`). With it
the recursion is a recursion on the number of factors whose step is a wrap (`natRecWrapS`).
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

attribute [lcert_unfold] L.eqTrans₀.gen L.eqTrans₀.pack L.eqSymm₀.gen L.eqSymm₀.pack
  L.congrMul₀.gen L.congrMul₀.pack L.eqRefl₀.gen L.eqRefl₀.pack L.mulLeft₀.gen L.mulLeft₀.pack
  L.mulRight₀.gen L.mulRight₀.pack L.congrSum₀.gen L.congrSum₀.pack L.congrProd₀.gen
  L.congrProd₀.pack L.ttEq₀.gen L.ttEq₀.pack L.closedEq₀.gen L.closedEq₀.pack L.mulZero₀.gen
  L.mulZero₀.pack L.zeroMul₀.gen L.zeroMul₀.pack L.mulAssoc₀.gen L.mulAssoc₀.pack
  L.mulComm₀.gen L.mulComm₀.pack L.eqTransAdd.gen L.eqTransAdd.pack L.congrMulAdd.gen
  L.congrMulAdd.pack L.congrSumSz.gen L.congrSumSz.pack

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-! ### Combinators without size conditions -/

@[blueprint "uni:prodsum-eqtrans-gen-poly-time"
  (statement := /-- The generator of transitivity in budget form is polynomial-time in the
    first-order images of its data. -/)]
theorem L.eqTrans₀.gen_polyTime {a b d : α → Expr W} {π₁ π₂ : α → List (FStep W)}
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hd : PolyTime fun x => ofExpr (d x)) (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.eqTrans₀.gen (a x) (b x) (d x) (π₁ x) (π₂ x) := by
  lcertL [L.eqTrans₀.gen]

@[blueprint "uni:prodsum-eqsymm-gen-poly-time"
  (statement := /-- The generator of symmetry in budget form is polynomial-time in the
    first-order images of its data. -/)]
theorem L.eqSymm₀.gen_polyTime {a b : α → Expr W} {π : α → List (FStep W)}
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hπ : PolyTime π) : PolyTime fun x => L.eqSymm₀.gen (a x) (b x) (π x) := by
  lcertL [L.eqSymm₀.gen]

@[blueprint "uni:prodsum-congrmul-gen-poly-time"
  (statement := /-- The generator of the congruence of a product in budget form is
    polynomial-time in the first-order images of its data. -/)]
theorem L.congrMul₀.gen_polyTime {a a' b b' : α → Expr W} {π₁ π₂ : α → List (FStep W)}
    (ha : PolyTime fun x => ofExpr (a x)) (ha' : PolyTime fun x => ofExpr (a' x))
    (hb : PolyTime fun x => ofExpr (b x)) (hb' : PolyTime fun x => ofExpr (b' x))
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.congrMul₀.gen (a x) (a' x) (b x) (b' x) (π₁ x) (π₂ x) := by
  lcertL [L.congrMul₀.gen]

@[blueprint "uni:prodsum-eqrefl-gen-poly-time"
  (statement := /-- The generator of reflexivity in budget form is polynomial-time in the
    first-order image of the expression. -/)]
theorem L.eqRefl₀.gen_polyTime {a : α → Expr W} (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.eqRefl₀.gen (a x) := by
  lcertL [L.eqRefl₀.gen]

@[blueprint "uni:prodsum-mulleft-gen-poly-time"
  (statement := /-- The generator of the multiplication on the left in budget form is
    polynomial-time in the first-order images of its data. -/)]
theorem L.mulLeft₀.gen_polyTime {a b b' : α → Expr W} {π : α → List (FStep W)}
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hb' : PolyTime fun x => ofExpr (b' x)) (hπ : PolyTime π) :
    PolyTime fun x => L.mulLeft₀.gen (a x) (b x) (b' x) (π x) := by
  lcertL [L.mulLeft₀.gen]

@[blueprint "uni:prodsum-mulright-gen-poly-time"
  (statement := /-- The generator of the multiplication on the right in budget form is
    polynomial-time in the first-order images of its data. -/)]
theorem L.mulRight₀.gen_polyTime {b a a' : α → Expr W} {π : α → List (FStep W)}
    (hb : PolyTime fun x => ofExpr (b x)) (ha : PolyTime fun x => ofExpr (a x))
    (ha' : PolyTime fun x => ofExpr (a' x)) (hπ : PolyTime π) :
    PolyTime fun x => L.mulRight₀.gen (b x) (a x) (a' x) (π x) := by
  lcertL [L.mulRight₀.gen]

@[blueprint "uni:prodsum-congrsum-gen-poly-time"
  (statement := /-- The generator of the congruence of sums in budget form is polynomial-time
    in the index list and the first-order images of the entries and of their lists. -/)]
theorem L.congrSum₀.gen_polyTime {l : α → List ℕ} {a b : α → ℕ → Expr W}
    {π : α → ℕ → List (FStep W)} (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => L.congrSum₀.gen (l x) (a x) (b x) (π x) := by
  lcertL [L.congrSum₀.gen]

@[blueprint "uni:prodsum-congrprod-gen-poly-time"
  (statement := /-- The generator of the congruence of products in budget form is
    polynomial-time in the index list and the first-order images of the entries and of their
    lists. -/)]
theorem L.congrProd₀.gen_polyTime {l : α → List ℕ} {a b : α → ℕ → Expr W}
    {π : α → ℕ → List (FStep W)} (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => L.congrProd₀.gen (l x) (a x) (b x) (π x) := by
  lcertL [L.congrProd₀.gen]

/-! ### Leaves in budget form -/

@[blueprint "uni:prodsum-tteq-gen-poly-time"
  (statement := /-- The generator of the truth-table equality in budget form is
    polynomial-time in the variables and the first-order images of the expressions. -/)]
theorem L.ttEq₀.gen_polyTime {X : α → List W} {a b : α → Expr W} (hX : PolyTime X)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.ttEq₀.gen (X x) (a x) (b x) := by
  lcertL [L.ttEq₀.gen]

@[blueprint "uni:prodsum-closedeq-gen-poly-time"
  (statement := /-- The generator of the closed evaluation in budget form is polynomial-time
    in the first-order images of the expressions. -/)]
theorem L.closedEq₀.gen_polyTime {a b : α → Expr W} (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) : PolyTime fun x => L.closedEq₀.gen (a x) (b x) := by
  lcertL [L.closedEq₀.gen]

@[blueprint "uni:prodsum-prodcons-gen-poly-time"
  (statement := /-- The generator of the recurrence of products in budget form is
    polynomial-time in the first-order images of its data. -/)]
theorem L.prodCons₀.gen_polyTime {a : α → Expr W} {bs : α → List (Expr W)}
    (ha : PolyTime fun x => ofExpr (a x)) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.prodCons₀.gen (a x) (bs x) :=
  L.prodCons.gen_polyTime (Γ := fun _ => []) (by fun_prop) ha hbs

@[blueprint "uni:prodsum-prodappend-gen-poly-time"
  (statement := /-- The generator of the products of a concatenation in budget form is
    polynomial-time in the first-order images of its data. -/)]
theorem L.prodAppend₀.gen_polyTime {as bs : α → List (Expr W)}
    (has : PolyTime fun x => (as x).map ofExpr) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.prodAppend₀.gen (as x) (bs x) :=
  L.prodAppend.gen_polyTime (Γ := fun _ => []) (by fun_prop) has hbs

@[blueprint "uni:prodsum-prodflatmap-gen-poly-time"
  (statement := /-- The generator of the flattening of a product of products in budget form
    is polynomial-time in the index list and the first-order images of the lists. -/)]
theorem L.prodFlatMap₀.gen_polyTime {l : α → List ℕ} {f : α → ℕ → List (Expr W)}
    (hl : PolyTime l) (hf : PolyTime fun p : α × ℕ => (f p.1 p.2).map ofExpr) :
    PolyTime fun x => L.prodFlatMap₀.gen (l x) (f x) :=
  L.prodFlatMap.gen_polyTime (Γ := fun _ => []) (by fun_prop) hl hf

@[blueprint "uni:prodsum-sumflatmap-gen-poly-time"
  (statement := /-- The generator of the flattening of a sum of sums in budget form is
    polynomial-time in the index list and the first-order images of the lists. -/)]
theorem L.sumFlatMap₀.gen_polyTime {l : α → List ℕ} {f : α → ℕ → List (Expr W)}
    (hl : PolyTime l) (hf : PolyTime fun p : α × ℕ => (f p.1 p.2).map ofExpr) :
    PolyTime fun x => L.sumFlatMap₀.gen (l x) (f x) :=
  L.sumFlatMap.gen_polyTime (Γ := fun _ => []) (by fun_prop) hl hf

@[blueprint "uni:prodsum-prodperm-gen-poly-time"
  (statement := /-- The generator of the permutation of a product in budget form is
    polynomial-time in the first-order images of the two lists. -/)]
theorem L.prodPerm₀.gen_polyTime {as bs : α → List (Expr W)}
    (has : PolyTime fun x => (as x).map ofExpr) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.prodPerm₀.gen (as x) (bs x) :=
  L.prodPerm.gen_polyTime (Γ := fun _ => []) (by fun_prop) has hbs

@[blueprint "uni:prodsum-sumperm-gen-poly-time"
  (statement := /-- The generator of the permutation of a sum in budget form is
    polynomial-time in the first-order images of the two lists. -/)]
theorem L.sumPerm₀.gen_polyTime {as bs : α → List (Expr W)}
    (has : PolyTime fun x => (as x).map ofExpr) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.sumPerm₀.gen (as x) (bs x) :=
  L.sumPerm.gen_polyTime (Γ := fun _ => []) (by fun_prop) has hbs

@[blueprint "uni:prodsum-prodmulprod-gen-poly-time"
  (statement := /-- The generator of a product of products in budget form is polynomial-time
    in the index list and the first-order images of the entries. -/)]
theorem L.prodMulProd₀.gen_polyTime {l : α → List ℕ} {a b : α → ℕ → Expr W}
    (hl : PolyTime l) (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2)) :
    PolyTime fun x => L.prodMulProd₀.gen (l x) (a x) (b x) :=
  L.prodMulProd.gen_polyTime (Γ := fun _ => []) (by fun_prop) hl ha hb

@[blueprint "uni:prodsum-prodcomm-gen-poly-time"
  (statement := /-- The generator of the exchange of two products in budget form is
    polynomial-time in the two index lists and the first-order images of the entries. -/)]
theorem L.prodComm₀.gen_polyTime {l₁ l₂ : α → List ℕ} {a : α → ℕ → ℕ → Expr W}
    (hl₁ : PolyTime l₁) (hl₂ : PolyTime l₂)
    (ha : PolyTime fun p : α × ℕ × ℕ => ofExpr (a p.1 p.2.1 p.2.2)) :
    PolyTime fun x => L.prodComm₀.gen (l₁ x) (l₂ x) (a x) :=
  L.prodComm.gen_polyTime (Γ := fun _ => []) (by fun_prop) hl₁ hl₂ ha

@[blueprint "uni:prodsum-mulsum-gen-poly-time"
  (statement := /-- The generator of scalar distributivity in budget form is polynomial-time
    in the first-order images of its data. -/)]
theorem L.mulSum₀.gen_polyTime {a : α → Expr W} {bs : α → List (Expr W)}
    (ha : PolyTime fun x => ofExpr (a x)) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.mulSum₀.gen (a x) (bs x) :=
  L.mulSum.gen_polyTime (Γ := fun _ => []) (by fun_prop) ha hbs

@[blueprint "uni:prodsum-summul-gen-poly-time"
  (statement := /-- The generator of right distributivity in budget form is polynomial-time
    in the first-order images of its data. -/)]
theorem L.sumMul₀.gen_polyTime {as : α → List (Expr W)} {b : α → Expr W}
    (has : PolyTime fun x => (as x).map ofExpr) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.sumMul₀.gen (as x) (b x) :=
  L.sumMul.gen_polyTime (Γ := fun _ => []) (by fun_prop) has hb

@[blueprint "uni:prodsum-mulzero-gen-poly-time"
  (statement := /-- The generator of $a\cdot\underline0=\underline0$ in budget form is
    polynomial-time in the first-order image of $a$. -/)]
theorem L.mulZero₀.gen_polyTime {a : α → Expr W} (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.mulZero₀.gen (a x) := by
  lcertL [L.mulZero₀.gen]

@[blueprint "uni:prodsum-zeromul-gen-poly-time"
  (statement := /-- The generator of $\underline0\cdot a=\underline0$ in budget form is
    polynomial-time in the first-order image of $a$. -/)]
theorem L.zeroMul₀.gen_polyTime {a : α → Expr W} (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.zeroMul₀.gen (a x) := by
  lcertL [L.zeroMul₀.gen]

@[blueprint "uni:prodsum-mulassoc-gen-poly-time"
  (statement := /-- The generator of associativity in budget form is polynomial-time in the
    first-order images of its data. -/)]
theorem L.mulAssoc₀.gen_polyTime {a b d : α → Expr W} (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hd : PolyTime fun x => ofExpr (d x)) :
    PolyTime fun x => L.mulAssoc₀.gen (a x) (b x) (d x) := by
  have h := L.axCtx.gen_polyTime (a := fun x => Axiom.mulAssoc (a x) (b x) (d x))
    (Γ := fun _ => []) (Δ := fun x => [.eq (mul (mul (a x) (b x)) (d x))
      (mul (a x) (mul (b x) (d x)))])
    (by simpa only [ofAxiom] using (by fun_prop : PolyTime fun x =>
      FAxiom.mulAssoc (ofExpr (a x)) (ofExpr (b x)) (ofExpr (d x))))
    (by fun_prop) (by simpa only [ofAtom, ofExpr, List.map_cons, List.map_nil] using
      (by fun_prop : PolyTime fun x => [FAtom.eq (((ofExpr (a x)).mul (ofExpr (b x))).mul
        (ofExpr (d x))) ((ofExpr (a x)).mul ((ofExpr (b x)).mul (ofExpr (d x))))]))
  exact h

@[blueprint "uni:prodsum-mulcomm-gen-poly-time"
  (statement := /-- The generator of commutativity in budget form is polynomial-time in the
    first-order images of its data. -/)]
theorem L.mulComm₀.gen_polyTime {a b : α → Expr W} (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) : PolyTime fun x => L.mulComm₀.gen (a x) (b x) := by
  have h := L.axCtx.gen_polyTime (a := fun x => Axiom.mulComm (a x) (b x))
    (Γ := fun _ => []) (Δ := fun x => [.eq (mul (a x) (b x)) (mul (b x) (a x))])
    (by simpa only [ofAxiom] using (by fun_prop : PolyTime fun x =>
      FAxiom.mulComm (ofExpr (a x)) (ofExpr (b x))))
    (by fun_prop) (by simpa only [ofAtom, ofExpr, List.map_cons, List.map_nil] using
      (by fun_prop : PolyTime fun x => [FAtom.eq ((ofExpr (a x)).mul (ofExpr (b x)))
        ((ofExpr (b x)).mul (ofExpr (a x)))]))
  exact h

/-! ### Additive forms -/

@[blueprint "uni:prodsum-eqtransadd-gen-poly-time"
  (statement := /-- The generator of transitivity in additive form is polynomial-time in the
    first-order images of its data. -/)]
theorem L.eqTransAdd.gen_polyTime {a b d : α → Expr W} {π₁ π₂ : α → List (FStep W)}
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hd : PolyTime fun x => ofExpr (d x)) (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.eqTransAdd.gen (a x) (b x) (d x) (π₁ x) (π₂ x) := by
  lcertL [L.eqTransAdd.gen]

@[blueprint "uni:prodsum-congrmuladd-gen-poly-time"
  (statement := /-- The generator of the congruence of a product in additive form is
    polynomial-time in the first-order images of its data. -/)]
theorem L.congrMulAdd.gen_polyTime {a a' b b' : α → Expr W} {π₁ π₂ : α → List (FStep W)}
    (ha : PolyTime fun x => ofExpr (a x)) (ha' : PolyTime fun x => ofExpr (a' x))
    (hb : PolyTime fun x => ofExpr (b x)) (hb' : PolyTime fun x => ofExpr (b' x))
    (h₁ : PolyTime π₁) (h₂ : PolyTime π₂) :
    PolyTime fun x => L.congrMulAdd.gen (a x) (a' x) (b x) (b' x) (π₁ x) (π₂ x) := by
  lcertL [L.congrMulAdd.gen]

@[blueprint "uni:prodsum-congrsumsz-gen-poly-time"
  (statement := /-- The generator of the congruence of sums with size bounds is
    polynomial-time in the index list and the first-order images of the entries and of their
    lists. -/)]
theorem L.congrSumSz.gen_polyTime {l : α → List ℕ} {a b : α → ℕ → Expr W}
    {π : α → ℕ → List (FStep W)} (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => L.congrSumSz.gen (l x) (a x) (b x) (π x) := by
  lcertL [L.congrSumSz.gen]

/-! ### General distributivity -/

omit [PolyTimeCertFOModel] [HasCode α] [HasCode W] [DecidableEq W] in
theorem getD_map_ofExprs (C : List (List (Expr W))) (j : ℕ) :
    ((C.getD j []).map ofExpr) = (C.map (List.map ofExpr)).getD j [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases C[j]? <;> rfl

theorem L.prodSumAux.step.gen_polyTime {A : α → List (Expr W)} {Ls : α → List (List (Expr W))}
    {π : α → List (FStep W)} (hA : PolyTime fun x => (A x).map ofExpr)
    (hLs : PolyTime fun x => (Ls x).map (List.map ofExpr))
    (hC : PolyTime fun x => (choices (Ls x)).map (List.map ofExpr)) (hπ : PolyTime π) :
    PolyTime fun x => L.prodSumAux.step.gen (A x) (Ls x) (π x) := by
  have hA1 := polyTime_fst (β := ℕ) hA
  have hAr := polyTime_fst (β := List (FExpr W)) hA
  have hlA : PolyTime fun x => (A x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((A x).map ofExpr).length)
  have hlC : PolyTime fun x => (choices (Ls x)).length := by
    simpa using (by fun_prop : PolyTime fun x => ((choices (Ls x)).map (List.map ofExpr)).length)
  have hlA1 := polyTime_fst (β := ℕ) hlA
  have hlA2 := polyTime_fst (β := ℕ) hlA1
  have hlC1 := polyTime_fst (β := ℕ) hlC
  have hA2 := polyTime_fst (β := ℕ) hA1
  have hC1 := polyTime_fst (β := ℕ) hC
  have hC2 := polyTime_fst (β := ℕ) hC1
  have hr : PolyTime fun p : α × ℕ => ((choices (Ls p.1)).getD p.2 []).map ofExpr := by
    simp only [getD_map_ofExprs]
    fun_prop
  have hr2 : PolyTime fun q : (α × ℕ) × ℕ =>
      ((choices (Ls q.1.1)).getD q.1.2 []).map ofExpr := by
    simp only [getD_map_ofExprs]
    fun_prop
  have hb2 : PolyTime fun q : (α × ℕ) × ℕ => ofExpr ((A q.1.1).getD q.2 (const 0)) := by
    simp only [ofExpr_getD]
    fun_prop
  have hS : PolyTime fun x => (Ls x).map fun B => FExpr.sum (B.map ofExpr) := by
    simpa [List.map_map, Function.comp_def] using
      (by fun_prop : PolyTime fun x => ((Ls x).map (List.map ofExpr)).map FExpr.sum)
  have hP : PolyTime fun x => (choices (Ls x)).map fun r => FExpr.prod (r.map ofExpr) := by
    simpa [List.map_map, Function.comp_def] using
      (by fun_prop : PolyTime fun x => ((choices (Ls x)).map (List.map ofExpr)).map FExpr.prod)
  have hCA : PolyTime fun x => (choices (A x :: Ls x)).map fun r => FExpr.prod (r.map ofExpr) := by
    have h : PolyTime fun x => ((choices (Ls x)).map (List.map ofExpr)).flatMap fun r =>
        ((A x).map ofExpr).map fun b => FExpr.prod (b :: r) := by
      fun_prop
    refine h.congr fun x => ?_
    simp [choices_cons, List.map_flatMap, List.flatMap_map, Function.comp_def]
  have h1 := L.prodCons₀.gen_polyTime (a := fun x => sum (A x)) (bs := fun x => (Ls x).map sum)
    (by simpa only [ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x => FExpr.sum ((A x).map ofExpr)))
    (by simpa [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map] using hS)
  have h2 := L.mulSum₀.gen_polyTime (a := fun x => sum (A x))
    (bs := fun x => (choices (Ls x)).map prod)
    (by simpa only [ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x => FExpr.sum ((A x).map ofExpr)))
    (by simpa [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map] using hP)
  have h3 := L.sumMul₀.gen_polyTime (α := α × ℕ) (as := fun p => A p.1)
    (b := fun p => prod ((choices (Ls p.1)).getD p.2 [])) hA1
    (by simpa only [ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun p : α × ℕ =>
        FExpr.prod (((choices (Ls p.1)).getD p.2 []).map ofExpr)))
  have h4 := L.prodCons₀.gen_polyTime (α := (α × ℕ) × ℕ)
    (a := fun q => (A q.1.1).getD q.2 (const 0)) (bs := fun q => (choices (Ls q.1.1)).getD q.1.2 [])
    hb2 hr2
  have h7 := L.sumFlatMap₀.gen_polyTime (l := fun x => List.range (choices (Ls x)).length)
    (f := fun x j => (List.range (A x).length).map fun k =>
      prod ((A x).getD k (const 0) :: (choices (Ls x)).getD j []))
    (by fun_prop)
    (by
      have hb1 : PolyTime fun q : (α × ℕ) × ℕ => ofExpr ((A q.1.1).getD q.2 (const 0)) := hb2
      simp only [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map, List.map_cons]
      fun_prop)
  lcertL [L.prodSumAux.step.gen, L.prodSumAux.step.pack, ofExpr_getD, getD_map_ofExprs]

omit [PolyTimeCertFOModel] [HasCode α] [HasCode W] in
theorem L.prodSumAux.step.isWrap (A : List (Expr W)) (Ls : List (List (Expr W))) :
    IsWrap fun π => L.prodSumAux.step.gen A Ls π := by
  wrap_unfold [L.prodSumAux.step.gen, L.prodSumAux.step.pack]

omit [PolyTimeCertFOModel] [HasCode α] [HasCode W] in
theorem prodSumAux.gen_drop_succ (Ls : List (List (Expr W))) {k : ℕ} (hk : k < Ls.length) :
    L.prodSumAux.gen (Ls.drop (Ls.length - (k + 1))) =
      L.prodSumAux.step.gen (Ls.getD (Ls.length - k - 1) []) (Ls.drop (Ls.length - k))
        (L.prodSumAux.gen (Ls.drop (Ls.length - k))) := by
  have h1 : Ls.length - (k + 1) < Ls.length := by omega
  rw [List.drop_eq_getElem_cons h1, L.prodSumAux.gen_cons,
    List.getD_eq_getElem _ _ (by omega)]
  have e1 : Ls.length - (k + 1) + 1 = Ls.length - k := by omega
  have e2 : Ls.length - k - 1 = Ls.length - (k + 1) := by omega
  simp only [e1, e2]

@[blueprint "uni:prodsum-prodsumaux-gen-poly-time"
  (statement := /-- \emph{Certificate of general distributivity, relative to the expansions.}
    If the first-order images of the lists of entries $\mathbf L_x$ and of the choice
    sequences of all suffixes of $\mathbf L_x$ (as a function of $x$ and the length of the
    dropped prefix) are polynomial-time, then the generator of general distributivity at
    $\mathbf L_x$ is polynomial-time. (The output contains these expansions, which are
    exponentially larger than $\mathbf L_x$ in general.) -/)]
theorem L.prodSumAux.gen_polyTime {Ls : α → List (List (Expr W))}
    (hLs : PolyTime fun x => (Ls x).map (List.map ofExpr))
    (hC : PolyTime fun p : α × ℕ => (choices ((Ls p.1).drop p.2)).map (List.map ofExpr)) :
    PolyTime fun x => L.prodSumAux.gen (Ls x) := by
  have hn : PolyTime fun x => (Ls x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((Ls x).map (List.map ofExpr)).length)
  have hLs2 := polyTime_pre (W := W) hLs
  have hn2 := polyTime_pre (W := W) hn
  have hA : PolyTime fun p : (α × ℕ) × List (FStep W) =>
      ((Ls p.1.1).getD ((Ls p.1.1).length - p.1.2 - 1) []).map ofExpr := by
    simp only [getD_map_ofExprs]
    fun_prop
  have hD : PolyTime fun p : (α × ℕ) × List (FStep W) =>
      ((Ls p.1.1).drop ((Ls p.1.1).length - p.1.2)).map (List.map ofExpr) := by
    simp only [List.map_drop]
    fun_prop
  have hCD : PolyTime fun p : (α × ℕ) × List (FStep W) =>
      (choices ((Ls p.1.1).drop ((Ls p.1.1).length - p.1.2))).map (List.map ofExpr) :=
    PolyTime.comp (g := fun p : (α × ℕ) × List (FStep W) =>
      (p.1.1, (Ls p.1.1).length - p.1.2)) hC (by fun_prop)
  have hT := L.prodSumAux.step.gen_polyTime hA hD hCD
    (π := fun p : (α × ℕ) × List (FStep W) => p.2) (by fun_prop)
  have h := natRecWrapS (f := fun x k => L.prodSumAux.gen ((Ls x).drop ((Ls x).length - k)))
    (b := fun _ => L.prodSumAux.gen [])
    (S := fun x k π => if k < (Ls x).length then
      L.prodSumAux.step.gen ((Ls x).getD ((Ls x).length - k - 1) [])
        ((Ls x).drop ((Ls x).length - k)) π else π)
    (n := fun x => (Ls x).length) (fun x => by simp)
    (fun x k => by
      by_cases hk : k < (Ls x).length
      · simp only [hk, ite_true]
        exact prodSumAux.gen_drop_succ (Ls x) hk
      · simp only [hk, ite_false]
        rw [show (Ls x).length - (k + 1) = (Ls x).length - k by omega])
    (fun x k => IsWrap.ite (L.prodSumAux.step.isWrap _ _) IsWrap.id) (by fun_prop)
    (PolyTime.ite (by fun_prop) hT (by fun_prop)) hn
  simpa using h

@[blueprint "uni:prodsum-prodsum-gen-poly-time"
  (statement := /-- \emph{Certificate of the generator of \texttt{prod\_sum}}, for factors and
    entries indexed by numbers: if the list of factors, the lists $\Lambda_i$, the first-order
    images of the entries and of the choice sequences of all suffixes of the lists of entries
    are polynomial-time, so is the generator. -/)]
theorem L.prodSum.gen_polyTime {l : α → List ℕ} {Λ : α → ℕ → List ℕ} {a : α → ℕ → ℕ → Expr W}
    (hl : PolyTime l) (hΛ : PolyTime fun p : α × ℕ => Λ p.1 p.2)
    (ha : PolyTime fun p : α × ℕ × ℕ => ofExpr (a p.1 p.2.1 p.2.2))
    (hC : PolyTime fun p : α × ℕ =>
      (choices (((l p.1).map fun i => (Λ p.1 i).map (a p.1 i)).drop p.2)).map
        (List.map ofExpr)) :
    PolyTime fun x => L.prodSum.gen (l x) (Λ x) (a x) := by
  have ha' : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (a q.1.1 q.1.2 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) ha (by fun_prop)
  have hLs : PolyTime fun x => ((l x).map fun i => (Λ x i).map (a x i)).map (List.map ofExpr) := by
    simpa [List.map_map, Function.comp_def] using (by fun_prop : PolyTime fun x =>
      (l x).map fun i => (Λ x i).map fun β => ofExpr (a x i β))
  exact L.prodSumAux.gen_polyTime hLs hC

/-- The generator of the finite-type form, written with its two data lists: the lists of the
entries of the factors and the list of the terms in the order of the enumeration. -/
theorem L.prodSumPiFinset.gen_polyTime_of_lists {Ls : α → List (List (Expr W))}
    {Tr : α → List (Expr W)} (hLs : PolyTime fun x => (Ls x).map (List.map ofExpr))
    (hTr : PolyTime fun x => (Tr x).map ofExpr)
    (hC : PolyTime fun p : α × ℕ => (choices ((Ls p.1).drop p.2)).map (List.map ofExpr)) :
    PolyTime fun x => L.eqTrans₀.gen (prod ((Ls x).map sum)) (sum ((choices (Ls x)).map prod))
      (sum (Tr x)) (L.prodSumAux.gen (Ls x))
      (L.sumPerm₀.gen ((choices (Ls x)).map prod) (Tr x)) := by
  have hC0 : PolyTime fun x => (choices (Ls x)).map (List.map ofExpr) := by
    simpa using PolyTime.comp (g := fun x => (x, 0)) hC (by fun_prop)
  have hP : PolyTime fun x => ((choices (Ls x)).map prod).map ofExpr := by
    simpa [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x => ((choices (Ls x)).map (List.map ofExpr)).map FExpr.prod)
  have hS : PolyTime fun x => ((Ls x).map sum).map ofExpr := by
    simpa [List.map_map, Function.comp_def, ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x => ((Ls x).map (List.map ofExpr)).map FExpr.sum)
  have h1 := L.prodSumAux.gen_polyTime hLs hC
  have h2 := L.sumPerm₀.gen_polyTime hP hTr
  refine L.eqTrans₀.gen_polyTime ?_ ?_ ?_ h1 h2
  · simpa only [ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x => FExpr.prod (((Ls x).map sum).map ofExpr))
  · simpa only [ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x => FExpr.sum (((choices (Ls x)).map prod).map ofExpr))
  · simpa only [ofExpr, ofExprList_eq_map] using
      (by fun_prop : PolyTime fun x => FExpr.sum ((Tr x).map ofExpr))

open _root_.TC0SubExp.Certified in
@[blueprint "uni:prodsum-prodsumpifinset-gen-poly-time"
  (statement := /-- \emph{Certificate of the generator of \texttt{prod\_sum\_piFinset}}: for a
    finite type of factors and families $t_x$, $a_x$, if the first-order images of the lists of
    the entries of the factors, of the terms in the order of the enumeration of $\prod_it_i$,
    and of the choice sequences of all suffixes of the lists of entries are polynomial-time,
    so is the generator. -/)]
theorem L.prodSumPiFinset.gen_polyTime {ι : Type} [Fintype ι] [FinEnum ι] [DecidableEq ι]
    {κ : ι → Type} {t : α → ∀ i, Finset (κ i)} [∀ x, FinEnum ↥(Fintype.piFinset (t x))]
    {a : α → ∀ i, κ i → Expr W}
    (hLs : PolyTime fun x =>
      ((enum ι).map fun i => ((t x i).toList.map (a x i))).map (List.map ofExpr))
    (hTr : PolyTime fun x => ((enum ↥(Fintype.piFinset (t x))).map fun f =>
      prod ((enum ι).map fun i => a x i (f.1 i))).map ofExpr)
    (hC : PolyTime fun p : α × ℕ =>
      (choices (((enum ι).map fun i => ((t p.1 i).toList.map (a p.1 i))).drop p.2)).map
        (List.map ofExpr)) :
    PolyTime fun x => L.prodSumPiFinset.gen (t x) (a x) := by
  have h := L.prodSumPiFinset.gen_polyTime_of_lists hLs hTr hC
  simp only [List.map_map, Function.comp_def] at h
  exact h

end Certs

end Cert

end TC0SubExp
