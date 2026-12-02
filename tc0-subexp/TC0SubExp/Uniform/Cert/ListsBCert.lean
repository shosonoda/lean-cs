import TC0SubExp.Uniform.Cert.ListsB
import TC0SubExp.Uniform.Cert.ListsACert

/-!
# Certificates of the generators of the rules for sums and products, part B (stage U5, part L)

The generators of `Uniform/Cert/ListsB.lean` are polynomial-time functions of the first-order
images of their data in every `PolyTimeCertFOModel`, with the conventions of
`Uniform/Cert/ListsACert.lean` (`lcertL`, the simp set `lcert_unfold`, recursions by
`prefixRec_polyTime`). A rule that is an instance of a rule for a kind has the certificate of
that rule.
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

attribute [lcert_unfold] Example.L.eqZeroOfAddSelf.gen Example.L.eqZeroOfAddSelf.pack
  Example.L.mulZero.gen Example.L.mulZero.pack Example.L.mulSum.base.pack
  Example.L.mulSum.step.gen Example.L.mulSum.step.pack
  Example.depthList_nil_le L.negAddCancel.gen L.negAddCancel.pack L.subEqZeroOfEq.gen
  L.subEqZeroOfEq.pack L.eqOfSubEqZero.gen L.eqOfSubEqZero.pack L.eqNegOfAddEqZero.gen
  L.eqNegOfAddEqZero.pack L.eqSubOfAddEq.gen L.eqSubOfAddEq.pack L.addEqOfEqSub.gen
  L.addEqOfEqSub.pack L.mulZero.gen L.mulZero.pack L.zeroMul.gen L.zeroMul.pack L.mulNeg.gen
  L.mulNeg.pack L.negMul.gen L.negMul.pack L.eqOfConstMulEq.gen L.eqOfConstMulEq.pack
  L.mulSum.gen L.mulSum.pack L.sumMul.gen L.sumMul.pack L.sumConstMul.gen L.sumConstMul.pack
  L.sumMulConst.gen L.sumMulConst.pack L.zeroAdd.gen L.sumNeg.gen L.sumNeg.pack L.sumZero.gen

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-! ### Three rules of `Cert/Examples.lean` -/

@[blueprint "uni:example-addself-gen-poly-time"
  (statement := /-- The generator of $x+x=x\vdash x=\underline0$ is polynomial-time in the
    first-order image of $x$ and the list of the premise. -/)]
theorem Example.L.eqZeroOfAddSelf.gen_polyTime {x₀ : α → Expr W} {π : α → List (FStep W)}
    (hx : PolyTime fun x => ofExpr (x₀ x)) (hπ : PolyTime π) :
    PolyTime fun x => Example.L.eqZeroOfAddSelf.gen (x₀ x) (π x) := by
  lcertL [Example.L.eqZeroOfAddSelf.gen]

@[blueprint "uni:example-mulzero-gen-poly-time"
  (statement := /-- The generator of $a\cdot\underline0=\underline0$ is polynomial-time in the
    first-order image of $a$. -/)]
theorem Example.L.mulZero.gen_polyTime {a : α → Expr W} (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => Example.L.mulZero.gen (a x) := by
  lcertL [Example.L.mulZero.gen]

theorem Example.L.mulSum.step.gen_polyTime {a : α → Expr W} {bs : α → List (Expr W)}
    {b : α → Expr W} {π : α → List (FStep W)} (ha : PolyTime fun x => ofExpr (a x))
    (hbs : PolyTime fun x => (bs x).map ofExpr) (hb : PolyTime fun x => ofExpr (b x))
    (hπ : PolyTime π) :
    PolyTime fun x => Example.L.mulSum.step.gen (a x) (bs x) (b x) (π x) := by
  have h1 := map_ofExpr_polyTime (F := fun x e => (ofExpr (a x)).mul e) hbs
    (by have := polyTime_fst (β := FExpr W) ha; fun_prop)
  lcertL [Example.L.mulSum.step.gen]

omit [PolyTimeCertFOModel] in
theorem Example.L.mulSum.step.isWrap {V : Type} [DecidableEq V] (a : Expr V)
    (bs : List (Expr V)) (b : Expr V) :
    IsWrap fun π => Example.L.mulSum.step.gen a bs b π := by
  wrap_unfold [Example.L.mulSum.step.gen]

@[blueprint "uni:example-mulsum-gen-poly-time"
  (statement := /-- The generator of scalar distributivity without context is polynomial-time
    in the first-order images of its data. -/)]
theorem Example.L.mulSum.gen_polyTime {a : α → Expr W} {bs : α → List (Expr W)}
    (ha : PolyTime fun x => ofExpr (a x)) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => Example.L.mulSum.gen (a x) (bs x) :=
  prefixRec_polyTime ofExpr (const 0) (fun _ _ _ => Example.L.mulSum.gen_snoc _ _ _)
    (fun _ _ _ => Example.L.mulSum.step.isWrap _ _ _)
    (by lcertL [Example.L.mulSum.gen, Example.L.mulSum.genR, List.reverse_nil])
    (Example.L.mulSum.step.gen_polyTime (polyTime_pre ha) (img_take hbs)
      (img_getD (const 0) hbs) (by fun_prop)) hbs

@[blueprint "uni:example-summul-gen-poly-time"
  (statement := /-- The generator of right distributivity without context is polynomial-time
    in the first-order images of its data. -/)]
theorem Example.L.sumMul.gen_polyTime {as : α → List (Expr W)} {b : α → Expr W}
    (has : PolyTime fun x => (as x).map ofExpr) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => Example.L.sumMul.gen (as x) (b x) := by
  have h1 := Example.L.mulSum.gen_polyTime hb has
  have h2 := map_ofExpr_polyTime (F := fun x e => (ofExpr (b x)).mul e) has
    (by have := polyTime_fst (β := FExpr W) hb; fun_prop)
  have h3 := map_ofExpr_polyTime (F := fun x e => e.mul (ofExpr (b x))) has
    (by have := polyTime_fst (β := FExpr W) hb; fun_prop)
  have h4 := map_ofExpr_polyTime (l := as) (F := fun x e =>
    (FAtom.eq ((ofExpr (b x)).mul e) (e.mul (ofExpr (b x))),
      cutListF [] [FAtom.eq ((ofExpr (b x)).mul e) (e.mul (ofExpr (b x)))] []
        ([FStep.ax (FAxiom.mulComm (ofExpr (b x)) e)] ++
          [FStep.struct ⟨[], [FAtom.eq ((ofExpr (b x)).mul e) (e.mul (ofExpr (b x)))]⟩
            ⟨[], [FAtom.eq ((ofExpr (b x)).mul e) (e.mul (ofExpr (b x)))]⟩]))) has
    (by have := polyTime_fst (β := FExpr W) hb; fun_prop)
  have h5 := map_ofExpr_polyTime (l := as)
    (F := fun x e => FAtom.eq ((ofExpr (b x)).mul e) (e.mul (ofExpr (b x)))) has
    (by have := polyTime_fst (β := FExpr W) hb; fun_prop)
  lcertL [Example.L.sumMul.gen, Example.L.sumMul.pack]

/-! ### Sums and products of lists -/

@[blueprint "uni:sumnil-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_nil} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumNil.gen_polyTime {Γ : α → List (Atom W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) :
    PolyTime fun x => L.sumNil.gen (Γ x) :=
  Lists.L.bigNil.gen_polyTime .plus hΓ

@[blueprint "uni:prodnil-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_nil} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodNil.gen_polyTime {Γ : α → List (Atom W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) :
    PolyTime fun x => L.prodNil.gen (Γ x) :=
  Lists.L.bigNil.gen_polyTime .times hΓ

@[blueprint "uni:zeroadd-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{zero\_add} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.zeroAdd.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.zeroAdd.gen (Γ x) (a x) :=
  Lists.L.unitOp.gen_polyTime .plus hΓ ha

@[blueprint "uni:onemul-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{one\_mul} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.oneMul.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.oneMul.gen (Γ x) (a x) :=
  Lists.L.unitOp.gen_polyTime .times hΓ ha

@[blueprint "uni:sumsingleton-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_singleton} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumSingleton.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.sumSingleton.gen (Γ x) (a x) :=
  Lists.L.bigSingleton.gen_polyTime .plus hΓ ha

@[blueprint "uni:prodsingleton-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_singleton} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodSingleton.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.prodSingleton.gen (Γ x) (a x) :=
  Lists.L.bigSingleton.gen_polyTime .times hΓ ha

@[blueprint "uni:sumpair-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_pair} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumPair.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.sumPair.gen (Γ x) (a x) (b x) :=
  Lists.L.bigPair.gen_polyTime .plus hΓ ha hb

@[blueprint "uni:prodpair-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_pair} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodPair.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.prodPair.gen (Γ x) (a x) (b x) :=
  Lists.L.bigPair.gen_polyTime .times hΓ ha hb

@[blueprint "uni:sumcons-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_cons} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumCons.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W} {bs : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.sumCons.gen (Γ x) (a x) (bs x) :=
  Lists.L.bigCons.gen_polyTime .plus hΓ ha hbs

@[blueprint "uni:prodcons-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_cons} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodCons.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W} {bs : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.prodCons.gen (Γ x) (a x) (bs x) :=
  Lists.L.bigCons.gen_polyTime .times hΓ ha hbs

@[blueprint "uni:sumappend-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_append} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumAppend.gen_polyTime {Γ : α → List (Atom W)} {as bs : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (has : PolyTime fun x => (as x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.sumAppend.gen (Γ x) (as x) (bs x) :=
  Lists.L.bigAppend.gen_polyTime .plus hΓ has hbs

@[blueprint "uni:prodappend-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_append} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodAppend.gen_polyTime {Γ : α → List (Atom W)} {as bs : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (has : PolyTime fun x => (as x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.prodAppend.gen (Γ x) (as x) (bs x) :=
  Lists.L.bigAppend.gen_polyTime .times hΓ has hbs

@[blueprint "uni:sumflatten-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_flatten} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumFlatten.gen_polyTime {Γ : α → List (Atom W)} {ls : α → List (List (Expr W))}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hls : PolyTime fun x => (ls x).map (List.map
        ofExpr)) :
    PolyTime fun x => L.sumFlatten.gen (Γ x) (ls x) :=
  Lists.L.bigFlatten.gen_polyTime .plus hΓ hls

@[blueprint "uni:prodflatten-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_flatten} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodFlatten.gen_polyTime {Γ : α → List (Atom W)} {ls : α → List (List (Expr W))}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hls : PolyTime fun x => (ls x).map (List.map
        ofExpr)) :
    PolyTime fun x => L.prodFlatten.gen (Γ x) (ls x) :=
  Lists.L.bigFlatten.gen_polyTime .times hΓ hls

@[blueprint "uni:sumflatmap-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_flatMap} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumFlatMap.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {f : α → ℕ → List (Expr
    W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (hf : PolyTime fun p : α × ℕ => (f p.1 p.2).map ofExpr) :
    PolyTime fun x => L.sumFlatMap.gen (Γ x) (l x) (f x) :=
  Lists.L.bigFlatMap.gen_polyTime .plus hΓ hl hf

@[blueprint "uni:prodflatmap-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_flatMap} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodFlatMap.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {f : α → ℕ → List
    (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (hf : PolyTime fun p : α × ℕ => (f p.1 p.2).map ofExpr) :
    PolyTime fun x => L.prodFlatMap.gen (Γ x) (l x) (f x) :=
  Lists.L.bigFlatMap.gen_polyTime .times hΓ hl hf

@[blueprint "uni:sumzero-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_zero} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumZero.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {a : α → ℕ → Expr W} {π :
    α → ℕ → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => L.sumZero.gen (Γ x) (l x) (a x) (π x) :=
  Lists.L.bigUnit.gen_polyTime .plus hΓ hl ha hπ

@[blueprint "uni:prodone-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_one} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodOne.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {a : α → ℕ → Expr W} {π :
    α → ℕ → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) :
    PolyTime fun x => L.prodOne.gen (Γ x) (l x) (a x) (π x) :=
  Lists.L.bigUnit.gen_polyTime .times hΓ hl ha hπ

/-! ### Ring consequences under a context -/

@[blueprint "uni:negaddcancel-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{neg\_add\_cancel} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.negAddCancel.gen_polyTime {Γ : α → List (Atom W)} {b : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.negAddCancel.gen (Γ x) (b x) := by
  lcertL [L.negAddCancel.gen]

@[blueprint "uni:subeqzeroofeq-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sub\_eq\_zero\_of\_eq} is polynomial-time in
      the
    first-order images of its data. -/)]
theorem L.subEqZeroOfEq.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W} {π : α → List
    (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hπ : PolyTime π) :
    PolyTime fun x => L.subEqZeroOfEq.gen (Γ x) (a x) (b x) (π x) := by
  lcertL [L.subEqZeroOfEq.gen]

@[blueprint "uni:eqofsubeqzero-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{eq\_of\_sub\_eq\_zero} is polynomial-time in
      the
    first-order images of its data. -/)]
theorem L.eqOfSubEqZero.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W} {π : α → List
    (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hπ : PolyTime π) :
    PolyTime fun x => L.eqOfSubEqZero.gen (Γ x) (a x) (b x) (π x) := by
  lcertL [L.eqOfSubEqZero.gen]

@[blueprint "uni:eqnegofaddeqzero-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{eq\_neg\_of\_add\_eq\_zero} is
      polynomial-time in the
    first-order images of its data. -/)]
theorem L.eqNegOfAddEqZero.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W} {π : α → List
    (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hπ : PolyTime π) :
    PolyTime fun x => L.eqNegOfAddEqZero.gen (Γ x) (a x) (b x) (π x) := by
  lcertL [L.eqNegOfAddEqZero.gen]

@[blueprint "uni:eqsubofaddeq-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{eq\_sub\_of\_add\_eq} is polynomial-time in
      the
    first-order images of its data. -/)]
theorem L.eqSubOfAddEq.gen_polyTime {Γ : α → List (Atom W)} {a b d : α → Expr W} {π : α → List
    (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hd : PolyTime fun x => ofExpr (d x))
    (hπ : PolyTime π) :
    PolyTime fun x => L.eqSubOfAddEq.gen (Γ x) (a x) (b x) (d x) (π x) := by
  lcertL [L.eqSubOfAddEq.gen]

@[blueprint "uni:addeqofeqsub-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{add\_eq\_of\_eq\_sub} is polynomial-time in
      the
    first-order images of its data. -/)]
theorem L.addEqOfEqSub.gen_polyTime {Γ : α → List (Atom W)} {a b d : α → Expr W} {π : α → List
    (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) (hd : PolyTime fun x => ofExpr (d x))
    (hπ : PolyTime π) :
    PolyTime fun x => L.addEqOfEqSub.gen (Γ x) (a x) (b x) (d x) (π x) := by
  lcertL [L.addEqOfEqSub.gen]

@[blueprint "uni:mulzero-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{mul\_zero} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.mulZero.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.mulZero.gen (Γ x) (a x) := by
  lcertL [L.mulZero.gen]

@[blueprint "uni:zeromul-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{zero\_mul} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.zeroMul.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.zeroMul.gen (Γ x) (a x) := by
  lcertL [L.zeroMul.gen]

@[blueprint "uni:mulneg-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{mul\_neg} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.mulNeg.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.mulNeg.gen (Γ x) (a x) (b x) := by
  lcertL [L.mulNeg.gen]

@[blueprint "uni:negmul-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{neg\_mul} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.negMul.gen_polyTime {Γ : α → List (Atom W)} {a b : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.negMul.gen (Γ x) (a x) (b x) := by
  lcertL [L.negMul.gen]

@[blueprint "uni:eqofconstmuleq-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{eq\_of\_const\_mul\_eq} is polynomial-time
      in the
    first-order images of its data. -/)]
theorem L.eqOfConstMulEq.gen_polyTime {Γ : α → List (Atom W)} {k : α → ℤ} {a b : α → Expr W} {π :
    α → List (FStep W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hk : PolyTime k)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hπ : PolyTime π) :
    PolyTime fun x => L.eqOfConstMulEq.gen (Γ x) (k x) (a x) (b x) (π x) := by
  lcertL [L.eqOfConstMulEq.gen]

@[blueprint "uni:mulsum-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{mul\_sum} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.mulSum.gen_polyTime {Γ : α → List (Atom W)} {a : α → Expr W} {bs : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (ha : PolyTime fun x => ofExpr (a x))
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.mulSum.gen (Γ x) (a x) (bs x) := by
  have h1 := Example.L.mulSum.gen_polyTime ha hbs
  have h2 := map_ofExpr_polyTime (F := fun x e => (ofExpr (a x)).mul e) hbs
    (by have := polyTime_fst (β := FExpr W) ha; fun_prop)
  lcertL [L.mulSum.gen]

@[blueprint "uni:summul-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_mul} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumMul.gen_polyTime {Γ : α → List (Atom W)} {as : α → List (Expr W)} {b : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (has : PolyTime fun x => (as x).map ofExpr)
    (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.sumMul.gen (Γ x) (as x) (b x) := by
  have h1 := Example.L.sumMul.gen_polyTime has hb
  have h2 := map_ofExpr_polyTime (F := fun x e => e.mul (ofExpr (b x))) has
    (by have := polyTime_fst (β := FExpr W) hb; fun_prop)
  lcertL [L.sumMul.gen]

@[blueprint "uni:sumconstmul-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_const\_mul} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumConstMul.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {a : α → Expr W} {b :
    α → ℕ → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2)) :
    PolyTime fun x => L.sumConstMul.gen (Γ x) (l x) (a x) (b x) := by
  have h1 : PolyTime fun x => Example.L.mulSum.gen (a x) ((l x).map (b x)) :=
    Example.L.mulSum.gen_polyTime (bs := fun x => (l x).map (b x)) ha
    (by simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => (l x).map fun i => ofExpr (b x i)))
  have ha' := polyTime_fst (β := ℕ) ha
  lcertL [L.sumConstMul.gen]

@[blueprint "uni:summulconst-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_mul\_const} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumMulConst.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {b : α → ℕ → Expr W}
    {a : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2)) (ha : PolyTime fun x => ofExpr (a x)) :
    PolyTime fun x => L.sumMulConst.gen (Γ x) (l x) (b x) (a x) := by
  have h1 : PolyTime fun x => Example.L.sumMul.gen ((l x).map (b x)) (a x) :=
    Example.L.sumMul.gen_polyTime (as := fun x => (l x).map (b x))
    (by simpa [List.map_map, Function.comp_def] using (by fun_prop :
      PolyTime fun x => (l x).map fun i => ofExpr (b x i))) ha
  have ha' := polyTime_fst (β := ℕ) ha
  lcertL [L.sumMulConst.gen]

@[blueprint "uni:sumperm-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_perm} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumPerm.gen_polyTime {Γ : α → List (Atom W)} {as bs : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (has : PolyTime fun x => (as x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.sumPerm.gen (Γ x) (as x) (bs x) :=
  Lists.L.bigPerm.gen_polyTime .plus hΓ has hbs

@[blueprint "uni:prodperm-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_perm} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodPerm.gen_polyTime {Γ : α → List (Atom W)} {as bs : α → List (Expr W)}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (has : PolyTime fun x => (as x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => L.prodPerm.gen (Γ x) (as x) (bs x) :=
  Lists.L.bigPerm.gen_polyTime .times hΓ has hbs

@[blueprint "uni:sumadd-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_add} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumAdd.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {a b : α → ℕ → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2)) :
    PolyTime fun x => L.sumAdd.gen (Γ x) (l x) (a x) (b x) :=
  Lists.L.bigOp.gen_polyTime .plus hΓ hl ha hb

@[blueprint "uni:prodmulprod-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_mul\_prod} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodMulProd.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {a b : α → ℕ → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2)) :
    PolyTime fun x => L.prodMulProd.gen (Γ x) (l x) (a x) (b x) :=
  Lists.L.bigOp.gen_polyTime .times hΓ hl ha hb

@[blueprint "uni:sumcomm-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_comm} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.sumComm.gen_polyTime {Γ : α → List (Atom W)} {l₁ l₂ : α → List ℕ} {a : α → ℕ → ℕ → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl₁ : PolyTime l₁)
    (hl₂ : PolyTime l₂) (ha : PolyTime fun p : α × ℕ × ℕ => ofExpr (a p.1 p.2.1 p.2.2)) :
    PolyTime fun x => L.sumComm.gen (Γ x) (l₁ x) (l₂ x) (a x) :=
  Lists.L.bigComm.gen_polyTime .plus hΓ hl₁ hl₂ ha

@[blueprint "uni:prodcomm-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{prod\_comm} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.prodComm.gen_polyTime {Γ : α → List (Atom W)} {l₁ l₂ : α → List ℕ} {a : α → ℕ → ℕ → Expr
    W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl₁ : PolyTime l₁)
    (hl₂ : PolyTime l₂) (ha : PolyTime fun p : α × ℕ × ℕ => ofExpr (a p.1 p.2.1 p.2.2)) :
    PolyTime fun x => L.prodComm.gen (Γ x) (l₁ x) (l₂ x) (a x) :=
  Lists.L.bigComm.gen_polyTime .times hΓ hl₁ hl₂ ha

@[blueprint "uni:sumneg-gen-poly-time"
  (statement := /-- The generator of the rule \texttt{sum\_neg} is polynomial-time in the index
    list and the first-order images of the entries. -/)]
theorem L.sumNeg.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {a : α → ℕ → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2)) :
    PolyTime fun x => L.sumNeg.gen (Γ x) (l x) (a x) := by
  have h1 := Lists.L.bigOp.gen_polyTime .plus (b := fun x i => neg (a x i)) hΓ hl ha
    (by simpa only [ofExpr] using (by fun_prop : PolyTime fun p : α × ℕ =>
      FExpr.neg (ofExpr (a p.1 p.2))))
  have hΓ' := polyTime_fst (β := ℕ) hΓ
  lcertL [L.sumNeg.gen]

end Certs

end Cert

end TC0SubExp
