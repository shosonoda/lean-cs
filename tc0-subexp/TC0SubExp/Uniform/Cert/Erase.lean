import TC0SubExp.Uniform.Cert.View
import TC0SubExp.Uniform.Cert.DerivedCert

/-!
# The erasure tactic and the certificates of the view functions (stage U5, part VT)

A certificate of a semantic generator is about the erasure `π.map (FStep.map Fin.val)` of its
list of steps, as a function of first-order views (`Uniform/Cert/View.lean`). This module
gives the tools of that form:

* `Cert.cutListF_map`: the first-order cut of a list commutes with renaming (the only
  recursive tool of the derived rules of `Uniform/Cert/Derived.lean`);
* the certificates (`fun_prop`) of the first-order functions of the views: `blockVarsN`,
  `termOf`, `toF`, `TView.mulTerm`, `TView.mul`;
* the tactic `erase_simp [lemmas]`: the simp set of the erasure (the equations of the
  renamings and of the first-order forms on the constructors, never the definitions themselves,
  which unfold to a `match` on variables), the generators of the derived rules with their
  packs, the bridge of the cut of a list, and the list lemmas that the unfolding needs.

The form of a certificate: the
typed data are given with first-order functions and equations (`view (D x) = v x`), the views
are polynomial-time and well formed; the proof is
`erase_simp [X.gen, X.pack, view equations]`, a second `simp only` with the reindexing lemmas
(`map_finRange_eq_range`, `dite_eq_ite`, the equations of the data), then `fun_prop`.
-/

namespace TC0SubExp

open CertFO

universe u v

namespace Cert

/-- The first-order cut of a list commutes with renaming. -/
@[blueprint "uni:erase-cutlist-f-map"
  (statement := /-- The generator of the cut of a list on first-order data commutes with the
    renaming of the variables: the renamed list of steps is the generator on the renamed
    data. -/)]
theorem cutListF_map {V : Type u} {W : Type v} (f : V → W) (Γ Δ : List (FAtom V)) :
    ∀ (zs : List (FAtom V × List (FStep V))) (π : List (FStep V)),
      (cutListF Γ Δ zs π).map (FStep.map f) =
        cutListF (Γ.map (FAtom.map f)) (Δ.map (FAtom.map f))
          (zs.map fun z => (z.1.map f, z.2.map (FStep.map f))) (π.map (FStep.map f))
  | [], π => rfl
  | z :: zs, π => by
    rw [cutListF, cutListF_map f Γ Δ zs]
    simp [cutListF, FStep.map, FJudgement.map, List.map_map, Function.comp_def]

end Cert

namespace CertFO

/-! ### Certificates of the first-order functions of the views -/

section ViewCerts

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[fun_prop, blueprint "uni:erase-block-vars-n-poly-time"
  (statement := /-- The list of the variables of a block of a layout view is a polynomial-time
    function of the view and the block. -/)]
theorem blockVarsN_polyTime {ℓ : α → LView} {j : α → ℕ} (hℓ : PolyTime ℓ) (hj : PolyTime j) :
    PolyTime fun x => (ℓ x).blockVarsN (j x) := by
  unfold LView.blockVarsN
  exact PolyTime.filter (p := fun x y => decide ((ℓ x).2.getD y 0 = j x)) (by fun_prop)
    (by fun_prop)

@[fun_prop, blueprint "uni:erase-term-of-poly-time"
  (statement := /-- The first-order expression of a term of a view is a polynomial-time
    function of the layout view and the term. -/)]
theorem termOf_polyTime {ℓ : α → LView} {a : α → ℤ × List (List ℤ)} (hℓ : PolyTime ℓ)
    (ha : PolyTime a) : PolyTime fun x => termOf (ℓ x) (a x) := by
  unfold termOf
  fun_prop

@[fun_prop, blueprint "uni:erase-to-f-poly-time"
  (statement := /-- The first-order expression of a view is a polynomial-time function of the
    layout view and the terms view. -/)]
theorem toF_polyTime {ℓ : α → LView} {t : α → TView} (hℓ : PolyTime ℓ) (ht : PolyTime t) :
    PolyTime fun x => toF (ℓ x) (t x) := by
  unfold toF
  fun_prop

@[fun_prop, blueprint "uni:erase-mul-term-poly-time"
  (statement := /-- The product of two terms of views is polynomial-time. -/)]
theorem mulTerm_polyTime {a b : α → ℤ × List (List ℤ)} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => TView.mulTerm (a x) (b x) := by
  unfold TView.mulTerm
  fun_prop

@[fun_prop, blueprint "uni:erase-tview-mul-poly-time"
  (statement := /-- The view of the product of two representations is a polynomial-time
    function of the two views. -/)]
theorem tviewMul_polyTime {t t' : α → TView} (ht : PolyTime t) (ht' : PolyTime t') :
    PolyTime fun x => TView.mul (t x) (t' x) := by
  unfold TView.mul
  simp only [SProd.sprod, List.product, List.map_flatMap, List.map_map, Function.comp_def]
  fun_prop

end ViewCerts

end CertFO

/-- `erase_simp [lemmas]` rewrites the erasure `π.map (FStep.map Fin.val)` of a list of steps
built by the generators of the derived rules into first-order constructors applied to the
first-order images of the data: the given lemmas (the generator and its pack, the image
equations of the views), the generators of `Uniform/Cert/Derived.lean` with their packs, the
bridge of the cut of a list and its naturality, the equations of the renamings and of the
first-order forms on the constructors, and the list lemmas of the unfolding. It is a
`simp only` (it fails if nothing is rewritten); the goal is then closed by reindexing
(`map_finRange_eq_range`, `dite_eq_ite`, the equations of the typed data) and `fun_prop`. -/
macro "erase_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$ts,*, Cert.L.eqRefl.gen, Cert.L.eqRefl.pack, Cert.L.eqSymm.gen,
      Cert.L.eqSymm.pack, Cert.L.eqTrans.gen, Cert.L.eqTrans.pack, Cert.L.congrNeg.gen,
      Cert.L.congrNeg.pack, Cert.L.congrAdd.gen, Cert.L.congrAdd.pack, Cert.L.congrMul.gen,
      Cert.L.congrMul.pack, Cert.L.congrSumMap.gen, Cert.L.congrSumMap.pack,
      Cert.L.congrProdMap.gen, Cert.L.congrProdMap.pack, Cert.L.ttEq.gen, Cert.L.ttEq.pack,
      Cert.L.nonnegOfEq.gen, Cert.L.nonnegOfEq.pack, Cert.L.addNonneg.gen,
      Cert.L.addNonneg.pack, Cert.L.eqZeroOfAddEqZero.gen, Cert.L.eqZeroOfAddEqZero.pack,
      Cert.L.mulEqZero.gen, Cert.L.mulEqZero.pack, Cert.L.eqZeroOfMulSelf.gen,
      Cert.L.eqZeroOfMulSelf.pack, Cert.L.eqZeroOfConstMul.gen, Cert.L.eqZeroOfConstMul.pack,
      Cert.L.casesLit.gen, Cert.L.casesLit.pack, Cert.L.axMp.gen, Cert.L.axMp.pack,
      Cert.L.mpList.gen, Cert.L.mpList.pack, Cert.L.axCtx.gen, Cert.L.axCtx.pack,
      Cert.L.cutList.gen_eq, Cert.L.chainList.gen_eq, Cert.cutListF_map,
      List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.nil_append,
      Cert.zip_zipWith_map, CertFO.FJudgement.map, CertFO.ofJ, CertFO.ofExpr,
      CertFO.FExpr.map, CertFO.FExpr.mapList_eq_map, CertFO.ofExprList_eq_map,
      CertFO.FAxiom.map.eq_1, CertFO.FAxiom.map.eq_2, CertFO.FAxiom.map.eq_3,
      CertFO.FAxiom.map.eq_4, CertFO.FAxiom.map.eq_5, CertFO.FAxiom.map.eq_6,
      CertFO.FAxiom.map.eq_7, CertFO.FAxiom.map.eq_8, CertFO.FAxiom.map.eq_9,
      CertFO.FAxiom.map.eq_10, CertFO.FAxiom.map.eq_11, CertFO.FAxiom.map.eq_12,
      CertFO.FAxiom.map.eq_13, CertFO.FAxiom.map.eq_14, CertFO.FAxiom.map.eq_15,
      CertFO.FAxiom.map.eq_16, CertFO.FAxiom.map.eq_17, CertFO.FAxiom.map.eq_18,
      CertFO.FAxiom.map.eq_19, CertFO.FAxiom.map.eq_20, CertFO.FAxiom.map.eq_21,
      CertFO.FAxiom.map.eq_22, CertFO.FAxiom.map.eq_23, CertFO.FAxiom.map.eq_24,
      CertFO.ofAxiom.eq_1, CertFO.ofAxiom.eq_2, CertFO.ofAxiom.eq_3, CertFO.ofAxiom.eq_4,
      CertFO.ofAxiom.eq_5, CertFO.ofAxiom.eq_6, CertFO.ofAxiom.eq_7, CertFO.ofAxiom.eq_8,
      CertFO.ofAxiom.eq_9, CertFO.ofAxiom.eq_10, CertFO.ofAxiom.eq_11, CertFO.ofAxiom.eq_12,
      CertFO.ofAxiom.eq_13, CertFO.ofAxiom.eq_14, CertFO.ofAxiom.eq_15,
      CertFO.ofAxiom.eq_16, CertFO.ofAxiom.eq_17, CertFO.ofAxiom.eq_18,
      CertFO.ofAxiom.eq_19, CertFO.ofAxiom.eq_20, CertFO.ofAxiom.eq_21,
      CertFO.ofAxiom.eq_22, CertFO.ofAxiom.eq_23, CertFO.ofAxiom.eq_24,
      CertFO.FAtom.map.eq_1, CertFO.FAtom.map.eq_2, CertFO.FAtom.map.eq_3,
      CertFO.ofAtom.eq_1, CertFO.ofAtom.eq_2, CertFO.ofAtom.eq_3,
      CertFO.FStep.map.eq_1, CertFO.FStep.map.eq_2, CertFO.FStep.map.eq_3,
      CertFO.FStep.map.eq_4])

end TC0SubExp
