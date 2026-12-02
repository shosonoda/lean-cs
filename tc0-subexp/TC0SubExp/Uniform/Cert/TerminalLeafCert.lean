import TC0SubExp.Uniform.Cert.TerminalLeaf
import TC0SubExp.Uniform.Cert.TerminalOrbCert

/-!
# Certificates of the generators of the terminal expansion of a leaf (stage U5, part MT)

The generators of `Uniform/Cert/TerminalLeaf.lean` in list form are polynomial-time in the
first-order images of their data (generic `W`, as in `Uniform/Cert/ProdSumCert.lean`); the
semantic generators are the list forms at the data renamed along `θ`, so their certificates
are these, with the images given by first-order functions.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO
open _root_.TC0SubExp.Cert.Expr

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

@[blueprint "uni:mt-tab-const0-gen-poly-time"
  (statement := /-- The generator of \texttt{tab\_const0} is polynomial-time in the variables,
    the tabulated table and the constant. -/)]
theorem L.tabConst₀.gen_polyTime {xs : α → List W} {f : α → List Bool → ℤ} {k : α → ℤ}
    (hxs : PolyTime xs) (hf : PolyTime fun x => tabulate (xs x).length (f x))
    (hk : PolyTime k) : PolyTime fun x => Cert.L.tabConst₀.gen (xs x) (f x) (k x) := by
  simp only [Cert.L.tabConst₀.gen, Cert.L.tabConst₀.pack]
  exact Cert.L.tabConst.gen_polyTime (Γ := fun _ => []) (by fun_prop) hxs hf hk

@[blueprint "uni:mt-prod-eq-zero0-gen-poly-time"
  (statement := /-- The generator of \texttt{prod\_eq\_zero0} is polynomial-time in the images
    of its data and the list of the premise. -/)]
theorem L.prodEqZero₀.gen_polyTime {l₁ l₂ : α → List (Expr W)} {e : α → Expr W}
    {π : α → List (FStep W)} (h₁ : PolyTime fun x => (l₁ x).map ofExpr)
    (h₂ : PolyTime fun x => (l₂ x).map ofExpr) (he : PolyTime fun x => ofExpr (e x))
    (hπ : PolyTime π) :
    PolyTime fun x => Cert.L.prodEqZero₀.gen (l₁ x) (l₂ x) (e x) (π x) := by
  have h₃ : PolyTime fun x => (e x :: l₂ x).map ofExpr := by
    simp only [List.map_cons]; fun_prop
  have a1 := Cert.L.prodAppend₀.gen_polyTime h₁ h₃
  have a2 := L.prodCons₀.gen_polyTime he h₂
  have i2 : PolyTime fun x => ofExpr (prod (l₂ x)) := by
    simp only [ofExpr, ofExprList_eq_map]; fun_prop
  have i1 : PolyTime fun x => ofExpr (prod (l₁ x)) := by
    simp only [ofExpr, ofExprList_eq_map]; fun_prop
  have i0 : PolyTime fun _ : α => ofExpr (const 0 : Expr W) := by simp only [ofExpr]; fun_prop
  have a4 := L.zeroMul₀.gen_polyTime i2
  have a7 := L.mulZero₀.gen_polyTime i1
  lcertL [Cert.L.prodEqZero₀.gen, Cert.L.prodEqZero₀.pack]

@[blueprint "uni:mt-scalar-shuffle0-gen-poly-time"
  (statement := /-- The generator of \texttt{scalar\_shuffle0} is polynomial-time in the images
    of its data. -/)]
theorem L.scalarShuffle₀.gen_polyTime {Φ F R : α → Expr W} {a b : α → ℤ}
    {π : α → List (FStep W)} (hΦ : PolyTime fun x => ofExpr (Φ x))
    (hF : PolyTime fun x => ofExpr (F x)) (hR : PolyTime fun x => ofExpr (R x))
    (ha : PolyTime a) (hb : PolyTime b) (hπ : PolyTime π) :
    PolyTime fun x => Cert.L.scalarShuffle₀.gen (Φ x) (F x) (R x) (a x) (b x) (π x) := by
  have ia : PolyTime fun x => ofExpr (const (a x) : Expr W) := by simp only [ofExpr]; fun_prop
  have ib : PolyTime fun x => ofExpr (const (b x) : Expr W) := by simp only [ofExpr]; fun_prop
  have iab : PolyTime fun x => ofExpr (const (a x * b x) : Expr W) := by
    simp only [ofExpr]; fun_prop
  have s1 := L.mulAssoc₀.gen_polyTime ia ib hF
  have s4 := L.mulAssoc₀.gen_polyTime hΦ iab hF
  have s5 := L.mulComm₀.gen_polyTime hΦ iab
  have s6 := L.mulAssoc₀.gen_polyTime iab hΦ hF
  lcertL [Cert.L.scalarShuffle₀.gen, Cert.L.scalarShuffle₀.pack]

@[blueprint "uni:mt-phi-list-gen-poly-time"
  (statement := /-- The generator of the regrouping by blocks, list form, is polynomial-time in
    the images of its lists. -/)]
theorem L.phiList.gen_polyTime {ps : α → List (Expr W)} {bs : α → List (List (Expr W))}
    (hps : PolyTime fun x => (ps x).map ofExpr)
    (hbs : PolyTime fun x => (bs x).map (List.map ofExpr)) :
    PolyTime fun x => L.phiList.gen (ps x) (bs x) := by
  have hbs1 := polyTime_fst (β := ℕ) hbs
  have hbD : PolyTime fun p : α × ℕ => ((bs p.1).getD p.2 []).map ofExpr := by
    simp only [getD_map_ofExprs]; fun_prop
  have hn : PolyTime fun x => (bs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((bs x).map (List.map ofExpr)).length)
  have hflat : PolyTime fun x =>
      ((List.range (bs x).length).flatMap fun j => (bs x).getD j []).map ofExpr := by
    simp only [List.map_flatMap]; fun_prop
  have h1 := L.prodPerm₀.gen_polyTime hps hflat
  have h2 := L.prodFlatMap₀.gen_polyTime (l := fun x => List.range (bs x).length)
    (f := fun x j => (bs x).getD j []) (by fun_prop) hbD
  have iA : PolyTime fun x => ofExpr (prod (ps x)) := by
    simp only [ofExpr, ofExprList_eq_map]; fun_prop
  have iF : PolyTime fun x =>
      ofExpr (prod ((List.range (bs x).length).flatMap fun j => (bs x).getD j [])) := by
    simp only [ofExpr, ofExprList_eq_map]; fun_prop
  have iB : PolyTime fun x =>
      ofExpr (prod ((List.range (bs x).length).map fun j => prod ((bs x).getD j []))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def, getD_map_ofExprs]
    fun_prop
  simp only [L.phiList.gen, L.phiList.pack]
  exact L.eqTrans₀.gen_polyTime iA iF iB h1 (L.eqSymm₀.gen_polyTime iB iF h2)

@[blueprint "uni:mt-leaf-zero-list-gen-poly-time"
  (statement := /-- The generator of a leaf without records, list form, is polynomial-time in
    the images of its data. -/)]
theorem L.leafZeroList.gen_polyTime {Φ : α → Expr W} {g : α → ℤ}
    {l₁ l₂ : α → List (Expr W)} {xs : α → List W} {f : α → List Bool → ℤ}
    (hΦ : PolyTime fun x => ofExpr (Φ x)) (hg : PolyTime g)
    (h₁ : PolyTime fun x => (l₁ x).map ofExpr) (h₂ : PolyTime fun x => (l₂ x).map ofExpr)
    (hxs : PolyTime xs) (hf : PolyTime fun x => tabulate (xs x).length (f x)) :
    PolyTime fun x => L.leafZeroList.gen (Φ x) (g x) (l₁ x) (xs x) (f x) (l₂ x) := by
  have i0 : PolyTime fun _ : α => ofExpr (const 0 : Expr W) := by simp only [ofExpr]; fun_prop
  have ie : PolyTime fun x => ofExpr (tab (xs x) (f x)) := by simp only [ofExpr]; fun_prop
  have z1 := L.tabConst₀.gen_polyTime hxs hf (k := fun _ : α => (0 : ℤ)) (by fun_prop)
  have z2 := L.prodEqZero₀.gen_polyTime h₁ h₂ ie z1
  have ig : PolyTime fun x => ofExpr (const (g x) : Expr W) := by simp only [ofExpr]; fun_prop
  have z4 := L.mulZero₀.gen_polyTime ig
  have z6 := L.mulZero₀.gen_polyTime hΦ
  lcertL [L.leafZeroList.gen, L.leafZeroList.pack]

end Certs

end Certified

end TC0SubExp
