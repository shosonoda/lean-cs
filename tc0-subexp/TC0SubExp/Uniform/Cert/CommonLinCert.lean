import TC0SubExp.Uniform.Cert.CommonLin
import TC0SubExp.Uniform.Cert.ListsBCert

/-!
# Certificates of the generators of linear combinations (stage U5, parts M)

The generators of `Uniform/Cert/CommonLin.lean` are polynomial-time functions of the
first-order images of their data in every `PolyTimeCertFOModel`, with the conventions of
`Uniform/Cert/ListsACert.lean`: an expression through `PolyTime fun x => ofExpr (a x)`, a
context through the images of its atoms, an integer directly, and a family indexed by numbers
(`ι = ℕ`) through its entries as a function of the pair (or the triple, for a matrix).

* Generators whose certificate is one `lcertL` call are put in the simp set `lcert_unfold`.
* `mulSumAssoc`, `sumMulSumAssoc`, `lincombComp`, the generators of the step of the
  prefix-basis induction and `commonZero` call boxes of the list layer with compound data
  (the recursive `Example.mulSum` inside `sumConstMul`, `Example.sumMul` inside
  `sumMulConst`, `sumComm`); they are boxes themselves: not unfolded, certified with the
  callee certificates instantiated by `have`, and reused by their callers.
* `chainLevels` (a recursion on the level) is certified through its closed form: the lists of
  the levels `0, …, j` followed by the main list.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO

namespace Lin

attribute [lcert_unfold] L.hypEq.gen L.hypEq.pack L.mulRot.gen L.mulRot.pack
  L.mulLeftComm'.gen L.mulLeftComm'.pack

/-- The closed form of the generator of `chain_levels`: the lists of the levels `0, …, j`, in
this order, followed by the main list. -/
theorem L.chainLevels.gen_eq {V : Type*} [DecidableEq V] (G : Judgement V)
    (Zs : ℕ → List (Judgement V × List (FStep V))) :
    ∀ (j : ℕ) (π : List (FStep V)), L.chainLevels.gen G Zs j π =
      ((List.range (j + 1)).flatMap fun i => ((Zs i).map Prod.snd).flatMap id) ++ π
  | 0, π => by
    simp [L.chainLevels.gen, Cert.L.chainList.gen_eq, List.flatMap_map]
  | j + 1, π => by
    rw [L.chainLevels.gen, L.chainLevels.gen_eq G Zs j, Cert.L.chainList.gen_eq,
      List.range_succ (n := j + 1)]
    simp [List.flatMap_map]

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

@[blueprint "uni:common-hypeq-gen-poly-time"
  (statement := /-- The generator of \texttt{hyp\_eq} is polynomial-time in the first-order
    images of the two sides. -/)]
theorem L.hypEq.gen_polyTime {a b : α → Expr W}
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x)) :
    PolyTime fun x => L.hypEq.gen (a x) (b x) := by
  lcertL [L.hypEq.gen]

@[blueprint "uni:common-mulrot-gen-poly-time"
  (statement := /-- The generator of \texttt{mul\_rot} is polynomial-time in the first-order
    images of its data. -/)]
theorem L.mulRot.gen_polyTime {Γ : α → List (Atom W)} {a b v t : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hv : PolyTime fun x => ofExpr (v x)) (ht : PolyTime fun x => ofExpr (t x)) :
    PolyTime fun x => L.mulRot.gen (Γ x) (a x) (b x) (v x) (t x) := by
  lcertL [L.mulRot.gen]

@[blueprint "uni:common-mulleftcomm-gen-poly-time"
  (statement := /-- The generator of \texttt{mul\_left\_comm'} is polynomial-time in the
    first-order images of its data. -/)]
theorem L.mulLeftComm'.gen_polyTime {Γ : α → List (Atom W)} {a b v : α → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun x => ofExpr (b x))
    (hv : PolyTime fun x => ofExpr (v x)) :
    PolyTime fun x => L.mulLeftComm'.gen (Γ x) (a x) (b x) (v x) := by
  lcertL [L.mulLeftComm'.gen]

@[blueprint "uni:common-mulsumassoc-gen-poly-time"
  (statement := /-- The generator of \texttt{mul\_sum\_assoc} is polynomial-time in the
    index list and the first-order images of its data (the families as functions of the
    datum and the index). -/)]
theorem L.mulSumAssoc.gen_polyTime {Γ : α → List (Atom W)} {l : α → List ℕ} {a : α → Expr W}
    {b y : α → ℕ → Expr W} (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl : PolyTime l)
    (ha : PolyTime fun x => ofExpr (a x)) (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2))
    (hy : PolyTime fun p : α × ℕ => ofExpr (y p.1 p.2)) :
    PolyTime fun x => L.mulSumAssoc.gen (Γ x) (l x) (a x) (b x) (y x) := by
  have h1 : PolyTime fun x => Example.L.mulSum.gen (a x)
      ((l x).map fun k => (b x k).mul (y x k)) :=
    Example.L.mulSum.gen_polyTime ha (by
      simpa [List.map_map, Function.comp_def, ofExpr] using (by fun_prop :
        PolyTime fun x => (l x).map fun k => (ofExpr (b x k)).mul (ofExpr (y x k))))
  have ha' := polyTime_fst (β := ℕ) ha
  have hΓ' := polyTime_fst (β := ℕ) hΓ
  lcertL [L.mulSumAssoc.gen, L.mulSumAssoc.pack]

@[blueprint "uni:common-summulsumassoc-gen-poly-time"
  (statement := /-- The generator of \texttt{sum\_mul\_sum\_assoc} is polynomial-time in the
    index lists and the first-order images of its data (the families as functions of the
    datum and the indices). -/)]
theorem L.sumMulSumAssoc.gen_polyTime {Γ : α → List (Atom W)} {l₁ l₂ : α → List ℕ}
    {a : α → ℕ → Expr W} {b : α → ℕ → ℕ → Expr W} {y : α → ℕ → Expr W}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl₁ : PolyTime l₁) (hl₂ : PolyTime l₂)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ × ℕ => ofExpr (b p.1 p.2.1 p.2.2))
    (hy : PolyTime fun p : α × ℕ => ofExpr (y p.1 p.2)) :
    PolyTime fun x => L.sumMulSumAssoc.gen (Γ x) (l₁ x) (l₂ x) (a x) (b x) (y x) := by
  have hΓ' := polyTime_fst (β := ℕ) hΓ
  have hl₁' := polyTime_fst (β := ℕ) hl₁
  have hl₂' := polyTime_fst (β := ℕ) hl₂
  have hb₁ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (b q.1.1 q.1.2 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hb (by fun_prop)
  have hb₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (b q.1.1 q.2 q.1.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hb (by fun_prop)
  have ha₁ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (a q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) ha (by fun_prop)
  have hy₁ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (y q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hy (by fun_prop)
  have h1 : PolyTime fun p : α × ℕ =>
      L.mulSumAssoc.gen (Γ p.1) (l₂ p.1) (a p.1 p.2) (b p.1 p.2) (y p.1) :=
    L.mulSumAssoc.gen_polyTime hΓ' hl₂' ha hb₁ hy₁
  have h2 := L.sumComm.gen_polyTime (a := fun x i k => ((a x i).mul (b x i k)).mul (y x k))
    hΓ hl₁ hl₂ (by
      have ha₂ : PolyTime fun p : α × ℕ × ℕ => ofExpr (a p.1 p.2.1) :=
        PolyTime.comp (g := fun p : α × ℕ × ℕ => (p.1, p.2.1)) ha (by fun_prop)
      have hy₂ : PolyTime fun p : α × ℕ × ℕ => ofExpr (y p.1 p.2.2) :=
        PolyTime.comp (g := fun p : α × ℕ × ℕ => (p.1, p.2.2)) hy (by fun_prop)
      simp only [ofExpr]
      fun_prop)
  have h3 : PolyTime fun p : α × ℕ => Example.L.sumMul.gen
      ((l₁ p.1).map fun i => (a p.1 i).mul (b p.1 i p.2)) (y p.1 p.2) :=
    Example.L.sumMul.gen_polyTime (by
      simpa [List.map_map, Function.comp_def, ofExpr] using (by fun_prop :
        PolyTime fun p : α × ℕ => (l₁ p.1).map fun i =>
          (ofExpr (a p.1 i)).mul (ofExpr (b p.1 i p.2)))) hy
  have ha₀ := polyTime_fst (β := ℕ) ha
  have hy₀ := polyTime_fst (β := ℕ) hy
  have hΓ'' := polyTime_fst (β := ℕ) hΓ'
  lcertL [L.sumMulSumAssoc.gen, L.sumMulSumAssoc.pack]

@[blueprint "uni:common-lincombcomp-gen-poly-time"
  (statement := /-- The generator of \texttt{lincomb\_comp} is polynomial-time in the index
    lists, the integers and the first-order images of the expressions (the families as
    functions of the datum and the indices). -/)]
theorem L.lincombComp.gen_polyTime {Γ : α → List (Atom W)} {l₁ l₂ : α → List ℕ}
    {u : α → ℕ → ℤ} {M : α → ℕ → ℕ → ℤ} {y : α → ℕ → Expr W} {q : α → ℕ → ℤ}
    (hΓ : PolyTime fun x => (Γ x).map ofAtom) (hl₁ : PolyTime l₁) (hl₂ : PolyTime l₂)
    (hu : PolyTime fun p : α × ℕ => u p.1 p.2)
    (hM : PolyTime fun p : α × ℕ × ℕ => M p.1 p.2.1 p.2.2)
    (hy : PolyTime fun p : α × ℕ => ofExpr (y p.1 p.2))
    (hq : PolyTime fun p : α × ℕ => q p.1 p.2) :
    PolyTime fun x => L.lincombComp.gen (Γ x) (l₁ x) (l₂ x) (u x) (M x) (y x) (q x) := by
  have h1 := L.sumMulSumAssoc.gen_polyTime (a := fun x i => Expr.const (u x i))
    (b := fun x i k => Expr.const (M x i k)) hΓ hl₁ hl₂ (by simp only [ofExpr]; fun_prop)
    (by simp only [ofExpr]; fun_prop) hy
  have hΓ' := polyTime_fst (β := ℕ) hΓ
  have hl₁' := polyTime_fst (β := ℕ) hl₁
  have hu₁ : PolyTime fun q : (α × ℕ) × ℕ => u q.1.1 q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hu (by fun_prop)
  have hM₂ : PolyTime fun q : (α × ℕ) × ℕ => M q.1.1 q.2 q.1.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hM (by fun_prop)
  have hM₁ : PolyTime fun q : (α × ℕ) × ℕ => M q.1.1 q.1.2 q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hM (by fun_prop)
  have hy₁ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (y q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hy (by fun_prop)
  lcertL [L.lincombComp.gen, L.lincombComp.pack]

@[blueprint "uni:common-chainlevels-gen-poly-time"
  (statement := /-- The generator of \texttt{chain\_levels} is polynomial-time in the level,
    the main list and the lists of the levels (as a function of the datum and the level):
    it is the concatenation of the lists of the levels $0,\dots,j$ and the main list. -/)]
theorem L.chainLevels.gen_polyTime {G : α → Judgement W}
    {Zs : α → ℕ → List (Judgement W × List (FStep W))} {j : α → ℕ} {π : α → List (FStep W)}
    (hZ : PolyTime fun p : α × ℕ => (Zs p.1 p.2).map Prod.snd) (hj : PolyTime j)
    (hπ : PolyTime π) :
    PolyTime fun x => L.chainLevels.gen (G x) (Zs x) (j x) (π x) := by
  simp only [L.chainLevels.gen_eq]
  fun_prop

@[blueprint "uni:common-basisstepleft-gen-poly-time"
  (statement := /-- The generator of \texttt{basis\_step\_left} is polynomial-time in the
    index list, the integers, the first-order images of the expressions, the lists of the
    premises (the families as functions of the datum and the indices) and the index. -/)]
theorem L.basisStepLeft.gen_polyTime {l : α → List ℕ} {Δ Δ' : α → ℤ} {P P' : α → ℕ → ℕ → ℤ}
    {Vx Vx' T : α → ℕ → Expr W} {πA πI : α → ℕ → List (FStep W)}
    {πT : α → ℕ → ℕ → List (FStep W)} {i : α → ℕ} (hl : PolyTime l) (hΔ : PolyTime Δ)
    (hΔ' : PolyTime Δ') (hP : PolyTime fun p : α × ℕ × ℕ => P p.1 p.2.1 p.2.2)
    (hP' : PolyTime fun p : α × ℕ × ℕ => P' p.1 p.2.1 p.2.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hV' : PolyTime fun p : α × ℕ => ofExpr (Vx' p.1 p.2))
    (hT : PolyTime fun p : α × ℕ => ofExpr (T p.1 p.2))
    (hπA : PolyTime fun p : α × ℕ => πA p.1 p.2) (hπI : PolyTime fun p : α × ℕ => πI p.1 p.2)
    (hπT : PolyTime fun p : α × ℕ × ℕ => πT p.1 p.2.1 p.2.2) (hi : PolyTime i) :
    PolyTime fun x =>
      L.basisStepLeft.gen (l x) (Δ x) (Δ' x) (P x) (P' x) (Vx x) (Vx' x) (T x) (πA x) (πI x)
        (πT x) (i x) := by
  have hl' := polyTime_fst (β := ℕ) hl
  have hΔ₁ := polyTime_fst (β := ℕ) hΔ
  have hΔ'₁ := polyTime_fst (β := ℕ) hΔ'
  have hi' := polyTime_fst (β := ℕ) hi
  have hVi : PolyTime fun x => ofExpr (Vx x (i x)) :=
    PolyTime.comp (g := fun x => (x, i x)) hV (by fun_prop)
  have hV'i : PolyTime fun x => ofExpr (Vx' x (i x)) :=
    PolyTime.comp (g := fun x => (x, i x)) hV' (by fun_prop)
  have hTi : PolyTime fun x => ofExpr (T x (i x)) :=
    PolyTime.comp (g := fun x => (x, i x)) hT (by fun_prop)
  have hTi₁ : PolyTime fun p : α × ℕ => ofExpr (T p.1 (i p.1)) :=
    PolyTime.comp (g := fun p : α × ℕ => (p.1, i p.1)) hT (by fun_prop)
  have hπAi : PolyTime fun x => πA x (i x) :=
    PolyTime.comp (g := fun x => (x, i x)) hπA (by fun_prop)
  have hπIi : PolyTime fun x => πI x (i x) :=
    PolyTime.comp (g := fun x => (x, i x)) hπI (by fun_prop)
  have hPi : PolyTime fun p : α × ℕ => P p.1 (i p.1) p.2 :=
    PolyTime.comp (g := fun p : α × ℕ => (p.1, i p.1, p.2)) hP (by fun_prop)
  have hπTi : PolyTime fun p : α × ℕ => πT p.1 (i p.1) p.2 :=
    PolyTime.comp (g := fun p : α × ℕ => (p.1, i p.1, p.2)) hπT (by fun_prop)
  have hP'i₂ : PolyTime fun q : (α × ℕ) × ℕ => P' q.1.1 (i q.1.1) q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, i q.1.1, q.2)) hP' (by fun_prop)
  have hT₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (T q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hT (by fun_prop)
  have hP₂ : PolyTime fun q : (α × ℕ) × ℕ => P q.1.1 q.2 q.1.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hP (by fun_prop)
  have hsa := L.mulSumAssoc.gen_polyTime (Γ := fun _ => [])
    (a := fun x => Expr.mul (Expr.const (Δ' x)) (T x (i x)))
    (b := fun x i' => Expr.const (P x (i x) i')) (by fun_prop) hl
    (by simp only [ofExpr]; fun_prop) (by simp only [ofExpr]; fun_prop) hV
  lcertL [L.basisStepLeft.gen, L.basisStepLeft.pack]

@[blueprint "uni:common-basisstepmid-gen-poly-time"
  (statement := /-- The generator of \texttt{basis\_step\_mid} is polynomial-time in the
    index list, the integers, the first-order images of the expressions, the lists of the
    premises and the index. -/)]
theorem L.basisStepMid.gen_polyTime {l : α → List ℕ} {Δ : α → ℤ} {P P' : α → ℕ → ℕ → ℤ}
    {Vx T : α → ℕ → Expr W} {πI : α → ℕ → List (FStep W)} {i : α → ℕ} (hl : PolyTime l)
    (hΔ : PolyTime Δ) (hP : PolyTime fun p : α × ℕ × ℕ => P p.1 p.2.1 p.2.2)
    (hP' : PolyTime fun p : α × ℕ × ℕ => P' p.1 p.2.1 p.2.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hT : PolyTime fun p : α × ℕ => ofExpr (T p.1 p.2))
    (hπI : PolyTime fun p : α × ℕ => πI p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x =>
      L.basisStepMid.gen (l x) (Δ x) (P x) (P' x) (Vx x) (T x) (πI x) (i x) := by
  have hl' := polyTime_fst (β := ℕ) hl
  have hΔ₁ := polyTime_fst (β := ℕ) hΔ
  have hP'i : PolyTime fun p : α × ℕ => P' p.1 (i p.1) p.2 :=
    PolyTime.comp (g := fun p : α × ℕ => (p.1, i p.1, p.2)) hP' (by fun_prop)
  have hP'i₂ : PolyTime fun q : (α × ℕ) × ℕ => P' q.1.1 (i q.1.1) q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, i q.1.1, q.2)) hP' (by fun_prop)
  have hT₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (T q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hT (by fun_prop)
  have hV₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (Vx q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hV (by fun_prop)
  have hP₁ : PolyTime fun q : (α × ℕ) × ℕ => P q.1.1 q.1.2 q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hP (by fun_prop)
  have hP₂ : PolyTime fun q : (α × ℕ) × ℕ => P q.1.1 q.2 q.1.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hP (by fun_prop)
  have hsmsa := L.sumMulSumAssoc.gen_polyTime (Γ := fun _ => [])
    (a := fun x i'' => Expr.mul (Expr.const (P' x (i x) i'')) (T x i''))
    (b := fun x i'' i' => Expr.const (P x i'' i')) (by fun_prop) hl hl
    (by simp only [ofExpr]; fun_prop) (by simp only [ofExpr]; fun_prop) hV
  lcertL [L.basisStepMid.gen, L.basisStepMid.pack]

@[blueprint "uni:common-basisstepright-gen-poly-time"
  (statement := /-- The generator of \texttt{basis\_step\_right} is polynomial-time in the
    index list, the integers, the first-order images of the expressions, the lists of the
    premises and the index. -/)]
theorem L.basisStepRight.gen_polyTime {l : α → List ℕ} {Δ : α → ℤ} {P' : α → ℕ → ℕ → ℤ}
    {Vx Vx' T : α → ℕ → Expr W} {πA : α → ℕ → List (FStep W)} {i : α → ℕ} (hl : PolyTime l)
    (hΔ : PolyTime Δ) (hP' : PolyTime fun p : α × ℕ × ℕ => P' p.1 p.2.1 p.2.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hV' : PolyTime fun p : α × ℕ => ofExpr (Vx' p.1 p.2))
    (hT : PolyTime fun p : α × ℕ => ofExpr (T p.1 p.2))
    (hπA : PolyTime fun p : α × ℕ => πA p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x =>
      L.basisStepRight.gen (l x) (Δ x) (P' x) (Vx x) (Vx' x) (T x) (πA x) (i x) := by
  have hl' := polyTime_fst (β := ℕ) hl
  have hΔ₁ := polyTime_fst (β := ℕ) hΔ
  have hP'i : PolyTime fun p : α × ℕ => P' p.1 (i p.1) p.2 :=
    PolyTime.comp (g := fun p : α × ℕ => (p.1, i p.1, p.2)) hP' (by fun_prop)
  have hms : PolyTime fun x => Example.L.mulSum.gen (Expr.const (Δ x))
      ((l x).map fun i'' => (Expr.const (P' x (i x) i'')).mul (Vx' x i'')) :=
    Example.L.mulSum.gen_polyTime (by simp only [ofExpr]; fun_prop) (by
      simpa [List.map_map, Function.comp_def, ofExpr] using (by fun_prop :
        PolyTime fun x => (l x).map fun i'' =>
          (FExpr.const (P' x (i x) i'')).mul (ofExpr (Vx' x i''))))
  lcertL [L.basisStepRight.gen, L.basisStepRight.pack]

@[blueprint "uni:common-basisstep-gen-poly-time"
  (statement := /-- \textbf{The generator of one step of the prefix-basis induction is
    polynomial-time} in the index list, the integers, the first-order images of the
    expressions, the lists of the three families of premises (as functions of the datum and
    the indices) and the index. -/)]
theorem L.basisStep.gen_polyTime {l : α → List ℕ} {Δ Δ' : α → ℤ} {P P' : α → ℕ → ℕ → ℤ}
    {Vx Vx' T : α → ℕ → Expr W} {πA πI : α → ℕ → List (FStep W)}
    {πT : α → ℕ → ℕ → List (FStep W)} {i : α → ℕ} (hl : PolyTime l) (hΔ : PolyTime Δ)
    (hΔ' : PolyTime Δ') (hP : PolyTime fun p : α × ℕ × ℕ => P p.1 p.2.1 p.2.2)
    (hP' : PolyTime fun p : α × ℕ × ℕ => P' p.1 p.2.1 p.2.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hV' : PolyTime fun p : α × ℕ => ofExpr (Vx' p.1 p.2))
    (hT : PolyTime fun p : α × ℕ => ofExpr (T p.1 p.2))
    (hπA : PolyTime fun p : α × ℕ => πA p.1 p.2) (hπI : PolyTime fun p : α × ℕ => πI p.1 p.2)
    (hπT : PolyTime fun p : α × ℕ × ℕ => πT p.1 p.2.1 p.2.2) (hi : PolyTime i) :
    PolyTime fun x =>
      L.basisStep.gen (l x) (Δ x) (Δ' x) (P x) (P' x) (Vx x) (Vx' x) (T x) (πA x) (πI x)
        (πT x) (i x) := by
  have h1 := L.basisStepLeft.gen_polyTime hl hΔ hΔ' hP hP' hV hV' hT hπA hπI hπT hi
  have h2 := L.basisStepMid.gen_polyTime hl hΔ hP hP' hV hT hπI hi
  have h3 := L.basisStepRight.gen_polyTime hl hΔ hP' hV hV' hT hπA hi
  have hl' := polyTime_fst (β := ℕ) hl
  have hΔ₁ := polyTime_fst (β := ℕ) hΔ
  have hV'i : PolyTime fun x => ofExpr (Vx' x (i x)) :=
    PolyTime.comp (g := fun x => (x, i x)) hV' (by fun_prop)
  have hP'i : PolyTime fun p : α × ℕ => P' p.1 (i p.1) p.2 :=
    PolyTime.comp (g := fun p : α × ℕ => (p.1, i p.1, p.2)) hP' (by fun_prop)
  have hP'i₂ : PolyTime fun q : (α × ℕ) × ℕ => P' q.1.1 (i q.1.1) q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, i q.1.1, q.2)) hP' (by fun_prop)
  have hT₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (T q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hT (by fun_prop)
  have hP₂ : PolyTime fun q : (α × ℕ) × ℕ => P q.1.1 q.2 q.1.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hP (by fun_prop)
  lcertL [L.basisStep.gen, L.basisStep.pack]

@[blueprint "uni:common-commonzero-gen-poly-time"
  (statement := /-- \textbf{The generator of the zero test is polynomial-time} in the index
    list, the integers, the first-order images of the expressions and the lists of the
    premises (as functions of the datum and the indices). -/)]
theorem L.commonZero.gen_polyTime {l : α → List ℕ} {Δ : α → ℤ} {u : α → ℕ → ℤ}
    {P : α → ℕ → ℕ → ℤ} {Vx : α → ℕ → Expr W} {πI : α → ℕ → List (FStep W)}
    (hl : PolyTime l) (hΔ : PolyTime Δ) (hu : PolyTime fun p : α × ℕ => u p.1 p.2)
    (hP : PolyTime fun p : α × ℕ × ℕ => P p.1 p.2.1 p.2.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hπI : PolyTime fun p : α × ℕ => πI p.1 p.2) :
    PolyTime fun x => L.commonZero.gen (l x) (Δ x) (u x) (P x) (Vx x) (πI x) := by
  have hms : PolyTime fun x => Example.L.mulSum.gen (Expr.const (Δ x))
      ((l x).map fun i => (Expr.const (u x i)).mul (Vx x i)) :=
    Example.L.mulSum.gen_polyTime (by simp only [ofExpr]; fun_prop) (by
      simpa [List.map_map, Function.comp_def, ofExpr] using (by fun_prop :
        PolyTime fun x => (l x).map fun i => (FExpr.const (u x i)).mul (ofExpr (Vx x i))))
  have hcomp := L.lincombComp.gen_polyTime (Γ := fun _ => []) (q := fun _ _ => 0)
    (by fun_prop) hl hl hu hP hV (by fun_prop)
  have hl' := polyTime_fst (β := ℕ) hl
  have hΔ₁ := polyTime_fst (β := ℕ) hΔ
  have hP₁ : PolyTime fun q : (α × ℕ) × ℕ => P q.1.1 q.1.2 q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hP (by fun_prop)
  have hV₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (Vx q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hV (by fun_prop)
  lcertL [L.commonZero.gen, L.commonZero.pack]

end Certs

end Lin

end Certified

end TC0SubExp
