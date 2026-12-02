import TC0SubExp.Uniform.Cert.TwoLayoutLin
import TC0SubExp.Uniform.Cert.CommonLinCert
import TC0SubExp.Uniform.Cert.LiteralsCert

/-!
# Certificates of the generators of the two-layout steps (stage U5, parts M3)

The generators of `Uniform/Cert/TwoLayoutLin.lean` are polynomial-time functions of the
first-order images of their data in every `PolyTimeCertFOModel`, with the conventions of
`Uniform/Cert/CommonLinCert.lean` (`lcertL`, families at `ι = ℕ` as functions of the pair or
the triple) and of `Uniform/Cert/LiteralsCert.lean`:

* the restriction of `two_trans_case` is over the variables `ℕ`, the partial assignment
  through its view `r : PView` (`ρ v = r.get v`) and a constant bound `k` on the operation
  depth of the restricted expression;
* the case split of `two_trans_cases` takes the list `Y = Xs.dedup`, a unary bound
  `N ≥ 2 ^ |Y|`, and the families indexed by assignments read at `Literals.assignOfLits`.
-/

namespace TC0SubExp

namespace Certified

open Cert CertFO

namespace Lin

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:two-transcase-gen-poly-time"
  (statement := /-- Over the variables $\mathbb N$, for every constant $k$: the generator of
    one case of the symbolic transition is polynomial-time in the first-order images of the
    literals, the block, the index list, the integers, the expressions (the families as
    functions of the datum and the index), the view $r$ of the partial assignment
    ($\rho(v)=r(v)$) and the list of the test, on expressions $g_k$ of operation depth at most
    $k$. -/)]
theorem L.twoTransCase.gen_polyTime (k : ℕ) {Λ : α → List (Atom ℕ)} {Xs : α → List ℕ}
    {l : α → List ℕ} {Δ' : α → ℤ} {gk : α → Expr ℕ} {ρ : α → ℕ → Option Bool}
    {r : α → PView} {gy E : α → ℕ → Expr ℕ} {e : α → ℕ → ℤ} {πt : α → List (FStep ℕ)}
    (hΛ : PolyTime fun x => (Λ x).map ofAtom) (hXs : PolyTime Xs) (hl : PolyTime l)
    (hΔ' : PolyTime Δ') (hgk : PolyTime fun x => ofExpr (gk x)) (hr : PolyTime r)
    (hρ : ∀ x v, ρ x v = (r x).get v) (hk : ∀ x, (gk x).opDepth ≤ k)
    (hgy : PolyTime fun p : α × ℕ => ofExpr (gy p.1 p.2))
    (hE : PolyTime fun p : α × ℕ => ofExpr (E p.1 p.2))
    (he : PolyTime fun p : α × ℕ => e p.1 p.2) (hπt : PolyTime πt) :
    PolyTime fun x => L.twoTransCase.gen (Λ x) (Xs x) (l x) (Δ' x) (gk x) (ρ x) (gy x) (E x)
      (e x) (πt x) := by
  have h1 := L.restrictEqAux.gen_polyTime k hΛ hr hρ hgk hk
  have h2 := img_restrict_polyTime k hr hρ hgk hk
  have hΛ' := polyTime_fst (β := ℕ) hΛ
  have hXs' := polyTime_fst (β := ℕ) hXs
  lcertL [L.twoTransCase.gen, L.twoTransCase.pack]

@[blueprint "uni:two-transcases-gen-poly-time"
  (statement := /-- Over the variables $\mathbb N$, for every constant $k$: the generator of
    the symbolic next block is polynomial-time in the block $X$, the list $Y$ of its variables
    without repetition, the index list, the integers and the expressions, given for every list
    of values $b$ the view $r(b)$ of the partial assignment $\rho_a$ of the assignment $a$ of
    $b$ on $Y$, the constants $e_h(a)$ and the list $\pi_a$ of the test (polynomial-time in
    the input and $b$), and a unary bound $N\ge2^{|Y|}$, on expressions $g_k$ of operation
    depth at most $k$. -/)]
theorem L.twoTransCases.gen_polyTime (k : ℕ) {Xs Y : α → List ℕ} {l : α → List ℕ}
    {Δ' : α → ℤ} {gk : α → Expr ℕ} {ρ : α → (ℕ → Bool) → ℕ → Option Bool}
    {r : α → List Bool → PView} {gy E : α → ℕ → Expr ℕ} {e : α → (ℕ → Bool) → ℕ → ℤ}
    {πt : α → (ℕ → Bool) → List (FStep ℕ)} {N : α → ℕ} (hXs : PolyTime Xs) (hY : PolyTime Y)
    (hXY : ∀ x, Y x = (Xs x).dedup) (hl : PolyTime l) (hΔ' : PolyTime Δ')
    (hgk : PolyTime fun x => ofExpr (gk x)) (hk : ∀ x, (gk x).opDepth ≤ k)
    (hgy : PolyTime fun p : α × ℕ => ofExpr (gy p.1 p.2))
    (hE : PolyTime fun p : α × ℕ => ofExpr (E p.1 p.2))
    (hr : PolyTime fun p : α × List Bool => r p.1 p.2)
    (hρ : ∀ x bs v, ρ x (Literals.assignOfLits (Y x) bs) v = (r x bs).get v)
    (he : PolyTime fun p : (α × List Bool) × ℕ =>
      e p.1.1 (Literals.assignOfLits (Y p.1.1) p.1.2) p.2)
    (hπt : PolyTime fun p : α × List Bool => πt p.1 (Literals.assignOfLits (Y p.1) p.2))
    (hN : PolyTime N) (hXN : ∀ x, 2 ^ (Y x).length ≤ N x) :
    PolyTime fun x => L.twoTransCases.gen (Xs x) (l x) (Δ' x) (gk x) (ρ x) (gy x) (E x) (e x)
      (πt x) := by
  have hXs' := polyTime_fst (β := List Bool) hXs
  have hΛ : PolyTime fun p : α × List Bool =>
      ((Xs p.1).map fun v => Atom.lit v (Literals.assignOfLits (Y p.1) p.2 v)).map ofAtom := by
    simp only [List.map_map, Function.comp_def, ofAtom]
    exact PolyTime.map (f := fun (p : α × List Bool) v =>
      FAtom.lit v (Literals.assignOfLits (Y p.1) p.2 v)) (by
        have := polyTime_assignOfLits (Y := fun q : (α × List Bool) × ℕ => Y q.1.1)
          (bs := fun q => q.1.2) (v := fun q => q.2) (by fun_prop) (by fun_prop) (by fun_prop)
        fun_prop) hXs'
  have hleaf := L.twoTransCase.gen_polyTime k (α := α × List Bool)
    (Λ := fun p => (Xs p.1).map fun v => Atom.lit v (Literals.assignOfLits (Y p.1) p.2 v))
    (Xs := fun p => Xs p.1) (l := fun p => l p.1) (Δ' := fun p => Δ' p.1)
    (gk := fun p => gk p.1) (ρ := fun p => ρ p.1 (Literals.assignOfLits (Y p.1) p.2))
    (r := fun p => r p.1 p.2) (gy := fun p => gy p.1) (E := fun p => E p.1)
    (e := fun p => e p.1 (Literals.assignOfLits (Y p.1) p.2))
    (πt := fun p => πt p.1 (Literals.assignOfLits (Y p.1) p.2))
    hΛ hXs' (polyTime_fst hl) (polyTime_fst hΔ') (polyTime_fst hgk) hr
    (fun p v => hρ p.1 p.2 v) (fun p => hk p.1)
    (PolyTime.comp (g := fun q : (α × List Bool) × ℕ => (q.1.1, q.2)) hgy (by fun_prop))
    (PolyTime.comp (g := fun q : (α × List Bool) × ℕ => (q.1.1, q.2)) hE (by fun_prop))
    he hπt
  have hl' := polyTime_fst (β := ℕ) hl
  have hΔ'' := polyTime_fst (β := ℕ) hΔ'
  have hgk' := polyTime_fst (β := ℕ) hgk
  have hΔ : PolyTime fun x => ([Atom.eq (Expr.mul (.const (Δ' x)) (gk x))
      (.sum ((l x).map fun h => .mul (E x h) (gy x h)))] : List (Atom ℕ)).map ofAtom := by
    simp only [List.map_cons, List.map_nil, ofAtom, ofExpr, ofExprList_eq_map, List.map_map,
      Function.comp_def]
    fun_prop
  exact L.casesAssign.gen_polyTime (Γ := fun _ => [])
    (Δ := fun x => [Atom.eq (Expr.mul (.const (Δ' x)) (gk x))
      (.sum ((l x).map fun h => .mul (E x h) (gy x h)))])
    (π := fun x a => L.twoTransCase.gen ((Xs x).map fun v => Atom.lit v (a v)) (Xs x) (l x)
      (Δ' x) (gk x) (ρ x a) (gy x) (E x) (e x a) (πt x a))
    hXs hY hXY (by fun_prop) hΔ hleaf hN hXN

end Certs

section CertsW

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

@[blueprint "uni:two-coordstep-gen-poly-time"
  (statement := /-- The generator of the coordinates of the next level is polynomial-time in
    the index lists, the integers, the first-order images of the expressions and the lists of
    the three families of premises (as functions of the datum and the indices) and the index
    $i_0$. -/)]
theorem L.twoCoordStep.gen_polyTime {l l₁ : α → List ℕ} {i₀ : α → ℕ} {Δ : α → ℤ}
    {P M : α → ℕ → ℕ → ℤ} {M' : α → ℕ → ℤ} {Vx Vx' T E : α → ℕ → Expr W}
    {πA πI πT : α → ℕ → List (FStep W)} (hl : PolyTime l) (hl₁ : PolyTime l₁)
    (hi₀ : PolyTime i₀) (hΔ : PolyTime Δ) (hP : PolyTime fun p : α × ℕ × ℕ => P p.1 p.2.1 p.2.2)
    (hM : PolyTime fun p : α × ℕ × ℕ => M p.1 p.2.1 p.2.2)
    (hM' : PolyTime fun p : α × ℕ => M' p.1 p.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hV' : PolyTime fun p : α × ℕ => ofExpr (Vx' p.1 p.2))
    (hT : PolyTime fun p : α × ℕ => ofExpr (T p.1 p.2))
    (hE : PolyTime fun p : α × ℕ => ofExpr (E p.1 p.2))
    (hπA : PolyTime fun p : α × ℕ => πA p.1 p.2) (hπI : PolyTime fun p : α × ℕ => πI p.1 p.2)
    (hπT : PolyTime fun p : α × ℕ => πT p.1 p.2) :
    PolyTime fun x => L.twoCoordStep.gen (l x) (l₁ x) (i₀ x) (Δ x) (P x) (M x) (M' x) (Vx x)
      (Vx' x) (T x) (E x) (πA x) (πI x) (πT x) := by
  have hM'₂ : PolyTime fun p : α × ℕ × ℕ => M' p.1 p.2.2 :=
    PolyTime.comp (g := fun p : α × ℕ × ℕ => (p.1, p.2.2)) hM' (by fun_prop)
  have h1 : PolyTime fun x => L.sumMulSumAssoc.gen [] (l₁ x) (l x) (E x)
      (fun k i => Expr.const (M x k i)) (Vx x) :=
    L.sumMulSumAssoc.gen_polyTime (Γ := fun _ => []) (by fun_prop) hl₁ hl hE
      (by simp only [ofExpr]; fun_prop) hV
  have h2 : PolyTime fun x => L.basisStepMid.gen (l x) (Δ x) (P x) (fun _ i' => M' x i') (Vx x)
      (T x) (πI x) (i₀ x) :=
    L.basisStepMid.gen_polyTime (P' := fun x _ i' => M' x i') hl hΔ hP hM'₂ hV hT hπI hi₀
  have h3 : PolyTime fun x => L.basisStepRight.gen (l x) (Δ x) (fun _ i' => M' x i') (Vx x)
      (Vx' x) (T x) (πA x) (i₀ x) :=
    L.basisStepRight.gen_polyTime (P' := fun x _ i' => M' x i') hl hΔ hM'₂ hV hV' hT hπA hi₀
  have hl' := polyTime_fst (β := ℕ) hl
  have hM₁ : PolyTime fun q : (α × ℕ) × ℕ => M q.1.1 q.1.2 q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hM (by fun_prop)
  have hM₂ : PolyTime fun q : (α × ℕ) × ℕ => M q.1.1 q.2 q.1.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hM (by fun_prop)
  have hP₂ : PolyTime fun q : (α × ℕ) × ℕ => P q.1.1 q.2 q.1.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hP (by fun_prop)
  have hV₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (Vx q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hV (by fun_prop)
  have hT₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (T q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hT (by fun_prop)
  have hE₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (E q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hE (by fun_prop)
  have hM'₁ : PolyTime fun q : (α × ℕ) × ℕ => M' q.1.1 q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hM' (by fun_prop)
  lcertL [L.twoCoordStep.gen, L.twoCoordStep.pack]

@[blueprint "uni:two-stepleft-gen-poly-time"
  (statement := /-- The generator of the left half of the step of \texttt{thm:two} is
    polynomial-time in the index lists, the integers, the first-order images of the
    expressions and the lists of the transitions (as functions of the datum and the
    indices). -/)]
theorem L.twoStepLeft.gen_polyTime {l₁ l₂ : α → List ℕ} {Δ Δ' : α → ℤ} {g : α → Expr W}
    {Cx gx gy : α → ℕ → Expr W} {E : α → ℕ → ℕ → Expr W} {πT : α → ℕ → List (FStep W)}
    (hl₁ : PolyTime l₁) (hl₂ : PolyTime l₂) (hΔ : PolyTime Δ) (hΔ' : PolyTime Δ')
    (hg : PolyTime fun x => ofExpr (g x)) (hCx : PolyTime fun p : α × ℕ => ofExpr (Cx p.1 p.2))
    (hgx : PolyTime fun p : α × ℕ => ofExpr (gx p.1 p.2))
    (hgy : PolyTime fun p : α × ℕ => ofExpr (gy p.1 p.2))
    (hE : PolyTime fun p : α × ℕ × ℕ => ofExpr (E p.1 p.2.1 p.2.2))
    (hπT : PolyTime fun p : α × ℕ => πT p.1 p.2) :
    PolyTime fun x => L.twoStepLeft.gen (l₁ x) (l₂ x) (Δ x) (Δ' x) (g x) (Cx x) (gx x) (gy x)
      (E x) (πT x) := by
  have hms : PolyTime fun x => Example.L.mulSum.gen (Expr.const (Δ' x))
      ((l₁ x).map fun k => (Cx x k).mul (gx x k)) :=
    Example.L.mulSum.gen_polyTime (by simp only [ofExpr]; fun_prop) (by
      simpa [List.map_map, Function.comp_def, ofExpr] using (by fun_prop :
        PolyTime fun x => (l₁ x).map fun k => (ofExpr (Cx x k)).mul (ofExpr (gx x k))))
  have hl₂' := polyTime_fst (β := ℕ) hl₂
  have hΔ'₁ := polyTime_fst (β := ℕ) hΔ'
  have hE₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (E q.1.1 q.1.2 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hE (by fun_prop)
  have hgy₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (gy q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hgy (by fun_prop)
  lcertL [L.twoStepLeft.gen, L.twoStepLeft.pack]

@[blueprint "uni:two-stepright-gen-poly-time"
  (statement := /-- The generator of the right half of the step of \texttt{thm:two} is
    polynomial-time in the index lists, the integer, the first-order images of the
    expressions and the lists of the coordinate identities (as functions of the datum and the
    indices). -/)]
theorem L.twoStepRight.gen_polyTime {l₁ l₂ : α → List ℕ} {Δ : α → ℤ}
    {Cx Cy gy : α → ℕ → Expr W} {E : α → ℕ → ℕ → Expr W} {πC : α → ℕ → List (FStep W)}
    (hl₁ : PolyTime l₁) (hl₂ : PolyTime l₂) (hΔ : PolyTime Δ)
    (hCx : PolyTime fun p : α × ℕ => ofExpr (Cx p.1 p.2))
    (hCy : PolyTime fun p : α × ℕ => ofExpr (Cy p.1 p.2))
    (hgy : PolyTime fun p : α × ℕ => ofExpr (gy p.1 p.2))
    (hE : PolyTime fun p : α × ℕ × ℕ => ofExpr (E p.1 p.2.1 p.2.2))
    (hπC : PolyTime fun p : α × ℕ => πC p.1 p.2) :
    PolyTime fun x => L.twoStepRight.gen (l₁ x) (l₂ x) (Δ x) (Cx x) (Cy x) (gy x) (E x)
      (πC x) := by
  have h1 : PolyTime fun x => L.sumMulSumAssoc.gen [] (l₁ x) (l₂ x) (Cx x) (E x) (gy x) :=
    L.sumMulSumAssoc.gen_polyTime (Γ := fun _ => []) (by fun_prop) hl₁ hl₂ hCx hE hgy
  have hms : PolyTime fun x => Example.L.mulSum.gen (Expr.const (Δ x))
      ((l₂ x).map fun h => (Cy x h).mul (gy x h)) :=
    Example.L.mulSum.gen_polyTime (by simp only [ofExpr]; fun_prop) (by
      simpa [List.map_map, Function.comp_def, ofExpr] using (by fun_prop :
        PolyTime fun x => (l₂ x).map fun h => (ofExpr (Cy x h)).mul (ofExpr (gy x h))))
  have hl₁' := polyTime_fst (β := ℕ) hl₁
  have hΔ₁ := polyTime_fst (β := ℕ) hΔ
  have hCx₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (Cx q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hCx (by fun_prop)
  have hE₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (E q.1.1 q.2 q.1.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hE (by fun_prop)
  have hE₁ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (E q.1.1 q.1.2 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hE (by fun_prop)
  have hgy₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (gy q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hgy (by fun_prop)
  have hl₂' := polyTime_fst (β := ℕ) hl₂
  lcertL [L.twoStepRight.gen, L.twoStepRight.pack]

@[blueprint "uni:two-step-gen-poly-time"
  (statement := /-- \textbf{The generator of one step of the induction of \texttt{thm:two} is
    polynomial-time} in the index lists, the integers, the first-order images of the
    expressions and the lists of the two families of premises (as functions of the datum and
    the indices). -/)]
theorem L.twoStep.gen_polyTime {l₁ l₂ : α → List ℕ} {Δ Δ' : α → ℤ} {g : α → Expr W}
    {Cx gx Cy gy : α → ℕ → Expr W} {E : α → ℕ → ℕ → Expr W}
    {πT πC : α → ℕ → List (FStep W)} (hl₁ : PolyTime l₁) (hl₂ : PolyTime l₂)
    (hΔ : PolyTime Δ) (hΔ' : PolyTime Δ') (hg : PolyTime fun x => ofExpr (g x))
    (hCx : PolyTime fun p : α × ℕ => ofExpr (Cx p.1 p.2))
    (hgx : PolyTime fun p : α × ℕ => ofExpr (gx p.1 p.2))
    (hCy : PolyTime fun p : α × ℕ => ofExpr (Cy p.1 p.2))
    (hgy : PolyTime fun p : α × ℕ => ofExpr (gy p.1 p.2))
    (hE : PolyTime fun p : α × ℕ × ℕ => ofExpr (E p.1 p.2.1 p.2.2))
    (hπT : PolyTime fun p : α × ℕ => πT p.1 p.2) (hπC : PolyTime fun p : α × ℕ => πC p.1 p.2) :
    PolyTime fun x => L.twoStep.gen (l₁ x) (l₂ x) (Δ x) (Δ' x) (g x) (Cx x) (gx x) (Cy x)
      (gy x) (E x) (πT x) (πC x) := by
  have h1 := L.twoStepLeft.gen_polyTime hl₁ hl₂ hΔ hΔ' hg hCx hgx hgy hE hπT
  have h2 := L.twoStepRight.gen_polyTime hl₁ hl₂ hΔ hCx hCy hgy hE hπC
  have hl₂' := polyTime_fst (β := ℕ) hl₂
  have hΔ'₁ := polyTime_fst (β := ℕ) hΔ'
  have hCy₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (Cy q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hCy (by fun_prop)
  have hgy₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (gy q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hgy (by fun_prop)
  have hE₁ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (E q.1.1 q.1.2 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hE (by fun_prop)
  have hE₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (E q.1.1 q.2 q.1.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2, q.1.2)) hE (by fun_prop)
  have hCx₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (Cx q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hCx (by fun_prop)
  have hl₁' := polyTime_fst (β := ℕ) hl₁
  lcertL [L.twoStep.gen, L.twoStep.pack]

@[blueprint "uni:two-base-gen-poly-time"
  (statement := /-- The generator of the invariant of level $0$ is polynomial-time in the
    index list, the integer, the first-order images of the expressions and the lists of the
    premises (as functions of the datum and the index). -/)]
theorem L.twoBase.gen_polyTime {l : α → List ℕ} {Δ : α → ℤ} {g : α → Expr W}
    {Cy gy : α → ℕ → Expr W} {πg : α → ℕ → List (FStep W)} (hl : PolyTime l) (hΔ : PolyTime Δ)
    (hg : PolyTime fun x => ofExpr (g x)) (hCy : PolyTime fun p : α × ℕ => ofExpr (Cy p.1 p.2))
    (hgy : PolyTime fun p : α × ℕ => ofExpr (gy p.1 p.2))
    (hπg : PolyTime fun p : α × ℕ => πg p.1 p.2) :
    PolyTime fun x => L.twoBase.gen (l x) (Δ x) (g x) (Cy x) (gy x) (πg x) := by
  have hsm : PolyTime fun x => Example.L.sumMul.gen ((l x).map (Cy x)) (g x) :=
    Example.L.sumMul.gen_polyTime (by
      simpa [List.map_map, Function.comp_def] using (by fun_prop :
        PolyTime fun x => (l x).map fun h => ofExpr (Cy x h))) hg
  have hg' := polyTime_fst (β := ℕ) hg
  lcertL [L.twoBase.gen, L.twoBase.pack]

@[blueprint "uni:two-finalleft-gen-poly-time"
  (statement := /-- The generator of the comparison at the last level, first representation,
    is polynomial-time in the index list, the integers (the vectors and the matrix as
    functions of the datum and the indices), the first-order images of the expressions and
    the lists of the prefix identities. -/)]
theorem L.twoFinalLeft.gen_polyTime {l : α → List ℕ} {Δ : α → ℤ} {u wv : α → ℕ → ℤ}
    {P : α → ℕ → ℕ → ℤ} {Vx : α → ℕ → Expr W} {πI : α → ℕ → List (FStep W)}
    (hl : PolyTime l) (hΔ : PolyTime Δ) (hu : PolyTime fun p : α × ℕ => u p.1 p.2)
    (hP : PolyTime fun p : α × ℕ × ℕ => P p.1 p.2.1 p.2.2)
    (hw : PolyTime fun p : α × ℕ => wv p.1 p.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hπI : PolyTime fun p : α × ℕ => πI p.1 p.2) :
    PolyTime fun x => L.twoFinalLeft.gen (l x) (Δ x) (u x) (P x) (wv x) (Vx x) (πI x) := by
  have hms : PolyTime fun x => Example.L.mulSum.gen (Expr.const (Δ x))
      ((l x).map fun i => (Expr.const (u x i)).mul (Vx x i)) :=
    Example.L.mulSum.gen_polyTime (by simp only [ofExpr]; fun_prop) (by
      simpa [List.map_map, Function.comp_def, ofExpr] using (by fun_prop :
        PolyTime fun x => (l x).map fun i => (FExpr.const (u x i)).mul (ofExpr (Vx x i))))
  have hcomp := L.lincombComp.gen_polyTime (Γ := fun _ => []) (by fun_prop) hl hl hu hP hV hw
  have hl' := polyTime_fst (β := ℕ) hl
  have hΔ₁ := polyTime_fst (β := ℕ) hΔ
  have hP₁ : PolyTime fun q : (α × ℕ) × ℕ => P q.1.1 q.1.2 q.2 :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) hP (by fun_prop)
  have hV₂ : PolyTime fun q : (α × ℕ) × ℕ => ofExpr (Vx q.1.1 q.2) :=
    PolyTime.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) hV (by fun_prop)
  lcertL [L.twoFinalLeft.gen, L.twoFinalLeft.pack]

@[blueprint "uni:two-finalright-gen-poly-time"
  (statement := /-- The generator of the comparison at the last level, second
    representation, is polynomial-time in the index lists, the integers (the vectors and the
    matrix as functions of the datum and the indices), the first-order images of the
    expressions and the lists of the closed evaluations. -/)]
theorem L.twoFinalRight.gen_polyTime {l l₁ : α → List ℕ} {Δ : α → ℤ} {g : α → Expr W}
    {M : α → ℕ → ℕ → ℤ} {q wv : α → ℕ → ℤ} {Vx gy : α → ℕ → Expr W}
    {πq : α → ℕ → List (FStep W)} (hl : PolyTime l) (hl₁ : PolyTime l₁) (hΔ : PolyTime Δ)
    (hg : PolyTime fun x => ofExpr (g x)) (hM : PolyTime fun p : α × ℕ × ℕ => M p.1 p.2.1 p.2.2)
    (hq : PolyTime fun p : α × ℕ => q p.1 p.2) (hw : PolyTime fun p : α × ℕ => wv p.1 p.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hgy : PolyTime fun p : α × ℕ => ofExpr (gy p.1 p.2))
    (hπq : PolyTime fun p : α × ℕ => πq p.1 p.2) :
    PolyTime fun x => L.twoFinalRight.gen (l x) (l₁ x) (Δ x) (g x) (M x) (q x) (wv x) (Vx x)
      (gy x) (πq x) := by
  have hcomp := L.lincombComp.gen_polyTime (Γ := fun _ => []) (by fun_prop) hl₁ hl hq hM hV hw
  have hl' := polyTime_fst (β := ℕ) hl
  have hM₁ : PolyTime fun r : (α × ℕ) × ℕ => M r.1.1 r.1.2 r.2 :=
    PolyTime.comp (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.1.2, r.2)) hM (by fun_prop)
  have hV₂ : PolyTime fun r : (α × ℕ) × ℕ => ofExpr (Vx r.1.1 r.2) :=
    PolyTime.comp (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) hV (by fun_prop)
  lcertL [L.twoFinalRight.gen, L.twoFinalRight.pack]

@[blueprint "uni:two-final-gen-poly-time"
  (statement := /-- \textbf{The generator of the comparison at the last level is
    polynomial-time} in the index lists, the integers (the vectors and the matrices as
    functions of the datum and the indices), the first-order images of the expressions and
    the lists of the two families of premises. -/)]
theorem L.twoFinal.gen_polyTime {l l₁ : α → List ℕ} {Δ : α → ℤ} {g : α → Expr W}
    {u q wv : α → ℕ → ℤ} {P M : α → ℕ → ℕ → ℤ} {Vx gy : α → ℕ → Expr W}
    {πq πI : α → ℕ → List (FStep W)} (hl : PolyTime l) (hl₁ : PolyTime l₁) (hΔ : PolyTime Δ)
    (hg : PolyTime fun x => ofExpr (g x)) (hu : PolyTime fun p : α × ℕ => u p.1 p.2)
    (hP : PolyTime fun p : α × ℕ × ℕ => P p.1 p.2.1 p.2.2)
    (hM : PolyTime fun p : α × ℕ × ℕ => M p.1 p.2.1 p.2.2)
    (hq : PolyTime fun p : α × ℕ => q p.1 p.2) (hw : PolyTime fun p : α × ℕ => wv p.1 p.2)
    (hV : PolyTime fun p : α × ℕ => ofExpr (Vx p.1 p.2))
    (hgy : PolyTime fun p : α × ℕ => ofExpr (gy p.1 p.2))
    (hπq : PolyTime fun p : α × ℕ => πq p.1 p.2) (hπI : PolyTime fun p : α × ℕ => πI p.1 p.2) :
    PolyTime fun x => L.twoFinal.gen (l x) (l₁ x) (Δ x) (g x) (u x) (P x) (M x) (q x) (wv x)
      (Vx x) (gy x) (πq x) (πI x) := by
  have h1 := L.twoFinalLeft.gen_polyTime hl hΔ hu hP hw hV hπI
  have h2 := L.twoFinalRight.gen_polyTime hl hl₁ hΔ hg hM hq hw hV hgy hπq
  have hl' := polyTime_fst (β := ℕ) hl
  have hV₁ : PolyTime fun x => (l x).map fun i => ofExpr (Vx x i) := by fun_prop
  lcertL [L.twoFinal.gen, L.twoFinal.pack]

end CertsW

end Lin

end Certified

end TC0SubExp
