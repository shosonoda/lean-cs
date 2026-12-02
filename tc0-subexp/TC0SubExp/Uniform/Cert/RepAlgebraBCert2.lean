import TC0SubExp.Uniform.Cert.RepAlgebraBCert
import TC0SubExp.Uniform.Cert.ViewEnum

/-!
# Certificates of the generators of the representation algebra, part B2 (stage U5, parts M4)

The remaining generators of `Uniform/Cert/RepAlgebraB.lean`, in the form of parts A and B
(views of the terms through `TermIs`, as functions of their positions over `Fin m`; partial
assignments through their views `PView`; the erased context). Every statement holds for every
number of terms, zero included: no default term is ever read.

* **Sums over the assignments of a set** (`toExpr_sumRestrict`, `_syn`, `_mul`): the set `S` is
  given by its view `s` (`finsetView`) and `2 ^ |s|` by a unary `N`; the enumeration of
  `S → Bool` is the closed form `enum_pi_bool`, the `m`-th assignment has the view
  `fixPV n s m` (`Uniform/Cert/ViewEnum.lean`). The sum is a sigma over an index set with an
  enumeration in closed form: `P.toExprSigma.gen_polyTime_enum`.
* **Linear combinations of restrictions** (`toExpr_sigma_smul_restrict`, `_sub_`): the scalars
  and the views of the assignments as functions of the position `h < M`; the negative and the
  difference over the index set `Fin M × Fin m` of a sigma (`P.toExprNeg.gen_polyTime_sigma`,
  `P.toExprSub.gen_polyTime_sigma`).
* **Products** (`toExpr_mul`, `sumRestrictMulTerm`, `toExpr_sumRestrict_mul`): the generator of
  the product of two terms depends on the terms only through their coefficients and table
  expressions; its list form `Cert.L.termMulL` reads them at positions (`tabAtPos`,
  `mulTabAtPos`: `const 0` beyond the terms, a small default never read), so that the family
  over the pairs of positions is a total function of `(x, j, j')`
  (`P.termExprMul.gen_eq_pos`, `Cert.L.termMulL.gen_polyTime_erase`). Rectangular
  distributivity enters through the transport `Cert.Example.L.sumMulSum.gen_map`.
* Large boxed terms are hidden from `fun_prop` behind names (`polyTime_abstract`).
-/

namespace TC0SubExp

open Cert CertFO

universe u

/-! ### The product of two terms in list form, and the transport of `sum_mul_sum` -/

namespace Cert

section ListForm

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- The generator of `termExpr_mul` written on its data: the two coefficients, the three
families of table expressions (of `F`, of `G` and of the product) and the variables of the
blocks. -/
@[blueprint "uni:rep-term-mul-list"
  (statement := /-- The generator of the product of two terms as a function of the coefficients
    $u,u'$, the table expressions $A_j,B_j,C_j$ ($j<L$) and the variables $Y_j$ of the blocks:
    the interchange law, the product of products, the congruence of the tables (truth tables)
    and the product of the constants. -/)]
def L.termMulL (Γ : List (Atom V)) (L : ℕ) (cF cG : ℤ) (A B C : Fin L → Expr V)
    (Y : Fin L → List V) : List (FStep V) :=
  Cert.L.eqTrans.gen Γ
    (((Expr.const cF).mul (Expr.prod ((List.finRange L).map A))).mul
      ((Expr.const cG).mul (Expr.prod ((List.finRange L).map B))))
    (((Expr.const cF).mul (Expr.const cG)).mul
      ((Expr.prod ((List.finRange L).map A)).mul (Expr.prod ((List.finRange L).map B))))
    ((Expr.const (cF * cG)).mul (Expr.prod ((List.finRange L).map C)))
    (Certified.L.mulMulMulComm.gen Γ (.const cF) (Expr.prod ((List.finRange L).map A))
      (.const cG) (Expr.prod ((List.finRange L).map B)))
    (Cert.L.congrMul.gen Γ ((Expr.const cF).mul (Expr.const cG)) (Expr.const (cF * cG))
      ((Expr.prod ((List.finRange L).map A)).mul (Expr.prod ((List.finRange L).map B)))
      (Expr.prod ((List.finRange L).map C))
      (Cert.L.closedEq.gen Γ ((Expr.const cF).mul (Expr.const cG)) (Expr.const (cF * cG)))
      (Cert.L.eqTrans.gen Γ
        ((Expr.prod ((List.finRange L).map A)).mul (Expr.prod ((List.finRange L).map B)))
        (Expr.prod ((List.finRange L).map fun j => (A j).mul (B j)))
        (Expr.prod ((List.finRange L).map C))
        (Cert.L.eqSymm.gen Γ (Expr.prod ((List.finRange L).map fun j => (A j).mul (B j)))
          ((Expr.prod ((List.finRange L).map A)).mul (Expr.prod ((List.finRange L).map B)))
          (Cert.L.prodMulProd.gen Γ (List.finRange L) A B))
        (Lists.L.weaken.gen Γ
          [Atom.eq (Expr.prod ((List.finRange L).map fun j => (A j).mul (B j)))
            (Expr.prod ((List.finRange L).map C))]
          (Example.L.prodCongrTt.gen (List.finRange L) Y (fun j => (A j).mul (B j)) C))))

@[blueprint "uni:rep-sum-mul-sum-gen-map"
  (statement := /-- The generator of Example (b) commutes with the renaming of the variables. -/)]
theorem Example.L.sumMulSum.gen_map (f : V → W) (as bs : List (Expr V)) :
    (Example.L.sumMulSum.gen as bs).map (FStep.map f) =
      Example.L.sumMulSum.gen (as.map (Expr.rename f)) (bs.map (Expr.rename f)) := by
  erase_simp [Example.L.sumMulSum.gen, Example.L.sumMulSum.pack, lcert_unfold,
    Example.L.mulSum.gen_map, Example.L.sumMul.gen_map, ofExpr_rename, ofAtom_rename,
    Expr.rename, Expr.renameList_eq_map]

end ListForm

end Cert

namespace Cert

section ListCerts

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:rep-sum-mul-sum-gen-erase"
  (statement := /-- The erased generator of Example (b) on variables $\{0,\dots,n-1\}$ is
    polynomial-time in the erased first-order images of the two lists. -/)]
theorem Example.L.sumMulSum.gen_polyTime_erase {n : α → ℕ}
    {as bs : (x : α) → List (Expr (Fin (n x)))}
    (has : PolyTime fun x => (as x).map fun e => (ofExpr e).map Fin.val)
    (hbs : PolyTime fun x => (bs x).map fun e => (ofExpr e).map Fin.val) :
    PolyTime fun x => (Example.L.sumMulSum.gen (as x) (bs x)).map (FStep.map Fin.val) :=
  (Example.L.sumMulSum.gen_polyTime (as := fun x => (as x).map (Expr.rename Fin.val))
    (bs := fun x => (bs x).map (Expr.rename Fin.val))
    (by simpa [Function.comp_def] using has) (by simpa [Function.comp_def] using hbs)).congr
    fun x => by rw [Example.L.sumMulSum.gen_map]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the unfolded generator of `prod_mul_prod` (through `big_op`) is a large term
@[blueprint "uni:rep-term-mul-list-gen-erase"
  (statement := /-- The erased list form of the product of two terms is polynomial-time in the
    erased context, $L$, the coefficients and the erased images of the table expressions and of
    the variables of the blocks (as functions of the position $j<L$). -/)]
theorem L.termMulL.gen_polyTime_erase {n : α → ℕ} {Γ : (x : α) → List (Atom (Fin (n x)))}
    {Lb : α → ℕ} {cF cG : α → ℤ} {A B C : (x : α) → Fin (Lb x) → Expr (Fin (n x))}
    {Y : (x : α) → Fin (Lb x) → List (Fin (n x))} {TA TB TC : α → ℕ → FExpr ℕ}
    {YN : α → ℕ → List ℕ}
    (hA : ∀ x j, (ofExpr (A x j)).map Fin.val = TA x j)
    (hB : ∀ x j, (ofExpr (B x j)).map Fin.val = TB x j)
    (hC : ∀ x j, (ofExpr (C x j)).map Fin.val = TC x j)
    (hY : ∀ x j, (Y x j).map Fin.val = YN x j)
    (hΓ : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val)
    (hLp : PolyTime Lb) (hcFp : PolyTime cF) (hcGp : PolyTime cG)
    (hTA : PolyTime fun q : α × ℕ => TA q.1 q.2) (hTB : PolyTime fun q : α × ℕ => TB q.1 q.2)
    (hTC : PolyTime fun q : α × ℕ => TC q.1 q.2)
    (hYN : PolyTime fun q : α × ℕ => YN q.1 q.2) :
    PolyTime fun x => (L.termMulL (Γ x) (Lb x) (cF x) (cG x) (A x) (B x) (C x) (Y x)).map
      (FStep.map Fin.val) := by
  have h1 := Lists.L.bigFlatten.gen_polyTime_erase .times hΓ
    (ls := fun x => (List.finRange (Lb x)).map fun j => [A x j, B x j])
    ((show PolyTime fun x => (List.range (Lb x)).map fun k => [TA x k, TB x k] by
      have := polyTime_fst (β := ℕ) hLp; fun_prop).congr fun x => by
      rw [List.map_map]
      exact (BlockProduct.map_finRange_of_eq _ fun j => by simp [hA, hB]).symm)
  have h2 := Lists.L.bigPerm.gen_polyTime_erase .times hΓ
    (as := fun x => ((List.finRange (Lb x)).map fun j => [A x j, B x j]).flatten)
    (bs := fun x => (List.finRange (Lb x)).map (A x) ++ (List.finRange (Lb x)).map (B x))
    ((show PolyTime fun x => ((List.range (Lb x)).map fun k => [TA x k, TB x k]).flatten by
      have := polyTime_fst (β := ℕ) hLp; fun_prop).congr fun x => by
      rw [List.map_flatten, List.map_map]
      exact congrArg List.flatten
        (BlockProduct.map_finRange_of_eq _ fun j => by simp [hA, hB]).symm)
    ((show PolyTime fun x => (List.range (Lb x)).map (TA x) ++ (List.range (Lb x)).map (TB x) by
      fun_prop).congr fun x => by
      rw [List.map_append, List.map_map, List.map_map]
      exact congrArg₂ (· ++ ·) (BlockProduct.map_finRange_of_eq _ fun j => by simp [hA]).symm
        (BlockProduct.map_finRange_of_eq _ fun j => by simp [hB]).symm)
  have h3 := Lists.L.bigAppend.gen_polyTime_erase .times hΓ
    (as := fun x => (List.finRange (Lb x)).map (A x))
    (bs := fun x => (List.finRange (Lb x)).map (B x))
    ((show PolyTime fun x => (List.range (Lb x)).map (TA x) by fun_prop).congr fun x => by
      rw [List.map_map]
      exact (BlockProduct.map_finRange_of_eq _ fun j => by simp [hA]).symm)
    ((show PolyTime fun x => (List.range (Lb x)).map (TB x) by fun_prop).congr fun x => by
      rw [List.map_map]
      exact (BlockProduct.map_finRange_of_eq _ fun j => by simp [hB]).symm)
  erase_simp [L.termMulL, lcert_unfold, Certified.L.mulMulMulComm.gen,
    Certified.L.mulMulMulComm.pack, Cert.L.prodMulProd.gen, Lists.L.bigOp.gen,
    Lists.L.bigOp.pack, List.map_flatten, hA, hB, hC, hY]
  simp only [map_finRange_eq_range, dite_eq_ite] at h1 h2 h3 ⊢
  have hL₂ := polyTime_fst (β := ℕ) hLp
  have hΓ₂ := polyTime_fst (β := ℕ) hΓ
  fun_prop
end ListCerts

end Cert

namespace BlockProduct

open Certified

section Positions

variable {X : Type} [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L}

/-- The table expressions of the term at a position, `const 0` beyond the terms (a small
default, never read). -/
@[blueprint "uni:rep-tab-at-pos"
  (statement := /-- The table expression $\mathrm{Tab}_{f_{jk}}$ of the term at position $j$ of a
    representation over $\{0,\dots,m-1\}$, and $\underline0$ for $j\ge m$. -/)]
noncomputable def tabAtPos {m : ℕ} (F : BlockProduct blk (Fin m)) (j : ℕ) (k : Fin L) :
    Expr X :=
  if h : j < m then F.tabExpr ⟨j, h⟩ k else .const 0

/-- The table expressions of the product of the terms at two positions. -/
@[blueprint "uni:rep-mul-tab-at-pos"
  (statement := /-- The table expression of the term $(j,j')$ of $F\cdot G$, and $\underline0$
    beyond the terms. -/)]
noncomputable def mulTabAtPos {m m' : ℕ} (F : BlockProduct blk (Fin m))
    (G : BlockProduct blk (Fin m')) (j j' : ℕ) (k : Fin L) : Expr X :=
  if h : j < m ∧ j' < m' then (F.mul G).tabExpr (⟨j, h.1⟩, ⟨j', h.2⟩) k else .const 0

@[blueprint "uni:rep-term-mul-gen-eq"
  (statement := /-- The generator of the product of two terms is its list form at the
    coefficients and the table expressions of the two terms. -/)]
theorem P.termExprMul.gen_eq_list {ι κ : Type*} (Γ : List (Atom X)) (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (i : ι) (i' : κ) :
    P.termExprMul.gen Γ F G i i' = Cert.L.termMulL Γ L (F.coeff i) (G.coeff i')
      (F.tabExpr i) (G.tabExpr i') ((F.mul G).tabExpr (i, i')) (Layout.blockVars blk) := by
  simp only [P.termExprMul.gen, P.termExprMul.pack]
  rfl

@[blueprint "uni:rep-term-mul-gen-eq-pos"
  (statement := /-- The same at positions: for terms $i<m$, $i'<m'$, the table expressions are
    those of the positions (no default is read). -/)]
theorem P.termExprMul.gen_eq_pos {m m' : ℕ} (Γ : List (Atom X)) (F : BlockProduct blk (Fin m))
    (G : BlockProduct blk (Fin m')) (i : Fin m) (i' : Fin m') :
    P.termExprMul.gen Γ F G i i' = Cert.L.termMulL Γ L (F.coeff i) (G.coeff i')
      (tabAtPos F i) (tabAtPos G i') (mulTabAtPos F G i i') (Layout.blockVars blk) := by
  rw [P.termExprMul.gen_eq_list]
  congr 1 <;> funext k <;> simp [tabAtPos, mulTabAtPos, i.isLt, i'.isLt]

end Positions

end BlockProduct

namespace BlockProduct

open Certified

@[blueprint "uni:rep-map-enum-sigma-fin"
  (statement := /-- A map over the enumeration of $\{0,\dots,M-1\}\times\{0,\dots,m-1\}$ (as a
    dependent sum) of a function that agrees with a function of the values of the two indices is
    the concatenation over $k<M$ of the maps over $i<m$ of that function. -/)]
theorem map_enum_sigma_fin {β : Type*} {M m : ℕ} {f : ((_ : Fin M) × Fin m) → β}
    (G : ℕ → ℕ → β) (h : ∀ (k : Fin M) (i : Fin m), f ⟨k, i⟩ = G k i) :
    (enum ((_ : Fin M) × Fin m)).map f =
      ((List.range M).map fun k => (List.range m).map (G k)).flatten := by
  rw [enum_sigma, List.flatMap_def, List.map_flatten, List.map_map]
  simp only [enum_fin]
  congr 1
  refine map_finRange_of_eq _ fun k => ?_
  simp only [Function.comp_apply, List.map_map]
  exact map_finRange_of_eq _ fun i => h k i

section Certs

variable [PolyTimeCertFOModel] {α : Type} [HasCode α]

@[blueprint "uni:rep-polytime-abstract"
  (statement := /-- A polynomial-time function is equal to a polynomial-time function given by a
    name (used to hide large boxed terms from \texttt{fun\_prop}). -/)]
theorem polyTime_abstract {β : Type} [HasCode β] {f : α → β} (h : PolyTime f) :
    ∃ g : α → β, PolyTime g ∧ ∀ x, f x = g x :=
  ⟨f, h, fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
-- the unfolded generator of `sum_enum_sigma` is a large term
@[blueprint "uni:rep-sigma-enum-gen-poly-time"
  (statement := /-- The erased generator of the rule for the finite sum
    $[\![\sum_kF_k]\!]=\sum_k[\![F_k]\!]$ over an index set $K$ whose enumeration is
    $(g(0),\dots,g(M-1))$, all $F_k$ over one index set $I$, is polynomial-time in the layout
    view, the lists of the views of the terms of the $F_{g(m)}$ (in the enumeration of $I$, as
    a function of $m$), $M$ and the erased context. -/)]
theorem P.toExprSigma.gen_polyTime_enum {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {κ ι : α → Type*}
    [∀ x, Fintype (κ x)] [∀ x, FinEnum (κ x)] [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)]
    {M : α → ℕ} {g : (x : α) → ℕ → κ x}
    (henum : ∀ x, enum (κ x) = (List.range (M x)).map (g x))
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → κ x → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ℕ → ι x → ℤ × List (List ℤ)}
    (hv : ∀ x k i, TermIs (ℓ x) (hℓ x) (F x (g x k)) i (v x k i))
    {vs : α → ℕ → List (ℤ × List (List ℤ))} (hvs : ∀ x k, (enum (ι x)).map (v x k) = vs x k)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hMp : PolyTime M) (hvsp : PolyTime fun q : α × ℕ => vs q.1 q.2)
    (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSigma.gen (Γ x) (F x)).map (FStep.map Fin.val) := by
  have hΓ' : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val :=
    hΓp.congr fun x => (hΓ x).symm
  have eL : ∀ x, ((List.range (M x)).map fun k =>
      (enum (ι x)).map (F x (g x k)).termExpr).map
        (List.map fun e => FExpr.map Fin.val (ofExpr e)) =
      (List.range (M x)).map fun k => (vs x k).map (termOf (ℓ x)) := fun x => by
    rw [List.map_map]
    exact List.map_congr_left fun k _ => img_map_termExpr' (hv x k) (hvs x k)
  have eA : ∀ x, ((List.range (M x)).flatMap fun k =>
      (enum (ι x)).map (F x (g x k)).termExpr).map (fun e => FExpr.map Fin.val (ofExpr e)) =
      ((List.range (M x)).map fun k => (vs x k).map (termOf (ℓ x))).flatten := fun x => by
    rw [List.flatMap_def, List.map_flatten, eL]
  have h1 := Lists.L.bigFlatten.gen_polyTime_erase .plus hΓ'
    (ls := fun x => (List.range (M x)).map fun k => (enum (ι x)).map (F x (g x k)).termExpr)
    ((show PolyTime fun x => (List.range (M x)).map fun k => (vs x k).map (termOf (ℓ x)) by
      fun_prop).congr fun x => (eL x).symm)
  have h2 := Cert.L.sumPerm.gen_polyTime_erase hΓ'
    (as := fun x => (List.range (M x)).flatMap fun k => (enum (ι x)).map (F x (g x k)).termExpr)
    (bs := fun x => ((List.range (M x)).flatMap fun k =>
      (enum (ι x)).map (F x (g x k)).termExpr))
    ((show PolyTime fun x => ((List.range (M x)).map fun k =>
        (vs x k).map (termOf (ℓ x))).flatten by fun_prop).congr fun x => (eA x).symm)
    ((show PolyTime fun x => ((List.range (M x)).map fun k =>
        (vs x k).map (termOf (ℓ x))).flatten by fun_prop).congr fun x => (eA x).symm)
  erase_simp [P.toExprSigma.gen, P.toExprSigma.pack, Certified.L.sumEnumSigma.gen,
    Certified.L.sumEnumSigma.pack, Certified.L.sumFlatMapPerm.gen,
    Certified.L.sumFlatMapPerm.pack, Cert.L.sumFlatMap.gen, Lists.L.bigFlatMap.gen,
    Lists.L.bigFlatMap.pack, enum_sigma, termExpr_sigma, henum, BlockProduct.toExpr,
    List.map_flatMap, List.flatMap_map, fun x k => img_map_termExpr (hv x k) (hvs x k), hΓ]
  fun_prop

@[blueprint "uni:rep-sum-restrict-gen-poly-time"
  (statement := /-- The erased generator of the rule
    $[\![\sum_{a\in\{0,1\}^S}F^{S\mapsto a}]\!]=\sum_a[\![F^{S\mapsto a}]\!]$ is
    polynomial-time in the layout view, the list of the views of the terms (in the enumeration
    of the index set), the view $s$ of $S$, the number $N=2^{|s|}$ in unary and the erased
    context. -/)]
theorem P.toExprSumRestrict.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {ι : α → Type*}
    [∀ x, Fintype (ι x)] [∀ x, FinEnum (ι x)]
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (ι x)}
    {v : (x : α) → ι x → ℤ × List (List ℤ)} (hv : ∀ x i, TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {vs : α → List (ℤ × List (List ℤ))} (hvs : ∀ x, (enum (ι x)).map (v x) = vs x)
    {S : (x : α) → Finset (Fin (ℓ x).2.length)} {s : α → List ℕ}
    (hs : ∀ x, finsetView (ℓ x).2.length (S x) = s x) {N : α → ℕ}
    (hN : ∀ x, N x = 2 ^ (s x).length)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hvsp : PolyTime vs) (hsp : PolyTime s) (hNp : PolyTime N)
    (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSumRestrict.gen (Γ x) (F x) (S x)).map (FStep.map Fin.val) := by
  have h := P.toExprSigma.gen_polyTime_enum hℓ (κ := fun x => S x → Bool) (ι := ι) (M := N)
    (g := fun x => funAt (S x))
    (fun x => by rw [enum_pi_bool, length_enum_finset (S x) (hs x), ← hN x])
    (Γ := Γ) (F := fun x a => (F x).restrict (Layout.fix (S x) a))
    (v := fun x m i => TView.restrictTerm (ℓ x) (fixPV (ℓ x).2.length (s x) m) (v x i))
    (fun x m i => termIs_restrict (hv x i) (fix_enum_get (S x) (hs x) m))
    (vs := fun x m => (vs x).map (TView.restrictTerm (ℓ x) (fixPV (ℓ x).2.length (s x) m)))
    (fun x m => by rw [← hvs x, List.map_map]; rfl) hΓ hℓp hNp
    (by have := polyTime_fst (β := ℕ) hℓp; have := polyTime_fst (β := ℕ) hvsp
        have := polyTime_fst (β := ℕ) hsp; fun_prop) hΓp
  exact h.congr fun x => by simp only [P.toExprSumRestrict.gen, P.toExprSumRestrict.pack]

@[blueprint "uni:rep-sum-restrict-syn-gen-poly-time"
  (statement := /-- The erased generator of the rule
    $[\![\sum_{a\in\{0,1\}^S}F^{S\mapsto a}]\!]=\sum_a[\![F]\!]^{S\mapsto a}$ is
    polynomial-time in the layout view, the views of the terms (as a function of their
    positions), the view $s$ of $S$, the number $N=2^{|s|}$ in unary and the erased
    context. -/)]
theorem P.toExprSumRestrictSyn.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {S : (x : α) → Finset (Fin (ℓ x).2.length)} {s : α → List ℕ}
    (hs : ∀ x, finsetView (ℓ x).2.length (S x) = s x) {N : α → ℕ}
    (hN : ∀ x, N x = 2 ^ (s x).length)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hvp : PolyTime fun q : α × ℕ => v q.1 q.2)
    (hsp : PolyTime s) (hNp : PolyTime N) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSumRestrictSyn.gen (Γ x) (F x) (S x)).map
      (FStep.map Fin.val) := by
  have hvs : ∀ x, (enum (Fin (m x))).map (fun i : Fin (m x) => v x i) =
      (List.range (m x)).map (v x) :=
    fun x => by rw [enum_fin]; exact map_finRange_of_eq (v x) fun i => rfl
  have h1 := P.toExprSumRestrict.gen_polyTime hℓ (Γ := Γ) (F := F)
    (v := fun x (i : Fin (m x)) => v x i) hF hvs hs hN hΓ hℓp (by fun_prop) hsp hNp hΓp
  have h2 := P.toExprRestrict.gen_polyTime (α := α × ℕ) (fun q => hℓ q.1) (m := fun q => m q.1)
    (Γ := fun q => Γ q.1) (F := fun q => F q.1) (v := fun q => v q.1)
    (fun q i => hF q.1 i) (ρ := fun q => Layout.fix (S q.1) (funAt (S q.1) q.2))
    (r := fun q => fixPV (ℓ q.1).2.length (s q.1) q.2)
    (fun q v => fix_enum_get (S q.1) (hs q.1) q.2 v) (fun q => hΓ q.1) (by fun_prop)
    (by fun_prop) (by have := polyTime_fst (β := ℕ) hvp; fun_prop) (by fun_prop) (by fun_prop)
  erase_simp [P.toExprSumRestrictSyn.gen, P.toExprSumRestrictSyn.pack, enum_pi_bool,
    fun x => length_enum_finset (S x) (hs x), ← hN, ofExpr_restrict_toExpr,
    fun x m => img_toExpr_termIs fun i => termIs_restrict (hF x i) (fix_enum_get (S x) (hs x) m),
    fun x => img_toExpr_sumRestrict (v := fun i : Fin (m x) => v x i) (hF x) (S x) (hs x) (hN x),
    enum_fin, hΓ]
  simp only [map_finRange_eq_range, dite_eq_ite] at h1 h2 ⊢
  have hℓ₂ := polyTime_fst (β := ℕ) hℓp
  have hm₂ := polyTime_fst (β := ℕ) hmp
  have hs₂ := polyTime_fst (β := ℕ) hsp
  have hv₂ := polyTime_fst (β := ℕ) hvp
  fun_prop

@[blueprint "uni:rep-sigma-smul-restrict-gen-poly-time"
  (statement := /-- The erased generator of the rule
    $[\![\sum_hk_hF^{\rho_h}]\!]=\sum_hk_h\cdot[\![F]\!]^{\rho_h}$ ($h<M$) is
    polynomial-time in the layout view, the scalars $k_h$ and the views $r_h$ of the partial
    assignments (as functions of $h$), the views of the terms of $F$ (as a function of their
    positions) and the erased context. -/)]
theorem P.toExprSigmaSmulRestrict.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK)
    {m M : α → ℕ} {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {k : (x : α) → Fin (M x) → ℤ} {kN : α → ℕ → ℤ} (hk : ∀ x h, k x h = kN x h)
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ρ : (x : α) → Fin (M x) → Fin (ℓ x).2.length → Option Bool} {r : α → ℕ → PView}
    (hr : ∀ x h v, ρ x h v = (r x h).get v.1)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hMp : PolyTime M)
    (hkp : PolyTime fun q : α × ℕ => kN q.1 q.2) (hvp : PolyTime fun q : α × ℕ => v q.1 q.2)
    (hrp : PolyTime fun q : α × ℕ => r q.1 q.2) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSigmaSmulRestrict.gen (Γ x) (k x) (F x) (ρ x)).map
      (FStep.map Fin.val) := by
  obtain rfl : k = fun x (h : Fin (M x)) => kN x h := funext fun x => funext (hk x)
  obtain rfl : ρ = fun x (h : Fin (M x)) (v : Fin (ℓ x).2.length) => (r x h).get v.1 :=
    funext fun x => funext fun h => funext (hr x h)
  have hS : ∀ x (h : Fin (M x)) (i : Fin (m x)), TermIs (ℓ x) (hℓ x)
      (((F x).restrict fun v => (r x h).get v.1).smul (kN x h)) i
      (TView.smulTerm (kN x h) (TView.restrictTerm (ℓ x) (r x h) (v x i))) :=
    fun x h i => termIs_smul (termIs_restrict (hF x i) fun _ => rfl) _
  have h1 := P.toExprSigma.gen_polyTime hℓ (M := M) (n := fun x _ => m x) (Γ := Γ)
    (F := fun x h => ((F x).restrict fun v => (r x h).get v.1).smul (kN x h))
    (v := fun x h i => TView.smulTerm (kN x h) (TView.restrictTerm (ℓ x) (r x h) (v x i)))
    hS hΓ hℓp hMp (by fun_prop)
    (by have := polyTime_fst (β := ℕ × ℕ) hℓp; fun_prop) hΓp
  have h2 := P.toExprSmulRestrict.gen_polyTime (α := α × ℕ) (fun q => hℓ q.1)
    (m := fun q => m q.1) (Γ := fun q => Γ q.1) (k := fun q => kN q.1 q.2) (F := fun q => F q.1)
    (v := fun q => v q.1) (fun q i => hF q.1 i) (ρ := fun q v => (r q.1 q.2).get v.1)
    (r := fun q => r q.1 q.2) (fun q v => rfl) (fun q => hΓ q.1) (by fun_prop) (by fun_prop)
    hkp (by have := polyTime_fst (β := ℕ) hvp; fun_prop) hrp (by fun_prop)
  erase_simp [P.toExprSigmaSmulRestrict.gen, P.toExprSigmaSmulRestrict.pack, enum_fin,
    ofExpr_restrict_toExpr, fun x => img_toExpr_sigma (ℓ x) (hℓ x) (hS x),
    fun x h => img_toExpr_termIs (hS x h),
    fun x (h : Fin (M x)) => img_toExpr_termIs fun i => termIs_restrict (hF x i)
      (fun v => (rfl : (r x h).get v.1 = (r x h).get v.1)), hΓ]
  simp only [map_finRange_eq_range, dite_eq_ite, List.flatMap_def] at h1 h2 ⊢
  have hℓ₂ := polyTime_fst (β := ℕ) hℓp
  have hm₂ := polyTime_fst (β := ℕ) hmp
  have hv₂ := polyTime_fst (β := ℕ) hvp
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- the unfolded generator of `sum_neg` (through `big_op`) is a large term
@[blueprint "uni:rep-neg-sigma-gen-poly-time"
  (statement := /-- The erased generator of the rule for the negative of a representation over
    $\{0,\dots,M-1\}\times\{0,\dots,m-1\}$ (a dependent sum) is polynomial-time in the
    layout view, the views of the terms (as a function of the two positions) and the erased
    context. -/)]
theorem P.toExprNeg.gen_polyTime_sigma {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {M m : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) ((_ : Fin (M x)) × Fin (m x))}
    {w : α → ℕ → ℕ → ℤ × List (List ℤ)}
    (hG : ∀ x (k : Fin (M x)) (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (G x) ⟨k, i⟩ (w x k i))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hMp : PolyTime M) (hmp : PolyTime m)
    (hwp : PolyTime fun q : α × ℕ × ℕ => w q.1 q.2.1 q.2.2) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprNeg.gen (Γ x) (G x)).map (FStep.map Fin.val) := by
  have hΓ' : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val :=
    hΓp.congr fun x => (hΓ x).symm
  have iT := fun x k i => img_termExpr_termIs (hG x k i)
  have h1 := Lists.L.bigFlatten.gen_polyTime_erase .plus hΓ'
    (ls := fun x => (enum ((_ : Fin (M x)) × Fin (m x))).map fun p =>
      [(G x).termExpr p, ((G x).termExpr p).neg])
    ((show PolyTime fun x => ((List.range (M x)).map fun k => (List.range (m x)).map fun i =>
        [termOf (ℓ x) (w x k i), (termOf (ℓ x) (w x k i)).neg]).flatten by
      have := polyTime_fst (β := ℕ) hℓp; have := polyTime_fst (β := ℕ) hmp
      have := polyTime_fst (β := ℕ × ℕ) hℓp
      fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_enum_sigma_fin _ fun k i => by simp [ofExpr, FExpr.map, iT]).symm)
  have h2 := Lists.L.bigPerm.gen_polyTime_erase .plus hΓ'
    (as := fun x => ((enum ((_ : Fin (M x)) × Fin (m x))).map fun p =>
      [(G x).termExpr p, ((G x).termExpr p).neg]).flatten)
    (bs := fun x => (enum ((_ : Fin (M x)) × Fin (m x))).map (G x).termExpr ++
      (enum ((_ : Fin (M x)) × Fin (m x))).map fun p => ((G x).termExpr p).neg)
    ((show PolyTime fun x => (((List.range (M x)).map fun k => (List.range (m x)).map fun i =>
        [termOf (ℓ x) (w x k i), (termOf (ℓ x) (w x k i)).neg]).flatten).flatten by
      have := polyTime_fst (β := ℕ) hℓp; have := polyTime_fst (β := ℕ) hmp
      have := polyTime_fst (β := ℕ × ℕ) hℓp
      fun_prop).congr fun x => by
      rw [List.map_flatten, List.map_map]
      exact congrArg List.flatten
        (map_enum_sigma_fin _ fun k i => by simp [ofExpr, FExpr.map, iT]).symm)
    ((show PolyTime fun x => ((List.range (M x)).map fun k => (List.range (m x)).map fun i =>
        termOf (ℓ x) (w x k i)).flatten ++ ((List.range (M x)).map fun k =>
        (List.range (m x)).map fun i => (termOf (ℓ x) (w x k i)).neg).flatten by
      have := polyTime_fst (β := ℕ) hℓp; have := polyTime_fst (β := ℕ) hmp
      have := polyTime_fst (β := ℕ × ℕ) hℓp
      fun_prop).congr fun x => by
      rw [List.map_append, List.map_map, List.map_map]
      exact congrArg₂ (· ++ ·) (map_enum_sigma_fin _ fun k i => by simp [iT]).symm
        (map_enum_sigma_fin _ fun k i => by simp [ofExpr, FExpr.map, iT]).symm)
  have h3 := Lists.L.bigAppend.gen_polyTime_erase .plus hΓ'
    (as := fun x => (enum ((_ : Fin (M x)) × Fin (m x))).map (G x).termExpr)
    (bs := fun x => (enum ((_ : Fin (M x)) × Fin (m x))).map fun p => ((G x).termExpr p).neg)
    ((show PolyTime fun x => ((List.range (M x)).map fun k => (List.range (m x)).map fun i =>
        termOf (ℓ x) (w x k i)).flatten by
      have := polyTime_fst (β := ℕ) hℓp; have := polyTime_fst (β := ℕ) hmp
      have := polyTime_fst (β := ℕ × ℕ) hℓp
      fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_enum_sigma_fin _ fun k i => by simp [iT]).symm)
    ((show PolyTime fun x => ((List.range (M x)).map fun k => (List.range (m x)).map fun i =>
        (termOf (ℓ x) (w x k i)).neg).flatten by
      have := polyTime_fst (β := ℕ) hℓp; have := polyTime_fst (β := ℕ) hmp
      have := polyTime_fst (β := ℕ × ℕ) hℓp
      fun_prop).congr fun x => by
      rw [List.map_map]
      exact (map_enum_sigma_fin _ fun k i => by simp [ofExpr, FExpr.map, iT]).symm)
  have hG' : ∀ x (p : (_ : Fin (M x)) × Fin (m x)), TermIs (ℓ x) (hℓ x) (G x) p
      (w x p.1 p.2) := fun x p => hG x p.1 p.2
  erase_simp [P.toExprNeg.gen, P.toExprNeg.pack, P.termExprNeg.gen, P.termExprNeg.pack,
    lcert_unfold, Lists.L.bigOp.gen, Lists.L.bigOp.pack, List.map_flatten,
    fun x p => img_tabExpr_termIs (hG' x p), fun x p => img_termExpr_termIs (hG' x p),
    fun x p => img_termExpr_termIs (termIs_neg (hG' x p)),
    LView.map_blockVars, hΓ, fun x p => (hG' x p).1]
  simp only [enum_sigma, enum_fin, List.map_map, Function.comp_def, List.flatMap_def,
    List.map_flatten] at h1 h2 h3 ⊢
  simp only [map_finRange_eq_range, dite_eq_ite] at h1 h2 h3 ⊢
  have hℓ₂ := polyTime_fst (β := ℕ) hℓp
  have hm₂ := polyTime_fst (β := ℕ) hmp
  have hℓ₃ := polyTime_fst (β := ℕ) hℓ₂
  have hΓ₂ := polyTime_fst (β := ℕ) hΓp
  have hw₂ : PolyTime fun q : (α × ℕ) × ℕ => w q.1.1 q.1.2 q.2 :=
    hwp.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop)
  fun_prop

set_option maxHeartbeats 1000000 in
-- the images of the two index sets are large terms
@[blueprint "uni:rep-sub-sigma-gen-poly-time"
  (statement := /-- The erased generator of the rule for the difference $[\![F-G]\!]$, $F$ over
    $\{0,\dots,m-1\}$ and $G$ over $\{0,\dots,M-1\}\times\{0,\dots,m'-1\}$ (a dependent
    sum), is polynomial-time in the layout view, the views of the terms (as functions of their
    positions) and the erased context. -/)]
theorem P.toExprSub.gen_polyTime_sigma {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m M m' : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) ((_ : Fin (M x)) × Fin (m' x))}
    {v : α → ℕ → ℤ × List (List ℤ)} {w : α → ℕ → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    (hG : ∀ x (k : Fin (M x)) (i : Fin (m' x)), TermIs (ℓ x) (hℓ x) (G x) ⟨k, i⟩ (w x k i))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hMp : PolyTime M) (hm'p : PolyTime m')
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2)
    (hwp : PolyTime fun q : α × ℕ × ℕ => w q.1 q.2.1 q.2.2) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSub.gen (Γ x) (F x) (G x)).map (FStep.map Fin.val) := by
  have hG' : ∀ x (p : (_ : Fin (M x)) × Fin (m' x)), TermIs (ℓ x) (hℓ x) (G x) p
      (w x p.1 p.2) := fun x p => hG x p.1 p.2
  have hvs : ∀ x, (enum (Fin (m x))).map (fun i : Fin (m x) => v x i) =
      (List.range (m x)).map (v x) :=
    fun x => by rw [enum_fin]; exact map_finRange_of_eq (v x) fun i => rfl
  have hws : ∀ x, (enum ((_ : Fin (M x)) × Fin (m' x))).map
      (fun p => TView.smulTerm (-1) (w x p.1 p.2)) =
      ((List.range (M x)).map fun k => (List.range (m' x)).map fun i =>
        TView.smulTerm (-1) (w x k i)).flatten :=
    fun x => map_enum_sigma_fin _ fun k i => rfl
  have hw₂ : PolyTime fun q : (α × ℕ) × ℕ => w q.1.1 q.1.2 q.2 :=
    hwp.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop)
  have h1 := P.toExprAdd.gen_polyTime hℓ (Γ := Γ) (F := F) (G := fun x => (G x).neg)
    (v := fun x (i : Fin (m x)) => v x i)
    (w := fun x p => TView.smulTerm (-1) (w x p.1 p.2)) (fun x i => hF x i)
    (fun x p => termIs_neg (hG' x p)) hvs hws hΓ hℓp (by fun_prop)
    (by have := polyTime_fst (β := ℕ) hm'p; fun_prop) hΓp
  have h2 := P.toExprNeg.gen_polyTime_sigma hℓ hG hΓ hℓp hMp hm'p hwp hΓp
  have e1 := fun x => img_toExpr_termIs (F := (F x).add (G x).neg)
    (v := Sum.elim (fun i : Fin (m x) => v x i) fun p => TView.smulTerm (-1) (w x p.1 p.2))
    fun i => i.rec (fun i => termIs_add_inl _ (hF x i)) fun p => termIs_add_inr _
      (termIs_neg (hG' x p))
  have e2 := fun x => img_toExpr_termIs fun p => termIs_neg (hG' x p)
  erase_simp [P.toExprSub.gen, P.toExprSub.pack, e1, e2,
    fun x => img_toExpr_termIs (hF x), fun x => img_toExpr_termIs (hG' x), hΓ]
  simp only [enum_sum, enum_sigma, enum_fin, List.map_map, Function.comp_def, List.flatMap_def,
    List.map_flatten, List.map_append, Sum.elim_inl, Sum.elim_inr]
  simp only [map_finRange_eq_range, dite_eq_ite]
  fun_prop

set_option maxHeartbeats 1000000 in
-- the images of the two index sets are large terms
@[blueprint "uni:rep-sub-sigma-smul-restrict-gen-poly-time"
  (statement := /-- The erased generator of the rule
    $[\![k_0F^{\rho_0}-\sum_hk_hF^{\rho_h}]\!]=k_0\cdot[\![F]\!]^{\rho_0}+
    \bigl(-\sum_hk_h\cdot[\![F]\!]^{\rho_h}\bigr)$ ($h<M$) is polynomial-time in the
    layout view, $k_0$, the view $r_0$ of $\rho_0$, the scalars $k_h$ and the views $r_h$ of the
    $\rho_h$ (as functions of $h$), the views of the terms of $F$ (as a function of their
    positions) and the erased context. -/)]
theorem P.toExprSubSigmaSmulRestrict.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK)
    {m M : α → ℕ} {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))} {k₀ : α → ℤ}
    {ρ₀ : (x : α) → Fin (ℓ x).2.length → Option Bool} {r₀ : α → PView}
    (hr₀ : ∀ x v, ρ₀ x v = (r₀ x).get v.1)
    {k : (x : α) → Fin (M x) → ℤ} {kN : α → ℕ → ℤ} (hk : ∀ x h, k x h = kN x h)
    {ρ : (x : α) → Fin (M x) → Fin (ℓ x).2.length → Option Bool} {r : α → ℕ → PView}
    (hr : ∀ x h v, ρ x h v = (r x h).get v.1)
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {v : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hMp : PolyTime M) (hk₀p : PolyTime k₀)
    (hr₀p : PolyTime r₀) (hkp : PolyTime fun q : α × ℕ => kN q.1 q.2)
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2)
    (hrp : PolyTime fun q : α × ℕ => r q.1 q.2) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSubSigmaSmulRestrict.gen (Γ x) (k₀ x) (ρ₀ x) (k x) (ρ x)
      (F x)).map (FStep.map Fin.val) := by
  have h3 := P.toExprSigmaSmulRestrict.gen_polyTime hℓ hk hF hr hΓ hℓp hmp hMp hkp hvp hrp hΓp
  have h2 := P.toExprSmulRestrict.gen_polyTime hℓ (k := k₀) hF hr₀ hΓ hℓp hmp hk₀p hvp hr₀p
    hΓp
  obtain rfl : k = fun x (h : Fin (M x)) => kN x h := funext fun x => funext (hk x)
  obtain rfl : ρ = fun x (h : Fin (M x)) (v : Fin (ℓ x).2.length) => (r x h).get v.1 :=
    funext fun x => funext fun h => funext (hr x h)
  have hS : ∀ x (h : Fin (M x)) (i : Fin (m x)), TermIs (ℓ x) (hℓ x)
      (BlockProduct.sigma fun h : Fin (M x) =>
        ((F x).restrict fun v => (r x h).get v.1).smul (kN x h)) ⟨h, i⟩
      (TView.smulTerm (kN x h) (TView.restrictTerm (ℓ x) (r x h) (v x i))) :=
    fun x h i => termIs_sigma _ (termIs_smul (termIs_restrict (hF x i) fun _ => rfl) _)
  have hS₀ : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (((F x).restrict (ρ₀ x)).smul (k₀ x)) i
      (TView.smulTerm (k₀ x) (TView.restrictTerm (ℓ x) (r₀ x) (v x i))) :=
    fun x i => termIs_smul (termIs_restrict (hF x i) (hr₀ x)) _
  have h1 := P.toExprSub.gen_polyTime_sigma hℓ (Γ := Γ)
    (v := fun x i => TView.smulTerm (k₀ x) (TView.restrictTerm (ℓ x) (r₀ x) (v x i)))
    (w := fun x h i => TView.smulTerm (kN x h) (TView.restrictTerm (ℓ x) (r x h) (v x i)))
    hS₀ hS hΓ hℓp hmp hMp hmp
    (by have := polyTime_fst (β := ℕ) hvp; fun_prop)
    (by have := polyTime_fst (β := ℕ × ℕ) hℓp; fun_prop) hΓp
  have hS₁ : ∀ x (h : Fin (M x)) (i : Fin (m x)), TermIs (ℓ x) (hℓ x)
      (((F x).restrict fun v => (r x h).get v.1).smul (kN x h)) i
      (TView.smulTerm (kN x h) (TView.restrictTerm (ℓ x) (r x h) (v x i))) :=
    fun x h i => termIs_smul (termIs_restrict (hF x i) fun _ => rfl) _
  have e1 := fun x => img_toExpr_termIs
    (F := (((F x).restrict (ρ₀ x)).smul (k₀ x)).sub (BlockProduct.sigma fun h : Fin (M x) =>
        ((F x).restrict fun v => (r x h).get v.1).smul (kN x h)))
    (v := Sum.elim (fun i : Fin (m x) =>
        TView.smulTerm (k₀ x) (TView.restrictTerm (ℓ x) (r₀ x) (v x i)))
      fun p => TView.smulTerm (-1)
        (TView.smulTerm (kN x p.1) (TView.restrictTerm (ℓ x) (r x p.1) (v x p.2))))
    fun i => i.rec (fun i => termIs_sub_inl _ (hS₀ x i)) fun p => termIs_sub_inr _ (hS x p.1 p.2)
  obtain ⟨B1, hB1, eB1⟩ := polyTime_abstract h1
  obtain ⟨B2, hB2, eB2⟩ := polyTime_abstract h2
  obtain ⟨B3, hB3, eB3⟩ := polyTime_abstract h3
  clear h1 h2 h3
  erase_simp [P.toExprSubSigmaSmulRestrict.gen, P.toExprSubSigmaSmulRestrict.pack, eB1, eB2, eB3,
    e1,
    ofExpr_restrict_toExpr, fun x => img_toExpr_termIs (hS₀ x),
    fun x => img_toExpr_sigma (ℓ x) (hℓ x) (hS₁ x),
    fun x => img_toExpr_termIs fun i => termIs_restrict (hF x i) (hr₀ x),
    fun x (h : Fin (M x)) => img_toExpr_termIs fun i => termIs_restrict (hF x i)
      (fun v => (rfl : (r x h).get v.1 = (r x h).get v.1)), hΓ]
  simp only [enum_sum, enum_sigma, enum_fin, List.map_map, Function.comp_def, List.flatMap_def,
    List.map_flatten, List.map_append, Sum.elim_inl, Sum.elim_inr]
  simp only [map_finRange_eq_range, dite_eq_ite]
  have hℓ₂ := polyTime_fst (β := ℕ) hℓp
  have hm₂ := polyTime_fst (β := ℕ) hmp
  have hv₂ := polyTime_fst (β := ℕ) hvp
  have hr₀₂ := polyTime_fst (β := ℕ) hr₀p
  have hk₀₂ := polyTime_fst (β := ℕ) hk₀p
  clear e1 hS hS₀ hS₁ hk hr hF hr₀ hΓ eB1 eB2 eB3
  fun_prop

set_option maxHeartbeats 1000000 in
-- the unfolded generators of the double sum are large terms
@[blueprint "uni:rep-mul-gen-poly-time"
  (statement := /-- The erased generator of the rule for the product
    $[\![F\cdot G]\!]=[\![F]\!]\cdot[\![G]\!]$ is polynomial-time in the layout view, the
    views of the terms of $F$ and of $G$ (as functions of their positions) and the erased
    context. -/)]
theorem P.toExprMul.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m m' : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m' x))}
    {v w : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    (hG : ∀ x (i : Fin (m' x)), TermIs (ℓ x) (hℓ x) (G x) i (w x i))
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hm'p : PolyTime m')
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2) (hwp : PolyTime fun q : α × ℕ => w q.1 q.2)
    (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprMul.gen (Γ x) (F x) (G x)).map (FStep.map Fin.val) := by
  have hΓ' : PolyTime fun x => (Γ x).map fun P => (ofAtom P).map Fin.val :=
    hΓp.congr fun x => (hΓ x).symm
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hm₁ := polyTime_fst (β := ℕ) hm'p
  have hv₁ := polyTime_fst (β := ℕ) hvp
  have hw₁ := polyTime_fst (β := ℕ) hwp
  have hFG : ∀ x (a : Fin (m x)) (b : Fin (m' x)), TermIs (ℓ x) (hℓ x) ((F x).mul (G x)) (a, b)
      (TView.mulTerm (v x a) (w x b)) := fun x a b => termIs_mul (hF x a) (hG x b)
  /- the boxes: rectangular distributivity -/
  have h1 := Cert.Example.L.sumMulSum.gen_polyTime_erase
    (as := fun x => (enum (Fin (m x))).map (F x).termExpr)
    (bs := fun x => (enum (Fin (m' x))).map (G x).termExpr)
    ((show PolyTime fun x => (List.range (m x)).map fun j => termOf (ℓ x) (v x j) by
      fun_prop).congr fun x => by
      rw [enum_fin, List.map_map]
      exact (map_finRange_of_eq _ fun i => img_termExpr_termIs (hF x i)).symm)
    ((show PolyTime fun x => (List.range (m' x)).map fun j => termOf (ℓ x) (w x j) by
      fun_prop).congr fun x => by
      rw [enum_fin, List.map_map]
      exact (map_finRange_of_eq _ fun i => img_termExpr_termIs (hG x i)).symm)
  /- the products of two terms, in list form at the positions -/
  have h2 := Cert.L.termMulL.gen_polyTime_erase (α := α × ℕ × ℕ) (n := fun q => (ℓ q.1).2.length)
    (Γ := fun q => Γ q.1) (Lb := fun q => (ℓ q.1).1) (cF := fun q => (v q.1 q.2.1).1)
    (cG := fun q => (w q.1 q.2.2).1) (A := fun q => (F q.1).tabAtPos q.2.1)
    (B := fun q => (G q.1).tabAtPos q.2.2) (C := fun q => (F q.1).mulTabAtPos (G q.1) q.2.1 q.2.2)
    (Y := fun q => Layout.blockVars ((ℓ q.1).blk (hℓ q.1)))
    (TA := fun q k => if q.2.1 < m q.1 then
      FExpr.tab ((ℓ q.1).blockVarsN k) ((v q.1 q.2.1).2.getD k []) else FExpr.const 0)
    (TB := fun q k => if q.2.2 < m' q.1 then
      FExpr.tab ((ℓ q.1).blockVarsN k) ((w q.1 q.2.2).2.getD k []) else FExpr.const 0)
    (TC := fun q k => if q.2.1 < m q.1 ∧ q.2.2 < m' q.1 then
      FExpr.tab ((ℓ q.1).blockVarsN k)
        ((TView.mulTerm (v q.1 q.2.1) (w q.1 q.2.2)).2.getD k []) else FExpr.const 0)
    (YN := fun q k => (ℓ q.1).blockVarsN k)
    (fun q k => by
      simp only [tabAtPos]
      split_ifs with h
      · exact img_tabExpr_termIs (hF q.1 ⟨q.2.1, h⟩) k
      · rfl)
    (fun q k => by
      simp only [tabAtPos]
      split_ifs with h
      · exact img_tabExpr_termIs (hG q.1 ⟨q.2.2, h⟩) k
      · rfl)
    (fun q k => by
      simp only [mulTabAtPos]
      split_ifs with h
      · exact img_tabExpr_termIs (hFG q.1 ⟨q.2.1, h.1⟩ ⟨q.2.2, h.2⟩) k
      · rfl)
    (fun q k => LView.map_blockVars _ _ k) (polyTime_fst (β := ℕ × ℕ) hΓ') (by fun_prop)
    (by fun_prop) (by fun_prop)
    (by
      have := polyTime_fst (β := ℕ) hℓ₁; have := polyTime_fst (β := ℕ) hmp
      have hv' : PolyTime fun q : (α × ℕ × ℕ) × ℕ => v q.1.1 q.1.2.1 :=
        hvp.comp (g := fun q : (α × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (by fun_prop)
      fun_prop)
    (by
      have := polyTime_fst (β := ℕ) hℓ₁; have := polyTime_fst (β := ℕ) hm'p
      have hw' : PolyTime fun q : (α × ℕ × ℕ) × ℕ => w q.1.1 q.1.2.2 :=
        hwp.comp (g := fun q : (α × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.2)) (by fun_prop)
      fun_prop)
    (by
      have := polyTime_fst (β := ℕ) hℓ₁; have := polyTime_fst (β := ℕ) hm'p
      have := polyTime_fst (β := ℕ) hmp
      have hv' : PolyTime fun q : (α × ℕ × ℕ) × ℕ => v q.1.1 q.1.2.1 :=
        hvp.comp (g := fun q : (α × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (by fun_prop)
      have hw' : PolyTime fun q : (α × ℕ × ℕ) × ℕ => w q.1.1 q.1.2.2 :=
        hwp.comp (g := fun q : (α × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.2)) (by fun_prop)
      fun_prop)
    (by have := polyTime_fst (β := ℕ) hℓ₁; fun_prop)
  /- the double sum as a sum over the pairs -/
  have eP : ∀ x, ((enum (Fin (m x))).map fun a => (enum (Fin (m' x))).map fun b =>
      ((F x).mul (G x)).termExpr (a, b)).map (List.map fun e => FExpr.map Fin.val (ofExpr e)) =
      (List.range (m x)).map fun j => (List.range (m' x)).map fun j' =>
        termOf (ℓ x) (TView.mulTerm (v x j) (w x j')) := fun x => by
    simp only [enum_fin, List.map_map]
    refine map_finRange_of_eq _ fun a => ?_
    simp only [Function.comp_apply, List.map_map]
    exact map_finRange_of_eq _ fun b => img_termExpr_termIs (hFG x a b)
  have h3 := Lists.L.bigFlatten.gen_polyTime_erase .plus hΓ'
    (ls := fun x => (enum (Fin (m x))).map fun a => (enum (Fin (m' x))).map fun b =>
      ((F x).mul (G x)).termExpr (a, b))
    ((show PolyTime fun x => (List.range (m x)).map fun j => (List.range (m' x)).map fun j' =>
        termOf (ℓ x) (TView.mulTerm (v x j) (w x j')) by fun_prop).congr fun x => (eP x).symm)
  have h4 := Cert.L.sumPerm.gen_polyTime_erase hΓ'
    (as := fun x => (enum (Fin (m x))).flatMap fun a => (enum (Fin (m' x))).map fun b =>
      ((F x).mul (G x)).termExpr (a, b))
    (bs := fun x => (enum (Fin (m x) × Fin (m' x))).map ((F x).mul (G x)).termExpr)
    ((show PolyTime fun x => ((List.range (m x)).map fun j => (List.range (m' x)).map fun j' =>
        termOf (ℓ x) (TView.mulTerm (v x j) (w x j'))).flatten by fun_prop).congr fun x => by
      rw [← eP x, List.flatMap_def, List.map_flatten])
    ((show PolyTime fun x => ((List.range (m x)).map fun j => (List.range (m' x)).map fun j' =>
        termOf (ℓ x) (TView.mulTerm (v x j) (w x j'))).flatten by fun_prop).congr fun x => by
      rw [← eP x]
      simp only [enum_prod, SProd.sprod, List.product, List.flatMap_def, List.map_flatten,
        List.map_map, Function.comp_def])
  obtain ⟨B1, hB1, eB1⟩ := polyTime_abstract h1
  obtain ⟨B2, hB2, eB2⟩ := polyTime_abstract h2
  obtain ⟨B3, hB3, eB3⟩ := polyTime_abstract h3
  obtain ⟨B4, hB4, eB4⟩ := polyTime_abstract h4
  have eB2' : ∀ x j j', (Cert.L.termMulL (Γ x) (ℓ x).1 (v x j).1 (w x j').1 ((F x).tabAtPos j)
      ((G x).tabAtPos j') ((F x).mulTabAtPos (G x) j j')
      (Layout.blockVars ((ℓ x).blk (hℓ x)))).map (FStep.map Fin.val) = B2 (x, j, j') :=
    fun x j j' => eB2 (x, j, j')
  clear h1 h2 h3 h4 eB2
  erase_simp [P.toExprMul.gen, P.toExprMul.pack, Lists.L.weaken.gen, Lists.L.weaken.pack,
    Certified.L.sumEnumProd.gen, Certified.L.sumEnumProd.pack, Certified.L.sumFlatMapPerm.gen,
    Certified.L.sumFlatMapPerm.pack, Cert.L.sumFlatMap.gen, Lists.L.bigFlatMap.gen,
    Lists.L.bigFlatMap.pack, P.termExprMul.gen_eq_pos, fun x i => (hF x i).1,
    fun x i => (hG x i).1, eB1, eB2', eB3, eB4, fun x i => img_termExpr_termIs (hF x i),
    fun x i => img_termExpr_termIs (hG x i),
    fun x (p : Fin (m x) × Fin (m' x)) => img_termExpr_termIs (hFG x p.1 p.2),
    fun x a b => img_termExpr_termIs (hFG x a b), hΓ]
  clear eB1 eB2' eB3 eB4
  simp only [enum_prod, SProd.sprod, List.product, enum_fin, List.map_map, Function.comp_def,
    List.flatMap_def, List.map_flatten, fun x a b => img_termExpr_termIs (hFG x a b)]
  simp only [map_finRange_eq_range, dite_eq_ite]
  have hB₂ : PolyTime fun q : (α × ℕ) × ℕ => B2 (q.1.1, q.1.2, q.2) :=
    hB2.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.1.2, q.2)) (by fun_prop)
  have hℓ₂ := polyTime_fst (β := ℕ) hℓ₁
  have hv₂ := polyTime_fst (β := ℕ) hv₁
  have hm₂ := polyTime_fst (β := ℕ) hmp
  have hm₃ := polyTime_fst (β := ℕ) hm₁
  have hΓ₂ := polyTime_fst (β := ℕ) hΓp
  have hΓ₃ := polyTime_fst (β := ℕ) hΓ₂
  fun_prop

set_option maxHeartbeats 1000000 in
-- the images of the restricted products are large terms
@[blueprint "uni:rep-sum-restrict-mul-term-gen-poly-time"
  (statement := /-- The erased generator of one term of the sum of the restrictions of a
    product, $[\![(F\cdot G)^{S\mapsto a}]\!]=[\![F]\!]^{S\mapsto a}\cdot
    [\![G]\!]^{S\mapsto a}$, is polynomial-time in the layout view, the views of the terms of
    $F$ and of $G$ (as functions of their positions), the view $r$ of the partial assignment
    $S\mapsto a$ and the erased context. -/)]
theorem P.sumRestrictMulTerm.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK) {m m' : α → ℕ}
    {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m' x))}
    {v w : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    (hG : ∀ x (i : Fin (m' x)), TermIs (ℓ x) (hℓ x) (G x) i (w x i))
    {S : (x : α) → Finset (Fin (ℓ x).2.length)} {a : (x : α) → S x → Bool} {r : α → PView}
    (hr : ∀ x v, Layout.fix (S x) (a x) v = (r x).get v.1)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hm'p : PolyTime m')
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2) (hwp : PolyTime fun q : α × ℕ => w q.1 q.2)
    (hrp : PolyTime r) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.sumRestrictMulTerm.gen (Γ x) (F x) (G x) (S x) (a x)).map
      (FStep.map Fin.val) := by
  have hFr : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) ((F x).restrict (Layout.fix (S x) (a x))) i
      (TView.restrictTerm (ℓ x) (r x) (v x i)) := fun x i => termIs_restrict (hF x i) (hr x)
  have hGr : ∀ x (i : Fin (m' x)), TermIs (ℓ x) (hℓ x) ((G x).restrict (Layout.fix (S x) (a x)))
      i (TView.restrictTerm (ℓ x) (r x) (w x i)) := fun x i => termIs_restrict (hG x i) (hr x)
  have h1 := P.toExprMul.gen_polyTime hℓ
    (v := fun x i => TView.restrictTerm (ℓ x) (r x) (v x i))
    (w := fun x i => TView.restrictTerm (ℓ x) (r x) (w x i)) hFr hGr hΓ hℓp hmp hm'p
    (by have := polyTime_fst (β := ℕ) hℓp; have := polyTime_fst (β := ℕ) hrp; fun_prop)
    (by have := polyTime_fst (β := ℕ) hℓp; have := polyTime_fst (β := ℕ) hrp; fun_prop) hΓp
  have h2 := P.toExprRestrict.gen_polyTime hℓ hF hr hΓ hℓp hmp hvp hrp hΓp
  have h3 := P.toExprRestrict.gen_polyTime hℓ hG hr hΓ hℓp hm'p hwp hrp hΓp
  obtain ⟨B1, hB1, eB1⟩ := polyTime_abstract h1
  obtain ⟨B2, hB2, eB2⟩ := polyTime_abstract h2
  obtain ⟨B3, hB3, eB3⟩ := polyTime_abstract h3
  clear h1 h2 h3
  have e1 := fun x => img_toExpr_termIs (F := ((F x).restrict (Layout.fix (S x) (a x))).mul
    ((G x).restrict (Layout.fix (S x) (a x))))
    (v := fun p => TView.mulTerm (TView.restrictTerm (ℓ x) (r x) (v x p.1))
      (TView.restrictTerm (ℓ x) (r x) (w x p.2))) fun p => termIs_mul (hFr x p.1) (hGr x p.2)
  erase_simp [P.sumRestrictMulTerm.gen, P.sumRestrictMulTerm.pack, eB1, eB2, eB3, e1,
    ofExpr_restrict_toExpr, fun x => img_toExpr_termIs (hFr x),
    fun x => img_toExpr_termIs (hGr x), hΓ]
  clear eB1 eB2 eB3 e1
  simp only [enum_prod, SProd.sprod, List.product, enum_fin, List.map_map, Function.comp_def,
    List.flatMap_def, List.map_flatten]
  simp only [map_finRange_eq_range, dite_eq_ite]
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hr₁ := polyTime_fst (β := ℕ) hrp
  have hℓ₂ := polyTime_fst (β := ℕ) hℓ₁
  have hr₂ := polyTime_fst (β := ℕ) hr₁
  have hm₁ := polyTime_fst (β := ℕ) hm'p
  have hv₁ := polyTime_fst (β := ℕ) hvp
  fun_prop

set_option maxHeartbeats 1000000 in
-- the images of the restricted products are large terms
@[blueprint "uni:rep-sum-restrict-mul-gen-poly-time"
  (statement := /-- The erased generator of the rule
    $[\![\sum_{a\in\{0,1\}^S}(F\cdot G)^{S\mapsto a}]\!]=
    \sum_a[\![F]\!]^{S\mapsto a}\cdot[\![G]\!]^{S\mapsto a}$ is polynomial-time in the layout
    view, the views of the terms of $F$ and of $G$ (as functions of their positions), the view
    $s$ of $S$, the number $N=2^{|s|}$ in unary and the erased context. -/)]
theorem P.toExprSumRestrictMul.gen_polyTime {ℓ : α → LView} (hℓ : ∀ x, (ℓ x).OK)
    {m m' : α → ℕ} {Γ : (x : α) → List (Atom (Fin (ℓ x).2.length))}
    {F : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m x))}
    {G : (x : α) → BlockProduct ((ℓ x).blk (hℓ x)) (Fin (m' x))}
    {v w : α → ℕ → ℤ × List (List ℤ)}
    (hF : ∀ x (i : Fin (m x)), TermIs (ℓ x) (hℓ x) (F x) i (v x i))
    (hG : ∀ x (i : Fin (m' x)), TermIs (ℓ x) (hℓ x) (G x) i (w x i))
    {S : (x : α) → Finset (Fin (ℓ x).2.length)} {s : α → List ℕ}
    (hs : ∀ x, finsetView (ℓ x).2.length (S x) = s x) {N : α → ℕ}
    (hN : ∀ x, N x = 2 ^ (s x).length)
    {ΓN : α → List (FAtom ℕ)} (hΓ : ∀ x, (Γ x).map (fun P => (ofAtom P).map Fin.val) = ΓN x)
    (hℓp : PolyTime ℓ) (hmp : PolyTime m) (hm'p : PolyTime m')
    (hvp : PolyTime fun q : α × ℕ => v q.1 q.2) (hwp : PolyTime fun q : α × ℕ => w q.1 q.2)
    (hsp : PolyTime s) (hNp : PolyTime N) (hΓp : PolyTime ΓN) :
    PolyTime fun x => (P.toExprSumRestrictMul.gen (Γ x) (F x) (G x) (S x)).map
      (FStep.map Fin.val) := by
  have hFG : ∀ x (p : Fin (m x) × Fin (m' x)), TermIs (ℓ x) (hℓ x) ((F x).mul (G x)) p
      (TView.mulTerm (v x p.1) (w x p.2)) := fun x p => termIs_mul (hF x p.1) (hG x p.2)
  have hvs : ∀ x, (enum (Fin (m x) × Fin (m' x))).map (fun p => TView.mulTerm (v x p.1) (w x p.2))
      = ((List.range (m x)).map fun j => (List.range (m' x)).map fun j' =>
        TView.mulTerm (v x j) (w x j')).flatten := fun x => by
    simp only [enum_prod, SProd.sprod, List.product, enum_fin, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def]
    congr 1
    refine map_finRange_of_eq _ fun a => ?_
    exact map_finRange_of_eq _ fun b => rfl
  have h1 := P.toExprSumRestrict.gen_polyTime hℓ (Γ := Γ) (F := fun x => (F x).mul (G x))
    (v := fun x p => TView.mulTerm (v x p.1) (w x p.2)) hFG hvs hs hN hΓ hℓp
    (by have := polyTime_fst (β := ℕ) hm'p; have := polyTime_fst (β := ℕ) hvp; fun_prop)
    hsp hNp hΓp
  have h2 := P.sumRestrictMulTerm.gen_polyTime (α := α × ℕ) (fun q => hℓ q.1)
    (m := fun q => m q.1) (m' := fun q => m' q.1) (Γ := fun q => Γ q.1) (F := fun q => F q.1)
    (G := fun q => G q.1) (v := fun q => v q.1) (w := fun q => w q.1)
    (fun q i => hF q.1 i) (fun q i => hG q.1 i) (S := fun q => S q.1)
    (a := fun q => funAt (S q.1) q.2) (r := fun q => fixPV (ℓ q.1).2.length (s q.1) q.2)
    (fun q v => fix_enum_get (S q.1) (hs q.1) q.2 v) (fun q => hΓ q.1) (by fun_prop)
    (by fun_prop) (by fun_prop) (by have := polyTime_fst (β := ℕ) hvp; fun_prop)
    (by have := polyTime_fst (β := ℕ) hwp; fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨B1, hB1, eB1⟩ := polyTime_abstract h1
  obtain ⟨B2, hB2, eB2⟩ := polyTime_abstract h2
  have eB2' : ∀ x k, (P.sumRestrictMulTerm.gen (Γ x) (F x) (G x) (S x)
      (funAt (S x) k)).map (FStep.map Fin.val) = B2 (x, k) := fun x k => eB2 (x, k)
  clear h1 h2 eB2
  have hFr : ∀ x k (i : Fin (m x)), TermIs (ℓ x) (hℓ x)
      ((F x).restrict (Layout.fix (S x) (funAt (S x) k))) i
      (TView.restrictTerm (ℓ x) (fixPV (ℓ x).2.length (s x) k) (v x i)) :=
    fun x k i => termIs_restrict (hF x i) (fix_enum_get (S x) (hs x) k)
  have hGr : ∀ x k (i : Fin (m' x)), TermIs (ℓ x) (hℓ x)
      ((G x).restrict (Layout.fix (S x) (funAt (S x) k))) i
      (TView.restrictTerm (ℓ x) (fixPV (ℓ x).2.length (s x) k) (w x i)) :=
    fun x k i => termIs_restrict (hG x i) (fix_enum_get (S x) (hs x) k)
  have e1 := fun x k => img_toExpr_termIs
    (F := ((F x).mul (G x)).restrict (Layout.fix (S x) (funAt (S x) k)))
    (v := fun p => TView.restrictTerm (ℓ x) (fixPV (ℓ x).2.length (s x) k)
      (TView.mulTerm (v x p.1) (w x p.2)))
    fun p => termIs_restrict (hFG x p) (fix_enum_get (S x) (hs x) k)
  erase_simp [P.toExprSumRestrictMul.gen, P.toExprSumRestrictMul.pack, enum_pi_bool,
    fun x => length_enum_finset (S x) (hs x), ← hN, eB1, eB2', e1, ofExpr_restrict_toExpr,
    fun x k => img_toExpr_termIs (hFr x k), fun x k => img_toExpr_termIs (hGr x k),
    fun x => img_toExpr_sumRestrict (hFG x) (S x) (hs x) (hN x), hΓ]
  clear eB1 eB2' e1
  simp only [enum_prod, SProd.sprod, List.product, enum_fin, List.map_map, Function.comp_def,
    List.flatMap_def, List.map_flatten]
  simp only [map_finRange_eq_range, dite_eq_ite]
  have hℓ₁ := polyTime_fst (β := ℕ) hℓp
  have hs₁ := polyTime_fst (β := ℕ) hsp
  have hℓ₂ := polyTime_fst (β := ℕ) hℓ₁
  have hs₂ := polyTime_fst (β := ℕ) hs₁
  have hm₁ := polyTime_fst (β := ℕ) hmp
  have hm'₁ := polyTime_fst (β := ℕ) hm'p
  have hm'₂ := polyTime_fst (β := ℕ) hm'₁
  have hv₁ := polyTime_fst (β := ℕ) hvp
  have hw₁ := polyTime_fst (β := ℕ) hwp
  fun_prop

end Certs

end BlockProduct

end TC0SubExp
