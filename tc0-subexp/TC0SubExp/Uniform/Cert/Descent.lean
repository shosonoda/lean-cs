import TC0SubExp.Uniform.Cert.Literals
import TC0SubExp.Uniform.Cert.ViewEnum
import TC0SubExp.Certified.Descent

/-!
# The descent with its lists named (stage U5, part M2)

The producing statements of `Certified/Descent.lean`, each as a pack whose witness is the
generator, the realized statement (`Cert.LRealizes`) and the library's statement recovered
(`example : type_of% @…`).

**The descent in list form.** The library takes the case split of one level over `S.toList`
(an order chosen noncomputably) and the square sum `sqSumExpr S e` over the enumeration of
`S → Bool` given by the instance. Here a set of variables is a *list* `xs` (any type of
variables with decidable equality, no enumeration instance):

* `fixL xs m`: the partial assignment that fixes `v ∈ xs` to the binary digit of `m` of weight
  `2 ^ (|xs| - 1 - (first position of v))`, the order of the instance (`funAt`,
  `Uniform/Cert/ViewEnum.lean`); `sqSumL xs e` the sum of the squares of the restrictions
  `e^{fixL xs m}`, `m < 2 ^ |xs|`; `descentHypsL` the adjacent-level judgements.
* `sqSumExpr_eq_sqSumL`: `sqSumExpr S e = sqSumL ((enum S).map Subtype.val) e`;
  `descentHyps_eq_descentHypsL`. The list of a finite set is the image of its enumeration: no
  `Finset.toList` anywhere, and the library's statements are recovered at that list.
* The realized statements in list form (`LRealizes.descent_level_list`, …) are the library's
  proofs with the set replaced by the list (`|xs|` for `|S|`); the forms with finite sets
  (`LRealizes.descent_level`, …) follow by the two bridges. The certificates are over the
  variables `ℕ` (`Uniform/Cert/DescentCert.lean`).
* The defaults `hs.headD (const 0)` and `hs.getLastD (const 0)` of `descent_chain` and
  `descent_cert` are kept in the statements together with the library's hypothesis
  `hs.length = Ss.length + 1`, so that `hs` is never empty and the defaults are never read; the
  generator of the chain does not contain them (it matches on the list), the generator of the
  descent reads `getLastD` only where the statement does.
-/

namespace TC0SubExp

namespace Cert

open CertFO Certified

universe u

/-! ### The root: a representation with constant tables equals a closed expression -/

end Cert

namespace BlockProduct

open CertFO Cert Certified

universe w

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {nb : ℕ} {blk : X → Fin nb}
  {ι : Type w}

namespace L

/-- `tabExpr_eq_const_cert`: one truth-table axiom on the block. -/
noncomputable def tabExprEqConstCert.pack [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (i : ι) (j : Fin nb) :
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ},
      (∀ i j a b, F.tab i j a = F.tab i j b) →
      LRealizes ρ H c (4 * ((1 + Layout.cells blk) * (F.width + 1)) ^ 2)
        ([] ⟹ᶜ [.eq (F.tabExpr i j) (.const (F.tab i j fun _ => false))])} :=
  ⟨_, fun {H c} hF => by
    have h := LRealizes.tab_const (H := H) (c := c) (Γ := []) (Layout.blockVars blk j)
      (fun a => F.tab i j (Layout.restr blk j (assignOf (Layout.blockVars blk j) a)))
      (F.tab i j fun _ => false) (fun a _ => hF i j _ _) (Nat.zero_le c)
    refine h.mono_cost ?_
    have hk : (F.tab i j fun _ => false).natAbs.size ≤ F.width :=
      Nat.size_le.2 (F.natAbs_tab_lt i j _)
    have key := root_tab_arith (F.size_tabExpr_le i j) (Layout.two_pow_card_le_cells blk j) hk
    rw [Layout.length_blockVars]
    simp only [Expr.size, Atom.sizeList_nil, Nat.add_zero] at key ⊢
    exact key⟩

/-- The generator of `tabExpr_eq_const_cert`. -/
noncomputable def tabExprEqConstCert.gen [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (i : ι) (j : Fin nb) : List (FStep X) :=
  (tabExprEqConstCert.pack F i j).1

/-- `termExpr_eq_constTermExpr_cert`: the tables, congruence of the product and of the
product with the coefficient. -/
noncomputable def termExprEqConstTermExprCert.pack [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) (i : ι) :
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ}, 2 ≤ c →
      (∀ i j a b, F.tab i j a = F.tab i j b) →
      LRealizes ρ H c (200 * ((1 + Layout.cells blk) * (F.width + 1)) ^ 3)
        ([] ⟹ᶜ [.eq (F.termExpr i) (F.constTermExpr i)])} :=
  ⟨Cert.L.congrMul.gen [] (.const (F.coeff i)) (.const (F.coeff i))
      (.prod ((List.finRange nb).map fun j => F.tabExpr i j))
      (.prod ((List.finRange nb).map fun j => (Expr.const (F.tab i j fun _ => false) : Expr X)))
      (Cert.L.eqRefl.gen [] (.const (F.coeff i)))
      (Cert.L.congrProdMap.gen [] (List.finRange nb) (fun j => F.tabExpr i j)
        (fun j => (Expr.const (F.tab i j fun _ => false) : Expr X))
        fun j => tabExprEqConstCert.gen F i j),
    fun {H c} hc hF => by
    obtain ⟨W, hW⟩ : ∃ W, W = (1 + Layout.cells blk) * (F.width + 1) := ⟨_, rfl⟩
    rw [← hW]
    have hd₁ := F.opDepthList_tabExprs i
    have hd₂ := F.opDepthList_constTabs (X := X) i
    /- Step 1: every table equals its constant; congruence of the product. -/
    have hprod := LRealizes.congr_prod_map (H := H) (c := c) (Γ := []) (List.finRange nb)
      (fun j => F.tabExpr i j) (fun j => (Expr.const (F.tab i j fun _ => false) : Expr X))
      (fun j => tabExprEqConstCert.gen F i j) (fun _ => 4 * W ^ 2)
      (fun j _ => by rw [hW]; exact (tabExprEqConstCert.pack F i j).2 hF)
      (Nat.zero_le c) (by omega)
    /- Step 2: congruence of the product with the coefficient. -/
    have hcoef := LRealizes.eq_refl (H := H) (c := c) (Γ := []) (Expr.const (F.coeff i) : Expr X)
      (Nat.zero_le c) (Nat.zero_le c)
    have hmul := LRealizes.congr_mul hcoef hprod (by simp only [Expr.opDepth]; omega)
    /- Step 3: the cost. -/
    refine hmul.mono_cost ?_
    have hu : (F.coeff i).natAbs.size ≤ F.width := Nat.size_le.2 (F.natAbs_coeff_lt i)
    have key := root_term_arith hW (Layout.le_cells blk) (F.sizeList_tabExprs_le i)
      (F.sizeList_constTabs_le i) hu
    simp only [Expr.size, Atom.sizeList_nil, List.map_const', List.sum_replicate,
      List.length_finRange, smul_eq_mul]
    linarith⟩

/-- The generator of `termExpr_eq_constTermExpr_cert`. -/
noncomputable def termExprEqConstTermExprCert.gen [Fintype ι] [FinEnum ι]
    (F : BlockProduct blk ι) (i : ι) : List (FStep X) :=
  (termExprEqConstTermExprCert.pack F i).1

/-- `toExpr_eq_constExpr_cert`: every term, and congruence of the sum. -/
noncomputable def toExprEqConstExprCert.pack [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) :
    {ρ : List (FStep X) // ∀ {H : Set (Judgement X)} {c : ℕ}, 3 ≤ c →
      (∀ i j a b, F.tab i j a = F.tab i j b) →
      LRealizes ρ H c (240 * (F.size + 1) ^ 3) ([] ⟹ᶜ [.eq F.toExpr F.constExpr])} :=
  ⟨Cert.L.congrSumMap.gen [] (enum ι) F.termExpr F.constTermExpr
      fun i => termExprEqConstTermExprCert.gen F i,
    fun {H c} hc hF => by
    obtain ⟨W, hW⟩ : ∃ W, W = (1 + Layout.cells blk) * (F.width + 1) := ⟨_, rfl⟩
    have hd₁ : Expr.opDepthList ((enum ι).map F.termExpr) ≤ 2 :=
      Expr.opDepthList_le_iff.2 fun e he => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
        exact F.opDepth_termExpr_le i
    have hd₂ : Expr.opDepthList ((enum ι).map F.constTermExpr) ≤ 2 :=
      Expr.opDepthList_le_iff.2 fun e he => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
        exact F.opDepth_constTermExpr_le i
    /- Step 1: every term equals its closed expression; congruence of the sum. -/
    have hsum := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) (enum ι) F.termExpr
      F.constTermExpr (fun i => termExprEqConstTermExprCert.gen F i) (fun _ => 200 * W ^ 3)
      (fun i _ => by rw [hW]; exact (termExprEqConstTermExprCert.pack F i).2 (by omega) hF)
      (Nat.zero_le c) (by omega)
    /- Step 2: the cost. -/
    refine hsum.mono_cost ?_
    have hA := sizeList_map_le (enum ι) F.termExpr _ fun i _ => F.size_termExpr_le i
    have hA' := sizeList_map_le (enum ι) F.constTermExpr _ fun i _ => F.size_constTermExpr_le i
    rw [← hW] at hA hA'
    have hW1 : 1 ≤ W := by rw [hW]; exact Nat.mul_pos (by omega) (by omega)
    have hM : F.size = (enum ι).length * W := by
      rw [hW, length_enum, BlockProduct.size, Nat.mul_assoc]
    have key := root_rep_arith hW1 hM hA hA'
    simp only [Atom.sizeList_nil, List.map_const', List.sum_replicate, smul_eq_mul]
    linarith⟩

/-- The generator of `toExpr_eq_constExpr_cert`. -/
noncomputable def toExprEqConstExprCert.gen [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) :
    List (FStep X) :=
  (toExprEqConstExprCert.pack F).1

end L

section Realized

variable {H : Set (Judgement X)} {c : ℕ}

@[blueprint "uni:lrealizes-bp-tab-const"
  (statement := /-- \emph{A constant table equals its constant, with the list named}: under the
    hypotheses and with the cost of the library's statement, one truth-table axiom on the
    block realizes $\Rightarrow\mathrm{Tab}_{f_{ij}}(X_j)=\underline{f_{ij}(0)}$. -/)]
theorem LRealizes.tabExpr_eq_const_cert [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι)
    (hF : ∀ i j a b, F.tab i j a = F.tab i j b) (i : ι) (j : Fin nb) :
    LRealizes (L.tabExprEqConstCert.gen F i j) H c
      (4 * ((1 + Layout.cells blk) * (F.width + 1)) ^ 2)
      ([] ⟹ᶜ [.eq (F.tabExpr i j) (.const (F.tab i j fun _ => false))]) :=
  (L.tabExprEqConstCert.pack F i j).2 hF

@[blueprint "uni:lrealizes-bp-term-const"
  (statement := /-- \emph{A term with constant tables equals its closed expression, with the
    list named}, under the hypotheses and with the cost of the library's statement. -/)]
theorem LRealizes.termExpr_eq_constTermExpr_cert [Fintype ι] [FinEnum ι] (hc : 2 ≤ c)
    (F : BlockProduct blk ι) (hF : ∀ i j a b, F.tab i j a = F.tab i j b) (i : ι) :
    LRealizes (L.termExprEqConstTermExprCert.gen F i) H c
      (200 * ((1 + Layout.cells blk) * (F.width + 1)) ^ 3)
      ([] ⟹ᶜ [.eq (F.termExpr i) (F.constTermExpr i)]) :=
  (L.termExprEqConstTermExprCert.pack F i).2 hc hF

@[blueprint "uni:lrealizes-bp-rep-const"
  (statement := /-- \emph{A representation with constant tables equals its closed expression,
    with the list named}, under the hypotheses and with the cost of the library's
    statement. -/)]
theorem LRealizes.toExpr_eq_constExpr_cert [Fintype ι] [FinEnum ι] (hc : 3 ≤ c)
    (F : BlockProduct blk ι) (hF : ∀ i j a b, F.tab i j a = F.tab i j b) :
    LRealizes (L.toExprEqConstExprCert.gen F) H c (240 * (F.size + 1) ^ 3)
      ([] ⟹ᶜ [.eq F.toExpr F.constExpr]) :=
  (L.toExprEqConstExprCert.pack F).2 hc hF

end Realized

example : type_of% @tabExpr_eq_const_cert.{u} := by
  intro X _ _ _ nb blk ι H c _ _ F hF i j
  exact (LRealizes.tabExpr_eq_const_cert F hF i j).derives

example : type_of% @termExpr_eq_constTermExpr_cert.{u} := by
  intro X _ _ _ nb blk ι H c _ _ hc F hF i
  exact (LRealizes.termExpr_eq_constTermExpr_cert hc F hF i).derives

example : type_of% @toExpr_eq_constExpr_cert.{u} := by
  intro X _ _ _ nb blk ι H c _ _ hc F hF
  exact (LRealizes.toExpr_eq_constExpr_cert hc F hF).derives

end BlockProduct

namespace Certified

open CertFO Cert Kernel Atlas Lift

universe u₁ u₂ u₃

/-- The generator of `root_cert`: the representations of the tuples equal their closed
expressions, congruence of the sum over the tuples, closed evaluation, transitivity. -/
noncomputable def L.rootCert.gen {U : Type u₁} {V : Type u₂} {E : Type u₃} [Fintype U]
    [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E]
    (N : Network U V E) {d L : ℕ} (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (Bs : List (Finset (E ⊕ E))) [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] : List (FStep (E ⊕ E)) :=
  Cert.L.eqTrans.gen [] (N.flatExpr A π w Bs dir)
    (.sum ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)) (.const 0)
    (Cert.L.congrSumMap.gen [] (enum (Tuple (A.globalIndex w) Bs.length))
      (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr)
      (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)
      fun lam => BlockProduct.L.toExprEqConstExprCert.gen
        (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)))
    (Cert.L.closedEq.gen []
      (.sum ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
        (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)) (.const 0))

/-- **The root of the descent**, with the list named and the constant `K = 12`. -/
@[blueprint "uni:lrealizes-root-cert"
  (statement := /-- \emph{The root expression evaluates to zero, with the list named.} Under
    the hypotheses of the library's statement, with $K=12$, the generator (one closed
    expression per tuple, congruence of the sum, closed evaluation) realizes
    $\mathsf{Cert}[c_\ast,\ 12\,((|\Lambda|^{2^k}+1)(S_{\max}+2))^{12}]\vdash\
    \Rightarrow\mathrm{Flat}=\underline0$. -/)]
theorem LRealizes.root_cert (U : Type u₁) (V : Type u₂) (E : Type u₃) [Fintype U] [FinEnum U]
    [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E] (N : Network U V E) (d L : ℕ)
    (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (Bs : List (Finset (E ⊕ E))) [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] (Smax : ℕ)
    (hπ : IsAdaptedFamily π) (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω)
    (hcov : ∀ v, ∃ S ∈ Bs, v ∈ S) (h0 : ∀ ξ, N.target ξ = 0)
    (hS : ∀ lam, (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).size ≤ Smax) :
    Cert.LRealizes (Certified.L.rootCert.gen N A π w Bs dir) (∅ : Set (Judgement (E ⊕ E))) certDepth
      (12 * ((Fintype.card (Tuple (A.globalIndex w) Bs.length) + 1) * (Smax + 2)) ^ 12)
      ([] ⟹ᶜ [.eq (N.flatExpr A π w Bs dir) (.const 0)]) := by
  have hcd : certDepth = 16 := rfl
  /- Step 1 (semantics): every table of every representation is constant. -/
  have hconst : ∀ (lam : Tuple (A.globalIndex w) Bs.length)
      (i : A.tupleRecords (dir lam) fun p => (lam p).1) (j : Fin L)
      (a b : {v : E ⊕ E // A.physLayout (dir lam) v = j} → Bool),
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).tab i j a
        = (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).tab i j b :=
    fun lam i j a b => N.tab_tupleRep_eq_of_cover A π (dir lam) Bs hcov _ i j a b
  /- Step 2: every representation equals its closed expression. -/
  have hrep : ∀ lam ∈ enum (Tuple (A.globalIndex w) Bs.length),
      Cert.LRealizes (BlockProduct.L.toExprEqConstExprCert.gen
          (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)))
        (∅ : Set (Judgement (E ⊕ E))) certDepth (240 * (Smax + 1) ^ 3)
        ([] ⟹ᶜ [.eq (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr
          (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr]) := fun lam _ =>
    (BlockProduct.LRealizes.toExpr_eq_constExpr_cert (by omega) _ (hconst lam)).mono_cost
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hS lam)) 3))
  have hd₁ : Expr.opDepthList ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr) ≤ 3 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨lam, -, rfl⟩ := List.mem_map.1 he
      exact BlockProduct.opDepth_toExpr_le _
  have hd₂ : Expr.opDepthList ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr) ≤ 3 :=
    Expr.opDepthList_le_iff.2 fun e he => by
      obtain ⟨lam, -, rfl⟩ := List.mem_map.1 he
      exact BlockProduct.opDepth_constExpr_le _
  /- Step 3: congruence of the sum over the tuples. -/
  have hflat := Cert.LRealizes.congr_sum_map (H := (∅ : Set (Judgement (E ⊕ E))))
    (c := certDepth) (Γ := []) (enum (Tuple (A.globalIndex w) Bs.length))
    (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr)
    (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)
    (fun lam => BlockProduct.L.toExprEqConstExprCert.gen
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)))
    (fun _ => 240 * (Smax + 1) ^ 3) hrep (Nat.zero_le _) (by omega)
  /- Step 4: closed evaluation (the value is that of the flat expression, `0`). -/
  have hvars : (Expr.sum ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
      (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)).vars = [] := by
    simp only [Expr.vars]
    refine Lists.varsList_eq_nil_iff.2 fun e he => ?_
    obtain ⟨lam, -, rfl⟩ := List.mem_map.1 he
    exact BlockProduct.vars_constExpr _
  have hval : ∀ σ : E ⊕ E → Bool,
      (Expr.sum ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
        (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr)).eval σ
        = (Expr.const 0 : Expr (E ⊕ E)).eval σ := fun σ => by
    obtain ⟨Q, hQ, hQh⟩ := hflat.derives.valid σ (fun P hP => absurd hP List.not_mem_nil)
    rw [List.mem_singleton] at hQ
    subst hQ
    have h1 : (N.flatExpr A π w Bs dir).eval σ = _ := hQh
    rw [← h1, N.eval_flatExpr_eq_sqLift A π hπ w hw Bs dir σ]
    exact (forall_sqLift_eq_zero_iff N.target Bs).2 h0 σ
  have hclosed := Cert.LRealizes.closed_eq (H := (∅ : Set (Judgement (E ⊕ E))))
    (c := certDepth) (Γ := []) _ (.const 0) hvars rfl hval (Nat.zero_le _)
    (by simp only [Expr.opDepth]; omega)
  /- Step 5: transitivity and the cost. -/
  refine (Cert.LRealizes.eq_trans hflat hclosed).mono_cost ?_
  have hA := sizeList_map_le (enum (Tuple (A.globalIndex w) Bs.length))
    (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr) (4 * Smax + 1)
    fun lam _ => (BlockProduct.size_toExpr_le _).trans (by have := hS lam; omega)
  have hA' := sizeList_map_le (enum (Tuple (A.globalIndex w) Bs.length))
    (fun lam => (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).constExpr) (4 * Smax + 1)
    fun lam _ => (BlockProduct.size_constExpr_le _).trans (by have := hS lam; omega)
  have key := root_final_arith hA hA'
  rw [length_enum] at key
  simp only [Expr.size, Atom.sizeList_nil, List.map_const', List.sum_replicate, smul_eq_mul,
    Int.natAbs_zero, Nat.size_zero, length_enum]
  linarith

example : type_of% @root_cert.{u₁, u₂, u₃} :=
  ⟨12, fun U V E _ _ _ _ _ _ _ N d L A π w Bs _ dir _ Smax hπ hw hcov h0 hS =>
    (LRealizes.root_cert U V E N d L A π w Bs dir Smax hπ hw hcov h0 hS).derives⟩

end Certified

namespace Cert

open CertFO Certified

/-! ### The descent in list form: definitions and bridges -/

section ListForm

variable {V : Type u} [DecidableEq V]

/-- The partial assignment at position `m` of the enumeration of the assignments of a list. -/
@[blueprint "uni:desc-fixl"
  (statement := /-- For a list $x=(x_0,\dots,x_{k-1})$ of variables and $m\in\mathbb N$: the
    partial assignment that fixes $v\in x$ to the binary digit $m_{k-1-j}$, $j$ the first
    position of $v$ in $x$, and leaves the other variables free. -/)]
def fixL (xs : List V) (m : ℕ) (v : V) : Option Bool :=
  if v ∈ xs then some (m.testBit (xs.length - 1 - xs.idxOf v)) else none

/-- The partial assignment of a total assignment on a list. -/
@[blueprint "uni:desc-fixa"
  (statement := /-- For a list $x$ of variables and an assignment $a$: the partial assignment
    that fixes $v\in x$ to $a(v)$ and leaves the other variables free. -/)]
def fixA (xs : List V) (a : V → Bool) (v : V) : Option Bool :=
  if v ∈ xs then some (a v) else none

/-- The square sum over the assignments of a list. -/
@[blueprint "uni:desc-sqsuml"
  (statement := /-- For a list $x$ of $k$ variables and an expression $e$:
    $\mathrm{SqSum}_x(e):=\sum\bigl(e^{x\mapsto m}\cdot e^{x\mapsto m}\bigr)_{m<2^k}$, with
    the partial assignments $x\mapsto m$ of \texttt{fixL}. -/)]
def sqSumL (xs : List V) (e : Expr V) : Expr V :=
  .sum (((List.range (2 ^ xs.length)).map fun m => e.restrict (fixL xs m)).map
    fun g => .mul g g)

/-- The adjacent-level judgements of a list of blocks given as lists. -/
@[blueprint "uni:desc-descenthypsl"
  (statement := /-- For blocks given as lists $x_1,\dots,x_r$ and expressions
    $h_0,\dots,h_r$: the judgements $\Rightarrow h_i=\mathrm{SqSum}_{x_{i+1}}(h_{i+1})$. -/)]
def descentHypsL : List (List V) → List (Expr V) → List (Judgement V)
  | xs :: Ls, h :: h' :: hs => ([] ⟹ᶜ [.eq h (sqSumL xs h')]) :: descentHypsL Ls (h' :: hs)
  | _, _ => []

/-- Every assignment of a list is read at some position of the enumeration. -/
theorem exists_piBits_eq : ∀ (bs : List Bool), ∃ m < 2 ^ bs.length, piBits bs.length m = bs
  | [] => ⟨0, by simp, rfl⟩
  | b :: bs => by
    obtain ⟨m, hm, e⟩ := exists_piBits_eq bs
    refine ⟨cond b (2 ^ bs.length + m) m, ?_, ?_⟩
    · cases b <;> simp [pow_succ] <;> omega
    · rw [List.length_cons, piBits_succ]
      cases b <;> simp [piBits_two_pow_add, e, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow hm]

/-- The partial assignment of every total assignment occurs in the enumeration. -/
@[blueprint "uni:desc-exists-fixl-eq"
  (statement := /-- For every list $x$ of $k$ variables and every assignment $a$ there is
    $m<2^k$ with $(x\mapsto m)=(x\mapsto a)$. -/)]
theorem exists_fixL_eq (xs : List V) (a : V → Bool) :
    ∃ m < 2 ^ xs.length, fixL xs m = fixA xs a := by
  obtain ⟨m, hm, e⟩ := exists_piBits_eq (xs.map a)
  rw [List.length_map] at hm e
  refine ⟨m, hm, funext fun v => ?_⟩
  unfold fixL fixA
  split_ifs with hv
  · have hi : xs.idxOf v < xs.length := List.idxOf_lt_length_iff.2 hv
    have := congrArg (fun l => l[xs.idxOf v]?) e
    simp only [piBits, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      List.getElem?_eq_getElem hi, List.getElem_idxOf] at this
    simpa using this
  · rfl

/-- The library's square sum is the square sum of the list of the enumeration of the set. -/
@[blueprint "uni:desc-sqsum-eq-sqsuml"
  (statement := /-- For a finite set $S$ of a type with an enumeration:
    $\mathrm{SqSum}_S(e)=\mathrm{SqSum}_x(e)$ for the list $x$ of the elements of $S$ in the
    order of the enumeration of $S$. -/)]
theorem sqSumExpr_eq_sqSumL {X : Type u} [DecidableEq X] [FinEnum X] (S : Finset X)
    (e : Expr X) : sqSumExpr S e = sqSumL ((enum S).map Subtype.val) e := by
  have hfix : ∀ m, Layout.fix S (funAt S m) = fixL ((enum S).map Subtype.val) m := by
    intro m
    funext v
    simp only [Layout.fix, fixL, List.length_map]
    by_cases hv : v ∈ S
    · have hm : v ∈ (enum S).map Subtype.val :=
        List.mem_map.2 ⟨⟨v, hv⟩, mem_enum _, rfl⟩
      have e := idxOf_map_of_injective (fun a b => beq_iff_eq) Subtype.val_injective
        (⟨v, hv⟩ : S) (enum S)
      simp only at e
      simp only [hv, hm, ↓reduceDIte, ↓reduceIte, funAt, e]
      congr
      exact lawful_beq_subsingleton _ _
    · have hm : v ∉ (enum S).map Subtype.val := fun h => by
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 h
        exact hv w.2
      simp only [hv, hm, ↓reduceDIte, ↓reduceIte]
  rw [sqSumExpr, sqSumL, enum_pi_bool, List.length_map]
  simp only [List.map_map, Function.comp_def, hfix]

/-- The library's adjacent-level judgements are those of the lists of the enumerations. -/
@[blueprint "uni:desc-descenthyps-eq"
  (statement := /-- The adjacent-level judgements of finite sets $B_1,\dots,B_r$ are those of
    the lists of the elements of the $B_i$ in the order of their enumerations. -/)]
theorem descentHyps_eq_descentHypsL {X : Type u} [DecidableEq X] [FinEnum X] :
    ∀ (Ss : List (Finset X)) (hs : List (Expr X)),
      descentHyps Ss hs = descentHypsL (Ss.map fun S => (enum S).map Subtype.val) hs
  | [], _ => by simp [descentHyps, descentHypsL]
  | _ :: _, [] => rfl
  | _ :: _, [_] => rfl
  | S :: Ss, h :: h' :: hs => by
    simp only [descentHyps, List.map_cons, descentHypsL, sqSumExpr_eq_sqSumL,
      descentHyps_eq_descentHypsL Ss (h' :: hs)]

theorem length_enum_map_val {X : Type u} [DecidableEq X] [FinEnum X] (S : Finset X) :
    ((enum S).map Subtype.val).length = S.card := by
  rw [List.length_map, length_enum, Fintype.card_coe]

/-- The size of a square sum over a list. -/
theorem sizeList_sqSumL_le (xs : List V) (e : Expr V) :
    Expr.sizeList (((List.range (2 ^ xs.length)).map fun m => e.restrict (fixL xs m)).map
      fun g => Expr.mul g g) ≤ 2 ^ xs.length * (2 * e.size + 1) := by
  rw [List.map_map]
  have h := sizeList_map_le (List.range (2 ^ xs.length))
    ((fun g => Expr.mul g g) ∘ fun m => e.restrict (fixL xs m)) (2 * e.size + 1)
    (fun a _ => by
      have := Literals.size_restrict_le (fixL xs a) e
      simp only [Function.comp, Expr.size]
      omega)
  rwa [List.length_range] at h

theorem opDepth_sqSumL_le (xs : List V) (e : Expr V) :
    (sqSumL xs e).opDepth ≤ e.opDepth + 2 := by
  simp only [sqSumL, Expr.opDepth, List.map_map]
  refine Nat.add_le_add_right (Expr.opDepthList_le_iff.2 fun g hg => ?_) 1
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
  simp only [Function.comp, Expr.opDepth, Literals.opDepth_restrict, max_self, le_refl]

/-- An injective renaming commutes with the square sum over a list. -/
@[blueprint "uni:desc-rename-sqsuml"
  (statement := /-- For an injective map $\theta$ of the variables:
    $\mathrm{SqSum}_x(e)^\theta=\mathrm{SqSum}_{\theta(x)}(e^\theta)$. -/)]
theorem rename_sqSumL {W : Type*} [DecidableEq W] {θ : V → W} (hθ : Function.Injective θ)
    (xs : List V) (e : Expr V) : (sqSumL xs e).rename θ = sqSumL (xs.map θ) (e.rename θ) := by
  have hfix : ∀ m, fixL (xs.map θ) m ∘ θ = fixL xs m := fun m => by
    funext v
    have hmem : θ v ∈ xs.map θ ↔ v ∈ xs := List.mem_map_of_injective hθ
    have hidx : (xs.map θ).idxOf (θ v) = xs.idxOf v :=
      idxOf_map_of_injective (fun a b => beq_iff_eq) hθ v xs
    simp only [Function.comp_apply, fixL, hmem, hidx, List.length_map]
  simp only [sqSumL, Expr.rename, Expr.renameList_eq_map, List.map_map, List.length_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp only [Function.comp_apply, Expr.rename, Expr.restrict_rename, hfix]

/-- **The square sums of a set of variables `S ⊆ Fin n`, erased to the variables `ℕ`.** -/
@[blueprint "uni:desc-rename-sqsum"
  (statement := /-- For $S\subseteq\{0,\dots,n-1\}$ with the view $s$ (its elements in
    increasing order): the erasure of $\mathrm{SqSum}_S(e)$ to the variables $\mathbb N$ is
    $\mathrm{SqSum}_s$ of the erasure of $e$. -/)]
theorem rename_sqSumExpr_val {n : ℕ} (S : Finset (Fin n)) (e : Expr (Fin n)) :
    (sqSumExpr S e).rename Fin.val = sqSumL (finsetView n S) (e.rename Fin.val) := by
  rw [sqSumExpr_eq_sqSumL, rename_sqSumL Fin.val_injective, List.map_map]
  congr 1
  exact map_enum_finset_val S

/-- **The adjacent-level judgements over `Fin n`, erased to the variables `ℕ`.** -/
@[blueprint "uni:desc-rename-descenthyps"
  (statement := /-- For blocks $B_i\subseteq\{0,\dots,n-1\}$: the erasures of the
    adjacent-level judgements are the adjacent-level judgements of the views of the blocks and
    the erased level expressions. -/)]
theorem rename_descentHyps_val {n : ℕ} : ∀ (Ss : List (Finset (Fin n)))
    (hs : List (Expr (Fin n))), (descentHyps Ss hs).map (Judgement.rename Fin.val) =
      descentHypsL (Ss.map (finsetView n)) (hs.map (Expr.rename Fin.val))
  | [], _ => by simp [descentHyps, descentHypsL]
  | _ :: _, [] => rfl
  | _ :: _, [_] => rfl
  | S :: Ss, h :: h' :: hs => by
    have ih := rename_descentHyps_val Ss (h' :: hs)
    simp only [List.map_cons] at ih
    simp only [descentHyps, List.map_cons, descentHypsL, Judgement.rename_mk, List.map_nil,
      Atom.rename_eq, rename_sqSumExpr_val, ih]

end ListForm

/-! ### One level of the descent -/

section Level

variable {V : Type u} [DecidableEq V]

namespace L

/-- The generator of `descent_level` (list form): symmetry and transitivity for
`SqSum = 0`, the nonnegative-square template for every restricted zero, the case split over
the list. -/
def descentLevel.pack (xs : List V) (h h' : Expr V) (π₁ π₂ : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ}, h'.opDepth + 3 ≤ c →
      LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq h (.const 0)]) →
      LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq h (sqSumL xs h')]) →
      LRealizes ρ H c
        (2 ^ xs.length * (s₁ + s₂ + 20 * h.size +
          4200 * (2 ^ xs.length) ^ 3 * (h'.size + 3) ^ 2))
        ([] ⟹ᶜ [.eq h' (.const 0)])} :=
  ⟨eqOfForallRestrict.gen xs [] h' (.const 0) (fixA xs) fun a =>
      Example.L.eqZeroOfSumSq.gen
        ((List.range (2 ^ xs.length)).map fun m => h'.restrict (fixL xs m))
        (eqTrans.gen [] (sqSumL xs h') h (.const 0) (eqSymm.gen [] h (sqSumL xs h') π₂) π₁)
        (h'.restrict (fixA xs a)),
    fun {H c s₁ s₂} hc h₁ h₂ => by
    obtain ⟨gs, hgs⟩ : ∃ gs,
        gs = (List.range (2 ^ xs.length)).map fun m => h'.restrict (fixL xs m) := ⟨_, rfl⟩
    have hQ : sqSumL xs h' = .sum (gs.map fun g => .mul g g) := by rw [hgs]; rfl
    have hlen : gs.length = 2 ^ xs.length := by rw [hgs, List.length_map, List.length_range]
    have hsz : Expr.sizeList (gs.map fun g => Expr.mul g g) ≤
        2 ^ xs.length * (2 * h'.size + 1) := by
      rw [hgs]
      exact sizeList_sqSumL_le xs h'
    have hdep : Expr.opDepthList gs + 3 ≤ c := by
      have : Expr.opDepthList gs ≤ h'.opDepth := Expr.opDepthList_le_iff.2 fun g hg => by
        rw [hgs] at hg
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hg
        exact le_of_eq (Literals.opDepth_restrict _ _)
      omega
    /- Step 1: `SqSum = 0`, by symmetry and transitivity. -/
    have e2 := LRealizes.eq_trans (LRealizes.eq_symm h₂) h₁
    rw [hQ] at e2
    /- Step 2: every restricted zero, by the nonnegative-square template. -/
    have hz : ∀ a : V → Bool, LRealizes _ H c _
        ([] ⟹ᶜ [.eq (h'.restrict (fixA xs a)) (.const 0)]) := fun a =>
      Example.LRealizes.eq_zero_of_sum_sq gs (W := 2 ^ xs.length * (2 * h'.size + 1) + 4)
        (by omega) hdep e2 _ (by
          obtain ⟨m, hm, e⟩ := exists_fixL_eq xs a
          rw [hgs, ← e]
          exact List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩)
    /- Step 3: the case split over the list. -/
    have hfin := LRealizes.eq_of_forall_restrict (H := H) (c := c) xs (Γ := []) h' (.const 0)
      (fixA xs) (fun a v _ b hb => by
        unfold fixA at hb
        split_ifs at hb with hv
        exact ⟨hv, (Option.some.inj hb).symm⟩) _ hz
    /- Step 4: the cost. -/
    subst hgs
    refine hfin.mono_cost ?_
    rw [hlen]
    refine Nat.mul_le_mul_left _ ?_
    have hq : xs.length ≤ 2 ^ xs.length := Nat.lt_two_pow_self.le
    have hm : 1 ≤ 2 ^ xs.length := Nat.one_le_two_pow
    have key := descent_level_arith (a := h'.size) hm hq hsz
    simp only [Expr.size, Atom.sizeList_nil, Int.natAbs_zero, Nat.size_zero, Nat.zero_add,
      Nat.add_zero] at key ⊢
    omega⟩

/-- The generator of `descent_level` (list form). -/
def descentLevel.gen (xs : List V) (h h' : Expr V) (π₁ π₂ : List (FStep V)) : List (FStep V) :=
  (descentLevel.pack xs h h' π₁ π₂).1

end L

/-- **One level of the descent** (list form), with the list named. -/
@[blueprint "uni:lrealizes-descent-level-list"
  (statement := /-- \emph{One level of the descent over a list, with the list named.} For a
    list $x$ of $k$ variables and expressions $h,h'$ with $\mathrm{od}(h')+3\le c$: if
    $\pi_1$ realizes $\mathsf{Cert}[c,s_1]\vdash_{\mathcal H}\ \Rightarrow h=\underline0$
    and $\pi_2$ realizes $\mathsf{Cert}[c,s_2]\vdash_{\mathcal H}\ \Rightarrow
    h=\mathrm{SqSum}_x(h')$, the generator realizes
    $\mathsf{Cert}[c,\ 2^k(s_1+s_2+20|h|+4200\,(2^k)^3(|h'|+3)^2)]\vdash_{\mathcal H}\
    \Rightarrow h'=\underline0$: the library's derivation with the case split over $x$. -/)]
theorem LRealizes.descent_level_list {H : Set (Judgement V)} {c : ℕ} (xs : List V)
    (h h' : Expr V) (hc : h'.opDepth + 3 ≤ c) {s₁ s₂ : ℕ} {π₁ π₂ : List (FStep V)}
    (h₁ : LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq h (.const 0)]))
    (h₂ : LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq h (sqSumL xs h')])) :
    LRealizes (L.descentLevel.gen xs h h' π₁ π₂) H c
      (2 ^ xs.length * (s₁ + s₂ + 20 * h.size + 4200 * (2 ^ xs.length) ^ 3 * (h'.size + 3) ^ 2))
      ([] ⟹ᶜ [.eq h' (.const 0)]) :=
  (L.descentLevel.pack xs h h' π₁ π₂).2 hc h₁ h₂

/-- **One level of the descent**, with the list named: the list of the set is the image of its
enumeration. -/
@[blueprint "uni:lrealizes-descent-level"
  (statement := /-- \emph{One level of the descent, with the list named.} Under the hypotheses
    of the library's statement and with its cost, the generator of the list form at the list
    of the elements of $S$ (in the order of the enumeration of $S$) realizes
    $\Rightarrow h'=\underline0$. -/)]
theorem LRealizes.descent_level {X : Type u} [DecidableEq X] [FinEnum X] {H : Set (Judgement X)}
    {c : ℕ} (S : Finset X) (h h' : Expr X) (hc : h'.opDepth + 3 ≤ c) {s₁ s₂ : ℕ}
    {π₁ π₂ : List (FStep X)} (h₁ : LRealizes π₁ H c s₁ ([] ⟹ᶜ [.eq h (.const 0)]))
    (h₂ : LRealizes π₂ H c s₂ ([] ⟹ᶜ [.eq h (sqSumExpr S h')])) :
    LRealizes (L.descentLevel.gen ((enum S).map Subtype.val) h h' π₁ π₂) H c
      (2 ^ S.card * (s₁ + s₂ + 20 * h.size + 4200 * (2 ^ S.card) ^ 3 * (h'.size + 3) ^ 2))
      ([] ⟹ᶜ [.eq h' (.const 0)]) := by
  rw [sqSumExpr_eq_sqSumL] at h₂
  have := LRealizes.descent_level_list _ h h' hc h₁ h₂
  rwa [length_enum_map_val] at this

end Level

/-! ### A hypothesis, and the levels of the descent -/

section Chain

variable {V : Type u} [DecidableEq V]

namespace L

/-- `descent_hyp_eq`: the hypothesis step. -/
def descentHypEq.pack (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, ([] ⟹ᶜ [.eq a b]) ∈ H →
      a.opDepth ≤ c → b.opDepth ≤ c →
      LRealizes ρ H c (a.size + b.size + 2) ([] ⟹ᶜ [.eq a b])} :=
  ⟨[.hyp (ofJ ([] ⟹ᶜ [.eq a b]))], fun hJ ha hb => by
    refine (LRealizes.hyp hJ ?_).mono_cost ?_
    · simp only [Judgement.depth, Atom.depthList, Atom.depth]
      omega
    · simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size]
      omega⟩

/-- The generator of `descent_hyp_eq`. -/
def descentHypEq.gen (a b : Expr V) : List (FStep V) := (descentHypEq.pack a b).1

/-- The generator of `descent_chain` (list form): every level from the two hypothesis lines,
then the remaining levels (chain rule: concatenation). -/
def descentChain.gen : List (List V) → List (Expr V) → List (FStep V)
  | [], h :: _ => descentHypEq.gen h (.const 0)
  | xs :: Ls, h :: h' :: hs => descentLevel.gen xs h h' (descentHypEq.gen h (.const 0))
      (descentHypEq.gen h (sqSumL xs h')) ++ descentChain.gen Ls (h' :: hs)
  | _, _ => []

end L

/-- A hypothesis, with the list named. -/
@[blueprint "uni:lrealizes-descent-hyp-eq"
  (statement := /-- If $\Rightarrow a=b$ is a hypothesis and $\mathrm{od}(a),\mathrm{od}(b)\le
    c$, the one-step list (the hypothesis) realizes
    $\mathsf{Cert}[c,\ |a|+|b|+2]\vdash_{\mathcal H}\ \Rightarrow a=b$. -/)]
theorem LRealizes.descent_hyp_eq {H : Set (Judgement V)} {c : ℕ} {a b : Expr V}
    (hJ : ([] ⟹ᶜ [.eq a b]) ∈ H) (ha : a.opDepth ≤ c) (hb : b.opDepth ≤ c) :
    LRealizes (L.descentHypEq.gen a b) H c (a.size + b.size + 2) ([] ⟹ᶜ [.eq a b]) :=
  (L.descentHypEq.pack a b).2 hJ ha hb

/-- **All levels of the descent** (list form), every zero a shared line. -/
@[blueprint "uni:lrealizes-descent-chain-list"
  (statement := /-- \emph{The levels of the descent over lists, with the lists named.} Under
    the hypotheses of the library's statement, with lists $x_1,\dots,x_r$ of at most $b$
    variables for the blocks, the generator (the levels concatenated, every zero a hypothesis
    line of the next level by the chain rule) realizes
    $\mathsf{Cert}[c,\ (r+1)\cdot4300\,(2^b)^4(M+3)^2]\vdash_{\mathcal H}\
    \Rightarrow h_r=\underline0$. -/)]
theorem LRealizes.descent_chain_list {c : ℕ} (b M : ℕ) : ∀ (Ls : List (List V))
    (hs : List (Expr V)) (H : Set (Judgement V)), hs.length = Ls.length + 1 →
    (∀ xs ∈ Ls, xs.length ≤ b) →
    (∀ h ∈ hs, h.opDepth + 3 ≤ c) → (∀ h ∈ hs, h.size ≤ M) →
    (∀ J ∈ descentHypsL Ls hs, J ∈ H) →
    ([] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)]) ∈ H →
    LRealizes (L.descentChain.gen Ls hs) H c (hs.length * (4300 * (2 ^ b) ^ 4 * (M + 3) ^ 2))
      ([] ⟹ᶜ [.eq (hs.getLastD (.const 0)) (.const 0)])
  | [], hs, H, hlen, _, hdep, hsize, _, hroot => by
    /- No block: the conclusion is the root hypothesis. -/
    obtain ⟨h₀, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hd := hdep h₀ (by simp)
    have hM := hsize h₀ (by simp)
    refine (LRealizes.descent_hyp_eq hroot (by simp only [List.headD_cons]; omega)
      (Nat.zero_le c)).mono_cost ?_
    have h1 : 1 * (M + 3) ≤ (2 ^ b) ^ 4 * (M + 3) ^ 2 :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ Nat.one_le_two_pow) (Nat.le_self_pow (by norm_num) _)
    simp only [List.headD_cons, Expr.size, Int.natAbs_zero, Nat.size_zero, List.length_cons,
      List.length_nil]
    linarith
  | xs :: Ls, hs, H, hlen, hb, hdep, hsize, hH, hroot => by
    rcases hs with _ | ⟨h, _ | ⟨h', hs'⟩⟩
    · simp at hlen
    · simp at hlen
    have hd := hdep h (by simp)
    have hd' := hdep h' (by simp)
    /- Step 1: the first level, from the two hypothesis lines. -/
    have hJ₀ : ([] ⟹ᶜ [.eq h (sqSumL xs h')]) ∈ H := hH _ (by simp [descentHypsL])
    have r₁ := LRealizes.descent_hyp_eq (c := c) hroot (by simp only [List.headD_cons]; omega)
      (Nat.zero_le c)
    have r₂ := LRealizes.descent_hyp_eq (c := c) hJ₀ (by omega)
      (by have := opDepth_sqSumL_le xs h'; omega)
    simp only [List.headD_cons] at r₁
    have lev := LRealizes.descent_level_list xs h h' hd' r₁ r₂
    /- Step 2: the remaining levels, with the line `h₁ = 0` as a hypothesis (chain rule). -/
    have ih := LRealizes.descent_chain_list (c := c) b M Ls (h' :: hs')
      (insert ([] ⟹ᶜ [.eq h' (.const 0)]) H) (by simpa using hlen)
      (fun S' hS' => hb S' (List.mem_cons_of_mem _ hS'))
      (fun x hx => hdep x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsize x (List.mem_cons_of_mem _ hx))
      (fun J hJ => Set.mem_insert_of_mem _ (hH J (by simp [descentHypsL, hJ])))
      (Set.mem_insert _ _)
    have hfin := LRealizes.chain lev ih
    simp only [List.getLastD_cons] at hfin ⊢
    /- Step 3: the cost of the first level is at most the uniform bound. -/
    refine hfin.mono_cost ?_
    have hQ : (sqSumL xs h').size ≤ 2 ^ xs.length * (2 * h'.size + 1) + 1 := by
      have := sizeList_sqSumL_le xs h'
      simp only [sqSumL, Expr.size]
      omega
    have hlev := descent_chain_arith (g := h.size) (M := M) Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (hb xs (by simp)))
      (hsize h (by simp)) (hsize h' (by simp)) hQ
    simp only [Expr.size, Int.natAbs_zero, Nat.size_zero, List.length_cons] at hlev ⊢
    linarith

/-- **All levels of the descent**, with the lists named. -/
@[blueprint "uni:lrealizes-descent-chain"
  (statement := /-- \emph{The levels of the descent, with the lists named.} Under the
    hypotheses and with the cost of the library's statement, the generator of the list form
    at the lists of the elements of the blocks (in the order of their enumerations) realizes
    $\Rightarrow h_r=\underline0$. -/)]
theorem LRealizes.descent_chain {X : Type u} [DecidableEq X] [FinEnum X] {c : ℕ} (b M : ℕ)
    (Ss : List (Finset X)) (hs : List (Expr X)) (H : Set (Judgement X))
    (hlen : hs.length = Ss.length + 1) (hb : ∀ S ∈ Ss, S.card ≤ b)
    (hdep : ∀ h ∈ hs, h.opDepth + 3 ≤ c) (hsize : ∀ h ∈ hs, h.size ≤ M)
    (hH : ∀ J ∈ descentHyps Ss hs, J ∈ H)
    (hroot : ([] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)]) ∈ H) :
    LRealizes (L.descentChain.gen (Ss.map fun S => (enum S).map Subtype.val) hs) H c
      (hs.length * (4300 * (2 ^ b) ^ 4 * (M + 3) ^ 2))
      ([] ⟹ᶜ [.eq (hs.getLastD (.const 0)) (.const 0)]) := by
  refine LRealizes.descent_chain_list b M _ hs H (by simpa using hlen) (fun xs hxs => ?_) hdep
    hsize (fun J hJ => hH J (by rwa [descentHyps_eq_descentHypsL])) hroot
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hxs
  rw [length_enum_map_val]
  exact hb S hS

end Chain

/-! ### The descent -/

section Descent

variable {V : Type u} [DecidableEq V]

/-- The generator of `descent_cert` (list form): the terminal hypothesis, the levels, and
transitivity. -/
def L.descent.gen (Ls : List (List V)) (hs : List (Expr V)) (P : Expr V) : List (FStep V) :=
  L.eqTrans.gen [] P (hs.getLastD (.const 0)) (.const 0)
    (L.descentHypEq.gen P (hs.getLastD (.const 0))) (L.descentChain.gen Ls hs)

/-- **The descent** (list form), with the list named and the constant `K = 12`. -/
@[blueprint "uni:lrealizes-descent-cert-list"
  (statement := /-- \emph{The descent over lists, with the list named.} For lists
    $x_1,\dots,x_r$ of at most $b$ variables, expressions $h_0,\dots,h_r$ and $P$ with
    $\mathrm{od}(h_i)+3\le c$ and $\mathrm{od}(P)\le c$, the generator realizes
    $\mathsf{Cert}[c,\ 12\,(2^b(\sum_i|h_i|+|P|+2))^{12}]\vdash\ \Rightarrow
    P=\underline0$ from the hypotheses $\Rightarrow h_0=\underline0$,
    $\Rightarrow h_i=\mathrm{SqSum}_{x_{i+1}}(h_{i+1})$ and $\Rightarrow P=h_r$. -/)]
theorem LRealizes.descent_cert_list (Ls : List (List V)) (hs : List (Expr V)) (P : Expr V)
    (b c : ℕ) (hlen : hs.length = Ls.length + 1) (hb : ∀ xs ∈ Ls, xs.length ≤ b)
    (hdep : ∀ h ∈ hs, h.opDepth + 3 ≤ c) (hP : P.opDepth ≤ c) :
    LRealizes (L.descent.gen Ls hs P) ({J | J ∈ descentHypsL Ls hs} ∪
        {[] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)],
          [] ⟹ᶜ [.eq P (hs.getLastD (.const 0))]}) c
      (12 * (2 ^ b * (Expr.sizeList hs + P.size + 2)) ^ 12) ([] ⟹ᶜ [.eq P (.const 0)]) := by
  obtain ⟨H, hH⟩ : ∃ H : Set (Judgement V), H = {J | J ∈ descentHypsL Ls hs} ∪
      {[] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)],
        [] ⟹ᶜ [.eq P (hs.getLastD (.const 0))]} := ⟨_, rfl⟩
  rw [← hH]
  /- Step 1: all levels. -/
  have hlast := LRealizes.descent_chain_list (c := c) b (Expr.sizeList hs) Ls hs H hlen hb hdep
    (fun h hh => Expr.size_le_sizeList hh) (fun J hJ => by rw [hH]; exact Or.inl hJ)
    (by rw [hH]; exact Or.inr (Or.inl rfl))
  /- Step 2: the terminal hypothesis and transitivity. -/
  have hmem : hs.getLastD (.const 0) ∈ Expr.const 0 :: hs := List.getLastD_mem_cons
  have hld : (hs.getLastD (.const 0)).opDepth ≤ c := by
    rcases List.mem_cons.1 hmem with h | h
    · rw [h]; exact Nat.zero_le c
    · have := hdep _ h; omega
  have hls : (hs.getLastD (.const 0)).size ≤ Expr.sizeList hs + 2 := by
    rcases List.mem_cons.1 hmem with h | h
    · rw [h]; simp [Expr.size]
    · have := Expr.size_le_sizeList h; omega
  have hterm := LRealizes.descent_hyp_eq (c := c) (H := H) (a := P)
    (b := hs.getLastD (.const 0)) (by rw [hH]; exact Or.inr (Or.inr rfl)) hP hld
  /- Step 3: the cost. -/
  refine (LRealizes.eq_trans hterm hlast).mono_cost ?_
  have hfin := descent_final_arith (B := 2 ^ b) (M := Expr.sizeList hs) (p := P.size)
    (L := hs.length) Nat.one_le_two_pow (Expr.size_pos P) (Expr.length_le_sizeList hs) hls
  simp only [Expr.size, Atom.sizeList_nil, Int.natAbs_zero, Nat.size_zero]
  omega

/-- **The descent**, with the list named. -/
@[blueprint "uni:lrealizes-descent-cert"
  (statement := /-- \emph{The descent, with the list named.} Under the hypotheses of the
    library's statement, with $K=12$, the generator of the list form at the lists of the
    elements of the blocks (in the order of their enumerations) realizes
    $\Rightarrow P=\underline0$. -/)]
theorem LRealizes.descent_cert {X : Type u} [DecidableEq X] [FinEnum X] (Ss : List (Finset X))
    (hs : List (Expr X)) (P : Expr X) (b c : ℕ) (hlen : hs.length = Ss.length + 1)
    (hb : ∀ S ∈ Ss, S.card ≤ b) (hdep : ∀ h ∈ hs, h.opDepth + 3 ≤ c) (hP : P.opDepth ≤ c) :
    LRealizes (L.descent.gen (Ss.map fun S => (enum S).map Subtype.val) hs P)
      ({J | J ∈ descentHyps Ss hs} ∪
        {[] ⟹ᶜ [.eq (hs.headD (.const 0)) (.const 0)],
          [] ⟹ᶜ [.eq P (hs.getLastD (.const 0))]}) c
      (12 * (2 ^ b * (Expr.sizeList hs + P.size + 2)) ^ 12) ([] ⟹ᶜ [.eq P (.const 0)]) := by
  rw [descentHyps_eq_descentHypsL]
  refine LRealizes.descent_cert_list _ hs P b c (by simpa using hlen) (fun xs hxs => ?_) hdep hP
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hxs
  rw [length_enum_map_val]
  exact hb S hS

end Descent

/-! ### The library's statements of the descent, recovered -/

example : type_of% @descent_level.{u} := by
  intro X _ _ H c S h h' hc s₁ s₂ h₁ h₂
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (LRealizes.descent_level S h h' hc h₁ h₂).derives

example : type_of% @descent_hyp_eq.{u} := fun hJ ha hb => by
  classical
  exact (LRealizes.descent_hyp_eq hJ ha hb).derives

example : type_of% @descent_chain.{u} := fun b M Ss hs H hlen hb hdep hsize hH hroot =>
  (LRealizes.descent_chain b M Ss hs H hlen hb hdep hsize hH hroot).derives

example : type_of% @descent_cert.{u} :=
  ⟨12, fun _ _ _ Ss hs P b c hlen hb hdep hP =>
    (LRealizes.descent_cert Ss hs P b c hlen hb hdep hP).derives⟩

end Cert

end TC0SubExp
