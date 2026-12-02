import TC0SubExp.Uniform.Compile.CongrC
import TC0SubExp.Uniform.Compile.LawsN

/-!
# The congruence axioms compile, with generators (stage U4, part Q3, `Congr`)

The realized form of `Cert.compile_congr`: for first-order axioms (`FAxiom.congrAdd`,
`congrMul`, `congrSum`, `congrProd`) with full tables, the generators `congrAddGen A c`, …
(the generators of `CongrC.lean` at the encodings `encNT A.T c` of the operands, the generators
`Can.canGen A c` of their canonicality and the generators of the formulas of the antecedent)
realize the compiled sequents, for every package with law generators (`compile_congr_realized`)
and, with the first-order encoding `encJN`, for the constructed package
(`compile_congr_fo_realized`). The constant absorbs the factor `3` of the flat congruence
generator (`3 * constK c₀ Q` against the library's `constK c₀ Q`).
-/

namespace TC0SubExp

universe u

open Formula ArithImpl CertFO

namespace Cert

namespace Congr

variable {V : Type u}

/-! ### The generators -/

section Gen

variable [DecidableEq V] (A : ArithPackageGen) (c : ℕ)

/-- The antecedent of a binary congruence axiom, encoded. -/
@[blueprint "uni:congr-ctx2"
  (statement := /-- The antecedent $\mathrm{Eq}(x,x'),\mathrm{Eq}(y,y')$ of a binary
    congruence axiom. -/)]
def ctx2 {B₁ B₂ B₁' B₂' : ℕ} (x : Interface V B₁) (y : Interface V B₂) (x' : Interface V B₁')
    (y' : Interface V B₂') : List (Formula V) :=
  [eqFormula x x', eqFormula y y']

/-- The antecedent of a congruence axiom of sums or products, encoded at depth `c`. -/
@[blueprint "uni:congr-ctxl"
  (statement := /-- The antecedent $\mathrm{Eq}([\![e_i]\!],[\![e'_i]\!])$, $i<m$, of a
    congruence axiom of $\sum$ or $\prod$, the encodings at depth $c$. -/)]
def ctxL (es es' : List (FExpr V)) : List (Formula V) :=
  List.zipWith (fun a a' => eqFormula (encNT A.toArithTemplates c a).2
    (encNT A.toArithTemplates c a').2) es es'

/-- The generator of the compiled congruence axiom of `+`. -/
@[blueprint "uni:congr-add-gen"
  (statement := /-- The generator of the compiled axiom $a=a',b=b'\Rightarrow a+b=a'+b'$: the
    generator of the congruence of $\mathsf{Add}$ at the encodings at depth $c$, with the
    generators of the canonicality of the encodings and of the formulas of the antecedent. -/)]
def congrAddGen (a a' b b' : FExpr V) : PTK.Derivation V :=
  addPadCongr.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (encNT A.toArithTemplates c a').2 (encNT A.toArithTemplates c b').2
    (ctx2 (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
      (encNT A.toArithTemplates c a').2 (encNT A.toArithTemplates c b').2)
    (Can.canGen A c a) (Can.canGen A c b) (Can.canGen A c a') (Can.canGen A c b')
    (derivesOfMem.gen (eqFormula (encNT A.toArithTemplates c a).2
      (encNT A.toArithTemplates c a').2)
      (ctx2 (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
        (encNT A.toArithTemplates c a').2 (encNT A.toArithTemplates c b').2))
    (derivesOfMem.gen (eqFormula (encNT A.toArithTemplates c b).2
      (encNT A.toArithTemplates c b').2)
      (ctx2 (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
        (encNT A.toArithTemplates c a').2 (encNT A.toArithTemplates c b').2))

/-- The generator of the compiled congruence axiom of `·`. -/
@[blueprint "uni:congr-mul-gen"
  (statement := /-- The generator of the compiled axiom $a=a',b=b'\Rightarrow a\cdot b=a'\cdot
    b'$. -/)]
def congrMulGen (a a' b b' : FExpr V) : PTK.Derivation V :=
  mulPadCongr.gen A (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
    (encNT A.toArithTemplates c a').2 (encNT A.toArithTemplates c b').2
    (ctx2 (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
      (encNT A.toArithTemplates c a').2 (encNT A.toArithTemplates c b').2)
    (Can.canGen A c a) (Can.canGen A c b) (Can.canGen A c a') (Can.canGen A c b')
    (derivesOfMem.gen (eqFormula (encNT A.toArithTemplates c a).2
      (encNT A.toArithTemplates c a').2)
      (ctx2 (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
        (encNT A.toArithTemplates c a').2 (encNT A.toArithTemplates c b').2))
    (derivesOfMem.gen (eqFormula (encNT A.toArithTemplates c b).2
      (encNT A.toArithTemplates c b').2)
      (ctx2 (encNT A.toArithTemplates c a).2 (encNT A.toArithTemplates c b).2
        (encNT A.toArithTemplates c a').2 (encNT A.toArithTemplates c b').2))

/-- The generator of the compiled congruence axiom of `∑` (the realizers on the positions; the
default expression `const 0` is never read: the positions are below the lengths). -/
@[blueprint "uni:congr-sum-gen"
  (statement := /-- The generator of the compiled axiom $e_1=e'_1,\dots\Rightarrow\sum\mathbf e
    =\sum\mathbf e'$: the generator of the congruence of $\mathsf{Sum}$ for the two lists of
    encodings at depth $c$, with the generators of the canonicality of the encodings and of
    the formulas of the antecedent at every position. -/)]
def congrSumGen (es es' : List (FExpr V)) : PTK.Derivation V :=
  sumListCongr.gen A (es.map (encNT A.toArithTemplates c)) (es'.map (encNT A.toArithTemplates c))
    (ctxL A c es es') (fun i => Can.canGen A c (es.getD i (.const 0)))
    (fun i => Can.canGen A c (es'.getD i (.const 0)))
    (fun i => derivesOfMem.gen (eqFormula (encNT A.toArithTemplates c (es.getD i (.const 0))).2
      (encNT A.toArithTemplates c (es'.getD i (.const 0))).2) (ctxL A c es es'))

/-- The generator of the compiled congruence axiom of `∏`. -/
@[blueprint "uni:congr-prod-gen"
  (statement := /-- The generator of the compiled axiom $e_1=e'_1,\dots\Rightarrow\prod\mathbf e
    =\prod\mathbf e'$. -/)]
def congrProdGen (es es' : List (FExpr V)) : PTK.Derivation V :=
  prodListCongr.gen A (es.map (encNT A.toArithTemplates c))
    (es'.map (encNT A.toArithTemplates c)) (ctxL A c es es')
    (fun i => Can.canGen A c (es.getD i (.const 0)))
    (fun i => Can.canGen A c (es'.getD i (.const 0)))
    (fun i => derivesOfMem.gen (eqFormula (encNT A.toArithTemplates c (es.getD i (.const 0))).2
      (encNT A.toArithTemplates c (es'.getD i (.const 0))).2) (ctxL A c es es'))

end Gen

/-! ### Lists of encodings -/

theorem map_encNT_eq (T : ArithTemplates) (c : ℕ) :
    ∀ es : List (FExpr V), (∀ a ∈ es, a.opDepth ≤ c) →
      es.map (encNT T c) = encList T (FExpr.toExprList es)
  | [], _ => rfl
  | e :: es, h => by
    rw [List.map_cons, FExpr.toExprList_eq_map, List.map_cons, encList, ← FExpr.toExprList_eq_map,
      encNT_eq T c e (h e List.mem_cons_self),
      map_encNT_eq T c es fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem ctxL_eq (A : ArithPackageGen) (c : ℕ) :
    ∀ es es' : List (FExpr V), (∀ a ∈ es, a.opDepth ≤ c) → (∀ a ∈ es', a.opDepth ≤ c) →
      ctxL A c es es' =
        (List.zipWith Atom.eq (FExpr.toExprList es) (FExpr.toExprList es')).map
          (encAtom A.toArithTemplates)
  | [], _, _, _ => by simp [ctxL, FExpr.toExprList_eq_map]
  | _ :: _, [], _, _ => by simp [ctxL, FExpr.toExprList_eq_map]
  | e :: es, e' :: es', h, h' => by
    have ih := ctxL_eq A c es es' (fun a ha => h a (List.mem_cons_of_mem _ ha))
      (fun a ha => h' a (List.mem_cons_of_mem _ ha))
    simp only [ctxL, List.zipWith_cons_cons, FExpr.toExprList_eq_map, List.map_cons] at ih ⊢
    rw [ih, encNT_eq _ c e (h e List.mem_cons_self), encNT_eq _ c e' (h' e' List.mem_cons_self)]
    rfl

theorem get_encList (T : ArithTemplates) :
    ∀ (es : List (Expr V)) (i : ℕ) (hi : i < (encList T es).length),
      (encList T es)[i] = enc T (es.getD i (.const 0))
  | [], i, hi => absurd hi (by simp [encList])
  | e :: es, 0, _ => rfl
  | e :: es, i + 1, hi => by
    simp only [encList, List.getElem_cons_succ, List.getD_cons_succ]
    exact get_encList T es i _

theorem getD_toExprList (es : List (FExpr V)) (i : ℕ) (hi : i < es.length) :
    (FExpr.toExprList es).getD i (.const 0) = (es.getD i (.const 0)).toExpr := by
  rw [FExpr.toExprList_eq_map, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ hi, List.getElem_map]

/-! ### The realized statement -/

theorem bound3_le (c₀ Q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    3 * bound c₀ (Q * n ^ Q) ≤ 3 * constK c₀ Q * n ^ (3 * constK c₀ Q) := by
  have h := bound_le c₀ Q hn
  have h2 : n ^ constK c₀ Q ≤ n ^ (3 * constK c₀ Q) := Nat.pow_le_pow_right hn (by omega)
  calc 3 * bound c₀ (Q * n ^ Q) ≤ 3 * (constK c₀ Q * n ^ constK c₀ Q) :=
        Nat.mul_le_mul_left 3 h
    _ ≤ 3 * (constK c₀ Q * n ^ (3 * constK c₀ Q)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ h2)
    _ = 3 * constK c₀ Q * n ^ (3 * constK c₀ Q) := by ring

/-- **The congruence axioms compile, with generators** (the realized form of
`Cert.compile_congr` for first-order axioms with full tables). -/
@[blueprint "uni:compile-congr-realized"
  (statement := /-- \emph{(E), congruence of the operations, compiles, with generators.} For
    every arithmetic package with law generators and every $c$ there is $K$ such that for every
    congruence axiom of $+,\cdot,\sum,\prod$ on first-order data with full tables (and lists
    of the same length), of depth $\le c$, the generator of this file realizes the compiled
    sequent $[\![J]\!]$ with depth $D(d_0,c)$ and size $K\cdot\mathrm{cost}^K$. The constant is
    $3\kappa(c_0,Q)$ (the library's $\kappa(c_0,Q)$ times the factor $3$ of the flat
    congruence generator). -/)]
theorem compile_congr_realized (A : ArithPackageGen) (c : ℕ) : ∃ K : ℕ,
    ∀ (V : Type u) [DecidableEq V],
    (∀ a a' b b' : FExpr V, (FAxiom.congrAdd a a' b b').full = true →
      (FAxiom.congrAdd a a' b b').judgement.depth ≤ c →
      PTK.Realizes (congrAddGen A c a a' b b') ∅ (compileDepth A.d₀ c)
        (K * (FAxiom.congrAdd a a' b b').cost ^ K)
        (encJ A.toArithTemplates (FAxiom.congrAdd a a' b b').judgement.toJ)) ∧
    (∀ a a' b b' : FExpr V, (FAxiom.congrMul a a' b b').full = true →
      (FAxiom.congrMul a a' b b').judgement.depth ≤ c →
      PTK.Realizes (congrMulGen A c a a' b b') ∅ (compileDepth A.d₀ c)
        (K * (FAxiom.congrMul a a' b b').cost ^ K)
        (encJ A.toArithTemplates (FAxiom.congrMul a a' b b').judgement.toJ)) ∧
    (∀ es es' : List (FExpr V), (FAxiom.congrSum es es').ok = true →
      (FAxiom.congrSum es es').full = true → (FAxiom.congrSum es es').judgement.depth ≤ c →
      PTK.Realizes (congrSumGen A c es es') ∅ (compileDepth A.d₀ c)
        (K * (FAxiom.congrSum es es').cost ^ K)
        (encJ A.toArithTemplates (FAxiom.congrSum es es').judgement.toJ)) ∧
    (∀ es es' : List (FExpr V), (FAxiom.congrProd es es').ok = true →
      (FAxiom.congrProd es es').full = true → (FAxiom.congrProd es es').judgement.depth ≤ c →
      PTK.Realizes (congrProdGen A c es es') ∅ (compileDepth A.d₀ c)
        (K * (FAxiom.congrProd es es').cost ^ K)
        (encJ A.toArithTemplates (FAxiom.congrProd es es').judgement.toJ)) := by
  /-- Step 1 (the operands). The encodings of first-order expressions with full tables are
  operands with the realizers `Can.canGen A c` (`Realizes.exists\_operand`); the constant is
  three times the library's. -/
  obtain ⟨Q, hQ1, hQ⟩ := Realizes.exists_operand A c
  refine ⟨3 * constK A.c₀ Q, fun V _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a a' b b' hf hc
    have hfull : a.full = true ∧ a'.full = true ∧ b.full = true ∧ b'.full = true := by
      simp only [FAxiom.full, FAxiom.judgement, FJudgement.full, List.all_cons, List.all_nil,
        FAtom.full, FExpr.full, Bool.and_true, Bool.and_eq_true] at hf
      tauto
    obtain ⟨fa, fa', fb, fb'⟩ := hfull
    have hJ : (FAxiom.congrAdd a a' b b').judgement.toJ =
        (Axiom.congrAdd a.toExpr a'.toExpr b.toExpr b'.toExpr).judgement :=
      (FAxiom.judgement_toAxiom _ rfl).symm
    have hC : (FAxiom.congrAdd a a' b b').cost =
        (Axiom.congrAdd a.toExpr a'.toExpr b.toExpr b'.toExpr).cost :=
      (FAxiom.cost_toAxiom _ rfl).symm
    rw [← FJudgement.depth_toJ, hJ] at hc
    rw [hJ, hC]
    have hdep : max a.toExpr.opDepth b.toExpr.opDepth + 1 ≤ c ∧
        max a'.toExpr.opDepth b'.toExpr.opDepth + 1 ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth]
        at hc
      omega
    simp only [FExpr.opDepth_toExpr] at hdep
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost : a.size + a'.size + b.size + b'.size ≤
        (Axiom.congrAdd a.toExpr a'.toExpr b.toExpr b'.toExpr).cost := by
      change _ ≤ (Axiom.congrAdd a.toExpr a'.toExpr b.toExpr b'.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size, FExpr.size_toExpr]
      omega
    generalize (Axiom.congrAdd a.toExpr a'.toExpr b.toExpr b'.toExpr).cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by
      have := Expr.size_pos a.toExpr
      rw [FExpr.size_toExpr] at this
      omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hDk : compileDepth A.d₀ (k + 1) = k * (A.d₀ + 2) + 3 * (A.d₀ + 2) + 8 := by
      unfold compileDepth
      ring
    have oa := hQ V a k n (compileDepth A.d₀ (k + 1)) fa (by omega) (by omega) (by omega)
      (by omega)
    have oa' := hQ V a' k n (compileDepth A.d₀ (k + 1)) fa' (by omega) (by omega) (by omega)
      (by omega)
    have ob := hQ V b k n (compileDepth A.d₀ (k + 1)) fb (by omega) (by omega) (by omega)
      (by omega)
    have ob' := hQ V b' k n (compileDepth A.d₀ (k + 1)) fb' (by omega) (by omega) (by omega)
      (by omega)
    rw [congrAddGen, encNT_eq _ _ a (by omega), encNT_eq _ _ a' (by omega),
      encNT_eq _ _ b (by omega), encNT_eq _ _ b' (by omega)]
    obtain ⟨-, hg, hder⟩ := Realizes.ctx_derives (hyps := (∅ : Set (Sequent V)))
      (Γ := ctx2 (enc A.toArithTemplates a.toExpr).2 (enc A.toArithTemplates b.toExpr).2
        (enc A.toArithTemplates a'.toExpr).2 (enc A.toArithTemplates b'.toExpr).2) hT1
      (e := 3 + k * (A.d₀ + 2)) (D := compileDepth A.d₀ (k + 1)) (by omega) (by omega)
      (by
        intro F hF
        simp only [ctx2, List.mem_cons, List.mem_nil_iff, or_false] at hF
        rcases hF with rfl | rfl
        · exact ⟨_, _, _, _, rfl, oa.1, oa'.1, oa.2.1, oa'.2.1⟩
        · exact ⟨_, _, _, _, rfl, ob.1, ob'.1, ob.2.1, ob'.2.1⟩)
      (by simp only [ctx2, List.length_cons, List.length_nil]; omega)
    have key := Realizes.eqFormula_addPad_congr A (enc A.toArithTemplates a.toExpr).2
      (enc A.toArithTemplates b.toExpr).2 (enc A.toArithTemplates a'.toExpr).2
      (enc A.toArithTemplates b'.toExpr).2 _ (EncSize.one_le_max_enc _ _ _)
      (EncSize.one_le_max_enc _ _ _) oa ob oa' ob' (hder _ (by simp [ctx2]))
      (hder _ (by simp [ctx2])) le_rfl hg (by omega) (by omega)
    exact key.mono_bounds le_rfl (bound3_le A.c₀ Q hn1)
  · intro a a' b b' hf hc
    have hfull : a.full = true ∧ a'.full = true ∧ b.full = true ∧ b'.full = true := by
      simp only [FAxiom.full, FAxiom.judgement, FJudgement.full, List.all_cons, List.all_nil,
        FAtom.full, FExpr.full, Bool.and_true, Bool.and_eq_true] at hf
      tauto
    obtain ⟨fa, fa', fb, fb'⟩ := hfull
    have hJ : (FAxiom.congrMul a a' b b').judgement.toJ =
        (Axiom.congrMul a.toExpr a'.toExpr b.toExpr b'.toExpr).judgement :=
      (FAxiom.judgement_toAxiom _ rfl).symm
    have hC : (FAxiom.congrMul a a' b b').cost =
        (Axiom.congrMul a.toExpr a'.toExpr b.toExpr b'.toExpr).cost :=
      (FAxiom.cost_toAxiom _ rfl).symm
    rw [← FJudgement.depth_toJ, hJ] at hc
    rw [hJ, hC]
    have hdep : max a.toExpr.opDepth b.toExpr.opDepth + 1 ≤ c ∧
        max a'.toExpr.opDepth b'.toExpr.opDepth + 1 ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth]
        at hc
      omega
    simp only [FExpr.opDepth_toExpr] at hdep
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost : a.size + a'.size + b.size + b'.size ≤
        (Axiom.congrMul a.toExpr a'.toExpr b.toExpr b'.toExpr).cost := by
      change _ ≤ (Axiom.congrMul a.toExpr a'.toExpr b.toExpr b'.toExpr).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size, FExpr.size_toExpr]
      omega
    generalize (Axiom.congrMul a.toExpr a'.toExpr b.toExpr b'.toExpr).cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by
      have := Expr.size_pos a.toExpr
      rw [FExpr.size_toExpr] at this
      omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hDk : compileDepth A.d₀ (k + 1) = k * (A.d₀ + 2) + 3 * (A.d₀ + 2) + 8 := by
      unfold compileDepth
      ring
    have oa := hQ V a k n (compileDepth A.d₀ (k + 1)) fa (by omega) (by omega) (by omega)
      (by omega)
    have oa' := hQ V a' k n (compileDepth A.d₀ (k + 1)) fa' (by omega) (by omega) (by omega)
      (by omega)
    have ob := hQ V b k n (compileDepth A.d₀ (k + 1)) fb (by omega) (by omega) (by omega)
      (by omega)
    have ob' := hQ V b' k n (compileDepth A.d₀ (k + 1)) fb' (by omega) (by omega) (by omega)
      (by omega)
    rw [congrMulGen, encNT_eq _ _ a (by omega), encNT_eq _ _ a' (by omega),
      encNT_eq _ _ b (by omega), encNT_eq _ _ b' (by omega)]
    obtain ⟨-, hg, hder⟩ := Realizes.ctx_derives (hyps := (∅ : Set (Sequent V)))
      (Γ := ctx2 (enc A.toArithTemplates a.toExpr).2 (enc A.toArithTemplates b.toExpr).2
        (enc A.toArithTemplates a'.toExpr).2 (enc A.toArithTemplates b'.toExpr).2) hT1
      (e := 3 + k * (A.d₀ + 2)) (D := compileDepth A.d₀ (k + 1)) (by omega) (by omega)
      (by
        intro F hF
        simp only [ctx2, List.mem_cons, List.mem_nil_iff, or_false] at hF
        rcases hF with rfl | rfl
        · exact ⟨_, _, _, _, rfl, oa.1, oa'.1, oa.2.1, oa'.2.1⟩
        · exact ⟨_, _, _, _, rfl, ob.1, ob'.1, ob.2.1, ob'.2.1⟩)
      (by simp only [ctx2, List.length_cons, List.length_nil]; omega)
    have key := Realizes.eqFormula_mulPad_congr A (enc A.toArithTemplates a.toExpr).2
      (enc A.toArithTemplates b.toExpr).2 (enc A.toArithTemplates a'.toExpr).2
      (enc A.toArithTemplates b'.toExpr).2 _ (EncSize.one_le_max_enc _ _ _)
      (EncSize.one_le_max_enc _ _ _) oa ob oa' ob' (hder _ (by simp [ctx2]))
      (hder _ (by simp [ctx2])) le_rfl hg (by omega) (by omega)
    exact key.mono_bounds le_rfl (bound3_le A.c₀ Q hn1)
  · intro es es' hok hf hc
    have hlen : es.length = es'.length := by simpa [FAxiom.ok] using hok
    have hfull : (∀ a ∈ es, a.full = true) ∧ ∀ a ∈ es', a.full = true := by
      simp only [FAxiom.full, FAxiom.judgement, FJudgement.full, List.all_cons, List.all_nil,
        FAtom.full, FExpr.full, FExpr.fullList_eq_all, Bool.and_true, Bool.and_eq_true,
        List.all_eq_true] at hf
      exact hf.2
    have hJ : (FAxiom.congrSum es es').judgement.toJ =
        ((FAxiom.congrSum es es').toAxiom hok).judgement := (FAxiom.judgement_toAxiom _ hok).symm
    have hC : (FAxiom.congrSum es es').cost = ((FAxiom.congrSum es es').toAxiom hok).cost :=
      (FAxiom.cost_toAxiom _ hok).symm
    rw [← FJudgement.depth_toJ, hJ] at hc
    rw [hJ, hC]
    simp only [FAxiom.toAxiom] at hc ⊢
    have hdep : Expr.opDepthList (FExpr.toExprList es) + 1 ≤ c ∧
        Expr.opDepthList (FExpr.toExprList es') + 1 ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth]
        at hc
      omega
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hd : ∀ a ∈ es, a.opDepth ≤ k := fun a ha => by
      have hmem : a.toExpr ∈ FExpr.toExprList es := by
        rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem ha
      have := Expr.opDepthList_le_iff.1 (le_refl (Expr.opDepthList (FExpr.toExprList es)))
        _ hmem
      rw [FExpr.opDepth_toExpr] at this
      omega
    have hd' : ∀ a ∈ es', a.opDepth ≤ k := fun a ha => by
      have hmem : a.toExpr ∈ FExpr.toExprList es' := by
        rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem ha
      have := Expr.opDepthList_le_iff.1 (le_refl (Expr.opDepthList (FExpr.toExprList es')))
        _ hmem
      rw [FExpr.opDepth_toExpr] at this
      omega
    have hlen' : (FExpr.toExprList es).length = (FExpr.toExprList es').length := by
      rw [FExpr.length_toExprList, FExpr.length_toExprList]; exact hlen
    have hcost : Expr.sizeList (FExpr.toExprList es) + Expr.sizeList (FExpr.toExprList es') + 1 ≤
        (Axiom.congrSum (FExpr.toExprList es) (FExpr.toExprList es') hlen').cost := by
      change _ ≤ (Axiom.congrSum (FExpr.toExprList es) (FExpr.toExprList es')
        hlen').judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    generalize (Axiom.congrSum (FExpr.toExprList es) (FExpr.toExprList es') hlen').cost = n
      at hcost ⊢
    have hn1 : 1 ≤ n := by omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hnT : n ≤ Q * n ^ Q :=
      (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hQ1)
    have hDk : compileDepth A.d₀ (k + 1) = k * (A.d₀ + 2) + 3 * (A.d₀ + 2) + 8 := by
      unfold compileDepth
      ring
    have hsz : ∀ a ∈ es, a.size ≤ n := fun a ha => by
      have := Expr.size_le_sizeList (es := FExpr.toExprList es) (e := a.toExpr)
        (by rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem ha)
      rw [FExpr.size_toExpr] at this
      omega
    have hsz' : ∀ a ∈ es', a.size ≤ n := fun a ha => by
      have := Expr.size_le_sizeList (es := FExpr.toExprList es') (e := a.toExpr)
        (by rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem ha)
      rw [FExpr.size_toExpr] at this
      omega
    have op : ∀ a ∈ es, ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
        (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a.toExpr).2 (Can.canGen A (k + 1) a) :=
      fun a ha => hQ V a k n _ (hfull.1 a ha) (hd a ha) (by omega) (hsz a ha) (by omega)
    have op' : ∀ a ∈ es', ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
        (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a.toExpr).2
          (Can.canGen A (k + 1) a) :=
      fun a ha => hQ V a k n _ (hfull.2 a ha) (hd' a ha) (by omega) (hsz' a ha) (by omega)
    have hm : es.length ≤ Q * n ^ Q := by
      have := Expr.length_le_sizeList (FExpr.toExprList es)
      rw [FExpr.length_toExprList] at this
      omega
    have hd1 : ∀ a ∈ es, a.opDepth ≤ k + 1 := fun a ha => (hd a ha).trans (by omega)
    have hd1' : ∀ a ∈ es', a.opDepth ≤ k + 1 := fun a ha => (hd' a ha).trans (by omega)
    rw [congrSumGen, map_encNT_eq _ _ es hd1, map_encNT_eq _ _ es' hd1',
      ctxL_eq A _ es es' hd1 hd1']
    obtain ⟨hΓd, hg, hder⟩ := Realizes.ctx_derives (hyps := (∅ : Set (Sequent V)))
      (Γ := (List.zipWith Atom.eq (FExpr.toExprList es) (FExpr.toExprList es')).map
        (encAtom A.toArithTemplates)) hT1
      (e := 3 + k * (A.d₀ + 2)) (D := compileDepth A.d₀ (k + 1)) (by omega) (by omega)
      (by
        intro F hF
        obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hF
        obtain ⟨a, ha, a', ha', rfl⟩ := exists_of_mem_zipWith_eq hP
        rw [FExpr.toExprList_eq_map] at ha ha'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 ha'
        exact ⟨_, _, _, _, rfl, (op b hb).1, (op' b' hb').1, (op b hb).2.1, (op' b' hb').2.1⟩)
      (by
        rw [List.length_map, List.length_zipWith, FExpr.length_toExprList,
          FExpr.length_toExprList]
        omega)
    have hl : ∀ (i : ℕ) (hi : i < (encList A.toArithTemplates (FExpr.toExprList es)).length),
        ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
          (compileDepth A.d₀ (k + 1))
          ((encList A.toArithTemplates (FExpr.toExprList es)).get ⟨i, hi⟩).2
          (Can.canGen A (k + 1) (es.getD i (.const 0))) := fun i hi => by
      have hi' : i < es.length := by
        rwa [length_encList, FExpr.length_toExprList] at hi
      rw [List.get_eq_getElem, get_encList, getD_toExprList es i hi']
      exact op _ (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
    have hl' : ∀ (i : ℕ) (hi : i < (encList A.toArithTemplates (FExpr.toExprList es')).length),
        ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
          (compileDepth A.d₀ (k + 1))
          ((encList A.toArithTemplates (FExpr.toExprList es')).get ⟨i, hi⟩).2
          (Can.canGen A (k + 1) (es'.getD i (.const 0))) := fun i hi => by
      have hi' : i < es'.length := by
        rwa [length_encList, FExpr.length_toExprList] at hi
      rw [List.get_eq_getElem, get_encList, getD_toExprList es' i hi']
      exact op' _ (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
    have key := Realizes.eqFormula_sumOf_list_congr A
      (encList A.toArithTemplates (FExpr.toExprList es))
      (encList A.toArithTemplates (FExpr.toExprList es'))
      (σ := fun i => derivesOfMem.gen
        (eqFormula (encNT A.toArithTemplates (k + 1) (es.getD i (.const 0))).2
          (encNT A.toArithTemplates (k + 1) (es'.getD i (.const 0))).2)
        ((List.zipWith Atom.eq (FExpr.toExprList es) (FExpr.toExprList es')).map
          (encAtom A.toArithTemplates)))
      (by rw [length_encList, length_encList]; exact hlen') _ hT1
      (by rw [length_encList, FExpr.length_toExprList]; exact hm) hl hl'
      (fun i hi hi' => by
        have hi₁ : i < es.length := by
          rwa [length_encList, FExpr.length_toExprList] at hi
        have hi₂ : i < es'.length := by
          rwa [length_encList, FExpr.length_toExprList] at hi'
        have hm₁ : es.getD i (.const 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hi₁]; exact List.getElem_mem hi₁
        have hm₂ : es'.getD i (.const 0) ∈ es' := by
          rw [List.getD_eq_getElem _ _ hi₂]; exact List.getElem_mem hi₂
        have hF := eqFormula_mem_map_zipWith A.toArithTemplates (FExpr.toExprList es)
          (FExpr.toExprList es') i hi hi'
        rw [List.get_eq_getElem, List.get_eq_getElem, get_encList, get_encList,
          getD_toExprList es i hi₁, getD_toExprList es' i hi₂] at hF ⊢
        rw [encNT_eq _ _ _ (hd1 _ hm₁), encNT_eq _ _ _ (hd1' _ hm₂)]
        exact hder _ hF)
      hΓd le_rfl hg (by omega) (by omega)
    exact key.mono_bounds le_rfl (bound3_le A.c₀ Q hn1)
  · intro es es' hok hf hc
    have hlen : es.length = es'.length := by simpa [FAxiom.ok] using hok
    have hfull : (∀ a ∈ es, a.full = true) ∧ ∀ a ∈ es', a.full = true := by
      simp only [FAxiom.full, FAxiom.judgement, FJudgement.full, List.all_cons, List.all_nil,
        FAtom.full, FExpr.full, FExpr.fullList_eq_all, Bool.and_true, Bool.and_eq_true,
        List.all_eq_true] at hf
      exact hf.2
    have hJ : (FAxiom.congrProd es es').judgement.toJ =
        ((FAxiom.congrProd es es').toAxiom hok).judgement := (FAxiom.judgement_toAxiom _ hok).symm
    have hC : (FAxiom.congrProd es es').cost = ((FAxiom.congrProd es es').toAxiom hok).cost :=
      (FAxiom.cost_toAxiom _ hok).symm
    rw [← FJudgement.depth_toJ, hJ] at hc
    rw [hJ, hC]
    simp only [FAxiom.toAxiom] at hc ⊢
    have hdep : Expr.opDepthList (FExpr.toExprList es) + 1 ≤ c ∧
        Expr.opDepthList (FExpr.toExprList es') + 1 ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, Expr.opDepth]
        at hc
      omega
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hd : ∀ a ∈ es, a.opDepth ≤ k := fun a ha => by
      have hmem : a.toExpr ∈ FExpr.toExprList es := by
        rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem ha
      have := Expr.opDepthList_le_iff.1 (le_refl (Expr.opDepthList (FExpr.toExprList es)))
        _ hmem
      rw [FExpr.opDepth_toExpr] at this
      omega
    have hd' : ∀ a ∈ es', a.opDepth ≤ k := fun a ha => by
      have hmem : a.toExpr ∈ FExpr.toExprList es' := by
        rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem ha
      have := Expr.opDepthList_le_iff.1 (le_refl (Expr.opDepthList (FExpr.toExprList es')))
        _ hmem
      rw [FExpr.opDepth_toExpr] at this
      omega
    have hlen' : (FExpr.toExprList es).length = (FExpr.toExprList es').length := by
      rw [FExpr.length_toExprList, FExpr.length_toExprList]; exact hlen
    have hcost : Expr.sizeList (FExpr.toExprList es) + Expr.sizeList (FExpr.toExprList es') + 1 ≤
        (Axiom.congrProd (FExpr.toExprList es) (FExpr.toExprList es') hlen').cost := by
      change _ ≤ (Axiom.congrProd (FExpr.toExprList es) (FExpr.toExprList es')
        hlen').judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    generalize (Axiom.congrProd (FExpr.toExprList es) (FExpr.toExprList es') hlen').cost = n
      at hcost ⊢
    have hn1 : 1 ≤ n := by omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hnT : n ≤ Q * n ^ Q :=
      (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hQ1)
    have hDk : compileDepth A.d₀ (k + 1) = k * (A.d₀ + 2) + 3 * (A.d₀ + 2) + 8 := by
      unfold compileDepth
      ring
    have hsz : ∀ a ∈ es, a.size ≤ n := fun a ha => by
      have := Expr.size_le_sizeList (es := FExpr.toExprList es) (e := a.toExpr)
        (by rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem ha)
      rw [FExpr.size_toExpr] at this
      omega
    have hsz' : ∀ a ∈ es', a.size ≤ n := fun a ha => by
      have := Expr.size_le_sizeList (es := FExpr.toExprList es') (e := a.toExpr)
        (by rw [FExpr.toExprList_eq_map]; exact List.mem_map_of_mem ha)
      rw [FExpr.size_toExpr] at this
      omega
    have op : ∀ a ∈ es, ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
        (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a.toExpr).2 (Can.canGen A (k + 1) a) :=
      fun a ha => hQ V a k n _ (hfull.1 a ha) (hd a ha) (by omega) (hsz a ha) (by omega)
    have op' : ∀ a ∈ es', ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
        (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a.toExpr).2
          (Can.canGen A (k + 1) a) :=
      fun a ha => hQ V a k n _ (hfull.2 a ha) (hd' a ha) (by omega) (hsz' a ha) (by omega)
    have hm : es.length ≤ Q * n ^ Q := by
      have := Expr.length_le_sizeList (FExpr.toExprList es)
      rw [FExpr.length_toExprList] at this
      omega
    have hd1 : ∀ a ∈ es, a.opDepth ≤ k + 1 := fun a ha => (hd a ha).trans (by omega)
    have hd1' : ∀ a ∈ es', a.opDepth ≤ k + 1 := fun a ha => (hd' a ha).trans (by omega)
    rw [congrProdGen, map_encNT_eq _ _ es hd1, map_encNT_eq _ _ es' hd1',
      ctxL_eq A _ es es' hd1 hd1']
    obtain ⟨hΓd, hg, hder⟩ := Realizes.ctx_derives (hyps := (∅ : Set (Sequent V)))
      (Γ := (List.zipWith Atom.eq (FExpr.toExprList es) (FExpr.toExprList es')).map
        (encAtom A.toArithTemplates)) hT1
      (e := 3 + k * (A.d₀ + 2)) (D := compileDepth A.d₀ (k + 1)) (by omega) (by omega)
      (by
        intro F hF
        obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hF
        obtain ⟨a, ha, a', ha', rfl⟩ := exists_of_mem_zipWith_eq hP
        rw [FExpr.toExprList_eq_map] at ha ha'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        obtain ⟨b', hb', rfl⟩ := List.mem_map.1 ha'
        exact ⟨_, _, _, _, rfl, (op b hb).1, (op' b' hb').1, (op b hb).2.1, (op' b' hb').2.1⟩)
      (by
        rw [List.length_map, List.length_zipWith, FExpr.length_toExprList,
          FExpr.length_toExprList]
        omega)
    have hl : ∀ (i : ℕ) (hi : i < (encList A.toArithTemplates (FExpr.toExprList es)).length),
        ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
          (compileDepth A.d₀ (k + 1))
          ((encList A.toArithTemplates (FExpr.toExprList es)).get ⟨i, hi⟩).2
          (Can.canGen A (k + 1) (es.getD i (.const 0))) := fun i hi => by
      have hi' : i < es.length := by
        rwa [length_encList, FExpr.length_toExprList] at hi
      rw [List.get_eq_getElem, get_encList, getD_toExprList es i hi']
      exact op _ (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
    have hl' : ∀ (i : ℕ) (hi : i < (encList A.toArithTemplates (FExpr.toExprList es')).length),
        ROperand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2))
          (compileDepth A.d₀ (k + 1))
          ((encList A.toArithTemplates (FExpr.toExprList es')).get ⟨i, hi⟩).2
          (Can.canGen A (k + 1) (es'.getD i (.const 0))) := fun i hi => by
      have hi' : i < es'.length := by
        rwa [length_encList, FExpr.length_toExprList] at hi
      rw [List.get_eq_getElem, get_encList, getD_toExprList es' i hi']
      exact op' _ (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
    have key := Realizes.eqFormula_prodOf_list_congr A
      (encList A.toArithTemplates (FExpr.toExprList es))
      (encList A.toArithTemplates (FExpr.toExprList es'))
      (σ := fun i => derivesOfMem.gen
        (eqFormula (encNT A.toArithTemplates (k + 1) (es.getD i (.const 0))).2
          (encNT A.toArithTemplates (k + 1) (es'.getD i (.const 0))).2)
        ((List.zipWith Atom.eq (FExpr.toExprList es) (FExpr.toExprList es')).map
          (encAtom A.toArithTemplates)))
      (by rw [length_encList, length_encList]; exact hlen') _ hT1
      (by rw [length_encList, FExpr.length_toExprList]; exact hm) hl hl'
      (fun i hi hi' => by
        have hi₁ : i < es.length := by
          rwa [length_encList, FExpr.length_toExprList] at hi
        have hi₂ : i < es'.length := by
          rwa [length_encList, FExpr.length_toExprList] at hi'
        have hm₁ : es.getD i (.const 0) ∈ es := by
          rw [List.getD_eq_getElem _ _ hi₁]; exact List.getElem_mem hi₁
        have hm₂ : es'.getD i (.const 0) ∈ es' := by
          rw [List.getD_eq_getElem _ _ hi₂]; exact List.getElem_mem hi₂
        have hF := eqFormula_mem_map_zipWith A.toArithTemplates (FExpr.toExprList es)
          (FExpr.toExprList es') i hi hi'
        rw [List.get_eq_getElem, List.get_eq_getElem, get_encList, get_encList,
          getD_toExprList es i hi₁, getD_toExprList es' i hi₂] at hF ⊢
        rw [encNT_eq _ _ _ (hd1 _ hm₁), encNT_eq _ _ _ (hd1' _ hm₂)]
        exact hder _ hF)
      hΓd le_rfl hg (by omega) (by omega)
    exact key.mono_bounds le_rfl (bound3_le A.c₀ Q hn1)

/-- **The congruence axioms compile, with generators, for the constructed package**: the
compiled sequents are the first-order encodings `encJN c` of the judgements. -/
@[blueprint "uni:compile-congr-fo-realized"
  (statement := /-- \emph{(E), congruence, compiles uniformly.} For every $c$ there is $K$ such
    that for every congruence axiom of $+,\cdot,\sum,\prod$ on first-order data with full
    tables (and lists of the same length), of depth $\le c$, the generator at the constructed
    package with law generators realizes the first-order encoding of its judgement with depth
    $D(d_0,c)$ and size $K\cdot\mathrm{cost}^K$. -/)]
theorem compile_congr_fo_realized (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) [DecidableEq V],
    (∀ a a' b b' : FExpr V, (FAxiom.congrAdd a a' b b').full = true →
      (FAxiom.congrAdd a a' b b').judgement.depth ≤ c →
      PTK.Realizes (congrAddGen arithPackageGen c a a' b b') ∅
        (compileDepth arithPackage.d₀ c) (K * (FAxiom.congrAdd a a' b b').cost ^ K)
        (encJN c (FAxiom.congrAdd a a' b b').judgement)) ∧
    (∀ a a' b b' : FExpr V, (FAxiom.congrMul a a' b b').full = true →
      (FAxiom.congrMul a a' b b').judgement.depth ≤ c →
      PTK.Realizes (congrMulGen arithPackageGen c a a' b b') ∅
        (compileDepth arithPackage.d₀ c) (K * (FAxiom.congrMul a a' b b').cost ^ K)
        (encJN c (FAxiom.congrMul a a' b b').judgement)) ∧
    (∀ es es' : List (FExpr V), (FAxiom.congrSum es es').ok = true →
      (FAxiom.congrSum es es').full = true → (FAxiom.congrSum es es').judgement.depth ≤ c →
      PTK.Realizes (congrSumGen arithPackageGen c es es') ∅
        (compileDepth arithPackage.d₀ c) (K * (FAxiom.congrSum es es').cost ^ K)
        (encJN c (FAxiom.congrSum es es').judgement)) ∧
    (∀ es es' : List (FExpr V), (FAxiom.congrProd es es').ok = true →
      (FAxiom.congrProd es es').full = true → (FAxiom.congrProd es es').judgement.depth ≤ c →
      PTK.Realizes (congrProdGen arithPackageGen c es es') ∅
        (compileDepth arithPackage.d₀ c) (K * (FAxiom.congrProd es es').cost ^ K)
        (encJN c (FAxiom.congrProd es es').judgement)) := by
  obtain ⟨K, hK⟩ := compile_congr_realized arithPackageGen c
  have hT : Tpl = arithPackageGen.toArithTemplates := by
    rw [tpl_eq, arithPackageGen_templates]
  refine ⟨K, fun V _ => ⟨fun a a' b b' hf hc => ?_, fun a a' b b' hf hc => ?_,
    fun es es' hok hf hc => ?_, fun es es' hok hf hc => ?_⟩⟩
  · rw [encJN_eq hc, hT, ← arithPackageGen_d₀]
    exact (hK V).1 a a' b b' hf hc
  · rw [encJN_eq hc, hT, ← arithPackageGen_d₀]
    exact (hK V).2.1 a a' b b' hf hc
  · rw [encJN_eq hc, hT, ← arithPackageGen_d₀]
    exact (hK V).2.2.1 es es' hok hf hc
  · rw [encJN_eq hc, hT, ← arithPackageGen_d₀]
    exact (hK V).2.2.2 es es' hok hf hc

end Congr

end Cert

end TC0SubExp
