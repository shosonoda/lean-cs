import TC0SubExp.Uniform.Top.Accept
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Pilot.CopyCert
import TC0SubExp.Uniform.Pilot.CopyUniformCert
import TC0SubExp.Uniform.Arith.CoverCert
import TC0SubExp.Uniform.Pilot.BridgeModPrims

/-!
# The certificate of the verifier (stage U4, part V)

`Verifier.accept_polyTime`: the verifier `Verifier.accept` of `Top/Accept.lean` is
polynomial-time in every model of polynomial-time computation for formulas
(`PolyTimeFormulaModel`) that has the depth of formulas (`PolyTimeDepthPrims`). Both classes have
their instance on the machine (`Bridge.formulaModel`, `Bridge.depthPrims`;
`Pilot/AssumptionsCheck.lean`), so no new assumption is introduced.

The nested search over the earlier lines is a composition of closure properties: the lines are
scanned through the suffixes of the reversed list (`List.tails`, `List.all`), and in each suffix
`S :: prev` the tests of the line search `prev` with `List.any` (structural rule, cut) or test
membership in `prev` (`PTK.Derivation.upTo`, through `PolyTime.decide_mem_derivation`). The
candidates of the logical rules are case distinctions on lists, formulas and numbers
(`PolyTime.listCases`, `PolyTime.formulaCases`, `PolyTime.natCases`).
-/

namespace TC0SubExp

open Formula PTK

namespace Verifier

/-! ### Two list facts in the form of the certificates -/

/-- `List.any` through `List.all`. -/
@[blueprint "uni:list-any-eq-not-all"
  (statement := /-- A list has an element satisfying $p$ iff not all its elements satisfy $\neg
    p$. -/)]
theorem any_eq_not_all {β : Type*} (l : List β) (p : β → Bool) :
    l.any p = !(l.all fun y => !p y) := by
  induction l with
  | nil => rfl
  | cons y l ih => cases hy : p y <;> simp [hy, ih]

/-- The test of a suffix of the reversed list of lines: its head after its rest. -/
@[blueprint "uni:verifier-tail-ok"
  (statement := /-- The test of a suffix $S::L$ of the reversed list of lines:
    $\mathrm{lineOk}(H,L,S)$ (true for the empty suffix). -/)]
def tailOk {V : Type*} [DecidableEq V] (hyps : List (Sequent V)) : List (Sequent V) → Bool
  | [] => true
  | S :: prev => lineOk hyps prev S

/-- The checker as a test of every suffix. -/
@[blueprint "uni:verifier-check-rev-eq-all-tails"
  (statement := /-- $\mathrm{checkRev}(H,l)$ is the conjunction of the tests of all suffixes of
    $l$. -/)]
theorem checkRev_eq_all_tails {V : Type*} [DecidableEq V] (hyps : List (Sequent V))
    (l : List (Sequent V)) : checkRev hyps l = l.tails.all (tailOk hyps) := by
  induction l with
  | nil => rfl
  | cons S l ih => simp [checkRev, tailOk, ih]

section Cert

variable [PolyTimeFormulaModel] {α β W : Type} [HasCode α] [HasCode β] [HasCode W]

/-! ### Boolean tests over lists -/

/-- `List.all` with a test that may depend on the input. -/
@[fun_prop, blueprint "uni:poly-time-all"
  (statement := /-- In a model for formulas: if the test $(x,y)\mapsto p_x(y)$ and the list
    $x\mapsto l_x$ are polynomial-time, so is the truth value of $\forall y\in l_x,\ p_x(y)$. -/)]
theorem all_polyTime {p : α → β → Bool} {l : α → List β}
    (hp : PolyTime fun q : α × β => p q.1 q.2) (hl : PolyTime l) :
    PolyTime fun x => (l x).all (p x) :=
  PTK.CoverCert.all_polyTime hp hl

/-- `List.any` with a test that may depend on the input. -/
@[fun_prop, blueprint "uni:poly-time-any"
  (statement := /-- In a model for formulas: if the test $(x,y)\mapsto p_x(y)$ and the list
    $x\mapsto l_x$ are polynomial-time, so is the truth value of $\exists y\in l_x,\ p_x(y)$. -/)]
theorem any_polyTime {p : α → β → Bool} {l : α → List β}
    (hp : PolyTime fun q : α × β => p q.1 q.2) (hl : PolyTime l) :
    PolyTime fun x => (l x).any (p x) := by
  have h : PolyTime fun x => !((l x).all fun y => !p x y) := by fun_prop
  exact h.congr fun x => (any_eq_not_all _ _).symm

variable [DecidableEq W]

/-- Membership of a formula in a list of formulas (as membership of a sequent). -/
@[fun_prop, blueprint "uni:poly-time-mem-formula"
  (statement := /-- In a model for formulas: membership of a formula in a list of formulas is
    polynomial-time. -/)]
theorem decide_memFormula_polyTime {A : α → Formula W} {Γ : α → List (Formula W)}
    (hA : PolyTime A) (hΓ : PolyTime Γ) : PolyTime fun x => decide (A x ∈ Γ x) := by
  have h : PolyTime fun x =>
      decide ((([] : List (Formula W)) ⟹ [A x]) ∈ (Γ x).map fun B => [] ⟹ [B]) := by
    fun_prop
  refine h.congr fun x => ?_
  simp

/-- `a ≤ b` on numbers in unary. -/
@[fun_prop, blueprint "uni:poly-time-nat-le"
  (statement := /-- In a model for formulas: the comparison $a\le b$ of numbers in unary is
    polynomial-time. -/)]
theorem decide_le_polyTime {a b : α → ℕ} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => decide (a x ≤ b x) := by
  have h : PolyTime fun x => !decide (b x < a x) := by fun_prop
  exact h.congr fun x => by rw [← decide_not]; simp only [Nat.not_lt]

/-! ### The candidates -/

omit [DecidableEq W] in
/-- Certificate of the candidate of the left threshold rule. -/
@[blueprint "uni:verifier-thrl-cands-poly-time"
  (statement := /-- The candidate of the left threshold rule is polynomial-time in its
    arguments. -/)]
theorem thrLCands_polyTime {As Γ Δ : α → List (Formula W)} {j : α → ℕ}
    (hAs : PolyTime As) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hj : PolyTime j) :
    PolyTime fun x => thrLCands (As x) (Γ x) (Δ x) (j x) := by
  refine PolyTime.natCases (F := fun x k => thrLCands (As x) (Γ x) (Δ x) k)
    (b := fun _ => []) (g := fun x k => thrLCands' k (Γ x) (Δ x) (As x))
    (fun _ => rfl) (fun _ _ => rfl) (PolyTime.const _) ?_ hj
  refine PolyTime.listCases (F := fun p l => thrLCands' p.2 (Γ p.1) (Δ p.1) l)
    (d := fun _ => []) (f := fun (p : α × ℕ) q r =>
      [(thr (p.2 + 1) (q :: r) :: Γ p.1 ⟹ Δ p.1, [thr (p.2 + 1) r :: Γ p.1 ⟹ Δ p.1,
        q :: thr p.2 r :: Γ p.1 ⟹ Δ p.1])]) (fun _ => rfl) (fun _ _ _ => rfl)
    (by fun_prop) (PolyTime.const _) ?_
  fun_prop

omit [DecidableEq W] in
/-- Certificate of the candidate of the right threshold rule. -/
@[blueprint "uni:verifier-thrr-cands-poly-time"
  (statement := /-- The candidate of the right threshold rule is polynomial-time in its
    arguments. -/)]
theorem thrRCands_polyTime {As Γ Δ : α → List (Formula W)} {j : α → ℕ}
    (hAs : PolyTime As) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hj : PolyTime j) :
    PolyTime fun x => thrRCands (As x) (Γ x) (Δ x) (j x) := by
  refine PolyTime.natCases (F := fun x k => thrRCands (As x) (Γ x) (Δ x) k)
    (b := fun _ => []) (g := fun x k => thrRCands' k (Γ x) (Δ x) (As x))
    (fun _ => rfl) (fun _ _ => rfl) (PolyTime.const _) ?_ hj
  refine PolyTime.listCases (F := fun p l => thrRCands' p.2 (Γ p.1) (Δ p.1) l)
    (d := fun _ => []) (f := fun (p : α × ℕ) q r =>
      [(Γ p.1 ⟹ thr (p.2 + 1) (q :: r) :: Δ p.1, [Γ p.1 ⟹ q :: thr (p.2 + 1) r :: Δ p.1,
        Γ p.1 ⟹ thr p.2 r :: Δ p.1])]) (fun _ => rfl) (fun _ _ _ => rfl)
    (by fun_prop) (PolyTime.const _) ?_
  fun_prop

omit [DecidableEq W] in
/-- Certificate of the candidates of the left rules. -/
@[blueprint "uni:verifier-left-cands-at-poly-time"
  (statement := /-- The candidates of the left rules at a principal formula are polynomial-time
    in their arguments. -/)]
theorem leftCandsAt_polyTime {Γ Δ : α → List (Formula W)} {A : α → Formula W}
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hA : PolyTime A) :
    PolyTime fun x => leftCandsAt (Γ x) (Δ x) (A x) := by
  refine PolyTime.formulaCases (F := fun x B => leftCandsAt (Γ x) (Δ x) B)
    (fv := fun _ _ => []) (fn := fun x B => [(neg B :: Γ x ⟹ Δ x, [Γ x ⟹ B :: Δ x])])
    (ft := fun x j As => [(thr As.length As :: Γ x ⟹ Δ x, [As ++ Γ x ⟹ Δ x]),
      (thr 1 As :: Γ x ⟹ Δ x, As.map fun B => B :: Γ x ⟹ Δ x)] ++ thrLCands As (Γ x) (Δ x) j)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hA (PolyTime.const _) ?_ ?_
  · fun_prop
  · have := thrLCands_polyTime (α := α × ℕ × List (Formula W)) (As := fun p => p.2.2)
      (Γ := fun p => Γ p.1) (Δ := fun p => Δ p.1) (j := fun p => p.2.1)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    fun_prop

omit [DecidableEq W] in
/-- Certificate of the candidates of the right rules. -/
@[blueprint "uni:verifier-right-cands-at-poly-time"
  (statement := /-- The candidates of the right rules at a principal formula are
    polynomial-time in their arguments. -/)]
theorem rightCandsAt_polyTime {Γ Δ : α → List (Formula W)} {A : α → Formula W}
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hA : PolyTime A) :
    PolyTime fun x => rightCandsAt (Γ x) (Δ x) (A x) := by
  refine PolyTime.formulaCases (F := fun x B => rightCandsAt (Γ x) (Δ x) B)
    (fv := fun _ _ => []) (fn := fun x B => [(Γ x ⟹ neg B :: Δ x, [B :: Γ x ⟹ Δ x])])
    (ft := fun x j As => [(Γ x ⟹ thr As.length As :: Δ x, As.map fun B => Γ x ⟹ B :: Δ x),
      (Γ x ⟹ thr 1 As :: Δ x, [Γ x ⟹ As ++ Δ x])] ++ thrRCands As (Γ x) (Δ x) j)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) hA (PolyTime.const _) ?_ ?_
  · fun_prop
  · have := thrRCands_polyTime (α := α × ℕ × List (Formula W)) (As := fun p => p.2.2)
      (Γ := fun p => Γ p.1) (Δ := fun p => Δ p.1) (j := fun p => p.2.1)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    fun_prop

omit [DecidableEq W] in
/-- **Certificate of the candidates** of the logical rules at a sequent. -/
@[fun_prop, blueprint "uni:verifier-cands-poly-time"
  (statement := /-- In a model for formulas, the candidates at a sequent are polynomial-time in
    the sequent. -/)]
theorem cands_polyTime {S : α → Sequent W} (hS : PolyTime S) :
    PolyTime fun x => cands (S x) := by
  have hl : PolyTime fun x => leftCands (S x).succ (S x).ante :=
    PolyTime.listCases (F := fun x l => leftCands (S x).succ l) (d := fun _ => [])
      (f := fun x A Γ => leftCandsAt Γ (S x).succ A) (fun _ => rfl) (fun _ _ _ => rfl)
      (by fun_prop) (PolyTime.const _)
      (leftCandsAt_polyTime (by fun_prop) (by fun_prop) (by fun_prop))
  have hr : PolyTime fun x => rightCands (S x).ante (S x).succ :=
    PolyTime.listCases (F := fun x l => rightCands (S x).ante l) (d := fun _ => [])
      (f := fun x A Δ => rightCandsAt (S x).ante Δ A) (fun _ => rfl) (fun _ _ _ => rfl)
      (by fun_prop) (PolyTime.const _)
      (rightCandsAt_polyTime (by fun_prop) (by fun_prop) (by fun_prop))
  exact PolyTime.append hl hr

/-! ### The test of one line -/

variable {prev hyps : α → List (Sequent W)} {S : α → Sequent W}

/-- **Certificate of the structural test** (`PTK.structOk` of `Pilot/Checker.lean`). -/
@[fun_prop, blueprint "uni:verifier-struct-ok-poly-time"
  (statement := /-- In a model for formulas, the test of the structural rule (some sequent of
    $L$ has its antecedent and succedent contained in those of $S$) is polynomial-time in $L$
    and $S$. -/)]
theorem structOk_polyTime (hprev : PolyTime prev) (hS : PolyTime S) :
    PolyTime fun x => PTK.structOk (prev x) (S x) := by
  unfold PTK.structOk
  fun_prop

/-- Certificate of the cut test. -/
@[fun_prop, blueprint "uni:verifier-cut-ok-poly-time"
  (statement := /-- In a model for formulas, the test of the cut rule is polynomial-time in $L$
    and $S$. -/)]
theorem cutOk_polyTime (hprev : PolyTime prev) (hS : PolyTime S) :
    PolyTime fun x => cutOk (prev x) (S x) := by
  unfold cutOk
  refine any_polyTime ?_ hprev
  refine PolyTime.listCases
    (F := fun (q : α × Sequent W) l => cutWith (prev q.1) (S q.1) q.2 l)
    (d := fun _ => false) (f := fun (q : α × Sequent W) A _ =>
      decide (q.2 = ((S q.1).ante ⟹ A :: (S q.1).succ)) &&
        decide ((A :: (S q.1).ante ⟹ (S q.1).succ) ∈ prev q.1))
    (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop) (PolyTime.const _) ?_
  fun_prop

/-- Certificate of the test of a candidate. -/
@[fun_prop, blueprint "uni:verifier-cand-ok-poly-time"
  (statement := /-- In a model for formulas, the test of a candidate is polynomial-time. -/)]
theorem candOk_polyTime {c : α → Cand W} (hprev : PolyTime prev) (hS : PolyTime S)
    (hc : PolyTime c) : PolyTime fun x => candOk (prev x) (S x) (c x) := by
  unfold candOk
  fun_prop

/-- **Certificate of the test of one line.** -/
@[fun_prop, blueprint "uni:verifier-line-ok-poly-time"
  (statement := /-- In a model for formulas, $\mathrm{lineOk}(H,L,S)$ is polynomial-time in
    $H$, $L$ and $S$. -/)]
theorem lineOk_polyTime (hhyps : PolyTime hyps) (hprev : PolyTime prev)
    (hS : PolyTime S) : PolyTime fun x => lineOk (hyps x) (prev x) (S x) := by
  have hi : PolyTime fun x => (S x).isInitial :=
    PolyTime.comp Sequent.isInitial_polyTime hS
  unfold lineOk
  fun_prop

/-- **Certificate of the checker.** -/
@[fun_prop, blueprint "uni:verifier-check-poly-time"
  (statement := /-- In a model for formulas, $\mathrm{check}(H,\pi)$ is polynomial-time in $H$
    and $\pi$. -/)]
theorem check_polyTime {π : α → Derivation W} (hhyps : PolyTime hyps)
    (hπ : PolyTime π) : PolyTime fun x => check (hyps x) (π x) := by
  have h : PolyTime fun x => (π x).reverse.tails.all (tailOk (hyps x)) := by
    refine all_polyTime ?_ (by fun_prop)
    exact PolyTime.listCases
      (F := fun (q : α × List (Sequent W)) l => tailOk (hyps q.1) l)
      (d := fun _ => true) (f := fun (q : α × List (Sequent W)) S prev => lineOk (hyps q.1) prev S)
      (fun _ => rfl) (fun _ _ _ => rfl)
      (by fun_prop) (PolyTime.const _) (by fun_prop)
  exact h.congr fun x => (checkRev_eq_all_tails _ _).symm

/-- The test of the last line. -/
@[fun_prop, blueprint "uni:verifier-last-empty-poly-time"
  (statement := /-- In a model for formulas, the test of the last line is polynomial-time. -/)]
theorem lastEmpty_polyTime {π : α → Derivation W} (hπ : PolyTime π) :
    PolyTime fun x => lastEmpty (π x) := by
  unfold lastEmpty
  exact PolyTime.listCases (F := fun _ l => lastEmptyRev l) (d := fun _ => false)
    (f := fun _ S _ => decide (S = Sequent.empty)) (fun _ => rfl) (fun _ _ _ => rfl)
    (by fun_prop) (PolyTime.const _) (by fun_prop)

omit [DecidableEq W] in
/-- The test of the depth. -/
@[fun_prop, blueprint "uni:verifier-depth-ok-poly-time"
  (statement := /-- In a model for formulas with the depth of formulas, the test of the depth
    is polynomial-time in the bound (in unary) and the lines. -/)]
theorem depthOk_polyTime [PolyTimeDepthPrims] {D : α → ℕ} {π : α → Derivation W}
    (hD : PolyTime D) (hπ : PolyTime π) : PolyTime fun x => depthOk (D x) (π x) := by
  have hd : PolyTime fun C : Formula W => C.depth := PolyTimeDepthPrims.depth
  unfold depthOk
  fun_prop

end Cert

section CertNat

variable [PolyTimeFormulaModel] {α : Type} [HasCode α]

/-- The test of the range of the variables. -/
@[fun_prop, blueprint "uni:verifier-range-ok-poly-time"
  (statement := /-- In a model for formulas, the test of the range of the variables is
    polynomial-time in $n$ (in unary) and the lines. -/)]
theorem rangeOk_polyTime {n : α → ℕ} {π : α → Derivation ℕ} (hn : PolyTime n)
    (hπ : PolyTime π) : PolyTime fun x => rangeOk (n x) (π x) := by
  have hc : PolyTime fun p : (α × Sequent ℕ) × ℕ => clampVar (n p.1.1) p.2 := by
    unfold clampVar
    fun_prop
  unfold rangeOk
  fun_prop

/-- The clause sequents of a CNF with numbers as variables. -/
@[fun_prop, blueprint "uni:raw-cnf-clause-sequents-poly-time"
  (statement := /-- In a model for formulas, the clause sequents of a CNF with numbers as
    variables are polynomial-time in the CNF. -/)]
theorem clauseSequents_polyTime {G : α → RawCNF} (hG : PolyTime G) :
    PolyTime fun x => (G x).clauseSequents := by
  have h : PolyTime fun x => (G x).map fun C => ([] : List (Formula ℕ)) ⟹
      C.map fun l => ofLit (l.1, l.2) := by fun_prop
  exact h.congr fun x => by simp [RawCNF.clauseSequents, ofClause]

/-- **The certificate of the verifier**: in every model for formulas with the depth of formulas
(both have their instance on the machine), the verifier is polynomial-time in its four
arguments (numbers in unary). -/
@[blueprint "uni:verifier-accept-poly-time"
  (statement := /-- In every model of polynomial-time computation for formulas that has the
    depth of formulas: if $x\mapsto D_x$, $x\mapsto n_x$ (numbers in unary), $x\mapsto G_x$ (a
    CNF with numbers as variables) and $x\mapsto\pi_x$ (a list of sequents over $\mathbb N$) are
    polynomial-time, then so is $x\mapsto\mathrm{accept}(D_x,n_x,G_x,\pi_x)$. -/)]
theorem accept_polyTime [PolyTimeDepthPrims] {D n : α → ℕ} {G : α → RawCNF}
    {π : α → Derivation ℕ} (hD : PolyTime D) (hn : PolyTime n) (hG : PolyTime G)
    (hπ : PolyTime π) : PolyTime fun x => accept (D x) (n x) (G x) (π x) := by
  unfold accept
  fun_prop

end CertNat

end Verifier

end TC0SubExp
