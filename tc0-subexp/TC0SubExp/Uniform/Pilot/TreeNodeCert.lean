import TC0SubExp.Uniform.Pilot.TreeNode
import TC0SubExp.Uniform.Pilot.ThresholdCert
import TC0SubExp.Uniform.Pilot.CopyCert

/-!
# Certificates of the generators of one node of the tree refutation (pilot U0, part P4)

For the generators of `TC0SubExp/Uniform/Pilot/TreeNode.lean`: the generator is
polynomial-time in every `PolyTimeListModel` if its data are. No field is added to the
interface. In particular `branchNode.gen_polyTime`: the generator of a node is polynomial-time
**relative to the certificates of the generators of its two children** (the hypotheses
`PolyTime π₁`, `PolyTime π₂`).

Derived closure properties (all in `PolyTimeListModel`):

* `PolyTime.decide_mem_formulas`: the test `A ∈ As` on formulas, from the test on lines
  (`PolyTime.decide_mem_derivation` of `CopyCert.lean`): `A ∈ As` iff the sequent `⟹ A` is
  among the sequents `⟹ B`, `B ∈ As`;
* `PolyTime.ofLit`, `PolyTime.ofClause`: the formula of a literal (a case distinction on the
  sign) and the list of the literal formulas of a clause;
* `PolyTime.listRecWrapAcc`: a recursion on a list that **changes an accumulator** by wrapping
  it, `f x (e :: r) π = f x r (pre x e r ++ π ++ post x e r)`. The value is the concatenation
  of the `pre` over the suffixes (longest last), the accumulator, and the `post` over the
  suffixes (longest first); no size hypothesis is needed.

Certificates: 6 by the standard tactic `gen_cert` (two of them with the two extra simp lemmas
for `if`), 1 by the recursion scheme (`cutList.gen`, with the unfolding of one cut), and the
rule with a list of premises is unfolded by `gen_cert` like the rules of fixed arity.
-/

namespace TC0SubExp

open Formula

namespace PolyTime

variable [PolyTimeListModel] {α β γ W : Type} [HasCode α] [HasCode β] [HasCode γ] [HasCode W]

/-- The test whether a formula is a member of a list of formulas (derived from the test on
lines). -/
@[fun_prop, blueprint "uni:poly-time-mem-formulas"
  (statement := /-- In a model with lists: if $x\mapsto A_x$ (a formula) and $x\mapsto L_x$ (a
    list of formulas) are polynomial-time, then so is the truth value of $A_x\in L_x$. -/)]
theorem decide_mem_formulas {A : α → Formula W} {As : α → List (Formula W)}
    [inst : ∀ x, Decidable (A x ∈ As x)] (hA : PolyTime A) (hAs : PolyTime As) :
    PolyTime (fun x => decide (A x ∈ As x)) := by
  classical
  have h : PolyTime (fun x => decide
      (([] ⟹ [A x]) ∈ ((As x).map fun B => ([] ⟹ [B] : Sequent W)))) := by fun_prop
  refine h.congr fun x => ?_
  rw [decide_eq_decide]
  simp

/-- The formula of a literal: a case distinction on the sign. -/
@[fun_prop] theorem ofLit {l : α → W × Bool} (hl : PolyTime l) :
    PolyTime (fun x => Formula.ofLit (l x)) := by
  have h : PolyTime (fun x =>
      bif (l x).2 then Formula.var (l x).1 else Formula.neg (Formula.var (l x).1)) := by fun_prop
  refine h.congr fun x => ?_
  rcases l x with ⟨v, _ | _⟩ <;> rfl

/-- The list of the literal formulas of a clause. -/
@[fun_prop] theorem ofClause {C : α → List (W × Bool)} (hC : PolyTime C) :
    PolyTime (fun x => Formula.ofClause (C x)) := by
  simp only [Formula.ofClause]
  fun_prop

/-- The chunk of a list recursion at a suffix of the list. -/
def chunkOf (F : α → β → List β → List γ) (x : α) : List β → List γ
  | [] => []
  | e :: r => F x e r

theorem chunkOf_polyTime {F : α → β → List β → List γ}
    (hF : PolyTime fun p : α × β × List β => F p.1 p.2.1 p.2.2) :
    PolyTime (fun p : α × List β => chunkOf F p.1 p.2) :=
  listCases (F := fun p : α × List β => chunkOf F p.1) (d := fun _ => [])
    (f := fun p e r => F p.1 e r) (fun _ => rfl) (fun _ _ _ => rfl) (by fun_prop)
    (by fun_prop) (comp (g := fun q : (α × List β) × β × List β => (q.1.1, q.2.1, q.2.2)) hF
      (by fun_prop))

/-- Recursion on a list that wraps an accumulator:
`f x (e :: r) π = f x r (pre x e r ++ π ++ post x e r)`. No size hypothesis is needed. -/
@[blueprint "uni:poly-time-list-rec-wrap-acc"
  (statement := /-- Let $f(x,l,\pi)$ be list-valued with $f(x,(),\pi)=\pi$ and
    $f(x,(e,r),\pi)=f(x,r,\ \mathrm{pre}(x,e,r)\,\pi\,\mathrm{post}(x,e,r))$ (concatenation),
    where $\mathrm{pre}$, $\mathrm{post}$, $l$ and the accumulator $a$ are polynomial-time.
    Then $x\mapsto f(x,l(x),a(x))$ is polynomial-time: it is the concatenation of the
    $\mathrm{pre}(x,e,r)$ over the nonempty suffixes $(e,r)$ of $l(x)$, the shortest first, of
    $a(x)$, and of the $\mathrm{post}(x,e,r)$ over the suffixes, the longest first. -/)]
theorem listRecWrapAcc {f : α → List β → List γ → List γ} {pre post : α → β → List β → List γ}
    {l : α → List β} {a : α → List γ} (h0 : ∀ x π, f x [] π = π)
    (hs : ∀ x e r π, f x (e :: r) π = f x r (pre x e r ++ π ++ post x e r))
    (hpre : PolyTime fun p : α × β × List β => pre p.1 p.2.1 p.2.2)
    (hpost : PolyTime fun p : α × β × List β => post p.1 p.2.1 p.2.2)
    (hl : PolyTime l) (ha : PolyTime a) : PolyTime (fun x => f x (l x) (a x)) := by
  have key : ∀ x r π, f x r π =
      r.tails.reverse.flatMap (chunkOf pre x) ++ π ++ r.tails.flatMap (chunkOf post x) := by
    intro x r
    induction r with
    | nil => intro π; simp [h0, chunkOf]
    | cons e r ih => intro π; simp [hs, ih, chunkOf, List.append_assoc]
  have hc₁ := chunkOf_polyTime hpre
  have hc₂ := chunkOf_polyTime hpost
  have h : PolyTime (fun x => (l x).tails.reverse.flatMap (chunkOf pre x) ++ a x ++
      (l x).tails.flatMap (chunkOf post x)) := by fun_prop
  exact h.congr fun x => (key x (l x) (a x)).symm

end PolyTime

namespace PTK

variable [PolyTimeListModel] {α ι W : Type} [HasCode α] [HasCode ι] [HasCode W]
  {A : α → Formula W} {As C H P Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : α → List (Formula W)}
  {π π₁ π₂ : α → Derivation W}

/-! ### Disjunction introduction and the local deduction of a petal -/

@[fun_prop] theorem orIntro.gen_polyTime (hA : PolyTime A) (hAs : PolyTime As) :
    PolyTime (fun x => orIntro.gen (A x) (As x)) := by
  gen_cert [orIntro.gen, orIntro.pack]

@[fun_prop] theorem orSubStep.gen_polyTime [DecidableEq W] (hA : PolyTime A) (hH : PolyTime H)
    (hP : PolyTime P) : PolyTime (fun x => orSubStep.gen (A x) (H x) (P x)) := by
  gen_cert [orSubStep.gen, orSubStep.pack, apply_dite Subtype.val, dite_eq_ite, Formula.or]

@[fun_prop] theorem orOfSubsetAppend.gen_polyTime [DecidableEq W] (hC : PolyTime C)
    (hH : PolyTime H) (hP : PolyTime P) :
    PolyTime (fun x => orOfSubsetAppend.gen (C x) (H x) (P x)) := by
  gen_cert [orOfSubsetAppend.gen, orOfSubsetAppend.pack, genRuleList, Formula.or]

/-! ### Cutting a list of antecedent formulas -/

omit [PolyTimeListModel] [HasCode W] in
/-- One step of the recursion of `cut_list`, unfolded to lines: the derivation that is passed
on is wrapped. -/
theorem cutOfSubset.gen_eq_wrap (B : Formula W) (Γ₀ Δ₀ L : List (Formula W))
    (ρ π : Derivation W) :
    cutOfSubset.gen B Γ₀ L Δ₀ Δ₀ L Δ₀ ρ π =
      (ρ ++ [L ⟹ B :: Δ₀]) ++ π ++ [B :: L ⟹ Δ₀, L ⟹ Δ₀] := by
  simp [cutOfSubset.gen, cutOfSubset.pack, cut.gen, cut.pack, weaken.gen, weaken.pack,
    genRule₂, Rule.conclusion]

/-- Certificate of the generator of `cut_list`: a recursion on the index list that changes the
derivation passed on. -/
@[fun_prop] theorem cutList.gen_polyTime {g : α → ι → Formula W} {σ : α → ι → Derivation W}
    {l : α → List ι} (hg : PolyTime fun p : α × ι => g p.1 p.2)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hl : PolyTime l) (hπ : PolyTime π) :
    PolyTime (fun x => cutList.gen (g x) (σ x) (Γ x) (Δ x) (l x) (π x)) := by
  refine PolyTime.listRecWrapAcc
    (f := fun x r ρ => cutList.gen (g x) (σ x) (Γ x) (Δ x) r ρ)
    (pre := fun x i r => σ x i ++ [(r.map (g x) ++ Γ x) ⟹ g x i :: Δ x])
    (post := fun x i r => [g x i :: (r.map (g x) ++ Γ x) ⟹ Δ x, (r.map (g x) ++ Γ x) ⟹ Δ x])
    (fun _ _ => rfl) (fun x i r ρ => ?_) ?_ ?_ hl hπ
  · rw [cutList.gen_cons, cutOfSubset.gen_eq_wrap]
  · fun_prop
  · fun_prop

@[fun_prop] theorem cutListUniform.gen_polyTime {g : α → ι → Formula W}
    {σ : α → ι → Derivation W} {l : α → List ι} (hg : PolyTime fun p : α × ι => g p.1 p.2)
    (hσ : PolyTime fun p : α × ι => σ p.1 p.2) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ)
    (hl : PolyTime l) (hπ : PolyTime π) :
    PolyTime (fun x => cutListUniform.gen (g x) (σ x) (Γ x) (Δ x) (l x) (π x)) := by
  gen_cert [cutListUniform.gen, cutListUniform.pack]

/-! ### Local branching and one node of the tree -/

@[fun_prop] theorem branchPetal.gen_polyTime [DecidableEq W] (hC : PolyTime C)
    (hH : PolyTime H) (hP : PolyTime P) (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) :
    PolyTime (fun x => branchPetal.gen (C x) (H x) (P x) (Γ x) (Δ x)) := by
  gen_cert [branchPetal.gen, branchPetal.pack, Formula.or]

@[fun_prop] theorem branchNoUnits.gen_polyTime [DecidableEq W]
    {PCs : α → List (List (Formula W) × List (Formula W))} (hH : PolyTime H) (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) (hPCs : PolyTime PCs) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => branchNoUnits.gen (H x) (Γ x) (Δ x) (Γ₁ x) (Δ₁ x) (Γ₂ x) (Δ₂ x) (PCs x)
      (π₁ x) (π₂ x)) := by
  gen_cert [branchNoUnits.gen, branchNoUnits.pack, Formula.or]

/-- Certificate of the generator of one node of the tree refutation, relative to the
certificates of the generators of the two children. -/
@[fun_prop, blueprint "uni:branch-node-poly-time"
  (statement := /-- In a model of polynomial-time computation with lists: if the heart, the
    list of the pairs (petal, clause), the three contexts and the lists of lines
    $\pi_1,\pi_2$ of the two children are polynomial-time functions of the input, then so is the
    value of the generator of the node. -/)]
theorem branchNode.gen_polyTime [DecidableEq W] {H : α → List (W × Bool)}
    {PCs : α → List (List (W × Bool) × List (W × Bool))} (hH : PolyTime H)
    (hPCs : PolyTime PCs) (hΓ : PolyTime Γ) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) :
    PolyTime (fun x => branchNode.gen (H x) (PCs x) (Γ x) (Γ₁ x) (Γ₂ x) (π₁ x) (π₂ x)) := by
  gen_cert [branchNode.gen, branchNode.pack]

end PTK

end TC0SubExp
