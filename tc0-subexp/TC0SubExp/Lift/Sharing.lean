import TC0SubExp.Lift.Expansion

/-!
# The tuple functions as contractions with the sharing pattern of the squaring tree

The recursion `eq:parent` defines `tupleFn B Bs lam`. Here it is identified with the
non-recursive description of the paper: a product of `T = 2 ^ k` copies of the leaf functions,
in which an assignment chosen at a node of the squaring tree is shared by all leaves below it
and is summed once.

* `contraction_joinRead`: joining two tuple networks under a common root block `S`:
  the root assignment is summed once and the two branches are independent conditional on it;
* `tupleFn_eq_contraction`: `G_{Bs, λ}(ξ) = ∑_{y : TreeVar Bs → Bool} ∏_{p : Leaf k}
  B_{λ p}(x^{(p)}(ξ, y))`, where the leaf `p` reads `x` from the summed variable
  `treeRead Bs p x`, or from `ξ` if `x` lies in no block;
* `hasOrigin_treeRead`: a summed variable is read only as its original variable ("copies share
  endpoint variables only with copies of the same original endpoint");
* `card_treeVar`: the number of summed variables is `liftExp Bs = ∑_j 2^j |D_j|`, the
  exponent of the value bound; `card_treeVar_orig`, `card_treeVar_orig_le`: the number of
  summed copies of one original variable.

This is the form in which `lem:tuple` for `T > 1` has to recognise `G_{i,λ}`.
-/

namespace TC0SubExp

namespace Lift

open Finset

universe u

/-! ## Contractions -/

section General

variable {X : Type u}

@[blueprint "aux:lift-copy-assign-some"
  (statement := /-- A copy reads $x$ as $y(v)$ if $\rho(x)=v$. -/)]
theorem copyAssign_apply_some {V : Type*} {ρ : X → Option V} {x : X} {v : V}
    (h : ρ x = some v) (ξ : X → Bool) (y : V → Bool) : copyAssign ρ ξ y x = y v := by
  simp [copyAssign, h]

@[blueprint "aux:lift-copy-assign-none"
  (statement := /-- A copy reads $x$ as $\xi(x)$ if $\rho(x)=\ast$. -/)]
theorem copyAssign_apply_none {V : Type*} {ρ : X → Option V} {x : X} (h : ρ x = none)
    (ξ : X → Bool) (y : V → Bool) : copyAssign ρ ξ y x = ξ x := by
  simp [copyAssign, h]

@[blueprint "aux:lift-sum-sum-arrow"
  (statement := /-- A sum over the functions on a disjoint union is an iterated sum:
    $\sum_{y\in\Gamma^{\alpha\sqcup\beta}}f(y)=\sum_{a\in\Gamma^\alpha}\sum_{b\in\Gamma^\beta}
      f(a\sqcup b)$. -/)]
theorem sum_sumArrow {α β γ M : Type*} [AddCommMonoid M] [Fintype (α ⊕ β → γ)]
    [Fintype (α → γ)] [Fintype (β → γ)] (f : (α ⊕ β → γ) → M) :
    ∑ y : α ⊕ β → γ, f y = ∑ a : α → γ, ∑ b : β → γ, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type' (fun a b => f (Sum.elim a b))]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β γ) _ _ fun y => ?_
  congr 1
  funext z
  cases z <;> rfl

variable [DecidableEq X] {JL JR VL VR : Type*}

@[blueprint "aux:lift-join-read-left-some"
  (statement := /-- In a join, a left copy keeps the summed variables of its own pattern. -/)]
theorem joinRead_inl_some (S : Finset X) (ρL : JL → X → Option VL) (ρR : JR → X → Option VR)
    {j : JL} {x : X} {v : VL} (h : ρL j x = some v) :
    joinRead S ρL ρR (Sum.inl j) x = some (Sum.inr (Sum.inl v)) := by
  simp [joinRead, h]

@[blueprint "aux:lift-join-read-left-root"
  (statement := /-- In a join, a left copy reads a variable $x\in S$ that its own pattern
    retains from the root variable $x$. -/)]
theorem joinRead_inl_none_mem (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) {j : JL} {x : X} (h : ρL j x = none) (hx : x ∈ S) :
    joinRead S ρL ρR (Sum.inl j) x = some (Sum.inl ⟨x, hx⟩) := by
  simp [joinRead, h, hx]

@[blueprint "aux:lift-join-read-left-retained"
  (statement := /-- In a join, a left copy retains a variable $x\notin S$ that its own pattern
    retains. -/)]
theorem joinRead_inl_none_not_mem (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) {j : JL} {x : X} (h : ρL j x = none) (hx : x ∉ S) :
    joinRead S ρL ρR (Sum.inl j) x = none := by
  simp [joinRead, h, hx]

@[blueprint "aux:lift-join-read-right-some"
  (statement := /-- In a join, a right copy keeps the summed variables of its own pattern. -/)]
theorem joinRead_inr_some (S : Finset X) (ρL : JL → X → Option VL) (ρR : JR → X → Option VR)
    {j : JR} {x : X} {v : VR} (h : ρR j x = some v) :
    joinRead S ρL ρR (Sum.inr j) x = some (Sum.inr (Sum.inr v)) := by
  simp [joinRead, h]

@[blueprint "aux:lift-join-read-right-root"
  (statement := /-- In a join, a right copy reads a variable $x\in S$ that its own pattern
    retains from the root variable $x$ (shared with the left copies). -/)]
theorem joinRead_inr_none_mem (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) {j : JR} {x : X} (h : ρR j x = none) (hx : x ∈ S) :
    joinRead S ρL ρR (Sum.inr j) x = some (Sum.inl ⟨x, hx⟩) := by
  simp [joinRead, h, hx]

@[blueprint "aux:lift-join-read-right-retained"
  (statement := /-- In a join, a right copy retains a variable $x\notin S$ that its own
    pattern retains. -/)]
theorem joinRead_inr_none_not_mem (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) {j : JR} {x : X} (h : ρR j x = none) (hx : x ∉ S) :
    joinRead S ρL ρR (Sum.inr j) x = none := by
  simp [joinRead, h, hx]

@[blueprint "aux:lift-copy-assign-join-left"
  (statement := /-- In a join under the root block $S$, a copy of the left pattern sees the
    assignment it saw before, with the retained assignment $\xi$ replaced by $(\xi,a)$, $a$
    the assignment of the root variables. -/)]
theorem copyAssign_joinRead_inl (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) (j : JL) (ξ : X → Bool) (a : S → Bool) (yL : VL → Bool)
    (yR : VR → Bool) :
    copyAssign (joinRead S ρL ρR (Sum.inl j)) ξ (Sum.elim a (Sum.elim yL yR))
      = copyAssign (ρL j) (extendBy S ξ a) yL := by
  funext x
  rcases h : ρL j x with _ | v
  · rw [copyAssign_apply_none h]
    by_cases hx : x ∈ S
    · rw [copyAssign_apply_some (joinRead_inl_none_mem S ρL ρR h hx),
        extendBy_apply_mem S ξ a hx]
      rfl
    · rw [copyAssign_apply_none (joinRead_inl_none_not_mem S ρL ρR h hx),
        extendBy_apply_not_mem S ξ a hx]
  · rw [copyAssign_apply_some h, copyAssign_apply_some (joinRead_inl_some S ρL ρR h)]
    rfl

@[blueprint "aux:lift-copy-assign-join-right"
  (statement := /-- The same for a copy of the right pattern. -/)]
theorem copyAssign_joinRead_inr (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) (j : JR) (ξ : X → Bool) (a : S → Bool) (yL : VL → Bool)
    (yR : VR → Bool) :
    copyAssign (joinRead S ρL ρR (Sum.inr j)) ξ (Sum.elim a (Sum.elim yL yR))
      = copyAssign (ρR j) (extendBy S ξ a) yR := by
  funext x
  rcases h : ρR j x with _ | v
  · rw [copyAssign_apply_none h]
    by_cases hx : x ∈ S
    · rw [copyAssign_apply_some (joinRead_inr_none_mem S ρL ρR h hx),
        extendBy_apply_mem S ξ a hx]
      rfl
    · rw [copyAssign_apply_none (joinRead_inr_none_not_mem S ρL ρR h hx),
        extendBy_apply_not_mem S ξ a hx]
  · rw [copyAssign_apply_some h, copyAssign_apply_some (joinRead_inr_some S ρL ρR h)]
    rfl

@[blueprint "aux:lift-contraction-join"
  (statement := /-- \textbf{Joining two tuple networks under a common root.} For sharing
    patterns $\rho^L,\rho^R$, a root block $S$ and functions $F_j$ on the copies
    $j\in J_L\sqcup J_R$:
    $$\mathrm{Con}_{\rho^L\vee_S\rho^R}(F)(\xi)=\sum_{a\in\{0,1\}^S}
      \mathrm{Con}_{\rho^L}(F|_{J_L})(\xi,a)\cdot\mathrm{Con}_{\rho^R}(F|_{J_R})(\xi,a).$$
    The root assignment is summed once and the two branches are independent conditional on
    it (the semantic content of \texttt{eq:parent}). -/)]
theorem contraction_joinRead [Fintype JL] [Fintype JR] [Fintype VL] [Fintype VR]
    [DecidableEq VL] [DecidableEq VR] (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) (F : JL ⊕ JR → (X → Bool) → ℤ) (ξ : X → Bool) :
    contraction (joinRead S ρL ρR) F ξ
      = ∑ a : S → Bool, contraction ρL (fun j => F (Sum.inl j)) (extendBy S ξ a) *
          contraction ρR (fun j => F (Sum.inr j)) (extendBy S ξ a) := by
  unfold contraction
  /-- Step 1: split the sum over the assignments of $S\sqcup V_L\sqcup V_R$. -/
  rw [sum_sumArrow]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_sumArrow, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun yL _ => Finset.sum_congr rfl fun yR _ => ?_
  /-- Step 2: split the product over the copies; a left copy does not read $V_R$ and a right
  copy does not read $V_L$. -/
  rw [Fintype.prod_sum_type]
  simp only [copyAssign_joinRead_inl, copyAssign_joinRead_inr]

@[blueprint "aux:lift-has-origin-join"
  (statement := /-- A join of two patterns with common origins has common origins: the origin
    of a root variable $x\in S$ is $x$. -/)]
theorem hasOrigin_joinRead {ρL : JL → X → Option VL} {ρR : JR → X → Option VR}
    {oL : VL → X} {oR : VR → X} (hL : HasOrigin ρL oL) (hR : HasOrigin ρR oR)
    (S : Finset X) :
    HasOrigin (joinRead S ρL ρR)
      (Sum.elim (fun x : {v // v ∈ S} => x.1) (Sum.elim oL oR)) := by
  rintro (j | j) x v h
  · rcases h' : ρL j x with _ | w
    · by_cases hx : x ∈ S
      · rw [joinRead_inl_none_mem S ρL ρR h' hx] at h
        cases h
        rfl
      · rw [joinRead_inl_none_not_mem S ρL ρR h' hx] at h
        cases h
    · rw [joinRead_inl_some S ρL ρR h'] at h
      cases h
      exact hL j x w h'
  · rcases h' : ρR j x with _ | w
    · by_cases hx : x ∈ S
      · rw [joinRead_inr_none_mem S ρL ρR h' hx] at h
        cases h
        rfl
      · rw [joinRead_inr_none_not_mem S ρL ρR h' hx] at h
        cases h
    · rw [joinRead_inr_some S ρL ρR h'] at h
      cases h
      exact hR j x w h'

omit [DecidableEq X] in
@[blueprint "aux:lift-has-origin-injective"
  (statement := /-- In a pattern with common origins, the summed variables read by one copy
    belong to distinct original variables: $\rho_j(x)=\rho_j(x')\ne\ast$ implies $x=x'$. -/)]
theorem HasOrigin.eq_of_read_eq {J V : Type*} {ρ : J → X → Option V} {orig : V → X}
    (h : HasOrigin ρ orig) {j : J} {x x' : X} {v : V} (hx : ρ j x = some v)
    (hx' : ρ j x' = some v) : x = x' :=
  (h j x v hx).symm.trans (h j x' v hx')

end General

/-! ## The squaring tree -/

section Tree

variable {X : Type u} [DecidableEq X] {Λ : Type*}

@[blueprint "aux:lift-tree-read-cons"
  (statement := /-- The pattern of the squaring tree over $S,D_2,\dots,D_k$ is the join under
    the root block $S$ of two copies of the pattern over $D_2,\dots,D_k$. -/)]
theorem treeRead_cons (S : Finset X) (Bs : List (Finset X)) :
    treeRead (S :: Bs) = joinRead S (treeRead Bs) (treeRead Bs) := rfl

omit [DecidableEq X] in
@[blueprint "aux:lift-tree-orig-cons"
  (statement := /-- The origin map of the squaring tree over $S,D_2,\dots,D_k$: the identity
    on the root variables and the origin maps of the two subtrees. -/)]
theorem treeOrig_cons (S : Finset X) (Bs : List (Finset X)) :
    treeOrig (S :: Bs)
      = Sum.elim (fun x : {v // v ∈ S} => x.1) (Sum.elim (treeOrig Bs) (treeOrig Bs)) := by
  funext v
  rcases v with x | v | v <;> rfl

@[blueprint "aux:lift-tuple-contraction"
  (statement := /-- \textbf{The tuple functions are contractions of tuple networks.} For
    blocks $D_1,\dots,D_k$, a tuple $\boldsymbol\lambda\in\Lambda^{2^k}$ and every $\xi$:
    $$G_{[D_1,\dots,D_k],\boldsymbol\lambda}(\xi)=\sum_{y\in\{0,1\}^{V}}\
      \prod_{p\ \mathrm{leaf}}B_{\lambda_p}\big(x^{(p)}(\xi,y)\big),$$
    where $V$ is the set of the summed variables $(\nu,x)$ of the squaring tree and the copy
    of the leaf $p$ reads $x$ from $(\nu,x)$, $\nu$ the ancestor of $p$ at the depth of the
    last block containing $x$, or from $\xi$ if $x$ lies in no block: a product of $T=2^k$
    copies of the leaf functions in which an assignment chosen at a node is shared by all
    leaves below it and summed once. (Tested: T3.1.) -/)]
theorem tupleFn_eq_contraction (B : Λ → (X → Bool) → ℤ) (Bs : List (Finset X))
    (lam : Tuple Λ Bs.length) (ξ : X → Bool) :
    tupleFn B Bs lam ξ = contraction (treeRead Bs) (fun p => B (lam p)) ξ := by
  induction Bs generalizing ξ with
  | nil =>
    /-- Step 1 (no block): one copy, no summed variable. -/
    have : Unique (Leaf ([] : List (Finset X)).length) := Leaf.instUnique
    unfold contraction
    rw [Fintype.sum_unique, Fintype.prod_unique]
    rfl
  | cons S Bs ih =>
    /-- Step 2: the parent identity on the left, the join of two networks on the right. -/
    rw [tupleFn_cons]
    refine Eq.trans ?_
      (contraction_joinRead S (treeRead Bs) (treeRead Bs) (fun p => B (lam p)) ξ).symm
    exact Finset.sum_congr rfl fun a _ => by
      rw [ih (Tuple.left lam), ih (Tuple.right lam)]
      rfl

@[blueprint "aux:lift-has-origin-tree"
  (statement := /-- \textbf{The squaring tree shares only copies of the same original
    variable}: if the leaf $p$ reads $x$ from the summed variable $v$, then $o(v)=x$. Hence
    all copies of a variable stay in the physical block of that variable.
    (Tested: T3.2.) -/)]
theorem hasOrigin_treeRead (Bs : List (Finset X)) : HasOrigin (treeRead Bs) (treeOrig Bs) := by
  induction Bs with
  | nil =>
    intro j x v h
    exact v.elim
  | cons S Bs ih =>
    rw [treeRead_cons, treeOrig_cons]
    exact hasOrigin_joinRead ih ih S

omit [DecidableEq X] in
@[blueprint "aux:lift-card-tree-var"
  (statement := /-- \textbf{The number of summed variables} of the squaring tree over
    $D_1,\dots,D_k$ is $e([D_1,\dots,D_k])=\sum_{j=1}^k2^{j-1}|D_j|$: the exponent of the value
    bound is the number of summed bits of a tuple network. (Tested: T3.2.) -/)]
theorem card_treeVar (Bs : List (Finset X)) :
    Fintype.card (TreeVar Bs) = liftExp Bs := by
  induction Bs with
  | nil => exact Fintype.card_eq_zero
  | cons S Bs ih =>
    have h : Fintype.card (TreeVar (S :: Bs))
        = Fintype.card ({v // v ∈ S} ⊕ (TreeVar Bs ⊕ TreeVar Bs)) := rfl
    rw [h, Fintype.card_sum, Fintype.card_sum, ih, Fintype.card_coe]
    simp only [liftExp]
    ring

@[blueprint "aux:lift-card-tree-var-orig"
  (statement := /-- The number of summed copies of one original variable $x$ in the squaring
    tree over $S,D_2,\dots,D_k$: $n_{[S,D_2,\dots]}(x)=[x\in S]+2\,n_{[D_2,\dots]}(x)$, that
    is $n(x)=\sum_{j:\,x\in D_j}2^{j-1}$. (Tested: T3.2.) -/)]
theorem card_treeVar_orig (S : Finset X) (Bs : List (Finset X)) (x : X) :
    (Finset.univ.filter fun v : TreeVar (S :: Bs) => treeOrig (S :: Bs) v = x).card
      = (if x ∈ S then 1 else 0)
        + 2 * (Finset.univ.filter fun v : TreeVar Bs => treeOrig Bs v = x).card := by
  rw [Finset.card_filter, Finset.card_filter, treeOrig_cons]
  have h : (∑ v : TreeVar (S :: Bs), if Sum.elim (fun x : {v // v ∈ S} => x.1)
        (Sum.elim (treeOrig Bs) (treeOrig Bs)) v = x then 1 else 0)
      = ∑ v : {v // v ∈ S} ⊕ (TreeVar Bs ⊕ TreeVar Bs),
          if Sum.elim (fun x : {v // v ∈ S} => x.1)
            (Sum.elim (treeOrig Bs) (treeOrig Bs)) v = x then 1 else 0 := rfl
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ a : {v // v ∈ S}, if (a : X) = x then 1 else 0)
      + ((∑ v : TreeVar Bs, if treeOrig Bs v = x then 1 else 0)
        + ∑ v : TreeVar Bs, if treeOrig Bs v = x then 1 else 0) = _
  rw [Finset.sum_coe_sort S (fun v => if v = x then 1 else 0), Finset.sum_ite_eq' S x]
  ring

@[blueprint "aux:lift-card-tree-var-orig-le"
  (statement := /-- Every original variable has at most $2^k-1=T-1$ summed copies in the
    squaring tree of depth $k$; hence a physical block $\beta$ of the original variables
    carries at most $(T-1)|\beta|$ summed bits of a tuple network. (Tested: T3.2.) -/)]
theorem card_treeVar_orig_le (Bs : List (Finset X)) (x : X) :
    (Finset.univ.filter fun v : TreeVar Bs => treeOrig Bs v = x).card ≤ 2 ^ Bs.length - 1 := by
  induction Bs with
  | nil => simp
  | cons S Bs ih =>
    rw [card_treeVar_orig, List.length_cons, pow_succ]
    have h1 : (if x ∈ S then 1 else 0) ≤ 1 := by split <;> simp
    have h2 : 1 ≤ 2 ^ Bs.length := Nat.one_le_two_pow
    omega

end Tree

end Lift

end TC0SubExp
