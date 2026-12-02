import TC0SubExp.Lift.Sharing

/-!
# Contractions of block-local products factor over the blocks

The abstract semantic core of `lem:tuple` (iii) for tuples (`T > 1`): if every copy of a tuple
network is a product of functions that are local to the physical blocks of a partition
`blk : X → β` of the original variables, and the sharing pattern has common origins, then the
contraction is again a product over the same blocks; the factor of a block `b` is a sum over
the assignments of the summed copies of the variables of `b` only, and it is a function of the
retained variables of `b`.

* `sum_prod_eq_prod_sum_colour`: sums over assignments factor over colour classes;
* `contraction_sum`, `contraction_const_mul`: a contraction is additive in every copy (a list
  of terms in every copy gives the product list) and scalars multiply;
* `contraction_blockProduct`, `blockFactor_congr`, `card_blockAssign_le`: the factorization,
  the locality of the factors and the number of summed bits of a block;
* `tupleFn_blockProduct`, `card_treeVar_block_le`: the same for the tuple functions of the
  square lifting; a block `β` carries at most `(T - 1) |β|` summed bits.

These statements are not in the paper as such; they are what its proof of `lem:tuple` uses when
it says that "factors, original local predicates, and shared variables all belong to their
physical blocks".
-/

namespace TC0SubExp

namespace Lift

open Finset

universe u

/-! ## Sums over assignments factor over colour classes -/

@[blueprint "aux:lift-sum-prod-colour"
  (statement := /-- \textbf{Sums over assignments factor over colour classes.} Let
    $c:V\to\beta$ be a colouring of a finite set $V$ by a finite set $\beta$ and let $g_b(y)$,
    $b\in\beta$, be integers that only depend on the restriction of $y\in\{0,1\}^V$ to
    $c^{-1}(b)$. Then
    $$\sum_{y\in\{0,1\}^V}\ \prod_{b\in\beta}g_b(y)=\prod_{b\in\beta}\ \sum_{y\in Y_b}g_b(y),$$
    where $Y_b$ is the set of the assignments $y$ with $y_v=0$ unless $c(v)=b$. -/)]
theorem sum_prod_eq_prod_sum_colour {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β]
    [DecidableEq β] (c : V → β) (g : β → (V → Bool) → ℤ)
    (hloc : ∀ b (y y' : V → Bool), (∀ v, c v = b → y v = y' v) → g b y = g b y') :
    ∑ y : V → Bool, ∏ b, g b y
      = ∏ b, ∑ y ∈ Fintype.piFinset fun v =>
          if c v = b then (Finset.univ : Finset Bool) else {false}, g b y := by
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij'
    (fun y _ b => fun v => if c v = b then y v else false)
    (fun F _ => fun v => F (c v) v) ?_ ?_ ?_ ?_ ?_
  · intro y _
    /-- Step 1: the restrictions of $y$ lie in the sets $Y_b$. -/
    rw [Fintype.mem_piFinset]
    intro b
    rw [Fintype.mem_piFinset]
    intro v
    split_ifs <;> simp
  · intro F _
    exact Finset.mem_univ _
  · intro y _
    /-- Step 2: gluing the restrictions gives back $y$. -/
    funext v
    simp
  · intro F hF
    /-- Step 3: a family of $Y_b$-assignments is the family of the restrictions of its
    gluing, because its component $b$ vanishes outside the colour class of $b$. -/
    rw [Fintype.mem_piFinset] at hF
    funext b
    have hb := hF b
    rw [Fintype.mem_piFinset] at hb
    funext v
    by_cases hv : c v = b
    · subst hv
      simp
    · have h1 := hb v
      simp only [hv, ↓reduceIte, Finset.mem_singleton] at h1
      simp [hv, h1]
  · intro y _
    /-- Step 4: $g_b$ does not see the difference between $y$ and its restriction. -/
    refine Finset.prod_congr rfl fun b _ => ?_
    exact hloc b _ _ fun v hv => by simp [hv]

/-! ## Contractions: additivity and factorization over blocks -/

section General

variable {X : Type u} {J V β : Type*} [Fintype J] [Fintype V] [DecidableEq V]

@[blueprint "aux:lift-contraction-sum"
  (statement := /-- \textbf{A contraction is additive in every copy.} If
    $F_j=\sum_{i\in I_j}F_{j,i}$ for every copy $j$, then
    $$\mathrm{Con}_\rho(F)=\sum_{(i_j)_j\in\prod_jI_j}\mathrm{Con}_\rho\big((F_{j,i_j})_j\big):$$
    lists of terms of the copies give the product list for the tuple network. -/)]
theorem contraction_sum [DecidableEq J] {κ : Type*} (ρ : J → X → Option V)
    (I : J → Finset κ) (F : J → κ → (X → Bool) → ℤ) (ξ : X → Bool) :
    contraction ρ (fun j x => ∑ i ∈ I j, F j i x) ξ
      = ∑ i ∈ Fintype.piFinset I, contraction ρ (fun j => F j (i j)) ξ := by
  unfold contraction
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.prod_univ_sum I _

@[blueprint "aux:lift-contraction-const-mul"
  (statement := /-- \textbf{Scalars.} $\mathrm{Con}_\rho\big((c_jF_j)_j\big)
    =\big(\prod_jc_j\big)\,\mathrm{Con}_\rho(F)$ for integers $c_j$ (the signs and scalar
    coefficients of the terms of the copies multiply). -/)]
theorem contraction_const_mul (ρ : J → X → Option V) (c : J → ℤ) (F : J → (X → Bool) → ℤ)
    (ξ : X → Bool) :
    contraction ρ (fun j x => c j * F j x) ξ = (∏ j, c j) * contraction ρ F ξ := by
  unfold contraction
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib

variable [Fintype β] [DecidableEq β]

@[blueprint "aux:lift-contraction-block-product"
  (statement := /-- \textbf{Contractions of block-local products factor over the blocks.}
    Let $\mathrm{blk}:X\to\beta$ be a partition of the original variables into blocks, let the
    sharing pattern $\rho$ have common origins $o:V\to X$, and let every copy be a product
    $F_j=\prod_{b\in\beta}f_{j,b}$ of functions $f_{j,b}$ that only depend on the variables of
    the block $b$. Then
    $$\mathrm{Con}_\rho(F)(\xi)=\prod_{b\in\beta}\ \sum_{y\in Y_b}\ \prod_{j\in J}
      f_{j,b}\big(x^{(j)}(\xi,y)\big),$$
    where $Y_b$ is the set of the assignments of the summed variables that vanish outside
    the copies of the variables of $b$ (the $v$ with $\mathrm{blk}(o(v))=b$): all copies of a
    variable stay in its physical block, so the sum over the summed variables factors. -/)]
theorem contraction_blockProduct {ρ : J → X → Option V} {orig : V → X}
    (hρ : HasOrigin ρ orig) (blk : X → β) (f : J → β → (X → Bool) → ℤ)
    (hloc : ∀ j b (x x' : X → Bool), (∀ v, blk v = b → x v = x' v) → f j b x = f j b x')
    (ξ : X → Bool) :
    contraction ρ (fun j x => ∏ b, f j b x) ξ
      = ∏ b, ∑ y ∈ Fintype.piFinset fun v : V =>
          if blk (orig v) = b then (Finset.univ : Finset Bool) else {false},
          ∏ j, f j b (copyAssign (ρ j) ξ y) := by
  unfold contraction
  /-- Step 1: exchange the products over the copies and over the blocks. -/
  have h1 : ∀ y : V → Bool, ∏ j, ∏ b, f j b (copyAssign (ρ j) ξ y)
      = ∏ b, ∏ j, f j b (copyAssign (ρ j) ξ y) := fun y => Finset.prod_comm
  simp only [h1]
  /-- Step 2: the factor of the block $b$ only reads the summed variables whose origin lies in
  $b$, because a copy reads a summed variable only as its original variable. -/
  refine sum_prod_eq_prod_sum_colour (fun v => blk (orig v))
    (fun b y => ∏ j, f j b (copyAssign (ρ j) ξ y)) ?_
  intro b y y' hy
  refine Finset.prod_congr rfl fun j _ => hloc j b _ _ fun x hx => ?_
  rcases h : ρ j x with _ | v
  · rw [copyAssign_apply_none h, copyAssign_apply_none h]
  · rw [copyAssign_apply_some h, copyAssign_apply_some h]
    exact hy v (by rw [hρ j x v h]; exact hx)

omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] in
@[blueprint "aux:lift-block-factor-congr"
  (statement := /-- \textbf{The block factors are block-local.} For every assignment $y$ of
    the summed variables, $\prod_jf_{j,b}(x^{(j)}(\xi,y))$ only depends on the retained
    variables of the block $b$; hence so does the factor of $b$ in the factorization, and
    the contraction has the layout of the retained variables induced by
    $\mathrm{blk}$. -/)]
theorem blockFactor_congr (ρ : J → X → Option V) (blk : X → β)
    (f : J → β → (X → Bool) → ℤ)
    (hloc : ∀ j b (x x' : X → Bool), (∀ v, blk v = b → x v = x' v) → f j b x = f j b x')
    (b : β) {ξ ξ' : X → Bool} (h : ∀ x, blk x = b → ξ x = ξ' x) (y : V → Bool) :
    ∏ j, f j b (copyAssign (ρ j) ξ y) = ∏ j, f j b (copyAssign (ρ j) ξ' y) := by
  refine Finset.prod_congr rfl fun j _ => hloc j b _ _ fun x hx => ?_
  rcases h' : ρ j x with _ | v
  · rw [copyAssign_apply_none h', copyAssign_apply_none h']
    exact h x hx
  · rw [copyAssign_apply_some h', copyAssign_apply_some h']

omit [Fintype J] [Fintype β] in
@[blueprint "aux:lift-card-block-assign-colour"
  (statement := /-- The sum of the block $b$ has $2^{n_b}$ terms, $n_b$ the number of the
    summed variables with origin in $b$. -/)]
theorem card_blockAssign_colour (c : V → β) (b : β) :
    (Fintype.piFinset fun v : V =>
        if c v = b then (Finset.univ : Finset Bool) else {false}).card
      = 2 ^ (Finset.univ.filter fun v : V => c v = b).card := by
  rw [Fintype.card_piFinset]
  have h : ∀ v : V, (if c v = b then (Finset.univ : Finset Bool) else {false}).card
      = if c v = b then 2 else 1 := fun v => by split_ifs <;> simp
  simp only [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

end General

/-! ## The squaring tree -/

section Tree

variable {X : Type u} [DecidableEq X] {Λ β : Type*} [Fintype β] [DecidableEq β]

@[blueprint "aux:lift-tuple-fn-block-product"
  (statement := /-- \textbf{The tuple functions of block-local products are block products.}
    Let $\mathrm{blk}:X\to\beta$ be a partition into (physical) blocks and
    $B_\lambda=\prod_{b}f_{\lambda,b}$ with $f_{\lambda,b}$ depending only on the variables of
    $b$. For descent blocks $D_1,\dots,D_k$ and a tuple $\boldsymbol\lambda$:
    $$G_{[D_1,\dots,D_k],\boldsymbol\lambda}(\xi)=\prod_{b\in\beta}\ \sum_{y\in Y_b}\
      \prod_{p\ \mathrm{leaf}}f_{\lambda_p,b}\big(x^{(p)}(\xi,y)\big),$$
    with $Y_b$ the assignments of the summed copies of the variables of $b$. The descent
    blocks and the physical blocks are unrelated partitions. -/)]
theorem tupleFn_blockProduct (blk : X → β) (f : Λ → β → (X → Bool) → ℤ)
    (hloc : ∀ l b (x x' : X → Bool), (∀ v, blk v = b → x v = x' v) → f l b x = f l b x')
    (Bs : List (Finset X)) (lam : Tuple Λ Bs.length) (ξ : X → Bool) :
    tupleFn (fun l x => ∏ b, f l b x) Bs lam ξ
      = ∏ b, ∑ y ∈ Fintype.piFinset fun v : TreeVar Bs =>
          if blk (treeOrig Bs v) = b then (Finset.univ : Finset Bool) else {false},
          ∏ p, f (lam p) b (copyAssign (treeRead Bs p) ξ y) := by
  rw [tupleFn_eq_contraction]
  exact contraction_blockProduct (hasOrigin_treeRead Bs) blk (fun p => f (lam p))
    (fun p => hloc (lam p)) ξ

omit [DecidableEq X] [Fintype β] in
@[blueprint "aux:lift-card-tree-var-block-le"
  (statement := /-- \textbf{Summed bits per block.} In the squaring tree of depth $k$
    ($T=2^k$ leaves) a block $b$ of the original variables carries at most
    $(T-1)\,|\mathrm{blk}^{-1}(b)|$ summed variables. -/)]
theorem card_treeVar_block_le [Fintype X] (blk : X → β) (Bs : List (Finset X)) (b : β) :
    (Finset.univ.filter fun v : TreeVar Bs => blk (treeOrig Bs v) = b).card
      ≤ (2 ^ Bs.length - 1) * (Finset.univ.filter fun x : X => blk x = b).card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (f := treeOrig Bs) ?_ _ ?_
  · intro v hv
    simpa using hv
  · intro x _
    refine le_trans (Finset.card_le_card ?_) (card_treeVar_orig_le Bs x)
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2

end Tree

end Lift

end TC0SubExp
