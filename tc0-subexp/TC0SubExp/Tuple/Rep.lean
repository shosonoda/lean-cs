import TC0SubExp.Tuple.Terminal
import TC0SubExp.Lift.Blocks
import TC0SubExp.Lift.Expansion

/-!
# Tuple contractions as block-product representations (`lem:tuple` (iii), semantic content)

For a Boolean incidence network `N` with an atlas `A`, descent blocks `Bs` (a list of finite
sets of endpoint bits, `k = Bs.length`, `T = 2 ^ k`) and a tuple `lam` of `T` indices:

* `Network.tupleBlock_congr`: the block-local sums of a tuple only depend on the retained
  bits of their physical block;
* `Network.eval_tupleRep`: in *every* direction `s`, the contracted function of the tuple
  network is the value of the explicit representation `N.tupleRep A π s Bs lam` in the layout
  of the physical blocks of `s`: one term for every family of records of the leaves,
  coefficient the product of the signs, tables the block-local sums;
* `Network.tuple_sem` (`lem:tuple-sem`): this, with the number of terms and the locality;
* `Network.eval_parent_rep`: the two sides of the parent identity `eq:parent` as
  representations in one layout (what `thm:common` is applied to);
* `Network.tupleFn_comp`, `Network.lift_tuple_sem`: the same for tuples of elements
  of the index set `Λ` (a subtype), so that the square-lifted functions of `P` are flat sums
  of values of these representations (`lem:lift`, semantic identity, for the network).

The sizes are in `TC0SubExp.Tuple.Count`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

namespace Network

open Kernel Atlas Lift

variable {U V E : Type*} {d L : ℕ} [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]

@[blueprint "aux:tuple-block-local"
  (statement := /-- \textbf{The block-local sums of a tuple are local.} For a family of
    adapted permutations and a family $\boldsymbol\rho\in\prod_p\mathrm{Rec}(s,\lambda_p)$ of
    records of the leaves, $S_g(\boldsymbol\lambda,\boldsymbol\rho;\xi)$ only depends on the
    values of $\xi$ on the block $g$ of the layout of the direction $s$ (the retained bits of
    the physical block $(s,g)$). (Tested: T2.1, where the tables are tabulated on the block
    and extended by $0$.) -/)]
theorem tupleBlock_congr (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length)
    (ρ : Leaf Bs.length → A.Record) (hρ : ρ ∈ A.tupleRecords s lam) (g : Fin L)
    {ξ ξ' : E ⊕ E → Bool} (h : ∀ v, A.physLayout s v = g → ξ v = ξ' v) :
    N.tupleBlock A π s Bs lam ρ g ξ = N.tupleBlock A π s Bs lam ρ g ξ' := by
  have hρ' : ∀ p, ρ p ∈ A.records s (lam p) := fun p => Fintype.mem_piFinset.mp hρ p
  unfold Network.tupleBlock
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Lift.blockFactor_congr (treeRead Bs) (A.physLayout s)
    (fun p b => N.blockLeaf A π s (lam p) (ρ p) b)
    (fun p b x x' hx => N.blockLeaf_congr A π hπ s (lam p) (ρ p) (hρ' p) b hx) g h y

@[blueprint "aux:tuple-eval-tuple-rep"
  (statement := /-- \textbf{The representation of a tuple contraction.} For a family of
    adapted permutations, descent blocks $D_1,\dots,D_k$, a tuple $\boldsymbol\lambda$ of
    $T=2^k$ indices and \emph{every} direction $s$, for every $\xi$:
    $$G_{[D_1,\dots,D_k],\boldsymbol\lambda}(\xi)
      =\sum_{\boldsymbol\rho\in\prod_p\mathrm{Rec}(s,\lambda_p)}
      \Big(\prod_p\varepsilon\operatorname{sgn}(\rho_p)\Big)
      \prod_{g\in[L]}S_g(\boldsymbol\lambda,\boldsymbol\rho;\xi),$$
    the value of the representation with tables $S_g$ tabulated on the blocks.
    (Tested: T2.1.) -/)]
theorem eval_tupleRep (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length)
    (ξ : E ⊕ E → Bool) :
    (N.tupleRep A π s Bs lam).eval ξ = N.tupleContraction A Bs lam ξ := by
  /-- Step 1: the tables are block-local, so the representation evaluates to the list of
  the products of the block-local sums. -/
  have hlocT : ∀ (ρ : A.tupleRecords s lam) (g : Fin L) (x y : E ⊕ E → Bool),
      (∀ v, A.physLayout s v = g → x v = y v) →
      N.tupleBlock A π s Bs lam ρ.1 g x = N.tupleBlock A π s Bs lam ρ.1 g y :=
    fun ρ g x y h => N.tupleBlock_congr A π hπ s Bs lam ρ.1 ρ.2 g h
  rw [Network.tupleRep, BlockProduct.eval_ofFun _ _ hlocT ξ]
  /-- Step 2: the tuple function is the contraction of the tuple network of the squaring
  tree, and every leaf is a signed list of block products. -/
  unfold Network.tupleContraction
  rw [tupleFn_eq_contraction]
  have hleaf : (fun p : Leaf Bs.length => N.leaf A (lam p))
      = fun p x => ∑ ρ ∈ A.records s (lam p), (A.globalSign * A.recordSign π s ρ)
          * ∏ g : Fin L, N.blockLeaf A π s (lam p) ρ g x := by
    funext p x
    exact N.leaf_eq_sum_records A π hπ s (lam p) x
  /-- Step 3: the contraction is additive in every copy: the lists of the copies give the
  product list. -/
  rw [hleaf, contraction_sum (treeRead Bs) (fun p => A.records s (lam p))
    (fun p ρ x => (A.globalSign * A.recordSign π s ρ)
      * ∏ g : Fin L, N.blockLeaf A π s (lam p) ρ g x) ξ]
  refine Eq.trans (Finset.sum_coe_sort (A.tupleRecords s lam)
    (fun ρ => (∏ p, (A.globalSign * A.recordSign π s (ρ p)))
      * ∏ g : Fin L, N.tupleBlock A π s Bs lam ρ g ξ)) ?_
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ' : ∀ p, ρ p ∈ A.records s (lam p) := fun p => Fintype.mem_piFinset.mp hρ p
  /-- Step 4: the signs multiply, and the contraction of the block-local products factors
  over the physical blocks, because all copies of a bit stay in its block. -/
  rw [contraction_const_mul (treeRead Bs) (fun p => A.globalSign * A.recordSign π s (ρ p))
    (fun p x => ∏ g : Fin L, N.blockLeaf A π s (lam p) (ρ p) g x) ξ]
  congr 1
  exact (contraction_blockProduct (hasOrigin_treeRead Bs) (A.physLayout s)
    (fun p g => N.blockLeaf A π s (lam p) (ρ p) g)
    (fun p b x x' hx => N.blockLeaf_congr A π hπ s (lam p) (ρ p) (hρ' p) b hx) ξ).symm

@[blueprint "aux:tuple-coeff-bound"
  (statement := /-- The coefficients of the representation of a tuple contraction are
    $\pm1$. -/)]
theorem coeffBound_tupleRep (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length) :
    (N.tupleRep A π s Bs lam).CoeffBound 1 := by
  intro ρ
  change |∏ p, (A.globalSign * A.recordSign π s (ρ.1 p))| ≤ 1
  rw [Finset.abs_prod]
  refine le_of_eq (Finset.prod_eq_one fun p _ => ?_)
  rw [abs_mul, A.abs_globalSign, A.abs_recordSign, one_mul]

@[blueprint "lem:tuple-sem"
  (statement := /-- \textbf{Block-product representation of a tuple contraction}
    (Lemma \texttt{lem:tuple} (iii), semantic content). Let $N$ be a Boolean incidence network
    with an atlas with words in $[L]^d$, $\pi$ a family of adapted permutations,
    $D_1,\dots,D_k$ finite sets of endpoint bits (descent blocks), $T=2^k$ and
    $\boldsymbol\lambda=(\lambda_p)_p$ a tuple of $T$ indices. In \emph{any} direction $s$
    the contracted function of the tuple network has the explicit integer block-product
    representation $R_s(\boldsymbol\lambda)$ in the layout of the physical blocks of $s$:
    \begin{enumerate}
    \item one term for every family $\boldsymbol\rho=(\rho_p)_p$ of records
      $\rho_p\in\mathrm{Rec}(s,\lambda_p)$ (crossing rows, pins, allocations of every orbit
      of every copy): $\prod_p|\mathrm{Rec}(s,\lambda_p)|$ terms;
    \item the coefficient of $\boldsymbol\rho$ is the product of the signs
      $\prod_p\varepsilon\operatorname{sgn}(\rho_p)=\pm1$;
    \item the table of $\boldsymbol\rho$ in the block $g$ is the block-local sum
      $S_g(\boldsymbol\lambda,\boldsymbol\rho;\cdot)=\sum_{y\in Y_g}\prod_p
      \Phi_{s,g}\mathrm{wt}_{s,g}(\lambda_p,\rho_p)(\xi^{(p)}(\cdot,y))$ over the summed
      copies of the bits of the block, a function of the retained bits of the block;
    \item $\mathrm{eval}\,R_s(\boldsymbol\lambda)(\xi)=G_{[D_1,\dots,D_k],\boldsymbol\lambda}
      (\xi)$ for every $\xi$.
    \end{enumerate}
    The descent blocks and the physical blocks are unrelated; no hypothesis on the read
    budget is needed for the identity (it only enters the number of terms).
    (Tested: T2.1.) -/)]
theorem tuple_sem (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length) :
    (∀ ξ, (N.tupleRep A π s Bs lam).eval ξ = N.tupleContraction A Bs lam ξ) ∧
    Fintype.card (A.tupleRecords s lam) = ∏ p, (A.records s (lam p)).card ∧
    (N.tupleRep A π s Bs lam).CoeffBound 1 ∧
    ∀ (ρ : A.tupleRecords s lam) (g : Fin L) (ξ ξ' : E ⊕ E → Bool),
      (∀ v, A.physLayout s v = g → ξ v = ξ' v) →
      N.tupleBlock A π s Bs lam ρ.1 g ξ = N.tupleBlock A π s Bs lam ρ.1 g ξ' := by
  refine ⟨fun ξ => ?_, ?_, ?_, fun ρ g ξ ξ' h => ?_⟩
  · /-- Step 1: the tuple function is a contraction with common origins; every leaf is a
    signed list of block products; contractions are additive in every copy and factor over
    the physical blocks. -/
    exact N.eval_tupleRep A π hπ s Bs lam ξ
  · /-- Step 2: the terms are the families of records of the leaves. -/
    rw [Fintype.card_coe]
    exact Fintype.card_piFinset _
  · exact N.coeffBound_tupleRep A π s Bs lam
  · /-- Step 3: locality of the tables. -/
    exact N.tupleBlock_congr A π hπ s Bs lam ρ.1 ρ.2 g h

/-! ## The recursion, and the parent identity in a common layout -/

@[blueprint "aux:tuple-contraction-nil"
  (statement := /-- For no descent block the contracted function of the tuple $(\lambda)$ is
    the leaf $B_\lambda$: the terminal level is the case $k=0$ of the tuple statements. -/)]
theorem tupleContraction_nil (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (lam : Tuple A.Index ([] : List (Finset (E ⊕ E))).length) (ξ : E ⊕ E → Bool) :
    N.tupleContraction A [] lam ξ = N.leaf A (lam ()) ξ := rfl

@[blueprint "aux:tuple-contraction-cons"
  (statement := /-- \textbf{The parent identity} \texttt{eq:parent} for the tuple
    contractions of a network:
    $G_{[D_1,\dots,D_k],\boldsymbol\lambda}(\xi)=\sum_{a\in\{0,1\}^{D_1}}
    G_{[D_2,\dots,D_k],\boldsymbol\lambda_L}(\xi,a)\,
    G_{[D_2,\dots,D_k],\boldsymbol\lambda_R}(\xi,a)$. -/)]
theorem tupleContraction_cons (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index (S :: Bs).length)
    (ξ : E ⊕ E → Bool) :
    N.tupleContraction A (S :: Bs) lam ξ
      = ∑ a : S → Bool, N.tupleContraction A Bs (Tuple.left lam) (extendBy S ξ a)
          * N.tupleContraction A Bs (Tuple.right lam) (extendBy S ξ a) := rfl

@[blueprint "aux:tuple-coeff-cons"
  (statement := /-- For at least one descent block ($T=2^k$ even) the global signs cancel:
    the coefficient of $\boldsymbol\rho$ is $\prod_p\operatorname{sgn}(\rho_p)$, because
    $\varepsilon^{T}=1$. (Tested: T2.5.) -/)]
theorem coeff_tupleRep_cons (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index (S :: Bs).length)
    (ρ : A.tupleRecords s lam) :
    (N.tupleRep A π s (S :: Bs) lam).coeff ρ = ∏ p, A.recordSign π s (ρ.1 p) := by
  have hε : A.globalSign ^ 2 ^ (S :: Bs).length = 1 := by
    have h2 : (2 : ℕ) ^ (S :: Bs).length = 2 ^ Bs.length * 2 := by
      rw [List.length_cons, pow_succ]
    rw [h2, pow_mul', sq, A.globalSign_mul_self, one_pow]
  change ∏ p, (A.globalSign * A.recordSign π s (ρ.1 p)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Leaf.card, hε, one_mul]

@[blueprint "aux:tuple-parent-reps"
  (statement := /-- \textbf{The parent identity between representations in one layout.}
    For a family of adapted permutations, a direction $s$, descent blocks
    $D_1,\dots,D_{k+1}$ and a tuple $\boldsymbol\lambda$ with halves
    $\boldsymbol\lambda_L,\boldsymbol\lambda_R$: the representation
    $$\sum_{a\in\{0,1\}^{D_1}}\bigl(R_s(\boldsymbol\lambda_L)\cdot
      R_s(\boldsymbol\lambda_R)\bigr)^{D_1\mapsto a}$$
    (product of the representations of the children in the direction $s$, summed over the
    $2^{|D_1|}$ restrictions of the root block; index set
    $\{0,1\}^{D_1}\times\mathrm{Rec}(s,\boldsymbol\lambda_L)\times
    \mathrm{Rec}(s,\boldsymbol\lambda_R)$) and the representation $R_s(\boldsymbol\lambda)$
    of the parent are two representations \emph{in the same layout}, the physical blocks of
    $s$, of the same function. This is the equality that the common-layout certificate
    (\texttt{thm:common}) is applied to in \texttt{lem:lift}. -/)]
theorem eval_parent_rep (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E)))
    (lam : Tuple A.Index (S :: Bs).length) (ξ : E ⊕ E → Bool) :
    (((N.tupleRep A π s Bs (Tuple.left lam)).mul
        (N.tupleRep A π s Bs (Tuple.right lam))).sumRestrict S).eval ξ
      = (N.tupleRep A π s (S :: Bs) lam).eval ξ := by
  rw [BlockProduct.eval_sumRestrict, N.eval_tupleRep A π hπ s (S :: Bs) lam ξ,
    N.tupleContraction_cons A S Bs lam ξ]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hov : Layout.override (Layout.fix S a) ξ = extendBy S ξ a := by
    funext v
    exact BlockProduct.override_fix S a ξ v
  rw [BlockProduct.eval_mul, N.eval_tupleRep A π hπ s Bs _ _, N.eval_tupleRep A π hπ s Bs _ _,
    hov]

@[blueprint "aux:tuple-parent-diff"
  (statement := /-- The difference of the two sides of the parent identity, as a
    representation in the layout of the physical blocks of the direction $s$, is identically
    zero: the hypothesis of the common-layout zero test. -/)]
theorem eval_parent_diff (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (s : Fin d) (S : Finset (E ⊕ E)) (Bs : List (Finset (E ⊕ E)))
    (lam : Tuple A.Index (S :: Bs).length) (ξ : E ⊕ E → Bool) :
    ((N.tupleRep A π s (S :: Bs) lam).sub
        (((N.tupleRep A π s Bs (Tuple.left lam)).mul
          (N.tupleRep A π s Bs (Tuple.right lam))).sumRestrict S)).eval ξ = 0 := by
  rw [BlockProduct.eval_sub, N.eval_parent_rep A π hπ s S Bs lam ξ, sub_self]

/-! ## The number of solutions -/

@[blueprint "aux:tuple-sum-target"
  (statement := /-- The sum of the target function over the $2^{2M}$ assignments of the
    endpoint bits is the number of solutions of the network:
    $\sum_{\xi}P(\xi)=Z$. (Tested: T1.1.) -/)]
theorem sum_target (N : Network U V E) : ∑ ξ : E ⊕ E → Bool, N.target ξ = N.numSolutions := by
  rw [Lift.sum_sumArrow]
  rfl

/-! ## Tuples of elements of the index set -/

omit [Fintype U] [Fintype V] [Fintype E] [DecidableEq E] in
@[blueprint "aux:tuple-fn-comp"
  (statement := /-- \textbf{Reindexing the leaves.} For a map $f:\Lambda'\to\Lambda$, the
    tuple functions of the family $(B_{f(\mu)})_{\mu\in\Lambda'}$ are the tuple functions of
    $(B_\lambda)_\lambda$ at the tuples $f\circ\boldsymbol\mu$. (Used with the inclusion of
    the index set $\Lambda$ in the type of all indices.) -/)]
theorem tupleFn_comp {X : Type*} [DecidableEq X] {Λ Λ' : Type*} (B : Λ → (X → Bool) → ℤ)
    (f : Λ' → Λ) (Bs : List (Finset X)) (mu : Tuple Λ' Bs.length) (x : X → Bool) :
    tupleFn (fun l => B (f l)) Bs mu x = tupleFn B Bs (fun p => f (mu p)) x := by
  induction Bs generalizing x with
  | nil => rfl
  | cons S Bs ih =>
    rw [tupleFn_cons, tupleFn_cons]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih (Tuple.left mu), ih (Tuple.right mu)]
    rfl

@[blueprint "aux:tuple-lift-sem"
  (statement := /-- \textbf{The lifted functions of a network as flat sums of
    representations} (Lemma \texttt{lem:lift}, semantic identity, for the network). Let
    $w_\omega\ge\mathrm{bud}(d_\omega)$, $\Lambda$ the global index set, $B_1,\dots,B_r$
    descent blocks and $\boldsymbol\lambda\mapsto s(\boldsymbol\lambda)$ \emph{any} choice
    of a direction for every tuple. Then for every level $i$ and every $\xi$,
    $$H_i(\xi)=\sum_{\boldsymbol\lambda\in\Lambda^{T_i}}
      \mathrm{eval}\,R_{s(\boldsymbol\lambda)}(\boldsymbol\lambda)(\xi),\qquad T_i=2^{r-i},$$
    where $H_i$ is the square-lifted function of $P=\Phi W$ and $R_s(\boldsymbol\lambda)$ the
    representation of the tuple contraction in the direction $s$. -/)]
theorem lift_tuple_sem (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (hπ : IsAdaptedFamily π)
    (w : A.Orbit → ℕ) (hw : ∀ ω, degBudget (A.orbitDim ω) ≤ w ω)
    (Bs : List (Finset (E ⊕ E))) (i : ℕ)
    (dir : Tuple (A.globalIndex w) (Bs.drop i).length → Fin d) (ξ : E ⊕ E → Bool) :
    liftLevel N.target Bs i ξ
      = ∑ lam : Tuple (A.globalIndex w) (Bs.drop i).length,
          (N.tupleRep A π (dir lam) (Bs.drop i) (fun p => (lam p).1)).eval ξ := by
  /-- Step 1: $P=\sum_{\lambda\in\Lambda}B_\lambda$, so $H_i$ is the flat sum of the tuple
  functions (the semantic identity of \texttt{lem:lift}). -/
  have hP : ∀ x, N.target x = ∑ l : A.globalIndex w, N.leaf A l.1 x := fun x => by
    rw [N.target_eq_sum_leaf A w hw x]
    exact (Finset.sum_coe_sort (A.globalIndex w) (fun lam => N.leaf A lam x)).symm
  rw [(lift_sem (B := fun l : A.globalIndex w => N.leaf A l.1) hP Bs i).1 ξ]
  /-- Step 2: every tuple function is the value of its representation in its direction. -/
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [N.eval_tupleRep A π hπ (dir lam) (Bs.drop i) (fun p => (lam p).1) ξ]
  exact tupleFn_comp (N.leaf A) (fun l : A.globalIndex w => l.1) (Bs.drop i) lam ξ

end Network

end TC0SubExp
