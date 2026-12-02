import Mathlib
import Architect

/-!
# Square lifting: definitions

Definitions (and only definitions) for the semantic layer of Section 5 of the paper
("Hereditary layouts and nested square lifting"): the square-lifted functions $H_i$, the tuple
functions $G_{i,\boldsymbol\lambda}$ of the recursion `eq:parent`, the sharing pattern of the
squaring tree, and the read budget of a tuple. Everything is stated in the generality of
`prop:abstractlift`: an arbitrary function `P : (X → Bool) → ℤ` and an arbitrary finite family
`B : Λ → (X → Bool) → ℤ`; nothing about atlases, determinants or proofs. The theorems are in
`TC0SubExp.Lift.Values` (`lem:liftvaluebounds`), `TC0SubExp.Lift.Expansion` (`lem:lift`,
semantic identity), `TC0SubExp.Lift.Descent` (`prop:abstractlift`, semantic skeleton),
`TC0SubExp.Lift.Sharing` (the tuple functions as contractions), `TC0SubExp.Lift.Blocks`
(contractions of block-local products), `TC0SubExp.Lift.Heredity` (`lem:tuple` (i)–(ii),
abstract form) and `TC0SubExp.Lift.TupleReads` (its application to the read vector of an
atlas). Every definition is mirrored by a Python test script.

## Conventions

* **Variables and prefixes.** `X` is the type of the variables. A function "of the retained
  prefix" is a function of a *total* assignment `x : X → Bool` that does not depend on the
  variables of the blocks that are summed (`sqLift_congr`, `tupleFn_congr`); a prefix `ξ` of
  the paper is represented by any total assignment extending it. `extendBy S x a` is the
  assignment `(ξ, a)`: `a` on the block `S`, `x` elsewhere.
* **Descent blocks.** A list `Bs : List (Finset X)` in the paper's order. At level `i` of a
  descent $B_1,\dots,B_r$ the list is $[B_{i+1},\dots,B_r]$, the blocks that remain to be
  summed, the block of the root of the squaring tree first: `sqLift P [B_{i+1}, …, B_r]` is
  $H_i$ and `liftLevel P [B_1, …, B_r] i` is the same function, indexed as in the paper. The
  blocks are arbitrary finite sets: no statement needs them to be disjoint, nonempty or to
  cover `X` (the variables in no block are parameters that are retained at every level). An
  ordered partition of the paper is `descentBlocks blk` for a map `blk : X → Fin r`.
* **Tuples.** `Leaf k` is the type of the leaves of the complete binary tree of depth `k`
  (`Leaf (k + 1) = Leaf k ⊕ Leaf k`: the leaves below the left and the right child of the
  root); a tuple of length $T=2^k$ is a function `Tuple Λ k = (Leaf k → Λ)`, its halves
  $\boldsymbol\lambda_L,\boldsymbol\lambda_R$ are `Tuple.left`, `Tuple.right`.
* **Sharing.** A *sharing pattern* for copies indexed by `J` and summed variables `V` is a map
  `ρ : J → X → Option V`: the copy `j` reads the original variable `x` from the summed
  variable `v` if `ρ j x = some v`, and from the retained assignment if `ρ j x = none`.
  `contraction ρ F ξ` sums the product of the copies over all assignments of `V`.
-/

namespace TC0SubExp

namespace Lift

open Finset

universe u

/-! ## Assignments, blocks, the square-lifted functions -/

section SquareLift

variable {X : Type u} [DecidableEq X]

@[blueprint "def:lift-extend-by"
  (statement := /-- For a finite set $S$ of variables, a total assignment
    $x:X\to\{0,1\}$ and $a\in\{0,1\}^S$, the assignment $(x,a)$: equal to $a$ on $S$ and to
    $x$ elsewhere. A \emph{prefix} $\xi$ of the paper is represented by any total assignment
    extending it; $(\xi,a)$ is then represented by $(x,a)$. -/)]
def extendBy (S : Finset X) (x : X → Bool) (a : S → Bool) : X → Bool :=
  fun v => if h : v ∈ S then a ⟨v, h⟩ else x v

omit [DecidableEq X] in
@[blueprint "def:lift-agree-off"
  (statement := /-- For a list of blocks $D_1,\dots,D_k$: the assignment $y$ \emph{extends the
    prefix} of $x$ if $y(v)=x(v)$ for every variable $v\notin D_1\cup\dots\cup D_k$. -/)]
def AgreeOff (Bs : List (Finset X)) (x y : X → Bool) : Prop :=
  ∀ v, (∀ S ∈ Bs, v ∉ S) → y v = x v

@[blueprint "def:lift-sq-sum"
  (statement := /-- One step of square lifting along a block $S$: for
    $F:\{0,1\}^X\to\mathbb Z$,
    $$(\mathrm{Sq}_SF)(x):=\sum_{a\in\{0,1\}^S}F(x,a)^2 .$$ -/)]
def sqSum (S : Finset X) (F : (X → Bool) → ℤ) (x : X → Bool) : ℤ :=
  ∑ a : S → Bool, F (extendBy S x a) ^ 2

@[blueprint "def:squarelift"
  (statement := /-- \textbf{Square lifting.} For $P:\{0,1\}^X\to\mathbb Z$ and a list of
    descent blocks $D_1,\dots,D_k$ (finite sets of variables),
    $$H_{[\,]}:=P,\qquad H_{[D_1,\dots,D_k]}(\xi):=\sum_{a\in\{0,1\}^{D_1}}
      H_{[D_2,\dots,D_k]}(\xi,a)^2 .$$
    For the descent blocks $B_1,\dots,B_r$ of the paper, $H_i=H_{[B_{i+1},\dots,B_r]}$:
    $H_r=P$ and $H_i(\xi)=\sum_{a\in\{0,1\}^{B_{i+1}}}H_{i+1}(\xi,a)^2$. The blocks are
    arbitrary finite sets (they need not be disjoint, nonempty or cover the variables). -/)]
def sqLift (P : (X → Bool) → ℤ) : List (Finset X) → (X → Bool) → ℤ
  | [] => P
  | S :: Bs => sqSum S (sqLift P Bs)

@[blueprint "def:lift-level"
  (statement := /-- The square-lifted function in the indexing of the paper: for the descent
    blocks $B_1,\dots,B_r$ and a level $0\le i\le r$,
    $H_i:=H_{[B_{i+1},\dots,B_r]}$ (for $i\ge r$ this is $P$). -/)]
def liftLevel (P : (X → Bool) → ℤ) (Bs : List (Finset X)) (i : ℕ) : (X → Bool) → ℤ :=
  sqLift P (Bs.drop i)

omit [DecidableEq X] in
@[blueprint "def:lift-exp"
  (statement := /-- The exponent of the value bound: $e([\,]):=0$ and
    $e([D_1,\dots,D_k]):=|D_1|+2\,e([D_2,\dots,D_k])$, that is
    $e([D_1,\dots,D_k])=\sum_{j=1}^{k}2^{j-1}|D_j|$; for the blocks $B_{i+1},\dots,B_r$ of
    level $i$ this is the exponent $\sum_{j=i+1}^{r}2^{j-i-1}|B_j|$ of the paper. -/)]
def liftExp : List (Finset X) → ℕ
  | [] => 0
  | S :: Bs => S.card + 2 * liftExp Bs

@[blueprint "def:lift-descent-blocks"
  (statement := /-- \textbf{Descent blocks of an ordered partition.} A partition of the
    variables into $r$ ordered blocks is a map $\mathrm{blk}:X\to\{0,\dots,r-1\}$; its
    descent blocks are $B_{j+1}:=\mathrm{blk}^{-1}(j)$, $0\le j<r$ (possibly empty). The
    prefixes of level $i$ are the assignments of $B_1\cup\dots\cup B_i$, the variables with
    $\mathrm{blk}(v)<i$. -/)]
def descentBlocks [Fintype X] {r : ℕ} (blk : X → Fin r) : List (Finset X) :=
  List.ofFn fun j : Fin r => Finset.univ.filter fun x => blk x = j

end SquareLift

/-! ## Tuples: functions on the leaves of the squaring tree -/

@[blueprint "def:lift-leaf"
  (statement := /-- The leaves of the complete binary tree of depth $k$ (the squaring tree of
    $k$ levels): one leaf for $k=0$, and for $k+1$ the disjoint union of the leaves below the
    left child and below the right child of the root. There are $T=2^k$ of them. -/)]
def Leaf : ℕ → Type
  | 0 => Unit
  | k + 1 => Leaf k ⊕ Leaf k

namespace Leaf

instance instFintype : (k : ℕ) → Fintype (Leaf k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeSum (Leaf k) (Leaf k) (instFintype k) (instFintype k)

instance instDecidableEq : (k : ℕ) → DecidableEq (Leaf k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqSum (Leaf k) (Leaf k) (instDecidableEq k) (instDecidableEq k)

instance instUnique : Unique (Leaf 0) := inferInstanceAs (Unique Unit)

end Leaf

@[blueprint "def:lift-tuple"
  (statement := /-- A \emph{tuple} $\boldsymbol\lambda\in\Lambda^{T}$, $T=2^k$: a labelling of
    the leaves of the squaring tree of depth $k$ by elements of $\Lambda$. -/)]
abbrev Tuple (Λ : Type*) (k : ℕ) : Type _ := Leaf k → Λ

namespace Tuple

variable {Λ : Type*} {k : ℕ}

@[blueprint "def:lift-tuple-left"
  (statement := /-- The left half $\boldsymbol\lambda_L\in\Lambda^{T/2}$ of a tuple
    $\boldsymbol\lambda\in\Lambda^{T}$, $T=2^{k+1}$: the labels of the leaves below the left
    child of the root. -/)]
def left (lam : Tuple Λ (k + 1)) : Tuple Λ k := fun p => lam (Sum.inl p)

@[blueprint "def:lift-tuple-right"
  (statement := /-- The right half $\boldsymbol\lambda_R\in\Lambda^{T/2}$ of a tuple
    $\boldsymbol\lambda\in\Lambda^{T}$, $T=2^{k+1}$. -/)]
def right (lam : Tuple Λ (k + 1)) : Tuple Λ k := fun p => lam (Sum.inr p)

@[blueprint "def:lift-tuple-pair"
  (statement := /-- The tuple $(\boldsymbol\mu,\boldsymbol\nu)\in\Lambda^{2T}$ with left half
    $\boldsymbol\mu$ and right half $\boldsymbol\nu$. -/)]
def pair (mu nu : Tuple Λ k) : Tuple Λ (k + 1) := Sum.elim mu nu

@[blueprint "def:lift-tuple-split"
  (statement := /-- Splitting into halves is a bijection
    $\Lambda^{2T}\to\Lambda^{T}\times\Lambda^{T}$,
    $\boldsymbol\lambda\mapsto(\boldsymbol\lambda_L,\boldsymbol\lambda_R)$. -/)]
def splitEquiv (Λ : Type*) (k : ℕ) : Tuple Λ (k + 1) ≃ Tuple Λ k × Tuple Λ k where
  toFun lam := (left lam, right lam)
  invFun p := pair p.1 p.2
  left_inv lam := by
    funext p
    cases p <;> rfl
  right_inv p := rfl

@[blueprint "def:lift-tuple-const"
  (statement := /-- The tuple $(\lambda)\in\Lambda^{1}$ of length one. -/)]
def single (l : Λ) : Tuple Λ 0 := fun _ => l

end Tuple

/-! ## The tuple functions (`eq:parent`) -/

section TupleFn

variable {X : Type u} [DecidableEq X] {Λ : Type*}

@[blueprint "def:lift-tuple-fn"
  (statement := /-- \textbf{The tuple functions.} For a family $B_\lambda:\{0,1\}^X\to\mathbb Z$
    ($\lambda\in\Lambda$), descent blocks $D_1,\dots,D_k$ and a tuple
    $\boldsymbol\lambda\in\Lambda^{2^k}$, by the recursion \texttt{eq:parent} of the paper:
    $$G_{[\,],(\lambda)}:=B_\lambda,\qquad
      G_{[D_1,\dots,D_k],\boldsymbol\lambda}(\xi):=\sum_{a\in\{0,1\}^{D_1}}
      G_{[D_2,\dots,D_k],\boldsymbol\lambda_L}(\xi,a)\,
      G_{[D_2,\dots,D_k],\boldsymbol\lambda_R}(\xi,a).$$
    For the descent blocks $B_1,\dots,B_r$ of the paper,
    $G_{i,\boldsymbol\lambda}=G_{[B_{i+1},\dots,B_r],\boldsymbol\lambda}$ with
    $\boldsymbol\lambda\in\Lambda^{T_i}$, $T_i=2^{r-i}$. -/)]
def tupleFn (B : Λ → (X → Bool) → ℤ) :
    (Bs : List (Finset X)) → Tuple Λ Bs.length → (X → Bool) → ℤ
  | [], lam => B (lam ())
  | S :: Bs, lam => fun x => ∑ a : S → Bool,
      tupleFn B Bs (Tuple.left lam) (extendBy S x a) *
        tupleFn B Bs (Tuple.right lam) (extendBy S x a)

@[blueprint "def:lift-flat-sum"
  (statement := /-- \textbf{The flat sum} of the tuple functions over the blocks
    $D_1,\dots,D_k$:
    $$F_{[D_1,\dots,D_k]}:=\sum_{\boldsymbol\lambda\in\Lambda^{2^k}}
      G_{[D_1,\dots,D_k],\boldsymbol\lambda}.$$
    This is the definition of $H_i$ on the proof side (``the flat sum on the right, not a
    recursive formula expansion''); semantically it equals $H_i$ when
    $P=\sum_\lambda B_\lambda$. -/)]
def flatSum [Fintype Λ] (B : Λ → (X → Bool) → ℤ) (Bs : List (Finset X)) (x : X → Bool) : ℤ :=
  ∑ lam : Tuple Λ Bs.length, tupleFn B Bs lam x

end TupleFn

/-! ## Sharing patterns and contractions (tuple networks) -/

section Sharing

variable {X : Type u}

@[blueprint "def:lift-copy-assign"
  (statement := /-- The assignment seen by one copy. For a map $\rho:X\to V\sqcup\{\ast\}$ (in
    Lean an \texttt{Option}), a retained assignment $\xi\in\{0,1\}^X$ and an assignment
    $y\in\{0,1\}^V$ of the summed variables: the copy reads the variable $x$ as $y(v)$ if
    $\rho(x)=v\in V$, and as $\xi(x)$ if $\rho(x)=\ast$. -/)]
def copyAssign {V : Type*} (ρ : X → Option V) (ξ : X → Bool) (y : V → Bool) : X → Bool :=
  fun x => (ρ x).elim (ξ x) y

@[blueprint "def:lift-contraction"
  (statement := /-- \textbf{Contraction of a tuple network.} For copies $j\in J$ with functions
    $F_j:\{0,1\}^X\to\mathbb Z$, a finite set $V$ of summed variables and a sharing pattern
    $\rho_j:X\to V\sqcup\{\ast\}$:
    $$\mathrm{Con}_\rho(F)(\xi):=\sum_{y\in\{0,1\}^V}\ \prod_{j\in J}F_j\big(x^{(j)}(\xi,y)\big),$$
    where $x^{(j)}(\xi,y)$ is the assignment seen by the copy $j$. A summed variable that is
    read by several copies is shared by them and is summed once; the variables with
    $\rho_j(x)=\ast$ are retained (or fixed). -/)]
def contraction {J V : Type*} [Fintype J] [Fintype V] [DecidableEq V]
    (ρ : J → X → Option V) (F : J → (X → Bool) → ℤ) (ξ : X → Bool) : ℤ :=
  ∑ y : V → Bool, ∏ j, F j (copyAssign (ρ j) ξ y)

@[blueprint "def:lift-has-origin"
  (statement := /-- A sharing pattern has \emph{common origins} if there is a map
    $o:V\to X$ such that a copy reads a summed variable $v$ only as the original variable
    $o(v)$: $\rho_j(x)=v$ implies $o(v)=x$. This is the condition of the paper ``copies may
    share endpoint variables only with copies of the same original endpoint''. -/)]
def HasOrigin {J V : Type*} (ρ : J → X → Option V) (orig : V → X) : Prop :=
  ∀ j x v, ρ j x = some v → orig v = x

variable [DecidableEq X]

@[blueprint "def:lift-join-read"
  (statement := /-- Joining two sharing patterns under a common root block $S$. Given patterns
    $\rho^L$ (copies $J_L$, summed variables $V_L$) and $\rho^R$ (copies $J_R$, summed
    variables $V_R$), the joined pattern has the copies $J_L\sqcup J_R$ and the summed
    variables $S\sqcup V_L\sqcup V_R$; a copy reads $x$ as before if its own pattern sums $x$,
    and otherwise reads $x$ from the root variable $x\in S$, shared by all copies, if
    $x\in S$. -/)]
def joinRead {JL JR VL VR : Type*} (S : Finset X) (ρL : JL → X → Option VL)
    (ρR : JR → X → Option VR) : JL ⊕ JR → X → Option ({v // v ∈ S} ⊕ (VL ⊕ VR))
  | Sum.inl j, x =>
    match ρL j x with
    | some v => some (Sum.inr (Sum.inl v))
    | none => if h : x ∈ S then some (Sum.inl ⟨x, h⟩) else none
  | Sum.inr j, x =>
    match ρR j x with
    | some v => some (Sum.inr (Sum.inr v))
    | none => if h : x ∈ S then some (Sum.inl ⟨x, h⟩) else none

omit [DecidableEq X] in
@[blueprint "def:lift-tree-var"
  (statement := /-- The summed variables of the squaring tree over the descent blocks
    $D_1,\dots,D_k$: one variable $(\nu,x)$ for every node $\nu$ of depth $j-1<k$ of the
    complete binary tree and every $x\in D_j$. In Lean, recursively: none for the empty list,
    and for $D_1,\dots,D_k$ the disjoint union of $D_1$ (the variables of the root) and two
    copies of the variables of the tree over $D_2,\dots,D_k$ (the two subtrees). -/)]
def TreeVar : List (Finset X) → Type u
  | [] => PEmpty
  | S :: Bs => {v // v ∈ S} ⊕ (TreeVar Bs ⊕ TreeVar Bs)

namespace TreeVar

instance instFintype : (Bs : List (Finset X)) → Fintype (TreeVar Bs)
  | [] => inferInstanceAs (Fintype PEmpty)
  | S :: Bs =>
    @instFintypeSum {v // v ∈ S} (TreeVar Bs ⊕ TreeVar Bs) _
      (@instFintypeSum (TreeVar Bs) (TreeVar Bs) (instFintype Bs) (instFintype Bs))

instance instDecidableEq : (Bs : List (Finset X)) → DecidableEq (TreeVar Bs)
  | [] => inferInstanceAs (DecidableEq PEmpty)
  | S :: Bs =>
    @instDecidableEqSum {v // v ∈ S} (TreeVar Bs ⊕ TreeVar Bs) _
      (@instDecidableEqSum (TreeVar Bs) (TreeVar Bs) (instDecidableEq Bs) (instDecidableEq Bs))

omit [DecidableEq X] in
instance instIsEmpty : IsEmpty (TreeVar ([] : List (Finset X))) :=
  inferInstanceAs (IsEmpty PEmpty)

end TreeVar

omit [DecidableEq X] in
@[blueprint "def:lift-tree-orig"
  (statement := /-- The original variable $o(\nu,x)=x$ of a summed variable of the squaring
    tree. -/)]
def treeOrig : (Bs : List (Finset X)) → TreeVar Bs → X
  | [], v => v.elim
  | _ :: _, Sum.inl x => x.1
  | _ :: Bs, Sum.inr (Sum.inl v) => treeOrig Bs v
  | _ :: Bs, Sum.inr (Sum.inr v) => treeOrig Bs v

@[blueprint "def:lift-tree-read"
  (statement := /-- \textbf{The sharing pattern of the squaring tree.} Over the descent blocks
    $D_1,\dots,D_k$ the copies are the $2^k$ leaves. The leaf $p$ reads a variable $x$ from the
    summed variable $(\nu,x)$, where $\nu$ is the ancestor of $p$ of depth $j-1$ and $j$ is the
    last index with $x\in D_j$; it reads the retained value $\xi(x)$ if $x$ lies in no block.
    Thus an assignment chosen at a node is shared by all leaves below it. In Lean,
    recursively: the pattern over $D_1,\dots,D_k$ is the join under the root block $D_1$ of two
    copies of the pattern over $D_2,\dots,D_k$. -/)]
def treeRead : (Bs : List (Finset X)) → Leaf Bs.length → X → Option (TreeVar Bs)
  | [] => fun _ _ => none
  | S :: Bs => joinRead S (treeRead Bs) (treeRead Bs)

end Sharing

/-! ## Read budgets -/

section Reads

@[blueprint "def:lift-read-budget"
  (statement := /-- \textbf{The read budget} of a tuple
    $\boldsymbol\lambda=(\lambda_j)_{j\in J}$ in a direction $s$, for read vectors
    $r_s(\lambda)\in\mathbb N$: $$R_s(\boldsymbol\lambda):=\sum_{j\in J}r_s(\lambda_j).$$ -/)]
def readBudget {Λ ι J : Type*} [Fintype J] (r : Λ → ι → ℕ) (lam : J → Λ) (s : ι) : ℕ :=
  ∑ j, r (lam j) s

end Reads

end Lift

end TC0SubExp
