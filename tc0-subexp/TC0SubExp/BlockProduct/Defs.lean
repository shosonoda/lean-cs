import Mathlib
import Architect

/-!
# Block-product representations: definitions

Definitions (and only definitions) for Section 4 of the sequel ("Integer common-layout and
two-layout identity certificates"): layouts, explicit integer block-product representations,
reachable vectors, restrictions, the operations in a common layout, prefix bases and the
transition test of the two-layout comparison. The theorems are in
`TC0SubExp.BlockProduct.Basic` (evaluation, restriction, operations, bounds),
`TC0SubExp.BlockProduct.Basis` (`lem:basis`, semantic part),
`TC0SubExp.BlockProduct.Common` (`thm:common`, semantic part) and
`TC0SubExp.BlockProduct.TwoLayout` (`thm:two`, semantic part).

## Representation

* **Layout.** The variables are the elements of a type `X`; an ordered partition
  `X = X_0 ⊔ … ⊔ X_{L-1}` is a map `blk : X → Fin L` (the block of every variable; empty
  blocks are allowed). The paper numbers the blocks `1, …, L`; here they are `0, …, L-1`.
* **Assignments.** A (total) assignment is `x : X → Bool`. A *prefix assignment* of length `j`
  (an assignment of the blocks `< j`) is represented by a total assignment of which only the
  values on the blocks `< j` are used; `Layout.mix blk j p x` is `p` on the blocks `< j` and `x`
  on the other blocks (the paper's `(p, X_{>j})`). A partial assignment is `ρ : X → Option Bool`
  and `Layout.override ρ x` is `x` overridden by `ρ`.
* **Representation.** `BlockProduct blk ι` consists of the coefficients `coeff : ι → ℤ` (the
  paper's `u`) and the truth tables `tab i j : ({v // blk v = j} → Bool) → ℤ` (the paper's
  `f_{ij}`), one for every term `i : ι` and block `j`. The index type `ι` of the terms is any
  type (finite where sums over the terms occur), not `Fin s`: the terms of the counting
  identity are indexed by pairs (index, record).
* **Reachable vectors.** `F.diag j x i` is the entry `f_{i,j}(x|_{X_j})` of the paper's
  `D_{j+1}(X_{j+1})` (and `1` for `j ≥ L`); `F.vec j x` is the paper's `v_j(X_{≤j})`, by the
  recursion `v_0 = 1`, `v_{j+1} = D_j v_j`; `F.eval x = ∑ i, coeff i * vec L x i` is `u^T v_L`.
  `F.covec j x i = coeff i * ∏_{k ≥ j} f_{ik}` is the row vector `u^T D_L ⋯ D_{j+1}`.
* **Operations.** A restriction keeps the layout and the type: the restricted tables are
  tables on the same blocks which do not depend on the fixed variables. Sums, differences,
  products, scalar multiples and finite sums of representations in the same layout are
  representations in that layout, with the index types `ι ⊕ κ`, `ι × κ`, `Σ k, ι k`.
* **Prefix bases.** `F.PrefixBasis j`: prefixes `pre h` (`h < rank`) and term indices `row k`
  (`k < rank`) such that the square matrix `C = (v_j(pre h)_{row k})_{k,h}` has a nonzero
  determinant and every reachable vector `v_j(x)` lies in the `ℚ`-span of the columns
  `v_j(pre h)`. Then `B.mat` is the paper's `B_j`, `B.den = det C` its `Δ_j`,
  `B.inv = adj(C) ∘ (row selection)` its `M_j` and `B.coord x = M_j v_j(x)` its `c_j`.
-/

namespace TC0SubExp

open Finset

/-! ## Layouts -/

namespace Layout

variable {X : Type*} {L : ℕ}

@[blueprint "def:bp-restr"
  (statement := /-- For a layout $\mathrm{blk}:X\to[L]$ (an ordered partition
    $X=X_0\sqcup\dots\sqcup X_{L-1}$ of the variables; empty blocks are allowed) and an
    assignment $x\in\{0,1\}^X$, the \emph{local assignment} $x|_{X_j}\in\{0,1\}^{X_j}$ of the
    block $j$. -/)]
def restr (blk : X → Fin L) (j : Fin L) (x : X → Bool) : {v : X // blk v = j} → Bool :=
  fun v => x v.1

@[blueprint "def:bp-extend"
  (statement := /-- The extension of a local assignment $a\in\{0,1\}^{X_j}$ to an assignment of
    all variables by the value $0$ outside the block $j$. -/)]
def extend (blk : X → Fin L) (j : Fin L) (a : {v : X // blk v = j} → Bool) : X → Bool :=
  fun v => if h : blk v = j then a ⟨v, h⟩ else false

@[blueprint "def:bp-mix"
  (statement := /-- For $j\in\mathbb N$ and assignments $p,x$, the assignment
    $(p_{<j},x_{\ge j})$: equal to $p$ on the blocks $<j$ and to $x$ on the blocks $\ge j$.
    A prefix assignment of length $j$ is represented by a total assignment $p$ of which only
    the blocks $<j$ are used; the paper's $g(p,X_{>j})$ is $g(\mathrm{mix}_j(p,x))$. -/)]
def mix (blk : X → Fin L) (j : ℕ) (p x : X → Bool) : X → Bool :=
  fun v => if (blk v : ℕ) < j then p v else x v

@[blueprint "def:bp-override"
  (statement := /-- For a partial assignment $\rho:X\to\{0,1,\ast\}$ and an assignment $x$, the
    assignment $x[\rho]$: $\rho(v)$ where $\rho$ is defined and $x_v$ elsewhere. -/)]
def override (ρ : X → Option Bool) (x : X → Bool) : X → Bool :=
  fun v => (ρ v).getD (x v)

@[blueprint "def:bp-prefix-assign"
  (statement := /-- The partial assignment that fixes the variables of the blocks $<j$ to
    their values in $p$ and leaves the other variables free. -/)]
def prefixAssign (blk : X → Fin L) (j : ℕ) (p : X → Bool) : X → Option Bool :=
  fun v => if (blk v : ℕ) < j then some (p v) else none

@[blueprint "def:bp-fix"
  (statement := /-- The partial assignment that fixes the variables of a finite set $S$ to
    the values $a\in\{0,1\}^S$ and leaves the other variables free. -/)]
def fix [DecidableEq X] (S : Finset X) (a : S → Bool) : X → Option Bool :=
  fun v => if h : v ∈ S then some (a ⟨v, h⟩) else none

@[blueprint "def:bp-cells"
  (statement := /-- The number of entries of one family of truth tables in the layout:
    $\mathrm{cells}:=\sum_{j<L}2^{|X_j|}$. -/)]
def cells [Fintype X] (blk : X → Fin L) : ℕ :=
  ∑ j : Fin L, 2 ^ Fintype.card {v : X // blk v = j}

end Layout

/-! ## Representations -/

@[blueprint "def:blockproduct"
  (statement := /-- \textbf{Explicit integer block-product representation.} For a layout
    $X=X_0\sqcup\dots\sqcup X_{L-1}$ and an index set $I$ of terms: coefficients $u\in\mathbb Z^I$
    and integer truth tables $f_{ij}:\{0,1\}^{X_j}\to\mathbb Z$ ($i\in I$, $j<L$). It represents
    $$f(X)=\sum_{i\in I}u_i\prod_{j<L}f_{ij}(X_j)=u^Tv_L(X),\qquad
      v_{j+1}(X_{\le j}):=D_j(X_j)\,v_j,\quad v_0:=\mathbf 1,\quad
      D_j(a):=\operatorname{diag}(f_{ij}(a))_{i\in I}.$$
    (Paper: blocks $1,\dots,L$ and $I=\{1,\dots,s\}$.) -/)]
structure BlockProduct {X : Type*} {L : ℕ} (blk : X → Fin L) (ι : Type*) where
  /-- The coefficients `u_i`. -/
  coeff : ι → ℤ
  /-- The truth tables `f_{ij}` on the local assignments of the block `j`. -/
  tab : ι → (j : Fin L) → ({v : X // blk v = j} → Bool) → ℤ

namespace BlockProduct

variable {X : Type*} {L : ℕ} {blk : X → Fin L} {ι κ : Type*}

@[blueprint "def:bp-diag"
  (statement := /-- The diagonal of $D_j(X_j)$ at an assignment $x$:
    $D_j(x)_{ii}=f_{ij}(x|_{X_j})$ for $j<L$, and $1$ for $j\ge L$ (no block). -/)]
def diag (F : BlockProduct blk ι) (j : ℕ) (x : X → Bool) (i : ι) : ℤ :=
  if h : j < L then F.tab i ⟨j, h⟩ (Layout.restr blk ⟨j, h⟩ x) else 1

@[blueprint "def:bp-vec"
  (statement := /-- \textbf{Reachable vectors.} $v_0(x):=\mathbf 1$ and
    $v_{j+1}(x):=D_j(x)\,v_j(x)$, so that $v_j(x)_i=\prod_{k<\min(j,L)}f_{ik}(x|_{X_k})$ only
    depends on the prefix $x_{<j}$ of $x$. The reachable vectors of length $j$ are the
    $v_j(x)$, $x\in\{0,1\}^X$. -/)]
def vec (F : BlockProduct blk ι) : ℕ → (X → Bool) → ι → ℤ
  | 0, _, _ => 1
  | j + 1, x, i => F.diag j x i * F.vec j x i

@[blueprint "def:bp-covec"
  (statement := /-- The row vector $w_j(x):=u^TD_{L-1}(x)\cdots D_j(x)$:
    $w_j(x)_i=u_i\prod_{j\le k<L}f_{ik}(x|_{X_k})$. It only depends on the suffix $x_{\ge j}$,
    and $f(x)=w_j(x)\,v_j(x)$ for every $j$. -/)]
def covec (F : BlockProduct blk ι) (j : ℕ) (x : X → Bool) (i : ι) : ℤ :=
  F.coeff i * ∏ k ∈ univ.filter (fun k : Fin L => j ≤ (k : ℕ)), F.tab i k (Layout.restr blk k x)

@[blueprint "def:bp-eval"
  (statement := /-- The function represented by a block-product representation:
    $f(x):=u^Tv_L(x)=\sum_iu_i\,v_L(x)_i$. -/)]
def eval [Fintype ι] (F : BlockProduct blk ι) (x : X → Bool) : ℤ :=
  ∑ i, F.coeff i * F.vec L x i

/-! ### Restriction and the operations in a common layout -/

@[blueprint "def:bp-restrict"
  (statement := /-- \textbf{Restriction} $f^\rho$ of a representation by a partial assignment
    $\rho$: the same coefficients and the re-tabulated local factors
    $f^\rho_{ij}(a):=f_{ij}(a[\rho])$, as tables on the same block $X_j$ which do not depend on
    the variables fixed by $\rho$. The layout is unchanged. (Paper: the tables are tabulated on
    the remaining variables of the block; here the fixed variables are kept as dummy
    variables, so that all restrictions have the same layout.) -/)]
def restrict (F : BlockProduct blk ι) (ρ : X → Option Bool) : BlockProduct blk ι where
  coeff := F.coeff
  tab i j a := F.tab i j fun v => (ρ v.1).getD (a v)

@[blueprint "def:bp-smul"
  (statement := /-- The scalar multiple $c\cdot f$: the coefficients are multiplied by
    $c\in\mathbb Z$, the tables are unchanged. -/)]
def smul (c : ℤ) (F : BlockProduct blk ι) : BlockProduct blk ι where
  coeff i := c * F.coeff i
  tab := F.tab

@[blueprint "def:bp-neg"
  (statement := /-- The negative $-f$: the coefficients are negated. -/)]
def neg (F : BlockProduct blk ι) : BlockProduct blk ι := smul (-1) F

@[blueprint "def:bp-add"
  (statement := /-- The sum $f+g$ of two representations in the same layout: the disjoint
    union of the lists of terms (index set $I\sqcup I'$). -/)]
def add (F : BlockProduct blk ι) (G : BlockProduct blk κ) : BlockProduct blk (ι ⊕ κ) where
  coeff := Sum.elim F.coeff G.coeff
  tab := Sum.elim F.tab G.tab

@[blueprint "def:bp-sub"
  (statement := /-- The difference $f-g$ of two representations in the same layout:
    $f+(-g)$. -/)]
def sub (F : BlockProduct blk ι) (G : BlockProduct blk κ) : BlockProduct blk (ι ⊕ κ) :=
  F.add G.neg

@[blueprint "def:bp-mul"
  (statement := /-- The product $f\cdot g$ of two representations in the same layout: index
    set $I\times I'$, coefficients $u_iu'_{i'}$ and tables $f_{ij}\cdot g_{i'j}$. -/)]
def mul (F : BlockProduct blk ι) (G : BlockProduct blk κ) : BlockProduct blk (ι × κ) where
  coeff p := F.coeff p.1 * G.coeff p.2
  tab p j a := F.tab p.1 j a * G.tab p.2 j a

@[blueprint "def:bp-sigma"
  (statement := /-- The sum $\sum_{k\in K}f_k$ of a family of representations in the same
    layout: the disjoint union of the lists of terms (index set $\bigsqcup_kI_k$). A sum over
    $2^q$ restrictions is of this form. -/)]
def sigma {κ : Type*} {ι : κ → Type*} (F : (k : κ) → BlockProduct blk (ι k)) :
    BlockProduct blk (Σ k, ι k) where
  coeff p := (F p.1).coeff p.2
  tab p := (F p.1).tab p.2

@[blueprint "def:bp-const"
  (statement := /-- The constant function $c\in\mathbb Z$ as a representation with one term:
    coefficient $c$ and all tables equal to $1$. -/)]
def const (blk : X → Fin L) (c : ℤ) : BlockProduct blk Unit where
  coeff _ := c
  tab _ _ _ := 1

@[blueprint "def:bp-of-fun"
  (statement := /-- The representation with coefficients $u$ whose table $f_{ij}$ is the
    tabulation $a\mapsto\varphi_{ij}(a,0)$ of a function $\varphi_{ij}$ of all the variables
    on the local assignments of the block $j$ (extended by $0$). If every $\varphi_{ij}$ only
    depends on the variables of the block $j$, it represents
    $\sum_iu_i\prod_j\varphi_{ij}$. -/)]
def ofFun (blk : X → Fin L) (u : ι → ℤ) (φ : ι → Fin L → (X → Bool) → ℤ) :
    BlockProduct blk ι where
  coeff := u
  tab i j a := φ i j (Layout.extend blk j a)

@[blueprint "def:bp-sum-restrict"
  (statement := /-- The sum $\sum_{a\in\{0,1\}^S}f^{S\mapsto a}$ of the $2^{|S|}$ restrictions
    of a representation to the assignments of a finite set $S$ of variables: a representation
    in the same layout with $2^{|S|}s$ terms (``a sum over $2^q$ restrictions costs that
    factor''). It represents $x\mapsto\sum_af(x[S\mapsto a])$; with $f=g_1g_2$ this is the
    right-hand side of the parent identity of the square lifting. -/)]
def sumRestrict [DecidableEq X] (F : BlockProduct blk ι) (S : Finset X) :
    BlockProduct blk (Σ _ : S → Bool, ι) :=
  sigma fun a : S → Bool => F.restrict (Layout.fix S a)

/-! ### Size -/

@[blueprint "def:bp-tab-bound"
  (statement := /-- A bound $T$ for the table entries: $|f_{ij}(a)|\le T$ for all $i,j,a$. -/)]
def TabBound (F : BlockProduct blk ι) (T : ℤ) : Prop :=
  ∀ i j a, |F.tab i j a| ≤ T

@[blueprint "def:bp-coeff-bound"
  (statement := /-- A bound $U$ for the coefficients: $|u_i|\le U$ for all $i$. -/)]
def CoeffBound (F : BlockProduct blk ι) (U : ℤ) : Prop :=
  ∀ i, |F.coeff i| ≤ U

@[blueprint "def:bp-width"
  (statement := /-- The \emph{width} of a representation: the least $B$ such that all
    coefficients and all table entries satisfy $|c|<2^B$ (the number of magnitude bits of the
    integer interfaces that hold them). -/)]
def width [Fintype X] [DecidableEq X] [Fintype ι] (F : BlockProduct blk ι) : ℕ :=
  max (univ.sup fun i => (F.coeff i).natAbs.size)
    (univ.sup fun i => univ.sup fun j => univ.sup fun a => (F.tab i j a).natAbs.size)

@[blueprint "def:bp-size"
  (statement := /-- The \emph{explicit size} of a representation with $s$ terms and width $B$
    in a layout with $\mathrm{cells}=\sum_j2^{|X_j|}$: the number of bits
    $$\mathrm{size}:=s\,(1+\mathrm{cells})\,(B+1)$$
    of its $s$ coefficients and $s\cdot\mathrm{cells}$ table entries, each written with a sign
    bit and $B$ magnitude bits. (Paper: ``the size parameter includes all tables, constants and
    variable indices''; padding all integers to the common width changes the size at most
    quadratically.) -/)]
def size [Fintype X] [DecidableEq X] [Fintype ι] (F : BlockProduct blk ι) : ℕ :=
  Fintype.card ι * (1 + Layout.cells blk) * (F.width + 1)

/-! ## Prefix bases -/

@[blueprint "def:bp-prefix-basis"
  (statement := /-- \textbf{Prefix basis} of length $j$ of a representation: prefixes
    $p_{j,h}$ and term indices $i_k$ ($h,k<r$) such that
    \begin{enumerate}
    \item the square matrix $C_j:=\bigl(v_j(p_{j,h})_{i_k}\bigr)_{k,h<r}$ has
      $\det C_j\ne0$;
    \item every reachable vector $v_j(x)$ lies in the $\mathbb Q$-span of the columns
      $v_j(p_{j,0}),\dots,v_j(p_{j,r-1})$.
    \end{enumerate}
    Equivalently: the columns of $B_j:=(v_j(p_{j,h}))_h$ are a basis of the $\mathbb Q$-span of
    the reachable vectors of length $j$, and the rows $i_k$ of $B_j$ are independent. -/)]
structure PrefixBasis (F : BlockProduct blk ι) (j : ℕ) where
  /-- The number `r` of basis prefixes. -/
  rank : ℕ
  /-- The basis prefixes `p_{j,h}` (total assignments; only the blocks `< j` matter). -/
  pre : Fin rank → X → Bool
  /-- The selected rows `i_k`. -/
  row : Fin rank → ι
  /-- The selected square matrix is invertible over `ℚ`. -/
  det_ne_zero : (Matrix.of fun k h : Fin rank => F.vec j (pre h) (row k)).det ≠ 0
  /-- Every reachable vector is a rational combination of the columns. -/
  mem_span : ∀ x : X → Bool, (fun i => (F.vec j x i : ℚ)) ∈
    Submodule.span ℚ (Set.range fun (h : Fin rank) (i : ι) => (F.vec j (pre h) i : ℚ))

namespace PrefixBasis

variable {F : BlockProduct blk ι} {j : ℕ}

@[blueprint "def:bp-basis-mat"
  (statement := /-- The matrix $B_j\in\mathbb Z^{I\times r}$ of a prefix basis: its columns are
    the reachable vectors $v_j(p_{j,h})$. -/)]
def mat (B : F.PrefixBasis j) : Matrix ι (Fin B.rank) ℤ :=
  Matrix.of fun i h => F.vec j (B.pre h) i

@[blueprint "def:bp-basis-sq"
  (statement := /-- The square matrix $C_j\in\mathbb Z^{r\times r}$ of a prefix basis: the
    selected rows of $B_j$, $C_j=\bigl(v_j(p_{j,h})_{i_k}\bigr)_{k,h}$. -/)]
def sq (B : F.PrefixBasis j) : Matrix (Fin B.rank) (Fin B.rank) ℤ :=
  Matrix.of fun k h => F.vec j (B.pre h) (B.row k)

@[blueprint "def:bp-basis-den"
  (statement := /-- The denominator $\Delta_j:=\det C_j\ne0$ of a prefix basis. -/)]
def den (B : F.PrefixBasis j) : ℤ := B.sq.det

@[blueprint "def:bp-basis-inv"
  (statement := /-- The integer matrix $M_j\in\mathbb Z^{r\times I}$ of a prefix basis: the
    adjugate of $C_j$ composed with the selection of the rows,
    $(M_j)_{h,i}:=\sum_{k:\,i_k=i}\operatorname{adj}(C_j)_{h,k}$. It satisfies
    $M_jB_j=\Delta_jI$. -/)]
def inv [DecidableEq ι] (B : F.PrefixBasis j) : Matrix (Fin B.rank) ι ℤ :=
  Matrix.of fun h i => ∑ k : Fin B.rank, if B.row k = i then B.sq.adjugate h k else 0

@[blueprint "def:bp-basis-coord"
  (statement := /-- The scaled coordinates $c_j(x):=M_jv_j(x)\in\mathbb Z^r$ of the reachable
    vector $v_j(x)$ in a prefix basis: $\Delta_jv_j(x)=B_jc_j(x)$. -/)]
def coord [Fintype ι] [DecidableEq ι] (B : F.PrefixBasis j) (x : X → Bool) : Fin B.rank → ℤ :=
  B.inv.mulVec (F.vec j x)

end PrefixBasis

/-! ## The two-layout test -/

@[blueprint "def:bp-transition-test"
  (statement := /-- \textbf{Transition test} of level $j$ for a function
    $g:\{0,1\}^X\to\mathbb Z$, a representation with prefix bases $B_j$ (length $j$) and
    $B_{j+1}$ (length $j+1$): for every basis prefix $p_{j,k}$ and every assignment $x$
    (of which the block $j$ is the paper's $a$ and the blocks $>j$ its suffix $z$),
    $$\Delta_{j+1}\,g(p_{j,k},x_{\ge j})=\sum_h\bigl(M_{j+1}D_j(x)B_j\bigr)_{hk}\,
      g(p_{j+1,h},x_{>j}).$$
    (Paper: equation \texttt{eq:transition}, with the blocks numbered from $1$.) -/)]
def TransitionTest [Fintype ι] [DecidableEq ι] (F : BlockProduct blk ι) {j : ℕ}
    (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) (g : (X → Bool) → ℤ) : Prop :=
  ∀ (k : Fin B.rank) (x : X → Bool),
    B'.den * g (Layout.mix blk j (B.pre k) x)
      = ∑ h, (B'.inv * (Matrix.diagonal (F.diag j x) * B.mat)) h k
          * g (Layout.mix blk (j + 1) (B'.pre h) x)

@[blueprint "def:bp-trans-diff"
  (statement := /-- \textbf{The transition test as a zero test in the layout of $g$.} Let $g$
    be given by a representation $G$ in any layout of the same variables. For a basis prefix
    $p_{j,k}$ and an assignment $y$ (of which only the block $j$, the paper's $a$, matters),
    the representation, in the layout of $G$,
    $$\Delta_{j+1}\,G^{(p_{j,k},\,y_j)}-\sum_h\bigl(M_{j+1}D_j(y)B_j\bigr)_{hk}\,
      G^{p_{j+1,h}}$$
    of the difference of the two sides of the transition test as functions of the suffix:
    restrictions of $G$ to prefixes of length $j+1$ of the layout of $f$, scalar multiples and
    a sum over $h$. It has $(1+r_{j+1})\,s_G$ terms. -/)]
def transDiff [Fintype ι] [DecidableEq ι] (F : BlockProduct blk ι) {j : ℕ}
    (B : F.PrefixBasis j) (B' : F.PrefixBasis (j + 1)) {L' : ℕ} {blk' : X → Fin L'}
    (G : BlockProduct blk' κ) (k : Fin B.rank) (y : X → Bool) :
    BlockProduct blk' (κ ⊕ (Σ _ : Fin B'.rank, κ)) :=
  (smul B'.den
      (G.restrict (Layout.prefixAssign blk (j + 1) (Layout.mix blk j (B.pre k) y)))).sub
    (sigma fun h : Fin B'.rank =>
      smul ((B'.inv * (Matrix.diagonal (F.diag j y) * B.mat)) h k)
        (G.restrict (Layout.prefixAssign blk (j + 1) (B'.pre h))))

@[blueprint "def:bp-nested"
  (statement := /-- A family of prefix bases $(B_j)_{j\in\mathbb N}$ is \emph{nested} if every
    basis prefix of length $j+1$ extends a basis prefix of length $j$:
    $p_{j+1,h}=(p_{j,k},a)$ on the blocks $\le j$ for some $k$ and some assignment $a$ of the
    block $j$ (the columns of $B_{j+1}$ are chosen among the columns of the matrices
    $D_j(a)B_j$, as in the paper's construction). -/)]
def Nested (F : BlockProduct blk ι) (B : (j : ℕ) → F.PrefixBasis j) : Prop :=
  ∀ (j : ℕ) (h : Fin (B (j + 1)).rank), ∃ (k : Fin (B j).rank) (x : X → Bool),
    (B (j + 1)).pre h = Layout.mix blk j ((B j).pre k) x

end BlockProduct

end TC0SubExp
