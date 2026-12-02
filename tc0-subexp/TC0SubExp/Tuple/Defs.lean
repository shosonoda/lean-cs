import TC0SubExp.Kernel.GlobalDefs
import TC0SubExp.Lift.Defs
import TC0SubExp.BlockProduct.Defs

/-!
# Tuple networks of an incidence network: definitions

Definitions (and only definitions) that connect three parts of the library:

* the global decomposition of a Boolean incidence network over an atlas
  (`TC0SubExp.Kernel.GlobalDefs`: indices, records, block weights),
* the square lifting of an arbitrary decomposition `P = ∑_λ B_λ` (`TC0SubExp.Lift.Defs`:
  tuple functions, the squaring tree),
* block-product representations over a layout (`TC0SubExp.BlockProduct.Defs`).

They state the semantic content of Lemma `lem:terminal` and of Lemma `lem:tuple` (iii) of the
paper: the contracted function of a tuple network has an explicit integer block-product
representation in the physical blocks of *any* direction. The theorems are in
`TC0SubExp.Tuple.Terminal` (`T = 1`), `TC0SubExp.Tuple.Rep` (tuples), `TC0SubExp.Tuple.Count`
(number of terms, bits of a block, values), `TC0SubExp.Tuple.Weight` (the size of the
determinantal weights) and `TC0SubExp.Tuple.Cost` (the closed form of `eq:tuplecost`, the good
direction). Every definition is mirrored by a Python test script.

## Conventions

* **Variables.** The lifting setting needs one type of variables: `X := E ⊕ E`. The variable
  `Sum.inl e` is the endpoint bit `x_e` at the `U`-end of the wire `e`, `Sum.inr e` is the bit
  `y_e` at its `V`-end. An assignment `ξ : E ⊕ E → Bool` is the pair `(endU ξ, endV ξ)` of the
  kernel.
* **Layout.** For a direction `s` the layout is `A.physLayout s : E ⊕ E → Fin L`: the bit
  `x_e` lies in the block of the `s`-th letter of the word of the `U`-endpoint of `e`, the bit
  `y_e` in the block of the `s`-th letter of the word of its `V`-endpoint. This is the
  partition into the physical blocks `(s, g)` of `Atlas.blockBitsU`, `Atlas.blockBitsV`,
  `Atlas.blockAssign`.
* **Leaves.** `N.leaf A lam = ε · Φ · A_λ` with the global sign `ε` *inside* the leaf, so that
  `P = ∑_{λ ∈ Λ} B_λ` holds literally and the abstract lifting statements apply with the
  family `B`. (The paper absorbs `ε` in the determinants.) The leaves are defined for every
  `lam : A.Index`; the index set `Λ = A.globalIndex w` only enters in the decomposition of `P`
  and in the counts.
* **Tuples.** A tuple is `lam : Lift.Tuple A.Index k`, a labelling of the `T = 2 ^ k` leaves of
  the squaring tree; the descent blocks are a list `Bs` of finite sets of endpoint bits, as in
  `TC0SubExp.Lift.Defs`. They are unrelated to the physical blocks.
* **Signs of the row splitting.** As in the kernel, the representations depend on a family
  `π` of adapted row permutations (`Kernel.IsAdaptedFamily`); the statements hold for every
  such family.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Finset

/-! ## Assignments of the endpoint bits as functions on `E ⊕ E` -/

section Ends

variable {E : Type*}

@[blueprint "def:tuple-end-u"
  (statement := /-- For an assignment $\xi$ of the $2M$ endpoint bits, indexed by
    $E\sqcup E$: its part $x=(\xi_{\mathrm{inl}\,e})_{e\in E}$ on the $U$-endpoint bits. -/)]
def endU (ξ : E ⊕ E → Bool) : E → Bool := fun e => ξ (Sum.inl e)

@[blueprint "def:tuple-end-v"
  (statement := /-- For an assignment $\xi$ of the $2M$ endpoint bits, indexed by
    $E\sqcup E$: its part $y=(\xi_{\mathrm{inr}\,e})_{e\in E}$ on the $V$-endpoint bits. -/)]
def endV (ξ : E ⊕ E → Bool) : E → Bool := fun e => ξ (Sum.inr e)

end Ends

/-! ## The size of the determinantal weights -/

namespace Kernel

@[blueprint "def:tuple-norm-le"
  (statement := /-- \textbf{Coefficient norm.} For $f\in\mathbb Z[z_1,\dots,z_D][t]$ and
    $B\in\mathbb N$, the relation $\|f\|_1\le B$ is defined inductively: $\|0\|_1\le0$;
    $\|c\,t^kz^\alpha\|_1\le|c|$; $\|f\|_1\le a$ and $\|g\|_1\le b$ imply
    $\|f+g\|_1\le a+b$; and $\|f\|_1\le a\le b$ implies $\|f\|_1\le b$. It says that $f$
    is a sum of monomials whose coefficients have absolute values of sum at most $B$; then
    every coefficient of $f$ is bounded by $B$, and the relation is compatible with sums,
    products and determinants (Leibniz expansion). -/)]
inductive NormLE {D : ℕ} : Polynomial (MvPolynomial (Fin D) ℤ) → ℕ → Prop
  | zero : NormLE 0 0
  | monomial (k : ℕ) (α : Fin D →₀ ℕ) (c : ℤ) :
      NormLE (Polynomial.monomial k (MvPolynomial.monomial α c)) c.natAbs
  | add {f g : Polynomial (MvPolynomial (Fin D) ℤ)} {a b : ℕ} :
      NormLE f a → NormLE g b → NormLE (f + g) (a + b)
  | mono {f : Polynomial (MvPolynomial (Fin D) ℤ)} {a b : ℕ} :
      NormLE f a → a ≤ b → NormLE f b

@[blueprint "def:tuple-entry-norm"
  (statement := /-- \textbf{The entry norm} of the tagged pencil of an orbit with $D$ active
    directions:
    $$E_D:=\max\Bigl(1,\ \max_{0\le m\le D}\sum_{j=0}^{D}|g_j(m)|\Bigr),$$
    the largest sum of the absolute values of the coefficients of an entry polynomial
    $e_m(t)=\sum_jg_j(m)t^j$. It only depends on $D$ ($E_D=2^{\lceil D/2\rceil}$ for
    $D\le14$ by computation). -/)]
def entryNorm (D : ℕ) : ℕ :=
  max 1 ((Finset.range (D + 1)).sup fun m =>
    ∑ j ∈ Finset.range (D + 1), (layerCoeff D j m).natAbs)

@[blueprint "def:tuple-orbit-bound"
  (statement := /-- \textbf{The coefficient bound of an orbit} with $D$ active directions
    ($q=2^D$ cells): $\mathrm{ob}(D):=q!\,E_D^{\,q}$, the Leibniz bound for the coefficients
    of a determinant of size at most $q$ whose entries have coefficient norm at most
    $E_D$. -/)]
def orbitBound (D : ℕ) : ℕ := (2 ^ D).factorial * entryNorm D ^ 2 ^ D

end Kernel

/-! ## The layout of the physical blocks of a direction, lists of records of a tuple -/

namespace Atlas

namespace Atlas

open Kernel Lift

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ}

@[blueprint "def:tuple-weight-bound"
  (statement := /-- \textbf{The weight bound of an atlas}:
    $\mathrm{wb}:=\prod_\omega\mathrm{ob}(d_\omega)=\prod_\omega q_\omega!\,
    E_{d_\omega}^{\,q_\omega}$. It bounds every determinantal weight of a physical block, for
    all directions, indices, records and assignments. -/)]
def weightBound (A : Atlas G d L) : ℕ := ∏ ω : A.Orbit, orbitBound (A.orbitDim ω)

@[blueprint "def:tuple-phys-layout"
  (statement := /-- \textbf{The layout of the physical blocks of a direction.} For an atlas
    with words in $[L]^d$ and a direction $s\in[d]$, the layout
    $\mathrm{blk}_s:E\sqcup E\to[L]$ of the $2M$ endpoint bits: the bit $x_e$ at the $U$-end
    of the wire $e$ lies in the block of the letter $\ell_U(\mathrm{src}\,e)_s$, the bit $y_e$
    at its $V$-end in the block of the letter $\ell_V(\mathrm{tgt}\,e)_s$. The block of the
    letter $g$ is the physical block $(s,g)$. -/)]
def physLayout (A : Atlas G d L) (s : Fin d) : E ⊕ E → Fin L :=
  Sum.elim (fun e => A.labU (G.src e) s) (fun e => A.labV (G.tgt e) s)

@[blueprint "def:tuple-records"
  (statement := /-- \textbf{The records of a tuple} in a direction $s$: for a tuple
    $\boldsymbol\lambda=(\lambda_p)_p$ indexed by a finite set of copies, the families
    $\boldsymbol\rho=(\rho_p)_p$ of a record $\rho_p\in\mathrm{Rec}(s,\lambda_p)$ of every
    entry: $\mathrm{Rec}(s,\boldsymbol\lambda):=\prod_p\mathrm{Rec}(s,\lambda_p)$ (crossing
    rows, pins and allocations in every orbit of every copy). -/)]
def tupleRecords {J : Type*} [Fintype J] [DecidableEq J] (A : Atlas G d L) (s : Fin d)
    (lam : J → A.Index) : Finset (J → A.Record) :=
  Fintype.piFinset fun p => A.records s (lam p)

@[blueprint "def:tuple-summed-bits"
  (statement := /-- \textbf{The summed bits of a physical block.} For descent blocks
    $D_1,\dots,D_k$, a direction $s$ and a letter $g$: the number $n_g$ of the summed
    variables of the squaring tree whose original variable is an endpoint bit of the physical
    block $(s,g)$ (the summed copies of the bits of the block). -/)]
def summedBits [DecidableEq E] (A : Atlas G d L) (s : Fin d) (Bs : List (Finset (E ⊕ E)))
    (g : Fin L) : ℕ :=
  (Finset.univ.filter fun v : TreeVar Bs => A.physLayout s (treeOrig Bs v) = g).card

@[blueprint "def:tuple-summed-assign"
  (statement := /-- \textbf{The summed assignments of a physical block.} For descent blocks
    $D_1,\dots,D_k$ (finite sets of endpoint bits), a direction $s$ and a letter $g$: the set
    $Y_g$ of the assignments $y$ of the summed variables of the squaring tree with $y_v=0$
    unless the original variable of $v$ lies in the physical block $(s,g)$. There are
    $2^{n_g}$ of them, $n_g$ the number of summed copies of the bits of the block. -/)]
def summedAssign [DecidableEq E] (A : Atlas G d L) (s : Fin d) (Bs : List (Finset (E ⊕ E)))
    (g : Fin L) : Finset (TreeVar Bs → Bool) :=
  Fintype.piFinset fun v : TreeVar Bs =>
    if A.physLayout s (treeOrig Bs v) = g then (Finset.univ : Finset Bool) else {false}

@[blueprint "def:tuple-wires-pad"
  (statement := /-- \textbf{The padded number of wires}: $M^+:=M+cK^2$, with $M$ the number
    of wires, $K=L^d$ the number of words and $c$ the constant of a bounded atlas. It bounds
    the number $N$ of cells, and $L$ times the number of row (column) positions of every
    physical block. -/)]
def wiresPad [Fintype E] (_A : Atlas G d L) (c : ℕ) : ℕ := Fintype.card E + c * (L ^ d) ^ 2

@[blueprint "def:tuple-size-bound"
  (statement := /-- \textbf{The size bound of a tuple representation} (the explicit form of
    \texttt{eq:tuplecost}). For an atlas with words in $[L]^d$, $N$ cells and $\#\mathrm{orb}$
    orbits, a constant $c$, a depth $k$ ($T=2^k$) and a crossing budget $J$, with
    $\beta:=\lfloor2M^+/L\rfloor$:
    $$\mathrm{SB}(c,k,J):=2^{\,T\,\#\mathrm{orb}\,(d^2+3d)}\cdot
      \sum_{j\le J}\binom{TN}j2^j\cdot\bigl(1+L\,2^{\beta}\bigr)\cdot
      \bigl((T-1)\beta+T(8d+1)N+2\bigr).$$
    The four factors bound the number of allocations, the number of choices of crossing rows
    and pins, the number of table entries of a term, and the number of bits of an entry. -/)]
def tupleSizeBound [Fintype E] (A : Atlas G d L) (c k J : ℕ) : ℕ :=
  2 ^ (2 ^ k * A.numOrbits * (d ^ 2 + 3 * d))
    * (∑ j ∈ Finset.range (J + 1), (2 ^ k * A.numCells).choose j * 2 ^ j)
    * (1 + L * 2 ^ (2 * A.wiresPad c / L))
    * ((2 ^ k - 1) * (2 * A.wiresPad c / L) + 2 ^ k * ((8 * d + 1) * A.numCells) + 2)

@[blueprint "def:tuple-good-budget"
  (statement := /-- \textbf{The crossing budget of a good direction} for tuples of length
    $T=2^k$: $J_k:=\lfloor 2\,T\,N/\sqrt d\rfloor$ ($N$ the number of cells, $d$ the number
    of directions). -/)]
noncomputable def goodBudget (A : Atlas G d L) (k : ℕ) : ℕ :=
  ⌊2 * ((2 ^ k * A.numCells : ℕ) : ℝ) / Real.sqrt d⌋₊

end Atlas

end Atlas

/-! ## The network as an instance of the lifting setting -/

namespace Network

open Kernel Atlas Lift

variable {U V E : Type*} {d L : ℕ}

section Leaves

variable [Fintype U] [Fintype V] [Fintype E]

@[blueprint "def:tuple-target"
  (statement := /-- The target function of a network as a function of one assignment
    $\xi\in\{0,1\}^{E\sqcup E}$ of the $2M$ endpoint bits: $P(\xi):=\Phi(x,y)\,W(x,y)$ with
    $x,y$ the two parts of $\xi$. -/)]
def target (N : Network U V E) (ξ : E ⊕ E → Bool) : ℤ := N.P (endU ξ) (endV ξ)

@[blueprint "def:tuple-leaf"
  (statement := /-- \textbf{The leaf functions.} For an atlas of the network and an index
    $\lambda$,
    $$B_\lambda(\xi):=\varepsilon\,\Phi(\xi)\,A_\lambda(\xi),$$
    with the global sign $\varepsilon$ inside (the paper absorbs it in the determinants), so
    that $P=\sum_{\lambda\in\Lambda}B_\lambda$. -/)]
noncomputable def leaf (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L) (lam : A.Index)
    (ξ : E ⊕ E → Bool) : ℤ :=
  A.globalSign * (N.Phi (endU ξ) (endV ξ) * A.globalCoeff lam (endU ξ) (endV ξ))

@[blueprint "def:tuple-block-leaf"
  (statement := /-- \textbf{The block factors of a leaf.} For a direction $s$, an index
    $\lambda$, a record $\rho$ and a letter $g$:
    $$f_{\lambda,\rho,g}(\xi):=\Phi_{s,g}(\xi)\,\mathrm{wt}_{s,g}(\lambda,\rho;\xi),$$
    the local predicates of the physical block $(s,g)$ times its determinantal weight. For a
    record of $\lambda$ it only depends on the endpoint bits of the block. -/)]
noncomputable def blockLeaf (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index)
    (ρ : A.Record) (g : Fin L) (ξ : E ⊕ E → Bool) : ℤ :=
  N.blockPhi A s g (endU ξ) (endV ξ) * A.blockWeight π s g lam ρ (endU ξ) (endV ξ)

@[blueprint "def:tuple-terminal-rep"
  (statement := /-- \textbf{The terminal representation} ($T=1$). For a direction $s$ and an
    index $\lambda$: the block-product representation in the layout of the physical blocks of
    $s$ with one term for every record $\rho\in\mathrm{Rec}(s,\lambda)$, coefficient
    $\varepsilon\operatorname{sgn}(\rho)\in\{\pm1\}$ and tables
    $f_{\lambda,\rho,g}=\Phi_{s,g}\,\mathrm{wt}_{s,g}(\lambda,\rho)$, tabulated on the
    assignments of the block $g$. It represents $B_\lambda$; this is the paper's
    $G_{r,\lambda}$. -/)]
noncomputable def terminalRep (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d) (lam : A.Index) :
    BlockProduct (A.physLayout s) (A.records s lam) :=
  BlockProduct.ofFun (A.physLayout s) (fun ρ => A.globalSign * A.recordSign π s ρ.1)
    (fun ρ g => N.blockLeaf A π s lam ρ.1 g)

end Leaves

section Tuples

variable [Fintype U] [Fintype V] [Fintype E] [DecidableEq E]

@[blueprint "def:tuplenetwork"
  (statement := /-- \textbf{The contracted function of a tuple network.} For an atlas of
    the network, descent blocks $D_1,\dots,D_k$ (finite sets of endpoint bits) and a tuple
    $\boldsymbol\lambda=(\lambda_p)_p$ of $T=2^k$ indices, labelled by the leaves $p$ of the
    squaring tree:
    $$G_{[D_1,\dots,D_k],\boldsymbol\lambda}(\xi)
      =\sum_{y}\ \prod_{p}\varepsilon\,\Phi\,A_{\lambda_p}\big(\xi^{(p)}(\xi,y)\big),$$
    the product of $T$ copies of the network with the factors $B_{\lambda_p}=\varepsilon\Phi
    A_{\lambda_p}$, in which the copy $p$ reads a bit of $D_j$ from the assignment chosen at
    its ancestor of depth $j-1$ (shared by all copies below that ancestor and summed once) and
    the other bits from the retained assignment $\xi$. In Lean it is defined by the recursion
    \texttt{eq:parent}, \texttt{tupleFn}, with the leaves $B_\lambda$; the contraction form is
    a theorem of the lifting part. -/)]
noncomputable def tupleContraction (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length) : (E ⊕ E → Bool) → ℤ :=
  tupleFn (N.leaf A) Bs lam

@[blueprint "def:tuple-block"
  (statement := /-- \textbf{The block-local sums of a tuple.} For a direction $s$, descent
    blocks $D_1,\dots,D_k$, a tuple $\boldsymbol\lambda$, a family
    $\boldsymbol\rho=(\rho_p)_p$ of records and a letter $g$:
    $$S_g(\boldsymbol\lambda,\boldsymbol\rho;\xi):=\sum_{y\in Y_g}\ \prod_{p}
      f_{\lambda_p,\rho_p,g}\big(\xi^{(p)}(\xi,y)\big),$$
    the sum over the assignments of the summed copies of the bits of the physical block
    $(s,g)$ of the product over the copies of their block factors. It is a function of the
    retained bits of the block. -/)]
noncomputable def tupleBlock (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length)
    (ρ : Leaf Bs.length → A.Record) (g : Fin L) (ξ : E ⊕ E → Bool) : ℤ :=
  ∑ y ∈ A.summedAssign s Bs g,
    ∏ p, N.blockLeaf A π s (lam p) (ρ p) g (copyAssign (treeRead Bs p) ξ y)

@[blueprint "def:tuple-rep"
  (statement := /-- \textbf{The representation of a tuple contraction} in a direction $s$:
    the block-product representation in the layout of the physical blocks of $s$ with one
    term for every family $\boldsymbol\rho\in\prod_p\mathrm{Rec}(s,\lambda_p)$ of records of
    the leaves, coefficient $\prod_p\varepsilon\operatorname{sgn}(\rho_p)\in\{\pm1\}$ and
    tables $S_g(\boldsymbol\lambda,\boldsymbol\rho;\cdot)$, tabulated on the assignments of
    the block $g$. -/)]
noncomputable def tupleRep (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (s : Fin d)
    (Bs : List (Finset (E ⊕ E))) (lam : Tuple A.Index Bs.length) :
    BlockProduct (A.physLayout s) (A.tupleRecords s lam) :=
  BlockProduct.ofFun (A.physLayout s)
    (fun ρ => ∏ p, (A.globalSign * A.recordSign π s (ρ.1 p)))
    (fun ρ g => N.tupleBlock A π s Bs lam ρ.1 g)

end Tuples

end Network

end TC0SubExp
