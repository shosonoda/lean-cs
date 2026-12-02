import TC0SubExp.Cert.Defs
import TC0SubExp.ToMathlib.FinEnum
import TC0SubExp.Tuple.Defs
import TC0SubExp.Defs.PTK

/-!
# The certified layer: representations as expressions of the certified calculus

Definition module (definitions only; the lemmas are in `TC0SubExp.Certified.Basic`, the
statements of the certificates in `TC0SubExp.Certified.Statements`, their validity in
`TC0SubExp.Certified.Valid` and the assembly in `TC0SubExp.Certified.Main`).

The semantic layer works with functions (`BlockProduct blk ι` has tables
`({v // blk v = j} → Bool) → ℤ`, a network has predicates as functions); the certified
calculus `TC0SubExp.Cert` works with expressions over lists of variables. This module contains
the translation.

## Conventions

* **Enumerations.** `Certified.enum α` is the enumeration of a finite type that is given by
  its instance `[FinEnum α]` (`FinEnum.toList α`, written next to `[Fintype α]` where both are
  needed): the order of the terms of a sum or of the factors of a product. The definitions and
  the statements of the layer take the instance as an argument and never choose one; for the
  semantic types without a computable enumeration (the orbits and the global index sets of an
  atlas, the records of a tuple) the statements quantify over the instances, and the existence
  proof of `Certified.network_lift_cert` supplies them by the scoped classical enumeration of
  `TC0SubExp.ToMathlib.FinEnum` (`open scoped TC0SubExp.Certified.ClassicalEnum`). The
  statements of the layer are existence statements, so the choice of the order is irrelevant.
* **Tables.** `Certified.tabOf xs φ` is the table term on the variable list `xs` of a function
  `φ` of total assignments; its value is `φ σ` as soon as `φ` only depends on the variables of
  `xs` (`Certified.eval_tabOf`).
* **Block products.** `F.toExpr = ∑_i u_i · ∏_j Tab_{f_{ij}}(X_j)`, of operation depth `3`
  (`F.termExpr i` is one term, `F.tabExpr i j` one table, `Layout.blockVars blk j` the variable
  list of the block `j`). `F.vecExpr j i` is the flat prefix product `v_j(X)_i` and
  `F.coordExpr B h` the scaled coordinate `c_{j,h} = (M_j v_j)_h` of a prefix basis.
* **Square sums.** `Certified.sqSumExpr S e = ∑_{a ∈ {0,1}^S} (e^{S ↦ a})²`, with the
  restriction of the calculus (`Cert.Expr.restrict`): the right-hand side of the adjacent-level
  identity of the square lifting. `Certified.descentHyps Ss hs` is the list of the judgements
  `h_i = ∑_a (h_{i+1}^{B_{i+1} ↦ a})²`.
* **Networks.** `N.targetExpr = (∏_u Tab_{f_u} · ∏_v Tab_{f_v}) · ∏_e Tab_{[x_e = y_e]}` is the
  expression of `P = Φ W` on the endpoint bits `E ⊕ E`; `N.constraintAtoms` are the atoms "the
  local predicate holds", "the two bits of the wire agree" (table atoms `Tab = 1`).
  `A.orbSumExpr w = ε · ∑_λ ∏_ω Tab_{A_{ω,λ_ω}}(X_ω)` is the right-hand side of `lem:orb`.
  `N.flatExpr A π w Bs dir = ∑_λ [[G_{Bs,λ}]]` is the flat sum of the representations of all
  tuples of one level (each in the direction `dir λ`): the proof side's definition of `H_i`.
* **CNF.** `Certified.clauseJ C` is the judgement `⟹ ℓ_1, …, ℓ_k` of a clause; its PTK sequent
  is the clause sequent, so a certified derivation of the empty judgement from
  `Certified.cnfHyps F` compiles to a PTK refutation of `F`.
* `Certified.certDepth = 16`: the operation depth of all certificates of the layer.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Cert

/-! ## Enumerations, tables of functions, square sums -/

namespace Certified

universe u

/-- The enumeration of a finite type given by its instance `[FinEnum α]`. -/
@[blueprint "def:certified-enum"
  (statement := /-- For a finite type $\alpha$ with an enumeration (an instance of
    \texttt{FinEnum}), $\mathrm{enum}(\alpha)$ is the list of all its elements without
    repetition that the instance gives (the order in which the terms of a sum or the factors
    of a product over $\alpha$ are written). -/)]
def enum (α : Type*) [FinEnum α] : List α := FinEnum.toList α

/-- The operation depth of every certified derivation of the layer. -/
@[blueprint "def:certified-depth"
  (statement := /-- $c_\ast:=16$: the bound for the operation depth of all certified
    derivations of the layer (Sections 3--6 of the paper). It does not depend on the network,
    on the atlas or on the number $r$ of lifting levels. The expressions that occur in the
    statements have operation depth at most $6$; the analysis of the derivations gives $11$;
    the value $16$ leaves a margin for the derived rules. -/)]
def certDepth : ℕ := 16

section Tables

variable {X : Type u} [DecidableEq X]

/-- The assignment of the variables of the list `xs` given by a list of truth values (and
`false` for the other variables). -/
@[blueprint "def:certified-assign-of"
  (statement := /-- For a list of variables $\mathbf x=(x_1,\dots,x_q)$ and
    $a\in\{0,1\}^q$, the assignment $\mathbf x\mapsto a$: the value of $x_i$ is $a_i$ (for the
    first occurrence of the variable in the list), and $0$ for the variables not in the
    list. -/)]
def assignOf (xs : List X) (a : List Bool) : X → Bool := fun v => (a[xs.idxOf v]?).getD false

/-- The table term of a function of assignments on a list of variables. -/
@[blueprint "def:certified-tab-of"
  (statement := /-- For a list of variables $\mathbf x$ and a function
    $\varphi\colon\{0,1\}^X\to\mathbb Z$: the table term
    $\mathrm{Tab}_{\varphi}(\mathbf x)$ with the table $a\mapsto\varphi(\mathbf x\mapsto a)$.
    If $\varphi$ only depends on the variables of $\mathbf x$, its value under $\sigma$ is
    $\varphi(\sigma)$. -/)]
def tabOf (xs : List X) (φ : (X → Bool) → ℤ) : Expr X := .tab xs fun a => φ (assignOf xs a)

/-- The sum of the squares of the `2 ^ |S|` restrictions of an expression to the assignments
of the variables of `S`. -/
@[blueprint "def:certified-sqsum"
  (statement := /-- For a finite set $S$ of variables and an expression $e$:
    $$\mathrm{SqSum}_S(e):=\sum\bigl((e^{S\mapsto a})\cdot(e^{S\mapsto a})\bigr)_{a\in\{0,1\}^S},$$
    the sum of the squares of the $2^{|S|}$ restrictions of $e$, in the enumeration of
    $\{0,1\}^S$ given by the instance (restriction of the certified
    calculus: the tables are re-tabulated on the same variables). Its value under $\sigma$ is
    $\sum_a\mathrm{eval}_{\sigma[S\mapsto a]}(e)^2$; its operation depth is
    $\mathrm{od}(e)+2$. (Paper: the right-hand side of
    $H_i(\xi)=\sum_{a\in\{0,1\}^{B_{i+1}}}H_{i+1}(\xi,a)^2$.) -/)]
noncomputable def sqSumExpr [FinEnum X] (S : Finset X) (e : Expr X) : Expr X :=
  .sum (((enum (S → Bool)).map fun a => e.restrict (Layout.fix S a)).map fun g => .mul g g)

/-- The adjacent-level judgements `h_i = SqSum_{B_{i+1}}(h_{i+1})` of a list of level
expressions `h_0, …, h_r` and descent blocks `B_1, …, B_r`. -/
@[blueprint "def:certified-descent-hyps"
  (statement := /-- For descent blocks $B_1,\dots,B_r$ and expressions $h_0,\dots,h_r$, the
    list of the \emph{adjacent-level judgements}
    $$\Rightarrow h_{i}=\mathrm{SqSum}_{B_{i+1}}(h_{i+1})\qquad(0\le i<r).$$ -/)]
noncomputable def descentHyps [FinEnum X] : List (Finset X) → List (Expr X) → List (Judgement X)
  | S :: Ss, h :: h' :: hs => ([] ⟹ᶜ [.eq h (sqSumExpr S h')]) :: descentHyps Ss (h' :: hs)
  | _, _ => []

end Tables

/-! ### Clauses as judgements -/

/-- The judgement `⟹ ℓ₁, …, ℓ_k` of a clause. -/
@[blueprint "def:certified-clause-judgement"
  (statement := /-- The \emph{judgement of a clause} $(\ell_1,\dots,\ell_k)$ is
    $\Rightarrow\ell_1,\dots,\ell_k$, with the literals as literal atoms. Its PTK sequent is
    the clause sequent. -/)]
def clauseJ {n : ℕ} (C : Clause n) : Judgement (Fin n) := [] ⟹ᶜ C.map fun l => Atom.lit l.1 l.2

/-- The judgements of the clauses of a CNF: the hypotheses of a certified refutation. -/
@[blueprint "def:certified-cnf-hyps"
  (statement := /-- The set of the judgements of the clauses of a CNF $F$: the hypotheses of
    a certified refutation of $F$ (a certified derivation of the empty judgement
    $\Rightarrow$). -/)]
def cnfHyps {n : ℕ} (F : CNF n) : Set (Judgement (Fin n)) := {J | ∃ C ∈ F, J = clauseJ C}

end Certified

/-! ## Block-product representations as expressions -/

namespace Layout

variable {X : Type*} [Fintype X] [FinEnum X] {L : ℕ}

/-- The list of the variables of a block of a layout. -/
@[blueprint "def:certified-block-vars"
  (statement := /-- The list of the variables of the block $X_j$ of a layout (in a fixed
    order, without repetition). -/)]
noncomputable def blockVars (blk : X → Fin L) (j : Fin L) : List X :=
  (Certified.enum X).filter fun v => blk v = j

end Layout

namespace BlockProduct

open Certified

universe u

variable {X : Type u} [Fintype X] [FinEnum X] [DecidableEq X] {L : ℕ} {blk : X → Fin L} {ι : Type*}

/-- The table term of the table `f_{ij}` of a representation. -/
@[blueprint "def:certified-bp-tab"
  (statement := /-- The table term $\mathrm{Tab}_{f_{ij}}(X_j)$ of the local factor $f_{ij}$
    of a block-product representation, on the list of the variables of the block $j$. Its
    value under $\sigma$ is $f_{ij}(\sigma|_{X_j})$; its size is
    $2^{|X_j|}(w(f_{ij})+2)$. -/)]
noncomputable def tabExpr (F : BlockProduct blk ι) (i : ι) (j : Fin L) : Expr X :=
  tabOf (Layout.blockVars blk j) fun x => F.tab i j (Layout.restr blk j x)

/-- The expression `u_i · ∏_j Tab_{f_{ij}}(X_j)` of one term of a representation. -/
@[blueprint "def:certified-bp-term"
  (statement := /-- The expression of the term $i$ of a block-product representation:
    $\underline{u_i}\cdot\prod\bigl(\mathrm{Tab}_{f_{ij}}(X_j)\bigr)_{j<L}$, of operation
    depth $2$. -/)]
noncomputable def termExpr (F : BlockProduct blk ι) (i : ι) : Expr X :=
  .mul (.const (F.coeff i)) (.prod ((List.finRange L).map fun j => F.tabExpr i j))

/-- The expression of a block-product representation: the sum of its terms. -/
@[blueprint "def:certified-bp-expr"
  (statement := /-- \textbf{The expression of a block-product representation.}
    $$[\![F]\!]:=\sum\Bigl(\underline{u_i}\cdot\prod\bigl(\mathrm{Tab}_{f_{ij}}(X_j)\bigr)_{j<L}
      \Bigr)_{i\in I},$$
    a sum over the terms of a constant times a product over the blocks of table terms: an
    expression of the certified calculus of operation depth $3$, of value $f(\sigma)$ and of
    size at most $4\,\mathrm{size}(F)+1$. (Paper: ``Equivalently
    $f=\sum_{i}u_i\prod_jf_{ij}$''; the bit formulas of $f$ are those of this
    expression.) -/)]
noncomputable def toExpr [Fintype ι] [FinEnum ι] (F : BlockProduct blk ι) : Expr X :=
  .sum ((enum ι).map F.termExpr)

/-- The flat prefix product `v_j(X)_i = ∏_{k<j} Tab_{f_{ik}}(X_k)`. -/
@[blueprint "def:certified-bp-vec"
  (statement := /-- The expression of the entry $i$ of the reachable vector of length $j$:
    the flat product $V_{j,i}:=\prod\bigl(\mathrm{Tab}_{f_{ik}}(X_k)\bigr)_{k<\min(j,L)}$, of
    operation depth $1$ (``all $v_j$ are independent flat products of the original entries,
    not recursive formula expansions''). -/)]
noncomputable def vecExpr (F : BlockProduct blk ι) (j : ℕ) (i : ι) : Expr X :=
  .prod (((List.finRange L).filter fun k : Fin L => (k : ℕ) < j).map fun k => F.tabExpr i k)

/-- The scaled coordinate `c_{j,h} = (M_j v_j)_h` of a prefix basis as an expression. -/
@[blueprint "def:certified-bp-coord"
  (statement := /-- The expression of the scaled coordinate $h$ of a prefix basis of length
    $j$: $C_{j,h}:=\sum\bigl(\underline{(M_j)_{h,i}}\cdot V_{j,i}\bigr)_{i\in I}$, of
    operation depth $3$ and of value $c_{j,h}(\sigma)=(M_jv_j(\sigma))_h$. -/)]
noncomputable def coordExpr [Fintype ι] [FinEnum ι] [DecidableEq ι] (F : BlockProduct blk ι) {j : ℕ}
    (B : F.PrefixBasis j) (h : Fin B.rank) : Expr X :=
  .sum ((enum ι).map fun i => .mul (.const (B.inv h i)) (F.vecExpr j i))

end BlockProduct

/-! ## The orbit-labelled decomposition as expressions -/

namespace Atlas

namespace Atlas

open Certified Kernel

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E] [FinEnum E] [DecidableEq E]

/-- The endpoint bits of the wires placed in an orbit. -/
@[blueprint "def:certified-orbit-vars"
  (statement := /-- The list $X_\omega$ of the endpoint bits of the wires placed in the cells
    of the orbit $\omega$: first the bits $x_e$, then the bits $y_e$. (Paper: ``$X_\omega$
    consists of the real endpoint bits in the orbit''; at most $2q_\omega$ bits.) -/)]
noncomputable def orbitVars (A : Atlas G d L) (ω : A.Orbit) : List (E ⊕ E) :=
  ((enum E).filter fun e => (A.place e).orbit = ω).map Sum.inl ++
    ((enum E).filter fun e => (A.place e).orbit = ω).map Sum.inr

/-- The table term of the coefficient `A_{ω,β}` of the tagged determinant of an orbit. -/
@[blueprint "def:certified-orbit-coeff"
  (statement := /-- The table term $\mathrm{Tab}_{A_{\omega,\beta}}(X_\omega)$ of the
    coefficient $A_{\omega,\beta}=[t^kz^\alpha]\det M_\omega(t,z)$ of the tagged determinant of
    the orbit $\omega$ (rows and columns labelled by the endpoint bits of the orbit, padded
    cells labelled $0$). -/)]
noncomputable def orbitCoeffExpr (A : Atlas G d L) (ω : A.Orbit)
    (β : ℕ × (Fin (A.orbitDim ω) → ℕ)) : Expr (E ⊕ E) :=
  tabOf (A.orbitVars ω) fun ξ =>
    tagCoeff (A.orbitDim ω) (A.rowLabel ω (endU ξ)) (A.colLabel ω (endV ξ)) β

/-- The product over the orbits `A_λ = ∏_ω A_{ω,λ_ω}` as an expression. -/
@[blueprint "def:certified-global-coeff"
  (statement := /-- The expression of $A_\lambda=\prod_\omega A_{\omega,\lambda_\omega}$: the
    product over the orbits of the table terms of the orbit coefficients, of operation depth
    $1$. -/)]
noncomputable def coeffExpr (A : Atlas G d L) [FinEnum A.Orbit] (lam : A.Index) : Expr (E ⊕ E) :=
  .prod ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (lam ω))

/-- The right-hand side `ε · ∑_{λ∈Λ} A_λ` of the orbit-labelled decomposition. -/
@[blueprint "def:certified-orb-sum"
  (statement := /-- The expression
    $\underline\varepsilon\cdot\sum\bigl(\prod_\omega\mathrm{Tab}_{A_{\omega,\lambda_\omega}}
    (X_\omega)\bigr)_{\lambda\in\Lambda}$ of the right-hand side of Lemma \texttt{lem:orb},
    for the index set $\Lambda$ of the cutoffs $w$, enumerated by the instances given for the
    orbits and for $\Lambda$; operation depth $3$. -/)]
noncomputable def orbSumExpr (A : Atlas G d L) [FinEnum A.Orbit] (w : A.Orbit → ℕ)
    [FinEnum (A.globalIndex w)] : Expr (E ⊕ E) :=
  .mul (.const A.globalSign) (.sum ((enum (A.globalIndex w)).map fun lam => A.coeffExpr lam.1))

end Atlas

end Atlas

/-! ## Networks as expressions -/

namespace Network

open Certified Kernel Atlas Lift

variable {U V E : Type*} {d L : ℕ}

section Target

variable [Fintype E] [FinEnum E] [DecidableEq E]

/-- The endpoint bits at a vertex `u : U`. -/
@[blueprint "def:certified-vars-u"
  (statement := /-- The list of the endpoint bits $x_e$ of the wires $e$ at a vertex
    $u\in U$. -/)]
noncomputable def varsU [DecidableEq U] (N : Network U V E) (u : U) : List (E ⊕ E) :=
  ((enum E).filter fun e => N.src e = u).map Sum.inl

/-- The endpoint bits at a vertex `v : V`. -/
@[blueprint "def:certified-vars-v"
  (statement := /-- The list of the endpoint bits $y_e$ of the wires $e$ at a vertex
    $v\in V$. -/)]
noncomputable def varsV [DecidableEq V] (N : Network U V E) (v : V) : List (E ⊕ E) :=
  ((enum E).filter fun e => N.tgt e = v).map Sum.inr

/-- The table term of the local predicate of a vertex `u : U`. -/
@[blueprint "def:certified-pred-u"
  (statement := /-- The table term $\mathrm{Tab}_{f_u}(X_u)$ of the local predicate of a
    vertex $u\in U$ (value $1$ if the predicate holds, $0$ otherwise), on the endpoint bits
    at $u$. -/)]
noncomputable def predUExpr [DecidableEq U] (N : Network U V E) (u : U) : Expr (E ⊕ E) :=
  tabOf (N.varsU u) fun ξ => if N.evalU u (endU ξ) then 1 else 0

/-- The table term of the local predicate of a vertex `v : V`. -/
@[blueprint "def:certified-pred-v"
  (statement := /-- The table term $\mathrm{Tab}_{f_v}(X_v)$ of the local predicate of a
    vertex $v\in V$, on the endpoint bits at $v$. -/)]
noncomputable def predVExpr [DecidableEq V] (N : Network U V E) (v : V) : Expr (E ⊕ E) :=
  tabOf (N.varsV v) fun ξ => if N.evalV v (endV ξ) then 1 else 0

/-- The table term `[x_e = y_e]` of a wire. -/
@[blueprint "def:certified-wire-tab"
  (statement := /-- The table term of the wire $e$ on its two endpoint bits: $1$ if
    $x_e=y_e$, and $0$ otherwise. -/)]
def wireTab (e : E) : Expr (E ⊕ E) :=
  tabOf [Sum.inl e, Sum.inr e] fun ξ => if ξ (Sum.inl e) = ξ (Sum.inr e) then 1 else 0

/-- The expression `∏_e [x_e = y_e]` of the wire-equality function `W`. -/
@[blueprint "def:certified-wire-expr"
  (statement := /-- The expression $\prod\bigl(\mathrm{Tab}_{[x_e=y_e]}(x_e,y_e)\bigr)_{e\in E}$
    of the wire-equality function $W$; operation depth $1$. -/)]
noncomputable def wireExpr (E : Type*) [Fintype E] [FinEnum E] [DecidableEq E] : Expr (E ⊕ E) :=
  .prod ((enum E).map wireTab)

variable [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [DecidableEq U] [DecidableEq V]

/-- The expression `∏_u Tab_{f_u} · ∏_v Tab_{f_v}` of `Φ`. -/
@[blueprint "def:certified-phi-expr"
  (statement := /-- The expression of $\Phi$: the product of the table terms of the local
    predicates of all vertices, first those of $U$, then those of $V$; operation depth
    $1$. -/)]
noncomputable def phiExpr (N : Network U V E) : Expr (E ⊕ E) :=
  .prod ((enum U).map N.predUExpr ++ (enum V).map N.predVExpr)

/-- The expression of the target function `P = Φ · W` on the endpoint bits. -/
@[blueprint "def:certified-target-expr"
  (statement := /-- \textbf{The expression of the target function.}
    $[\![P]\!]:=[\![\Phi]\!]\cdot[\![W]\!]$, of operation depth $2$ and of value $P(\xi)$. Its
    size is the description size of the network (all local truth tables are written
    out). -/)]
noncomputable def targetExpr (N : Network U V E) : Expr (E ⊕ E) :=
  .mul N.phiExpr (wireExpr E)

/-- The constraint atoms of a network: every local predicate holds and the two endpoint bits
of every wire agree. -/
@[blueprint "def:certified-constraint-atoms"
  (statement := /-- The \emph{constraint atoms} of a network: the atoms
    $\mathrm{Tab}_{f_u}(X_u)=\underline1$ ($u\in U$), $\mathrm{Tab}_{f_v}(X_v)=\underline1$
    ($v\in V$) and $\mathrm{Tab}_{[x_e=y_e]}(x_e,y_e)=\underline1$ ($e\in E$). They all hold
    under $\xi$ if and only if $\xi$ is a solution of the network. (Boolean conditions on a
    few variables are table atoms of the calculus.) -/)]
noncomputable def constraintAtoms (N : Network U V E) : List (Atom (E ⊕ E)) :=
  (enum U).map (fun u => Atom.eq (N.predUExpr u) (.const 1)) ++
    ((enum V).map (fun v => Atom.eq (N.predVExpr v) (.const 1)) ++
      (enum E).map (fun e => Atom.eq (wireTab e) (.const 1)))

end Target

section Levels

variable [Fintype U] [FinEnum U] [Fintype V] [FinEnum V] [Fintype E] [FinEnum E] [DecidableEq E]

/-- The flat sum of the representations of all tuples of one level, each in its direction:
the proof side's definition of the lifted function of that level. -/
@[blueprint "def:certified-flat-expr"
  (statement := /-- \textbf{The flat expression of a level.} For descent blocks
    $D_1,\dots,D_k$ (the blocks that remain to be summed), the index set $\Lambda$ of the
    cutoffs $w$ and a direction $s(\boldsymbol\lambda)$ for every tuple
    $\boldsymbol\lambda\in\Lambda^{2^k}$:
    $$\mathrm{Flat}:=\sum\bigl([\![R_{s(\boldsymbol\lambda)}(\boldsymbol\lambda)]\!]
      \bigr)_{\boldsymbol\lambda\in\Lambda^{2^k}},$$
    the sum of the expressions of the block-product representations of all tuple
    contractions, each in the layout of the physical blocks of its own direction. Operation
    depth $4$; the tuples and the records are enumerated by the instances given for them.
    (Paper, Lemma \texttt{lem:lift}: ``the definition of each $H_i$ in the proof is
    the flat sum on the right, not a recursive formula expansion''.) -/)]
noncomputable def flatExpr (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    (Bs : List (Finset (E ⊕ E))) [FinEnum (Tuple (A.globalIndex w) Bs.length)]
    (dir : Tuple (A.globalIndex w) Bs.length → Fin d)
    [∀ lam, FinEnum (A.tupleRecords (dir lam) fun p => (lam p).1)] :
    Expr (E ⊕ E) :=
  .sum ((enum (Tuple (A.globalIndex w) Bs.length)).map fun lam =>
    (N.tupleRep A π (dir lam) Bs (fun p => (lam p).1)).toExpr)

/-- The flat expressions of all levels `0, …, r` of a list of descent blocks. -/
@[blueprint "def:certified-flat-levels"
  (statement := /-- For descent blocks $B_1,\dots,B_r$ and a direction for every tuple of
    every length, the list $(\mathrm{Flat}_0,\dots,\mathrm{Flat}_r)$ of the flat expressions
    of the levels: $\mathrm{Flat}_i$ is the flat expression of the blocks
    $B_{i+1},\dots,B_r$. -/)]
noncomputable def flatLevels (N : Network U V E) (A : Atlas.Atlas N.toBigraph d L)
    (π : (D : ℕ) → Fin D → Finset (Pos D) → Equiv.Perm (Pos D)) (w : A.Orbit → ℕ)
    [∀ k, FinEnum (Tuple (A.globalIndex w) k)]
    (dir : (k : ℕ) → Tuple (A.globalIndex w) k → Fin d)
    [∀ k lam, FinEnum (A.tupleRecords (dir k lam) fun p => (lam p).1)] :
    List (Finset (E ⊕ E)) → List (Expr (E ⊕ E))
  | [] => [N.flatExpr A π w [] (dir 0)]
  | S :: Bs => N.flatExpr A π w (S :: Bs) (dir (Bs.length + 1)) :: flatLevels N A π w dir Bs

end Levels

end Network

end TC0SubExp
