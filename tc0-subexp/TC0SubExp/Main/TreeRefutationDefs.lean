import TC0SubExp.Sparsification.Defs
import TC0SubExp.Proof.BranchDefs

/-!
# From the leaves of the sparsification tree to the CNF: definitions

Definition module for `TC0SubExp.Main.TreeRefutation` (the proof-complexity content of Lemma
`lem:quantipz`: refutations of the leaves of the branching tree give a refutation of the CNF).

The branching tree of `TC0SubExp.Sparsification` lives over an abstract finite linearly ordered
type `L` of literals and treats a formula as a set of sets (`Finset (Finset L)`); the proof
system of `TC0SubExp.Defs.PTK` refutes a CNF given as a list of lists of literals
`Lit n = Fin n × Bool`. This file fixes the translation between the two.

* The literal types are related by a map `e : L → Lit n` (for the tree induction any map
  works) or by an equivalence `e : L ≃ Lit n` (for the translation of a CNF). No order is put
  on `Lit n` itself: `L` may be `Lex (Lit n)` with `e = ofLex`, or any other linearly ordered
  type with `2n` elements. No theorem depends on the order.
* `clauseOf e C`, `nodeCNF e G`: a clause (a finite set of literals) as a list of literals, and
  a node of the tree (a finite set of clauses) as a CNF. The order of the lists is the one of
  `Finset.toList`; all statements use list inclusion only, so the order is irrelevant.
* `famOfCNF e F`: the set system of a CNF (duplicate literals and duplicate clauses disappear).
* `litSat e σ`: an assignment of the variables as a predicate on the literals of `L`.
* `nodeAt k α G w`: the node reached from `G` by the branch word `w` (total version of `run`).
* `leafFactor`, `nodeCost`, `rootCost`: the explicit polynomials of the size bound, in the width
  bound `k` and a bound `M` on the number of clauses of a node; `nodeBound k m = 2^k m` is such
  a bound for a formula with `m` clauses of size at most `k`.
-/

namespace TC0SubExp.Sparsification

open Finset

/-! ## Clauses and nodes as lists -/

section Translate

variable {n : ℕ} {L : Type*}

/-- A set of literals as a clause (a list of literals of the CNF): the images of its elements,
in the order of `Finset.toList`. -/
@[blueprint "def:treeref-clause-of"
  (statement := /-- For a map $e$ from the literal type of the branching tree to the literals
    $x_i,\neg x_i$ of a CNF on $n$ variables, the \emph{clause} of a finite set $C$ of literals
    is the list of the $e(\ell)$, $\ell\in C$ (in a fixed order, which is irrelevant: all
    statements use list inclusion only). It has $|C|$ entries. -/)]
noncomputable def clauseOf (e : L → Lit n) (C : Finset L) : Clause n := C.toList.map e

/-- A node of the branching tree (a set of sets of literals) as a CNF: the list of the clauses
of its members, in the order of `Finset.toList`. -/
@[blueprint "def:treeref-node-cnf"
  (statement := /-- The \emph{CNF of a node} $\mathcal G$ of the branching tree (a finite set of
    finite sets of literals): the list of the clauses of the members of $\mathcal G$ (in a
    fixed order, which is irrelevant). It has $|\mathcal G|$ clauses, and its width is the
    maximal size of a member of $\mathcal G$. -/)]
noncomputable def nodeCNF (e : L → Lit n) (G : Finset (Finset L)) : CNF n :=
  G.toList.map (clauseOf e)

/-- The set system of a CNF: every clause becomes the set of its literals (transported along
`e`), and the CNF the set of these sets. Repeated literals and repeated clauses disappear. -/
@[blueprint "def:treeref-fam-of-cnf"
  (statement := /-- The \emph{set system} of a CNF $F$ on $n$ variables, for a bijection $e$
    between the literal type of the branching tree and the $2n$ literals $x_i,\neg x_i$: the
    set of the sets $\{e^{-1}(\ell):\ell\in C\}$ for the clauses $C$ of $F$. Repeated literals
    of a clause and repeated clauses are identified; complementary literals are kept. -/)]
def famOfCNF [DecidableEq L] (e : L ≃ Lit n) (F : CNF n) : Finset (Finset L) :=
  (F.map fun C => (C.map e.symm).toFinset).toFinset

/-- An assignment of the variables, as a predicate on the literals of `L`: the literal `x` is
true when the literal `e x` of the CNF is true under `σ`. -/
@[blueprint "def:treeref-lit-sat"
  (statement := /-- An assignment $\sigma$ of the variables $x_0,\dots,x_{n-1}$ induces a
    predicate on the literal type of the branching tree: $\ell$ is true if and only if the
    literal $e(\ell)$ is true under $\sigma$. (The tree itself is defined for arbitrary
    predicates on literals.) -/)]
def litSat (e : L → Lit n) (σ : Fin n → Bool) : L → Prop := fun x => Lit.eval σ (e x) = true

end Translate

/-! ## Nodes of the tree -/

section Node

variable {L : Type*} [Fintype L] [LinearOrder L]

/-- The node reached from `G` by the branch word `w`; the empty formula if the word leaves the
tree. -/
@[blueprint "def:treeref-node-at"
  (statement := /-- The node of the branching tree reached from $\mathcal G$ by the branch word
    $w$ (the empty formula, by convention, if $w$ leaves the tree; this value is never
    used). -/)]
def nodeAt (k α : ℕ) (G : Finset (Finset L)) (w : List Bool) : Finset (Finset L) :=
  (run k α G w).getD ∅

end Node

/-! ## The polynomials of the size bound -/

/-- A bound on the number of clauses of every node of the tree of a formula with `m` clauses of
size at most `k`: every clause of a node is a subset of a clause of the formula. -/
@[blueprint "def:treeref-node-bound"
  (statement := /-- $M(k,m):=2^k m$: a bound on the number of clauses of every node of the
    branching tree of a formula with $m$ clauses of size at most $k$ (every clause of a node is
    a subset of a clause of the formula). -/)]
def nodeBound (k m : ℕ) : ℕ := 2 ^ k * m

/-- The factor by which the refutation of a leaf grows when its clauses are moved from the
hypotheses to the antecedents: `6 ((2k+1) M + 1)²` for a leaf with at most `M` clauses of size
at most `k`. -/
@[blueprint "def:treeref-leaf-factor"
  (statement := /-- $P_{\rm leaf}(k,M):=6\bigl((2k+1)M+1\bigr)^2$: the factor by which the
    refutation of a leaf with at most $M$ clauses of width at most $k$ grows when its clauses
    are moved from the hypothesis sequents to antecedent formulas (the deduction theorem,
    applied once per leaf). -/)]
def leafFactor (k M : ℕ) : ℕ := 6 * ((2 * k + 1) * M + 1) ^ 2

/-- The additive overhead of one branching step at a node with at most `M` clauses of size at
most `k`: `8 ((2k+1)(2M+1) + 2)³`. -/
@[blueprint "def:treeref-node-cost"
  (statement := /-- $P_{\rm node}(k,M):=8\bigl((2k+1)(2M+1)+2\bigr)^3$: the additive overhead of
    the local branching lemma at an internal node with at most $M$ clauses of width at most
    $k$ (the node has size at most $(2k+1)M$, and its flower at most $M$ petals). -/)]
def nodeCost (k M : ℕ) : ℕ := 8 * ((2 * k + 1) * (2 * M + 1) + 2) ^ 3

/-- The additive overhead at the root: the at most `M` clauses of the root (of size at most `k`)
are derived from the clauses of the CNF (of width at most `w`) and cut:
`M (2w + 1 + 6 ((2k+1) M + 1))`. -/
@[blueprint "def:treeref-root-cost"
  (statement := /-- $P_{\rm root}(k,M,w):=M\bigl(2w+1+6((2k+1)M+1)\bigr)$: the additive
    overhead at the root, where the at most $M$ clause formulas of the root (of width at most
    $k$) are derived from the clause sequents of the CNF (of width at most $w$) and cut. -/)]
def rootCost (k M w : ℕ) : ℕ := M * (2 * w + 1 + 6 * ((2 * k + 1) * M + 1))

end TC0SubExp.Sparsification
