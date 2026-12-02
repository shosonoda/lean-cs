import TC0SubExp.Atlas.Defs
import TC0SubExp.Defs.CNF

/-!
# Boolean incidence networks

Definition module: the bounded-degree Boolean incidence network of the paper (Definition
"Incidence network" of the sequel; Definition 2.1 of the companion), its functions `Φ`, `W`,
`P = Φ W`, its number of solutions, and the incidence network of a CNF. The statements about
these objects are in `TC0SubExp.Kernel.Global`.

## Conventions

* The underlying bipartite multigraph is `TC0SubExp.Atlas.Bigraph U V E` (two maps
  `src : E → U`, `tgt : E → V`); a network *extends* it, so that an atlas of the network `N` is
  an `Atlas N.toBigraph d L`. The number of wires is `M = Fintype.card E`, the maximum degree
  is `Bigraph.MaxDegLE`.
* Every wire `e` has two independent endpoint bits: `x e` at its `U`-end and `y e` at its
  `V`-end. An assignment `X` of the `2M` endpoint bits is a pair `x y : E → Bool`. (The paper
  does not say which end carries `x`; in the determinants the `x`'s label rows and the `y`'s
  label columns.)
* The local predicate of a vertex is a Boolean function of the bits at that vertex *only*:
  `predU u : ({e // src e = u} → Bool) → Bool`. Locality holds by construction; no truth table
  and no arity bound is part of the structure (the degree bound is a hypothesis of the
  theorems that need it).
* Dummy labels are not part of the network: they only appear when an atlas is chosen
  (`TC0SubExp.Kernel.GlobalDefs`), where the row and the column of a padded cell are labelled
  `false`.
* `Network.numSolutions` is the paper's `∑_X Φ(X) W(X)` (the companion's `Z_G`), a sum over all
  `2^{2M}` assignments; `Network.numSolutions_eq_card` identifies it with the number of
  assignments `z : E → Bool` of one bit per wire that satisfy all the local predicates.
-/

namespace TC0SubExp

open Finset

@[blueprint "def:network"
  (statement := /-- A \emph{Boolean incidence network} consists of a finite bipartite
    multigraph $G=(U,V,E)$ (maps $\mathrm{src}:E\to U$, $\mathrm{tgt}:E\to V$; $M:=|E|$ wires)
    and, for every vertex, a local Boolean predicate on the endpoint bits at that vertex:
    $f_u:\{0,1\}^{\{e:\ \mathrm{src}\,e=u\}}\to\{0,1\}$ for $u\in U$ and
    $f_v:\{0,1\}^{\{e:\ \mathrm{tgt}\,e=v\}}\to\{0,1\}$ for $v\in V$. Every wire $e$ has two
    independent endpoint bits, $x_e$ at its $U$-end and $y_e$ at its $V$-end; an assignment
    $X=(x,y)$ gives a value to these $2M$ bits. -/)]
structure Network (U V E : Type*) extends Atlas.Bigraph U V E where
  /-- The local predicate of a vertex `u : U`, a function of the bits `x e`, `src e = u`. -/
  predU : (u : U) → ({e : E // src e = u} → Bool) → Bool
  /-- The local predicate of a vertex `v : V`, a function of the bits `y e`, `tgt e = v`. -/
  predV : (v : V) → ({e : E // tgt e = v} → Bool) → Bool

namespace Network

variable {U V E : Type*}

@[blueprint "def:network-wires"
  (statement := /-- $M:=|E|$ is the number of wires (incidences) of a network. -/)]
def numWires [Fintype E] (_N : Network U V E) : ℕ := Fintype.card E

@[blueprint "def:network-maxdeg"
  (statement := /-- A network has \emph{maximum degree at most} $\Delta$ if every vertex of
    its bipartite multigraph has at most $\Delta$ wires. -/)]
def MaxDegLE [Fintype E] [DecidableEq U] [DecidableEq V] (N : Network U V E) (Δ : ℕ) : Prop :=
  N.toBigraph.MaxDegLE Δ

@[blueprint "def:network-eval-u"
  (statement := /-- The value $f_u(X_u)$ of the local predicate of $u\in U$ at an assignment
    $x$ of the $U$-endpoint bits: the predicate applied to the restriction of $x$ to the wires
    at $u$. -/)]
def evalU (N : Network U V E) (u : U) (x : E → Bool) : Bool := N.predU u fun e => x e

@[blueprint "def:network-eval-v"
  (statement := /-- The value $f_v(X_v)$ of the local predicate of $v\in V$ at an assignment
    $y$ of the $V$-endpoint bits. -/)]
def evalV (N : Network U V E) (v : V) (y : E → Bool) : Bool := N.predV v fun e => y e

@[blueprint "def:network-phi"
  (statement := /-- The product of the local predicate indicators,
    $$\Phi(X):=\prod_{u\in U}f_u(X_u)\cdot\prod_{v\in V}f_v(X_v)\in\{0,1\}\subseteq\mathbb Z,
      \qquad X=(x,y).$$ -/)]
def Phi [Fintype U] [Fintype V] (N : Network U V E) (x y : E → Bool) : ℤ :=
  (∏ u, if N.evalU u x then 1 else 0) * ∏ v, if N.evalV v y then 1 else 0

end Network

@[blueprint "def:network-wire-eq"
  (statement := /-- The \emph{wire-equality function}
    $$W(X):=\prod_{e\in E}[x_e=y_e]\in\{0,1\}\subseteq\mathbb Z,\qquad X=(x,y),$$
    where $[\cdot]$ is the $0/1$ indicator. -/)]
def wireEq {E : Type*} [Fintype E] (x y : E → Bool) : ℤ := ∏ e, if x e = y e then 1 else 0

namespace Network

variable {U V E : Type*}

@[blueprint "def:network-target"
  (statement := /-- $P(X):=\Phi(X)\,W(X)$: the indicator that all the local predicates hold
    and the two endpoint bits of every wire agree. -/)]
def P [Fintype U] [Fintype V] [Fintype E] (N : Network U V E) (x y : E → Bool) : ℤ :=
  N.Phi x y * wireEq x y

@[blueprint "def:network-solutions"
  (statement := /-- The \emph{number of solutions} of a network,
    $$Z:=\sum_{X}\Phi(X)\,W(X)=\sum_{x\in\{0,1\}^E}\ \sum_{y\in\{0,1\}^E}\Phi(x,y)\,W(x,y)
      \in\mathbb Z,$$
    the sum over all the $2^{2M}$ assignments of the endpoint bits (the companion's
    $Z_G$). -/)]
def numSolutions [Fintype U] [Fintype V] [Fintype E] [DecidableEq E] (N : Network U V E) : ℤ :=
  ∑ x : E → Bool, ∑ y : E → Bool, N.Phi x y * wireEq x y

@[blueprint "def:network-solution-set"
  (statement := /-- The set of the \emph{solutions} of a network: the assignments
    $z\in\{0,1\}^E$ of one bit to every wire (the common value of its two endpoint bits) such
    that every local predicate holds. -/)]
def solutions [Fintype U] [Fintype V] [Fintype E] [DecidableEq E] (N : Network U V E) :
    Finset (E → Bool) :=
  univ.filter fun z => (∀ u, N.evalU u z = true) ∧ ∀ v, N.evalV v z = true

end Network

/-! ## The incidence network of a CNF -/

section CNF

variable {n : ℕ}

@[blueprint "def:network-cnf-occ"
  (statement := /-- The \emph{literal occurrences} of a CNF $F=C_1\wedge\dots\wedge C_m$: the
    pairs $(j,i)$ of the index $j$ of a clause and a position $i$ in that clause. Their
    number is the number of literal occurrences of $F$. -/)]
abbrev CNF.Occ (F : CNF n) : Type := Σ j : Fin F.length, Fin (F.get j).length

@[blueprint "def:network-cnf-occ-lit"
  (statement := /-- The literal at an occurrence $(j,i)$: the $i$-th literal of the $j$-th
    clause. -/)]
def CNF.occLit (F : CNF n) (e : F.Occ) : Lit n := (F.get e.1).get e.2

@[blueprint "def:network-cnf"
  (statement := /-- The \emph{incidence network of a CNF} $F$ on $n$ declared variables:
    $U$ is the set of the variables, $V$ the set of the clauses (indices), $E$ the set of the
    literal occurrences; the occurrence $e=(j,i)$ of the literal $(v,b)$ joins the variable
    $v$ with the clause $j$. The predicate of a variable is ``all the bits at this vertex are
    equal'' (true for a variable that does not occur); the predicate of a clause is the signed
    OR ``some occurrence $e$ of the clause, with literal $(v,b)$, has bit $y_e=b$'' (false for
    the empty clause). -/)]
def CNF.toNetwork (F : CNF n) : Network (Fin n) (Fin F.length) F.Occ where
  src e := (F.occLit e).1
  tgt e := e.1
  predU := fun _ x => decide (∀ e e', x e = x e')
  predV := fun _ y => decide (∃ e, y e = (F.occLit e.1).2)

end CNF

end TC0SubExp
