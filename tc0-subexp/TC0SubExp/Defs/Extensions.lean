import TC0SubExp.Defs.PTK

/-!
# Definitions for the extensions of the main theorem

Definition module: the notions needed to *state* the extensions of the main theorem that are
proved in `TC0SubExp.ArithImpl.MainCorollaries`.

## Occurring variables

* `occVars R`: the list of the distinct variables that occur in a list `R` of clauses over any
  type of variables, in the order of their last occurrence.
* `CNF.numOccVars F`: the number of the variables that occur in the CNF `F` (in either
  polarity). It is at most the number `n` of declared variables.

## Entailment of a clause

* `CNF.Entails F c`: every assignment that satisfies the CNF `F` satisfies the clause `c`.
* `Clause.negUnits c`: the unit clauses of the complements of the literals of `c`; the CNF
  `F ++ c.negUnits` is unsatisfiable iff `F` entails `c`.

## Boolean constraint systems

* `Constraint n`: a constraint on the variables `x₀, …, x_{n-1}`: its *scope*, a list of
  variables, and an arbitrary predicate on the lists of Boolean values (only its values on the
  lists of the length of the scope are used). The constraint holds under `σ` iff the predicate
  holds for the list of the values of `σ` on the scope.
* `CSP n`: a list of constraints, read as their conjunction. `CSP.arity` is the maximal length
  of a scope, `CSP.numIncidences` the sum of the lengths of the scopes (the number of
  variable-constraint incidences), and
  `CSP.encLength = n + (number of constraints) + (number of incidences)`. The predicates are not
  counted: for a fixed arity bound `k` a predicate is a table of at most `2^k` bits.
* `boolLists q`: the `2^q` lists of Boolean values of length `q`.
* `Constraint.excl c a`: the clause that excludes the local assignment `a` of the scope of `c`
  (the literal `¬x` for a variable with value `1` and `x` for a variable with value `0`).
* `Constraint.toCNF c`: one clause `c.excl a` for each list `a` of the length of the scope that
  falsifies the predicate. `CSP.toCNF P`: the *canonical CNF* of `P`, the clauses of all its
  constraints. It is true under exactly the assignments under which `P` is.
-/

namespace TC0SubExp

universe u

/-! ### Occurring variables -/

section OccVars

variable {V : Type u} [DecidableEq V]

/-- The list of the distinct variables that occur in a list of clauses, in the order of their
last occurrence. -/
@[blueprint "aux:split-def-occvars"
  (statement := /-- For a list $R$ of clauses over a set $V$ of variables,
    $\mathrm{vars}(R)$ is the list of the distinct variables that occur in $R$ (in either
    polarity), in the order of their last occurrence. -/)]
def occVars (R : List (List (V × Bool))) : List V := (R.flatten.map Prod.fst).dedup

@[blueprint "aux:split-mem-occvars"
  (statement := /-- The variable of a literal of a clause of $R$ belongs to
    $\mathrm{vars}(R)$. -/)]
theorem mem_occVars {R : List (List (V × Bool))} {C : List (V × Bool)} {l : V × Bool}
    (hC : C ∈ R) (hl : l ∈ C) : l.1 ∈ occVars R :=
  List.mem_dedup.2 (List.mem_map_of_mem (List.mem_flatten.2 ⟨C, hC, hl⟩))

end OccVars

variable {n : ℕ}

/-- The number of the variables that occur in a CNF (in either polarity). -/
@[blueprint "def:cnf-numoccvars"
  (statement := /-- The \emph{number of occurring variables} of a CNF $F$ on $n$ declared
    variables is the number of the variables $x_i$ such that $x_i$ or $\neg x_i$ is a literal
    of a clause of $F$. It is at most $n$ and at most the number of literal occurrences. -/)]
def CNF.numOccVars (F : CNF n) : ℕ := (occVars F).length

/-! ### Entailment of a clause -/

/-- `F.Entails c`: every assignment that satisfies the CNF `F` satisfies the clause `c`. -/
@[blueprint "def:cnf-entails"
  (statement := /-- A CNF $F$ \emph{entails} a clause $c$, $F\models c$, if every assignment
    $\sigma\colon\{0,\dots,n-1\}\to\{0,1\}$ under which $F$ is true makes $c$ true. -/)]
def CNF.Entails (F : CNF n) (c : Clause n) : Prop :=
  ∀ σ : Fin n → Bool, F.eval σ = true → c.eval σ = true

/-- The unit clauses of the complements of the literals of a clause. -/
@[blueprint "def:clause-negunits"
  (statement := /-- For a clause $c=(\ell_1,\dots,\ell_j)$, $\neg c$ is the CNF of the $j$ unit
    clauses $(\overline{\ell_1}),\dots,(\overline{\ell_j})$, where $\overline{\ell}$ is the
    complementary literal. A CNF $F$ entails $c$ iff $F\wedge\neg c$ is unsatisfiable. -/)]
def Clause.negUnits (c : Clause n) : CNF n := c.map fun l => [(l.1, !l.2)]

/-! ### Boolean constraint systems -/

/-- A Boolean constraint on the variables `x₀, …, x_{n-1}`: a list of variables (the scope) and
an arbitrary predicate on lists of Boolean values, applied to the values of the scope. -/
@[blueprint "def:constraint"
  (statement := /-- A \emph{Boolean constraint} on the variables $x_0,\dots,x_{n-1}$ consists
    of a list $(v_1,\dots,v_q)$ of variables, its \emph{scope}, and an arbitrary predicate
    $R\subseteq\{0,1\}^q$ (in Lean: a Boolean function on lists of Boolean values, of which
    only the values on the lists of length $q$ are used). Its \emph{arity} is $q$. -/)]
structure Constraint (n : ℕ) where
  /-- The variables of the constraint, in order (repetitions are allowed). -/
  scope : List (Fin n)
  /-- The predicate, applied to the list of the values of the variables of the scope. -/
  pred : List Bool → Bool

/-- A Boolean constraint system: a list of constraints, read as their conjunction. -/
@[blueprint "def:csp"
  (statement := /-- A \emph{Boolean constraint system} on $n$ declared variables is a finite
    list of Boolean constraints on $x_0,\dots,x_{n-1}$, read as their conjunction. -/)]
abbrev CSP (n : ℕ) : Type := List (Constraint n)

/-- The truth value of a constraint: the predicate applied to the values of the scope. -/
@[blueprint "def:constraint-eval"
  (statement := /-- A constraint with scope $(v_1,\dots,v_q)$ and predicate $R$ is true under
    an assignment $\sigma$ iff $(\sigma(v_1),\dots,\sigma(v_q))\in R$. -/)]
def Constraint.eval (σ : Fin n → Bool) (c : Constraint n) : Bool := c.pred (c.scope.map σ)

/-- The truth value of a constraint system: every constraint is true. -/
@[blueprint "def:csp-eval"
  (statement := /-- A constraint system is true under $\sigma$ iff each of its constraints
    is. -/)]
def CSP.eval (σ : Fin n → Bool) (P : CSP n) : Bool := P.all (Constraint.eval σ)

/-- A constraint system is satisfiable if some assignment makes all its constraints true. -/
@[blueprint "def:csp-satisfiable"
  (statement := /-- A constraint system on $n$ declared variables is \emph{satisfiable} if some
    assignment $\sigma\colon\{0,\dots,n-1\}\to\{0,1\}$ makes all its constraints true. -/)]
def CSP.Satisfiable (P : CSP n) : Prop := ∃ σ : Fin n → Bool, P.eval σ = true

/-- The arity of a constraint: the length of its scope. -/
@[blueprint "def:constraint-arity"
  (statement := /-- The \emph{arity} of a constraint is the length of its scope. -/)]
def Constraint.arity (c : Constraint n) : ℕ := c.scope.length

/-- The arity of a constraint system: the maximal arity of a constraint. -/
@[blueprint "def:csp-arity"
  (statement := /-- The \emph{arity} of a constraint system is the maximum of the arities of
    its constraints ($0$ for the empty system). -/)]
def CSP.arity (P : CSP n) : ℕ := (P.map Constraint.arity).foldr max 0

/-- The number of variable-constraint incidences: the sum of the arities. -/
@[blueprint "def:csp-incidences"
  (statement := /-- The \emph{number of incidences} of a constraint system is the sum of the
    arities of its constraints. -/)]
def CSP.numIncidences (P : CSP n) : ℕ := (P.map Constraint.arity).sum

/-- The encoding length of a constraint system: declared variables + constraints +
incidences. -/
@[blueprint "def:csp-enclength"
  (statement := /-- The \emph{encoding length} of a constraint system $P$ on $n$ declared
    variables with $t$ constraints and $M$ incidences is $|P|:=n+t+M$. (The predicates are not
    counted: under an arity bound $k$ each is a table of at most $2^k$ bits.) -/)]
def CSP.encLength (P : CSP n) : ℕ := n + P.length + P.numIncidences

/-- The `2^q` lists of Boolean values of length `q`. -/
@[blueprint "def:csp-boollists"
  (statement := /-- The list of the $2^q$ lists of Boolean values of length $q$. -/)]
def boolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | q + 1 => (boolLists q).flatMap fun a => [false :: a, true :: a]

/-- The clause that excludes the local assignment `a` of the scope of a constraint. -/
@[blueprint "def:constraint-excl"
  (statement := /-- For a constraint with scope $(v_1,\dots,v_q)$ and a list
    $a=(a_1,\dots,a_q)$ of Boolean values, the clause that \emph{excludes} $a$ consists of the
    literals $x_{v_i}\ne a_i$: $\neg x_{v_i}$ if $a_i=1$ and $x_{v_i}$ if $a_i=0$. It is false
    exactly under the assignments $\sigma$ with $\sigma(v_i)=a_i$ for all $i$. -/)]
def Constraint.excl (c : Constraint n) (a : List Bool) : Clause n :=
  (c.scope.zip a).map fun vb => (vb.1, !vb.2)

/-- The canonical CNF of a constraint: one clause for each local assignment that falsifies the
predicate. -/
@[blueprint "def:constraint-cnf"
  (statement := /-- The \emph{canonical CNF} of a constraint with scope $(v_1,\dots,v_q)$ and
    predicate $R$ consists of the clauses that exclude $a$, for the lists
    $a\in\{0,1\}^q\setminus R$ (at most $2^q$ clauses of $q$ literals). -/)]
def Constraint.toCNF (c : Constraint n) : CNF n :=
  ((boolLists c.scope.length).filter fun a => !c.pred a).map c.excl

/-- The canonical CNF of a constraint system: one clause per falsifying local assignment of
each constraint. -/
@[blueprint "def:csp-cnf"
  (statement := /-- The \emph{canonical CNF} of a constraint system is the list of the clauses
    of the canonical CNFs of its constraints, in order. For a system of arity at most $k$ with
    $t$ constraints and $M$ incidences it has width at most $k$, at most $2^kt$ clauses and at
    most $2^kM$ literal occurrences, and it is true under exactly the assignments under which
    the system is true. -/)]
def CSP.toCNF (P : CSP n) : CNF n := P.flatMap Constraint.toCNF

end TC0SubExp
