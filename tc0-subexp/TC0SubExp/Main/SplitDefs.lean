import TC0SubExp.Proof.BranchDefs
import TC0SubExp.Defs.Extensions

/-!
# Clause splitting and the compression of the variables: definitions

Definition module for `TC0SubExp.Main.Split`. Two constructions that remove hypotheses of the
main theorem: clause splitting (a CNF of arbitrary width becomes a CNF of width at most three)
and the compression of the variables (only the variables that occur are kept).

## Compression of the variables (general form)

Let `V` be any type of variables and `R` a list of clauses over `V` (lists of literals
`(v, b) : V × Bool`).

* `occVars R` (defined in `TC0SubExp.Defs.Extensions`): the list of the distinct variables that
  occur in `R`, in the order of their last occurrence.
* `compress R : CNF (occVars R).length`: the CNF in which the variable `v` is replaced by its
  position in `occVars R`. Clauses and literals keep their order and multiplicity. Replacing the
  variable `i` of `compress R` by the `i`-th entry of `occVars R` gives `R` back
  (`map_get_compress`).

For a CNF `F` on `n` declared variables (`V = Fin n`) this is the CNF `compress F` on the
`F.numOccVars` variables that occur in `F`.

## Clause splitting

Let `F` be a CNF on `n` variables. The variables of the split CNF are the original variables and
one *suffix variable* `y_S` for each clause `S` (`SplitVar n = Fin n ⊕ Clause n`); the suffix
variable `y_S` stands for the disjunction of the literals of `S`.

* `Clause.chain prev L`: the chain of clauses for a literal `prev` (over `SplitVar n`) and a
  list `L = (a₁, …, a_m)` of literals of `F`:
  `(prev ∨ a₁ ∨ … ∨ a_m)` if `m ≤ 2`, and
  `(prev ∨ a₁ ∨ y_S)` followed by the chain for `¬y_S` and `S = (a₂, …, a_m)` if `m ≥ 3`.
* `Clause.splitG C`: the chain for the first literal of `C` and the rest of `C` (the empty
  clause stays the empty clause). A clause `(ℓ₁, …, ℓ_w)` with `w ≥ 4` becomes
  `(ℓ₁ ∨ ℓ₂ ∨ y₂)`, `(¬y₂ ∨ ℓ₃ ∨ y₃)`, …, `(¬y_{w-2} ∨ ℓ_{w-1} ∨ ℓ_w)`, where `y_j` is the suffix
  variable of `(ℓ_{j+1}, …, ℓ_w)`: `w - 2` clauses of width three and `w - 3` suffix variables.
  A clause with at most three literals is not changed.
* `CNF.splitG F`: the clauses of all `Clause.splitG C`, `C ∈ F`, over `SplitVar n`.
* `CNF.split F := compress F.splitG`: the split CNF, a CNF on `F.splitVars` variables (the
  variables that occur in `F`, and the suffix variables that are used).
* `splitSubst W`: the substitution that replaces an original variable by itself and the suffix
  variable `y_S` by the disjunction of the first `W` literals of `S` (for `W` at least the width
  of `F` these are all literals of `S`; the truncation makes the size of the substituted
  formulas bounded for every `S`).

Equal suffixes of two clauses share their suffix variable; this is harmless (the variable stands
for the same disjunction).
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Compression of the variables -/

section Compress

variable {V : Type u} [DecidableEq V]

/-- The compression of a list of clauses over `V`: the CNF on `(occVars R).length` variables in
which every variable is replaced by its position in `occVars R`. -/
@[blueprint "aux:split-def-compress"
  (statement := /-- \emph{Compression of the variables.} For a list $R$ of clauses over a set
    $V$ of variables with $\mathrm{vars}(R)=(v_0,\dots,v_{N-1})$, the CNF $R^{\flat}$ on the $N$
    variables $x_0,\dots,x_{N-1}$ is obtained by replacing every literal $(v_i,b)$ of $R$ by
    $(i,b)$; clauses and literals keep their order and multiplicity. Every variable of
    $R^{\flat}$ occurs, and replacing $x_i$ by $v_i$ gives $R$ back. -/)]
def compress (R : List (List (V × Bool))) : CNF (occVars R).length :=
  R.attach.map fun C => C.1.attach.map fun l =>
    (⟨(occVars R).idxOf l.1.1, List.idxOf_lt_length_of_mem (mem_occVars C.2 l.2)⟩, l.1.2)

end Compress

/-! ### Clause splitting -/

section Split

variable {n : ℕ}

/-- The variables of the split CNF: an original variable `Sum.inl i`, or the suffix variable
`Sum.inr S` of a clause `S`, which stands for the disjunction of the literals of `S`. -/
@[blueprint "aux:split-def-var"
  (statement := /-- The variables of clause splitting, for $n$ original variables: the original
    variables $x_0,\dots,x_{n-1}$, and one \emph{suffix variable} $y_S$ for each clause $S$ on
    the original variables; $y_S$ stands for the disjunction of the literals of $S$. -/)]
abbrev SplitVar (n : ℕ) : Type := Fin n ⊕ Clause n

/-- An original literal as a literal over the variables of the split CNF. -/
@[blueprint "aux:split-def-lit"
  (statement := /-- A literal $(i,b)$ on the original variables is the literal $(x_i,b)$ over
    the variables of clause splitting. -/)]
def Lit.toSplit (l : Lit n) : SplitVar n × Bool := (Sum.inl l.1, l.2)

/-- The chain of clauses for a literal `prev` and a list `L` of original literals:
`(prev ∨ L)` if `L` has at most two literals, and `(prev ∨ a ∨ y_S)` followed by the chain for
`¬y_S` and `S` if `L = a :: S` has at least three. -/
@[blueprint "aux:split-def-chain"
  (statement := /-- For a literal $p$ over the variables of clause splitting and a list
    $L=(a_1,\dots,a_m)$ of original literals, the \emph{chain} $\mathrm{ch}(p,L)$ is the list of
    clauses defined by recursion on $m$: for $m\le2$ it is the single clause
    $(p\vee a_1\vee\dots\vee a_m)$; for $m\ge3$ it is the clause $(p\vee a_1\vee y_S)$ followed
    by $\mathrm{ch}(\neg y_S,S)$, where $S=(a_2,\dots,a_m)$. Every clause of a chain has at most
    three literals. -/)]
def Clause.chain (prev : SplitVar n × Bool) : Clause n → List (List (SplitVar n × Bool))
  | [] => [[prev]]
  | a :: rest =>
    if 2 ≤ rest.length then
      [prev, Lit.toSplit a, (Sum.inr rest, true)] :: Clause.chain (Sum.inr rest, false) rest
    else [prev :: (a :: rest).map Lit.toSplit]

/-- The split of one clause: the chain for its first literal and its other literals. -/
@[blueprint "aux:split-def-clause"
  (statement := /-- The \emph{split} of a clause $C=(\ell_1,\dots,\ell_w)$ is the chain
    $\mathrm{ch}(\ell_1,(\ell_2,\dots,\ell_w))$, and the empty clause for $w=0$. For $w\le3$ it
    is $C$ itself; for $w\ge4$ it consists of the $w-2$ clauses
    $(\ell_1\vee\ell_2\vee y_2)$, $(\neg y_j\vee\ell_{j+1}\vee y_{j+1})$ for $2\le j\le w-3$, and
    $(\neg y_{w-2}\vee\ell_{w-1}\vee\ell_w)$, where $y_j$ is the suffix variable of
    $(\ell_{j+1},\dots,\ell_w)$. -/)]
def Clause.splitG : Clause n → List (List (SplitVar n × Bool))
  | [] => [[]]
  | l :: rest => Clause.chain (Lit.toSplit l) rest

/-- The clauses of the splits of all clauses of a CNF, over the variables of clause
splitting. -/
@[blueprint "aux:split-def-cnf-g"
  (statement := /-- For a CNF $F$, the list of the clauses of the splits of the clauses of $F$,
    in the order of $F$, over the original variables and the suffix variables. -/)]
def CNF.splitG (F : CNF n) : List (List (SplitVar n × Bool)) := F.flatMap Clause.splitG

/-- The number of variables of the split CNF: the original variables that occur and the suffix
variables that are used. -/
@[blueprint "aux:split-def-numvars"
  (statement := /-- The number of variables of the split CNF of $F$: the number of the original
    variables that occur in $F$ plus the number of the suffix variables that occur in the splits
    of the clauses of $F$. -/)]
abbrev CNF.splitVars (F : CNF n) : ℕ := (occVars F.splitG).length

/-- **Clause splitting.** The split CNF of `F`: every clause with more than three literals is
replaced by a chain of clauses with three literals, linked by suffix variables; the variables
are numbered in the order of their last occurrence. -/
@[blueprint "def:clausesplit"
  (statement := /-- \emph{Clause splitting.} For a CNF $F$ on $n$ declared variables, the
    \emph{split CNF} $F^{\mathrm{sp}}$ is the compression of the list of the splits of the
    clauses of $F$: a clause $(\ell_1,\dots,\ell_w)$ with $w\ge4$ is replaced by the $w-2$
    clauses $(\ell_1\vee\ell_2\vee y_2)$, $(\neg y_2\vee\ell_3\vee y_3)$, \dots,
    $(\neg y_{w-2}\vee\ell_{w-1}\vee\ell_w)$ with $w-3$ suffix variables, clauses with at most
    three literals are kept, and the variables (the original variables that occur, and the
    suffix variables) are numbered in the order of their last occurrence. $F^{\mathrm{sp}}$ has
    width at most $3$, at most $3$ times as many literal occurrences as $F$, and it is
    satisfiable if and only if $F$ is. -/)]
def CNF.split (F : CNF n) : CNF F.splitVars := compress F.splitG

/-- The substitution of clause splitting: an original variable is kept, and the suffix variable
of `S` is replaced by the disjunction of the first `W` literals of `S` (all of them if `S` has
at most `W` literals). -/
@[blueprint "aux:split-def-subst"
  (statement := /-- For $W\ge0$, the substitution $\theta_W$ maps an original variable $x_i$ to
    itself and the suffix variable $y_S$ to the disjunction $\bigvee S'$ of the first $W$
    literals $S'$ of $S$; so $\theta_W(y_S)=\bigvee S$ if $S$ has at most $W$ literals. Every
    $\theta_W(v)$ has size at most $2W+1$ and depth at most $2$. -/)]
def splitSubst (W : ℕ) : SplitVar n → Formula (Fin n)
  | Sum.inl i => var i
  | Sum.inr S => Formula.clause (S.take W)

end Split

end TC0SubExp
