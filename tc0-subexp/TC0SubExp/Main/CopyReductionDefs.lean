import TC0SubExp.Defs.PTK

/-!
# The occurrence-copy reduction: definitions

Definition module for `TC0SubExp.Main.CopyReduction` (the copy reduction in the proof of
`lem:uniformtransfer`, `main.tex` l.1484; digest D28).

For a CNF `G` with `m` literal occurrences the paper forms a CNF `G^cp`: one copy variable for
each occurrence, the copies of one original variable connected by a path of equalities, each
equality encoded by two binary clauses, and every original clause rewritten with its own
copies. Here this is split into two independent constructions.

## Identification of variables (general form)

Let `f : Fin m → Fin n` be any map of variables ("the variable `p` is a copy of `f p`") and `R`
any CNF on `m` variables.

* `CNF.rename f R`: the CNF on `n` variables obtained by replacing every variable `p` by `f p`
  (copies of one variable are identified).
* `CNF.pathLinks f`: the pairs `(p, q)` of **consecutive** copies of one variable: `p < q`,
  `f p = f q`, and no `r` strictly between `p` and `q` has `f r = f p`. The copies of one
  variable, in increasing order, form a path whose edges are these pairs.
* `CNF.eqClauses (p, q)`: the two clauses `(¬x_p ∨ x_q)`, `(¬x_q ∨ x_p)` of the equality
  `x_p = x_q`. The second clause is the paper's `(x_p ∨ ¬x_q)` with its two literals in the
  other order, so that both clauses are implications written as `¬premise ∨ conclusion` and
  both become the same sequent `⟹ ¬x, x` when the copies are identified.
* `CNF.pathClauses f`: the equality clauses of all links.
* `CNF.equate R f := R ++ CNF.pathClauses f`: the CNF `R` together with the equalities between
  the copies. It is equisatisfiable with `CNF.rename f R`.

## The copy reduction of a CNF

* The literal occurrences of `G : CNF n` are numbered `0, …, m-1` (`m = G.numLits`) in the order
  of the list `G.flatten` (clause by clause); `G.litAt p` is the literal at the occurrence `p`
  and `G.occVar p` its variable.
* `G.relabel : CNF G.numLits`: the CNF `G` in which the literal at the occurrence `p` is
  replaced by the literal of the same sign on the new variable `p`. It has the clauses of `G`
  with pairwise distinct variables; `CNF.rename G.occVar G.relabel = G`.
* `G.copy := G.relabel.equate G.occVar : CNF G.numLits`, the paper's `G^cp`.

## The hypothesis of the transfer

* `BoundedOccRefutable w Δ D S`: every unsatisfiable CNF `H` of width at most `w` in which every
  variable occurs in at most `Δ` clauses has a PTK refutation of depth at most `D` and size at
  most `S m |H|`, where `m` is the number of declared variables of `H`. This is the hypothesis
  of `lem:uniformtransfer` ("a constructor at one fixed occurrence bound"), in existence form.
-/

namespace TC0SubExp

variable {m n : ℕ}

/-! ### Identification of variables -/

/-- `CNF.rename f R`: the CNF `R` with every variable `p` replaced by `f p`. The map `f` need
not be injective: variables may be identified. -/
@[blueprint "aux:copy-def-rename"
  (statement := /-- For a map $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$ of variables and a CNF
    $R$ on $m$ variables, $R[f]$ is the CNF on $n$ variables obtained by replacing every literal
    $(p,b)$ of $R$ by $(f(p),b)$; clauses and literals keep their order and multiplicity. The
    map $f$ need not be injective. -/)]
def CNF.rename (f : Fin m → Fin n) (R : CNF m) : CNF n :=
  R.map fun C => C.map fun l => (f l.1, l.2)

/-- The links of the paths of copies: the pairs `(p, q)` with `p < q`, `f p = f q` and no `r`
strictly between `p` and `q` with `f r = f p`. -/
@[blueprint "aux:copy-def-links"
  (statement := /-- For $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$, a \emph{link} is a pair
    $(p,q)$ with $p<q$, $f(p)=f(q)$ and $f(r)\ne f(p)$ for all $p<r<q$: two consecutive elements
    of a fibre of $f$. The links of the fibre $f^{-1}(v)=\{p_1<\dots<p_t\}$ are
    $(p_1,p_2),\dots,(p_{t-1},p_t)$, a path. -/)]
def CNF.pathLinks (f : Fin m → Fin n) : List (Fin m × Fin m) :=
  (List.finRange m ×ˢ List.finRange m).filter fun pq =>
    decide (pq.1 < pq.2 ∧ f pq.1 = f pq.2 ∧ ∀ r : Fin m, pq.1 < r → r < pq.2 → f r ≠ f pq.1)

/-- The two clauses `(¬x_p ∨ x_q)`, `(¬x_q ∨ x_p)` that encode the equality `x_p = x_q`. -/
@[blueprint "aux:copy-def-eqclauses"
  (statement := /-- The \emph{equality clauses} of a pair $(p,q)$ of variables are the two
    binary clauses $(\neg x_p\vee x_q)$ and $(\neg x_q\vee x_p)$; their conjunction is
    $x_p=x_q$. (The second clause is the paper's $(x_p\vee\neg x_q)$ with its literals in the
    other order.) -/)]
def CNF.eqClauses (pq : Fin m × Fin m) : CNF m :=
  [[(pq.1, false), (pq.2, true)], [(pq.2, false), (pq.1, true)]]

/-- The equality clauses of all links of `f`. -/
@[blueprint "aux:copy-def-pathclauses"
  (statement := /-- The \emph{path clauses} of $f$ are the equality clauses of all links of
    $f$, two clauses for each link. -/)]
def CNF.pathClauses (f : Fin m → Fin n) : CNF m := (CNF.pathLinks f).flatMap CNF.eqClauses

/-- `R.equate f`: the CNF `R` together with the equalities between consecutive copies of each
variable (`p` is a copy of `f p`). -/
@[blueprint "aux:copy-def-equate"
  (statement := /-- For a CNF $R$ on $m$ variables and
    $f\colon\{0,\dots,m-1\}\to\{0,\dots,n-1\}$, the CNF $R^{=f}$ on $m$ variables consists of
    the clauses of $R$ followed by the path clauses of $f$. Its satisfying assignments are the
    satisfying assignments of $R$ that are constant on the fibres of $f$. -/)]
def CNF.equate (R : CNF m) (f : Fin m → Fin n) : CNF m := R ++ CNF.pathClauses f

/-! ### The copy reduction of a CNF -/

/-- The literal at the `p`-th literal occurrence of `G`, in the order of `G.flatten`. -/
@[blueprint "aux:copy-def-litat"
  (statement := /-- The literal occurrences of a CNF $G$ are numbered $0,\dots,m-1$ clause by
    clause, in the order of the lists ($m$ is the number of literal occurrences of $G$).
    $\mathrm{lit}_G(p)$ is the literal at the occurrence $p$. -/)]
def CNF.litAt (G : CNF n) (p : Fin G.numLits) : Lit n :=
  G.flatten[p.1]'(by rw [List.length_flatten]; exact p.2)

/-- The variable of the `p`-th literal occurrence of `G`. -/
@[blueprint "aux:copy-def-occvar"
  (statement := /-- $\mathrm{var}_G(p)$ is the variable of the literal at the occurrence $p$
    of $G$. -/)]
def CNF.occVar (G : CNF n) (p : Fin G.numLits) : Fin n := (G.litAt p).1

/-- `G.relabel`: the CNF `G` with the literal at the occurrence `p` replaced by the literal of
the same sign on the new variable `p`. -/
@[blueprint "aux:copy-def-relabel"
  (statement := /-- For a CNF $G$ with $m$ literal occurrences, $G^{\mathrm{rl}}$ is the CNF on
    the $m$ variables $0,\dots,m-1$ with the same number of clauses and the same clause lengths
    as $G$, in which the literal at the occurrence $p$ is $(p,b)$, where $(v,b)$ is the literal
    of $G$ at $p$. Every variable occurs exactly once in $G^{\mathrm{rl}}$, and
    $G^{\mathrm{rl}}[\mathrm{var}_G]=G$. -/)]
def CNF.relabel (G : CNF n) : CNF G.numLits :=
  (G.map List.length).splitLengths ((List.finRange G.numLits).map fun p => (p, (G.litAt p).2))

/-- The copy reduction `G^cp` of a CNF `G` with `m` literal occurrences: a CNF on `m` variables,
one copy variable for each literal occurrence; every clause of `G` is rewritten with its own
copies, and the copies of one variable are connected by a path of equalities. -/
@[blueprint "def:copyreduction"
  (statement := /-- \emph{Copy reduction.} Let $G$ be a CNF with $m$ literal occurrences,
    numbered $0,\dots,m-1$ clause by clause. $G^{\mathrm{cp}}$ is the CNF on the $m$ variables
    $x_0,\dots,x_{m-1}$ (one \emph{copy variable} for each occurrence) with the following
    clauses: (i) for every clause of $G$, the clause in which the literal at the occurrence $p$,
    of sign $b$, is replaced by the literal $(p,b)$; (ii) for every pair $p<q$ of consecutive
    occurrences of the same variable of $G$ (no occurrence of that variable strictly between
    them), the two clauses $(\neg x_p\vee x_q)$, $(\neg x_q\vee x_p)$. So the copies of one
    variable are connected by a path of equalities. In symbols
    $G^{\mathrm{cp}}=(G^{\mathrm{rl}})^{=\mathrm{var}_G}$. -/)]
def CNF.copy (G : CNF n) : CNF G.numLits := G.relabel.equate G.occVar

/-! ### The hypothesis of the transfer -/

/-- `BoundedOccRefutable w Δ D S`: every unsatisfiable CNF `H` of width at most `w` in which
every variable occurs in at most `Δ` clauses has a PTK refutation of depth at most `D` and size
at most `S m |H|`, where `m` is the number of declared variables of `H` and `|H|` its encoding
length. -/
@[blueprint "aux:copy-def-boundedocc"
  (statement := /-- For $w,\Delta,D\in\mathbb N$ and a function
    $S\colon\mathbb N\times\mathbb N\to\mathbb R$, $\mathrm{Sparse}(w,\Delta,D,S)$ is the
    statement: for every $m\ge0$, every unsatisfiable CNF $H$ on $m$ declared variables of
    width at most $w$ in which every variable occurs in at most $\Delta$ clauses has a PTK
    refutation of depth at most $D$ and size at most $S(m,|H|)$, where $|H|$ is the encoding
    length. This is the hypothesis of the occurrence reduction (a constructor at one fixed
    occurrence bound), in existence form. -/)]
def BoundedOccRefutable (w Δ D : ℕ) (S : ℕ → ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (H : CNF m), H.width ≤ w → H.maxOcc ≤ Δ → ¬ H.Satisfiable →
    ∃ π : PTK.Refutation H, π.depth ≤ D ∧ (π.size : ℝ) ≤ S m H.encLength

end TC0SubExp
