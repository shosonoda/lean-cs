import TC0SubExp.Main.CopyReductionDefs
import TC0SubExp.Defs.Bounds

/-!
# The reduction of the main theorem to its bounded-occurrence case: definitions

Definition module for `TC0SubExp.Main.Transfer` (Lemma `lem:uniformtransfer`, `main.tex`
l.1480–1500, and the common constructor in the proof of the main theorem, `main.tex` l.362–392).

* `SparseCase`: the hypothesis of the reduction, "a constructor at one fixed occurrence bound"
  in existence form. For every width bound `k ≥ 2` there are a depth `D` and a constant `c` such
  that every unsatisfiable CNF `H` of width at most `k` in which every variable occurs in at most
  **five** clauses has a PTK refutation of depth at most `D` and size at most
  `2^(c · m / log₂ log₂ (m+4)) · (|H| + 2)^c`, where `m` is the number of **declared variables**
  of `H`. This is what the bounded-occurrence theorem (`thm:network`) has to deliver.
* `denseExpConst`, `densePolyConst`, `denseConst`, `sparseConst`: the explicit constants of the
  conclusion, as functions of `k`, of the constant `c` of `SparseCase` and of the occurrence
  bound `Δ`.

## Why this form of the hypothesis

It is the weakest of the natural variants, hence the easiest to establish.

* Only the occurrence bound `5` (the copy reduction produces exactly this bound, and `5` is
  attained: `CNF.maxOcc_copy_sharp`).
* Only the exponent `m / log₂ log₂ (m+4)` of the bounded-occurrence case; the function `g_k` of
  the general case does not occur.
* The exponent is in the number `m` of declared variables. For width `≤ k` and occurrence
  number `≤ 5` the number `M` of literal occurrences satisfies `M ≤ 5 k m`, so a bound
  `2^(c M / log₂ log₂ (M+4))` in the number of incidences, as in the paper, implies this one
  with the constant `5 k c` (`sparseCase_of_incidence`). The converse fails in the presence of
  declared variables that do not occur.
* No uniformity and no running time: existence of the refutations only.
-/

namespace TC0SubExp

/-- The bounded-occurrence case, as a hypothesis: for every width bound `k ≥ 2` there are `D`
and `c` such that every unsatisfiable CNF `H` of width at most `k` and occurrence number at most
`5` on `m` declared variables has a PTK refutation of depth at most `D` and size at most
`2^(c · m / log₂ log₂ (m+4)) · (|H|+2)^c`. -/
@[blueprint "def:sparsecase"
  (statement := /-- \emph{The bounded-occurrence case (hypothesis of the occurrence
    reduction).} $\mathrm{SparseCase}$ is the statement: for every width bound $k\ge2$ there
    are $D,c\in\mathbb N$ such that for every $m\ge0$, every unsatisfiable CNF $H$ on $m$
    declared variables of width at most $k$ in which every variable occurs in at most $5$
    clauses has a PTK refutation of depth at most $D$ and size at most
    \[ 2^{c\,m/\log_2\log_2(m+4)}\,(|H|+2)^{c}, \]
    where $|H|$ is the encoding length. In the notation of the copy reduction:
    $\mathrm{Sparse}(k,5,D,S_c)$ with $S_c(m,L)=2^{c\,m/\log_2\log_2(m+4)}(L+2)^c$. This is the
    hypothesis of Lemma `lem:uniformtransfer` (\emph{a constructor at one fixed occurrence bound,
    for each fixed width}) in existence form; only the occurrence bound $5$ and only the
    exponent of the bounded-occurrence case occur in it. -/)]
def SparseCase : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ D c : ℕ, BoundedOccRefutable k 5 D
    fun m L => (2 : ℝ) ^ ((c : ℝ) * sparseExponent m) * ((L : ℝ) + 2) ^ c

/-- The constant of the exponent of the general case: `6(k-1) p_k + c · 3k² 8^(p_k)`. -/
@[blueprint "aux:transfer-def-dense-exp"
  (statement := /-- $C^{\rm exp}_{k,c}:=6(k-1)p_k+c\cdot3k^2\,8^{p_k}$: the constant in the
    exponent of the general case. The first term bounds the number of leaves of the
    sparsification tree ($2^{6(k-1)p_k\,g_k(n)}$), the second the cost of one leaf
    ($2^{c\cdot3k^28^{p_k}g_k(n)}$), where $c$ is the constant of the bounded-occurrence
    case. -/)]
def denseExpConst (k c : ℕ) : ℕ := 6 * (k - 1) * pk k + c * (3 * k ^ 2 * 8 ^ pk k)

/-- The degree of the polynomial factor of the general case: `(2k+1)(4c+4) + 6k + 14`. -/
@[blueprint "aux:transfer-def-dense-poly"
  (statement := /-- $C^{\rm poly}_{k,c}:=(2k+1)(4c+4)+6k+14$: the degree of the polynomial
    factor of the general case. The first term is the polynomial factor of a leaf refutation
    (degree $4c+4$ in the encoding length of the leaf, which is at most $2^{2k}(|F|+2)$), the
    second the polynomial overhead of the tree induction. -/)]
def densePolyConst (k c : ℕ) : ℕ := (2 * k + 1) * (4 * c + 4) + 6 * k + 14

/-- The constant `C` of the general case of the main theorem: the maximum of the constant of
the exponent and of the degree of the polynomial factor. -/
@[blueprint "aux:transfer-def-dense-const"
  (statement := /-- $C_{k,c}:=\max\bigl(C^{\rm exp}_{k,c},C^{\rm poly}_{k,c}\bigr)$: the
    constant $C$ of the main statement, for the width bound $k$ and the constant $c$ of the
    bounded-occurrence case. -/)]
def denseConst (k c : ℕ) : ℕ := max (denseExpConst k c) (densePolyConst k c)

/-- The constant `C'(Δ)` of the bounded-occurrence clause of the main theorem:
`max (c k Δ) (4c + 4)`. -/
@[blueprint "aux:transfer-def-sparse-const"
  (statement := /-- $C'_{k,c}(\Delta):=\max\bigl(c\,k\,\Delta,\ 4c+4\bigr)$: the constant
    $C'(\Delta)$ of the main statement. It is nondecreasing in $\Delta$. -/)]
def sparseConst (k c Δ : ℕ) : ℕ := max (c * k * Δ) (4 * c + 4)

end TC0SubExp
