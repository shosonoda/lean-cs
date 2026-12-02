import TC0SubExp.Defs.Arith
import TC0SubExp.Defs.Bounds

/-!
# The main statements

Definition module: the statements of the paper's Theorem 1.1 (`thm:main`, `main.tex` l.52–63) as
named propositions. The theorem modules prove `theorem main : MainTheorem` and
`theorem g_isLittleO : GLittleO`.

* `MainTheoremFor A`: the statement of Theorem 1.1 (existence, depth and size of PTK
  refutations), to be proved from an arithmetic package `A`.
* `MainTheorem := ∀ A : ArithPackage, MainTheoremFor A`: the theorem that is proved.
* `GLittleO`: `g_k(n) = o(n)` for every `k`, the second equality of the paper's display
  `2^{O_k(g_k(n))} poly(|F|) = 2^{o(n)} poly(|F|)`.

## Reading of `MainTheoremFor`

For every `k ≥ 2` there are natural numbers `D`, `C` and a function `Cs : ℕ → ℕ` such that every
unsatisfiable CNF `F` of width at most `k` on `n` declared variables has a PTK refutation `π`
with

1. `depth π ≤ D`,
2. `size π ≤ 2^(C · g_k(n)) · (|F| + 2)^C`, and
3. for every `Δ` such that every variable occurs in at most `Δ` clauses of `F`:
   `size π ≤ 2^(Cs(Δ) · n / log₂ log₂ (n+4)) · (|F| + 2)^(Cs(Δ))`.

Quantifier structure of the bounded-occurrence clause, as in the paper ("the *same* constructor",
"`D` does not depend on `Δ`", `O_{k,Δ}`): `D`, `C` and the function `Cs` are chosen from `k`
alone, before `n` and `F`; the refutation `π` is chosen from `F` alone, before `Δ`; the same `π`
satisfies 1, 2 and 3; the constant `Cs Δ` of 3 depends on `k` and `Δ` only.

The package `A` does not occur in the body: it is a hypothesis ("an arithmetic package
exists"), and the constants `D`, `C`, `Cs` of the proof depend on it.

## Deliberate differences from the paper's Theorem 1.1

* **Existence instead of an algorithm.** The paper asserts a deterministic uniform algorithm
  that outputs the refutation within the same time bound. Here only the existence of the
  refutation, its depth and its size are stated; no machine model, no running time.
* **PTK instead of "TC⁰-Frege".** The refutation is a PTK refutation in the sense of
  `TC0SubExp.Defs.PTK` (the paper's primary system; its equivalence with threshold Frege is not
  part of the statement).
* **Explicit constants.** `2^{O_k(g_k(n))} poly(|F|)` is `2^(C g_k(n)) (|F|+2)^C` with one
  constant `C` (depending on `k`) for the exponent and for the degree of the polynomial, and
  `2^{O_{k,Δ}(n / log log (n+4))} poly(|F|)` is the same with `Cs Δ`. The exponents are real
  numbers and the powers of `2` are real powers (`Real.rpow`); the size is cast to `ℝ`.
* **`|F|`** is `CNF.encLength F` = declared variables + clauses + literal occurrences (the paper
  does not fix an encoding), and the base of the polynomial factor is `|F| + 2`, so that it is
  at least `2`.
* **Depth and size** are those of `TC0SubExp.Defs.Formula` and `TC0SubExp.Defs.PTK`: the depth
  of a refutation is the maximal depth of a formula in any of its lines, every connective
  including negation counting `1`; the size is the number of symbol occurrences in all lines.
* **Width and occurrences** are those of `TC0SubExp.Defs.CNF`: the width is the maximal length of
  a clause as a list, `n` is the number of declared variables, and `maxOcc` counts the clauses
  mentioning a variable.
* **Not stated:** the sentence on width at most two (a polynomial-time construction), and the
  dependence of `D` on "the sparsification parameter" (an internal parameter of the proof).
* **Relative to the arithmetic package.** The paper derives the bounded-depth arithmetic from the
  literature; `MainTheorem` has it as the explicit hypothesis `A : ArithPackage`.

## Strengthened statements

`TC0SubExp.ArithImpl.MainStrong` proves stronger statements, written out there (they need the
definitions of this directory only): `mainTheorem_size` (no bound on the width or on the
occurrences; the exponent is in the number of literal occurrences), `mainTheorem_width` (every
`k`, also `k < 2`, with a depth that does not depend on `k`), `mainTheorem_strong` (one
refutation with both bounds) and `mainTheorem_strong_depth` (the same with the depth `4546`).

## Small cases (checked in `TC0SubExp.Arith.Sanity`)

* The right-hand sides of 2 and 3 are at least `1` for all `n`, `F`, `C` (`g_k(n) ≥ 0`,
  `n / log₂ log₂ (n+4) ≥ 0`, `|F| + 2 ≥ 2`), and they are nondecreasing in `C`; a refutation has
  size at least `1`.
* `n = 0`: `g_k(0) = 0` and the exponent of 3 is `0`. A CNF on no variables is a list of empty
  clauses; it is unsatisfiable iff it is nonempty, and then the single line `⟹` (the sequent of
  the empty clause, a hypothesis) is a refutation of depth `0` and size `1`. So the statement
  holds at `n = 0` for all `D`, `C`, `Cs`.
* The empty CNF is satisfiable for every `n` and is excluded by the hypothesis.
* A CNF that contains the empty clause is unsatisfiable and has the one-line refutation of
  depth `0` and size `1`, for every `n`.
* `n = 1`: the CNF `x₀ ∧ ¬x₀` has the refutation `PTK.unitRefutation` of depth `1` and size `9`,
  within the bounds for `D ≥ 1`, `C ≥ 2` (`|F| + 2 = 7`).
* The bounds are asymptotic: for every fixed `n` they hold for some `C` (not formalized), and
  `g_3(n) < n` only for `n` beyond `2^(2^18)`.
-/

namespace TC0SubExp

/-- The statement of Theorem 1.1 of the paper, relative to an arithmetic package: for every
width bound `k ≥ 2` there are a depth `D`, a constant `C` and constants `Cs Δ` such that every
unsatisfiable CNF `F` of width at most `k` on `n` declared variables has a PTK refutation of
depth at most `D` and size at most `2^(C g_k(n)) (|F|+2)^C`, whose size is moreover at most
`2^(Cs Δ · n / log₂ log₂ (n+4)) (|F|+2)^(Cs Δ)` for every bound `Δ` on the number of
occurrences of a variable in `F`. The package does not occur in the statement; it is the
hypothesis from which the statement is proved. See the module docstring for the reading and
for the differences from the paper. -/
@[blueprint "def:main-for"
  (statement := /-- \emph{The main statement, relative to an arithmetic package
    $\mathcal A$.} For every width bound $k\ge2$ there are $D,C\in\mathbb N$ and a function
    $C'\colon\mathbb N\to\mathbb N$ such that for every $n\ge0$ and every unsatisfiable CNF $F$
    of width at most $k$ on $n$ declared variables there is a PTK refutation $\pi$ of $F$ with
    \begin{enumerate}
    \item $\mathrm{depth}(\pi)\le D$;
    \item $|\pi|\le 2^{C\,g_k(n)}\,(|F|+2)^{C}$;
    \item for every $\Delta\ge0$ such that every variable occurs in at most $\Delta$ clauses of
      $F$: $|\pi|\le 2^{C'(\Delta)\,n/\log_2\log_2(n+4)}\,(|F|+2)^{C'(\Delta)}$.
    \end{enumerate}
    The same refutation satisfies 1--3; $D$ and $C$ depend only on $k$ (and on $\mathcal A$),
    and $C'(\Delta)$ only on $k$ and $\Delta$. This is the paper's Theorem 1.1 with existence in
    place of \emph{a uniform algorithm outputs}, explicit constants in place of $O_k$,
    $O_{k,\Delta}$ and $\mathrm{poly}$, $|F|$ the encoding length (variables $+$ clauses $+$ literal
    occurrences), and depth and size as defined for PTK (every connective counts for the depth,
    all symbol occurrences for the size). The package $\mathcal A$ does not occur in the
    statement. -/)]
def MainTheoremFor (_A : ArithPackage) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (D C : ℕ) (Cs : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n),
    F.width ≤ k → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ D ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C ∧
        ∀ Δ : ℕ, F.maxOcc ≤ Δ →
          (π.size : ℝ) ≤
            (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent n) * ((F.encLength : ℝ) + 2) ^ Cs Δ

/-- The main theorem of the formalization, as a proposition: the statement of Theorem 1.1 of
the paper holds relative to every arithmetic package. Equivalently: if an arithmetic package
exists, then for every `k ≥ 2` unsatisfiable CNFs of width at most `k` have PTK refutations of
constant depth and of size `2^(O_k(g_k(n))) poly(|F|)`, and of size
`2^(O_{k,Δ}(n / log log (n+4))) poly(|F|)` under an occurrence bound `Δ`. -/
@[blueprint "thm:main"
  (statement := /-- \emph{Uniform threshold-Frege construction (existence form, relative to the
    arithmetic package).} For every arithmetic package $\mathcal A$ the main statement relative
    to $\mathcal A$ holds: for every fixed width bound $k\ge2$ there exist a constant $D$ and
    constants $C$, $C'(\Delta)$ such that every unsatisfiable CNF $F$ of width at most $k$ on $n$
    declared variables has a depth-$D$ PTK refutation of symbol size at most
    \[ 2^{C\,g_k(n)}\,(|F|+2)^{C}, \qquad
       g_k(n)=n\frac{(\log_2(\ell_n+1))^{p_k/(p_k+1)}}{\ell_n^{1/(p_k+1)}},\quad
       p_k=2^{k-2},\quad \ell_n=\lceil\log_2\log_2(n+16)\rceil, \]
    and the same refutation has size at most
    $2^{C'(\Delta)\,n/\log_2\log_2(n+4)}\,(|F|+2)^{C'(\Delta)}$ whenever every variable occurs in
    at most $\Delta$ clauses of $F$. The depth $D$ does not depend on $\Delta$ or $n$. -/)]
def MainTheorem : Prop := ∀ A : ArithPackage, MainTheoremFor A

/-- `g_k(n) = o(n)` as `n → ∞`, for every `k`: the bound `2^(O_k(g_k(n))) poly(|F|)` of the
main theorem is `2^(o(n)) poly(|F|)`. -/
@[blueprint "thm:g-little-o"
  (statement := /-- For every $k$, $g_k(n)=o(n)$ as $n\to\infty$: for every $\varepsilon>0$,
    $|g_k(n)|\le\varepsilon n$ for all sufficiently large $n$. Hence the bound
    $2^{O_k(g_k(n))}\mathrm{poly}(|F|)$ of the main theorem is $2^{o(n)}\mathrm{poly}(|F|)$. -/)]
def GLittleO : Prop :=
  ∀ k : ℕ, Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => g k n) (fun n : ℕ => (n : ℝ))

end TC0SubExp
