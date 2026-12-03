import TC0SubExp.ArithImpl.ProdPackage
import TC0SubExp.Main.MainTheorem

/-!
# The main theorem for the constructed arithmetic package

The earlier form of the main theorem (width `k ≥ 2`, with an occurrence bound),
`TC0SubExp.mainTheorem : ∀ A : ArithPackage, MainTheoremFor A`
(`TC0SubExp/Main/MainTheorem.lean`), applied to the arithmetic package `arithPackage`
constructed in `TC0SubExp/ArithImpl/` (`TC0SubExp.ArithImpl.ProdPackage`): the statement
`MainTheoremFor` does not mention its argument, so this is the main statement **without the
hypothesis** that an arithmetic package exists.

This module is separate from `TC0SubExp.ArithImpl.ProdPackage` because it imports the whole
development of the main theorem (`TC0SubExp.Main.MainTheorem`), which the modules of the
arithmetic package do not need.

**State.** Proved: `mainTheorem_unconditional` is `mainTheorem` applied to `arithPackage`, and
`mainTheorem_explicit` is the same statement written out, without any mention of a package.
`#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for both: every derivability
field of `arithPackage` is proved in the modules `AddLaws*`, `SumLaws*`, `MulLaws*`, `ModLaws*`,
`ProdLaws*` and `ProdPackage`.
-/

namespace TC0SubExp

namespace ArithImpl

@[blueprint "thm:main-unconditional"
  (statement := /-- \emph{The main theorem without the hypothesis of an arithmetic package.}
    For every $k\ge2$ there are $D,C$ and a function $C'$ such that every unsatisfiable CNF
    $F$ of width at most $k$ in $n$ variables has a PTK refutation $\pi$ of depth at most $D$
    with $|\pi|\le2^{C\,g_k(n)}(|F|+2)^C$, and
    $|\pi|\le2^{C'(\Delta)\,n/\log_2\log_2(n+4)}(|F|+2)^{C'(\Delta)}$ whenever every variable
    occurs in at most $\Delta$ clauses of $F$. (The main theorem relative to an arithmetic package,
    applied to the package constructed from the templates $\mathsf{Add}$, $\mathsf{Sum}$,
    $\mathsf{Mul}$, $\mathsf{Prod}$ of the formalization.) -/)]
theorem mainTheorem_unconditional : MainTheoremFor arithPackage :=
  mainTheorem arithPackage

end ArithImpl

/-- **The earlier form of the main theorem, without any hypothesis and written out.** For every
`k ≥ 2` there are `D`, `C` and a function `Cs` such that every unsatisfiable CNF `F` of width
at most `k` on `n` declared variables has a PTK refutation `π` of depth at most `D` with
`|π| ≤ 2^(C · g_k(n)) (|F|+2)^C`, and with
`|π| ≤ 2^(Cs Δ · n / log₂ log₂ (n+4)) (|F|+2)^(Cs Δ)` for every bound `Δ` on the number of
occurrences of a variable in `F`. -/
@[blueprint "thm:main-explicit"
  (statement := /-- \textbf{Main theorem, earlier form} (width $k\ge2$, with an
    occurrence bound; no hypothesis). For every width bound $k\ge2$ there are
    $D,C\in\mathbb N$ and a function $C'\colon\mathbb N\to\mathbb N$ such that for every
    $n\ge0$ and every unsatisfiable CNF $F$ of width at most $k$ on $n$ declared variables
    there is a PTK refutation $\pi$ of $F$ with
    $\mathrm{depth}(\pi)\le D$, $|\pi|\le2^{C\,g_k(n)}(|F|+2)^C$, and
    $|\pi|\le2^{C'(\Delta)\,n/\log_2\log_2(n+4)}(|F|+2)^{C'(\Delta)}$ for every $\Delta$ such
    that every variable occurs in at most $\Delta$ clauses of $F$. -/)]
theorem mainTheorem_explicit :
    ∀ k : ℕ, 2 ≤ k → ∃ (D C : ℕ) (Cs : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n),
      F.width ≤ k → ¬ F.Satisfiable →
        ∃ π : PTK.Refutation F, π.depth ≤ D ∧
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C ∧
          ∀ Δ : ℕ, F.maxOcc ≤ Δ →
            (π.size : ℝ) ≤
              (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent n) * ((F.encLength : ℝ) + 2) ^ Cs Δ :=
  ArithImpl.mainTheorem_unconditional

end TC0SubExp
