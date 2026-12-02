import TC0SubExp.Certified.Main
import TC0SubExp.Main.Transfer

/-!
# The main theorem

`TC0SubExp.mainTheorem : MainTheorem`: for every arithmetic package, every unsatisfiable
`k`-CNF (`k ≥ 2`) has a threshold-Frege (PTK) refutation of constant depth and size
`2 ^ (C * g k n) * (|F| + 2) ^ C`, and of size `2 ^ (C_Δ * n / log log (n + 4)) * (|F| + 2) ^ C_Δ`
when every variable occurs in at most `Δ` clauses (Theorem 1.1 of the sequel, relative to the
arithmetic package).

It is the composition of

* `sparseCase_of_arithPackage` (`TC0SubExp/Certified/Main.lean`): the bounded-occurrence case
  from the arithmetic package, through the certified layer and the compile theorem
  `Cert.compile`;
* `mainTheoremFor_of_sparseCase` (`TC0SubExp/Main/Transfer.lean`): Lemma `lem:uniformtransfer`.

**Status.** Proved: `#print axioms mainTheorem` gives `propext`, `Classical.choice`,
`Quot.sound`. The arithmetic package `ArithPackage` is a hypothesis of the theorem (an explicit
argument), not an axiom; the statement does not mention it, so the theorem says: if an
arithmetic package exists, the bounds hold. An arithmetic package is constructed in
`TC0SubExp/ArithImpl/` (`ArithImpl.arithPackage`); the theorem without the hypothesis is
`mainTheorem_explicit` (`TC0SubExp/ArithImpl/MainUnconditional.lean`).
-/

namespace TC0SubExp

@[blueprint "thm:main-proof"
  (statement := /-- \textbf{Main theorem} (Theorem 1.1 of the sequel, relative to an arithmetic
    package). For every arithmetic package and every $k\ge2$ there are $D$, $C$ and
    $C_\Delta$ ($\Delta\in\mathbb N$) such that every unsatisfiable CNF $F$ of width at most $k$
    on $n$ variables has a PTK refutation $\pi$ of depth at most $D$ with
    $|\pi|\le2^{C\,g_k(n)}(|F|+2)^{C}$, and with
    $|\pi|\le2^{C_\Delta\,n/\log\log(n+4)}(|F|+2)^{C_\Delta}$ for every $\Delta$ such that every
    variable of $F$ occurs in at most $\Delta$ clauses. -/)]
theorem mainTheorem : MainTheorem :=
  fun A => mainTheoremFor_of_sparseCase (sparseCase_of_arithPackage A) A

end TC0SubExp
