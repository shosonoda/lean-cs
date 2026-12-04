# Uniform Subexponential TC⁰-Frege Refutations of CNFs

<p align="center"><a href="https://arxiv.org/abs/2612.06123"><img alt="arXiv 2612.06123" src="https://img.shields.io/badge/arXiv-2612.06123-b31b1b.svg?style=flat-square"></a> <a href="https://lean-lang.org/"><img alt="Lean v4.35.0" src="https://img.shields.io/badge/Lean-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/leanprover-community/mathlib4/tree/v4.35.0"><img alt="Mathlib v4.35.0" src="https://img.shields.io/badge/Mathlib-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/hanwenzhu/LeanArchitect/tree/v4.35.0"><img alt="LeanArchitect v4.35.0" src="https://img.shields.io/badge/LeanArchitect-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="LICENSE"><img alt="Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg?style=flat-square"></a></p>

TC0SubExp is a **Lean 4** formalization, built on **Mathlib**, of the main theorems of the paper
*Uniform Subexponential TC⁰-Frege Refutations of CNFs* by Yuya Uezato and Sho Sonoda
([arXiv:2612.06123](https://arxiv.org/abs/2612.06123)).

The main results are two **uniform theorems**. One deterministic multi-stack Turing machine of
Mathlib (`Turing.FinTM2`, finite alphabets) receives an unsatisfiable CNF $F$ and writes a
refutation of $F$ in the threshold sequent calculus PTK, of depth at most $4546$.

- **Theorem A** (arbitrary CNFs): the number of steps of the machine and the size of the
  refutation are at most $2^{C\,L/\log_2\log_2(L+4)}(|F|+2)^{C}$, where $L$ is the number of
  literal occurrences of $F$. There is no bound on the width of the clauses or on the number of
  occurrences of a variable.
- **Theorem B** (fixed width): for every $k$ there are a constant $C$ and a function $f$ with
  $f(n)=o(n)$ such that, for CNFs of width at most $k$ on $n$ declared variables, the number of
  steps and the size are at most $2^{f(n)}(|F|+2)^{C}$. The machine and the depth do not depend
  on $k$.

Both theorems are proved in Lean with no hypothesis, no `sorry`, and the standard axioms
`propext`, `Classical.choice` and `Quot.sound` only. The library also proves the **existence
theorems** of the paper (a refutation of constant depth and of the same sizes exists), first
proved relative to an explicit arithmetic package and then without hypothesis; the uniform
theorems imply them with other constants.

The paper and the web pages:

- The paper: [arXiv:2612.06123](https://arxiv.org/abs/2612.06123)
  ([PDF](https://arxiv.org/pdf/2612.06123)), submitted on 3 December 2026.
- [Project page](https://shosonoda.github.io/lean-cs/tc0-subexp/) and an
  [overview of the theory](https://shosonoda.github.io/lean-cs/tc0-subexp/theory.html) (English
  and Japanese).
- The [Blueprint](https://shosonoda.github.io/lean-cs/tc0-subexp/blueprint/), a guide to the
  formalization generated from the Lean sources: definitions, statements, proof sketches, links
  to the Lean code, and dependency graphs (one per chapter, linked from the
  [table of contents](https://shosonoda.github.io/lean-cs/tc0-subexp/blueprint/index.html)). A
  [PDF version](https://shosonoda.github.io/lean-cs/tc0-subexp/blueprint.pdf) is available.
- A
  [table of the statements of the paper](https://shosonoda.github.io/lean-cs/tc0-subexp/paper.html)
  with the declarations of the library that each one names.
- The [Comparator page](https://shosonoda.github.io/lean-cs/tc0-subexp/comparator.html), on the
  independent check of the main statements.

## Status

State of the library on 2026-12-03.

**Proved, with no `sorry` and the standard axioms only** (`#print axioms` reports `propext`,
`Classical.choice`, `Quot.sound`):

| Statement | Lean name | File |
| --- | --- | --- |
| Theorem A | `TC0SubExp.Uniform.uniformTheorem_arbitrary` | [`TC0SubExp/Uniform/Top/TheoremAB.lean`](TC0SubExp/Uniform/Top/TheoremAB.lean) |
| Theorem B | `TC0SubExp.Uniform.uniformTheorem_fixedWidth` | same |
| both bounds for one machine, time and size | `TC0SubExp.Uniform.uniformMainTheorem_sized` | same |
| both bounds for one machine, time (`UniformMainTheorem`) | `TC0SubExp.Uniform.uniformMainTheorem` | [`TC0SubExp/Uniform/Top/Final.lean`](TC0SubExp/Uniform/Top/Final.lean) |
| the uniform theorem implies the existence theorem | `TC0SubExp.Uniform.mainTheorem_of_uniform` | [`TC0SubExp/Uniform/Pilot/TargetSanity.lean`](TC0SubExp/Uniform/Pilot/TargetSanity.lean) |
| existence: one refutation of depth at most 4546, both size bounds | `TC0SubExp.mainTheorem_strong_depth` | [`TC0SubExp/ArithImpl/MainStrong.lean`](TC0SubExp/ArithImpl/MainStrong.lean) |
| existence, in the form with a width bound $k\ge2$ and an occurrence bound | `TC0SubExp.mainTheorem_explicit` | [`TC0SubExp/ArithImpl/MainUnconditional.lean`](TC0SubExp/ArithImpl/MainUnconditional.lean) |
| the same, relative to an arithmetic package | `TC0SubExp.mainTheorem : MainTheorem` | [`TC0SubExp/Main/MainTheorem.lean`](TC0SubExp/Main/MainTheorem.lean) |
| $g_k(n)=o(n)$ | `TC0SubExp.g_isLittleO : GLittleO` | [`TC0SubExp/Main/GLittleO.lean`](TC0SubExp/Main/GLittleO.lean) |
| soundness of PTK | `TC0SubExp.PTK.Refutation.not_satisfiable` | [`TC0SubExp/Proof/Soundness.lean`](TC0SubExp/Proof/Soundness.lean) |

The vocabulary of the uniform statements (the machine model, the encodings of CNFs and of
refutations as words of bits, the two bounds) is in
[`TC0SubExp/Uniform/Defs.lean`](TC0SubExp/Uniform/Defs.lean), which imports Mathlib and the
definition modules [`TC0SubExp/Defs/PTK.lean`](TC0SubExp/Defs/PTK.lean) and
[`TC0SubExp/Defs/Bounds.lean`](TC0SubExp/Defs/Bounds.lean) only.

**Not formalized.**

- The constants $C$, $C_0$, $C(k)$ of the theorems are given by existential statements; they are
  explicit in principle but very large, and they are not written out as numbers. The depth
  bound $4546$ is written out.
- The equivalence of PTK with other formulations of threshold Frege, and simulations by other
  proof systems, are not part of the statements.
- The Comparator check passes, but it was run without a sandbox (see [Comparator](#comparator)).

## The uniform theorems

From [`TC0SubExp/Uniform/Top/TheoremAB.lean`](TC0SubExp/Uniform/Top/TheoremAB.lean) (namespace
`TC0SubExp.Uniform`, with `open Turing Filter Asymptotics`):

```lean
/-- Theorem A (arbitrary CNFs). -/
theorem uniformTheorem_arbitrary :
    ∃ (M : TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
        ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
          OutputsWithin M (encCNF F) (encProof π.lines) t ∧
          (t : ℝ) ≤
            (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C ∧
          (π.size : ℝ) ≤
            (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C

/-- Theorem B (fixed width). -/
theorem uniformTheorem_fixedWidth :
    ∃ M : TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ k : ℕ, ∃ (C : ℕ) (f : ℕ → ℝ), f =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
        ∀ (n : ℕ) (F : CNF n), F.width ≤ k → ¬ F.Satisfiable →
          ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
            OutputsWithin M (encCNF F) (encProof π.lines) t ∧
            (t : ℝ) ≤ (2 : ℝ) ^ f n * ((F.encLength : ℝ) + 2) ^ C ∧
            (π.size : ℝ) ≤ (2 : ℝ) ^ f n * ((F.encLength : ℝ) + 2) ^ C
```

Both are consequences of one statement for one machine,

```lean
theorem uniformMainTheorem_sized :
    ∃ (M : TM2ComputableAux Bool Bool) (C₀ : ℕ) (C : ℕ → ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
        ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
          OutputsWithin M (encCNF F) (encProof π.lines) t ∧
          (t : ℝ) ≤ sizeBound C₀ F ∧ (π.size : ℝ) ≤ sizeBound C₀ F ∧
          ∀ k : ℕ, F.width ≤ k →
            (t : ℝ) ≤ widthBound C k F ∧ (π.size : ℝ) ≤ widthBound C k F
```

so the machine of Theorem A and the machine of Theorem B can be taken to be the same. In
Theorem B, $f(n)=C\,g_k(n)$, and $f(n)=o(n)$ is `g_isLittleO`. The statement with the bounds on
the number of steps alone is the proposition `UniformMainTheorem` of
[`TC0SubExp/Uniform/Defs.lean`](TC0SubExp/Uniform/Defs.lean), proved as
`uniformMainTheorem : UniformMainTheorem`; the bounds on the size follow from it, because a
machine pushes a bounded number of symbols per step.

### What the theorems say

- **The machine.** `M : Turing.TM2ComputableAux Bool Bool` is a machine of Mathlib with finitely
  many stacks whose input and output stacks have alphabets in bijection with `Bool`; the
  statement asks that every stack alphabet be finite (`∀ i, Finite (M.tm.Γ i)`). The machine
  and the constants are chosen before the formula.
- **Running.** `OutputsWithin M x y t` is Mathlib's `TM2OutputsInTime`: started with the word of
  bits `x` on its input stack and all other stacks empty, the machine halts after at most `t`
  steps with the word `y` on its output stack and all other stacks empty.
- **The words.** `encCNF F` and `encProof π.lines` are words of bits, four bits per token, over
  ten tokens. The input word gives the number $n$ of declared variables in unary, then the
  clauses, each literal as a binary variable index and a sign. The output word lists the
  sequents of the refutation, each formula in prefix form. Both encodings are injective
  (`encCNF_injective`, `encProof_injective` in
  [`TC0SubExp/Uniform/Pilot/Target.lean`](TC0SubExp/Uniform/Pilot/Target.lean)); the input word
  has between $|F|+1$ and $(|F|+2)^2$ tokens, so polynomial in the length of the input and
  polynomial in $|F|$ are the same.
- **The measures.** $|F|$ is `F.encLength`: declared variables plus clauses plus literal
  occurrences. $L$ is `F.numLits`, the number of literal occurrences, and
  `sparseExponent L` is $L/\log_2\log_2(L+4)$. The depth of a refutation is the maximal depth of
  a formula in its lines (every connective counts, negation included), and its size is the
  number of symbol occurrences in all its lines. The powers of $2$ are real powers.
- **Unsatisfiable inputs.** The theorems are stated for unsatisfiable CNFs, because refutations
  exist for them alone. The machine searches for a refutation and therefore does not halt on a
  satisfiable input. A procedure that halts on every input is obtained in standard ways: run a
  decision procedure for satisfiability first, or stop the search at an explicitly computed
  threshold (the proof shows that on an unsatisfiable input the search succeeds below a
  threshold of the form of the two bounds, and PTK is sound). These constructions are not part
  of the formalization.

`mainTheorem_of_uniform` derives the existence theorem `mainTheorem_strong_depth` (below), with
other constants, from `UniformMainTheorem`; this shows in Lean that the encodings and the bounds
of the uniform statement are not vacuous.

## The existence theorems

From [`TC0SubExp/ArithImpl/MainStrong.lean`](TC0SubExp/ArithImpl/MainStrong.lean):

```lean
theorem mainTheorem_strong_depth :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k
```

The same file has the size form `mainTheorem_size`, the width form `mainTheorem_width`, and
`mainTheorem_strong` (the depth quantified existentially);
[`TC0SubExp/ArithImpl/MainCorollaries.lean`](TC0SubExp/ArithImpl/MainCorollaries.lean) has
corollaries (`mainTheorem_linear`, `mainTheorem_csp`, `mainTheorem_derivation`,
`mainTheorem_strong_occurring`).

The existence theorem was first proved in the form of the following statement, from
[`TC0SubExp/Defs/Statement.lean`](TC0SubExp/Defs/Statement.lean):

```lean
def MainTheoremFor (_A : ArithPackage) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (D C : ℕ) (Cs : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n),
    F.width ≤ k → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ D ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C ∧
        ∀ Δ : ℕ, F.maxOcc ≤ Δ →
          (π.size : ℝ) ≤
            (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent n) * ((F.encLength : ℝ) + 2) ^ Cs Δ

def MainTheorem : Prop := ∀ A : ArithPackage, MainTheoremFor A
```

`MainTheoremFor` does not mention its argument. The theorem without hypothesis,
`mainTheorem_explicit` ([`TC0SubExp/ArithImpl/MainUnconditional.lean`](TC0SubExp/ArithImpl/MainUnconditional.lean)),
has exactly the body of `MainTheoremFor` as its statement.

Reading. For every width bound $k\ge2$ there are natural numbers $D$, $C$ and a function
$C'\colon\mathbb N\to\mathbb N$ (`Cs`) such that every unsatisfiable CNF $F$ of width at most $k$
on $n$ declared variables has a PTK refutation $\pi$ with

1. $\mathrm{depth}(\pi)\le D$;
2. $|\pi|\le 2^{C\,g_k(n)}\,(|F|+2)^{C}$;
3. $|\pi|\le 2^{C'(\Delta)\,n/\log_2\log_2(n+4)}\,(|F|+2)^{C'(\Delta)}$ for every $\Delta$ such that
   every variable occurs in at most $\Delta$ clauses of $F$.

Here `g k n` is $g_k(n)=n\,(\log_2(\ell_n+1))^{p_k/(p_k+1)}/\ell_n^{1/(p_k+1)}$ with $p_k=2^{k-2}$
and $\ell_n=\lceil\log_2\log_2(n+16)\rceil$, and `sparseExponent n` is $n/\log_2\log_2(n+4)$
([`TC0SubExp/Defs/Bounds.lean`](TC0SubExp/Defs/Bounds.lean)). $D$, $C$ and $C'$ are chosen
before $n$ and $F$, and $\pi$ is chosen before $\Delta$: the same refutation satisfies 1, 2 and
3. The package `A` does not occur in the body of the statement; it is the hypothesis from which
the statement is proved, and the constants given by the proof depend on it.

An `ArithPackage` ([`TC0SubExp/Defs/Arith.lean`](TC0SubExp/Defs/Arith.lean)) is a structure, not
an axiom. It consists of formula templates for the addition, multiplication, iterated addition
and iterated multiplication of integers written as tuples of bit formulas, of bounds on their
depth and size, of their semantic correctness, and of PTK derivations of constant depth and
polynomial size of their basic laws (canonical outputs and padding; ring, order and integrality
laws; the one-step recurrences of the iterated sum and product). An instance
`ArithImpl.arithPackage : ArithPackage` is constructed in `TC0SubExp/ArithImpl/`:
carry-lookahead addition, iterated addition by weighted counts, multiplication as the iterated
sum of the partial products, and iterated multiplication by Chinese remaindering, each with the
PTK derivations of its laws (depth at most 250, polynomial size). `mainTheorem_explicit` is
`mainTheorem` applied to this instance.

## How the proof is organized

**Existence.** `mainTheorem` is the composition of two theorems:

- `sparseCase_of_arithPackage : ArithPackage → SparseCase` (`TC0SubExp/Certified/Main.lean`), the
  bounded-occurrence case: for every width $k\ge2$, every unsatisfiable CNF on $m$ variables in
  which every variable occurs in at most five clauses has a PTK refutation of constant depth and
  size $2^{c\,m/\log\log(m+4)}(|H|+2)^{c}$;
- `mainTheorem_of_sparseCase : SparseCase → MainTheorem` (`TC0SubExp/Main/Transfer.lean`), the
  reduction of the general case to this one: sparsification, local branching, the occurrence-copy
  reduction and the balance of the exponent.

**Uniformity.** The derivations of the existence proof are turned into *generators*: functions
that compute the lines of a derivation from finite data, each with a certificate that it is
computable in polynomial time. The certificates are proved against an abstract interface
(`PolyTimeModel`, `PolyTimeListModel`), which is instantiated by the predicate `PolyT` of
polynomial time on Mathlib's multi-stack machines (`TC0SubExp/ToTuring/`). The side computations
that the existence proof makes by choice (integer elimination, prefix bases, the atlas, tagged
determinants, tables) are replaced by computable functions with specifications. The top level
(`TC0SubExp/Uniform/Top/`) parses the input word, tries pads of length $1,2,4,\dots$, runs the
generator at each pad, and outputs the first candidate that a verified PTK checker accepts; the
completeness of the search below both bounds comes from the size bounds of the existence proof.

The library, by directory of `TC0SubExp/`:

| Directory | Content |
| --- | --- |
| `Defs/` | Definitions only: CNFs, formulas with threshold connectives, the sequent calculus PTK (rules, derivations with depth and size, refutations), the bound functions, `ArithPackage`, the existence statements, incidence networks, and the definitions of the corollaries (`Extensions`) |
| `Proof/` | The proof system: soundness, substitution, composition, weakening, cut, case splits, lemmas on the threshold connective, the small-tautology lemma and local branching, all with explicit size bounds |
| `Arith/` | Semantic validity of the laws of `ArithPackage`, and sanity checks of the definitions |
| `Kernel/`, `Kernel/Global/` | The semantic kernel: the degree bound for the determinant of a masked layered pencil, the decomposition over the orbits of an atlas, and the counting identity for Boolean incidence networks (`counting_subexponential`) |
| `Atlas/` | Existence of an atlas for bipartite multigraphs of bounded degree (`Atlas.exists_atlas`) |
| `Sparsification/` | The branching tree of the quantitative sparsification and the closed form of the exponent |
| `BlockProduct/`, `Lift/`, `Tuple/` | Block-product representations and their zero tests, square lifting, and tuple contractions of the incidence network, as statements about integers |
| `Cert/` | A calculus of certified arithmetic derivations, its soundness, and the compile theorem `Cert.compile`: given an arithmetic package, a certified derivation yields a PTK derivation of constant depth and polynomial size |
| `Certified/` | The certified layer: the derivations in this calculus that the proof needs, and the bounded-occurrence case |
| `Main/` | The assembly: $g_k(n)=o(n)$, induction over the branching tree, the occurrence-copy reduction, the parameter arithmetic, and `mainTheorem` |
| `ArithImpl/`, `Defs/ArithParts.lean` | The arithmetic package: tools for deriving laws in PTK (`LawTools`, `LawCalc`, `LawCalcInd`); addition (`Add*`, `addPackage`); binary counts and iterated addition (`Tally*`, `Sum*`, `sumPackage`); multiplication (`Mul*`, `mulPackage`); Chinese-remainder data (`CRT*`); reduction modulo constants and iterated multiplication (`Mod*`, `Prod*`, `prodExtension`); the assembled `arithPackage`, the existence theorem without hypothesis (`MainUnconditional`), its strengthened form (`MainStrong`) and the corollaries (`MainCorollaries`) |
| `ToMathlib/` | General lemmas that do not depend on the rest of the project (determinants of pencils and block splitting, fraction-free bases, `FinEnum Bool`) |
| `Uniform/Defs.lean` | Definitions only: the vocabulary of the uniform statements (tokens, `encCNF`, `encProof`, `OutputsWithin`, `sizeBound`, `widthBound`, `UniformMainTheorem`) |
| `Uniform/Pilot/` | The polynomial-time interface (`PolyTimeModel`), derivations as data (`PTK.Realizes`), a sound Boolean checker for PTK derivations, the bridge instance by `PolyT`, the injectivity and length facts of the encodings, `mainTheorem_of_uniform`, and generators for the proof-system lemmas |
| `Uniform/Arith/` | Generators, with certificates, for the derivations of the arithmetic package (twins of the files of `ArithImpl/`) |
| `Uniform/CertFO/` | A first-order form of the certified calculus in which every table is a list of values, so that certificates are finite data; the translation preserves values, sizes and depths |
| `Uniform/Cert/` | Generators, with certificates, for the derivations of the certified layer (twins of the files of `Certified/`), up to the generator of the certified refutation of a CNF in the bounded-occurrence case (`MainGen`) |
| `Uniform/Compile/` | The compile function from flat first-order certificates to PTK derivations, with its correctness and its certificate |
| `Uniform/Side/` | Computable side computations with their specifications: labellings and the atlas, integer kernel vectors and bases by fraction-free elimination, tagged determinants, rounding, tuple tables |
| `Uniform/Reduce/` | The reduction of the general case to the bounded-occurrence case as functions of the parsed input and the pad: clause splitting, copies, the branching tree, the size and width constructions |
| `Uniform/Top/` | The top level: integer parameters, the gate of the bounded-occurrence generator, the verifier, the pad search, the bounds, `uniformMainTheorem` (`Final`) and Theorems A and B (`TheoremAB`) |
| `Uniform/Tactic/` | The tactic `bitseq_cert` for certificates of generators |
| `ToTuring/` | Polynomial time on Mathlib's multi-stack machines (`PolyT`), its closure properties, and the machines that run polynomial-time computations: mostly ported (see [Acknowledgements](#acknowledgements-and-third-party-material)); new here are the machines with a word as output, the padded search machine, and the parser of the input word |
| `ToCslib/` | Bareiss fraction-free elimination over the integers and row-major tables, ported from cslib-frontier, and bit-length lemmas |

The directories `Kernel/`, `Atlas/`, `Sparsification/`, `BlockProduct/`, `Lift/`, `Tuple/` and
`ToMathlib/` contain statements about integers, determinants and finite sets; they mention neither
the proof system nor the arithmetic package.

Size (verified with `git ls-files 'TC0SubExp/**.lean' TC0SubExp.lean | wc -l` and `wc -l`): 518
Lean files, about 295,600 lines, about 11,800 theorems and lemmas and 4,200 definitions. The
uniformity part (`Uniform/`, `Uniform.lean`, `ToTuring/`, `ToCslib/`) is 332 files, about
177,800 lines. The existence part is the other 186 files, about 117,700 lines; of these, 58
files (about 49,100 lines, `ArithImpl/` and `Defs/ArithParts.lean`) construct the arithmetic
package.

## Differences from the paper

The paper states its results in the form in which the library proves them, and it names after
each statement the Lean declarations that the statement corresponds to. Statements of the paper
are cited by their labels (for example `thm:uniform`), which do not change between versions of
the paper; "Theorem A" and "Theorem B" are the two main theorems. The
[table of statements](https://shosonoda.github.io/lean-cs/tc0-subexp/paper.html) lists every
label with its number in the current version of the paper and the declarations it names; the
paper lists the declarations by statement in an appendix (`app:names`). The Lean statements are
read with the following conventions, which are those of the paper; the module docstrings of
[`TC0SubExp/Uniform/Defs.lean`](TC0SubExp/Uniform/Defs.lean) and
[`TC0SubExp/Defs/Statement.lean`](TC0SubExp/Defs/Statement.lean) have the details.

- **Machine model.** The machine is a multi-stack machine of Mathlib (`Turing.FinTM2`), with
  inputs and outputs as words of bits in the encodings described above; a step is a step of
  this model.
- **PTK.** The refutation is a refutation in the sequent calculus PTK of
  [`TC0SubExp/Defs/PTK.lean`](TC0SubExp/Defs/PTK.lean); the equivalence of PTK with other
  formulations of threshold Frege is not part of the statements.
- **Explicit constants.** $2^{O(\cdot)}\mathrm{poly}(|F|)$ is written $2^{C\,(\cdot)}(|F|+2)^{C}$
  with one constant $C$ for the exponent and for the degree of the polynomial. The powers of $2$
  are real powers.
- **Conventions.** $|F|$ is the encoding length defined above. The depth counts every
  connective, including negation. The width is the maximal length of a clause, and the
  occurrence number of a variable counts the clauses that mention it.

A few statements of the paper are not literally declarations of the library. Theorem B speaks
of the machine of Theorem A; in the library the two theorems are separate statements, each with
a machine, and `uniformMainTheorem_sized` gives one machine for both. The width form
(`thm:width` of the paper) is stated with the depth $4546$; the library proves $4544$. Some
intermediate statements are proved in the library in a more general form. The paper lists these
places in its section on the formalization, and [`comparator/README.md`](comparator/README.md)
lists them for the statements of the challenge. Each blueprint node states its hypotheses in
full; consult it when reusing a result.

## Building the Lean project

The project uses Lean `v4.35.0` (`lean-toolchain`). Mathlib and LeanArchitect are pinned in
`lakefile.toml` and `lake-manifest.json` to the revisions shown in the badges above.

Install Lean with [elan](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/shosonoda/lean-cs.git
cd lean-cs/tc0-subexp
lake exe cache get   # Mathlib build cache (do not build Mathlib from source)
lake build
```

`lake build TC0SubExp.Uniform.Top.TheoremAB` builds the module of Theorems A and B and what it
imports; `lake build TC0SubExp.ArithImpl.MainStrong` builds the existence theorems.

To check the axioms, put the following into a file in `lean-cs/tc0-subexp`, say
`Scratch.lean`, and run `lake env lean Scratch.lean` (or open the file in VS Code with the
Lean 4 extension):

```lean
import TC0SubExp

#print axioms TC0SubExp.Uniform.uniformTheorem_arbitrary
#print axioms TC0SubExp.Uniform.uniformTheorem_fixedWidth
#print axioms TC0SubExp.mainTheorem_strong_depth
```

Each line should print `depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Blueprint

The blueprint is generated from the Lean sources: every declaration carrying a
[LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) `@[blueprint]` annotation becomes a
node, with its LaTeX statement and proof sketch taken from the annotation and the `\uses`
dependencies inferred from the constants occurring in the statement and proof. The labels were
chosen during the formalization; some of them are also labels of the paper, and the
introduction of the blueprint says where such a label names another declaration than the
statement of the paper does. Statements of the companion paper on atlases carry the prefix
`atlas:`, statements of the uniform part the prefix `uni:`, and auxiliary statements the prefix
`aux:`.

```bash
lake build :blueprint            # extract the LaTeX into .lake/build/blueprint/
pip install -r requirements.txt  # leanblueprint (needs graphviz and pygraphviz)
leanblueprint web                # blueprint/web/
leanblueprint pdf                # blueprint/print/print.pdf (needs TeX Live)
lake exe checkdecls blueprint/lean_decls
```

`./script/generate.sh` runs these steps (except the `pip install`) after `lake exe cache get` and
`lake build`, and assembles the project page in `site/`; `--no-pdf` skips the PDF, `--no-cache`
skips the cache download, and `--serve` starts a local server. `blueprint/src/content.tex` holds
the chapter structure and pulls in the extracted nodes with `\inputleanmodule{...}`.

## Comparator

[Comparator](https://github.com/leanprover/comparator) checks that given theorems are proved, with
exactly the given statements, from permitted axioms only. The directory `comparator/` contains:

- `Challenge.lean`: the statements with the proofs replaced by `sorry`, importing only the
  definition modules of the library (`TC0SubExp.Defs`, and `TC0SubExp.Uniform.Defs` for the
  uniform theorems);
- `Solution.lean`: the same statements proved by the corresponding library theorems;
- `config.json`: the theorem names and the permitted axioms `propext`, `Quot.sound`,
  `Classical.choice`;
- [`README.md`](comparator/README.md): the mapping to the paper, the record of the runs, and
  notes on maintenance.

The challenge lists twenty-one theorems of `TC0SubExp.Challenge`: the results of the paper
(Theorems A and B, the uniform theorem, the existence theorems, the corollaries of the main
theorem and the soundness of PTK), each stated as its library theorem, and four statements kept
from earlier runs. The steps of the proofs are not in it: their statements would add the
vocabulary of the proof to what a reader has to trust. The criteria and the full list are in
[`comparator/README.md`](comparator/README.md); the main statements:

| Challenge theorem | Statement | Library theorem (`TC0SubExp.`) |
| --- | --- | --- |
| `thm_uniform_A` | Theorem A (arbitrary CNFs): one machine; time and size of the written refutation at most $2^{C\,L/\log_2\log_2(L+4)}(\lvert F\rvert+2)^C$ in the number $L$ of literal occurrences | `Uniform.uniformTheorem_arbitrary` |
| `thm_uniform_B` | Theorem B (fixed width): one machine for all $k$; time and size at most $2^{f(n)}(\lvert F\rvert+2)^C$ with $f(n)=o(n)$ | `Uniform.uniformTheorem_fixedWidth` |
| `thm_uniform_sized` | the uniform theorem: one machine writes a refutation of every unsatisfiable CNF; the time and the size of the refutation are within both bounds | `Uniform.uniformMainTheorem_sized` |
| `thm_uniform` | `Uniform.UniformMainTheorem`: the same with the bounds on the time alone | `Uniform.uniformMainTheorem` |
| `thm_main_strong_depth` | existence: one refutation of depth at most 4546, both size bounds | `mainTheorem_strong_depth` |
| `thm_size`, `thm_width` | existence: the size form and the width form as theorems of their own | `mainTheorem_size_depth`, `mainTheorem_width_depth` |
| `thm_main_explicit` | existence, the statement of `MainTheoremFor` written out, without hypothesis | `mainTheorem_explicit` |
| `thm_main` | `MainTheorem` (relative to an arithmetic package) | `mainTheorem` |
| `thm_g_little_o` | `GLittleO` | `g_isLittleO` |
| `thm_ptk_sound` | a CNF that has a PTK refutation is unsatisfiable | `PTK.Refutation.not_satisfiable` |
| `lem_A_top` | the top window operator is the antipodal swap | `Kernel.opA_top` |

Comparator checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (every constant occurring in the statement is identical in both environments), that
its proof uses only the permitted axioms, and that Lean's kernel accepts the exported solution.
The challenge imports the definition modules only, so the definitions that the statements use
(the machine model and the encodings of `TC0SubExp.Uniform.Defs`, CNFs, PTK, the bounds) are
those of these modules, and a successful check certifies the theorems without hypothesis.

**Status of the check.** 2026-12-03: `./script/comparator.sh` accepts all twenty-one theorems (last
lines of the output: `Lean default kernel accepts the solution`, `Your solution is okay!`). The run
was made on macOS with Comparator's `fake-landrun` shim, that is, **without a sandbox**: statement
equality, the permitted axioms and the kernel replay were checked, but the isolation that
Comparator provides against untrusted code was not in effect. Since Lean v4.35.0 Comparator is
also part of Lake (`lake comparator --config comparator/config.json`, sandboxed with `bwrap` on
Linux); a sandboxed run has not been made.

From `lean-cs/tc0-subexp`:

```bash
# once: Comparator and lean4export (for this project's Lean version) in ../comparator-tools/
mkdir -p ../comparator-tools && cd ../comparator-tools
git clone https://github.com/leanprover/comparator.git && (cd comparator && lake build comparator)
git clone --branch v4.35.0 https://github.com/leanprover/lean4export.git lean4export-v4.35.0 && (cd lean4export-v4.35.0 && lake build)
cd -
./script/comparator.sh   # on success the last line reads "Your solution is okay!"
```

The tool locations can be overridden with `COMPARATOR_TOOLS` (the directory that holds both
tools), `COMPARATOR_BIN`, `COMPARATOR_LEAN4EXPORT` and `COMPARATOR_LANDRUN` (`landrun` is used
when it is installed; otherwise Comparator's `fake-landrun` shim is used, without a sandbox).

## Directory layout

- `TC0SubExp.lean`, `TC0SubExp/`: the formalization (see the table above)
- `blueprint/src/`: leanblueprint sources (`content.tex`, `web.tex`, `print.tex`, macros)
- `comparator/`: Comparator challenge, solution, configuration and record of the check
- `home_page/`: the static project pages (home page, overview, Comparator page)
- `script/`: `generate.sh` (blueprint and site), `comparator.sh`, `leancheck.sh` (compile one
  file with the options of `lake build`), `lib.sh` (shared helpers), and helpers used while
  writing the uniform part (`leanmod.sh`, `genpack.py`, `genpack2.py`)
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: the pinned dependencies of the Lean
  project; `requirements.txt`: the Python tools for the blueprint

This directory is a snapshot of a private development repository. The manuscripts, the working
notes and the development tooling kept there are not part of the snapshot.

## Acknowledgements and third-party material

The library builds on [Mathlib](https://github.com/leanprover-community/mathlib4) (its Turing
machines `Turing.FinTM2` and `Turing.TM2OutputsInTime` are the machine model of the uniform
theorems), and the blueprint on [LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) and
[leanblueprint](https://github.com/PatrickMassot/leanblueprint).

Some files are ported from other Lean projects released under the Apache License 2.0. Each such
file keeps the copyright notice of its source and names the source file and commit in its
header; all were modified for Lean v4.35.0 and for the module names and style of this project.

- **`TC0SubExp/ToTuring/`**: 29 of its 36 files are ported from the directory `eth/` of
  [anthropics/formal-math](https://github.com/anthropics/formal-math) (commit
  `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`; copyright 2026 Anthropic, PBC): the bridge from
  certificates of polynomial time to Mathlib's multi-stack machines, that is, the predicate
  `PolyT`, its closure properties (`Closure/`), the machine fragments (`TM/`), the encodings
  (`Enc`), the library of polynomial-time functions (`Lib/`), and the host machines
  (`Machine/Host.lean`, `Machine/Lift.lean`, `PaddedDescent/`, `CountKSat/Host.lean`). The other
  seven files (`Machine/Word.lean`, `Machine/PadWord.lean`, `Machine/PadSearch.lean`, `Parse/`)
  are new work of this project.
- **`TC0SubExp/ToCslib/`**: `Bareiss.lean`, `BareissElim.lean` (the integer part of the source
  module) and `RowTable.lean` are ported from
  [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) (commit
  `572f0a2729a421f7e1b470a11300b9432cb9cac9`; `Bareiss.lean` and `BareissElim.lean`: copyright
  2026 Samuel Schlesinger; `RowTable.lean`: copyright 2026 OpenAI, Samuel Schlesinger, Anton
  Kovsharov). `BinarySize.lean` is not a port: its lemmas carry the names that the ported code
  expects, and their statements and proofs are this project's.
- **`TC0SubExp/ToMathlib/`** contains this project's own general-purpose lemmas; nothing in it
  is ported.

## Citation

```bibtex
@misc{UezatoSonoda2026,
  author        = {Yuya Uezato and Sho Sonoda},
  title         = {Uniform Subexponential $\mathsf{TC}^0$-Frege Refutations of CNFs},
  year          = {2026},
  eprint        = {2612.06123},
  archivePrefix = {arXiv},
  primaryClass  = {cs.LO},
  url           = {https://arxiv.org/abs/2612.06123}
}
```

The Lean sources are in the directory
[`tc0-subexp`](https://github.com/shosonoda/lean-cs/tree/main/tc0-subexp) of
<https://github.com/shosonoda/lean-cs>.

## License

Apache-2.0; see [LICENSE](LICENSE). Files ported from other projects keep the copyright notices
of their sources (see [Acknowledgements and third-party material](#acknowledgements-and-third-party-material)).
