# Comparator certificate

This directory holds a [Comparator](https://github.com/leanprover/comparator)
challenge/solution pair certifying that the theorems of the paper are proved in the
library `TC0SubExp` from the standard axioms only.

* `Challenge.lean` states every theorem of the paper (one `theorem` per paper label, in
  `namespace TC0SubExp.Challenge`) with the proof replaced by `sorry`. It imports
  **only the definition modules** of the library (here `TC0SubExp.Defs`, and
  `TC0SubExp.Uniform.Defs` for the uniform form: the encodings of CNFs and proofs as words,
  the two bounds and `OutputsWithin`, over Mathlib's Turing machines). Everything
  in the import closure of the challenge is the trusted "vocabulary" of the certificate.
* `Solution.lean` imports the whole library and proves each challenge statement by the
  corresponding library theorem (`:= TC0SubExp.<name> <args>`).
* `config.json` lists the theorem names and the permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`.

Comparator checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (all constants occurring in the statement are identical in both environments)
and that its proof uses only the permitted axioms. Each challenge statement is copied verbatim
(binders, implicitness, hypothesis order, universe levels) from the library theorem; the
`open` lines of each section reproduce the context of the source module so both files
elaborate to identical kernel terms.

## How to run

```sh
# once: the tools in ../comparator-tools/ (the comparator binary, lean4export built for this
# Lean version, and landrun or Comparator's fake-landrun shim; see the head of script/comparator.sh)
./script/comparator.sh          # builds Challenge and Solution, exports, runs the checker
lake build Challenge Solution   # fast iteration on the two files
```

The expected last line of the output is `Your solution is okay!`.

## Mapping: paper label → challenge theorem → library theorem

| Paper label | `TC0SubExp.Challenge.` | Library theorem (`TC0SubExp.`) | Module |
|---|---|---|---|
| `thm:uniform`, stated for unsatisfiable CNFs: one machine writes a refutation of every unsatisfiable CNF within the size bound and the width bounds | `thm_uniform` | `Uniform.uniformMainTheorem` | `Uniform.Top.Final` |
| Theorem A (arbitrary CNFs), stated for unsatisfiable CNFs: the time and the size of the written refutation are at most $2^{C\,L/\log_2\log_2(L+4)}(\lvert F\rvert+2)^C$ in the number $L$ of literal occurrences | `thm_uniform_A` | `Uniform.uniformTheorem_arbitrary` | `Uniform.Top.TheoremAB` |
| Theorem B (fixed width), stated for unsatisfiable CNFs: the same machine for all $k$; for every $k$ the time and the size are at most $2^{f(n)}(\lvert F\rvert+2)^C$ with $f(n)=o(n)$ | `thm_uniform_B` | `Uniform.uniformTheorem_fixedWidth` | `Uniform.Top.TheoremAB` |
| `thm:main`, strengthened: one refutation, the size form and the width form, an absolute depth | `thm_main_strong` | `mainTheorem_strong` | `ArithImpl.MainStrong` |
| the same with the depth `4546` written out | `thm_main_strong_depth` | `mainTheorem_strong_depth` | `ArithImpl.MainStrong` |
| the same with the number of occurring variables in the width form | `thm_main_strong_occurring` | `mainTheorem_strong_occurring` | `ArithImpl.MainCorollaries` |
| derivations of entailed clauses | `thm_main_derivation` | `mainTheorem_derivation` | `ArithImpl.MainCorollaries` |
| `cor:csp` (Boolean constraint systems) | `cor_csp` | `mainTheorem_csp` | `ArithImpl.MainCorollaries` |
| `thm:main` (Theorem 1.1), without hypothesis, written out | `thm_main_explicit` | `mainTheorem_explicit` | `ArithImpl.MainUnconditional` |
| `thm:main` (Theorem 1.1), relative to an arithmetic package | `thm_main` | `mainTheorem` | `Main.MainTheorem` |
| `eq:densemain` ($g_k(n)=o(n)$, in Theorem 1.1) | `thm_g_little_o` | `g_isLittleO` | `Main.GLittleO` |
| `thm:ptk-sound` | `thm_ptk_sound` | `PTK.Refutation.not_satisfiable` | `Proof.Soundness` |
| `lem:A-top` | `lem_A_top` | `Kernel.opA_top` | `Kernel.Swap` |

`thm_main_explicit` is the main statement written out; no arithmetic package occurs in it, and
its import closure is `TC0SubExp.Defs` only. A successful check certifies the theorem without
hypothesis. `thm_main` is `MainTheorem`, that is `∀ A : ArithPackage, MainTheoremFor A`: the
theorem relative to the explicit hypothesis `ArithPackage` (an instance,
`ArithImpl.arithPackage`, is constructed in the library; `thm_main_explicit` is `thm_main`
applied to it).

`thm_main_strong_depth` is the headline of the strengthened form (2026-11-30): for every
unsatisfiable CNF one refutation of depth at most `4546` whose size is bounded in the number of
literal occurrences (no bound on the width or on the occurrences) and, for every `k` at least
the width, by `2^(C_k g_k(n)) (|F|+2)^(C_k)`. The statements `thm_main_derivation`, `cor_csp`
and `thm_main_strong_occurring` use the definitions of `TC0SubExp.Defs.Extensions` (entailment
of a clause, Boolean constraint systems and their canonical CNF, the number of occurring
variables), which are therefore part of the trusted vocabulary.

Not included: the size form and the
width form on their own (`mainTheorem_size`, `mainTheorem_width`: they are weaker than
`thm_main_strong`), the bounded-occurrence and linear-size corollaries
(`mainTheorem_explicit_of_strong`, `mainTheorem_linear`), and the simulation by ordinary Frege
or cut-LK (not formalized).

## Maintenance

When a library theorem's statement changes, update the corresponding challenge statement
(never the library to fit the challenge) and regenerate the proof line in `Solution.lean`; the
argument list is the challenge's explicit binders in order. Add the new theorem name to
`config.json`, update the table above and `home_page/comparator.html`, then re-run
`./script/comparator.sh` and record the result on the certificate page.

## Status

2026-12-02, commit `a47fd01` (branch `tc0-paper`; the sources of the first public release, after
the whole library was rebuilt): `./script/comparator.sh` ends with

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

for the thirteen theorems of `config.json`. Tools: Comparator `865edc1`, lean4export `v4.35.0`,
`fake-landrun` (macOS, **no sandbox**); 377 s with the library already built (518 modules). A
sandboxed run has not been made.

The same day, after a change of comments in one module (commit `982fd97`), the run was repeated
with the same result (362 s).

Earlier: 2026-12-02, commit `b76b966` (branch `tc0-paper`): `./script/comparator.sh` ends with

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

for the thirteen theorems of `config.json`: the eleven of the run below, `thm_uniform_A` and
`thm_uniform_B` (Theorems A and B: the uniform form with the time and the size of the written
refutation, for arbitrary CNFs and for fixed width; stated for unsatisfiable CNFs). Tools:
Comparator `865edc1`, lean4export `v4.35.0`, `fake-landrun` (macOS, **no sandbox**); 389 s with
the library already built (518 modules). A sandboxed run has not been made.

Earlier: 2026-12-02, commit `e9a7f3f` (branch `tc0-paper`): `./script/comparator.sh` ends with

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

for the eleven theorems of `config.json`: the ten below and `thm_uniform` (the uniform form,
`Uniform.UniformMainTheorem`: stated for unsatisfiable CNFs).
Tools: Comparator `865edc1`, lean4export `v4.35.0`, `fake-landrun` (macOS, **no sandbox**);
375 s with the library already built (517 modules). A sandboxed run has not been made.

Earlier: 2026-11-30, commit `c0789f7` (branch `tc0-paper`): `./script/comparator.sh` ends with

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

for the ten theorems of `config.json` (`thm_ptk_sound`, `lem_A_top`, `thm_main`,
`thm_main_explicit`, `thm_main_strong`, `thm_main_strong_depth`, `thm_main_derivation`,
`cor_csp`, `thm_main_strong_occurring`, `thm_g_little_o`). Tools: Comparator `865edc1`,
lean4export `v4.35.0`, `fake-landrun` (macOS, **no sandbox**); 211 s with the library already
built. A sandboxed run has not been made.

Earlier: 2026-11-29, commit `57809af`: `./script/comparator.sh` ends with

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

for the five theorems of `config.json` (`thm_ptk_sound`, `lem_A_top`, `thm_main`,
`thm_main_explicit`, `thm_g_little_o`). Tools: Comparator `865edc1`, lean4export `v4.35.0`,
`fake-landrun` (macOS, no sandbox); 206 s with the library already built. (An earlier run of the
same day, commit `3d2cc04`, accepted the four theorems without `thm_main_explicit`.)

Since Lean v4.35.0 Comparator is part of Lake (`lake comparator --config comparator/config.json`,
sandboxed with `bwrap`, Linux only); the standalone tool used by `script/comparator.sh` is
deprecated upstream. A sandboxed run needs a Linux machine with `bwrap`; none was available
to us, and such a run has not been made.
