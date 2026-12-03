# Comparator certificate

This directory holds a [Comparator](https://github.com/leanprover/comparator)
challenge/solution pair certifying that the results of the paper are proved in the
library `TC0SubExp` from the standard axioms only.

* `Challenge.lean` states the results of the paper (which statements, and why these, is said
  in the next section), each as a `theorem` of `namespace TC0SubExp.Challenge` with the proof
  replaced by `sorry`. It imports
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

## What the challenge contains: the criteria

The documentation of the tool says what a successful check rests on and leaves the choice of the
statements to the author of the challenge. The chapter
[Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) of the
Lean reference defines a challenge as "a Lean file that contains the theorem statements for the
proofs to be checked" and requires that this file and everything it imports, directly or
through other imports, be trusted or validated by hand; it adds that Lean can establish that a
statement has been proven, but not whether it is the intended statement. So each statement of
the challenge costs a reader the definitions that it uses, and gains that the reader need not
read anything else. The criteria below (2026-12-03) follow from this.

1. **The results of the paper are in the challenge.** A result is a statement that a reader
   cites:
   - Theorems A and B and the uniform theorem (Theorem 13.1);
   - the existence theorems of the introduction (Theorems 1.1, 1.2 and 1.3);
   - $g_k(n)=o(n)$ (Theorem 12.10) and the corollaries of the main theorem (Corollaries 12.11
     to 12.15);
   - the soundness of PTK (Theorem 2.7): without it a refutation could be anything, so it
     belongs to the meaning of all the others.
2. **Each result is stated as the library theorem that the paper names for it**, with the depth
   as a numeral. When a statement of the paper makes several claims that are separate theorems
   of the library, each claim is a statement of the challenge (Theorem 2.7: two;
   Corollary 12.15: three; Theorem B: the theorem and $g_k(n)=o(n)$). A second library theorem
   for the same statement is not added when it only replaces the depth by an existentially
   quantified one or states one part of a joint statement.
3. **A statement is added only if it can be written over the definition modules** that the
   challenge imports. No theorem module is imported, and no definition module is added for the
   sake of an auxiliary statement. The import closure of the challenge is Mathlib and twelve
   modules of the library (about 3,700 lines of 296,000).
4. **The steps of the proofs are not in the challenge**: the lemmas and propositions, the
   theorems of Sections 3 to 11 (the arithmetic package, the certified calculus, the kernel,
   the atlases, the counting identity, the zero tests, the lifting, the networks), the
   intermediate statements of Sections 12 and 13, and the values of constants that the text
   gives after a statement ("one may take $C=\dots$"). They are proved in the library; every
   build checks them with the kernel, and Comparator replays them as dependencies of the
   solution. Their statements are not compared with a challenge, and a reader of the results
   does not need them: to state them the challenge would have to import the vocabulary of the
   proof.
5. **What is not formalized is not in the challenge**: the simulation of PTK by ordinary Frege
   systems or by a sequent calculus with cut, and the simulation of a multi-stack machine by a
   multi-tape Turing machine.
6. **Nothing is removed.** Four statements that were certified in earlier runs stay, although
   by the criteria above they would not be added today: `thm_main` and `thm_main_explicit` (two
   earlier forms of the main theorem, for widths $k\ge2$ with an occurrence bound),
   `thm_main_strong` (Theorem 1.3 with an existentially quantified depth) and `lem_A_top` (one
   identity of Lemma 6.4, the first statement of the challenge).

When the paper gains or changes a result in the sense of 1, the challenge changes with it, in
the same commit as the table below; when the library gains a lemma, it does not.

## How to run

```sh
# once: the tools in ../comparator-tools/ (the comparator binary, lean4export built for this
# Lean version, and landrun or Comparator's fake-landrun shim; see the head of script/comparator.sh)
./script/comparator.sh          # builds Challenge and Solution, exports, runs the checker
lake build Challenge Solution   # fast iteration on the two files
```

The expected last line of the output is `Your solution is okay!`.

## Mapping: statement of the paper → challenge theorem → library theorem

| Statement of the paper | `TC0SubExp.Challenge.` | Library theorem (`TC0SubExp.`) | Module |
|---|---|---|---|
| Theorem A (arbitrary CNFs), stated for unsatisfiable CNFs: the time and the size of the written refutation are at most $2^{C\,L/\log_2\log_2(L+4)}(\lvert F\rvert+2)^C$ in the number $L$ of literal occurrences | `thm_uniform_A` | `Uniform.uniformTheorem_arbitrary` | `Uniform.Top.TheoremAB` |
| Theorem B (fixed width), stated for unsatisfiable CNFs: the same machine for all $k$; for every $k$ the time and the size are at most $2^{f(n)}(\lvert F\rvert+2)^C$ with $f(n)=o(n)$ | `thm_uniform_B` | `Uniform.uniformTheorem_fixedWidth` | `Uniform.Top.TheoremAB` |
| Theorem 1.1 (`thm:size`): the size form, depth `4546` | `thm_size` | `mainTheorem_size_depth` | `ArithImpl.MainStrong` |
| Theorem 1.2 (`thm:width`): the width form; the library proves the depth `4544` | `thm_width` | `mainTheorem_width_depth` | `ArithImpl.MainStrong` |
| Theorem 1.3 (`thm:main`): one refutation of depth at most `4546`, the size form and the width form | `thm_main_strong_depth` | `mainTheorem_strong_depth` | `ArithImpl.MainStrong` |
| Theorem 2.7 (`thm:ptk-sound`), first claim: every line of a derivation from true hypotheses is true | `thm_ptk_sound_derivation` | `PTK.IsDerivation.sound` | `Proof.Soundness` |
| Theorem 2.7, second claim: a CNF with a refutation is unsatisfiable | `thm_ptk_sound` | `PTK.Refutation.not_satisfiable` | `Proof.Soundness` |
| Theorem 12.10 (`thm:glittleo`): $g_k(n)=o(n)$; also the $o(n)$ of Theorems B and 1.2 | `thm_g_little_o` | `g_isLittleO` | `Main.GLittleO` |
| Corollary 12.11 (`cor:occ`): bounded occurrence | `cor_occ` | `mainTheorem_explicit_of_strong` | `ArithImpl.MainStrong` |
| Corollary 12.12 (`cor:linear`): linear size | `cor_linear` | `mainTheorem_linear` | `ArithImpl.MainCorollaries` |
| Corollary 12.13 (`sec12:occurring`): the width form also in the number of occurring variables | `thm_main_strong_occurring` | `mainTheorem_strong_occurring` | `ArithImpl.MainCorollaries` |
| Corollary 12.14 (`cor:csp`): Boolean constraint systems | `cor_csp` | `mainTheorem_csp` | `ArithImpl.MainCorollaries` |
| Corollary 12.15 (`cor:derive`), first claim: $F$ with the negation of an entailed clause is unsatisfiable | `cor_derive_unsat` | `CNF.not_satisfiable_of_entails` | `ArithImpl.MainCorollaries` |
| Corollary 12.15, second claim: a refutation of size $s$ gives a derivation of the clause of size $(4j+16)s$ | `cor_derive_transfer` | `PTK.Derives.of_negUnits` | `ArithImpl.MainCorollaries` |
| Corollary 12.15, third claim: derivations of entailed clauses within the bounds of the main theorem | `thm_main_derivation` | `mainTheorem_derivation` | `ArithImpl.MainCorollaries` |
| Theorem 13.1 (`thm:uniform`), stated for unsatisfiable CNFs: one machine; the time and the size of the written refutation satisfy the size bound and the width bounds | `thm_uniform_sized` | `Uniform.uniformMainTheorem_sized` | `Uniform.Top.TheoremAB` |
| Theorem 13.1, the bounds on the time (`UniformMainTheorem`) | `thm_uniform` | `Uniform.uniformMainTheorem` | `Uniform.Top.Final` |
| *kept:* Theorem 1.3 with an existentially quantified depth | `thm_main_strong` | `mainTheorem_strong` | `ArithImpl.MainStrong` |
| *kept:* an earlier form of the main theorem ($k\ge2$, occurrence bound), without hypothesis, written out | `thm_main_explicit` | `mainTheorem_explicit` | `ArithImpl.MainUnconditional` |
| *kept:* the same relative to an arithmetic package | `thm_main` | `mainTheorem` | `Main.MainTheorem` |
| *kept:* one identity of Lemma 6.4 (`sec06:lem-layers`), $A_D=\tau_{[D]}$ | `lem_A_top` | `Kernel.opA_top` | `Kernel.Swap` |

Where the library theorem and the text of the paper differ:

* Theorem B speaks of the machine of Theorem A. `thm_uniform_A` and `thm_uniform_B` are separate
  statements, each with its machine; that one machine serves for both, with the bounds on the
  time and on the size, is `thm_uniform_sized`.
* Theorem 1.2 is stated in the paper with the depth `4546`; `thm_width` has `4544`.
* Corollary 12.11 is stated in the paper for the refutation of Theorem 1.3 with the constant
  $C_0k\Delta$; `cor_occ` has a function $C'(\Delta)$ for every $k$.
* The values of constants given after a statement are not part of the statements.

`thm_main_explicit` is the earlier main statement written out; no arithmetic package occurs in
it. `thm_main` is `MainTheorem`, that is `∀ A : ArithPackage, MainTheoremFor A`: the
theorem relative to the explicit hypothesis `ArithPackage` (an instance,
`ArithImpl.arithPackage`, is constructed in the library; `thm_main_explicit` is `thm_main`
applied to it).

The statements of Corollaries 12.13 to 12.15 use the definitions of
`TC0SubExp.Defs.Extensions` (entailment of a clause, Boolean constraint systems and their
canonical CNF, the number of occurring variables), which are therefore part of the trusted
vocabulary.

Not included, by criterion 2: the size form and the width form with an existentially quantified
depth (`mainTheorem_size`, `mainTheorem_width`), the width form in the number of occurring
variables on its own (`mainTheorem_width_occurring`), and the facts about the canonical CNF of
a constraint system that the paper cites with Corollary 12.14 (`CSP.eval_toCNF`,
`CSP.size_toCNF_le`, `CSP.width_toCNF_le`). By criteria 4 and 5: the steps of the proofs and
the simulations that are not formalized.

## Maintenance

When a library theorem's statement changes, update the corresponding challenge statement
(never the library to fit the challenge) and regenerate the proof line in `Solution.lean`; the
argument list is the challenge's explicit binders in order. Add the new theorem name to
`config.json`, update the table above and `home_page/comparator.html`, then re-run
`./script/comparator.sh` and record the result on the certificate page. A statement is added
to the challenge by the criteria above, not because it is easy to add.

## Status

2026-12-03, commit `b151599` (branch `tc0-paper`; the challenge extended by the criteria above,
the library unchanged): `./script/comparator.sh` ends with

```
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

for the twenty-one theorems of `config.json`: the thirteen of the run below and
`thm_uniform_sized`, `thm_size`, `thm_width`, `thm_ptk_sound_derivation`, `cor_occ`,
`cor_linear`, `cor_derive_unsat`, `cor_derive_transfer`. Tools: Comparator `865edc1`,
lean4export `v4.35.0`, `fake-landrun` (macOS, **no sandbox**); 339 s with the library already
built (518 modules). A sandboxed run has not been made.

The same day, after a revision of the comments and docstrings of the library and of the docstring
of `thm_uniform` in the challenge and the solution (commit `9ffeae5`; no statement and no code
changed, the whole library rebuilt), the run was repeated with the same result (338 s).

Earlier: 2026-12-02, commit `a47fd01` (branch `tc0-paper`; the sources of the first public release, after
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
