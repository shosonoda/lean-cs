/-
Comparator challenge: the results of the paper, each stated as the theorem of the library
`TC0SubExp` that the paper names for it, with the proof replaced by `sorry`.
`comparator/Solution.lean` proves each of them from the library.

What is stated here (the criteria, with their reasons, are in `comparator/README.md`):

* The results of the paper, that is, the statements that a reader cites: Theorems A and B and
  the uniform theorem (`thm:uniform`); the existence theorems of the introduction (the size
  form, the width form and the main theorem: `thm:size`, `thm:width`, `thm:main`);
  `g_k(n) = o(n)` (`thm:glittleo`) and the five corollaries of the main theorem (`cor:occ`,
  `cor:linear`, `sec12:occurring`, `cor:csp`, `cor:derive`); the soundness of PTK
  (`thm:ptk-sound`), which shows that the notion of refutation in all of them is not vacuous.
  Statements of the paper are cited by their labels (for example `thm:uniform`), which do not
  change between versions of the paper; "Theorem A" and "Theorem B" are the two main theorems.
  The page https://shosonoda.github.io/lean-cs/tc0-subexp/paper.html lists every label with its
  number in the current version of the paper and the declarations it names; the paper lists
  the declarations by statement in an appendix (`app:names`).
* Each in the form of the library theorem, with the depth as a numeral; when a statement of the
  paper makes several claims that are separate theorems of the library, each claim is here.
* Only statements that can be written over the definition modules imported below.
* Not here: the steps of the proofs (the lemmas, the propositions and the theorems from the
  section on tools for building derivations (`sec:tools`) to the section on the network theorem
  (`sec:network`)). They are proved in the library, and Comparator replays them as
  dependencies of the solution, but their statements are not compared with a challenge.
* Three statements of earlier states of the development are kept at the end (`thm_main`,
  `thm_main_explicit`, `lem_A_top`), and `thm_main_strong` beside the main theorem (`thm:main`).

Import **only the definition modules** of the library: everything in the import closure
of this file is the trusted "vocabulary" of the certificate, so no theorem module should
be needed to state the results. Each statement is copied verbatim (binders, implicitness,
hypothesis order, universe levels) from the corresponding library theorem, and the
`open` lines of each section reproduce the context of the source module, so that both
files elaborate to identical kernel terms.

The vocabulary of the uniform statements is `TC0SubExp.Uniform.Defs` (the encodings of CNFs
and of proofs as words, the two bounds, `OutputsWithin`), which imports definition modules and
Mathlib's Turing machines only. The uniform statements are about unsatisfiable CNFs.

History: four statements on 2026-11-29, five the same day, ten on 2026-11-30 (the strengthened
main theorem and its extensions), eleven and then thirteen on 2026-12-02 (the uniform form;
Theorems A and B), twenty-one on 2026-12-03 (every result of the paper in the form of its
library theorem).
-/
import TC0SubExp.Defs
import TC0SubExp.Uniform.Defs

namespace TC0SubExp.Challenge

/-! ## Soundness of PTK (`thm:ptk-sound`) (`Proof.Soundness`) -/

universe u

/-- **Soundness of PTK (`thm:ptk-sound`), first claim**. If every sequent of the hypotheses is true
under an assignment $\sigma$, then every line of a PTK derivation from these hypotheses is true
under $\sigma$ (`PTK.IsDerivation.sound`). -/
theorem thm_ptk_sound_derivation {V : Type u} {hyps : Set (Sequent V)} {π : PTK.Derivation V}
    (σ : V → Bool) (h : PTK.IsDerivation hyps π) (hh : ∀ H ∈ hyps, H.eval σ = true) :
    ∀ S ∈ π, S.eval σ = true := sorry

/-- **Soundness of PTK (`thm:ptk-sound`), second claim**. A CNF that has a PTK refutation is
unsatisfiable (`PTK.Refutation.not_satisfiable`). -/
theorem thm_ptk_sound {n : ℕ} {F : CNF n} (π : PTK.Refutation F) : ¬ F.Satisfiable :=
  sorry

/-! ## The size form, the width form and the main theorem (`thm:size`, `thm:width`,
`thm:main`): the existence theorems (`ArithImpl.MainStrong`) -/

/-- **Size form (`thm:size`)**. There is an absolute constant $C$ such that every
unsatisfiable CNF $F$, of any width and with any number of occurrences, has a PTK refutation of
depth at most $4546$ and size at most $2^{C m/\log_2\log_2(m+4)}(|F|+2)^{C}$, $m$ the number of
literal occurrences (`mainTheorem_size_depth`). -/
theorem thm_size :
    ∃ C : ℕ, ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C :=
  sorry

/-- **Width form (`thm:width`)**. For every $k$ there is a constant $C$ such that
every unsatisfiable CNF $F$ of width at most $k$ on $n$ declared variables has a PTK refutation
of depth at most $4544$ and size at most $2^{C g_k(n)}(|F|+2)^{C}$ (`mainTheorem_width_depth`;
the paper states the depth $4546$). -/
theorem thm_width :
    ∀ k : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (F : CNF n), F.width ≤ k → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4544 ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C :=
  sorry

/-- **Main theorem (`thm:main`)**. There are a constant $C_0$ and a function $C$
such that every unsatisfiable CNF $F$ on $n$ declared variables, of any width and with any
number of occurrences, has one PTK refutation of depth at most $4546$ whose size is at most
$2^{C_0 m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$, $m$ the number of literal occurrences, and at most
$2^{C(k) g_k(n)}(|F|+2)^{C(k)}$ for every $k$ that bounds the width of $F$
(`mainTheorem_strong_depth`). -/
theorem thm_main_strong_depth :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k :=
  sorry

/-- The main theorem with an existentially quantified depth $D$ in place of $4546$
(`mainTheorem_strong`; kept from an earlier state of the challenge). -/
theorem thm_main_strong :
    ∃ (D C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ D ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k :=
  sorry

/-! ## The theorem $g_k(n)=o(n)$ (`thm:glittleo`) and the five corollaries of the main theorem
(`Main.GLittleO`, `ArithImpl.MainStrong`, `ArithImpl.MainCorollaries`) -/

/-- **The theorem $g_k(n)=o(n)$ (`thm:glittleo`)**. The exponent is sublinear: $g_k(n)=o(n)$
for every $k$ (`g_isLittleO : GLittleO`). -/
theorem thm_g_little_o : GLittleO := sorry

/-- **Corollary on bounded occurrence (`cor:occ`)**. For every $k$ there are $C$ and a
function $C'$ such that every unsatisfiable CNF $F$ of width at most $k$ on $n$ declared
variables has a PTK refutation of depth at most $4546$ and size at most $2^{C g_k(n)}(|F|+2)^C$,
and of size at most $2^{C'(\Delta) n/\log_2\log_2(n+4)}(|F|+2)^{C'(\Delta)}$ when every variable
occurs in at most $\Delta$ clauses (`mainTheorem_explicit_of_strong`). -/
theorem cor_occ :
    ∀ k : ℕ, ∃ (C : ℕ) (Cs : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n),
      F.width ≤ k → ¬ F.Satisfiable →
        ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C ∧
          ∀ Δ : ℕ, F.maxOcc ≤ Δ →
            (π.size : ℝ) ≤
              (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent n) * ((F.encLength : ℝ) + 2) ^ Cs Δ :=
  sorry

/-- **Corollary on linear size (`cor:linear`)**. There is an absolute constant $C_0$ such
that for every $a$, every unsatisfiable CNF $F$ on $n$ declared variables with at most $a\,n$
literal occurrences, of any width, has a PTK refutation of depth at most $4546$ and size at most
$2^{C_0 a\,n/\log_2\log_2(n+4)}(|F|+2)^{C_0}$ (`mainTheorem_linear`). -/
theorem cor_linear :
    ∃ C₀ : ℕ, ∀ (a n : ℕ) (F : CNF n), F.numLits ≤ a * n → ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * ((a : ℝ) * sparseExponent n)) *
            ((F.encLength : ℝ) + 2) ^ C₀ :=
  sorry

/-- **Corollary on occurring variables (`sec12:occurring`)**: the main theorem with the
width form also in the number of occurring variables (`mainTheorem_strong_occurring`). -/
theorem thm_main_strong_occurring :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k ∧
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k F.numOccVars) *
            ((F.encLength : ℝ) + 2) ^ C k :=
  sorry

/-- **Corollary on constraint systems (`cor:csp`, Boolean)**. For every arity bound $k$
there is $C$ such that the canonical CNF of every unsatisfiable constraint system $P$ of arity
at most $k$, with arbitrary predicates, has a PTK refutation of depth at most $4546$ and size at
most $2^{C M/\log_2\log_2(M+4)}(|P|+2)^C$, $M$ the number of incidences, and at most
$2^{C g_k(n)}(|P|+2)^C$ (`mainTheorem_csp`). -/
theorem cor_csp :
    ∀ k : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (P : CSP n), P.arity ≤ k → ¬ P.Satisfiable →
      ∃ π : PTK.Refutation P.toCNF, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * sparseExponent P.numIncidences) *
          ((P.encLength : ℝ) + 2) ^ C ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((P.encLength : ℝ) + 2) ^ C :=
  sorry

/-- **Corollary on derivations (`cor:derive`), first claim**. If a CNF $F$ entails a clause
$c$, then $F$ together with the unit clauses of the complementary literals of $c$ is
unsatisfiable (`CNF.not_satisfiable_of_entails`). -/
theorem cor_derive_unsat {n : ℕ} {F : CNF n} {c : Clause n} (h : F.Entails c) :
    ¬ (F ++ c.negUnits).Satisfiable := sorry

/-- **Corollary on derivations (`cor:derive`), second claim**. For $d\ge1$: a PTK refutation of
depth $d$ and size $s$ of $F$ together with the unit clauses of the complementary literals of
$c=(a_1,\dots,a_j)$ gives a PTK derivation of $\Rightarrow a_1,\dots,a_j$ from the clause
sequents of $F$ of depth $d$ and size $(4j+16)\,s$ (`PTK.Derives.of_negUnits`). -/
theorem cor_derive_transfer {n : ℕ} {F : CNF n} {c : Clause n} {d s : ℕ} (hd : 1 ≤ d)
    (h : PTK.Derives (F ++ c.negUnits).hyps d s Sequent.empty) :
    PTK.Derives F.hyps d (s * (4 * c.length + 16)) c.toSequent := sorry

/-- **Corollary on derivations (`cor:derive`), third claim**. If a CNF $F$ entails a clause $c$,
then $\Rightarrow c$ has a PTK derivation from the clause sequents of $F$ of depth at most
$4546$ and of size within the bounds of the main theorem for $F\wedge\neg c$
(`mainTheorem_derivation`). -/
theorem thm_main_derivation :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n) (c : Clause n), F.Entails c →
      ∃ s : ℕ, PTK.Derives F.hyps 4546 s c.toSequent ∧
        (s : ℝ) ≤ (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent (F ++ c.negUnits).numLits) *
          (((F ++ c.negUnits).encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, (F ++ c.negUnits).width ≤ k →
          (s : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) *
            (((F ++ c.negUnits).encLength : ℝ) + 2) ^ C k :=
  sorry

/-! ## The uniform theorem (`thm:uniform`) and Theorems A and B (`Uniform.Defs`,
`Uniform.Top.Final`, `Uniform.Top.TheoremAB`) -/

section Uniform

open Turing Filter Asymptotics TC0SubExp.Uniform

/-- **Uniform theorem (`thm:uniform`)**. There are a multi-stack machine $M$ of
Mathlib with finite alphabets, a constant $C_0$ and constants $C(k)$ such that for every
unsatisfiable CNF $F$ on $n$ declared variables there are a PTK refutation $\pi$ of $F$ of
depth at most $4546$ and a number $t$ such that $M$, started on the word of $F$, halts within
$t$ steps with the word of $\pi$, and both $t$ and the size of $\pi$ are at most
$2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$, $m$ the number of literal occurrences, and at most
$2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ for every $k$ at least the width of $F$
(`Uniform.uniformMainTheorem_sized`). The statement is about unsatisfiable formulas. -/
theorem thm_uniform_sized :
    ∃ (M : TM2ComputableAux Bool Bool) (C₀ : ℕ) (C : ℕ → ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
        ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
          OutputsWithin M (encCNF F) (encProof π.lines) t ∧
          (t : ℝ) ≤ sizeBound C₀ F ∧ (π.size : ℝ) ≤ sizeBound C₀ F ∧
          ∀ k : ℕ, F.width ≤ k →
            (t : ℝ) ≤ widthBound C k F ∧ (π.size : ℝ) ≤ widthBound C k F :=
  sorry

/-- **Uniform theorem (`thm:uniform`), the bounds on the time**. There are a deterministic
multi-stack Turing machine with
finite alphabets, a constant $C_0$ and constants $C(k)$ such that for every unsatisfiable CNF
$F$ the machine, started on the word of $F$, halts within $t$ steps with the word of a PTK
refutation of $F$ of depth at most $4546$ on its output stack, where
$t\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ in the number $m$ of literal occurrences and
$t\le2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ for every $k$ at least the width of $F$
(`Uniform.UniformMainTheorem`, `Uniform/Defs.lean`). The statement is about unsatisfiable
formulas. -/
theorem thm_uniform : Uniform.UniformMainTheorem := sorry

/-- **Theorem A (arbitrary CNFs)**. One machine and one constant $C$: for every
unsatisfiable CNF $F$ with $L$ literal occurrences the machine, started on the word of $F$,
halts within $t$ steps with the word of a PTK refutation $\pi$ of $F$ of depth at most $4546$,
and both $t$ and the size of $\pi$ are at most $2^{C\,L/\log_2\log_2(L+4)}(|F|+2)^{C}$. No
bound on the width of the clauses or on the occurrences of the variables. -/
theorem thm_uniform_A :
    ∃ (M : TM2ComputableAux Bool Bool) (C : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
        ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
          OutputsWithin M (encCNF F) (encProof π.lines) t ∧
          (t : ℝ) ≤
            (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C ∧
          (π.size : ℝ) ≤
            (2 : ℝ) ^ ((C : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C :=
  sorry

/-- **Theorem B (fixed width)**. One machine, the same for all $k$: for every
$k$ there are a constant $C$ and a function $f$ with $f(n)=o(n)$ such that for every
unsatisfiable CNF $F$ of width at most $k$ on $n$ declared variables the machine halts within
$t$ steps with the word of a PTK refutation $\pi$ of $F$ of depth at most $4546$, and both $t$
and the size of $\pi$ are at most $2^{f(n)}(|F|+2)^{C}$. No bound on the number of clauses or
on the occurrences of the variables. -/
theorem thm_uniform_B :
    ∃ M : TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ k : ℕ, ∃ (C : ℕ) (f : ℕ → ℝ), f =o[atTop] (fun n : ℕ => (n : ℝ)) ∧
        ∀ (n : ℕ) (F : CNF n), F.width ≤ k → ¬ F.Satisfiable →
          ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
            OutputsWithin M (encCNF F) (encProof π.lines) t ∧
            (t : ℝ) ≤ (2 : ℝ) ^ f n * ((F.encLength : ℝ) + 2) ^ C ∧
            (π.size : ℝ) ≤ (2 : ℝ) ^ f n * ((F.encLength : ℝ) + 2) ^ C :=
  sorry

end Uniform

/-! ## Kept from earlier states of the challenge (`Main.MainTheorem`,
`ArithImpl.MainUnconditional`, `Kernel.Swap`)

Two earlier forms of the main theorem, for widths $k\ge2$ with an occurrence bound, and one
sample identity of the section on the determinantal input. By the criteria above they would
not be added today; they stay because they were certified in the earlier runs. -/

/-- An earlier form of the main theorem, relative to an arithmetic package. For every
arithmetic package and every $k\ge2$: every unsatisfiable CNF of
width at most $k$ has a PTK refutation of constant depth and size
$2^{C g_k(n)}(|F|+2)^C$, and of size $2^{C_\Delta n/\log\log(n+4)}(|F|+2)^{C_\Delta}$ when
every variable occurs in at most $\Delta$ clauses (`MainTheorem`, `Defs/Statement.lean`). -/
theorem thm_main : MainTheorem := sorry

/-- The same without hypothesis and written out (no arithmetic package occurs). For every
$k\ge2$ there are $D$, $C$ and a function $C'$ such that every unsatisfiable CNF $F$ of width at
most $k$ on $n$ declared variables has a PTK refutation of depth at most $D$ and size at most
$2^{C g_k(n)}(|F|+2)^C$, and of size at most
$2^{C'(\Delta) n/\log_2\log_2(n+4)}(|F|+2)^{C'(\Delta)}$ when every variable occurs in at most
$\Delta$ clauses (`mainTheorem_explicit`, `ArithImpl/MainUnconditional.lean`). The corollary on
bounded occurrence (`cor:occ`) is the same with the depth $4546$ and for every $k$. -/
theorem thm_main_explicit :
    ∀ k : ℕ, 2 ≤ k → ∃ (D C : ℕ) (Cs : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n),
      F.width ≤ k → ¬ F.Satisfiable →
        ∃ π : PTK.Refutation F, π.depth ≤ D ∧
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C ∧
          ∀ Δ : ℕ, F.maxOcc ≤ Δ →
            (π.size : ℝ) ≤
              (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent n) * ((F.encLength : ℝ) + 2) ^ Cs Δ :=
  sorry

open Kernel in
/-- One identity of the lemma on layers (`sec06:lem-layers`). The top window operator is the
antipodal swap: $A_D = \tau_{[D]}$ (`Kernel.opA_top`). -/
theorem lem_A_top (D : ℕ) : opA D D = tau Finset.univ := sorry

end TC0SubExp.Challenge
