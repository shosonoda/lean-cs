/-
Comparator solution: the statements of `comparator/Challenge.lean`, verbatim, each proved by
the corresponding theorem of the library `TC0SubExp` (see `comparator/README.md` for
the mapping).
-/
import TC0SubExp

namespace TC0SubExp.Challenge

/-! ## Sec. 2: the proof system PTK (`Proof.Soundness`) -/

/-- **thm:ptk-sound**. A CNF that has a PTK refutation is unsatisfiable. -/
theorem thm_ptk_sound {n : ℕ} {F : CNF n} (π : PTK.Refutation F) : ¬ F.Satisfiable :=
  π.not_satisfiable

/-! ## Sec. 3: the integer read-trading input (`Kernel.Swap`) -/

open Kernel in
/-- **lem:A-top**. The top window operator is the antipodal swap: $A_D = \tau_{[D]}$. -/
theorem lem_A_top (D : ℕ) : opA D D = tau Finset.univ := opA_top D

/-! ## Theorem 1.1 (`Main.MainTheorem`, `Main.GLittleO`) -/

/-- **thm:main**. For every arithmetic package and every $k\ge2$: every unsatisfiable CNF of
width at most $k$ has a PTK refutation of constant depth and size
$2^{C g_k(n)}(|F|+2)^C$, and of size $2^{C_\Delta n/\log\log(n+4)}(|F|+2)^{C_\Delta}$ when
every variable occurs in at most $\Delta$ clauses (`MainTheorem`, `Defs/Statement.lean`). -/
theorem thm_main : MainTheorem := mainTheorem

/-- **thm:main**, without hypothesis and written out (no arithmetic package occurs). For every
$k\ge2$ there are $D$, $C$ and a function $C'$ such that every unsatisfiable CNF $F$ of width at
most $k$ on $n$ declared variables has a PTK refutation of depth at most $D$ and size at most
$2^{C g_k(n)}(|F|+2)^C$, and of size at most
$2^{C'(\Delta) n/\log_2\log_2(n+4)}(|F|+2)^{C'(\Delta)}$ when every variable occurs in at most
$\Delta$ clauses (`mainTheorem_explicit`, `ArithImpl/MainUnconditional.lean`). -/
theorem thm_main_explicit :
    ∀ k : ℕ, 2 ≤ k → ∃ (D C : ℕ) (Cs : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n),
      F.width ≤ k → ¬ F.Satisfiable →
        ∃ π : PTK.Refutation F, π.depth ≤ D ∧
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C ∧
          ∀ Δ : ℕ, F.maxOcc ≤ Δ →
            (π.size : ℝ) ≤
              (2 : ℝ) ^ ((Cs Δ : ℝ) * sparseExponent n) * ((F.encLength : ℝ) + 2) ^ Cs Δ :=
  mainTheorem_explicit

/-! ## Theorem 1.1, strengthened (`ArithImpl.MainStrong`) -/

/-- **thm:main-strong** (Theorem 1.1, strengthened). There are absolute constants $D$, $C_0$ and
a function $C$ such that every unsatisfiable CNF $F$ on $n$ declared variables, of any width
and with any number of occurrences, has one PTK refutation of depth at most $D$ whose size is
at most $2^{C_0 m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$, $m$ the number of literal occurrences, and
at most $2^{C(k) g_k(n)}(|F|+2)^{C(k)}$ for every $k$ that bounds the width of $F$
(`mainTheorem_strong`, `ArithImpl/MainStrong.lean`). -/
theorem thm_main_strong :
    ∃ (D C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ D ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k :=
  mainTheorem_strong

/-- **thm:main-strong-depth**: the same with the explicit depth $4546$
(`mainTheorem_strong_depth`, `ArithImpl/MainStrong.lean`). -/
theorem thm_main_strong_depth :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k :=
  mainTheorem_strong_depth

/-! ## Extensions of Theorem 1.1 (`ArithImpl.MainCorollaries`) -/

/-- **thm:main-derivation** (derivations instead of refutations). If a CNF $F$ entails a clause
$c$, then $\Rightarrow c$ has a PTK derivation from the clause sequents of $F$ of depth at most
$4546$ and of size within the bounds of the strengthened main theorem for $F\wedge\neg c$
(`mainTheorem_derivation`, `ArithImpl/MainCorollaries.lean`). -/
theorem thm_main_derivation :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n) (c : Clause n), F.Entails c →
      ∃ s : ℕ, PTK.Derives F.hyps 4546 s c.toSequent ∧
        (s : ℝ) ≤ (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent (F ++ c.negUnits).numLits) *
          (((F ++ c.negUnits).encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, (F ++ c.negUnits).width ≤ k →
          (s : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) *
            (((F ++ c.negUnits).encLength : ℝ) + 2) ^ C k :=
  mainTheorem_derivation

/-- **cor:csp** (Boolean constraint systems). For every arity bound $k$ there is $C$ such that
the canonical CNF of every unsatisfiable constraint system $P$ of arity at most $k$, with
arbitrary predicates, has a PTK refutation of depth at most $4546$ and size at most
$2^{C M/\log_2\log_2(M+4)}(|P|+2)^C$, $M$ the number of incidences, and at most
$2^{C g_k(n)}(|P|+2)^C$ (`mainTheorem_csp`, `ArithImpl/MainCorollaries.lean`). -/
theorem cor_csp :
    ∀ k : ℕ, ∃ C : ℕ, ∀ (n : ℕ) (P : CSP n), P.arity ≤ k → ¬ P.Satisfiable →
      ∃ π : PTK.Refutation P.toCNF, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * sparseExponent P.numIncidences) *
          ((P.encLength : ℝ) + 2) ^ C ∧
        (π.size : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * g k n) * ((P.encLength : ℝ) + 2) ^ C :=
  mainTheorem_csp

/-- **thm:main-strong-occurring**: the strengthened main theorem with the width form also in the
number of occurring variables (`mainTheorem_strong_occurring`,
`ArithImpl/MainCorollaries.lean`). -/
theorem thm_main_strong_occurring :
    ∃ (C₀ : ℕ) (C : ℕ → ℕ), ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ π : PTK.Refutation F, π.depth ≤ 4546 ∧
        (π.size : ℝ) ≤
          (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀ ∧
        ∀ k : ℕ, F.width ≤ k →
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k ∧
          (π.size : ℝ) ≤ (2 : ℝ) ^ ((C k : ℝ) * g k F.numOccVars) *
            ((F.encLength : ℝ) + 2) ^ C k :=
  mainTheorem_strong_occurring

/-- **eq:densemain**, the exponent is sublinear: $g_k(n)=o(n)$ for every $k$ (`GLittleO`). -/
theorem thm_g_little_o : GLittleO := g_isLittleO

/-! ## The uniform form (`Uniform.Defs`, `Uniform.Top.Final`) -/

/-- **thm:uniform**. There are a deterministic multi-tape Turing machine with
finite alphabets, a constant $C_0$ and constants $C(k)$ such that for every unsatisfiable CNF
$F$ the machine, started on the word of $F$, halts within $t$ steps with the word of a PTK
refutation of $F$ of depth at most $4546$ on its output tape, where
$t\le2^{C_0\,m/\log_2\log_2(m+4)}(|F|+2)^{C_0}$ in the number $m$ of literal occurrences and
$t\le2^{C(k)\,g_k(n)}(|F|+2)^{C(k)}$ for every $k$ at least the width of $F$
(`Uniform.UniformMainTheorem`, `Uniform/Defs.lean`). The statement is about unsatisfiable
formulas. -/
theorem thm_uniform : Uniform.UniformMainTheorem := Uniform.uniformMainTheorem

/-! ## Theorems A and B: the uniform form with time and size (`Uniform.Top.TheoremAB`) -/

section TheoremAB

open Turing Filter Asymptotics TC0SubExp.Uniform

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
  Uniform.uniformTheorem_arbitrary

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
  Uniform.uniformTheorem_fixedWidth

end TheoremAB

end TC0SubExp.Challenge
