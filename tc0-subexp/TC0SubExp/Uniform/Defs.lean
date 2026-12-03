import TC0SubExp.Defs.PTK
import TC0SubExp.Defs.Bounds
import Mathlib.Computability.TuringMachine.Computable

/-!
# The statement of the uniformity theorem

Definition module: the trusted vocabulary of the uniform form of the main theorem
(`TC0SubExp.mainTheorem_strong_depth`): *one Turing machine writes the refutation within the
bounds*. Nothing is proved here. The file imports the definition modules of the library
(`Defs/PTK`, `Defs/Bounds`) and Mathlib only, so that a Comparator challenge can state
`theorem uniform_main : UniformMainTheorem` over it.

## What a reader has to check

1. **The machine model** is Mathlib's: `Turing.FinTM2` (a machine with finitely many stacks),
   `Turing.TM2ComputableAux Bool Bool` (such a machine whose input stack and output stack have
   alphabets in bijection with `Bool`) and `Turing.TM2OutputsInTime` (started with a word on the
   input stack, the first symbol on top, and all other stacks empty, the machine halts after at
   most `t` steps with a given word on the output stack, the first symbol on top, all other
   stacks empty). `OutputsWithin M x y t` is this statement for the words of bits `x` and `y`.
   Mathlib asks finiteness only of the alphabet of the input stack; `UniformMainTheorem` asks it
   of every stack (`∀ i, Finite (M.tm.Γ i)`).
2. **Words.** A word is a list of bits. It is written as a list of *tokens* (`Tok`, ten of
   them), four bits per token (`Tok.bits`, `bitsOf`).
3. **Numbers** (`encNat`): the binary digits, lowest first, no digit for `0` (Mathlib's
   `Nat.bits`), then the token `stop`. For example `6` is `zero one one stop`.
4. **The input** (`encCNF F`, for a CNF `F` on `n` declared variables): `n` tokens `one`, then
   `stop` (the number of declared variables **in unary**); then the clauses. A clause is its
   literals, then `line`. A literal `(i, b)` is the number `i`, then one digit for the sign
   (`one` for the positive literal `xᵢ`, `zero` for `¬xᵢ`).
5. **The output** (`encProof π`, for a list `π` of sequents over the variables
   `x₀, …, x_{n-1}`): the sequents, one after the other. A sequent `Γ ⟹ Δ` is the formulas of
   `Γ`, then `arrow`, the formulas of `Δ`, then `line`. A formula is written in prefix form: the
   variable `xᵢ` is `var` and the number `i`; `¬A` is `neg` and `A`; the threshold formula
   `thr j [A₁, …, A_m]` is `thr`, the number `j`, `open`, the formulas `A₁`, …, `A_m`, `close`.
   The formulas of a list are written one after the other without a separator.
6. **The bounds** (`sizeBound`, `widthBound`) are the two bounds of
   `mainTheorem_strong_depth`, as bounds on the number of steps.

Both encodings are injective (`TC0SubExp/Uniform/Pilot/Target.lean`: `encCNF_injective`,
`encProof_injective`), the word of a CNF has at least `|F| + 1` and at most `(|F| + 2) ^ 2`
tokens (`F.encLength = |F|`), and the word of a list of lines has at least as many tokens as
the list has symbols (`PTK.Derivation.size`). These facts are not needed to read the statement.

## Conventions

* Bits are `Bool`; in the comments `0` is `false` and `1` is `true`.
* Mathlib's stacks are lists whose head is the top. The machine therefore reads the word of the
  CNF from its first bit, and has to push the word of the refutation from its last bit.
* The statement is for unsatisfiable CNFs: nothing is said about satisfiable formulas and about
  words that are not words of CNFs.
-/

namespace TC0SubExp

namespace Uniform

open Turing Formula

/-! ### Words: tokens and bits -/

/-- The ten tokens of the input and output words. Each token is written as four bits. -/
@[blueprint "uni:target-tok"
  (statement := /-- The words of the uniformity theorem are written with ten \emph{tokens}: the
    binary digits \texttt{zero} and \texttt{one}; \texttt{stop} (end of a number); \texttt{var}
    (a variable follows); \texttt{neg} (negation); \texttt{thr} (a threshold connective
    follows); \texttt{open} and \texttt{close} (the brackets around the arguments of a
    threshold); \texttt{arrow} (the arrow of a sequent); \texttt{line} (end of a sequent, end of
    a clause). -/)]
inductive Tok : Type
  /-- a binary digit `0` -/
  | zero
  /-- a binary digit `1` -/
  | one
  /-- end of a number -/
  | stop
  /-- a variable, followed by its index -/
  | var
  /-- a negation, followed by its argument -/
  | neg
  /-- a threshold connective, followed by its index, `open`, the arguments, `close` -/
  | thr
  /-- opens the list of the arguments of a threshold -/
  | open
  /-- closes the list of the arguments of a threshold -/
  | close
  /-- the arrow of a sequent -/
  | arrow
  /-- end of a line (of a sequent of a proof, of a clause of a CNF) -/
  | line
  deriving DecidableEq, Repr

/-- The four bits of a token: the number of the token (`zero` is `0`, …, `line` is `9`) in
binary, lowest bit first. -/
@[blueprint "uni:target-tok-bits"
  (statement := /-- Each token is written as four bits, the binary digits (lowest first) of
    its number in the list \texttt{zero}, \texttt{one}, \texttt{stop}, \texttt{var},
    \texttt{neg}, \texttt{thr}, \texttt{open}, \texttt{close}, \texttt{arrow}, \texttt{line}
    (numbered from $0$ to $9$): $0000$, $1000$, $0100$, $1100$, $0010$, $1010$, $0110$, $1110$,
    $0001$, $1001$. -/)]
def Tok.bits : Tok → List Bool
  | .zero => [false, false, false, false]
  | .one => [true, false, false, false]
  | .stop => [false, true, false, false]
  | .var => [true, true, false, false]
  | .neg => [false, false, true, false]
  | .thr => [true, false, true, false]
  | .open => [false, true, true, false]
  | .close => [true, true, true, false]
  | .arrow => [false, false, false, true]
  | .line => [true, false, false, true]

/-- A word of tokens as a word of bits: four bits per token. -/
@[blueprint "uni:target-bits-of"
  (statement := /-- A word of tokens is written as a word of bits by writing the four bits of
    each token one after the other. -/)]
def bitsOf (w : List Tok) : List Bool := w.flatMap Tok.bits

/-- The token of a binary digit. -/
def Tok.digit : Bool → Tok
  | false => Tok.zero
  | true => Tok.one

/-- A natural number: its binary digits, lowest first (no digit for `0`), then `stop`. -/
@[blueprint "uni:target-enc-nat"
  (statement := /-- A natural number $k$ is written as its binary digits, the lowest first and
    without leading zeros (so $0$ has no digit), followed by the token \texttt{stop}. -/)]
def encNat (k : ℕ) : List Tok := (Nat.bits k).map Tok.digit ++ [Tok.stop]

/-! ### The input word: a CNF -/

/-- A literal: the index of the variable, then one digit for the sign (`one`: positive). -/
@[blueprint "uni:target-enc-lit"
  (statement := /-- A literal $(i,b)$ is written as the number $i$ followed by one digit:
    \texttt{one} for $x_i$ ($b=1$), \texttt{zero} for $\neg x_i$ ($b=0$). -/)]
def encLit {n : ℕ} (l : Lit n) : List Tok := encNat l.1.val ++ [Tok.digit l.2]

/-- A clause: its literals, then `line`. -/
@[blueprint "uni:target-enc-clause"
  (statement := /-- A clause is written as its literals, in the order of the list, followed
    by the token \texttt{line}. -/)]
def encClause {n : ℕ} (C : Clause n) : List Tok := C.flatMap encLit ++ [Tok.line]

/-- The input word of a CNF on `n` declared variables: `n` in **unary** (`n` tokens `one`, then
`stop`), then the clauses. -/
@[blueprint "uni:target-enc-cnf"
  (statement := /-- \emph{The input word.} A CNF $F$ on $n$ declared variables with clauses
    $C_1,\dots,C_m$ is written as $n$ tokens \texttt{one}, the token \texttt{stop}, and the
    words of $C_1,\dots,C_m$; this word of tokens is then written in bits. The number of
    declared variables is in unary, so the word has more than $|F|$ tokens, where $|F|$ is the
    encoding length of $F$; it has at most $(|F|+2)^2$ tokens. -/)]
def encCNF {n : ℕ} (F : CNF n) : List Bool :=
  bitsOf (List.replicate n Tok.one ++ [Tok.stop] ++ F.flatMap encClause)

/-! ### The output word: a list of sequents -/

mutual
/-- A formula in prefix form. -/
@[blueprint "uni:target-enc-formula"
  (statement := /-- A formula over the variables $x_0,\dots,x_{n-1}$ is written in prefix
    form: $x_i$ as \texttt{var} followed by the number $i$; $\neg A$ as \texttt{neg} followed by
    the word of $A$; the threshold formula with index $j$ and arguments $A_1,\dots,A_m$ as
    \texttt{thr}, the number $j$, \texttt{open}, the words of $A_1,\dots,A_m$ one after the
    other, \texttt{close}. -/)]
def encFormula {n : ℕ} : Formula (Fin n) → List Tok
  | .var v => Tok.var :: encNat v.val
  | .neg A => Tok.neg :: encFormula A
  | .thr j As => Tok.thr :: (encNat j ++ Tok.open :: (encFormulas As ++ [Tok.close]))
/-- The words of the formulas of a list, one after the other. -/
def encFormulas {n : ℕ} : List (Formula (Fin n)) → List Tok
  | [] => []
  | A :: As => encFormula A ++ encFormulas As
end

/-- A sequent: the antecedent, `arrow`, the succedent, `line`. -/
@[blueprint "uni:target-enc-sequent"
  (statement := /-- A sequent $\Gamma\Rightarrow\Delta$ is written as the words of the
    formulas of $\Gamma$, the token \texttt{arrow}, the words of the formulas of $\Delta$, and
    the token \texttt{line}. -/)]
def encSequent {n : ℕ} (S : Sequent (Fin n)) : List Tok :=
  encFormulas S.ante ++ Tok.arrow :: (encFormulas S.succ ++ [Tok.line])

/-- The output word of a list of lines: the words of the sequents, in bits. -/
@[blueprint "uni:target-enc-proof"
  (statement := /-- \emph{The output word.} A list of sequents (the lines of a proof) is
    written as the words of its sequents one after the other; this word of tokens is then
    written in bits. Every symbol counted by the size of the proof is at least one token. -/)]
def encProof {n : ℕ} (π : PTK.Derivation (Fin n)) : List Bool := bitsOf (π.flatMap encSequent)

/-! ### Machines -/

/-- `M`, started on the word `x`, halts after at most `t` steps with the word `y` on its output
stack and all other stacks empty: Mathlib's `TM2OutputsInTime`. -/
@[blueprint "uni:target-outputs-within"
  (statement := /-- Let $M$ be a multi-stack Turing machine of Mathlib (`Turing.FinTM2`) whose
    input and output stacks have the alphabet $\{0,1\}$. \emph{$M$ outputs $y$ on $x$ within
    $t$ steps} if $M$, started with the word $x$ on its input stack (first bit on top) and all
    other stacks empty, halts after at most $t$ steps with the word $y$ on its output stack
    (first bit on top) and all other stacks empty. -/)]
def OutputsWithin (M : TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

/-! ### The bounds -/

/-- The bound in the number of literal occurrences (no hypothesis on the formula): the first
size bound of `mainTheorem_strong_depth`, with the constant `C₀`. -/
@[blueprint "uni:target-size-bound"
  (statement := /-- For a constant $C_0$ and a CNF $F$ with $m$ literal occurrences and
    encoding length $|F|$: $\;2^{C_0\,m/\log_2\log_2(m+4)}\,(|F|+2)^{C_0}$. -/)]
noncomputable def sizeBound (C₀ : ℕ) {n : ℕ} (F : CNF n) : ℝ :=
  (2 : ℝ) ^ ((C₀ : ℝ) * sparseExponent F.numLits) * ((F.encLength : ℝ) + 2) ^ C₀

/-- The bound in the number of variables, for a width bound `k`: the second size bound of
`mainTheorem_strong_depth`, with the constants `C k`. -/
@[blueprint "uni:target-width-bound"
  (statement := /-- For constants $C(k)$, a width bound $k$ and a CNF $F$ on $n$ declared
    variables: $\;2^{C(k)\,g_k(n)}\,(|F|+2)^{C(k)}$. -/)]
noncomputable def widthBound (C : ℕ → ℕ) (k : ℕ) {n : ℕ} (F : CNF n) : ℝ :=
  (2 : ℝ) ^ ((C k : ℝ) * g k n) * ((F.encLength : ℝ) + 2) ^ C k

/-! ### The statement -/

/-- **The uniformity theorem, as a proposition** (stated for unsatisfiable CNFs). There are one
machine `M` of Mathlib with finite alphabets and constants `C₀`, `C`, all chosen before the
formula, such that for every unsatisfiable CNF `F`: started on the word of `F`, the machine
halts with the word of a PTK refutation of `F` of depth at most `4546`, after a number `t` of
steps that satisfies both bounds of `mainTheorem_strong_depth`: `t ≤ sizeBound C₀ F`, and
`t ≤ widthBound C k F` for every `k` that bounds the width of `F`. -/
@[blueprint "uni:main-theorem"
  (statement := /-- \emph{Uniform threshold-Frege construction (machine form).} There are a
    multi-stack Turing machine $M$ of Mathlib (`Turing.FinTM2`) with finite alphabets, a
    constant $C_0\in\mathbb N$ and a function $C\colon\mathbb N\to\mathbb N$ such that for every
    $n\ge0$ and every unsatisfiable CNF $F$ on $n$ declared variables there are a PTK refutation
    $\pi$ of $F$ and a number $t$ with
    \begin{enumerate}
    \item $\mathrm{depth}(\pi)\le4546$;
    \item $M$, started on the input word of $F$, halts after at most $t$ steps with the output
      word of the lines of $\pi$;
    \item $t\le2^{C_0\,m/\log_2\log_2(m+4)}\,(|F|+2)^{C_0}$, where $m$ is the number of literal
      occurrences of $F$;
    \item $t\le2^{C(k)\,g_k(n)}\,(|F|+2)^{C(k)}$ for every $k\ge0$ such that $F$ has width at
      most $k$.
    \end{enumerate}
    Nothing is claimed for satisfiable formulas and for words that are not words of CNFs. -/)]
def UniformMainTheorem : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (C₀ : ℕ) (C : ℕ → ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ (n : ℕ) (F : CNF n), ¬ F.Satisfiable →
      ∃ (π : PTK.Refutation F) (t : ℕ), π.depth ≤ 4546 ∧
        OutputsWithin M (encCNF F) (encProof π.lines) t ∧
        (t : ℝ) ≤ sizeBound C₀ F ∧ ∀ k : ℕ, F.width ≤ k → (t : ℝ) ≤ widthBound C k F

/-! ### Examples (they define nothing) -/

example : encNat 0 = [Tok.stop] := by decide
example : encNat 6 = [Tok.zero, Tok.one, Tok.one, Tok.stop] := by decide
/-- The CNF `(x₀ ∨ ¬x₁)` on two declared variables: `one one stop`, then the literal `x₀`
(`stop one`), the literal `¬x₁` (`one stop zero`), `line`. -/
example : encCNF ([[(0, true), (1, false)]] : CNF 2) =
    bitsOf [Tok.one, Tok.one, Tok.stop, Tok.stop, Tok.one, Tok.one, Tok.stop, Tok.zero,
      Tok.line] := by decide
/-- The sequent `x₀ ⟹ T₁(x₀, ¬x₁)`. -/
example :
    encSequent (([Formula.var 0] ⟹ [Formula.thr 1 [Formula.var 0, Formula.neg (Formula.var 1)]] :
      Sequent (Fin 2))) =
      [Tok.var, Tok.stop, Tok.arrow, Tok.thr, Tok.one, Tok.stop, Tok.open, Tok.var, Tok.stop,
        Tok.neg, Tok.var, Tok.one, Tok.stop, Tok.close, Tok.line] := by
  decide

end Uniform

end TC0SubExp
