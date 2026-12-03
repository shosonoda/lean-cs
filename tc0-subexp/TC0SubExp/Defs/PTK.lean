import TC0SubExp.Defs.CNF
import TC0SubExp.Defs.Formula

/-!
# The propositional threshold calculus PTK

Definition module: sequents, the inference rules of PTK, derivations in the sequence
presentation, their size and depth, the judgement `PTK[d, s] ⊢ Γ ⇒ Δ` and refutations of CNFs.
The system is the one of Section `sec:ptk` of the paper (Definition `sec02:ptk`), a sequent
presentation of the system PTK of Cook–Nguyen, *Logical Foundations of Proof Complexity*,
Section X.4.1.

## Sequents

A sequent `Γ ⟹ Δ` is a pair of **lists** of formulas; it holds under an assignment if some
formula of `Γ` is false or some formula of `Δ` is true. Its size is the total size of its
formulas plus one (for the arrow; commas are not counted), its depth the maximal depth of its
formulas.

## Rules (`PTK.Rule`)

A term `r : PTK.Rule V` is one *instance* of a rule, with its premises `r.premises` (a list of
sequents) and its conclusion `r.conclusion`. Principal formulas are written at the head of the
lists, on both sides. With `j : ℕ`, formulas `A`, `q` and lists of formulas `As`, `p`, `Γ`,
`Δ`, `Γ'`, `Δ'`:

| constructor | premises | conclusion | condition |
| --- | --- | --- | --- |
| `ax A` | none | `A ⟹ A` | |
| `top As` | none | `⟹ thr 0 As` | |
| `bot j As` | none | `thr j As ⟹` | `As.length < j` |
| `struct Γ Δ Γ' Δ'` | `Γ ⟹ Δ` | `Γ' ⟹ Δ'` | `Γ ⊆ Γ'`, `Δ ⊆ Δ'` |
| `negL A Γ Δ` | `Γ ⟹ A, Δ` | `¬A, Γ ⟹ Δ` | |
| `negR A Γ Δ` | `A, Γ ⟹ Δ` | `Γ ⟹ ¬A, Δ` | |
| `cut A Γ Δ` | `Γ ⟹ A, Δ` and `A, Γ ⟹ Δ` | `Γ ⟹ Δ` | |
| `andL As Γ Δ` | `As, Γ ⟹ Δ` | `thr m As, Γ ⟹ Δ` | `m = As.length` |
| `andR As Γ Δ` | `Γ ⟹ A, Δ` for each `A` in `As` | `Γ ⟹ thr m As, Δ` | `m = As.length` |
| `orL As Γ Δ` | `A, Γ ⟹ Δ` for each `A` in `As` | `thr 1 As, Γ ⟹ Δ` | |
| `orR As Γ Δ` | `Γ ⟹ As, Δ` | `Γ ⟹ thr 1 As, Δ` | |
| `thrL j q p Γ Δ` | `thr (j+1) p, Γ ⟹ Δ` and `q, thr j p, Γ ⟹ Δ` | `thr (j+1) (q :: p), Γ ⟹ Δ` | |
| `thrR j q p Γ Δ` | `Γ ⟹ q, thr (j+1) p, Δ` and `Γ ⟹ thr j p, Δ` | `Γ ⟹ thr (j+1) (q :: p), Δ` | |

Here `Γ ⊆ Γ'` is list inclusion: every formula of `Γ` occurs in `Γ'`.

### Relation to the standard presentation (Cook–Nguyen's PTK)

The rules are those of the paper. The comparison with the standard presentation is Remark
`sec02:standard` of the paper.

* `thrL`, `thrR` are the two usual threshold rules, with the usual `j` equal to
  `j + 1` here, `m = p.length + 1`, `U = thr (j+1) p = T_{m-1,j}(p)` and
  `V = thr j p = T_{m-1,j-1}(p)`. The usual rules are stated for `1 < j < m`; here they are
  available for **every** `j ≥ 1` and every argument list `q :: p` (also `p = []`). The additional
  instances are sound (`PTK.Rule.sound`) and are derivable with `O(m)` lines, without new depth,
  from the Boolean rules, the constant axioms and cut (remark; not formalized).
* `andL`, `andR`, `orL`, `orR` are the Boolean rules for the boundary cases `j = m` and `j = 1`
  (the "all-left", "all-right", "one-left", "one-right" rules of unbounded fan-in sequent
  calculi), also for `m = 0` and `m = 1`.
* `ax` is the initial sequent `A ⟹ A` for an arbitrary formula `A` (not only for a variable).
  `top` and `bot` are the initial sequents for the constants: `T_{m,0}` is true and
  `T_{m,j}` is false for `j > m`, so `⟹ T_{m,0}(As)` and
  `T_{m,j}(As) ⟹` (`j > m`) play the role of `⟹ ⊤` and `⊥ ⟹`.
* `struct` is **one** structural rule that contains weakening, exchange (any permutation) and
  contraction, on both sides. Conversely a `struct` step is simulated by
  `O((|Γ| + |Γ'| + |Δ| + |Δ'|)²)` elementary structural steps (weakening by one formula,
  exchange of two adjacent formulas, contraction of two adjacent equal formulas) on sequents
  that are not larger than `Γ', Γ ⟹ Δ, Δ'`, so this choice changes proof size polynomially and
  the depth not at all. (Remark; the simulation is not formalized.)
* Points that could not be checked against the book:
  the exact form of the initial sequents and of the Boolean rules; whether the book restricts
  the indices of the threshold rules exactly to `1 < j < m`; whether `m = 0` is a legal fan-in;
  whether the argument order of a threshold connective is significant (here it is: arguments
  form a list, and permuting them is a derivable, not a primitive, step).

## Derivations

A derivation from a set `hyps` of sequents is a list of sequents (`PTK.Derivation`), each of
which is in `hyps` or is the conclusion of a rule instance all of whose premises occur **earlier**
in the list (`PTK.IsDerivation`). Lines may be used several times (dag-like). The size of a
derivation is the sum of the sizes of its lines, its depth the maximal depth of a formula in it.
`PTK.Derives hyps d s S` is the paper's `PTK[d, s] ⊢ S` relative to `hyps`: some derivation from
`hyps` has last line `S`, depth at most `d` and size at most `s`. A refutation of a CNF `F`
(`PTK.Refutation F`) is a derivation of the empty sequent from the clause sequents
`⟹ ℓ₁, …, ℓ_k` of `F`.

The shape of these definitions (lists of lines justified from earlier lines, symbol-counting
size with one symbol per line, clauses as hypotheses) follows the definition modules
`RefWPHP_IsPKDerivation` and `RefWPHP_Supplement_cnfCedents` of the calculus PK on Prove2Me
(Apache-2.0); the rules are different (two-sided sequents, negation, threshold rules).

The last section contains the basic lemmas used to build derivations line by line: unfolding
equations, the size and depth of an appended derivation, and "a derivation extended by a
justified line is a derivation".
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Sequents -/

/-- A sequent `Γ ⟹ Δ`: two lists of formulas, the antecedent `ante = Γ` and the succedent
`succ = Δ`. It asserts that if all formulas of `Γ` are true then some formula of `Δ` is true. -/
@[blueprint "def:ptk-sequent"
  (statement := /-- A \emph{sequent} $\Gamma\Rightarrow\Delta$ is a pair of finite lists of
    formulas, the antecedent $\Gamma$ and the succedent $\Delta$. It is read as: if all formulas
    of $\Gamma$ are true then some formula of $\Delta$ is true. The empty sequent $\Rightarrow$
    is false. -/)]
structure Sequent (V : Type u) : Type u where
  /-- The antecedent `Γ` of `Γ ⟹ Δ`. -/
  ante : List (Formula V)
  /-- The succedent `Δ` of `Γ ⟹ Δ`. -/
  succ : List (Formula V)
  deriving DecidableEq, Repr

/-- `Γ ⟹ Δ` is the sequent with antecedent `Γ` and succedent `Δ`. -/
scoped infix:50 " ⟹ " => Sequent.mk

namespace Sequent

variable {V : Type u}

/-- The empty sequent `⟹`, which is false under every assignment. -/
@[blueprint "def:ptk-sequent-empty"
  (statement := /-- The \emph{empty sequent} $\Rightarrow$ has empty antecedent and empty
    succedent. -/)]
abbrev empty : Sequent V := [] ⟹ []

instance : Inhabited (Sequent V) := ⟨empty⟩

/-- The truth value of a sequent: some antecedent formula is false or some succedent formula is
true. -/
@[blueprint "def:ptk-sequent-eval"
  (statement := /-- A sequent $\Gamma\Rightarrow\Delta$ is true under an assignment $\sigma$ iff
    some formula of $\Gamma$ is false under $\sigma$ or some formula of $\Delta$ is true under
    $\sigma$. -/)]
def eval (σ : V → Bool) (S : Sequent V) : Bool :=
  !(S.ante.all (Formula.eval σ)) || S.succ.any (Formula.eval σ)

/-- The size of a sequent: the sizes of all its formulas, plus one for the arrow. -/
@[blueprint "def:ptk-sequent-size"
  (statement := /-- The \emph{size} of a sequent $\Gamma\Rightarrow\Delta$ is
    $1+\sum_{A\in\Gamma}|A|+\sum_{B\in\Delta}|B|$ (one symbol for the arrow; sums over the
    lists, with multiplicity). -/)]
def size (S : Sequent V) : ℕ := sizeList S.ante + sizeList S.succ + 1

/-- The depth of a sequent: the maximal depth of its formulas (`0` for the empty sequent). -/
@[blueprint "def:ptk-sequent-depth"
  (statement := /-- The \emph{depth} of a sequent is the maximum of the depths of its formulas
    ($0$ for the empty sequent). -/)]
def depth (S : Sequent V) : ℕ := max (depthList S.ante) (depthList S.succ)

end Sequent

/-! ### Clause sequents of a CNF -/

/-- The sequent `⟹ ℓ₁, …, ℓ_k` of a clause `(ℓ₁, …, ℓ_k)`. -/
@[blueprint "def:ptk-clause-sequent"
  (statement := /-- The sequent of a clause $(\ell_1,\dots,\ell_k)$ is
    $\Rightarrow\ell_1,\dots,\ell_k$, with the literals as formulas ($x_i$ or $\neg x_i$) in the
    order of the clause. -/)]
def Clause.toSequent {n : ℕ} (C : Clause n) : Sequent (Fin n) := [] ⟹ Formula.ofClause C

/-- The list of the clause sequents of a CNF. -/
@[blueprint "def:ptk-cnf-sequents"
  (statement := /-- The \emph{clause sequents} of a CNF $F$ are the sequents
    $\Rightarrow\ell_1,\dots,\ell_k$ of its clauses. -/)]
def CNF.clauseSequents {n : ℕ} (F : CNF n) : List (Sequent (Fin n)) := F.map Clause.toSequent

/-- The set of the clause sequents of a CNF: the hypotheses of a refutation of the CNF. -/
@[blueprint "def:ptk-cnf-hyps"
  (statement := /-- The set of the clause sequents of a CNF $F$; these are the hypotheses of a
    refutation of $F$. -/)]
def CNF.hyps {n : ℕ} (F : CNF n) : Set (Sequent (Fin n)) := {S | S ∈ F.clauseSequents}

instance {n : ℕ} (F : CNF n) (S : Sequent (Fin n)) : Decidable (S ∈ F.hyps) :=
  inferInstanceAs (Decidable (S ∈ F.clauseSequents))

namespace PTK

variable {V : Type u}

/-! ### Rules -/

/-- The instances of the inference rules of PTK. See the module docstring for the table of
premises and conclusions and for the comparison with the standard presentation. -/
@[blueprint "def:ptk-rules"
  (statement := /-- The \emph{rules of PTK}. $A,q$ are formulas, $\Gamma,\Delta,\Gamma',\Delta'$
    and $\mathbf A=(A_1,\dots,A_m)$, $\mathbf p=(p_1,\dots,p_{m-1})$ are lists of formulas,
    $j\ge0$.
    \begin{itemize}
    \item Initial sequents (no premise): $A\Rightarrow A$; $\ \Rightarrow T_{m,0}(\mathbf A)$;
      $\ T_{m,j}(\mathbf A)\Rightarrow$ for $j>m$.
    \item Structural rule (weakening, exchange and contraction on both sides): from
      $\Gamma\Rightarrow\Delta$ infer $\Gamma'\Rightarrow\Delta'$, if every formula of $\Gamma$
      occurs in $\Gamma'$ and every formula of $\Delta$ occurs in $\Delta'$.
    \item Negation: from $\Gamma\Rightarrow A,\Delta$ infer $\neg A,\Gamma\Rightarrow\Delta$;
      from $A,\Gamma\Rightarrow\Delta$ infer $\Gamma\Rightarrow\neg A,\Delta$.
    \item Cut: from $\Gamma\Rightarrow A,\Delta$ and $A,\Gamma\Rightarrow\Delta$ infer
      $\Gamma\Rightarrow\Delta$.
    \item Conjunction ($j=m$): from $A_1,\dots,A_m,\Gamma\Rightarrow\Delta$ infer
      $T_{m,m}(\mathbf A),\Gamma\Rightarrow\Delta$; from the $m$ sequents
      $\Gamma\Rightarrow A_i,\Delta$ infer $\Gamma\Rightarrow T_{m,m}(\mathbf A),\Delta$.
    \item Disjunction ($j=1$): from the $m$ sequents $A_i,\Gamma\Rightarrow\Delta$ infer
      $T_{m,1}(\mathbf A),\Gamma\Rightarrow\Delta$; from
      $\Gamma\Rightarrow A_1,\dots,A_m,\Delta$ infer $\Gamma\Rightarrow T_{m,1}(\mathbf A),\Delta$.
    \item Threshold rules, for every $j\ge1$ and $m\ge1$, with $U=T_{m-1,j}(\mathbf p)$ and
      $V=T_{m-1,j-1}(\mathbf p)$:
      \[
      \frac{U,\Gamma\Rightarrow\Delta\qquad q,V,\Gamma\Rightarrow\Delta}
        {T_{m,j}(q,\mathbf p),\Gamma\Rightarrow\Delta},\qquad
      \frac{\Gamma\Rightarrow q,U,\Delta\qquad \Gamma\Rightarrow V,\Delta}
        {\Gamma\Rightarrow T_{m,j}(q,\mathbf p),\Delta}.
      \]
    \end{itemize}
    These are the rules of the paper. The standard presentation states the threshold rules for
    $1<j<m$ only; the other instances, and the single structural rule, are derivable from the
    standard rules with polynomial overhead in size and none in depth (Remark
    \texttt{sec02:standard}). -/)]
inductive Rule (V : Type u) : Type u
  /-- Initial sequent `A ⟹ A`. -/
  | ax (A : Formula V)
  /-- Initial sequent `⟹ thr 0 As` (`T_{m,0}` is true). -/
  | top (As : List (Formula V))
  /-- Initial sequent `thr j As ⟹` for `j > m` (`T_{m,j}` is false). -/
  | bot (j : ℕ) (As : List (Formula V)) (h : As.length < j)
  /-- Structural rule: from `Γ ⟹ Δ` infer `Γ' ⟹ Δ'` when `Γ ⊆ Γ'` and `Δ ⊆ Δ'` as lists
  (weakening, exchange, contraction). -/
  | struct (Γ Δ Γ' Δ' : List (Formula V)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
  /-- Negation left: from `Γ ⟹ A, Δ` infer `¬A, Γ ⟹ Δ`. -/
  | negL (A : Formula V) (Γ Δ : List (Formula V))
  /-- Negation right: from `A, Γ ⟹ Δ` infer `Γ ⟹ ¬A, Δ`. -/
  | negR (A : Formula V) (Γ Δ : List (Formula V))
  /-- Cut: from `Γ ⟹ A, Δ` and `A, Γ ⟹ Δ` infer `Γ ⟹ Δ`. -/
  | cut (A : Formula V) (Γ Δ : List (Formula V))
  /-- Conjunction left: from `A₁, …, A_m, Γ ⟹ Δ` infer `T_{m,m}(A₁, …, A_m), Γ ⟹ Δ`. -/
  | andL (As Γ Δ : List (Formula V))
  /-- Conjunction right: from `Γ ⟹ Aᵢ, Δ` for all `i` infer `Γ ⟹ T_{m,m}(A₁, …, A_m), Δ`. -/
  | andR (As Γ Δ : List (Formula V))
  /-- Disjunction left: from `Aᵢ, Γ ⟹ Δ` for all `i` infer `T_{m,1}(A₁, …, A_m), Γ ⟹ Δ`. -/
  | orL (As Γ Δ : List (Formula V))
  /-- Disjunction right: from `Γ ⟹ A₁, …, A_m, Δ` infer `Γ ⟹ T_{m,1}(A₁, …, A_m), Δ`. -/
  | orR (As Γ Δ : List (Formula V))
  /-- Threshold left: from `thr (j+1) p, Γ ⟹ Δ` and `q, thr j p, Γ ⟹ Δ` infer
  `thr (j+1) (q :: p), Γ ⟹ Δ`. -/
  | thrL (j : ℕ) (q : Formula V) (p Γ Δ : List (Formula V))
  /-- Threshold right: from `Γ ⟹ q, thr (j+1) p, Δ` and `Γ ⟹ thr j p, Δ` infer
  `Γ ⟹ thr (j+1) (q :: p), Δ`. -/
  | thrR (j : ℕ) (q : Formula V) (p Γ Δ : List (Formula V))

namespace Rule

/-- The premises of a rule instance. -/
@[blueprint "def:ptk-rule-premises"
  (statement := /-- The list of premises of an instance of a rule of PTK (empty for the initial
    sequents, one sequent per argument for conjunction right and disjunction left). -/)]
def premises : Rule V → List (Sequent V)
  | ax _ => []
  | top _ => []
  | bot _ _ _ => []
  | struct Γ Δ _ _ _ _ => [Γ ⟹ Δ]
  | negL A Γ Δ => [Γ ⟹ A :: Δ]
  | negR A Γ Δ => [A :: Γ ⟹ Δ]
  | cut A Γ Δ => [Γ ⟹ A :: Δ, A :: Γ ⟹ Δ]
  | andL As Γ Δ => [As ++ Γ ⟹ Δ]
  | andR As Γ Δ => As.map fun A => Γ ⟹ A :: Δ
  | orL As Γ Δ => As.map fun A => A :: Γ ⟹ Δ
  | orR As Γ Δ => [Γ ⟹ As ++ Δ]
  | thrL j q p Γ Δ => [thr (j + 1) p :: Γ ⟹ Δ, q :: thr j p :: Γ ⟹ Δ]
  | thrR j q p Γ Δ => [Γ ⟹ q :: thr (j + 1) p :: Δ, Γ ⟹ thr j p :: Δ]

/-- The conclusion of a rule instance. -/
@[blueprint "def:ptk-rule-conclusion"
  (statement := /-- The conclusion of an instance of a rule of PTK. -/)]
def conclusion : Rule V → Sequent V
  | ax A => [A] ⟹ [A]
  | top As => [] ⟹ [thr 0 As]
  | bot j As _ => [thr j As] ⟹ []
  | struct _ _ Γ' Δ' _ _ => Γ' ⟹ Δ'
  | negL A Γ Δ => neg A :: Γ ⟹ Δ
  | negR A Γ Δ => Γ ⟹ neg A :: Δ
  | cut _ Γ Δ => Γ ⟹ Δ
  | andL As Γ Δ => thr As.length As :: Γ ⟹ Δ
  | andR As Γ Δ => Γ ⟹ thr As.length As :: Δ
  | orL As Γ Δ => thr 1 As :: Γ ⟹ Δ
  | orR As Γ Δ => Γ ⟹ thr 1 As :: Δ
  | thrL j q p Γ Δ => thr (j + 1) (q :: p) :: Γ ⟹ Δ
  | thrR j q p Γ Δ => Γ ⟹ thr (j + 1) (q :: p) :: Δ

end Rule

/-- `Step prev S`: the sequent `S` follows by one rule of PTK from sequents of the list `prev`,
i.e. `S` is the conclusion of a rule instance all of whose premises are in `prev`. -/
@[blueprint "def:ptk-step"
  (statement := /-- A sequent $S$ \emph{follows by one inference} from a list $L$ of sequents if
    $S$ is the conclusion of an instance of a rule of PTK all of whose premises occur in $L$. -/)]
def Step (prev : List (Sequent V)) (S : Sequent V) : Prop :=
  ∃ r : Rule V, r.conclusion = S ∧ ∀ P ∈ r.premises, P ∈ prev

/-! ### Derivations -/

/-- A (candidate) derivation in the sequence presentation: a list of sequents, the lines. -/
@[blueprint "def:ptk-derivation-lines"
  (statement := /-- In the sequence presentation, a proof is a finite list of sequents, its
    \emph{lines}. -/)]
abbrev Derivation (V : Type u) : Type u := List (Sequent V)

/-- `IsDerivation hyps π`: every line of `π` is a hypothesis (an element of `hyps`) or follows by
one rule from **earlier** lines. Earlier lines may be used any number of times (dag-like). -/
@[blueprint "def:ptk-derivation"
  (statement := /-- A list $\pi=(S_0,\dots,S_{t-1})$ of sequents is a \emph{PTK derivation from a
    set $\mathcal H$ of sequents} if for every $i<t$ the line $S_i$ belongs to $\mathcal H$ or
    follows by one inference from $(S_0,\dots,S_{i-1})$. A line may be used as a premise any
    number of times (the proof is dag-like). -/)]
def IsDerivation (hyps : Set (Sequent V)) (π : Derivation V) : Prop :=
  ∀ (i : ℕ) (h : i < π.length), π[i] ∈ hyps ∨ Step (π.take i) π[i]

namespace Derivation

/-- The size of a derivation: the sum of the sizes of its lines, i.e. the number of all symbol
occurrences (every occurrence of every formula is counted, plus one symbol per line). -/
@[blueprint "def:ptk-size"
  (statement := /-- The \emph{size} of a proof $\pi=(S_0,\dots,S_{t-1})$ is $\sum_{i<t}|S_i|$,
    the total number of symbols: all occurrences of all formulas in all lines are counted, and
    one more symbol per line. In particular $t\le|\pi|$. -/)]
def size (π : Derivation V) : ℕ := (π.map Sequent.size).sum

/-- The depth of a derivation: the maximal depth of a formula in one of its lines. -/
@[blueprint "def:ptk-depth"
  (statement := /-- The \emph{depth} of a proof is the maximum of the depths of all formulas in
    all its lines (not only of the cut formulas); $0$ for the empty list. -/)]
def depth (π : Derivation V) : ℕ := (π.map Sequent.depth).foldr max 0

end Derivation

/-- `Derives hyps d s S`, the paper's `PTK[d, s] ⊢ S` (from the hypotheses `hyps`): there is a
derivation from `hyps` with last line `S`, in which every formula has depth at most `d`, and
whose size is at most `s`. -/
@[blueprint "def:ptk-derives"
  (statement := /-- $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\Delta$: there is a PTK
    derivation from $\mathcal H$ whose last line is $\Gamma\Rightarrow\Delta$, of depth at most
    $d$ (every formula of every line has depth $\le d$) and of size at most $s$. -/)]
def Derives (hyps : Set (Sequent V)) (d s : ℕ) (S : Sequent V) : Prop :=
  ∃ π : Derivation V, IsDerivation hyps π ∧ π.getLast? = some S ∧
    Derivation.depth π ≤ d ∧ Derivation.size π ≤ s

/-- A PTK refutation of a CNF `F`: a derivation of the empty sequent from the clause sequents of
`F`. -/
@[blueprint "def:refutation"
  (statement := /-- A \emph{PTK refutation} of a CNF $F$ is a PTK derivation from the clause
    sequents of $F$ whose last line is the empty sequent. -/)]
structure Refutation {n : ℕ} (F : CNF n) where
  /-- The lines of the refutation. -/
  lines : Derivation (Fin n)
  /-- The lines form a derivation from the clause sequents of `F`. -/
  isDerivation : IsDerivation F.hyps lines
  /-- The last line is the empty sequent. -/
  last_empty : lines.getLast? = some Sequent.empty

/-- The size (number of symbols) of a refutation. -/
@[blueprint "def:refutation-size"
  (statement := /-- The size of a refutation is the size of its list of lines. -/)]
def Refutation.size {n : ℕ} {F : CNF n} (π : Refutation F) : ℕ := Derivation.size π.lines

/-- The depth of a refutation: the maximal depth of a formula in it. -/
@[blueprint "def:refutation-depth"
  (statement := /-- The depth of a refutation is the depth of its list of lines. -/)]
def Refutation.depth {n : ℕ} {F : CNF n} (π : Refutation F) : ℕ := Derivation.depth π.lines

end PTK

/-! ### Basic lemmas: unfolding, appending, extending by a line -/

namespace Sequent

variable {V : Type u}

@[blueprint "lem:ptk-sequent-eval-iff"
  (statement := /-- A sequent $\Gamma\Rightarrow\Delta$ is true under $\sigma$ iff: if every
    formula of $\Gamma$ is true under $\sigma$, then some formula of $\Delta$ is. -/)]
theorem eval_eq_true_iff (σ : V → Bool) (S : Sequent V) :
    S.eval σ = true ↔
      ((∀ A ∈ S.ante, A.eval σ = true) → ∃ B ∈ S.succ, B.eval σ = true) := by
  rw [← List.all_eq_true, ← List.any_eq_true, Sequent.eval]
  cases S.ante.all (Formula.eval σ) <;> simp

@[simp, blueprint "lem:ptk-sequent-eval-empty"
  (statement := /-- The empty sequent is false under every assignment. -/)]
theorem eval_empty (σ : V → Bool) : (empty : Sequent V).eval σ = false := rfl

@[simp, blueprint "lem:ptk-sequent-size-mk"
  (statement := /-- $|\Gamma\Rightarrow\Delta|=|\Gamma|+|\Delta|+1$, where the size of a list of
    formulas is the sum of the sizes. -/)]
theorem size_mk (Γ Δ : List (Formula V)) : (Γ ⟹ Δ).size = sizeList Γ + sizeList Δ + 1 := rfl

@[simp, blueprint "lem:ptk-sequent-depth-mk"
  (statement := /-- The depth of $\Gamma\Rightarrow\Delta$ is the maximum of the depths of the
    lists $\Gamma$ and $\Delta$. -/)]
theorem depth_mk (Γ Δ : List (Formula V)) :
    (Γ ⟹ Δ).depth = max (depthList Γ) (depthList Δ) := rfl

@[blueprint "lem:ptk-sequent-size-pos"
  (statement := /-- Every sequent has size at least $1$. -/)]
theorem size_pos (S : Sequent V) : 0 < S.size := Nat.succ_pos _

@[blueprint "lem:ptk-sequent-depth-le-iff"
  (statement := /-- A sequent has depth at most $d$ iff each of its formulas has. -/)]
theorem depth_le_iff {S : Sequent V} {d : ℕ} :
    S.depth ≤ d ↔ (∀ A ∈ S.ante, A.depth ≤ d) ∧ ∀ B ∈ S.succ, B.depth ≤ d := by
  rw [Sequent.depth, max_le_iff, depthList_le_iff, depthList_le_iff]

end Sequent

@[simp, blueprint "lem:ptk-clause-sequent-eval"
  (statement := /-- The sequent of a clause is true under $\sigma$ iff the clause is. -/)]
theorem Clause.eval_toSequent {n : ℕ} (σ : Fin n → Bool) (C : Clause n) :
    C.toSequent.eval σ = C.eval σ := by
  have h : (fun l : Lit n => σ l.1 == l.2) = Lit.eval σ := rfl
  simp [Clause.toSequent, Sequent.eval, Formula.ofClause, Clause.eval, List.any_map,
    Function.comp_def, h]

@[blueprint "lem:ptk-cnf-mem-hyps"
  (statement := /-- A sequent is a clause sequent of $F$ iff it is the sequent of a clause of
    $F$. -/)]
theorem CNF.mem_hyps_iff {n : ℕ} {F : CNF n} {S : Sequent (Fin n)} :
    S ∈ F.hyps ↔ ∃ C ∈ F, C.toSequent = S := by
  simp [CNF.hyps, CNF.clauseSequents]

namespace PTK

variable {V : Type u} {hyps hyps' : Set (Sequent V)} {π π₁ π₂ : Derivation V} {S : Sequent V}

@[blueprint "lem:ptk-step-of-rule"
  (statement := /-- The conclusion of a rule instance follows by one inference from every list
    that contains its premises. -/)]
theorem Step.of_rule {prev : List (Sequent V)} (r : Rule V) (h : ∀ P ∈ r.premises, P ∈ prev) :
    Step prev r.conclusion :=
  ⟨r, rfl, h⟩

@[blueprint "lem:ptk-step-mono"
  (statement := /-- If $S$ follows by one inference from a list $L$ and every sequent of $L$
    occurs in $L'$, then $S$ follows by one inference from $L'$. -/)]
theorem Step.mono {prev prev' : List (Sequent V)} (h : Step prev S) (hsub : prev ⊆ prev') :
    Step prev' S := by
  obtain ⟨r, hr, hP⟩ := h
  exact ⟨r, hr, fun P hPr => hsub (hP P hPr)⟩

namespace Derivation

@[simp, blueprint "lem:ptk-size-nil"
  (statement := /-- The empty list of lines has size $0$. -/)]
theorem size_nil : size ([] : Derivation V) = 0 := rfl

@[simp, blueprint "lem:ptk-size-cons"
  (statement := /-- $|(S,\pi)|=|S|+|\pi|$. -/)]
theorem size_cons (S : Sequent V) (π : Derivation V) : size (S :: π) = S.size + size π := by
  simp [size]

@[simp, blueprint "lem:ptk-size-append"
  (statement := /-- The size of a concatenation of two lists of lines is the sum of their
    sizes. -/)]
theorem size_append (π₁ π₂ : Derivation V) : size (π₁ ++ π₂) = size π₁ + size π₂ := by
  simp [size]

@[blueprint "lem:ptk-size-concat"
  (statement := /-- Appending one line $S$ to $\pi$ increases the size by $|S|$. -/)]
theorem size_concat (π : Derivation V) (S : Sequent V) : size (π ++ [S]) = size π + S.size := by
  simp

@[blueprint "lem:ptk-size-le-of-mem"
  (statement := /-- The size of a line is at most the size of the proof. -/)]
theorem size_le_of_mem (h : S ∈ π) : S.size ≤ size π :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

@[blueprint "lem:ptk-length-le-size"
  (statement := /-- The number of lines of a proof is at most its size. -/)]
theorem length_le_size (π : Derivation V) : π.length ≤ size π := by
  induction π with
  | nil => simp
  | cons S π ih =>
    have := S.size_pos
    simp only [List.length_cons, size_cons]
    omega

@[simp, blueprint "lem:ptk-depth-nil"
  (statement := /-- The empty list of lines has depth $0$. -/)]
theorem depth_nil : depth ([] : Derivation V) = 0 := rfl

@[simp, blueprint "lem:ptk-depth-cons"
  (statement := /-- The depth of $(S,\pi)$ is the maximum of the depths of $S$ and $\pi$. -/)]
theorem depth_cons (S : Sequent V) (π : Derivation V) :
    depth (S :: π) = max S.depth (depth π) := rfl

@[simp, blueprint "lem:ptk-depth-append"
  (statement := /-- The depth of a concatenation of two lists of lines is the maximum of their
    depths. -/)]
theorem depth_append (π₁ π₂ : Derivation V) :
    depth (π₁ ++ π₂) = max (depth π₁) (depth π₂) := by
  induction π₁ with
  | nil => simp
  | cons S π₁ ih => simp [ih, max_assoc]

@[blueprint "lem:ptk-depth-concat"
  (statement := /-- The depth of $\pi$ extended by one line $S$ is the maximum of the depths of
    $\pi$ and $S$. -/)]
theorem depth_concat (π : Derivation V) (S : Sequent V) :
    depth (π ++ [S]) = max (depth π) S.depth := by
  simp

@[blueprint "lem:ptk-depth-le-iff"
  (statement := /-- A proof has depth at most $d$ iff each of its lines has. -/)]
theorem depth_le_iff {d : ℕ} : depth π ≤ d ↔ ∀ S ∈ π, S.depth ≤ d := by
  induction π with
  | nil => simp
  | cons S π ih => simp [ih]

@[blueprint "lem:ptk-depth-le-of-mem"
  (statement := /-- The depth of a line is at most the depth of the proof. -/)]
theorem depth_le_of_mem (h : S ∈ π) : S.depth ≤ depth π :=
  depth_le_iff.1 le_rfl S h

end Derivation

@[simp, blueprint "lem:ptk-derivation-nil"
  (statement := /-- The empty list is a derivation from every set of hypotheses. -/)]
theorem isDerivation_nil : IsDerivation hyps ([] : Derivation V) := by
  intro i h
  simp at h

@[blueprint "lem:ptk-derivation-concat-iff"
  (statement := /-- The list $\pi$ extended by one line $S$ is a derivation from $\mathcal H$ iff
    $\pi$ is one and $S$ is in $\mathcal H$ or follows by one inference from $\pi$. -/)]
theorem isDerivation_concat_iff :
    IsDerivation hyps (π ++ [S]) ↔ IsDerivation hyps π ∧ (S ∈ hyps ∨ Step π S) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at this
    · have := h π.length (by simp)
      simpa using this
  · rintro ⟨h, hS⟩ i hi
    rcases Nat.lt_or_ge i π.length with hlt | hge
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
      exact h i hlt
    · have hi' : i = π.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst hi'
      simpa using hS

@[blueprint "lem:ptk-derivation-concat"
  (statement := /-- A derivation extended by one justified line (a hypothesis, or a sequent that
    follows by one inference from the lines) is a derivation. -/)]
theorem IsDerivation.concat (h : IsDerivation hyps π) (hS : S ∈ hyps ∨ Step π S) :
    IsDerivation hyps (π ++ [S]) :=
  isDerivation_concat_iff.2 ⟨h, hS⟩

@[blueprint "lem:ptk-derivation-concat-hyp"
  (statement := /-- A derivation from $\mathcal H$ extended by a sequent of $\mathcal H$ is a
    derivation from $\mathcal H$. -/)]
theorem IsDerivation.concat_hyp (h : IsDerivation hyps π) (hS : S ∈ hyps) :
    IsDerivation hyps (π ++ [S]) :=
  h.concat (Or.inl hS)

@[blueprint "lem:ptk-derivation-concat-rule"
  (statement := /-- A derivation extended by the conclusion of a rule instance whose premises
    are among its lines is a derivation. -/)]
theorem IsDerivation.concat_rule (h : IsDerivation hyps π) (r : Rule V)
    (hr : ∀ P ∈ r.premises, P ∈ π) : IsDerivation hyps (π ++ [r.conclusion]) :=
  h.concat (Or.inr (Step.of_rule r hr))

@[blueprint "lem:ptk-derivation-split"
  (statement := /-- A list $\pi$ of sequents is a derivation from $\mathcal H$ iff for every
    decomposition $\pi=(\pi_0,S,\pi_1)$ the line $S$ is in $\mathcal H$ or follows by one
    inference from $\pi_0$. -/)]
theorem isDerivation_iff_forall_split :
    IsDerivation hyps π ↔
      ∀ (pre : List (Sequent V)) (S : Sequent V) (post : List (Sequent V)),
        π = pre ++ S :: post → S ∈ hyps ∨ Step pre S := by
  constructor
  · rintro h pre S post rfl
    have := h pre.length (by simp)
    simpa using this
  · intro h i hi
    exact h (π.take i) π[i] (π.drop (i + 1)) (by simp)

@[blueprint "lem:ptk-derivation-prefix"
  (statement := /-- An initial segment of a derivation is a derivation. -/)]
theorem IsDerivation.of_append_left (h : IsDerivation hyps (π₁ ++ π₂)) : IsDerivation hyps π₁ := by
  rw [isDerivation_iff_forall_split] at h ⊢
  rintro pre S post rfl
  exact h pre S (post ++ π₂) (by simp)

@[blueprint "lem:ptk-derivation-append"
  (statement := /-- The concatenation of two derivations from $\mathcal H$ is a derivation from
    $\mathcal H$. -/)]
theorem IsDerivation.append (h₁ : IsDerivation hyps π₁) (h₂ : IsDerivation hyps π₂) :
    IsDerivation hyps (π₁ ++ π₂) := by
  rw [isDerivation_iff_forall_split] at h₂ ⊢
  intro pre S post hsplit
  rcases List.append_eq_append_iff.1 hsplit with ⟨a', rfl, ha'⟩ | ⟨c', rfl, hc'⟩
  · -- the line lies in `π₂`, after the lines `a'` of `π₂`
    exact (h₂ a' S post ha').imp_right fun hs => hs.mono (by simp)
  · cases c' with
    | nil =>
      -- the line is the first line of `π₂`
      exact (h₂ [] S post (by simpa using hc'.symm)).imp_right fun hs => hs.mono (by simp)
    | cons T c' =>
      -- the line lies in `π₁`
      obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 hc'
      exact isDerivation_iff_forall_split.1 h₁ pre S c' rfl

@[blueprint "lem:ptk-derivation-mono"
  (statement := /-- A derivation from $\mathcal H$ is a derivation from every
    $\mathcal H'\supseteq\mathcal H$. -/)]
theorem IsDerivation.mono (h : IsDerivation hyps π) (hsub : hyps ⊆ hyps') :
    IsDerivation hyps' π :=
  fun i hi => (h i hi).imp_left fun hS => hsub hS

end PTK

end TC0SubExp
