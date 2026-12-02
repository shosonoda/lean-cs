import TC0SubExp.ArithImpl.AddDefs

/-!
# The laws of the addition family (definitions)

Definition module: the **statements** of the PTK lemmas from which the eight derivability
fields of the addition package are obtained, as computable `Law`-valued functions (lists of
hypothesis sequents and of conclusion sequents, `TC0SubExp.Defs.Arith`). The derivability
statements are in `TC0SubExp.ArithImpl.AddLaws*`; every law of this file is tested for validity
on all assignments for small parameters in `TC0SubExp.ArithImpl.AddTest`.

Every law is a function of **arbitrary** bit sequences (or interfaces) over any variables, so
that it can be used at composite operands without a substitution step, and tested at formal
ones.

## Conventions

* `BitSeq.eqSeqs X Y n` (`X ≡ₙ Y`): the `2n` sequents `X_i ⟹ Y_i`, `Y_i ⟹ X_i`, `i < n`:
  equality modulo `2^n`.
* `BitSeq.zeroSeqs X a b`: the sequents `X_i ⟹` for `a ≤ i < b` (these bits are false).
* `BitSeq.Bounded X n M e`: the first `n` bits have size `≤ M` and depth `≤ e`.
* `Law.size`, `Law.depth`, `Law.formulas`: total size, maximal depth and the list of the
  formulas of the sequents of a law.
* `fseq t`, `fint t B`: formal operands over the variables `ℕ × ℕ` (the bit sequence
  `(t, 0), (t, 1), …`; the interface with sign `(t, 0)` and magnitude bits `(t, 1), …, (t, B)`).

## The unsigned layer: arithmetic modulo `2^n`

`carryRecLaw` (the carry recurrence), `uaddCommLaw`, `uaddAssocLaw`, `uaddCongrLaw`,
`uaddZeroLaw`, `uaddCancelLaw`, `uaddInterchangeLaw` (commutative cancellative monoid),
`usubAddLaw` (`(X - Y) + Y = X`, and the carry of this sum is the borrow of `X - Y`),
`ultAsymmLaw`, `ultNonzeroLaw`, `ultZeroLaw` (order), `uaddEqZeroLaw` (a zero sum of two
numbers without overflow), `uaddHighLaw` (the bits of a sum above the widths of the summands).

## The signed layer: difference pairs

An interface `w` *represents* a pair `(P, N)` of unsigned numbers modulo `2^n` if
`w⁺ + N ≡ₙ w⁻ + P`; two pairs are *equivalent* if `P + N' ≡ₙ P' + N`.
`partsHighLaw`, `partsNonnegLaw`, `partsNegLaw` (the parts of an interface), `normRepLaw`
(the normal form of `P - N` represents `(P, N)`), `normCanLaw` (it is canonical),
`pairTransLaw`, `pairAddLaw` (equivalence of pairs is transitive and compatible with
addition), `signedUniqueLaw` and `repUniqueLaw` (canonical interfaces that represent
equivalent pairs are equal bit by bit).
-/

namespace TC0SubExp

universe u

open Formula

/-! ### Size and depth of a law -/

namespace Law

variable {V : Type u}

/-- The size of a law: the total size of its hypothesis and conclusion sequents. -/
@[blueprint "def:arith-add-law-size"
  (statement := /-- The \emph{size} of a law is the sum of the sizes of its hypothesis and
    conclusion sequents. -/)]
def size (L : Law V) : ℕ := ((L.hyps ++ L.concl).map Sequent.size).sum

/-- The depth of a law: the maximal depth of a formula in one of its sequents. -/
@[blueprint "def:arith-add-law-depth"
  (statement := /-- The \emph{depth} of a law is the maximal depth of a formula in its
    hypothesis and conclusion sequents. -/)]
def depth (L : Law V) : ℕ := ((L.hyps ++ L.concl).map Sequent.depth).foldr max 0

/-- The list of all formulas of the sequents of a law (antecedents and succedents of the
hypotheses and of the conclusions). -/
@[blueprint "def:arith-add-law-formulas"
  (statement := /-- The list of all formulas that occur in the hypothesis and conclusion
    sequents of a law. -/)]
def formulas (L : Law V) : List (Formula V) :=
  (L.hyps ++ L.concl).flatMap fun S => S.ante ++ S.succ

end Law

/-- The formula of a sequent `Γ ⟹ Δ`: the disjunction of the negations of the formulas of `Γ`
(in reverse order) and of the formulas of `Δ`. -/
@[blueprint "def:arith-add-sequent-toformula"
  (statement := /-- The \emph{formula of a sequent}
    $A_1,\dots,A_k\Rightarrow B_1,\dots,B_l$ is the disjunction
    $\bigvee(\neg A_k,\dots,\neg A_1,B_1,\dots,B_l)$. It is true under an assignment iff the
    sequent is; its depth is at most the depth of the sequent plus $2$ and its size at most
    twice the size of the sequent. -/)]
def Sequent.toFormula {V : Type u} (S : Sequent V) : Formula V :=
  Formula.or (S.ante.reverse.map Formula.neg ++ S.succ)

namespace ArithImpl

variable {V : Type u}

/-! ### Conventions on bit sequences -/

/-- `X ≡ₙ Y`: the sequents `X_i ⟹ Y_i`, `Y_i ⟹ X_i` for `i < n` (equality modulo `2^n`). -/
@[blueprint "def:arith-add-bitseq-eqseqs"
  (statement := /-- For bit sequences $X,Y$ and $n\in\mathbb N$, the judgement $X\equiv_nY$ is
    the list of the $2n$ sequents $X_i\Rightarrow Y_i$, $Y_i\Rightarrow X_i$ ($i<n$). All of
    them are true under $\sigma$ iff $\mathrm{val}^n_\sigma(X)=\mathrm{val}^n_\sigma(Y)$:
    equality of the numbers modulo $2^n$. -/)]
def BitSeq.eqSeqs (X Y : BitSeq V) (n : ℕ) : List (Sequent V) :=
  (List.range n).flatMap fun i => Formula.iffSeqs (X i) (Y i)

/-- The sequents `X_i ⟹` for `a ≤ i < b`: the bits `a, …, b-1` of `X` are false. -/
@[blueprint "def:arith-add-bitseq-zeroseqs"
  (statement := /-- For a bit sequence $X$ and $a\le b$, the list of the sequents
    $X_i\Rightarrow$ for $a\le i<b$: the bits $a,\dots,b-1$ of $X$ are false. For $a=0$ this
    says $X\equiv_b\underline0$. -/)]
def BitSeq.zeroSeqs (X : BitSeq V) (a b : ℕ) : List (Sequent V) :=
  (List.range' a (b - a)).map fun i => [X i] ⟹ []

/-- The first `n` bits of `X` have size at most `M` and depth at most `e`. -/
@[blueprint "def:arith-add-bitseq-bounded"
  (statement := /-- A bit sequence $X$ is \emph{$(n,M,e)$-bounded} if $|X_k|\le M$ and
    $\mathrm{dp}(X_k)\le e$ for all $k<n$. -/)]
def BitSeq.Bounded (X : BitSeq V) (n M e : ℕ) : Prop :=
  ∀ k < n, (X k).size ≤ M ∧ (X k).depth ≤ e

/-! ### Formal operands -/

/-- The formal bit sequence number `t`: the variables `(t, 0), (t, 1), …` of the type
`ℕ × ℕ`. -/
@[blueprint "def:arith-add-fseq"
  (statement := /-- The \emph{formal bit sequence} number $t$ is the sequence
    $((t,0),(t,1),\dots)$ of distinct variables of the type $\mathbb N\times\mathbb N$. A law
    at arbitrary bit sequences is the substitution instance of the law at formal ones. -/)]
def fseq (t : ℕ) : BitSeq (ℕ × ℕ) := fun i => Formula.var (t, i)

/-- The formal interface number `t` of width `B`: sign `(t, 0)`, magnitude bits
`(t, 1), …, (t, B)`. -/
@[blueprint "def:arith-add-fint"
  (statement := /-- The \emph{formal interface} number $t$ of width $B$ over the variables
    $\mathbb N\times\mathbb N$: sign variable $(t,0)$ and magnitude variables
    $(t,1),\dots,(t,B)$. -/)]
def fint (t B : ℕ) : Interface (ℕ × ℕ) B where
  sign := Formula.var (t, 0)
  mag i := Formula.var (t, i.val + 1)

/-! ### The unsigned layer -/

/-- The carry recurrence: `C_{i+1}(X, Y) ⟺ maj(X_i, Y_i, C_i(X, Y))`. -/
@[blueprint "def:arith-add-law-carryrec"
  (statement := /-- \emph{The carry recurrence} at position $i$: the law (without hypotheses)
    $\vdash C_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(X_i,Y_i,C_i(X,Y))$ (two sequents). With
    $\overline X$ for $X$ it is the borrow recurrence
    $B_{i+1}(X,Y)\Leftrightarrow\mathrm{maj}(\neg X_i,Y_i,B_i(X,Y))$. -/)]
def carryRecLaw (X Y : BitSeq V) (i : ℕ) : Law V where
  hyps := []
  concl := Formula.iffSeqs (carry X Y (i + 1)) (maj3 (X i) (Y i) (carry X Y i))

/-- Commutativity: `X + Y ≡ₙ Y + X`. -/
@[blueprint "def:arith-add-law-ucomm"
  (statement := /-- \emph{Unsigned commutativity:} $\vdash X+Y\equiv_nY+X$. -/)]
def uaddCommLaw (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (uadd X Y) (uadd Y X) n

/-- Associativity: `(X + Y) + Z ≡ₙ X + (Y + Z)`. -/
@[blueprint "def:arith-add-law-uassoc"
  (statement := /-- \emph{Unsigned associativity:} $\vdash(X+Y)+Z\equiv_nX+(Y+Z)$. -/)]
def uaddAssocLaw (X Y Z : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (uadd (uadd X Y) Z) (uadd X (uadd Y Z)) n

/-- Congruence: `X ≡ₙ X', Y ≡ₙ Y' ⊢ X + Y ≡ₙ X' + Y'`, and the carries into position `n`
are equivalent. -/
@[blueprint "def:arith-add-law-ucongr"
  (statement := /-- \emph{Congruence of addition:}
    $X\equiv_nX',\ Y\equiv_nY'\vdash X+Y\equiv_nX'+Y'$ and
    $C_n(X,Y)\Leftrightarrow C_n(X',Y')$. -/)]
def uaddCongrLaw (X X' Y Y' : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.eqSeqs X X' n ++ BitSeq.eqSeqs Y Y' n
  concl := BitSeq.eqSeqs (uadd X Y) (uadd X' Y') n ++
    Formula.iffSeqs (carry X Y n) (carry X' Y' n)

/-- Zero: if the first `n` bits of `Z` are false then `X + Z ≡ₙ X`, and there is no carry. -/
@[blueprint "def:arith-add-law-uzero"
  (statement := /-- \emph{Zero:} $Z\equiv_n\underline0\vdash X+Z\equiv_nX$ and
    $C_n(X,Z)\Rightarrow{}$ (no carry). -/)]
def uaddZeroLaw (X Z : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs Z 0 n
  concl := BitSeq.eqSeqs (uadd X Z) X n ++ [[carry X Z n] ⟹ []]

/-- Cancellation: `X + Z ≡ₙ Y + Z ⊢ X ≡ₙ Y`. -/
@[blueprint "def:arith-add-law-ucancel"
  (statement := /-- \emph{Cancellation:} $X+Z\equiv_nY+Z\vdash X\equiv_nY$ (the numbers modulo
    $2^n$ form a group). -/)]
def uaddCancelLaw (X Y Z : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.eqSeqs (uadd X Z) (uadd Y Z) n
  concl := BitSeq.eqSeqs X Y n

/-- Interchange of the middle summands: `(A + B) + (C + D) ≡ₙ (A + C) + (B + D)`. -/
@[blueprint "def:arith-add-law-uinterchange"
  (statement := /-- \emph{Interchange:} $\vdash(A+B)+(C+D)\equiv_n(A+C)+(B+D)$. -/)]
def uaddInterchangeLaw (A B C D : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (uadd (uadd A B) (uadd C D)) (uadd (uadd A C) (uadd B D)) n

/-- Subtraction: `(X - Y) + Y ≡ₙ X`, and the carry into position `n` of this sum is the
borrow into position `n` of `X - Y`. -/
@[blueprint "def:arith-add-law-usubadd"
  (statement := /-- \emph{Subtraction and addition:} $\vdash(X-Y)+Y\equiv_nX$ and
    $C_n(X-Y,Y)\Leftrightarrow B_n(X,Y)$: modulo $2^n$ the difference is the inverse of the
    sum, and the sum $(X-Y)+Y$ overflows exactly when $X<_nY$. In particular
    $(X-Y)+Y=X$ exactly when $Y\le_nX$ (truncated subtraction). -/)]
def usubAddLaw (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.eqSeqs (uadd (usub X Y) Y) X n ++
    Formula.iffSeqs (carry (usub X Y) Y n) (borrow X Y n)

/-- Asymmetry of the order: `X <ₙ Y, Y <ₙ X ⟹`. -/
@[blueprint "def:arith-add-law-ultasymm"
  (statement := /-- \emph{Asymmetry:} $\vdash\bigl((X<_nY),(Y<_nX)\Rightarrow\bigr)$. -/)]
def ultAsymmLaw (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := [[ult X Y n, ult Y X n] ⟹ []]

/-- If `X <ₙ Y` then some of the first `n` bits of `Y - X` is true. -/
@[blueprint "def:arith-add-law-ultnonzero"
  (statement := /-- \emph{A strict inequality has a nonzero difference:}
    $\vdash\bigl((X<_nY)\Rightarrow(Y-X)_0,\dots,(Y-X)_{n-1}\bigr)$. -/)]
def ultNonzeroLaw (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := []
  concl := [[ult X Y n] ⟹ (List.range n).map (usub Y X)]

/-- Nothing is smaller than zero: if the first `n` bits of `Y` are false then `X <ₙ Y` is
false. -/
@[blueprint "def:arith-add-law-ultzero"
  (statement := /-- \emph{Nothing is below zero:}
    $Y\equiv_n\underline0\vdash\bigl((X<_nY)\Rightarrow\bigr)$. -/)]
def ultZeroLaw (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs Y 0 n
  concl := [[ult X Y n] ⟹ []]

/-- A zero sum without overflow: if the first `n + 1` bits of `X + Y` are false and the bits
`X_n`, `Y_n` are false, then the first `n` bits of `X` are false. -/
@[blueprint "def:arith-add-law-uaddeqzero"
  (statement := /-- \emph{A zero sum of two numbers below $2^n$:}
    $X+Y\equiv_{n+1}\underline0,\ (X_n\Rightarrow),\ (Y_n\Rightarrow)\vdash
    X\equiv_n\underline0$. -/)]
def uaddEqZeroLaw (X Y : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs (uadd X Y) 0 (n + 1) ++ [[X n] ⟹ [], [Y n] ⟹ []]
  concl := BitSeq.zeroSeqs X 0 n

/-- The high bits of a sum: if the bits `W, …, n-1` of `X` and `Y` are false, then the bits
`W+1, …, n-1` of `X + Y` and the carries into the positions `W+1, …, n` are false. -/
@[blueprint "def:arith-add-law-uaddhigh"
  (statement := /-- \emph{The sum of two numbers below $2^W$ is below $2^{W+1}$:} if
    $X_i,Y_i$ are false for $W\le i<n$ (hypotheses), then $(X+Y)_i$ is false for $W<i<n$ and
    $C_i(X,Y)$ is false for $W<i\le n$. -/)]
def uaddHighLaw (X Y : BitSeq V) (W n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs X W n ++ BitSeq.zeroSeqs Y W n
  concl := BitSeq.zeroSeqs (uadd X Y) (W + 1) n ++ BitSeq.zeroSeqs (carry X Y) (W + 1) (n + 1)

/-! ### The signed layer -/

section Signed

variable {B B' : ℕ}

/-- The parts of an interface vanish above its width. -/
@[blueprint "def:arith-add-law-partshigh"
  (statement := /-- For a $B$-interface $x$: $\vdash(x^+_i\Rightarrow)$ and
    $\vdash(x^-_i\Rightarrow)$ for $B\le i<n$. -/)]
def partsHighLaw (x : Interface V B) (n : ℕ) : Law V where
  hyps := []
  concl := BitSeq.zeroSeqs (posPart x) B n ++ BitSeq.zeroSeqs (negPart x) B n

/-- The parts of a nonnegative interface: `x⁺ ≡ₙ |x|` and `x⁻ ≡ₙ 0`. -/
@[blueprint "def:arith-add-law-partsnonneg"
  (statement := /-- For an interface $x$ with magnitude sequence $|x|$:
    $(x^\pm\Rightarrow)\vdash x^+\equiv_n|x|$ and $x^-\equiv_n\underline0$. -/)]
def partsNonnegLaw (x : Interface V B) (n : ℕ) : Law V where
  hyps := [x.nnSeq]
  concl := BitSeq.eqSeqs (posPart x) (magSeq x) n ++ BitSeq.zeroSeqs (negPart x) 0 n

/-- The parts of an interface with true sign bit: `x⁻ ≡ₙ |x|` and `x⁺ ≡ₙ 0`. -/
@[blueprint "def:arith-add-law-partsneg"
  (statement := /-- For an interface $x$ with magnitude sequence $|x|$:
    $(\Rightarrow x^\pm)\vdash x^-\equiv_n|x|$ and $x^+\equiv_n\underline0$. -/)]
def partsNegLaw (x : Interface V B) (n : ℕ) : Law V where
  hyps := [[] ⟹ [x.sign]]
  concl := BitSeq.eqSeqs (negPart x) (magSeq x) n ++ BitSeq.zeroSeqs (posPart x) 0 n

/-- The normal form of `P - N` at width `W` represents the pair `(P, N)` modulo `2^n`, if the
bits `W, …, n-1` of `P` and `N` are false: `u⁺ + N ≡ₙ u⁻ + P` for `u = normI P N W`. -/
@[blueprint "def:arith-add-law-normrep"
  (statement := /-- \emph{The normal form represents the difference.} For bit sequences $P,N$,
    a width $W$, $u=\mathrm{norm}_W(P,N)$ and a horizon $n$: if $P_i,N_i$ are false for
    $W\le i<n$ (hypotheses), then $u^++N\equiv_nu^-+P$. -/)]
def normRepLaw (P N : BitSeq V) (W n : ℕ) : Law V where
  hyps := BitSeq.zeroSeqs P W n ++ BitSeq.zeroSeqs N W n
  concl := BitSeq.eqSeqs (uadd (posPart (normI P N W)) N) (uadd (negPart (normI P N W)) P) n

/-- The normal form is canonical: `⊢ Can(normI P N W)`. -/
@[blueprint "def:arith-add-law-normcan"
  (statement := /-- \emph{The normal form is canonical:}
    $\vdash\mathrm{Can}(\mathrm{norm}_W(P,N))$, for all bit sequences $P,N$. -/)]
def normCanLaw (P N : BitSeq V) (W : ℕ) : Law V where
  hyps := []
  concl := [(normI P N W).canSeq]

/-- Transitivity of the equivalence of difference pairs:
`P + N' ≡ₙ P' + N, P' + N'' ≡ₙ P'' + N' ⊢ P + N'' ≡ₙ P'' + N`. -/
@[blueprint "def:arith-add-law-pairtrans"
  (statement := /-- \emph{Transitivity of the equivalence of difference pairs:}
    $P+N'\equiv_nP'+N,\ P'+N''\equiv_nP''+N'\vdash P+N''\equiv_nP''+N$. -/)]
def pairTransLaw (P N P' N' P'' N'' : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.eqSeqs (uadd P N') (uadd P' N) n ++ BitSeq.eqSeqs (uadd P' N'') (uadd P'' N') n
  concl := BitSeq.eqSeqs (uadd P N'') (uadd P'' N) n

/-- Compatibility of the equivalence of difference pairs with addition. -/
@[blueprint "def:arith-add-law-pairadd"
  (statement := /-- \emph{Addition of equivalent difference pairs:}
    $P_1+N_1'\equiv_nP_1'+N_1,\ P_2+N_2'\equiv_nP_2'+N_2\vdash
    (P_1+P_2)+(N_1'+N_2')\equiv_n(P_1'+P_2')+(N_1+N_2)$. -/)]
def pairAddLaw (P₁ N₁ P₁' N₁' P₂ N₂ P₂' N₂' : BitSeq V) (n : ℕ) : Law V where
  hyps := BitSeq.eqSeqs (uadd P₁ N₁') (uadd P₁' N₁) n ++
    BitSeq.eqSeqs (uadd P₂ N₂') (uadd P₂' N₂) n
  concl := BitSeq.eqSeqs (uadd (uadd P₁ P₂) (uadd N₁' N₂')) (uadd (uadd P₁' P₂') (uadd N₁ N₂)) n

/-- Uniqueness of canonical codes: canonical interfaces `w`, `w'` with
`w⁺ + w'⁻ ≡ₙ w⁻ + w'⁺` for `n = max B B' + 1` are equal bit by bit. -/
@[blueprint "def:arith-add-law-signedunique"
  (statement := /-- \emph{Uniqueness of canonical codes.} For a $B$-interface $w$ and a
    $B'$-interface $w'$, with $n=\max(B,B')+1$:
    $\mathrm{Can}(w),\ \mathrm{Can}(w'),\ w^++w'^-\equiv_nw^-+w'^+\vdash w\doteq w'$. -/)]
def signedUniqueLaw (w : Interface V B) (w' : Interface V B') : Law V where
  hyps := [w.canSeq, w'.canSeq] ++
    BitSeq.eqSeqs (uadd (posPart w) (negPart w')) (uadd (negPart w) (posPart w')) (max B B' + 1)
  concl := w ≐ w'

/-- Canonical interfaces that represent equivalent difference pairs are equal bit by bit. -/
@[blueprint "def:arith-add-law-repunique"
  (statement := /-- \emph{Equal differences have equal canonical codes.} For a $B$-interface
    $w$, a $B'$-interface $w'$, bit sequences $P,N,P',N'$ and $n=\max(B,B')+1$:
    \[ \mathrm{Can}(w),\ \mathrm{Can}(w'),\ w^++N\equiv_nw^-+P,\ w'^++N'\equiv_nw'^-+P',\
       P+N'\equiv_nP'+N\ \vdash\ w\doteq w'. \]
    This is the law through which every equational law of signed addition is obtained. -/)]
def repUniqueLaw (w : Interface V B) (w' : Interface V B') (P N P' N' : BitSeq V) : Law V where
  hyps := [w.canSeq, w'.canSeq] ++
    BitSeq.eqSeqs (uadd (posPart w) N) (uadd (negPart w) P) (max B B' + 1) ++
    BitSeq.eqSeqs (uadd (posPart w') N') (uadd (negPart w') P') (max B B' + 1) ++
    BitSeq.eqSeqs (uadd P N') (uadd P' N) (max B B' + 1)
  concl := w ≐ w'

end Signed

/-! ### The depth constant of the addition package -/

/-- The depth constant of the constructed addition package: the template `addTemplate B` has
depth `≤ 19`, and the derivations of the eight laws are planned with depth `≤ 76`. -/
@[blueprint "def:arith-add-d0"
  (statement := /-- The depth constant of the constructed addition package is $d_0=80$: the
    template $\mathsf{Add}_B$ has depth $19$, and the planned derivations of the eight laws
    use formulas of depth at most $76$ (associativity: two nested additions of depth $19$
    each, and the lemmas on difference pairs at these operands). -/)]
def addD₀ : ℕ := 80

end ArithImpl

end TC0SubExp
