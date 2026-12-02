import TC0SubExp.Cert.Defs
import TC0SubExp.Defs.Arith

/-!
# The PTK encoding of the certified arithmetic calculus

Definition module (definitions only) for `TC0SubExp.Cert.Compile`: how expressions, atoms and
judgements of the certified calculus are written as PTK formulas and sequents, given arithmetic
templates `T : ArithTemplates`.

* `Cert.resize x B'`: an interface at another width (padding by false bits; `Interface.pad`
  without the proof argument).
* `Cert.encTab xs f B`: the table term `Tab_f(xs)` as a `B`-interface: every bit is a
  disjunction of the assignment indicators (minterms) of the assignments for which the bit of
  the table entry is true (the paper's "table represented by a disjunction of assignment
  indicators", l.1439). Depth `3`.
* `Cert.enc T e : Σ B, Interface V B`: **the** bit formulas of the expression `e`. A constant is
  `Interface.const`, a table term `encTab`, and `neg`, `add`, `mul`, `sum`, `prod` are
  `Interface.neg`, `T.addPad`, `T.mulPad`, `T.sumOf`, `T.prodOf` applied to the encodings of
  the arguments, padded to their common width. The same formulas are used at every occurrence
  of `e` (the paper: "use the very same formulas for an arithmetic expression at every
  occurrence"). The width is `e.width` (`Cert.enc_width`).
* `Cert.eqFormula x y`: equality of two interfaces as **one formula**: the conjunction of the
  equivalences of the sign bits and of the magnitude bits after padding to the larger width.
  (`Interface.eqSeqs` expresses the same as a list of sequents; a formula is needed because
  equalities occur on both sides of the judgements and are cut formulas.)
* `Cert.encAtom T P`: a literal is the PTK literal, `a = b` is `eqFormula`, `0 ≤ a` is the
  negated sign bit. `Cert.encJ T J`: the sequent of the encoded atoms.
* `Cert.compileDepth d₀ c`: the depth bound `(c + 2) (d₀ + 2) + 8` of the compile theorem.
* `Cert.AxiomCompiles A c K a`: the statement that the axiom `a` has a PTK derivation of that
  depth and of size `K * a.cost ^ K` (the form of the per-rule compile lemmas).
-/

namespace TC0SubExp

namespace Cert

universe u

variable {V : Type u}

/-- An interface at another width: the low magnitude bits, and false bits above the old
width. For `B ≤ B'` this is `Interface.pad`. -/
@[blueprint "def:cert-resize"
  (statement := /-- For a $B$-interface $x$ and a width $B'$, the $B'$-interface with the sign
    bit of $x$, the magnitude bits $x_i$ for $i<\min(B,B')$ and $\bot$ for $B\le i<B'$. For
    $B\le B'$ it is the padding $\mathrm{pad}_{B'}(x)$. -/)]
def resize {B : ℕ} (x : Interface V B) (B' : ℕ) : Interface V B' where
  sign := x.sign
  mag i := if h : (i : ℕ) < B then x.mag ⟨i, h⟩ else Formula.bot

/-- The list of all lists of `q` truth values. -/
@[blueprint "def:cert-assignments"
  (statement := /-- The list of the $2^q$ lists $a\in\{0,1\}^q$ of truth values. -/)]
def assignments : ℕ → List (List Bool)
  | 0 => [[]]
  | q + 1 => (assignments q).map (fun a => true :: a) ++ (assignments q).map (fun a => false :: a)

/-- The assignment indicator of `a` on the variables `xs`: the conjunction of the literals
`xᵢ = aᵢ`. -/
@[blueprint "def:cert-minterm"
  (statement := /-- The \emph{assignment indicator} of $a\in\{0,1\}^q$ on the variables
    $x_1,\dots,x_q$ is the conjunction of the literals $x_i=a_i$. -/)]
def minterm (xs : List V) (a : List Bool) : Formula V :=
  Formula.and (Formula.ofClause (xs.zip a))

/-- The formula of a Boolean truth table `p` on the variables `xs`: the disjunction of the
assignment indicators of the assignments satisfying `p`. -/
@[blueprint "def:cert-tabbit"
  (statement := /-- The formula of a Boolean truth table $p\colon\{0,1\}^q\to\{0,1\}$ on the
    variables $\mathbf x$: the disjunction of the assignment indicators of all $a$ with
    $p(a)=1$. It has depth at most $3$ and at most $2^q(2q+1)+1$ symbols. -/)]
def tabBit (xs : List V) (p : List Bool → Bool) : Formula V :=
  Formula.or (((assignments xs.length).filter p).map (minterm xs))

/-- The table term `Tab_f(xs)` as a `B`-interface. -/
@[blueprint "def:cert-enctab"
  (statement := /-- The \emph{interface of a table term} $\mathrm{Tab}_f(\mathbf x)$ at width
    $B$: the sign bit is the formula of the table $a\mapsto[f(a)<0]$ and the $i$-th magnitude
    bit the formula of the table $a\mapsto$ ($i$-th binary digit of $|f(a)|$). For
    $B\ge w(f)$ it is canonical and has the value $f(\sigma\mathbf x)$ under every
    $\sigma$. (Paper: ``a table represented by a disjunction of assignment indicators''.) -/)]
def encTab (xs : List V) (f : List Bool → ℤ) (B : ℕ) : Interface V B where
  sign := tabBit xs fun a => decide (f a < 0)
  mag i := tabBit xs fun a => (f a).natAbs.testBit i

/-- The largest width in a list of interfaces, at least `1`. -/
@[blueprint "def:cert-maxwidth"
  (statement := /-- The largest width of a list of interfaces, and $1$ if the list is empty:
    the common width to which the operands of an iterated sum or product are padded. -/)]
def maxWidth : List (Σ B : ℕ, Interface V B) → ℕ
  | [] => 1
  | x :: xs => max x.1 (maxWidth xs)

mutual
/-- The interface (width and bit formulas) of an expression, for given arithmetic templates. -/
@[blueprint "def:cert-enc"
  (statement := /-- The \emph{encoding} $[\![e]\!]$ of an integer expression, for arithmetic
    templates $\mathsf{Add},\mathsf{Mul},\mathsf{Sum},\mathsf{Prod}$: an interface of width
    $w(e)$ defined by recursion.
    $[\![\underline c]\!]$ is the constant interface, $[\![\mathrm{Tab}_f(\mathbf x)]\!]$ the
    interface of the table term, $[\![-a]\!]=\mathsf{Neg}([\![a]\!])$,
    $[\![a+b]\!]=\mathsf{Add}([\![a]\!],[\![b]\!])$ and
    $[\![a\cdot b]\!]=\mathsf{Mul}([\![a]\!],[\![b]\!])$ (after padding to the larger width),
    $[\![\sum(e_1,\dots,e_m)]\!]=\mathsf{Sum}_m(\mathrm{pad}_B[\![e_1]\!],\dots,
    \mathrm{pad}_B[\![e_m]\!])$ and the same for $\prod$, with $B$ the common width of the
    list. The encoding is a function of the expression: the same bit formulas are used at
    every occurrence. -/)]
def enc (T : ArithTemplates) : Expr V → Σ B : ℕ, Interface V B
  | .const c => ⟨max 1 c.natAbs.size, Interface.const _ c⟩
  | .tab xs f => ⟨max 1 (Expr.tabWidth xs.length f), encTab xs f _⟩
  | .neg a => ⟨(enc T a).1, (enc T a).2.neg⟩
  | .add a b => ⟨max (enc T a).1 (enc T b).1 + 1, T.addPad (enc T a).2 (enc T b).2⟩
  | .mul a b => ⟨2 * max (enc T a).1 (enc T b).1, T.mulPad (enc T a).2 (enc T b).2⟩
  | .sum es =>
    ⟨maxWidth (encList T es) + Nat.clog 2 ((encList T es).length + 1),
      T.sumOf fun t : Fin (encList T es).length =>
        resize ((encList T es).get t).2 (maxWidth (encList T es))⟩
  | .prod es =>
    ⟨(encList T es).length * maxWidth (encList T es) + 1,
      T.prodOf fun t : Fin (encList T es).length =>
        resize ((encList T es).get t).2 (maxWidth (encList T es))⟩
/-- The interfaces of a list of expressions. -/
@[blueprint "def:cert-enclist"
  (statement := /-- The list of the encodings of a list of expressions. -/)]
def encList (T : ArithTemplates) : List (Expr V) → List (Σ B : ℕ, Interface V B)
  | [] => []
  | e :: es => enc T e :: encList T es
end

/-- `F ⟺ G` as a formula: `(¬F ∨ G) ∧ (¬G ∨ F)`. -/
@[blueprint "def:cert-iff-formula"
  (statement := /-- The equivalence $F\leftrightarrow G$ as a PTK formula:
    $(\neg F\vee G)\wedge(\neg G\vee F)$; depth $\max(\mathrm{dp}F,\mathrm{dp}G)+3$. -/)]
def iffFormula (F G : Formula V) : Formula V :=
  Formula.and [Formula.or [Formula.neg F, G], Formula.or [Formula.neg G, F]]

/-- Equality of two interfaces as one formula: the conjunction of the equivalences of the sign
bits and of the magnitude bits after padding to the larger width. -/
@[blueprint "def:cert-eq-formula"
  (statement := /-- For a $B$-interface $x$ and a $B'$-interface $y$, with $W=\max(B,B')$:
    \[ \mathrm{Eq}(x,y):=(x^\pm\leftrightarrow y^\pm)\wedge
       \bigwedge_{i<W}\bigl(\mathrm{pad}_W(x)_i\leftrightarrow\mathrm{pad}_W(y)_i\bigr). \]
    It is true under $\sigma$ iff all sequents of the equality judgement $x\doteq y$ are true
    under $\sigma$; for canonical interfaces, iff
    $\mathrm{val}_\sigma(x)=\mathrm{val}_\sigma(y)$. (Paper: ``equality, inequality and zero
    are formulas in these bits''.) -/)]
def eqFormula {B B' : ℕ} (x : Interface V B) (y : Interface V B') : Formula V :=
  Formula.and (iffFormula x.sign y.sign ::
    (List.finRange (max B B')).map fun i =>
      iffFormula ((resize x (max B B')).mag i) ((resize y (max B B')).mag i))

/-- The PTK formula of an atom. -/
@[blueprint "def:cert-enc-atom"
  (statement := /-- The \emph{formula of an atom}: a literal $v=b$ is the PTK literal ($v$ or
    $\neg v$); $a=b$ is $\mathrm{Eq}([\![a]\!],[\![b]\!])$; $0\le a$ is
    $\neg[\![a]\!]^\pm$ (the sign bit is false). -/)]
def encAtom (T : ArithTemplates) : Atom V → Formula V
  | .lit v b => Formula.ofLit (v, b)
  | .eq a b => eqFormula (enc T a).2 (enc T b).2
  | .nonneg a => Formula.neg (enc T a).2.sign

/-- The PTK sequent of a judgement. -/
@[blueprint "def:cert-enc-judgement"
  (statement := /-- The \emph{sequent of a judgement} $\Gamma\Rightarrow\Delta$ of the
    certified calculus is the PTK sequent of the formulas of the atoms of $\Gamma$ and of
    $\Delta$, in the same order. -/)]
def encJ (T : ArithTemplates) (J : Judgement V) : Sequent V :=
  J.ante.map (encAtom T) ⟹ J.succ.map (encAtom T)

/-- The depth bound of the compile theorem for the template depth `d₀` and derivations of
operation depth `c`. -/
@[blueprint "def:cert-compile-depth"
  (statement := /-- $D(d_0,c):=(c+2)(d_0+2)+8$: the depth of the PTK derivation obtained from a
    certified derivation of operation depth $c$ with templates of depth $d_0$. (An expression
    of operation depth $c$ has bit formulas of depth at most $3+c\max(d_0,2)$; an equality
    formula adds $4$; a law of the package adds $d_0$.) -/)]
def compileDepth (d₀ c : ℕ) : ℕ := (c + 2) * (d₀ + 2) + 8

/-- `AxiomCompiles A c K a`: the sequent of the axiom `a` has a PTK derivation without
hypotheses of depth `compileDepth A.d₀ c` and size `K * a.cost ^ K`, provided the axiom has
operation depth at most `c`. -/
@[blueprint "def:cert-axiom-compiles"
  (statement := /-- An axiom $a$ of the certified calculus \emph{compiles with constant $K$}
    (for an arithmetic package and an operation depth $c$) if, whenever its judgement $J_a$ has
    operation depth $\le c$,
    $\mathsf{PTK}[D(d_0,c),\ K\,\mathrm{cost}(a)^K]\vdash[\![J_a]\!]$. -/)]
def AxiomCompiles (A : ArithPackage) (c K : ℕ) (a : Axiom V) : Prop :=
  a.judgement.depth ≤ c →
    PTK.Derives (∅ : Set (Sequent V)) (compileDepth A.d₀ c) (K * a.cost ^ K)
      (encJ A.toArithTemplates a.judgement)

end Cert

end TC0SubExp
