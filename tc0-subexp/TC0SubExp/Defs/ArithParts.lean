import TC0SubExp.Defs.Arith

/-!
# The arithmetic package in four parts

Definition module: the structure `ArithPackage` of `TC0SubExp.Defs.Arith` (4 templates, 2
constants, 38 proof fields) split along the order in which the templates are constructed,

`AddPackage` (12 proof fields) ⊂ `SumPackage` (+7) ⊂ `MulPackage` (+12), and
`ProdExtension M` (7 proof fields, for a multiplication package `M`),

together with the repackaging `ArithPackage.ofParts M E : ArithPackage`. `ArithPackage` itself
and the main statement are not changed. The purpose is to state exactly what is still assumed
when only a part of the package has been constructed: with a constructed `M : MulPackage` the
main theorem reads `∀ E : ProdExtension M, MainTheoremFor (ArithPackage.ofParts M E)`.

## How a partial package refers to the laws

The laws of `TC0SubExp.Defs.Arith` (`ArithTemplates.addCanLaw`, …) are functions of a complete
`ArithTemplates` (all four templates), but each of them unfolds to a term that mentions only the
templates of the operations that occur in it: the eight laws of `Add` mention `T.add` only, the
three laws of `Sum` mention `T.sum` and `T.add`, the eight laws of `Mul` mention `T.mul` and
`T.add`, the three laws of `Prod` mention `T.prod` and `T.mul`. A partial package therefore
states its laws for the *completion* of its templates by dummy templates (the constant `0` at
every width):

* `ArithTemplates.ofAdd add`, `ArithTemplates.ofAddSum add sum`,
  `ArithTemplates.ofAddSumMul add sum mul`.

Since the laws are literally those of `Defs/Arith.lean` and the dummies do not occur after
unfolding, a law of a completion and the same law of the full templates are *definitionally
equal*; `ArithPackage.ofParts` uses nothing else (every field is the corresponding field of a
part, up to the monotonicity of derivability in the two constants). The alternative, restating
the 22 laws over partial templates, would duplicate the definitions of `Defs/Arith.lean` and
require 22 comparison lemmas.

## Constants

`AddPackage`, `SumPackage` and `MulPackage` form a chain of extensions and share one pair of
constants `d₀`, `c₀` (the fields of the parent structure are statements about these constants,
and a structure cannot redeclare inherited fields). A package with larger constants is again a
package (`AddPackage.relax`, `SumPackage.relax`, `MulPackage.relax` in
`TC0SubExp.ArithImpl.Parts`), which is how a constructed `AddPackage` becomes the parent of a
`SumPackage` with larger constants. `ProdExtension M` has its own constants, so that the
remaining hypothesis is as weak as possible; `ArithPackage.ofParts` takes the maxima.

The two lemmas of this file (`Law.Derivable.of_le`, `ArithParts.bound_mono`) are the
monotonicity facts used by `ArithPackage.ofParts`.
-/

namespace TC0SubExp

universe u

/-! ### Monotonicity of the bounds -/

@[blueprint "aux:arithimpl-parts-derivable-of-le"
  (statement := /-- A law that is derivable with depth $d$ and size $s$ is derivable with
    depth $d'\ge d$ and size $s'\ge s$ (the same derivations). This is
    \texttt{Law.Derivable.mono} of the sanity module, restated here so that the definition
    module does not import a theorem module. -/)]
theorem Law.Derivable.of_le {V : Type u} {L : Law V} {d d' s s' : ℕ} (h : L.Derivable d s)
    (hd : d ≤ d') (hs : s ≤ s') : L.Derivable d' s' := by
  intro S hS
  obtain ⟨π, hπ, hlast, hdepth, hsize⟩ := h S hS
  exact ⟨π, hπ, hlast, hdepth.trans hd, hsize.trans hs⟩

@[blueprint "aux:arithimpl-parts-bound-mono"
  (statement := /-- For $c\le c'$ and $n\ge1$: $c\,n^{c}\le c'\,n^{c'}$. -/)]
theorem ArithParts.bound_mono {c c' n : ℕ} (hc : c ≤ c') (hn : 1 ≤ n) :
    c * n ^ c ≤ c' * n ^ c' :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right hn hc)

/-! ### Completions of partial templates -/

namespace ArithTemplates

/-- The completion of an addition template by dummy templates (the constant `0`) for `mul`,
`sum` and `prod`. The laws of `Add` do not depend on the dummies. -/
@[blueprint "def:arith-parts-ofadd"
  (statement := /-- The \emph{completion} of an addition template $\mathsf{Add}_B$: the
    arithmetic templates with this $\mathsf{Add}$ and with the constant $\underline0$ (at the
    required width) as $\mathsf{Mul}_B$, $\mathsf{Sum}_{m,B}$ and $\mathsf{Prod}_{m,B}$. The
    eight laws of $\mathsf{Add}$ mention $\mathsf{Add}$ only, so they do not depend on the
    dummy templates. -/)]
def ofAdd (add : (B : ℕ) → Interface (ArithVar 2 B) (B + 1)) : ArithTemplates where
  add := add
  mul := fun B => Interface.const (2 * B) 0
  sum := fun m B => Interface.const (B + Nat.clog 2 (m + 1)) 0
  prod := fun m B => Interface.const (m * B + 1) 0

/-- The completion of templates for `add` and `sum` by dummy templates for `mul` and `prod`. -/
@[blueprint "def:arith-parts-ofaddsum"
  (statement := /-- The completion of templates $\mathsf{Add}_B$, $\mathsf{Sum}_{m,B}$ by the
    constant $\underline0$ as $\mathsf{Mul}_B$ and $\mathsf{Prod}_{m,B}$. The laws of
    $\mathsf{Add}$ and $\mathsf{Sum}$ do not depend on the dummy templates. -/)]
def ofAddSum (add : (B : ℕ) → Interface (ArithVar 2 B) (B + 1))
    (sum : (m B : ℕ) → Interface (ArithVar m B) (B + Nat.clog 2 (m + 1))) : ArithTemplates where
  add := add
  mul := fun B => Interface.const (2 * B) 0
  sum := sum
  prod := fun m B => Interface.const (m * B + 1) 0

/-- The completion of templates for `add`, `sum` and `mul` by a dummy template for `prod`. -/
@[blueprint "def:arith-parts-ofaddsummul"
  (statement := /-- The completion of templates $\mathsf{Add}_B$, $\mathsf{Sum}_{m,B}$,
    $\mathsf{Mul}_B$ by the constant $\underline0$ as $\mathsf{Prod}_{m,B}$. The laws of
    $\mathsf{Add}$, $\mathsf{Sum}$ and $\mathsf{Mul}$ do not depend on the dummy template. -/)]
def ofAddSumMul (add : (B : ℕ) → Interface (ArithVar 2 B) (B + 1))
    (sum : (m B : ℕ) → Interface (ArithVar m B) (B + Nat.clog 2 (m + 1)))
    (mul : (B : ℕ) → Interface (ArithVar 2 B) (2 * B)) : ArithTemplates where
  add := add
  mul := mul
  sum := sum
  prod := fun m B => Interface.const (m * B + 1) 0

end ArithTemplates

/-! ### The addition package -/

open ArithVar (input) in
/-- The addition package: the template `add`, two constants, and the 12 proof fields of
`ArithPackage` that mention `add` only (I0, I1 for `add`; `addCanLaw`, `addPaddingLaw`;
commutativity, associativity, zero, negative, O2, O3). The laws are those of
`TC0SubExp.Defs.Arith` for the completion `ArithTemplates.ofAdd add`. -/
@[blueprint "def:arith-parts-addpackage"
  (statement := /-- An \emph{addition package} consists of a template $\mathsf{Add}_B$ (a
    $(B+1)$-interface over the bits of two formal $B$-interfaces $x,y$), constants
    $d_0,c_0\in\mathbb N$, and proofs of the following for all $B\ge1$ and $B'\ge B$, with
    $s_B=c_0B^{c_0}$:
    \begin{itemize}
    \item[\textbf{I0}] $\mathsf{Add}_B$ has depth $\le d_0$ and size $\le s_B$;
    \item[\textbf{I1}] $\mathrm{val}_\sigma\mathsf{Add}_B=\mathrm{val}_\sigma x+
      \mathrm{val}_\sigma y$ and $\mathsf{Add}_B$ is canonical, under every assignment;
    \item[\textbf{I2}] $\vdash\mathrm{Can}(\mathsf{Add}(x,y))$ is derivable with depth $d_0$ and
      size $s_B$; $\vdash\mathsf{Add}_{B'}(\mathrm{pad}\,x,\mathrm{pad}\,y)\doteq
      \mathsf{Add}_B(x,y)$ with depth $d_0$ and size $s_{B'}$;
    \item[\textbf{I3}] the laws $\mathsf{Add}(x,y)\doteq\mathsf{Add}(y,x)$;
      $\mathsf{Add}(\mathsf{Add}(x,y),z)\doteq\mathsf{Add}(x,\mathsf{Add}(y,z))$;
      $\mathsf{Add}(x,\underline0)\doteq x$; $\mathsf{Add}(x,\mathsf{Neg}\,x)\doteq\underline0$;
      $\mathrm{nn}(x),\mathrm{nn}(y)\vdash\mathrm{nn}(\mathsf{Add}(x,y))$;
      $\mathrm{nn}(x),\mathrm{nn}(y),\mathsf{Add}(x,y)\doteq\underline0\vdash x\doteq\underline0$
      are derivable with depth $d_0$ and size $s_B$.
    \end{itemize}
    These are exactly the fields of the arithmetic package that mention $\mathsf{Add}$ only
    (12 of its 38 proof fields); the laws are those of the arithmetic package, with dummy
    templates for the other three operations. -/)]
structure AddPackage : Type where
  /-- `add B`: the sum of two formal `B`-interfaces, a `(B+1)`-interface. -/
  add : (B : ℕ) → Interface (ArithVar 2 B) (B + 1)
  /-- The depth constant. -/
  d₀ : ℕ
  /-- The size constant. -/
  c₀ : ℕ
  /-- I0: `add B` has depth at most `d₀`. -/
  depth_add_le : ∀ B : ℕ, 1 ≤ B → (add B).depth ≤ d₀
  /-- I0: `add B` has size at most `c₀ B^c₀`. -/
  size_add_le : ∀ B : ℕ, 1 ≤ B → (add B).size ≤ c₀ * B ^ c₀
  /-- I1: the value of `add B` is the sum of the values of the two inputs. -/
  val_add : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool,
    (add B).val σ = (input 0).val σ + (input 1).val σ
  /-- I1: `add B` is canonical under every assignment. -/
  isCan_add : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool, (add B).IsCan σ
  /-- I2: `Can(x), Can(y) ⊢ Can(Add(x, y))` is derivable. -/
  addCanLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd add).addCanLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I2: `Add_{B'}(pad x, pad y) ≐ Add_B(x, y)` is derivable (size bound in `B'`). -/
  addPaddingLaw_derivable : ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    ((ArithTemplates.ofAdd add).addPaddingLaw B B' h).Derivable d₀ (c₀ * B' ^ c₀)
  /-- I3: commutativity of addition is derivable. -/
  addCommLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd add).addCommLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: associativity of addition is derivable. -/
  addAssocLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd add).addAssocLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: `Add(x, 0) ≐ x` is derivable. -/
  addZeroLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd add).addZeroLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: `Add(x, Neg x) ≐ 0` is derivable. -/
  addNegLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd add).addNegLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3 (O2): nonnegativity of a sum of nonnegative numbers is derivable. -/
  addNonnegLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd add).addNonnegLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3 (O3): "a nonnegative summand of a zero sum vanishes" is derivable. -/
  addEqZeroLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAdd add).addEqZeroLaw B).Derivable d₀ (c₀ * B ^ c₀)

/-- The templates of an addition package, completed by dummy templates. -/
@[blueprint "def:arith-parts-addpackage-templates"
  (statement := /-- The templates of an addition package: its $\mathsf{Add}$, completed by
    dummy templates for the other three operations. -/)]
def AddPackage.templates (P : AddPackage) : ArithTemplates := ArithTemplates.ofAdd P.add

/-! ### The iterated-addition package -/

open ArithVar (input) in
/-- The iterated-addition package: an addition package, the template `sum`, and the 7 proof
fields of `ArithPackage` that mention `sum` (I0, I1 for `sum`; `sumCanLaw`, `sumPaddingLaw`,
`sumSuccLaw`), with the constants of the addition package. -/
@[blueprint "def:arith-parts-sumpackage"
  (statement := /-- An \emph{iterated-addition package} is an addition package together with a
    template $\mathsf{Sum}_{m,B}$ (a $(B+\lceil\log_2(m+1)\rceil)$-interface over the bits of
    $m$ formal $B$-interfaces) and proofs, for all $m\ge0$, $B\ge1$, $B'\ge B$ and with
    $s_{m,B}=c_0(m+B)^{c_0}$ for the constants $d_0,c_0$ of the addition package, of:
    I0 (depth $\le d_0$, size $\le s_{m,B}$), I1
    ($\mathrm{val}_\sigma\mathsf{Sum}_{m,B}=\sum_{t<m}\mathrm{val}_\sigma x_t$, canonical), and
    the derivability with depth $d_0$ of $\vdash\mathrm{Can}(\mathsf{Sum}_m(\vec x))$ (size
    $s_{m,B}$), of $\vdash\mathsf{Sum}_{m,B'}(\mathrm{pad}\,\vec x)\doteq\mathsf{Sum}_{m,B}(\vec x)$
    (size $s_{m,B'}$) and of the recurrence
    $\mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)$
    (size $s_{m+1,B}$). These are the 7 proof fields of the arithmetic package that mention
    $\mathsf{Sum}$. -/)]
structure SumPackage extends AddPackage where
  /-- `sum m B`: the sum of `m` formal `B`-interfaces, a `(B + ⌈log₂ (m+1)⌉)`-interface. -/
  sum : (m B : ℕ) → Interface (ArithVar m B) (B + Nat.clog 2 (m + 1))
  /-- I0: `sum m B` has depth at most `d₀`. -/
  depth_sum_le : ∀ m B : ℕ, 1 ≤ B → (sum m B).depth ≤ d₀
  /-- I0: `sum m B` has size at most `c₀ (m + B)^c₀`. -/
  size_sum_le : ∀ m B : ℕ, 1 ≤ B → (sum m B).size ≤ c₀ * (m + B) ^ c₀
  /-- I1: the value of `sum m B` is the sum of the values of the `m` inputs. -/
  val_sum : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool,
    (sum m B).val σ = ∑ t : Fin m, (input t).val σ
  /-- I1: `sum m B` is canonical under every assignment. -/
  isCan_sum : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool, (sum m B).IsCan σ
  /-- I2: `Can(x⃗) ⊢ Can(Sum_m(x⃗))` is derivable. -/
  sumCanLaw_derivable : ∀ m B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSum add sum).sumCanLaw m B).Derivable d₀ (c₀ * (m + B) ^ c₀)
  /-- I2: `Sum_{m,B'}(pad x⃗) ≐ Sum_{m,B}(x⃗)` is derivable (size bound in `m + B'`). -/
  sumPaddingLaw_derivable : ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    ((ArithTemplates.ofAddSum add sum).sumPaddingLaw m B B' h).Derivable d₀
      (c₀ * (m + B') ^ c₀)
  /-- I4: `Sum_{m+1}(x_0..x_m) ≐ Add(Sum_m(x_0..x_{m-1}), x_m)` is derivable. -/
  sumSuccLaw_derivable : ∀ m B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSum add sum).sumSuccLaw m B).Derivable d₀ (c₀ * (m + 1 + B) ^ c₀)

/-- The templates of an iterated-addition package, completed by dummy templates. -/
@[blueprint "def:arith-parts-sumpackage-templates"
  (statement := /-- The templates of an iterated-addition package: its $\mathsf{Add}$ and
    $\mathsf{Sum}$, completed by dummy templates for $\mathsf{Mul}$ and $\mathsf{Prod}$. -/)]
def SumPackage.templates (P : SumPackage) : ArithTemplates :=
  ArithTemplates.ofAddSum P.add P.sum

/-! ### The multiplication package -/

open ArithVar (input) in
/-- The multiplication package: an iterated-addition package, the template `mul`, and the 12
proof fields of `ArithPackage` that mention `mul` and not `prod` (I0, I1 for `mul`;
`mulCanLaw`, `mulPaddingLaw`; commutativity, associativity, one, distributivity, O1, O4), with
the constants of the addition package. -/
@[blueprint "def:arith-parts-mulpackage"
  (statement := /-- A \emph{multiplication package} is an iterated-addition package together
    with a template $\mathsf{Mul}_B$ (a $2B$-interface over the bits of two formal
    $B$-interfaces) and proofs, for all $B\ge1$, $B'\ge B$ and with $s_B=c_0B^{c_0}$, of:
    I0 (depth $\le d_0$, size $\le s_B$), I1
    ($\mathrm{val}_\sigma\mathsf{Mul}_B=\mathrm{val}_\sigma x\cdot\mathrm{val}_\sigma y$,
    canonical), and the derivability with depth $d_0$ and size $s_B$ ($s_{B'}$ for the padding
    law) of $\vdash\mathrm{Can}(\mathsf{Mul}(x,y))$;
    $\vdash\mathsf{Mul}_{B'}(\mathrm{pad}\,x,\mathrm{pad}\,y)\doteq\mathsf{Mul}_B(x,y)$;
    $\mathsf{Mul}(x,y)\doteq\mathsf{Mul}(y,x)$;
    $\mathsf{Mul}(\mathsf{Mul}(x,y),z)\doteq\mathsf{Mul}(x,\mathsf{Mul}(y,z))$;
    $\mathsf{Mul}(x,\underline1)\doteq x$;
    $\mathsf{Mul}(x,\mathsf{Add}(y,z))\doteq\mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))$;
    $\vdash\mathrm{nn}(\mathsf{Mul}(x,x))$;
    $x\ne0,\ \mathsf{Mul}(x,y)\doteq\underline0\vdash y\doteq\underline0$.
    Together with the fields of the iterated-addition package these are the 31 proof fields of
    the arithmetic package that do not mention $\mathsf{Prod}$. -/)]
structure MulPackage extends SumPackage where
  /-- `mul B`: the product of two formal `B`-interfaces, a `2B`-interface. -/
  mul : (B : ℕ) → Interface (ArithVar 2 B) (2 * B)
  /-- I0: `mul B` has depth at most `d₀`. -/
  depth_mul_le : ∀ B : ℕ, 1 ≤ B → (mul B).depth ≤ d₀
  /-- I0: `mul B` has size at most `c₀ B^c₀`. -/
  size_mul_le : ∀ B : ℕ, 1 ≤ B → (mul B).size ≤ c₀ * B ^ c₀
  /-- I1: the value of `mul B` is the product of the values of the two inputs. -/
  val_mul : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool,
    (mul B).val σ = (input 0).val σ * (input 1).val σ
  /-- I1: `mul B` is canonical under every assignment. -/
  isCan_mul : ∀ B : ℕ, 1 ≤ B → ∀ σ : ArithVar 2 B → Bool, (mul B).IsCan σ
  /-- I2: `Can(x), Can(y) ⊢ Can(Mul(x, y))` is derivable. -/
  mulCanLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul add sum mul).mulCanLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I2: `Mul_{B'}(pad x, pad y) ≐ Mul_B(x, y)` is derivable (size bound in `B'`). -/
  mulPaddingLaw_derivable : ∀ (B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    ((ArithTemplates.ofAddSumMul add sum mul).mulPaddingLaw B B' h).Derivable d₀
      (c₀ * B' ^ c₀)
  /-- I3: commutativity of multiplication is derivable. -/
  mulCommLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul add sum mul).mulCommLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: associativity of multiplication is derivable. -/
  mulAssocLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul add sum mul).mulAssocLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: `Mul(x, 1) ≐ x` is derivable. -/
  mulOneLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul add sum mul).mulOneLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3: distributivity is derivable. -/
  mulAddLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul add sum mul).mulAddLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3 (O1): nonnegativity of squares is derivable. -/
  sqNonnegLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul add sum mul).sqNonnegLaw B).Derivable d₀ (c₀ * B ^ c₀)
  /-- I3 (O4): "no zero divisors" is derivable. -/
  mulEqZeroLaw_derivable : ∀ B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSumMul add sum mul).mulEqZeroLaw B).Derivable d₀ (c₀ * B ^ c₀)

/-- The templates of a multiplication package, completed by a dummy template for `prod`. -/
@[blueprint "def:arith-parts-mulpackage-templates"
  (statement := /-- The templates of a multiplication package: its $\mathsf{Add}$,
    $\mathsf{Sum}$ and $\mathsf{Mul}$, completed by a dummy template for $\mathsf{Prod}$. -/)]
def MulPackage.templates (P : MulPackage) : ArithTemplates :=
  ArithTemplates.ofAddSumMul P.add P.sum P.mul

/-! ### The iterated-multiplication extension -/

open ArithVar (input) in
/-- The iterated-multiplication extension of a multiplication package `M`: the template `prod`,
its own constants, and the 7 proof fields of `ArithPackage` that mention `prod` (I0, I1 for
`prod`; `prodCanLaw`, `prodPaddingLaw`, `prodSuccLaw`). The laws are those of
`TC0SubExp.Defs.Arith` for the templates `M.add`, `M.mul`, `M.sum`, `prod`. -/
@[blueprint "def:arith-parts-prodextension"
  (statement := /-- An \emph{iterated-multiplication extension} of a multiplication package
    $M$ consists of a template $\mathsf{Prod}_{m,B}$ (an $(mB+1)$-interface over the bits of
    $m$ formal $B$-interfaces), constants $d_0,c_0\in\mathbb N$ of its own, and proofs, for all
    $m\ge0$, $B\ge1$, $B'\ge B$ and with $s_{m,B}=c_0(m+B)^{c_0}$, of: I0 (depth $\le d_0$, size
    $\le s_{m,B}$), I1
    ($\mathrm{val}_\sigma\mathsf{Prod}_{m,B}=\prod_{t<m}\mathrm{val}_\sigma x_t$, canonical), and
    the derivability with depth $d_0$ of $\vdash\mathrm{Can}(\mathsf{Prod}_m(\vec x))$ (size
    $s_{m,B}$), of
    $\vdash\mathsf{Prod}_{m,B'}(\mathrm{pad}\,\vec x)\doteq\mathsf{Prod}_{m,B}(\vec x)$ (size
    $s_{m,B'}$) and of the recurrence
    $\mathsf{Prod}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Mul}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}),x_m)$
    (size $s_{m+1,B}$), where $\mathsf{Mul}$ is the multiplication of $M$. These are the 7 proof
    fields of the arithmetic package that mention $\mathsf{Prod}$. -/)]
structure ProdExtension (M : MulPackage) : Type where
  /-- `prod m B`: the product of `m` formal `B`-interfaces, an `(mB+1)`-interface. -/
  prod : (m B : ℕ) → Interface (ArithVar m B) (m * B + 1)
  /-- The depth constant of the extension. -/
  d₀ : ℕ
  /-- The size constant of the extension. -/
  c₀ : ℕ
  /-- I0: `prod m B` has depth at most `d₀`. -/
  depth_prod_le : ∀ m B : ℕ, 1 ≤ B → (prod m B).depth ≤ d₀
  /-- I0: `prod m B` has size at most `c₀ (m + B)^c₀`. -/
  size_prod_le : ∀ m B : ℕ, 1 ≤ B → (prod m B).size ≤ c₀ * (m + B) ^ c₀
  /-- I1: the value of `prod m B` is the product of the values of the `m` inputs. -/
  val_prod : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool,
    (prod m B).val σ = ∏ t : Fin m, (input t).val σ
  /-- I1: `prod m B` is canonical under every assignment. -/
  isCan_prod : ∀ m B : ℕ, 1 ≤ B → ∀ σ : ArithVar m B → Bool, (prod m B).IsCan σ
  /-- I2: `Can(x⃗) ⊢ Can(Prod_m(x⃗))` is derivable. -/
  prodCanLaw_derivable : ∀ m B : ℕ, 1 ≤ B →
    ((⟨M.add, M.mul, M.sum, prod⟩ : ArithTemplates).prodCanLaw m B).Derivable d₀
      (c₀ * (m + B) ^ c₀)
  /-- I2: `Prod_{m,B'}(pad x⃗) ≐ Prod_{m,B}(x⃗)` is derivable (size bound in `m + B'`). -/
  prodPaddingLaw_derivable : ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    ((⟨M.add, M.mul, M.sum, prod⟩ : ArithTemplates).prodPaddingLaw m B B' h).Derivable d₀
      (c₀ * (m + B') ^ c₀)
  /-- I4: `Prod_{m+1}(x_0..x_m) ≐ Mul(Prod_m(x_0..x_{m-1}), x_m)` is derivable. -/
  prodSuccLaw_derivable : ∀ m B : ℕ, 1 ≤ B →
    ((⟨M.add, M.mul, M.sum, prod⟩ : ArithTemplates).prodSuccLaw m B).Derivable d₀
      (c₀ * (m + 1 + B) ^ c₀)

/-- The four templates of a multiplication package with an iterated-multiplication
extension. -/
@[blueprint "def:arith-parts-prodextension-templates"
  (statement := /-- The arithmetic templates of a multiplication package $M$ with an
    iterated-multiplication extension $E$: $\mathsf{Add}$, $\mathsf{Mul}$, $\mathsf{Sum}$ of
    $M$ and $\mathsf{Prod}$ of $E$. -/)]
def ProdExtension.templates {M : MulPackage} (E : ProdExtension M) : ArithTemplates :=
  ⟨M.add, M.mul, M.sum, E.prod⟩

/-! ### Assembling the arithmetic package -/

/-- The arithmetic package assembled from a multiplication package and an
iterated-multiplication extension: the templates of the parts, the maxima of their constants,
and their proof fields (weakened to the larger constants). -/
@[blueprint "def:arith-parts-ofparts"
  (statement := /-- A multiplication package $M$ with constants $(d,c)$ and an
    iterated-multiplication extension $E$ of $M$ with constants $(d',c')$ form an arithmetic
    package: the templates are $\mathsf{Add}$, $\mathsf{Mul}$, $\mathsf{Sum}$ of $M$ and
    $\mathsf{Prod}$ of $E$, the constants are $d_0=\max(d,d')$ and $c_0=\max(c,c')$, and each of
    the 38 proof fields is the corresponding field of $M$ or of $E$: a law of a completion of
    partial templates is the same law of the full templates (the dummy templates do not occur
    in it), and derivability is monotone in the depth and in the size
    ($c\,n^{c}\le c_0\,n^{c_0}$ for $n\ge1$). -/)]
def ArithPackage.ofParts (M : MulPackage) (E : ProdExtension M) : ArithPackage :=
  have hd : M.d₀ ≤ max M.d₀ E.d₀ := le_max_left _ _
  have hd' : E.d₀ ≤ max M.d₀ E.d₀ := le_max_right _ _
  have hc : M.c₀ ≤ max M.c₀ E.c₀ := le_max_left _ _
  have hc' : E.c₀ ≤ max M.c₀ E.c₀ := le_max_right _ _
  have hmB : ∀ {m B : ℕ}, 1 ≤ B → 1 ≤ m + B := fun hB => hB.trans (Nat.le_add_left _ _)
  { add := M.add
    mul := M.mul
    sum := M.sum
    prod := E.prod
    d₀ := max M.d₀ E.d₀
    c₀ := max M.c₀ E.c₀
    depth_add_le := fun B hB => (M.depth_add_le B hB).trans hd
    size_add_le := fun B hB => (M.size_add_le B hB).trans (ArithParts.bound_mono hc hB)
    depth_mul_le := fun B hB => (M.depth_mul_le B hB).trans hd
    size_mul_le := fun B hB => (M.size_mul_le B hB).trans (ArithParts.bound_mono hc hB)
    depth_sum_le := fun m B hB => (M.depth_sum_le m B hB).trans hd
    size_sum_le := fun m B hB =>
      (M.size_sum_le m B hB).trans (ArithParts.bound_mono hc (hmB hB))
    depth_prod_le := fun m B hB => (E.depth_prod_le m B hB).trans hd'
    size_prod_le := fun m B hB =>
      (E.size_prod_le m B hB).trans (ArithParts.bound_mono hc' (hmB hB))
    val_add := M.val_add
    isCan_add := M.isCan_add
    val_mul := M.val_mul
    isCan_mul := M.isCan_mul
    val_sum := M.val_sum
    isCan_sum := M.isCan_sum
    val_prod := E.val_prod
    isCan_prod := E.isCan_prod
    addCanLaw_derivable := fun B hB =>
      (M.addCanLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    mulCanLaw_derivable := fun B hB =>
      (M.mulCanLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    sumCanLaw_derivable := fun m B hB =>
      (M.sumCanLaw_derivable m B hB).of_le hd (ArithParts.bound_mono hc (hmB hB))
    prodCanLaw_derivable := fun m B hB =>
      (E.prodCanLaw_derivable m B hB).of_le hd' (ArithParts.bound_mono hc' (hmB hB))
    addPaddingLaw_derivable := fun B B' h hB =>
      (M.addPaddingLaw_derivable B B' h hB).of_le hd (ArithParts.bound_mono hc (hB.trans h))
    mulPaddingLaw_derivable := fun B B' h hB =>
      (M.mulPaddingLaw_derivable B B' h hB).of_le hd (ArithParts.bound_mono hc (hB.trans h))
    sumPaddingLaw_derivable := fun m B B' h hB =>
      (M.sumPaddingLaw_derivable m B B' h hB).of_le hd
        (ArithParts.bound_mono hc (hmB (hB.trans h)))
    prodPaddingLaw_derivable := fun m B B' h hB =>
      (E.prodPaddingLaw_derivable m B B' h hB).of_le hd'
        (ArithParts.bound_mono hc' (hmB (hB.trans h)))
    addCommLaw_derivable := fun B hB =>
      (M.addCommLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    addAssocLaw_derivable := fun B hB =>
      (M.addAssocLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    addZeroLaw_derivable := fun B hB =>
      (M.addZeroLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    addNegLaw_derivable := fun B hB =>
      (M.addNegLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    mulCommLaw_derivable := fun B hB =>
      (M.mulCommLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    mulAssocLaw_derivable := fun B hB =>
      (M.mulAssocLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    mulOneLaw_derivable := fun B hB =>
      (M.mulOneLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    mulAddLaw_derivable := fun B hB =>
      (M.mulAddLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    sqNonnegLaw_derivable := fun B hB =>
      (M.sqNonnegLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    addNonnegLaw_derivable := fun B hB =>
      (M.addNonnegLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    addEqZeroLaw_derivable := fun B hB =>
      (M.addEqZeroLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    mulEqZeroLaw_derivable := fun B hB =>
      (M.mulEqZeroLaw_derivable B hB).of_le hd (ArithParts.bound_mono hc hB)
    sumSuccLaw_derivable := fun m B hB =>
      (M.sumSuccLaw_derivable m B hB).of_le hd
        (ArithParts.bound_mono hc (hB.trans (Nat.le_add_left _ _)))
    prodSuccLaw_derivable := fun m B hB =>
      (E.prodSuccLaw_derivable m B hB).of_le hd'
        (ArithParts.bound_mono hc' (hB.trans (Nat.le_add_left _ _))) }

end TC0SubExp
