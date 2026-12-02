import TC0SubExp.Cert.Compile.Congr
import TC0SubExp.Cert.Compile.Order

/-!
# Compile: the ring axioms (I3)

`compile_ring`.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.

## The proof

The eight commutative ring laws of the arithmetic package speak about formal inputs of **one**
width `U`, about the templates `Add_U`, `Mul_U` at this width, and about the constants `0`,
`1` at the width of the law. The judgements of the calculus speak about the encodings, whose
operands have their own widths and whose nested operations are at the widths of their own
operands. Every axiom is compiled in three steps (all auxiliary declarations are in the
namespace `Cert.Ring`, at arbitrary provably canonical operands, `Congr.Operand`):

1. *both sides at the common width `U`*: `⟹ Eq(lhs, lhs_U)` and `⟹ Eq(rhs, rhs_U)`, where
   `lhs_U`, `rhs_U` are the two sides of the law at the operands padded to the width `U`: the
   encoding of an operation is the template at any larger width
   (`Congr.eqFormula_addPad_resize`, `Congr.eqFormula_mulPad_resize`), an interface is provably
   equal to its paddings (`Congr.eqFormula_resize_self`), and for the nested operations the
   congruence of the outer operation across widths (`Congr.eqFormula_addPad_congr`,
   `Congr.eqFormula_mulPad_congr`);
2. *the law at the width `U`*, instantiated at the padded operands
   (`Law.Derivable.assign_chain`), as an equality formula (`Ring.eq_of_law`);
3. symmetry and transitivity of the equality formula (`Ring.chain_two`, `Ring.chain_three`).

For the three axioms with a constant or a negative no congruence is needed, because the two
sides of the law *are* the encodings, as tuples of formulas: `pad_U (const_B c) = const_U c`
for `|c| < 2^B` (`Ring.pad_const`), and `Neg (pad_B x) = pad_B (Neg x)` for a `B`-interface
`x` (`Ring.neg_pad`: both operands of `a + (-a)` have the width of `a`).

## Sizes

All derivations have the single size bound `Ring.ringSize c₀ T`, where `T` bounds the sizes of
the encodings of the operands and of the derivations of their canonicality sequents. It is a
composition of polynomially bounded functions (`Ring.polyBdd_ringSize`, with
`Ring.polyBdd_comp`); no constant is computed. The lemmas `Ring.symm_le`, `Ring.trans_le`,
`Ring.eq_of_law` take all their size hypotheses in the form `· ≤ N` and conclude with an
explicit function of `N`, so that no monotonicity of the bounds is ever needed.

## API for the certificates built on the calculus (namespace `Cert.Ring`)

The eight identities at arbitrary operands: `addPad_comm`, `addPad_assoc`, `addPad_zero`,
`addPad_neg`, `mulPad_comm`, `mulPad_assoc`, `mulPad_one`, `mulPad_addPad`; operands are
closed under the templates (`operand_addOf`, `operand_mulOf`, `operand_addPad`,
`operand_mulPad`, with the size `lvl`).
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

namespace Ring

/-! ### Sizes -/

/-- The size bound of an operand of the next level: if the operands of a template have the
bound `T`, the template at these operands (padded to a width `≤ T`), its canonicality sequent,
the equality of the encoding of the operation with the template, and the equality of an
operand with its padding have the bound `lvl c₀ T`. -/
@[blueprint "def:cert-ring-lvl"
  (statement := /-- $\ell(c_0,T):=\beta'(c_0,T)+39\,(3T)^2+8T+c_0T^{c_0}\cdot4T$, with
    $\beta'$ the size bound of the congruence lemmas. If $x,y$ are operands with the bounds
    $(T,e,D)$, then $\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)$ and
    $\mathsf{Mul}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)$ ($U\le T$) are operands with the bounds
    $(\ell(c_0,T),d_0+e,D)$, and the derivations of
    $\mathrm{Eq}(\mathsf{Add}(x,y),\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy))$ and of
    $\mathrm{Eq}(x,\mathrm{pad}_Ux)$ have size $\le\ell(c_0,T)$. -/)]
def lvl (c₀ T : ℕ) : ℕ := Congr.bound c₀ T + 39 * (3 * T) ^ 2 + 8 * T + c₀ * T ^ c₀ * (4 * T)

/-- The size of an instance of a ring law at (at most three) padded operands. -/
@[blueprint "def:cert-ring-lawsize"
  (statement := /-- $\lambda(c_0,T):=12T+c_0T^{c_0}\cdot4T$: a bound for the size of the
    derivation of an instance of a law of the package on at most three operands with the
    bounds $(T,e,D)$, padded to a common width $U\le T$ (a padded operand and the derivation
    of its canonicality sequent have size $\le4T$). -/)]
def lawSize (c₀ T : ℕ) : ℕ := 12 * T + c₀ * T ^ c₀ * (4 * T)

/-- The common bound for the sizes of all interfaces (two nested templates), of the instance
of the law and of the bridging equalities. -/
@[blueprint "def:cert-ring-lvl2"
  (statement := /-- $\ell_2(c_0,T):=\ell(c_0,\ell(c_0,T))+\lambda(c_0,T)$: a common bound for
    the sizes of the interfaces with two nested templates, of the instance of the law and of
    the derivations that bring the two sides of an axiom to the common width. -/)]
def lvl₂ (c₀ T : ℕ) : ℕ := lvl c₀ (lvl c₀ T) + lawSize c₀ T

/-- The size of the equality formula obtained from the equality judgement of a law. -/
@[blueprint "def:cert-ring-eqsize"
  (statement := /-- $\varepsilon(N):=2N\,(18N+23)$: the size of the derivation of
    $\Rightarrow\mathrm{Eq}(X,Y)$ from derivations of size $\le N$ of the sequents of
    $X\doteq Y$, for interfaces of size $\le N$. -/)]
def eqSize (N : ℕ) : ℕ := 2 * N * (18 * N + 23)

/-- The size of one step of symmetry or transitivity. -/
@[blueprint "def:cert-ring-stepsize"
  (statement := /-- $\sigma(N):=2N+438\,(3N+1)^3$: the size of the derivation obtained by
    symmetry or transitivity from derivations of size $\le N$ of equalities of interfaces of
    size $\le N$. -/)]
def stepSize (N : ℕ) : ℕ := 2 * N + 438 * (3 * N + 1) ^ 3

/-- The size bound of the compiled ring axioms. -/
@[blueprint "def:cert-ring-size"
  (statement := /-- $\rho(c_0,T):=\sigma(\sigma(\sigma(\varepsilon(\ell_2(c_0,T)))))$: the
    size bound of the derivations of the eight ring identities at operands with the bounds
    $(T,e,D)$ (the law as an equality formula, then at most three steps of symmetry and
    transitivity). -/)]
def ringSize (c₀ T : ℕ) : ℕ := stepSize (stepSize (stepSize (eqSize (lvl₂ c₀ T))))

@[blueprint "aux:cert-ring-lvl-facts"
  (statement := /-- $T$, $\beta'(c_0,T)$, $39(3T)^2$ and $8T+c_0T^{c_0}\cdot4T$ are at most
    $\ell(c_0,T)$. -/)]
theorem lvl_facts (c₀ T : ℕ) :
    T ≤ lvl c₀ T ∧ Congr.bound c₀ T ≤ lvl c₀ T ∧ 39 * (3 * T) ^ 2 ≤ lvl c₀ T ∧
      8 * T + c₀ * T ^ c₀ * (4 * T) ≤ lvl c₀ T := by
  unfold lvl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

@[blueprint "aux:cert-ring-le-eqsize"
  (statement := /-- $N\le\varepsilon(N)$. -/)]
theorem le_eqSize (N : ℕ) : N ≤ eqSize N := by
  unfold eqSize
  calc N ≤ 2 * N * 1 := by omega
    _ ≤ 2 * N * (18 * N + 23) := Nat.mul_le_mul_left _ (by omega)

@[blueprint "aux:cert-ring-le-stepsize"
  (statement := /-- $N\le\sigma(N)$. -/)]
theorem le_stepSize (N : ℕ) : N ≤ stepSize N := by
  unfold stepSize
  omega

@[blueprint "aux:cert-ring-size-facts"
  (statement := /-- The chain of the size bounds:
    $T\le\ell(c_0,T)\le\ell_2(c_0,T)\le\varepsilon(\ell_2)\le\sigma(\varepsilon(\ell_2))\le
    \sigma^2(\varepsilon(\ell_2))\le\rho(c_0,T)$, and $\beta'(c_0,T)\le\ell(c_0,T)$,
    $\beta'(c_0,\ell(c_0,T))$, $\ell(c_0,\ell(c_0,T))$, $\lambda(c_0,T)\le\ell_2(c_0,T)$. -/)]
theorem ringSize_facts (c₀ T : ℕ) :
    T ≤ lvl c₀ T ∧ Congr.bound c₀ T ≤ lvl c₀ T ∧ lvl c₀ T ≤ lvl₂ c₀ T ∧
      Congr.bound c₀ (lvl c₀ T) ≤ lvl₂ c₀ T ∧ lvl c₀ (lvl c₀ T) ≤ lvl₂ c₀ T ∧
      lawSize c₀ T ≤ lvl₂ c₀ T ∧ lvl₂ c₀ T ≤ eqSize (lvl₂ c₀ T) ∧
      eqSize (lvl₂ c₀ T) ≤ stepSize (eqSize (lvl₂ c₀ T)) ∧
      stepSize (eqSize (lvl₂ c₀ T)) ≤ stepSize (stepSize (eqSize (lvl₂ c₀ T))) ∧
      stepSize (stepSize (eqSize (lvl₂ c₀ T))) ≤ ringSize c₀ T := by
  obtain ⟨a1, a2, -, -⟩ := lvl_facts c₀ T
  obtain ⟨b1, b2, -, -⟩ := lvl_facts c₀ (lvl c₀ T)
  refine ⟨a1, a2, ?_, ?_, ?_, ?_, le_eqSize _, le_stepSize _, le_stepSize _, le_stepSize _⟩ <;>
    (unfold lvl₂; omega)

@[blueprint "aux:cert-ring-law-le"
  (statement := /-- For natural numbers with $U\le T$ and $n\le12T$:
    $n+c_0U^{c_0}\cdot4T\le\lambda(c_0,T)$. -/)]
theorem law_le {c₀ U T n : ℕ} (hUT : U ≤ T) (hn : n ≤ 12 * T) :
    n + c₀ * U ^ c₀ * (4 * T) ≤ lawSize c₀ T := by
  have h := Nat.mul_le_mul_right (4 * T) (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hUT c₀))
  unfold lawSize
  omega

@[blueprint "aux:cert-ring-le-cube"
  (statement := /-- $n\le137\,n^3$. -/)]
theorem le_cube (n : ℕ) : n ≤ 137 * n ^ 3 :=
  (Nat.le_self_pow (by norm_num) n).trans (Nat.le_mul_of_pos_left _ (by norm_num))

/-! ### Polynomial bounds -/

@[blueprint "aux:cert-ring-polybdd-comp"
  (statement := /-- The composition of two polynomially bounded functions is polynomially
    bounded: for $g(R)\ge1$, $f(g(R))\le K_1(K_2R^{K_2})^{K_1}$, and $f(g(R))=f(0)$
    otherwise. -/)]
theorem polyBdd_comp {f g : ℕ → ℕ} (hf : Order.PolyBdd f) (hg : Order.PolyBdd g) :
    Order.PolyBdd fun R => f (g R) := by
  obtain ⟨K₁, h₁⟩ := hf
  obtain ⟨K₂, h₂⟩ := hg
  refine ⟨f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁, fun R hR => ?_⟩
  have hR1 : 1 ≤ R ^ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) := Nat.one_le_pow _ _ hR
  change f (g R) ≤ _
  rcases Nat.eq_zero_or_pos (g R) with h0 | hpos
  · rw [h0]
    calc f 0 ≤ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) * 1 := by omega
      _ ≤ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) * R ^ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) :=
        Nat.mul_le_mul_left _ hR1
  · calc f (g R) ≤ K₁ * g R ^ K₁ := h₁ _ hpos
      _ ≤ K₁ * (K₂ * R ^ K₂) ^ K₁ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h₂ R hR) _)
      _ = K₁ * K₂ ^ K₁ * R ^ (K₂ * K₁) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) * R ^ (f 0 + K₁ * K₂ ^ K₁ + K₂ * K₁) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hR (by omega))

@[blueprint "aux:cert-ring-polybdd-lvl"
  (statement := /-- For every $c_0$ the function $T\mapsto\ell(c_0,T)$ is polynomially
    bounded. -/)]
theorem polyBdd_lvl (c₀ : ℕ) : Order.PolyBdd fun T => lvl c₀ T := by
  unfold lvl Congr.bound
  repeat first
    | exact Order.PolyBdd.id
    | exact Order.PolyBdd.const _
    | apply Order.PolyBdd.pow
    | apply Order.PolyBdd.mul
    | apply Order.PolyBdd.add

@[blueprint "aux:cert-ring-polybdd-lvl2"
  (statement := /-- For every $c_0$ the function $T\mapsto\ell_2(c_0,T)$ is polynomially
    bounded. -/)]
theorem polyBdd_lvl₂ (c₀ : ℕ) : Order.PolyBdd fun T => lvl₂ c₀ T := by
  unfold lvl₂ lawSize
  refine Order.PolyBdd.add
    (polyBdd_comp (f := lvl c₀) (g := lvl c₀) (polyBdd_lvl c₀) (polyBdd_lvl c₀)) ?_
  repeat first
    | exact Order.PolyBdd.id
    | exact Order.PolyBdd.const _
    | apply Order.PolyBdd.pow
    | apply Order.PolyBdd.mul
    | apply Order.PolyBdd.add

@[blueprint "aux:cert-ring-polybdd-eqsize"
  (statement := /-- The function $\varepsilon$ is polynomially bounded. -/)]
theorem polyBdd_eqSize : Order.PolyBdd fun N => eqSize N := by
  unfold eqSize
  repeat first
    | exact Order.PolyBdd.id
    | exact Order.PolyBdd.const _
    | apply Order.PolyBdd.mul
    | apply Order.PolyBdd.add

@[blueprint "aux:cert-ring-polybdd-stepsize"
  (statement := /-- The function $\sigma$ is polynomially bounded. -/)]
theorem polyBdd_stepSize : Order.PolyBdd fun N => stepSize N := by
  unfold stepSize
  repeat first
    | exact Order.PolyBdd.id
    | exact Order.PolyBdd.const _
    | apply Order.PolyBdd.pow
    | apply Order.PolyBdd.mul
    | apply Order.PolyBdd.add

@[blueprint "aux:cert-ring-polybdd-size"
  (statement := /-- For every $c_0$ the function $T\mapsto\rho(c_0,T)$ is polynomially
    bounded (a composition of polynomially bounded functions). -/)]
theorem polyBdd_ringSize (c₀ : ℕ) : Order.PolyBdd fun T => ringSize c₀ T :=
  polyBdd_comp (f := stepSize) (g := fun T => stepSize (stepSize (eqSize (lvl₂ c₀ T))))
    polyBdd_stepSize
    (polyBdd_comp (f := stepSize) (g := fun T => stepSize (eqSize (lvl₂ c₀ T))) polyBdd_stepSize
      (polyBdd_comp (f := stepSize) (g := fun T => eqSize (lvl₂ c₀ T)) polyBdd_stepSize
        (polyBdd_comp (f := eqSize) (g := fun T => lvl₂ c₀ T) polyBdd_eqSize
          (polyBdd_lvl₂ c₀))))

/-! ### Interfaces: paddings of constants and of negatives -/

variable {V : Type u} {hyps : Set (Sequent V)} {B₁ B₂ B₃ : ℕ}

@[blueprint "aux:cert-ring-forall-fin-three"
  (statement := /-- A property of the three elements $0,1,2$ of $\mathrm{Fin}\,3$ holds for
    all of them. -/)]
theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

@[blueprint "aux:cert-ring-resize-eq-self"
  (statement := /-- Resizing a $B$-interface to the width $B$ does not change it. -/)]
theorem resize_eq_self (x : Interface V B₁) : resize x B₁ = x := by
  ext1
  · rfl
  · funext i
    simp [resize]

@[blueprint "aux:cert-ring-pad-const"
  (statement := /-- \emph{The padding of a constant is the constant.} For $B\le U$ and an
    integer $c$ with $|c|<2^B$: $\mathrm{pad}_U(\underline c_B)=\underline c_U$, as tuples of
    formulas (the binary digits of $|c|$ at the positions $\ge B$ are $0$). -/)]
theorem pad_const {B U : ℕ} (h : B ≤ U) (c : ℤ) (hc : c.natAbs < 2 ^ B) :
    (Interface.const B c : Interface V B).pad h = Interface.const U c := by
  ext1
  · rfl
  · funext i
    by_cases hi : (i : ℕ) < B
    · simp [Interface.pad, Interface.const, hi]
    · have ht : c.natAbs.testBit i = false :=
        Nat.testBit_lt_two_pow
          (hc.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hi)))
      simp [Interface.pad, Interface.const, hi, ht]

@[blueprint "aux:cert-ring-neg-pad"
  (statement := /-- For a $B$-interface $x$ and a width $U$ with $B\le U\le B$ (that is
    $U=B$, in the form $U=\max(B,B)$ in which it occurs):
    $\mathsf{Neg}(\mathrm{pad}_U(x))=\mathrm{pad}_U(\mathsf{Neg}(x))$, as tuples of
    formulas. -/)]
theorem neg_pad {B U : ℕ} (x : Interface V B) (h : B ≤ U) (hU : U ≤ B) :
    (x.pad h).neg = x.neg.pad h := by
  obtain rfl : B = U := le_antisymm h hU
  have hm : (x.pad h).mags = x.mags := by
    rw [Interface.mags_pad]
    simp
  have hs : (x.pad h).neg.sign = (x.neg.pad h).sign := by
    change Formula.and [Formula.neg x.sign, Formula.or (x.pad h).mags] =
      Formula.and [Formula.neg x.sign, Formula.or x.mags]
    rw [hm]
  ext1
  · exact hs
  · rfl

/-! ### Equality formulas: steps with a common bound -/

@[blueprint "aux:cert-ring-symm-le"
  (statement := /-- \emph{Symmetry, with a common bound.} Let $x,y$ be interfaces of size
    $\le N$ and depth $\le e$ ($e\ge1$, $D\ge e+4$). If
    $\mathsf{PTK}[D,s]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(x,y)$ with $s\le N$, then
    $\mathsf{PTK}[D,\sigma(N)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(y,x)$. -/)]
theorem symm_le {x : Interface V B₁} {y : Interface V B₂} {D s N e : ℕ}
    (h : PTK.Derives hyps D s ([] ⟹ [eqFormula x y])) (hs : s ≤ N) (hx : x.size ≤ N)
    (hy : y.size ≤ N) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Derives hyps D (stepSize N) ([] ⟹ [eqFormula y x]) := by
  refine (Congr.eqFormula_symm_of h (by omega)).mono_bounds le_rfl ?_
  have h3 : (x.size + y.size + 1) ^ 3 ≤ (3 * N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [Formula.sizeList_nil]
  unfold stepSize
  omega

@[blueprint "aux:cert-ring-trans-le"
  (statement := /-- \emph{Transitivity, with a common bound.} Let $x,y,z$ be interfaces of
    size $\le N$ and depth $\le e$ ($e\ge1$, $D\ge e+4$). If
    $\mathsf{PTK}[D,s_1]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(x,y)$ and
    $\mathsf{PTK}[D,s_2]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(y,z)$ with
    $s_1,s_2\le N$, then
    $\mathsf{PTK}[D,\sigma(N)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(x,z)$. -/)]
theorem trans_le {x : Interface V B₁} {y : Interface V B₂} {z : Interface V B₃}
    {D s₁ s₂ N e : ℕ} (h₁ : PTK.Derives hyps D s₁ ([] ⟹ [eqFormula x y]))
    (h₂ : PTK.Derives hyps D s₂ ([] ⟹ [eqFormula y z])) (hs₁ : s₁ ≤ N) (hs₂ : s₂ ≤ N)
    (hx : x.size ≤ N) (hy : y.size ≤ N) (hz : z.size ≤ N) (hxd : x.depth ≤ e)
    (hyd : y.depth ≤ e) (hzd : z.depth ≤ e) (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Derives hyps D (stepSize N) ([] ⟹ [eqFormula x z]) := by
  refine (Congr.eqFormula_trans_of h₁ h₂ (by omega)).mono_bounds le_rfl ?_
  have h3 : (x.size + y.size + z.size + 1) ^ 3 ≤ (3 * N + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  rw [Formula.sizeList_nil]
  unfold stepSize
  omega

@[blueprint "aux:cert-ring-eq-of-law"
  (statement := /-- \emph{The conclusion of a law as an equality formula, with a common
    bound.} Let $X,Y$ be interfaces of size $\le N$ and depth $\le e$ ($e\ge1$, $D\ge e+4$)
    such that every sequent of $X\doteq Y$ has a derivation of depth $D$ and size $s\le N$.
    Then $\mathsf{PTK}[D,\varepsilon(N)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(X,Y)$. -/)]
theorem eq_of_law {X : Interface V B₁} {Y : Interface V B₂} {D s N e : ℕ}
    (key : ∀ S ∈ (X ≐ Y), PTK.Derives hyps D s S) (hs : s ≤ N) (hX : X.size ≤ N)
    (hY : Y.size ≤ N) (hXd : X.depth ≤ e) (hYd : Y.depth ≤ e) (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Derives hyps D (eqSize N) ([] ⟹ [eqFormula X Y]) := by
  refine (Congr.eqFormula_of_eqSeqs_nil key hX hY hXd hYd he1 hD).mono_bounds le_rfl ?_
  unfold eqSize
  exact Nat.mul_le_mul_left _ (by omega)

@[blueprint "aux:cert-ring-chain-two"
  (statement := /-- \emph{A law and one bridge.} Let $L,R',R$ be interfaces of size
    $\le\ell_2(c_0,T)$ and depth $\le e$ ($e\ge1$, $D\ge e+4$). If every sequent of
    $L\doteq R'$ has a derivation of depth $D$ and size $\le\ell_2(c_0,T)$ and
    $\mathsf{PTK}[D,s_3]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(R,R')$ with
    $s_3\le\ell_2(c_0,T)$, then
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(L,R)$. -/)]
theorem chain_two {L : Interface V B₁} {R' : Interface V B₂} {R : Interface V B₃}
    {c₀ T D s s₃ e : ℕ} (key : ∀ S ∈ (L ≐ R'), PTK.Derives hyps D s S)
    (h₃ : PTK.Derives hyps D s₃ ([] ⟹ [eqFormula R R'])) (hs : s ≤ lvl₂ c₀ T)
    (hs₃ : s₃ ≤ lvl₂ c₀ T) (hL : L.size ≤ lvl₂ c₀ T) (hR' : R'.size ≤ lvl₂ c₀ T)
    (hR : R.size ≤ lvl₂ c₀ T) (hLd : L.depth ≤ e) (hRd' : R'.depth ≤ e) (hRd : R.depth ≤ e)
    (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize c₀ T) ([] ⟹ [eqFormula L R]) := by
  obtain ⟨-, -, -, -, -, -, g1, g2, g3, g4⟩ := ringSize_facts c₀ T
  have lw := eq_of_law key hs hL hR' hLd hRd' he1 hD
  have sy := symm_le h₃ (N := eqSize (lvl₂ c₀ T)) (by omega) (by omega) (by omega) hRd hRd'
    he1 hD
  exact (trans_le lw sy g2 le_rfl (by omega) (by omega) (by omega) hLd hRd' hRd he1
    hD).mono_bounds le_rfl g4

@[blueprint "aux:cert-ring-chain-three"
  (statement := /-- \emph{A law and two bridges.} Let $L,L',R',R$ be interfaces of size
    $\le\ell_2(c_0,T)$ and depth $\le e$ ($e\ge1$, $D\ge e+4$). If
    $\mathsf{PTK}[D,s_1]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(L,L')$, every sequent of
    $L'\doteq R'$ has a derivation of depth $D$ and size $\le\ell_2(c_0,T)$, and
    $\mathsf{PTK}[D,s_3]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(R,R')$, with
    $s_1,s_3\le\sigma(\varepsilon(\ell_2(c_0,T)))$, then
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(L,R)$. -/)]
theorem chain_three {B₄ : ℕ} {L : Interface V B₁} {L' : Interface V B₂} {R' : Interface V B₃}
    {R : Interface V B₄} {c₀ T D s₁ s s₃ e : ℕ}
    (h₁ : PTK.Derives hyps D s₁ ([] ⟹ [eqFormula L L']))
    (key : ∀ S ∈ (L' ≐ R'), PTK.Derives hyps D s S)
    (h₃ : PTK.Derives hyps D s₃ ([] ⟹ [eqFormula R R']))
    (hs₁ : s₁ ≤ stepSize (eqSize (lvl₂ c₀ T))) (hs : s ≤ lvl₂ c₀ T)
    (hs₃ : s₃ ≤ stepSize (eqSize (lvl₂ c₀ T))) (hL : L.size ≤ lvl₂ c₀ T)
    (hL' : L'.size ≤ lvl₂ c₀ T) (hR' : R'.size ≤ lvl₂ c₀ T) (hR : R.size ≤ lvl₂ c₀ T)
    (hLd : L.depth ≤ e) (hLd' : L'.depth ≤ e) (hRd' : R'.depth ≤ e) (hRd : R.depth ≤ e)
    (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize c₀ T) ([] ⟹ [eqFormula L R]) := by
  obtain ⟨-, -, -, -, -, -, g1, g2, g3, -⟩ := ringSize_facts c₀ T
  have lw := eq_of_law key hs hL' hR' hLd' hRd' he1 hD
  have t₁ := trans_le h₁ lw (N := stepSize (eqSize (lvl₂ c₀ T))) hs₁ g2 (by omega) (by omega)
    (by omega) hLd hLd' hRd' he1 hD
  have sy := symm_le h₃ (N := stepSize (eqSize (lvl₂ c₀ T))) hs₃ (by omega) (by omega) hRd hRd'
    he1 hD
  unfold ringSize
  exact trans_le t₁ sy le_rfl le_rfl (by omega) (by omega) (by omega) hLd hRd' hRd he1 hD

/-! ### Operands are closed under the templates -/

variable (A : ArithPackage)

@[blueprint "aux:cert-ring-operand-resize"
  (statement := /-- If the $B$-interface $x$ is an operand with the bounds $(T,e,D)$,
    $B\le U\le T$ and $e,D\ge1$, then $\mathrm{pad}_U(x)$ is an operand with the bounds
    $(4T,e,D)$. -/)]
theorem operand_resize {U T e D : ℕ} {x : Interface V B₁} (hx : Congr.Operand hyps T e D x)
    (h : B₁ ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : 1 ≤ D) :
    Congr.Operand hyps (4 * T) e D (resize x U) :=
  (hx.resize h he1 hD).mono (by have := hx.width_le; omega) le_rfl le_rfl

@[blueprint "aux:cert-ring-operand-addof"
  (statement := /-- \emph{Operands are closed under $\mathsf{Add}_U$.} Let $x,y$ be operands
    with the bounds $(T,e,D)$ of widths $\le U$, where $1\le U\le T$, $e\ge1$ and
    $d_0+e\le D$. Then $\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)$ is an operand with
    the bounds $(\ell(c_0,T),\ d_0+e,\ D)$. -/)]
theorem operand_addOf {U T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂) (hU : 1 ≤ U)
    (h₁ : B₁ ≤ U) (h₂ : B₂ ≤ U) (hUT : U ≤ T) (hx : Congr.Operand hyps T e D x)
    (hy : Congr.Operand hyps T e D y) (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.addOf (resize x U) (resize y U)) := by
  obtain ⟨-, -, -, hl⟩ := lvl_facts A.c₀ T
  have ox := hx.resize h₁ he1 (by omega : 1 ≤ D)
  have oy := hy.resize h₂ he1 (by omega : 1 ≤ D)
  have hsd := Congr.size_depth_subst_pair (A.add U) x y hU h₁ h₂ hx.1 hy.1 hx.2.1 hy.2.1 he1
    (A.size_add_le U hU) (A.depth_add_le U hU)
  have hcan := A.derives_canSeq_addOf hU (resize x U) (resize y U) ox.1 oy.1 ox.2.1 oy.2.1 hD
    ox.2.2 oy.2.2
  have hpow : A.c₀ * U ^ A.c₀ ≤ A.c₀ * T ^ A.c₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUT _)
  have hm₁ : A.c₀ * U ^ A.c₀ * (T + U) ≤ A.c₀ * T ^ A.c₀ * (4 * T) :=
    Nat.mul_le_mul hpow (by omega)
  have hm₂ : A.c₀ * U ^ A.c₀ * (2 * T + U + 1) ≤ A.c₀ * T ^ A.c₀ * (4 * T) :=
    Nat.mul_le_mul hpow (by omega)
  exact ⟨hsd.1.trans (by omega), hsd.2, hcan.mono_bounds le_rfl (by omega)⟩

@[blueprint "aux:cert-ring-operand-mulof"
  (statement := /-- \emph{Operands are closed under $\mathsf{Mul}_U$.} Under the hypotheses
    of the lemma on $\mathsf{Add}_U$: $\mathsf{Mul}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)$ is an
    operand with the bounds $(\ell(c_0,T),\ d_0+e,\ D)$. -/)]
theorem operand_mulOf {U T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂) (hU : 1 ≤ U)
    (h₁ : B₁ ≤ U) (h₂ : B₂ ≤ U) (hUT : U ≤ T) (hx : Congr.Operand hyps T e D x)
    (hy : Congr.Operand hyps T e D y) (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D
      (A.toArithTemplates.mulOf (resize x U) (resize y U)) := by
  obtain ⟨-, -, -, hl⟩ := lvl_facts A.c₀ T
  have ox := hx.resize h₁ he1 (by omega : 1 ≤ D)
  have oy := hy.resize h₂ he1 (by omega : 1 ≤ D)
  have hsd := Congr.size_depth_subst_pair (A.mul U) x y hU h₁ h₂ hx.1 hy.1 hx.2.1 hy.2.1 he1
    (A.size_mul_le U hU) (A.depth_mul_le U hU)
  have hcan := A.derives_canSeq_mulOf hU (resize x U) (resize y U) ox.1 oy.1 ox.2.1 oy.2.1 hD
    ox.2.2 oy.2.2
  have hpow : A.c₀ * U ^ A.c₀ ≤ A.c₀ * T ^ A.c₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUT _)
  have hm₁ : A.c₀ * U ^ A.c₀ * (T + U) ≤ A.c₀ * T ^ A.c₀ * (4 * T) :=
    Nat.mul_le_mul hpow (by omega)
  have hm₂ : A.c₀ * U ^ A.c₀ * (2 * T + U + 1) ≤ A.c₀ * T ^ A.c₀ * (4 * T) :=
    Nat.mul_le_mul hpow (by omega)
  exact ⟨hsd.1.trans (by omega), hsd.2, hcan.mono_bounds le_rfl (by omega)⟩

@[blueprint "aux:cert-ring-operand-addpad"
  (statement := /-- If $x,y$ are operands with the bounds $(T,e,D)$, of widths with
    $\max(B_x,B_y)\ge1$, $e\ge1$ and $d_0+e\le D$, then $\mathsf{Add}(x,y)$ (after padding
    to the larger width) is an operand with the bounds $(\ell(c_0,T),\ d_0+e,\ D)$. -/)]
theorem operand_addPad {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (hW : 1 ≤ max B₁ B₂) (hx : Congr.Operand hyps T e D x) (hy : Congr.Operand hyps T e D y)
    (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D (A.toArithTemplates.addPad x y) :=
  operand_addOf A x y hW (le_max_left _ _) (le_max_right _ _)
    (by have := hx.width_le; have := hy.width_le; omega) hx hy he1 hD

@[blueprint "aux:cert-ring-operand-mulpad"
  (statement := /-- If $x,y$ are operands with the bounds $(T,e,D)$, of widths with
    $\max(B_x,B_y)\ge1$, $e\ge1$ and $d_0+e\le D$, then $\mathsf{Mul}(x,y)$ (after padding
    to the larger width) is an operand with the bounds $(\ell(c_0,T),\ d_0+e,\ D)$. -/)]
theorem operand_mulPad {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (hW : 1 ≤ max B₁ B₂) (hx : Congr.Operand hyps T e D x) (hy : Congr.Operand hyps T e D y)
    (he1 : 1 ≤ e) (hD : A.d₀ + e ≤ D) :
    Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D (A.toArithTemplates.mulPad x y) :=
  operand_mulOf A x y hW (le_max_left _ _) (le_max_right _ _)
    (by have := hx.width_le; have := hy.width_le; omega) hx hy he1 hD

@[blueprint "aux:cert-ring-resize-self-le"
  (statement := /-- If the $B$-interface $x$ is an operand with the bounds $(T,e,D)$,
    $B\le U\le T$, $e\ge1$ and $D\ge e+4$, then
    $\mathsf{PTK}[D,\ell(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(x,\mathrm{pad}_U(x))$. -/)]
theorem resize_self_le {U T e D : ℕ} {x : Interface V B₁} (c₀ : ℕ)
    (hx : Congr.Operand hyps T e D x) (h : B₁ ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e)
    (hD : e + 4 ≤ D) :
    PTK.Derives hyps D (lvl c₀ T) ([] ⟹ [eqFormula x (resize x U)]) := by
  obtain ⟨-, -, f3, -⟩ := lvl_facts c₀ T
  have h2 : 39 * (2 * x.size + U) ^ 2 ≤ 39 * (3 * T) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hx.1; omega) 2)
  exact (Congr.eqFormula_resize_self x h).mono_bounds (by have := hx.2.1; omega) (by omega)

/-! ### Commutativity -/

@[blueprint "aux:cert-ring-addpad-comm"
  (statement := /-- \emph{Commutativity of $\mathsf{Add}$ at two operands.} Let $x,y$ be
    operands with the bounds $(T,e,D)$, $x$ of width $\ge1$, $e\ge1$ and $D\ge2d_0+e+4$. Then
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Add}(x,y),\mathsf{Add}(y,x))$. (The law at the larger width $U$ is
    $\mathsf{Add}(x,y)\doteq\mathsf{Add}_U(\mathrm{pad}_Uy,\mathrm{pad}_Ux)$, and the
    right-hand side is $\mathsf{Add}(y,x)$ at the width $U$.) -/)]
theorem addPad_comm {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂) (hB₁ : 1 ≤ B₁)
    (hx : Congr.Operand hyps T e D x) (hy : Congr.Operand hyps T e D y) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.addPad x y) (A.toArithTemplates.addPad y x)]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have wy := hy.width_le
  have hU : 1 ≤ max B₁ B₂ := le_max_of_le_left hB₁
  have hU' : 1 ≤ max B₂ B₁ := le_max_of_le_right hB₁
  have hUT : max B₁ B₂ ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := operand_addPad A x y hU hx hy he1 hD₁
  have oM := operand_addOf A y x hU (le_max_right _ _) (le_max_left _ _) hUT hy hx he1 hD₁
  have oR := operand_addPad A y x hU' hy hx he1 hD₁
  have oX := operand_resize hx (le_max_left B₁ B₂) hUT he1 (by omega)
  have oY := operand_resize hy (le_max_right B₁ B₂) hUT he1 (by omega)
  have key := (A.addCommLaw_derivable _ hU).assign_chain rfl
    ![resize x (max B₁ B₂), resize y (max B₁ B₂)] (t := ![4 * T, 4 * T])
    (Fin.forall_fin_two.2 ⟨oX.1, oY.1⟩) (by omega) (Fin.forall_fin_two.2 ⟨oX.2.1, oY.2.1⟩) hD₁
    (Fin.forall_fin_two.2 ⟨oX.2.2, oY.2.2⟩)
  have key' : ∀ S ∈ (A.toArithTemplates.addOf (resize x (max B₁ B₂)) (resize y (max B₁ B₂)) ≐
      A.toArithTemplates.addOf (resize y (max B₁ B₂)) (resize x (max B₁ B₂))),
      PTK.Derives hyps D (4 * T + 4 * T + A.c₀ * max B₁ B₂ ^ A.c₀ * (4 * T)) S := by
    simpa [Law.subst, ArithTemplates.addCommLaw, ArithVar.input_subst_assign,
      Fin.sum_univ_two] using key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T ≤ 12 * T)
  have r := Congr.eqFormula_addPad_resize A y x hU' (by omega : max B₂ B₁ ≤ max B₁ B₂) hUT hy
    hx he1 (by omega)
  exact chain_two (L := A.toArithTemplates.addPad x y) key' r (by omega) (by omega)
    (by have := oL.1; omega) (by have := oM.1; omega) (by have := oR.1; omega) oL.2.1 oM.2.1
    oR.2.1 (by omega) (by omega)

@[blueprint "aux:cert-ring-mulpad-comm"
  (statement := /-- \emph{Commutativity of $\mathsf{Mul}$ at two operands.} Under the
    hypotheses of the lemma on $\mathsf{Add}$:
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Mul}(x,y),\mathsf{Mul}(y,x))$. -/)]
theorem mulPad_comm {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂) (hB₁ : 1 ≤ B₁)
    (hx : Congr.Operand hyps T e D x) (hy : Congr.Operand hyps T e D y) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.mulPad x y) (A.toArithTemplates.mulPad y x)]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have wy := hy.width_le
  have hU : 1 ≤ max B₁ B₂ := le_max_of_le_left hB₁
  have hU' : 1 ≤ max B₂ B₁ := le_max_of_le_right hB₁
  have hUT : max B₁ B₂ ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := operand_mulPad A x y hU hx hy he1 hD₁
  have oM := operand_mulOf A y x hU (le_max_right _ _) (le_max_left _ _) hUT hy hx he1 hD₁
  have oR := operand_mulPad A y x hU' hy hx he1 hD₁
  have oX := operand_resize hx (le_max_left B₁ B₂) hUT he1 (by omega)
  have oY := operand_resize hy (le_max_right B₁ B₂) hUT he1 (by omega)
  have key := (A.mulCommLaw_derivable _ hU).assign_chain rfl
    ![resize x (max B₁ B₂), resize y (max B₁ B₂)] (t := ![4 * T, 4 * T])
    (Fin.forall_fin_two.2 ⟨oX.1, oY.1⟩) (by omega) (Fin.forall_fin_two.2 ⟨oX.2.1, oY.2.1⟩) hD₁
    (Fin.forall_fin_two.2 ⟨oX.2.2, oY.2.2⟩)
  have key' : ∀ S ∈ (A.toArithTemplates.mulOf (resize x (max B₁ B₂)) (resize y (max B₁ B₂)) ≐
      A.toArithTemplates.mulOf (resize y (max B₁ B₂)) (resize x (max B₁ B₂))),
      PTK.Derives hyps D (4 * T + 4 * T + A.c₀ * max B₁ B₂ ^ A.c₀ * (4 * T)) S := by
    simpa [Law.subst, ArithTemplates.mulCommLaw, ArithVar.input_subst_assign,
      Fin.sum_univ_two] using key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T ≤ 12 * T)
  have r := Congr.eqFormula_mulPad_resize A y x hU' (by omega : max B₂ B₁ ≤ max B₁ B₂) hUT hy
    hx he1 (by omega)
  exact chain_two (L := A.toArithTemplates.mulPad x y) key' r (by omega) (by omega)
    (by have := oL.1; omega) (by have := oM.1; omega) (by have := oR.1; omega) oL.2.1 oM.2.1
    oR.2.1 (by omega) (by omega)

/-! ### Associativity -/

@[blueprint "aux:cert-ring-addpad-assoc"
  (statement := /-- \emph{Associativity of $\mathsf{Add}$ at three operands.} Let $x,y,z$ be
    operands with the bounds $(T,e,D)$, $x$ and $y$ of width $\ge1$, $e\ge1$ and
    $D\ge2d_0+e+4$. Then
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Add}(\mathsf{Add}(x,y),z),\mathsf{Add}(x,\mathsf{Add}(y,z))\bigr)$. (With $U$ the
    largest width and $X,Y,Z$ the paddings to the width $U$: the inner sums are the templates
    at the width $U$, the outer sums are congruent across widths, and the law is
    $\mathsf{Add}(\mathsf{Add}_U(X,Y),Z)\doteq\mathsf{Add}(X,\mathsf{Add}_U(Y,Z))$.) -/)]
theorem addPad_assoc {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (z : Interface V B₃) (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hx : Congr.Operand hyps T e D x)
    (hy : Congr.Operand hyps T e D y) (hz : Congr.Operand hyps T e D z) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.addPad (A.toArithTemplates.addPad x y) z)
        (A.toArithTemplates.addPad x (A.toArithTemplates.addPad y z))]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -⟩ := ringSize_facts A.c₀ T
  obtain ⟨-, -, -, f4⟩ := lvl_facts A.c₀ T
  have wx := hx.width_le
  have wy := hy.width_le
  have wz := hz.width_le
  obtain ⟨U, hU₁, hU₂, hU₃, hUT⟩ : ∃ U, B₁ ≤ U ∧ B₂ ≤ U ∧ B₃ ≤ U ∧ U ≤ T :=
    ⟨max (max B₁ B₂) B₃, by omega, by omega, by omega, by omega⟩
  have hU : 1 ≤ U := hB₁.trans hU₁
  have hD₁ : A.d₀ + e ≤ D := by omega
  have hD₂ : A.d₀ + (A.d₀ + e) ≤ D := by omega
  have he₁ : 1 ≤ A.d₀ + e := by omega
  /-- The operands of the outer sums: operands with the bounds $(\ell(c_0,T),d_0+e,D)$. -/
  have oxy := operand_addPad A x y (le_max_of_le_left hB₁) hx hy he1 hD₁
  have oyz := operand_addPad A y z (le_max_of_le_left hB₂) hy hz he1 hD₁
  have oXY := operand_addOf A x y hU hU₁ hU₂ hUT hx hy he1 hD₁
  have oYZ := operand_addOf A y z hU hU₂ hU₃ hUT hy hz he1 hD₁
  have oX := operand_resize hx hU₁ hUT he1 (by omega)
  have oY := operand_resize hy hU₂ hUT he1 (by omega)
  have oZ := operand_resize hz hU₃ hUT he1 (by omega)
  have ox₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D x := hx.mono g1 (by omega) le_rfl
  have oz₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D z := hz.mono g1 (by omega) le_rfl
  have oX₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D (resize x U) :=
    oX.mono (by omega) (by omega) le_rfl
  have oZ₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D (resize z U) :=
    oZ.mono (by omega) (by omega) le_rfl
  /-- The inner sums are the templates at the width $U$; an operand is its padding. -/
  have p₁ := (Congr.eqFormula_addPad_resize A x y (le_max_of_le_left hB₁)
    (by omega : max B₁ B₂ ≤ U) hUT hx hy he1 (by omega)).mono_bounds le_rfl g2
  have p₂ := (Congr.eqFormula_addPad_resize A y z (le_max_of_le_left hB₂)
    (by omega : max B₂ B₃ ≤ U) hUT hy hz he1 (by omega)).mono_bounds le_rfl g2
  have q₁ := resize_self_le A.c₀ hz hU₃ hUT he1 (by omega)
  have q₂ := resize_self_le A.c₀ hx hU₁ hUT he1 (by omega)
  /-- Congruence of the outer sums across widths. -/
  have l₁ := Congr.eqFormula_addPad_congr A (A.toArithTemplates.addPad x y) z
    (A.toArithTemplates.addOf (resize x U) (resize y U)) (resize z U) [] (by omega) (by omega)
    oxy oz₁ oXY oZ₁ p₁ q₁ (le_cube _) (by simp) he₁ (by omega)
  have l₂ := Congr.eqFormula_addPad_congr A x (A.toArithTemplates.addPad y z) (resize x U)
    (A.toArithTemplates.addOf (resize y U) (resize z U)) [] (by omega) (by omega)
    ox₁ oyz oX₁ oYZ q₂ p₂ (le_cube _) (by simp) he₁ (by omega)
  /-- The four interfaces of the chain. -/
  have oL := operand_addPad A (A.toArithTemplates.addPad x y) z (by omega) oxy oz₁ he₁ hD₂
  have oL' := operand_addPad A (A.toArithTemplates.addOf (resize x U) (resize y U))
    (resize z U) (by omega) oXY oZ₁ he₁ hD₂
  have oR' := operand_addPad A (resize x U)
    (A.toArithTemplates.addOf (resize y U) (resize z U)) (by omega) oX₁ oYZ he₁ hD₂
  have oR := operand_addPad A x (A.toArithTemplates.addPad y z) (by omega) ox₁ oyz he₁ hD₂
  /-- The law at the width $U$. -/
  have key := (A.addAssocLaw_derivable U hU).assign_chain rfl
    ![resize x U, resize y U, resize z U] (t := ![4 * T, 4 * T, 4 * T])
    (forall_fin_three oX.1 oY.1 oZ.1) (by omega) (forall_fin_three oX.2.1 oY.2.1 oZ.2.1) hD₁
    (forall_fin_three oX.2.2 oY.2.2 oZ.2.2)
  have key' : ∀ S ∈ (A.toArithTemplates.addPad
        (A.toArithTemplates.addOf (resize x U) (resize y U)) (resize z U) ≐
      A.toArithTemplates.addPad (resize x U)
        (A.toArithTemplates.addOf (resize y U) (resize z U))),
      PTK.Derives hyps D (4 * T + 4 * T + 4 * T + A.c₀ * U ^ A.c₀ * (4 * T)) S := by
    simpa [Law.subst, ArithTemplates.addAssocLaw, ArithVar.input_subst_assign,
      Fin.sum_univ_three] using key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T + 4 * T ≤ 12 * T)
  exact chain_three l₁ key' l₂ (by omega) (by omega) (by omega) (by have := oL.1; omega)
    (by have := oL'.1; omega) (by have := oR'.1; omega) (by have := oR.1; omega) oL.2.1
    oL'.2.1 oR'.2.1 oR.2.1 (by omega) (by omega)

@[blueprint "aux:cert-ring-mulpad-assoc"
  (statement := /-- \emph{Associativity of $\mathsf{Mul}$ at three operands.} Under the
    hypotheses of the lemma on $\mathsf{Add}$:
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Mul}(\mathsf{Mul}(x,y),z),\mathsf{Mul}(x,\mathsf{Mul}(y,z))\bigr)$. -/)]
theorem mulPad_assoc {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (z : Interface V B₃) (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hx : Congr.Operand hyps T e D x)
    (hy : Congr.Operand hyps T e D y) (hz : Congr.Operand hyps T e D z) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.mulPad (A.toArithTemplates.mulPad x y) z)
        (A.toArithTemplates.mulPad x (A.toArithTemplates.mulPad y z))]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -⟩ := ringSize_facts A.c₀ T
  obtain ⟨-, -, -, f4⟩ := lvl_facts A.c₀ T
  have wx := hx.width_le
  have wy := hy.width_le
  have wz := hz.width_le
  obtain ⟨U, hU₁, hU₂, hU₃, hUT⟩ : ∃ U, B₁ ≤ U ∧ B₂ ≤ U ∧ B₃ ≤ U ∧ U ≤ T :=
    ⟨max (max B₁ B₂) B₃, by omega, by omega, by omega, by omega⟩
  have hU : 1 ≤ U := hB₁.trans hU₁
  have hD₁ : A.d₀ + e ≤ D := by omega
  have hD₂ : A.d₀ + (A.d₀ + e) ≤ D := by omega
  have he₁ : 1 ≤ A.d₀ + e := by omega
  /-- The operands of the outer products: operands with the bounds
  $(\ell(c_0,T),d_0+e,D)$. -/
  have oxy := operand_mulPad A x y (le_max_of_le_left hB₁) hx hy he1 hD₁
  have oyz := operand_mulPad A y z (le_max_of_le_left hB₂) hy hz he1 hD₁
  have oXY := operand_mulOf A x y hU hU₁ hU₂ hUT hx hy he1 hD₁
  have oYZ := operand_mulOf A y z hU hU₂ hU₃ hUT hy hz he1 hD₁
  have oX := operand_resize hx hU₁ hUT he1 (by omega)
  have oY := operand_resize hy hU₂ hUT he1 (by omega)
  have oZ := operand_resize hz hU₃ hUT he1 (by omega)
  have ox₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D x := hx.mono g1 (by omega) le_rfl
  have oz₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D z := hz.mono g1 (by omega) le_rfl
  have oX₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D (resize x U) :=
    oX.mono (by omega) (by omega) le_rfl
  have oZ₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D (resize z U) :=
    oZ.mono (by omega) (by omega) le_rfl
  /-- The inner products are the templates at the width $U$; an operand is its padding. -/
  have p₁ := (Congr.eqFormula_mulPad_resize A x y (le_max_of_le_left hB₁)
    (by omega : max B₁ B₂ ≤ U) hUT hx hy he1 (by omega)).mono_bounds le_rfl g2
  have p₂ := (Congr.eqFormula_mulPad_resize A y z (le_max_of_le_left hB₂)
    (by omega : max B₂ B₃ ≤ U) hUT hy hz he1 (by omega)).mono_bounds le_rfl g2
  have q₁ := resize_self_le A.c₀ hz hU₃ hUT he1 (by omega)
  have q₂ := resize_self_le A.c₀ hx hU₁ hUT he1 (by omega)
  /-- Congruence of the outer products across widths. -/
  have l₁ := Congr.eqFormula_mulPad_congr A (A.toArithTemplates.mulPad x y) z
    (A.toArithTemplates.mulOf (resize x U) (resize y U)) (resize z U) [] (by omega) (by omega)
    oxy oz₁ oXY oZ₁ p₁ q₁ (le_cube _) (by simp) he₁ (by omega)
  have l₂ := Congr.eqFormula_mulPad_congr A x (A.toArithTemplates.mulPad y z) (resize x U)
    (A.toArithTemplates.mulOf (resize y U) (resize z U)) [] (by omega) (by omega)
    ox₁ oyz oX₁ oYZ q₂ p₂ (le_cube _) (by simp) he₁ (by omega)
  /-- The four interfaces of the chain. -/
  have oL := operand_mulPad A (A.toArithTemplates.mulPad x y) z (by omega) oxy oz₁ he₁ hD₂
  have oL' := operand_mulPad A (A.toArithTemplates.mulOf (resize x U) (resize y U))
    (resize z U) (by omega) oXY oZ₁ he₁ hD₂
  have oR' := operand_mulPad A (resize x U)
    (A.toArithTemplates.mulOf (resize y U) (resize z U)) (by omega) oX₁ oYZ he₁ hD₂
  have oR := operand_mulPad A x (A.toArithTemplates.mulPad y z) (by omega) ox₁ oyz he₁ hD₂
  /-- The law at the width $U$. -/
  have key := (A.mulAssocLaw_derivable U hU).assign_chain rfl
    ![resize x U, resize y U, resize z U] (t := ![4 * T, 4 * T, 4 * T])
    (forall_fin_three oX.1 oY.1 oZ.1) (by omega) (forall_fin_three oX.2.1 oY.2.1 oZ.2.1) hD₁
    (forall_fin_three oX.2.2 oY.2.2 oZ.2.2)
  have key' : ∀ S ∈ (A.toArithTemplates.mulPad
        (A.toArithTemplates.mulOf (resize x U) (resize y U)) (resize z U) ≐
      A.toArithTemplates.mulPad (resize x U)
        (A.toArithTemplates.mulOf (resize y U) (resize z U))),
      PTK.Derives hyps D (4 * T + 4 * T + 4 * T + A.c₀ * U ^ A.c₀ * (4 * T)) S := by
    simpa [Law.subst, ArithTemplates.mulAssocLaw, ArithVar.input_subst_assign,
      Fin.sum_univ_three] using key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T + 4 * T ≤ 12 * T)
  exact chain_three l₁ key' l₂ (by omega) (by omega) (by omega) (by have := oL.1; omega)
    (by have := oL'.1; omega) (by have := oR'.1; omega) (by have := oR.1; omega) oL.2.1
    oL'.2.1 oR'.2.1 oR.2.1 (by omega) (by omega)

/-! ### Distributivity -/

@[blueprint "aux:cert-ring-mulpad-addpad"
  (statement := /-- \emph{Distributivity at three operands.} Let $x,y,z$ be operands with
    the bounds $(T,e,D)$, $x$ and $y$ of width $\ge1$, $e\ge1$ and $D\ge2d_0+e+4$. Then
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Mul}(x,\mathsf{Add}(y,z)),\mathsf{Add}(\mathsf{Mul}(x,y),\mathsf{Mul}(x,z))
    \bigr)$. (With $X,Y,Z$ the paddings to the largest width $U$, the law is
    $\mathsf{Mul}(X,\mathsf{Add}_U(Y,Z))\doteq
    \mathsf{Add}_{2U}(\mathsf{Mul}_U(X,Y),\mathsf{Mul}_U(X,Z))$; its right-hand side is the
    sum of the two products of width $2U$ without padding.) -/)]
theorem mulPad_addPad {T e D : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (z : Interface V B₃) (hB₁ : 1 ≤ B₁) (hB₂ : 1 ≤ B₂) (hx : Congr.Operand hyps T e D x)
    (hy : Congr.Operand hyps T e D y) (hz : Congr.Operand hyps T e D z) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.mulPad x (A.toArithTemplates.addPad y z))
        (A.toArithTemplates.addPad (A.toArithTemplates.mulPad x y)
          (A.toArithTemplates.mulPad x z))]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, -, -⟩ := ringSize_facts A.c₀ T
  obtain ⟨-, -, -, f4⟩ := lvl_facts A.c₀ T
  have wx := hx.width_le
  have wy := hy.width_le
  have wz := hz.width_le
  obtain ⟨U, hU₁, hU₂, hU₃, hUT⟩ : ∃ U, B₁ ≤ U ∧ B₂ ≤ U ∧ B₃ ≤ U ∧ U ≤ T :=
    ⟨max (max B₁ B₂) B₃, by omega, by omega, by omega, by omega⟩
  have hU : 1 ≤ U := hB₁.trans hU₁
  have hD₁ : A.d₀ + e ≤ D := by omega
  have hD₂ : A.d₀ + (A.d₀ + e) ≤ D := by omega
  have he₁ : 1 ≤ A.d₀ + e := by omega
  /-- The operands of the outer operations: operands with the bounds
  $(\ell(c_0,T),d_0+e,D)$. -/
  have oyz := operand_addPad A y z (le_max_of_le_left hB₂) hy hz he1 hD₁
  have oYZ := operand_addOf A y z hU hU₂ hU₃ hUT hy hz he1 hD₁
  have oxy := operand_mulPad A x y (le_max_of_le_left hB₁) hx hy he1 hD₁
  have oxz := operand_mulPad A x z (le_max_of_le_left hB₁) hx hz he1 hD₁
  have oXY := operand_mulOf A x y hU hU₁ hU₂ hUT hx hy he1 hD₁
  have oXZ := operand_mulOf A x z hU hU₁ hU₃ hUT hx hz he1 hD₁
  have oX := operand_resize hx hU₁ hUT he1 (by omega)
  have oY := operand_resize hy hU₂ hUT he1 (by omega)
  have oZ := operand_resize hz hU₃ hUT he1 (by omega)
  have ox₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D x := hx.mono g1 (by omega) le_rfl
  have oX₁ : Congr.Operand hyps (lvl A.c₀ T) (A.d₀ + e) D (resize x U) :=
    oX.mono (by omega) (by omega) le_rfl
  have wXY := oXY.width_le
  /-- The inner operations are the templates at the width $U$. -/
  have p := (Congr.eqFormula_addPad_resize A y z (le_max_of_le_left hB₂)
    (by omega : max B₂ B₃ ≤ U) hUT hy hz he1 (by omega)).mono_bounds le_rfl g2
  have q := resize_self_le A.c₀ hx hU₁ hUT he1 (by omega)
  have m₁ := (Congr.eqFormula_mulPad_resize A x y (le_max_of_le_left hB₁)
    (by omega : max B₁ B₂ ≤ U) hUT hx hy he1 (by omega)).mono_bounds le_rfl g2
  have m₂ := (Congr.eqFormula_mulPad_resize A x z (le_max_of_le_left hB₁)
    (by omega : max B₁ B₃ ≤ U) hUT hx hz he1 (by omega)).mono_bounds le_rfl g2
  /-- Congruence of the outer operations across widths. -/
  have l₁ := Congr.eqFormula_mulPad_congr A x (A.toArithTemplates.addPad y z) (resize x U)
    (A.toArithTemplates.addOf (resize y U) (resize z U)) [] (by omega) (by omega)
    ox₁ oyz oX₁ oYZ q p (le_cube _) (by simp) he₁ (by omega)
  have l₂ := Congr.eqFormula_addPad_congr A (A.toArithTemplates.mulPad x y)
    (A.toArithTemplates.mulPad x z) (A.toArithTemplates.mulOf (resize x U) (resize y U))
    (A.toArithTemplates.mulOf (resize x U) (resize z U)) [] (by omega) (by omega)
    oxy oxz oXY oXZ m₁ m₂ (le_cube _) (by simp) he₁ (by omega)
  /-- The sum of the two products of width $2U$ is the template at the width $2U$. -/
  have l₃ := Congr.eqFormula_addPad_resize A
    (A.toArithTemplates.mulOf (resize x U) (resize y U))
    (A.toArithTemplates.mulOf (resize x U) (resize z U)) (U := 2 * U) (by omega) (by omega)
    (by omega) oXY oXZ he₁ (by omega)
  rw [resize_eq_self, resize_eq_self] at l₃
  /-- The interfaces of the chain. -/
  have oL := operand_mulPad A x (A.toArithTemplates.addPad y z) (by omega) ox₁ oyz he₁ hD₂
  have oL' := operand_mulPad A (resize x U)
    (A.toArithTemplates.addOf (resize y U) (resize z U)) (by omega) oX₁ oYZ he₁ hD₂
  have oR := operand_addPad A (A.toArithTemplates.mulPad x y) (A.toArithTemplates.mulPad x z)
    (by omega) oxy oxz he₁ hD₂
  have oR'' := operand_addPad A (A.toArithTemplates.mulOf (resize x U) (resize y U))
    (A.toArithTemplates.mulOf (resize x U) (resize z U)) (by omega) oXY oXZ he₁ hD₂
  have oR' : Congr.Operand hyps (lvl A.c₀ (lvl A.c₀ T)) (A.d₀ + (A.d₀ + e)) D
      (A.toArithTemplates.addOf (A.toArithTemplates.mulOf (resize x U) (resize y U))
        (A.toArithTemplates.mulOf (resize x U) (resize z U))) := by
    have h := operand_addOf A (A.toArithTemplates.mulOf (resize x U) (resize y U))
      (A.toArithTemplates.mulOf (resize x U) (resize z U)) (U := 2 * U) (by omega) le_rfl
      le_rfl (by omega) oXY oXZ he₁ hD₂
    rwa [resize_eq_self, resize_eq_self] at h
  /-- The law at the width $U$. -/
  have key := (A.mulAddLaw_derivable U hU).assign_chain rfl
    ![resize x U, resize y U, resize z U] (t := ![4 * T, 4 * T, 4 * T])
    (forall_fin_three oX.1 oY.1 oZ.1) (by omega) (forall_fin_three oX.2.1 oY.2.1 oZ.2.1) hD₁
    (forall_fin_three oX.2.2 oY.2.2 oZ.2.2)
  have key' : ∀ S ∈ (A.toArithTemplates.mulPad (resize x U)
        (A.toArithTemplates.addOf (resize y U) (resize z U)) ≐
      A.toArithTemplates.addOf (A.toArithTemplates.mulOf (resize x U) (resize y U))
        (A.toArithTemplates.mulOf (resize x U) (resize z U))),
      PTK.Derives hyps D (4 * T + 4 * T + 4 * T + A.c₀ * U ^ A.c₀ * (4 * T)) S := by
    simpa [Law.subst, ArithTemplates.mulAddLaw, ArithVar.input_subst_assign,
      Fin.sum_univ_three] using key
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T + 4 * T + 4 * T ≤ 12 * T)
  have h₃ := trans_le l₂ l₃ (N := eqSize (lvl₂ A.c₀ T)) (by omega) (by omega)
    (by have := oR.1; omega) (by have := oR''.1; omega) (by have := oR'.1; omega) oR.2.1
    oR''.2.1 oR'.2.1 (by omega) (by omega)
  exact chain_three l₁ key' h₃ (by omega) (by omega) le_rfl (by have := oL.1; omega)
    (by have := oL'.1; omega) (by have := oR'.1; omega) (by have := oR.1; omega) oL.2.1
    oL'.2.1 oR'.2.1 oR.2.1 (by omega) (by omega)

/-! ### The constants and the negative -/

@[blueprint "aux:cert-ring-addpad-zero"
  (statement := /-- \emph{$x+0=x$ at an operand.} Let $x$ (of width $\ge1$) and the constant
    $\underline0$ at a width $B_0$ be operands with the bounds $(T,e,D)$, $e\ge1$ and
    $D\ge2d_0+e+4$. Then $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Add}(x,\underline0),x)$. (The padding of $\underline0$ to the width
    $U$ of the sum is the constant $\underline0$ of the law.) -/)]
theorem addPad_zero {T e D Bz : ℕ} (x : Interface V B₁) (hB₁ : 1 ≤ B₁)
    (hx : Congr.Operand hyps T e D x)
    (hz : Congr.Operand hyps T e D (Interface.const Bz 0 : Interface V Bz)) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.addPad x (Interface.const Bz 0 : Interface V Bz)) x]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have wz := hz.width_le
  have hU : 1 ≤ max B₁ Bz := le_max_of_le_left hB₁
  have hUT : max B₁ Bz ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := operand_addPad A x (Interface.const Bz 0 : Interface V Bz) hU hx hz he1 hD₁
  have oX := operand_resize hx (le_max_left B₁ Bz) hUT he1 (by omega)
  have key := (A.addZeroLaw_derivable _ hU).assign_chain rfl ![resize x (max B₁ Bz)]
    (t := ![4 * T]) (Fin.forall_fin_one.2 oX.1) (by omega) (Fin.forall_fin_one.2 oX.2.1) hD₁
    (Fin.forall_fin_one.2 oX.2.2)
  have key' : ∀ S ∈ (A.toArithTemplates.addOf (resize x (max B₁ Bz))
        (Interface.const (max B₁ Bz) 0) ≐ resize x (max B₁ Bz)),
      PTK.Derives hyps D (4 * T + A.c₀ * max B₁ Bz ^ A.c₀ * (4 * T)) S := by
    simpa [Law.subst, ArithTemplates.addZeroLaw, ArithVar.input_subst_assign] using key
  /-- The left-hand side of the law is the sum of the judgement. -/
  have e₀ : A.toArithTemplates.addOf (resize x (max B₁ Bz)) (Interface.const (max B₁ Bz) 0) =
      A.toArithTemplates.addPad x (Interface.const Bz 0 : Interface V Bz) := by
    rw [← pad_const (V := V) (le_max_right B₁ Bz) 0
      (by rw [Int.natAbs_zero]; exact Nat.two_pow_pos _)]
    rfl
  rw [e₀] at key'
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T ≤ 12 * T)
  have q := resize_self_le A.c₀ hx (le_max_left B₁ Bz) hUT he1 (by omega)
  exact chain_two key' q (by omega) (by omega) (by have := oL.1; omega)
    (by have := oX.1; omega) (by have := hx.1; omega) oL.2.1 (by have := oX.2.1; omega)
    (by have := hx.2.1; omega) (by omega) (by omega)

@[blueprint "aux:cert-ring-mulpad-one"
  (statement := /-- \emph{$x\cdot1=x$ at an operand.} Let $x$ (of width $\ge1$) and the
    constant $\underline1$ at a width $B_1\ge1$ be operands with the bounds $(T,e,D)$,
    $e\ge1$ and $D\ge2d_0+e+4$. Then $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}(\mathsf{Mul}(x,\underline1),x)$. -/)]
theorem mulPad_one {T e D Bz : ℕ} (x : Interface V B₁) (hB₁ : 1 ≤ B₁) (hBz : 1 ≤ Bz)
    (hx : Congr.Operand hyps T e D x)
    (hz : Congr.Operand hyps T e D (Interface.const Bz 1 : Interface V Bz)) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.mulPad x (Interface.const Bz 1 : Interface V Bz)) x]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have wz := hz.width_le
  have hU : 1 ≤ max B₁ Bz := le_max_of_le_left hB₁
  have hUT : max B₁ Bz ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := operand_mulPad A x (Interface.const Bz 1 : Interface V Bz) hU hx hz he1 hD₁
  have oX := operand_resize hx (le_max_left B₁ Bz) hUT he1 (by omega)
  have key := (A.mulOneLaw_derivable _ hU).assign_chain rfl ![resize x (max B₁ Bz)]
    (t := ![4 * T]) (Fin.forall_fin_one.2 oX.1) (by omega) (Fin.forall_fin_one.2 oX.2.1) hD₁
    (Fin.forall_fin_one.2 oX.2.2)
  have key' : ∀ S ∈ (A.toArithTemplates.mulOf (resize x (max B₁ Bz))
        (Interface.const (max B₁ Bz) 1) ≐ resize x (max B₁ Bz)),
      PTK.Derives hyps D (4 * T + A.c₀ * max B₁ Bz ^ A.c₀ * (4 * T)) S := by
    simpa [Law.subst, ArithTemplates.mulOneLaw, ArithVar.input_subst_assign] using key
  /-- The left-hand side of the law is the product of the judgement. -/
  have e₀ : A.toArithTemplates.mulOf (resize x (max B₁ Bz)) (Interface.const (max B₁ Bz) 1) =
      A.toArithTemplates.mulPad x (Interface.const Bz 1 : Interface V Bz) := by
    rw [← pad_const (V := V) (le_max_right B₁ Bz) 1
      (by rw [Int.natAbs_one]; exact Nat.one_lt_two_pow (by omega))]
    rfl
  rw [e₀] at key'
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T ≤ 12 * T)
  have q := resize_self_le A.c₀ hx (le_max_left B₁ Bz) hUT he1 (by omega)
  exact chain_two key' q (by omega) (by omega) (by have := oL.1; omega)
    (by have := oX.1; omega) (by have := hx.1; omega) oL.2.1 (by have := oX.2.1; omega)
    (by have := hx.2.1; omega) (by omega) (by omega)

@[blueprint "aux:cert-ring-addpad-neg"
  (statement := /-- \emph{$x+(-x)=0$ at an operand.} Let the $B$-interface $x$ ($B\ge1$),
    its negative $\mathsf{Neg}(x)$ and the constant $\underline0$ at a width $B_0\le B+1$ be
    operands with the bounds $(T,e,D)$, $e\ge1$ and $D\ge2d_0+e+4$. Then
    $\mathsf{PTK}[D,\rho(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(\mathsf{Add}(x,\mathsf{Neg}(x)),\underline0)$. (Both operands of the sum
    have the width $B$, so that the negative of the padding is the padding of the negative;
    the constant $\underline0$ of the law, at the width $B+1$, is the padding of
    $\underline0$.) -/)]
theorem addPad_neg {T e D Bz : ℕ} (x : Interface V B₁) (hB₁ : 1 ≤ B₁) (hBz : Bz ≤ B₁ + 1)
    (hx : Congr.Operand hyps T e D x) (hxn : Congr.Operand hyps T e D x.neg)
    (hz : Congr.Operand hyps T e D (Interface.const Bz 0 : Interface V Bz)) (he1 : 1 ≤ e)
    (hD : 2 * A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (ringSize A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.addPad x x.neg)
        (Interface.const Bz 0 : Interface V Bz)]) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -, -, -, -⟩ := ringSize_facts A.c₀ T
  have wx := hx.width_le
  have hU : 1 ≤ max B₁ B₁ := le_max_of_le_left hB₁
  have hUT : max B₁ B₁ ≤ T := by omega
  have hD₁ : A.d₀ + e ≤ D := by omega
  have oL := operand_addPad A x x.neg hU hx hxn he1 hD₁
  have oX := operand_resize hx (le_max_left B₁ B₁) hUT he1 (by omega)
  have key := (A.addNegLaw_derivable _ hU).assign_chain rfl ![resize x (max B₁ B₁)]
    (t := ![4 * T]) (Fin.forall_fin_one.2 oX.1) (by omega) (Fin.forall_fin_one.2 oX.2.1) hD₁
    (Fin.forall_fin_one.2 oX.2.2)
  have key' : ∀ S ∈ (A.toArithTemplates.addOf (resize x (max B₁ B₁))
        (resize x (max B₁ B₁)).neg ≐ Interface.const (max B₁ B₁ + 1) 0),
      PTK.Derives hyps D (4 * T + A.c₀ * max B₁ B₁ ^ A.c₀ * (4 * T)) S := by
    simpa [Law.subst, ArithTemplates.addNegLaw, ArithVar.input_subst_assign] using key
  /-- The left-hand side of the law is the sum of the judgement. -/
  have e₀ : A.toArithTemplates.addOf (resize x (max B₁ B₁)) (resize x (max B₁ B₁)).neg =
      A.toArithTemplates.addPad x x.neg := by
    have h := neg_pad x (le_max_left B₁ B₁) (by omega)
    change A.toArithTemplates.addOf (x.pad (le_max_left B₁ B₁))
      (x.pad (le_max_left B₁ B₁)).neg = A.toArithTemplates.addOf (x.pad (le_max_left B₁ B₁))
      (x.neg.pad (le_max_left B₁ B₁))
    rw [h]
  rw [e₀] at key'
  have hlaw := law_le (c₀ := A.c₀) hUT (by omega : 4 * T ≤ 12 * T)
  /-- The constant of the law is the padding of the constant of the judgement. -/
  have e₁ : resize (Interface.const Bz 0 : Interface V Bz) (max B₁ B₁ + 1) =
      Interface.const (max B₁ B₁ + 1) 0 :=
    pad_const (by omega : Bz ≤ max B₁ B₁ + 1) 0
      (by rw [Int.natAbs_zero]; exact Nat.two_pow_pos _)
  have q := resize_self_le A.c₀ hz (U := max B₁ B₁ + 1) (by omega) (by omega) he1 (by omega)
  rw [e₁] at q
  have hzs := EncSize.size_const_le (V := V) (max B₁ B₁ + 1) 0
  have hzd := EncSize.depth_const_le (V := V) (max B₁ B₁ + 1) 0
  exact chain_two key' q (by omega) (by omega) (by have := oL.1; omega) (by omega)
    (by have := hz.1; omega) oL.2.1 (by omega) (by have := hz.2.1; omega) (by omega)
    (by omega)

end Ring

variable {V : Type u}

variable (A : ArithPackage)

/-- The ring axioms compile. -/
@[blueprint "lem:cert-compile-ring"
  (statement := /-- \emph{(R) compiles.} For every arithmetic package and every $c$ there is
    $K$ such that the eight commutative ring axioms compile with constant $K$. -/)]
theorem compile_ring (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (a b d : Expr V),
    AxiomCompiles A c K (.addComm a b) ∧ AxiomCompiles A c K (.addAssoc a b d) ∧
      AxiomCompiles A c K (.addZero a) ∧ AxiomCompiles A c K (.addNeg a) ∧
      AxiomCompiles A c K (.mulComm a b) ∧ AxiomCompiles A c K (.mulAssoc a b d) ∧
      AxiomCompiles A c K (.mulOne a) ∧ AxiomCompiles A c K (.mulAdd a b d) := by
  /-- Step 0 (constants and operands). There is $Q\ge1$ such that the encoding of every
  expression $e$ of operation depth $\le c$ and size $\le n$ is an operand with the bounds
  $(T,e_0,D)$, $T=Q\,n^Q$, $e_0=3+c\,(d_0+2)$, $D=D(d_0,c)$: it has size $\le T$ and depth
  $\le e_0$, and its canonicality sequent has a derivation of size $\le T$
  (\texttt{Congr.exists\_operand}). Here $n$ is the cost of the axiom, which bounds the sizes
  of all expressions of its judgement. The eight derivations below have size at most
  $\rho(c_0,T)\le K_2T^{K_2}$ (\texttt{Ring.polyBdd\_ringSize}), and $K=K_2Q^{K_2}+QK_2$. The
  depth is $D(d_0,c)\ge2d_0+e_0+4$: two nested templates over operands of depth $e_0$, and
  $4$ for an equality formula. -/
  obtain ⟨Q, hQ1, hQ⟩ := Congr.exists_operand A c
  obtain ⟨K₂, hK₂⟩ := Ring.polyBdd_ringSize A.c₀
  have hDk : compileDepth A.d₀ c = c * (A.d₀ + 2) + 2 * (A.d₀ + 2) + 8 := by
    unfold compileDepth
    ring
  have he1 : 1 ≤ 3 + c * (A.d₀ + 2) := by omega
  have hD : 2 * A.d₀ + (3 + c * (A.d₀ + 2)) + 4 ≤ compileDepth A.d₀ c := by omega
  have op : ∀ (V : Type u) (e : Expr V) (n : ℕ), e.opDepth ≤ c → e.size ≤ n →
      Congr.Operand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + c * (A.d₀ + 2))
        (compileDepth A.d₀ c) (enc A.toArithTemplates e).2 :=
    fun V e n he hn => hQ V e c n _ he le_rfl hn (by omega)
  have fin : ∀ n : ℕ, 1 ≤ n → Ring.ringSize A.c₀ (Q * n ^ Q) ≤
      (K₂ * Q ^ K₂ + Q * K₂) * n ^ (K₂ * Q ^ K₂ + Q * K₂) := fun n hn =>
    Order.le_of_polyBdd hn (hK₂ _ (Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn)))
  refine ⟨K₂ * Q ^ K₂ + Q * K₂, fun V a b d => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · /-- Step 1 ($a+b=b+a$). The law $\mathsf{Add}(x,y)\doteq\mathsf{Add}(y,x)$ at the
    encodings padded to their larger width $U$: its left-hand side is $[\![a+b]\!]$, and its
    right-hand side is $[\![b+a]\!]$ at the width $U$ (\texttt{Ring.addPad\_comm}). -/
    intro hc
    have hdep : a.opDepth ≤ c ∧ b.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    have hcost : a.size + b.size ≤ (Axiom.addComm a b).cost := by
      change _ ≤ (Axiom.addComm a b).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.addComm a b).cost := by
      have := Expr.size_pos a
      omega
    exact (Ring.addPad_comm A _ _ (one_le_enc_fst _ a) (op V a _ hdep.1 (by omega))
      (op V b _ hdep.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 2 ($(a+b)+d=a+(b+d)$). Let $U$ be the largest of the three widths and $X,Y,Z$
    the encodings padded to the width $U$. The inner sums $[\![a+b]\!]$, $[\![b+d]\!]$ are
    provably equal to $\mathsf{Add}_U(X,Y)$, $\mathsf{Add}_U(Y,Z)$; by the congruence of
    $\mathsf{Add}$ across widths the two sides of the axiom are provably equal to the two
    sides of the law
    $\mathsf{Add}(\mathsf{Add}_U(X,Y),Z)\doteq\mathsf{Add}(X,\mathsf{Add}_U(Y,Z))$
    (\texttt{Ring.addPad\_assoc}). -/
    intro hc
    have hdep : a.opDepth ≤ c ∧ b.opDepth ≤ c ∧ d.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    have hcost : a.size + b.size + d.size ≤ (Axiom.addAssoc a b d).cost := by
      change _ ≤ (Axiom.addAssoc a b d).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.addAssoc a b d).cost := by
      have := Expr.size_pos a
      omega
    exact (Ring.addPad_assoc A _ _ _ (one_le_enc_fst _ a) (one_le_enc_fst _ b)
      (op V a _ hdep.1 (by omega)) (op V b _ hdep.2.1 (by omega))
      (op V d _ hdep.2.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 3 ($a+\underline0=a$). The law $\mathsf{Add}(x,\underline0)\doteq x$ at the
    encoding of $a$: the constant $\underline0$ of the judgement has width $1$, and its
    padding to the width of $a$ is the constant of the law (\texttt{Ring.addPad\_zero}). -/
    intro hc
    have hdep : a.opDepth ≤ c ∧ (Expr.const 0 : Expr V).opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      simp only [opDepth]
      omega
    have hcost : a.size + (Expr.const 0 : Expr V).size ≤ (Axiom.addZero a).cost := by
      change _ ≤ (Axiom.addZero a).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.addZero a).cost := by
      have := Expr.size_pos a
      omega
    exact (Ring.addPad_zero A (Bz := (enc A.toArithTemplates (Expr.const 0 : Expr V)).1) _
      (one_le_enc_fst _ a) (op V a _ hdep.1 (by omega)) (op V (.const 0) _ hdep.2 (by omega))
      he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 4 ($a+(-a)=\underline0$). The law
    $\mathsf{Add}(x,\mathsf{Neg}\,x)\doteq\underline0$ at the encoding of $a$: the two
    operands of $[\![a+(-a)]\!]$ have the same width, so that no padding occurs, and the
    constant $\underline0$ of the law (at the width of the sum) is the padding of the
    constant of the judgement (\texttt{Ring.addPad\_neg}). -/
    intro hc
    have hdep : a.opDepth ≤ c ∧ (Expr.neg a).opDepth ≤ c ∧
        (Expr.const 0 : Expr V).opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      simp only [opDepth]
      omega
    have hcost : (Expr.neg a).size + (Expr.const 0 : Expr V).size ≤ (Axiom.addNeg a).cost := by
      change _ ≤ (Axiom.addNeg a).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hsn : a.size ≤ (Expr.neg a).size := by
      simp only [Expr.size]
      omega
    have hn : 1 ≤ (Axiom.addNeg a).cost := by
      have := Expr.size_pos a
      omega
    exact (Ring.addPad_neg A (Bz := (enc A.toArithTemplates (Expr.const 0 : Expr V)).1) _
      (one_le_enc_fst _ a)
      (by rw [Order.enc_zero_fst]; exact Nat.le_add_left 1 _)
      (op V a _ hdep.1 (by omega)) (op V (.neg a) _ hdep.2.1 (by omega))
      (op V (.const 0) _ hdep.2.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 5 ($a\cdot b=b\cdot a$). As Step 1, with the template $\mathsf{Mul}$
    (\texttt{Ring.mulPad\_comm}). -/
    intro hc
    have hdep : a.opDepth ≤ c ∧ b.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    have hcost : a.size + b.size ≤ (Axiom.mulComm a b).cost := by
      change _ ≤ (Axiom.mulComm a b).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.mulComm a b).cost := by
      have := Expr.size_pos a
      omega
    exact (Ring.mulPad_comm A _ _ (one_le_enc_fst _ a) (op V a _ hdep.1 (by omega))
      (op V b _ hdep.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 6 ($(a\cdot b)\cdot d=a\cdot(b\cdot d)$). As Step 2, with the template
    $\mathsf{Mul}$ (\texttt{Ring.mulPad\_assoc}). -/
    intro hc
    have hdep : a.opDepth ≤ c ∧ b.opDepth ≤ c ∧ d.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    have hcost : a.size + b.size + d.size ≤ (Axiom.mulAssoc a b d).cost := by
      change _ ≤ (Axiom.mulAssoc a b d).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.mulAssoc a b d).cost := by
      have := Expr.size_pos a
      omega
    exact (Ring.mulPad_assoc A _ _ _ (one_le_enc_fst _ a) (one_le_enc_fst _ b)
      (op V a _ hdep.1 (by omega)) (op V b _ hdep.2.1 (by omega))
      (op V d _ hdep.2.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 7 ($a\cdot\underline1=a$). As Step 3, with the law
    $\mathsf{Mul}(x,\underline1)\doteq x$; the constant $\underline1$ of the judgement has
    width $1$, which contains its only nonzero digit (\texttt{Ring.mulPad\_one}). -/
    intro hc
    have hdep : a.opDepth ≤ c ∧ (Expr.const 1 : Expr V).opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      simp only [opDepth]
      omega
    have hcost : a.size + (Expr.const 1 : Expr V).size ≤ (Axiom.mulOne a).cost := by
      change _ ≤ (Axiom.mulOne a).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.mulOne a).cost := by
      have := Expr.size_pos a
      omega
    exact (Ring.mulPad_one A (Bz := (enc A.toArithTemplates (Expr.const 1 : Expr V)).1) _
      (one_le_enc_fst _ a) (one_le_enc_fst _ _) (op V a _ hdep.1 (by omega))
      (op V (.const 1) _ hdep.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)
  · /-- Step 8 ($a\cdot(b+d)=a\cdot b+a\cdot d$). With $U$, $X,Y,Z$ as in Step 2, the law is
    $\mathsf{Mul}(X,\mathsf{Add}_U(Y,Z))\doteq
    \mathsf{Add}_{2U}(\mathsf{Mul}_U(X,Y),\mathsf{Mul}_U(X,Z))$. The left-hand side of the
    axiom is brought to the left-hand side of the law by the congruence of $\mathsf{Mul}$
    across widths, and the right-hand side by the congruence of $\mathsf{Add}$ across widths
    followed by the equality of the sum of two interfaces of width $2U$ with the template at
    the width $2U$ (\texttt{Ring.mulPad\_addPad}). -/
    intro hc
    have hdep : a.opDepth ≤ c ∧ b.opDepth ≤ c ∧ d.opDepth ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    have hcost : a.size + b.size + d.size ≤ (Axiom.mulAdd a b d).cost := by
      change _ ≤ (Axiom.mulAdd a b d).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    have hn : 1 ≤ (Axiom.mulAdd a b d).cost := by
      have := Expr.size_pos a
      omega
    exact (Ring.mulPad_addPad A _ _ _ (one_le_enc_fst _ a) (one_le_enc_fst _ b)
      (op V a _ hdep.1 (by omega)) (op V b _ hdep.2.1 (by omega))
      (op V d _ hdep.2.2 (by omega)) he1 hD).mono_bounds le_rfl (fin _ hn)

end Cert

end TC0SubExp
