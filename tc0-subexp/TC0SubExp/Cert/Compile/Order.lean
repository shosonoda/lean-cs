import TC0SubExp.Cert.Compile.Equality
import TC0SubExp.Cert.Compile.Can

/-!
# Compile: the order and integrality axioms (I3)

`compile_order`.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.

The four axioms are compiled from the four order laws O1–O4 of the arithmetic package
(`sqNonnegLaw`, `addNonnegLaw`, `addEqZeroLaw`, `mulEqZeroLaw`), instantiated at the encodings
of the two operands padded to their common width. All auxiliary declarations are in the
namespace `Cert.Order`.

## From hypothesis sequents to antecedent formulas

Three of the laws have hypothesis *sequents* besides the canonicality sequents (`nn(x)`,
`nn(y)`, `Add(x,y) ≐ 0`, `x ≠ 0`, `Mul(x,y) ≐ 0`), while the judgements have the corresponding
*formulas* in the antecedent. The passage is the deduction theorem `PTK.Derives.addCtx`: the
instance of the law is derived with the context `Γ₀ ⟹ Δ₀` of the judgement, and each
hypothesis sequent with this context is derivable:

* `x.sign, Γ₀ ⟹ Δ₀` if `¬x.sign ∈ Γ₀` (`Order.derives_nn_ctx`);
* the sequents of `u ≐ 0` if `eqFormula u 0 ∈ Γ₀` (`Order.eqSeqs_ctx_of_eqFormula`);
* `Γ₀ ⟹ x.mags, eqFormula x 0`, that is "`x ≠ 0` or `x = 0`", from `Can(x)`
  (`Order.eqFormula_zero_or_mags`); this is how the law O4 "`x ≠ 0, x·y = 0 ⊢ y = 0`" gives
  the disjunction `a·b = 0 ⟹ a = 0, b = 0` of the calculus.

## Widths

The laws speak about the padded operands and about the constant `0` at the width of the law,
the judgements about the encodings themselves and about the constant `0` at width `1`. The
equality judgements and the equality formulas of two pairs of interfaces with the same bits
(`Cert.magAt` at every position) are interchangeable: `Order.eqSeqs_ctx_of_eqFormula` and
`Order.eqFormula_of_eqSeqs_ctx`, with `Order.magAt_pad`, `Order.magAt_const_zero`.

## Sizes

The four derivations (`Order.derives_sqNonneg`, `derives_addNonneg`, `derives_addEqZero`,
`derives_mulEqZero`) have sizes that are explicit polynomials in a common bound `R` for the
sizes of the interfaces and of the derivations of their canonicality sequents
(`Order.bound`). `Order.PolyBdd` (closed under sums, products and powers) turns such a
polynomial into a bound `K * R ^ K` without computing the constant.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

namespace Order

/-! ### Polynomially bounded functions -/

/-- `PolyBdd f`: the function `f : ℕ → ℕ` is bounded by a polynomial, in the form
`f R ≤ K * R ^ K` for `R ≥ 1`. -/
@[blueprint "def:cert-order-polybdd"
  (statement := /-- A function $f\colon\mathbb N\to\mathbb N$ is \emph{polynomially bounded}
    if there is $K$ with $f(R)\le K\,R^K$ for all $R\ge1$. -/)]
def PolyBdd (f : ℕ → ℕ) : Prop := ∃ K : ℕ, ∀ R : ℕ, 1 ≤ R → f R ≤ K * R ^ K

@[blueprint "aux:cert-order-polybdd-const"
  (statement := /-- Constant functions are polynomially bounded. -/)]
theorem PolyBdd.const (n : ℕ) : PolyBdd fun _ => n :=
  ⟨n, fun _ hR => Nat.le_mul_of_pos_right n (Nat.one_le_pow _ _ hR)⟩

@[blueprint "aux:cert-order-polybdd-id"
  (statement := /-- The identity function is polynomially bounded. -/)]
theorem PolyBdd.id : PolyBdd fun R => R :=
  ⟨1, fun _ _ => by simp⟩

@[blueprint "aux:cert-order-polybdd-add"
  (statement := /-- The sum of two polynomially bounded functions is polynomially bounded
    (with the sum of the two constants). -/)]
theorem PolyBdd.add {f g : ℕ → ℕ} (hf : PolyBdd f) (hg : PolyBdd g) :
    PolyBdd fun R => f R + g R := by
  obtain ⟨K₁, h₁⟩ := hf
  obtain ⟨K₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, fun R hR => ?_⟩
  have e₁ : R ^ K₁ ≤ R ^ (K₁ + K₂) := Nat.pow_le_pow_right hR (Nat.le_add_right _ _)
  have e₂ : R ^ K₂ ≤ R ^ (K₁ + K₂) := Nat.pow_le_pow_right hR (Nat.le_add_left _ _)
  calc f R + g R ≤ K₁ * R ^ K₁ + K₂ * R ^ K₂ := Nat.add_le_add (h₁ R hR) (h₂ R hR)
    _ ≤ K₁ * R ^ (K₁ + K₂) + K₂ * R ^ (K₁ + K₂) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ e₁) (Nat.mul_le_mul_left _ e₂)
    _ = (K₁ + K₂) * R ^ (K₁ + K₂) := (Nat.add_mul _ _ _).symm

@[blueprint "aux:cert-order-polybdd-mul"
  (statement := /-- The product of two polynomially bounded functions is polynomially
    bounded: $K_1R^{K_1}\cdot K_2R^{K_2}=K_1K_2\,R^{K_1+K_2}$. -/)]
theorem PolyBdd.mul {f g : ℕ → ℕ} (hf : PolyBdd f) (hg : PolyBdd g) :
    PolyBdd fun R => f R * g R := by
  obtain ⟨K₁, h₁⟩ := hf
  obtain ⟨K₂, h₂⟩ := hg
  refine ⟨K₁ * K₂ + (K₁ + K₂), fun R hR => ?_⟩
  calc f R * g R ≤ K₁ * R ^ K₁ * (K₂ * R ^ K₂) := Nat.mul_le_mul (h₁ R hR) (h₂ R hR)
    _ = K₁ * K₂ * R ^ (K₁ + K₂) := by
      rw [Nat.pow_add]
      ring
    _ ≤ (K₁ * K₂ + (K₁ + K₂)) * R ^ (K₁ * K₂ + (K₁ + K₂)) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hR (Nat.le_add_left _ _))

@[blueprint "aux:cert-order-polybdd-pow"
  (statement := /-- A fixed power of a polynomially bounded function is polynomially
    bounded: $(K\,R^K)^n=K^n\,R^{Kn}$. -/)]
theorem PolyBdd.pow {f : ℕ → ℕ} (hf : PolyBdd f) (n : ℕ) : PolyBdd fun R => f R ^ n := by
  obtain ⟨K, h⟩ := hf
  refine ⟨K ^ n + K * n, fun R hR => ?_⟩
  calc f R ^ n ≤ (K * R ^ K) ^ n := Nat.pow_le_pow_left (h R hR) n
    _ = K ^ n * R ^ (K * n) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ (K ^ n + K * n) * R ^ (K ^ n + K * n) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hR (Nat.le_add_left _ _))

@[blueprint "aux:cert-order-le-of-polybdd"
  (statement := /-- For natural numbers with $n\ge1$ and $F\le K\,(Q\,n^Q)^K$:
    $F\le K'\,n^{K'}$ with $K'=K\,Q^K+QK$. -/)]
theorem le_of_polyBdd {K Q n F : ℕ} (hn : 1 ≤ n) (h : F ≤ K * (Q * n ^ Q) ^ K) :
    F ≤ (K * Q ^ K + Q * K) * n ^ (K * Q ^ K + Q * K) := by
  calc F ≤ K * (Q * n ^ Q) ^ K := h
    _ = K * Q ^ K * n ^ (Q * K) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    _ ≤ (K * Q ^ K + Q * K) * n ^ (K * Q ^ K + Q * K) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hn (Nat.le_add_left _ _))

/-! ### The sizes of the four derivations -/

/-- The size of an instance of a law on two operands of size at most `R`, after padding. -/
@[blueprint "def:cert-order-lawsize"
  (statement := /-- $\lambda(c_0,R):=2(3R+1)+c_0R^{c_0}\cdot2R$: a bound for the size of the
    derivation of an instance of a law of the package on two operands of size $\le R$ (and
    width $\le R$) with derivations of size $\le R$ of their canonicality sequents, padded
    to their common width: $3R+1$ for each padded canonicality sequent, and the size
    $c_0W^{c_0}$ of the law times the size $2R$ of a padded operand. -/)]
def lawSize (c₀ R : ℕ) : ℕ := 2 * (3 * R + 1) + c₀ * R ^ c₀ * (2 * R)

/-- A bound for the total size of the context of an order axiom. -/
@[blueprint "def:cert-order-ctxsize"
  (statement := /-- $\gamma(R):=2R+2+6(2R+1)^2$: a bound for the total size of the context
    formulas (two negated sign bits and two equality formulas of interfaces of size
    $\le R$). -/)]
def ctxSize (R : ℕ) : ℕ := 2 * R + 2 + 6 * (2 * R + 1) ^ 2

/-- A bound for the size of the derivation of a hypothesis sequent of an order law with the
context. -/
@[blueprint "def:cert-order-hypsize"
  (statement := /-- $\eta(R):=61(2R+1)^2+\gamma(R)+2R(44R+31)+5R+4$: a bound for the size of
    the derivation of a hypothesis sequent of an order law with the context of the
    judgement. -/)]
def hypSize (R : ℕ) : ℕ :=
  61 * (2 * R + 1) ^ 2 + ctxSize R + 2 * R * (44 * R + 31) + 5 * R + 4

/-- A bound for the size of the derivation of an equality formula from an order law. -/
@[blueprint "def:cert-order-eqsize"
  (statement := /-- $\varepsilon(c_0,R):=2R\,\bigl(2\lambda(c_0,R)(\eta(R)+2+\gamma(R))
    +8(2R+\gamma(R))+23\bigr)$: the size of the derivation of the equality formula concluded
    by the laws O3 and O4 (the deduction theorem multiplies the size $\lambda$ of the law by
    $\eta+2+\gamma$; the introduction of the equality formula multiplies by the size of the
    two interfaces). -/)]
def eqSize (c₀ R : ℕ) : ℕ :=
  2 * R * (2 * (lawSize c₀ R * (hypSize R + 2 + ctxSize R)) + 8 * (2 * R + ctxSize R) + 23)

/-- The common size bound of the derivations of the four order axioms. -/
@[blueprint "def:cert-order-bound"
  (statement := /-- $\beta(c_0,R):=(2\lambda+1)+(2\lambda(9R+10)+1)+\varepsilon+2\varepsilon$
    with $\lambda=\lambda(c_0,R)$, $\varepsilon=\varepsilon(c_0,R)$: the sum of the sizes of
    the derivations of the four order axioms. -/)]
def bound (c₀ R : ℕ) : ℕ :=
  (2 * lawSize c₀ R + 1) + (2 * (lawSize c₀ R * (9 * R + 10)) + 1) + eqSize c₀ R +
    2 * eqSize c₀ R

@[blueprint "aux:cert-order-polybdd-bound"
  (statement := /-- For every $c_0$ the function $R\mapsto\beta(c_0,R)$ is polynomially
    bounded (it is built from $R$ and constants by sums, products and powers). -/)]
theorem polyBdd_bound (c₀ : ℕ) : PolyBdd fun R => bound c₀ R := by
  unfold bound eqSize hypSize ctxSize lawSize
  repeat first
    | exact PolyBdd.id
    | exact PolyBdd.const _
    | apply PolyBdd.add
    | apply PolyBdd.mul
    | apply PolyBdd.pow

@[blueprint "aux:cert-order-le-bound"
  (statement := /-- Each of the four sizes $2\lambda+1$, $2\lambda(9R+10)+1$, $\varepsilon$,
    $2\varepsilon$ is at most $\beta(c_0,R)$. -/)]
theorem le_bound (c₀ R : ℕ) :
    2 * lawSize c₀ R + 1 ≤ bound c₀ R ∧ 2 * (lawSize c₀ R * (9 * R + 10)) + 1 ≤ bound c₀ R ∧
      eqSize c₀ R ≤ bound c₀ R ∧ 2 * eqSize c₀ R ≤ bound c₀ R := by
  unfold bound
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

@[blueprint "aux:cert-order-law-size"
  (statement := /-- For natural numbers with $W\le R$:
    $(3R+1)+(3R+1)+c_0W^{c_0}\cdot2R\le\lambda(c_0,R)$. -/)]
theorem lawSize_ge {c₀ W R : ℕ} (hW : W ≤ R) :
    3 * R + 1 + (3 * R + 1) + c₀ * W ^ c₀ * (2 * R) ≤ lawSize c₀ R := by
  have h := Nat.mul_le_mul_right (2 * R) (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hW c₀))
  unfold lawSize
  omega

/-! ### Bits of the constant zero and of a padding -/

open Formula

variable {V : Type u} {B B' C C' : ℕ}

@[blueprint "aux:cert-order-sign-const-zero"
  (statement := /-- The sign bit of the constant interface $\underline0$ (at any width) is
    $\bot$. -/)]
lemma sign_const_zero (B : ℕ) : (Interface.const B 0 : Interface V B).sign = Formula.bot := by
  simp [Interface.const]

@[blueprint "aux:cert-order-magat-const-zero"
  (statement := /-- Every magnitude bit of the constant interface $\underline0$ (at any
    width, at any position) is $\bot$: $\underline0_{[i]}=\bot$. -/)]
lemma magAt_const_zero (B i : ℕ) :
    magAt (Interface.const B 0 : Interface V B) i = Formula.bot := by
  unfold magAt
  split_ifs <;> simp [Interface.const]

@[blueprint "aux:cert-order-magat-pad"
  (statement := /-- Padding does not change the magnitude bit at a position:
    $\mathrm{pad}_{B'}(x)_{[i]}=x_{[i]}$ for every $i\in\mathbb N$. -/)]
lemma magAt_pad (x : Interface V B) (h : B ≤ B') (i : ℕ) : magAt (x.pad h) i = magAt x i := by
  by_cases hi : i < B'
  · rw [magAt_of_lt _ hi, pad_mag]
  · rw [magAt_of_le _ (Nat.le_of_not_lt hi), magAt_of_le _ (h.trans (Nat.le_of_not_lt hi))]

@[blueprint "aux:cert-order-mags-subset-pad"
  (statement := /-- The magnitude bits of $x$ are magnitude bits of
    $\mathrm{pad}_{B'}(x)$. -/)]
lemma mags_subset_pad (x : Interface V B) (h : B ≤ B') : x.mags ⊆ (x.pad h).mags := by
  rw [Interface.mags_pad]
  exact List.subset_append_left _ _

@[blueprint "aux:cert-order-sizelist-mags"
  (statement := /-- The total size of the magnitude bits of an interface is at most its
    size. -/)]
lemma sizeList_mags_le (x : Interface V B) : sizeList x.mags ≤ x.size := by
  have h := size_eq_sign_add_mags x
  omega

@[blueprint "aux:cert-order-depthlist-mags"
  (statement := /-- The magnitude bits of an interface have at most the depth of the
    interface. -/)]
lemma depthList_mags_le (x : Interface V B) : depthList x.mags ≤ x.depth := by
  have h := depth_eq_max_sign_mags x
  omega

/-! ### Generic PTK derivations -/

variable {hyps : Set (Sequent V)} {d s : ℕ} {Γ Δ : List (Formula V)}

@[blueprint "aux:cert-order-bot-left"
  (statement := /-- \emph{Ex falso.} For lists $\Gamma,\Delta$ with
    $S=(\bot,\Gamma\Rightarrow\Delta)$ of depth $\le d$:
    $\mathsf{PTK}[d,\ 2+|S|]\vdash_{\mathcal H}S$ (the initial sequent $\bot\Rightarrow$,
    then weakening). -/)]
theorem derives_bot_left (Γ Δ : List (Formula V))
    (hd : Sequent.depth (Formula.bot :: Γ ⟹ Δ) ≤ d) :
    PTK.Derives hyps d (2 + Sequent.size (Formula.bot :: Γ ⟹ Δ)) (Formula.bot :: Γ ⟹ Δ) := by
  have h1 : 1 ≤ d := by seq_arith
  exact ((PTK.Derives.thr_succ_nil (hyps := hyps) 0).mono_bounds h1 le_rfl).weaken_of_depth_le
    (List.cons_subset_cons _ (List.nil_subset Γ)) (List.nil_subset Δ) hd

@[blueprint "aux:cert-order-nn-ctx"
  (statement := /-- \emph{The nonnegativity sequent with a context.} Let $\Gamma,\Delta$ be
    lists of formulas with $\neg F\in\Gamma$ and $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$.
    Then $\mathsf{PTK}[d,\ 5|F|+|\Gamma|+|\Delta|+4]\vdash_{\mathcal H}
    F,\Gamma\Rightarrow\Delta$ (weakening of $\neg F,F\Rightarrow$). -/)]
theorem derives_nn_ctx (F : Formula V) (hF : Formula.neg F ∈ Γ)
    (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    PTK.Derives hyps d (5 * F.size + sizeList Γ + sizeList Δ + 4) (F :: Γ ⟹ Δ) := by
  have hFd : F.depth + 1 ≤ d := by
    have h := PTK.depth_le_of_mem_ante hF hd
    rwa [Formula.depth_neg] at h
  refine (((PTK.Derives.neg_ax_left (hyps := hyps) F).mono_bounds hFd le_rfl).weaken_le
    (Γ' := F :: Γ) (Δ' := Δ) (L := F.size + sizeList Γ + sizeList Δ + 1)
    (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hF, List.cons_subset_cons F (List.nil_subset Γ)⟩)
    (List.nil_subset Δ) ?_ ?_).mono_bounds le_rfl ?_
  · seq_arith
  · seq_arith
  · omega

@[blueprint "aux:cert-order-eqseqs-of-formula"
  (statement := /-- \emph{From the equality formula to the equality judgement of interfaces
    with the same bits.} Let $x,y$ and $x',y'$ be two pairs of interfaces (of four arbitrary
    widths) with ${x'}^\pm=x^\pm$, ${y'}^\pm=y^\pm$ and $x'_{[i]}=x_{[i]}$, $y'_{[i]}=y_{[i]}$
    for every $i\in\mathbb N$. Let $\mathrm{Eq}(x,y)\in\Gamma$ and
    $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$, $N=|x|+|y|$. Then every sequent $T$ of the
    equality judgement $x'\doteq y'$ satisfies
    $\mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}T[\Gamma,\Delta]$. -/)]
theorem eqSeqs_ctx_of_eqFormula (x : Interface V B) (y : Interface V B') (x' : Interface V C)
    (y' : Interface V C') (hxs : x'.sign = x.sign) (hys : y'.sign = y.sign)
    (hxm : ∀ i, magAt x' i = magAt x i) (hym : ∀ i, magAt y' i = magAt y i)
    (hΓ : eqFormula x y ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    ∀ T ∈ (x' ≐ y'), PTK.Derives hyps d
      (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ)) (T.addCtx Γ Δ) := by
  intro T hT
  rcases mem_eqSeqs_iff.1 hT with (rfl | rfl) | ⟨i, -, rfl | rfl⟩
  · rw [hxs, hys]
    exact (PTK.Derives.eqFormula_elim_sign_ctx x y hΓ hd).1
  · rw [hxs, hys]
    exact (PTK.Derives.eqFormula_elim_sign_ctx x y hΓ hd).2
  · rw [hxm, hym]
    exact (PTK.Derives.eqFormula_elim_mag_ctx x y i hΓ hd).1
  · rw [hxm, hym]
    exact (PTK.Derives.eqFormula_elim_mag_ctx x y i hΓ hd).2

@[blueprint "aux:cert-order-formula-of-eqseqs"
  (statement := /-- \emph{From the equality judgement to the equality formula of interfaces
    with the same bits.} Let $x,y$ (of widths $B,B'$) and $x',y'$ (of widths $C,C'$) be two
    pairs of interfaces with ${x'}^\pm=x^\pm$, ${y'}^\pm=y^\pm$ and $x'_{[i]}=x_{[i]}$,
    $y'_{[i]}=y_{[i]}$ for every $i$, and $\max(B,B')\le\max(C,C')$. If every sequent $T$ of
    $x'\doteq y'$ satisfies $\mathsf{PTK}[d,s]\vdash_{\mathcal H}T[\Gamma,\Delta]$, then,
    with $N=|x|+|y|$,
    \[ \mathsf{PTK}\bigl[\max(d,\mathrm{dp}(\mathrm{Eq}(x,y))),\
       N\,(2s+8(N+|\Gamma|+|\Delta|)+23)\bigr]\vdash_{\mathcal H}
       \Gamma\Rightarrow\mathrm{Eq}(x,y),\Delta. \] -/)]
theorem eqFormula_of_eqSeqs_ctx (x : Interface V B) (y : Interface V B') (x' : Interface V C)
    (y' : Interface V C') (hxs : x'.sign = x.sign) (hys : y'.sign = y.sign)
    (hxm : ∀ i, magAt x' i = magAt x i) (hym : ∀ i, magAt y' i = magAt y i)
    (hW : max B B' ≤ max C C') (Γ Δ : List (Formula V))
    (h : ∀ T ∈ (x' ≐ y'), PTK.Derives hyps d s (T.addCtx Γ Δ)) :
    PTK.Derives hyps (max d (eqFormula x y).depth)
      ((x.size + y.size) * (2 * s + 8 * (x.size + y.size + sizeList Γ + sizeList Δ) + 23))
      (Γ ⟹ eqFormula x y :: Δ) := by
  have a1 := h _ (mem_eqSeqs_iff.2 (Or.inl (Or.inl rfl)))
  have a2 := h _ (mem_eqSeqs_iff.2 (Or.inl (Or.inr rfl)))
  rw [hxs, hys] at a1 a2
  refine PTK.Derives.eqFormula_intro x y Γ Δ ⟨a1, a2⟩ fun i hi => ?_
  have b1 := h _ (mem_eqSeqs_iff.2 (Or.inr ⟨i, hi.trans_le hW, Or.inl rfl⟩))
  have b2 := h _ (mem_eqSeqs_iff.2 (Or.inr ⟨i, hi.trans_le hW, Or.inr rfl⟩))
  rw [hxm, hym] at b1 b2
  exact ⟨b1, b2⟩

@[blueprint "aux:cert-order-zero-or-mags"
  (statement := /-- \emph{``$x=0$ or $x\ne0$''.} Let $x$ be an interface with
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\mathrm{Can}(x)$, $\underline0$ the constant zero
    at any width, both of size $\le R$, and $\Delta$ a list of formulas of depth $\le d$ and
    total size $\le L$ that contains the magnitude bits of $x$. If
    $\mathrm{dp}(\mathrm{Eq}(x,\underline0))\le d$, then
    \[ \mathsf{PTK}\bigl[d,\ 2R\,(2(s+3R+L+4)+8(2R+L)+23)\bigr]\vdash_{\mathcal H}\
       \Rightarrow\mathrm{Eq}(x,\underline0),\Delta. \]
    (Every bit of $x$ implies $\bot$ or a formula of $\Delta$: the sign bit by
    $\mathrm{Can}(x)$, a magnitude bit because it is in $\Delta$; and $\bot$ implies
    everything.) -/)]
theorem eqFormula_zero_or_mags (x : Interface V B) (Bz : ℕ) {Δ : List (Formula V)}
    (hΔ : x.mags ⊆ Δ) {R L : ℕ} (hx : x.size ≤ R)
    (hz : (Interface.const Bz 0 : Interface V Bz).size ≤ R) (hL : sizeList Δ ≤ L)
    (hcan : PTK.Derives hyps d s x.canSeq) (hd : depthList Δ ≤ d)
    (hde : (eqFormula x (Interface.const Bz 0 : Interface V Bz)).depth ≤ d) :
    PTK.Derives hyps d (2 * R * (2 * (s + 3 * R + L + 4) + 8 * (2 * R + L) + 23))
      ([] ⟹ eqFormula x (Interface.const Bz 0 : Interface V Bz) :: Δ) := by
  have h1 : 1 ≤ d := by
    have h := depth_eqFormula_eq x (Interface.const Bz 0 : Interface V Bz)
    omega
  have hxd : x.depth ≤ d := by
    have h := hcan.depth_le
    rwa [x.size_depth_canSeq.2] at h
  have hsd := depth_sign_le x
  have hss := size_sign_le x
  have hpos := Formula.size_pos x.sign
  /-- $\bot$ implies everything. -/
  have key : ∀ F : Formula V, F.depth ≤ d → F.size ≤ R →
      PTK.Derives hyps d (s + 3 * R + L + 4) ([Formula.bot] ⟹ F :: Δ) := by
    intro F hF hFs
    refine (derives_bot_left (hyps := hyps) [] (F :: Δ) (d := d) ?_).mono_bounds le_rfl ?_
    · seq_arith
    · seq_arith
  /-- The sign bit: a weakening of $\mathrm{Can}(x)$. -/
  have hsign : PTK.Derives hyps d (s + 3 * R + L + 4) ([x.sign] ⟹ Formula.bot :: Δ) := by
    refine (hcan.weaken_le (Γ := [x.sign]) (Δ := x.mags) (Γ' := [x.sign])
      (Δ' := Formula.bot :: Δ) (L := R + L + 2) (List.Subset.refl _)
      (fun F hF => List.mem_cons_of_mem _ (hΔ hF)) ?_ ?_).mono_bounds le_rfl (by omega)
    · seq_arith
    · seq_arith
  /-- A magnitude bit: it is in $\Delta$, or it is $\bot$. -/
  have hmag : ∀ i, PTK.Derives hyps d (s + 3 * R + L + 4)
      ([magAt x i] ⟹ Formula.bot :: Δ) := by
    intro i
    by_cases hi : i < B
    · have hmem : magAt x i ∈ Δ := hΔ (magAt_mem_mags x hi)
      have hFs := size_magAt_le x i
      have hFd := depth_magAt_le x i
      refine (((PTK.Derives.ax (hyps := hyps) (magAt x i)).mono_bounds (by omega)
        le_rfl).weaken_le (Γ' := [magAt x i]) (Δ' := Formula.bot :: Δ) (L := R + L + 2)
        (List.Subset.refl _) (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hmem, List.nil_subset _⟩)
        ?_ ?_).mono_bounds le_rfl (by omega)
      · seq_arith
      · seq_arith
    · rw [magAt_of_le x (Nat.le_of_not_lt hi)]
      exact key Formula.bot (by seq_arith) (by seq_arith)
  have fin := PTK.Derives.eqFormula_intro (hyps := hyps) x
    (Interface.const Bz 0 : Interface V Bz) [] Δ (d := d) (s := s + 3 * R + L + 4)
    (by
      rw [sign_const_zero]
      exact ⟨hsign, key x.sign (by omega) (by omega)⟩)
    (fun i _ => by
      rw [magAt_const_zero]
      have hFs := size_magAt_le x i
      have hFd := depth_magAt_le x i
      exact ⟨hmag i, key (magAt x i) (by omega) (by omega)⟩)
  refine fin.mono_bounds (max_le le_rfl hde) (Nat.mul_le_mul (by omega) ?_)
  seq_arith

@[blueprint "aux:cert-order-pad-facts"
  (statement := /-- \emph{A padded operand.} Let $x$ be a $B$-interface of size $\le R$ and
    depth $\le e$ ($e\ge1$) with $\mathsf{PTK}[D,R]\vdash_{\mathcal H}\mathrm{Can}(x)$,
    $D\ge1$, and $B\le W\le R$. Then $\mathrm{pad}_W(x)$ has size $\le2R$ and depth $\le e$,
    and $\mathsf{PTK}[D,\ 3R+1]\vdash_{\mathcal H}\mathrm{Can}(\mathrm{pad}_W(x))$. -/)]
theorem pad_facts (x : Interface V B) {W : ℕ} (h : B ≤ W) {R e D : ℕ} (hW : W ≤ R)
    (hx : x.size ≤ R) (hex : x.depth ≤ e) (he : 1 ≤ e) (hD : 1 ≤ D)
    (hcx : PTK.Derives hyps D R x.canSeq) :
    (x.pad h).size ≤ 2 * R ∧ (x.pad h).depth ≤ e ∧
      PTK.Derives hyps D (3 * R + 1) (x.pad h).canSeq := by
  refine ⟨?_, (x.depth_pad_le h).trans (max_le hex he), ?_⟩
  · rw [x.size_pad h]
    omega
  · exact (hcx.canSeq_pad h hD).mono_bounds le_rfl (by omega)

/-! ### The four order laws at two interfaces of arbitrary widths -/

variable (A : ArithPackage)

@[blueprint "aux:cert-order-sq-nonneg"
  (statement := /-- \emph{O1 at an interface.} Let $x$ be an interface of width $\ge1$, size
    $\le R$ and depth $\le e$ with $\mathsf{PTK}[D,R]\vdash_{\mathcal H}\mathrm{Can}(x)$, let
    $\mathsf{Mul}(x,x)$ have depth $\le e$, $e\ge1$, $d_0+e\le D$ and $e+4\le D$. Then
    $\mathsf{PTK}[D,\ 2\lambda(c_0,R)+1]\vdash_{\mathcal H}\
    \Rightarrow\neg\mathsf{Mul}(x,x)^\pm$. -/)]
theorem derives_sqNonneg (x : Interface V B) (hB : 1 ≤ B) {R e D : ℕ} (hx : x.size ≤ R)
    (hex : x.depth ≤ e) (hu : (A.toArithTemplates.mulPad x x).depth ≤ e) (he : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) (heD : e + 4 ≤ D) (hcx : PTK.Derives hyps D R x.canSeq) :
    PTK.Derives hyps D (2 * lawSize A.c₀ R + 1)
      ([] ⟹ [Formula.neg (A.toArithTemplates.mulPad x x).sign]) := by
  have hw := x.width_lt_size
  have hW : max B B ≤ R := by omega
  obtain ⟨hps, hpd, hpc⟩ := pad_facts x (le_max_left B B) hW hx hex he (by omega) hcx
  /-- The instance of the law O1 at the padded operand. -/
  have key := (A.sqNonnegLaw_derivable (max B B) (le_max_of_le_left hB)).assign_chain rfl
    ![x.pad (le_max_left B B)] (t := ![3 * R + 1]) (Fin.forall_fin_one.2 hps) (by omega)
    (Fin.forall_fin_one.2 hpd) hD (Fin.forall_fin_one.2 hpc)
  simp only [Law.subst, ArithTemplates.sqNonnegLaw, ArithVar.input_subst_assign,
    Fin.sum_univ_one, List.map_cons, List.map_nil, Interface.nnSeq_subst,
    ArithTemplates.subst_mulOf, Matrix.cons_val_zero, List.mem_singleton, forall_eq] at key
  have hlaw := lawSize_ge (c₀ := A.c₀) hW
  have key' : PTK.Derives hyps D (lawSize A.c₀ R)
      ([(A.toArithTemplates.mulPad x x).sign] ⟹ []) :=
    key.mono_bounds le_rfl (by omega)
  /-- Negation right. -/
  have hs := key'.size_le
  have hsd := depth_sign_le (A.toArithTemplates.mulPad x x)
  refine key'.negR.mono_bounds (by omega) ?_
  seq_arith

@[blueprint "aux:cert-order-add-nonneg"
  (statement := /-- \emph{O2 at two interfaces.} Let $x,y$ be interfaces of widths $B,B'$
    with $\max(B,B')\ge1$, of size $\le R$ and depth $\le e$, with
    $\mathsf{PTK}[D,R]\vdash_{\mathcal H}\mathrm{Can}(x)$ and the same for $y$; let
    $\mathsf{Add}(x,y)$ have depth $\le e$, $e\ge1$, $d_0+e\le D$ and $e+4\le D$. Then
    $\mathsf{PTK}[D,\ 2\lambda(c_0,R)(9R+10)+1]\vdash_{\mathcal H}
    \neg x^\pm,\neg y^\pm\Rightarrow\neg\mathsf{Add}(x,y)^\pm$. -/)]
theorem derives_addNonneg (x : Interface V B) (y : Interface V B') (hB : 1 ≤ max B B')
    {R e D : ℕ} (hx : x.size ≤ R) (hy : y.size ≤ R) (hex : x.depth ≤ e) (hey : y.depth ≤ e)
    (hu : (A.toArithTemplates.addPad x y).depth ≤ e) (he : 1 ≤ e) (hD : A.d₀ + e ≤ D)
    (heD : e + 4 ≤ D) (hcx : PTK.Derives hyps D R x.canSeq)
    (hcy : PTK.Derives hyps D R y.canSeq) :
    PTK.Derives hyps D (2 * (lawSize A.c₀ R * (9 * R + 10)) + 1)
      ([Formula.neg x.sign, Formula.neg y.sign] ⟹
        [Formula.neg (A.toArithTemplates.addPad x y).sign]) := by
  have hwx := x.width_lt_size
  have hwy := y.width_lt_size
  have hW : max B B' ≤ R := by omega
  obtain ⟨hpas, hpad, hpac⟩ := pad_facts x (le_max_left B B') hW hx hex he (by omega) hcx
  obtain ⟨hpbs, hpbd, hpbc⟩ := pad_facts y (le_max_right B B') hW hy hey he (by omega) hcy
  /-- The instance of the law O2 at the padded operands, from the hypothesis sequents
  $x^\pm\Rightarrow$ and $y^\pm\Rightarrow$. -/
  have key := (A.addNonnegLaw_derivable (max B B') hB).assign_chain_append
    [(ArithVar.input 0).nnSeq, (ArithVar.input 1).nnSeq] rfl
    ![x.pad (le_max_left B B'), y.pad (le_max_right B B')] (t := ![3 * R + 1, 3 * R + 1])
    (Fin.forall_fin_two.2 ⟨hpas, hpbs⟩) (by omega) (Fin.forall_fin_two.2 ⟨hpad, hpbd⟩) hD
    (Fin.forall_fin_two.2 ⟨hpac, hpbc⟩)
  simp only [Law.subst, ArithTemplates.addNonnegLaw, ArithVar.input_subst_assign,
    Fin.sum_univ_two, List.map_cons, List.map_nil, Interface.nnSeq_subst,
    ArithTemplates.subst_addOf, Matrix.cons_val_zero, Matrix.cons_val_one, List.mem_singleton,
    forall_eq] at key
  have hlaw := lawSize_ge (c₀ := A.c₀) hW
  have hxs := size_sign_le x
  have hys := size_sign_le y
  have hxd := depth_sign_le x
  have hyd := depth_sign_le y
  have hΓd : depthList [Formula.neg x.sign, Formula.neg y.sign] ≤ D := by seq_arith
  have hctx : Sequent.depth ([Formula.neg x.sign, Formula.neg y.sign] ⟹ []) ≤ D := by
    seq_arith
  /-- The two hypothesis sequents with the context $\neg x^\pm,\neg y^\pm$. -/
  have hH : ∀ T ∈ hyps ∪ {H | H ∈ [(x.pad (le_max_left B B')).nnSeq,
        (y.pad (le_max_right B B')).nnSeq]},
      T ∈ hyps ∨ PTK.Derives hyps D (7 * R + 6)
        (T.addCtx [Formula.neg x.sign, Formula.neg y.sign] []) := by
    rintro T (hT | hT)
    · exact Or.inl hT
    · right
      have hT' : T ∈ [(x.pad (le_max_left B B')).nnSeq, (y.pad (le_max_right B B')).nnSeq] := hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT'
      rcases hT' with rfl | rfl
      · exact (derives_nn_ctx x.sign (by simp) hctx).mono_bounds le_rfl (by seq_arith)
      · exact (derives_nn_ctx y.sign (by simp) hctx).mono_bounds le_rfl (by seq_arith)
  /-- The deduction theorem. -/
  have step := PTK.Derives.addCtx (hyps := hyps) [Formula.neg x.sign, Formula.neg y.sign] []
    hH hΓd (by simp) (key.mono_bounds le_rfl hlaw)
  have hstep : lawSize A.c₀ R * (7 * R + 6 + 2 +
      (sizeList [Formula.neg x.sign, Formula.neg y.sign] + sizeList ([] : List (Formula V)))) ≤
      lawSize A.c₀ R * (9 * R + 10) := Nat.mul_le_mul_left _ (by seq_arith)
  have step' : PTK.Derives hyps D (lawSize A.c₀ R * (9 * R + 10))
      ((A.toArithTemplates.addPad x y).sign :: [Formula.neg x.sign, Formula.neg y.sign] ⟹ []) :=
    step.mono_bounds le_rfl hstep
  /-- Negation right. -/
  have hs := step'.size_le
  have hsd := depth_sign_le (A.toArithTemplates.addPad x y)
  refine step'.negR.mono_bounds (by omega) ?_
  seq_arith

@[blueprint "aux:cert-order-add-eq-zero"
  (statement := /-- \emph{O3 at two interfaces.} Let $x,y$ be interfaces of widths $B,B'$
    with $W=\max(B,B')\ge1$, and $\underline0$ the constant zero at a width $\le W$; let
    $x$, $y$, $\mathsf{Add}(x,y)$ and $\underline0$ have size $\le R$ and $x$, $y$,
    $\mathsf{Add}(x,y)$ depth $\le e$, with
    $\mathsf{PTK}[D,R]\vdash_{\mathcal H}\mathrm{Can}(x)$ and the same for $y$, $e\ge1$,
    $d_0+e\le D$ and $e+4\le D$. Then
    \[ \mathsf{PTK}[D,\ \varepsilon(c_0,R)]\vdash_{\mathcal H}\neg x^\pm,\ \neg y^\pm,\
       \mathrm{Eq}(\mathsf{Add}(x,y),\underline0)\Rightarrow\mathrm{Eq}(x,\underline0). \] -/)]
theorem derives_addEqZero (x : Interface V B) (y : Interface V B') (Bz : ℕ)
    (hB : 1 ≤ max B B') (hBz : Bz ≤ max B B') {R e D : ℕ} (hx : x.size ≤ R) (hy : y.size ≤ R)
    (hus : (A.toArithTemplates.addPad x y).size ≤ R)
    (hz : (Interface.const Bz 0 : Interface V Bz).size ≤ R) (hex : x.depth ≤ e)
    (hey : y.depth ≤ e) (hu : (A.toArithTemplates.addPad x y).depth ≤ e) (he : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) (heD : e + 4 ≤ D) (hcx : PTK.Derives hyps D R x.canSeq)
    (hcy : PTK.Derives hyps D R y.canSeq) :
    PTK.Derives hyps D (eqSize A.c₀ R)
      ([Formula.neg x.sign, Formula.neg y.sign,
          eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] ⟹
        [eqFormula x (Interface.const Bz 0 : Interface V Bz)]) := by
  have hwx := x.width_lt_size
  have hwy := y.width_lt_size
  have hW : max B B' ≤ R := by omega
  obtain ⟨hpas, hpad, hpac⟩ := pad_facts x (le_max_left B B') hW hx hex he (by omega) hcx
  obtain ⟨hpbs, hpbd, hpbc⟩ := pad_facts y (le_max_right B B') hW hy hey he (by omega) hcy
  /-- The instance of the law O3 at the padded operands, from the hypothesis sequents
  $x^\pm\Rightarrow$, $y^\pm\Rightarrow$ and those of $\mathsf{Add}(x,y)\doteq\underline0$. -/
  have key := (A.addEqZeroLaw_derivable (max B B') hB).assign_chain_append
    ([(ArithVar.input 0).nnSeq, (ArithVar.input 1).nnSeq] ++
      (A.toArithTemplates.addOf (ArithVar.input 0) (ArithVar.input 1) ≐
        Interface.const (max B B' + 1) 0))
    (List.append_assoc _ _ _)
    ![x.pad (le_max_left B B'), y.pad (le_max_right B B')] (t := ![3 * R + 1, 3 * R + 1])
    (Fin.forall_fin_two.2 ⟨hpas, hpbs⟩) (by omega) (Fin.forall_fin_two.2 ⟨hpad, hpbd⟩) hD
    (Fin.forall_fin_two.2 ⟨hpac, hpbc⟩)
  simp only [Law.subst, ArithTemplates.addEqZeroLaw, ArithVar.input_subst_assign,
    Fin.sum_univ_two, List.map_append, List.map_cons, List.map_nil, Interface.nnSeq_subst,
    Interface.eqSeqs_subst, ArithTemplates.subst_addOf, Interface.subst_const,
    Matrix.cons_val_zero, Matrix.cons_val_one] at key
  have hlaw := lawSize_ge (c₀ := A.c₀) hW
  /-- Sizes and depths of the context. -/
  have hzd := EncSize.depth_const_le (V := V) Bz 0
  have hEu : (eqFormula (A.toArithTemplates.addPad x y)
      (Interface.const Bz 0 : Interface V Bz)).size ≤ 3 * (2 * R + 1) ^ 2 :=
    (size_eqFormula_le _ _).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
  have hEud : (eqFormula (A.toArithTemplates.addPad x y)
      (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hExd : (eqFormula x (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hxs := size_sign_le x
  have hys := size_sign_le y
  have hxd := depth_sign_le x
  have hyd := depth_sign_le y
  have hΓs : sizeList [Formula.neg x.sign, Formula.neg y.sign,
      eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] +
      sizeList ([] : List (Formula V)) ≤ ctxSize R := by
    unfold ctxSize
    seq_arith
  have hΓd : depthList [Formula.neg x.sign, Formula.neg y.sign,
      eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] ≤ D := by
    seq_arith
  have hctx : Sequent.depth ([Formula.neg x.sign, Formula.neg y.sign,
      eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)] ⟹
      []) ≤ D := by
    seq_arith
  have h61 : 61 * ((A.toArithTemplates.addPad x y).size +
      (Interface.const Bz 0 : Interface V Bz).size + 1) ^ 2 ≤ 61 * (2 * R + 1) ^ 2 :=
    Nat.mul_le_mul_left 61 (Nat.pow_le_pow_left (by omega) 2)
  /-- The hypothesis sequents with the context. -/
  have hH : ∀ T ∈ hyps ∪ {H | H ∈ [(x.pad (le_max_left B B')).nnSeq,
        (y.pad (le_max_right B B')).nnSeq] ++
        (A.toArithTemplates.addOf (x.pad (le_max_left B B')) (y.pad (le_max_right B B')) ≐
          Interface.const (max B B' + 1) 0)},
      T ∈ hyps ∨ PTK.Derives hyps D (hypSize R)
        (T.addCtx [Formula.neg x.sign, Formula.neg y.sign,
          eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)]
          []) := by
    rintro T (hT | hT)
    · exact Or.inl hT
    · right
      rcases List.mem_append.1 hT with hT | hT
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl
        · exact (derives_nn_ctx x.sign (by simp) hctx).mono_bounds le_rfl (by
            unfold hypSize
            omega)
        · exact (derives_nn_ctx y.sign (by simp) hctx).mono_bounds le_rfl (by
            unfold hypSize
            omega)
      · exact (eqSeqs_ctx_of_eqFormula (A.toArithTemplates.addPad x y)
          (Interface.const Bz 0 : Interface V Bz)
          (A.toArithTemplates.addOf (x.pad (le_max_left B B')) (y.pad (le_max_right B B')))
          (Interface.const (max B B' + 1) 0) rfl
          ((sign_const_zero _).trans (sign_const_zero _).symm) (fun _ => rfl)
          (fun i => (magAt_const_zero _ i).trans (magAt_const_zero _ i).symm) (by simp) hctx
          T hT).mono_bounds le_rfl (by
            unfold hypSize
            omega)
  /-- The deduction theorem: every sequent of $\mathrm{pad}(x)\doteq\underline0$ with the
  context. -/
  have step : ∀ S ∈ (x.pad (le_max_left B B') ≐ Interface.const (max B B') 0),
      PTK.Derives hyps D (lawSize A.c₀ R * (hypSize R + 2 + ctxSize R))
        (S.addCtx [Formula.neg x.sign, Formula.neg y.sign,
          eqFormula (A.toArithTemplates.addPad x y) (Interface.const Bz 0 : Interface V Bz)]
          []) := fun S hS =>
    (PTK.Derives.addCtx _ _ hH hΓd (by simp) ((key S hS).mono_bounds le_rfl hlaw)).mono_bounds
      le_rfl (Nat.mul_le_mul_left _ (by omega))
  /-- Introduction of the equality formula $\mathrm{Eq}(x,\underline0)$. -/
  have fin := eqFormula_of_eqSeqs_ctx x (Interface.const Bz 0 : Interface V Bz)
    (x.pad (le_max_left B B')) (Interface.const (max B B') 0) rfl
    ((sign_const_zero _).trans (sign_const_zero _).symm) (magAt_pad x _)
    (fun i => (magAt_const_zero _ i).trans (magAt_const_zero _ i).symm) (by omega) _ _ step
  refine fin.mono_bounds (max_le le_rfl hExd) ?_
  unfold eqSize
  exact Nat.mul_le_mul (by omega) (by omega)

@[blueprint "aux:cert-order-mul-eq-zero"
  (statement := /-- \emph{O4 at two interfaces.} Under the hypotheses of the lemma on O3,
    with $\mathsf{Mul}(x,y)$ in place of $\mathsf{Add}(x,y)$:
    \[ \mathsf{PTK}[D,\ 2\varepsilon(c_0,R)]\vdash_{\mathcal H}
       \mathrm{Eq}(\mathsf{Mul}(x,y),\underline0)\Rightarrow
       \mathrm{Eq}(x,\underline0),\ \mathrm{Eq}(y,\underline0). \]
    (The law is $x\ne0,\ \mathsf{Mul}(x,y)\doteq\underline0\vdash y\doteq\underline0$; its
    hypothesis $\Rightarrow x_0,\dots,x_{W-1}$ with the succedent context
    $\mathrm{Eq}(x,\underline0)$ is ``$x\ne0$ or $x=0$''.) -/)]
theorem derives_mulEqZero (x : Interface V B) (y : Interface V B') (Bz : ℕ)
    (hB : 1 ≤ max B B') (hBz : Bz ≤ max B B') {R e D : ℕ} (hx : x.size ≤ R) (hy : y.size ≤ R)
    (hus : (A.toArithTemplates.mulPad x y).size ≤ R)
    (hz : (Interface.const Bz 0 : Interface V Bz).size ≤ R) (hex : x.depth ≤ e)
    (hey : y.depth ≤ e) (hu : (A.toArithTemplates.mulPad x y).depth ≤ e) (he : 1 ≤ e)
    (hD : A.d₀ + e ≤ D) (heD : e + 4 ≤ D) (hcx : PTK.Derives hyps D R x.canSeq)
    (hcy : PTK.Derives hyps D R y.canSeq) :
    PTK.Derives hyps D (2 * eqSize A.c₀ R)
      ([eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)] ⟹
        [eqFormula x (Interface.const Bz 0 : Interface V Bz),
          eqFormula y (Interface.const Bz 0 : Interface V Bz)]) := by
  have hwx := x.width_lt_size
  have hwy := y.width_lt_size
  have hW : max B B' ≤ R := by omega
  obtain ⟨hpas, hpad, hpac⟩ := pad_facts x (le_max_left B B') hW hx hex he (by omega) hcx
  obtain ⟨hpbs, hpbd, hpbc⟩ := pad_facts y (le_max_right B B') hW hy hey he (by omega) hcy
  /-- The instance of the law O4 at the padded operands, from the hypothesis sequents
  $\Rightarrow x_0,\dots,x_{W-1}$ and those of $\mathsf{Mul}(x,y)\doteq\underline0$. -/
  have key := (A.mulEqZeroLaw_derivable (max B B') hB).assign_chain_append
    ([(ArithVar.input 0).nzSeq] ++
      (A.toArithTemplates.mulOf (ArithVar.input 0) (ArithVar.input 1) ≐
        Interface.const (2 * max B B') 0))
    (List.append_assoc _ _ _)
    ![x.pad (le_max_left B B'), y.pad (le_max_right B B')] (t := ![3 * R + 1, 3 * R + 1])
    (Fin.forall_fin_two.2 ⟨hpas, hpbs⟩) (by omega) (Fin.forall_fin_two.2 ⟨hpad, hpbd⟩) hD
    (Fin.forall_fin_two.2 ⟨hpac, hpbc⟩)
  simp only [Law.subst, ArithTemplates.mulEqZeroLaw, ArithVar.input_subst_assign,
    Fin.sum_univ_two, List.map_append, List.map_cons, List.map_nil, Interface.nzSeq_subst,
    Interface.eqSeqs_subst, ArithTemplates.subst_mulOf, Interface.subst_const,
    Matrix.cons_val_zero, Matrix.cons_val_one] at key
  have hlaw := lawSize_ge (c₀ := A.c₀) hW
  /-- Sizes and depths of the context. -/
  have hzd := EncSize.depth_const_le (V := V) Bz 0
  have hEu : (eqFormula (A.toArithTemplates.mulPad x y)
      (Interface.const Bz 0 : Interface V Bz)).size ≤ 3 * (2 * R + 1) ^ 2 :=
    (size_eqFormula_le _ _).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
  have hEx : (eqFormula x (Interface.const Bz 0 : Interface V Bz)).size ≤
      3 * (2 * R + 1) ^ 2 :=
    (size_eqFormula_le _ _).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
  have hEud : (eqFormula (A.toArithTemplates.mulPad x y)
      (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hExd : (eqFormula x (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hEyd : (eqFormula y (Interface.const Bz 0 : Interface V Bz)).depth ≤ D :=
    (depth_eqFormula_le _ _).trans (by omega)
  have hΓs : sizeList [eqFormula (A.toArithTemplates.mulPad x y)
        (Interface.const Bz 0 : Interface V Bz)] +
      sizeList [eqFormula x (Interface.const Bz 0 : Interface V Bz)] ≤ ctxSize R := by
    unfold ctxSize
    seq_arith
  have hΓd : depthList [eqFormula (A.toArithTemplates.mulPad x y)
      (Interface.const Bz 0 : Interface V Bz)] ≤ D := by
    seq_arith
  have hΔd : depthList [eqFormula x (Interface.const Bz 0 : Interface V Bz)] ≤ D := by
    seq_arith
  have hctx : Sequent.depth ([eqFormula (A.toArithTemplates.mulPad x y)
      (Interface.const Bz 0 : Interface V Bz)] ⟹
      [eqFormula x (Interface.const Bz 0 : Interface V Bz)]) ≤ D := by
    seq_arith
  have h61 : 61 * ((A.toArithTemplates.mulPad x y).size +
      (Interface.const Bz 0 : Interface V Bz).size + 1) ^ 2 ≤ 61 * (2 * R + 1) ^ 2 :=
    Nat.mul_le_mul_left 61 (Nat.pow_le_pow_left (by omega) 2)
  have hms := sizeList_mags_le (x.pad (le_max_left B B'))
  have hmd := depthList_mags_le (x.pad (le_max_left B B'))
  /-- ``$x\ne0$ or $x=0$''. -/
  have hnz : PTK.Derives hyps D (2 * R * (44 * R + 31))
      ([] ⟹ eqFormula x (Interface.const Bz 0 : Interface V Bz) ::
        (x.pad (le_max_left B B')).mags) :=
    (eqFormula_zero_or_mags x Bz (mags_subset_pad x _) (L := 2 * R) hx hz (by omega) hcx
      (by omega) hExd).mono_bounds le_rfl (Nat.mul_le_mul_left _ (by omega))
  /-- The hypothesis sequents with the context. -/
  have hH : ∀ T ∈ hyps ∪ {H | H ∈ [(x.pad (le_max_left B B')).nzSeq] ++
        (A.toArithTemplates.mulOf (x.pad (le_max_left B B')) (y.pad (le_max_right B B')) ≐
          Interface.const (2 * max B B') 0)},
      T ∈ hyps ∨ PTK.Derives hyps D (hypSize R)
        (T.addCtx
          [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)]
          [eqFormula x (Interface.const Bz 0 : Interface V Bz)]) := by
    rintro T (hT | hT)
    · exact Or.inl hT
    · right
      rcases List.mem_append.1 hT with hT | hT
      · rw [List.mem_singleton] at hT
        subst hT
        refine (hnz.weaken_le
          (Γ' := [eqFormula (A.toArithTemplates.mulPad x y)
            (Interface.const Bz 0 : Interface V Bz)])
          (Δ' := (x.pad (le_max_left B B')).mags ++
            [eqFormula x (Interface.const Bz 0 : Interface V Bz)])
          (L := ctxSize R + 2 * R + 1) (List.nil_subset _)
          (List.cons_subset.2 ⟨by simp, List.subset_append_left _ _⟩) ?_ ?_).mono_bounds
          le_rfl ?_
        · seq_arith
        · seq_arith
        · unfold hypSize
          omega
      · exact (eqSeqs_ctx_of_eqFormula (A.toArithTemplates.mulPad x y)
          (Interface.const Bz 0 : Interface V Bz)
          (A.toArithTemplates.mulOf (x.pad (le_max_left B B')) (y.pad (le_max_right B B')))
          (Interface.const (2 * max B B') 0) rfl
          ((sign_const_zero _).trans (sign_const_zero _).symm) (fun _ => rfl)
          (fun i => (magAt_const_zero _ i).trans (magAt_const_zero _ i).symm) (by simp) hctx
          T hT).mono_bounds le_rfl (by
            unfold hypSize
            omega)
  /-- The deduction theorem: every sequent of $\mathrm{pad}(y)\doteq\underline0$ with the
  context. -/
  have step : ∀ S ∈ (y.pad (le_max_right B B') ≐ Interface.const (max B B') 0),
      PTK.Derives hyps D (lawSize A.c₀ R * (hypSize R + 2 + ctxSize R))
        (S.addCtx
          [eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)]
          [eqFormula x (Interface.const Bz 0 : Interface V Bz)]) := fun S hS =>
    (PTK.Derives.addCtx _ _ hH hΓd hΔd ((key S hS).mono_bounds le_rfl hlaw)).mono_bounds
      le_rfl (Nat.mul_le_mul_left _ (by omega))
  /-- Introduction of the equality formula $\mathrm{Eq}(y,\underline0)$, then exchange. -/
  have fin := eqFormula_of_eqSeqs_ctx y (Interface.const Bz 0 : Interface V Bz)
    (y.pad (le_max_right B B')) (Interface.const (max B B') 0) rfl
    ((sign_const_zero _).trans (sign_const_zero _).symm) (magAt_pad y _)
    (fun i => (magAt_const_zero _ i).trans (magAt_const_zero _ i).symm) (by omega) _ _ step
  have fin' : PTK.Derives hyps D (eqSize A.c₀ R)
      ([eqFormula (A.toArithTemplates.mulPad x y) (Interface.const Bz 0 : Interface V Bz)] ⟹
        [eqFormula y (Interface.const Bz 0 : Interface V Bz),
          eqFormula x (Interface.const Bz 0 : Interface V Bz)]) := by
    refine fin.mono_bounds (max_le le_rfl hEyd) ?_
    unfold eqSize
    exact Nat.mul_le_mul (by omega) (by omega)
  have hs := fin'.size_le
  have hdp := fin'.depth_le
  refine (fin'.weaken_le (L := eqSize A.c₀ R) (List.Subset.refl _)
    (List.cons_subset.2 ⟨by simp, List.cons_subset.2 ⟨by simp, List.nil_subset _⟩⟩) ?_
    ?_).mono_bounds le_rfl (by omega)
  · seq_arith
  · seq_arith

/-! ### Operation depths and costs of the four axioms -/

@[blueprint "aux:cert-order-opdepth-sq"
  (statement := /-- If the judgement $\Rightarrow0\le a\cdot a$ has operation depth $\le c$,
    then $a$ and $a\cdot a$ have operation depth $\le c$. -/)]
lemma opDepth_of_sqNonneg {a : Expr V} {c : ℕ} (h : (Axiom.sqNonneg a).judgement.depth ≤ c) :
    a.opDepth ≤ c ∧ (Expr.mul a a).opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
    Expr.opDepth] at h ⊢
  omega

@[blueprint "aux:cert-order-opdepth-add-nonneg"
  (statement := /-- If the judgement $0\le a,\ 0\le b\Rightarrow0\le a+b$ has operation
    depth $\le c$, then $a$, $b$ and $a+b$ have operation depth $\le c$. -/)]
lemma opDepth_of_addNonneg {a b : Expr V} {c : ℕ}
    (h : (Axiom.addNonneg a b).judgement.depth ≤ c) :
    a.opDepth ≤ c ∧ b.opDepth ≤ c ∧ (Expr.add a b).opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
    Expr.opDepth] at h ⊢
  omega

@[blueprint "aux:cert-order-opdepth-add-eq-zero"
  (statement := /-- If the judgement $0\le a,\ 0\le b,\ a+b=\underline0\Rightarrow
    a=\underline0$ has operation depth $\le c$, then $a$, $b$, $a+b$ and $\underline0$ have
    operation depth $\le c$. -/)]
lemma opDepth_of_addEqZero {a b : Expr V} {c : ℕ}
    (h : (Axiom.addEqZero a b).judgement.depth ≤ c) :
    a.opDepth ≤ c ∧ b.opDepth ≤ c ∧ (Expr.add a b).opDepth ≤ c ∧
      (Expr.const 0 : Expr V).opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
    Expr.opDepth] at h ⊢
  omega

@[blueprint "aux:cert-order-opdepth-mul-eq-zero"
  (statement := /-- If the judgement $a\cdot b=\underline0\Rightarrow a=\underline0,\
    b=\underline0$ has operation depth $\le c$, then $a$, $b$, $a\cdot b$ and $\underline0$
    have operation depth $\le c$. -/)]
lemma opDepth_of_mulEqZero {a b : Expr V} {c : ℕ}
    (h : (Axiom.mulEqZero a b).judgement.depth ≤ c) :
    a.opDepth ≤ c ∧ b.opDepth ≤ c ∧ (Expr.mul a b).opDepth ≤ c ∧
      (Expr.const 0 : Expr V).opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
    Expr.opDepth] at h ⊢
  omega

@[blueprint "aux:cert-order-cost-sq"
  (statement := /-- $|a|$ and $|a\cdot a|$ are at most the cost of the axiom
    $\Rightarrow0\le a\cdot a$. -/)]
lemma size_le_cost_sqNonneg (a : Expr V) :
    a.size ≤ (Axiom.sqNonneg a).cost ∧ (Expr.mul a a).size ≤ (Axiom.sqNonneg a).cost := by
  have h : (Axiom.sqNonneg a).cost = (Axiom.sqNonneg a).judgement.weight := rfl
  rw [h]
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size, Expr.size]
  omega

@[blueprint "aux:cert-order-cost-add-nonneg"
  (statement := /-- $|a|$, $|b|$ and $|a+b|$ are at most the cost of the axiom
    $0\le a,\ 0\le b\Rightarrow0\le a+b$. -/)]
lemma size_le_cost_addNonneg (a b : Expr V) :
    a.size ≤ (Axiom.addNonneg a b).cost ∧ b.size ≤ (Axiom.addNonneg a b).cost ∧
      (Expr.add a b).size ≤ (Axiom.addNonneg a b).cost := by
  have h : (Axiom.addNonneg a b).cost = (Axiom.addNonneg a b).judgement.weight := rfl
  rw [h]
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size, Expr.size]
  omega

@[blueprint "aux:cert-order-cost-add-eq-zero"
  (statement := /-- $|a|$, $|b|$, $|a+b|$ and $|\underline0|$ are at most the cost of the
    axiom $0\le a,\ 0\le b,\ a+b=\underline0\Rightarrow a=\underline0$. -/)]
lemma size_le_cost_addEqZero (a b : Expr V) :
    a.size ≤ (Axiom.addEqZero a b).cost ∧ b.size ≤ (Axiom.addEqZero a b).cost ∧
      (Expr.add a b).size ≤ (Axiom.addEqZero a b).cost ∧
      (Expr.const 0 : Expr V).size ≤ (Axiom.addEqZero a b).cost := by
  have h : (Axiom.addEqZero a b).cost = (Axiom.addEqZero a b).judgement.weight := rfl
  rw [h]
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size, Expr.size]
  omega

@[blueprint "aux:cert-order-cost-mul-eq-zero"
  (statement := /-- $|a|$, $|b|$, $|a\cdot b|$ and $|\underline0|$ are at most the cost of
    the axiom $a\cdot b=\underline0\Rightarrow a=\underline0,\ b=\underline0$. -/)]
lemma size_le_cost_mulEqZero (a b : Expr V) :
    a.size ≤ (Axiom.mulEqZero a b).cost ∧ b.size ≤ (Axiom.mulEqZero a b).cost ∧
      (Expr.mul a b).size ≤ (Axiom.mulEqZero a b).cost ∧
      (Expr.const 0 : Expr V).size ≤ (Axiom.mulEqZero a b).cost := by
  have h : (Axiom.mulEqZero a b).cost = (Axiom.mulEqZero a b).judgement.weight := rfl
  rw [h]
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size, Expr.size]
  omega

/-! ### The encodings: one constant for the size, the depth and canonicality -/

@[blueprint "aux:cert-order-enc-bounds"
  (statement := /-- \emph{The three facts about an encoding, with one constant.} For every
    arithmetic package and every $c$ there is $Q$ such that for every expression $e$ of
    operation depth $\le c$ and every $n\ge|e|$: the encoding $[\![e]\!]$ has size
    $\le Q\,n^Q$ and depth $\le3+c\,(d_0+2)$, and
    $\mathsf{PTK}[D(d_0,c),\ Q\,n^Q]\vdash\mathrm{Can}([\![e]\!])$. -/)]
theorem exists_enc_bounds (c : ℕ) : ∃ Q : ℕ, ∀ (V : Type u) (e : Expr V) (n : ℕ),
    e.opDepth ≤ c → e.size ≤ n →
      (enc A.toArithTemplates e).2.size ≤ Q * n ^ Q ∧
      (enc A.toArithTemplates e).2.depth ≤ 3 + c * (A.d₀ + 2) ∧
      PTK.Derives (∅ : Set (Sequent V)) (compileDepth A.d₀ c) (Q * n ^ Q)
        (enc A.toArithTemplates e).2.canSeq := by
  obtain ⟨K₀, hK₀⟩ := size_enc_le A c
  obtain ⟨K₁, hK₁⟩ := derives_canSeq_enc A c
  refine ⟨max K₀ K₁, fun V e n he hn => ?_⟩
  have hn1 : 1 ≤ n := (Expr.size_pos e).trans_le hn
  exact ⟨(hK₀ V e he).trans (Can.poly_mono (le_max_left _ _) hn hn1),
    (depth_enc_le A e).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) 3),
    (hK₁ V e he).mono_bounds le_rfl (Can.poly_mono (le_max_right _ _) hn hn1)⟩

@[blueprint "aux:cert-order-depth-arith"
  (statement := /-- With $e=3+c\,(d_0+2)$: $d_0+e\le D(d_0,c)$ and $e+4\le D(d_0,c)$. -/)]
lemma depth_arith (d₀ c : ℕ) :
    d₀ + (3 + c * (d₀ + 2)) ≤ compileDepth d₀ c ∧
      3 + c * (d₀ + 2) + 4 ≤ compileDepth d₀ c := by
  rw [compileDepth, Nat.add_mul]
  omega

@[blueprint "aux:cert-order-enc-zero-width"
  (statement := /-- The encoding of the constant $\underline0$ has width $1$. -/)]
lemma enc_zero_fst (T : ArithTemplates) : (enc T (Expr.const 0 : Expr V)).1 = 1 := by
  simp [enc]

end Order

variable {V : Type u}

variable (A : ArithPackage)

/-- The order and integrality axioms compile. -/
@[blueprint "lem:cert-compile-order"
  (statement := /-- \emph{(O) compiles.} For every arithmetic package and every $c$ there is
    $K$ such that $0\le a\cdot a$; $0\le a,\ 0\le b\Rightarrow0\le a+b$;
    $0\le a,\ 0\le b,\ a+b=\underline0\Rightarrow a=\underline0$; and
    $a\cdot b=\underline0\Rightarrow a=\underline0,\ b=\underline0$ compile with constant
    $K$. -/)]
theorem compile_order (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (a b : Expr V),
    AxiomCompiles A c K (.sqNonneg a) ∧ AxiomCompiles A c K (.addNonneg a b) ∧
      AxiomCompiles A c K (.addEqZero a b) ∧ AxiomCompiles A c K (.mulEqZero a b) := by
  /-- Step 0 (constants). $Q$ is a common constant for the sizes of the encodings and of the
  derivations of their canonicality sequents; with $R=Q\,\mathrm{cost}^Q$ all four
  derivations have size at most $\beta(c_0,R)\le K_2R^{K_2}$, and
  $K=K_2Q^{K_2}+QK_2$. The depth is $D(d_0,c)$: the operands have depth
  $\le e=3+c\,(d_0+2)$, a law adds $d_0$ and an equality formula $4$. -/
  obtain ⟨Q, hQ⟩ := Order.exists_enc_bounds A c
  obtain ⟨K₂, hK₂⟩ := Order.polyBdd_bound A.c₀
  obtain ⟨hd1, hd2⟩ := Order.depth_arith A.d₀ c
  refine ⟨K₂ * Q ^ K₂ + Q * K₂, fun V a b => ⟨?_, ?_, ?_, ?_⟩⟩
  · /-- Step 1 ($0\le a\cdot a$). The law O1 at the encoding of $a$, then negation
    right. -/
    intro hc
    obtain ⟨ha, hm⟩ := Order.opDepth_of_sqNonneg hc
    obtain ⟨hsa, hsm⟩ := Order.size_le_cost_sqNonneg a
    have hn : 1 ≤ (Axiom.sqNonneg a).cost := (Expr.size_pos a).trans_le hsa
    obtain ⟨ea, da, ca⟩ := hQ V a _ ha hsa
    obtain ⟨-, dm, -⟩ := hQ V (.mul a a) _ hm hsm
    have hw := (enc A.toArithTemplates a).2.width_lt_size
    have key := Order.derives_sqNonneg A (enc A.toArithTemplates a).2
      (one_le_enc_fst _ a) ea da dm (by omega) hd1 hd2 ca
    exact key.mono_bounds le_rfl (Order.le_of_polyBdd hn
      ((Order.le_bound A.c₀ _).1.trans (hK₂ _ (by omega))))
  · /-- Step 2 ($0\le a,\ 0\le b\Rightarrow0\le a+b$). The law O2 at the padded encodings;
    its hypothesis sequents $[\![a]\!]^\pm\Rightarrow$, $[\![b]\!]^\pm\Rightarrow$ become
    the antecedent formulas $\neg[\![a]\!]^\pm$, $\neg[\![b]\!]^\pm$ by the deduction
    theorem. -/
    intro hc
    obtain ⟨ha, hb, hm⟩ := Order.opDepth_of_addNonneg hc
    obtain ⟨hsa, hsb, hsm⟩ := Order.size_le_cost_addNonneg a b
    have hn : 1 ≤ (Axiom.addNonneg a b).cost := (Expr.size_pos a).trans_le hsa
    obtain ⟨ea, da, ca⟩ := hQ V a _ ha hsa
    obtain ⟨eb, db, cb⟩ := hQ V b _ hb hsb
    obtain ⟨-, dm, -⟩ := hQ V (.add a b) _ hm hsm
    have hw := (enc A.toArithTemplates a).2.width_lt_size
    have key := Order.derives_addNonneg A (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (le_max_of_le_left (one_le_enc_fst _ a)) ea eb da db dm
      (by omega) hd1 hd2 ca cb
    exact key.mono_bounds le_rfl (Order.le_of_polyBdd hn
      ((Order.le_bound A.c₀ _).2.1.trans (hK₂ _ (by omega))))
  · /-- Step 3 ($0\le a,\ 0\le b,\ a+b=\underline0\Rightarrow a=\underline0$). The law O3
    at the padded encodings; the sequents of its hypothesis
    $\mathsf{Add}\doteq\underline0$ follow from the antecedent formula
    $\mathrm{Eq}([\![a+b]\!],\underline0)$, and its conclusion
    $\mathrm{pad}[\![a]\!]\doteq\underline0$ gives the formula
    $\mathrm{Eq}([\![a]\!],\underline0)$ (the constant $\underline0$ has width $1$ in the
    judgement and the width of the law in the law: all its bits are $\bot$). -/
    intro hc
    obtain ⟨ha, hb, hm, h0⟩ := Order.opDepth_of_addEqZero hc
    obtain ⟨hsa, hsb, hsm, hs0⟩ := Order.size_le_cost_addEqZero a b
    have hn : 1 ≤ (Axiom.addEqZero a b).cost := (Expr.size_pos a).trans_le hsa
    obtain ⟨ea, da, ca⟩ := hQ V a _ ha hsa
    obtain ⟨eb, db, cb⟩ := hQ V b _ hb hsb
    obtain ⟨em, dm, -⟩ := hQ V (.add a b) _ hm hsm
    obtain ⟨e0, -, -⟩ := hQ V (.const 0) _ h0 hs0
    have hw := (enc A.toArithTemplates a).2.width_lt_size
    have h1a := one_le_enc_fst A.toArithTemplates a
    have key := Order.derives_addEqZero A (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (enc A.toArithTemplates (Expr.const 0 : Expr V)).1
      (le_max_of_le_left h1a)
      (by
        rw [Order.enc_zero_fst]
        exact le_max_of_le_left h1a)
      ea eb em e0 da db dm (by omega) hd1 hd2 ca cb
    exact key.mono_bounds le_rfl (Order.le_of_polyBdd hn
      ((Order.le_bound A.c₀ _).2.2.1.trans (hK₂ _ (by omega))))
  · /-- Step 4 ($a\cdot b=\underline0\Rightarrow a=\underline0,\ b=\underline0$). The law
    O4 at the padded encodings, with the context
    $\mathrm{Eq}([\![a\cdot b]\!],\underline0)\Rightarrow\mathrm{Eq}([\![a]\!],\underline0)$:
    its hypothesis ``$[\![a]\!]\ne0$'' with this context is ``$[\![a]\!]\ne0$ or
    $[\![a]\!]=0$'', which follows from $\mathrm{Can}([\![a]\!])$; its conclusion gives
    $\mathrm{Eq}([\![b]\!],\underline0)$. -/
    intro hc
    obtain ⟨ha, hb, hm, h0⟩ := Order.opDepth_of_mulEqZero hc
    obtain ⟨hsa, hsb, hsm, hs0⟩ := Order.size_le_cost_mulEqZero a b
    have hn : 1 ≤ (Axiom.mulEqZero a b).cost := (Expr.size_pos a).trans_le hsa
    obtain ⟨ea, da, ca⟩ := hQ V a _ ha hsa
    obtain ⟨eb, db, cb⟩ := hQ V b _ hb hsb
    obtain ⟨em, dm, -⟩ := hQ V (.mul a b) _ hm hsm
    obtain ⟨e0, -, -⟩ := hQ V (.const 0) _ h0 hs0
    have hw := (enc A.toArithTemplates a).2.width_lt_size
    have h1a := one_le_enc_fst A.toArithTemplates a
    have key := Order.derives_mulEqZero A (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (enc A.toArithTemplates (Expr.const 0 : Expr V)).1
      (le_max_of_le_left h1a)
      (by
        rw [Order.enc_zero_fst]
        exact le_max_of_le_left h1a)
      ea eb em e0 da db dm (by omega) hd1 hd2 ca cb
    exact key.mono_bounds le_rfl (Order.le_of_polyBdd hn
      ((Order.le_bound A.c₀ _).2.2.2.trans (hK₂ _ (by omega))))

end Cert

end TC0SubExp
