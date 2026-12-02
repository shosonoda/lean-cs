import TC0SubExp.BlockProduct.Basis

/-!
# The common-layout zero test (`thm:common`, semantic part)

For a block-product representation `F` in a layout with `L` blocks and a prefix basis `B` of
length `L` (`B_L`, `Δ_L`, `M_L`):

* `PrefixBasis.den_mul_eval`: for every length `j` and every prefix basis of length `j`,
  `Δ_j • f(x) = ∑ h, c_{j,h}(x) • f(p_{j,h}, x_{≥j})` (the function is determined by its
  restrictions to the basis prefixes);
* `eval_eq_zero_iff`: `f ≡ 0 ↔ u^T B_L = 0`, where `(u^T B_L)_h = f(p_{L,h})`;
* `PrefixBasis.den_mul_eval_eq_dotProduct`: `Δ_L • f(x) = (u^T B_L) ⬝ (M_L v_L(x))`, the
  identity from which the certificate of `f ≡ 0` is read off;
* `eval_eq_iff`: two representations in the same layout are equal as functions iff the
  difference representation passes the zero test.

The main statement is `common_layout` (`thm:common-sem`).
-/

namespace TC0SubExp

open Finset Matrix

namespace BlockProduct

open Layout

variable {X : Type*} {L : ℕ} {blk : X → Fin L} {ι κ : Type*} [Fintype ι]

namespace PrefixBasis

variable {F : BlockProduct blk ι} {j : ℕ}

@[blueprint "aux:bp-den-mul-eval"
  (statement := /-- \textbf{Expansion along a prefix basis.} For every prefix basis of
    length $j$ and every assignment $x$,
    $$\Delta_j\,f(x)=\sum_hc_{j,h}(x)\,f(p_{j,h},x_{\ge j}),\qquad c_j(x)=M_jv_j(x).$$
    (This is the identity that the proof of \texttt{thm:two} establishes for $g$.) -/)]
theorem den_mul_eval [DecidableEq ι] (B : F.PrefixBasis j) (x : X → Bool) :
    B.den * F.eval x = ∑ h, B.coord x h * F.eval (mix blk j (B.pre h) x) := by
  rw [F.eval_eq_covec_vec j, Finset.mul_sum]
  simp_rw [F.eval_mix]
  calc ∑ i, B.den * (F.covec j x i * F.vec j x i)
      = ∑ i, F.covec j x i * ∑ h, F.vec j (B.pre h) i * B.coord x h := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← B.den_mul_vec x i]
        ring
    _ = ∑ h, B.coord x h * ∑ i, F.covec j x i * F.vec j (B.pre h) i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => by ring

@[blueprint "aux:bp-den-mul-eval-last"
  (statement := /-- For a prefix basis of length $j\ge L$:
    $\Delta_j\,f(x)=\sum_hf(p_{j,h})\,c_{j,h}(x)$. -/)]
theorem den_mul_eval_last [DecidableEq ι] (hj : L ≤ j) (B : F.PrefixBasis j)
    (x : X → Bool) :
    B.den * F.eval x = ∑ h, F.eval (B.pre h) * B.coord x h := by
  rw [B.den_mul_eval]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mix_of_le blk hj]
  ring

@[blueprint "aux:bp-vecmul-mat"
  (statement := /-- The row vector $u^TB_L$ consists of the values of $f$ at the basis
    prefixes: $(u^TB_L)_h=f(p_{L,h})$. -/)]
theorem vecMul_mat (B : F.PrefixBasis L) (h : Fin B.rank) :
    (F.coeff ᵥ* B.mat) h = F.eval (B.pre h) := rfl

@[blueprint "aux:bp-den-mul-eval-dot"
  (statement := /-- \textbf{The certificate identity.} For a prefix basis of length $L$ and
    every assignment $x$: $\Delta_L\,f(x)=(u^TB_L)\cdot(M_Lv_L(x))$. If $u^TB_L=0$ this proves
    $\Delta_Lf(x)=0$, and $f(x)=0$ after cancelling $\Delta_L\ne0$. -/)]
theorem den_mul_eval_eq_dotProduct [DecidableEq ι] (B : F.PrefixBasis L) (x : X → Bool) :
    B.den * F.eval x = (F.coeff ᵥ* B.mat) ⬝ᵥ (B.inv *ᵥ F.vec L x) := by
  rw [B.den_mul_eval_last le_rfl]
  rfl

end PrefixBasis

@[blueprint "aux:bp-eval-eq-zero-iff-pre"
  (statement := /-- For a prefix basis of length $j\ge L$: $f\equiv0$ iff $f(p_{j,h})=0$ for
    all basis prefixes. -/)]
theorem eval_eq_zero_iff_pre (F : BlockProduct blk ι) {j : ℕ} (hj : L ≤ j)
    (B : F.PrefixBasis j) :
    (∀ x, F.eval x = 0) ↔ ∀ h, F.eval (B.pre h) = 0 := by
  classical
  constructor
  · exact fun h0 h => h0 _
  · intro h0 x
    have h1 := B.den_mul_eval_last hj x
    rw [Finset.sum_eq_zero fun h _ => by rw [h0 h, zero_mul]] at h1
    exact (mul_eq_zero.mp h1).resolve_left B.den_ne_zero

@[blueprint "aux:bp-eval-eq-zero-iff"
  (statement := /-- \textbf{Zero test.} For a prefix basis of length $L$: $f\equiv0$ iff
    $u^TB_L=0$. -/)]
theorem eval_eq_zero_iff (F : BlockProduct blk ι) (B : F.PrefixBasis L) :
    (∀ x, F.eval x = 0) ↔ F.coeff ᵥ* B.mat = 0 := by
  rw [F.eval_eq_zero_iff_pre le_rfl B]
  constructor
  · intro h0
    funext h
    exact h0 h
  · intro h0 h
    exact congrFun h0 h

@[blueprint "aux:bp-eval-eq-zero-iff-mix"
  (statement := /-- For a prefix basis of any length $j$: $f\equiv0$ iff all the restrictions
    $x\mapsto f(p_{j,h},x_{\ge j})$ to the basis prefixes vanish identically. -/)]
theorem eval_eq_zero_iff_mix (F : BlockProduct blk ι) {j : ℕ} (B : F.PrefixBasis j) :
    (∀ x, F.eval x = 0) ↔ ∀ h x, F.eval (mix blk j (B.pre h) x) = 0 := by
  classical
  constructor
  · exact fun h0 h x => h0 _
  · intro h0 x
    have h1 := B.den_mul_eval x
    rw [Finset.sum_eq_zero fun h _ => by rw [h0 h x, mul_zero]] at h1
    exact (mul_eq_zero.mp h1).resolve_left B.den_ne_zero

@[blueprint "aux:bp-eval-eq-iff"
  (statement := /-- \textbf{Equality test in a common layout.} Two representations $f,g$ in
    the same layout are equal as functions iff they agree at the basis prefixes of a prefix
    basis of length $L$ of the difference representation $f-g$, i.e. iff
    $u_{f-g}^TB_L(f-g)=0$. -/)]
theorem eval_eq_iff [Fintype κ] (F : BlockProduct blk ι)
    (G : BlockProduct blk κ) (B : (F.sub G).PrefixBasis L) :
    (∀ x, F.eval x = G.eval x) ↔ ∀ h, F.eval (B.pre h) = G.eval (B.pre h) := by
  have h1 := (F.sub G).eval_eq_zero_iff_pre le_rfl B
  simp only [eval_sub, sub_eq_zero] at h1
  exact h1

@[blueprint "thm:common-sem"
  (statement := /-- \textbf{Common-layout identity test, semantic part} (Theorem
    \texttt{thm:common}). Let $f=u^Tv_L$ be an explicit integer block-product representation
    and $B_L,\Delta_L,M_L$ a prefix basis of length $L$ (Lemma \texttt{lem:basis}). Then
    \begin{enumerate}
    \item $(u^TB_L)_h=f(p_{L,h})$ for every basis prefix;
    \item $\Delta_L\,f(x)=(u^TB_L)\cdot(M_Lv_L(x))$ for every assignment $x$;
    \item $f=0$ everywhere if and only if $u^TB_L=0$.
    \end{enumerate}
    Equality of two representations in the same layout is the zero test of the difference
    representation. -/)]
theorem common_layout [DecidableEq ι] (F : BlockProduct blk ι) (B : F.PrefixBasis L) :
    (∀ h, (F.coeff ᵥ* B.mat) h = F.eval (B.pre h)) ∧
    (∀ x, B.den * F.eval x = (F.coeff ᵥ* B.mat) ⬝ᵥ (B.inv *ᵥ F.vec L x)) ∧
    ((∀ x, F.eval x = 0) ↔ F.coeff ᵥ* B.mat = 0) := by
  /-- Step 1: $u^TB_L$ is the vector of the values $u^Tv_L(p_{L,h})=f(p_{L,h})$. -/
  refine ⟨B.vecMul_mat, ?_, ?_⟩
  · /-- Step 2: multiply the scaled identity $\Delta_Lv_L(x)=B_LM_Lv_L(x)$ by $u^T$. -/
    exact B.den_mul_eval_eq_dotProduct
  · /-- Step 3: if $u^TB_L=0$ then $\Delta_Lf(x)=0$ and $\Delta_L\ne0$; the converse is the
    evaluation at the basis prefixes. -/
    exact F.eval_eq_zero_iff B

end BlockProduct

end TC0SubExp
