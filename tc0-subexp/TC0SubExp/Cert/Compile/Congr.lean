import TC0SubExp.Cert.Compile.Equality
import TC0SubExp.Cert.Compile.Can

/-!
# Compile: congruence of the four operations

`compile_congr`: the congruence axioms of `+`, `·`, `∑`, `∏` compile. This is the statement
that the encoding is well defined up to provable equality, for operands of different widths.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.

## The proof

For an operation `Op ∈ {Add, Mul, Sum_m, Prod_m}` with operands `x` (common width `W`) and
`x'` (common width `W'`), let `U = max W W'`:

1. *padding bridge* (the padding law of the package, instantiated at the padded operands,
   which are provably canonical): `⟹ Eq(Op_U(pad_U x), Op_W(pad_W x))`, and the same for `x'`;
2. *template congruence at the width `U`* (`PTK.Derives.subst_congr` for every output bit of
   the template, the bit equivalences of the operands being obtained from the equality
   formulas by elimination): `Γ ⟹ Eq(Op_U(pad_U x), Op_U(pad_U x'))`;
3. symmetry and transitivity of the equality formula (`Congr.eqFormula_bridge`).

## API for the other compile lemmas (namespace `Cert.Congr`)

All statements have explicit depth and size bounds. `resize x U` is `pad_U x` (no proof
argument; `Cert.resize_of_le`), and `A.addPad x y`, `A.mulPad x y`, the encodings of sums and
products are *by definition* templates at resized operands.

**Equality formulas as succedents** (`Γ ⟹ Eq(x, y)` derivable; a formula of `Γ` is derivable
by `derives_of_mem`): `eqFormula_symm_of`, `eqFormula_trans_of`, `bits_of_eqFormula` (the
equivalences of the sign bits and of the bits `magAt · i` at every position, in the form of
the hypotheses of `subst_congr`), `cut_ctx`, `mp_ctx`, `eqFormula_resize_self`
(`⟹ Eq(x, pad_U x)`), `resize_resize`, `magAt_resize`.

**Template congruence at one width.** `bits_subst_assign_congr` (bits: for an arbitrary
template `y` and operands `xs`, `xs'` of the width of the template whose bits are equivalent
under `Γ`), `eqFormula_subst_assign_congr` (the same as an equality formula, size
`congrSize S M |Γ| s`), and for operands of arbitrary widths `≤ U` given by derivable
equalities: `eqFormula_addOf_congr`, `eqFormula_mulOf_congr`, `eqFormula_sumOf_congr`,
`eqFormula_prodOf_congr` (`eqFormula_sumOf_congr_cast` for families indexed by `Fin m` and
`Fin m'`, `m = m'`).

**Change of width (padding bridge).** For canonical operands of one width `W ≤ U`:
`eqFormula_addOf_pad`, `eqFormula_mulOf_pad`, `eqFormula_sumOf_pad`, `eqFormula_prodOf_pad`
(`⟹ Eq(Op_U(pad_U x), Op_W(x))`, size `padSize P t`); for operands of arbitrary widths `≤ W`:
`eqFormula_addOf_resize`, `eqFormula_mulOf_resize`, `eqFormula_sumOf_resize`,
`eqFormula_prodOf_resize` (`⟹ Eq(Op_U(pad_U x), Op_W(pad_W x))`).

**Operands and the uniform bound.** `Operand hyps T e D x`: `|x| ≤ T`, `dp x ≤ e` and
`Can(x)` has a derivation of depth `D` and size `T` (`Operand.mono`, `Operand.resize`);
`exists_operand`: the encodings of expressions of operation depth `≤ k ≤ c` and size `≤ n`
are operands with `T = Q n^Q`, `e = 3 + k (d₀ + 2)`. With the single size bound
`bound A.c₀ T = 5·10¹⁴ (c₀ (2T)^c₀ T)²⁷` (and `bound_le`: `bound c₀ (Q n^Q) ≤ K n^K` for
`K = constK c₀ Q`), depth `D ≥ d₀ + e + 4`:

* congruence for operands of different widths: `eqFormula_addPad_congr`,
  `eqFormula_mulPad_congr` (`Γ ⟹ Eq(Add(x, y), Add(x', y'))` from `Γ ⟹ Eq(x, x')`,
  `Γ ⟹ Eq(y, y')`), `eqFormula_sumOf_list_congr`, `eqFormula_prodOf_list_congr` (two lists of
  interfaces of the same length);
* the encoding of an operation is the template at any larger width `U ≤ T`:
  `eqFormula_addPad_resize`, `eqFormula_mulPad_resize`, `eqFormula_sumOf_list_resize`,
  `eqFormula_prodOf_list_resize`, and for encodings `enc_add_eq`, `enc_mul_eq`, `enc_sum_eq`,
  `enc_prod_eq` (`⟹ Eq([[op es]], Op_U(pad_U [[es]]))`).

Sizes: `mb_of_le`, `mb_const`, `mb_add`, `mb_mul`, `mb_pow`, `mb_mono` are a small calculus
for bounds `a ≤ C * R ^ k` (used in `total_le`); do not give hypotheses with large numerals
to `omega` or to `simp` with definitional lemmas (the kernel may run into deep recursion):
clear them or use `rw`.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

namespace Congr

variable {V : Type u} {hyps : Set (Sequent V)} {Γ : List (Formula V)} {d s s₁ s₂ s₃ : ℕ}
  {B B' B'' : ℕ}

/-! ### Resizing -/

@[blueprint "aux:cert-congr-resize-resize"
  (statement := /-- For a $B$-interface $x$ and $B\le W$: resizing $\mathrm{pad}_W(x)$ to any
    width $U$ gives the resizing of $x$ to the width $U$. In particular
    $\mathrm{pad}_U(\mathrm{pad}_W(x))=\mathrm{pad}_U(x)$ for $B\le W\le U$. -/)]
theorem resize_resize (x : Interface V B) {W : ℕ} (h : B ≤ W) (U : ℕ) :
    resize (resize x W) U = resize x U := by
  ext1
  · rfl
  · funext i
    by_cases hi : (i : ℕ) < B
    · have hW : (i : ℕ) < W := lt_of_lt_of_le hi h
      simp [resize, hi, hW]
    · simp [resize, hi]

@[blueprint "aux:cert-congr-size-depth-resize"
  (statement := /-- For a $B$-interface $x$ and $B\le U$: $|\mathrm{pad}_U(x)|\le|x|+U$ and
    $\mathrm{dp}(\mathrm{pad}_U(x))\le\max(\mathrm{dp}(x),1)$. -/)]
theorem size_depth_resize_le (x : Interface V B) {U : ℕ} (h : B ≤ U) :
    (resize x U).size ≤ x.size + U ∧ (resize x U).depth ≤ max x.depth 1 := by
  rw [resize_of_le x h, x.size_pad h]
  exact ⟨by omega, x.depth_pad_le h⟩

@[blueprint "aux:cert-congr-magat-resize"
  (statement := /-- For a $B$-interface $x$, $B\le U$ and every $i\in\mathbb N$: the
    magnitude bit at position $i$ of $\mathrm{pad}_U(x)$ is $x_{[i]}$. -/)]
theorem magAt_resize (x : Interface V B) {U : ℕ} (h : B ≤ U) (i : ℕ) :
    magAt (resize x U) i = magAt x i := by
  by_cases hi : i < B
  · have hU : i < U := lt_of_lt_of_le hi h
    simp [magAt, resize, hi, hU]
  · simp [magAt, resize, hi]

@[blueprint "aux:cert-congr-resize-self"
  (statement := /-- \emph{An interface is provably equal to its paddings.} For a
    $B$-interface $x$ and $B\le U$:
    $\mathsf{PTK}[\max(\mathrm{dp}(x),1)+4,\ 39\,(2|x|+U)^2]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(x,\mathrm{pad}_U(x))$ (the bits at every position are the same
    formulas). -/)]
theorem eqFormula_resize_self (x : Interface V B) {U : ℕ} (h : B ≤ U) :
    PTK.Derives hyps (max x.depth 1 + 4) (39 * (2 * x.size + U) ^ 2)
      ([] ⟹ [eqFormula x (resize x U)]) := by
  have hr := size_depth_resize_le x h
  have hE := depth_eqFormula_le x (resize x U)
  have hsd := depth_sign_le x
  have hss := size_sign_le x
  have hx1 := EncSize.one_le_size x
  have key := PTK.Derives.eqFormula_intro (hyps := hyps) (d := max x.depth 1)
    (s := 4 * x.size + 2) x (resize x U) [] []
    ⟨(PTK.Derives.imp_refl x.sign [] []).mono_bounds (by seq_arith) (by seq_arith),
      (PTK.Derives.imp_refl x.sign [] []).mono_bounds (by seq_arith) (by seq_arith)⟩
    (fun i _ => by
      rw [magAt_resize x h i]
      have hd := depth_magAt_le x i
      have hs := size_magAt_le x i
      exact ⟨(PTK.Derives.imp_refl (magAt x i) [] []).mono_bounds (by seq_arith)
        (by seq_arith),
        (PTK.Derives.imp_refl (magAt x i) [] []).mono_bounds (by seq_arith) (by seq_arith)⟩)
  refine key.mono_bounds (by omega) ?_
  rw [Formula.sizeList_nil]
  calc (x.size + (resize x U).size) *
        (2 * (4 * x.size + 2) + 8 * (x.size + (resize x U).size + 0 + 0) + 23) ≤
      (2 * x.size + U) * (39 * (2 * x.size + U)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 39 * (2 * x.size + U) ^ 2 := by ring

/-! ### Equality formulas as succedents: cut, symmetry, transitivity, elimination -/

@[blueprint "aux:cert-congr-derives-of-mem"
  (statement := /-- If the formula $E$ occurs in $\Gamma$ and $\mathrm{dp}(\Gamma)\le d$, then
    $\mathsf{PTK}[d,\ 3|E|+|\Gamma|+2]\vdash_{\mathcal H}\Gamma\Rightarrow E$. -/)]
theorem derives_of_mem {E : Formula V} (hE : E ∈ Γ) (hd : Formula.depthList Γ ≤ d) :
    PTK.Derives hyps d (3 * E.size + Formula.sizeList Γ + 2) (Γ ⟹ [E]) := by
  have hE' := Formula.depth_le_depthList hE
  refine (((PTK.Derives.ax E).mono_bounds (hE'.trans hd) le_rfl).weaken_le (Γ' := Γ)
    (Δ' := [E]) (L := Formula.sizeList Γ + E.size + 1)
    (List.cons_subset.2 ⟨hE, List.nil_subset _⟩) (List.Subset.refl _) ?_ ?_).mono_bounds
    le_rfl (by omega)
  · seq_arith
  · seq_arith

@[blueprint "aux:cert-congr-cut-ctx"
  (statement := /-- If $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow E$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}E,F\Rightarrow G$, then
    $\mathsf{PTK}[d,\ s_1+s_2+3(|F|+|\Gamma|+|G|+1)+2|E|]\vdash_{\mathcal H}
    F,\Gamma\Rightarrow G$. -/)]
theorem cut_ctx {E F G : Formula V} (h : PTK.Derives hyps d s₁ (Γ ⟹ [E]))
    (h' : PTK.Derives hyps d s₂ ([E, F] ⟹ [G])) :
    PTK.Derives hyps d
      (s₁ + s₂ + 3 * (F.size + Formula.sizeList Γ + G.size + 1) + 2 * E.size)
      (F :: Γ ⟹ [G]) := by
  have h1 := h.depth_le
  have h2 := h'.depth_le
  refine (h.cut_of_subset h' (Γ := F :: Γ) (Δ := [G]) (List.subset_cons_self _ _)
    (List.cons_subset_cons _ (List.nil_subset _)) (List.nil_subset _)
    (List.Subset.refl _)).mono_bounds (max_le le_rfl ?_) ?_
  · seq_arith
  · seq_arith

@[blueprint "aux:cert-congr-mp-ctx"
  (statement := /-- If $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow E$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}E\Rightarrow F$, then
    $\mathsf{PTK}[d,\ s_1+s_2+3(|\Gamma|+|F|+1)+2|E|]\vdash_{\mathcal H}\Gamma\Rightarrow F$. -/)]
theorem mp_ctx {E F : Formula V} (h : PTK.Derives hyps d s₁ (Γ ⟹ [E]))
    (h' : PTK.Derives hyps d s₂ ([E] ⟹ [F])) :
    PTK.Derives hyps d (s₁ + s₂ + 3 * (Formula.sizeList Γ + F.size + 1) + 2 * E.size)
      (Γ ⟹ [F]) := by
  have h1 := h.depth_le
  have h2 := h'.depth_le
  refine (h.cut_of_subset h' (Γ := Γ) (Δ := [F]) (List.Subset.refl _) (List.nil_subset _)
    (List.nil_subset _) (List.Subset.refl _)).mono_bounds (max_le le_rfl ?_) ?_
  · seq_arith
  · seq_arith

@[blueprint "aux:cert-congr-bits-of-eq"
  (statement := /-- \emph{Bits of a provable equality.} Let $x$ be a $B$-interface, $y$ a
    $B'$-interface, $N=|x|+|y|$, and
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y)$. Then, with
    $s'=s+69(N+1)^2+3|\Gamma|$:
    $\mathsf{PTK}[d,s']\vdash_{\mathcal H}x^\pm,\Gamma\Rightarrow y^\pm$,
    $\mathsf{PTK}[d,s']\vdash_{\mathcal H}y^\pm,\Gamma\Rightarrow x^\pm$, and for every
    $i\in\mathbb N$: $\mathsf{PTK}[d,s']\vdash_{\mathcal H}x_{[i]},\Gamma\Rightarrow y_{[i]}$
    and $\mathsf{PTK}[d,s']\vdash_{\mathcal H}y_{[i]},\Gamma\Rightarrow x_{[i]}$. This is the
    form of the hypotheses of the formula congruence. -/)]
theorem bits_of_eqFormula {x : Interface V B} {y : Interface V B'}
    (h : PTK.Derives hyps d s (Γ ⟹ [eqFormula x y])) :
    (PTK.Derives hyps d (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (x.sign :: Γ ⟹ [y.sign]) ∧
      PTK.Derives hyps d (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (y.sign :: Γ ⟹ [x.sign])) ∧
    ∀ i : ℕ,
      PTK.Derives hyps d (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (magAt x i :: Γ ⟹ [magAt y i]) ∧
      PTK.Derives hyps d (s + 69 * (x.size + y.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        (magAt y i :: Γ ⟹ [magAt x i]) := by
  have hE : (eqFormula x y).depth ≤ d := by
    have := h.depth_le
    seq_arith
  have hEs := size_eqFormula_le x y
  have hq : x.size + y.size + 1 ≤ (x.size + y.size + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hxs := size_sign_le x
  have hys := size_sign_le y
  have es := PTK.Derives.eqFormula_elim_sign (hyps := hyps) x y
  refine ⟨⟨(cut_ctx h (es.1.mono_bounds hE le_rfl)).mono_bounds le_rfl (by omega),
    (cut_ctx h (es.2.mono_bounds hE le_rfl)).mono_bounds le_rfl (by omega)⟩, fun i => ?_⟩
  have em := PTK.Derives.eqFormula_elim_mag (hyps := hyps) x y i
  have hxm := size_magAt_le x i
  have hym := size_magAt_le y i
  exact ⟨(cut_ctx h (em.1.mono_bounds hE le_rfl)).mono_bounds le_rfl (by omega),
    (cut_ctx h (em.2.mono_bounds hE le_rfl)).mono_bounds le_rfl (by omega)⟩

@[blueprint "aux:cert-congr-symm-of"
  (statement := /-- \emph{Symmetry of a provable equality.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y)$ and
    $d\ge\max(\mathrm{dp}(x),\mathrm{dp}(y),1)+4$, then, with $N=|x|+|y|$:
    $\mathsf{PTK}[d,\ s+201(N+1)^3+3|\Gamma|]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Eq}(y,x)$. -/)]
theorem eqFormula_symm_of {x : Interface V B} {y : Interface V B'}
    (h : PTK.Derives hyps d s (Γ ⟹ [eqFormula x y]))
    (hd : max (max x.depth y.depth) 1 + 4 ≤ d) :
    PTK.Derives hyps d (s + 201 * (x.size + y.size + 1) ^ 3 + 3 * Formula.sizeList Γ)
      (Γ ⟹ [eqFormula y x]) := by
  have h1 := size_eqFormula_le x y
  have h2 := size_eqFormula_le y x
  rw [Nat.add_comm y.size x.size] at h2
  have hq : (x.size + y.size + 1) ^ 2 ≤ (x.size + y.size + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have hc : 1 ≤ (x.size + y.size + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  exact (mp_ctx h ((PTK.Derives.eqFormula_symm (hyps := hyps) x y).mono_bounds hd
    le_rfl)).mono_bounds le_rfl (by omega)

@[blueprint "aux:cert-congr-trans-of"
  (statement := /-- \emph{Transitivity of provable equalities.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,y)$,
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(y,z)$ and
    $d\ge\max(\mathrm{dp}(x),\mathrm{dp}(y),\mathrm{dp}(z),1)+4$, then, with
    $N=|x|+|y|+|z|$:
    $\mathsf{PTK}[d,\ s_1+s_2+438(N+1)^3+5|\Gamma|]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Eq}(x,z)$. -/)]
theorem eqFormula_trans_of {x : Interface V B} {y : Interface V B'} {z : Interface V B''}
    (h₁ : PTK.Derives hyps d s₁ (Γ ⟹ [eqFormula x y]))
    (h₂ : PTK.Derives hyps d s₂ (Γ ⟹ [eqFormula y z]))
    (hd : max (max (max x.depth y.depth) z.depth) 1 + 4 ≤ d) :
    PTK.Derives hyps d
      (s₁ + s₂ + 438 * (x.size + y.size + z.size + 1) ^ 3 + 5 * Formula.sizeList Γ)
      (Γ ⟹ [eqFormula x z]) := by
  have e1 := (size_eqFormula_le x y).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
    (show x.size + y.size + 1 ≤ x.size + y.size + z.size + 1 by omega) 2))
  have e2 := (size_eqFormula_le y z).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
    (show y.size + z.size + 1 ≤ x.size + y.size + z.size + 1 by omega) 2))
  have e3 := (size_eqFormula_le x z).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
    (show x.size + z.size + 1 ≤ x.size + y.size + z.size + 1 by omega) 2))
  have hq : (x.size + y.size + z.size + 1) ^ 2 ≤ (x.size + y.size + z.size + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have hc : 1 ≤ (x.size + y.size + z.size + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have t := (PTK.Derives.eqFormula_trans (hyps := hyps) x y z).mono_bounds hd le_rfl
  have d1 := h₁.depth_le
  have d2 := h₂.depth_le
  have d3 := t.depth_le
  have step := (h₁.cut_of_subset t (Γ := eqFormula y z :: Γ) (Δ := [eqFormula x z])
    (List.subset_cons_self _ _) (List.cons_subset_cons _ (List.nil_subset _))
    (List.nil_subset _) (List.Subset.refl _)).mono_bounds (d' := d)
    (max_le le_rfl (by seq_arith)) le_rfl
  exact (h₂.mp step).mono_bounds le_rfl (by seq_arith)

/-! ### Monomial bounds

A small calculus for bounds of the form `a ≤ C * R ^ k` (`1 ≤ R`): sums, products and powers
of such bounds, used to bring the explicit sizes below into the form `K * cost ^ K`. -/

@[blueprint "aux:cert-congr-mb-of-le"
  (statement := /-- $a\le R$ implies $a\le1\cdot R^1$. -/)]
theorem mb_of_le {a R : ℕ} (h : a ≤ R) : a ≤ 1 * R ^ 1 := by
  simpa using h

@[blueprint "aux:cert-congr-mb-const"
  (statement := /-- $c\le c\cdot R^0$. -/)]
theorem mb_const (c R : ℕ) : c ≤ c * R ^ 0 := by
  simp

@[blueprint "aux:cert-congr-mb-add"
  (statement := /-- For $R\ge1$: $a\le C_1R^{k_1}$ and $b\le C_2R^{k_2}$ imply
    $a+b\le(C_1+C_2)R^{\max(k_1,k_2)}$. -/)]
theorem mb_add {a b C₁ C₂ k₁ k₂ R : ℕ} (hR : 1 ≤ R) (ha : a ≤ C₁ * R ^ k₁)
    (hb : b ≤ C₂ * R ^ k₂) : a + b ≤ (C₁ + C₂) * R ^ max k₁ k₂ := by
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR (le_max_left _ _))))
    (hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR (le_max_right _ _))))

@[blueprint "aux:cert-congr-mb-mul"
  (statement := /-- $a\le C_1R^{k_1}$ and $b\le C_2R^{k_2}$ imply
    $ab\le C_1C_2R^{k_1+k_2}$. -/)]
theorem mb_mul {a b C₁ C₂ k₁ k₂ R : ℕ} (ha : a ≤ C₁ * R ^ k₁) (hb : b ≤ C₂ * R ^ k₂) :
    a * b ≤ C₁ * C₂ * R ^ (k₁ + k₂) := by
  calc a * b ≤ C₁ * R ^ k₁ * (C₂ * R ^ k₂) := Nat.mul_le_mul ha hb
    _ = C₁ * C₂ * R ^ (k₁ + k₂) := by ring

@[blueprint "aux:cert-congr-mb-pow"
  (statement := /-- $a\le C\,R^{k}$ implies $a^n\le C^nR^{kn}$. -/)]
theorem mb_pow {a C k R : ℕ} (ha : a ≤ C * R ^ k) (n : ℕ) : a ^ n ≤ C ^ n * R ^ (k * n) := by
  calc a ^ n ≤ (C * R ^ k) ^ n := Nat.pow_le_pow_left ha n
    _ = C ^ n * R ^ (k * n) := by rw [Nat.mul_pow, ← Nat.pow_mul]

@[blueprint "aux:cert-congr-mb-mono"
  (statement := /-- For $R\ge1$, $C\le C'$ and $k\le k'$: $a\le C\,R^{k}$ implies
    $a\le C'R^{k'}$. -/)]
theorem mb_mono {a C C' k k' R : ℕ} (hR : 1 ≤ R) (ha : a ≤ C * R ^ k) (hC : C ≤ C')
    (hk : k ≤ k') : a ≤ C' * R ^ k' :=
  ha.trans (Nat.mul_le_mul hC (Nat.pow_le_pow_right hR hk))

/-! ### Template congruence at one width -/

@[blueprint "aux:cert-congr-bits-subst-assign"
  (statement := /-- \emph{Template congruence at one width, bits.} Let $y$ be an interface
    over the formal input bits of $m$ inputs of width $U$ (a template), and let
    $X_0,\dots,X_{m-1}$ and $X_0',\dots,X_{m-1}'$ be $U$-interfaces of size $\le M$ and depth
    $\le e$ ($M\ge1$) such that the sign bits and all magnitude bits of $X_t$ and $X_t'$ are
    equivalent under $\Gamma$, with derivations of depth $d\ge\mathrm{dp}(\Gamma)$ and size
    $s$. Then for every bit $C$ of $y$ the formulas $C[\vec X]$ and $C[\vec X']$ are
    equivalent under $\Gamma$:
    $\mathsf{PTK}[\max(d,\mathrm{dp}(y)+e),\ |y|\,s+3840\,|y|^6(M(|\Gamma|+1))^5]
    \vdash_{\mathcal H}C[\vec X],\Gamma\Rightarrow C[\vec X']$ and conversely. (Formula
    congruence, Lemma \texttt{lem:countcongruence}.) -/)]
theorem bits_subst_assign_congr {m U W : ℕ} (y : Interface (ArithVar m U) W)
    (xs xs' : Fin m → Interface V U) (Γ : List (Formula V)) {d s M e : ℕ}
    (hsign : ∀ t, PTK.Derives hyps d s ((xs t).sign :: Γ ⟹ [(xs' t).sign]) ∧
      PTK.Derives hyps d s ((xs' t).sign :: Γ ⟹ [(xs t).sign]))
    (hmag : ∀ t (i : Fin U), PTK.Derives hyps d s ((xs t).mag i :: Γ ⟹ [(xs' t).mag i]) ∧
      PTK.Derives hyps d s ((xs' t).mag i :: Γ ⟹ [(xs t).mag i]))
    (hM : ∀ t, (xs t).size ≤ M) (hM' : ∀ t, (xs' t).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ t, (xs t).depth ≤ e) (he' : ∀ t, (xs' t).depth ≤ e)
    (hΓ : Formula.depthList Γ ≤ d) :
    ∀ C ∈ y.bits,
      PTK.Derives hyps (max d (y.depth + e))
          (y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5)
          (C.subst (ArithVar.assign xs) :: Γ ⟹ [C.subst (ArithVar.assign xs')]) ∧
        PTK.Derives hyps (max d (y.depth + e))
          (y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5)
          (C.subst (ArithVar.assign xs') :: Γ ⟹ [C.subst (ArithVar.assign xs)]) := by
  intro C hC
  have hCd := EncSize.depth_le_of_mem_bits y C hC
  have hCs := EncSize.size_le_of_mem_bits y C hC
  have h := PTK.Derives.subst_congr (hyps := hyps) (ArithVar.assign xs) (ArithVar.assign xs')
    Γ C
    (fun v _ => by
      cases v with
      | sign t => exact hsign t
      | bit t i => exact hmag t i)
    (ArithVar.size_assign_le hM) (ArithVar.size_assign_le hM') h1
    (ArithVar.depth_assign_le he) (ArithVar.depth_assign_le he') hΓ
  have hs : C.size * s + 3840 * C.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5 ≤
      y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5 :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hCs)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCs 6)))
  exact ⟨h.1.mono_bounds (max_le_max le_rfl (by omega)) hs,
    h.2.mono_bounds (max_le_max le_rfl (by omega)) hs⟩

/-- The size of the derivation of the congruence of a template of size `S` at operands of
size `M`, under a context of size `g`, from bit equivalences with derivations of size `s`. -/
@[blueprint "def:cert-congr-size"
  (statement := /-- $\gamma(S,M,g,s):=2SM\,\bigl(2\,(S\,s+3840\,S^6(M(g+1))^5)+8\,(2SM+g)+23
    \bigr)$: the size of the derivation of $\Gamma\Rightarrow\mathrm{Eq}(y[\vec X],y[\vec X'])$
    for a template $y$ of size $\le S$, operands of size $\le M$, a context $\Gamma$ of size
    $g$ and derivations of size $s$ of the equivalences of the bits of the operands (a
    polynomial in $S$, $M$, $g+1$ and $s+1$). -/)]
def congrSize (S M g s : ℕ) : ℕ :=
  2 * (S * M) * (2 * (S * s + 3840 * S ^ 6 * (M * (g + 1)) ^ 5) + 8 * (2 * (S * M) + g) + 23)

@[blueprint "aux:cert-congr-eq-subst-assign"
  (statement := /-- \emph{Template congruence at one width, equality formula.} Under the
    hypotheses of the congruence of the bits, for a template $y$ of size $\le S$ and depth
    $\le d_0$, $e\ge1$ and $D\ge\max(d,d_0+e+4)$:
    $\mathsf{PTK}[D,\ \gamma(S,M,|\Gamma|,s)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Eq}(y[\vec X],y[\vec X'])$. -/)]
theorem eqFormula_subst_assign_congr {m U W : ℕ} (y : Interface (ArithVar m U) W)
    (xs xs' : Fin m → Interface V U) (Γ : List (Formula V)) {d s M e S d₀ D : ℕ}
    (hsign : ∀ t, PTK.Derives hyps d s ((xs t).sign :: Γ ⟹ [(xs' t).sign]) ∧
      PTK.Derives hyps d s ((xs' t).sign :: Γ ⟹ [(xs t).sign]))
    (hmag : ∀ t (i : Fin U), PTK.Derives hyps d s ((xs t).mag i :: Γ ⟹ [(xs' t).mag i]) ∧
      PTK.Derives hyps d s ((xs' t).mag i :: Γ ⟹ [(xs t).mag i]))
    (hM : ∀ t, (xs t).size ≤ M) (hM' : ∀ t, (xs' t).size ≤ M) (h1 : 1 ≤ M)
    (he : ∀ t, (xs t).depth ≤ e) (he' : ∀ t, (xs' t).depth ≤ e)
    (hΓ : Formula.depthList Γ ≤ d) (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) (he1 : 1 ≤ e)
    (hd : d ≤ D) (hD : d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (congrSize S M (Formula.sizeList Γ) s)
      (Γ ⟹ [eqFormula (y.subst (ArithVar.assign xs)) (y.subst (ArithVar.assign xs'))]) := by
  have key := bits_subst_assign_congr y xs xs' Γ hsign hmag hM hM' h1 he he' hΓ
  have hX := (Interface.size_subst_le (ArithVar.size_assign_le hM) h1 y).trans
    (Nat.mul_le_mul_right _ hS)
  have hX' := (Interface.size_subst_le (ArithVar.size_assign_le hM') h1 y).trans
    (Nat.mul_le_mul_right _ hS)
  have hXd := Interface.depth_subst_le (ArithVar.depth_assign_le he) y
  have hXd' := Interface.depth_subst_le (ArithVar.depth_assign_le he') y
  have hE := depth_eqFormula_le (y.subst (ArithVar.assign xs)) (y.subst (ArithVar.assign xs'))
  have intro := PTK.Derives.eqFormula_intro (hyps := hyps) (y.subst (ArithVar.assign xs))
    (y.subst (ArithVar.assign xs')) Γ [] (key _ (EncSize.sign_mem_bits y))
    (fun i hi => by
      have hi' : i < W := by simpa using hi
      rw [magAt_of_lt _ hi', magAt_of_lt _ hi']
      exact key _ (EncSize.mag_mem_bits y ⟨i, hi'⟩))
  refine intro.mono_bounds (by omega) ?_
  have hs : y.size * s + 3840 * y.size ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5 ≤
      S * s + 3840 * S ^ 6 * (M * (Formula.sizeList Γ + 1)) ^ 5 :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hS)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS 6)))
  rw [congrSize, Formula.sizeList_nil]
  exact Nat.mul_le_mul (by omega) (by omega)

@[blueprint "aux:cert-congr-bits-resize"
  (statement := /-- \emph{Bits of the paddings of provably equal interfaces.} If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,x')$ for a
    $B$-interface $x$ and a $B'$-interface $x'$, then for every width $U$ the sign bits and
    the magnitude bits of $\mathrm{resize}_U(x)$ and $\mathrm{resize}_U(x')$ are equivalent
    under $\Gamma$, with derivations of depth $d$ and size
    $s+69(|x|+|x'|+1)^2+3|\Gamma|$. -/)]
theorem bits_resize_of_eqFormula {x : Interface V B} {x' : Interface V B'} (U : ℕ)
    (h : PTK.Derives hyps d s (Γ ⟹ [eqFormula x x'])) :
    (PTK.Derives hyps d (s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x U).sign :: Γ ⟹ [(resize x' U).sign]) ∧
      PTK.Derives hyps d (s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x' U).sign :: Γ ⟹ [(resize x U).sign])) ∧
    ∀ i : Fin U,
      PTK.Derives hyps d (s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x U).mag i :: Γ ⟹ [(resize x' U).mag i]) ∧
      PTK.Derives hyps d (s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x' U).mag i :: Γ ⟹ [(resize x U).mag i]) := by
  obtain ⟨hs, hm⟩ := bits_of_eqFormula h
  refine ⟨hs, fun i => ?_⟩
  rw [resize_mag, resize_mag]
  exact hm i

@[blueprint "aux:cert-congr-bits-resize-le"
  (statement := /-- The same with the uniform size $s+69(2M+1)^2+3|\Gamma|$ when
    $|x|,|x'|\le M$. -/)]
theorem bits_resize_of_eqFormula_le {x : Interface V B} {x' : Interface V B'} (U : ℕ) {M : ℕ}
    (h : PTK.Derives hyps d s (Γ ⟹ [eqFormula x x'])) (hM : x.size ≤ M) (hM' : x'.size ≤ M) :
    (PTK.Derives hyps d (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x U).sign :: Γ ⟹ [(resize x' U).sign]) ∧
      PTK.Derives hyps d (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x' U).sign :: Γ ⟹ [(resize x U).sign])) ∧
    ∀ i : Fin U,
      PTK.Derives hyps d (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x U).mag i :: Γ ⟹ [(resize x' U).mag i]) ∧
      PTK.Derives hyps d (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ)
        ((resize x' U).mag i :: Γ ⟹ [(resize x U).mag i]) := by
  obtain ⟨hs, hm⟩ := bits_resize_of_eqFormula U h
  have hle : s + 69 * (x.size + x'.size + 1) ^ 2 + 3 * Formula.sizeList Γ ≤
      s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ := by
    have := Nat.pow_le_pow_left (show x.size + x'.size + 1 ≤ 2 * M + 1 by omega) 2
    omega
  exact ⟨⟨hs.1.mono_bounds le_rfl hle, hs.2.mono_bounds le_rfl hle⟩,
    fun i => ⟨(hm i).1.mono_bounds le_rfl hle, (hm i).2.mono_bounds le_rfl hle⟩⟩

@[blueprint "aux:cert-congr-eq-subst-family"
  (statement := /-- \emph{Congruence of a template, operands of arbitrary widths.} Let $y$
    be a template on $m$ inputs of width $U\ge1$, of size $\le S$ and depth $\le d_0$. Let
    $x_t$ and $x_t'$ ($t<m$) be interfaces of widths $\le U$, of size $\le M$ and depth
    $\le e$ ($e\ge1$), with
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x_t,x_t')$ for all $t$,
    $\mathrm{dp}(\Gamma)\le d$ and $D\ge\max(d,d_0+e+4)$. Then
    $\mathsf{PTK}[D,\ \gamma(S,M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Eq}\bigl(y[\mathrm{pad}_U\vec x],y[\mathrm{pad}_U\vec x']\bigr)$. -/)]
theorem eqFormula_subst_family_congr {m U W : ℕ} (y : Interface (ArithVar m U) W)
    {Bs Bs' : Fin m → ℕ} (x : ∀ t, Interface V (Bs t)) (x' : ∀ t, Interface V (Bs' t))
    (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U) (Γ : List (Formula V))
    {d s M e S d₀ D : ℕ} (h : ∀ t, PTK.Derives hyps d s (Γ ⟹ [eqFormula (x t) (x' t)]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d)
    (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) (hd : d ≤ D) (hD : d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (congrSize S (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (y.subst (ArithVar.assign fun t => resize (x t) U))
        (y.subst (ArithVar.assign fun t => resize (x' t) U))]) := by
  have hbits := fun t => bits_resize_of_eqFormula_le U (h t) (hM t) (hM' t)
  exact eqFormula_subst_assign_congr y _ _ Γ (M := M + U) (e := e)
    (fun t => (hbits t).1) (fun t i => (hbits t).2 i)
    (fun t => (size_depth_resize_le (x t) (hB t)).1.trans (Nat.add_le_add_right (hM t) U))
    (fun t => (size_depth_resize_le (x' t) (hB' t)).1.trans (Nat.add_le_add_right (hM' t) U))
    (by omega)
    (fun t => (size_depth_resize_le (x t) (hB t)).2.trans (max_le (he t) he1))
    (fun t => (size_depth_resize_le (x' t) (hB' t)).2.trans (max_le (he' t) he1))
    hΓ hS hd₀ he1 hd hD

@[blueprint "aux:cert-congr-eq-subst-pair"
  (statement := /-- \emph{Congruence of a binary template, operands of arbitrary widths.}
    Let $y$ be a template on two inputs of width $U\ge1$, of size $\le S$ and depth
    $\le d_0$. Let $x_1,x_2,x_1',x_2'$ be interfaces of widths $\le U$, of size $\le M$ and
    depth $\le e$ ($e\ge1$), with
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x_j,x_j')$ for
    $j=1,2$ and $D\ge\max(d,d_0+e+4)$. Then
    $\mathsf{PTK}[D,\ \gamma(S,M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Eq}\bigl(y[\mathrm{pad}_Ux_1,\mathrm{pad}_Ux_2],
    y[\mathrm{pad}_Ux_1',\mathrm{pad}_Ux_2']\bigr)$. -/)]
theorem eqFormula_subst_pair_congr {U W : ℕ} (y : Interface (ArithVar 2 U) W)
    {B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁) (x₂ : Interface V B₂) (x₁' : Interface V B₁')
    (x₂' : Interface V B₂') (hU : 1 ≤ U) (hB₁ : B₁ ≤ U) (hB₂ : B₂ ≤ U) (hB₁' : B₁' ≤ U)
    (hB₂' : B₂' ≤ U) (Γ : List (Formula V)) {d s M e S d₀ D : ℕ}
    (h₁ : PTK.Derives hyps d s (Γ ⟹ [eqFormula x₁ x₁']))
    (h₂ : PTK.Derives hyps d s (Γ ⟹ [eqFormula x₂ x₂']))
    (hM₁ : x₁.size ≤ M) (hM₂ : x₂.size ≤ M) (hM₁' : x₁'.size ≤ M) (hM₂' : x₂'.size ≤ M)
    (he₁ : x₁.depth ≤ e) (he₂ : x₂.depth ≤ e) (he₁' : x₁'.depth ≤ e) (he₂' : x₂'.depth ≤ e)
    (he1 : 1 ≤ e) (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) (hd : d ≤ D)
    (hD : d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (congrSize S (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (y.subst (ArithVar.assign ![resize x₁ U, resize x₂ U]))
        (y.subst (ArithVar.assign ![resize x₁' U, resize x₂' U]))]) := by
  have b₁ := bits_resize_of_eqFormula_le U h₁ hM₁ hM₁'
  have b₂ := bits_resize_of_eqFormula_le U h₂ hM₂ hM₂'
  have hΓ : Formula.depthList Γ ≤ d := by
    have := h₁.depth_le
    seq_arith
  exact eqFormula_subst_assign_congr y ![resize x₁ U, resize x₂ U]
    ![resize x₁' U, resize x₂' U] Γ (M := M + U) (e := e)
    (Fin.forall_fin_two.2 ⟨b₁.1, b₂.1⟩)
    (Fin.forall_fin_two.2 ⟨fun i => b₁.2 i, fun i => b₂.2 i⟩)
    (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁ hB₁).1.trans (Nat.add_le_add_right hM₁ U),
      (size_depth_resize_le x₂ hB₂).1.trans (Nat.add_le_add_right hM₂ U)⟩)
    (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁' hB₁').1.trans
      (Nat.add_le_add_right hM₁' U),
      (size_depth_resize_le x₂' hB₂').1.trans (Nat.add_le_add_right hM₂' U)⟩)
    (by omega)
    (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁ hB₁).2.trans (max_le he₁ he1),
      (size_depth_resize_le x₂ hB₂).2.trans (max_le he₂ he1)⟩)
    (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁' hB₁').2.trans (max_le he₁' he1),
      (size_depth_resize_le x₂' hB₂').2.trans (max_le he₂' he1)⟩)
    hΓ hS hd₀ he1 hd hD

/-! ### Congruence of the four templates of the package (API)

Operands of arbitrary widths `≤ U`, padded to the width `U`; the equalities of the operands
are derivable under the context `Γ` (for instance because they are formulas of `Γ`:
`Congr.derives_of_mem`). -/

variable (A : ArithPackage)

@[blueprint "aux:cert-congr-addof"
  (statement := /-- \emph{Congruence of $\mathsf{Add}_U$.} Let $U\ge1$ and let
    $x_1,x_2,x_1',x_2'$ be interfaces of widths $\le U$, of size $\le M$ and depth $\le e$
    ($e\ge1$), with
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x_j,x_j')$ for
    $j=1,2$, and $D\ge\max(d,d_0+e+4)$. Then
    $\mathsf{PTK}[D,\ \gamma(c_0U^{c_0},M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Add}_U(\mathrm{pad}_Ux_1,\mathrm{pad}_Ux_2),
    \mathsf{Add}_U(\mathrm{pad}_Ux_1',\mathrm{pad}_Ux_2')\bigr)$. -/)]
theorem eqFormula_addOf_congr {U B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁) (x₂ : Interface V B₂)
    (x₁' : Interface V B₁') (x₂' : Interface V B₂') (hU : 1 ≤ U) (hB₁ : B₁ ≤ U)
    (hB₂ : B₂ ≤ U) (hB₁' : B₁' ≤ U) (hB₂' : B₂' ≤ U) (Γ : List (Formula V))
    {d s M e D : ℕ} (h₁ : PTK.Derives hyps d s (Γ ⟹ [eqFormula x₁ x₁']))
    (h₂ : PTK.Derives hyps d s (Γ ⟹ [eqFormula x₂ x₂']))
    (hM₁ : x₁.size ≤ M) (hM₂ : x₂.size ≤ M) (hM₁' : x₁'.size ≤ M) (hM₂' : x₂'.size ≤ M)
    (he₁ : x₁.depth ≤ e) (he₂ : x₂.depth ≤ e) (he₁' : x₁'.depth ≤ e) (he₂' : x₂'.depth ≤ e)
    (he1 : 1 ≤ e) (hd : d ≤ D) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (congrSize (A.c₀ * U ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.addOf (resize x₁ U) (resize x₂ U))
        (A.toArithTemplates.addOf (resize x₁' U) (resize x₂' U))]) :=
  eqFormula_subst_pair_congr (A.add U) x₁ x₂ x₁' x₂' hU hB₁ hB₂ hB₁' hB₂' Γ h₁ h₂ hM₁ hM₂
    hM₁' hM₂' he₁ he₂ he₁' he₂' he1 (A.size_add_le U hU) (A.depth_add_le U hU) hd hD

@[blueprint "aux:cert-congr-mulof"
  (statement := /-- \emph{Congruence of $\mathsf{Mul}_U$.} Under the hypotheses of the
    congruence of $\mathsf{Add}_U$:
    $\mathsf{PTK}[D,\ \gamma(c_0U^{c_0},M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Mul}_U(\mathrm{pad}_Ux_1,\mathrm{pad}_Ux_2),
    \mathsf{Mul}_U(\mathrm{pad}_Ux_1',\mathrm{pad}_Ux_2')\bigr)$. -/)]
theorem eqFormula_mulOf_congr {U B₁ B₂ B₁' B₂' : ℕ} (x₁ : Interface V B₁) (x₂ : Interface V B₂)
    (x₁' : Interface V B₁') (x₂' : Interface V B₂') (hU : 1 ≤ U) (hB₁ : B₁ ≤ U)
    (hB₂ : B₂ ≤ U) (hB₁' : B₁' ≤ U) (hB₂' : B₂' ≤ U) (Γ : List (Formula V))
    {d s M e D : ℕ} (h₁ : PTK.Derives hyps d s (Γ ⟹ [eqFormula x₁ x₁']))
    (h₂ : PTK.Derives hyps d s (Γ ⟹ [eqFormula x₂ x₂']))
    (hM₁ : x₁.size ≤ M) (hM₂ : x₂.size ≤ M) (hM₁' : x₁'.size ≤ M) (hM₂' : x₂'.size ≤ M)
    (he₁ : x₁.depth ≤ e) (he₂ : x₂.depth ≤ e) (he₁' : x₁'.depth ≤ e) (he₂' : x₂'.depth ≤ e)
    (he1 : 1 ≤ e) (hd : d ≤ D) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (congrSize (A.c₀ * U ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.mulOf (resize x₁ U) (resize x₂ U))
        (A.toArithTemplates.mulOf (resize x₁' U) (resize x₂' U))]) :=
  eqFormula_subst_pair_congr (A.mul U) x₁ x₂ x₁' x₂' hU hB₁ hB₂ hB₁' hB₂' Γ h₁ h₂ hM₁ hM₂
    hM₁' hM₂' he₁ he₂ he₁' he₂' he1 (A.size_mul_le U hU) (A.depth_mul_le U hU) hd hD

@[blueprint "aux:cert-congr-sumof"
  (statement := /-- \emph{Congruence of $\mathsf{Sum}_{m,U}$.} Let $U\ge1$ and let $x_t$,
    $x_t'$ ($t<m$) be interfaces of widths $\le U$, of size $\le M$ and depth $\le e$
    ($e\ge1$), with
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x_t,x_t')$ for all
    $t$, $\mathrm{dp}(\Gamma)\le d$ and $D\ge\max(d,d_0+e+4)$. Then
    $\mathsf{PTK}[D,\ \gamma(c_0(m+U)^{c_0},M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x),\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x')
    \bigr)$. -/)]
theorem eqFormula_sumOf_congr {m U : ℕ} {Bs Bs' : Fin m → ℕ} (x : ∀ t, Interface V (Bs t))
    (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U)
    (Γ : List (Formula V)) {d s M e D : ℕ}
    (h : ∀ t, PTK.Derives hyps d s (Γ ⟹ [eqFormula (x t) (x' t)]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.sumOf fun t => resize (x t) U)
        (A.toArithTemplates.sumOf fun t => resize (x' t) U)]) :=
  eqFormula_subst_family_congr (A.sum m U) x x' hU hB hB' Γ h hM hM' he he' he1 hΓ
    (A.size_sum_le m U hU) (A.depth_sum_le m U hU) hd hD

@[blueprint "aux:cert-congr-prodof"
  (statement := /-- \emph{Congruence of $\mathsf{Prod}_{m,U}$.} Under the hypotheses of the
    congruence of $\mathsf{Sum}_{m,U}$:
    $\mathsf{PTK}[D,\ \gamma(c_0(m+U)^{c_0},M+U,|\Gamma|,s+69(2M+1)^2+3|\Gamma|)]
    \vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x),\mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x')
    \bigr)$. -/)]
theorem eqFormula_prodOf_congr {m U : ℕ} {Bs Bs' : Fin m → ℕ} (x : ∀ t, Interface V (Bs t))
    (x' : ∀ t, Interface V (Bs' t)) (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U)
    (Γ : List (Formula V)) {d s M e D : ℕ}
    (h : ∀ t, PTK.Derives hyps d s (Γ ⟹ [eqFormula (x t) (x' t)]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.prodOf fun t => resize (x t) U)
        (A.toArithTemplates.prodOf fun t => resize (x' t) U)]) :=
  eqFormula_subst_family_congr (A.prod m U) x x' hU hB hB' Γ h hM hM' he he' he1 hΓ
    (A.size_prod_le m U hU) (A.depth_prod_le m U hU) hd hD

/-! ### Change of width: the padding bridge (API) -/

/-- The size of the derivation of the padding bridge: `P` bounds the sizes of the two
interfaces, `t` is the total size of the derivations of the canonicality sequents. -/
@[blueprint "def:cert-congr-pad-size"
  (statement := /-- $\pi(P,t):=2P\,(2t+18P+23)$: the size of the derivation of
    $\mathrm{Eq}(\mathsf{Op}_U(\mathrm{pad}_U\vec x),\mathsf{Op}_W(\vec x))$ from the padding
    law, where $P$ bounds the sizes of the two interfaces and of the instance of the law and
    $t$ is the total size of the derivations of $\mathrm{Can}(x_i)$. -/)]
def padSize (P t : ℕ) : ℕ := 2 * P * (2 * t + 18 * P + 23)

@[blueprint "aux:cert-congr-pad-size-mono"
  (statement := /-- $\pi$ is monotone in both arguments. -/)]
theorem padSize_mono {P P' t t' : ℕ} (hP : P ≤ P') (ht : t ≤ t') :
    padSize P t ≤ padSize P' t' := by
  unfold padSize
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) (by omega)

@[blueprint "aux:cert-congr-eq-of-eqseqs"
  (statement := /-- \emph{From the conclusion of a law to the equality formula.} Let $X$, $Y$
    be interfaces of size $\le N$ and depth $\le e$ ($e\ge1$), $D\ge e+4$, and let every
    sequent of the equality judgement $X\doteq Y$ have a derivation of depth $D$ and size
    $s$. Then $\mathsf{PTK}[D,\ 2N(2s+16N+23)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(X,Y)$. -/)]
theorem eqFormula_of_eqSeqs_nil {X : Interface V B} {Y : Interface V B'} {D e N : ℕ}
    (key : ∀ T ∈ (X ≐ Y), PTK.Derives hyps D s T) (hX : X.size ≤ N) (hY : Y.size ≤ N)
    (hXd : X.depth ≤ e) (hYd : Y.depth ≤ e) (he1 : 1 ≤ e) (hD : e + 4 ≤ D) :
    PTK.Derives hyps D (2 * N * (2 * s + 16 * N + 23)) ([] ⟹ [eqFormula X Y]) := by
  have hE := depth_eqFormula_le X Y
  refine (PTK.Derives.eqFormula_of_eqSeqs X Y [] [] (d := D) (s := s)
    fun T hT => ?_).mono_bounds (by omega) ?_
  · have hT' : T.addCtx [] [] = T := by
      cases T
      simp [Sequent.addCtx]
    rw [hT']
    exact key T hT
  · simp only [Formula.sizeList_nil, Nat.add_zero]
    exact Nat.mul_le_mul (by omega) (by omega)

@[blueprint "aux:cert-congr-eq-of-padlaw"
  (statement := /-- \emph{The instance of a padding law as an equality formula.} Let $y_U$,
    $y_W$ be templates of size $\le S$ and depth $\le d_0$ on $m$ inputs of widths $U$ and
    $W$, and $\vec X$ (width $U$), $\vec x$ (width $W$) operands of size $\le M$ and depth
    $\le e$ ($M,e\ge1$). If every sequent of $y_U[\vec X]\doteq y_W[\vec x]$ has a derivation
    of depth $D\ge d_0+e+4$ and size $s\le t+SM$, then
    $\mathsf{PTK}[D,\ \pi(SM,t)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}(y_U[\vec X],y_W[\vec x])$. -/)]
theorem eqFormula_of_padLaw {m W U w w' : ℕ} (yU : Interface (ArithVar m U) w)
    (yW : Interface (ArithVar m W) w') (xsU : Fin m → Interface V U)
    (xsW : Fin m → Interface V W) {M e D S d₀ t : ℕ}
    (key : ∀ T ∈ (yU.subst (ArithVar.assign xsU) ≐ yW.subst (ArithVar.assign xsW)),
      PTK.Derives hyps D s T)
    (hSU : yU.size ≤ S) (hSW : yW.size ≤ S) (hdU : yU.depth ≤ d₀) (hdW : yW.depth ≤ d₀)
    (hMU : ∀ i, (xsU i).size ≤ M) (hMW : ∀ i, (xsW i).size ≤ M) (h1 : 1 ≤ M)
    (heU : ∀ i, (xsU i).depth ≤ e) (heW : ∀ i, (xsW i).depth ≤ e) (he1 : 1 ≤ e)
    (hD : d₀ + e + 4 ≤ D) (hs : s ≤ t + S * M) :
    PTK.Derives hyps D (padSize (S * M) t)
      ([] ⟹ [eqFormula (yU.subst (ArithVar.assign xsU)) (yW.subst (ArithVar.assign xsW))]) := by
  have hX := (Interface.size_subst_le (ArithVar.size_assign_le hMU) h1 yU).trans
    (Nat.mul_le_mul_right _ hSU)
  have hY := (Interface.size_subst_le (ArithVar.size_assign_le hMW) h1 yW).trans
    (Nat.mul_le_mul_right _ hSW)
  have hXd := Interface.depth_subst_le (ArithVar.depth_assign_le heU) yU
  have hYd := Interface.depth_subst_le (ArithVar.depth_assign_le heW) yW
  refine (eqFormula_of_eqSeqs_nil key hX hY (e := d₀ + e) (by omega) (by omega) (by omega)
    hD).mono_bounds le_rfl ?_
  unfold padSize
  exact Nat.mul_le_mul_left _ (by omega)

@[blueprint "aux:cert-congr-addof-pad"
  (statement := /-- \emph{Padding bridge for $\mathsf{Add}$, operands of one width.} Let
    $1\le W\le U$ and let $x,y$ be $W$-interfaces of size $\le M$ and depth $\le e$
    ($e\ge1$) with $\mathsf{PTK}[D,s_x]\vdash_{\mathcal H}\mathrm{Can}(x)$,
    $\mathsf{PTK}[D,s_y]\vdash_{\mathcal H}\mathrm{Can}(y)$ and $D\ge d_0+e+4$. Then
    $\mathsf{PTK}[D,\ \pi(c_0U^{c_0}(M+U),s_x+s_y)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}\bigl(\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy),\mathsf{Add}_W(x,y)
    \bigr)$. -/)]
theorem eqFormula_addOf_pad {W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U) (x y : Interface V W)
    {M e D sx sy : ℕ} (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e)
    (hey : y.depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hx : PTK.Derives hyps D sx x.canSeq) (hy : PTK.Derives hyps D sy y.canSeq) :
    PTK.Derives hyps D (padSize (A.c₀ * U ^ A.c₀ * (M + U)) (sx + sy))
      ([] ⟹ [eqFormula (A.toArithTemplates.addOf (x.pad hWU) (y.pad hWU))
        (A.toArithTemplates.addOf x y)]) := by
  have h1 : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le W)).trans (x.width_lt_size.trans hMx)
  have key := (A.addPaddingLaw_derivable W U hWU hW).assign_chain rfl ![x, y] (t := ![sx, sy])
    (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1 (Fin.forall_fin_two.2 ⟨hex, hey⟩) (by omega)
    (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have key' : ∀ T ∈ (A.toArithTemplates.addOf (x.pad hWU) (y.pad hWU) ≐
      A.toArithTemplates.addOf x y),
      PTK.Derives hyps D (sx + sy + A.c₀ * U ^ A.c₀ * M) T := by
    simpa [Law.subst, ArithTemplates.addPaddingLaw, ArithVar.input_subst_assign,
      Fin.sum_univ_two] using key
  exact eqFormula_of_padLaw (A.add U) (A.add W) ![x.pad hWU, y.pad hWU] ![x, y]
    (M := M + U) (e := e) key' (A.size_add_le U (hW.trans hWU))
    ((A.size_add_le W hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_add_le U (hW.trans hWU)) (A.depth_add_le W hW)
    (Fin.forall_fin_two.2 ⟨(x.size_pad hWU).le.trans (by omega),
      (y.size_pad hWU).le.trans (by omega)⟩)
    (Fin.forall_fin_two.2 ⟨hMx.trans (Nat.le_add_right _ _), hMy.trans (Nat.le_add_right _ _)⟩)
    (by omega)
    (Fin.forall_fin_two.2 ⟨(x.depth_pad_le hWU).trans (max_le hex he1),
      (y.depth_pad_le hWU).trans (max_le hey he1)⟩)
    (Fin.forall_fin_two.2 ⟨hex, hey⟩) he1 hD
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

@[blueprint "aux:cert-congr-mulof-pad"
  (statement := /-- \emph{Padding bridge for $\mathsf{Mul}$, operands of one width.} Under
    the hypotheses of the padding bridge for $\mathsf{Add}$:
    $\mathsf{PTK}[D,\ \pi(c_0U^{c_0}(M+U),s_x+s_y)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}\bigl(\mathsf{Mul}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy),\mathsf{Mul}_W(x,y)
    \bigr)$. -/)]
theorem eqFormula_mulOf_pad {W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U) (x y : Interface V W)
    {M e D sx sy : ℕ} (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e)
    (hey : y.depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hx : PTK.Derives hyps D sx x.canSeq) (hy : PTK.Derives hyps D sy y.canSeq) :
    PTK.Derives hyps D (padSize (A.c₀ * U ^ A.c₀ * (M + U)) (sx + sy))
      ([] ⟹ [eqFormula (A.toArithTemplates.mulOf (x.pad hWU) (y.pad hWU))
        (A.toArithTemplates.mulOf x y)]) := by
  have h1 : 1 ≤ M := (Nat.succ_le_succ (Nat.zero_le W)).trans (x.width_lt_size.trans hMx)
  have key := (A.mulPaddingLaw_derivable W U hWU hW).assign_chain rfl ![x, y] (t := ![sx, sy])
    (Fin.forall_fin_two.2 ⟨hMx, hMy⟩) h1 (Fin.forall_fin_two.2 ⟨hex, hey⟩) (by omega)
    (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  have key' : ∀ T ∈ (A.toArithTemplates.mulOf (x.pad hWU) (y.pad hWU) ≐
      A.toArithTemplates.mulOf x y),
      PTK.Derives hyps D (sx + sy + A.c₀ * U ^ A.c₀ * M) T := by
    simpa [Law.subst, ArithTemplates.mulPaddingLaw, ArithVar.input_subst_assign,
      Fin.sum_univ_two] using key
  exact eqFormula_of_padLaw (A.mul U) (A.mul W) ![x.pad hWU, y.pad hWU] ![x, y]
    (M := M + U) (e := e) key' (A.size_mul_le U (hW.trans hWU))
    ((A.size_mul_le W hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_mul_le U (hW.trans hWU)) (A.depth_mul_le W hW)
    (Fin.forall_fin_two.2 ⟨(x.size_pad hWU).le.trans (by omega),
      (y.size_pad hWU).le.trans (by omega)⟩)
    (Fin.forall_fin_two.2 ⟨hMx.trans (Nat.le_add_right _ _), hMy.trans (Nat.le_add_right _ _)⟩)
    (by omega)
    (Fin.forall_fin_two.2 ⟨(x.depth_pad_le hWU).trans (max_le hex he1),
      (y.depth_pad_le hWU).trans (max_le hey he1)⟩)
    (Fin.forall_fin_two.2 ⟨hex, hey⟩) he1 hD
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

@[blueprint "aux:cert-congr-sumof-pad"
  (statement := /-- \emph{Padding bridge for $\mathsf{Sum}_m$, operands of one width.} Let
    $1\le W\le U$ and let $x_0,\dots,x_{m-1}$ be $W$-interfaces of size $\le M$ and depth
    $\le e$ ($M,e\ge1$) with $\mathsf{PTK}[D,t_i]\vdash_{\mathcal H}\mathrm{Can}(x_i)$ and
    $D\ge d_0+e+4$. Then
    $\mathsf{PTK}[D,\ \pi(c_0(m+U)^{c_0}(M+U),\sum_it_i)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}\bigl(\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x),\mathsf{Sum}_{m,W}(\vec x)
    \bigr)$. -/)]
theorem eqFormula_sumOf_pad {m W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U)
    (xs : Fin m → Interface V W) {M e D : ℕ} {t : Fin m → ℕ} (hM : ∀ i, (xs i).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hcan : ∀ i, PTK.Derives hyps D (t i) (xs i).canSeq) :
    PTK.Derives hyps D (padSize (A.c₀ * (m + U) ^ A.c₀ * (M + U)) (∑ i, t i))
      ([] ⟹ [eqFormula (A.toArithTemplates.sumOf fun i => (xs i).pad hWU)
        (A.toArithTemplates.sumOf xs)]) := by
  have key := (A.sumPaddingLaw_derivable m W U hWU hW).assign_chain rfl xs hM h1 he
    (by omega) hcan
  have key' : ∀ T ∈ ((A.toArithTemplates.sumOf fun i => (xs i).pad hWU) ≐
      A.toArithTemplates.sumOf xs),
      PTK.Derives hyps D (∑ i, t i + A.c₀ * (m + U) ^ A.c₀ * M) T := by
    simpa [Law.subst, ArithTemplates.sumPaddingLaw, ArithVar.input_subst_assign] using key
  exact eqFormula_of_padLaw (A.sum m U) (A.sum m W) (fun i => (xs i).pad hWU) xs
    (M := M + U) (e := e) key' (A.size_sum_le m U (hW.trans hWU))
    ((A.size_sum_le m W hW).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU m) _)))
    (A.depth_sum_le m U (hW.trans hWU)) (A.depth_sum_le m W hW)
    (fun i => ((xs i).size_pad hWU).le.trans (by have := hM i; omega))
    (fun i => (hM i).trans (Nat.le_add_right _ _)) (by omega)
    (fun i => ((xs i).depth_pad_le hWU).trans (max_le (he i) he1)) he he1 hD
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

@[blueprint "aux:cert-congr-prodof-pad"
  (statement := /-- \emph{Padding bridge for $\mathsf{Prod}_m$, operands of one width.}
    Under the hypotheses of the padding bridge for $\mathsf{Sum}_m$:
    $\mathsf{PTK}[D,\ \pi(c_0(m+U)^{c_0}(M+U),\sum_it_i)]\vdash_{\mathcal H}\ \Rightarrow
    \mathrm{Eq}\bigl(\mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x),\mathsf{Prod}_{m,W}(\vec x)
    \bigr)$. -/)]
theorem eqFormula_prodOf_pad {m W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U)
    (xs : Fin m → Interface V W) {M e D : ℕ} {t : Fin m → ℕ} (hM : ∀ i, (xs i).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ i, (xs i).depth ≤ e) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D)
    (hcan : ∀ i, PTK.Derives hyps D (t i) (xs i).canSeq) :
    PTK.Derives hyps D (padSize (A.c₀ * (m + U) ^ A.c₀ * (M + U)) (∑ i, t i))
      ([] ⟹ [eqFormula (A.toArithTemplates.prodOf fun i => (xs i).pad hWU)
        (A.toArithTemplates.prodOf xs)]) := by
  have key := (A.prodPaddingLaw_derivable m W U hWU hW).assign_chain rfl xs hM h1 he
    (by omega) hcan
  have key' : ∀ T ∈ ((A.toArithTemplates.prodOf fun i => (xs i).pad hWU) ≐
      A.toArithTemplates.prodOf xs),
      PTK.Derives hyps D (∑ i, t i + A.c₀ * (m + U) ^ A.c₀ * M) T := by
    simpa [Law.subst, ArithTemplates.prodPaddingLaw, ArithVar.input_subst_assign] using key
  exact eqFormula_of_padLaw (A.prod m U) (A.prod m W) (fun i => (xs i).pad hWU) xs
    (M := M + U) (e := e) key' (A.size_prod_le m U (hW.trans hWU))
    ((A.size_prod_le m W hW).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU m) _)))
    (A.depth_prod_le m U (hW.trans hWU)) (A.depth_prod_le m W hW)
    (fun i => ((xs i).size_pad hWU).le.trans (by have := hM i; omega))
    (fun i => (hM i).trans (Nat.le_add_right _ _)) (by omega)
    (fun i => ((xs i).depth_pad_le hWU).trans (max_le (he i) he1)) he he1 hD
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)

@[blueprint "aux:cert-congr-addof-resize"
  (statement := /-- \emph{Padding bridge for $\mathsf{Add}$.} Let $x,y$ be interfaces of
    widths $\le W$, where $1\le W\le U$, of size $\le M$ and depth $\le e$ ($e\ge1$), with
    $\mathsf{PTK}[D,s_x]\vdash_{\mathcal H}\mathrm{Can}(x)$,
    $\mathsf{PTK}[D,s_y]\vdash_{\mathcal H}\mathrm{Can}(y)$ and $D\ge d_0+e+4$. Then
    $\mathsf{PTK}[D,\ \pi(c_0U^{c_0}(M+2U),\ s_x+s_y+2(M+U+1))]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}\bigl(\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy),
    \mathsf{Add}_W(\mathrm{pad}_Wx,\mathrm{pad}_Wy)\bigr)$. For $W$ the larger of the two
    widths the right-hand side is $\mathsf{Add}(x,y)$ (\texttt{addPad}). -/)]
theorem eqFormula_addOf_resize {B₁ B₂ W U : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (hW : 1 ≤ W) (hWU : W ≤ U) (hB₁ : B₁ ≤ W) (hB₂ : B₂ ≤ W) {M e D sx sy : ℕ}
    (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e)
    (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) (hx : PTK.Derives hyps D sx x.canSeq)
    (hy : PTK.Derives hyps D sy y.canSeq) :
    PTK.Derives hyps D (padSize (A.c₀ * U ^ A.c₀ * (M + 2 * U)) (sx + sy + 2 * (M + U + 1)))
      ([] ⟹ [eqFormula (A.toArithTemplates.addOf (resize x U) (resize y U))
        (A.toArithTemplates.addOf (resize x W) (resize y W))]) := by
  have key : PTK.Derives hyps D _
      ([] ⟹ [eqFormula (A.toArithTemplates.addOf ((resize x W).pad hWU) ((resize y W).pad hWU))
        (A.toArithTemplates.addOf (resize x W) (resize y W))]) :=
    eqFormula_addOf_pad A hW hWU (resize x W) (resize y W) (M := M + W) (e := e)
      ((size_depth_resize_le x hB₁).1.trans (Nat.add_le_add_right hMx W))
      ((size_depth_resize_le y hB₂).1.trans (Nat.add_le_add_right hMy W))
      ((size_depth_resize_le x hB₁).2.trans (max_le hex he1))
      ((size_depth_resize_le y hB₂).2.trans (max_le hey he1)) he1 hD
      (hx.canSeq_pad hB₁ (by omega)) (hy.canSeq_pad hB₂ (by omega))
  have e₁ : (resize x W).pad hWU = resize x U := resize_resize x hB₁ U
  have e₂ : (resize y W).pad hWU = resize y U := resize_resize y hB₂ U
  rw [e₁, e₂] at key
  refine key.mono_bounds le_rfl (padSize_mono (Nat.mul_le_mul_left _ (by omega)) (by omega))

@[blueprint "aux:cert-congr-mulof-resize"
  (statement := /-- \emph{Padding bridge for $\mathsf{Mul}$.} Under the hypotheses of the
    padding bridge for $\mathsf{Add}$:
    $\mathsf{PTK}[D,\ \pi(c_0U^{c_0}(M+2U),\ s_x+s_y+2(M+U+1))]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}\bigl(\mathsf{Mul}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy),
    \mathsf{Mul}_W(\mathrm{pad}_Wx,\mathrm{pad}_Wy)\bigr)$. -/)]
theorem eqFormula_mulOf_resize {B₁ B₂ W U : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (hW : 1 ≤ W) (hWU : W ≤ U) (hB₁ : B₁ ≤ W) (hB₂ : B₂ ≤ W) {M e D sx sy : ℕ}
    (hMx : x.size ≤ M) (hMy : y.size ≤ M) (hex : x.depth ≤ e) (hey : y.depth ≤ e)
    (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) (hx : PTK.Derives hyps D sx x.canSeq)
    (hy : PTK.Derives hyps D sy y.canSeq) :
    PTK.Derives hyps D (padSize (A.c₀ * U ^ A.c₀ * (M + 2 * U)) (sx + sy + 2 * (M + U + 1)))
      ([] ⟹ [eqFormula (A.toArithTemplates.mulOf (resize x U) (resize y U))
        (A.toArithTemplates.mulOf (resize x W) (resize y W))]) := by
  have key : PTK.Derives hyps D _
      ([] ⟹ [eqFormula (A.toArithTemplates.mulOf ((resize x W).pad hWU) ((resize y W).pad hWU))
        (A.toArithTemplates.mulOf (resize x W) (resize y W))]) :=
    eqFormula_mulOf_pad A hW hWU (resize x W) (resize y W) (M := M + W) (e := e)
      ((size_depth_resize_le x hB₁).1.trans (Nat.add_le_add_right hMx W))
      ((size_depth_resize_le y hB₂).1.trans (Nat.add_le_add_right hMy W))
      ((size_depth_resize_le x hB₁).2.trans (max_le hex he1))
      ((size_depth_resize_le y hB₂).2.trans (max_le hey he1)) he1 hD
      (hx.canSeq_pad hB₁ (by omega)) (hy.canSeq_pad hB₂ (by omega))
  have e₁ : (resize x W).pad hWU = resize x U := resize_resize x hB₁ U
  have e₂ : (resize y W).pad hWU = resize y U := resize_resize y hB₂ U
  rw [e₁, e₂] at key
  refine key.mono_bounds le_rfl (padSize_mono (Nat.mul_le_mul_left _ (by omega)) (by omega))

@[blueprint "aux:cert-congr-sumof-resize"
  (statement := /-- \emph{Padding bridge for $\mathsf{Sum}_m$.} Let $x_0,\dots,x_{m-1}$ be
    interfaces of widths $\le W$, where $1\le W\le U$, of size $\le M$ and depth $\le e$
    ($e\ge1$), with $\mathsf{PTK}[D,t]\vdash_{\mathcal H}\mathrm{Can}(x_i)$ for all $i$ and
    $D\ge d_0+e+4$. Then
    $\mathsf{PTK}[D,\ \pi(c_0(m+U)^{c_0}(M+2U),\ m\,(t+M+U+1))]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}\bigl(\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x),
    \mathsf{Sum}_{m,W}(\mathrm{pad}_W\vec x)\bigr)$. For $W$ the common width of the
    encodings of a list the right-hand side is the encoding of the iterated sum. -/)]
theorem eqFormula_sumOf_resize {m W U : ℕ} {Bs : Fin m → ℕ} (x : ∀ i, Interface V (Bs i))
    (hW : 1 ≤ W) (hWU : W ≤ U) (hB : ∀ i, Bs i ≤ W) {M e D t : ℕ}
    (hM : ∀ i, (x i).size ≤ M) (he : ∀ i, (x i).depth ≤ e) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) (hcan : ∀ i, PTK.Derives hyps D t (x i).canSeq) :
    PTK.Derives hyps D
      (padSize (A.c₀ * (m + U) ^ A.c₀ * (M + 2 * U)) (m * (t + M + U + 1)))
      ([] ⟹ [eqFormula (A.toArithTemplates.sumOf fun i => resize (x i) U)
        (A.toArithTemplates.sumOf fun i => resize (x i) W)]) := by
  have key : PTK.Derives hyps D _
      ([] ⟹ [eqFormula (A.toArithTemplates.sumOf fun i => (resize (x i) W).pad hWU)
        (A.toArithTemplates.sumOf fun i => resize (x i) W)]) :=
    eqFormula_sumOf_pad A hW hWU (fun i => resize (x i) W) (M := M + W) (e := e)
      (t := fun _ => t + (M + W + 1))
      (fun i => (size_depth_resize_le (x i) (hB i)).1.trans (Nat.add_le_add_right (hM i) W))
      (by omega) (fun i => (size_depth_resize_le (x i) (hB i)).2.trans (max_le (he i) he1))
      he1 hD
      (fun i => ((hcan i).canSeq_pad (hB i) (by omega)).mono_bounds le_rfl
        (by have := hM i; omega))
  have e₁ : (fun i => (resize (x i) W).pad hWU) = fun i => resize (x i) U :=
    funext fun i => resize_resize (x i) (hB i) U
  rw [e₁] at key
  refine key.mono_bounds le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact padSize_mono (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

@[blueprint "aux:cert-congr-prodof-resize"
  (statement := /-- \emph{Padding bridge for $\mathsf{Prod}_m$.} Under the hypotheses of the
    padding bridge for $\mathsf{Sum}_m$:
    $\mathsf{PTK}[D,\ \pi(c_0(m+U)^{c_0}(M+2U),\ m\,(t+M+U+1))]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}\bigl(\mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x),
    \mathsf{Prod}_{m,W}(\mathrm{pad}_W\vec x)\bigr)$. -/)]
theorem eqFormula_prodOf_resize {m W U : ℕ} {Bs : Fin m → ℕ} (x : ∀ i, Interface V (Bs i))
    (hW : 1 ≤ W) (hWU : W ≤ U) (hB : ∀ i, Bs i ≤ W) {M e D t : ℕ}
    (hM : ∀ i, (x i).size ≤ M) (he : ∀ i, (x i).depth ≤ e) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) (hcan : ∀ i, PTK.Derives hyps D t (x i).canSeq) :
    PTK.Derives hyps D
      (padSize (A.c₀ * (m + U) ^ A.c₀ * (M + 2 * U)) (m * (t + M + U + 1)))
      ([] ⟹ [eqFormula (A.toArithTemplates.prodOf fun i => resize (x i) U)
        (A.toArithTemplates.prodOf fun i => resize (x i) W)]) := by
  have key : PTK.Derives hyps D _
      ([] ⟹ [eqFormula (A.toArithTemplates.prodOf fun i => (resize (x i) W).pad hWU)
        (A.toArithTemplates.prodOf fun i => resize (x i) W)]) :=
    eqFormula_prodOf_pad A hW hWU (fun i => resize (x i) W) (M := M + W) (e := e)
      (t := fun _ => t + (M + W + 1))
      (fun i => (size_depth_resize_le (x i) (hB i)).1.trans (Nat.add_le_add_right (hM i) W))
      (by omega) (fun i => (size_depth_resize_le (x i) (hB i)).2.trans (max_le (he i) he1))
      he1 hD
      (fun i => ((hcan i).canSeq_pad (hB i) (by omega)).mono_bounds le_rfl
        (by have := hM i; omega))
  have e₁ : (fun i => (resize (x i) W).pad hWU) = fun i => resize (x i) U :=
    funext fun i => resize_resize (x i) (hB i) U
  rw [e₁] at key
  refine key.mono_bounds le_rfl ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact padSize_mono (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

/-! ### Sizes and depths of the templates at padded operands -/

@[blueprint "aux:cert-congr-size-depth-family"
  (statement := /-- For a template $y$ of size $\le S$ and depth $\le d_0$ on $m$ inputs of
    width $U\ge1$ and interfaces $x_i$ of widths $\le U$, size $\le M$ and depth $\le e$
    ($e\ge1$): $|y[\mathrm{pad}_U\vec x]|\le S\,(M+U)$ and
    $\mathrm{dp}(y[\mathrm{pad}_U\vec x])\le d_0+e$. -/)]
theorem size_depth_subst_family {m U w : ℕ} (y : Interface (ArithVar m U) w)
    {Bs : Fin m → ℕ} (x : ∀ i, Interface V (Bs i)) (hU : 1 ≤ U) (hB : ∀ i, Bs i ≤ U)
    {M e S d₀ : ℕ} (hM : ∀ i, (x i).size ≤ M) (he : ∀ i, (x i).depth ≤ e) (he1 : 1 ≤ e)
    (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) :
    (y.subst (ArithVar.assign fun i => resize (x i) U)).size ≤ S * (M + U) ∧
      (y.subst (ArithVar.assign fun i => resize (x i) U)).depth ≤ d₀ + e := by
  have h1 := Interface.size_subst_le (ArithVar.size_assign_le (xs := fun i => resize (x i) U)
    (M := M + U) fun i =>
      (size_depth_resize_le (x i) (hB i)).1.trans (Nat.add_le_add_right (hM i) U))
    (by omega) y
  have h2 := Interface.depth_subst_le (ArithVar.depth_assign_le
    (xs := fun i => resize (x i) U) (e := e) fun i =>
      (size_depth_resize_le (x i) (hB i)).2.trans (max_le (he i) he1)) y
  exact ⟨h1.trans (Nat.mul_le_mul_right _ hS), h2.trans (Nat.add_le_add_right hd₀ e)⟩

@[blueprint "aux:cert-congr-size-depth-pair"
  (statement := /-- For a template $y$ of size $\le S$ and depth $\le d_0$ on two inputs of
    width $U\ge1$ and interfaces $x_1,x_2$ of widths $\le U$, size $\le M$ and depth $\le e$
    ($e\ge1$): $|y[\mathrm{pad}_Ux_1,\mathrm{pad}_Ux_2]|\le S\,(M+U)$ and
    $\mathrm{dp}(y[\mathrm{pad}_Ux_1,\mathrm{pad}_Ux_2])\le d_0+e$. -/)]
theorem size_depth_subst_pair {U w B₁ B₂ : ℕ} (y : Interface (ArithVar 2 U) w)
    (x₁ : Interface V B₁) (x₂ : Interface V B₂) (hU : 1 ≤ U) (hB₁ : B₁ ≤ U) (hB₂ : B₂ ≤ U)
    {M e S d₀ : ℕ} (hM₁ : x₁.size ≤ M) (hM₂ : x₂.size ≤ M) (he₁ : x₁.depth ≤ e)
    (he₂ : x₂.depth ≤ e) (he1 : 1 ≤ e) (hS : y.size ≤ S) (hd₀ : y.depth ≤ d₀) :
    (y.subst (ArithVar.assign ![resize x₁ U, resize x₂ U])).size ≤ S * (M + U) ∧
      (y.subst (ArithVar.assign ![resize x₁ U, resize x₂ U])).depth ≤ d₀ + e := by
  have h1 := Interface.size_subst_le (ArithVar.size_assign_le
    (xs := ![resize x₁ U, resize x₂ U]) (M := M + U)
    (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁ hB₁).1.trans (Nat.add_le_add_right hM₁ U),
      (size_depth_resize_le x₂ hB₂).1.trans (Nat.add_le_add_right hM₂ U)⟩)) (by omega) y
  have h2 := Interface.depth_subst_le (ArithVar.depth_assign_le
    (xs := ![resize x₁ U, resize x₂ U]) (e := e)
    (Fin.forall_fin_two.2 ⟨(size_depth_resize_le x₁ hB₁).2.trans (max_le he₁ he1),
      (size_depth_resize_le x₂ hB₂).2.trans (max_le he₂ he1)⟩)) y
  exact ⟨h1.trans (Nat.mul_le_mul_right _ hS), h2.trans (Nat.add_le_add_right hd₀ e)⟩

/-! ### The bridge: from the common width to the two widths of the encodings -/

@[blueprint "aux:cert-congr-bridge"
  (statement := /-- \emph{Bridge.} Let $Z,X,X',Z'$ be interfaces of size $\le N$ and depth
    $\le e$ ($e\ge1$), $d\ge e+4$, and
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(X,Z)$,
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(X,X')$,
    $\mathsf{PTK}[d,s_3]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(X',Z')$. Then
    $\mathsf{PTK}[d,\ s_1+s_2+s_3+25286\,(N+1)^3+12|\Gamma|]\vdash_{\mathcal H}
    \Gamma\Rightarrow\mathrm{Eq}(Z,Z')$ (symmetry and two transitivities). -/)]
theorem eqFormula_bridge {B₁ B₂ B₃ B₄ : ℕ} {Z : Interface V B₁} {X : Interface V B₂}
    {X' : Interface V B₃} {Z' : Interface V B₄} {N e : ℕ}
    (h₁ : PTK.Derives hyps d s₁ ([] ⟹ [eqFormula X Z]))
    (h₂ : PTK.Derives hyps d s₂ (Γ ⟹ [eqFormula X X']))
    (h₃ : PTK.Derives hyps d s₃ ([] ⟹ [eqFormula X' Z']))
    (hZ : Z.size ≤ N) (hX : X.size ≤ N) (hX' : X'.size ≤ N) (hZ' : Z'.size ≤ N)
    (hZd : Z.depth ≤ e) (hXd : X.depth ≤ e) (hXd' : X'.depth ≤ e) (hZd' : Z'.depth ≤ e)
    (he1 : 1 ≤ e) (hd : e + 4 ≤ d) :
    PTK.Derives hyps d (s₁ + s₂ + s₃ + 25286 * (N + 1) ^ 3 + 12 * Formula.sizeList Γ)
      (Γ ⟹ [eqFormula Z Z']) := by
  have hΓ := h₂.depth_le
  have a := eqFormula_symm_of h₁ (by omega)
  have ad := a.depth_le
  have cd := h₃.depth_le
  have a' := a.weaken_le (Γ' := Γ) (Δ' := [eqFormula Z X])
    (L := Formula.sizeList Γ + (eqFormula Z X).size + 1) (List.nil_subset _)
    (List.Subset.refl _) (by seq_arith) (by seq_arith)
  have c' := h₃.weaken_le (Γ' := Γ) (Δ' := [eqFormula X' Z'])
    (L := Formula.sizeList Γ + (eqFormula X' Z').size + 1) (List.nil_subset _)
    (List.Subset.refl _) (by seq_arith) (by seq_arith)
  have t₁ := eqFormula_trans_of a' h₂ (by omega)
  have t₂ := eqFormula_trans_of t₁ c' (by omega)
  refine t₂.mono_bounds le_rfl ?_
  have k1 : (X.size + Z.size + 1) ^ 3 ≤ 8 * (N + 1) ^ 3 := by
    calc (X.size + Z.size + 1) ^ 3 ≤ (2 * (N + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (N + 1) ^ 3 := by ring
  have k2 : (Z.size + X.size + X'.size + 1) ^ 3 ≤ 27 * (N + 1) ^ 3 := by
    calc (Z.size + X.size + X'.size + 1) ^ 3 ≤ (3 * (N + 1)) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
      _ = 27 * (N + 1) ^ 3 := by ring
  have k3 : (Z.size + X'.size + Z'.size + 1) ^ 3 ≤ 27 * (N + 1) ^ 3 := by
    calc (Z.size + X'.size + Z'.size + 1) ^ 3 ≤ (3 * (N + 1)) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
      _ = 27 * (N + 1) ^ 3 := by ring
  have hq : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hc : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have k4 : (eqFormula Z X).size ≤ 12 * (N + 1) ^ 2 := by
    calc (eqFormula Z X).size ≤ 3 * (Z.size + X.size + 1) ^ 2 := size_eqFormula_le Z X
      _ ≤ 3 * (2 * (N + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 12 * (N + 1) ^ 2 := by ring
  have k5 : (eqFormula X' Z').size ≤ 12 * (N + 1) ^ 2 := by
    calc (eqFormula X' Z').size ≤ 3 * (X'.size + Z'.size + 1) ^ 2 := size_eqFormula_le X' Z'
      _ ≤ 3 * (2 * (N + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 12 * (N + 1) ^ 2 := by ring
  simp only [Formula.sizeList_nil, Nat.mul_zero, Nat.add_zero]
  omega

/-! ### The final size bound -/

@[blueprint "aux:cert-congr-total-le"
  (statement := /-- \emph{The size of the congruence derivation.} Let $1\le T\le R$,
    $U\le T$, $S\,T\le R$, $g\le54R^3$, $s\le137R^3$ and $t_1,t_2\le8R^2$. Then
    $\pi(S(T+2U),t_1)+\gamma(S,T+U,g,s+69(2T+1)^2+3g)+\pi(S(T+2U),t_2)
    +25286\,(S(T+U)+1)^3+12g\le5\cdot10^{14}R^{27}$. -/)]
theorem total_le {S T U g s t₁ t₂ R : ℕ} (hT1 : 1 ≤ T) (hT : T ≤ R) (hU : U ≤ T)
    (hSR : S * T ≤ R) (hg : g ≤ 54 * R ^ 3) (hs : s ≤ 137 * R ^ 3) (ht₁ : t₁ ≤ 8 * R ^ 2)
    (ht₂ : t₂ ≤ 8 * R ^ 2) :
    padSize (S * (T + 2 * U)) t₁ +
        congrSize S (T + U) g (s + 69 * (2 * T + 1) ^ 2 + 3 * g) +
        padSize (S * (T + 2 * U)) t₂ + 25286 * (S * (T + U) + 1) ^ 3 + 12 * g ≤
      5 * 10 ^ 14 * R ^ 27 := by
  have hR : 1 ≤ R := hT1.trans hT
  have hS : S ≤ 1 * R ^ 1 := by
    rw [Nat.one_mul, pow_one]
    exact (Nat.le_mul_of_pos_right S hT1).trans hSR
  have hP : S * (T + 2 * U) ≤ 3 * R ^ 1 := by
    calc S * (T + 2 * U) ≤ S * (3 * T) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (S * T) := by ring
      _ ≤ 3 * R ^ 1 := by rw [pow_one]; exact Nat.mul_le_mul_left _ hSR
  have hN : S * (T + U) ≤ 2 * R ^ 1 := by
    calc S * (T + U) ≤ S * (2 * T) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (S * T) := by ring
      _ ≤ 2 * R ^ 1 := by rw [pow_one]; exact Nat.mul_le_mul_left _ hSR
  have hTU : T + U ≤ 2 * R ^ 1 := by rw [pow_one]; omega
  have h2T : 2 * T + 1 ≤ 3 * R ^ 1 := by rw [pow_one]; omega
  have hg1 : g + 1 ≤ 55 * R ^ 3 :=
    mb_mono hR (mb_add hR hg (mb_const 1 R)) (by norm_num) (by decide)
  have hs' : s + 69 * (2 * T + 1) ^ 2 + 3 * g ≤ 920 * R ^ 3 :=
    mb_mono hR (mb_add hR (mb_add hR hs (mb_mul (mb_const 69 R) (mb_pow h2T 2)))
      (mb_mul (mb_const 3 R) hg)) (by norm_num) (by decide)
  have hc : congrSize S (T + U) g (s + 69 * (2 * T + 1) ^ 2 + 3 * g) ≤
      494748672009308 * R ^ 27 :=
    mb_mono hR (mb_mul (mb_mul (mb_const 2 R) hN)
      (mb_add hR (mb_add hR
        (mb_mul (mb_const 2 R) (mb_add hR (mb_mul hS hs')
          (mb_mul (mb_mul (mb_const 3840 R) (mb_pow hS 6)) (mb_pow (mb_mul hTU hg1) 5))))
        (mb_mul (mb_const 8 R) (mb_add hR (mb_mul (mb_const 2 R) hN) hg)))
        (mb_const 23 R))) (by norm_num) (by decide)
  have hp : ∀ t, t ≤ 8 * R ^ 2 → padSize (S * (T + 2 * U)) t ≤ 558 * R ^ 3 := fun t ht =>
    mb_mono hR (mb_mul (mb_mul (mb_const 2 R) hP)
      (mb_add hR (mb_add hR (mb_mul (mb_const 2 R) ht) (mb_mul (mb_const 18 R) hP))
        (mb_const 23 R))) (by norm_num) (by decide)
  have hb : 25286 * (S * (T + U) + 1) ^ 3 ≤ 682722 * R ^ 3 :=
    mb_mono hR (mb_mul (mb_const 25286 R) (mb_pow (mb_add hR hN (mb_const 1 R)) 3))
      (by norm_num) (by decide)
  have hg12 : 12 * g ≤ 648 * R ^ 3 :=
    mb_mono hR (mb_mul (mb_const 12 R) hg) (by norm_num) (by decide)
  exact mb_mono hR (mb_add hR (mb_add hR (mb_add hR (mb_add hR (hp t₁ ht₁) hc) (hp t₂ ht₂)) hb)
    hg12) (by norm_num) (by decide)

/-- The size bound of the compiled congruence axioms and of the three bridging facts for
encodings: `T` bounds the sizes of the encodings of the operands, their number and the sizes
of the derivations of their canonicality sequents. -/
@[blueprint "def:cert-congr-bound"
  (statement := /-- $\beta'(c_0,T):=5\cdot10^{14}\,\bigl(c_0\,(2T)^{c_0}\,T\bigr)^{27}$: if
    the encodings of the operands of an operation have size $\le T$, their number is $\le T$
    and their canonicality sequents have derivations of size $\le T$, then the congruence of
    the operation and the equality of its encoding with the template at a larger width
    $U\le T$ have derivations of size $\le\beta'(c_0,T)$. -/)]
def bound (c₀ T : ℕ) : ℕ := 5 * 10 ^ 14 * (c₀ * (2 * T) ^ c₀ * T) ^ 27

/-- The constant `K` of the final bound `K * cost ^ K`, for the constants `c₀` of the package
and `Q` of the operands. -/
@[blueprint "def:cert-congr-const"
  (statement := /-- $\kappa(c_0,Q):=\max\bigl(5\cdot10^{14}\,(c_0\,2^{c_0}Q^{c_0+1})^{27},\
    27\,Q\,(c_0+1)\bigr)$: for $T=Q\,n^Q$ with $n\ge1$,
    $\beta'(c_0,T)\le\kappa(c_0,Q)\,n^{\kappa(c_0,Q)}$. -/)]
def constK (c₀ Q : ℕ) : ℕ :=
  max (5 * 10 ^ 14 * (c₀ * 2 ^ c₀ * Q ^ (c₀ + 1)) ^ 27) (Q * (c₀ + 1) * 27)

@[blueprint "aux:cert-congr-bound-le"
  (statement := /-- For $n\ge1$: $\beta'(c_0,Q\,n^Q)\le\kappa(c_0,Q)\,n^{\kappa(c_0,Q)}$. -/)]
theorem bound_le (c₀ Q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    bound c₀ (Q * n ^ Q) ≤ constK c₀ Q * n ^ constK c₀ Q := by
  have h : c₀ * (2 * (Q * n ^ Q)) ^ c₀ * (Q * n ^ Q) =
      c₀ * 2 ^ c₀ * Q ^ (c₀ + 1) * n ^ (Q * (c₀ + 1)) := by
    ring
  rw [bound, h, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hn (le_max_right _ _))

@[blueprint "aux:cert-congr-one-le-c0"
  (statement := /-- The size constant of an arithmetic package is at least $1$ (the template
    $\mathsf{Add}_1$ is not empty). -/)]
theorem one_le_c₀ : 1 ≤ A.c₀ := by
  have h1 := EncSize.one_le_size (A.add 1)
  have h2 := A.size_add_le 1 le_rfl
  simp only [one_pow, mul_one] at h2
  omega

/-! ### Operands: bounded, provably canonical interfaces -/

/-- `Operand hyps T e D x`: the interface `x` has size at most `T` and depth at most `e`, and
its canonicality sequent has a derivation from `hyps` of depth `D` and size `T`. -/
@[blueprint "def:cert-congr-operand"
  (statement := /-- An interface $x$ is an \emph{operand with the bounds $(T,e,D)$} (over
    hypotheses $\mathcal H$) if $|x|\le T$, $\mathrm{dp}(x)\le e$ and
    $\mathsf{PTK}[D,T]\vdash_{\mathcal H}\mathrm{Can}(x)$. The encodings of the expressions
    of operation depth $\le k$ and size $\le n$ are operands with the bounds
    $(Q\,n^Q,\ 3+k(d_0+2),\ D)$ for every $D\ge3+k(d_0+2)$ (\texttt{exists\_operand}). -/)]
def Operand (hyps : Set (Sequent V)) (T e D : ℕ) {B : ℕ} (x : Interface V B) : Prop :=
  x.size ≤ T ∧ x.depth ≤ e ∧ PTK.Derives hyps D T x.canSeq

@[blueprint "aux:cert-congr-operand-width"
  (statement := /-- A $B$-interface that is an operand with the bounds $(T,e,D)$ has
    $B+1\le T$. -/)]
theorem Operand.width_le {x : Interface V B} {T e D : ℕ} (h : Operand hyps T e D x) :
    B + 1 ≤ T :=
  x.width_lt_size.trans h.1

@[blueprint "aux:cert-congr-operand-mono"
  (statement := /-- An operand with the bounds $(T,e,D)$ is an operand with the bounds
    $(T',e',D')$ for $T\le T'$, $e\le e'$, $D\le D'$. -/)]
theorem Operand.mono {x : Interface V B} {T T' e e' D D' : ℕ} (h : Operand hyps T e D x)
    (hT : T ≤ T') (he : e ≤ e') (hD : D ≤ D') : Operand hyps T' e' D' x :=
  ⟨h.1.trans hT, h.2.1.trans he, h.2.2.mono_bounds hD hT⟩

@[blueprint "aux:cert-congr-operand-resize"
  (statement := /-- If the $B$-interface $x$ is an operand with the bounds $(T,e,D)$,
    $B\le U$ and $e,D\ge1$, then $\mathrm{pad}_U(x)$ is an operand with the bounds
    $(2T+U+1,e,D)$. -/)]
theorem Operand.resize {x : Interface V B} {T e D U : ℕ} (h : Operand hyps T e D x)
    (hBU : B ≤ U) (he1 : 1 ≤ e) (hD : 1 ≤ D) :
    Operand hyps (2 * T + U + 1) e D (Cert.resize x U) :=
  ⟨(size_depth_resize_le x hBU).1.trans (by have := h.1; omega),
    (size_depth_resize_le x hBU).2.trans (max_le h.2.1 he1),
    (h.2.2.canSeq_pad hBU hD).mono_bounds le_rfl (by have := h.1; omega)⟩

@[blueprint "aux:cert-congr-exists-operand"
  (statement := /-- \emph{The encodings are operands.} For every arithmetic package and
    every $c$ there is $Q\ge1$ such that for every expression $a$ with
    $\mathrm{od}(a)\le k\le c$ and $|a|\le n$ and every $D\ge3+k(d_0+2)$: the encoding
    $[\![a]\!]$ is an operand with the bounds $(Q\,n^Q,\ 3+k(d_0+2),\ D)$, without
    hypotheses. ($Q$ is the larger of the constants of the size bound of the encodings and
    of their canonicality.) -/)]
theorem exists_operand (c : ℕ) : ∃ Q : ℕ, 1 ≤ Q ∧ ∀ (V : Type u) (a : Expr V) (k n D : ℕ),
    a.opDepth ≤ k → k ≤ c → a.size ≤ n → 3 + k * (A.d₀ + 2) ≤ D →
    Operand (∅ : Set (Sequent V)) (Q * n ^ Q) (3 + k * (A.d₀ + 2)) D
      (enc A.toArithTemplates a).2 := by
  obtain ⟨K₀, hK₀⟩ := size_enc_le A c
  obtain ⟨K₁, hK₁⟩ := Can.exists_bound A c
  refine ⟨max (max K₀ K₁) 1, le_max_right _ _, fun V a k n D hak hkc han hD => ?_⟩
  have hn1 : 1 ≤ n := (Expr.size_pos a).trans_le han
  have hmul := Nat.mul_le_mul_right (A.d₀ + 2) hak
  refine ⟨(hK₀ V a (hak.trans hkc)).trans
    (Can.poly_mono (le_max_of_le_left (le_max_left _ _)) han hn1),
    (depth_enc_le A a).trans (by omega), ?_⟩
  exact (hK₁ V a (hak.trans hkc)).mono_bounds (by omega)
    (Can.poly_mono (le_max_of_le_left (le_max_right _ _)) han hn1)

/-! ### The two chains -/

@[blueprint "aux:cert-congr-chain"
  (statement := /-- \emph{The congruence chain.} Let $Z,X,X',Z'$ be interfaces of size
    $\le S(T+U)$ and depth $\le d_0+e$ ($e\ge1$, $D\ge d_0+e+4$) with derivations of
    $\Rightarrow\mathrm{Eq}(X,Z)$ of size $\pi(S(T+2U),t_1)$, of
    $\Gamma\Rightarrow\mathrm{Eq}(X,X')$ of size
    $\gamma(S,T+U,|\Gamma|,s+69(2T+1)^2+3|\Gamma|)$ and of $\Rightarrow\mathrm{Eq}(X',Z')$
    of size $\pi(S(T+2U),t_2)$. If $c_0\ge1$, $1\le T$, $U\le T$, $S\le c_0(2T)^{c_0}$,
    $|\Gamma|\le54T^3$, $s\le137T^3$ and $t_1,t_2\le8T^2$, then
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(Z,Z')$. -/)]
theorem congr_chain {B₁ B₂ B₃ B₄ : ℕ} {Z : Interface V B₁} {X : Interface V B₂}
    {X' : Interface V B₃} {Z' : Interface V B₄} {c₀ d₀ S T U t₁ t₂ e D : ℕ}
    (p₁ : PTK.Derives hyps D (padSize (S * (T + 2 * U)) t₁) ([] ⟹ [eqFormula X Z]))
    (c : PTK.Derives hyps D
      (congrSize S (T + U) (Formula.sizeList Γ)
        (s + 69 * (2 * T + 1) ^ 2 + 3 * Formula.sizeList Γ)) (Γ ⟹ [eqFormula X X']))
    (p₂ : PTK.Derives hyps D (padSize (S * (T + 2 * U)) t₂) ([] ⟹ [eqFormula X' Z']))
    (hZ : Z.size ≤ S * (T + U) ∧ Z.depth ≤ d₀ + e)
    (hX : X.size ≤ S * (T + U) ∧ X.depth ≤ d₀ + e)
    (hX' : X'.size ≤ S * (T + U) ∧ X'.depth ≤ d₀ + e)
    (hZ' : Z'.size ≤ S * (T + U) ∧ Z'.depth ≤ d₀ + e)
    (he1 : 1 ≤ e) (hD : d₀ + e + 4 ≤ D) (hc₀ : 1 ≤ c₀) (hT1 : 1 ≤ T) (hU : U ≤ T)
    (hS : S ≤ c₀ * (2 * T) ^ c₀) (hg : Formula.sizeList Γ ≤ 54 * T ^ 3)
    (hs : s ≤ 137 * T ^ 3) (ht₁ : t₁ ≤ 8 * T ^ 2) (ht₂ : t₂ ≤ 8 * T ^ 2) :
    PTK.Derives hyps D (bound c₀ T) (Γ ⟹ [eqFormula Z Z']) := by
  have hS1 : 1 ≤ c₀ * (2 * T) ^ c₀ :=
    Nat.mul_le_mul hc₀ (Nat.one_le_pow _ _ (by omega))
  have hTR : T ≤ c₀ * (2 * T) ^ c₀ * T := Nat.le_mul_of_pos_left T hS1
  refine (eqFormula_bridge p₁ c p₂ hZ.1 hX.1 hX'.1 hZ'.1 hZ.2 hX.2 hX'.2 hZ'.2 (by omega)
    hD).mono_bounds le_rfl ?_
  rw [bound]
  exact total_le hT1 hTR hU (Nat.mul_le_mul_right T hS)
    (hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 3)))
    (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 3)))
    (ht₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 2)))
    (ht₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 2)))

@[blueprint "aux:cert-congr-resize-chain"
  (statement := /-- \emph{The change-of-width chain.} Let $Z,X$ be interfaces of size
    $\le S(T+U)$ and depth $\le d_0+e$ ($e\ge1$, $D\ge d_0+e+4$) with a derivation of
    $\Rightarrow\mathrm{Eq}(X,Z)$ of size $\pi(S(T+2U),t_1)$. If $c_0\ge1$, $1\le T$,
    $U\le T$, $S\le c_0(2T)^{c_0}$ and $t_1\le8T^2$, then
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}(Z,X)$. -/)]
theorem resize_chain {B₁ B₂ : ℕ} {Z : Interface V B₁} {X : Interface V B₂}
    {c₀ d₀ S T U t₁ e D : ℕ}
    (p₁ : PTK.Derives hyps D (padSize (S * (T + 2 * U)) t₁) ([] ⟹ [eqFormula X Z]))
    (hZ : Z.size ≤ S * (T + U) ∧ Z.depth ≤ d₀ + e)
    (hX : X.size ≤ S * (T + U) ∧ X.depth ≤ d₀ + e)
    (he1 : 1 ≤ e) (hD : d₀ + e + 4 ≤ D) (hc₀ : 1 ≤ c₀) (hT1 : 1 ≤ T) (hU : U ≤ T)
    (hS : S ≤ c₀ * (2 * T) ^ c₀) (ht₁ : t₁ ≤ 8 * T ^ 2) :
    PTK.Derives hyps D (bound c₀ T) ([] ⟹ [eqFormula Z X]) := by
  have hS1 : 1 ≤ c₀ * (2 * T) ^ c₀ :=
    Nat.mul_le_mul hc₀ (Nat.one_le_pow _ _ (by omega))
  have hTR : T ≤ c₀ * (2 * T) ^ c₀ * T := Nat.le_mul_of_pos_left T hS1
  refine (eqFormula_symm_of p₁ (by omega)).mono_bounds le_rfl ?_
  have k1 : (X.size + Z.size + 1) ^ 3 ≤ 8 * (S * (T + U) + 1) ^ 3 := by
    calc (X.size + Z.size + 1) ^ 3 ≤ (2 * (S * (T + U) + 1)) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (S * (T + U) + 1) ^ 3 := by ring
  have tot := total_le (g := 0) (s := 0) (t₂ := 0) hT1 hTR hU (Nat.mul_le_mul_right T hS)
    (Nat.zero_le _) (Nat.zero_le _)
    (ht₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTR 2))) (Nat.zero_le _)
  rw [bound]
  refine le_trans ?_ tot
  clear tot
  rw [Formula.sizeList_nil]
  omega

/-! ### Congruence of the operations of the encoding, and change of width (API)

For operands of arbitrary widths that are provably canonical (`Congr.Operand`), with the
single size bound `Congr.bound A.c₀ T`. -/

@[blueprint "aux:cert-congr-addpad-congr"
  (statement := /-- \emph{Congruence of $\mathsf{Add}$ for operands of different widths.}
    Let $x,y,x',y'$ be operands with the bounds $(T,e,D)$, of arbitrary widths with
    $\max(B_x,B_y)\ge1$ and $\max(B_{x'},B_{y'})\ge1$, $e\ge1$, $D\ge d_0+e+4$, and let
    $\mathsf{PTK}[D,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x,x')$ and
    $\mathsf{PTK}[D,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(y,y')$ with
    $s\le137T^3$ and $|\Gamma|\le54T^3$. Then
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(\mathsf{Add}(x,y),\mathsf{Add}(x',y'))$, where each sum pads its operands
    to their larger width. -/)]
theorem eqFormula_addPad_congr {B₁ B₂ B₁' B₂' : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (x' : Interface V B₁') (y' : Interface V B₂') (Γ : List (Formula V)) {T e D : ℕ}
    (hW : 1 ≤ max B₁ B₂) (hW' : 1 ≤ max B₁' B₂')
    (hx : Operand hyps T e D x) (hy : Operand hyps T e D y)
    (hx' : Operand hyps T e D x') (hy' : Operand hyps T e D y')
    (h₁ : PTK.Derives hyps D s (Γ ⟹ [eqFormula x x']))
    (h₂ : PTK.Derives hyps D s (Γ ⟹ [eqFormula y y']))
    (hs : s ≤ 137 * T ^ 3) (hg : Formula.sizeList Γ ≤ 54 * T ^ 3) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      (Γ ⟹ [eqFormula (A.toArithTemplates.addPad x y) (A.toArithTemplates.addPad x' y')]) := by
  have wx := hx.width_le
  have wy := hy.width_le
  have wx' := hx'.width_le
  have wy' := hy'.width_le
  have hT1 : 1 ≤ T := by omega
  have hWU : max B₁ B₂ ≤ max (max B₁ B₂) (max B₁' B₂') := le_max_left _ _
  have hWU' : max B₁' B₂' ≤ max (max B₁ B₂) (max B₁' B₂') := le_max_right _ _
  have hUT : max (max B₁ B₂) (max B₁' B₂') ≤ T := by omega
  have hU1 : 1 ≤ max (max B₁ B₂) (max B₁' B₂') := hW.trans hWU
  have p₁ := eqFormula_addOf_resize A x y hW hWU (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1 hD hx.2.2 hy.2.2
  have p₂ := eqFormula_addOf_resize A x' y' hW' hWU' (le_max_left _ _) (le_max_right _ _)
    hx'.1 hy'.1 hx'.2.1 hy'.2.1 he1 hD hx'.2.2 hy'.2.2
  have c := eqFormula_addOf_congr A x y x' y' hU1 (by omega) (by omega) (by omega) (by omega)
    Γ h₁ h₂ hx.1 hy.1 hx'.1 hy'.1 hx.2.1 hy.2.1 hx'.2.1 hy'.2.1 he1 le_rfl hD
  have hSU := A.size_add_le _ hU1
  have hdU := A.depth_add_le _ hU1
  have hZ := size_depth_subst_pair (A.add _) x y hW (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1
    ((A.size_add_le _ hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_add_le _ hW)
  have hZ' := size_depth_subst_pair (A.add _) x' y' hW' (le_max_left _ _) (le_max_right _ _)
    hx'.1 hy'.1 hx'.2.1 hy'.2.1 he1
    ((A.size_add_le _ hW').trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU' _)))
    (A.depth_add_le _ hW')
  have ht : T + T + 2 * (T + max (max B₁ B₂) (max B₁' B₂') + 1) ≤ 8 * T ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) T
    omega
  exact congr_chain p₁ c p₂ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_pair (A.add _) x y hU1 (by omega) (by omega) hx.1 hy.1 hx.2.1 hy.2.1
      he1 hSU hdU)
    (size_depth_subst_pair (A.add _) x' y' hU1 (by omega) (by omega) hx'.1 hy'.1 hx'.2.1
      hy'.2.1 he1 hSU hdU)
    ⟨hZ'.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ'.2⟩ he1 hD (one_le_c₀ A) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg hs ht ht

@[blueprint "aux:cert-congr-mulpad-congr"
  (statement := /-- \emph{Congruence of $\mathsf{Mul}$ for operands of different widths.}
    Under the hypotheses of the congruence of $\mathsf{Add}$:
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow
    \mathrm{Eq}(\mathsf{Mul}(x,y),\mathsf{Mul}(x',y'))$. -/)]
theorem eqFormula_mulPad_congr {B₁ B₂ B₁' B₂' : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    (x' : Interface V B₁') (y' : Interface V B₂') (Γ : List (Formula V)) {T e D : ℕ}
    (hW : 1 ≤ max B₁ B₂) (hW' : 1 ≤ max B₁' B₂')
    (hx : Operand hyps T e D x) (hy : Operand hyps T e D y)
    (hx' : Operand hyps T e D x') (hy' : Operand hyps T e D y')
    (h₁ : PTK.Derives hyps D s (Γ ⟹ [eqFormula x x']))
    (h₂ : PTK.Derives hyps D s (Γ ⟹ [eqFormula y y']))
    (hs : s ≤ 137 * T ^ 3) (hg : Formula.sizeList Γ ≤ 54 * T ^ 3) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      (Γ ⟹ [eqFormula (A.toArithTemplates.mulPad x y) (A.toArithTemplates.mulPad x' y')]) := by
  have wx := hx.width_le
  have wy := hy.width_le
  have wx' := hx'.width_le
  have wy' := hy'.width_le
  have hT1 : 1 ≤ T := by omega
  have hWU : max B₁ B₂ ≤ max (max B₁ B₂) (max B₁' B₂') := le_max_left _ _
  have hWU' : max B₁' B₂' ≤ max (max B₁ B₂) (max B₁' B₂') := le_max_right _ _
  have hUT : max (max B₁ B₂) (max B₁' B₂') ≤ T := by omega
  have hU1 : 1 ≤ max (max B₁ B₂) (max B₁' B₂') := hW.trans hWU
  have p₁ := eqFormula_mulOf_resize A x y hW hWU (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1 hD hx.2.2 hy.2.2
  have p₂ := eqFormula_mulOf_resize A x' y' hW' hWU' (le_max_left _ _) (le_max_right _ _)
    hx'.1 hy'.1 hx'.2.1 hy'.2.1 he1 hD hx'.2.2 hy'.2.2
  have c := eqFormula_mulOf_congr A x y x' y' hU1 (by omega) (by omega) (by omega) (by omega)
    Γ h₁ h₂ hx.1 hy.1 hx'.1 hy'.1 hx.2.1 hy.2.1 hx'.2.1 hy'.2.1 he1 le_rfl hD
  have hSU := A.size_mul_le _ hU1
  have hdU := A.depth_mul_le _ hU1
  have hZ := size_depth_subst_pair (A.mul _) x y hW (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1
    ((A.size_mul_le _ hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_mul_le _ hW)
  have hZ' := size_depth_subst_pair (A.mul _) x' y' hW' (le_max_left _ _) (le_max_right _ _)
    hx'.1 hy'.1 hx'.2.1 hy'.2.1 he1
    ((A.size_mul_le _ hW').trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU' _)))
    (A.depth_mul_le _ hW')
  have ht : T + T + 2 * (T + max (max B₁ B₂) (max B₁' B₂') + 1) ≤ 8 * T ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) T
    omega
  exact congr_chain p₁ c p₂ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_pair (A.mul _) x y hU1 (by omega) (by omega) hx.1 hy.1 hx.2.1 hy.2.1
      he1 hSU hdU)
    (size_depth_subst_pair (A.mul _) x' y' hU1 (by omega) (by omega) hx'.1 hy'.1 hx'.2.1
      hy'.2.1 he1 hSU hdU)
    ⟨hZ'.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ'.2⟩ he1 hD (one_le_c₀ A) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg hs ht ht

@[blueprint "aux:cert-congr-addpad-resize"
  (statement := /-- \emph{$\mathsf{Add}$ at any larger width.} Let $x,y$ be operands with
    the bounds $(T,e,D)$ of widths $B_x,B_y$ with $1\le\max(B_x,B_y)\le U\le T$, $e\ge1$
    and $D\ge d_0+e+4$. Then
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Add}(x,y),\mathsf{Add}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)\bigr)$. -/)]
theorem eqFormula_addPad_resize {B₁ B₂ U : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    {T e D : ℕ} (hW : 1 ≤ max B₁ B₂) (hWU : max B₁ B₂ ≤ U) (hUT : U ≤ T)
    (hx : Operand hyps T e D x) (hy : Operand hyps T e D y) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.addPad x y)
        (A.toArithTemplates.addOf (resize x U) (resize y U))]) := by
  have hT1 : 1 ≤ T := by omega
  have hU1 : 1 ≤ U := hW.trans hWU
  have p₁ := eqFormula_addOf_resize A x y hW hWU (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1 hD hx.2.2 hy.2.2
  have hZ := size_depth_subst_pair (A.add _) x y hW (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1
    ((A.size_add_le _ hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_add_le _ hW)
  have ht : T + T + 2 * (T + U + 1) ≤ 8 * T ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) T
    omega
  exact resize_chain p₁ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_pair (A.add _) x y hU1 (by omega) (by omega) hx.1 hy.1 hx.2.1 hy.2.1
      he1 (A.size_add_le _ hU1) (A.depth_add_le _ hU1))
    he1 hD (one_le_c₀ A) hT1 hUT (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ht

@[blueprint "aux:cert-congr-mulpad-resize"
  (statement := /-- \emph{$\mathsf{Mul}$ at any larger width.} Under the hypotheses of the
    lemma on $\mathsf{Add}$:
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Mul}(x,y),\mathsf{Mul}_U(\mathrm{pad}_Ux,\mathrm{pad}_Uy)\bigr)$. -/)]
theorem eqFormula_mulPad_resize {B₁ B₂ U : ℕ} (x : Interface V B₁) (y : Interface V B₂)
    {T e D : ℕ} (hW : 1 ≤ max B₁ B₂) (hWU : max B₁ B₂ ≤ U) (hUT : U ≤ T)
    (hx : Operand hyps T e D x) (hy : Operand hyps T e D y) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (A.toArithTemplates.mulPad x y)
        (A.toArithTemplates.mulOf (resize x U) (resize y U))]) := by
  have hT1 : 1 ≤ T := by omega
  have hU1 : 1 ≤ U := hW.trans hWU
  have p₁ := eqFormula_mulOf_resize A x y hW hWU (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1 hD hx.2.2 hy.2.2
  have hZ := size_depth_subst_pair (A.mul _) x y hW (le_max_left _ _) (le_max_right _ _) hx.1
    hy.1 hx.2.1 hy.2.1 he1
    ((A.size_mul_le _ hW).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hWU _)))
    (A.depth_mul_le _ hW)
  have ht : T + T + 2 * (T + U + 1) ≤ 8 * T ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by norm_num) T
    omega
  exact resize_chain p₁ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_pair (A.mul _) x y hU1 (by omega) (by omega) hx.1 hy.1 hx.2.1 hy.2.1
      he1 (A.size_mul_le _ hU1) (A.depth_mul_le _ hU1))
    he1 hD (one_le_c₀ A) hT1 hUT (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ht

@[blueprint "aux:cert-congr-sumof-cast"
  (statement := /-- The congruence of $\mathsf{Sum}_{m,U}$ for two families indexed by
    $m$ and by $m'$ with $m=m'$ (the form needed for two lists of the same length). -/)]
theorem eqFormula_sumOf_congr_cast {m m' U : ℕ} (hmm : m = m') {Bs : Fin m → ℕ}
    {Bs' : Fin m' → ℕ} (x : ∀ t, Interface V (Bs t)) (x' : ∀ t, Interface V (Bs' t))
    (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U) (Γ : List (Formula V))
    {d M e D : ℕ}
    (h : ∀ t : Fin m, PTK.Derives hyps d s (Γ ⟹ [eqFormula (x t) (x' (Fin.cast hmm t))]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.sumOf fun t => resize (x t) U)
        (A.toArithTemplates.sumOf fun t => resize (x' t) U)]) := by
  subst hmm
  exact eqFormula_sumOf_congr A x x' hU hB hB' Γ h hM hM' he he' he1 hΓ hd hD

@[blueprint "aux:cert-congr-prodof-cast"
  (statement := /-- The congruence of $\mathsf{Prod}_{m,U}$ for two families indexed by
    $m$ and by $m'$ with $m=m'$. -/)]
theorem eqFormula_prodOf_congr_cast {m m' U : ℕ} (hmm : m = m') {Bs : Fin m → ℕ}
    {Bs' : Fin m' → ℕ} (x : ∀ t, Interface V (Bs t)) (x' : ∀ t, Interface V (Bs' t))
    (hU : 1 ≤ U) (hB : ∀ t, Bs t ≤ U) (hB' : ∀ t, Bs' t ≤ U) (Γ : List (Formula V))
    {d M e D : ℕ}
    (h : ∀ t : Fin m, PTK.Derives hyps d s (Γ ⟹ [eqFormula (x t) (x' (Fin.cast hmm t))]))
    (hM : ∀ t, (x t).size ≤ M) (hM' : ∀ t, (x' t).size ≤ M) (he : ∀ t, (x t).depth ≤ e)
    (he' : ∀ t, (x' t).depth ≤ e) (he1 : 1 ≤ e) (hΓ : Formula.depthList Γ ≤ d) (hd : d ≤ D)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D
      (congrSize (A.c₀ * (m + U) ^ A.c₀) (M + U) (Formula.sizeList Γ)
        (s + 69 * (2 * M + 1) ^ 2 + 3 * Formula.sizeList Γ))
      (Γ ⟹ [eqFormula (A.toArithTemplates.prodOf fun t => resize (x t) U)
        (A.toArithTemplates.prodOf fun t => resize (x' t) U)]) := by
  subst hmm
  exact eqFormula_prodOf_congr A x x' hU hB hB' Γ h hM hM' he he' he1 hΓ hd hD

@[blueprint "aux:cert-congr-sumof-list-congr"
  (statement := /-- \emph{Congruence of $\mathsf{Sum}$ for two lists of operands of
    different widths.} Let $l=(x_0,\dots,x_{m-1})$ and $l'=(x_0',\dots,x_{m-1}')$ be lists
    of $m\le T$ operands with the bounds $(T,e,D)$ ($T,e\ge1$, $D\ge d_0+e+4$), of common
    widths $W$ and $W'$, and let
    $\mathsf{PTK}[D,s]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}(x_i,x_i')$ for all
    $i<m$, with $\mathrm{dp}(\Gamma)\le D$, $s\le137T^3$ and $|\Gamma|\le54T^3$. Then
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Sum}_{m,W}(\mathrm{pad}_W\vec x),\mathsf{Sum}_{m,W'}(\mathrm{pad}_{W'}\vec x')
    \bigr)$. -/)]
theorem eqFormula_sumOf_list_congr (l l' : List (Σ B : ℕ, Interface V B))
    (hlen : l.length = l'.length) (Γ : List (Formula V)) {T e D : ℕ} (hT1 : 1 ≤ T)
    (hm : l.length ≤ T) (hl : ∀ x ∈ l, Operand hyps T e D x.2)
    (hl' : ∀ x ∈ l', Operand hyps T e D x.2)
    (h : ∀ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length),
      PTK.Derives hyps D s (Γ ⟹ [eqFormula (l.get ⟨i, hi⟩).2 (l'.get ⟨i, hi'⟩).2]))
    (hΓ : Formula.depthList Γ ≤ D) (hs : s ≤ 137 * T ^ 3)
    (hg : Formula.sizeList Γ ≤ 54 * T ^ 3) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      (Γ ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
        (A.toArithTemplates.sumOf fun t : Fin l'.length =>
          resize (l'.get t).2 (maxWidth l'))]) := by
  obtain ⟨hW1, hWle, hWT⟩ := Can.maxWidth_bounds l
  obtain ⟨hW1', hWle', hWT'⟩ := Can.maxWidth_bounds l'
  have hWT₀ : maxWidth l ≤ T := hWT T hT1 fun x hx => by
    have := (hl x hx).width_le
    omega
  have hWT₀' : maxWidth l' ≤ T := hWT' T hT1 fun x hx => by
    have := (hl' x hx).width_le
    omega
  have hWU : maxWidth l ≤ max (maxWidth l) (maxWidth l') := le_max_left _ _
  have hWU' : maxWidth l' ≤ max (maxWidth l) (maxWidth l') := le_max_right _ _
  have hUT : max (maxWidth l) (maxWidth l') ≤ T := max_le hWT₀ hWT₀'
  have hU1 : 1 ≤ max (maxWidth l) (maxWidth l') := hW1.trans hWU
  have hxl : ∀ t : Fin l.length, Operand hyps T e D (l.get t).2 := fun t =>
    hl _ (List.get_mem l t)
  have hxl' : ∀ t : Fin l'.length, Operand hyps T e D (l'.get t).2 := fun t =>
    hl' _ (List.get_mem l' t)
  have hB : ∀ t : Fin l.length, (l.get t).1 ≤ maxWidth l := fun t => hWle _ (List.get_mem l t)
  have hB' : ∀ t : Fin l'.length, (l'.get t).1 ≤ maxWidth l' := fun t =>
    hWle' _ (List.get_mem l' t)
  have p₁ := eqFormula_sumOf_resize A (fun t : Fin l.length => (l.get t).2) hW1 hWU hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 hD (fun t => (hxl t).2.2)
  have p₂ : PTK.Derives hyps D
      (padSize (A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ *
        (T + 2 * max (maxWidth l) (maxWidth l')))
        (l.length * (T + T + max (maxWidth l) (maxWidth l') + 1)))
      ([] ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin l'.length =>
          resize (l'.get t).2 (max (maxWidth l) (maxWidth l')))
        (A.toArithTemplates.sumOf fun t : Fin l'.length =>
          resize (l'.get t).2 (maxWidth l'))]) :=
    (eqFormula_sumOf_resize A (fun t : Fin l'.length => (l'.get t).2) hW1' hWU' hB'
      (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1 hD
      (fun t => (hxl' t).2.2)).mono_bounds le_rfl (by rw [hlen])
  have c := eqFormula_sumOf_congr_cast A hlen (fun t : Fin l.length => (l.get t).2)
    (fun t : Fin l'.length => (l'.get t).2) hU1 (fun t => (hB t).trans hWU)
    (fun t => (hB' t).trans hWU') Γ (fun t => h t.1 t.2 (hlen ▸ t.2)) (fun t => (hxl t).1)
    (fun t => (hxl' t).1) (fun t => (hxl t).2.1) (fun t => (hxl' t).2.1) he1 hΓ le_rfl hD
  have hSW : A.c₀ * (l.length + maxWidth l) ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU _) _)
  have hSW' : A.c₀ * (l'.length + maxWidth l') ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ := by
    rw [hlen]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU' _) _)
  have hSU' : A.c₀ * (l'.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ := by
    rw [hlen]
  have hZ := size_depth_subst_family (A.sum _ _) (fun t : Fin l.length => (l.get t).2) hW1 hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 ((A.size_sum_le _ _ hW1).trans hSW)
    (A.depth_sum_le _ _ hW1)
  have hZ' := size_depth_subst_family (A.sum _ _) (fun t : Fin l'.length => (l'.get t).2)
    hW1' hB' (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1
    ((A.size_sum_le _ _ hW1').trans hSW') (A.depth_sum_le _ _ hW1')
  have ht : l.length * (T + T + max (maxWidth l) (maxWidth l') + 1) ≤ 8 * T ^ 2 := by
    have h1 : l.length * (T + T + max (maxWidth l) (maxWidth l') + 1) ≤ T * (4 * T) :=
      Nat.mul_le_mul hm (by omega)
    have h2 : T * (4 * T) = 4 * T ^ 2 := by ring
    omega
  exact congr_chain p₁ c p₂ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_family (A.sum _ _) (fun t : Fin l.length => (l.get t).2) hU1
      (fun t => (hB t).trans hWU) (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
      (A.size_sum_le _ _ hU1) (A.depth_sum_le _ _ hU1))
    (size_depth_subst_family (A.sum _ _) (fun t : Fin l'.length => (l'.get t).2) hU1
      (fun t => (hB' t).trans hWU') (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1
      ((A.size_sum_le _ _ hU1).trans hSU') (A.depth_sum_le _ _ hU1))
    ⟨hZ'.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ'.2⟩ he1 hD (one_le_c₀ A) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg hs ht ht

@[blueprint "aux:cert-congr-prodof-list-congr"
  (statement := /-- \emph{Congruence of $\mathsf{Prod}$ for two lists of operands of
    different widths.} Under the hypotheses of the congruence of $\mathsf{Sum}$ for two
    lists:
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\Gamma\Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Prod}_{m,W}(\mathrm{pad}_W\vec x),
    \mathsf{Prod}_{m,W'}(\mathrm{pad}_{W'}\vec x')\bigr)$. -/)]
theorem eqFormula_prodOf_list_congr (l l' : List (Σ B : ℕ, Interface V B))
    (hlen : l.length = l'.length) (Γ : List (Formula V)) {T e D : ℕ} (hT1 : 1 ≤ T)
    (hm : l.length ≤ T) (hl : ∀ x ∈ l, Operand hyps T e D x.2)
    (hl' : ∀ x ∈ l', Operand hyps T e D x.2)
    (h : ∀ (i : ℕ) (hi : i < l.length) (hi' : i < l'.length),
      PTK.Derives hyps D s (Γ ⟹ [eqFormula (l.get ⟨i, hi⟩).2 (l'.get ⟨i, hi'⟩).2]))
    (hΓ : Formula.depthList Γ ≤ D) (hs : s ≤ 137 * T ^ 3)
    (hg : Formula.sizeList Γ ≤ 54 * T ^ 3) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      (Γ ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
        (A.toArithTemplates.prodOf fun t : Fin l'.length =>
          resize (l'.get t).2 (maxWidth l'))]) := by
  obtain ⟨hW1, hWle, hWT⟩ := Can.maxWidth_bounds l
  obtain ⟨hW1', hWle', hWT'⟩ := Can.maxWidth_bounds l'
  have hWT₀ : maxWidth l ≤ T := hWT T hT1 fun x hx => by
    have := (hl x hx).width_le
    omega
  have hWT₀' : maxWidth l' ≤ T := hWT' T hT1 fun x hx => by
    have := (hl' x hx).width_le
    omega
  have hWU : maxWidth l ≤ max (maxWidth l) (maxWidth l') := le_max_left _ _
  have hWU' : maxWidth l' ≤ max (maxWidth l) (maxWidth l') := le_max_right _ _
  have hUT : max (maxWidth l) (maxWidth l') ≤ T := max_le hWT₀ hWT₀'
  have hU1 : 1 ≤ max (maxWidth l) (maxWidth l') := hW1.trans hWU
  have hxl : ∀ t : Fin l.length, Operand hyps T e D (l.get t).2 := fun t =>
    hl _ (List.get_mem l t)
  have hxl' : ∀ t : Fin l'.length, Operand hyps T e D (l'.get t).2 := fun t =>
    hl' _ (List.get_mem l' t)
  have hB : ∀ t : Fin l.length, (l.get t).1 ≤ maxWidth l := fun t => hWle _ (List.get_mem l t)
  have hB' : ∀ t : Fin l'.length, (l'.get t).1 ≤ maxWidth l' := fun t =>
    hWle' _ (List.get_mem l' t)
  have p₁ := eqFormula_prodOf_resize A (fun t : Fin l.length => (l.get t).2) hW1 hWU hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 hD (fun t => (hxl t).2.2)
  have p₂ : PTK.Derives hyps D
      (padSize (A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ *
        (T + 2 * max (maxWidth l) (maxWidth l')))
        (l.length * (T + T + max (maxWidth l) (maxWidth l') + 1)))
      ([] ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin l'.length =>
          resize (l'.get t).2 (max (maxWidth l) (maxWidth l')))
        (A.toArithTemplates.prodOf fun t : Fin l'.length =>
          resize (l'.get t).2 (maxWidth l'))]) :=
    (eqFormula_prodOf_resize A (fun t : Fin l'.length => (l'.get t).2) hW1' hWU' hB'
      (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1 hD
      (fun t => (hxl' t).2.2)).mono_bounds le_rfl (by rw [hlen])
  have c := eqFormula_prodOf_congr_cast A hlen (fun t : Fin l.length => (l.get t).2)
    (fun t : Fin l'.length => (l'.get t).2) hU1 (fun t => (hB t).trans hWU)
    (fun t => (hB' t).trans hWU') Γ (fun t => h t.1 t.2 (hlen ▸ t.2)) (fun t => (hxl t).1)
    (fun t => (hxl' t).1) (fun t => (hxl t).2.1) (fun t => (hxl' t).2.1) he1 hΓ le_rfl hD
  have hSW : A.c₀ * (l.length + maxWidth l) ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU _) _)
  have hSW' : A.c₀ * (l'.length + maxWidth l') ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ := by
    rw [hlen]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU' _) _)
  have hSU' : A.c₀ * (l'.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ ≤
      A.c₀ * (l.length + max (maxWidth l) (maxWidth l')) ^ A.c₀ := by
    rw [hlen]
  have hZ := size_depth_subst_family (A.prod _ _) (fun t : Fin l.length => (l.get t).2) hW1
    hB (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 ((A.size_prod_le _ _ hW1).trans hSW)
    (A.depth_prod_le _ _ hW1)
  have hZ' := size_depth_subst_family (A.prod _ _) (fun t : Fin l'.length => (l'.get t).2)
    hW1' hB' (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1
    ((A.size_prod_le _ _ hW1').trans hSW') (A.depth_prod_le _ _ hW1')
  have ht : l.length * (T + T + max (maxWidth l) (maxWidth l') + 1) ≤ 8 * T ^ 2 := by
    have h1 : l.length * (T + T + max (maxWidth l) (maxWidth l') + 1) ≤ T * (4 * T) :=
      Nat.mul_le_mul hm (by omega)
    have h2 : T * (4 * T) = 4 * T ^ 2 := by ring
    omega
  exact congr_chain p₁ c p₂ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_family (A.prod _ _) (fun t : Fin l.length => (l.get t).2) hU1
      (fun t => (hB t).trans hWU) (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
      (A.size_prod_le _ _ hU1) (A.depth_prod_le _ _ hU1))
    (size_depth_subst_family (A.prod _ _) (fun t : Fin l'.length => (l'.get t).2) hU1
      (fun t => (hB' t).trans hWU') (fun t => (hxl' t).1) (fun t => (hxl' t).2.1) he1
      ((A.size_prod_le _ _ hU1).trans hSU') (A.depth_prod_le _ _ hU1))
    ⟨hZ'.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ'.2⟩ he1 hD (one_le_c₀ A) hT1 hUT
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hg hs ht ht

@[blueprint "aux:cert-congr-sumof-list-resize"
  (statement := /-- \emph{$\mathsf{Sum}$ of a list at any larger width.} Let
    $l=(x_0,\dots,x_{m-1})$ be a list of $m\le T$ operands with the bounds $(T,e,D)$
    ($T,e\ge1$, $D\ge d_0+e+4$), of common width $W\le U\le T$. Then
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Sum}_{m,W}(\mathrm{pad}_W\vec x),\mathsf{Sum}_{m,U}(\mathrm{pad}_U\vec x)
    \bigr)$. -/)]
theorem eqFormula_sumOf_list_resize (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    (hT1 : 1 ≤ T) (hm : l.length ≤ T) (hl : ∀ x ∈ l, Operand hyps T e D x.2)
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
        (A.toArithTemplates.sumOf fun t : Fin l.length => resize (l.get t).2 U)]) := by
  obtain ⟨hW1, hWle, -⟩ := Can.maxWidth_bounds l
  have hU1 : 1 ≤ U := hW1.trans hWU
  have hxl : ∀ t : Fin l.length, Operand hyps T e D (l.get t).2 := fun t =>
    hl _ (List.get_mem l t)
  have hB : ∀ t : Fin l.length, (l.get t).1 ≤ maxWidth l := fun t => hWle _ (List.get_mem l t)
  have p₁ := eqFormula_sumOf_resize A (fun t : Fin l.length => (l.get t).2) hW1 hWU hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 hD (fun t => (hxl t).2.2)
  have hZ := size_depth_subst_family (A.sum _ _) (fun t : Fin l.length => (l.get t).2) hW1 hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
    ((A.size_sum_le _ _ hW1).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU _) _)))
    (A.depth_sum_le _ _ hW1)
  have ht : l.length * (T + T + U + 1) ≤ 8 * T ^ 2 := by
    have h1 : l.length * (T + T + U + 1) ≤ T * (4 * T) := Nat.mul_le_mul hm (by omega)
    have h2 : T * (4 * T) = 4 * T ^ 2 := by ring
    omega
  exact resize_chain p₁ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_family (A.sum _ _) (fun t : Fin l.length => (l.get t).2) hU1
      (fun t => (hB t).trans hWU) (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
      (A.size_sum_le _ _ hU1) (A.depth_sum_le _ _ hU1))
    he1 hD (one_le_c₀ A) hT1 hUT (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ht

@[blueprint "aux:cert-congr-prodof-list-resize"
  (statement := /-- \emph{$\mathsf{Prod}$ of a list at any larger width.} Under the
    hypotheses of the lemma on $\mathsf{Sum}$:
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    \mathsf{Prod}_{m,W}(\mathrm{pad}_W\vec x),\mathsf{Prod}_{m,U}(\mathrm{pad}_U\vec x)
    \bigr)$. -/)]
theorem eqFormula_prodOf_list_resize (l : List (Σ B : ℕ, Interface V B)) {U T e D : ℕ}
    (hT1 : 1 ≤ T) (hm : l.length ≤ T) (hl : ∀ x ∈ l, Operand hyps T e D x.2)
    (hWU : maxWidth l ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula
        (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 (maxWidth l))
        (A.toArithTemplates.prodOf fun t : Fin l.length => resize (l.get t).2 U)]) := by
  obtain ⟨hW1, hWle, -⟩ := Can.maxWidth_bounds l
  have hU1 : 1 ≤ U := hW1.trans hWU
  have hxl : ∀ t : Fin l.length, Operand hyps T e D (l.get t).2 := fun t =>
    hl _ (List.get_mem l t)
  have hB : ∀ t : Fin l.length, (l.get t).1 ≤ maxWidth l := fun t => hWle _ (List.get_mem l t)
  have p₁ := eqFormula_prodOf_resize A (fun t : Fin l.length => (l.get t).2) hW1 hWU hB
    (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1 hD (fun t => (hxl t).2.2)
  have hZ := size_depth_subst_family (A.prod _ _) (fun t : Fin l.length => (l.get t).2) hW1
    hB (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
    ((A.size_prod_le _ _ hW1).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hWU _) _)))
    (A.depth_prod_le _ _ hW1)
  have ht : l.length * (T + T + U + 1) ≤ 8 * T ^ 2 := by
    have h1 : l.length * (T + T + U + 1) ≤ T * (4 * T) := Nat.mul_le_mul hm (by omega)
    have h2 : T * (4 * T) = 4 * T ^ 2 := by ring
    omega
  exact resize_chain p₁ ⟨hZ.1.trans (Nat.mul_le_mul_left _ (by omega)), hZ.2⟩
    (size_depth_subst_family (A.prod _ _) (fun t : Fin l.length => (l.get t).2) hU1
      (fun t => (hB t).trans hWU) (fun t => (hxl t).1) (fun t => (hxl t).2.1) he1
      (A.size_prod_le _ _ hU1) (A.depth_prod_le _ _ hU1))
    he1 hD (one_le_c₀ A) hT1 hUT (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ht

/-! ### The encoding of an operation is the template at any larger width (API) -/

@[blueprint "aux:cert-congr-enc-add-eq"
  (statement := /-- \emph{$[\![a+b]\!]$ at any larger width.} Let $[\![a]\!]$, $[\![b]\!]$
    be operands with the bounds $(T,e,D)$, $e\ge1$, $D\ge d_0+e+4$ and
    $\max(w(a),w(b))\le U\le T$. Then
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    [\![a+b]\!],\mathsf{Add}_U(\mathrm{pad}_U[\![a]\!],\mathrm{pad}_U[\![b]\!])\bigr)$. -/)]
theorem enc_add_eq (a b : Expr V) {U T e D : ℕ} (hWU : max a.width b.width ≤ U)
    (hUT : U ≤ T) (ha : Operand hyps T e D (enc A.toArithTemplates a).2)
    (hb : Operand hyps T e D (enc A.toArithTemplates b).2) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.add a b)).2
        (A.toArithTemplates.addOf (resize (enc A.toArithTemplates a).2 U)
          (resize (enc A.toArithTemplates b).2 U))]) :=
  eqFormula_addPad_resize A _ _ (EncSize.one_le_max_enc _ a b)
    (by rw [enc_width, enc_width]; exact hWU) hUT ha hb he1 hD

@[blueprint "aux:cert-congr-enc-mul-eq"
  (statement := /-- \emph{$[\![a\cdot b]\!]$ at any larger width.} Under the hypotheses of
    the lemma on $[\![a+b]\!]$:
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    [\![a\cdot b]\!],\mathsf{Mul}_U(\mathrm{pad}_U[\![a]\!],\mathrm{pad}_U[\![b]\!])
    \bigr)$. -/)]
theorem enc_mul_eq (a b : Expr V) {U T e D : ℕ} (hWU : max a.width b.width ≤ U)
    (hUT : U ≤ T) (ha : Operand hyps T e D (enc A.toArithTemplates a).2)
    (hb : Operand hyps T e D (enc A.toArithTemplates b).2) (he1 : 1 ≤ e)
    (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.mul a b)).2
        (A.toArithTemplates.mulOf (resize (enc A.toArithTemplates a).2 U)
          (resize (enc A.toArithTemplates b).2 U))]) :=
  eqFormula_mulPad_resize A _ _ (EncSize.one_le_max_enc _ a b)
    (by rw [enc_width, enc_width]; exact hWU) hUT ha hb he1 hD

@[blueprint "aux:cert-congr-enc-sum-eq"
  (statement := /-- \emph{$[\![\sum\mathbf e]\!]$ at any larger width.} Let
    $e_1,\dots,e_m$ be expressions, $m\le T$, whose encodings are operands with the bounds
    $(T,e,D)$, $T,e\ge1$, $D\ge d_0+e+4$, and let $U$ be at least their common width and at
    most $T$. Then
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    [\![\sum(e_1,\dots,e_m)]\!],\mathsf{Sum}_{m,U}(\mathrm{pad}_U[\![e_1]\!],\dots,
    \mathrm{pad}_U[\![e_m]\!])\bigr)$. -/)]
theorem enc_sum_eq (es : List (Expr V)) {U T e D : ℕ} (hT1 : 1 ≤ T) (hm : es.length ≤ T)
    (hl : ∀ a ∈ es, Operand hyps T e D (enc A.toArithTemplates a).2)
    (hWU : widthList es ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.sum es)).2
        (A.toArithTemplates.sumOf fun t : Fin (encList A.toArithTemplates es).length =>
          resize ((encList A.toArithTemplates es).get t).2 U)]) :=
  eqFormula_sumOf_list_resize A (encList A.toArithTemplates es) hT1
    (by rw [length_encList]; exact hm) (EncSize.forall_encList _ es _ hl)
    (by rw [maxWidth_encList _ es fun e _ => enc_width _ e]; exact hWU) hUT he1 hD

@[blueprint "aux:cert-congr-enc-prod-eq"
  (statement := /-- \emph{$[\![\prod\mathbf e]\!]$ at any larger width.} Under the
    hypotheses of the lemma on $[\![\sum\mathbf e]\!]$:
    $\mathsf{PTK}[D,\ \beta'(c_0,T)]\vdash_{\mathcal H}\ \Rightarrow\mathrm{Eq}\bigl(
    [\![\prod(e_1,\dots,e_m)]\!],\mathsf{Prod}_{m,U}(\mathrm{pad}_U[\![e_1]\!],\dots,
    \mathrm{pad}_U[\![e_m]\!])\bigr)$. -/)]
theorem enc_prod_eq (es : List (Expr V)) {U T e D : ℕ} (hT1 : 1 ≤ T) (hm : es.length ≤ T)
    (hl : ∀ a ∈ es, Operand hyps T e D (enc A.toArithTemplates a).2)
    (hWU : widthList es ≤ U) (hUT : U ≤ T) (he1 : 1 ≤ e) (hD : A.d₀ + e + 4 ≤ D) :
    PTK.Derives hyps D (bound A.c₀ T)
      ([] ⟹ [eqFormula (enc A.toArithTemplates (.prod es)).2
        (A.toArithTemplates.prodOf fun t : Fin (encList A.toArithTemplates es).length =>
          resize ((encList A.toArithTemplates es).get t).2 U)]) :=
  eqFormula_prodOf_list_resize A (encList A.toArithTemplates es) hT1
    (by rw [length_encList]; exact hm) (EncSize.forall_encList _ es _ hl)
    (by rw [maxWidth_encList _ es fun e _ => enc_width _ e]; exact hWU) hUT he1 hD

/-! ### The antecedent of a congruence axiom -/

@[blueprint "aux:cert-congr-mem-zipwith"
  (statement := /-- Every atom of the list $e_1=e_1',\dots,e_m=e_m'$ is $a=a'$ for an
    entry $a$ of the first list and an entry $a'$ of the second. -/)]
theorem exists_of_mem_zipWith_eq : ∀ {es es' : List (Expr V)} {P : Atom V},
    P ∈ List.zipWith Atom.eq es es' → ∃ a ∈ es, ∃ a' ∈ es', P = Atom.eq a a'
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | e :: es, e' :: es', P, h => by
    rw [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨e, List.mem_cons_self, e', List.mem_cons_self, rfl⟩
    · obtain ⟨a, ha, a', ha', rfl⟩ := exists_of_mem_zipWith_eq h
      exact ⟨a, List.mem_cons_of_mem _ ha, a', List.mem_cons_of_mem _ ha', rfl⟩

@[blueprint "aux:cert-congr-eq-mem-ante"
  (statement := /-- For two lists of expressions and $i$ smaller than both lengths, the
    formula $\mathrm{Eq}([\![e_i]\!],[\![e_i']\!])$ of the $i$-th entries is a formula of
    the encoded antecedent $e_1=e_1',\dots,e_m=e_m'$. -/)]
theorem eqFormula_mem_map_zipWith (T : ArithTemplates) :
    ∀ (es es' : List (Expr V)) (i : ℕ) (hi : i < (encList T es).length)
      (hi' : i < (encList T es').length),
      eqFormula ((encList T es).get ⟨i, hi⟩).2 ((encList T es').get ⟨i, hi'⟩).2 ∈
        (List.zipWith Atom.eq es es').map (encAtom T)
  | [], _, i, hi, _ => absurd hi (by simp [encList])
  | _ :: _, [], i, _, hi' => absurd hi' (by simp [encList])
  | e :: es, e' :: es', 0, _, _ => by
    simp only [List.zipWith_cons_cons, List.map_cons, List.mem_cons]
    exact Or.inl rfl
  | e :: es, e' :: es', i + 1, hi, hi' => by
    have ih := eqFormula_mem_map_zipWith T es es' i (by simpa [encList] using hi)
      (by simpa [encList] using hi')
    simp only [List.zipWith_cons_cons, List.map_cons, List.mem_cons]
    exact Or.inr ih

@[blueprint "aux:cert-congr-ctx-derives"
  (statement := /-- \emph{A context of equalities of bounded interfaces.} Let $\Gamma$ be a
    list of at most $2T$ formulas $\mathrm{Eq}(x,x')$ with $|x|,|x'|\le T$ and
    $\mathrm{dp}(x),\mathrm{dp}(x')\le e$ ($T,e\ge1$), and $D\ge e+4$. Then
    $\mathrm{dp}(\Gamma)\le D$, $|\Gamma|\le54T^3$, and
    $\mathsf{PTK}[D,\ 137T^3]\vdash_{\mathcal H}\Gamma\Rightarrow F$ for every formula $F$
    of $\Gamma$. -/)]
theorem ctx_derives {T e D : ℕ} (hT1 : 1 ≤ T) (he1 : 1 ≤ e) (hD : e + 4 ≤ D)
    (hΓ : ∀ F ∈ Γ, ∃ (B B' : ℕ) (x : Interface V B) (x' : Interface V B'),
      F = eqFormula x x' ∧ x.size ≤ T ∧ x'.size ≤ T ∧ x.depth ≤ e ∧ x'.depth ≤ e)
    (hlen : Γ.length ≤ 2 * T) :
    Formula.depthList Γ ≤ D ∧ Formula.sizeList Γ ≤ 54 * T ^ 3 ∧
      ∀ F ∈ Γ, PTK.Derives hyps D (137 * T ^ 3) (Γ ⟹ [F]) := by
  have h23 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have h13 : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT1
  have hsz : ∀ F ∈ Γ, F.size ≤ 27 * T ^ 2 := by
    intro F hF
    obtain ⟨B, B', x, x', rfl, hx, hx', -, -⟩ := hΓ F hF
    calc (eqFormula x x').size ≤ 3 * (x.size + x'.size + 1) ^ 2 := size_eqFormula_le x x'
      _ ≤ 3 * (3 * T) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = 27 * T ^ 2 := by ring
  have hdp : Formula.depthList Γ ≤ D := by
    rw [Formula.depthList_le_iff]
    intro F hF
    obtain ⟨B, B', x, x', rfl, -, -, hx, hx'⟩ := hΓ F hF
    have := depth_eqFormula_le x x'
    omega
  have hg : Formula.sizeList Γ ≤ 54 * T ^ 3 := by
    calc Formula.sizeList Γ ≤ Γ.length * (27 * T ^ 2) := sizeList_le_length_mul hsz
      _ ≤ 2 * T * (27 * T ^ 2) := Nat.mul_le_mul_right _ hlen
      _ = 54 * T ^ 3 := by ring
  refine ⟨hdp, hg, fun F hF => (derives_of_mem hF hdp).mono_bounds le_rfl ?_⟩
  have := hsz F hF
  omega

end Congr

variable {V : Type u}

variable (A : ArithPackage)

/-- The congruence axioms of the four operations compile. -/
@[blueprint "lem:cert-compile-congr"
  (statement := /-- \emph{(E), congruence of the operations, compiles.} For every arithmetic
    package and every $c$ there is $K$ such that the congruence axioms of $+$, $\cdot$,
    $\sum$ and $\prod$ compile with constant $K$. This is the statement that the encoding is
    well defined up to provable equality, for operands of different widths. -/)]
theorem compile_congr (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u),
    (∀ a a' b b' : Expr V, AxiomCompiles A c K (.congrAdd a a' b b') ∧
      AxiomCompiles A c K (.congrMul a a' b b')) ∧
    ∀ (es es' : List (Expr V)) (h : es.length = es'.length),
      AxiomCompiles A c K (.congrSum es es' h) ∧ AxiomCompiles A c K (.congrProd es es' h) := by
  /-- Step 1 (the operands). There is $Q\ge1$ such that for every expression $a$ of
  operation depth $\le k<c$ and size $\le n$ the encoding $[\![a]\!]$ has size
  $\le T:=Q\,n^Q$ and depth $\le e:=3+k(d_0+2)$, and $\mathrm{Can}([\![a]\!])$ has a
  derivation of size $\le T$ and depth $\le e$ (\texttt{size\_enc\_le},
  \texttt{Can.exists\_bound}); here $n$ is the cost of the axiom, which bounds the sizes of
  the operands and their number. The constant is $K=\kappa(c_0,Q)$. -/
  obtain ⟨Q, hQ1, hQ⟩ := Congr.exists_operand A c
  refine ⟨Congr.constK A.c₀ Q, fun V => ⟨fun a a' b b' => ⟨?_, ?_⟩,
    fun es es' hlen => ⟨?_, ?_⟩⟩⟩
  · /-- Step 2 ($+$). Let $W,W'$ be the common widths of the operands of the two sums and
    $U=\max(W,W')$. The padding law gives
    $\mathsf{Add}_U(\mathrm{pad}_U\cdot)\doteq\mathsf{Add}_W(\mathrm{pad}_W\cdot)=[\![a+b]\!]$
    and the same for $a',b'$ (the operands are provably canonical); the antecedent formulas
    give the equivalence of the bits of the operands padded to $U$, and formula congruence
    for every output bit of $\mathsf{Add}_U$ the equality of the two templates at width
    $U$; symmetry and transitivity of the equality formula conclude
    (\texttt{Congr.eqFormula\_addPad\_congr}). All formulas have depth at most
    $d_0+e+4\le D(d_0,c)$. -/
    intro hc
    have hdep : max a.opDepth b.opDepth + 1 ≤ c ∧ max a'.opDepth b'.opDepth + 1 ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost : a.size + a'.size + b.size + b'.size ≤ (Axiom.congrAdd a a' b b').cost := by
      change _ ≤ (Axiom.congrAdd a a' b b').judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    generalize (Axiom.congrAdd a a' b b').cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by
      have := Expr.size_pos a
      omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hDk : compileDepth A.d₀ (k + 1) = k * (A.d₀ + 2) + 3 * (A.d₀ + 2) + 8 := by
      unfold compileDepth
      ring
    have oa := hQ V a k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega)
      (by omega)
    have oa' := hQ V a' k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega)
      (by omega)
    have ob := hQ V b k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega)
      (by omega)
    have ob' := hQ V b' k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega)
      (by omega)
    obtain ⟨-, hg, hder⟩ := Congr.ctx_derives (hyps := (∅ : Set (Sequent V)))
      (Γ := [eqFormula (enc A.toArithTemplates a).2 (enc A.toArithTemplates a').2,
        eqFormula (enc A.toArithTemplates b).2 (enc A.toArithTemplates b').2]) hT1
      (e := 3 + k * (A.d₀ + 2)) (D := compileDepth A.d₀ (k + 1)) (by omega) (by omega)
      (by
        intro F hF
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hF
        rcases hF with rfl | rfl
        · exact ⟨_, _, _, _, rfl, oa.1, oa'.1, oa.2.1, oa'.2.1⟩
        · exact ⟨_, _, _, _, rfl, ob.1, ob'.1, ob.2.1, ob'.2.1⟩)
      (by simp only [List.length_cons, List.length_nil]; omega)
    have key := Congr.eqFormula_addPad_congr A (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (enc A.toArithTemplates a').2 (enc A.toArithTemplates b').2
      _ (EncSize.one_le_max_enc _ a b) (EncSize.one_le_max_enc _ a' b') oa ob oa' ob'
      (hder _ (by simp)) (hder _ (by simp)) le_rfl hg (by omega) (by omega)
    exact key.mono_bounds le_rfl (Congr.bound_le A.c₀ Q hn1)
  · /-- Step 3 ($\cdot$). The same with the template $\mathsf{Mul}$ and its padding law
    (\texttt{Congr.eqFormula\_mulPad\_congr}). -/
    intro hc
    have hdep : max a.opDepth b.opDepth + 1 ≤ c ∧ max a'.opDepth b'.opDepth + 1 ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost : a.size + a'.size + b.size + b'.size ≤ (Axiom.congrMul a a' b b').cost := by
      change _ ≤ (Axiom.congrMul a a' b b').judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    generalize (Axiom.congrMul a a' b b').cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by
      have := Expr.size_pos a
      omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hDk : compileDepth A.d₀ (k + 1) = k * (A.d₀ + 2) + 3 * (A.d₀ + 2) + 8 := by
      unfold compileDepth
      ring
    have oa := hQ V a k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega)
      (by omega)
    have oa' := hQ V a' k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega)
      (by omega)
    have ob := hQ V b k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega)
      (by omega)
    have ob' := hQ V b' k n (compileDepth A.d₀ (k + 1)) (by omega) (by omega) (by omega)
      (by omega)
    obtain ⟨-, hg, hder⟩ := Congr.ctx_derives (hyps := (∅ : Set (Sequent V)))
      (Γ := [eqFormula (enc A.toArithTemplates a).2 (enc A.toArithTemplates a').2,
        eqFormula (enc A.toArithTemplates b).2 (enc A.toArithTemplates b').2]) hT1
      (e := 3 + k * (A.d₀ + 2)) (D := compileDepth A.d₀ (k + 1)) (by omega) (by omega)
      (by
        intro F hF
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hF
        rcases hF with rfl | rfl
        · exact ⟨_, _, _, _, rfl, oa.1, oa'.1, oa.2.1, oa'.2.1⟩
        · exact ⟨_, _, _, _, rfl, ob.1, ob'.1, ob.2.1, ob'.2.1⟩)
      (by simp only [List.length_cons, List.length_nil]; omega)
    have key := Congr.eqFormula_mulPad_congr A (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (enc A.toArithTemplates a').2 (enc A.toArithTemplates b').2
      _ (EncSize.one_le_max_enc _ a b) (EncSize.one_le_max_enc _ a' b') oa ob oa' ob'
      (hder _ (by simp)) (hder _ (by simp)) le_rfl hg (by omega) (by omega)
    exact key.mono_bounds le_rfl (Congr.bound_le A.c₀ Q hn1)
  · /-- Step 4 ($\sum$). The two lists have the same length $m\le n$; the encodings of the
    two sums are $\mathsf{Sum}_{m,W}$ and $\mathsf{Sum}_{m,W'}$ at the common widths of the
    two lists, and the argument of Step 2 applies with $\mathsf{Sum}_{m,U}$,
    $U=\max(W,W')$ (\texttt{Congr.eqFormula\_sumOf\_list\_congr}). The $i$-th antecedent
    formula is the equality of the $i$-th encodings. -/
    intro hc
    have hdep : opDepthList es + 1 ≤ c ∧ opDepthList es' + 1 ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost : sizeList es + sizeList es' + 1 ≤ (Axiom.congrSum es es' hlen).cost := by
      change _ ≤ (Axiom.congrSum es es' hlen).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    generalize (Axiom.congrSum es es' hlen).cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hnT : n ≤ Q * n ^ Q :=
      (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hQ1)
    have hDk : compileDepth A.d₀ (k + 1) = k * (A.d₀ + 2) + 3 * (A.d₀ + 2) + 8 := by
      unfold compileDepth
      ring
    have op : ∀ a ∈ es, Congr.Operand (∅ : Set (Sequent V)) (Q * n ^ Q)
        (3 + k * (A.d₀ + 2)) (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a).2 :=
      fun a ha => by
        have h1 := opDepthList_le_iff.1 le_rfl a ha
        have h2 := Expr.size_le_sizeList ha
        exact hQ V a k n _ (by omega) (by omega) (by omega) (by omega)
    have op' : ∀ a ∈ es', Congr.Operand (∅ : Set (Sequent V)) (Q * n ^ Q)
        (3 + k * (A.d₀ + 2)) (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a).2 :=
      fun a ha => by
        have h1 := opDepthList_le_iff.1 le_rfl a ha
        have h2 := Expr.size_le_sizeList ha
        exact hQ V a k n _ (by omega) (by omega) (by omega) (by omega)
    have hm : es.length ≤ Q * n ^ Q := by
      have := Expr.length_le_sizeList es
      omega
    obtain ⟨hΓd, hg, hder⟩ := Congr.ctx_derives (hyps := (∅ : Set (Sequent V)))
      (Γ := (List.zipWith Atom.eq es es').map (encAtom A.toArithTemplates)) hT1
      (e := 3 + k * (A.d₀ + 2)) (D := compileDepth A.d₀ (k + 1)) (by omega) (by omega)
      (by
        intro F hF
        obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hF
        obtain ⟨a, ha, a', ha', rfl⟩ := Congr.exists_of_mem_zipWith_eq hP
        exact ⟨_, _, _, _, rfl, (op a ha).1, (op' a' ha').1, (op a ha).2.1, (op' a' ha').2.1⟩)
      (by
        rw [List.length_map, List.length_zipWith]
        omega)
    have key := Congr.eqFormula_sumOf_list_congr A (encList A.toArithTemplates es)
      (encList A.toArithTemplates es')
      (by rw [length_encList, length_encList]; exact hlen) _ hT1
      (by rw [length_encList]; exact hm)
      (EncSize.forall_encList _ es _ op) (EncSize.forall_encList _ es' _ op')
      (fun i hi hi' => hder _ (Congr.eqFormula_mem_map_zipWith _ es es' i hi hi'))
      hΓd le_rfl hg (by omega) (by omega)
    exact key.mono_bounds le_rfl (Congr.bound_le A.c₀ Q hn1)
  · /-- Step 5 ($\prod$). The same with $\mathsf{Prod}_m$
    (\texttt{Congr.eqFormula\_prodOf\_list\_congr}). -/
    intro hc
    have hdep : opDepthList es + 1 ≤ c ∧ opDepthList es' + 1 ≤ c := by
      simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth] at hc
      omega
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have hcost : sizeList es + sizeList es' + 1 ≤ (Axiom.congrProd es es' hlen).cost := by
      change _ ≤ (Axiom.congrProd es es' hlen).judgement.weight
      simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
        Atom.size, Expr.size]
      omega
    generalize (Axiom.congrProd es es' hlen).cost = n at hcost ⊢
    have hn1 : 1 ≤ n := by omega
    have hT1 : 1 ≤ Q * n ^ Q := Nat.mul_le_mul hQ1 (Nat.one_le_pow _ _ hn1)
    have hnT : n ≤ Q * n ^ Q :=
      (Nat.le_self_pow (by omega) n).trans (Nat.le_mul_of_pos_left _ hQ1)
    have hDk : compileDepth A.d₀ (k + 1) = k * (A.d₀ + 2) + 3 * (A.d₀ + 2) + 8 := by
      unfold compileDepth
      ring
    have op : ∀ a ∈ es, Congr.Operand (∅ : Set (Sequent V)) (Q * n ^ Q)
        (3 + k * (A.d₀ + 2)) (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a).2 :=
      fun a ha => by
        have h1 := opDepthList_le_iff.1 le_rfl a ha
        have h2 := Expr.size_le_sizeList ha
        exact hQ V a k n _ (by omega) (by omega) (by omega) (by omega)
    have op' : ∀ a ∈ es', Congr.Operand (∅ : Set (Sequent V)) (Q * n ^ Q)
        (3 + k * (A.d₀ + 2)) (compileDepth A.d₀ (k + 1)) (enc A.toArithTemplates a).2 :=
      fun a ha => by
        have h1 := opDepthList_le_iff.1 le_rfl a ha
        have h2 := Expr.size_le_sizeList ha
        exact hQ V a k n _ (by omega) (by omega) (by omega) (by omega)
    have hm : es.length ≤ Q * n ^ Q := by
      have := Expr.length_le_sizeList es
      omega
    obtain ⟨hΓd, hg, hder⟩ := Congr.ctx_derives (hyps := (∅ : Set (Sequent V)))
      (Γ := (List.zipWith Atom.eq es es').map (encAtom A.toArithTemplates)) hT1
      (e := 3 + k * (A.d₀ + 2)) (D := compileDepth A.d₀ (k + 1)) (by omega) (by omega)
      (by
        intro F hF
        obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hF
        obtain ⟨a, ha, a', ha', rfl⟩ := Congr.exists_of_mem_zipWith_eq hP
        exact ⟨_, _, _, _, rfl, (op a ha).1, (op' a' ha').1, (op a ha).2.1, (op' a' ha').2.1⟩)
      (by
        rw [List.length_map, List.length_zipWith]
        omega)
    have key := Congr.eqFormula_prodOf_list_congr A (encList A.toArithTemplates es)
      (encList A.toArithTemplates es')
      (by rw [length_encList, length_encList]; exact hlen) _ hT1
      (by rw [length_encList]; exact hm)
      (EncSize.forall_encList _ es _ op) (EncSize.forall_encList _ es' _ op')
      (fun i hi hi' => hder _ (Congr.eqFormula_mem_map_zipWith _ es es' i hi hi'))
      hΓd le_rfl hg (by omega) (by omega)
    exact key.mono_bounds le_rfl (Congr.bound_le A.c₀ Q hn1)

end Cert

end TC0SubExp
