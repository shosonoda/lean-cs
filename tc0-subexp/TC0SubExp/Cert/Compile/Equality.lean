import TC0SubExp.Cert.Compile.Size

/-!
# Compile: the equality axioms that do not involve the templates

`compile_equality`: reflexivity, symmetry, transitivity, congruence of negation, transport of
nonnegativity; introduction and elimination of the equality formula.

Part of the compile theorem of the certified arithmetic calculus (`Cert.compile`, the precise
form of Lemma `lem:arith`); the statements were fixed in the design stage.

## The generic PTK facts (an API for the other compile lemmas)

Bits. `Cert.magAt x i` is the magnitude bit of an interface at a position `i : ℕ`, the constant
false above the width; it is the `i`-th magnitude bit of every padding of `x`
(`Cert.resize_mag`, `Cert.pad_mag`). `Cert.eqArgs x y` is the list of the equivalences whose
conjunction is `eqFormula x y` (`Cert.eqFormula_eq`); `Cert.size_eqFormula_le` and
`Cert.depth_eqFormula_le` bound its size by `3 (N + 1)^2` and its depth by `max(dp, 1) + 4`,
where `N = |x| + |y|` is the total size of the two interfaces.

Bit level (`F ⟺ G` under a context is the pair `F, Γ ⟹ G, Δ` and `G, Γ ⟹ F, Δ`):
`PTK.Derives.imp_refl`, `PTK.Derives.imp_trans` (symmetry is the exchange of the two
components).

The equivalence formula: `PTK.Derives.iffFormula_elim` (`iffFormula F G, F ⟹ G` and
`iffFormula F G, G ⟹ F`, size `15 (|F| + |G|) + 21`, no new depth),
`PTK.Derives.iffFormula_intro` (from `F, Γ ⟹ G, Δ` and `G, Γ ⟹ F, Δ`; overhead
`6 (|F| + |G| + |Γ| + |Δ|) + 16`).

The equality formula, for interfaces of two arbitrary widths:

* elimination, `PTK.Derives.eqFormula_elim_sign` and `PTK.Derives.eqFormula_elim_mag`:
  `eqFormula x y, x.sign ⟹ y.sign` and `eqFormula x y, magAt x i ⟹ magAt y i` for **every**
  `i : ℕ`, and their converses, with depth `dp (eqFormula x y)` and size `60 (N + 1)^2`;
  with a context (`eqFormula x y ∈ Γ`), `PTK.Derives.eqFormula_elim_sign_ctx` and
  `PTK.Derives.eqFormula_elim_mag_ctx`: `magAt x i, Γ ⟹ magAt y i, Δ` with no new depth and
  size `61 (N + 1)^2 + |Γ| + |Δ|`;
* introduction, `PTK.Derives.eqFormula_intro`: from derivations of size `s` of the
  equivalences of the sign bits and of the magnitude bits `i < max B B'` under `Γ`, `Δ`, the
  sequent `Γ ⟹ eqFormula x y, Δ` with size `N (2 s + 8 (N + |Γ| + |Δ|) + 23)`;
* the same two facts for the list of sequents `x ≐ y` (`Cert.mem_eqSeqs_iff`):
  `PTK.Derives.eqSeqs_of_eqFormula` (every `T ∈ x ≐ y` with the context `Γ`, `Δ`, the form
  of the hypotheses of `Derives.addCtx`) and `PTK.Derives.eqFormula_of_eqSeqs` (from the
  conclusion `x ≐ y` of a law to the formula);
* `PTK.Derives.eqFormula_refl`, `eqFormula_symm`, `eqFormula_trans`, `eqFormula_neg`,
  `eqFormula_nonneg`: the five axioms for arbitrary interfaces, with sizes `50 (N + 1)^2`,
  `183 (N + 1)^3`, `400 (N + 1)^3`, `2000 (N + 1)^4`, `90 (N + 1)^2`.

Lists of formulas: `PTK.Derives.and_right`, `PTK.Derives.or_left_list` (the rules conjunction
right and disjunction left for a list, uniform size of the premises),
`PTK.Derives.and_iff_elim`.

The file is a skeleton: the main statements are proved from small auxiliary lemmas left as
holes (one hole per declaration, with a `-- HINT:` comment).
-/

namespace TC0SubExp

universe u

/-! ## Bits of interfaces and the arguments of the equality formula -/

namespace Cert

section Bits

open Formula

variable {V : Type u} {B B' : ℕ}

/-! ### The magnitude bit at a position `i : ℕ` -/

/-- The magnitude bit of an interface at the position `i : ℕ`: the bit `x.mag i` for `i < B`
and the constant false above the width. It is the `i`-th magnitude bit of every padding of
`x` (`Cert.resize_mag`, `Cert.pad_mag`). -/
@[blueprint "def:cert-eq-magat"
  (statement := /-- For a $B$-interface $x$ and $i\in\mathbb N$, the \emph{magnitude bit at
    position $i$} is $x_{[i]}:=x_i$ for $i<B$ and $x_{[i]}:=\bot$ for $i\ge B$. For every
    width $W$ and every $i<W$ it is the $i$-th magnitude bit of $\mathrm{pad}_W(x)$. -/)]
def magAt (x : Interface V B) (i : ℕ) : Formula V :=
  if h : i < B then x.mag ⟨i, h⟩ else Formula.bot

-- HINT: `rfl` (after unfolding `resize` and `magAt` both sides are the same
-- `if h : ↑i < B then x.mag ⟨↑i, h⟩ else Formula.bot`); otherwise `simp [resize, magAt]`.
@[blueprint "aux:cert-eq-resize-mag"
  (statement := /-- For a $B$-interface $x$, a width $W$ and $i<W$: the $i$-th magnitude bit
    of $x$ resized to the width $W$ is $x_{[i]}$. -/)]
lemma resize_mag (x : Interface V B) (W : ℕ) (i : Fin W) : (resize x W).mag i = magAt x i := by
  simp [resize, magAt]

-- HINT: `rfl` (after unfolding `Interface.pad` and `magAt` both sides are the same
-- `if h : ↑i < B then x.mag ⟨↑i, h⟩ else Formula.bot`); otherwise `simp [Interface.pad, magAt]`.
@[blueprint "aux:cert-eq-pad-mag"
  (statement := /-- For a $B$-interface $x$, $B\le B'$ and $i<B'$: the $i$-th magnitude bit of
    $\mathrm{pad}_{B'}(x)$ is $x_{[i]}$. -/)]
lemma pad_mag (x : Interface V B) (h : B ≤ B') (i : Fin B') : (x.pad h).mag i = magAt x i := by
  simp [Interface.pad, magAt]

-- HINT: `simp [magAt, h]` (the `if` of `magAt` is decided by `h`).
@[blueprint "aux:cert-eq-magat-lt"
  (statement := /-- For $i<B$: $x_{[i]}=x_i$. -/)]
lemma magAt_of_lt (x : Interface V B) {i : ℕ} (h : i < B) : magAt x i = x.mag ⟨i, h⟩ := by
  simp [magAt, h]

-- HINT: `simp [magAt, Nat.not_lt.2 h]` (the `if` of `magAt` is decided by `¬ i < B`).
@[blueprint "aux:cert-eq-magat-le"
  (statement := /-- For $i\ge B$: $x_{[i]}=\bot$. -/)]
lemma magAt_of_le (x : Interface V B) {i : ℕ} (h : B ≤ i) : magAt x i = Formula.bot := by
  simp [magAt, Nat.not_lt.2 h]

-- HINT: `rfl` (`Interface.neg` does not change the field `mag`); otherwise
-- `simp [magAt, Interface.neg]`.
@[blueprint "aux:cert-eq-magat-neg"
  (statement := /-- Negation does not change the magnitude bits:
    $\mathsf{Neg}(x)_{[i]}=x_{[i]}$. -/)]
lemma magAt_neg (x : Interface V B) (i : ℕ) : magAt x.neg i = magAt x i := by
  simp [magAt, Interface.neg]

/-! ### Sizes and depths of the bits -/

-- HINT: `simp only [Interface.size, Interface.bits, sizeList_cons]` (or `rfl`).
@[blueprint "aux:cert-eq-size-sign-mags"
  (statement := /-- The size of an interface is the size of its sign bit plus the total size
    of its magnitude bits. -/)]
lemma size_eq_sign_add_mags (x : Interface V B) : x.size = x.sign.size + sizeList x.mags := by
  simp only [Interface.size, Interface.bits, sizeList_cons]

-- HINT: `simp only [Interface.depth, Interface.bits, depthList_cons]` (or `rfl`).
@[blueprint "aux:cert-eq-depth-sign-mags"
  (statement := /-- The depth of an interface is the maximum of the depth of its sign bit and
    of the depths of its magnitude bits. -/)]
lemma depth_eq_max_sign_mags (x : Interface V B) :
    x.depth = max x.sign.depth (depthList x.mags) := by
  simp only [Interface.depth, Interface.bits, depthList_cons]

-- HINT: `simp [Interface.mags]` (`List.length_ofFn`).
@[blueprint "aux:cert-eq-length-mags"
  (statement := /-- A $B$-interface has $B$ magnitude bits. -/)]
lemma length_mags (x : Interface V B) : x.mags.length = B := by
  simp [Interface.mags]

-- HINT: `rw [magAt_of_lt x h]`, then `exact List.mem_ofFn.2 ⟨⟨i, h⟩, rfl⟩`
-- (`x.mags` is `List.ofFn x.mag` by definition; `unfold Interface.mags` first if needed).
@[blueprint "aux:cert-eq-magat-mem"
  (statement := /-- For $i<B$ the formula $x_{[i]}$ is in the list of the magnitude bits of
    $x$. -/)]
lemma magAt_mem_mags (x : Interface V B) {i : ℕ} (h : i < B) : magAt x i ∈ x.mags := by
  rw [magAt_of_lt x h]
  exact List.mem_ofFn.2 ⟨⟨i, h⟩, rfl⟩

-- HINT: `unfold Interface.mags at h`, `obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h`, then
-- `exact ⟨i, i.2, (magAt_of_lt x i.2).symm⟩`.
@[blueprint "aux:cert-eq-mem-mags"
  (statement := /-- Every formula of the list of the magnitude bits of a $B$-interface $x$ is
    $x_{[i]}$ for some $i<B$. -/)]
lemma exists_of_mem_mags {x : Interface V B} {A : Formula V} (h : A ∈ x.mags) :
    ∃ i, i < B ∧ A = magAt x i := by
  unfold Interface.mags at h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
  exact ⟨i, i.2, (magAt_of_lt x i.2).symm⟩

-- HINT: `have h := length_le_sizeList x.bits`, then
-- `simpa [Interface.bits, Interface.mags, Interface.size] using h`
-- (the list `x.sign :: List.ofFn x.mag` has `B + 1` entries: `List.length_cons`,
-- `List.length_ofFn`).
@[blueprint "aux:cert-eq-width-le-size"
  (statement := /-- A $B$-interface has size at least $B+1$ (every bit formula has at least
    one symbol). -/)]
lemma width_succ_le_size (x : Interface V B) : B + 1 ≤ x.size := by
  have h := length_le_sizeList x.bits
  simpa [Interface.bits, Interface.mags, Interface.size] using h

-- HINT: `have h := size_eq_sign_add_mags x`, then `omega`.
@[blueprint "aux:cert-eq-size-sign-le"
  (statement := /-- The sign bit of an interface is at most as large as the interface. -/)]
lemma size_sign_le (x : Interface V B) : x.sign.size ≤ x.size := by
  have h := size_eq_sign_add_mags x
  omega

-- HINT: `have h2 := size_eq_sign_add_mags x`; `by_cases h : i < B`.
-- Case `i < B`: `have h1 := size_le_sizeList (magAt_mem_mags x h)`, `omega`.
-- Case `¬ i < B`: `rw [magAt_of_le x (Nat.le_of_not_lt h)]`, `have h3 := size_pos x.sign`,
-- `simp only [size_thr, sizeList_nil]`, `omega` (`Formula.bot` is `thr 1 []`, of size `1`).
@[blueprint "aux:cert-eq-size-magat-le"
  (statement := /-- For every $i\in\mathbb N$: $|x_{[i]}|\le|x|$. -/)]
lemma size_magAt_le (x : Interface V B) (i : ℕ) : (magAt x i).size ≤ x.size := by
  have h2 := size_eq_sign_add_mags x
  by_cases h : i < B
  · have h1 := size_le_sizeList (magAt_mem_mags x h)
    omega
  · rw [magAt_of_le x (Nat.le_of_not_lt h)]
    have h3 := size_pos x.sign
    simp only [Formula.bot, size_thr, sizeList_nil]
    omega

-- HINT: `have h := depth_eq_max_sign_mags x`, then `omega` (which knows `max`).
@[blueprint "aux:cert-eq-depth-sign-le"
  (statement := /-- The sign bit of an interface has at most the depth of the interface. -/)]
lemma depth_sign_le (x : Interface V B) : x.sign.depth ≤ x.depth := by
  have h := depth_eq_max_sign_mags x
  omega

-- HINT: `have h2 := depth_eq_max_sign_mags x`; `by_cases h : i < B`.
-- Case `i < B`: `have h1 := depth_le_depthList (magAt_mem_mags x h)`, `omega`.
-- Case `¬ i < B`: `rw [magAt_of_le x (Nat.le_of_not_lt h)]`,
-- `simp only [depth_thr, depthList_nil]`, `omega` (`Formula.bot` is `thr 1 []`, of depth `1`).
@[blueprint "aux:cert-eq-depth-magat-le"
  (statement := /-- For every $i\in\mathbb N$:
    $\mathrm{dp}(x_{[i]})\le\max(\mathrm{dp}(x),1)$. -/)]
lemma depth_magAt_le (x : Interface V B) (i : ℕ) : (magAt x i).depth ≤ max x.depth 1 := by
  have h2 := depth_eq_max_sign_mags x
  by_cases h : i < B
  · have h1 := depth_le_depthList (magAt_mem_mags x h)
    omega
  · rw [magAt_of_le x (Nat.le_of_not_lt h)]
    simp only [depth_thr, depthList_nil]
    omega

/-! ### The equivalence formula -/

-- HINT: `simp only [iffFormula, depth_thr, depth_neg, depthList_cons, depthList_nil]`, then
-- `omega` (`iffFormula F G` is `thr 2 [thr 1 [neg F, G], thr 1 [neg G, F]]`).
@[blueprint "aux:cert-eq-depth-iff"
  (statement := /-- $\mathrm{dp}(F\leftrightarrow G)=\max(\mathrm{dp}F,\mathrm{dp}G)+3$. -/)]
lemma depth_iffFormula (F G : Formula V) :
    (iffFormula F G).depth = max F.depth G.depth + 3 := by
  simp only [iffFormula, depth_thr, depth_neg, depthList_cons, depthList_nil]
  omega

-- HINT: `simp only [iffFormula, size_thr, size_neg, sizeList_cons, sizeList_nil]`, then
-- `omega` (`iffFormula F G` is `thr 2 [thr 1 [neg F, G], thr 1 [neg G, F]]`).
@[blueprint "aux:cert-eq-size-iff"
  (statement := /-- $|F\leftrightarrow G|=2(|F|+|G|)+5$. -/)]
lemma size_iffFormula (F G : Formula V) : (iffFormula F G).size = 2 * (F.size + G.size) + 5 := by
  simp only [iffFormula, size_thr, size_neg, sizeList_cons, sizeList_nil]
  omega

/-! ### The arguments of the equality formula -/

/-- The list of the equivalences whose conjunction is `eqFormula x y`: the equivalence of the
sign bits and the equivalences of the magnitude bits at the positions `i < max B B'`. -/
@[blueprint "def:cert-eq-args"
  (statement := /-- For a $B$-interface $x$ and a $B'$-interface $y$, the list
    $\bigl(x^\pm\leftrightarrow y^\pm,\ x_{[0]}\leftrightarrow y_{[0]},\dots,
    x_{[W-1]}\leftrightarrow y_{[W-1]}\bigr)$, $W=\max(B,B')$, of the arguments of the
    conjunction $\mathrm{Eq}(x,y)$. -/)]
def eqArgs (x : Interface V B) (y : Interface V B') : List (Formula V) :=
  iffFormula x.sign y.sign ::
    (List.finRange (max B B')).map fun i : Fin (max B B') =>
      iffFormula (magAt x i) (magAt y i)

-- HINT: `rfl` (unfold `eqFormula`, `eqArgs`, `resize`, `magAt`: the magnitude bit `i` of
-- `resize x (max B B')` is `magAt x i` by definition).
@[blueprint "aux:cert-eq-formula-eq"
  (statement := /-- $\mathrm{Eq}(x,y)$ is the conjunction of the list of the equivalences
    $x^\pm\leftrightarrow y^\pm$ and $x_{[i]}\leftrightarrow y_{[i]}$, $i<\max(B,B')$. -/)]
lemma eqFormula_eq (x : Interface V B) (y : Interface V B') :
    eqFormula x y = Formula.and (eqArgs x y) := by
  rfl

-- HINT: `exact List.mem_cons_self` (the first entry of `eqArgs x y`; `unfold eqArgs` first if
-- needed).
@[blueprint "aux:cert-eq-args-sign"
  (statement := /-- The equivalence of the sign bits is an argument of
    $\mathrm{Eq}(x,y)$. -/)]
lemma sign_mem_eqArgs (x : Interface V B) (y : Interface V B') :
    iffFormula x.sign y.sign ∈ eqArgs x y := by
  exact List.mem_cons_self

-- HINT: `unfold eqArgs`, then
-- `exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨i, h⟩, List.mem_finRange _, rfl⟩)`.
@[blueprint "aux:cert-eq-args-mag"
  (statement := /-- For $i<\max(B,B')$ the equivalence $x_{[i]}\leftrightarrow y_{[i]}$ is an
    argument of $\mathrm{Eq}(x,y)$. -/)]
lemma magAt_mem_eqArgs (x : Interface V B) (y : Interface V B') {i : ℕ} (h : i < max B B') :
    iffFormula (magAt x i) (magAt y i) ∈ eqArgs x y := by
  unfold eqArgs
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨i, h⟩, List.mem_finRange _, rfl⟩)

-- HINT: `unfold eqArgs at h`; `rcases List.mem_cons.1 h with rfl | h`. First case:
-- `exact Or.inl rfl`. Second case: `obtain ⟨i, -, rfl⟩ := List.mem_map.1 h`, then
-- `exact Or.inr ⟨i, i.2, rfl⟩`.
@[blueprint "aux:cert-eq-args-cases"
  (statement := /-- Every argument of $\mathrm{Eq}(x,y)$ is the equivalence of the sign bits
    or the equivalence $x_{[i]}\leftrightarrow y_{[i]}$ for some $i<\max(B,B')$. -/)]
lemma eq_of_mem_eqArgs {x : Interface V B} {y : Interface V B'} {A : Formula V}
    (h : A ∈ eqArgs x y) :
    A = iffFormula x.sign y.sign ∨
      ∃ i, i < max B B' ∧ A = iffFormula (magAt x i) (magAt y i) := by
  unfold eqArgs at h
  rcases List.mem_cons.1 h with rfl | h
  · exact Or.inl rfl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨i, i.2, rfl⟩

-- HINT: `simp [eqArgs]` (`List.length_cons`, `List.length_map`, `List.length_finRange`).
@[blueprint "aux:cert-eq-args-length"
  (statement := /-- $\mathrm{Eq}(x,y)$ has $\max(B,B')+1$ arguments. -/)]
lemma length_eqArgs (x : Interface V B) (y : Interface V B') :
    (eqArgs x y).length = max B B' + 1 := by
  simp [eqArgs]

-- HINT: `rcases eq_of_mem_eqArgs h with rfl | ⟨i, -, rfl⟩ <;> rw [size_iffFormula]`.
-- First goal: `have h1 := size_sign_le x`, `have h2 := size_sign_le y`, `omega`.
-- Second goal: `have h1 := size_magAt_le x i`, `have h2 := size_magAt_le y i`, `omega`.
@[blueprint "aux:cert-eq-args-size"
  (statement := /-- Every argument of $\mathrm{Eq}(x,y)$ has size at most
    $2(|x|+|y|)+5$. -/)]
lemma size_le_of_mem_eqArgs {x : Interface V B} {y : Interface V B'} {A : Formula V}
    (h : A ∈ eqArgs x y) : A.size ≤ 2 * (x.size + y.size) + 5 := by
  rcases eq_of_mem_eqArgs h with rfl | ⟨i, -, rfl⟩
  · rw [size_iffFormula]
    have h1 := size_sign_le x
    have h2 := size_sign_le y
    omega
  · rw [size_iffFormula]
    have h1 := size_magAt_le x i
    have h2 := size_magAt_le y i
    omega

-- HINT: `rcases eq_of_mem_eqArgs h with rfl | ⟨i, -, rfl⟩ <;> rw [depth_iffFormula]`.
-- First goal: `have h1 := depth_sign_le x`, `have h2 := depth_sign_le y`, `omega`.
-- Second goal: `have h1 := depth_magAt_le x i`, `have h2 := depth_magAt_le y i`, `omega`.
@[blueprint "aux:cert-eq-args-depth"
  (statement := /-- Every argument of $\mathrm{Eq}(x,y)$ has depth at most
    $\max(\mathrm{dp}(x),\mathrm{dp}(y),1)+3$. -/)]
lemma depth_le_of_mem_eqArgs {x : Interface V B} {y : Interface V B'} {A : Formula V}
    (h : A ∈ eqArgs x y) : A.depth ≤ max (max x.depth y.depth) 1 + 3 := by
  rcases eq_of_mem_eqArgs h with rfl | ⟨i, -, rfl⟩ <;> rw [depth_iffFormula]
  · have h1 := depth_sign_le x
    have h2 := depth_sign_le y
    omega
  · have h1 := depth_magAt_le x i
    have h2 := depth_magAt_le y i
    omega

-- HINT: induction on `As`. `nil`: `simp`. `cons A As ih`:
-- `have h1 := h A List.mem_cons_self`,
-- `have h2 := ih fun C hC => h C (List.mem_cons_of_mem _ hC)`,
-- `simp only [sizeList_cons, List.length_cons, Nat.add_mul, Nat.one_mul]`, `omega`.
@[blueprint "aux:cert-eq-sizelist-le"
  (statement := /-- If every formula of a list of $m$ formulas has size at most $M$, the list
    has total size at most $m\,M$. -/)]
lemma sizeList_le_length_mul {As : List (Formula V)} {M : ℕ} (h : ∀ A ∈ As, A.size ≤ M) :
    sizeList As ≤ As.length * M := by
  induction As with
  | nil => simp
  | cons A As ih =>
    have h1 := h A List.mem_cons_self
    have h2 := ih fun C hC => h C (List.mem_cons_of_mem _ hC)
    simp only [sizeList_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- HINT: `have h1 := sizeList_le_length_mul fun A hA => size_le_of_mem_eqArgs (x := x) (y := y) hA`,
-- `rw [length_eqArgs] at h1`, `have h2 := width_succ_le_size x`,
-- `have h3 := width_succ_le_size y`, then
-- `exact h1.trans (Nat.mul_le_mul_right _ (by omega))` (`max B B' + 1 ≤ x.size + y.size`).
@[blueprint "aux:cert-eq-args-sizelist"
  (statement := /-- With $N=|x|+|y|$, the arguments of $\mathrm{Eq}(x,y)$ have total size at
    most $N(2N+5)$. -/)]
lemma sizeList_eqArgs_le (x : Interface V B) (y : Interface V B') :
    sizeList (eqArgs x y) ≤ (x.size + y.size) * (2 * (x.size + y.size) + 5) := by
  have h1 := sizeList_le_length_mul fun A hA => size_le_of_mem_eqArgs (x := x) (y := y) hA
  rw [length_eqArgs] at h1
  have h2 := width_succ_le_size x
  have h3 := width_succ_le_size y
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

-- HINT: `rw [eqFormula_eq, size_thr]`, `have h := sizeList_eqArgs_le x y`, then
-- `nlinarith [h]` (`N (2N + 5) + 1 ≤ 3 (N + 1)^2`).
@[blueprint "aux:cert-eq-formula-size"
  (statement := /-- With $N=|x|+|y|$: $|\mathrm{Eq}(x,y)|\le3\,(N+1)^2$. -/)]
lemma size_eqFormula_le (x : Interface V B) (y : Interface V B') :
    (eqFormula x y).size ≤ 3 * (x.size + y.size + 1) ^ 2 := by
  rw [eqFormula_eq, size_thr]
  have h := sizeList_eqArgs_le x y
  nlinarith [h]

-- HINT: `rw [eqFormula_eq, depth_thr]`.
@[blueprint "aux:cert-eq-formula-depth-eq"
  (statement := /-- The depth of $\mathrm{Eq}(x,y)$ is one more than the largest depth of its
    arguments. -/)]
lemma depth_eqFormula_eq (x : Interface V B) (y : Interface V B') :
    (eqFormula x y).depth = depthList (eqArgs x y) + 1 := by
  rw [eqFormula_eq, depth_thr]

-- HINT: `rw [depth_eqFormula_eq]`, then
-- `exact Nat.succ_le_succ (depthList_le_iff.2 fun A hA => depth_le_of_mem_eqArgs hA)`.
@[blueprint "aux:cert-eq-formula-depth"
  (statement := /-- $\mathrm{dp}(\mathrm{Eq}(x,y))\le\max(\mathrm{dp}(x),\mathrm{dp}(y),1)+4$
    (the constant $\bot$ of the padding has depth $1$). -/)]
lemma depth_eqFormula_le (x : Interface V B) (y : Interface V B') :
    (eqFormula x y).depth ≤ max (max x.depth y.depth) 1 + 4 := by
  rw [depth_eqFormula_eq]
  exact Nat.succ_le_succ (depthList_le_iff.2 fun A hA => depth_le_of_mem_eqArgs hA)

/-! ### The sequents of the equality judgement `x ≐ y` -/

/-- The sequents of the equality judgement `x ≐ y` are the two implications between the sign
bits and the two implications between the magnitude bits at the positions `i < max B B'`. -/
@[blueprint "aux:cert-eq-mem-eqseqs"
  (statement := /-- For a $B$-interface $x$ and a $B'$-interface $y$, a sequent belongs to the
    equality judgement $x\doteq y$ iff it is $x^\pm\Rightarrow y^\pm$ or
    $y^\pm\Rightarrow x^\pm$, or $x_{[i]}\Rightarrow y_{[i]}$ or
    $y_{[i]}\Rightarrow x_{[i]}$ for some $i<\max(B,B')$. -/)]
lemma mem_eqSeqs_iff {x : Interface V B} {y : Interface V B'} {T : Sequent V} :
    T ∈ (x ≐ y) ↔ (T = ([x.sign] ⟹ [y.sign]) ∨ T = ([y.sign] ⟹ [x.sign])) ∨
      ∃ i, i < max B B' ∧
        (T = ([magAt x i] ⟹ [magAt y i]) ∨ T = ([magAt y i] ⟹ [magAt x i])) := by
  unfold Interface.eqSeqs Formula.iffSeqs
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_finRange, true_and,
    List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨i, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, i.2, h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨i, hi⟩, h⟩

/-! ### The negative of an interface -/

-- HINT: `rfl` (the field `sign` of `Interface.neg x`).
@[blueprint "aux:cert-eq-neg-sign"
  (statement := /-- The sign bit of $\mathsf{Neg}(x)$ is
    $\neg x^\pm\wedge\bigvee_{i<B}x_i$. -/)]
lemma neg_sign (x : Interface V B) :
    x.neg.sign = Formula.and [Formula.neg x.sign, Formula.or x.mags] := by
  rfl

-- HINT: `rw [neg_sign]`, `simp only [depth_thr, depth_neg, depthList_cons, depthList_nil]`,
-- then `omega` (which knows `max`).
@[blueprint "aux:cert-eq-neg-sign-depth"
  (statement := /-- The sign bit of $\mathsf{Neg}(x)$ has depth
    $\max(\mathrm{dp}(x^\pm)+1,\ \max_i\mathrm{dp}(x_i)+1)+1$. -/)]
lemma depth_neg_sign (x : Interface V B) :
    x.neg.sign.depth = max (x.sign.depth + 1) (depthList x.mags + 1) + 1 := by
  rw [neg_sign]
  simp only [depth_thr, depth_neg, depthList_cons, depthList_nil]
  omega

-- HINT: `have h1 := depth_eq_max_sign_mags x`, `have h2 := depth_eq_max_sign_mags x.neg`,
-- `have h3 := depth_neg_sign x`, `have h4 : x.neg.mags = x.mags := rfl`, `rw [h4] at h2`, then
-- `omega`.
@[blueprint "aux:cert-eq-neg-depth"
  (statement := /-- $\mathrm{dp}(\mathsf{Neg}(x))=\mathrm{dp}(x)+2$. -/)]
lemma depth_neg_eq (x : Interface V B) : x.neg.depth = x.depth + 2 := by
  have h1 := depth_eq_max_sign_mags x
  have h2 := depth_eq_max_sign_mags x.neg
  have h3 := depth_neg_sign x
  have h4 : x.neg.mags = x.mags := rfl
  rw [h4] at h2
  omega

-- HINT: `have h1 := size_eq_sign_add_mags x`, `have h2 := size_eq_sign_add_mags x.neg`,
-- `have h3 := size_pos x.sign`, `have h4 : x.neg.mags = x.mags := rfl`,
-- `rw [h4, neg_sign] at h2`,
-- `simp only [size_thr, size_neg, sizeList_cons, sizeList_nil] at h2`, then `omega`
-- (`|Neg(x)| = |x| + (total size of the magnitude bits) + 3`).
@[blueprint "aux:cert-eq-neg-size"
  (statement := /-- $|\mathsf{Neg}(x)|\le2\,|x|+2$. -/)]
lemma size_neg_le (x : Interface V B) : x.neg.size ≤ 2 * x.size + 2 := by
  have h1 := size_eq_sign_add_mags x
  have h2 := size_eq_sign_add_mags x.neg
  have h3 := size_pos x.sign
  have h4 : x.neg.mags = x.mags := rfl
  rw [h4, neg_sign] at h2
  simp only [size_thr, size_neg, sizeList_cons, sizeList_nil] at h2
  omega

end Bits

/-! ### Size inequalities -/

-- HINT: `have h : 21 * S ≤ 21 * (n * (2 * n + 5)) := Nat.mul_le_mul_left 21 hS`, then
-- `nlinarith [h]` (`21 n (2n + 5) = 42 n² + 105 n ≤ 60 n² + 120 n + 60`).
@[blueprint "aux:cert-eq-elim-size"
  (statement := /-- For natural numbers with $S\le n(2n+5)$: $21\,S\le60\,(n+1)^2$. -/)]
lemma eqElim_size_le (n S : ℕ) (hS : S ≤ n * (2 * n + 5)) : 21 * S ≤ 60 * (n + 1) ^ 2 := by
  have h : 21 * S ≤ 21 * (n * (2 * n + 5)) := Nat.mul_le_mul_left 21 hS
  nlinarith [h]

-- HINT: `have h : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)`, then `omega`.
@[blueprint "aux:cert-eq-elim-bot-size"
  (statement := /-- For natural numbers with $e\le3(n+1)^2$: $3+(e+3)\le60\,(n+1)^2$. -/)]
lemma eqElim_bot_size_le (n e : ℕ) (he : e ≤ 3 * (n + 1) ^ 2) :
    3 + (e + 3) ≤ 60 * (n + 1) ^ 2 := by
  have h : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  omega

-- HINT: `have h : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) (n + 1)`, then `omega`.
@[blueprint "aux:cert-eq-ctx-size"
  (statement := /-- For natural numbers with $f\le n$:
    $60\,(n+1)^2+(f+g+1)\le61\,(n+1)^2+g$. -/)]
lemma eqCtx_size_le (n f g : ℕ) (hf : f ≤ n) :
    60 * (n + 1) ^ 2 + (f + g + 1) ≤ 61 * (n + 1) ^ 2 + g := by
  have h : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) (n + 1)
  omega

-- HINT: `have h1 := Nat.mul_le_mul_right (2 * s + 6 * (a + b + g₁ + g₂) + 16) hL`,
-- `have h2 : g₁ + g₂ ≤ (a + b) * (g₁ + g₂) := Nat.le_mul_of_pos_left _ hn`, then
-- `nlinarith [h1, h2, he]`. (With `n = a + b`, `g = g₁ + g₂`: the left side is at most
-- `n (2s + 6(n + g) + 16) + g + n (2n + 5) + 2`, the right side is `n (2s + 8(n + g) + 23)`,
-- and the difference is `(2n - 1) g + 2 (n - 1) ≥ 0`.)
@[blueprint "aux:cert-eq-intro-size"
  (statement := /-- For natural numbers with $n=a+b\ge1$, $L\le n$ and $e\le n(2n+5)$, and
    $g=g_1+g_2$:
    $L\,(2s+6(n+g)+16)+(g_1+(e+1+g_2)+1)\le n\,(2s+8(n+g)+23)$. -/)]
lemma eqIntro_size_le (L a b s g₁ g₂ e : ℕ) (hL : L ≤ a + b) (hn : 1 ≤ a + b)
    (he : e ≤ (a + b) * (2 * (a + b) + 5)) :
    L * (2 * s + 6 * (a + b + g₁ + g₂) + 16) + (g₁ + (e + 1 + g₂) + 1) ≤
      (a + b) * (2 * s + 8 * (a + b + g₁ + g₂) + 23) := by
  have h1 := Nat.mul_le_mul_right (2 * s + 6 * (a + b + g₁ + g₂) + 16) hL
  have h2 : g₁ + g₂ ≤ (a + b) * (g₁ + g₂) := Nat.le_mul_of_pos_left _ hn
  nlinarith [h1, h2, he]

-- HINT: `nlinarith [Nat.zero_le (X * X), Nat.zero_le X]` (the left side is `40 X² + 50 X`,
-- the right side `50 X² + 100 X + 50`); or `ring_nf` first.
@[blueprint "aux:cert-eq-refl-size"
  (statement := /-- For every natural number $X$:
    $(X+X)\,(2(2X+1)+8(X+X)+23)\le50\,(X+1)^2$. -/)]
lemma eqRefl_size_le (X : ℕ) :
    (X + X) * (2 * (2 * X + 1) + 8 * (X + X) + 23) ≤ 50 * (X + 1) ^ 2 := by
  nlinarith [Nat.zero_le (X * X), Nat.zero_le X]

-- HINT: `have h1 : a + b + 1 ≤ (a + b + 1) ^ 2 := Nat.le_self_pow (by norm_num) _`, then
-- `calc _ ≤ (a + b + 1) * (183 * (a + b + 1) ^ 2) := Nat.mul_le_mul (by omega) (by omega)`
-- `  _ = 183 * (a + b + 1) ^ 3 := by ring`.
-- (With `m = a + b + 1`: `b + a ≤ m`, and the second factor is
-- `122 m² + 10 g + 8 (a + b) + 23 ≤ 152 m² + 8 m + 15 ≤ 183 m²` by `hg` and `h1`.)
@[blueprint "aux:cert-eq-symm-size"
  (statement := /-- For natural numbers with $m=a+b+1$ and $g\le3m^2$:
    $(b+a)\,(2(61m^2+g)+8(b+a+g)+23)\le183\,m^3$. -/)]
lemma eqSymm_size_le (a b g : ℕ) (hg : g ≤ 3 * (a + b + 1) ^ 2) :
    (b + a) * (2 * (61 * (a + b + 1) ^ 2 + g) + 8 * (b + a + g) + 23) ≤
      183 * (a + b + 1) ^ 3 := by
  have h1 : a + b + 1 ≤ (a + b + 1) ^ 2 := Nat.le_self_pow (by norm_num) (a + b + 1)
  have h2 : b + a ≤ a + b + 1 := by omega
  have h3 : 2 * (61 * (a + b + 1) ^ 2 + g) + 8 * (b + a + g) + 23 ≤
      183 * (a + b + 1) ^ 2 := by
    have hg' : g ≤ 3 * (a + b + 1) ^ 2 := hg
    have hba : b + a ≤ a + b + 1 := h2
    nlinarith [h1, hg', hba, Nat.zero_le (a + b + 1), Nat.zero_le g, Nat.zero_le (b + a)]
  calc (b + a) * (2 * (61 * (a + b + 1) ^ 2 + g) + 8 * (b + a + g) + 23)
      ≤ (a + b + 1) * (183 * (a + b + 1) ^ 2) := Nat.mul_le_mul h2 h3
    _ = 183 * (a + b + 1) ^ 3 := by ring

-- HINT: `have h3 := Nat.pow_le_pow_left (show a + b + 1 ≤ a + b + c + 1 by omega) 2`,
-- `have h4 := Nat.pow_le_pow_left (show b + c + 1 ≤ a + b + c + 1 by omega) 2`, then `omega`.
@[blueprint "aux:cert-eq-trans-ctx-size"
  (statement := /-- For natural numbers with $e_1\le3(a+b+1)^2$ and $e_2\le3(b+c+1)^2$:
    $e_1+e_2\le6\,(a+b+c+1)^2$. -/)]
lemma eqTrans_ctx_size_le (a b c e₁ e₂ : ℕ) (h₁ : e₁ ≤ 3 * (a + b + 1) ^ 2)
    (h₂ : e₂ ≤ 3 * (b + c + 1) ^ 2) : e₁ + e₂ ≤ 6 * (a + b + c + 1) ^ 2 := by
  have h3 := Nat.pow_le_pow_left (show a + b + 1 ≤ a + b + c + 1 by omega) 2
  have h4 := Nat.pow_le_pow_left (show b + c + 1 ≤ a + b + c + 1 by omega) 2
  omega

-- HINT: `have h3 := Nat.pow_le_pow_left (show a + b + 1 ≤ a + b + c + 1 by omega) 2`,
-- `have h4 := Nat.pow_le_pow_left (show b + c + 1 ≤ a + b + c + 1 by omega) 2`,
-- `have h5 : a + b + c + 1 ≤ (a + b + c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _`, then
-- `omega` (the left side is at most `122 m² + 5 g + 3 m ≤ 155 m²`, `m = a + b + c + 1`).
@[blueprint "aux:cert-eq-trans-step-size"
  (statement := /-- For natural numbers with $m=a+b+c+1$, $f\le a$, $k\le b$, $h\le c$ and
    $g\le6m^2$:
    $61(a+b+1)^2+g+(61(b+c+1)^2+g)+3(f+g+h+1)+2k\le160\,m^2$. -/)]
lemma eqTrans_step_size_le (a b c g f k h : ℕ) (hf : f ≤ a) (hk : k ≤ b) (hh : h ≤ c)
    (hg : g ≤ 6 * (a + b + c + 1) ^ 2) :
    61 * (a + b + 1) ^ 2 + g + (61 * (b + c + 1) ^ 2 + g) + 3 * (f + g + h + 1) + 2 * k ≤
      160 * (a + b + c + 1) ^ 2 := by
  have h3 := Nat.pow_le_pow_left (show a + b + 1 ≤ a + b + c + 1 by omega) 2
  have h4 := Nat.pow_le_pow_left (show b + c + 1 ≤ a + b + c + 1 by omega) 2
  have h5 : a + b + c + 1 ≤ (a + b + c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

-- HINT: `have h1 : a + b + c + 1 ≤ (a + b + c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _`,
-- then
-- `calc _ ≤ (a + b + c + 1) * (400 * (a + b + c + 1) ^ 2) :=`
-- `      Nat.mul_le_mul (by omega) (by omega)`
-- `  _ = 400 * (a + b + c + 1) ^ 3 := by ring`.
-- (With `m = a + b + c + 1`: `a + c ≤ m`, and the second factor is
-- `320 m² + 8 (a + c) + 8 g + 23 ≤ 368 m² + 8 m + 15 ≤ 400 m²` by `hg` and `h1`.)
@[blueprint "aux:cert-eq-trans-size"
  (statement := /-- For natural numbers with $m=a+b+c+1$ and $g\le6m^2$:
    $(a+c)\,(2\cdot160\,m^2+8(a+c+g)+23)\le400\,m^3$. -/)]
lemma eqTrans_size_le (a b c g : ℕ) (hg : g ≤ 6 * (a + b + c + 1) ^ 2) :
    (a + c) * (2 * (160 * (a + b + c + 1) ^ 2) + 8 * (a + c + g) + 23) ≤
      400 * (a + b + c + 1) ^ 3 := by
  have h1 : a + b + c + 1 ≤ (a + b + c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  calc (a + c) * (2 * (160 * (a + b + c + 1) ^ 2) + 8 * (a + c + g) + 23)
      ≤ (a + b + c + 1) * (400 * (a + b + c + 1) ^ 2) := by
        apply Nat.mul_le_mul
        · omega
        · omega
    _ = 400 * (a + b + c + 1) ^ 3 := by ring

-- HINT: `have h : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) (n + 1)`, then `omega`
-- (the left side is at most `76 (n + 1)² + 4 n + 12`).
@[blueprint "aux:cert-eq-nonneg-size"
  (statement := /-- For natural numbers with $f\le n$ and $e\le3(n+1)^2$:
    $61(n+1)^2+e+3(f+e+3)+(e+n+3)\le90\,(n+1)^2$. -/)]
lemma eqNonneg_size_le (n e f : ℕ) (hf : f ≤ n) (he : e ≤ 3 * (n + 1) ^ 2) :
    61 * (n + 1) ^ 2 + e + 3 * (f + e + 3) + (e + n + 3) ≤ 90 * (n + 1) ^ 2 := by
  have h : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) (n + 1)
  omega

-- HINT: `nlinarith [Nat.mul_le_mul_left B hy, Nat.mul_le_mul_right (n + g) hB,`
-- `Nat.mul_le_mul_right s hB, Nat.zero_le (B * g), Nat.zero_le (n * g), Nat.zero_le (n * n)]`.
-- (With `L = n + g`: `B s + s ≤ n s`, `B ysz ≤ B n ≤ B L` and `B L + L ≤ n L`, so the left side
-- is at most `n s + 11 n L + 5 n + 28`, and `1 ≤ n`.)
@[blueprint "aux:cert-eq-negsign-size"
  (statement := /-- For natural numbers with $B+1\le n$ and $y\le n$:
    $s+B\,(s+6y+5(n+g+1))+8(n+g)+33\le n\,(s+19(n+g)+42)$. -/)]
lemma negSign_size_le (B s n ysz g : ℕ) (hB : B + 1 ≤ n) (hy : ysz ≤ n) :
    s + B * (s + 6 * ysz + 5 * (n + g + 1)) + 8 * (n + g) + 33 ≤
      n * (s + 19 * (n + g) + 42) := by
  have h1 : B * s ≤ n * s := Nat.mul_le_mul_right s (by omega)
  have h2 : B * ysz ≤ B * n := Nat.mul_le_mul_left B hy
  have h3 : B * n ≤ B * (n + g) := Nat.mul_le_mul_left B (by omega)
  have h4 : B * (n + g) ≤ n * (n + g) := Nat.mul_le_mul_right (n + g) (by omega)
  have h5 : B * (5 * (n + g + 1)) ≤ n * (5 * (n + g + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith [h1, h2, h3, h4, h5, Nat.zero_le (B * g), Nat.zero_le (n * g),
    Nat.zero_le (n * n), Nat.zero_le (n * s), Nat.zero_le (n * g * 5)]

-- HINT: `have h1 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _`, then
-- `calc _ ≤ (n + 1) * (182 * (n + 1) ^ 2) := Nat.mul_le_mul (by omega) (by omega)`
-- `  _ = 182 * (n + 1) ^ 3 := by ring`.
-- (With `m = n + 1`: the second factor is `61 m² + 20 g + 19 n + 42 ≤ 121 m² + 42 m ≤ 182 m²`
-- by `hg` and `h1`.)
@[blueprint "aux:cert-eq-neg-step-size"
  (statement := /-- For natural numbers with $g\le3(n+1)^2$:
    $n\,(61(n+1)^2+g+19(n+g)+42)\le182\,(n+1)^3$. -/)]
lemma eqNeg_step_size_le (n g : ℕ) (hg : g ≤ 3 * (n + 1) ^ 2) :
    n * (61 * (n + 1) ^ 2 + g + 19 * (n + g) + 42) ≤ 182 * (n + 1) ^ 3 := by
  have h1 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) (n + 1)
  calc n * (61 * (n + 1) ^ 2 + g + 19 * (n + g) + 42)
      ≤ (n + 1) * (182 * (n + 1) ^ 2) := by
        apply Nat.mul_le_mul
        · omega
        · nlinarith [hg, h1, Nat.zero_le n, Nat.zero_le g]
    _ = 182 * (n + 1) ^ 3 := by ring

-- HINT: `have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 :=`
-- `  Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)`,
-- `have h2 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)`, then `omega`
-- (the left side is at most `364 m³ + 16 m + 16 + 24 m² + 23 ≤ 443 m³`, `m = n + 1`).
@[blueprint "aux:cert-eq-neg-inner-size"
  (statement := /-- For natural numbers with $N\le2n+4$, $g\le3(n+1)^2$ and
    $S\le182(n+1)^3$: $2S+8(N+g)+23\le500\,(n+1)^3$. -/)]
lemma eqNeg_inner_size_le (n N g S : ℕ) (hN : N ≤ 2 * n + 4) (hg : g ≤ 3 * (n + 1) ^ 2)
    (hS : S ≤ 182 * (n + 1) ^ 3) : 2 * S + 8 * (N + g) + 23 ≤ 500 * (n + 1) ^ 3 := by
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  have h2 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) (n + 1)
  have h3 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hN' : N ≤ 2 * (n + 1) + 2 := by omega
  have hg' : g ≤ 3 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul_left 3 h1
    omega
  have hS' : 2 * S ≤ 364 * (n + 1) ^ 3 := by
    have : 2 * S ≤ 2 * (182 * (n + 1) ^ 3) := Nat.mul_le_mul_left 2 hS
    omega
  have hN'' : 8 * N ≤ 32 * (n + 1) ^ 3 := by
    have h8N : 8 * N ≤ 8 * (2 * (n + 1) + 2) := Nat.mul_le_mul_left 8 hN'
    have h16 : 16 * (n + 1) ≤ 16 * (n + 1) ^ 3 := Nat.mul_le_mul_left 16 h2
    have h16' : 16 ≤ 16 * (n + 1) ^ 3 := by
      have := Nat.mul_le_mul_left 16 h3
      simpa using this
    omega
  have hg'' : 8 * g ≤ 24 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul_left 8 hg'
    omega
  have h23 : 23 ≤ 23 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul_left 23 h3
    simpa using this
  omega

-- HINT: `calc N * T ≤ (4 * (n + 1)) * (500 * (n + 1) ^ 3) := Nat.mul_le_mul (by omega) hT`
-- `_ = 2000 * (n + 1) ^ 4 := by ring`.
@[blueprint "aux:cert-eq-neg-outer-size"
  (statement := /-- For natural numbers with $N\le2n+4$ and $T\le500(n+1)^3$:
    $N\,T\le2000\,(n+1)^4$. -/)]
lemma eqNeg_outer_size_le (n N T : ℕ) (hN : N ≤ 2 * n + 4) (hT : T ≤ 500 * (n + 1) ^ 3) :
    N * T ≤ 2000 * (n + 1) ^ 4 := by
  calc N * T ≤ (4 * (n + 1)) * (500 * (n + 1) ^ 3) :=
        Nat.mul_le_mul (by omega) hT
    _ = 2000 * (n + 1) ^ 4 := by ring

-- HINT: `calc E ≤ E + r₁ + r₂ := by omega`
-- `_ ≤ n * (E + r₁ + r₂) := Nat.le_mul_of_pos_left _ hn`.
@[blueprint "aux:cert-eq-le-mul-add"
  (statement := /-- For natural numbers with $n\ge1$: $E\le n\,(E+r_1+r_2)$. -/)]
lemma eqNeg_le_mul_add_add (n E r₁ r₂ : ℕ) (hn : 1 ≤ n) : E ≤ n * (E + r₁ + r₂) := by
  calc E ≤ E + r₁ + r₂ := by omega
    _ ≤ n * (E + r₁ + r₂) := Nat.le_mul_of_pos_left _ hn

end Cert

/-! ## Generic PTK derivations -/

namespace PTK

open Formula Cert

variable {V : Type u} {hyps : Set (Sequent V)} {d s s₁ s₂ : ℕ} {F G H : Formula V}
  {Γ Δ : List (Formula V)} {B B' : ℕ}

/-! ### Equivalence of two formulas under a context: reflexivity and transitivity -/

-- HINT: `rw [Sequent.depth_mk] at hd`, then
-- `exact (depth_le_depthList hA).trans ((le_max_left _ _).trans hd)`.
@[blueprint "aux:cert-eq-depth-mem-ante"
  (statement := /-- If $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$ and $A\in\Gamma$, then
    $\mathrm{dp}(A)\le d$. -/)]
lemma depth_le_of_mem_ante {A : Formula V} (hA : A ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    A.depth ≤ d := by
  rw [Sequent.depth_mk] at hd
  exact (depth_le_depthList hA).trans ((le_max_left _ _).trans hd)

-- HINT: `refine ((Derives.ax F).mono_bounds ?_ le_rfl).weaken_of_depth_le`
-- `  (List.cons_subset_cons F (List.nil_subset Γ)) (List.cons_subset_cons F (List.nil_subset Δ))`
-- `  le_rfl`; the remaining goal `F.depth ≤ Sequent.depth (F :: Γ ⟹ F :: Δ)` is
-- `rw [Sequent.depth_cons_ante]`, `exact le_max_left _ _`.
@[blueprint "aux:cert-eq-imp-refl"
  (statement := /-- \emph{Reflexivity at the level of bits.} For a formula $F$ and lists
    $\Gamma,\Delta$, with $S=(F,\Gamma\Rightarrow F,\Delta)$:
    $\mathsf{PTK}[\mathrm{dp}(S),\ 2|F|+1+|S|]\vdash_{\mathcal H}S$. -/)]
theorem Derives.imp_refl (F : Formula V) (Γ Δ : List (Formula V)) :
    Derives hyps (Sequent.depth (F :: Γ ⟹ F :: Δ))
      (2 * F.size + 1 + Sequent.size (F :: Γ ⟹ F :: Δ)) (F :: Γ ⟹ F :: Δ) := by
  refine ((Derives.ax F).mono_bounds ?_ le_rfl).weaken_of_depth_le
    (List.cons_subset_cons F (List.nil_subset Γ))
    (List.cons_subset_cons F (List.nil_subset Δ)) le_rfl
  rw [Sequent.depth_cons_ante]
  exact le_max_left _ _

-- HINT: `have hd1 := h₁.depth_le`, `have hd2 := h₂.depth_le`, then
-- `refine (h₁.cut_of_subset h₂ (Γ := F :: Γ) (Δ := H :: Δ) (List.Subset.refl _)`
-- `  (List.subset_cons_self F Γ) (List.subset_cons_self H Δ) (List.Subset.refl _)).mono_bounds`
-- `  (max_le le_rfl ?_) le_rfl`, and the depth goal by `seq_arith` (that is,
-- `simp only [Sequent.depth_mk, depthList_cons] at *`, `omega`).
@[blueprint "aux:cert-eq-imp-trans"
  (statement := /-- \emph{Transitivity at the level of bits.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}F,\Gamma\Rightarrow G,\Delta$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}G,\Gamma\Rightarrow H,\Delta$, then, with
    $S=(F,\Gamma\Rightarrow H,\Delta)$:
    $\mathsf{PTK}[d,\ s_1+s_2+3|S|+2|G|]\vdash_{\mathcal H}S$. -/)]
theorem Derives.imp_trans (h₁ : Derives hyps d s₁ (F :: Γ ⟹ G :: Δ))
    (h₂ : Derives hyps d s₂ (G :: Γ ⟹ H :: Δ)) :
    Derives hyps d (s₁ + s₂ + 3 * Sequent.size (F :: Γ ⟹ H :: Δ) + 2 * G.size)
      (F :: Γ ⟹ H :: Δ) := by
  have hd1 := h₁.depth_le
  have hd2 := h₂.depth_le
  refine (h₁.cut_of_subset h₂ (Γ := F :: Γ) (Δ := H :: Δ) (List.Subset.refl _)
    (List.subset_cons_self F Γ) (List.subset_cons_self H Δ) (List.Subset.refl _)).mono_bounds
    (max_le le_rfl ?_) le_rfl
  simp only [Sequent.depth_mk, depthList_cons] at *
  omega

-- HINT: `have hd1 := h.depth_le`, then
-- `refine h.weaken_of_depth_le (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hA,`
-- `  List.cons_subset_cons F (List.nil_subset Γ)⟩)`
-- `  (List.cons_subset_cons G (List.nil_subset Δ)) ?_`,
-- and the depth goal by `seq_arith` (that is,
-- `simp only [Sequent.depth_mk, depthList_cons, depthList_nil] at *`, `omega`).
@[blueprint "aux:cert-eq-weaken-pair"
  (statement := /-- If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}A,F\Rightarrow G$, $A\in\Gamma$ and
    $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$, then, with
    $S=(F,\Gamma\Rightarrow G,\Delta)$: $\mathsf{PTK}[d,\ s+|S|]\vdash_{\mathcal H}S$
    (structural rule). -/)]
theorem Derives.weaken_pair {A : Formula V} (h : Derives hyps d s ([A, F] ⟹ [G])) (hA : A ∈ Γ)
    (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Derives hyps d (s + Sequent.size (F :: Γ ⟹ G :: Δ)) (F :: Γ ⟹ G :: Δ) := by
  have hd1 := h.depth_le
  refine h.weaken_of_depth_le
    (List.cons_subset.2 ⟨List.mem_cons_of_mem _ hA,
      List.cons_subset_cons F (List.nil_subset Γ)⟩)
    (List.cons_subset_cons G (List.nil_subset Δ)) ?_
  simp only [Sequent.depth_mk, depthList_cons, depthList_nil] at hd1 hd ⊢
  omega

/-! ### Conjunction right and disjunction left for a list -/

-- HINT: `have prem : ∀ P ∈ (Rule.andR As Γ Δ).premises, Derives hyps d t P := by`
-- `  intro P hP`, `have hP' : P ∈ As.map fun A => Γ ⟹ A :: Δ := hP`,
-- `  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hP'`, `exact h A hA`. Then
-- `have key := Derives.of_rule (hyps := hyps) (.andR As Γ Δ) (s := fun _ => t) prem`,
-- `rw [sum_map_const] at key`,
-- `have hlen : (Rule.andR As Γ Δ).premises.length = As.length := List.length_map _`,
-- `rw [hlen] at key`, `exact key` (the conclusion of the rule is `Γ ⟹ thr As.length As :: Δ`
-- by definition).
@[blueprint "aux:cert-eq-and-right"
  (statement := /-- \emph{Conjunction right for a list.} Let $\mathbf A$ be a list of $m$
    formulas with $\mathsf{PTK}[d,t]\vdash_{\mathcal H}\Gamma\Rightarrow A,\Delta$ for every
    $A$ of the list. Then, with $S=(\Gamma\Rightarrow\bigwedge\mathbf A,\Delta)$:
    $\mathsf{PTK}[\max(d,\mathrm{dp}(S)),\ m\,t+|S|]\vdash_{\mathcal H}S$. -/)]
theorem Derives.and_right (As Γ Δ : List (Formula V)) {t : ℕ}
    (h : ∀ A ∈ As, Derives hyps d t (Γ ⟹ A :: Δ)) :
    Derives hyps (max d (Sequent.depth (Γ ⟹ Formula.and As :: Δ)))
      (As.length * t + Sequent.size (Γ ⟹ Formula.and As :: Δ)) (Γ ⟹ Formula.and As :: Δ) := by
  have prem : ∀ P ∈ (Rule.andR As Γ Δ).premises, Derives hyps d t P := by
    intro P hP
    have hP' : P ∈ As.map fun A => Γ ⟹ A :: Δ := hP
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hP'
    exact h A hA
  have key := Derives.of_rule (hyps := hyps) (.andR As Γ Δ) (s := fun _ => t) prem
  rw [sum_map_const] at key
  have hlen : (Rule.andR As Γ Δ).premises.length = As.length := List.length_map _
  rw [hlen] at key
  exact key

-- HINT: `have prem : ∀ P ∈ (Rule.orL As Γ Δ).premises, Derives hyps d t P := by`
-- `  intro P hP`, `have hP' : P ∈ As.map fun A => A :: Γ ⟹ Δ := hP`,
-- `  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hP'`, `exact h A hA`. Then
-- `have key := Derives.of_rule (hyps := hyps) (.orL As Γ Δ) (s := fun _ => t) prem`,
-- `rw [orL_premises_sum] at key`, `exact key` (the conclusion of the rule is
-- `thr 1 As :: Γ ⟹ Δ` by definition).
@[blueprint "aux:cert-eq-or-left-list"
  (statement := /-- \emph{Disjunction left for a list.} Let $\mathbf A$ be a list of $m$
    formulas with $\mathsf{PTK}[d,t]\vdash_{\mathcal H}A,\Gamma\Rightarrow\Delta$ for every
    $A$ of the list. Then, with $S=(\bigvee\mathbf A,\Gamma\Rightarrow\Delta)$:
    $\mathsf{PTK}[\max(d,\mathrm{dp}(S)),\ m\,t+|S|]\vdash_{\mathcal H}S$. -/)]
theorem Derives.or_left_list (As Γ Δ : List (Formula V)) {t : ℕ}
    (h : ∀ A ∈ As, Derives hyps d t (A :: Γ ⟹ Δ)) :
    Derives hyps (max d (Sequent.depth (Formula.or As :: Γ ⟹ Δ)))
      (As.length * t + Sequent.size (Formula.or As :: Γ ⟹ Δ)) (Formula.or As :: Γ ⟹ Δ) := by
  have prem : ∀ P ∈ (Rule.orL As Γ Δ).premises, Derives hyps d t P := by
    intro P hP
    have hP' : P ∈ As.map fun A => A :: Γ ⟹ Δ := hP
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hP'
    exact h A hA
  have key := Derives.of_rule (hyps := hyps) (.orL As Γ Δ) (s := fun _ => t) prem
  rw [orL_premises_sum] at key
  exact key

/-! ### The equivalence formula: elimination and introduction -/

@[blueprint "aux:cert-eq-or-neg-elim"
  (statement := /-- \emph{Modus ponens for $\neg F\vee G$.}
    $\mathsf{PTK}[\max(\mathrm{dp}F,\mathrm{dp}G)+2,\ 9(|F|+|G|)+10]\vdash_{\mathcal H}
    \neg F\vee G,\ F\Rightarrow G$. -/)]
theorem Derives.or_neg_elim (F G : Formula V) :
    Derives hyps (max F.depth G.depth + 2) (9 * (F.size + G.size) + 10)
      ([Formula.or [neg F, G], F] ⟹ [G]) := by
  /-- Disjunction left: $\neg F,F\Rightarrow G$ is a weakening of $\neg F,F\Rightarrow$, and
  $G,F\Rightarrow G$ a weakening of the initial sequent $G\Rightarrow G$. -/
  have n0 : Derives hyps (max F.depth G.depth + 2) (4 * F.size + 3) ([neg F, F] ⟹ []) :=
    (Derives.neg_ax_left F).mono_bounds (by omega) le_rfl
  have n1 : Derives hyps (max F.depth G.depth + 2) (4 * F.size + 3 + (2 * F.size + G.size + 2))
      (neg F :: [F] ⟹ [G]) :=
    n0.weaken_le (List.Subset.refl _) (List.nil_subset _) (by seq_arith) (by seq_arith)
  have g0 : Derives hyps (max F.depth G.depth + 2) (2 * G.size + 1) ([G] ⟹ [G]) :=
    (Derives.ax G).mono_bounds (by omega) le_rfl
  have g1 : Derives hyps (max F.depth G.depth + 2) (2 * G.size + 1 + (F.size + 2 * G.size + 1))
      (G :: [F] ⟹ [G]) :=
    g0.weaken_le (List.cons_subset_cons G (List.nil_subset _)) (List.Subset.refl _)
      (by seq_arith) (by seq_arith)
  exact (n1.or_left₂ g1).mono_bounds (by seq_arith) (by seq_arith)

/-- Elimination of the equivalence formula, in both directions. -/
@[blueprint "aux:cert-eq-iff-elim"
  (statement := /-- \emph{Elimination of the equivalence formula.} For formulas $F,G$, with
    $D=\mathrm{dp}(F\leftrightarrow G)=\max(\mathrm{dp}F,\mathrm{dp}G)+3$:
    \[ \mathsf{PTK}[D,\ 15(|F|+|G|)+21]\vdash_{\mathcal H}(F\leftrightarrow G),F\Rightarrow G
       \quad\text{and}\quad
       \mathsf{PTK}[D,\ 15(|F|+|G|)+21]\vdash_{\mathcal H}(F\leftrightarrow G),G\Rightarrow F. \]
    -/)]
theorem Derives.iffFormula_elim (F G : Formula V) :
    Derives hyps (iffFormula F G).depth (15 * (F.size + G.size) + 21)
        ([iffFormula F G, F] ⟹ [G]) ∧
      Derives hyps (iffFormula F G).depth (15 * (F.size + G.size) + 21)
        ([iffFormula F G, G] ⟹ [F]) := by
  rw [depth_iffFormula]
  constructor
  · /-- First direction: modus ponens for the first conjunct $\neg F\vee G$, then conjunction
    left. -/
    have o := Derives.or_neg_elim (hyps := hyps) F G
    have w : Derives hyps (max F.depth G.depth + 3)
        (9 * (F.size + G.size) + 10 + (3 * (F.size + G.size) + 5))
        (Formula.or [neg F, G] :: Formula.or [neg G, F] :: [F] ⟹ [G]) :=
      (o.mono_bounds (by omega) le_rfl).weaken_le
        (List.cons_subset_cons _ (List.subset_cons_self _ _)) (List.Subset.refl _)
        (by seq_arith) (by seq_arith)
    exact w.and_left₂.mono_bounds (by seq_arith) (by seq_arith)
  · /-- Second direction: modus ponens for the second conjunct $\neg G\vee F$. -/
    have o := Derives.or_neg_elim (hyps := hyps) G F
    have w : Derives hyps (max F.depth G.depth + 3)
        (9 * (G.size + F.size) + 10 + (3 * (F.size + G.size) + 5))
        (Formula.or [neg F, G] :: Formula.or [neg G, F] :: [G] ⟹ [F]) :=
      (o.mono_bounds (by omega) le_rfl).weaken_le (List.subset_cons_self _ _)
        (List.Subset.refl _) (by seq_arith) (by seq_arith)
    exact w.and_left₂.mono_bounds (by seq_arith) (by seq_arith)

/-- Introduction of the equivalence formula, with a context on both sides. -/
@[blueprint "aux:cert-eq-iff-intro"
  (statement := /-- \emph{Introduction of the equivalence formula.} If
    $\mathsf{PTK}[d,s_1]\vdash_{\mathcal H}F,\Gamma\Rightarrow G,\Delta$ and
    $\mathsf{PTK}[d,s_2]\vdash_{\mathcal H}G,\Gamma\Rightarrow F,\Delta$, then
    \[ \mathsf{PTK}\bigl[\max(d,\mathrm{dp}(F\leftrightarrow G)),\
       s_1+s_2+6(|F|+|G|+|\Gamma|+|\Delta|)+16\bigr]\vdash_{\mathcal H}
       \Gamma\Rightarrow(F\leftrightarrow G),\Delta. \] -/)]
theorem Derives.iffFormula_intro (h₁ : Derives hyps d s₁ (F :: Γ ⟹ G :: Δ))
    (h₂ : Derives hyps d s₂ (G :: Γ ⟹ F :: Δ)) :
    Derives hyps (max d (iffFormula F G).depth)
      (s₁ + s₂ + 6 * (F.size + G.size + sizeList Γ + sizeList Δ) + 16)
      (Γ ⟹ iffFormula F G :: Δ) := by
  rw [depth_iffFormula]
  /-- Negation right and disjunction right give $\Gamma\Rightarrow\neg F\vee G,\Delta$ and
  $\Gamma\Rightarrow\neg G\vee F,\Delta$; then conjunction right. -/
  have a := (h₁.negR.or_right₂).mono_bounds (d' := max d (max F.depth G.depth + 3))
    (by seq_arith) le_rfl
  have b := (h₂.negR.or_right₂).mono_bounds (d' := max d (max F.depth G.depth + 3))
    (by seq_arith) le_rfl
  exact (a.and_right₂ b).mono_bounds (by seq_arith) (by seq_arith)

/-- Elimination of an equivalence that is an argument of a conjunction. -/
@[blueprint "aux:cert-eq-and-iff-elim"
  (statement := /-- Let $\mathbf A$ be a list of formulas of total size $n$ that contains the
    equivalence $F\leftrightarrow G$. Then
    \[ \mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 21\,n]\vdash_{\mathcal H}
       \textstyle\bigwedge\mathbf A,F\Rightarrow G\quad\text{and}\quad
       \mathsf{PTK}[\mathrm{dp}(\mathbf A)+1,\ 21\,n]\vdash_{\mathcal H}
       \textstyle\bigwedge\mathbf A,G\Rightarrow F. \] -/)]
theorem Derives.and_iff_elim {As : List (Formula V)} (h : iffFormula F G ∈ As) :
    Derives hyps (depthList As + 1) (21 * sizeList As) ([Formula.and As, F] ⟹ [G]) ∧
      Derives hyps (depthList As + 1) (21 * sizeList As) ([Formula.and As, G] ⟹ [F]) := by
  have hs := size_le_sizeList h
  have hd := depth_le_depthList h
  have hsz := size_iffFormula F G
  have hdp := depth_iffFormula F G
  /-- Conjunction elimination gives $\bigwedge\mathbf A\Rightarrow(F\leftrightarrow G)$; cut
  with the elimination of the equivalence. -/
  have e : Derives hyps (depthList As + 1) (6 * sizeList As + 6)
      ([Formula.and As] ⟹ [iffFormula F G]) := Derives.and_elim h
  have i := Derives.iffFormula_elim (hyps := hyps) F G
  constructor
  · exact (e.cut_le (i.1.mono_bounds (by omega) le_rfl) (Γ := [Formula.and As, F]) (Δ := [G])
      (L := sizeList As + F.size + G.size + 2)
      (List.cons_subset_cons _ (List.nil_subset _)) (List.subset_cons_self _ _)
      (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
      (by omega)).mono_bounds le_rfl (by omega)
  · exact (e.cut_le (i.2.mono_bounds (by omega) le_rfl) (Γ := [Formula.and As, G]) (Δ := [F])
      (L := sizeList As + F.size + G.size + 2)
      (List.cons_subset_cons _ (List.nil_subset _)) (List.subset_cons_self _ _)
      (List.nil_subset _) (List.Subset.refl _) (by seq_arith) (by seq_arith)
      (by omega)).mono_bounds le_rfl (by omega)

/-! ### The equality formula: elimination -/

/-- Elimination of the equality formula: the sign bits. -/
@[blueprint "aux:cert-eq-elim-sign"
  (statement := /-- \emph{Elimination of the equality formula, sign bits.} For a
    $B$-interface $x$ and a $B'$-interface $y$, with $N=|x|+|y|$ and
    $D=\mathrm{dp}(\mathrm{Eq}(x,y))$:
    \[ \mathsf{PTK}[D,\ 60(N+1)^2]\vdash_{\mathcal H}\mathrm{Eq}(x,y),x^\pm\Rightarrow y^\pm
       \quad\text{and}\quad
       \mathsf{PTK}[D,\ 60(N+1)^2]\vdash_{\mathcal H}\mathrm{Eq}(x,y),y^\pm\Rightarrow x^\pm. \]
    -/)]
theorem Derives.eqFormula_elim_sign (x : Interface V B) (y : Interface V B') :
    Derives hyps (eqFormula x y).depth (60 * (x.size + y.size + 1) ^ 2)
        ([eqFormula x y, x.sign] ⟹ [y.sign]) ∧
      Derives hyps (eqFormula x y).depth (60 * (x.size + y.size + 1) ^ 2)
        ([eqFormula x y, y.sign] ⟹ [x.sign]) := by
  have h := Derives.and_iff_elim (hyps := hyps) (sign_mem_eqArgs x y)
  have hs := eqElim_size_le _ _ (sizeList_eqArgs_le x y)
  rw [depth_eqFormula_eq]
  exact ⟨h.1.mono_bounds le_rfl hs, h.2.mono_bounds le_rfl hs⟩

/-- Elimination of the equality formula: the magnitude bits at every position `i : ℕ` (above
both widths the two bits are the constant false). -/
@[blueprint "aux:cert-eq-elim-mag"
  (statement := /-- \emph{Elimination of the equality formula, magnitude bits.} For a
    $B$-interface $x$, a $B'$-interface $y$ and \emph{every} $i\in\mathbb N$, with $N=|x|+|y|$
    and $D=\mathrm{dp}(\mathrm{Eq}(x,y))$:
    \[ \mathsf{PTK}[D,\ 60(N+1)^2]\vdash_{\mathcal H}\mathrm{Eq}(x,y),x_{[i]}\Rightarrow y_{[i]}
       \quad\text{and}\quad
       \mathsf{PTK}[D,\ 60(N+1)^2]\vdash_{\mathcal H}\mathrm{Eq}(x,y),y_{[i]}\Rightarrow x_{[i]}.
    \]
    Here $x_{[i]}$ is the $i$-th magnitude bit of every padding of $x$ ($\bot$ for
    $i\ge B$). -/)]
theorem Derives.eqFormula_elim_mag (x : Interface V B) (y : Interface V B') (i : ℕ) :
    Derives hyps (eqFormula x y).depth (60 * (x.size + y.size + 1) ^ 2)
        ([eqFormula x y, magAt x i] ⟹ [magAt y i]) ∧
      Derives hyps (eqFormula x y).depth (60 * (x.size + y.size + 1) ^ 2)
        ([eqFormula x y, magAt y i] ⟹ [magAt x i]) := by
  by_cases hi : i < max B B'
  · /-- $i<\max(B,B')$: the equivalence of the two bits is an argument of the conjunction. -/
    have h := Derives.and_iff_elim (hyps := hyps) (magAt_mem_eqArgs x y hi)
    have hs := eqElim_size_le _ _ (sizeList_eqArgs_le x y)
    rw [depth_eqFormula_eq]
    exact ⟨h.1.mono_bounds le_rfl hs, h.2.mono_bounds le_rfl hs⟩
  · /-- $i\ge\max(B,B')$: both bits are $\bot$; weaken the initial sequent
    $\bot\Rightarrow\bot$. -/
    have hx : magAt x i = Formula.bot := magAt_of_le x (by omega)
    have hy : magAt y i = Formula.bot := magAt_of_le y (by omega)
    rw [hx, hy]
    have h1 : 1 ≤ (eqFormula x y).depth := by
      rw [depth_eqFormula_eq]
      omega
    have a : Derives hyps (eqFormula x y).depth 3
        ([(Formula.bot : Formula V)] ⟹ [Formula.bot]) :=
      (Derives.ax Formula.bot).mono_bounds (by seq_arith) (by seq_arith)
    have w := a.weaken_le (Γ' := [eqFormula x y, Formula.bot]) (Δ' := [Formula.bot])
      (L := (eqFormula x y).size + 3) (List.subset_cons_self _ _) (List.Subset.refl _)
      (by seq_arith) (by seq_arith)
    have hs := eqElim_bot_size_le _ _ (size_eqFormula_le x y)
    exact ⟨w.mono_bounds le_rfl hs, w.mono_bounds le_rfl hs⟩

/-- Elimination of the equality formula under a context that contains it: the sign bits. -/
@[blueprint "aux:cert-eq-elim-sign-ctx"
  (statement := /-- \emph{Elimination with a context, sign bits.} Let $\Gamma,\Delta$ be
    lists of formulas with $\mathrm{Eq}(x,y)\in\Gamma$ and
    $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$, and $N=|x|+|y|$. Then
    \[ \mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}
       x^\pm,\Gamma\Rightarrow y^\pm,\Delta\quad\text{and}\quad
       \mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}
       y^\pm,\Gamma\Rightarrow x^\pm,\Delta. \] -/)]
theorem Derives.eqFormula_elim_sign_ctx (x : Interface V B) (y : Interface V B')
    (hΓ : eqFormula x y ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Derives hyps d (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
        (x.sign :: Γ ⟹ y.sign :: Δ) ∧
      Derives hyps d (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
        (y.sign :: Γ ⟹ x.sign :: Δ) := by
  have he : (eqFormula x y).depth ≤ d := depth_le_of_mem_ante hΓ hd
  have h := Derives.eqFormula_elim_sign (hyps := hyps) x y
  have hx := size_sign_le x
  have hy := size_sign_le y
  have hsz := eqCtx_size_le (x.size + y.size) (x.sign.size + y.sign.size)
    (sizeList Γ + sizeList Δ) (by omega)
  exact ⟨((h.1.mono_bounds he le_rfl).weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith),
    ((h.2.mono_bounds he le_rfl).weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith)⟩

/-- Elimination of the equality formula under a context that contains it: the magnitude bits
at every position. This is the form of the hypothesis of `Derives.subst_congr`. -/
@[blueprint "aux:cert-eq-elim-mag-ctx"
  (statement := /-- \emph{Elimination with a context, magnitude bits.} Let $\Gamma,\Delta$ be
    lists of formulas with $\mathrm{Eq}(x,y)\in\Gamma$ and
    $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$, $N=|x|+|y|$ and $i\in\mathbb N$. Then
    \[ \mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}
       x_{[i]},\Gamma\Rightarrow y_{[i]},\Delta\quad\text{and}\quad
       \mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}
       y_{[i]},\Gamma\Rightarrow x_{[i]},\Delta. \] -/)]
theorem Derives.eqFormula_elim_mag_ctx (x : Interface V B) (y : Interface V B') (i : ℕ)
    (hΓ : eqFormula x y ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    Derives hyps d (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
        (magAt x i :: Γ ⟹ magAt y i :: Δ) ∧
      Derives hyps d (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ))
        (magAt y i :: Γ ⟹ magAt x i :: Δ) := by
  have he : (eqFormula x y).depth ≤ d := depth_le_of_mem_ante hΓ hd
  have h := Derives.eqFormula_elim_mag (hyps := hyps) x y i
  have hx := size_magAt_le x i
  have hy := size_magAt_le y i
  have hsz := eqCtx_size_le (x.size + y.size) ((magAt x i).size + (magAt y i).size)
    (sizeList Γ + sizeList Δ) (by omega)
  exact ⟨((h.1.mono_bounds he le_rfl).weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith),
    ((h.2.mono_bounds he le_rfl).weaken_pair hΓ hd).mono_bounds le_rfl (by seq_arith)⟩

/-! ### The equality formula: introduction -/

/-- Introduction of the equality formula from the equivalences of the bits, with a context on
both sides. -/
@[blueprint "aux:cert-eq-intro"
  (statement := /-- \emph{Introduction of the equality formula.} Let $x$ be a $B$-interface,
    $y$ a $B'$-interface, $N=|x|+|y|$, and $\Gamma,\Delta$ lists of formulas. Assume that
    \[ \mathsf{PTK}[d,s]\vdash_{\mathcal H}F,\Gamma\Rightarrow G,\Delta\quad\text{and}\quad
       \mathsf{PTK}[d,s]\vdash_{\mathcal H}G,\Gamma\Rightarrow F,\Delta \]
    for $(F,G)=(x^\pm,y^\pm)$ and for $(F,G)=(x_{[i]},y_{[i]})$, $i<\max(B,B')$. Then
    \[ \mathsf{PTK}\bigl[\max(d,\mathrm{dp}(\mathrm{Eq}(x,y))),\
       N\,(2s+8(N+|\Gamma|+|\Delta|)+23)\bigr]\vdash_{\mathcal H}
       \Gamma\Rightarrow\mathrm{Eq}(x,y),\Delta. \] -/)]
theorem Derives.eqFormula_intro (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V))
    (hsign : Derives hyps d s (x.sign :: Γ ⟹ y.sign :: Δ) ∧
      Derives hyps d s (y.sign :: Γ ⟹ x.sign :: Δ))
    (hmag : ∀ i, i < max B B' → Derives hyps d s (magAt x i :: Γ ⟹ magAt y i :: Δ) ∧
      Derives hyps d s (magAt y i :: Γ ⟹ magAt x i :: Δ)) :
    Derives hyps (max d (eqFormula x y).depth)
      ((x.size + y.size) * (2 * s + 8 * (x.size + y.size + sizeList Γ + sizeList Δ) + 23))
      (Γ ⟹ eqFormula x y :: Δ) := by
  have hxs := size_sign_le x
  have hys := size_sign_le y
  have hde := depth_eqFormula_eq x y
  /-- Every argument of the conjunction is introduced by the introduction of the equivalence
  formula, with a uniform size. -/
  have key : ∀ A ∈ eqArgs x y, Derives hyps (max d (eqFormula x y).depth)
      (2 * s + 6 * (x.size + y.size + sizeList Γ + sizeList Δ) + 16) (Γ ⟹ A :: Δ) := by
    intro A hA
    have hAd := depth_le_depthList hA
    rcases eq_of_mem_eqArgs hA with rfl | ⟨i, hi, rfl⟩
    · exact (hsign.1.iffFormula_intro hsign.2).mono_bounds (by omega) (by omega)
    · have hxi := size_magAt_le x i
      have hyi := size_magAt_le y i
      exact ((hmag i hi).1.iffFormula_intro (hmag i hi).2).mono_bounds (by omega) (by omega)
  /-- Conjunction right for the list of the arguments. -/
  have c := Derives.and_right (eqArgs x y) Γ Δ key
  rw [length_eqArgs] at c
  have hΓΔ : Sequent.depth (Γ ⟹ Δ) ≤ d := by
    have := hsign.1.depth_le
    seq_arith
  have h1 := width_succ_le_size x
  have h2 := width_succ_le_size y
  have hfin := eqIntro_size_le (max B B' + 1) x.size y.size s (sizeList Γ) (sizeList Δ)
    (sizeList (eqArgs x y)) (by omega) (by omega) (sizeList_eqArgs_le x y)
  exact c.mono_bounds (by seq_arith) (by seq_arith)

/-! ### The equality formula and the equality judgement `x ≐ y` -/

/-- Elimination of the equality formula, list form: every sequent of the equality judgement
`x ≐ y`, with a context that contains `eqFormula x y` (the form of the hypotheses of
`Derives.addCtx`). -/
@[blueprint "aux:cert-eq-eqseqs-of-formula"
  (statement := /-- \emph{From the equality formula to the equality judgement.} Let
    $\Gamma,\Delta$ be lists of formulas with $\mathrm{Eq}(x,y)\in\Gamma$ and
    $\mathrm{dp}(\Gamma\Rightarrow\Delta)\le d$, and $N=|x|+|y|$. Then every sequent $T$ of
    the equality judgement $x\doteq y$ satisfies
    $\mathsf{PTK}[d,\ 61(N+1)^2+|\Gamma|+|\Delta|]\vdash_{\mathcal H}T[\Gamma,\Delta]$
    ($T$ with the context $\Gamma,\Delta$ appended). -/)]
theorem Derives.eqSeqs_of_eqFormula (x : Interface V B) (y : Interface V B')
    (hΓ : eqFormula x y ∈ Γ) (hd : Sequent.depth (Γ ⟹ Δ) ≤ d) :
    ∀ T ∈ (x ≐ y), Derives hyps d
      (61 * (x.size + y.size + 1) ^ 2 + (sizeList Γ + sizeList Δ)) (T.addCtx Γ Δ) := by
  intro T hT
  rcases mem_eqSeqs_iff.1 hT with (rfl | rfl) | ⟨i, -, rfl | rfl⟩
  · exact (Derives.eqFormula_elim_sign_ctx x y hΓ hd).1
  · exact (Derives.eqFormula_elim_sign_ctx x y hΓ hd).2
  · exact (Derives.eqFormula_elim_mag_ctx x y i hΓ hd).1
  · exact (Derives.eqFormula_elim_mag_ctx x y i hΓ hd).2

/-- Introduction of the equality formula, list form: from derivations of all sequents of the
equality judgement `x ≐ y` (with a context), as they are concluded by the laws of the
arithmetic package. -/
@[blueprint "aux:cert-eq-formula-of-eqseqs"
  (statement := /-- \emph{From the equality judgement to the equality formula.} Let
    $\Gamma,\Delta$ be lists of formulas and $N=|x|+|y|$. If every sequent $T$ of the
    equality judgement $x\doteq y$ satisfies
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}T[\Gamma,\Delta]$, then
    \[ \mathsf{PTK}\bigl[\max(d,\mathrm{dp}(\mathrm{Eq}(x,y))),\
       N\,(2s+8(N+|\Gamma|+|\Delta|)+23)\bigr]\vdash_{\mathcal H}
       \Gamma\Rightarrow\mathrm{Eq}(x,y),\Delta. \] -/)]
theorem Derives.eqFormula_of_eqSeqs (x : Interface V B) (y : Interface V B')
    (Γ Δ : List (Formula V)) (h : ∀ T ∈ (x ≐ y), Derives hyps d s (T.addCtx Γ Δ)) :
    Derives hyps (max d (eqFormula x y).depth)
      ((x.size + y.size) * (2 * s + 8 * (x.size + y.size + sizeList Γ + sizeList Δ) + 23))
      (Γ ⟹ eqFormula x y :: Δ) :=
  Derives.eqFormula_intro x y Γ Δ
    ⟨h _ (mem_eqSeqs_iff.2 (Or.inl (Or.inl rfl))), h _ (mem_eqSeqs_iff.2 (Or.inl (Or.inr rfl)))⟩
    fun i hi => ⟨h _ (mem_eqSeqs_iff.2 (Or.inr ⟨i, hi, Or.inl rfl⟩)),
      h _ (mem_eqSeqs_iff.2 (Or.inr ⟨i, hi, Or.inr rfl⟩))⟩

/-! ### Reflexivity, symmetry, transitivity -/

/-- Reflexivity of the equality formula. -/
@[blueprint "aux:cert-eq-refl"
  (statement := /-- \emph{Reflexivity.} For an interface $x$:
    $\mathsf{PTK}[\max(\mathrm{dp}(x),1)+4,\ 50(|x|+1)^2]\vdash_{\mathcal H}\
    \Rightarrow\mathrm{Eq}(x,x)$. -/)]
theorem Derives.eqFormula_refl (x : Interface V B) :
    Derives hyps (max x.depth 1 + 4) (50 * (x.size + 1) ^ 2) ([] ⟹ [eqFormula x x]) := by
  /-- Every bit equivalence is the initial sequent $F\Rightarrow F$. -/
  have hb : ∀ F : Formula V, F.depth ≤ max x.depth 1 → F.size ≤ x.size →
      Derives hyps (max x.depth 1) (2 * x.size + 1) (F :: [] ⟹ F :: []) ∧
        Derives hyps (max x.depth 1) (2 * x.size + 1) (F :: [] ⟹ F :: []) := fun F hd hs =>
    ⟨(Derives.ax F).mono_bounds hd (by omega), (Derives.ax F).mono_bounds hd (by omega)⟩
  have hsd := depth_sign_le x
  have c := Derives.eqFormula_intro x x [] []
    (hb x.sign (by omega) (size_sign_le x))
    (fun i _ => hb (magAt x i) (depth_magAt_le x i) (size_magAt_le x i))
  have hd := depth_eqFormula_le x x
  simp only [sizeList_nil, Nat.add_zero] at c
  exact c.mono_bounds (by omega) (eqRefl_size_le x.size)

/-- Symmetry of the equality formula. -/
@[blueprint "aux:cert-eq-symm"
  (statement := /-- \emph{Symmetry.} For a $B$-interface $x$ and a $B'$-interface $y$, with
    $N=|x|+|y|$:
    $\mathsf{PTK}[\max(\mathrm{dp}(x),\mathrm{dp}(y),1)+4,\ 183(N+1)^3]\vdash_{\mathcal H}
    \mathrm{Eq}(x,y)\Rightarrow\mathrm{Eq}(y,x)$. -/)]
theorem Derives.eqFormula_symm (x : Interface V B) (y : Interface V B') :
    Derives hyps (max (max x.depth y.depth) 1 + 4) (183 * (x.size + y.size + 1) ^ 3)
      ([eqFormula x y] ⟹ [eqFormula y x]) := by
  have hd := depth_eqFormula_le x y
  have hd' := depth_eqFormula_le y x
  have hΓ : Sequent.depth ([eqFormula x y] ⟹ ([] : List (Formula V))) ≤
      max (max x.depth y.depth) 1 + 4 := by seq_arith
  /-- Eliminate $\mathrm{Eq}(x,y)$ at every bit and introduce $\mathrm{Eq}(y,x)$ with the
  two directions exchanged. -/
  have hs := Derives.eqFormula_elim_sign_ctx (hyps := hyps) x y List.mem_cons_self hΓ
  have hm := fun i => Derives.eqFormula_elim_mag_ctx (hyps := hyps) x y i List.mem_cons_self hΓ
  have c := Derives.eqFormula_intro y x [eqFormula x y] [] ⟨hs.2, hs.1⟩
    (fun i _ => ⟨(hm i).2, (hm i).1⟩)
  simp only [sizeList_cons, sizeList_nil, Nat.add_zero] at c
  exact c.mono_bounds (by omega) (eqSymm_size_le _ _ _ (size_eqFormula_le x y))

/-- Transitivity of the equality formula, for three interfaces of arbitrary widths. -/
@[blueprint "aux:cert-eq-trans"
  (statement := /-- \emph{Transitivity.} For interfaces $x,y,z$ of three arbitrary widths,
    with $N=|x|+|y|+|z|$:
    \[ \mathsf{PTK}[\max(\mathrm{dp}(x),\mathrm{dp}(y),\mathrm{dp}(z),1)+4,\ 400(N+1)^3]
       \vdash_{\mathcal H}\mathrm{Eq}(x,y),\mathrm{Eq}(y,z)\Rightarrow\mathrm{Eq}(x,z). \]
    (At every position $i\in\mathbb N$ the bits $x_{[i]},y_{[i]},z_{[i]}$ are equivalent, so
    no case distinction on the widths is needed.) -/)]
theorem Derives.eqFormula_trans {B'' : ℕ} (x : Interface V B) (y : Interface V B')
    (z : Interface V B'') :
    Derives hyps (max (max (max x.depth y.depth) z.depth) 1 + 4)
      (400 * (x.size + y.size + z.size + 1) ^ 3)
      ([eqFormula x y, eqFormula y z] ⟹ [eqFormula x z]) := by
  obtain ⟨D, hD⟩ : ∃ D, D = max (max (max x.depth y.depth) z.depth) 1 + 4 := ⟨_, rfl⟩
  rw [← hD]
  have h1 := depth_eqFormula_le x y
  have h2 := depth_eqFormula_le y z
  have h3 := depth_eqFormula_le x z
  have hΓ : Sequent.depth ([eqFormula x y, eqFormula y z] ⟹ ([] : List (Formula V))) ≤ D := by
    seq_arith
  have hg := eqTrans_ctx_size_le x.size y.size z.size _ _ (size_eqFormula_le x y)
    (size_eqFormula_le y z)
  /-- Eliminate the two hypotheses at every bit (at all positions $i\in\mathbb N$, also above
  the widths) and compose the implications by a cut. -/
  have sxy := Derives.eqFormula_elim_sign_ctx (hyps := hyps) x y
    (Γ := [eqFormula x y, eqFormula y z]) (Δ := []) List.mem_cons_self hΓ
  have syz := Derives.eqFormula_elim_sign_ctx (hyps := hyps) y z
    (Γ := [eqFormula x y, eqFormula y z]) (Δ := [])
    (List.mem_cons_of_mem _ List.mem_cons_self) hΓ
  have mxy := fun i => Derives.eqFormula_elim_mag_ctx (hyps := hyps) x y i
    (Γ := [eqFormula x y, eqFormula y z]) (Δ := []) List.mem_cons_self hΓ
  have myz := fun i => Derives.eqFormula_elim_mag_ctx (hyps := hyps) y z i
    (Γ := [eqFormula x y, eqFormula y z]) (Δ := [])
    (List.mem_cons_of_mem _ List.mem_cons_self) hΓ
  have key : ∀ F G H : Formula V, F.size ≤ x.size → G.size ≤ y.size → H.size ≤ z.size →
      (Derives hyps D (61 * (x.size + y.size + 1) ^ 2 +
            (sizeList [eqFormula x y, eqFormula y z] + sizeList ([] : List (Formula V))))
          (F :: [eqFormula x y, eqFormula y z] ⟹ [G]) ∧
        Derives hyps D (61 * (x.size + y.size + 1) ^ 2 +
            (sizeList [eqFormula x y, eqFormula y z] + sizeList ([] : List (Formula V))))
          (G :: [eqFormula x y, eqFormula y z] ⟹ [F])) →
      (Derives hyps D (61 * (y.size + z.size + 1) ^ 2 +
            (sizeList [eqFormula x y, eqFormula y z] + sizeList ([] : List (Formula V))))
          (G :: [eqFormula x y, eqFormula y z] ⟹ [H]) ∧
        Derives hyps D (61 * (y.size + z.size + 1) ^ 2 +
            (sizeList [eqFormula x y, eqFormula y z] + sizeList ([] : List (Formula V))))
          (H :: [eqFormula x y, eqFormula y z] ⟹ [G])) →
      Derives hyps D (160 * (x.size + y.size + z.size + 1) ^ 2)
          (F :: [eqFormula x y, eqFormula y z] ⟹ [H]) ∧
        Derives hyps D (160 * (x.size + y.size + z.size + 1) ^ 2)
          (H :: [eqFormula x y, eqFormula y z] ⟹ [F]) := by
    intro F G H hF hG hH h₁ h₂
    have hst := eqTrans_step_size_le x.size y.size z.size _ F.size G.size H.size hF hG hH hg
    exact ⟨(h₁.1.imp_trans h₂.1).mono_bounds le_rfl (by seq_arith),
      (h₂.2.imp_trans h₁.2).mono_bounds le_rfl (by seq_arith)⟩
  /-- Introduce $\mathrm{Eq}(x,z)$. -/
  have c := Derives.eqFormula_intro x z [eqFormula x y, eqFormula y z] []
    (key _ _ _ (size_sign_le x) (size_sign_le y) (size_sign_le z) sxy syz)
    (fun i _ => key _ _ _ (size_magAt_le x i) (size_magAt_le y i) (size_magAt_le z i)
      (mxy i) (myz i))
  simp only [sizeList_cons, sizeList_nil, Nat.add_zero] at c
  exact c.mono_bounds (by omega) (eqTrans_size_le _ _ _ _ hg)

/-! ### Transport of nonnegativity -/

/-- Transport of nonnegativity along an equality: the sign bits are equivalent. -/
@[blueprint "aux:cert-eq-nonneg"
  (statement := /-- \emph{Transport of nonnegativity.} For a $B$-interface $x$ and a
    $B'$-interface $y$, with $N=|x|+|y|$:
    $\mathsf{PTK}[\max(\mathrm{dp}(x),\mathrm{dp}(y),1)+4,\ 90(N+1)^2]\vdash_{\mathcal H}
    \mathrm{Eq}(x,y),\neg x^\pm\Rightarrow\neg y^\pm$. -/)]
theorem Derives.eqFormula_nonneg (x : Interface V B) (y : Interface V B') :
    Derives hyps (max (max x.depth y.depth) 1 + 4) (90 * (x.size + y.size + 1) ^ 2)
      ([eqFormula x y, neg x.sign] ⟹ [neg y.sign]) := by
  have hd := depth_eqFormula_le x y
  have hΓ : Sequent.depth ([eqFormula x y] ⟹ ([] : List (Formula V))) ≤
      max (max x.depth y.depth) 1 + 4 := by seq_arith
  have hxd := depth_sign_le x
  have hyd := depth_sign_le y
  have hxs := size_sign_le x
  have hys := size_sign_le y
  /-- From $y^\pm,\mathrm{Eq}(x,y)\Rightarrow x^\pm$ by the contraposition rule. -/
  have hs := Derives.eqFormula_elim_sign_ctx (hyps := hyps) x y (Γ := [eqFormula x y]) (Δ := [])
    List.mem_cons_self hΓ
  have n := hs.2.neg_congr.mono_bounds (d' := max (max x.depth y.depth) 1 + 4) (by omega) le_rfl
  have w := n.weaken_le (Γ' := [eqFormula x y, neg x.sign]) (Δ' := [neg y.sign])
    (L := (eqFormula x y).size + (x.size + y.size) + 3)
    (List.cons_subset.2 ⟨List.mem_cons_of_mem _ List.mem_cons_self,
      List.cons_subset_cons _ (List.nil_subset _)⟩)
    (List.Subset.refl _) (by seq_arith) (by seq_arith)
  have hfin := eqNonneg_size_le (x.size + y.size) (eqFormula x y).size
    (y.sign.size + x.sign.size) (by omega) (size_eqFormula_le x y)
  exact w.mono_bounds le_rfl (by seq_arith)

/-! ### Congruence of negation -/

/-- A magnitude bit (at any position) implies the disjunction of the magnitude bits. -/
@[blueprint "aux:cert-eq-magat-or"
  (statement := /-- For a $B$-interface $y$ and every $i\in\mathbb N$:
    $\mathsf{PTK}[\max_j\mathrm{dp}(y_j)+1,\ 6|y|]\vdash_{\mathcal H}
    y_{[i]}\Rightarrow\bigvee_{j<B}y_j$ (disjunction introduction for $i<B$, and
    $\bot\Rightarrow$ for $i\ge B$). -/)]
theorem Derives.magAt_or_mags (y : Interface V B') (i : ℕ) :
    Derives hyps (depthList y.mags + 1) (6 * y.size) ([magAt y i] ⟹ [Formula.or y.mags]) := by
  have hy := size_eq_sign_add_mags y
  have hp := size_pos y.sign
  by_cases h : i < B'
  · exact (Derives.or_intro (magAt_mem_mags y h)).mono_bounds le_rfl (by omega)
  · rw [magAt_of_le y (by omega)]
    have b : Derives hyps (depthList y.mags + 1) 2 ([(Formula.bot : Formula V)] ⟹ []) :=
      (Derives.thr_succ_nil 0).mono_bounds (by omega) le_rfl
    exact (b.weaken_le (L := sizeList y.mags + 3) (List.Subset.refl _) (List.nil_subset _)
      (by seq_arith) (by seq_arith)).mono_bounds le_rfl (by omega)

/-- The disjunction of the magnitude bits is monotone under bitwise implication (the two
interfaces may have different widths). -/
@[blueprint "aux:cert-eq-or-mags"
  (statement := /-- Let $x$ be a $B$-interface, $y$ a $B'$-interface and $\Gamma$ a list of
    formulas with $\mathsf{PTK}[d,s]\vdash_{\mathcal H}x_{[i]},\Gamma\Rightarrow y_{[i]}$ for
    every $i<B$, where $d$ bounds the depths of the two disjunctions and of $\Gamma$. Then,
    with $L=|x|+|y|+|\Gamma|$:
    $\mathsf{PTK}[d,\ B\,(s+6|y|+5(L+1))+L+3]\vdash_{\mathcal H}
    \bigvee_{i<B}x_i,\Gamma\Rightarrow\bigvee_{j<B'}y_j$. -/)]
theorem Derives.or_mags_imp (x : Interface V B) (y : Interface V B') (Γ : List (Formula V))
    (hm : ∀ i, i < B → Derives hyps d s (magAt x i :: Γ ⟹ [magAt y i]))
    (hx : depthList x.mags + 1 ≤ d) (hy : depthList y.mags + 1 ≤ d) (hΓ : depthList Γ ≤ d) :
    Derives hyps d
      (B * (s + 6 * y.size + 5 * (x.size + y.size + sizeList Γ + 1)) +
        (x.size + y.size + sizeList Γ + 3))
      (Formula.or x.mags :: Γ ⟹ [Formula.or y.mags]) := by
  have hxs := size_eq_sign_add_mags x
  have hys := size_eq_sign_add_mags y
  have hpx := size_pos x.sign
  /-- For every magnitude bit $x_i$: cut $x_i,\Gamma\Rightarrow y_{[i]}$ with
  $y_{[i]}\Rightarrow\bigvee_jy_j$. -/
  have key : ∀ A ∈ x.mags, Derives hyps d
      (s + 6 * y.size + 5 * (x.size + y.size + sizeList Γ + 1))
      (A :: Γ ⟹ [Formula.or y.mags]) := by
    intro A hA
    have hAs := size_le_sizeList hA
    have hAd := depth_le_depthList hA
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_mags hA
    have hyi := size_magAt_le y i
    exact (hm i hi).cut_le ((Derives.magAt_or_mags y i).mono_bounds hy le_rfl)
      (Γ := magAt x i :: Γ) (Δ := [Formula.or y.mags]) (List.Subset.refl _)
      (List.nil_subset _) (List.nil_subset _) (List.Subset.refl _) (by seq_arith)
      (by seq_arith) (by omega)
  /-- Disjunction left for the list of the magnitude bits of $x$. -/
  have c := Derives.or_left_list x.mags Γ [Formula.or y.mags] key
  rw [length_mags] at c
  exact c.mono_bounds (by seq_arith) (by seq_arith)

/-- The sign bit of the negative is monotone: from `y.sign ⟹ x.sign` and the bitwise
implication of the magnitudes (under a context), `x.neg.sign ⟹ y.neg.sign`. -/
@[blueprint "aux:cert-eq-neg-sign-imp"
  (statement := /-- Let $x$ be a $B$-interface, $y$ a $B'$-interface and $\Gamma$ a list of
    formulas with $\mathsf{PTK}[d,s]\vdash_{\mathcal H}y^\pm,\Gamma\Rightarrow x^\pm$ and
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}x_{[i]},\Gamma\Rightarrow y_{[i]}$ for every $i<B$,
    where $d$ bounds the depths of the sign bits of $\mathsf{Neg}(x)$ and $\mathsf{Neg}(y)$.
    Then, with $N=|x|+|y|$:
    $\mathsf{PTK}[d,\ N\,(s+19(N+|\Gamma|)+42)]\vdash_{\mathcal H}
    \mathsf{Neg}(x)^\pm,\Gamma\Rightarrow\mathsf{Neg}(y)^\pm$, where
    $\mathsf{Neg}(x)^\pm=\neg x^\pm\wedge\bigvee_ix_i$. -/)]
theorem Derives.neg_sign_imp (x : Interface V B) (y : Interface V B') (Γ : List (Formula V))
    (hs : Derives hyps d s (y.sign :: Γ ⟹ [x.sign]))
    (hm : ∀ i, i < B → Derives hyps d s (magAt x i :: Γ ⟹ [magAt y i]))
    (hx : x.neg.sign.depth ≤ d) (hy : y.neg.sign.depth ≤ d) :
    Derives hyps d ((x.size + y.size) * (s + 19 * (x.size + y.size + sizeList Γ) + 42))
      (x.neg.sign :: Γ ⟹ [y.neg.sign]) := by
  rw [depth_neg_sign] at hx hy
  rw [neg_sign x, neg_sign y]
  have hxs := size_eq_sign_add_mags x
  have hys := size_eq_sign_add_mags y
  have hΓ : depthList Γ ≤ d := by
    have := hs.depth_le
    seq_arith
  obtain ⟨L, hL⟩ : ∃ L, L = x.size + y.size + sizeList Γ := ⟨_, rfl⟩
  /-- The two conjuncts: $\neg x^\pm,\Gamma\Rightarrow\neg y^\pm$ by contraposition, and
  $\bigvee_ix_i,\Gamma\Rightarrow\bigvee_jy_j$. -/
  have a1 : Derives hyps d (s + 3 * (L + 3)) (neg x.sign :: Γ ⟹ [neg y.sign]) :=
    hs.neg_congr.mono_bounds (by omega) (by omega)
  have a2 := Derives.or_mags_imp x y Γ hm (by omega) (by omega) hΓ
  /-- Weaken both to the antecedent $\neg x^\pm,\bigvee_ix_i,\Gamma$; conjunction right, then
  conjunction left. -/
  have b1 : Derives hyps d (s + 3 * (L + 3) + (L + 4))
      (neg x.sign :: Formula.or x.mags :: Γ ⟹ [neg y.sign]) :=
    a1.weaken_le (List.cons_subset_cons _ (List.subset_cons_self _ _)) (List.Subset.refl _)
      (by seq_arith) (by seq_arith)
  have b2 := a2.weaken_le (Γ' := neg x.sign :: Formula.or x.mags :: Γ)
    (Δ' := [Formula.or y.mags]) (L := L + 4) (List.subset_cons_self _ _) (List.Subset.refl _)
    (by seq_arith) (by seq_arith)
  have e := (b1.and_right₂ b2).and_left₂
  have h1 := width_succ_le_size x
  have h2 := width_succ_le_size y
  have hfin := negSign_size_le B s (x.size + y.size) y.size (sizeList Γ) (by omega) (by omega)
  exact e.mono_bounds (by seq_arith) (by seq_arith)

/-- Congruence of negation for the equality formula. -/
@[blueprint "aux:cert-eq-neg"
  (statement := /-- \emph{Congruence of negation.} For a $B$-interface $x$ and a
    $B'$-interface $y$, with $N=|x|+|y|$:
    \[ \mathsf{PTK}[\max(\mathrm{dp}(\mathsf{Neg}\,x),\mathrm{dp}(\mathsf{Neg}\,y),1)+4,\
       2000(N+1)^4]\vdash_{\mathcal H}
       \mathrm{Eq}(x,y)\Rightarrow\mathrm{Eq}(\mathsf{Neg}\,x,\mathsf{Neg}\,y). \] -/)]
theorem Derives.eqFormula_neg (x : Interface V B) (y : Interface V B') :
    Derives hyps (max (max x.neg.depth y.neg.depth) 1 + 4) (2000 * (x.size + y.size + 1) ^ 4)
      ([eqFormula x y] ⟹ [eqFormula x.neg y.neg]) := by
  obtain ⟨D, hD⟩ : ∃ D, D = max (max x.neg.depth y.neg.depth) 1 + 4 := ⟨_, rfl⟩
  rw [← hD]
  have hxn := depth_neg_eq x
  have hyn := depth_neg_eq y
  have h1 := depth_eqFormula_le x y
  have h2 := depth_eqFormula_le x.neg y.neg
  have hΓ : Sequent.depth ([eqFormula x y] ⟹ ([] : List (Formula V))) ≤ D := by seq_arith
  have hxd := depth_sign_le x.neg
  have hyd := depth_sign_le y.neg
  /-- Eliminate $\mathrm{Eq}(x,y)$ at every bit. The magnitude bits of the negatives are
  those of $x$ and $y$; the sign bits by the monotonicity of the sign bit of the negative, in
  both directions. -/
  have hs := Derives.eqFormula_elim_sign_ctx (hyps := hyps) x y (Γ := [eqFormula x y]) (Δ := [])
    List.mem_cons_self hΓ
  have hm := fun i => Derives.eqFormula_elim_mag_ctx (hyps := hyps) x y i
    (Γ := [eqFormula x y]) (Δ := []) List.mem_cons_self hΓ
  have s1 := Derives.neg_sign_imp x y [eqFormula x y] hs.2 (fun i _ => (hm i).1) (by omega)
    (by omega)
  have s2 := Derives.neg_sign_imp y x [eqFormula x y] hs.1 (fun i _ => (hm i).2) (by omega)
    (by omega)
  obtain ⟨S, hS⟩ : ∃ S, S = (x.size + y.size) * (61 * (x.size + y.size + 1) ^ 2 +
      (sizeList [eqFormula x y] + sizeList ([] : List (Formula V))) +
      19 * (x.size + y.size + sizeList [eqFormula x y]) + 42) := ⟨_, rfl⟩
  have hn : 1 ≤ x.size + y.size := by
    have := width_succ_le_size x
    omega
  have hE : 61 * (x.size + y.size + 1) ^ 2 +
      (sizeList [eqFormula x y] + sizeList ([] : List (Formula V))) ≤ S := by
    rw [hS]
    exact eqNeg_le_mul_add_add _ _ _ _ hn
  have s2' : Derives hyps D S (y.neg.sign :: [eqFormula x y] ⟹ [x.neg.sign]) :=
    s2.mono_bounds le_rfl (le_of_eq (by rw [hS, Nat.add_comm y.size x.size]))
  /-- Introduce $\mathrm{Eq}(\mathsf{Neg}\,x,\mathsf{Neg}\,y)$. -/
  have c := Derives.eqFormula_intro x.neg y.neg [eqFormula x y] [] (s := S)
    ⟨s1.mono_bounds le_rfl hS.ge, s2'⟩
    (fun i _ => ⟨(hm i).1.mono_bounds le_rfl hE, (hm i).2.mono_bounds le_rfl hE⟩)
  simp only [sizeList_cons, sizeList_nil, Nat.add_zero] at c hS
  have hg := size_eqFormula_le x y
  have hN : x.neg.size + y.neg.size ≤ 2 * (x.size + y.size) + 4 := by
    have := size_neg_le x
    have := size_neg_le y
    omega
  have hS' : S ≤ 182 * (x.size + y.size + 1) ^ 3 := by
    rw [hS]
    exact eqNeg_step_size_le _ _ hg
  exact c.mono_bounds (by omega)
    (eqNeg_outer_size_le _ _ _ hN (eqNeg_inner_size_le _ _ _ _ hN hg hS'))

end PTK

/-! ## The equality axioms compile -/

namespace Cert

open _root_.TC0SubExp.Cert.Expr

variable {V : Type u}

/-! ### Operation depths and costs of the five axioms -/

-- HINT: `simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] at h`, then
-- `omega` (the judgement is `[] ⟹ᶜ [eq a a]`; `h` becomes a bound on nested `max`).
@[blueprint "aux:cert-eq-opdepth-refl"
  (statement := /-- If the judgement $\Rightarrow a=a$ has operation depth $\le c$, then
    $\mathrm{od}(a)\le c$. -/)]
lemma opDepth_of_refl {a : Expr V} {c : ℕ} (h : (Axiom.refl a).judgement.depth ≤ c) :
    a.opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] at h
  omega

-- HINT: `simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] at h`, then
-- `omega` (the judgement is `[eq a b] ⟹ᶜ [eq b a]`; `h` becomes a bound on nested `max`).
@[blueprint "aux:cert-eq-opdepth-symm"
  (statement := /-- If the judgement $a=b\Rightarrow b=a$ has operation depth $\le c$, then
    $\mathrm{od}(a)\le c$ and $\mathrm{od}(b)\le c$. -/)]
lemma opDepth_of_symm {a b : Expr V} {c : ℕ} (h : (Axiom.symm a b).judgement.depth ≤ c) :
    a.opDepth ≤ c ∧ b.opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] at h
  omega

-- HINT: `simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] at h`, then
-- `omega` (the judgement is `[eq a b, eq b d] ⟹ᶜ [eq a d]`).
@[blueprint "aux:cert-eq-opdepth-trans"
  (statement := /-- If the judgement $a=b,\ b=d\Rightarrow a=d$ has operation depth $\le c$,
    then $a$, $b$ and $d$ have operation depth $\le c$. -/)]
lemma opDepth_of_trans {a b d : Expr V} {c : ℕ} (h : (Axiom.trans a b d).judgement.depth ≤ c) :
    a.opDepth ≤ c ∧ b.opDepth ≤ c ∧ d.opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] at h
  omega

-- HINT: `simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,`
-- `Expr.opDepth] at h ⊢`, then `omega` (the judgement is `[eq a b] ⟹ᶜ [eq (neg a) (neg b)]`,
-- and `(neg a).opDepth = a.opDepth + 1`).
@[blueprint "aux:cert-eq-opdepth-neg"
  (statement := /-- If the judgement $a=b\Rightarrow-a=-b$ has operation depth $\le c$, then
    $-a$, $-b$, $a$ and $b$ have operation depth $\le c$. -/)]
lemma opDepth_of_congrNeg {a b : Expr V} {c : ℕ}
    (h : (Axiom.congrNeg a b).judgement.depth ≤ c) :
    (Expr.neg a).opDepth ≤ c ∧ (Expr.neg b).opDepth ≤ c ∧ a.opDepth ≤ c ∧ b.opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth,
    Expr.opDepth] at h ⊢
  omega

-- HINT: `simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] at h`, then
-- `omega` (the judgement is `[eq a b, nonneg a] ⟹ᶜ [nonneg b]`).
@[blueprint "aux:cert-eq-opdepth-nonneg"
  (statement := /-- If the judgement $a=b,\ 0\le a\Rightarrow0\le b$ has operation depth
    $\le c$, then $\mathrm{od}(a)\le c$ and $\mathrm{od}(b)\le c$. -/)]
lemma opDepth_of_congrNonneg {a b : Expr V} {c : ℕ}
    (h : (Axiom.congrNonneg a b).judgement.depth ≤ c) : a.opDepth ≤ c ∧ b.opDepth ≤ c := by
  simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth] at h
  omega

-- HINT: the cost of an axiom other than `tt` is the weight of its judgement by `rfl`:
-- `change _ ≤ (Axiom.refl a).judgement.weight`,
-- `simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,`
-- `Atom.size]`, then `omega` (the cost is the weight `2 |a| + 2`).
@[blueprint "aux:cert-eq-cost-refl"
  (statement := /-- $|a|\le\mathrm{cost}(\Rightarrow a=a)$. -/)]
lemma size_le_cost_refl (a : Expr V) : a.size ≤ (Axiom.refl a).cost := by
  change _ ≤ (Axiom.refl a).judgement.weight
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size]
  omega

-- HINT: the cost of an axiom other than `tt` is the weight of its judgement by `rfl`:
-- `change _ ≤ (Axiom.symm a b).judgement.weight`,
-- `simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,`
-- `Atom.size]`, then `omega` (the cost is the weight `2 (|a| + |b|) + 3`).
@[blueprint "aux:cert-eq-cost-symm"
  (statement := /-- $|a|+|b|\le\mathrm{cost}(a=b\Rightarrow b=a)$. -/)]
lemma size_le_cost_symm (a b : Expr V) : a.size + b.size ≤ (Axiom.symm a b).cost := by
  change _ ≤ (Axiom.symm a b).judgement.weight
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size]
  omega

-- HINT: the cost of an axiom other than `tt` is the weight of its judgement by `rfl`:
-- `change _ ≤ (Axiom.trans a b d).judgement.weight`,
-- `simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,`
-- `Atom.size]`, then `omega` (the cost is the weight
-- `2 (|a| + |b| + |d|) + 4`).
@[blueprint "aux:cert-eq-cost-trans"
  (statement := /-- $|a|+|b|+|d|\le\mathrm{cost}(a=b,\ b=d\Rightarrow a=d)$. -/)]
lemma size_le_cost_trans (a b d : Expr V) :
    a.size + b.size + d.size ≤ (Axiom.trans a b d).cost := by
  change _ ≤ (Axiom.trans a b d).judgement.weight
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size]
  omega

-- HINT: the cost of an axiom other than `tt` is the weight of its judgement by `rfl`:
-- `change _ ≤ (Axiom.congrNeg a b).judgement.weight`,
-- `simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,`
-- `Atom.size]`, then `omega` (the weight contains `|a| + |b| + 1`; the
-- sizes of `neg a`, `neg b` may stay as atoms).
@[blueprint "aux:cert-eq-cost-neg"
  (statement := /-- $|a|+|b|\le\mathrm{cost}(a=b\Rightarrow-a=-b)$. -/)]
lemma size_le_cost_congrNeg (a b : Expr V) : a.size + b.size ≤ (Axiom.congrNeg a b).cost := by
  change _ ≤ (Axiom.congrNeg a b).judgement.weight
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size]
  omega

-- HINT: the cost of an axiom other than `tt` is the weight of its judgement by `rfl`:
-- `change _ ≤ (Axiom.congrNonneg a b).judgement.weight`,
-- `simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,`
-- `Atom.size]`, then `omega` (the cost is the weight `2 |a| + 2 |b| + 4`).
@[blueprint "aux:cert-eq-cost-nonneg"
  (statement := /-- $|a|+|b|\le\mathrm{cost}(a=b,\ 0\le a\Rightarrow0\le b)$. -/)]
lemma size_le_cost_congrNonneg (a b : Expr V) :
    a.size + b.size ≤ (Axiom.congrNonneg a b).cost := by
  change _ ≤ (Axiom.congrNonneg a b).judgement.weight
  simp only [Axiom.judgement, Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
    Atom.size]
  omega

/-! ### The final bounds -/

-- HINT: `rw [compileDepth, Nat.add_mul]`, then `omega` (`c * (d₀ + 2)` is an atom for `omega`;
-- `(c + 2) (d₀ + 2) + 8 = c (d₀ + 2) + 2 (d₀ + 2) + 8`).
@[blueprint "aux:cert-eq-compile-depth"
  (statement := /-- If $D\le3+c\,(d_0+2)$ then $D+4\le D(d_0,c)=(c+2)(d_0+2)+8$. -/)]
lemma add_four_le_compileDepth {d₀ c D : ℕ} (hD : D ≤ 3 + c * (d₀ + 2)) :
    D + 4 ≤ compileDepth d₀ c := by
  rw [compileDepth, Nat.add_mul]
  omega

-- HINT: `exact (depth_enc_le A e).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 3)`.
@[blueprint "aux:cert-eq-enc-depth"
  (statement := /-- If $\mathrm{od}(e)\le c$ then the bit formulas of $[\![e]\!]$ have depth
    at most $3+c\,(d_0+2)$. -/)]
lemma depth_enc_le_of_opDepth_le (A : ArithPackage) {e : Expr V} {c : ℕ} (h : e.opDepth ≤ c) :
    (enc A.toArithTemplates e).2.depth ≤ 3 + c * (A.d₀ + 2) := by
  exact (depth_enc_le A e).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 3)

-- HINT: `have h := Nat.one_le_pow K₀ cost hcost`,
-- `rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]`, then `omega` (`K₀ * cost ^ K₀` and
-- `cost ^ K₀` are atoms for `omega`).
@[blueprint "aux:cert-eq-final-succ"
  (statement := /-- For natural numbers with $\mathrm{cost}\ge1$ and
    $n\le3K_0\,\mathrm{cost}^{K_0}$: $n+1\le(3K_0+1)\,\mathrm{cost}^{K_0}$. -/)]
lemma eqFinal_succ_le_mul_pow {n K₀ cost : ℕ} (hcost : 1 ≤ cost) (hn : n ≤ 3 * (K₀ * cost ^ K₀)) :
    n + 1 ≤ (3 * K₀ + 1) * cost ^ K₀ := by
  have h := Nat.one_le_pow K₀ cost hcost
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

-- HINT: `exact Nat.mul_le_mul hc (Nat.pow_le_pow_right hm hk)`.
@[blueprint "aux:cert-eq-final-mono"
  (statement := /-- For natural numbers with $c\le C$, $k\le k'$ and $m\ge1$:
    $c\,m^k\le C\,m^{k'}$. -/)]
lemma eqFinal_mul_pow_le_of_le {c k C k' m : ℕ} (hc : c ≤ C) (hk : k ≤ k') (hm : 1 ≤ m) :
    c * m ^ k ≤ C * m ^ k' := by
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right hm hk)

-- HINT: `calc C * m ^ k ≤ C * ((3 * K₀ + 1) * cost ^ K₀) ^ k :=`
-- `      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm k)`
-- `  _ = C * (3 * K₀ + 1) ^ k * cost ^ (K₀ * k) := by rw [mul_pow, ← pow_mul, mul_assoc]`
--     (or `by ring`)
-- `  _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _)`
-- `      (Nat.pow_le_pow_right hcost (Nat.le_add_left _ _))`.
@[blueprint "aux:cert-eq-final-pow"
  (statement := /-- For natural numbers with $\mathrm{cost}\ge1$ and
    $m\le(3K_0+1)\,\mathrm{cost}^{K_0}$, and $K=C\,(3K_0+1)^k+K_0k$:
    $C\,m^k\le K\,\mathrm{cost}^K$. -/)]
lemma eqFinal_mul_pow_le {C k K₀ m cost : ℕ} (hcost : 1 ≤ cost)
    (hm : m ≤ (3 * K₀ + 1) * cost ^ K₀) :
    C * m ^ k ≤ (C * (3 * K₀ + 1) ^ k + K₀ * k) * cost ^ (C * (3 * K₀ + 1) ^ k + K₀ * k) := by
  calc C * m ^ k
      ≤ C * ((3 * K₀ + 1) * cost ^ K₀) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm k)
    _ = C * (3 * K₀ + 1) ^ k * cost ^ (K₀ * k) := by
        rw [mul_pow, ← pow_mul]; ring
    _ ≤ (C * (3 * K₀ + 1) ^ k + K₀ * k) *
          cost ^ (C * (3 * K₀ + 1) ^ k + K₀ * k) := by
        apply Nat.mul_le_mul
        · exact Nat.le_add_right _ _
        · apply Nat.pow_le_pow_right hcost
          exact Nat.le_add_left _ _

@[blueprint "aux:cert-eq-final-size"
  (statement := /-- For natural numbers with $c\le2000$, $k\le4$, $\mathrm{cost}\ge1$ and
    $n\le3K_0\,\mathrm{cost}^{K_0}$, and $K=2000\,(3K_0+1)^4+4K_0$:
    $c\,(n+1)^k\le K\,\mathrm{cost}^K$. -/)]
lemma eqFinal_size_le {c k n K₀ cost : ℕ} (hc : c ≤ 2000) (hk : k ≤ 4) (hcost : 1 ≤ cost)
    (hn : n ≤ 3 * (K₀ * cost ^ K₀)) :
    c * (n + 1) ^ k ≤
      (2000 * (3 * K₀ + 1) ^ 4 + K₀ * 4) * cost ^ (2000 * (3 * K₀ + 1) ^ 4 + K₀ * 4) :=
  (eqFinal_mul_pow_le_of_le hc hk (Nat.succ_pos n)).trans
    (eqFinal_mul_pow_le hcost (eqFinal_succ_le_mul_pow hcost hn))

variable (A : ArithPackage)

/-- The equality axioms that do not involve the templates compile. -/
@[blueprint "lem:cert-compile-equality"
  (statement := /-- \emph{(E), structural part, compiles.} For every arithmetic package and
    every $c$ there is $K$ such that reflexivity, symmetry, transitivity, the congruence of
    negation and the transport of nonnegativity along an equality compile with constant
    $K$. -/)]
theorem compile_equality (c : ℕ) : ∃ K : ℕ, ∀ (V : Type u) (a b d : Expr V),
    AxiomCompiles A c K (.refl a) ∧ AxiomCompiles A c K (.symm a b) ∧
      AxiomCompiles A c K (.trans a b d) ∧ AxiomCompiles A c K (.congrNeg a b) ∧
      AxiomCompiles A c K (.congrNonneg a b) := by
  /-- $K=2000\,(3K_0+1)^4+4K_0$, where $K_0$ is the constant of the size bound of the
  encodings: the five derivations are the generic ones for the interfaces $[\![a]\!]$,
  $[\![b]\!]$, $[\![d]\!]$, of size at most $2000\,(N+1)^4$ with
  $N\le3K_0\,\mathrm{cost}^{K_0}$ the total size of the interfaces, and of depth at most
  $3+c\,(d_0+2)+4$. -/
  obtain ⟨K₀, hK₀⟩ := size_enc_le A c
  have hsz : ∀ {V : Type u} (e : Expr V) {cost : ℕ}, e.opDepth ≤ c → e.size ≤ cost →
      (enc A.toArithTemplates e).2.size ≤ K₀ * cost ^ K₀ := fun e _ he hs =>
    (hK₀ _ e he).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
  refine ⟨2000 * (3 * K₀ + 1) ^ 4 + K₀ * 4, fun V a b d => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · /-- Reflexivity. -/
    intro hc
    have ha := opDepth_of_refl hc
    have hcost := size_le_cost_refl a
    have hpos := Expr.size_pos a
    have hda := depth_enc_le_of_opDepth_le A ha
    have hsa := hsz a ha hcost
    refine (PTK.Derives.eqFormula_refl (hyps := ∅) (enc A.toArithTemplates a).2).mono_bounds
      (add_four_le_compileDepth (max_le hda (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))
  · /-- Symmetry. -/
    intro hc
    obtain ⟨ha, hb⟩ := opDepth_of_symm hc
    have hcost := size_le_cost_symm a b
    have hpos := Expr.size_pos a
    have hda := depth_enc_le_of_opDepth_le A ha
    have hdb := depth_enc_le_of_opDepth_le A hb
    have hsa := hsz a ha (cost := (Axiom.symm a b).cost) (by omega)
    have hsb := hsz b hb (cost := (Axiom.symm a b).cost) (by omega)
    refine (PTK.Derives.eqFormula_symm (hyps := ∅) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2).mono_bounds
      (add_four_le_compileDepth (max_le (max_le hda hdb) (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))
  · /-- Transitivity. -/
    intro hc
    obtain ⟨ha, hb, hd⟩ := opDepth_of_trans hc
    have hcost := size_le_cost_trans a b d
    have hpos := Expr.size_pos a
    have hda := depth_enc_le_of_opDepth_le A ha
    have hdb := depth_enc_le_of_opDepth_le A hb
    have hdd := depth_enc_le_of_opDepth_le A hd
    have hsa := hsz a ha (cost := (Axiom.trans a b d).cost) (by omega)
    have hsb := hsz b hb (cost := (Axiom.trans a b d).cost) (by omega)
    have hsd := hsz d hd (cost := (Axiom.trans a b d).cost) (by omega)
    refine (PTK.Derives.eqFormula_trans (hyps := ∅) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2 (enc A.toArithTemplates d).2).mono_bounds
      (add_four_le_compileDepth (max_le (max_le (max_le hda hdb) hdd) (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))
  · /-- Congruence of negation: the encoding of $-a$ is the negative of the encoding of
    $a$. -/
    intro hc
    obtain ⟨hna, hnb, ha, hb⟩ := opDepth_of_congrNeg hc
    have hcost := size_le_cost_congrNeg a b
    have hpos := Expr.size_pos a
    have hda : (enc A.toArithTemplates a).2.neg.depth ≤ 3 + c * (A.d₀ + 2) :=
      depth_enc_le_of_opDepth_le A hna
    have hdb : (enc A.toArithTemplates b).2.neg.depth ≤ 3 + c * (A.d₀ + 2) :=
      depth_enc_le_of_opDepth_le A hnb
    have hsa := hsz a ha (cost := (Axiom.congrNeg a b).cost) (by omega)
    have hsb := hsz b hb (cost := (Axiom.congrNeg a b).cost) (by omega)
    refine (PTK.Derives.eqFormula_neg (hyps := ∅) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2).mono_bounds
      (add_four_le_compileDepth (max_le (max_le hda hdb) (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))
  · /-- Transport of nonnegativity. -/
    intro hc
    obtain ⟨ha, hb⟩ := opDepth_of_congrNonneg hc
    have hcost := size_le_cost_congrNonneg a b
    have hpos := Expr.size_pos a
    have hda := depth_enc_le_of_opDepth_le A ha
    have hdb := depth_enc_le_of_opDepth_le A hb
    have hsa := hsz a ha (cost := (Axiom.congrNonneg a b).cost) (by omega)
    have hsb := hsz b hb (cost := (Axiom.congrNonneg a b).cost) (by omega)
    refine (PTK.Derives.eqFormula_nonneg (hyps := ∅) (enc A.toArithTemplates a).2
      (enc A.toArithTemplates b).2).mono_bounds
      (add_four_le_compileDepth (max_le (max_le hda hdb) (by omega)))
      (eqFinal_size_le (by norm_num) (by norm_num) (by omega) (by omega))

end Cert

end TC0SubExp
