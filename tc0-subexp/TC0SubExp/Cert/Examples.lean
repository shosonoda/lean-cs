import TC0SubExp.Cert.Derived

/-!
# The certified arithmetic calculus: three representative derivations

Theorem module: the acceptance test of the calculus of `TC0SubExp.Cert.Defs`. Three identities
of the kinds that the certified layer of Part I needs are derived **in the calculus**, with
explicit cost and operation-depth bounds. No hypothesis sets are used except where stated, so
by `Cert.Derives.valid` all conclusions are true identities.

* **(a) Local truth tables and their product** (`lem:orb`, first step; `lem:basis`: "prove it
  for symbolic `a` by the local truth table"). `Example.prod_congr_tt`: if for every block `j`
  of a list `l` the expressions `a j`, `b j` have their variables in the block `X j` and the
  same value, then `∏ⱼ a j = ∏ⱼ b j` is derivable at the cost
  `∑ⱼ 2^|X j| (|a j| + |b j| + 2)` plus a polynomial. `Example.orbit_product` is the instance
  `∏_ω Tab_{W_ω}(X_ω) = ∏_ω ∑_β Tab_{A_{ω,β}}(X_ω)`. `Example.tab_restrict` is the certified
  restriction of one table under the literals of a partial assignment (`lem:tablerestrict`).
* **(b) Rectangular distributivity** (`lem:arraytemplates` (3); used by `thm:common`,
  `thm:two` and `lem:lift`): `Example.sum_mul_sum`,
  `(∑ᵢ aᵢ)(∑ⱼ bⱼ) = ∑ᵢ ∑ⱼ aᵢ bⱼ`, derived from the recurrences by two unrolled inductions
  (`Example.mul_sum`, `Example.sum_mul`) and the ring axioms (`Example.mul_zero`,
  `Example.eq_zero_of_add_self`). Together with `Derives.eq_zero_of_const_mul` (cancellation
  of a nonzero constant) these are the arithmetic steps of the identity
  `Δ f = (uᵀB)(M v)` of `BlockProduct.common_layout`.
* **(c) One descent step** (`Lift.descent_step`, template (5) of `lem:arraytemplates`):
  `Example.eq_zero_of_sum_sq`, from `∑ₐ gₐ² = 0` derive `g = 0` for every entry, using
  `Example.nonneg_sum_sq`.

What is simplified: (a) and (c) are stated for arbitrary expressions instead of the specific
block-product formulas; (b) is the rectangular law itself, not the full matrix identity (whose
remaining steps are congruences, `mul_sum` and one interchange of two sums); in (c) the cost of
all `m` conclusions is quadratic in `m` because every conclusion is derived separately.
-/

namespace TC0SubExp

namespace Cert

universe u

open _root_.TC0SubExp.Cert.Expr

namespace Example

variable {V : Type u} {H : Set (Judgement V)} {c : ℕ}

/-- Closes side goals on operation depths. -/
local macro "depth_tac" : tactic =>
  `(tactic| (simp only [Atom.depthList, Atom.depth, Expr.opDepth, Expr.opDepthList,
      Expr.opDepthList_append, List.map_append, List.map_cons, List.map_nil] at *; omega))

@[blueprint "aux:cert-depth-nil"
  (statement := /-- The empty list of atoms has operation depth $0\le c$. -/)]
theorem depthList_nil_le (c : ℕ) : Atom.depthList ([] : List (Atom V)) ≤ c := by
  simp [Atom.depthList]

/-! ### (a) Local truth tables and their product -/

/-- **Example (a).** Blockwise truth-table equalities and their product over the blocks. -/
@[blueprint "lem:cert-example-tables"
  (statement := /-- \textbf{Example (a): local truth tables and their product.} Let $l$ be a
    list of $m$ blocks; for $j\in l$ let $X_j$ be a list of variables and $a_j,b_j$ expressions
    of operation depth $<c$ whose variables lie in $X_j$ and with
    $\mathrm{eval}_\sigma(a_j)=\mathrm{eval}_\sigma(b_j)$ for all $\sigma$. Then, with
    $A=\sum_j|a_j|$, $B=\sum_j|b_j|$,
    \[ \mathsf{Cert}\Bigl[c,\ \sum_{j\in l}2^{|X_j|}(|a_j|+|b_j|+2)+(2m+2)(2(A+B)+m+4)\Bigr]
       \vdash\ \Rightarrow\prod(a_j)_{j\in l}=\prod(b_j)_{j\in l}. \]
    (Paper, proof of Lemma \texttt{lem:orb}: ``$W_\omega=\sum_\beta A_{\omega,\beta}$ is a true
    integer-valued equality on at most $2q_\omega$ Boolean inputs. Construct its truth-table
    proof. Multiplying these identities \dots''.) -/)]
theorem prod_congr_tt {ι : Type*} (l : List ι) (X : ι → List V) (a b : ι → Expr V)
    (ha : ∀ j ∈ l, (a j).vars ⊆ X j) (hb : ∀ j ∈ l, (b j).vars ⊆ X j)
    (hval : ∀ j ∈ l, ∀ σ : V → Bool, (a j).eval σ = (b j).eval σ)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    Derives H c ((l.map fun j => 2 ^ (X j).length * ((a j).size + (b j).size + 2)).sum +
        (2 * l.length + 2) * (2 * (sizeList (l.map a) + sizeList (l.map b)) + l.length + 4))
      ([] ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))]) := by
  have h := Derives.congr_prod_map (H := H) (c := c) (Γ := []) l a b
    (fun j => 2 ^ (X j).length * ((a j).size + (b j).size + 2))
    (fun j hj => Derives.tt_eq (X j) (a j) (b j) (ha j hj) (hb j hj) (hval j hj) (by
      have h1 := opDepthList_le_iff.1 (le_refl (opDepthList (l.map a))) (a j)
        (List.mem_map_of_mem hj)
      have h2 := opDepthList_le_iff.1 (le_refl (opDepthList (l.map b))) (b j)
        (List.mem_map_of_mem hj)
      omega))
    (depthList_nil_le c) hc
  exact h.mono_cost (by simp)

@[blueprint "aux:cert-vars-sum-tab"
  (statement := /-- All variables of a sum of table terms on the same list $X$ of variables
    lie in $X$. -/)]
theorem varsList_map_tab_subset {κ : Type*} (X : List V) (A : κ → List Bool → ℤ)
    (L : List κ) : varsList (L.map fun β => tab X (A β)) ⊆ X := by
  induction L with
  | nil => simp [varsList]
  | cons β L ih => simpa [varsList, vars] using ih

/-- The instance of example (a) in the proof of `lem:orb`: the product over the orbits of the
local identities `W_ω = ∑_β A_{ω,β}`. -/
@[blueprint "lem:cert-example-orbit"
  (statement := /-- \textbf{Example (a), orbit form.} Let $l$ be a list of orbits; for
    $\omega\in l$ let $X_\omega$ be the list of its endpoint bits, $w_\omega$ an integer truth
    table and $(A_{\omega,\beta})_{\beta\in\Lambda_\omega}$ a list of integer truth tables on
    $X_\omega$ with $w_\omega(x)=\sum_{\beta\in\Lambda_\omega}A_{\omega,\beta}(x)$ for all
    $x$. Then for $c\ge2$ the identity
    \[ \prod_{\omega\in l}\mathrm{Tab}_{w_\omega}(X_\omega)=
       \prod_{\omega\in l}\sum_{\beta\in\Lambda_\omega}\mathrm{Tab}_{A_{\omega,\beta}}(X_\omega) \]
    has a certified derivation of operation depth $c$ and of cost
    $\sum_\omega2^{|X_\omega|}(|a_\omega|+|b_\omega|+2)+(2m+2)(2(A+B)+m+4)$, where
    $a_\omega,b_\omega$ are the two factors of $\omega$ and $A,B$ the total sizes of the two
    lists of factors. -/)]
theorem orbit_product {ι κ : Type*} (l : List ι) (X : ι → List V) (w : ι → List Bool → ℤ)
    (Λ : ι → List κ) (A : ι → κ → List Bool → ℤ)
    (hw : ∀ j ∈ l, ∀ x : List Bool, w j x = ((Λ j).map fun β => A j β x).sum) (hc : 2 ≤ c) :
    Derives H c
      ((l.map fun j => 2 ^ (X j).length * ((tab (X j) (w j)).size +
          (sum ((Λ j).map fun β => tab (X j) (A j β))).size + 2)).sum +
        (2 * l.length + 2) * (2 * (sizeList (l.map fun j => tab (X j) (w j)) +
          sizeList (l.map fun j => sum ((Λ j).map fun β => tab (X j) (A j β)))) +
            l.length + 4))
      ([] ⟹ᶜ [.eq (prod (l.map fun j => tab (X j) (w j)))
        (prod (l.map fun j => sum ((Λ j).map fun β => tab (X j) (A j β))))]) := by
  refine prod_congr_tt l X (fun j => tab (X j) (w j))
    (fun j => sum ((Λ j).map fun β => tab (X j) (A j β))) (fun j _ => by simp [vars])
    (fun j _ => by simpa [vars] using varsList_map_tab_subset (X j) (A j) (Λ j))
    (fun j hj σ => by
      simp only [eval, evalList_eq_map, List.map_map, hw j hj]
      rfl) ?_
  have h1 : opDepthList (l.map fun j => tab (X j) (w j)) ≤ 0 :=
    opDepthList_le_iff.2 fun e he => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
      simp [opDepth]
  have h2 : opDepthList (l.map fun j => sum ((Λ j).map fun β => tab (X j) (A j β))) ≤ 1 :=
    opDepthList_le_iff.2 fun e he => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
      have : opDepthList ((Λ j).map fun β => tab (X j) (A j β)) ≤ 0 :=
        opDepthList_le_iff.2 fun e he => by
          obtain ⟨β, _, rfl⟩ := List.mem_map.1 he
          simp [opDepth]
      simp only [opDepth]
      omega
  omega

/-- The certified restriction of one explicit table (`lem:tablerestrict` for a table term):
under the literals of a partial assignment on the variables of the table, the table equals its
restriction. -/
@[blueprint "lem:cert-example-tablerestrict"
  (statement := /-- \textbf{Example (a'), restriction of a table.} Let
    $\mathrm{Tab}_f(\mathbf x)$ be a table term on $q$ variables, $\rho$ a partial assignment,
    and $\Gamma$ a list of literals $v=b$ on variables of $\mathbf x$ that contains the literal
    $v=\rho(v)$ for every variable fixed by $\rho$. Then for every $c$
    \[ \mathsf{Cert}\bigl[c,\ 2^q\,\mathrm{wt}(\Gamma\Rightarrow
       \mathrm{Tab}_f(\mathbf x)=\mathrm{Tab}_{f^\rho}(\mathbf x))\bigr]\vdash
       \Gamma\Rightarrow\mathrm{Tab}_f(\mathbf x)=\mathrm{Tab}_{f^\rho}(\mathbf x), \]
    a single truth-table axiom. (Paper, Lemma \texttt{lem:tablerestrict}: ``for each block and
    each assignment to its remaining variables, the old table after substitution and the
    restricted table select the same integer entry''. For a compound expression the same
    judgement follows by the congruence axioms from its table terms.) -/)]
theorem tab_restrict (ps : List (V × Bool)) (xs : List V) (f : List Bool → ℤ)
    (ρ : V → Option Bool) (hps : ∀ p ∈ ps, p.1 ∈ xs)
    (hρ : ∀ v b, ρ v = some b → (v, b) ∈ ps) :
    Derives H c
      (2 ^ xs.length * ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ
        [.eq (tab xs f) ((tab xs f).restrict ρ)]).weight)
      ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)]) := by
  refine Derives.ax (H := H) (c := c) (.tt xs (ps.map fun p => Atom.lit p.1 p.2)
    [.eq (tab xs f) ((tab xs f).restrict ρ)] ?_ ?_ ?_) ?_
  · intro P hP
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hP
    simpa [Atom.vars] using hps p hp
  · simp [Atom.vars, vars, restrict]
  · intro σ hσ
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [Atom.Holds, restrict, eval, overrideList_map]
    congr 1
    refine (List.map_congr_left fun v _ => ?_).symm
    cases hv : ρ v with
    | none => rfl
    | some b => exact (hσ (.lit v b) (List.mem_map.2 ⟨(v, b), hρ v b hv, rfl⟩)).symm
  · refine Judgement.depth_le_iff.2 ⟨fun P hP => ?_, fun P hP => ?_⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hP
      simp [Atom.depth]
    · obtain rfl : P = .eq (tab xs f) ((tab xs f).restrict ρ) := by
        simpa [Axiom.judgement] using hP
      simp [Atom.depth, opDepth, restrict]

/-! ### (b) Rectangular distributivity -/

/-- `x + x = x ⊢ x = 0`, from the additive group axioms. -/
@[blueprint "lem:cert-example-add-self"
  (statement := /-- From $\mathsf{Cert}[c,s]\vdash\ \Rightarrow x+x=x$ with
    $\mathrm{od}(x)+3\le c$: $\mathsf{Cert}[c,\ s+800(|x|+1)]\vdash\ \Rightarrow x=\underline0$.
    Derivation: $x=x+\underline0=x+(x+(-x))=(x+x)+(-x)=x+(-x)=\underline0$. -/)]
theorem eq_zero_of_add_self {s : ℕ} {x : Expr V}
    (h : Derives H c s ([] ⟹ᶜ [.eq (add x x) x])) (hc : x.opDepth + 3 ≤ c) :
    Derives H c (s + 800 * (x.size + 1)) ([] ⟹ᶜ [.eq x (const 0)]) := by
  have hΓ := depthList_nil_le (V := V) c
  -- x = x + 0
  have h5 := Derives.eq_symm (Derives.ax_ctx (H := H) (c := c) (Γ := []) (.addZero x) rfl rfl hΓ
    (by depth_tac))
  -- x + (-x) = 0
  have h6 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.addNeg x) rfl rfl hΓ (by depth_tac)
  -- x + 0 = x + (x + (-x))
  have h7 := Derives.congr_add (Derives.eq_refl (H := H) x hΓ (by omega)) (Derives.eq_symm h6)
    (by depth_tac)
  -- x + (x + (-x)) = (x + x) + (-x)
  have h8 := Derives.eq_symm (Derives.ax_ctx (H := H) (c := c) (Γ := [])
    (.addAssoc x x (neg x)) rfl rfl hΓ (by depth_tac))
  -- (x + x) + (-x) = x + (-x)
  have h9 := Derives.congr_add h (Derives.eq_refl (H := H) (neg x) hΓ (by depth_tac))
    (by depth_tac)
  have h10 := Derives.eq_trans (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans h5 h7) h8)
    h9) h6
  refine h10.mono_cost ?_
  simp [Atom.size, Expr.size]
  omega

/-- `a * 0 = 0`, from the ring axioms. -/
@[blueprint "lem:cert-example-mul-zero"
  (statement := /-- For $\mathrm{od}(a)+4\le c$:
    $\mathsf{Cert}[c,\ 4000(|a|+1)]\vdash\ \Rightarrow a\cdot\underline0=\underline0$.
    Derivation: $a\cdot\underline0+a\cdot\underline0=a\cdot(\underline0+\underline0)=
    a\cdot\underline0$, then cancel. -/)]
theorem mul_zero (a : Expr V) (hc : a.opDepth + 4 ≤ c) :
    Derives H c (4000 * (a.size + 1)) ([] ⟹ᶜ [.eq (mul a (const 0)) (const 0)]) := by
  have hΓ := depthList_nil_le (V := V) c
  -- 0 + 0 = 0
  have h1 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.addZero (const 0)) rfl rfl hΓ
    (by depth_tac)
  -- a * (0 + 0) = a * 0 + a * 0
  have h2 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.mulAdd a (const 0) (const 0)) rfl rfl
    hΓ (by depth_tac)
  -- a * (0 + 0) = a * 0
  have h3 := Derives.congr_mul (Derives.eq_refl (H := H) a hΓ (by omega)) h1 (by depth_tac)
  -- a * 0 + a * 0 = a * 0
  have h4 := Derives.eq_trans (Derives.eq_symm h2) h3
  have h5 := eq_zero_of_add_self h4 (by depth_tac)
  refine h5.mono_cost ?_
  simp [Atom.size, Expr.size]
  omega

@[blueprint "aux:cert-size-map-mul-left"
  (statement := /-- $\sum_j|a\cdot b_j|=\sum_j|b_j|+n(|a|+1)$ for a list of $n$ expressions
    $b_j$. -/)]
theorem sizeList_map_mul_left (a : Expr V) (bs : List (Expr V)) :
    sizeList (bs.map (mul a)) = sizeList bs + bs.length * (a.size + 1) := by
  induction bs with
  | nil => simp [sizeList]
  | cons b bs ih =>
    simp only [List.map_cons, sizeList, Expr.size, ih, List.length_cons]
    ring

@[blueprint "aux:cert-size-map-mul-right"
  (statement := /-- $\sum_i|a_i\cdot b|=\sum_i|a_i|+m(|b|+1)$ for a list of $m$ expressions
    $a_i$. -/)]
theorem sizeList_map_mul_right (b : Expr V) (as : List (Expr V)) :
    sizeList (as.map fun a => mul a b) = sizeList as + as.length * (b.size + 1) := by
  induction as with
  | nil => simp [sizeList]
  | cons a as ih =>
    simp only [List.map_cons, sizeList, Expr.size, ih, List.length_cons]
    ring

@[blueprint "aux:cert-depth-map-mul"
  (statement := /-- The products $a\cdot b_j$ and $b_j\cdot a$ of an expression $a$ with the
    entries of a list have operation depth at most
    $\max(\mathrm{od}(a),\max_j\mathrm{od}(b_j))+1$. -/)]
theorem opDepthList_map_mul (a : Expr V) (bs : List (Expr V)) :
    opDepthList (bs.map (mul a)) ≤ max a.opDepth (opDepthList bs) + 1 ∧
      opDepthList (bs.map fun b => mul b a) ≤ max a.opDepth (opDepthList bs) + 1 := by
  constructor <;>
  · refine opDepthList_le_iff.2 fun e he => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    have := opDepthList_le_iff.1 (le_refl (opDepthList bs)) b hb
    simp only [opDepth]
    omega

/-- Left distributivity over an iterated sum: `a * ∑ⱼ bⱼ = ∑ⱼ a * bⱼ`, by an unrolled induction
on the length of the list. -/
@[blueprint "lem:cert-example-mul-sum"
  (statement := /-- \emph{Scalar distributivity} (Lemma \texttt{lem:arraytemplates} (3),
    $c\sum_ia_i=\sum_ica_i$). Let $b_1,\dots,b_n$ and $a$ be expressions with
    $\max(\mathrm{od}(a),\max_j\mathrm{od}(b_j))+4\le c$, and
    $W\ge\sum_j|b_j|+n(|a|+1)+|a|+4$. Then
    \[ \mathsf{Cert}[c,\ 5000\,(n+1)\,W]\vdash\ \Rightarrow
       a\cdot\sum(b_1,\dots,b_n)=\sum(a\cdot b_1,\dots,a\cdot b_n). \]
    The induction is unrolled: for every prefix the two sides are written from the original
    $b_j$, so the operation depth does not grow with $n$. The step uses the recurrence (I) on
    both sides, the distributive law and congruence; the base case is
    $a\cdot\underline0=\underline0$. -/)]
theorem mul_sum (a : Expr V) (bs : List (Expr V)) {W : ℕ}
    (hW : sizeList bs + bs.length * (a.size + 1) + a.size + 4 ≤ W)
    (hc : max a.opDepth (opDepthList bs) + 4 ≤ c) :
    Derives H c (5000 * (bs.length + 1) * W)
      ([] ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))]) := by
  have hΓ := depthList_nil_le (V := V) c
  induction bs using List.reverseRecOn with
  | nil =>
    have t1 : Derives H c _ ([] ⟹ᶜ [.eq (sum []) (const 0)]) :=
      Derives.tt_eq [] (sum []) (const 0) (by simp [vars, varsList]) (by simp [vars])
        (fun σ => by simp [eval, evalList]) (by depth_tac)
    have b1 := Derives.congr_mul (Derives.eq_refl (H := H) a hΓ (by depth_tac)) t1
      (by depth_tac)
    have b2 := mul_zero (H := H) (c := c) a (by depth_tac)
    have b3 := Derives.eq_trans (Derives.eq_trans b1 b2) (Derives.eq_symm t1)
    refine b3.mono_cost ?_
    simp [Expr.size, sizeList] at hW ⊢
    omega
  | append_singleton bs b ih =>
    have hmap := (opDepthList_map_mul a bs).1
    have hW' : sizeList bs + bs.length * (a.size + 1) + a.size + 4 ≤ W := by
      simp only [sizeList_append, sizeList, List.length_append, List.length_cons,
        List.length_nil, add_mul, one_mul] at hW
      omega
    have ih' := ih hW' (by depth_tac)
    -- ∑ (bs, b) = ∑ bs + b
    have g1 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.sumSnoc bs b) rfl rfl hΓ
      (by depth_tac)
    -- a * ∑ (bs, b) = a * (∑ bs + b)
    have g2 := Derives.congr_mul (Derives.eq_refl (H := H) a hΓ (by depth_tac)) g1
      (by depth_tac)
    -- a * (∑ bs + b) = a * ∑ bs + a * b
    have g3 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.mulAdd a (sum bs) b) rfl rfl hΓ
      (by depth_tac)
    -- a * ∑ bs + a * b = ∑ (a * bs) + a * b
    have g4 := Derives.congr_add ih' (Derives.eq_refl (H := H) (mul a b) hΓ (by depth_tac))
      (by depth_tac)
    -- ∑ (a * bs, a * b) = ∑ (a * bs) + a * b
    have g5 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.sumSnoc (bs.map (mul a)) (mul a b))
      rfl rfl hΓ (by depth_tac)
    have g6 := Derives.eq_trans (Derives.eq_trans (Derives.eq_trans g2 g3) g4)
      (Derives.eq_symm g5)
    rw [List.map_append, List.map_cons, List.map_nil]
    refine g6.mono_cost ?_
    have hlen : 5000 * ((bs ++ [b]).length + 1) * W
        = 5000 * (bs.length + 1) * W + 5000 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]; ring
    rw [hlen]
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size,
      sizeList_append, sizeList, sizeList_map_mul_left, List.length_append, List.length_cons,
      List.length_nil, add_mul, one_mul] at hW ⊢
    omega

/-- Right distributivity over an iterated sum: `(∑ᵢ aᵢ) * b = ∑ᵢ aᵢ * b`. -/
@[blueprint "lem:cert-example-sum-mul"
  (statement := /-- Let $a_1,\dots,a_m$ and $b$ be expressions with
    $\max(\mathrm{od}(b),\max_i\mathrm{od}(a_i))+4\le c$ and
    $W\ge\sum_i|a_i|+m(|b|+1)+|b|+4$. Then
    $\mathsf{Cert}[c,\ 6000\,(m+1)\,W]\vdash\ \Rightarrow
    \sum(a_1,\dots,a_m)\cdot b=\sum(a_1\cdot b,\dots,a_m\cdot b)$
    (commutativity, scalar distributivity, and commutativity in every entry by the congruence
    of iterated sums). -/)]
theorem sum_mul (as : List (Expr V)) (b : Expr V) {W : ℕ}
    (hW : sizeList as + as.length * (b.size + 1) + b.size + 4 ≤ W)
    (hc : max b.opDepth (opDepthList as) + 4 ≤ c) :
    Derives H c (6000 * (as.length + 1) * W)
      ([] ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))]) := by
  have hΓ := depthList_nil_le (V := V) c
  have hmap := opDepthList_map_mul b as
  have c1 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.mulComm (sum as) b) rfl rfl hΓ
    (by depth_tac)
  have c2 := mul_sum (H := H) (c := c) b as hW hc
  have c3 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) as (mul b) (fun a => mul a b)
    (fun _ => 8 * W)
    (fun a ha => (Derives.ax_ctx (H := H) (c := c) (Γ := []) (.mulComm b a) rfl rfl hΓ (by
      have := opDepthList_le_iff.1 (le_refl (opDepthList as)) a ha
      depth_tac)).mono_cost (by
        have := size_le_sizeList ha
        simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
          Expr.size]
        omega))
    hΓ (by omega)
  have c4 := Derives.eq_trans (Derives.eq_trans c1 c2) c3
  refine c4.mono_cost ?_
  have h1 : as.length ≤ as.length * (b.size + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (2 * as.length + 2) * (2 * (sizeList (as.map (mul b)) +
      sizeList (as.map fun a => mul a b)) + Atom.sizeList ([] : List (Atom V)) +
        as.length + 4) ≤ (2 * as.length + 2) * (5 * W) := by
    refine Nat.mul_le_mul_left _ ?_
    simp only [sizeList_map_mul_left, sizeList_map_mul_right, Atom.sizeList_nil]
    omega
  have h3 : (as.map fun _ => 8 * W).sum = as.length * (8 * W) := by simp
  have h4 : W ≤ (as.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
  simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size,
    sizeList_map_mul_left, sizeList_map_mul_right] at h2 ⊢
  rw [h3]
  have h5 : sizeList as + as.length * (b.size + 1) + b.size + 4 ≤ W := hW
  nlinarith [h2, h4, h5]

@[blueprint "aux:cert-size-double-sum"
  (statement := /-- The total size of the list of the inner sums
    $\sum_j a_i\cdot b_j$ ($i\le m$) is at least $m(\sum_j|b_j|+1)$. -/)]
theorem length_mul_le_sizeList_map_sum (as bs : List (Expr V)) :
    as.length * (sizeList bs + 1) ≤ sizeList (as.map fun a => sum (bs.map (mul a))) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, sizeList, Expr.size, sizeList_map_mul_left, List.length_cons,
      add_mul, one_mul]
    omega

/-- **Example (b).** The rectangular distributive law. -/
@[blueprint "lem:cert-example-rect"
  (statement := /-- \textbf{Example (b): rectangular distributivity.} Let $a_1,\dots,a_m$ and
    $b_1,\dots,b_n$ be expressions of operation depth $\le d$, and $c\ge d+5$. Let $N$ be the
    sum of the sizes of the two sides of the identity below. Then
    \[ \mathsf{Cert}[c,\ 20000\,(m+1)(n+1)\,N]\vdash\ \Rightarrow
       \Bigl(\sum(a_1,\dots,a_m)\Bigr)\cdot\Bigl(\sum(b_1,\dots,b_n)\Bigr)
       =\sum\Bigl(\sum(a_i\cdot b_1,\dots,a_i\cdot b_n)\Bigr)_{i\le m}. \]
    The derivation uses only the recurrence (I) for sums, the ring axioms (R) and the equality
    axioms (E): right distributivity for the outer sum, then scalar distributivity in every
    entry. All expressions of the derivation have operation depth $\le d+5$, independently of
    $m$ and $n$. (Paper: Lemma \texttt{lem:arraytemplates} (3),
    $(\sum_ia_i)(\sum_jb_j)=\sum_{i,j}a_ib_j$; used in Theorem \texttt{thm:two}, Lemma
    \texttt{lem:lift} and in $\Delta f=(u^TB)(Mv)$.) -/)]
theorem sum_mul_sum (as bs : List (Expr V))
    (hc : max (opDepthList as) (opDepthList bs) + 5 ≤ c) :
    Derives H c (20000 * (as.length + 1) * (bs.length + 1) *
        ((mul (sum as) (sum bs)).size + (sum (as.map fun a => sum (bs.map (mul a)))).size))
      ([] ⟹ᶜ [.eq (mul (sum as) (sum bs)) (sum (as.map fun a => sum (bs.map (mul a))))]) := by
  have hΓ := depthList_nil_le (V := V) c
  have hD := length_mul_le_sizeList_map_sum as bs
  have hm : as.length ≤ as.length * (sizeList bs + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hmm : as.length * (sizeList bs + 1 + 1) = as.length * (sizeList bs + 1) + as.length := by
    ring
  obtain ⟨N, hN⟩ : ∃ N, N = (mul (sum as) (sum bs)).size +
      (sum (as.map fun a => sum (bs.map (mul a)))).size := ⟨_, rfl⟩
  rw [← hN]
  simp only [Expr.size] at hN
  -- (∑ as) * (∑ bs) = ∑ᵢ aᵢ * (∑ bs)
  have r1 := sum_mul (H := H) (c := c) as (sum bs) (W := 2 * N)
    (by simp only [Expr.size]; omega) (by depth_tac)
  -- every aᵢ * (∑ bs) = ∑ⱼ aᵢ * bⱼ
  have r2 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) as (fun a => mul a (sum bs))
    (fun a => sum (bs.map (mul a))) (fun _ => 5000 * (bs.length + 1) * N)
    (fun a ha => mul_sum (H := H) (c := c) a bs (W := N)
      (by
        have h1 := size_le_sizeList (List.mem_map_of_mem (f := fun a => sum (bs.map (mul a))) ha)
        have h2 := size_le_sizeList ha
        simp only [Expr.size, sizeList_map_mul_left] at h1
        omega)
      (by
        have := opDepthList_le_iff.1 (le_refl (opDepthList as)) a ha
        omega))
    hΓ (by
      have h1 := (opDepthList_map_mul (sum bs) as).2
      have h2 : opDepthList (as.map fun a => sum (bs.map (mul a))) ≤
          max (opDepthList as) (opDepthList bs) + 2 :=
        opDepthList_le_iff.2 fun e he => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
          have h3 := opDepthList_le_iff.1 (le_refl (opDepthList as)) a ha
          have h4 := (opDepthList_map_mul a bs).1
          simp only [opDepth]
          omega
      simp only [opDepth] at h1
      omega)
  have r3 := Derives.eq_trans r1 r2
  refine r3.mono_cost ?_
  have h3 : (as.map fun _ => 5000 * (bs.length + 1) * N).sum
      = as.length * (5000 * (bs.length + 1) * N) := by simp
  have h4 : (2 * as.length + 2) * (2 * (sizeList (as.map fun a => mul a (sum bs)) +
      sizeList (as.map fun a => sum (bs.map (mul a)))) + Atom.sizeList ([] : List (Atom V)) +
        as.length + 4) ≤ (2 * as.length + 2) * (7 * N) := by
    refine Nat.mul_le_mul_left _ ?_
    simp only [sizeList_map_mul_right, Atom.sizeList_nil, Expr.size]
    omega
  have h5 : N ≤ (bs.length + 1) * N := Nat.le_mul_of_pos_left _ (by omega)
  have h6 : as.length * N ≤ as.length * ((bs.length + 1) * N) := Nat.mul_le_mul_left _ h5
  have h7 : 12 * ((mul (sum as) (sum bs)).size + (sum (as.map fun a => mul a (sum bs))).size +
      (sum (as.map fun a => sum (bs.map (mul a)))).size) +
        6 * Atom.sizeList ([] : List (Atom V)) + 24 ≤ 60 * N := by
    simp only [sizeList_map_mul_right, Atom.sizeList_nil, Expr.size]
    omega
  rw [h3]
  nlinarith [h4, h5, h6, h7]

/-! ### (c) One descent step: a sum of squares is zero only if every square is -/

@[blueprint "aux:cert-depth-map-sq"
  (statement := /-- The squares of the entries of a list of expressions of operation depth
    $\le d$ have operation depth $\le d+1$. -/)]
theorem opDepthList_map_sq (gs : List (Expr V)) :
    opDepthList (gs.map fun g => mul g g) ≤ opDepthList gs + 1 := by
  refine opDepthList_le_iff.2 fun e he => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
  have := opDepthList_le_iff.1 (le_refl (opDepthList gs)) g hg
  simp only [opDepth]
  omega

/-- A sum of squares is nonnegative, by an unrolled induction on the length. -/
@[blueprint "lem:cert-example-nonneg-sumsq"
  (statement := /-- Let $g_1,\dots,g_m$ be expressions of operation depth $\le c-3$ and
    $W\ge\sum_i|g_i\cdot g_i|+4$. Then
    $\mathsf{Cert}[c,\ 200\,(m+1)\,W]\vdash\ \Rightarrow0\le\sum(g_1\cdot g_1,\dots,
    g_m\cdot g_m)$: every partial sum of squares is nonnegative, by the recurrence (I),
    $0\le g\cdot g$ and the closure of nonnegativity under addition; the empty sum by a truth
    table on no variables. -/)]
theorem nonneg_sum_sq (gs : List (Expr V)) {W : ℕ}
    (hW : sizeList (gs.map fun g => mul g g) + 4 ≤ W) (hc : opDepthList gs + 3 ≤ c) :
    Derives H c (200 * (gs.length + 1) * W)
      ([] ⟹ᶜ [.nonneg (sum (gs.map fun g => mul g g))]) := by
  have hΓ := depthList_nil_le (V := V) c
  induction gs using List.reverseRecOn with
  | nil =>
    have t : Derives H c _ ([] ⟹ᶜ [.nonneg (sum ([] : List (Expr V)))]) :=
      Derives.ax (.tt [] [] [.nonneg (sum [])] (by simp)
        (by simp [Atom.vars, vars, varsList])
        (fun σ _ => ⟨_, List.mem_singleton_self _, by simp [Atom.Holds, eval, evalList]⟩))
        (by
          simp only [opDepthList] at hc
          simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth,
            opDepthList]
          omega)
    refine t.mono_cost ?_
    simp [Axiom.cost, Atom.size, Expr.size, sizeList] at hW ⊢
    omega
  | append_singleton gs g ih =>
    have hmap := opDepthList_map_sq gs
    have hW' : sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, sizeList_append] at hW
      omega
    have n1 := ih hW' (by depth_tac)
    have n2 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.sqNonneg g) rfl rfl hΓ
      (by depth_tac)
    have n3 := Derives.add_nonneg n1 n2 (by depth_tac)
    have n4 := Derives.ax_ctx (H := H) (c := c) (Γ := [])
      (.sumSnoc (gs.map fun g => mul g g) (mul g g)) rfl rfl hΓ (by depth_tac)
    have n5 := Derives.nonneg_of_eq (Derives.eq_symm n4) n3
    rw [List.map_append, List.map_cons, List.map_nil]
    refine n5.mono_cost ?_
    have hlen : 200 * ((gs ++ [g]).length + 1) * W = 200 * (gs.length + 1) * W + 200 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]; ring
    rw [hlen]
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size,
      sizeList_append, sizeList, List.map_append, List.map_cons, List.map_nil] at hW ⊢
    omega

/-- **Example (c).** A sum of squares is zero only if every entry is zero: one step of the
descent of `Lift.descent_step`. -/
@[blueprint "lem:cert-example-sumsq"
  (statement := /-- \textbf{Example (c): one descent step.} Let $g_1,\dots,g_m$ be
    expressions of operation depth $\le c-3$, $W\ge\sum_i|g_i\cdot g_i|+4$, and
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\ \Rightarrow\sum(g_1\cdot g_1,\dots,g_m\cdot g_m)
    =\underline0$. Then for every $j$:
    \[ \mathsf{Cert}[c,\ s+500\,(m+1)^2\,W]\vdash_{\mathcal H}\ \Rightarrow g_j=\underline0. \]
    Derivation, for the last entry and then by induction on the prefix: the sum is
    $S+g_m\cdot g_m$ with $S$ the sum of the first $m-1$ squares (recurrence (I)); $0\le S$
    and $0\le g_m\cdot g_m$; hence $S=\underline0$ and $g_m\cdot g_m=\underline0$ by (O), and
    $g_m=\underline0$ because there are no zero divisors. (Paper: template (5) of Lemma
    \texttt{lem:arraytemplates}, $\sum_{i<m}v_i^2=0\Rightarrow v_j=0$, as used in the
    descent $H_i=0\Rightarrow H_{i+1}(\xi,a)=0$ of Proposition \texttt{prop:abstractlift}; in
    the semantic layer: \texttt{Lift.descent\_step}.) -/)]
theorem eq_zero_of_sum_sq (gs : List (Expr V)) {W : ℕ}
    (hW : sizeList (gs.map fun g => mul g g) + 4 ≤ W) (hc : opDepthList gs + 3 ≤ c) {s : ℕ}
    (h : Derives H c s ([] ⟹ᶜ [.eq (sum (gs.map fun g => mul g g)) (const 0)])) :
    ∀ g ∈ gs, Derives H c (s + 500 * (gs.length + 1) ^ 2 * W) ([] ⟹ᶜ [.eq g (const 0)]) := by
  have hΓ := depthList_nil_le (V := V) c
  induction gs using List.reverseRecOn generalizing s with
  | nil => intro g hg; simp at hg
  | append_singleton gs g₀ ih =>
    have hmap := opDepthList_map_sq gs
    rw [List.map_append, List.map_cons, List.map_nil] at h
    have hW' : sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, sizeList_append] at hW
      omega
    have hc' : opDepthList gs + 3 ≤ c := by depth_tac
    -- S + g₀² = 0
    have e1 := Derives.eq_symm (Derives.ax_ctx (H := H) (c := c) (Γ := [])
      (.sumSnoc (gs.map fun g => mul g g) (mul g₀ g₀)) rfl rfl hΓ (by depth_tac))
    have e2 := Derives.eq_trans e1 h
    have p1 := nonneg_sum_sq (H := H) (c := c) gs hW' hc'
    have p2 := Derives.ax_ctx (H := H) (c := c) (Γ := []) (.sqNonneg g₀) rfl rfl hΓ
      (by depth_tac)
    have hlen : 500 * ((gs ++ [g₀]).length + 1) ^ 2 * W
        = 500 * (gs.length + 1) ^ 2 * W + 1000 * (gs.length + 1) * W + 500 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]; ring
    have hW'' : (mul g₀ g₀).size + sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, List.map_cons, List.map_nil, sizeList_append, sizeList]
        at hW
      omega
    have hWm : W ≤ (gs.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · -- S = 0, then the induction hypothesis
      have z1 := Derives.eq_zero_of_add_eq_zero p1 p2 e2
      refine (ih hW' hc' z1 g hg).mono_cost ?_
      rw [hlen]
      simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
        Expr.size, sizeList_append, sizeList, Int.natAbs_zero, Nat.size_zero] at hW'' ⊢
      nlinarith [hWm, hW'']
    · obtain rfl : g = g₀ := by simpa using hg
      -- g² + S = 0, hence g² = 0 and g = 0
      have e3 := Derives.ax_ctx (H := H) (c := c) (Γ := [])
        (.addComm (mul g g) (sum (gs.map fun g => mul g g))) rfl rfl hΓ (by depth_tac)
      have e4 := Derives.eq_trans e3 e2
      have z3 := Derives.eq_zero_of_mul_self (Derives.eq_zero_of_add_eq_zero p2 p1 e4)
      refine z3.mono_cost ?_
      rw [hlen]
      simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
        Expr.size, sizeList_append, sizeList, Int.natAbs_zero, Nat.size_zero] at hW'' ⊢
      nlinarith [hWm, hW'']

end Example

end Cert

end TC0SubExp
