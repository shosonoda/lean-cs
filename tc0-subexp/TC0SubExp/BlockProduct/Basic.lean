import TC0SubExp.BlockProduct.Defs

/-!
# Block-product representations: evaluation, restriction, operations, bounds

Basic facts on the definitions of `TC0SubExp.BlockProduct.Defs`:

* locality: `F.vec j x` only depends on the blocks `< j` of `x`, `F.covec j x` on the blocks
  `≥ j`, `F.diag j x` on the block `j`;
* `F.eval x = ∑ i, coeff i * ∏ j, tab i j (x|_j) = ∑ i, covec j x i * vec j x i` for every `j`;
* `lem:tablerestrict-sem`: the re-tabulated representation `F.restrict ρ` evaluates as `F` at
  the overridden assignment, and so do its vectors and its diagonal matrices;
* the evaluation of sums, differences, products, scalar multiples, finite sums, constants;
* bounds: entries of the reachable vectors, values, the entry bounds and the widths of the
  operations.

All statements were tested numerically.
-/

namespace TC0SubExp

open Finset

/-! ## Layouts -/

namespace Layout

variable {X : Type*} {L : ℕ} (blk : X → Fin L)

@[blueprint "aux:bp-mix-zero"
  (statement := /-- $\mathrm{mix}_0(p,x)=x$. -/)]
theorem mix_zero (p x : X → Bool) : mix blk 0 p x = x := by
  funext v
  simp [mix]

@[blueprint "aux:bp-mix-of-le"
  (statement := /-- For $j\ge L$ (all blocks are in the prefix), $\mathrm{mix}_j(p,x)=p$. -/)]
theorem mix_of_le {j : ℕ} (hj : L ≤ j) (p x : X → Bool) : mix blk j p x = p := by
  funext v
  have : (blk v : ℕ) < j := lt_of_lt_of_le (blk v).isLt hj
  simp [mix, this]

@[blueprint "aux:bp-mix-apply-lt"
  (statement := /-- $\mathrm{mix}_j(p,x)_v=p_v$ for a variable $v$ of a block $<j$. -/)]
theorem mix_apply_lt {j : ℕ} (p x : X → Bool) {v : X} (h : (blk v : ℕ) < j) :
    mix blk j p x v = p v := by
  simp [mix, h]

@[blueprint "aux:bp-mix-apply-ge"
  (statement := /-- $\mathrm{mix}_j(p,x)_v=x_v$ for a variable $v$ of a block $\ge j$. -/)]
theorem mix_apply_ge {j : ℕ} (p x : X → Bool) {v : X} (h : j ≤ (blk v : ℕ)) :
    mix blk j p x v = x v := by
  simp [mix, Nat.not_lt.mpr h]

@[blueprint "aux:bp-mix-succ-mix"
  (statement := /-- $\mathrm{mix}_{j+1}(q,\mathrm{mix}_j(p,x))=\mathrm{mix}_{j+1}(q,x)$. -/)]
theorem mix_succ_mix (j : ℕ) (q p x : X → Bool) :
    mix blk (j + 1) q (mix blk j p x) = mix blk (j + 1) q x := by
  funext v
  by_cases h : (blk v : ℕ) < j + 1
  · simp [mix, h]
  · have h' : ¬ (blk v : ℕ) < j := fun h'' => h (Nat.lt_succ_of_lt h'')
    simp [mix, h, h']

@[blueprint "aux:bp-mix-mix-succ"
  (statement := /-- $\mathrm{mix}_j(p,\mathrm{mix}_{j+1}(y,z))
    =\mathrm{mix}_{j+1}(\mathrm{mix}_j(p,y),z)$: the prefix $p$, the block $j$ of $y$, the
    suffix of $z$. -/)]
theorem mix_mix_succ (j : ℕ) (p y z : X → Bool) :
    mix blk j p (mix blk (j + 1) y z) = mix blk (j + 1) (mix blk j p y) z := by
  funext v
  by_cases h : (blk v : ℕ) < j
  · simp [mix, h, Nat.lt_succ_of_lt h]
  · by_cases h' : (blk v : ℕ) < j + 1 <;> simp [mix, h, h']

@[blueprint "aux:bp-override-prefix-assign"
  (statement := /-- Overriding $x$ by the partial assignment that fixes the blocks $<j$ to
    $p$ gives $\mathrm{mix}_j(p,x)$. -/)]
theorem override_prefixAssign (j : ℕ) (p x : X → Bool) :
    override (prefixAssign blk j p) x = mix blk j p x := by
  funext v
  by_cases h : (blk v : ℕ) < j <;> simp [override, prefixAssign, mix, h]

@[blueprint "aux:bp-override-none"
  (statement := /-- Overriding by the empty partial assignment does nothing. -/)]
theorem override_none (x : X → Bool) : override (fun _ => none) x = x := rfl

@[blueprint "aux:bp-restr-extend"
  (statement := /-- The local assignment of the block $j$ of the extension of
    $a\in\{0,1\}^{X_j}$ is $a$. -/)]
theorem restr_extend (j : Fin L) (a : {v : X // blk v = j} → Bool) :
    restr blk j (extend blk j a) = a := by
  funext v
  simp [restr, extend, v.2]

@[blueprint "aux:bp-restr-congr"
  (statement := /-- Two assignments that agree on the block $j$ have the same local
    assignment of the block $j$. -/)]
theorem restr_congr {j : Fin L} {x y : X → Bool} (h : ∀ v, blk v = j → x v = y v) :
    restr blk j x = restr blk j y := by
  funext v
  exact h v.1 v.2

@[blueprint "aux:bp-restr-override"
  (statement := /-- The local assignment of $x[\rho]$ on the block $j$ is the local
    assignment of $x$ overridden by $\rho$. -/)]
theorem restr_override (ρ : X → Option Bool) (j : Fin L) (x : X → Bool) :
    restr blk j (override ρ x) = fun v => (ρ v.1).getD (restr blk j x v) := rfl

end Layout

namespace BlockProduct

open Layout

variable {X : Type*} {L : ℕ} {blk : X → Fin L} {ι κ : Type*}

/-! ## Reachable vectors -/

section Vec

variable (F : BlockProduct blk ι)

@[blueprint "aux:bp-vec-zero"
  (statement := /-- $v_0(x)=\mathbf 1$. -/)]
theorem vec_zero (x : X → Bool) (i : ι) : F.vec 0 x i = 1 := rfl

@[blueprint "aux:bp-vec-succ"
  (statement := /-- $v_{j+1}(x)=D_j(x)\,v_j(x)$, entrywise
    $v_{j+1}(x)_i=D_j(x)_{ii}\,v_j(x)_i$ (the paper's recursion; for $j\ge L$ the factor
    is $1$). -/)]
theorem vec_succ (j : ℕ) (x : X → Bool) (i : ι) :
    F.vec (j + 1) x i = F.diag j x i * F.vec j x i := rfl

@[blueprint "aux:bp-diag-of-lt"
  (statement := /-- For $j<L$, $D_j(x)_{ii}=f_{ij}(x|_{X_j})$. -/)]
theorem diag_of_lt {j : ℕ} (h : j < L) (x : X → Bool) (i : ι) :
    F.diag j x i = F.tab i ⟨j, h⟩ (restr blk ⟨j, h⟩ x) := by
  simp [diag, h]

@[blueprint "aux:bp-diag-of-ge"
  (statement := /-- For $j\ge L$, $D_j(x)=I$. -/)]
theorem diag_of_ge {j : ℕ} (h : L ≤ j) (x : X → Bool) (i : ι) : F.diag j x i = 1 := by
  simp [diag, Nat.not_lt.mpr h]

@[blueprint "aux:bp-diag-congr"
  (statement := /-- $D_j(x)$ only depends on the block $j$ of $x$. -/)]
theorem diag_congr {j : ℕ} {x y : X → Bool} (h : ∀ v, (blk v : ℕ) = j → x v = y v) :
    F.diag j x = F.diag j y := by
  funext i
  by_cases hj : j < L
  · rw [F.diag_of_lt hj, F.diag_of_lt hj]
    congr 1
    exact restr_congr blk fun v hv => h v (by rw [hv])
  · rw [F.diag_of_ge (Nat.not_lt.mp hj), F.diag_of_ge (Nat.not_lt.mp hj)]

@[blueprint "aux:bp-vec-congr"
  (statement := /-- $v_j(x)$ only depends on the prefix $x_{<j}$: if $x$ and $y$ agree on the
    blocks $<j$ then $v_j(x)=v_j(y)$. -/)]
theorem vec_congr {j : ℕ} {x y : X → Bool} (h : ∀ v, (blk v : ℕ) < j → x v = y v) :
    F.vec j x = F.vec j y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    rw [vec_succ, vec_succ, ih fun v hv => h v (Nat.lt_succ_of_lt hv),
      F.diag_congr fun v hv => h v (by omega)]

@[blueprint "aux:bp-vec-eq-prod"
  (statement := /-- $v_j(x)_i=\prod_{k<L,\ k<j}f_{ik}(x|_{X_k})$. -/)]
theorem vec_eq_prod (j : ℕ) (x : X → Bool) (i : ι) :
    F.vec j x i = ∏ k ∈ univ.filter (fun k : Fin L => (k : ℕ) < j), F.tab i k (restr blk k x) := by
  induction j with
  | zero => simp [vec_zero]
  | succ j ih =>
    rw [vec_succ, ih]
    by_cases hj : j < L
    · have hset : univ.filter (fun k : Fin L => (k : ℕ) < j + 1)
          = insert (⟨j, hj⟩ : Fin L) (univ.filter (fun k : Fin L => (k : ℕ) < j)) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [hset, prod_insert (by simp), F.diag_of_lt hj]
    · have hset : univ.filter (fun k : Fin L => (k : ℕ) < j + 1)
          = univ.filter (fun k : Fin L => (k : ℕ) < j) := by
        ext k
        have := k.isLt
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [hset, F.diag_of_ge (Nat.not_lt.mp hj), one_mul]

@[blueprint "aux:bp-vec-of-ge"
  (statement := /-- For $j\ge L$, $v_j=v_L$. -/)]
theorem vec_of_ge {j : ℕ} (h : L ≤ j) (x : X → Bool) : F.vec j x = F.vec L x := by
  funext i
  rw [vec_eq_prod, vec_eq_prod]
  congr 1
  ext k
  have := k.isLt
  simp only [mem_filter, mem_univ, true_and]
  omega

@[blueprint "aux:bp-vec-last"
  (statement := /-- $v_L(x)_i=\prod_{k<L}f_{ik}(x|_{X_k})$. -/)]
theorem vec_last (x : X → Bool) (i : ι) :
    F.vec L x i = ∏ k : Fin L, F.tab i k (restr blk k x) := by
  rw [vec_eq_prod]
  congr 1
  ext k
  simp

@[blueprint "aux:bp-covec-congr"
  (statement := /-- $w_j(x)$ only depends on the suffix $x_{\ge j}$. -/)]
theorem covec_congr {j : ℕ} {x y : X → Bool} (h : ∀ v, j ≤ (blk v : ℕ) → x v = y v) :
    F.covec j x = F.covec j y := by
  funext i
  unfold covec
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [mem_filter] at hk
  congr 1
  exact restr_congr blk fun v hv => h v (by rw [hv]; exact hk.2)

@[blueprint "aux:bp-vec-mix"
  (statement := /-- $v_j(p_{<j},x_{\ge j})=v_j(p)$. -/)]
theorem vec_mix (j : ℕ) (p x : X → Bool) : F.vec j (mix blk j p x) = F.vec j p :=
  F.vec_congr fun _ hv => mix_apply_lt blk p x hv

@[blueprint "aux:bp-covec-mix"
  (statement := /-- $w_j(p_{<j},x_{\ge j})=w_j(x)$. -/)]
theorem covec_mix (j : ℕ) (p x : X → Bool) : F.covec j (mix blk j p x) = F.covec j x :=
  F.covec_congr fun _ hv => mix_apply_ge blk p x hv

@[blueprint "aux:bp-diag-mix"
  (statement := /-- $D_j(p_{<j},x_{\ge j})=D_j(x)$. -/)]
theorem diag_mix (j : ℕ) (p x : X → Bool) : F.diag j (mix blk j p x) = F.diag j x :=
  F.diag_congr fun _ hv => mix_apply_ge blk p x (le_of_eq hv.symm)

@[blueprint "aux:bp-vec-succ-mix"
  (statement := /-- $v_{j+1}(p_{<j},x_{\ge j})=D_j(x)\,v_j(p)$: the columns of $D_j(a)B_j$
    are reachable vectors of length $j+1$. -/)]
theorem vec_succ_mix (j : ℕ) (p x : X → Bool) (i : ι) :
    F.vec (j + 1) (mix blk j p x) i = F.diag j x i * F.vec j p i := by
  rw [vec_succ, F.diag_mix, F.vec_mix]

end Vec

/-! ## Evaluation -/

section Eval

variable [Fintype ι] (F : BlockProduct blk ι)

@[blueprint "aux:bp-eval-eq-sum-prod"
  (statement := /-- $f(x)=\sum_iu_i\prod_{j<L}f_{ij}(x|_{X_j})$: the two forms of the
    definition of a block-product representation agree. -/)]
theorem eval_eq_sum_prod (x : X → Bool) :
    F.eval x = ∑ i, F.coeff i * ∏ k : Fin L, F.tab i k (restr blk k x) := by
  unfold eval
  exact sum_congr rfl fun i _ => by rw [F.vec_last]

@[blueprint "aux:bp-eval-eq-dot"
  (statement := /-- $f(x)=u^Tv_L(x)$ as a dot product. -/)]
theorem eval_eq_dotProduct (x : X → Bool) : F.eval x = F.coeff ⬝ᵥ F.vec L x := rfl

@[blueprint "aux:bp-eval-eq-covec-vec"
  (statement := /-- For every $j$: $f(x)=w_j(x)\,v_j(x)=\sum_iw_j(x)_i\,v_j(x)_i$, where
    $w_j(x)=u^TD_{L-1}(x)\cdots D_j(x)$. -/)]
theorem eval_eq_covec_vec (j : ℕ) (x : X → Bool) :
    F.eval x = ∑ i, F.covec j x i * F.vec j x i := by
  rw [F.eval_eq_sum_prod]
  refine sum_congr rfl fun i _ => ?_
  rw [covec, F.vec_eq_prod, mul_assoc]
  congr 1
  rw [mul_comm, ← prod_filter_mul_prod_filter_not univ (fun k : Fin L => (k : ℕ) < j)]
  congr 1
  refine prod_congr ?_ fun _ _ => rfl
  ext k
  simp

@[blueprint "aux:bp-eval-mix"
  (statement := /-- $f(p_{<j},x_{\ge j})=w_j(x)\,v_j(p)$. -/)]
theorem eval_mix (j : ℕ) (p x : X → Bool) :
    F.eval (mix blk j p x) = ∑ i, F.covec j x i * F.vec j p i := by
  rw [F.eval_eq_covec_vec j, F.covec_mix, F.vec_mix]

end Eval

/-! ## Restriction (`lem:tablerestrict`, semantic part) -/

section Restrict

variable (F : BlockProduct blk ι) (ρ : X → Option Bool)

@[blueprint "aux:bp-diag-restrict"
  (statement := /-- Restricted matrix entries: $D^\rho_j(x)=D_j(x[\rho])$. -/)]
theorem diag_restrict (j : ℕ) (x : X → Bool) :
    (F.restrict ρ).diag j x = F.diag j (override ρ x) := rfl

@[blueprint "aux:bp-vec-restrict"
  (statement := /-- Restricted vectors: $v^\rho_j(x)=v_j(x[\rho])$. -/)]
theorem vec_restrict (j : ℕ) (x : X → Bool) :
    (F.restrict ρ).vec j x = F.vec j (override ρ x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    rw [vec_succ, vec_succ, ih, diag_restrict]

@[blueprint "aux:bp-covec-restrict"
  (statement := /-- Restricted row vectors: $w^\rho_j(x)=w_j(x[\rho])$. -/)]
theorem covec_restrict (j : ℕ) (x : X → Bool) :
    (F.restrict ρ).covec j x = F.covec j (override ρ x) := rfl

@[blueprint "lem:tablerestrict-sem"
  (statement := /-- \textbf{Restrictions of explicit tables, semantic part} (Lemma
    \texttt{lem:tablerestrict}). Let $f$ have an explicit integer block-product representation
    and let $\rho$ be any partial Boolean assignment of its variables. The representation
    $f^\rho$ obtained by re-tabulating every local factor (same layout, same coefficients)
    represents the substitution $f[\rho]$:
    $$f^\rho(x)=f(x[\rho])\qquad\text{for every assignment }x .$$
    The same holds for the restricted vectors and matrix entries, $v^\rho_j(x)=v_j(x[\rho])$,
    $D^\rho_j(x)=D_j(x[\rho])$; every entry of a restricted table is an entry of the original
    table, and $f^\rho$ does not depend on the variables fixed by $\rho$. -/)]
theorem eval_restrict [Fintype ι] (x : X → Bool) :
    (F.restrict ρ).eval x = F.eval (override ρ x) := by
  unfold eval
  rw [vec_restrict]
  rfl

@[blueprint "aux:bp-restrict-tab"
  (statement := /-- Every entry of a restricted table is an entry of the original table:
    $f^\rho_{ij}(a)=f_{ij}(a[\rho])$. -/)]
theorem restrict_tab (i : ι) (j : Fin L) (a : {v : X // blk v = j} → Bool) :
    (F.restrict ρ).tab i j a = F.tab i j fun v => (ρ v.1).getD (a v) := rfl

@[blueprint "aux:bp-restrict-coeff"
  (statement := /-- A restriction has the coefficients of the original representation. -/)]
theorem restrict_coeff : (F.restrict ρ).coeff = F.coeff := rfl

@[blueprint "aux:bp-restrict-none"
  (statement := /-- The restriction by the empty partial assignment is the representation
    itself. -/)]
theorem restrict_none : F.restrict (fun _ => none) = F := rfl

@[blueprint "aux:bp-eval-restrict-congr"
  (statement := /-- $f^\rho$ does not depend on the variables fixed by $\rho$: if $x$ and $y$
    agree on the variables that $\rho$ leaves free then $f^\rho(x)=f^\rho(y)$. -/)]
theorem eval_restrict_congr [Fintype ι] {x y : X → Bool} (h : ∀ v, ρ v = none → x v = y v) :
    (F.restrict ρ).eval x = (F.restrict ρ).eval y := by
  rw [eval_restrict, eval_restrict]
  congr 1
  funext v
  cases hv : ρ v with
  | none => simp [override, hv, h v hv]
  | some b => simp [override, hv]

@[blueprint "aux:bp-eval-restrict-prefix"
  (statement := /-- For any layout $\mathrm{blk}'$ of the same variables (not necessarily the
    layout of the representation), the restriction of $f$ by the prefix $p_{<j}$ of
    $\mathrm{blk}'$ represents $x\mapsto f(p_{<j},x_{\ge j})$. -/)]
theorem eval_restrict_prefixAssign [Fintype ι] {L' : ℕ} (blk' : X → Fin L') (j : ℕ)
    (p x : X → Bool) :
    (F.restrict (prefixAssign blk' j p)).eval x = F.eval (mix blk' j p x) := by
  rw [eval_restrict, override_prefixAssign]

end Restrict

/-! ## Operations in a common layout -/

section Operations

variable (F : BlockProduct blk ι) (G : BlockProduct blk κ)

@[blueprint "aux:bp-vec-smul"
  (statement := /-- A scalar multiple has the reachable vectors of the original
    representation. -/)]
theorem vec_smul (c : ℤ) (j : ℕ) (x : X → Bool) : (smul c F).vec j x = F.vec j x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    rw [vec_succ, vec_succ, ih]
    rfl

@[blueprint "aux:bp-eval-smul"
  (statement := /-- $(c\cdot f)(x)=c\,f(x)$. -/)]
theorem eval_smul [Fintype ι] (c : ℤ) (x : X → Bool) : (smul c F).eval x = c * F.eval x := by
  unfold eval
  rw [vec_smul, mul_sum]
  exact sum_congr rfl fun i _ => by simp [smul, mul_assoc]

@[blueprint "aux:bp-eval-neg"
  (statement := /-- $(-f)(x)=-f(x)$. -/)]
theorem eval_neg [Fintype ι] (x : X → Bool) : F.neg.eval x = -F.eval x := by
  rw [neg, eval_smul]
  ring

@[blueprint "aux:bp-vec-add-inl"
  (statement := /-- The reachable vectors of a sum are the concatenations of the reachable
    vectors of the summands: first part. -/)]
theorem vec_add_inl (j : ℕ) (x : X → Bool) (i : ι) :
    (F.add G).vec j x (Sum.inl i) = F.vec j x i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [vec_succ, vec_succ, ih]
    rfl

@[blueprint "aux:bp-vec-add-inr"
  (statement := /-- The reachable vectors of a sum are the concatenations of the reachable
    vectors of the summands: second part. -/)]
theorem vec_add_inr (j : ℕ) (x : X → Bool) (i : κ) :
    (F.add G).vec j x (Sum.inr i) = G.vec j x i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [vec_succ, vec_succ, ih]
    rfl

@[blueprint "aux:bp-eval-add"
  (statement := /-- $(f+g)(x)=f(x)+g(x)$ for representations in the same layout. -/)]
theorem eval_add [Fintype ι] [Fintype κ] (x : X → Bool) :
    (F.add G).eval x = F.eval x + G.eval x := by
  unfold eval
  rw [Fintype.sum_sum_type]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [vec_add_inl]; rfl
  · exact sum_congr rfl fun i _ => by rw [vec_add_inr]; rfl

@[blueprint "aux:bp-eval-sub"
  (statement := /-- $(f-g)(x)=f(x)-g(x)$ for representations in the same layout. -/)]
theorem eval_sub [Fintype ι] [Fintype κ] (x : X → Bool) :
    (F.sub G).eval x = F.eval x - G.eval x := by
  rw [sub, eval_add, eval_neg]
  ring

@[blueprint "aux:bp-vec-mul"
  (statement := /-- The reachable vectors of a product are the Kronecker products of the
    reachable vectors of the factors. -/)]
theorem vec_mul (j : ℕ) (x : X → Bool) (p : ι × κ) :
    (F.mul G).vec j x p = F.vec j x p.1 * G.vec j x p.2 := by
  induction j with
  | zero => simp [vec_zero]
  | succ j ih =>
    rw [vec_succ, vec_succ, vec_succ, ih]
    have : (F.mul G).diag j x p = F.diag j x p.1 * G.diag j x p.2 := by
      by_cases hj : j < L
      · rw [diag_of_lt _ hj, diag_of_lt _ hj, diag_of_lt _ hj]
        rfl
      · rw [diag_of_ge _ (Nat.not_lt.mp hj), diag_of_ge _ (Nat.not_lt.mp hj),
          diag_of_ge _ (Nat.not_lt.mp hj), one_mul]
    rw [this]
    ring

@[blueprint "aux:bp-eval-mul"
  (statement := /-- $(f\cdot g)(x)=f(x)\,g(x)$ for representations in the same layout. -/)]
theorem eval_mul [Fintype ι] [Fintype κ] (x : X → Bool) :
    (F.mul G).eval x = F.eval x * G.eval x := by
  unfold eval
  rw [sum_mul_sum, ← sum_product']
  refine sum_congr rfl fun p _ => ?_
  rw [vec_mul]
  simp only [mul]
  ring

@[blueprint "aux:bp-vec-sigma"
  (statement := /-- The reachable vectors of a finite sum of representations are the
    concatenations of the reachable vectors of the summands. -/)]
theorem vec_sigma {κ : Type*} {ι : κ → Type*} (F : (k : κ) → BlockProduct blk (ι k)) (j : ℕ)
    (x : X → Bool) (p : Σ k, ι k) : (sigma F).vec j x p = (F p.1).vec j x p.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [vec_succ, vec_succ, ih]
    rfl

@[blueprint "aux:bp-eval-sigma"
  (statement := /-- $\bigl(\sum_kf_k\bigr)(x)=\sum_kf_k(x)$ for a finite family of
    representations in the same layout. -/)]
theorem eval_sigma {κ : Type*} {ι : κ → Type*} [Fintype κ] [∀ k, Fintype (ι k)]
    (F : (k : κ) → BlockProduct blk (ι k)) (x : X → Bool) :
    (sigma F).eval x = ∑ k, (F k).eval x := by
  unfold eval
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [vec_sigma]
  rfl

@[blueprint "aux:bp-eval-const"
  (statement := /-- The constant representation evaluates to its constant. -/)]
theorem eval_const (c : ℤ) (x : X → Bool) : (const blk c).eval x = c := by
  have h : ∀ j : ℕ, (const blk c).vec j x () = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [vec_succ, ih, mul_one]
      by_cases hj : j < L
      · rw [diag_of_lt _ hj]
        rfl
      · rw [diag_of_ge _ (Nat.not_lt.mp hj)]
  have hL := h L
  unfold eval
  rw [Fintype.sum_unique]
  change c * (const blk c).vec L x () = c
  rw [hL, mul_one]

@[blueprint "aux:bp-eval-of-fun"
  (statement := /-- If every $\varphi_{ij}$ only depends on the variables of the block $j$,
    the representation tabulated from the functions $\varphi_{ij}$ represents
    $\sum_iu_i\prod_{j<L}\varphi_{ij}(x)$. (This is how the block-local factors of the
    counting identity are packaged.) -/)]
theorem eval_ofFun [Fintype ι] (u : ι → ℤ) (φ : ι → Fin L → (X → Bool) → ℤ)
    (hφ : ∀ i j (x y : X → Bool), (∀ v, blk v = j → x v = y v) → φ i j x = φ i j y)
    (x : X → Bool) :
    (ofFun blk u φ).eval x = ∑ i, u i * ∏ j : Fin L, φ i j x := by
  rw [eval_eq_sum_prod]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine prod_congr rfl fun j _ => ?_
  refine hφ i j _ _ fun v hv => ?_
  simp [extend, restr, hv]

@[blueprint "aux:bp-override-fix"
  (statement := /-- $x[S\mapsto a]$ is $a$ on $S$ and $x$ outside $S$. -/)]
theorem override_fix [DecidableEq X] (S : Finset X) (a : S → Bool) (x : X → Bool) (v : X) :
    override (fix S a) x v = if h : v ∈ S then a ⟨v, h⟩ else x v := by
  by_cases h : v ∈ S <;> simp [override, fix, h]

@[blueprint "aux:bp-eval-sum-restrict"
  (statement := /-- The sum of the restrictions represents the sum over the assignments of
    $S$: $\bigl(\sum_af^{S\mapsto a}\bigr)(x)=\sum_{a\in\{0,1\}^S}f(x[S\mapsto a])$. It does
    not depend on the variables of $S$. -/)]
theorem eval_sumRestrict [DecidableEq X] [Fintype ι] (S : Finset X) (x : X → Bool) :
    (F.sumRestrict S).eval x = ∑ a : S → Bool, F.eval (override (fix S a) x) := by
  rw [sumRestrict, eval_sigma]
  exact sum_congr rfl fun a _ => F.eval_restrict _ x

end Operations

/-! ## Bounds -/

section Bounds

variable (F : BlockProduct blk ι) (G : BlockProduct blk κ)

@[blueprint "aux:bp-abs-vec-le"
  (statement := /-- If $|f_{ij}(a)|\le T$ for all table entries, the entries of the reachable
    vectors satisfy $|v_j(x)_i|\le T^{\min(j,L)}$. -/)]
theorem abs_vec_le {T : ℤ} (hT : F.TabBound T) (j : ℕ) (x : X → Bool) (i : ι) :
    |F.vec j x i| ≤ T ^ min j L := by
  induction j with
  | zero => simp [vec_zero]
  | succ j ih =>
    rw [vec_succ, abs_mul]
    by_cases hj : j < L
    · have h1 : |F.diag j x i| ≤ T := by
        rw [F.diag_of_lt hj]
        exact hT _ _ _
      have hmin : min (j + 1) L = min j L + 1 := by omega
      rw [hmin, pow_succ, mul_comm]
      exact mul_le_mul ih h1 (abs_nonneg _) (le_trans (abs_nonneg _) ih)
    · have hmin : min (j + 1) L = min j L := by omega
      rw [hmin, F.diag_of_ge (Nat.not_lt.mp hj), abs_one, one_mul]
      exact ih

@[blueprint "aux:bp-abs-eval-le"
  (statement := /-- If $|u_i|\le U$ and $|f_{ij}(a)|\le T$ then
    $|f(x)|\le s\cdot U\cdot T^L$, where $s$ is the number of terms. -/)]
theorem abs_eval_le [Fintype ι] {U T : ℤ} (hU : F.CoeffBound U) (hT : F.TabBound T)
    (x : X → Bool) : |F.eval x| ≤ Fintype.card ι * (U * T ^ L) := by
  unfold eval
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have h : ∀ i ∈ (univ : Finset ι), |F.coeff i * F.vec L x i| ≤ U * T ^ L := by
    intro i _
    rw [abs_mul]
    have hv := F.abs_vec_le hT L x i
    rw [min_self] at hv
    exact mul_le_mul (hU i) hv (abs_nonneg _) (le_trans (abs_nonneg _) (hU i))
  have := sum_le_card_nsmul _ _ _ h
  simpa using this

@[blueprint "aux:bp-bound-restrict"
  (statement := /-- A restriction satisfies the entry bounds of the original
    representation. -/)]
theorem TabBound.restrict {F : BlockProduct blk ι} {T : ℤ} (hT : F.TabBound T)
    (ρ : X → Option Bool) : (F.restrict ρ).TabBound T :=
  fun _ _ _ => hT _ _ _

@[blueprint "aux:bp-coeff-bound-restrict"
  (statement := /-- A restriction satisfies the coefficient bounds of the original
    representation. -/)]
theorem CoeffBound.restrict {F : BlockProduct blk ι} {U : ℤ} (hU : F.CoeffBound U)
    (ρ : X → Option Bool) : (F.restrict ρ).CoeffBound U :=
  fun i => hU i

@[blueprint "aux:bp-bound-smul"
  (statement := /-- A scalar multiple has the tables of the original representation. -/)]
theorem TabBound.smul {F : BlockProduct blk ι} {T : ℤ} (hT : F.TabBound T) (c : ℤ) :
    (BlockProduct.smul c F).TabBound T :=
  fun _ _ _ => hT _ _ _

@[blueprint "aux:bp-coeff-bound-smul"
  (statement := /-- The coefficients of $c\cdot f$ are bounded by $|c|\,U$. -/)]
theorem CoeffBound.smul {F : BlockProduct blk ι} {U : ℤ} (hU : F.CoeffBound U) (c : ℤ) :
    (BlockProduct.smul c F).CoeffBound (|c| * U) := by
  intro i
  change |c * F.coeff i| ≤ |c| * U
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hU i) (abs_nonneg _)

@[blueprint "aux:bp-bound-add"
  (statement := /-- The table entries of $f+g$ are bounded by $\max(T,T')$. -/)]
theorem TabBound.add {F : BlockProduct blk ι} {G : BlockProduct blk κ} {T T' : ℤ}
    (hF : F.TabBound T) (hG : G.TabBound T') : (F.add G).TabBound (max T T') := by
  rintro (i | i) j a
  · exact le_trans (hF i j a) (le_max_left _ _)
  · exact le_trans (hG i j a) (le_max_right _ _)

@[blueprint "aux:bp-coeff-bound-add"
  (statement := /-- The coefficients of $f+g$ are bounded by $\max(U,U')$. -/)]
theorem CoeffBound.add {F : BlockProduct blk ι} {G : BlockProduct blk κ} {U U' : ℤ}
    (hF : F.CoeffBound U) (hG : G.CoeffBound U') : (F.add G).CoeffBound (max U U') := by
  rintro (i | i)
  · exact le_trans (hF i) (le_max_left _ _)
  · exact le_trans (hG i) (le_max_right _ _)

@[blueprint "aux:bp-bound-mul"
  (statement := /-- The table entries of $f\cdot g$ are bounded by $T\,T'$. -/)]
theorem TabBound.mul {F : BlockProduct blk ι} {G : BlockProduct blk κ} {T T' : ℤ}
    (hF : F.TabBound T) (hG : G.TabBound T') : (F.mul G).TabBound (T * T') := by
  intro p j a
  change |F.tab p.1 j a * G.tab p.2 j a| ≤ T * T'
  rw [abs_mul]
  exact mul_le_mul (hF _ _ _) (hG _ _ _) (abs_nonneg _) (le_trans (abs_nonneg _) (hF p.1 j a))

@[blueprint "aux:bp-coeff-bound-mul"
  (statement := /-- The coefficients of $f\cdot g$ are bounded by $U\,U'$. -/)]
theorem CoeffBound.mul {F : BlockProduct blk ι} {G : BlockProduct blk κ} {U U' : ℤ}
    (hF : F.CoeffBound U) (hG : G.CoeffBound U') : (F.mul G).CoeffBound (U * U') := by
  intro p
  change |F.coeff p.1 * G.coeff p.2| ≤ U * U'
  rw [abs_mul]
  exact mul_le_mul (hF _) (hG _) (abs_nonneg _) (le_trans (abs_nonneg _) (hF p.1))

@[blueprint "aux:bp-bound-sigma"
  (statement := /-- A finite sum of representations whose table entries are bounded by $T$
    has table entries bounded by $T$. -/)]
theorem TabBound.sigma {κ : Type*} {ι : κ → Type*} {F : (k : κ) → BlockProduct blk (ι k)}
    {T : ℤ} (hF : ∀ k, (F k).TabBound T) : (BlockProduct.sigma F).TabBound T :=
  fun p j a => hF p.1 p.2 j a

@[blueprint "aux:bp-coeff-bound-sigma"
  (statement := /-- A finite sum of representations whose coefficients are bounded by $U$
    has coefficients bounded by $U$. -/)]
theorem CoeffBound.sigma {κ : Type*} {ι : κ → Type*} {F : (k : κ) → BlockProduct blk (ι k)}
    {U : ℤ} (hF : ∀ k, (F k).CoeffBound U) : (BlockProduct.sigma F).CoeffBound U :=
  fun p => hF p.1 p.2

end Bounds

/-! ## Width and size -/

section Width

variable [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ] (F : BlockProduct blk ι)
  (G : BlockProduct blk κ)

@[blueprint "aux:bp-width-le-iff"
  (statement := /-- The width is at most $B$ iff all coefficients and all table entries
    satisfy $|c|<2^B$. -/)]
theorem width_le_iff (B : ℕ) :
    F.width ≤ B ↔ (∀ i, (F.coeff i).natAbs < 2 ^ B) ∧ ∀ i j a, (F.tab i j a).natAbs < 2 ^ B := by
  simp only [width, max_le_iff, Finset.sup_le_iff, mem_univ, true_implies, Nat.size_le]

@[blueprint "aux:bp-coeff-lt-width"
  (statement := /-- Every coefficient satisfies $|u_i|<2^{B}$, $B$ the width. -/)]
theorem natAbs_coeff_lt (i : ι) : (F.coeff i).natAbs < 2 ^ F.width :=
  ((F.width_le_iff F.width).mp le_rfl).1 i

@[blueprint "aux:bp-tab-lt-width"
  (statement := /-- Every table entry satisfies $|f_{ij}(a)|<2^{B}$, $B$ the width. -/)]
theorem natAbs_tab_lt (i : ι) (j : Fin L) (a : {v : X // blk v = j} → Bool) :
    (F.tab i j a).natAbs < 2 ^ F.width :=
  ((F.width_le_iff F.width).mp le_rfl).2 i j a

@[blueprint "aux:bp-tab-bound-width"
  (statement := /-- The table entries are bounded by $2^B-1$, $B$ the width. -/)]
theorem tabBound_width : F.TabBound (2 ^ F.width - 1) := by
  intro i j a
  have h := F.natAbs_tab_lt i j a
  have h' : ((F.tab i j a).natAbs : ℤ) < 2 ^ F.width := by exact_mod_cast h
  rw [Int.abs_eq_natAbs]
  omega

@[blueprint "aux:bp-coeff-bound-width"
  (statement := /-- The coefficients are bounded by $2^B-1$, $B$ the width. -/)]
theorem coeffBound_width : F.CoeffBound (2 ^ F.width - 1) := by
  intro i
  have h := F.natAbs_coeff_lt i
  have h' : ((F.coeff i).natAbs : ℤ) < 2 ^ F.width := by exact_mod_cast h
  rw [Int.abs_eq_natAbs]
  omega

@[blueprint "aux:bp-width-restrict"
  (statement := /-- A restriction does not increase the width. -/)]
theorem width_restrict_le (ρ : X → Option Bool) : (F.restrict ρ).width ≤ F.width := by
  rw [width_le_iff]
  exact ⟨fun i => F.natAbs_coeff_lt i, fun i j _ => F.natAbs_tab_lt i j _⟩

@[blueprint "aux:bp-size-restrict"
  (statement := /-- A restriction does not increase the explicit size:
    $\mathrm{size}(f^\rho)\le\mathrm{size}(f)$. -/)]
theorem size_restrict_le (ρ : X → Option Bool) : (F.restrict ρ).size ≤ F.size := by
  unfold size
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (F.width_restrict_le ρ))

@[blueprint "aux:bp-width-add"
  (statement := /-- The width of $f+g$ is the maximum of the widths. -/)]
theorem width_add_le : (F.add G).width ≤ max F.width G.width := by
  rw [width_le_iff]
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    · exact lt_of_lt_of_le (F.natAbs_coeff_lt i)
        (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    · exact lt_of_lt_of_le (G.natAbs_coeff_lt i)
        (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  · rintro (i | i) j a
    · exact lt_of_lt_of_le (F.natAbs_tab_lt i j a)
        (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    · exact lt_of_lt_of_le (G.natAbs_tab_lt i j a)
        (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

@[blueprint "aux:bp-width-mul"
  (statement := /-- The width of $f\cdot g$ is at most the sum of the widths. -/)]
theorem width_mul_le : (F.mul G).width ≤ F.width + G.width := by
  rw [width_le_iff]
  refine ⟨fun p => ?_, fun p j a => ?_⟩
  · change (F.coeff p.1 * G.coeff p.2).natAbs < 2 ^ (F.width + G.width)
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul'' (F.natAbs_coeff_lt _) (G.natAbs_coeff_lt _)
  · change (F.tab p.1 j a * G.tab p.2 j a).natAbs < 2 ^ (F.width + G.width)
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul'' (F.natAbs_tab_lt _ _ _) (G.natAbs_tab_lt _ _ _)

@[blueprint "aux:bp-width-smul"
  (statement := /-- The width of $c\cdot f$ is at most the width of $f$ plus the number of
    binary digits of $|c|$. -/)]
theorem width_smul_le (c : ℤ) : (smul c F).width ≤ F.width + c.natAbs.size := by
  rw [width_le_iff]
  refine ⟨fun i => ?_, fun i j a => ?_⟩
  · change (c * F.coeff i).natAbs < 2 ^ (F.width + c.natAbs.size)
    rw [Int.natAbs_mul, pow_add, mul_comm]
    exact Nat.mul_lt_mul'' (F.natAbs_coeff_lt _) (Nat.lt_size_self _)
  · exact lt_of_lt_of_le (F.natAbs_tab_lt i j a)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

end Width

end BlockProduct

end TC0SubExp
