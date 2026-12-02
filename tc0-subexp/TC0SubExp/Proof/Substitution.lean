import TC0SubExp.Proof.Soundness

/-!
# Substitution in PTK derivations (generic fact G1)

Theorem module on the definitions of `TC0SubExp.Defs.PTK`.

For a substitution `θ : V → Formula W` of formulas for variables:

* `Sequent.subst θ S` applies `θ` to every formula of the sequent `S`;
* `PTK.Rule.subst θ r` applies `θ` to a rule instance; its premises and its conclusion are the
  images of the premises and of the conclusion of `r` (`PTK.Rule.subst_premises`,
  `PTK.Rule.subst_conclusion`), so the image of a derivation is a derivation
  (`PTK.IsDerivation.subst`);
* if every `θ v` has size at most `M` (with `1 ≤ M`) and depth at most `e`, then substitution
  multiplies sizes by at most `M` and increases depths by at most `e`, for formulas
  (`Formula.size_subst_le`, `Formula.depth_subst_le`), sequents and derivations;
* the main theorem `PTK.Derives.subst`:
  `Derives hyps d s S → Derives (Sequent.subst θ '' hyps) (d + e) (s * M) (S.subst θ)`;
* `PTK.Derives.rename`: renaming (or identifying) variables changes neither the size nor the
  depth bound.

The main statements are proved from small auxiliary lemmas; a `-- HINT:` comment above a lemma
is the hint under which its proof was found by the fill pipeline.
-/

namespace TC0SubExp

universe u v

open Formula

/-! ### Size and depth of a substituted formula -/

namespace Formula

variable {V : Type u} {W : Type v}

-- HINT: induction on `As` (`induction As with | nil => simp | cons A As ih => ...`). In the `cons`
-- case `simp only [List.map_cons, sizeList_cons, Nat.add_mul]`, then use `h A (by simp)` for the
-- head and `ih fun B hB => h B (List.mem_cons_of_mem _ hB)` for the tail, and close with `omega`.
@[blueprint "aux:ptk-subst-sizelist"
  (statement := /-- Let $\theta$ be a substitution, $M\in\mathbb N$ and $A_1,\dots,A_m$ formulas
    with $|A_i\theta|\le|A_i|\cdot M$ for all $i$. Then
    $\sum_i|A_i\theta|\le\bigl(\sum_i|A_i|\bigr)\cdot M$. -/)]
theorem sizeList_map_subst_le {θ : V → Formula W} {M : ℕ} {As : List (Formula V)}
    (h : ∀ A ∈ As, (A.subst θ).size ≤ A.size * M) :
    sizeList (As.map (Formula.subst θ)) ≤ sizeList As * M := by
  induction As with
  | nil => simp
  | cons A As ih =>
    simp only [List.map_cons, sizeList_cons, Nat.add_mul]
    have hA : (A.subst θ).size ≤ A.size * M := h A (by simp)
    have hAs : sizeList (As.map (Formula.subst θ)) ≤ sizeList As * M :=
      ih fun B hB => h B (List.mem_cons_of_mem _ hB)
    omega

@[blueprint "aux:ptk-subst-formula-size"
  (statement := /-- If $|\theta(v)|\le M$ for every variable $v$ and $M\ge1$, then
    $|A\theta|\le|A|\cdot M$ for every formula $A$. -/)]
theorem size_subst_le {θ : V → Formula W} {M : ℕ} (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M)
    (A : Formula V) : (A.subst θ).size ≤ A.size * M := by
  /-- Induction on the formula. A variable becomes $\theta(v)$, of size at most $M$; a connective
  contributes one symbol before and after the substitution, and $1\le M$. -/
  induction A with
  | var v => simpa using hM v
  | neg A ih =>
    rw [subst_neg, size_neg, size_neg, Nat.add_mul, Nat.one_mul]
    omega
  | thr j As ih =>
    have := sizeList_map_subst_le ih
    rw [subst_thr, size_thr, size_thr, Nat.add_mul, Nat.one_mul]
    omega

@[blueprint "aux:ptk-subst-sizelist-le"
  (statement := /-- If $|\theta(v)|\le M$ for every variable $v$ and $M\ge1$, then the size of the
    list $A_1\theta,\dots,A_m\theta$ is at most $M$ times the size of the list
    $A_1,\dots,A_m$. -/)]
theorem sizeList_subst_le {θ : V → Formula W} {M : ℕ} (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M)
    (As : List (Formula V)) : sizeList (As.map (Formula.subst θ)) ≤ sizeList As * M :=
  sizeList_map_subst_le fun A _ => size_subst_le hM h1 A

-- HINT: `rw [depthList_le_iff]`; `intro B hB`; `obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB`; then
-- `exact (h A hA).trans (Nat.add_le_add_right (depth_le_depthList hA) e)`.
@[blueprint "aux:ptk-subst-depthlist"
  (statement := /-- Let $\theta$ be a substitution, $e\in\mathbb N$ and $A_1,\dots,A_m$ formulas
    with $\mathrm{dp}(A_i\theta)\le\mathrm{dp}(A_i)+e$ for all $i$. Then
    $\max_i\mathrm{dp}(A_i\theta)\le\max_i\mathrm{dp}(A_i)+e$. -/)]
theorem depthList_map_subst_le {θ : V → Formula W} {e : ℕ} {As : List (Formula V)}
    (h : ∀ A ∈ As, (A.subst θ).depth ≤ A.depth + e) :
    depthList (As.map (Formula.subst θ)) ≤ depthList As + e := by
  rw [depthList_le_iff]
  intro B hB
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
  exact (h A hA).trans (Nat.add_le_add_right (depth_le_depthList hA) e)

@[blueprint "aux:ptk-subst-formula-depth"
  (statement := /-- If $\mathrm{dp}(\theta(v))\le e$ for every variable $v$, then
    $\mathrm{dp}(A\theta)\le\mathrm{dp}(A)+e$ for every formula $A$. -/)]
theorem depth_subst_le {θ : V → Formula W} {e : ℕ} (he : ∀ v, (θ v).depth ≤ e)
    (A : Formula V) : (A.subst θ).depth ≤ A.depth + e := by
  /-- Induction on the formula: a variable of depth $0$ becomes $\theta(v)$ of depth at most $e$,
  and every connective adds one to the depth before and after the substitution. -/
  induction A with
  | var v => simpa using he v
  | neg A ih =>
    rw [subst_neg, depth_neg, depth_neg]
    omega
  | thr j As ih =>
    have := depthList_map_subst_le ih
    rw [subst_thr, depth_thr, depth_thr]
    omega

@[blueprint "aux:ptk-subst-depthlist-le"
  (statement := /-- If $\mathrm{dp}(\theta(v))\le e$ for every variable $v$, then the depth of the
    list $A_1\theta,\dots,A_m\theta$ is at most the depth of the list $A_1,\dots,A_m$ plus
    $e$. -/)]
theorem depthList_subst_le {θ : V → Formula W} {e : ℕ} (he : ∀ v, (θ v).depth ≤ e)
    (As : List (Formula V)) : depthList (As.map (Formula.subst θ)) ≤ depthList As + e :=
  depthList_map_subst_le fun A _ => depth_subst_le he A

-- HINT: `induction A with | var v => simp | neg A ih => simp [ih] | thr j As ih => ...`. In the
-- `thr` case `rw [subst_thr, size_thr, size_thr, sizeList_eq_sum, sizeList_eq_sum, List.map_map]`,
-- then `exact congrArg (· + 1) (congrArg List.sum (List.map_congr_left fun B hB => ih B hB))`.
@[blueprint "aux:ptk-rename-formula-size"
  (statement := /-- Renaming variables by a map $f\colon V\to W$ (the substitution
    $\theta_f(v)=f(v)$) does not change the size of a formula: $|A\theta_f|=|A|$. -/)]
theorem size_subst_var (f : V → W) (A : Formula V) :
    (A.subst fun v => var (f v)).size = A.size := by
  induction A with
  | var v => simp
  | neg A ih => simp [ih]
  | thr j As ih =>
    rw [subst_thr, size_thr, size_thr, sizeList_eq_sum, sizeList_eq_sum, List.map_map]
    exact congrArg (· + 1) (congrArg List.sum (List.map_congr_left fun B hB => ih B hB))

-- HINT: `induction A with | var v => simp | neg A ih => simp [ih] | thr j As ih => ...`. In the
-- `thr` case first prove `depthList (As.map (Formula.subst fun v => var (f v))) = depthList As`
-- by `induction As` (in the `cons B Bs` case `simp only [List.map_cons, depthList_cons]`, then
-- rewrite with `ih B (by simp)` and with the inner induction hypothesis applied to
-- `fun C hC => ih C (List.mem_cons_of_mem _ hC)`), then `simp` with this equation.
@[blueprint "aux:ptk-rename-formula-depth"
  (statement := /-- Renaming variables by a map $f\colon V\to W$ does not change the depth of a
    formula: $\mathrm{dp}(A\theta_f)=\mathrm{dp}(A)$. -/)]
theorem depth_subst_var (f : V → W) (A : Formula V) :
    (A.subst fun v => var (f v)).depth = A.depth := by
  induction A with
  | var v => simp
  | neg A ih => simp [ih]
  | thr j As ih =>
    have h : depthList (As.map (Formula.subst fun v => var (f v))) = depthList As := by
      induction As with
      | nil => simp
      | cons B Bs ihB =>
        simp only [List.map_cons, depthList_cons]
        rw [ih B (by simp), ihB fun C hC => ih C (List.mem_cons_of_mem _ hC)]
    simp [h]

end Formula

/-! ### Substitution in sequents -/

namespace Sequent

variable {V : Type u} {W : Type v}

/-- Substitution in a sequent: `θ` is applied to every formula of the antecedent and of the
succedent. -/
@[blueprint "def:ptk-sequent-subst"
  (statement := /-- For a substitution $\theta\colon V\to\mathrm{Formula}(W)$ and a sequent
    $S=(\Gamma\Rightarrow\Delta)$ over $V$, the sequent $S\theta$ is
    $\Gamma\theta\Rightarrow\Delta\theta$, where $\theta$ is applied to each formula of the two
    lists. -/)]
def subst (θ : V → Formula W) (S : Sequent V) : Sequent W :=
  S.ante.map (Formula.subst θ) ⟹ S.succ.map (Formula.subst θ)

@[simp, blueprint "aux:ptk-subst-sequent-mk"
  (statement := /-- $(\Gamma\Rightarrow\Delta)\theta=(\Gamma\theta\Rightarrow\Delta\theta)$. -/)]
theorem subst_mk (θ : V → Formula W) (Γ Δ : List (Formula V)) :
    (Γ ⟹ Δ).subst θ = (Γ.map (Formula.subst θ) ⟹ Δ.map (Formula.subst θ)) := rfl

-- HINT: `simp only [Sequent.eval, Sequent.subst, List.all_map, List.any_map]`; the two predicates
-- are then `Formula.eval σ ∘ Formula.subst θ`, which equals `Formula.eval fun v => (θ v).eval σ` by
-- `funext fun A => Formula.eval_subst σ θ A`. Or directly: `simp [Sequent.eval, Sequent.subst,`
-- `List.all_map, List.any_map, Function.comp_def, Formula.eval_subst]`.
@[blueprint "aux:ptk-subst-sequent-eval"
  (statement := /-- For a substitution $\theta$, an assignment $\sigma$ of $W$ and a sequent $S$
    over $V$: $S\theta$ is true under $\sigma$ iff $S$ is true under the assignment
    $\sigma_\theta(v):=\sigma(\theta(v))$. -/)]
theorem eval_subst (σ : W → Bool) (θ : V → Formula W) (S : Sequent V) :
    (S.subst θ).eval σ = S.eval fun v => Formula.eval σ (θ v) := by
  have h1 : (Formula.eval σ ∘ Formula.subst θ) = (Formula.eval fun v => Formula.eval σ (θ v)) := by
    funext A
    exact Formula.eval_subst σ θ A
  simp only [Sequent.eval, Sequent.subst, List.all_map, List.any_map, h1]

-- HINT: `have h₁ := Formula.sizeList_subst_le hM h1 S.ante`,
-- `have h₂ := Formula.sizeList_subst_le hM h1 S.succ`; then
-- `simp only [Sequent.size, Sequent.subst, Nat.add_mul, Nat.one_mul]` and `omega`.
@[blueprint "aux:ptk-subst-sequent-size"
  (statement := /-- If $|\theta(v)|\le M$ for every variable $v$ and $M\ge1$, then
    $|S\theta|\le|S|\cdot M$ for every sequent $S$ (the arrow is one symbol before and after the
    substitution, and $1\le M$). -/)]
theorem size_subst_le {θ : V → Formula W} {M : ℕ} (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M)
    (S : Sequent V) : (S.subst θ).size ≤ S.size * M := by
  have h₁ := Formula.sizeList_subst_le hM h1 S.ante
  have h₂ := Formula.sizeList_subst_le hM h1 S.succ
  simp only [Sequent.size, Sequent.subst] at h₁ h₂ ⊢
  nlinarith

-- HINT: `have h₁ := Formula.depthList_subst_le he S.ante`,
-- `have h₂ := Formula.depthList_subst_le he S.succ`; then
-- `simp only [Sequent.depth, Sequent.subst]` and `omega` (which knows `max`).
@[blueprint "aux:ptk-subst-sequent-depth"
  (statement := /-- If $\mathrm{dp}(\theta(v))\le e$ for every variable $v$, then
    $\mathrm{dp}(S\theta)\le\mathrm{dp}(S)+e$ for every sequent $S$. -/)]
theorem depth_subst_le {θ : V → Formula W} {e : ℕ} (he : ∀ v, (θ v).depth ≤ e)
    (S : Sequent V) : (S.subst θ).depth ≤ S.depth + e := by
  have h₁ := Formula.depthList_subst_le he S.ante
  have h₂ := Formula.depthList_subst_le he S.succ
  simp only [Sequent.depth, Sequent.subst]
  omega

end Sequent

namespace PTK

variable {V : Type u} {W : Type v} {hyps : Set (Sequent V)} {π : Derivation V} {S : Sequent V}

/-! ### Substitution in rule instances -/

/-- Substitution in a rule instance: `θ` is applied to every formula parameter of the rule. The
side conditions are preserved (`List.length_map`, `List.map_subset`). -/
@[blueprint "def:ptk-rule-subst"
  (statement := /-- For a substitution $\theta$ and an instance $r$ of a rule of PTK, the instance
    $r\theta$ of the same rule is obtained by applying $\theta$ to all formulas and lists of
    formulas that are the parameters of $r$; threshold indices are unchanged. The side
    conditions ($j>m$ for the constant-false axiom, list inclusion for the structural rule) are
    preserved, since substitution keeps the length of a list and the inclusion of lists. -/)]
def Rule.subst (θ : V → Formula W) : Rule V → Rule W
  | .ax A => .ax (A.subst θ)
  | .top As => .top (As.map (Formula.subst θ))
  | .bot j As h => .bot j (As.map (Formula.subst θ)) (by rwa [List.length_map])
  | .struct Γ Δ Γ' Δ' hΓ hΔ =>
    .struct (Γ.map (Formula.subst θ)) (Δ.map (Formula.subst θ)) (Γ'.map (Formula.subst θ))
      (Δ'.map (Formula.subst θ)) (List.map_subset _ hΓ) (List.map_subset _ hΔ)
  | .negL A Γ Δ => .negL (A.subst θ) (Γ.map (Formula.subst θ)) (Δ.map (Formula.subst θ))
  | .negR A Γ Δ => .negR (A.subst θ) (Γ.map (Formula.subst θ)) (Δ.map (Formula.subst θ))
  | .cut A Γ Δ => .cut (A.subst θ) (Γ.map (Formula.subst θ)) (Δ.map (Formula.subst θ))
  | .andL As Γ Δ =>
    .andL (As.map (Formula.subst θ)) (Γ.map (Formula.subst θ)) (Δ.map (Formula.subst θ))
  | .andR As Γ Δ =>
    .andR (As.map (Formula.subst θ)) (Γ.map (Formula.subst θ)) (Δ.map (Formula.subst θ))
  | .orL As Γ Δ =>
    .orL (As.map (Formula.subst θ)) (Γ.map (Formula.subst θ)) (Δ.map (Formula.subst θ))
  | .orR As Γ Δ =>
    .orR (As.map (Formula.subst θ)) (Γ.map (Formula.subst θ)) (Δ.map (Formula.subst θ))
  | .thrL j q p Γ Δ =>
    .thrL j (q.subst θ) (p.map (Formula.subst θ)) (Γ.map (Formula.subst θ))
      (Δ.map (Formula.subst θ))
  | .thrR j q p Γ Δ =>
    .thrR j (q.subst θ) (p.map (Formula.subst θ)) (Γ.map (Formula.subst θ))
      (Δ.map (Formula.subst θ))

/-! #### Premises, by groups of rules -/

-- HINT: `refine ⟨fun A => ?_, fun As => ?_, fun j As hj => ?_, fun Γ Δ Γ' Δ' hΓ hΔ => ?_⟩`, then
-- every goal is closed by `rfl` or by `simp [Rule.subst, Rule.premises, Sequent.subst]`.
@[blueprint "aux:ptk-subst-premises-init"
  (statement := /-- For the initial sequents ($A\Rightarrow A$, $\Rightarrow T_{m,0}$,
    $T_{m,j}\Rightarrow$ with $j>m$) and for the structural rule: the premises of $r\theta$ are
    the images under $\theta$ of the premises of $r$. -/)]
theorem Rule.subst_premises_init (θ : V → Formula W) :
    (∀ A : Formula V,
      ((Rule.ax A).subst θ).premises = (Rule.ax A).premises.map (Sequent.subst θ)) ∧
    (∀ As : List (Formula V),
      ((Rule.top As).subst θ).premises = (Rule.top As).premises.map (Sequent.subst θ)) ∧
    (∀ (j : ℕ) (As : List (Formula V)) (hj : As.length < j),
      ((Rule.bot j As hj).subst θ).premises =
        (Rule.bot j As hj).premises.map (Sequent.subst θ)) ∧
    (∀ (Γ Δ Γ' Δ' : List (Formula V)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ'),
      ((Rule.struct Γ Δ Γ' Δ' hΓ hΔ).subst θ).premises =
        (Rule.struct Γ Δ Γ' Δ' hΓ hΔ).premises.map (Sequent.subst θ)) := by
  refine ⟨fun A => ?_, fun As => ?_, fun j As hj => ?_, fun Γ Δ Γ' Δ' hΓ hΔ => ?_⟩
  · rfl
  · rfl
  · rfl
  · simp [Rule.subst, Rule.premises, Sequent.subst]

-- HINT: `refine ⟨?_, ?_, ?_⟩`, then every goal is closed by `rfl` or by
-- `simp [Rule.subst, Rule.premises, Sequent.subst]`.
@[blueprint "aux:ptk-subst-premises-neg"
  (statement := /-- For the two negation rules and for cut: the premises of $r\theta$ are the
    images under $\theta$ of the premises of $r$. -/)]
theorem Rule.subst_premises_neg (θ : V → Formula W) (A : Formula V) (Γ Δ : List (Formula V)) :
    ((Rule.negL A Γ Δ).subst θ).premises = (Rule.negL A Γ Δ).premises.map (Sequent.subst θ) ∧
    ((Rule.negR A Γ Δ).subst θ).premises = (Rule.negR A Γ Δ).premises.map (Sequent.subst θ) ∧
    ((Rule.cut A Γ Δ).subst θ).premises = (Rule.cut A Γ Δ).premises.map (Sequent.subst θ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Rule.subst, Rule.premises, Sequent.subst]

-- HINT: `refine ⟨?_, ?_, ?_, ?_⟩`, then every goal is closed by
-- `simp [Rule.subst, Rule.premises, Sequent.subst]` (for `andR` and `orL` the premises are
-- `As.map _`: add `List.map_map` and `Function.comp_def` to the simp set if needed).
@[blueprint "aux:ptk-subst-premises-bool"
  (statement := /-- For the four Boolean rules (conjunction and disjunction, left and right): the
    premises of $r\theta$ are the images under $\theta$ of the premises of $r$. -/)]
theorem Rule.subst_premises_bool (θ : V → Formula W) (As Γ Δ : List (Formula V)) :
    ((Rule.andL As Γ Δ).subst θ).premises = (Rule.andL As Γ Δ).premises.map (Sequent.subst θ) ∧
    ((Rule.andR As Γ Δ).subst θ).premises = (Rule.andR As Γ Δ).premises.map (Sequent.subst θ) ∧
    ((Rule.orL As Γ Δ).subst θ).premises = (Rule.orL As Γ Δ).premises.map (Sequent.subst θ) ∧
    ((Rule.orR As Γ Δ).subst θ).premises = (Rule.orR As Γ Δ).premises.map (Sequent.subst θ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Rule.subst, Rule.premises, Sequent.subst]
  · simp [Rule.subst, Rule.premises, Sequent.subst, List.map_map, Function.comp_def]
  · simp [Rule.subst, Rule.premises, Sequent.subst, List.map_map, Function.comp_def]
  · simp [Rule.subst, Rule.premises, Sequent.subst]

-- HINT: `refine ⟨?_, ?_⟩`, then both goals are closed by
-- `simp [Rule.subst, Rule.premises, Sequent.subst]` (`Formula.subst_thr` rewrites
-- `(thr j p).subst θ` to `thr j (p.map (Formula.subst θ))`).
@[blueprint "aux:ptk-subst-premises-thr"
  (statement := /-- For the two threshold rules: the premises of $r\theta$ are the images under
    $\theta$ of the premises of $r$. -/)]
theorem Rule.subst_premises_thr (θ : V → Formula W) (j : ℕ) (q : Formula V)
    (p Γ Δ : List (Formula V)) :
    ((Rule.thrL j q p Γ Δ).subst θ).premises =
      (Rule.thrL j q p Γ Δ).premises.map (Sequent.subst θ) ∧
    ((Rule.thrR j q p Γ Δ).subst θ).premises =
      (Rule.thrR j q p Γ Δ).premises.map (Sequent.subst θ) := by
  refine ⟨?_, ?_⟩ <;>
    simp [Rule.subst, Rule.premises, Sequent.subst, Formula.subst_thr]

@[blueprint "aux:ptk-subst-rule-premises"
  (statement := /-- For every instance $r$ of a rule of PTK and every substitution $\theta$, the
    premises of $r\theta$ are the sequents $P\theta$ for the premises $P$ of $r$, in the same
    order. -/)]
theorem Rule.subst_premises (θ : V → Formula W) (r : Rule V) :
    (r.subst θ).premises = r.premises.map (Sequent.subst θ) := by
  /-- Case analysis on the rule. -/
  cases r with
  | ax A => exact (Rule.subst_premises_init θ).1 A
  | top As => exact (Rule.subst_premises_init θ).2.1 As
  | bot j As hj => exact (Rule.subst_premises_init θ).2.2.1 j As hj
  | struct Γ Δ Γ' Δ' hΓ hΔ => exact (Rule.subst_premises_init θ).2.2.2 Γ Δ Γ' Δ' hΓ hΔ
  | negL A Γ Δ => exact (Rule.subst_premises_neg θ A Γ Δ).1
  | negR A Γ Δ => exact (Rule.subst_premises_neg θ A Γ Δ).2.1
  | cut A Γ Δ => exact (Rule.subst_premises_neg θ A Γ Δ).2.2
  | andL As Γ Δ => exact (Rule.subst_premises_bool θ As Γ Δ).1
  | andR As Γ Δ => exact (Rule.subst_premises_bool θ As Γ Δ).2.1
  | orL As Γ Δ => exact (Rule.subst_premises_bool θ As Γ Δ).2.2.1
  | orR As Γ Δ => exact (Rule.subst_premises_bool θ As Γ Δ).2.2.2
  | thrL j q p Γ Δ => exact (Rule.subst_premises_thr θ j q p Γ Δ).1
  | thrR j q p Γ Δ => exact (Rule.subst_premises_thr θ j q p Γ Δ).2

/-! #### Conclusions, by groups of rules -/

-- HINT: `refine ⟨fun A => ?_, fun As => ?_, fun j As hj => ?_, fun Γ Δ Γ' Δ' hΓ hΔ => ?_⟩`, then
-- every goal is closed by `rfl` or by `simp [Rule.subst, Rule.conclusion, Sequent.subst]`
-- (`Formula.subst_thr` is a simp lemma).
@[blueprint "aux:ptk-subst-conclusion-init"
  (statement := /-- For the initial sequents and for the structural rule: the conclusion of
    $r\theta$ is the image under $\theta$ of the conclusion of $r$. -/)]
theorem Rule.subst_conclusion_init (θ : V → Formula W) :
    (∀ A : Formula V,
      ((Rule.ax A).subst θ).conclusion = (Rule.ax A).conclusion.subst θ) ∧
    (∀ As : List (Formula V),
      ((Rule.top As).subst θ).conclusion = (Rule.top As).conclusion.subst θ) ∧
    (∀ (j : ℕ) (As : List (Formula V)) (hj : As.length < j),
      ((Rule.bot j As hj).subst θ).conclusion = (Rule.bot j As hj).conclusion.subst θ) ∧
    (∀ (Γ Δ Γ' Δ' : List (Formula V)) (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ'),
      ((Rule.struct Γ Δ Γ' Δ' hΓ hΔ).subst θ).conclusion =
        (Rule.struct Γ Δ Γ' Δ' hΓ hΔ).conclusion.subst θ) := by
  refine ⟨fun A => ?_, fun As => ?_, fun j As hj => ?_, fun Γ Δ Γ' Δ' hΓ hΔ => ?_⟩
  · rfl
  · simp [Rule.subst, Rule.conclusion, Sequent.subst]
  · simp [Rule.subst, Rule.conclusion, Sequent.subst]
  · rfl

-- HINT: `refine ⟨?_, ?_, ?_⟩`, then every goal is closed by `rfl` or by
-- `simp [Rule.subst, Rule.conclusion, Sequent.subst]` (`Formula.subst_neg` is a simp lemma).
@[blueprint "aux:ptk-subst-conclusion-neg"
  (statement := /-- For the two negation rules and for cut: the conclusion of $r\theta$ is the
    image under $\theta$ of the conclusion of $r$. -/)]
theorem Rule.subst_conclusion_neg (θ : V → Formula W) (A : Formula V) (Γ Δ : List (Formula V)) :
    ((Rule.negL A Γ Δ).subst θ).conclusion = (Rule.negL A Γ Δ).conclusion.subst θ ∧
    ((Rule.negR A Γ Δ).subst θ).conclusion = (Rule.negR A Γ Δ).conclusion.subst θ ∧
    ((Rule.cut A Γ Δ).subst θ).conclusion = (Rule.cut A Γ Δ).conclusion.subst θ := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Rule.subst, Rule.conclusion, Sequent.subst]
  · simp [Rule.subst, Rule.conclusion, Sequent.subst]
  · simp [Rule.subst, Rule.conclusion, Sequent.subst]

-- HINT: `refine ⟨?_, ?_, ?_, ?_⟩`, then every goal is closed by
-- `simp [Rule.subst, Rule.conclusion, Sequent.subst]`: `Formula.subst_thr` rewrites
-- `(thr m As).subst θ`, and `List.length_map` identifies the index `(As.map _).length` with
-- `As.length` for `andL` and `andR`.
@[blueprint "aux:ptk-subst-conclusion-bool"
  (statement := /-- For the four Boolean rules: the conclusion of $r\theta$ is the image under
    $\theta$ of the conclusion of $r$ (the index $m$ of a conjunction $T_{m,m}$ is the length of
    the argument list, which substitution does not change). -/)]
theorem Rule.subst_conclusion_bool (θ : V → Formula W) (As Γ Δ : List (Formula V)) :
    ((Rule.andL As Γ Δ).subst θ).conclusion = (Rule.andL As Γ Δ).conclusion.subst θ ∧
    ((Rule.andR As Γ Δ).subst θ).conclusion = (Rule.andR As Γ Δ).conclusion.subst θ ∧
    ((Rule.orL As Γ Δ).subst θ).conclusion = (Rule.orL As Γ Δ).conclusion.subst θ ∧
    ((Rule.orR As Γ Δ).subst θ).conclusion = (Rule.orR As Γ Δ).conclusion.subst θ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Rule.subst, Rule.conclusion, Sequent.subst, List.length_map]

-- HINT: `refine ⟨?_, ?_⟩`, then both goals are closed by
-- `simp [Rule.subst, Rule.conclusion, Sequent.subst]` (`Formula.subst_thr`, `List.map_cons`).
@[blueprint "aux:ptk-subst-conclusion-thr"
  (statement := /-- For the two threshold rules: the conclusion of $r\theta$ is the image under
    $\theta$ of the conclusion of $r$. -/)]
theorem Rule.subst_conclusion_thr (θ : V → Formula W) (j : ℕ) (q : Formula V)
    (p Γ Δ : List (Formula V)) :
    ((Rule.thrL j q p Γ Δ).subst θ).conclusion = (Rule.thrL j q p Γ Δ).conclusion.subst θ ∧
    ((Rule.thrR j q p Γ Δ).subst θ).conclusion = (Rule.thrR j q p Γ Δ).conclusion.subst θ := by
  refine ⟨?_, ?_⟩ <;>
    simp [Rule.subst, Rule.conclusion, Sequent.subst]

@[blueprint "aux:ptk-subst-rule-conclusion"
  (statement := /-- For every instance $r$ of a rule of PTK and every substitution $\theta$, the
    conclusion of $r\theta$ is $S\theta$, where $S$ is the conclusion of $r$. -/)]
theorem Rule.subst_conclusion (θ : V → Formula W) (r : Rule V) :
    (r.subst θ).conclusion = r.conclusion.subst θ := by
  /-- Case analysis on the rule. -/
  cases r with
  | ax A => exact (Rule.subst_conclusion_init θ).1 A
  | top As => exact (Rule.subst_conclusion_init θ).2.1 As
  | bot j As hj => exact (Rule.subst_conclusion_init θ).2.2.1 j As hj
  | struct Γ Δ Γ' Δ' hΓ hΔ => exact (Rule.subst_conclusion_init θ).2.2.2 Γ Δ Γ' Δ' hΓ hΔ
  | negL A Γ Δ => exact (Rule.subst_conclusion_neg θ A Γ Δ).1
  | negR A Γ Δ => exact (Rule.subst_conclusion_neg θ A Γ Δ).2.1
  | cut A Γ Δ => exact (Rule.subst_conclusion_neg θ A Γ Δ).2.2
  | andL As Γ Δ => exact (Rule.subst_conclusion_bool θ As Γ Δ).1
  | andR As Γ Δ => exact (Rule.subst_conclusion_bool θ As Γ Δ).2.1
  | orL As Γ Δ => exact (Rule.subst_conclusion_bool θ As Γ Δ).2.2.1
  | orR As Γ Δ => exact (Rule.subst_conclusion_bool θ As Γ Δ).2.2.2
  | thrL j q p Γ Δ => exact (Rule.subst_conclusion_thr θ j q p Γ Δ).1
  | thrR j q p Γ Δ => exact (Rule.subst_conclusion_thr θ j q p Γ Δ).2

/-! ### Substitution in derivations -/

@[blueprint "aux:ptk-subst-step"
  (statement := /-- If a sequent $S$ follows by one inference from a list $L$ of sequents, then
    $S\theta$ follows by one inference (an instance of the same rule) from the list
    $L\theta$. -/)]
theorem Step.subst (θ : V → Formula W) {prev : List (Sequent V)} (h : Step prev S) :
    Step (prev.map (Sequent.subst θ)) (S.subst θ) := by
  obtain ⟨r, rfl, hr⟩ := h
  refine ⟨r.subst θ, r.subst_conclusion θ, fun P hP => ?_⟩
  rw [r.subst_premises θ] at hP
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  exact List.mem_map_of_mem (hr Q hQ)

@[blueprint "aux:ptk-subst-derivation"
  (statement := /-- If $\pi=(S_0,\dots,S_{t-1})$ is a PTK derivation from $\mathcal H$, then
    $\pi\theta=(S_0\theta,\dots,S_{t-1}\theta)$ is a PTK derivation from
    $\mathcal H\theta=\{H\theta:H\in\mathcal H\}$. -/)]
theorem IsDerivation.subst (θ : V → Formula W) (h : IsDerivation hyps π) :
    IsDerivation (Sequent.subst θ '' hyps) (π.map (Sequent.subst θ)) := by
  /-- Induction on the number of lines: the image of a hypothesis is a hypothesis, and the image
  of a rule instance is an instance of the same rule. -/
  induction π using List.reverseRecOn with
  | nil => exact isDerivation_nil
  | append_singleton π T ih =>
    obtain ⟨hπ, hT⟩ := isDerivation_concat_iff.1 h
    rw [List.map_append, List.map_singleton]
    exact (ih hπ).concat (hT.imp (fun hT => Set.mem_image_of_mem _ hT) fun hT => hT.subst θ)

namespace Derivation

-- HINT: induction on `π` (`induction π with | nil => simp | cons S π ih => ...`). In the `cons`
-- case `simp only [List.map_cons, Derivation.size_cons, Nat.add_mul]`, then
-- `have := Sequent.size_subst_le hM h1 S` and `omega`.
@[blueprint "aux:ptk-subst-derivation-size"
  (statement := /-- If $|\theta(v)|\le M$ for every variable $v$ and $M\ge1$, then
    $|\pi\theta|\le|\pi|\cdot M$ for every list $\pi$ of sequents. -/)]
theorem size_map_subst_le {θ : V → Formula W} {M : ℕ} (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M)
    (π : Derivation V) :
    Derivation.size (π.map (Sequent.subst θ)) ≤ Derivation.size π * M := by
  induction π with
  | nil => simp
  | cons S π ih =>
    simp only [List.map_cons, Derivation.size_cons, Nat.add_mul]
    have := Sequent.size_subst_le hM h1 S
    omega

-- HINT: `rw [Derivation.depth_le_iff]`; `intro T hT`;
-- `obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT`; then `exact (Sequent.depth_subst_le he S).trans`
-- `  (Nat.add_le_add_right (Derivation.depth_le_of_mem hS) e)`.
@[blueprint "aux:ptk-subst-derivation-depth"
  (statement := /-- If $\mathrm{dp}(\theta(v))\le e$ for every variable $v$, then
    $\mathrm{dp}(\pi\theta)\le\mathrm{dp}(\pi)+e$ for every list $\pi$ of sequents. -/)]
theorem depth_map_subst_le {θ : V → Formula W} {e : ℕ} (he : ∀ v, (θ v).depth ≤ e)
    (π : Derivation V) :
    Derivation.depth (π.map (Sequent.subst θ)) ≤ Derivation.depth π + e := by
  rw [Derivation.depth_le_iff]
  intro T hT
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hT
  exact (Sequent.depth_subst_le he S).trans
    (Nat.add_le_add_right (Derivation.depth_le_of_mem hS) e)

end Derivation

/-! ### The substitution theorem -/

@[blueprint "lem:ptk-subst"
  (statement := /-- \emph{Substitution (G1).} Let $\theta\colon V\to\mathrm{Formula}(W)$ with
    $|\theta(v)|\le M$ and $\mathrm{dp}(\theta(v))\le e$ for every variable $v$, where $M\ge1$.
    If $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$, then
    $\mathsf{PTK}[d+e,\ s\cdot M]\vdash_{\mathcal H\theta}S\theta$, where
    $\mathcal H\theta=\{H\theta:H\in\mathcal H\}$. -/)]
theorem Derives.subst {θ : V → Formula W} {M e d s : ℕ} (hM : ∀ v, (θ v).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ v, (θ v).depth ≤ e) (h : Derives hyps d s S) :
    Derives (Sequent.subst θ '' hyps) (d + e) (s * M) (S.subst θ) := by
  /-- Apply $\theta$ to every line of the derivation: the result is a derivation, its last line
  is $S\theta$, its size is multiplied by at most $M$ and its depth grows by at most $e$. -/
  obtain ⟨π, hπ, hlast, hd, hs⟩ := h
  refine ⟨π.map (Sequent.subst θ), hπ.subst θ, ?_, ?_, ?_⟩
  · rw [List.getLast?_map, hlast]
    rfl
  · exact (Derivation.depth_map_subst_le he π).trans (Nat.add_le_add_right hd e)
  · exact (Derivation.size_map_subst_le hM h1 π).trans (Nat.mul_le_mul_right M hs)

@[blueprint "lem:ptk-subst-into"
  (statement := /-- Variant of the substitution theorem with a target set of hypotheses: if in
    addition $H\theta\in\mathcal H'$ for every $H\in\mathcal H$, then
    $\mathsf{PTK}[d+e,\ s\cdot M]\vdash_{\mathcal H'}S\theta$. -/)]
theorem Derives.subst_of_forall_mem {hyps' : Set (Sequent W)} {θ : V → Formula W} {M e d s : ℕ}
    (hM : ∀ v, (θ v).size ≤ M) (h1 : 1 ≤ M) (he : ∀ v, (θ v).depth ≤ e)
    (hh : ∀ H ∈ hyps, H.subst θ ∈ hyps') (h : Derives hyps d s S) :
    Derives hyps' (d + e) (s * M) (S.subst θ) := by
  refine (h.subst hM h1 he).mono le_rfl le_rfl ?_
  rintro _ ⟨H, hH, rfl⟩
  exact hh H hH

@[blueprint "lem:ptk-subst-closed"
  (statement := /-- Substitution in a derivation without hypotheses: with $\theta$, $M$, $e$ as
    in the substitution theorem, $\mathsf{PTK}[d,s]\vdash S$ implies
    $\mathsf{PTK}[d+e,\ s\cdot M]\vdash S\theta$. -/)]
theorem Derives.subst_of_empty {θ : V → Formula W} {M e d s : ℕ} (hM : ∀ v, (θ v).size ≤ M)
    (h1 : 1 ≤ M) (he : ∀ v, (θ v).depth ≤ e) (h : Derives (∅ : Set (Sequent V)) d s S) :
    Derives (∅ : Set (Sequent W)) (d + e) (s * M) (S.subst θ) :=
  h.subst_of_forall_mem hM h1 he fun _ hH => absurd hH (Set.notMem_empty _)

@[blueprint "lem:ptk-subst-rename"
  (statement := /-- \emph{Renaming.} For a map $f\colon V\to W$ of variables (not necessarily
    injective: variables may be identified), let $\theta_f(v):=f(v)$. If
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H}S$, then
    $\mathsf{PTK}[d,s]\vdash_{\mathcal H\theta_f}S\theta_f$: neither the depth nor the size
    grows. -/)]
theorem Derives.rename {d s : ℕ} (f : V → W) (h : Derives hyps d s S) :
    Derives (Sequent.subst (fun v => var (f v)) '' hyps) d s (S.subst fun v => var (f v)) := by
  /-- The substitution theorem with $M=1$ and $e=0$. -/
  have := h.subst (θ := fun v => var (f v)) (M := 1) (e := 0) (fun v => by simp) le_rfl
    (fun v => by simp)
  simpa using this

end PTK

end TC0SubExp
