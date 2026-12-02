import TC0SubExp.Certified.ProdSum

/-!
# The certified layer: the derivation of the orbit-labelled decomposition

Theorem module: the pieces of `Certified.orb_cert` (`TC0SubExp.Certified.Terminal`).

* Semantic facts about one orbit that the semantic layer does not state: an orbit has at most
  `2 ^ d_ω` wires, hence `|X_ω| ≤ 2 ^ (d + 1)` variables (`Atlas.length_orbitVars_le`: the
  bound behind the factor `2 ^ 2 ^ (d + 1)` of the costs); the product of the wire tables of
  the wires of an orbit is its wire function (`Atlas.eval_prod_orbitWires`);
  `W_ω = ε_ω ∑_β A_{ω,β}` (`Atlas.orbitWire_eq_sign_mul_sum`).
* `Atlas.orb_core`: the derivation of `[[W]] = ε · ∑_λ ∏_ω Tab_{A_{ω,λ_ω}}` with the cost a
  polynomially bounded function of one budget `W ≥ 2 ^ 2 ^ (d + 1), 8 (|a| + |b|)`. Steps:
  regroup the wire tables by orbit (`prod_perm`, `prod_flatMap`); one truth table per orbit
  on `X_ω`; separate the signs (`prod_mul_prod`, a closed evaluation); general distributivity
  (`prod_sum_piFinset`). Operation depth `5`.
-/

set_option linter.dupNamespace false

namespace TC0SubExp

open Cert Certified Kernel

universe u₁ u₂ u₃

namespace Atlas

namespace Atlas

variable {U V E : Type*} {G : Bigraph U V E} {d L : ℕ} [Fintype E] [FinEnum E] [DecidableEq E]

/-! ### The wires and the variables of an orbit -/

/-- The wires placed in an orbit, as a list. -/
@[blueprint "aux:certified-terminal-orbit-wires"
  (statement := /-- The list of the wires placed in the cells of an orbit $\omega$ (a sublist
    of the enumeration of the wires). -/)]
noncomputable def orbitWires (A : Atlas G d L) (ω : A.Orbit) : List E :=
  (enum E).filter fun e => (A.place e).orbit = ω

omit [Fintype E] in
omit [DecidableEq E] in
@[blueprint "aux:certified-terminal-mem-orbit-wires"
  (statement := /-- A wire is in the list of the wires of $\omega$ iff it is placed in
    $\omega$. -/)]
theorem mem_orbitWires (A : Atlas G d L) (ω : A.Orbit) (e : E) :
    e ∈ A.orbitWires ω ↔ (A.place e).orbit = ω := by
  simp [orbitWires, mem_enum]

omit [Fintype E] in
omit [DecidableEq E] in
/-- **An orbit has at most `2 ^ (d + 1)` variables.** -/
@[blueprint "aux:certified-terminal-length-orbit-vars"
  (statement := /-- \textbf{The variables of an orbit.} The list $X_\omega$ of the endpoint
    bits of the wires placed in an orbit $\omega$ has at most $2q_\omega=2\cdot2^{d_\omega}
    \le2^{d+1}$ entries: the wires of $\omega$ are placed in different cells, and $\omega$
    has $2^{d_\omega}$ cells, $d_\omega\le d$. Hence a truth table on $X_\omega$ has at most
    $2^{2^{d+1}}$ rows. -/)]
theorem length_orbitVars_le (A : Atlas G d L) (ω : A.Orbit) :
    (A.orbitVars ω).length ≤ 2 ^ (d + 1) := by
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun e => (A.place e).orbit = ω)
    (t := (Finset.univ : Finset (Pos (A.orbitDim ω))))
    (fun e => ω.signature.cubePos (A.labU (G.src e))) (fun _ _ => Finset.mem_univ _)
    (fun e he e' he' h => A.cube_eq_of_place ω (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
      (Finset.mem_filter.1 (Finset.mem_coe.1 he')).2 h)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h
  have h2 : 2 ^ A.orbitDim ω ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (A.orbitDim_le ω)
  simp only [orbitVars, List.length_append, List.length_map, length_filter_enum]
  rw [pow_succ]
  omega

omit [Fintype E] in
omit [DecidableEq E] in
@[blueprint "aux:certified-terminal-two-pow-orbit-vars"
  (statement := /-- $2^{|X_\omega|}\le2^{2^{d+1}}$ for every orbit $\omega$. -/)]
theorem two_pow_length_orbitVars_le (A : Atlas G d L) (ω : A.Orbit) :
    2 ^ (A.orbitVars ω).length ≤ 2 ^ 2 ^ (d + 1) :=
  Nat.pow_le_pow_right (by norm_num) (A.length_orbitVars_le ω)

omit [Fintype E] in
@[blueprint "aux:certified-terminal-wire-vars"
  (statement := /-- The two variables of the table of a wire placed in $\omega$ are in
    $X_\omega$. -/)]
theorem vars_wireTab_subset (A : Atlas G d L) (ω : A.Orbit) {e : E}
    (he : e ∈ A.orbitWires ω) : (Network.wireTab e).vars ⊆ A.orbitVars ω := by
  have h := (A.mem_orbitWires ω e).1 he
  intro v hv
  have hv' : v = Sum.inl e ∨ v = Sum.inr e := by
    simpa [Network.wireTab, tabOf, Expr.vars] using hv
  rcases hv' with rfl | rfl <;> simp [orbitVars, h, mem_enum]

/-! ### The wire function of an orbit -/

/-- The product of the wire tables of the wires of an orbit has the value of the wire
function of the orbit. -/
@[blueprint "aux:certified-terminal-eval-orbit-wires"
  (statement := /-- For every orbit $\omega$ the product of the wire tables of the wires
    placed in $\omega$ has the value $W_\omega(\xi)=\prod_p[x^\omega_p=y^\omega_{\bar p}]$:
    a cell with a wire $e$ contributes $[x_e=y_e]$, a padded cell $[0=0]=1$. -/)]
theorem eval_prod_orbitWires (A : Atlas G d L) (ω : A.Orbit) (σ : E ⊕ E → Bool) :
    (Expr.prod ((A.orbitWires ω).map Network.wireTab)).eval σ
      = A.orbitWire ω (endU σ) (endV σ) := by
  have hnd : (A.orbitWires ω).Nodup := (nodup_enum E).filter _
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
  have hw : (Expr.eval σ ∘ Network.wireTab) = fun e : E =>
      if endU σ e = endV σ e then (1 : ℤ) else 0 := funext fun e => Network.eval_wireTab e σ
  rw [← List.prod_toFinset _ hnd, A.orbitWire_eq_ite ω, hw, Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, List.mem_toFinset, A.mem_orbitWires]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h p
    by_cases hc : ∃ e, (A.place e).orbit = ω ∧ ω.signature.cubePos (A.labU (G.src e)) = p
    · obtain ⟨e, rfl, rfl⟩ := hc
      exact ((A.rowLabel_place (endU σ) e).trans (h e rfl)).trans
        (A.colLabel_place (endV σ) e).symm
    · have hp : ∀ e, (A.place e).orbit = ω → ω.signature.cubePos (A.labU (G.src e)) ≠ p :=
        fun e he hpe => hc ⟨e, he, hpe⟩
      rw [A.rowLabel_eq_false ω _ p hp, A.colLabel_eq_false ω _ p hp]
  · intro h e he
    subst he
    have h' := h (A.place e).pos
    rwa [A.rowLabel_place, A.colLabel_place] at h'

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "aux:certified-terminal-orbit-sign-sq"
  (statement := /-- $\varepsilon_\omega^2=1$ and $|\varepsilon_\omega|=1$ for the sign of an
    orbit. -/)]
theorem orbitSign_mul_self (A : Atlas G d L) (ω : A.Orbit) :
    A.orbitSign ω * A.orbitSign ω = 1 ∧ (A.orbitSign ω).natAbs = 1 := by
  unfold Atlas.orbitSign
  exact ⟨by rw [← Units.val_mul, Int.units_mul_self, Units.val_one], Int.units_natAbs _⟩

omit [FinEnum E] in
omit [DecidableEq E] in
/-- The tagged decomposition of one orbit with the sign on the right. -/
@[blueprint "aux:certified-terminal-orbit-wire-sum"
  (statement := /-- For a cutoff $w\ge\mathrm{bud}(d_\omega)$:
    $W_\omega(X)=\varepsilon_\omega\sum_{\beta\in\Lambda(d_\omega,w)}A_{\omega,\beta}(X)$ (the
    tagged decomposition of one orbit, multiplied by the sign of the orbit). -/)]
theorem orbitWire_eq_sign_mul_sum (A : Atlas G d L) (ω : A.Orbit) {W : ℕ}
    (hW : degBudget (A.orbitDim ω) ≤ W) (x y : E → Bool) :
    A.orbitWire ω x y = A.orbitSign ω * ∑ β ∈ tagIndex (A.orbitDim ω) W,
      tagCoeff (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y) β := by
  have h := orbit_decomposition (A.orbitDim ω) (A.rowLabel ω x) (A.colLabel ω y) hW
  rw [← h]
  change A.orbitWire ω x y = A.orbitSign ω * (A.orbitSign ω * A.orbitWire ω x y)
  rw [← mul_assoc, (A.orbitSign_mul_self ω).1, one_mul]

/-- The value of the right side of the truth table of one orbit. -/
@[blueprint "aux:certified-terminal-eval-orbit-sum"
  (statement := /-- The expression $\underline{\varepsilon_\omega}\cdot\sum\bigl(
    \mathrm{Tab}_{A_{\omega,\beta}}(X_\omega)\bigr)_{\beta\in\Lambda_\omega}$ has the value
    $\varepsilon_\omega\sum_{\beta\in\Lambda_\omega}A_{\omega,\beta}(\xi)$. -/)]
theorem eval_orbitSum (A : Atlas G d L) (ω : A.Orbit) (W : ℕ) (σ : E ⊕ E → Bool) :
    (Expr.mul (.const (A.orbitSign ω))
        (.sum ((tagIndex (A.orbitDim ω) W).toList.map (A.orbitCoeffExpr ω)))).eval σ
      = A.orbitSign ω * ∑ β ∈ tagIndex (A.orbitDim ω) W,
          tagCoeff (A.orbitDim ω) (A.rowLabel ω (endU σ)) (A.colLabel ω (endV σ)) β := by
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
  rw [Finset.sum_map_toList]
  congr 1
  exact Finset.sum_congr rfl fun β _ => A.eval_orbitCoeffExpr ω β σ

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "aux:certified-terminal-tag-index-nonempty"
  (statement := /-- $\Lambda(D,W)\ne\emptyset$: it contains $(0,0)$. -/)]
theorem tagIndex_nonempty (D W : ℕ) : (tagIndex D W).Nonempty :=
  ⟨(0, fun _ => 0), by simp [tagIndex]⟩

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "aux:certified-terminal-size-const-sign"
  (statement := /-- A constant $\underline z$ with $|z|\le1$ has size at most $3$. -/)]
theorem size_const_le {X : Type*} {z : ℤ} (hz : z.natAbs ≤ 1) :
    (Expr.const z : Expr X).size ≤ 3 := by
  have := Nat.size_le_size hz
  rw [Nat.size_one] at this
  simp only [Expr.size]
  omega

omit [Fintype E] [FinEnum E] [DecidableEq E] in
@[blueprint "aux:certified-terminal-natabs-global-sign"
  (statement := /-- $|\varepsilon|=1$ for the global sign, as a natural number. -/)]
theorem natAbs_globalSign (A : Atlas G d L) : A.globalSign.natAbs = 1 := by
  have h := A.abs_globalSign
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

end Atlas

end Atlas

namespace Certified

open Atlas

/-- **The orbit-labelled decomposition, with a budget**: the derivation of the certificate
of `lem:orb` at a cost polynomially bounded in one budget `W`. -/
@[blueprint "aux:certified-terminal-orb-core"
  (statement := /-- \textbf{The derivation of the orbit-labelled decomposition.} There is a
    polynomially bounded function $p$ such that for every atlas with words in $[L]^d$,
    cutoffs $w_\omega\ge\mathrm{bud}(d_\omega)$, every $c\ge5$ and every budget
    $W\ge\max\bigl(2^{2^{d+1}},\ 8(|a|+|b|)\bigr)$:
    $$\mathsf{Cert}[c,\ p(W)]\vdash\ \Rightarrow
      \underbrace{\prod\bigl(\mathrm{Tab}_{[x_e=y_e]}\bigr)_{e\in E}}_{a}
      =\underbrace{\underline\varepsilon\cdot\sum\Bigl(\prod\bigl(
      \mathrm{Tab}_{A_{\omega,\lambda_\omega}}(X_\omega)\bigr)_\omega
      \Bigr)_{\lambda\in\Lambda}}_{b}.$$
    Steps: (1) the product of the wire tables is the product over the orbits of the products
    of the wire tables of their wires (a permutation and a grouping of a flat product);
    (2) for every orbit the truth table
    $\prod(\text{wires of }\omega)=\underline{\varepsilon_\omega}\cdot
    \sum(\mathrm{Tab}_{A_{\omega,\beta}})_{\beta\in\Lambda_\omega}$ on the at most $2^{d+1}$
    variables $X_\omega$; (3) the signs:
    $\prod(\underline{\varepsilon_\omega}\cdot S_\omega)_\omega=
    \prod(\underline{\varepsilon_\omega})_\omega\cdot\prod(S_\omega)_\omega$ and the closed
    evaluation $\prod(\underline{\varepsilon_\omega})_\omega=\underline\varepsilon$;
    (4) general distributivity. All lines have operation depth $\le3$; the derived rules
    need $5$. -/)]
theorem orb_core : ∃ p : ℕ → ℕ, Order.PolyBdd p ∧ ∀ (U : Type u₁) (V : Type u₂) (E : Type u₃)
    [Fintype E] [FinEnum E] [DecidableEq E] (G : Bigraph U V E) (d L : ℕ) (A : Atlas.Atlas G d L)
    [FinEnum A.Orbit] (w : A.Orbit → ℕ) [FinEnum ↥(A.globalIndex w)] (c W : ℕ)
    (H : Set (Judgement (E ⊕ E))),
    (∀ ω, degBudget (A.orbitDim ω) ≤ w ω) → 5 ≤ c → 2 ^ 2 ^ (d + 1) ≤ W →
    8 * ((Network.wireExpr E).size + (A.orbSumExpr w).size) ≤ W →
    Derives H c (p W) ([] ⟹ᶜ [.eq (Network.wireExpr E) (A.orbSumExpr w)]) := by
  refine ⟨?p, ?hp, ?main⟩
  case main =>
    intro U V E _ _ _ G d L A _ w _ c W H hw hc hT hW
    let _ : FinEnum ↥(Fintype.piFinset fun ω : A.Orbit => tagIndex (A.orbitDim ω) (w ω)) :=
      inferInstanceAs (FinEnum ↥(A.globalIndex w))
    /- sizes -/
    have hsa : (Network.wireExpr E).size
        = Expr.sizeList ((enum E).map Network.wireTab) + 1 := by
      simp only [Network.wireExpr, Expr.size]
    have hsb : (A.orbSumExpr w).size = (Expr.const A.globalSign : Expr (E ⊕ E)).size
        + (Expr.sizeList ((enum ↥(Fintype.piFinset fun ω : A.Orbit =>
            tagIndex (A.orbitDim ω) (w ω))).map fun f =>
              Expr.prod ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (f.1 ω))) + 1) + 1 := by
      simp only [Atlas.Atlas.orbSumExpr, Expr.size]
      rfl
    obtain ⟨hsums, hlen⟩ := sizeList_sums_le_piFinset
      (fun ω : A.Orbit => tagIndex (A.orbitDim ω) (w ω)) A.orbitCoeffExpr
      (fun ω => Atlas.Atlas.tagIndex_nonempty _ _)
    have hperm : ((enum A.Orbit).flatMap fun ω => (A.orbitWires ω).map Network.wireTab).Perm
        ((enum E).map Network.wireTab) :=
      perm_flatMap_filter (enum A.Orbit) (enum E) (fun e => (A.place e).orbit) Network.wireTab
        (nodup_enum _) (nodup_enum _) (fun _ _ => mem_enum _)
    have hs2 := Lists.sizeList_perm hperm
    have hws : ∀ ω : A.Orbit, Expr.sizeList ((A.orbitWires ω).map Network.wireTab)
        ≤ Expr.sizeList ((enum E).map Network.wireTab) := fun ω => by
      rw [← hs2]
      exact sizeList_le_sizeList_flatMap (enum A.Orbit)
        (fun ω => (A.orbitWires ω).map Network.wireTab) (mem_enum ω)
    have hsg : Expr.sizeList ((enum A.Orbit).map fun ω =>
        (Expr.const (A.orbitSign ω) : Expr (E ⊕ E))) ≤ (enum A.Orbit).length * 3 :=
      sizeList_map_le _ _ 3 fun ω _ =>
        Atlas.Atlas.size_const_le (by rw [(A.orbitSign_mul_self ω).2])
    have hS : ∀ ω : A.Orbit, (Expr.sum ((tagIndex (A.orbitDim ω) (w ω)).toList.map
        (A.orbitCoeffExpr ω))).size ≤ Expr.sizeList ((enum A.Orbit).map fun ω =>
          Expr.sum ((tagIndex (A.orbitDim ω) (w ω)).toList.map (A.orbitCoeffExpr ω))) :=
      fun ω => Expr.size_le_sizeList (List.mem_map_of_mem (f := fun ω : A.Orbit =>
        Expr.sum ((tagIndex (A.orbitDim ω) (w ω)).toList.map (A.orbitCoeffExpr ω)))
        (mem_enum ω))
    have hsgn : (Expr.const A.globalSign : Expr (E ⊕ E)).size ≤ 3 :=
      Atlas.Atlas.size_const_le (by rw [A.natAbs_globalSign])
    have hsgω : ∀ ω : A.Orbit, (Expr.const (A.orbitSign ω) : Expr (E ⊕ E)).size ≤ 3 :=
      fun ω => Atlas.Atlas.size_const_le (by rw [(A.orbitSign_mul_self ω).2])
    /- operation depths -/
    have dL1 : Expr.opDepthList ((enum E).map Network.wireTab) ≤ 0 :=
      opDepthList_map_le _ _ fun e _ => le_of_eq rfl
    have dL2 : Expr.opDepthList ((enum A.Orbit).flatMap fun ω =>
        (A.orbitWires ω).map Network.wireTab) ≤ 0 :=
      opDepthList_flatMap_le _ _ fun ω _ e he => by
        obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
        exact le_of_eq rfl
    have dW : ∀ ω : A.Orbit,
        (Expr.prod ((A.orbitWires ω).map Network.wireTab)).opDepth ≤ 1 := fun ω => by
      have : Expr.opDepthList ((A.orbitWires ω).map Network.wireTab) ≤ 0 :=
        opDepthList_map_le _ _ fun e _ => le_of_eq rfl
      simp only [Expr.opDepth]
      omega
    have dS : ∀ ω : A.Orbit, (Expr.sum ((tagIndex (A.orbitDim ω) (w ω)).toList.map
        (A.orbitCoeffExpr ω))).opDepth ≤ 1 := fun ω => by
      have : Expr.opDepthList ((tagIndex (A.orbitDim ω) (w ω)).toList.map
          (A.orbitCoeffExpr ω)) ≤ 0 := opDepthList_map_le _ _ fun β _ => le_of_eq rfl
      simp only [Expr.opDepth]
      omega
    have dC : Expr.opDepthList ((enum A.Orbit).map fun ω =>
        (Expr.const (A.orbitSign ω) : Expr (E ⊕ E))) ≤ 0 :=
      opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
    have dSS : Expr.opDepthList ((enum A.Orbit).map fun ω =>
        Expr.sum ((tagIndex (A.orbitDim ω) (w ω)).toList.map (A.orbitCoeffExpr ω))) ≤ 1 :=
      opDepthList_map_le _ _ fun ω _ => dS ω
    have dLb : Expr.opDepthList ((enum ↥(Fintype.piFinset fun ω : A.Orbit =>
        tagIndex (A.orbitDim ω) (w ω))).map fun f =>
          Expr.prod ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (f.1 ω))) ≤ 1 :=
      opDepthList_map_le _ _ fun f _ => by
        have : Expr.opDepthList ((enum A.Orbit).map fun ω => A.orbitCoeffExpr ω (f.1 ω)) ≤ 0 :=
          opDepthList_map_le _ _ fun ω _ => le_of_eq rfl
        simp only [Expr.opDepth]
        omega
    /- (1) regroup the wire tables by orbit -/
    have E1 := Derives.prod_perm₀ (H := H) (c := c) hperm.symm (W := W) (by omega) (by omega)
    have E2 := Derives.prod_flatMap₀ (H := H) (c := c) (enum A.Orbit)
      (fun ω => (A.orbitWires ω).map Network.wireTab) (W := W) (by omega) (by omega)
    /- (2) the truth table of every orbit -/
    have E3 := Derives.congr_prod₀ (H := H) (c := c) (enum A.Orbit)
      (fun ω => Expr.prod ((A.orbitWires ω).map Network.wireTab))
      (fun ω => Expr.mul (.const (A.orbitSign ω))
        (.sum ((tagIndex (A.orbitDim ω) (w ω)).toList.map (A.orbitCoeffExpr ω))))
      (W := W) (by omega)
      (fun ω _ => Derives.tt_eq₀ (A.orbitVars ω) _ _ (W := W)
        ((A.two_pow_length_orbitVars_le ω).trans hT)
        (by
          have h1 := hws ω
          have h2 := hS ω
          have h3 := hsgω ω
          simp only [Expr.size] at h2 h3 ⊢
          omega)
        (by
          simp only [Expr.vars]
          exact varsList_map_subset _ _ _ fun e he => A.vars_wireTab_subset ω he)
        (by
          simp only [Expr.vars, List.nil_append]
          exact varsList_map_subset _ _ _ fun β _ => by
            simp [Atlas.Atlas.orbitCoeffExpr, tabOf, Expr.vars])
        (fun σ => by
          rw [A.eval_prod_orbitWires, A.eval_orbitSum, A.orbitWire_eq_sign_mul_sum ω (hw ω)])
        (by
          have h1 := dW ω
          have h2 := dS ω
          simp only [Expr.opDepth] at h1 h2 ⊢
          omega))
      (by
        have h1 : Expr.opDepthList ((enum A.Orbit).map fun ω =>
            Expr.prod ((A.orbitWires ω).map Network.wireTab)) ≤ 1 :=
          opDepthList_map_le _ _ fun ω _ => dW ω
        have h2 : Expr.opDepthList ((enum A.Orbit).map fun ω =>
            Expr.mul (.const (A.orbitSign ω))
              (.sum ((tagIndex (A.orbitDim ω) (w ω)).toList.map (A.orbitCoeffExpr ω)))) ≤ 2 :=
          opDepthList_map_le _ _ fun ω _ => by
            have := dS ω
            simp only [Expr.opDepth] at this ⊢
            omega
        omega)
    /- (3) the signs -/
    have E4 := Derives.prod_mul_prod₀ (H := H) (c := c) (enum A.Orbit)
      (fun ω => (Expr.const (A.orbitSign ω) : Expr (E ⊕ E)))
      (fun ω => Expr.sum ((tagIndex (A.orbitDim ω) (w ω)).toList.map (A.orbitCoeffExpr ω)))
      (W := W) (by omega) (by omega)
    have E5 := Derives.closed_eq₀ (H := H) (c := c)
      (Expr.prod ((enum A.Orbit).map fun ω => (Expr.const (A.orbitSign ω) : Expr (E ⊕ E))))
      (.const A.globalSign) (W := W)
      (by simp only [Expr.size] at hsgn ⊢; omega)
      (by
        simp only [Expr.vars]
        exact Lists.varsList_eq_nil_iff.2 fun e he => by
          obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he
          rfl)
      rfl
      (fun σ => by
        simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
        rw [prod_map_enum]
        rfl)
      (by simp only [Expr.opDepth]; omega)
    /- (4) general distributivity -/
    have E6 := Derives.prod_sum_piFinset (H := H) (c := c)
      (fun ω : A.Orbit => tagIndex (A.orbitDim ω) (w ω)) A.orbitCoeffExpr
      (fun ω => Atlas.Atlas.tagIndex_nonempty _ _) (d := 0) (fun ω β _ => le_of_eq rfl)
      (by omega) (W := W) (by omega)
    have E7 := Derives.congr_mul₀ E5 E6 (by simp only [Expr.opDepth]; omega)
    exact (((E1.eq_trans₀ E2.eq_symm₀).eq_trans₀ E3).eq_trans₀ E4).eq_trans₀ E7
  case hp => polyBdd_tac

end Certified

end TC0SubExp
