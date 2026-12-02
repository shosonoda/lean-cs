import TC0SubExp.Cert.Lists
import TC0SubExp.Certified.Basic

/-!
# The certified layer: linear algebra in the calculus (helper of `Certified.Common`)

Theorem module, independent of block products: derived rules of `Cert.Derives` about linear
combinations `∑ₖ aₖ · xₖ` of expressions, used by the certificates of `lem:basis` and
`thm:common` (`TC0SubExp.Certified.CommonFlat`, `TC0SubExp.Certified.Common`).

## Bookkeeping of costs and depths

All rules of this module are stated in the form
`∃ C K, ∀ (data) (W : ℕ), 1 ≤ W → (sizes ≤ W) → Derives H c (C * W ^ K) J`: `W` is one budget
for the sizes of all the data (lengths of the index lists, sizes of the expressions, numbers
of binary digits of the constants, size of the context) and the cost is a polynomial in `W`
with absolute constants that are not made explicit. The constants are found by the tactic
`cert_bd`, which proves `E ≤ ?C * W ^ ?K` for a cost expression `E` built from numerals, `+`,
`*`, `^`, sizes of lists `sizeList (l.map f)`, sums `(l.map t).sum` and atoms `x` with a
hypothesis `x ≤ …` in the context (lemmas `Certified.Bd.*`). The side conditions on operation
depths are closed by `cert_od` from hypotheses `e.opDepth ≤ n` (lemmas `Certified.Od.*`).

## The rules (namespace `Certified.Lin`)

For expressions `a`, `b`, `x`, … of operation depth `≤ d`, at operation depth `d + 5` (the
last two rules: for `V` of depth `≤ 1`, at depth `6`):

* `Lin.hyp_eq`: a hypothesis `⟹ a = b` at the cost of its weight;
* `Lin.mul_rot`: `a · (b · (v · t)) = (b · t) · (a · v)`; `Lin.mul_left_comm'`:
  `a · (b · v) = b · (a · v)`;
* `Lin.mul_sum_assoc`: `a · ∑ₖ bₖ · xₖ = ∑ₖ (a · bₖ) · xₖ`;
* `Lin.sum_mul_sum_assoc`: `∑ᵢ aᵢ · ∑ₖ bᵢₖ · xₖ = ∑ₖ (∑ᵢ aᵢ · bᵢₖ) · xₖ` (a linear combination
  of linear combinations; matrix product);
* `Lin.lincomb_comp`: the same with constants, the inner sums evaluated:
  `∑ᵢ uᵢ · ∑ₖ Mᵢₖ · xₖ = ∑ₖ (uM)ₖ · xₖ`;
* `Lin.chain_levels`: an induction over levels with sharing: if the judgements of level `0`
  are derivable and those of level `j + 1` are derivable from those of level `j`, then
  whatever is derivable from the judgements of level `j` is derivable, the cost of the levels
  being added (not multiplied);
* `Lin.basis_step`: **one step of the prefix-basis induction**, in abstract form: from the
  lines `Δ · Vᵢ = ∑ P_{ii'} · V_{i'}`, the recurrences `V'ᵢ = Vᵢ · Tᵢ` and the local
  identities `(Δ' · Tᵢ) · P_{ii'} = ∑ (P'_{ii''} · T_{i''}) · P_{i''i'}`, the lines
  `Δ' · V'ᵢ = ∑ P'_{ii''} · V'_{i''}` (one cancellation of `Δ ≠ 0`);
* `Lin.common_zero`: from the lines `Δ · Vᵢ = ∑ P_{ii'} · V_{i'}` and `uᵀP = 0`:
  `∑ uᵢ · Vᵢ = 0` (one cancellation of `Δ ≠ 0`).
-/

set_option linter.dupNamespace false

namespace TC0SubExp

namespace Certified

open Cert

universe u v w

/-! ## Polynomial bounds for costs -/

namespace Bd

@[blueprint "aux:certified-common-bd-self"
  (statement := /-- $W\le1\cdot W^1$. -/)]
theorem self {W : ℕ} : W ≤ 1 * W ^ 1 := by simp

@[blueprint "aux:certified-common-bd-const"
  (statement := /-- $n\le n\cdot W^0$. -/)]
theorem const (n W : ℕ) : n ≤ n * W ^ 0 := by simp

@[blueprint "aux:certified-common-bd-trans"
  (statement := /-- If $a\le b$ and $b\le c\,W^k$ then $a\le c\,W^k$. -/)]
theorem trans {W a b c k : ℕ} (h : a ≤ b) (hb : b ≤ c * W ^ k) : a ≤ c * W ^ k := h.trans hb

@[blueprint "aux:certified-common-bd-add"
  (statement := /-- For $W\ge1$: if $a\le c_1W^{k_1}$ and $b\le c_2W^{k_2}$ then
    $a+b\le(c_1+c_2)\,W^{\max(k_1,k_2)}$. -/)]
theorem add {W a b c₁ k₁ c₂ k₂ : ℕ} (hW : 1 ≤ W) (h₁ : a ≤ c₁ * W ^ k₁)
    (h₂ : b ≤ c₂ * W ^ k₂) : a + b ≤ (c₁ + c₂) * W ^ (max k₁ k₂) := by
  have e₁ : c₁ * W ^ k₁ ≤ c₁ * W ^ (max k₁ k₂) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW (le_max_left _ _))
  have e₂ : c₂ * W ^ k₂ ≤ c₂ * W ^ (max k₁ k₂) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW (le_max_right _ _))
  rw [Nat.add_mul]
  omega

@[blueprint "aux:certified-common-bd-mul"
  (statement := /-- If $a\le c_1W^{k_1}$ and $b\le c_2W^{k_2}$ then
    $ab\le c_1c_2\,W^{k_1+k_2}$. -/)]
theorem mul {W a b c₁ k₁ c₂ k₂ : ℕ} (h₁ : a ≤ c₁ * W ^ k₁) (h₂ : b ≤ c₂ * W ^ k₂) :
    a * b ≤ (c₁ * c₂) * W ^ (k₁ + k₂) :=
  calc a * b ≤ (c₁ * W ^ k₁) * (c₂ * W ^ k₂) := Nat.mul_le_mul h₁ h₂
    _ = (c₁ * c₂) * W ^ (k₁ + k₂) := by ring

@[blueprint "aux:certified-common-bd-pow"
  (statement := /-- If $a\le c\,W^k$ then $a^n\le c^n\,W^{kn}$. -/)]
theorem pow {W a c k : ℕ} (n : ℕ) (h : a ≤ c * W ^ k) : a ^ n ≤ c ^ n * W ^ (k * n) :=
  calc a ^ n ≤ (c * W ^ k) ^ n := Nat.pow_le_pow_left h n
    _ = c ^ n * W ^ (k * n) := by ring

@[blueprint "aux:certified-common-bd-sum-map"
  (statement := /-- If a list $l$ has at most $c_1W^{k_1}$ entries and $t_i\le c_2W^{k_2}$
    for all $i$, then $\sum_{i\in l}t_i\le c_1c_2\,W^{k_1+k_2}$. -/)]
theorem sum_map {ι : Type v} {W c₁ k₁ c₂ k₂ : ℕ} {l : List ι} {t : ι → ℕ}
    (hl : l.length ≤ c₁ * W ^ k₁) (ht : ∀ i, t i ≤ c₂ * W ^ k₂) :
    (l.map t).sum ≤ (c₁ * c₂) * W ^ (k₁ + k₂) := by
  have h : (l.map t).sum ≤ l.length * (c₂ * W ^ k₂) := by
    clear hl
    induction l with
    | nil => simp
    | cons i l ih =>
      have := ht i
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      omega
  exact h.trans (mul hl le_rfl)

@[blueprint "aux:certified-common-bd-sizelist-map"
  (statement := /-- If a list $l$ has at most $c_1W^{k_1}$ entries and the expressions $f_i$
    have size at most $c_2W^{k_2}$, then the total size of $(f_i)_{i\in l}$ is at most
    $c_1c_2\,W^{k_1+k_2}$. -/)]
theorem sizeList_map {V : Type u} {ι : Type v} {W c₁ k₁ c₂ k₂ : ℕ} {l : List ι}
    {f : ι → Expr V} (hl : l.length ≤ c₁ * W ^ k₁) (hf : ∀ i, (f i).size ≤ c₂ * W ^ k₂) :
    Expr.sizeList (l.map f) ≤ (c₁ * c₂) * W ^ (k₁ + k₂) :=
  (sizeList_map_le l f _ fun i _ => hf i).trans (mul hl le_rfl)

@[blueprint "aux:certified-common-bd-final"
  (statement := /-- For $R\ge1$: $C\,R^K\le K'\,R^{K'}$ with $K'=\max(C,K)$ (a bound
    $C\,R^K$ has the form $K'R^{K'}$ of the statements of the layer). -/)]
theorem final (C K : ℕ) {R : ℕ} (hR : 1 ≤ R) : C * R ^ K ≤ max C K * R ^ max C K :=
  Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hR (le_max_right _ _))

end Bd

/-- A hypothesis `e ≤ _` of the context, possibly universally quantified. -/
macro "cert_hyp" : tactic =>
  `(tactic| with_reducible (first
    | assumption
    | apply_assumption -exfalso -symm (transparency := .reducible)))

/-- One step of `cert_bd`. -/
macro "cert_bd_step" : tactic => `(tactic| with_reducible first
  | intro _
  | exact Bd.self
  | exact Bd.const (OfNat.ofNat _) _
  | apply Bd.trans (by cert_hyp)
  | apply Bd.sizeList_map
  | apply Bd.sum_map
  | apply Bd.add (by assumption)
  | apply Bd.mul
  | apply Bd.pow
  | exact Bd.const _ _)

/-- Unfolds the sizes of expressions, atoms and judgements. -/
macro "cert_bd_norm" : tactic => `(tactic| try simp only [Expr.size, Expr.sizeList,
  List.length_map, List.length_cons, List.length_nil, Atom.sizeList_nil, Atom.sizeList_cons,
  Atom.size, Judgement.weight_mk])

/-- Proves a bound `E ≤ ?C * W ^ ?K` of a cost expression `E` by a polynomial in the budget
`W` (with `1 ≤ W` in the context), assigning the constants `?C`, `?K`. The atoms of `E` need
hypotheses `x ≤ …` in the context. -/
macro "cert_bd" : tactic => `(tactic| (cert_bd_norm; repeat' (cert_bd_step <;> cert_bd_norm)))

/-! ## Operation depths -/

namespace Od

@[blueprint "aux:certified-common-od-add"
  (statement := /-- If $k\le n$ and $a\le n-k$ then $a+k\le n$. -/)]
theorem add_le {a k n : ℕ} (hk : k ≤ n) (h : a ≤ n - k) : a + k ≤ n := by omega

@[blueprint "aux:certified-common-od-list"
  (statement := /-- If the expressions $f_i$ have operation depth $\le n$, the list
    $(f_i)_{i\in l}$ has largest operation depth $\le n$. -/)]
theorem list_map {V : Type u} {ι : Type v} {l : List ι} {f : ι → Expr V} {n : ℕ}
    (h : ∀ i, (f i).opDepth ≤ n) : Expr.opDepthList (l.map f) ≤ n :=
  Expr.opDepthList_le_iff.2 fun e he => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact h i

end Od

/-- Unfolds the operation depths of expressions and atoms. -/
macro "cert_od_norm" : tactic => `(tactic| try simp only [Expr.opDepth, Expr.opDepthList,
  Atom.depthList, Atom.depth])

/-- One step of `cert_od`. -/
macro "cert_od_step" : tactic => `(tactic| first
  | omega
  | with_reducible refine Nat.max_le.2 ⟨?_, ?_⟩
  | with_reducible refine Od.add_le (by omega) ?_
  | with_reducible refine Od.list_map (fun _ => ?_)
  | refine le_trans (by cert_hyp) (by omega))

/-- Proves a side condition `(depth term) ≤ c` on operation depths from hypotheses
`e.opDepth ≤ n` in the context. -/
macro "cert_od" : tactic => `(tactic| (cert_od_norm; repeat' (cert_od_step <;> cert_od_norm)))

/-! ## Linear combinations -/

namespace Lin

@[blueprint "aux:certified-common-hyp-eq"
  (statement := /-- If $\Rightarrow a=b$ is a hypothesis of $\mathcal H$ and
    $\mathrm{od}(a),\mathrm{od}(b)\le c$, then
    $\mathsf{Cert}[c,\ |a|+|b|+2]\vdash_{\mathcal H}\ \Rightarrow a=b$. -/)]
theorem hyp_eq {V : Type u} {H : Set (Judgement V)} {c : ℕ} {a b : Expr V}
    (hJ : ([] ⟹ᶜ [.eq a b]) ∈ H) (ha : a.opDepth ≤ c) (hb : b.opDepth ≤ c) :
    Derives H c (a.size + b.size + 2) ([] ⟹ᶜ [.eq a b]) := by
  refine (Derives.hyp hJ ?_).mono_cost ?_
  · simp only [Judgement.depth, Atom.depthList, Atom.depth]
    omega
  · simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size]
    omega

@[blueprint "aux:certified-common-eval-sum-map"
  (statement := /-- $\mathrm{eval}_\sigma\bigl(\sum(f_i)_{i\in l}\bigr)=
    \sum_{i\in l}\mathrm{eval}_\sigma(f_i)$. -/)]
theorem eval_sum_map {V : Type u} {ι : Type v} (σ : V → Bool) (l : List ι) (f : ι → Expr V) :
    (Expr.sum (l.map f)).eval σ = (l.map fun i => (f i).eval σ).sum := by
  simp only [Expr.eval, Expr.evalList_eq_map, List.map_map]
  rfl

@[blueprint "aux:certified-common-vars-map-nil"
  (statement := /-- A list $(f_i)_{i\in l}$ of closed expressions has no variable
    occurrence. -/)]
theorem varsList_map_eq_nil {V : Type u} {ι : Type v} (l : List ι) (f : ι → Expr V)
    (h : ∀ i, (f i).vars = []) : Expr.varsList (l.map f) = [] :=
  Lists.varsList_eq_nil_iff.2 fun e he => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact h i

@[blueprint "aux:certified-common-vars-map-subset"
  (statement := /-- If the variables of every $f_i$ lie in the list $X$, so do the variables
    of the list $(f_i)_{i\in l}$. -/)]
theorem varsList_map_subset {V : Type u} {ι : Type v} (l : List ι) (f : ι → Expr V)
    (X : List V) (h : ∀ i, (f i).vars ⊆ X) : Expr.varsList (l.map f) ⊆ X := by
  induction l with
  | nil => simp [Expr.varsList]
  | cons i l ih =>
    simp only [List.map_cons, Expr.varsList, List.append_subset]
    exact ⟨h i, ih⟩

@[blueprint "aux:certified-common-size-const"
  (statement := /-- A constant $\underline z$ with at most $W$ binary digits has size at
    most $2W+3$. -/)]
theorem size_const_le {V : Type u} {z : ℤ} {W : ℕ} (hz : z.natAbs.size ≤ W) :
    (Expr.const z : Expr V).size ≤ 2 * W + 3 := by
  simp only [Expr.size]
  omega

/-- `a · (b · (v · t)) = (b · t) · (a · v)`. -/
@[blueprint "aux:certified-common-mul-rot"
  (statement := /-- There are absolute constants $C,K$ such that for all expressions
    $a,b,v,t$ of operation depth $\le d$, every context $\Gamma$, every $c\ge d+5$ and every
    budget $W\ge1$ for the sizes of $a,b,v,t$ and $\Gamma$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\Gamma\Rightarrow
      a\cdot(b\cdot(v\cdot t))=(b\cdot t)\cdot(a\cdot v)$$
    (commutativity and associativity, five axioms). -/)]
theorem mul_rot : ∃ C K : ℕ, ∀ {V : Type u} (H : Set (Judgement V)) (c d : ℕ)
    (Γ : List (Atom V)) (a b v t : Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → a.size ≤ W → b.size ≤ W →
    v.size ≤ W → t.size ≤ W → a.opDepth ≤ d → b.opDepth ≤ d → v.opDepth ≤ d →
    t.opDepth ≤ d →
    Derives H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq (.mul a (.mul b (.mul v t))) (.mul (.mul b t) (.mul a v))]) :=
  ⟨_, _, fun {V} H c d Γ a b v t W hW hc hΓ hΓW ha hb hv ht hda hdb hdv hdt => by
    have s1 := Derives.congr_mul (Derives.eq_refl (H := H) b hΓ (by cert_od))
      (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm v t) rfl rfl hΓ (by cert_od))
      (by cert_od)
    have s2 := Derives.eq_symm (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc b t v)
      rfl rfl hΓ (by cert_od))
    have s3 := Derives.congr_mul (Derives.eq_refl (H := H) a hΓ (by cert_od))
      (Derives.eq_trans s1 s2) (by cert_od)
    have s4 := Derives.eq_symm (Derives.ax_ctx (H := H) (c := c) (Γ := Γ)
      (.mulAssoc a (.mul b t) v) rfl rfl hΓ (by cert_od))
    have s5 := Derives.congr_mul
      (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm a (.mul b t)) rfl rfl hΓ
        (by cert_od))
      (Derives.eq_refl (H := H) v hΓ (by cert_od)) (by cert_od)
    have s6 := Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc (.mul b t) a v) rfl rfl
      hΓ (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans s3 s4) s5) s6).mono_cost ?_
    cert_bd⟩

/-- `a · (b · v) = b · (a · v)`. -/
@[blueprint "aux:certified-common-mul-left-comm"
  (statement := /-- There are absolute constants $C,K$ such that for all expressions $a,b,v$
    of operation depth $\le d$, every context $\Gamma$, every $c\ge d+5$ and every budget $W\ge1$
    for the sizes of $a,b,v$ and $\Gamma$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\Gamma\Rightarrow
      a\cdot(b\cdot v)=b\cdot(a\cdot v).$$ -/)]
theorem mul_left_comm' : ∃ C K : ℕ, ∀ {V : Type u} (H : Set (Judgement V)) (c d : ℕ)
    (Γ : List (Atom V)) (a b v : Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → a.size ≤ W → b.size ≤ W →
    v.size ≤ W → a.opDepth ≤ d → b.opDepth ≤ d → v.opDepth ≤ d →
    Derives H c (C * W ^ K) (Γ ⟹ᶜ [.eq (.mul a (.mul b v)) (.mul b (.mul a v))]) :=
  ⟨_, _, fun {V} H c d Γ a b v W hW hc hΓ hΓW ha hb hv hda hdb hdv => by
    have s1 := Derives.eq_symm (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc a b v)
      rfl rfl hΓ (by cert_od))
    have s2 := Derives.congr_mul
      (Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm a b) rfl rfl hΓ (by cert_od))
      (Derives.eq_refl (H := H) v hΓ (by cert_od)) (by cert_od)
    have s3 := Derives.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc b a v) rfl rfl hΓ
      (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans s1 s2) s3).mono_cost ?_
    cert_bd⟩

/-- `a · ∑ₖ bₖ · xₖ = ∑ₖ (a · bₖ) · xₖ`. -/
@[blueprint "aux:certified-common-mul-sum-assoc"
  (statement := /-- \emph{A scalar times a linear combination.} There are absolute constants
    $C,K$ such that for every list $l$ of indices, all expressions $a$, $b_k$, $x_k$ of
    operation depth $\le d$, every context $\Gamma$, every $c\ge d+5$ and every budget $W\ge1$
    for the length of $l$ and the sizes of $a$, $b_k$, $x_k$, $\Gamma$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\Gamma\Rightarrow
      a\cdot\sum\bigl(b_k\cdot x_k\bigr)_{k\in l}=\sum\bigl((a\cdot b_k)\cdot x_k\bigr)_{k\in l}$$
    (scalar distributivity and associativity in every entry). -/)]
theorem mul_sum_assoc : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} (H : Set (Judgement V))
    (c d : ℕ) (Γ : List (Atom V)) (l : List ι) (a : Expr V) (b x : ι → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l.length ≤ W → a.size ≤ W →
    (∀ k, (b k).size ≤ W) → (∀ k, (x k).size ≤ W) → a.opDepth ≤ d →
    (∀ k, (b k).opDepth ≤ d) → (∀ k, (x k).opDepth ≤ d) →
    Derives H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq (.mul a (.sum (l.map fun k => .mul (b k) (x k))))
        (.sum (l.map fun k => .mul (.mul a (b k)) (x k)))]) :=
  ⟨_, _, fun {V ι} H c d Γ l a b x W hW hc hΓ hΓW hl ha hb hx hda hdb hdx => by
    have e1 := Derives.eq_symm (Derives.sum_const_mul (H := H) (c := c) (Γ := Γ) l a
      (fun k => .mul (b k) (x k)) hΓ (by cert_od))
    have e2 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) l
      (fun k => .mul a (.mul (b k) (x k))) (fun k => .mul (.mul a (b k)) (x k)) _
      (fun k _ => Derives.eq_symm (Derives.ax_ctx (.mulAssoc a (b k) (x k)) rfl rfl hΓ
        (by cert_od)))
      hΓ (by cert_od)
    refine (Derives.eq_trans e1 e2).mono_cost ?_
    cert_bd⟩

/-- `∑ᵢ aᵢ · ∑ₖ bᵢₖ · xₖ = ∑ₖ (∑ᵢ aᵢ · bᵢₖ) · xₖ`. -/
@[blueprint "aux:certified-common-sum-mul-sum-assoc"
  (statement := /-- \emph{A linear combination of linear combinations.} There are absolute
    constants $C,K$ such that for all lists $l_1$, $l_2$ of indices, all expressions $a_i$,
    $b_{ik}$, $x_k$ of operation depth $\le d$, every context $\Gamma$, every $c\ge d+5$ and every
    budget $W\ge1$ for the lengths of the lists and the sizes of the expressions and of
    $\Gamma$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\Gamma\Rightarrow
      \sum\Bigl(a_i\cdot\sum\bigl(b_{ik}\cdot x_k\bigr)_{k\in l_2}\Bigr)_{i\in l_1}
      =\sum\Bigl(\Bigl(\sum\bigl(a_i\cdot b_{ik}\bigr)_{i\in l_1}\Bigr)\cdot x_k\Bigr)_{k\in l_2}$$
    (the rule for a scalar times a linear combination in every entry, the interchange of the
    two sums, and a common right factor). This is the associativity $(aB)x=a(Bx)$ of the
    matrix product, for a vector $x$ of expressions. -/)]
theorem sum_mul_sum_assoc : ∃ C K : ℕ, ∀ {V : Type u} {α : Type v} {β : Type w}
    (H : Set (Judgement V)) (c d : ℕ) (Γ : List (Atom V)) (l₁ : List α) (l₂ : List β)
    (a : α → Expr V) (b : α → β → Expr V) (x : β → Expr V) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l₁.length ≤ W →
    l₂.length ≤ W → (∀ i, (a i).size ≤ W) → (∀ i k, (b i k).size ≤ W) →
    (∀ k, (x k).size ≤ W) → (∀ i, (a i).opDepth ≤ d) → (∀ i k, (b i k).opDepth ≤ d) →
    (∀ k, (x k).opDepth ≤ d) →
    Derives H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq
        (.sum (l₁.map fun i => .mul (a i) (.sum (l₂.map fun k => .mul (b i k) (x k)))))
        (.sum (l₂.map fun k => .mul (.sum (l₁.map fun i => .mul (a i) (b i k))) (x k)))]) := by
  obtain ⟨C₀, K₀, h₀⟩ := mul_sum_assoc.{u, w}
  exact ⟨_, _, fun {V α β} H c d Γ l₁ l₂ a b x W hW hc hΓ hΓW hl₁ hl₂ ha hb hx hda hdb hdx => by
    have s1 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) l₁
      (fun i => .mul (a i) (.sum (l₂.map fun k => .mul (b i k) (x k))))
      (fun i => .sum (l₂.map fun k => .mul (.mul (a i) (b i k)) (x k))) _
      (fun i _ => h₀ H c d Γ l₂ (a i) (b i) x W hW hc hΓ hΓW hl₂ (ha i) (hb i) hx (hda i)
        (hdb i) hdx)
      hΓ (by cert_od)
    have s2 := Derives.sum_comm (H := H) (c := c) (Γ := Γ) l₁ l₂
      (fun i k => .mul (.mul (a i) (b i k)) (x k)) (d := d + 2) (fun i _ k _ => by cert_od) hΓ
      (by omega)
    have s3 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) l₂
      (fun k => .sum (l₁.map fun i => .mul (.mul (a i) (b i k)) (x k)))
      (fun k => .mul (.sum (l₁.map fun i => .mul (a i) (b i k))) (x k)) _
      (fun k _ => Derives.sum_mul_const (H := H) (c := c) (Γ := Γ) l₁
        (fun i => .mul (a i) (b i k)) (x k) hΓ (by cert_od))
      hΓ (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans s1 s2) s3).mono_cost ?_
    cert_bd⟩

/-- `∑ᵢ uᵢ · ∑ₖ Mᵢₖ · xₖ = ∑ₖ (uM)ₖ · xₖ` for constants `u`, `M`. -/
@[blueprint "aux:certified-common-lincomb-comp"
  (statement := /-- \emph{Composition of constant linear combinations.} There are absolute
    constants $C,K$ such that for all lists $l_1$, $l_2$ of indices, all integers $u_i$,
    $M_{ik}$ and $q_k=\sum_{i\in l_1}u_iM_{ik}$, all expressions $x_k$ of operation depth
    $\le d$, every context $\Gamma$, every $c\ge d+5$ and every budget $W\ge1$ for the lengths of
    the lists, the numbers of binary digits of $u_i$, $M_{ik}$, $q_k$ and the sizes of the
    $x_k$ and of $\Gamma$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\Gamma\Rightarrow
      \sum\Bigl(\underline{u_i}\cdot\sum\bigl(\underline{M_{ik}}\cdot x_k\bigr)_{k\in l_2}
      \Bigr)_{i\in l_1}=\sum\bigl(\underline{q_k}\cdot x_k\bigr)_{k\in l_2}$$
    (the rule for a linear combination of linear combinations, and one closed evaluation
    $\sum(\underline{u_i}\cdot\underline{M_{ik}})_i=\underline{q_k}$ for every $k$). (Paper:
    the products of the constant matrices, e.g. $u^TB$, are ``checked by explicit integer
    computation''.) -/)]
theorem lincomb_comp : ∃ C K : ℕ, ∀ {V : Type u} {α : Type v} {β : Type w}
    (H : Set (Judgement V)) (c d : ℕ) (Γ : List (Atom V)) (l₁ : List α) (l₂ : List β)
    (u : α → ℤ) (M : α → β → ℤ) (x : β → Expr V) (q : β → ℤ) (W : ℕ),
    1 ≤ W → d + 5 ≤ c → Atom.depthList Γ ≤ c → Atom.sizeList Γ ≤ W → l₁.length ≤ W →
    l₂.length ≤ W → (∀ i, (u i).natAbs.size ≤ W) → (∀ i k, (M i k).natAbs.size ≤ W) →
    (∀ k, (q k).natAbs.size ≤ W) → (∀ k, (x k).size ≤ W) → (∀ k, (x k).opDepth ≤ d) →
    (∀ k, (l₁.map fun i => u i * M i k).sum = q k) →
    Derives H c (C * W ^ K)
      (Γ ⟹ᶜ [.eq
        (.sum (l₁.map fun i => .mul (.const (u i))
          (.sum (l₂.map fun k => .mul (.const (M i k)) (x k)))))
        (.sum (l₂.map fun k => .mul (.const (q k)) (x k)))]) := by
  obtain ⟨C₀, K₀, h₀⟩ := sum_mul_sum_assoc.{u, v, w}
  exact ⟨_, _, fun {V α β} H c d Γ l₁ l₂ u M x q W hW hc hΓ hΓW hl₁ hl₂ hu hM hq hx hdx
      hval => by
    have hW2 : 1 ≤ W + 2 := by omega
    have s1 := h₀ H c d Γ l₁ l₂ (fun i => .const (u i)) (fun i k => .const (M i k)) x (W + 2)
      hW2 hc hΓ (by omega) (by omega) (by omega)
      (fun i => by have := hu i; simp only [Expr.size]; omega)
      (fun i k => by have := hM i k; simp only [Expr.size]; omega)
      (fun k => by have := hx k; omega) (fun i => by cert_od) (fun i k => by cert_od) hdx
    have s2 := Derives.congr_sum_map (H := H) (c := c) (Γ := Γ) l₂
      (fun k => .mul (.sum (l₁.map fun i => .mul (.const (u i)) (.const (M i k)))) (x k))
      (fun k => .mul (.const (q k)) (x k)) _
      (fun k _ => Derives.congr_mul
        (Derives.closed_eq (H := H) (c := c) (Γ := Γ)
          (.sum (l₁.map fun i => .mul (.const (u i)) (.const (M i k)))) (.const (q k))
          (varsList_map_eq_nil l₁ _ fun i => rfl) rfl
          (fun σ => by
            rw [eval_sum_map]
            simp only [Expr.eval]
            exact hval k)
          hΓ (by cert_od))
        (Derives.eq_refl (H := H) (x k) hΓ (by cert_od)) (by cert_od))
      hΓ (by cert_od)
    refine (Derives.eq_trans s1 s2).mono_cost ?_
    cert_bd⟩

/-! ## Levels with sharing -/

/-- An induction over levels in which the judgements of every level are shared lines. -/
@[blueprint "aux:certified-common-chain-levels"
  (statement := /-- \textbf{Induction over levels with sharing.} Let $(\mathcal J_j)_{j\le n}$
    be lists of at most $m$ judgements such that every judgement of $\mathcal J_0$ has a
    derivation from $\mathcal H$ of cost $t_0$, and every judgement of $\mathcal J_{j+1}$
    ($j<n$) a derivation from $\mathcal H\cup\mathcal J_j$ of cost $t$ (operation depth $c$
    throughout). Then for every $j\le n$: if
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H\cup\mathcal J_j}G$ then
    $$\mathsf{Cert}[c,\ m\,t_0+j\,m\,t+s]\vdash_{\mathcal H}G .$$
    The judgements of a level are derived once and are lines for the next level (chain rule
    for a list): the costs of the levels add up, and no expression of level $j+1$ contains a
    derivation of level $j$. -/)]
theorem chain_levels {V : Type u} {H : Set (Judgement V)} {c : ℕ}
    (Js : ℕ → List (Judgement V)) (t₀ t n m : ℕ) (hm : ∀ j ≤ n, (Js j).length ≤ m)
    (h0 : ∀ J ∈ Js 0, Derives H c t₀ J)
    (hstep : ∀ j < n, ∀ J ∈ Js (j + 1), Derives (H ∪ {J' | J' ∈ Js j}) c t J) :
    ∀ j ≤ n, ∀ (G : Judgement V) (s : ℕ), Derives (H ∪ {J' | J' ∈ Js j}) c s G →
      Derives H c (m * t₀ + j * (m * t) + s) G := by
  have hsum : ∀ (l : List (Judgement V)) (a : ℕ), l.length ≤ m →
      (l.map fun _ => a).sum ≤ m * a := fun l a hl => by
    rw [List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hl
  intro j
  induction j with
  | zero =>
    intro _ G s hG
    refine (Derives.chain_list (Js 0) (fun _ => t₀) h0 hG).mono_cost ?_
    have := hsum (Js 0) t₀ (hm 0 (Nat.zero_le n))
    omega
  | succ j ih =>
    intro hj G s hG
    have h1 : Derives (H ∪ {J' | J' ∈ Js j}) c (((Js (j + 1)).map fun _ => t).sum + s) G :=
      Derives.chain_list (Js (j + 1)) (fun _ => t) (hstep j (by omega))
        (hG.mono_hyps (Set.union_subset_union_left _ Set.subset_union_left))
    refine (ih (by omega) G _ h1).mono_cost ?_
    have := hsum (Js (j + 1)) t (hm (j + 1) hj)
    have e : (j + 1) * (m * t) = j * (m * t) + m * t := by ring
    omega

/-! ## The step of the prefix-basis induction and the zero test, in abstract form -/

/-- The left half of the step of `lem:basis`. -/
@[blueprint "aux:certified-common-basis-step-left"
  (statement := /-- \emph{The step of the prefix-basis induction, left half.} Under the
    hypotheses of the abstract step (recurrences $V'_i=V_i\cdot T_i$, lines
    $\underline\Delta\cdot V_i=\sum(\underline{P_{ii'}}\cdot V_{i'})_{i'}$ and local
    identities, each of cost $\le W$), there are absolute constants $C,K$ with
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \underline\Delta\cdot(\underline{\Delta'}\cdot V'_i)=\sum\Bigl(\Bigl(\sum\bigl(
      (\underline{P'_{ii''}}\cdot T_{i''})\cdot\underline{P_{i''i'}}\bigr)_{i''\in l}\Bigr)
      \cdot V_{i'}\Bigr)_{i'\in l}:$$
    the recurrence, a rearrangement of four factors, the line $i$ of the previous level, a
    scalar times a linear combination, and the local identities. -/)]
theorem basis_step_left : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} (H : Set (Judgement V))
    (c : ℕ) (l : List ι) (Δ Δ' : ℤ) (P P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (W : ℕ),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → Δ'.natAbs.size ≤ W →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    (∀ i i', Derives H c W ([] ⟹ᶜ [.eq (.mul (.mul (.const Δ') (T i)) (.const (P i i')))
      (.sum (l.map fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i'))))])) →
    ∀ i, Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq (.mul (.const Δ) (.mul (.const Δ') (Vx' i)))
      (.sum (l.map fun i' => .mul (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i')))) (Vx i')))]) := by
  obtain ⟨C₁, K₁, hrot⟩ := mul_rot.{u}
  obtain ⟨C₂, K₂, hG0⟩ := mul_sum_assoc.{u, v}
  exact ⟨_, _, fun {V ι} H c l Δ Δ' P P' Vx Vx' T W hW hc hl hΔ hΔ' hP hP' hV hV' hT hdV hdV'
      hdT hA hI hTT i => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ 2 * W + 3 := by simp
    have hW2 : 1 ≤ 2 * W + 3 := by omega
    have hc' : 1 + 5 ≤ c := by omega
    have hdT1 : ∀ i, (T i).opDepth ≤ 1 := fun i => (hdT i).trans (by omega)
    have hsV : ∀ i, (Vx i).size ≤ 2 * W + 3 := fun i => (hV i).trans (by omega)
    have hsT : ∀ i, (T i).size ≤ 2 * W + 3 := fun i => (hT i).trans (by omega)
    /- `Δ · (Δ' · V'ᵢ) = Δ · (Δ' · (Vᵢ · Tᵢ))` -/
    have c1 := Derives.congr_mul (Derives.eq_refl (H := H) (.const Δ) hΓ (by cert_od))
      (Derives.congr_mul (Derives.eq_refl (H := H) (.const Δ') hΓ (by cert_od)) (hA i)
        (by cert_od)) (by cert_od)
    /- `= (Δ' · Tᵢ) · (Δ · Vᵢ)` -/
    have c2 := hrot H c 1 [] (.const Δ) (.const Δ') (Vx i) (T i) (2 * W + 3) hW2 hc' hΓ hΓW
      (size_const_le hΔ) (size_const_le hΔ') (hsV i) (hsT i) (by cert_od) (by cert_od)
      (hdV i) (hdT1 i)
    /- `= (Δ' · Tᵢ) · ∑ P_{ii'} · V_{i'}` -/
    have c3 := Derives.congr_mul
      (Derives.eq_refl (H := H) (.mul (.const Δ') (T i)) hΓ (by cert_od)) (hI i) (by cert_od)
    /- `= ∑ ((Δ' · Tᵢ) · P_{ii'}) · V_{i'}` -/
    have c4 := hG0 H c 1 [] l (.mul (.const Δ') (T i)) (fun i' => .const (P i i')) Vx
      (2 * W + 3) hW2 hc' hΓ hΓW (by omega)
      (by have := hΔ'; have := hT i; simp only [Expr.size]; omega)
      (fun i' => size_const_le (hP i i')) hsV (by cert_od) (fun i' => by cert_od) hdV
    /- `= ∑ (∑ (P'_{ii''} · T_{i''}) · P_{i''i'}) · V_{i'}` -/
    have c5 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun i' => .mul (.mul (.mul (.const Δ') (T i)) (.const (P i i'))) (Vx i'))
      (fun i' => .mul (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i')))) (Vx i')) _
      (fun i' _ => Derives.congr_mul (hTT i i')
        (Derives.eq_refl (H := H) (Vx i') hΓ (by cert_od)) (by cert_od))
      hΓ (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans (Derives.eq_trans c1 c2) c3)
      c4) c5).mono_cost ?_
    cert_bd⟩

/-- The middle part of the step of `lem:basis`. -/
@[blueprint "aux:certified-common-basis-step-mid"
  (statement := /-- \emph{The step of the prefix-basis induction, middle part.} Under the
    hypotheses of the abstract step (lines of the previous level of cost $\le W$), there are
    absolute constants $C,K$ with
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\Bigl(\Bigl(\sum\bigl((\underline{P'_{ii''}}\cdot T_{i''})\cdot
      \underline{P_{i''i'}}\bigr)_{i''\in l}\Bigr)\cdot V_{i'}\Bigr)_{i'\in l}
      =\sum\bigl((\underline{P'_{ii''}}\cdot T_{i''})\cdot(\underline\Delta\cdot V_{i''})
      \bigr)_{i''\in l}:$$
    a linear combination of linear combinations (backwards) and the lines $i''$ of the
    previous level (backwards). -/)]
theorem basis_step_mid : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} (H : Set (Judgement V))
    (c : ℕ) (l : List ι) (Δ : ℤ) (P P' : ι → ι → ℤ) (Vx T : ι → Expr V) (W : ℕ),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (T i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    ∀ i, Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq
      (.sum (l.map fun i' => .mul (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i')))) (Vx i')))
      (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i''))))]) := by
  obtain ⟨C₃, K₃, hG1⟩ := sum_mul_sum_assoc.{u, v, v}
  exact ⟨_, _, fun {V ι} H c l Δ P P' Vx T W hW hc hl hΔ hP hP' hV hT hdV hdT hI i => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ 2 * W + 3 := by simp
    have hW2 : 1 ≤ 2 * W + 3 := by omega
    have hc' : 1 + 5 ≤ c := by omega
    have hsV : ∀ i, (Vx i).size ≤ 2 * W + 3 := fun i => (hV i).trans (by omega)
    /- `∑ (∑ (P'_{ii''} · T_{i''}) · P_{i''i'}) · V_{i'}
      = ∑ (P'_{ii''} · T_{i''}) · ∑ P_{i''i'} · V_{i'}` -/
    have c6 := Derives.eq_symm (hG1 H c 1 [] l l (fun i'' => .mul (.const (P' i i'')) (T i''))
      (fun i'' i' => .const (P i'' i')) Vx (2 * W + 3) hW2 hc' hΓ hΓW (by omega) (by omega)
      (fun i'' => by have := hP' i i''; have := hT i''; simp only [Expr.size]; omega)
      (fun i'' i' => size_const_le (hP i'' i')) hsV (fun i'' => by cert_od)
      (fun i'' i' => by cert_od) hdV)
    /- `= ∑ (P'_{ii''} · T_{i''}) · (Δ · V_{i''})` -/
    have c7 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun i'' => .mul (.mul (.const (P' i i'')) (T i''))
        (.sum (l.map fun i' => .mul (.const (P i'' i')) (Vx i'))))
      (fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i''))) _
      (fun i'' _ => Derives.congr_mul
        (Derives.eq_refl (H := H) (.mul (.const (P' i i'')) (T i'')) hΓ (by cert_od))
        (Derives.eq_symm (hI i'')) (by cert_od))
      hΓ (by cert_od)
    refine (Derives.eq_trans c6 c7).mono_cost ?_
    cert_bd⟩

/-- The right part of the step of `lem:basis`. -/
@[blueprint "aux:certified-common-basis-step-right"
  (statement := /-- \emph{The step of the prefix-basis induction, right part.} Under the
    hypotheses of the abstract step (recurrences $V'_i=V_i\cdot T_i$ of cost $\le W$), there
    are absolute constants $C,K$ with
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\bigl((\underline{P'_{ii''}}\cdot T_{i''})\cdot(\underline\Delta\cdot V_{i''})
      \bigr)_{i''\in l}
      =\underline\Delta\cdot\sum\bigl(\underline{P'_{ii''}}\cdot V'_{i''}\bigr)_{i''\in l}:$$
    the rearrangement of four factors, the recurrence (backwards), and the common factor
    $\underline\Delta$. -/)]
theorem basis_step_right : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} (H : Set (Judgement V))
    (c : ℕ) (l : List ι) (Δ : ℤ) (P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (W : ℕ),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W →
    (∀ i i', (P' i i').natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
    ∀ i, Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq
      (.sum (l.map fun i'' =>
        .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i''))))
      (.mul (.const Δ) (.sum (l.map fun i'' => .mul (.const (P' i i'')) (Vx' i''))))]) := by
  obtain ⟨C₁, K₁, hrot⟩ := mul_rot.{u}
  exact ⟨_, _, fun {V ι} H c l Δ P' Vx Vx' T W hW hc hl hΔ hP' hV hV' hT hdV hdV' hdT hA
      i => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ 2 * W + 3 := by simp
    have hW2 : 1 ≤ 2 * W + 3 := by omega
    have hc' : 1 + 5 ≤ c := by omega
    have hdT1 : ∀ i, (T i).opDepth ≤ 1 := fun i => (hdT i).trans (by omega)
    have hsV : ∀ i, (Vx i).size ≤ 2 * W + 3 := fun i => (hV i).trans (by omega)
    have hsT : ∀ i, (T i).size ≤ 2 * W + 3 := fun i => (hT i).trans (by omega)
    /- `∑ (P'_{ii''} · T_{i''}) · (Δ · V_{i''}) = ∑ Δ · (P'_{ii''} · (V_{i''} · T_{i''}))` -/
    have c8 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.mul (.const Δ) (Vx i'')))
      (fun i'' => .mul (.const Δ) (.mul (.const (P' i i'')) (.mul (Vx i'') (T i'')))) _
      (fun i'' _ => Derives.eq_symm (hrot H c 1 [] (.const Δ) (.const (P' i i'')) (Vx i'')
        (T i'') (2 * W + 3) hW2 hc' hΓ hΓW (size_const_le hΔ) (size_const_le (hP' i i''))
        (hsV i'') (hsT i'') (by cert_od) (by cert_od) (hdV i'') (hdT1 i'')))
      hΓ (by cert_od)
    /- `= ∑ Δ · (P'_{ii''} · V'_{i''})` -/
    have c9 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun i'' => .mul (.const Δ) (.mul (.const (P' i i'')) (.mul (Vx i'') (T i''))))
      (fun i'' => .mul (.const Δ) (.mul (.const (P' i i'')) (Vx' i''))) _
      (fun i'' _ => Derives.congr_mul (Derives.eq_refl (H := H) (.const Δ) hΓ (by cert_od))
        (Derives.congr_mul (Derives.eq_refl (H := H) (.const (P' i i'')) hΓ (by cert_od))
          (Derives.eq_symm (hA i'')) (by cert_od)) (by cert_od))
      hΓ (by cert_od)
    /- `= Δ · ∑ P'_{ii''} · V'_{i''}` -/
    have c10 := Derives.sum_const_mul (H := H) (c := c) (Γ := []) l (.const Δ)
      (fun i'' => .mul (.const (P' i i'')) (Vx' i'')) hΓ (by cert_od)
    refine (Derives.eq_trans (Derives.eq_trans c8 c9) c10).mono_cost ?_
    cert_bd⟩

/-- One step of the induction of `lem:basis`, for abstract expressions. -/
@[blueprint "aux:certified-common-basis-step"
  (statement := /-- \textbf{One step of the prefix-basis induction} (abstract form). There
    are absolute constants $C,K$ with the following property. Let $l$ be a list of indices,
    $\Delta\ne0$ and $\Delta'$ integers, $P$, $P'$ integer matrices, and $V_i$, $V'_i$, $T_i$
    expressions of operation depth $\le1$, $\le1$, $0$. Let $c\ge6$ and let $W\ge1$ be a
    budget for the length of $l$, the numbers of binary digits of the constants and the sizes
    of the expressions. Assume derivations of cost $\le W$ (from $\mathcal H$, at operation
    depth $c$) of
    \begin{enumerate}
    \item the recurrences $\Rightarrow V'_i=V_i\cdot T_i$;
    \item the lines of the previous level
      $\Rightarrow\underline\Delta\cdot V_i=\sum\bigl(\underline{P_{ii'}}\cdot V_{i'}
      \bigr)_{i'\in l}$;
    \item the local identities $\Rightarrow(\underline{\Delta'}\cdot T_i)\cdot
      \underline{P_{ii'}}=\sum\bigl((\underline{P'_{ii''}}\cdot T_{i''})\cdot
      \underline{P_{i''i'}}\bigr)_{i''\in l}$.
    \end{enumerate}
    Then for every $i$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow\underline{\Delta'}\cdot V'_i
      =\sum\bigl(\underline{P'_{ii''}}\cdot V'_{i''}\bigr)_{i''\in l}.$$
    Derivation: $\underline\Delta\cdot(\underline{\Delta'}\cdot V'_i)
    =(\underline{\Delta'}\cdot T_i)\cdot(\underline\Delta\cdot V_i)
    =\sum_{i'}((\underline{\Delta'}\cdot T_i)\cdot\underline{P_{ii'}})\cdot V_{i'}
    =\sum_{i'}\bigl(\sum_{i''}(\underline{P'_{ii''}}\cdot T_{i''})\cdot
    \underline{P_{i''i'}}\bigr)\cdot V_{i'}
    =\sum_{i''}(\underline{P'_{ii''}}\cdot T_{i''})\cdot(\underline\Delta\cdot V_{i''})
    =\underline\Delta\cdot\sum_{i''}\underline{P'_{ii''}}\cdot V'_{i''}$, and one cancellation
    of $\Delta\ne0$. All lines have operation depth $\le6$. (Paper, proof of
    \texttt{lem:basis}: the induction step $\Delta_{j+1}D_jB_j=B_{j+1}M_{j+1}D_jB_j$ applied
    to $\Delta_jv_j=B_jM_jv_j$; here with $P=B_jM_j$.) -/)]
theorem basis_step : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} (H : Set (Judgement V)) (c : ℕ)
    (l : List ι) (Δ Δ' : ℤ) (P P' : ι → ι → ℤ) (Vx Vx' T : ι → Expr V) (W : ℕ),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → Δ'.natAbs.size ≤ W →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i i', (P' i i').natAbs.size ≤ W) →
    (∀ i, (Vx i).size ≤ W) → (∀ i, (Vx' i).size ≤ W) → (∀ i, (T i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → (∀ i, (Vx' i).opDepth ≤ 1) → (∀ i, (T i).opDepth ≤ 0) →
    Δ ≠ 0 →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (Vx' i) (.mul (Vx i) (T i))])) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    (∀ i i', Derives H c W ([] ⟹ᶜ [.eq (.mul (.mul (.const Δ') (T i)) (.const (P i i')))
      (.sum (l.map fun i'' => .mul (.mul (.const (P' i i'')) (T i'')) (.const (P i'' i'))))])) →
    ∀ i, Derives H c (C * W ^ K) ([] ⟹ᶜ [.eq (.mul (.const Δ') (Vx' i))
      (.sum (l.map fun i'' => .mul (.const (P' i i'')) (Vx' i'')))]) := by
  obtain ⟨C₁, K₁, hleft⟩ := basis_step_left.{u, v}
  obtain ⟨C₂, K₂, hmid⟩ := basis_step_mid.{u, v}
  obtain ⟨C₃, K₃, hright⟩ := basis_step_right.{u, v}
  exact ⟨_, _, fun {V ι} H c l Δ Δ' P P' Vx Vx' T W hW hc hl hΔ hΔ' hP hP' hV hV' hT hdV hdV'
      hdT hΔ0 hA hI hTT i => by
    have e1 := hleft H c l Δ Δ' P P' Vx Vx' T W hW hc hl hΔ hΔ' hP hP' hV hV' hT hdV hdV' hdT
      hA hI hTT i
    have e2 := hmid H c l Δ P P' Vx T W hW hc hl hΔ hP hP' hV hT hdV hdT hI i
    have e3 := hright H c l Δ P' Vx Vx' T W hW hc hl hΔ hP' hV hV' hT hdV hdV' hdT hA i
    /- cancellation of `Δ ≠ 0` -/
    refine (Derives.eq_of_const_mul_eq hΔ0 (Derives.eq_trans (Derives.eq_trans e1 e2) e3)
      (by cert_od)).mono_cost ?_
    cert_bd⟩

/-- The zero test of `thm:common`, for abstract expressions. -/
@[blueprint "aux:certified-common-zero"
  (statement := /-- \textbf{The zero test} (abstract form). There are absolute constants
    $C,K$ with the following property. Let $l$ be a list of indices, $\Delta\ne0$ an integer,
    $u$ an integer vector and $P$ an integer matrix with $\sum_{i\in l}u_iP_{ii'}=0$ for all
    $i'$, and $V_i$ expressions of operation depth $\le1$. Let $c\ge6$ and let $W\ge1$ be a
    budget for the length of $l$, the numbers of binary digits of the constants and the sizes
    of the $V_i$. From derivations of cost $\le W$ of the lines
    $\Rightarrow\underline\Delta\cdot V_i=\sum\bigl(\underline{P_{ii'}}\cdot V_{i'}
    \bigr)_{i'\in l}$:
    $$\mathsf{Cert}[c,\ C\,W^K]\vdash_{\mathcal H}\ \Rightarrow
      \sum\bigl(\underline{u_i}\cdot V_i\bigr)_{i\in l}=\underline0 .$$
    Derivation: $\underline\Delta\cdot\sum_i\underline{u_i}\cdot V_i
    =\sum_i\underline{u_i}\cdot(\underline\Delta\cdot V_i)
    =\sum_i\underline{u_i}\cdot\sum_{i'}\underline{P_{ii'}}\cdot V_{i'}
    =\sum_{i'}\underline0\cdot V_{i'}=\underline0$, and one cancellation of $\Delta\ne0$.
    (Paper, proof of \texttt{thm:common}: $\Delta_Lf=(u^TB_L)(M_Lv_L)$, $u^TB_L=0$, ``cancel
    the nonzero $\Delta_L$''.) -/)]
theorem common_zero : ∃ C K : ℕ, ∀ {V : Type u} {ι : Type v} (H : Set (Judgement V)) (c : ℕ)
    (l : List ι) (Δ : ℤ) (u : ι → ℤ) (P : ι → ι → ℤ) (Vx : ι → Expr V) (W : ℕ),
    1 ≤ W → 6 ≤ c → l.length ≤ W → Δ.natAbs.size ≤ W → (∀ i, (u i).natAbs.size ≤ W) →
    (∀ i i', (P i i').natAbs.size ≤ W) → (∀ i, (Vx i).size ≤ W) →
    (∀ i, (Vx i).opDepth ≤ 1) → Δ ≠ 0 → (∀ i', (l.map fun i => u i * P i i').sum = 0) →
    (∀ i, Derives H c W ([] ⟹ᶜ [.eq (.mul (.const Δ) (Vx i))
      (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))])) →
    Derives H c (C * W ^ K)
      ([] ⟹ᶜ [.eq (.sum (l.map fun i => .mul (.const (u i)) (Vx i))) (.const 0)]) := by
  obtain ⟨C₁, K₁, hcomm⟩ := mul_left_comm'.{u}
  obtain ⟨C₂, K₂, hcomp⟩ := lincomb_comp.{u, v, v}
  exact ⟨_, _, fun {V ι} H c l Δ u P Vx W hW hc hl hΔ hu hP hV hdV hΔ0 huP hI => by
    have hΓ : Atom.depthList ([] : List (Atom V)) ≤ c := Example.depthList_nil_le c
    have hΓW : Atom.sizeList ([] : List (Atom V)) ≤ W + 2 := by simp
    have hΓW' : Atom.sizeList ([] : List (Atom V)) ≤ W := by simp
    have hW2 : 1 ≤ W + 2 := by omega
    have hc' : 1 + 5 ≤ c := by omega
    have hsc : ∀ z : ℤ, z.natAbs.size ≤ W → (Expr.const z : Expr V).size ≤ W + 2 :=
      fun z hz => by simp only [Expr.size]; omega
    /- `Δ · ∑ uᵢ · Vᵢ = ∑ Δ · (uᵢ · Vᵢ)` -/
    have d1 := Derives.eq_symm (Derives.sum_const_mul (H := H) (c := c) (Γ := []) l
      (.const Δ) (fun i => .mul (.const (u i)) (Vx i)) hΓ (by cert_od))
    /- `= ∑ uᵢ · ∑ P_{ii'} · V_{i'}` -/
    have d2 := Derives.congr_sum_map (H := H) (c := c) (Γ := []) l
      (fun i => .mul (.const Δ) (.mul (.const (u i)) (Vx i)))
      (fun i => .mul (.const (u i)) (.sum (l.map fun i' => .mul (.const (P i i')) (Vx i')))) _
      (fun i _ => Derives.eq_trans
        (hcomm H c 1 [] (.const Δ) (.const (u i)) (Vx i) (W + 2) hW2 hc' hΓ hΓW (hsc Δ hΔ)
          (hsc _ (hu i)) ((hV i).trans (by omega)) (by cert_od) (by cert_od) (hdV i))
        (Derives.congr_mul (Derives.eq_refl (H := H) (.const (u i)) hΓ (by cert_od)) (hI i)
          (by cert_od)))
      hΓ (by cert_od)
    /- `= ∑ 0 · V_{i'}` -/
    have d3 := hcomp H c 1 [] l l u P Vx (fun _ => 0) W hW hc' hΓ hΓW' hl hl hu hP
      (fun _ => by simp) hV hdV huP
    /- `= 0` -/
    have d4 := Derives.sum_zero (H := H) (c := c) (Γ := []) l
      (fun k => .mul (.const 0) (Vx k)) _
      (fun k _ => Derives.zero_mul (H := H) (c := c) (Γ := []) (Vx k) hΓ (by cert_od))
      hΓ (by cert_od)
    have dtot := Derives.eq_trans (Derives.eq_trans (Derives.eq_trans d1 d2) d3) d4
    /- cancellation of `Δ ≠ 0` -/
    refine (Derives.eq_zero_of_const_mul hΔ0 dtot).mono_cost ?_
    cert_bd⟩

end Lin

end Certified

end TC0SubExp
