import TC0SubExp.Uniform.Cert.Derived
import TC0SubExp.Cert.Lists

/-!
# The rules for sums and products over lists with their lists named (stage U5, part L)

Every producing statement of `Cert/Lists.lean` as a pack `L.X.pack` whose witness is the
generator `L.X.gen` of a list of flat first-order steps, and whose property is the library's
statement with `Derives` replaced by `LRealizes`; the realized statement is `LRealizes.X`
(`Lists.LRealizes.X` for a rule of the namespace `Lists`), and the library's statement is
recovered from it (`example : type_of% @Derives.X`).

Names: `Derives.x_y` ↦ `LRealizes.x_y` with generator `L.xY.gen`; `Lists.x_y` ↦
`Lists.LRealizes.x_y` with generator `Lists.L.xY.gen`; `Example.x_y` (the three rules of
`Cert/Examples.lean` that this file uses) ↦ `Example.LRealizes.x_y`, `Example.L.xY.gen`.

* A rule stated for a kind `k` has a generator defined by cases on `k` when the library's
  proof splits on `k`, and otherwise the generator of the library's proof for a variable `k`.
* Inductions on a list (`big_append`, `big_insert`, `big_perm`, `big_flatten`,
  `Example.mul_sum`): the generator first, by a recursion on the reversed list; the realized
  statement by the library's induction.
* `big_perm`: the library's proof splits the second list at an occurrence of the last entry of
  the first one (a choice). The generator splits at the first entry whose first-order form is
  that of the last entry (a decidable test), and the induction is run on the lists of the
  *normal forms* `toExpr (ofExpr e)`, for which equal first-order forms are equal expressions;
  the realized statement for the given lists follows since their judgements have the same
  first-order form (`LRealizes.of_ofJ_eq`).
-/

/-- The simp set of the generators that a certificate unfolds by name (`lcertL`, in
`Uniform/Cert/ListsACert.lean`): the non-recursive generators and their packs. -/
register_simp_attr lcert_unfold

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

universe u

/-! ### Normal forms and the transfer along first-order forms -/

section Normal

variable {V : Type u}

/-- The normal form of an expression: the expression of its first-order form (every table
read only on the lists of the right length). -/
@[blueprint "uni:lists-nf"
  (statement := /-- The \emph{normal form} of an expression of the certified calculus is the
    translation of its first-order form. Two normal forms with the same first-order form are
    equal. -/)]
def nf (e : Expr V) : Expr V := (ofExpr e).toExpr

theorem ofExpr_toExpr_ofExpr (e : Expr V) : ofExpr (ofExpr e).toExpr = ofExpr e := by
  induction e with
  | const c => rfl
  | tab xs f =>
    simp only [ofExpr, FExpr.toExpr, tabulate]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    exact tabFun_tabulate (Cert.mem_assignments.1 ha)
  | neg a ih => simp only [ofExpr, FExpr.toExpr, ih]
  | add a b iha ihb => simp only [ofExpr, FExpr.toExpr, iha, ihb]
  | mul a b iha ihb => simp only [ofExpr, FExpr.toExpr, iha, ihb]
  | sum es ih =>
    simp only [ofExpr, FExpr.toExpr, ofExprList_eq_map, FExpr.toExprList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he
  | prod es ih =>
    simp only [ofExpr, FExpr.toExpr, ofExprList_eq_map, FExpr.toExprList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun e he => ih e he

theorem ofExpr_nf (e : Expr V) : ofExpr (nf e) = ofExpr e := ofExpr_toExpr_ofExpr e

theorem nf_nf (e : Expr V) : nf (nf e) = nf e := by
  rw [nf, ofExpr_nf]
  rfl

theorem eq_of_ofExpr_eq_nf {x z : Expr V} (hx : nf x = x) (hz : nf z = z)
    (h : ofExpr x = ofExpr z) : x = z := by
  rw [← hx, ← hz, nf, nf, h]

theorem size_nf (e : Expr V) : (nf e).size = e.size := by
  rw [nf, FExpr.size_toExpr, size_ofExpr]

theorem opDepth_nf (e : Expr V) : (nf e).opDepth = e.opDepth := by
  rw [nf, FExpr.opDepth_toExpr, opDepth_ofExpr]

theorem sizeList_map_nf (es : List (Expr V)) : sizeList (es.map nf) = sizeList es := by
  rw [sizeList_eq_sum, sizeList_eq_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e _ => size_nf e)

theorem opDepthList_map_nf (es : List (Expr V)) :
    opDepthList (es.map nf) = opDepthList es := by
  refine le_antisymm (opDepthList_le_iff.2 fun e he => ?_) (opDepthList_le_iff.2 fun e he => ?_)
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    rw [opDepth_nf]
    exact opDepthList_le_iff.1 le_rfl e' he'
  · rw [← opDepth_nf]
    exact opDepthList_le_iff.1 le_rfl _ (List.mem_map_of_mem he)

theorem ofExpr_big_map_nf (k : Lists.Kind) (es : List (Expr V)) :
    ofExpr (k.big (es.map nf)) = ofExpr (k.big es) := by
  cases k <;> simp only [Lists.Kind.big, ofExpr, ofExprList_eq_map, List.map_map,
    Function.comp_def, ofExpr_nf]

variable [DecidableEq V]

/-- A list that realizes a judgement with the same first-order form realizes every derivable
judgement with that form. -/
@[blueprint "uni:lrealizes-of-ofj-eq"
  (statement := /-- If $\pi$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J'$,
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$, and $J$, $J'$ have the same first-order form,
    then $\pi$ realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H}J$. -/)]
theorem LRealizes.of_ofJ_eq {π : List (FStep V)} {H : Set (Judgement V)} {c s : ℕ}
    {J J' : Judgement V} (h : LRealizes π H c s J') (hd : Derives H c s J)
    (e : ofJ J' = ofJ J) : LRealizes π H c s J := by
  refine ⟨hd, h.2.1, e ▸ h.2.2.1, h.2.2.2.1, ?_⟩
  rw [← weight_ofJ J, ← e, weight_ofJ]
  exact h.2.2.2.2

end Normal

/-! ### Weakening and closed evaluation -/

namespace Lists

variable {V : Type u} [DecidableEq V]

namespace L

/-- `Cert.Lists.weaken`. -/
def weaken.pack (Γ Δ : List (Atom V)) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s ([] ⟹ᶜ Δ) → Atom.depthList Γ ≤ c →
      LRealizes ρ H c (s + (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ)} :=
  ⟨_, fun h hΓ =>
    LRealizes.struct h (List.nil_subset Γ) (List.Subset.refl Δ)
      (Judgement.depth_le_iff.2
        ⟨Atom.depthList_le_iff.1 hΓ, (Judgement.depth_le_iff.1 h.depth_le).2⟩)⟩

/-- The generator of `weaken`. -/
def weaken.gen (Γ Δ : List (Atom V)) (π : List (FStep V)) : List (FStep V) :=
  (weaken.pack Γ Δ π).1

end L

@[blueprint "uni:lists-weaken"
  (statement := /-- \emph{Weakening, with the list named.} If $\pi$ realizes
    $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\ \Rightarrow\Delta$ and the atoms of $\Gamma$ have
    operation depth $\le c$, the generator of the weakening realizes
    $\mathsf{Cert}[c,\ s+\mathrm{wt}(\Gamma\Rightarrow\Delta)]\vdash_{\mathcal H}
    \Gamma\Rightarrow\Delta$. -/)]
theorem LRealizes.weaken {H : Set (Judgement V)} {c s : ℕ} {Γ Δ : List (Atom V)}
    {π : List (FStep V)} (h : LRealizes π H c s ([] ⟹ᶜ Δ)) (hΓ : Atom.depthList Γ ≤ c) :
    LRealizes (L.weaken.gen Γ Δ π) H c (s + (Γ ⟹ᶜ Δ).weight) (Γ ⟹ᶜ Δ) :=
  (L.weaken.pack Γ Δ π).2 h hΓ

end Lists

section Closed

variable {V : Type u} [DecidableEq V]

namespace L

/-- `Cert.Derives.closed_eq`. -/
def closedEq.pack (Γ : List (Atom V)) (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, a.vars = [] → b.vars = [] →
      (∀ σ : V → Bool, a.eval σ = b.eval σ) → Atom.depthList Γ ≤ c →
      max a.opDepth b.opDepth ≤ c →
      LRealizes ρ H c (2 * (a.size + b.size) + Atom.sizeList Γ + 4) (Γ ⟹ᶜ [.eq a b])} :=
  ⟨_, fun {H c} ha hb hval hΓ hc => by
    have h := LRealizes.tt_eq (H := H) (c := c) [] a b (by simp [ha]) (by simp [hb]) hval hc
    refine (Lists.LRealizes.weaken h hΓ).mono_cost ?_
    simp only [List.length_nil, pow_zero, one_mul, Judgement.weight_mk, Atom.sizeList_cons,
      Atom.sizeList_nil, Atom.size]
    omega⟩

/-- The generator of `closed_eq`. -/
def closedEq.gen (Γ : List (Atom V)) (a b : Expr V) : List (FStep V) := (closedEq.pack Γ a b).1

end L

@[blueprint "uni:lrealizes-closed-eq"
  (statement := /-- \emph{Closed evaluation, with the list named}: under the hypotheses and
    with the cost of the library's rule, the generator (one truth-table axiom on no variables
    and a weakening) realizes $\Gamma\Rightarrow a=b$. -/)]
theorem LRealizes.closed_eq {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (a b : Expr V)
    (ha : a.vars = []) (hb : b.vars = []) (hval : ∀ σ : V → Bool, a.eval σ = b.eval σ)
    (hΓ : Atom.depthList Γ ≤ c) (hc : max a.opDepth b.opDepth ≤ c) :
    LRealizes (L.closedEq.gen Γ a b) H c (2 * (a.size + b.size) + Atom.sizeList Γ + 4)
      (Γ ⟹ᶜ [.eq a b]) :=
  (L.closedEq.pack Γ a b).2 ha hb hval hΓ hc

namespace L

/-- `Cert.Derives.closed_eval`: the closed evaluation at the constant of the value. -/
def closedEval.pack (Γ : List (Atom V)) (a : Expr V) (σ₀ : V → Bool) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, a.vars = [] →
      Atom.depthList Γ ≤ c → a.opDepth ≤ c →
      LRealizes ρ H c (2 * (a.size + (const (a.eval σ₀) : Expr V).size) + Atom.sizeList Γ + 4)
        (Γ ⟹ᶜ [.eq a (const (a.eval σ₀))])} :=
  ⟨_, fun {H c} ha hΓ hc =>
    LRealizes.closed_eq a (const (a.eval σ₀)) ha rfl
      (fun σ => Lists.eval_eq_of_vars_eq_nil σ σ₀ a ha) hΓ (by simp [opDepth, hc])⟩

/-- The generator of `closed_eval`. -/
def closedEval.gen (Γ : List (Atom V)) (a : Expr V) (σ₀ : V → Bool) : List (FStep V) :=
  (closedEval.pack Γ a σ₀).1

end L

@[blueprint "uni:lrealizes-closed-eval"
  (statement := /-- \emph{A closed expression equals the constant of its value, with the list
    named}, under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.closed_eval {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (a : Expr V)
    (ha : a.vars = []) (σ₀ : V → Bool) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth ≤ c) :
    LRealizes (L.closedEval.gen Γ a σ₀) H c
      (2 * (a.size + (const (a.eval σ₀) : Expr V).size) + Atom.sizeList Γ + 4)
      (Γ ⟹ᶜ [.eq a (const (a.eval σ₀))]) :=
  (L.closedEval.pack Γ a σ₀).2 ha hΓ hc

namespace L

/-- `Cert.Derives.tab_const`. -/
def tabConst.pack (Γ : List (Atom V)) (xs : List V) (f : List Bool → ℤ) (k : ℤ) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      (∀ a : List Bool, a.length = xs.length → f a = k) → Atom.depthList Γ ≤ c →
      LRealizes ρ H c
        ((2 ^ xs.length + 1) * ((tab xs f).size + (const k : Expr V).size + 2) +
          Atom.sizeList Γ)
        (Γ ⟹ᶜ [.eq (tab xs f) (const k)])} :=
  ⟨_, fun {H c} hf hΓ => by
    have h := LRealizes.tt_eq (H := H) (c := c) xs (tab xs f) (const k) (by simp [vars])
      (by simp [vars]) (fun σ => by simp only [eval]; exact hf _ (by simp)) (by simp [opDepth])
    refine (Lists.LRealizes.weaken h hΓ).mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size]
    have h1 : (2 ^ xs.length + 1) * ((tab xs f).size + (const k : Expr V).size + 2) =
        2 ^ xs.length * ((tab xs f).size + (const k : Expr V).size + 2) +
          ((tab xs f).size + (const k : Expr V).size + 2) := by ring
    omega⟩

/-- The generator of `tab_const`. -/
def tabConst.gen (Γ : List (Atom V)) (xs : List V) (f : List Bool → ℤ) (k : ℤ) :
    List (FStep V) :=
  (tabConst.pack Γ xs f k).1

end L

@[blueprint "uni:lrealizes-tab-const"
  (statement := /-- \emph{Constant tables, with the list named}, under the hypotheses and with
    the cost of the library's rule. -/)]
theorem LRealizes.tab_const {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (xs : List V)
    (f : List Bool → ℤ) (k : ℤ) (hf : ∀ a : List Bool, a.length = xs.length → f a = k)
    (hΓ : Atom.depthList Γ ≤ c) :
    LRealizes (L.tabConst.gen Γ xs f k) H c
      ((2 ^ xs.length + 1) * ((tab xs f).size + (const k : Expr V).size + 2) + Atom.sizeList Γ)
      (Γ ⟹ᶜ [.eq (tab xs f) (const k)]) :=
  (L.tabConst.pack Γ xs f k).2 hf hΓ

end Closed

/-- Closes side goals on operation depths (the macro of `Cert/Lists.lean`). -/
local macro "depth_tac" : tactic =>
  `(tactic| ((try simp only [Atom.depthList, Atom.depth, Expr.opDepth, Expr.opDepthList,
      Expr.opDepthList_append, Lists.Kind.opDepth_op, Lists.Kind.opDepth_big, List.map_append,
      List.map_cons, List.map_nil] at *); omega))

/-- Closes side goals on costs that are linear in the sizes (the macro of `Cert/Lists.lean`). -/
local macro "cost_tac" : tactic =>
  `(tactic| ((try simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil,
      Atom.size, Expr.size, Expr.sizeList, Expr.sizeList_append, Lists.Kind.size_op,
      Lists.Kind.size_big, List.length_append, List.length_cons, List.length_nil,
      List.map_append, List.map_cons, List.map_nil, Int.natAbs_zero,
      Nat.size_zero] at *); omega))

namespace Lists

variable {V : Type u} [DecidableEq V]

section Rules

/-! ### The axioms of a kind -/

namespace L

/-- `Cert.Lists.congr_op`: by cases on the kind. -/
def congrOp.pack : (k : Kind) → (Γ : List (Atom V)) → (a a' b b' : Expr V) →
    (π₁ π₂ : List (FStep V)) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s₁ s₂ : ℕ},
      LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a a']) → LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b b']) →
      max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c →
      LRealizes ρ H c
        (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
        (Γ ⟹ᶜ [.eq (k.op a b) (k.op a' b')])}
  | .plus, _, _, _, _, _, _, _ => ⟨_, fun h₁ h₂ hc => LRealizes.congr_add h₁ h₂ hc⟩
  | .times, _, _, _, _, _, _, _ => ⟨_, fun h₁ h₂ hc => LRealizes.congr_mul h₁ h₂ hc⟩

/-- The generator of `congr_op`. -/
def congrOp.gen (k : Kind) (Γ : List (Atom V)) (a a' b b' : Expr V) (π₁ π₂ : List (FStep V)) :
    List (FStep V) :=
  (congrOp.pack k Γ a a' b b' π₁ π₂).1

end L

@[blueprint "uni:lists-congr-op"
  (statement := /-- \emph{Congruence of $\odot_k$, with the list named}, under the hypotheses
    and with the cost of the library's rule. -/)]
theorem LRealizes.congr_op {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    {s₁ s₂ : ℕ} {a a' b b' : Expr V} {π₁ π₂ : List (FStep V)}
    (h₁ : LRealizes π₁ H c s₁ (Γ ⟹ᶜ [.eq a a'])) (h₂ : LRealizes π₂ H c s₂ (Γ ⟹ᶜ [.eq b b']))
    (hc : max (max a.opDepth a'.opDepth) (max b.opDepth b'.opDepth) + 1 ≤ c) :
    LRealizes (L.congrOp.gen k Γ a a' b b' π₁ π₂) H c
      (s₁ + s₂ + 12 * (a.size + a'.size + b.size + b'.size) + 6 * Atom.sizeList Γ + 36)
      (Γ ⟹ᶜ [.eq (k.op a b) (k.op a' b')]) :=
  (L.congrOp.pack k Γ a a' b b' π₁ π₂).2 h₁ h₂ hc

namespace L

/-- `Cert.Lists.congr_big_map`: by cases on the kind. -/
def congrBigMap.pack {ι : Type*} : (k : Kind) → (Γ : List (Atom V)) → (l : List ι) →
    (a b : ι → Expr V) → (π : ι → List (FStep V)) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ} (t : ι → ℕ),
      (∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)])) →
      Atom.depthList Γ ≤ c →
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c →
      LRealizes ρ H c ((l.map t).sum + (2 * l.length + 2) *
          (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
        (Γ ⟹ᶜ [.eq (k.big (l.map a)) (k.big (l.map b))])}
  | .plus, _, l, a, b, π => ⟨_, fun t h hΓ hc => LRealizes.congr_sum_map l a b π t h hΓ hc⟩
  | .times, _, l, a, b, π => ⟨_, fun t h hΓ hc => LRealizes.congr_prod_map l a b π t h hΓ hc⟩

/-- The generator of `congr_big_map`. -/
def congrBigMap.gen {ι : Type*} (k : Kind) (Γ : List (Atom V)) (l : List ι) (a b : ι → Expr V)
    (π : ι → List (FStep V)) : List (FStep V) :=
  (congrBigMap.pack k Γ l a b π).1

end L

@[blueprint "uni:lists-congr-big"
  (statement := /-- \emph{Congruence of $\bigodot_k$, with the lists named.} If $\pi_j$
    realizes $\mathsf{Cert}[c,t_j]\vdash\Gamma\Rightarrow a_j=b_j$ for every $j\in l$, then,
    under the hypotheses and with the cost of the library's rule, the generator realizes
    $\Gamma\Rightarrow\bigodot_k(a_j)_{j\in l}=\bigodot_k(b_j)_{j\in l}$. -/)]
theorem LRealizes.congr_big_map {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    {ι : Type*} (l : List ι) (a b : ι → Expr V) (π : ι → List (FStep V)) (t : ι → ℕ)
    (h : ∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (b j)]))
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    LRealizes (L.congrBigMap.gen k Γ l a b π) H c ((l.map t).sum + (2 * l.length + 2) *
        (2 * (sizeList (l.map a) + sizeList (l.map b)) + Atom.sizeList Γ + l.length + 4))
      (Γ ⟹ᶜ [.eq (k.big (l.map a)) (k.big (l.map b))]) :=
  (L.congrBigMap.pack k Γ l a b π).2 t h hΓ hc

namespace L

/-- `Cert.Lists.op_comm`: by cases on the kind. -/
def opComm.pack : (k : Kind) → (Γ : List (Atom V)) → (a b : Expr V) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      max a.opDepth b.opDepth + 1 ≤ c →
      LRealizes ρ H c (4 * (a.size + b.size) + 2 * Atom.sizeList Γ + 8)
        (Γ ⟹ᶜ [.eq (k.op a b) (k.op b a)])}
  | .plus, Γ, a, b => ⟨_, fun {H c} hΓ hc =>
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addComm a b) rfl rfl hΓ
        (by depth_tac)).mono_cost (by cost_tac)⟩
  | .times, Γ, a, b => ⟨_, fun {H c} hΓ hc =>
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm a b) rfl rfl hΓ
        (by depth_tac)).mono_cost (by cost_tac)⟩

/-- The generator of `op_comm`. -/
def opComm.gen (k : Kind) (Γ : List (Atom V)) (a b : Expr V) : List (FStep V) :=
  (opComm.pack k Γ a b).1

end L

@[blueprint "uni:lists-op-comm"
  (statement := /-- \emph{Commutativity of $\odot_k$, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.op_comm {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : max a.opDepth b.opDepth + 1 ≤ c) :
    LRealizes (L.opComm.gen k Γ a b) H c (4 * (a.size + b.size) + 2 * Atom.sizeList Γ + 8)
      (Γ ⟹ᶜ [.eq (k.op a b) (k.op b a)]) :=
  (L.opComm.pack k Γ a b).2 hΓ hc

namespace L

/-- `Cert.Lists.op_assoc`: by cases on the kind. -/
def opAssoc.pack : (k : Kind) → (Γ : List (Atom V)) → (a b d : Expr V) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      max (max a.opDepth b.opDepth) d.opDepth + 2 ≤ c →
      LRealizes ρ H c (4 * (a.size + b.size + d.size) + 2 * Atom.sizeList Γ + 12)
        (Γ ⟹ᶜ [.eq (k.op (k.op a b) d) (k.op a (k.op b d))])}
  | .plus, Γ, a, b, d => ⟨_, fun {H c} hΓ hc =>
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc a b d) rfl rfl hΓ
        (by depth_tac)).mono_cost (by cost_tac)⟩
  | .times, Γ, a, b, d => ⟨_, fun {H c} hΓ hc =>
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAssoc a b d) rfl rfl hΓ
        (by depth_tac)).mono_cost (by cost_tac)⟩

/-- The generator of `op_assoc`. -/
def opAssoc.gen (k : Kind) (Γ : List (Atom V)) (a b d : Expr V) : List (FStep V) :=
  (opAssoc.pack k Γ a b d).1

end L

@[blueprint "uni:lists-op-assoc"
  (statement := /-- \emph{Associativity of $\odot_k$, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.op_assoc {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (a b d : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (max a.opDepth b.opDepth) d.opDepth + 2 ≤ c) :
    LRealizes (L.opAssoc.gen k Γ a b d) H c
      (4 * (a.size + b.size + d.size) + 2 * Atom.sizeList Γ + 12)
      (Γ ⟹ᶜ [.eq (k.op (k.op a b) d) (k.op a (k.op b d))]) :=
  (L.opAssoc.pack k Γ a b d).2 hΓ hc

namespace L

/-- `Cert.Lists.op_unit`: by cases on the kind. -/
def opUnit.pack : (k : Kind) → (Γ : List (Atom V)) → (a : Expr V) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      a.opDepth + 1 ≤ c →
      LRealizes ρ H c (4 * a.size + 2 * Atom.sizeList Γ + 12)
        (Γ ⟹ᶜ [.eq (k.op a (const k.unit)) a])}
  | .plus, Γ, a => ⟨_, fun {H c} hΓ hc =>
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero a) rfl rfl hΓ
        (by depth_tac)).mono_cost (by simp [Atom.size, Expr.size]; omega)⟩
  | .times, Γ, a => ⟨_, fun {H c} hΓ hc =>
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulOne a) rfl rfl hΓ
        (by depth_tac)).mono_cost (by simp [Atom.size, Expr.size]; omega)⟩

/-- The generator of `op_unit`. -/
def opUnit.gen (k : Kind) (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  (opUnit.pack k Γ a).1

end L

@[blueprint "uni:lists-op-unit"
  (statement := /-- \emph{The unit of $\odot_k$, with the list named}, under the hypotheses
    and with the cost of the library's rule. -/)]
theorem LRealizes.op_unit {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 1 ≤ c) :
    LRealizes (L.opUnit.gen k Γ a) H c (4 * a.size + 2 * Atom.sizeList Γ + 12)
      (Γ ⟹ᶜ [.eq (k.op a (const k.unit)) a]) :=
  (L.opUnit.pack k Γ a).2 hΓ hc

namespace L

/-- `Cert.Lists.big_snoc`: by cases on the kind. -/
def bigSnoc.pack : (k : Kind) → (Γ : List (Atom V)) → (es : List (Expr V)) → (e : Expr V) →
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      max (opDepthList es) e.opDepth + 2 ≤ c →
      LRealizes ρ H c (4 * (sizeList es + e.size) + 2 * Atom.sizeList Γ + 10)
        (Γ ⟹ᶜ [.eq (k.big (es ++ [e])) (k.op (k.big es) e)])}
  | .plus, Γ, es, e => ⟨_, fun {H c} hΓ hc =>
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.sumSnoc es e) rfl rfl hΓ
        (by depth_tac)).mono_cost (by cost_tac)⟩
  | .times, Γ, es, e => ⟨_, fun {H c} hΓ hc =>
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.prodSnoc es e) rfl rfl hΓ
        (by depth_tac)).mono_cost (by cost_tac)⟩

/-- The generator of `big_snoc`. -/
def bigSnoc.gen (k : Kind) (Γ : List (Atom V)) (es : List (Expr V)) (e : Expr V) :
    List (FStep V) :=
  (bigSnoc.pack k Γ es e).1

end L

@[blueprint "uni:lists-big-snoc"
  (statement := /-- \emph{The recurrence axiom of $\bigodot_k$, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.big_snoc {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (es : List (Expr V)) (e : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList es) e.opDepth + 2 ≤ c) :
    LRealizes (L.bigSnoc.gen k Γ es e) H c (4 * (sizeList es + e.size) + 2 * Atom.sizeList Γ + 10)
      (Γ ⟹ᶜ [.eq (k.big (es ++ [e])) (k.op (k.big es) e)]) :=
  (L.bigSnoc.pack k Γ es e).2 hΓ hc

namespace L

/-- `Cert.Lists.big_nil`: a closed evaluation. -/
def bigNil.pack (k : Kind) (Γ : List (Atom V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c → 1 ≤ c →
      LRealizes ρ H c (Atom.sizeList Γ + 12) (Γ ⟹ᶜ [.eq (k.big []) (const k.unit)])} :=
  ⟨_, fun {H c} hΓ hc => by
    have hu := k.size_unit_le
    refine (LRealizes.closed_eq (H := H) (c := c) (Γ := Γ) (k.big []) (const k.unit)
      (by cases k <;> simp [Kind.big, vars, varsList]) rfl
      (fun σ => by cases k <;> simp [Kind.big, Kind.unit, eval, evalList]) hΓ
      (by depth_tac)).mono_cost ?_
    cost_tac⟩

/-- The generator of `big_nil`. -/
def bigNil.gen (k : Kind) (Γ : List (Atom V)) : List (FStep V) := (bigNil.pack k Γ).1

end L

@[blueprint "uni:lists-big-nil"
  (statement := /-- \emph{The empty $\bigodot_k$, with the list named}, under the hypotheses
    and with the cost of the library's rule. -/)]
theorem LRealizes.big_nil {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (hΓ : Atom.depthList Γ ≤ c) (hc : 1 ≤ c) :
    LRealizes (L.bigNil.gen k Γ) H c (Atom.sizeList Γ + 12)
      (Γ ⟹ᶜ [.eq (k.big []) (const k.unit)]) :=
  (L.bigNil.pack k Γ).2 hΓ hc

/-! ### Units, singletons, concatenation -/

namespace L

/-- `Cert.Lists.unit_op`. -/
def unitOp.pack (k : Kind) (Γ : List (Atom V)) (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      a.opDepth + 1 ≤ c →
      LRealizes ρ H c (50 * (a.size + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (k.op (const k.unit) a) a])} :=
  ⟨_, fun {H c} hΓ hc => by
    have hu := k.size_unit_le
    have u1 := LRealizes.op_comm (H := H) (c := c) (Γ := Γ) k (const k.unit) a hΓ (by depth_tac)
    have u2 := LRealizes.op_unit (H := H) (c := c) (Γ := Γ) k a hΓ hc
    refine (LRealizes.eq_trans u1 u2).mono_cost ?_
    cost_tac⟩

/-- The generator of `unit_op`. -/
def unitOp.gen (k : Kind) (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  (unitOp.pack k Γ a).1

end L

@[blueprint "uni:lists-unit-op"
  (statement := /-- \emph{The unit on the left, with the list named}, under the hypotheses and
    with the cost of the library's rule. -/)]
theorem LRealizes.unit_op {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 1 ≤ c) :
    LRealizes (L.unitOp.gen k Γ a) H c (50 * (a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.op (const k.unit) a) a]) :=
  (L.unitOp.pack k Γ a).2 hΓ hc

namespace L

/-- `Cert.Lists.big_singleton`. -/
def bigSingleton.pack (k : Kind) (Γ : List (Atom V)) (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      a.opDepth + 2 ≤ c →
      LRealizes ρ H c (200 * (a.size + Atom.sizeList Γ + 3)) (Γ ⟹ᶜ [.eq (k.big [a]) a])} :=
  ⟨_, fun {H c} hΓ hc => by
    have hu := k.size_unit_le
    have s1 := LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k [] a hΓ (by depth_tac)
    have s2 := LRealizes.congr_op k (LRealizes.big_nil (H := H) (c := c) (Γ := Γ) k hΓ (by omega))
      (LRealizes.eq_refl (H := H) a hΓ (by omega)) (by depth_tac)
    have s3 := LRealizes.unit_op (H := H) (c := c) (Γ := Γ) k a hΓ (by omega)
    refine (LRealizes.eq_trans (LRealizes.eq_trans s1 s2) s3).mono_cost ?_
    cost_tac⟩

/-- The generator of `big_singleton`. -/
def bigSingleton.gen (k : Kind) (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  (bigSingleton.pack k Γ a).1

end L

@[blueprint "uni:lists-big-singleton"
  (statement := /-- \emph{A singleton, with the list named}, under the hypotheses and with the
    cost of the library's rule. -/)]
theorem LRealizes.big_singleton {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 2 ≤ c) :
    LRealizes (L.bigSingleton.gen k Γ a) H c (200 * (a.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (k.big [a]) a]) :=
  (L.bigSingleton.pack k Γ a).2 hΓ hc

namespace L

/-- `Cert.Lists.big_pair`. -/
def bigPair.pack (k : Kind) (Γ : List (Atom V)) (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      max a.opDepth b.opDepth + 2 ≤ c →
      LRealizes ρ H c (400 * (a.size + b.size + Atom.sizeList Γ + 3))
        (Γ ⟹ᶜ [.eq (k.big [a, b]) (k.op a b)])} :=
  ⟨_, fun {H c} hΓ hc => by
    have p1 := LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k [a] b hΓ (by depth_tac)
    have p2 := LRealizes.congr_op k
      (LRealizes.big_singleton (H := H) (c := c) (Γ := Γ) k a hΓ (by omega))
      (LRealizes.eq_refl (H := H) b hΓ (by omega)) (by depth_tac)
    refine (LRealizes.eq_trans p1 p2).mono_cost ?_
    cost_tac⟩

/-- The generator of `big_pair`. -/
def bigPair.gen (k : Kind) (Γ : List (Atom V)) (a b : Expr V) : List (FStep V) :=
  (bigPair.pack k Γ a b).1

end L

@[blueprint "uni:lists-big-pair"
  (statement := /-- \emph{A pair, with the list named}, under the hypotheses and with the cost
    of the library's rule. -/)]
theorem LRealizes.big_pair {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : max a.opDepth b.opDepth + 2 ≤ c) :
    LRealizes (L.bigPair.gen k Γ a b) H c (400 * (a.size + b.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (k.big [a, b]) (k.op a b)]) :=
  (L.bigPair.pack k Γ a b).2 hΓ hc

namespace L

/-- The base case of `Cert.Lists.big_append` (the second list empty). -/
def bigAppend.base.pack (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList as + sizeList ([] : List (Expr V)) + Atom.sizeList Γ + 4 ≤ W →
      Atom.depthList Γ ≤ c → max (opDepthList as) (opDepthList ([] : List (Expr V))) + 3 ≤ c →
      LRealizes ρ H c (400 * (([] : List (Expr V)).length + 1) * W)
        (Γ ⟹ᶜ [.eq (k.big (as ++ [])) (k.op (k.big as) (k.big []))])} :=
  ⟨_, fun {H c W} hW hΓ hc => by
    have hu := k.size_unit_le
    have b1 := LRealizes.eq_symm (LRealizes.op_unit (H := H) (c := c) (Γ := Γ) k (k.big as) hΓ
      (by depth_tac))
    have b2 := LRealizes.congr_op k
      (LRealizes.eq_refl (H := H) (k.big as) hΓ (by depth_tac))
      (LRealizes.eq_symm (LRealizes.big_nil (H := H) (c := c) (Γ := Γ) k hΓ (by omega)))
      (by depth_tac)
    rw [List.append_nil]
    refine (LRealizes.eq_trans b1 b2).mono_cost ?_
    cost_tac⟩

/-- The step of `Cert.Lists.big_append` (one more entry at the end of the second list), for
the list `π` of the induction hypothesis. -/
def bigAppend.step.pack (k : Kind) (Γ : List (Atom V)) (as bs : List (Expr V)) (b : Expr V)
    (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList as + sizeList (bs ++ [b]) + Atom.sizeList Γ + 4 ≤ W → Atom.depthList Γ ≤ c →
      max (opDepthList as) (opDepthList (bs ++ [b])) + 3 ≤ c →
      LRealizes π H c (400 * (bs.length + 1) * W)
        (Γ ⟹ᶜ [.eq (k.big (as ++ bs)) (k.op (k.big as) (k.big bs))]) →
      LRealizes ρ H c (400 * ((bs ++ [b]).length + 1) * W)
        (Γ ⟹ᶜ [.eq (k.big (as ++ (bs ++ [b]))) (k.op (k.big as) (k.big (bs ++ [b])))])} :=
  ⟨_, fun {H c W} hW hΓ hc ih' => by
    have hu := k.size_unit_le
    have g1 := LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k (as ++ bs) b hΓ (by depth_tac)
    have g2 := LRealizes.congr_op k ih' (LRealizes.eq_refl (H := H) b hΓ (by depth_tac))
      (by depth_tac)
    have g3 := LRealizes.op_assoc (H := H) (c := c) (Γ := Γ) k (k.big as) (k.big bs) b hΓ
      (by depth_tac)
    have g4 := LRealizes.congr_op k (LRealizes.eq_refl (H := H) (k.big as) hΓ (by depth_tac))
      (LRealizes.eq_symm (LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k bs b hΓ
        (by depth_tac)))
      (by depth_tac)
    have g5 := LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans g1 g2) g3) g4
    rw [← List.append_assoc]
    refine g5.mono_cost ?_
    have hlen : 400 * ((bs ++ [b]).length + 1) * W = 400 * (bs.length + 1) * W + 400 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      ring
    rw [hlen]
    cost_tac⟩

/-- The generator of the step of `big_append`. -/
def bigAppend.step.gen (k : Kind) (Γ : List (Atom V)) (as bs : List (Expr V)) (b : Expr V)
    (π : List (FStep V)) : List (FStep V) :=
  (bigAppend.step.pack k Γ as bs b π).1

/-- The generator of `big_append` on the reversed second list. -/
def bigAppend.genR (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) :
    List (Expr V) → List (FStep V)
  | [] => (bigAppend.base.pack k Γ as).1
  | b :: r => bigAppend.step.gen k Γ as r.reverse b (bigAppend.genR k Γ as r)

/-- The generator of `big_append`. -/
def bigAppend.gen (k : Kind) (Γ : List (Atom V)) (as bs : List (Expr V)) : List (FStep V) :=
  bigAppend.genR k Γ as bs.reverse

theorem bigAppend.gen_snoc (k : Kind) (Γ : List (Atom V)) (as bs : List (Expr V)) (b : Expr V) :
    bigAppend.gen k Γ as (bs ++ [b]) =
      bigAppend.step.gen k Γ as bs b (bigAppend.gen k Γ as bs) := by
  simp only [bigAppend.gen, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, bigAppend.genR, List.reverse_reverse]

end L

@[blueprint "uni:lists-big-append"
  (statement := /-- \emph{Concatenation, with the list named.} Under the hypotheses and with
    the cost of the library's rule, the generator of the concatenation (a recursion on the
    second list: the recurrence axiom on both sides and associativity at every step) realizes
    $\Gamma\Rightarrow\bigodot_k(\mathbf a,\mathbf b)=
    \bigodot_k(\mathbf a)\odot_k\bigodot_k(\mathbf b)$. -/)]
theorem LRealizes.big_append {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (as bs : List (Expr V)) {W : ℕ}
    (hW : sizeList as + sizeList bs + Atom.sizeList Γ + 4 ≤ W) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList as) (opDepthList bs) + 3 ≤ c) :
    LRealizes (L.bigAppend.gen k Γ as bs) H c (400 * (bs.length + 1) * W)
      (Γ ⟹ᶜ [.eq (k.big (as ++ bs)) (k.op (k.big as) (k.big bs))]) := by
  induction bs using List.reverseRecOn with
  | nil => exact (L.bigAppend.base.pack k Γ as).2 hW hΓ hc
  | append_singleton bs b ih =>
    have hW' : sizeList as + sizeList bs + Atom.sizeList Γ + 4 ≤ W := by
      simp only [sizeList_append] at hW
      omega
    have ih' := ih hW' (by depth_tac)
    rw [L.bigAppend.gen_snoc]
    exact (L.bigAppend.step.pack k Γ as bs b (L.bigAppend.gen k Γ as bs)).2 hW hΓ hc ih'

namespace L

/-- `Cert.Lists.big_cons`. -/
def bigCons.pack (k : Kind) (Γ : List (Atom V)) (a : Expr V) (bs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      max a.opDepth (opDepthList bs) + 3 ≤ c →
      LRealizes ρ H c (1000 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (k.big (a :: bs)) (k.op a (k.big bs))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have c1 := LRealizes.big_append (H := H) (c := c) (Γ := Γ) k [a] bs
      (W := a.size + sizeList bs + Atom.sizeList Γ + 4) (by simp [sizeList]) hΓ (by depth_tac)
    have c2 := LRealizes.congr_op k
      (LRealizes.big_singleton (H := H) (c := c) (Γ := Γ) k a hΓ (by omega))
      (LRealizes.eq_refl (H := H) (k.big bs) hΓ (by depth_tac)) (by depth_tac)
    refine (LRealizes.eq_trans c1 c2).mono_cost ?_
    have h1 : 1000 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4) =
        400 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4) +
          600 * ((bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4)) := by ring
    have h2 : a.size + sizeList bs + Atom.sizeList Γ + 4 ≤
        (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [h1]
    simp only [List.singleton_append] at *
    cost_tac⟩

/-- The generator of `big_cons`. -/
def bigCons.gen (k : Kind) (Γ : List (Atom V)) (a : Expr V) (bs : List (Expr V)) :
    List (FStep V) :=
  (bigCons.pack k Γ a bs).1

end L

@[blueprint "uni:lists-big-cons"
  (statement := /-- \emph{The first entry, with the list named}, under the hypotheses and with
    the cost of the library's rule. -/)]
theorem LRealizes.big_cons {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (a : Expr V) (bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth (opDepthList bs) + 3 ≤ c) :
    LRealizes (L.bigCons.gen k Γ a bs) H c
      (1000 * (bs.length + 1) * (a.size + sizeList bs + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.big (a :: bs)) (k.op a (k.big bs))]) :=
  (L.bigCons.pack k Γ a bs).2 hΓ hc

/-! ### Permutations -/

namespace L

/-- `Cert.Lists.op_right_comm`. -/
def opRightComm.pack (k : Kind) (Γ : List (Atom V)) (x a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      max (max x.opDepth a.opDepth) b.opDepth + 2 ≤ c →
      LRealizes ρ H c (150 * (x.size + a.size + b.size + Atom.sizeList Γ + 3))
        (Γ ⟹ᶜ [.eq (k.op (k.op x a) b) (k.op (k.op x b) a)])} :=
  ⟨_, fun {H c} hΓ hc => by
    have r1 := LRealizes.op_assoc (H := H) (c := c) (Γ := Γ) k x a b hΓ hc
    have r2 := LRealizes.congr_op k (LRealizes.eq_refl (H := H) x hΓ (by omega))
      (LRealizes.op_comm (H := H) (c := c) (Γ := Γ) k a b hΓ (by omega)) (by depth_tac)
    have r3 := LRealizes.eq_symm (LRealizes.op_assoc (H := H) (c := c) (Γ := Γ) k x b a hΓ
      (by omega))
    refine (LRealizes.eq_trans (LRealizes.eq_trans r1 r2) r3).mono_cost ?_
    cost_tac⟩

/-- The generator of `op_right_comm`. -/
def opRightComm.gen (k : Kind) (Γ : List (Atom V)) (x a b : Expr V) : List (FStep V) :=
  (opRightComm.pack k Γ x a b).1

end L

@[blueprint "uni:lists-op-right-comm"
  (statement := /-- \emph{Exchange of the last two operands, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.op_right_comm {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (x a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (max x.opDepth a.opDepth) b.opDepth + 2 ≤ c) :
    LRealizes (L.opRightComm.gen k Γ x a b) H c
      (150 * (x.size + a.size + b.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (k.op (k.op x a) b) (k.op (k.op x b) a)]) :=
  (L.opRightComm.pack k Γ x a b).2 hΓ hc

namespace L

/-- The base case of `Cert.Lists.big_insert` (the list after the entry empty). -/
def bigInsert.base.pack (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList as + a.size + sizeList ([] : List (Expr V)) + Atom.sizeList Γ + 4 ≤ W →
      Atom.depthList Γ ≤ c →
      max (opDepthList as) (max a.opDepth (opDepthList ([] : List (Expr V)))) + 3 ≤ c →
      LRealizes ρ H c (500 * (([] : List (Expr V)).length + 1) * W)
        (Γ ⟹ᶜ [.eq (k.big (as ++ [a])) (k.op (k.big (as ++ [])) a)])} :=
  ⟨_, fun {H c W} hW hΓ hc => by
    have b1 := LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k as a hΓ (by depth_tac)
    rw [List.append_nil]
    refine b1.mono_cost ?_
    cost_tac⟩

/-- The step of `Cert.Lists.big_insert`, for the list `π` of the induction hypothesis. -/
def bigInsert.step.pack (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V)
    (bs : List (Expr V)) (b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList as + a.size + sizeList (bs ++ [b]) + Atom.sizeList Γ + 4 ≤ W →
      Atom.depthList Γ ≤ c →
      max (opDepthList as) (max a.opDepth (opDepthList (bs ++ [b]))) + 3 ≤ c →
      LRealizes π H c (500 * (bs.length + 1) * W)
        (Γ ⟹ᶜ [.eq (k.big (as ++ a :: bs)) (k.op (k.big (as ++ bs)) a)]) →
      LRealizes ρ H c (500 * ((bs ++ [b]).length + 1) * W)
        (Γ ⟹ᶜ [.eq (k.big (as ++ a :: (bs ++ [b]))) (k.op (k.big (as ++ (bs ++ [b]))) a)])} :=
  ⟨_, fun {H c W} hW hΓ hc ih' => by
    have g1 := LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k (as ++ a :: bs) b hΓ
      (by depth_tac)
    have g2 := LRealizes.congr_op k ih' (LRealizes.eq_refl (H := H) b hΓ (by depth_tac))
      (by depth_tac)
    have g3 := LRealizes.op_right_comm (H := H) (c := c) (Γ := Γ) k (k.big (as ++ bs)) a b hΓ
      (by depth_tac)
    have g4 := LRealizes.congr_op k
      (LRealizes.eq_symm (LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k (as ++ bs) b hΓ
        (by depth_tac)))
      (LRealizes.eq_refl (H := H) a hΓ (by depth_tac)) (by depth_tac)
    have g5 := LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans g1 g2) g3) g4
    have e1 : as ++ a :: (bs ++ [b]) = (as ++ a :: bs) ++ [b] := by simp
    have e2 : as ++ (bs ++ [b]) = (as ++ bs) ++ [b] := by simp
    rw [e1, e2]
    refine g5.mono_cost ?_
    have hlen : 500 * ((bs ++ [b]).length + 1) * W = 500 * (bs.length + 1) * W + 500 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      ring
    rw [hlen]
    clear e1 e2
    cost_tac⟩

/-- The generator of the step of `big_insert`. -/
def bigInsert.step.gen (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V)
    (bs : List (Expr V)) (b : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (bigInsert.step.pack k Γ as a bs b π).1

/-- The generator of `big_insert` on the reversed list after the entry. -/
def bigInsert.genR (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V) :
    List (Expr V) → List (FStep V)
  | [] => (bigInsert.base.pack k Γ as a).1
  | b :: r => bigInsert.step.gen k Γ as a r.reverse b (bigInsert.genR k Γ as a r)

/-- The generator of `big_insert`. -/
def bigInsert.gen (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V)
    (bs : List (Expr V)) : List (FStep V) :=
  bigInsert.genR k Γ as a bs.reverse

theorem bigInsert.gen_snoc (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V)
    (bs : List (Expr V)) (b : Expr V) :
    bigInsert.gen k Γ as a (bs ++ [b]) =
      bigInsert.step.gen k Γ as a bs b (bigInsert.gen k Γ as a bs) := by
  simp only [bigInsert.gen, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, bigInsert.genR, List.reverse_reverse]

end L

@[blueprint "uni:lists-big-insert"
  (statement := /-- \emph{An entry moved out of the middle, with the list named.} Under the
    hypotheses and with the cost of the library's rule, the generator (a recursion on the list
    after the entry) realizes $\Gamma\Rightarrow\bigodot_k(\mathbf a,a,\mathbf b)=
    \bigodot_k(\mathbf a,\mathbf b)\odot_ka$. -/)]
theorem LRealizes.big_insert {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (as : List (Expr V)) (a : Expr V) (bs : List (Expr V)) {W : ℕ}
    (hW : sizeList as + a.size + sizeList bs + Atom.sizeList Γ + 4 ≤ W)
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList as) (max a.opDepth (opDepthList bs)) + 3 ≤ c) :
    LRealizes (L.bigInsert.gen k Γ as a bs) H c (500 * (bs.length + 1) * W)
      (Γ ⟹ᶜ [.eq (k.big (as ++ a :: bs)) (k.op (k.big (as ++ bs)) a)]) := by
  induction bs using List.reverseRecOn with
  | nil => exact (L.bigInsert.base.pack k Γ as a).2 hW hΓ hc
  | append_singleton bs b ih =>
    have hW' : sizeList as + a.size + sizeList bs + Atom.sizeList Γ + 4 ≤ W := by
      simp only [sizeList_append] at hW
      omega
    have ih' := ih hW' (by depth_tac)
    rw [L.bigInsert.gen_snoc]
    exact (L.bigInsert.step.pack k Γ as a bs b (L.bigInsert.gen k Γ as a bs)).2 hW hΓ hc ih'

namespace L

/-- The position at which the generator of `big_perm` splits the second list: the first entry
with the first-order form of `a`. -/
def bigPerm.idx (a : Expr V) (bs : List (Expr V)) : ℕ :=
  bs.findIdx fun b => decide (ofExpr b = ofExpr a)

/-- The step of `Cert.Lists.big_perm`: the last entry `a` of the first list sits between `bs₁`
and `bs₂` in the second one. -/
def bigPerm.step.pack (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V)
    (bs₁ bs₂ : List (Expr V)) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ}, as.Perm (bs₁ ++ bs₂) →
      sizeList (as ++ [a]) + Atom.sizeList Γ + 4 ≤ W → Atom.depthList Γ ≤ c →
      opDepthList (as ++ [a]) + 3 ≤ c →
      LRealizes π H c (600 * (as.length + 1) ^ 2 * W)
        (Γ ⟹ᶜ [.eq (k.big as) (k.big (bs₁ ++ bs₂))]) →
      LRealizes ρ H c (600 * ((as ++ [a]).length + 1) ^ 2 * W)
        (Γ ⟹ᶜ [.eq (k.big (as ++ [a])) (k.big (bs₁ ++ a :: bs₂))])} :=
  ⟨_, fun {H c W} hp' hW hΓ hc ih' => by
    have hsz := sizeList_perm hp'
    have hdp := opDepthList_perm hp'
    have hl := hp'.length_eq
    have g1 := LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k as a hΓ (by depth_tac)
    have g2 := LRealizes.congr_op k ih' (LRealizes.eq_refl (H := H) a hΓ (by depth_tac))
      (by depth_tac)
    have g3 := LRealizes.eq_symm (LRealizes.big_insert (H := H) (c := c) (Γ := Γ) k bs₁ a bs₂
      (W := W) (by cost_tac) hΓ (by depth_tac))
    refine (LRealizes.eq_trans (LRealizes.eq_trans g1 g2) g3).mono_cost ?_
    have hlen : 600 * ((as ++ [a]).length + 1) ^ 2 * W =
        600 * (as.length + 1) ^ 2 * W + 1200 * ((as.length + 1) * W) + 600 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      ring
    have h2 : 500 * (bs₂.length + 1) * W ≤ 500 * ((as.length + 1) * W) := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
      simp only [List.length_append] at hl
      omega
    have h3 : W ≤ (as.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    rw [hlen]
    clear hp'
    cost_tac⟩

/-- The generator of the step of `big_perm`. -/
def bigPerm.step.gen (k : Kind) (Γ : List (Atom V)) (as : List (Expr V)) (a : Expr V)
    (bs₁ bs₂ : List (Expr V)) (π : List (FStep V)) : List (FStep V) :=
  (bigPerm.step.pack k Γ as a bs₁ bs₂ π).1

/-- The generator of `big_perm` on the reversed first list: the last entry `a` is found in the
second list by its first-order form, and the recursion goes on with the rest of the second
list. -/
def bigPerm.genN (k : Kind) (Γ : List (Atom V)) : List (Expr V) → List (Expr V) → List (FStep V)
  | [], _ => Cert.L.eqRefl.gen Γ (k.big [])
  | a :: r, bs => bigPerm.step.gen k Γ r.reverse a (bs.take (bigPerm.idx a bs))
      (bs.drop (bigPerm.idx a bs + 1))
      (bigPerm.genN k Γ r (bs.take (bigPerm.idx a bs) ++ bs.drop (bigPerm.idx a bs + 1)))

/-- The generator of `big_perm`: the recursion on the normal forms of the two lists. -/
def bigPerm.gen (k : Kind) (Γ : List (Atom V)) (as bs : List (Expr V)) : List (FStep V) :=
  bigPerm.genN k Γ (as.map nf).reverse (bs.map nf)

/-- The split of the second list at the last entry of the first one, for lists of normal
forms. -/
theorem bigPerm.split {a : Expr V} {bs : List (Expr V)} (ha : nf a = a)
    (hbs : ∀ e ∈ bs, nf e = e) (hmem : a ∈ bs) :
    bs = bs.take (bigPerm.idx a bs) ++ a :: bs.drop (bigPerm.idx a bs + 1) := by
  have hlt : bigPerm.idx a bs < bs.length :=
    List.findIdx_lt_length_of_exists ⟨a, hmem, by simp⟩
  have hget : bs[bigPerm.idx a bs] = a := by
    have h : decide (ofExpr bs[bigPerm.idx a bs] = ofExpr a) = true :=
      List.findIdx_getElem (w := hlt)
    exact eq_of_ofExpr_eq_nf (hbs _ (List.getElem_mem hlt)) ha (of_decide_eq_true h)
  conv_lhs => rw [← List.take_append_drop (bigPerm.idx a bs) bs]
  rw [← List.getElem_cons_drop hlt, hget]

/-- `big_perm` for lists of normal forms, by the library's induction. -/
theorem bigPerm.genN_spec (k : Kind) (Γ : List (Atom V)) {H : Set (Judgement V)} {c : ℕ}
    (as : List (Expr V)) : ∀ (bs : List (Expr V)), (∀ e ∈ as, nf e = e) →
      (∀ e ∈ bs, nf e = e) → as.Perm bs → ∀ {W : ℕ},
      sizeList as + Atom.sizeList Γ + 4 ≤ W → Atom.depthList Γ ≤ c →
      opDepthList as + 3 ≤ c →
      LRealizes (bigPerm.genN k Γ as.reverse bs) H c (600 * (as.length + 1) ^ 2 * W)
        (Γ ⟹ᶜ [.eq (k.big as) (k.big bs)]) := by
  induction as using List.reverseRecOn with
  | nil =>
    intro bs _ _ hp W hW hΓ hc
    obtain rfl : bs = [] := List.nil_perm.1 hp
    exact (LRealizes.eq_refl (H := H) (k.big []) hΓ (by depth_tac)).mono_cost (by cost_tac)
  | append_singleton as a ih =>
    intro bs has hbs hp W hW hΓ hc
    have ha : nf a = a := has a (by simp)
    have hsplit := bigPerm.split ha hbs (hp.subset (by simp))
    set bs₁ := bs.take (bigPerm.idx a bs)
    set bs₂ := bs.drop (bigPerm.idx a bs + 1)
    have hp' : as.Perm (bs₁ ++ bs₂) := by
      rw [hsplit] at hp
      exact (((List.perm_append_singleton a as).symm.trans hp).trans List.perm_middle).cons_inv
    have hW' : sizeList as + Atom.sizeList Γ + 4 ≤ W := by
      simp only [sizeList_append] at hW
      omega
    have ih' := ih (bs₁ ++ bs₂) (fun e he => has e (by simp [he]))
      (fun e he => hbs e (by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons] at he ⊢; tauto))
      hp' hW' hΓ (by depth_tac)
    have h := (bigPerm.step.pack k Γ as a bs₁ bs₂ (bigPerm.genN k Γ as.reverse (bs₁ ++ bs₂))).2
      hp' hW hΓ hc ih'
    have eg : bigPerm.genN k Γ (as ++ [a]).reverse bs =
        bigPerm.step.gen k Γ as a bs₁ bs₂ (bigPerm.genN k Γ as.reverse (bs₁ ++ bs₂)) := by
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, bigPerm.genN, List.reverse_reverse, bs₁, bs₂]
    have e2 : k.big bs = k.big (bs₁ ++ a :: bs₂) := by rw [← hsplit]
    rw [eg, e2]
    exact h

end L

@[blueprint "uni:lists-big-perm"
  (statement := /-- \emph{Permutation, with the list named.} Under the hypotheses and with the
    cost of the library's rule, the generator realizes
    $\Gamma\Rightarrow\bigodot_k(\mathbf a)=\bigodot_k(\mathbf b)$. The generator is the
    library's induction run on the normal forms of the entries, the last entry of
    $\mathbf a$ being found in $\mathbf b$ by its first-order form (a decidable test). -/)]
theorem LRealizes.big_perm {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    {as bs : List (Expr V)} (hp : as.Perm bs) {W : ℕ}
    (hW : sizeList as + Atom.sizeList Γ + 4 ≤ W) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList as + 3 ≤ c) :
    LRealizes (L.bigPerm.gen k Γ as bs) H c (600 * (as.length + 1) ^ 2 * W)
      (Γ ⟹ᶜ [.eq (k.big as) (k.big bs)]) := by
  have h := L.bigPerm.genN_spec k Γ (H := H) (c := c) (as.map nf) (bs.map nf)
    (fun e he => by obtain ⟨e', _, rfl⟩ := List.mem_map.1 he; exact nf_nf e')
    (fun e he => by obtain ⟨e', _, rfl⟩ := List.mem_map.1 he; exact nf_nf e')
    (hp.map nf) (W := W) (by rwa [sizeList_map_nf]) hΓ (by rwa [opDepthList_map_nf])
  rw [List.length_map] at h
  refine h.of_ofJ_eq (Lists.big_perm k hp hW hΓ hc) ?_
  simp only [ofJ, List.map_cons, List.map_nil, ofAtom, ofExpr_big_map_nf]

/-! ### Flattening -/

namespace L

/-- The step of `Cert.Lists.big_flatten` (one more list at the end), for the list `π` of the
induction hypothesis. -/
def bigFlatten.step.pack (k : Kind) (Γ : List (Atom V)) (ls : List (List (Expr V)))
    (l : List (Expr V)) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList (ls ++ [l]).flatten + (ls ++ [l]).length + Atom.sizeList Γ + 4 ≤ W →
      Atom.depthList Γ ≤ c → opDepthList (ls ++ [l]).flatten + 3 ≤ c →
      LRealizes π H c (700 * (ls.flatten.length + ls.length + 1) * W)
        (Γ ⟹ᶜ [.eq (k.big (ls.map k.big)) (k.big ls.flatten)]) →
      LRealizes ρ H c (700 * ((ls ++ [l]).flatten.length + (ls ++ [l]).length + 1) * W)
        (Γ ⟹ᶜ [.eq (k.big ((ls ++ [l]).map k.big)) (k.big (ls ++ [l]).flatten)])} :=
  ⟨_, fun {H c W} hW hΓ hc ih' => by
    have hlen : 700 * ((ls ++ [l]).flatten.length + (ls ++ [l]).length + 1) * W =
        700 * (ls.flatten.length + ls.length + 1) * W + 700 * ((l.length + 1) * W) := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_cons, List.length_nil]
      ring
    rw [hlen]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil, List.map_append, List.map_cons,
      List.map_nil, sizeList_append, opDepthList_append] at hW hc ⊢
    have hsz := sizeList_map_big k ls
    have hdp := opDepthList_map_big_le k ls
    have g1 := LRealizes.big_snoc (H := H) (c := c) (Γ := Γ) k (ls.map k.big) (k.big l) hΓ
      (by depth_tac)
    have g2 := LRealizes.congr_op k ih' (LRealizes.eq_refl (H := H) (k.big l) hΓ (by depth_tac))
      (by depth_tac)
    have g3 := LRealizes.eq_symm (LRealizes.big_append (H := H) (c := c) (Γ := Γ) k ls.flatten l
      (W := W) (by omega) hΓ (by omega))
    refine (LRealizes.eq_trans (LRealizes.eq_trans g1 g2) g3).mono_cost ?_
    have h2 : 400 * (l.length + 1) * W = 400 * ((l.length + 1) * W) := by ring
    have h3 : W ≤ (l.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    cost_tac⟩

/-- The generator of the step of `big_flatten`. -/
def bigFlatten.step.gen (k : Kind) (Γ : List (Atom V)) (ls : List (List (Expr V)))
    (l : List (Expr V)) (π : List (FStep V)) : List (FStep V) :=
  (bigFlatten.step.pack k Γ ls l π).1

/-- The generator of `big_flatten` on the reversed outer list. -/
def bigFlatten.genR (k : Kind) (Γ : List (Atom V)) : List (List (Expr V)) → List (FStep V)
  | [] => Cert.L.eqRefl.gen Γ (k.big [])
  | l :: r => bigFlatten.step.gen k Γ r.reverse l (bigFlatten.genR k Γ r)

/-- The generator of `big_flatten`. -/
def bigFlatten.gen (k : Kind) (Γ : List (Atom V)) (ls : List (List (Expr V))) :
    List (FStep V) :=
  bigFlatten.genR k Γ ls.reverse

theorem bigFlatten.gen_snoc (k : Kind) (Γ : List (Atom V)) (ls : List (List (Expr V)))
    (l : List (Expr V)) :
    bigFlatten.gen k Γ (ls ++ [l]) = bigFlatten.step.gen k Γ ls l (bigFlatten.gen k Γ ls) := by
  simp only [bigFlatten.gen, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, bigFlatten.genR, List.reverse_reverse]

end L

@[blueprint "uni:lists-big-flatten"
  (statement := /-- \emph{Grouping and flattening, with the list named.} Under the hypotheses
    and with the cost of the library's rule, the generator (a recursion on the outer list)
    realizes $\Gamma\Rightarrow\bigodot_k(\bigodot_k(l_1),\dots,\bigodot_k(l_m))=
    \bigodot_k(l_1,\dots,l_m)$. -/)]
theorem LRealizes.big_flatten {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    (ls : List (List (Expr V))) {W : ℕ}
    (hW : sizeList ls.flatten + ls.length + Atom.sizeList Γ + 4 ≤ W)
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList ls.flatten + 3 ≤ c) :
    LRealizes (L.bigFlatten.gen k Γ ls) H c (700 * (ls.flatten.length + ls.length + 1) * W)
      (Γ ⟹ᶜ [.eq (k.big (ls.map k.big)) (k.big ls.flatten)]) := by
  induction ls using List.reverseRecOn with
  | nil =>
    simp only [List.flatten_nil, List.map_nil, List.length_nil] at hW hc ⊢
    exact (LRealizes.eq_refl (H := H) (k.big []) hΓ (by depth_tac)).mono_cost (by cost_tac)
  | append_singleton ls l ih =>
    have hW' : sizeList ls.flatten + ls.length + Atom.sizeList Γ + 4 ≤ W := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_cons, List.length_nil, sizeList_append] at hW
      omega
    have hc' : opDepthList ls.flatten + 3 ≤ c := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        opDepthList_append] at hc
      omega
    rw [L.bigFlatten.gen_snoc]
    exact (L.bigFlatten.step.pack k Γ ls l (L.bigFlatten.gen k Γ ls)).2 hW hΓ hc (ih hW' hc')

namespace L

/-- `Cert.Lists.big_flatMap`: the flattening at the lists `f i`. -/
def bigFlatMap.pack {ι : Type*} (k : Kind) (Γ : List (Atom V)) (l : List ι)
    (f : ι → List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, Atom.depthList Γ ≤ c →
      opDepthList (l.flatMap f) + 3 ≤ c →
      LRealizes ρ H c (700 * ((l.flatMap f).length + l.length + 1) *
          (sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (k.big (l.map fun i => k.big (f i))) (k.big (l.flatMap f))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have h := LRealizes.big_flatten (H := H) (c := c) (Γ := Γ) k (l.map f)
      (W := sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4)
      (by rw [List.flatMap_def, List.length_map]) hΓ (by rw [← List.flatMap_def]; exact hc)
    rw [List.map_map, ← List.flatMap_def, List.length_map] at h
    exact h⟩

/-- The generator of `big_flatMap`. -/
def bigFlatMap.gen {ι : Type*} (k : Kind) (Γ : List (Atom V)) (l : List ι)
    (f : ι → List (Expr V)) : List (FStep V) :=
  (bigFlatMap.pack k Γ l f).1

end L

@[blueprint "uni:lists-big-flatmap"
  (statement := /-- \emph{Grouping and flattening, indexed form, with the list named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.big_flatMap {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    {ι : Type*} (l : List ι) (f : ι → List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    LRealizes (L.bigFlatMap.gen k Γ l f) H c (700 * ((l.flatMap f).length + l.length + 1) *
        (sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.big (l.map fun i => k.big (f i))) (k.big (l.flatMap f))]) :=
  (L.bigFlatMap.pack k Γ l f).2 hΓ hc

/-! ### Termwise operations -/

namespace L

/-- `Cert.Lists.big_op`: through the list `(a₁, b₁, a₂, b₂, …)`. -/
def bigOp.pack {ι : Type*} (k : Kind) (Γ : List (Atom V)) (l : List ι) (a b : ι → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList (l.map a) + sizeList (l.map b) + Atom.sizeList Γ + 4 ≤ W →
      Atom.depthList Γ ≤ c → max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c →
      LRealizes ρ H c (9000 * (l.length + 1) ^ 2 * W)
        (Γ ⟹ᶜ [.eq (k.big (l.map fun i => k.op (a i) (b i)))
          (k.op (k.big (l.map a)) (k.big (l.map b)))])} :=
  ⟨_, fun {H c W} hW hΓ hc => by
    have hp := perm_flatten_pairs l a b
    have hsz := sizeList_perm hp
    have hdp := opDepthList_perm hp
    have hl := hp.length_eq
    have hmap : (l.map fun i => [a i, b i]).map k.big = l.map fun i => k.big [a i, b i] := by
      rw [List.map_map]
      rfl
    have hsz2 := sizeList_map_big k (l.map fun i => [a i, b i])
    have hdp2 := opDepthList_map_big_le k (l.map fun i => [a i, b i])
    rw [hmap] at hsz2 hdp2
    have hsz3 := sizeList_map_op k l a b
    have hdp3 := opDepthList_map_op_le k l a b
    have hla := length_le_sizeList (l.map a)
    simp only [sizeList_append, opDepthList_append, List.length_append, List.length_map]
      at hsz hdp hl hsz2 hla
    -- (1) every `a i ⊙ b i` is `big [a i, b i]`
    have t1 := LRealizes.congr_big_map (H := H) (c := c) (Γ := Γ) k l (fun i => k.op (a i) (b i))
      (fun i => k.big [a i, b i]) _ (fun _ => 416 * W)
      (fun i hi => by
        have h1 := opDepth_le_opDepthList (List.mem_map_of_mem (f := a) hi)
        have h2 := opDepth_le_opDepthList (List.mem_map_of_mem (f := b) hi)
        have h3 := size_le_sizeList (List.mem_map_of_mem (f := a) hi)
        have h4 := size_le_sizeList (List.mem_map_of_mem (f := b) hi)
        refine (LRealizes.eq_symm (LRealizes.big_pair (H := H) (c := c) (Γ := Γ) k (a i) (b i) hΓ
          (by omega))).mono_cost ?_
        clear hp
        cost_tac)
      hΓ (by omega)
    -- (2) flatten the list of pairs
    have t2 := LRealizes.big_flatten (H := H) (c := c) (Γ := Γ) k (l.map fun i => [a i, b i])
      (W := 2 * W) (by simp only [List.length_map]; omega) hΓ (by omega)
    rw [hmap] at t2
    -- (3) permute
    have t3 := LRealizes.big_perm (H := H) (c := c) (Γ := Γ) k hp (W := W) (by omega) hΓ (by omega)
    -- (4) split
    have t4 := LRealizes.big_append (H := H) (c := c) (Γ := Γ) k (l.map a) (l.map b) (W := W) hW
        hΓ hc
    refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans t1 t2) t3) t4).mono_cost ?_
    obtain ⟨n, hn⟩ : ∃ n, n = l.length := ⟨_, rfl⟩
    have e1 : (l.map fun _ => 416 * W).sum = 416 * (n * W) := by
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, hn]
      ring
    have e2 : (2 * l.length + 2) * (2 * (sizeList (l.map fun i => k.op (a i) (b i)) +
        sizeList (l.map fun i => k.big [a i, b i])) + Atom.sizeList Γ + l.length + 4) ≤
          (2 * n + 2) * (9 * W) := by
      rw [hn]
      exact Nat.mul_le_mul_left _ (by omega)
    have e3 : 700 * ((l.map fun i => [a i, b i]).flatten.length +
        (l.map fun i => [a i, b i]).length + 1) * (2 * W) = 1400 * ((3 * n + 1) * W) := by
      rw [hl, List.length_map, hn]
      ring
    have e4 : 600 * ((l.map fun i => [a i, b i]).flatten.length + 1) ^ 2 * W =
        600 * ((2 * n + 1) ^ 2 * W) := by
      rw [hl, hn]
      ring
    have e5 : 400 * ((l.map b).length + 1) * W = 400 * ((n + 1) * W) := by
      rw [List.length_map, hn]
      ring
    rw [e1, e3, e4, e5, ← hn]
    have e6 : 12 * ((k.big (l.map fun i => k.op (a i) (b i))).size +
        (k.big (l.map fun i => k.big [a i, b i])).size +
          (k.big (l.map fun i => [a i, b i]).flatten).size) + 6 * Atom.sizeList Γ + 24 ≤
            100 * W := by
      cost_tac
    have e7 : 12 * ((k.big (l.map fun i => k.op (a i) (b i))).size +
        (k.big (l.map fun i => [a i, b i]).flatten).size +
          (k.big (l.map a ++ l.map b)).size) + 6 * Atom.sizeList Γ + 24 ≤ 100 * W := by
      cost_tac
    have e8 : 12 * ((k.big (l.map fun i => k.op (a i) (b i))).size +
        (k.big (l.map a ++ l.map b)).size +
          (k.op (k.big (l.map a)) (k.big (l.map b))).size) + 6 * Atom.sizeList Γ + 24 ≤
            100 * W := by
      cost_tac
    nlinarith [e2, e6, e7, e8, Nat.zero_le (n * W), Nat.zero_le (n * n * W)]⟩

/-- The generator of `big_op`. -/
def bigOp.gen {ι : Type*} (k : Kind) (Γ : List (Atom V)) (l : List ι) (a b : ι → Expr V) :
    List (FStep V) :=
  (bigOp.pack k Γ l a b).1

end L

@[blueprint "uni:lists-big-op"
  (statement := /-- \emph{Termwise operation, with the list named}, under the hypotheses and
    with the cost of the library's rule. -/)]
theorem LRealizes.big_op {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    {ι : Type*} (l : List ι) (a b : ι → Expr V) {W : ℕ}
    (hW : sizeList (l.map a) + sizeList (l.map b) + Atom.sizeList Γ + 4 ≤ W)
    (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c) :
    LRealizes (L.bigOp.gen k Γ l a b) H c (9000 * (l.length + 1) ^ 2 * W)
      (Γ ⟹ᶜ [.eq (k.big (l.map fun i => k.op (a i) (b i)))
        (k.op (k.big (l.map a)) (k.big (l.map b)))]) :=
  (L.bigOp.pack k Γ l a b).2 hW hΓ hc

namespace L

/-- `Cert.Lists.big_unit`: congruence and a closed evaluation. -/
def bigUnit.pack {ι : Type*} (k : Kind) (Γ : List (Atom V)) (l : List ι) (a : ι → Expr V)
    (π : ι → List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ} (t : ι → ℕ),
      (∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (const k.unit)])) →
      Atom.depthList Γ ≤ c → opDepthList (l.map a) + 1 ≤ c →
      LRealizes ρ H c ((l.map t).sum +
          80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (k.big (l.map a)) (const k.unit)])} :=
  ⟨_, fun {H c} t h hΓ hc => by
    have hu := k.size_unit_le
    have hd0 := opDepthList_map_const (V := V) l k.unit
    have hs0 := sizeList_map_unit_le (V := V) k l
    have hla := length_le_sizeList (l.map a)
    rw [List.length_map] at hla
    have u1 := LRealizes.congr_big_map (H := H) (c := c) (Γ := Γ) k l a (fun _ => const k.unit) π
        t h
      hΓ
      (by omega)
    have u2 := LRealizes.closed_eq (H := H) (c := c) (Γ := Γ)
      (k.big (l.map fun _ => (const k.unit : Expr V))) (const k.unit)
      (by cases k <;> simp [Kind.big, vars, varsList_eq_nil_iff]) rfl
      (fun σ => by cases k <;> simp [Kind.big, Kind.unit, eval]) hΓ (by depth_tac)
    refine (LRealizes.eq_trans u1 u2).mono_cost ?_
    have e2 : (2 * l.length + 2) * (2 * (sizeList (l.map a) +
        sizeList (l.map fun _ => (const k.unit : Expr V))) + Atom.sizeList Γ + l.length + 4) ≤
          (2 * l.length + 2) * (9 * (sizeList (l.map a) + Atom.sizeList Γ + 4)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : 80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4) =
        (2 * l.length + 2) * (9 * (sizeList (l.map a) + Atom.sizeList Γ + 4)) +
          62 * ((l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4)) := by ring
    have e4 : sizeList (l.map a) + Atom.sizeList Γ + 4 ≤
        (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [e3]
    cost_tac⟩

/-- The generator of `big_unit`. -/
def bigUnit.gen {ι : Type*} (k : Kind) (Γ : List (Atom V)) (l : List ι) (a : ι → Expr V)
    (π : ι → List (FStep V)) : List (FStep V) :=
  (bigUnit.pack k Γ l a π).1

end L

@[blueprint "uni:lists-big-unit"
  (statement := /-- \emph{All entries are the unit, with the lists named.} If $\pi_j$ realizes
    $\mathsf{Cert}[c,t_j]\vdash\Gamma\Rightarrow a_j=\underline{u_k}$ for every $j\in l$, then,
    under the hypotheses and with the cost of the library's rule, the generator realizes
    $\Gamma\Rightarrow\bigodot_k(a_j)_{j\in l}=\underline{u_k}$. -/)]
theorem LRealizes.big_unit {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    {ι : Type*} (l : List ι) (a : ι → Expr V) (π : ι → List (FStep V)) (t : ι → ℕ)
    (h : ∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (const k.unit)]))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.map a) + 1 ≤ c) :
    LRealizes (L.bigUnit.gen k Γ l a π) H c ((l.map t).sum +
        80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.big (l.map a)) (const k.unit)]) :=
  (L.bigUnit.pack k Γ l a π).2 t h hΓ hc

/-! ### Interchange of two iterated operations -/

namespace L

/-- `Cert.Lists.big_comm`: flatten both sides and permute. -/
def bigComm.pack {ι κ : Type*} (k : Kind) (Γ : List (Atom V)) (l₁ : List ι) (l₂ : List κ)
    (a : ι → κ → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c d : ℕ},
      (∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) → Atom.depthList Γ ≤ c → d + 3 ≤ c →
      LRealizes ρ H c (2500 * ((l₁.length + 1) * (l₂.length + 1)) ^ 2 *
          (sizeList (l₁.map fun i => k.big (l₂.map fun j => a i j)) + l₂.length +
            Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (k.big (l₁.map fun i => k.big (l₂.map fun j => a i j)))
          (k.big (l₂.map fun j => k.big (l₁.map fun i => a i j)))])} :=
  ⟨_, fun {H c d} hd hΓ hc => by
    have hp := perm_flatten_transpose l₁ l₂ a
    have hsz := sizeList_perm hp
    have hdp := opDepthList_perm hp
    have hl1 := length_flatten_rect l₁ l₂ a
    have hl2 := length_flatten_rect l₂ l₁ fun j i => a i j
    rw [Nat.mul_comm] at hl2
    have hm1 : (l₁.map fun i => l₂.map fun j => a i j).map k.big =
        l₁.map fun i => k.big (l₂.map fun j => a i j) := by
      rw [List.map_map]
      rfl
    have hm2 : (l₂.map fun j => l₁.map fun i => a i j).map k.big =
        l₂.map fun j => k.big (l₁.map fun i => a i j) := by
      rw [List.map_map]
      rfl
    have hs1 := sizeList_map_big k (l₁.map fun i => l₂.map fun j => a i j)
    have hs2 := sizeList_map_big k (l₂.map fun j => l₁.map fun i => a i j)
    rw [hm1, List.length_map] at hs1
    rw [hm2, List.length_map] at hs2
    have hd1 : opDepthList (l₁.map fun i => l₂.map fun j => a i j).flatten ≤ d := by
      refine opDepthList_le_iff.2 fun e he => ?_
      obtain ⟨r, hr, he⟩ := List.mem_flatten.1 he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
      exact hd i hi j hj
    obtain ⟨W, hW⟩ : ∃ W, W = sizeList (l₁.map fun i => k.big (l₂.map fun j => a i j)) +
        l₂.length + Atom.sizeList Γ + 4 := ⟨_, rfl⟩
    rw [← hW]
    have c1 := LRealizes.big_flatten (H := H) (c := c) (Γ := Γ) k (l₁.map fun i => l₂.map fun j =>
        a i j)
      (W := W) (by simp only [List.length_map]; omega) hΓ (by omega)
    have c2 := LRealizes.big_perm (H := H) (c := c) (Γ := Γ) k hp (W := W) (by omega) hΓ (by omega)
    have c3 := LRealizes.eq_symm (LRealizes.big_flatten (H := H) (c := c) (Γ := Γ) k
      (l₂.map fun j => l₁.map fun i => a i j) (W := W) (by simp only [List.length_map]; omega)
      hΓ (by omega))
    rw [hm1] at c1
    rw [hm2] at c3
    refine (LRealizes.eq_trans (LRealizes.eq_trans c1 c2) c3).mono_cost ?_
    obtain ⟨P, hP⟩ : ∃ P, P = (l₁.length + 1) * (l₂.length + 1) := ⟨_, rfl⟩
    rw [← hP]
    have hP0 : 0 < P := by rw [hP]; positivity
    have hP1 : l₁.length * l₂.length + l₁.length + l₂.length + 1 = P := by rw [hP]; ring
    have hPW : P * W ≤ P ^ 2 * W := by
      rw [pow_two, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ hP0
    have hW1 : W ≤ P * W := Nat.le_mul_of_pos_left _ hP0
    have k1 : 700 * ((l₁.map fun i => l₂.map fun j => a i j).flatten.length +
        (l₁.map fun i => l₂.map fun j => a i j).length + 1) * W ≤ 700 * (P * W) := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
      rw [hl1, List.length_map]
      omega
    have k2 : 600 * ((l₁.map fun i => l₂.map fun j => a i j).flatten.length + 1) ^ 2 * W ≤
        600 * (P ^ 2 * W) := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ 2))
      rw [hl1]
      omega
    have k3 : 700 * ((l₂.map fun j => l₁.map fun i => a i j).flatten.length +
        (l₂.map fun j => l₁.map fun i => a i j).length + 1) * W ≤ 700 * (P * W) := by
      rw [Nat.mul_assoc]
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
      rw [hl2, List.length_map]
      omega
    have e : 2500 * P ^ 2 * W = 2500 * (P ^ 2 * W) := Nat.mul_assoc _ _ _
    rw [e]
    clear hp hd
    cost_tac⟩

/-- The generator of `big_comm`. -/
def bigComm.gen {ι κ : Type*} (k : Kind) (Γ : List (Atom V)) (l₁ : List ι) (l₂ : List κ)
    (a : ι → κ → Expr V) : List (FStep V) :=
  (bigComm.pack k Γ l₁ l₂ a).1

end L

@[blueprint "uni:lists-big-comm"
  (statement := /-- \emph{Interchange, with the list named}, under the hypotheses and with the
    cost of the library's rule. -/)]
theorem LRealizes.big_comm {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)} (k : Kind)
    {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) {d : ℕ}
    (hd : ∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c)
    (hc : d + 3 ≤ c) :
    LRealizes (L.bigComm.gen k Γ l₁ l₂ a) H c (2500 * ((l₁.length + 1) * (l₂.length + 1)) ^ 2 *
        (sizeList (l₁.map fun i => k.big (l₂.map fun j => a i j)) + l₂.length +
          Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (k.big (l₁.map fun i => k.big (l₂.map fun j => a i j)))
        (k.big (l₂.map fun j => k.big (l₁.map fun i => a i j)))]) :=
  (L.bigComm.pack k Γ l₁ l₂ a).2 hd hΓ hc

end Rules

end Lists

/-! ### The statements of the library, recovered -/

section Recovered

example : type_of% @Lists.weaken.{u} := fun h hΓ => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (Lists.LRealizes.weaken h hΓ).derives

example : type_of% @Derives.closed_eq.{u} := fun a b ha hb hval hΓ hc => by
  classical
  exact (LRealizes.closed_eq a b ha hb hval hΓ hc).derives

example : type_of% @Derives.closed_eval.{u} := fun a ha σ₀ hΓ hc => by
  classical
  exact (LRealizes.closed_eval a ha σ₀ hΓ hc).derives

example : type_of% @Derives.tab_const.{u} := fun xs f k hf hΓ => by
  classical
  exact (LRealizes.tab_const xs f k hf hΓ).derives

example : type_of% @Lists.congr_op.{u} := fun k => fun h₁ h₂ hc => by
  classical
  obtain ⟨_, h₁⟩ := h₁.exists_lrealizes
  obtain ⟨_, h₂⟩ := h₂.exists_lrealizes
  exact (Lists.LRealizes.congr_op k h₁ h₂ hc).derives

example : type_of% @Lists.congr_big_map.{u} := fun k => fun l a b t h hΓ hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (P := fun j _ => (_ ⟹ᶜ [.eq (a j) (b j)])) h
  exact (Lists.LRealizes.congr_big_map k l a b π t (fun j hj => by convert hπ j hj) hΓ hc).derives

example : type_of% @Lists.op_comm.{u} := fun k a b hΓ hc => by
  classical
  exact (Lists.LRealizes.op_comm k a b hΓ hc).derives

example : type_of% @Lists.op_assoc.{u} := fun k a b d hΓ hc => by
  classical
  exact (Lists.LRealizes.op_assoc k a b d hΓ hc).derives

example : type_of% @Lists.op_unit.{u} := fun k a hΓ hc => by
  classical
  exact (Lists.LRealizes.op_unit k a hΓ hc).derives

example : type_of% @Lists.big_snoc.{u} := fun k es e hΓ hc => by
  classical
  exact (Lists.LRealizes.big_snoc k es e hΓ hc).derives

example : type_of% @Lists.big_nil.{u} := fun k hΓ hc => by
  classical
  exact (Lists.LRealizes.big_nil k hΓ hc).derives

example : type_of% @Lists.unit_op.{u} := fun k a hΓ hc => by
  classical
  exact (Lists.LRealizes.unit_op k a hΓ hc).derives

example : type_of% @Lists.big_singleton.{u} := fun k a hΓ hc => by
  classical
  exact (Lists.LRealizes.big_singleton k a hΓ hc).derives

example : type_of% @Lists.big_pair.{u} := fun k a b hΓ hc => by
  classical
  exact (Lists.LRealizes.big_pair k a b hΓ hc).derives

example : type_of% @Lists.big_append.{u} := fun k as bs => fun hW hΓ hc => by
  classical
  exact (Lists.LRealizes.big_append k as bs hW hΓ hc).derives

example : type_of% @Lists.big_cons.{u} := fun k a bs hΓ hc => by
  classical
  exact (Lists.LRealizes.big_cons k a bs hΓ hc).derives

example : type_of% @Lists.op_right_comm.{u} := fun k x a b hΓ hc => by
  classical
  exact (Lists.LRealizes.op_right_comm k x a b hΓ hc).derives

example : type_of% @Lists.big_insert.{u} := fun k as a bs => fun hW hΓ hc => by
  classical
  exact (Lists.LRealizes.big_insert k as a bs hW hΓ hc).derives

example : type_of% @Lists.big_perm.{u} := fun k => fun hp => fun hW hΓ hc => by
  classical
  exact (Lists.LRealizes.big_perm k hp hW hΓ hc).derives

example : type_of% @Lists.big_flatten.{u} := fun k ls => fun hW hΓ hc => by
  classical
  exact (Lists.LRealizes.big_flatten k ls hW hΓ hc).derives

example : type_of% @Lists.big_flatMap.{u} := fun k => fun l f hΓ hc => by
  classical
  exact (Lists.LRealizes.big_flatMap k l f hΓ hc).derives

example : type_of% @Lists.big_op.{u} := fun k => fun l a b => fun hW hΓ hc => by
  classical
  exact (Lists.LRealizes.big_op k l a b hW hΓ hc).derives

example : type_of% @Lists.big_unit.{u} := fun k => fun l a t h hΓ hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (P := fun j _ => (_ ⟹ᶜ [.eq (a j) (const k.unit)])) h
  exact (Lists.LRealizes.big_unit k l a π t (fun j hj => by convert hπ j hj) hΓ hc).derives

example : type_of% @Lists.big_comm.{u} := fun k => fun l₁ l₂ a => fun hd hΓ hc => by
  classical
  exact (Lists.LRealizes.big_comm k l₁ l₂ a hd hΓ hc).derives

end Recovered

end Cert

end TC0SubExp
