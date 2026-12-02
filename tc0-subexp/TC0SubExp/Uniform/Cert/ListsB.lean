import TC0SubExp.Uniform.Cert.ListsA
import TC0SubExp.Cert.Examples

/-!
# The rules for sums and products over lists with their lists named, part B (stage U5, part L)

The rules of `Cert/Lists.lean` in the namespace `Cert.Derives` (sums and products, and the
ring consequences under a context), continuing `Uniform/Cert/ListsA.lean`, with the three
rules of `Cert/Examples.lean` that they use (`Example.mul_zero`, `Example.mul_sum`,
`Example.sum_mul`, and `Example.eq_zero_of_add_self` under `mul_zero`).

* A rule that is an instance of a rule for a kind has the generator of that rule at the kind
  (`L.sumNil.gen Γ = Lists.L.bigNil.gen .plus Γ`, …), with no pack.
* `Example.mul_sum` is an induction on a list: the generator first (`Example.L.mulSum.genR`).
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

universe u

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

/-! ### Three rules of `Cert/Examples.lean` -/

namespace Example

variable {V : Type u} [DecidableEq V]

namespace L

/-- `Cert.Example.eq_zero_of_add_self`. -/
def eqZeroOfAddSelf.pack (x : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s ([] ⟹ᶜ [.eq (add x x) x]) → x.opDepth + 3 ≤ c →
      LRealizes ρ H c (s + 800 * (x.size + 1)) ([] ⟹ᶜ [.eq x (const 0)])} :=
  ⟨_, fun {H c s} h hc => by
    have hΓ := depthList_nil_le (V := V) c
    have h5 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.addZero x) rfl
      rfl hΓ (by depth_tac))
    have h6 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.addNeg x) rfl rfl hΓ (by depth_tac)
    have h7 := LRealizes.congr_add (LRealizes.eq_refl (H := H) x hΓ (by omega))
      (LRealizes.eq_symm h6) (by depth_tac)
    have h8 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
      (.addAssoc x x (neg x)) rfl rfl hΓ (by depth_tac))
    have h9 := LRealizes.congr_add h (LRealizes.eq_refl (H := H) (neg x) hΓ (by depth_tac))
      (by depth_tac)
    have h10 := LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans
      (LRealizes.eq_trans h5 h7) h8) h9) h6
    refine h10.mono_cost ?_
    simp [Atom.size, Expr.size]
    omega⟩

/-- The generator of `eq_zero_of_add_self`. -/
def eqZeroOfAddSelf.gen (x : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (eqZeroOfAddSelf.pack x π).1

end L

@[blueprint "uni:example-add-self"
  (statement := /-- \emph{$x+x=x$ gives $x=\underline0$, with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_zero_of_add_self {H : Set (Judgement V)} {c s : ℕ} {x : Expr V}
    {π : List (FStep V)} (h : LRealizes π H c s ([] ⟹ᶜ [.eq (add x x) x]))
    (hc : x.opDepth + 3 ≤ c) :
    LRealizes (L.eqZeroOfAddSelf.gen x π) H c (s + 800 * (x.size + 1)) ([] ⟹ᶜ [.eq x (const 0)]) :=
  (L.eqZeroOfAddSelf.pack x π).2 h hc

namespace L

/-- `Cert.Example.mul_zero`. -/
def mulZero.pack (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ}, a.opDepth + 4 ≤ c →
      LRealizes ρ H c (4000 * (a.size + 1)) ([] ⟹ᶜ [.eq (mul a (const 0)) (const 0)])} :=
  ⟨_, fun {H c} hc => by
    have hΓ := depthList_nil_le (V := V) c
    have h1 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.addZero (const 0)) rfl rfl hΓ
      (by depth_tac)
    have h2 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.mulAdd a (const 0) (const 0)) rfl
      rfl hΓ (by depth_tac)
    have h3 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) a hΓ (by omega)) h1
      (by depth_tac)
    have h4 := LRealizes.eq_trans (LRealizes.eq_symm h2) h3
    have h5 := LRealizes.eq_zero_of_add_self h4 (by depth_tac)
    refine h5.mono_cost ?_
    simp [Atom.size, Expr.size]
    omega⟩

/-- The generator of `Example.mul_zero`. -/
def mulZero.gen (a : Expr V) : List (FStep V) := (mulZero.pack a).1

end L

@[blueprint "uni:example-mul-zero"
  (statement := /-- \emph{$a\cdot\underline0=\underline0$ without context, with the list
    named}, under the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_zero {H : Set (Judgement V)} {c : ℕ} (a : Expr V)
    (hc : a.opDepth + 4 ≤ c) :
    LRealizes (L.mulZero.gen a) H c (4000 * (a.size + 1))
      ([] ⟹ᶜ [.eq (mul a (const 0)) (const 0)]) :=
  (L.mulZero.pack a).2 hc

namespace L

/-- The base case of `Cert.Example.mul_sum` (the empty list). -/
def mulSum.base.pack (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList ([] : List (Expr V)) + ([] : List (Expr V)).length * (a.size + 1) + a.size + 4 ≤
        W → max a.opDepth (opDepthList ([] : List (Expr V))) + 4 ≤ c →
      LRealizes ρ H c (5000 * (([] : List (Expr V)).length + 1) * W)
        ([] ⟹ᶜ [.eq (mul a (sum [])) (sum (([] : List (Expr V)).map (mul a)))])} :=
  ⟨_, fun {H c W} hW hc => by
    have hΓ := depthList_nil_le (V := V) c
    have t1 : LRealizes _ H c _ ([] ⟹ᶜ [.eq (sum []) (const 0)]) :=
      LRealizes.tt_eq [] (sum []) (const 0) (by simp [vars, varsList]) (by simp [vars])
        (fun σ => by simp [eval, evalList]) (by depth_tac)
    have b1 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) a hΓ (by depth_tac)) t1
      (by depth_tac)
    have b2 := LRealizes.mul_zero (H := H) (c := c) a (by depth_tac)
    have b3 := LRealizes.eq_trans (LRealizes.eq_trans b1 b2) (LRealizes.eq_symm t1)
    refine b3.mono_cost ?_
    simp [Expr.size, sizeList] at hW ⊢
    omega⟩

/-- The step of `Cert.Example.mul_sum`, for the list `π` of the induction hypothesis. -/
def mulSum.step.pack (a : Expr V) (bs : List (Expr V)) (b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList (bs ++ [b]) + (bs ++ [b]).length * (a.size + 1) + a.size + 4 ≤ W →
      max a.opDepth (opDepthList (bs ++ [b])) + 4 ≤ c →
      LRealizes π H c (5000 * (bs.length + 1) * W)
        ([] ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))]) →
      LRealizes ρ H c (5000 * ((bs ++ [b]).length + 1) * W)
        ([] ⟹ᶜ [.eq (mul a (sum (bs ++ [b]))) (sum ((bs ++ [b]).map (mul a)))])} :=
  ⟨_, fun {H c W} hW hc ih' => by
    have hΓ := depthList_nil_le (V := V) c
    have hmap := (opDepthList_map_mul a bs).1
    have g1 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.sumSnoc bs b) rfl rfl hΓ
      (by depth_tac)
    have g2 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) a hΓ (by depth_tac)) g1
      (by depth_tac)
    have g3 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.mulAdd a (sum bs) b) rfl rfl hΓ
      (by depth_tac)
    have g4 := LRealizes.congr_add ih' (LRealizes.eq_refl (H := H) (mul a b) hΓ (by depth_tac))
      (by depth_tac)
    have g5 := LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
      (.sumSnoc (bs.map (mul a)) (mul a b)) rfl rfl hΓ (by depth_tac)
    have g6 := LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans g2 g3) g4)
      (LRealizes.eq_symm g5)
    rw [List.map_append, List.map_cons, List.map_nil]
    refine g6.mono_cost ?_
    have hlen : 5000 * ((bs ++ [b]).length + 1) * W
        = 5000 * (bs.length + 1) * W + 5000 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]; ring
    rw [hlen]
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size,
      sizeList_append, sizeList, sizeList_map_mul_left, List.length_append, List.length_cons,
      List.length_nil, add_mul, one_mul] at hW ⊢
    omega⟩

/-- The generator of the step of `Example.mul_sum`. -/
def mulSum.step.gen (a : Expr V) (bs : List (Expr V)) (b : Expr V) (π : List (FStep V)) :
    List (FStep V) :=
  (mulSum.step.pack a bs b π).1

/-- The generator of `Example.mul_sum` on the reversed list. -/
def mulSum.genR (a : Expr V) : List (Expr V) → List (FStep V)
  | [] => (mulSum.base.pack a).1
  | b :: r => mulSum.step.gen a r.reverse b (mulSum.genR a r)

/-- The generator of `Example.mul_sum`. -/
def mulSum.gen (a : Expr V) (bs : List (Expr V)) : List (FStep V) := mulSum.genR a bs.reverse

theorem mulSum.gen_snoc (a : Expr V) (bs : List (Expr V)) (b : Expr V) :
    mulSum.gen a (bs ++ [b]) = mulSum.step.gen a bs b (mulSum.gen a bs) := by
  simp only [mulSum.gen, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, mulSum.genR, List.reverse_reverse]

end L

@[blueprint "uni:example-mul-sum"
  (statement := /-- \emph{Scalar distributivity without context, with the list named.} Under
    the hypotheses and with the cost of the library's rule, the generator (a recursion on the
    list) realizes $\Rightarrow a\cdot\sum(b_1,\dots,b_n)=\sum(a\cdot b_1,\dots,a\cdot b_n)$. -/)]
theorem LRealizes.mul_sum {H : Set (Judgement V)} {c : ℕ} (a : Expr V) (bs : List (Expr V))
    {W : ℕ} (hW : sizeList bs + bs.length * (a.size + 1) + a.size + 4 ≤ W)
    (hc : max a.opDepth (opDepthList bs) + 4 ≤ c) :
    LRealizes (L.mulSum.gen a bs) H c (5000 * (bs.length + 1) * W)
      ([] ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))]) := by
  induction bs using List.reverseRecOn with
  | nil => exact (L.mulSum.base.pack a).2 hW hc
  | append_singleton bs b ih =>
    have hW' : sizeList bs + bs.length * (a.size + 1) + a.size + 4 ≤ W := by
      simp only [sizeList_append, sizeList, List.length_append, List.length_cons,
        List.length_nil, add_mul, one_mul] at hW
      omega
    have hmap := (opDepthList_map_mul a bs).1
    have ih' := ih hW' (by depth_tac)
    rw [L.mulSum.gen_snoc]
    exact (L.mulSum.step.pack a bs b (L.mulSum.gen a bs)).2 hW hc ih'

namespace L

/-- `Cert.Example.sum_mul`. -/
def sumMul.pack (as : List (Expr V)) (b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList as + as.length * (b.size + 1) + b.size + 4 ≤ W →
      max b.opDepth (opDepthList as) + 4 ≤ c →
      LRealizes ρ H c (6000 * (as.length + 1) * W)
        ([] ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))])} :=
  ⟨_, fun {H c W} hW hc => by
    have hΓ := depthList_nil_le (V := V) c
    have hmap := opDepthList_map_mul b as
    have c1 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.mulComm (sum as) b) rfl rfl hΓ
      (by depth_tac)
    have c2 := LRealizes.mul_sum (H := H) (c := c) b as hW hc
    have c3 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) as (mul b) (fun a => mul a b)
      _ (fun _ => 8 * W)
      (fun a ha => (LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.mulComm b a) rfl rfl hΓ (by
        have := opDepthList_le_iff.1 (le_refl (opDepthList as)) a ha
        depth_tac)).mono_cost (by
          have := size_le_sizeList ha
          simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
            Expr.size]
          omega))
      hΓ (by omega)
    have c4 := LRealizes.eq_trans (LRealizes.eq_trans c1 c2) c3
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
    nlinarith [h2, h4, h5]⟩

/-- The generator of `Example.sum_mul`. -/
def sumMul.gen (as : List (Expr V)) (b : Expr V) : List (FStep V) := (sumMul.pack as b).1

end L

@[blueprint "uni:example-sum-mul"
  (statement := /-- \emph{Right distributivity without context, with the list named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_mul {H : Set (Judgement V)} {c : ℕ} (as : List (Expr V)) (b : Expr V)
    {W : ℕ} (hW : sizeList as + as.length * (b.size + 1) + b.size + 4 ≤ W)
    (hc : max b.opDepth (opDepthList as) + 4 ≤ c) :
    LRealizes (L.sumMul.gen as b) H c (6000 * (as.length + 1) * W)
      ([] ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))]) :=
  (L.sumMul.pack as b).2 hW hc

end Example

/-! ### Sums and products of lists -/

section Wrappers

variable {V : Type u} [DecidableEq V] {H : Set (Judgement V)} {c : ℕ} {Γ : List (Atom V)}

/-- The generator of `sum_nil`: the generator of `Lists.big_nil` at the kind `.plus`. -/
def L.sumNil.gen (Γ : List (Atom V)) : List (FStep V) :=
  Lists.L.bigNil.gen .plus Γ

@[blueprint "uni:lrealizes-lists-sum-nil"
  (statement := /-- The rule \texttt{sum\_nil} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_nil (hΓ : Atom.depthList Γ ≤ c) (hc : 1 ≤ c) :
    LRealizes (L.sumNil.gen Γ) H c (Atom.sizeList Γ + 12) (Γ ⟹ᶜ [.eq (sum []) (const 0)]) :=
  Lists.LRealizes.big_nil .plus hΓ hc

/-- The generator of `prod_nil`: the generator of `Lists.big_nil` at the kind `.times`. -/
def L.prodNil.gen (Γ : List (Atom V)) : List (FStep V) :=
  Lists.L.bigNil.gen .times Γ

@[blueprint "uni:lrealizes-lists-prod-nil"
  (statement := /-- The rule \texttt{prod\_nil} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_nil (hΓ : Atom.depthList Γ ≤ c) (hc : 1 ≤ c) :
    LRealizes (L.prodNil.gen Γ) H c (Atom.sizeList Γ + 12) (Γ ⟹ᶜ [.eq (prod []) (const 1)]) :=
  Lists.LRealizes.big_nil .times hΓ hc

/-- The generator of `zero_add`: the generator of `Lists.unit_op` at the kind `.plus`. -/
def L.zeroAdd.gen (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  Lists.L.unitOp.gen .plus Γ a

@[blueprint "uni:lrealizes-lists-zero-add"
  (statement := /-- The rule \texttt{zero\_add} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.zero_add (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 1 ≤ c) :
    LRealizes (L.zeroAdd.gen Γ a) H c (50 * (a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (add (const 0) a) a]) :=
  Lists.LRealizes.unit_op .plus a hΓ hc

/-- The generator of `one_mul`: the generator of `Lists.unit_op` at the kind `.times`. -/
def L.oneMul.gen (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  Lists.L.unitOp.gen .times Γ a

@[blueprint "uni:lrealizes-lists-one-mul"
  (statement := /-- The rule \texttt{one\_mul} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.one_mul (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 1 ≤ c) :
    LRealizes (L.oneMul.gen Γ a) H c (50 * (a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (mul (const 1) a) a]) :=
  Lists.LRealizes.unit_op .times a hΓ hc

/-- The generator of `sum_singleton`: the generator of `Lists.big_singleton` at the kind `.plus`. -/
def L.sumSingleton.gen (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  Lists.L.bigSingleton.gen .plus Γ a

@[blueprint "uni:lrealizes-lists-sum-singleton"
  (statement := /-- The rule \texttt{sum\_singleton} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_singleton (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 2 ≤ c) :
    LRealizes (L.sumSingleton.gen Γ a) H c (200 * (a.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (sum [a]) a]) :=
  Lists.LRealizes.big_singleton .plus a hΓ hc

/-- The generator of `prod_singleton`:
the generator of `Lists.big_singleton` at the kind `.times`. -/
def L.prodSingleton.gen (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  Lists.L.bigSingleton.gen .times Γ a

@[blueprint "uni:lrealizes-lists-prod-singleton"
  (statement := /-- The rule \texttt{prod\_singleton} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_singleton (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 2 ≤ c) :
    LRealizes (L.prodSingleton.gen Γ a) H c (200 * (a.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (prod [a]) a]) :=
  Lists.LRealizes.big_singleton .times a hΓ hc

/-- The generator of `sum_pair`: the generator of `Lists.big_pair` at the kind `.plus`. -/
def L.sumPair.gen (Γ : List (Atom V)) (a b : Expr V) : List (FStep V) :=
  Lists.L.bigPair.gen .plus Γ a b

@[blueprint "uni:lrealizes-lists-sum-pair"
  (statement := /-- The rule \texttt{sum\_pair} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_pair (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 2 ≤ c) :
    LRealizes (L.sumPair.gen Γ a b) H c (400 * (a.size + b.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (sum [a, b]) (add a b)]) :=
  Lists.LRealizes.big_pair .plus a b hΓ hc

/-- The generator of `prod_pair`: the generator of `Lists.big_pair` at the kind `.times`. -/
def L.prodPair.gen (Γ : List (Atom V)) (a b : Expr V) : List (FStep V) :=
  Lists.L.bigPair.gen .times Γ a b

@[blueprint "uni:lrealizes-lists-prod-pair"
  (statement := /-- The rule \texttt{prod\_pair} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_pair (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 2 ≤ c) :
    LRealizes (L.prodPair.gen Γ a b) H c (400 * (a.size + b.size + Atom.sizeList Γ + 3))
      (Γ ⟹ᶜ [.eq (prod [a, b]) (mul a b)]) :=
  Lists.LRealizes.big_pair .times a b hΓ hc

/-- The generator of `sum_cons`: the generator of `Lists.big_cons` at the kind `.plus`. -/
def L.sumCons.gen (Γ : List (Atom V)) (a : Expr V) (bs : List (Expr V)) : List (FStep V) :=
  Lists.L.bigCons.gen .plus Γ a bs

@[blueprint "uni:lrealizes-lists-sum-cons"
  (statement := /-- The rule \texttt{sum\_cons} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_cons (a : Expr V) (bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth (opDepthList bs) + 3 ≤ c) :
    LRealizes (L.sumCons.gen Γ a bs) H c (1000 * (bs.length + 1) * (a.size + sizeList bs +
        Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (a :: bs)) (add a (sum bs))]) :=
  Lists.LRealizes.big_cons .plus a bs hΓ hc

/-- The generator of `prod_cons`: the generator of `Lists.big_cons` at the kind `.times`. -/
def L.prodCons.gen (Γ : List (Atom V)) (a : Expr V) (bs : List (Expr V)) : List (FStep V) :=
  Lists.L.bigCons.gen .times Γ a bs

@[blueprint "uni:lrealizes-lists-prod-cons"
  (statement := /-- The rule \texttt{prod\_cons} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_cons (a : Expr V) (bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth (opDepthList bs) + 3 ≤ c) :
    LRealizes (L.prodCons.gen Γ a bs) H c (1000 * (bs.length + 1) * (a.size + sizeList bs +
        Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (a :: bs)) (mul a (prod bs))]) :=
  Lists.LRealizes.big_cons .times a bs hΓ hc

/-- The generator of `sum_append`: the generator of `Lists.big_append` at the kind `.plus`. -/
def L.sumAppend.gen (Γ : List (Atom V)) (as bs : List (Expr V)) : List (FStep V) :=
  Lists.L.bigAppend.gen .plus Γ as bs

@[blueprint "uni:lrealizes-lists-sum-append"
  (statement := /-- The rule \texttt{sum\_append} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_append (as bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList as) (opDepthList bs) + 3 ≤ c) :
    LRealizes (L.sumAppend.gen Γ as bs) H c (400 * (bs.length + 1) * (sizeList as + sizeList bs +
        Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (as ++ bs)) (add (sum as) (sum bs))]) :=
  Lists.LRealizes.big_append .plus as bs le_rfl hΓ hc

/-- The generator of `prod_append`: the generator of `Lists.big_append` at the kind `.times`. -/
def L.prodAppend.gen (Γ : List (Atom V)) (as bs : List (Expr V)) : List (FStep V) :=
  Lists.L.bigAppend.gen .times Γ as bs

@[blueprint "uni:lrealizes-lists-prod-append"
  (statement := /-- The rule \texttt{prod\_append} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_append (as bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList as) (opDepthList bs) + 3 ≤ c) :
    LRealizes (L.prodAppend.gen Γ as bs) H c (400 * (bs.length + 1) * (sizeList as + sizeList bs +
        Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (as ++ bs)) (mul (prod as) (prod bs))]) :=
  Lists.LRealizes.big_append .times as bs le_rfl hΓ hc

/-- The generator of `sum_flatten`: the generator of `Lists.big_flatten` at the kind `.plus`. -/
def L.sumFlatten.gen (Γ : List (Atom V)) (ls : List (List (Expr V))) : List (FStep V) :=
  Lists.L.bigFlatten.gen .plus Γ ls

@[blueprint "uni:lrealizes-groupflatten"
  (statement := /-- The rule \texttt{sum\_flatten} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_flatten (ls : List (List (Expr V))) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList ls.flatten + 3 ≤ c) :
    LRealizes (L.sumFlatten.gen Γ ls) H c (700 * (ls.flatten.length + ls.length + 1) *
        (sizeList ls.flatten + ls.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (ls.map sum)) (sum ls.flatten)]) :=
  Lists.LRealizes.big_flatten .plus ls le_rfl hΓ hc

/-- The generator of `prod_flatten`: the generator of `Lists.big_flatten` at the kind `.times`. -/
def L.prodFlatten.gen (Γ : List (Atom V)) (ls : List (List (Expr V))) : List (FStep V) :=
  Lists.L.bigFlatten.gen .times Γ ls

@[blueprint "uni:lrealizes-lists-prod-flatten"
  (statement := /-- The rule \texttt{prod\_flatten} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_flatten (ls : List (List (Expr V))) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList ls.flatten + 3 ≤ c) :
    LRealizes (L.prodFlatten.gen Γ ls) H c (700 * (ls.flatten.length + ls.length + 1) *
        (sizeList ls.flatten + ls.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (ls.map prod)) (prod ls.flatten)]) :=
  Lists.LRealizes.big_flatten .times ls le_rfl hΓ hc

/-- The generator of `sum_flatMap`: the generator of `Lists.big_flat_map` at the kind `.plus`. -/
def L.sumFlatMap.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (f : ι → List (Expr V)) : List
    (FStep V) :=
  Lists.L.bigFlatMap.gen .plus Γ l f

@[blueprint "uni:lrealizes-lists-sum-flatmap"
  (statement := /-- The rule \texttt{sum\_flatMap} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_flatMap {ι : Type*} (l : List ι) (f : ι → List (Expr V))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    LRealizes (L.sumFlatMap.gen Γ l f) H c (700 * ((l.flatMap f).length + l.length + 1) *
        (sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => sum (f i))) (sum (l.flatMap f))]) :=
  Lists.LRealizes.big_flatMap .plus l f hΓ hc

/-- The generator of `prod_flatMap`: the generator of `Lists.big_flat_map` at the kind `.times`. -/
def L.prodFlatMap.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (f : ι → List (Expr V)) : List
    (FStep V) :=
  Lists.L.bigFlatMap.gen .times Γ l f

@[blueprint "uni:lrealizes-lists-prod-flatmap"
  (statement := /-- The rule \texttt{prod\_flatMap} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_flatMap {ι : Type*} (l : List ι) (f : ι → List (Expr V))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.flatMap f) + 3 ≤ c) :
    LRealizes (L.prodFlatMap.gen Γ l f) H c (700 * ((l.flatMap f).length + l.length + 1) *
        (sizeList (l.flatMap f) + l.length + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (l.map fun i => prod (f i))) (prod (l.flatMap f))]) :=
  Lists.LRealizes.big_flatMap .times l f hΓ hc

/-- The generator of `sum_perm`: the generator of `Lists.big_perm` at the kind `.plus`. -/
def L.sumPerm.gen (Γ : List (Atom V)) (as bs : List (Expr V)) : List (FStep V) :=
  Lists.L.bigPerm.gen .plus Γ as bs

@[blueprint "uni:lrealizes-lists-sum-perm"
  (statement := /-- The rule \texttt{sum\_perm} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_perm {as bs : List (Expr V)} (hp : as.Perm bs) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList as + 3 ≤ c) :
    LRealizes (L.sumPerm.gen Γ as bs) H c (600 * (as.length + 1) ^ 2 * (sizeList as +
        Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum as) (sum bs)]) :=
  Lists.LRealizes.big_perm .plus hp le_rfl hΓ hc

/-- The generator of `prod_perm`: the generator of `Lists.big_perm` at the kind `.times`. -/
def L.prodPerm.gen (Γ : List (Atom V)) (as bs : List (Expr V)) : List (FStep V) :=
  Lists.L.bigPerm.gen .times Γ as bs

@[blueprint "uni:lrealizes-lists-prod-perm"
  (statement := /-- The rule \texttt{prod\_perm} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_perm {as bs : List (Expr V)} (hp : as.Perm bs) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList as + 3 ≤ c) :
    LRealizes (L.prodPerm.gen Γ as bs) H c (600 * (as.length + 1) ^ 2 * (sizeList as +
        Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod as) (prod bs)]) :=
  Lists.LRealizes.big_perm .times hp le_rfl hΓ hc

/-- The generator of `sum_add`: the generator of `Lists.big_op` at the kind `.plus`. -/
def L.sumAdd.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (a b : ι → Expr V) : List (FStep V) :=
  Lists.L.bigOp.gen .plus Γ l a b

@[blueprint "uni:lrealizes-lists-sum-add"
  (statement := /-- The rule \texttt{sum\_add} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_add {ι : Type*} (l : List ι) (a b : ι → Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c) :
    LRealizes (L.sumAdd.gen Γ l a b) H c (9000 * (l.length + 1) ^ 2 *
        (sizeList (l.map a) + sizeList (l.map b) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => add (a i) (b i)))
        (add (sum (l.map a)) (sum (l.map b)))]) :=
  Lists.LRealizes.big_op .plus l a b le_rfl hΓ hc

/-- The generator of `prod_mul_prod`: the generator of `Lists.big_op` at the kind `.times`. -/
def L.prodMulProd.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (a b : ι → Expr V) : List
    (FStep V) :=
  Lists.L.bigOp.gen .times Γ l a b

@[blueprint "uni:lrealizes-lists-prod-mul-prod"
  (statement := /-- The rule \texttt{prod\_mul\_prod} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_mul_prod {ι : Type*} (l : List ι) (a b : ι → Expr V) (hΓ : Atom.depthList Γ
    ≤ c)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 3 ≤ c) :
    LRealizes (L.prodMulProd.gen Γ l a b) H c (9000 * (l.length + 1) ^ 2 *
        (sizeList (l.map a) + sizeList (l.map b) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (l.map fun i => mul (a i) (b i)))
        (mul (prod (l.map a)) (prod (l.map b)))]) :=
  Lists.LRealizes.big_op .times l a b le_rfl hΓ hc

/-- The generator of `sum_zero`: the generator of `Lists.big_unit` at the kind `.plus`. -/
def L.sumZero.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (a : ι → Expr V) (π : ι → List
    (FStep V)) : List (FStep V) :=
  Lists.L.bigUnit.gen .plus Γ l a π

@[blueprint "uni:lrealizes-lists-sum-zero"
  (statement := /-- The rule \texttt{sum\_zero} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_zero {ι : Type*} (l : List ι) (a : ι → Expr V) (π : ι → List (FStep V)) (t :
    ι → ℕ)
    (h : ∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (const 0)]))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.map a) + 1 ≤ c) :
    LRealizes (L.sumZero.gen Γ l a π) H c ((l.map t).sum +
        80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map a)) (const 0)]) :=
  Lists.LRealizes.big_unit .plus l a π t h hΓ hc

/-- The generator of `prod_one`: the generator of `Lists.big_unit` at the kind `.times`. -/
def L.prodOne.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (a : ι → Expr V) (π : ι → List
    (FStep V)) : List (FStep V) :=
  Lists.L.bigUnit.gen .times Γ l a π

@[blueprint "uni:lrealizes-lists-prod-one"
  (statement := /-- The rule \texttt{prod\_one} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_one {ι : Type*} (l : List ι) (a : ι → Expr V) (π : ι → List (FStep V)) (t :
    ι → ℕ)
    (h : ∀ j ∈ l, LRealizes (π j) H c (t j) (Γ ⟹ᶜ [.eq (a j) (const 1)]))
    (hΓ : Atom.depthList Γ ≤ c) (hc : opDepthList (l.map a) + 1 ≤ c) :
    LRealizes (L.prodOne.gen Γ l a π) H c ((l.map t).sum +
        80 * (l.length + 1) * (sizeList (l.map a) + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (l.map a)) (const 1)]) :=
  Lists.LRealizes.big_unit .times l a π t h hΓ hc

/-- The generator of `sum_comm`: the generator of `Lists.big_comm` at the kind `.plus`. -/
def L.sumComm.gen (Γ : List (Atom V)) {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr
    V) : List (FStep V) :=
  Lists.L.bigComm.gen .plus Γ l₁ l₂ a

@[blueprint "uni:lrealizes-lists-sum-comm"
  (statement := /-- The rule \texttt{sum\_comm} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.sum_comm {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) {d : ℕ}
    (hd : ∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c)
    (hc : d + 3 ≤ c) :
    LRealizes (L.sumComm.gen Γ l₁ l₂ a) H c (2500 * ((l₁.length + 1) * (l₂.length + 1)) ^ 2 *
        (sizeList (l₁.map fun i => sum (l₂.map fun j => a i j)) + l₂.length +
          Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l₁.map fun i => sum (l₂.map fun j => a i j)))
        (sum (l₂.map fun j => sum (l₁.map fun i => a i j)))]) :=
  Lists.LRealizes.big_comm .plus l₁ l₂ a hd hΓ hc

/-- The generator of `prod_comm`: the generator of `Lists.big_comm` at the kind `.times`. -/
def L.prodComm.gen (Γ : List (Atom V)) {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr
    V) : List (FStep V) :=
  Lists.L.bigComm.gen .times Γ l₁ l₂ a

@[blueprint "uni:lrealizes-lists-prod-comm"
  (statement := /-- The rule \texttt{prod\_comm} of the library \emph{with the list named}: the
    generator of the rule for a kind realizes it, under the hypotheses and with the cost of
    the library's rule. -/)]
theorem LRealizes.prod_comm {ι κ : Type*} (l₁ : List ι) (l₂ : List κ) (a : ι → κ → Expr V) {d : ℕ}
    (hd : ∀ i ∈ l₁, ∀ j ∈ l₂, (a i j).opDepth ≤ d) (hΓ : Atom.depthList Γ ≤ c)
    (hc : d + 3 ≤ c) :
    LRealizes (L.prodComm.gen Γ l₁ l₂ a) H c (2500 * ((l₁.length + 1) * (l₂.length + 1)) ^ 2 *
        (sizeList (l₁.map fun i => prod (l₂.map fun j => a i j)) + l₂.length +
          Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (prod (l₁.map fun i => prod (l₂.map fun j => a i j)))
        (prod (l₂.map fun j => prod (l₁.map fun i => a i j)))]) :=
  Lists.LRealizes.big_comm .times l₁ l₂ a hd hΓ hc

/-! ### Ring consequences under a context -/

namespace L

/-- `Cert.Derives.neg_add_cancel`. -/
def negAddCancel.pack (Γ : List (Atom V)) (b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      b.opDepth + 2 ≤ c →
      LRealizes ρ H c (100 * (b.size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq (add (neg b) b) (const 0)])} :=
  ⟨_, fun {H c} hΓ hc => by
    have f1 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addComm (neg b) b) rfl rfl hΓ (by
        depth_tac)
    have f2 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)
    refine (LRealizes.eq_trans f1 f2).mono_cost ?_
    cost_tac⟩

/-- The generator of `neg_add_cancel`. -/
def negAddCancel.gen (Γ : List (Atom V)) (b : Expr V) : List (FStep V) :=
  (negAddCancel.pack Γ b).1

end L

@[blueprint "uni:lrealizes-lists-neg-add-cancel"
  (statement := /-- The rule \texttt{neg\_add\_cancel} of the library \emph{with the list named},
      under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.neg_add_cancel (b : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : b.opDepth + 2 ≤ c) :
    LRealizes (L.negAddCancel.gen Γ b) H c (100 * (b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (add (neg b) b) (const 0)]) :=
  (L.negAddCancel.pack Γ b).2 hΓ hc

namespace L

/-- `Cert.Derives.sub_eq_zero_of_eq`. -/
def subEqZeroOfEq.pack (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq a b]) →
      max (a.opDepth + 1) (b.opDepth + 2) ≤ c →
      LRealizes ρ H c (s + 100 * (a.size + b.size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq (add a (neg b)) (const 0)])} :=
  ⟨_, fun {H c s} h hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h
    have e1 := LRealizes.congr_add h (LRealizes.eq_refl (H := H) (neg b) hΓ (by depth_tac)) (by
        depth_tac)
    have e2 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)
    refine (LRealizes.eq_trans e1 e2).mono_cost ?_
    cost_tac⟩

/-- The generator of `sub_eq_zero_of_eq`. -/
def subEqZeroOfEq.gen (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (subEqZeroOfEq.pack Γ a b π).1

end L

@[blueprint "uni:lrealizes-lists-sub-eq-zero-of-eq"
  (statement := /-- The rule \texttt{sub\_eq\_zero\_of\_eq} of the library \emph{with the list
      named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sub_eq_zero_of_eq {s : ℕ} {a b : Expr V} {π : List (FStep V)} (h : LRealizes π H
    c s (Γ ⟹ᶜ [.eq a b]))
    (hc : max (a.opDepth + 1) (b.opDepth + 2) ≤ c) :
    LRealizes (L.subEqZeroOfEq.gen Γ a b π) H c (s + 100 * (a.size + b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (add a (neg b)) (const 0)]) :=
  (L.subEqZeroOfEq.pack Γ a b π).2 h hc

namespace L

/-- `Cert.Derives.eq_of_sub_eq_zero`. -/
def eqOfSubEqZero.pack (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq (add a (neg b)) (const 0)]) →
      max (a.opDepth + 2) (b.opDepth + 3) ≤ c →
      LRealizes ρ H c (s + 700 * (a.size + b.size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq a b])} :=
  ⟨_, fun {H c s} h hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h
    have q1 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero a) rfl rfl
        hΓ
      (by depth_tac))
    have q2 := LRealizes.congr_add (LRealizes.eq_refl (H := H) a hΓ (by depth_tac))
      (LRealizes.eq_symm (LRealizes.neg_add_cancel (H := H) (c := c) (Γ := Γ) b hΓ (by
          depth_tac))) (by depth_tac)
    have q3 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc a (neg b)
        b) rfl rfl hΓ
      (by depth_tac))
    have q4 := LRealizes.congr_add h (LRealizes.eq_refl (H := H) b hΓ (by depth_tac)) (by depth_tac)
    have q5 := LRealizes.zero_add (H := H) (c := c) (Γ := Γ) b hΓ (by depth_tac)
    refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans q1 q2)
        q3) q4) q5).mono_cost ?_
    cost_tac⟩

/-- The generator of `eq_of_sub_eq_zero`. -/
def eqOfSubEqZero.gen (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (eqOfSubEqZero.pack Γ a b π).1

end L

@[blueprint "uni:lrealizes-lists-eq-of-sub-eq-zero"
  (statement := /-- The rule \texttt{eq\_of\_sub\_eq\_zero} of the library \emph{with the list
      named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_of_sub_eq_zero {s : ℕ} {a b : Expr V} {π : List (FStep V)}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (add a (neg b)) (const 0)]))
    (hc : max (a.opDepth + 2) (b.opDepth + 3) ≤ c) :
    LRealizes (L.eqOfSubEqZero.gen Γ a b π) H c (s + 700 * (a.size + b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq a b]) :=
  (L.eqOfSubEqZero.pack Γ a b π).2 h hc

namespace L

/-- `Cert.Derives.eq_neg_of_add_eq_zero`. -/
def eqNegOfAddEqZero.pack (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq (add a b) (const 0)]) →
      max (a.opDepth + 3) (b.opDepth + 2) ≤ c →
      LRealizes ρ H c (s + 700 * (a.size + b.size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq b (neg a)])} :=
  ⟨_, fun {H c s} h hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h
    have q1 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero b) rfl rfl
        hΓ
      (by depth_tac))
    have q2 := LRealizes.congr_add (LRealizes.eq_refl (H := H) b hΓ (by depth_tac))
      (LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg a) rfl rfl hΓ (by
          depth_tac)))
      (by depth_tac)
    have q3 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc b a (neg
        a)) rfl rfl hΓ
      (by depth_tac))
    have q4 := LRealizes.congr_add
      (LRealizes.eq_trans (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addComm b a) rfl rfl hΓ
          (by depth_tac)) h)
      (LRealizes.eq_refl (H := H) (neg a) hΓ (by depth_tac)) (by depth_tac)
    have q5 := LRealizes.zero_add (H := H) (c := c) (Γ := Γ) (neg a) hΓ (by depth_tac)
    refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans q1 q2)
        q3) q4) q5).mono_cost ?_
    cost_tac⟩

/-- The generator of `eq_neg_of_add_eq_zero`. -/
def eqNegOfAddEqZero.gen (Γ : List (Atom V)) (a b : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (eqNegOfAddEqZero.pack Γ a b π).1

end L

@[blueprint "uni:lrealizes-lists-eq-neg-of-add-eq-zero"
  (statement := /-- The rule \texttt{eq\_neg\_of\_add\_eq\_zero} of the library \emph{with the
      list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_neg_of_add_eq_zero {s : ℕ} {a b : Expr V} {π : List (FStep V)}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (add a b) (const 0)]))
    (hc : max (a.opDepth + 3) (b.opDepth + 2) ≤ c) :
    LRealizes (L.eqNegOfAddEqZero.gen Γ a b π) H c (s + 700 * (a.size + b.size + Atom.sizeList Γ +
        2))
      (Γ ⟹ᶜ [.eq b (neg a)]) :=
  (L.eqNegOfAddEqZero.pack Γ a b π).2 h hc

namespace L

/-- `Cert.Derives.eq_sub_of_add_eq`. -/
def eqSubOfAddEq.pack (Γ : List (Atom V)) (a b d : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq (add a b) d]) →
      max (max (a.opDepth + 2) (b.opDepth + 3)) (d.opDepth + 1) ≤ c →
      LRealizes ρ H c (s + 700 * (a.size + b.size + d.size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq a (add d (neg b))])} :=
  ⟨_, fun {H c s} h hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h
    have q1 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero a) rfl rfl
        hΓ
      (by depth_tac))
    have q2 := LRealizes.congr_add (LRealizes.eq_refl (H := H) a hΓ (by depth_tac))
      (LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by
          depth_tac)))
      (by depth_tac)
    have q3 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc a b (neg
        b)) rfl rfl hΓ
      (by depth_tac))
    have q4 := LRealizes.congr_add h (LRealizes.eq_refl (H := H) (neg b) hΓ (by depth_tac)) (by
        depth_tac)
    refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans q1 q2) q3) q4).mono_cost ?_
    cost_tac⟩

/-- The generator of `eq_sub_of_add_eq`. -/
def eqSubOfAddEq.gen (Γ : List (Atom V)) (a b d : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (eqSubOfAddEq.pack Γ a b d π).1

end L

@[blueprint "uni:lrealizes-lists-eq-sub-of-add-eq"
  (statement := /-- The rule \texttt{eq\_sub\_of\_add\_eq} of the library \emph{with the list
      named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_sub_of_add_eq {s : ℕ} {a b d : Expr V} {π : List (FStep V)}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (add a b) d]))
    (hc : max (max (a.opDepth + 2) (b.opDepth + 3)) (d.opDepth + 1) ≤ c) :
    LRealizes (L.eqSubOfAddEq.gen Γ a b d π) H c (s + 700 * (a.size + b.size + d.size +
        Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq a (add d (neg b))]) :=
  (L.eqSubOfAddEq.pack Γ a b d π).2 h hc

namespace L

/-- `Cert.Derives.add_eq_of_eq_sub`. -/
def addEqOfEqSub.pack (Γ : List (Atom V)) (a b d : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      LRealizes π H c s (Γ ⟹ᶜ [.eq a (add d (neg b))]) →
      max (max (a.opDepth + 1) (b.opDepth + 3)) (d.opDepth + 2) ≤ c →
      LRealizes ρ H c (s + 700 * (a.size + b.size + d.size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq (add a b) d])} :=
  ⟨_, fun {H c s} h hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h
    have q1 := LRealizes.congr_add h (LRealizes.eq_refl (H := H) b hΓ (by depth_tac)) (by depth_tac)
    have q2 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addAssoc d (neg b) b) rfl rfl hΓ
      (by depth_tac)
    have q3 := LRealizes.congr_add (LRealizes.eq_refl (H := H) d hΓ (by depth_tac))
      (LRealizes.neg_add_cancel (H := H) (c := c) (Γ := Γ) b hΓ (by depth_tac)) (by depth_tac)
    have q4 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addZero d) rfl rfl hΓ (by depth_tac)
    refine (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans q1 q2) q3) q4).mono_cost ?_
    cost_tac⟩

/-- The generator of `add_eq_of_eq_sub`. -/
def addEqOfEqSub.gen (Γ : List (Atom V)) (a b d : Expr V) (π : List (FStep V)) : List (FStep V) :=
  (addEqOfEqSub.pack Γ a b d π).1

end L

@[blueprint "uni:lrealizes-lists-add-eq-of-eq-sub"
  (statement := /-- The rule \texttt{add\_eq\_of\_eq\_sub} of the library \emph{with the list
      named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.add_eq_of_eq_sub {s : ℕ} {a b d : Expr V} {π : List (FStep V)}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq a (add d (neg b))]))
    (hc : max (max (a.opDepth + 1) (b.opDepth + 3)) (d.opDepth + 2) ≤ c) :
    LRealizes (L.addEqOfEqSub.gen Γ a b d π) H c (s + 700 * (a.size + b.size + d.size +
        Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (add a b) d]) :=
  (L.addEqOfEqSub.pack Γ a b d π).2 h hc

namespace L

/-- `Cert.Derives.mul_zero`. -/
def mulZero.pack (Γ : List (Atom V)) (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      a.opDepth + 4 ≤ c →
      LRealizes ρ H c (4010 * (a.size + Atom.sizeList Γ + 1))
        (Γ ⟹ᶜ [.eq (mul a (const 0)) (const 0)])} :=
  ⟨_, fun {H c} hΓ hc => by
    refine (Lists.LRealizes.weaken (Example.LRealizes.mul_zero (H := H) (c := c) a hc)
        hΓ).mono_cost ?_
    cost_tac⟩

/-- The generator of `mul_zero`. -/
def mulZero.gen (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  (mulZero.pack Γ a).1

end L

@[blueprint "uni:lrealizes-lists-mul-zero"
  (statement := /-- The rule \texttt{mul\_zero} of the library \emph{with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_zero (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 4 ≤ c) :
    LRealizes (L.mulZero.gen Γ a) H c (4010 * (a.size + Atom.sizeList Γ + 1))
      (Γ ⟹ᶜ [.eq (mul a (const 0)) (const 0)]) :=
  (L.mulZero.pack Γ a).2 hΓ hc

namespace L

/-- `Cert.Derives.zero_mul`. -/
def zeroMul.pack (Γ : List (Atom V)) (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      a.opDepth + 4 ≤ c →
      LRealizes ρ H c (4200 * (a.size + Atom.sizeList Γ + 1))
        (Γ ⟹ᶜ [.eq (mul (const 0) a) (const 0)])} :=
  ⟨_, fun {H c} hΓ hc => by
    have ha := a.size_pos
    have z1 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm (const 0) a) rfl rfl hΓ
      (by depth_tac)
    have z2 := LRealizes.mul_zero (H := H) (c := c) (Γ := Γ) a hΓ hc
    refine (LRealizes.eq_trans z1 z2).mono_cost ?_
    cost_tac⟩

/-- The generator of `zero_mul`. -/
def zeroMul.gen (Γ : List (Atom V)) (a : Expr V) : List (FStep V) :=
  (zeroMul.pack Γ a).1

end L

@[blueprint "uni:lrealizes-lists-zero-mul"
  (statement := /-- The rule \texttt{zero\_mul} of the library \emph{with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.zero_mul (a : Expr V) (hΓ : Atom.depthList Γ ≤ c) (hc : a.opDepth + 4 ≤ c) :
    LRealizes (L.zeroMul.gen Γ a) H c (4200 * (a.size + Atom.sizeList Γ + 1))
      (Γ ⟹ᶜ [.eq (mul (const 0) a) (const 0)]) :=
  (L.zeroMul.pack Γ a).2 hΓ hc

namespace L

/-- `Cert.Derives.mul_neg`. -/
def mulNeg.pack (Γ : List (Atom V)) (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      max a.opDepth b.opDepth + 4 ≤ c →
      LRealizes ρ H c (6000 * (a.size + b.size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq (mul a (neg b)) (neg (mul a b))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have m1 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAdd a b (neg
        b)) rfl rfl hΓ
      (by depth_tac))
    have m2 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) a hΓ (by depth_tac))
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)) (by
          depth_tac)
    have m3 := LRealizes.mul_zero (H := H) (c := c) (Γ := Γ) a hΓ (by depth_tac)
    have m4 := LRealizes.eq_neg_of_add_eq_zero (LRealizes.eq_trans (LRealizes.eq_trans m1 m2) m3)
        (by depth_tac)
    refine m4.mono_cost ?_
    cost_tac⟩

/-- The generator of `mul_neg`. -/
def mulNeg.gen (Γ : List (Atom V)) (a b : Expr V) : List (FStep V) :=
  (mulNeg.pack Γ a b).1

end L

@[blueprint "uni:lrealizes-lists-mul-neg"
  (statement := /-- The rule \texttt{mul\_neg} of the library \emph{with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_neg (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 4 ≤ c) :
    LRealizes (L.mulNeg.gen Γ a b) H c (6000 * (a.size + b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (mul a (neg b)) (neg (mul a b))]) :=
  (L.mulNeg.pack Γ a b).2 hΓ hc

namespace L

/-- `Cert.Derives.neg_mul`. -/
def negMul.pack (Γ : List (Atom V)) (a b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      max a.opDepth b.opDepth + 4 ≤ c →
      LRealizes ρ H c (6300 * (a.size + b.size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq (mul (neg a) b) (neg (mul a b))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have n1 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm (neg a) b) rfl rfl hΓ (by
        depth_tac)
    have n2 := LRealizes.mul_neg (H := H) (c := c) (Γ := Γ) b a hΓ (by depth_tac)
    have n3 := LRealizes.congr_neg
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulComm b a) rfl rfl hΓ (by depth_tac)) (by
          depth_tac)
    refine (LRealizes.eq_trans (LRealizes.eq_trans n1 n2) n3).mono_cost ?_
    cost_tac⟩

/-- The generator of `neg_mul`. -/
def negMul.gen (Γ : List (Atom V)) (a b : Expr V) : List (FStep V) :=
  (negMul.pack Γ a b).1

end L

@[blueprint "uni:lrealizes-lists-neg-mul"
  (statement := /-- The rule \texttt{neg\_mul} of the library \emph{with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.neg_mul (a b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth b.opDepth + 4 ≤ c) :
    LRealizes (L.negMul.gen Γ a b) H c (6300 * (a.size + b.size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq (mul (neg a) b) (neg (mul a b))]) :=
  (L.negMul.pack Γ a b).2 hΓ hc

namespace L

/-- `Cert.Derives.eq_of_const_mul_eq`. -/
def eqOfConstMulEq.pack (Γ : List (Atom V)) (k : ℤ) (a b : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c s : ℕ},
      k ≠ 0 →
      LRealizes π H c s (Γ ⟹ᶜ [.eq (mul (const k) a) (mul (const k) b)]) →
      max a.opDepth b.opDepth + 3 ≤ c →
      LRealizes ρ H c (s + 2000 * (a.size + b.size + (const k : Expr V).size + Atom.sizeList Γ + 2))
        (Γ ⟹ᶜ [.eq a b])} :=
  ⟨_, fun {H c s} hk h hc => by
    obtain ⟨hΓ, _, _⟩ := LRealizes.depth_eq h
    have z1 := LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAdd (const k) a (neg b)) rfl rfl hΓ
      (by depth_tac)
    have z2 := LRealizes.congr_add h (LRealizes.eq_refl (H := H) (mul (const k) (neg b)) hΓ (by
        depth_tac))
      (by depth_tac)
    have z3 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.mulAdd (const k) b
        (neg b)) rfl rfl
      hΓ (by depth_tac))
    have z4 := LRealizes.congr_mul (LRealizes.eq_refl (H := H) (const k) hΓ (by depth_tac))
      (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg b) rfl rfl hΓ (by depth_tac)) (by
          depth_tac)
    have z5 := LRealizes.closed_eq (H := H) (c := c) (Γ := Γ) (mul (const k) (const 0)) (const 0)
      (by simp [vars]) rfl (fun σ => by simp [eval]) hΓ (by depth_tac)
    have z6 := LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans (LRealizes.eq_trans z1
        z2) z3) z4) z5
    have z7 := LRealizes.eq_zero_of_const_mul hk z6
    have z8 := LRealizes.eq_of_sub_eq_zero z7 (by depth_tac)
    refine z8.mono_cost ?_
    cost_tac⟩

/-- The generator of `eq_of_const_mul_eq`. -/
def eqOfConstMulEq.gen (Γ : List (Atom V)) (k : ℤ) (a b : Expr V) (π : List (FStep V)) : List
    (FStep V) :=
  (eqOfConstMulEq.pack Γ k a b π).1

end L

@[blueprint "uni:lrealizes-lists-eq-of-const-mul-eq"
  (statement := /-- The rule \texttt{eq\_of\_const\_mul\_eq} of the library \emph{with the list
      named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.eq_of_const_mul_eq {s : ℕ} {k : ℤ} (hk : k ≠ 0) {a b : Expr V} {π : List (FStep
    V)}
    (h : LRealizes π H c s (Γ ⟹ᶜ [.eq (mul (const k) a) (mul (const k) b)]))
    (hc : max a.opDepth b.opDepth + 3 ≤ c) :
    LRealizes (L.eqOfConstMulEq.gen Γ k a b π) H c (s + 2000 * (a.size + b.size + (const k : Expr
        V).size + Atom.sizeList Γ + 2))
      (Γ ⟹ᶜ [.eq a b]) :=
  (L.eqOfConstMulEq.pack Γ k a b π).2 hk h hc

namespace L

/-- `Cert.Derives.mul_sum`. -/
def mulSum.pack (Γ : List (Atom V)) (a : Expr V) (bs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      max a.opDepth (opDepthList bs) + 4 ≤ c →
      LRealizes ρ H c (5002 * (bs.length + 1) *
          (sizeList bs + bs.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))])} :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨W, hW⟩ : ∃ W, W = sizeList bs + bs.length * (a.size + 1) + a.size +
        Atom.sizeList Γ + 4 := ⟨_, rfl⟩
    rw [← hW]
    have h := Example.LRealizes.mul_sum (H := H) (c := c) a bs (W := W) (by omega) hc
    refine (Lists.LRealizes.weaken h hΓ).mono_cost ?_
    have h1 := Example.sizeList_map_mul_left a bs
    have h2 : 5002 * (bs.length + 1) * W =
        5000 * (bs.length + 1) * W + 2 * ((bs.length + 1) * W) := by ring
    have h3 : W ≤ (bs.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    rw [h2]
    cost_tac⟩

/-- The generator of `mul_sum`. -/
def mulSum.gen (Γ : List (Atom V)) (a : Expr V) (bs : List (Expr V)) : List (FStep V) :=
  (mulSum.pack Γ a bs).1

end L

@[blueprint "uni:lrealizes-lists-mul-sum"
  (statement := /-- The rule \texttt{mul\_sum} of the library \emph{with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.mul_sum (a : Expr V) (bs : List (Expr V)) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max a.opDepth (opDepthList bs) + 4 ≤ c) :
    LRealizes (L.mulSum.gen Γ a bs) H c (5002 * (bs.length + 1) *
          (sizeList bs + bs.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (mul a (sum bs)) (sum (bs.map (mul a)))]) :=
  (L.mulSum.pack Γ a bs).2 hΓ hc

namespace L

/-- `Cert.Derives.sum_mul`. -/
def sumMul.pack (Γ : List (Atom V)) (as : List (Expr V)) (b : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      max b.opDepth (opDepthList as) + 4 ≤ c →
      LRealizes ρ H c (6002 * (as.length + 1) *
          (sizeList as + as.length * (b.size + 1) + b.size + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))])} :=
  ⟨_, fun {H c} hΓ hc => by
    obtain ⟨W, hW⟩ : ∃ W, W = sizeList as + as.length * (b.size + 1) + b.size +
        Atom.sizeList Γ + 4 := ⟨_, rfl⟩
    rw [← hW]
    have h := Example.LRealizes.sum_mul (H := H) (c := c) as b (W := W) (by omega) hc
    refine (Lists.LRealizes.weaken h hΓ).mono_cost ?_
    have h1 := Example.sizeList_map_mul_right b as
    have h2 : 6002 * (as.length + 1) * W =
        6000 * (as.length + 1) * W + 2 * ((as.length + 1) * W) := by ring
    have h3 : W ≤ (as.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    rw [h2]
    cost_tac⟩

/-- The generator of `sum_mul`. -/
def sumMul.gen (Γ : List (Atom V)) (as : List (Expr V)) (b : Expr V) : List (FStep V) :=
  (sumMul.pack Γ as b).1

end L

@[blueprint "uni:lrealizes-lists-sum-mul"
  (statement := /-- The rule \texttt{sum\_mul} of the library \emph{with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_mul (as : List (Expr V)) (b : Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : max b.opDepth (opDepthList as) + 4 ≤ c) :
    LRealizes (L.sumMul.gen Γ as b) H c (6002 * (as.length + 1) *
          (sizeList as + as.length * (b.size + 1) + b.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (mul (sum as) b) (sum (as.map fun a => mul a b))]) :=
  (L.sumMul.pack Γ as b).2 hΓ hc

namespace L

/-- `Cert.Derives.sum_const_mul`. -/
def sumConstMul.pack (Γ : List (Atom V)) {ι : Type*} (l : List ι) (a : Expr V) (b : ι → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      max a.opDepth (opDepthList (l.map b)) + 4 ≤ c →
      LRealizes ρ H c (5100 * (l.length + 1) *
          (sizeList (l.map b) + l.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (sum (l.map fun i => mul a (b i))) (mul a (sum (l.map b)))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have e : (l.map b).map (mul a) = l.map fun i => mul a (b i) := by
      rw [List.map_map]
      rfl
    have h := LRealizes.eq_symm (LRealizes.mul_sum (H := H) (c := c) (Γ := Γ) a (l.map b) hΓ hc)
    have h1 := Example.sizeList_map_mul_left a (l.map b)
    rw [List.length_map] at h h1
    rw [← e]
    refine h.mono_cost ?_
    obtain ⟨W, hW⟩ : ∃ W, W = sizeList (l.map b) + l.length * (a.size + 1) + a.size +
        Atom.sizeList Γ + 4 := ⟨_, rfl⟩
    rw [← hW]
    have h2 : 5100 * (l.length + 1) * W =
        5002 * (l.length + 1) * W + 98 * ((l.length + 1) * W) := by ring
    have h3 : W ≤ (l.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    rw [h2]
    clear e
    cost_tac⟩

/-- The generator of `sum_const_mul`. -/
def sumConstMul.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (a : Expr V) (b : ι → Expr V) :
    List (FStep V) :=
  (sumConstMul.pack Γ l a b).1

end L

@[blueprint "uni:lrealizes-lists-sum-const-mul"
  (statement := /-- The rule \texttt{sum\_const\_mul} of the library \emph{with the list named},
      under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_const_mul {ι : Type*} (l : List ι) (a : Expr V) (b : ι → Expr V)
    (hΓ : Atom.depthList Γ ≤ c) (hc : max a.opDepth (opDepthList (l.map b)) + 4 ≤ c) :
    LRealizes (L.sumConstMul.gen Γ l a b) H c (5100 * (l.length + 1) *
          (sizeList (l.map b) + l.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => mul a (b i))) (mul a (sum (l.map b)))]) :=
  (L.sumConstMul.pack Γ l a b).2 hΓ hc

namespace L

/-- `Cert.Derives.sum_mul_const`. -/
def sumMulConst.pack (Γ : List (Atom V)) {ι : Type*} (l : List ι) (b : ι → Expr V) (a : Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      max a.opDepth (opDepthList (l.map b)) + 4 ≤ c →
      LRealizes ρ H c (6100 * (l.length + 1) *
          (sizeList (l.map b) + l.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (sum (l.map fun i => mul (b i) a)) (mul (sum (l.map b)) a)])} :=
  ⟨_, fun {H c} hΓ hc => by
    have e : ((l.map b).map fun x => mul x a) = l.map fun i => mul (b i) a := by
      rw [List.map_map]
      rfl
    have h := LRealizes.eq_symm (LRealizes.sum_mul (H := H) (c := c) (Γ := Γ) (l.map b) a hΓ hc)
    have h1 := Example.sizeList_map_mul_right a (l.map b)
    rw [List.length_map] at h h1
    rw [← e]
    refine h.mono_cost ?_
    obtain ⟨W, hW⟩ : ∃ W, W = sizeList (l.map b) + l.length * (a.size + 1) + a.size +
        Atom.sizeList Γ + 4 := ⟨_, rfl⟩
    rw [← hW]
    have h2 : 6100 * (l.length + 1) * W =
        6002 * (l.length + 1) * W + 98 * ((l.length + 1) * W) := by ring
    have h3 : W ≤ (l.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    rw [h2]
    clear e
    cost_tac⟩

/-- The generator of `sum_mul_const`. -/
def sumMulConst.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (b : ι → Expr V) (a : Expr V) :
    List (FStep V) :=
  (sumMulConst.pack Γ l b a).1

end L

@[blueprint "uni:lrealizes-lists-sum-mul-const"
  (statement := /-- The rule \texttt{sum\_mul\_const} of the library \emph{with the list named},
      under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_mul_const {ι : Type*} (l : List ι) (b : ι → Expr V) (a : Expr V)
    (hΓ : Atom.depthList Γ ≤ c) (hc : max a.opDepth (opDepthList (l.map b)) + 4 ≤ c) :
    LRealizes (L.sumMulConst.gen Γ l b a) H c (6100 * (l.length + 1) *
          (sizeList (l.map b) + l.length * (a.size + 1) + a.size + Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => mul (b i) a)) (mul (sum (l.map b)) a)]) :=
  (L.sumMulConst.pack Γ l b a).2 hΓ hc

namespace L

/-- `Cert.Derives.sum_neg`. -/
def sumNeg.pack (Γ : List (Atom V)) {ι : Type*} (l : List ι) (a : ι → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      Atom.depthList Γ ≤ c →
      opDepthList (l.map a) + 4 ≤ c →
      LRealizes ρ H c (10000 * (l.length + 1) ^ 2 * (3 * sizeList (l.map a) + Atom.sizeList Γ + 4))
        (Γ ⟹ᶜ [.eq (sum (l.map fun i => neg (a i))) (neg (sum (l.map a)))])} :=
  ⟨_, fun {H c} hΓ hc => by
    have hs1 := Lists.sizeList_map_neg l a
    have hd1 := Lists.opDepthList_map_neg_le l a
    have hs2 := Lists.sizeList_map_add_neg l a
    have hd2 := Lists.opDepthList_map_add_neg_le l a
    have hla := length_le_sizeList (l.map a)
    rw [List.length_map] at hla
    obtain ⟨W, hW⟩ : ∃ W, W = 3 * sizeList (l.map a) + Atom.sizeList Γ + 4 := ⟨_, rfl⟩
    rw [← hW]
    -- `∑ (aᵢ + (-aᵢ)) = ∑ aᵢ + ∑ (-aᵢ)`
    have n1 := Lists.LRealizes.big_op (H := H) (c := c) (Γ := Γ) .plus l a (fun i => neg (a i)) (W
        := W)
      (by omega) hΓ (by omega)
    -- `∑ (aᵢ + (-aᵢ)) = 0`
    have n2 := LRealizes.sum_zero (H := H) (c := c) (Γ := Γ) l (fun i => add (a i) (neg (a i)))
      _ (fun _ => 4 * W)
      (fun i hi => by
        have h1 := Lists.opDepth_le_opDepthList (List.mem_map_of_mem (f := a) hi)
        have h3 := size_le_sizeList (List.mem_map_of_mem (f := a) hi)
        refine (LRealizes.ax_ctx (H := H) (c := c) (Γ := Γ) (.addNeg (a i)) rfl rfl hΓ
          (by depth_tac)).mono_cost ?_
        cost_tac)
      hΓ (by omega)
    have n3 := LRealizes.eq_trans (LRealizes.eq_symm n1) n2
    have n4 := LRealizes.eq_neg_of_add_eq_zero n3 (by depth_tac)
    refine n4.mono_cost ?_
    obtain ⟨n, hn⟩ : ∃ n, n = l.length := ⟨_, rfl⟩
    have e1 : (l.map fun _ => 4 * W).sum = 4 * (n * W) := by
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, hn]
      ring
    have e2 : 80 * (l.length + 1) * (sizeList (l.map fun i => add (a i) (neg (a i))) +
        Atom.sizeList Γ + 4) ≤ 160 * ((n + 1) * W) := by
      have : 160 * ((n + 1) * W) = 80 * (l.length + 1) * (2 * W) := by rw [hn]; ring
      rw [this]
      exact Nat.mul_le_mul_left _ (by omega)
    have e3 : 9000 * (l.length + 1) ^ 2 * W = 9000 * ((n + 1) ^ 2 * W) := by rw [hn]; ring
    have e4 : 10000 * (l.length + 1) ^ 2 * W = 10000 * ((n + 1) ^ 2 * W) := by rw [hn]; ring
    have hX1 : W ≤ (n + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    have hX2 : (n + 1) * W ≤ (n + 1) ^ 2 * W := by
      rw [pow_two, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hX3 : n * W ≤ (n + 1) * W := Nat.mul_le_mul_right _ (by omega)
    rw [e1, e4]
    simp only [Lists.Kind.op, Lists.Kind.big] at *
    rw [e3]
    cost_tac⟩

/-- The generator of `sum_neg`. -/
def sumNeg.gen (Γ : List (Atom V)) {ι : Type*} (l : List ι) (a : ι → Expr V) : List (FStep V) :=
  (sumNeg.pack Γ l a).1

end L

@[blueprint "uni:lrealizes-lists-sum-neg"
  (statement := /-- The rule \texttt{sum\_neg} of the library \emph{with the list named}, under the
    hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_neg {ι : Type*} (l : List ι) (a : ι → Expr V) (hΓ : Atom.depthList Γ ≤ c)
    (hc : opDepthList (l.map a) + 4 ≤ c) :
    LRealizes (L.sumNeg.gen Γ l a) H c (10000 * (l.length + 1) ^ 2 * (3 * sizeList (l.map a) +
        Atom.sizeList Γ + 4))
      (Γ ⟹ᶜ [.eq (sum (l.map fun i => neg (a i))) (neg (sum (l.map a)))]) :=
  (L.sumNeg.pack Γ l a).2 hΓ hc

end Wrappers

/-! ### The statements of the library, recovered -/

section Recovered

example : type_of% @Example.eq_zero_of_add_self.{u} := fun h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (Example.LRealizes.eq_zero_of_add_self h hc).derives

example : type_of% @Example.mul_zero.{u} := fun a hc => by
  classical
  exact (Example.LRealizes.mul_zero a hc).derives

example : type_of% @Example.mul_sum.{u} := fun a bs => fun hW hc => by
  classical
  exact (Example.LRealizes.mul_sum a bs hW hc).derives

example : type_of% @Example.sum_mul.{u} := fun as b => fun hW hc => by
  classical
  exact (Example.LRealizes.sum_mul as b hW hc).derives

example : type_of% @Derives.sum_nil.{u} := fun hΓ hc => by
  classical
  exact (LRealizes.sum_nil hΓ hc).derives

example : type_of% @Derives.prod_nil.{u} := fun hΓ hc => by
  classical
  exact (LRealizes.prod_nil hΓ hc).derives

example : type_of% @Derives.zero_add.{u} := fun a hΓ hc => by
  classical
  exact (LRealizes.zero_add a hΓ hc).derives

example : type_of% @Derives.one_mul.{u} := fun a hΓ hc => by
  classical
  exact (LRealizes.one_mul a hΓ hc).derives

example : type_of% @Derives.sum_singleton.{u} := fun a hΓ hc => by
  classical
  exact (LRealizes.sum_singleton a hΓ hc).derives

example : type_of% @Derives.prod_singleton.{u} := fun a hΓ hc => by
  classical
  exact (LRealizes.prod_singleton a hΓ hc).derives

example : type_of% @Derives.sum_pair.{u} := fun a b hΓ hc => by
  classical
  exact (LRealizes.sum_pair a b hΓ hc).derives

example : type_of% @Derives.prod_pair.{u} := fun a b hΓ hc => by
  classical
  exact (LRealizes.prod_pair a b hΓ hc).derives

example : type_of% @Derives.sum_cons.{u} := fun a bs hΓ hc => by
  classical
  exact (LRealizes.sum_cons a bs hΓ hc).derives

example : type_of% @Derives.prod_cons.{u} := fun a bs hΓ hc => by
  classical
  exact (LRealizes.prod_cons a bs hΓ hc).derives

example : type_of% @Derives.sum_append.{u} := fun as bs hΓ hc => by
  classical
  exact (LRealizes.sum_append as bs hΓ hc).derives

example : type_of% @Derives.prod_append.{u} := fun as bs hΓ hc => by
  classical
  exact (LRealizes.prod_append as bs hΓ hc).derives

example : type_of% @Derives.sum_flatten.{u} := fun ls hΓ hc => by
  classical
  exact (LRealizes.sum_flatten ls hΓ hc).derives

example : type_of% @Derives.prod_flatten.{u} := fun ls hΓ hc => by
  classical
  exact (LRealizes.prod_flatten ls hΓ hc).derives

example : type_of% @Derives.sum_flatMap.{u} := fun l f hΓ hc => by
  classical
  exact (LRealizes.sum_flatMap l f hΓ hc).derives

example : type_of% @Derives.prod_flatMap.{u} := fun l f hΓ hc => by
  classical
  exact (LRealizes.prod_flatMap l f hΓ hc).derives

example : type_of% @Derives.sum_perm.{u} := fun hp hΓ hc => by
  classical
  exact (LRealizes.sum_perm hp hΓ hc).derives

example : type_of% @Derives.prod_perm.{u} := fun hp hΓ hc => by
  classical
  exact (LRealizes.prod_perm hp hΓ hc).derives

example : type_of% @Derives.sum_add.{u} := fun l a b hΓ hc => by
  classical
  exact (LRealizes.sum_add l a b hΓ hc).derives

example : type_of% @Derives.prod_mul_prod.{u} := fun l a b hΓ hc => by
  classical
  exact (LRealizes.prod_mul_prod l a b hΓ hc).derives

example : type_of% @Derives.sum_zero.{u} := fun l a t h hΓ hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (P := fun j _ => (_ ⟹ᶜ [.eq (a j) (const 0)])) h
  exact (LRealizes.sum_zero l a π t (fun j hj => by convert hπ j hj) hΓ hc).derives

example : type_of% @Derives.prod_one.{u} := fun l a t h hΓ hc => by
  classical
  obtain ⟨π, hπ⟩ := exists_family (P := fun j _ => (_ ⟹ᶜ [.eq (a j) (const 1)])) h
  exact (LRealizes.prod_one l a π t (fun j hj => by convert hπ j hj) hΓ hc).derives

example : type_of% @Derives.sum_comm.{u} := fun l₁ l₂ a => fun hd hΓ hc => by
  classical
  exact (LRealizes.sum_comm l₁ l₂ a hd hΓ hc).derives

example : type_of% @Derives.prod_comm.{u} := fun l₁ l₂ a => fun hd hΓ hc => by
  classical
  exact (LRealizes.prod_comm l₁ l₂ a hd hΓ hc).derives

example : type_of% @Derives.neg_add_cancel.{u} := fun b hΓ hc => by
  classical
  exact (LRealizes.neg_add_cancel b hΓ hc).derives

example : type_of% @Derives.sub_eq_zero_of_eq.{u} := fun h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.sub_eq_zero_of_eq h hc).derives

example : type_of% @Derives.eq_of_sub_eq_zero.{u} := fun h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_of_sub_eq_zero h hc).derives

example : type_of% @Derives.eq_neg_of_add_eq_zero.{u} := fun h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_neg_of_add_eq_zero h hc).derives

example : type_of% @Derives.eq_sub_of_add_eq.{u} := fun h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_sub_of_add_eq h hc).derives

example : type_of% @Derives.add_eq_of_eq_sub.{u} := fun h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.add_eq_of_eq_sub h hc).derives

example : type_of% @Derives.mul_zero.{u} := fun a hΓ hc => by
  classical
  exact (LRealizes.mul_zero a hΓ hc).derives

example : type_of% @Derives.zero_mul.{u} := fun a hΓ hc => by
  classical
  exact (LRealizes.zero_mul a hΓ hc).derives

example : type_of% @Derives.mul_neg.{u} := fun a b hΓ hc => by
  classical
  exact (LRealizes.mul_neg a b hΓ hc).derives

example : type_of% @Derives.neg_mul.{u} := fun a b hΓ hc => by
  classical
  exact (LRealizes.neg_mul a b hΓ hc).derives

example : type_of% @Derives.eq_of_const_mul_eq.{u} := fun hk => fun h hc => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_of_const_mul_eq hk h hc).derives

example : type_of% @Derives.mul_sum.{u} := fun a bs hΓ hc => by
  classical
  exact (LRealizes.mul_sum a bs hΓ hc).derives

example : type_of% @Derives.sum_mul.{u} := fun as b hΓ hc => by
  classical
  exact (LRealizes.sum_mul as b hΓ hc).derives

example : type_of% @Derives.sum_const_mul.{u} := fun l a b hΓ hc => by
  classical
  exact (LRealizes.sum_const_mul l a b hΓ hc).derives

example : type_of% @Derives.sum_mul_const.{u} := fun l b a hΓ hc => by
  classical
  exact (LRealizes.sum_mul_const l b a hΓ hc).derives

example : type_of% @Derives.sum_neg.{u} := fun l a hΓ hc => by
  classical
  exact (LRealizes.sum_neg l a hΓ hc).derives

end Recovered

end Cert

end TC0SubExp
