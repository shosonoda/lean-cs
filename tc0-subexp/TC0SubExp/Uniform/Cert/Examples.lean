import TC0SubExp.Uniform.Cert.ListsB

/-!
# The representative derivations with their lists named (stage U5, part M)

The six producing statements of `Cert/Examples.lean` that `Uniform/Cert/ListsB.lean` does not
convert (it converts `eq_zero_of_add_self`, `mul_zero`, `mul_sum`, `sum_mul`), each as a pack
`Example.L.X.pack` whose witness is the generator `Example.L.X.gen`, the realized statement
`Example.LRealizes.x` and the library's statement recovered (`example : type_of% @…`).

* `prod_congr_tt`, `orbit_product`, `tab_restrict`, `sum_mul_sum`: the library's proofs with the
  rules replaced by their realized forms.
* `nonneg_sum_sq`: an induction on the list, the generator first (`genR` on the reversed list).
* `eq_zero_of_sum_sq` (a conclusion for every entry `g` of the list): the library's induction
  decides whether `g` lies in the prefix (a membership of expressions, not decidable). The
  generator decides whether the *first-order form* of `g` is that of an entry of the prefix
  (`eqZeroOfSumSq.genR`, a function of `ofExpr g`); when it is, but `g` is the last entry, the
  list for the entry of the prefix with the same first-order form serves (`of_ofJ_eq`: the two
  judgements have the same first-order form).
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

universe u

namespace Example

variable {V : Type u} [DecidableEq V]

/-- Closes side goals on operation depths (the macro of `Cert/Examples.lean`). -/
local macro "depth_tac" : tactic =>
  `(tactic| (simp only [Atom.depthList, Atom.depth, Expr.opDepth, Expr.opDepthList,
      Expr.opDepthList_append, List.map_append, List.map_cons, List.map_nil] at *; omega))

/-! ### (a) Local truth tables and their product -/

namespace L

/-- `Cert.Example.prod_congr_tt`. -/
def prodCongrTt.pack {ι : Type*} (l : List ι) (X : ι → List V) (a b : ι → Expr V) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      (∀ j ∈ l, (a j).vars ⊆ X j) → (∀ j ∈ l, (b j).vars ⊆ X j) →
      (∀ j ∈ l, ∀ σ : V → Bool, (a j).eval σ = (b j).eval σ) →
      max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c →
      LRealizes ρ H c ((l.map fun j => 2 ^ (X j).length * ((a j).size + (b j).size + 2)).sum +
          (2 * l.length + 2) * (2 * (sizeList (l.map a) + sizeList (l.map b)) + l.length + 4))
        ([] ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))])} :=
  ⟨_, fun {H c} ha hb hval hc => by
    have h := LRealizes.congr_prod_map (H := H) (c := c) (Γ := []) l a b
      (fun j => L.ttEq.gen (X j) (a j) (b j))
      (fun j => 2 ^ (X j).length * ((a j).size + (b j).size + 2))
      (fun j hj => LRealizes.tt_eq (X j) (a j) (b j) (ha j hj) (hb j hj) (hval j hj) (by
        have h1 := opDepthList_le_iff.1 (le_refl (opDepthList (l.map a))) (a j)
          (List.mem_map_of_mem hj)
        have h2 := opDepthList_le_iff.1 (le_refl (opDepthList (l.map b))) (b j)
          (List.mem_map_of_mem hj)
        omega))
      (depthList_nil_le c) hc
    exact h.mono_cost (by simp)⟩

/-- The generator of `prod_congr_tt`. -/
def prodCongrTt.gen {ι : Type*} (l : List ι) (X : ι → List V) (a b : ι → Expr V) :
    List (FStep V) :=
  (prodCongrTt.pack l X a b).1

end L

@[blueprint "uni:example-prod-congr-tt"
  (statement := /-- \emph{Example (a), with the list named.} Under the hypotheses and with the
    cost of the library's rule, the generator (one truth-table axiom per block and the
    congruence of products) realizes
    $\Rightarrow\prod(a_j)_{j\in l}=\prod(b_j)_{j\in l}$. -/)]
theorem LRealizes.prod_congr_tt {H : Set (Judgement V)} {c : ℕ} {ι : Type*} (l : List ι)
    (X : ι → List V) (a b : ι → Expr V)
    (ha : ∀ j ∈ l, (a j).vars ⊆ X j) (hb : ∀ j ∈ l, (b j).vars ⊆ X j)
    (hval : ∀ j ∈ l, ∀ σ : V → Bool, (a j).eval σ = (b j).eval σ)
    (hc : max (opDepthList (l.map a)) (opDepthList (l.map b)) + 1 ≤ c) :
    LRealizes (L.prodCongrTt.gen l X a b) H c
      ((l.map fun j => 2 ^ (X j).length * ((a j).size + (b j).size + 2)).sum +
        (2 * l.length + 2) * (2 * (sizeList (l.map a) + sizeList (l.map b)) + l.length + 4))
      ([] ⟹ᶜ [.eq (prod (l.map a)) (prod (l.map b))]) :=
  (L.prodCongrTt.pack l X a b).2 ha hb hval hc

namespace L

/-- `Cert.Example.orbit_product`: the instance of `prod_congr_tt`. -/
def orbitProduct.pack {ι κ : Type*} (l : List ι) (X : ι → List V) (w : ι → List Bool → ℤ)
    (Λ : ι → List κ) (A : ι → κ → List Bool → ℤ) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      (∀ j ∈ l, ∀ x : List Bool, w j x = ((Λ j).map fun β => A j β x).sum) → 2 ≤ c →
      LRealizes ρ H c
        ((l.map fun j => 2 ^ (X j).length * ((tab (X j) (w j)).size +
            (sum ((Λ j).map fun β => tab (X j) (A j β))).size + 2)).sum +
          (2 * l.length + 2) * (2 * (sizeList (l.map fun j => tab (X j) (w j)) +
            sizeList (l.map fun j => sum ((Λ j).map fun β => tab (X j) (A j β)))) +
              l.length + 4))
        ([] ⟹ᶜ [.eq (prod (l.map fun j => tab (X j) (w j)))
          (prod (l.map fun j => sum ((Λ j).map fun β => tab (X j) (A j β))))])} :=
  ⟨_, fun {H c} hw hc => by
    refine LRealizes.prod_congr_tt (H := H) l X (fun j => tab (X j) (w j))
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
    omega⟩

/-- The generator of `orbit_product`: the generator of `prod_congr_tt` at the two families. -/
def orbitProduct.gen {ι κ : Type*} (l : List ι) (X : ι → List V) (w : ι → List Bool → ℤ)
    (Λ : ι → List κ) (A : ι → κ → List Bool → ℤ) : List (FStep V) :=
  (orbitProduct.pack l X w Λ A).1

end L

@[blueprint "uni:example-orbit-product"
  (statement := /-- \emph{Example (a), orbit form, with the list named}, under the hypotheses
    and with the cost of the library's rule. -/)]
theorem LRealizes.orbit_product {H : Set (Judgement V)} {c : ℕ} {ι κ : Type*} (l : List ι)
    (X : ι → List V) (w : ι → List Bool → ℤ) (Λ : ι → List κ) (A : ι → κ → List Bool → ℤ)
    (hw : ∀ j ∈ l, ∀ x : List Bool, w j x = ((Λ j).map fun β => A j β x).sum) (hc : 2 ≤ c) :
    LRealizes (L.orbitProduct.gen l X w Λ A) H c
      ((l.map fun j => 2 ^ (X j).length * ((tab (X j) (w j)).size +
          (sum ((Λ j).map fun β => tab (X j) (A j β))).size + 2)).sum +
        (2 * l.length + 2) * (2 * (sizeList (l.map fun j => tab (X j) (w j)) +
          sizeList (l.map fun j => sum ((Λ j).map fun β => tab (X j) (A j β)))) +
            l.length + 4))
      ([] ⟹ᶜ [.eq (prod (l.map fun j => tab (X j) (w j)))
        (prod (l.map fun j => sum ((Λ j).map fun β => tab (X j) (A j β))))]) :=
  (L.orbitProduct.pack l X w Λ A).2 hw hc

namespace L

/-- `Cert.Example.tab_restrict`: one truth-table axiom (its raw form has no proofs). -/
def tabRestrict.pack (ps : List (V × Bool)) (xs : List V) (f : List Bool → ℤ)
    (ρ : V → Option Bool) :
    {π : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      (∀ p ∈ ps, p.1 ∈ xs) → (∀ v b, ρ v = some b → (v, b) ∈ ps) →
      LRealizes π H c
        (2 ^ xs.length * ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ
          [.eq (tab xs f) ((tab xs f).restrict ρ)]).weight)
        ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)])} :=
  ⟨[.ax (.tt xs ((ps.map fun p => Atom.lit p.1 p.2).map ofAtom)
      ([Atom.eq (tab xs f) ((tab xs f).restrict ρ)].map ofAtom))], fun {H c} hps hρ => by
    refine LRealizes.ax_tt (H := H) (c := c) xs (ps.map fun p => Atom.lit p.1 p.2)
      [.eq (tab xs f) ((tab xs f).restrict ρ)] ?_ ?_ ?_ ?_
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
        simp [Atom.depth, opDepth, restrict]⟩

/-- The generator of `tab_restrict`. -/
def tabRestrict.gen (ps : List (V × Bool)) (xs : List V) (f : List Bool → ℤ)
    (ρ : V → Option Bool) : List (FStep V) :=
  (tabRestrict.pack ps xs f ρ).1

end L

@[blueprint "uni:example-tab-restrict"
  (statement := /-- \emph{Example (a'), restriction of a table, with the list named}: the
    one-step list (the raw truth-table axiom on $\mathbf x$) realizes the library's judgement
    with its cost. -/)]
theorem LRealizes.tab_restrict {H : Set (Judgement V)} {c : ℕ} (ps : List (V × Bool))
    (xs : List V) (f : List Bool → ℤ) (ρ : V → Option Bool) (hps : ∀ p ∈ ps, p.1 ∈ xs)
    (hρ : ∀ v b, ρ v = some b → (v, b) ∈ ps) :
    LRealizes (L.tabRestrict.gen ps xs f ρ) H c
      (2 ^ xs.length * ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ
        [.eq (tab xs f) ((tab xs f).restrict ρ)]).weight)
      ((ps.map fun p => Atom.lit p.1 p.2) ⟹ᶜ [.eq (tab xs f) ((tab xs f).restrict ρ)]) :=
  (L.tabRestrict.pack ps xs f ρ).2 hps hρ

/-! ### (b) Rectangular distributivity -/

namespace L

/-- `Cert.Example.sum_mul_sum`. -/
def sumMulSum.pack (as bs : List (Expr V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c : ℕ},
      max (opDepthList as) (opDepthList bs) + 5 ≤ c →
      LRealizes ρ H c (20000 * (as.length + 1) * (bs.length + 1) *
          ((mul (sum as) (sum bs)).size + (sum (as.map fun a => sum (bs.map (mul a)))).size))
        ([] ⟹ᶜ [.eq (mul (sum as) (sum bs)) (sum (as.map fun a => sum (bs.map (mul a))))])} :=
  ⟨_, fun {H c} hc => by
    have hΓ := depthList_nil_le (V := V) c
    have hD := length_mul_le_sizeList_map_sum as bs
    have hm : as.length ≤ as.length * (sizeList bs + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hmm : as.length * (sizeList bs + 1 + 1) = as.length * (sizeList bs + 1) + as.length := by
      ring
    obtain ⟨N, hN⟩ : ∃ N, N = (mul (sum as) (sum bs)).size +
        (sum (as.map fun a => sum (bs.map (mul a)))).size := ⟨_, rfl⟩
    rw [← hN]
    simp only [Expr.size] at hN
    have r1 := LRealizes.sum_mul (H := H) (c := c) as (sum bs) (W := 2 * N)
      (by simp only [Expr.size]; omega) (by depth_tac)
    have r2 := LRealizes.congr_sum_map (H := H) (c := c) (Γ := []) as (fun a => mul a (sum bs))
      (fun a => sum (bs.map (mul a))) (fun a => L.mulSum.gen a bs)
      (fun _ => 5000 * (bs.length + 1) * N)
      (fun a ha => LRealizes.mul_sum (H := H) (c := c) a bs (W := N)
        (by
          have h1 := size_le_sizeList
            (List.mem_map_of_mem (f := fun a => sum (bs.map (mul a))) ha)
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
    have r3 := LRealizes.eq_trans r1 r2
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
    nlinarith [h4, h5, h6, h7]⟩

/-- The generator of `sum_mul_sum`. -/
def sumMulSum.gen (as bs : List (Expr V)) : List (FStep V) := (sumMulSum.pack as bs).1

end L

@[blueprint "uni:example-sum-mul-sum"
  (statement := /-- \emph{Example (b), rectangular distributivity, with the list named}, under
    the hypotheses and with the cost of the library's rule. -/)]
theorem LRealizes.sum_mul_sum {H : Set (Judgement V)} {c : ℕ} (as bs : List (Expr V))
    (hc : max (opDepthList as) (opDepthList bs) + 5 ≤ c) :
    LRealizes (L.sumMulSum.gen as bs) H c (20000 * (as.length + 1) * (bs.length + 1) *
        ((mul (sum as) (sum bs)).size + (sum (as.map fun a => sum (bs.map (mul a)))).size))
      ([] ⟹ᶜ [.eq (mul (sum as) (sum bs)) (sum (as.map fun a => sum (bs.map (mul a))))]) :=
  (L.sumMulSum.pack as bs).2 hc

/-! ### (c) One descent step -/

namespace L

/-- The base case of `Cert.Example.nonneg_sum_sq` (the empty list): one truth-table axiom. -/
def nonnegSumSq.base.pack :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList (([] : List (Expr V)).map fun g => mul g g) + 4 ≤ W →
      opDepthList ([] : List (Expr V)) + 3 ≤ c →
      LRealizes ρ H c (200 * (([] : List (Expr V)).length + 1) * W)
        ([] ⟹ᶜ [.nonneg (sum (([] : List (Expr V)).map fun g => mul g g))])} :=
  ⟨[.ax (.tt [] (([] : List (Atom V)).map ofAtom) ([Atom.nonneg (sum [])].map ofAtom))],
    fun {H c W} hW hc => by
    have t := LRealizes.ax_tt (H := H) (c := c) [] [] [.nonneg (sum ([] : List (Expr V)))]
      (by simp) (by simp [Atom.vars, vars, varsList])
      (fun σ _ => ⟨_, List.mem_singleton_self _, by simp [Atom.Holds, eval, evalList]⟩)
      (by
        simp only [opDepthList] at hc
        simp only [Axiom.judgement, Judgement.depth, Atom.depthList, Atom.depth, opDepth,
          opDepthList]
        omega)
    refine t.mono_cost ?_
    simp [Axiom.cost, Atom.size, Expr.size, sizeList] at hW ⊢
    omega⟩

/-- The step of `Cert.Example.nonneg_sum_sq`, for the list `π` of the prefix. -/
def nonnegSumSq.step.pack (gs : List (Expr V)) (g : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W : ℕ},
      sizeList ((gs ++ [g]).map fun g => mul g g) + 4 ≤ W → opDepthList (gs ++ [g]) + 3 ≤ c →
      LRealizes π H c (200 * (gs.length + 1) * W)
        ([] ⟹ᶜ [.nonneg (sum (gs.map fun g => mul g g))]) →
      LRealizes ρ H c (200 * ((gs ++ [g]).length + 1) * W)
        ([] ⟹ᶜ [.nonneg (sum ((gs ++ [g]).map fun g => mul g g))])} :=
  ⟨_, fun {H c W} hW hc n1 => by
    have hΓ := depthList_nil_le (V := V) c
    have hmap := opDepthList_map_sq gs
    have n2 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.sqNonneg g) rfl rfl hΓ
      (by depth_tac)
    have n3 := LRealizes.add_nonneg n1 n2 (by depth_tac)
    have n4 := LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
      (.sumSnoc (gs.map fun g => mul g g) (mul g g)) rfl rfl hΓ (by depth_tac)
    have n5 := LRealizes.nonneg_of_eq (LRealizes.eq_symm n4) n3
    rw [List.map_append, List.map_cons, List.map_nil]
    refine n5.mono_cost ?_
    have hlen : 200 * ((gs ++ [g]).length + 1) * W = 200 * (gs.length + 1) * W + 200 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]; ring
    rw [hlen]
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size, Expr.size,
      sizeList_append, sizeList, List.map_append, List.map_cons, List.map_nil] at hW ⊢
    omega⟩

/-- The generator of the step of `nonneg_sum_sq`. -/
def nonnegSumSq.step.gen (gs : List (Expr V)) (g : Expr V) (π : List (FStep V)) :
    List (FStep V) :=
  (nonnegSumSq.step.pack gs g π).1

/-- The generator of `nonneg_sum_sq` on the reversed list. -/
def nonnegSumSq.genR : List (Expr V) → List (FStep V)
  | [] => (nonnegSumSq.base.pack (V := V)).1
  | g :: r => nonnegSumSq.step.gen r.reverse g (nonnegSumSq.genR r)

/-- The generator of `nonneg_sum_sq`. -/
def nonnegSumSq.gen (gs : List (Expr V)) : List (FStep V) := nonnegSumSq.genR gs.reverse

theorem nonnegSumSq.gen_snoc (gs : List (Expr V)) (g : Expr V) :
    nonnegSumSq.gen (gs ++ [g]) = nonnegSumSq.step.gen gs g (nonnegSumSq.gen gs) := by
  simp only [nonnegSumSq.gen, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, nonnegSumSq.genR, List.reverse_reverse]

end L

@[blueprint "uni:example-nonneg-sum-sq"
  (statement := /-- \emph{A sum of squares is nonnegative, with the list named.} Under the
    hypotheses and with the cost of the library's rule, the generator (a recursion on the
    list) realizes $\Rightarrow0\le\sum(g_1\cdot g_1,\dots,g_m\cdot g_m)$. -/)]
theorem LRealizes.nonneg_sum_sq {H : Set (Judgement V)} {c : ℕ} (gs : List (Expr V)) {W : ℕ}
    (hW : sizeList (gs.map fun g => mul g g) + 4 ≤ W) (hc : opDepthList gs + 3 ≤ c) :
    LRealizes (L.nonnegSumSq.gen gs) H c (200 * (gs.length + 1) * W)
      ([] ⟹ᶜ [.nonneg (sum (gs.map fun g => mul g g))]) := by
  induction gs using List.reverseRecOn with
  | nil => exact (L.nonnegSumSq.base.pack (V := V)).2 hW hc
  | append_singleton gs g ih =>
    have hW' : sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, sizeList_append] at hW
      omega
    have n1 := ih hW' (by depth_tac)
    rw [L.nonnegSumSq.gen_snoc]
    exact (L.nonnegSumSq.step.pack gs g (L.nonnegSumSq.gen gs)).2 hW hc n1

namespace L

/-- `Cert.Example.eq_zero_of_sum_sq`, step to the prefix: from `∑ (gs ++ [g₀])² = 0` to
`∑ gs² = 0` (the list of the induction hypothesis). -/
def eqZeroOfSumSq.pre.pack (gs : List (Expr V)) (g₀ : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W s : ℕ},
      sizeList ((gs ++ [g₀]).map fun g => mul g g) + 4 ≤ W → opDepthList (gs ++ [g₀]) + 3 ≤ c →
      LRealizes π H c s ([] ⟹ᶜ [.eq (sum ((gs ++ [g₀]).map fun g => mul g g)) (const 0)]) →
      LRealizes ρ H c (s + (1000 * (gs.length + 1) * W + 500 * W))
        ([] ⟹ᶜ [.eq (sum (gs.map fun g => mul g g)) (const 0)])} :=
  ⟨_, fun {H c W s} hW hc h => by
    have hΓ := depthList_nil_le (V := V) c
    have hmap := opDepthList_map_sq gs
    rw [List.map_append, List.map_cons, List.map_nil] at h
    have hW' : sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, sizeList_append] at hW
      omega
    have hc' : opDepthList gs + 3 ≤ c := by depth_tac
    have e1 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
      (.sumSnoc (gs.map fun g => mul g g) (mul g₀ g₀)) rfl rfl hΓ (by depth_tac))
    have e2 := LRealizes.eq_trans e1 h
    have p1 := LRealizes.nonneg_sum_sq (H := H) (c := c) gs hW' hc'
    have p2 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.sqNonneg g₀) rfl rfl hΓ
      (by depth_tac)
    have hW'' : (mul g₀ g₀).size + sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, List.map_cons, List.map_nil, sizeList_append, sizeList]
        at hW
      omega
    have hWm : W ≤ (gs.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    have z1 := LRealizes.eq_zero_of_add_eq_zero p1 p2 e2
    refine z1.mono_cost ?_
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
      Expr.size, sizeList_append, sizeList, Int.natAbs_zero, Nat.size_zero] at hW'' ⊢
    nlinarith [hWm, hW'']⟩

/-- The generator of the step to the prefix. -/
def eqZeroOfSumSq.pre.gen (gs : List (Expr V)) (g₀ : Expr V) (π : List (FStep V)) :
    List (FStep V) :=
  (eqZeroOfSumSq.pre.pack gs g₀ π).1

/-- `Cert.Example.eq_zero_of_sum_sq`, the last entry: from `∑ (gs ++ [g₀])² = 0` to
`g₀ = 0`. -/
def eqZeroOfSumSq.last.pack (gs : List (Expr V)) (g₀ : Expr V) (π : List (FStep V)) :
    {ρ : List (FStep V) // ∀ {H : Set (Judgement V)} {c W s : ℕ},
      sizeList ((gs ++ [g₀]).map fun g => mul g g) + 4 ≤ W → opDepthList (gs ++ [g₀]) + 3 ≤ c →
      LRealizes π H c s ([] ⟹ᶜ [.eq (sum ((gs ++ [g₀]).map fun g => mul g g)) (const 0)]) →
      LRealizes ρ H c (s + 500 * ((gs ++ [g₀]).length + 1) ^ 2 * W)
        ([] ⟹ᶜ [.eq g₀ (const 0)])} :=
  ⟨_, fun {H c W s} hW hc h => by
    have hΓ := depthList_nil_le (V := V) c
    have hmap := opDepthList_map_sq gs
    rw [List.map_append, List.map_cons, List.map_nil] at h
    have hW' : sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, sizeList_append] at hW
      omega
    have hc' : opDepthList gs + 3 ≤ c := by depth_tac
    have e1 := LRealizes.eq_symm (LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
      (.sumSnoc (gs.map fun g => mul g g) (mul g₀ g₀)) rfl rfl hΓ (by depth_tac))
    have e2 := LRealizes.eq_trans e1 h
    have p1 := LRealizes.nonneg_sum_sq (H := H) (c := c) gs hW' hc'
    have p2 := LRealizes.ax_ctx (H := H) (c := c) (Γ := []) (.sqNonneg g₀) rfl rfl hΓ
      (by depth_tac)
    have hlen : 500 * ((gs ++ [g₀]).length + 1) ^ 2 * W
        = 500 * (gs.length + 1) ^ 2 * W + 1000 * (gs.length + 1) * W + 500 * W := by
      simp only [List.length_append, List.length_cons, List.length_nil]; ring
    have hW'' : (mul g₀ g₀).size + sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, List.map_cons, List.map_nil, sizeList_append, sizeList]
        at hW
      omega
    have hWm : W ≤ (gs.length + 1) * W := Nat.le_mul_of_pos_left _ (by omega)
    have e3 := LRealizes.ax_ctx (H := H) (c := c) (Γ := [])
      (.addComm (mul g₀ g₀) (sum (gs.map fun g => mul g g))) rfl rfl hΓ (by depth_tac)
    have e4 := LRealizes.eq_trans e3 e2
    have z3 := LRealizes.eq_zero_of_mul_self (LRealizes.eq_zero_of_add_eq_zero p2 p1 e4)
    refine z3.mono_cost ?_
    rw [hlen]
    simp only [Judgement.weight_mk, Atom.sizeList_cons, Atom.sizeList_nil, Atom.size,
      Expr.size, sizeList_append, sizeList, Int.natAbs_zero, Nat.size_zero] at hW'' ⊢
    nlinarith [hWm, hW'']⟩

/-- The generator of the last entry. -/
def eqZeroOfSumSq.last.gen (gs : List (Expr V)) (g₀ : Expr V) (π : List (FStep V)) :
    List (FStep V) :=
  (eqZeroOfSumSq.last.pack gs g₀ π).1

/-- The generator of `eq_zero_of_sum_sq` on the reversed list, for the first-order form `G` of
the entry: if `G` is the form of an entry of the prefix, the generator of the prefix on the
list of `∑ prefix² = 0`; otherwise the generator of the last entry. -/
def eqZeroOfSumSq.genR : List (Expr V) → List (FStep V) → FExpr V → List (FStep V)
  | [], _, _ => []
  | g₀ :: r, π, G =>
    if G ∈ r.reverse.map ofExpr then eqZeroOfSumSq.genR r (eqZeroOfSumSq.pre.gen r.reverse g₀ π) G
    else eqZeroOfSumSq.last.gen r.reverse g₀ π

/-- The generator of `eq_zero_of_sum_sq` for the entry `g` (a function of its first-order
form). -/
def eqZeroOfSumSq.gen (gs : List (Expr V)) (π : List (FStep V)) (g : Expr V) :
    List (FStep V) :=
  eqZeroOfSumSq.genR gs.reverse π (ofExpr g)

theorem eqZeroOfSumSq.gen_snoc (gs : List (Expr V)) (g₀ : Expr V) (π : List (FStep V))
    (g : Expr V) :
    eqZeroOfSumSq.gen (gs ++ [g₀]) π g =
      if ofExpr g ∈ gs.map ofExpr then eqZeroOfSumSq.gen gs (eqZeroOfSumSq.pre.gen gs g₀ π) g
      else eqZeroOfSumSq.last.gen gs g₀ π := by
  simp only [eqZeroOfSumSq.gen, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, eqZeroOfSumSq.genR, List.reverse_reverse]

end L

@[blueprint "uni:example-eq-zero-of-sum-sq"
  (statement := /-- \emph{Example (c), one descent step, with the lists named.} If $\pi$
    realizes $\mathsf{Cert}[c,s]\vdash_{\mathcal H}\ \Rightarrow\sum(g_1\cdot g_1,\dots,
    g_m\cdot g_m)=\underline0$, then under the hypotheses of the library's rule, for every
    entry $g$ the generator (a recursion on the list, which reads $g$ through its first-order
    form) realizes $\mathsf{Cert}[c,\ s+500(m+1)^2W]\vdash_{\mathcal H}\ \Rightarrow
    g=\underline0$. -/)]
theorem LRealizes.eq_zero_of_sum_sq {H : Set (Judgement V)} {c : ℕ} (gs : List (Expr V))
    {W : ℕ} (hW : sizeList (gs.map fun g => mul g g) + 4 ≤ W) (hc : opDepthList gs + 3 ≤ c)
    {s : ℕ} {π : List (FStep V)}
    (h : LRealizes π H c s ([] ⟹ᶜ [.eq (sum (gs.map fun g => mul g g)) (const 0)])) :
    ∀ g ∈ gs, LRealizes (L.eqZeroOfSumSq.gen gs π g) H c (s + 500 * (gs.length + 1) ^ 2 * W)
      ([] ⟹ᶜ [.eq g (const 0)]) := by
  induction gs using List.reverseRecOn generalizing s π with
  | nil => intro g hg; simp at hg
  | append_singleton gs g₀ ih =>
    have hW' : sizeList (gs.map fun g => mul g g) + 4 ≤ W := by
      simp only [List.map_append, sizeList_append] at hW
      omega
    have hc' : opDepthList gs + 3 ≤ c := by depth_tac
    intro g hg
    rw [L.eqZeroOfSumSq.gen_snoc]
    split_ifs with hmem
    · obtain ⟨g', hg', he⟩ := List.mem_map.1 hmem
      have z := ih hW' hc' (π := L.eqZeroOfSumSq.pre.gen gs g₀ π)
        ((L.eqZeroOfSumSq.pre.pack gs g₀ π).2 hW hc h) g' hg'
      have e : L.eqZeroOfSumSq.gen gs (L.eqZeroOfSumSq.pre.gen gs g₀ π) g' =
          L.eqZeroOfSumSq.gen gs (L.eqZeroOfSumSq.pre.gen gs g₀ π) g := by
        simp only [L.eqZeroOfSumSq.gen, he]
      rw [e] at z
      have hlen : 500 * ((gs ++ [g₀]).length + 1) ^ 2 * W
          = 500 * (gs.length + 1) ^ 2 * W + 1000 * (gs.length + 1) * W + 500 * W := by
        simp only [List.length_append, List.length_cons, List.length_nil]; ring
      refine (z.mono_cost (s' := s + 500 * ((gs ++ [g₀]).length + 1) ^ 2 * W)
        (by rw [hlen]; omega)).of_ofJ_eq
        (Example.eq_zero_of_sum_sq (gs ++ [g₀]) hW hc h.derives g hg) ?_
      simp [ofJ, ofAtom, ofExpr, he]
    · have hg₀ : g = g₀ := by
        rcases List.mem_append.1 hg with hg | hg
        · exact absurd (List.mem_map_of_mem hg) hmem
        · simpa using hg
      subst hg₀
      exact (L.eqZeroOfSumSq.last.pack gs g π).2 hW hc h

/-! ### The library's statements, recovered -/

example : type_of% @Example.prod_congr_tt.{u} := fun l X a b ha hb hval hc => by
  classical
  exact (LRealizes.prod_congr_tt l X a b ha hb hval hc).derives

example : type_of% @Example.orbit_product.{u} := fun l X w Λ A hw hc => by
  classical
  exact (LRealizes.orbit_product l X w Λ A hw hc).derives

example : type_of% @Example.tab_restrict.{u} := fun ps xs f ρ hps hρ => by
  classical
  exact (LRealizes.tab_restrict ps xs f ρ hps hρ).derives

example : type_of% @Example.sum_mul_sum.{u} := fun as bs hc => by
  classical
  exact (LRealizes.sum_mul_sum as bs hc).derives

example : type_of% @Example.nonneg_sum_sq.{u} := fun gs => fun hW hc => by
  classical
  exact (LRealizes.nonneg_sum_sq gs hW hc).derives

example : type_of% @Example.eq_zero_of_sum_sq.{u} := fun gs => fun hW hc => fun h g hg => by
  classical
  obtain ⟨_, h⟩ := h.exists_lrealizes
  exact (LRealizes.eq_zero_of_sum_sq gs hW hc h g hg).derives

end Example

end Cert

end TC0SubExp
