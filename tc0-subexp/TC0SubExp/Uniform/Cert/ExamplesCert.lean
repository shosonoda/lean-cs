import TC0SubExp.Uniform.Cert.Examples
import TC0SubExp.Uniform.Cert.ListsBCert
import TC0SubExp.Uniform.Cert.RestrictCert

/-!
# Certificates of the generators of the representative derivations (stage U5, part M)

The generators of `Uniform/Cert/Examples.lean` are polynomial-time functions of the first-order
images of their data in every `PolyTimeCertFOModel`, with the conventions of
`Uniform/Cert/ListsACert.lean` (`lcertL`, the simp set `lcert_unfold`, families at `ι = ℕ`,
recursions by `prefixRec_polyTime` and `natRecWrapS`).

* A table `f` on the variables `xs` enters through its tabulation `tabulate |xs| f`; a partial
  assignment `ρ` through its view `r : PView` with `ρ v = r.get v` (variables `ℕ`, the
  convention of `Uniform/Cert/RestrictCert.lean`).
* `eq_zero_of_sum_sq`: the generator for the entry `g` stops at the first entry of the list
  with the first-order form of `g` (`eqZeroOfSumSq.gen_eq`, a closed form proved by induction);
  the steps above it are wraps, iterated by `natRecWrapS`.
-/

namespace TC0SubExp

namespace Cert

open CertFO
open _root_.TC0SubExp.Cert.Expr

attribute [lcert_unfold] Example.L.prodCongrTt.gen Example.L.prodCongrTt.pack
  Example.L.orbitProduct.gen Example.L.orbitProduct.pack Example.L.sumMulSum.gen
  Example.L.sumMulSum.pack Example.L.nonnegSumSq.step.gen Example.L.nonnegSumSq.step.pack
  Example.L.eqZeroOfSumSq.pre.gen Example.L.eqZeroOfSumSq.pre.pack
  Example.L.eqZeroOfSumSq.last.gen Example.L.eqZeroOfSumSq.last.pack

/-- A map over a list as a map over its positions (private: `Uniform/Cert/ProdSum.lean` has a
lemma of the same name with another order of arguments). -/
private theorem map_eq_map_range_getD {β γ : Type*} (f : β → γ) (l : List β) (d : β) :
    l.map f = (List.range l.length).map fun i => f (l.getD i d) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < l.length := by simpa using h₁
  simp [List.getElem?_eq_getElem hi]

/-! ### The closed form of the generator of `eq_zero_of_sum_sq` -/

namespace Example.L.eqZeroOfSumSq

variable {V : Type*} [DecidableEq V]

/-- The lists of the prefixes, from the top: `t` steps to the prefix. -/
def iter (gs : List (Expr V)) (π : List (FStep V)) : ℕ → List (FStep V)
  | 0 => π
  | t + 1 => pre.gen (gs.take (gs.length - 1 - t)) (gs.getD (gs.length - 1 - t) (const 0))
      (iter gs π t)

theorem iter_snoc (gs : List (Expr V)) (g₀ : Expr V) (π : List (FStep V)) :
    ∀ t, t + 1 ≤ gs.length + 1 →
      iter (gs ++ [g₀]) π (t + 1) = iter gs (pre.gen gs g₀ π) t
  | 0, _ => by simp [iter, List.getD_eq_getElem?_getD]
  | t + 1, ht => by
    rw [iter, iter_snoc gs g₀ π t (by omega), iter]
    have hk : gs.length + 1 - 1 - (t + 1) = gs.length - 1 - t := by omega
    have hlt : gs.length - 1 - t < gs.length := by omega
    simp only [List.length_append, List.length_cons, List.length_nil, hk,
      List.take_append_of_le_length hlt.le, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hlt]

/-- **The closed form**: the generator for `g` is the generator of the last entry at the
first entry with the first-order form of `g` (the last entry if there is none), applied to the
list obtained by the steps to the prefixes above it. -/
theorem gen_eq (gs : List (Expr V)) (π : List (FStep V)) (g : Expr V) :
    gen gs π g = if gs.length = 0 then [] else
      last.gen (gs.take (min ((gs.map ofExpr).idxOf (ofExpr g)) (gs.length - 1)))
        (gs.getD (min ((gs.map ofExpr).idxOf (ofExpr g)) (gs.length - 1)) (const 0))
        (iter gs π (gs.length - 1 - min ((gs.map ofExpr).idxOf (ofExpr g)) (gs.length - 1))) := by
  induction gs using List.reverseRecOn generalizing π with
  | nil => rfl
  | append_singleton gs g₀ ih =>
    have hl : (gs ++ [g₀]).length ≠ 0 := by simp
    rw [gen_snoc]
    simp only [hl, ↓reduceIte]
    by_cases hmem : ofExpr g ∈ gs.map ofExpr
    · simp only [hmem, ↓reduceIte]
      have hne : gs.length ≠ 0 := by
        rintro h
        simp [List.length_eq_zero_iff.1 h] at hmem
      rw [ih]
      simp only [hne, ↓reduceIte]
      have hidx : ((gs.map ofExpr).idxOf (ofExpr g)) < gs.length := by
        simpa using List.idxOf_lt_length_of_mem hmem
      have e1 : ((gs ++ [g₀]).map ofExpr).idxOf (ofExpr g) = (gs.map ofExpr).idxOf (ofExpr g) := by
        rw [List.map_append, List.idxOf_append_of_mem hmem]
      simp only [e1, List.length_append, List.length_cons, List.length_nil]
      have m1 : min ((gs.map ofExpr).idxOf (ofExpr g)) (gs.length - 1) =
          (gs.map ofExpr).idxOf (ofExpr g) := by omega
      have m2 : min ((gs.map ofExpr).idxOf (ofExpr g)) (gs.length + 0 + 1 - 1) =
          (gs.map ofExpr).idxOf (ofExpr g) := by omega
      rw [m1, m2, List.take_append_of_le_length hidx.le, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
      have e2 : gs.length + 0 + 1 - 1 - (gs.map ofExpr).idxOf (ofExpr g) =
          (gs.length - 1 - (gs.map ofExpr).idxOf (ofExpr g)) + 1 := by omega
      rw [e2, iter_snoc gs g₀ π _ (by omega)]
    · simp only [hmem, ↓reduceIte]
      have e1 : ((gs ++ [g₀]).map ofExpr).idxOf (ofExpr g) =
          gs.length + [ofExpr g₀].idxOf (ofExpr g) := by
        rw [List.map_append, List.idxOf_append_of_notMem hmem, List.length_map, List.map_cons,
          List.map_nil]
      simp only [e1, List.length_append, List.length_cons, List.length_nil]
      have m : min (gs.length + [ofExpr g₀].idxOf (ofExpr g)) (gs.length + 0 + 1 - 1) =
          gs.length := by omega
      rw [m, List.take_left' rfl, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
      simp [iter]

end Example.L.eqZeroOfSumSq

section Certs

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W] [DecidableEq W]

/-! ### (a) Local truth tables -/

@[blueprint "uni:example-prodcongrtt-gen-poly-time"
  (statement := /-- The generator of Example (a) is polynomial-time in the index list, the
    variable lists of the blocks and the first-order images of the two families. -/)]
theorem Example.L.prodCongrTt.gen_polyTime {l : α → List ℕ} {X : α → ℕ → List W}
    {a b : α → ℕ → Expr W} (hl : PolyTime l) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (ha : PolyTime fun p : α × ℕ => ofExpr (a p.1 p.2))
    (hb : PolyTime fun p : α × ℕ => ofExpr (b p.1 p.2)) :
    PolyTime fun x => Example.L.prodCongrTt.gen (l x) (X x) (a x) (b x) := by
  lcertL [Example.L.prodCongrTt.gen]

@[blueprint "uni:example-orbitproduct-gen-poly-time"
  (statement := /-- The generator of Example (a), orbit form, is polynomial-time in the index
    list, the variable lists, the tabulations of the tables $w_\omega$, the index lists
    $\Lambda_\omega$ and the tabulations of the tables $A_{\omega,\beta}$. -/)]
theorem Example.L.orbitProduct.gen_polyTime {l : α → List ℕ} {X : α → ℕ → List W}
    {w : α → ℕ → List Bool → ℤ} {Λ : α → ℕ → List ℕ} {A : α → ℕ → ℕ → List Bool → ℤ}
    (hl : PolyTime l) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hw : PolyTime fun p : α × ℕ => tabulate (X p.1 p.2).length (w p.1 p.2))
    (hΛ : PolyTime fun p : α × ℕ => Λ p.1 p.2)
    (hA : PolyTime fun q : (α × ℕ) × ℕ => tabulate (X q.1.1 q.1.2).length (A q.1.1 q.1.2 q.2)) :
    PolyTime fun x => Example.L.orbitProduct.gen (l x) (X x) (w x) (Λ x) (A x) := by
  have ha : PolyTime fun p : α × ℕ => ofExpr (tab (X p.1 p.2) (w p.1 p.2)) := by
    simp only [ofExpr]; fun_prop
  have hb : PolyTime fun p : α × ℕ =>
      ofExpr (sum ((Λ p.1 p.2).map fun β => tab (X p.1 p.2) (A p.1 p.2 β))) := by
    simp only [ofExpr, ofExprList_eq_map, List.map_map, Function.comp_def]
    fun_prop
  exact (Example.L.prodCongrTt.gen_polyTime hl hX ha hb).congr fun _ => rfl

@[blueprint "uni:example-tabrestrict-gen-poly-time"
  (statement := /-- Over the variables $\mathbb N$: the generator of the restriction of one
    table is polynomial-time in the literals, the variables, the tabulation of the table and
    the view $r$ of the partial assignment ($\rho(v)=r(v)$ for every $v$). -/)]
theorem Example.L.tabRestrict.gen_polyTime {ps : α → List (ℕ × Bool)} {xs : α → List ℕ}
    {f : α → List Bool → ℤ} {ρ : α → ℕ → Option Bool} {r : α → PView} (hps : PolyTime ps)
    (hxs : PolyTime xs) (hf : PolyTime fun x => tabulate (xs x).length (f x))
    (hr : PolyTime r) (hρ : ∀ x v, ρ x v = (r x).get v) :
    PolyTime fun x => Example.L.tabRestrict.gen (ps x) (xs x) (f x) (ρ x) := by
  have e : ∀ x, ofExpr ((tab (xs x) (f x)).restrict (ρ x)) =
      .tab (xs x) (restrictVals (r x) (xs x) (tabulate (xs x).length (f x))) := fun x => by
    have h := restrictVals_tabulate (f := id) (ρ := ρ x) (r := r x) (hρ x) (xs x) (f x)
    rw [List.map_id] at h
    rw [h]
    simp [ofExpr, Expr.restrict]
  have h1 : PolyTime fun x => ofExpr ((tab (xs x) (f x)).restrict (ρ x)) :=
    (show PolyTime fun x =>
      (FExpr.tab (xs x) (restrictVals (r x) (xs x) (tabulate (xs x).length (f x))) : FExpr ℕ)
      by fun_prop).congr fun x => (e x).symm
  simp only [Example.L.tabRestrict.gen, Example.L.tabRestrict.pack, ofAtom, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil]
  have h2 : PolyTime fun x => ofExpr (tab (xs x) (f x)) := by simp only [ofExpr]; fun_prop
  fun_prop

/-! ### (b) Rectangular distributivity -/

@[blueprint "uni:example-summulsum-gen-poly-time"
  (statement := /-- The generator of Example (b) is polynomial-time in the first-order images
    of the two lists. -/)]
theorem Example.L.sumMulSum.gen_polyTime {as bs : α → List (Expr W)}
    (has : PolyTime fun x => (as x).map ofExpr) (hbs : PolyTime fun x => (bs x).map ofExpr) :
    PolyTime fun x => Example.L.sumMulSum.gen (as x) (bs x) := by
  have hd : ∀ x, (as x).map (fun e => (FAtom.eq ((ofExpr e).mul (FExpr.sum ((bs x).map ofExpr)))
      (FExpr.sum ((bs x).map fun b => (ofExpr e).mul (ofExpr b))),
        Example.L.mulSum.gen e (bs x))) =
      (List.range (as x).length).map fun i =>
        (FAtom.eq ((ofExpr ((as x).getD i (const 0))).mul (FExpr.sum ((bs x).map ofExpr)))
          (FExpr.sum ((bs x).map fun b => (ofExpr ((as x).getD i (const 0))).mul (ofExpr b))),
          Example.L.mulSum.gen ((as x).getD i (const 0)) (bs x)) := fun x =>
    map_eq_map_range_getD _ _ _
  have hg : PolyTime fun q : α × ℕ => ofExpr ((as q.1).getD q.2 (const 0)) := by
    simp only [ofExpr_getD]
    have := polyTime_fst (β := ℕ) has
    fun_prop
  have hbs' := polyTime_fst (β := ℕ) hbs
  have hm := Example.L.mulSum.gen_polyTime hg hbs'
  have hmb := map_ofExpr_polyTime (l := fun q : α × ℕ => bs q.1)
    (F := fun q e => (ofExpr ((as q.1).getD q.2 (const 0))).mul e) hbs'
    (by have := polyTime_fst (β := FExpr W) hg; fun_prop)
  have h4 : PolyTime fun x => (as x).map (fun e => (FAtom.eq
      ((ofExpr e).mul (FExpr.sum ((bs x).map ofExpr)))
      (FExpr.sum ((bs x).map fun b => (ofExpr e).mul (ofExpr b))),
        Example.L.mulSum.gen e (bs x))) :=
    (show PolyTime fun x => (List.range (as x).length).map fun i =>
        (FAtom.eq ((ofExpr ((as x).getD i (const 0))).mul (FExpr.sum ((bs x).map ofExpr)))
          (FExpr.sum ((bs x).map fun b => (ofExpr ((as x).getD i (const 0))).mul (ofExpr b))),
          Example.L.mulSum.gen ((as x).getD i (const 0)) (bs x)) by
      have hl : PolyTime fun x => (as x).length := by
        simpa using (by fun_prop : PolyTime fun x => ((as x).map ofExpr).length)
      fun_prop).congr fun x => (hd x).symm
  have hsb : PolyTime fun x => ofExpr (sum (bs x)) := by
    simp only [ofExpr, ofExprList_eq_map]; fun_prop
  have h1 := Example.L.sumMul.gen_polyTime has hsb
  have h2 := map_ofExpr_polyTime (F := fun x e => e.mul (FExpr.sum ((bs x).map ofExpr))) has
    (by have := polyTime_fst (β := FExpr W) hbs; fun_prop)
  have h3 := map_ofExpr_polyTime (l := as)
    (F := fun x e => FExpr.sum ((bs x).map fun b => e.mul (ofExpr b))) has (by
      have := map_ofExpr_polyTime (l := fun q : α × FExpr W => bs q.1)
        (F := fun q e => q.2.mul e) (polyTime_fst (β := FExpr W) hbs) (by fun_prop)
      fun_prop)
  have h5 := map_ofExpr_polyTime (l := as) (F := fun x e => FAtom.eq
      (e.mul (FExpr.sum ((bs x).map ofExpr))) (FExpr.sum ((bs x).map fun b => e.mul (ofExpr b))))
    has (by
      have := map_ofExpr_polyTime (l := fun q : α × FExpr W => bs q.1)
        (F := fun q e => q.2.mul e) (polyTime_fst (β := FExpr W) hbs) (by fun_prop)
      have := polyTime_fst (β := FExpr W) hbs
      fun_prop)
  lcertL [Example.L.sumMulSum.gen]

/-! ### (c) One descent step -/

theorem Example.L.nonnegSumSq.step.gen_polyTime {gs : α → List (Expr W)} {g : α → Expr W}
    {π : α → List (FStep W)} (hgs : PolyTime fun x => (gs x).map ofExpr)
    (hg : PolyTime fun x => ofExpr (g x)) (hπ : PolyTime π) :
    PolyTime fun x => Example.L.nonnegSumSq.step.gen (gs x) (g x) (π x) := by
  have h1 := map_ofExpr_polyTime (F := fun _ e => e.mul e) hgs (by fun_prop)
  lcertL [Example.L.nonnegSumSq.step.gen]

omit [PolyTimeCertFOModel] [HasCode W] in
theorem Example.L.nonnegSumSq.step.isWrap (gs : List (Expr W)) (g : Expr W) :
    IsWrap fun π => Example.L.nonnegSumSq.step.gen gs g π := by
  wrap_unfold [Example.L.nonnegSumSq.step.gen]

@[blueprint "uni:example-nonnegsumsq-gen-poly-time"
  (statement := /-- The generator of the nonnegativity of a sum of squares is polynomial-time
    in the first-order images of the entries. -/)]
theorem Example.L.nonnegSumSq.gen_polyTime {gs : α → List (Expr W)}
    (hgs : PolyTime fun x => (gs x).map ofExpr) :
    PolyTime fun x => Example.L.nonnegSumSq.gen (gs x) :=
  prefixRec_polyTime ofExpr (const 0) (fun _ _ _ => Example.L.nonnegSumSq.gen_snoc _ _)
    (fun _ _ _ => Example.L.nonnegSumSq.step.isWrap _ _)
    (by lcertL [Example.L.nonnegSumSq.gen, Example.L.nonnegSumSq.genR, List.reverse_nil,
      Example.L.nonnegSumSq.base.pack])
    (Example.L.nonnegSumSq.step.gen_polyTime (img_take hgs) (img_getD (const 0) hgs)
      (by fun_prop)) hgs

theorem Example.L.eqZeroOfSumSq.pre.gen_polyTime {gs : α → List (Expr W)} {g₀ : α → Expr W}
    {π : α → List (FStep W)} (hgs : PolyTime fun x => (gs x).map ofExpr)
    (hg : PolyTime fun x => ofExpr (g₀ x)) (hπ : PolyTime π) :
    PolyTime fun x => Example.L.eqZeroOfSumSq.pre.gen (gs x) (g₀ x) (π x) := by
  have h1 := map_ofExpr_polyTime (F := fun _ e => e.mul e) hgs (by fun_prop)
  have h2 := Example.L.nonnegSumSq.gen_polyTime hgs
  lcertL [Example.L.eqZeroOfSumSq.pre.gen]

omit [PolyTimeCertFOModel] [HasCode W] in
theorem Example.L.eqZeroOfSumSq.pre.isWrap (gs : List (Expr W)) (g₀ : Expr W) :
    IsWrap fun π => Example.L.eqZeroOfSumSq.pre.gen gs g₀ π := by
  wrap_unfold [Example.L.eqZeroOfSumSq.pre.gen]

theorem Example.L.eqZeroOfSumSq.last.gen_polyTime {gs : α → List (Expr W)} {g₀ : α → Expr W}
    {π : α → List (FStep W)} (hgs : PolyTime fun x => (gs x).map ofExpr)
    (hg : PolyTime fun x => ofExpr (g₀ x)) (hπ : PolyTime π) :
    PolyTime fun x => Example.L.eqZeroOfSumSq.last.gen (gs x) (g₀ x) (π x) := by
  have h1 := map_ofExpr_polyTime (F := fun _ e => e.mul e) hgs (by fun_prop)
  have h2 := Example.L.nonnegSumSq.gen_polyTime hgs
  lcertL [Example.L.eqZeroOfSumSq.last.gen]

@[blueprint "uni:example-eqzeroofsumsq-gen-poly-time"
  (statement := /-- The generator of the descent step (Example (c)) is polynomial-time in the
    first-order images of the entries and of the entry $g$, and in the list of the
    premise. -/)]
theorem Example.L.eqZeroOfSumSq.gen_polyTime {gs : α → List (Expr W)} {π : α → List (FStep W)}
    {g : α → Expr W} (hgs : PolyTime fun x => (gs x).map ofExpr) (hπ : PolyTime π)
    (hg : PolyTime fun x => ofExpr (g x)) :
    PolyTime fun x => Example.L.eqZeroOfSumSq.gen (gs x) (π x) (g x) := by
  have hl : PolyTime fun x => (gs x).length := by
    simpa using (by fun_prop : PolyTime fun x => ((gs x).map ofExpr).length)
  have hi : PolyTime fun x => min (((gs x).map ofExpr).idxOf (ofExpr (g x))) ((gs x).length - 1) :=
    by have := idxOf_polyTime hg hgs; fun_prop
  have hS : PolyTime fun p : (α × ℕ) × List (FStep W) =>
      Example.L.eqZeroOfSumSq.pre.gen ((gs p.1.1).take ((gs p.1.1).length - 1 - p.1.2))
        ((gs p.1.1).getD ((gs p.1.1).length - 1 - p.1.2) (const 0)) p.2 := by
    have hgs' := polyTime_pre (W := W) hgs
    have hl' := polyTime_pre (W := W) hl
    refine Example.L.eqZeroOfSumSq.pre.gen_polyTime ?_ ?_ (by fun_prop)
    · simpa [List.map_take] using (by fun_prop : PolyTime fun p : (α × ℕ) × List (FStep W) =>
        ((gs p.1.1).map ofExpr).take ((gs p.1.1).length - 1 - p.1.2))
    · simpa [ofExpr_getD] using (by fun_prop : PolyTime fun p : (α × ℕ) × List (FStep W) =>
        ((gs p.1.1).map ofExpr).getD ((gs p.1.1).length - 1 - p.1.2) (ofExpr (const 0)))
  have hit : PolyTime fun x => Example.L.eqZeroOfSumSq.iter (gs x) (π x)
      ((gs x).length - 1 - min (((gs x).map ofExpr).idxOf (ofExpr (g x))) ((gs x).length - 1)) :=
    natRecWrapS (f := fun x t => Example.L.eqZeroOfSumSq.iter (gs x) (π x) t) (b := π)
      (S := fun x t ρ => Example.L.eqZeroOfSumSq.pre.gen ((gs x).take ((gs x).length - 1 - t))
        ((gs x).getD ((gs x).length - 1 - t) (const 0)) ρ)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Example.L.eqZeroOfSumSq.pre.isWrap _ _) hπ hS
      (by fun_prop)
  have hlast := Example.L.eqZeroOfSumSq.last.gen_polyTime
    (gs := fun x => (gs x).take (min (((gs x).map ofExpr).idxOf (ofExpr (g x)))
      ((gs x).length - 1)))
    (g₀ := fun x => (gs x).getD (min (((gs x).map ofExpr).idxOf (ofExpr (g x)))
      ((gs x).length - 1)) (const 0))
    (by simpa [List.map_take] using (by fun_prop : PolyTime fun x =>
      ((gs x).map ofExpr).take (min (((gs x).map ofExpr).idxOf (ofExpr (g x)))
        ((gs x).length - 1))))
    (by simpa [ofExpr_getD] using (by fun_prop : PolyTime fun x =>
      ((gs x).map ofExpr).getD (min (((gs x).map ofExpr).idxOf (ofExpr (g x)))
        ((gs x).length - 1)) (ofExpr (const 0)))) hit
  exact (PolyTime.ite (c := fun x => (gs x).length = 0) (by fun_prop) (by fun_prop) hlast).congr
    fun x => (Example.L.eqZeroOfSumSq.gen_eq (gs x) (π x) (g x)).symm

end Certs

end Cert

end TC0SubExp
