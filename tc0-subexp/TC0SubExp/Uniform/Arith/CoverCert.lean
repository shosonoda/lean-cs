import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.SumLawsCountCert

/-!
# The certificate of the cover of the minterms of a block (stage U3, part F2)

`tallyAdd_cover.gen X a b` (= `tallyAddCoverFlat.gen`, `Pilot/FlatTools.lean`) is the pilot's
small-tautology generator with the flat evaluation (`PTK.tautNodupGenFlat`) on the atoms
`0, …, b - 1` in `ℕ`, with the bits of the block substituted into every line. Its certificate,
in a model for formulas and relative to the hypothesis on `2 ^ b` (the cover has `2 ^ b` cases),
comes from two closed forms:

* `PTK.CoverCert.caseSplit_gen_eq`: the case split `caseSplit.gen` on `q` variables (a recursion
  whose family changes at each step) is a `flatMap` over the leaves `k < 2 ^ q`: the derivation
  at the assignment `leafAsg q k` (the value of the `i`-th variable is the negated digit `i` of
  `k`), then the lines of the nodes that the leaf closes (`leafPost`: the nodes at the levels
  `i` such that the digits of `k` below `i` are all `1`; the line of the negation rule if the
  digit `i` is `0`, the line of the cut otherwise).
* `PTK.CoverCert.ofEvalEqTrueFlat_gen_eq`: the two searches `find?` of `ofEvalEqTrueFlat.gen` as
  `filter`, `isEmpty` and `headD`.

On the atoms `range b` the assignment of a leaf is `v ↦ (v < b) && !k.testBit v`
(`assignOf_range_leafAsg`) and the literals are a `map` (`leafPost_range`); the evaluation
generator is certified in `Pilot/FormulaModel.lean` (`evalGenFlat_polyTime`). With it the
certificate of `tallyAddLaw.gen` (`Arith/SumLawsCountCert.lean`) holds without the hypothesis on
the cover (`tallyAddLaw.gen_polyTime'`).
-/

namespace TC0SubExp

open Formula

namespace PTK

namespace CoverCert

variable {V : Type}

/-- The assignment of the leaf `k` of the case split on `q` variables. -/
def leafAsg (q k : ℕ) : List Bool := (List.range q).map fun i => !k.testBit i

/-- The lines after the leaf `k`. -/
def leafPost (Γ Δ : List (Formula V)) (xs : List V) (k : ℕ) : Derivation V :=
  (List.range xs.length).flatMap fun i =>
    if (List.range i).all k.testBit then
      [lits (xs.drop (i + 1)) ((leafAsg xs.length k).drop (i + 1)) ++ Γ ⟹
        if k.testBit i then Δ else ((xs.drop i).take 1).map (fun x => neg (var x)) ++ Δ]
    else []

theorem leafAsg_even (q k : ℕ) : leafAsg (q + 1) (2 * k) = true :: leafAsg q k := by
  simp only [leafAsg, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [Nat.testBit_zero]
  · refine List.map_congr_left fun i _ => ?_
    simp [Function.comp, Nat.testBit_succ]

theorem leafAsg_odd (q k : ℕ) : leafAsg (q + 1) (2 * k + 1) = false :: leafAsg q k := by
  simp only [leafAsg, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [Nat.testBit_zero]
  · refine List.map_congr_left fun i _ => ?_
    have h : (2 * k + 1) / 2 = k := by omega
    simp [Function.comp, Nat.testBit_succ, h]


theorem testBit_two_mul_succ (k j : ℕ) : (2 * k).testBit (j + 1) = k.testBit j := by
  have h : 2 * k / 2 = k := by omega
  rw [Nat.testBit_succ, h]

theorem testBit_two_mul_add_one_succ (k j : ℕ) : (2 * k + 1).testBit (j + 1) = k.testBit j := by
  have h : (2 * k + 1) / 2 = k := by omega
  rw [Nat.testBit_succ, h]

/-- A left leaf closes the node of the first variable by its negation rule. -/
theorem leafPost_even (Γ Δ : List (Formula V)) (x : V) (xs : List V) (k : ℕ) :
    leafPost Γ Δ (x :: xs) (2 * k) =
      [lits xs (leafAsg xs.length k) ++ Γ ⟹ neg (var x) :: Δ] := by
  simp only [leafPost, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map]
  have h0 : (2 * k).testBit 0 = false := by simp [Nat.testBit_zero]
  have hrest : ∀ i ∈ List.range xs.length,
      (if (0 :: (List.range i).map Nat.succ).all (2 * k).testBit then
        [lits ((x :: xs).drop (i.succ + 1)) ((leafAsg (xs.length + 1) (2 * k)).drop (i.succ + 1))
          ++ Γ ⟹ if (2 * k).testBit i.succ then Δ
            else (((x :: xs).drop i.succ).take 1).map (fun x => neg (var x)) ++ Δ]
      else []) = [] := by
    intro i _
    simp [h0]
  rw [List.flatMap_congr hrest]
  simp [h0, leafAsg_even]

/-- A right leaf closes the node of the first variable by its cut, then the nodes above. -/
theorem leafPost_odd (Γ Δ : List (Formula V)) (x : V) (xs : List V) (k : ℕ) :
    leafPost Γ Δ (x :: xs) (2 * k + 1) =
      [lits xs (leafAsg xs.length k) ++ Γ ⟹ Δ] ++ leafPost Γ Δ xs k := by
  simp only [leafPost, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
    List.flatMap_map]
  have h0 : (2 * k + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  simp [h0, leafAsg_odd, testBit_two_mul_add_one_succ, Function.comp_def]

/-- The numbers below `2 n`, in pairs. -/
theorem range_mul_two (n : ℕ) :
    List.range (n * 2) = (List.range n).flatMap fun k => [2 * k, 2 * k + 1] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * 2 = n * 2 + 1 + 1 by ring, List.range_succ, List.range_succ, ih,
      List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [Nat.mul_comm n 2]

/-- **The case split in closed form**: one block per leaf `k < 2 ^ q`, the derivation at the
assignment `leafAsg q k` followed by the lines of the nodes that the leaf closes. -/
@[blueprint "uni:case-split-gen-closed"
  (statement := /-- The case split on $q$ variables is the concatenation, over the leaves
    $k<2^q$, of the derivation at the assignment $a_i=1-\mathrm{bit}_i(k)$ and of the lines
    of the nodes that the leaf $k$ closes: for every level $i$ such that the digits of $k$
    below $i$ are all $1$, the line of the negation rule if $\mathrm{bit}_i(k)=0$ and the line
    of the cut otherwise. -/)]
theorem caseSplit_gen_eq (Γ Δ : List (Formula V)) (xs : List V)
    (ς : List Bool → Derivation V) :
    caseSplit.gen Γ Δ xs ς = (List.range (2 ^ xs.length)).flatMap fun k =>
      ς (leafAsg xs.length k) ++ leafPost Γ Δ xs k := by
  induction xs generalizing ς with
  | nil => simp [caseSplit.gen_nil, leafAsg, leafPost]
  | cons x xs ih =>
    rw [caseSplit.gen_cons, ih, List.length_cons, pow_succ, range_mul_two, List.flatMap_assoc]
    refine List.flatMap_congr fun k _ => ?_
    simp [byCases.gen_eq, leafAsg_even, leafAsg_odd, leafPost_even, leafPost_odd]

/-- The assignment of the values `l.map g` to the variables `l`. -/
theorem assignOf_map [DecidableEq V] (l : List V) (g : V → Bool) (v : V) :
    assignOf l (l.map g) v = (decide (v ∈ l) && g v) := by
  induction l with
  | nil => simp [assignOf]
  | cons x l ih =>
    by_cases h : v = x
    · subst h
      simp [assignOf]
    · simp [assignOf, Function.update, h, ih]

/-- The leaf `k` of the case split on the atoms `0, …, c - 1`, its assignment as a function. -/
theorem assignOf_range_leafAsg (c k : ℕ) :
    assignOf (List.range c) (leafAsg c k) = fun v => decide (v < c) && !k.testBit v := by
  funext v
  rw [leafAsg, assignOf_map]
  simp

/-- The lines after a leaf on the atoms `0, …, c - 1`, the literals as a `map`. -/
theorem leafPost_range (Γ Δ : List (Formula ℕ)) (c k : ℕ) :
    leafPost Γ Δ (List.range c) k = (List.range c).flatMap fun i =>
      if (List.range i).all k.testBit then
        [((List.range c).drop (i + 1)).map (fun v => ofLit (v, !k.testBit v)) ++ Γ ⟹
          if k.testBit i then Δ else (((List.range c).drop i).take 1).map (fun x => neg (var x))
            ++ Δ]
      else [] := by
  simp only [leafPost, leafAsg, List.length_range, ← List.map_drop, lits_map]

/-- `ofEvalEqTrueFlat.gen` with its two searches as `filter`, `isEmpty` and `headD`. -/
theorem ofEvalEqTrueFlat_gen_eq [DecidableEq V] (σ : V → Bool) (xs : List V)
    (Γ Δ : List (Formula V)) (d : Formula V) :
    ofEvalEqTrueFlat.gen σ xs Γ Δ =
      bif (Γ.filter fun A => !A.eval σ).isEmpty then
        (bif (Δ.filter fun B => B.eval σ).isEmpty then []
        else weakenLe.gen (lits xs (xs.map σ)) [(Δ.filter fun B => B.eval σ).headD d]
          (lits xs (xs.map σ) ++ Γ) Δ
          (evalGenFlat σ xs ((Δ.filter fun B => B.eval σ).headD d)))
      else weakenLe.gen ((Γ.filter fun A => !A.eval σ).headD d :: lits xs (xs.map σ)) []
        (lits xs (xs.map σ) ++ Γ) Δ
        (evalGenFlat σ xs ((Γ.filter fun A => !A.eval σ).headD d)) := by
  rw [ofEvalEqTrueFlat.gen, ← List.head?_filter, ← List.head?_filter]
  cases Γ.filter fun A => !A.eval σ <;> cases Δ.filter fun B => B.eval σ <;> rfl

end CoverCert

section Cert

variable [PolyTimeFormulaModel] {α : Type} [HasCode α]

namespace CoverCert

/-- `List.all` with a test that may depend on the input. -/
theorem all_polyTime {β : Type} [HasCode β] {p : α → β → Bool} {l : α → List β}
    (hp : PolyTime fun q : α × β => p q.1 q.2) (hl : PolyTime l) :
    PolyTime fun x => (l x).all (p x) := by
  have h : PolyTime fun x => ((l x).filter fun y => !p x y).isEmpty :=
    PolyTime.isEmpty (PolyTime.filter (by fun_prop) hl)
  refine h.congr fun x => ?_
  generalize l x = L
  induction L with
  | nil => rfl
  | cons y L ih => cases hy : p x y <;> simp [hy, ih]

/-- The lines after a leaf of the case split on the atoms `0, …, c - 1`. -/
theorem leafPost_polyTime {Γ Δ : α → List (Formula ℕ)} {c k : α → ℕ}
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hc : PolyTime c) (hk : PolyTime k) :
    PolyTime fun x => leafPost (Γ x) (Δ x) (List.range (c x)) (k x) := by
  simp only [leafPost_range]
  have ha : PolyTime fun p : α × ℕ => (List.range p.2).all (k p.1).testBit :=
    all_polyTime (by fun_prop) (by fun_prop)
  fun_prop

/-- The derivation at a leaf of the case split on the atoms `0, …, c - 1`. -/
theorem leaf_polyTime {Γ Δ : α → List (Formula ℕ)} {c : α → ℕ} (hΓ : PolyTime Γ)
    (hΔ : PolyTime Δ) (hc : PolyTime c) :
    PolyTime fun p : α × ℕ =>
      ofEvalEqTrueFlat.gen (fun v => decide (v < c p.1) && !p.2.testBit v)
        (List.range (c p.1)) (Γ p.1) (Δ p.1) := by
  simp only [ofEvalEqTrueFlat_gen_eq _ _ _ _ Formula.top]
  fun_prop

/-- The pilot's small-tautology generator with the flat evaluation on the atoms `0, …, c - 1`,
relative to the hypothesis on `2 ^ c`. -/
theorem tautNodupGenFlat_range_polyTime {Γ Δ : α → List (Formula ℕ)} {c : α → ℕ}
    (hΓ : PolyTime Γ) (hΔ : PolyTime Δ) (hc : PolyTime c) (hP : PolyTime fun x => 2 ^ c x) :
    PolyTime fun x => tautNodupGenFlat (List.range (c x)) (Γ x) (Δ x) := by
  have hl := leaf_polyTime hΓ hΔ hc
  have hp := leafPost_polyTime (Γ := fun p : α × ℕ => Γ p.1) (Δ := fun p => Δ p.1)
    (c := fun p => c p.1) (k := fun p => p.2) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
  have h : PolyTime fun x => (List.range (2 ^ c x)).flatMap fun k =>
      ofEvalEqTrueFlat.gen (fun v => decide (v < c x) && !k.testBit v) (List.range (c x)) (Γ x)
        (Δ x) ++ leafPost (Γ x) (Δ x) (List.range (c x)) k :=
    PolyTime.flatMap (PolyTime.append hl hp) (PolyTime.range hP)
  refine h.congr fun x => ?_
  rw [tautNodupGenFlat, caseSplit_gen_eq, List.length_range]
  simp only [assignOf_range_leafAsg]

end CoverCert

end Cert

end PTK

namespace ArithImpl

open PTK

variable [PolyTimeFormulaModel] {U β : Type} [HasCode U] [HasCode β]

/-- **Certificate of the cover generator** `tallyAdd_cover.gen` (the hypothesis `hcov` of
`tallyAddLaw.gen_polyTime` and of `winCatConsLaw.gen_polyTime_of_cover`): polynomial time in a
model for formulas, relative to the hypothesis on `2 ^ c` (the cover has `2 ^ c` cases). -/
@[fun_prop, blueprint "uni:tallyadd-cover-gen-poly-time"
  (statement := /-- In a model for formulas: the generator of the cover of the minterms of the
    block $[a,a+c)$ of $Y$ is a polynomial-time function of $(Y,a,c)$, if the bits of $Y$ and
    $2^c$ are polynomial-time in the input. -/)]
theorem tallyAdd_cover.gen_polyTime {Y : β → BitSeq U} {a c : β → ℕ}
    (hY : PolyTime fun p : β × ℕ => Y p.1 p.2) (ha : PolyTime a) (hc : PolyTime c)
    (hP : PolyTime fun x => 2 ^ c x) :
    PolyTime fun x => tallyAdd_cover.gen (Y x) (a x) (c x) := by
  have hN : PolyTime fun x => tallyAddCoverN (c x) := by
    unfold tallyAddCoverN tallyAddAtomMintermN
    fun_prop
  have hT := PTK.CoverCert.tautNodupGenFlat_range_polyTime (Γ := fun _ => [])
    (PolyTime.const _) hN hc hP
  unfold tallyAdd_cover.gen tallyAddCoverFlat.gen blockSubst
  fun_prop

/-- **Certificate of `tallyAddLaw.gen`** without the hypothesis on the cover: the certificate
of `Arith/SumLawsCountCert.lean` with the cover certified above. -/
@[fun_prop, blueprint "uni:tallyaddlaw-gen-poly-time-cover"
  (statement := /-- In a model for formulas: the generator of the addition of a block to a
    tally, at the carry generator $\kappa_\tau$, is a polynomial-time function of
    $(\mathbf A,X,a,b)$, if the bits of $X$ and $2^b$ are polynomial-time in the input. -/)]
theorem tallyAddLaw.gen_polyTime' [DecidableEq U] (τ : TautFam) {As : β → List (Formula U)}
    {X : β → BitSeq U} {a b : β → ℕ} (hAs : PolyTime As)
    (hX : PolyTime fun p : β × ℕ => X p.1 p.2) (ha : PolyTime a) (hb : PolyTime b)
    (hB : PolyTime fun x => 2 ^ b x) :
    PolyTime fun x => tallyAddLaw.gen τ (carryRecGen.{0} τ) U (As x) (X x) (a x) (b x) :=
  tallyAddLaw.gen_polyTime τ hAs hX ha hb hB (tallyAdd_cover.gen_polyTime hX ha hb hB)

end ArithImpl

end TC0SubExp
