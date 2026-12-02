import TC0SubExp.Uniform.Compile.Enc
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsProdCert

/-!
# Certificates of the encoding at bounded depth (stage U4, part P0)

For every constant `k`, the encoding `Cert.encN k` of `TC0SubExp/Uniform/Compile/Enc.lean` is a
polynomial-time function of the expression **on every input**, in the form in which a generator
of the compile layer takes an encoded expression as an operand: its width (in unary), its sign
bit and the list of its magnitude bits (`Cert.encN_fst_polyTime`, `encN_sign_polyTime`,
`encN_mags_polyTime`, proved together by induction on `k` through the case distinction
`PolyTime.fexprCases`). The same holds for the formulas of atoms (`encAtomN_polyTime`) and the
sequents of judgements (`encJN_polyTime`).

* Table terms: the encoding of `Tab(xs)` with the list of values `vals` enumerates the `2 ^ q`
  assignments of `q = |xs|` variables, but only the first `min |vals| (2 ^ q)` of them can give a
  true bit (a missing value is `0`). `tabBit_tabFun` writes the bit formula as a disjunction over
  `i < minPow2 |vals| q` of the assignment indicators of the closed form `asgIdx q i` of the `i`-th
  assignment (`assignments_eq_map`); so no hypothesis on the tables is needed.
* Integers are read through the fields `intSize`, `intTestBit`, `intLt` of the model (binary on
  the machine); the width of a sum uses `Nat.clog 2 (m + 1)`, written as the number of
  `i < m + 1` with `2 ^ i < m + 1` (`clog_eq_length_filter`, through `minPow2`).
* The operations: `Tpl.addPad`, `mulPad`, `sumOf`, `prodOf` are the interfaces `addI`, `mulI`,
  `sumI`, `prodI` of the definition modules (`addOf_eq_addI`, …), whose certificates are those
  of `Uniform/Arith/Ops*Cert.lean` (relative to `PolyTimeNatPrims`, an instance in every model
  for formulas, and `PolyTimeCRTData`).
-/

namespace TC0SubExp

namespace Cert

open CertFO ArithImpl

universe u

/-! ### The enumeration of the assignments in closed form -/

/-- The `i`-th assignment of `q` variables in the enumeration `Cert.assignments q`: the value of
the `j`-th variable is the negation of the bit `q - 1 - j` of `i`. -/
def asgIdx (q i : ℕ) : List Bool := (List.range q).map fun j => !(i.testBit (q - 1 - j))

theorem asgIdx_succ (q i : ℕ) : asgIdx (q + 1) i = (!(i.testBit q)) :: asgIdx q i := by
  simp only [asgIdx, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_sub_cancel,
    Nat.sub_zero]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  simp only [Function.comp_apply]
  congr 2
  have := List.mem_range.1 hj
  omega

theorem asgIdx_two_pow_add (q i : ℕ) : asgIdx q (2 ^ q + i) = asgIdx q i := by
  unfold asgIdx
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [Nat.testBit_two_pow_add_gt (by omega)]

/-- The enumeration of the assignments in closed form. -/
theorem assignments_eq_map : ∀ q : ℕ, assignments q = (List.range (2 ^ q)).map (asgIdx q)
  | 0 => rfl
  | q + 1 => by
    rw [assignments, assignments_eq_map q, pow_succ, Nat.mul_two, List.range_add, List.map_append,
      List.map_map, List.map_map, List.map_map]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      simp [asgIdx_succ, Nat.testBit_eq_false_of_lt hi]
    · refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      simp [asgIdx_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hi,
        asgIdx_two_pow_add]

/-! ### The bit formulas of a table term in closed form -/

/-- A filter over `range N` that rejects every index from `M` on is a filter over `range M`. -/
theorem filter_range_eq_of_false {f : ℕ → Bool} {M : ℕ} :
    ∀ {N : ℕ}, M ≤ N → (∀ i, M ≤ i → i < N → f i = false) →
      (List.range N).filter f = (List.range M).filter f
  | 0, hMN, _ => by
    obtain rfl : M = 0 := by omega
    rfl
  | N + 1, hMN, h => by
    by_cases hM : M = N + 1
    · rw [hM]
    · rw [List.range_succ, List.filter_append,
        filter_range_eq_of_false (by omega) fun i h1 h2 => h i h1 (by omega)]
      simp [h N (by omega) (by omega)]

/-- The bit formula of a table term given by its list of values, for a test `p` of the values
with `p 0 = false`: a disjunction over the first `minPow2 |vals| q` assignments only. -/
def tabBitL {V : Type u} (xs : List V) (vals : List ℤ) (p : ℤ → Bool) : Formula V :=
  Formula.or ((((List.range (minPow2 vals.length xs.length)).filter fun i =>
    p (vals.getD i 0))).map fun i => minterm xs (asgIdx xs.length i))

@[blueprint "uni:compile-tabbit-closed"
  (statement := /-- For a table term $\mathrm{Tab}(x_1,\dots,x_q)$ given by a list of values
    $(z_0,\dots,z_{L-1})$ and a test $p$ of integers with $p(0)=0$, the formula of the table
    $a\mapsto p(f(a))$ ($f$ the table function) is the disjunction of the assignment
    indicators of the $i$-th assignments $a^{(i)}$ with $i<\min(L,2^q)$ and $p(z_i)=1$. In
    particular it has at most $L$ disjuncts, whether the table is full or not. -/)]
theorem tabBit_tabFun {V : Type u} (xs : List V) (vals : List ℤ) {p : ℤ → Bool}
    (hp : p 0 = false) :
    tabBit xs (fun a => p (tabFun xs.length vals a)) = tabBitL xs vals p := by
  unfold tabBit tabBitL
  congr 1
  rw [assignments_eq_map, List.filter_map, List.map_map]
  congr 1
  have hlen : (assignments xs.length).length = 2 ^ xs.length := EncSize.length_assignments _
  have h1 : ((List.range (2 ^ xs.length)).filter
      ((fun a => p (tabFun xs.length vals a)) ∘ asgIdx xs.length)) =
      (List.range (2 ^ xs.length)).filter fun i => p (vals.getD i 0) := by
    refine List.filter_congr fun i hi => ?_
    have hi := List.mem_range.1 hi
    have hg : (assignments xs.length)[i]'(by omega) = asgIdx xs.length i := by
      simp only [assignments_eq_map, List.getElem_map, List.getElem_range]
    have := tabFun_getElem (q := xs.length) (vals := vals) (i := i) (by omega)
    rw [hg] at this
    simp only [Function.comp_apply, this, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp [hi]
  rw [h1]
  refine filter_range_eq_of_false (by simp [minPow2]) fun i h1 h2 => ?_
  have : vals.length ≤ i := by
    simp only [minPow2] at h1
    omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none this, hp]

theorem take_two_pow_eq_minPow2 (q : ℕ) (vals : List ℤ) :
    vals.take (2 ^ q) = vals.take (minPow2 vals.length q) := by
  unfold minPow2
  by_cases h : vals.length ≤ 2 ^ q
  · rw [min_eq_left h, List.take_of_length_le h, List.take_of_length_le le_rfl]
  · rw [min_eq_right (by omega)]

/-- The width of the encoding of a table term, in closed form. -/
theorem enc_tab_fst {V : Type u} (xs : List V) (vals : List ℤ) :
    (enc Tpl (.tab xs (tabFun xs.length vals))).1 =
      max 1 (listMax ((vals.take (minPow2 vals.length xs.length)).map fun z => z.natAbs.size)) := by
  simp only [enc, tabWidth_tabFun, tabWidthL, take_two_pow_eq_minPow2]

theorem enc_tab_sign {V : Type u} (xs : List V) (vals : List ℤ) :
    (enc Tpl (.tab xs (tabFun xs.length vals))).2.sign =
      tabBitL xs vals fun z => decide (z < 0) := by
  simp only [enc, encTab]
  exact tabBit_tabFun xs vals (p := fun z => decide (z < 0)) (by decide)

theorem enc_tab_mags {V : Type u} (xs : List V) (vals : List ℤ) :
    (enc Tpl (.tab xs (tabFun xs.length vals))).2.mags =
      (List.range (enc Tpl (.tab xs (tabFun xs.length vals))).1).map fun i =>
        tabBitL xs vals fun z => z.natAbs.testBit i := by
  simp only [enc, encTab, Interface.mags]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact tabBit_tabFun xs vals (p := fun z => z.natAbs.testBit i) (by simp)

theorem enc_const_mags {V : Type u} (c : ℤ) :
    (enc Tpl (.const c : Expr V)).2.mags =
      (List.range (max 1 c.natAbs.size)).map fun i =>
        bif c.natAbs.testBit i then (Formula.top : Formula V) else Formula.bot := by
  simp only [enc, Interface.mags, Interface.const]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  cases c.natAbs.testBit i <;> rfl

theorem enc_const_sign {V : Type u} (c : ℤ) :
    (enc Tpl (.const c : Expr V)).2.sign =
      bif decide (c < 0) then (Formula.top : Formula V) else Formula.bot := by
  simp only [enc, Interface.const]
  by_cases h : c < 0 <;> simp [h]

/-! ### The number of binary digits `⌈log₂ n⌉` -/

theorem clog_eq_length_filter (n : ℕ) :
    Nat.clog 2 n = ((List.range n).filter fun i => decide (minPow2 n i < n)).length := by
  have h : ((List.range n).filter fun i => decide (minPow2 n i < n)) =
      (List.range n).filter fun i => decide (i < Nat.clog 2 n) := by
    refine List.filter_congr fun i _ => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, minPow2]
    have := Nat.clog_le_iff_le_pow (b := 2) (by norm_num) (x := n) (y := i)
    constructor
    · intro h1
      by_contra h2
      have := this.1 (by omega)
      omega
    · intro h1
      have : ¬ n ≤ 2 ^ i := fun h2 => by have := this.2 h2; omega
      omega
  rw [h, length_filter_range_lt]
  have : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)).2 (Nat.lt_two_pow_self).le
  omega

/-! ### Widths of lists of encodings -/

theorem maxWidth_eq_listMax {V : Type u} (L : List (Σ B : ℕ, Interface V B)) :
    maxWidth L = max 1 (listMax (L.map Sigma.fst)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [maxWidth, ih, List.map_cons, listMax_cons]
    omega

/-! ### Leaf certificates -/

section Leaves

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

@[fun_prop] theorem asgIdx_polyTime {q i : α → ℕ} (hq : PolyTime q) (hi : PolyTime i) :
    PolyTime fun x => asgIdx (q x) (i x) := by
  unfold asgIdx
  fun_prop

@[fun_prop] theorem minterm_polyTime [Inhabited W] {xs : α → List W} {a : α → List Bool}
    (hxs : PolyTime xs) (ha : PolyTime a) : PolyTime fun x => minterm (xs x) (a x) := by
  have hz : PolyTime fun x => (xs x).zip (a x) :=
    PolyTime.zipWithFO (f := fun _ v b => (v, b)) (by fun_prop) hxs ha
  unfold minterm Formula.ofClause
  fun_prop

/-- The bit formula of a table term in closed form, for a test of the values that may depend on
the input. -/
@[fun_prop] theorem tabBitL_polyTime [Inhabited W] {xs : α → List W} {vals : α → List ℤ}
    {p : α → ℤ → Bool} (hxs : PolyTime xs) (hvals : PolyTime vals)
    (hp : PolyTime fun q : α × ℤ => p q.1 q.2) :
    PolyTime fun x => tabBitL (xs x) (vals x) (p x) := by
  unfold tabBitL
  fun_prop

end Leaves

/-! ### The operations of the templates `Tpl` -/

theorem tpl_addPad {V : Type u} {B B' : ℕ} (x : Interface V B) (y : Interface V B') :
    Tpl.addPad x y = addI (x.pad (le_max_left B B')) (y.pad (le_max_right B B')) :=
  addOf_eq_addI _ _

theorem tpl_mulPad {V : Type u} {B B' : ℕ} (x : Interface V B) (y : Interface V B') :
    Tpl.mulPad x y = mulI (x.pad (le_max_left B B')) (y.pad (le_max_right B B')) :=
  mulOf_eq_mulI addTemplate sumTemplate _ _

theorem tpl_sumOf {V : Type u} {m B : ℕ} (xs : Fin m → Interface V B) :
    Tpl.sumOf xs = sumI xs :=
  sumOf_eq_sumI addTemplate xs

theorem tpl_prodOf {V : Type u} {m B : ℕ} (xs : Fin m → Interface V B) :
    Tpl.prodOf xs = prodI xs :=
  prodOf_eq_prodI addTemplate mulTemplate sumTemplate xs

theorem resize_mags_eq {V : Type u} {B : ℕ} (x : Interface V B) (B' : ℕ) :
    (resize x B').mags = (List.range B').map (magSeq x) := by
  refine List.ext_getElem (by simp [Interface.mags]) fun i _ _ => ?_
  simp [Interface.mags, resize, magSeq]

/-! ### Certificates of the operations, for an encoding with certified components -/

/-- The three components of an encoding are polynomial-time: the form in which a generator takes
an encoded expression as an operand. -/
@[blueprint "uni:compile-enc-polytime-def"
  (statement := /-- An encoding $E$ of first-order expressions by interfaces is
    \emph{polynomial-time} if its width (in unary), its sign bit and the list of its magnitude
    bits are polynomial-time functions of the expression. -/)]
def EncPolyTime [PolyTimeCertFOModel] {W : Type} [HasCode W]
    (E : FExpr W → Σ B : ℕ, Interface W B) : Prop :=
  PolyTime (fun e => (E e).1) ∧ PolyTime (fun e => (E e).2.sign) ∧
    PolyTime (fun e => (E e).2.mags)

section Ops

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]
  {E : FExpr W → Σ B : ℕ, Interface W B}

/-- The sign bit of the signed sum of two interface operands. -/
theorem addI_sign_polyTime' {B : α → ℕ} {x y : (ξ : α) → Interface W (B ξ)}
    (hB : PolyTime B) (hx_sign : PolyTime fun ξ => (x ξ).sign)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hy_sign : PolyTime fun ξ => (y ξ).sign)
    (hy_mags : PolyTime fun ξ => (y ξ).mags) : PolyTime fun ξ => (addI (x ξ) (y ξ)).sign := by
  fun_prop

theorem EncPolyTime.fst' (hE : EncPolyTime E) {a : α → FExpr W} (ha : PolyTime a) :
    PolyTime fun x => (E (a x)).1 := hE.1.comp ha

theorem EncPolyTime.sign' (hE : EncPolyTime E) {a : α → FExpr W} (ha : PolyTime a) :
    PolyTime fun x => (E (a x)).2.sign := hE.2.1.comp ha

theorem EncPolyTime.mags' (hE : EncPolyTime E) {a : α → FExpr W} (ha : PolyTime a) :
    PolyTime fun x => (E (a x)).2.mags := hE.2.2.comp ha

theorem EncPolyTime.neg (hE : EncPolyTime E) {a : α → FExpr W} (ha : PolyTime a) :
    PolyTime (fun x => (E (a x)).2.neg.sign) ∧ PolyTime (fun x => (E (a x)).2.neg.mags) := by
  have h2 := hE.sign' ha
  have h3 := hE.mags' ha
  exact ⟨by unfold Interface.neg; fun_prop, h3⟩

theorem EncPolyTime.add (hE : EncPolyTime E) {a b : α → FExpr W} (ha : PolyTime a)
    (hb : PolyTime b) :
    PolyTime (fun x => (Tpl.addPad (E (a x)).2 (E (b x)).2).sign) ∧
      PolyTime (fun x => (Tpl.addPad (E (a x)).2 (E (b x)).2).mags) := by
  have h1a := hE.fst' ha
  have h1b := hE.fst' hb
  have h2a := hE.sign' ha
  have h2b := hE.sign' hb
  have h3a := hE.mags' ha
  have h3b := hE.mags' hb
  have hB : PolyTime fun x => max (E (a x)).1 (E (b x)).1 := by fun_prop
  simp only [tpl_addPad]
  refine ⟨addI_sign_polyTime' hB h2a (by fun_prop) h2b (by fun_prop), by fun_prop⟩

theorem EncPolyTime.mul (hE : EncPolyTime E) {a b : α → FExpr W} (ha : PolyTime a)
    (hb : PolyTime b) :
    PolyTime (fun x => (Tpl.mulPad (E (a x)).2 (E (b x)).2).sign) ∧
      PolyTime (fun x => (Tpl.mulPad (E (a x)).2 (E (b x)).2).mags) := by
  have h1a := hE.fst' ha
  have h1b := hE.fst' hb
  have h2a := hE.sign' ha
  have h2b := hE.sign' hb
  have h3a := hE.mags' ha
  have h3b := hE.mags' hb
  have hB : PolyTime fun x => max (E (a x)).1 (E (b x)).1 := by fun_prop
  simp only [tpl_mulPad]
  exact ⟨mulI_sign_polyTime hB h2a (by fun_prop) h2b (by fun_prop),
    mulI_mags_polyTime hB (by fun_prop) (by fun_prop)⟩

theorem EncPolyTime.maxWidth (hE : EncPolyTime E) {l : α → List (FExpr W)} (hl : PolyTime l) :
    PolyTime fun x => maxWidth ((l x).map E) := by
  have h1 : PolyTime fun p : α × FExpr W => (E p.2).1 := hE.fst' (PolyTime.snd PolyTime.id')
  have h : PolyTime fun x => max 1 (listMax ((l x).map fun e => (E e).1)) := by fun_prop
  refine h.congr fun x => ?_
  rw [maxWidth_eq_listMax, List.map_map]
  rfl

/-- The sign bits and the magnitude bits of the resized encodings of a list of expressions (the
operands of `sumI` and `prodI`). -/
theorem EncPolyTime.operands (hE : EncPolyTime E) {l : α → List (FExpr W)} (hl : PolyTime l) :
    (PolyTime fun x => List.ofFn fun t : Fin ((l x).map E).length =>
      (resize (((l x).map E).get t).2 (Cert.maxWidth ((l x).map E))).sign) ∧
    (PolyTime fun x => List.ofFn fun t : Fin ((l x).map E).length =>
      (resize (((l x).map E).get t).2 (Cert.maxWidth ((l x).map E))).mags) := by
  have hB := hE.maxWidth hl
  have h2 : PolyTime fun p : α × FExpr W => (E p.2).2.sign := hE.sign' (PolyTime.snd PolyTime.id')
  have h3 : PolyTime fun p : α × FExpr W => (E p.2).2.mags := hE.mags' (PolyTime.snd PolyTime.id')
  have hm : PolyTime fun p : α × FExpr W =>
      (List.range (Cert.maxWidth ((l p.1).map E))).map (magSeq (E p.2).2) := by
    have hB' : PolyTime fun p : α × FExpr W => Cert.maxWidth ((l p.1).map E) :=
      hB.comp (PolyTime.fst PolyTime.id')
    have h3' : PolyTime fun q : (α × FExpr W) × ℕ => (E q.1.2).2.mags :=
      h3.comp (PolyTime.fst PolyTime.id')
    exact PolyTime.map (magSeq_polyTime (x := fun q : (α × FExpr W) × ℕ => (E q.1.2).2) h3'
      (PolyTime.snd PolyTime.id')) (PolyTime.range hB')
  refine ⟨?_, ?_⟩
  · refine (show PolyTime fun x => (l x).map fun e => (E e).2.sign by fun_prop).congr fun x => ?_
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem, resize]
    rw [List.getElem_map]
  · refine (PolyTime.map (f := fun x e =>
      (List.range (Cert.maxWidth ((l x).map E))).map (magSeq (E e).2)) hm hl).congr fun x => ?_
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem, resize_mags_eq]
    rw [List.getElem_map]

theorem EncPolyTime.sum [PolyTimeCRTData] (hE : EncPolyTime E) {l : α → List (FExpr W)}
    (hl : PolyTime l) :
    PolyTime (fun x => (sumEnc Tpl ((l x).map E)).1) ∧
      PolyTime (fun x => (sumEnc Tpl ((l x).map E)).2.sign) ∧
      PolyTime (fun x => (sumEnc Tpl ((l x).map E)).2.mags) := by
  have hB := hE.maxWidth hl
  obtain ⟨hS, hM⟩ := hE.operands hl
  have hm : PolyTime fun x => ((l x).map E).length :=
    (show PolyTime fun x => (l x).length by fun_prop).congr fun x => (List.length_map _).symm
  have hc : PolyTime fun x => Nat.clog 2 (((l x).map E).length + 1) := by
    refine (show PolyTime fun x => ((List.range ((l x).length + 1)).filter fun i =>
      decide (minPow2 ((l x).length + 1) i < (l x).length + 1)).length
      by fun_prop).congr fun x => ?_
    rw [List.length_map, clog_eq_length_filter]
  refine ⟨by unfold sumEnc; fun_prop, ?_, ?_⟩
  · refine (sumI_sign_polyTime (m := fun x => ((l x).map E).length)
      (B := fun x => Cert.maxWidth ((l x).map E))
      (xs := fun x t => resize (((l x).map E).get t).2 (Cert.maxWidth ((l x).map E)))
      hm hB hS hM).congr fun x => ?_
    simp only [sumEnc, tpl_sumOf]
  · refine (sumI_mags_polyTime (m := fun x => ((l x).map E).length)
      (B := fun x => Cert.maxWidth ((l x).map E))
      (xs := fun x t => resize (((l x).map E).get t).2 (Cert.maxWidth ((l x).map E)))
      hm hB hS hM).congr fun x => ?_
    simp only [sumEnc, tpl_sumOf]

theorem EncPolyTime.prod [PolyTimeCRTData] (hE : EncPolyTime E) {l : α → List (FExpr W)}
    (hl : PolyTime l) :
    PolyTime (fun x => (prodEnc Tpl ((l x).map E)).1) ∧
      PolyTime (fun x => (prodEnc Tpl ((l x).map E)).2.sign) ∧
      PolyTime (fun x => (prodEnc Tpl ((l x).map E)).2.mags) := by
  have hB := hE.maxWidth hl
  obtain ⟨hS, hM⟩ := hE.operands hl
  have hm : PolyTime fun x => ((l x).map E).length :=
    (show PolyTime fun x => (l x).length by fun_prop).congr fun x => (List.length_map _).symm
  refine ⟨by unfold prodEnc; fun_prop, ?_, ?_⟩
  · refine (prodI_sign_polyTime (m := fun x => ((l x).map E).length)
      (B := fun x => Cert.maxWidth ((l x).map E))
      (xs := fun x t => resize (((l x).map E).get t).2 (Cert.maxWidth ((l x).map E)))
      hm hB hS hM).congr fun x => ?_
    simp only [prodEnc, tpl_prodOf]
  · refine (prodI_mags_polyTime (m := fun x => ((l x).map E).length)
      (B := fun x => Cert.maxWidth ((l x).map E))
      (xs := fun x t => resize (((l x).map E).get t).2 (Cert.maxWidth ((l x).map E)))
      hm hB hM).congr fun x => ?_
    simp only [prodEnc, tpl_prodOf]

end Ops

/-! ### The leaves -/

section LeafCerts

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

theorem encLeaf_const {c : α → ℤ} (hc : PolyTime c) :
    PolyTime (fun x => (enc Tpl (.const (c x) : Expr W)).1) ∧
      PolyTime (fun x => (enc Tpl (.const (c x) : Expr W)).2.sign) ∧
      PolyTime (fun x => (enc Tpl (.const (c x) : Expr W)).2.mags) := by
  have h0 : PolyTime fun _ : α => (0 : ℤ) := PolyTime.const _
  refine ⟨?_, ?_, ?_⟩
  · exact (show PolyTime fun x => max 1 (c x).natAbs.size by fun_prop).congr fun _ => rfl
  · exact (show PolyTime fun x => bif decide (c x < 0) then (Formula.top : Formula W)
      else Formula.bot by fun_prop).congr fun x => (enc_const_sign (c x)).symm
  · exact (show PolyTime fun x => (List.range (max 1 (c x).natAbs.size)).map fun i =>
      bif (c x).natAbs.testBit i then (Formula.top : Formula W) else Formula.bot
      by fun_prop).congr fun x => (enc_const_mags (c x)).symm

theorem encLeaf_tab [Inhabited W] {xs : α → List W} {vals : α → List ℤ} (hxs : PolyTime xs)
    (hvals : PolyTime vals) :
    PolyTime (fun x => (enc Tpl (.tab (xs x) (tabFun (xs x).length (vals x)))).1) ∧
      PolyTime (fun x => (enc Tpl (.tab (xs x) (tabFun (xs x).length (vals x)))).2.sign) ∧
      PolyTime (fun x => (enc Tpl (.tab (xs x) (tabFun (xs x).length (vals x)))).2.mags) := by
  have h1 : PolyTime fun x => (enc Tpl (.tab (xs x) (tabFun (xs x).length (vals x)))).1 :=
    (show PolyTime fun x => max 1 (listMax (((vals x).take (minPow2 (vals x).length
      (xs x).length)).map fun z => z.natAbs.size)) by fun_prop).congr fun x =>
        (enc_tab_fst (xs x) (vals x)).symm
  refine ⟨h1, ?_, ?_⟩
  · exact (show PolyTime fun x => tabBitL (xs x) (vals x) (fun z => decide (z < 0))
      by fun_prop).congr fun x => (enc_tab_sign (xs x) (vals x)).symm
  · have hp : PolyTime fun q : (α × ℕ) × ℤ => q.2.natAbs.testBit q.1.2 := by fun_prop
    have h : PolyTime fun x =>
        (List.range (enc Tpl (.tab (xs x) (tabFun (xs x).length (vals x)))).1).map fun i =>
          tabBitL (xs x) (vals x) fun z => z.natAbs.testBit i :=
      PolyTime.map (tabBitL_polyTime (xs := fun q : α × ℕ => xs q.1)
        (vals := fun q : α × ℕ => vals q.1) (p := fun q z => z.natAbs.testBit q.2)
        (by fun_prop) (by fun_prop) hp) (PolyTime.range h1)
    exact h.congr fun x => (enc_tab_mags (xs x) (vals x)).symm

end LeafCerts

/-! ### The encoding at bounded depth -/

section Main

variable [PolyTimeCertFOModel] [PolyTimeCRTData] {α W : Type} [HasCode α] [HasCode W]
  [Inhabited W]

/-- **The encoding at depth `k` is polynomial-time**, for every constant `k`: its width (in
unary), its sign bit and its magnitude bits, on every expression. -/
@[blueprint "uni:compile-encn-polytime"
  (statement := /-- In a model for first-order certificates with the data of the Chinese
    remaindering, for every constant $k$ the width, the sign bit and the list of the magnitude
    bits of the encoding $[\![e]\!]_k$ at depth $k$ are polynomial-time functions of the
    first-order expression $e$ (the width in unary). -/)]
theorem encN_polyTime (k : ℕ) : EncPolyTime (encN k : FExpr W → Σ B : ℕ, Interface W B) := by
  have hc := encLeaf_const (W := W) (c := fun q : FExpr W × ℤ => q.2) (by fun_prop)
  have ht := encLeaf_tab (xs := fun q : FExpr W × (List W × List ℤ) => q.2.1)
    (vals := fun q : FExpr W × (List W × List ℤ) => q.2.2) (by fun_prop) (by fun_prop)
  have hz := encLeaf_const (W := W) (α := FExpr W) (c := fun _ => 0) (by fun_prop)
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · exact PolyTime.fexprCases (F := fun _ e => (encN 0 e).1)
        (f1 := fun _ c => (enc Tpl (.const c : Expr W)).1)
        (f2 := fun _ xs vals => (enc Tpl (.tab xs (tabFun xs.length vals))).1)
        (f3 := fun _ _ => (enc Tpl (.const 0 : Expr W)).1)
        (f4 := fun _ _ _ => (enc Tpl (.const 0 : Expr W)).1)
        (f5 := fun _ _ _ => (enc Tpl (.const 0 : Expr W)).1)
        (f6 := fun _ _ => (enc Tpl (.const 0 : Expr W)).1)
        (f7 := fun _ _ => (enc Tpl (.const 0 : Expr W)).1)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' hc.1 ht.1 (PolyTime.const _)
        (PolyTime.const _) (PolyTime.const _) (PolyTime.const _) (PolyTime.const _)
    · exact PolyTime.fexprCases (F := fun _ e => (encN 0 e).2.sign)
        (f1 := fun _ c => (enc Tpl (.const c : Expr W)).2.sign)
        (f2 := fun _ xs vals => (enc Tpl (.tab xs (tabFun xs.length vals))).2.sign)
        (f3 := fun _ _ => (enc Tpl (.const 0 : Expr W)).2.sign)
        (f4 := fun _ _ _ => (enc Tpl (.const 0 : Expr W)).2.sign)
        (f5 := fun _ _ _ => (enc Tpl (.const 0 : Expr W)).2.sign)
        (f6 := fun _ _ => (enc Tpl (.const 0 : Expr W)).2.sign)
        (f7 := fun _ _ => (enc Tpl (.const 0 : Expr W)).2.sign)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' hc.2.1 ht.2.1 (PolyTime.const _)
        (PolyTime.const _) (PolyTime.const _) (PolyTime.const _) (PolyTime.const _)
    · exact PolyTime.fexprCases (F := fun _ e => (encN 0 e).2.mags)
        (f1 := fun _ c => (enc Tpl (.const c : Expr W)).2.mags)
        (f2 := fun _ xs vals => (enc Tpl (.tab xs (tabFun xs.length vals))).2.mags)
        (f3 := fun _ _ => (enc Tpl (.const 0 : Expr W)).2.mags)
        (f4 := fun _ _ _ => (enc Tpl (.const 0 : Expr W)).2.mags)
        (f5 := fun _ _ _ => (enc Tpl (.const 0 : Expr W)).2.mags)
        (f6 := fun _ _ => (enc Tpl (.const 0 : Expr W)).2.mags)
        (f7 := fun _ _ => (enc Tpl (.const 0 : Expr W)).2.mags)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' hc.2.2 ht.2.2 (PolyTime.const _)
        (PolyTime.const _) (PolyTime.const _) (PolyTime.const _) (PolyTime.const _)
  | succ k ih =>
    have hs := PolyTime.snd (PolyTime.id' (α := FExpr W × FExpr W))
    have hp1 := PolyTime.fst (PolyTime.snd (PolyTime.id' (α := FExpr W × (FExpr W × FExpr W))))
    have hp2 := PolyTime.snd (PolyTime.snd (PolyTime.id' (α := FExpr W × (FExpr W × FExpr W))))
    have hl := PolyTime.snd (PolyTime.id' (α := FExpr W × List (FExpr W)))
    have hn := ih.neg hs
    have ha := ih.add hp1 hp2
    have hm := ih.mul hp1 hp2
    have hsum := ih.sum hl
    have hprod := ih.prod hl
    refine ⟨?_, ?_, ?_⟩
    · exact PolyTime.fexprCases (F := fun _ e => (encN (k + 1) e).1)
        (f1 := fun _ c => (enc Tpl (.const c : Expr W)).1)
        (f2 := fun _ xs vals => (enc Tpl (.tab xs (tabFun xs.length vals))).1)
        (f3 := fun _ a => (encN k a).1)
        (f4 := fun _ a b => max (encN k a).1 (encN k b).1 + 1)
        (f5 := fun _ a b => 2 * max (encN k a).1 (encN k b).1)
        (f6 := fun _ es => (sumEnc Tpl (es.map (encN k))).1)
        (f7 := fun _ es => (prodEnc Tpl (es.map (encN k))).1)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' hc.1 ht.1 (ih.fst' hs)
        (by have := ih.fst' hp1; have := ih.fst' hp2; fun_prop)
        (by have := ih.fst' hp1; have := ih.fst' hp2; fun_prop) hsum.1 hprod.1
    · exact PolyTime.fexprCases (F := fun _ e => (encN (k + 1) e).2.sign)
        (f1 := fun _ c => (enc Tpl (.const c : Expr W)).2.sign)
        (f2 := fun _ xs vals => (enc Tpl (.tab xs (tabFun xs.length vals))).2.sign)
        (f3 := fun _ a => (encN k a).2.neg.sign)
        (f4 := fun _ a b => (Tpl.addPad (encN k a).2 (encN k b).2).sign)
        (f5 := fun _ a b => (Tpl.mulPad (encN k a).2 (encN k b).2).sign)
        (f6 := fun _ es => (sumEnc Tpl (es.map (encN k))).2.sign)
        (f7 := fun _ es => (prodEnc Tpl (es.map (encN k))).2.sign)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' hc.2.1 ht.2.1 hn.1 ha.1 hm.1 hsum.2.1
        hprod.2.1
    · exact PolyTime.fexprCases (F := fun _ e => (encN (k + 1) e).2.mags)
        (f1 := fun _ c => (enc Tpl (.const c : Expr W)).2.mags)
        (f2 := fun _ xs vals => (enc Tpl (.tab xs (tabFun xs.length vals))).2.mags)
        (f3 := fun _ a => (encN k a).2.neg.mags)
        (f4 := fun _ a b => (Tpl.addPad (encN k a).2 (encN k b).2).mags)
        (f5 := fun _ a b => (Tpl.mulPad (encN k a).2 (encN k b).2).mags)
        (f6 := fun _ es => (sumEnc Tpl (es.map (encN k))).2.mags)
        (f7 := fun _ es => (prodEnc Tpl (es.map (encN k))).2.mags)
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) PolyTime.id' hc.2.2 ht.2.2 hn.2 ha.2 hm.2 hsum.2.2
        hprod.2.2

/-- `encN` with an expression operand: the width. -/
@[fun_prop] theorem encN_fst_polyTime (k : ℕ) {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun x => (encN k (e x)).1 :=
  (encN_polyTime k).fst' he

/-- `encN` with an expression operand: the sign bit. -/
@[fun_prop] theorem encN_sign_polyTime (k : ℕ) {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun x => (encN k (e x)).2.sign :=
  (encN_polyTime k).sign' he

/-- `encN` with an expression operand: the magnitude bits. -/
@[fun_prop] theorem encN_mags_polyTime (k : ℕ) {e : α → FExpr W} (he : PolyTime e) :
    PolyTime fun x => (encN k (e x)).2.mags :=
  (encN_polyTime k).mags' he

end Main

/-! ### Atoms and judgements -/

theorem eqFormula_eq_range {V : Type u} {B B' : ℕ} (x : Interface V B) (y : Interface V B') :
    eqFormula x y = Formula.and (iffFormula x.sign y.sign ::
      (List.range (max B B')).map fun i => iffFormula (magSeq x i) (magSeq y i)) := by
  unfold eqFormula
  congr 2
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp [resize, magSeq]

section Atoms

variable [PolyTimeCertFOModel] {α W : Type} [HasCode α] [HasCode W]

@[fun_prop] theorem iffFormula_polyTime {F G : α → Formula W} (hF : PolyTime F)
    (hG : PolyTime G) : PolyTime fun x => iffFormula (F x) (G x) := by
  unfold iffFormula
  fun_prop

/-- The equality formula of two interface operands. -/
@[fun_prop] theorem eqFormula_polyTime {B B' : α → ℕ} {x : (ξ : α) → Interface W (B ξ)}
    {y : (ξ : α) → Interface W (B' ξ)} (hB : PolyTime B) (hB' : PolyTime B')
    (hxs : PolyTime fun ξ => (x ξ).sign) (hxm : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hym : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => eqFormula (x ξ) (y ξ) :=
  (show PolyTime fun ξ => Formula.and (iffFormula (x ξ).sign (y ξ).sign ::
      (List.range (max (B ξ) (B' ξ))).map fun i => iffFormula (magSeq (x ξ) i) (magSeq (y ξ) i))
    by fun_prop).congr fun ξ => (eqFormula_eq_range (x ξ) (y ξ)).symm

variable [PolyTimeCRTData] [Inhabited W]

/-- **The formula of an atom at depth `k` is polynomial-time.** -/
@[fun_prop] theorem encAtomN_polyTime (k : ℕ) {P : α → FAtom W} (hP : PolyTime P) :
    PolyTime fun x => encAtomN k (P x) :=
  PolyTime.fatomCases (F := fun _ P => encAtomN k P) (f1 := fun _ v b => Formula.ofLit (v, b))
    (f2 := fun _ a b => eqFormula (encN k a).2 (encN k b).2)
    (f3 := fun _ a => Formula.neg (encN k a).2.sign)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) hP (by fun_prop) (by fun_prop)
    (by fun_prop)

/-- **The sequent of a judgement at depth `k` is polynomial-time**, for every constant `k`. -/
@[fun_prop, blueprint "uni:compile-encjn-polytime"
  (statement := /-- In a model for first-order certificates with the data of the Chinese
    remaindering, for every constant $k$ the sequent of a first-order judgement with the
    encodings at depth $k$ (and the formula of an atom) is a polynomial-time function of the
    judgement (of the atom). -/)]
theorem encJN_polyTime (k : ℕ) {J : α → FJudgement W} (hJ : PolyTime J) :
    PolyTime fun x => encJN k (J x) := by
  unfold encJN
  fun_prop

end Atoms

end Cert

end TC0SubExp
