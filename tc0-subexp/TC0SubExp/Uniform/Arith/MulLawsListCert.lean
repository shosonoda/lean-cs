import TC0SubExp.Uniform.Arith.MulLawsList
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Arith.AddLawsUnsignedCert
import TC0SubExp.Uniform.Arith.AddLawsSignedCert
import TC0SubExp.Uniform.Arith.AddLawsCert
import TC0SubExp.Uniform.Arith.SumLawsUnsignedCert

/-!
# Certificates of the generators of `Arith/MulLawsList.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/MulLawsList.lean`, in its order, with the
certificate that it is polynomial-time in the model of the context, as a function of its data
(one hypothesis per argument, families
uncurried, no hypothesis about another generator, `@[fun_prop]`, the carry generator at `carryRecGen
τ`). Written by `script/genpack2.py` (`twin-cert`). A certificate that `bitseq_cert [X.gen, X.pack]`
proves (`bitseq_cert2`) is proved; the others are holes (`:= by` and one hole line, with `-- HINT:`
and `-- TEMPLATE:` lines above) to be filled; a generator without a statement stands as a `-- NONE:`
comment.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

/-! ### Helpers: lists given by their rows, the suffix chain of the twin

A certificate with a list operand `Xs` first writes it as `ofRows R` with `R` a free variable
(`R ξ k = (Xs ξ).map fun X => X k`); `fun_prop` then reindexes the hypothesis on `R` under any
bound index, and the lemmas below give the rows of the lists built from it. -/

namespace MulLawsListCert

variable [PolyTimeFormulaModel] {U : Type} [HasCode U]

section Rows
variable {β : Type} [HasCode β]

/-- Rows of a list given by its rows. -/
theorem ofRows_rows_polyTime {R : β → ℕ → List (Formula U)} {i : β → ℕ}
    (hR : PolyTime fun p : β × ℕ => R p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => (OpsSumCert.ofRows (R x)).map fun X => X (i x) := by
  have h : PolyTime fun x =>
      (List.range (R x 0).length).map fun t => (R x (i x)).getD t Formula.bot := by
    have h0 : PolyTime fun x => R x 0 := hR.comp (g := fun x => (x, 0)) (by fun_prop)
    have hi' : PolyTime fun x => R x (i x) := hR.comp (g := fun x => (x, i x)) (by fun_prop)
    fun_prop
  exact h.congr fun x => by simp [OpsSumCert.ofRows, List.map_map, Function.comp_def]

/-- The length of a list given by its rows. -/
theorem ofRows_length_polyTime {R : β → ℕ → List (Formula U)}
    (hR : PolyTime fun p : β × ℕ => R p.1 p.2) :
    PolyTime fun x => (OpsSumCert.ofRows (R x)).length := by
  have h0 : PolyTime fun x => R x 0 := hR.comp (g := fun x => (x, 0)) (by fun_prop)
  have h : PolyTime fun x => (R x 0).length := by fun_prop
  exact h.congr fun x => by simp [OpsSumCert.ofRows]

/-- Rows of a suffix of a list. -/
theorem usumList_suffix_rows_polyTime {L : β → List (BitSeq U)} {t i : β → ℕ}
    (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2) (ht : PolyTime t)
    (hi : PolyTime i) : PolyTime fun x => (usumList_suffix (L x) (t x)).map fun X => X (i x) := by
  have hl : PolyTime fun x => (L x).map fun X => X (i x) :=
    hL.comp (g := fun x => (x, i x)) (by fun_prop)
  have h : PolyTime fun x => ((L x).map fun X => X (i x)).drop
      (((L x).map fun X => X (i x)).length - t x) := by fun_prop
  exact h.congr fun x => by simp [usumList_suffix, List.map_drop]

/-- Bits of the member that the suffix chain adds at a step. -/
theorem usumList_pick_polyTime {L : β → List (BitSeq U)} {t i : β → ℕ}
    (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2) (ht : PolyTime t)
    (hi : PolyTime i) : PolyTime fun x => usumList_pick (L x) (t x) (i x) := by
  have hl : PolyTime fun x => (L x).map fun X => X (i x) :=
    hL.comp (g := fun x => (x, i x)) (by fun_prop)
  have h : PolyTime fun x => (((L x).map fun X => X (i x)).drop
      (((L x).map fun X => X (i x)).length - (t x + 1))).headD default := by fun_prop
  refine h.congr fun x => ?_
  simp only [usumList_pick, List.length_map, ← List.map_drop]
  cases (L x).drop ((L x).length - (t x + 1)) <;> rfl


omit [PolyTimeFormulaModel] [HasCode U] [HasCode β] in
/-- The first components of a list of pairs: a prefix of the first list. -/
private theorem zip_map_fst {γ δ : Type} (A : List γ) (B : List δ) :
    (A.zip B).map Prod.fst = A.take B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih => cases B <;> simp [ih]

omit [PolyTimeFormulaModel] [HasCode U] [HasCode β] in
/-- The second components of a list of pairs: a prefix of the second list. -/
private theorem zip_map_snd {γ δ : Type} (A : List γ) (B : List δ) :
    (A.zip B).map Prod.snd = B.take A.length := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih => cases B <;> simp [ih]

omit [PolyTimeFormulaModel] [HasCode U] [HasCode β] in
/-- The length of a list of pairs, through its first components. -/
private theorem zip_length {γ δ : Type} (A : List γ) (B : List δ) :
    (A.zip B).length = (A.take B.length).length := by
  simp [List.length_zip, List.length_take, Nat.min_comm]

/-- Rows of the first components of a suffix of a list of pairs. -/
theorem usumList_suffix_zip_fst_rows_polyTime {L M : β → List (BitSeq U)}
    {t i : β → ℕ} (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2)
    (hM : PolyTime fun p : β × ℕ => (M p.1).map fun X => X p.2) (ht : PolyTime t)
    (hi : PolyTime i) :
    PolyTime fun x => ((usumList_suffix ((L x).zip (M x)) (t x)).map Prod.fst).map
      fun X => X (i x) := by
  have hl : PolyTime fun x => (L x).map fun X => X (i x) :=
    hL.comp (g := fun x => (x, i x)) (by fun_prop)
  have hm : PolyTime fun x => (M x).map fun X => X (i x) :=
    hM.comp (g := fun x => (x, i x)) (by fun_prop)
  have h : PolyTime fun x =>
      (((L x).map fun X => X (i x)).take ((M x).map fun X => X (i x)).length).drop
        ((((L x).map fun X => X (i x)).take ((M x).map fun X => X (i x)).length).length - t x) := by
    fun_prop
  refine h.congr fun x => ?_
  simp only [usumList_suffix, List.map_drop, zip_map_fst, zip_length, List.length_map,
    List.map_take, List.length_take]

/-- Rows of the second components of a suffix of a list of pairs. -/
theorem usumList_suffix_zip_snd_rows_polyTime {L M : β → List (BitSeq U)}
    {t i : β → ℕ} (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2)
    (hM : PolyTime fun p : β × ℕ => (M p.1).map fun X => X p.2) (ht : PolyTime t)
    (hi : PolyTime i) :
    PolyTime fun x => ((usumList_suffix ((L x).zip (M x)) (t x)).map Prod.snd).map
      fun X => X (i x) := by
  have hl : PolyTime fun x => (L x).map fun X => X (i x) :=
    hL.comp (g := fun x => (x, i x)) (by fun_prop)
  have hm : PolyTime fun x => (M x).map fun X => X (i x) :=
    hM.comp (g := fun x => (x, i x)) (by fun_prop)
  have h : PolyTime fun x =>
      (((M x).map fun X => X (i x)).take ((L x).map fun X => X (i x)).length).drop
        ((((L x).map fun X => X (i x)).take ((M x).map fun X => X (i x)).length).length - t x) := by
    fun_prop
  refine h.congr fun x => ?_
  simp only [usumList_suffix, List.map_drop, zip_map_snd, zip_length, List.length_map,
    List.map_take, List.length_take]

/-- Bits of the first component of the pair that the suffix chain of a list of pairs adds. -/
theorem usumList_pick_zip_fst_polyTime {L M : β → List (BitSeq U)} {t i : β → ℕ}
    (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2)
    (hM : PolyTime fun p : β × ℕ => (M p.1).map fun X => X p.2) (ht : PolyTime t)
    (hi : PolyTime i) : PolyTime fun x => (usumList_pick ((L x).zip (M x)) (t x)).1 (i x) := by
  have hl : PolyTime fun x => (L x).map fun X => X (i x) :=
    hL.comp (g := fun x => (x, i x)) (by fun_prop)
  have hm : PolyTime fun x => (M x).map fun X => X (i x) :=
    hM.comp (g := fun x => (x, i x)) (by fun_prop)
  have h : PolyTime fun x =>
      ((((L x).map fun X => X (i x)).take ((M x).map fun X => X (i x)).length).drop
        ((((L x).map fun X => X (i x)).take ((M x).map fun X => X (i x)).length).length -
          (t x + 1))).headD default := by fun_prop
  refine h.congr fun x => ?_
  have e : ∀ l : List (BitSeq U × BitSeq U), (l.headD default).1 (i x) =
      ((l.map Prod.fst).map fun X => X (i x)).headD default := fun l => by cases l <;> rfl
  rw [usumList_pick, e]
  simp only [List.map_drop, zip_map_fst, zip_length, List.length_map, List.map_take,
    List.length_take]

/-- Bits of the second component of the pair that the suffix chain of a list of pairs adds. -/
theorem usumList_pick_zip_snd_polyTime {L M : β → List (BitSeq U)} {t i : β → ℕ}
    (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2)
    (hM : PolyTime fun p : β × ℕ => (M p.1).map fun X => X p.2) (ht : PolyTime t)
    (hi : PolyTime i) : PolyTime fun x => (usumList_pick ((L x).zip (M x)) (t x)).2 (i x) := by
  have hl : PolyTime fun x => (L x).map fun X => X (i x) :=
    hL.comp (g := fun x => (x, i x)) (by fun_prop)
  have hm : PolyTime fun x => (M x).map fun X => X (i x) :=
    hM.comp (g := fun x => (x, i x)) (by fun_prop)
  have h : PolyTime fun x =>
      ((((M x).map fun X => X (i x)).take ((L x).map fun X => X (i x)).length).drop
        ((((L x).map fun X => X (i x)).take ((M x).map fun X => X (i x)).length).length -
          (t x + 1))).headD default := by fun_prop
  refine h.congr fun x => ?_
  have e : ∀ l : List (BitSeq U × BitSeq U), (l.headD default).2 (i x) =
      ((l.map Prod.snd).map fun X => X (i x)).headD default := fun l => by cases l <;> rfl
  rw [usumList_pick, e]
  simp only [List.map_drop, zip_map_snd, zip_length, List.length_map, List.map_take,
    List.length_take]

/-- The invariant sequents of `scaleAddLaw`. -/
theorem scaleAddInvSeqs_polyTime {a c c' : β → Formula U} (ha : PolyTime a)
    (hc : PolyTime c) (hc' : PolyTime c') :
    PolyTime fun x => scaleAddInvSeqs (a x) (c x) (c' x) := by
  simp only [scaleAddInvSeqs]
  fun_prop

/-- The length of a suffix of a list. -/
theorem usumList_suffix_length_polyTime {L : β → List (BitSeq U)} {t : β → ℕ}
    (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2) (ht : PolyTime t) :
    PolyTime fun x => (usumList_suffix (L x) (t x)).length := by
  have h := usumList_suffix_rows_polyTime hL ht (PolyTime.const 0)
  exact (PolyTime.length h).congr fun x => List.length_map _

end Rows

omit [PolyTimeFormulaModel] [HasCode U] in
/-- The suffix chain at its first step. -/
theorem usumList_suffix_zero {γ : Type} (L : List γ) : usumList_suffix L 0 = [] := by
  simp [usumList_suffix]

omit [PolyTimeFormulaModel] [HasCode U] in
/-- The sums of the pairs of a list, as a `zipWith` of its two projections. -/
private theorem map_uadd_pair (l : List (BitSeq U × BitSeq U)) :
    l.map (fun p => uadd p.1 p.2) = List.zipWith uadd (l.map Prod.fst) (l.map Prod.snd) := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, ih]


end MulLawsListCert

section

open MulLawsListCert

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-- Certificate of `usumList_cons.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumlist-cons-gen-poly-time"
  (statement := /-- The generator of `usumList\_cons` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumList_cons.gen_polyTime (τ : TautFam) {b : α → ℕ} {X : α → BitSeq U}
    {Xs : α → List (BitSeq U)} {n : α → ℕ} (_hb : PolyTime b)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (_hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (_hn : PolyTime n)
    (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => usumList_cons.gen τ (carryRecGen τ) U (b ξ) (X ξ) (Xs ξ) (n ξ)) := by
  bitseq_cert2 [usumList_cons.gen, usumList_cons.pack]

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime
  usumList_suffix_rows_polyTime usumList_pick_polyTime usumList_suffix_zip_fst_rows_polyTime
  usumList_suffix_zip_snd_rows_polyTime usumList_pick_zip_fst_polyTime
  usumList_pick_zip_snd_polyTime usumList_suffix_length_polyTime

/-- Certificate of `usumCongrLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumcongrlaw-gen-poly-time"
  (statement := /-- The generator of `usumCongrLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumCongrLaw.gen_polyTime (τ : TautFam) {b : α → ℕ} {Xs Ys : α → List (BitSeq U)}
    {n : α → ℕ} (hb : PolyTime b) (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => usumCongrLaw.gen τ (carryRecGen τ) U (b ξ) (Xs ξ) (Ys ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Xs = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Xs ξ).map fun X => X k, hXs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  obtain ⟨S, hS, rfl⟩ : ∃ S : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => S p.1 p.2) ∧
      Ys = fun ξ => OpsSumCert.ofRows (S ξ) :=
    ⟨fun ξ k => (Ys ξ).map fun X => X k, hYs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  bitseq_cert2 [usumCongrLaw.gen, usumCongrLaw.pack, usumList_suffix_zero]

end

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime
  usumList_suffix_rows_polyTime usumList_pick_polyTime usumList_suffix_zip_fst_rows_polyTime
  usumList_suffix_zip_snd_rows_polyTime usumList_pick_zip_fst_polyTime
  usumList_pick_zip_snd_polyTime usumList_suffix_length_polyTime

/-- Certificate of `usumZeroLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumzerolaw-gen-poly-time"
  (statement := /-- The generator of `usumZeroLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumZeroLaw.gen_polyTime (τ : TautFam) {b : α → ℕ} {Xs : α → List (BitSeq U)} {n : α → ℕ}
    (hb : PolyTime b) (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hn : PolyTime n) (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => usumZeroLaw.gen τ (carryRecGen τ) U (b ξ) (Xs ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Xs = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Xs ξ).map fun X => X k, hXs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  bitseq_cert2 [usumZeroLaw.gen, usumZeroLaw.pack]

end

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime
  usumList_suffix_rows_polyTime usumList_pick_polyTime usumList_suffix_zip_fst_rows_polyTime
  usumList_suffix_zip_snd_rows_polyTime usumList_pick_zip_fst_polyTime
  usumList_pick_zip_snd_polyTime usumList_suffix_length_polyTime

/-- Certificate of `usumAddLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumaddlaw-gen-poly-time"
  (statement := /-- The generator of `usumAddLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumAddLaw.gen_polyTime (τ : TautFam) {b : α → ℕ} {Xs Ys : α → List (BitSeq U)} {n : α → ℕ}
    (hb : PolyTime b) (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => usumAddLaw.gen τ (carryRecGen τ) U (b ξ) (Xs ξ) (Ys ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Xs = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Xs ξ).map fun X => X k, hXs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  obtain ⟨S, hS, rfl⟩ : ∃ S : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => S p.1 p.2) ∧
      Ys = fun ξ => OpsSumCert.ofRows (S ξ) :=
    ⟨fun ξ k => (Ys ξ).map fun X => X k, hYs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  bitseq_cert2 [usumAddLaw.gen, usumAddLaw.pack, usumList_suffix_zero, map_uadd_pair]

end

/-- Certificate of `usumSwapLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumswaplaw-gen-poly-time"
  (statement := /-- The generator of `usumSwapLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumSwapLaw.gen_polyTime (τ : TautFam) {b b' : α → ℕ} {A : α → ℕ → ℕ → BitSeq U}
    {r s n : α → ℕ} (hb : PolyTime b) (hb' : PolyTime b')
    (hA : PolyTime fun p : α × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) (hr : PolyTime r)
    (hs : PolyTime s) (hn : PolyTime n) (hpow_b : PolyTime fun ξ => 2 ^ b ξ)
    (hpow_bp : PolyTime fun ξ => 2 ^ b' ξ) :
    PolyTime (fun ξ => usumSwapLaw.gen τ (carryRecGen τ) U (b ξ) (b' ξ) (A ξ) (r ξ) (s ξ) (n ξ)) :=
      by
  unfold usumSwapLaw.gen usumSwapLaw.pack
  simp only [usumZeroLaw, usumCongrLaw, usumAddLaw, OpsSumCert.flatMap_eq_rows,
    OpsMulCert.zip_flatMap_rows_eq]
  fun_prop

/-- Certificate of `of_lt_or_le_each.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:of-lt-or-le-each-gen-poly-time"
  (statement := /-- The generator of `of\_lt\_or\_le\_each` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.of_lt_or_le_each.gen_polyTime {i j : α → ℕ}
    {π₁ π₂ : α → List (Derivation U)} (_hi : PolyTime i) (_hj : PolyTime j) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) :
    PolyTime (fun ξ => _root_.TC0SubExp.PTK.of_lt_or_le_each.gen U (i ξ) (j ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [_root_.TC0SubExp.PTK.of_lt_or_le_each.gen,
    _root_.TC0SubExp.PTK.of_lt_or_le_each.pack]

section

attribute [local fun_prop] scaleAddInvSeqs_polyTime

/-- Certificate of `scaleAddLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:scaleaddlaw-gen-poly-time"
  (statement := /-- The generator of `scaleAddLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem scaleAddLaw.gen_polyTime (τ : TautFam) {a : α → Formula U} {j : α → ℕ} {Y Z : α → BitSeq U}
    {n : α → ℕ} (ha : PolyTime a) (hj : PolyTime j) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2) (hn : PolyTime n) :
    PolyTime (fun ξ => scaleAddLaw.gen τ (carryRecGen τ) U (a ξ) (j ξ) (Y ξ) (Z ξ) (n ξ)) := by
  bitseq_cert2 [scaleAddLaw.gen, scaleAddLaw.pack, scaleAddInv]

end

/-- Certificate of `scaleComm_low.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:scalecomm-low-gen-poly-time"
  (statement := /-- The generator of `scaleComm\_low` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem scaleComm_low.gen_polyTime (τ : TautFam) {a c : α → Formula U} {Y : α → BitSeq U}
    {i j k : α → ℕ} (_ha : PolyTime a) (_hc : PolyTime c)
    (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hi : PolyTime i) (_hj : PolyTime j)
    (_hk : PolyTime k) :
    PolyTime (fun ξ => scaleComm_low.gen τ U (a ξ) (c ξ) (Y ξ) (i ξ) (j ξ) (k ξ)) := by
  bitseq_cert2 [scaleComm_low.gen, scaleComm_low.pack]

/-- Certificate of `scaleCommLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:scalecommlaw-gen-poly-time"
  (statement := /-- The generator of `scaleCommLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem scaleCommLaw.gen_polyTime (τ : TautFam) {a c' : α → Formula U} {j k : α → ℕ}
    {Y : α → BitSeq U} {n : α → ℕ} (_ha : PolyTime a) (_hc' : PolyTime c') (_hj : PolyTime j)
    (_hk : PolyTime k) (_hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (_hn : PolyTime n) :
    PolyTime (fun ξ => scaleCommLaw.gen τ U (a ξ) (c' ξ) (j ξ) (k ξ) (Y ξ) (n ξ)) := by
  bitseq_cert2 [scaleCommLaw.gen, scaleCommLaw.pack]

/-- Certificate of `usumScale_congr.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:usumscale-congr-gen-poly-time"
  (statement := /-- The generator of `usumScale\_congr` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumScale_congr.gen_polyTime (τ : TautFam) {a : α → Formula U} {j : α → ℕ}
    {U₀ U' : α → BitSeq U} {n : α → ℕ} {π₁ : α → List (Derivation U)} (_ha : PolyTime a)
    (_hj : PolyTime j) (_hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2)
    (_hU' : PolyTime fun p : α × ℕ => U' p.1 p.2) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => usumScale_congr.gen τ U (a ξ) (j ξ) (U₀ ξ) (U' ξ) (n ξ) (π₁ ξ)) := by
  bitseq_cert2 [usumScale_congr.gen, usumScale_congr.pack]

/-- Certificate of `usumScale_zero.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:usumscale-zero-gen-poly-time"
  (statement := /-- The generator of `usumScale\_zero` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumScale_zero.gen_polyTime (τ : TautFam) {a : α → Formula U} {j : α → ℕ}
    {U₀ : α → BitSeq U} {n : α → ℕ} {π₁ : α → List (Derivation U)} (_ha : PolyTime a)
    (_hj : PolyTime j) (_hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2) (_hn : PolyTime n)
    (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => usumScale_zero.gen τ U (a ξ) (j ξ) (U₀ ξ) (n ξ) (π₁ ξ)) := by
  bitseq_cert2 [usumScale_zero.gen, usumScale_zero.pack]

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime
  usumList_suffix_rows_polyTime usumList_pick_polyTime usumList_suffix_zip_fst_rows_polyTime
  usumList_suffix_zip_snd_rows_polyTime usumList_pick_zip_fst_polyTime
  usumList_pick_zip_snd_polyTime usumList_suffix_length_polyTime

/-- Certificate of `usumScaleLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumscalelaw-gen-poly-time"
  (statement := /-- The generator of `usumScaleLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumScaleLaw.gen_polyTime (τ : TautFam) {b : α → ℕ} {a : α → Formula U} {j : α → ℕ}
    {Ls : α → List (BitSeq U)} {n : α → ℕ} (hb : PolyTime b) (ha : PolyTime a) (hj : PolyTime j)
    (hLs : PolyTime fun p : α × ℕ => (Ls p.1).map fun X => X p.2) (hn : PolyTime n)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => usumScaleLaw.gen τ (carryRecGen τ) U (b ξ) (a ξ) (j ξ) (Ls ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Ls = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Ls ξ).map fun X => X k, hLs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  unfold usumScaleLaw.gen usumScaleLaw.pack
  bitseq_cert2 [usumList_suffix_zero]

end

/-- Certificate of `zeroSeqs_of_top_each.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:zeroseqs-of-top-each-gen-poly-time"
  (statement := /-- The generator of `zeroSeqs\_of\_top\_each` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem _root_.TC0SubExp.PTK.zeroSeqs_of_top_each.gen_polyTime {a n : α → ℕ} {X : α → BitSeq U}
    {π₁ : α → List (Derivation U)} {π₂ : α → Derivation U} (_ha : PolyTime a) (_hn : PolyTime n)
    (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂) :
    PolyTime
      (fun ξ => _root_.TC0SubExp.PTK.zeroSeqs_of_top_each.gen U (a ξ) (n ξ) (X ξ) (π₁ ξ) (π₂ ξ)) :=
      by
  bitseq_cert2 [_root_.TC0SubExp.PTK.zeroSeqs_of_top_each.gen,
    _root_.TC0SubExp.PTK.zeroSeqs_of_top_each.pack]

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime
  usumList_suffix_rows_polyTime usumList_pick_polyTime usumList_suffix_zip_fst_rows_polyTime
  usumList_suffix_zip_snd_rows_polyTime usumList_pick_zip_fst_polyTime
  usumList_pick_zip_snd_polyTime usumList_suffix_length_polyTime

/-- Certificate of `usumEqZeroLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:usumeqzerolaw-gen-poly-time"
  (statement := /-- The generator of `usumEqZeroLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem usumEqZeroLaw.gen_polyTime (τ : TautFam) {b : α → ℕ} {Xs : α → List (BitSeq U)}
    {W n : α → ℕ} (hb : PolyTime b) (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hW : PolyTime W) (hn : PolyTime n) (hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime (fun ξ => usumEqZeroLaw.gen τ (carryRecGen τ) U (b ξ) (Xs ξ) (W ξ) (n ξ)) := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : α → ℕ → List (Formula U), PolyTime (fun p : α × ℕ => R p.1 p.2) ∧
      Xs = fun ξ => OpsSumCert.ofRows (R ξ) :=
    ⟨fun ξ k => (Xs ξ).map fun X => X k, hXs, funext fun ξ => (OpsSumCert.ofRows_rows _).symm⟩
  bitseq_cert2 [usumEqZeroLaw.gen, usumEqZeroLaw.pack, OpsSumCert.flatMap_eq_rows]

end

end

end ArithImpl

end TC0SubExp
