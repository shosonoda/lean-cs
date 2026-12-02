import TC0SubExp.Uniform.Arith.SumLaws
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
# Certificates of the generators of `Arith/SumLaws.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/SumLaws.lean`, in its order, with the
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

/-! ### Helpers: families of interfaces over `Fin m`, lists given by their rows

A family `xs : Fin m → Interface U B` read under a bound index is extended to all indices (the
zero interface above `m`), and a `flatMap` over `List.finRange m` is read over
`List.range m`; a list operand is rewritten as `OpsSumCert.ofRows R` with `R` a free variable. -/

namespace SumLawsCert

/-- The first `n` values of a function on `Fin (n + 1)`. -/
private theorem ofFn_take_castSucc {β : Type} {n : ℕ} (f : Fin (n + 1) → β) :
    (List.ofFn f).take n = List.ofFn fun t : Fin n => f t.castSucc := by
  rw [List.ofFn_succ', List.concat_eq_append, List.take_append_of_le_length (by simp)]
  simp

/-- The last value of a function on `Fin (n + 1)`. -/
private theorem ofFn_getD_last {β : Type} {n : ℕ} (f : Fin (n + 1) → β) (d : β) :
    (List.ofFn f).getD n d = f (Fin.last n) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [Fin.last]

/-- A `flatMap` over the reversed `List.finRange m`, read over `List.range m`. -/
private theorem flatMap_finRange_reverse {γ : Type} {m : ℕ} (f : Fin m → List γ) :
    (List.finRange m).reverse.flatMap f =
      (List.range m).reverse.flatMap fun i => if h : i < m then f ⟨i, h⟩ else [] := by
  rw [← List.map_coe_finRange_eq_range, ← List.map_reverse, List.flatMap_map]
  exact List.flatMap_congr fun t _ => by simp

/-- The number of sequents of `BitSeq.zeroSeqs`. -/
private theorem length_zeroSeqs' {V : Type} (X : BitSeq V) (a b : ℕ) :
    (BitSeq.zeroSeqs X a b).length = b - a := by
  simp [BitSeq.zeroSeqs]

variable [PolyTimeFormulaModel] {U β : Type} [HasCode U] [HasCode β]

/-- Rows of a list given by its rows. -/
private theorem ofRows_rows_polyTime {R : β → ℕ → List (Formula U)} {i : β → ℕ}
    (hR : PolyTime fun p : β × ℕ => R p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => (OpsSumCert.ofRows (R x)).map fun X => X (i x) := by
  have h : PolyTime fun x =>
      (List.range (R x 0).length).map fun t => (R x (i x)).getD t Formula.bot := by
    have h0 : PolyTime fun x => R x 0 := hR.comp (g := fun x => (x, 0)) (by fun_prop)
    have hi' : PolyTime fun x => R x (i x) := hR.comp (g := fun x => (x, i x)) (by fun_prop)
    fun_prop
  exact h.congr fun x => by simp [OpsSumCert.ofRows, List.map_map, Function.comp_def]

/-- The length of a list given by its rows. -/
private theorem ofRows_length_polyTime {R : β → ℕ → List (Formula U)}
    (hR : PolyTime fun p : β × ℕ => R p.1 p.2) :
    PolyTime fun x => (OpsSumCert.ofRows (R x)).length := by
  have h0 : PolyTime fun x => R x 0 := hR.comp (g := fun x => (x, 0)) (by fun_prop)
  have h : PolyTime fun x => (R x 0).length := by fun_prop
  exact h.congr fun x => by simp [OpsSumCert.ofRows]

/-- A list operand with polynomial-time rows is the list of a free family of rows. -/
private theorem exists_rows {L : β → List (BitSeq U)}
    (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2) :
    ∃ R : β → ℕ → List (Formula U), PolyTime (fun p : β × ℕ => R p.1 p.2) ∧
      ∀ x, L x = OpsSumCert.ofRows (R x) :=
  ⟨fun x k => (L x).map fun X => X k, hL, fun _ => (OpsSumCert.ofRows_rows _).symm⟩

/-- A family of interfaces over `Fin m`, extended to all indices by the zero interface. -/
private theorem exists_ext_family {m B : β → ℕ} {xs : (ξ : β) → Fin (m ξ) → Interface U (B ξ)}
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) (hm : PolyTime m)
    (hB : PolyTime B) :
    ∃ I : (ξ : β) → ℕ → Interface U (B ξ), PolyTime (fun p : β × ℕ => (I p.1 p.2).sign) ∧
      PolyTime (fun p : β × ℕ => (I p.1 p.2).mags) ∧ ∀ ξ (t : Fin (m ξ)), xs ξ t = I ξ t := by
  refine ⟨fun ξ t => if h : t < m ξ then xs ξ ⟨t, h⟩ else ⟨Formula.bot, fun _ => Formula.bot⟩,
    ?_, ?_, fun ξ t => by simp⟩
  · have h0 := hxs_sign.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
    have h : PolyTime fun p : β × ℕ =>
        (List.ofFn fun i => (xs p.1 i).sign).getD p.2 Formula.bot :=
      PolyTime.getD h0 (by fun_prop) (by fun_prop)
    refine h.congr fun p => ?_
    by_cases hp : p.2 < m p.1
    · simp [hp, List.getD_eq_getElem?_getD]
    · simp [hp, List.getD_eq_getElem?_getD]
  · have h0 := hxs_mags.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
    have h1 : PolyTime fun p : β × ℕ =>
        (List.ofFn fun i => (xs p.1 i).mags).getD p.2 [] :=
      PolyTime.getD h0 (by fun_prop) (by fun_prop)
    have h : PolyTime fun p : β × ℕ => if p.2 < m p.1 then
        (List.ofFn fun i => (xs p.1 i).mags).getD p.2 []
        else (List.range (B p.1)).map fun _ => (Formula.bot : Formula U) := by
      fun_prop
    refine h.congr fun p => ?_
    by_cases hp : p.2 < m p.1
    · simp [hp, List.getD_eq_getElem?_getD]
    · simp [hp, Interface.mags, List.ofFn_const]

end SumLawsCert

open SumLawsCert

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-- Certificate of `sumI_pair_high.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:sumi-pair-high-gen-poly-time"
  (statement := /-- The generator of `sumI\_pair\_high` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem sumI_pair_high.gen_polyTime (τ : TautFam) {m B : α → ℕ}
    {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)} {n : α → ℕ} (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) (hn : PolyTime n) :
    PolyTime (fun ξ => sumI_pair_high.gen τ (carryRecGen τ) U (m ξ) (B ξ) (xs ξ) (n ξ)) := by
  obtain ⟨I, hIs, hIm, hI⟩ := exists_ext_family hxs_sign hxs_mags hm hB
  obtain ⟨Q, hQ⟩ : ∃ Q : α → ℕ → List (Derivation U), ∀ ξ i,
      partsHighLaw.gen τ U (B ξ) (I ξ i) (max (n ξ) (m ξ + B ξ) + 3) = Q ξ i :=
    ⟨_, fun _ _ => rfl⟩
  have _hQ' : PolyTime fun p : α × ℕ => Q p.1 p.2 :=
    (partsHighLaw.gen_polyTime τ (x := fun p : α × ℕ => I p.1 p.2)
      (n := fun p => max (n p.1) (m p.1 + B p.1) + 3) (by fun_prop) hIs hIm
      (by fun_prop)).congr fun p => by rw [hQ]
  have hS1 := hxs_sign.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hM1 := hxs_mags.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  obtain ⟨Hp, hHp⟩ : ∃ Hp : α → List (Derivation U), ∀ ξ, usumHighLaw.gen τ (carryRecGen τ) U
      (sumBlock (m ξ)) (posList (xs ξ)) (B ξ) (max (n ξ) (m ξ + B ξ) + 3) = Hp ξ :=
    ⟨_, fun _ => rfl⟩
  have _hHp' : PolyTime Hp :=
    (usumHighLaw.gen_polyTime τ (n := fun ξ => max (n ξ) (m ξ + B ξ) + 3) (sumBlock_polyTime hm)
      (posList_polyTime (xs := fun p : α × ℕ => xs p.1) (i := fun p => p.2) hS1 hM1
        (by fun_prop)) hB (by fun_prop) (pow2_sumBlock_polyTime hm)).congr
      fun ξ => by rw [hHp]
  obtain ⟨Hn, hHn⟩ : ∃ Hn : α → List (Derivation U), ∀ ξ, usumHighLaw.gen τ (carryRecGen τ) U
      (sumBlock (m ξ)) (negList (xs ξ)) (B ξ) (max (n ξ) (m ξ + B ξ) + 3) = Hn ξ :=
    ⟨_, fun _ => rfl⟩
  have _hHn' : PolyTime Hn :=
    (usumHighLaw.gen_polyTime τ (n := fun ξ => max (n ξ) (m ξ + B ξ) + 3) (sumBlock_polyTime hm)
      (negList_polyTime (xs := fun p : α × ℕ => xs p.1) (i := fun p => p.2) hS1 hM1
        (by fun_prop)) hB (by fun_prop) (pow2_sumBlock_polyTime hm)).congr
      fun ξ => by rw [hHn]
  simp only [sumI_pair_high.gen, sumI_pair_high.pack, flatMap_finRange_reverse, hI,
    dite_eq_ite, length_zeroSeqs', hQ, hHp, hHn]
  clear hQ hI hHp hHn
  fun_prop

/-- Certificate of `sumRepLaw.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:sumreplaw-gen-poly-time"
  (statement := /-- The generator of `sumRepLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem sumRepLaw.gen_polyTime (τ : TautFam) {m B : α → ℕ}
    {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)} {n : α → ℕ} (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) (hn : PolyTime n) :
    PolyTime (fun ξ => sumRepLaw.gen τ (carryRecGen τ) U (m ξ) (B ξ) (xs ξ) (n ξ)) := by
  obtain ⟨hP', hN'⟩ := sumI_parts_polyTime hm hxs_sign hxs_mags
  obtain ⟨P, hP⟩ : ∃ P : α → BitSeq U, ∀ ξ, usumB (sumBlock (m ξ)) (posList (xs ξ)) = P ξ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : α → BitSeq U, ∀ ξ, usumB (sumBlock (m ξ)) (negList (xs ξ)) = N ξ :=
    ⟨_, fun _ => rfl⟩
  simp only [hP, hN] at hP' hN'
  simp only [sumRepLaw.gen, sumRepLaw.pack, hP, hN]
  clear hP hN
  fun_prop

/-- Certificate of `sumI_can.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:sumi-can-gen-poly-time"
  (statement := /-- The generator of `sumI\_can` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem sumI_can.gen_polyTime (τ : TautFam) {m B : α → ℕ}
    {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)} (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) :
    PolyTime (fun ξ => sumI_can.gen τ (carryRecGen τ) U (m ξ) (B ξ) (xs ξ)) := by
  obtain ⟨hP', hN'⟩ := sumI_parts_polyTime hm hxs_sign hxs_mags
  obtain ⟨P, hP⟩ : ∃ P : α → BitSeq U, ∀ ξ, usumB (sumBlock (m ξ)) (posList (xs ξ)) = P ξ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : α → BitSeq U, ∀ ξ, usumB (sumBlock (m ξ)) (negList (xs ξ)) = N ξ :=
    ⟨_, fun _ => rfl⟩
  simp only [hP, hN] at hP' hN'
  simp only [sumI_can.gen, sumI_can.pack, hP, hN]
  clear hP hN
  fun_prop

-- NONE: sumCanLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

/-- Certificate of `sumI_pad.gen`: polynomial time in the model of the context, as a function of its
data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:sumi-pad-gen-poly-time"
  (statement := /-- The generator of `sumI\_pad` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem sumI_pad.gen_polyTime (τ : TautFam) {m B B' : α → ℕ}
    {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)} {h : ∀ ξ : α, (B ξ) ≤ (B' ξ)} (hm : PolyTime m)
    (hB : PolyTime B) (hB' : PolyTime B')
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) :
    PolyTime (fun ξ => sumI_pad.gen τ (carryRecGen τ) U (m ξ) (B ξ) (B' ξ) (xs ξ) (h ξ)) := by
  obtain ⟨hP', hN'⟩ := sumI_parts_polyTime hm hxs_sign hxs_mags
  obtain ⟨S, hS⟩ : ∃ S : α → ℕ → List (Derivation U),
      ∀ ξ k, sumI_pair_high.gen τ (carryRecGen τ) U (m ξ) (B ξ) (xs ξ) k = S ξ k :=
    ⟨_, fun _ _ => rfl⟩
  have hS' : PolyTime fun p : α × ℕ => S p.1 p.2 :=
    (sumI_pair_high.gen_polyTime τ (xs := fun p : α × ℕ => xs p.1) (n := fun p => p.2)
      (by fun_prop) (by fun_prop)
      (hxs_sign.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
      (hxs_mags.comp (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop)).congr
      fun p => by rw [hS]
  obtain ⟨P, hP⟩ : ∃ P : α → BitSeq U, ∀ ξ, usumB (sumBlock (m ξ)) (posList (xs ξ)) = P ξ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : α → BitSeq U, ∀ ξ, usumB (sumBlock (m ξ)) (negList (xs ξ)) = N ξ :=
    ⟨_, fun _ => rfl⟩
  simp only [hP, hN] at hP' hN'
  simp only [sumI_pad.gen, sumI_pad.pack, hP, hN, hS]
  clear hP hN hS
  fun_prop

-- NONE: sumPaddingLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

section

attribute [local fun_prop] ofRows_rows_polyTime ofRows_length_polyTime

/-- Certificate of `sumI_succ.gen`: polynomial time in the model of the context, as a function of
its data (one hypothesis per argument, no hypothesis about another generator, the carry generator at
`carryRecGen τ`). -/
@[fun_prop, blueprint "uni:sumi-succ-gen-poly-time"
  (statement := /-- The generator of `sumI\_succ` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem sumI_succ.gen_polyTime (τ : TautFam) {m B : α → ℕ}
    {xs : (ξ : α) → Fin ((m ξ) + 1) → Interface U (B ξ)} (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun i => (xs ξ i).mags) :
    PolyTime (fun ξ => sumI_succ.gen τ (carryRecGen τ) U (m ξ) (B ξ) (xs ξ)) := by
  have hcs : PolyTime fun ξ => List.ofFn fun t : Fin (m ξ) => (xs ξ t.castSucc).sign :=
    (PolyTime.take hm hxs_sign).congr fun ξ => ofFn_take_castSucc _
  have hcm : PolyTime fun ξ => List.ofFn fun t : Fin (m ξ) => (xs ξ t.castSucc).mags :=
    (PolyTime.take hm hxs_mags).congr fun ξ => ofFn_take_castSucc _
  have hls : PolyTime fun ξ => (xs ξ (Fin.last (m ξ))).sign :=
    (PolyTime.getD hxs_sign hm (PolyTime.const bot)).congr fun ξ => ofFn_getD_last _ _
  have hlm : PolyTime fun ξ => (xs ξ (Fin.last (m ξ))).mags :=
    (PolyTime.getD hxs_mags hm (PolyTime.const [])).congr fun ξ => ofFn_getD_last _ _
  have hS1 := hxs_sign.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hM1 := hxs_mags.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hcS1 := hcs.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hcM1 := hcm.comp (g := fun p : α × ℕ => p.1) (by fun_prop)
  obtain ⟨SR, hSR⟩ : ∃ SR : α → List (Derivation U), ∀ ξ, sumRepLaw.gen τ (carryRecGen τ) U (m ξ)
      (B ξ) (fun t => xs ξ t.castSucc) (m ξ + B ξ + 2) = SR ξ := ⟨_, fun _ => rfl⟩
  have _hSR' : PolyTime SR :=
    (sumRepLaw.gen_polyTime τ (xs := fun ξ t => xs ξ t.castSucc) (n := fun ξ => m ξ + B ξ + 2)
      hm hB hcs hcm (by fun_prop)).congr fun ξ => by rw [hSR]
  obtain ⟨SH, hSH⟩ : ∃ SH : α → List (Derivation U), ∀ ξ, sumI_pair_high.gen τ (carryRecGen τ) U
      (m ξ + 1) (B ξ) (xs ξ) (m ξ + B ξ + 2) = SH ξ := ⟨_, fun _ => rfl⟩
  have _hSH' : PolyTime SH :=
    (sumI_pair_high.gen_polyTime τ (m := fun ξ => m ξ + 1) (xs := xs)
      (n := fun ξ => m ξ + B ξ + 2) (by fun_prop) hB hxs_sign hxs_mags (by fun_prop)).congr
      fun ξ => by rw [hSH]
  obtain ⟨y, hy⟩ : ∃ y : (ξ : α) → Interface U (B ξ + Nat.clog 2 (m ξ + 1)),
      ∀ ξ, sumI (fun t => xs ξ t.castSucc) = y ξ := ⟨_, fun _ => rfl⟩
  have _hys : PolyTime fun ξ => (y ξ).sign :=
    (sumI_sign_polyTime (xs := fun ξ t => xs ξ t.castSucc) hm hB hcs hcm).congr
      fun ξ => by rw [hy]
  have _hym : PolyTime fun ξ => (y ξ).mags :=
    (sumI_mags_polyTime (xs := fun ξ t => xs ξ t.castSucc) hm hB hcs hcm).congr
      fun ξ => by rw [hy]
  obtain ⟨R1, _hR1, e1⟩ := exists_rows (L := fun ξ => posList (xs ξ))
    (posList_polyTime (xs := fun p : α × ℕ => xs p.1) (i := fun p => p.2) hS1 hM1 (by fun_prop))
  obtain ⟨R2, _hR2, e2⟩ := exists_rows (L := fun ξ => negList (xs ξ))
    (negList_polyTime (xs := fun p : α × ℕ => xs p.1) (i := fun p => p.2) hS1 hM1 (by fun_prop))
  obtain ⟨R3, _hR3, e3⟩ := exists_rows (L := fun ξ => posList fun t => xs ξ t.castSucc)
    (posList_polyTime (xs := fun (p : α × ℕ) t => xs p.1 t.castSucc) (i := fun p => p.2) hcS1 hcM1
      (by fun_prop))
  obtain ⟨R4, _hR4, e4⟩ := exists_rows (L := fun ξ => negList fun t => xs ξ t.castSucc)
    (negList_polyTime (xs := fun (p : α × ℕ) t => xs p.1 t.castSucc) (i := fun p => p.2) hcS1 hcM1
      (by fun_prop))
  obtain ⟨z, hz⟩ : ∃ z : (ξ : α) → Interface U (B ξ), ∀ ξ, xs ξ (Fin.last (m ξ)) = z ξ :=
    ⟨_, fun _ => rfl⟩
  simp only [hz] at hls hlm
  simp only [sumI_succ.gen, sumI_succ.pack, hSR, hSH, hy, e1, e2, e3, e4, hz]
  clear hSR hSH hy e1 e2 e3 e4 hz hxs_sign hxs_mags hcs hcm hS1 hM1 hcS1 hcM1
  fun_prop

end

-- NONE: sumSuccLaw.gen: the type of the result depends on the datum (a law over `Fin b`)

end

end ArithImpl

end TC0SubExp
