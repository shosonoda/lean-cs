import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.ArithImpl.MulLawDefs

/-!
# Certificates of the operations of the multiplication family (stage U3, part O, group `u3oc`)

`fun_prop` lemmas, in the compositional form, for the term-building
definitions of `TC0SubExp/ArithImpl/MulDefs.lean` and `MulLawDefs.lean`.

* A list of bit sequences `Xs : α → List (BitSeq U)` is given by its **rows**
  `(ξ, i) ↦ (Xs ξ).map fun X => X i` (the bits at the position `i` of all its members); the
  lemmas for `BitSeq.revList`, `ppList`, `List.zipWith uadd` and `List.map (scaleSeq a j)`
  have conclusions of this form.
* A family `A : ℕ → … → BitSeq U` is uncurried over `α × ℕ × …`.
* An interface operand `x : (ξ : α) → Interface U (B ξ)` is given by its sign and its list of
  magnitude bits.
* The block length `sumBlock B = max 1 (Nat.clog 2 B)` of `umul` needs no hypothesis: the
  logarithm and the power `2 ^ sumBlock B ≤ 2 B + 2` are derived from the bit test
  (`PolyTimeNatPrims`, through the capped power) in `Arith/OpsSumCert.lean`
  (`sumBlock_polyTime`, `pow2_sumBlock_polyTime`). The unsigned product `umulB b` with an
  arbitrary block length `b` takes the hypothesis `PolyTime fun ξ => 2 ^ b ξ` (its formulas
  have `2 ^ b - 1` copies of a bit), as `usumB` does.
* A law is certified through its two lists of sequents `.hyps` and `.concl`.
* `fun_prop` does not reindex a hypothesis on the rows of a list operand (`(Xs q.1.1).map …`
  from `(Xs p.1).map …`; a tagged reindexing lemma loops on its own hypothesis), so the lemmas
  with list operands under an index are proved by explicit terms (`OpsMulCert.rows_comp`,
  `OpsMulCert.usumB_bits`, …); `bitseq_cert` does it when the rows occur in the goal.
* Not certified: `mulTemplate B` (its variable type `ArithVar 2 B` depends on the datum) and
  the constant `mulD₀`.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

namespace OpsMulCert

section Helpers

variable [PolyTimeLawModel] {α β U : Type} [HasCode α] [HasCode β] [HasCode U]

/-- Reindexing of the rows of a list of bit sequences (not a `fun_prop` lemma: tagged, it
would apply to its own hypothesis and loop). -/
theorem rows_comp {Xs : α → List (BitSeq U)} {g : β → α} {i : β → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hg : PolyTime g)
    (hi : PolyTime i) : PolyTime fun y => (Xs (g y)).map fun X => X (i y) :=
  PolyTime.comp (f := fun p : α × ℕ => (Xs p.1).map fun X => X p.2) hXs (PolyTime.prodMk hg hi)

end Helpers

/-- The rows of the entrywise sums of two lists, through the rows of the two lists. -/
theorem zipWith_uadd_rows_eq {V : Type} (Xs Ys : List (BitSeq V)) (i : ℕ) :
    (List.zipWith uadd Xs Ys).map (fun X => X i) =
      (List.range (min (Xs.map fun X => X 0).length (Ys.map fun X => X 0).length)).map fun t =>
        uadd (fun k => (Xs.map fun X => X k).getD t Formula.bot)
          (fun k => (Ys.map fun X => X k).getD t Formula.bot) i := by
  refine List.ext_getElem (by simp) fun t h₁ h₂ => ?_
  simp only [List.length_map, List.length_zipWith] at h₁
  have hX : (fun k => (Xs.map fun X => X k).getD t Formula.bot) = Xs[t] := by
    funext k; simp [List.getD_eq_getElem?_getD, (lt_min_iff.1 h₁).1]
  have hY : (fun k => (Ys.map fun X => X k).getD t Formula.bot) = Ys[t] := by
    funext k; simp [List.getD_eq_getElem?_getD, (lt_min_iff.1 h₁).2]
  simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, hX, hY]

/-- The rows of a scaled list, through the rows of the list. -/
theorem map_scaleSeq_rows_eq {V : Type} (a : Formula V) (j : ℕ) (Ls : List (BitSeq V))
    (i : ℕ) : ((Ls.map (scaleSeq a j)).map fun X => X i) =
      bif Nat.ble j i then (Ls.map fun X => X (i - j)).map fun f => Formula.and [a, f]
      else (Ls.map fun X => X 0).map fun _ => Formula.bot := by
  by_cases h : j ≤ i <;> simp [scaleSeq, h, Nat.ble_eq, Function.comp_def]

/-- A flat map over the pairs of two lists of bit sequences, through the rows of the lists. -/
theorem zip_flatMap_rows_eq {V γ : Type} (Xs Ys : List (BitSeq V))
    (F : BitSeq V × BitSeq V → List γ) :
    (Xs.zip Ys).flatMap F =
      (List.range (min (Xs.map fun X => X 0).length (Ys.map fun X => X 0).length)).flatMap
        fun t => F ((fun k => (Xs.map fun X => X k).getD t Formula.bot),
          (fun k => (Ys.map fun X => X k).getD t Formula.bot)) := by
  have e : Xs.zip Ys = (List.range (min (Xs.map fun X => X 0).length
      (Ys.map fun X => X 0).length)).map fun t =>
        ((fun k => (Xs.map fun X => X k).getD t Formula.bot),
          (fun k => (Ys.map fun X => X k).getD t Formula.bot)) := by
    refine List.ext_getElem (by simp) fun t h₁ h₂ => ?_
    simp only [List.length_zip] at h₁
    have hX : (fun k => (Xs.map fun X => X k).getD t Formula.bot) = Xs[t] := by
      funext k; simp [List.getD_eq_getElem?_getD, (lt_min_iff.1 h₁).1]
    have hY : (fun k => (Ys.map fun X => X k).getD t Formula.bot) = Ys[t] := by
      funext k; simp [List.getD_eq_getElem?_getD, (lt_min_iff.1 h₁).2]
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, hX, hY]
  rw [e, List.flatMap_map]

end OpsMulCert

open OpsMulCert

section

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-! ### Operations of `MulDefs.lean` -/

/-- The rows of `BitSeq.revList n F`. -/
@[fun_prop] theorem revList_rows_polyTime {n : α → ℕ} {F : α → ℕ → BitSeq U} {i : α → ℕ}
    (hn : PolyTime n) (hF : PolyTime fun p : α × ℕ × ℕ => F p.1 p.2.1 p.2.2) (hi : PolyTime i) :
    PolyTime fun ξ => (BitSeq.revList (n ξ) (F ξ)).map fun X => X (i ξ) := by
  simp only [BitSeq.revList, List.map_reverse, List.map_map, Function.comp_def]
  fun_prop

/-- The rows of the list `ppList B X Y` of the partial products. -/
@[fun_prop] theorem ppList_rows_polyTime {B : α → ℕ} {X Y : α → BitSeq U} {i : α → ℕ}
    (hB : PolyTime B) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) :
    PolyTime fun ξ => (ppList (B ξ) (X ξ) (Y ξ)).map fun Z => Z (i ξ) := by
  simp only [ppList, BitSeq.revList, List.map_reverse, List.map_map, Function.comp_def]
  fun_prop

/-- The rows of the entrywise sums `List.zipWith uadd Xs Ys`. -/
@[fun_prop] theorem zipWith_uadd_rows_polyTime {Xs Ys : α → List (BitSeq U)} {i : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun ξ => (List.zipWith uadd (Xs ξ) (Ys ξ)).map fun X => X (i ξ) := by
  have h0 := rows_comp hXs (PolyTime.id') (PolyTime.const 0)
  have h0' := rows_comp hYs (PolyTime.id') (PolyTime.const 0)
  have hX : PolyTime fun p : (α × ℕ) × ℕ => ((Xs p.1.1).map fun X => X p.2).getD p.1.2 bot :=
    PolyTime.getD (rows_comp hXs (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  have hY : PolyTime fun p : (α × ℕ) × ℕ => ((Ys p.1.1).map fun X => X p.2).getD p.1.2 bot :=
    PolyTime.getD (rows_comp hYs (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  have h : PolyTime fun ξ => (List.range (min ((Xs ξ).map fun X => X 0).length
      ((Ys ξ).map fun X => X 0).length)).map fun t =>
        uadd (fun k => ((Xs ξ).map fun X => X k).getD t Formula.bot)
          (fun k => ((Ys ξ).map fun X => X k).getD t Formula.bot) (i ξ) :=
    PolyTime.map (uadd_polyTime hX hY (by fun_prop)) (by fun_prop)
  exact h.congr fun ξ => (zipWith_uadd_rows_eq _ _ _).symm

/-- The rows of the scaled list `Ls.map (scaleSeq a j)`. -/
@[fun_prop] theorem map_scaleSeq_rows_polyTime {a : α → Formula U} {j : α → ℕ}
    {Ls : α → List (BitSeq U)} {i : α → ℕ} (ha : PolyTime a) (hj : PolyTime j)
    (hLs : PolyTime fun p : α × ℕ => (Ls p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun ξ => ((Ls ξ).map (scaleSeq (a ξ) (j ξ))).map fun X => X (i ξ) := by
  have h1 := rows_comp hLs (PolyTime.id') (by fun_prop : PolyTime fun ξ => i ξ - j ξ)
  have h0 := rows_comp hLs (PolyTime.id') (PolyTime.const 0)
  have h : PolyTime fun ξ => bif Nat.ble (j ξ) (i ξ) then
      ((Ls ξ).map fun X => X (i ξ - j ξ)).map (fun f => Formula.and [a ξ, f])
      else ((Ls ξ).map fun X => X 0).map fun _ => Formula.bot :=
    PolyTime.cond (by fun_prop) (PolyTime.map (by fun_prop) h1) (PolyTime.map (by fun_prop) h0)
  exact h.congr fun ξ => (map_scaleSeq_rows_eq _ _ _ _).symm

/-- The unsigned product `umulB b B X Y`, with the hypothesis on the power `2 ^ b`. -/
@[fun_prop] theorem umulB_polyTime [PolyTimeNatPrims] {b B : α → ℕ} {X Y : α → BitSeq U} {i : α → ℕ}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hi : PolyTime i) : PolyTime fun ξ => umulB (b ξ) (B ξ) (X ξ) (Y ξ) (i ξ) := by
  unfold umulB
  exact usumB_polyTime hb h2b (by fun_prop) hi

/-- The unsigned product `umul B X Y` (block length `sumBlock B`, derived). -/
@[fun_prop] theorem umul_polyTime [PolyTimeNatPrims] {B : α → ℕ} {X Y : α → BitSeq U}
    {i : α → ℕ} (hB : PolyTime B) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hi : PolyTime i) :
    PolyTime fun ξ => umul (B ξ) (X ξ) (Y ξ) (i ξ) := by
  unfold umul
  exact umulB_polyTime (sumBlock_polyTime hB) (pow2_sumBlock_polyTime hB) hB hX hY hi

/-! ### Bit sequences at the index of a pair (for explicit proofs) -/

namespace OpsMulCert

/-- Reindexing of a bit sequence that depends on the input. -/
theorem bits_reindex {F : α → BitSeq U} (h : PolyTime fun p : α × ℕ => F p.1 p.2) :
    PolyTime fun q : (α × ℕ) × ℕ => F q.1.1 q.2 :=
  h.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)

/-- The unsigned iterated sum of a list given by its rows, at the index of a pair. -/
theorem usumB_bits [PolyTimeNatPrims] {b : α → ℕ} {Xs : α → List (BitSeq U)}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) :
    PolyTime fun p : α × ℕ => usumB (b p.1) (Xs p.1) p.2 :=
  usumB_polyTime (hb.comp (PolyTime.fst PolyTime.id'))
    (PolyTime.comp (f := fun ξ => 2 ^ b ξ) h2b (PolyTime.fst PolyTime.id'))
    (rows_comp hXs (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop) (by fun_prop))
    (PolyTime.snd PolyTime.id')

/-- The unsigned product, at the index of a pair. -/
theorem umulB_bits [PolyTimeNatPrims] {b B : α → ℕ} {X Y : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime fun p : α × ℕ => umulB (b p.1) (B p.1) (X p.1) (Y p.1) p.2 :=
  umulB_polyTime (hb.comp (PolyTime.fst PolyTime.id'))
    (PolyTime.comp (f := fun ξ => 2 ^ b ξ) h2b (PolyTime.fst PolyTime.id'))
    (hB.comp (PolyTime.fst PolyTime.id')) (bits_reindex hX) (bits_reindex hY)
    (PolyTime.snd PolyTime.id')

/-- The unsigned product with the block length of the library, at the index of a pair. -/
theorem umul_bits [PolyTimeNatPrims] {B : α → ℕ} {X Y : α → BitSeq U} (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) :
    PolyTime fun p : α × ℕ => umul (B p.1) (X p.1) (Y p.1) p.2 :=
  umul_polyTime (hB.comp (PolyTime.fst PolyTime.id')) (bits_reindex hX) (bits_reindex hY)
    (PolyTime.snd PolyTime.id')

/-- The flat map of the zero judgements over a list given by its rows. -/
theorem flatMap_zeroSeqs_polyTime {Xs : α → List (BitSeq U)} {a c : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (ha : PolyTime a)
    (hc : PolyTime c) :
    PolyTime fun ξ => (Xs ξ).flatMap fun X => BitSeq.zeroSeqs X (a ξ) (c ξ) := by
  simp only [OpsSumCert.flatMap_eq_rows]
  bitseq_cert

end OpsMulCert

/-! ### Laws of `MulLawDefs.lean` (unsigned) -/

/-- The hypotheses of `usumCongrLaw`. -/
theorem usumCongrLaw_hyps_polyTime {b n : α → ℕ} {Xs Ys : α → List (BitSeq U)}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (usumCongrLaw (b ξ) (Xs ξ) (Ys ξ) (n ξ)).hyps := by
  simp only [usumCongrLaw, OpsMulCert.zip_flatMap_rows_eq]
  bitseq_cert

/-- The conclusion of `usumCongrLaw`. -/
theorem usumCongrLaw_concl_polyTime [PolyTimeNatPrims]
    {b n : α → ℕ} {Xs Ys : α → List (BitSeq U)}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (usumCongrLaw (b ξ) (Xs ξ) (Ys ξ) (n ξ)).concl := by
  simp only [usumCongrLaw]
  exact eqSeqs_polyTime (usumB_bits hb h2b hXs) (usumB_bits hb h2b hYs) hn

/-- The hypotheses of `usumZeroLaw`. -/
theorem usumZeroLaw_hyps_polyTime {b n : α → ℕ} {Xs : α → List (BitSeq U)}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (usumZeroLaw (b ξ) (Xs ξ) (n ξ)).hyps := by
  simp only [usumZeroLaw]
  exact flatMap_zeroSeqs_polyTime hXs (PolyTime.const 0) hn

/-- The conclusion of `usumZeroLaw`. -/
theorem usumZeroLaw_concl_polyTime [PolyTimeNatPrims]
    {b n : α → ℕ} {Xs : α → List (BitSeq U)}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (usumZeroLaw (b ξ) (Xs ξ) (n ξ)).concl := by
  simp only [usumZeroLaw]
  exact zeroSeqs_polyTime (usumB_bits hb h2b hXs) (PolyTime.const 0) hn

/-- The hypotheses of `usumAddLaw`. -/
theorem usumAddLaw_hyps_polyTime {b n : α → ℕ} {Xs Ys : α → List (BitSeq U)} :
    PolyTime fun ξ => (usumAddLaw (b ξ) (Xs ξ) (Ys ξ) (n ξ)).hyps := by
  simp only [usumAddLaw]
  fun_prop

/-- The conclusion of `usumAddLaw`. -/
theorem usumAddLaw_concl_polyTime [PolyTimeNatPrims]
    {b n : α → ℕ} {Xs Ys : α → List (BitSeq U)}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (usumAddLaw (b ξ) (Xs ξ) (Ys ξ) (n ξ)).concl := by
  simp only [usumAddLaw]
  have hS : PolyTime fun p : α × ℕ =>
      (List.zipWith uadd (Xs p.1) (Ys p.1)).map fun X => X p.2 :=
    zipWith_uadd_rows_polyTime (Xs := fun p : α × ℕ => Xs p.1) (Ys := fun p : α × ℕ => Ys p.1)
      (rows_comp hXs (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop) (by fun_prop))
      (rows_comp hYs (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop) (by fun_prop))
      (PolyTime.snd PolyTime.id')
  exact eqSeqs_polyTime
    (usumB_bits (Xs := fun ξ => List.zipWith uadd (Xs ξ) (Ys ξ)) hb h2b hS)
    (uadd_polyTime (X := fun p : α × ℕ => usumB (b p.1) (Xs p.1))
      (Y := fun p : α × ℕ => usumB (b p.1) (Ys p.1))
      (bits_reindex (F := fun ξ => usumB (b ξ) (Xs ξ)) (usumB_bits hb h2b hXs))
      (bits_reindex (F := fun ξ => usumB (b ξ) (Ys ξ)) (usumB_bits hb h2b hYs))
      (PolyTime.snd PolyTime.id')) hn

/-- The hypotheses of `usumSwapLaw`. -/
theorem usumSwapLaw_hyps_polyTime {b b' r c n : α → ℕ} {A : α → ℕ → ℕ → BitSeq U} :
    PolyTime fun ξ => (usumSwapLaw (b ξ) (b' ξ) (A ξ) (r ξ) (c ξ) (n ξ)).hyps := by
  simp only [usumSwapLaw]
  fun_prop

/-- The conclusion of `usumSwapLaw`. -/
theorem usumSwapLaw_concl_polyTime [PolyTimeNatPrims]
    {b b' r c n : α → ℕ} {A : α → ℕ → ℕ → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hb' : PolyTime b')
    (h2b' : PolyTime fun ξ => 2 ^ b' ξ)
    (hA : PolyTime fun p : α × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) (hr : PolyTime r)
    (hc : PolyTime c) (hn : PolyTime n) :
    PolyTime fun ξ => (usumSwapLaw (b ξ) (b' ξ) (A ξ) (r ξ) (c ξ) (n ξ)).concl := by
  simp only [usumSwapLaw]
  have hF : PolyTime fun q : α × ℕ × ℕ =>
      usumB (b' q.1) (BitSeq.revList (c q.1) fun k => A q.1 q.2.1 k) q.2.2 :=
    usumB_polyTime (by fun_prop)
      (PolyTime.comp (f := fun ξ => 2 ^ b' ξ) h2b' (by fun_prop)) (by fun_prop) (by fun_prop)
  have hG : PolyTime fun q : α × ℕ × ℕ =>
      usumB (b q.1) (BitSeq.revList (r q.1) fun j => A q.1 j q.2.1) q.2.2 :=
    usumB_polyTime (by fun_prop)
      (PolyTime.comp (f := fun ξ => 2 ^ b ξ) h2b (by fun_prop)) (by fun_prop) (by fun_prop)
  have hL : PolyTime fun p : α × ℕ => (BitSeq.revList (r p.1) fun j =>
      usumB (b' p.1) (BitSeq.revList (c p.1) fun k => A p.1 j k)).map fun X => X p.2 :=
    revList_rows_polyTime (F := fun (p : α × ℕ) j =>
      usumB (b' p.1) (BitSeq.revList (c p.1) fun k => A p.1 j k)) (by fun_prop)
      (hF.comp (g := fun q : (α × ℕ) × ℕ × ℕ => (q.1.1, q.2.1, q.2.2)) (by fun_prop))
      (by fun_prop)
  have hR : PolyTime fun p : α × ℕ => (BitSeq.revList (c p.1) fun k =>
      usumB (b p.1) (BitSeq.revList (r p.1) fun j => A p.1 j k)).map fun X => X p.2 :=
    revList_rows_polyTime (F := fun (p : α × ℕ) k =>
      usumB (b p.1) (BitSeq.revList (r p.1) fun j => A p.1 j k)) (by fun_prop)
      (hG.comp (g := fun q : (α × ℕ) × ℕ × ℕ => (q.1.1, q.2.1, q.2.2)) (by fun_prop))
      (by fun_prop)
  exact eqSeqs_polyTime (usumB_bits (Xs := fun ξ => BitSeq.revList (r ξ) fun j =>
      usumB (b' ξ) (BitSeq.revList (c ξ) fun k => A ξ j k)) hb h2b hL)
    (usumB_bits (Xs := fun ξ => BitSeq.revList (c ξ) fun k =>
      usumB (b ξ) (BitSeq.revList (r ξ) fun j => A ξ j k)) hb' h2b' hR) hn

/-- The hypotheses of `scaleAddLaw`. -/
theorem scaleAddLaw_hyps_polyTime {a : α → Formula U} {j n : α → ℕ}
    {Y Z : α → BitSeq U} :
    PolyTime fun ξ => (scaleAddLaw (a ξ) (j ξ) (Y ξ) (Z ξ) (n ξ)).hyps := by
  simp only [scaleAddLaw]
  fun_prop

/-- The conclusion of `scaleAddLaw`. -/
theorem scaleAddLaw_concl_polyTime {a : α → Formula U} {j n : α → ℕ}
    {Y Z : α → BitSeq U} (ha : PolyTime a) (hj : PolyTime j)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun ξ => (scaleAddLaw (a ξ) (j ξ) (Y ξ) (Z ξ) (n ξ)).concl := by
  simp only [scaleAddLaw]
  fun_prop

/-- The hypotheses of `scaleCommLaw`. -/
theorem scaleCommLaw_hyps_polyTime {a c : α → Formula U} {j k n : α → ℕ}
    {Y : α → BitSeq U} :
    PolyTime fun ξ => (scaleCommLaw (a ξ) (c ξ) (j ξ) (k ξ) (Y ξ) (n ξ)).hyps := by
  simp only [scaleCommLaw]
  fun_prop

/-- The conclusion of `scaleCommLaw`. -/
theorem scaleCommLaw_concl_polyTime {a c : α → Formula U} {j k n : α → ℕ}
    {Y : α → BitSeq U} (ha : PolyTime a) (hc : PolyTime c) (hj : PolyTime j) (hk : PolyTime k)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (scaleCommLaw (a ξ) (c ξ) (j ξ) (k ξ) (Y ξ) (n ξ)).concl := by
  simp only [scaleCommLaw]
  fun_prop

/-- The hypotheses of `usumScaleLaw`. -/
theorem usumScaleLaw_hyps_polyTime {b j n : α → ℕ} {a : α → Formula U}
    {Ls : α → List (BitSeq U)} :
    PolyTime fun ξ => (usumScaleLaw (b ξ) (a ξ) (j ξ) (Ls ξ) (n ξ)).hyps := by
  simp only [usumScaleLaw]
  fun_prop

/-- The conclusion of `usumScaleLaw`. -/
theorem usumScaleLaw_concl_polyTime [PolyTimeNatPrims]
    {b j n : α → ℕ} {a : α → Formula U}
    {Ls : α → List (BitSeq U)} (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (ha : PolyTime a)
    (hj : PolyTime j) (hLs : PolyTime fun p : α × ℕ => (Ls p.1).map fun X => X p.2)
    (hn : PolyTime n) :
    PolyTime fun ξ => (usumScaleLaw (b ξ) (a ξ) (j ξ) (Ls ξ) (n ξ)).concl := by
  simp only [usumScaleLaw]
  have hS : PolyTime fun p : α × ℕ => ((Ls p.1).map (scaleSeq (a p.1) (j p.1))).map
      fun X => X p.2 :=
    map_scaleSeq_rows_polyTime (Ls := fun p : α × ℕ => Ls p.1) (by fun_prop) (by fun_prop)
      (rows_comp hLs (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop) (by fun_prop))
      (PolyTime.snd PolyTime.id')
  exact eqSeqs_polyTime
    (scaleSeq_polyTime (a := fun p : α × ℕ => a p.1) (j := fun p : α × ℕ => j p.1)
      (Y := fun p : α × ℕ => usumB (b p.1) (Ls p.1)) (by fun_prop) (by fun_prop)
      (bits_reindex (F := fun ξ => usumB (b ξ) (Ls ξ)) (usumB_bits hb h2b hLs))
      (PolyTime.snd PolyTime.id'))
    (usumB_bits (Xs := fun ξ => (Ls ξ).map (scaleSeq (a ξ) (j ξ))) hb h2b hS) hn

/-- The hypotheses of `usumEqZeroLaw`. -/
theorem usumEqZeroLaw_hyps_polyTime [PolyTimeNatPrims]
    {b W n : α → ℕ} {Xs : α → List (BitSeq U)}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hW : PolyTime W)
    (hn : PolyTime n) :
    PolyTime fun ξ => (usumEqZeroLaw (b ξ) (Xs ξ) (W ξ) (n ξ)).hyps := by
  simp only [usumEqZeroLaw]
  exact PolyTime.append (zeroSeqs_polyTime (usumB_bits hb h2b hXs) (PolyTime.const 0) hn)
    (flatMap_zeroSeqs_polyTime hXs hW hn)

/-- The conclusion of `usumEqZeroLaw`. -/
theorem usumEqZeroLaw_concl_polyTime {b W n : α → ℕ} {Xs : α → List (BitSeq U)}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (usumEqZeroLaw (b ξ) (Xs ξ) (W ξ) (n ξ)).concl := by
  simp only [usumEqZeroLaw]
  exact flatMap_zeroSeqs_polyTime hXs (PolyTime.const 0) hn

/-- The hypotheses of `umulCongrLaw`. -/
theorem umulCongrLaw_hyps_polyTime {b B n : α → ℕ} {X X' Y Y' : α → BitSeq U}
    (hB : PolyTime B) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (umulCongrLaw (b ξ) (B ξ) (X ξ) (X' ξ) (Y ξ) (Y' ξ) (n ξ)).hyps := by
  simp only [umulCongrLaw]
  fun_prop

/-- The conclusion of `umulCongrLaw`. -/
theorem umulCongrLaw_concl_polyTime [PolyTimeNatPrims]
    {b B n : α → ℕ} {X X' Y Y' : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hX' : PolyTime fun p : α × ℕ => X' p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hY' : PolyTime fun p : α × ℕ => Y' p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun ξ => (umulCongrLaw (b ξ) (B ξ) (X ξ) (X' ξ) (Y ξ) (Y' ξ) (n ξ)).concl := by
  simp only [umulCongrLaw]
  fun_prop

/-- The hypotheses of `umulZeroLeftLaw`. -/
theorem umulZeroLeftLaw_hyps_polyTime {b B n : α → ℕ} {X Y : α → BitSeq U}
    (hB : PolyTime B) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun ξ => (umulZeroLeftLaw (b ξ) (B ξ) (X ξ) (Y ξ) (n ξ)).hyps := by
  simp only [umulZeroLeftLaw]
  fun_prop

/-- The conclusion of `umulZeroLeftLaw`. -/
theorem umulZeroLeftLaw_concl_polyTime [PolyTimeNatPrims]
    {b B n : α → ℕ} {X Y : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun ξ => (umulZeroLeftLaw (b ξ) (B ξ) (X ξ) (Y ξ) (n ξ)).concl := by
  simp only [umulZeroLeftLaw]
  fun_prop

/-- The hypotheses of `umulZeroRightLaw`. -/
theorem umulZeroRightLaw_hyps_polyTime {b B n : α → ℕ} {X Y : α → BitSeq U}
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (umulZeroRightLaw (b ξ) (B ξ) (X ξ) (Y ξ) (n ξ)).hyps := by
  simp only [umulZeroRightLaw]
  fun_prop

/-- The conclusion of `umulZeroRightLaw`. -/
theorem umulZeroRightLaw_concl_polyTime [PolyTimeNatPrims]
    {b B n : α → ℕ} {X Y : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun ξ => (umulZeroRightLaw (b ξ) (B ξ) (X ξ) (Y ξ) (n ξ)).concl := by
  simp only [umulZeroRightLaw]
  fun_prop

/-- The hypotheses of `umulAddLaw`. -/
theorem umulAddLaw_hyps_polyTime {b B n : α → ℕ} {X Y Z : α → BitSeq U} :
    PolyTime fun ξ => (umulAddLaw (b ξ) (B ξ) (X ξ) (Y ξ) (Z ξ) (n ξ)).hyps := by
  simp only [umulAddLaw]
  fun_prop

/-- The conclusion of `umulAddLaw`. -/
theorem umulAddLaw_concl_polyTime [PolyTimeNatPrims]
    {b B n : α → ℕ} {X Y Z : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (umulAddLaw (b ξ) (B ξ) (X ξ) (Y ξ) (Z ξ) (n ξ)).concl := by
  simp only [umulAddLaw]
  fun_prop

/-- The hypotheses of `umulHighLaw`. -/
theorem umulHighLaw_hyps_polyTime {b B B' n : α → ℕ} {X Y : α → BitSeq U}
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hB' : PolyTime B') (hn : PolyTime n) :
    PolyTime fun ξ => (umulHighLaw (b ξ) (B ξ) (X ξ) (Y ξ) (B' ξ) (n ξ)).hyps := by
  simp only [umulHighLaw]
  fun_prop

/-- The conclusion of `umulHighLaw`. -/
theorem umulHighLaw_concl_polyTime [PolyTimeNatPrims]
    {b B B' n : α → ℕ} {X Y : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hB' : PolyTime B') (hn : PolyTime n) :
    PolyTime fun ξ => (umulHighLaw (b ξ) (B ξ) (X ξ) (Y ξ) (B' ξ) (n ξ)).concl := by
  simp only [umulHighLaw]
  fun_prop

/-- The hypotheses of `umulOneLaw`. -/
theorem umulOneLaw_hyps_polyTime {b B n : α → ℕ} {X : α → BitSeq U} :
    PolyTime fun ξ => (umulOneLaw (b ξ) (B ξ) (X ξ) (n ξ)).hyps := by
  simp only [umulOneLaw]
  fun_prop

/-- The conclusion of `umulOneLaw`. -/
theorem umulOneLaw_concl_polyTime [PolyTimeNatPrims] {b B n : α → ℕ} {X : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (umulOneLaw (b ξ) (B ξ) (X ξ) (n ξ)).concl := by
  simp only [umulOneLaw]
  have h1 : PolyTime fun p : α × ℕ => (BitSeq.ofNat 1 : BitSeq U) p.2 := by fun_prop
  have h2 : PolyTime fun p : α × ℕ => BitSeq.take (B p.1) (X p.1) p.2 := by fun_prop
  exact eqSeqs_polyTime (umulB_bits (Y := fun _ => BitSeq.ofNat 1) hb h2b hB hX h1) h2 hn

/-- The hypotheses of `umulWidthLaw`. -/
theorem umulWidthLaw_hyps_polyTime {b b' B B' n : α → ℕ} {X Y : α → BitSeq U}
    (hB : PolyTime B) (hB' : PolyTime B') (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun ξ => (umulWidthLaw (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Y ξ) (n ξ)).hyps := by
  simp only [umulWidthLaw]
  fun_prop

/-- The conclusion of `umulWidthLaw`. -/
theorem umulWidthLaw_concl_polyTime [PolyTimeNatPrims]
    {b b' B B' n : α → ℕ} {X Y : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hb' : PolyTime b')
    (h2b' : PolyTime fun ξ => 2 ^ b' ξ) (hB : PolyTime B) (hB' : PolyTime B')
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun ξ => (umulWidthLaw (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Y ξ) (n ξ)).concl := by
  simp only [umulWidthLaw]
  exact eqSeqs_polyTime (umulB_bits hb' h2b' hB' hX hY) (umulB_bits hb h2b hB hX hY) hn

/-- The hypotheses of `umulLeftCommLaw`. -/
theorem umulLeftCommLaw_hyps_polyTime {b b' B B' n : α → ℕ} {X Z Y : α → BitSeq U} :
    PolyTime fun ξ => (umulLeftCommLaw (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Z ξ) (Y ξ) (n ξ)).hyps := by
  simp only [umulLeftCommLaw]
  fun_prop

/-- The conclusion of `umulLeftCommLaw`. -/
theorem umulLeftCommLaw_concl_polyTime [PolyTimeNatPrims]
    {b b' B B' n : α → ℕ} {X Z Y : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hb' : PolyTime b')
    (h2b' : PolyTime fun ξ => 2 ^ b' ξ) (hB : PolyTime B) (hB' : PolyTime B')
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (umulLeftCommLaw (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Z ξ)
      (Y ξ) (n ξ)).concl := by
  simp only [umulLeftCommLaw]
  exact eqSeqs_polyTime
    (umulB_bits (Y := fun ξ => umulB (b' ξ) (B' ξ) (Z ξ) (Y ξ)) hb h2b hB hX
      (umulB_bits hb' h2b' hB' hZ hY))
    (umulB_bits (Y := fun ξ => umulB (b ξ) (B ξ) (X ξ) (Y ξ)) hb' h2b' hB' hZ
      (umulB_bits hb h2b hB hX hY)) hn

/-- The hypotheses of `umulCommLaw`. -/
theorem umulCommLaw_hyps_polyTime {b b' B B' n : α → ℕ} {X Y : α → BitSeq U}
    (hB : PolyTime B) (hB' : PolyTime B') (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (umulCommLaw (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Y ξ) (n ξ)).hyps := by
  simp only [umulCommLaw]
  fun_prop

/-- The conclusion of `umulCommLaw`. -/
theorem umulCommLaw_concl_polyTime [PolyTimeNatPrims]
    {b b' B B' n : α → ℕ} {X Y : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hb' : PolyTime b')
    (h2b' : PolyTime fun ξ => 2 ^ b' ξ) (hB : PolyTime B) (hB' : PolyTime B')
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun ξ => (umulCommLaw (b ξ) (b' ξ) (B ξ) (B' ξ) (X ξ) (Y ξ) (n ξ)).concl := by
  simp only [umulCommLaw]
  exact eqSeqs_polyTime (umulB_bits hb h2b hB hX hY) (umulB_bits hb' h2b' hB' hY hX) hn

/-- The hypotheses of `umulAssocLaw`. -/
theorem umulAssocLaw_hyps_polyTime {b₁ b₂ b₃ B₁ B₂ n : α → ℕ} {X Y Z : α → BitSeq U}
    (hB₂ : PolyTime B₂) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hn : PolyTime n) :
    PolyTime fun ξ => (umulAssocLaw (b₁ ξ) (b₂ ξ) (b₃ ξ) (B₁ ξ) (B₂ ξ) (X ξ) (Y ξ)
      (Z ξ) (n ξ)).hyps := by
  simp only [umulAssocLaw]
  fun_prop

/-- The conclusion of `umulAssocLaw`. -/
theorem umulAssocLaw_concl_polyTime [PolyTimeNatPrims]
    {b₁ b₂ b₃ B₁ B₂ n : α → ℕ} {X Y Z : α → BitSeq U}
    (hb₁ : PolyTime b₁) (h2b₁ : PolyTime fun ξ => 2 ^ b₁ ξ) (hb₂ : PolyTime b₂)
    (h2b₂ : PolyTime fun ξ => 2 ^ b₂ ξ) (hb₃ : PolyTime b₃) (h2b₃ : PolyTime fun ξ => 2 ^ b₃ ξ)
    (hB₁ : PolyTime B₁) (hB₂ : PolyTime B₂) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun ξ => (umulAssocLaw (b₁ ξ) (b₂ ξ) (b₃ ξ) (B₁ ξ) (B₂ ξ) (X ξ) (Y ξ)
      (Z ξ) (n ξ)).concl := by
  simp only [umulAssocLaw]
  exact eqSeqs_polyTime
    (umulB_bits (B := fun ξ => B₁ ξ + B₂ ξ) (X := fun ξ => umulB (b₁ ξ) (B₁ ξ) (X ξ) (Y ξ))
      hb₃ h2b₃ (by fun_prop) (umulB_bits hb₁ h2b₁ hB₁ hX hY) hZ)
    (umulB_bits (Y := fun ξ => umulB (b₂ ξ) (B₂ ξ) (Y ξ) (Z ξ)) hb₁ h2b₁ hB₁ hX
      (umulB_bits hb₂ h2b₂ hB₂ hY hZ)) hn

/-- The hypotheses of `umulEqZeroLaw`. -/
theorem umulEqZeroLaw_hyps_polyTime [PolyTimeNatPrims]
    {b B B' n : α → ℕ} {X Y : α → BitSeq U}
    (hb : PolyTime b) (h2b : PolyTime fun ξ => 2 ^ b ξ) (hB : PolyTime B)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hB' : PolyTime B') (hn : PolyTime n) :
    PolyTime fun ξ => (umulEqZeroLaw (b ξ) (B ξ) (X ξ) (Y ξ) (B' ξ) (n ξ)).hyps := by
  simp only [umulEqZeroLaw]
  fun_prop

/-- The conclusion of `umulEqZeroLaw`. -/
theorem umulEqZeroLaw_concl_polyTime {b B B' n : α → ℕ} {X Y : α → BitSeq U}
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hB' : PolyTime B') :
    PolyTime fun ξ => (umulEqZeroLaw (b ξ) (B ξ) (X ξ) (Y ξ) (B' ξ) (n ξ)).concl := by
  simp only [umulEqZeroLaw]
  fun_prop

section Signed₀

variable {B : α → ℕ} {x y : (ξ : α) → Interface U (B ξ)}

/-- The magnitude bits of the signed product `mulI x y`. -/
@[fun_prop] theorem mulI_mags_polyTime [PolyTimeNatPrims] (hB : PolyTime B)
    (hx : PolyTime fun ξ => (x ξ).mags) (hy : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (mulI (x ξ) (y ξ)).mags := by
  have hmx : PolyTime fun q : α × ℕ => magSeq (x q.1) q.2 :=
    magSeq_polyTime (x := fun q : α × ℕ => x q.1) (hx.comp (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id')
  have hmy : PolyTime fun q : α × ℕ => magSeq (y q.1) q.2 :=
    magSeq_polyTime (x := fun q : α × ℕ => y q.1) (hy.comp (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id')
  have h : PolyTime fun ξ => (List.range (2 * B ξ)).map fun i =>
      umul (B ξ) (magSeq (x ξ)) (magSeq (y ξ)) i :=
    PolyTime.map (umul_polyTime (hB.comp (PolyTime.fst PolyTime.id'))
      (hmx.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
      (hmy.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
      (PolyTime.snd PolyTime.id'))
      (by fun_prop)
  exact h.congr fun ξ => (Interface.mags_eq_map_of _ _ fun _ _ => rfl).symm

/-- The sign bit of the signed product `mulI x y`. -/
@[fun_prop] theorem mulI_sign_polyTime [PolyTimeNatPrims] (hB : PolyTime B)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hx : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hy : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (mulI (x ξ) (y ξ)).sign := by
  have h : PolyTime fun ξ => Formula.and [bxor (x ξ).sign (y ξ).sign,
      Formula.or (mulI (x ξ) (y ξ)).mags] :=
    PolyTime.formulaAnd (PolyTime.cons (bxor_polyTime hxs hys)
      (PolyTime.cons (PolyTime.formulaOr (mulI_mags_polyTime hB hx hy)) (PolyTime.const [])))
  exact h.congr fun ξ => rfl

/-- The magnitude sequence of the signed product `mulI x y`. -/
@[fun_prop] theorem mulI_magSeq_polyTime [PolyTimeNatPrims] {i : α → ℕ} (hB : PolyTime B)
    (hx : PolyTime fun ξ => (x ξ).mags) (hy : PolyTime fun ξ => (y ξ).mags) (hi : PolyTime i) :
    PolyTime fun ξ => magSeq (mulI (x ξ) (y ξ)) (i ξ) :=
  magSeq_polyTime (x := fun ξ => mulI (x ξ) (y ξ)) (mulI_mags_polyTime hB hx hy) hi

end Signed₀

/-! ### The signed layer of `MulLawDefs.lean` -/

section Signed

variable {B : α → ℕ} {x y : (ξ : α) → Interface U (B ξ)} {n : α → ℕ}

/-- The hypotheses of `mulPartsLaw`. -/
theorem mulPartsLaw_hyps_polyTime (hxs : PolyTime fun ξ => (x ξ).sign) :
    PolyTime fun ξ => (mulPartsLaw (x ξ) (y ξ) (n ξ)).hyps := by
  simp only [mulPartsLaw, Interface.nnSeq]
  fun_prop

/-- The conclusion of `mulPartsLaw`. -/
theorem mulPartsLaw_concl_polyTime [PolyTimeNatPrims] (hB : PolyTime B)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hx : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hy : PolyTime fun ξ => (y ξ).mags) (hn : PolyTime n) :
    PolyTime fun ξ => (mulPartsLaw (x ξ) (y ξ) (n ξ)).concl := by
  simp only [mulPartsLaw]
  have hmS : PolyTime fun p : α × ℕ => (mulI (x p.1) (y p.1)).sign :=
    (mulI_sign_polyTime hB hxs hx hys hy).comp (PolyTime.fst PolyTime.id')
  have hmM : PolyTime fun p : α × ℕ => (mulI (x p.1) (y p.1)).mags :=
    (mulI_mags_polyTime hB hx hy).comp (PolyTime.fst PolyTime.id')
  have hxM : PolyTime fun p : α × ℕ => magSeq (x p.1) p.2 :=
    magSeq_polyTime (x := fun p : α × ℕ => x p.1) (hx.comp (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id')
  have hyS : PolyTime fun p : α × ℕ => (y p.1).sign := hys.comp (PolyTime.fst PolyTime.id')
  have hyM : PolyTime fun p : α × ℕ => (y p.1).mags := hy.comp (PolyTime.fst PolyTime.id')
  exact PolyTime.append
    (eqSeqs_polyTime
      (posPart_polyTime (x := fun p : α × ℕ => mulI (x p.1) (y p.1)) hmS hmM
        (PolyTime.snd PolyTime.id'))
      (umul_bits (X := fun ξ => magSeq (x ξ)) (Y := fun ξ => posPart (y ξ)) hB hxM
        (posPart_polyTime (x := fun p : α × ℕ => y p.1) hyS hyM (PolyTime.snd PolyTime.id'))) hn)
    (eqSeqs_polyTime
      (negPart_polyTime (x := fun p : α × ℕ => mulI (x p.1) (y p.1)) hmS hmM
        (PolyTime.snd PolyTime.id'))
      (umul_bits (X := fun ξ => magSeq (x ξ)) (Y := fun ξ => negPart (y ξ)) hB hxM
        (negPart_polyTime (x := fun p : α × ℕ => y p.1) hyS hyM (PolyTime.snd PolyTime.id'))) hn)

/-- The hypotheses of `mulPartsNegLaw`. -/
theorem mulPartsNegLaw_hyps_polyTime (hxs : PolyTime fun ξ => (x ξ).sign) :
    PolyTime fun ξ => (mulPartsNegLaw (x ξ) (y ξ) (n ξ)).hyps := by
  simp only [mulPartsNegLaw]
  fun_prop

/-- The conclusion of `mulPartsNegLaw`. -/
theorem mulPartsNegLaw_concl_polyTime [PolyTimeNatPrims] (hB : PolyTime B)
    (hxs : PolyTime fun ξ => (x ξ).sign) (hx : PolyTime fun ξ => (x ξ).mags)
    (hys : PolyTime fun ξ => (y ξ).sign) (hy : PolyTime fun ξ => (y ξ).mags) (hn : PolyTime n) :
    PolyTime fun ξ => (mulPartsNegLaw (x ξ) (y ξ) (n ξ)).concl := by
  simp only [mulPartsNegLaw]
  have hmS : PolyTime fun p : α × ℕ => (mulI (x p.1) (y p.1)).sign :=
    (mulI_sign_polyTime hB hxs hx hys hy).comp (PolyTime.fst PolyTime.id')
  have hmM : PolyTime fun p : α × ℕ => (mulI (x p.1) (y p.1)).mags :=
    (mulI_mags_polyTime hB hx hy).comp (PolyTime.fst PolyTime.id')
  have hxM : PolyTime fun p : α × ℕ => magSeq (x p.1) p.2 :=
    magSeq_polyTime (x := fun p : α × ℕ => x p.1) (hx.comp (PolyTime.fst PolyTime.id'))
      (PolyTime.snd PolyTime.id')
  have hyS : PolyTime fun p : α × ℕ => (y p.1).sign := hys.comp (PolyTime.fst PolyTime.id')
  have hyM : PolyTime fun p : α × ℕ => (y p.1).mags := hy.comp (PolyTime.fst PolyTime.id')
  exact PolyTime.append
    (eqSeqs_polyTime
      (posPart_polyTime (x := fun p : α × ℕ => mulI (x p.1) (y p.1)) hmS hmM
        (PolyTime.snd PolyTime.id'))
      (umul_bits (X := fun ξ => magSeq (x ξ)) (Y := fun ξ => negPart (y ξ)) hB hxM
        (negPart_polyTime (x := fun p : α × ℕ => y p.1) hyS hyM (PolyTime.snd PolyTime.id'))) hn)
    (eqSeqs_polyTime
      (negPart_polyTime (x := fun p : α × ℕ => mulI (x p.1) (y p.1)) hmS hmM
        (PolyTime.snd PolyTime.id'))
      (umul_bits (X := fun ξ => magSeq (x ξ)) (Y := fun ξ => posPart (y ξ)) hB hxM
        (posPart_polyTime (x := fun p : α × ℕ => y p.1) hyS hyM (PolyTime.snd PolyTime.id'))) hn)

end Signed

end

end ArithImpl

end TC0SubExp
