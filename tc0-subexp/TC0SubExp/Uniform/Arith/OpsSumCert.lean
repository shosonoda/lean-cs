import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Tactic.BitSeqLemmas

/-!
# Certificates of the operations of the iterated sum (stage U3, part O, group `u3ob`)

`fun_prop` lemmas, in the compositional form, for the term-building
definitions of `TC0SubExp/ArithImpl/SumDefs.lean` and `SumLawDefs.lean`.

* Bit sequences at an index: `winCat`, `usumB`, `usum`, `blockMask`, `BitSeq.compl`, the
  constant `BitSeq.ofNat (2 ^ B - 1)`.
* Lists of bit sequences are given by their rows (`fun p => (Xs p.1).map fun X => X p.2`, the
  form of part CS): the rows of `[]`, `::`, `++`, `reverse`, `map`, `drop`, `take`, of
  `posList` and `negList` (the interfaces given by the lists of their signs and magnitudes);
  the bits of `headD` and `getD` with the default `0`.
* Numbers: `Nat.clog 2`, `sumBlock` and the power `2 ^ sumBlock m` (derived from the bit test
  through the capped power).
* Interfaces: the sign and the magnitudes of `sumI`.
* Laws: the hypotheses and the conclusion of every law of `SumLawDefs.lean`.
* For `bitseq_cert`: `OpsSumCert.usumB_eq_rows` rewrites `usumB b Xs` to `usumBR b` of the rows
  of `Xs` (certificate `usumBR_polyTime`), so that `cert_params` finds the rows in the goal.

The weighted block of block length `b` has `2 ^ b - 1` entries, so `wlist`, `winCat` of the
weighted lists and `usumB b` take the hypothesis `PolyTime fun x => 2 ^ b x` (as `wblock` does
in `Arith/SumLawsCountCert.lean`); at the block length `sumBlock m` of the library it is
discharged by `pow2_sumBlock_polyTime` (`2 ^ sumBlock m ≤ 2 m + 2`). The empty sum
`usumB b []` needs no such hypothesis (`usumB_nil_polyTime`).
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

section

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-! ### Numbers -/

namespace OpsSumCert

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- `Nat.clog 2 n` counts the exponents `k < n` with `2 ^ k < n`, written with the capped
power. -/
theorem clog_eq_countP (n : ℕ) :
    Nat.clog 2 n = (List.range n).countP fun k => decide (min n (2 ^ k) < n) := by
  have hle : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  rw [List.countP_congr (q := fun k => decide (k < Nat.clog 2 n)) fun k _ => by
      simp only [decide_eq_true_eq, Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)]
      omega,
    PTK.SumLawsCountCert.countP_range_lt, min_eq_right hle]

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- A flat map over a list of bit sequences, through the rows of the list. -/
theorem flatMap_eq_rows {V γ : Type} (Xs : List (BitSeq V)) (F : BitSeq V → List γ) :
    Xs.flatMap F = (List.range (Xs.map fun X => X 0).length).flatMap fun t =>
      F fun k => (Xs.map fun X => X k).getD t Formula.bot := by
  have e : ∀ t, (fun k => (Xs.map fun X => X k).getD t Formula.bot) =
      Xs.getD t fun _ => Formula.bot := fun t => by
    funext k
    exact List.getD_map Xs (fun _ => Formula.bot) (fun X : BitSeq V => X k)
  simp only [e, List.length_map]
  clear e
  induction Xs with
  | nil => simp
  | cons X Xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, ih]
    simp

end OpsSumCert

/-- The ceiling logarithm `Nat.clog 2` of a unary number (derived from the bit test). -/
@[fun_prop] theorem clog_two_polyTime [PolyTimeNatPrims] {n : α → ℕ} (hn : PolyTime n) :
    PolyTime fun x => Nat.clog 2 (n x) := by
  have h : PolyTime fun x => (List.range (n x)).countP fun k =>
      decide (min (n x) (2 ^ k) < n x) := by
    fun_prop
  exact h.congr fun x => (OpsSumCert.clog_eq_countP _).symm

/-- The block length `sumBlock m` of `m` numbers. -/
@[fun_prop] theorem sumBlock_polyTime [PolyTimeNatPrims] {m : α → ℕ} (hm : PolyTime m) :
    PolyTime fun x => sumBlock (m x) := by
  unfold sumBlock
  fun_prop

/-- The power `2 ^ sumBlock m` (at most `2 m + 2`), the hypothesis of the certificates of the
iterated sum at the block length of the library. -/
@[fun_prop] theorem pow2_sumBlock_polyTime [PolyTimeNatPrims] {m : α → ℕ} (hm : PolyTime m) :
    PolyTime fun x => 2 ^ sumBlock (m x) := by
  have h : PolyTime fun x => min (2 * m x + 3) (2 ^ sumBlock (m x)) := by
    fun_prop
  exact h.congr fun x => min_eq_right (by have := two_pow_sumBlock_le (m x); omega)

/-! ### Bit sequences and lists -/

/-- The concatenation of the window tallies `winCat b par Λ` at a position. -/
@[fun_prop] theorem winCat_polyTime [PolyTimeNatPrims] {b par i : α → ℕ}
    {Λ : α → ℕ → List (Formula U)} (hb : PolyTime b) (hpar : PolyTime par)
    (hΛ : PolyTime fun p : α × ℕ => Λ p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => winCat (b x) (par x) (Λ x) (i x) := by
  bitseq_cert [winCat]

/-- The window tallies of the weighted lists of a list of bit sequences (the operands of
`usumB`), at a position: relative to the power `2 ^ b`. -/
@[fun_prop] theorem winCat_wlist_polyTime [PolyTimeNatPrims] {b par i : α → ℕ}
    {Xs : α → List (BitSeq U)} (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x)
    (hpar : PolyTime par) (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hi : PolyTime i) :
    PolyTime fun x => winCat (b x) (par x) (fun q => wlist (Xs x) (q * b x) (b x)) (i x) := by
  have hΛ : PolyTime fun p : α × ℕ => wlist (Xs p.1) (p.2 * b p.1) (b p.1) :=
    wlist_polyTime (Xs := fun p : α × ℕ => Xs p.1)
      (hXs.comp (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) (by fun_prop)) (by fun_prop)
      (by fun_prop) (PTK.SumLawsCountCert.pow2_comp_fst (g := fun y : α × ℕ => y) hB
        PolyTime.id')
  exact winCat_polyTime (Λ := fun x q => wlist (Xs x) (q * b x) (b x)) hb hpar hΛ hi

/-- The unsigned iterated sum with block length `b` at a position: relative to the power
`2 ^ b` (the weighted lists have `m (2 ^ b - 1)` entries). -/
@[fun_prop] theorem usumB_polyTime [PolyTimeNatPrims] {b i : α → ℕ}
    {Xs : α → List (BitSeq U)} (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun x => usumB (b x) (Xs x) (i x) := by
  have hb' : PolyTime fun p : α × ℕ => b p.1 := by fun_prop
  have hB' := PTK.SumLawsCountCert.pow2_comp_fst (g := fun y : α × ℕ => y) hB PolyTime.id'
  have hXs' := hXs.comp (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) (by fun_prop)
  exact uadd_polyTime (winCat_wlist_polyTime hb' hB' (PolyTime.const 0) hXs' (by fun_prop))
    (winCat_wlist_polyTime hb' hB' (PolyTime.const 1) hXs' (by fun_prop)) hi

/-- The empty iterated sum at a position (no hypothesis on the block length). -/
@[fun_prop] theorem usumB_nil_polyTime [PolyTimeNatPrims] {b i : α → ℕ} (hb : PolyTime b)
    (hi : PolyTime i) : PolyTime fun x => usumB (b x) ([] : List (BitSeq U)) (i x) := by
  simp only [usumB, wlist, List.flatMap_nil]
  fun_prop

/-- The unsigned iterated sum with the block length of the library, at a position. -/
@[fun_prop] theorem usum_polyTime [PolyTimeNatPrims] {i : α → ℕ} {Xs : α → List (BitSeq U)}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun x => usum (Xs x) (i x) := by
  have hl : PolyTime fun x => (Xs x).length :=
    (PolyTime.length (PolyTime.comp (g := fun x => (x, 0)) hXs (by fun_prop))).congr fun x =>
      List.length_map _
  exact usumB_polyTime (sumBlock_polyTime hl) (pow2_sumBlock_polyTime hl) hXs hi

/-- The mask of the blocks of one parity at a position. -/
@[fun_prop] theorem blockMask_polyTime {b par i : α → ℕ} {X : α → BitSeq U}
    (hb : PolyTime b) (hpar : PolyTime par) (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hi : PolyTime i) : PolyTime fun x => blockMask (b x) (par x) (X x) (i x) := by
  bitseq_cert [blockMask]

/-- The complement on `B` bits at a position. -/
@[fun_prop] theorem compl_polyTime {B i : α → ℕ} {X : α → BitSeq U}
    (hB : PolyTime B) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => BitSeq.compl (B x) (X x) (i x) := by
  bitseq_cert [BitSeq.compl]

/-! ### Rows of lists of bit sequences -/

/-- The rows of a list without its first elements. -/
@[fun_prop] theorem rows_drop {Xs : α → List (BitSeq U)} {k i : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hk : PolyTime k)
    (hi : PolyTime i) : PolyTime fun x => ((Xs x).drop (k x)).map fun Y => Y (i x) := by
  have h : PolyTime fun x => ((Xs x).map fun Y => Y (i x)).drop (k x) :=
    PolyTime.drop (hXs.comp (g := fun x => (x, i x)) (by fun_prop)) hk
  exact h.congr fun x => (List.map_drop ..).symm

/-- The rows of the first elements of a list. -/
@[fun_prop] theorem rows_take {Xs : α → List (BitSeq U)} {k i : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hk : PolyTime k)
    (hi : PolyTime i) : PolyTime fun x => ((Xs x).take (k x)).map fun Y => Y (i x) := by
  have h : PolyTime fun x => ((Xs x).map fun Y => Y (i x)).take (k x) :=
    PolyTime.take hk (hXs.comp (g := fun x => (x, i x)) (by fun_prop))
  exact h.congr fun x => (List.map_take ..).symm

/-- The bits of the first element of a list (`0` if there is none). -/
@[fun_prop] theorem headD_zero_polyTime {Xs : α → List (BitSeq U)} {i : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun x => (Xs x).headD BitSeq.zero (i x) := by
  have h : PolyTime fun x => ((Xs x).map fun Y => Y (i x)).headD Formula.bot :=
    PolyTime.headD (hXs.comp (g := fun x => (x, i x)) (by fun_prop)) (PolyTime.const _)
  exact h.congr fun x => by cases Xs x <;> rfl

/-- The bits of an element of a list (`0` if there is none). -/
@[fun_prop] theorem getD_zero_polyTime {Xs : α → List (BitSeq U)} {t i : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (ht : PolyTime t)
    (hi : PolyTime i) : PolyTime fun x => (Xs x).getD (t x) BitSeq.zero (i x) := by
  have h : PolyTime fun x => ((Xs x).map fun Y => Y (i x)).getD (t x) Formula.bot :=
    PolyTime.getD (hXs.comp (g := fun x => (x, i x)) (by fun_prop)) ht (PolyTime.const _)
  exact h.congr fun x => List.getD_map (Xs x) BitSeq.zero (fun Y : BitSeq U => Y (i x))

namespace OpsSumCert

/-- A hypothesis on the bits of a bit sequence, reindexed. -/
theorem bits_comp {β : Type} [HasCode β] {X : α → BitSeq U} {g : β → α}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hg : PolyTime g) :
    PolyTime fun p : β × ℕ => X (g p.1) p.2 :=
  hX.comp (g := fun p : β × ℕ => (g p.1, p.2)) (by fun_prop)

/-- A hypothesis on the rows of a list of bit sequences, reindexed. -/
theorem rows_comp {β : Type} [HasCode β] {Xs : α → List (BitSeq U)} {g : β → α}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hg : PolyTime g) :
    PolyTime fun p : β × ℕ => (Xs (g p.1)).map fun X => X p.2 :=
  hXs.comp (g := fun p : β × ℕ => (g p.1, p.2)) (by fun_prop)

end OpsSumCert

/-- The bits of the constant `2 ^ B - 1` (true below `B`). -/
@[fun_prop] theorem ofNat_two_pow_sub_one_polyTime {B i : α → ℕ} (hB : PolyTime B)
    (hi : PolyTime i) :
    PolyTime fun x => (BitSeq.ofNat (2 ^ B x - 1) : BitSeq U) (i x) := by
  have h : PolyTime fun x => if i x < B x then (Formula.top : Formula U) else Formula.bot := by
    fun_prop
  exact h.congr fun x => by simp [BitSeq.ofNat]

/-- The rows of the empty list. -/
@[fun_prop] theorem rows_nil {i : α → ℕ} :
    PolyTime fun x => ([] : List (BitSeq U)).map fun X => X (i x) := by
  simp only [List.map_nil]
  fun_prop

/-- The rows of `X :: Xs`. -/
@[fun_prop] theorem rows_cons {X : α → BitSeq U} {Xs : α → List (BitSeq U)} {i : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun x => (X x :: Xs x).map fun Y => Y (i x) := by
  bitseq_cert [List.map_cons]

/-- The rows of a concatenation. -/
@[fun_prop] theorem rows_append {Xs Ys : α → List (BitSeq U)} {i : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hYs : PolyTime fun p : α × ℕ => (Ys p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun x => (Xs x ++ Ys x).map fun Y => Y (i x) := by
  bitseq_cert [List.map_append]

/-- The rows of a reversed list. -/
@[fun_prop] theorem rows_reverse {Xs : α → List (BitSeq U)} {i : α → ℕ}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun x => (Xs x).reverse.map fun Y => Y (i x) := by
  bitseq_cert [List.map_reverse]

/-- The rows of a list of bit sequences built by a map over a list with a code. -/
@[fun_prop] theorem rows_map {β : Type} [HasCode β] {l : α → List β} {g : α → β → BitSeq U}
    {i : α → ℕ} (hl : PolyTime l) (hg : PolyTime fun q : (α × β) × ℕ => g q.1.1 q.1.2 q.2)
    (hi : PolyTime i) : PolyTime fun x => ((l x).map (g x)).map fun Y => Y (i x) := by
  have h : PolyTime fun x => (l x).map fun e => g x e (i x) :=
    PolyTime.map (hg.comp (g := fun q : α × β => ((q.1, q.2), i q.1)) (by fun_prop)) hl
  exact h.congr fun x => by simp [List.map_map, Function.comp_def]

namespace OpsSumCert

/-- The length of a list of bit sequences, from its rows. -/
theorem length_of_rows {Xs : α → List (BitSeq U)}
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) :
    PolyTime fun x => (Xs x).length :=
  (PolyTime.length (PolyTime.comp (g := fun x => (x, 0)) hXs (by fun_prop))).congr fun _ =>
    List.length_map _

/-- `usumB` with the position as the second component of the input. -/
theorem usumB_at [PolyTimeNatPrims] {b : α → ℕ} {Xs : α → List (BitSeq U)}
    (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) :
    PolyTime fun p : α × ℕ => usumB (b p.1) (Xs p.1) p.2 :=
  usumB_polyTime (by fun_prop) (PTK.SumLawsCountCert.pow2_comp_fst (g := fun y : α × ℕ => y) hB
    PolyTime.id') (rows_comp hXs (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop)

/-- The window tallies of the weighted lists with the position as the second component of
the input. -/
theorem winCat_wlist_at [PolyTimeNatPrims] {b par : α → ℕ} {Xs : α → List (BitSeq U)}
    (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x) (hpar : PolyTime par)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) :
    PolyTime fun p : α × ℕ => winCat (b p.1) (par p.1) (fun q => wlist (Xs p.1) (q * b p.1)
      (b p.1)) p.2 :=
  winCat_wlist_polyTime (by fun_prop) (PTK.SumLawsCountCert.pow2_comp_fst
    (g := fun y : α × ℕ => y) hB PolyTime.id') (by fun_prop)
    (rows_comp hXs (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop)

/-- The rows of `X :: Xs`, with the position as the second component of the input. -/
theorem rows_cons_at {X : α → BitSeq U} {Xs : α → List (BitSeq U)}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) :
    PolyTime fun p : α × ℕ => (X p.1 :: Xs p.1).map fun Y => Y p.2 :=
  rows_cons (bits_comp hX (g := fun p : α × ℕ => p.1) (by fun_prop))
    (rows_comp hXs (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop)

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- The conclusion of `ofNatAddLaw` with the power `2 ^ n` capped at `a + c + 1`. -/
theorem ofNatAddLaw_concl_eq {V : Type} (a c n : ℕ) : (ofNatAddLaw V a c n).concl =
    BitSeq.eqSeqs (uadd (BitSeq.ofNat a) (BitSeq.ofNat c)) (BitSeq.ofNat (a + c)) n ++
      [if min (a + c + 1) (2 ^ n) ≤ a % min (a + c + 1) (2 ^ n) + c % min (a + c + 1) (2 ^ n)
        then [] ⟹ [carry (BitSeq.ofNat a) (BitSeq.ofNat c) n]
        else [carry (BitSeq.ofNat a) (BitSeq.ofNat c) n] ⟹ []] := by
  have key : 2 ^ n ≤ a % 2 ^ n + c % 2 ^ n ↔
      min (a + c + 1) (2 ^ n) ≤ a % min (a + c + 1) (2 ^ n) + c % min (a + c + 1) (2 ^ n) := by
    by_cases h : 2 ^ n ≤ a + c + 1
    · rw [min_eq_right h]
    · rw [min_eq_left (by omega), Nat.mod_eq_of_lt (by omega : a < 2 ^ n),
        Nat.mod_eq_of_lt (by omega : c < 2 ^ n), Nat.mod_eq_of_lt (by omega : a < a + c + 1),
        Nat.mod_eq_of_lt (by omega : c < a + c + 1)]
      omega
  simp only [ofNatAddLaw, key]

end OpsSumCert

/-! ### `usumB` through the rows of its list (for `bitseq_cert`)

`cert_params` replaces a hypothesis on the rows `fun p => (Xs p.1).map fun X => X p.2` by an
opaque function and rewrites only the instances of the rows that occur in the goal; a goal
`usumB b (Xs x) i` contains none, so `usumB_polyTime` cannot be used after it. The rewriting
`usumB_eq_rows` (with `List.map_cons`, `List.map_drop`, `headD_zero_apply`, …) puts the rows into
the goal before `cert_params` runs. -/

namespace OpsSumCert

/-- The list of bit sequences with the given rows (all rows of the length of row `0`). -/
def ofRows {V : Type} (R : ℕ → List (Formula V)) : List (BitSeq V) :=
  (List.range (R 0).length).map fun t k => (R k).getD t Formula.bot

/-- The unsigned iterated sum of the list with the given rows. -/
def usumBR {V : Type} (b : ℕ) (R : ℕ → List (Formula V)) : BitSeq V := usumB b (ofRows R)

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- A list of bit sequences is the list of its rows. -/
theorem ofRows_rows {V : Type} (Xs : List (BitSeq V)) :
    ofRows (fun k => Xs.map fun X => X k) = Xs := by
  unfold ofRows
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range]
  funext k
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, h1]

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- `usumB` through the rows of its list. -/
theorem usumB_eq_rows {V : Type} (b : ℕ) (Xs : List (BitSeq V)) :
    usumB b Xs = usumBR b fun k => Xs.map fun X => X k := by
  rw [usumBR, ofRows_rows]

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- The bits of the first element of a list, through the rows. -/
theorem headD_zero_apply {V : Type} (Xs : List (BitSeq V)) (k : ℕ) :
    Xs.headD BitSeq.zero k = (Xs.map fun X => X k).headD Formula.bot := by
  cases Xs <;> rfl

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- The bits of an element of a list, through the rows. -/
theorem getD_zero_apply {V : Type} (Xs : List (BitSeq V)) (t k : ℕ) :
    Xs.getD t BitSeq.zero k = (Xs.map fun X => X k).getD t Formula.bot :=
  (List.getD_map Xs BitSeq.zero (fun Y : BitSeq V => Y k)).symm

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- The length of a list of bit sequences, through the rows. -/
theorem length_eq_rows {V : Type} (Xs : List (BitSeq V)) :
    Xs.length = (Xs.map fun X => X 0).length :=
  (List.length_map _).symm

end OpsSumCert

/-- The unsigned iterated sum of the list with the rows `R` at a position: relative to the
power `2 ^ b`. -/
@[fun_prop] theorem usumBR_polyTime [PolyTimeNatPrims] {b i : α → ℕ}
    {R : α → ℕ → List (Formula U)} (hb : PolyTime b) (hB : PolyTime fun x => 2 ^ b x)
    (hR : PolyTime fun p : α × ℕ => R p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => OpsSumCert.usumBR (b x) (R x) (i x) := by
  have hrows : PolyTime fun p : α × ℕ => (OpsSumCert.ofRows (R p.1)).map fun X => X p.2 := by
    have h : PolyTime fun p : α × ℕ =>
        (List.range (R p.1 0).length).map fun t => (R p.1 p.2).getD t Formula.bot := by
      have h0 := hR.comp (g := fun p : α × ℕ => (p.1, 0)) (by fun_prop)
      fun_prop
    exact h.congr fun p => by simp [OpsSumCert.ofRows]
  exact usumB_polyTime hb hB hrows hi

/-! ### Signed iterated sum -/


namespace OpsSumCert

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- The positive parts of interfaces, through the lists of their signs and magnitudes. -/
theorem posList_eq {V : Type} {m B : ℕ} (xs : Fin m → Interface V B) :
    posList xs = ((List.range (List.ofFn fun t => (xs t).sign).length).map fun t i =>
      Formula.and [Formula.neg ((List.ofFn fun t => (xs t).sign).getD t Formula.bot),
        ((List.ofFn fun t => (xs t).mags).getD t []).getD i Formula.bot]).reverse := by
  unfold posList
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  simp only [List.length_ofFn] at h1
  funext i
  simp only [posPart, magSeq, Interface.mags, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [h1]
  split <;> simp_all

omit [PolyTimeLawModel] [HasCode α] [HasCode U] in
/-- The negative parts of interfaces, through the lists of their signs and magnitudes. -/
theorem negList_eq {V : Type} {m B : ℕ} (xs : Fin m → Interface V B) :
    negList xs = ((List.range (List.ofFn fun t => (xs t).sign).length).map fun t i =>
      Formula.and [(List.ofFn fun t => (xs t).sign).getD t Formula.bot,
        ((List.ofFn fun t => (xs t).mags).getD t []).getD i Formula.bot]).reverse := by
  unfold negList
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  simp only [List.length_ofFn] at h1
  funext i
  simp only [negPart, magSeq, Interface.mags, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [h1]
  split <;> simp_all

end OpsSumCert

section Signed

variable {m B : α → ℕ} {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)}

/-- The rows of the list of the positive parts. -/
@[fun_prop] theorem posList_polyTime {i : α → ℕ}
    (hxs_sign : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) (hi : PolyTime i) :
    PolyTime fun ξ => (posList (xs ξ)).map fun X => X (i ξ) := by
  simp only [OpsSumCert.posList_eq]
  bitseq_cert

/-- The rows of the list of the negative parts. -/
@[fun_prop] theorem negList_polyTime {i : α → ℕ}
    (hxs_sign : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) (hi : PolyTime i) :
    PolyTime fun ξ => (negList (xs ξ)).map fun X => X (i ξ) := by
  simp only [OpsSumCert.negList_eq]
  bitseq_cert

/-- The two unsigned sums of the parts, at a position (the operands of `sumI`). -/
theorem sumI_parts_polyTime [PolyTimeNatPrims] (hm : PolyTime m)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) :
    (PolyTime fun p : α × ℕ => usumB (sumBlock (m p.1)) (posList (xs p.1)) p.2) ∧
      PolyTime fun p : α × ℕ => usumB (sumBlock (m p.1)) (negList (xs p.1)) p.2 := by
  have hS : PolyTime fun q : (α × ℕ) × ℕ => List.ofFn fun t => (xs q.1.1 t).sign :=
    hxs_sign.comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop)
  have hM : PolyTime fun q : (α × ℕ) × ℕ => List.ofFn fun t => (xs q.1.1 t).mags :=
    hxs_mags.comp (g := fun q : (α × ℕ) × ℕ => q.1.1) (by fun_prop)
  have hb : PolyTime fun p : α × ℕ => sumBlock (m p.1) := by fun_prop
  have h2b : PolyTime fun p : α × ℕ => 2 ^ sumBlock (m p.1) :=
    pow2_sumBlock_polyTime (m := fun p : α × ℕ => m p.1) (by fun_prop)
  exact ⟨usumB_polyTime (Xs := fun p : α × ℕ => posList (xs p.1)) hb h2b
      (posList_polyTime (xs := fun q : (α × ℕ) × ℕ => xs q.1.1) hS hM (by fun_prop))
      (by fun_prop),
    usumB_polyTime (Xs := fun p : α × ℕ => negList (xs p.1)) hb h2b
      (negList_polyTime (xs := fun q : (α × ℕ) × ℕ => xs q.1.1) hS hM (by fun_prop))
      (by fun_prop)⟩

/-- The sign of the signed iterated sum. -/
@[fun_prop] theorem sumI_sign_polyTime [PolyTimeNatPrims] (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) :
    PolyTime fun ξ => (sumI (xs ξ)).sign := by
  obtain ⟨hP, hN⟩ := sumI_parts_polyTime hm hxs_sign hxs_mags
  exact ult_polyTime hP hN (by fun_prop)

/-- The magnitudes of the signed iterated sum. -/
@[fun_prop] theorem sumI_mags_polyTime [PolyTimeNatPrims] (hm : PolyTime m) (hB : PolyTime B)
    (hxs_sign : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) :
    PolyTime fun ξ => (sumI (xs ξ)).mags := by
  obtain ⟨hP, hN⟩ := sumI_parts_polyTime hm hxs_sign hxs_mags
  have hP' := hP.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
  have hN' := hN.comp (g := fun q : (α × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
  simp only [sumI, normI_mags_eq]
  refine PolyTime.map ?_ (by fun_prop)
  exact mux_polyTime (ult_polyTime hP' hN' (by fun_prop)) (usub_polyTime hN' hP' (by fun_prop))
    (usub_polyTime hP' hN' (by fun_prop))

/-- The conclusion of `sumRepLaw` (the iterated sum represents its difference pair). -/
theorem sumRepLaw_concl_polyTime [PolyTimeNatPrims] {n : α → ℕ} (hm : PolyTime m)
    (hB : PolyTime B) (hxs_sign : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) (hn : PolyTime n) :
    PolyTime fun ξ => (sumRepLaw (xs ξ) (n ξ)).concl := by
  obtain ⟨hP, hN⟩ := sumI_parts_polyTime hm hxs_sign hxs_mags
  have hs := (sumI_sign_polyTime hm hB hxs_sign hxs_mags).comp
    (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hg := (sumI_mags_polyTime hm hB hxs_sign hxs_mags).comp
    (g := fun p : α × ℕ => p.1) (by fun_prop)
  have hpos : PolyTime fun p : α × ℕ => posPart (sumI (xs p.1)) p.2 :=
    posPart_polyTime (x := fun p : α × ℕ => sumI (xs p.1)) hs hg (by fun_prop)
  have hneg : PolyTime fun p : α × ℕ => negPart (sumI (xs p.1)) p.2 :=
    negPart_polyTime (x := fun p : α × ℕ => sumI (xs p.1)) hs hg (by fun_prop)
  have r : ∀ {X : α → BitSeq U}, (PolyTime fun p : α × ℕ => X p.1 p.2) →
      PolyTime fun p : (α × ℕ) × ℕ => X p.1.1 p.2 := fun h =>
    OpsSumCert.bits_comp h (g := fun p : α × ℕ => p.1) (by fun_prop)
  simp only [sumRepLaw]
  exact eqSeqs_polyTime
    (uadd_polyTime (r (X := fun ξ => posPart (sumI (xs ξ))) hpos)
      (r (X := fun ξ => usumB (sumBlock (m ξ)) (negList (xs ξ))) hN) (by fun_prop))
    (uadd_polyTime (r (X := fun ξ => negPart (sumI (xs ξ))) hneg)
      (r (X := fun ξ => usumB (sumBlock (m ξ)) (posList (xs ξ))) hP) (by fun_prop)) hn

end Signed

/-! ### The laws of `SumLawDefs.lean`: hypotheses and conclusions -/

/-- The conclusion of `exactCoverLaw`. -/
theorem exactCoverLaw_concl_polyTime {As : α → List (Formula U)} (hAs : PolyTime As) :
    PolyTime fun x => (exactCoverLaw (As x)).concl := by
  bitseq_cert [exactCoverLaw]

/-- The hypotheses of `tallyValLaw`. -/
theorem tallyValLaw_hyps_polyTime [PolyTimeNatPrims] {As : α → List (Formula U)}
    {v : α → ℕ} {n : α → ℕ} (hAs : PolyTime As) (hv : PolyTime v) :
    PolyTime fun x => (tallyValLaw (As x) (v x) (n x)).hyps := by
  bitseq_cert [tallyValLaw]

/-- The conclusion of `tallyValLaw`. -/
theorem tallyValLaw_concl_polyTime [PolyTimeNatPrims] {As : α → List (Formula U)}
    {v : α → ℕ} {n : α → ℕ} (hAs : PolyTime As) (hv : PolyTime v) (hn : PolyTime n) :
    PolyTime fun x => (tallyValLaw (As x) (v x) (n x)).concl := by
  bitseq_cert [tallyValLaw]

/-- The hypotheses of `wblockCountLaw` (relative to the power `2 ^ b` of the block length). -/
theorem wblockCountLaw_hyps_polyTime [PolyTimeNatPrims] {X : α → BitSeq U} {a : α → ℕ}
    {b : α → ℕ} {ξ : α → ℕ} {As : α → List (Formula U)} {v : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a) (hb : PolyTime b)
    (hξ : PolyTime ξ) (hAs : PolyTime As) (hv : PolyTime v) :
    PolyTime fun x => (wblockCountLaw (X x) (a x) (b x) (ξ x) (As x) (v x)).hyps := by
  bitseq_cert [wblockCountLaw]

/-- The conclusion of `wblockCountLaw` (relative to the power `2 ^ b` of the block length). -/
theorem wblockCountLaw_concl_polyTime [PolyTimeNatPrims] {X : α → BitSeq U} {a : α → ℕ}
    {b : α → ℕ} {ξ : α → ℕ} {As : α → List (Formula U)} {v : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a) (hb : PolyTime b)
    (h2b : PolyTime fun x => 2 ^ b x) (hξ : PolyTime ξ) (hAs : PolyTime As) (hv : PolyTime v) :
    PolyTime fun x => (wblockCountLaw (X x) (a x) (b x) (ξ x) (As x) (v x)).concl := by
  bitseq_cert [wblockCountLaw]

/-- The conclusion of `tallyAddLaw` (relative to the power `2 ^ b` of the block length). -/
theorem tallyAddLaw_concl_polyTime [PolyTimeNatPrims] {As : α → List (Formula U)}
    {X : α → BitSeq U} {a : α → ℕ} {b : α → ℕ} (hAs : PolyTime As)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (ha : PolyTime a) (hb : PolyTime b)
    (h2b : PolyTime fun x => 2 ^ b x) :
    PolyTime fun x => (tallyAddLaw (As x) (X x) (a x) (b x)).concl := by
  bitseq_cert [tallyAddLaw]

/-- The conclusion of `ofNatAddLaw`. -/
theorem ofNatAddLaw_concl_polyTime [PolyTimeNatPrims] {a : α → ℕ} {c : α → ℕ}
    {n : α → ℕ} (ha : PolyTime a) (hc : PolyTime c) (hn : PolyTime n) :
    PolyTime fun x => (ofNatAddLaw U (a x) (c x) (n x)).concl := by
  simp only [OpsSumCert.ofNatAddLaw_concl_eq]
  bitseq_cert

/-- The hypotheses of `uaddSplitLaw`. -/
theorem uaddSplitLaw_hyps_polyTime {P : α → BitSeq U} {R : α → BitSeq U} {a : α → ℕ}
    {w : α → ℕ} (hP : PolyTime fun p : α × ℕ => P p.1 p.2)
    (hR : PolyTime fun p : α × ℕ => R p.1 p.2) (ha : PolyTime a) :
    PolyTime fun x => (uaddSplitLaw (P x) (R x) (a x) (w x)).hyps := by
  bitseq_cert [uaddSplitLaw]

/-- The conclusion of `uaddSplitLaw`. -/
theorem uaddSplitLaw_concl_polyTime {P : α → BitSeq U} {R : α → BitSeq U} {a : α → ℕ}
    {w : α → ℕ} (hP : PolyTime fun p : α × ℕ => P p.1 p.2)
    (hR : PolyTime fun p : α × ℕ => R p.1 p.2) (ha : PolyTime a) (hw : PolyTime w) :
    PolyTime fun x => (uaddSplitLaw (P x) (R x) (a x) (w x)).concl := by
  bitseq_cert [uaddSplitLaw]

/-- The conclusion of `maskSplitLaw`. -/
theorem maskSplitLaw_concl_polyTime {X : α → BitSeq U} {b : α → ℕ} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hb : PolyTime b) (hn : PolyTime n) :
    PolyTime fun x => (maskSplitLaw (X x) (b x) (n x)).concl := by
  bitseq_cert [maskSplitLaw]

/-- The conclusion of `winCatConsLaw` (relative to the power `2 ^ b` of the block length). -/
theorem winCatConsLaw_concl_polyTime [PolyTimeNatPrims] {b : α → ℕ} {par : α → ℕ}
    {X : α → BitSeq U} {Xs : α → List (BitSeq U)} {n : α → ℕ} (hb : PolyTime b)
    (h2b : PolyTime fun x => 2 ^ b x) (hpar : PolyTime par)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun x => (winCatConsLaw (b x) (par x) (X x) (Xs x) (n x)).concl := by
  simp only [winCatConsLaw]
  exact eqSeqs_polyTime (OpsSumCert.winCat_wlist_at (Xs := fun x => X x :: Xs x) hb h2b hpar
      (OpsSumCert.rows_cons_at hX hXs))
    (uadd_polyTime (OpsSumCert.bits_comp
        (X := fun x => winCat (b x) (par x) (fun q => wlist (Xs x) (q * b x) (b x)))
        (OpsSumCert.winCat_wlist_at hb h2b hpar hXs)
        (g := fun p : α × ℕ => p.1) (by fun_prop))
      (blockMask_polyTime (by fun_prop) (by fun_prop)
        (OpsSumCert.bits_comp hX (g := fun p : (α × ℕ) × ℕ => p.1.1) (by fun_prop))
        (by fun_prop)) (by fun_prop)) hn

/-- The conclusion of `usumNilLaw`. -/
theorem usumNilLaw_concl_polyTime [PolyTimeNatPrims] {b : α → ℕ} {n : α → ℕ}
    (hb : PolyTime b) (hn : PolyTime n) : PolyTime fun x => (usumNilLaw U (b x) (n x)).concl := by
  bitseq_cert [usumNilLaw]

/-- The conclusion of `usumConsLaw` (relative to the power `2 ^ b` of the block length). -/
theorem usumConsLaw_concl_polyTime [PolyTimeNatPrims] {b : α → ℕ} {X : α → BitSeq U}
    {Xs : α → List (BitSeq U)} {n : α → ℕ} (hb : PolyTime b) (h2b : PolyTime fun x => 2 ^ b x)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun x => (usumConsLaw (b x) (X x) (Xs x) (n x)).concl := by
  simp only [usumConsLaw]
  exact eqSeqs_polyTime
    (OpsSumCert.usumB_at (Xs := fun x => X x :: Xs x) hb h2b (OpsSumCert.rows_cons_at hX hXs))
    (uadd_polyTime (OpsSumCert.bits_comp (X := fun x => usumB (b x) (Xs x))
        (OpsSumCert.usumB_at hb h2b hXs)
        (g := fun p : α × ℕ => p.1) (by fun_prop))
      (OpsSumCert.bits_comp hX (g := fun p : α × ℕ => p.1) (by fun_prop)) (by fun_prop)) hn

/-- The conclusion of `usumBlockLaw` (relative to the power `2 ^ b` of the block length). -/
theorem usumBlockLaw_concl_polyTime [PolyTimeNatPrims] {b : α → ℕ} {b' : α → ℕ}
    {Xs : α → List (BitSeq U)} {n : α → ℕ} (hb : PolyTime b) (h2b : PolyTime fun x => 2 ^ b x)
    (hb' : PolyTime b') (h2b' : PolyTime fun x => 2 ^ b' x)
    (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2) (hn : PolyTime n) :
    PolyTime fun x => (usumBlockLaw (b x) (b' x) (Xs x) (n x)).concl := by
  simp only [usumBlockLaw]
  exact eqSeqs_polyTime (OpsSumCert.usumB_at hb h2b hXs) (OpsSumCert.usumB_at hb' h2b' hXs) hn

/-- The hypotheses of `uaddComplLaw`. -/
theorem uaddComplLaw_hyps_polyTime {X : α → BitSeq U} {B : α → ℕ} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hB : PolyTime B) (hn : PolyTime n) :
    PolyTime fun x => (uaddComplLaw (X x) (B x) (n x)).hyps := by
  bitseq_cert [uaddComplLaw]

/-- The conclusion of `uaddComplLaw`. -/
theorem uaddComplLaw_concl_polyTime {X : α → BitSeq U} {B : α → ℕ} {n : α → ℕ}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hB : PolyTime B) (hn : PolyTime n) :
    PolyTime fun x => (uaddComplLaw (X x) (B x) (n x)).concl := by
  bitseq_cert [uaddComplLaw]

/-- The hypotheses of `uaddHighCancelLaw`. -/
theorem uaddHighCancelLaw_hyps_polyTime {U₀ : α → BitSeq U} {G : α → BitSeq U}
    {Z : α → BitSeq U} {W : α → ℕ} {n : α → ℕ} (hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2)
    (hG : PolyTime fun p : α × ℕ => G p.1 p.2) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hW : PolyTime W) (hn : PolyTime n) :
    PolyTime fun x => (uaddHighCancelLaw (U₀ x) (G x) (Z x) (W x) (n x)).hyps := by
  bitseq_cert [uaddHighCancelLaw]

/-- The conclusion of `uaddHighCancelLaw`. -/
theorem uaddHighCancelLaw_concl_polyTime {U₀ : α → BitSeq U} {G : α → BitSeq U}
    {Z : α → BitSeq U} {W : α → ℕ} {n : α → ℕ} (hU₀ : PolyTime fun p : α × ℕ => U₀ p.1 p.2)
    (hW : PolyTime W) (hn : PolyTime n) :
    PolyTime fun x => (uaddHighCancelLaw (U₀ x) (G x) (Z x) (W x) (n x)).concl := by
  bitseq_cert [uaddHighCancelLaw]

/-- The hypotheses of `usumHighLaw`. -/
theorem usumHighLaw_hyps_polyTime {b : α → ℕ} {Xs : α → List (BitSeq U)} {B : α → ℕ}
    {n : α → ℕ} (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hB : PolyTime B) (hn : PolyTime n) :
    PolyTime fun x => (usumHighLaw (b x) (Xs x) (B x) (n x)).hyps := by
  simp only [usumHighLaw, OpsSumCert.flatMap_eq_rows]
  bitseq_cert

/-- The conclusion of `usumHighLaw` (relative to the power `2 ^ b` of the block length). -/
theorem usumHighLaw_concl_polyTime [PolyTimeNatPrims] {b : α → ℕ}
    {Xs : α → List (BitSeq U)} {B : α → ℕ} {n : α → ℕ} (hb : PolyTime b)
    (h2b : PolyTime fun x => 2 ^ b x) (hXs : PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2)
    (hB : PolyTime B) (hn : PolyTime n) :
    PolyTime fun x => (usumHighLaw (b x) (Xs x) (B x) (n x)).concl := by
  simp only [usumHighLaw]
  exact zeroSeqs_polyTime (OpsSumCert.usumB_at hb h2b hXs)
    (by have := OpsSumCert.length_of_rows hXs; fun_prop) hn

end

end ArithImpl

end TC0SubExp
