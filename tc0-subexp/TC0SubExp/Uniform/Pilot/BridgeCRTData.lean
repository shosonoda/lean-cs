import TC0SubExp.Uniform.Arith.OpsProdCert
import TC0SubExp.Uniform.Pilot.BridgeModPrims

/-!
# The data of the Chinese remainder representation on the machine (stage U3, part Md)

The class `PolyTimeCRTData` of `Arith/OpsProdCert.lean` (nine fields) has an instance for the
machine model, `Bridge.crtData` (not global, as `Bridge.formulaModel`). The numbers of the
interface are in unary, the numbers that the fields compute internally (the product `Q` of a
basis, its multiples, the primorial, the powers) are exponential in value and are handled in
the **binary** encoding of the port (`Groundwork.PolyT.mul`, `div`, `mod`, `testBit`,
`pow_unary`, `two_pow`, `size'`: `TC0SubExp/ToTuring/Lib/Nat1*.lean`, `Nat2.lean`).

Each field is first proved on words of units (`powModW`, `crtBoundW`, `clogProdW`,
`rankCountW`, `mulProdBitW`, `mulProdLtW`, `crtMulBitW`, `mulPredProdBitW`, `reconSumBitW`:
inputs are words of units, so that every other number is binary by default), then transferred
to the unary encoding of the model by `PolyT.of_wd` (the word of `n` in unary is the word of
`List.replicate n ()`). Results that are numbers are written back in unary through
`PolyT.unary_min_length`, with a bound by the length of a list: `2 ^ k % (q + 1) ≤ q`,
`⌈log₂ Q⌉ ≤ size Q`, `2 ^ reconBits qs / Q ≤ 16 (t + 1)` (`rankCount_le`); `crtBound N` is
taken from a list of unary words.

The suffix `L.drop n` of a list is not in the machine library; it is the filter of the list
zipped with its indices (`drop_eq_filter_range`, `polyT_drop`). The sum of a list of binary
numbers is `PolyT.sum`, the predecessor `PolyT.sub`.
-/

namespace TC0SubExp

open Groundwork

namespace Bridge

/-! ### Numbers -/

theorem clog_eq_size (Q : ℕ) : Nat.clog 2 Q = Nat.size (Q - 1) := by
  have h : ∀ y, Nat.clog 2 Q ≤ y ↔ Nat.size (Q - 1) ≤ y := fun y => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := y)
    omega
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

/-- `⌈log₂ Q⌉` is at most the number of binary digits of `Q`. -/
theorem clog_le_size (Q : ℕ) : Nat.clog 2 Q ≤ Nat.size Q := by
  rw [clog_eq_size]; exact Nat.size_le_size (Nat.sub_le _ _)

/-- For `x ≥ 1`, `2 ^ ⌈log₂ x⌉ < 2 x`. -/
theorem two_pow_clog_le (x : ℕ) (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x - 1 := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 := Nat.clog_pos (b := 2) (by norm_num) h
    have : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · obtain rfl : x = 1 := by omega
    simp

/-- The number of ranks of a basis of `t` moduli is at most `16 (t + 1)` (it is `0` when the
product is `0`). -/
theorem rankCount_le (qs : List ℕ) :
    2 ^ ArithImpl.reconBits qs / qs.prod ≤ 16 * (qs.length + 1) := by
  rcases Nat.eq_zero_or_pos qs.prod with h0 | h0
  · simp [h0]
  apply Nat.div_le_of_le_mul
  have h1 := two_pow_clog_le qs.prod h0
  have h2 := two_pow_clog_le (qs.length + 1) (by omega)
  unfold ArithImpl.reconBits
  rw [pow_add, pow_add]
  calc 2 ^ Nat.clog 2 qs.prod * 2 ^ Nat.clog 2 (qs.length + 1) * 2 ^ 2
      ≤ (2 * qs.prod) * (2 * (qs.length + 1)) * 4 := by
        gcongr <;> omega
    _ = qs.prod * (16 * (qs.length + 1)) := by ring

/-- The primorial as the product of a filtered list. -/
theorem primorial_eq_list (n : ℕ) :
    primorial n = ((List.range (n + 1)).filter fun p => decide p.Prime).prod := by
  rw [primorial, Finset.prod_filter, Finset.prod_range, ← List.prod_ofFn,
    ArithImpl.OpsProdCert.ofFn_eq_map_range (f := fun i => if i.Prime then i else 1)]
  induction (List.range (n + 1)) with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.Prime
    · simp [ha, ih]
    · simp [ha, ih]

/-! ### Machine helpers -/

/-- A number in unary as a word of units. -/
abbrev uw (n : ℕ) : List Unit := List.replicate n ()

section Helpers

variable {α β : Type} [Enc α] [Enc β]

/-- The product of a list of binary numbers (a fold; the word of the product is at most the
sum of the words of the factors). -/
theorem polyT_prod {l : α → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).prod := by
  obtain ⟨_, t, ht, _, _, hlen⟩ := hl.elim
  have h : PolyT fun x => (l x).foldl (fun c e => c * e) 1 := by
    refine PolyT.foldl_add (g := fun _ c e => c * e) hl (PolyT.const 1) (by fun_prop)
      ⟨t, ht, fun x c e he => ?_⟩
    have h1 := PolyT.len_mul_le c e
    have h2 : len e ≤ len (l x) := len_le_of_mem he
    have h3 := hlen x
    omega
  exact h.congr fun x => by rw [List.prod_eq_foldl]

/-- A binary number below the length of a list, written in unary. -/
theorem polyT_uw_of_le {v : α → ℕ} {l : α → List β} (hv : PolyT v) (hl : PolyT l)
    (h : ∀ x, v x ≤ (l x).length) : PolyT fun x => uw (v x) :=
  (PolyT.unary_min_length hv hl).congr fun x => by simp only [min_eq_left (h x)]

/-- A word of units is the unary word of its length. -/
theorem polyT_unary_length {u : α → List Unit} (hu : PolyT u) :
    Unary fun x => (u x).length :=
  hu.congr fun x => (replicate_length_unit (u x)).symm

/-- The numbers below the length of a word of units, in binary. -/
theorem polyT_rangeBin {u : α → List Unit} (hu : PolyT u) :
    PolyT fun x => List.range (u x).length := by
  have h : PolyT fun x => ((u x).tails.tail.reverse).map List.length :=
    PolyT.map (f := fun _ l => l.length) (by fun_prop)
      (PolyT.reverse (PolyT.tail (list_tails hu)))
  refine h.congr fun x => ?_
  rw [← replicate_length_unit (u x), tail_tails_replicate, List.map_map, List.length_replicate]
  simp [Function.comp_def]

/-- The numbers below the length of a word of units, in unary. -/
theorem polyT_rangeUnary {u : α → List Unit} (hu : PolyT u) :
    PolyT fun x => (List.range (u x).length).map uw := by
  refine (PolyT.reverse (PolyT.tail (list_tails hu))).congr fun x => ?_
  rw [← replicate_length_unit (u x), tail_tails_replicate, List.length_replicate]

/-- The suffix from index `n - s` of a list, through the indices `s, s + 1, …`. -/
theorem drop_eq_filter_range' {β : Type} (L : List β) (n s : ℕ) :
    (((List.range' s L.length).zip L).filter fun p => decide (n ≤ p.1)).map Prod.snd =
      L.drop (n - s) := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.filter_cons]
    by_cases h : n ≤ s
    · rw [ite_eq_left (by simpa using h), List.map_cons, ih, Nat.sub_eq_zero_of_le h,
        Nat.sub_eq_zero_of_le (by omega)]
      rfl
    · rw [ite_eq_right (by simpa using h), ih]
      obtain ⟨d, hd⟩ : ∃ d, n - s = d + 1 := ⟨n - s - 1, by omega⟩
      rw [hd, List.drop_succ_cons]
      congr 1
      omega

/-- The suffix `L.drop n` as the members of `L` at the indices `≥ n`. -/
theorem drop_eq_filter_range {β : Type} (L : List β) (n : ℕ) :
    L.drop n = (((List.range L.length).zip L).filter fun p => decide (n ≤ p.1)).map Prod.snd := by
  rw [List.range_eq_range', drop_eq_filter_range', Nat.sub_zero]

/-- The suffix of a list from a binary index. -/
theorem polyT_drop {α β : Type} [Enc α] [Enc β] {L : α → List β} {n : α → ℕ} (hL : PolyT L)
    (hn : PolyT n) : PolyT fun x => (L x).drop (n x) := by
  have hR : PolyT fun x => List.range (L x).length :=
    (polyT_rangeBin (u := fun x => (L x).map fun _ => ()) (by fun_prop)).congr
      fun x => by rw [List.length_map]
  have h : PolyT fun x =>
      (((List.range (L x).length).zip (L x)).filter fun p => decide (n x ≤ p.1)).map Prod.snd :=
    by fun_prop
  exact h.congr fun x => (drop_eq_filter_range _ _).symm

end Helpers

/-! ### The fields on words of units -/

section Words

attribute [local fun_prop] polyT_prod

/-- The product of a basis given as words of units. -/
def prodW (L : List (List Unit)) : ℕ := (L.map List.length).prod

/-- The product of a basis of words of units, in binary. -/
theorem polyT_prodW {α : Type} [Enc α] {L : α → List (List Unit)} (hL : PolyT L) :
    PolyT fun x => prodW (L x) := by
  unfold prodW; fun_prop

attribute [local fun_prop] polyT_prodW

/-- `powMod` on words of units: `k` products in binary, one remainder. -/
theorem powModW : PolyT fun p : List Unit × List Unit × List Unit =>
    uw (p.1.length ^ p.2.1.length % (p.2.2.length + 1)) := by
  have hk : Unary fun p : List Unit × List Unit × List Unit => p.2.1.length :=
    polyT_unary_length (by fun_prop)
  have hv : PolyT fun p : List Unit × List Unit × List Unit =>
      p.1.length ^ p.2.1.length % (p.2.2.length + 1) :=
    PolyT.mod (PolyT.pow_unary (by fun_prop) hk) (by fun_prop)
  refine polyT_uw_of_le hv (l := fun p => p.2.2) (by fun_prop) fun p => ?_
  have := Nat.mod_lt (p.1.length ^ p.2.1.length) (by omega : 0 < p.2.2.length + 1)
  omega

/-- `clogProd` on words of units: the size of `Q - 1`. -/
theorem clogProdW : PolyT fun L : List (List Unit) => uw (Nat.clog 2 (prodW L)) := by
  have hv : PolyT fun L : List (List Unit) => Nat.size (prodW L - 1) := by fun_prop
  refine (polyT_uw_of_le hv (l := fun L => Nat.bits (prodW L)) (by fun_prop) fun L => ?_).congr
    fun L => by rw [clog_eq_size]
  have := Nat.size_le_size (Nat.sub_le (prodW L) 1)
  simpa [Nat.size_eq_bits_len] using this

/-- The horizon `reconBits` of a basis of words of units, in unary. -/
theorem reconBitsW :
    PolyT fun L : List (List Unit) => uw (ArithImpl.reconBits (L.map List.length)) := by
  have h2 : PolyT fun L : List (List Unit) => uw (Nat.clog 2 (L.length + 1)) := by
    have hv : PolyT fun L : List (List Unit) => Nat.size L.length := by fun_prop
    refine (polyT_uw_of_le hv (l := fun L => L) (by fun_prop) fun L => ?_).congr
      fun L => by rw [clog_eq_size, Nat.add_sub_cancel]
    exact Nat.size_le.2 (Nat.lt_two_pow_self)
  have h : PolyT fun L : List (List Unit) =>
      uw (Nat.clog 2 (prodW L)) ++ uw (Nat.clog 2 (L.length + 1)) ++ uw 2 :=
    PolyT.append (PolyT.append clogProdW h2) (PolyT.const _)
  refine h.congr fun L => ?_
  simp only [uw, ArithImpl.reconBits, prodW, List.length_map, ← List.replicate_add]

/-- `rankCount` on words of units: a power of two with a unary exponent, one quotient. -/
theorem rankCountW : PolyT fun L : List (List Unit) =>
    uw (2 ^ ArithImpl.reconBits (L.map List.length) / prodW L) := by
  have hv : PolyT fun L : List (List Unit) =>
      2 ^ ArithImpl.reconBits (L.map List.length) / prodW L :=
    PolyT.div (PolyT.two_pow reconBitsW) (by fun_prop)
  refine polyT_uw_of_le hv (l := fun L => (uw 1 :: L).flatMap fun _ => uw 16) (by fun_prop)
    fun L => ?_
  have := rankCount_le (L.map List.length)
  have hl : ((uw 1 :: L).flatMap fun _ => uw 16).length = 16 * (L.length + 1) := by
    simp [List.length_flatMap, List.sum_replicate]
    ring
  rw [hl]
  simpa [prodW] using this

/-- `mulProdLt` on words of units. -/
theorem mulProdLtW : PolyT fun p : List (List Unit) × List Unit =>
    decide (p.2.length * prodW p.1 < 2 ^ ArithImpl.reconBits (p.1.map List.length)) := by
  have h : Unary fun p : List (List Unit) × List Unit =>
      ArithImpl.reconBits (p.1.map List.length) :=
    PolyT.comp (f := fun L : List (List Unit) => uw (ArithImpl.reconBits (L.map List.length)))
      reconBitsW (PolyT.fst PolyT.id')
  have h2 := PolyT.two_pow h
  fun_prop

/-- `mulProdBit` on words of units. -/
theorem mulProdBitW : PolyT fun p : List (List Unit) × List Unit × List Unit =>
    (p.2.1.length * prodW p.1).testBit p.2.2.length := by
  fun_prop

/-- `crtMulBit` on words of units: quotient, power with the unary exponent `q - 2`,
remainders and products, all in binary. -/
theorem crtMulBitW : PolyT fun p : List (List Unit) × List Unit × List Unit × List Unit =>
    (ArithImpl.CRT.crtMul (p.1.map List.length) p.2.1.length p.2.2.1.length).testBit
      p.2.2.2.length := by
  have he : Unary fun p : List (List Unit) × List Unit × List Unit × List Unit =>
      p.2.1.length - 2 :=
    (polyT_unary_length (PolyT.tail (PolyT.tail
      (l := fun p : List (List Unit) × List Unit × List Unit × List Unit => p.2.1)
      (by fun_prop)))).congr fun p => by simp; omega
  have hQ : PolyT fun p : List (List Unit) × List Unit × List Unit × List Unit => prodW p.1 :=
    polyT_prodW (PolyT.fst PolyT.id')
  have hq : PolyT fun p : List (List Unit) × List Unit × List Unit × List Unit =>
      p.2.1.length := PolyT.length (PolyT.fst (PolyT.snd PolyT.id'))
  have hk : PolyT fun p : List (List Unit) × List Unit × List Unit × List Unit =>
      p.2.2.1.length := PolyT.length (PolyT.fst (PolyT.snd (PolyT.snd PolyT.id')))
  have hi : PolyT fun p : List (List Unit) × List Unit × List Unit × List Unit =>
      p.2.2.2.length := PolyT.length (PolyT.snd (PolyT.snd (PolyT.snd PolyT.id')))
  have hb := PolyT.div hQ hq
  have hc := PolyT.mod (PolyT.pow_unary hb he) hq
  exact PolyT.testBit (PolyT.mod (PolyT.mul (PolyT.mul hb hc) hk) hQ) hi

/-- `mulPredProdBit` on words of units: product, predecessor, product, digit. -/
theorem mulPredProdBitW : PolyT fun p : List (List Unit) × List Unit × List Unit =>
    (p.2.1.length * (prodW p.1 - 1)).testBit p.2.2.length := by
  fun_prop

/-- Context of the reconstruction sum on words of units: basis, `k`, `j`, position. -/
abbrev CtxW := List (List Unit) × List Unit × List Unit × List Unit

/-- One summand `crtMul qs x (2 ^ k % (x - 1 + 1))` of the reconstruction sum, in binary. -/
theorem reconSummandW : PolyT fun q : CtxW × List Unit =>
    ArithImpl.CRT.crtMul (q.1.1.map List.length) q.2.length
      (2 ^ q.1.2.1.length % (q.2.length - 1 + 1)) := by
  have he : Unary fun q : CtxW × List Unit => q.2.length - 2 :=
    (polyT_unary_length (PolyT.tail (PolyT.tail
      (l := fun q : CtxW × List Unit => q.2) (by fun_prop)))).congr fun q => by simp; omega
  have hk : Unary fun q : CtxW × List Unit => q.1.2.1.length :=
    polyT_unary_length (by fun_prop)
  have hQ : PolyT fun q : CtxW × List Unit => prodW q.1.1 := by fun_prop
  have hq : PolyT fun q : CtxW × List Unit => q.2.length := by fun_prop
  have hr : PolyT fun q : CtxW × List Unit => 2 ^ q.1.2.1.length % (q.2.length - 1 + 1) :=
    PolyT.mod (PolyT.two_pow hk) (by fun_prop)
  have hb := PolyT.div hQ hq
  have hc := PolyT.mod (PolyT.pow_unary hb he) hq
  exact PolyT.mod (PolyT.mul (PolyT.mul hb hc) hr) hQ

/-- `reconSumBit` on words of units: the suffix of the basis, one summand per modulus, the
sum and one remainder, all in binary. -/
theorem reconSumBitW : PolyT fun p : CtxW =>
    (((p.1.drop (p.1.length - p.2.2.1.length)).map fun x =>
      ArithImpl.CRT.crtMul (p.1.map List.length) x.length
        (2 ^ p.2.1.length % (x.length - 1 + 1))).sum % prodW p.1).testBit p.2.2.2.length := by
  have hl : PolyT fun p : CtxW => p.1.drop (p.1.length - p.2.2.1.length) :=
    polyT_drop (by fun_prop) (by fun_prop)
  have hm := PolyT.map (f := fun (p : CtxW) (x : List Unit) =>
    ArithImpl.CRT.crtMul (p.1.map List.length) x.length
      (2 ^ p.2.1.length % (x.length - 1 + 1))) reconSummandW hl
  exact PolyT.testBit (PolyT.mod (PolyT.sum hm) (by fun_prop)) (by fun_prop)

/-- The numbers up to the length of a word of units, in binary. -/
theorem polyT_rangeBin_succ {α : Type} [Enc α] {u : α → List Unit} (hu : PolyT u) :
    PolyT fun x => List.range ((u x).length + 1) :=
  polyT_rangeBin (u := fun x => () :: u x) (by fun_prop)

attribute [local fun_prop] polyT_rangeBin_succ

/-- `Nat.ble`, to which `fun_prop` reduces some comparisons with a numeral. -/
theorem polyT_ble {α : Type} [Enc α] {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT fun x => Nat.ble (f x) (g x) :=
  (PolyT.decide_le hf hg).congr fun x => by rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

attribute [local fun_prop] polyT_ble

/-- Trial division by the members of a list of candidates. -/
def isPrimeIn (R : List ℕ) (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    !decide (1 ≤ R.countP fun d => decide (2 ≤ d) && decide (d < p) && !decide (1 ≤ p % d))

/-- Trial division over `0, …, P` decides primality below `P + 1`. -/
theorem isPrimeIn_range {P p : ℕ} (hp : p ≤ P) :
    isPrimeIn (List.range (P + 1)) p = decide p.Prime := by
  rw [Bool.eq_iff_iff]
  simp only [isPrimeIn, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_le, Nat.lt_one_iff, decide_eq_true_eq, List.countP_eq_zero,
    List.mem_range, Nat.prime_def_lt', Nat.dvd_iff_mod_eq_zero]
  refine and_congr_right fun _ => ⟨fun h m h2 hm hd => h m (by omega) ⟨⟨h2, hm⟩, hd⟩,
    fun h m _ hd => h m hd.1.1 hd.1.2 hd.2⟩

/-- The primorial by trial division over the range. -/
def primW (P : List Unit) : ℕ :=
  ((List.range (P.length + 1)).filter (isPrimeIn (List.range (P.length + 1)))).prod

/-- `primW` is the primorial. -/
theorem primW_eq (P : List Unit) : primW P = primorial P.length := by
  rw [primorial_eq_list, primW]
  congr 1
  refine List.filter_congr fun p hp => ?_
  rw [List.mem_range] at hp
  exact isPrimeIn_range (by omega)

/-- The primorial of a number in unary, in binary. -/
theorem polyT_primW {α : Type} [Enc α] {P : α → List Unit} (hP : PolyT P) :
    PolyT fun x => primW (P x) := by
  unfold primW isPrimeIn
  fun_prop

/-- The word of units of length `4 N + 291`. -/
def boundW (u : List Unit) : List Unit := u.flatMap (fun _ => uw 4) ++ uw 291

/-- The length of `boundW`. -/
theorem boundW_length (u : List Unit) : (boundW u).length = 4 * u.length + 291 := by
  simp [boundW, List.length_flatMap, List.sum_replicate]
  ring

/-- `crtBound` as the head of a filtered range. -/
theorem crtBound_eq (N : ℕ) : ArithImpl.CRT.crtBound N =
    ((List.range (4 * N + 291)).filter fun P => decide (2 ^ N < primorial P)).headD
      (4 * N + 290) := by
  rw [ArithImpl.CRT.crtBound, ← List.head?_filter, List.headD_eq_head?_getD]

/-- `crtBound` on words of units: a search over the unary words below `4 N + 291`, the
test `2 ^ N < P#` in binary. -/
theorem crtBoundW : PolyT fun u : List Unit => uw (ArithImpl.CRT.crtBound u.length) := by
  have hR : PolyT fun u : List Unit => (List.range (boundW u).length).map uw :=
    polyT_rangeUnary (by unfold boundW; fun_prop)
  have hp : PolyT fun q : List Unit × List Unit => decide (2 ^ q.1.length < primW q.2) := by
    have h2 : PolyT fun q : List Unit × List Unit => 2 ^ q.1.length :=
      PolyT.two_pow (polyT_unary_length (PolyT.fst PolyT.id'))
    exact PolyT.decide_lt h2 (polyT_primW (PolyT.snd PolyT.id'))
  have h : PolyT fun u : List Unit =>
      (((List.range (boundW u).length).map uw).filter fun P =>
        decide (2 ^ u.length < primW P)).headD (boundW u).tail := by
    refine PolyT.headD (PolyT.filter hp hR) (PolyT.tail ?_)
    unfold boundW; fun_prop
  refine h.congr fun u => ?_
  have ht : (boundW u).tail = uw (4 * u.length + 290) := by
    rw [← replicate_length_unit (boundW u), boundW_length]
    rfl
  rw [ht, crtBound_eq, boundW_length, List.filter_map]
  simp only [Function.comp_def, primW_eq, List.length_replicate]
  generalize List.filter _ _ = l
  cases l <;> rfl

end Words

/-! ### The fields in the encodings of the model -/

/-- Unary lists of numbers (the code of `List ℕ` in the model). -/
@[reducible] def unaryListEnc : Enc (List ℕ) := letI : Enc ℕ := unaryEnc; inferInstance

/-- The tree of a unary list is the tree of its list of unit words. -/
theorem toV_unaryList' (L : List ℕ) :
    @Enc.toV (List ℕ) unaryListEnc L = Enc.toV (L.map uw) := toV_unaryList L

/-- Field `powMod`. -/
theorem polyT_powMod :
    @PolyT (ℕ × ℕ × ℕ) ℕ (@instEncProd ℕ (ℕ × ℕ) unaryEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc))
      unaryEnc fun p => p.1 ^ p.2.1 % (p.2.2 + 1) := by
  let _ : Enc (ℕ × ℕ × ℕ) := @instEncProd ℕ (ℕ × ℕ) unaryEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc)
  let _ : Enc ℕ := unaryEnc
  exact PolyT.of_wd powModW (fun p => (uw p.1, uw p.2.1, uw p.2.2)) (fun _ => rfl)
    (fun p => by simp only [List.length_replicate]; rfl)

/-- Field `crtBound`. -/
theorem polyT_crtBound : @PolyT ℕ ℕ unaryEnc unaryEnc ArithImpl.CRT.crtBound := by
  let _ : Enc ℕ := unaryEnc
  exact PolyT.of_wd crtBoundW uw (fun _ => rfl)
    (fun n => by simp only [List.length_replicate]; rfl)

/-- Field `clogProd`. -/
theorem polyT_clogProd :
    @PolyT (List ℕ) ℕ unaryListEnc unaryEnc fun qs => Nat.clog 2 qs.prod := by
  let _ : Enc (List ℕ) := unaryListEnc
  let _ : Enc ℕ := unaryEnc
  refine PolyT.of_wd clogProdW (fun qs => qs.map uw)
    (fun qs => congrArg TM.code (toV_unaryList' qs).symm) (fun qs => ?_)
  simp only [prodW, List.map_map, Function.comp_def, List.length_replicate, List.map_id']
  rfl

/-- Field `rankCount`. -/
theorem polyT_rankCount :
    @PolyT (List ℕ) ℕ unaryListEnc unaryEnc
      fun qs => 2 ^ ArithImpl.reconBits qs / qs.prod := by
  let _ : Enc (List ℕ) := unaryListEnc
  let _ : Enc ℕ := unaryEnc
  refine PolyT.of_wd rankCountW (fun qs => qs.map uw)
    (fun qs => congrArg TM.code (toV_unaryList' qs).symm) (fun qs => ?_)
  simp only [prodW, List.map_map, Function.comp_def, List.length_replicate, List.map_id']
  rfl

/-- Field `mulProdBit`. -/
theorem polyT_mulProdBit :
    @PolyT (List ℕ × ℕ × ℕ) Bool
      (@instEncProd _ _ unaryListEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc)) _
      fun p => (p.2.1 * p.1.prod).testBit p.2.2 := by
  let _ : Enc (List ℕ × ℕ × ℕ) :=
    @instEncProd _ _ unaryListEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc)
  refine PolyT.of_wd mulProdBitW (fun p => (p.1.map uw, uw p.2.1, uw p.2.2)) (fun p => ?_)
    (fun p => by simp [prodW, Function.comp_def])
  simp only [wd]
  congr 1
  exact congrArg₂ TM.V.cons (toV_unaryList' p.1).symm rfl

/-- Field `mulProdLt`. -/
theorem polyT_mulProdLt :
    @PolyT (List ℕ × ℕ) Bool (@instEncProd _ _ unaryListEnc unaryEnc) _
      fun p => decide (p.2 * p.1.prod < 2 ^ ArithImpl.reconBits p.1) := by
  let _ : Enc (List ℕ × ℕ) := @instEncProd _ _ unaryListEnc unaryEnc
  refine PolyT.of_wd mulProdLtW (fun p => (p.1.map uw, uw p.2)) (fun p => ?_)
    (fun p => by simp [prodW, Function.comp_def])
  simp only [wd]
  congr 1
  exact congrArg₂ TM.V.cons (toV_unaryList' p.1).symm rfl

/-- Field `crtMulBit`. -/
theorem polyT_crtMulBit :
    @PolyT (List ℕ × ℕ × ℕ × ℕ) Bool
      (@instEncProd _ _ unaryListEnc
        (@instEncProd ℕ _ unaryEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc))) _
      fun p => (ArithImpl.CRT.crtMul p.1 p.2.1 p.2.2.1).testBit p.2.2.2 := by
  let _ : Enc (List ℕ × ℕ × ℕ × ℕ) := @instEncProd _ _ unaryListEnc
    (@instEncProd ℕ _ unaryEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc))
  refine PolyT.of_wd crtMulBitW (fun p => (p.1.map uw, uw p.2.1, uw p.2.2.1, uw p.2.2.2))
    (fun p => ?_) (fun p => by simp [Function.comp_def])
  simp only [wd]
  congr 1
  exact congrArg₂ TM.V.cons (toV_unaryList' p.1).symm rfl

/-- Field `mulPredProdBit`. -/
theorem polyT_mulPredProdBit :
    @PolyT (List ℕ × ℕ × ℕ) Bool
      (@instEncProd _ _ unaryListEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc)) _
      fun p => (p.2.1 * (p.1.prod - 1)).testBit p.2.2 := by
  let _ : Enc (List ℕ × ℕ × ℕ) :=
    @instEncProd _ _ unaryListEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc)
  refine PolyT.of_wd mulPredProdBitW (fun p => (p.1.map uw, uw p.2.1, uw p.2.2)) (fun p => ?_)
    (fun p => by simp [prodW, Function.comp_def])
  simp only [wd]
  congr 1
  exact congrArg₂ TM.V.cons (toV_unaryList' p.1).symm rfl

/-- Field `reconSumBit`. -/
theorem polyT_reconSumBit :
    @PolyT (List ℕ × ℕ × ℕ × ℕ) Bool
      (@instEncProd _ _ unaryListEnc
        (@instEncProd ℕ _ unaryEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc))) _
      fun p => (((p.1.drop (p.1.length - p.2.2.1)).map fun x =>
        ArithImpl.CRT.crtMul p.1 x (2 ^ p.2.1 % (x - 1 + 1))).sum % p.1.prod).testBit
          p.2.2.2 := by
  let _ : Enc (List ℕ × ℕ × ℕ × ℕ) := @instEncProd _ _ unaryListEnc
    (@instEncProd ℕ _ unaryEnc (@instEncProd ℕ ℕ unaryEnc unaryEnc))
  refine PolyT.of_wd reconSumBitW (fun p => (p.1.map uw, uw p.2.1, uw p.2.2.1, uw p.2.2.2))
    (fun p => ?_) (fun p => ?_)
  · simp only [wd]
    congr 1
    exact congrArg₂ TM.V.cons (toV_unaryList' p.1).symm rfl
  · simp [prodW, Function.comp_def, ← List.map_drop]

/-- **The machine model has the data of the Chinese remainder representation.** Not a global
instance, as `Bridge.formulaModel` (a `theorem`: the class is a `Prop`). -/
@[blueprint "uni:bridge-crt-data"
  (statement := /-- The bridge model has the data of the Chinese remainder representation: the
    modular power $(g,k,q)\mapsto g^k\bmod(q+1)$, the bound $P(N)$, and for a basis with
    product $Q$ the numbers $\lceil\log_2Q\rceil$, $\lfloor2^{n_{\mathbf q}}/Q\rfloor$, the
    comparisons $iQ<2^{n_{\mathbf q}}$, the binary digits of $iQ$, of $m(Q-1)$ and of $w_q(k)$,
    and the binary digits of the partial sums
    $\bigl(\sum_{x}w_x(2^k\bmod x)\bigr)\bmod Q$ over the last $j$ moduli are polynomial-time
    in it (numbers in unary; internally in binary). -/)]
theorem crtData : @ArithImpl.PolyTimeCRTData formulaModel.toPolyTimeModel where
  powMod := polyT_powMod
  crtBound := polyT_crtBound
  clogProd := polyT_clogProd
  rankCount := polyT_rankCount
  mulProdBit := polyT_mulProdBit
  mulProdLt := polyT_mulProdLt
  crtMulBit := polyT_crtMulBit
  mulPredProdBit := polyT_mulPredProdBit
  reconSumBit := polyT_reconSumBit

end Bridge

end TC0SubExp
