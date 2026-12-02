import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsModCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Tactic.BitSeqLemmas
import TC0SubExp.ArithImpl.ProdMulLawDefs

/-!
# Certificates of the operations of the iterated product (stage U3, part O, group `u3oe`)

`fun_prop` lemmas, in the compositional form, for the definitions of
`TC0SubExp/ArithImpl/ProdDefs.lean`, `ProdLawDefs.lean`, `ProdMulLawDefs.lean` and
`CRTDefs.lean` that return a formula, a bit sequence, a list, a sequent, a number or an
interface, and for the hypotheses and conclusions of the laws of these files.

## The number-theoretic data

The basis `qs` of the Chinese remainder representation is a list of small numbers (in unary),
a datum of the generators. The quantities computed from it are of two kinds.

* **Computed in the interface** from smaller data: the primes `crtPrimes N` (from the bound
  `crtBound N`, by a primality test), the generator `primRoot q`, the tables `expTab`, `dlog`,
  `expTable`, `dlogTable` (from the modular power), the horizon `reconBits qs` (from
  `Nat.clog 2 qs.prod`), the size parameter `reconParam qs`, the computed residues `crtZero`,
  `crtLogSum`, `crtRes` of a list of factors in unary.
* **Data** (`PolyTimeCRTData`): what needs a fold (an iterated product) or a number that is
  exponential in the size and so has no code in unary. The modular power `g ^ k mod q` of
  unary numbers; the bound `crtBound N` (a comparison of `2 ^ N` with a primorial); for a
  basis `qs` with product `Q` (exponential): `Nat.clog 2 Q`, the number of ranks
  `2 ^ reconBits qs / Q`, the binary digits of the multiples `i * Q`, the comparisons
  `i * Q < 2 ^ reconBits qs`, the binary digits of the multiples `crtMul qs q k` of the
  coefficients, of the multiples `m * (Q - 1)` and of the partial sums modulo `Q` of the
  reconstruction at a shift `2 ^ k`. Each is a polynomial-time function on a machine; none
  is computable in the interface, which has no recursion whose step reads the value of the
  recursive call.

Not certified: `crtMod`, `crtCoeff`, `crtMul`, `crtSumOf`, `crtRecon`, `crtProdWith`,
`crtProd`, `crtProdInt`, `bitTally` as unary numbers (their values are exponential, or they
are used in the semantics only), the template `prodTemplate` (its type depends on the datum),
and the conclusion of `reconShiftLaw` (the binary digits of `crtRecon qs d` for a family `d`).
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

/-! ### The data of the Chinese remainder representation -/

/-- The number-theoretic quantities that the generators of the iterated product read and that
the interface cannot compute: each is a polynomial-time function on a machine, but needs an
iterated product (a fold) or is an exponential number (given by its binary digits). -/
@[blueprint "uni:poly-time-crt-data"
  (statement := /-- The \emph{data of the Chinese remainder representation} in a model of
    polynomial-time computation: the modular power $(g,k,q)\mapsto g^k\bmod q$ and the bound
    $N\mapsto P(N)$ of the standard basis (all numbers in unary); and for a basis
    $\mathbf q$ (a list in unary) with product $Q$ and horizon $n_{\mathbf q}$: the numbers
    $\lceil\log_2Q\rceil$ and $\lfloor2^{n_{\mathbf q}}/Q\rfloor$, the binary digits of the
    multiples $iQ$, of $m(Q-1)$ and of the multiples $w_q(k)$ of the coefficients, the
    comparisons $iQ<2^{n_{\mathbf q}}$, and the binary digits of the partial sums
    $\bigl(\sum_{x}w_x(2^k\bmod x)\bigr)\bmod Q$ over the last $j$ moduli $x$ of the basis
    are polynomial-time. -/)]
class PolyTimeCRTData [PolyTimeModel] : Prop where
  /-- The modular power `g ^ k mod (q + 1)` of unary numbers (modulo a successor: at the
  modulus `0` the value `g ^ k` is exponential in the input). -/
  powMod : PolyTime fun p : ℕ × ℕ × ℕ => p.1 ^ p.2.1 % (p.2.2 + 1)
  /-- The bound `P(N)` of the standard basis. -/
  crtBound : PolyTime CRT.crtBound
  /-- The number of bits `⌈log₂ Q⌉` of the product of a basis. -/
  clogProd : PolyTime fun qs : List ℕ => Nat.clog 2 qs.prod
  /-- The number of ranks `2 ^ reconBits qs / Q` of the reduction modulo `Q`. -/
  rankCount : PolyTime fun qs : List ℕ => 2 ^ reconBits qs / qs.prod
  /-- The binary digits of the multiples `i * Q` of the product of a basis. -/
  mulProdBit : PolyTime fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2
  /-- The comparison `i * Q < 2 ^ reconBits qs`. -/
  mulProdLt : PolyTime fun p : List ℕ × ℕ => decide (p.2 * p.1.prod < 2 ^ reconBits p.1)
  /-- The binary digits of the multiples `crtMul qs q k` of the coefficients. -/
  crtMulBit : PolyTime fun p : List ℕ × ℕ × ℕ × ℕ =>
    (CRT.crtMul p.1 p.2.1 p.2.2.1).testBit p.2.2.2
  /-- The binary digits of the multiples `m * (Q - 1)` of the predecessor of the product `Q`
  of a basis (all `0` when `Q ≤ 1`). -/
  mulPredProdBit : PolyTime fun p : List ℕ × ℕ × ℕ => (p.2.1 * (p.1.prod - 1)).testBit p.2.2
  /-- The binary digits of the partial sums modulo `Q` of the reconstruction at the shift
  `2 ^ k`: over the last `j` moduli `x` of the basis, the summands `crtMul qs x (2 ^ k mod x)`
  (the modulus read as `x - 1 + 1`). Arguments `(qs, k, j, position)`. -/
  reconSumBit : PolyTime fun p : List ℕ × ℕ × ℕ × ℕ =>
    (((p.1.drop (p.1.length - p.2.2.1)).map fun x =>
      CRT.crtMul p.1 x (2 ^ p.2.1 % (x - 1 + 1))).sum % p.1.prod).testBit p.2.2.2

/-- The modular power of two of the residues (`PolyTimeModPrims`, part `u3od`) is a special
case of the modular power. -/
instance PolyTimeCRTData.toModPrims [PolyTimeModel] [PolyTimeCRTData] : PolyTimeModPrims where
  pow2Mod := PolyTime.comp PolyTimeCRTData.powMod
    (by fun_prop : PolyTime fun p : ℕ × ℕ => (2, p.2, p.1))

/-- A list of `n` values of a function of the index, as a map over `range n`. -/
theorem OpsProdCert.ofFn_eq_map_range {β : Type} (n : ℕ) (f : ℕ → β) :
    List.ofFn (fun i : Fin n => f i) = (List.range n).map f := by
  apply List.ext_getElem <;> simp

/-- A map over a list of bit sequences, through the rows of the list. -/
theorem OpsProdCert.map_eq_rows {V γ : Type} (Xs : List (BitSeq V)) (F : BitSeq V → γ) :
    Xs.map F = (List.range (Xs.map fun X => X 0).length).map fun t =>
      F fun k => (Xs.map fun X => X k).getD t Formula.bot := by
  have h := OpsSumCert.flatMap_eq_rows Xs fun X => [F X]
  simpa only [← List.map_eq_flatMap] using h

section

variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]

/-! ### Numbers of the Chinese remainder representation -/

/-- The sum of a list of unary numbers. -/
@[fun_prop] theorem listSum_polyTime {l : α → List ℕ} (hl : PolyTime l) :
    PolyTime fun x => (l x).sum := by
  have h : PolyTime fun x => ((l x).flatMap fun n => List.range n).length := by fun_prop
  exact h.congr fun x => by simp [List.length_flatMap]

namespace CRT

/-- The modular power of unary numbers modulo a successor (a datum). -/
@[fun_prop] theorem powModSucc_polyTime [PolyTimeCRTData] {g k q : α → ℕ} (hg : PolyTime g)
    (hk : PolyTime k) (hq : PolyTime q) : PolyTime fun x => g x ^ k x % (q x + 1) :=
  PolyTime.comp (f := fun p : ℕ × ℕ × ℕ => p.1 ^ p.2.1 % (p.2.2 + 1)) PolyTimeCRTData.powMod
    (PolyTime.prodMk hg (PolyTime.prodMk hk hq))

/-- The modular power of unary numbers, for a positive modulus. -/
@[fun_prop] theorem powMod_polyTime [PolyTimeCRTData] {g k q : α → ℕ} (hq1 : ∀ x, 1 ≤ q x)
    (hg : PolyTime g) (hk : PolyTime k) (hq : PolyTime q) : PolyTime fun x => g x ^ k x % q x := by
  have h : PolyTime fun x => g x ^ k x % (q x - 1 + 1) := by fun_prop
  exact h.congr fun x => by rw [Nat.sub_add_cancel (hq1 x)]

/-- The test "`g` is a primitive root modulo `q`" (from the modular power). -/
@[fun_prop] theorem isPrimRoot_polyTime [PolyTimeCRTData] {q g : α → ℕ} (hq : PolyTime q)
    (hg : PolyTime g) : PolyTime fun x => decide (IsPrimRoot (q x) (g x)) := by
  have h : PolyTime fun x => decide (0 < g x) && decide (g x < q x) &&
      decide ((List.range (q x)).countP (fun r => decide (0 < r) &&
        decide ((List.range (q x - 1)).countP
          (fun k => decide (g x ^ k % (q x - 1 + 1) = r)) = 0)) = 0) := by
    fun_prop
  refine h.congr fun x => ?_
  rcases Nat.eq_zero_or_pos (q x) with h0 | h0
  · simp [IsPrimRoot, h0]
  rw [Nat.sub_add_cancel h0, Bool.eq_iff_iff]
  simp [IsPrimRoot, List.countP_eq_zero, and_assoc]

/-- The generator `primRoot q` (a search). -/
@[fun_prop] theorem primRoot_polyTime [PolyTimeCRTData] {q : α → ℕ} (hq : PolyTime q) :
    PolyTime fun x => primRoot (q x) := by
  have hp : PolyTime fun p : α × ℕ => decide (IsPrimRoot (q p.1) p.2) :=
    isPrimRoot_polyTime (by fun_prop) (by fun_prop)
  have h : PolyTime fun x => ((List.range (q x)).filter fun g => decide (IsPrimRoot (q x) g)).headD
      0 := PolyTime.headD (PolyTime.filter hp (by fun_prop)) (PolyTime.const 0)
  refine h.congr fun x => ?_
  rw [primRoot, ← List.head?_filter, List.headD_eq_head?_getD]

/-- The exponential table. -/
@[fun_prop] theorem expTab_polyTime [PolyTimeCRTData] {q k : α → ℕ} (hq : PolyTime q)
    (hk : PolyTime k) : PolyTime fun x => expTab (q x) (k x) := by
  have h : PolyTime fun x => bif decide (q x = 0) then (bif decide (k x = 0) then 1 else 0)
      else primRoot (q x) ^ k x % (q x - 1 + 1) := by
    fun_prop
  refine h.congr fun x => ?_
  unfold expTab
  rcases Nat.eq_zero_or_pos (q x) with h0 | h0
  · have hp : primRoot 0 = 0 := rfl
    rcases Nat.eq_zero_or_pos (k x) with hk0 | hk0
    · simp [h0, hk0]
    · simp [h0, hp, hk0.ne', zero_pow hk0.ne']
  · simp [h0.ne', Nat.sub_add_cancel h0]

/-- The logarithm table (a search over the exponential table). -/
@[fun_prop] theorem dlog_polyTime [PolyTimeCRTData] {q r : α → ℕ} (hq : PolyTime q)
    (hr : PolyTime r) : PolyTime fun x => dlog (q x) (r x) := by
  have h : PolyTime fun x => ((List.range (q x - 1)).filter fun k =>
      decide (primRoot (q x) ^ k % (q x - 1 + 1) = r x)).headD 0 := by
    fun_prop
  refine h.congr fun x => ?_
  rw [dlog, ← List.head?_filter, List.headD_eq_head?_getD]
  congr 2
  refine List.filter_congr fun k hk => ?_
  rw [List.mem_range] at hk
  rw [Nat.sub_add_cancel (by omega)]

/-- The exponential table as a list. -/
@[fun_prop] theorem expTable_polyTime [PolyTimeCRTData] {q : α → ℕ} (hq : PolyTime q) :
    PolyTime fun x => expTable (q x) := by
  have h : PolyTime fun x => (List.range (q x - 1)).map fun k =>
      primRoot (q x) ^ k % (q x - 1 + 1) := by
    fun_prop
  refine h.congr fun x => ?_
  unfold expTable
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  rw [Nat.sub_add_cancel (by omega)]

/-- The logarithm table as a list. -/
@[fun_prop] theorem dlogTable_polyTime [PolyTimeCRTData] {q : α → ℕ} (hq : PolyTime q) :
    PolyTime fun x => dlogTable (q x) := by
  unfold dlogTable
  fun_prop

/-- The bound of the standard basis (a datum). -/
@[fun_prop] theorem crtBound_polyTime [PolyTimeCRTData] {N : α → ℕ} (hN : PolyTime N) :
    PolyTime fun x => crtBound (N x) :=
  PolyTime.comp PolyTimeCRTData.crtBound hN

/-- The primality test of a unary number (by trial division). -/
@[fun_prop] theorem decide_prime_polyTime {p : α → ℕ} (hp : PolyTime p) :
    PolyTime fun x => decide (p x).Prime := by
  have h : PolyTime fun x => decide (2 ≤ p x) &&
      decide ((List.range (p x)).countP (fun m => decide (2 ≤ m) && decide (p x % m = 0)) = 0) := by
    fun_prop
  refine h.congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp only [Nat.prime_def_lt', Bool.and_eq_true, decide_eq_true_eq, List.countP_eq_zero,
    List.mem_range, Nat.dvd_iff_mod_eq_zero]
  exact and_congr_right fun _ => ⟨fun h m h2 hm hd => h m hm ⟨h2, hd⟩,
    fun h m hm hd => h m hd.1 hm hd.2⟩

/-- The standard basis for `N` bits (the primes up to the bound). -/
@[fun_prop] theorem crtPrimes_polyTime [PolyTimeCRTData] {N : α → ℕ} (hN : PolyTime N) :
    PolyTime fun x => crtPrimes (N x) := by
  have hp : PolyTime fun p : α × ℕ => decide p.2.Prime := decide_prime_polyTime (by fun_prop)
  exact PolyTime.filter hp (by fun_prop)

/-- The zero flag of a list of unary factors. -/
@[fun_prop] theorem crtZero_polyTime {q : α → ℕ} {zs : α → List ℕ} (hq : PolyTime q)
    (hzs : PolyTime zs) : PolyTime fun x => crtZero (q x) (zs x) := by
  have h : PolyTime fun x => decide (0 < (zs x).countP fun z => decide (z % q x = 0)) := by
    fun_prop
  refine h.congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [crtZero, List.countP_pos_iff]

/-- The logarithm sum of a list of unary factors. -/
@[fun_prop] theorem crtLogSum_polyTime [PolyTimeCRTData] {q : α → ℕ} {zs : α → List ℕ}
    (hq : PolyTime q) (hzs : PolyTime zs) : PolyTime fun x => crtLogSum (q x) (zs x) := by
  unfold crtLogSum
  fun_prop

/-- The computed residue of a list of unary factors. -/
@[fun_prop] theorem crtRes_polyTime [PolyTimeCRTData] {q : α → ℕ} {zs : α → List ℕ}
    (hq : PolyTime q) (hzs : PolyTime zs) : PolyTime fun x => crtRes (q x) (zs x) := by
  have h : PolyTime fun x => bif crtZero (q x) (zs x) then 0
      else expTab (q x) (crtLogSum (q x) (zs x) % (q x - 1)) := by
    fun_prop
  refine h.congr fun x => ?_
  unfold crtRes
  cases crtZero (q x) (zs x) <;> rfl

/-- The binary digits of the multiples of a coefficient (a datum). -/
@[fun_prop] theorem crtMul_testBit_polyTime [PolyTimeCRTData] {qs : α → List ℕ}
    {q k i : α → ℕ} (hqs : PolyTime qs) (hq : PolyTime q) (hk : PolyTime k) (hi : PolyTime i) :
    PolyTime fun x => (crtMul (qs x) (q x) (k x)).testBit (i x) :=
  PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ × ℕ => (crtMul p.1 p.2.1 p.2.2.1).testBit p.2.2.2)
    (g := fun x => (qs x, q x, k x, i x)) PolyTimeCRTData.crtMulBit
    (PolyTime.prodMk hqs (PolyTime.prodMk hq (PolyTime.prodMk hk hi)))

end CRT

/-- `⌈log₂ Q⌉` of the product of a basis (a datum). -/
@[fun_prop] theorem clogProd_polyTime [PolyTimeCRTData] {qs : α → List ℕ} (hqs : PolyTime qs) :
    PolyTime fun x => Nat.clog 2 (qs x).prod :=
  PolyTime.comp (f := fun qs : List ℕ => Nat.clog 2 qs.prod) PolyTimeCRTData.clogProd hqs

/-- The horizon of the reconstruction. -/
@[fun_prop] theorem reconBits_polyTime [PolyTimeCRTData] [PolyTimeNatPrims] {qs : α → List ℕ}
    (hqs : PolyTime qs) : PolyTime fun x => reconBits (qs x) := by
  unfold reconBits
  fun_prop

/-- The size parameter of a basis. -/
@[fun_prop] theorem reconParam_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    {qs : α → List ℕ} (hqs : PolyTime qs) : PolyTime fun x => reconParam (qs x) := by
  have h : PolyTime fun x => 2 ^ reconBits (qs x) / (qs x).prod :=
    PolyTime.comp PolyTimeCRTData.rankCount hqs
  unfold reconParam
  fun_prop

/-! ### Tables on indicator families -/

/-- A constant given by its binary digits, at a position. -/
@[fun_prop] theorem ofNat_polyTime_ofBits {c i : α → ℕ}
    (hc : PolyTime fun p : α × ℕ => (c p.1).testBit p.2) (hi : PolyTime i) :
    PolyTime fun x => (BitSeq.ofNat (c x) : BitSeq U) (i x) := by
  have hb : PolyTime fun x => (c x).testBit (i x) :=
    PolyTime.comp (f := fun p : α × ℕ => (c p.1).testBit p.2) (g := fun x => (x, i x)) hc
      (by fun_prop)
  have h : PolyTime fun x => bif (c x).testBit (i x) then (Formula.top : Formula U)
      else Formula.bot := PolyTime.cond hb (PolyTime.const _) (PolyTime.const _)
  refine h.congr fun x => ?_
  simp only [BitSeq.ofNat]
  cases (c x).testBit (i x) <;> rfl

/-- The selected constant of a table given by its binary digits. -/
theorem selSeq_polyTime_ofBits {k i : α → ℕ} {w : α → ℕ → ℕ} {ρ : α → ℕ → Formula U}
    (hk : PolyTime k) (hw : PolyTime fun p : α × ℕ × ℕ => (w p.1 p.2.1).testBit p.2.2)
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (hi : PolyTime i) :
    PolyTime fun x => selSeq (k x) (w x) (ρ x) (i x) := by
  have hp : PolyTime fun p : α × ℕ => (w p.1 p.2).testBit (i p.1) :=
    PolyTime.comp (f := fun p : α × ℕ × ℕ => (w p.1 p.2.1).testBit p.2.2)
      (g := fun p : α × ℕ => (p.1, p.2, i p.1)) hw (by fun_prop)
  have hl : PolyTime fun x => (List.range (k x)).filter fun r => (w x r).testBit (i x) :=
    PolyTime.filter hp (by fun_prop)
  have h : PolyTime fun x =>
      Formula.or (((List.range (k x)).filter fun r => (w x r).testBit (i x)).map (ρ x)) := by
    fun_prop
  exact h.congr fun _ => rfl

/-- "`f r ≥ a`" on an indicator family. -/
@[fun_prop] theorem geInd_polyTime {k a : α → ℕ} {f : α → ℕ → ℕ} {ρ : α → ℕ → Formula U}
    (hk : PolyTime k) (hf : PolyTime fun p : α × ℕ => f p.1 p.2)
    (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) (ha : PolyTime a) :
    PolyTime fun x => geInd (k x) (f x) (ρ x) (a x) := by
  unfold geInd
  fun_prop

/-- The product modulo `q` of two indicator families. -/
@[fun_prop] theorem mulInd_polyTime {q r : α → ℕ} {π ρ : α → ℕ → Formula U} (hq : PolyTime q)
    (hπ : PolyTime fun p : α × ℕ => π p.1 p.2) (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hr : PolyTime r) : PolyTime fun x => mulInd (q x) (π x) (ρ x) (r x) := by
  unfold mulInd
  fun_prop

/-- The shifted indicator family. -/
@[fun_prop] theorem shiftInd_polyTime {q d r : α → ℕ} {ρ : α → ℕ → Formula U}
    (hq : PolyTime q) (hd : PolyTime d) (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2)
    (hr : PolyTime r) : PolyTime fun x => shiftInd (q x) (d x) (ρ x) (r x) := by
  unfold shiftInd
  fun_prop

/-! ### The product modulo one prime -/

/-- The logarithm block of an indicator family. -/
@[fun_prop] theorem logBlock_polyTime [PolyTimeCRTData] {q : α → ℕ} {ρ : α → ℕ → Formula U}
    (hq : PolyTime q) (hρ : PolyTime fun p : α × ℕ => ρ p.1 p.2) :
    PolyTime fun x => logBlock (q x) (ρ x) := by
  unfold logBlock
  fun_prop

/-- The logarithm list of a list of indicator families, given by its rows. -/
@[fun_prop] theorem logList_polyTime [PolyTimeCRTData] {q : α → ℕ}
    {ρs : α → List (ℕ → Formula U)} (hq : PolyTime q)
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun ρ => ρ p.2) :
    PolyTime fun x => logList (q x) (ρs x) := by
  have hR : PolyTime fun p : (α × ℕ) × ℕ => ((ρs p.1.1).map fun ρ => ρ p.2).getD p.1.2 bot :=
    PolyTime.getD (PolyTime.comp (f := fun p : α × ℕ => (ρs p.1).map fun ρ => ρ p.2)
      (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) hρs (by fun_prop)) (by fun_prop)
      (PolyTime.const _)
  have hB : PolyTime fun p : α × ℕ =>
      logBlock (q p.1) fun k => ((ρs p.1).map fun ρ => ρ k).getD p.2 bot :=
    logBlock_polyTime (q := fun p : α × ℕ => q p.1) (by fun_prop) hR
  have h0 : PolyTime fun x => (ρs x).map fun ρ => ρ 0 :=
    PolyTime.comp (f := fun p : α × ℕ => (ρs p.1).map fun ρ => ρ p.2) (g := fun x => (x, 0))
      hρs (by fun_prop)
  have h : PolyTime fun x => (List.range ((ρs x).map fun ρ => ρ 0).length).flatMap fun t =>
      logBlock (q x) fun k => ((ρs x).map fun ρ => ρ k).getD t Formula.bot :=
    PolyTime.flatMap hB (by fun_prop)
  exact h.congr fun x => (OpsSumCert.flatMap_eq_rows (ρs x) (logBlock (q x))).symm

/-- The zero flag of a list of indicator families, given by its rows. -/
@[fun_prop] theorem zeroFlag_polyTime {ρs : α → List (ℕ → Formula U)}
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun ρ => ρ p.2) :
    PolyTime fun x => zeroFlag (ρs x) := by
  exact PolyTime.formulaOr (PolyTime.comp (f := fun p : α × ℕ => (ρs p.1).map fun ρ => ρ p.2)
    (g := fun x => (x, 0)) hρs (by fun_prop))

/-- The residue of the product modulo `q`. -/
@[fun_prop] theorem prodRes_polyTime [PolyTimeCRTData] {q r : α → ℕ}
    {ρs : α → List (ℕ → Formula U)} (hq : PolyTime q)
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun ρ => ρ p.2) (hr : PolyTime r) :
    PolyTime fun x => prodRes (q x) (ρs x) (r x) := by
  unfold prodRes
  fun_prop

/-! ### Reconstruction -/

/-- The reconstruction sum, at a position. -/
@[fun_prop] theorem reconSum_polyTime [PolyTimeCRTData] [PolyTimeNatPrims] {qs : α → List ℕ}
    {ρ : α → ℕ → ℕ → Formula U} {i : α → ℕ} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) (hi : PolyTime i) :
    PolyTime fun x => reconSum (qs x) (ρ x) (i x) := by
  have hw : PolyTime fun p : ((α × ℕ) × ℕ) × ℕ × ℕ =>
      (CRT.crtMul (qs p.1.1.1) p.1.2 p.2.1).testBit p.2.2 := by
    fun_prop
  have hρ' : PolyTime fun p : ((α × ℕ) × ℕ) × ℕ => ρ p.1.1.1 p.1.2 p.2 :=
    PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
      (g := fun p : ((α × ℕ) × ℕ) × ℕ => (p.1.1.1, p.1.2, p.2)) hρ (by fun_prop)
  have hsel : PolyTime fun r : (α × ℕ) × ℕ =>
      selSeq r.2 (CRT.crtMul (qs r.1.1) r.2) (ρ r.1.1 r.2) r.1.2 :=
    selSeq_polyTime_ofBits (k := fun r : (α × ℕ) × ℕ => r.2)
      (w := fun r : (α × ℕ) × ℕ => CRT.crtMul (qs r.1.1) r.2) (by fun_prop) hw hρ'
      (by fun_prop)
  have hrows : PolyTime fun p : α × ℕ =>
      (qs p.1).map fun q => selSeq q (CRT.crtMul (qs p.1) q) (ρ p.1 q) p.2 :=
    PolyTime.map hsel (by fun_prop)
  have hrows' : PolyTime fun p : α × ℕ =>
      ((qs p.1).map fun q => selSeq q (CRT.crtMul (qs p.1) q) (ρ p.1 q)).map fun X => X p.2 :=
    hrows.congr fun p => by simp only [List.map_map, Function.comp_def]
  exact usumB_polyTime (by fun_prop) (by fun_prop) hrows' hi

/-- The comparison `geC` with a constant given by its binary digits and by the comparison of
the constant with `2 ^ n`. -/
theorem geC_polyTime_ofBits {c n : α → ℕ} {X : α → BitSeq U}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hc : PolyTime fun p : α × ℕ => (c p.1).testBit p.2)
    (hlt : PolyTime fun x => decide (c x < 2 ^ n x)) (hn : PolyTime n) :
    PolyTime fun x => geC (X x) (c x) (n x) := by
  have hc' : PolyTime fun r : (α × ℕ) × ℕ => (c r.1.1).testBit r.2 :=
    PolyTime.comp (f := fun p : α × ℕ => (c p.1).testBit p.2)
      (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) hc (by fun_prop)
  have hY : PolyTime fun p : α × ℕ => (BitSeq.ofNat (c p.1) : BitSeq U) p.2 :=
    ofNat_polyTime_ofBits (c := fun p : α × ℕ => c p.1) hc' (by fun_prop)
  have h : PolyTime fun x => if c x < 2 ^ n x then neg (ult (X x) (BitSeq.ofNat (c x)) (n x))
      else Formula.bot :=
    PolyTime.ite hlt (PolyTime.neg (ult_polyTime hX hY hn)) (PolyTime.const _)
  exact h.congr fun _ => rfl

/-- The reduction modulo a constant `Q` that is given by data (the number of ranks, the binary
digits of the multiples of `Q` and their comparison with `2 ^ n`), at a position. -/
theorem umodC_polyTime_ofBits {Q n j : α → ℕ} {X : α → BitSeq U} (hn : PolyTime n)
    (hR : PolyTime fun x => 2 ^ n x / Q x)
    (hQb : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
    (hQl : PolyTime fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1))
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hj : PolyTime j) :
    PolyTime fun x => umodC (Q x) (n x) (X x) (j x) := by
  have hb : ∀ {e : ℕ}, PolyTime fun r : (α × ℕ) × ℕ => ((r.1.2 + e) * Q r.1.1).testBit r.2 :=
    fun {e} => PolyTime.comp (f := fun p : α × ℕ × ℕ => (p.2.1 * Q p.1).testBit p.2.2)
      (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.1.2 + e, r.2)) hQb (by fun_prop)
  have hl : ∀ {e : ℕ}, PolyTime fun p : α × ℕ => decide ((p.2 + e) * Q p.1 < 2 ^ n p.1) :=
    fun {e} => PolyTime.comp (f := fun p : α × ℕ => decide (p.2 * Q p.1 < 2 ^ n p.1))
      (g := fun p : α × ℕ => (p.1, p.2 + e)) hQl (by fun_prop)
  have hX' : PolyTime fun r : (α × ℕ) × ℕ => X r.1.1 r.2 :=
    PolyTime.comp (f := fun p : α × ℕ => X p.1 p.2) (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2))
      hX (by fun_prop)
  have hn' : PolyTime fun p : α × ℕ => n p.1 := by fun_prop
  have g0 := geC_polyTime_ofBits (X := fun p : α × ℕ => X p.1)
    (c := fun p : α × ℕ => (p.2 + 0) * Q p.1) hX' hb hl hn'
  have g1 := geC_polyTime_ofBits (X := fun p : α × ℕ => X p.1)
    (c := fun p : α × ℕ => (p.2 + 1) * Q p.1) hX' hb hl hn'
  have hY : PolyTime fun r : (α × ℕ) × ℕ => (BitSeq.ofNat ((r.1.2 + 0) * Q r.1.1) : BitSeq U) r.2 :=
    ofNat_polyTime_ofBits (c := fun r : (α × ℕ) × ℕ => (r.1.2 + 0) * Q r.1.1)
      (PolyTime.comp (f := fun r : (α × ℕ) × ℕ => ((r.1.2 + 0) * Q r.1.1).testBit r.2)
        (g := fun s : ((α × ℕ) × ℕ) × ℕ => (s.1.1, s.2)) hb (by fun_prop)) (by fun_prop)
  have hu : PolyTime fun p : α × ℕ => usub (X p.1) (BitSeq.ofNat ((p.2 + 0) * Q p.1)) (j p.1) :=
    usub_polyTime hX' hY (by fun_prop)
  have hf : PolyTime fun p : α × ℕ => Formula.and [Formula.and
      [geC (X p.1) ((p.2 + 0) * Q p.1) (n p.1), neg (geC (X p.1) ((p.2 + 1) * Q p.1) (n p.1))],
      usub (X p.1) (BitSeq.ofNat ((p.2 + 0) * Q p.1)) (j p.1)] := by
    fun_prop
  have h : PolyTime fun x => if j x < n x then Formula.or ((List.range (2 ^ n x / Q x + 1)).map
      fun i => Formula.and [Formula.and [geC (X x) ((i + 0) * Q x) (n x),
        neg (geC (X x) ((i + 1) * Q x) (n x))], usub (X x) (BitSeq.ofNat ((i + 0) * Q x)) (j x)])
      else Formula.bot :=
    PolyTime.ite (by fun_prop) (PolyTime.formulaOr (PolyTime.map hf (by fun_prop)))
      (PolyTime.const _)
  refine h.congr fun x => ?_
  simp only [umodC, rankIs, Nat.add_zero]

/-- The reduction of a bit sequence modulo the product of a basis at its horizon. -/
@[fun_prop] theorem umodC_prod_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    {qs : α → List ℕ} {X : α → BitSeq U} {j : α → ℕ} (hqs : PolyTime qs)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hj : PolyTime j) :
    PolyTime fun x => umodC (qs x).prod (reconBits (qs x)) (X x) (j x) := by
  refine umodC_polyTime_ofBits (by fun_prop)
    (PolyTime.comp (f := fun qs : List ℕ => 2 ^ reconBits qs / qs.prod)
      PolyTimeCRTData.rankCount hqs) ?_ ?_ hX hj
  · exact PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2)
      (g := fun p : α × ℕ × ℕ => (qs p.1, p.2.1, p.2.2)) PolyTimeCRTData.mulProdBit
      (by fun_prop)
  · exact PolyTime.comp (f := fun p : List ℕ × ℕ => decide (p.2 * p.1.prod < 2 ^ reconBits p.1))
      (g := fun p : α × ℕ => (qs p.1, p.2)) PolyTimeCRTData.mulProdLt (by fun_prop)

/-- The Chinese-remainder reconstruction, at a position. -/
@[fun_prop] theorem reconSeq_polyTime [PolyTimeCRTData] [PolyTimeNatPrims] {qs : α → List ℕ}
    {ρ : α → ℕ → ℕ → Formula U} {i : α → ℕ} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) (hi : PolyTime i) :
    PolyTime fun x => reconSeq (qs x) (ρ x) (i x) := by
  have hS : PolyTime fun p : α × ℕ => reconSum (qs p.1) (ρ p.1) p.2 :=
    reconSum_polyTime (by fun_prop)
      (PolyTime.comp (f := fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
        (g := fun r : (α × ℕ) × ℕ × ℕ => (r.1.1, r.2.1, r.2.2)) hρ (by fun_prop)) (by fun_prop)
  exact umodC_prod_polyTime hqs hS hi

omit [PolyTimeLawModel] [HasCode U] in
/-- A selection reads its family only below its range. -/
theorem selSeq_congr_lt {k : ℕ} {w : ℕ → ℕ} {ρ ρ' : ℕ → Formula U}
    (h : ∀ r < k, ρ r = ρ' r) : selSeq k w ρ = selSeq k w ρ' := by
  funext i
  unfold selSeq
  congr 1
  refine List.map_congr_left fun r hr => ?_
  simp only [List.mem_filter, List.mem_range] at hr
  exact h r hr.1

omit [PolyTimeLawModel] [HasCode U] in
/-- The reconstruction reads the family of a modulus `q` only at residues `r < q`, so the
modulus may be read as `q - 1 + 1` there (no hypothesis on the basis). -/
theorem reconSeq_pos (qs : List ℕ) (ρ : ℕ → ℕ → Formula U) :
    reconSeq qs ρ = reconSeq qs fun q => ρ (q - 1 + 1) := by
  unfold reconSeq reconSum
  congr 2
  refine List.map_congr_left fun q _ => selSeq_congr_lt fun r hr => ?_
  change ρ q r = ρ (q - 1 + 1) r
  rw [Nat.sub_add_cancel (by omega)]

/-- The reconstruction, certified from the family at positive moduli only. -/
theorem reconSeq_polyTime_pos [PolyTimeCRTData] [PolyTimeNatPrims] {qs : α → List ℕ}
    {ρ : α → ℕ → ℕ → Formula U} {i : α → ℕ} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 (p.2.1 - 1 + 1) p.2.2) (hi : PolyTime i) :
    PolyTime fun x => reconSeq (qs x) (ρ x) (i x) :=
  (reconSeq_polyTime (ρ := fun x q => ρ x (q - 1 + 1)) hqs hρ hi).congr fun x => by
    rw [← reconSeq_pos]

/-! ### The iterated product -/

/-- The residue indicators of a list of bit sequences given by its rows. -/
@[fun_prop] theorem resIs_map_polyTime [PolyTimeCRTData] {q W r : α → ℕ}
    {Zs : α → List (BitSeq U)} (hq1 : ∀ x, 1 ≤ q x) (hq : PolyTime q) (hW : PolyTime W)
    (hr : PolyTime r)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) :
    PolyTime fun x => (Zs x).map fun Z => resIs (q x) Z (W x) (r x) := by
  have hX : PolyTime fun u : (α × ℕ) × ℕ => ((Zs u.1.1).map fun X => X u.2).getD u.1.2 bot :=
    PolyTime.getD (PolyTime.comp (f := fun p : α × ℕ => (Zs p.1).map fun X => X p.2)
      (g := fun u : (α × ℕ) × ℕ => (u.1.1, u.2)) hZs (by fun_prop)) (by fun_prop)
      (PolyTime.const _)
  have hf : PolyTime fun s : α × ℕ =>
      resIs (q s.1) (fun k => ((Zs s.1).map fun X => X k).getD s.2 bot) (W s.1) (r s.1) :=
    OpsModCert.resIs_polyTime (q := fun s : α × ℕ => q s.1) (fun s => hq1 s.1) (by fun_prop) hX
      (by fun_prop) (by fun_prop)
  have h0 : PolyTime fun x => (Zs x).map fun X => X 0 :=
    PolyTime.comp (f := fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (g := fun x => (x, 0))
      hZs (by fun_prop)
  have h : PolyTime fun x => (List.range ((Zs x).map fun X => X 0).length).map fun t =>
      resIs (q x) (fun k => ((Zs x).map fun X => X k).getD t bot) (W x) (r x) :=
    PolyTime.map hf (by fun_prop)
  exact h.congr fun x => (OpsProdCert.map_eq_rows (Zs x) fun Z => resIs (q x) Z (W x) (r x)).symm

/-- The unsigned iterated product over a basis, at a position. -/
@[fun_prop] theorem prodMagW_polyTime [PolyTimeCRTData] [PolyTimeNatPrims] {qs : α → List ℕ}
    {W i : α → ℕ} {Zs : α → List (BitSeq U)} (hqs : PolyTime qs) (hW : PolyTime W)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun x => prodMagW (qs x) (W x) (Zs x) (i x) := by
  have hrows : PolyTime fun s : (α × ℕ × ℕ) × ℕ =>
      ((Zs s.1.1).map fun Z => resIs (s.1.2.1 - 1 + 1) Z (W s.1.1)).map fun ρ => ρ s.2 := by
    refine (resIs_map_polyTime (q := fun s : (α × ℕ × ℕ) × ℕ => s.1.2.1 - 1 + 1)
      (W := fun s => W s.1.1) (r := fun s => s.2) (Zs := fun s => Zs s.1.1) (fun _ => by omega)
      (by fun_prop)
      (by fun_prop) (by fun_prop) (PolyTime.comp (f := fun p : α × ℕ => (Zs p.1).map
        fun X => X p.2) (g := fun u : ((α × ℕ × ℕ) × ℕ) × ℕ => (u.1.1.1, u.2)) hZs
        (by fun_prop))).congr fun s => ?_
    simp only [List.map_map, Function.comp_def]
  have hρ : PolyTime fun p : α × ℕ × ℕ =>
      prodRes (p.2.1 - 1 + 1) ((Zs p.1).map fun Z => resIs (p.2.1 - 1 + 1) Z (W p.1)) p.2.2 :=
    prodRes_polyTime (q := fun p : α × ℕ × ℕ => p.2.1 - 1 + 1) (by fun_prop) hrows (by fun_prop)
  exact reconSeq_polyTime_pos (ρ := fun x q => prodRes q ((Zs x).map fun Z => resIs q Z (W x)))
    hqs hρ hi

/-- The sequents "no factor has a bit in `[B, N)`". -/
@[fun_prop] theorem prodFacHyps_polyTime {Zs : α → List (BitSeq U)} {B N : α → ℕ}
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hB : PolyTime B)
    (hN : PolyTime N) : PolyTime fun x => prodFacHyps (Zs x) (B x) (N x) := by
  have hX : PolyTime fun u : (α × ℕ) × ℕ => ((Zs u.1.1).map fun X => X u.2).getD u.1.2 bot :=
    PolyTime.getD (PolyTime.comp (f := fun p : α × ℕ => (Zs p.1).map fun X => X p.2)
      (g := fun u : (α × ℕ) × ℕ => (u.1.1, u.2)) hZs (by fun_prop)) (by fun_prop)
      (PolyTime.const _)
  have hf : PolyTime fun s : α × ℕ =>
      BitSeq.zeroSeqs (fun k => ((Zs s.1).map fun X => X k).getD s.2 bot) (B s.1) (N s.1) :=
    zeroSeqs_polyTime hX (by fun_prop) (by fun_prop)
  have h0 : PolyTime fun x => (Zs x).map fun X => X 0 :=
    PolyTime.comp (f := fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (g := fun x => (x, 0))
      hZs (by fun_prop)
  have h : PolyTime fun x => (List.range ((Zs x).map fun X => X 0).length).flatMap fun t =>
      BitSeq.zeroSeqs (fun k => ((Zs x).map fun X => X k).getD t bot) (B x) (N x) :=
    PolyTime.flatMap hf (by fun_prop)
  exact h.congr fun x => (OpsSumCert.flatMap_eq_rows (Zs x) fun Y =>
    BitSeq.zeroSeqs Y (B x) (N x)).symm

section Signed

variable {m B : α → ℕ} {xs : (ξ : α) → Fin (m ξ) → Interface U (B ξ)}

/-- The magnitudes of the factors, in reverse order, by rows. -/
@[fun_prop] theorem magList_polyTime {i : α → ℕ}
    (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) (hi : PolyTime i) :
    PolyTime fun ξ => (magList (xs ξ)).map fun X => X (i ξ) := by
  have hf : PolyTime fun p : α × List (Formula U) => p.2.getD (i p.1) bot := by fun_prop
  have h : PolyTime fun ξ => ((List.ofFn fun t => (xs ξ t).mags).map fun l =>
      l.getD (i ξ) bot).reverse := PolyTime.reverse (PolyTime.map hf hxs_mags)
  refine h.congr fun ξ => ?_
  simp only [magList, List.map_reverse, List.map_ofFn, Function.comp_def]
  congr 2
  funext t
  simp only [magSeq, Interface.mags, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> simp_all

/-- The sign bits of the factors, in reverse order. -/
@[fun_prop] theorem signList_polyTime
    (hxs_sign : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign) :
    PolyTime fun ξ => signList (xs ξ) := by
  unfold signList
  fun_prop

/-- The sign bit of the signed iterated product. -/
@[fun_prop] theorem prodI_sign_polyTime [PolyTimeCRTData] [PolyTimeNatPrims] (hm : PolyTime m)
    (hB : PolyTime B) (hxs_sign : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).sign)
    (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) :
    PolyTime fun ξ => (prodI (xs ξ)).sign := by
  have hZs : PolyTime fun p : α × ℕ => (magList (xs p.1)).map fun X => X p.2 :=
    magList_polyTime (m := fun p : α × ℕ => m p.1) (B := fun p => B p.1) (xs := fun p => xs p.1)
      (PolyTime.comp (f := fun ξ => List.ofFn fun t => (xs ξ t).mags) hxs_mags (by fun_prop))
      (by fun_prop)
  have hP : PolyTime fun p : α × ℕ =>
      prodMagW (CRT.crtPrimes (m p.1 * B p.1 + 1)) (B p.1) (magList (xs p.1)) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (PolyTime.comp (f := fun p : α × ℕ => (magList (xs p.1)).map fun X => X p.2)
        (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) hZs (by fun_prop)) (by fun_prop)
  have hL : PolyTime fun ξ => (List.range (m ξ * B ξ + 1)).map fun i =>
      prodMagW (CRT.crtPrimes (m ξ * B ξ + 1)) (B ξ) (magList (xs ξ)) i :=
    PolyTime.map hP (by fun_prop)
  have h : PolyTime fun ξ => Formula.and [tallyBit (signList (xs ξ)) 0, Formula.or
      ((List.range (m ξ * B ξ + 1)).map fun i =>
        prodMagW (CRT.crtPrimes (m ξ * B ξ + 1)) (B ξ) (magList (xs ξ)) i)] := by
    fun_prop
  refine h.congr fun ξ => ?_
  simp only [prodI, OpsProdCert.ofFn_eq_map_range]

/-- The magnitude bits of the signed iterated product. -/
@[fun_prop] theorem prodI_mags_polyTime [PolyTimeCRTData] [PolyTimeNatPrims] (hm : PolyTime m)
    (hB : PolyTime B) (hxs_mags : PolyTime fun ξ => List.ofFn fun t => (xs ξ t).mags) :
    PolyTime fun ξ => (prodI (xs ξ)).mags := by
  have hZs : PolyTime fun p : α × ℕ => (magList (xs p.1)).map fun X => X p.2 :=
    magList_polyTime (m := fun p : α × ℕ => m p.1) (B := fun p => B p.1) (xs := fun p => xs p.1)
      (PolyTime.comp (f := fun ξ => List.ofFn fun t => (xs ξ t).mags) hxs_mags (by fun_prop))
      (by fun_prop)
  have hP : PolyTime fun p : α × ℕ =>
      prodMagW (CRT.crtPrimes (m p.1 * B p.1 + 1)) (B p.1) (magList (xs p.1)) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (PolyTime.comp (f := fun p : α × ℕ => (magList (xs p.1)).map fun X => X p.2)
        (g := fun r : (α × ℕ) × ℕ => (r.1.1, r.2)) hZs (by fun_prop)) (by fun_prop)
  have hL : PolyTime fun ξ => (List.range (m ξ * B ξ + 1)).map fun i =>
      prodMagW (CRT.crtPrimes (m ξ * B ξ + 1)) (B ξ) (magList (xs ξ)) i :=
    PolyTime.map hP (by fun_prop)
  refine hL.congr fun ξ => ?_
  simp only [prodI, Interface.mags, OpsProdCert.ofFn_eq_map_range]

end Signed

/-! ### The laws of the iterated product: hypotheses and conclusions -/

/-- The rows of a list of bit sequences, reindexed by a function of the input. -/
theorem OpsProdCert.rows_comp {β : Type} [HasCode β] {L : α → List (BitSeq U)} {g : β → α}
    (hL : PolyTime fun p : α × ℕ => (L p.1).map fun X => X p.2) (hg : PolyTime g) :
    PolyTime fun p : β × ℕ => (L (g p.1)).map fun X => X p.2 :=
  PolyTime.comp (f := fun p : α × ℕ => (L p.1).map fun X => X p.2)
    (g := fun p : β × ℕ => (g p.1, p.2)) hL (by fun_prop)

/-- The bits of a bit sequence, reindexed by a function of the input. -/
theorem OpsProdCert.bits_comp {β : Type} [HasCode β] {X : α → BitSeq U} {g : β → α}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hg : PolyTime g) :
    PolyTime fun p : β × ℕ => X (g p.1) p.2 :=
  PolyTime.comp (f := fun p : α × ℕ => X p.1 p.2) (g := fun p : β × ℕ => (g p.1, p.2)) hX
    (by fun_prop)

/-- The rows of a list of bit sequences with one more first element. -/
theorem OpsProdCert.rows_cons {X : α → BitSeq U} {L : α → List (BitSeq U)}
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hL : PolyTime fun p : α × ℕ => (L p.1).map fun X => X p.2) :
    PolyTime fun p : α × ℕ => (X p.1 :: L p.1).map fun Y => Y p.2 :=
  (PolyTime.cons hX hL).congr fun _ => by simp

/-- The rows of the empty list of bit sequences. -/
theorem OpsProdCert.rows_nil {β : Type} [HasCode β] :
    PolyTime fun p : β × ℕ => ([] : List (BitSeq U)).map fun Y => Y p.2 :=
  (PolyTime.const []).congr fun _ => by simp

/-- The rows of the empty list of bit sequences, at a position. -/
@[fun_prop] theorem OpsProdCert.rows_nil_polyTime {i : α → ℕ} :
    PolyTime fun x => ([] : List (BitSeq U)).map fun Y => Y (i x) :=
  (PolyTime.const []).congr fun _ => by simp

/-- The rows of a list of bit sequences with one more first element, at a position. -/
@[fun_prop] theorem OpsProdCert.rows_cons_polyTime {X : α → BitSeq U} {L : α → List (BitSeq U)}
    {i : α → ℕ} (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hL : PolyTime fun p : α × ℕ => (L p.1).map fun X => X p.2) (hi : PolyTime i) :
    PolyTime fun x => (X x :: L x).map fun Y => Y (i x) :=
  PolyTime.comp (f := fun p : α × ℕ => (X p.1 :: L p.1).map fun Y => Y p.2)
    (g := fun x => (x, i x)) (OpsProdCert.rows_cons hX hL) (by fun_prop)

/-- The length of a list of bit sequences given by its rows. -/
@[fun_prop] theorem OpsProdCert.rows_length_polyTime {L : α → List (BitSeq U)}
    (hL : PolyTime fun p : α × ℕ => (L p.1).map fun X => X p.2) :
    PolyTime fun x => (L x).length :=
  (PolyTime.length (PolyTime.comp (f := fun p : α × ℕ => (L p.1).map fun X => X p.2)
    (g := fun x => (x, 0)) hL (by fun_prop))).congr fun _ => by simp

/-- The binary digits of the product of a basis (a datum: the multiple `1 * Q`). -/
@[fun_prop] theorem prod_testBit_polyTime [PolyTimeCRTData] {qs : α → List ℕ} {i : α → ℕ}
    (hqs : PolyTime qs) (hi : PolyTime i) : PolyTime fun x => (qs x).prod.testBit (i x) :=
  (PolyTime.comp (f := fun p : List ℕ × ℕ × ℕ => (p.2.1 * p.1.prod).testBit p.2.2)
    (g := fun x => (qs x, 1, i x)) PolyTimeCRTData.mulProdBit (by fun_prop)).congr
    fun _ => by simp



section Laws

variable {q r b K B N W W' a a' n : α → ℕ} {qs qs' : α → List ℕ}
  {ρ₁ : α → ℕ → Formula U} {ρs : α → List (ℕ → Formula U)} {ρ : α → ℕ → ℕ → Formula U}
  {X Y Z : α → BitSeq U} {Zs : α → List (BitSeq U)}

/-- A list that is empty at the modulus `0` (a list over `range q`), certified from its form at
the positive modulus `q - 1 + 1`: no hypothesis on `q`. -/
theorem list_polyTime_of_pos {β : Type} [HasCode β] {f g : α → List β} (hq : PolyTime q)
    (h : PolyTime g) (h0 : ∀ x, q x = 0 → f x = []) (hg : ∀ x, 1 ≤ q x → f x = g x) :
    PolyTime f := by
  have h' : PolyTime fun x => bif decide (q x = 0) then [] else g x := by fun_prop
  refine h'.congr fun x => ?_
  rcases Nat.eq_zero_or_pos (q x) with hx | hx
  · simp [hx, h0 x hx]
  · simp [hx.ne', hg x hx]

/-- The hypotheses of `prodResNilLaw`. -/
theorem prodResNilLaw_hyps_polyTime :
    PolyTime fun x => (prodResNilLaw U (q x)).hyps := by
  bitseq_cert [prodResNilLaw]

/-- The conclusion of `prodResNilLaw`. -/
theorem prodResNilLaw_concl_polyTime [PolyTimeCRTData] (hq : PolyTime q) :
    PolyTime fun x => (prodResNilLaw U (q x)).concl := by
  bitseq_cert [prodResNilLaw]

/-- The hypotheses of `prodResOneHotLaw`. -/
theorem prodResOneHotLaw_hyps_polyTime :
    PolyTime fun x => (prodResOneHotLaw (q x) (ρs x)).hyps := by
  bitseq_cert [prodResOneHotLaw]

/-- The conclusion of `prodResOneHotLaw`. -/
theorem prodResOneHotLaw_concl_polyTime [PolyTimeCRTData] (hq : PolyTime q)
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun ρ => ρ p.2) :
    PolyTime fun x => (prodResOneHotLaw (q x) (ρs x)).concl := by
  have h := prodRes_polyTime (q := fun p : α × ℕ => q p.1) (ρs := fun p => ρs p.1)
    (r := fun p => p.2) (by fun_prop) (OpsProdCert.rows_comp hρs (by fun_prop)) (by fun_prop)
  exact LawCalcIndCert.oneHotSeqs_polyTime h hq

/-- The hypotheses of `prodResConsLaw`. -/
theorem prodResConsLaw_hyps_polyTime (hq : PolyTime q)
    (hρ₁ : PolyTime fun p : α × ℕ => ρ₁ p.1 p.2) :
    PolyTime fun x => (prodResConsLaw (q x) (ρ₁ x) (ρs x)).hyps := by
  bitseq_cert [prodResConsLaw]

/-- The conclusion of `prodResConsLaw`. -/
theorem prodResConsLaw_concl_polyTime [PolyTimeCRTData] (hq : PolyTime q)
    (hρ₁ : PolyTime fun p : α × ℕ => ρ₁ p.1 p.2)
    (hρs : PolyTime fun p : α × ℕ => (ρs p.1).map fun ρ => ρ p.2) :
    PolyTime fun x => (prodResConsLaw (q x) (ρ₁ x) (ρs x)).concl := by
  have h1 := prodRes_polyTime (q := fun p : α × ℕ => q p.1) (ρs := fun p => ρ₁ p.1 :: ρs p.1)
    (r := fun p => p.2) (by fun_prop) (OpsProdCert.rows_cons (X := fun p : α × ℕ => ρ₁ p.1)
      (L := fun p => ρs p.1) (OpsProdCert.bits_comp (g := fun p : α × ℕ => p.1) hρ₁ (by fun_prop))
      (OpsProdCert.rows_comp (g := fun p : α × ℕ => p.1) hρs (by fun_prop)))
    (by fun_prop)
  have h2 := prodRes_polyTime (q := fun p : (α × ℕ) × ℕ => q p.1.1) (ρs := fun p => ρs p.1.1)
    (r := fun p => p.2) (by fun_prop)
    (OpsProdCert.rows_comp (g := fun p : (α × ℕ) × ℕ => p.1.1) hρs (by fun_prop)) (by fun_prop)
  have h3 := mulInd_polyTime (q := fun p : α × ℕ => q p.1) (r := fun p => p.2)
    (π := fun p : α × ℕ => prodRes (q p.1) (ρs p.1)) (ρ := fun p : α × ℕ => ρ₁ p.1) (by fun_prop) h2
    (OpsProdCert.bits_comp (g := fun p : α × ℕ => p.1) hρ₁ (by fun_prop)) (by fun_prop)
  simp only [prodResConsLaw]
  exact PolyTime.flatMap (by fun_prop) (by fun_prop)

/-- The hypotheses of `reconResLaw`. -/
theorem reconResLaw_hyps_polyTime (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) :
    PolyTime fun x => (reconResLaw (qs x) (ρ x) (q x)).hyps := by
  bitseq_cert [reconResLaw]

/-- The conclusion of `reconResLaw`. -/
theorem reconResLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2)
    (hq : PolyTime q) : PolyTime fun x => (reconResLaw (qs x) (ρ x) (q x)).concl := by
  simp only [reconResLaw]
  refine OpsModCert.flatMap_range_pos_polyTime (F := fun x q r =>
    Formula.iffSeqs (resIs q (reconSeq (qs x) (ρ x)) (reconBits (qs x)) r) (ρ x q r)) ?_
  fun_prop (disch := cert_disch)

/-- The hypotheses of `reconShiftLaw` (its conclusion is not certified: it reads the binary
digits of the reconstruction `crtRecon qs d` of a family `d`, which are not data). -/
theorem reconShiftLaw_hyps_polyTime {d : α → ℕ → ℕ} (hqs : PolyTime qs)
    (hρ : PolyTime fun p : α × ℕ × ℕ => ρ p.1 p.2.1 p.2.2) :
    PolyTime fun x => (reconShiftLaw (qs x) (ρ x) (d x)).hyps := by
  bitseq_cert [reconShiftLaw]

/-- The hypotheses of `reconUniqueLaw`. -/
theorem reconUniqueLaw_hyps_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun x => (reconUniqueLaw (qs x) (X x)).hyps := by
  have hQ : PolyTime fun p : α × ℕ => (BitSeq.ofNat (qs p.1).prod : BitSeq U) p.2 :=
    ofNat_polyTime_ofBits (c := fun p : α × ℕ => (qs p.1).prod) (by fun_prop) (by fun_prop)
  simp only [reconUniqueLaw]
  fun_prop

/-- The conclusion of `reconUniqueLaw`. -/
theorem reconUniqueLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hX : PolyTime fun p : α × ℕ => X p.1 p.2) :
    PolyTime fun x => (reconUniqueLaw (qs x) (X x)).concl := by
  have hS : PolyTime fun p : α × ℕ =>
      reconSeq (qs p.1) (fun q => resIs q (X p.1) (Nat.clog 2 (qs p.1).prod)) p.2 :=
    reconSeq_polyTime_pos (qs := fun p : α × ℕ => qs p.1) (i := fun p : α × ℕ => p.2)
      (ρ := fun p q => resIs q (X p.1) (Nat.clog 2 (qs p.1).prod)) (by fun_prop)
      (OpsModCert.resIs_polyTime (q := fun p : (α × ℕ) × ℕ × ℕ => p.2.1 - 1 + 1)
        (X := fun p => X p.1.1)
        (fun _ => by omega) (by fun_prop) (PolyTime.comp (f := fun p : α × ℕ => X p.1 p.2)
          (g := fun u : ((α × ℕ) × ℕ × ℕ) × ℕ => (u.1.1.1, u.2)) hX (by fun_prop))
        (by fun_prop) (by fun_prop)) (by fun_prop)
  simp only [reconUniqueLaw]
  exact eqSeqs_polyTime hS hX (by fun_prop)

/-- The hypotheses of `resMulLaw`. -/
theorem resMulLaw_hyps_polyTime (hX : PolyTime fun p : α × ℕ => X p.1 p.2)
    (hY : PolyTime fun p : α × ℕ => Y p.1 p.2) (hK : PolyTime K) (ha : PolyTime a)
    (ha' : PolyTime a') (hn : PolyTime n) :
    PolyTime fun x => (resMulLaw (q x) (b x) (K x) (X x) (Y x) (a x) (a' x) (n x)).hyps := by
  bitseq_cert [resMulLaw]

/-- The conclusion of `resMulLaw` at a positive modulus. -/
theorem resMulLaw_concl_polyTime_pos [PolyTimeCRTData] [PolyTimeNatPrims]
    (hq1 : ∀ x, 1 ≤ q x) (hq : PolyTime q) (hb : PolyTime b) (h2b : PolyTime fun x => 2 ^ b x)
    (hK : PolyTime K)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun x => (resMulLaw (q x) (b x) (K x) (X x) (Y x) (a x) (a' x) (n x)).concl := by
  have hres : ∀ {Y : α → BitSeq U} {w : α → ℕ}, (PolyTime fun p : α × ℕ => Y p.1 p.2) →
      PolyTime w → PolyTime fun p : α × ℕ => resIs (q p.1) (Y p.1) (w p.1) p.2 :=
    fun hY hw => OpsModCert.resIs_polyTime (q := fun p : α × ℕ => q p.1)
      (X := fun p : α × ℕ => _) (fun p => hq1 p.1) (by fun_prop) (OpsMulCert.bits_reindex hY)
      (by fun_prop) (by fun_prop)
  have hU := OpsMulCert.umulB_bits hb h2b hK hX hY
  have h1 := hres hX hK
  have h2 := hres hY hn
  have h3 := hres (Y := fun x => umulB (b x) (K x) (X x) (Y x)) hU hn
  have hseq : PolyTime fun p : (α × ℕ) × ℕ =>
      [resIs (q p.1.1) (X p.1.1) (K p.1.1) p.1.2, resIs (q p.1.1) (Y p.1.1) (n p.1.1) p.2] ⟹
        [resIs (q p.1.1) (umulB (b p.1.1) (K p.1.1) (X p.1.1) (Y p.1.1)) (n p.1.1)
          (p.1.2 * p.2 % q p.1.1)] := by
    have g1 := h1.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2)) (by fun_prop)
    have g2 := h2.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop)
    have g3 := h3.comp (g := fun p : (α × ℕ) × ℕ => (p.1.1, p.1.2 * p.2 % q p.1.1))
      (by fun_prop)
    fun_prop
  simp only [resMulLaw]
  exact PolyTime.flatMap (PolyTime.map hseq (by fun_prop)) (by fun_prop)

/-- The conclusion of `resMulLaw` (relative to the power `2 ^ b` of the block length). -/
theorem resMulLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hq : PolyTime q) (hb : PolyTime b) (h2b : PolyTime fun x => 2 ^ b x) (hK : PolyTime K)
    (hX : PolyTime fun p : α × ℕ => X p.1 p.2) (hY : PolyTime fun p : α × ℕ => Y p.1 p.2)
    (hn : PolyTime n) :
    PolyTime fun x => (resMulLaw (q x) (b x) (K x) (X x) (Y x) (a x) (a' x) (n x)).concl :=
  list_polyTime_of_pos hq (resMulLaw_concl_polyTime_pos (q := fun x => q x - 1 + 1)
      (fun _ => by omega) (by fun_prop) hb h2b hK hX hY hn)
    (fun x h0 => by simp [resMulLaw, h0]) (fun x h1 => by rw [Nat.sub_add_cancel h1])

/-- The hypotheses of `prodMagNilLaw`. -/
theorem prodMagNilLaw_hyps_polyTime :
    PolyTime fun x => (prodMagNilLaw U (qs x) (W x)).hyps := by
  bitseq_cert [prodMagNilLaw]

/-- The conclusion of `prodMagNilLaw`. -/
theorem prodMagNilLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hW : PolyTime W) :
    PolyTime fun x => (prodMagNilLaw U (qs x) (W x)).concl := by
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) ([] : List (BitSeq U)) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) OpsProdCert.rows_nil (by fun_prop)
  have h1 : PolyTime fun p : α × ℕ => (BitSeq.ofNat 1 : BitSeq U) p.2 := by fun_prop
  simp only [prodMagNilLaw]
  exact eqSeqs_polyTime hP h1 (by fun_prop)

/-- The hypotheses of `prodMagResLaw`. -/
theorem prodMagResLaw_hyps_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hW : PolyTime W) (hB : PolyTime B)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hN : PolyTime N) :
    PolyTime fun x =>
      (prodMagResLaw (qs x) (W x) (b x) (K x) (B x) (Z x) (Zs x) (N x) (q x)).hyps := by
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  simp only [prodMagResLaw]
  fun_prop

/-- The conclusion of `prodMagResLaw` at a positive modulus. -/
theorem prodMagResLaw_concl_polyTime_pos [PolyTimeCRTData] [PolyTimeNatPrims]
    (hq1 : ∀ x, 1 ≤ q x) (hqs : PolyTime qs) (hW : PolyTime W) (hb : PolyTime b)
    (h2b : PolyTime fun x => 2 ^ b x)
    (hK : PolyTime K) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hq : PolyTime q) :
    PolyTime fun x =>
      (prodMagResLaw (qs x) (W x) (b x) (K x) (B x) (Z x) (Zs x) (N x) (q x)).concl := by
  have hres : ∀ {Y : α → BitSeq U} {w : α → ℕ}, (PolyTime fun p : α × ℕ => Y p.1 p.2) →
      PolyTime w → PolyTime fun p : α × ℕ => resIs (q p.1) (Y p.1) (w p.1) p.2 :=
    fun hY hw => OpsModCert.resIs_polyTime (q := fun p : α × ℕ => q p.1)
      (X := fun p : α × ℕ => _) (fun p => hq1 p.1) (by fun_prop) (OpsMulCert.bits_reindex hY)
      (by fun_prop) (by fun_prop)
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  have hPc : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Z p.1 :: Zs p.1) p.2 :=
    prodMagW_polyTime (Zs := fun p : α × ℕ => Z p.1 :: Zs p.1) (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun x => Z x :: Zs x) (OpsProdCert.rows_cons hZ hZs)
        (by fun_prop)) (by fun_prop)
  have hU := OpsMulCert.umulB_bits (X := fun x => prodMagW (qs x) (W x) (Zs x)) hb h2b hK hP
    hZ
  have h1 := hres (Y := fun x => umulB (b x) (K x) (prodMagW (qs x) (W x) (Zs x)) (Z x)) hU
    (w := fun x => Nat.clog 2 (qs x).prod) (by fun_prop)
  have hrows : PolyTime fun s : (α × ℕ) × ℕ =>
      ((Z s.1.1 :: Zs s.1.1).map fun Y => resIs (q s.1.1) Y (W s.1.1)).map fun ρ => ρ s.2 := by
    refine (resIs_map_polyTime (q := fun s : (α × ℕ) × ℕ => q s.1.1)
      (W := fun s => W s.1.1) (r := fun s => s.2) (Zs := fun s => Z s.1.1 :: Zs s.1.1)
      (fun s => hq1 s.1.1) (by fun_prop) (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp
        (L := fun x => Z x :: Zs x) (g := fun s : (α × ℕ) × ℕ => s.1.1)
        (OpsProdCert.rows_cons hZ hZs) (by fun_prop))).congr
      fun s => ?_
    simp only [List.map_map, Function.comp_def]
  have h2 := prodRes_polyTime (q := fun p : α × ℕ => q p.1)
    (ρs := fun p => (Z p.1 :: Zs p.1).map fun Y => resIs (q p.1) Y (W p.1)) (r := fun p => p.2)
    (by fun_prop) hrows (by fun_prop)
  simp only [prodMagResLaw]
  exact PolyTime.flatMap (by fun_prop) (by fun_prop)

/-- The conclusion of `prodMagResLaw` (relative to the power `2 ^ b` of the block length). -/
theorem prodMagResLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hW : PolyTime W) (hb : PolyTime b) (h2b : PolyTime fun x => 2 ^ b x)
    (hK : PolyTime K) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hq : PolyTime q) :
    PolyTime fun x =>
      (prodMagResLaw (qs x) (W x) (b x) (K x) (B x) (Z x) (Zs x) (N x) (q x)).concl :=
  list_polyTime_of_pos hq (prodMagResLaw_concl_polyTime_pos (q := fun x => q x - 1 + 1)
      (fun _ => by omega) hqs hW hb h2b hK hZ hZs (by fun_prop))
    (fun x h0 => by simp [prodMagResLaw, h0]) (fun x h1 => by rw [Nat.sub_add_cancel h1])

/-- The hypotheses of `prodMagStepLaw`. -/
theorem prodMagStepLaw_hyps_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hW : PolyTime W) (hB : PolyTime B)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hN : PolyTime N) :
    PolyTime fun x =>
      (prodMagStepLaw (qs x) (W x) (b x) (K x) (B x) (Z x) (Zs x) (N x)).hyps := by
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  simp only [prodMagStepLaw]
  fun_prop

/-- The conclusion of `prodMagStepLaw` (relative to the power `2 ^ b` of the block length). -/
theorem prodMagStepLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hW : PolyTime W) (hb : PolyTime b) (h2b : PolyTime fun x => 2 ^ b x)
    (hK : PolyTime K) (hB : PolyTime B) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) :
    PolyTime fun x =>
      (prodMagStepLaw (qs x) (W x) (b x) (K x) (B x) (Z x) (Zs x) (N x)).concl := by
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  have hPc : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Z p.1 :: Zs p.1) p.2 :=
    prodMagW_polyTime (Zs := fun p : α × ℕ => Z p.1 :: Zs p.1) (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun x => Z x :: Zs x) (OpsProdCert.rows_cons hZ hZs)
        (by fun_prop)) (by fun_prop)
  have hU := OpsMulCert.umulB_bits (X := fun x => prodMagW (qs x) (W x) (Zs x)) hb h2b hK hP
    hZ
  simp only [prodMagStepLaw]
  exact PolyTime.append (eqSeqs_polyTime hPc hU (by fun_prop))
    (zeroSeqs_polyTime hPc (by fun_prop) (by fun_prop))

/-- The hypotheses of `prodMagHighLaw`. -/
theorem prodMagHighLaw_hyps_polyTime
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hB : PolyTime B)
    (hN : PolyTime N) :
    PolyTime fun x => (prodMagHighLaw (qs x) (W x) (B x) (Zs x) (N x)).hyps := by
  simp only [prodMagHighLaw]
  fun_prop

/-- The conclusion of `prodMagHighLaw`. -/
theorem prodMagHighLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hW : PolyTime W) (hB : PolyTime B)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) :
    PolyTime fun x => (prodMagHighLaw (qs x) (W x) (B x) (Zs x) (N x)).concl := by
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  simp only [prodMagHighLaw]
  fun_prop

/-- The hypotheses of `prodMagSuccLaw`. -/
theorem prodMagSuccLaw_hyps_polyTime (hB : PolyTime B)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hN : PolyTime N) :
    PolyTime fun x =>
      (prodMagSuccLaw (qs x) (W x) (b x) (K x) (B x) (Z x) (Zs x) (N x)).hyps := by
  simp only [prodMagSuccLaw]
  exact prodFacHyps_polyTime (OpsProdCert.rows_cons hZ hZs) hB hN

/-- The conclusion of `prodMagSuccLaw` (relative to the power `2 ^ b` of the block length). -/
theorem prodMagSuccLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hW : PolyTime W) (hb : PolyTime b) (h2b : PolyTime fun x => 2 ^ b x)
    (hK : PolyTime K) (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) :
    PolyTime fun x =>
      (prodMagSuccLaw (qs x) (W x) (b x) (K x) (B x) (Z x) (Zs x) (N x)).concl := by
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  have hPc : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Z p.1 :: Zs p.1) p.2 :=
    prodMagW_polyTime (Zs := fun p : α × ℕ => Z p.1 :: Zs p.1) (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun x => Z x :: Zs x) (OpsProdCert.rows_cons hZ hZs)
        (by fun_prop)) (by fun_prop)
  have hU := OpsMulCert.umulB_bits (X := fun x => prodMagW (qs x) (W x) (Zs x)) hb h2b hK hP
    hZ
  simp only [prodMagSuccLaw]
  exact eqSeqs_polyTime hPc hU (by fun_prop)

/-- The hypotheses of `prodMagBasisLaw`. -/
theorem prodMagBasisLaw_hyps_polyTime
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hB : PolyTime B)
    (hN : PolyTime N) :
    PolyTime fun x => (prodMagBasisLaw (qs x) (qs' x) (W x) (B x) (Zs x) (N x)).hyps := by
  simp only [prodMagBasisLaw]
  fun_prop

/-- The conclusion of `prodMagBasisLaw`. -/
theorem prodMagBasisLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hqs' : PolyTime qs') (hW : PolyTime W)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) :
    PolyTime fun x => (prodMagBasisLaw (qs x) (qs' x) (W x) (B x) (Zs x) (N x)).concl := by
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  have hP' : PolyTime fun p : α × ℕ => prodMagW (qs' p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  simp only [prodMagBasisLaw]
  exact eqSeqs_polyTime hP hP' (by fun_prop)

/-- The hypotheses of `prodMagWidthLaw`. -/
theorem prodMagWidthLaw_hyps_polyTime
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hW : PolyTime W)
    (hW' : PolyTime W') : PolyTime fun x => (prodMagWidthLaw (qs x) (W x) (W' x) (Zs x)).hyps := by
  simp only [prodMagWidthLaw]
  fun_prop

/-- The conclusion of `prodMagWidthLaw`. -/
theorem prodMagWidthLaw_concl_polyTime [PolyTimeCRTData] [PolyTimeNatPrims]
    (hqs : PolyTime qs) (hW : PolyTime W) (hW' : PolyTime W')
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) :
    PolyTime fun x => (prodMagWidthLaw (qs x) (W x) (W' x) (Zs x)).concl := by
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  have hP' : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W' p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs (by fun_prop))
      (by fun_prop)
  simp only [prodMagWidthLaw]
  exact eqSeqs_polyTime hP' hP (by fun_prop)

variable {A p' p nz s o' o : α → Formula U} {As : α → List (Formula U)}

/-- The hypotheses of `parityConsLaw`. -/
theorem parityConsLaw_hyps_polyTime :
    PolyTime fun x => (parityConsLaw (A x) (As x)).hyps := by
  bitseq_cert [parityConsLaw]

/-- The conclusion of `parityConsLaw`. -/
theorem parityConsLaw_concl_polyTime [PolyTimeNatPrims] (hA : PolyTime A)
    (hAs : PolyTime As) : PolyTime fun x => (parityConsLaw (A x) (As x)).concl := by
  bitseq_cert [parityConsLaw]

/-- The hypotheses of `prodSignLaw`. -/
theorem prodSignLaw_hyps_polyTime (hp' : PolyTime p') (hp : PolyTime p)
    (hnz : PolyTime nz) (hs : PolyTime s) (ho' : PolyTime o') (ho : PolyTime o) :
    PolyTime fun x => (prodSignLaw (p' x) (p x) (nz x) (s x) (o' x) (o x)).hyps := by
  bitseq_cert [prodSignLaw]

/-- The conclusion of `prodSignLaw`. -/
theorem prodSignLaw_concl_polyTime (hp' : PolyTime p') (hp : PolyTime p)
    (hnz : PolyTime nz) (hs : PolyTime s) (ho' : PolyTime o') (ho : PolyTime o) :
    PolyTime fun x => (prodSignLaw (p' x) (p x) (nz x) (s x) (o' x) (o x)).concl := by
  bitseq_cert [prodSignLaw]

/-- The hypotheses of `mulNzLeftLaw`. -/
theorem mulNzLeftLaw_hyps_polyTime {x y : (ξ : α) → Interface U (B ξ)} :
    PolyTime fun ξ => (mulNzLeftLaw (x ξ) (y ξ)).hyps := by
  bitseq_cert [mulNzLeftLaw]

/-- The conclusion of `mulNzLeftLaw`. -/
theorem mulNzLeftLaw_concl_polyTime [PolyTimeNatPrims]
    {x y : (ξ : α) → Interface U (B ξ)} (hB : PolyTime B)
    (hx_mags : PolyTime fun ξ => (x ξ).mags) (hy_mags : PolyTime fun ξ => (y ξ).mags) :
    PolyTime fun ξ => (mulNzLeftLaw (x ξ) (y ξ)).concl := by
  simp only [mulNzLeftLaw]
  fun_prop

end Laws

end

end ArithImpl

end TC0SubExp
