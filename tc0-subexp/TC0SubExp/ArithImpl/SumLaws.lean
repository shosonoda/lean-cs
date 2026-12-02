import TC0SubExp.ArithImpl.SumLawsUnsigned
import TC0SubExp.ArithImpl.Parts

/-!
# The iterated-addition package (the signed layer and the assembly)

Theorem module, third of three (`SumLawsCount` ← `SumLawsUnsigned` ← `SumLaws`): the three
derivability fields of `SumPackage` for the template `sumTemplate`, and the package
`sumPackage : SumPackage` assembled from them, from `addPackage` and from the proved fields
I0, I1 (`TC0SubExp.ArithImpl.SumSem`).

* **Proved here**: the three laws of the package are *valid* (`sumLaws_valid`: consequences of
  I1 alone, by the sanity module); `sumRepLaw_derivable` (the sum represents its difference
  pair at every horizon) and the three statements `sumCanLaw_derivable`,
  `sumPaddingLaw_derivable`, `sumSuccLaw_derivable`, as compositions of the laws of
  `TC0SubExp.ArithImpl.SumLawsUnsigned` and of the engines of `TC0SubExp.ArithImpl.AddLaws`
  (no induction occurs in this file); `sumLaws_derivable` (one constant for the three laws,
  the size bound and the constant of the addition package); the assembly `sumPackage`.
* **Auxiliary lemmas** of kind (ii), proved: the size functions `sumRepSize`, `sumSuccSize`
  (polynomially bounded, registered for `poly_bdd`), the bounds `sumRep_bounded_usumB`,
  `sumRep_bounded_of_mem_posList`, `sumRep_bounded_usumB_posList`, `sumSucc_size_depth_sumI`,
  `sumSucc_bounded_posPart`, `sumSucc_bounded_usumB_posList`, `sumSucc_bounded_posPart_sumI`,
  the number of hypotheses `sumRep_length_usumHighLaw_hyps`, and the inequalities
  `sumRep_high_horizon_le`, `sumPad_width_le`.
* The mirror images for the negative parts (`sumRep_bounded_of_mem_negList`,
  `sumRep_bounded_usumB_negList`, `sumSucc_bounded_negPart`, `sumSucc_bounded_usumB_negList`,
  `sumSucc_bounded_negPart_sumI`) and the inequalities `sumSucc_cons_horizon_le`,
  `sumSucc_block_horizon_le`, `sumSucc_width_le` (these eight were left as holes with
  `-- HINT:` comments and filled by the fill pipeline). Of
  `TC0SubExp.ArithImpl.SumLawsUnsigned` (windows, the unsigned iterated sum) this file uses
  `usumConsLaw_derivable`, `usumBlockLaw_derivable` and `usumHighLaw_derivable`. The module has
  no `sorry`.

Every law is tested for validity on all assignments for small parameters in
`TC0SubExp.ArithImpl.SumTest`.

## Form of the statements

`sumRepLaw_derivable` has the form of the laws of the signed layer of addition (interfaces of
size `≤ M` and depth `≤ e`, depth `e + 50`, size `c · ((n + m + B + 1)(M + 1))^c`); the three
laws of the package have the depth `sumD₀ = 100` and the sizes `c (m + B)^c`, `c (m + B')^c`,
`c (m + 1 + B)^c` of `SumPackage`.

## The route to the three laws of the package

`T := ArithTemplates.ofAddSum addTemplate sumTemplate`. For interfaces `xs`,
`T.sumOf xs = sumI xs = normI P N W` (`sumOf_eq_sumI`), with the unsigned sums `P`, `N` of the
positive and of the negative parts and the exact width `W = B + ⌈log₂ (m+1)⌉`. As for
addition, every equational law is one equivalence of difference pairs, given to the engine
`normI_eq_normI_derivesEach` of `TC0SubExp.ArithImpl.AddLaws` (two normal forms whose pairs
are equivalent and vanish above the widths are equal bit by bit; depth `e + 48`). What
iterated addition adds (`TC0SubExp.ArithImpl.SumLawsUnsigned`):

1. the **unsigned recurrence** `usumConsLaw` (`usum_b (X :: Xs) ≡ₙ usum_b Xs + X`): the
   counting law `tallyAddLaw` window by window (`winCatConsLaw`, `uaddSplitLaw`), then the
   interchange law of addition;
2. **independence of the block length** `usumBlockLaw` (the block length of the template
   depends on `m`): an unrolled induction over the numbers, from 1;
3. the **magnitude bound** `usumHighLaw` (the output width is exact): an unrolled induction
   over the numbers, from 1 and from laws of addition only (`uaddComplLaw`,
   `uaddHighCancelLaw`, `ofNatAddLaw`).

Then `sumRepLaw` (the sum represents its difference pair at every horizon), and the three
laws: `sumCanLaw` is `normCanLaw`; `sumPaddingLaw`: both sides represent the same pair;
`sumSuccLaw`: 1, 2 and `pairAddLaw`.

## Method

That of `TC0SubExp.ArithImpl.AddLaws`. Each law is first proved in a **general form**, for
arbitrary `B`-interfaces `x_t` of size `≤ M` and depth `≤ e` over any variables, from an
arbitrary set `hyps` of hypotheses, with depth `e + K` and size `c ((k + 1)(M + 1))^c` for
every `k ≥ m + B` (one named horizon, so that the sizes are functions of `k` and `M`):

* `sumI_pair_high_derivesEach` (`K = 48`): `P`, `N` vanish from `W` on, at every horizon
  `n ≤ k` (`usumHighLaw` at the horizon `k + 3`, which hides its hypothesis `W + 3 ≤ n`; its
  hypotheses are `partsHighLaw`);
* `sumRepLaw_derivable` (`K = 48`, stated with `50`): `normRepLaw_derivable_of_le`;
* `sumI_can_derives` (`K = 31`): `normCanLaw_derivable` at `P`, `N` (depth `e + 13`);
* `sumI_pad_derivesEach` (`K = 61`): the engine at the same pair `(P, N)` and the widths
  `B' + L`, `B + L`;
* `sumI_succ_derivesEach` (`K = 80`): the engine at `(P', N')` (the sums of the `m + 1`
  inputs, depth `e + 13`) and `(u⁺ + x_m⁺, u⁻ + x_m⁻)` (depth `e + 32`), `u` the sum of the
  first `m` inputs. The equivalence of the pairs: `P' ≡ usum_{b'}(first m) + x_m⁺`
  (`usumConsLaw` for the block length `b'` of `m + 1` numbers) `≡ P + x_m⁺` (`usumBlockLaw`
  from `b'` to the block length `b` of `m` numbers; it is applied for all `m`, the two block
  lengths differ exactly when `m + 1` passes a power of two), the same for `N'`; `u`
  represents `(P, N)` (`sumRepLaw`); `pairAddLaw`; congruence.

The law of the package is the instance at the formal inputs (size `B + 1`, depth `0`), with
`T.sumOf xs = sumI xs` (`sumOf_eq_sumI`) and `T.addOf x y = addI x y` (`addOf_eq_addI`; the
addition template of `T` is `addTemplate` by definition): depths `31`, `61`, `80`, all
`≤ sumD₀ = 100`. Sizes are never written (the recipe of `TC0SubExp.ArithImpl.LawCalc`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula ArithVar PTK

/-! ### Validity of the three laws (proved) -/

@[blueprint "lem:arith-sum-correct-completion"
  (statement := /-- The addition template and the iterated-addition template together with
    the truth-table templates for multiplication and iterated multiplication are correct (they
    satisfy I1). The laws of $\mathsf{Sum}$ for these templates are the laws for the completion
    by dummy templates. -/)]
theorem correct_sumTemplate :
    (⟨addTemplate, ArithTemplates.table.mul, sumTemplate, ArithTemplates.table.prod⟩ :
      ArithTemplates).Correct where
  val_add B _ σ := val_addTemplate B σ
  isCan_add B _ σ := isCan_addTemplate B σ
  val_mul := ArithTemplates.table_correct.val_mul
  isCan_mul := ArithTemplates.table_correct.isCan_mul
  val_sum m B _ σ := val_sumTemplate m B σ
  isCan_sum m B _ σ := isCan_sumTemplate m B σ
  val_prod := ArithTemplates.table_correct.val_prod
  isCan_prod := ArithTemplates.table_correct.isCan_prod

@[blueprint "lem:arith-sum-laws-valid"
  (statement := /-- \emph{The three laws of the iterated-addition package are valid} for the
    templates $\mathsf{Add}_B$, $\mathsf{Sum}_{m,B}$, for all $m$, $B\ge1$ (and $B'\ge B$):
    canonical output, padding and the recurrence
    $\mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)$.
    (Consequences of I1.) -/)]
theorem sumLaws_valid (m : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).Valid ∧
    (∀ (B' : ℕ) (h : B ≤ B'),
      ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).Valid) ∧
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).Valid :=
  ⟨correct_sumTemplate.sumCanLaw_valid m hB,
    fun _ h => correct_sumTemplate.sumPaddingLaw_valid m h hB,
    correct_sumTemplate.sumSuccLaw_valid m hB⟩

/-! ### (ii) Bounds for the unsigned sums of the parts -/

section SumBounds

variable {V : Type u}

/-- The size bound of the bits `i < n` of the unsigned iterated sums of the parts of at most `n`
interfaces of size `≤ M`, for a block length `b` with `2 ^ b ≤ 2 n + 2`. -/
@[blueprint "aux:arithimpl-sums-sumrepsize"
  (statement := /-- $\mathrm{sumRepSize}(n,M):=12\,(\ell\,(2\ell\,(2M+2)+4)+2)\,n^2$ with
    $\ell=n(2n+1)$: the bound for the size of the bits $i<n$ of the unsigned iterated sums
    $\mathrm{usum}_b(x_t^+)$, $\mathrm{usum}_b(x_t^-)$ of the parts of at most $n$ interfaces of
    size $\le M$, for a block length $b$ with $2^b\le2n+2$. -/)]
def sumRepSize (n M : ℕ) : ℕ :=
  12 * (n * (2 * n + 1) * (2 * (n * (2 * n + 1) * (2 * M + 2)) + 4) + 2) * n ^ 2

@[blueprint "aux:arithimpl-sums-polybdd-sumrepsize"
  (statement := /-- $\mathrm{sumRepSize}$ is polynomially bounded. -/)]
theorem polyBdd_sumRepSize : PolyBdd sumRepSize := by
  unfold sumRepSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_sumRepSize)

-- GENERAL: the `BitSeq.Bounded` form of `size_usumB_le` and `depth_usumB_le` (it belongs next to
-- them, or to `SumLawsUnsigned`).
@[blueprint "aux:arithimpl-sums-bounded-usumb"
  (statement := /-- If the at most $n$ bit sequences of a list are $(n+b,M,e)$-bounded and
    $2^b\le2n+2$, then their unsigned iterated sum $\mathrm{usum}_b$ is
    $(n,\ 12\,(\ell\,(2\ell M+4)+2)\,n^2,\ e+11)$-bounded, $\ell=n(2n+1)$. -/)]
theorem sumRep_bounded_usumB {b : ℕ} {Xs : List (BitSeq V)} {n M e : ℕ}
    (hX : ∀ Y ∈ Xs, BitSeq.Bounded Y (n + b) M e) (hlen : Xs.length ≤ n)
    (hb : 2 ^ b ≤ 2 * n + 2) :
    BitSeq.Bounded (usumB b Xs) n
      (12 * (n * (2 * n + 1) * (2 * (n * (2 * n + 1) * M) + 4) + 2) * n ^ 2) (e + 11) := by
  intro i hi
  refine ⟨?_, depth_usumB_le (fun X hXs k hk => (hX X hXs k hk).2) hi⟩
  have h1 := size_usumB_le (fun X hXs k hk => (hX X hXs k hk).1) hi
  have hl : Xs.length * (2 ^ b - 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul hlen (by omega)
  have h2 : Xs.length * (2 ^ b - 1) * M ≤ n * (2 * n + 1) * M := Nat.mul_le_mul_right M hl
  have h3 : Xs.length * (2 ^ b - 1) * (2 * (Xs.length * (2 ^ b - 1) * M) + 4) ≤
      n * (2 * n + 1) * (2 * (n * (2 * n + 1) * M) + 4) := Nat.mul_le_mul hl (by omega)
  have h4 : (i + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hi 2
  exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 12 (by omega)) h4)

@[blueprint "aux:arithimpl-sums-bounded-mem-poslist"
  (statement := /-- For interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$ and
    every $n$: the members of the list of their positive parts are
    $(n,2M+2,e+2)$-bounded. -/)]
theorem sumRep_bounded_of_mem_posList {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) (n : ℕ) :
    ∀ Y ∈ posList xs, BitSeq.Bounded Y n (2 * M + 2) (e + 2) := by
  intro Y hY
  obtain ⟨t, rfl⟩ := mem_posList.1.1 hY
  exact (bounded_parts (hx t) (hxd t) n).1

-- HINT: same shape as `sumRep_bounded_of_mem_posList` above (introduce the member, write it as
-- HINT: the part of some `xs t`, finish with `bounded_parts`); here the list is `negList xs`, so
-- HINT: the second halves of the two conjunctions are used.
-- HINT: `mem_posList : (X ∈ posList xs ↔ ∃ t, posPart (xs t) = X) ∧
-- HINT:   (X ∈ negList xs ↔ ∃ t, negPart (xs t) = X)`;
-- HINT: `bounded_parts (hM : x.size ≤ M) (he : x.depth ≤ e) (n : ℕ) :
-- HINT:   BitSeq.Bounded (posPart x) n (2 * M + 2) (e + 2) ∧
-- HINT:   BitSeq.Bounded (negPart x) n (2 * M + 2) (e + 2)`.
@[blueprint "aux:arithimpl-sums-bounded-mem-neglist"
  (statement := /-- For interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$ and
    every $n$: the members of the list of their negative parts are
    $(n,2M+2,e+2)$-bounded. -/)]
theorem sumRep_bounded_of_mem_negList {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) (n : ℕ) :
    ∀ Y ∈ negList xs, BitSeq.Bounded Y n (2 * M + 2) (e + 2) := by
  intro Y hY
  obtain ⟨t, rfl⟩ := mem_posList.2.1 hY
  exact (bounded_parts (hx t) (hxd t) n).2

@[blueprint "aux:arithimpl-sums-bounded-usumb-poslist"
  (statement := /-- For $m\le n$ interfaces of size $\le M$ and depth $\le e$ and a block
    length $b$ with $2^b\le2n+2$: the unsigned iterated sum $\mathrm{usum}_b(x_t^+)$ of their
    positive parts is $(n,\mathrm{sumRepSize}(n,M),e+13)$-bounded. -/)]
theorem sumRep_bounded_usumB_posList {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) {b n : ℕ} (hm : m ≤ n)
    (hb : 2 ^ b ≤ 2 * n + 2) :
    BitSeq.Bounded (usumB b (posList xs)) n (sumRepSize n M) (e + 13) := by
  exact sumRep_bounded_usumB (sumRep_bounded_of_mem_posList hx hxd (n + b))
    ((length_posList xs).1.le.trans hm) hb

-- HINT: same shape as `sumRep_bounded_usumB_posList` above (one application of
-- HINT: `sumRep_bounded_usumB` to the bounds of the members of the list, to the length of the
-- HINT: list and to `hb`); here the list is `negList xs`: use `sumRep_bounded_of_mem_negList`
-- HINT: and the second half of `length_posList`. The size `sumRepSize n M` is, by definition,
-- HINT: the size of `sumRep_bounded_usumB` at `2 * M + 2`, and `e + 2 + 11` is `e + 13`.
-- HINT: `sumRep_bounded_usumB (hX : ∀ Y ∈ Xs, BitSeq.Bounded Y (n + b) M e)
-- HINT:   (hlen : Xs.length ≤ n) (hb : 2 ^ b ≤ 2 * n + 2) : BitSeq.Bounded (usumB b Xs) n
-- HINT:   (12 * (n * (2 * n + 1) * (2 * (n * (2 * n + 1) * M) + 4) + 2) * n ^ 2) (e + 11)`;
-- HINT: `sumRep_bounded_of_mem_negList (hx : ∀ t, (xs t).size ≤ M)
-- HINT:   (hxd : ∀ t, (xs t).depth ≤ e) (n : ℕ) :
-- HINT:   ∀ Y ∈ negList xs, BitSeq.Bounded Y n (2 * M + 2) (e + 2)`;
-- HINT: `length_posList (xs : Fin m → Interface V B) :
-- HINT:   (posList xs).length = m ∧ (negList xs).length = m`.
@[blueprint "aux:arithimpl-sums-bounded-usumb-neglist"
  (statement := /-- For $m\le n$ interfaces of size $\le M$ and depth $\le e$ and a block
    length $b$ with $2^b\le2n+2$: the unsigned iterated sum $\mathrm{usum}_b(x_t^-)$ of their
    negative parts is $(n,\mathrm{sumRepSize}(n,M),e+13)$-bounded. -/)]
theorem sumRep_bounded_usumB_negList {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) {b n : ℕ} (hm : m ≤ n)
    (hb : 2 ^ b ≤ 2 * n + 2) :
    BitSeq.Bounded (usumB b (negList xs)) n (sumRepSize n M) (e + 13) := by
  have h := sumRep_bounded_usumB (sumRep_bounded_of_mem_negList hx hxd (n + b))
    ((length_posList xs).2.le.trans hm) hb
  simpa only [sumRepSize, Nat.add_assoc] using h

-- GENERAL: the number of hypotheses of `usumHighLaw` (it belongs next to
-- `usumHighLaw_derivable` in `SumLawsUnsigned`).
@[blueprint "aux:arithimpl-sums-length-usumhigh-hyps"
  (statement := /-- The magnitude bound for a list of $m$ bit sequences at horizon $n$ has at
    most $m\,n$ hypothesis sequents. -/)]
theorem sumRep_length_usumHighLaw_hyps (b : ℕ) (Xs : List (BitSeq V)) (B n : ℕ) :
    (usumHighLaw b Xs B n).hyps.length ≤ Xs.length * n := by
  simp only [usumHighLaw]
  induction Xs with
  | nil => simp
  | cons X Xs ih =>
    rw [List.flatMap_cons, List.length_append, BitSeq.length_zeroSeqs, List.length_cons,
      Nat.succ_mul]
    omega

@[blueprint "aux:arithimpl-sums-usumhigh-concl"
  (statement := /-- The conclusions of the magnitude bound for the lists of the positive and of
    the negative parts of $m$ interfaces of width $B$ are the sequents
    $\mathrm{usum}_b(x_t^\pm)_i\Rightarrow$, $B+\lceil\log_2(m+1)\rceil\le i<n$ (the lists have
    length $m$). -/)]
theorem sumRep_usumHighLaw_concl {m B : ℕ} (xs : Fin m → Interface V B) (b n : ℕ) :
    (usumHighLaw b (posList xs) B n).concl =
        BitSeq.zeroSeqs (usumB b (posList xs)) (B + Nat.clog 2 (m + 1)) n ∧
      (usumHighLaw b (negList xs) B n).concl =
        BitSeq.zeroSeqs (usumB b (negList xs)) (B + Nat.clog 2 (m + 1)) n := by
  constructor
  · simp only [usumHighLaw, (length_posList xs).1]
  · simp only [usumHighLaw, (length_posList xs).2]

@[blueprint "aux:arithimpl-sums-high-horizon"
  (statement := /-- For $m\le k$: $k+3+m+2^{b(m)}\le4k+5$ (the base of the size of the magnitude
    bound for $m$ numbers at the horizon $k+3$; $2^{b(m)}\le2m+2$). -/)]
theorem sumRep_high_horizon_le (m k : ℕ) (hm : m ≤ k) :
    k + 3 + m + 2 ^ sumBlock m ≤ 4 * k + 5 := by
  have h := two_pow_sumBlock_le m
  omega

@[blueprint "aux:arithimpl-sums-pad-width"
  (statement := /-- For $B\le B'$ and $m+B'\le k$: the two widths
    $B'+\lceil\log_2(m+1)\rceil$ and $B+\lceil\log_2(m+1)\rceil$ of the padding law are below
    the horizon $k+1$ ($\lceil\log_2(m+1)\rceil\le m$). -/)]
theorem sumPad_width_le {m B B' k : ℕ} (h : B ≤ B') (hk : m + B' ≤ k) :
    max (B' + Nat.clog 2 (m + 1)) (B + Nat.clog 2 (m + 1)) + 1 ≤ k + 1 := by
  have hL := clog_succ_le m
  omega

end SumBounds

/-! ### The unsigned sums of the parts vanish above the width -/

@[blueprint "aux:arithimpl-sums-pair-high"
  (statement := /-- There is $c$ such that for $B$-interfaces $x_0,\dots,x_{m-1}$ of size
    $\le M$ and depth $\le e$, $W=B+\lceil\log_2(m+1)\rceil$, every horizon $n$, every
    $k\ge m+B,n$ and every $\mathcal H$: the sequents $P_i\Rightarrow$ and $N_i\Rightarrow$,
    $W\le i<n$, for the unsigned sums $P=\mathrm{usum}_b(x_t^+)$, $N=\mathrm{usum}_b(x_t^-)$
    ($b=b(m)$) of the parts are derivable from $\mathcal H$ with depth $e+48$ and size
    $c\,((k+1)(M+1))^c$. (The magnitude bound at the horizon $k+3$; its hypotheses are the laws
    of the parts.) -/)]
theorem sumI_pair_high_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ}
    (hyps : Set (Sequent V)) (xs : Fin m → Interface V B) (n k M e : ℕ), m + B ≤ k → n ≤ k →
    (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
    DerivesEach hyps (e + 48) (c * ((k + 1) * (M + 1)) ^ c)
      (BitSeq.zeroSeqs (usumB (sumBlock m) (posList xs)) (B + Nat.clog 2 (m + 1)) n ++
        BitSeq.zeroSeqs (usumB (sumBlock m) (negList xs)) (B + Nat.clog 2 (m + 1)) n) := by
  obtain ⟨c₁, h₁⟩ := partsHighLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := usumHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} hyps xs n k M e hk hn hx hxd =>
    DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- The magnitude bound is used at the horizon $k+3\ge W+3$ and with the block length
    $b=b(m)$: $1\le b$, $m\le2^b\le2m+2$. -/
    have hL := clog_succ_le m
    have hb1 := one_le_sumBlock m
    have hb2 := le_two_pow_sumBlock m
    have hlen := length_posList xs
    /-- The hypotheses of the magnitude bound: the parts of every $x_t$ vanish from $B$ on. -/
    have ph : ∀ t, DerivesEach hyps (e + 2 + 46) (c₁ * ((k + 3 + 1) * (M + 1)) ^ c₁)
        (BitSeq.zeroSeqs (posPart (xs t)) B (k + 3) ++
          BitSeq.zeroSeqs (negPart (xs t)) B (k + 3)) := fun t =>
      ((h₁ (xs t) (k + 3) M e (hx t) (hxd t)).apply_nil rfl).mono_depth
    have hp : DerivesEach hyps (e + 2 + 46) (c₁ * ((k + 3 + 1) * (M + 1)) ^ c₁)
        (usumHighLaw (sumBlock m) (posList xs) B (k + 3)).hyps := fun S hS => by
      obtain ⟨X, hX, hS⟩ := List.mem_flatMap.1 hS
      obtain ⟨t, rfl⟩ := mem_posList.1.1 hX
      exact (ph t).left S hS
    have hq : DerivesEach hyps (e + 2 + 46) (c₁ * ((k + 3 + 1) * (M + 1)) ^ c₁)
        (usumHighLaw (sumBlock m) (negList xs) B (k + 3)).hyps := fun S hS => by
      obtain ⟨X, hX, hS⟩ := List.mem_flatMap.1 hS
      obtain ⟨t, rfl⟩ := mem_posList.2.1 hX
      exact (ph t).right S hS
    /-- The magnitude bound for the two lists of parts (operands of size $\le2M+2$ and depth
    $\le e+2$; $k+3+m+2^b\le4k+5$). -/
    have zp := ((h₂ (sumBlock m) (posList xs) B (k + 3) (2 * M + 2) (e + 2) hb1
      (by rw [hlen.1]; exact hb2) (by rw [hlen.1]; omega)
      (sumRep_bounded_of_mem_posList hx hxd _)).of_le le_rfl
        (polyBound_mono (n' := 4 * k + 5)
          (by rw [hlen.1]; exact sumRep_high_horizon_le m k (by omega)) le_rfl)).apply
          (r := k * (k + 3)) le_rfl
          ((sumRep_length_usumHighLaw_hyps _ _ _ _).trans
            (Nat.mul_le_mul_right _ (by rw [hlen.1]; omega))) hp
    have zn := ((h₂ (sumBlock m) (negList xs) B (k + 3) (2 * M + 2) (e + 2) hb1
      (by rw [hlen.2]; exact hb2) (by rw [hlen.2]; omega)
      (sumRep_bounded_of_mem_negList hx hxd _)).of_le le_rfl
        (polyBound_mono (n' := 4 * k + 5)
          (by rw [hlen.2]; exact sumRep_high_horizon_le m k (by omega)) le_rfl)).apply
          (r := k * (k + 3)) le_rfl
          ((sumRep_length_usumHighLaw_hyps _ _ _ _).trans
            (Nat.mul_le_mul_right _ (by rw [hlen.2]; omega))) hq
    rw [(sumRep_usumHighLaw_concl xs _ _).1] at zp
    rw [(sumRep_usumHighLaw_concl xs _ _).2] at zn
    have fin := ((zp.zeroSeqs_mono le_rfl (by omega : n ≤ k + 3)).append
      (zn.zeroSeqs_mono le_rfl (by omega : n ≤ k + 3))).mono_depth (d' := e + 48)
    exact fin
  case hf => poly_bdd

/-! ### The signed layer: the sum represents its difference pair -/

@[blueprint "lem:arith-sum-sumrep-derivable"
  (statement := /-- \emph{The iterated sum provably represents its difference pair.} For
    $B$-interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$ and every horizon $n$:
    $\vdash u^++N\equiv_nu^-+P$ for $u=\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ is derivable with
    depth $e+50$ and size $c\,((n+m+B+1)(M+1))^c$. -/)]
theorem sumRepLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} (xs : Fin m → Interface V B)
    (n M e : ℕ), (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
      (sumRepLaw xs n).Derivable (e + 50) (c * ((n + m + B + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, h₁⟩ := sumI_pair_high_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := normRepLaw_derivable_of_le.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} xs n M e hx hxd => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $k=n+m+B$; $W=B+\lceil\log_2(m+1)\rceil\le k$. -/
    obtain ⟨k, hk⟩ : ∃ k, k = n + m + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Derivable.of_le ?core le_rfl (hc k M)
    have hL := clog_succ_le m
    have hb := two_pow_sumBlock_le m
    /-- $P=\mathrm{usum}_b(x_t^+)$ and $N=\mathrm{usum}_b(x_t^-)$ are
    $(k,\mathrm{sumRepSize}(k,M),e+13)$-bounded and vanish from $W$ on (depth $e+48$). -/
    have bP := sumRep_bounded_usumB_posList hx hxd (b := sumBlock m) (n := k) (by omega)
      (by omega)
    have bN := sumRep_bounded_usumB_negList hx hxd (b := sumBlock m) (n := k) (by omega)
      (by omega)
    have hz := h₁ {H | H ∈ (sumRepLaw xs n).hyps} xs n k M e (by omega) (by omega) hx hxd
    /-- The normal form $\mathrm{norm}_W(P,N)$ represents $(P,N)$ modulo $2^n$ (depth
    $(e+13)+28$). -/
    have rep := (h₂ _ _ (B + Nat.clog 2 (m + 1)) n k _ (e + 13) (by omega) (by omega) bP
      bN).apply (r := 2 * k) (by omega) ((length_normRepLaw_hyps _ _ _ _).trans (by omega)) hz
    have fin : (sumRepLaw xs n).Derivable (e + 50) _ := rep.mono_depth
    exact fin
  case hf => poly_bdd

/-! ### The three laws of the package -/

/-! #### Canonical output -/

@[blueprint "aux:arithimpl-sums-sumi-can"
  (statement := /-- There is $c$ such that for $B$-interfaces $x_0,\dots,x_{m-1}$ of size
    $\le M$ and depth $\le e$, every $k\ge m+B$ and every $\mathcal H$:
    $\mathrm{Can}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}))$ is derivable from $\mathcal H$ with depth
    $e+31$ and size $c\,((k+1)(M+1))^c$. -/)]
theorem sumI_can_derives : ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} (hyps : Set (Sequent V))
    (xs : Fin m → Interface V B) (k M e : ℕ), m + B ≤ k → (∀ t, (xs t).size ≤ M) →
    (∀ t, (xs t).depth ≤ e) →
    Derives hyps (e + 31) (c * ((k + 1) * (M + 1)) ^ c) (sumI xs).canSeq := by
  obtain ⟨c₁, h₁⟩ := normCanLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} hyps xs k M e hk hx hxd =>
    Derives.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- The sum is the normal form at the width $W=B+\lceil\log_2(m+1)\rceil\le k$ of the
    unsigned sums $P,N$ of the parts, which are $(k,\mathrm{sumRepSize}(k,M),e+13)$-bounded:
    `normCanLaw` at depth $(e+13)+18$. -/
    have hL := clog_succ_le m
    have hb := two_pow_sumBlock_le m
    have hW : B + Nat.clog 2 (m + 1) ≤ k := by omega
    have bP := (sumRep_bounded_usumB_posList hx hxd (b := sumBlock m) (n := k) (by omega)
      (by omega)).mono hW le_rfl le_rfl
    have bN := (sumRep_bounded_usumB_negList hx hxd (b := sumBlock m) (n := k) (by omega)
      (by omega)).mono hW le_rfl le_rfl
    have fin : Derives hyps (e + 31) _ (sumI xs).canSeq :=
      ((((h₁ _ _ (B + Nat.clog 2 (m + 1)) _ (e + 13) bP bN).of_le le_rfl
        (polyBound_mono (n' := k) hW le_rfl)).apply_nil rfl).mono_depth (d' := e + 31)).head
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-sums-sumcan-concl"
  (statement := /-- The conclusion of the law ``canonical output'' for the iterated-addition
    template is the sequent $\mathrm{Can}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}))$ for the formal
    inputs. -/)]
theorem sumCanLaw_concl (m B : ℕ) :
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).concl =
      [(sumI fun t : Fin m => (input t : Interface (ArithVar m B) B)).canSeq] := by
  rw [← sumOf_eq_sumI addTemplate]
  rfl


@[blueprint "lem:arith-sum-can-derivable"
  (statement := /-- \emph{I2 for iterated addition (canonical output).} There is $c$ such that
    for all $m$ and $B\ge1$ the law $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})\vdash
    \mathrm{Can}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}))$ for the iterated-addition template is
    derivable with depth $d_0=100$ and size $c\,(m+B)^c$. -/)]
theorem sumCanLaw_derivable : ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).Derivable sumD₀
      (c * (m + B) ^ c) := by
  obtain ⟨c₁, h₁⟩ := sumI_can_derives.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
  case main =>
    /-- All sizes are expressed in $k=m+B\ge1$. The formal inputs have size $B+1\le k+1$ and
    depth $0$: depth $31\le d_0$. -/
    obtain ⟨k, hk⟩ : ∃ k, k = m + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Derivable.of_le ?core le_rfl (hc k (by omega))
    have key := h₁ {H | H ∈ ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).hyps}
      (fun t : Fin m => (input t : Interface (ArithVar m B) B)) k (k + 1) 0 (by omega)
      (fun t => (depth_size_input t).2.le.trans (by omega)) (fun t => (depth_size_input t).1.le)
    have fin := Law.Derivable.of_concl_eq
      ((DerivesEach.single key).mono_depth (d' := sumD₀) (by decide)) (sumCanLaw_concl m B)
    exact fin
  case hg => poly_bdd

/-! #### Padding -/

@[blueprint "aux:arithimpl-sums-sumi-pad-eq"
  (statement := /-- For $B\le B'$:
    $\mathsf{Sum}_m(\mathrm{pad}_{B'}x_0,\dots,\mathrm{pad}_{B'}x_{m-1})=
    \mathrm{norm}_{B'+\lceil\log_2(m+1)\rceil}(P,N)$ as formulas, with the unsigned sums $P,N$
    of the parts of the $x_t$ (padding does not change the parts, and the block length depends
    on $m$ only). -/)]
theorem sumI_pad_eq {V : Type u} {m B B' : ℕ} (xs : Fin m → Interface V B) (h : B ≤ B') :
    sumI (fun t => (xs t).pad h) =
      normI (usumB (sumBlock m) (posList xs)) (usumB (sumBlock m) (negList xs))
        (B' + Nat.clog 2 (m + 1)) := by
  rw [sumI, (posList_pad xs h).1, (posList_pad xs h).2]

@[blueprint "aux:arithimpl-sums-sumi-pad"
  (statement := /-- There is $c$ such that for $B$-interfaces $x_0,\dots,x_{m-1}$ of size
    $\le M$ and depth $\le e$, $B\le B'$, every $k\ge m+B'$ and every $\mathcal H$: each sequent
    of $\mathsf{Sum}_m(\mathrm{pad}_{B'}x_0,\dots,\mathrm{pad}_{B'}x_{m-1})\doteq
    \mathsf{Sum}_m(x_0,\dots,x_{m-1})$ is derivable from $\mathcal H$ with depth $e+61$ and size
    $c\,((k+1)(M+1))^c$. -/)]
theorem sumI_pad_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ} (hyps : Set (Sequent V))
    (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ), m + B' ≤ k →
    (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
    DerivesEach hyps (e + 61) (c * ((k + 1) * (M + 1)) ^ c)
      (sumI (fun t => (xs t).pad h) ≐ sumI xs) := by
  obtain ⟨c₁, h₁⟩ := sumI_pair_high_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := normI_eq_normI_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B B'} hyps xs h k M e hk hx hxd =>
    DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- Both sides are normal forms of the same pair $(P,N)$ of the unsigned sums of the
    parts, at the widths $B'+L$ and $B+L$, $L=\lceil\log_2(m+1)\rceil\le m$; the horizon is
    $k+1$, and $P,N$ are $(k+1,\mathrm{sumRepSize}(k+1,M),e+13)$-bounded. -/
    have hL := clog_succ_le m
    have hb := two_pow_sumBlock_le m
    have bP := sumRep_bounded_usumB_posList hx hxd (b := sumBlock m) (n := k + 1) (by omega)
      (by omega)
    have bN := sumRep_bounded_usumB_negList hx hxd (b := sumBlock m) (n := k + 1) (by omega)
      (by omega)
    /-- $P,N$ vanish from $B+L$ on (hence from $B'+L$ on); $P+N\equiv P+N$. -/
    have hz := (h₁ hyps xs (k + 1) (k + 1) M e (by omega) le_rfl hx hxd).mono_depth
      (d' := e + 13 + 48)
    have hrefl := (DerivesEach.eqSeqs_refl (hyps := hyps)
      (bounded_uadd bP bN)).mono_depth (d' := e + 13 + 48)
    have key := h₂ hyps _ _ _ _ (k + 1) _ (e + 13) _ _ _ (W := B' + Nat.clog 2 (m + 1))
      (W' := B + Nat.clog 2 (m + 1)) (sumPad_width_le h hk) bP bN bP bN
      (hz.zeroSeqs_append_mono (by omega) le_rfl) hz hrefl
    have fin : DerivesEach hyps (e + 61) _ (sumI (fun t => (xs t).pad h) ≐ sumI xs) := (by
      rw [sumI_pad_eq]
      exact key.mono_depth)
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-sums-sumpadding-concl"
  (statement := /-- The conclusions of the padding law for the iterated-addition template are
    the sequents of $\mathsf{Sum}_m(\mathrm{pad}\,x_0,\dots,\mathrm{pad}\,x_{m-1})\doteq
    \mathsf{Sum}_m(x_0,\dots,x_{m-1})$ for the formal inputs. -/)]
theorem sumPaddingLaw_concl (m B B' : ℕ) (h : B ≤ B') :
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).concl =
      (sumI (fun t : Fin m => (input t : Interface (ArithVar m B) B).pad h) ≐
        sumI fun t : Fin m => (input t : Interface (ArithVar m B) B)) := by
  rw [← sumOf_eq_sumI addTemplate, ← sumOf_eq_sumI addTemplate]
  rfl

@[blueprint "lem:arith-sum-padding-derivable"
  (statement := /-- \emph{I2 for iterated addition (padding).} There is $c$ such that for all
    $m$ and $1\le B\le B'$ the law $\vdash\mathsf{Sum}_{m,B'}(\mathrm{pad}\,\vec x)\doteq
    \mathsf{Sum}_{m,B}(\vec x)$ for the iterated-addition template is derivable with depth
    $d_0$ and size $c\,(m+B')^c$. -/)]
theorem sumPaddingLaw_derivable : ∃ c : ℕ, ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).Derivable sumD₀
      (c * (m + B') ^ c) := by
  obtain ⟨c₁, h₁⟩ := sumI_pad_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B B' h hB => ?main⟩
  case main =>
    /-- All sizes are expressed in $k=m+B'\ge1$. The formal inputs have size $B+1\le k+1$ and
    depth $0$: depth $61\le d_0$. -/
    obtain ⟨k, hk⟩ : ∃ k, k = m + B' := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Derivable.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).hyps}
      (fun t : Fin m => (input t : Interface (ArithVar m B) B)) h k (k + 1) 0 (by omega)
      (fun t => (depth_size_input t).2.le.trans (by omega)) (fun t => (depth_size_input t).1.le)
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := sumD₀) (by decide))
      (sumPaddingLaw_concl m B B' h)
    exact fin
  case hg => poly_bdd

/-! #### The recurrence -/

section SuccBounds

variable {V : Type u}

/-- The common size bound of the operands of the recurrence law at the first level: the parts
of the inputs, the unsigned sums of the parts, and the parts of the sum of the first `m`
inputs. -/
@[blueprint "aux:arithimpl-sums-sumsuccsize"
  (statement := /-- $\mathrm{sumSuccSize}(n,M):=(2M+2)+s+\bigl(2\cdot30\,(s+1)(n+1)^3+2\bigr)$
    with $s=\mathrm{sumRepSize}(n,M)$: a common bound for the sizes of the bits $i<n$ of the
    parts $x^\pm$ of an interface of size $\le M$, of the unsigned sums
    $\mathrm{usum}_b(x_t^\pm)$ and of the parts $u^\pm$ of
    $u=\mathsf{Sum}_m(x_0,\dots,x_{m-1})$. -/)]
def sumSuccSize (n M : ℕ) : ℕ :=
  2 * M + 2 + sumRepSize n M + (2 * (30 * (sumRepSize n M + 1) * (n + 1) ^ 3) + 2)

@[blueprint "aux:arithimpl-sums-polybdd-sumsuccsize"
  (statement := /-- $\mathrm{sumSuccSize}$ is polynomially bounded. -/)]
theorem polyBdd_sumSuccSize : PolyBdd sumSuccSize := by
  unfold sumSuccSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible apply PolyBdd.comp polyBdd_sumSuccSize)

@[blueprint "aux:arithimpl-sums-size-depth-sumi"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$
    and $n\ge m+B$: $|\mathsf{Sum}_m(x_0,\dots,x_{m-1})|\le
    30\,(\mathrm{sumRepSize}(n,M)+1)(n+1)^3$ and
    $\mathrm{dp}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}))\le e+23$. -/)]
theorem sumSucc_size_depth_sumI {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) {n : ℕ} (hn : m + B ≤ n) :
    (sumI xs).size ≤ 30 * (sumRepSize n M + 1) * (n + 1) ^ 3 ∧ (sumI xs).depth ≤ e + 23 := by
  have hL := clog_succ_le m
  have hb := two_pow_sumBlock_le m
  exact size_depth_normI_of_le (by omega)
    (sumRep_bounded_usumB_posList hx hxd (by omega) (by omega))
    (sumRep_bounded_usumB_negList hx hxd (by omega) (by omega))

@[blueprint "aux:arithimpl-sums-succ-bounded-pospart"
  (statement := /-- For an interface $x$ of size $\le M$ and depth $\le e$ and every $n$: the
    positive part $x^+$ is $(n,\mathrm{sumSuccSize}(n,M),e+25)$-bounded. -/)]
theorem sumSucc_bounded_posPart {B : ℕ} {x : Interface V B} {M e : ℕ} (hx : x.size ≤ M)
    (hxd : x.depth ≤ e) (n : ℕ) :
    BitSeq.Bounded (posPart x) n (sumSuccSize n M) (e + 25) := by
  refine (bounded_parts hx hxd n).1.mono le_rfl ?_ (by omega)
  unfold sumSuccSize
  omega

-- HINT: same shape as `sumSucc_bounded_posPart` above (the bound of `bounded_parts`, relaxed
-- HINT: with `BitSeq.Bounded.mono`; the size inequality after unfolding `sumSuccSize` is linear
-- HINT: arithmetic); here the negative part: the second half of `bounded_parts`.
-- HINT: Counting: `2 * M + 2` is the first summand of `sumSuccSize n M`, and `e + 2 ≤ e + 25`.
-- HINT: `bounded_parts (hM : x.size ≤ M) (he : x.depth ≤ e) (n : ℕ) :
-- HINT:   BitSeq.Bounded (posPart x) n (2 * M + 2) (e + 2) ∧
-- HINT:   BitSeq.Bounded (negPart x) n (2 * M + 2) (e + 2)`;
-- HINT: `BitSeq.Bounded.mono (h : BitSeq.Bounded X n M e) (hn : n' ≤ n) (hM : M ≤ M')
-- HINT:   (he : e ≤ e') : BitSeq.Bounded X n' M' e'`.
@[blueprint "aux:arithimpl-sums-succ-bounded-negpart"
  (statement := /-- For an interface $x$ of size $\le M$ and depth $\le e$ and every $n$: the
    negative part $x^-$ is $(n,\mathrm{sumSuccSize}(n,M),e+25)$-bounded. -/)]
theorem sumSucc_bounded_negPart {B : ℕ} {x : Interface V B} {M e : ℕ} (hx : x.size ≤ M)
    (hxd : x.depth ≤ e) (n : ℕ) :
    BitSeq.Bounded (negPart x) n (sumSuccSize n M) (e + 25) := by
  refine (bounded_parts hx hxd n).2.mono le_rfl ?_ (by omega)
  unfold sumSuccSize
  omega

@[blueprint "aux:arithimpl-sums-succ-bounded-usumb-poslist"
  (statement := /-- For $m\le n$ interfaces of size $\le M$ and depth $\le e$ and a block
    length $b$ with $2^b\le2n+2$: $\mathrm{usum}_b(x_t^+)$ is
    $(n,\mathrm{sumSuccSize}(n,M),e+25)$-bounded. -/)]
theorem sumSucc_bounded_usumB_posList {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) {b n : ℕ} (hm : m ≤ n)
    (hb : 2 ^ b ≤ 2 * n + 2) :
    BitSeq.Bounded (usumB b (posList xs)) n (sumSuccSize n M) (e + 25) := by
  refine (sumRep_bounded_usumB_posList hx hxd hm hb).mono le_rfl ?_ (by omega)
  unfold sumSuccSize
  omega

-- HINT: same shape as `sumSucc_bounded_usumB_posList` above (the bound of the unsigned sum at
-- HINT: its own size `sumRepSize n M` and depth `e + 13`, relaxed with `BitSeq.Bounded.mono`);
-- HINT: here the list of the negative parts: start from `sumRep_bounded_usumB_negList`.
-- HINT: Counting: `sumRepSize n M` is the second summand of `sumSuccSize n M`, `e + 13 ≤ e + 25`.
-- HINT: `sumRep_bounded_usumB_negList (hx : ∀ t, (xs t).size ≤ M)
-- HINT:   (hxd : ∀ t, (xs t).depth ≤ e) (hm : m ≤ n) (hb : 2 ^ b ≤ 2 * n + 2) :
-- HINT:   BitSeq.Bounded (usumB b (negList xs)) n (sumRepSize n M) (e + 13)`;
-- HINT: `BitSeq.Bounded.mono (h : BitSeq.Bounded X n M e) (hn : n' ≤ n) (hM : M ≤ M')
-- HINT:   (he : e ≤ e') : BitSeq.Bounded X n' M' e'`.
@[blueprint "aux:arithimpl-sums-succ-bounded-usumb-neglist"
  (statement := /-- For $m\le n$ interfaces of size $\le M$ and depth $\le e$ and a block
    length $b$ with $2^b\le2n+2$: $\mathrm{usum}_b(x_t^-)$ is
    $(n,\mathrm{sumSuccSize}(n,M),e+25)$-bounded. -/)]
theorem sumSucc_bounded_usumB_negList {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) {b n : ℕ} (hm : m ≤ n)
    (hb : 2 ^ b ≤ 2 * n + 2) :
    BitSeq.Bounded (usumB b (negList xs)) n (sumSuccSize n M) (e + 25) := by
  refine (sumRep_bounded_usumB_negList hx hxd hm hb).mono le_rfl ?_ (by omega)
  unfold sumSuccSize
  omega

@[blueprint "aux:arithimpl-sums-succ-bounded-pospart-sumi"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$,
    $u=\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ and $n\ge m+B$: the positive part $u^+$ is
    $(n,\mathrm{sumSuccSize}(n,M),e+25)$-bounded. -/)]
theorem sumSucc_bounded_posPart_sumI {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) {n : ℕ} (hn : m + B ≤ n) :
    BitSeq.Bounded (posPart (sumI xs)) n (sumSuccSize n M) (e + 25) := by
  have hu := sumSucc_size_depth_sumI hx hxd hn
  refine (bounded_parts hu.1 hu.2 n).1.mono le_rfl ?_ (by omega)
  unfold sumSuccSize
  omega

-- HINT: same shape as `sumSucc_bounded_posPart_sumI` above (the size and the depth of
-- HINT: `sumI xs` from `sumSucc_size_depth_sumI`, then `bounded_parts` for the interface
-- HINT: `sumI xs`, relaxed with `BitSeq.Bounded.mono`); here the negative part: the second half
-- HINT: of `bounded_parts`. Counting: `bounded_parts` gives the size
-- HINT: `2 * (30 * (sumRepSize n M + 1) * (n + 1) ^ 3) + 2`, the third summand of
-- HINT: `sumSuccSize n M`, and the depth `e + 23 + 2 = e + 25`.
-- HINT: `sumSucc_size_depth_sumI (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e)
-- HINT:   (hn : m + B ≤ n) : (sumI xs).size ≤ 30 * (sumRepSize n M + 1) * (n + 1) ^ 3 ∧
-- HINT:   (sumI xs).depth ≤ e + 23`;
-- HINT: `bounded_parts (hM : x.size ≤ M) (he : x.depth ≤ e) (n : ℕ) :
-- HINT:   BitSeq.Bounded (posPart x) n (2 * M + 2) (e + 2) ∧
-- HINT:   BitSeq.Bounded (negPart x) n (2 * M + 2) (e + 2)`;
-- HINT: `BitSeq.Bounded.mono (h : BitSeq.Bounded X n M e) (hn : n' ≤ n) (hM : M ≤ M')
-- HINT:   (he : e ≤ e') : BitSeq.Bounded X n' M' e'`.
@[blueprint "aux:arithimpl-sums-succ-bounded-negpart-sumi"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$,
    $u=\mathsf{Sum}_m(x_0,\dots,x_{m-1})$ and $n\ge m+B$: the negative part $u^-$ is
    $(n,\mathrm{sumSuccSize}(n,M),e+25)$-bounded. -/)]
theorem sumSucc_bounded_negPart_sumI {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) {n : ℕ} (hn : m + B ≤ n) :
    BitSeq.Bounded (negPart (sumI xs)) n (sumSuccSize n M) (e + 25) := by
  have hu := sumSucc_size_depth_sumI hx hxd hn
  refine (bounded_parts hu.1 hu.2 n).2.mono le_rfl ?_ (by omega)
  unfold sumSuccSize
  omega

-- HINT: same shape as `sumRep_high_horizon_le` above (one fact about the block length, then
-- HINT: linear arithmetic); here the block length is that of `m + 1` numbers.
-- HINT: Counting: `2 ^ sumBlock (m + 1) ≤ 2 * (m + 1) + 2` and `m ≤ n - 2`, so the left side is
-- HINT: at most `n + m + 2 * m + 4 ≤ 4 * n - 2`.
-- HINT: `two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2`.
@[blueprint "aux:arithimpl-sums-succ-cons-horizon"
  (statement := /-- For $m+2\le n$: $n+m+2^{b(m+1)}\le4n$ (the base of the size of the
    unsigned recurrence for $m+1$ numbers at the horizon $n$). -/)]
theorem sumSucc_cons_horizon_le (m n : ℕ) (hm : m + 2 ≤ n) :
    n + m + 2 ^ sumBlock (m + 1) ≤ 4 * n := by
  have h := two_pow_sumBlock_le (m + 1)
  omega

-- HINT: same shape as `sumRep_high_horizon_le` above (facts about the block lengths, then
-- HINT: linear arithmetic); here two block lengths occur, those of `m + 1` and of `m` numbers,
-- HINT: so `two_pow_sumBlock_le` is needed twice.
-- HINT: Counting: `2 ^ sumBlock (m + 1) ≤ 2 * (m + 1) + 2`, `2 ^ sumBlock m ≤ 2 * m + 2` and
-- HINT: `m ≤ n - 2`, so the left side is at most `n + 5 * m + 6 ≤ 6 * n - 4`.
-- HINT: `two_pow_sumBlock_le (m : ℕ) : 2 ^ sumBlock m ≤ 2 * m + 2`.
@[blueprint "aux:arithimpl-sums-succ-block-horizon"
  (statement := /-- For $m+2\le n$: $n+m+2^{b(m+1)}+2^{b(m)}\le6n$ (the base of the size of
    the independence of the block length, for the block lengths of $m+1$ and of $m$
    numbers). -/)]
theorem sumSucc_block_horizon_le (m n : ℕ) (hm : m + 2 ≤ n) :
    n + m + 2 ^ sumBlock (m + 1) + 2 ^ sumBlock m ≤ 6 * n := by
  have h1 := two_pow_sumBlock_le (m + 1)
  have h2 := two_pow_sumBlock_le m
  omega

-- HINT: same shape as `sumPad_width_le` above (the bound `clog_succ_le` for the logarithms,
-- HINT: then linear arithmetic with `max`); here two logarithms occur, `Nat.clog 2 (m + 1)`
-- HINT: and `Nat.clog 2 (m + 1 + 1)`, so `clog_succ_le` is needed at `m` and at `m + 1`.
-- HINT: Counting: `Nat.clog 2 (m + 1 + 1) ≤ m + 1` and `Nat.clog 2 (m + 1) ≤ m`, so both
-- HINT: arguments of the outer `max` are at most `m + B + 1 ≤ k + 1`.
-- HINT: `clog_succ_le (m : ℕ) : Nat.clog 2 (m + 1) ≤ m`.
@[blueprint "aux:arithimpl-sums-succ-width"
  (statement := /-- For $m+B\le k$: the two widths $B+\lceil\log_2(m+2)\rceil$ and
    $\max(B+\lceil\log_2(m+1)\rceil,B)+1$ of the recurrence law are below the horizon
    $k+2$. -/)]
theorem sumSucc_width_le {m B k : ℕ} (hk : m + B ≤ k) :
    max (B + Nat.clog 2 (m + 1 + 1)) (max (B + Nat.clog 2 (m + 1)) B + 1) + 1 ≤ k + 2 := by
  have h1 := clog_succ_le m
  have h2 := clog_succ_le (m + 1)
  have h3 : Nat.clog 2 (m + 1) ≤ m := h1
  omega

end SuccBounds

@[blueprint "aux:arithimpl-sums-sumi-succ"
  (statement := /-- There is $c$ such that for $B$-interfaces $x_0,\dots,x_m$ of size $\le M$
    and depth $\le e$, every $k\ge m+B$ and every $\mathcal H$: each sequent of
    $\mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Add}(\mathrm{pad}\,
    \mathsf{Sum}_m(x_0,\dots,x_{m-1}),\mathrm{pad}\,x_m)$ is derivable from $\mathcal H$ with
    depth $e+80$ and size $c\,((k+1)(M+1))^c$. -/)]
theorem sumI_succ_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} (hyps : Set (Sequent V))
    (xs : Fin (m + 1) → Interface V B) (k M e : ℕ), m + B ≤ k → (∀ t, (xs t).size ≤ M) →
    (∀ t, (xs t).depth ≤ e) →
    DerivesEach hyps (e + 80) (c * ((k + 1) * (M + 1)) ^ c)
      (sumI xs ≐ addI ((sumI fun t : Fin m => xs t.castSucc).pad
          (le_max_left (B + Nat.clog 2 (m + 1)) B))
        ((xs (Fin.last m)).pad (le_max_right (B + Nat.clog 2 (m + 1)) B))) := by
  obtain ⟨c₁, h₁⟩ := sumI_pair_high_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := sumParts_high_derivesEach.{u}
  obtain ⟨c₃, h₃⟩ := normI_eq_normI_derivesEach.{u}
  obtain ⟨c₄, h₄⟩ := usumConsLaw_derivable.{u}
  obtain ⟨c₅, h₅⟩ := usumBlockLaw_derivable.{u}
  obtain ⟨c₆, h₆⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨c₇, h₇⟩ := sumRepLaw_derivable.{u}
  obtain ⟨c₈, h₈⟩ := uaddCommLaw_derivable.{u}
  obtain ⟨c₉, h₉⟩ := pairAddLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} hyps xs k M e hk hx hxd =>
    DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- Notation: $y_t=x_t$ ($t<m$) are the first $m$ inputs and $z=x_m$ the last one;
    $b=b(m)$, $b'=b(m+1)$; $P=\mathrm{usum}_b(y_t^+)$, $N=\mathrm{usum}_b(y_t^-)$,
    $u=\mathsf{Sum}_m(\vec y)=\mathrm{norm}_{B+L}(P,N)$, $L=\lceil\log_2(m+1)\rceil$;
    $P'=\mathrm{usum}_{b'}(z^+,y_t^+)$, $N'=\mathrm{usum}_{b'}(z^-,y_t^-)$. The two sides are the
    normal forms of $(P',N')$ at the width $B+\lceil\log_2(m+2)\rceil$ and of
    $(u^++z^+,u^-+z^-)$ at the width $\max(B+L,B)+1$; the horizon is $n=k+2$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = k + 2 := ⟨_, rfl⟩
    obtain ⟨ys, hys⟩ : ∃ ys : Fin m → Interface V B, ys = fun t => xs t.castSucc := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : Interface V B, z = xs (Fin.last m) := ⟨_, rfl⟩
    have ePs : posList xs = posPart z :: posList ys := by
      rw [hys, hz]
      exact (posList_succ xs).1
    have eNs : negList xs = negPart z :: negList ys := by
      rw [hys, hz]
      exact (posList_succ xs).2
    have hy : ∀ t, (ys t).size ≤ M := fun t => by
      rw [hys]
      exact hx _
    have hyd : ∀ t, (ys t).depth ≤ e := fun t => by
      rw [hys]
      exact hxd _
    have hzs : z.size ≤ M := by
      rw [hz]
      exact hx _
    have hzd : z.depth ≤ e := by
      rw [hz]
      exact hxd _
    have hb1 := one_le_sumBlock m
    have hb2 := le_two_pow_sumBlock m
    have hb3 := two_pow_sumBlock_le m
    have hb1' := one_le_sumBlock (m + 1)
    have hb2' := le_two_pow_sumBlock (m + 1)
    have hb3' := two_pow_sumBlock_le (m + 1)
    have hlen := length_posList ys
    /-- Level A (size $\le\mathrm{sumSuccSize}(n,M)$, depth $\le e+25$): $P,N$; the sums
    $Q=\mathrm{usum}_{b'}(y_t^+)$, $Q^-=\mathrm{usum}_{b'}(y_t^-)$ of the first $m$ inputs with
    the block length $b'$; $P',N'$; the parts of $u$ and of $z$. -/
    have aP := sumSucc_bounded_usumB_posList hy hyd (b := sumBlock m) (n := n) (by omega)
      (by omega)
    have aN := sumSucc_bounded_usumB_negList hy hyd (b := sumBlock m) (n := n) (by omega)
      (by omega)
    have aQ := sumSucc_bounded_usumB_posList hy hyd (b := sumBlock (m + 1)) (n := n) (by omega)
      (by omega)
    have aQn := sumSucc_bounded_usumB_negList hy hyd (b := sumBlock (m + 1)) (n := n) (by omega)
      (by omega)
    have aP' := sumSucc_bounded_usumB_posList hx hxd (b := sumBlock (m + 1)) (n := n) (by omega)
      (by omega)
    have aN' := sumSucc_bounded_usumB_negList hx hxd (b := sumBlock (m + 1)) (n := n) (by omega)
      (by omega)
    have aup := sumSucc_bounded_posPart_sumI hy hyd (n := n) (by omega)
    have aun := sumSucc_bounded_negPart_sumI hy hyd (n := n) (by omega)
    have azp := sumSucc_bounded_posPart hzs hzd n
    have azn := sumSucc_bounded_negPart hzs hzd n
    /-- Level B (depth $\le e+32$): the operands of the engine $P',N'$, $u^++z^+$, $u^-+z^-$,
    and the sums $P+z^+$, $N+z^-$. -/
    have lP' := aP'.lift_uadd
    have lN' := aN'.lift_uadd
    have lSp := bounded_uadd_common aup azp
    have lSn := bounded_uadd_common aun azn
    have lPz := bounded_uadd_common aP azp
    have lNz := bounded_uadd_common aN azn
    /-- Step 1, the unsigned recurrence for the block length $b'$ ($m+1\le2^{b'}$):
    $P'\equiv_nQ+z^+$ and $N'\equiv_nQ^-+z^-$ (depth $(e+2)+38$). -/
    have consP : DerivesEach hyps (e + 25 + 7 + 48) _
        (BitSeq.eqSeqs (usumB (sumBlock (m + 1)) (posList xs))
          (uadd (usumB (sumBlock (m + 1)) (posList ys)) (posPart z)) n) := (by
      rw [ePs]
      exact (((h₄ (sumBlock (m + 1)) (posPart z) (posList ys) n (2 * M + 2) (e + 2) hb1'
        (by rw [hlen.1]; exact hb2')
        (fun Y hY => sumRep_bounded_of_mem_posList hx hxd _ Y (by rw [ePs]; exact hY))).of_le
          le_rfl (polyBound_mono (n' := 4 * n)
            (by rw [hlen.1]; exact sumSucc_cons_horizon_le m n (by omega)) le_rfl)).apply_nil
              rfl).mono_depth)
    have consN : DerivesEach hyps (e + 25 + 7 + 48) _
        (BitSeq.eqSeqs (usumB (sumBlock (m + 1)) (negList xs))
          (uadd (usumB (sumBlock (m + 1)) (negList ys)) (negPart z)) n) := (by
      rw [eNs]
      exact (((h₄ (sumBlock (m + 1)) (negPart z) (negList ys) n (2 * M + 2) (e + 2) hb1'
        (by rw [hlen.2]; exact hb2')
        (fun Y hY => sumRep_bounded_of_mem_negList hx hxd _ Y (by rw [eNs]; exact hY))).of_le
          le_rfl (polyBound_mono (n' := 4 * n)
            (by rw [hlen.2]; exact sumSucc_cons_horizon_le m n (by omega)) le_rfl)).apply_nil
              rfl).mono_depth)
    /-- Step 2, independence of the block length ($m\le2^b,2^{b'}$): $Q\equiv_nP$ and
    $Q^-\equiv_nN$ (depth $(e+2)+40$). -/
    have blkP : DerivesEach hyps (e + 25 + 7 + 48) _
        (BitSeq.eqSeqs (usumB (sumBlock (m + 1)) (posList ys))
          (usumB (sumBlock m) (posList ys)) n) :=
      (((h₅ (sumBlock (m + 1)) (sumBlock m) (posList ys) n (2 * M + 2) (e + 2) hb1' hb1
        (by rw [hlen.1]; omega) (by rw [hlen.1]; exact hb2)
        (sumRep_bounded_of_mem_posList hy hyd _)).of_le le_rfl
          (polyBound_mono (n' := 6 * n)
            (by rw [hlen.1]; exact sumSucc_block_horizon_le m n (by omega)) le_rfl)).apply_nil
              rfl).mono_depth
    have blkN : DerivesEach hyps (e + 25 + 7 + 48) _
        (BitSeq.eqSeqs (usumB (sumBlock (m + 1)) (negList ys))
          (usumB (sumBlock m) (negList ys)) n) :=
      (((h₅ (sumBlock (m + 1)) (sumBlock m) (negList ys) n (2 * M + 2) (e + 2) hb1' hb1
        (by rw [hlen.2]; omega) (by rw [hlen.2]; exact hb2)
        (sumRep_bounded_of_mem_negList hy hyd _)).of_le le_rfl
          (polyBound_mono (n' := 6 * n)
            (by rw [hlen.2]; exact sumSucc_block_horizon_le m n (by omega)) le_rfl)).apply_nil
              rfl).mono_depth
    /-- Step 3, congruence: $P'\equiv_nP+z^+$ and $N'\equiv_nN+z^-$. -/
    have rzp := (DerivesEach.eqSeqs_refl (hyps := hyps) azp).mono_depth (d' := e + 25 + 7 + 48)
    have rzn := (DerivesEach.eqSeqs_refl (hyps := hyps) azn).mono_depth (d' := e + 25 + 7 + 48)
    have stepP := consP.eqSeqs_trans
      (h₆ hyps _ _ _ _ n _ (e + 25) (e + 25 + 7 + 48) _ _ aQ aP azp azp (by omega) blkP rzp)
    have stepN := consN.eqSeqs_trans
      (h₆ hyps _ _ _ _ n _ (e + 25) (e + 25 + 7 + 48) _ _ aQn aN azn azn (by omega) blkN rzn)
    /-- Step 4: $u$ represents $(P,N)$ modulo $2^n$, $u^++N\equiv_nu^-+P$ (`sumRepLaw`, depth
    $e+50$); commuted, $P+u^-\equiv_nu^++N$. -/
    have rep : DerivesEach hyps (e + 25 + 7 + 48) _
        (BitSeq.eqSeqs (uadd (posPart (sumI ys)) (usumB (sumBlock m) (negList ys)))
          (uadd (negPart (sumI ys)) (usumB (sumBlock m) (posList ys))) n) :=
      (((h₇ ys n M e hy hyd).of_le le_rfl
        (polyBound_mono (n' := 2 * n) (by omega) le_rfl)).apply_nil rfl).mono_depth
    have comm := ((h₈ (usumB (sumBlock m) (posList ys)) (negPart (sumI ys)) n _ (e + 25) aP
      aun).apply_nil (hyps := hyps) rfl).mono_depth (d' := e + 25 + 7 + 48)
    have e1 := comm.eqSeqs_trans rep.eqSeqs_symm
    /-- Step 5, addition of equivalent pairs: $(P,N)\sim(u^+,u^-)$ and the trivial equivalence
    of $(z^+,z^-)$ with itself give
    $(P+z^+)+(u^-+z^-)\equiv_n(u^++z^+)+(N+z^-)$ (`pairAddLaw`, depth $(e+25)+34$). -/
    have rz := (DerivesEach.eqSeqs_refl (hyps := hyps) (bounded_uadd azp azn)).mono_depth
      (d' := e + 25 + 7 + 48)
    have pa := (h₉ (usumB (sumBlock m) (posList ys)) (usumB (sumBlock m) (negList ys))
      (posPart (sumI ys)) (negPart (sumI ys)) (posPart z) (negPart z) (posPart z) (negPart z) n _
      (e + 25) aP aN aup aun azp azn azp azn).apply (r := 4 * n) (by omega)
      (length_pairAddLaw_hyps _ _ _ _ _ _ _ _ _) (e1.append rz)
    /-- Step 6, the pairs are equivalent:
    $P'+(u^-+z^-)\equiv_n(P+z^+)+(u^-+z^-)\equiv_n(u^++z^+)+(N+z^-)\equiv_n(u^++z^+)+N'$
    (congruence at operands of depth $e+32$, twice). -/
    have rSp := (DerivesEach.eqSeqs_refl (hyps := hyps) lSp).mono_depth (d' := e + 25 + 7 + 48)
    have rSn := (DerivesEach.eqSeqs_refl (hyps := hyps) lSn).mono_depth (d' := e + 25 + 7 + 48)
    have left := h₆ hyps _ _ _ _ n _ (e + 25 + 7) (e + 25 + 7 + 48) _ _ lP' lPz lSn lSn (by omega)
      stepP rSn
    have right := h₆ hyps _ _ _ _ n _ (e + 25 + 7) (e + 25 + 7 + 48) _ _ lSp lSp lNz lN'
      (by omega) rSp stepN.eqSeqs_symm
    have heq := (left.eqSeqs_trans pa).eqSeqs_trans right
    /-- Step 7, the high bits: $P',N'$ vanish from $B+\lceil\log_2(m+2)\rceil$ on (the
    magnitude bound for $m+1$ numbers, depth $e+48$), and $u^++z^+$, $u^-+z^-$ from
    $\max(B+L,B)+1$ on ($u$ has width $B+L$ and depth $\le e+23$: depth $(e+23)+17$). -/
    have zP' := (h₁ hyps xs n n M e (by omega) le_rfl hx hxd).mono_depth
      (d' := e + 25 + 7 + 48)
    have hu := sumSucc_size_depth_sumI hy hyd (n := n) (by omega)
    have zS := ((h₂ hyps (sumI ys) z (B + Nat.clog 2 (m + 1)) n _ (e + 23) le_rfl
      (Nat.le_add_right _ _) (hu.1.trans (Nat.le_add_right _ M)) (hzs.trans (Nat.le_add_left _ _))
      hu.2 (hzd.trans (by omega))).mono_depth (d' := e + 25 + 7 + 48)).zeroSeqs_append_mono
        (a' := max (B + Nat.clog 2 (m + 1)) B + 1) (by omega) le_rfl
    /-- Conclusion by the engine at the operand depth $e+32$: depth $(e+32)+48=e+80$. -/
    have key := h₃ hyps _ _ _ _ n _ (e + 25 + 7) _ _ _ (W := B + Nat.clog 2 (m + 1 + 1))
      (W' := max (B + Nat.clog 2 (m + 1)) B + 1) (by rw [hn]; exact sumSucc_width_le hk) lP' lN'
      lSp lSn zP' zS heq
    have fin : DerivesEach hyps (e + 80) _
        (sumI xs ≐ addI ((sumI ys).pad (le_max_left (B + Nat.clog 2 (m + 1)) B))
          (z.pad (le_max_right (B + Nat.clog 2 (m + 1)) B))) := (by
      rw [addI_pad_pad]
      exact key.mono_depth)
    subst hys hz hn
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-sums-sumsucc-concl"
  (statement := /-- The conclusions of the recurrence law for the addition template and the
    iterated-addition template are the sequents of $\mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq
    \mathsf{Add}(\mathrm{pad}\,\mathsf{Sum}_m(x_0,\dots,x_{m-1}),\mathrm{pad}\,x_m)$ for the
    formal inputs. -/)]
theorem sumSuccLaw_concl (m B : ℕ) :
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).concl =
      (sumI (fun t : Fin (m + 1) => (input t : Interface (ArithVar (m + 1) B) B)) ≐
        addI ((sumI fun t : Fin m => (input t.castSucc : Interface (ArithVar (m + 1) B) B)).pad
            (le_max_left (B + Nat.clog 2 (m + 1)) B))
          ((input (Fin.last m) : Interface (ArithVar (m + 1) B) B).pad
            (le_max_right (B + Nat.clog 2 (m + 1)) B))) := by
  rw [← sumOf_eq_sumI addTemplate, ← sumOf_eq_sumI addTemplate, ← addOf_eq_addI]
  rfl

@[blueprint "lem:arith-sum-succ-derivable"
  (statement := /-- \emph{I4 for iterated addition (the recurrence).} There is $c$ such that
    for all $m$ and $B\ge1$ the law $\vdash\mathsf{Sum}_{m+1}(x_0,\dots,x_m)\doteq
    \mathsf{Add}(\mathsf{Sum}_m(x_0,\dots,x_{m-1}),x_m)$ for the addition template and the
    iterated-addition template is derivable with depth $d_0$ and size $c\,(m+1+B)^c$. -/)]
theorem sumSuccLaw_derivable : ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B →
    ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).Derivable sumD₀
      (c * (m + 1 + B) ^ c) := by
  obtain ⟨c₁, h₁⟩ := sumI_succ_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
  case main =>
    /-- All sizes are expressed in $k=m+1+B\ge1$. The formal inputs have size $B+1\le k+1$ and
    depth $0$: depth $80\le d_0$. -/
    obtain ⟨k, hk⟩ : ∃ k, k = m + 1 + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Derivable.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).hyps}
      (fun t : Fin (m + 1) => (input t : Interface (ArithVar (m + 1) B) B)) k (k + 1) 0
      (by omega) (fun t => (depth_size_input t).2.le.trans (by omega))
      (fun t => (depth_size_input t).1.le)
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := sumD₀) (by decide))
      (sumSuccLaw_concl m B)
    exact fin
  case hg => poly_bdd

/-! ### The assembly -/

@[blueprint "lem:arith-sum-laws-derivable"
  (statement := /-- \emph{One constant for the iterated-addition package.} There is $c$, at
    least $484800$ and at least the size constant of the addition package, such that for all
    $m$ and $1\le B\le B'$ the three laws of the iterated-addition template are derivable with
    depth $d_0=100$ and size $c\,(m+B)^c$ ($c\,(m+B')^c$ for the padding law, $c\,(m+1+B)^c$
    for the recurrence). (From the three statements above, by the monotonicity
    $c\,n^c\le c'\,n^{c'}$ for $c\le c'$.) -/)]
theorem sumLaws_derivable : ∃ c : ℕ, 484800 ≤ c ∧ addPackage.c₀ ≤ c ∧
    (∀ m B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumCanLaw m B).Derivable sumD₀
        (c * (m + B) ^ c)) ∧
    (∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumPaddingLaw m B B' h).Derivable
        sumD₀ (c * (m + B') ^ c)) ∧
    (∀ m B : ℕ, 1 ≤ B →
      ((ArithTemplates.ofAddSum addTemplate sumTemplate).sumSuccLaw m B).Derivable sumD₀
        (c * (m + 1 + B) ^ c)) := by
  obtain ⟨c₁, h₁⟩ := sumCanLaw_derivable
  obtain ⟨c₂, h₂⟩ := sumPaddingLaw_derivable
  obtain ⟨c₃, h₃⟩ := sumSuccLaw_derivable
  refine ⟨484800 + addPackage.c₀ + c₁ + c₂ + c₃, by omega, by omega, ?_, ?_, ?_⟩
  · exact fun m B hB => (h₁ m B hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun m B B' h hB => (h₂ m B B' h hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) ((hB.trans h).trans (Nat.le_add_left _ _)))
  · exact fun m B hB => (h₃ m B hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))

/-- The iterated-addition package of the template `sumTemplate` over the addition package
`addPackage`, with the depth constant `sumD₀ = 100`. Its fields I0 and I1 are proved; its three
derivability fields are the statements of this file, and the fields of the addition package
are those of `addPackage` with the larger constants. No hypothesis and no `sorry`. -/
@[blueprint "def:arith-sum-package"
  (statement := /-- The \emph{iterated-addition package}: the addition package of the
    carry-lookahead template with the constants enlarged to $d_0=100$ and to a size constant
    $c_0\ge484800$, the template
    $\mathsf{Sum}_{m,B}=\mathrm{norm}_W(\mathrm{usum}_b(x_t^+),\mathrm{usum}_b(x_t^-))$, I0
    ($\mathrm{dp}\le23$, size $\le484800\,(m+B)^9$) and I1 proved, and the three laws of I2,
    I4 from the statements of this module. -/)]
noncomputable def sumPackage : SumPackage where
  toAddPackage := addPackage.relax (d := sumD₀) (c := Classical.choose sumLaws_derivable)
    (show addD₀ ≤ sumD₀ by decide) (Classical.choose_spec sumLaws_derivable).2.1
  sum := sumTemplate
  depth_sum_le := fun m B _ => (depth_sumTemplate_le m B).trans (by decide)
  size_sum_le := fun m B hB =>
    (size_sumTemplate_le_of_pos m hB).trans
      (Nat.mul_le_mul (Classical.choose_spec sumLaws_derivable).1
        (Nat.pow_le_pow_right (hB.trans (Nat.le_add_left _ _))
          ((by decide : 9 ≤ 484800).trans (Classical.choose_spec sumLaws_derivable).1)))
  val_sum := fun m B _ σ => val_sumTemplate m B σ
  isCan_sum := fun m B _ σ => isCan_sumTemplate m B σ
  sumCanLaw_derivable := (Classical.choose_spec sumLaws_derivable).2.2.1
  sumPaddingLaw_derivable := (Classical.choose_spec sumLaws_derivable).2.2.2.1
  sumSuccLaw_derivable := (Classical.choose_spec sumLaws_derivable).2.2.2.2

@[blueprint "lem:arith-sum-package-templates"
  (statement := /-- The templates of the constructed iterated-addition package are the
    computable families $\mathsf{Add}_B$ and $\mathsf{Sum}_{m,B}$ of the definition modules,
    and its depth constant is $100$ (by definition). -/)]
theorem sumPackage_templates :
    sumPackage.add = addTemplate ∧ sumPackage.sum = sumTemplate ∧ sumPackage.d₀ = sumD₀ :=
  ⟨rfl, rfl, rfl⟩

end ArithImpl

end TC0SubExp
