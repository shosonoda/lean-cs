import TC0SubExp.ArithImpl.ProdLawsMulRes
import TC0SubExp.ArithImpl.ProdLawsMulAux
import TC0SubExp.ArithImpl.ModLaws
import TC0SubExp.ArithImpl.ModLawsOrder
import TC0SubExp.ArithImpl.ProdLawsRes
import TC0SubExp.ArithImpl.ProdLawsRecon

/-!
# The iterated product and multiplication: the unsigned laws in one basis and in two bases

Theorem module: the five derivability statements about the iterated product `prodMagW` and the
unsigned product `umulB` (laws of `TC0SubExp.ArithImpl.ProdMulLawDefs`), proved from the
statements of the law files that it imports and ten small lemmas that were proved by the fill
pipeline (those with `-- HINT:` lines). Every law is proved valid under exactly the side
conditions of its statement here (`TC0SubExp.ArithImpl.ProdMulValid`). The `-- PLAN:`
comment above each statement is the plan that was carried out, with the two changes noted
below. The ten statements of the stage are divided among three files: `ProdLawsMulRes` (the
residue of a product), `ProdLawsMulAux` (the empty product, the reading width, signs) and this
file, which imports the other two.

## Contents

* Structural facts and bounds: `prodMagRes_prodMagW_of_le` (the bits beyond the horizon are
  `⊥`), `prodMagHigh_mem_prodFacHyps`; the size function `prodMagResFSize` (registered for
  `poly_bdd`), `prodMagRes_prodRes_bdd`, `prodMagRes_prodMagW_bdd` (the iterated product has
  depth `e + 32`); the holes.
* General forms, relative to derivations of their hypotheses (the size of the given derivations
  is a parameter): `prodMagRes_resHighTwo_derivesEach` (two reading widths of a residue),
  `prodMagRes_umulHigh_derivesEach` (the width of `umulB b K F Z` when `F` has only `a ≤ K`
  bits), `prodMagRes_zeroSeqs_extend`, `prodMagRes_mulInd_derivesEach` (the law of the residue
  of a product as an equivalence of indicator families: the one flat case distinction of the
  file), `prodMagRes_resProd_derivesEach` (the residues of the iterated product).
* The five statements: `prodMagResLaw_derivable` (a chain of four equivalences of families),
  `prodMagStepLaw_derivable` (injectivity of the residue representation at the product),
  `prodMagHighLaw_derivable` (an unrolled induction over the factors),
  `prodMagSuccLaw_derivable`, `prodMagBasisLaw_derivable` (an unrolled induction over the
  factors).

## Differences from the plans

* `prodMagResLaw_derivable`: the case distinction over the residues `(a₀, s)` is made once, in
  `prodMagRes_mulInd_derivesEach`, for the equivalence
  `mulInd q (resIs q F K) (resIs q Z n) r ⟺ resIs q (umulB b K F Z) n r`; the rest is a chain
  of equivalences (`DerivesEach.mulInd_congr`, `prodResConsLaw_derivable`), so nothing has to
  be transported through equivalences inside a case.
* The laws with hypotheses on the factors are used with the horizon `max W n` (or
  `max W (max n n')`) instead of the given `N`: the number of hypotheses of a law enters the
  size of `Law.Derivable.apply`, and `N` is not a size parameter. In the two inductions the
  number of partial products `j B + 1` is bounded by the horizon of the basis.

The laws used: `ModLaws` (`resHighLaw_derivable`, `modOneHotLaw_derivable`), `ModLawsOrder`
(`ultConstLowLaw_derivable`), `ProdLawsRes` (`prodResOneHotLaw_derivable`,
`prodResConsLaw_derivable`), `ProdLawsRecon` (`reconResLaw_derivable`,
`reconUniqueLaw_derivable`), `ProdLawsMulRes` (`resMulLaw_derivable`), `ProdLawsMulAux`
(`prodMagNilLaw_derivable`), and of multiplication `umulWidthLaw_derivable`,
`umulHighLaw_derivable`, `umulCongrLaw_derivable`.

## Form of the statements

Factors `Y` whose formulas have size `≤ M` and depth `≤ e` at **every** position (the
magnitude sequences of interfaces are such: the formula `⊥` above the width); a law is
derivable with depth `e + K` and size `c · ((N + 1)(M + 1))^c`, where `N` is the sum of the
parameters named in the statement (`reconParam qs` for a basis: its horizon, the sum of its
primes and the number of multiples of `Q`). The horizon `N` of the hypotheses on the factors
does not enter the size.

## Depth budget (operands of depth `e`; the statement has `e + K`)

The derivations of this file need exactly the depths of the plan (`e + 78`, `e + 116`; the
last three use the step law as stated).

| Statement | deepest step | `K` |
| --- | --- | ---: |
| `resMulLaw_derivable` | `umulHighLaw` (`e + 40`), `usumConsLaw` (`e + 39`) | 46 |
| `prodMagNilLaw_derivable` | closed formulas of depth `≤ 32` | 36 (absolute) |
| `prodMagResLaw_derivable` | `resMulLaw` at `F` of depth `e + 32` (`e + 78`) | 80 |
| `prodMagStepLaw_derivable` | `reconUniqueLaw` at `U` of depth `e + 44` (`e + 116`) | 120 |
| `prodMagHighLaw_derivable`, `prodMagSuccLaw_derivable` | the step law (`e + 120`) | 120 |
| `prodMagBasisLaw_derivable` | `prodMagSuccLaw` (`e + 120`) | 120 |
| `prodMagWidthLaw_derivable` | `reconSeq_congr` at families of depth `e + 10` (`e + 32`) | 36 |
| `parityConsLaw_derivable` | `tallyValLaw` (`e + 8`) | 12 |
| `mulNzLeftLaw_derivable` | `umulZeroLeftLaw` at operands of depth `e + 1` (`e + 43`) | 48 |
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### Structural facts -/

section Structure

variable {V : Type u}

@[blueprint "aux:arithimpl-pmm-prodmagw-of-le"
  (statement := /-- The bits $i\ge n_{\mathbf q}$ of $\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$
    are the formula $\bot$ (the reduction modulo $Q$ has $n_{\mathbf q}$ bits). -/)]
theorem prodMagRes_prodMagW_of_le (qs : List ℕ) (W : ℕ) (Zs : List (BitSeq V)) {i : ℕ}
    (h : reconBits qs ≤ i) : prodMagW qs W Zs i = Formula.bot :=
  umodC_of_le _ h _

-- HINT: [C] a pure inequality over `ℕ` with powers of two and `Nat.clog`; no induction.
-- HINT: `Nat.le_pow_clog : 1 < b → ∀ (x : ℕ), x ≤ b ^ Nat.clog b x` at `b := 2` (`one_lt_two`)
-- HINT: bounds `qs.prod` by a power of two; with `h` (transitivity of `≤`) two powers of two
-- HINT: are compared, and `Nat.pow_le_pow_iff_right : 1 < a → (a ^ n ≤ a ^ m ↔ n ≤ m)` turns
-- HINT: this into the inequality of the exponents.
@[blueprint "aux:arithimpl-pmm-le-clog"
  (statement := /-- If $2^a\le Q$ then $a\le\lceil\log_2Q\rceil$. -/)]
theorem prodMagRes_le_clog {qs : List ℕ} {a : ℕ} (h : 2 ^ a ≤ qs.prod) :
    a ≤ Nat.clog 2 qs.prod := by
  have h2 : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  exact (Nat.pow_le_pow_iff_right one_lt_two).1 (h.trans h2)

-- HINT: [C] the unfolding of a definition at an index; no induction. By definition (`rfl`),
-- HINT: `(resMulLaw q b K X Y a a' n).concl` is the list `(List.range q).flatMap fun a₀ =>
-- HINT: (List.range q).map fun s => [resIs q X K a₀, resIs q Y n s] ⟹ [resIs q (umulB b K X Y) n
-- HINT: (a₀ * s % q)]`. Membership in such a list:
-- HINT: `List.mem_flatMap : b ∈ List.flatMap f l ↔ ∃ a ∈ l, b ∈ f a`,
-- HINT: `List.mem_map : b ∈ List.map f l ↔ ∃ a ∈ l, f a = b`,
-- HINT: `List.mem_range : m ∈ List.range n ↔ m < n`.
-- HINT: (`mem_resAdd_concl₀` of `TC0SubExp/ArithImpl/ModLaws.lean` is the same fact for a list
-- HINT: built with two `flatMap`s.)
@[blueprint "aux:arithimpl-pmm-mem-resmul-concl"
  (statement := /-- For $a_0,s<q$ the sequent
    $([X]^K_q=a_0),([Y]^n_q=s)\Rightarrow([\mathrm{umul}_{b,K}(X,Y)]^n_q=a_0s\bmod q)$ is a
    conclusion of the law of the residue of a product. -/)]
theorem prodMagRes_mem_resMulLaw_concl {q : ℕ} (b K : ℕ) (X Y : BitSeq V) (a a' n : ℕ)
    {a₀ s : ℕ} (ha : a₀ < q) (hs : s < q) :
    ([resIs q X K a₀, resIs q Y n s] ⟹ [resIs q (umulB b K X Y) n (a₀ * s % q)]) ∈
      (resMulLaw q b K X Y a a' n).concl := by
  rw [resMulLaw]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a₀, ha, s, hs, rfl⟩

@[blueprint "aux:arithimpl-pmm-mem-fachyps"
  (statement := /-- For a factor $Z$ of the list $\mathbf Z$ and $N'\le N$, the sequents
    $Z_i\Rightarrow$, $B\le i<N'$, belong to $\mathrm{Fac}_{B,N}(\mathbf Z)$. -/)]
theorem prodMagHigh_mem_prodFacHyps {Zs : List (BitSeq V)} {Z : BitSeq V} (hZ : Z ∈ Zs)
    {B N' N : ℕ} (hN : N' ≤ N) {S : Sequent V} (hS : S ∈ BitSeq.zeroSeqs Z B N') :
    S ∈ prodFacHyps Zs B N := by
  obtain ⟨i, h1, h2, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
  exact List.mem_flatMap.2 ⟨Z, hZ, BitSeq.mem_zeroSeqs.2 ⟨i, h1, lt_of_lt_of_le h2 hN, rfl⟩⟩

-- HINT: [C] an induction on the list `Zs`. By definition (`unfold prodFacHyps`),
-- HINT: `prodFacHyps Zs B N` is `Zs.flatMap fun Y => BitSeq.zeroSeqs Y B N`. In the step use
-- HINT: `List.flatMap_cons`, `List.length_append`, `List.length_cons`,
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`
-- HINT: and `Nat.succ_mul : succ n * m = n * m + m`, then `omega` (`N - B ≤ N`). The same
-- HINT: induction is `umulZero_length_usumZeroLaw_hyps` of
-- HINT: `TC0SubExp/ArithImpl/MulLawsUnsigned.lean` (there the lists are `BitSeq.zeroSeqs X 0 n`).
@[blueprint "aux:arithimpl-pmm-length-fachyps"
  (statement := /-- The list $\mathrm{Fac}_{B,N}(\mathbf Z)$ for $j$ factors has at most $jN$
    sequents. -/)]
theorem prodMagHigh_length_prodFacHyps (Zs : List (BitSeq V)) (B N : ℕ) :
    (prodFacHyps Zs B N).length ≤ Zs.length * N := by
  induction Zs with
  | nil => simp [prodFacHyps]
  | cons Z Zs ih =>
    unfold prodFacHyps
    rw [List.flatMap_cons, List.length_append, List.length_cons, BitSeq.length_zeroSeqs]
    have h1 : N - B ≤ N := Nat.sub_le _ _
    have h2 : (List.flatMap (fun Y => BitSeq.zeroSeqs Y B N) Zs).length ≤ Zs.length * N := by
      have := ih; unfold prodFacHyps at this; exact this
    have : (Zs.length + 1) * N = Zs.length * N + N := by ring
    omega

-- HINT: [C] a fact about the binary digits of the number `1`; no induction.
-- HINT: `Nat.testBit_lt_two_pow : x < 2 ^ i → x.testBit i = false` at `x := 1`; the side
-- HINT: condition `1 < 2 ^ i` for `1 ≤ i` follows from
-- HINT: `Nat.one_lt_two_pow : n ≠ 0 → 1 < 2 ^ n` (or from `Nat.pow_le_pow_right : n > 0 → m ≤ k →
-- HINT: n ^ m ≤ n ^ k` at the exponents `1 ≤ i` and `2 ^ 1 = 2`).
@[blueprint "aux:arithimpl-pmm-testbit-one"
  (statement := /-- The binary digits $i\ge1$ of the number $1$ are $0$. -/)]
theorem prodMagHigh_testBit_one {i : ℕ} (hi : 1 ≤ i) : Nat.testBit 1 i = false := by
  exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))

end Structure

/-! ### Sizes and depths of the operands, numbers of hypotheses -/

section Bounds

variable {V : Type u}

/-- The size bound of a bit of the iterated product `prodMagW qs W Zs` over a basis with size
parameter at most `m`, for at most `m` factors of which `W ≤ m` bits of size at most `M` are
read. -/
@[blueprint "aux:arithimpl-pmm-fsize"
  (statement := /-- $\mathrm{prodMagResFSize}(m,M):=\mathrm{indReconSeqSize}(m,
    \mathrm{indProdResSize}(m,\mathrm{indResIsSize}(m,M)))$: the bound for the size of a bit of
    $\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$ with $N_{\mathbf q},W,j\le m$ and factors of size
    $\le M$. -/)]
def prodMagResFSize (m M : ℕ) : ℕ := indReconSeqSize m (indProdResSize m (indResIsSize m M))

@[blueprint "aux:arithimpl-pmm-polybdd-fsize"
  (statement := /-- $\mathrm{prodMagResFSize}$ is polynomially bounded. -/)]
theorem polyBdd_prodMagResFSize : PolyBdd prodMagResFSize := by
  unfold prodMagResFSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) =>
    `(tactic| with_reducible apply PolyBdd.comp polyBdd_prodMagResFSize)

@[blueprint "aux:arithimpl-pmm-prodres-bdd"
  (statement := /-- For $1\le q\le m$, $W\le m$ and at most $m$ factors whose first $W$ bits
    have size $\le M$ and depth $\le e$: the formulas $\pi_r$ of the residue modulo $q$ of the
    product of their residue indicators have size
    $\le\mathrm{indProdResSize}(m,\mathrm{indResIsSize}(m,M))$ and depth $\le e+10$. -/)]
theorem prodMagRes_prodRes_bdd {q W m M e : ℕ} {Zs : List (BitSeq V)} (hq : 0 < q)
    (hqm : q ≤ m) (hW : W ≤ m) (hl : Zs.length ≤ m) (hZ : ∀ Y ∈ Zs, BitSeq.Bounded Y W M e)
    (r : ℕ) :
    (prodRes q (Zs.map fun Y => resIs q Y W) r).size ≤
        indProdResSize m (indResIsSize m M) ∧
      (prodRes q (Zs.map fun Y => resIs q Y W) r).depth ≤ e + 10 :=
  bdd_mono (size_depth_prodRes_le hq
    (fun ρ hρ a _ => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hρ
      exact size_depth_resIs_le hq (hZ Y hY) hW hqm a)
    (by rw [List.length_map]; exact hl) hqm r)

@[blueprint "aux:arithimpl-pmm-prodmagw-bdd"
  (statement := /-- For a list $\mathbf q$ of positive numbers with $N_{\mathbf q}\le m$,
    $W\le m$ and at most $m$ factors whose first $W$ bits have size $\le M$ and depth $\le e$:
    every bit of $\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$ has size
    $\le\mathrm{prodMagResFSize}(m,M)$ and depth $\le e+32$. -/)]
theorem prodMagRes_prodMagW_bdd {qs : List ℕ} {W m M e : ℕ} {Zs : List (BitSeq V)}
    (hpos : ∀ q ∈ qs, 0 < q) (hm : reconParam qs ≤ m) (hW : W ≤ m) (hl : Zs.length ≤ m)
    (hZ : ∀ Y ∈ Zs, BitSeq.Bounded Y W M e) (i : ℕ) :
    (prodMagW qs W Zs i).size ≤ prodMagResFSize m M ∧ (prodMagW qs W Zs i).depth ≤ e + 32 :=
  bdd_mono ((size_depth_reconSeq_le hpos hm fun q hq r _ =>
    prodMagRes_prodRes_bdd (hpos q hq)
      (((reconParam_bounds hpos).2.2.1 q hq).trans hm) hW hl hZ r).2 i) le_rfl

-- HINT: [B] template: `umulRing_bounded_umulB` of `TC0SubExp/ArithImpl/MulLawsRing.lean`, which
-- HINT: is this statement for operands that are bounded up to a horizon:
-- HINT: `theorem umulRing_bounded_umulB {X Y : BitSeq V} {b B n N M e : ℕ}
-- HINT:     (hX : BitSeq.Bounded X B M e) (hY : BitSeq.Bounded Y (n + b) M e) (hB : B ≤ N)
-- HINT:     (hb : 2 ^ b ≤ N) (hn : n ≤ N) :
-- HINT:     BitSeq.Bounded (umulB b B X Y) n (umulRingSize N (2 * M + 1)) (e + 12)`.
-- HINT: Here the operands are bounded at every position; `BitSeq.Bounded X k M e` is by
-- HINT: definition `∀ i < k, (X i).size ≤ M ∧ (X i).depth ≤ e`.
@[blueprint "aux:arithimpl-pmm-umulb-bdd"
  (statement := /-- For bit sequences $F,Z$ of size $\le M$ and depth $\le e$ at every position
    and $K,2^b,n\le m$: the product $\mathrm{umul}_{b,K}(F,Z)$ is
    $(n,\mathrm{umulRingSize}(m,2M+1),e+12)$-bounded. -/)]
theorem prodMagRes_umulB_bdd {F Z : BitSeq V} {b K n m M e : ℕ}
    (hF : ∀ i, (F i).size ≤ M ∧ (F i).depth ≤ e) (hZ : ∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e)
    (hK : K ≤ m) (hb : 2 ^ b ≤ m) (hn : n ≤ m) :
    BitSeq.Bounded (umulB b K F Z) n (umulRingSize m (2 * M + 1)) (e + 12) := by
  refine umulRing_bounded_umulB (X := F) (Y := Z) (b := b) (B := K) (n := n) (N := m)
    (M := M) (e := e) ?_ ?_ hK hb hn
  · intro i _
    exact hF i
  · intro i _
    exact hZ i

-- HINT: [B] template: `resStep_modList_bdd` of `TC0SubExp/ArithImpl/ModLaws.lean`, which has
-- HINT: the same statement (this file states it again under its own name, because that file
-- HINT: was being rebuilt when this one was written):
-- HINT: `theorem resStep_modList_bdd (q : ℕ) {X : BitSeq V} {W M e : ℕ}
-- HINT:   (hX : BitSeq.Bounded X W M e) : ∀ A ∈ modList q X W, A.size ≤ M ∧ A.depth ≤ e`.
-- HINT: Every member of the list is a bit below `W`:
-- HINT: `mem_modList {q : ℕ} {X : BitSeq V} {n : ℕ} {A : Formula V} (h : A ∈ modList q X n) :
-- HINT:   ∃ k < n, A = X k` (`ModSem.lean`); `BitSeq.Bounded X W M e` is by definition
-- HINT: `∀ k < W, (X k).size ≤ M ∧ (X k).depth ≤ e`.
@[blueprint "aux:arithimpl-pmm-modlist-bdd"
  (statement := /-- If $X$ is $(W,M,e)$-bounded, every formula of the weighted list
    $\mathrm{ml}_q(X;W)$ has size $\le M$ and depth $\le e$. -/)]
theorem prodMagRes_modList_bdd (q : ℕ) {X : BitSeq V} {W M e : ℕ}
    (hX : BitSeq.Bounded X W M e) : ∀ A ∈ modList q X W, A.size ≤ M ∧ A.depth ≤ e := by
  intro A hA
  obtain ⟨k, hk, rfl⟩ := mem_modList hA
  exact hX k hk

@[blueprint "aux:arithimpl-pmm-length-reshigh-hyps"
  (statement := /-- The law of the false high bits of a residue at the widths $W\le W'$ has at
    most $W'$ hypothesis sequents. -/)]
theorem prodMagRes_length_resHighLaw_hyps (q : ℕ) (X : BitSeq V) (W W' : ℕ) :
    (resHighLaw q X W W').hyps.length ≤ W' := by
  simp only [resHighLaw, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `prodMagRes_length_resHighLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`); here the hypotheses
-- HINT: of the law are `BitSeq.zeroSeqs X a K ++ BitSeq.zeroSeqs Y a' n`: add
-- HINT: `List.length_append : (as ++ bs).length = as.length + bs.length` to the `simp only` set.
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-pmm-length-resmul-hyps"
  (statement := /-- The law of the residue of a product with $K$ partial products at the
    horizon $n$ has at most $K+n$ hypothesis sequents. -/)]
theorem prodMagRes_length_resMulLaw_hyps (q b K : ℕ) (X Y : BitSeq V) (a a' n : ℕ) :
    (resMulLaw q b K X Y a a' n).hyps.length ≤ K + n := by
  simp only [resMulLaw, List.length_append, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `prodMagRes_length_resHighLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`); here the hypotheses
-- HINT: of the law are `BitSeq.zeroSeqs X W n` (by definition of `ultConstLowLaw`).
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-pmm-length-ultconstlow-hyps"
  (statement := /-- The law \emph{bit length gives a bound} at the horizon $n$ has at most
    $n$ hypothesis sequents. -/)]
theorem prodMagStep_length_ultConstLowLaw_hyps (X : BitSeq V) (W c n : ℕ) :
    (ultConstLowLaw X W c n).hyps.length ≤ n := by
  simp only [ultConstLowLaw, BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `prodMagRes_length_resHighLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`); here the hypotheses
-- HINT: of the law are `BitSeq.zeroSeqs U (Nat.clog 2 qs.prod) (reconBits qs) ++
-- HINT: [[] ⟹ [ult U (BitSeq.ofNat qs.prod) (reconBits qs)]]`: add `List.length_append`,
-- HINT: `List.length_cons`, `List.length_nil` to the `simp only` set.
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-pmm-length-reconunique-hyps"
  (statement := /-- The law of the injectivity of the residue representation over a basis with
    horizon $n$ has at most $n+1$ hypothesis sequents. -/)]
theorem prodMagStep_length_reconUniqueLaw_hyps (qs : List ℕ) (U : BitSeq V) :
    (reconUniqueLaw qs U).hyps.length ≤ reconBits qs + 1 := by
  simp only [reconUniqueLaw, List.length_append, List.length_cons, List.length_nil,
    BitSeq.length_zeroSeqs]
  omega

-- HINT: [A] same shape as `prodMagRes_length_resHighLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and the lengths of the lists, then `omega`); here the hypotheses
-- HINT: of the law are `BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs) ++
-- HINT: BitSeq.zeroSeqs Z B N`: add `List.length_append` to the `simp only` set.
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`.
@[blueprint "aux:arithimpl-pmm-length-prodmagstep-hyps"
  (statement := /-- The step law of the iterated product over a basis with horizon $n$, with
    the horizon $N$ of the hypotheses on the new factor, has at most $n+N$ hypothesis
    sequents. -/)]
theorem prodMagHigh_length_prodMagStepLaw_hyps (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V)
    (Zs : List (BitSeq V)) (N : ℕ) :
    (prodMagStepLaw qs W b K B Z Zs N).hyps.length ≤ reconBits qs + N := by
  simp only [prodMagStepLaw, List.length_append, BitSeq.length_zeroSeqs]
  omega

end Bounds

/-! ### General forms used in the chain -/

-- GENERAL: (it belongs next to `resHighLaw_derivable`)
@[blueprint "aux:arithimpl-pmm-reshigh-two"
  (statement := /-- \emph{Two reading widths of a residue.} There is $c$ such that for
    $1\le q\le m$, $a\le W,W'\le m$, a bit sequence $X$ that is $(W,M,e)$- and
    $(W',M,e)$-bounded, $D\ge e+10$ and every $\mathcal H$ from which $X_i\Rightarrow$
    ($a\le i<W$ and $a\le i<W'$) are derivable with depth $D$ and size $t$:
    $([X]^W_q=r)\Leftrightarrow([X]^{W'}_q=r)$ ($r<q$) is derivable from $\mathcal H$ with
    depth $D$ and size $c\,((m+1)(M+t+1))^c$ (both are equivalent to $[X]^a_q=r$). -/)]
theorem prodMagRes_resHighTwo_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (q : ℕ) (X : BitSeq V) (a W W' m M e D t : ℕ), 1 ≤ q → a ≤ W → a ≤ W' → W ≤ m → W' ≤ m →
    q ≤ m → BitSeq.Bounded X W M e → BitSeq.Bounded X W' M e → e + 10 ≤ D →
    DerivesEach hyps D t (BitSeq.zeroSeqs X a W) →
    DerivesEach hyps D t (BitSeq.zeroSeqs X a W') →
    DerivesEach hyps D (c * ((m + 1) * (M + t + 1)) ^ c)
      (BitSeq.eqSeqs (resIs q X W) (resIs q X W') q) := by
  obtain ⟨c₁, hH⟩ := resHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps q X a W W' m M e D t hq haW
    haW' hWm hWm' hqm hX hX' hD h₁ h₂ => ?main⟩
  case main =>
    /-- All sizes are expressed in $m$ and in $M_1=M+t$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    /-- $([X]^W_q=r)\Leftrightarrow([X]^a_q=r)$ and the same for $W'$. -/
    have s₁ : DerivesEach hyps D _ (BitSeq.eqSeqs (resIs q X W) (resIs q X a) q) :=
      ((hH q X a W M e hq haW hX).of_le le_rfl
        (polyBound_mono (n' := 2 * m) (M' := M₁) (by omega) (by omega))).apply (r := m) hD
        ((prodMagRes_length_resHighLaw_hyps q X a W).trans hWm)
        (h₁.mono_bounds le_rfl (by omega : t ≤ M₁))
    have s₂ : DerivesEach hyps D _ (BitSeq.eqSeqs (resIs q X W') (resIs q X a) q) :=
      ((hH q X a W' M e hq haW' hX').of_le le_rfl
        (polyBound_mono (n' := 2 * m) (M' := M₁) (by omega) (by omega))).apply (r := m) hD
        ((prodMagRes_length_resHighLaw_hyps q X a W').trans hWm')
        (h₂.mono_bounds le_rfl (by omega : t ≤ M₁))
    have fin := s₁.eqSeqs_trans s₂.eqSeqs_symm
    exact fin
  case hf => poly_bdd

-- GENERAL: (it belongs next to `umulHighLaw_derivable`)
@[blueprint "aux:arithimpl-pmm-umulhigh-width"
  (statement := /-- \emph{The width of a product whose first operand is shorter than the
    number of partial products.} There is $c$ such that for $1\le b$, $a\le K\le2^b$,
    $n,K,2^b\le m$, bit sequences $F,Z$ of size $\le M$ and depth $\le e$ at every position,
    $D\ge e+43$ and every $\mathcal H$ from which $F_i\Rightarrow$ ($a\le i<K$) and
    $Z_i\Rightarrow$ ($B\le i<n$) are derivable with depth $D$ and size $t$: the sequents
    $\mathrm{umul}_{b,K}(F,Z)_i\Rightarrow$, $a+B\le i<n$, are derivable from $\mathcal H$ with
    depth $D$ and size $c\,((m+1)(M+t+1))^c$ (the partial products of the false bits are
    dropped, then the exact width of a product with $a$ partial products). -/)]
theorem prodMagRes_umulHigh_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (b K : ℕ) (F Z : BitSeq V) (a B n m M e D t : ℕ), 1 ≤ b → K ≤ 2 ^ b → a ≤ K → n ≤ m →
    K ≤ m → 2 ^ b ≤ m → (∀ i, (F i).size ≤ M ∧ (F i).depth ≤ e) →
    (∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e) → e + 43 ≤ D →
    DerivesEach hyps D t (BitSeq.zeroSeqs F a K) →
    DerivesEach hyps D t (BitSeq.zeroSeqs Z B n) →
    DerivesEach hyps D (c * ((m + 1) * (M + t + 1)) ^ c)
      (BitSeq.zeroSeqs (umulB b K F Z) (a + B) n) := by
  obtain ⟨c₁, hW⟩ := umulWidthLaw_derivable.{u}
  obtain ⟨c₂, hHi⟩ := umulHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps b K F Z a B n m M e D t hb hK
    haK hnm hKm hbm hF hZ hD h₁ h₂ => ?main⟩
  case main =>
    /-- All sizes are expressed in $m$ and in $M_1=M+t$; $b_0=b(a)$ is the block length for
    $a$ partial products. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hb0 := one_le_sumBlock a
    have hb1 := le_two_pow_sumBlock a
    have hb2 := two_pow_sumBlock_le a
    /-- $\mathrm{umul}_{b,K}(F,Z)\equiv_n\mathrm{umul}_{b_0,a}(F,Z)$: the bits $a\le i<K$ of
    $F$ are false. -/
    have s₁ := ((hW (sumBlock a) b a K F Z n M e hb0 hb haK hb1 hK (fun i _ => hF i)
      (fun i _ => hZ i)).of_le le_rfl
        (polyBound_mono (n' := 5 * m + 2) (M' := M₁) (by omega) (by omega))).apply
        (hyps := hyps) (D := D) (r := m) (by omega)
        ((mulSigned_length_umulWidthLaw_hyps _ _ _ _ _ _ _).trans hKm)
        (h₁.mono_bounds le_rfl (by omega : t ≤ M₁))
    /-- $\mathrm{umul}_{b_0,a}(F,Z)$ has no bits from $a+B$ on. -/
    have s₂ := ((hHi (sumBlock a) a F Z B n M e hb0 hb1 (fun i _ => hF i)
      (fun i _ => hZ i)).of_le le_rfl
        (polyBound_mono (n' := 5 * m + 2) (M' := M₁) (by omega) (by omega))).apply
        (hyps := hyps) (D := D) (r := m) (by omega)
        ((mulSigned_length_umulHighLaw_hyps _ _ _ _ _ _).trans hnm)
        (h₂.mono_bounds le_rfl (by omega : t ≤ M₁))
    have fin := s₁.zeroSeqs_of_eqSeqs_zeroSeqs s₂
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-pmm-zeroseqs-extend"
  (statement := /-- \emph{Beyond the horizon the iterated product has no bits.} If
    $F_i\Rightarrow$, $a\le i<n_{\mathbf q}$, are derivable with depth $D\ge1$ and size $t$
    for $F=\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$, then $F_i\Rightarrow$, $a\le i<K$, are
    derivable with size $t+2$, for every $K$ (the bits from $n_{\mathbf q}$ on are the formula
    $\bot$). -/)]
theorem prodMagRes_zeroSeqs_extend {V : Type u} {hyps : Set (Sequent V)} (qs : List ℕ)
    (W : ℕ) (Zs : List (BitSeq V)) {a D t : ℕ} (K : ℕ) (hD : 1 ≤ D)
    (h : DerivesEach hyps D t (BitSeq.zeroSeqs (prodMagW qs W Zs) a (reconBits qs))) :
    DerivesEach hyps D (t + 2) (BitSeq.zeroSeqs (prodMagW qs W Zs) a K) :=
  DerivesEach.zeroSeqs fun i hai _ => by
    by_cases hin : i < reconBits qs
    · exact (h.zeroSeqs_bit hai hin).mono_bounds le_rfl (by omega)
    · exact ((Derives.bot_nil.mono_depth (d' := D)).zero_congr
        (prodMagRes_prodMagW_of_le qs W Zs (not_lt.1 hin)).symm).mono_bounds le_rfl (by omega)

-- GENERAL: (it belongs next to `resMulLaw_derivable`)
@[blueprint "aux:arithimpl-pmm-resmul-mulind"
  (statement := /-- \emph{The residue of a product, as an equivalence of families.} There is
    $c$ such that for $1\le q\le m$, $1\le b$, $K\le2^b$, $a+B<n$, $n,K,2^b\le m$, bit
    sequences $F,Z$ of size $\le M$ and depth $\le e$ at every position, $D\ge e+46$ and every
    $\mathcal H$ from which $F_i\Rightarrow$ ($a\le i<K$) and $Z_i\Rightarrow$ ($B\le i<n$)
    are derivable with depth $D$ and size $t$:
    \[ \bigl(([F]^K_q=\cdot)\cdot_q([Z]^n_q=\cdot)\bigr)_r\Leftrightarrow
       \bigl([\mathrm{umul}_{b,K}(F,Z)]^n_q=r\bigr)\qquad(r<q) \]
    is derivable from $\mathcal H$ with depth $D$ and size $c\,((m+1)(M+t+1))^c$. (Flat case
    distinction over the residues $(a_0,s)$ of $F$ and $Z$; in a case the law of the residue
    of a product gives the residue $a_0s\bmod q$ of the product, and both families are
    decided.) -/)]
theorem prodMagRes_mulInd_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (q b K : ℕ) (F Z : BitSeq V) (a B n m M e D t : ℕ), 1 ≤ q → 1 ≤ b → K ≤ 2 ^ b →
    a + B < n → n ≤ m → K ≤ m → 2 ^ b ≤ m → q ≤ m →
    (∀ i, (F i).size ≤ M ∧ (F i).depth ≤ e) → (∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e) →
    e + 46 ≤ D → DerivesEach hyps D t (BitSeq.zeroSeqs F a K) →
    DerivesEach hyps D t (BitSeq.zeroSeqs Z B n) →
    DerivesEach hyps D (c * ((m + 1) * (M + t + 1)) ^ c)
      (BitSeq.eqSeqs (mulInd q (resIs q F K) (resIs q Z n))
        (resIs q (umulB b K F Z) n) q) := by
  obtain ⟨c₁, hRM⟩ := resMulLaw_derivable.{u}
  obtain ⟨c₂, hOH⟩ := modOneHotLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps q b K F Z a B n m M e D t hq hb
    hK hab hnm hKm hbm hqm hF hZ hD h₁ h₂ => ?main⟩
  case main =>
    /-- All sizes are expressed in $m$ and in $M_1=M+t$. Notation:
    $U=\mathrm{umul}_{b,K}(F,Z)$, which is $(n,\cdot,e+12)$-bounded; the three families of
    residue indicators have size $\le R$ and depth $\le e+16$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hF₁ : ∀ i, (F i).size ≤ M₁ ∧ (F i).depth ≤ e := fun i => bdd_mono (hF i)
    have hZ₁ : ∀ i, (Z i).size ≤ M₁ ∧ (Z i).depth ≤ e := fun i => bdd_mono (hZ i)
    have bU := prodMagRes_umulB_bdd (b := b) (K := K) (n := n) hF₁ hZ₁ hKm hbm hnm
    obtain ⟨R, hR⟩ : ∃ R, R = indResIsSize m M₁ +
        indResIsSize m (umulRingSize m (2 * M₁ + 1)) := ⟨_, rfl⟩
    have bRF : ∀ r < q, (resIs q F K r).size ≤ R ∧ (resIs q F K r).depth ≤ e + 16 :=
      fun r _ => bdd_mono (size_depth_resIs_le hq (fun i _ => hF₁ i) hKm hqm r)
    have bRZ : ∀ r < q, (resIs q Z n r).size ≤ R ∧ (resIs q Z n r).depth ≤ e + 16 :=
      fun r _ => bdd_mono (size_depth_resIs_le hq (fun i _ => hZ₁ i) hnm hqm r)
    have bRU : ∀ r < q, (resIs q (umulB b K F Z) n r).size ≤ R ∧
        (resIs q (umulB b K F Z) n r).depth ≤ e + 16 :=
      fun r _ => bdd_mono (size_depth_resIs_le hq bU hnm hqm r)
    have bmul : ∀ r < q,
        (mulInd q (resIs q F K) (resIs q Z n) r).size ≤ m * (m * (2 * R + 1)) + 1 + R ∧
          (mulInd q (resIs q F K) (resIs q Z n) r).depth ≤ D := fun r _ =>
      bdd_mono (size_depth_mulInd_le bRF bRZ r)
        ((Nat.add_le_add_right (Nat.mul_le_mul hqm (Nat.mul_le_mul_right _ hqm)) 1).trans
          (Nat.le_add_right _ _)) (by omega)
    /-- The lines of the law of the residue of a product:
    $([F]^K_q=a_0),([Z]^n_q=s)\Rightarrow([U]^n_q=a_0s\bmod q)$. -/
    have lines := ((hRM q b K F Z a B n M₁ e hq hb hK hab (fun i _ => hF₁ i) hZ₁).of_le le_rfl
      (polyBound_mono (n' := 4 * m) (M' := M₁) (by omega) le_rfl)).apply (hyps := hyps)
      (D := D) (r := 2 * m) hD
      ((prodMagRes_length_resMulLaw_hyps q b K F Z a B n).trans (by omega))
      ((h₁.mono_bounds le_rfl (by omega : t ≤ M₁)).append
        (h₂.mono_bounds le_rfl (by omega : t ≤ M₁)))
    /-- The three families of residue indicators are indicator families. -/
    have hlen : ∀ (X : BitSeq V) (k : ℕ), k ≤ m → (modList q X k).length + q ≤ m * m + m :=
      fun X k hk => Nat.add_le_add ((length_modList_le hq X k).trans
        (Nat.mul_le_mul hk ((Nat.sub_le _ _).trans hqm))) hqm
    have oneF : DerivesEach hyps D _ (oneHotSeqs (resIs q F K) q) :=
      ((hOH q (modList q F K) M₁ e hq (prodMagRes_modList_bdd q fun i _ => hF₁ i)).of_le
        (d' := D) (by omega) (polyBound_mono (n' := m * m + m) (hlen F K hKm) le_rfl)).apply_nil
        rfl
    have oneZ : DerivesEach hyps D _ (oneHotSeqs (resIs q Z n) q) :=
      ((hOH q (modList q Z n) M₁ e hq (prodMagRes_modList_bdd q fun i _ => hZ₁ i)).of_le
        (d' := D) (by omega) (polyBound_mono (n' := m * m + m) (hlen Z n hnm) le_rfl)).apply_nil
        rfl
    have oneU : DerivesEach hyps D _ (oneHotSeqs (resIs q (umulB b K F Z) n) q) :=
      ((hOH q (modList q (umulB b K F Z) n) (umulRingSize m (2 * M₁ + 1)) (e + 12) hq
        (prodMagRes_modList_bdd q bU)).of_le (d' := D) (by omega)
        (polyBound_mono (n' := m * m + m) (hlen _ n hnm) le_rfl)).apply_nil rfl
    /-- The cases $(a_0,s)$: two cuts with the line of the law give
    $\Rightarrow([U]^n_q=a_0s\bmod q)$; then the residues of $U$ and the product of the two
    families are decided in the same way. -/
    have fin := DerivesEach.by_cases_oneHot₂_decSeq (resIs q F K) (resIs q Z n) oneF oneZ
      (fun r hr => (bRF r hr).1) (fun r hr => (bRZ r hr).1) hq hq hqm hqm
      fun a₀ ha s hs sa sb =>
        have hH' : hyps ⊆ insert ([] ⟹ [resIs q Z n s])
            (insert ([] ⟹ [resIs q F K a₀]) hyps) :=
          (Set.subset_insert _ _).trans (Set.subset_insert _ _)
        have c1 := ((sa a₀ ha).of_decSeq_pos rfl).cut_append_le (Γ₁ := []) (Δ₁ := [])
          (Γ₂ := [resIs q Z n s]) (Δ₂ := [resIs q (umulB b K F Z) n (a₀ * s % q)])
          ((lines.mono_hyps hH') _ (prodMagRes_mem_resMulLaw_concl b K F Z a B n ha hs))
        have c2 := ((sb s hs).of_decSeq_pos rfl).cut_append_le (Γ₁ := []) (Δ₁ := [])
          (Γ₂ := []) (Δ₂ := [resIs q (umulB b K F Z) n (a₀ * s % q)]) c1
        DerivesEach.eqSeqs (X := mulInd q (resIs q F K) (resIs q Z n))
          (Y := resIs q (umulB b K F Z) n) (n := q) fun r hr =>
            DerivesEach.iffSeqs_of_decSeq
              (Derives.decSeq_mulInd (m := m) (M := R) (e := e + 16) r sa sb ha hs bRF bRZ hqm
                (by omega))
              ((oneU.mono_hyps hH').oneHot_decSeq c2 (Nat.mod_lt _ hq) hr)
              eq_comm (bmul r hr) (bdd_mono (bRU r hr))
    subst hR
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-pmm-res-prodmagw"
  (statement := /-- \emph{The residues of the iterated product.} There is $c$ such that for a
    basis $\mathbf q$ with horizon $n$, a prime $q$ of it, $a\le K$, $a\le n$,
    $N_{\mathbf q},W,K,j\le m$, $j$ factors of size $\le M$ and depth $\le e$ at every
    position, $F=\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$, $D\ge e+56$ and every $\mathcal H$
    from which $F_i\Rightarrow$ ($a\le i<n$) are derivable with depth $D$ and size $t$:
    $([F]^K_q=r)\Leftrightarrow\pi_r$ ($r<q$), where $\pi$ is the residue modulo $q$ of the
    product of the residue indicators of the factors, is derivable from $\mathcal H$ with depth
    $D$ and size $c\,((m+1)(M+t+1))^c$ (the two reading widths $K$ and $n$ of $F$, and the
    residues of a reconstruction, whose hypotheses are the laws \emph{exactly one residue of
    the product} for the primes of the basis). -/)]
theorem prodMagRes_resProd_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (qs : List ℕ) (W K a q : ℕ) (Zs : List (BitSeq V)) (m M e D t : ℕ), CRT.IsBasis qs →
    q ∈ qs → a ≤ K → a ≤ reconBits qs → reconParam qs ≤ m → W ≤ m → K ≤ m → Zs.length ≤ m →
    (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) → e + 56 ≤ D →
    DerivesEach hyps D t (BitSeq.zeroSeqs (prodMagW qs W Zs) a (reconBits qs)) →
    DerivesEach hyps D (c * ((m + 1) * (M + t + 1)) ^ c)
      (BitSeq.eqSeqs (resIs q (prodMagW qs W Zs) K)
        (prodRes q (Zs.map fun Y => resIs q Y W)) q) := by
  obtain ⟨c₁, hT⟩ := prodMagRes_resHighTwo_derivesEach.{u}
  obtain ⟨c₂, hRR⟩ := reconResLaw_derivable.{u}
  obtain ⟨c₃, hPO⟩ := prodResOneHotLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps qs W K a q Zs m M e D t hqs hq
    haK han hm hWm hKm hl hbd hD h₁ => ?main⟩
  case main =>
    /-- All sizes are expressed in $m$ and in $M_1=M+t$. The bits of $F$ have depth
    $\le e+32$, the families $\pi^{(q')}$ depth $\le e+10$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc m M₁)
    have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
    obtain ⟨hn, hlen, hmem, -⟩ := reconParam_bounds hpos
    have hbd₁ : ∀ Y ∈ Zs, BitSeq.Bounded Y W M₁ e := fun Y hY i _ => bdd_mono (hbd Y hY i)
    have bF : ∀ i, (prodMagW qs W Zs i).size ≤ prodMagResFSize m M₁ ∧
        (prodMagW qs W Zs i).depth ≤ e + 32 :=
      fun i => prodMagRes_prodMagW_bdd hpos hm hWm hl hbd₁ i
    have bρ : ∀ q' ∈ qs, ∀ r < q',
        (prodRes q' (Zs.map fun Y => resIs q' Y W) r).size ≤
            indProdResSize m (indResIsSize m M₁) ∧
          (prodRes q' (Zs.map fun Y => resIs q' Y W) r).depth ≤ e + 10 :=
      fun q' hq' r _ =>
        prodMagRes_prodRes_bdd (hpos q' hq') ((hmem q' hq').trans hm) hWm hl hbd₁ r
    /-- $([F]^K_q=r)\Leftrightarrow([F]^n_q=r)$: the bits of $F$ from $a$ on are false. -/
    have s₁ := hT hyps q (prodMagW qs W Zs) a K (reconBits qs) m (prodMagResFSize m M₁)
      (e + 32) D (M₁ + 2) (hpos q hq) haK han hKm (hn.trans hm) ((hmem q hq).trans hm)
      (fun i _ => bF i) (fun i _ => bF i) (by omega)
      (prodMagRes_zeroSeqs_extend qs W Zs K (by omega)
        (h₁.mono_bounds le_rfl (by omega : t ≤ M₁)))
      (h₁.mono_bounds le_rfl (by omega : t ≤ M₁ + 2))
    /-- The hypotheses of the law of the residues of the reconstruction: for every prime $q'$
    of the basis the residue of the product modulo $q'$ is an indicator family. -/
    have hone : DerivesEach hyps D (c₃ * ((2 * m + 1) * (indResIsSize m M₁ + 1)) ^ c₃)
        (qs.flatMap fun q' => oneHotSeqs (prodRes q' (Zs.map fun Y => resIs q' Y W)) q') :=
      fun P hP => by
        obtain ⟨q', hq', hP'⟩ := List.mem_flatMap.1 hP
        have hq'm : q' ≤ m := (hmem q' hq').trans hm
        exact (((hPO q' (Zs.map fun Y => resIs q' Y W) (indResIsSize m M₁) (e + 4)
          (hqs.prime q' hq')
          (fun ρ hρ r _ => by
            obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hρ
            exact size_depth_resIs_le (hpos q' hq') (hbd₁ Y hY) hWm hq'm r)).of_le (d' := D)
          (by omega)
          (polyBound_mono (n' := 2 * m) (by rw [List.length_map]; omega) le_rfl)).apply_nil
          rfl) P hP'
    /-- $([F]^n_q=r)\Leftrightarrow\pi_r$: the residues of the reconstruction. -/
    have s₂ : DerivesEach hyps D _ (BitSeq.eqSeqs
        (resIs q (prodMagW qs W Zs) (reconBits qs))
        (prodRes q (Zs.map fun Y => resIs q Y W)) q) :=
      ((hRR qs (fun q' => prodRes q' (Zs.map fun Y => resIs q' Y W)) q
        (indProdResSize m (indResIsSize m M₁)) (e + 10) hqs hq bρ).of_le le_rfl
        (polyBound_mono (n' := m) hm le_rfl)).apply (r := m * (m * m + 1)) (by omega)
        ((length_flatMap_oneHotSeqs_le qs _ fun q' hq' => (hmem q' hq').trans hm).trans
          (Nat.mul_le_mul_right _ (hlen.trans hm)))
        hone
    have fin := s₁.eqSeqs_trans s₂
    exact fin
  case hf => poly_bdd

/-! ### The iterated product in one basis -/

-- PLAN (carried out, with the case distinction of step 5 moved into
-- `prodMagRes_mulInd_derivesEach`; steps 1–4 are `prodMagRes_mulInd_derivesEach`,
-- `prodMagRes_resProd_derivesEach`, `prodMagRes_resHighTwo_derivesEach`,
-- `prodMagRes_umulHigh_derivesEach`): `j := Zs.length`, `n := reconBits qs`,
-- `n₀ := Nat.clog 2 qs.prod`,
-- `F := prodMagW qs W Zs`, `U := umulB b K F Z`, `ρs := Zs.map fun Y => resIs q Y W`,
-- `π := prodRes q ρs`. Facts about the parameters: `(j + 1) B + 1 ≤ n₀ ≤ n - 2`
-- (`add_two_le_reconBits`).
--  1. The bits of `F` from `n` on are the formula `⊥` (`umodC_of_le`), so with the
--     hypothesis `F` has no bits in `[j B + 1, max K n)`.
--     `resMulLaw_derivable q b K F Z (j B + 1) B n`:
--     `[resIs q F K a₀, resIs q Z n s] ⟹ [resIs q U n (a₀ * s % q)]`.
--  2. `resIs q F K a₀ ⟺ resIs q F n a₀` (`resHighLaw_derivable` from `j B + 1`, twice)
--     `⟺ π a₀` (`reconResLaw_derivable qs (fun q' => prodRes q' (Zs.map (resIs q' · W))) q`;
--     its hypotheses are `prodResOneHotLaw_derivable` for every prime of the basis).
--  3. `resIs q Z n s ⟺ resIs q Z W s` (`resHighLaw_derivable` from `B`, twice).
--  4. `U` has no bits from `(j + 1) B + 1` on: `umulWidthLaw_derivable` (`U ≡ₙ umulB b₀
--     (j B + 1) F Z`, `b₀ = sumBlock (j B + 1)`: the bits `[j B + 1, K)` of `F` are false),
--     `umulHighLaw_derivable b₀ (j B + 1) F Z B n`, `DerivesEach.zeroSeqs_of_eqSeqs_zeroSeqs`.
--     Hence `resIs q U n₀ r ⟺ resIs q U n r` (`resHighLaw_derivable`).
--  5. Flat case distinction over the residues `(a₀, s)` of `F` and `Z`
--     (`DerivesEach.by_cases_oneHot₂_decSeq` with `modOneHotLaw_derivable` for the two
--     families `resIs q F K`, `resIs q Z n`). In a case: `resIs q U n (a₀ * s % q)` by 1,
--     hence `resIs q U n r` is decided for every `r` (`modOneHotLaw_derivable` for `U`,
--     `DerivesEach.oneHot_decSeq`), and so is `resIs q U n₀ r` (4); the families `π`
--     and `resIs q Z W` are in the decided states `a₀`, `s` (2, 3:
--     `Derives.decSeq_congr` through the equivalences), `Derives.decSeq_mulInd` decides
--     `mulInd q π (resIs q Z W) r` (true iff `a₀ * s % q = r`), and
--     `prodResConsLaw_derivable q (resIs q Z W) ρs` (hypotheses: `modOneHotLaw_derivable`)
--     turns it into `prodRes q (resIs q Z W :: ρs) r`. `DerivesEach.iffSeqs_of_decSeq`.
-- Depth: `resMulLaw` at operands of depth `e + 32` (`e + 78`); `reconResLaw` at families of
-- depth `e + 10` (`e + 56`); `resHighLaw` at `U` of depth `e + 44` (`e + 54`).
@[blueprint "lem:arith-prod-prodmagres-derivable"
  (statement := /-- \emph{The residues of one more factor, in PTK:} for a basis $\mathbf q$
    with $Q\ge2^{(j+1)B+1}$, a prime $q$ of it, $jB+1\le K\le2^b$, $b\ge1$, $B\le W$,
    $N\ge\max(W,n)$ and factors of size $\le M$ and depth $\le e$, the law of the residues of
    one more factor is derivable with depth $e+80$ and size
    $c\,((N_{\mathbf q}+W+K+2^b+j+1)(M+1))^c$. -/)]
theorem prodMagResLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs : List ℕ) (W b K B : ℕ)
    (Z : BitSeq V) (Zs : List (BitSeq V)) (N q M e : ℕ), CRT.IsBasis qs → q ∈ qs →
      2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b → Zs.length * B + 1 ≤ K →
      B ≤ W → max W (reconBits qs) ≤ N →
      (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (prodMagResLaw qs W b K B Z Zs N q).Derivable (e + 80)
        (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hMul⟩ := prodMagRes_mulInd_derivesEach.{u}
  obtain ⟨c₂, hRF⟩ := prodMagRes_resProd_derivesEach.{u}
  obtain ⟨c₃, hT⟩ := prodMagRes_resHighTwo_derivesEach.{u}
  obtain ⟨c₄, hUH⟩ := prodMagRes_umulHigh_derivesEach.{u}
  obtain ⟨c₅, hOH⟩ := modOneHotLaw_derivable.{u}
  obtain ⟨c₆, hPC⟩ := prodResConsLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs W b K B Z Zs N q M e hqs hq hQ hb
    hK hjK hBW hN hbd => ?main⟩
  case main =>
    /-- The size parameter is $m=N_{\mathbf q}+W+K+2^b+j$. Notation: $n=n_{\mathbf q}$,
    $n_0=\lceil\log_2Q\rceil$, $F=\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$ (depth $\le e+32$),
    $U=\mathrm{umul}_{b,K}(F,Z)$ (depth $\le e+44$), $\rho=([Z]^W_q=\cdot)$, $\pi$ the residue
    modulo $q$ of the product of the residue indicators of the old factors. The derivation has
    depth $e+78$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W + K + 2 ^ b + Zs.length := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
    obtain ⟨hn, -, hmem, -⟩ := reconParam_bounds hpos
    have hq0 : 0 < q := hpos q hq
    have hqm : q ≤ m := (hmem q hq).trans (by omega)
    have hn2 := add_two_le_reconBits hQ
    have hn0 := prodMagRes_le_clog hQ
    have hn0n : Nat.clog 2 qs.prod ≤ reconBits qs := by
      unfold reconBits
      omega
    have hjB : (Zs.length + 1) * B = Zs.length * B + B := by rw [Nat.add_mul, Nat.one_mul]
    have hnm : reconBits qs ≤ m := by omega
    have hNW : W ≤ N := (le_max_left _ _).trans hN
    have hNn : reconBits qs ≤ N := (le_max_right _ _).trans hN
    let H : Set (Sequent V) := {H | H ∈ (prodMagResLaw qs W b K B Z Zs N q).hyps}
    obtain ⟨S, hS⟩ : ∃ S, S = M + prodMagResFSize m M := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = indProdResSize m (indResIsSize m M) + indResIsSize m S :=
      ⟨_, rfl⟩
    have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e :=
      fun Y hY => hbd Y (List.mem_cons_of_mem _ hY)
    have bZ₀ : ∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e := hbd Z List.mem_cons_self
    have bF : ∀ i, (prodMagW qs W Zs i).size ≤ S ∧ (prodMagW qs W Zs i).depth ≤ e + 32 :=
      fun i => bdd_mono (prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos (by omega)
        (by omega) (by omega) (fun Y hY i _ => hbdZs Y hY i) i)
    have bZ : ∀ i, (Z i).size ≤ S ∧ (Z i).depth ≤ e + 32 := fun i => bdd_mono (bZ₀ i)
    have bU := prodMagRes_umulB_bdd (b := b) (K := K) (n := reconBits qs) (m := m) bF bZ
      (by omega) (by omega) hnm
    /-- The hypotheses of the law, and the bits of $F$ beyond the horizon. -/
    have hF : DerivesEach H (e + 80) (S + 1)
        (BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs)) :=
      (DerivesEach.zeroSeqs_of_hyps (fun P hP => List.mem_append_left _ hP)
        (fun i _ _ => bF i)).mono_depth
    have hZN : DerivesEach H (e + 80) (S + 1) (BitSeq.zeroSeqs Z B N) :=
      (DerivesEach.zeroSeqs_of_hyps (fun P hP => List.mem_append_right _ hP)
        (fun i _ _ => bZ i)).mono_depth
    have hFK := prodMagRes_zeroSeqs_extend qs W Zs K (by omega) hF
    have hZn := (hZN.zeroSeqs_mono le_rfl hNn).mono_bounds le_rfl
      (by omega : S + 1 ≤ S + 1 + 2)
    /-- Step 1: the residue of the product $U$ is the product of the residues of $F$ (first
    $K$ bits) and of $Z$ (first $n$ bits). -/
    have c_mul := hMul H q b K (prodMagW qs W Zs) Z (Zs.length * B + 1) B (reconBits qs) m S
      (e + 32) (e + 80) (S + 1 + 2) hq0 hb hK (by omega) hnm (by omega) (by omega) hqm bF bZ
      (by omega) hFK hZn
    /-- Step 2: the residue of $F$ is $\pi$. -/
    have c_F := hRF H qs W K (Zs.length * B + 1) q Zs m M e (e + 80) (S + 1) hqs hq hjK
      (by omega) (by omega) (by omega) (by omega) (by omega) hbdZs (by omega) hF
    /-- Step 3: the residue of $Z$ does not depend on the reading width. -/
    have c_Z := hT H q Z B (reconBits qs) W m S (e + 32) (e + 80) (S + 1) hq0 (by omega) hBW
      hnm (by omega) hqm (fun i _ => bZ i) (fun i _ => bZ i) (by omega)
      (hZN.zeroSeqs_mono le_rfl hNn) (hZN.zeroSeqs_mono le_rfl hNW)
    /-- Step 4: $U$ has no bits from $(j+1)B+1\le n_0$ on, so its residue does not depend on
    the reading width either. -/
    have hUhigh := hUH H b K (prodMagW qs W Zs) Z (Zs.length * B + 1) B (reconBits qs) m S
      (e + 32) (e + 80) (S + 1 + 2) hb hK hjK hnm (by omega) (by omega) bF bZ (by omega) hFK hZn
    have c_U := hT H q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) (reconBits qs)
      (Nat.clog 2 qs.prod) m (umulRingSize m (2 * S + 1)) (e + 32 + 12) (e + 80) _ hq0 hn0n
      le_rfl hnm (by omega) hqm bU (bU.mono hn0n le_rfl le_rfl) (by omega)
      (hUhigh.zeroSeqs_mono (by omega) le_rfl)
      (DerivesEach.zeroSeqs fun i h1 h2 => absurd h2 (not_lt.2 h1))
    /-- Step 5: congruence of the product of two families (steps 2 and 3), and the recurrence
    at the level of residues for the new family $\rho$, which is an indicator family. -/
    have bπ : ∀ r < q, (prodRes q (Zs.map fun Y => resIs q Y W) r).size ≤ C ∧
        (prodRes q (Zs.map fun Y => resIs q Y W) r).depth ≤ e + 36 := fun r _ =>
      bdd_mono (prodMagRes_prodRes_bdd (m := m) (M := M) (e := e) hq0 hqm (by omega) (by omega)
        (fun Y hY i _ => hbdZs Y hY i) r)
    have bRF : ∀ r < q, (resIs q (prodMagW qs W Zs) K r).size ≤ C ∧
        (resIs q (prodMagW qs W Zs) K r).depth ≤ e + 36 := fun r _ =>
      bdd_mono (size_depth_resIs_le hq0 (fun i _ => bF i) (by omega) hqm r)
    have bRZ : ∀ k, k ≤ m → ∀ r < q, (resIs q Z k r).size ≤ C ∧
        (resIs q Z k r).depth ≤ e + 36 := fun k hk r _ =>
      bdd_mono (size_depth_resIs_le hq0 (fun i _ => bZ i) hk hqm r)
    have c_congr : DerivesEach H (e + 80) _
        (BitSeq.eqSeqs (mulInd q (prodRes q (Zs.map fun Y => resIs q Y W)) (resIs q Z W))
          (mulInd q (resIs q (prodMagW qs W Zs) K) (resIs q Z (reconBits qs))) q) :=
      DerivesEach.eqSeqs fun r _ =>
        DerivesEach.mulInd_congr (m := m) (M := C) (e := e + 36) r
          (fun a ha => c_F.eqSeqs_symm.eqSeqs_bit ha) (fun s hs => c_Z.eqSeqs_symm.eqSeqs_bit hs)
          bπ bRF (bRZ W (by omega)) (bRZ (reconBits qs) hnm) hqm (by omega)
    have oneZW : DerivesEach H (e + 80) _ (oneHotSeqs (resIs q Z W) q) :=
      ((hOH q (modList q Z W) M e hq0 (prodMagRes_modList_bdd q fun i _ => bZ₀ i)).of_le
        (d' := e + 80) (by omega)
        (polyBound_mono (n' := m * m + m)
          (Nat.add_le_add ((length_modList_le hq0 Z W).trans
            (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans hqm))) hqm) le_rfl)).apply_nil rfl
    have c_cons : DerivesEach H (e + 80) _
        (BitSeq.eqSeqs (prodRes q (resIs q Z W :: Zs.map fun Y => resIs q Y W))
          (mulInd q (prodRes q (Zs.map fun Y => resIs q Y W)) (resIs q Z W)) q) :=
      ((hPC q (resIs q Z W) (Zs.map fun Y => resIs q Y W) (indResIsSize m M) (e + 4)
        (hqs.prime q hq)
        (fun r _ => size_depth_resIs_le hq0 (fun i _ => bZ₀ i) (by omega) hqm r)
        (fun ρ hρ r _ => by
          obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hρ
          exact size_depth_resIs_le hq0 (fun i _ => hbdZs Y hY i) (by omega) hqm r)).of_le
        le_rfl (polyBound_mono (n' := 2 * m) (by rw [List.length_map]; omega) le_rfl)).apply
        (r := m * m + 1) (by omega)
        ((length_oneHotSeqs_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul hqm hqm) 1))
        oneZW
    /-- The chain: $([U]^{n_0}_q=r)\Leftrightarrow([U]^n_q=r)\Leftrightarrow
    (([F]^K_q=\cdot)\cdot_q([Z]^n_q=\cdot))_r\Leftrightarrow(\pi\cdot_q\rho)_r\Leftrightarrow
    \pi'_r$. -/
    have fin :=
      (((c_cons.eqSeqs_trans c_congr).eqSeqs_trans c_mul).eqSeqs_trans c_U).eqSeqs_symm
    subst hC
    subst hS
    exact fin
  case hf => poly_bdd

-- PLAN (carried out): notation as in `prodMagResLaw_derivable`;
-- `F' := prodMagW qs W (Z :: Zs)`, which is
-- `reconSeq qs fun q => prodRes q ((Z :: Zs).map fun Y => resIs q Y W)` by definition.
--  1. `U` has no bits from `(j + 1) B + 1` on (step 4 of `prodMagResLaw_derivable`), hence
--     none from `n₀` on, and `⟹ ult U (BitSeq.ofNat Q) n`
--     (`ultConstLowLaw_derivable U ((j + 1) B + 1) Q n`: `2 ^ ((j + 1) B + 1) ≤ Q < 2 ^ n`).
--  2. `reconUniqueLaw_derivable qs U`: `reconSeq qs (fun q => resIs q U n₀) ≡ₙ U`.
--  3. For every `q ∈ qs`: `resIs q U n₀ r ⟺ prodRes q (…) r` (`prodMagResLaw_derivable`), so
--     `reconSeq qs (fun q => resIs q U n₀) ≡ₙ F'` (`DerivesEach.reconSeq_congr`).
--  4. `F' ≡ₙ U` (`DerivesEach.eqSeqs_trans`), and `F'` has no bits from `(j + 1) B + 1` on
--     (`DerivesEach.zeroSeqs_of_eqSeqs_zeroSeqs` with 1).
-- Depth: `reconUniqueLaw` at `U` of depth `e + 44` (`e + 116`); `reconSeq_congr` at families
-- of depth `e + 48` (`e + 70`); `prodMagResLaw` (`e + 80`).
@[blueprint "lem:arith-prod-prodmagstep-derivable"
  (statement := /-- \emph{One step of the recurrence in one basis, in PTK:} under the side
    conditions of the law of the residues of one more factor, the step law
    $(F_i\Rightarrow)\ (jB+1\le i<n),\ (Z_i\Rightarrow)\ (B\le i<N)\vdash
    F'\equiv_n\mathrm{umul}_{b,K}(F,Z),\ (F'_i\Rightarrow)\ ((j+1)B+1\le i<n)$ is derivable
    with depth $e+120$ and size $c\,((N_{\mathbf q}+W+K+2^b+j+1)(M+1))^c$. -/)]
theorem prodMagStepLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs : List ℕ) (W b K B : ℕ)
    (Z : BitSeq V) (Zs : List (BitSeq V)) (N M e : ℕ), CRT.IsBasis qs →
      2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b → Zs.length * B + 1 ≤ K →
      B ≤ W → max W (reconBits qs) ≤ N →
      (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (prodMagStepLaw qs W b K B Z Zs N).Derivable (e + 120)
        (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hRes⟩ := prodMagResLaw_derivable.{u}
  obtain ⟨c₂, hUH⟩ := prodMagRes_umulHigh_derivesEach.{u}
  obtain ⟨c₃, hLow⟩ := ultConstLowLaw_derivable.{u}
  obtain ⟨c₄, hUniq⟩ := reconUniqueLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs W b K B Z Zs N M e hqs hQ hb hK
    hjK hBW hN hbd => ?main⟩
  case main =>
    /-- The size parameter is $m=N_{\mathbf q}+W+K+2^b+j$. Notation: $n=n_{\mathbf q}$,
    $n_0=\lceil\log_2Q\rceil$, $F=\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$ (depth $\le e+32$),
    $U=\mathrm{umul}_{b,K}(F,Z)$ (depth $\le e+44$),
    $F'=\mathrm{PROD}_{\mathbf q,W}(Z,\mathbf Z)$. The derivation has depth $e+116$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W + K + 2 ^ b + Zs.length := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
    obtain ⟨hn, -, hmem, -⟩ := reconParam_bounds hpos
    have hn2 := add_two_le_reconBits hQ
    have hn0 := prodMagRes_le_clog hQ
    have hn0n : Nat.clog 2 qs.prod ≤ reconBits qs := by
      unfold reconBits
      omega
    have hjB : (Zs.length + 1) * B = Zs.length * B + B := by rw [Nat.add_mul, Nat.one_mul]
    have hnm : reconBits qs ≤ m := by omega
    have hNn : reconBits qs ≤ N := (le_max_right _ _).trans hN
    have hQlt : qs.prod < 2 ^ reconBits qs := by
      have h1 := four_mul_prod_le qs
      have h2 := hqs.prod_pos
      omega
    let H : Set (Sequent V) := {H | H ∈ (prodMagStepLaw qs W b K B Z Zs N).hyps}
    obtain ⟨S, hS⟩ : ∃ S, S = M + prodMagResFSize m M := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = indResIsSize m (umulRingSize m (2 * S + 1)) +
        indProdResSize m (indResIsSize m M) := ⟨_, rfl⟩
    have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e :=
      fun Y hY => hbd Y (List.mem_cons_of_mem _ hY)
    have bZ₀ : ∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e := hbd Z List.mem_cons_self
    have bF : ∀ i, (prodMagW qs W Zs i).size ≤ S ∧ (prodMagW qs W Zs i).depth ≤ e + 32 :=
      fun i => bdd_mono (prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos (by omega)
        (by omega) (by omega) (fun Y hY i _ => hbdZs Y hY i) i)
    have bZ : ∀ i, (Z i).size ≤ S ∧ (Z i).depth ≤ e + 32 := fun i => bdd_mono (bZ₀ i)
    have bU := prodMagRes_umulB_bdd (b := b) (K := K) (n := reconBits qs) (m := m) bF bZ
      (by omega) (by omega) hnm
    /-- The hypotheses of the law, and the bits of $F$ beyond the horizon. -/
    have hF : DerivesEach H (e + 120) (S + 1)
        (BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs)) :=
      (DerivesEach.zeroSeqs_of_hyps (fun P hP => List.mem_append_left _ hP)
        (fun i _ _ => bF i)).mono_depth
    have hZN : DerivesEach H (e + 120) (S + 1) (BitSeq.zeroSeqs Z B N) :=
      (DerivesEach.zeroSeqs_of_hyps (fun P hP => List.mem_append_right _ hP)
        (fun i _ _ => bZ i)).mono_depth
    have hFK := prodMagRes_zeroSeqs_extend qs W Zs K (by omega) hF
    have hZn := (hZN.zeroSeqs_mono le_rfl hNn).mono_bounds le_rfl
      (by omega : S + 1 ≤ S + 1 + 2)
    /-- Step 1: $U$ has no bits from $jB+1+B=(j+1)B+1$ on; hence $\Rightarrow U<_nQ$
    ($2^{(j+1)B+1}\le Q<2^n$). -/
    have hUhigh := hUH H b K (prodMagW qs W Zs) Z (Zs.length * B + 1) B (reconBits qs) m S
      (e + 32) (e + 120) (S + 1 + 2) hb hK hjK hnm (by omega) (by omega) bF bZ (by omega) hFK
      hZn
    have hult := (((hLow (umulB b K (prodMagW qs W Zs) Z) ((Zs.length + 1) * B + 1) qs.prod
      (reconBits qs) (umulRingSize m (2 * S + 1)) (e + 32 + 12) hQ hQlt bU).of_le le_rfl
      (polyBound_mono (n' := m) hnm le_rfl)).apply (hyps := H) (D := e + 120) (r := m)
      (by omega) ((prodMagStep_length_ultConstLowLaw_hyps _ _ _ _).trans hnm)
      (hUhigh.zeroSeqs_mono (by omega) le_rfl)).head
    /-- Step 2: the injectivity of the residue representation at $U$: the reconstruction of
    the residues of $U$ (first $n_0$ bits) is $U$. -/
    have huniq : DerivesEach H (e + 120) _
        (BitSeq.eqSeqs
          (reconSeq qs fun q => resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod))
          (umulB b K (prodMagW qs W Zs) Z) (reconBits qs)) :=
      ((hUniq qs (umulB b K (prodMagW qs W Zs) Z) (umulRingSize m (2 * S + 1)) (e + 32 + 12)
        hqs bU).of_le le_rfl (polyBound_mono (n' := m) (by omega) le_rfl)).apply (r := m + 1)
        (by omega) ((prodMagStep_length_reconUniqueLaw_hyps qs _).trans (by omega))
        ((hUhigh.zeroSeqs_mono (by omega) le_rfl).append (DerivesEach.single hult))
    /-- Step 3: for every prime $q$ of the basis the residues of $U$ are the residues of the
    product of the longer list (the law of the residues of one more factor, which has the
    same hypotheses); congruence of the reconstruction in its families. -/
    have hres : ∀ q ∈ qs, DerivesEach H (e + 120) (c₁ * ((m + 1) * (M + 1)) ^ c₁)
        (BitSeq.eqSeqs (resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod))
          (prodRes q ((Z :: Zs).map fun Y => resIs q Y W)) q) := fun q hq => by
      have h := hRes qs W b K B Z Zs N q M e hqs hq hQ hb hK hjK hBW hN hbd
      rw [← hm] at h
      exact h.of_le (by omega) le_rfl
    have bρ : ∀ q ∈ qs, ∀ r < q,
        (resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) r).size ≤ T ∧
          (resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) r).depth ≤ e + 48 :=
      fun q hq r _ => bdd_mono (size_depth_resIs_le (m := m) (hpos q hq)
        (bU.mono hn0n le_rfl le_rfl) (by omega) ((hmem q hq).trans (by omega)) r)
    have bρ' : ∀ q ∈ qs, ∀ r < q,
        (prodRes q ((Z :: Zs).map fun Y => resIs q Y W) r).size ≤ T ∧
          (prodRes q ((Z :: Zs).map fun Y => resIs q Y W) r).depth ≤ e + 48 :=
      fun q hq r _ => bdd_mono (prodMagRes_prodRes_bdd (m := m) (M := M) (e := e) (hpos q hq)
        ((hmem q hq).trans (by omega)) (by omega)
        (by simp only [List.length_cons]; omega) (fun Y hY i _ => hbd Y hY i) r)
    have hcong : DerivesEach H (e + 120) _
        (BitSeq.eqSeqs
          (reconSeq qs fun q => resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod))
          (prodMagW qs W (Z :: Zs)) (reconBits qs)) :=
      DerivesEach.reconSeq_congr qs
        (ρ := fun q => resIs q (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod))
        (ρ' := fun q => prodRes q ((Z :: Zs).map fun Y => resIs q Y W)) (m := m) (M := T)
        (e := e + 48) (fun q hq r hr => (hres q hq).eqSeqs_bit hr) bρ bρ' hpos (by omega)
        (by omega)
    /-- Step 4: $F'\equiv_nU$, and $F'$ has no bits from $(j+1)B+1$ on, as $U$. -/
    have heq := hcong.eqSeqs_symm.eqSeqs_trans huniq
    have hz : DerivesEach H (e + 120) _
        (BitSeq.zeroSeqs (prodMagW qs W (Z :: Zs)) ((Zs.length + 1) * B + 1) (reconBits qs)) :=
      heq.zeroSeqs_of_eqSeqs_zeroSeqs (hUhigh.zeroSeqs_mono (by omega) le_rfl)
    have fin := heq.append hz
    subst hT
    subst hS
    exact fin
  case hf => poly_bdd

-- PLAN (carried out; the lists `S j` are those of `exists_suffix_chain`, the invariant is
-- stated with the length of `S j`, and the step law is used with the horizon `max W n`):
-- `m := Zs.length`; for `j ≤ m` let `S j := Zs.drop (m - j)` (the last `j` factors; the
-- head of the list is the newest factor). **Unrolled** induction over `j`
-- (`DerivesEach.of_invariant`; a recursion in Lean over the list with
-- `Law.Derivable.apply` would copy the derivation of the bound for `S j` once per sequent of
-- the bound for `S (j + 1)`: exponential) with the invariant
--   `Inv j := BitSeq.zeroSeqs (prodMagW qs W (S j)) (j * B + 1) (reconBits qs)`.
-- Base: `prodMagNilLaw_derivable` (`Q ≥ 2`): `prodMagW qs W [] ≡ₙ 1`, so no bits from `1` on
-- (`DerivesEach.zeroSeqs_of_eqSeqs_zeroSeqs`, the bits of `BitSeq.ofNat 1`).
-- Step: `prodMagStepLaw_derivable qs W (sumBlock (j B + 1)) (j B + 1) B Z (S j) N` with
-- `Z` the factor in front of `S j` (`S (j + 1) = Z :: S j`, `List.drop` arithmetic); its
-- hypotheses are the lines of `Inv j` and the given `prodFacHyps` (`Law.Derivable.apply`
-- inside the step is harmless); the second half of its conclusions is `Inv (j + 1)`.
-- `2 ^ ((j + 1) B + 1) ≤ 2 ^ (m B + 1) ≤ Q` for `j < m`.
@[blueprint "lem:arith-prod-prodmaghigh-derivable"
  (statement := /-- \emph{The magnitude bound, in PTK:} for a basis $\mathbf q$ with
    $Q\ge2^{jB+1}$, $B\le W$, $N\ge\max(W,n)$ and $j$ factors of size $\le M$ and depth
    $\le e$, the law $\mathrm{Fac}_{B,N}(\mathbf Z)\vdash
    (\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)_i\Rightarrow)$ ($jB+1\le i<n$) is derivable with
    depth $e+120$ and size $c\,((N_{\mathbf q}+W+j+1)(M+1))^c$. -/)]
theorem prodMagHighLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs : List ℕ) (W B : ℕ)
    (Zs : List (BitSeq V)) (N M e : ℕ), CRT.IsBasis qs →
      2 ^ (Zs.length * B + 1) ≤ qs.prod → B ≤ W → max W (reconBits qs) ≤ N →
      (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (prodMagHighLaw qs W B Zs N).Derivable (e + 120)
        (c * ((reconParam qs + W + Zs.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hNil⟩ := prodMagNilLaw_derivable.{u}
  obtain ⟨c₂, hStep⟩ := prodMagStepLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs W B Zs N M e hqs hQ hBW hN hbd =>
    ?main⟩
  case main =>
    /-- The size parameter is $m=N_{\mathbf q}+W+j$. The lists $L_t$ of the last $t$ factors
    ($t\le j$): $L_0=()$, $L_{t+1}=(Z,L_t)$, $L_j$ is the whole list; $j_t\le t$ is the length
    of $L_t$, $F_t=\mathrm{PROD}_{\mathbf q,W}(L_t)$, $n=n_{\mathbf q}$, and the step law is
    used with $K_t=j_tB+1\le n$ partial products, block length $b(K_t)$ and the horizon
    $N'=\max(W,n)$ of the hypotheses on the new factor. -/
    obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W + Zs.length := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain Zs
    have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
    obtain ⟨hn, -, -, -⟩ := reconParam_bounds hpos
    have hn2 := add_two_le_reconBits hQ
    have hnm : reconBits qs ≤ m := by omega
    have hN' : max W (reconBits qs) ≤ m := max_le (by omega) hnm
    have hQ2 : 2 ≤ qs.prod := by
      have h1 : 2 ^ 1 ≤ 2 ^ (Zs.length * B + 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have hKj : ∀ t, t < Zs.length → ((Ys t).length + 1) * B + 1 ≤ Zs.length * B + 1 :=
      fun t ht => Nat.add_le_add_right (Nat.mul_le_mul_right B (by
        have := (hlen t).1
        omega)) 1
    have hKle : ∀ t, (Ys t).length * B + 1 ≤ Zs.length * B + 1 := fun t =>
      Nat.add_le_add_right (Nat.mul_le_mul_right B (hlen t).2) 1
    have bF : ∀ t i, (prodMagW qs W (Ys t) i).size ≤ prodMagResFSize m M ∧
        (prodMagW qs W (Ys t) i).depth ≤ e + 32 := fun t i =>
      prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos (by omega) (by omega)
        ((hlen t).2.trans (by omega)) (fun Y hY i _ => hbd Y (hsub t Y hY) i) i
    /-- The invariant at $t\le j$ is $\mathrm{Inv}_t=((F_t)_i\Rightarrow)_{j_tB+1\le i<n}$ (at
    most $n$ sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (prodMagHighLaw qs W B Zs N).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.zeroSeqs (prodMagW qs W (Ys t)) ((Ys t).length * B + 1) (reconBits qs)
    have hline : ∀ t k, t ≤ k → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 120) _
        (BitSeq.zeroSeqs (prodMagW qs W (Ys t)) ((Ys t).length * B + 1) (reconBits qs)) :=
      fun t k htk => (DerivesEach.zeroSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩)
        (fun i _ _ => bF t i)).mono_depth
    /-- The hypotheses of the law for a factor $Z$ of the list: $Z_i\Rightarrow$,
    $B\le i<N'$. -/
    have hZz : ∀ k, ∀ Z ∈ Zs, DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 120) (M + 1)
        (BitSeq.zeroSeqs Z B (max W (reconBits qs))) := fun k Z hZ =>
      (DerivesEach.zeroSeqs_of_hyps
        (fun S hS' => Or.inl (prodMagHigh_mem_prodFacHyps hZ hN hS'))
        (fun i _ _ => hbd Z hZ i)).mono_depth
    /-- Base ($L_0=()$): the empty product is $\equiv_n\underline1$, and the bits $i\ge1$ of
    the constant $1$ are false. -/
    have h0 : DerivesEach H (e + 120) _ (Inv 0) :=
      ((((hNil V qs W hqs hQ2).apply_nil rfl).mono_bounds (d' := e + 120) (by omega)
        (Nat.mul_le_mul_left c₁
          (Nat.pow_le_pow_left (show reconParam qs + 1 ≤ m + 1 by omega) c₁))
        ).zeroSeqs_of_eqSeqs_zeroSeqs
        (DerivesEach.zeroSeqs (a := 1) fun i hi _ =>
          (tallyVal_ofNat_false (prodMagHigh_testBit_one hi)).mono_depth (d' := e + 120))).of_eq
        (by
          change _ = BitSeq.zeroSeqs (prodMagW qs W (Ys 0)) ((Ys 0).length * B + 1)
            (reconBits qs)
          simp only [hY0, List.length_nil, Nat.zero_mul, Nat.zero_add])
    /-- Step ($t<j$, $L_{t+1}=(Z,L_t)$): the step law at $(F_t,Z)$; its hypotheses are the
    lines of $\mathrm{Inv}_t$ and hypotheses of the law; the second half of its conclusions is
    $\mathrm{Inv}_{t+1}$. ($2^{(j_t+1)B+1}\le2^{jB+1}\le Q$ because $j_t\le t<j$.) -/
    have hstep' : ∀ t, ∀ Z ∈ Zs, t < Zs.length →
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 120) _
          (BitSeq.zeroSeqs (prodMagW qs W (Z :: Ys t)) (((Ys t).length + 1) * B + 1)
            (reconBits qs)) :=
      fun t Z hZ ht =>
        (((hStep qs W (sumBlock ((Ys t).length * B + 1)) ((Ys t).length * B + 1) B Z (Ys t)
          (max W (reconBits qs)) M e hqs ((Nat.pow_le_pow_right two_pos (hKj t ht)).trans hQ)
          (one_le_sumBlock _) (le_two_pow_sumBlock _) le_rfl hBW le_rfl
          (List.forall_mem_cons.2 ⟨hbd Z hZ, fun Y hY => hbd Y (hsub t Y hY)⟩)).of_le le_rfl
          (polyBound_mono (n' := 5 * m + 2)
            (by
              have h1 := hKle t
              have h2 := two_pow_sumBlock_le ((Ys t).length * B + 1)
              have h3 := (hlen t).2
              omega) le_rfl)).apply (r := 2 * m) le_rfl
          ((prodMagHigh_length_prodMagStepLaw_hyps _ _ _ _ _ _ _ _).trans (by omega))
          ((hline t t le_rfl).append (hZz t Z hZ))).right
    have hstep : ∀ t < Zs.length,
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 120) _ (Inv (t + 1)) := fun t ht => by
      obtain ⟨Z, hZ, heq⟩ := hYs t ht
      exact (hstep' t Z hZ ht).of_eq (by
        change _ = BitSeq.zeroSeqs (prodMagW qs W (Ys (t + 1))) ((Ys (t + 1)).length * B + 1)
          (reconBits qs)
        rw [heq, List.length_cons])
    /-- Assembly: the unrolled induction over $t=0,\dots,j$ with at most $n\le m$ sequents
    per invariant; the conclusion is the last invariant ($L_j$ is the whole list). -/
    have hQ' : DerivesEach (H ∪ {S | ∃ j ≤ Zs.length, S ∈ Inv j}) (e + 120) _
        (BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs)) :=
      (hline Zs.length Zs.length le_rfl).of_eq (by rw [hYm])
    have fin := DerivesEach.of_invariant Inv Zs.length (ℓ := m)
      (fun t _ => (BitSeq.length_zeroSeqs _ _ _).le.trans (by omega)) h0 hstep hQ'
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (show Zs.length ≤ m by omega)) _) _)
    exact fin'
  case hf => poly_bdd

-- PLAN (carried out, both laws with the horizon `max W n` instead of `N`):
-- `prodMagHighLaw_derivable qs W B Zs N` (its hypotheses are among the given ones;
-- `2 ^ (j B + 1) ≤ 2 ^ ((j + 1) B + 1) ≤ Q`) gives the first group of hypotheses of
-- `prodMagStepLaw_derivable qs W b K B Z Zs N`; the second group is given. The conclusion is
-- the first half of the conclusions of the step law (`DerivesEach.left`). No induction.
@[blueprint "lem:arith-prod-prodmagsucc-derivable"
  (statement := /-- \emph{The recurrence in one basis, in PTK:} under the side conditions of
    the step law, the law $\mathrm{Fac}_{B,N}(Z,\mathbf Z)\vdash
    \mathrm{PROD}_{\mathbf q,W}(Z,\mathbf Z)\equiv_n
    \mathrm{umul}_{b,K}(\mathrm{PROD}_{\mathbf q,W}(\mathbf Z),Z)$ is derivable with depth
    $e+120$ and size $c\,((N_{\mathbf q}+W+K+2^b+j+1)(M+1))^c$. -/)]
theorem prodMagSuccLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs : List ℕ) (W b K B : ℕ)
    (Z : BitSeq V) (Zs : List (BitSeq V)) (N M e : ℕ), CRT.IsBasis qs →
      2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod → 1 ≤ b → K ≤ 2 ^ b → Zs.length * B + 1 ≤ K →
      B ≤ W → max W (reconBits qs) ≤ N →
      (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (prodMagSuccLaw qs W b K B Z Zs N).Derivable (e + 120)
        (c * ((reconParam qs + W + K + 2 ^ b + Zs.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hHigh⟩ := prodMagHighLaw_derivable.{u}
  obtain ⟨c₂, hStep⟩ := prodMagStepLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs W b K B Z Zs N M e hqs hQ hb hK
    hjK hBW hN hbd => ?main⟩
  case main =>
    /-- The size parameter is $m=N_{\mathbf q}+W+K+2^b+j$; both laws are used with the horizon
    $N'=\max(W,n)\le N$ of the hypotheses on the factors, so that their numbers of hypotheses
    are bounded in $m$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + W + K + 2 ^ b + Zs.length := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
    obtain ⟨hn, -, -, -⟩ := reconParam_bounds hpos
    have hnm : reconBits qs ≤ m := by omega
    have hN' : max W (reconBits qs) ≤ m := max_le (by omega) hnm
    have hQ' : 2 ^ (Zs.length * B + 1) ≤ qs.prod :=
      (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right
        (Nat.mul_le_mul_right B (Nat.le_succ _)) 1)).trans hQ
    have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e :=
      fun Y hY => hbd Y (List.mem_cons_of_mem _ hY)
    let H : Set (Sequent V) := {H | H ∈ (prodMagSuccLaw qs W b K B Z Zs N).hyps}
    /-- The hypotheses of the law: no factor has a bit in $[B,N')$. -/
    have hfac : ∀ Y ∈ Z :: Zs, DerivesEach H (e + 120) (M + 1)
        (BitSeq.zeroSeqs Y B (max W (reconBits qs))) := fun Y hY =>
      (DerivesEach.zeroSeqs_of_hyps (fun S hS' => prodMagHigh_mem_prodFacHyps hY hN hS')
        (fun i _ _ => hbd Y hY i)).mono_depth
    have hfacs : DerivesEach H (e + 120) (M + 1) (prodFacHyps Zs B (max W (reconBits qs))) :=
      fun P hP => by
        obtain ⟨Y, hY, hP'⟩ := List.mem_flatMap.1 hP
        exact hfac Y (List.mem_cons_of_mem _ hY) P hP'
    /-- The magnitude bound of the old product: $F$ has no bits from $jB+1$ on. -/
    have hF := ((hHigh qs W B Zs (max W (reconBits qs)) M e hqs hQ' hBW le_rfl hbdZs).of_le
      le_rfl (polyBound_mono (n' := m) (by omega) le_rfl)).apply (hyps := H) (D := e + 120)
      (r := m * m) le_rfl
      ((prodMagHigh_length_prodFacHyps Zs B _).trans (Nat.mul_le_mul (by omega) hN')) hfacs
    /-- The step law; the first half of its conclusions is the recurrence. -/
    have hstep := ((hStep qs W b K B Z Zs (max W (reconBits qs)) M e hqs hQ hb hK hjK hBW le_rfl
      hbd).of_le le_rfl (polyBound_mono (n' := m) hm.ge le_rfl)).apply (hyps := H)
      (D := e + 120) (r := 2 * m) le_rfl
      ((prodMagHigh_length_prodMagStepLaw_hyps _ _ _ _ _ _ _ _).trans (by omega))
      (hF.append (hfac Z List.mem_cons_self))
    have fin := hstep.left
    exact fin
  case hf => poly_bdd

/-! ### Two bases -/

-- PLAN (carried out; above `n₁` both sides are false by `prodMagRes_zeroSeqs_extend` and
-- `DerivesEach.iffSeqs_of_false`): `n := reconBits qs`, `n' := reconBits qs'`,
-- `n₁ := min n n'`, `S j` the last `j`
-- factors as in `prodMagHighLaw_derivable`, `F j := prodMagW qs W (S j)`,
-- `F' j := prodMagW qs' W (S j)`, `K j := j B + 1`, `b j := sumBlock (K j)`. Unrolled
-- induction over `j ≤ m` (`DerivesEach.of_invariant`) with the invariant
--   `Inv j := BitSeq.eqSeqs (F j) (F' j) n₁`  (`2 n₁` sequents).
-- Base: both are `≡ 1` (`prodMagNilLaw_derivable`). Step, a chain of three
-- (`DerivesEach.eqSeqs_trans`, restricted to `n₁` by `DerivesEach.eqSeqs_mono`):
--   `F (j + 1) ≡ umulB (b j) (K j) (F j) Z`    (`prodMagSuccLaw_derivable` in `qs`)
--   `≡ umulB (b j) (K j) (F' j) Z`             (`umulCongrLaw_derivable`: `F j ≡ F' j` on
--                                                `K j ≤ n₁` bits is a line of `Inv j`)
--   `≡ F' (j + 1)`                              (`prodMagSuccLaw_derivable` in `qs'`, reversed).
-- From `n₁` to `max n n'`: on `[n₁, max n n')` both sides are false: one of them is the
-- formula `⊥` there (`umodC_of_le`), the other has no bits from `m B + 1 ≤ n₁` on
-- (`prodMagHighLaw_derivable`); `mulSigned_eqSeqs_of_zeroSeqs` and `DerivesEach.eqSeqs_split`.
-- Depth: `prodMagSuccLaw` (`e + 120`); `umulCongrLaw` at operands of depth `e + 32`
-- (`e + 74`).
@[blueprint "lem:arith-prod-prodmagbasis-derivable"
  (statement := /-- \emph{Independence of the basis, in PTK:} for bases $\mathbf q,\mathbf q'$
    with $Q,Q'\ge2^{jB+1}$, $B\le W$, $N\ge\max(W,n,n')$ and $j$ factors of size $\le M$ and
    depth $\le e$, the law $\mathrm{Fac}_{B,N}(\mathbf Z)\vdash
    \mathrm{PROD}_{\mathbf q,W}(\mathbf Z)\equiv_{\max(n,n')}
    \mathrm{PROD}_{\mathbf q',W}(\mathbf Z)$ is derivable with depth $e+120$ and size
    $c\,((N_{\mathbf q}+N_{\mathbf q'}+W+j+1)(M+1))^c$. -/)]
theorem prodMagBasisLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs qs' : List ℕ) (W B : ℕ)
    (Zs : List (BitSeq V)) (N M e : ℕ), CRT.IsBasis qs → CRT.IsBasis qs' →
      2 ^ (Zs.length * B + 1) ≤ qs.prod → 2 ^ (Zs.length * B + 1) ≤ qs'.prod → B ≤ W →
      max W (max (reconBits qs) (reconBits qs')) ≤ N →
      (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
      (prodMagBasisLaw qs qs' W B Zs N).Derivable (e + 120)
        (c * ((reconParam qs + reconParam qs' + W + Zs.length + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hNil⟩ := prodMagNilLaw_derivable.{u}
  obtain ⟨c₂, hSucc⟩ := prodMagSuccLaw_derivable.{u}
  obtain ⟨c₃, hHigh⟩ := prodMagHighLaw_derivable.{u}
  obtain ⟨c₄, hCg⟩ := umulCongrLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs qs' W B Zs N M e hqs hqs' hQ hQ'
    hBW hN hbd => ?main⟩
  case main =>
    /-- The size parameter is $m=N_{\mathbf q}+N_{\mathbf q'}+W+j$. Notation:
    $n=n_{\mathbf q}$, $n'=n_{\mathbf q'}$, $n_1=\min(n,n')$, $N'=\max(W,n,n')\le N$ (the
    horizon with which the laws of one basis are used); the lists $L_t$ of the last $t$
    factors ($L_0=()$, $L_{t+1}=(Z,L_t)$, $L_j$ the whole list), $j_t\le t$ the length of
    $L_t$, $F_t=\mathrm{PROD}_{\mathbf q,W}(L_t)$, $F'_t=\mathrm{PROD}_{\mathbf q',W}(L_t)$,
    $K_t=j_tB+1\le n_1$, $b_t=b(K_t)$. All operands have size $\le S$ and depth
    $\le e+32$. -/
    obtain ⟨m, hm⟩ : ∃ m, m = reconParam qs + reconParam qs' + W + Zs.length := ⟨_, rfl⟩
    rw [← hm]
    refine Law.Derivable.of_le ?core le_rfl (hc m M)
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain Zs
    have hpos : ∀ q ∈ qs, 0 < q := fun q hq => (hqs.prime q hq).pos
    have hpos' : ∀ q ∈ qs', 0 < q := fun q hq => (hqs'.prime q hq).pos
    obtain ⟨hn, -, -, -⟩ := reconParam_bounds hpos
    obtain ⟨hn', -, -, -⟩ := reconParam_bounds hpos'
    have hn2 := add_two_le_reconBits hQ
    have hn2' := add_two_le_reconBits hQ'
    obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = min (reconBits qs) (reconBits qs') := ⟨_, rfl⟩
    obtain ⟨N', hN'⟩ : ∃ N', N' = max W (max (reconBits qs) (reconBits qs')) := ⟨_, rfl⟩
    have hn₁l : n₁ ≤ reconBits qs := hn₁ ▸ min_le_left _ _
    have hn₁r : n₁ ≤ reconBits qs' := hn₁ ▸ min_le_right _ _
    have hKn : Zs.length * B + 1 ≤ n₁ := hn₁ ▸ le_min (by omega) (by omega)
    have hWN' : W ≤ N' := hN' ▸ le_max_left _ _
    have hnN' : reconBits qs ≤ N' := hN' ▸ (le_max_left _ _).trans (le_max_right _ _)
    have hnN'' : reconBits qs' ≤ N' := hN' ▸ (le_max_right _ _).trans (le_max_right _ _)
    have hN'N : N' ≤ N := hN' ▸ hN
    have hN'm : N' ≤ m := hN' ▸ max_le (by omega) (max_le (by omega) (by omega))
    have hQ2 : 2 ≤ qs.prod := by
      have h1 : 2 ^ 1 ≤ 2 ^ (Zs.length * B + 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have hQ2' : 2 ≤ qs'.prod := by
      have h1 : 2 ^ 1 ≤ 2 ^ (Zs.length * B + 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have hKj : ∀ t, t < Zs.length → ((Ys t).length + 1) * B + 1 ≤ Zs.length * B + 1 :=
      fun t ht => Nat.add_le_add_right (Nat.mul_le_mul_right B (by
        have := (hlen t).1
        omega)) 1
    have hKle : ∀ t, (Ys t).length * B + 1 ≤ Zs.length * B + 1 := fun t =>
      Nat.add_le_add_right (Nat.mul_le_mul_right B (hlen t).2) 1
    obtain ⟨S, hS⟩ : ∃ S, S = M + prodMagResFSize m M := ⟨_, rfl⟩
    have bF : ∀ (L : List (BitSeq V)), (∀ Y ∈ L, Y ∈ Zs) → L.length ≤ m → ∀ i,
        (prodMagW qs W L i).size ≤ S ∧ (prodMagW qs W L i).depth ≤ e + 32 := fun L hL hl i =>
      bdd_mono (prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos (by omega) (by omega)
        hl (fun Y hY i _ => hbd Y (hL Y hY) i) i)
    have bF' : ∀ (L : List (BitSeq V)), (∀ Y ∈ L, Y ∈ Zs) → L.length ≤ m → ∀ i,
        (prodMagW qs' W L i).size ≤ S ∧ (prodMagW qs' W L i).depth ≤ e + 32 := fun L hL hl i =>
      bdd_mono (prodMagRes_prodMagW_bdd (m := m) (M := M) (e := e) hpos' (by omega) (by omega)
        hl (fun Y hY i _ => hbd Y (hL Y hY) i) i)
    have bZs : ∀ Z ∈ Zs, ∀ i, (Z i).size ≤ S ∧ (Z i).depth ≤ e + 32 := fun Z hZ i =>
      bdd_mono (hbd Z hZ i)
    have hlm : ∀ t, (Ys t).length ≤ m := fun t => (hlen t).2.trans (by omega)
    /-- The invariant at $t\le j$ is $\mathrm{Inv}_t=(F_t\equiv_{n_1}F'_t)$ ($2n_1$
    sequents). -/
    let H : Set (Sequent V) := {H | H ∈ (prodMagBasisLaw qs qs' W B Zs N).hyps}
    let Inv : ℕ → List (Sequent V) := fun t =>
      BitSeq.eqSeqs (prodMagW qs W (Ys t)) (prodMagW qs' W (Ys t)) n₁
    have hline : ∀ t k, t ≤ k → DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs W (Ys t)) (prodMagW qs' W (Ys t)) n₁) := fun t k htk =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS' => Or.inr ⟨t, htk, hS'⟩)
        (fun i _ => bF (Ys t) (hsub t) (hlm t) i)
        (fun i _ => bF' (Ys t) (hsub t) (hlm t) i)).mono_depth
    /-- The hypotheses of the law for a list $L$ of factors of the list: no factor of $L$ has
    a bit in $[B,N')$. -/
    have hfacL : ∀ k, ∀ L : List (BitSeq V), (∀ Y ∈ L, Y ∈ Zs) →
        DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 120) (M + 1) (prodFacHyps L B N') :=
      fun k L hL P hP => by
        obtain ⟨Y, hY, hP'⟩ := List.mem_flatMap.1 hP
        have h := (DerivesEach.zeroSeqs_of_hyps (hyps := H ∪ {S | ∃ j ≤ k, S ∈ Inv j})
          (fun S hS' => Or.inl (prodMagHigh_mem_prodFacHyps (hL Y hY) hN'N hS'))
          (fun i _ _ => hbd Y (hL Y hY) i)).mono_depth (d' := e + 120)
        exact h P hP'
    /-- Base ($L_0=()$): both empty products are $\equiv\underline1$. -/
    have h0 : DerivesEach H (e + 120) _ (Inv 0) :=
      (((((hNil V qs W hqs hQ2).apply_nil (hyps := H) rfl).mono_bounds (d' := e + 120)
        (by omega) (Nat.mul_le_mul_left c₁
          (Nat.pow_le_pow_left (show reconParam qs + 1 ≤ m + 1 by omega) c₁))).eqSeqs_mono
        hn₁l).eqSeqs_trans
        ((((hNil V qs' W hqs' hQ2').apply_nil (hyps := H) rfl).mono_bounds (d' := e + 120)
          (by omega) (Nat.mul_le_mul_left c₁
            (Nat.pow_le_pow_left (show reconParam qs' + 1 ≤ m + 1 by omega) c₁))).eqSeqs_mono
          hn₁r).eqSeqs_symm).of_eq
        (by
          change _ = BitSeq.eqSeqs (prodMagW qs W (Ys 0)) (prodMagW qs' W (Ys 0)) n₁
          rw [hY0])
    /-- Step ($t<j$, $L_{t+1}=(Z,L_t)$): the recurrence in the basis $\mathbf q$, congruence of
    the unsigned product in its first operand (the first $K_t\le n_1$ lines of
    $\mathrm{Inv}_t$), and the recurrence in the basis $\mathbf q'$ backwards:
    $F_{t+1}\equiv\mathrm{umul}_{b_t,K_t}(F_t,Z)\equiv\mathrm{umul}_{b_t,K_t}(F'_t,Z)
    \equiv F'_{t+1}$ on $n_1$ bits. -/
    have hstep' : ∀ t, ∀ Z ∈ Zs, t < Zs.length →
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 120) _
          (BitSeq.eqSeqs (prodMagW qs W (Z :: Ys t)) (prodMagW qs' W (Z :: Ys t)) n₁) :=
      fun t Z hZ ht => by
        have hsubc : ∀ Y ∈ Z :: Ys t, Y ∈ Zs := List.forall_mem_cons.2 ⟨hZ, hsub t⟩
        have hlc : (Z :: Ys t).length ≤ m := by
          have := (hlen t).1
          simp only [List.length_cons]
          omega
        have h1 := hKle t
        have h2 := two_pow_sumBlock_le ((Ys t).length * B + 1)
        have h3 := (hlen t).2
        have s1 := ((hSucc qs W (sumBlock ((Ys t).length * B + 1)) ((Ys t).length * B + 1) B Z
          (Ys t) N' M e hqs ((Nat.pow_le_pow_right two_pos (hKj t ht)).trans hQ)
          (one_le_sumBlock _) (le_two_pow_sumBlock _) le_rfl hBW (max_le hWN' hnN')
          (fun Y hY => hbd Y (hsubc Y hY))).of_le le_rfl
          (polyBound_mono (n' := 5 * m + 2) (by omega) le_rfl)).apply
          (hyps := H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (D := e + 120) (r := m * m) le_rfl
          ((prodMagHigh_length_prodFacHyps _ B N').trans (Nat.mul_le_mul hlc hN'm))
          (hfacL t _ hsubc)
        have s1' := ((hSucc qs' W (sumBlock ((Ys t).length * B + 1)) ((Ys t).length * B + 1) B Z
          (Ys t) N' M e hqs' ((Nat.pow_le_pow_right two_pos (hKj t ht)).trans hQ')
          (one_le_sumBlock _) (le_two_pow_sumBlock _) le_rfl hBW (max_le hWN' hnN'')
          (fun Y hY => hbd Y (hsubc Y hY))).of_le le_rfl
          (polyBound_mono (n' := 5 * m + 2) (by omega) le_rfl)).apply
          (hyps := H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (D := e + 120) (r := m * m) le_rfl
          ((prodMagHigh_length_prodFacHyps _ B N').trans (Nat.mul_le_mul hlc hN'm))
          (hfacL t _ hsubc)
        have s2 := ((hCg (sumBlock ((Ys t).length * B + 1)) ((Ys t).length * B + 1)
          (prodMagW qs W (Ys t)) (prodMagW qs' W (Ys t)) Z Z n₁ S (e + 32) (one_le_sumBlock _)
          (le_two_pow_sumBlock _) (fun i _ => bF (Ys t) (hsub t) (hlm t) i)
          (fun i _ => bF' (Ys t) (hsub t) (hlm t) i) (fun i _ => bZs Z hZ i)
          (fun i _ => bZs Z hZ i)).of_le le_rfl
          (polyBound_mono (n' := 4 * m + 2) (by omega) le_rfl)).apply
          (hyps := H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (D := e + 120) (r := 4 * m) (by omega)
          ((mulSigned_length_umulCongrLaw_hyps _ _ _ _ _ _ _).trans (by omega))
          (((hline t t le_rfl).eqSeqs_mono (h1.trans hKn)).append
            ((DerivesEach.eqSeqs_refl (n := n₁) (fun i _ => bZs Z hZ i)).mono_depth
              (d' := e + 120)))
        exact (s1.eqSeqs_mono hn₁l).eqSeqs_trans
          (s2.eqSeqs_trans (s1'.eqSeqs_mono hn₁r).eqSeqs_symm)
    have hstep : ∀ t < Zs.length,
        DerivesEach (H ∪ {S | ∃ j ≤ t, S ∈ Inv j}) (e + 120) _ (Inv (t + 1)) := fun t ht => by
      obtain ⟨Z, hZ, heq⟩ := hYs t ht
      exact (hstep' t Z hZ ht).of_eq (by
        change _ = BitSeq.eqSeqs (prodMagW qs W (Ys (t + 1))) (prodMagW qs' W (Ys (t + 1))) n₁
        rw [heq])
    /-- The conclusion: the last invariant is $F\equiv_{n_1}F'$ ($L_j$ is the whole list). On
    the positions $n_1\le i<\max(n,n')$ both sides are false: neither has a bit from
    $jB+1\le n_1$ on, below its horizon by the magnitude bound and beyond it by definition. -/
    have hlast : DerivesEach (H ∪ {S | ∃ j ≤ Zs.length, S ∈ Inv j}) (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs W Zs) (prodMagW qs' W Zs) n₁) :=
      (hline Zs.length Zs.length le_rfl).of_eq (by rw [hYm])
    have hz := prodMagRes_zeroSeqs_extend qs W Zs (max (reconBits qs) (reconBits qs'))
      (by omega)
      (((hHigh qs W B Zs N' M e hqs hQ hBW (max_le hWN' hnN') hbd).of_le le_rfl
        (polyBound_mono (n' := m) (by omega) le_rfl)).apply
        (hyps := H ∪ {S | ∃ j ≤ Zs.length, S ∈ Inv j}) (D := e + 120) (r := m * m) le_rfl
        ((prodMagHigh_length_prodFacHyps Zs B N').trans (Nat.mul_le_mul (by omega) hN'm))
        (hfacL Zs.length Zs fun _ h => h))
    have hz' := prodMagRes_zeroSeqs_extend qs' W Zs (max (reconBits qs) (reconBits qs'))
      (by omega)
      (((hHigh qs' W B Zs N' M e hqs' hQ' hBW (max_le hWN' hnN'') hbd).of_le le_rfl
        (polyBound_mono (n' := m) (by omega) le_rfl)).apply
        (hyps := H ∪ {S | ∃ j ≤ Zs.length, S ∈ Inv j}) (D := e + 120) (r := m * m) le_rfl
        ((prodMagHigh_length_prodFacHyps Zs B N').trans (Nat.mul_le_mul (by omega) hN'm))
        (hfacL Zs.length Zs fun _ h => h))
    have hQfin := DerivesEach.eqSeqs_split (W := n₁) (X := prodMagW qs W Zs)
      (Y := prodMagW qs' W Zs) (n := max (reconBits qs) (reconBits qs'))
      (fun i _ hiW => hlast.eqSeqs_bit hiW)
      (fun i hi hiW => DerivesEach.iffSeqs_of_false (M := S)
        (hz.zeroSeqs_bit (by omega) hi) (hz'.zeroSeqs_bit (by omega) hi)
        (bdd_mono (bF Zs (fun _ h => h) (by omega) i))
        (bdd_mono (bF' Zs (fun _ h => h) (by omega) i)))
    /-- Assembly: the unrolled induction over $t=0,\dots,j$ with $2n_1\le2m$ sequents per
    invariant. -/
    have fin := DerivesEach.of_invariant Inv Zs.length (ℓ := 2 * m)
      (fun t _ => (BitSeq.length_eqSeqs _ _ _).le.trans (by omega)) h0 hstep hQfin
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (show Zs.length ≤ m by omega)) _) _)
    subst hS
    exact fin'
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
