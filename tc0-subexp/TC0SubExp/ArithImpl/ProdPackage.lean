import TC0SubExp.ArithImpl.ProdLawsMul
import TC0SubExp.ArithImpl.ProdSize

/-!
# The iterated-multiplication extension and the arithmetic package

Theorem and assembly module: the general forms of the three package laws of the iterated
product for arbitrary interfaces, the three derivability fields of `ProdExtension mulPackage`
for the template `prodTemplate`, the extension `prodExtension`, and the complete arithmetic
package `arithPackage := ArithPackage.ofParts mulPackage prodExtension`.

* **General forms** (proved here, from the statements of `TC0SubExp.ArithImpl.ProdLawsMul`,
  `TC0SubExp.ArithImpl.ProdLawsMulAux` and the laws of multiplication): `prodI_can_derives`,
  `prodPad_mag_derivesEach`, `prodI_pad_derivesEach`, `prodSucc_mag_derivesEach`,
  `prodI_succ_derivesEach`: the laws for arbitrary interfaces `xs` of size `≤ M` and depth
  `≤ e`, from arbitrary hypotheses, with depth `e + K` and size `c · ((k + 1)(M + 1))^c` for
  every `k ≥ m + B` (`m + B'`, `m + 1 + B`). The two statements about magnitudes are the
  unsigned content of the padding law and of the recurrence; they are instances of two
  statements about lists of bit sequences, `prodPkg_pad_list_derivesEach` and
  `prodPkg_succ_list_derivesEach` (factors bounded at every position whose bits from `B` on
  are refuted by initial sequents). The two laws follow from the magnitudes by the sign
  schemas `mulSignedSignCongrLaw` and `prodSignLaw`.
* **Auxiliary lemmas** (`prodPkg_…`): the size functions `prodPkgParam`, `prodPkgBitSize`,
  `prodPkgISize` (registered for `poly_bdd`), the polynomial bound of the size parameter of
  the standard bases (`prodPkg_reconParam_le`), bounds of `prodI` and `prodMagW` in the form
  of the toolkit, the hypotheses on the factors (`prodPkg_magList_fac`,
  `prodPkg_length_prodFacHyps`) and the numbers of hypotheses of the laws that are used.
  The lemmas of this group that carry `-- HINT:` lines were proved by the fill pipeline
  (sizes, depths, lengths of lists, inequalities over `ℕ`).
* **Proved here** (from the general forms): the identification of the conclusions of the
  package laws (`prodCanLaw_concl`, `prodPaddingLaw_concl`, `prodSuccLaw_concl`:
  `T.prodOf xs` is `prodI xs` and `T.mulPad` is `mulI` of the padded interfaces), the three
  package-level statements **`prodCanLaw_derivable`**, **`prodPaddingLaw_derivable`**,
  **`prodSuccLaw_derivable`** at the formal inputs, one constant for the size of the template
  and the three laws (`prodLaws_derivable`, with `size_prodTemplate_le` of
  `TC0SubExp.ArithImpl.ProdSize`), and the assembly **`prodExtension`**, **`arithPackage`**
  with `arithPackage_templates`.

So `prodExtension` and `arithPackage` depend on the holes of this file, on the statements of
`TC0SubExp.ArithImpl.ProdLawsMul` (with `ProdLawsMulRes`, `ProdLawsMulAux`) and, through them,
on the four law files of reduction and reconstruction; on nothing else unproved. The
unconditional form of the main theorem is `TC0SubExp.ArithImpl.MainUnconditional`.

## Sizes

All sizes are polynomials in `k` and `M`. The two standard bases of a law are the bases for
at most `k² + 1` bits: their size parameter `reconParam` is at most `prodPkgParam k`
(`prodPkg_reconParam_le`). Inside the two list statements the bases are generalized to
arbitrary lists as soon as their properties are stated (`generalize CRT.crtPrimes … = qs`):
with the explicit term the unifier unfolds `CRT.crtPrimes` when a conclusion of a law is
compared with a stated type, and runs out of heartbeats.

## Depth budget

Interfaces of depth `e`; their magnitude sequences have depth `≤ e + 1`. `prodI xs` has depth
`≤ e + 34`, its padding `≤ e + 34` (`e + 34 ≥ 1`), `mulI` of interfaces of depth `≤ e + 34`
has depth `≤ e + 49`. The depths that the derivations need (the statements have the offsets
in brackets):

* `prodI_can_derives` (`K = 38`): `e + 35` (formulas of depth `≤ e + 35`).
* `prodPkg_pad_list_derivesEach` (`K = 120` over the factors): `prodMagBasisLaw`,
  `prodMagHighLaw` (`e + 120`), `prodMagWidthLaw` (`e + 36`).
* `prodPad_mag_derivesEach`, `prodI_pad_derivesEach` (`K = 124`): the list statement at
  factors of depth `e + 1` (`e + 121`); the sign schema at atoms of depth `≤ e + 36`
  (`e + 39`).
* `prodPkg_succ_list_derivesEach` (`K = 120` over the factors): `prodMagSuccLaw`,
  `prodMagBasisLaw` (`e + 120`); `umulCongrLaw` at operands of depth `e + 33` (`e + 75`).
* `prodSucc_mag_derivesEach` (`K = 124`): the list statement at factors of depth `e + 1`
  (`e + 121`); `umulWidthLaw` at operands of depth `e + 35` (`e + 78`); `umulHighLaw`
  (`e + 75`); `mulSigned_magSeq_derivesEach` at interfaces of depth `e + 34` (`e + 75`).
* `prodI_succ_derivesEach` (`K = 124`): the magnitudes (`e + 121`); `mulNzLeftLaw` at
  interfaces of depth `e + 34` (`e + 82`); `parityConsLaw` (`e + 12`); the sign schema
  (`k = 8`) at atoms of depth `≤ e + 50` (`e + 58`).

At the formal inputs (`e = 0`) the derivations have depth at most `121` (given the offsets
of the statements of `ProdLawsMul`). The constant `prodD₀ = 250` of
`TC0SubExp.ArithImpl.ProdLawDefs` (fixed before the multiplication stage was known) is used
for the package; `130` would do.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

open ArithVar (input)

/-! ### Auxiliary lemmas of the three laws -/

section ProdPkgAux

variable {V : Type u}

/-! #### (ii) Size functions -/

/-- A bound for the size parameter `reconParam` of the standard basis for `N ≤ k² + 1` bits. -/
@[blueprint "aux:arithimpl-pmp-param"
  (statement := /-- $\mathrm{prodPkgParam}(k):=9N+582+(4N+290)^2+16\,(4N+291)$ with $N=k^2+1$:
    a bound for the size parameter $N_{\mathbf q}$ (horizon, sum of the primes, number of
    multiples) of the standard basis for at most $k^2+1$ bits. -/)]
def prodPkgParam (k : ℕ) : ℕ :=
  9 * (k * k + 1) + 582 + (4 * (k * k + 1) + 290) ^ 2 + 16 * (4 * (k * k + 1) + 291)

@[blueprint "aux:arithimpl-pmp-polybdd-param"
  (statement := /-- $(k,M)\mapsto\mathrm{prodPkgParam}(k)$ is polynomially bounded. -/)]
theorem polyBdd_prodPkgParam : PolyBdd fun k _ => prodPkgParam k := by
  unfold prodPkgParam
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) => `(tactic| with_reducible exact polyBdd_prodPkgParam)

/-- The size bound of the bits of an unsigned iterated product over the standard basis for at
most `k² + 1` bits, for at most `k` factors of at most `k` bits of size `≤ M`. -/
@[blueprint "aux:arithimpl-pmp-bitsize"
  (statement := /-- $\mathrm{prodPkgBitSize}(k,M):=\mathrm{prodStdSize}(k^2+1,k,k,M)$: the bound
    for the size of the bits of $\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$ over the standard basis
    for $N\le k^2+1$ bits, for at most $k$ factors, $W\le k$ and bits of size $\le M$. -/)]
def prodPkgBitSize (k M : ℕ) : ℕ := prodStdSize (k * k + 1) k k M

-- HINT: [A] same shape as `polyBdd_prodPkgParam` above (unfold the definition of the size
-- HINT: function, then the tactic `poly_bdd`, which proves `PolyBdd fun n M => e` for an
-- HINT: expression `e` built from `n`, `M` and constants with `+`, `*` and `^`); here the
-- HINT: function is `prodPkgBitSize k M = prodStdSize (k * k + 1) k k M`. `poly_bdd` does not
-- HINT: unfold definitions: unfold the whole chain of the size functions of `ProdSize.lean`
-- HINT: first, that is `prodPkgBitSize`, `prodStdSize`, `prodMagSize`, `reconSeqSize`,
-- HINT: `reconSumSize`, `prodResSize`, `resIsSize` (each is an explicit polynomial expression in
-- HINT: its arguments). `PolyBdd f` means `∃ c, ∀ n M, f n M ≤ c * ((n + 1) * (M + 1)) ^ c`.
@[blueprint "aux:arithimpl-pmp-polybdd-bitsize"
  (statement := /-- $\mathrm{prodPkgBitSize}$ is polynomially bounded. -/)]
theorem polyBdd_prodPkgBitSize : PolyBdd prodPkgBitSize := by
  unfold prodPkgBitSize prodStdSize prodMagSize reconSeqSize reconSumSize prodResSize resIsSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) =>
    `(tactic| with_reducible apply PolyBdd.comp polyBdd_prodPkgBitSize)

/-- The size bound of a signed iterated product of at most `k` interfaces of width at most `k`
and of size `≤ M`. -/
@[blueprint "aux:arithimpl-pmp-isize"
  (statement := /-- $\mathrm{prodPkgISize}(k,M):=\mathrm{prodISize}(k,k,M)$: the bound for the
    size of $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ for $B$-interfaces of size $\le M$ with
    $m,B\le k$. -/)]
def prodPkgISize (k M : ℕ) : ℕ := prodISize k k M

-- HINT: [A] same shape as `polyBdd_prodPkgParam` above (unfold the definition of the size
-- HINT: function, then the tactic `poly_bdd`, which proves `PolyBdd fun n M => e` for an
-- HINT: expression `e` built from `n`, `M` and constants with `+`, `*` and `^`); here the
-- HINT: function is `prodPkgISize k M = prodISize k k M`. `poly_bdd` does not unfold
-- HINT: definitions: unfold the whole chain of the size functions of `ProdSize.lean` first,
-- HINT: that is `prodPkgISize`, `prodISize`, `prodStdSize`, `prodMagSize`, `reconSeqSize`,
-- HINT: `reconSumSize`, `prodResSize`, `resIsSize` (each is an explicit polynomial expression in
-- HINT: its arguments). `PolyBdd f` means `∃ c, ∀ n M, f n M ≤ c * ((n + 1) * (M + 1)) ^ c`.
@[blueprint "aux:arithimpl-pmp-polybdd-isize"
  (statement := /-- $\mathrm{prodPkgISize}$ is polynomially bounded. -/)]
theorem polyBdd_prodPkgISize : PolyBdd prodPkgISize := by
  unfold prodPkgISize prodISize prodStdSize prodMagSize reconSeqSize reconSumSize prodResSize
    resIsSize
  poly_bdd

macro_rules
  | `(tactic| poly_bdd_step) =>
    `(tactic| with_reducible apply PolyBdd.comp polyBdd_prodPkgISize)

/-! #### The standard bases, and the horizons -/

-- HINT: [C] a pure inequality over `ℕ` (no template). By definition
-- HINT: `reconParam qs = reconBits qs + qs.sum + 2 ^ reconBits qs / qs.prod`
-- HINT: (`unfold reconParam`). For `qs := CRT.crtPrimes N` the three summands are bounded by
-- HINT: `reconBits_crtPrimes_le (N : ℕ) : reconBits (CRT.crtPrimes N) ≤ 9 * N + 582` and
-- HINT: `two_pow_reconBits_div_le {qs : List ℕ} (hQ : 0 < qs.prod) :
-- HINT:   2 ^ reconBits qs / qs.prod ≤ 16 * (qs.length + 1)` (both in `ProdSize.lean`), and the
-- HINT: sum by `List.sum_le_length_nsmul (l : List ℕ) (n : ℕ) (h : ∀ x ∈ l, x ≤ n) :
-- HINT:   l.sum ≤ l.length • n` (`smul_eq_mul (a b : ℕ) : a • b = a * b`), with the facts of
-- HINT: `CRT.crtPrimes_spec (N : ℕ) : CRT.IsBasis (CRT.crtPrimes N) ∧
-- HINT:   (CRT.crtPrimes N).Pairwise (· < ·) ∧ (∀ q ∈ CRT.crtPrimes N, q ≤ 4 * N + 290) ∧
-- HINT:   (CRT.crtPrimes N).length ≤ 4 * N + 290 ∧ 2 ^ N < (CRT.crtPrimes N).prod ∧
-- HINT:   (CRT.crtPrimes N).prod ≤ 2 ^ N * (4 * N + 290)`
-- HINT: and `CRT.IsBasis.prod_pos (h : CRT.IsBasis qs) : 0 < qs.prod`. So the sum is at most
-- HINT: `(4 * N + 290) * (4 * N + 290)`, which is `(4 * N + 290) ^ 2` (`sq`, `Nat.mul_le_mul`),
-- HINT: and `(4 * N + 290) ^ 2 ≤ (4 * (k * k + 1) + 290) ^ 2` by
-- HINT: `Nat.pow_le_pow_left : n ≤ m → ∀ (i : ℕ), n ^ i ≤ m ^ i` with `hN`. After
-- HINT: `unfold reconParam prodPkgParam` the rest is linear arithmetic in the atoms `N`,
-- HINT: `k * k`, the two squares, the sum, the length and the quotient
-- HINT: `2 ^ reconBits (CRT.crtPrimes N) / (CRT.crtPrimes N).prod` (it occurs in the goal and in
-- HINT: its bound in the same form).
@[blueprint "aux:arithimpl-pmp-reconparam-le"
  (statement := /-- \emph{The size parameter of the standard bases is polynomial.} For
    $N\le k^2+1$ and the standard basis $\mathbf q$ for $N$ bits:
    $N_{\mathbf q}\le\mathrm{prodPkgParam}(k)$. (The horizon is $\le9N+582$, the at most
    $4N+290$ primes are $\le4N+290$, and at most $16\,(4N+291)$ multiples are compared.) -/)]
theorem prodPkg_reconParam_le {N k : ℕ} (hN : N ≤ k * k + 1) :
    reconParam (CRT.crtPrimes N) ≤ prodPkgParam k := by
  obtain ⟨hb, -, h3, h4, -, -⟩ := CRT.crtPrimes_spec N
  have hpos := hb.prod_pos
  have h1 := reconBits_crtPrimes_le N
  have h2 := two_pow_reconBits_div_le (qs := CRT.crtPrimes N) hpos
  have hsum : (CRT.crtPrimes N).sum ≤ (4 * N + 290) * (4 * N + 290) := by
    have h := List.sum_le_length_nsmul (CRT.crtPrimes N) (4 * N + 290) h3
    rw [smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul h4 le_rfl)
  have hN' : 4 * N + 290 ≤ 4 * (k * k + 1) + 290 := by omega
  have hsq : (4 * N + 290) * (4 * N + 290) ≤ (4 * (k * k + 1) + 290) * (4 * (k * k + 1) + 290) :=
    Nat.mul_le_mul hN' hN'
  have hlen : 16 * ((CRT.crtPrimes N).length + 1) ≤ 16 * (4 * (k * k + 1) + 291) := by
    have : (CRT.crtPrimes N).length + 1 ≤ 4 * (k * k + 1) + 291 := by omega
    omega
  unfold reconParam prodPkgParam
  have hsq' : (4 * (k * k + 1) + 290) ^ 2 = (4 * (k * k + 1) + 290) * (4 * (k * k + 1) + 290) :=
    sq _
  rw [hsq']
  omega

@[blueprint "aux:arithimpl-pmp-reconbits-le"
  (statement := /-- For $N\le k^2+1$ the horizon of the standard basis for $N$ bits is at most
    $\mathrm{prodPkgParam}(k)$ (it is a summand of the size parameter). -/)]
theorem prodPkg_reconBits_le {N k : ℕ} (hN : N ≤ k * k + 1) :
    reconBits (CRT.crtPrimes N) ≤ prodPkgParam k :=
  ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (prodPkg_reconParam_le hN)

-- HINT: [C] pure inequalities over `ℕ` (no template). From `hk`: `m ≤ k`, `m + 1 ≤ k` and
-- HINT: `B ≤ k` (`omega`). Products of variables:
-- HINT: `Nat.mul_le_mul : n₁ ≤ n₂ → m₁ ≤ m₂ → n₁ * m₁ ≤ n₂ * m₂` gives `m * B ≤ k * k` and
-- HINT: `(m + 1) * B ≤ k * k`, and `Nat.le_mul_self (n : ℕ) : n ≤ n * n` gives `k ≤ k * k`.
-- HINT: With these three facts in the context (stated with `have`) each of the four conjuncts
-- HINT: is linear arithmetic in the atoms `m * B`, `(m + 1) * B`, `k * k`, `B`, `k` (`omega`
-- HINT: knows `max`; or use `max_le : a ≤ c → b ≤ c → max a b ≤ c`).
@[blueprint "aux:arithimpl-pmp-succ-horizon"
  (statement := /-- For $m+1+B\le k$: the numbers of bits $mB+1$ and $(m+1)B+1$ and the width
    $\max(mB+1,B)$ are at most $k^2+1$, and the comparison horizon
    $\max((m+1)B+1,2\max(mB+1,B))$ of the recurrence is at most $2\,(k^2+1)$. -/)]
theorem prodPkg_succ_horizon_le {m B k : ℕ} (hk : m + 1 + B ≤ k) :
    m * B + 1 ≤ k * k + 1 ∧ (m + 1) * B + 1 ≤ k * k + 1 ∧ max (m * B + 1) B ≤ k * k + 1 ∧
      max ((m + 1) * B + 1) (2 * max (m * B + 1) B) ≤ 2 * (k * k + 1) := by
  have hm : m ≤ k := by omega
  have hm1 : m + 1 ≤ k := by omega
  have hB : B ≤ k := by omega
  have h1 : m * B ≤ k * k := Nat.mul_le_mul hm hB
  have h2 : (m + 1) * B ≤ k * k := Nat.mul_le_mul hm1 hB
  have h3 : k ≤ k * k := Nat.le_mul_self k
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact max_le (by omega) (by omega)
  · apply max_le
    · omega
    · have : max (m * B + 1) B ≤ k * k + 1 := max_le (by omega) (by omega)
      omega

/-! #### (ii) Sizes and depths of iterated products -/

-- HINT: [B] template: `mulPkg_size_depth_mulI` in `MulLaws.lean`,
-- HINT: `theorem mulPkg_size_depth_mulI {B : ℕ} {x y : Interface V B} {k M e : ℕ} (hk : B ≤ k)
-- HINT:     (hx : x.size ≤ M) (hy : y.size ≤ M) (hxd : x.depth ≤ e) (hyd : y.depth ≤ e) :
-- HINT:     (mulI x y).size ≤ mulPkgISize k M ∧ (mulI x y).depth ≤ e + 15`
-- HINT: (the pair of the two bounds of the semantics modules: the size bound, whose hypotheses
-- HINT: come from `size_bits_le (x : Interface V B) :
-- HINT:   x.sign.size ≤ x.size ∧ ∀ i : Fin B, (x.mag i).size ≤ x.size`, is enlarged by
-- HINT: monotonicity; the depth bound is used as it is). Here the two bounds are
-- HINT: `size_prodI_le {xs : Fin m → Interface V B} {M₀ : ℕ} (hs : ∀ t, (xs t).sign.size ≤ M₀)
-- HINT:   (hmag : ∀ t (i : Fin B), ((xs t).mag i).size ≤ M₀) :
-- HINT:   (prodI xs).size ≤ prodISize m B M₀` (`ProdSize.lean`) and
-- HINT: `depth_prodI_le {xs : Fin m → Interface V B} {e : ℕ} (hx : ∀ t, (xs t).depth ≤ e) :
-- HINT:   (prodI xs).depth ≤ e + 34` (`ProdSem.lean`).
-- HINT: What differs from the template: no factor is enlarged by hand. By definition
-- HINT: `prodPkgISize k M = prodISize k k M` (`unfold prodPkgISize`), and the bound is enlarged
-- HINT: in one step by `prodISize_mono {m m' B B' M M' : ℕ} (hm : m ≤ m') (hB : B ≤ B')
-- HINT:   (hM : M ≤ M') : prodISize m B M ≤ prodISize m' B' M'` with `hm`, `hB`, `le_rfl`.
@[blueprint "aux:arithimpl-pmp-size-depth-prodi"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$
    and $m,B\le k$: $|\mathsf{Prod}_m(\vec x)|\le\mathrm{prodPkgISize}(k,M)$ and
    $\mathrm{dp}(\mathsf{Prod}_m(\vec x))\le e+34$. -/)]
theorem prodPkg_size_depth_prodI {m B : ℕ} {xs : Fin m → Interface V B} {k M e : ℕ}
    (hm : m ≤ k) (hB : B ≤ k) (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) :
    (prodI xs).size ≤ prodPkgISize k M ∧ (prodI xs).depth ≤ e + 34 := by
  constructor
  · have h1 : (prodI xs).size ≤ prodISize m B M :=
      size_prodI_le (M₀ := M) (fun t => (size_bits_le (xs t)).1.trans (hx t))
        (fun t i => (size_bits_le (xs t)).2 i |>.trans (hx t))
    have h2 : prodISize m B M ≤ prodPkgISize k M := by
      unfold prodPkgISize
      exact prodISize_mono hm hB le_rfl
    exact h1.trans h2
  · exact depth_prodI_le hxd

-- HINT: [B] template: `mulPkg_bounded_umul` in `MulLaws.lean`,
-- HINT: `theorem mulPkg_bounded_umul {B : ℕ} {X Y : BitSeq V} {n k M e : ℕ} (hB : B ≤ k)
-- HINT:     (hn : n ≤ k) (hX : BitSeq.Bounded X B M e)
-- HINT:     (hY : BitSeq.Bounded Y (n + sumBlock B) M e) :
-- HINT:     BitSeq.Bounded (umul B X Y) n (mulPkgBitSize k M) (e + 12)`
-- HINT: (`intro i hi`, then the pair of the size bound of the semantics module, enlarged by
-- HINT: monotonicity, and of its depth bound). `BitSeq.Bounded X n M e` is by definition
-- HINT: `∀ k < n, (X k).size ≤ M ∧ (X k).depth ≤ e`. Here the two bounds are
-- HINT: `size_prodMagW_crtPrimes_le (N : ℕ) {Zs : List (BitSeq V)} {ℓ W M : ℕ}
-- HINT:   (hℓ : Zs.length ≤ ℓ) (hZ : ∀ Z ∈ Zs, ∀ k < W, (Z k).size ≤ M) (j : ℕ) :
-- HINT:   (prodMagW (CRT.crtPrimes N) W Zs j).size ≤ prodStdSize N ℓ W M` (`ProdSize.lean`) and
-- HINT: `depth_prodMagW_le {qs : List ℕ} (hqs : ∀ q ∈ qs, 0 < q) {Zs : List (BitSeq V)}
-- HINT:   {n e : ℕ} (hZ : ∀ Z ∈ Zs, ∀ k < n, (Z k).depth ≤ e) (j : ℕ) :
-- HINT:   (prodMagW qs n Zs j).depth ≤ e + 32` (`ProdSem.lean`). The members of the standard
-- HINT: basis are positive: `CRT.isBasis_crtPrimes (N : ℕ) : CRT.IsBasis (CRT.crtPrimes N)`, its
-- HINT: field `CRT.IsBasis.prime : CRT.IsBasis qs → ∀ q ∈ qs, Nat.Prime q`, and
-- HINT: `Nat.Prime.pos : Nat.Prime p → 0 < p`.
-- HINT: What differs from the template: the size bound is enlarged in one step, by
-- HINT: `prodStdSize_mono {N N' ℓ ℓ' W W' M M' : ℕ} (hN : N ≤ N') (hℓ : ℓ ≤ ℓ') (hW : W ≤ W')
-- HINT:   (hM : M ≤ M') : prodStdSize N ℓ W M ≤ prodStdSize N' ℓ' W' M'`, where
-- HINT: `prodPkgBitSize k M = prodStdSize (k * k + 1) k k M` by definition
-- HINT: (`unfold prodPkgBitSize`); the factors are bounded at every position (`hZ`), in
-- HINT: particular at the positions `< W`.
@[blueprint "aux:arithimpl-pmp-bounded-prodmagw"
  (statement := /-- For the standard basis $\mathbf q$ for $N\le k^2+1$ bits, at most $k$
    factors whose bits have size $\le M$ and depth $\le e$, and $W\le k$: the product
    $\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$ is
    $(n,\mathrm{prodPkgBitSize}(k,M),e+32)$-bounded for every $n$. -/)]
theorem prodPkg_bounded_prodMagW {N W k M e : ℕ} {Zs : List (BitSeq V)} (hN : N ≤ k * k + 1)
    (hℓ : Zs.length ≤ k) (hW : W ≤ k)
    (hZ : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) (n : ℕ) :
    BitSeq.Bounded (prodMagW (CRT.crtPrimes N) W Zs) n (prodPkgBitSize k M) (e + 32) := by
  intro i hi
  obtain ⟨hb, -, -, -, -, -⟩ := CRT.crtPrimes_spec N
  have hpos : ∀ q ∈ CRT.crtPrimes N, 0 < q := fun q hq => (hb.prime q hq).pos
  refine ⟨?_, ?_⟩
  · have h1 : (prodMagW (CRT.crtPrimes N) W Zs i).size ≤ prodStdSize N k W M :=
      size_prodMagW_crtPrimes_le N (ℓ := k) (W := W) (M := M) hℓ
        (fun Y hY j _ => (hZ Y hY j).1) i
    have h2 : prodStdSize N k W M ≤ prodPkgBitSize k M := by
      unfold prodPkgBitSize
      exact prodStdSize_mono hN le_rfl hW le_rfl
    exact h1.trans h2
  · exact depth_prodMagW_le hpos (fun Y hY j _ => (hZ Y hY j).2) i

@[blueprint "aux:arithimpl-pmp-maglist-bdd"
  (statement := /-- For interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$: every
    bit (at every position) of every magnitude sequence $|x_t|$ has size $\le M+1$ and depth
    $\le e+1$. -/)]
theorem prodPkg_magList_bdd {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) :
    ∀ Y ∈ magList xs, ∀ i, (Y i).size ≤ M + 1 ∧ (Y i).depth ≤ e + 1 := by
  intro Y hY i
  obtain ⟨t, rfl⟩ := mem_magList.1 hY
  exact magSeq_bounded (hx t) (hxd t) (i + 1) i (Nat.lt_succ_self i)

-- HINT: [A] same shape as `prodPkg_magList_bdd` above (a member of the list comes from some
-- HINT: index `t`; then the bound of that component of `xs t`). Here there is no lemma like
-- HINT: `mem_magList` for the list of the sign bits: by definition
-- HINT: `signList xs = (List.ofFn fun t => (xs t).sign).reverse` (`simp only [signList, …] at`
-- HINT: the membership hypothesis), with `List.mem_reverse : x ∈ as.reverse ↔ x ∈ as` and
-- HINT: `List.mem_ofFn : a ∈ List.ofFn f ↔ ∃ i, f i = a`; the bound of a sign bit is
-- HINT: `size_depth_sign_le (hM : x.size ≤ M) (he : x.depth ≤ e) :
-- HINT:   x.sign.size ≤ M ∧ x.sign.depth ≤ e`.
@[blueprint "aux:arithimpl-pmp-signlist-bdd"
  (statement := /-- For interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$: every
    sign bit $x_t^\pm$ has size $\le M$ and depth $\le e$. -/)]
theorem prodPkg_signList_bdd {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hx : ∀ t, (xs t).size ≤ M) (hxd : ∀ t, (xs t).depth ≤ e) :
    ∀ A ∈ signList xs, A.size ≤ M ∧ A.depth ≤ e := by
  intro A hA
  simp only [signList, List.mem_reverse, List.mem_ofFn] at hA
  obtain ⟨t, rfl⟩ := hA
  exact size_depth_sign_le (hx t) (hxd t)

@[blueprint "aux:arithimpl-pmp-parity-bdd"
  (statement := /-- If $\mathsf{Prod}_m(\vec x)$ has size $\le M$ and depth $\le e+1$, the
    parity formula $\mathrm{tb}_0(x_{m-1}^\pm,\dots,x_0^\pm)$ (an argument of the conjunction
    that is its sign bit) has size $\le M$ and depth $\le e$. -/)]
theorem prodPkg_parity_bdd {m B : ℕ} {xs : Fin m → Interface V B} {M e : ℕ}
    (hs : (prodI xs).size ≤ M) (hd : (prodI xs).depth ≤ e + 1) :
    (tallyBit (signList xs) 0).size ≤ M ∧ (tallyBit (signList xs) 0).depth ≤ e := by
  have h1 := Cert.size_eq_sign_add_mags (prodI xs)
  have h2 := Cert.depth_eq_max_sign_mags (prodI xs)
  have hss : (prodI xs).sign.size ≤ M := by omega
  have hsd : (prodI xs).sign.depth ≤ e + 1 := by omega
  exact bdd_of_mem_thr (A := tallyBit (signList xs) 0) (j := 2)
    (As := [tallyBit (signList xs) 0, Formula.or (prodI xs).mags]) (by simp) ⟨hss, hsd⟩

-- HINT: [B] template: `mulSignedSignCongr_atoms` in `MulLawsSigned.lean`,
-- HINT: `theorem mulSignedSignCongr_atoms {W W' : ℕ} {q : Formula V} {w : Interface V W}
-- HINT:     {w' : Interface V W'} {S e : ℕ} (hq : q.size ≤ S ∧ q.depth ≤ e + 1) (hw : w.size ≤ S)
-- HINT:     (hw' : w'.size ≤ S) (hwd : w.depth ≤ e) (hwd' : w'.depth ≤ e) :
-- HINT:     ∀ v, (![q, Formula.or w.mags, Formula.or w'.mags] v).size ≤ S ∧
-- HINT:       (![q, Formula.or w.mags, Formula.or w'.mags] v).depth ≤ e + 1`
-- HINT: (the bound of each disjunction of magnitude bits is first stated with `have`, from
-- HINT: `size_depth_or_mags (x : Interface V B) :
-- HINT:   (Formula.or x.mags).size ≤ x.size ∧ (Formula.or x.mags).depth ≤ x.depth + 1`; then one
-- HINT: `bdd_vecCons h <| …` per entry of the vector, closed by `bdd_vecEmpty`, the same
-- HINT: statement for the empty vector `![]`).
-- HINT: `bdd_vecCons (hA : A.size ≤ M ∧ A.depth ≤ e)
-- HINT:   (hu : ∀ v, (u v).size ≤ M ∧ (u v).depth ≤ e) :
-- HINT:   ∀ v, (Matrix.vecCons A u v).size ≤ M ∧ (Matrix.vecCons A u v).depth ≤ e`;
-- HINT: `bdd_mono (h : A.size ≤ M ∧ A.depth ≤ e) : A.size ≤ M' ∧ A.depth ≤ e'` proves its side
-- HINT: conditions `M ≤ M'`, `e ≤ e'` by `omega` from the context.
-- HINT: What differs from the template: six entries, in this order: the two given formulas
-- HINT: `p'`, `p` (`hp'`, `hp`, as they are), the disjunction for `u`, the sign bit of `x`
-- HINT: (`size_depth_sign_le (hM : x.size ≤ M) (he : x.depth ≤ e) :
-- HINT:   x.sign.size ≤ M ∧ x.sign.depth ≤ e`, relaxed from `e` to `e + 1`), the disjunction for
-- HINT: `l` and the disjunction for `r`.
@[blueprint "aux:arithimpl-pmp-succ-sign-atoms"
  (statement := /-- For formulas $p',p$ of size $\le M$ and depth $\le e+1$ and interfaces
    $x,u,l,r$ (of any widths) of size $\le M$ and depth $\le e$: the six formulas $p'$, $p$,
    $\bigvee_iu_i$, $x^\pm$, $\bigvee_il_i$, $\bigvee_ir_i$ have size $\le M$ and depth
    $\le e+1$. -/)]
theorem prodPkg_succ_sign_atoms {B W₁ W₂ W₃ : ℕ} {p' p : Formula V} {x : Interface V B}
    {u : Interface V W₁} {l : Interface V W₂} {r : Interface V W₃} {M e : ℕ}
    (hp' : p'.size ≤ M ∧ p'.depth ≤ e + 1) (hp : p.size ≤ M ∧ p.depth ≤ e + 1)
    (hx : x.size ≤ M) (hxd : x.depth ≤ e) (hu : u.size ≤ M) (hud : u.depth ≤ e)
    (hl : l.size ≤ M) (hld : l.depth ≤ e) (hr : r.size ≤ M) (hrd : r.depth ≤ e) :
    ∀ a, (![p', p, Formula.or u.mags, x.sign, Formula.or l.mags, Formula.or r.mags] a).size ≤
        M ∧
      (![p', p, Formula.or u.mags, x.sign, Formula.or l.mags, Formula.or r.mags] a).depth ≤
        e + 1 := by
  have hu' : (Formula.or u.mags).size ≤ M ∧ (Formula.or u.mags).depth ≤ e + 1 := by
    have h := size_depth_or_mags u
    omega
  have hl' : (Formula.or l.mags).size ≤ M ∧ (Formula.or l.mags).depth ≤ e + 1 := by
    have h := size_depth_or_mags l
    omega
  have hr' : (Formula.or r.mags).size ≤ M ∧ (Formula.or r.mags).depth ≤ e + 1 := by
    have h := size_depth_or_mags r
    omega
  have hx' : x.sign.size ≤ M ∧ x.sign.depth ≤ e + 1 := by
    have h := size_depth_sign_le hx hxd
    omega
  exact bdd_vecCons hp' <| bdd_vecCons hp <| bdd_vecCons hu' <|
    bdd_vecCons hx' <| bdd_vecCons hl' <| bdd_vecCons hr' bdd_vecEmpty

/-! #### The hypotheses on the factors -/

-- GENERAL: (it belongs next to `prodFacHyps`)
-- HINT: [C] an equality of lengths by induction over the list `Zs` (no template). By definition
-- HINT: `prodFacHyps Zs B N = Zs.flatMap fun Y => BitSeq.zeroSeqs Y B N` (`unfold prodFacHyps`),
-- HINT: and `List.flatMap_nil : List.flatMap f [] = []`,
-- HINT: `List.flatMap_cons : List.flatMap f (x :: xs) = f x ++ List.flatMap f xs`,
-- HINT: `List.length_append : (as ++ bs).length = as.length + bs.length`,
-- HINT: `List.length_cons : (a :: as).length = as.length + 1`,
-- HINT: `BitSeq.length_zeroSeqs (X : BitSeq V) (a b : ℕ) :
-- HINT:   (BitSeq.zeroSeqs X a b).length = b - a` (`LawCalc.lean`). In the step the goal is
-- HINT: `(N - B) + Zs.length * (N - B) = (Zs.length + 1) * (N - B)`:
-- HINT: `Nat.succ_mul (n m : ℕ) : n.succ * m = n * m + m` and `Nat.add_comm`.
@[blueprint "aux:arithimpl-pmp-length-fachyps"
  (statement := /-- The list $\mathrm{Fac}_{B,N}(\mathbf Z)$ for $j$ bit sequences has
    $j\,(N-B)$ sequents. -/)]
theorem prodPkg_length_prodFacHyps (Zs : List (BitSeq V)) (B N : ℕ) :
    (prodFacHyps Zs B N).length = Zs.length * (N - B) := by
  induction Zs with
  | nil => simp [prodFacHyps]
  | cons Y Zs ih =>
    rw [prodFacHyps, List.flatMap_cons, List.length_append, BitSeq.length_zeroSeqs,
      List.length_cons, Nat.succ_mul]
    have h : (List.flatMap (fun Y => Y.zeroSeqs B N) Zs).length = Zs.length * (N - B) := ih
    rw [h]
    omega

-- GENERAL: (it belongs next to `prodMagWidthLaw_derivable`)
@[blueprint "aux:arithimpl-pmp-length-prodmagwidth-hyps"
  (statement := /-- The law of the independence of the reading width for at most $k$ factors
    and the widths $W\le W'$ has at most $k\,W'$ hypothesis sequents. -/)]
theorem prodPkg_length_prodMagWidthLaw_hyps (qs : List ℕ) (W W' : ℕ) (Zs : List (BitSeq V))
    {k : ℕ} (hℓ : Zs.length ≤ k) :
    (prodMagWidthLaw qs W W' Zs).hyps.length ≤ k * W' := by
  simp only [prodMagWidthLaw, prodPkg_length_prodFacHyps]
  exact Nat.mul_le_mul hℓ (Nat.sub_le _ _)

-- GENERAL: (it belongs next to `prodMagBasisLaw_derivable`)
-- HINT: [A] same shape as `prodPkg_length_prodMagWidthLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and `prodPkg_length_prodFacHyps`, then the product of two
-- HINT: inequalities); here the law is `prodMagBasisLaw`, with the hypotheses
-- HINT: `prodFacHyps Zs B N`, of length `Zs.length * (N - B)` by
-- HINT: `prodPkg_length_prodFacHyps (Zs : List (BitSeq V)) (B N : ℕ) :
-- HINT:   (prodFacHyps Zs B N).length = Zs.length * (N - B)`;
-- HINT: `Nat.mul_le_mul : n₁ ≤ n₂ → m₁ ≤ m₂ → n₁ * m₁ ≤ n₂ * m₂`,
-- HINT: `Nat.sub_le (n m : ℕ) : n - m ≤ n`.
@[blueprint "aux:arithimpl-pmp-length-prodmagbasis-hyps"
  (statement := /-- The law of the independence of the basis for at most $k$ factors, with the
    horizon $N$ of the hypotheses on the factors, has at most $k\,N$ hypothesis sequents. -/)]
theorem prodPkg_length_prodMagBasisLaw_hyps (qs qs' : List ℕ) (W B : ℕ) (Zs : List (BitSeq V))
    (N : ℕ) {k : ℕ} (hℓ : Zs.length ≤ k) :
    (prodMagBasisLaw qs qs' W B Zs N).hyps.length ≤ k * N := by
  simp only [prodMagBasisLaw, prodPkg_length_prodFacHyps]
  exact Nat.mul_le_mul hℓ (Nat.sub_le _ _)

-- GENERAL: (it belongs next to `prodMagHighLaw_derivable`)
-- HINT: [A] same shape as `prodPkg_length_prodMagWidthLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and `prodPkg_length_prodFacHyps`, then the product of two
-- HINT: inequalities); here the law is `prodMagHighLaw`, with the hypotheses
-- HINT: `prodFacHyps Zs B N`, of length `Zs.length * (N - B)` by
-- HINT: `prodPkg_length_prodFacHyps (Zs : List (BitSeq V)) (B N : ℕ) :
-- HINT:   (prodFacHyps Zs B N).length = Zs.length * (N - B)`;
-- HINT: `Nat.mul_le_mul : n₁ ≤ n₂ → m₁ ≤ m₂ → n₁ * m₁ ≤ n₂ * m₂`,
-- HINT: `Nat.sub_le (n m : ℕ) : n - m ≤ n`.
@[blueprint "aux:arithimpl-pmp-length-prodmaghigh-hyps"
  (statement := /-- The law of the magnitude bound for at most $k$ factors, with the horizon
    $N$ of the hypotheses on the factors, has at most $k\,N$ hypothesis sequents. -/)]
theorem prodPkg_length_prodMagHighLaw_hyps (qs : List ℕ) (W B : ℕ) (Zs : List (BitSeq V))
    (N : ℕ) {k : ℕ} (hℓ : Zs.length ≤ k) :
    (prodMagHighLaw qs W B Zs N).hyps.length ≤ k * N := by
  simp only [prodMagHighLaw, prodPkg_length_prodFacHyps]
  exact Nat.mul_le_mul hℓ (Nat.sub_le _ _)

-- GENERAL: (it belongs next to `prodMagSuccLaw_derivable`)
-- HINT: [A] same shape as `prodPkg_length_prodMagWidthLaw_hyps` above (`simp only` with the
-- HINT: definition of the law and `prodPkg_length_prodFacHyps`, then the product of two
-- HINT: inequalities); here the law is `prodMagSuccLaw`, whose hypotheses are
-- HINT: `prodFacHyps (Z :: Zs) B N`: the list has one more member, so the length is
-- HINT: `(Z :: Zs).length * (N - B)` with
-- HINT: `List.length_cons : (a :: as).length = as.length + 1`, and the hypothesis is
-- HINT: `hℓ : Zs.length + 1 ≤ k`.
-- HINT: `prodPkg_length_prodFacHyps (Zs : List (BitSeq V)) (B N : ℕ) :
-- HINT:   (prodFacHyps Zs B N).length = Zs.length * (N - B)`;
-- HINT: `Nat.mul_le_mul : n₁ ≤ n₂ → m₁ ≤ m₂ → n₁ * m₁ ≤ n₂ * m₂`,
-- HINT: `Nat.sub_le (n m : ℕ) : n - m ≤ n`.
@[blueprint "aux:arithimpl-pmp-length-prodmagsucc-hyps"
  (statement := /-- The law of the recurrence in one basis for $j$ old factors with
    $j+1\le k$, with the horizon $N$ of the hypotheses on the factors, has at most $k\,N$
    hypothesis sequents. -/)]
theorem prodPkg_length_prodMagSuccLaw_hyps (qs : List ℕ) (W b K B : ℕ) (Z : BitSeq V)
    (Zs : List (BitSeq V)) (N : ℕ) {k : ℕ} (hℓ : Zs.length + 1 ≤ k) :
    (prodMagSuccLaw qs W b K B Z Zs N).hyps.length ≤ k * N := by
  simp only [prodMagSuccLaw, prodPkg_length_prodFacHyps, List.length_cons]
  exact Nat.mul_le_mul hℓ (Nat.sub_le _ _)

-- GENERAL: (it belongs next to `prodFacHyps`)
@[blueprint "aux:arithimpl-pmp-fac-cons"
  (statement := /-- If each sequent of $\mathrm{Fac}_{B,N}(Z,\mathbf Z)$ is derivable, so are
    the sequents $Z_i\Rightarrow$ ($B\le i<N$) and each sequent of
    $\mathrm{Fac}_{B,N}(\mathbf Z)$, within the same bounds. -/)]
theorem prodPkg_fac_cons {hyps : Set (Sequent V)} {Z : BitSeq V} {Zs : List (BitSeq V)}
    {B N d s : ℕ} (h : DerivesEach hyps d s (prodFacHyps (Z :: Zs) B N)) :
    DerivesEach hyps d s (BitSeq.zeroSeqs Z B N) ∧ DerivesEach hyps d s (prodFacHyps Zs B N) :=
  ⟨h.of_subset fun _ hS => List.mem_flatMap.2 ⟨Z, List.mem_cons_self, hS⟩,
    h.of_subset fun _ hS => by
      obtain ⟨Y, hY, hS'⟩ := List.mem_flatMap.1 hS
      exact List.mem_flatMap.2 ⟨Y, List.mem_cons_of_mem _ hY, hS'⟩⟩

@[blueprint "aux:arithimpl-pmp-maglist-fac"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ and every $N$: the sequents
    $\mathrm{Fac}_{B,N}(|x_{m-1}|,\dots,|x_0|)$ are initial sequents (the magnitude sequences
    are the formula $\bot$ from $B$ on), derivable with depth $1$ and size $2$. -/)]
theorem prodPkg_magList_fac {hyps : Set (Sequent V)} {m B : ℕ} (xs : Fin m → Interface V B)
    (N : ℕ) : DerivesEach hyps 1 2 (prodFacHyps (magList xs) B N) := by
  intro S hS
  obtain ⟨Y, hY, hS'⟩ := List.mem_flatMap.1 hS
  obtain ⟨t, rfl⟩ := mem_magList.1 hY
  exact mulPkg_magSeq_high_derivesEach (xs t) le_rfl N S hS'

/-! #### Truncations -/

-- GENERAL:
@[blueprint "aux:arithimpl-pmp-take-lt"
  (statement := /-- Below $K$ the truncation of $X$ to $K$ bits has the bits of $X$. -/)]
theorem prodPkg_take_of_lt (X : BitSeq V) {K i : ℕ} (h : i < K) : BitSeq.take K X i = X i :=
  ite_eq_left h

-- GENERAL:
@[blueprint "aux:arithimpl-pmp-take-le"
  (statement := /-- From $K$ on the truncation of $X$ to $K$ bits is the formula $\bot$. -/)]
theorem prodPkg_take_of_le (X : BitSeq V) {K i : ℕ} (h : K ≤ i) :
    BitSeq.take K X i = Formula.bot :=
  ite_eq_right (not_lt.2 h)

end ProdPkgAux

/-! ### Canonical output -/

-- PROOF (structural, the proof of `mulI_can_derives`). `(prodI xs).sign` is
-- `and [tallyBit (signList xs) 0, N]` with `N = Formula.or (prodI xs).mags` (`rfl`).
-- `N ⟹ (prodI xs).mags` by `Derives.orL_uniform` over the `m B + 1 ≤ k² + 1` disjuncts
-- (weakened initial sequents); `(prodI xs).sign ⟹ N` by `Derives.and_elim_le`; one cut
-- (`Derives.cut_append_le`). No property of the product is used.
-- Bounds: `prodPkg_size_depth_prodI` (`size_prodI_le`, `prodISize_mono` to
-- `prodPkgISize k M = prodISize k k M`, and `depth_prodI_le`). Depth: `e + 35`.
@[blueprint "aux:arithimpl-prodm-prodi-can"
  (statement := /-- There is $c$ such that for $B$-interfaces $x_0,\dots,x_{m-1}$ of size
    $\le M$ and depth $\le e$, every $k\ge m+B$ and every $\mathcal H$:
    $\mathrm{Can}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}))$ is derivable from $\mathcal H$ with
    depth $e+38$ and size $c\,((k+1)(M+1))^c$. -/)]
theorem prodI_can_derives : ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} (hyps : Set (Sequent V))
    (xs : Fin m → Interface V B) (k M e : ℕ), m + B ≤ k → (∀ t, (xs t).size ≤ M) →
    (∀ t, (xs t).depth ≤ e) →
    Derives hyps (e + 38) (c * ((k + 1) * (M + 1)) ^ c) (prodI xs).canSeq := by
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} hyps xs k M e hk hx hxd =>
    Derives.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- Notation: $u=\mathsf{Prod}_m(\vec x)$ has size $\le S=\mathrm{prodPkgISize}(k,M)$ and
    depth $\le e+34$; $N=\bigvee_ju_j$; the sign bit of $u$ is the conjunction of the parity
    of the sign bits and of $N$. -/
    have hu := prodPkg_size_depth_prodI (k := k) (by omega) (by omega) hx hxd
    have h1 := Cert.size_eq_sign_add_mags (prodI xs)
    have h2 := Cert.depth_eq_max_sign_mags (prodI xs)
    have hpos := Formula.size_pos (prodI xs).sign
    have hss : (prodI xs).sign.size ≤ prodPkgISize k M := by omega
    have hsd : (prodI xs).sign.depth ≤ e + 35 := by omega
    /-- Step 1: $N\Rightarrow u_0,\dots,u_{mB}$ (disjunction left on weakened initial
    sequents). -/
    have hor : Derives hyps (e + 35) _ ([Formula.or (prodI xs).mags] ⟹ (prodI xs).mags) :=
      Derives.orL_uniform (Γ := []) (m := k * k + 1) (N := 2 * prodPkgISize k M)
        (fun A hA => by
          have hAs := size_le_sizeList hA
          have hAd := depth_le_depthList hA
          have a0 : Derives hyps (e + 35) (2 * prodPkgISize k M + 1) ([A] ⟹ [A]) :=
            (Derives.ax A).mono_bounds (by omega) (by omega)
          exact a0.weaken_le (L := 2 * prodPkgISize k M) (List.Subset.refl _)
            (List.cons_subset.2 ⟨hA, List.nil_subset _⟩) (by seq_arith) (by seq_arith))
        (by
          rw [Cert.length_mags]
          exact Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega)))
        (by seq_arith) (by seq_arith)
    /-- Step 2: the sign bit implies $N$ (conjunction elimination); one cut. -/
    have hand : Derives hyps (e + 35) _ ([(prodI xs).sign] ⟹ [Formula.or (prodI xs).mags]) :=
      Derives.and_elim_le (As := [tallyBit (signList xs) 0, Formula.or (prodI xs).mags])
        (N := prodPkgISize k M) (by simp) hsd hss
    have fin : Derives hyps (e + 38) _ (prodI xs).canSeq :=
      (hand.cut_append_le (Γ₁ := [(prodI xs).sign]) (Δ₁ := []) (Γ₂ := [])
        (Δ₂ := (prodI xs).mags) hor).mono_depth
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-prodm-prodcan-concl"
  (statement := /-- The conclusion of the law ``canonical output'' for the
    iterated-multiplication template is the sequent
    $\mathrm{Can}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}))$ for the formal inputs. -/)]
theorem prodCanLaw_concl (m B : ℕ) :
    ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodCanLaw
        m B).concl =
      [(prodI fun t : Fin m => (input t : Interface (ArithVar m B) B)).canSeq] := by
  rw [← prodOf_eq_prodI addTemplate mulTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-prod-can-derivable"
  (statement := /-- \emph{I2 for iterated multiplication (canonical output).} There is $c$
    such that for all $m$ and $B\ge1$ the law
    $\mathrm{Can}(x_0),\dots,\mathrm{Can}(x_{m-1})\vdash
    \mathrm{Can}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}))$ for the iterated-multiplication template
    is derivable with depth $d_0$ and size $c\,(m+B)^c$. -/)]
theorem prodCanLaw_derivable : ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B →
    ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodCanLaw
      m B).Derivable prodD₀ (c * (m + B) ^ c) := by
  obtain ⟨c₁, h₁⟩ := prodI_can_derives.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
  case main =>
    /-- All sizes are expressed in $k=m+B\ge1$. The formal inputs have size $B+1\le k+1$ and
    depth $0$: depth $38\le d_0$. -/
    obtain ⟨k, hk⟩ : ∃ k, k = m + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Derivable.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
        ArithTemplates).prodCanLaw m B).hyps}
      (fun t : Fin m => (input t : Interface (ArithVar m B) B)) k (k + 1) 0 (by omega)
      (fun t => (depth_size_input t).2.le.trans (by omega)) (fun t => (depth_size_input t).1.le)
    have fin := Law.Derivable.of_concl_eq
      ((DerivesEach.single key).mono_depth (d' := prodD₀) (by decide)) (prodCanLaw_concl m B)
    exact fin
  case hg => poly_bdd

/-! ### Padding -/

-- PROOF. `qs := crtPrimes (m B + 1)`, `qs' := crtPrimes (m B' + 1)` (generalized to
-- arbitrary lists once their properties are stated), `N := prodPkgParam k + k` the horizon
-- of the hypotheses on the factors, which are given at every horizon.
--  1. `prodMagW qs' B' Zs ≡ prodMagW qs' B Zs` (`prodMagWidthLaw_derivable qs' B B' Zs`).
--  2. `prodMagW qs' B Zs ≡ prodMagW qs B Zs` (`prodMagBasisLaw_derivable qs' qs B B Zs N`;
--     both products are `> 2 ^ (m B + 1)`: `CRT.two_pow_lt_crtMod`, monotone in the number
--     of bits for `qs'`).
--  3. `prodMagW qs' B Zs` has no bits from `m B + 1` on (`prodMagHighLaw_derivable qs' B B Zs
--     N`), hence neither has `prodMagW qs' B' Zs` below `m B' + 1` (1,
--     `DerivesEach.zeroSeqs_of_eqSeqs_zeroSeqs`).
--  On the bits `i ≤ m B` the two truncations are equivalent (1, 2, restricted by
--  `DerivesEach.eqSeqs_mono`: `m B + 1 ≤` the horizons, `lt_reconBits_crtPrimes`), and on
--  `m B < i ≤ m B'` the left one is false (3) and the right one is the formula `⊥`:
--  `DerivesEach.eqSeqs_split`, `DerivesEach.iffSeqs_of_false`.
-- Sizes: `reconParam` of the two bases is `≤ prodPkgParam k` (`prodPkg_reconParam_le`).
-- Depth: the laws at factors of depth `e`: `e + 120`, `e + 36`.
@[blueprint "aux:arithimpl-pmp-pad-list"
  (statement := /-- \emph{Padding, for lists of bit sequences.} There is $c$ such that for
    bit sequences $Z^{(1)},\dots,Z^{(m)}$ whose bits have size $\le M$ and depth $\le e$,
    $B\le B'$, every $k\ge m+B'$ and every $\mathcal H$ from which the sequents
    $\mathrm{Fac}_{B,N}(\mathbf Z)$ are derivable with depth $1$ and size $2$ for every $N$:
    with $\mathbf q,\mathbf q'$ the standard bases for $mB+1$ and $mB'+1$ bits, each sequent
    of
    \[ (\mathrm{PROD}_{\mathbf q',B'}(\mathbf Z)_i)_{i\le mB'}\ \equiv_{mB'+1}\
       (\mathrm{PROD}_{\mathbf q,B}(\mathbf Z)_i)_{i\le mB} \]
    (the truncations to $mB'+1$ and to $mB+1$ bits) is derivable from $\mathcal H$ with depth
    $e+120$ and size $c\,((k+1)(M+1))^c$. -/)]
theorem prodPkg_pad_list_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (Zs : List (BitSeq V)) (m B B' k M e : ℕ), Zs.length = m → B ≤ B' → m + B' ≤ k →
    (∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
    (∀ N, DerivesEach hyps 1 2 (prodFacHyps Zs B N)) →
    DerivesEach hyps (e + 120) (c * ((k + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs (BitSeq.take (m * B' + 1) (prodMagW (CRT.crtPrimes (m * B' + 1)) B' Zs))
        (BitSeq.take (m * B + 1) (prodMagW (CRT.crtPrimes (m * B + 1)) B Zs))
        (m * B' + 1)) := by
  obtain ⟨c₁, h₁⟩ := prodMagWidthLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := prodMagBasisLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := prodMagHighLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps Zs m B B' k M e hlen hBB hk
    hbd hfac => DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- Notation: $\mathbf q$, $\mathbf q'$ the standard bases for $mB+1$ and $mB'+1$ bits,
    with horizons $n,n'$; $N=\mathrm{prodPkgParam}(k)+k$ the horizon of the hypotheses on the
    factors. -/
    subst hlen
    have hℓ : Zs.length ≤ k := by omega
    have hmB : Zs.length * B ≤ Zs.length * B' := Nat.mul_le_mul_left _ hBB
    have hN' : Zs.length * B' + 1 ≤ k * k + 1 :=
      Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega))
    have hN : Zs.length * B + 1 ≤ k * k + 1 := by omega
    have hqs := CRT.isBasis_crtPrimes (Zs.length * B + 1)
    have hqs' := CRT.isBasis_crtPrimes (Zs.length * B' + 1)
    have hR := prodPkg_reconParam_le hN
    have hR' := prodPkg_reconParam_le hN'
    have hn := prodPkg_reconBits_le hN
    have hn' := prodPkg_reconBits_le hN'
    have hlt := lt_reconBits_crtPrimes (Zs.length * B + 1)
    have hlt' := lt_reconBits_crtPrimes (Zs.length * B' + 1)
    have hQ : 2 ^ (Zs.length * B + 1) ≤ (CRT.crtPrimes (Zs.length * B + 1)).prod :=
      (CRT.two_pow_lt_crtMod _).le
    have hQ' : 2 ^ (Zs.length * B + 1) ≤ (CRT.crtPrimes (Zs.length * B' + 1)).prod :=
      (Nat.pow_le_pow_right two_pos (by omega)).trans (CRT.two_pow_lt_crtMod _).le
    have fac : DerivesEach hyps (e + 120) 2 (prodFacHyps Zs B (prodPkgParam k + k)) :=
      (hfac _).mono_depth
    have fac' : DerivesEach hyps (e + 120) 2 (prodFacHyps Zs B B') := (hfac B').mono_depth
    have bP := prodPkg_bounded_prodMagW (W := B') hN' hℓ (by omega) hbd (Zs.length * B' + 1)
    /-- From here on the two bases are arbitrary lists with these properties. -/
    generalize CRT.crtPrimes (Zs.length * B + 1) = qs at *
    generalize CRT.crtPrimes (Zs.length * B' + 1) = qs' at *
    /-- Step 1: the reading width, in the basis $\mathbf q'$. -/
    have s1 : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs' B' Zs) (prodMagW qs' B Zs) (reconBits qs')) :=
      ((h₁ qs' B B' Zs M e hqs' hBB (fun Y hY i _ => hbd Y hY i)).of_le le_rfl
        (polyBound_mono (n' := prodPkgParam k + 2 * k) (by omega) le_rfl)).apply
        (D := e + 120) (r := k * k) (by omega)
        ((prodPkg_length_prodMagWidthLaw_hyps _ _ _ _ hℓ).trans
          (Nat.mul_le_mul_left _ (by omega))) fac'
    /-- Step 2: the two bases, at the reading width $B$. -/
    have s2 : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs' B Zs) (prodMagW qs B Zs)
          (max (reconBits qs') (reconBits qs))) :=
      ((h₂ qs' qs B B Zs (prodPkgParam k + k) M e hqs' hqs hQ' hQ le_rfl (by omega)
        hbd).of_le le_rfl
        (polyBound_mono (n' := 2 * prodPkgParam k + 2 * k) (by omega) le_rfl)).apply
        (D := e + 120) (r := k * (prodPkgParam k + k)) (by omega)
        (prodPkg_length_prodMagBasisLaw_hyps _ _ _ _ _ _ hℓ) fac
    /-- Step 3: the product over $\mathbf q'$ has no bits from $mB+1$ on. -/
    have s3 : DerivesEach hyps (e + 120) _
        (BitSeq.zeroSeqs (prodMagW qs' B Zs) (Zs.length * B + 1) (reconBits qs')) :=
      ((h₃ qs' B B Zs (prodPkgParam k + k) M e hqs' hQ' le_rfl (by omega) hbd).of_le le_rfl
        (polyBound_mono (n' := prodPkgParam k + 2 * k) (by omega) le_rfl)).apply
        (D := e + 120) (r := k * (prodPkgParam k + k)) (by omega)
        (prodPkg_length_prodMagHighLaw_hyps _ _ _ _ _ hℓ) fac
    /-- On the bits $i\le mB$ the two products are equivalent (1, 2); on $mB<i\le mB'$ the
    left one is false (1, 3). -/
    have E1 : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs' B' Zs) (prodMagW qs B Zs) (Zs.length * B + 1)) :=
      (s1.eqSeqs_mono (by omega)).eqSeqs_trans (s2.eqSeqs_mono (by omega))
    have Z1 : DerivesEach hyps (e + 120) _
        (BitSeq.zeroSeqs (prodMagW qs' B' Zs) (Zs.length * B + 1) (Zs.length * B' + 1)) :=
      (s1.eqSeqs_mono (n' := Zs.length * B' + 1) (by omega)).zeroSeqs_of_eqSeqs_zeroSeqs
        (s3.zeroSeqs_mono le_rfl (by omega))
    have fin : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs (BitSeq.take (Zs.length * B' + 1) (prodMagW qs' B' Zs))
          (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) (Zs.length * B' + 1)) :=
      DerivesEach.eqSeqs_split (W := Zs.length * B + 1)
        (fun i hi hiW => (E1.eqSeqs_bit hiW).iffSeqs_congr (prodPkg_take_of_lt _ hi).symm
          (prodPkg_take_of_lt _ hiW).symm)
        (fun i hi hWi => DerivesEach.iffSeqs_of_false (M := prodPkgBitSize k M + 1)
          ((Z1.zeroSeqs_bit hWi hi).zero_congr (prodPkg_take_of_lt _ hi).symm)
          ((Derives.bot_nil.mono_depth (d' := e + 120)).zero_congr
            (prodPkg_take_of_le _ hWi).symm)
          (by rw [prodPkg_take_of_lt _ hi]; exact bdd_mono (bP i hi))
          (by rw [prodPkg_take_of_le _ hWi]; exact ⟨by simp, by simp⟩))
    exact fin
  case hf => poly_bdd

-- PROOF. `Zs := magList xs` (also the list of the padded interfaces: `magList_pad`);
-- `magSeq (prodI xs) = take (m B + 1) (prodMagW qs B Zs)` and
-- `magSeq (prodI (pad xs)) = take (m B' + 1) (prodMagW qs' B' Zs)` (`magSeq_prodI`), and
-- `max (m B' + 1) (m B + 1) = m B' + 1`. The factors `magSeq (xs t)` are the formula `⊥`
-- from `B` on: every `prodFacHyps Zs B N` is derivable (`prodPkg_magList_fac`), and they are
-- bounded at every position (`prodPkg_magList_bdd`). So the statement is
-- `prodPkg_pad_list_derivesEach` at `Zs`, with the bounds `M + 1`, `e + 1`.
-- Depth: `e + 121`.
@[blueprint "aux:arithimpl-prodm-prodpad-mag"
  (statement := /-- \emph{The magnitudes of the padding law.} There is $c$ such that for
    $B$-interfaces $x_0,\dots,x_{m-1}$ of size $\le M$ and depth $\le e$, $1\le B\le B'$, every
    $k\ge m+B'$ and every $\mathcal H$: each sequent of
    $|\mathsf{Prod}_m(\mathrm{pad}_{B'}\vec x)|\equiv_{mB'+1}|\mathsf{Prod}_m(\vec x)|$ is
    derivable from $\mathcal H$ with depth $e+124$ and size $c\,((k+1)(M+1))^c$. -/)]
theorem prodPad_mag_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ}
    (hyps : Set (Sequent V)) (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ), 1 ≤ B →
    m + B' ≤ k → (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
    DerivesEach hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs (magSeq (prodI fun t => (xs t).pad h)) (magSeq (prodI xs))
        (max (m * B' + 1) (m * B + 1))) := by
  obtain ⟨c₁, h₁⟩ := prodPkg_pad_list_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B B'} hyps xs h k M e hB hk hx
    hxd => DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- The magnitude sequences are the truncations of the unsigned products of the list of
    the magnitude sequences (padding does not change the list); the factors are the formula
    $\bot$ from $B$ on. -/
    have hmax : max (m * B' + 1) (m * B + 1) = m * B' + 1 :=
      max_eq_left (Nat.succ_le_succ (Nat.mul_le_mul_left m h))
    have key := (h₁ hyps (magList xs) m B B' k (M + 1) (e + 1) (length_magList xs).1 h hk
      (prodPkg_magList_bdd hx hxd) (prodPkg_magList_fac xs)).mono_depth (d' := e + 124)
    have fin : DerivesEach hyps (e + 124) _
        (BitSeq.eqSeqs (magSeq (prodI fun t => (xs t).pad h)) (magSeq (prodI xs))
          (max (m * B' + 1) (m * B + 1))) := (by
      rw [hmax, magSeq_prodI, magSeq_prodI, (magList_pad xs h).1]
      exact key)
    exact fin
  case hf => poly_bdd

-- PROOF. `l := prodI (pad xs)`, `r := prodI xs`; `signList (pad xs) = signList xs` (`rfl`),
-- so `l.sign = and [p, N_l]`, `r.sign = and [p, N_r]` with the same
-- `p = tallyBit (signList xs) 0` and `N_l`, `N_r` the disjunctions of the magnitude bits.
--  1. The magnitude sequents of `l ≐ r`: `prodPad_mag_derivesEach`.
--  2. `N_l ⟺ N_r` (`mulPkg_or_mags_iff` with 1; the widths are `≤` the horizon, which is
--     `≤ k² + 1`).
--  3. The schema `mulSignedSignCongrLaw p N_l N_r` (`Law.step_of_abstract`).
--  `DerivesEach.interface_eqSeqs` joins the sign and the magnitude sequents.
-- Bounds of `l`, `r`: `prodPkg_size_depth_prodI` at the padded interfaces (size `≤ M + k`,
-- depth `≤ e + 1`) and at the given ones; of `p`: `prodPkg_parity_bdd`.
@[blueprint "aux:arithimpl-prodm-prodi-pad"
  (statement := /-- There is $c$ such that for $B$-interfaces $x_0,\dots,x_{m-1}$ of size
    $\le M$ and depth $\le e$, $1\le B\le B'$, every $k\ge m+B'$ and every $\mathcal H$: each
    sequent of $\mathsf{Prod}_m(\mathrm{pad}_{B'}x_0,\dots,\mathrm{pad}_{B'}x_{m-1})\doteq
    \mathsf{Prod}_m(x_0,\dots,x_{m-1})$ is derivable from $\mathcal H$ with depth $e+124$ and
    size $c\,((k+1)(M+1))^c$. -/)]
theorem prodI_pad_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {m B B' : ℕ} (hyps : Set (Sequent V))
    (xs : Fin m → Interface V B) (h : B ≤ B') (k M e : ℕ), 1 ≤ B → m + B' ≤ k →
    (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
    DerivesEach hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
      (prodI (fun t => (xs t).pad h) ≐ prodI xs) := by
  obtain ⟨c₁, h₁⟩ := prodPad_mag_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B B'} hyps xs h k M e hB hk hx
    hxd => DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- Notation: $l=\mathsf{Prod}_m(\mathrm{pad}\,\vec x)$, $r=\mathsf{Prod}_m(\vec x)$. The
    padded interfaces have size $\le M+k$ and depth $\le e+1$; $l$ and $r$ have size
    $\le S=\mathrm{prodPkgISize}(k,M+k)$ and depth $\le e+35$. -/
    have hmag := h₁ hyps xs h k M e hB hk hx hxd
    have hxp : ∀ t, ((xs t).pad h).size ≤ M + k := fun t => by
      have := hx t
      rw [Interface.size_pad]
      omega
    have hxpd : ∀ t, ((xs t).pad h).depth ≤ e + 1 := fun t =>
      (Interface.depth_pad_le (xs t) h).trans (by have := hxd t; omega)
    have hl := prodPkg_size_depth_prodI (k := k) (by omega) (by omega) hxp hxpd
    have hr := prodPkg_size_depth_prodI (k := k) (M := M + k) (e := e + 1) (by omega)
      (by omega) (fun t => (hx t).trans (by omega)) (fun t => (hxd t).trans (by omega))
    have hH : max (m * B' + 1) (m * B + 1) ≤ k * k + 1 :=
      max_le (Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega)))
        (Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega)))
    /-- The disjunctions of the magnitude bits of $l$ and of $r$ are equivalent. -/
    have hor := (mulPkg_or_mags_iff hl.1 hr.1 hl.2 hr.2 (n := max (m * B' + 1) (m * B + 1))
      (le_max_left _ _) (le_max_right _ _) (D := e + 124) (by omega) hmag).mono_bounds le_rfl
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH) _)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH) _))
    /-- The sign bits: the same parity formula $p$, and the congruence of the sign bit. -/
    have hq := prodPkg_parity_bdd (e := e + 34) hr.1 (hr.2.trans (by omega))
    have hsign : DerivesEach hyps (e + 124) _
        (Formula.iffSeqs (prodI fun t => (xs t).pad h).sign (prodI xs).sign) :=
      Law.step_of_abstract _ mulSignedSignCongrLaw_valid (k := 3) (by decide) _
        (mulSignedSignCongrLaw_subst (tallyBit (signList xs) 0)
          (Formula.or (prodI fun t => (xs t).pad h).mags) (Formula.or (prodI xs).mags))
        (mulSignedSignCongr_atoms (S := prodPkgISize k (M + k)) (e := e + 35) (bdd_mono hq)
          hl.1 hr.1 (hl.2.trans (by omega)) (hr.2.trans (by omega)))
        (by omega) hor
    have fin := hsign.interface_eqSeqs hmag
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-prodm-prodpadding-concl"
  (statement := /-- The conclusions of the padding law for the iterated-multiplication
    template are the sequents of
    $\mathsf{Prod}_m(\mathrm{pad}\,x_0,\dots,\mathrm{pad}\,x_{m-1})\doteq
    \mathsf{Prod}_m(x_0,\dots,x_{m-1})$ for the formal inputs. -/)]
theorem prodPaddingLaw_concl (m B B' : ℕ) (h : B ≤ B') :
    ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodPaddingLaw
        m B B' h).concl =
      (prodI (fun t : Fin m => (input t : Interface (ArithVar m B) B).pad h) ≐
        prodI fun t : Fin m => (input t : Interface (ArithVar m B) B)) := by
  rw [← prodOf_eq_prodI addTemplate mulTemplate sumTemplate,
    ← prodOf_eq_prodI addTemplate mulTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-prod-padding-derivable"
  (statement := /-- \emph{I2 for iterated multiplication (padding).} There is $c$ such that
    for all $m$ and $1\le B\le B'$ the law
    $\vdash\mathsf{Prod}_{m,B'}(\mathrm{pad}\,\vec x)\doteq\mathsf{Prod}_{m,B}(\vec x)$ for the
    iterated-multiplication template is derivable with depth $d_0$ and size
    $c\,(m+B')^c$. -/)]
theorem prodPaddingLaw_derivable : ∃ c : ℕ, ∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
    ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodPaddingLaw
      m B B' h).Derivable prodD₀ (c * (m + B') ^ c) := by
  obtain ⟨c₁, h₁⟩ := prodI_pad_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B B' h hB => ?main⟩
  case main =>
    /-- All sizes are expressed in $k=m+B'\ge1$. The formal inputs have size $B+1\le k+1$ and
    depth $0$: depth $124\le d_0$. -/
    obtain ⟨k, hk⟩ : ∃ k, k = m + B' := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Derivable.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
        ArithTemplates).prodPaddingLaw m B B' h).hyps}
      (fun t : Fin m => (input t : Interface (ArithVar m B) B)) h k (k + 1) 0 hB (by omega)
      (fun t => (depth_size_input t).2.le.trans (by omega)) (fun t => (depth_size_input t).1.le)
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := prodD₀) (by decide))
      (prodPaddingLaw_concl m B B' h)
    exact fin
  case hg => poly_bdd

/-! ### The recurrence -/

-- PROOF. `K := m B + 1`, `b := sumBlock K`, `h₀ := (m + 1) B + 1 = K + B`;
-- `qs := crtPrimes K`, `qs₁ := crtPrimes h₀` (generalized to arbitrary lists once their
-- properties are stated), `F := prodMagW qs B Zs`, `G := prodMagW qs₁ B Zs`,
-- `F₁ := prodMagW qs₁ B (Z :: Zs)`, `N := prodPkgParam k + k`.
--  1. `F₁ ≡ umulB b K G Z` (`prodMagSuccLaw_derivable qs₁ B b K B Z Zs N`:
--     `2 ^ ((m + 1) B + 1) < Q₁`), restricted to `h₀` bits (`h₀ + 1 < reconBits qs₁`:
--     `lt_reconBits_crtPrimes`).
--  2. `G ≡ F` (`prodMagBasisLaw_derivable qs₁ qs B B Zs N`: both products are
--     `≥ 2 ^ (m B + 1)`), hence `G ≡ take K F` on `K` bits (`DerivesEach.eqSeqs_congr`).
--  3. `umulB b K G Z ≡ umulB b K (take K F) Z` on `h₀` bits (`umulCongrLaw_derivable` with 2
--     and the reflexivity of `Z`).
--  `DerivesEach.eqSeqs_trans` of 1 and 3.
-- Bounds: `prodPkg_bounded_prodMagW`, `umulOne_bounded_take`; the operands of the congruence
-- have size `≤ prodPkgBitSize k M + M + 1` and depth `≤ e + 33`.
-- Depth: 1, 2 at factors of depth `e`: `e + 120`; `umulCongrLaw`: `e + 75`.
@[blueprint "aux:arithimpl-pmp-succ-list"
  (statement := /-- \emph{The recurrence, for lists of bit sequences.} There is $c$ such
    that for bit sequences $Z,Z^{(1)},\dots,Z^{(m)}$ whose bits have size $\le M$ and depth
    $\le e$, every $k\ge m+1+B$ and every $\mathcal H$ from which the sequents
    $\mathrm{Fac}_{B,N}(Z,\mathbf Z)$ are derivable with depth $1$ and size $2$ for every
    $N$: with $K=mB+1$, $h_0=(m+1)B+1$, $\mathbf q,\mathbf q_1$ the standard bases for $K$
    and $h_0$ bits and $F=\mathrm{PROD}_{\mathbf q,B}(\mathbf Z)$, each sequent of
    \[ \mathrm{PROD}_{\mathbf q_1,B}(Z,\mathbf Z)\ \equiv_{h_0}\
       \mathrm{umul}_{b(K),K}\bigl((F_i)_{i<K},Z\bigr) \]
    is derivable from $\mathcal H$ with depth $e+120$ and size $c\,((k+1)(M+1))^c$. -/)]
theorem prodPkg_succ_list_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (Z : BitSeq V) (Zs : List (BitSeq V)) (m B k M e : ℕ), Zs.length = m → m + 1 + B ≤ k →
    (∀ Y ∈ Z :: Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e) →
    (∀ N, DerivesEach hyps 1 2 (prodFacHyps (Z :: Zs) B N)) →
    DerivesEach hyps (e + 120) (c * ((k + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs (prodMagW (CRT.crtPrimes ((m + 1) * B + 1)) B (Z :: Zs))
        (umulB (sumBlock (m * B + 1)) (m * B + 1)
          (BitSeq.take (m * B + 1) (prodMagW (CRT.crtPrimes (m * B + 1)) B Zs)) Z)
        ((m + 1) * B + 1)) := by
  obtain ⟨c₁, h₁⟩ := prodMagSuccLaw_derivable.{u}
  obtain ⟨c₂, h₂⟩ := prodMagBasisLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := umulCongrLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps Z Zs m B k M e hlen hk hbd
    hfac => DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- Notation: $K=mB+1$, $b=b(K)$, $h_0=(m+1)B+1=K+B$; $\mathbf q$, $\mathbf q_1$ the
    standard bases for $K$ and $h_0$ bits; $F$, $G$ the products of the old factors over
    $\mathbf q$ and $\mathbf q_1$. All operands of the congruence law have size
    $\le\mathrm{prodPkgBitSize}(k,M)+M+1$ and depth $\le e+33$. -/
    subst hlen
    have hℓ : Zs.length ≤ k := by omega
    obtain ⟨hN, hN₁, -, -⟩ := prodPkg_succ_horizon_le hk
    have hh₀ : (Zs.length + 1) * B + 1 = Zs.length * B + 1 + B := by ring
    have hb1 := one_le_sumBlock (Zs.length * B + 1)
    have hb2 := le_two_pow_sumBlock (Zs.length * B + 1)
    have hb3 := two_pow_sumBlock_le (Zs.length * B + 1)
    have hbl := mulPkg_sumBlock_le (Zs.length * B + 1)
    have hqs := CRT.isBasis_crtPrimes (Zs.length * B + 1)
    have hqs₁ := CRT.isBasis_crtPrimes ((Zs.length + 1) * B + 1)
    have hR := prodPkg_reconParam_le hN
    have hR₁ := prodPkg_reconParam_le hN₁
    have hn := prodPkg_reconBits_le hN
    have hn₁ := prodPkg_reconBits_le hN₁
    have hlt := lt_reconBits_crtPrimes (Zs.length * B + 1)
    have hlt₁ := lt_reconBits_crtPrimes ((Zs.length + 1) * B + 1)
    have hQ : 2 ^ (Zs.length * B + 1) ≤ (CRT.crtPrimes (Zs.length * B + 1)).prod :=
      (CRT.two_pow_lt_crtMod _).le
    have hQ₁ : 2 ^ ((Zs.length + 1) * B + 1) ≤
        (CRT.crtPrimes ((Zs.length + 1) * B + 1)).prod := (CRT.two_pow_lt_crtMod _).le
    have hQ₁' : 2 ^ (Zs.length * B + 1) ≤ (CRT.crtPrimes ((Zs.length + 1) * B + 1)).prod :=
      (Nat.pow_le_pow_right two_pos (by omega)).trans hQ₁
    have hbdZs : ∀ Y ∈ Zs, ∀ i, (Y i).size ≤ M ∧ (Y i).depth ≤ e := fun Y hY =>
      hbd Y (List.mem_cons_of_mem _ hY)
    have hbdZ : ∀ i, (Z i).size ≤ M ∧ (Z i).depth ≤ e := hbd Z List.mem_cons_self
    have fac : DerivesEach hyps (e + 120) 2 (prodFacHyps (Z :: Zs) B (prodPkgParam k + k)) :=
      (hfac _).mono_depth
    have facZs := (prodPkg_fac_cons fac).2
    have bF := prodPkg_bounded_prodMagW (W := B) hN hℓ (by omega) hbdZs (Zs.length * B + 1)
    have bG := prodPkg_bounded_prodMagW (W := B) hN₁ hℓ (by omega) hbdZs (Zs.length * B + 1)
    /-- From here on the two bases are arbitrary lists with these properties. -/
    generalize CRT.crtPrimes (Zs.length * B + 1) = qs at *
    generalize CRT.crtPrimes ((Zs.length + 1) * B + 1) = qs₁ at *
    have bT : BitSeq.Bounded (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs))
        (Zs.length * B + 1) (prodPkgBitSize k M + M + 1) (e + 33) :=
      (umulOne_bounded_take bF le_rfl _).mono_bdd
    have bZ : ∀ n, BitSeq.Bounded Z n (prodPkgBitSize k M + M + 1) (e + 33) := fun n i _ =>
      bdd_mono (hbdZ i)
    /-- Step 1: the recurrence in the basis $\mathbf q_1$. -/
    have s1 : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs₁ B (Z :: Zs))
          (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1) (prodMagW qs₁ B Zs) Z)
          (reconBits qs₁)) :=
      ((h₁ qs₁ B (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1) B Z Zs (prodPkgParam k + k)
        M e hqs₁ hQ₁ hb1 hb2 le_rfl le_rfl (by omega) hbd).of_le le_rfl
          (polyBound_mono (n' := prodPkgParam k + 3 * (k * k + 1) + 2 * k + 2) (by omega)
            le_rfl)).apply
          (D := e + 120) (r := k * (prodPkgParam k + k)) (by omega)
          (prodPkg_length_prodMagSuccLaw_hyps _ _ _ _ _ _ _ _ (by omega)) fac
    /-- Step 2: the two bases, for the old factors; on $K$ bits the product over $\mathbf q$
    is its truncation. -/
    have s2 : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs₁ B Zs) (prodMagW qs B Zs)
          (max (reconBits qs₁) (reconBits qs))) :=
      ((h₂ qs₁ qs B B Zs (prodPkgParam k + k) M e hqs₁ hqs hQ₁' hQ le_rfl (by omega)
        hbdZs).of_le le_rfl
          (polyBound_mono (n' := 2 * prodPkgParam k + 2 * k) (by omega) le_rfl)).apply
          (D := e + 120) (r := k * (prodPkgParam k + k)) (by omega)
          (prodPkg_length_prodMagBasisLaw_hyps _ _ _ _ _ _ hℓ) facZs
    have r2 : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs₁ B Zs)
          (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) (Zs.length * B + 1)) :=
      (s2.eqSeqs_mono (by omega)).eqSeqs_congr (fun _ _ => rfl)
        (fun i hi => (prodPkg_take_of_lt _ hi).symm)
    /-- Step 3: congruence of the unsigned product in its first operand. -/
    have rZ := (DerivesEach.eqSeqs_refl (hyps := hyps)
      (bZ ((Zs.length + 1) * B + 1))).mono_depth (d' := e + 120)
    have s3 : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs
          (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1) (prodMagW qs₁ B Zs) Z)
          (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1)
            (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) Z)
          ((Zs.length + 1) * B + 1)) :=
      ((h₃ (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1) (prodMagW qs₁ B Zs)
        (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) Z Z ((Zs.length + 1) * B + 1)
        (prodPkgBitSize k M + M + 1) (e + 33) hb1 hb2 bG.mono_bdd bT (bZ _) (bZ _)).of_le le_rfl
          (polyBound_mono (n' := 4 * (k * k + 1) + 2) (by omega) le_rfl)).apply
          (D := e + 120) (r := 4 * (k * k + 1)) (by omega)
          ((mulAssoc_length_umulCongrLaw_hyps _ _ _ _ _ _ _).trans (by omega)) (r2.append rZ)
    have fin : DerivesEach hyps (e + 120) _
        (BitSeq.eqSeqs (prodMagW qs₁ B (Z :: Zs))
          (umulB (sumBlock (Zs.length * B + 1)) (Zs.length * B + 1)
            (BitSeq.take (Zs.length * B + 1) (prodMagW qs B Zs)) Z)
          ((Zs.length + 1) * B + 1)) :=
      (s1.eqSeqs_mono (by omega)).eqSeqs_trans s3
    exact fin
  case hf => poly_bdd

-- PROOF. `Zs := magList fun t => xs t.castSucc` (`m` factors), `Z := magSeq (xs (Fin.last
-- m))`, so that `magList xs = Z :: Zs` (`magList_succ`); `K := m B + 1`, `W' := max K B`,
-- `u := prodI fun t => xs t.castSucc`, `r := mulI (pad u) (pad x_m)`, `b := sumBlock K`,
-- `h₀ := (m + 1) B + 1 = K + B`, horizon `H := max h₀ (2 W') ≤ 2 (k² + 1)`
-- (`prodPkg_succ_horizon_le`). `magSeq u = take K F` and `magSeq (prodI xs) = take h₀ F₁`
-- (`magSeq_prodI`), in the notation of `prodPkg_succ_list_derivesEach`.
-- The horizon `H` can be larger than the horizon of the basis `qs₁` (for `(m - 1) B > 3`),
-- so the chain is made on the `h₀` bits that can be nonzero, and above `h₀` both sides are
-- shown to be false:
--  A. `F₁ ≡ umulB b K (magSeq u) Z` on `h₀` bits: `prodPkg_succ_list_derivesEach` at the
--     list of the magnitude sequences (`prodPkg_magList_bdd`, `prodPkg_magList_fac`).
--  R1. `magSeq r ≡ umul W' (magSeq u) Z` on `H` bits (`mulSigned_magSeq_derivesEach` at the
--     padded interfaces, `magSeq_pad`).
--  T4. `umul W' (magSeq u) Z ≡ umulB b K (magSeq u) Z` on `H` bits
--     (`umulWidthLaw_derivable b (sumBlock W') K W'`: the bits `[K, W')` of `magSeq u` are
--     the formula `⊥`).
--  T5. `umulB b K (magSeq u) Z` has no bits from `K + B = h₀` on, at the horizon `H`
--     (`umulHighLaw_derivable b K _ Z B H`: `Z` is the formula `⊥` from `B` on), hence
--     neither has `magSeq r` (R1, T4).
--  `DerivesEach.eqSeqs_trans` of A and of R1, T4 reversed on `h₀` bits, and
--  `DerivesEach.eqSeqs_split` with `DerivesEach.iffSeqs_of_false` for the range `[h₀, H)`
--  (the left side is the formula `⊥` there). The case `m = 0` is the same chain.
-- Depth: A at factors of depth `e + 1`: `e + 121`; `umulWidthLaw` at operands of depth
-- `e + 35`: `e + 78`; `umulHighLaw`: `e + 75`; `mulSigned_magSeq_derivesEach` at interfaces
-- of depth `e + 34`: `e + 75`.
@[blueprint "aux:arithimpl-prodm-prodsucc-mag"
  (statement := /-- \emph{The magnitudes of the recurrence.} There is $c$ such that for
    $B$-interfaces $x_0,\dots,x_m$ of size $\le M$ and depth $\le e$, $B\ge1$, every
    $k\ge m+1+B$ and every $\mathcal H$: each sequent of
    $|\mathsf{Prod}_{m+1}(x_0,\dots,x_m)|\equiv_H|\mathsf{Mul}(\mathrm{pad}\,
    \mathsf{Prod}_m(x_0,\dots,x_{m-1}),\mathrm{pad}\,x_m)|$, with
    $H=\max((m+1)B+1,2\max(mB+1,B))$, is derivable from $\mathcal H$ with depth $e+124$ and
    size $c\,((k+1)(M+1))^c$. -/)]
theorem prodSucc_mag_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} (hyps : Set (Sequent V))
    (xs : Fin (m + 1) → Interface V B) (k M e : ℕ), 1 ≤ B → m + 1 + B ≤ k →
    (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
    DerivesEach hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs (magSeq (prodI xs))
        (magSeq (mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
          ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))))
        (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))) := by
  obtain ⟨c₁, h₁⟩ := prodPkg_succ_list_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := umulWidthLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := umulHighLaw_derivable.{u}
  obtain ⟨c₄, h₄⟩ := mulSigned_magSeq_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} hyps xs k M e hB hk hx hxd =>
    DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- Notation: $x=x_m$, $u=\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ (width $K=mB+1$, size
    $\le\mathrm{prodPkgISize}(k,M)$, depth $\le e+34$), $r=\mathsf{Mul}(\mathrm{pad}\,u,
    \mathrm{pad}\,x)$ at the width $W'=\max(K,B)$; $b=b(K)$, $b'=b(W')$, $h_0=(m+1)B+1=K+B$,
    and the horizon $H=\max(h_0,2W')$. The bits of $|u|$ and $|x|$ have size
    $\le S_1=\mathrm{prodPkgISize}(k,M)+M+1$ and depth $\le e+35$. -/
    obtain ⟨hN, hN₁, hW', hH⟩ := prodPkg_succ_horizon_le hk
    have hh₀ : (m + 1) * B + 1 = m * B + 1 + B := by ring
    have hb1 := one_le_sumBlock (m * B + 1)
    have hb2 := le_two_pow_sumBlock (m * B + 1)
    have hb3 := two_pow_sumBlock_le (m * B + 1)
    have hbl := mulPkg_sumBlock_le (m * B + 1)
    have hb1' := one_le_sumBlock (max (m * B + 1) B)
    have hb2' := le_two_pow_sumBlock (max (m * B + 1) B)
    have hb3' := two_pow_sumBlock_le (max (m * B + 1) B)
    have hbl' := mulPkg_sumBlock_le (max (m * B + 1) B)
    have hu := prodPkg_size_depth_prodI (xs := fun t : Fin m => xs t.castSucc) (k := k)
      (by omega) (by omega) (fun _ => hx _) (fun _ => hxd _)
    have hl := prodPkg_size_depth_prodI (xs := xs) (k := k) (by omega) (by omega) hx hxd
    have hup := mulPkg_size_depth_pad (prodI fun t : Fin m => xs t.castSucc)
      (le_max_left (m * B + 1) B) hu.1 hu.2 (by omega)
    have hxp := mulPkg_size_depth_pad (xs (Fin.last m)) (le_max_right (m * B + 1) B)
      (hx _) ((hxd _).trans (by omega : e ≤ e + 34)) (by omega)
    have hr := mulPkg_size_depth_mulI (k := k * k + 1) hW'
      (hup.1.trans (by omega : _ ≤ prodPkgISize k M + M + (k * k + 1)))
      (hxp.1.trans (by omega : _ ≤ prodPkgISize k M + M + (k * k + 1))) hup.2 hxp.2
    have bX : ∀ n, BitSeq.Bounded (magSeq (prodI fun t : Fin m => xs t.castSucc)) n
        (prodPkgISize k M + M + 1) (e + 35) := fun n => (magSeq_bounded hu.1 hu.2 n).mono_bdd
    have bZ : ∀ n, BitSeq.Bounded (magSeq (xs (Fin.last m))) n
        (prodPkgISize k M + M + 1) (e + 35) := fun n =>
      (magSeq_bounded (hx _) (hxd _) n).mono_bdd
    /-- Left side: the chain of the recurrence for the list of the magnitude sequences
    ($|x_m|$ in front), on $h_0$ bits; $|u|$ is the truncation of the product over
    $\mathbf q$. -/
    have A0 := (h₁ hyps (magSeq (xs (Fin.last m))) (magList fun t : Fin m => xs t.castSucc) m
      B k (M + 1) (e + 1) (length_magList fun t : Fin m => xs t.castSucc).1 hk
      ((magList_succ xs).1 ▸ prodPkg_magList_bdd hx hxd)
      (fun N => (magList_succ xs).1 ▸ prodPkg_magList_fac xs N)).mono_depth (d' := e + 124)
    have A : DerivesEach hyps (e + 124) _
        (BitSeq.eqSeqs (prodMagW (CRT.crtPrimes ((m + 1) * B + 1)) B (magList xs))
          (umulB (sumBlock (m * B + 1)) (m * B + 1)
            (magSeq (prodI fun t : Fin m => xs t.castSucc)) (magSeq (xs (Fin.last m))))
          ((m + 1) * B + 1)) := (by
      rw [magSeq_prodI, (magList_succ xs).1]
      exact A0)
    /-- Right side, step 1: the magnitude sequence of $r$ is the unsigned product with $W'$
    partial products, at the horizon $H$ (padding does not change the magnitude
    sequences). -/
    have R1 := ((h₄ hyps
      ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
      ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))
      (max ((m + 1) * B + 1) (2 * max (m * B + 1) B)) (prodPkgISize k M + M + (k * k + 1))
      (e + 34) (hup.1.trans (by omega)) (hxp.1.trans (by omega)) hup.2 hxp.2).mono_bounds
        (by omega : e + 34 + 41 ≤ e + 124)
        (polyBound_mono (n' := 3 * (k * k + 1)) (by omega) le_rfl)).left
    rw [magSeq_pad, magSeq_pad] at R1
    /-- Step 2: the partial products of the bits $K\le j<W'$ of $|u|$ (the formula $\bot$)
    can be dropped. -/
    have T4 : DerivesEach hyps (e + 124) _
        (BitSeq.eqSeqs
          (umul (max (m * B + 1) B) (magSeq (prodI fun t : Fin m => xs t.castSucc))
            (magSeq (xs (Fin.last m))))
          (umulB (sumBlock (m * B + 1)) (m * B + 1)
            (magSeq (prodI fun t : Fin m => xs t.castSucc)) (magSeq (xs (Fin.last m))))
          (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))) :=
      ((h₂ (sumBlock (m * B + 1)) (sumBlock (max (m * B + 1) B)) (m * B + 1)
        (max (m * B + 1) B) (magSeq (prodI fun t : Fin m => xs t.castSucc))
        (magSeq (xs (Fin.last m))) (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))
        (prodPkgISize k M + M + 1) (e + 35) hb1 hb1' (le_max_left _ _) hb2 hb2' (bX _)
        (bZ _)).of_le le_rfl
          (polyBound_mono (n' := 7 * (k * k + 1) + 4) (by omega) le_rfl)).apply
          (D := e + 124) (r := k * k + 1) (by omega)
          ((mulAssoc_length_umulWidthLaw_hyps _ _ _ _ _ _ _).trans hW')
          ((mulPkg_magSeq_high_derivesEach (prodI fun t : Fin m => xs t.castSucc) le_rfl
            (max (m * B + 1) B)).mono_depth (d' := e + 124))
    /-- Step 3: the product with $K$ partial products has no bits from $K+B=h_0$ on. -/
    have T5 : DerivesEach hyps (e + 124) _
        (BitSeq.zeroSeqs
          (umulB (sumBlock (m * B + 1)) (m * B + 1)
            (magSeq (prodI fun t : Fin m => xs t.castSucc)) (magSeq (xs (Fin.last m))))
          (m * B + 1 + B) (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))) :=
      ((h₃ (sumBlock (m * B + 1)) (m * B + 1) (magSeq (prodI fun t : Fin m => xs t.castSucc))
        (magSeq (xs (Fin.last m))) B (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))
        (prodPkgISize k M + M + 1) (e + 35) hb1 hb2 (bX _) (bZ _)).of_le le_rfl
          (polyBound_mono (n' := 5 * (k * k + 1) + 2) (by omega) le_rfl)).apply
          (D := e + 124) (r := 2 * (k * k + 1)) (by omega)
          ((mulAssoc_length_umulHighLaw_hyps _ _ _ _ _ _).trans hH)
          ((mulPkg_magSeq_high_derivesEach (xs (Fin.last m)) le_rfl
            (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))).mono_depth (d' := e + 124))
    /-- So $|r|$ is the product with $K$ partial products at the horizon $H$, and has no bits
    from $h_0$ on. -/
    have R := R1.eqSeqs_trans T4
    have Zr := R.zeroSeqs_of_eqSeqs_zeroSeqs T5
    have chain := A.eqSeqs_trans (R.eqSeqs_mono (le_max_left _ _)).eqSeqs_symm
    /-- Below $h_0$ the chain; from $h_0$ on the left side is the formula $\bot$ and the right
    side is false. -/
    have fin : DerivesEach hyps (e + 124) _
        (BitSeq.eqSeqs (magSeq (prodI xs))
          (magSeq (mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
            ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))))
          (max ((m + 1) * B + 1) (2 * max (m * B + 1) B))) :=
      DerivesEach.eqSeqs_split (W := (m + 1) * B + 1)
        (fun i hi hiW => (chain.eqSeqs_bit hiW).iffSeqs_congr
          (by rw [magSeq_prodI, prodPkg_take_of_lt _ hiW]) rfl)
        (fun i hi hWi => DerivesEach.iffSeqs_of_false
          (M := prodPkgISize k M + mulPkgISize (k * k + 1) (prodPkgISize k M + M + (k * k + 1)) + 1)
          ((Derives.bot_nil.mono_depth (d' := e + 124)).zero_congr
            (magSeq_of_le (prodI xs) hWi).symm)
          (Zr.zeroSeqs_bit (by omega) hi)
          (bdd_mono (magSeq_bounded hl.1 hl.2 _ i hi))
          (bdd_mono (magSeq_bounded hr.1 hr.2 _ i hi)))
    exact fin
  case hf => poly_bdd

-- PROOF. `l := prodI xs`, `u := prodI fun t => xs t.castSucc`, `x := xs (Fin.last m)`,
-- `r := mulI (pad u) (pad x)`; `s := x.sign`, `p := tallyBit (signList fun t => xs
-- t.castSucc) 0`, `p' := tallyBit (signList xs) 0 = tallyBit (s :: …) 0` (`magList_succ`),
-- `nz := Formula.or u.mags`, `o' := Formula.or l.mags`, `o := Formula.or r.mags`. Then
-- `l.sign = and [p', o']` and `r.sign = and [bxor (and [p, nz]) s, o]` (`rfl`: padding does
-- not change the sign bit, `sign_mulI`).
--  1. The magnitude sequents of `l ≐ r`: `prodSucc_mag_derivesEach`.
--  2. `o' ⟺ o` (`mulPkg_or_mags_iff` with 1; the horizon is `≤ 2 (k² + 1)`).
--  3. `p' ⟺ bxor s p` (`parityConsLaw_derivable s (signList …)`).
--  4. `o ⟹ nz` (`mulNzLeftLaw_derivable (pad u) (pad x)`, and
--     `Formula.or (pad u).mags ⟹ nz` because the additional bits of the padding are the
--     formula `⊥`: `mulPkg_or_mags_derives` with `magSeq_pad`); one cut.
--  5. The schema `prodSignLaw p' p nz s o' o` (`prodSignLaw_valid`, `prodSignLaw_subst`,
--     `Law.step_of_abstract`, six atoms: `prodPkg_succ_sign_atoms`): the two sign sequents.
--  `DerivesEach.interface_eqSeqs` joins them with 1. The canonicity of the inputs is not
--  used.
-- Depth: 1 (`e + 121`); `mulNzLeftLaw` at interfaces of depth `e + 34`: `e + 82`; the schema
-- (`k = 8`) at atoms of depth `≤ e + 50`: `e + 58`.
@[blueprint "aux:arithimpl-prodm-prodi-succ"
  (statement := /-- There is $c$ such that for $B$-interfaces $x_0,\dots,x_m$ of size
    $\le M$ and depth $\le e$, $B\ge1$, every $k\ge m+1+B$ and every $\mathcal H$: each sequent
    of $\mathsf{Prod}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Mul}(\mathrm{pad}\,
    \mathsf{Prod}_m(x_0,\dots,x_{m-1}),\mathrm{pad}\,x_m)$ is derivable from $\mathcal H$ with
    depth $e+124$ and size $c\,((k+1)(M+1))^c$. -/)]
theorem prodI_succ_derivesEach : ∃ c : ℕ, ∀ {V : Type u} {m B : ℕ} (hyps : Set (Sequent V))
    (xs : Fin (m + 1) → Interface V B) (k M e : ℕ), 1 ≤ B → m + 1 + B ≤ k →
    (∀ t, (xs t).size ≤ M) → (∀ t, (xs t).depth ≤ e) →
    DerivesEach hyps (e + 124) (c * ((k + 1) * (M + 1)) ^ c)
      (prodI xs ≐ mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
        ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))) := by
  obtain ⟨c₁, h₁⟩ := prodSucc_mag_derivesEach.{u}
  obtain ⟨c₂, h₂⟩ := parityConsLaw_derivable.{u}
  obtain ⟨c₃, h₃⟩ := mulNzLeftLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V m B} hyps xs k M e hB hk hx hxd =>
    DerivesEach.mono_bounds ?core le_rfl (hc k M)⟩
  case core =>
    /-- Notation: $l=\mathsf{Prod}_{m+1}(\vec x)$, $x=x_m$, $u=\mathsf{Prod}_m(x_0,\dots,
    x_{m-1})$, $r=\mathsf{Mul}(\mathrm{pad}\,u,\mathrm{pad}\,x)$; $s=x^\pm$, $p'$, $p$ the
    parities of the sign bits of $m+1$ and of $m$ factors, $nz$, $o'$, $o$ the disjunctions of
    the magnitude bits of $u$, $l$, $r$. With $T=\mathrm{prodPkgISize}(k,M)+M+k^2+1$, all
    four interfaces (and the padded ones) have size
    $\le S=T+\mathrm{mulPkgISize}(k^2+1,T)$ and depth $\le e+49$. -/
    obtain ⟨hN, hN₁, hW', hH⟩ := prodPkg_succ_horizon_le hk
    have hu := prodPkg_size_depth_prodI (xs := fun t : Fin m => xs t.castSucc) (k := k)
      (by omega) (by omega) (fun _ => hx _) (fun _ => hxd _)
    have hl := prodPkg_size_depth_prodI (xs := xs) (k := k) (by omega) (by omega) hx hxd
    have hup := mulPkg_size_depth_pad (prodI fun t : Fin m => xs t.castSucc)
      (le_max_left (m * B + 1) B) hu.1 hu.2 (by omega)
    have hxp := mulPkg_size_depth_pad (xs (Fin.last m)) (le_max_right (m * B + 1) B)
      (hx _) ((hxd _).trans (by omega : e ≤ e + 34)) (by omega)
    have hr := mulPkg_size_depth_mulI (k := k * k + 1) hW'
      (hup.1.trans (by omega : _ ≤ prodPkgISize k M + M + (k * k + 1)))
      (hxp.1.trans (by omega : _ ≤ prodPkgISize k M + M + (k * k + 1))) hup.2 hxp.2
    obtain ⟨S, hS⟩ : ∃ S, S = prodPkgISize k M + M + (k * k + 1) +
        mulPkgISize (k * k + 1) (prodPkgISize k M + M + (k * k + 1)) := ⟨_, rfl⟩
    have hlenS := (length_magList fun t : Fin m => xs t.castSucc).2
    /-- Step 1: the magnitude sequents. -/
    have hmag := h₁ hyps xs k M e hB hk hx hxd
    /-- Step 2: $o'\Leftrightarrow o$. -/
    have hor := (mulPkg_or_mags_iff (M := S) (e := e + 49) (by omega) (by omega) (by omega)
      hr.2 (n := max ((m + 1) * B + 1) (2 * max (m * B + 1) B)) (le_max_left _ _)
      (le_max_right _ _) (D := e + 124) (by omega) hmag).mono_bounds le_rfl
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH) _)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hH) _))
    /-- Step 3: $p'\Leftrightarrow s\oplus p$ (the parity of one more sign bit; the list of
    the sign bits of $x_0,\dots,x_m$ is $s$ followed by the list of $x_0,\dots,x_{m-1}$). -/
    have hs := size_depth_sign_le (hx (Fin.last m)) (hxd (Fin.last m))
    have par0 := ((h₂ (xs (Fin.last m)).sign (signList fun t : Fin m => xs t.castSucc) M e
      hs.1 hs.2 (prodPkg_signList_bdd (fun _ => hx _) (fun _ => hxd _))).of_le le_rfl
        (polyBound_mono (n' := k) (by omega) le_rfl)).apply_nil (hyps := hyps) rfl
    have par : DerivesEach hyps (e + 124) _
        (Formula.iffSeqs (tallyBit (signList xs) 0)
          (bxor (xs (Fin.last m)).sign
            (tallyBit (signList fun t : Fin m => xs t.castSucc) 0))) :=
      (par0.mono_depth (d' := e + 124)).iffSeqs_congr (by rw [(magList_succ xs).2]) rfl
    /-- Step 4: $o\Rightarrow nz$: a nonzero product has a nonzero first factor, and the
    padding adds only bits $\bot$. -/
    have nz0 := (((h₃ ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
      ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B)) S (e + 34)
      (hup.1.trans (by omega)) (hxp.1.trans (by omega)) hup.2 hxp.2).of_le le_rfl
        (polyBound_mono (n' := k * k + 1) hW' le_rfl)).apply_nil (hyps := hyps) rfl).head.mono_depth
        (d' := e + 124)
    have nz1 := (mulPkg_or_mags_derives (hyps := hyps)
      (w := (prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
      (w' := prodI fun t : Fin m => xs t.castSucc) (n := max (m * B + 1) B) (M := S)
      (e := e + 34) (hup.1.trans (by omega)) (by omega) hup.2 hu.2 le_rfl (D := e + 124)
      (by omega)
      (((DerivesEach.eqSeqs_refl (hyps := hyps)
        (magSeq_bounded hu.1 hu.2 (max (m * B + 1) B))).mono_depth (d' := e + 124)).eqSeqs_congr
        (fun i _ => by rw [magSeq_pad]) (fun _ _ => rfl))).mono_bounds le_rfl
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hW') _)
    have hnz := nz0.cut_append_le
      (Γ₁ := [Formula.or (mulI
        ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
        ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))).mags]) (Δ₁ := []) (Γ₂ := [])
      (Δ₂ := [Formula.or (prodI fun t : Fin m => xs t.castSucc).mags]) nz1
    /-- Step 5: the schema of the sign bit, over six atoms. -/
    have atoms := prodPkg_succ_sign_atoms (p' := tallyBit (signList xs) 0)
      (p := tallyBit (signList fun t : Fin m => xs t.castSucc) 0) (x := xs (Fin.last m))
      (u := prodI fun t : Fin m => xs t.castSucc) (l := prodI xs)
      (r := mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
        ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))) (M := S) (e := e + 49)
      (bdd_mono (prodPkg_parity_bdd (e := e + 33) hl.1 hl.2))
      (bdd_mono (prodPkg_parity_bdd (e := e + 33) hu.1 hu.2))
      ((hx _).trans (by omega)) ((hxd _).trans (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) hr.2
    have hsign : DerivesEach hyps (e + 124) _
        (Formula.iffSeqs (prodI xs).sign
          (mulI ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
            ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))).sign) :=
      Law.step_of_abstract _ prodSignLaw_valid (k := 8) (by decide) _
        (prodSignLaw_subst (tallyBit (signList xs) 0)
          (tallyBit (signList fun t : Fin m => xs t.castSucc) 0)
          (Formula.or (prodI fun t : Fin m => xs t.castSucc).mags) (xs (Fin.last m)).sign
          (Formula.or (prodI xs).mags)
          (Formula.or (mulI
            ((prodI fun t : Fin m => xs t.castSucc).pad (le_max_left (m * B + 1) B))
            ((xs (Fin.last m)).pad (le_max_right (m * B + 1) B))).mags))
        atoms (by omega) ((par.append hor).append (DerivesEach.single hnz))
    have fin := hsign.interface_eqSeqs hmag
    subst hS
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-prodm-prodsucc-concl"
  (statement := /-- The conclusions of the recurrence law for the multiplication template and
    the iterated-multiplication template are the sequents of
    $\mathsf{Prod}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Mul}(\mathrm{pad}\,
    \mathsf{Prod}_m(x_0,\dots,x_{m-1}),\mathrm{pad}\,x_m)$ for the formal inputs. -/)]
theorem prodSuccLaw_concl (m B : ℕ) :
    ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodSuccLaw
        m B).concl =
      (prodI (fun t : Fin (m + 1) => (input t : Interface (ArithVar (m + 1) B) B)) ≐
        mulI ((prodI fun t : Fin m => (input t.castSucc : Interface (ArithVar (m + 1) B) B)).pad
            (le_max_left (m * B + 1) B))
          ((input (Fin.last m) : Interface (ArithVar (m + 1) B) B).pad
            (le_max_right (m * B + 1) B))) := by
  rw [← prodOf_eq_prodI addTemplate mulTemplate sumTemplate,
    ← prodOf_eq_prodI addTemplate mulTemplate sumTemplate, ← mulOf_eq_mulI addTemplate sumTemplate]
  rfl

@[blueprint "lem:arith-prod-succ-derivable"
  (statement := /-- \emph{I4 for iterated multiplication (the recurrence).} There is $c$ such
    that for all $m$ and $B\ge1$ the law $\vdash\mathsf{Prod}_{m+1}(x_0,\dots,x_m)\doteq
    \mathsf{Mul}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}),x_m)$ for the multiplication template and
    the iterated-multiplication template is derivable with depth $d_0$ and size
    $c\,(m+1+B)^c$. -/)]
theorem prodSuccLaw_derivable : ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B →
    ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodSuccLaw
      m B).Derivable prodD₀ (c * (m + 1 + B) ^ c) := by
  obtain ⟨c₁, h₁⟩ := prodI_succ_derivesEach.{0}
  refine PolyBdd.elim_one (g := ?g) ?hg fun c hc => ⟨c, fun m B hB => ?main⟩
  case main =>
    /-- All sizes are expressed in $k=m+1+B\ge1$. The formal inputs have size $B+1\le k+1$
    and depth $0$: depth $124\le d_0$. -/
    obtain ⟨k, hk⟩ : ∃ k, k = m + 1 + B := ⟨_, rfl⟩
    rw [← hk]
    refine Law.Derivable.of_le ?core le_rfl (hc k (by omega))
    have key := h₁
      {H | H ∈ ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ :
        ArithTemplates).prodSuccLaw m B).hyps}
      (fun t : Fin (m + 1) => (input t : Interface (ArithVar (m + 1) B) B)) k (k + 1) 0 hB
      (by omega) (fun t => (depth_size_input t).2.le.trans (by omega))
      (fun t => (depth_size_input t).1.le)
    have fin := Law.Derivable.of_concl_eq (key.mono_depth (d' := prodD₀) (by decide))
      (prodSuccLaw_concl m B)
    exact fin
  case hg => poly_bdd

/-! ### The assembly -/

@[blueprint "lem:arith-prod-laws-derivable"
  (statement := /-- \emph{One constant for the iterated-multiplication extension.} There is
    $c$ such that for all $m$ and $1\le B\le B'$: $|\mathsf{Prod}_{m,B}|\le c\,(m+B)^c$, and
    the three laws of the iterated-multiplication template are derivable with depth $d_0$ and
    size $c\,(m+B)^c$ ($c\,(m+B')^c$ for the padding law, $c\,(m+1+B)^c$ for the recurrence).
    (From the size bound of the template and the three statements above, by the monotonicity
    $c\,n^c\le c'\,n^{c'}$ for $c\le c'$.) -/)]
theorem prodLaws_derivable : ∃ c : ℕ,
    (∀ m B : ℕ, 1 ≤ B → (prodTemplate m B).size ≤ c * (m + B) ^ c) ∧
    (∀ m B : ℕ, 1 ≤ B →
      ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodCanLaw
        m B).Derivable prodD₀ (c * (m + B) ^ c)) ∧
    (∀ (m B B' : ℕ) (h : B ≤ B'), 1 ≤ B →
      ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodPaddingLaw
        m B B' h).Derivable prodD₀ (c * (m + B') ^ c)) ∧
    (∀ m B : ℕ, 1 ≤ B →
      ((⟨addTemplate, mulTemplate, sumTemplate, prodTemplate⟩ : ArithTemplates).prodSuccLaw
        m B).Derivable prodD₀ (c * (m + 1 + B) ^ c)) := by
  obtain ⟨c₀, h₀⟩ := size_prodTemplate_le
  obtain ⟨c₁, h₁⟩ := prodCanLaw_derivable
  obtain ⟨c₂, h₂⟩ := prodPaddingLaw_derivable
  obtain ⟨c₃, h₃⟩ := prodSuccLaw_derivable
  refine ⟨c₀ + c₁ + c₂ + c₃, ?_, ?_, ?_, ?_⟩
  · exact fun m B hB => (h₀ m B hB).trans
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun m B hB => (h₁ m B hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))
  · exact fun m B B' h hB => (h₂ m B B' h hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) ((hB.trans h).trans (Nat.le_add_left _ _)))
  · exact fun m B hB => (h₃ m B hB).of_le le_rfl
      (ArithParts.bound_mono (by omega) (hB.trans (Nat.le_add_left _ _)))

/-- The iterated-multiplication extension of the constructed multiplication package
`mulPackage`, for the template `prodTemplate`, with the depth constant `prodD₀`. Its fields I0
and I1 are proved (`depth_prodTemplate_le`, `size_prodTemplate_le`, `val_prodTemplate`,
`isCan_prodTemplate`); its three derivability fields are the package-level statements of this
file, which rest on the general forms of this file and on the statements of
`TC0SubExp.ArithImpl.ProdLawsMul`. -/
@[blueprint "def:arith-prod-extension"
  (statement := /-- The \emph{iterated-multiplication extension} of the constructed
    multiplication package: the template $\mathsf{Prod}_{m,B}$ (Chinese remaindering over the
    standard basis for $mB+1$ bits, sign by the parity of the sign bits), the depth constant
    $d_0$ of the extension and a size constant $c_0$ for the template and its three laws, I0
    ($\mathrm{dp}\le34$, size $\le c_0(m+B)^{c_0}$) and I1 proved, and the three laws of I2,
    I4 from the statements of the modules on the laws of the iterated product. -/)]
noncomputable def prodExtension : ProdExtension mulPackage where
  prod := prodTemplate
  d₀ := prodD₀
  c₀ := Classical.choose prodLaws_derivable
  depth_prod_le := fun m B _ => (depth_prodTemplate_le m B).trans (by decide)
  size_prod_le := (Classical.choose_spec prodLaws_derivable).1
  val_prod := fun m B _ σ => val_prodTemplate m B σ
  isCan_prod := fun m B _ σ => isCan_prodTemplate m B σ
  prodCanLaw_derivable := (Classical.choose_spec prodLaws_derivable).2.1
  prodPaddingLaw_derivable := (Classical.choose_spec prodLaws_derivable).2.2.1
  prodSuccLaw_derivable := (Classical.choose_spec prodLaws_derivable).2.2.2

/-- The arithmetic package of the four constructed templates: the multiplication package
`mulPackage` with the iterated-multiplication extension `prodExtension`. -/
@[blueprint "def:arith-package-constructed"
  (statement := /-- The \emph{constructed arithmetic package}: the templates
    $\mathsf{Add}_B$ (carry-lookahead, normal forms), $\mathsf{Sum}_{m,B}$ (tallies of block
    sums), $\mathsf{Mul}_B$ (iterated sum of the partial products) and $\mathsf{Prod}_{m,B}$
    (Chinese remaindering), with the constants $d_0=\max(120,d_0^{\mathrm{Prod}})$ and
    $c_0$ the maximum of the size constants of the multiplication package and of the
    extension, assembled from the multiplication package and the iterated-multiplication
    extension. -/)]
noncomputable def arithPackage : ArithPackage := ArithPackage.ofParts mulPackage prodExtension

@[blueprint "lem:arith-package-constructed-templates"
  (statement := /-- The templates of the constructed arithmetic package are the computable
    families $\mathsf{Add}_B$, $\mathsf{Mul}_B$, $\mathsf{Sum}_{m,B}$, $\mathsf{Prod}_{m,B}$ of
    the definition modules (by definition). -/)]
theorem arithPackage_templates :
    arithPackage.add = addTemplate ∧ arithPackage.mul = mulTemplate ∧
      arithPackage.sum = sumTemplate ∧ arithPackage.prod = prodTemplate :=
  ⟨rfl, rfl, rfl, rfl⟩

end ArithImpl

end TC0SubExp
