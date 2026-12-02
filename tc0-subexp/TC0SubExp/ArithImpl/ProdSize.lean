import TC0SubExp.ArithImpl.ProdSem

/-!
# The iterated-multiplication family: size (the size part of I0)

Theorem module on the definitions of `TC0SubExp.ArithImpl.ProdDefs`: the size of every stage of
the iterated product by Chinese remaindering, for arbitrary operands, and the size field of I0
for the template `prodTemplate`. Everything here is ordinary mathematics about the number of
symbols of formulas; no PTK derivation occurs. The depth and the semantics are in
`TC0SubExp.ArithImpl.ProdSem`.

## Bounds on the basis

* `two_pow_clog_le_two_mul` (`2^⌈log₂ x⌉ ≤ 2 x` for `x ≥ 1`),
  **`two_pow_reconBits_div_le`** (`⌊2^n / Q⌋ ≤ 16 (t + 1)` for the horizon `n = reconBits qs` of
  every list `qs` of `t` numbers with product `Q ≥ 1`: the number of the multiples of `Q` that
  the reduction compares is linear in `t`),
  **`reconBits_crtPrimes_le`** (`reconBits (crtPrimes N) ≤ 9 N + 582`: the horizon of the
  standard basis is linear in the number of bits).

## The size functions

Polynomials with natural coefficients, hence monotone in every argument (`…_mono`):

* `resIsSize q W M`: a residue indicator of `W` bits of size `≤ M` modulo `q`;
* `prodResSize q ℓ M`: a formula of the residue of the product of `ℓ` families of size `≤ M`;
* `reconSumSize t n M`: a bit below `n` of the reconstruction sum of `t` selected constants
  whose bits have size `≤ M`;
* `reconSeqSize R n M`: a bit of the reduction of `n` bits of size `≤ M`, with `R` multiples;
* `prodMagSize K t n R ℓ W M`: a bit of `prodMagW qs W Zs` for a list `qs` of at most `t`
  numbers `≤ K` with horizon `≤ n` and at most `R` multiples, and `ℓ` factors of `W` bits of
  size `≤ M`;
* `prodStdSize N ℓ W M`: the same for the standard basis for `N` bits;
* `prodISize m B M`: the interface `prodI xs` of `m` interfaces of width `B` with bits of size
  `≤ M`.

## The stages

* Tables: `size_selSeq_le`, `size_geInd_le` (`≤ k M + 1`).
* One prime: `length_logBlock`, `sizeList_logBlock_le`, `length_logList`,
  `sizeList_logList_le`, `size_zeroFlag_le`, **`size_prodRes_le`**.
* Reconstruction: **`size_reconSum_le`**, **`size_reconSeq_le`**.
* The unsigned product: **`size_prodMagW_le`** (any list of positive numbers),
  `size_prodMagW_crtPrimes_le` (the standard basis).
* The signed product: **`size_prodI_le`**, `size_prodTemplate_le_prodISize` (an explicit
  polynomial in `m` and `B`).

## The template (I0, size)

* `DegBdd f d a` (`f k ≤ a k^d` for `k ≥ 1`) with its closure rules (`DegBdd.const`, `var`,
  `add`, `mul`, `pow`, `mono`): for a polynomial expression with natural coefficients they give
  the degree and the value at `1`. `degBdd_prodISize`: `prodISize k k 1 ≤ prodISize 1 1 1 · k^36`
  for `k ≥ 1`; `prodISize_one`: the value of `prodISize 1 1 1` (a number of 44 digits).
* **`size_prodTemplate_le_pow`**: `(prodTemplate m B).size ≤ C (m + B)^36` for `B ≥ 1`, with
  `C = prodISize 1 1 1`, and the I0 field **`size_prodTemplate_le`**:
  `∃ c, ∀ m B, 1 ≤ B → (prodTemplate m B).size ≤ c (m + B)^c` (with `c = C`).

The degree `36` in `m + B` is the degree `18` in `N = m B + 1` of the design: three layers are
nested (the count modulo `q - 1` of the logarithm list, the carry-lookahead sum of the
reconstruction, the comparison with the multiples of `Q` and the subtraction), and the basis
has `O(N)` primes of size `O(N)`. The constant is far from the measured sizes (the bounds
`4 N + 290` for the primes and `9 N + 582` for the horizon are crude for small `N`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### Bounds on the basis -/

@[blueprint "aux:arithimpl-psize-two-pow-clog"
  (statement := /-- For $x\ge1$: $2^{\lceil\log_2x\rceil}\le2x$. -/)]
theorem two_pow_clog_le_two_mul {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.lt_or_ge 1 x with h | h
  · have h1 : 2 ^ (Nat.clog 2 x).pred < x := Nat.pow_pred_clog_lt_self one_lt_two h
    have hpos : 0 < Nat.clog 2 x := Nat.clog_pos one_lt_two h
    have e : Nat.clog 2 x = (Nat.clog 2 x).pred + 1 := by
      rw [Nat.pred_eq_sub_one]
      omega
    rw [e, pow_succ]
    omega
  · have e : x = 1 := by omega
    rw [e]
    simp

@[blueprint "aux:arithimpl-psize-multiples"
  (statement := /-- \emph{The number of multiples compared by the reduction.} For every list
    $\mathbf q$ of $t$ numbers with product $Q\ge1$ and horizon
    $n=n_{\mathbf q}=\lceil\log_2Q\rceil+\lceil\log_2(t+1)\rceil+2$:
    $\lfloor2^n/Q\rfloor\le16\,(t+1)$. (Indeed $2^n\le2Q\cdot2(t+1)\cdot4$.) -/)]
theorem two_pow_reconBits_div_le {qs : List ℕ} (hQ : 0 < qs.prod) :
    2 ^ reconBits qs / qs.prod ≤ 16 * (qs.length + 1) := by
  have h1 := two_pow_clog_le_two_mul hQ
  have h2 := two_pow_clog_le_two_mul (Nat.succ_pos qs.length)
  have e : 2 ^ reconBits qs =
      2 ^ Nat.clog 2 qs.prod * 2 ^ Nat.clog 2 (qs.length + 1) * 4 := by
    rw [reconBits, pow_add, pow_add]
    norm_num
  rw [e]
  apply Nat.div_le_of_le_mul
  calc 2 ^ Nat.clog 2 qs.prod * 2 ^ Nat.clog 2 (qs.length + 1) * 4
      ≤ 2 * qs.prod * (2 * (qs.length + 1)) * 4 :=
        Nat.mul_le_mul_right 4 (Nat.mul_le_mul h1 h2)
    _ = qs.prod * (16 * (qs.length + 1)) := by ring

@[blueprint "aux:arithimpl-psize-horizon"
  (statement := /-- \emph{The horizon of the standard basis is linear.} For the standard basis
    $\mathbf q$ for $N$ bits: $n_{\mathbf q}\le9N+582$. (Indeed
    $Q\le2^N(4N+290)\le2^{N+(4N+290)}$ and $\lceil\log_2(t+1)\rceil\le t\le4N+290$.) -/)]
theorem reconBits_crtPrimes_le (N : ℕ) : reconBits (CRT.crtPrimes N) ≤ 9 * N + 582 := by
  obtain ⟨-, -, -, h4, -, h6⟩ := CRT.crtPrimes_spec N
  have hK : 4 * N + 290 ≤ 2 ^ (4 * N + 290) := Nat.lt_two_pow_self.le
  have h1 : Nat.clog 2 (CRT.crtPrimes N).prod ≤ N + (4 * N + 290) :=
    Nat.clog_le_of_le_pow (h6.trans (by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ hK))
  have h2 := clog_succ_le (CRT.crtPrimes N).length
  unfold reconBits
  omega

/-! ### The size functions -/

/-- The size bound of a residue indicator modulo `q` of `W` bits of size at most `M`. -/
@[blueprint "aux:arithimpl-psize-resissize"
  (statement := /-- $\mathrm{resIsSize}(q,W,M):=(Wq+1)(2WqM+5)+1$: the bound for the size of
    the residue indicators $[X]^W_q=r$ of bits of size $\le M$. -/)]
def resIsSize (q W M : ℕ) : ℕ := (W * q + 1) * (2 * (W * q * M) + 5) + 1

/-- The size bound of the formulas of the residue of the product modulo `q` of `ℓ` indicator
families whose formulas have size at most `M`. -/
@[blueprint "aux:arithimpl-psize-prodressize"
  (statement := /-- $\mathrm{prodResSize}(q,\ell,M):=\ell M+(\ell q+1)(2\ell q(qM+1)+5)+4$: the
    bound for the size of the formulas $\pi_r$ of the residue of the product modulo $q$ of
    $\ell$ families of formulas of size $\le M$. -/)]
def prodResSize (q ℓ M : ℕ) : ℕ :=
  ℓ * M + (ℓ * q + 1) * (2 * (ℓ * (q * (q * M + 1))) + 5) + 4

/-- The size bound of the bits below `n` of the reconstruction sum of `t` selected constants
whose bits have size at most `M`. -/
@[blueprint "aux:arithimpl-psize-reconsumsize"
  (statement := /-- $\mathrm{reconSumSize}(t,n,M):=12\,(u\,(2uM+4)+2)\,n^2$ with $u=t(2t+1)$:
    the bound for the size of the bits $i<n$ of the unsigned iterated sum of $t$ bit sequences
    with bits of size $\le M$ (with the block length $b(t)$, for which $t(2^{b(t)}-1)\le
    u$). -/)]
def reconSumSize (t n M : ℕ) : ℕ :=
  12 * (t * (2 * t + 1) * (2 * (t * (2 * t + 1) * M) + 4) + 2) * n ^ 2

/-- The size bound of the bits of the reduction modulo a constant of `n` bits of size at most
`M`, when `R` multiples of the modulus are compared. -/
@[blueprint "aux:arithimpl-psize-reconseqsize"
  (statement := /-- $\mathrm{reconSeqSize}(R,n,M):=R\,(2n^2(2M+3)+12(M+1)n^2+7)+1$: the bound
    for the size of the bits of $[X]^n_Q$ for bits of size $\le M$, where
    $R\ge\lfloor2^n/Q\rfloor+1$ is the number of multiples of $Q$ that are compared. -/)]
def reconSeqSize (R n M : ℕ) : ℕ :=
  R * (2 * (n ^ 2 * (2 * M + 3)) + 12 * (M + 1) * n ^ 2 + 7) + 1

/-- The size bound of the bits of the unsigned iterated product over a list of at most `t`
numbers `≤ K` with horizon at most `n` and at most `R` multiples, for `ℓ` factors of `W` bits
of size at most `M`. -/
@[blueprint "aux:arithimpl-psize-prodmagsize"
  (statement := /-- For bounds $K$ (the members of the basis), $t$ (their number), $n$ (the
    horizon), $R$ (the number of multiples), $\ell$ (the number of factors), $W$ (their number
    of bits) and $M$ (the size of their bits):
    \[ \mathrm{prodMagSize}(K,t,n,R,\ell,W,M):=\mathrm{reconSeqSize}\bigl(R,n,
       \mathrm{reconSumSize}(t,n,K\cdot\mathrm{prodResSize}(K,\ell,\mathrm{resIsSize}(K,W,M))
       +1)\bigr), \]
    the composition of the bounds of the four stages (residues of the factors, residue of the
    product, selected constants and their sum, reduction). -/)]
def prodMagSize (K t n R ℓ W M : ℕ) : ℕ :=
  reconSeqSize R n (reconSumSize t n (K * prodResSize K ℓ (resIsSize K W M) + 1))

/-- The size bound of the bits of the unsigned iterated product over the standard basis for `N`
bits, for `ℓ` factors of `W` bits of size at most `M`. -/
@[blueprint "aux:arithimpl-psize-prodstdsize"
  (statement := /-- $\mathrm{prodStdSize}(N,\ell,W,M):=
    \mathrm{prodMagSize}(4N+290,\,4N+290,\,9N+582,\,64N+4657,\,\ell,W,M)$: the bound for the
    standard basis for $N$ bits (primes $\le4N+290$, at most $4N+290$ of them, horizon
    $\le9N+582$, at most $16(4N+291)+1$ multiples). -/)]
def prodStdSize (N ℓ W M : ℕ) : ℕ :=
  prodMagSize (4 * N + 290) (4 * N + 290) (9 * N + 582) (64 * N + 4657) ℓ W M

/-- The size bound of the signed iterated product of `m` interfaces of width `B` whose bits have
size at most `M`. -/
@[blueprint "aux:arithimpl-psize-prodisize"
  (statement := /-- $\mathrm{prodISize}(m,B,M):=m\,(2mM+4)+2\,(mB+1)\,
    \mathrm{prodStdSize}(mB+1,m,B,M)+3$: the bound for the size of
    $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ for $B$-interfaces with bits of size $\le M$ (the
    $mB+1$ magnitude bits, their disjunction and the parity of the $m$ sign bits). It is a
    polynomial in $m,B,M$ with natural coefficients; $\mathrm{prodISize}(k,k,1)$ has degree
    $36$ in $k$. -/)]
def prodISize (m B M : ℕ) : ℕ :=
  m * (2 * (m * M) + 4) + 2 * ((m * B + 1) * prodStdSize (m * B + 1) m B M) + 3

@[blueprint "aux:arithimpl-psize-resissize-mono"
  (statement := /-- $\mathrm{resIsSize}$ is monotone in its three arguments. -/)]
theorem resIsSize_mono {q q' W W' M M' : ℕ} (hq : q ≤ q') (hW : W ≤ W') (hM : M ≤ M') :
    resIsSize q W M ≤ resIsSize q' W' M' := by
  unfold resIsSize
  gcongr

@[blueprint "aux:arithimpl-psize-prodressize-mono"
  (statement := /-- $\mathrm{prodResSize}$ is monotone in its three arguments. -/)]
theorem prodResSize_mono {q q' ℓ ℓ' M M' : ℕ} (hq : q ≤ q') (hℓ : ℓ ≤ ℓ') (hM : M ≤ M') :
    prodResSize q ℓ M ≤ prodResSize q' ℓ' M' := by
  unfold prodResSize
  gcongr

@[blueprint "aux:arithimpl-psize-reconsumsize-mono"
  (statement := /-- $\mathrm{reconSumSize}$ is monotone in its three arguments. -/)]
theorem reconSumSize_mono {t t' n n' M M' : ℕ} (ht : t ≤ t') (hn : n ≤ n') (hM : M ≤ M') :
    reconSumSize t n M ≤ reconSumSize t' n' M' := by
  unfold reconSumSize
  gcongr

@[blueprint "aux:arithimpl-psize-reconsumsize-pos"
  (statement := /-- $\mathrm{reconSumSize}(t,n,M)\ge1$ for $n\ge1$. -/)]
theorem one_le_reconSumSize {t n M : ℕ} (hn : 1 ≤ n) : 1 ≤ reconSumSize t n M := by
  unfold reconSumSize
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.pow_pos hn)

@[blueprint "aux:arithimpl-psize-reconseqsize-mono"
  (statement := /-- $\mathrm{reconSeqSize}$ is monotone in its three arguments. -/)]
theorem reconSeqSize_mono {R R' n n' M M' : ℕ} (hR : R ≤ R') (hn : n ≤ n') (hM : M ≤ M') :
    reconSeqSize R n M ≤ reconSeqSize R' n' M' := by
  unfold reconSeqSize
  gcongr

@[blueprint "aux:arithimpl-psize-prodmagsize-mono"
  (statement := /-- $\mathrm{prodMagSize}$ is monotone in its seven arguments. -/)]
theorem prodMagSize_mono {K K' t t' n n' R R' ℓ ℓ' W W' M M' : ℕ} (hK : K ≤ K') (ht : t ≤ t')
    (hn : n ≤ n') (hR : R ≤ R') (hℓ : ℓ ≤ ℓ') (hW : W ≤ W') (hM : M ≤ M') :
    prodMagSize K t n R ℓ W M ≤ prodMagSize K' t' n' R' ℓ' W' M' := by
  unfold prodMagSize
  exact reconSeqSize_mono hR hn (reconSumSize_mono ht hn (Nat.add_le_add_right
    (Nat.mul_le_mul hK (prodResSize_mono hK hℓ (resIsSize_mono hK hW hM))) 1))

@[blueprint "aux:arithimpl-psize-prodstdsize-mono"
  (statement := /-- $\mathrm{prodStdSize}$ is monotone in its four arguments. -/)]
theorem prodStdSize_mono {N N' ℓ ℓ' W W' M M' : ℕ} (hN : N ≤ N') (hℓ : ℓ ≤ ℓ') (hW : W ≤ W')
    (hM : M ≤ M') : prodStdSize N ℓ W M ≤ prodStdSize N' ℓ' W' M' := by
  unfold prodStdSize
  exact prodMagSize_mono (by omega) (by omega) (by omega) (by omega) hℓ hW hM

@[blueprint "aux:arithimpl-psize-prodisize-mono"
  (statement := /-- $\mathrm{prodISize}$ is monotone in its three arguments. -/)]
theorem prodISize_mono {m m' B B' M M' : ℕ} (hm : m ≤ m') (hB : B ≤ B') (hM : M ≤ M') :
    prodISize m B M ≤ prodISize m' B' M' := by
  have h1 : prodStdSize (m * B + 1) m B M ≤ prodStdSize (m' * B' + 1) m' B' M' :=
    prodStdSize_mono (Nat.add_le_add_right (Nat.mul_le_mul hm hB) 1) hm hB hM
  unfold prodISize
  gcongr

/-! ### Tables on indicator families -/

@[blueprint "aux:arithimpl-psize-or-filter"
  (statement := /-- If the formulas $\rho_r$, $r<k$, have size $\le M$, a disjunction of
    some of them (those selected by a predicate, in increasing order of $r$) has size
    $\le kM+1$. -/)]
theorem size_or_filter_map_le (p : ℕ → Bool) {ρ : ℕ → Formula V} {k M : ℕ}
    (h : ∀ r < k, (ρ r).size ≤ M) :
    (Formula.or (((List.range k).filter p).map ρ)).size ≤ k * M + 1 := by
  have h1 := sizeList_map_le ((List.range k).filter p) ρ (M := M)
    fun r hr => h r (List.mem_range.1 (List.mem_filter.1 hr).1)
  have h2 : ((List.range k).filter p).length ≤ k :=
    (List.length_filter_le _ _).trans (by simp)
  have h3 := Nat.mul_le_mul_right M h2
  rw [Formula.size_thr]
  omega

@[blueprint "aux:arithimpl-psize-selseq"
  (statement := /-- If the formulas $\rho_r$, $r<k$, have size $\le M$, the bits of
    $\mathrm{sel}_w(\rho)$ have size $\le kM+1$. -/)]
theorem size_selSeq_le {ρ : ℕ → Formula V} {k M : ℕ} (h : ∀ r < k, (ρ r).size ≤ M)
    (w : ℕ → ℕ) (i : ℕ) : (selSeq k w ρ i).size ≤ k * M + 1 :=
  size_or_filter_map_le _ h

@[blueprint "aux:arithimpl-psize-geind"
  (statement := /-- If the formulas $\rho_r$, $r<k$, have size $\le M$, the formulas
    $(f(\rho)\ge a)$ have size $\le kM+1$. -/)]
theorem size_geInd_le {ρ : ℕ → Formula V} {k M : ℕ} (h : ∀ r < k, (ρ r).size ≤ M)
    (f : ℕ → ℕ) (a : ℕ) : (geInd k f ρ a).size ≤ k * M + 1 :=
  size_or_filter_map_le _ h

/-! ### The product modulo one prime -/

@[simp, blueprint "aux:arithimpl-psize-length-logblock"
  (statement := /-- The logarithm block of a family modulo $q$ has $q-2$ formulas. -/)]
theorem length_logBlock (q : ℕ) (ρ : ℕ → Formula V) : (logBlock q ρ).length = q - 2 := by
  simp [logBlock]

@[blueprint "aux:arithimpl-psize-sizelist-logblock"
  (statement := /-- If the formulas $\rho_r$, $r<q$, have size $\le M$, the logarithm block of
    $\rho$ has total size at most $(q-2)(qM+1)$. -/)]
theorem sizeList_logBlock_le {q M : ℕ} {ρ : ℕ → Formula V} (h : ∀ r < q, (ρ r).size ≤ M) :
    sizeList (logBlock q ρ) ≤ (q - 2) * (q * M + 1) := by
  have h1 := sizeList_map_le (List.range (q - 2))
    (fun a => geInd q (CRT.dlog q) ρ (a + 1)) (M := q * M + 1)
    fun a _ => size_geInd_le h _ _
  rwa [List.length_range] at h1

@[blueprint "aux:arithimpl-psize-length-loglist"
  (statement := /-- The logarithm list of $\ell$ families modulo $q$ has $\ell\,(q-2)$
    formulas. -/)]
theorem length_logList (q : ℕ) (ρs : List (ℕ → Formula V)) :
    (logList q ρs).length = ρs.length * (q - 2) := by
  induction ρs with
  | nil => simp [logList]
  | cons ρ ρs ih =>
    have e : logList q (ρ :: ρs) = logBlock q ρ ++ logList q ρs := rfl
    rw [e, List.length_append, length_logBlock, ih, List.length_cons, Nat.succ_mul]
    omega

@[blueprint "aux:arithimpl-psize-sizelist-loglist"
  (statement := /-- If the formulas $\rho^{(t)}_r$, $r<q$, of $\ell$ families have size
    $\le M$, their logarithm list has total size at most $\ell\,(q-2)(qM+1)$. -/)]
theorem sizeList_logList_le {q M : ℕ} {ρs : List (ℕ → Formula V)}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M) :
    sizeList (logList q ρs) ≤ ρs.length * ((q - 2) * (q * M + 1)) := by
  induction ρs with
  | nil => simp [logList]
  | cons ρ ρs ih =>
    have e : logList q (ρ :: ρs) = logBlock q ρ ++ logList q ρs := rfl
    have h1 := sizeList_logBlock_le (h ρ List.mem_cons_self)
    have h2 := ih fun ρ' hρ' => h ρ' (List.mem_cons_of_mem _ hρ')
    rw [e, Formula.sizeList_append, List.length_cons, Nat.succ_mul]
    omega

@[blueprint "aux:arithimpl-psize-zeroflag"
  (statement := /-- If the formulas $\rho^{(t)}_0$ of $\ell$ families have size $\le M$, their
    zero flag has size $\le\ell M+1$. -/)]
theorem size_zeroFlag_le {ρs : List (ℕ → Formula V)} {M : ℕ} (h : ∀ ρ ∈ ρs, (ρ 0).size ≤ M) :
    (zeroFlag ρs).size ≤ ρs.length * M + 1 := by
  have h1 := sizeList_map_le ρs (fun ρ => ρ 0) (M := M) h
  rw [zeroFlag, Formula.size_thr]
  omega

@[blueprint "aux:arithimpl-psize-prodres"
  (statement := /-- \emph{Size of the residue of the product.} If $q\ge1$ and the formulas
    $\rho^{(t)}_r$, $r<q$, of $\ell$ families have size $\le M$, the formulas $\pi_r$ of the
    residue of the product have size at most
    $\mathrm{prodResSize}(q,\ell,M)=\ell M+(\ell q+1)(2\ell q(qM+1)+5)+4$ (the zero flag, and
    the count modulo $q-1$ of the logarithm list of at most $\ell q$ formulas of total size at
    most $\ell q(qM+1)$). -/)]
theorem size_prodRes_le {q : ℕ} (hq : 0 < q) {ρs : List (ℕ → Formula V)} {M : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).size ≤ M) (r : ℕ) :
    (prodRes q ρs r).size ≤ prodResSize q ρs.length M := by
  have h1 := size_zeroFlag_le fun ρ hρ => h ρ hρ 0 hq
  have h2 := size_modIs_le (q - 1) (CRT.dlog q r) (logList q ρs)
  have h3 : (logList q ρs).length ≤ ρs.length * q := by
    rw [length_logList]
    exact Nat.mul_le_mul_left _ (Nat.sub_le q 2)
  have h4 : sizeList (logList q ρs) ≤ ρs.length * (q * (q * M + 1)) :=
    (sizeList_logList_le h).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le q 2)))
  have h5 : ((logList q ρs).length + 1) * (2 * sizeList (logList q ρs) + 5) ≤
      (ρs.length * q + 1) * (2 * (ρs.length * (q * (q * M + 1))) + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold prodRes prodResSize
  split_ifs
  · omega
  · simp only [Formula.size_thr, Formula.size_neg, Formula.sizeList_cons,
      Formula.sizeList_nil]
    omega

/-! ### Reconstruction -/

@[blueprint "aux:arithimpl-psize-reconsum"
  (statement := /-- \emph{Size of the reconstruction sum.} If every member of the list
    $\mathbf q$ of $t$ numbers is $\le K$ and the formulas $\rho^{(q)}_r$ ($q\in\mathbf q$,
    $r<q$) have size $\le M$, every bit $i<n$ of the reconstruction sum has size at most
    $\mathrm{reconSumSize}(t,n,KM+1)$. -/)]
theorem size_reconSum_le {qs : List ℕ} {ρ : ℕ → ℕ → Formula V} {K M : ℕ}
    (hK : ∀ q ∈ qs, q ≤ K) (h : ∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M) {n i : ℕ} (hi : i < n) :
    (reconSum qs ρ i).size ≤ reconSumSize qs.length n (K * M + 1) := by
  /-- Step 1: the selected constants have bits of size $\le KM+1$; the iterated sum of $t$
  such sequences with the block length $b(t)$. -/
  have h1 := size_usumB_le (b := sumBlock qs.length)
    (Xs := qs.map fun q => selSeq q (CRT.crtMul qs q) (ρ q)) (n := n) (M := K * M + 1)
    (fun X hX k _ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hX
      have h2 := size_selSeq_le (h q hq) (CRT.crtMul qs q) k
      have h3 := Nat.mul_le_mul_right M (hK q hq)
      omega) hi
  rw [List.length_map] at h1
  /-- Step 2: $t\,(2^{b(t)}-1)\le t\,(2t+1)$ and $(i+1)^2\le n^2$. -/
  have hb := two_pow_sumBlock_le qs.length
  have hu : qs.length * (2 ^ sumBlock qs.length - 1) ≤ qs.length * (2 * qs.length + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hi2 : (i + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hi 2
  have h4 : qs.length * (2 ^ sumBlock qs.length - 1) *
      (2 * (qs.length * (2 ^ sumBlock qs.length - 1) * (K * M + 1)) + 4) + 1 + 1 ≤
      qs.length * (2 * qs.length + 1) *
        (2 * (qs.length * (2 * qs.length + 1) * (K * M + 1)) + 4) + 2 := by
    have h5 := Nat.mul_le_mul hu (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (K * M + 1) hu)) 4)
    omega
  rw [reconSum]
  unfold reconSumSize
  exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 12 h4) hi2)

@[blueprint "aux:arithimpl-psize-reconseq"
  (statement := /-- \emph{Size of the reconstruction.} If every member of the list $\mathbf q$
    of $t$ numbers with product $Q$ and horizon $n=n_{\mathbf q}$ is $\le K$ and the formulas
    $\rho^{(q)}_r$ ($q\in\mathbf q$, $r<q$) have size $\le M$, every bit of the reconstruction
    has size at most
    $\mathrm{reconSeqSize}\bigl(\lfloor2^n/Q\rfloor+1,\,n,\,
    \mathrm{reconSumSize}(t,n,KM+1)\bigr)$. -/)]
theorem size_reconSeq_le {qs : List ℕ} {ρ : ℕ → ℕ → Formula V} {K M : ℕ}
    (hK : ∀ q ∈ qs, q ≤ K) (h : ∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M) (j : ℕ) :
    (reconSeq qs ρ j).size ≤ reconSeqSize (2 ^ reconBits qs / qs.prod + 1) (reconBits qs)
      (reconSumSize qs.length (reconBits qs) (K * M + 1)) := by
  have hn : 1 ≤ reconBits qs := by
    unfold reconBits
    omega
  rw [reconSeq]
  unfold reconSeqSize
  exact size_umodC_le (X := reconSum qs ρ) (fun k hk => size_reconSum_le hK h hk)
    (one_le_reconSumSize hn) qs.prod j

/-! ### The unsigned iterated product -/

@[blueprint "aux:arithimpl-psize-prodmagw"
  (statement := /-- \emph{Size of the unsigned iterated product over a basis.} Let $\mathbf q$
    be a list of at most $t$ positive numbers $\le K$ with product $Q$ and horizon
    $n_{\mathbf q}\le n$, let $\lfloor2^{n_{\mathbf q}}/Q\rfloor+1\le R$, and let
    $Z^{(1)},\dots,Z^{(m)}$ be $m\le\ell$ bit sequences whose first $W$ bits have size
    $\le M$. Then every bit of $\mathrm{PROD}_{\mathbf q,W}(Z^{(1)},\dots,Z^{(m)})$ has size at
    most $\mathrm{prodMagSize}(K,t,n,R,\ell,W,M)$. -/)]
theorem size_prodMagW_le {qs : List ℕ} {K t n R : ℕ} (hqs : ∀ q ∈ qs, 0 < q ∧ q ≤ K)
    (ht : qs.length ≤ t) (hn : reconBits qs ≤ n) (hR : 2 ^ reconBits qs / qs.prod + 1 ≤ R)
    {Zs : List (BitSeq V)} {ℓ W M : ℕ} (hℓ : Zs.length ≤ ℓ)
    (hZ : ∀ Z ∈ Zs, ∀ k < W, (Z k).size ≤ M) (j : ℕ) :
    (prodMagW qs W Zs j).size ≤ prodMagSize K t n R ℓ W M := by
  /-- Step 1: the residue indicators of the factors have size
  $\le\mathrm{resIsSize}(K,W,M)$, hence the formulas of the residue of the product modulo
  every $q\in\mathbf q$ have size $\le\mathrm{prodResSize}(K,\ell,\mathrm{resIsSize}(K,W,M))$. -/
  have hres : ∀ q ∈ qs, ∀ r < q, (prodRes q (Zs.map fun Z => resIs q Z W) r).size ≤
      prodResSize K ℓ (resIsSize K W M) := fun q hq r _ => by
    have h1 := size_prodRes_le (hqs q hq).1 (ρs := Zs.map fun Z => resIs q Z W)
      (M := resIsSize K W M) (fun ρ hρ r' _ => by
        obtain ⟨Z, hZs, rfl⟩ := List.mem_map.1 hρ
        exact (size_resIs_le (hqs q hq).1 (hZ Z hZs) r').trans
          (resIsSize_mono (hqs q hq).2 le_rfl le_rfl)) r
    rw [List.length_map] at h1
    exact h1.trans (prodResSize_mono (hqs q hq).2 hℓ le_rfl)
  /-- Step 2: the reconstruction of these families, and the monotonicity of the bounds. -/
  have h2 := size_reconSeq_le (fun q hq => (hqs q hq).2) hres j
  rw [prodMagW]
  unfold prodMagSize
  exact h2.trans (reconSeqSize_mono hR hn (reconSumSize_mono ht hn le_rfl))

@[blueprint "aux:arithimpl-psize-prodmagw-std"
  (statement := /-- \emph{Size of the unsigned iterated product over the standard basis.} Let
    $\mathbf q$ be the standard basis for $N$ bits and $Z^{(1)},\dots,Z^{(m)}$ be $m\le\ell$
    bit sequences whose first $W$ bits have size $\le M$. Then every bit of
    $\mathrm{PROD}_{\mathbf q,W}(Z^{(1)},\dots,Z^{(m)})$ has size at most
    $\mathrm{prodStdSize}(N,\ell,W,M)$. -/)]
theorem size_prodMagW_crtPrimes_le (N : ℕ) {Zs : List (BitSeq V)} {ℓ W M : ℕ}
    (hℓ : Zs.length ≤ ℓ) (hZ : ∀ Z ∈ Zs, ∀ k < W, (Z k).size ≤ M) (j : ℕ) :
    (prodMagW (CRT.crtPrimes N) W Zs j).size ≤ prodStdSize N ℓ W M := by
  obtain ⟨hb, -, h3, h4, -, -⟩ := CRT.crtPrimes_spec N
  have hR := two_pow_reconBits_div_le hb.prod_pos
  unfold prodStdSize
  exact size_prodMagW_le (fun q hq => ⟨(hb.prime q hq).pos, h3 q hq⟩) h4
    (reconBits_crtPrimes_le N) (by omega) hℓ hZ j

/-! ### The signed iterated product -/

section SignedSize

variable {m B : ℕ}

@[blueprint "aux:arithimpl-psize-prodi"
  (statement := /-- \emph{Size of the signed iterated product.} For $B$-interfaces
    $x_0,\dots,x_{m-1}$ over any variables all of whose bits have size $\le M_0$: the
    interface $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ has size at most
    $\mathrm{prodISize}(m,B,M_0)=m\,(2mM_0+4)+2\,(mB+1)\,T+3$, where
    $T=\mathrm{prodStdSize}(mB+1,m,B,M_0)$ bounds the size of a magnitude bit. -/)]
theorem size_prodI_le {xs : Fin m → Interface V B} {M₀ : ℕ} (hs : ∀ t, (xs t).sign.size ≤ M₀)
    (hmag : ∀ t (i : Fin B), ((xs t).mag i).size ≤ M₀) :
    (prodI xs).size ≤ prodISize m B M₀ := by
  obtain ⟨T, hT⟩ : ∃ T, T = prodStdSize (m * B + 1) m B M₀ := ⟨_, rfl⟩
  /-- Step 1: every magnitude bit has size $\le T$ (the first $B$ bits of the magnitude
  sequences are the magnitude bits of the $x_t$). -/
  have hbit : ∀ j, (prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) j).size ≤ T :=
    fun j => by
      rw [hT]
      exact size_prodMagW_crtPrimes_le (m * B + 1) (length_magList xs).1.le
        (fun Z hZ k hk => by
          obtain ⟨t, rfl⟩ := mem_magList.1 hZ
          rw [magSeq_of_lt _ hk]
          exact hmag t ⟨k, hk⟩) j
  have hmags : ∑ i : Fin (m * B + 1), ((prodI xs).mag i).size ≤ (m * B + 1) * T := by
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (m * B + 1)))
      (fun i => ((prodI xs).mag i).size) T fun i _ => hbit i
    simpa using h
  have hor : sizeList (List.ofFn fun i : Fin (m * B + 1) =>
      prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) i) ≤ (m * B + 1) * T := by
    rw [Formula.sizeList_eq_sum, List.map_ofFn, List.sum_ofFn]
    exact hmags
  /-- Step 2: the sign bit: the parity of the $m$ sign bits (a tally bit of a list of total
  size $\le mM_0$) and the disjunction of the magnitude bits. -/
  have hsl : sizeList (signList xs) ≤ m * M₀ := by
    have h := sizeList_map_le (signList xs) id (M := M₀) fun A hA => by
      simp only [signList, List.mem_reverse, List.mem_ofFn] at hA
      obtain ⟨t, rfl⟩ := hA
      exact hs t
    rw [List.map_id, (length_magList xs).2] at h
    exact h
  have htb := size_tallyBit_le (signList xs) 0
  rw [(length_magList xs).2] at htb
  have htb2 : m * (2 * sizeList (signList xs) + 4) ≤ m * (2 * (m * M₀) + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsign : (prodI xs).sign.size ≤ m * (2 * (m * M₀) + 4) + (m * B + 1) * T + 3 := by
    change (Formula.and [tallyBit (signList xs) 0,
      Formula.or (List.ofFn fun i : Fin (m * B + 1) =>
        prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) i)]).size ≤ _
    simp only [Formula.size_thr, Formula.sizeList_cons, Formula.sizeList_nil]
    omega
  rw [Interface.size_eq]
  unfold prodISize
  rw [← hT]
  omega

end SignedSize

/-! ### The template (I0, size) -/

@[blueprint "aux:arithimpl-psize-template-explicit"
  (statement := /-- \emph{An explicit bound for the template.} For all $m,B$:
    $|\mathsf{Prod}_{m,B}|\le\mathrm{prodISize}(m,B,1)$, an explicit polynomial in $m$ and $B$
    with natural coefficients (the formal input bits have size $1$). -/)]
theorem size_prodTemplate_le_prodISize (m B : ℕ) : (prodTemplate m B).size ≤ prodISize m B 1 :=
  size_prodI_le (xs := fun t : Fin m => (ArithVar.input t : Interface (ArithVar m B) B))
    (M₀ := 1) (by simp [ArithVar.input]) (by simp [ArithVar.input])

/-! #### Degree and value at `1` of a polynomial expression -/

/-- `DegBdd f d a`: `f k ≤ a k^d` for all `k ≥ 1`. For an expression `f k` built from `k` and
constants by `+`, `*` and powers with constant exponents, the closure rules below give its
degree `d` and its value `a = f 1` at `1`. -/
@[blueprint "aux:arithimpl-psize-degbdd"
  (statement := /-- For $f\colon\mathbb N\to\mathbb N$ and $d,a\in\mathbb N$:
    $\mathrm{DegBdd}(f,d,a)$ iff $f(k)\le a\,k^d$ for all $k\ge1$. (For an expression $f(k)$
    built from $k$ and constants by $+$, $\cdot$ and powers with constant exponents, the
    closure rules give $d=\deg f$ and $a=f(1)$, the sum of the coefficients.) -/)]
def DegBdd (f : ℕ → ℕ) (d a : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → f k ≤ a * k ^ d

namespace DegBdd

variable {f g : ℕ → ℕ} {d d' a a' : ℕ}

@[blueprint "aux:arithimpl-psize-degbdd-const"
  (statement := /-- A constant $c$: $c\le c\,k^0$. -/)]
theorem const (c : ℕ) : DegBdd (fun _ => c) 0 c := fun k _ => by simp

@[blueprint "aux:arithimpl-psize-degbdd-var"
  (statement := /-- The variable: $k\le1\cdot k^1$. -/)]
theorem var : DegBdd (fun k => k) 1 1 := fun k _ => by simp

@[blueprint "aux:arithimpl-psize-degbdd-add"
  (statement := /-- If $f(k)\le a\,k^d$ and $g(k)\le a'k^{d'}$ for $k\ge1$, then
    $f(k)+g(k)\le(a+a')\,k^{\max(d,d')}$ for $k\ge1$. -/)]
theorem add (hf : DegBdd f d a) (hg : DegBdd g d' a') :
    DegBdd (fun k => f k + g k) (max d d') (a + a') := fun k hk => by
  have e1 : k ^ d ≤ k ^ max d d' := Nat.pow_le_pow_right hk (le_max_left _ _)
  have e2 : k ^ d' ≤ k ^ max d d' := Nat.pow_le_pow_right hk (le_max_right _ _)
  calc f k + g k ≤ a * k ^ d + a' * k ^ d' := Nat.add_le_add (hf k hk) (hg k hk)
    _ ≤ a * k ^ max d d' + a' * k ^ max d d' :=
      Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
    _ = (a + a') * k ^ max d d' := (Nat.add_mul _ _ _).symm

@[blueprint "aux:arithimpl-psize-degbdd-mul"
  (statement := /-- If $f(k)\le a\,k^d$ and $g(k)\le a'k^{d'}$ for $k\ge1$, then
    $f(k)\,g(k)\le aa'\,k^{d+d'}$ for $k\ge1$. -/)]
theorem mul (hf : DegBdd f d a) (hg : DegBdd g d' a') :
    DegBdd (fun k => f k * g k) (d + d') (a * a') := fun k hk => by
  calc f k * g k ≤ a * k ^ d * (a' * k ^ d') := Nat.mul_le_mul (hf k hk) (hg k hk)
    _ = a * a' * k ^ (d + d') := by
      rw [pow_add]
      ring

@[blueprint "aux:arithimpl-psize-degbdd-pow"
  (statement := /-- If $f(k)\le a\,k^d$ for $k\ge1$, then $f(k)^j\le a^j\,k^{dj}$ for
    $k\ge1$. -/)]
theorem pow (hf : DegBdd f d a) (j : ℕ) : DegBdd (fun k => f k ^ j) (d * j) (a ^ j) :=
  fun k hk => by
    calc f k ^ j ≤ (a * k ^ d) ^ j := Nat.pow_le_pow_left (hf k hk) j
      _ = a ^ j * k ^ (d * j) := by rw [mul_pow, ← pow_mul]

@[blueprint "aux:arithimpl-psize-degbdd-mono"
  (statement := /-- If $f(k)\le a\,k^d$ for $k\ge1$, $d\le d'$ and $a\le a'$, then
    $f(k)\le a'k^{d'}$ for $k\ge1$. -/)]
theorem mono (hf : DegBdd f d a) (hd : d ≤ d') (ha : a ≤ a') : DegBdd f d' a' := fun k hk =>
  (hf k hk).trans (Nat.mul_le_mul ha (Nat.pow_le_pow_right hk hd))

end DegBdd

@[blueprint "aux:arithimpl-psize-degbdd-prodisize"
  (statement := /-- \emph{Degree of the size polynomial.} For $k\ge1$:
    $\mathrm{prodISize}(k,k,1)\le\mathrm{prodISize}(1,1,1)\cdot k^{36}$. (The expression
    $\mathrm{prodISize}(k,k,1)$ is built from $k$ and constants by $+$, $\cdot$ and squares;
    the closure rules give the degree $36$ and the value at $1$.) -/)]
theorem degBdd_prodISize : DegBdd (fun k => prodISize k k 1) 36 (prodISize 1 1 1) := by
  /-- The rules are applied along the expression; the degree and the constant are found by
  unification, and compared with $36$ and with the value at $1$ at the end. -/
  have h : ∃ d a, DegBdd (fun k => prodISize k k 1) d a ∧ d ≤ 36 ∧ a ≤ prodISize 1 1 1 :=
    ⟨_, _, by
      unfold prodISize prodStdSize prodMagSize reconSeqSize reconSumSize prodResSize resIsSize
      repeat' first
        | with_reducible exact DegBdd.var
        | with_reducible exact DegBdd.const _
        | with_reducible apply DegBdd.pow
        | with_reducible apply DegBdd.mul
        | with_reducible apply DegBdd.add, by decide, le_rfl⟩
  obtain ⟨d, a, h, hd, ha⟩ := h
  exact h.mono hd ha

@[blueprint "aux:arithimpl-psize-prodisize-one"
  (statement := /-- $\mathrm{prodISize}(1,1,1)=
    85734855345863634403561577875796092027333993<8.6\cdot10^{43}$. -/)]
theorem prodISize_one : prodISize 1 1 1 = 85734855345863634403561577875796092027333993 := by
  decide +kernel

@[blueprint "aux:arithimpl-psize-template-pow"
  (statement := /-- \emph{I0 for the iterated-multiplication template (size), with explicit
    constants.} For all $m$ and all $B\ge1$:
    \[ |\mathsf{Prod}_{m,B}|\le C\,(m+B)^{36},\qquad
       C=\mathrm{prodISize}(1,1,1)=85734855345863634403561577875796092027333993. \]
    (With $k=m+B\ge1$: $|\mathsf{Prod}_{m,B}|\le\mathrm{prodISize}(m,B,1)\le
    \mathrm{prodISize}(k,k,1)\le C\,k^{36}$.) -/)]
theorem size_prodTemplate_le_pow (m : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    (prodTemplate m B).size ≤ 85734855345863634403561577875796092027333993 * (m + B) ^ 36 := by
  /-- Step 1: the explicit bound and its monotonicity in $m\le k$ and $B\le k$. -/
  have h1 := size_prodTemplate_le_prodISize m B
  have h2 : prodISize m B 1 ≤ prodISize (m + B) (m + B) 1 :=
    prodISize_mono (Nat.le_add_right m B) (Nat.le_add_left B m) le_rfl
  /-- Step 2: the degree of the polynomial at $k=m+B\ge1$. -/
  have h3 : prodISize (m + B) (m + B) 1 ≤ prodISize 1 1 1 * (m + B) ^ 36 :=
    degBdd_prodISize (m + B) (hB.trans (Nat.le_add_left B m))
  rw [prodISize_one] at h3
  exact (h1.trans h2).trans h3

@[blueprint "aux:arithimpl-psize-exists-bound"
  (statement := /-- If $f(m,B)\le a\,(m+B)^d$ for all $m$ and all $B\ge1$, there is a
    constant $c$ (namely $c=\max(a,d)$) with $f(m,B)\le c\,(m+B)^c$ for all $m$ and all
    $B\ge1$: the form of the size bounds of the arithmetic package. -/)]
theorem exists_bound_of_le_mul_pow {f : ℕ → ℕ → ℕ} {a d : ℕ}
    (h : ∀ m B : ℕ, 1 ≤ B → f m B ≤ a * (m + B) ^ d) :
    ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B → f m B ≤ c * (m + B) ^ c :=
  ⟨max a d, fun m B hB => (h m B hB).trans (Nat.mul_le_mul (le_max_left a d)
    (Nat.pow_le_pow_right (hB.trans (Nat.le_add_left B m)) (le_max_right a d)))⟩

@[blueprint "lem:arith-prod-size"
  (statement := /-- \emph{I0 for the iterated-multiplication template (size).} There is a
    constant $c$ such that for all $m$ and all $B\ge1$:
    $|\mathsf{Prod}_{m,B}|\le c\,(m+B)^c$. (Indeed
    $|\mathsf{Prod}_{m,B}|\le C\,(m+B)^{36}$ with $C=\mathrm{prodISize}(1,1,1)\ge36$, so
    $c=C$ is such a constant.) -/)]
theorem size_prodTemplate_le :
    ∃ c : ℕ, ∀ m B : ℕ, 1 ≤ B → (prodTemplate m B).size ≤ c * (m + B) ^ c :=
  exists_bound_of_le_mul_pow (f := fun m B => (prodTemplate m B).size)
    fun m _ hB => size_prodTemplate_le_pow m hB

end ArithImpl

end TC0SubExp
