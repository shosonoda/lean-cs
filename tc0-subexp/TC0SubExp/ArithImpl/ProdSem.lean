import TC0SubExp.ArithImpl.ProdDefs
import TC0SubExp.ArithImpl.ModSem
import TC0SubExp.ArithImpl.SumSem
import TC0SubExp.ArithImpl.CRT

/-!
# The iterated-multiplication family: semantics and depth (I1 and the depth part of I0)

Theorem module on the definitions of `TC0SubExp.ArithImpl.ProdDefs`. Everything here is
ordinary mathematics about truth values and depths; no PTK derivation occurs. The number
theory is that of `TC0SubExp.ArithImpl.CRT`.

## Semantics

* Indicator families: `isInd_resIs` (the residue indicators are the indicator family of
  `val^n X mod q`), `eval_selSeq`, `val_selSeq` (table lookup of a constant), `eval_geInd`.
* One prime: `countP_logBlock`, `countP_logList` (the logarithm list counts the logarithm
  sum), `eval_zeroFlag`, **`eval_prodRes`**, `isInd_prodRes` (`prodRes q` is the indicator
  family of `crtRes q`, i.e. of the product modulo `q`).
* Reconstruction: `val_reconSum` (the reconstruction sum `crtSumOf`), **`val_reconSeq`**
  (the reconstruction `crtRecon`).
* The unsigned product: **`val_prodMagW`** (`prodMagW qs W Zs` has the value `crtProdWith qs`
  of the values of the factors, i.e. their product modulo `Q`), `val_prodMagW_std` (the exact
  product for the standard basis and factors below `2^B`).
* The signed product: `magVal_prodI`, **`val_prodI`**, **`isCan_prodI`** (arbitrary
  interfaces, all assignments) and the two I1 fields **`val_prodTemplate`**,
  **`isCan_prodTemplate`**.

## Syntax

* Substitution commutes with every construction (`selSeq_subst`, …, `prodMagW_subst`,
  `prodI_subst`), hence **`prodOf_eq_prodI`**: for templates with the iterated-multiplication
  template, `Prod_m(x_0, …, x_{m-1})` of `TC0SubExp.Defs.Arith` *is* `prodI xs`, for arbitrary
  interfaces. Padding does not change the lists of the factors (`magList_pad`,
  `signList_pad`), and the lists for `m + 1` inputs are the last input followed by the lists
  for the first `m` inputs (`magList_succ`, `signList_succ`).
* Depth: `depth_prodRes_le` (`+10` over the residue indicators), `depth_prodMagW_le`
  (`+32`), `depth_prodI_le` (`+34`) and the I0 field **`depth_prodTemplate_le`** (`≤ 34`).
-/

namespace TC0SubExp

namespace ArithImpl

universe u v

open Formula

variable {V : Type u} {W : Type v}

/-! ### Indicator families -/

@[blueprint "lem:arith-prod-isind-resis"
  (statement := /-- For every modulus $q$, the residue indicators $([X]^n_q=r)_{r}$ are, under
    every assignment $\sigma$, an indicator family of $\mathrm{val}^n_\sigma(X)\bmod q$ (with
    any range). -/)]
theorem isInd_resIs (σ : V → Bool) (q : ℕ) (X : BitSeq V) (n k : ℕ) :
    IsInd σ (resIs q X n) k (BitSeq.val σ X n % q) := by
  intro r _
  rw [eval_resIs, decide_eq_decide]
  exact eq_comm

@[blueprint "lem:arith-prod-eval-selseq"
  (statement := /-- \emph{Table lookup of a constant.} If $\rho$ is an indicator family of
    $r_0<k$ under $\sigma$, the bit $i$ of $\mathrm{sel}_w(\rho)$ has the truth value of the
    $i$-th binary digit of $w(r_0)$. -/)]
theorem eval_selSeq {σ : V → Bool} {ρ : ℕ → Formula V} {k r₀ : ℕ} (h : IsInd σ ρ k r₀)
    (hr : r₀ < k) (w : ℕ → ℕ) (i : ℕ) :
    (selSeq k w ρ i).eval σ = (w r₀).testBit i := by
  rw [selSeq, Formula.eval_or, Bool.eq_iff_iff]
  simp only [List.any_map, Function.comp_def, List.any_eq_true, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨r, ⟨hrk, hw⟩, hρ⟩
    rw [h r hrk, decide_eq_true_eq] at hρ
    rw [← hρ]
    exact hw
  · intro hw
    exact ⟨r₀, ⟨hr, hw⟩, by rw [h r₀ hr]; simp⟩

@[blueprint "lem:arith-prod-val-selseq"
  (statement := /-- If $\rho$ is an indicator family of $r_0<k$ under $\sigma$:
    $\mathrm{val}^n_\sigma(\mathrm{sel}_w(\rho))=w(r_0)\bmod2^n$. -/)]
theorem val_selSeq {σ : V → Bool} {ρ : ℕ → Formula V} {k r₀ : ℕ} (h : IsInd σ ρ k r₀)
    (hr : r₀ < k) (w : ℕ → ℕ) (n : ℕ) :
    BitSeq.val σ (selSeq k w ρ) n = w r₀ % 2 ^ n :=
  BitSeq.val_eq_of_testBit fun i _ => eval_selSeq h hr w i

@[blueprint "lem:arith-prod-eval-geind"
  (statement := /-- If $\rho$ is an indicator family of $r_0<k$ under $\sigma$, the formula
    $(f(\rho)\ge a)$ is true under $\sigma$ iff $f(r_0)\ge a$. -/)]
theorem eval_geInd {σ : V → Bool} {ρ : ℕ → Formula V} {k r₀ : ℕ} (h : IsInd σ ρ k r₀)
    (hr : r₀ < k) (f : ℕ → ℕ) (a : ℕ) :
    (geInd k f ρ a).eval σ = decide (a ≤ f r₀) := by
  rw [geInd, Formula.eval_or, Bool.eq_iff_iff]
  simp only [List.any_map, Function.comp_def, List.any_eq_true, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hrk, hf⟩, hρ⟩
    rw [h r hrk, decide_eq_true_eq] at hρ
    rw [← hρ]
    exact hf
  · intro hf
    exact ⟨r₀, ⟨hr, hf⟩, by rw [h r₀ hr]; simp⟩

/-! ### The product modulo one prime -/

@[blueprint "aux:arithimpl-prod-countp-range"
  (statement := /-- Among $a=0,\dots,n-1$ exactly $\min(n,d)$ satisfy $a+1\le d$. -/)]
theorem countP_range_succ_le (n d : ℕ) :
    (List.range n).countP (fun a => decide (a + 1 ≤ d)) = min n d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    by_cases h : n + 1 ≤ d
    · simp only [h, decide_true, ↓reduceIte]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

@[blueprint "lem:arith-prod-countp-logblock"
  (statement := /-- For $q\ge2$ and an indicator family $\rho$ of $r_0<q$ under $\sigma$, the
    number of true formulas of the logarithm block of $\rho$ is $\log_q(r_0)$. -/)]
theorem countP_logBlock {σ : V → Bool} {q : ℕ} (hq : 2 ≤ q) {ρ : ℕ → Formula V} {r₀ : ℕ}
    (h : IsInd σ ρ q r₀) (hr : r₀ < q) :
    (logBlock q ρ).countP (eval σ) = CRT.dlog q r₀ := by
  have hd := CRT.dlog_lt hq r₀
  rw [logBlock, List.countP_map]
  have e : (eval σ ∘ fun a => geInd q (CRT.dlog q) ρ (a + 1)) =
      fun a => decide (a + 1 ≤ CRT.dlog q r₀) := by
    funext a
    exact eval_geInd h hr _ _
  rw [e, countP_range_succ_le]
  omega

@[blueprint "lem:arith-prod-countp-loglist"
  (statement := /-- For $q\ge2$ and indicator families $\rho^{(1)},\dots,\rho^{(m)}$ of the
    residues $z_1\bmod q,\dots,z_m\bmod q$ under $\sigma$, the number of true formulas of the
    logarithm list is the logarithm sum $L_q=\sum_t\log_q(z_t\bmod q)$. -/)]
theorem countP_logList {σ : V → Bool} {q : ℕ} (hq : 2 ≤ q) {ρs : List (ℕ → Formula V)}
    {zs : List ℕ} (h : List.Forall₂ (fun ρ z => IsInd σ ρ q (z % q)) ρs zs) :
    (logList q ρs).countP (eval σ) = CRT.crtLogSum q zs := by
  induction h with
  | nil => rfl
  | cons hρ _ ih =>
    rw [logList, List.flatMap_cons, List.countP_append, ← logList, ih,
      countP_logBlock hq hρ (Nat.mod_lt _ (by omega))]
    simp [CRT.crtLogSum]

@[blueprint "lem:arith-prod-eval-zeroflag"
  (statement := /-- For $q\ge1$ and indicator families of the residues
    $z_1\bmod q,\dots,z_m\bmod q$ under $\sigma$, the zero flag is true under $\sigma$ iff some
    $z_t\bmod q$ is $0$. -/)]
theorem eval_zeroFlag {σ : V → Bool} {q : ℕ} (hq : 0 < q) {ρs : List (ℕ → Formula V)}
    {zs : List ℕ} (h : List.Forall₂ (fun ρ z => IsInd σ ρ q (z % q)) ρs zs) :
    (zeroFlag ρs).eval σ = CRT.crtZero q zs := by
  rw [zeroFlag, Formula.eval_or]
  induction h with
  | nil => rfl
  | cons hρ _ ih =>
    rw [List.map_cons, List.any_cons, ih, hρ 0 hq]
    simp [CRT.crtZero, eq_comm]

@[blueprint "lem:arith-prod-eval-prodres"
  (statement := /-- \emph{The residue of the product.} For a prime $q$, indicator families
    $\rho^{(1)},\dots,\rho^{(m)}$ of $z_1\bmod q,\dots,z_m\bmod q$ under $\sigma$ and $r<q$:
    the formula $\pi_r$ of the residue of the product is true under $\sigma$ iff the computed
    residue $r_q$ of $z_1,\dots,z_m$ (which is $z_1\cdots z_m\bmod q$) equals $r$. -/)]
theorem eval_prodRes {σ : V → Bool} {q : ℕ} (hq : q.Prime) {ρs : List (ℕ → Formula V)}
    {zs : List ℕ} (h : List.Forall₂ (fun ρ z => IsInd σ ρ q (z % q)) ρs zs) {r : ℕ}
    (hr : r < q) : (prodRes q ρs r).eval σ = decide (CRT.crtRes q zs = r) := by
  have hq2 := hq.two_le
  unfold prodRes
  split_ifs with h0
  · rw [eval_zeroFlag hq.pos h, h0, Bool.eq_iff_iff, decide_eq_true_eq]
    exact (CRT.crtRes_eq_zero_iff hq).symm
  · rw [eval_and_pair, Formula.eval_neg, eval_zeroFlag hq.pos h, eval_modIs, countP_logList hq2 h,
      Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    have hk : CRT.crtLogSum q zs % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
    unfold CRT.crtRes
    constructor
    · rintro ⟨hz, hL⟩
      rw [hz, hL]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact CRT.expTab_dlog hq (by omega) hr
    · intro hres
      cases hz : CRT.crtZero q zs with
      | true =>
        rw [hz] at hres
        simp only [↓reduceIte] at hres
        exact absurd hres.symm h0
      | false =>
        rw [hz] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres
        refine ⟨rfl, ?_⟩
        rw [← hres, CRT.dlog_expTab hq hk]

@[blueprint "lem:arith-prod-isind-prodres"
  (statement := /-- For a prime $q$ and indicator families of $z_1\bmod q,\dots,z_m\bmod q$
    under $\sigma$, the family $(\pi_r)_{r<q}$ is an indicator family, with range $q$, of the
    computed residue $r_q=z_1\cdots z_m\bmod q$. -/)]
theorem isInd_prodRes {σ : V → Bool} {q : ℕ} (hq : q.Prime) {ρs : List (ℕ → Formula V)}
    {zs : List ℕ} (h : List.Forall₂ (fun ρ z => IsInd σ ρ q (z % q)) ρs zs) :
    IsInd σ (prodRes q ρs) q (CRT.crtRes q zs) := by
  intro r hr
  rw [eval_prodRes hq h hr, decide_eq_decide]
  exact eq_comm

/-! ### Reconstruction -/

@[blueprint "lem:arith-prod-val-reconsum"
  (statement := /-- For a list $\mathbf q$ and indicator families $\rho^{(q)}$ of residues
    $r_q<q$ ($q\in\mathbf q$) under $\sigma$: the first $n$ bits of the reconstruction sum have
    the value $\bigl(\sum_jw_{q_j}(r_{q_j})\bigr)\bmod2^n$. -/)]
theorem val_reconSum {σ : V → Bool} {qs : List ℕ} {ρ : ℕ → ℕ → Formula V} {r : ℕ → ℕ}
    (h : ∀ q ∈ qs, IsInd σ (ρ q) q (r q) ∧ r q < q) (n : ℕ) :
    BitSeq.val σ (reconSum qs ρ) n = CRT.crtSumOf qs r % 2 ^ n := by
  rw [reconSum, val_usumB σ (one_le_sumBlock _)
    (by rw [List.length_map]; exact le_two_pow_sumBlock _), List.map_map, CRT.crtSumOf,
    List.sum_nat_mod (qs.map fun q => CRT.crtMul qs q (r q)), List.map_map]
  congr 2
  refine List.map_congr_left fun q hq => ?_
  exact val_selSeq (h q hq).1 (h q hq).2 _ n

@[blueprint "aux:arithimpl-prod-reconsum-lt"
  (statement := /-- For a basis of $t$ primes with product $Q$ and every residue vector, the
    reconstruction sum is below $2^{\lceil\log_2Q\rceil+\lceil\log_2(t+1)\rceil}$, hence below
    $2^n$ for every $n\ge n_{\mathbf q}$. -/)]
theorem crtSumOf_lt_two_pow {qs : List ℕ} (hqs : CRT.IsBasis qs) (r : ℕ → ℕ) {n : ℕ}
    (hn : reconBits qs ≤ n) : CRT.crtSumOf qs r < 2 ^ n := by
  have hQ := hqs.prod_pos
  have h1 := CRT.crtSumOf_le hQ r
  have h2 : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  have h3 := mul_two_pow_sub_one_lt qs.length (Nat.clog 2 qs.prod)
  have h4 : qs.length * (qs.prod - 1) ≤ qs.length * (2 ^ Nat.clog 2 qs.prod - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h5 : 2 ^ (Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1)) ≤ 2 ^ n :=
    Nat.pow_le_pow_right two_pos (by unfold reconBits at hn; omega)
  omega

@[blueprint "lem:arith-prod-val-reconseq"
  (statement := /-- \emph{Value of the reconstruction.} For a basis $\mathbf q$ (distinct
    primes) and indicator families $\rho^{(q)}$ of residues $r_q<q$ under $\sigma$: for every
    $n\ge n_{\mathbf q}$, the first $n$ bits of the reconstruction have the value
    $\bigl(\sum_jw_{q_j}(r_{q_j})\bigr)\bmod Q$, the Chinese-remainder reconstruction of the
    residue vector $r$. -/)]
theorem val_reconSeq {σ : V → Bool} {qs : List ℕ} (hqs : CRT.IsBasis qs)
    {ρ : ℕ → ℕ → Formula V} {r : ℕ → ℕ} (h : ∀ q ∈ qs, IsInd σ (ρ q) q (r q) ∧ r q < q) {n : ℕ}
    (hn : reconBits qs ≤ n) : BitSeq.val σ (reconSeq qs ρ) n = CRT.crtRecon qs r := by
  rw [reconSeq, val_umodC_of_le σ hqs.prod_pos hn, val_reconSum h,
    Nat.mod_eq_of_lt (crtSumOf_lt_two_pow hqs r le_rfl), CRT.crtRecon]

/-! ### The unsigned iterated product -/

@[blueprint "lem:arith-prod-val-prodmagw"
  (statement := /-- \emph{Value of the unsigned iterated product over a basis.} For a basis
    $\mathbf q$ with product $Q$, bit sequences $Z^{(1)},\dots,Z^{(m)}$, a number $W$ of bits,
    every assignment $\sigma$ and every $n\ge n_{\mathbf q}$:
    \[ \mathrm{val}^n_\sigma\bigl(\mathrm{PROD}_{\mathbf q,W}(Z^{(1)},\dots,Z^{(m)})\bigr)=
       \mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]=z_1\cdots z_m\bmod Q,\qquad
       z_t=\mathrm{val}^W_\sigma(Z^{(t)}). \] -/)]
theorem val_prodMagW (σ : V → Bool) {qs : List ℕ} (hqs : CRT.IsBasis qs) (W : ℕ)
    (Zs : List (BitSeq V)) {n : ℕ} (hn : reconBits qs ≤ n) :
    BitSeq.val σ (prodMagW qs W Zs) n =
      CRT.crtProdWith qs (Zs.map fun Z => BitSeq.val σ Z W) := by
  rw [prodMagW, CRT.crtProdWith]
  refine val_reconSeq hqs (fun q hq => ?_) hn
  have hF : List.Forall₂ (fun (ρ : ℕ → Formula V) z => IsInd σ ρ q (z % q))
      (Zs.map fun Z => resIs q Z W) (Zs.map fun Z => BitSeq.val σ Z W) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun Z _ => isInd_resIs σ q Z W q
  exact ⟨isInd_prodRes (hqs.prime q hq) hF, CRT.crtRes_lt (hqs.prime q hq).pos _⟩

@[blueprint "aux:arithimpl-prod-le-reconbits"
  (statement := /-- The horizon of the standard basis for $N$ bits is larger than $N$:
    $N+1<n_{\mathbf q}$. -/)]
theorem lt_reconBits_crtPrimes (N : ℕ) : N + 1 < reconBits (CRT.crtPrimes N) := by
  have h1 : 2 ^ N < (CRT.crtPrimes N).prod := CRT.two_pow_lt_crtMod N
  have h2 : (CRT.crtPrimes N).prod ≤ 2 ^ Nat.clog 2 (CRT.crtPrimes N).prod :=
    Nat.le_pow_clog one_lt_two _
  have h3 : N < Nat.clog 2 (CRT.crtPrimes N).prod :=
    (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_of_lt_of_le h1 h2)
  unfold reconBits
  omega

@[blueprint "lem:arith-prod-val-prodmagw-std"
  (statement := /-- \emph{The exact product.} Let $\mathbf q$ be the standard basis for $N$
    bits and $Z^{(1)},\dots,Z^{(m)}$ bit sequences with $mB\le N$ whose first $W$ bits have
    values $z_t<2^B$ under $\sigma$. Then for every $n>mB$ the first $n$ bits of
    $\mathrm{PROD}_{\mathbf q,W}(Z^{(1)},\dots,Z^{(m)})$ have the value $z_1\cdots z_m$ (which
    is at most $2^{mB}$). -/)]
theorem val_prodMagW_std (σ : V → Bool) {N B W : ℕ} {Zs : List (BitSeq V)}
    (hN : Zs.length * B ≤ N) (hZ : ∀ Z ∈ Zs, BitSeq.val σ Z W < 2 ^ B) {n : ℕ}
    (hn : Zs.length * B < n) :
    BitSeq.val σ (prodMagW (CRT.crtPrimes N) W Zs) n =
      (Zs.map fun Z => BitSeq.val σ Z W).prod := by
  have hle : (Zs.map fun Z => BitSeq.val σ Z W).prod ≤ 2 ^ (Zs.length * B) := by
    have h1 := CRT.prod_le_two_pow (zs := Zs.map fun Z => BitSeq.val σ Z W) (B := B) (by
      intro z hz
      obtain ⟨Z, hZs, rfl⟩ := List.mem_map.1 hz
      exact hZ Z hZs)
    rwa [List.length_map] at h1
  have hfull := val_prodMagW σ (CRT.isBasis_crtPrimes N) W Zs
    (n := max n (reconBits (CRT.crtPrimes N))) (le_max_right _ _)
  rw [CRT.crtProdWith_crtPrimes (hle.trans (Nat.pow_le_pow_right two_pos hN))] at hfull
  rw [← BitSeq.val_mod σ _ (le_max_left n (reconBits (CRT.crtPrimes N))), hfull]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt hle (Nat.pow_lt_pow_right one_lt_two hn))

/-! ### The signed iterated product -/

section Signed

variable {m B B' : ℕ}

@[simp, blueprint "aux:arithimpl-prod-length-maglist"
  (statement := /-- The lists of the magnitudes and of the sign bits of $m$ interfaces have
    length $m$. -/)]
theorem length_magList (xs : Fin m → Interface V B) :
    (magList xs).length = m ∧ (signList xs).length = m := by
  simp [magList, signList]

@[blueprint "aux:arithimpl-prod-mem-maglist"
  (statement := /-- The members of the list of the magnitudes of $x_0,\dots,x_{m-1}$ are the
    magnitude sequences $|x_t|$, $t<m$. -/)]
theorem mem_magList {xs : Fin m → Interface V B} {X : BitSeq V} :
    X ∈ magList xs ↔ ∃ t, X = magSeq (xs t) := by
  simp [magList, List.mem_ofFn, eq_comm]

@[blueprint "lem:arith-prod-magval-prodi"
  (statement := /-- The magnitude of $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ under $\sigma$ is the
    product of the magnitudes of the $x_t$ under $\sigma$. -/)]
theorem magVal_prodI (σ : V → Bool) (xs : Fin m → Interface V B) :
    (prodI xs).magVal σ = ∏ t, (xs t).magVal σ := by
  have h1 : (prodI xs).magVal σ =
      BitSeq.val σ (prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs)) (m * B + 1) := by
    rw [BitSeq.val_eq_sum, Interface.magVal,
      ← Fin.sum_univ_eq_sum_range (fun i => 2 ^ i *
        ((prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) i).eval σ).toNat) (m * B + 1)]
    rfl
  have hval : ∀ t, BitSeq.val σ (magSeq (xs t)) B = (xs t).magVal σ := fun t =>
    val_magSeq σ (xs t) le_rfl
  rw [h1, val_prodMagW_std σ (B := B) (by rw [(length_magList xs).1]; omega) (fun Z hZ => by
    obtain ⟨t, rfl⟩ := mem_magList.1 hZ
    rw [hval t]
    exact (xs t).magVal_lt σ) (by rw [(length_magList xs).1]; omega)]
  rw [magList, List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun t _ => hval t

@[blueprint "lem:arith-prod-eval-sign-prodi"
  (statement := /-- The sign bit of $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ is true under $\sigma$
    iff the number of the $x_t$ whose sign bit is true under $\sigma$ is odd and the magnitude
    of the product is not $0$. -/)]
theorem eval_sign_prodI (σ : V → Bool) (xs : Fin m → Interface V B) :
    (prodI xs).sign.eval σ = (((List.ofFn fun t => (xs t).sign).countP (eval σ)).testBit 0 &&
      decide ((prodI xs).magVal σ ≠ 0)) := by
  have h1 : (prodI xs).sign = Formula.and [tallyBit (signList xs) 0,
      Formula.or (List.ofFn fun i : Fin (m * B + 1) => (prodI xs).mag i)] := rfl
  rw [h1, eval_and_pair, eval_tallyBit, signList, List.countP_reverse, Formula.eval_or]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_ofFn, decide_eq_true_eq, ne_eq,
    Interface.magVal_eq_zero_iff, not_forall, Bool.not_eq_false]
  constructor
  · rintro ⟨A, ⟨i, rfl⟩, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, ⟨i, rfl⟩, hi⟩

@[blueprint "lem:arith-prod-iscan-prodi"
  (statement := /-- \emph{I1, canonicity.} $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ is canonical
    under every assignment, for arbitrary interfaces $x_t$ (also for negative zeros). -/)]
theorem isCan_prodI (σ : V → Bool) (xs : Fin m → Interface V B) : (prodI xs).IsCan σ := by
  intro hmag
  rw [eval_sign_prodI, (Interface.magVal_eq_zero_iff σ (prodI xs)).2 hmag]
  simp

@[blueprint "aux:arithimpl-prod-natabs-list-prod"
  (statement := /-- The absolute value of a product of integers is the product of the absolute
    values. -/)]
theorem natAbs_list_prod (l : List ℤ) : l.prod.natAbs = (l.map Int.natAbs).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.prod_cons, Int.natAbs_mul, ih, List.map_cons, List.prod_cons]

@[blueprint "aux:arithimpl-prod-int-eq"
  (statement := /-- Two integers with the same absolute value, one of which is negative iff
    the other is, are equal. -/)]
theorem int_eq_of_natAbs_of_neg {a b : ℤ} (h1 : a.natAbs = b.natAbs) (h2 : a < 0 ↔ b < 0) :
    a = b := by
  omega

@[blueprint "lem:arith-prod-val-prodi"
  (statement := /-- \emph{I1, value.} For arbitrary $B$-interfaces $x_0,\dots,x_{m-1}$ over
    any variables and every assignment $\sigma$ (also for negative zeros):
    $\mathrm{val}_\sigma(\mathsf{Prod}_m(x_0,\dots,x_{m-1}))=
    \prod_{t<m}\mathrm{val}_\sigma(x_t)$. -/)]
theorem val_prodI (σ : V → Bool) (xs : Fin m → Interface V B) :
    (prodI xs).val σ = ∏ t, (xs t).val σ := by
  have hmag := magVal_prodI σ xs
  have hprod : (∏ t, (xs t).val σ) = (List.ofFn fun t => (xs t).val σ).prod :=
    (List.prod_ofFn).symm
  have hnat : ((List.ofFn fun t => (xs t).val σ).map Int.natAbs).prod = ∏ t, (xs t).magVal σ := by
    rw [List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_congr rfl fun t _ => Interface.natAbs_val σ (xs t)
  apply int_eq_of_natAbs_of_neg
  · rw [Interface.natAbs_val, hmag, hprod, natAbs_list_prod, hnat]
  · rw [hprod, CRT.prod_neg_iff, hnat, ← hmag, Interface.val_eq_ite, eval_sign_prodI]
    by_cases h0 : (prodI xs).magVal σ = 0
    · simp [h0]
    · have hne : ∀ t, (xs t).magVal σ ≠ 0 := by
        intro t ht
        apply h0
        rw [hmag]
        exact Finset.prod_eq_zero (Finset.mem_univ t) ht
      have hcount : (List.ofFn fun t => (xs t).val σ).countP (fun x => decide (x < 0)) =
          (List.ofFn fun t => (xs t).sign).countP (eval σ) := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, List.countP_map, List.countP_map]
        refine List.countP_congr fun t _ => ?_
        simp only [Function.comp_apply, decide_eq_true_eq]
        rw [Interface.val_eq_ite]
        have hpos : (0 : ℤ) < ((xs t).magVal σ : ℤ) :=
          Int.natCast_pos.2 (Nat.pos_of_ne_zero (hne t))
        cases hs : (xs t).sign.eval σ with
        | true =>
          exact ⟨fun _ => rfl, fun _ => by simp only [↓reduceIte]; omega⟩
        | false =>
          exact ⟨fun h => by simp only [Bool.false_eq_true, ↓reduceIte] at h; omega,
            fun h => by cases h⟩
      rw [hcount]
      have hpos : 0 < (prodI xs).magVal σ := Nat.pos_of_ne_zero h0
      rw [Nat.testBit_zero]
      by_cases hodd : (List.ofFn fun t => (xs t).sign).countP (eval σ) % 2 = 1
      · simp [hodd, h0]
        omega
      · simp [hodd, h0]

end Signed

@[blueprint "lem:arith-prod-val-template"
  (statement := /-- \emph{I1 for the iterated-multiplication template (value).} For all $m,B$
    and every assignment $\sigma$ of the formal input bits:
    $\mathrm{val}_\sigma(\mathsf{Prod}_{m,B})=\prod_{t<m}\mathrm{val}_\sigma(x_t)$. -/)]
theorem val_prodTemplate (m B : ℕ) (σ : ArithVar m B → Bool) :
    (prodTemplate m B).val σ = ∏ t : Fin m, (ArithVar.input t).val σ :=
  val_prodI σ _

@[blueprint "lem:arith-prod-iscan-template"
  (statement := /-- \emph{I1 for the iterated-multiplication template (canonicity).}
    $\mathsf{Prod}_{m,B}$ is canonical under every assignment of the formal input bits. -/)]
theorem isCan_prodTemplate (m B : ℕ) (σ : ArithVar m B → Bool) : (prodTemplate m B).IsCan σ :=
  isCan_prodI σ _

/-! ### Substitution, padding, the last input -/

@[simp, blueprint "aux:arithimpl-prod-subst-selseq"
  (statement := /-- $\mathrm{sel}_w(\rho)\theta=\mathrm{sel}_w(\rho\theta)$. -/)]
theorem selSeq_subst (θ : V → Formula W) (k : ℕ) (w : ℕ → ℕ) (ρ : ℕ → Formula V) :
    BitSeq.subst θ (selSeq k w ρ) = selSeq k w fun r => (ρ r).subst θ := by
  funext i
  simp [BitSeq.subst, selSeq, List.map_map, Function.comp_def]

@[simp, blueprint "aux:arithimpl-prod-subst-geind"
  (statement := /-- $(f(\rho)\ge a)\theta=(f(\rho\theta)\ge a)$. -/)]
theorem geInd_subst (θ : V → Formula W) (k : ℕ) (f : ℕ → ℕ) (ρ : ℕ → Formula V) (a : ℕ) :
    (geInd k f ρ a).subst θ = geInd k f (fun r => (ρ r).subst θ) a := by
  simp [geInd, List.map_map, Function.comp_def]

@[simp, blueprint "aux:arithimpl-prod-subst-logblock"
  (statement := /-- The logarithm block of $\rho\theta$ is the logarithm block of $\rho$ with
    $\theta$ applied. -/)]
theorem logBlock_subst (θ : V → Formula W) (q : ℕ) (ρ : ℕ → Formula V) :
    (logBlock q ρ).map (Formula.subst θ) = logBlock q fun r => (ρ r).subst θ := by
  simp [logBlock, List.map_map, Function.comp_def]

@[simp, blueprint "aux:arithimpl-prod-subst-loglist"
  (statement := /-- The logarithm list of $\rho^{(1)}\theta,\dots,\rho^{(m)}\theta$ is the
    logarithm list of $\rho^{(1)},\dots,\rho^{(m)}$ with $\theta$ applied. -/)]
theorem logList_subst (θ : V → Formula W) (q : ℕ) (ρs : List (ℕ → Formula V)) :
    (logList q ρs).map (Formula.subst θ) =
      logList q (ρs.map fun ρ r => (ρ r).subst θ) := by
  induction ρs with
  | nil => rfl
  | cons ρ ρs ih =>
    have e1 : logList q (ρ :: ρs) = logBlock q ρ ++ logList q ρs := rfl
    have e2 : logList q ((ρ :: ρs).map fun ρ r => (ρ r).subst θ) =
        logBlock q (fun r => (ρ r).subst θ) ++
          logList q (ρs.map fun ρ r => (ρ r).subst θ) := rfl
    rw [e1, e2, List.map_append, ih, logBlock_subst]

@[simp, blueprint "aux:arithimpl-prod-subst-zeroflag"
  (statement := /-- The zero flag of $\rho^{(1)}\theta,\dots,\rho^{(m)}\theta$ is the zero flag
    of $\rho^{(1)},\dots,\rho^{(m)}$ with $\theta$ applied. -/)]
theorem zeroFlag_subst (θ : V → Formula W) (ρs : List (ℕ → Formula V)) :
    (zeroFlag ρs).subst θ = zeroFlag (ρs.map fun ρ r => (ρ r).subst θ) := by
  simp [zeroFlag, List.map_map, Function.comp_def]

@[simp, blueprint "aux:arithimpl-prod-subst-prodres"
  (statement := /-- The residue of the product of $\rho^{(1)}\theta,\dots,\rho^{(m)}\theta$ is
    the residue of the product of $\rho^{(1)},\dots,\rho^{(m)}$ with $\theta$ applied. -/)]
theorem prodRes_subst (θ : V → Formula W) (q : ℕ) (ρs : List (ℕ → Formula V)) (r : ℕ) :
    (prodRes q ρs r).subst θ = prodRes q (ρs.map fun ρ r => (ρ r).subst θ) r := by
  unfold prodRes
  split_ifs
  · exact zeroFlag_subst θ ρs
  · simp [zeroFlag_subst, logList_subst]

@[simp, blueprint "aux:arithimpl-prod-subst-reconsum"
  (statement := /-- The reconstruction sum commutes with substitution. -/)]
theorem reconSum_subst (θ : V → Formula W) (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) :
    BitSeq.subst θ (reconSum qs ρ) = reconSum qs fun q r => (ρ q r).subst θ := by
  simp only [reconSum, usumB_subst, List.map_map, Function.comp_def, selSeq_subst]

@[simp, blueprint "aux:arithimpl-prod-subst-reconseq"
  (statement := /-- The reconstruction commutes with substitution. -/)]
theorem reconSeq_subst (θ : V → Formula W) (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) :
    BitSeq.subst θ (reconSeq qs ρ) = reconSeq qs fun q r => (ρ q r).subst θ := by
  rw [reconSeq, umodC_subst, reconSum_subst, reconSeq]

@[simp, blueprint "lem:arith-prod-subst-prodmagw"
  (statement := /-- \emph{The unsigned iterated product commutes with substitution:}
    $\mathrm{PROD}_{\mathbf q,W}(Z^{(1)},\dots,Z^{(m)})\theta=
    \mathrm{PROD}_{\mathbf q,W}(Z^{(1)}\theta,\dots,Z^{(m)}\theta)$. -/)]
theorem prodMagW_subst (θ : V → Formula W) (qs : List ℕ) (n : ℕ) (Zs : List (BitSeq V)) :
    BitSeq.subst θ (prodMagW qs n Zs) = prodMagW qs n (Zs.map (BitSeq.subst θ)) := by
  simp only [prodMagW, reconSeq_subst, prodRes_subst, List.map_map, Function.comp_def,
    resIs_subst]

section SignedSubst

variable {m B B' : ℕ}

@[blueprint "aux:arithimpl-prod-subst-maglist"
  (statement := /-- The lists of the magnitudes and of the sign bits of
    $x_0\theta,\dots,x_{m-1}\theta$ are those of $x_0,\dots,x_{m-1}$ with $\theta$ applied. -/)]
theorem magList_subst (θ : V → Formula W) (xs : Fin m → Interface V B) :
    (magList fun t => (xs t).subst θ) = (magList xs).map (BitSeq.subst θ) ∧
      (signList fun t => (xs t).subst θ) = (signList xs).map (Formula.subst θ) := by
  constructor
  · simp only [magList, List.map_reverse, List.map_ofFn, Function.comp_def, magSeq_subst]
  · simp only [signList, List.map_reverse, List.map_ofFn, Function.comp_def]
    rfl

@[simp, blueprint "lem:arith-prod-subst-prodi"
  (statement := /-- \emph{Signed iterated multiplication commutes with substitution:}
    $\mathsf{Prod}_m(x_0,\dots,x_{m-1})\theta=\mathsf{Prod}_m(x_0\theta,\dots,x_{m-1}\theta)$. -/)]
theorem prodI_subst (θ : V → Formula W) (xs : Fin m → Interface V B) :
    (prodI xs).subst θ = prodI fun t => (xs t).subst θ := by
  have hm : ∀ i : ℕ, (prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) i).subst θ =
      prodMagW (CRT.crtPrimes (m * B + 1)) B (magList fun t => (xs t).subst θ) i := fun i => by
    rw [(magList_subst θ xs).1, ← prodMagW_subst]
    rfl
  ext i
  · change (Formula.and [tallyBit (signList xs) 0,
        Formula.or (List.ofFn fun i : Fin (m * B + 1) =>
          prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) i)]).subst θ =
      Formula.and [tallyBit (signList fun t => (xs t).subst θ) 0,
        Formula.or (List.ofFn fun i : Fin (m * B + 1) =>
          prodMagW (CRT.crtPrimes (m * B + 1)) B (magList fun t => (xs t).subst θ) i)]
    rw [(magList_subst θ xs).2]
    simp only [Formula.subst_thr, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, tallyBit_subst, List.map_ofFn, Function.comp_def, hm]
    rfl
  · exact hm i

@[blueprint "lem:arith-prod-prodof-eq"
  (statement := /-- For arithmetic templates whose iterated-multiplication template is
    $\mathsf{Prod}_{m,B}$ (with any templates for the other three operations), the composite
    expression $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ of the arithmetic package (the template
    with the bits of the $x_t$ substituted for the formal input bits) \emph{is} the interface
    $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ defined above, for arbitrary $B$-interfaces over any
    variables. -/)]
theorem prodOf_eq_prodI (add : (B : ℕ) → Interface (ArithVar 2 B) (B + 1))
    (mul : (B : ℕ) → Interface (ArithVar 2 B) (2 * B))
    (sum : (m B : ℕ) → Interface (ArithVar m B) (B + Nat.clog 2 (m + 1)))
    (xs : Fin m → Interface V B) :
    (⟨add, mul, sum, prodTemplate⟩ : ArithTemplates).prodOf xs = prodI xs := by
  rw [ArithTemplates.prodOf]
  change (prodI fun t => ArithVar.input t).subst (ArithVar.assign xs) = prodI xs
  rw [prodI_subst]
  have h : (fun t => (ArithVar.input t : Interface (ArithVar m B) B).subst (ArithVar.assign xs)) =
      xs := funext fun t => ArithVar.input_subst_assign xs t
  rw [h]

@[simp, blueprint "aux:arithimpl-prod-maglist-pad"
  (statement := /-- Padding the interfaces does not change the lists of their magnitudes and
    of their sign bits. -/)]
theorem magList_pad (xs : Fin m → Interface V B) (h : B ≤ B') :
    (magList fun t => (xs t).pad h) = magList xs ∧
      (signList fun t => (xs t).pad h) = signList xs := by
  constructor
  · simp only [magList, magSeq_pad]
  · rfl

@[blueprint "lem:arith-prod-maglist-succ"
  (statement := /-- The list of the magnitudes (sign bits) of $x_0,\dots,x_m$ is $|x_m|$
    ($x_m^\pm$) followed by the list of the magnitudes (sign bits) of $x_0,\dots,x_{m-1}$. -/)]
theorem magList_succ (xs : Fin (m + 1) → Interface V B) :
    magList xs = magSeq (xs (Fin.last m)) :: magList (fun t : Fin m => xs t.castSucc) ∧
      signList xs = (xs (Fin.last m)).sign :: signList (fun t : Fin m => xs t.castSucc) := by
  rw [magList, signList, List.ofFn_succ', List.ofFn_succ']
  simp [magList, signList]

end SignedSubst

/-! ### Depth (I0) -/

@[blueprint "aux:arithimpl-prod-depth-selseq"
  (statement := /-- If the formulas $\rho_r$, $r<k$, have depth $\le e$, the bits of
    $\mathrm{sel}_w(\rho)$ have depth $\le e+1$. -/)]
theorem depth_selSeq_le {ρ : ℕ → Formula V} {k e : ℕ} (h : ∀ r < k, (ρ r).depth ≤ e)
    (w : ℕ → ℕ) (i : ℕ) : (selSeq k w ρ i).depth ≤ e + 1 := by
  rw [selSeq, Formula.depth_thr]
  have key : depthList (((List.range k).filter fun r => (w r).testBit i).map ρ) ≤ e := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hA
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hA
    exact h r hr
  omega

@[blueprint "aux:arithimpl-prod-depth-geind"
  (statement := /-- If the formulas $\rho_r$, $r<k$, have depth $\le e$, the formulas
    $(f(\rho)\ge a)$ have depth $\le e+1$. -/)]
theorem depth_geInd_le {ρ : ℕ → Formula V} {k e : ℕ} (h : ∀ r < k, (ρ r).depth ≤ e)
    (f : ℕ → ℕ) (a : ℕ) : (geInd k f ρ a).depth ≤ e + 1 := by
  rw [geInd, Formula.depth_thr]
  have key : depthList (((List.range k).filter fun r => a ≤ f r).map ρ) ≤ e := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hA
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hA
    exact h r hr
  omega

@[blueprint "aux:arithimpl-prod-depth-loglist"
  (statement := /-- If the formulas $\rho^{(t)}_r$, $r<q$, have depth $\le e$, the logarithm
    list has depth $\le e+1$. -/)]
theorem depthList_logList_le {q : ℕ} {ρs : List (ℕ → Formula V)} {e : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).depth ≤ e) : depthList (logList q ρs) ≤ e + 1 := by
  rw [Formula.depthList_le_iff]
  intro A hA
  simp only [logList, logBlock, List.mem_flatMap, List.mem_map, List.mem_range] at hA
  obtain ⟨ρ, hρ, a, -, rfl⟩ := hA
  exact depth_geInd_le (h ρ hρ) _ _

@[blueprint "aux:arithimpl-prod-depth-zeroflag"
  (statement := /-- If $q\ge1$ and the formulas $\rho^{(t)}_r$, $r<q$, have depth $\le e$, the
    zero flag has depth $\le e+1$. -/)]
theorem depth_zeroFlag_le {q : ℕ} (hq : 0 < q) {ρs : List (ℕ → Formula V)} {e : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).depth ≤ e) : (zeroFlag ρs).depth ≤ e + 1 := by
  rw [zeroFlag, Formula.depth_thr]
  have key : depthList (ρs.map fun ρ => ρ 0) ≤ e := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [List.mem_map] at hA
    obtain ⟨ρ, hρ, rfl⟩ := hA
    exact h ρ hρ 0 hq
  omega

@[blueprint "lem:arith-prod-depth-prodres"
  (statement := /-- If $q\ge1$ and the formulas $\rho^{(t)}_r$, $r<q$, have depth $\le e$, the
    formulas $\pi_r$ of the residue of the product have depth $\le e+6$. -/)]
theorem depth_prodRes_le {q : ℕ} (hq : 0 < q) {ρs : List (ℕ → Formula V)} {e : ℕ}
    (h : ∀ ρ ∈ ρs, ∀ r < q, (ρ r).depth ≤ e) (r : ℕ) : (prodRes q ρs r).depth ≤ e + 6 := by
  have h1 := depth_zeroFlag_le hq h
  have h2 := depth_modIs_le (q - 1) (CRT.dlog q r) (logList q ρs)
  have h3 := depthList_logList_le h
  unfold prodRes
  split_ifs
  · omega
  · simp only [Formula.depth_thr, Formula.depth_neg, Formula.depthList_cons,
      Formula.depthList_nil]
    omega

@[blueprint "lem:arith-prod-depth-reconseq"
  (statement := /-- If the formulas $\rho^{(q)}_r$ ($q\in\mathbf q$, $r<q$) have depth $\le e$,
    every bit of the reconstruction sum has depth $\le e+12$ and every bit of the
    reconstruction has depth $\le e+22$. -/)]
theorem depth_reconSeq_le {qs : List ℕ} {ρ : ℕ → ℕ → Formula V} {e : ℕ}
    (h : ∀ q ∈ qs, ∀ r < q, (ρ q r).depth ≤ e) (j : ℕ) :
    (reconSum qs ρ j).depth ≤ e + 12 ∧ (reconSeq qs ρ j).depth ≤ e + 22 := by
  have hS : ∀ i, (reconSum qs ρ i).depth ≤ e + 1 + 11 := fun i =>
    depth_usumB_le (n := i + 1) (fun X hX k _ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hX
      exact depth_selSeq_le (h q hq) _ _) (Nat.lt_succ_self i)
  refine ⟨hS j, ?_⟩
  have := depth_umodC_le (X := reconSum qs ρ) (n := reconBits qs) (e := e + 12)
    (fun k _ => hS k) (by omega) qs.prod j
  rw [reconSeq]
  omega

@[blueprint "lem:arith-prod-depth-prodmagw"
  (statement := /-- If every member of $\mathbf q$ is positive and the first $W$ bits of the
    bit sequences $Z^{(t)}$ have depth $\le e$, every bit of
    $\mathrm{PROD}_{\mathbf q,W}(Z^{(1)},\dots,Z^{(m)})$ has depth $\le e+32$. -/)]
theorem depth_prodMagW_le {qs : List ℕ} (hqs : ∀ q ∈ qs, 0 < q) {Zs : List (BitSeq V)}
    {n e : ℕ} (hZ : ∀ Z ∈ Zs, ∀ k < n, (Z k).depth ≤ e) (j : ℕ) :
    (prodMagW qs n Zs j).depth ≤ e + 32 := by
  have h := (depth_reconSeq_le (qs := qs)
    (ρ := fun q => prodRes q (Zs.map fun Z => resIs q Z n)) (e := e + 10) (fun q hq r _ => by
      have := depth_prodRes_le (hqs q hq) (ρs := Zs.map fun Z => resIs q Z n) (e := e + 4)
        (fun ρ hρ r' _ => by
          obtain ⟨Z, hZs, rfl⟩ := List.mem_map.1 hρ
          exact depth_resIs_le (hZ Z hZs) r') r
      omega) j).2
  rw [prodMagW]
  omega

section SignedDepth

variable {m B : ℕ}

@[blueprint "lem:arith-prod-depth-prodi"
  (statement := /-- For $B$-interfaces $x_0,\dots,x_{m-1}$ of depth $\le e$, the interface
    $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ has depth $\le e+34$. -/)]
theorem depth_prodI_le {xs : Fin m → Interface V B} {e : ℕ} (hx : ∀ t, (xs t).depth ≤ e) :
    (prodI xs).depth ≤ e + 34 := by
  have hmag : ∀ j, (prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) j).depth ≤ e + 32 :=
    fun j => depth_prodMagW_le (fun q hq => (CRT.mem_crtPrimes.1 hq).1.pos) (fun Z hZ k hk => by
      obtain ⟨t, rfl⟩ := mem_magList.1 hZ
      rw [magSeq_of_lt _ hk]
      exact ((Interface.depth_le_iff (xs t) e).1 (hx t)).2 ⟨k, hk⟩) j
  have hsign : depthList (signList xs) ≤ e := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [signList, List.mem_reverse, List.mem_ofFn] at hA
    obtain ⟨t, rfl⟩ := hA
    exact ((Interface.depth_le_iff (xs t) e).1 (hx t)).1
  have htb := depth_tallyBit_le (signList xs) 0
  have hor : depthList (List.ofFn fun i : Fin (m * B + 1) =>
      prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs) i) ≤ e + 32 := by
    rw [Formula.depthList_le_iff]
    intro A hA
    simp only [List.mem_ofFn] at hA
    obtain ⟨i, rfl⟩ := hA
    exact hmag i
  rw [Interface.depth_le_iff]
  refine ⟨?_, fun i => (hmag i).trans (by omega)⟩
  simp only [prodI, Formula.depth_thr, Formula.depthList_cons, Formula.depthList_nil]
  omega

end SignedDepth

@[blueprint "lem:arith-prod-depth-template"
  (statement := /-- \emph{I0 for the iterated-multiplication template (depth).} For all $m,B$,
    $\mathsf{Prod}_{m,B}$ has depth at most $34$. -/)]
theorem depth_prodTemplate_le (m B : ℕ) : (prodTemplate m B).depth ≤ 34 := by
  have h := depth_prodI_le (xs := fun t : Fin m => (ArithVar.input t : Interface (ArithVar m B) B))
    (e := 0) fun t => (depth_size_input t).1.le
  simpa [prodTemplate] using h

end ArithImpl

end TC0SubExp
