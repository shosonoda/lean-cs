import TC0SubExp.ArithImpl.CRTDefs
import TC0SubExp.ArithImpl.CRTPrimorial

/-!
# Chinese-remainder data for iterated multiplication: correctness

Milestone A8 of the plan for the arithmetic package: the mathematics behind the
hardwired tables of the iterated-product formulas, proved once, on `ℕ`. The definitions are in
`TC0SubExp.ArithImpl.CRTDefs`.

## The basis

* `crtBound_le`: `crtBound N ≤ 4 N + 290`; `crtBound_le_of_lt`: minimality.
* `mem_crtPrimes`, `crtPrimes_pairwise_lt`, `isBasis_crtPrimes`, `length_crtPrimes_le`
  (`t ≤ P`), `crtMod_eq_primorial`, `two_pow_lt_crtMod` (`2 ^ N < Q`), `crtMod_le_four_pow`,
  `crtMod_le_two_pow_mul` (`Q ≤ 2 ^ N · P`); the summaries `crtPrimes_spec` and
  `crtPrimes_spec_mul` (for `N = m B + 1`).

## The tables of a prime `q`

* `isPrimRoot_primRoot`: the generator found by the search is a primitive root.
* `expTab_lt`, `expTab_pos`, `expTab_zero`, `expTab_add`, `expTab_pred` (Fermat), `expTab_mod`,
  `exists_expTab_eq` (surjectivity), `expTab_injOn` (injectivity below `q - 1`).
* `dlog_lt`, `expTab_dlog`, `dlog_expTab`, `dlog_injOn`, `dlog_one`, `dlog_mul`.

## One prime

* `crtRes_eq`: the computed residue is `(∏ zs) mod q`; `crtRes_eq_zero_iff`, `dlog_crtRes`,
  `crtZero_group`, `crtLogSum_group`, `crtRes_group` (grouping at the level of residues),
  `crtRes_nil`, `crtRes_singleton`, `crtRes_pair`, `crtRes_append`, `crtRes_perm`; the bounds
  `crtLogSum_le`, `crtRes_lt`.

## Reconstruction

* `crtCoeff_mod_self`, `crtCoeff_mod_of_ne`, `crtCoeff_lt`; `crtMul_lt`, `crtMul_mod_self`,
  `crtMul_mod_of_ne`, `crtMul_mod`, `crtMul_add`; `crtSumOf_le`, `crtSumOf_div_le`,
  `crtSumOf_mod`; `crtRecon_lt`, `crtRecon_mod`; `mod_eq_sub_of_le_of_lt`.
* `eq_of_forall_mod_eq`: uniqueness below `Q`; `crtRecon_unique`; `crtRecon_mod_self`
  (`R(w) = w mod Q`); `crtRecon_add`, `crtRecon_mul`.

## The product

* `crtProdWith_eq_prod_mod`, `crtProdWith_eq_prod`, `crtProdWith_mod` and the laws
  `crtProdWith_group`, `crtProdWith_singleton`, `crtProdWith_pair`, `crtProdWith_concat_mod`,
  `crtProdWith_concat`, `crtProdWith_perm`, `crtProdWith_basis_indep`,
  `crtProdWith_crtPrimes`.
* `crtProd_eq_prod` (**the value is the product**), `crtProd_ofFn`, `crtProd_nil`,
  `crtProd_singleton`, `crtProd_pair`, `crtProd_concat` (the recurrence), `crtProd_append`,
  `crtProd_perm`, `crtProd_le` (output width); the signed version `crtProdInt_eq_prod`,
  `crtProdInt_ofFn`, `prod_neg_iff` (the canonical sign).
* `bitTally_le`, `bitTally_mod`.
-/

namespace TC0SubExp.ArithImpl.CRT

/-! ### The basis -/

@[blueprint "aux:arithimpl-crt-bound-le"
  (statement := /-- $P(N)\le4N+290$. Hence the basis consists of primes $q\le4N+290$: the
    bound is linear in the number of bits. -/)]
theorem crtBound_le (N : ℕ) : crtBound N ≤ 4 * N + 290 := by
  unfold crtBound
  cases h : (List.range (4 * N + 291)).find? fun P => decide (2 ^ N < primorial P) with
  | none => simp
  | some P =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    omega

@[blueprint "aux:arithimpl-crt-bound-spec"
  (statement := /-- $2^N<P(N)\#$. -/)]
theorem two_pow_lt_primorial_crtBound (N : ℕ) : 2 ^ N < primorial (crtBound N) := by
  unfold crtBound
  cases h : (List.range (4 * N + 291)).find? fun P => decide (2 ^ N < primorial P) with
  | none => simpa using two_pow_lt_primorial N
  | some P => simpa using List.find?_some h

@[blueprint "aux:arithimpl-crt-bound-min"
  (statement := /-- \textbf{Minimality.} If $2^N<P\#$ then $P(N)\le P$. -/)]
theorem crtBound_le_of_lt {N P : ℕ} (h : 2 ^ N < primorial P) : crtBound N ≤ P := by
  by_cases hP : P < 4 * N + 291
  · unfold crtBound
    cases hf : (List.range (4 * N + 291)).find? fun P => decide (2 ^ N < primorial P) with
    | none =>
      have := List.find?_eq_none.mp hf P (List.mem_range.mpr hP)
      simp [h] at this
    | some P' =>
      simp only [Option.getD_some]
      obtain ⟨-, -, hmin⟩ := List.find?_range_eq_some.mp hf
      by_contra hlt
      have := hmin P (by omega)
      simp [h] at this
  · exact (crtBound_le N).trans (by omega)

@[blueprint "aux:arithimpl-crt-mem-primes"
  (statement := /-- $q$ belongs to the basis for $N$ bits iff $q$ is a prime and
    $q\le P(N)$. -/)]
theorem mem_crtPrimes {N q : ℕ} : q ∈ crtPrimes N ↔ q.Prime ∧ q ≤ crtBound N := by
  simp only [crtPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

@[blueprint "aux:arithimpl-crt-primes-sorted"
  (statement := /-- The basis for $N$ bits is strictly increasing: $q_1<\dots<q_t$. -/)]
theorem crtPrimes_pairwise_lt (N : ℕ) : (crtPrimes N).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

@[blueprint "lem:arith-crt-basis"
  (statement := /-- The standard basis for $N$ bits is a basis: its members are pairwise
    distinct primes. -/)]
theorem isBasis_crtPrimes (N : ℕ) : IsBasis (crtPrimes N) where
  prime _ hq := (mem_crtPrimes.mp hq).1
  nodup := (crtPrimes_pairwise_lt N).imp fun h => Nat.ne_of_lt h

@[blueprint "aux:arithimpl-crt-primes-le"
  (statement := /-- Every member $q$ of the basis for $N$ bits satisfies
    $2\le q\le P(N)\le4N+290$. -/)]
theorem le_of_mem_crtPrimes {N q : ℕ} (hq : q ∈ crtPrimes N) : 2 ≤ q ∧ q ≤ 4 * N + 290 :=
  ⟨(mem_crtPrimes.mp hq).1.two_le, (mem_crtPrimes.mp hq).2.trans (crtBound_le N)⟩

@[blueprint "lem:arith-crt-length"
  (statement := /-- The number $t$ of primes of the basis for $N$ bits is at most
    $P(N)\le4N+290$. -/)]
theorem length_crtPrimes_le (N : ℕ) : (crtPrimes N).length ≤ crtBound N := by
  unfold crtPrimes
  rw [List.range_succ_eq_map, List.filter_cons_of_neg (by simp [Nat.not_prime_zero])]
  exact (List.length_filter_le _ _).trans (by simp)

@[blueprint "aux:arithimpl-crt-mod-primorial"
  (statement := /-- The modulus is a primorial: $Q=P(N)\#$. -/)]
theorem crtMod_eq_primorial (N : ℕ) : crtMod N = primorial (crtBound N) := by
  unfold crtMod crtPrimes primorial
  have h := List.prod_toFinset (fun p : ℕ => p)
    ((List.nodup_range (n := crtBound N + 1)).filter fun p => decide p.Prime)
  rw [List.map_id'] at h
  rw [← h, List.toFinset_filter, List.toFinset_range]
  simp

@[blueprint "lem:arith-crt-mod-gt"
  (statement := /-- \textbf{The modulus is large enough.} $2^N<Q$ for the modulus $Q$ of the
    basis for $N$ bits. In particular every number of $N$ bits is determined by its residues
    modulo the primes of the basis. -/)]
theorem two_pow_lt_crtMod (N : ℕ) : 2 ^ N < crtMod N := by
  rw [crtMod_eq_primorial]; exact two_pow_lt_primorial_crtBound N

@[blueprint "aux:arithimpl-crt-mod-le"
  (statement := /-- $Q\le4^{P(N)}\le4^{4N+290}$: the modulus has at most $8N+580$ bits. -/)]
theorem crtMod_le_four_pow (N : ℕ) : crtMod N ≤ 4 ^ crtBound N := by
  rw [crtMod_eq_primorial]; exact primorial_le_four_pow _

@[blueprint "lem:arith-crt-mod-le"
  (statement := /-- \textbf{The modulus is not too large.} $Q\le2^N\cdot P(N)$ (by the
    minimality of $P(N)$), hence $Q\le2^N(4N+290)$: the modulus has at most
    $N+\log_2(4N+290)+1$ bits. -/)]
theorem crtMod_le_two_pow_mul (N : ℕ) : crtMod N ≤ 2 ^ N * crtBound N := by
  rw [crtMod_eq_primorial]
  rcases Nat.eq_zero_or_pos (crtBound N) with h0 | hpos
  · have := two_pow_lt_primorial_crtBound N
    rw [h0, primorial_zero] at this
    have := Nat.one_le_two_pow (n := N)
    omega
  · obtain ⟨n, hn⟩ : ∃ n, crtBound N = n + 1 := ⟨crtBound N - 1, by omega⟩
    have hmin : primorial n ≤ 2 ^ N := by
      by_contra hlt
      have := crtBound_le_of_lt (not_le.mp hlt)
      omega
    rw [hn]
    calc primorial (n + 1) ≤ (n + 1) * primorial n := primorial_succ_le n
      _ ≤ (n + 1) * 2 ^ N := Nat.mul_le_mul_left _ hmin
      _ = 2 ^ N * (n + 1) := Nat.mul_comm _ _

@[blueprint "lem:arith-crt-basis-spec"
  (statement := /-- \textbf{The standard basis.} For every $N\ge0$ the basis
    $q_1<\dots<q_t$ for $N$ bits consists of pairwise distinct primes
    $q_j\le4N+290$, has $t\le4N+290$ members, and its modulus $Q=q_1\cdots q_t$ satisfies
    $2^N<Q\le2^N(4N+290)$. -/)]
theorem crtPrimes_spec (N : ℕ) :
    IsBasis (crtPrimes N) ∧ (crtPrimes N).Pairwise (· < ·) ∧
      (∀ q ∈ crtPrimes N, q ≤ 4 * N + 290) ∧ (crtPrimes N).length ≤ 4 * N + 290 ∧
      2 ^ N < (crtPrimes N).prod ∧ (crtPrimes N).prod ≤ 2 ^ N * (4 * N + 290) :=
  ⟨isBasis_crtPrimes N, crtPrimes_pairwise_lt N, fun _ hq => (le_of_mem_crtPrimes hq).2,
    (length_crtPrimes_le N).trans (crtBound_le N), two_pow_lt_crtMod N,
    (crtMod_le_two_pow_mul N).trans (Nat.mul_le_mul_left _ (crtBound_le N))⟩

@[blueprint "lem:arith-crt-basis-mB"
  (statement := /-- \textbf{The basis of the iterated product of $m$ factors of $B$ bits.}
    The standard basis for $N=mB+1$ bits consists of pairwise distinct primes
    $q_j\le4mB+294$, has $t\le4mB+294$ members, and its modulus satisfies
    $2^{mB+1}<Q\le2^{mB+1}(4mB+294)$. -/)]
theorem crtPrimes_spec_mul (m B : ℕ) :
    IsBasis (crtPrimes (m * B + 1)) ∧
      (∀ q ∈ crtPrimes (m * B + 1), q ≤ 4 * m * B + 294) ∧
      (crtPrimes (m * B + 1)).length ≤ 4 * m * B + 294 ∧
      2 ^ (m * B + 1) < (crtPrimes (m * B + 1)).prod ∧
      (crtPrimes (m * B + 1)).prod ≤ 2 ^ (m * B + 1) * (4 * m * B + 294) := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := crtPrimes_spec (m * B + 1)
  have e : 4 * (m * B + 1) + 290 = 4 * m * B + 294 := by ring
  rw [e] at h3 h4 h6
  exact ⟨h1, h3, h4, h5, h6⟩

/-! ### Generators, exponential and logarithm tables -/

@[blueprint "aux:arithimpl-crt-exists-primroot"
  (statement := /-- For every prime $q$ there is a primitive root modulo $q$: the group
    $(\mathbb Z/q)^\times$ is cyclic of order $q-1$, and a generator, taken as a number
    $0<g<q$, has the powers $g^0,\dots,g^{q-2}$ running through all nonzero residues. -/)]
theorem exists_isPrimRoot {q : ℕ} (hq : q.Prime) : ∃ g, IsPrimRoot q g := by
  have : Fact q.Prime := ⟨hq⟩
  /-- Step 1: a generator $g$ of the cyclic group $(\mathbb Z/q)^\times$; its order is
  $q-1$. -/
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hg0 : (g : ZMod q) ≠ 0 := g.ne_zero
  refine ⟨(g : ZMod q).val, ?_, ZMod.val_lt _, ?_⟩
  · exact Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
  · /-- Step 2: every nonzero residue $r$ is a unit, hence $g^k$ for some $k$ below the
    order; pass from $\mathbb Z/q$ to representatives. -/
    intro r hrq hr0
    have hr : (r : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hr0 hrq
    have hmem := hg (Units.mk0 (r : ZMod q) hr)
    classical
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hmem
    obtain ⟨k, hk, hgk⟩ := hmem
    rw [Finset.mem_range, hord] at hk
    refine ⟨k, hk, ?_⟩
    have h1 : (((g : ZMod q).val ^ k : ℕ) : ZMod q) = (r : ZMod q) := by
      rw [Nat.cast_pow, ZMod.natCast_zmod_val]
      have := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hgk
      simpa using this
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ q).mp h1
    rwa [Nat.mod_eq_of_lt hrq] at h2

@[blueprint "lem:arith-crt-primroot"
  (statement := /-- \textbf{Generators.} For every prime $q$ the generator $g_q$ found by the
    search is a primitive root modulo $q$: $0<g_q<q$ and every $r$ with $0<r<q$ is
    $g_q^k\bmod q$ for some $k<q-1$. -/)]
theorem isPrimRoot_primRoot {q : ℕ} (hq : q.Prime) : IsPrimRoot q (primRoot q) := by
  obtain ⟨g, hg⟩ := exists_isPrimRoot hq
  unfold primRoot
  have hsome : ((List.range q).find? fun g => decide (IsPrimRoot q g)).isSome := by
    rw [List.find?_isSome]
    exact ⟨g, List.mem_range.mpr hg.2.1, by simpa using hg⟩
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hsome
  rw [hg', Option.getD_some]
  simpa using List.find?_some hg'

@[blueprint "aux:arithimpl-crt-primroot-coprime"
  (statement := /-- For a prime $q$, the generator $g_q$ is coprime to $q$. -/)]
theorem coprime_primRoot {q : ℕ} (hq : q.Prime) : Nat.Coprime (primRoot q) q := by
  obtain ⟨h0, hlt, -⟩ := isPrimRoot_primRoot hq
  exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr (Nat.not_dvd_of_pos_of_lt h0 hlt)).symm

@[blueprint "aux:arithimpl-crt-exptab-lt"
  (statement := /-- $\exp_q(k)<q$ for $q\ge1$. -/)]
theorem expTab_lt {q : ℕ} (hq : 0 < q) (k : ℕ) : expTab q k < q := Nat.mod_lt _ hq

@[blueprint "aux:arithimpl-crt-exptab-pos"
  (statement := /-- For a prime $q$, $\exp_q(k)\ne0$ for every $k$. -/)]
theorem expTab_pos {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < expTab q k := by
  obtain ⟨h0, hlt, -⟩ := isPrimRoot_primRoot hq
  rw [Nat.pos_iff_ne_zero]
  intro h
  exact Nat.not_dvd_of_pos_of_lt h0 hlt (hq.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))

@[blueprint "aux:arithimpl-crt-exptab-zero"
  (statement := /-- $\exp_q(0)=1$ for $q\ge2$. -/)]
theorem expTab_zero {q : ℕ} (hq : 2 ≤ q) : expTab q 0 = 1 := by
  unfold expTab
  rw [pow_zero, Nat.mod_eq_of_lt hq]

@[blueprint "aux:arithimpl-crt-exptab-add"
  (statement := /-- $\exp_q(a+b)=\exp_q(a)\cdot\exp_q(b)\bmod q$. -/)]
theorem expTab_add (q a b : ℕ) : expTab q (a + b) = expTab q a * expTab q b % q := by
  unfold expTab
  rw [pow_add, Nat.mul_mod]

@[blueprint "aux:arithimpl-crt-exptab-pred"
  (statement := /-- \textbf{Fermat.} For a prime $q$, $\exp_q(q-1)=g_q^{q-1}\bmod q=1$. -/)]
theorem expTab_pred {q : ℕ} (hq : q.Prime) : expTab q (q - 1) = 1 := by
  have h := Nat.ModEq.pow_totient (coprime_primRoot hq)
  rw [Nat.totient_prime hq] at h
  unfold expTab
  rw [h, Nat.mod_eq_of_lt hq.one_lt]

@[blueprint "lem:arith-crt-exptab-mod"
  (statement := /-- \textbf{Exponents count modulo $q-1$.} For a prime $q$ and every $a$,
    $\exp_q(a\bmod(q-1))=\exp_q(a)$. -/)]
theorem expTab_mod {q : ℕ} (hq : q.Prime) (a : ℕ) : expTab q (a % (q - 1)) = expTab q a := by
  have hF := expTab_pred hq
  unfold expTab at hF ⊢
  conv_rhs =>
    rw [← Nat.div_add_mod a (q - 1), pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hF, one_pow,
      Nat.mod_eq_of_lt hq.one_lt, one_mul, Nat.mod_mod]

@[blueprint "aux:arithimpl-crt-exptab-surj"
  (statement := /-- For a prime $q$, every $r$ with $0<r<q$ is $\exp_q(k)$ for some
    $k<q-1$. -/)]
theorem exists_expTab_eq {q r : ℕ} (hq : q.Prime) (hr0 : 0 < r) (hrq : r < q) :
    ∃ k < q - 1, expTab q k = r :=
  (isPrimRoot_primRoot hq).2.2 r hrq hr0

@[blueprint "lem:arith-crt-exptab-inj"
  (statement := /-- \textbf{The exponential table is injective.} For a prime $q$ and
    $k,k'<q-1$: if $\exp_q(k)=\exp_q(k')$ then $k=k'$. (A surjection from
    $\{0,\dots,q-2\}$ onto $\{1,\dots,q-1\}$ is injective.) -/)]
theorem expTab_injOn {q k k' : ℕ} (hq : q.Prime) (hk : k < q - 1) (hk' : k' < q - 1)
    (h : expTab q k = expTab q k') : k = k' := by
  refine Finset.inj_on_of_surj_on_of_card_le (s := Finset.range (q - 1))
    (t := Finset.Ico 1 q) (fun k _ => expTab q k) ?_ ?_ ?_
    (Finset.mem_range.mpr hk) (Finset.mem_range.mpr hk') h
  · intro a _
    exact Finset.mem_Ico.mpr ⟨expTab_pos hq a, expTab_lt hq.pos a⟩
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_Ico.mp hb
    obtain ⟨k, hk, hkb⟩ := exists_expTab_eq hq hb1 hb2
    exact ⟨k, Finset.mem_range.mpr hk, hkb⟩
  · simp

@[blueprint "aux:arithimpl-crt-dlog-eq"
  (statement := /-- Unfolding of the logarithm table in terms of the exponential table:
    $\log_q(r)$ is the first $k<q-1$ with $\exp_q(k)=r$, and $0$ if there is none. -/)]
theorem dlog_eq (q r : ℕ) :
    dlog q r = ((List.range (q - 1)).find? fun k => decide (expTab q k = r)).getD 0 := rfl

@[blueprint "aux:arithimpl-crt-exptable-eq"
  (statement := /-- The exponential table as a list is
    $(\exp_q(0),\dots,\exp_q(q-2))$; it has $q-1$ entries. -/)]
theorem expTable_eq (q : ℕ) : expTable q = (List.range (q - 1)).map (expTab q) := rfl

@[blueprint "aux:arithimpl-crt-dlog-lt"
  (statement := /-- $\log_q(r)<q-1$, i.e. $\log_q(r)\le q-2$, for every $q\ge2$ and every
    $r$. -/)]
theorem dlog_lt {q : ℕ} (hq : 2 ≤ q) (r : ℕ) : dlog q r < q - 1 := by
  rw [dlog_eq]
  cases h : (List.range (q - 1)).find? fun k => decide (expTab q k = r) with
  | none => simp only [Option.getD_none]; omega
  | some k => simpa using List.mem_range.mp (List.mem_of_find?_eq_some h)

@[blueprint "lem:arith-crt-exptab-dlog"
  (statement := /-- \textbf{The logarithm table is correct.} For a prime $q$ and $0<r<q$:
    $\exp_q(\log_q(r))=r$. -/)]
theorem expTab_dlog {q r : ℕ} (hq : q.Prime) (hr0 : 0 < r) (hrq : r < q) :
    expTab q (dlog q r) = r := by
  obtain ⟨k, hk, hkr⟩ := exists_expTab_eq hq hr0 hrq
  rw [dlog_eq]
  have hsome : ((List.range (q - 1)).find? fun k => decide (expTab q k = r)).isSome := by
    rw [List.find?_isSome]
    exact ⟨k, List.mem_range.mpr hk, by simpa using hkr⟩
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hsome
  rw [hk', Option.getD_some]
  simpa using List.find?_some hk'

@[blueprint "lem:arith-crt-dlog-exptab"
  (statement := /-- For a prime $q$ and $k<q-1$: $\log_q(\exp_q(k))=k$. -/)]
theorem dlog_expTab {q k : ℕ} (hq : q.Prime) (hk : k < q - 1) : dlog q (expTab q k) = k :=
  expTab_injOn hq (dlog_lt hq.two_le _) hk
    (expTab_dlog hq (expTab_pos hq k) (expTab_lt hq.pos k))

@[blueprint "aux:arithimpl-crt-dlog-inj"
  (statement := /-- \textbf{The logarithm table is injective.} For a prime $q$ and
    $0<r,s<q$: if $\log_q(r)=\log_q(s)$ then $r=s$. -/)]
theorem dlog_injOn {q r s : ℕ} (hq : q.Prime) (hr0 : 0 < r) (hrq : r < q) (hs0 : 0 < s)
    (hsq : s < q) (h : dlog q r = dlog q s) : r = s := by
  rw [← expTab_dlog hq hr0 hrq, ← expTab_dlog hq hs0 hsq, h]

@[blueprint "aux:arithimpl-crt-dlog-one"
  (statement := /-- For a prime $q$, $\log_q(1)=0$. -/)]
theorem dlog_one {q : ℕ} (hq : q.Prime) : dlog q 1 = 0 := by
  have h := dlog_expTab hq (k := 0) (by have := hq.two_le; omega)
  rwa [expTab_zero hq.two_le] at h

@[blueprint "lem:arith-crt-dlog-mul"
  (statement := /-- \textbf{Logarithms turn products into sums.} For a prime $q$ and
    $0<r,s<q$: $\log_q(rs\bmod q)=(\log_q(r)+\log_q(s))\bmod(q-1)$. -/)]
theorem dlog_mul {q r s : ℕ} (hq : q.Prime) (hr0 : 0 < r) (hrq : r < q) (hs0 : 0 < s)
    (hsq : s < q) : dlog q (r * s % q) = (dlog q r + dlog q s) % (q - 1) := by
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have hrs0 : 0 < r * s % q := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    rcases (hq.dvd_mul).mp (Nat.dvd_of_mod_eq_zero h) with h | h
    · exact Nat.not_dvd_of_pos_of_lt hr0 hrq h
    · exact Nat.not_dvd_of_pos_of_lt hs0 hsq h
  apply expTab_injOn hq (dlog_lt hq.two_le _) (Nat.mod_lt _ hq1)
  rw [expTab_dlog hq hrs0 (Nat.mod_lt _ hq.pos), expTab_mod hq, expTab_add,
    expTab_dlog hq hr0 hrq, expTab_dlog hq hs0 hsq]

/-! ### The product modulo one prime -/

section OnePrime

variable {q : ℕ} {zs ws : List ℕ}

@[blueprint "aux:arithimpl-crt-zero-iff"
  (statement := /-- The zero flag of $z_1,\dots,z_m$ modulo $q$ is set iff $z_i\bmod q=0$ for
    some $i$. -/)]
theorem crtZero_eq_true_iff : crtZero q zs = true ↔ ∃ z ∈ zs, z % q = 0 := by
  simp [crtZero]

@[blueprint "aux:arithimpl-crt-zero-false-iff"
  (statement := /-- The zero flag of $z_1,\dots,z_m$ modulo $q$ is not set iff
    $z_i\bmod q\ne0$ for all $i$. -/)]
theorem crtZero_eq_false_iff : crtZero q zs = false ↔ ∀ z ∈ zs, z % q ≠ 0 := by
  simp [crtZero]

@[blueprint "aux:arithimpl-crt-zero-nil"
  (statement := /-- The zero flag of the empty list is not set. -/)]
theorem crtZero_nil (q : ℕ) : crtZero q [] = false := rfl

@[blueprint "aux:arithimpl-crt-zero-cons"
  (statement := /-- The zero flag of $z,z_1,\dots,z_m$ is the disjunction of
    ``$z\bmod q=0$'' and the zero flag of $z_1,\dots,z_m$. -/)]
theorem crtZero_cons (q z : ℕ) (zs : List ℕ) :
    crtZero q (z :: zs) = (decide (z % q = 0) || crtZero q zs) := by
  simp [crtZero]

@[blueprint "aux:arithimpl-crt-zero-singleton"
  (statement := /-- The zero flag of the one-element list $w$ is ``$w\bmod q=0$''. -/)]
theorem crtZero_singleton (q w : ℕ) : crtZero q [w] = decide (w % q = 0) := by
  simp [crtZero]

@[blueprint "aux:arithimpl-crt-zero-append"
  (statement := /-- The zero flag of a concatenation is the disjunction of the zero flags of
    the two parts. -/)]
theorem crtZero_append (q : ℕ) (zs ws : List ℕ) :
    crtZero q (zs ++ ws) = (crtZero q zs || crtZero q ws) := by
  simp [crtZero]

@[blueprint "aux:arithimpl-crt-zero-perm"
  (statement := /-- The zero flag is invariant under permutations of the factors. -/)]
theorem crtZero_perm (q : ℕ) (h : zs.Perm ws) : crtZero q zs = crtZero q ws := h.any_eq

@[blueprint "aux:arithimpl-crt-zero-dvd"
  (statement := /-- For a prime $q$, the zero flag of $z_1,\dots,z_m$ modulo $q$ is set iff
    $q\mid z_1\cdots z_m$. -/)]
theorem crtZero_eq_true_iff_dvd (hq : q.Prime) : crtZero q zs = true ↔ q ∣ zs.prod := by
  rw [crtZero_eq_true_iff, Prime.dvd_prod_iff hq.prime]
  simp [Nat.dvd_iff_mod_eq_zero]

@[blueprint "aux:arithimpl-crt-logsum-nil"
  (statement := /-- The logarithm sum of the empty list is $0$. -/)]
theorem crtLogSum_nil (q : ℕ) : crtLogSum q [] = 0 := rfl

@[blueprint "aux:arithimpl-crt-logsum-cons"
  (statement := /-- $L_q(z,z_1,\dots,z_m)=\log_q(z\bmod q)+L_q(z_1,\dots,z_m)$. -/)]
theorem crtLogSum_cons (q z : ℕ) (zs : List ℕ) :
    crtLogSum q (z :: zs) = dlog q (z % q) + crtLogSum q zs := by
  simp [crtLogSum]

@[blueprint "aux:arithimpl-crt-logsum-append"
  (statement := /-- The logarithm sum of a concatenation is the sum of the logarithm sums of
    the two parts. -/)]
theorem crtLogSum_append (q : ℕ) (zs ws : List ℕ) :
    crtLogSum q (zs ++ ws) = crtLogSum q zs + crtLogSum q ws := by
  simp [crtLogSum]

@[blueprint "aux:arithimpl-crt-logsum-perm"
  (statement := /-- The logarithm sum is invariant under permutations of the factors. -/)]
theorem crtLogSum_perm (q : ℕ) (h : zs.Perm ws) : crtLogSum q zs = crtLogSum q ws :=
  (h.map _).sum_eq

@[blueprint "lem:arith-crt-logsum-le"
  (statement := /-- \textbf{Size of the logarithm sum.} For $q\ge2$ and $m$ factors,
    $L_q\le m(q-2)$. -/)]
theorem crtLogSum_le (hq : 2 ≤ q) (zs : List ℕ) : crtLogSum q zs ≤ zs.length * (q - 2) := by
  induction zs with
  | nil => simp [crtLogSum]
  | cons z zs ih =>
    rw [crtLogSum_cons, List.length_cons, Nat.succ_mul]
    have := dlog_lt hq (z % q)
    omega

@[blueprint "aux:arithimpl-crt-res-lt"
  (statement := /-- The computed residue satisfies $r_q<q$ (for $q\ge1$). -/)]
theorem crtRes_lt (hq : 0 < q) (zs : List ℕ) : crtRes q zs < q := by
  unfold crtRes
  split_ifs
  exacts [hq, expTab_lt hq _]

@[blueprint "aux:arithimpl-crt-exptab-logsum"
  (statement := /-- For a prime $q$ and factors $z_1,\dots,z_m$ none of which is divisible by
    $q$: $\exp_q(L_q)=(z_1\cdots z_m)\bmod q$. (Induction on $m$ with
    $\exp_q(a+b)=\exp_q(a)\exp_q(b)\bmod q$ and $\exp_q(\log_q(r))=r$.) -/)]
theorem expTab_crtLogSum (hq : q.Prime) (h : crtZero q zs = false) :
    expTab q (crtLogSum q zs) = zs.prod % q := by
  induction zs with
  | nil => simp [crtLogSum, expTab_zero hq.two_le, Nat.mod_eq_of_lt hq.one_lt]
  | cons z zs ih =>
    rw [crtZero_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    obtain ⟨hz, hzs⟩ := h
    rw [crtLogSum_cons, expTab_add, ih hzs,
      expTab_dlog hq (Nat.pos_of_ne_zero hz) (Nat.mod_lt _ hq.pos), List.prod_cons,
      ← Nat.mul_mod]

@[blueprint "lem:arith-crt-res"
  (statement := /-- \textbf{The computed residue is the residue of the product.} For a prime
    $q$ and arbitrary factors $z_1,\dots,z_m$: $r_q=(z_1\cdots z_m)\bmod q$. (If the zero flag
    is set, $q$ divides the product; otherwise use Lemma `aux:arithimpl-crt-exptab-logsum` and
    $\exp_q(a\bmod(q-1))=\exp_q(a)$.) -/)]
theorem crtRes_eq (hq : q.Prime) (zs : List ℕ) : crtRes q zs = zs.prod % q := by
  unfold crtRes
  cases h : crtZero q zs with
  | true =>
    /-- Case 1: the zero flag is set. Then $q$ divides a factor, hence the product, and both
    sides are $0$. -/
    simp only [ite_true]
    exact (Nat.mod_eq_zero_of_dvd ((crtZero_eq_true_iff_dvd hq).mp h)).symm
  | false =>
    /-- Case 2: the zero flag is not set. Then
    $\exp_q(L_q\bmod(q-1))=\exp_q(L_q)=(z_1\cdots z_m)\bmod q$. -/
    simp only [Bool.false_eq_true, ite_false]
    rw [expTab_mod hq, expTab_crtLogSum hq h]

@[blueprint "lem:arith-crt-res-zero"
  (statement := /-- For a prime $q$: the computed residue $r_q$ is $0$ iff the zero flag
    modulo $q$ is set. -/)]
theorem crtRes_eq_zero_iff (hq : q.Prime) : crtRes q zs = 0 ↔ crtZero q zs = true := by
  rw [crtRes_eq hq, crtZero_eq_true_iff_dvd hq, Nat.dvd_iff_mod_eq_zero]

@[blueprint "lem:arith-crt-dlog-res"
  (statement := /-- For a prime $q$, if the zero flag of $z_1,\dots,z_m$ modulo $q$ is not
    set then $\log_q(r_q)=L_q\bmod(q-1)$: the logarithm of the computed residue is the reduced
    logarithm sum. -/)]
theorem dlog_crtRes (hq : q.Prime) (h : crtZero q zs = false) :
    dlog q (crtRes q zs) = crtLogSum q zs % (q - 1) := by
  unfold crtRes
  rw [h]
  simp only [Bool.false_eq_true, ite_false]
  exact dlog_expTab hq (Nat.mod_lt _ (by have := hq.two_le; omega))

@[blueprint "lem:arith-crt-zero-group"
  (statement := /-- \textbf{Grouping, zero flag.} Let $q$ be a prime and $w$ a number with
    $w\bmod q=r_q(w_1,\dots,w_n)$. Then the zero flag of $z_1,\dots,z_m,w$ equals the zero
    flag of $z_1,\dots,z_m,w_1,\dots,w_n$. -/)]
theorem crtZero_group (hq : q.Prime) (zs : List ℕ) {w : ℕ} (hw : w % q = crtRes q ws) :
    crtZero q (zs ++ [w]) = crtZero q (zs ++ ws) := by
  rw [crtZero_append, crtZero_append, crtZero_singleton, hw]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, crtRes_eq_zero_iff hq]

@[blueprint "lem:arith-crt-logsum-group"
  (statement := /-- \textbf{Grouping, logarithm sum.} Let $q$ be a prime and $w$ a number
    with $w\bmod q=r_q(w_1,\dots,w_n)$, and suppose that the zero flag of $w_1,\dots,w_n$ is
    not set. Then
    $L_q(z_1,\dots,z_m,w)\equiv L_q(z_1,\dots,z_m,w_1,\dots,w_n)\pmod{q-1}$. -/)]
theorem crtLogSum_group (hq : q.Prime) (zs : List ℕ) {w : ℕ} (hw : w % q = crtRes q ws)
    (h : crtZero q ws = false) :
    crtLogSum q (zs ++ [w]) % (q - 1) = crtLogSum q (zs ++ ws) % (q - 1) := by
  rw [crtLogSum_append, crtLogSum_append]
  have h1 : crtLogSum q [w] = crtLogSum q ws % (q - 1) := by
    simp [crtLogSum, hw, dlog_crtRes hq h]
  rw [h1, Nat.add_mod_mod]

@[blueprint "lem:arith-crt-res-group"
  (statement := /-- \textbf{Grouping, residues.} Let $q$ be a prime and $w$ a number with
    $w\bmod q=r_q(w_1,\dots,w_n)$. Then
    $r_q(z_1,\dots,z_m,w)=r_q(z_1,\dots,z_m,w_1,\dots,w_n)$. (From the two preceding lemmas:
    the flags agree, and if they are not set the reduced logarithm sums agree.) -/)]
theorem crtRes_group (hq : q.Prime) (zs : List ℕ) {w : ℕ} (hw : w % q = crtRes q ws) :
    crtRes q (zs ++ [w]) = crtRes q (zs ++ ws) := by
  unfold crtRes
  rw [crtZero_group hq zs hw]
  split_ifs with hz
  · rfl
  · have hws : crtZero q ws = false := by
      rw [crtZero_append, Bool.or_eq_true, not_or] at hz
      simpa using hz.2
    rw [crtLogSum_group hq zs hw hws]

@[blueprint "aux:arithimpl-crt-res-nil"
  (statement := /-- For $q\ge2$, the computed residue of the empty list is $1$. -/)]
theorem crtRes_nil (hq : 2 ≤ q) : crtRes q [] = 1 := by
  simp [crtRes, crtZero, crtLogSum, expTab_zero hq]

@[blueprint "lem:arith-crt-res-singleton"
  (statement := /-- For a prime $q$: $r_q(z)=z\bmod q$. -/)]
theorem crtRes_singleton (hq : q.Prime) (z : ℕ) : crtRes q [z] = z % q := by
  rw [crtRes_eq hq, List.prod_singleton]

@[blueprint "lem:arith-crt-res-pair"
  (statement := /-- For a prime $q$: $r_q(z,w)=zw\bmod q$. -/)]
theorem crtRes_pair (hq : q.Prime) (z w : ℕ) : crtRes q [z, w] = z * w % q := by
  rw [crtRes_eq hq]; simp

@[blueprint "lem:arith-crt-res-append"
  (statement := /-- \textbf{Multiplicativity of the residues.} For a prime $q$:
    $r_q(z_1,\dots,z_m,w_1,\dots,w_n)=r_q(z_1,\dots,z_m)\cdot r_q(w_1,\dots,w_n)\bmod q$. -/)]
theorem crtRes_append (hq : q.Prime) (zs ws : List ℕ) :
    crtRes q (zs ++ ws) = crtRes q zs * crtRes q ws % q := by
  simp only [crtRes_eq hq, List.prod_append]
  exact Nat.mul_mod _ _ _

@[blueprint "aux:arithimpl-crt-res-perm"
  (statement := /-- The computed residue is invariant under permutations of the factors (for
    every $q$). -/)]
theorem crtRes_perm (q : ℕ) (h : zs.Perm ws) : crtRes q zs = crtRes q ws := by
  unfold crtRes
  rw [crtZero_perm q h, crtLogSum_perm q h]

@[blueprint "aux:arithimpl-crt-res-congr"
  (statement := /-- The computed residue modulo $q$ depends only on the residues of the
    factors modulo $q$: if $(z_i\bmod q)_i=(w_i\bmod q)_i$ as lists, then
    $r_q(z_1,\dots,z_m)=r_q(w_1,\dots,w_m)$ (for every $q$). -/)]
theorem crtRes_congr (q : ℕ) (h : zs.map (· % q) = ws.map (· % q)) :
    crtRes q zs = crtRes q ws := by
  have hz : crtZero q zs = crtZero q ws := by
    have := congrArg (fun l : List ℕ => l.any fun r => decide (r = 0)) h
    simpa [crtZero, List.any_map, Function.comp_def] using this
  have hl : crtLogSum q zs = crtLogSum q ws := by
    have := congrArg (fun l : List ℕ => (l.map (dlog q)).sum) h
    simpa [crtLogSum, List.map_map, Function.comp_def] using this
  unfold crtRes
  rw [hz, hl]

end OnePrime

/-! ### Coefficients and reconstruction -/

section Recon

variable {qs : List ℕ} {q q' : ℕ}

@[blueprint "aux:arithimpl-crt-basis-pos"
  (statement := /-- The product $Q$ of a basis is positive. -/)]
theorem IsBasis.prod_pos (h : IsBasis qs) : 0 < qs.prod :=
  List.prod_pos fun q hq => (h.prime q hq).pos

@[blueprint "aux:arithimpl-crt-basis-div"
  (statement := /-- For a prime $q$ of a basis with product $Q$, $Q/q$ is the product of the
    other primes of the basis. -/)]
theorem IsBasis.div_eq (h : IsBasis qs) (hq : q ∈ qs) : qs.prod / q = (qs.erase q).prod := by
  rw [← List.prod_erase hq]
  exact Nat.mul_div_cancel_left _ (h.prime q hq).pos

@[blueprint "aux:arithimpl-crt-basis-coprime-div"
  (statement := /-- For a prime $q$ of a basis with product $Q$, $Q/q$ is coprime to $q$. -/)]
theorem IsBasis.coprime_div (h : IsBasis qs) (hq : q ∈ qs) : Nat.Coprime (qs.prod / q) q := by
  rw [h.div_eq hq, Nat.coprime_comm, Nat.coprime_list_prod_right_iff]
  intro p hp
  have hp' := (h.nodup.mem_erase_iff).mp hp
  exact (Nat.coprime_primes (h.prime q hq) (h.prime p hp'.2)).mpr (Ne.symm hp'.1)

@[blueprint "aux:arithimpl-crt-basis-dvd-div"
  (statement := /-- For distinct primes $q,q'$ of a basis with product $Q$:
    $q'\mid Q/q$. -/)]
theorem IsBasis.dvd_div (h : IsBasis qs) (hq : q ∈ qs) (hq' : q' ∈ qs) (hne : q' ≠ q) :
    q' ∣ qs.prod / q := by
  rw [h.div_eq hq]
  exact List.dvd_prod ((h.nodup.mem_erase_iff).mpr ⟨hne, hq'⟩)

@[blueprint "aux:arithimpl-crt-basis-coprime"
  (statement := /-- The members of a basis are pairwise coprime. -/)]
theorem IsBasis.pairwise_coprime (h : IsBasis qs) : qs.Pairwise Nat.Coprime :=
  h.nodup.pairwise_of_forall_ne fun a ha b hb hab =>
    (Nat.coprime_primes (h.prime a ha) (h.prime b hb)).mpr hab

@[blueprint "lem:arith-crt-coeff-self"
  (statement := /-- For a prime $q$ of a basis: $u_q\equiv1\pmod q$, i.e. $u_q\bmod q=1$.
    (Fermat: $M_q\cdot M_q^{q-2}=M_q^{q-1}\equiv1$ for $M_q=Q/q$ coprime to $q$.) -/)]
theorem crtCoeff_mod_self (h : IsBasis qs) (hq : q ∈ qs) : crtCoeff qs q % q = 1 := by
  have hqp := h.prime q hq
  have hF := Nat.ModEq.pow_totient (h.coprime_div hq)
  rw [Nat.totient_prime hqp] at hF
  unfold crtCoeff
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
  have h1 : q - 2 + 1 = q - 1 := by have := hqp.two_le; omega
  rw [h1, hF, Nat.mod_eq_of_lt hqp.one_lt]

@[blueprint "lem:arith-crt-coeff-other"
  (statement := /-- For distinct primes $q,q'$ of a basis: $u_q\equiv0\pmod{q'}$. -/)]
theorem crtCoeff_mod_of_ne (h : IsBasis qs) (hq : q ∈ qs) (hq' : q' ∈ qs) (hne : q' ≠ q) :
    crtCoeff qs q % q' = 0 :=
  Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (h.dvd_div hq hq' hne) _)

@[blueprint "lem:arith-crt-coeff-lt"
  (statement := /-- For a prime $q$ of a basis with product $Q$: $u_q<Q$
    (indeed $u_q\le(Q/q)(q-1)$). -/)]
theorem crtCoeff_lt (h : IsBasis qs) (hq : q ∈ qs) : crtCoeff qs q < qs.prod := by
  have hqp := h.prime q hq
  have hM : 0 < qs.prod / q :=
    Nat.div_pos (Nat.le_of_dvd h.prod_pos (List.dvd_prod hq)) hqp.pos
  calc crtCoeff qs q < qs.prod / q * q :=
        (Nat.mul_lt_mul_left hM).mpr (Nat.mod_lt _ hqp.pos)
    _ = qs.prod := Nat.div_mul_cancel (List.dvd_prod hq)

@[blueprint "aux:arithimpl-crt-coeff-mul-lt"
  (statement := /-- For a prime $q$ of a basis with product $Q$ and $k<q$: the unreduced
    multiple satisfies $u_q\cdot k<Qq$. -/)]
theorem crtCoeff_mul_lt (h : IsBasis qs) (hq : q ∈ qs) {k : ℕ} (hk : k < q) :
    crtCoeff qs q * k < qs.prod * q :=
  Nat.mul_lt_mul'' (crtCoeff_lt h hq) hk

@[blueprint "aux:arithimpl-crt-coeff-mul-self"
  (statement := /-- For a prime $q$ of a basis with product $Q$: $Q\mid u_q\cdot q$. -/)]
theorem dvd_crtCoeff_mul (hq : q ∈ qs) : qs.prod ∣ crtCoeff qs q * q := by
  unfold crtCoeff
  rw [mul_right_comm, Nat.div_mul_cancel (List.dvd_prod hq)]
  exact Nat.dvd_mul_right _ _

@[blueprint "aux:arithimpl-crt-mul-lt"
  (statement := /-- The multiples satisfy $w_q(k)<Q$ (for $Q\ge1$). -/)]
theorem crtMul_lt (hQ : 0 < qs.prod) (q k : ℕ) : crtMul qs q k < qs.prod := Nat.mod_lt _ hQ

@[blueprint "aux:arithimpl-crt-mul-zero"
  (statement := /-- $w_q(0)=0$. -/)]
theorem crtMul_zero (qs : List ℕ) (q : ℕ) : crtMul qs q 0 = 0 := by simp [crtMul]

@[blueprint "lem:arith-crt-mul-self"
  (statement := /-- For a prime $q$ of a basis: $w_q(k)\equiv k\pmod q$. -/)]
theorem crtMul_mod_self (h : IsBasis qs) (hq : q ∈ qs) (k : ℕ) : crtMul qs q k % q = k % q := by
  unfold crtMul
  rw [Nat.mod_mod_of_dvd _ (List.dvd_prod hq), Nat.mul_mod, crtCoeff_mod_self h hq, one_mul,
    Nat.mod_mod]

@[blueprint "lem:arith-crt-mul-other"
  (statement := /-- For distinct primes $q,q'$ of a basis: $w_q(k)\equiv0\pmod{q'}$. -/)]
theorem crtMul_mod_of_ne (h : IsBasis qs) (hq : q ∈ qs) (hq' : q' ∈ qs) (hne : q' ≠ q)
    (k : ℕ) : crtMul qs q k % q' = 0 := by
  unfold crtMul
  rw [Nat.mod_mod_of_dvd _ (List.dvd_prod hq'), Nat.mul_mod, crtCoeff_mod_of_ne h hq hq' hne,
    zero_mul, Nat.zero_mod]

@[blueprint "aux:arithimpl-crt-mul-mod"
  (statement := /-- For a prime $q$ of a basis: $w_q(k\bmod q)=w_q(k)$. -/)]
theorem crtMul_mod (hq : q ∈ qs) (k : ℕ) : crtMul qs q (k % q) = crtMul qs q k := by
  unfold crtMul
  conv_rhs =>
    rw [← Nat.div_add_mod k q, mul_add, ← mul_assoc, Nat.add_mod, Nat.mul_mod,
      Nat.mod_eq_zero_of_dvd (dvd_crtCoeff_mul hq), zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod]

@[blueprint "lem:arith-crt-mul-add"
  (statement := /-- \textbf{Additivity of the multiples.} For a prime $q$ of a basis with
    product $Q$ and all $a,b$: $w_q((a+b)\bmod q)=(w_q(a)+w_q(b))\bmod Q$. -/)]
theorem crtMul_add (hq : q ∈ qs) (a b : ℕ) :
    crtMul qs q ((a + b) % q) = (crtMul qs q a + crtMul qs q b) % qs.prod := by
  rw [crtMul_mod hq]
  unfold crtMul
  rw [mul_add, Nat.add_mod]

@[blueprint "lem:arith-crt-sumof-le"
  (statement := /-- \textbf{Size of the reconstruction sum.} For a basis of $t$ primes with
    product $Q\ge1$ and every residue vector: $R\le t(Q-1)$; in particular $R<tQ$ and
    $\lfloor R/Q\rfloor<t$ when $t\ge1$. -/)]
theorem crtSumOf_le (hQ : 0 < qs.prod) (r : ℕ → ℕ) :
    crtSumOf qs r ≤ qs.length * (qs.prod - 1) := by
  unfold crtSumOf
  have h := List.sum_le_length_nsmul (qs.map fun q => crtMul qs q (r q)) (qs.prod - 1) (by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
    have := crtMul_lt hQ q (r q)
    omega)
  simpa using h

@[blueprint "lem:arith-crt-sumof-div"
  (statement := /-- For a basis of $t$ primes with product $Q\ge1$: the quotient of the
    reconstruction sum satisfies $\lfloor R/Q\rfloor\le t-1$. (So the reduction modulo $Q$
    subtracts one of the $t$ hardwired multiples $0,Q,\dots,(t-1)Q$.) -/)]
theorem crtSumOf_div_le (hQ : 0 < qs.prod) (r : ℕ → ℕ) :
    crtSumOf qs r / qs.prod ≤ qs.length - 1 := by
  rcases Nat.eq_zero_or_pos qs.length with h0 | hpos
  · have : qs = [] := List.length_eq_zero_iff.mp h0
    subst this
    simp [crtSumOf]
  · have h1 := crtSumOf_le hQ r
    have h2 : qs.length * (qs.prod - 1) < qs.prod * qs.length := by
      rw [Nat.mul_comm qs.prod]
      exact (Nat.mul_lt_mul_left hpos).mpr (by omega)
    have h3 : crtSumOf qs r / qs.prod < qs.length :=
      Nat.div_lt_of_lt_mul (lt_of_le_of_lt h1 h2)
    omega

@[blueprint "aux:arithimpl-crt-mod-eq-sub"
  (statement := /-- If $iQ\le R<(i+1)Q$ then $R\bmod Q=R-iQ$. (The form in which the
    formulas reduce modulo the hardwired $Q$.) -/)]
theorem mod_eq_sub_of_le_of_lt {R Q i : ℕ} (h1 : i * Q ≤ R) (h2 : R < (i + 1) * Q) :
    R % Q = R - i * Q := by
  have hdiv : R / Q = i := Nat.div_eq_of_lt_le h1 h2
  have h := Nat.div_add_mod R Q
  rw [hdiv, Nat.mul_comm] at h
  omega

@[blueprint "lem:arith-crt-sumof-mod"
  (statement := /-- For a prime $q$ of a basis and every residue vector $r$: the
    reconstruction sum satisfies $R\equiv r_q\pmod q$. (Modulo $q$, the summand of $q$ is
    $r_q$ and all other summands vanish.) -/)]
theorem crtSumOf_mod (h : IsBasis qs) (hq : q ∈ qs) (r : ℕ → ℕ) :
    crtSumOf qs r % q = r q % q := by
  unfold crtSumOf
  /-- Step 1: reduce every summand modulo $q$: the summand of a prime $p$ of the basis becomes
  $r_q\bmod q$ for $p=q$ and $0$ for $p\ne q$. -/
  rw [List.sum_nat_mod, List.map_map]
  have hcongr : qs.map ((· % q) ∘ fun p => crtMul qs p (r p))
      = qs.map fun p => if p = q then r q % q else 0 := by
    apply List.map_congr_left
    intro p hp
    by_cases hpq : p = q
    · subst hpq; simp [crtMul_mod_self h hp]
    · simp [hpq, crtMul_mod_of_ne h hp hq (Ne.symm hpq)]
  /-- Step 2: $q$ occurs exactly once in the basis, so the sum is $r_q\bmod q$. -/
  rw [hcongr, List.sum_map_eq_nsmul_single q _ (by intro p hp _; simp [hp]),
    List.count_eq_one_of_mem h.nodup hq]
  simp

@[blueprint "aux:arithimpl-crt-recon-lt"
  (statement := /-- The reconstruction is below $Q$ (for $Q\ge1$). -/)]
theorem crtRecon_lt (hQ : 0 < qs.prod) (r : ℕ → ℕ) : crtRecon qs r < qs.prod :=
  Nat.mod_lt _ hQ

@[blueprint "lem:arith-crt-recon-mod"
  (statement := /-- \textbf{Residues of the reconstruction.} For a prime $q$ of a basis and
    every residue vector $r$: the reconstruction $R\bmod Q$ is congruent to $r_q$ modulo
    $q$. -/)]
theorem crtRecon_mod (h : IsBasis qs) (hq : q ∈ qs) (r : ℕ → ℕ) :
    crtRecon qs r % q = r q % q := by
  unfold crtRecon
  rw [Nat.mod_mod_of_dvd _ (List.dvd_prod hq), crtSumOf_mod h hq]

@[blueprint "aux:arithimpl-crt-mod-prod-eq"
  (statement := /-- \textbf{Chinese remainder theorem.} For a basis with product $Q$: if
    $x\equiv y\pmod q$ for every prime $q$ of the basis, then $x\equiv y\pmod Q$. -/)]
theorem mod_prod_eq_of_forall (h : IsBasis qs) {x y : ℕ} (hxy : ∀ q ∈ qs, x % q = y % q) :
    x % qs.prod = y % qs.prod :=
  (Nat.modEq_list_prod_iff h.pairwise_coprime).mpr fun _ => hxy _ (List.get_mem _ _)

@[blueprint "lem:arith-crt-unique"
  (statement := /-- \textbf{Uniqueness below $Q$.} For a basis with product $Q$ and
    $x,y<Q$: if $x\bmod q=y\bmod q$ for every prime $q$ of the basis, then $x=y$. -/)]
theorem eq_of_forall_mod_eq (h : IsBasis qs) {x y : ℕ} (hx : x < qs.prod) (hy : y < qs.prod)
    (hxy : ∀ q ∈ qs, x % q = y % q) : x = y := by
  have := mod_prod_eq_of_forall h hxy
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

@[blueprint "lem:arith-crt-recon-unique"
  (statement := /-- For a basis with product $Q$ and a residue vector $r$: the reconstruction
    is the unique $x<Q$ with $x\equiv r_q\pmod q$ for every prime $q$ of the basis. -/)]
theorem crtRecon_unique (h : IsBasis qs) {r : ℕ → ℕ} {x : ℕ} (hx : x < qs.prod)
    (hxr : ∀ q ∈ qs, x % q = r q % q) : crtRecon qs r = x :=
  eq_of_forall_mod_eq h (crtRecon_lt h.prod_pos r) hx fun q hq =>
    (crtRecon_mod h hq r).trans (hxr q hq).symm

@[blueprint "lem:arith-crt-recon-self"
  (statement := /-- \textbf{Reconstruction of a number from its residues.} For a basis with
    product $Q$ and every $w$: the reconstruction of $(w\bmod q)_q$ is $w\bmod Q$; in
    particular it is $w$ for $w<Q$. -/)]
theorem crtRecon_mod_self (h : IsBasis qs) (w : ℕ) :
    crtRecon qs (fun q => w % q) = w % qs.prod :=
  crtRecon_unique h (Nat.mod_lt _ h.prod_pos) fun q hq => by
    rw [Nat.mod_mod_of_dvd _ (List.dvd_prod hq), Nat.mod_mod]

@[blueprint "aux:arithimpl-crt-recon-congr"
  (statement := /-- For a basis: the reconstruction depends only on the residues
    $r_q\bmod q$ for the primes $q$ of the basis. -/)]
theorem crtRecon_congr (h : IsBasis qs) {r r' : ℕ → ℕ} (hrr : ∀ q ∈ qs, r q % q = r' q % q) :
    crtRecon qs r = crtRecon qs r' :=
  crtRecon_unique h (crtRecon_lt h.prod_pos r') fun q hq => by
    rw [crtRecon_mod h hq, hrr q hq]

@[blueprint "lem:arith-crt-recon-add"
  (statement := /-- \textbf{Additivity of the reconstruction.} For a basis with product $Q$
    and residue vectors $r,r'$: the reconstruction of $((r_q+r'_q)\bmod q)_q$ is the sum of
    the reconstructions of $r$ and of $r'$, reduced modulo $Q$. -/)]
theorem crtRecon_add (h : IsBasis qs) (r r' : ℕ → ℕ) :
    crtRecon qs (fun q => (r q + r' q) % q) = (crtRecon qs r + crtRecon qs r') % qs.prod :=
  crtRecon_unique h (Nat.mod_lt _ h.prod_pos) fun q hq => by
    rw [Nat.mod_mod_of_dvd _ (List.dvd_prod hq), Nat.add_mod, crtRecon_mod h hq,
      crtRecon_mod h hq, ← Nat.add_mod, Nat.mod_mod]

@[blueprint "lem:arith-crt-recon-mul"
  (statement := /-- \textbf{Multiplicativity of the reconstruction.} For a basis with product
    $Q$ and residue vectors $r,r'$: the reconstruction of $(r_qr'_q\bmod q)_q$ is the product
    of the reconstructions of $r$ and of $r'$, reduced modulo $Q$. -/)]
theorem crtRecon_mul (h : IsBasis qs) (r r' : ℕ → ℕ) :
    crtRecon qs (fun q => r q * r' q % q) = crtRecon qs r * crtRecon qs r' % qs.prod :=
  crtRecon_unique h (Nat.mod_lt _ h.prod_pos) fun q hq => by
    rw [Nat.mod_mod_of_dvd _ (List.dvd_prod hq), Nat.mul_mod, crtRecon_mod h hq,
      crtRecon_mod h hq, ← Nat.mul_mod, Nat.mod_mod]

end Recon

/-! ### The iterated product -/

section Prod

variable {qs qs' zs ws : List ℕ} {q : ℕ}

@[blueprint "aux:arithimpl-crt-prodwith-lt"
  (statement := /-- For a basis with product $Q$:
    $\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]<Q$. -/)]
theorem crtProdWith_lt (h : IsBasis qs) (zs : List ℕ) : crtProdWith qs zs < qs.prod :=
  crtRecon_lt h.prod_pos _

@[blueprint "lem:arith-crt-prodwith-mod"
  (statement := /-- \textbf{Residues of the iterated product.} For a prime $q$ of a basis:
    $\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]\bmod q=r_q(z_1,\dots,z_m)$, the computed
    residue. -/)]
theorem crtProdWith_mod (h : IsBasis qs) (hq : q ∈ qs) (zs : List ℕ) :
    crtProdWith qs zs % q = crtRes q zs := by
  unfold crtProdWith
  rw [crtRecon_mod h hq, Nat.mod_eq_of_lt (crtRes_lt (h.prime q hq).pos zs)]

@[blueprint "lem:arith-crt-prodwith"
  (statement := /-- \textbf{The iterated product over a basis.} For a basis with product $Q$
    and arbitrary factors: $\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]=(z_1\cdots z_m)\bmod Q$.
    (Both sides are below $Q$ and have the residue $(z_1\cdots z_m)\bmod q$ modulo every prime
    $q$ of the basis.) -/)]
theorem crtProdWith_eq_prod_mod (h : IsBasis qs) (zs : List ℕ) :
    crtProdWith qs zs = zs.prod % qs.prod :=
  crtRecon_unique h (Nat.mod_lt _ h.prod_pos) fun q hq => by
    rw [Nat.mod_mod_of_dvd _ (List.dvd_prod hq), crtRes_eq (h.prime q hq), Nat.mod_mod]

@[blueprint "lem:arith-crt-prodwith-exact"
  (statement := /-- For a basis with product $Q$: if $z_1\cdots z_m<Q$ then
    $\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]=z_1\cdots z_m$. -/)]
theorem crtProdWith_eq_prod (h : IsBasis qs) (hlt : zs.prod < qs.prod) :
    crtProdWith qs zs = zs.prod := by
  rw [crtProdWith_eq_prod_mod h, Nat.mod_eq_of_lt hlt]

@[blueprint "lem:arith-crt-prodwith-nil"
  (statement := /-- For a nonempty basis: $\mathrm{PROD}_{\mathbf q}[\,]=1$. -/)]
theorem crtProdWith_nil (h : IsBasis qs) (hne : qs ≠ []) : crtProdWith qs [] = 1 := by
  apply crtProdWith_eq_prod h
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil qs hne
  calc ([] : List ℕ).prod = 1 := List.prod_nil
    _ < p := (h.prime p hp).one_lt
    _ ≤ qs.prod := Nat.le_of_dvd h.prod_pos (List.dvd_prod hp)

@[blueprint "lem:arith-crt-prodwith-singleton"
  (statement := /-- For a basis with product $Q$ and $z<Q$:
    $\mathrm{PROD}_{\mathbf q}[z]=z$. -/)]
theorem crtProdWith_singleton (h : IsBasis qs) {z : ℕ} (hz : z < qs.prod) :
    crtProdWith qs [z] = z := by
  rw [crtProdWith_eq_prod_mod h, List.prod_singleton, Nat.mod_eq_of_lt hz]

@[blueprint "lem:arith-crt-prodwith-pair"
  (statement := /-- For a basis with product $Q$:
    $\mathrm{PROD}_{\mathbf q}[z,w]=zw\bmod Q$; it is $zw$ when $zw<Q$. -/)]
theorem crtProdWith_pair (h : IsBasis qs) (z w : ℕ) :
    crtProdWith qs [z, w] = z * w % qs.prod := by
  rw [crtProdWith_eq_prod_mod h]; simp

@[blueprint "lem:arith-crt-prodwith-group"
  (statement := /-- \textbf{Grouping.} For a basis and arbitrary factors:
    $$\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m,\mathrm{PROD}_{\mathbf q}[w_1,\dots,w_n]]
      =\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m,w_1,\dots,w_n].$$
    (The computed residues agree modulo every prime of the basis, by grouping at the level of
    residues.) -/)]
theorem crtProdWith_group (h : IsBasis qs) (zs ws : List ℕ) :
    crtProdWith qs (zs ++ [crtProdWith qs ws]) = crtProdWith qs (zs ++ ws) := by
  change crtRecon qs (fun q => crtRes q (zs ++ [crtProdWith qs ws]))
    = crtRecon qs fun q => crtRes q (zs ++ ws)
  apply crtRecon_congr h
  intro q hq
  rw [crtRes_group (h.prime q hq) zs (crtProdWith_mod h hq ws)]

@[blueprint "lem:arith-crt-prodwith-concat-mod"
  (statement := /-- \textbf{The recurrence modulo $Q$.} For a basis with product $Q$ and
    arbitrary factors:
    $\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m,z]
      =\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]\cdot z\bmod Q$. -/)]
theorem crtProdWith_concat_mod (h : IsBasis qs) (zs : List ℕ) (z : ℕ) :
    crtProdWith qs (zs ++ [z]) = crtProdWith qs zs * z % qs.prod := by
  rw [crtProdWith_eq_prod_mod h, crtProdWith_eq_prod_mod h, List.prod_append,
    List.prod_singleton, Nat.mod_mul_mod]

@[blueprint "lem:arith-crt-prodwith-concat"
  (statement := /-- \textbf{The recurrence inside one basis.} For a basis with product $Q$:
    if $z_1\cdots z_m\cdot z<Q$ then
    $\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m,z]
      =\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]\cdot z$, an identity of natural numbers
    (also when $z=0$ and $z_1\cdots z_m\ge Q$). -/)]
theorem crtProdWith_concat (h : IsBasis qs) {z : ℕ} (hlt : zs.prod * z < qs.prod) :
    crtProdWith qs (zs ++ [z]) = crtProdWith qs zs * z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rw [crtProdWith_concat_mod h, Nat.mul_zero, Nat.zero_mod]
  · have h1 : zs.prod < qs.prod := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hz) hlt
    rw [crtProdWith_concat_mod h, crtProdWith_eq_prod h h1, Nat.mod_eq_of_lt hlt]

@[blueprint "lem:arith-crt-prodwith-perm"
  (statement := /-- \textbf{Symmetry.} $\mathrm{PROD}_{\mathbf q}$ is invariant under
    permutations of the factors (for every list $\mathbf q$). -/)]
theorem crtProdWith_perm (qs : List ℕ) (h : zs.Perm ws) :
    crtProdWith qs zs = crtProdWith qs ws := by
  unfold crtProdWith
  congr 1
  funext q
  exact crtRes_perm q h

@[blueprint "lem:arith-crt-prodwith-indep"
  (statement := /-- \textbf{Independence of the basis.} For two bases with products $Q,Q'$:
    if $z_1\cdots z_m<Q$ and $z_1\cdots z_m<Q'$ then
    $\mathrm{PROD}_{\mathbf q}[z_1,\dots,z_m]=\mathrm{PROD}_{\mathbf q'}[z_1,\dots,z_m]$. -/)]
theorem crtProdWith_basis_indep (h : IsBasis qs) (h' : IsBasis qs') (hlt : zs.prod < qs.prod)
    (hlt' : zs.prod < qs'.prod) : crtProdWith qs zs = crtProdWith qs' zs := by
  rw [crtProdWith_eq_prod h hlt, crtProdWith_eq_prod h' hlt']

@[blueprint "aux:arithimpl-crt-prod-le"
  (statement := /-- If $z_i<2^B$ for all $i\le m$ then $z_1\cdots z_m\le2^{mB}$. -/)]
theorem prod_le_two_pow {B : ℕ} (h : ∀ z ∈ zs, z < 2 ^ B) : zs.prod ≤ 2 ^ (zs.length * B) := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.prod_cons, List.length_cons, Nat.succ_mul, pow_add, mul_comm (2 ^ (zs.length * B))]
    exact Nat.mul_le_mul (h z List.mem_cons_self).le
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

@[blueprint "lem:arith-crt-prod"
  (statement := /-- \textbf{The value of the iterated product.} If $z_i<2^B$ for all
    $i\le m$, then $\mathrm{PROD}_B[z_1,\dots,z_m]=z_1\cdots z_m$.
    (The product is at most $2^{mB}<2^{mB+1}<Q$ for the modulus $Q$ of the standard basis for
    $mB+1$ bits.) -/)]
theorem crtProd_eq_prod {B : ℕ} (h : ∀ z ∈ zs, z < 2 ^ B) : crtProd B zs = zs.prod := by
  unfold crtProd
  apply crtProdWith_eq_prod (isBasis_crtPrimes _)
  calc zs.prod ≤ 2 ^ (zs.length * B) := prod_le_two_pow h
    _ < 2 ^ (zs.length * B + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    _ < crtMod (zs.length * B + 1) := two_pow_lt_crtMod _

@[blueprint "lem:arith-crt-prodwith-std"
  (statement := /-- \textbf{Independence of the number of bits of the basis.} If
    $z_1\cdots z_m\le2^N$ then the iterated product over the standard basis for $N$ bits is
    $z_1\cdots z_m$. In particular, for factors below $2^B$ every $N\ge mB$ gives the same
    value as $N=mB+1$. -/)]
theorem crtProdWith_crtPrimes {N : ℕ} (hle : zs.prod ≤ 2 ^ N) :
    crtProdWith (crtPrimes N) zs = zs.prod :=
  crtProdWith_eq_prod (isBasis_crtPrimes N) (lt_of_le_of_lt hle (two_pow_lt_crtMod N))

@[blueprint "aux:arithimpl-crt-prod-nil"
  (statement := /-- $\mathrm{PROD}_B[\,]=1$. -/)]
theorem crtProd_nil (B : ℕ) : crtProd B [] = 1 := by
  rw [crtProd_eq_prod (by simp)]; rfl

@[blueprint "lem:arith-crt-prod-lt"
  (statement := /-- \textbf{Output width.} If $z_i<2^B$ for all $i\le m$ then
    $\mathrm{PROD}_B[z_1,\dots,z_m]\le2^{mB}<2^{mB+1}$: the output fits in $mB+1$ bits. -/)]
theorem crtProd_le {B : ℕ} (h : ∀ z ∈ zs, z < 2 ^ B) : crtProd B zs ≤ 2 ^ (zs.length * B) := by
  rw [crtProd_eq_prod h]; exact prod_le_two_pow h

@[blueprint "lem:arith-crt-prod-concat"
  (statement := /-- \textbf{The recurrence.} If $z_1,\dots,z_m,z<2^B$ then
    $\mathrm{PROD}_B[z_1,\dots,z_m,z]=\mathrm{PROD}_B[z_1,\dots,z_m]\cdot z$, although the two
    sides use different bases (for $(m+1)B+1$ and for $mB+1$ bits). -/)]
theorem crtProd_concat {B z : ℕ} (hzs : ∀ w ∈ zs, w < 2 ^ B) (hz : z < 2 ^ B) :
    crtProd B (zs ++ [z]) = crtProd B zs * z := by
  have h' : ∀ w ∈ zs ++ [z], w < 2 ^ B := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hzs w hw
    · rw [List.mem_singleton.mp hw]; exact hz
  rw [crtProd_eq_prod hzs, crtProd_eq_prod h', List.prod_append, List.prod_singleton]

@[blueprint "lem:arith-crt-prod-singleton"
  (statement := /-- If $z<2^B$ then $\mathrm{PROD}_B[z]=z$. -/)]
theorem crtProd_singleton {B z : ℕ} (hz : z < 2 ^ B) : crtProd B [z] = z := by
  rw [crtProd_eq_prod (by simpa using hz), List.prod_singleton]

@[blueprint "lem:arith-crt-prod-pair"
  (statement := /-- If $z,w<2^B$ then $\mathrm{PROD}_B[z,w]=z\cdot w$. -/)]
theorem crtProd_pair {B z w : ℕ} (hz : z < 2 ^ B) (hw : w < 2 ^ B) :
    crtProd B [z, w] = z * w := by
  rw [crtProd_eq_prod (by simp [hz, hw])]; simp

@[blueprint "lem:arith-crt-prod-append"
  (statement := /-- If all $z_i,w_j<2^B$ then
    $\mathrm{PROD}_B[z_1,\dots,z_m,w_1,\dots,w_n]
      =\mathrm{PROD}_B[z_1,\dots,z_m]\cdot\mathrm{PROD}_B[w_1,\dots,w_n]$
    (three different bases). -/)]
theorem crtProd_append {B : ℕ} (hzs : ∀ z ∈ zs, z < 2 ^ B) (hws : ∀ w ∈ ws, w < 2 ^ B) :
    crtProd B (zs ++ ws) = crtProd B zs * crtProd B ws := by
  have h' : ∀ w ∈ zs ++ ws, w < 2 ^ B := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hzs w hw
    · exact hws w hw
  rw [crtProd_eq_prod hzs, crtProd_eq_prod hws, crtProd_eq_prod h', List.prod_append]

@[blueprint "aux:arithimpl-crt-prod-perm"
  (statement := /-- $\mathrm{PROD}_B$ is invariant under permutations of the factors. -/)]
theorem crtProd_perm (B : ℕ) (h : zs.Perm ws) : crtProd B zs = crtProd B ws := by
  unfold crtProd
  rw [h.length_eq]
  exact crtProdWith_perm _ h

@[blueprint "lem:arith-crt-prod-ofFn"
  (statement := /-- For a family $(z_t)_{t<m}$ with $z_t<2^B$:
    $\mathrm{PROD}_B[z_0,\dots,z_{m-1}]=\prod_{t<m}z_t$. -/)]
theorem crtProd_ofFn {m B : ℕ} (z : Fin m → ℕ) (h : ∀ t, z t < 2 ^ B) :
    crtProd B (List.ofFn z) = ∏ t, z t := by
  rw [crtProd_eq_prod (by simpa [List.mem_ofFn] using h), List.prod_ofFn]

@[blueprint "aux:arithimpl-crt-sign-prod"
  (statement := /-- For integers $x_1,\dots,x_m$ with $s$ negative ones:
    $(-1)^s\,|x_1|\cdots|x_m|=x_1\cdots x_m$. -/)]
theorem sign_mul_prod_natAbs (xs : List ℤ) :
    (if (xs.countP fun x => decide (x < 0)) % 2 = 1 then -1 else 1) *
      ((xs.map Int.natAbs).prod : ℤ) = xs.prod := by
  have hpar : ∀ n : ℕ, (if n % 2 = 1 then (-1 : ℤ) else 1) = (-1) ^ n := by
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h, Even.neg_one_pow (Nat.even_iff.mpr h)]
    · simp [h, Odd.neg_one_pow (Nat.odd_iff.mpr h)]
  rw [hpar]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.map_cons, List.prod_cons, List.prod_cons, ← ih]
    by_cases hx : x < 0
    · simp only [hx, decide_true, ite_true, pow_succ, Nat.cast_mul,
        Int.ofNat_natAbs_of_nonpos hx.le]
      ring
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false, add_zero, Nat.cast_mul,
        Int.natAbs_of_nonneg (not_lt.mp hx)]
      ring

@[blueprint "lem:arith-crt-prodint"
  (statement := /-- \textbf{The signed iterated product.} If $|x_i|<2^B$ for all $i\le m$ then
    the signed iterated product of $x_1,\dots,x_m$ is $x_1\cdots x_m$. -/)]
theorem crtProdInt_eq_prod {B : ℕ} {xs : List ℤ} (h : ∀ x ∈ xs, x.natAbs < 2 ^ B) :
    crtProdInt B xs = xs.prod := by
  unfold crtProdInt
  rw [crtProd_eq_prod (by simpa using h)]
  exact sign_mul_prod_natAbs xs

@[blueprint "lem:arith-crt-prodint-ofFn"
  (statement := /-- For a family $(x_t)_{t<m}$ of integers with $|x_t|<2^B$: the signed
    iterated product of $x_0,\dots,x_{m-1}$ is $\prod_{t<m}x_t$. (This is the semantic
    content of the field `val\_prod` of the arithmetic package.) -/)]
theorem crtProdInt_ofFn {m B : ℕ} (x : Fin m → ℤ) (h : ∀ t, (x t).natAbs < 2 ^ B) :
    crtProdInt B (List.ofFn x) = ∏ t, x t := by
  rw [crtProdInt_eq_prod (by simpa [List.mem_ofFn] using h), List.prod_ofFn]

@[blueprint "lem:arith-crt-prod-neg"
  (statement := /-- \textbf{The canonical sign.} A product $x_1\cdots x_m$ of integers is
    negative iff the number of negative factors is odd and $|x_1|\cdots|x_m|\ne0$. (The sign
    bit of the output: parity of the sign bits, and the magnitude is not zero.) -/)]
theorem prod_neg_iff (xs : List ℤ) :
    xs.prod < 0 ↔ (xs.countP fun x => decide (x < 0)) % 2 = 1 ∧
      (xs.map Int.natAbs).prod ≠ 0 := by
  rw [← sign_mul_prod_natAbs xs]
  generalize (xs.map Int.natAbs).prod = P
  generalize (xs.countP fun x => decide (x < 0)) = c
  split_ifs with h <;> omega

end Prod

/-! ### Residues of binary numbers -/

@[blueprint "lem:arith-crt-bittally-le"
  (statement := /-- \textbf{Size of the tally.} For $q\ge1$: the tally of a $W$-bit number
    modulo $q$ is at most $W(q-1)$. -/)]
theorem bitTally_le {q : ℕ} (hq : 0 < q) (W z : ℕ) : bitTally q W z ≤ W * (q - 1) := by
  unfold bitTally
  calc ∑ k ∈ Finset.range W, 2 ^ k % q * (z.testBit k).toNat
      ≤ ∑ _k ∈ Finset.range W, (q - 1) := Finset.sum_le_sum fun k _ => by
        have h1 : 2 ^ k % q ≤ q - 1 := by have := Nat.mod_lt (2 ^ k) hq; omega
        calc 2 ^ k % q * (z.testBit k).toNat ≤ (q - 1) * 1 :=
              Nat.mul_le_mul h1 (Bool.toNat_le _)
          _ = q - 1 := mul_one _
    _ = W * (q - 1) := by simp

@[blueprint "aux:arithimpl-crt-sum-testbit"
  (statement := /-- $\sum_{k<W}2^kz_k=z\bmod2^W$, where $z_k$ is the $k$-th binary digit of
    $z$. -/)]
theorem sum_two_pow_testBit (W z : ℕ) :
    ∑ k ∈ Finset.range W, 2 ^ k * (z.testBit k).toNat = z % 2 ^ W := by
  induction W with
  | zero => simp [Nat.mod_one]
  | succ W ih => rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.toNat_testBit]

@[blueprint "lem:arith-crt-bittally-mod"
  (statement := /-- \textbf{Residues by tallies.} For every $q$, $W$ and $z$: the tally of
    $z$ modulo $q$ is congruent to $z\bmod2^W$ modulo $q$; hence to $z$ when $z<2^W$. -/)]
theorem bitTally_mod (q W z : ℕ) : bitTally q W z % q = z % 2 ^ W % q := by
  rw [← sum_two_pow_testBit, bitTally, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

@[blueprint "aux:arithimpl-crt-bittally-mod-lt"
  (statement := /-- For $z<2^W$: the tally of $z$ modulo $q$ is congruent to $z$ modulo
    $q$. -/)]
theorem bitTally_mod_of_lt (q : ℕ) {W z : ℕ} (hz : z < 2 ^ W) : bitTally q W z % q = z % q := by
  rw [bitTally_mod, Nat.mod_eq_of_lt hz]

end TC0SubExp.ArithImpl.CRT
