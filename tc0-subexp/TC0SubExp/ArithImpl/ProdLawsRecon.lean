import TC0SubExp.ArithImpl.ModLaws
import TC0SubExp.ArithImpl.ModLawsOrder
import TC0SubExp.ArithImpl.SumLawsUnsigned
import TC0SubExp.ArithImpl.ProdSem
import TC0SubExp.ArithImpl.ProdLawDefs
import TC0SubExp.ArithImpl.LawCalcInd

/-!
# The iterated-multiplication family: the Chinese-remainder reconstruction (PTK derivations)

Theorem module (`ProdLawsRecon` ← `ModLaws`, `ModLawsOrder`, `SumLawsUnsigned`, `LawCalcInd`):
the derivability of the three laws of `TC0SubExp.ArithImpl.ProdLawDefs` about the
reconstruction `reconSeq qs ρ`. The three main statements are proved; the small lemmas
marked `-- HINT:` (classes `[A]`, `[B]`, `[C]`) were proved by the fill pipeline. The laws of
`ModLaws` and `ModLawsOrder` are used as stated. The laws
are valid by `TC0SubExp.ArithImpl.ProdLaws` (`reconResLaw_valid`, `reconShiftLaw_valid`,
`reconUniqueLaw_valid`).

No multiplication of the package occurs here. A law is derivable with depth `e + K` and size
`c · ((N + 1)(M + 1))^c`, where `N = reconParam qs` (the horizon, the sum of the primes and
the number of the multiples of `Q`) and `M`, `e` bound the size and the depth of the formulas
of the families (resp. of the first `reconBits qs` bits of `U`).

1. `reconResLaw_derivable` (`K = 46`, the derivation has depth `e + 40`): the residues of the
   reconstruction (Bonet–Pitassi–Raz, Claim 7.39);
2. `reconShiftLaw_derivable` (`K = 64`, depth `e + 63`): the reconstruction is additive modulo
   `Q` in a constant residue vector (an unrolled induction over the primes);
3. `reconUniqueLaw_derivable` (`K = 72`, depth `e + 68`): **a number below `Q` is the
   reconstruction of its residues** (the hard direction of the Chinese remainder theorem,
   Bonet–Pitassi–Raz, Lemmas 7.40 and 7.42; here by linearity over the bits of the number,
   with the single modulus `Q`).

## Structure

Conventions: the horizon `n` of the general lemmas is a variable (the properties of
`reconBits qs` that are used enter as hypotheses: `2 ≤ n`, `t (Q - 1) + 1 ≤ 2 ^ (n - 2)`,
`2 Q ≤ 2 ^ (n - 2)`), the given derivations enter with their sizes `s`, and the size of a
lemma is `c ((N + 1) (M + s + 1)) ^ c` for a budget `N` of the parameters
(`PolyBdd.elim_le`). In the three main theorems the horizon is named
(`obtain ⟨n, hn⟩ : ∃ n, n = reconBits qs`) and substituted at the end.

* **Selected constants** (`selSum_cons_derivesEach`, `reconUltConst_uadd_derivesEach`,
  `selSum_ult_derives`): in a case of the flat case distinction over the family of a prime
  `p`, the new summand of the reconstruction sum is a constant `w < Q`
  (`DerivesEach.eqSeqs_selSeq_ofNat`); **the magnitude of a partial sum is carried as a
  comparison with a constant**, `⟹ A_L <ₙ |L| (Q - 1) + 1` (translation and monotonicity of
  the comparison with constants: `ultAddConstLaw`, `ultConstMonoLaw`), from which the bit
  length and the absence of carries follow (`ultConstHighLaw`, `uaddHighLaw`). The law
  `usumHighLaw` is not used: at the selected constants (depth `e + 1`) it has depth `e + 47`,
  one more than the offset `46` of `reconResLaw`, and it gives no bound for `A_L + D`.
* **Residues** (`reconResAddConst_derives`, `reconSum_res_derivesEach`,
  `reconUmodC_res_imp_derives`):
  the residue of a number plus a constant without carry (one line of `resAddLaw`); the
  residue of the reconstruction sum (unrolled induction over the primes); from the remainder
  modulo `Q` to the number (flat case distinction over the rank). The two families are
  identified by `DerivesEach.iffSeqs_of_oneHot_imp`.
* **Congruences modulo `Q` with constants** (`reconUaddConstAssoc_derivesEach`,
  `reconUmodC_addMul_derivesEach`, `reconUmodC_addConst_congr_derivesEach`) and the step of the
  additivity (`reconShift_step_derivesEach`).
* **Uniqueness** (`reconUnique_base_derivesEach`, `reconUnique_stepFalse_derivesEach`,
  `reconUnique_stepTrue_derivesEach`): the unrolled induction over the bits of `U`, one case
  distinction on a bit per step; the step at a true bit uses `reconShiftLaw_derivable` as
  stated.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula PTK

/-! ### The constants and the horizon -/

section Consts

variable {V : Type u}

@[blueprint "aux:arithimpl-prec-two-le-reconbits"
  (statement := /-- The horizon of the reconstruction is at least $2$. -/)]
theorem two_le_reconBits (qs : List ℕ) : 2 ≤ reconBits qs := by
  unfold reconBits
  omega

@[blueprint "aux:arithimpl-prec-prod-le-reconbits"
  (statement := /-- $Q\le2^{n_{\mathbf q}-2}$: the modulus has two spare bits below the
    horizon. -/)]
theorem prod_le_two_pow_reconBits (qs : List ℕ) : qs.prod ≤ 2 ^ (reconBits qs - 2) := by
  have h1 : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  have h2 : Nat.clog 2 qs.prod ≤ reconBits qs - 2 := by
    unfold reconBits
    omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

-- HINT: [C] no template; a pure inequality over `ℕ`. `reconBits qs` is
-- HINT: `Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1) + 2` (unfold it; then
-- HINT: `reconBits qs - 2 = Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1)` by `omega`). Use
-- HINT: `mul_two_pow_sub_one_lt (m B : ℕ) : m * (2 ^ B - 1) < 2 ^ (B + Nat.clog 2 (m + 1))` with
-- HINT: `m = qs.length`, `B = Nat.clog 2 qs.prod`, and
-- HINT: `Nat.le_pow_clog : 1 < b → ∀ (x : ℕ), x ≤ b ^ Nat.clog b x` (so `qs.prod - 1 ≤ 2 ^ B - 1`),
-- HINT: `Nat.mul_le_mul_left : m ≤ n → k * m ≤ k * n`.
@[blueprint "aux:arithimpl-prec-reconbits-slack"
  (statement := /-- $t\,(Q-1)+1\le2^{n_{\mathbf q}-2}$ for a list of $t$ numbers with product
    $Q$: the reconstruction sum has two spare bits below the horizon. -/)]
theorem reconBits_slack (qs : List ℕ) :
    qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (reconBits qs - 2) := by
  have hB : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  have hsub : qs.prod - 1 ≤ 2 ^ Nat.clog 2 qs.prod - 1 := by omega
  have hmul : qs.length * (qs.prod - 1) ≤ qs.length * (2 ^ Nat.clog 2 qs.prod - 1) :=
    Nat.mul_le_mul_left _ hsub
  have hkey := mul_two_pow_sub_one_lt qs.length (Nat.clog 2 qs.prod)
  have hpow : 2 ^ (Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1)) =
      2 ^ (reconBits qs - 2) := by
    unfold reconBits
    rw [show Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1) + 2 - 2 =
      Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1) from by omega]
  omega

-- HINT: [C] no template; a pure inequality over `ℕ`. Unfold `reconBits`; for `qs ≠ []` the length
-- HINT: is positive (`List.length_pos_iff`), hence `1 ≤ Nat.clog 2 (qs.length + 1)`
-- HINT: (`Nat.clog_pos : 1 < b → 1 < n → 0 < Nat.clog b n`), so
-- HINT: `Nat.clog 2 qs.prod + 1 ≤ reconBits qs - 2`. Then `qs.prod ≤ 2 ^ Nat.clog 2 qs.prod`
-- HINT: (`Nat.le_pow_clog : 1 < b → ∀ (x : ℕ), x ≤ b ^ Nat.clog b x`), `pow_succ`, and
-- HINT: `Nat.pow_le_pow_right : n > 0 → m ≤ k → n ^ m ≤ n ^ k`.
@[blueprint "aux:arithimpl-prec-two-mul-prod-le"
  (statement := /-- For a nonempty list: $2Q\le2^{n_{\mathbf q}-2}$. -/)]
theorem two_mul_prod_le_two_pow_reconBits {qs : List ℕ} (hne : qs ≠ []) :
    2 * qs.prod ≤ 2 ^ (reconBits qs - 2) := by
  have hpos : 0 < qs.length := List.length_pos_iff.2 hne
  have hclog : 1 ≤ Nat.clog 2 (qs.length + 1) := Nat.clog_pos one_lt_two (by omega)
  have hprod : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  have hsplit : reconBits qs - 2 = Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1) := by
    unfold reconBits
    omega
  rw [hsplit]
  calc 2 * qs.prod ≤ 2 * 2 ^ Nat.clog 2 qs.prod := Nat.mul_le_mul_left _ hprod
    _ = 2 ^ (Nat.clog 2 qs.prod + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (Nat.clog 2 qs.prod + Nat.clog 2 (qs.length + 1)) :=
        Nat.pow_le_pow_right two_pos (by omega)

-- HINT: [C] no template; a pure inequality over `ℕ` (the product `len * Q₁` is an atom for
-- HINT: `omega`). From `h1`: `(len + 1) * Q₁ ≤ ℓ * Q₁` (`Nat.mul_le_mul_right`), and
-- HINT: `(len + 1) * Q₁ = len * Q₁ + Q₁` (`Nat.add_one_mul`); `2 ^ (n - 2) < 2 ^ n` by
-- HINT: `Nat.pow_lt_pow_right : 1 < a → m < n → a ^ m < a ^ n`. Then `omega`.
@[blueprint "aux:arithimpl-prec-selsum-ult-consts"
  (statement := /-- The constants of the magnitude bound of a partial sum: if
    $\ell\,Q_1+1\le2^{n-2}$, $k+1\le\ell$, $w\le Q_1$ and $n\ge2$, then
    $kQ_1+1+w\le2^{n-2}$, $w<2^{n-2}$, $kQ_1+1+Q_1<2^n$ and $kQ_1+1+Q_1\le2^{n-2}$. -/)]
theorem selSum_ult_consts {len ℓ Q₁ w n : ℕ} (h1 : len + 1 ≤ ℓ)
    (h2 : ℓ * Q₁ + 1 ≤ 2 ^ (n - 2)) (hw : w ≤ Q₁) (hn : 2 ≤ n) :
    len * Q₁ + 1 + w ≤ 2 ^ (n - 2) ∧ w < 2 ^ (n - 2) ∧ len * Q₁ + 1 + Q₁ < 2 ^ n ∧
      len * Q₁ + 1 + Q₁ ≤ 2 ^ (n - 2) := by
  have hle : (len + 1) * Q₁ ≤ ℓ * Q₁ := Nat.mul_le_mul_right Q₁ h1
  rw [Nat.add_one_mul] at hle
  have hpow : 2 ^ (n - 2) < 2 ^ n := by
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  have hw2 : w ≤ 2 ^ (n - 2) := by omega
  refine ⟨by omega, by omega, by omega, by omega⟩

-- GENERAL:
-- HINT: [B] same shape as `length_uaddZeroLaw_hyps` in `AddLawsUnsigned.lean`:
-- HINT: `theorem length_uaddZeroLaw_hyps (X Z : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
-- HINT:   (uaddZeroLaw X Z n).hyps.length ≤ m`, proved by `simp only` with the definition of the
-- HINT: law and the length of the list, then `omega`. Here the hypotheses of the law are
-- HINT: `BitSeq.zeroSeqs X W n` (unfold `ultConstLowLaw`); use `BitSeq.length_zeroSeqs
-- HINT: (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`. Count: `n - W ≤ n`.
@[blueprint "aux:arithimpl-prec-length-ultconstlow-hyps"
  (statement := /-- The law ``bit length gives a bound'' at the horizon $n$ has at most $n$
    hypothesis sequents. -/)]
theorem reconLength_ultConstLow_hyps (X : BitSeq V) (W k n : ℕ) :
    (ultConstLowLaw X W k n).hyps.length ≤ n := by
  unfold ultConstLowLaw
  rw [BitSeq.length_zeroSeqs]
  omega

-- GENERAL:
-- HINT: [B] same shape as `length_uaddZeroLaw_hyps` in `AddLawsUnsigned.lean`:
-- HINT: `theorem length_uaddZeroLaw_hyps (X Z : BitSeq V) {n m : ℕ} (hn : n ≤ m) :
-- HINT:   (uaddZeroLaw X Z n).hyps.length ≤ m`, proved by `simp only` with the definition of the
-- HINT: law and the length of the list, then `omega`. Here the hypotheses of the law are
-- HINT: `BitSeq.zeroSeqs X (n - 1) n` (unfold `umodAddMulLaw`); use `BitSeq.length_zeroSeqs
-- HINT: (X : BitSeq V) (a b : ℕ) : (BitSeq.zeroSeqs X a b).length = b - a`. Count:
-- HINT: `n - (n - 1) ≤ n`.
@[blueprint "aux:arithimpl-prec-length-umodaddmul-hyps"
  (statement := /-- The law ``multiples of the modulus do not change the remainder'' at the
    horizon $n$ has at most $n$ hypothesis sequents. -/)]
theorem reconLength_umodAddMul_hyps (Q n : ℕ) (X : BitSeq V) (i : ℕ) :
    (umodAddMulLaw Q n X i).hyps.length ≤ n := by
  simp only [umodAddMulLaw, BitSeq.length_zeroSeqs]
  omega

/-- The bits of a selected constant of a family of size `≤ M₁` with range `≤ M₁`. -/
@[blueprint "aux:arithimpl-prec-sel-bdd"
  (statement := /-- For a family $\rho$ with members of size $\le M_1$ and depth $\le e$ and a
    range $k\le M_1$: every bit of $\mathrm{sel}_w(\rho)$ has size $\le M_1^2+1$ and depth
    $\le e+1$. -/)]
theorem reconSel_bdd {ρ : ℕ → Formula V} {k M₁ e : ℕ}
    (hρ : ∀ r < k, (ρ r).size ≤ M₁ ∧ (ρ r).depth ≤ e) (hk : k ≤ M₁) (w : ℕ → ℕ) (i : ℕ) :
    (selSeq k w ρ i).size ≤ M₁ * M₁ + 1 ∧ (selSeq k w ρ i).depth ≤ e + 1 :=
  ⟨(indSize_selSeq_le (fun r hr => (hρ r hr).1) w i).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right M₁ hk) 1),
    depth_selSeq_le (fun r hr => (hρ r hr).2) w i⟩

/-- The partial sums of the selected constants of a basis. -/
@[blueprint "aux:arithimpl-prec-bounded-selsum"
  (statement := /-- For families $\rho^{(p)}$ ($p\in\mathbf q$) with members of size $\le M_1$
    and depth $\le e$, a list $L$ of at most $M_1$ members of $\mathbf q$, all $\le M_1$, and
    $2^b\le M_1$: the sum $\mathrm{usum}_b$ of the selected constants of the members of $L$ is
    $(n,\ 12\,(M_1^2(2M_1^2(M_1^2+1)+4)+2)\,n^2,\ e+12)$-bounded. -/)]
theorem bounded_selSum {qs Ls : List ℕ} {ρ : ℕ → ℕ → Formula V} {b n M₁ e : ℕ}
    (hρ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e)
    (hmem : ∀ p ∈ Ls, p ∈ qs) (hp : ∀ p ∈ qs, p ≤ M₁) (hlen : Ls.length ≤ M₁)
    (hb : 2 ^ b ≤ M₁) :
    BitSeq.Bounded (usumB b (Ls.map fun p => selSeq p (CRT.crtMul qs p) (ρ p))) n
      (12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) * n ^ 2) (e + 12) :=
  bounded_usumB (e := e + 1) (fun Y hY => by
      obtain ⟨p, hpL, rfl⟩ := List.mem_map.1 hY
      exact fun i _ => reconSel_bdd (hρ p (hmem p hpL)) (hp p (hmem p hpL)) _ i)
    (by
      rw [List.length_map]
      exact Nat.mul_le_mul hlen (by omega))

end Consts

/-! ### One more selected constant; the magnitude of the partial sums -/

-- GENERAL:
@[blueprint "aux:arithimpl-prec-selsum-cons"
  (statement := /-- \emph{One more selected constant, in a decided case.} There is $c$ such
    that: if the family $\rho$ (members of size $\le M$, depth $\le e$, range $k$) is decided
    as the indicator family of $b_0<k$ (sequents of size $t$, depth $D\ge e+39$), then for
    $(n+2b,M,e+1)$-bounded numbers $X^{(1)},\dots,X^{(m)}$ with $m+1\le2^b$:
    $\mathrm{usum}_b(\mathrm{sel}_w(\rho),X^{(1)},\dots)\equiv_n
    \mathrm{usum}_b(X^{(1)},\dots)+\underline{w(b_0)}$ is derivable with depth $D$ and size
    $c\,((N+1)(M+t+1))^c$, for $n,k,2^b\le N$. -/)]
theorem selSum_cons_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (b k : ℕ)
    (w : ℕ → ℕ) (ρ : ℕ → Formula V) (Xs : List (BitSeq V)) (b₀ n N M e D t : ℕ), 1 ≤ b →
    Xs.length + 1 ≤ 2 ^ b → b₀ < k → n ≤ N → k ≤ N → 2 ^ b ≤ N → e + 39 ≤ D →
    (∀ r < k, (ρ r).size ≤ M ∧ (ρ r).depth ≤ e) →
    (∀ Y ∈ Xs, BitSeq.Bounded Y (n + 2 * b) M (e + 1)) →
    (∀ r < k, Derives hyps D t (decSeq (r = b₀) (ρ r))) →
    DerivesEach hyps D (c * ((N + 1) * (M + t + 1)) ^ c)
      (BitSeq.eqSeqs (usumB b (selSeq k w ρ :: Xs))
        (uadd (usumB b Xs) (BitSeq.ofNat (w b₀))) n) := by
  obtain ⟨c₁, hUc⟩ := usumConsLaw_derivable.{u}
  obtain ⟨c₂, hGr⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps b k w ρ Xs b₀ n N M e D t
    hb hlen hb₀ hnN hkN hbN hD hρ hXs hst => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+t+N$. The selected constant
    and the numbers are $(n+2b,M_1^2+1,e+1)$-bounded; the sums are $(n,K,e+12)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t + N := ⟨_, rfl⟩
    refine DerivesEach.mono_bounds ?core le_rfl (hc n N (M + t) M₁ hnN hM₁.le)
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    have hsq : M₁ ≤ M₁ * M₁ + 1 := (Nat.le_mul_self M₁).trans (Nat.le_succ _)
    have hρ₁ : ∀ r < k, (ρ r).size ≤ M₁ ∧ (ρ r).depth ≤ e := fun r hr => bdd_mono (hρ r hr)
    have hst₁ : ∀ r < k, Derives hyps D M₁ (decSeq (r = b₀) (ρ r)) := fun r hr =>
      (hst r hr).mono_bounds le_rfl (by omega)
    have hbd : ∀ Y ∈ selSeq k w ρ :: Xs, BitSeq.Bounded Y (n + 2 * b) (M₁ * M₁ + 1) (e + 1) :=
      fun Y hY => by
        rcases List.mem_cons.1 hY with rfl | hY
        · exact fun i _ => reconSel_bdd hρ₁ (by omega) w i
        · exact (hXs Y hY).mono_bdd (by omega) le_rfl
    have hℓ : Xs.length * (2 ^ b - 1) ≤ M₁ * M₁ := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) *
        n ^ 2 + (M₁ * M₁ + 1) := ⟨_, rfl⟩
    have hS : BitSeq.Bounded (usumB b Xs) n K (e + 12) :=
      (bounded_usumB (fun Y hY => (hbd Y (List.mem_cons_of_mem _ hY)).mono (by omega) le_rfl
        le_rfl) hℓ).mono_bdd
    have hXK : BitSeq.Bounded (selSeq k w ρ) n K (e + 12) := fun i _ =>
      bdd_mono (reconSel_bdd hρ₁ (by omega) w i)
    have hCK : BitSeq.Bounded (BitSeq.ofNat (w b₀) : BitSeq V) n K (e + 12) :=
      (bounded_ofNat _ n).mono_bdd
    /-- The recurrence of the sum, the selected constant in the decided case, congruence. -/
    have r1 : DerivesEach hyps D _ (BitSeq.eqSeqs (usumB b (selSeq k w ρ :: Xs))
        (uadd (usumB b Xs) (selSeq k w ρ)) n) :=
      ((hUc b (selSeq k w ρ) Xs n (M₁ * M₁ + 1) (e + 1) hb hlen hbd).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + 2 * M₁) (by omega) le_rfl)).apply_nil rfl
    have r2 : DerivesEach hyps D _ (BitSeq.eqSeqs (selSeq k w ρ) (BitSeq.ofNat (w b₀)) n) :=
      DerivesEach.eqSeqs_selSeq_ofNat w n hst₁ hb₀ hρ₁ (m := M₁) (by omega) (by omega)
    have r3 : DerivesEach hyps D _ (BitSeq.eqSeqs (uadd (usumB b Xs) (selSeq k w ρ))
        (uadd (usumB b Xs) (BitSeq.ofNat (w b₀))) n) :=
      hGr hyps (usumB b Xs) (usumB b Xs) (selSeq k w ρ) (BitSeq.ofNat (w b₀)) n K (e + 12) D _ _
        hS hS hXK hCK (by omega) (DerivesEach.eqSeqs_refl hS).mono_depth r2
    have fin := r1.eqSeqs_trans r3
    subst hK
    exact fin
  case hf => poly_bdd

-- GENERAL:
@[blueprint "aux:arithimpl-prec-ultconst-uadd"
  (statement := /-- \emph{A number below a constant plus a constant.} There is $c$ such that:
    for $n\ge2$, constants $k,a$ with $k+a\le2^{n-2}$, $a<2^{n-2}$, and an $(n,M,e)$-bounded
    $X$ ($e\ge1$): from $\Rightarrow X<_n\underline k$ (size $s$, depth $D\ge e+19$) are
    derivable with depth $D$ and size $c\,((n+1)(M+s+1))^c$: $X_i\Rightarrow$ and
    $(X+\underline a)_i\Rightarrow$ for $n-2\le i<n$, the sequent
    $C_n(X,\underline a)\Rightarrow$ (no carry) and $\Rightarrow X+\underline a<_n
    \underline{k+a}$. -/)]
theorem reconUltConst_uadd_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X : BitSeq V) (k a n M e D s : ℕ), 2 ≤ n → k + a ≤ 2 ^ (n - 2) → a < 2 ^ (n - 2) → 1 ≤ e →
    e + 19 ≤ D → BitSeq.Bounded X n M e →
    Derives hyps D s ([] ⟹ [ult X (BitSeq.ofNat k) n]) →
    DerivesEach hyps D (c * ((n + 1) * (M + s + 1)) ^ c)
      ((BitSeq.zeroSeqs X (n - 2) n ++ BitSeq.zeroSeqs (uadd X (BitSeq.ofNat a)) (n - 2) n) ++
        [[carry X (BitSeq.ofNat a) n] ⟹ [],
          [] ⟹ [ult (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat (k + a)) n]]) := by
  obtain ⟨c₁, hHi⟩ := ultConstHighLaw_derivable.{u}
  obtain ⟨c₂, hUh⟩ := uaddHighLaw_derivable.{u}
  obtain ⟨c₃, hAc⟩ := ultAddConstLaw_derivable.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps X k a n M e D s hn hka ha he
    hD hX h => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=M+s$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s := ⟨_, rfl⟩
    rw [← hM₁]
    refine DerivesEach.mono_bounds ?core le_rfl (hc n M₁)
    have hX₁ : BitSeq.Bounded X n (M₁ + 1) e := hX.mono_bdd
    have hA₁ : BitSeq.Bounded (BitSeq.ofNat a : BitSeq V) n (M₁ + 1) e :=
      (bounded_ofNat a n).mono_bdd
    have h₁ := h.mono_bounds le_rfl (by omega : s ≤ M₁)
    have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    /-- The bit length of $X$ (a bound gives the bit length) and of the constant. -/
    have z1 : DerivesEach hyps D _ (BitSeq.zeroSeqs X (n - 2) n) :=
      (hHi X (n - 2) k n (M₁ + 1) e (by omega) hX₁).apply (r := 1) (by omega) le_rfl
        (DerivesEach.single h₁)
    have z2 : DerivesEach hyps D 2 (BitSeq.zeroSeqs (BitSeq.ofNat a : BitSeq V) (n - 2) n) :=
      DerivesEach.zeroSeqs fun i hi _ => Derives.bot_nil.mono_depth.zero_congr
        (ofNat_eq_bot ha hi).symm
    /-- No carry out of $X+\underline a$; translation of the comparison by the constant. -/
    have z3 := (hUh X (BitSeq.ofNat a) (n - 2) n (M₁ + 1) e hX₁ hA₁).apply (r := 2 * n)
      (by omega) (length_uaddHighLaw_hyps X _ (n - 2) le_rfl) (z1.append z2)
    have hcarry : Derives hyps D _ ([carry X (BitSeq.ofNat a) n] ⟹ []) :=
      z3.right.zeroSeqs_bit (i := n) (by omega) (by omega)
    have h4 := (hAc X k a n (M₁ + 1) e (by omega) hX₁).apply (r := 1) (by omega) le_rfl
      (DerivesEach.single hcarry)
    have h5 : Derives hyps D _
        ([] ⟹ [ult (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat (k + a)) n]) :=
      h₁.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [_]) h4.iff_mpr
    /-- The bit length of the sum. -/
    have z6 : DerivesEach hyps D _ (BitSeq.zeroSeqs (uadd X (BitSeq.ofNat a)) (n - 2) n) :=
      (hHi (uadd X (BitSeq.ofNat a)) (n - 2) (k + a) n (uaddSize n (M₁ + 1)) (e + 7) hka
        (bounded_uadd_common hX₁ hA₁)).apply (r := 1) (by omega) le_rfl (DerivesEach.single h5)
    have fin := (z1.append z6).append (DerivesEach.cons hcarry (DerivesEach.single h5))
    exact fin
  case hf => poly_bdd


@[blueprint "aux:arithimpl-prec-selsum-ult"
  (statement := /-- \emph{The magnitude of a partial sum of selected constants.} There is $c$
    such that: for a list $\mathbf q$ of positive numbers with product $Q>0$, families
    $\rho^{(p)}$ ($p\in\mathbf q$; members of size $\le M$, depth $\le e$) whose sequents
    $\mathrm{OneHot}_p(\rho^{(p)})$ are derivable (size $s$, depth $D\ge e+39$), a list $L$ of
    $\ell\le|\mathbf q|$ members of $\mathbf q$ and a horizon $n\ge2$ with
    $\ell\,(Q-1)+1\le2^{n-2}$: the sequent
    $\Rightarrow\mathrm{usum}_{b}\bigl(\mathrm{sel}_{w_p}(\rho^{(p)})\bigr)_{p\in L}<_n
    \underline{\ell\,(Q-1)+1}$ is derivable with depth $D$ and size $c\,((N+1)(M+s+1))^c$, for
    $n,2^b\le N$ and $p\le N$ ($p\in\mathbf q$). (An unrolled induction over $L$; in each step
    a flat case distinction over the family of the new member, in which its selected constant
    is a constant below $Q$.) -/)]
theorem selSum_ult_derives : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (qs : List ℕ)
    (ρ : ℕ → ℕ → Formula V) (L : List ℕ) (n N M e D s : ℕ), 0 < qs.prod → (∀ p ∈ qs, 0 < p) →
    (∀ p ∈ L, p ∈ qs) → L.length ≤ qs.length → 2 ≤ n →
    L.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → n ≤ N → 2 ^ sumBlock qs.length ≤ N →
    (∀ p ∈ qs, p ≤ N) → e + 39 ≤ D →
    (∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M ∧ (ρ p r).depth ≤ e) →
    (∀ p ∈ qs, DerivesEach hyps D s (oneHotSeqs (ρ p) p)) →
    Derives hyps D (c * ((N + 1) * (M + s + 1)) ^ c)
      ([] ⟹ [ult (usumB (sumBlock qs.length)
        (L.map fun p => selSeq p (CRT.crtMul qs p) (ρ p)))
        (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) := by
  obtain ⟨c₁, hA⟩ := selSum_cons_derivesEach.{u}
  obtain ⟨c₂, hU⟩ := reconUltConst_uadd_derivesEach.{u}
  obtain ⟨c₃, hMo⟩ := ultConstMonoLaw_derivable.{u}
  obtain ⟨c₄, hLo⟩ := ultConstLowLaw_derivable.{u}
  obtain ⟨c₅, hNil⟩ := usumNilLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps qs ρ L n N M e D s hQ hpos
    hmem hLt hn hcst hnN hbN hpN hD hρ hone => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+s+N$. Notation:
    $Q_1=Q-1$, $b$ the block length, $L_j$ the list of the last $j$ members of $L$, $A_j$ the
    sum of their selected constants. The sums are $(n,K,e+12)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s + N := ⟨_, rfl⟩
    refine Derives.mono_bounds ?core le_rfl (hc n N (M + s) M₁ hnN hM₁.le)
    obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = qs.prod - 1 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = sumBlock qs.length := ⟨_, rfl⟩
    rw [← hQ₁, ← hb]
    rw [← hQ₁] at hcst
    rw [← hb] at hbN
    have hb1 : 1 ≤ b := hb ▸ one_le_sumBlock _
    have hbt : qs.length ≤ 2 ^ b := hb ▸ le_two_pow_sumBlock _
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain L
    have hρ₁ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e := fun p hp r hr =>
      bdd_mono (hρ p hp r hr)
    have hone₁ : ∀ p ∈ qs, DerivesEach hyps D M₁ (oneHotSeqs (ρ p) p) := fun p hp =>
      (hone p hp).mono_bounds le_rfl (by omega)
    have hpM : ∀ p ∈ qs, p ≤ M₁ := fun p hp => (hpN p hp).trans (by omega)
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) *
        n ^ 2 + 1 := ⟨_, rfl⟩
    let Sel : ℕ → BitSeq V := fun p => selSeq p (CRT.crtMul qs p) (ρ p)
    have hSL : ∀ Ls : List ℕ, (∀ p ∈ Ls, p ∈ qs) → Ls.length ≤ qs.length →
        BitSeq.Bounded (usumB b (Ls.map Sel)) n K (e + 12) := fun Ls h1 h2 =>
      (bounded_selSum hρ₁ h1 hpM (by omega) (by omega)).mono_bdd
    have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 12) := fun c =>
      (bounded_ofNat c n).mono_bdd
    have hYmem : ∀ j, ∀ p ∈ Ys j, p ∈ qs := fun j p hp => hmem p (hsub j p hp)
    have hYlen : ∀ j, (Ys j).length ≤ qs.length := fun j => (hlen j).2.trans hLt
    have hXs : ∀ j, ∀ Y ∈ (Ys j).map Sel, BitSeq.Bounded Y (n + 2 * b) (M₁ * M₁ + 1) (e + 1) :=
      fun j Y hY => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hY
        exact fun i _ => reconSel_bdd (hρ₁ p (hYmem j p hp)) (hpM p (hYmem j p hp)) _ i
    /-- The invariant at $j\le\ell$ is the sequent
    $\Rightarrow A_j<_n\underline{|L_j|\,Q_1+1}$. -/
    let Inv : ℕ → List (Sequent V) := fun j =>
      [[] ⟹ [ult (usumB b ((Ys j).map Sel)) (BitSeq.ofNat ((Ys j).length * Q₁ + 1)) n]]
    have hult : ∀ j c, (ult (usumB b ((Ys j).map Sel)) (BitSeq.ofNat c : BitSeq V) n).size ≤
        carrySize n (K + 1) ∧
        (ult (usumB b ((Ys j).map Sel)) (BitSeq.ofNat c : BitSeq V) n).depth ≤ e + 12 + 4 :=
      fun j c => size_depth_borrow_le (hSL (Ys j) (hYmem j) (hYlen j)) (hC c) (le_refl n)
    have hline : ∀ j i, j ≤ i → Derives (hyps ∪ {S | ∃ j ≤ i, S ∈ Inv j}) D
        (carrySize n (K + 1) + 1)
        ([] ⟹ [ult (usumB b ((Ys j).map Sel)) (BitSeq.ofNat ((Ys j).length * Q₁ + 1)) n]) :=
      fun j i hji => Derives.hyp_le (Or.inr ⟨j, hji, List.mem_singleton.2 rfl⟩)
        (by
          have := (hult j ((Ys j).length * Q₁ + 1)).2
          seq_arith)
        (by
          have := (hult j ((Ys j).length * Q₁ + 1)).1
          seq_arith)
    /-- Base: the empty sum is zero, and zero is below $1$. -/
    have hS0 : BitSeq.Bounded (usumB b ([] : List (BitSeq V))) n K (e + 12) :=
      hSL [] (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
    have hz : DerivesEach hyps D _ (BitSeq.zeroSeqs (usumB b ([] : List (BitSeq V))) 0 n) :=
      ((hNil V b n).apply_nil rfl).mono_depth
    have h0 : DerivesEach hyps D _ (Inv 0) :=
      ((hLo (usumB b ([] : List (BitSeq V))) 0 (0 * Q₁ + 1) n K (e + 12) (by simp)
        (by
          have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos (by omega)
          omega) hS0).apply (r := n) (by omega)
        (reconLength_ultConstLow_hyps _ _ _ _) hz).of_eq (by
          change _ = [[] ⟹ [ult (usumB b ((Ys 0).map Sel))
            (BitSeq.ofNat ((Ys 0).length * Q₁ + 1)) n]]
          rw [hY0]
          rfl)
    /-- Step ($j<\ell$, $L_{j+1}=(p,L_j)$): flat case distinction over the family of $p$. In
    the case $r'$ the new summand is the constant $w=w_p(r')\le Q_1$:
    $A_{j+1}\equiv_nA_j+\underline w$, without carry;
    $A_j+\underline w<\underline{|L_j|Q_1+1+w}$ (translation), hence
    $<\underline{|L_j|Q_1+1+Q_1}$ (monotonicity in the constant); congruence of the
    comparison. -/
    have hstep' : ∀ j p, j < L.length → p ∈ L →
        DerivesEach (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}) D _
          [[] ⟹ [ult (usumB b ((p :: Ys j).map Sel))
            (BitSeq.ofNat ((Ys j).length * Q₁ + 1 + Q₁)) n]] := fun j p hj hp =>
      DerivesEach.by_cases_oneHot_decSeq (ρ p)
        ((hone₁ p (hmem p hp)).mono_hyps Set.subset_union_left)
        (fun r hr => (hρ₁ p (hmem p hp) r hr).1) (hpos p (hmem p hp)) (hpM p (hmem p hp))
        fun r' hr' hst =>
          have hw : CRT.crtMul qs p r' ≤ Q₁ := by
            have := CRT.crtMul_lt hQ p r'
            omega
          have hcs := selSum_ult_consts (len := (Ys j).length) (ℓ := L.length) (Q₁ := Q₁)
            (w := CRT.crtMul qs p r') (n := n) (by have := (hlen j).1; omega) hcst hw hn
          have hjq : (p :: Ys j).length ≤ qs.length := by
            have := (hlen j).1
            simp only [List.length_cons]
            omega
          have hpj : ∀ x ∈ p :: Ys j, x ∈ qs := fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hmem x hp
            · exact hYmem j x hx
          have bU := bounded_uadd_common (hSL (Ys j) (hYmem j) (hYlen j))
            (hC (CRT.crtMul qs p r'))
          have hA' := hA (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i})) b p
            (CRT.crtMul qs p) (ρ p) ((Ys j).map Sel) r' n M₁ (M₁ * M₁ + 1) e D _ hb1
            (by
              have := (hlen j).1
              rw [List.length_map]
              omega) hr' (by omega) (hpM p (hmem p hp)) (by omega) hD
            (fun r hr => bdd_mono (hρ₁ p (hmem p hp) r hr)
              ((Nat.le_mul_self M₁).trans (Nat.le_succ _)) le_rfl) (hXs j) hst
          have hU' := hU (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}))
            (usumB b ((Ys j).map Sel)) ((Ys j).length * Q₁ + 1) (CRT.crtMul qs p r') n K (e + 12)
            D _ hn hcs.1 hcs.2.1 (by omega) (by omega) (hSL (Ys j) (hYmem j) (hYlen j))
            ((hline j j le_rfl).mono_hyps (Set.subset_insert _ _))
          have hmono := ((hMo (uadd (usumB b ((Ys j).map Sel))
            (BitSeq.ofNat (CRT.crtMul qs p r'))) ((Ys j).length * Q₁ + 1 + CRT.crtMul qs p r')
            ((Ys j).length * Q₁ + 1 + Q₁) n (uaddSize n K) (e + 12 + 7) (by omega) hcs.2.2.1
            bU).of_le (d' := D) (by omega) le_rfl).apply_nil
              (hyps := insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i})) rfl
          have h6 := hU'.right.tail.head.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := [])
            (Δ₂ := [_]) hmono.head
          have hcg := DerivesEach.ult_congr hA'
            (DerivesEach.eqSeqs_refl (hC ((Ys j).length * Q₁ + 1 + Q₁)).lift_uadd).mono_depth
            (hSL (p :: Ys j) hpj hjq).lift_uadd bU (hC _).lift_uadd (hC _).lift_uadd
            (by omega)
          DerivesEach.single (h6.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [_])
            hcg.iff_mpr)
    have hstep : ∀ j < L.length,
        DerivesEach (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}) D _ (Inv (j + 1)) := fun j hj => by
      obtain ⟨p, hp, heq⟩ := hYs j hj
      exact (hstep' j p hj hp).of_eq (by
        change _ = [[] ⟹ [ult (usumB b ((Ys (j + 1)).map Sel))
          (BitSeq.ofNat ((Ys (j + 1)).length * Q₁ + 1)) n]]
        rw [heq, List.length_cons, Nat.add_one_mul, Nat.add_right_comm])
    /-- Assembly: the conclusion is the last invariant. -/
    have hQ' : DerivesEach (hyps ∪ {S | ∃ j ≤ L.length, S ∈ Inv j}) D _
        [[] ⟹ [ult (usumB b (L.map Sel)) (BitSeq.ofNat (L.length * Q₁ + 1)) n]] :=
      (DerivesEach.single (hline L.length L.length le_rfl)).of_eq (by rw [hYm])
    have fin := (DerivesEach.of_invariant Inv L.length (ℓ := 1) (fun j _ => le_rfl) h0 hstep
      hQ').head
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (show L.length ≤ M₁ by omega)) _) _)
    subst hK
    exact fin'
  case hf => poly_bdd

/-! ### The residues of the reconstruction -/

section ResLine

variable {V : Type u}

-- GENERAL:
@[blueprint "aux:arithimpl-prec-each-range-map"
  (statement := /-- If the sequent $f(r)$ is derivable with size $s$ for every $r<k$, each
    sequent of the list $(f(0),\dots,f(k-1))$ is derivable with size $s$. -/)]
theorem _root_.TC0SubExp.PTK.DerivesEach.reconRangeMap {hyps : Set (Sequent V)} {d s k : ℕ}
    {f : ℕ → Sequent V} (h : ∀ r < k, Derives hyps d s (f r)) :
    DerivesEach hyps d s ((List.range k).map f) := fun P hP => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hP
  exact h r (List.mem_range.1 hr)

/-- The residue of a sum with a constant, one line: from `p ⟹ x` ("the residue of `X` is
`a`"), `⟹ y` (the residue of the constant), `c ⟹` (no carry), `x, y ⟹ c, u` (additivity) and
`u ⟹ u'` (congruence) conclude `p ⟹ u'`. -/
@[blueprint "aux:arithimpl-prec-reslinelaw"
  (statement := /-- The law $(p\Rightarrow x),\ (\Rightarrow y),\ (c\Rightarrow),\
    (x,y\Rightarrow c,u),\ (u\Rightarrow u')\vdash(p\Rightarrow u')$ over six formulas (three
    cuts). -/)]
def reconResLineLaw (p x y c u u' : Formula V) : Law V where
  hyps := [[p] ⟹ [x], [] ⟹ [y], [c] ⟹ [], [x, y] ⟹ [c, u], [u] ⟹ [u']]
  concl := [[p] ⟹ [u']]

@[blueprint "aux:arithimpl-prec-reslinelaw-valid"
  (statement := /-- The law of one line of the residue of a sum with a constant is valid over
    six atoms. -/)]
theorem reconResLineLaw_valid :
    (reconResLineLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-prec-reslinelaw-subst"
  (statement := /-- The law of one line at $p,x,y,c,u,u'$ is the instance of the abstract
    law. -/)]
theorem reconResLineLaw_subst (p x y c u u' : Formula V) :
    (reconResLineLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).subst
      ![p, x, y, c, u, u'] = reconResLineLaw p x y c u u' := rfl

/-- In a rank whose lower comparison is a formula `¬b` (`b` the comparison `X <ₙ i Q`), the
comparison is refuted. -/
@[blueprint "aux:arithimpl-prec-ranknoborrowlaw"
  (statement := /-- The law $(\Rightarrow\neg b\wedge z)\vdash(b\Rightarrow)$ over two
    formulas. -/)]
def reconRankNoBorrowLaw (b z : Formula V) : Law V where
  hyps := [[] ⟹ [Formula.and [neg b, z]]]
  concl := [[b] ⟹ []]

@[blueprint "aux:arithimpl-prec-ranknoborrowlaw-valid"
  (statement := /-- The law $(\Rightarrow\neg b\wedge z)\vdash(b\Rightarrow)$ is valid over
    two atoms. -/)]
theorem reconRankNoBorrowLaw_valid : (reconRankNoBorrowLaw (var 0) (var 1) : Law (Fin 2)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-prec-ranknoborrowlaw-subst"
  (statement := /-- The law $(\Rightarrow\neg b\wedge z)\vdash(b\Rightarrow)$ at $b,z$ is the
    instance of the abstract law. -/)]
theorem reconRankNoBorrowLaw_subst (b z : Formula V) :
    (reconRankNoBorrowLaw (var 0) (var 1) : Law (Fin 2)).subst ![b, z] =
      reconRankNoBorrowLaw b z := rfl

/-- In a rank whose lower comparison is the formula `⊥`, everything is derivable. -/
@[blueprint "aux:arithimpl-prec-rankbotlaw"
  (statement := /-- The law $(\Rightarrow\bot\wedge z)\vdash(a\Rightarrow b)$ over three
    formulas (the hypothesis is contradictory). -/)]
def reconRankBotLaw (z a b : Formula V) : Law V where
  hyps := [[] ⟹ [Formula.and [Formula.bot, z]]]
  concl := [[a] ⟹ [b]]

@[blueprint "aux:arithimpl-prec-rankbotlaw-valid"
  (statement := /-- The law $(\Rightarrow\bot\wedge z)\vdash(a\Rightarrow b)$ is valid over
    three atoms. -/)]
theorem reconRankBotLaw_valid : (reconRankBotLaw (var 0) (var 1) (var 2) : Law (Fin 3)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-prec-rankbotlaw-subst"
  (statement := /-- The law $(\Rightarrow\bot\wedge z)\vdash(a\Rightarrow b)$ at $z,a,b$ is the
    instance of the abstract law. -/)]
theorem reconRankBotLaw_subst (z a b : Formula V) :
    (reconRankBotLaw (var 0) (var 1) (var 2) : Law (Fin 3)).subst ![z, a, b] =
      reconRankBotLaw z a b := rfl

-- GENERAL:
@[blueprint "aux:arithimpl-prec-gec-of-lt"
  (statement := /-- For $c<2^n$: $(X\ge_nc)$ is the formula $\neg(X<_n\underline c)$; for
    $c\ge2^n$ it is the formula $\bot$. -/)]
theorem reconGeC_cases {X : BitSeq V} {c n : ℕ} :
    (c < 2 ^ n → geC X c n = neg (ult X (BitSeq.ofNat c) n)) ∧
      (¬c < 2 ^ n → geC X c n = Formula.bot) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

end ResLine

section ResIndex

-- GENERAL:
-- HINT: [C] no template; downward induction on `j` (induction on `d = Xs.length - j`, or
-- HINT: `Nat.decreasingInduction`). At `j = Xs.length` the list is `Xs` (`hm`). If `Ys (t + 1)`
-- HINT: has no repetitions and `Ys (t + 1) = X :: Ys t` (`hs t`), then `Ys t` has none:
-- HINT: `List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`. (Alternatively: `Ys j` is a suffix
-- HINT: of `Xs`, `List.suffix_cons : l <:+ a :: l`, `List.IsSuffix.trans`, `List.IsSuffix.sublist`,
-- HINT: `List.Nodup.sublist : l₁.Sublist l₂ → l₂.Nodup → l₁.Nodup`.)
@[blueprint "aux:arithimpl-prec-chain-nodup"
  (statement := /-- If $L_0,L_1,\dots$ is a chain of lists with $L_m=L$ and
    $L_{t+1}=(x,L_t)$ for $t<m=|L|$ (the suffixes of $L$), and $L$ has no repetitions, then no
    $L_j$, $j\le m$, has repetitions. -/)]
theorem reconSuffix_chain_nodup {α : Type*} {Xs : List α} {Ys : ℕ → List α} (hnd : Xs.Nodup)
    (hm : Ys Xs.length = Xs) (hs : ∀ t < Xs.length, ∃ X ∈ Xs, Ys (t + 1) = X :: Ys t) :
    ∀ j ≤ Xs.length, (Ys j).Nodup := by
  intro j hj
  obtain ⟨d, hd⟩ : ∃ d, Xs.length = j + d := ⟨Xs.length - j, by omega⟩
  induction d generalizing j with
  | zero =>
    rw [Nat.add_zero] at hd
    rw [← hd, hm]
    exact hnd
  | succ d ih =>
    have hj' : j + 1 ≤ Xs.length := by omega
    obtain ⟨X, hX, hY⟩ := hs j (by omega)
    have hnd' : (Ys (j + 1)).Nodup := ih (j + 1) (by omega) (by omega)
    rw [hY] at hnd'
    rw [List.nodup_cons] at hnd'
    exact hnd'.2

-- HINT: [C] no template; arithmetic of residues. `CRT.crtMul qs p r' % 2 ^ n` is
-- HINT: `CRT.crtMul qs p r'` (`Nat.mod_eq_of_lt hw`). Two cases. If `p = q`: then `r = r'` (from
-- HINT: `h`), `q ∉ L` (`hpL`), `q ∈ p :: L`, and
-- HINT: `CRT.crtMul_mod_self (h : CRT.IsBasis qs) (hq : q ∈ qs) (k : ℕ) :
-- HINT:   CRT.crtMul qs q k % q = k % q` with `Nat.mod_eq_of_lt`. If `p ≠ q`:
-- HINT: `q ∈ p :: L ↔ q ∈ L` (`List.mem_cons`), and `CRT.crtMul_mod_of_ne (h : CRT.IsBasis qs)
-- HINT:   (hq : q ∈ qs) (hq' : q' ∈ qs) (hne : q' ≠ q) (k : ℕ) : CRT.crtMul qs q k % q' = 0`;
-- HINT: the value `if q ∈ L then r else 0` is below `q`.
@[blueprint "aux:arithimpl-prec-res-index"
  (statement := /-- \emph{The residues of the partial sums.} Let $p,q$ be primes of a basis,
    $L$ a list that does not contain $p$, $r<q$, $r'<p$, $w=w_p(r')<2^n$, and suppose that not
    ($p=q$ and $r\ne r'$). With $g=r$ if $q\in L$ and $g=0$ otherwise:
    $(g+(w\bmod2^n)\bmod q)\bmod q$ is $r$ if $q\in(p,L)$ and $0$ otherwise. -/)]
theorem reconRes_index {qs : List ℕ} (hqs : CRT.IsBasis qs) {p q : ℕ} (hp : p ∈ qs)
    (hq : q ∈ qs) {L : List ℕ} (hpL : p ∉ L) {r r' n : ℕ} (hr : r < q) (hr' : r' < p)
    (hw : CRT.crtMul qs p r' < 2 ^ n) (h : ¬(p = q ∧ r ≠ r')) :
    ((if q ∈ L then r else 0) + CRT.crtMul qs p r' % 2 ^ n % q) % q =
      if q ∈ p :: L then r else 0 := by
  rw [Nat.mod_eq_of_lt hw]
  by_cases hpq : p = q
  · subst hpq
    rw [CRT.crtMul_mod_self hqs hp r', Nat.mod_eq_of_lt hr']
    have hne : r = r' := by
      by_contra hne
      exact h ⟨rfl, hne⟩
    subst hne
    rw [ite_eq_right hpL, ite_eq_left List.mem_cons_self, Nat.zero_add, Nat.mod_eq_of_lt hr']
  · have hmod : CRT.crtMul qs p r' % q = 0 :=
      CRT.crtMul_mod_of_ne hqs hp hq (Ne.symm hpq) r'
    rw [hmod, Nat.add_zero]
    have hmem : q ∈ p :: L ↔ q ∈ L := by
      rw [List.mem_cons]
      exact ⟨fun h' => h'.elim (fun h'' => absurd h''.symm hpq) id, Or.inr⟩
    by_cases hqL : q ∈ L
    · rw [ite_eq_left hqL, ite_eq_left (hmem.2 hqL), Nat.mod_eq_of_lt hr]
    · rw [ite_eq_right hqL, ite_eq_right (fun h' => hqL (hmem.1 h')), Nat.zero_mod]

end ResIndex

section ResAtoms

variable {V : Type u}

@[blueprint "aux:arithimpl-prec-resaddconst-atoms"
  (statement := /-- For $1\le q\le M_1$, $n\le M_1$, $(n,M_1+1,e)$-bounded $X,X'$ ($e\ge1$)
    and a formula $P$ of size $\le M_1$ and depth $\le e+18$: the six formulas $P$,
    $[X]^n_q=a$, $[\underline w]^n_q=b$, $C_n(X,\underline w)$, $[X+\underline w]^n_q=r$,
    $[X']^n_q=r$ have size $\le M_1+\mathrm{indResIsSize}(M_1,M_1+1)+
    \mathrm{indResIsSize}(M_1,\mathrm{uaddSize}(n,M_1+1))+\mathrm{carrySize}(n,M_1+1)$ and
    depth $\le e+18$. -/)]
theorem reconResAddConst_atoms {q : ℕ} {X X' : BitSeq V} {P : Formula V} {n M₁ e : ℕ} (hq : 1 ≤ q)
    (hqM : q ≤ M₁) (hnM : n ≤ M₁) (he : 1 ≤ e) (hX : BitSeq.Bounded X n (M₁ + 1) e)
    (hX' : BitSeq.Bounded X' n (M₁ + 1) e) (hP : P.size ≤ M₁ ∧ P.depth ≤ e + 18)
    (a w b r : ℕ) :
    ∀ v, (![P, resIs q X n a, resIs q (BitSeq.ofNat w) n b, carry X (BitSeq.ofNat w) n,
        resIs q (uadd X (BitSeq.ofNat w)) n r, resIs q X' n r] v).size ≤
        M₁ + indResIsSize M₁ (M₁ + 1) + indResIsSize M₁ (uaddSize n (M₁ + 1)) +
          carrySize n (M₁ + 1) ∧
      (![P, resIs q X n a, resIs q (BitSeq.ofNat w) n b, carry X (BitSeq.ofNat w) n,
        resIs q (uadd X (BitSeq.ofNat w)) n r, resIs q X' n r] v).depth ≤ e + 18 := by
  have hW : BitSeq.Bounded (BitSeq.ofNat w : BitSeq V) n (M₁ + 1) e :=
    (bounded_ofNat w n).mono_bdd
  have hU := bounded_uadd_common hX hW
  exact bdd_vecCons (bdd_mono hP) <|
    bdd_vecCons (bdd_mono (size_depth_resIs_le (m := M₁) (by omega) hX hnM hqM a)) <|
    bdd_vecCons (bdd_mono (size_depth_resIs_le (m := M₁) (by omega) hW hnM hqM b)) <|
    bdd_vecCons (bdd_mono (size_depth_carry_le hX hW (le_refl n))) <|
    bdd_vecCons (bdd_mono (size_depth_resIs_le (m := M₁) (by omega) hU hnM hqM r)) <|
    bdd_vecCons (bdd_mono (size_depth_resIs_le (m := M₁) (by omega) hX' hnM hqM r))
      bdd_vecEmpty

end ResAtoms

-- GENERAL:
@[blueprint "aux:arithimpl-prec-resaddconst"
  (statement := /-- \emph{The residue of a number plus a constant.} There is $c$ such that:
    for $q\ge1$, $a<q$, $(n,M,e)$-bounded $X,X'$ ($e\ge1$), a formula $P$ of size $\le M$ and
    depth $\le e+18$ and a depth $D\ge e+20$: from $X'\equiv_nX+\underline w$,
    $C_n(X,\underline w)\Rightarrow$ and $P\Rightarrow([X]^n_q=a)$ (sizes $s_1,s_2,s_3$) the
    sequent $P\Rightarrow([X']^n_q=(a+(w\bmod2^n)\bmod q)\bmod q)$ is derivable with depth
    $D$ and size $c\,((N+1)(M+s_1+s_2+s_3+1))^c$, for $n,q\le N$. -/)]
theorem reconResAddConst_derives : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (q : ℕ)
    (X X' : BitSeq V) (P : Formula V) (a w n N M e D s₁ s₂ s₃ : ℕ), 1 ≤ q → a < q → n ≤ N →
    q ≤ N → 1 ≤ e → e + 20 ≤ D → BitSeq.Bounded X n M e → BitSeq.Bounded X' n M e →
    P.size ≤ M ∧ P.depth ≤ e + 18 →
    DerivesEach hyps D s₁ (BitSeq.eqSeqs X' (uadd X (BitSeq.ofNat w)) n) →
    Derives hyps D s₂ ([carry X (BitSeq.ofNat w) n] ⟹ []) →
    Derives hyps D s₃ ([P] ⟹ [resIs q X n a]) →
    Derives hyps D (c * ((N + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
      ([P] ⟹ [resIs q X' n ((a + w % 2 ^ n % q) % q)]) := by
  obtain ⟨c₁, hAdd⟩ := resAddLaw_derivable.{u}
  obtain ⟨c₂, hOf⟩ := resOfNatLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps q X X' P a w n N M e D s₁ s₂
    s₃ hq ha hnN hqN he hD hX hX' hP h₁ h₂ h₃ => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=M+s_1+s_2+s_3+N$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + s₃ + N := ⟨_, rfl⟩
    refine Derives.mono_bounds ?core le_rfl (hc n N (M + s₁ + s₂ + s₃) M₁ hnN hM₁.le)
    have hX₁ : BitSeq.Bounded X n (M₁ + 1) e := hX.mono_bdd
    have hX₁' : BitSeq.Bounded X' n (M₁ + 1) e := hX'.mono_bdd
    have hW : BitSeq.Bounded (BitSeq.ofNat w : BitSeq V) n (M₁ + 1) e :=
      (bounded_ofNat w n).mono_bdd
    have hU := bounded_uadd_common hX₁ hW
    have hbq : w % 2 ^ n % q < q := Nat.mod_lt _ (by omega)
    have hrq : (a + w % 2 ^ n % q) % q < q := Nat.mod_lt _ (by omega)
    /-- Additivity of the residues (one line), the residue of the constant, congruence. -/
    have hadd : Derives hyps D _ ([resIs q X n a, resIs q (BitSeq.ofNat w) n (w % 2 ^ n % q)] ⟹
        [carry X (BitSeq.ofNat w) n,
          resIs q (uadd X (BitSeq.ofNat w)) n ((a + w % 2 ^ n % q) % q)]) :=
      (((hAdd q X (BitSeq.ofNat w) n (M₁ + 1) e hq hX₁ hW).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply_nil rfl) _
        (List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, List.mem_flatMap.2
          ⟨w % 2 ^ n % q, List.mem_range.2 hbq, List.mem_cons_self⟩⟩)
    have hof : Derives hyps D _
        ([] ⟹ [resIs q (BitSeq.ofNat w : BitSeq V) n (w % 2 ^ n % q)]) :=
      (((hOf V q w n hq).of_le (d' := D) (by omega) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (show n + q + 1 ≤ n + M₁ + 1 by omega) _))).apply_nil rfl).head
    have hcg := DerivesEach.resIs_congr (hyps := hyps) (q := q) (m := M₁) (by omega)
      ((a + w % 2 ^ n % q) % q) (h₁.mono_bounds le_rfl (by omega : s₁ ≤ M₁)) hX₁'.lift_uadd hU
      (by omega) (by omega) (by omega : e + 7 + 4 ≤ D)
    have atoms := reconResAddConst_atoms (P := P) hq (by omega : q ≤ M₁) (by omega : n ≤ M₁) he hX₁
      hX₁' (bdd_mono hP) a w (w % 2 ^ n % q) ((a + w % 2 ^ n % q) % q)
    have fin := (Law.step_of_abstract _ reconResLineLaw_valid (k := 2) (by decide) _
      (reconResLineLaw_subst P (resIs q X n a) (resIs q (BitSeq.ofNat w) n (w % 2 ^ n % q))
        (carry X (BitSeq.ofNat w) n)
        (resIs q (uadd X (BitSeq.ofNat w)) n ((a + w % 2 ^ n % q) % q))
        (resIs q X' n ((a + w % 2 ^ n % q) % q))) atoms (by omega)
      (DerivesEach.cons (h₃.mono_bounds le_rfl (by omega : s₃ ≤ M₁)) (DerivesEach.cons hof
        (DerivesEach.cons (h₂.mono_bounds le_rfl (by omega : s₂ ≤ M₁)) (DerivesEach.cons hadd
          (DerivesEach.single hcg.iff_mpr)))))).head
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-prec-reconsum-res"
  (statement := /-- \emph{The residue of the reconstruction sum.} There is $c$ such that: for
    a basis $\mathbf q$ with product $Q$, a prime $q$ of the basis, a horizon $n\ge2$ with
    $t\,(Q-1)+1\le2^{n-2}$ and families $\rho^{(p)}$ (members of size $\le M$, depth $\le e$)
    whose sequents $\mathrm{OneHot}_p(\rho^{(p)})$ are derivable (size $s$, depth
    $D\ge e+39$): the sequents $\rho^{(q)}_r\Rightarrow([R]^n_q=r)$, $r<q$, for the
    reconstruction sum $R$ are derivable with depth $D$ and size $c\,((N+1)(M+s+1))^c$. (An
    unrolled induction over the summands; invariant: the residue of the partial sum is
    $\rho^{(q)}$ if $q$ is among the summands and $0$ otherwise.) -/)]
theorem reconSum_res_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (q n N M e D s : ℕ), CRT.IsBasis qs → q ∈ qs →
    2 ≤ n → qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → n ≤ N →
    2 ^ sumBlock qs.length ≤ N → (∀ p ∈ qs, p ≤ N) → e + 39 ≤ D →
    (∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M ∧ (ρ p r).depth ≤ e) →
    (∀ p ∈ qs, DerivesEach hyps D s (oneHotSeqs (ρ p) p)) →
    DerivesEach hyps D (c * ((N + 1) * (M + s + 1)) ^ c)
      ((List.range q).map fun r => [ρ q r] ⟹ [resIs q (reconSum qs ρ) n r]) := by
  obtain ⟨c₁, hA⟩ := selSum_cons_derivesEach.{u}
  obtain ⟨c₂, hB⟩ := selSum_ult_derives.{u}
  obtain ⟨c₃, hU⟩ := reconUltConst_uadd_derivesEach.{u}
  obtain ⟨c₄, hR⟩ := reconResAddConst_derives.{u}
  obtain ⟨c₅, hNil⟩ := usumNilLaw_derivable.{u}
  obtain ⟨c₆, hOf⟩ := resOfNatLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps qs ρ q n N M e D s hqs hq hn
    hcst hnN hbN hpN hD hρ hone => ?main⟩
  case main =>
    /-- All sizes are expressed in the horizon $n$ and in $M_1=M+s+N$. Notation: $b$ the
    block length, $L_j$ the list of the last $j$ primes, $A_j$ the sum of their selected
    constants ($(n,K,e+12)$-bounded), $g_j(r)=r$ if $q\in L_j$ and $0$ otherwise. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s + N := ⟨_, rfl⟩
    refine DerivesEach.mono_bounds ?core le_rfl (hc n N (M + s) M₁ hnN hM₁.le)
    have hQ := hqs.prod_pos
    have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
    have hq0 := hpos q hq
    have hb1 : 1 ≤ sumBlock qs.length := one_le_sumBlock _
    have hbt : qs.length ≤ 2 ^ sumBlock qs.length := le_two_pow_sumBlock _
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain qs
    have hYnd := reconSuffix_chain_nodup hqs.nodup hYm hYs
    have hρ₁ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e := fun p hp r hr =>
      bdd_mono (hρ p hp r hr)
    have hone₁ : ∀ p ∈ qs, DerivesEach hyps D M₁ (oneHotSeqs (ρ p) p) := fun p hp =>
      (hone p hp).mono_bounds le_rfl (by omega)
    have hpM : ∀ p ∈ qs, p ≤ M₁ := fun p hp => (hpN p hp).trans (by omega)
    have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) *
        n ^ 2 + 1 := ⟨_, rfl⟩
    let Sel : ℕ → BitSeq V := fun p => selSeq p (CRT.crtMul qs p) (ρ p)
    have hSL : ∀ Ls : List ℕ, (∀ p ∈ Ls, p ∈ qs) → Ls.length ≤ qs.length →
        BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel)) n K (e + 12) := fun Ls h1 h2 =>
      (bounded_selSum hρ₁ h1 hpM (by omega) (by omega)).mono_bdd
    have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 12) := fun c =>
      (bounded_ofNat c n).mono_bdd
    have hYmem : ∀ j, ∀ p ∈ Ys j, p ∈ qs := hsub
    have hYlen : ∀ j, (Ys j).length ≤ qs.length := fun j => (hlen j).2
    have hXs : ∀ j, ∀ Y ∈ (Ys j).map Sel,
        BitSeq.Bounded Y (n + 2 * sumBlock qs.length) (M₁ * M₁ + 1) (e + 1) := fun j Y hY => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hY
      exact fun i _ => reconSel_bdd (hρ₁ p (hYmem j p hp)) (hpM p (hYmem j p hp)) _ i
    have hg : ∀ (Ls : List ℕ) (r : ℕ), r < q → (if q ∈ Ls then r else 0) < q := fun Ls r hr => by
      split_ifs <;> omega
    have hres : ∀ (Ls : List ℕ), (∀ p ∈ Ls, p ∈ qs) → Ls.length ≤ qs.length → ∀ a,
        (resIs q (usumB (sumBlock qs.length) (Ls.map Sel)) n a).size ≤ indResIsSize M₁ K ∧
        (resIs q (usumB (sumBlock qs.length) (Ls.map Sel)) n a).depth ≤ e + 12 + 4 :=
      fun Ls h1 h2 a => size_depth_resIs_le hq0 (hSL Ls h1 h2) (by omega) (hpM q hq) a
    /-- The invariant at $j\le t$: the sequents $\rho^{(q)}_r\Rightarrow([A_j]^n_q=g_j(r))$,
    $r<q$. -/
    let Inv : ℕ → List (Sequent V) := fun j => (List.range q).map fun r =>
      [ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ((Ys j).map Sel)) n
        (if q ∈ Ys j then r else 0)]
    have hline : ∀ j i, j ≤ i → ∀ r < q, Derives (hyps ∪ {S | ∃ j ≤ i, S ∈ Inv j}) D
        (M₁ + indResIsSize M₁ K + 1)
        ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ((Ys j).map Sel)) n
          (if q ∈ Ys j then r else 0)]) := fun j i hji r hr =>
      Derives.hyp_le (Or.inr ⟨j, hji, List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩⟩)
        (by
          have h1 := (hres (Ys j) (hYmem j) (hYlen j) (if q ∈ Ys j then r else 0)).2
          have h2 := (hρ₁ q hq r hr).2
          seq_arith)
        (by
          have h1 := (hres (Ys j) (hYmem j) (hYlen j) (if q ∈ Ys j then r else 0)).1
          have h2 := (hρ₁ q hq r hr).1
          seq_arith)
    /-- Base: the empty sum is zero, and its residue is $0$ (congruence with the constant
    $\underline0$). -/
    have hS0 : BitSeq.Bounded (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n K (e + 12) :=
      hSL [] (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
    have hz : DerivesEach hyps D _
        (BitSeq.zeroSeqs (usumB (sumBlock qs.length) ([] : List (BitSeq V))) 0 n) :=
      ((hNil V (sumBlock qs.length) n).apply_nil rfl).mono_depth
    have heq0 : DerivesEach hyps D _ (BitSeq.eqSeqs
        (usumB (sumBlock qs.length) ([] : List (BitSeq V))) (BitSeq.ofNat 0) n) :=
      DerivesEach.eqSeqs fun i hi => DerivesEach.iffSeqs_of_false (M := K)
        (hz.zeroSeqs_bit (Nat.zero_le i) hi)
        (Derives.bot_nil.mono_depth.zero_congr
          (ofNat_eq_bot (by norm_num : 0 < 2 ^ 0) (Nat.zero_le i)).symm)
        (bdd_mono (hS0 i hi)) (bdd_mono (hC 0 i hi))
    have hof0 : Derives hyps D _ ([] ⟹ [resIs q (BitSeq.ofNat 0 : BitSeq V) n 0]) :=
      (((hOf V q 0 n hq0).of_le (d' := D) (by omega) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (show n + q + 1 ≤ n + M₁ + 1 by have := hpM q hq; omega)
          _))).apply_nil rfl).head.of_eq (by rw [Nat.zero_mod, Nat.zero_mod])
    have h00 : Derives hyps D _
        ([] ⟹ [resIs q (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n 0]) :=
      hof0.cut_append_le (Γ₁ := []) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [_])
        (DerivesEach.resIs_congr (m := M₁) hq0 0 heq0 hS0 (hC 0) (by omega) (hpM q hq)
          (by omega)).iff_mpr
    have e0 : ∀ r, ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ((Ys 0).map Sel)) n
        (if q ∈ Ys 0 then r else 0)]) =
        ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n 0]) :=
      fun r => by rw [hY0, ite_eq_right List.not_mem_nil, List.map_nil]
    have hres0 : (resIs q (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n 0).size ≤
        indResIsSize M₁ K ∧
        (resIs q (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n 0).depth ≤ e + 12 + 4 :=
      hres [] (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _) 0
    have h0 : DerivesEach hyps D _ (Inv 0) :=
      DerivesEach.reconRangeMap fun r hr => (h00.weaken_le (L := M₁ + indResIsSize M₁ K + 1)
        (List.nil_subset _) (List.Subset.refl _)
        (by
          have h1 := hres0.2
          have h2 := (hρ₁ q hq r hr).2
          seq_arith)
        (by
          have h1 := hres0.1
          have h2 := (hρ₁ q hq r hr).1
          seq_arith)).of_eq (e0 r).symm
    /-- Step ($j<t$, $L_{j+1}=(p,L_j)$): flat case distinction over the family of $p$. In the
    case $r'$ the new summand is the constant $w=w_p(r')$: $A_{j+1}\equiv_nA_j+\underline w$
    without carry (the magnitude of $A_j$), and each line is the residue of a number plus a
    constant, or its antecedent is refuted ($p=q$, $r\ne r'$). -/
    have hstep' : ∀ j p, j < qs.length → p ∈ qs → p ∉ Ys j →
        DerivesEach (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}) D _
          ((List.range q).map fun r => [ρ q r] ⟹
            [resIs q (usumB (sumBlock qs.length) ((p :: Ys j).map Sel)) n
              (if q ∈ p :: Ys j then r else 0)]) := fun j p hj hp hnd =>
      DerivesEach.by_cases_oneHot_decSeq (ρ p) ((hone₁ p hp).mono_hyps Set.subset_union_left)
        (fun r hr => (hρ₁ p hp r hr).1) (hpos p hp) (hpM p hp) fun r' hr' hst =>
          have hw : CRT.crtMul qs p r' ≤ qs.prod - 1 := by
            have := CRT.crtMul_lt hQ p r'
            omega
          have hcs := selSum_ult_consts (len := (Ys j).length) (ℓ := qs.length)
            (Q₁ := qs.prod - 1) (w := CRT.crtMul qs p r') (n := n)
            (by have := (hlen j).1; omega) hcst hw hn
          have hjq : (p :: Ys j).length ≤ qs.length := by
            have := (hlen j).1
            simp only [List.length_cons]
            omega
          have hpj : ∀ x ∈ p :: Ys j, x ∈ qs := fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hp
            · exact hYmem j x hx
          have hA' := hA (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}))
            (sumBlock qs.length) p (CRT.crtMul qs p) (ρ p) ((Ys j).map Sel) r' n M₁
            (M₁ * M₁ + 1) e D _ hb1
            (by
              have := (hlen j).1
              rw [List.length_map]
              omega) hr' (by omega) (hpM p hp) (by omega) hD
            (fun r hr => bdd_mono (hρ₁ p hp r hr)
              ((Nat.le_mul_self M₁).trans (Nat.le_succ _)) le_rfl) (hXs j) hst
          have hB' := hB (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i})) qs ρ
            (Ys j) n M₁ M₁ e D M₁ hQ hpos (hYmem j) (hYlen j) hn (by omega) (by omega)
            (by omega) hpM hD hρ₁
            (fun p' hp' => (hone₁ p' hp').mono_hyps
              (Set.subset_union_left.trans (Set.subset_insert _ _)))
          have hU' := hU (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}))
            (usumB (sumBlock qs.length) ((Ys j).map Sel)) ((Ys j).length * (qs.prod - 1) + 1)
            (CRT.crtMul qs p r') n K (e + 12) D _ hn hcs.1 hcs.2.1 (by omega) (by omega)
            (hSL (Ys j) (hYmem j) (hYlen j)) hB'
          DerivesEach.reconRangeMap fun r hr =>
            Derives.count_dichotomy (p = q ∧ r ≠ r')
              (fun hc => (((hst r (hc.1 ▸ hr)).of_decSeq_neg hc.2).weaken_le
                (Γ' := [ρ p r]) (Δ' := [resIs q (usumB (sumBlock qs.length)
                  ((p :: Ys j).map Sel)) n (if q ∈ p :: Ys j then r else 0)])
                (L := M₁ + indResIsSize M₁ K + 1) (List.Subset.refl _) (List.nil_subset _)
                (by
                  have h1 := (hres (p :: Ys j) hpj hjq (if q ∈ p :: Ys j then r else 0)).2
                  have h2 := (hρ₁ p hp r (hc.1 ▸ hr)).2
                  seq_arith)
                (by
                  have h1 := (hres (p :: Ys j) hpj hjq (if q ∈ p :: Ys j then r else 0)).1
                  have h2 := (hρ₁ p hp r (hc.1 ▸ hr)).1
                  seq_arith)).of_eq (by rw [show ρ p r = ρ q r by rw [hc.1]]))
              (fun hc => (hR (insert ([] ⟹ [ρ p r']) (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i})) q
                (usumB (sumBlock qs.length) ((Ys j).map Sel))
                (usumB (sumBlock qs.length) ((p :: Ys j).map Sel)) (ρ q r)
                (if q ∈ Ys j then r else 0) (CRT.crtMul qs p r') n M₁ (K + M₁) (e + 12) D _ _ _
                hq0 (hg (Ys j) r hr) (by omega) (hpM q hq) (by omega) (by omega)
                (hSL (Ys j) (hYmem j) (hYlen j)).mono_bdd (hSL (p :: Ys j) hpj hjq).mono_bdd
                (bdd_mono (hρ₁ q hq r hr)) hA' hU'.right.head
                ((hline j j le_rfl r hr).mono_hyps (Set.subset_insert _ _))).of_eq (by
                  rw [reconRes_index hqs hp hq hnd hr hr' (by omega) hc]))
    have hstep : ∀ j < qs.length,
        DerivesEach (hyps ∪ {S | ∃ i ≤ j, S ∈ Inv i}) D _ (Inv (j + 1)) := fun j hj => by
      obtain ⟨p, hp, heq⟩ := hYs j hj
      have hnd : p ∉ Ys j := by
        have := hYnd (j + 1) hj
        rw [heq] at this
        exact (List.nodup_cons.1 this).1
      exact (hstep' j p hj hp hnd).of_eq (by
        change _ = (List.range q).map fun r => [ρ q r] ⟹
          [resIs q (usumB (sumBlock qs.length) ((Ys (j + 1)).map Sel)) n
            (if q ∈ Ys (j + 1) then r else 0)]
        rw [heq])
    /-- Assembly: at $j=t$ the list is the basis, which contains $q$. -/
    have eT : ∀ r, ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) ((Ys qs.length).map Sel)) n
        (if q ∈ Ys qs.length then r else 0)]) =
        ([ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) (qs.map Sel)) n r]) :=
      fun r => by rw [hYm, ite_eq_left hq]
    have hQ' : DerivesEach (hyps ∪ {S | ∃ j ≤ qs.length, S ∈ Inv j}) D _
        ((List.range q).map fun r =>
          [ρ q r] ⟹ [resIs q (usumB (sumBlock qs.length) (qs.map Sel)) n r]) :=
      DerivesEach.reconRangeMap fun r hr => (hline qs.length qs.length le_rfl r hr).of_eq (eT r)
    have fin := DerivesEach.of_invariant Inv qs.length (ℓ := M₁)
      (fun j _ => by
        change ((List.range q).map _).length ≤ M₁
        rw [List.length_map, List.length_range]
        exact hpM q hq) h0 hstep hQ'
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (show qs.length ≤ M₁ by
        have := Nat.two_pow_pos (sumBlock qs.length)
        omega)) _) _)
    subst hK
    exact fin'
  case hf => poly_bdd

-- GENERAL:
@[blueprint "aux:arithimpl-prec-umodc-res-imp"
  (statement := /-- \emph{The residue of a remainder modulo a divisor of the modulus.} There
    is $c$ such that: for $Q\ge1$, a divisor $q\ge1$ of $Q$, $a<q$ and an $(n,M,e)$-bounded
    $R$ ($e\ge1$), the sequent $([[R]^n_Q]^n_q=a)\Rightarrow([R]^n_q=a)$ is derivable with
    depth $D\ge e+28$ and size $c\,((N+1)(M+1))^c$, for $n,q,\lfloor2^n/Q\rfloor\le N$. (Flat
    case distinction over the rank $i$ of $R$: in the rank, $R\equiv_n(R-\underline{iQ})+
    \underline{iQ}$ without carry, and the residue of $iQ$ is $0$.) -/)]
theorem reconUmodC_res_imp_derives : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (Q q n : ℕ)
    (R : BitSeq V) (a N M e D : ℕ), 1 ≤ Q → 1 ≤ q → q ∣ Q → a < q → n ≤ N → q ≤ N →
    2 ^ n / Q ≤ N → 1 ≤ e → e + 28 ≤ D → BitSeq.Bounded R n M e →
    Derives hyps D (c * ((N + 1) * (M + 1)) ^ c)
      ([resIs q (umodC Q n R) n a] ⟹ [resIs q R n a]) := by
  obtain ⟨c₁, hRk⟩ := rankOneHotLaw_derivable.{u}
  obtain ⟨c₂, hCase⟩ := umodCaseLaw_derivable.{u}
  obtain ⟨c₃, hSa⟩ := usubAddLaw_derivable.{u}
  obtain ⟨c₄, hR⟩ := reconResAddConst_derives.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps Q q n R a N M e D hQ hq hqQ
    ha hnN hqN hKN he hD hR₀ => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=M+N$. Notation: $F=[R]^n_Q$,
    $F'=R-\underline{iQ}$ in the rank $i$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + N := ⟨_, rfl⟩
    refine Derives.mono_bounds ?core le_rfl (hc n N M M₁ hnN hM₁.le)
    obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 2 ^ n / Q := ⟨_, rfl⟩
    rw [← hK₀] at hKN
    have hR₁ : BitSeq.Bounded R n (M₁ + 1) e := hR₀.mono_bdd
    have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M₁ + 1) e := fun c =>
      (bounded_ofNat c n).mono_bdd
    obtain ⟨Mc, hMc⟩ : ∃ Mc, Mc = 12 * (M₁ + 1 + 1) * n ^ 2 + indUmodCSize M₁ (M₁ + 1) + M₁ + 1 :=
      ⟨_, rfl⟩
    have bF : BitSeq.Bounded (umodC Q n R) n Mc (e + 10) := fun j _ =>
      bdd_mono (size_depth_umodC_le (m := M₁) hR₁ (by omega) he (by omega)
        (by rw [← hK₀]; omega) j)
    have bF' : ∀ c, BitSeq.Bounded (usub R (BitSeq.ofNat c)) n Mc (e + 8) := fun c =>
      (bounded_usub hR₁ (hC c)).mono_bdd
    have bR : BitSeq.Bounded R n Mc (e + 8) := hR₁.mono_bdd
    have bP : (resIs q (umodC Q n R) n a).size ≤ indResIsSize M₁ Mc ∧
        (resIs q (umodC Q n R) n a).depth ≤ e + 10 + 4 :=
      size_depth_resIs_le (by omega) bF (by omega) (by omega) a
    have bRa : (resIs q R n a).size ≤ indResIsSize M₁ Mc ∧ (resIs q R n a).depth ≤ e + 8 + 4 :=
      size_depth_resIs_le (by omega) bR (by omega) (by omega) a
    have bRank : ∀ i, (rankIs Q n R i).size ≤ 2 * (n ^ 2 * (2 * (M₁ + 1) + 3)) + 6 ∧
        (rankIs Q n R i).depth ≤ e + 7 := fun i =>
      ⟨size_rankIs_le (fun k hk => (hR₁ k hk).1) (by omega) Q i,
        depth_rankIs_le (fun k hk => (hR₁ k hk).2) he Q i⟩
    have bUlt : ∀ c, (ult R (BitSeq.ofNat c : BitSeq V) n).size ≤ carrySize n (M₁ + 1 + 1) ∧
        (ult R (BitSeq.ofNat c : BitSeq V) n).depth ≤ e + 4 := fun c =>
      size_depth_borrow_le hR₁ (hC c) (le_refl n)
    have bNG : ∀ c, (neg (geC R c n)).size ≤ n ^ 2 * (2 * (M₁ + 1) + 3) + 2 + 1 ∧
        (neg (geC R c n)).depth ≤ e + 5 + 1 := fun c =>
      ⟨by
        have := size_geC_le (fun k hk => (hR₁ k hk).1) (by omega) c
        rw [Formula.size_neg]
        omega, by
        have := depth_geC_le (fun k hk => (hR₁ k hk).2) he c
        rw [Formula.depth_neg]
        omega⟩
    obtain ⟨Mat, hMat⟩ : ∃ Mat, Mat = carrySize n (M₁ + 1 + 1) +
        (n ^ 2 * (2 * (M₁ + 1) + 3) + 2 + 1) + indResIsSize M₁ Mc := ⟨_, rfl⟩
    have hrank : DerivesEach hyps D _ (oneHotSeqs (rankIs Q n R) (2 ^ n / Q + 1)) :=
      ((hRk Q n R (M₁ + 1) e hQ hR₁).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + M₁) (by rw [← hK₀]; omega) le_rfl)).apply_nil rfl
    have fin := (DerivesEach.by_cases_oneHot (rankIs Q n R) (m := M₁ + 1)
      (Ps := [[resIs q (umodC Q n R) n a] ⟹ [resIs q R n a]]) hrank
      (fun i _ =>
        have hcase : Derives (insert ([] ⟹ [rankIs Q n R i]) hyps) D
            (2 * (n ^ 2 * (2 * (M₁ + 1) + 3)) + 6 + 1) ([] ⟹ [rankIs Q n R i]) :=
          Derives.hyp_le (Set.mem_insert _ _) (by have := (bRank i).2; seq_arith)
            (by have := (bRank i).1; seq_arith)
        DerivesEach.count_dichotomy (i * Q < 2 ^ n)
          (fun hlt =>
            -- a rank below the horizon: the comparison with `i Q` is refuted, so the sum
            -- `F' + i Q ≡ₙ R` has no carry; the residue of `i Q` modulo `q` is `0`
            have eR : rankIs Q n R i = Formula.and [neg (ult R (BitSeq.ofNat (i * Q)) n),
                neg (geC R ((i + 1) * Q) n)] := by rw [rankIs, reconGeC_cases.1 hlt]
            have hnb := (Law.step_of_abstract _ reconRankNoBorrowLaw_valid (k := 4) (by decide) _
              (reconRankNoBorrowLaw_subst (ult R (BitSeq.ofNat (i * Q)) n)
                (neg (geC R ((i + 1) * Q) n)))
              (bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 6) (bUlt (i * Q))) <|
                bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 6) (bNG ((i + 1) * Q)))
                  bdd_vecEmpty) (by omega : e + 6 + 4 ≤ D)
              ((DerivesEach.single hcase).of_eq (by rw [eR]; rfl))).head
            have hcs := ((hCase Q n R i (M₁ + 1) e hQ hR₁).of_le (d' := D) (by omega)
              (polyBound_mono (n' := n + M₁) (by rw [← hK₀]; omega) le_rfl)).apply (r := 1)
                le_rfl le_rfl (DerivesEach.single hcase)
            have hsa := ((hSa R (BitSeq.ofNat (i * Q)) n (M₁ + 1) e hR₁ (hC _)).of_le
              (d' := D) (by omega) le_rfl).apply_nil
                (hyps := insert ([] ⟹ [rankIs Q n R i]) hyps) rfl
            have hcarry := hsa.right.iff_mp.cut_append_le (Γ₁ := [_]) (Δ₁ := []) (Γ₂ := [])
              (Δ₂ := []) hnb
            have hPF := (DerivesEach.resIs_congr (m := M₁) (by omega) a hcs bF
              (bF' (i * Q)).mono_bdd (by omega) (by omega) (by omega)).iff_mp
            have hidx : (a + i * Q % 2 ^ n % q) % q = a := by
              rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left hqQ i),
                Nat.add_zero, Nat.mod_eq_of_lt ha]
            DerivesEach.single ((hR (insert ([] ⟹ [rankIs Q n R i]) hyps) q
              (usub R (BitSeq.ofNat (i * Q))) R (resIs q (umodC Q n R) n a) a (i * Q) n M₁
              (Mc + indResIsSize M₁ Mc) (e + 8) D _ _ _ hq ha (by omega) (by omega) (by omega)
              (by omega) (bF' (i * Q)).mono_bdd bR.mono_bdd (bdd_mono bP)
              hsa.left.eqSeqs_symm hcarry hPF).of_eq (by rw [hidx])))
          (fun hge =>
            -- a rank at the horizon: its lower comparison is the formula `⊥`
            have eR : rankIs Q n R i = Formula.and [Formula.bot,
                neg (geC R ((i + 1) * Q) n)] := by rw [rankIs, reconGeC_cases.2 hge]
            Law.step_of_abstract _ reconRankBotLaw_valid (k := 4) (by decide) _
              (reconRankBotLaw_subst (neg (geC R ((i + 1) * Q) n)) (resIs q (umodC Q n R) n a)
                (resIs q R n a))
              (bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 14) (bNG ((i + 1) * Q))) <|
                bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 14) bP) <|
                bdd_vecCons (bdd_mono (M' := Mat) (e' := e + 14) bRa) bdd_vecEmpty)
              (by omega : e + 14 + 4 ≤ D)
              ((DerivesEach.single hcase).of_eq (by rw [eR]; rfl))))
      (Nat.succ_pos _) (by rw [← hK₀]; omega) (fun r _ => (bRank r).1)).head
    subst hMat hMc
    exact fin
  case hf => poly_bdd

-- PROOF. `n := reconBits qs`, `R := reconSum qs ρ`, `F := umodC Q n R` (the reconstruction).
-- (A) `ρ q r ⟹ resIs q R n r` for `r < q` (`reconSum_res_derivesEach`): unrolled induction over
-- the suffixes `L_j` of the basis, `A_j := usumB b (L_j.map Sel)`, with the invariant
-- `ρ q r ⟹ resIs q A_j n (g_j r)`, `g_j r = r` if `q ∈ L_j` and `0` otherwise. Step: flat case
-- distinction over the family of the new prime `p`; in the case `r'`:
-- `A_{j+1} ≡ₙ uadd A_j (ofNat w)` with `w = crtMul qs p r'` (`selSum_cons_derivesEach`), no
-- carry (`selSum_ult_derives`, `reconUltConst_uadd_derivesEach`), and each line is the residue of
-- a number plus a constant (`reconResAddConst_derives`; the index is `reconRes_index`), or its
-- antecedent is refuted (`p = q`, `r ≠ r'`).
-- (B) `resIs q F n r ⟹ resIs q R n r` (`reconUmodC_res_imp_derives`): flat case distinction over
-- the rank `i` of `R`; `uadd (usub R (i Q)) (i Q) ≡ₙ R` without carry (`umodCaseLaw`,
-- `usubAddLaw`), and the residue of `i Q` is `0`.
-- (C) The residue indicators of `F` and of `R` are indicator families (`modOneHotLaw`), and so
-- is `ρ q` (hypothesis): two indicator families with implications between their members are
-- equivalent (`DerivesEach.iffSeqs_of_oneHot_imp`, twice).
-- Depth `e + 40`: (B) at the operand `R` of depth `e + 12`.
@[blueprint "lem:arith-prod-reconres-derivable"
  (statement := /-- \emph{The residues of the reconstruction, in PTK:} for a basis
    $\mathbf q$ (distinct primes) with horizon $n$, a prime $q$ of the basis and families
    $\rho^{(q')}$ of formulas of size $\le M$ and depth $\le e$, the law
    $\mathrm{OneHot}_{q'}(\rho^{(q')})\ (q'\in\mathbf q)\vdash([F]^n_q=r)\Leftrightarrow
    \rho^{(q)}_r$ ($r<q$), $F$ the reconstruction of $\rho$, is derivable with depth $e+46$ and
    size $c\,((N_{\mathbf q}+1)(M+1))^c$. -/)]
theorem reconResLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs : List ℕ)
    (ρ : ℕ → ℕ → Formula V) (q M e : ℕ), CRT.IsBasis qs → q ∈ qs →
      (∀ q' ∈ qs, ∀ r < q', (ρ q' r).size ≤ M ∧ (ρ q' r).depth ≤ e) →
      (reconResLaw qs ρ q).Derivable (e + 46)
        (c * ((reconParam qs + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hA⟩ := reconSum_res_derivesEach.{u}
  obtain ⟨c₂, hB⟩ := reconUmodC_res_imp_derives.{u}
  obtain ⟨c₃, hMo⟩ := modOneHotLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs ρ q M e hqs hq hρ => ?main⟩
  case main =>
    /-- The horizon $n=n_{\mathbf q}$ is named; all sizes are expressed in $n$ and
    $M_1=M+N_{\mathbf q}$. Notation: $R$ the reconstruction sum, $F=[R]^n_Q$ the
    reconstruction. The derivation has depth $e+40$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = reconBits qs := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + reconParam qs := ⟨_, rfl⟩
    have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
    obtain ⟨hnN, hlenN, hmemN, hQN⟩ := reconParam_bounds hpos
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (hn.le.trans hnN) hM₁.le)
    have hn2 : 2 ≤ n := hn ▸ two_le_reconBits qs
    have hcst : qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) := hn ▸ reconBits_slack qs
    have hnM : n ≤ M₁ := (hn.le.trans hnN).trans (by omega)
    have hKN : 2 ^ n / qs.prod ≤ M₁ :=
      (hn ▸ hQN : 2 ^ n / qs.prod ≤ reconParam qs).trans (by omega)
    have hbN : 2 ^ sumBlock qs.length ≤ 2 * M₁ + 2 := (two_pow_sumBlock_le _).trans (by omega)
    have hpM : ∀ p ∈ qs, p ≤ M₁ := fun p hp => (hmemN p hp).trans (by omega)
    have hq0 := hpos q hq
    have hρ₁ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e := fun p hp r hr =>
      bdd_mono (hρ p hp r hr)
    have hRb : BitSeq.Bounded (reconSum qs ρ) n (indReconSumSize M₁ M₁) (e + 12) := by
      rw [hn]
      exact (size_depth_reconSeq_le hpos (by omega) hρ₁).1
    have hFb : ∀ j, (umodC qs.prod n (reconSum qs ρ) j).size ≤ indReconSeqSize M₁ M₁ ∧
        (umodC qs.prod n (reconSum qs ρ) j).depth ≤ e + 22 := by
      rw [hn]
      exact (size_depth_reconSeq_le hpos (by omega) hρ₁).2
    obtain ⟨Mx, hMx⟩ : ∃ Mx, Mx = M₁ + indResIsSize M₁ (indReconSeqSize M₁ M₁) +
        indResIsSize M₁ (indReconSumSize M₁ M₁) := ⟨_, rfl⟩
    have bπ : ∀ r < q, (resIs q (umodC qs.prod n (reconSum qs ρ)) n r).size ≤ Mx := fun r _ =>
      (size_depth_resIs_le (e := e + 22) hq0 (fun j _ => hFb j) hnM (hpM q hq) r).1.trans
        (by omega)
    have bR : ∀ r < q, (resIs q (reconSum qs ρ) n r).size ≤ Mx := fun r _ =>
      (size_depth_resIs_le hq0 hRb hnM (hpM q hq) r).1.trans (by omega)
    let H : Set (Sequent V) := {H | H ∈ (reconResLaw qs ρ q).hyps}
    have hone : ∀ p ∈ qs, DerivesEach H (e + 46) ((M₁ + 2) * M₁ + 1) (oneHotSeqs (ρ p) p) :=
      fun p hp => (DerivesEach.oneHotSeqs_of_hyps (hyps := H)
        (fun P hP => List.mem_flatMap.2 ⟨p, hp, hP⟩) (hρ₁ p hp) (hpM p hp)).mono_depth
    /-- (A) The residue of the reconstruction sum: $\rho^{(q)}_r\Rightarrow([R]^n_q=r)$. -/
    have lines := hA H qs ρ q n (2 * M₁ + 2) M₁ e (e + 46) _ hqs hq hn2 hcst (by omega) hbN
      (fun p hp => (hpM p hp).trans (by omega)) (by omega) hρ₁ hone
    have hlineA : ∀ r < q, Derives H (e + 46) _ ([ρ q r] ⟹ [resIs q (reconSum qs ρ) n r]) :=
      fun r hr => lines _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)
    /-- (B) From the reconstruction to the sum:
    $([F]^n_q=r)\Rightarrow([R]^n_q=r)$. -/
    have hlineB : ∀ r < q, Derives H (e + 46) _
        ([resIs q (umodC qs.prod n (reconSum qs ρ)) n r] ⟹ [resIs q (reconSum qs ρ) n r]) :=
      fun r hr => hB H qs.prod q n (reconSum qs ρ) r M₁ (indReconSumSize M₁ M₁) (e + 12)
        (e + 46) hqs.prod_pos hq0 (List.dvd_prod hq) hr hnM (hpM q hq) hKN (by omega) (by omega)
        hRb
    /-- The residue indicators of $F$ and of $R$ are indicator families. -/
    have hlenF : ∀ X : BitSeq V, (modList q X n).length + q ≤ M₁ * M₁ + M₁ := fun X => by
      have h1 := length_modList_le hq0 X n
      have h2 : n * (q - 1) ≤ M₁ * M₁ := Nat.mul_le_mul hnM ((Nat.sub_le q 1).trans (hpM q hq))
      have := hpM q hq
      omega
    have honeF : DerivesEach H (e + 46) _
        (oneHotSeqs (resIs q (umodC qs.prod n (reconSum qs ρ)) n) q) :=
      ((hMo q (modList q (umodC qs.prod n (reconSum qs ρ)) n) (indReconSeqSize M₁ M₁) (e + 22)
        hq0 (fun A hA => by
          obtain ⟨k, -, rfl⟩ := mem_modList hA
          exact hFb k)).of_le (d' := e + 46) (by omega)
        (polyBound_mono (n' := M₁ * M₁ + M₁) (hlenF _) le_rfl)).apply_nil rfl
    have honeR : DerivesEach H (e + 46) _ (oneHotSeqs (resIs q (reconSum qs ρ) n) q) :=
      ((hMo q (modList q (reconSum qs ρ) n) (indReconSumSize M₁ M₁) (e + 12) hq0
        (fun A hA => by
          obtain ⟨k, hk, rfl⟩ := mem_modList hA
          exact hRb k hk)).of_le (d' := e + 46) (by omega)
        (polyBound_mono (n' := M₁ * M₁ + M₁) (hlenF _) le_rfl)).apply_nil rfl
    /-- Two indicator families with implications between their members are equivalent:
    $([F]^n_q=r)\Leftrightarrow([R]^n_q=r)\Leftrightarrow\rho^{(q)}_r$. -/
    have fin : DerivesEach H (e + 46) _
        (BitSeq.eqSeqs (resIs q (umodC qs.prod n (reconSum qs ρ)) n) (ρ q) q) :=
      DerivesEach.eqSeqs fun r hr =>
        (DerivesEach.iffSeqs_of_oneHot_imp honeF honeR hlineB bπ bR (hpM q hq)
          hr).iffSeqs_trans
        (DerivesEach.iffSeqs_of_oneHot_imp (hone q hq) honeR hlineA
          (fun r hr => (hρ₁ q hq r hr).1.trans (by omega)) bR (hpM q hq) hr).iffSeqs_symm
    have fin' := Law.Derivable.of_concl_eq (L := reconResLaw qs ρ q) fin (by subst hn; rfl)
    subst hMx
    exact fin'
  case hf => poly_bdd

/-! ### The calculus of congruences modulo `Q` with constants -/

section ClosedUlt

variable {V : Type u}

-- GENERAL:
@[blueprint "aux:arithimpl-prec-ult-ofnat"
  (statement := /-- \emph{A true comparison of two constants} (a closed formula): if
    $a\bmod2^n<c\bmod2^n$, the sequent $\Rightarrow\underline a<_n\underline c$ is derivable
    with depth $D\ge5$ and size $78\,\mathrm{carrySize}(n,2)^5$ (evaluation). -/)]
theorem reconUlt_ofNat_derives {hyps : Set (Sequent V)} {a c n D : ℕ} (h : a % 2 ^ n < c % 2 ^ n)
    (hD : 5 ≤ D) :
    Derives hyps D (78 * carrySize n (1 + 1) ^ 5)
      ([] ⟹ [ult (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n]) := by
  have hv : (ult (BitSeq.ofNat a : BitSeq V) (BitSeq.ofNat c) n).vars = [] := by
    have h := ofNatAdd_vars_of_subst (V := V) (ult (BitSeq.ofNat a) (BitSeq.ofNat c) n)
      PEmpty.elim
    rwa [subst_ult, BitSeq.subst_ofNat, BitSeq.subst_ofNat] at h
  have hb := size_depth_borrow_le (bounded_ofNat (V := V) a n) (bounded_ofNat c n) (le_refl n)
  exact (Derives.count_of_closed hv (fun _ => false) (p := a % 2 ^ n < c % 2 ^ n)
    (by rw [eval_ult, BitSeq.val_ofNat, BitSeq.val_ofNat, decide_eq_true_iff]) hb.1
    (hb.2.trans hD) (by omega)).of_decSeq_pos h

end ClosedUlt

-- GENERAL:
@[blueprint "aux:arithimpl-prec-uadd-const-assoc"
  (statement := /-- \emph{Two constants added to a number.} There is $c$ such that for an
    $(n,M,e)$-bounded $X$ ($e\ge1$) and constants $a,b$:
    $(X+\underline a)+\underline b\equiv_nX+\underline{a+b}$ is derivable with depth
    $D\ge e+22$ and size $c\,((n+1)(M+1))^c$ (associativity and the addition of
    constants). -/)]
theorem reconUaddConstAssoc_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (X : BitSeq V) (a b n M e D : ℕ), 1 ≤ e → e + 22 ≤ D → BitSeq.Bounded X n M e →
    DerivesEach hyps D (c * ((n + 1) * (M + 1)) ^ c)
      (BitSeq.eqSeqs (uadd (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat b))
        (uadd X (BitSeq.ofNat (a + b))) n) := by
  obtain ⟨c₁, hAs⟩ := uaddAssocLaw_derivable.{u}
  obtain ⟨c₂, hOn⟩ := ofNatAddLaw_derivable.{u}
  obtain ⟨c₃, hGr⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps X a b n M e D he hD hX =>
    DerivesEach.mono_bounds ?core le_rfl (hc n M)⟩
  case core =>
    have hX₁ : BitSeq.Bounded X n (M + 1) e := hX.mono_bdd
    have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M + 1) e := fun c =>
      (bounded_ofNat c n).mono_bdd
    have s1 : DerivesEach hyps D _ (BitSeq.eqSeqs
        (uadd (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat b))
        (uadd X (uadd (BitSeq.ofNat a) (BitSeq.ofNat b))) n) :=
      ((hAs X (BitSeq.ofNat a) (BitSeq.ofNat b) n (M + 1) e hX₁ (hC a) (hC b)).of_le (d' := D)
        (by omega) le_rfl).apply_nil rfl
    have on : DerivesEach hyps D _ (BitSeq.eqSeqs (uadd (BitSeq.ofNat a : BitSeq V)
        (BitSeq.ofNat b)) (BitSeq.ofNat (a + b)) n) :=
      (((hOn V a b n).of_le (d' := D) (by omega) le_rfl).apply_nil rfl).left
    have s2 := hGr hyps X X (uadd (BitSeq.ofNat a) (BitSeq.ofNat b)) (BitSeq.ofNat (a + b)) n
      (uaddSize n (M + 1)) (e + 7) D _ _ hX₁.lift_uadd hX₁.lift_uadd
      (bounded_uadd_common (hC a) (hC b)) (hC (a + b)).lift_uadd (by omega)
      (DerivesEach.eqSeqs_refl hX₁).mono_depth on
    have fin := s1.eqSeqs_trans s2
    exact fin
  case hf => poly_bdd

-- GENERAL:
@[blueprint "aux:arithimpl-prec-umodc-addmul"
  (statement := /-- \emph{A constant changed by a multiple of the modulus.} There is $c$ such
    that: for $Q\ge1$, $n\ge2$, constants $a<2^{n-2}$ and $k$ with $kQ<2^{n-1}$ and an
    $(n,M,e)$-bounded $X$ ($e\ge1$) with $X_i\Rightarrow$ for $n-2\le i<n$ (size $s$):
    $[X+\underline{a+kQ}]^n_Q\equiv_n[X+\underline a]^n_Q$ is derivable with depth
    $D\ge e+31$ and size $c\,((N+1)(M+s+1))^c$, for $n,\lfloor2^n/Q\rfloor\le N$. -/)]
theorem reconUmodC_addMul_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V)) (Q n : ℕ)
    (X : BitSeq V) (a k N M e D s : ℕ), 1 ≤ Q → 2 ≤ n → n ≤ N → 2 ^ n / Q ≤ N → 1 ≤ e →
    e + 31 ≤ D → a < 2 ^ (n - 2) → k * Q < 2 ^ (n - 1) → BitSeq.Bounded X n M e →
    DerivesEach hyps D s (BitSeq.zeroSeqs X (n - 2) n) →
    DerivesEach hyps D (c * ((N + 1) * (M + s + 1)) ^ c)
      (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat (a + k * Q))))
        (umodC Q n (uadd X (BitSeq.ofNat a))) n) := by
  obtain ⟨c₁, hUh⟩ := uaddHighLaw_derivable.{u}
  obtain ⟨c₂, hAm⟩ := umodAddMulLaw_derivable.{u}
  obtain ⟨c₃, hA2⟩ := reconUaddConstAssoc_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps Q n X a k N M e D s hQ hn hnN
    hKN he hD ha hk hX hz => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=M+s+N$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s + N := ⟨_, rfl⟩
    refine DerivesEach.mono_bounds ?core le_rfl (hc n N (M + s) M₁ hnN hM₁.le)
    obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 2 ^ n / Q := ⟨_, rfl⟩
    rw [← hK₀] at hKN
    have hX₁ : BitSeq.Bounded X n (M₁ + 1) e := hX.mono_bdd
    have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n (M₁ + 1) e := fun c =>
      (bounded_ofNat c n).mono_bdd
    have hU := bounded_uadd_common hX₁ (hC a)
    have hz₁ := hz.mono_bounds le_rfl (by omega : s ≤ M₁)
    /-- The sum $X+\underline a$ has no bit $n-1$. -/
    have z2 : DerivesEach hyps D 2 (BitSeq.zeroSeqs (BitSeq.ofNat a : BitSeq V) (n - 2) n) :=
      DerivesEach.zeroSeqs fun i hi _ => Derives.bot_nil.mono_depth.zero_congr
        (ofNat_eq_bot ha hi).symm
    have zU : DerivesEach hyps D _ (BitSeq.zeroSeqs (uadd X (BitSeq.ofNat a)) (n - 1) n) :=
      ((hUh X (BitSeq.ofNat a) (n - 2) n (M₁ + 1) e hX₁ (hC a)).apply (r := 2 * n) (by omega)
        (length_uaddHighLaw_hyps X _ (n - 2) le_rfl) (hz₁.append z2)).left.zeroSeqs_mono
          (by omega) le_rfl
    /-- The multiple of $Q$ is absorbed; the two constants are added. -/
    have m1 : DerivesEach hyps D _ (BitSeq.eqSeqs
        (umodC Q n (uadd (uadd X (BitSeq.ofNat a)) (BitSeq.ofNat (k * Q))))
        (umodC Q n (uadd X (BitSeq.ofNat a))) n) :=
      ((hAm Q n (uadd X (BitSeq.ofNat a)) k (uaddSize n (M₁ + 1)) (e + 7) hQ (by omega) hk
        hU).of_le (d' := D) (by omega)
        (polyBound_mono (n' := n + M₁) (by rw [← hK₀]; omega) le_rfl)).apply (r := n) le_rfl
        (reconLength_umodAddMul_hyps _ _ _ _) zU
    have a2 := hA2 hyps X a (k * Q) n (M₁ + 1) e D he (by omega) hX₁
    have cg := DerivesEach.umodC_congr Q (n' := n) (m := M₁) a2
      (bounded_uadd_common hU (hC (k * Q)).lift_uadd)
      (bounded_uadd_common hX₁ (hC (a + k * Q))).lift_uadd (by omega) (by rw [← hK₀]; omega)
      (by omega : e + 7 + 7 + 11 ≤ D)
    have fin := cg.eqSeqs_symm.eqSeqs_trans m1
    exact fin
  case hf => poly_bdd

-- GENERAL:
@[blueprint "aux:arithimpl-prec-umodc-addconst-congr"
  (statement := /-- \emph{Congruent numbers plus a constant are congruent.} There is $c$ such
    that: for $Q\ge1$, $n\ge2$, a constant $a<2^{n-2}$ and $(n,M,e)$-bounded $X,Y$ ($e\ge1$):
    from $X_i\Rightarrow$, $Y_i\Rightarrow$ ($n-2\le i<n$) and
    $[X]^n_Q\equiv_n[Y]^n_Q$ (sizes $s_1,s_2,s_3$),
    $[X+\underline a]^n_Q\equiv_n[Y+\underline a]^n_Q$ is derivable with depth $D\ge e+44$
    and size $c\,((N+1)(M+s_1+s_2+s_3+1))^c$, for $n,\lfloor2^n/Q\rfloor\le N$ (addition
    modulo $Q$, twice). -/)]
theorem reconUmodC_addConst_congr_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (Q n : ℕ) (X Y : BitSeq V) (a N M e D s₁ s₂ s₃ : ℕ), 1 ≤ Q → 2 ≤ n → n ≤ N →
    2 ^ n / Q ≤ N → 1 ≤ e → e + 44 ≤ D → a < 2 ^ (n - 2) → BitSeq.Bounded X n M e →
    BitSeq.Bounded Y n M e → DerivesEach hyps D s₁ (BitSeq.zeroSeqs X (n - 2) n) →
    DerivesEach hyps D s₂ (BitSeq.zeroSeqs Y (n - 2) n) →
    DerivesEach hyps D s₃ (BitSeq.eqSeqs (umodC Q n X) (umodC Q n Y) n) →
    DerivesEach hyps D (c * ((N + 1) * (M + s₁ + s₂ + s₃ + 1)) ^ c)
      (BitSeq.eqSeqs (umodC Q n (uadd X (BitSeq.ofNat a)))
        (umodC Q n (uadd Y (BitSeq.ofNat a))) n) := by
  obtain ⟨c₁, hAd⟩ := umodAddLaw_derivable.{u}
  obtain ⟨c₂, hGr⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps Q n X Y a N M e D s₁ s₂ s₃ hQ
    hn hnN hKN he hD ha hX hY hzX hzY hXY => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=M+s_1+s_2+s_3+N$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + s₃ + N := ⟨_, rfl⟩
    refine DerivesEach.mono_bounds ?core le_rfl (hc n N (M + s₁ + s₂ + s₃) M₁ hnN hM₁.le)
    obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 2 ^ n / Q := ⟨_, rfl⟩
    have hKM : 2 ^ n / Q ≤ M₁ := by omega
    have hX₁ : BitSeq.Bounded X n (M₁ + 1) e := hX.mono_bdd
    have hY₁ : BitSeq.Bounded Y n (M₁ + 1) e := hY.mono_bdd
    have hA₁ : BitSeq.Bounded (BitSeq.ofNat a : BitSeq V) n (M₁ + 1) e :=
      (bounded_ofNat a n).mono_bdd
    have hmod : ∀ Z : BitSeq V, BitSeq.Bounded Z n (M₁ + 1) e →
        BitSeq.Bounded (umodC Q n Z) n (indUmodCSize M₁ (M₁ + 1)) (e + 10) := fun Z hZ j _ =>
      size_depth_umodC_le (m := M₁) hZ (by omega) he (by omega) hKM j
    have z : DerivesEach hyps D 2 (BitSeq.zeroSeqs (BitSeq.ofNat a : BitSeq V) (n - 2) n) :=
      DerivesEach.zeroSeqs fun i hi _ => Derives.bot_nil.mono_depth.zero_congr
        (ofNat_eq_bot ha hi).symm
    /-- Addition modulo $Q$ for $X+\underline a$ and for $Y+\underline a$; congruence in
    between. -/
    have uX := ((hAd Q n X (BitSeq.ofNat a) (M₁ + 1) e hQ hn hX₁ hA₁).of_le (d' := D) (by omega)
      (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 2 * n) le_rfl
        (length_zeroSeqs_append_le X _ (n - 2) n)
        ((hzX.mono_bounds le_rfl (by omega : s₁ ≤ M₁)).append z)
    have uY := ((hAd Q n Y (BitSeq.ofNat a) (M₁ + 1) e hQ hn hY₁ hA₁).of_le (d' := D) (by omega)
      (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 2 * n) le_rfl
        (length_zeroSeqs_append_le Y _ (n - 2) n)
        ((hzY.mono_bounds le_rfl (by omega : s₂ ≤ M₁)).append z)
    have cg1 := hGr hyps (umodC Q n X) (umodC Q n Y) (umodC Q n (BitSeq.ofNat a))
      (umodC Q n (BitSeq.ofNat a)) n (indUmodCSize M₁ (M₁ + 1)) (e + 10) D _ _ (hmod X hX₁)
      (hmod Y hY₁) (hmod _ hA₁) (hmod _ hA₁) (by omega)
      (hXY.mono_bounds le_rfl (by omega : s₃ ≤ M₁))
      (DerivesEach.eqSeqs_refl (hmod _ hA₁)).mono_depth
    have cg2 := DerivesEach.umodC_congr Q (n' := n) (m := M₁) cg1
      (bounded_uadd_common (hmod X hX₁) (hmod _ hA₁))
      (bounded_uadd_common (hmod Y hY₁) (hmod _ hA₁)) (by omega) hKM
      (by omega : e + 10 + 7 + 11 ≤ D)
    have fin := (uX.eqSeqs_trans cg2).eqSeqs_trans uY.eqSeqs_symm
    exact fin
  case hf => poly_bdd

/-! ### The reconstruction is additive modulo `Q` -/

-- HINT: [C] no template; arithmetic of `Nat.div` and `Nat.mod` by the variable `Q` (`omega` does
-- HINT: not handle them: use the lemmas). `Nat.div_add_mod' (m k : ℕ) : m / k * k + m % k = m`
-- HINT: gives the two equations after `omega`-free rearrangement (`Nat.add_assoc`, `Nat.add_comm`).
-- HINT: Both quotients are `≤ 1`: `Nat.div_lt_of_lt_mul : m < n * k → m / n < k` with
-- HINT: `a + δ < Q * 2`; hence `(a + δ) / Q * Q ≤ Q` (`Nat.mul_le_mul_right`, `Nat.one_mul`).
-- HINT: `Nat.mod_lt : ∀ (x : ℕ) {y : ℕ}, 0 < y → x % y < y`. From `hQ`: `Q < 2 ^ (n - 2)`, and
-- HINT: `2 ^ (n - 2) ≤ 2 ^ (n - 1)` (`Nat.pow_le_pow_right : n > 0 → m ≤ k → n ^ m ≤ n ^ k`).
@[blueprint "aux:arithimpl-prec-shift-consts"
  (statement := /-- \emph{The constants of one step of the additivity of the reconstruction.}
    For $a,\delta,D<Q$ with $2Q\le2^{n-2}$, $n\ge2$, and $T=D+a+\delta$:
    $D+(a+\delta)\bmod Q+\lfloor(a+\delta)/Q\rfloor Q=T$,
    $a+(\delta+D)\bmod Q+\lfloor(\delta+D)/Q\rfloor Q=T$; the two multiples of $Q$ are below
    $2^{n-1}$, and $D+(a+\delta)\bmod Q$, $a+(\delta+D)\bmod Q$, $(a+\delta)\bmod Q$ are
    below $2^{n-2}$. -/)]
theorem reconShift_consts {a δ Dj Q n : ℕ} (ha : a < Q) (hδ : δ < Q) (hD : Dj < Q)
    (hQ : 2 * Q ≤ 2 ^ (n - 2)) (hn : 2 ≤ n) :
    Dj + (a + δ) % Q + (a + δ) / Q * Q = Dj + a + δ ∧
      a + (δ + Dj) % Q + (δ + Dj) / Q * Q = Dj + a + δ ∧ (a + δ) / Q * Q < 2 ^ (n - 1) ∧
      (δ + Dj) / Q * Q < 2 ^ (n - 1) ∧ Dj + (a + δ) % Q < 2 ^ (n - 2) ∧
      a + (δ + Dj) % Q < 2 ^ (n - 2) ∧ (a + δ) % Q < 2 ^ (n - 2) := by
  have hQpos : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · subst h; simp at ha
    · exact h
  have h2n : 2 ^ (n - 2) ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQlt : Q < 2 ^ (n - 2) := by
    have : Q < 2 * Q := by omega
    exact lt_of_lt_of_le this hQ
  have hQlt1 : Q < 2 ^ (n - 1) := lt_of_lt_of_le hQlt h2n
  have hmod1 : (a + δ) % Q < Q := Nat.mod_lt _ hQpos
  have hmod2 : (δ + Dj) % Q < Q := Nat.mod_lt _ hQpos
  have hdiv1 : (a + δ) / Q ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hQpos]
    omega
  have hdiv2 : (δ + Dj) / Q ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hQpos]
    omega
  have hmul1 : (a + δ) / Q * Q ≤ Q := by
    have := Nat.mul_le_mul_right Q hdiv1
    simpa using this
  have hmul2 : (δ + Dj) / Q * Q ≤ Q := by
    have := Nat.mul_le_mul_right Q hdiv2
    simpa using this
  have e1 : (a + δ) / Q * Q + (a + δ) % Q = a + δ := Nat.div_add_mod' _ _
  have e2 : (δ + Dj) / Q * Q + (δ + Dj) % Q = δ + Dj := Nat.div_add_mod' _ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

@[blueprint "aux:arithimpl-prec-shift-step"
  (statement := /-- \emph{One step of the additivity of the reconstruction, in a decided
    case.} There is $c$ such that the following holds. Let $\mathbf q$ be a basis with product
    $Q$, $p$ a prime of it, $L$ a list of fewer than $|\mathbf q|$ primes of it, $n\ge2$ a
    horizon with $t(Q-1)+1\le2^{n-2}$ and $2Q\le2^{n-2}$; write $A_L$, $A'_L$ for the sums of
    the selected constants of the families $\rho^{(x)}$, resp. of the shifted families
    $\rho^{(x)}\oplus_xd_x$, over $x\in L$, and $D_L=\sum_{x\in L}w_x(d_x)\bmod Q$. If
    $\rho^{(p)}$ is decided as the indicator family of $r<p$, and $A_L,A'_L<_n
    \underline{|L|(Q-1)+1}$ and $[A'_L]^n_Q\equiv_n[A_L+\underline{D_L}]^n_Q$ are derivable
    (depth $D\ge e+63$), then
    $[A'_{(p,L)}]^n_Q\equiv_n[A_{(p,L)}+\underline{D_{(p,L)}}]^n_Q$ is derivable with depth
    $D$ and size polynomial in $N$, $M$ and the sizes of the given derivations. -/)]
theorem reconShift_step_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (qs : List ℕ) (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ) (p : ℕ) (L : List ℕ)
    (r n N M e D t s₁ s₂ s₃ : ℕ), CRT.IsBasis qs → p ∈ qs → (∀ x ∈ L, x ∈ qs) →
    L.length + 1 ≤ qs.length → r < p → 2 ≤ n →
    qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) → 2 * qs.prod ≤ 2 ^ (n - 2) → n ≤ N →
    2 ^ sumBlock qs.length ≤ N → (∀ x ∈ qs, x ≤ N) → 2 ^ n / qs.prod ≤ N → e + 63 ≤ D →
    (∀ x ∈ qs, ∀ i < x, (ρ x i).size ≤ M ∧ (ρ x i).depth ≤ e) →
    (∀ i < p, Derives hyps D t (decSeq (i = r) (ρ p i))) →
    Derives hyps D s₁ ([] ⟹ [ult (usumB (sumBlock qs.length)
      (L.map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
      (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) →
    Derives hyps D s₂ ([] ⟹ [ult (usumB (sumBlock qs.length)
      (L.map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))))
      (BitSeq.ofNat (L.length * (qs.prod - 1) + 1)) n]) →
    DerivesEach hyps D s₃ (BitSeq.eqSeqs
      (umodC qs.prod n (usumB (sumBlock qs.length)
        (L.map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x)))))
      (umodC qs.prod n (uadd (usumB (sumBlock qs.length)
        (L.map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
        (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) →
    DerivesEach hyps D (c * ((N + 1) * (M + t + s₁ + s₂ + s₃ + 1)) ^ c)
      (BitSeq.eqSeqs
        (umodC qs.prod n (usumB (sumBlock qs.length)
          ((p :: L).map fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x)))))
        (umodC qs.prod n (uadd (usumB (sumBlock qs.length)
          ((p :: L).map fun x => selSeq x (CRT.crtMul qs x) (ρ x)))
          (BitSeq.ofNat (((p :: L).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) := by
  obtain ⟨c₁, hA⟩ := selSum_cons_derivesEach.{u}
  obtain ⟨c₂, hU⟩ := reconUltConst_uadd_derivesEach.{u}
  obtain ⟨c₃, hK⟩ := reconUmodC_addConst_congr_derivesEach.{u}
  obtain ⟨c₄, hCa⟩ := reconUaddConstAssoc_derivesEach.{u}
  obtain ⟨c₅, hCm⟩ := reconUmodC_addMul_derivesEach.{u}
  obtain ⟨c₆, hGr⟩ := uaddCongr_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps qs ρ d p L r n N M e D t s₁
    s₂ s₃ hqs hp hL hL1 hr hn hcst h2Q hnN hbN hpN hKN hD hρ hst h₁ h₂ h₃ => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=M+t+s_1+s_2+s_3+N$. Notation: $w=w_p$,
    $a=w(r)$, $\delta=w(d_p)$, $a'=w((r+d_p)\bmod p)=(a+\delta)\bmod Q$, $D=D_L$,
    $D'=D_{(p,L)}=(\delta+D)\bmod Q$, $T=D+a+\delta$. The sums are $(n,K,e+12)$-bounded. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + t + s₁ + s₂ + s₃ + N := ⟨_, rfl⟩
    refine DerivesEach.mono_bounds ?core le_rfl (hc n N (M + t + s₁ + s₂ + s₃) M₁ hnN hM₁.le)
    have hD1 : ((p :: L).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod =
        (CRT.crtMul qs p (d p) + (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) %
          qs.prod := by
      rw [List.map_cons, List.sum_cons, Nat.add_mod_mod]
    rw [hD1]
    have hQ := hqs.prod_pos
    have hpos : ∀ x ∈ qs, 0 < x := fun x hx => (hqs.prime x hx).pos
    have hp0 := hpos p hp
    have hb1 : 1 ≤ sumBlock qs.length := one_le_sumBlock _
    have hbt : qs.length ≤ 2 ^ sumBlock qs.length := le_two_pow_sumBlock _
    have hpM : ∀ x ∈ qs, x ≤ M₁ := fun x hx => (hpN x hx).trans (by omega)
    have hKM : 2 ^ n / qs.prod ≤ M₁ := by omega
    have hsq : M₁ ≤ M₁ * M₁ + 1 := (Nat.le_mul_self M₁).trans (Nat.le_succ _)
    have hρ₁ : ∀ x ∈ qs, ∀ i < x, (ρ x i).size ≤ M₁ ∧ (ρ x i).depth ≤ e := fun x hx i hi =>
      bdd_mono (hρ x hx i hi)
    have hρ₁' : ∀ x ∈ qs, ∀ i < x, (shiftInd x (d x) (ρ x) i).size ≤ M₁ ∧
        (shiftInd x (d x) (ρ x) i).depth ≤ e := fun x hx i _ =>
      hρ₁ x hx _ (Nat.mod_lt _ (hpos x hx))
    have hst₁ : ∀ i < p, Derives hyps D M₁ (decSeq (i = r) (ρ p i)) := fun i hi =>
      (hst i hi).mono_bounds le_rfl (by omega)
    have hst₁' : ∀ i < p, Derives hyps D M₁
        (decSeq (i = (r + d p) % p) (shiftInd p (d p) (ρ p) i)) := fun i hi =>
      Derives.decSeq_shiftInd (d p) hst₁ hr hi
    obtain ⟨K, hK'⟩ : ∃ K, K = 12 * (M₁ * M₁ * (2 * (M₁ * M₁ * (M₁ * M₁ + 1)) + 4) + 1 + 1) *
        n ^ 2 + 1 := ⟨_, rfl⟩
    let Sel : ℕ → BitSeq V := fun x => selSeq x (CRT.crtMul qs x) (ρ x)
    let Sel' : ℕ → BitSeq V := fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))
    have hSL : ∀ Ls : List ℕ, (∀ x ∈ Ls, x ∈ qs) → Ls.length ≤ qs.length →
        BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel)) n K (e + 12) := fun Ls h1 h2 =>
      (bounded_selSum hρ₁ h1 hpM (by omega) (by omega)).mono_bdd
    have hSL' : ∀ Ls : List ℕ, (∀ x ∈ Ls, x ∈ qs) → Ls.length ≤ qs.length →
        BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel')) n K (e + 12) := fun Ls h1 h2 =>
      (bounded_selSum (ρ := fun x => shiftInd x (d x) (ρ x)) hρ₁' h1 hpM (by omega)
        (by omega)).mono_bdd
    have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 12) := fun c =>
      (bounded_ofNat c n).mono_bdd
    have hLq : L.length ≤ qs.length := by omega
    have hpL : ∀ x ∈ p :: L, x ∈ qs := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hp
      · exact hL x hx
    have hpLq : (p :: L).length ≤ qs.length := by
      simp only [List.length_cons]
      omega
    have hXs : ∀ Y ∈ L.map Sel,
        BitSeq.Bounded Y (n + 2 * sumBlock qs.length) (M₁ * M₁ + 1) (e + 1) := fun Y hY => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hY
      exact fun i _ => reconSel_bdd (hρ₁ x (hL x hx)) (hpM x (hL x hx)) _ i
    have hXs' : ∀ Y ∈ L.map Sel',
        BitSeq.Bounded Y (n + 2 * sumBlock qs.length) (M₁ * M₁ + 1) (e + 1) := fun Y hY => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hY
      exact fun i _ => reconSel_bdd (hρ₁' x (hL x hx)) (hpM x (hL x hx)) _ i
    /-- The constants. -/
    obtain ⟨hT1, hT2, hk1, hk2, hc1, hc2, ha''⟩ := reconShift_consts
      (a := CRT.crtMul qs p r) (δ := CRT.crtMul qs p (d p))
      (Dj := (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) (n := n)
      (CRT.crtMul_lt hQ p r) (CRT.crtMul_lt hQ p (d p)) (Nat.mod_lt _ hQ) h2Q hn
    have hDle : (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod ≤ qs.prod - 1 :=
      Nat.le_sub_one_of_lt (Nat.mod_lt _ hQ)
    have hcU := selSum_ult_consts (len := L.length) (ℓ := qs.length) (Q₁ := qs.prod - 1)
      (w := (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) (n := n) hL1 hcst hDle hn
    /-- The new summands are constants: $A'_{(p,L)}\equiv_nA'_L+\underline{a'}$ and
    $A_{(p,L)}\equiv_nA_L+\underline a$. -/
    have hA1 : DerivesEach hyps D _ (BitSeq.eqSeqs
        (usumB (sumBlock qs.length) ((p :: L).map Sel'))
        (uadd (usumB (sumBlock qs.length) (L.map Sel'))
          (BitSeq.ofNat ((CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod))) n) :=
      (hA hyps (sumBlock qs.length) p (CRT.crtMul qs p) (shiftInd p (d p) (ρ p)) (L.map Sel')
        ((r + d p) % p) n M₁ (M₁ * M₁ + 1) e D _ hb1
        (by
          rw [List.length_map]
          omega) (Nat.mod_lt _ hp0) (by omega) (hpM p hp) (by omega) (by omega)
        (fun i hi => bdd_mono (hρ₁' p hp i hi) hsq le_rfl) hXs' hst₁').of_eq (by
          rw [CRT.crtMul_add hp r (d p)]
          rfl)
    have hA2 : DerivesEach hyps D _ (BitSeq.eqSeqs
        (usumB (sumBlock qs.length) ((p :: L).map Sel))
        (uadd (usumB (sumBlock qs.length) (L.map Sel)) (BitSeq.ofNat (CRT.crtMul qs p r))) n) :=
      hA hyps (sumBlock qs.length) p (CRT.crtMul qs p) (ρ p) (L.map Sel) r n M₁ (M₁ * M₁ + 1) e D
        _ hb1
        (by
          rw [List.length_map]
          omega) hr (by omega) (hpM p hp) (by omega) (by omega)
        (fun i hi => bdd_mono (hρ₁ p hp i hi) hsq le_rfl) hXs hst₁
    /-- The magnitudes: $A_L$, $A_L+\underline D$ and $A'_L$ have no bits from $n-2$ on. -/
    have hU1 := hU hyps (usumB (sumBlock qs.length) (L.map Sel)) (L.length * (qs.prod - 1) + 1)
      ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) n K (e + 12) D _ hn hcU.1 hcU.2.1
      (by omega) (by omega) (hSL L hL hLq) (h₁.mono_bounds le_rfl (by omega : s₁ ≤ M₁))
    have hU2 := hU hyps (usumB (sumBlock qs.length) (L.map Sel')) (L.length * (qs.prod - 1) + 1)
      0 n K (e + 12) D _ hn (by have := hcU.1; omega) (Nat.two_pow_pos _) (by omega) (by omega)
      (hSL' L hL hLq) (h₂.mono_bounds le_rfl (by omega : s₂ ≤ M₁))
    /-- The chain: $[A'_{(p,L)}]\equiv[A'_L+\underline{a'}]\equiv[(A_L+\underline D)+
    \underline{a'}]\equiv[A_L+\underline{D+a'}]\equiv[A_L+\underline T]\equiv
    [A_L+\underline{a+D'}]\equiv[A_{(p,L)}+\underline{D'}]$. -/
    have c1 := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) hA1
      (hSL' (p :: L) hpL hpLq).lift_uadd (bounded_uadd_common (hSL' L hL hLq) (hC _))
      (by omega) hKM (by omega : e + 12 + 7 + 11 ≤ D)
    have k1 := hK hyps qs.prod n (usumB (sumBlock qs.length) (L.map Sel'))
      (uadd (usumB (sumBlock qs.length) (L.map Sel))
        (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))
      ((CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod) M₁ (uaddSize n K) (e + 12 + 7) D
      _ _ _ hQ hn (by omega) hKM (by omega) (by omega) ha'' (hSL' L hL hLq).lift_uadd
      (bounded_uadd_common (hSL L hL hLq) (hC _)) hU2.left.left hU1.left.right
      (h₃.mono_bounds le_rfl (by omega : s₃ ≤ M₁))
    have a2 := hCa hyps (usumB (sumBlock qs.length) (L.map Sel))
      ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)
      ((CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod) n K (e + 12) D (by omega)
      (by omega) (hSL L hL hLq)
    have c4 := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) a2
      (bounded_uadd_common (bounded_uadd_common (hSL L hL hLq) (hC _)) (hC _).lift_uadd)
      (bounded_uadd_common (hSL L hL hLq) (hC _)).lift_uadd (by omega) hKM
      (by omega : e + 12 + 7 + 7 + 11 ≤ D)
    have cT1 : DerivesEach hyps D _ (BitSeq.eqSeqs
        (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (L.map Sel))
          (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod +
            CRT.crtMul qs p r + CRT.crtMul qs p (d p)))))
        (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (L.map Sel))
          (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod +
            (CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod)))) n) :=
      (hCm hyps qs.prod n (usumB (sumBlock qs.length) (L.map Sel))
        ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod +
          (CRT.crtMul qs p r + CRT.crtMul qs p (d p)) % qs.prod)
        ((CRT.crtMul qs p r + CRT.crtMul qs p (d p)) / qs.prod) M₁ K (e + 12) D _ hQ hn
        (by omega) hKM (by omega) (by omega) hc1 hk1 (hSL L hL hLq) hU1.left.left).of_eq
          (by rw [hT1])
    have cT2 : DerivesEach hyps D _ (BitSeq.eqSeqs
        (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (L.map Sel))
          (BitSeq.ofNat ((L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod +
            CRT.crtMul qs p r + CRT.crtMul qs p (d p)))))
        (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (L.map Sel))
          (BitSeq.ofNat (CRT.crtMul qs p r + (CRT.crtMul qs p (d p) +
            (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod)))) n) :=
      (hCm hyps qs.prod n (usumB (sumBlock qs.length) (L.map Sel))
        (CRT.crtMul qs p r + (CRT.crtMul qs p (d p) +
          (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod)
        ((CRT.crtMul qs p (d p) + (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) /
          qs.prod) M₁ K (e + 12) D _ hQ hn (by omega) hKM (by omega) (by omega) hc2 hk2
        (hSL L hL hLq) hU1.left.left).of_eq (by rw [hT2])
    have a2' := hCa hyps (usumB (sumBlock qs.length) (L.map Sel)) (CRT.crtMul qs p r)
      ((CRT.crtMul qs p (d p) + (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod)
      n K (e + 12) D (by omega) (by omega) (hSL L hL hLq)
    have g8 := hGr hyps (usumB (sumBlock qs.length) ((p :: L).map Sel))
      (uadd (usumB (sumBlock qs.length) (L.map Sel)) (BitSeq.ofNat (CRT.crtMul qs p r)))
      (BitSeq.ofNat ((CRT.crtMul qs p (d p) +
        (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod))
      (BitSeq.ofNat ((CRT.crtMul qs p (d p) +
        (L.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) % qs.prod)) n (uaddSize n K)
      (e + 12 + 7) D _ _ (hSL (p :: L) hpL hpLq).lift_uadd
      (bounded_uadd_common (hSL L hL hLq) (hC _)) (hC _).lift_uadd (hC _).lift_uadd (by omega)
      hA2 (DerivesEach.eqSeqs_refl (hC _)).mono_depth
    have c87 := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) (g8.eqSeqs_trans a2')
      (bounded_uadd_common (hSL (p :: L) hpL hpLq).lift_uadd (hC _).lift_uadd)
      (bounded_uadd_common (hSL L hL hLq) (hC _)).lift_uadd (by omega) hKM
      (by omega : e + 12 + 7 + 7 + 11 ≤ D)
    have fin := ((((c1.eqSeqs_trans k1).eqSeqs_trans c4).eqSeqs_trans
      cT1.eqSeqs_symm).eqSeqs_trans cT2).eqSeqs_trans c87.eqSeqs_symm
    subst hK'
    exact fin
  case hf => poly_bdd

-- PROOF. `n := reconBits qs`, `ρ' q := shiftInd q (d q) (ρ q)`; `A_j`, `A'_j` the sums of the
-- selected constants of `ρ`, `ρ'` over the suffix `L_j` of the basis,
-- `D_j := (Σ_{x ∈ L_j} crtMul qs x (d x)) % Q` (`D_t = CRT.crtRecon qs d`). Unrolled induction
-- over `j ≤ t` with the invariant (`2 n` sequents)
--   `Inv j := umodC Q n A'_j ≡ₙ umodC Q n (uadd A_j (ofNat D_j))`.
-- Base: `uadd A_0 (ofNat 0) ≡ₙ A_0` (`uaddZeroLaw`), congruence of `umodC`.
-- Step (`reconShift_step_derivesEach`): flat case distinction over the family of the new prime
-- `p`; in the case `r`, with `a = w r`, `a' = w ((r + d p) % p) = (a + δ) % Q`, `δ = w (d p)`:
--   `umodC A'_{j+1} ≡ umodC (A'_j + a')`                 (the new summand is a constant)
--   `≡ umodC ((A_j + D_j) + a')`                         (`reconUmodC_addConst_congr_derivesEach`:
--                                                        `umodAddLaw` twice, with `Inv j`)
--   `≡ umodC (A_j + (D_j + a')) ≡ umodC (A_j + T)`       (`T = D_j + a + δ`; a multiple of `Q`:
--                                                        `reconUmodC_addMul_derivesEach`)
--   `≡ umodC (A_j + (a + D_{j+1})) ≡ umodC (A_{j+1} + D_{j+1})`.
-- The magnitudes: `⟹ A_j <ₙ |L_j| (Q - 1) + 1` (`selSum_ult_derives`, for `ρ` and for `ρ'`,
-- which is an indicator family by `Derives.decSeq_shiftInd`), hence `A_j`, `A'_j` and
-- `A_j + D_j` have no bits from `n - 2` on (`reconUltConst_uadd_derivesEach`).
-- End: `umodC (R + D) ≡ umodC (umodC R + umodC D)` (`umodAddLaw`) and `umodC D ≡ₙ D` (`umodIdLaw`;
-- `D < Q` is a closed comparison, `reconUlt_ofNat_derives`).
-- Depth `e + 63`: `umodAddLaw` at the operand `A_j + D_j` of depth `e + 19`.
@[blueprint "lem:arith-prod-reconshift-derivable"
  (statement := /-- \emph{The reconstruction is additive modulo $Q$, in PTK:} for a basis
    $\mathbf q$ with product $Q$ and horizon $n$, families $\rho^{(q)}$ of formulas of size
    $\le M$ and depth $\le e$ and constants $d_q$, the law
    $\mathrm{OneHot}_q(\rho^{(q)})\ (q\in\mathbf q)\vdash F'\equiv_n[F+\underline D]^n_Q$ ($F$,
    $F'$ the reconstructions of $\rho$ and of the shifted families, $D$ the reconstruction of
    the constant vector $d$) is derivable with depth $e+64$ and size
    $c\,((N_{\mathbf q}+1)(M+1))^c$. -/)]
theorem reconShiftLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs : List ℕ)
    (ρ : ℕ → ℕ → Formula V) (d : ℕ → ℕ) (M e : ℕ), CRT.IsBasis qs →
      (∀ q ∈ qs, ∀ r < q, (ρ q r).size ≤ M ∧ (ρ q r).depth ≤ e) →
      (reconShiftLaw qs ρ d).Derivable (e + 64)
        (c * ((reconParam qs + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hSt⟩ := reconShift_step_derivesEach.{u}
  obtain ⟨c₂, hB⟩ := selSum_ult_derives.{u}
  obtain ⟨c₃, hU⟩ := reconUltConst_uadd_derivesEach.{u}
  obtain ⟨c₄, hAd⟩ := umodAddLaw_derivable.{u}
  obtain ⟨c₅, hId⟩ := umodIdLaw_derivable.{u}
  obtain ⟨c₆, hGr⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨c₇, hZe⟩ := uaddZeroLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs ρ d M e hqs hρ => ?main⟩
  case main =>
    /-- The horizon $n=n_{\mathbf q}$ is named; all sizes are expressed in $n$ and
    $M_1=M+N_{\mathbf q}$. Notation: $L_j$ the list of the last $j$ primes, $A_j$, $A'_j$ the
    sums of the selected constants of $\rho$ and of the shifted families over $L_j$
    ($(n,K,e+12)$-bounded), $D_j=\sum_{x\in L_j}w_x(d_x)\bmod Q$. The derivation has depth
    $e+63$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = reconBits qs := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + reconParam qs := ⟨_, rfl⟩
    have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
    obtain ⟨hnN, hlenN, hmemN, hQN⟩ := reconParam_bounds hpos
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (hn.le.trans hnN) hM₁.le)
    have hQ := hqs.prod_pos
    have hn2 : 2 ≤ n := hn ▸ two_le_reconBits qs
    have hcst : qs.length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) := hn ▸ reconBits_slack qs
    have hQ2 : qs.prod ≤ 2 ^ (n - 2) := hn ▸ prod_le_two_pow_reconBits qs
    have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hnM : n ≤ M₁ := (hn.le.trans hnN).trans (by omega)
    have hKM : 2 ^ n / qs.prod ≤ M₁ :=
      (hn ▸ hQN : 2 ^ n / qs.prod ≤ reconParam qs).trans (by omega)
    have hbN : 2 ^ sumBlock qs.length ≤ 2 * M₁ + 2 := (two_pow_sumBlock_le _).trans (by omega)
    have hpM : ∀ p ∈ qs, p ≤ M₁ := fun p hp => (hmemN p hp).trans (by omega)
    have hρ₁ : ∀ p ∈ qs, ∀ r < p, (ρ p r).size ≤ M₁ ∧ (ρ p r).depth ≤ e := fun p hp r hr =>
      bdd_mono (hρ p hp r hr)
    have hρ₁' : ∀ x ∈ qs, ∀ i < x, (shiftInd x (d x) (ρ x) i).size ≤ M₁ ∧
        (shiftInd x (d x) (ρ x) i).depth ≤ e := fun x hx i _ =>
      hρ₁ x hx _ (Nat.mod_lt _ (hpos x hx))
    obtain ⟨Ys, hY0, hYm, hYs, hsub, hlen⟩ := exists_suffix_chain qs
    obtain ⟨K, hK⟩ : ∃ K, K = 12 * ((2 * M₁ + 2) * (2 * M₁ + 2) * (2 * ((2 * M₁ + 2) *
        (2 * M₁ + 2) * ((2 * M₁ + 2) * (2 * M₁ + 2) + 1)) + 4) + 1 + 1) * n ^ 2 + 1 := ⟨_, rfl⟩
    let Sel : ℕ → BitSeq V := fun x => selSeq x (CRT.crtMul qs x) (ρ x)
    let Sel' : ℕ → BitSeq V := fun x => selSeq x (CRT.crtMul qs x) (shiftInd x (d x) (ρ x))
    have hSL : ∀ Ls : List ℕ, (∀ x ∈ Ls, x ∈ qs) → Ls.length ≤ qs.length →
        BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel)) n K (e + 12) := fun Ls h1 h2 =>
      (bounded_selSum (M₁ := 2 * M₁ + 2) (e := e) (fun x hx i hi => bdd_mono (hρ₁ x hx i hi)) h1
        (fun x hx => (hpM x hx).trans (by omega)) (by omega) hbN).mono_bdd
    have hSL' : ∀ Ls : List ℕ, (∀ x ∈ Ls, x ∈ qs) → Ls.length ≤ qs.length →
        BitSeq.Bounded (usumB (sumBlock qs.length) (Ls.map Sel')) n K (e + 12) := fun Ls h1 h2 =>
      (bounded_selSum (ρ := fun x => shiftInd x (d x) (ρ x)) (M₁ := 2 * M₁ + 2) (e := e)
        (fun x hx i hi => bdd_mono (hρ₁' x hx i hi)) h1
        (fun x hx => (hpM x hx).trans (by omega)) (by omega) hbN).mono_bdd
    have hC : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n K (e + 12) := fun c =>
      (bounded_ofNat c n).mono_bdd
    have hYlen : ∀ j, (Ys j).length ≤ qs.length := fun j => (hlen j).2
    have hmodb : ∀ Z : BitSeq V, BitSeq.Bounded Z n (uaddSize n K) (e + 12 + 7) →
        BitSeq.Bounded (umodC qs.prod n Z) n (indUmodCSize M₁ (uaddSize n K)) (e + 12 + 7 + 10) :=
      fun Z hZ j _ => size_depth_umodC_le (m := M₁) hZ
        (by
          have : 1 ≤ K := by omega
          unfold uaddSize
          omega) (by omega) hnM hKM j
    let H : Set (Sequent V) := {H | H ∈ (reconShiftLaw qs ρ d).hyps}
    /-- The hypotheses; the shifted families are indicator families. -/
    have hone : ∀ p ∈ qs, DerivesEach H (e + 64) ((M₁ + 2) * M₁ + 1) (oneHotSeqs (ρ p) p) :=
      fun p hp => (DerivesEach.oneHotSeqs_of_hyps (hyps := H)
        (fun P hP => List.mem_flatMap.2 ⟨p, hp, hP⟩) (hρ₁ p hp) (hpM p hp)).mono_depth
    have hone' : ∀ p ∈ qs, DerivesEach H (e + 64) _ (oneHotSeqs (shiftInd p (d p) (ρ p)) p) :=
      fun p hp => DerivesEach.by_cases_oneHot_decSeq (ρ p) (hone p hp)
        (fun r hr => (hρ₁ p hp r hr).1) (hpos p hp) (hpM p hp) fun b hb hst =>
          DerivesEach.oneHotSeqs_of_decSeq (b := (b + d p) % p) (M := M₁)
            (fun r hr => Derives.decSeq_shiftInd (d p) hst hb hr) (Nat.mod_lt _ (hpos p hp))
            (fun r hr => bdd_mono (hρ₁' p hp r hr)) (hpM p hp)
    /-- The invariant at $j\le t$: $[A'_j]^n_Q\equiv_n[A_j+\underline{D_j}]^n_Q$ ($2n$
    sequents). -/
    let Inv : ℕ → List (Sequent V) := fun j => BitSeq.eqSeqs
      (umodC qs.prod n (usumB (sumBlock qs.length) ((Ys j).map Sel')))
      (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((Ys j).map Sel))
        (BitSeq.ofNat (((Ys j).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n
    have hline : ∀ j i, j ≤ i → DerivesEach (H ∪ {S | ∃ j ≤ i, S ∈ Inv j}) (e + 64) _
        (BitSeq.eqSeqs
          (umodC qs.prod n (usumB (sumBlock qs.length) ((Ys j).map Sel')))
          (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((Ys j).map Sel))
            (BitSeq.ofNat (((Ys j).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) :=
      fun j i hji => (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨j, hji, hS⟩)
        (hmodb _ (hSL' (Ys j) (hsub j) (hYlen j)).lift_uadd)
        (hmodb _ (bounded_uadd_common (hSL (Ys j) (hsub j) (hYlen j)) (hC _)))).mono_depth
    /-- Base: the empty sum plus the constant $0$ is the empty sum. -/
    have hS0 : BitSeq.Bounded (usumB (sumBlock qs.length) ([] : List (BitSeq V))) n K (e + 12) :=
      hSL [] (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
    have z0 : DerivesEach H (e + 64) 2
        (BitSeq.zeroSeqs (BitSeq.ofNat ((([] : List ℕ).map fun x =>
          CRT.crtMul qs x (d x)).sum % qs.prod) : BitSeq V) 0 n) :=
      DerivesEach.zeroSeqs fun i hi _ => Derives.bot_nil.mono_depth.zero_congr
        (ofNat_eq_bot (W := 0) (by simp) hi).symm
    have uz := ((hZe (usumB (sumBlock qs.length) ([] : List (BitSeq V)))
      (BitSeq.ofNat ((([] : List ℕ).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)) n K
      (e + 12) hS0 (hC _)).apply (r := n) (by omega) (length_uaddZeroLaw_hyps _ _ le_rfl)
      z0).left
    have h0 : DerivesEach H (e + 64) _ (Inv 0) :=
      (DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) uz.eqSeqs_symm hS0.lift_uadd
        (bounded_uadd_common hS0 (hC _)) hnM hKM (by omega : e + 12 + 7 + 11 ≤ e + 64)).of_eq (by
          change _ = BitSeq.eqSeqs
            (umodC qs.prod n (usumB (sumBlock qs.length) ((Ys 0).map Sel')))
            (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((Ys 0).map Sel))
              (BitSeq.ofNat (((Ys 0).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n
          rw [hY0]
          rfl)
    /-- Step ($j<t$, $L_{j+1}=(p,L_j)$): flat case distinction over the family of $p$; the
    magnitudes of $A_j$, $A'_j$; one step of the additivity in the decided case. -/
    have hstep' : ∀ j p, j < qs.length → p ∈ qs →
        DerivesEach (H ∪ {S | ∃ i ≤ j, S ∈ Inv i}) (e + 64) _ (BitSeq.eqSeqs
          (umodC qs.prod n (usumB (sumBlock qs.length) ((p :: Ys j).map Sel')))
          (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((p :: Ys j).map Sel))
            (BitSeq.ofNat (((p :: Ys j).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod))))
          n) := fun j p hj hp =>
      DerivesEach.by_cases_oneHot_decSeq (ρ p) ((hone p hp).mono_hyps Set.subset_union_left)
        (fun r hr => (hρ₁ p hp r hr).1) (hpos p hp) (hpM p hp) fun r hr hst =>
          have hcj : (Ys j).length * (qs.prod - 1) + 1 ≤ 2 ^ (n - 2) :=
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hYlen j)) 1).trans hcst
          hSt (insert ([] ⟹ [ρ p r]) (H ∪ {S | ∃ i ≤ j, S ∈ Inv i})) qs ρ d p (Ys j) r n
            (2 * M₁ + 2) M₁ e (e + 64) _ _ _ _ hqs hp (hsub j)
            (by have := (hlen j).1; omega) hr hn2 hcst
            (hn ▸ two_mul_prod_le_two_pow_reconBits
              (List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)))
            (by omega) hbN (fun x hx => (hpM x hx).trans (by omega)) (by omega) (by omega) hρ₁
            hst
            (hB (insert ([] ⟹ [ρ p r]) (H ∪ {S | ∃ i ≤ j, S ∈ Inv i})) qs ρ (Ys j) n
              (2 * M₁ + 2) M₁ e (e + 64) _ hQ hpos (hsub j) (hYlen j) hn2 hcj (by omega) hbN
              (fun x hx => (hpM x hx).trans (by omega)) (by omega) hρ₁
              (fun x hx => (hone x hx).mono_hyps
                (Set.subset_union_left.trans (Set.subset_insert _ _))))
            (hB (insert ([] ⟹ [ρ p r]) (H ∪ {S | ∃ i ≤ j, S ∈ Inv i})) qs
              (fun x => shiftInd x (d x) (ρ x)) (Ys j) n (2 * M₁ + 2) M₁ e (e + 64) _ hQ hpos
              (hsub j) (hYlen j) hn2 hcj (by omega) hbN
              (fun x hx => (hpM x hx).trans (by omega)) (by omega) hρ₁'
              (fun x hx => (hone' x hx).mono_hyps
                (Set.subset_union_left.trans (Set.subset_insert _ _))))
            ((hline j j le_rfl).mono_hyps (Set.subset_insert _ _))
    have hstep : ∀ j < qs.length,
        DerivesEach (H ∪ {S | ∃ i ≤ j, S ∈ Inv i}) (e + 64) _ (Inv (j + 1)) := fun j hj => by
      obtain ⟨p, hp, heq⟩ := hYs j hj
      exact (hstep' j p hj hp).of_eq (by
        change _ = BitSeq.eqSeqs
          (umodC qs.prod n (usumB (sumBlock qs.length) ((Ys (j + 1)).map Sel')))
          (umodC qs.prod n (uadd (usumB (sumBlock qs.length) ((Ys (j + 1)).map Sel))
            (BitSeq.ofNat (((Ys (j + 1)).map fun x => CRT.crtMul qs x (d x)).sum % qs.prod))))
          n
        rw [heq])
    /-- The last invariant: $[R']^n_Q\equiv_n[R+\underline D]^n_Q$. -/
    have hQ' : DerivesEach (H ∪ {S | ∃ j ≤ qs.length, S ∈ Inv j}) (e + 64) _ (BitSeq.eqSeqs
        (umodC qs.prod n (usumB (sumBlock qs.length) (qs.map Sel')))
        (umodC qs.prod n (uadd (usumB (sumBlock qs.length) (qs.map Sel))
          (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))) n) :=
      (hline qs.length qs.length le_rfl).of_eq (by rw [hYm])
    have inv := DerivesEach.of_invariant Inv qs.length (ℓ := 2 * n)
      (fun j _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ'
    have inv' := inv.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (show qs.length ≤ M₁ by omega)) _) _)
    /-- The end: $[R+\underline D]\equiv[[R]+[\underline D]]$ (addition modulo $Q$; the
    magnitude of $R$), and $[\underline D]\equiv_n\underline D$ because $D<Q$. -/
    have hDQ : (qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod < qs.prod :=
      Nat.mod_lt _ hQ
    have hBq := hB H qs ρ qs n (2 * M₁ + 2) M₁ e (e + 64) _ hQ hpos (fun _ h => h) le_rfl hn2
      hcst (by omega) hbN (fun x hx => (hpM x hx).trans (by omega)) (by omega) hρ₁ hone
    have zR := (hU H (usumB (sumBlock qs.length) (qs.map Sel)) (qs.length * (qs.prod - 1) + 1)
      0 n K (e + 12) (e + 64) _ hn2 (by omega) (Nat.two_pow_pos _) (by omega) (by omega)
      (hSL qs (fun _ h => h) le_rfl) hBq).left.left
    have zD : DerivesEach H (e + 64) 2 (BitSeq.zeroSeqs
        (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) : BitSeq V)
        (n - 2) n) :=
      DerivesEach.zeroSeqs fun i hi _ => Derives.bot_nil.mono_depth.zero_congr
        (ofNat_eq_bot (lt_of_lt_of_le hDQ hQ2) hi).symm
    have uA := ((hAd qs.prod n (usumB (sumBlock qs.length) (qs.map Sel))
      (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)) K (e + 12) hQ hn2
      (hSL qs (fun _ h => h) le_rfl) (hC _)).of_le (d' := e + 64) (by omega)
      (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 2 * n) le_rfl
        (length_zeroSeqs_append_le _ _ (n - 2) n) (zR.append zD)
    have uI := ((hId qs.prod n
      (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod) : BitSeq V) K
      (e + 12) hQ (lt_of_le_of_lt hQ2 hlt) (hC _)).of_le (d' := e + 64) (by omega)
      (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 1) le_rfl le_rfl
        (DerivesEach.single (reconUlt_ofNat_derives (hyps := H) (D := e + 64)
          (by
            rw [Nat.mod_eq_of_lt (lt_trans hDQ (lt_of_le_of_lt hQ2 hlt)),
              Nat.mod_eq_of_lt (lt_of_le_of_lt hQ2 hlt)]
            exact hDQ) (by omega)))
    have hCu : ∀ c, BitSeq.Bounded (BitSeq.ofNat c : BitSeq V) n
        (indUmodCSize M₁ (uaddSize n K)) (e + 12 + 7 + 10) := fun c =>
      (bounded_ofNat c n).mono_bdd (by unfold indUmodCSize; omega) (by omega)
    have cg := hGr H (umodC qs.prod n (usumB (sumBlock qs.length) (qs.map Sel)))
      (umodC qs.prod n (usumB (sumBlock qs.length) (qs.map Sel)))
      (umodC qs.prod n (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)))
      (BitSeq.ofNat ((qs.map fun x => CRT.crtMul qs x (d x)).sum % qs.prod)) n
      (indUmodCSize M₁ (uaddSize n K)) (e + 12 + 7 + 10) (e + 64) _ _
      (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd)
      (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd) (hmodb _ (hC _).lift_uadd)
      (hCu _) (by omega)
      (DerivesEach.eqSeqs_refl (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd)).mono_depth uI
    have cg' := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) cg
      (bounded_uadd_common (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd)
        (hmodb _ (hC _).lift_uadd))
      (bounded_uadd_common (hmodb _ (hSL qs (fun _ h => h) le_rfl).lift_uadd) (hCu _)) hnM hKM
      (by omega : e + 12 + 7 + 10 + 7 + 11 ≤ e + 64)
    have fin := (inv'.eqSeqs_trans uA).eqSeqs_trans cg'
    have fin' := Law.Derivable.of_concl_eq (L := reconShiftLaw qs ρ d) fin (by subst hn; rfl)
    subst hK
    exact fin'
  case hf => poly_bdd

/-! ### A number below `Q` is the reconstruction of its residues -/

section UniqueFacts

variable {V : Type u}

-- GENERAL:
@[blueprint "aux:arithimpl-prec-take-bit"
  (statement := /-- The bits of the truncation of $U$ to $k$ bits: $U_i$ for $i<k$ and the
    formula $\bot$ for $i\ge k$. -/)]
theorem reconTake_bit (U : BitSeq V) {k i : ℕ} :
    (i < k → BitSeq.take k U i = U i) ∧ (k ≤ i → BitSeq.take k U i = Formula.bot) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right (not_lt.2 h)⟩

-- GENERAL:
-- HINT: [C] no template. `BitSeq.take b X` is `fun i => if i < b then X i else Formula.bot`
-- HINT: (unfold it). Two cases, `i < k` or `k < i` (from `h`, by `omega`): in the first both
-- HINT: conditions `i < k + 1`, `i < k` hold, in the second both fail (`split_ifs`, and `omega`
-- HINT: for the impossible combinations; the remaining goals are `rfl`).
@[blueprint "aux:arithimpl-prec-take-succ-of-ne"
  (statement := /-- For $i\ne k$ the bit $i$ of the truncation of $U$ to $k+1$ bits is the
    bit $i$ of its truncation to $k$ bits. -/)]
theorem reconTake_succ_of_ne (U : BitSeq V) {k i : ℕ} (h : i ≠ k) :
    BitSeq.take (k + 1) U i = BitSeq.take k U i := by
  unfold BitSeq.take
  by_cases hk : i < k
  · rw [ite_eq_left (by omega), ite_eq_left hk]
  · rw [ite_eq_right (by omega), ite_eq_right hk]

-- GENERAL:
-- HINT: [C] no template in this file (compare `ofNat_eq_bot` in `SumLawsUnsigned.lean`, which
-- HINT: unfolds the same definition). `BitSeq.ofNat c` is `fun i => if c.testBit i then
-- HINT: Formula.top else Formula.bot`; `Nat.testBit_two_pow_self : (2 ^ n).testBit n = true`; the
-- HINT: conditional with a true condition is its first branch (`simp [BitSeq.ofNat]`, or `unfold`
-- HINT: and `rw` with the lemma).
@[blueprint "aux:arithimpl-prec-ofnat-two-pow-self"
  (statement := /-- The bit $k$ of the constant $\underline{2^k}$ is the formula $\top$. -/)]
theorem reconOfNat_two_pow_self (k : ℕ) : (BitSeq.ofNat (2 ^ k) : BitSeq V) k = Formula.top := by
  simp [BitSeq.ofNat, Nat.testBit_two_pow_self]

-- GENERAL:
-- HINT: [C] no template in this file (compare `ofNat_eq_bot` in `SumLawsUnsigned.lean`, which
-- HINT: unfolds the same definition). `BitSeq.ofNat c` is `fun i => if c.testBit i then
-- HINT: Formula.top else Formula.bot`; `Nat.testBit_two_pow_of_ne : n ≠ m → (2 ^ n).testBit m =
-- HINT: false` (mind the direction of the inequality: use `h.symm`); the conditional with a false
-- HINT: condition is its second branch (`simp [BitSeq.ofNat, …]`, or `unfold` and `rw`).
@[blueprint "aux:arithimpl-prec-ofnat-two-pow-of-ne"
  (statement := /-- For $i\ne k$ the bit $i$ of the constant $\underline{2^k}$ is the formula
    $\bot$. -/)]
theorem reconOfNat_two_pow_of_ne {k i : ℕ} (h : i ≠ k) :
    (BitSeq.ofNat (2 ^ k) : BitSeq V) i = Formula.bot := by
  unfold BitSeq.ofNat
  rw [Nat.testBit_two_pow_of_ne h.symm]
  simp

-- GENERAL:
-- HINT: [B] same shape as `bounded_compl` in `SumLawsUnsigned.lean`:
-- HINT: `theorem bounded_compl {X : BitSeq V} {n M e : ℕ} (hX : BitSeq.Bounded X n M e) (B : ℕ) :
-- HINT:   BitSeq.Bounded (BitSeq.compl B X) n (M + 1) (e + 1)`, proved by `intro k hk`, unfolding
-- HINT: the definition, `split_ifs`, and one bound per branch. Here `BitSeq.take k U i` is
-- HINT: `if i < k then U i else Formula.bot`: in the first branch use `hU i hi` (and `omega`); in
-- HINT: the second `Formula.bot` is `thr 1 []`, of size `1` and depth `1` (`Formula.size_thr`,
-- HINT: `Formula.depth_thr`; the tactic `seq_arith` rewrites with both and calls `omega`).
@[blueprint "aux:arithimpl-prec-bounded-take"
  (statement := /-- If $U$ is $(n,M,e)$-bounded, its truncation to $k$ bits is
    $(n,M+1,e+1)$-bounded. -/)]
theorem reconBounded_take {U : BitSeq V} {n M e : ℕ} (hU : BitSeq.Bounded U n M e) (k : ℕ) :
    BitSeq.Bounded (BitSeq.take k U) n (M + 1) (e + 1) := by
  intro i hi
  unfold BitSeq.take
  split_ifs with h
  · obtain ⟨h1, h2⟩ := hU i hi
    exact ⟨by omega, by omega⟩
  · exact ⟨by simp [Formula.size_thr], by simp [Formula.depth_thr]⟩

@[blueprint "aux:arithimpl-prec-resis-zero-bdd"
  (statement := /-- The residue indicators of zero bits (closed formulas) have size $\le6$ and
    depth $\le4$. -/)]
theorem reconResIs_zero_bdd (q r : ℕ) (U : BitSeq V) :
    (resIs q U 0 r).size ≤ 6 ∧ (resIs q U 0 r).depth ≤ 4 :=
  ⟨size_modIs_le q r [], depth_modIs_le q r []⟩

-- HINT: [A] same shape as `reconResAddConst_atoms` above (one `bdd_vecCons (bdd_mono h) <| …` per
-- HINT: entry of the vector, closed by `bdd_vecEmpty`); here the vector has four entries: the bit
-- HINT: `U k` (bounded by `hU k hk`) and three residue indicators of `U`, bounded by
-- HINT: `size_depth_resIs_le (hq : 0 < q) (hX : BitSeq.Bounded X W M e) (hW : W ≤ m) (hqm : q ≤ m)
-- HINT:   (r : ℕ) : (resIs q X W r).size ≤ indResIsSize m M ∧ (resIs q X W r).depth ≤ e + 4` with
-- HINT: `m := M₁`; the operand bounded at the width `W = k + 1`, resp. `k`, is
-- HINT: `hU.mono (h : W ≤ n) le_rfl le_rfl` (`BitSeq.Bounded.mono : BitSeq.Bounded X n M e →
-- HINT: n' ≤ n → M ≤ M' → e ≤ e' → BitSeq.Bounded X n' M' e'`). `bdd_mono` proves its side
-- HINT: conditions by `omega`; give it the targets `(M' := M₁ + indResIsSize M₁ M₁) (e' := e + 4)`.
@[blueprint "aux:arithimpl-prec-unique-mux-atoms"
  (statement := /-- For $1\le q\le M_1$, $k<n\le M_1$ and an $(n,M_1,e)$-bounded $U$: the
    four formulas $U_k$, $[U]^{k+1}_q=r$, $[U]^k_q=r'$, $[U]^k_q=r$ have size
    $\le M_1+\mathrm{indResIsSize}(M_1,M_1)$ and depth $\le e+4$. -/)]
theorem reconUnique_mux_atoms {q : ℕ} {U : BitSeq V} {k n M₁ e : ℕ} (hq : 0 < q)
    (hqM : q ≤ M₁) (hnM : n ≤ M₁) (hk : k < n) (hU : BitSeq.Bounded U n M₁ e) (r r' : ℕ) :
    ∀ v, (![U k, resIs q U (k + 1) r, resIs q U k r', resIs q U k r] v).size ≤
        M₁ + indResIsSize M₁ M₁ ∧
      (![U k, resIs q U (k + 1) r, resIs q U k r', resIs q U k r] v).depth ≤ e + 4 := by
  intro v
  fin_cases v <;>
    simp only []
  · exact ⟨(hU k hk).1.trans (by omega), (hU k hk).2.trans (by omega)⟩
  · exact bdd_mono (size_depth_resIs_le hq (hU.mono (by omega) le_rfl le_rfl) (by omega) hqM r)
      (by omega) (by omega)
  · exact bdd_mono (size_depth_resIs_le hq (hU.mono (by omega) le_rfl le_rfl) (by omega) hqM r')
      (by omega) (by omega)
  · exact bdd_mono (size_depth_resIs_le hq (hU.mono (by omega) le_rfl le_rfl) (by omega) hqM r)
      (by omega) (by omega)

end UniqueFacts

section UniqueConsts

-- HINT: [C] no template. `CRT.crtRecon_congr (h : CRT.IsBasis qs) {r r' : ℕ → ℕ}
-- HINT:   (hrr : ∀ q ∈ qs, r q % q = r' q % q) : CRT.crtRecon qs r = CRT.crtRecon qs r'` with
-- HINT: `r' := fun q => 2 ^ k % q` (the hypothesis is `(Nat.mod_mod _ _).symm`), then
-- HINT: `CRT.crtRecon_mod_self (h : CRT.IsBasis qs) (w : ℕ) :
-- HINT:   CRT.crtRecon qs (fun q => w % q) = w % qs.prod` and `Nat.mod_eq_of_lt hk`.
@[blueprint "aux:arithimpl-prec-crtrecon-two-pow"
  (statement := /-- For a basis with product $Q>2^k$: the reconstruction of the constant
    residue vector $(2^k)_q$ is $2^k$. -/)]
theorem crtRecon_two_pow {qs : List ℕ} (hqs : CRT.IsBasis qs) {k : ℕ} (hk : 2 ^ k < qs.prod) :
    CRT.crtRecon qs (fun _ => 2 ^ k) = 2 ^ k := by
  rw [CRT.crtRecon_congr hqs (r' := fun q => 2 ^ k % q) (fun q _ => (Nat.mod_mod _ _).symm),
    CRT.crtRecon_mod_self hqs, Nat.mod_eq_of_lt hk]

@[blueprint "aux:arithimpl-prec-eval-reconseq-zero"
  (statement := /-- For a basis: under the assignment that makes the formal family members
    $(q,r)$ true exactly for $r=0$ (every residue is $0$), every bit of the formal
    reconstruction is false (its value is the reconstruction of the zero vector, which is
    $0$). -/)]
theorem eval_reconSeq_zero {qs : List ℕ} (hqs : CRT.IsBasis qs) (i : ℕ) :
    (reconSeq qs (fun q r => (Formula.var (q, r) : Formula (ℕ × ℕ))) i).eval
      (fun v => decide (v.2 = 0)) = false := by
  have hval := val_reconSeq (σ := fun v : ℕ × ℕ => decide (v.2 = 0)) hqs
    (ρ := fun q r => Formula.var (q, r)) (r := fun _ => 0)
    (fun q hq => ⟨fun r _ => by simp, (hqs.prime q hq).pos⟩)
    (n := max (reconBits qs) (i + 1)) (le_max_left _ _)
  have hs : ∀ l : List ℕ, (l.map fun q => CRT.crtMul qs q 0).sum = 0 := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, CRT.crtMul_zero]
  have h0 : CRT.crtRecon qs (fun _ => 0) = 0 := by
    unfold CRT.crtRecon CRT.crtSumOf
    rw [hs, Nat.zero_mod]
  have hi : i < max (reconBits qs) (i + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
  have hb := BitSeq.testBit_val (fun v : ℕ × ℕ => decide (v.2 = 0))
    (reconSeq qs fun q r => Formula.var (q, r)) (max (reconBits qs) (i + 1)) i
  rw [hval, h0, Nat.zero_testBit, decide_eq_true hi, Bool.true_and] at hb
  exact hb.symm

end UniqueConsts

section UniqueLaws

variable {V : Type u}

/-- The prefix recurrence when the new bit is false: from `x ⟹` and `u ⟺ mux x a b` conclude
`u ⟺ b`. -/
@[blueprint "aux:arithimpl-prec-muxfalselaw"
  (statement := /-- The law $(x\Rightarrow),\ u\Leftrightarrow\mathrm{mux}(x;a,b)\vdash
    u\Leftrightarrow b$ over four formulas. -/)]
def reconMuxFalseLaw (x u a b : Formula V) : Law V where
  hyps := ([x] ⟹ []) :: Formula.iffSeqs u (mux x a b)
  concl := Formula.iffSeqs u b

/-- The prefix recurrence when the new bit is true: from `⟹ x` and `u ⟺ mux x a b` conclude
`u ⟺ a`. -/
@[blueprint "aux:arithimpl-prec-muxtruelaw"
  (statement := /-- The law $(\Rightarrow x),\ u\Leftrightarrow\mathrm{mux}(x;a,b)\vdash
    u\Leftrightarrow a$ over four formulas. -/)]
def reconMuxTrueLaw (x u a b : Formula V) : Law V where
  hyps := ([] ⟹ [x]) :: Formula.iffSeqs u (mux x a b)
  concl := Formula.iffSeqs u a

/-- If `z` is true, the operands `⊥`, `⊤` are disjoint with disjunction `z`. -/
@[blueprint "aux:arithimpl-prec-bittruelaw"
  (statement := /-- The law $(\Rightarrow z)\vdash(\bot,\top\Rightarrow),\ (\bot\Rightarrow z),
    \ (\top\Rightarrow z),\ (z\Rightarrow\bot,\top)$ over one formula. -/)]
def reconBitTrueLaw (z : Formula V) : Law V where
  hyps := [[] ⟹ [z]]
  concl := uaddDisjointSeqs Formula.bot Formula.top z

@[blueprint "aux:arithimpl-prec-muxfalselaw-valid"
  (statement := /-- The law of the prefix recurrence at a false bit is valid over four
    atoms. -/)]
theorem reconMuxFalseLaw_valid :
    (reconMuxFalseLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-prec-muxtruelaw-valid"
  (statement := /-- The law of the prefix recurrence at a true bit is valid over four
    atoms. -/)]
theorem reconMuxTrueLaw_valid :
    (reconMuxTrueLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-prec-bittruelaw-valid"
  (statement := /-- The law of the operands $\bot,\top$ is valid over one atom. -/)]
theorem reconBitTrueLaw_valid : (reconBitTrueLaw (var 0) : Law (Fin 1)).Valid :=
  Law.valid_of_check (by decide)

@[blueprint "aux:arithimpl-prec-muxfalselaw-subst"
  (statement := /-- The law of the prefix recurrence at a false bit at $x,u,a,b$ is the
    instance of the abstract law. -/)]
theorem reconMuxFalseLaw_subst (x u a b : Formula V) :
    (reconMuxFalseLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![x, u, a, b] =
      reconMuxFalseLaw x u a b := rfl

@[blueprint "aux:arithimpl-prec-muxtruelaw-subst"
  (statement := /-- The law of the prefix recurrence at a true bit at $x,u,a,b$ is the
    instance of the abstract law. -/)]
theorem reconMuxTrueLaw_subst (x u a b : Formula V) :
    (reconMuxTrueLaw (var 0) (var 1) (var 2) (var 3) : Law (Fin 4)).subst ![x, u, a, b] =
      reconMuxTrueLaw x u a b := rfl

@[blueprint "aux:arithimpl-prec-bittruelaw-subst"
  (statement := /-- The law of the operands $\bot,\top$ at a formula $z$ is the instance of
    the abstract law. -/)]
theorem reconBitTrueLaw_subst (z : Formula V) :
    (reconBitTrueLaw (var 0) : Law (Fin 1)).subst ![z] = reconBitTrueLaw z := rfl

@[blueprint "aux:arithimpl-prec-resis-zero-decseq"
  (statement := /-- \emph{The residue of zero bits} (closed formulas): for $q\ge1$ the
    indicator $[U]^0_q=r$ is proved if $r=0$ and refuted otherwise, with depth $D\ge4$ and
    size $78\cdot6^5$ (evaluation). -/)]
theorem reconResIs_zero_decSeq {hyps : Set (Sequent V)} (q r : ℕ) (U : BitSeq V) {D : ℕ}
    (hD : 4 ≤ D) : Derives hyps D (78 * 6 ^ 5) (decSeq (r = 0) (resIs q U 0 r)) := by
  have hv : (modIs q r ([] : List (Formula V))).vars = [] := by
    have h := ofNatAdd_vars_of_subst (V := V) (modIs q r []) PEmpty.elim
    rwa [modIs_subst] at h
  exact Derives.count_of_closed (C := resIs q U 0 r) hv (fun _ => false) (p := r = 0)
    (by
      change (modIs q r ([] : List (Formula V))).eval _ = true ↔ r = 0
      rw [eval_modIs, decide_eq_true_iff]
      simp [eq_comm])
    (reconResIs_zero_bdd q r U).1 ((reconResIs_zero_bdd q r U).2.trans hD) (by omega)

end UniqueLaws

@[blueprint "aux:arithimpl-prec-unique-base"
  (statement := /-- \emph{The reconstruction of the residues of zero bits.} There is $c$ such
    that for a basis $\mathbf q$ with product $Q<2^n$ and $n\ge1$:
    $\mathrm{recon}\bigl(([U]^0_q=r)_{q,r}\bigr)\equiv_n[U^{<0}]^n_Q$ (both sides are zero) is
    derivable with depth $D\ge26$ and size $c\,(N+1)^c$, for
    $n,N_{\mathbf q},\lfloor2^n/Q\rfloor\le N$. (Evaluation in the decided state "every
    residue is $0$"; the truncation to $0$ bits is below $Q$.) -/)]
theorem reconUnique_base_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (qs : List ℕ) (U : BitSeq V) (n N D : ℕ), CRT.IsBasis qs → 1 ≤ n → qs.prod < 2 ^ n →
    n ≤ N → reconParam qs ≤ N → 2 ^ n / qs.prod ≤ N → 26 ≤ D →
    DerivesEach hyps D (c * (N + 1) ^ c)
      (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U 0)
        (umodC qs.prod n (BitSeq.take 0 U)) n) := by
  obtain ⟨c₁, hLo⟩ := ultConstLowLaw_derivable.{u}
  obtain ⟨c₂, hId⟩ := umodIdLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps qs U n N D hqs hn hQlt hnN
    hmN hKN hD => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=N$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = 0 + N := ⟨_, rfl⟩
    refine DerivesEach.mono_bounds ?core le_rfl
      ((hc n N 0 M₁ hnN hM₁.le).trans (le_of_eq (by rw [Nat.zero_add, Nat.mul_one])))
    have hQ := hqs.prod_pos
    have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
    have hKM : 2 ^ n / qs.prod ≤ M₁ := by omega
    have hT : ∀ i, BitSeq.take 0 U i = Formula.bot := fun i => (reconTake_bit U).2 (Nat.zero_le i)
    have bT : BitSeq.Bounded (BitSeq.take 0 U) n 1 1 := fun i _ => by
      rw [hT i]
      exact ⟨by seq_arith, by seq_arith⟩
    /-- The right-hand side: the truncation to $0$ bits is zero, hence below $Q$ and its own
    remainder. -/
    have zT : DerivesEach hyps D 2 (BitSeq.zeroSeqs (BitSeq.take 0 U) 0 n) :=
      DerivesEach.zeroSeqs fun i _ _ => Derives.bot_nil.mono_depth.zero_congr (hT i).symm
    have hlow := (hLo (BitSeq.take 0 U) 0 qs.prod n 1 1 (by omega) hQlt bT).apply
      (r := n) (by omega) (reconLength_ultConstLow_hyps _ _ _ _) zT
    have uI := ((hId qs.prod n (BitSeq.take 0 U) 1 1 hQ hQlt bT).of_le (d' := D) (by omega)
      (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 1) le_rfl le_rfl hlow
    /-- The left-hand side: evaluation of the formal reconstruction in the decided state. -/
    have hF : ∀ i < n, Derives hyps D _ ([reconSeq qs (fun q => resIs q U 0) i] ⟹ []) :=
      fun i _ => (Derives.decSeq_subst_on (U := ℕ × ℕ) (fun v => v.1 ∈ qs ∧ v.2 < v.1)
        (fun v => v.2 = 0) (fun v => resIs v.1 U 0 v.2)
        (reconSeq qs (fun q r => Formula.var (q, r)) i) (p := False) (M := 6) (e := 4)
        (N := indReconSeqSize M₁ 1) (k := 22)
        (fun θ₀ h₀ => (congrFun (reconSeq_subst θ₀ qs _) i).trans
          (congrFun (reconSeq_congr_fam qs fun q hq r hr =>
            (subst_var θ₀ _).trans (h₀ (q, r) ⟨hq, hr⟩)) i))
        (fun v _ => reconResIs_zero_decSeq v.1 v.2 U (by omega))
        (fun v _ => reconResIs_zero_bdd v.1 v.2 U)
        ((size_depth_reconSeq_le (ρ := fun q r => Formula.var (q, r)) (M := 1) (e := 0) hpos
          (by omega) fun q _ r _ => by simp).2 i) (by omega)
        (by rw [eval_reconSeq_zero hqs i]; simp)).of_decSeq_neg not_false
    have bF : ∀ i, (reconSeq qs (fun q => resIs q U 0) i).size ≤ indReconSeqSize M₁ 6 ∧
        (reconSeq qs (fun q => resIs q U 0) i).depth ≤ 4 + 22 :=
      (size_depth_reconSeq_le hpos (by omega) fun q _ r _ => reconResIs_zero_bdd q r U).2
    have fin : DerivesEach hyps D _ (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U 0)
        (umodC qs.prod n (BitSeq.take 0 U)) n) :=
      DerivesEach.eqSeqs fun i hi => DerivesEach.iffSeqs_of_false
        (M := indReconSeqSize M₁ 6 + indUmodCSize M₁ 1) (hF i hi)
        ((uI.eqSeqs_bit hi).iff_mp.cut_append_le (Γ₁ := [_]) (Δ₁ := []) (Γ₂ := []) (Δ₂ := [])
          (Derives.bot_nil.mono_depth.zero_congr (hT i).symm))
        (bdd_mono (bF i))
        (bdd_mono (size_depth_umodC_le (m := M₁) bT le_rfl le_rfl (by omega) hKM i))
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-prec-unique-step-false"
  (statement := /-- \emph{One more bit, false.} There is $c$ such that: for a basis
    $\mathbf q$ with product $Q$, an $(n,M,e)$-bounded $U$ and $k<n$: from $U_k\Rightarrow$
    and $\mathrm{recon}\bigl(([U]^k_q=r)_{q,r}\bigr)\equiv_n[U^{<k}]^n_Q$ (sizes $s_1,s_2$),
    $\mathrm{recon}\bigl(([U]^{k+1}_q=r)_{q,r}\bigr)\equiv_n[U^{<k+1}]^n_Q$ is derivable with
    depth $D\ge e+26$ and size $c\,((N+1)(M+s_1+s_2+1))^c$, for
    $n,N_{\mathbf q},\lfloor2^n/Q\rfloor\le N$ (the prefix recurrence collapses; congruence of
    the reconstruction in its families and of the reduction in its operand). -/)]
theorem reconUnique_stepFalse_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (qs : List ℕ) (U : BitSeq V) (k n N M e D s₁ s₂ : ℕ), CRT.IsBasis qs → k < n → n ≤ N →
    reconParam qs ≤ N → 2 ^ n / qs.prod ≤ N → e + 26 ≤ D → BitSeq.Bounded U n M e →
    Derives hyps D s₁ ([U k] ⟹ []) →
    DerivesEach hyps D s₂ (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U k)
      (umodC qs.prod n (BitSeq.take k U)) n) →
    DerivesEach hyps D (c * ((N + 1) * (M + s₁ + s₂ + 1)) ^ c)
      (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U (k + 1))
        (umodC qs.prod n (BitSeq.take (k + 1) U)) n) := by
  obtain ⟨c₁, hStep⟩ := resStepLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps qs U k n N M e D s₁ s₂ hqs hk
    hnN hmN hKN hD hU h₁ h₂ => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=M+s_1+s_2+N$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + N := ⟨_, rfl⟩
    refine DerivesEach.mono_bounds ?core le_rfl (hc n N (M + s₁ + s₂) M₁ hnN hM₁.le)
    have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
    obtain ⟨-, -, hmemN, -⟩ := reconParam_bounds hpos
    have hpM : ∀ q ∈ qs, q ≤ M₁ := fun q hq => (hmemN q hq).trans (by omega)
    have hKM : 2 ^ n / qs.prod ≤ M₁ := by omega
    have hU₁ : BitSeq.Bounded U n M₁ e := hU.mono_bdd
    have h₁' := h₁.mono_bounds le_rfl (by omega : s₁ ≤ M₁)
    have hres : ∀ W, W ≤ n → ∀ q ∈ qs, ∀ r, (resIs q U W r).size ≤ indResIsSize M₁ M₁ ∧
        (resIs q U W r).depth ≤ e + 4 := fun W hW q hq r =>
      size_depth_resIs_le (hpos q hq) (hU₁.mono hW le_rfl le_rfl) (by omega) (hpM q hq) r
    have bT : ∀ j, BitSeq.Bounded (BitSeq.take j U) n (M₁ + 1) (e + 1) := fun j =>
      reconBounded_take hU₁ j
    /-- The prefix recurrence collapses: $([U]^{k+1}_q=r)\Leftrightarrow([U]^k_q=r)$. -/
    have hiff : ∀ q ∈ qs, ∀ r < q, DerivesEach hyps D _
        (Formula.iffSeqs (resIs q U (k + 1) r) (resIs q U k r)) := fun q hq r hr =>
      have hs : DerivesEach hyps D _ (BitSeq.eqSeqs (resIs q U (k + 1))
          (fun r => mux (U k) (resIs q U k ((r + q - 2 ^ k % q) % q)) (resIs q U k r)) q) :=
        ((hStep q U k M₁ e (hpos q hq) (hU₁.mono (by omega) le_rfl le_rfl)).of_le (d' := D)
          (by omega) (polyBound_mono (n' := 2 * M₁) (by have := hpM q hq; omega)
            le_rfl)).apply_nil rfl
      Law.step_of_abstract _ reconMuxFalseLaw_valid (k := 5) (by decide) _
        (reconMuxFalseLaw_subst (U k) (resIs q U (k + 1) r) (resIs q U k ((r + q - 2 ^ k % q) % q))
          (resIs q U k r))
        (reconUnique_mux_atoms (hpos q hq) (hpM q hq) (by omega) hk hU₁ r _)
        (by omega : e + 4 + 5 ≤ D) (DerivesEach.cons h₁' (hs.eqSeqs_bit hr))
    have s1 := DerivesEach.reconSeq_congr qs (n := n) (m := M₁) (M := indResIsSize M₁ M₁)
      (e := e + 4) (ρ := fun q => resIs q U (k + 1)) (ρ' := fun q => resIs q U k) hiff
      (fun q hq r _ => hres (k + 1) (by omega) q hq r) (fun q hq r _ => hres k (by omega) q hq r)
      hpos (by omega) (by omega : e + 4 + 22 ≤ D)
    /-- The truncations agree: $U^{<k+1}\equiv_nU^{<k}$. -/
    have t1 : DerivesEach hyps D _
        (BitSeq.eqSeqs (BitSeq.take (k + 1) U) (BitSeq.take k U) n) :=
      DerivesEach.eqSeqs fun i hi => DerivesEach.count_dichotomy (i = k)
        (fun h => (DerivesEach.iffSeqs_of_false (M := M₁ + 1) h₁' Derives.bot_nil.mono_depth
          (bdd_mono (hU₁ k hk)) ⟨by seq_arith, by seq_arith⟩).of_eq (by
            rw [h, (reconTake_bit U).1 (Nat.lt_succ_self k), (reconTake_bit U).2 (le_refl k)]))
        (fun h => (DerivesEach.iffSeqs_refl_le (bdd_mono (M' := M₁ + 1) (e' := D)
          (bT k i hi))).of_eq (by rw [reconTake_succ_of_ne U h]))
    have t2 := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) t1 (bT (k + 1)) (bT k)
      (by omega) hKM (by omega : e + 1 + 11 ≤ D)
    have fin := (s1.eqSeqs_trans (h₂.mono_bounds le_rfl (by omega : s₂ ≤ M₁))).eqSeqs_trans
      t2.eqSeqs_symm
    exact fin
  case hf => poly_bdd

@[blueprint "aux:arithimpl-prec-unique-step-true"
  (statement := /-- \emph{One more bit, true.} There is $c$ such that: for a basis
    $\mathbf q$ with product $Q$, horizon $n=n_{\mathbf q}$, an $(n,M,e)$-bounded $U$ and
    $k<\lceil\log_2Q\rceil$: from $\Rightarrow U_k$ and
    $\mathrm{recon}\bigl(([U]^k_q=r)_{q,r}\bigr)\equiv_n[U^{<k}]^n_Q$ (sizes $s_1,s_2$),
    $\mathrm{recon}\bigl(([U]^{k+1}_q=r)_{q,r}\bigr)\equiv_n[U^{<k+1}]^n_Q$ is derivable with
    depth $D\ge e+68$ and size $c\,((N+1)(M+s_1+s_2+1))^c$. (The residues are shifted by
    those of $2^k$; the reconstruction is additive modulo $Q$; addition modulo $Q$;
    $U^{<k}+\underline{2^k}\equiv_nU^{<k+1}$ by disjoint supports.) -/)]
theorem reconUnique_stepTrue_derivesEach : ∃ c : ℕ, ∀ {V : Type u} (hyps : Set (Sequent V))
    (qs : List ℕ) (U : BitSeq V) (k n N M e D s₁ s₂ : ℕ), CRT.IsBasis qs → n = reconBits qs →
    k < Nat.clog 2 qs.prod → n ≤ N → reconParam qs ≤ N → 2 ^ n / qs.prod ≤ N → e + 68 ≤ D →
    BitSeq.Bounded U n M e → Derives hyps D s₁ ([] ⟹ [U k]) →
    DerivesEach hyps D s₂ (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U k)
      (umodC qs.prod n (BitSeq.take k U)) n) →
    DerivesEach hyps D (c * ((N + 1) * (M + s₁ + s₂ + 1)) ^ c)
      (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U (k + 1))
        (umodC qs.prod n (BitSeq.take (k + 1) U)) n) := by
  obtain ⟨c₁, hStep⟩ := resStepLaw_derivable.{u}
  obtain ⟨c₂, hShift⟩ := reconShiftLaw_derivable.{u}
  obtain ⟨c₃, hMo⟩ := modOneHotLaw_derivable.{u}
  obtain ⟨c₄, hGr⟩ := uaddCongr_derivesEach.{u}
  obtain ⟨c₅, hAd⟩ := umodAddLaw_derivable.{u}
  obtain ⟨c₆, hId⟩ := umodIdLaw_derivable.{u}
  obtain ⟨c₇, hDj⟩ := uaddDisjoint_derivesEach.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} hyps qs U k n N M e D s₁ s₂ hqs hn
    hk hnN hmN hKN hD hU h₁ h₂ => ?main⟩
  case main =>
    /-- All sizes are expressed in $n$ and $M_1=M+s_1+s_2+N$. Notation: $F_k$ the
    reconstruction of the residues of the first $k$ bits, $V_k=U^{<k}$, $c=2^k<Q$. -/
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + s₁ + s₂ + N := ⟨_, rfl⟩
    refine DerivesEach.mono_bounds ?core le_rfl (hc n N (M + s₁ + s₂) M₁ hnN hM₁.le)
    have hQ := hqs.prod_pos
    have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
    obtain ⟨-, hlenN, hmemN, -⟩ := reconParam_bounds hpos
    have hpM : ∀ q ∈ qs, q ≤ M₁ := fun q hq => (hmemN q hq).trans (by omega)
    have hnM : n ≤ M₁ := by omega
    have hKM : 2 ^ n / qs.prod ≤ M₁ := by omega
    have hn2 : 2 ≤ n := hn ▸ two_le_reconBits qs
    have hkn : k + 2 ≤ n := by
      have : Nat.clog 2 qs.prod + 2 ≤ reconBits qs := by
        unfold reconBits
        omega
      omega
    have h2k : 2 ^ k < qs.prod := Nat.pow_lt_of_lt_clog hk
    have hQ2 : qs.prod ≤ 2 ^ (n - 2) := hn ▸ prod_le_two_pow_reconBits qs
    have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hQlt : qs.prod < 2 ^ n := lt_of_le_of_lt hQ2 hlt
    have hU₁ : BitSeq.Bounded U n M₁ e := hU.mono_bdd
    have h₁' := h₁.mono_bounds le_rfl (by omega : s₁ ≤ M₁)
    have hres : ∀ W, W ≤ n → ∀ q ∈ qs, ∀ r, (resIs q U W r).size ≤ indResIsSize M₁ M₁ ∧
        (resIs q U W r).depth ≤ e + 4 := fun W hW q hq r =>
      size_depth_resIs_le (hpos q hq) (hU₁.mono hW le_rfl le_rfl) (by omega) (hpM q hq) r
    have bT : ∀ j, BitSeq.Bounded (BitSeq.take j U) n (M₁ + 1) (e + 1) := fun j =>
      reconBounded_take hU₁ j
    have bc1 : BitSeq.Bounded (BitSeq.ofNat (2 ^ k) : BitSeq V) n (M₁ + 1) (e + 1) :=
      (bounded_ofNat _ n).mono_bdd
    /-- The residues are shifted: $([U]^{k+1}_q=r)\Leftrightarrow
    \bigl(([U]^k_q=\cdot)\oplus_q2^k\bigr)_r$. -/
    have hiff : ∀ q ∈ qs, ∀ r < q, DerivesEach hyps D _
        (Formula.iffSeqs (resIs q U (k + 1) r) (shiftInd q (2 ^ k) (resIs q U k) r)) :=
      fun q hq r hr =>
      have hs : DerivesEach hyps D _ (BitSeq.eqSeqs (resIs q U (k + 1))
          (fun r => mux (U k) (resIs q U k ((r + q - 2 ^ k % q) % q)) (resIs q U k r)) q) :=
        ((hStep q U k M₁ e (hpos q hq) (hU₁.mono (by omega) le_rfl le_rfl)).of_le (d' := D)
          (by omega) (polyBound_mono (n' := 2 * M₁) (by have := hpM q hq; omega)
            le_rfl)).apply_nil rfl
      Law.step_of_abstract _ reconMuxTrueLaw_valid (k := 5) (by decide) _
        (reconMuxTrueLaw_subst (U k) (resIs q U (k + 1) r) (resIs q U k ((r + q - 2 ^ k % q) % q))
          (resIs q U k r))
        (reconUnique_mux_atoms (hpos q hq) (hpM q hq) hnM (by omega) hU₁ r _)
        (by omega : e + 4 + 5 ≤ D) (DerivesEach.cons h₁' (hs.eqSeqs_bit hr))
    have s1 := DerivesEach.reconSeq_congr qs (n := n) (m := M₁) (M := indResIsSize M₁ M₁)
      (e := e + 4) (ρ := fun q => resIs q U (k + 1))
      (ρ' := fun q => shiftInd q (2 ^ k) (resIs q U k)) hiff
      (fun q hq r _ => hres (k + 1) (by omega) q hq r)
      (fun q hq r _ => hres k (by omega) q hq _) hpos (by omega) (by omega : e + 4 + 22 ≤ D)
    /-- The reconstruction is additive modulo $Q$ (the residue indicators are indicator
    families); the constant is $2^k$. -/
    have hlenk : ∀ q ∈ qs, (modList q U k).length + q ≤ M₁ * M₁ + M₁ := fun q hq => by
      have h1 := length_modList_le (hpos q hq) U k
      have h2 : k * (q - 1) ≤ M₁ * M₁ :=
        Nat.mul_le_mul (by omega) ((Nat.sub_le q 1).trans (hpM q hq))
      have := hpM q hq
      omega
    have honek : ∀ q ∈ qs, DerivesEach hyps D _ (oneHotSeqs (resIs q U k) q) := fun q hq =>
      ((hMo q (modList q U k) M₁ e (hpos q hq) (fun A hA => by
          obtain ⟨j, hj, rfl⟩ := mem_modList hA
          exact hU₁ j (by omega))).of_le (d' := D) (by omega)
        (polyBound_mono (n' := M₁ * M₁ + M₁) (hlenk q hq) le_rfl)).apply_nil rfl
    have s2 : DerivesEach hyps D _ (BitSeq.eqSeqs
        (reconSeq qs fun q => shiftInd q (2 ^ k) (resIs q U k))
        (umodC qs.prod n (uadd (reconSeq qs fun q => resIs q U k) (BitSeq.ofNat (2 ^ k))))
        n) :=
      (((hShift qs (fun q => resIs q U k) (fun _ => 2 ^ k) (indResIsSize M₁ M₁) (e + 4) hqs
        (fun q hq r _ => hres k (by omega) q hq r)).of_le (d' := D) (by omega)
        (polyBound_mono (n' := M₁) (by omega) le_rfl)).apply (r := M₁ * (M₁ * M₁ + 1)) le_rfl
        ((length_flatMap_oneHotSeqs_le qs _ hpM).trans
          (Nat.mul_le_mul_right _ (by omega : qs.length ≤ M₁)))
        (fun P hP => (List.mem_flatMap.1 hP).elim fun q h => honek q h.1 P h.2)).of_eq (by
          subst hn
          exact congrArg (fun c => BitSeq.eqSeqs
            (reconSeq qs fun q => shiftInd q (2 ^ k) (resIs q U k))
            (umodC qs.prod (reconBits qs)
              (uadd (reconSeq qs fun q => resIs q U k) (BitSeq.ofNat c))) (reconBits qs))
            (crtRecon_two_pow hqs h2k))
    /-- The invariant inside the sum: $[F_k+\underline c]\equiv[[V_k]+\underline c]$. -/
    obtain ⟨Mb, hMb⟩ : ∃ Mb, Mb = indReconSeqSize M₁ (indResIsSize M₁ M₁) +
        indUmodCSize M₁ (M₁ + 1) + 1 := ⟨_, rfl⟩
    have bF : BitSeq.Bounded (reconSeq qs fun q => resIs q U k) n Mb (e + 26) := fun j _ =>
      bdd_mono ((size_depth_reconSeq_le hpos (by omega : reconParam qs ≤ M₁)
        (fun q hq r _ => hres k (by omega) q hq r)).2 j)
    have bM : ∀ Z : BitSeq V, BitSeq.Bounded Z n (M₁ + 1) (e + 1) →
        BitSeq.Bounded (umodC qs.prod n Z) n (indUmodCSize M₁ (M₁ + 1)) (e + 1 + 10) :=
      fun Z hZ j _ => size_depth_umodC_le (m := M₁) hZ (by omega) (by omega) hnM hKM j
    have bUV : BitSeq.Bounded (umodC qs.prod n (BitSeq.take k U)) n Mb (e + 26) :=
      (bM _ (bT k)).mono_bdd
    have bC : BitSeq.Bounded (BitSeq.ofNat (2 ^ k) : BitSeq V) n Mb (e + 26) :=
      (bounded_ofNat _ n).mono_bdd
    have g3 := hGr hyps (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U))
      (BitSeq.ofNat (2 ^ k)) (BitSeq.ofNat (2 ^ k)) n Mb (e + 26) D _ _ bF bUV bC bC (by omega)
      (h₂.mono_bounds le_rfl (by omega : s₂ ≤ M₁)) (DerivesEach.eqSeqs_refl bC).mono_depth
    have s3 := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) g3
      (bounded_uadd_common bF bC) (bounded_uadd_common bUV bC) hnM hKM
      (by omega : e + 26 + 7 + 11 ≤ D)
    /-- Addition modulo $Q$: $[[V_k]+\underline c]\equiv[V_k+\underline c]$ ($c<Q$ is its own
    remainder). -/
    have zV : DerivesEach hyps D 2 (BitSeq.zeroSeqs (BitSeq.take k U) (n - 2) n) :=
      DerivesEach.zeroSeqs fun i hi _ => Derives.bot_nil.mono_depth.zero_congr
        ((reconTake_bit U).2 (by omega : k ≤ i)).symm
    have zc : DerivesEach hyps D 2
        (BitSeq.zeroSeqs (BitSeq.ofNat (2 ^ k) : BitSeq V) (n - 2) n) :=
      DerivesEach.zeroSeqs fun i hi _ => Derives.bot_nil.mono_depth.zero_congr
        (ofNat_eq_bot (lt_of_lt_of_le h2k hQ2) hi).symm
    have uA := ((hAd qs.prod n (BitSeq.take k U) (BitSeq.ofNat (2 ^ k)) (M₁ + 1) (e + 1) hQ hn2
      (bT k) bc1).of_le (d' := D) (by omega)
      (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 2 * n) le_rfl
        (length_zeroSeqs_append_le _ _ (n - 2) n) (zV.append zc)
    have uI := ((hId qs.prod n (BitSeq.ofNat (2 ^ k) : BitSeq V) (M₁ + 1) (e + 1) hQ hQlt
      bc1).of_le (d' := D) (by omega)
      (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 1) le_rfl le_rfl
        (DerivesEach.single (reconUlt_ofNat_derives (hyps := hyps) (D := D)
          (by
            rw [Nat.mod_eq_of_lt (lt_trans h2k hQlt), Nat.mod_eq_of_lt hQlt]
            exact h2k) (by omega)))
    have bcu : BitSeq.Bounded (BitSeq.ofNat (2 ^ k) : BitSeq V) n
        (indUmodCSize M₁ (M₁ + 1)) (e + 1 + 10) :=
      (bounded_ofNat _ n).mono_bdd (by unfold indUmodCSize; omega) (by omega)
    have g4 := hGr hyps (umodC qs.prod n (BitSeq.take k U)) (umodC qs.prod n (BitSeq.take k U))
      (umodC qs.prod n (BitSeq.ofNat (2 ^ k))) (BitSeq.ofNat (2 ^ k)) n
      (indUmodCSize M₁ (M₁ + 1)) (e + 1 + 10) D _ _ (bM _ (bT k)) (bM _ (bT k)) (bM _ bc1) bcu
      (by omega) (DerivesEach.eqSeqs_refl (bM _ (bT k))).mono_depth uI
    have c4 := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) g4
      (bounded_uadd_common (bM _ (bT k)) (bM _ bc1)) (bounded_uadd_common (bM _ (bT k)) bcu)
      hnM hKM (by omega : e + 1 + 10 + 7 + 11 ≤ D)
    have s4 := (uA.eqSeqs_trans c4).eqSeqs_symm
    /-- Disjoint supports: $V_k+\underline c\equiv_nV_{k+1}$. -/
    have dj := (hDj hyps (BitSeq.take k U) (BitSeq.ofNat (2 ^ k)) (BitSeq.take (k + 1) U) n
      (M₁ + 1) (e + 1) D _ (bT k) bc1 (bT (k + 1)) (by omega)
      (fun i hi => DerivesEach.count_dichotomy (i < k)
        (fun h => (show DerivesEach hyps D _ (uaddDisjointSeqs (U i) Formula.bot (U i)) from
          ((Law.derivable_of_abstract _ uaddDisjointLeftLaw_valid (k := 3) (by decide) _
            (uaddDisjointLeftLaw_subst (U i)) (bdd_vecCons (hU₁ i hi) bdd_vecEmpty)).apply_nil
              rfl).mono_bounds (by omega) le_rfl).of_eq (by
            rw [(reconTake_bit U).1 h, (reconTake_bit U).1 (Nat.lt_succ_of_lt h),
              reconOfNat_two_pow_of_ne (Nat.ne_of_lt h)]))
        (fun h => DerivesEach.count_dichotomy (i = k)
          (fun h' => (show DerivesEach hyps D _
              (uaddDisjointSeqs Formula.bot Formula.top (U k)) from
            Law.step_of_abstract _ reconBitTrueLaw_valid (k := 3) (by decide) _
              (reconBitTrueLaw_subst (U k)) (bdd_vecCons (hU₁ k (by omega)) bdd_vecEmpty)
              (by omega) (DerivesEach.single h₁')).of_eq (by
            rw [h', (reconTake_bit U).2 (le_refl k), (reconTake_bit U).1 (Nat.lt_succ_self k),
              reconOfNat_two_pow_self]))
          (fun h' => (show DerivesEach hyps D _
              (uaddDisjointSeqs (Formula.bot : Formula V) Formula.bot Formula.bot) from
            ((Law.derivable_of_abstract _ uaddDisjointLeftLaw_valid (k := 3) (by decide) _
              (uaddDisjointLeftLaw_subst (Formula.bot : Formula V))
              (bdd_vecCons (M := M₁ + 1) (e := e + 1) ⟨by seq_arith, by seq_arith⟩
                bdd_vecEmpty)).apply_nil rfl).mono_bounds (by omega) le_rfl).of_eq (by
            rw [(reconTake_bit U).2 (by omega : k ≤ i), (reconTake_bit U).2 (by omega : k + 1 ≤ i),
              reconOfNat_two_pow_of_ne h']))))).left
    have s5 := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) dj
      (bounded_uadd_common (bT k) bc1) (bT (k + 1)).lift_uadd hnM hKM
      (by omega : e + 1 + 7 + 11 ≤ D)
    have fin := (((s1.eqSeqs_trans s2).eqSeqs_trans s3).eqSeqs_trans s4).eqSeqs_trans s5
    subst hMb
    exact fin
  case hf => poly_bdd

-- PROOF. `n := reconBits qs`, `n₀ := ⌈log₂ Q⌉`, `F_k := reconSeq qs (resIs · U k)`,
-- `V_k := BitSeq.take k U`. Unrolled induction over `k ≤ n₀` with the invariant (`2 n`
-- sequents) `Inv k := F_k ≡ₙ umodC Q n V_k`.
-- Base (`reconUnique_base_derivesEach`): the families at `k = 0` are decided (every residue is
-- `0`: closed formulas), so every bit of `F_0` is refuted (`Derives.decSeq_subst_on` at the
-- formal reconstruction, `eval_reconSeq_zero`); `V_0` is zero, below `Q`, its own remainder.
-- Step, by cases on the formula `U k` (`DerivesEach.by_cases_hyp_le`):
--  * `U k ⟹` (`reconUnique_stepFalse_derivesEach`): `resStepLaw` collapses, congruence of
--    `reconSeq` in its families and of `umodC` in its operand.
--  * `⟹ U k` (`reconUnique_stepTrue_derivesEach`): the families are shifted by `2 ^ k`
--    (`resStepLaw`); `reconShiftLaw_derivable` (its hypotheses by `modOneHotLaw`;
--    `CRT.crtRecon qs (2 ^ k) = 2 ^ k` because `2 ^ k < Q`); `Inv k` under `uadd` and `umodC`;
--    `umodAddLaw` and `umodIdLaw` for the constant; `uadd V_k (ofNat (2 ^ k)) ≡ₙ V_{k+1}`
--    (`uaddDisjoint_derivesEach`).
-- End: `V_{n₀} ≡ₙ U` (the hypotheses `U i ⟹`), congruence, `umodIdLaw` (the hypothesis
-- `⟹ U <ₙ Q`).
-- Depth `e + 68`: `reconShiftLaw_derivable` at families of depth `e + 4`.
@[blueprint "lem:arith-prod-reconunique-derivable"
  (statement := /-- \emph{A number below $Q$ is the reconstruction of its residues, in PTK:}
    for a basis $\mathbf q$ with product $Q$, horizon $n$, $n_0=\lceil\log_2Q\rceil$ and a bit
    sequence $U$ whose first $n$ bits have size $\le M$ and depth $\le e$, the law
    $(U_i\Rightarrow)\ (n_0\le i<n),\ (\Rightarrow U<_n\underline Q)\vdash
    \mathrm{recon}\bigl(([U]^{n_0}_q=r)_{q,r}\bigr)\equiv_nU$ is derivable with depth $e+72$
    and size $c\,((N_{\mathbf q}+1)(M+1))^c$. -/)]
theorem reconUniqueLaw_derivable : ∃ c : ℕ, ∀ {V : Type u} (qs : List ℕ) (U : BitSeq V)
    (M e : ℕ), CRT.IsBasis qs → BitSeq.Bounded U (reconBits qs) M e →
      (reconUniqueLaw qs U).Derivable (e + 72)
        (c * ((reconParam qs + 1) * (M + 1)) ^ c) := by
  obtain ⟨c₁, hBase⟩ := reconUnique_base_derivesEach.{u}
  obtain ⟨c₂, hF⟩ := reconUnique_stepFalse_derivesEach.{u}
  obtain ⟨c₃, hT⟩ := reconUnique_stepTrue_derivesEach.{u}
  obtain ⟨c₄, hId⟩ := umodIdLaw_derivable.{u}
  refine PolyBdd.elim_le (f := ?f) ?hf fun c hc => ⟨c, fun {V} qs U M e hqs hU => ?main⟩
  case main =>
    /-- The horizon $n=n_{\mathbf q}$ and $n_0=\lceil\log_2Q\rceil$ are named; all sizes are
    expressed in $n$ and $M_1=M+N_{\mathbf q}$. Notation: $F_k$ the reconstruction of the
    residues of the first $k$ bits of $U$, $V_k=U^{<k}$. The derivation has depth $e+68$. -/
    obtain ⟨n, hn⟩ : ∃ n, n = reconBits qs := ⟨_, rfl⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = Nat.clog 2 qs.prod := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = M + reconParam qs := ⟨_, rfl⟩
    have hpos : ∀ p ∈ qs, 0 < p := fun p hp => (hqs.prime p hp).pos
    obtain ⟨hnN, hlenN, hmemN, hQN⟩ := reconParam_bounds hpos
    refine Law.Derivable.of_le ?core le_rfl (hc n _ M M₁ (hn.le.trans hnN) hM₁.le)
    have hQ := hqs.prod_pos
    have hn2 : 2 ≤ n := hn ▸ two_le_reconBits qs
    have hQ2 : qs.prod ≤ 2 ^ (n - 2) := hn ▸ prod_le_two_pow_reconBits qs
    have hlt : 2 ^ (n - 2) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hQlt : qs.prod < 2 ^ n := lt_of_le_of_lt hQ2 hlt
    have hnM : n ≤ M₁ := (hn.le.trans hnN).trans (by omega)
    have hKM : 2 ^ n / qs.prod ≤ M₁ :=
      (hn ▸ hQN : 2 ^ n / qs.prod ≤ reconParam qs).trans (by omega)
    have hn₀n : n₀ + 2 ≤ n := by
      have : Nat.clog 2 qs.prod + 2 ≤ reconBits qs := by
        unfold reconBits
        omega
      omega
    have hU₁ : BitSeq.Bounded U n M₁ e := by
      rw [hn]
      exact hU.mono_bdd
    have bT : ∀ j, BitSeq.Bounded (BitSeq.take j U) n (M₁ + 1) (e + 1) := fun j =>
      reconBounded_take hU₁ j
    have hres : ∀ W, W ≤ n → ∀ q ∈ qs, ∀ r, (resIs q U W r).size ≤ indResIsSize M₁ M₁ ∧
        (resIs q U W r).depth ≤ e + 4 := fun W hW q hq r =>
      size_depth_resIs_le (hpos q hq) (hU₁.mono hW le_rfl le_rfl) (by omega)
        ((hmemN q hq).trans (by omega)) r
    obtain ⟨Mb, hMb⟩ : ∃ Mb, Mb = indReconSeqSize M₁ (indResIsSize M₁ M₁) +
        indUmodCSize M₁ (M₁ + 1) + M₁ + 1 := ⟨_, rfl⟩
    have bF : ∀ W, W ≤ n → BitSeq.Bounded (reconSeq qs fun q => resIs q U W) n Mb (e + 26) :=
      fun W hW j _ => bdd_mono ((size_depth_reconSeq_le hpos (by omega : reconParam qs ≤ M₁)
        (fun q hq r _ => hres W hW q hq r)).2 j)
    have bUV : ∀ Z : BitSeq V, BitSeq.Bounded Z n (M₁ + 1) (e + 1) →
        BitSeq.Bounded (umodC qs.prod n Z) n Mb (e + 26) := fun Z hZ j _ =>
      bdd_mono (size_depth_umodC_le (m := M₁) hZ (by omega) (by omega) hnM hKM j)
    let H : Set (Sequent V) := {H | H ∈ (reconUniqueLaw qs U).hyps}
    /-- The hypotheses of the law. -/
    have hzU : DerivesEach H (e + 72) _ (BitSeq.zeroSeqs U n₀ n) :=
      (DerivesEach.zeroSeqs_of_hyps (hyps := H)
        (fun P hP => by
          subst hn hn₀
          exact List.mem_append_left _ hP) (fun i _ hi => hU₁ i hi)).mono_depth
    have bult := size_depth_borrow_le (hU₁.mono_bdd (M' := M₁ + 1) (e' := e + 1))
      ((bounded_ofNat (V := V) qs.prod n).mono_bdd (M' := M₁ + 1) (e' := e + 1)) (le_refl n)
    have hult : Derives H (e + 72) (carrySize n (M₁ + 1 + 1) + 1)
        ([] ⟹ [ult U (BitSeq.ofNat qs.prod) n]) :=
      Derives.hyp_le
        (by
          subst hn
          exact List.mem_append_right _ (List.mem_singleton.2 rfl))
        (by
          have : (ult U (BitSeq.ofNat qs.prod) n).depth ≤ e + 1 + 4 := bult.2
          seq_arith)
        (by
          have : (ult U (BitSeq.ofNat qs.prod) n).size ≤ carrySize n (M₁ + 1 + 1) := bult.1
          seq_arith)
    /-- The invariant at $k\le n_0$: $F_k\equiv_n[V_k]^n_Q$ ($2n$ sequents). -/
    let Inv : ℕ → List (Sequent V) := fun k => BitSeq.eqSeqs
      (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U)) n
    have hline : ∀ k i, k ≤ i → k ≤ n → DerivesEach (H ∪ {S | ∃ j ≤ i, S ∈ Inv j}) (e + 72) _
        (BitSeq.eqSeqs (reconSeq qs fun q => resIs q U k) (umodC qs.prod n (BitSeq.take k U))
          n) := fun k i hki hkn =>
      (DerivesEach.eqSeqs_of_hyps (fun S hS => Or.inr ⟨k, hki, hS⟩) (bF k hkn)
        (bUV _ (bT k))).mono_depth
    /-- Base ($k=0$): both sides are zero. -/
    have h0 : DerivesEach H (e + 72) _ (Inv 0) :=
      hBase H qs U n M₁ (e + 72) hqs (by omega) hQlt hnM (by omega) hKM (by omega)
    /-- Step ($k<n_0$): one case distinction on the bit $U_k$. -/
    have hstep : ∀ k < n₀,
        DerivesEach (H ∪ {S | ∃ j ≤ k, S ∈ Inv j}) (e + 72) _ (Inv (k + 1)) := fun k hk =>
      DerivesEach.by_cases_hyp_le (U k) (M := M₁)
        (hT (insert ([] ⟹ [U k]) (H ∪ {S | ∃ j ≤ k, S ∈ Inv j})) qs U k n M₁ M₁ e (e + 72)
          (M₁ + 1) _ hqs hn (hn₀ ▸ hk) hnM (by omega) hKM (by omega) hU₁
          (Derives.hyp_le (Set.mem_insert _ _)
            (by have := (hU₁ k (by omega)).2; seq_arith)
            (by have := (hU₁ k (by omega)).1; seq_arith))
          ((hline k k le_rfl (by omega)).mono_hyps (Set.subset_insert _ _)))
        (hF (insert ([U k] ⟹ []) (H ∪ {S | ∃ j ≤ k, S ∈ Inv j})) qs U k n M₁ M₁ e (e + 72)
          (M₁ + 1) _ hqs (by omega) hnM (by omega) hKM (by omega) hU₁
          (Derives.hyp_le (Set.mem_insert _ _)
            (by have := (hU₁ k (by omega)).2; seq_arith)
            (by have := (hU₁ k (by omega)).1; seq_arith))
          ((hline k k le_rfl (by omega)).mono_hyps (Set.subset_insert _ _)))
        ⟨(hU₁ k (by omega)).1, (hU₁ k (by omega)).2.trans (by omega)⟩
    /-- The end: $V_{n_0}\equiv_nU$ (the high bits of $U$ are false), and $U<Q$ is its own
    remainder. -/
    have tE : DerivesEach (H ∪ {S | ∃ j ≤ n₀, S ∈ Inv j}) (e + 72) _
        (BitSeq.eqSeqs (BitSeq.take n₀ U) U n) :=
      DerivesEach.eqSeqs fun i hi => DerivesEach.count_dichotomy (i < n₀)
        (fun h => (DerivesEach.iffSeqs_refl_le (bdd_mono (M' := M₁ + 1) (e' := e + 72)
          (hU₁ i hi))).of_eq (by rw [(reconTake_bit U).1 h]))
        (fun h => (DerivesEach.iffSeqs_of_false (M := M₁ + 1) Derives.bot_nil.mono_depth
          ((hzU.zeroSeqs_bit (by omega) hi).mono_hyps Set.subset_union_left)
          ⟨by seq_arith, by seq_arith⟩ (bdd_mono (hU₁ i hi))).of_eq (by
            rw [(reconTake_bit U).2 (by omega : n₀ ≤ i)]))
    have cE := DerivesEach.umodC_congr qs.prod (n' := n) (m := M₁) tE (bT n₀)
      (hU₁.mono_bdd (M' := M₁ + 1) (e' := e + 1)) hnM hKM (by omega : e + 1 + 11 ≤ e + 72)
    have uI := ((hId qs.prod n U M₁ e hQ hQlt hU₁).of_le (d' := e + 72) (by omega)
      (polyBound_mono (n' := n + M₁) (by omega) le_rfl)).apply (r := 1) le_rfl le_rfl
        (DerivesEach.single (hult.mono_hyps
          (Set.subset_union_left (t := {S | ∃ j ≤ n₀, S ∈ Inv j}))))
    have hQ' := ((hline n₀ n₀ le_rfl (by omega)).eqSeqs_trans cE).eqSeqs_trans uI
    have fin := DerivesEach.of_invariant Inv n₀ (ℓ := 2 * n)
      (fun j _ => (BitSeq.length_eqSeqs _ _ _).le) h0 hstep hQ'
    have fin' := fin.mono_bounds le_rfl (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (show n₀ ≤ n by omega)) _) _)
    have fin'' := Law.Derivable.of_concl_eq (L := reconUniqueLaw qs U) fin' (by
      subst hn hn₀
      rfl)
    subst hMb
    exact fin''
  case hf => poly_bdd

end ArithImpl

end TC0SubExp
