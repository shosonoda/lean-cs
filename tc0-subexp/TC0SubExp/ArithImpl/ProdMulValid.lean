import TC0SubExp.ArithImpl.ProdMulLawDefs
import TC0SubExp.ArithImpl.ProdLaws
import TC0SubExp.ArithImpl.MulSem
import TC0SubExp.ArithImpl.LawCalc

/-!
# The laws of the iterated product that mention multiplication: validity

Theorem module (no `sorry`). The formulas of the laws of
`TC0SubExp.ArithImpl.ProdMulLawDefs` that contain a product `umulB b K F Z` of an iterated
product `F = prodMagW qs W Zs` are far too large to be evaluated (one bit has more than
`10^8` symbols for the basis `[2]` and one old factor), so these laws are **proved valid**
here instead of being tested, from the semantic theorems `val_prodMagW`
(`TC0SubExp.ArithImpl.ProdSem`), `val_umulB` (`TC0SubExp.ArithImpl.MulSem`) and the number
theory of `TC0SubExp.ArithImpl.CRT`:

* `prodMagStep_val` (the values under an assignment that satisfies the hypotheses of the step
  law), **`prodMagStepLaw_valid`**, `prodMagResLaw_valid`, `prodMagHighLaw_valid`,
  `prodMagSuccLaw_valid`, `prodMagBasisLaw_valid`, `prodMagWidthLaw_valid`,
  `prodMagNilLaw_valid`, each under the side conditions of its derivability statement in
  `TC0SubExp.ArithImpl.ProdLawsMul`.
* `prodSignLaw_valid`, `prodSignLaw_subst`: the propositional schema of the sign bit, over six
  atoms.
* Helpers: `eval_false_of_zeroSeqs`, `val_eq_of_zeroSeqs`, `zeroSeqs_eval_of_val_lt` (bits
  that are false and values), `val_lt_of_prodFacHyps`, and `magSeq_prodI` (the magnitude
  sequence of `prodI xs` is the truncation of `prodMagW` to `m B + 1` bits).

The laws `resMulLaw`, `parityConsLaw`, `mulNzLeftLaw` (and `prodMagNilLaw`,
`prodMagWidthLaw` for small bases) are tested on all assignments in
`TC0SubExp.ArithImpl.ProdMulTest`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### False bits and values -/

@[blueprint "aux:arithimpl-prodm-eval-false-of-zeroseqs"
  (statement := /-- If the sequents $X_i\Rightarrow$, $a\le i<b$, are true under $\sigma$, the
    bits $X_i$, $a\le i<b$, are false under $\sigma$. -/)]
theorem eval_false_of_zeroSeqs {σ : V → Bool} {X : BitSeq V} {a b : ℕ}
    (h : ∀ S ∈ BitSeq.zeroSeqs X a b, S.eval σ = true) {i : ℕ} (ha : a ≤ i) (hb : i < b) :
    (X i).eval σ = false := by
  have h1 := h ([X i] ⟹ []) (BitSeq.mem_zeroSeqs.2 ⟨i, ha, hb, rfl⟩)
  rw [Sequent.eval_eq_true_iff] at h1
  by_contra hne
  obtain ⟨A, hA, -⟩ := h1 (fun A hA => by
    rw [List.mem_singleton.1 hA]
    simpa using hne)
  exact absurd hA List.not_mem_nil

@[blueprint "aux:arithimpl-prodm-val-eq-of-zeroseqs"
  (statement := /-- If the sequents $X_i\Rightarrow$, $a\le i<b$, are true under $\sigma$, then
    $\mathrm{val}^n_\sigma(X)=\mathrm{val}^a_\sigma(X)$ for $a\le n\le b$. -/)]
theorem val_eq_of_zeroSeqs {σ : V → Bool} {X : BitSeq V} {a b : ℕ}
    (h : ∀ S ∈ BitSeq.zeroSeqs X a b, S.eval σ = true) {n : ℕ} (han : a ≤ n) (hnb : n ≤ b) :
    BitSeq.val σ X n = BitSeq.val σ X a := by
  induction n, han using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [BitSeq.val_succ, ih (by omega), eval_false_of_zeroSeqs h hk (by omega)]
    simp

@[blueprint "aux:arithimpl-prodm-zeroseqs-of-val-lt"
  (statement := /-- If $\mathrm{val}^n_\sigma(X)<2^a$, the sequents $X_i\Rightarrow$,
    $a\le i<n$, are true under $\sigma$. -/)]
theorem zeroSeqs_eval_of_val_lt {σ : V → Bool} {X : BitSeq V} {a n : ℕ}
    (h : BitSeq.val σ X n < 2 ^ a) : ∀ S ∈ BitSeq.zeroSeqs X a n, S.eval σ = true := by
  intro S hS
  obtain ⟨i, hai, hin, rfl⟩ := BitSeq.mem_zeroSeqs.1 hS
  have hbit : (X i).eval σ = false := by
    have h1 := BitSeq.testBit_val σ X n i
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right two_pos hai))] at h1
    simpa [hin] using h1.symm
  rw [Sequent.eval_eq_true_iff]
  intro hall
  have h2 := hall (X i) (List.mem_singleton_self _)
  rw [hbit] at h2
  cases h2

@[blueprint "aux:arithimpl-prodm-val-lt-of-fachyps"
  (statement := /-- If the sequents $\mathrm{Fac}_{B,N}(\mathbf Z)$ are true under $\sigma$,
    then for every member $Y$ of the list and every $n$ with $B\le n\le N$:
    $\mathrm{val}^n_\sigma(Y)=\mathrm{val}^B_\sigma(Y)<2^B$. -/)]
theorem val_lt_of_prodFacHyps {σ : V → Bool} {Zs : List (BitSeq V)} {B N : ℕ}
    (h : ∀ S ∈ prodFacHyps Zs B N, S.eval σ = true) {Y : BitSeq V} (hY : Y ∈ Zs) {n : ℕ}
    (hBn : B ≤ n) (hnN : n ≤ N) :
    BitSeq.val σ Y n = BitSeq.val σ Y B ∧ BitSeq.val σ Y n < 2 ^ B := by
  have h1 : BitSeq.val σ Y n = BitSeq.val σ Y B :=
    val_eq_of_zeroSeqs (fun S hS => h S (List.mem_flatMap.2 ⟨Y, hY, hS⟩)) hBn hnN
  exact ⟨h1, by rw [h1]; exact BitSeq.val_lt σ Y B⟩

/-! ### The magnitude sequence of the iterated product -/

@[blueprint "lem:arith-prod-magseq-prodi"
  (statement := /-- The magnitude sequence of $\mathsf{Prod}_m(x_0,\dots,x_{m-1})$ is the
    truncation to $mB+1$ bits of the unsigned iterated product of the magnitude sequences over
    the standard basis for $mB+1$ bits (as bit sequences: the same formulas). -/)]
theorem magSeq_prodI {m B : ℕ} (xs : Fin m → Interface V B) :
    magSeq (prodI xs) =
      BitSeq.take (m * B + 1) (prodMagW (CRT.crtPrimes (m * B + 1)) B (magList xs)) := by
  funext i
  by_cases h : i < m * B + 1
  · rw [magSeq_of_lt _ h]
    simp [BitSeq.take, h, prodI]
  · rw [magSeq_of_le _ (not_lt.1 h)]
    simp [BitSeq.take, h]

/-! ### The schema of the sign bit -/

@[blueprint "aux:arithimpl-prodm-prodsignlaw-valid"
  (statement := /-- The schema of the sign bit of the recurrence is valid over six atoms. -/)]
theorem prodSignLaw_valid :
    (prodSignLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).Valid :=
  Law.valid_of_check (by decide +kernel)

@[blueprint "aux:arithimpl-prodm-prodsignlaw-subst"
  (statement := /-- The schema of the sign bit at six formulas is the instance of the abstract
    law. -/)]
theorem prodSignLaw_subst (p' p nz s o' o : Formula V) :
    (prodSignLaw (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Law (Fin 6)).subst
        ![p', p, nz, s, o', o] = prodSignLaw p' p nz s o' o := rfl

/-! ### One step of the recurrence: the values -/

@[blueprint "aux:arithimpl-prodm-horizon-lt"
  (statement := /-- If $2^a\le Q$ then $a+2\le n_{\mathbf q}$. -/)]
theorem add_two_le_reconBits {qs : List ℕ} {a : ℕ} (h : 2 ^ a ≤ qs.prod) :
    a + 2 ≤ reconBits qs := by
  have h2 : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  have h3 : a ≤ Nat.clog 2 qs.prod := (Nat.pow_le_pow_iff_right one_lt_two).1 (h.trans h2)
  unfold reconBits
  omega

@[blueprint "lem:arith-prod-prodmagstep-val"
  (statement := /-- \emph{The values in one step of the recurrence.} Let $\mathbf q$ be a
    basis with product $Q\ge2^{(j+1)B+1}$ and horizon $n$, $jB+1\le K\le2^b$, $b\ge1$,
    $B\le W$, $N\ge\max(W,n)$, and let $\sigma$ satisfy $F_i\Rightarrow$ ($jB+1\le i<n$) and
    $Z_i\Rightarrow$ ($B\le i<N$), where $F=\mathrm{PROD}_{\mathbf q,W}(\mathbf Z)$. With
    $f=\mathrm{val}^n_\sigma(F)$ and $z=\mathrm{val}^B_\sigma(Z)$: $fz<2^{(j+1)B+1}$,
    $\mathrm{val}^n_\sigma(\mathrm{PROD}_{\mathbf q,W}(Z,\mathbf Z))=fz=
    \mathrm{val}^n_\sigma(\mathrm{umul}_{b,K}(F,Z))$, and $fz$ is
    $z\cdot\prod_t\mathrm{val}^W_\sigma(Z^{(t)})$ reduced modulo $Q$. -/)]
theorem prodMagStep_val {σ : V → Bool} {qs : List ℕ} (hqs : CRT.IsBasis qs) {W b K B N : ℕ}
    {Z : BitSeq V} {Zs : List (BitSeq V)} (hQ : 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod)
    (hb : 1 ≤ b) (hK : K ≤ 2 ^ b) (hjK : Zs.length * B + 1 ≤ K) (hBW : B ≤ W)
    (hN : max W (reconBits qs) ≤ N)
    (hF : ∀ S ∈ BitSeq.zeroSeqs (prodMagW qs W Zs) (Zs.length * B + 1) (reconBits qs),
      S.eval σ = true)
    (hZ : ∀ S ∈ BitSeq.zeroSeqs Z B N, S.eval σ = true) :
    BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) * BitSeq.val σ Z B <
        2 ^ ((Zs.length + 1) * B + 1) ∧
      BitSeq.val σ (prodMagW qs W (Z :: Zs)) (reconBits qs) =
        BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) * BitSeq.val σ Z B ∧
      BitSeq.val σ (umulB b K (prodMagW qs W Zs) Z) (reconBits qs) =
        BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) * BitSeq.val σ Z B ∧
      BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) * BitSeq.val σ Z B =
        (BitSeq.val σ Z B * (Zs.map fun Y => BitSeq.val σ Y W).prod) % qs.prod := by
  have hn := add_two_le_reconBits hQ
  have h4 := four_mul_prod_le qs
  have hsucc : (Zs.length + 1) * B = Zs.length * B + B := Nat.succ_mul _ _
  have hWN : W ≤ N := (le_max_left _ _).trans hN
  have hnN : reconBits qs ≤ N := (le_max_right _ _).trans hN
  /-- The old product is below $2^{jB+1}$, the new factor below $2^B$. -/
  have hf1 : BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) =
      BitSeq.val σ (prodMagW qs W Zs) (Zs.length * B + 1) :=
    val_eq_of_zeroSeqs hF (by omega) le_rfl
  have hf : BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) < 2 ^ (Zs.length * B + 1) := by
    rw [hf1]
    exact BitSeq.val_lt _ _ _
  have hzW : BitSeq.val σ Z W = BitSeq.val σ Z B := val_eq_of_zeroSeqs hZ hBW hWN
  have hzn : BitSeq.val σ Z (reconBits qs) = BitSeq.val σ Z B :=
    val_eq_of_zeroSeqs hZ (by omega) hnN
  have hz : BitSeq.val σ Z B < 2 ^ B := BitSeq.val_lt _ _ _
  have hprod : BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) * BitSeq.val σ Z B <
      2 ^ ((Zs.length + 1) * B + 1) := by
    have e : 2 ^ ((Zs.length + 1) * B + 1) = 2 ^ (Zs.length * B + 1) * 2 ^ B := by
      rw [← pow_add]
      congr 1
      omega
    rw [e]
    exact Nat.mul_lt_mul'' hf hz
  /-- The values of the two iterated products. -/
  have hFv : BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) =
      (Zs.map fun Y => BitSeq.val σ Y W).prod % qs.prod := by
    rw [val_prodMagW σ hqs W Zs le_rfl, CRT.crtProdWith_eq_prod_mod hqs]
  have hmod : BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) * BitSeq.val σ Z B =
      (BitSeq.val σ Z B * (Zs.map fun Y => BitSeq.val σ Y W).prod) % qs.prod := by
    rw [← Nat.mod_eq_of_lt (lt_of_lt_of_le hprod hQ), hFv, Nat.mod_mul_mod, Nat.mul_comm]
  refine ⟨hprod, ?_, ?_, hmod⟩
  · rw [val_prodMagW σ hqs W (Z :: Zs) le_rfl, CRT.crtProdWith_eq_prod_mod hqs, List.map_cons,
      List.prod_cons, hzW, hmod]
  · have hFK : BitSeq.val σ (prodMagW qs W Zs) K =
        BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) := by
      rcases Nat.le_total K (reconBits qs) with hKn | hKn
      · rw [← BitSeq.val_mod σ _ hKn]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le hf (Nat.pow_le_pow_right two_pos hjK))
      · rw [val_prodMagW σ hqs W Zs hKn, val_prodMagW σ hqs W Zs le_rfl]
    rw [val_umulB σ hb hK, hFK, hzn]
    exact Nat.mod_eq_of_lt (by omega)

/-! ### Validity of the laws -/

@[blueprint "lem:arith-prod-prodmagstep-valid"
  (statement := /-- \emph{The law of one step of the recurrence is valid} for every basis
    $\mathbf q$ with product $Q\ge2^{(j+1)B+1}$, $jB+1\le K\le2^b$, $b\ge1$, $B\le W$ and
    $N\ge\max(W,n)$. -/)]
theorem prodMagStepLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) {W b K B N : ℕ}
    (Z : BitSeq V) (Zs : List (BitSeq V)) (hQ : 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod)
    (hb : 1 ≤ b) (hK : K ≤ 2 ^ b) (hjK : Zs.length * B + 1 ≤ K) (hBW : B ≤ W)
    (hN : max W (reconBits qs) ≤ N) : (prodMagStepLaw qs W b K B Z Zs N).Valid := by
  intro σ hH
  obtain ⟨hprod, h1, h2, -⟩ := prodMagStep_val hqs hQ hb hK hjK hBW hN
    (fun S hS => hH S (List.mem_append_left _ hS))
    (fun S hS => hH S (List.mem_append_right _ hS))
  intro S hS
  rcases List.mem_append.1 hS with hS | hS
  · exact eqSeqs_eval_of_val_eq (h1.trans h2.symm) S hS
  · exact zeroSeqs_eval_of_val_lt (by rw [h1]; exact hprod) S hS

@[blueprint "lem:arith-prod-prodmagres-valid"
  (statement := /-- \emph{The law of the residues of one more factor is valid} under the side
    conditions of the step law, for every prime $q$ of the basis. -/)]
theorem prodMagResLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) {W b K B N q : ℕ}
    (Z : BitSeq V) (Zs : List (BitSeq V)) (hQ : 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod)
    (hb : 1 ≤ b) (hK : K ≤ 2 ^ b) (hjK : Zs.length * B + 1 ≤ K) (hBW : B ≤ W)
    (hN : max W (reconBits qs) ≤ N) (hq : q ∈ qs) :
    (prodMagResLaw qs W b K B Z Zs N q).Valid := by
  intro σ hH
  have hZ : ∀ S ∈ BitSeq.zeroSeqs Z B N, S.eval σ = true :=
    fun S hS => hH S (List.mem_append_right _ hS)
  obtain ⟨hprod, -, h2, hmod⟩ := prodMagStep_val hqs hQ hb hK hjK hBW hN
    (fun S hS => hH S (List.mem_append_left _ hS)) hZ
  have hqp := hqs.prime q hq
  have h0 : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  have hle : Nat.clog 2 qs.prod ≤ reconBits qs := by
    unfold reconBits
    omega
  have hzW : BitSeq.val σ Z W = BitSeq.val σ Z B :=
    val_eq_of_zeroSeqs hZ hBW ((le_max_left _ _).trans hN)
  /-- The value of the first $n_0$ bits of the product, and its residue modulo $q$. -/
  have hlt : BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) * BitSeq.val σ Z B <
      2 ^ Nat.clog 2 qs.prod := lt_of_lt_of_le hprod (hQ.trans h0)
  have hU0 : BitSeq.val σ (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) =
      BitSeq.val σ (prodMagW qs W Zs) (reconBits qs) * BitSeq.val σ Z B := by
    rw [← BitSeq.val_mod σ _ hle, h2]
    exact Nat.mod_eq_of_lt hlt
  have hU : BitSeq.val σ (umulB b K (prodMagW qs W Zs) Z) (Nat.clog 2 qs.prod) % q =
      (BitSeq.val σ Z B * (Zs.map fun Y => BitSeq.val σ Y W).prod) % q := by
    rw [hU0, hmod, Nat.mod_mod_of_dvd _ (List.dvd_prod hq)]
  have hF2 : List.Forall₂ (fun (ρ : ℕ → Formula V) z => IsInd σ ρ q (z % q))
      ((Z :: Zs).map fun Y => resIs q Y W) ((Z :: Zs).map fun Y => BitSeq.val σ Y W) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun Y _ => isInd_resIs σ q Y W q
  intro S hS
  obtain ⟨r, hr, hS⟩ := List.mem_flatMap.1 hS
  refine iffSeqs_eval_of_eq ?_ S hS
  rw [eval_resIs, hU, eval_prodRes hqp hF2 (List.mem_range.1 hr), CRT.crtRes_eq hqp,
    List.map_cons, List.prod_cons, hzW]

@[blueprint "lem:arith-prod-prodmaghigh-valid"
  (statement := /-- \emph{The law of the magnitude bound is valid} for every basis, $B\le W$
    and $N\ge\max(W,n)$. -/)]
theorem prodMagHighLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) {W B N : ℕ}
    (Zs : List (BitSeq V)) (hBW : B ≤ W) (hN : max W (reconBits qs) ≤ N) :
    (prodMagHighLaw qs W B Zs N).Valid := by
  intro σ hH
  have hle : (Zs.map fun Y => BitSeq.val σ Y W).prod ≤ 2 ^ (Zs.length * B) := by
    have h1 := CRT.prod_le_two_pow (zs := Zs.map fun Y => BitSeq.val σ Y W) (B := B) (by
      intro z hz
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hz
      exact (val_lt_of_prodFacHyps hH hY hBW ((le_max_left _ _).trans hN)).2)
    rwa [List.length_map] at h1
  refine zeroSeqs_eval_of_val_lt ?_
  rw [val_prodMagW σ hqs W Zs le_rfl, CRT.crtProdWith_eq_prod_mod hqs]
  exact lt_of_le_of_lt ((Nat.mod_le _ _).trans hle) (Nat.pow_lt_pow_right one_lt_two (by omega))

@[blueprint "lem:arith-prod-prodmagsucc-valid"
  (statement := /-- \emph{The law of the recurrence in one basis is valid} under the side
    conditions of the step law. -/)]
theorem prodMagSuccLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) {W b K B N : ℕ}
    (Z : BitSeq V) (Zs : List (BitSeq V)) (hQ : 2 ^ ((Zs.length + 1) * B + 1) ≤ qs.prod)
    (hb : 1 ≤ b) (hK : K ≤ 2 ^ b) (hjK : Zs.length * B + 1 ≤ K) (hBW : B ≤ W)
    (hN : max W (reconBits qs) ≤ N) : (prodMagSuccLaw qs W b K B Z Zs N).Valid := by
  intro σ hH S hS
  have hZs : ∀ T ∈ prodFacHyps Zs B N, T.eval σ = true := fun T hT => by
    obtain ⟨Y, hY, hT⟩ := List.mem_flatMap.1 hT
    exact hH T (List.mem_flatMap.2 ⟨Y, List.mem_cons_of_mem _ hY, hT⟩)
  have hZ : ∀ T ∈ BitSeq.zeroSeqs Z B N, T.eval σ = true := fun T hT =>
    hH T (List.mem_flatMap.2 ⟨Z, List.mem_cons_self, hT⟩)
  have hF := prodMagHighLaw_valid hqs Zs hBW hN σ hZs
  exact prodMagStepLaw_valid hqs Z Zs hQ hb hK hjK hBW hN σ
    (fun T hT => (List.mem_append.1 hT).elim (hF T) (hZ T)) S (List.mem_append_left _ hS)

@[blueprint "lem:arith-prod-prodmagbasis-valid"
  (statement := /-- \emph{The law of the independence of the basis is valid} for bases with
    products $Q,Q'\ge2^{jB+1}$, $B\le W$ and $N\ge\max(W,n,n')$. -/)]
theorem prodMagBasisLaw_valid {qs qs' : List ℕ} (hqs : CRT.IsBasis qs) (hqs' : CRT.IsBasis qs')
    {W B N : ℕ} (Zs : List (BitSeq V)) (hQ : 2 ^ (Zs.length * B + 1) ≤ qs.prod)
    (hQ' : 2 ^ (Zs.length * B + 1) ≤ qs'.prod) (hBW : B ≤ W)
    (hN : max W (max (reconBits qs) (reconBits qs')) ≤ N) :
    (prodMagBasisLaw qs qs' W B Zs N).Valid := by
  intro σ hH
  have hlt : (Zs.map fun Y => BitSeq.val σ Y W).prod < 2 ^ (Zs.length * B + 1) := by
    have h1 := CRT.prod_le_two_pow (zs := Zs.map fun Y => BitSeq.val σ Y W) (B := B) (by
      intro z hz
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hz
      exact (val_lt_of_prodFacHyps hH hY hBW ((le_max_left _ _).trans hN)).2)
    rw [List.length_map] at h1
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right one_lt_two (by omega))
  refine eqSeqs_eval_of_val_eq ?_
  rw [val_prodMagW σ hqs W Zs (le_max_left _ _), val_prodMagW σ hqs' W Zs (le_max_right _ _),
    CRT.crtProdWith_eq_prod hqs (lt_of_lt_of_le hlt hQ),
    CRT.crtProdWith_eq_prod hqs' (lt_of_lt_of_le hlt hQ')]

@[blueprint "lem:arith-prod-prodmagwidth-valid"
  (statement := /-- \emph{The law of the independence of the reading width is valid} for every
    basis and $W\le W'$. -/)]
theorem prodMagWidthLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) {W W' : ℕ}
    (Zs : List (BitSeq V)) (hW : W ≤ W') : (prodMagWidthLaw qs W W' Zs).Valid := by
  intro σ hH
  refine eqSeqs_eval_of_val_eq ?_
  rw [val_prodMagW σ hqs W' Zs le_rfl, val_prodMagW σ hqs W Zs le_rfl]
  congr 1
  exact List.map_congr_left fun Y hY => (val_lt_of_prodFacHyps hH hY hW le_rfl).1

@[blueprint "lem:arith-prod-prodmagnil-valid"
  (statement := /-- \emph{The law of the empty product is valid} for every basis with
    $Q\ge2$. -/)]
theorem prodMagNilLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) (hQ : 2 ≤ qs.prod) (W : ℕ) :
    (prodMagNilLaw V qs W).Valid := by
  intro σ _
  have h4 := four_mul_prod_le qs
  refine eqSeqs_eval_of_val_eq ?_
  rw [val_prodMagW σ hqs W [] le_rfl, CRT.crtProdWith_eq_prod_mod hqs, BitSeq.val_ofNat,
    List.map_nil, List.prod_nil, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end ArithImpl

end TC0SubExp
