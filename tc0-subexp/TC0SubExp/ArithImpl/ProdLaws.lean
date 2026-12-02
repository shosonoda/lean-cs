import TC0SubExp.ArithImpl.ProdSem
import TC0SubExp.ArithImpl.ProdLawDefs
import TC0SubExp.ArithImpl.LawTools

/-!
# The iterated-multiplication extension: validity of the laws

Theorem module (no `sorry`). The derivability of the three laws of `ProdExtension`
(`prodCanLaw`, `prodPaddingLaw`, `prodSuccLaw`) for the template `prodTemplate`, and the
assembly `prodExtension`, are in `TC0SubExp.ArithImpl.ProdPackage`. This module contains what
does not depend on multiplication: the **validity** of the laws, from the semantic theorems of
`TC0SubExp.ArithImpl.ProdSem`.

* `correct_prodTemplate`, **`prodLaws_valid`**: for every multiplication package `M`, the
  templates `M.add`, `M.mul`, `M.sum`, `prodTemplate` are correct (I1), hence the three laws
  of `ProdExtension M` are valid for `prodTemplate` (for all `m`, `B ≥ 1`, `B' ≥ B`).
* The laws of `TC0SubExp.ArithImpl.ProdLawDefs` about the reconstruction, whose formulas are
  too large to be tested by evaluation beyond one-prime bases, are valid for every basis:
  **`reconResLaw_valid`**, **`reconShiftLaw_valid`**, **`reconUniqueLaw_valid`**.
  Helpers: `isInd_of_oneHotSeqs` (the sequents `oneHotSeqs ρ k` are true iff `ρ` is an
  indicator family), `isInd_shiftInd`, `eqSeqs_eval_of_val_eq`, `iffSeqs_eval_of_eq`.
-/

namespace TC0SubExp

namespace ArithImpl

universe u

open Formula

variable {V : Type u}

/-! ### The three laws of the extension are valid -/

@[blueprint "lem:arith-prod-correct"
  (statement := /-- For every multiplication package $M$, the templates $\mathsf{Add}$,
    $\mathsf{Mul}$, $\mathsf{Sum}$ of $M$ together with the iterated-multiplication template
    $\mathsf{Prod}_{m,B}$ are correct (they satisfy I1). -/)]
theorem correct_prodTemplate (M : MulPackage) :
    (⟨M.add, M.mul, M.sum, prodTemplate⟩ : ArithTemplates).Correct where
  val_add := M.val_add
  isCan_add := M.isCan_add
  val_mul := M.val_mul
  isCan_mul := M.isCan_mul
  val_sum := M.val_sum
  isCan_sum := M.isCan_sum
  val_prod m B _ σ := val_prodTemplate m B σ
  isCan_prod m B _ σ := isCan_prodTemplate m B σ

@[blueprint "lem:arith-prod-laws-valid"
  (statement := /-- \emph{The three laws of the iterated-multiplication extension are valid}
    for the template $\mathsf{Prod}_{m,B}$ over every multiplication package $M$, for all $m$,
    $B\ge1$ (and $B'\ge B$): canonical output, padding and the recurrence
    $\mathsf{Prod}_{m+1}(x_0,\dots,x_m)\doteq\mathsf{Mul}(\mathsf{Prod}_m(x_0,\dots,x_{m-1}),x_m)$.
    (Consequences of I1.) -/)]
theorem prodLaws_valid (M : MulPackage) (m : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    ((⟨M.add, M.mul, M.sum, prodTemplate⟩ : ArithTemplates).prodCanLaw m B).Valid ∧
    (∀ (B' : ℕ) (h : B ≤ B'),
      ((⟨M.add, M.mul, M.sum, prodTemplate⟩ : ArithTemplates).prodPaddingLaw m B B' h).Valid) ∧
    ((⟨M.add, M.mul, M.sum, prodTemplate⟩ : ArithTemplates).prodSuccLaw m B).Valid :=
  ⟨(correct_prodTemplate M).prodCanLaw_valid m hB,
    fun _ h => (correct_prodTemplate M).prodPaddingLaw_valid m h hB,
    (correct_prodTemplate M).prodSuccLaw_valid m hB⟩

/-! ### Indicator families and sequents -/

@[blueprint "lem:arith-prod-isind-of-onehot"
  (statement := /-- If all sequents of $\mathrm{OneHot}_k(\rho)$ are true under $\sigma$, then
    $\rho$ is an indicator family, with range $k$, of some $r_0<k$ under $\sigma$. -/)]
theorem isInd_of_oneHotSeqs {σ : V → Bool} {ρ : ℕ → Formula V} {k : ℕ}
    (h : ∀ S ∈ oneHotSeqs ρ k, S.eval σ = true) : ∃ r₀ < k, IsInd σ ρ k r₀ := by
  have hcover := h ([] ⟹ (List.range k).map ρ) List.mem_cons_self
  rw [Sequent.eval_eq_true_iff] at hcover
  obtain ⟨A, hA, hAt⟩ := hcover (fun A hA => absurd hA List.not_mem_nil)
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hA
  have hr₀k : r₀ < k := List.mem_range.1 hr₀
  refine ⟨r₀, hr₀k, fun r hr => ?_⟩
  by_cases hrr : r = r₀
  · rw [hrr, hAt]
    simp
  · have hfalse : (ρ r).eval σ = false := by
      rcases Nat.lt_or_gt_of_ne hrr with hlt | hgt
      · have hex := h ([ρ r, ρ r₀] ⟹ []) (List.mem_cons_of_mem _ (List.mem_flatMap.2
          ⟨r₀, List.mem_range.2 hr₀k, List.mem_map.2 ⟨r, List.mem_range.2 hlt, rfl⟩⟩))
        rw [Sequent.eval_eq_true_iff] at hex
        by_contra hne
        obtain ⟨B, hB, -⟩ := hex (fun A hA => by
          rcases List.mem_cons.1 hA with rfl | hA
          · simpa using hne
          · rw [List.mem_singleton.1 hA]
            exact hAt)
        exact absurd hB List.not_mem_nil
      · have hex := h ([ρ r₀, ρ r] ⟹ []) (List.mem_cons_of_mem _ (List.mem_flatMap.2
          ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨r₀, List.mem_range.2 hgt, rfl⟩⟩))
        rw [Sequent.eval_eq_true_iff] at hex
        by_contra hne
        obtain ⟨B, hB, -⟩ := hex (fun A hA => by
          rcases List.mem_cons.1 hA with rfl | hA
          · exact hAt
          · rw [List.mem_singleton.1 hA]
            simpa using hne)
        exact absurd hB List.not_mem_nil
    rw [hfalse]
    simp [hrr]

@[blueprint "aux:arithimpl-prod-shift-index"
  (statement := /-- For $r,r_0,e<q$: $(r+q-e)\bmod q=r_0$ iff $r=(r_0+e)\bmod q$. -/)]
theorem shift_index_iff {q r r₀ e : ℕ} (hr : r < q) (hr₀ : r₀ < q) (he : e < q) :
    (r + q - e) % q = r₀ ↔ r = (r₀ + e) % q := by
  have h1 : (r + q - e) % q = if e ≤ r then r - e else r + q - e := by
    split_ifs with h
    · have e1 : r + q - e = r - e + q := by omega
      rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 : (r₀ + e) % q = if r₀ + e < q then r₀ + e else r₀ + e - q := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  split_ifs <;> omega

@[blueprint "lem:arith-prod-isind-shiftind"
  (statement := /-- If $\rho$ is an indicator family of $r_0<q$ with range $q$ under $\sigma$,
    then $\rho\oplus_qd$ is an indicator family of $(r_0+d)\bmod q$. -/)]
theorem isInd_shiftInd {σ : V → Bool} {ρ : ℕ → Formula V} {q r₀ : ℕ} (h : IsInd σ ρ q r₀)
    (hr : r₀ < q) (d : ℕ) : IsInd σ (shiftInd q d ρ) q ((r₀ + d) % q) := by
  intro r hrq
  have hq : 0 < q := by omega
  have e1 : (r₀ + d) % q = (r₀ + d % q) % q := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
  rw [shiftInd, h _ (Nat.mod_lt _ hq), decide_eq_decide, e1]
  exact shift_index_iff hrq hr (Nat.mod_lt _ hq)

@[blueprint "aux:arithimpl-prod-eqseqs-eval"
  (statement := /-- If $\mathrm{val}^n_\sigma(X)=\mathrm{val}^n_\sigma(Y)$, all sequents of
    $X\equiv_nY$ are true under $\sigma$. -/)]
theorem eqSeqs_eval_of_val_eq {σ : V → Bool} {X Y : BitSeq V} {n : ℕ}
    (h : BitSeq.val σ X n = BitSeq.val σ Y n) :
    ∀ S ∈ BitSeq.eqSeqs X Y n, S.eval σ = true := by
  intro S hS
  obtain ⟨i, hi, hS⟩ := BitSeq.mem_eqSeqs.1 hS
  have hb : (X i).eval σ = (Y i).eval σ := by
    have := congrArg (fun m => m.testBit i) h
    simpa [BitSeq.testBit_val, hi] using this
  rcases hS with rfl | rfl
  · rw [Sequent.eval_eq_true_iff]
    intro hall
    exact ⟨Y i, List.mem_singleton_self _, by
      rw [← hb]
      exact hall (X i) (List.mem_singleton_self _)⟩
  · rw [Sequent.eval_eq_true_iff]
    intro hall
    exact ⟨X i, List.mem_singleton_self _, by
      rw [hb]
      exact hall (Y i) (List.mem_singleton_self _)⟩

@[blueprint "aux:arithimpl-prod-iffseqs-eval"
  (statement := /-- If $F$ and $G$ have the same truth value under $\sigma$, the two sequents
    of $F\Leftrightarrow G$ are true under $\sigma$. -/)]
theorem iffSeqs_eval_of_eq {σ : V → Bool} {F G : Formula V} (h : F.eval σ = G.eval σ) :
    ∀ S ∈ Formula.iffSeqs F G, S.eval σ = true := by
  intro S hS
  simp only [Formula.iffSeqs, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · rw [Sequent.eval_eq_true_iff]
    intro hall
    exact ⟨G, List.mem_singleton_self _, by
      rw [← h]
      exact hall F (List.mem_singleton_self _)⟩
  · rw [Sequent.eval_eq_true_iff]
    intro hall
    exact ⟨F, List.mem_singleton_self _, by
      rw [h]
      exact hall G (List.mem_singleton_self _)⟩

/-! ### The laws about the reconstruction are valid -/

@[blueprint "aux:arithimpl-prod-four-mul-le"
  (statement := /-- $4Q\le2^{n_{\mathbf q}}$: the horizon has two spare bits above
    $\lceil\log_2Q\rceil$. -/)]
theorem four_mul_prod_le (qs : List ℕ) : 4 * qs.prod ≤ 2 ^ reconBits qs := by
  have h1 : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  have h2 : 2 ^ (Nat.clog 2 qs.prod + 2) ≤ 2 ^ reconBits qs :=
    Nat.pow_le_pow_right two_pos (by unfold reconBits; omega)
  have h3 : 2 ^ (Nat.clog 2 qs.prod + 2) = 4 * 2 ^ Nat.clog 2 qs.prod := by
    rw [pow_add]
    ring
  omega

@[blueprint "lem:arith-prod-reconres-valid"
  (statement := /-- \emph{The law of the residues of the reconstruction is valid} for every
    basis $\mathbf q$, every prime $q$ of it and all families. -/)]
theorem reconResLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) (ρ : ℕ → ℕ → Formula V) {q : ℕ}
    (hq : q ∈ qs) : (reconResLaw qs ρ q).Valid := by
  intro σ hH
  have hind : ∀ q' ∈ qs, ∃ r₀ < q', IsInd σ (ρ q') q' r₀ := fun q' hq' =>
    isInd_of_oneHotSeqs fun S hS => hH S (List.mem_flatMap.2 ⟨q', hq', hS⟩)
  choose! r hr using hind
  have hF : BitSeq.val σ (reconSeq qs ρ) (reconBits qs) = CRT.crtRecon qs r :=
    val_reconSeq hqs (fun q' hq' => ⟨(hr q' hq').2, (hr q' hq').1⟩) le_rfl
  intro S hS
  obtain ⟨s, hs, hS⟩ := List.mem_flatMap.1 hS
  refine iffSeqs_eval_of_eq ?_ S hS
  rw [eval_resIs, hF, CRT.crtRecon_mod hqs hq, Nat.mod_eq_of_lt (hr q hq).1,
    (hr q hq).2 s (List.mem_range.1 hs), decide_eq_decide]
  exact eq_comm

@[blueprint "lem:arith-prod-reconshift-valid"
  (statement := /-- \emph{The law of the additivity of the reconstruction modulo $Q$ is valid}
    for every basis $\mathbf q$, all families and all constants. -/)]
theorem reconShiftLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) (ρ : ℕ → ℕ → Formula V)
    (d : ℕ → ℕ) : (reconShiftLaw qs ρ d).Valid := by
  intro σ hH
  have hind : ∀ q ∈ qs, ∃ r₀ < q, IsInd σ (ρ q) q r₀ := fun q hq =>
    isInd_of_oneHotSeqs fun S hS => hH S (List.mem_flatMap.2 ⟨q, hq, hS⟩)
  choose! r hr using hind
  have hQ := hqs.prod_pos
  have hL : BitSeq.val σ (reconSeq qs fun q => shiftInd q (d q) (ρ q)) (reconBits qs) =
      CRT.crtRecon qs fun q => (r q + d q) % q :=
    val_reconSeq hqs (fun q hq => ⟨isInd_shiftInd (hr q hq).2 (hr q hq).1 (d q),
      Nat.mod_lt _ (by have := (hr q hq).1; omega)⟩) le_rfl
  have hF : BitSeq.val σ (reconSeq qs ρ) (reconBits qs) = CRT.crtRecon qs r :=
    val_reconSeq hqs (fun q hq => ⟨(hr q hq).2, (hr q hq).1⟩) le_rfl
  have h1 := CRT.crtRecon_lt hQ r
  have h2 := CRT.crtRecon_lt hQ d
  have h4 := four_mul_prod_le qs
  have hD : BitSeq.val σ (BitSeq.ofNat (CRT.crtRecon qs d) : BitSeq V) (reconBits qs) =
      CRT.crtRecon qs d := by
    rw [BitSeq.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine eqSeqs_eval_of_val_eq ?_
  rw [hL, val_umodC σ hQ, val_uadd_of_lt σ _ _ _ (by rw [hF, hD]; omega), hF, hD,
    CRT.crtRecon_add hqs r d]

@[blueprint "lem:arith-prod-reconunique-valid"
  (statement := /-- \emph{The law ``a number below $Q$ is the reconstruction of its residues''
    is valid} for every basis $\mathbf q$ and every bit sequence. -/)]
theorem reconUniqueLaw_valid {qs : List ℕ} (hqs : CRT.IsBasis qs) (U : BitSeq V) :
    (reconUniqueLaw qs U).Valid := by
  intro σ hH
  have hQ := hqs.prod_pos
  have h4 := four_mul_prod_le qs
  have hlt : BitSeq.val σ U (reconBits qs) < qs.prod := by
    have h := hH ([] ⟹ [ult U (BitSeq.ofNat qs.prod) (reconBits qs)])
      (List.mem_append_right _ (List.mem_singleton_self _))
    rw [Sequent.eval_eq_true_iff] at h
    obtain ⟨A, hA, hAt⟩ := h (fun A hA => absurd hA List.not_mem_nil)
    rw [List.mem_singleton.1 hA, eval_ult, BitSeq.val_ofNat, Nat.mod_eq_of_lt (by omega),
      decide_eq_true_eq] at hAt
    exact hAt
  have h0 : qs.prod ≤ 2 ^ Nat.clog 2 qs.prod := Nat.le_pow_clog one_lt_two _
  have hle : Nat.clog 2 qs.prod ≤ reconBits qs := by
    unfold reconBits
    omega
  have hlow : BitSeq.val σ U (Nat.clog 2 qs.prod) = BitSeq.val σ U (reconBits qs) := by
    rw [← BitSeq.val_mod σ U hle, Nat.mod_eq_of_lt (by omega)]
  refine eqSeqs_eval_of_val_eq ?_
  rw [val_reconSeq hqs (r := fun q => BitSeq.val σ U (Nat.clog 2 qs.prod) % q)
    (fun q hq => ⟨isInd_resIs σ q U _ q, Nat.mod_lt _ (hqs.prime q hq).pos⟩) le_rfl,
    CRT.crtRecon_mod_self hqs, hlow, Nat.mod_eq_of_lt hlt]

end ArithImpl

end TC0SubExp
