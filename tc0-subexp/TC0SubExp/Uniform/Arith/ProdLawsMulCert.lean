import TC0SubExp.Uniform.Arith.ProdLawsMul
import TC0SubExp.Uniform.Pilot.CertTools
import TC0SubExp.Uniform.Pilot.FormulaModel
import TC0SubExp.Uniform.Arith.LawCalcIndCert
import TC0SubExp.Uniform.Arith.OpsCert
import TC0SubExp.Uniform.Arith.OpsAddCert
import TC0SubExp.Uniform.Arith.OpsSumCert
import TC0SubExp.Uniform.Arith.OpsMulCert
import TC0SubExp.Uniform.Arith.OpsModCert
import TC0SubExp.Uniform.Arith.OpsProdCert
import TC0SubExp.Uniform.Arith.AddLawsUnsignedCert
import TC0SubExp.Uniform.Arith.AddLawsSignedCert
import TC0SubExp.Uniform.Arith.AddLawsCert
import TC0SubExp.Uniform.Arith.SumLawsUnsignedCert
import TC0SubExp.Uniform.Arith.SumLawsCert
import TC0SubExp.Uniform.Arith.ModLawsCert
import TC0SubExp.Uniform.Arith.ModLawsOrderCert
import TC0SubExp.Uniform.Arith.MulLawsListCert
import TC0SubExp.Uniform.Arith.MulLawsUnsignedCert
import TC0SubExp.Uniform.Arith.MulLawsRingCert
import TC0SubExp.Uniform.Arith.MulLawsSignedCert
import TC0SubExp.Uniform.Arith.MulLawsCert
import TC0SubExp.Uniform.Arith.ProdLawsResCert
import TC0SubExp.Uniform.Arith.ProdLawsReconCert
import TC0SubExp.Uniform.Arith.ProdLawsMulAuxCert
import TC0SubExp.Uniform.Arith.ProdLawsMulResCert

/-!
# Certificates of the generators of `Arith/ProdLawsMul.lean`

Every generator of the twin `TC0SubExp/Uniform/Arith/ProdLawsMul.lean`, in its order, with the
certificate that it is polynomial-time in the model of the context, as a function of its data
(one hypothesis per argument, families
uncurried, no hypothesis about another generator, `@[fun_prop]`, the carry generator at `carryRecGen
τ`). Written by `script/genpack2.py` (`twin-cert`). A certificate that `bitseq_cert [X.gen, X.pack]`
proves (`bitseq_cert2`) is proved; the others are holes (`:= by` and one hole line, with `-- HINT:`
and `-- TEMPLATE:` lines above) to be filled; a generator without a statement stands as a `-- NONE:`
comment.
-/

namespace TC0SubExp

open Formula PTK

namespace ArithImpl

/-! ### The reconstruction law reads its family only on the basis and at the modulus -/

section ReconCongr
variable {V : Type} [DecidableEq V]

/-- The empty suffix. -/
private theorem reconSuffix_zero' {γ : Type} (L : List γ) : reconSuffix L 0 = [] := by
  simp [reconSuffix]

/-- The whole list as a suffix. -/
private theorem reconSuffix_length' {γ : Type} (L : List γ) : reconSuffix L L.length = L := by
  simp [reconSuffix]

/-- A `flatMap` over a list, as a `flatMap` over the indices of its members. -/
private theorem flatMap_eq_range' {γ δ : Type} (L : List γ) (d : γ) (f : γ → List δ) :
    L.flatMap f = (List.range L.length).flatMap fun k => f (L.getD k d) := by
  have : (List.range L.length).map (fun k => L.getD k d) = L := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp [List.getElem?_eq_getElem h2]
  conv_lhs => rw [← this]
  rw [List.flatMap_map]

/-- The members of a suffix of a list are members of the list. -/
private theorem reconSuffix_subset' (L : List ℕ) (j : ℕ) : ∀ p ∈ reconSuffix L j, p ∈ L :=
  fun _ hp => List.mem_of_mem_drop hp

/-- The new member of the suffix of length `i + 1`, for `i` below the length, is in the list. -/
private theorem reconSuffix_headD_mem' (L : List ℕ) {i : ℕ} (hi : i < L.length) :
    (reconSuffix L (i + 1)).headD default ∈ L := by
  unfold reconSuffix
  have : L.length - (i + 1) < L.length := by omega
  rw [List.headD_eq_head?, List.head?_drop, List.getElem?_eq_getElem this]
  simp

omit [DecidableEq V] in
/-- The invariant generator reads its step only below the number of steps. -/
private theorem invariantGen_congr {π₀ πQ : List (Derivation V)} {σ σ' : ℕ → List (Derivation V)}
    (n : ℕ) (h : ∀ i < n, σ i = σ' i) : invariantGen π₀ σ n πQ = invariantGen π₀ σ' n πQ := by
  unfold invariantGen
  rw [List.flatMap_congr fun i hi => by rw [h i (List.mem_range.1 hi)]]

/-- `selSum_ult.gen` reads the family and the one-hot derivations only on the members of `L`. -/
private theorem selSum_ult_gen_congr (τ : TautFam) (qs : List ℕ) {ρ ρ' : ℕ → ℕ → Formula V}
    {h h' : ℕ → List (Derivation V)} (L : List ℕ) (n : ℕ) (hs : List (Sequent V))
    (e : ∀ p ∈ L, ρ p = ρ' p ∧ h p = h' p) :
    selSum_ult.gen τ (carryRecGen τ) V qs ρ L n hs h =
      selSum_ult.gen τ (carryRecGen τ) V qs ρ' L n hs h' := by
  have hmap : ∀ j, (reconSuffix L j).map (fun p => selSeq p (CRT.crtMul qs p) (ρ p)) =
      (reconSuffix L j).map (fun p => selSeq p (CRT.crtMul qs p) (ρ' p)) := fun j =>
    List.map_congr_left fun p hp => by rw [(e p (reconSuffix_subset' L j p hp)).1]
  have hmapL : L.map (fun p => selSeq p (CRT.crtMul qs p) (ρ p)) =
      L.map (fun p => selSeq p (CRT.crtMul qs p) (ρ' p)) :=
    List.map_congr_left fun p hp => by rw [(e p hp).1]
  simp only [selSum_ult.gen, selSum_ult.pack, hmap, hmapL]
  refine congrArg (List.headD · []) (invariantGen_congr _ fun i hi => ?_)
  obtain ⟨e1, e2⟩ := e _ (reconSuffix_headD_mem' L hi)
  simp only [List.map_cons, e1, e2, hmap]

/-- `reconSum_res.gen` reads the family and the one-hot derivations only on the basis, and the
family at the modulus `q`. -/
private theorem reconSum_res_gen_congr (τ : TautFam) (qs : List ℕ) {ρ ρ' : ℕ → ℕ → Formula V}
    {h h' : ℕ → List (Derivation V)} (q n : ℕ) (hs : List (Sequent V))
    (e : ∀ p ∈ qs, ρ p = ρ' p ∧ h p = h' p) (eq : ρ q = ρ' q) :
    reconSum_res.gen τ (carryRecGen τ) V qs ρ q n hs h =
      reconSum_res.gen τ (carryRecGen τ) V qs ρ' q n hs h' := by
  have hmap : ∀ j, (reconSuffix qs j).map (fun p => selSeq p (CRT.crtMul qs p) (ρ p)) =
      (reconSuffix qs j).map (fun p => selSeq p (CRT.crtMul qs p) (ρ' p)) := fun j =>
    List.map_congr_left fun p hp => by rw [(e p (reconSuffix_subset' qs j p hp)).1]
  have hmapL : qs.map (fun p => selSeq p (CRT.crtMul qs p) (ρ p)) =
      qs.map (fun p => selSeq p (CRT.crtMul qs p) (ρ' p)) :=
    List.map_congr_left fun p hp => by rw [(e p hp).1]
  have hsel : ∀ j hs, selSum_ult.gen τ (carryRecGen τ) V qs ρ (reconSuffix qs j) n hs h =
      selSum_ult.gen τ (carryRecGen τ) V qs ρ' (reconSuffix qs j) n hs h' := fun j hs =>
    selSum_ult_gen_congr τ qs _ n hs fun p hp => e p (reconSuffix_subset' qs j p hp)
  simp only [reconSum_res.gen, reconSum_res.pack, hmap, hmapL, eq, hsel]
  refine invariantGen_congr _ fun i hi => ?_
  obtain ⟨e1, e2⟩ := e _ (reconSuffix_headD_mem' qs hi)
  simp only [List.map_cons, e1, e2, hmap]

/-- `reconResLaw.gen` reads the family only on the basis and at the modulus `q`: a family that
is exponential at a modulus outside the basis (`resIs 0`) can be replaced by its successor form. -/
private theorem reconResLaw_gen_congr (τ : TautFam) (qs : List ℕ) {ρ ρ' : ℕ → ℕ → Formula V}
    (q : ℕ) (e : ∀ p ∈ qs, ρ p = ρ' p) (eq : ρ q = ρ' q) :
    reconResLaw.gen τ (carryRecGen τ) V qs ρ q = reconResLaw.gen τ (carryRecGen τ) V qs ρ' q := by
  have hS : reconSum qs ρ = reconSum qs ρ' := by
    unfold reconSum
    rw [List.map_congr_left fun p hp => by rw [e p hp]]
  have hH : (reconResLaw qs ρ q).hyps = (reconResLaw qs ρ' q).hyps := by
    simp only [reconResLaw]
    exact List.flatMap_congr fun p hp => by rw [e p hp]
  have hR : ∀ hs, reconSum_res.gen τ (carryRecGen τ) V qs ρ q (reconBits qs) hs
      (fun p => List.map hypLe.gen (oneHotSeqs (ρ p) p)) =
      reconSum_res.gen τ (carryRecGen τ) V qs ρ' q (reconBits qs) hs
      (fun p => List.map hypLe.gen (oneHotSeqs (ρ' p) p)) := fun hs =>
    reconSum_res_gen_congr τ qs q _ hs (fun p hp => ⟨e p hp, by rw [e p hp]⟩) eq
  simp only [reconResLaw.gen, reconResLaw.pack, hS, hH, hR, eq]
/-- The variables `(q, r)` of a reconstruction template have a positive modulus `q`. -/
private theorem reconSeq_var_vars_pos' (qs : List ℕ) (i : ℕ) :
    ∀ v ∈ (reconSeq qs (fun q r => var (q, r)) i).vars, 1 ≤ v.1 := by
  have e : reconSeq qs (fun q r => var (q, r)) i =
      (reconSeq qs (fun q r => var (q, r)) i).subst fun v => var (v.1 - 1 + 1, v.2) := by
    have h := congrFun (reconSeq_subst (fun v : ℕ × ℕ => var (v.1 - 1 + 1, v.2)) qs
      (fun q r => var (q, r))) i
    simp only [BitSeq.subst, subst_var] at h
    rw [h, reconSeq_pos]
  intro v hv
  rw [e, vars_subst] at hv
  simp only [List.mem_flatMap, vars_var, List.mem_singleton] at hv
  obtain ⟨w, -, rfl⟩ := hv
  omega

/-- The flat congruence generator on the template of a reconstruction over the variables
`(q, r)`: the substitutions and the derivations are read at the successor form `q - 1 + 1` of the
modulus. -/
private theorem iffSeqsSubstCongrFlat_gen_reconSeq' (θ θ' : ℕ × ℕ → Formula V)
    (ς : ℕ × ℕ → List (Derivation V)) (qs : List ℕ) (i : ℕ) :
    iffSeqsSubstCongrFlat.gen θ θ' (reconSeq qs (fun q r => var (q, r)) i) ς =
      iffSeqsSubstCongrFlat.gen (fun v => θ (v.1 - 1 + 1, v.2)) (fun v => θ' (v.1 - 1 + 1, v.2))
        (reconSeq qs (fun q r => var (q - 1 + 1, r)) i) (fun v => ς (v.1 - 1 + 1, v.2)) := by
  have e0 := reconSeq_pos qs (fun q r => (var (q, r) : Formula (ℕ × ℕ)))
  rw [← e0]
  refine iffSeqsSubstCongrFlat_gen_congr _ fun v hv => ?_
  have h := reconSeq_var_vars_pos' qs i v hv
  have e : (v.1 - 1 + 1, v.2) = v := Prod.ext (by simp only; omega) rfl
  simp only [e, and_self]

end ReconCongr

section

variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]

/-- Certificate of `prodMagRes_resHighTwo.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodmagres-reshightwo-gen-poly-time"
  (statement := /-- The generator of `prodMagRes\_resHighTwo` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagRes_resHighTwo.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {q : α → ℕ} {X : α → BitSeq U} {a W W' : α → ℕ} {π₁ π₂ : α → List (Derivation U)}
    (_hq : PolyTime q) (_hX : PolyTime fun p : α × ℕ => X p.1 p.2) (_ha : PolyTime a)
    (_hW : PolyTime W) (_hW' : PolyTime W') (_hπ₁ : PolyTime π₁) (_hπ₂ : PolyTime π₂)
    (_hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime (fun ξ => prodMagRes_resHighTwo.gen τ U (q ξ) (X ξ) (a ξ) (W ξ) (W' ξ) (π₁ ξ) (π₂ ξ))
      := by
  bitseq_cert2 [prodMagRes_resHighTwo.gen, prodMagRes_resHighTwo.pack]

/-- Certificate of `prodMagRes_umulHigh.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:prodmagres-umulhigh-gen-poly-time"
  (statement := /-- The generator of `prodMagRes\_umulHigh` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagRes_umulHigh.gen_polyTime (τ : TautFam) {b K : α → ℕ} {F Z : α → BitSeq U}
    {a B n : α → ℕ} {π₁ π₂ : α → List (Derivation U)} (_hb : PolyTime b) (_hK : PolyTime K)
    (_hF : PolyTime fun p : α × ℕ => F p.1 p.2) (_hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (_ha : PolyTime a) (_hB : PolyTime B) (_hn : PolyTime n) (_hπ₁ : PolyTime π₁)
    (_hπ₂ : PolyTime π₂) (_hpow_b : PolyTime fun ξ => 2 ^ b ξ) :
    PolyTime
      (fun ξ => prodMagRes_umulHigh.gen τ (carryRecGen τ) U (b ξ) (K ξ) (F ξ) (Z ξ) (a ξ) (B ξ)
        (n ξ) (π₁ ξ) (π₂ ξ)) := by
  bitseq_cert2 [prodMagRes_umulHigh.gen, prodMagRes_umulHigh.pack]

/-- Certificate of `prodMagRes_zeroSeqs_extend.gen`: polynomial time in the model of the context, as
a function of its data (one hypothesis per argument, no hypothesis about another generator). -/
@[fun_prop, blueprint "uni:prodmagres-zeroseqs-extend-gen-poly-time"
  (statement := /-- The generator of `prodMagRes\_zeroSeqs\_extend` is polynomial-time, in every
    model of polynomial-time computation for the law tools, as a function of its data: the bits of
    the bit sequences are polynomial-time functions of the input and of the position (in unary).
    -/)]
theorem prodMagRes_zeroSeqs_extend.gen_polyTime [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {W : α → ℕ} {Zs : α → List (BitSeq U)} {a K : α → ℕ}
    {π₁ : α → List (Derivation U)} (_hqs : PolyTime qs) (_hW : PolyTime W)
    (_hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (_ha : PolyTime a)
    (_hK : PolyTime K) (_hπ₁ : PolyTime π₁) :
    PolyTime (fun ξ => prodMagRes_zeroSeqs_extend.gen U (qs ξ) (W ξ) (Zs ξ) (a ξ) (K ξ) (π₁ ξ)) :=
      by
  bitseq_cert2 [prodMagRes_zeroSeqs_extend.gen, prodMagRes_zeroSeqs_extend.pack]

/-- A line of `prodMagRes_mulInd.gen`: the residue `r` in the case `(a₀, s)`. -/
private theorem mulInd_line_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {β : Type} [HasCode β] {q b K n a B a₀ s r : β → ℕ} {F Z : β → BitSeq U}
    {π₁ π₂ : β → List (Derivation U)} (hq : PolyTime q) (hb : PolyTime b) (hK : PolyTime K)
    (hF : PolyTime fun p : β × ℕ => F p.1 p.2) (hZ : PolyTime fun p : β × ℕ => Z p.1 p.2)
    (ha : PolyTime a) (hB : PolyTime B) (hn : PolyTime n) (ha₀ : PolyTime a₀)
    (hs : PolyTime s) (hr : PolyTime r) (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime fun ξ =>
      iffSeqsOfDecSeq.gen (a₀ ξ * s ξ % q ξ = r ξ)
        (mulInd (q ξ) (resIs (q ξ) (F ξ) (K ξ)) (resIs (q ξ) (Z ξ) (n ξ)) (r ξ))
        (resIs (q ξ) (umulB (b ξ) (K ξ) (F ξ) (Z ξ)) (n ξ) (r ξ))
        (decSeqSubst.gen (mulIndAtoms (a₀ ξ) (s ξ))
          (Sum.elim (resIs (q ξ) (F ξ) (K ξ)) (resIs (q ξ) (Z ξ) (n ξ)))
          (mulInd (q ξ) (fun a => var (Sum.inl a)) (fun b => var (Sum.inr b)) (r ξ))
          (Sum.elim (oneHotCaseDecSeq.gen (resIs (q ξ) (F ξ) (K ξ)) (q ξ)
              (modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (F ξ) (K ξ))) (a₀ ξ))
            (oneHotCaseDecSeq.gen (resIs (q ξ) (Z ξ) (n ξ)) (q ξ)
              (modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (Z ξ) (n ξ))) (s ξ))))
        (oneHotDecSeq.gen
          (fun r => modIs (q ξ) r (modList (q ξ) (umulB (b ξ) (K ξ) (F ξ) (Z ξ)) (n ξ)))
          (q ξ) (modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (umulB (b ξ) (K ξ) (F ξ) (Z ξ)) (n ξ)))
          (a₀ ξ * s ξ % q ξ) (r ξ)
          (cutAppendLe.gen (resIs (q ξ) (Z ξ) (n ξ) (s ξ)) [] [] []
            [resIs (q ξ) (umulB (b ξ) (K ξ) (F ξ) (Z ξ)) (n ξ) (a₀ ξ * s ξ % q ξ)]
            (oneHotCaseDecSeq.gen (resIs (q ξ) (Z ξ) (n ξ)) (q ξ)
              (modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (Z ξ) (n ξ))) (s ξ) (s ξ))
            (cutAppendLe.gen (resIs (q ξ) (F ξ) (K ξ) (a₀ ξ)) [] [resIs (q ξ) (Z ξ) (n ξ) (s ξ)] []
              [resIs (q ξ) (umulB (b ξ) (K ξ) (F ξ) (Z ξ)) (n ξ) (a₀ ξ * s ξ % q ξ)]
              (oneHotCaseDecSeq.gen (resIs (q ξ) (F ξ) (K ξ)) (q ξ)
                (modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (F ξ) (K ξ))) (a₀ ξ) (a₀ ξ))
              (lookupGen (resMulLaw (q ξ) (b ξ) (K ξ) (F ξ) (Z ξ) (a ξ) (B ξ) (n ξ)).concl
                (List.map (fun x => (π₁ ξ ++ π₂ ξ).flatten ++ x)
                  (resMulLaw.gen τ (carryRecGen τ) U (q ξ) (b ξ) (K ξ) (F ξ) (Z ξ) (a ξ) (B ξ)
                    (n ξ)))
                ([resIs (q ξ) (F ξ) (K ξ) (a₀ ξ), resIs (q ξ) (Z ξ) (n ξ) (s ξ)] ⟹
                  [resIs (q ξ) (umulB (b ξ) (K ξ) (F ξ) (Z ξ)) (n ξ) (a₀ ξ * s ξ % q ξ)]))))) := by
  have hP : PolyTime fun p : β × ℕ => umulB (b p.1) (K p.1) (F p.1) (Z p.1) p.2 :=
    umulB_polyTime (by fun_prop) (hpow_b.comp (g := fun p : β × ℕ => p.1) (by fun_prop))
      (by fun_prop) (OpsProdCert.bits_comp (g := fun p : β × ℕ => p.1) hF (by fun_prop))
      (OpsProdCert.bits_comp (g := fun p : β × ℕ => p.1) hZ (by fun_prop)) (by fun_prop)
  have hC : PolyTime fun ξ => (resMulLaw (q ξ) (b ξ) (K ξ) (F ξ) (Z ξ) (a ξ) (B ξ) (n ξ)).concl :=
    resMulLaw_concl_polyTime hq hb hpow_b hK hF hZ hn
  have hM : PolyTime fun ξ =>
      resMulLaw.gen τ (carryRecGen τ) U (q ξ) (b ξ) (K ξ) (F ξ) (Z ξ) (a ξ) (B ξ) (n ξ) :=
    resMulLaw.gen_polyTime τ hq hb hK hF hZ ha hB hn hpow_b hq1
  have hOF : PolyTime fun ξ => modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (F ξ) (K ξ)) :=
    modOneHotLaw.gen_polyTime τ hq (by fun_prop) hq1
  have hOZ : PolyTime fun ξ => modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (Z ξ) (n ξ)) :=
    modOneHotLaw.gen_polyTime τ hq (by fun_prop) hq1
  have hOP : PolyTime fun ξ =>
      modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (umulB (b ξ) (K ξ) (F ξ) (Z ξ)) (n ξ)) :=
    modOneHotLaw.gen_polyTime τ hq (by fun_prop) hq1
  have hRF : PolyTime fun p : β × ℕ => resIs (q p.1) (F p.1) (K p.1) p.2 := by
    fun_prop (disch := cert_disch)
  have hRZ : PolyTime fun p : β × ℕ => resIs (q p.1) (Z p.1) (n p.1) p.2 := by
    fun_prop (disch := cert_disch)
  have hS : PolyTime fun ξ => decSeqSubst.gen (mulIndAtoms (a₀ ξ) (s ξ))
      (Sum.elim (resIs (q ξ) (F ξ) (K ξ)) (resIs (q ξ) (Z ξ) (n ξ)))
      (mulInd (q ξ) (fun a => var (Sum.inl a)) (fun b => var (Sum.inr b)) (r ξ))
      (Sum.elim (oneHotCaseDecSeq.gen (resIs (q ξ) (F ξ) (K ξ)) (q ξ)
          (modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (F ξ) (K ξ))) (a₀ ξ))
        (oneHotCaseDecSeq.gen (resIs (q ξ) (Z ξ) (n ξ)) (q ξ)
          (modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (Z ξ) (n ξ))) (s ξ))) := by
    have hs2 : PolyTime fun t : β × (ℕ ⊕ ℕ) => t.2 := by fun_prop
    have hg : PolyTime fun t : (β × (ℕ ⊕ ℕ)) × ℕ => (t.1.1, t.2) := by fun_prop
    have hg1 : PolyTime fun t : (β × (ℕ ⊕ ℕ)) × ℕ => t.1.1 := by fun_prop
    refine decSeqSubst.gen_polyTime ?_ ?_ (by fun_prop) ?_
    · have h := PolyTime.sumElim (s := fun t : β × (ℕ ⊕ ℕ) => t.2)
        (f := fun t c => decide (c = a₀ t.1)) (g := fun t c => decide (c = s t.1)) hs2
        (by fun_prop) (by fun_prop)
      refine h.congr fun t => ?_
      simp [mulIndAtoms]
    · exact PolyTime.sumElim hs2 (hRF.comp hg) (hRZ.comp hg)
    · exact PolyTime.sumElim hs2
        (oneHotCaseDecSeq.gen_polyTime (hRF.comp (g := fun t : ((β × (ℕ ⊕ ℕ)) × ℕ) × ℕ =>
            (t.1.1.1, t.2)) (by fun_prop)) (hq.comp hg1) (hOF.comp hg1) (ha₀.comp hg1)
          (by fun_prop))
        (oneHotCaseDecSeq.gen_polyTime (hRZ.comp (g := fun t : ((β × (ℕ ⊕ ℕ)) × ℕ) × ℕ =>
            (t.1.1.1, t.2)) (by fun_prop)) (hq.comp hg1) (hOZ.comp hg1) (hs.comp hg1)
          (by fun_prop))
  refine iffSeqsOfDecSeq.gen_polyTime (by fun_prop) (by fun_prop (disch := cert_disch))
    (by fun_prop (disch := cert_disch)) hS ?_
  fun_prop (disch := cert_disch)

/-- Certificate of `prodMagRes_mulInd.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). -/
@[fun_prop, blueprint "uni:prodmagres-mulind-gen-poly-time"
  (statement := /-- The generator of `prodMagRes\_mulInd` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagRes_mulInd.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {hs : α → List (Sequent U)} {q b K : α → ℕ} {F Z : α → BitSeq U} {a B n : α → ℕ}
    {π₁ π₂ : α → List (Derivation U)} (hhs : PolyTime hs) (hq : PolyTime q) (hb : PolyTime b)
    (hK : PolyTime K) (hF : PolyTime fun p : α × ℕ => F p.1 p.2)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2) (ha : PolyTime a) (hB : PolyTime B) (hn : PolyTime n)
    (hπ₁ : PolyTime π₁) (hπ₂ : PolyTime π₂) (hpow_b : PolyTime fun ξ => 2 ^ b ξ)
    (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => prodMagRes_mulInd.gen τ (carryRecGen τ) U (hs ξ) (q ξ) (b ξ) (K ξ) (F ξ) (Z ξ)
        (a ξ) (B ξ) (n ξ) (π₁ ξ) (π₂ ξ)) := by
  have hg : PolyTime fun t : ((α × ℕ) × ℕ) × ℕ => t.1.1.1 := by fun_prop
  have hL := mulInd_line_polyTime (U := U) τ (β := ((α × ℕ) × ℕ) × ℕ) (q := fun t => q t.1.1.1)
    (b := fun t => b t.1.1.1) (K := fun t => K t.1.1.1) (n := fun t => n t.1.1.1)
    (a := fun t => a t.1.1.1) (B := fun t => B t.1.1.1) (a₀ := fun t => t.1.1.2)
    (s := fun t => t.1.2) (r := fun t => t.2) (F := fun t => F t.1.1.1) (Z := fun t => Z t.1.1.1)
    (π₁ := fun t => π₁ t.1.1.1) (π₂ := fun t => π₂ t.1.1.1) (hq.comp hg) (hb.comp hg)
    (hK.comp hg) (OpsProdCert.bits_comp hF hg) (OpsProdCert.bits_comp hZ hg) (ha.comp hg)
    (hB.comp hg) (hn.comp hg) (by fun_prop) (by fun_prop) (by fun_prop) (hπ₁.comp hg)
    (hπ₂.comp hg) (hpow_b.comp hg) (fun t => hq1 t.1.1.1)
  have hOF : PolyTime fun ξ => modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (F ξ) (K ξ)) :=
    modOneHotLaw.gen_polyTime τ hq (by fun_prop) hq1
  have hOZ : PolyTime fun ξ => modOneHotLaw.gen τ U (q ξ) (modList (q ξ) (Z ξ) (n ξ)) :=
    modOneHotLaw.gen_polyTime τ hq (by fun_prop) hq1
  simp only [prodMagRes_mulInd.gen, prodMagRes_mulInd.pack]
  refine byCasesRange₂.gen_polyTime (by fun_prop (disch := cert_disch))
    (by fun_prop (disch := cert_disch)) hq hq hhs ?_ (by fun_prop) (by fun_prop)
  exact PolyTime.flatMap hL (by fun_prop)

omit [DecidableEq U] in
/-- The residue indicators of a list at a modulus, read as rows at a positive modulus. -/
private theorem resIs_rows_polyTime [PolyTimeModPrims] [PolyTimeCRTData] {β : Type} [HasCode β]
    {q W : β → ℕ} {Zs : β → List (BitSeq U)} (hq : PolyTime q) (hW : PolyTime W)
    (hZs : PolyTime fun p : β × ℕ => (Zs p.1).map fun X => X p.2) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime fun p : β × ℕ => ((Zs p.1).map fun Y => resIs (q p.1) Y (W p.1)).map
      fun ρ => ρ p.2 := by
  refine (resIs_map_polyTime (q := fun p : β × ℕ => q p.1) (W := fun p => W p.1)
    (r := fun p => p.2) (Zs := fun p => Zs p.1) (fun p => hq1 p.1) (by fun_prop)
    (by fun_prop) (by fun_prop)
    (OpsProdCert.rows_comp (g := fun p : β × ℕ => p.1) hZs (by fun_prop))).congr fun p => ?_
  simp [Function.comp_def]

/-- Certificate of `prodMagRes_resProd.gen`: polynomial time in the model of the context, as a
function of its data (one hypothesis per argument, no hypothesis about another generator, the carry
generator at `carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` of the product `Q`
of the basis less one come from `PolyTimeCRTData`, as for `reconResLaw.gen_polyTime`. -/
@[fun_prop, blueprint "uni:prodmagres-resprod-gen-poly-time"
  (statement := /-- The generator of `prodMagRes\_resProd` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagRes_resProd.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {W K a q : α → ℕ} {Zs : α → List (BitSeq U)} {π₁ : α → List (Derivation U)}
    (hqs : PolyTime qs) (hW : PolyTime W) (hK : PolyTime K) (ha : PolyTime a) (hq : PolyTime q)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hπ₁ : PolyTime π₁)
    (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => prodMagRes_resProd.gen τ (carryRecGen τ) U (qs ξ) (W ξ) (K ξ) (a ξ) (q ξ) (Zs ξ)
        (π₁ ξ)) := by
  have hg : PolyTime fun p : α × ℕ => p.1 := by fun_prop
  have hrecon : PolyTime fun ξ => reconResLaw.gen τ (carryRecGen τ) U (qs ξ)
      (fun q' => prodRes q' ((Zs ξ).map fun Y => resIs q' Y (W ξ))) (q ξ) := by
    have hρ : PolyTime fun t : α × ℕ × ℕ =>
        prodRes (t.2.1 - 1 + 1) ((Zs t.1).map fun Y => resIs (t.2.1 - 1 + 1) Y (W t.1)) t.2.2 :=
      prodRes_polyTime (by fun_prop)
        (resIs_rows_polyTime (q := fun t : α × ℕ × ℕ => t.2.1 - 1 + 1) (W := fun t => W t.1)
          (Zs := fun t => Zs t.1) (by fun_prop) (by fun_prop)
          (OpsProdCert.rows_comp (g := fun t : α × ℕ × ℕ => t.1) hZs (by fun_prop))
          (fun _ => by omega)) (by fun_prop)
    refine (reconResLaw.gen_polyTime τ (U := U)
      (ρ := fun ξ q' => prodRes (q' - 1 + 1) ((Zs ξ).map fun Y => resIs (q' - 1 + 1) Y (W ξ)))
      hqs hρ hq hq1_qs hq1).congr fun ξ => reconResLaw_gen_congr τ _ _ (fun p hp => ?_) ?_
    · rw [Nat.sub_add_cancel (hq1_qs ξ p hp)]
    · rw [Nat.sub_add_cancel (hq1 ξ)]
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs hg) (by fun_prop)
  have hP₂ : PolyTime fun s : (α × ℕ) × ℕ => prodMagW (qs s.1.1) (W s.1.1) (Zs s.1.1) s.2 :=
    OpsProdCert.bits_comp (X := fun ξ => prodMagW (qs ξ) (W ξ) (Zs ξ)) hP hg
  have hR : PolyTime fun ξ => reconBits (qs ξ) := by fun_prop
  have hZE : PolyTime fun ξ => prodMagRes_zeroSeqs_extend.gen U (qs ξ) (W ξ) (Zs ξ) (a ξ) (K ξ)
      (π₁ ξ) := prodMagRes_zeroSeqs_extend.gen_polyTime hqs hW hZs ha hK hπ₁
  have hHT : PolyTime fun ξ => prodMagRes_resHighTwo.gen τ U (q ξ) (prodMagW (qs ξ) (W ξ) (Zs ξ))
      (a ξ) (K ξ) (reconBits (qs ξ)) (prodMagRes_zeroSeqs_extend.gen U (qs ξ) (W ξ) (Zs ξ) (a ξ)
        (K ξ) (π₁ ξ)) (π₁ ξ) :=
    prodMagRes_resHighTwo.gen_polyTime τ hq hP ha hK hR hZE hπ₁ hq1
  have hO₁ : PolyTime fun ξ => (qs ξ).flatMap fun q' =>
      prodResOneHotLaw.gen τ U (q' - 1 + 1) ((Zs ξ).map fun Y => resIs (q' - 1 + 1) Y (W ξ)) :=
    PolyTime.flatMap (prodResOneHotLaw.gen_polyTime τ (q := fun p : α × ℕ => p.2 - 1 + 1)
      (ρs := fun p => (Zs p.1).map fun Y => resIs (p.2 - 1 + 1) Y (W p.1)) (by fun_prop)
      (resIs_rows_polyTime (q := fun p : α × ℕ => p.2 - 1 + 1) (W := fun p => W p.1)
        (Zs := fun p => Zs p.1) (by fun_prop) (by fun_prop)
        (OpsProdCert.rows_comp hZs hg) (fun _ => by omega)) (fun _ => by omega)) hqs
  have hO : PolyTime fun ξ => ((qs ξ).flatMap fun q' =>
      prodResOneHotLaw.gen τ U q' ((Zs ξ).map fun Y => resIs q' Y (W ξ))).flatten := by
    refine (PolyTime.flatten hO₁).congr fun ξ => ?_
    congr 1
    refine List.flatMap_congr fun q' hq' => ?_
    rw [Nat.sub_add_cancel (hq1_qs ξ q' hq')]
  have hRs : PolyTime fun s : (α × ℕ) × ℕ =>
      ((Zs s.1.1).map fun Y => resIs (q s.1.1) Y (W s.1.1)).map fun ρ => ρ s.2 :=
    resIs_rows_polyTime (q := fun p : α × ℕ => q p.1) (W := fun p => W p.1)
      (Zs := fun p => Zs p.1) (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp hZs hg) (fun p => hq1 p.1)
  have hL : PolyTime fun p : α × ℕ => iffSeqsTrans.gen
      (resIs (q p.1) (prodMagW (qs p.1) (W p.1) (Zs p.1)) (K p.1) p.2)
      (resIs (q p.1) (prodMagW (qs p.1) (W p.1) (Zs p.1)) (reconBits (qs p.1)) p.2)
      (prodRes (q p.1) ((Zs p.1).map fun Y => resIs (q p.1) Y (W p.1)) p.2)
      (List.take 2 (List.drop (2 * p.2) (prodMagRes_resHighTwo.gen τ U (q p.1)
        (prodMagW (qs p.1) (W p.1) (Zs p.1)) (a p.1) (K p.1) (reconBits (qs p.1))
        (prodMagRes_zeroSeqs_extend.gen U (qs p.1) (W p.1) (Zs p.1) (a p.1) (K p.1) (π₁ p.1))
        (π₁ p.1))))
      (List.take 2 (List.drop (2 * p.2) (List.map (fun x => ((qs p.1).flatMap fun q' =>
        prodResOneHotLaw.gen τ U q' ((Zs p.1).map fun Y => resIs q' Y (W p.1))).flatten ++ x)
        (reconResLaw.gen τ (carryRecGen τ) U (qs p.1)
          (fun q' => prodRes q' ((Zs p.1).map fun Y => resIs q' Y (W p.1))) (q p.1))))) := by
    have hq' := hq.comp hg
    refine iffSeqsTrans.gen_polyTime ?_ ?_ ?_ ?_ ?_
    · exact OpsModCert.resIs_polyTime (fun p => hq1 p.1) hq' hP₂ (by fun_prop) (by fun_prop)
    · exact OpsModCert.resIs_polyTime (fun p => hq1 p.1) hq' hP₂ (by fun_prop) (by fun_prop)
    · exact prodRes_polyTime hq' hRs (by fun_prop)
    · have := hHT.comp hg
      fun_prop
    · have h1 := hO.comp hg
      have h2 := hrecon.comp hg
      have h3 : PolyTime fun t : (α × ℕ) × Derivation U =>
          ((qs t.1.1).flatMap fun q' =>
            prodResOneHotLaw.gen τ U q' ((Zs t.1.1).map fun Y => resIs q' Y (W t.1.1))).flatten ++
            t.2 := PolyTime.append (h1.comp (g := fun t : (α × ℕ) × Derivation U => t.1)
              (by fun_prop)) (by fun_prop)
      have h4 := PolyTime.map (f := fun (p : α × ℕ) x => ((qs p.1).flatMap fun q' =>
        prodResOneHotLaw.gen τ U q' ((Zs p.1).map fun Y => resIs q' Y (W p.1))).flatten ++ x) h3 h2
      fun_prop
  simp only [prodMagRes_resProd.gen, prodMagRes_resProd.pack]
  exact PolyTime.flatMap hL (by fun_prop)

omit [DecidableEq U] in
/-- The invariant generator, from its parts (the step as a function of the input and the
index). -/
private theorem invariantGen_polyTime {β : Type} [HasCode β] {π₀ πQ : β → List (Derivation U)}
    {σ : β → ℕ → List (Derivation U)} {n : β → ℕ} (h₀ : PolyTime π₀)
    (hσ : PolyTime fun p : β × ℕ => σ p.1 p.2) (hn : PolyTime n) (hQ : PolyTime πQ) :
    PolyTime fun ξ => invariantGen (π₀ ξ) (σ ξ) (n ξ) (πQ ξ) := by
  unfold invariantGen
  have h₀' := h₀.comp (g := fun p : β × Derivation U => p.1) (by fun_prop)
  have h1 : PolyTime fun ξ => (List.range (n ξ)).flatMap fun i => (σ ξ i).flatten :=
    PolyTime.flatMap (PolyTime.flatten hσ) (by fun_prop)
  have h1' := h1.comp (g := fun p : β × Derivation U => p.1) (by fun_prop)
  exact PolyTime.map (by fun_prop) hQ

/-- The step of the invariant of `prodMagHighLaw.gen`, from the bits of the bit sequences that
it reads and the derivations of the step law. -/
private theorem highStep_polyTime {β : Type} [HasCode β] {P0 P1 P2 Um Hd : β → BitSeq U}
    {St : β → List (Derivation U)} {a c d e M R : β → ℕ}
    (h0 : PolyTime fun p : β × ℕ => P0 p.1 p.2) (h1 : PolyTime fun p : β × ℕ => P1 p.1 p.2)
    (h2 : PolyTime fun p : β × ℕ => P2 p.1 p.2) (hU : PolyTime fun p : β × ℕ => Um p.1 p.2)
    (hH : PolyTime fun p : β × ℕ => Hd p.1 p.2) (hSt : PolyTime St) (ha : PolyTime a)
    (hc : PolyTime c) (hd : PolyTime d) (he : PolyTime e) (hM : PolyTime M) (hR : PolyTime R) :
    PolyTime fun p => of_eq_each.gen U ((P2 p).zeroSeqs (a p) (R p)) ((P1 p).zeroSeqs (c p) (R p))
      (List.drop ((P2 p).eqSeqs (Um p) (R p)).length (List.map (fun x =>
        ((List.range' (d p) (R p - d p)).map (fun j => hypLe.gen ([P0 p j] ⟹ [])) ++
          (List.range' (e p) (M p - e p)).map (fun j => hypLe.gen ([Hd p j] ⟹ []))).flatten ++ x)
        (St p))) := by
  have hA : PolyTime fun p => (List.range' (d p) (R p - d p)).map
      fun j => hypLe.gen ([P0 p j] ⟹ []) := PolyTime.map (by fun_prop) (by fun_prop)
  have hB : PolyTime fun p => (List.range' (e p) (M p - e p)).map
      fun j => hypLe.gen ([Hd p j] ⟹ []) := PolyTime.map (by fun_prop) (by fun_prop)
  have hA' := hA.comp (g := fun t : β × Derivation U => t.1) (by fun_prop)
  have hB' := hB.comp (g := fun t : β × Derivation U => t.1) (by fun_prop)
  refine of_eq_each.gen_polyTime (zeroSeqs_polyTime h2 ha hR) (zeroSeqs_polyTime h1 hc hR) ?_
  refine PolyTime.drop (PolyTime.map ?_ hSt) (PolyTime.length (eqSeqs_polyTime h2 hU hR))
  exact PolyTime.append (PolyTime.flatten (PolyTime.append hA' hB')) (by fun_prop)

omit [DecidableEq U] in
/-- The rows of the suffixes of a list of bit sequences (`reconSuffix`), at an index given by the
input. -/
private theorem rows_reconSuffix_polyTime {β : Type} [HasCode β] {L : β → List (BitSeq U)}
    {t : β → ℕ} (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2) (ht : PolyTime t) :
    PolyTime fun p : β × ℕ => (reconSuffix (L p.1) (t p.1)).map fun X => X p.2 := by
  have hlen : PolyTime fun p : β × ℕ => (L p.1).length :=
    (OpsProdCert.rows_length_polyTime hL).comp (g := fun p : β × ℕ => p.1) (by fun_prop)
  refine (PolyTime.drop hL (i := fun p => (L p.1).length - t p.1) (by fun_prop)).congr
    fun p => ?_
  simp [reconSuffix, List.map_drop]

omit [DecidableEq U] in
/-- The bits of the first member of a list of bit sequences (the zero sequence if it is empty). -/
private theorem bits_headD_polyTime {β : Type} [HasCode β] {L : β → List (BitSeq U)}
    (hL : PolyTime fun p : β × ℕ => (L p.1).map fun X => X p.2) :
    PolyTime fun p : β × ℕ => (L p.1).headD BitSeq.zero p.2 := by
  refine (PolyTime.headD' hL (PolyTime.const Formula.bot)).congr fun p => ?_
  cases L p.1 <;> rfl

omit [DecidableEq U] in
/-- The derivations of a reconstruction law followed by the cuts of its converse half: the
list `T` and, at every position `i`, a cut of the first derivation of the pair `i` of `T`. -/
private theorem cutTail_polyTime {β : Type} [HasCode β] {T : β → List (Derivation U)}
    {F G : β → ℕ → Formula U} {H : β → ℕ → Derivation U} {a c : β → ℕ} (hT : PolyTime T)
    (hF : PolyTime fun p : β × ℕ => F p.1 p.2) (hG : PolyTime fun p : β × ℕ => G p.1 p.2)
    (hH : PolyTime fun p : β × ℕ => H p.1 p.2) (ha : PolyTime a) (hc : PolyTime c) :
    PolyTime fun ξ => T ξ ++ (List.range' (a ξ) (c ξ)).map fun i =>
      cutAppendLe.gen (F ξ i) [G ξ i] [] [] [] ((List.take 2 (List.drop (2 * i) (T ξ))).headD [])
        (H ξ i) := by
  have hT' := hT.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
  refine PolyTime.append hT (PolyTime.map ?_ (by fun_prop))
  exact cutAppendLe.gen_polyTime hF (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) hH

omit [DecidableEq U] in
/-- A level of the chains of equivalences of the residue laws: `iffSeqsTrans.gen` at every
residue `i < n`, with the pairs of derivations read from two lists. -/
private theorem transLevel_polyTime {β : Type} [HasCode β] {n : β → ℕ}
    {A B C : β → ℕ → Formula U} {X Y : β → List (Derivation U)} (hn : PolyTime n)
    (hA : PolyTime fun p : β × ℕ => A p.1 p.2) (hB : PolyTime fun p : β × ℕ => B p.1 p.2)
    (hC : PolyTime fun p : β × ℕ => C p.1 p.2) (hX : PolyTime X) (hY : PolyTime Y) :
    PolyTime fun ξ => (List.range (n ξ)).flatMap fun i =>
      iffSeqsTrans.gen (A ξ i) (B ξ i) (C ξ i) (List.take 2 (List.drop (2 * i) (X ξ)))
        (List.take 2 (List.drop (2 * i) (Y ξ))) := by
  have hX' := hX.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
  have hY' := hY.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
  exact PolyTime.flatMap (iffSeqsTrans.gen_polyTime hA hB hC (by fun_prop) (by fun_prop))
    (by fun_prop)

omit [DecidableEq U] in
/-- The pairs of derivations of a list, swapped: the derivations of the converse sequents. -/
private theorem pairLevel_polyTime {β : Type} [HasCode β] {n : β → ℕ}
    {L : β → List (Derivation U)} (hn : PolyTime n) (hL : PolyTime L) :
    PolyTime fun ξ => (List.range (n ξ)).flatMap fun i =>
      [(List.take 2 (List.drop (2 * i) (L ξ))).tail.headD [],
        (List.take 2 (List.drop (2 * i) (L ξ))).headD []] := by
  have hL' := hL.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
  exact PolyTime.flatMap (by fun_prop) (by fun_prop)

/-- The congruence step of the residue laws: `iffSeqsSubstCongrFlat.gen` over the variables
`ℕ ⊕ ℕ` (two indicator families) at every residue `r < n`, the derivations read from two
lists. -/
private theorem substLevel_polyTime {β : Type} [HasCode β] {n : β → ℕ}
    {f g f' g' : β → ℕ → Formula U} {C : β → ℕ → Formula (ℕ ⊕ ℕ)}
    {P Q : β → List (Derivation U)} (hn : PolyTime n)
    (hf : PolyTime fun p : β × ℕ => f p.1 p.2) (hg : PolyTime fun p : β × ℕ => g p.1 p.2)
    (hf' : PolyTime fun p : β × ℕ => f' p.1 p.2) (hg' : PolyTime fun p : β × ℕ => g' p.1 p.2)
    (hC : PolyTime fun p : β × ℕ => C p.1 p.2) (hP : PolyTime P) (hQ : PolyTime Q) :
    PolyTime fun ξ => (List.range (n ξ)).flatMap fun r =>
      iffSeqsSubstCongrFlat.gen (Sum.elim (f ξ) (g ξ)) (Sum.elim (f' ξ) (g' ξ)) (C ξ r)
        (Sum.elim (fun a => List.take 2 (List.drop (2 * a) (P ξ)))
          (fun s => List.take 2 (List.drop (2 * s) (Q ξ)))) := by
  have hs2 : PolyTime fun t : (β × ℕ) × (ℕ ⊕ ℕ) => t.2 := by fun_prop
  have hk : PolyTime fun t : ((β × ℕ) × (ℕ ⊕ ℕ)) × ℕ => (t.1.1.1, t.2) := by fun_prop
  have hP' := hP.comp (g := fun t : ((β × ℕ) × (ℕ ⊕ ℕ)) × ℕ => t.1.1.1) (by fun_prop)
  have hQ' := hQ.comp (g := fun t : ((β × ℕ) × (ℕ ⊕ ℕ)) × ℕ => t.1.1.1) (by fun_prop)
  refine PolyTime.flatMap (iffSeqsSubstCongrFlat.gen_polyTime ?_ ?_ hC ?_) (by fun_prop)
  · exact PolyTime.sumElim hs2 (hf.comp hk) (hg.comp hk)
  · exact PolyTime.sumElim hs2 (hf'.comp hk) (hg'.comp hk)
  · exact PolyTime.sumElim hs2 (by fun_prop) (by fun_prop)

omit [DecidableEq U] in
/-- The hypotheses "no bit of `Y` in `[e, M)`" for every member `Y` of a list of bit sequences
given by its rows. -/
private theorem zeroHyps_polyTime {β : Type} [HasCode β] {Ys : β → List (BitSeq U)}
    {e M : β → ℕ} (hYs : PolyTime fun p : β × ℕ => (Ys p.1).map fun X => X p.2)
    (he : PolyTime e) (hM : PolyTime M) :
    PolyTime fun p => (Ys p).flatMap fun Y =>
      (List.range' (e p) (M p - e p)).map fun i => hypLe.gen ([Y i] ⟹ []) := by
  have hY : PolyTime fun t : (β × ℕ) × ℕ => ((Ys t.1.1).map fun X => X t.2).getD t.1.2 bot :=
    PolyTime.getD (hYs.comp (g := fun t : (β × ℕ) × ℕ => (t.1.1, t.2)) (by fun_prop))
      (by fun_prop) (by fun_prop)
  have hlen : PolyTime fun p => (Ys p).length := OpsProdCert.rows_length_polyTime hYs
  have hM' : PolyTime fun p : β × ℕ => (List.range' (e p.1) (M p.1 - e p.1)).map
      fun i => hypLe.gen ([((Ys p.1).map fun X => X i).getD p.2 bot] ⟹ []) :=
    PolyTime.map (by fun_prop) (by fun_prop)
  refine (PolyTime.flatMap (l := fun p => List.range (Ys p).length) (f := fun p k =>
    (List.range' (e p) (M p - e p)).map
      fun i => hypLe.gen ([((Ys p).map fun X => X i).getD k bot] ⟹ [])) hM'
    (by fun_prop)).congr fun p => ?_
  rw [flatMap_eq_range' (Ys p) BitSeq.zero]
  refine List.flatMap_congr fun k _ => List.map_congr_left fun i _ => ?_
  have e := List.getD_map (f := fun X : BitSeq U => X i) (l := Ys p) (n := k) (d := BitSeq.zero)
  exact congrArg (fun F => hypLe.gen ([F] ⟹ [])) e

/-- The step of the invariant of `prodMagBasisLaw.gen`, from the bits of the bit sequences that
it reads, the rows of the list of factors and the derivations of the laws that it calls. -/
private theorem basisStep_polyTime {β : Type} [HasCode β]
    {Pc Pc' Pb Pb' Um Um' Pa Pa' Hd : β → BitSeq U} {Ys : β → List (BitSeq U)}
    {S S' C : β → List (Derivation U)} {m k e M : β → ℕ}
    (hPc : PolyTime fun p : β × ℕ => Pc p.1 p.2) (hPc' : PolyTime fun p : β × ℕ => Pc' p.1 p.2)
    (hPb : PolyTime fun p : β × ℕ => Pb p.1 p.2) (hPb' : PolyTime fun p : β × ℕ => Pb' p.1 p.2)
    (hUm : PolyTime fun p : β × ℕ => Um p.1 p.2) (hUm' : PolyTime fun p : β × ℕ => Um' p.1 p.2)
    (hPa : PolyTime fun p : β × ℕ => Pa p.1 p.2) (hPa' : PolyTime fun p : β × ℕ => Pa' p.1 p.2)
    (hHd : PolyTime fun p : β × ℕ => Hd p.1 p.2)
    (hYs : PolyTime fun p : β × ℕ => (Ys p.1).map fun X => X p.2) (hS : PolyTime S)
    (hS' : PolyTime S') (hC : PolyTime C) (hm : PolyTime m) (hk : PolyTime k) (he : PolyTime e)
    (hM : PolyTime M) :
    PolyTime fun p => of_eq_each.gen U ((Pc p).eqSeqs (Pc' p) (m p)) ((Pb p).eqSeqs (Pb' p) (m p))
      ((List.range (m p)).flatMap fun i₁ => iffSeqsTrans.gen (Pc p i₁) (Um p i₁) (Pc' p i₁)
        (List.take 2 (List.drop (2 * i₁) ((List.range (m p)).flatMap fun i₂ =>
          List.take 2 (List.drop (2 * i₂) (List.map (fun x => ((Ys p).flatMap fun Y =>
            (List.range' (e p) (M p - e p)).map fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++ x)
              (S p))))))
        (List.take 2 (List.drop (2 * i₁) ((List.range (m p)).flatMap fun i₂ =>
          iffSeqsTrans.gen (Um p i₂) (Um' p i₂) (Pc' p i₂)
            (List.take 2 (List.drop (2 * i₂) (List.map (fun x =>
              (((List.range (k p)).flatMap fun i₃ => List.take 2 (List.drop (2 * i₃)
                ((List.range (m p)).flatMap fun i₄ =>
                  List.map hypLe.gen ((Pa p i₄).iffSeqs (Pa' p i₄))))) ++
                (List.range (m p)).flatMap fun i₃ =>
                  [ax.gen (Hd p i₃), ax.gen (Hd p i₃)]).flatten ++
                  x) (C p))))
            (List.take 2 (List.drop (2 * i₂) ((List.range (m p)).flatMap fun i₃ =>
              [(List.take 2 (List.drop (2 * i₃) ((List.range (m p)).flatMap fun i₄ =>
                List.take 2 (List.drop (2 * i₄) (List.map (fun x => ((Ys p).flatMap fun Y =>
                  (List.range' (e p) (M p - e p)).map fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++ x)
                    (S' p)))))).tail.headD [],
                (List.take 2 (List.drop (2 * i₃) ((List.range (m p)).flatMap fun i₄ =>
                  List.take 2 (List.drop (2 * i₄) (List.map (fun x => ((Ys p).flatMap fun Y =>
                    (List.range' (e p) (M p - e p)).map fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++
                      x)
                      (S' p)))))).headD []]))))))) := by
  have hZ := zeroHyps_polyTime hYs he hM
  have hZ' := hZ.comp (g := fun t : β × Derivation U => t.1) (by fun_prop)
  have hL1 : PolyTime fun p => List.map (fun x => ((Ys p).flatMap fun Y =>
      (List.range' (e p) (M p - e p)).map fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++ x) (S p) :=
    PolyTime.map (PolyTime.append (PolyTime.flatten hZ') (by fun_prop)) hS
  have hL1' : PolyTime fun p => List.map (fun x => ((Ys p).flatMap fun Y =>
      (List.range' (e p) (M p - e p)).map fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++ x) (S' p) :=
    PolyTime.map (PolyTime.append (PolyTime.flatten hZ') (by fun_prop)) hS'
  have hT1 := hL1.comp (g := fun t : β × ℕ => t.1) (by fun_prop)
  have hT1' := hL1'.comp (g := fun t : β × ℕ => t.1) (by fun_prop)
  have hF1 : PolyTime fun p => (List.range (m p)).flatMap fun i₂ =>
      List.take 2 (List.drop (2 * i₂) (List.map (fun x => ((Ys p).flatMap fun Y =>
        (List.range' (e p) (M p - e p)).map fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++ x)
          (S p))) := PolyTime.flatMap (by fun_prop) (by fun_prop)
  have hF1' : PolyTime fun p => (List.range (m p)).flatMap fun i₂ =>
      List.take 2 (List.drop (2 * i₂) (List.map (fun x => ((Ys p).flatMap fun Y =>
        (List.range' (e p) (M p - e p)).map fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++ x)
          (S' p))) := PolyTime.flatMap (by fun_prop) (by fun_prop)
  have hI : PolyTime fun p => (List.range (m p)).flatMap fun i₄ =>
      List.map hypLe.gen ((Pa p i₄).iffSeqs (Pa' p i₄)) :=
    PolyTime.flatMap (by fun_prop) (by fun_prop)
  have hI' := hI.comp (g := fun t : β × ℕ => t.1) (by fun_prop)
  have hK : PolyTime fun p => (List.range (k p)).flatMap fun i₃ => List.take 2 (List.drop (2 * i₃)
      ((List.range (m p)).flatMap fun i₄ => List.map hypLe.gen ((Pa p i₄).iffSeqs (Pa' p i₄)))) :=
    PolyTime.flatMap (by fun_prop) (by fun_prop)
  have hAx : PolyTime fun p => (List.range (m p)).flatMap fun i₃ =>
      [ax.gen (Hd p i₃), ax.gen (Hd p i₃)] := PolyTime.flatMap (by fun_prop) (by fun_prop)
  have hKA := (PolyTime.append hK hAx).comp (g := fun t : β × Derivation U => t.1) (by fun_prop)
  have hL3 : PolyTime fun p => List.map (fun x =>
      (((List.range (k p)).flatMap fun i₃ => List.take 2 (List.drop (2 * i₃)
        ((List.range (m p)).flatMap fun i₄ =>
          List.map hypLe.gen ((Pa p i₄).iffSeqs (Pa' p i₄))))) ++
        (List.range (m p)).flatMap fun i₃ => [ax.gen (Hd p i₃), ax.gen (Hd p i₃)]).flatten ++
          x) (C p) :=
    PolyTime.map (PolyTime.append (PolyTime.flatten hKA) (by fun_prop)) hC
  refine of_eq_each.gen_polyTime (eqSeqs_polyTime hPc hPc' hm) (eqSeqs_polyTime hPb hPb' hm) ?_
  exact transLevel_polyTime hm hPc hUm hPc' hF1
    (transLevel_polyTime hm hUm hUm' hPc' hL3 (pairLevel_polyTime hm hF1'))

omit [DecidableEq U] in
/-- The last part of `prodMagBasisLaw.gen`: below the common horizon the pairs of a list `E`,
above it two weakenings of the zero bits of the two products. -/
private theorem basisFinal_polyTime {β : Type} [HasCode β] {E Z1 Z2 : β → List (Derivation U)}
    {P P' : β → BitSeq U} {n m a : β → ℕ} (hE : PolyTime E) (hZ1 : PolyTime Z1)
    (hZ2 : PolyTime Z2) (hP : PolyTime fun p : β × ℕ => P p.1 p.2)
    (hP' : PolyTime fun p : β × ℕ => P' p.1 p.2) (hn : PolyTime n) (hm : PolyTime m)
    (ha : PolyTime a) :
    PolyTime fun ξ => (List.range (n ξ)).flatMap fun i =>
      if i < m ξ then List.take 2 (List.drop (2 * i) (E ξ))
      else [weakenLe.gen [P ξ i] [] [P ξ i] [P' ξ i] ((List.drop (i - a ξ) (Z1 ξ)).headD []),
        weakenLe.gen [P' ξ i] [] [P' ξ i] [P ξ i] ((List.drop (i - a ξ) (Z2 ξ)).headD [])] := by
  have hE1 := hE.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
  have hZ1' := hZ1.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
  have hZ2' := hZ2.comp (g := fun p : β × ℕ => p.1) (by fun_prop)
  refine PolyTime.flatMap (PolyTime.ite (by fun_prop) (by fun_prop) ?_) (by fun_prop)
  refine PolyTime.cons ?_ (PolyTime.cons ?_ (PolyTime.const _))
  · exact weakenLe.gen_polyTime (by fun_prop) (by fun_prop)
      (PolyTime.headD' (PolyTime.drop hZ1' (by fun_prop)) (PolyTime.const _))
  · exact weakenLe.gen_polyTime (by fun_prop) (by fun_prop)
      (PolyTime.headD' (PolyTime.drop hZ2' (by fun_prop)) (PolyTime.const _))

/-- Certificate of `prodMagResLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` of the product `Q` of the
basis less one come from `PolyTimeCRTData`, as for `reconResLaw.gen_polyTime`. -/
@[fun_prop, blueprint "uni:prodmagreslaw-gen-poly-time"
  (statement := /-- The generator of `prodMagResLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagResLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {W b K B : α → ℕ} {Z : α → BitSeq U} {Zs : α → List (BitSeq U)} {N q : α → ℕ}
    (hqs : PolyTime qs) (hW : PolyTime W) (hb : PolyTime b) (hK : PolyTime K) (hB : PolyTime B)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hN : PolyTime N)
    (hq : PolyTime q) (hpow_b : PolyTime fun ξ => 2 ^ b ξ) (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q)
    (hq1 : ∀ ξ, 1 ≤ q ξ) :
    PolyTime
      (fun ξ => prodMagResLaw.gen τ (carryRecGen τ) U (qs ξ) (W ξ) (b ξ) (K ξ) (B ξ) (Z ξ) (Zs ξ)
        (N ξ) (q ξ)) := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  have hg : PolyTime fun p : α × ℕ => p.1 := by fun_prop
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs hg) (by fun_prop)
  have hπA : PolyTime fun ξ => (List.range' ((Zs ξ).length * B ξ + 1)
      (reconBits (qs ξ) - ((Zs ξ).length * B ξ + 1))).map
        fun i => hypLe.gen ([prodMagW (qs ξ) (W ξ) (Zs ξ) i] ⟹ []) := by
    fun_prop
  have hA : PolyTime fun ξ => prodMagRes_resProd.gen τ (carryRecGen τ) U (qs ξ) (W ξ) (K ξ)
      ((Zs ξ).length * B ξ + 1) (q ξ) (Zs ξ) ((List.range' ((Zs ξ).length * B ξ + 1)
      (reconBits (qs ξ) - ((Zs ξ).length * B ξ + 1))).map
        fun i => hypLe.gen ([prodMagW (qs ξ) (W ξ) (Zs ξ) i] ⟹ [])) :=
    prodMagRes_resProd.gen_polyTime τ hqs hW hK (by fun_prop) hq hZs hπA hq1_qs hq1
  have hg2 : PolyTime fun p : (α × ℕ) × ℕ => p.1.1 := by fun_prop
  have hP2 := OpsProdCert.bits_comp (X := fun ξ => prodMagW (qs ξ) (W ξ) (Zs ξ)) hP hg
  have hU : PolyTime fun p : α × ℕ =>
      umulB (b p.1) (K p.1) (prodMagW (qs p.1) (W p.1) (Zs p.1)) (Z p.1) p.2 :=
    umulB_polyTime (by fun_prop) (hpow_b.comp hg) (by fun_prop) hP2
      (OpsProdCert.bits_comp hZ hg) (by fun_prop)
  have hU2 := OpsProdCert.bits_comp
    (X := fun ξ => umulB (b ξ) (K ξ) (prodMagW (qs ξ) (W ξ) (Zs ξ)) (Z ξ)) hU hg
  have hZ2 := OpsProdCert.bits_comp hZ hg
  have hZ3 := OpsProdCert.bits_comp hZ hg2
  have hP3 := OpsProdCert.bits_comp (X := fun ξ => prodMagW (qs ξ) (W ξ) (Zs ξ)) hP hg2
  have hRow : ∀ {β : Type} [HasCode β] (g : β → α), PolyTime g →
      PolyTime fun p : β × ℕ => ((Zs (g p.1)).map fun Y => resIs (q (g p.1)) Y (W (g p.1))).map
        fun ρ => ρ p.2 := fun g hg' =>
    resIs_rows_polyTime (q := fun x => q (g x)) (W := fun x => W (g x)) (Zs := fun x => Zs (g x))
      (hq.comp hg') (hW.comp hg') (OpsProdCert.rows_comp hZs hg') fun x => hq1 (g x)
  have hPR : ∀ {β : Type} [HasCode β] (g : β → α), PolyTime g →
      PolyTime fun p : β × ℕ =>
        prodRes (q (g p.1)) ((Zs (g p.1)).map fun Y => resIs (q (g p.1)) Y (W (g p.1))) p.2 :=
    fun g hg' => prodRes_polyTime (by fun_prop)
      (hRow (g := fun p : _ × ℕ => g p.1) (by fun_prop)) (by fun_prop)
  have hPRc : ∀ {β : Type} [HasCode β] (g : β → α), PolyTime g →
      PolyTime fun p : β × ℕ => prodRes (q (g p.1)) (resIs (q (g p.1)) (Z (g p.1)) (W (g p.1)) ::
        (Zs (g p.1)).map fun Y => resIs (q (g p.1)) Y (W (g p.1))) p.2 := by
    intro β _ g hg'
    have hZg := OpsProdCert.bits_comp hZ (hg'.comp (g := fun s : (β × ℕ) × ℕ => s.1.1)
      (by fun_prop))
    refine prodRes_polyTime (by fun_prop) ?_ (by fun_prop)
    refine (PolyTime.cons (OpsModCert.resIs_polyTime (X := fun s : (β × ℕ) × ℕ => Z (g s.1.1))
      (q := fun s => q (g s.1.1)) (W := fun s => W (g s.1.1)) (r := fun s => s.2)
      (fun s => hq1 (g s.1.1)) (by fun_prop) hZg
      (by fun_prop) (by fun_prop))
      (hRow (g := fun p : (β × ℕ) => g p.1) (by fun_prop))).congr fun s => ?_
    simp
  simp only [prodMagResLaw.gen, prodMagResLaw.pack]
  refine pairLevel_polyTime hq ?_
  refine transLevel_polyTime hq (hPRc (fun ξ : α => ξ) (by fun_prop)) ?_ ?_ ?_ ?_
  · fun_prop (disch := cert_disch)
  · fun_prop (disch := cert_disch)
  · refine transLevel_polyTime hq (hPRc (fun ξ : α => ξ) (by fun_prop)) ?_ ?_ ?_ ?_
    · fun_prop (disch := cert_disch)
    · fun_prop (disch := cert_disch)
    · refine transLevel_polyTime hq (hPRc (fun ξ : α => ξ) (by fun_prop)) ?_ ?_ ?_ ?_
      · exact mulInd_polyTime (by fun_prop) (hPR (fun p : α × ℕ => p.1) hg)
          (by fun_prop (disch := cert_disch)) (by fun_prop)
      · fun_prop (disch := cert_disch)
      · have := prodResConsLaw.gen_polyTime τ (ρ := fun ξ => resIs (q ξ) (Z ξ) (W ξ))
          (ρs := fun ξ => (Zs ξ).map fun Y => resIs (q ξ) Y (W ξ)) hq
          (OpsModCert.resIs_polyTime (q := fun s : α × ℕ => q s.1) (W := fun s => W s.1)
            (r := fun s => s.2) (fun s : α × ℕ => hq1 s.1) (by fun_prop) hZ2 (by fun_prop)
            (by fun_prop)) (hRow (fun ξ : α => ξ) (by fun_prop)) hq1
        have := modOneHotLaw.gen_polyTime τ (U := U) hq (by fun_prop) hq1
          (As := fun ξ => modList (q ξ) (Z ξ) (W ξ))
        fun_prop
      · refine substLevel_polyTime hq (hPR (fun ξ : α => ξ) (by fun_prop)) ?_ ?_ ?_ ?_ ?_ ?_
        · fun_prop (disch := cert_disch)
        · fun_prop (disch := cert_disch)
        · fun_prop (disch := cert_disch)
        · fun_prop (disch := cert_disch)
        · exact pairLevel_polyTime hq hA
        · refine pairLevel_polyTime hq ?_
          fun_prop (disch := cert_disch)
    · have hhs : PolyTime fun ξ => (prodMagResLaw (qs ξ) (W ξ) (b ξ) (K ξ) (B ξ) (Z ξ) (Zs ξ) (N ξ)
          (q ξ)).hyps := by
        simp only [prodMagResLaw]
        fun_prop
      have hZE : PolyTime fun ξ => prodMagRes_zeroSeqs_extend.gen U (qs ξ) (W ξ) (Zs ξ)
          ((Zs ξ).length * B ξ + 1) (K ξ) ((List.range' ((Zs ξ).length * B ξ + 1)
            (reconBits (qs ξ) - ((Zs ξ).length * B ξ + 1))).map
              fun i => hypLe.gen ([prodMagW (qs ξ) (W ξ) (Zs ξ) i] ⟹ [])) :=
        prodMagRes_zeroSeqs_extend.gen_polyTime hqs hW hZs (by fun_prop) hK hπA
      refine prodMagRes_mulInd.gen_polyTime τ hhs hq hb hK hP hZ (by fun_prop) hB (by fun_prop)
        hZE ?_ hpow_b hq1
      fun_prop
  · have hZE : PolyTime fun ξ => prodMagRes_zeroSeqs_extend.gen U (qs ξ) (W ξ) (Zs ξ)
        ((Zs ξ).length * B ξ + 1) (K ξ) ((List.range' ((Zs ξ).length * B ξ + 1)
          (reconBits (qs ξ) - ((Zs ξ).length * B ξ + 1))).map
            fun i => hypLe.gen ([prodMagW (qs ξ) (W ξ) (Zs ξ) i] ⟹ [])) :=
      prodMagRes_zeroSeqs_extend.gen_polyTime hqs hW hZs (by fun_prop) hK hπA
    have hπZ : PolyTime fun ξ => (List.range' (B ξ) (reconBits (qs ξ) - B ξ)).map fun i =>
        (List.drop (i - B ξ) ((List.range' (B ξ) (N ξ - B ξ)).map
          fun i => hypLe.gen ([Z ξ i] ⟹ []))).headD [] := by
      fun_prop
    have hUH := prodMagRes_umulHigh.gen_polyTime τ hb hK
      (F := fun ξ => prodMagW (qs ξ) (W ξ) (Zs ξ)) hP hZ
      (a := fun ξ => (Zs ξ).length * B ξ + 1) (n := fun ξ => reconBits (qs ξ)) (by fun_prop) hB
      (by fun_prop) hZE hπZ hpow_b
    refine prodMagRes_resHighTwo.gen_polyTime τ hq hU (by fun_prop) (by fun_prop) (by fun_prop)
      ?_ (by fun_prop) hq1
    have hUH' := hUH.comp hg
    have hlen : PolyTime fun p : α × ℕ => (Zs p.1).length :=
      (OpsProdCert.rows_length_polyTime hZs).comp hg
    refine PolyTime.map ?_ (by fun_prop)
    exact PolyTime.headD' (PolyTime.drop hUH' (by fun_prop)) (PolyTime.const _)

/-- Certificate of `prodMagStepLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` of the product `Q` of the
basis less one and of the partial sums modulo `Q` of the CRT summands of the shifts
`x ↦ 2 ^ k % (x - 1 + 1)` come from `PolyTimeCRTData` (`crtData_mulPredProd_bits`,
`crtData_reconSum_bits`). The flat congruence over the variables `(q, r)` of the
reconstruction is read at the positive moduli `q - 1 + 1`. -/
@[fun_prop, blueprint "uni:prodmagsteplaw-gen-poly-time"
  (statement := /-- The generator of `prodMagStepLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagStepLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {W b K B : α → ℕ} {Z : α → BitSeq U} {Zs : α → List (BitSeq U)} {N : α → ℕ}
    (hqs : PolyTime qs) (hW : PolyTime W) (hb : PolyTime b) (hK : PolyTime K) (hB : PolyTime B)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (hN : PolyTime N)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) :
    PolyTime
      (fun ξ => prodMagStepLaw.gen τ (carryRecGen τ) U (qs ξ) (W ξ) (b ξ) (K ξ) (B ξ) (Z ξ) (Zs ξ)
        (N ξ)) := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  have hS : PolyTime fun p : α × ℕ × ℕ × ℕ => (((reconSuffix (qs p.1) p.2.2.1).map fun x =>
      CRT.crtMul (qs p.1) x (2 ^ p.2.1 % (x - 1 + 1))).sum % (qs p.1).prod).testBit p.2.2.2 :=
    crtData_reconSum_bits hqs
  have hg : PolyTime fun p : α × ℕ => p.1 := by fun_prop
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs hg) (by fun_prop)
  have hP2 := OpsProdCert.bits_comp (X := fun ξ => prodMagW (qs ξ) (W ξ) (Zs ξ)) hP hg
  have hU : PolyTime fun p : α × ℕ =>
      umulB (b p.1) (K p.1) (prodMagW (qs p.1) (W p.1) (Zs p.1)) (Z p.1) p.2 :=
    umulB_polyTime (by fun_prop) (hpow_b.comp hg) (by fun_prop) hP2
      (OpsProdCert.bits_comp hZ hg) (by fun_prop)
  have hlen : PolyTime fun p : α × ℕ => (Zs p.1).length :=
    (OpsProdCert.rows_length_polyTime hZs).comp hg
  have hπA : PolyTime fun ξ => (List.range' ((Zs ξ).length * B ξ + 1)
      (reconBits (qs ξ) - ((Zs ξ).length * B ξ + 1))).map
        fun i => hypLe.gen ([prodMagW (qs ξ) (W ξ) (Zs ξ) i] ⟹ []) := by
    fun_prop
  have hZE : PolyTime fun ξ => prodMagRes_zeroSeqs_extend.gen U (qs ξ) (W ξ) (Zs ξ)
      ((Zs ξ).length * B ξ + 1) (K ξ) ((List.range' ((Zs ξ).length * B ξ + 1)
        (reconBits (qs ξ) - ((Zs ξ).length * B ξ + 1))).map
          fun i => hypLe.gen ([prodMagW (qs ξ) (W ξ) (Zs ξ) i] ⟹ [])) :=
    prodMagRes_zeroSeqs_extend.gen_polyTime hqs hW hZs (by fun_prop) hK hπA
  have hπZ : PolyTime fun ξ => (List.range' (B ξ) (reconBits (qs ξ) - B ξ)).map fun i =>
      (List.drop (i - B ξ) ((List.range' (B ξ) (N ξ - B ξ)).map
        fun i => hypLe.gen ([Z ξ i] ⟹ []))).headD [] := by
    fun_prop
  have hUH := prodMagRes_umulHigh.gen_polyTime τ hb hK
    (F := fun ξ => prodMagW (qs ξ) (W ξ) (Zs ξ)) hP hZ
    (a := fun ξ => (Zs ξ).length * B ξ + 1) (n := fun ξ => reconBits (qs ξ)) (by fun_prop) hB
    (by fun_prop) hZE hπZ hpow_b
  have hUH' := hUH.comp hg
  have hRU := reconUniqueLaw.gen_polyTime τ (U₀ := fun ξ =>
    umulB (b ξ) (K ξ) (prodMagW (qs ξ) (W ξ) (Zs ξ)) (Z ξ)) hqs hU hq1_qs
  have hUL := ultConstLowLaw.gen_polyTime_ofBits τ (X := fun ξ =>
    umulB (b ξ) (K ξ) (prodMagW (qs ξ) (W ξ) (Zs ξ)) (Z ξ)) (k := fun ξ => (qs ξ).prod)
    (W := fun ξ => ((Zs ξ).length + 1) * B ξ + 1) (n := fun ξ => reconBits (qs ξ)) hU
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hRes : PolyTime fun p : α × ℕ => prodMagResLaw.gen τ (carryRecGen τ) U (qs p.1) (W p.1)
      (b p.1) (K p.1) (B p.1) (Z p.1) (Zs p.1) (N p.1) (p.2 - 1 + 1) :=
    prodMagResLaw.gen_polyTime τ (qs := fun p : α × ℕ => qs p.1) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (OpsProdCert.bits_comp hZ hg)
      (OpsProdCert.rows_comp hZs hg) (by fun_prop) (q := fun p => p.2 - 1 + 1) (by fun_prop)
      (hpow_b.comp hg) (fun p => hq1_qs p.1) (fun _ => by omega)
  have hLS : PolyTime fun ξ => (List.range (reconBits (qs ξ))).flatMap fun i =>
      iffSeqsSubstCongrFlat.gen
        (fun v => resIs v.1 (umulB (b ξ) (K ξ) (prodMagW (qs ξ) (W ξ) (Zs ξ)) (Z ξ))
          (Nat.clog 2 (qs ξ).prod) v.2)
        (fun v => prodRes v.1 ((Z ξ :: Zs ξ).map fun Y => resIs v.1 Y (W ξ)) v.2)
        (reconSeq (qs ξ) (fun q r => var (q, r)) i) fun v => List.take 2 (List.drop (2 * v.2)
          (prodMagResLaw.gen τ (carryRecGen τ) U (qs ξ) (W ξ) (b ξ) (K ξ) (B ξ) (Z ξ) (Zs ξ) (N ξ)
            v.1)) := by
    have hU3 := OpsProdCert.bits_comp
      (X := fun ξ => umulB (b ξ) (K ξ) (prodMagW (qs ξ) (W ξ) (Zs ξ)) (Z ξ)) hU
      (g := fun t : (α × ℕ) × ℕ × ℕ => t.1.1) (by fun_prop)
    have hZ3 := OpsProdCert.bits_comp hZ (g := fun t : (α × ℕ) × ℕ × ℕ => t.1.1) (by fun_prop)
    have hR3 := resIs_rows_polyTime (q := fun t : (α × ℕ) × ℕ × ℕ => t.2.1 - 1 + 1)
      (W := fun t => W t.1.1) (Zs := fun t => Zs t.1.1) (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp hZs (g := fun t : (α × ℕ) × ℕ × ℕ => t.1.1) (by fun_prop))
      (fun _ => by omega)
    have hRes3 := hRes.comp (g := fun t : (α × ℕ) × ℕ × ℕ => (t.1.1, t.2.1)) (by fun_prop)
    simp only [iffSeqsSubstCongrFlat_gen_reconSeq']
    refine PolyTime.flatMap (iffSeqsSubstCongrFlat.gen_polyTime ?_ ?_ ?_ ?_) (by fun_prop)
    · exact OpsModCert.resIs_polyTime (fun _ => by omega) (by fun_prop) hU3 (by fun_prop)
        (by fun_prop)
    · refine prodRes_polyTime (by fun_prop) ?_ (by fun_prop)
      refine (PolyTime.cons (OpsModCert.resIs_polyTime
        (X := fun s : ((α × ℕ) × ℕ × ℕ) × ℕ => Z s.1.1.1) (q := fun s => s.1.2.1 - 1 + 1)
        (W := fun s => W s.1.1.1) (r := fun s => s.2) (fun _ => by omega) (by fun_prop)
        (OpsProdCert.bits_comp hZ (g := fun s : ((α × ℕ) × ℕ × ℕ) × ℕ => s.1.1.1) (by fun_prop))
        (by fun_prop) (by fun_prop)) hR3).congr fun s => ?_
      simp
    · exact reconSeq_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
    · fun_prop
  have hPc : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Z p.1 :: Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun ξ => Z ξ :: Zs ξ) (OpsProdCert.rows_cons hZ hZs) hg)
      (by fun_prop)
  simp only [prodMagStepLaw.gen, prodMagStepLaw.pack]
  refine cutTail_polyTime ?_ ?_ hPc ?_ (by fun_prop) (by fun_prop)
  · refine transLevel_polyTime (by fun_prop) hPc ?_ (by fun_prop) (pairLevel_polyTime (by fun_prop)
      hLS) ?_
    · refine reconSeq_polyTime_pos (qs := fun p : α × ℕ => qs p.1) (by fun_prop) ?_ (by fun_prop)
      exact OpsModCert.resIs_polyTime (fun _ => by omega) (by fun_prop)
        (OpsProdCert.bits_comp
          (X := fun ξ => umulB (b ξ) (K ξ) (prodMagW (qs ξ) (W ξ) (Zs ξ)) (Z ξ)) hU
          (g := fun t : (α × ℕ) × ℕ × ℕ => t.1.1) (by fun_prop)) (by fun_prop) (by fun_prop)
    · fun_prop
  · fun_prop
  · have hL2 : PolyTime fun ξ => (List.range' (((Zs ξ).length + 1) * B ξ + 1)
        (reconBits (qs ξ) - (((Zs ξ).length + 1) * B ξ + 1))).map fun i =>
          (List.drop (i - ((Zs ξ).length * B ξ + 1 + B ξ))
            (prodMagRes_umulHigh.gen τ (carryRecGen τ) U (b ξ) (K ξ) (prodMagW (qs ξ) (W ξ) (Zs ξ))
              (Z ξ) ((Zs ξ).length * B ξ + 1) (B ξ) (reconBits (qs ξ))
              (prodMagRes_zeroSeqs_extend.gen U (qs ξ) (W ξ) (Zs ξ) ((Zs ξ).length * B ξ + 1) (K ξ)
                ((List.range' ((Zs ξ).length * B ξ + 1)
                  (reconBits (qs ξ) - ((Zs ξ).length * B ξ + 1))).map
                    fun i => hypLe.gen ([prodMagW (qs ξ) (W ξ) (Zs ξ) i] ⟹ [])))
              ((List.range' (B ξ) (reconBits (qs ξ) - B ξ)).map fun i =>
                (List.drop (i - B ξ) ((List.range' (B ξ) (N ξ - B ξ)).map
                  fun i => hypLe.gen ([Z ξ i] ⟹ []))).headD []))).headD [] := by
      refine PolyTime.map ?_ (by fun_prop)
      exact PolyTime.headD' (PolyTime.drop hUH' (by fun_prop)) (PolyTime.const _)
    have hL2' := hL2.comp hg
    exact PolyTime.headD' (PolyTime.drop hL2' (by fun_prop)) (PolyTime.const _)

/-- Certificate of `prodMagHighLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` of the product `Q` of the
basis less one and of the partial sums modulo `Q` of the CRT summands of the shifts
`x ↦ 2 ^ k % (x - 1 + 1)` come from `PolyTimeCRTData` (`crtData_mulPredProd_bits`,
`crtData_reconSum_bits`). -/
@[fun_prop, blueprint "uni:prodmaghighlaw-gen-poly-time"
  (statement := /-- The generator of `prodMagHighLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagHighLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {W B : α → ℕ} {Zs : α → List (BitSeq U)} {N : α → ℕ} (hqs : PolyTime qs)
    (hW : PolyTime W) (hB : PolyTime B)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (_hN : PolyTime N)
    (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) :
    PolyTime (fun ξ => prodMagHighLaw.gen τ (carryRecGen τ) U (qs ξ) (W ξ) (B ξ) (Zs ξ) (N ξ)) := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  have hS : PolyTime fun p : α × ℕ × ℕ × ℕ => (((reconSuffix (qs p.1) p.2.2.1).map fun x =>
      CRT.crtMul (qs p.1) x (2 ^ p.2.1 % (x - 1 + 1))).sum % (qs p.1).prod).testBit p.2.2.2 :=
    crtData_reconSum_bits hqs
  have hg : PolyTime fun p : α × ℕ => p.1 := by fun_prop
  have hZs1 := OpsProdCert.rows_comp hZs hg
  have hS0 := rows_reconSuffix_polyTime (L := fun p : α × ℕ => Zs p.1) (t := fun p => p.2) hZs1
    (by fun_prop)
  have hS1 := rows_reconSuffix_polyTime (L := fun p : α × ℕ => Zs p.1) (t := fun p => p.2 + 1)
    hZs1 (by fun_prop)
  have hH := bits_headD_polyTime (L := fun p : α × ℕ => reconSuffix (Zs p.1) (p.2 + 1)) hS1
  have hSt := prodMagStepLaw.gen_polyTime τ (qs := fun p : α × ℕ => qs p.1)
    (W := fun p => W p.1) (B := fun p => B p.1) (Zs := fun p => reconSuffix (Zs p.1) p.2)
    (Z := fun p => (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero)
    (K := fun p => (reconSuffix (Zs p.1) p.2).length * B p.1 + 1)
    (b := fun p => sumBlock ((reconSuffix (Zs p.1) p.2).length * B p.1 + 1))
    (N := fun p => max (W p.1) (reconBits (qs p.1))) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) hH hS0 (by fun_prop) (by fun_prop)
    (fun p => hq1_qs p.1)
  have hg1 : PolyTime fun t : (α × ℕ) × ℕ => t.1 := by fun_prop
  have hPa : PolyTime fun t : (α × ℕ) × ℕ =>
      prodMagW (qs t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) t.1.2) t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ => reconSuffix (Zs p.1) p.2) hS0 hg1)
      (by fun_prop)
  have hPb : PolyTime fun t : (α × ℕ) × ℕ =>
      prodMagW (qs t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) (t.1.2 + 1)) t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ => reconSuffix (Zs p.1) (p.2 + 1)) hS1 hg1)
      (by fun_prop)
  have hPc : PolyTime fun t : (α × ℕ) × ℕ => prodMagW (qs t.1.1) (W t.1.1)
      ((reconSuffix (Zs t.1.1) (t.1.2 + 1)).headD BitSeq.zero :: reconSuffix (Zs t.1.1) t.1.2)
        t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ =>
        (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero :: reconSuffix (Zs p.1) p.2)
        (OpsProdCert.rows_cons (X := fun p : α × ℕ => (reconSuffix (Zs p.1) (p.2 + 1)).headD
          BitSeq.zero) (L := fun p : α × ℕ => reconSuffix (Zs p.1) p.2) hH hS0) hg1)
      (by fun_prop)
  have hlen0 : PolyTime fun p : α × ℕ => (reconSuffix (Zs p.1) p.2).length :=
    OpsProdCert.rows_length_polyTime hS0
  have hlen1 := hlen0.comp hg1
  have hlen2 : PolyTime fun p : α × ℕ => (reconSuffix (Zs p.1) (p.2 + 1)).length :=
    OpsProdCert.rows_length_polyTime hS1
  have hUm : PolyTime fun t : (α × ℕ) × ℕ =>
      umulB (sumBlock ((reconSuffix (Zs t.1.1) t.1.2).length * B t.1.1 + 1))
        ((reconSuffix (Zs t.1.1) t.1.2).length * B t.1.1 + 1)
        (prodMagW (qs t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) t.1.2))
        ((reconSuffix (Zs t.1.1) (t.1.2 + 1)).headD BitSeq.zero) t.2 :=
    umulB_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (OpsProdCert.bits_comp (X := fun p : α × ℕ =>
        prodMagW (qs p.1) (W p.1) (reconSuffix (Zs p.1) p.2)) hPa hg1)
      (OpsProdCert.bits_comp (X := fun p : α × ℕ =>
        (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero) hH hg1)
      (by fun_prop)
  simp only [prodMagHighLaw.gen, prodMagHighLaw.pack, reconSuffix_zero', reconSuffix_length']
  refine invariantGen_polyTime ?_ ?_ (by fun_prop) ?_
  · fun_prop
  · exact highStep_polyTime hPa hPb hPc hUm hH hSt (by fun_prop)
      (PolyTime.add (SumLawsCountCert.mul_polyTime hlen2 (hB.comp hg)) (PolyTime.const 1))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · fun_prop

/-- Certificate of `prodMagSuccLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` of the product `Q` of the
basis less one and of the partial sums modulo `Q` of the CRT summands of the shifts
`x ↦ 2 ^ k % (x - 1 + 1)` come from `PolyTimeCRTData` (`crtData_mulPredProd_bits`,
`crtData_reconSum_bits`). -/
@[fun_prop, blueprint "uni:prodmagsucclaw-gen-poly-time"
  (statement := /-- The generator of `prodMagSuccLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagSuccLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs : α → List ℕ} {W b K B : α → ℕ} {Z : α → BitSeq U} {Zs : α → List (BitSeq U)} {N : α → ℕ}
    (hqs : PolyTime qs) (hW : PolyTime W) (hb : PolyTime b) (hK : PolyTime K) (hB : PolyTime B)
    (hZ : PolyTime fun p : α × ℕ => Z p.1 p.2)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (_hN : PolyTime N)
    (hpow_b : PolyTime fun ξ => 2 ^ b ξ) (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) :
    PolyTime
      (fun ξ => prodMagSuccLaw.gen τ (carryRecGen τ) U (qs ξ) (W ξ) (b ξ) (K ξ) (B ξ) (Z ξ) (Zs ξ)
        (N ξ)) := by
  have hmQ : PolyTime fun p : α × ℕ × ℕ => (p.2.1 * ((qs p.1).prod - 1)).testBit p.2.2 :=
    crtData_mulPredProd_bits hqs
  have hS : PolyTime fun p : α × ℕ × ℕ × ℕ => (((reconSuffix (qs p.1) p.2.2.1).map fun x =>
      CRT.crtMul (qs p.1) x (2 ^ p.2.1 % (x - 1 + 1))).sum % (qs p.1).prod).testBit p.2.2.2 :=
    crtData_reconSum_bits hqs
  have hg : PolyTime fun p : α × ℕ => p.1 := by fun_prop
  have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop) (OpsProdCert.rows_comp hZs hg) (by fun_prop)
  have hP2 := OpsProdCert.bits_comp (X := fun ξ => prodMagW (qs ξ) (W ξ) (Zs ξ)) hP hg
  have hU : PolyTime fun p : α × ℕ =>
      umulB (b p.1) (K p.1) (prodMagW (qs p.1) (W p.1) (Zs p.1)) (Z p.1) p.2 :=
    umulB_polyTime (by fun_prop) (hpow_b.comp hg) (by fun_prop) hP2
      (OpsProdCert.bits_comp hZ hg) (by fun_prop)
  have hPc : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Z p.1 :: Zs p.1) p.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun ξ => Z ξ :: Zs ξ) (OpsProdCert.rows_cons hZ hZs) hg)
      (by fun_prop)
  have hSt := prodMagStepLaw.gen_polyTime τ hqs hW hb hK hB hZ hZs
    (N := fun ξ => max (W ξ) (reconBits (qs ξ))) (by fun_prop) hpow_b hq1_qs
  have hHi := prodMagHighLaw.gen_polyTime τ hqs hW hB hZs
    (N := fun ξ => max (W ξ) (reconBits (qs ξ))) (by fun_prop) hq1_qs
  have hZsB : PolyTime fun ξ => (Zs ξ).flatMap fun Y => (List.range' (B ξ)
      (max (W ξ) (reconBits (qs ξ)) - B ξ)).map fun i => hypLe.gen ([Y i] ⟹ []) := by
    have hY : PolyTime fun t : (α × ℕ) × ℕ => ((Zs t.1.1).map fun X => X t.2).getD t.1.2 bot :=
      PolyTime.getD (hZs.comp (g := fun t : (α × ℕ) × ℕ => (t.1.1, t.2)) (by fun_prop))
        (by fun_prop) (by fun_prop)
    have hlen : PolyTime fun ξ => (Zs ξ).length := OpsProdCert.rows_length_polyTime hZs
    have hM : PolyTime fun p : α × ℕ =>
        (List.range' (B p.1) (max (W p.1) (reconBits (qs p.1)) - B p.1)).map
          fun i => hypLe.gen ([((Zs p.1).map fun X => X i).getD p.2 bot] ⟹ []) :=
      PolyTime.map (by fun_prop) (by fun_prop)
    refine (PolyTime.flatMap (l := fun ξ => List.range (Zs ξ).length) (f := fun ξ k =>
      (List.range' (B ξ) (max (W ξ) (reconBits (qs ξ)) - B ξ)).map
        fun i => hypLe.gen ([((Zs ξ).map fun X => X i).getD k bot] ⟹ [])) hM
      (by fun_prop)).congr fun ξ => ?_
    rw [flatMap_eq_range' (Zs ξ) BitSeq.zero]
    refine List.flatMap_congr fun k _ => List.map_congr_left fun i _ => ?_
    have e := List.getD_map (f := fun X : BitSeq U => X i) (l := Zs ξ) (n := k) (d := BitSeq.zero)
    exact congrArg (fun F => hypLe.gen ([F] ⟹ [])) e
  simp only [prodMagSuccLaw.gen, prodMagSuccLaw.pack]
  fun_prop

/-- Certificate of `prodMagBasisLaw.gen`: polynomial time in the model of the context, as a function
of its data (one hypothesis per argument, no hypothesis about another generator, the carry generator
at `carryRecGen τ`). The binary digits of the multiples `m * (Q - 1)` of the products `Q` of the
two bases less one and of the partial sums modulo the products of the CRT summands of the shifts
`x ↦ 2 ^ k % (x - 1 + 1)` come from `PolyTimeCRTData`, for both bases. -/
@[fun_prop, blueprint "uni:prodmagbasislaw-gen-poly-time"
  (statement := /-- The generator of `prodMagBasisLaw` is polynomial-time, in every model of
    polynomial-time computation for the law tools, as a function of its data: the bits of the bit
    sequences are polynomial-time functions of the input and of the position (in unary). -/)]
theorem prodMagBasisLaw.gen_polyTime (τ : TautFam) [PolyTimeModPrims] [PolyTimeCRTData]
    {qs qs' : α → List ℕ} {W B : α → ℕ} {Zs : α → List (BitSeq U)} {N : α → ℕ} (hqs : PolyTime qs)
    (hqs' : PolyTime qs') (hW : PolyTime W) (hB : PolyTime B)
    (hZs : PolyTime fun p : α × ℕ => (Zs p.1).map fun X => X p.2) (_hN : PolyTime N)
    (hq1_qs : ∀ ξ, ∀ q ∈ qs ξ, 1 ≤ q) (hq1_qsp : ∀ ξ, ∀ q ∈ qs' ξ, 1 ≤ q) :
    PolyTime
      (fun ξ => prodMagBasisLaw.gen τ (carryRecGen τ) U (qs ξ) (qs' ξ) (W ξ) (B ξ) (Zs ξ) (N ξ)) :=
      by
  have hg : PolyTime fun p : α × ℕ => p.1 := by fun_prop
  have hg1 : PolyTime fun t : (α × ℕ) × ℕ => t.1 := by fun_prop
  have hZs1 := OpsProdCert.rows_comp hZs hg
  have hS0 := rows_reconSuffix_polyTime (L := fun p : α × ℕ => Zs p.1) (t := fun p => p.2) hZs1
    (by fun_prop)
  have hS1 := rows_reconSuffix_polyTime (L := fun p : α × ℕ => Zs p.1) (t := fun p => p.2 + 1)
    hZs1 (by fun_prop)
  have hH := bits_headD_polyTime (L := fun p : α × ℕ => reconSuffix (Zs p.1) (p.2 + 1)) hS1
  have hYs := OpsProdCert.rows_cons (X := fun p : α × ℕ => (reconSuffix (Zs p.1) (p.2 + 1)).headD
    BitSeq.zero) (L := fun p : α × ℕ => reconSuffix (Zs p.1) p.2) hH hS0
  have hlen0 : PolyTime fun p : α × ℕ => (reconSuffix (Zs p.1) p.2).length :=
    OpsProdCert.rows_length_polyTime hS0
  have hlen2 : PolyTime fun p : α × ℕ => (reconSuffix (Zs p.1) (p.2 + 1)).length :=
    OpsProdCert.rows_length_polyTime hS1
  have hSu := prodMagSuccLaw.gen_polyTime τ (qs := fun p : α × ℕ => qs p.1)
    (W := fun p => W p.1) (B := fun p => B p.1) (Zs := fun p => reconSuffix (Zs p.1) p.2)
    (Z := fun p => (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero)
    (K := fun p => (reconSuffix (Zs p.1) p.2).length * B p.1 + 1)
    (b := fun p => sumBlock ((reconSuffix (Zs p.1) p.2).length * B p.1 + 1))
    (N := fun p => max (W p.1) (max (reconBits (qs p.1)) (reconBits (qs' p.1)))) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hH hS0 (by fun_prop) (by fun_prop)
    (fun p => hq1_qs p.1)
  have hSu' := prodMagSuccLaw.gen_polyTime τ (qs := fun p : α × ℕ => qs' p.1)
    (W := fun p => W p.1) (B := fun p => B p.1) (Zs := fun p => reconSuffix (Zs p.1) p.2)
    (Z := fun p => (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero)
    (K := fun p => (reconSuffix (Zs p.1) p.2).length * B p.1 + 1)
    (b := fun p => sumBlock ((reconSuffix (Zs p.1) p.2).length * B p.1 + 1))
    (N := fun p => max (W p.1) (max (reconBits (qs p.1)) (reconBits (qs' p.1)))) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hH hS0 (by fun_prop) (by fun_prop)
    (fun p => hq1_qsp p.1)
  have hPa : PolyTime fun t : (α × ℕ) × ℕ =>
      prodMagW (qs t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) t.1.2) t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ => reconSuffix (Zs p.1) p.2) hS0 hg1)
      (by fun_prop)
  have hPa' : PolyTime fun t : (α × ℕ) × ℕ =>
      prodMagW (qs' t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) t.1.2) t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ => reconSuffix (Zs p.1) p.2) hS0 hg1)
      (by fun_prop)
  have hPb : PolyTime fun t : (α × ℕ) × ℕ =>
      prodMagW (qs t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) (t.1.2 + 1)) t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ => reconSuffix (Zs p.1) (p.2 + 1)) hS1 hg1)
      (by fun_prop)
  have hPb' : PolyTime fun t : (α × ℕ) × ℕ =>
      prodMagW (qs' t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) (t.1.2 + 1)) t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ => reconSuffix (Zs p.1) (p.2 + 1)) hS1 hg1)
      (by fun_prop)
  have hPc : PolyTime fun t : (α × ℕ) × ℕ => prodMagW (qs t.1.1) (W t.1.1)
      ((reconSuffix (Zs t.1.1) (t.1.2 + 1)).headD BitSeq.zero :: reconSuffix (Zs t.1.1) t.1.2)
        t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ =>
        (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero :: reconSuffix (Zs p.1) p.2) hYs hg1)
      (by fun_prop)
  have hPc' : PolyTime fun t : (α × ℕ) × ℕ => prodMagW (qs' t.1.1) (W t.1.1)
      ((reconSuffix (Zs t.1.1) (t.1.2 + 1)).headD BitSeq.zero :: reconSuffix (Zs t.1.1) t.1.2)
        t.2 :=
    prodMagW_polyTime (by fun_prop) (by fun_prop)
      (OpsProdCert.rows_comp (L := fun p : α × ℕ =>
        (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero :: reconSuffix (Zs p.1) p.2) hYs hg1)
      (by fun_prop)
  have hH1 := OpsProdCert.bits_comp (X := fun p : α × ℕ =>
    (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero) hH hg1
  have hlen1 := hlen0.comp hg1
  have hUm : PolyTime fun t : (α × ℕ) × ℕ =>
      umulB (sumBlock ((reconSuffix (Zs t.1.1) t.1.2).length * B t.1.1 + 1))
        ((reconSuffix (Zs t.1.1) t.1.2).length * B t.1.1 + 1)
        (prodMagW (qs t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) t.1.2))
        ((reconSuffix (Zs t.1.1) (t.1.2 + 1)).headD BitSeq.zero) t.2 :=
    umulB_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (OpsProdCert.bits_comp (X := fun p : α × ℕ =>
        prodMagW (qs p.1) (W p.1) (reconSuffix (Zs p.1) p.2)) hPa hg1) hH1 (by fun_prop)
  have hUm' : PolyTime fun t : (α × ℕ) × ℕ =>
      umulB (sumBlock ((reconSuffix (Zs t.1.1) t.1.2).length * B t.1.1 + 1))
        ((reconSuffix (Zs t.1.1) t.1.2).length * B t.1.1 + 1)
        (prodMagW (qs' t.1.1) (W t.1.1) (reconSuffix (Zs t.1.1) t.1.2))
        ((reconSuffix (Zs t.1.1) (t.1.2 + 1)).headD BitSeq.zero) t.2 :=
    umulB_polyTime (by fun_prop) (by fun_prop) (by fun_prop)
      (OpsProdCert.bits_comp (X := fun p : α × ℕ =>
        prodMagW (qs' p.1) (W p.1) (reconSuffix (Zs p.1) p.2)) hPa' hg1) hH1 (by fun_prop)
  have hUC := umulCongrLaw.gen_polyTime τ
    (b := fun p : α × ℕ => sumBlock ((reconSuffix (Zs p.1) p.2).length * B p.1 + 1))
    (B := fun p => (reconSuffix (Zs p.1) p.2).length * B p.1 + 1)
    (X := fun p => prodMagW (qs p.1) (W p.1) (reconSuffix (Zs p.1) p.2))
    (X' := fun p => prodMagW (qs' p.1) (W p.1) (reconSuffix (Zs p.1) p.2))
    (Y := fun p => (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero)
    (Y' := fun p => (reconSuffix (Zs p.1) (p.2 + 1)).headD BitSeq.zero)
    (n := fun p => min (reconBits (qs p.1)) (reconBits (qs' p.1))) (by fun_prop) (by fun_prop)
    hPa hPa' hH hH (by fun_prop) (by fun_prop)
  simp only [prodMagBasisLaw.gen, prodMagBasisLaw.pack, reconSuffix_zero', reconSuffix_length']
  refine invariantGen_polyTime ?_ (basisStep_polyTime hPc hPc' hPb hPb' hUm hUm' hPa hPa' hH hYs
    hSu hSu' hUC (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop) ?_
  · fun_prop
  · have hM : PolyTime fun ξ => max (W ξ) (max (reconBits (qs ξ)) (reconBits (qs' ξ))) := by
      fun_prop
    have hHi := prodMagHighLaw.gen_polyTime τ hqs hW hB hZs hM hq1_qs
    have hHi' := prodMagHighLaw.gen_polyTime τ hqs' hW hB hZs hM hq1_qsp
    have hZH := zeroHyps_polyTime (Ys := Zs) (e := B) hZs hB hM
    have hZH' := hZH.comp (g := fun t : α × Derivation U => t.1) (by fun_prop)
    have hP : PolyTime fun p : α × ℕ => prodMagW (qs p.1) (W p.1) (Zs p.1) p.2 :=
      prodMagW_polyTime (by fun_prop) (by fun_prop) hZs1 (by fun_prop)
    have hP' : PolyTime fun p : α × ℕ => prodMagW (qs' p.1) (W p.1) (Zs p.1) p.2 :=
      prodMagW_polyTime (by fun_prop) (by fun_prop) hZs1 (by fun_prop)
    have hE : PolyTime fun ξ => of_eq_each.gen U
        ((prodMagW (qs ξ) (W ξ) (Zs ξ)).eqSeqs (prodMagW (qs' ξ) (W ξ) (Zs ξ))
          (min (reconBits (qs ξ)) (reconBits (qs' ξ))))
        ((prodMagW (qs ξ) (W ξ) (Zs ξ)).eqSeqs (prodMagW (qs' ξ) (W ξ) (Zs ξ))
          (min (reconBits (qs ξ)) (reconBits (qs' ξ))))
        ((List.range (min (reconBits (qs ξ)) (reconBits (qs' ξ)))).flatMap fun i =>
          List.map hypLe.gen ((prodMagW (qs ξ) (W ξ) (Zs ξ) i).iffSeqs
            (prodMagW (qs' ξ) (W ξ) (Zs ξ) i))) := by
      fun_prop
    have hL : PolyTime fun ξ => List.map (fun x => ((Zs ξ).flatMap fun Y =>
        (List.range' (B ξ) (max (W ξ) (max (reconBits (qs ξ)) (reconBits (qs' ξ))) - B ξ)).map
          fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++ x)
        (prodMagHighLaw.gen τ (carryRecGen τ) U (qs ξ) (W ξ) (B ξ) (Zs ξ)
          (max (W ξ) (max (reconBits (qs ξ)) (reconBits (qs' ξ))))) :=
      PolyTime.map (by fun_prop) hHi
    have hL' : PolyTime fun ξ => List.map (fun x => ((Zs ξ).flatMap fun Y =>
        (List.range' (B ξ) (max (W ξ) (max (reconBits (qs ξ)) (reconBits (qs' ξ))) - B ξ)).map
          fun i => hypLe.gen ([Y i] ⟹ [])).flatten ++ x)
        (prodMagHighLaw.gen τ (carryRecGen τ) U (qs' ξ) (W ξ) (B ξ) (Zs ξ)
          (max (W ξ) (max (reconBits (qs ξ)) (reconBits (qs' ξ))))) :=
      PolyTime.map (by fun_prop) hHi'
    have hZE := prodMagRes_zeroSeqs_extend.gen_polyTime hqs hW hZs
      (a := fun ξ => (Zs ξ).length * B ξ + 1)
      (K := fun ξ => max (reconBits (qs ξ)) (reconBits (qs' ξ))) (by fun_prop) (by fun_prop) hL
    have hZE' := prodMagRes_zeroSeqs_extend.gen_polyTime hqs' hW hZs
      (a := fun ξ => (Zs ξ).length * B ξ + 1)
      (K := fun ξ => max (reconBits (qs ξ)) (reconBits (qs' ξ))) (by fun_prop) (by fun_prop) hL'
    exact basisFinal_polyTime hE hZE hZE' hP hP' (by fun_prop) (by fun_prop) (by fun_prop)

end

end ArithImpl

end TC0SubExp
